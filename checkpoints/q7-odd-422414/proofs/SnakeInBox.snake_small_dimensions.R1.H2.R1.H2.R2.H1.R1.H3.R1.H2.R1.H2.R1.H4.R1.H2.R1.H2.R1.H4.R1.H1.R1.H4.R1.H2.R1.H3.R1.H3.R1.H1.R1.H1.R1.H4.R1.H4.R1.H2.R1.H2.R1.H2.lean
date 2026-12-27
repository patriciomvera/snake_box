import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit344456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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
private def s2388961 : Store4 := (node (node (node (node (node (lf 155655) (lf 12148170901) (lf 128108608643271) (lf 86871619387416)) (node (lf 711647915559436422) (lf 15302492360) (lf 132506990739664) (lf 16241680498)) (node (lf 87421711769747) (lf 1941709) (lf 3277079) (lf 128658296356966)) (node (lf 127005875314855) (lf 16711868617) (lf 3514795) (lf 127005875314855))) (node (node (lf 11208351879) (lf 3825655833) (lf 132506789404873) (lf 86871887822876)) (node (lf 5570224147) (lf 118211393151111) (lf 68727597867123) (lf 13825065027)) (node (lf 10551960966121102983182) (lf 113813011087502) (lf 3457327) (lf 10551960966121102983182)) (node (lf 7181017131) (lf 120410617757850) (lf 3342701) (lf 7181017131))) (node (node (lf 11476770955) (lf 172627352502314) (lf 129758144512170) (lf 10603487262)) (node (lf 17044108140563) (lf 1646729) (lf 206716307144808) (lf 133054732320846)) (node (lf 270353) (lf 132505178579089) (lf 3375425) (lf 270353)) (node (lf 12685025453) (lf 6376054863) (lf 3424633) (lf 12685025453))) (node (node (lf 1171471) (lf 1491102) (lf 132507057873101) (lf 1335363)) (node (lf 100615985488007) (lf 129207314800843) (lf 3187075) (lf 131956025983066)) (node (lf 1417379) (lf 133605361344659) (lf 3490127) (lf 1417379)) (node (lf 3691405331) (lf 1089997568963535010) (lf 3539327) (lf 3691405331)))) (node (node (node (lf 1335431) (lf 16443154581) (lf 127558852591782) (lf 10201096216)) (node (lf 97316511015049) (lf 47834057990151) (lf 1085497268139327664) (lf 16912769148)) (node (lf 120407060603019) (lf 44535523139655) (lf 3178789) (lf 131957099724906)) (node (lf 3825541159) (lf 16644751560) (lf 3359079) (lf 3825541159))) (node (node (lf 13356032135) (lf 3825541145) (lf 136905372803273) (lf 10469531676)) (node (lf 10403094675) (lf 1035941177416278150) (lf 68727597867061) (lf 15435874371)) (node (lf 10805829775) (lf 62127843434569) (lf 3309875) (lf 10805829775)) (node (lf 129204227498123) (lf 16980222109) (lf 3457393) (lf 129204227498123))) (node (node (lf 11476885643) (lf 1548349) (lf 129207784521898) (lf 113260301500446)) (node (lf 47832446984199) (lf 58829979639883) (lf 16712114409) (lf 14362124374)) (node (lf 88521223381137) (lf 1728595) (lf 3506497) (lf 88521223381137)) (node (lf 8707709976289488486540) (lf 23623090256) (lf 3219847) (lf 8707709976289488486540))) (node (node (lf 5301723147) (lf 21475328032) (lf 130307900154029) (lf 14362632278)) (node (lf 7896026202252887867526) (lf 981897982156300426) (lf 3293443) (lf 15435874405)) (node (lf 1482925) (lf 133055538421906) (lf 3408215) (lf 1482925)) (node (lf 133602945179827) (lf 860261) (lf 10939924496) (lf 133602945179827)))) (node (node (node (lf 89070240874630) (lf 1396146674501828630) (lf 62129454243881) (lf 10201374744)) (node (lf 7674566190327676371080) (lf 98531217821732469624815622) (lf 1666395641519816754) (lf 119858981978166)) (node (lf 981870491076804746) (lf 12322848423588720590862) (lf 3309861) (lf 136355548954736)) (node (lf 11342766217) (lf 50033349713947) (lf 3211625) (lf 11342766217))) (node (node (lf 110511187435657) (lf 136901614297269) (lf 9150666052578913616040) (lf 10469810204)) (node (lf 12013756563) (lf 7047094345) (lf 139104933028083) (lf 16643981379)) (node (lf 1318945) (lf 7583965261) (lf 3424567) (lf 1318945)) (node (lf 1417261) (lf 16913105052) (lf 3391859) (lf 1417261))) (node (node (lf 1155085) (lf 1024061) (lf 68726792478797) (lf 15369224222)) (node (lf 100615582834835) (lf 99740291179273090748661770) (lf 208915598835772) (lf 131955757547606)) (node (lf 417827) (lf 50033618214931) (lf 3195205) (lf 417827)) (node (lf 20267188238) (lf 23622975520) (lf 3506557) (lf 20267188238))) (node (node (lf 81605370651179753903570950) (lf 680003) (lf 8855504637150434525356) (lf 1876131)) (node (lf 6789122479188201341064) (lf 7315497035) (lf 3482023) (lf 16107044965)) (node (lf 1368103) (lf 1540282755446358086) (lf 3391835) (lf 1368103)) (node (lf 1089971177395601554) (lf 1908965) (lf 119856431841296) (lf 1089971177395601554)))) (node (node (node (lf 4764852231) (lf 828762948696850582) (lf 66528037642281) (lf 131951596797976)) (node (lf 7674638256168252833928) (lf 127008023060679) (lf 134156727894194) (lf 131953610063926)) (node (lf 10537361549) (lf 114363102478534) (lf 3457325) (lf 138555109113976)) (node (lf 15637815465) (lf 12765570287405265141786) (lf 3457387) (lf 15637815465))) (node (node (lf 2885804043) (lf 1116994424628740264) (lf 1630361895557480490) (lf 131951865233436)) (node (lf 86321931657363) (lf 13490512009) (lf 1117027414004498612) (lf 15369617486)) (node (lf 2214830097) (lf 114912858316945) (lf 3473723) (lf 2214830097)) (node (lf 11068532865973856059404) (lf 778271) (lf 3309941) (lf 11068532865973856059404))) (node (node (lf 95118293082253) (lf 139100905971869) (lf 110016382146554406048989228) (lf 133051511095326)) (node (lf 100615582834823) (lf 113813212455051) (lf 16980484285) (lf 14630559834)) (node (lf 1466531) (lf 102158438002440724053245970) (lf 3162443) (lf 1466531)) (node (lf 97318323159184) (lf 106994141352965631956762658) (lf 3408255) (lf 97318323159184))) (node (node (lf 113809185431687) (lf 11953940565911115726914) (lf 1657386792527921232) (lf 15704809578)) (node (lf 2080595979) (lf 15906480331) (lf 3162383) (lf 16643981413)) (node (lf 6912663591) (lf 14430134471) (lf 3375457) (lf 6912663591)) (node (lf 4094107701) (lf 1612345848116297798) (lf 133050571571216) (lf 4094107701))))) (node (node (node (node (lf 9518817198302440800262) (lf 16443154611) (lf 127008828350631) (lf 10200834072)) (node (lf 927820697673220230) (lf 1630279) (lf 132506990739632) (lf 16643981347)) (node (lf 87421711769739) (lf 1679501) (lf 3293463) (lf 131956831289446)) (node (lf 127005875298439) (lf 14430052505) (lf 3539297) (lf 127005875298439))) (node (node (lf 13355835527) (lf 8120639543) (lf 132506789404841) (lf 10469269532)) (node (lf 3422773267) (lf 127007486173319) (lf 66528306159701) (lf 14362001475)) (node (lf 10551960966121102950414) (lf 1712209) (lf 3506479) (lf 10551960966121102950414)) (node (lf 352267) (lf 16980336845) (lf 3285391) (lf 352267))) (node (node (lf 10403045515) (lf 172627352502298) (lf 1062978719843958954) (lf 10940039198)) (node (lf 47832447000599) (lf 15638012041) (lf 1693419988130267192) (lf 136353267253326)) (node (lf 88521357631641) (lf 132505178546321) (lf 3408193) (lf 88521357631641)) (node (lf 15906250925) (lf 6376054815) (lf 3449251) (lf 15906250925))) (node (node (lf 2080514063) (lf 4094107681) (lf 132507057873069) (lf 13825064995)) (node (lf 118208171532423) (lf 120410416439435) (lf 3195139) (lf 133055537627226)) (node (lf 1417385) (lf 133055538446547) (lf 3162451) (lf 1417385)) (node (lf 7717969971) (lf 1089999767986790562) (lf 83572547584016) (lf 7717969971)))) (node (node (node (lf 1204363) (lf 1499191) (lf 127008761233574) (lf 113259898847256)) (node (lf 114908697059465) (lf 56630151012359) (lf 1990771) (lf 12214362166)) (node (lf 120407194820755) (lf 44535523139599) (lf 3195173) (lf 136355146301546)) (node (lf 7046766631) (lf 14362935448) (lf 3424615) (lf 7046766631))) (node (node (lf 7305658333200028598407) (lf 8120639529) (lf 136905372803241) (lf 113260167282716)) (node (lf 10403111059) (lf 1035945575462789254) (lf 112434528969722038816768052) (lf 15704342595)) (node (lf 10671579279) (lf 7583965263) (lf 3326259) (lf 10671579279)) (node (lf 94569476931722) (lf 16913219788) (lf 3482023) (lf 94569476931722))) (node (node (lf 13624369291) (lf 499765) (lf 1941613) (lf 117658348077086)) (node (lf 84022336846697872777953286) (lf 50033081278475) (lf 136905574121656) (lf 15369683030)) (node (lf 88521156264080) (lf 50033618231379) (lf 3522881) (lf 88521156264080)) (node (lf 2886000655) (lf 23623090208) (lf 3375485) (lf 2886000655))) (node (node (lf 2080497671) (lf 21475295264) (lf 139104396091597) (lf 14630469667)) (node (lf 1253401) (lf 1053962173263995018) (lf 3326211) (lf 15436914790)) (node (lf 1876141) (lf 7852433491) (lf 3424599) (lf 1876141)) (node (lf 133602810945683) (lf 893029) (lf 100065222246416) (lf 133602810945683)))) (node (node (node (lf 1105927) (lf 1396146674501730326) (lf 66527500755017) (lf 15369175064)) (node (lf 7674638247921714299016) (lf 118211393167559) (lf 1666395641519685682) (lf 15369420854)) (node (lf 981871590588432522) (lf 12322848423038629232654) (lf 3326245) (lf 138554572243056)) (node (lf 15637749927) (lf 1558297154224275530) (lf 3342697) (lf 15637749927))) (node (node (lf 900812294652502150) (lf 101717107875993) (lf 1925227) (lf 15369207836)) (node (lf 14161240211) (lf 14027399367) (lf 136905641320629) (lf 117661569302606)) (node (lf 270367) (lf 7583965257) (lf 3522871) (lf 270367)) (node (lf 4094009387) (lf 778331) (lf 3424627) (lf 4094009387))) (node (node (lf 86321394720907) (lf 8389107765) (lf 68726792478765) (lf 126454441230366)) (node (lf 87421443301511) (lf 99740291233316286277107722) (lf 208915598770236) (lf 133055269191766)) (node (lf 811043) (lf 63227757748243) (lf 3293509) (lf 811043)) (node (lf 166029074677774) (lf 1859683) (lf 3539325) (lf 166029074677774))) (node (node (lf 87420906365067) (lf 811075) (lf 9298226494919463764140) (lf 15435874339)) (node (lf 1269787) (lf 7315529805) (lf 3514795) (lf 16108003440)) (node (lf 3691323431) (lf 1540282755446358038) (lf 3490139) (lf 3691323431)) (node (lf 1482805) (lf 1941733) (lf 126453501706256) (lf 1482805)))) (node (node (node (lf 4764917767) (lf 1515577) (lf 108807456308923179341512744) (lf 133051108442136)) (node (lf 1204243) (lf 118210990497927) (lf 134156727763122) (lf 133053121708086)) (node (lf 6936696433977169445004) (lf 936862535504150670) (lf 3359023) (lf 6936696433977169445004)) (node (lf 8560118009301034123400) (lf 14698569931) (lf 3539307) (lf 8560118009301034123400))) (node (node (lf 5033287691) (lf 4094058539) (lf 130307900334283) (lf 133051376877596)) (node (lf 99516339658901) (lf 1712329) (lf 1135043461982748852) (lf 126457662455886)) (node (lf 270365) (lf 132505178595529) (lf 3506491) (lf 270365)) (node (lf 11879686315) (lf 6376087639) (lf 3342709) (lf 11879686315))) (node (node (lf 112710479126669) (lf 139100905906333) (lf 110016824868412175078228012) (lf 136350046027806)) (node (lf 118209782161559) (lf 129207314784459) (lf 139104597409980) (lf 15369715802)) (node (lf 1859747) (lf 133605361377491) (lf 3244363) (lf 1859747)) (node (lf 1466419) (lf 106994141370980030466244642) (lf 3441023) (lf 1466419))) (node (node (lf 113810124972175) (lf 1679561) (lf 202317723697256) (lf 16107044899)) (node (lf 6107160603) (lf 13758980237) (lf 3211535) (lf 16644874360)) (node (lf 6912532487) (lf 14430134423) (lf 3408225) (lf 6912532487)) (node (lf 7852236853) (lf 1612345848116297766) (lf 136349106503696) (lf 7852236853))))) (node (node (node (node (lf 1138823) (lf 12685090997) (lf 127558852821190) (lf 10939990040)) (node (lf 1187857) (lf 56630151028807) (lf 132506990543024) (lf 16644333688)) (node (lf 120407194837147) (lf 15906480269) (lf 3473695) (lf 136354877866086)) (node (lf 819747502366670982) (lf 16711868569) (lf 3162467) (lf 819747502366670982))) (node (node (lf 11208417415) (lf 66524279136297) (lf 136904835915977) (lf 10940022812)) (node (lf 5570256915) (lf 127008023044231) (lf 68727329415253) (lf 14630469699)) (node (lf 10805829787) (lf 5436465229) (lf 3522863) (lf 10805829787)) (node (lf 876587) (lf 14698520733) (lf 3375473) (lf 876587))) (node (node (lf 11476787339) (lf 172627352436762) (lf 129758144315562) (lf 100066161770526)) (node (lf 47832446984211) (lf 1663051) (lf 206716307144760) (lf 138552290541646)) (node (lf 88521357631633) (lf 941365585509941392) (lf 3440961) (lf 88521357631633)) (node (lf 15906349229) (lf 6375989279) (lf 3539321) (lf 15906349229))) (node (node (lf 5301739535) (lf 21475328056) (lf 139104127639757) (lf 13825761358)) (node (lf 118209782210711) (lf 129206509461643) (lf 3227907) (lf 136354072559706)) (node (lf 1482921) (lf 119861130453138) (lf 3293523) (lf 1482921)) (node (lf 7717937171) (lf 1876069) (lf 85771570872336) (lf 7717937171)))) (node (node (node (lf 1335435) (lf 31339772796967) (lf 1908841) (lf 117657945423896)) (node (lf 97317584773261) (lf 56630687883271) (lf 63228563054643) (lf 113261912113206)) (node (lf 120407194820747) (lf 12322848423588720623686) (lf 3227941) (lf 138554169589866)) (node (lf 7046897705) (lf 16644636824) (lf 3457383) (lf 7046897705))) (node (node (lf 84122371432583) (lf 8120639513) (lf 8855486620552901755048) (lf 117658213859356)) (node (lf 12013723795) (lf 1646665) (lf 112434676543674628493180980) (lf 16107044931)) (node (lf 10671546511) (lf 5436465169) (lf 3359031) (lf 10671546511)) (node (lf 128654404575394) (lf 14631403676) (lf 3506545) (lf 128654404575394))) (node (node (lf 13624500363) (lf 499757) (lf 68727060930667) (lf 119857371365406)) (node (lf 84023517438318590189256710) (lf 58829174300683) (lf 2072701) (lf 126458199326806)) (node (lf 319523) (lf 63228026200147) (lf 3547567) (lf 319523)) (node (lf 20267221030) (lf 193520355377184) (lf 3391869) (lf 20267221030))) (node (node (lf 5301723143) (lf 581699) (lf 139104396091565) (lf 14631067738)) (node (lf 84122774184073) (lf 1679437) (lf 3350935) (lf 15704342629)) (node (lf 1876149) (lf 1761367) (lf 3490135) (lf 1876149)) (node (lf 133602945163411) (lf 958565) (lf 113259361976336) (lf 133602945163411)))) (node (node (node (lf 1543626759) (lf 1396146124410372118) (lf 66527500754985) (lf 126454038577176)) (node (lf 7674638256168252850316) (lf 127007486189767) (lf 1666395090623021106) (lf 126456051843126)) (node (lf 10805813403) (lf 114912858300615) (lf 3162407) (lf 136355683172466)) (node (lf 12416589993) (lf 1558297154224275482) (lf 3359083) (lf 12416589993))) (node (node (lf 1138699) (lf 136901614297241) (lf 1630362445917470762) (lf 126454307012636)) (node (lf 14161436819) (lf 1646791) (lf 139104664576181) (lf 119860592590926)) (node (lf 2214830105) (lf 7583965201) (lf 3359035) (lf 2214830105)) (node (lf 7315234859) (lf 778327) (lf 3539315) (lf 7315234859))) (node (node (lf 95117487743115) (lf 8389107741) (lf 68727060930637) (lf 128653464518686)) (node (lf 100615985504407) (lf 120410416455883) (lf 16980549869) (lf 136353804124246)) (node (lf 1368227) (lf 63228026183699) (lf 3162439) (lf 1368227)) (node (lf 132503030833297) (lf 63229100089443) (lf 3359103) (lf 132503030833297))) (node (node (lf 113809185431691) (lf 630857) (lf 9298240007367613317292) (lf 15436374118)) (node (lf 6107144219) (lf 14027432139) (lf 3547567) (lf 16241279077)) (node (lf 6912548903) (lf 1540282755446259734) (lf 3539291) (lf 6912548903)) (node (lf 4094074931) (lf 2007269) (lf 128652524994576) (lf 4094074931)))) (node (node (node (lf 13355786375) (lf 3825655861) (lf 108807751456828358694338600) (lf 136349643374616)) (node (lf 1812127763) (lf 127007083520135) (lf 133605831098546) (lf 136351656640566)) (node (lf 1302559) (lf 114363102478478) (lf 3408175) (lf 1302559)) (node (lf 1400875) (lf 14698569883) (lf 3244397) (lf 1400875))) (node (node (lf 2885902347) (lf 4094058523) (lf 130307900137643) (lf 136349911810076)) (node (lf 98966516703378) (lf 15638077641) (lf 2039929) (lf 128656685744206)) (node (lf 2214797329) (lf 114912858284177) (lf 3522875) (lf 2214797329)) (node (lf 12684992683) (lf 6376087631) (lf 3252619) (lf 12684992683))) (node (node (lf 112711552868493) (lf 103915929829532) (lf 110016824881924623227781164) (lf 138549069316126)) (node (lf 118208171532435) (lf 120410282221707) (lf 3129438) (lf 126458467762266)) (node (lf 434217) (lf 120410953375891) (lf 3293515) (lf 434217)) (node (lf 3691421747) (lf 133606435250403) (lf 3473791) (lf 3691421747))) (node (node (lf 113810124955787) (lf 1876169) (lf 202317723697232) (lf 16107462768)) (node (lf 6107127827) (lf 1712333) (lf 3244303) (lf 16912449637)) (node (lf 88859811120682653817520134) (lf 118211661586583) (lf 3473761) (lf 88859811120682653817520134)) (node (lf 12416622771) (lf 1612345848116068390) (lf 138548129792016) (lf 12416622771))))) (node (node (node (node (lf 1204359) (lf 16443220149) (lf 127558852821158) (lf 100065759117336)) (node (lf 79724190736521) (lf 56630687948871) (lf 132506722107568) (lf 16912449571)) (node (lf 120407060603027) (lf 1695823) (lf 3490079) (lf 138553901154406)) (node (lf 1035920284480454790) (lf 16711753881) (lf 3342691) (lf 1035920284480454790))) (node (node (lf 13355901063) (lf 66524279136281) (lf 136904835915945) (lf 100066027552796)) (node (lf 5570453523) (lf 963883583378350214) (lf 68727597867093) (lf 1876035)) (node (lf 10805829783) (lf 5436465225) (lf 3162419) (lf 10805829783)) (node (lf 7181000715) (lf 16980336797) (lf 3441009) (lf 7181000715))) (node (node (lf 13624270987) (lf 172626681348122) (lf 1062978719843958954) (lf 10603749406)) (node (lf 47832447049751) (lf 50033081294923) (lf 206716307046456) (lf 119861129461846)) (node (lf 88521357598865) (lf 1080978823225868432) (lf 3473729) (lf 88521357598865)) (node (lf 15906218125) (lf 6376005665) (lf 3187075) (lf 15906218125))) (node (node (lf 2080497675) (lf 175925887434784) (lf 139104127639725) (lf 14362001443)) (node (lf 118209782145159) (lf 129207314768011) (lf 3260675) (lf 138553095848026)) (node (lf 1876137) (lf 133055269986450) (lf 3359063) (lf 1876137)) (node (lf 92487031301390908245950482) (lf 827491) (lf 86871082516496) (lf 92487031301390908245950482)))) (node (node (node (lf 1335443) (lf 1396146674501828646) (lf 66528037642343) (lf 119856968712216)) (node (lf 6493974569610265067656) (lf 98531217785703672605851654) (lf 1666395641519816786) (lf 117659958689846)) (node (lf 711654513434574986) (lf 12322848423588720623630) (lf 3260709) (lf 133057014022256)) (node (lf 11879653543) (lf 1794139) (lf 3539303) (lf 11879653543))) (node (node (lf 92919001391241) (lf 101717107974297) (lf 9150634525732254580904) (lf 119857237147676)) (node (lf 14161207443) (lf 7047028807) (lf 112434676557187076642734132) (lf 16241279043)) (node (lf 720663361889681550) (lf 62127843434513) (lf 3408183) (lf 720663361889681550)) (node (lf 128654337392778) (lf 16913219740) (lf 3359091) (lf 128654337392778))) (node (node (lf 7453250302387237781643) (lf 499741) (lf 62129722712109) (lf 10604027934)) (node (lf 87421443301523) (lf 99739700883462732043010058) (lf 1711436585663037500) (lf 128657222615126)) (node (lf 352291) (lf 63228026216531) (lf 3178821) (lf 352291)) (node (lf 20267221006) (lf 193520355377184) (lf 3416479) (lf 20267221006))) (node (node (lf 5301854223) (lf 614467) (lf 132507057627309) (lf 1876003)) (node (lf 10268893321) (lf 5436448843) (lf 3449251) (lf 15705350250)) (node (lf 1026919682631073954) (lf 47834326425623) (lf 3359067) (lf 1026919682631073954)) (node (lf 819754100241744018) (lf 1876195) (lf 117657408552976) (lf 819754100241744018)))) (node (node (node (lf 2617368583) (lf 12416639155) (lf 66528037642313) (lf 128653061865496)) (node (lf 7674638256168252850312) (lf 113812943986823) (lf 134156727894226) (lf 128655075131446)) (node (lf 86322065875085) (lf 113813078204559) (lf 3309863) (lf 138554706460786)) (node (lf 11879653513) (lf 1558297154224209946) (lf 3391851) (lf 11879653513))) (node (node (lf 1812062219) (lf 136901614280857) (lf 1630362445917274154) (lf 128653330300956)) (node (lf 7748434236364146507923) (lf 15638012103) (lf 139104933028021) (lf 13825253454)) (node (lf 2214830097) (lf 132505178595533) (lf 3391803) (lf 2214830097)) (node (lf 7315365933) (lf 778319) (lf 3277173) (lf 7315365933))) (node (node (lf 112709673787531) (lf 8389107741) (lf 68727060930605) (lf 131951999451166)) (node (lf 118208171548823) (lf 129206509478091) (lf 16980549821) (lf 138552827412566)) (node (lf 1400995) (lf 102157552558725185994768402) (lf 3211591) (lf 1400995)) (node (lf 132503030800529) (lf 106993846205060452603936802) (lf 3383707) (lf 132503030800529))) (node (node (lf 87420906365063) (lf 696393) (lf 1974385) (lf 15704342563)) (node (lf 2080595987) (lf 1679563) (lf 3383707) (lf 16242221170)) (node (lf 3691307015) (lf 12617996332616565440534) (lf 3318163) (lf 3691307015)) (node (lf 7852171315) (lf 1892455) (lf 131951059927056) (lf 7852171315)))) (node (node (node (lf 10134610055) (lf 3825655849) (lf 136905372803303) (lf 138548666662936)) (node (lf 3422740499) (lf 127008023109831) (lf 2007157) (lf 138550679928886)) (node (lf 10551960966121102983190) (lf 114363102445710) (lf 3440943) (lf 10551960966121102983190)) (node (lf 368683) (lf 120410684874907) (lf 3309933) (lf 368683))) (node (node (lf 5033385995) (lf 3422904347) (lf 129758144512202) (lf 138548935098396)) (node (lf 1237015) (lf 1908937) (lf 66528306077753) (lf 131955220676686)) (node (lf 270361) (lf 132505178595473) (lf 3350935) (lf 270361)) (node (lf 15906218155) (lf 6376087583) (lf 3375481) (lf 15906218155))) (node (node (lf 112711552966797) (lf 1499295) (lf 139104396091627) (lf 12215148598)) (node (lf 118209782145171) (lf 129206375243915) (lf 3162371) (lf 128657491050586)) (node (lf 10773348927599370633250) (lf 133605092909203) (lf 3457359) (lf 10773348927599370633250)) (node (lf 7717953587) (lf 1053968771944571042) (lf 3506559) (lf 7717953587))) (node (node (lf 113810124955783) (lf 1876173) (lf 202317723664464) (lf 16241279011)) (node (lf 6107127819) (lf 15906513101) (lf 3211543) (lf 16913309820)) (node (lf 100616656707719) (lf 118211594469526) (lf 3490145) (lf 100616656707719)) (node (lf 12685058227) (lf 1612345298024710182) (lf 85772107743256) (lf 12685058227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3238dc3eb08b5 0x1c7e195871d876e 0x1c86136827307f1 0x1c8e0a6815307f5) (w 0x1622392c2bb0501 0x170c28f47278bae 0x1ca62eb85408a3f 0xecc09980fb023d)) (q (w 0xc72395c6e50cb6 0x13d42a5472d8672 0x1702397c26b0a97 0x15162a287318b86) (w 0x169e2e085c30b4d 0xa022e0c3dd0809 0x175c28d47338706 0x1cde20784c08e6b))) (q (q (w 0x13cc39cc5df09b9 0x175426e473b8a0e 0x1cfe2df873d89ee 0x13742bc85d70ba9) (w 0x14d23a1c3cf0e83 0x15dc28845358bae 0x1d1613c815f0aa6 0x16323a3c73f0989)) (q (w 0x1d261ff858d89e2 0x146a39bc73f0e6d 0x1d2e135851b8e52 0x1c923a6c1930861) (w 0x16923a7c31f05ea 0x11fc2ea87518bae 0xa023a9c40f09ba 0x16723aac339067a)))) (q (q (q (w 0x57c22d850d0b7a 0x1d5e0bc81cc88b7 0x17823acc7350b49 0xc823adc4dd09ea) (w 0x1d2c0e6475d8506 0x1d7e12786388e97 0x1d861d983b50d8d 0xc823b1c0fb0241)) (q (w 0xee432647658e9e 0x6940e747678766 0x1dae2bc83ce8ed3 0x79c28485c70a4d) (w 0x88c107452782be 0x1dbe12882648edb 0xa022c4c7510b11 0x1d4615982a9066e))) (q (q (w 0x136a3b8c1fd03dd 0x15023b9c1bd037e 0x117c24047758a6a 0x1de6258849a8eef) (w 0x1dee2e685cf0af5 0x15fa3bec6690021 0xf342a4877f8b02 0x157e2d5855e8f03)) (q (w 0x148c2b0c5810ac1 0x13be27785308a47 0x150e2e685cf0a85 0x15ba3c1c3bb0c99) (w 0x1e1e2bc87858bae 0x14da29dc4f30a75 0x14ec2b947898b9e 0x19b633680108a77))))) (q (q (q (q (w 0xc623c5c6890021 0x176c26e478d853e 0x1d6e3ad85328bb7 0x1e3e336807d0d69) (w 0x7443c8c4f10a41 0x97426d47938a8e 0x5ac0b683f307ea 0x1acc03e80108f2b)) (q (w 0x19a61db83b50cd2 0x1e5e32483c30d65 0x1e5c1e283c10c95 0x19c633880108783) (w 0x14b23cbc3b30db5 0x1e662a0852d8bae 0x76c121479b8426 0x15ae2e1856a8f3b))) (q (q (w 0x422b3c5d70acd 0x16ac2ee465f8cbe 0x744290c4dd0a42 0x149627a85248f3f) (w 0x1e8634782230da9 0x17323d1c3a30501 0x13cc28347a58b9e 0x141e2a7827889e7)) (q (w 0x1e9e1f983f509b5 0x1a2637f868902dd 0x13b60af84ed0a25 0x144e1f783f50931) (w 0x12621bec37d0641 0xf7422047a98962 0x15c62e785708f57 0x14c2282c55f0a09)))) (q (q (q (w 0x11c040451f8a3e 0x192a298c31f0632 0xefc36347838f06 0x18fa1e1c7830786) (w 0x1752363c251049e 0x175626e82690e52 0x42394c24f0c69 0xee432546658cca)) (q (w 0xf5432a4783876a 0xee43d7c6590f5b 0x1ece1dc86508f63 0x125a3dac3b90c85) (w 0x61a3dbc3ef07ea 0x64c243418782aa 0x16042ef47b9831e 0xfc41fa84ca8bbf))) (q (q (w 0xaec15f84868f77 0xaec17a83468f7b 0x16a21a3c31f0642 0x71422247bf89e2) (w 0xbfc23a47c1837a 0x175c2ca47c387e6 0x11e42d384c68b2b 0x1f16151831e8b4f)) (q (w 0x1f1e12a81a50489 0xe823c9c79304d5 0x1d6423d47c98692 0x16ce2e185b28eb3) (w 0x1e4a2d7c5d70b5d 0x150c13345d782f2 0x1b7212bc25709a2 0x95a3e5c69102f2)))))) (q (q (q (q (q (w 0x16bc2d242578276 0x1f3e2df84c68f9b 0x169a3e8c3f308e5 0x90a2d3c44d081e) (w 0x1e4a3e9c2670eea 0x171c26f47938282 0x57c00185090fab 0x1f6620684c28faf)) (q (w 0x16c23edc4a10cb5 0x6940e945b18b9e 0x1f7e111870a8fbb 0x9a23edc7db0cb9) (w 0x94428dc1cf0a36 0x138426f80028fc3 0x138615982aa89bf 0xc723f1c4a10925))) (q (q (w 0x9a2270c32109c2 0x173c28e47758eea 0x884111861c8a3b 0x18ac11182568fcb) (w 0x1b0212bc4a1076e 0xedc34646c1876e 0x1fa61db86c28fcf 0x1ad23f5c3b70d89)) (q (w 0xa023f6c3b3076e 0x13d429e47ef8676 0x14f625084d089eb 0x18323f8c25509a1) (w 0x89c26247f38442 0x1fde0bc83fe8feb 0xf860ad83ef07c1 0x11223fcc5350b95)))) (q (q (q (w 0xc823fdc0490096 0x11c22447fd85c2 0xed435947ff808a 0xedc3b082e11003) (w 0x2016111826a9007 0x11fa3e7c40f0f9d 0x88c3c94807866a 0x202e22f84409013)) (q (w 0x1922278c4f10a8d 0xb84406c3b70772 0x93c3e9480f8ece 0x13c627885a88fa7) (w 0x18022d4c1e30fa5 0xee432248118772 0x20560f184949027 0x42400c3b71001))) (q (q (w 0x1e6410847b58f6a 0xee432a481784ce 0x16662d585989033 0x14bc40dc5cf0b2d) (w 0xedc332452f8872 0x207e19d831e903b 0x1202410c4f50481 0x1efc40348238842)) (q (w 0x147628e8596900f 0xc1c03f83b30f1d 0x5e410745978fda 0x20961d986dc8f1f) (w 0x1aea413c3b30dbd 0x171c2b14829876e 0x10341fc45638a9e 0x15662e385589057))))) (q (q (q (q (w 0x131a416c2e10741 0x1134269482f881a 0x159e2b385a49063 0xaa2419c295063d) (w 0x20d61bf82a9856a 0x11f241bc35b0741 0x170c2c54839889a 0x170e3ac81d08b17)) (q (w 0xc723acc29f0641 0xbf439240438086 0x20ee14983188e4b 0x12042428199085d) (w 0x20fe150837e907b 0x147e109851f0399 0xff2420c2b50501 0x73a2c4c47f0b12))) (q (q (w 0x181400848438f22 0x13dc2e584d28c0b 0xc3ea854e89ef 0x7843eb454f84f2) (w 0xfbc1ef47d583ba 0x21161db86bc87bf 0x16b21e7c335079d 0xb8418c45ad8b02)) (q (w 0x212615a837e908f 0x1e66108879904d5 0xf82425c2f70741 0x12843a3484d8806) (w 0x21463a083ca909f 0xe4c429c5710bb1 0x215e1d9885589ba 0x216616382cb0a9d)))) (q (q (q (w 0x216e15e82b30811 0x15ba239c30108e5 0xca27bc39309ee 0x153a2b7c01d0572) (w 0x13722a7c3510696 0x70c23945dd8bba 0xdfa239c4870902 0x84298485d853e)) (q (w 0x12c021485f863e 0x17662ec84dc8087 0x10fa3c3c7870795 0x218e16b886188ca) (w 0x8422bfc5ad0afd 0x23402745ad8eb6 0x47e39d811e811b 0x177e26e85df0ad9))) (q (q (w 0x17622bdc57b0795 0x17362e685cf8b9e 0x134a39dc3d30891 0x4fc13385438a86) (w 0x16042b6475b84a2 0x91c27a85e08adb 0x1534299424789ba 0x153609f88508a67)) (q (w 0x219618e80230631 0xc823a0c7410791 0x219e41f82a1003e 0x21a618c88650555) (w 0xdc2435c32b08f9 0xdc22b3c4790ace 0x604203486d8bbe 0x7a424c486f884e))))))) (q (q (q (q (q (q (w 0xcac3a048718966 0x101c01482a68e83 0x1d342054873880a 0x173c29b474d880a) (w 0x21a22e7c2450a6f 0x3ec1cb487585ae 0x154e2a9827890ef 0x125c24e82030975)) (q (w 0x158e2b1827890f3 0x8422b9c5810ae5 0x14dc12140c7818e 0x10fc02682e88a6f) (w 0x214c1ca45818882 0x107c240485389ba 0x21f6110826a90f7 0x6121efc15b07bd))) (q (q (w 0xfd425c418582aa 0xf8e0ad83e28973 0x6b20d5c1570355 0x5640f841ad82ae) (w 0x7be0ac81ee83e3 0x6ba1fac3f50975 0xfcc23841af82ae 0x10b61f8842c88e3)) (q (w 0x11d2218c3f10861 0xfc4217447587e6 0x12ee0ac8770885f 0x106a2cbc5970ecd) (w 0xfb4256441b87d2 0xa461368290895b 0xb42169c26f05a5 0x9bc16742d184de)))) (q (q (q (w 0x10761f4841c859f 0x12aa257c3ed095d 0x5440f344ab87da 0x11761f5845c83cf) (w 0xd5a22cc3eb08b1 0x9c41ac435784e2 0x5f60a6817c86b3 0xf62147c26d051d)) (q (w 0x54c1eb43d982a6 0xf6e0a983da87af 0xe5a334c6690f05 0x54429347718766) (w 0x216613788588a4f 0x153a43fc3b310a1 0x13a4001454f84e2 0x13ae275800289d3))) (q (q (w 0xa271c4e30005 0x139c00144e589ca 0x139e284815e8007 0x57a284c50b02bd) (w 0x143c0af450b8a1a 0x57e288815e8a1b 0x9e20dcc5190371 0x178426e42798aa2)) (q (w 0x6e62d581b889bb 0x1552287c5c70b09 0x171c27c45118b8e 0x14562e3851489f3) (w 0x1422271c5c909c5 0x172413c45098b92 0x13962de84e484f3 0xa285c5bd0a15))))) (q (q (q (q (w 0x168c28640038b46 0x140e2bb85028a1b 0x159228cc5770ab9 0x15dc27445518aee) (w 0x154e2bb855289d3 0x13aa295c53f0a55 0x55400844eb8a7e 0x56e0ad801082ab)) (q (w 0x420abc1570021 0x584008415982b2 0x14fe330801082c3 0x422aac6430021) (w 0x1a04008455d8cea 0x15de33e80108acb 0x422c2c6250021 0x19e400845a38d0a))) (q (q (w 0x462f480108b57 0x5ba004c00902dd 0x3c0b7400d801a 0x5be13983d8801f) (w 0xf6a1ebc27307ad 0xf9c0b743d984e6 0xf5e1f383d682df 0xf8a1ecc3e707b1)) (q (w 0x60c0f743db87de 0x58c217848687c7 0x562217c7d10386 0x12622dec00d0012) (w 0x20f22e3c365016a 0x10543a245c988d6 0x1cf42a044138826 0x17a616a88688bc3)))) (q (q (q (w 0x189618985050241 0xc64321c04705d5 0x70c3e84661863e 0x9aa33ac481090e) (w 0x150c13446798bc2 0x19f605783648a87 0x161a340c3d30939 0x1514263468589d6)) (q (w 0xd2424d454584d6 0x1a02441c1db1103 0x912340c1db0692 0x107c23947f98ff2) (w 0x12042258542910b 0xd5442c4543883e 0x22262e684d0910f 0x13de22682c909ed))) (q (q (w 0x11d2445c2490ba9 0x223e224888d837e 0x116622c85530b3d 0x1d12448c68507ad) (w 0x175222ac45708aa 0x8c1bf474584a2 0x225616488549127 0xd6244bc13b0ba9)) (q (w 0x1dfc1e443598ac6 0x22660c6841a8ac7 0x168244dc3a90501 0x4fc133489d89da) (w 0x22862108404913f 0xacc24048a38532 0xaf424148a5856e 0xafc24048a7890a)))))) (q (q (q (q (q (w 0x22ae1ee88789153 0x1312456c3dd087d 0x125a44cc4c11132 0xb6c21f48af8692) (w 0xec16948b188c2 0x242169c311061a 0x13b42c942fb85f6 0x22ce26a8480861b)) (q (w 0x134445ac77b0795 0x66e017819a916f 0x22e620582b7080d 0x160244bc24f112d) (w 0x22ee1ee88ad05ee 0xaec45ec2bf0eed 0x230605c80b6917f 0x1dba461c2bf0ce9))) (q (q (w 0xad42e048c58456 0xba40058364918f 0x232e14383709193 0x129c22a822b04c9) (w 0x233626984d10952 0x233e13d84210ce9 0xa02468c32b0e85 0xc0444648d3874a)) (q (w 0x612446c43f0892 0x235620384050052 0x235e23083410901 0xa0246cc461087d) (w 0xe0414048db8852 0x11a402481aa91bb 0x1012234c43f0892 0xad443948df884a)))) (q (q (q (w 0xe1c14048e1880a 0x2396232828091c7 0x2182473c25104d1 0xf8421f486185b6) (w 0x111e162844691d3 0x232a1a6c34d110d 0x12222efc5df069e 0xaec467488783aa)) (q (w 0x233e17e82809197 0x23a475c3a311b9 0x11b426d48ed80b2 0x171e2e3849691df) (w 0xa02478c09d09d1 0xa7c20248f388c2 0xe1c16b828091eb 0x23e60df81aa91ef))) (q (q (w 0xb46283855905a1 0xa3a2acc0610eb9 0xa3e1b983710036 0x11243aec0450639) (w 0x22fc1c448fb85ca 0x236616b88d891fb 0xa0247fc2d50e65 0xafc3a6490185ee)) (q (w 0x240e172831c8e9b 0xc62396c2d70e59 0xcdc3f7490585ae 0xcec21486748fdf) (w 0xcec41d46758502 0x21d613d88749077 0x121a483c8bf0501 0x190c18f4195832a))))) (q (q (q (q (w 0xe22321c29f0f1a 0xa4c330490984f6 0x10be17c842e9217 0x20f2486c1ff03dd) (w 0x127c24d442f885e 0x1cfe39f84c6921f 0xf3a488c1db0931 0x10e21e7c73d0af2)) (q (w 0x63c20441a7834e 0x1d363a684049227 0x61246fc29511bd 0xd3c1b94915831e) (w 0x2466080812e922f 0x1f3a48dc34f06e1 0x14ec12247cf8e7a 0xad445f86608a77))) (q (q (w 0x12d426d491d84f6 0x24862998212923f 0x248e14083010901 0x249625484a708a9) (w 0x197a493c0f50729 0x93c2ea49298202 0xdfc18b83a09257 0x1e04473492d86ba)) (q (w 0x24be1ee84488f03 0xbaa498c5e10edd 0xc82499c3210672 0xe7e41f82a1073e) (w 0x24a241fc2a10ec9 0x13c441c49298206 0x1d419f831c89e3 0x3c006865e9073)))) (q (q (q (w 0x8448a49358d26 0x24d60048934922b 0x24d2426c48b1099 0x65c2b749358d26) (w 0x15120cbc091012a 0xf744474545881e 0xafc140456f915a 0x24de0e08484911f)) (q (w 0xcac2f5807b0d19 0xa541404939866a 0xa0249ec3a31277 0x203419c833d0f66) (w 0x203403a831c927f 0x1e418d4941927e 0xe843b3431b8542 0x1f1c42185389287))) (q (q (w 0x172c3f84539834a 0x126c122849f0a6a 0x1f1e22283e1033a 0xc0429c881908d2) (w 0x41c31082550502 0x19744a180f30162 0xc7414980610f46 0x1d9c3d9835d0632)) (q (w 0x1e0c49f880d0f1a 0x11a44a087b488d3 0x24fc40687830636 0xa8403c831e88d3) (w 0xc7c14982808a73 0x1e0c49f87b305aa 0x1fc6406876708d2 0x210e14982d50501)))))))) (q (q (q (q (q (q (q (w 0x9823fac5bf0fe9 0x1fc418b837f01be 0x1e0c29c87b506ba 0x1d9c23482e3127e) (w 0x39c3da4469901a 0x196a29cc78301be 0x169a3f8c40f11ba 0x230c21745a7866a)) (q (w 0x1ecc3c188dd085f 0x195c392880d0632 0x14e440982270b4e 0x206432e84690bce) (w 0x237432d837f07ee 0x1ecc3c187331022 0x230e39283188b4f 0x20343d985a705c6))) (q (q (w 0xb5446145a78ece 0x1d9c40687b30b4e 0x1c94040831c8b4f 0x169c15084690f66) (w 0x10a040c80d0f06 0x20343d989430e4a 0x1ecc42140818102 0x1e0c2d387670102)) (q (w 0x1f3423c4081901a 0x196c3ed840f091e 0x169e292876888f3 0x11cc20683f90b1e) (w 0xa0416c831d00c2 0xa8414987b50ea2 0x20641fb87b30506 0x2041ad87b106ba)))) (q (q (q (w 0xfe640687830ece 0xc6416a8675085d 0x1fbc40687670f66 0xfdc40687b307f2) (w 0x1ecc17e88dc87f3 0xb5418c442f8f06 0x10bc46e8767101a 0x179c19a84790f66)) (q (w 0x206432e844d08d2 0x19643d883f90cae 0xd243c1876706b6 0x1e0c04083790102) (w 0xa0417f88fa8103 0x1ecc15082930f6a 0x203c406843f0f06 0x1f0c41d828087f3))) (q (q (w 0x6fc1fc884705fe 0xd6c1f0843f0892 0x20343c187b306ba 0x211a1fcc80f0ece) (w 0x1ecc392442f8e4a 0xc043e3843e88e7 0x1ed405882550502 0x234c31084730086)) (q (w 0xe84079842f0526 0x20440783f910ce 0x20343c187b30cba 0x230a040c3f70ece) (w 0x156a12ac80d0f66 0x1e8c04043f98a16 0x1e0c40682550526 0x1d9c1cd87b30ece))))) (q (q (q (q (w 0xc7c00f853084ab 0x1e8c149833b1092 0x11a440687830f66 0x95612a80810ece) (w 0xf443f888070af9 0xe8c1d386210272 0x1ecc12a8657066a 0x11a42f387670f06)) (q (w 0x217c20440818102 0x1ecc3d18725057e 0x204329829f08d2 0x4e63b38783101a) (w 0x237414088a30e99 0x1ecc40782d507b6 0x20340408653053e 0x9563b3878306b6))) (q (q (w 0x204c2e282271241 0x204405f85390982 0x1ccc42e865b0fb6 0x10340b8825511ba) (w 0x19641ed84050816 0x204329829f0f66 0xb5440781390f06 0x4e6406876705c6)) (q (w 0x126c296849f0fe9 0x1ed40b880ad0426 0x89c15f801f0812 0x204440982810eca) (w 0x1ccc05f85390cb6 0x4e41ad885d11ba 0x1d9c3d982d505c6 0x20340408653053e)))) (q (q (q (w 0x11cc3c641398f06 0x194c09c880d0f06 0x205a040c3b90102 0x89e12781398442) (w 0x7ba12ac2210f31 0xf4624e84970406 0x93c110879b04cd 0x11a61ad849c885f)) (q (w 0xd6c24b82030939 0x11ce0d987d68407 0xd6c10181ef0939 0x11e622687ea8407) (w 0x204086810b1039 0x212c14045318fda 0x13c627888e68a73 0x156e07180dd0cd9))) (q (q (w 0x101420581930309 0x68c0bb87d68afb 0x7440fc821f049a 0x14941358269039e) (w 0xf4c24a85b50a96 0x1b8c0a081e30afa 0x1fc04d835f0be2 0x1d94030859700f6)) (q (w 0x1e5c040885d0692 0xa7c352866b0db2 0x165e34887610fda 0x69421c872f0b35) (w 0x88416282e50dbe 0x183c19083d3027e 0x35c2ad812d0afa 0x97c348859701c6)))))) (q (q (q (q (q (w 0x1d843f68081053e 0x1b941c2860e8b2f 0x5042eb88090442 0x1d94030807b0be2) (w 0x16d612f869102f2 0x18403d88090be1 0x20f417c831c8cdb 0xf1c2c446758ea2)) (q (w 0x19d4370840f0a8a 0xe1437282230cda 0xa8414181790e66 0x127437143c78526) (w 0xffc0ed81e307a6 0x15042968727041e 0x183c09f822104d6 0x1a440bc8379078e))) (q (q (w 0xf1e2da828304be 0x27c0f1868507b1 0xffc0d281a3002a 0x7340e88213041e) (w 0x150439a852d0e4e 0x2022a2c17904d6 0x1d843f68797078e 0x183a1e3c597104a)) (q (w 0x6940e64589827e 0x93c09b82688b2f 0xf1e1d983c6826f 0x1f122dac3d30871) (w 0x212429c466d80fe 0x992371c35d0d0b 0xffc2c7872f8a96 0x23e421f458f82f2)))) (q (q (q (w 0x147421b47678892 0x1e0e09580808a3b 0xf8414082bf0811 0x1e6622284490602) (w 0x1f9420485d71051 0x1ccc14088dd057e 0x694422879905b6 0x18aa3cdc35b033a)) (q (w 0x146c362824f074e 0x5043cd87b18fc2 0x8401185ed06fe 0x1ae403083c700ee) (w 0x97c3f383b50d66 0x1e623cdc3b70102 0xc041f082810532 0x69442284450892))) (q (q (w 0x1142f681410f62 0xd743328073008e 0x1acc35c8061078e 0x1e6c1db8081076a) (w 0x1fa41c2860a8f33 0x1e4c40482210f63 0xedc1da86b302e2 0xd6c3cc47b38fce)) (q (w 0x199403985ed0f66 0x97c3cd868506ba 0x1ae403083c70102 0x1e0c1da83b70d66) (w 0x18123c1c081025a 0x102a3ccc60d01ba 0x5542eb855d053e 0x1f4030866902b6))))) (q (q (q (q (w 0x2023cdc08100fe 0xe142d1412d825a 0x5043cd82230f67 0x1fc334807b0022) (w 0x1f432f808100fa 0x97c040878300fe 0x1e0c03f807d0c0a 0x1f8c36b46698102)) (q (w 0x1b342a0893d0b5e 0x1b543d085d704d6 0x12523dac68f0d96 0x6942d786cf0e76) (w 0x239c3f08541033a 0x1b5c1d188e28e77 0x1b4c0f187b50e76 0xc5c1d0834906c2))) (q (q (w 0xc5e34786cb00c2 0xe6e365839b1185 0x1cee12783a70c59 0x6943f0851b0dae) (w 0x1ed61d082e10d9e 0x1ed430683170735 0x97c49685ef0282 0xed41e386690216)) (q (w 0x2043c1807b00c2 0x68c4484317825a 0x78c0e78495034a 0x150436987350b5e) (w 0x9ac1a4836102ee 0x1fcc3da87930bae 0x1a8c2f7868f027a 0x42c12f892d0cce)))) (q (q (q (w 0x1841da83c70136 0x4b4040878300f6 0x1e6a096c31701d6 0x1f412f865f0442) (w 0x4409e808100fe 0x1ec03f8317025a 0x4b6040878300fa 0x88411187b30c09)) (q (w 0x4f409d85a8827b 0x16140ad82030aca 0x163c414413d8cbe 0xdfc1e98283054a) (w 0x16a4360835b0406 0x1ec218bc24f0fce 0xc5c1cdc2210446 0xe7c3f3862b0276))) (q (q (w 0x3cc12f83b7027a 0xf1c097810d020a 0x132a09ec081025a 0x5941048337085a) (w 0x3c447180bd0bd2 0x2f6151801d052e 0xc7c19082f511c5 0x86c3d087f3017a)) (q (w 0x1df43658801020a 0x1a3c1e3812f021a 0x2f6040825f076a 0x1b340b9828307fd) (w 0xf740af832107a6 0x1b3c27482e10892 0x6740d2819f0346 0x150429a8727048a))))))) (q (q (q (q (q (q (w 0x99c36981dd03c2 0x93c05e85a90fa6 0x1a3c31680130276 0x199c35186c90efa) (w 0x414086813d1002 0x204097825f01e6 0x2f609683b5078e 0x150420585950b69)) (q (w 0x93c0bc82670d9a 0xb1409a81a5085e 0xf1c19082e10d9e 0x4f609683b51002) (w 0x147a104c3b50fe5 0x234c42d86cd02f2 0xc8417086cf034a 0x82409e862d063e))) (q (q (w 0x34c01280270c1a 0x2fc09683c70102 0x4f61da86cb1002 0xc8418e82b3119d) (w 0x1a3a133c2e30413 0x99c3be80e1027a 0xf1c04088010d96 0x38605e812d076a)) (q (w 0x159410983d50a5d 0x56c1018221034a 0x15742d5865f02f2 0xc8420582c505c2) (w 0x4f6133815502b6 0x4fc21788d30b09 0xa7c149855d02f2 0x35c3cc80bf027a)))) (q (q (q (w 0x99c072865f076a 0xdf41d0413d81c6 0x4f2159c2e3021a 0x4f607182b30ce2) (w 0x5c40bc84091051 0xa040d282bf0a3e 0xe8442582e7108a 0x14c433286b9017e)) (q (w 0xedc305822101c6 0x4b409e87e701ae 0x20407080e5078e 0xa6414042b3817a) (w 0x212c15982e707be 0x1b041ad88370406 0x182c09f825503c6 0x1ae433285310fce))) (q (q (w 0x39406b80e3027a 0x20405e80bf01c2 0x2f609683b7078e 0xc7c109817110b5) (w 0xa042cd82950a66 0x12741e983df0872 0x9441d386d681c3 0x89c09c813d8c5a)) (q (w 0x69407086d303c6 0x88416282e10d9e 0x18341d0884b027e 0x2bc40086cb0d1e) (w 0x2fc06e80cf015a 0x2f4085825f025e 0xed41e38081025a 0x2f614f857c815f))))) (q (q (q (q (w 0x3860bd81750fad 0x4b605781250101 0x136c09cc3010759 0x9562258444844f) (w 0x49c05742b3858a 0x15121bec081062f 0xd1c14183ff04e6 0x5e40e6814f0e4e)) (q (w 0x4c413585410e6a 0xffa1a3c477015e 0x13f4272826d04e6 0xe404f801500e2) (w 0x744109820f029e 0x14b43938179039a 0xc1c13585410e6a 0x4c408e8347010a))) (q (q (w 0x18121a3c081015e 0x1a141ae883f04ce 0x822133c60f0c26 0x1eec37d439f91fe) (w 0xe7c1c286e4878f 0x8841118267078e 0x20409383470436 0x99e1d9812d015e)) (q (w 0x8241ae82e30cbd 0x1a441be8685107e 0x97c1d982670d26 0x124a133c081025a) (w 0x14940e643478b62 0xf1e1d9860e873f 0x22e2217c1e3041d 0xf6c140855d02aa)))) (q (q (q (w 0xd7417082d505c6 0x20fc342820906b6 0xfc447a86ea8927 0x49c24944e587de) (w 0x20409680af09ca 0xecc348449384ce 0xa7c3a7875889fb 0x139424988250a3f)) (q (w 0xde43b2426784ce 0x13961d986e08927 0x209c11081a50e95 0xc741c282d7078e) (w 0x4c414087510cea 0x20fc13384e5015e 0x13f428f882502f2 0x124c424837f04be))) (q (q (w 0x1f5a1e3c0810f2e 0xf1a272c27307ce 0x49e04080af024e 0xf1e33884930d09) (w 0xfc41f984810de5 0x124e1bf8685062a 0x1bcc19f81d90905 0x59c0b583f107e6)) (q (w 0xa8441f831f09fb 0x124e24983a08543 0xb8c18e84fd0411 0xa84249835d078e) (w 0x4b4133812706fa 0x4b61db86b8824f 0x6ec0d6854311d1 0x95c242804f0fd2)))))) (q (q (q (q (q (w 0x1fac36383010606 0x4c43d188d30502 0x2bc092812d0fda 0x204360825f0fce) (w 0x6b4046814a84cf 0x1d6c36288bf074e 0x1ccc46e860b0fca 0x9ec1db825f0fce)) (q (w 0xafc24381c30896 0x1c9441b82671152 0x4b404080af024a 0x83a046c1270fda) (w 0x9ac0b885410a5a 0x182c16082210056 0x52e13d829b0e66 0x22c439a85971089))) (q (q (w 0x20a41f0854102f2 0x95c3f4854311ce 0x234c14087eb0d8e 0x23440e814b0f46) (w 0x4c41db86bf03c6 0x20dc360825f0fce 0x20405781250e4a 0x23609387ed025a)) (q (w 0xa9414082dd0cc9 0x5e4414840b1146 0x52e09687ed02e2 0xf4c0a5839b041d) (w 0x52e29685af092a 0x93c30581430c55 0x6b613582690442 0x1afc0f1814b0a82)))) (q (q (q (w 0x1f9c098808d076e 0xd6c360834904be 0x2bc092812d0d0a 0x23609387ed0102) (w 0x21120a5c1310359 0x6740d2844b0882 0x93c19a824108fa 0x50c0a3862b0bda)) (q (w 0x6b61db80af0102 0x10fc3d184791089 0x11ec33282dd0896 0x22e420682a50502) (w 0x5e441484070816 0x182c110820f02e2 0x1efc24a83d3035a 0x151c29685350b5e))) (q (q (w 0xedc0f1814b0a82 0x1b041a4825f0fce 0x494096868506b6 0x20404687ed015e) (w 0x42c371408d824e 0x4b43f68081011a 0x2360408317024e 0x4961bf80230551)) (q (w 0x49e01080230815 0x4b61bf82990a71 0x52e13d82bb1215 0x2bc04081290119) (w 0x6b612a847c811b 0x67436787bf1006 0x239c3f084f10a8e 0xed404680af0262))))) (q (q (q (q (w 0x1cec28d4255866a 0x4c417086cf034a 0x1efc0d686ce84af 0x146c2a3819d034a) (w 0xe9c316824f026e 0x4c412a86d704ae 0x2343b08801015e 0x11f209bc335076a)) (q (w 0x111418e844b0646 0x6943df86cf1006 0x9a428d8547033a 0x20040578131049e) (w 0x1ec0a2862d011a 0x2bc04081370bde 0x4de1da808d1002 0x3a6002800b01d1))) (q (q (w 0x23440088030411 0x4f6127813c835b 0x28c0ee844f09c9 0x10e400b8173006e) (w 0x7341228241086e 0x150439a85350b2a 0x97c347813d04d2 0x20040988209058a)) (q (w 0x1b3c0d286670ec2 0x1b2c09b8061035a 0x23404080af076a 0x2341da86d0826f) (w 0x1dd41204137826e 0x1b4c09e81e30262 0x2bc098826883bb 0x95e14b881e84ab)))) (q (q (q (w 0x12741b082810efa 0x90421c81db07a6 0x9542a085350b2a 0x6b436781a503ba) (w 0x82416282d505c6 0x97c34781290d96 0x2343b081371002 0x1d8409e8081015e)) (q (w 0x101a040c3b5011a 0x1ef4479408d883e 0x4a615a82aa815f 0x132a09bc4290901) (w 0x7bc25d816d111e 0x4f624c8497016a 0x243426d41ad8962 0x125c05a81ad08ca))) (q (q (w 0x11220d6c4b10932 0xa9a0eec44105f2 0x1447d857d06f2 0x99e0b481aa84ab) (w 0x10b412a80b503de 0x59413d82ff08c2 0x95605a81dd03de 0x95421f82df0355)) (q (w 0x7bc25d81690996 0x125c05a813d03ba 0x1bc2f3413d8932 0x18c2f6406580ca) (w 0xc42031c0650c92 0x14840e94255850e 0xa6e195830e83a7 0x944150c82109b9))))))))) (q (q (q (q (q (q (q (q (w 0xaae1ce83688553 0x1944004800d0aa9 0xf6216ec651001e 0xbfc3e842df8a1e) (w 0xa9a181c483090e 0xf74203430f9172 0xcb419a86be862f 0xe6e25884da86fb)) (q (w 0xb1e16582c70a9d 0x2202165c30108e1 0x113432a439d893e 0xb2e16584da878f) (w 0xeb2238c1bf05b9 0x11e644d82fd0f46 0x124e03a80790aa9 0x11ea1e6c32b0799))) (q (q (w 0x75c16e44e5881e 0x144427344f183aa 0x144620f848289fb 0x1252290c0810e85) (w 0x2042a6452d8b66 0x1c9421581948a5f 0x22cc26541958ca2 0x10ac3288725032a)) (q (w 0x88409f8678832b 0x9a404085e08a63 0x150e22f84da8a73 0x20444d88970c41) (w 0x18022a2c6510852 0x12dc26582370a5e 0x151c0ca82dc8a8f 0x206c21a41958a8a)))) (q (q (q (w 0xd0c14045458bb2 0x5f40ae81e68a8f 0x28c27485170a52 0x73c1208245002e) (w 0x150439a8535039a 0x9120aec1a504ca 0x1cd429a81cf006e 0x694132815d0a82)) (q (w 0x14a60d2843482bb 0x21b22c7c2bf118d 0xc04456459b8102 0x194414a828105ae) (w 0x16be02681aa8b53 0xadc153812d1175 0x2b42d7816311aa 0x1c05a81ed0162))) (q (q (w 0x10f42d483dd0ca2 0x16a421e88ba825b 0x16d416d82808b6b 0x19440968555053a) (w 0x1c1b2412d809a 0xd7c2aa45b5854e 0xb6c2da45d7854a 0xd842aa45e18502)) (q (w 0x178413d829d0b02 0x134096849d0bae 0x16a41ee8651087a 0xd841738554825b) (w 0x148c0e8443d9192 0x125c26a88788bd3 0x194414c829d087a 0x4b40ee84410b52))))) (q (q (q (q (w 0x4b40ee828107ba 0x21e2096c3dd0ca2 0xa9c140846506f2 0x22b42d48651000a) (w 0x21e226ac3dd025a 0xf7432885d711ca 0x21e2334c12d115a 0xf7414085b508ca)) (q (w 0x16a432884d50cd2 0x159a26ac12d115a 0xd2404985e7065e 0x195c21888790332) (w 0x22c418282ff08ca 0x1034093801d0502 0x192c1e08873054e 0x16a432482830ca2))) (q (q (w 0xf7409688ad0896 0x124334401d89aa 0x112426a801d106e 0x195a00ec3dd025a) (w 0x194188832f090e 0x72032c0930bce 0x109c238401d856a 0x178443981dd115a)) (q (w 0x19442eb82b50502 0x7425985a907ba 0xa40f68554825b 0x58c264840711aa) (w 0x194414081dd0356 0xad41ee849d003a 0x7a409e4029825a 0x17843b3412d8932)))) (q (q (q (w 0x155414e83dd092e 0x125c24c85d7016a 0x16a41ee86510052 0x119c3b987aa8053) (w 0x12640f4886f05ba 0xa761ee84b1035a 0xb740d481dd1081 0xa432881e910de)) (q (w 0x7ba182c3dd003a 0x74014800b0966 0xf74182813d060a 0x148c0e6413d803a) (w 0x1f0c0c7819100ca 0x6740df804105ba 0x10f2020c1710c92 0x11240ee82810532))) (q (q (w 0xa400285a90ca2 0x1961ee813d093a 0x16a414180810081 0x101c02688ad0ffe) (w 0x1940d482dd084e 0x1264259829d0052 0x2bc1ee801d027a 0xb742138407031e)) (q (w 0x19402681a9115a 0xa409e84990966 0x761ee8651003a 0xa623084210501) (w 0xa4218827b0add 0x7a424c84b3096a 0x6a4456857d05ba 0x64c3288005009a)))))) (q (q (q (q (q (w 0x742e083dd0816 0x1712032c8f90083 0x2be11184c3073e 0x155209ec04104cd) (w 0xc1605a826787c6 0xc1424c84c907e9 0x102c09e84cd0082 0xc1600e85c107ba)) (q (w 0x99c00381ed0af9 0xb1442a42678816 0xf0c1a48065115a 0x12741b0864d06be) (w 0xf7409e804104ce 0x2bc3224065803a 0x196c03285550306 0x127c182865d0962))) (q (q (w 0x4f41338499093a 0x5c4206819d0082 0x742e083dd0816 0xa7422f874c8083) (w 0x104220801d0ca2 0x18c2e1406587ba 0x99c3ff82e50126 0x102c0b885c1081a)) (q (w 0x11042258449003a 0xfd424c83dd0082 0x64c21882bd0586 0x195c00e85c10816) (w 0x11d40e381c302d2 0x104220806503ba 0x1094140406387ba 0x742e0865100c6)))) (q (q (q (w 0xa41ee804103ba 0x110400e85c10ca2 0x44a00ec3dd0082 0x1d242ee40298096) (w 0x7432c404187aa 0x18e21583028097 0x19609981410bcd 0x24e06780d30cbd)) (q (w 0xaaa057c37b0cf9 0x1ec24941138166 0x24e06a8092827b 0x16f20c9c3bf10ed) (w 0xcec09b4267801e 0xaae1dd8916853b 0x1d8a15ec3b50791 0xaec48e42c3877e))) (q (q (w 0xc161dc87388607 0xd62197c7b710f1 0x9bc168435984e2 0xed61de85de85a3) (w 0x1152031c16300c5 0xecc3c043b987d6 0xf061f58924877f 0x104a070c14d01c1)) (q (w 0xeec48d43c387d2 0xa6e1db829a8777 0x225a1e6c3b70799 0xedc3a043e38766) (w 0x104e1de889487eb 0x82200fc01f1125 0xa1c1fe443d85c2 0x11561f9858087fb))))) (q (q (q (q (w 0x119e1f883f30905 0x10c620388b90861 0x11c622085af087d 0x95a186c30d0839) (w 0x81c265425780fe 0x11040ee8474840f 0x1c04207870a883b 0x3400785a28907)) (q (w 0x102a249c6fb0012 0xb94270430f861e 0xb2421c44c3800a 0x123e1a7848e89ab) (w 0x56a291c4b911dd 0xfbc004800d001e 0x15be00781548acf 0x13fe27184ff0195))) (q (q (w 0x14f22d4c84106fd 0xe7426845af8b9a 0x15cc2e5839d872a 0x14f22dac7390e7a) (w 0x19222dec3cb0ef6 0x7432a45c1850e 0x78c108401d8cb2 0xdb407187988b87)) (q (w 0x3c00481568b8b 0x69428e87688baf 0x177e20f88d48a3b 0x21422f0c4b10995) (w 0x242ae46698102 0x19c6375800d001e 0x5e41cfc39f09b9 0x1a740bc87048ceb)))) (q (q (q (w 0x1b061ad86848cfb 0x11ca1e2c3c50c49 0x11ce0e881cd0072 0x852312c71b08f5) (w 0x1bae04e86e383c2 0x1c9e08d805b0755 0x79c255852b0b75 0x5e438041e783ee)) (q (w 0x12ae0e887690d2e 0x7ba295c76f0e19 0x88c33c47358016 0x71c0e180948e77) (w 0x1d062a5889e838f 0x10723a4c49f1221 0x5c0be474b833a 0x14540bec1cd039e))) (q (q (w 0x1e43e2451589ce 0x1d3e2cc84348e9b 0x132a07cc0f909bd 0x11342a24751883e) (w 0x118416b84448a8b 0x1d6e1b2849c8eb3 0xe763d285710739 0x1e8a3b0c49f0fb1)) (q (w 0xdac2574763914e 0x1d9607f8246895f 0x137a3b9c1e30a6d 0xf4c29447758346) (w 0x1b5c3d089308ef7 0x23dc222477d8102 0x4fc30681cd033a 0x1b2c269844b10a2))))))) (q (q (q (q (q (q (w 0x172c26e852504a2 0x1bac29b47818e7a 0x1bae26e853303c2 0x68c0cf806d0fad) (w 0x7340e8821f043a 0x1bac26e85251262 0x1e04359825102f2 0x5e433386c90d46)) (q (w 0x165c36747818d9a 0x137429287810b2f 0x1b5a3c0c6cd02f2 0x1cb447147838e8a) (w 0x4fc30686cb00f6 0x21ea3c9c1410bde 0x1b4447184610682 0xcac1e446d18d96))) (q (q (w 0x1acc39c877f0da2 0x17bc09f860d0f26 0x1b5c3c087830282 0x24c410681cc8bdf) (w 0x69415484dd0a4a 0x1df436b85ef0d9e 0x17be130868f0102 0x12143de83010501)) (q (w 0x8940b9820e8d67 0x3de07b80f8844b 0x68c0bb81730fa9 0x69415040f9833e) (w 0x5dc0b987d68543 0x139c28783d68da3 0x1cbe39784dc8daf 0xa823bec0810f42)))) (q (q (q (w 0x6b43d486cf03b6 0x10341fd83d30f03 0x162c0bc84b10996 0x7423c1c68f0bb6) (w 0x67c0af84e9002a 0x78c12082150346 0x87c10e87830da6 0x149429982650436)) (q (w 0x137437587890a96 0x199c36486a30bb2 0x1df434781790102 0x20439746eb8bde) (w 0x1e0e099864a8e5f 0x14943c083dd0b2d 0x1eaa2cbc6cd09ba 0x67447186cf08ca))) (q (q (w 0x834120860d0542 0x176439787890442 0x1b342cb868f0d96 0x12522cbc5ef0102) (w 0x16ec1eb8491095e 0x12be27384ed0a1e 0x67c132821f043a 0x1e242d8854b0482)) (q (w 0x78c15085d909ba 0x199c36485970da6 0x2042f784cd0d1e 0xf740d64597897a) (w 0x1bac2cb877c8f03 0x1db411d81cc8b2f 0x137429285330dd7 0x1d84203477d82f2))))) (q (q (q (q (w 0x1da23b0c3dd0932 0x1d8436784390076 0x1a8c0ed823b0faa 0x1d86333824d0d92) (w 0x1b541ee882f080d 0xfc47847938f42 0x1b3c0d28439048e 0x5bc3b085ad0f26)) (q (w 0x5cc0af84e70a1e 0x1cc4375817102ee 0x176c40d85250a66 0x93424585d909ba) (w 0x1e843be86cd0496 0x1a3c04085970daa 0x1b3635186c90cce 0xd5c27481a30ec9))) (q (q (w 0x124424a84a30142 0xd5e2a885d90b62 0x274066813f10f9 0xf5c0d2824701ee) (w 0x139c281850f06ae 0x10bc112817702be 0x13742d6854b0a66 0x1df436686d303c6)) (q (w 0x1a3c33386c90d46 0x165c125824d0102 0x183204ec7a10daa 0x1b2c1d488e30a62) (w 0x274127862d0102 0x2762f7868f0b2e 0x13a207bc85b1045 0x7321abc06b00ce)))) (q (q (q (w 0x2d40f744a3833e 0x140e22f8484816b 0xe722a8c58f0501 0x1ffc104439d81f6) (w 0x17be04087448b2f 0xe72316c25f0c95 0x7321cec0fb0f3a 0x70c222466781c2)) (q (w 0x11bc46d41c38376 0x151a237c485090e 0x11be23785478682 0x252347c1a50481) (w 0x4cc31646cb80b2 0x178415f889a8c5b 0x1b3e040888a8d9b 0x117236ac3431045))) (q (q (w 0xd0c243445d913a 0xad420446eb8842 0xb2e25b82ca8e63 0x10e225bc6d51135) (w 0x1b561ea85d91036 0x18b604e862d0cd1 0x1fda3b0c2230c4d 0x7042884765850e)) (q (w 0xcac2fb477d838a 0xe2a1bec37d0bda 0x121a15fc4cb057e 0x121e19f842b03ae) (w 0x175a091c06f0245 0x12c42e344cb801a 0x175e0bc879e8b8f 0x17aa3c9c18f11a9)))))) (q (q (q (q (q (w 0xf323cbc5fb0446 0xd122bfc86b0afe 0x29426f434585fa 0x1a418583970726) (w 0x17a412a40a580da 0x76c29b425582f2 0x1ad407a862a8617 0xfb41f484c08bd3)) (q (w 0x1b2e0ea86ca8f37 0x1d0c2b882ef072d 0x1ef41c447438bb2 0x1b2e19f86ca8f3b) (w 0x1c2a3cfc0bb01e1 0x14c04847a1834a 0x1c427184fa8f57 0x4ec0a085e48f63))) (q (q (w 0x1ece1e983fe8bcb 0xf223dac0d10aa9 0xd341ca47bf864e 0x5e41fe434d872e) (w 0xff611184c6872f 0x1afa263c28707fd 0x18f23e1c6bd089a 0x88c36147618ec2)) (q (w 0x4ec31547c58d1a 0x78c1a784948f8f 0x1f460ea85fa8f9b 0x1f4e07e80ff09d1) (w 0x153e19283270a9d 0xdd41b880a109fd 0x6640dd84ca89ff 0x1f660d287088faf)))) (q (q (q (w 0x20c23f0c3f308e1 0x4fc30c47e38b96 0x4cc09f86008fcf 0x24bc0df88ac8fd3) (w 0x1b143e184d28fd7 0x1fb617087668f87 0x1c323f8c45f08e1 0x242b747f3834a)) (q (w 0xcac305456f801a 0x1ffe070839e8feb 0x20060c08199080d 0x1b82401c2db1119) (w 0x1edc36048079062 0x1712404c35b021a 0xfa418645c581ae 0x148e0b48522861b))) (q (q (w 0x3e222cc3eb08b1 0xfac22e40f982a2 0x5460a887d488bb 0x292237c16b08dd) (w 0xecc1ce40a5877a 0xede1db87be873b 0x11ba359c4670d65 0xecc444446f83aa)) (q (w 0x1efe45888028767 0x1b821a6c3bd0699 0x6fc26543bd89ca 0x132e07a8636837f) (w 0x249a2e0c5c10ca5 0x14d43c282431106 0x1b741de86e48fab 0x200e3b48654877b))))) (q (q (q (q (w 0x61a20ec1570839 0x97c32b41878322 0x203642881918266 0x139423f83330781) (w 0x103c39087230e6e 0x176c2c5873d0b4a 0x1c8612f86528783 0x8ac1e0825f0cb9)) (q (w 0x214409987210f9e 0x1c8603a84c28783 0xf0438981910e89 0x35606a87b48323) (w 0x226a1e0c0751205 0x1ed604887238062 0x1d43da833d1135 0x1d4c32947b580a6))) (q (q (w 0x19443da86490656 0x97c3f480650c42 0x2144098813b0266 0x524078480f8322) (w 0x97c2aa48118172 0x34439188109027 0x1fa403286510c42 0x1cfc10d881304be)) (q (w 0x4cc12f8653081e 0x64440788510276 0x103e0a487b48323 0x46a0c8c1911019) (w 0x4cc31047238292 0x4cc32447b58276 0x203e0998652901b 0x242409c1330aa9)))) (q (q (q (w 0x1d1438c48178062 0x8a407084729033 0x1b0c207861d0182 0x1cac161806f00d6) (w 0x1be435886830cb6 0x92c12680350df6 0xf3c2fd825f0dca 0x1374292873909e6)) (q (w 0x9ac44b863d0baa 0xe9c388873d0a82 0x1c1440c88970c7a 0x694312406b8322) (w 0x167c0af81cd0822 0x1d0c033835701c2 0x97c32d80fb0586 0x26c37c86b10d06))) (q (q (w 0x13cc39e85a50e8a 0x93426e85250e72 0x1b92033c5d50496 0x18f438c8067074e) (w 0x1ac2d188970e8a 0x19e0c887050e22 0x19c099825f0cb5 0x1343ae40678322)) (q (w 0x3061b4883480d7 0x52c0c8c5c90501 0x202c0de85228453 0xbe441e42c38fe2) (w 0x198418c827b04fe 0x202c0de87f085f3 0xd5e26c8762837b 0x12721e7c7ef0631)))))))) (q (q (q (q (q (q (q (w 0x178a207c0b10166 0x192226cc141027e 0x19343298659076a 0x4a417c459f8266) (w 0x1943c1859f067e 0xbe6428806704be 0x19743ed82510765 0x167e099864d0cb2)) (q (w 0xf8403382f90586 0x20f217cc85104be 0xb24324814b067e 0x14a40d2844b0872) (w 0x193432887af0caa 0xb0c09985d91036 0x19440782f90b3e 0xf84428806704be))) (q (q (w 0x149c115873e8297 0x114c2e780a30786 0x16fc3cd81a50542 0x128a17cc2510e7a) (w 0xedc27f845902f6 0x19543908649050e 0x12a425382f305f2 0xf2412883b309a6)) (q (w 0x1cf42e585790cba 0x137429285db0ad6 0x1904323864d006a 0x93412587fe85f3) (w 0x76c12382a101fa 0xf7c32a875b034a 0xbe447e86470c9a 0x82c316879b0266)))) (q (q (q (w 0x3ac032848b08ee 0x203c39e85bf0fd2 0x20e441a42f9806a 0x1dc41ca82c50692) (w 0x13fe19f83c08787 0x167e0d284530ccd 0x5ec14587b3087d 0xedc1c98859058a)) (q (w 0x13fc41a86490692 0x129c225859f0caa 0xecc26980fd0952 0x15e432e82510786) (w 0x176c2c5873d0b96 0x17642b884dd0a4a 0x191c327864d006a 0xcfc114428b8c82))) (q (q (w 0xf0e1a484128453 0x195411488350c92 0x642114c6510c9a 0xa2c1148547117a) (w 0xbe406d81330ca2 0x1943f480671026 0x13fe428825f101e 0xc16280ff0731)) (q (w 0x1924280833f0632 0x4cc32686410196 0x9b4141828d050e 0xd7c316837106e6) (w 0x34405c80b70692 0x15c427f809b03da 0x3ac2ed85d90ad6 0x1fa403287b5101e))))) (q (q (q (q (w 0x2144033820b04be 0x117c22244ff8296 0x36c099828b0452 0x204c014804905f2) (w 0x203c03287e900ce 0x243c262402990a2 0x61c07840db8436 0x2a405980db0432)) (q (w 0x16fc01480b10156 0x13fc12f87e90e7a 0xa642881310296 0xc62054c13b0b09) (w 0xa1c324833f05c6 0x5ec0e840ab8506 0x197412885ae8163 0x1ed40998659074e))) (q (q (w 0x36e428802904be 0xe9c17383df065d 0x2ac436414b8742 0xd241ad862d0266) (w 0x203c3da80650296 0x7b406888c08157 0x36c055881306c2 0x97c3da87e900ce)) (q (w 0x204a033c8510052 0x1ed40338109020e 0xa6428802904be 0x1942033c3d509a9) (w 0x9441ce40ab8266 0x37c36040db8f12 0x4260ed868e81bf 0x52e1f7816b0fc1)))) (q (q (q (w 0x61e0f6835f0939 0x8a61f883f30901 0xa2e3c682f70c85 0x4ba17cc1790ed9) (w 0xbe4381439d80fa 0x58420e44ff8d32 0xf7c336815a883b 0x9162f482448b0b)) (q (w 0x238220ec15b0839 0x63c031459f883e 0x18e2ef841f080e 0x185a2e4c0810e79) (w 0x201c36f45e3834a 0x192420986548bd3 0x3ec1ca46258c9a 0x5042f643958102))) (q (q (w 0x17c60a085f08bdb 0x19322fac1410be9 0x4cc32a46438266 0x199e09f86168ca3) (w 0x17422f4c2510bd1 0x1b842f4832b0ac6 0x203443f45638102 0xc2c2da45d18d6a)) (q (w 0x16d6128830b8102 0xeaa22ac3ef08a9 0x1a041c945e984f6 0xb240d2868f0872) (w 0x2042ca87850a6a 0x2040bc81d28a6b 0xedc228835883a7 0x22ec18083aa86b3)))))) (q (q (q (q (q (w 0x129c1ac84d288a3 0xecc3d2877f01fa 0x176439c86250616 0x20432a864f0916) (w 0x3ec29d839486b3 0xbf4180883c872b 0x165612887c28a77 0x134227bc08109ed)) (q (w 0xb4a336c2430e92 0x57c36e8519050a 0x112c22b84a91176 0x134c26882750652) (w 0x1e942b088c5119a 0x13742ec87390a96 0x19ac36c86a50866 0x1b8404082510d6a))) (q (q (w 0xf1c32b42758dca 0x97c3e2873e850b 0x1b0c240840d0ba2 0x17342ca42d38102) (w 0xeac18082fd05a6 0x14aa169c08108a2 0x1da438586970446 0x50c06b812f00c2)) (q (w 0x9441ac432984be 0x3cc07d83290cb6 0x13742da854b0a4a 0x11441d7808106da) (w 0xb4e16985e9071a 0x1a44194c2230e7d 0x10342ea864304be 0x158c04086e50902)))) (q (q (q (w 0xbf416986b504a2 0xb4e22883ab0602 0x182c2ca813f1169 0x1f8c3f343598102) (w 0xefa1e3c87f0a6a 0x1c2430b832b027e 0xd642b18251078e 0x11441698385110a)) (q (w 0xb4e1d582fd04fe 0x17643d2883d0b29 0xfd438443598102 0x5621dfc83d0826) (w 0x4bc24c807300ee 0x19b426880f3093e 0x1e9409886430be2 0x9442ec88510f12))) (q (q (w 0x2bc1af8359077e 0x2041ef832f0692 0x14ec1af841c865f 0x4bc092807300ee) (w 0xc2c42880f30bda 0x35c040825104fe 0x36c2bd41258286 0x2040928649101a)) (q (w 0xd660d58444824b 0x17dc22c80730362 0x129c26983b7025e 0x1e943bf80f30282) (w 0xc2c42883b30d5a 0x10cc1fa85d90e72 0x1c42185c2510102 0x35c41e830b07ea))))) (q (q (q (q (w 0x195a185c38d0286 0x20f41fa85d901b6 0x9fc092830b0102 0xbdc18082fd05da) (w 0x20f413a40db871a 0x17a41d7832f01b6 0xeac18082fd04fe 0x13d408440db85a6)) (q (w 0xf2c24f85830932 0x426128813f116e 0x496040860b0d7a 0x185c24f88af0825) (w 0x944040854d0766 0xb4c1ef812507be 0x1b7a092c0db070a 0xe14092860f0212))) (q (q (w 0x20416983df01b6 0x4962a6860e8213 0x97c0ce86750c0d 0x4fc0408615088a) (w 0x36c084838510fe 0xeac18082f705a6 0x20406d8385024a 0x4963f488508213)) (q (w 0x20406d83850212 0x1a7c206832881b7 0x20438c825f0902 0x4cc3c381928213) (w 0xfd438941938102 0xb240c9865d0212 0x42637386c50e1a 0x11441fa883d0e25)))) (q (q (q (w 0x17a439286c50212 0x36c1d583010dfe 0xe142a6861e8213 0x36e04080db0212) (w 0x20420989270c6d 0x42604085d90ae2 0x19a20c9c54d0c15 0x2b424e42758b12)) (q (w 0x117c453427f87a2 0x4e609c88ba85a7 0x195a185c27b0759 0x18ba194c6490656) (w 0x1f44133432f8276 0x127424f84b50982 0x10342118401092e 0x1c9435981910902))) (q (q (w 0x424196834906fe 0x1dfc2df83c90f8e 0xc0439c873d10a2 0xc2c1c680d7075a) (w 0x1ed404080db0f2a 0x14ea084c08110a2 0x18ba09cc30b0272 0xeb409c8109112e)) (q (w 0x42604080db0f2a 0x16a209cc52f0c15 0x10e41a483d304fe 0x69409c82c90826) (w 0x206c42887330cce 0x1bba09cc0810bb2 0x64635c87b70786 0x4940c8825f0271))))))) (q (q (q (q (q (q (w 0x2041d481910e66 0x241a092c10901b6 0x1ccc13a413988aa 0xea409c81250db6) (w 0x18e2084c0db0212 0x1f1c1fa81258276 0x18da09cc08110a2 0x42409c419187c6)) (q (w 0x1f9c1fa819284cf 0x1bca0c9c08110a2 0x64c39986b907ea 0x36c13383a90212) (w 0x9740e086b28213 0x21ec1ef87a903fe 0xbf406d84b1044e 0x64e08483ad0602))) (q (q (w 0x15e427a85350489 0x1f9a122c1a50b06 0xf243e3825d8656 0x642133c0810796) (w 0xe140c98267048a 0x42425882270492 0x3d43ea419181b6 0x12c4445822681eb)) (q (w 0x183c317813501b6 0x2040848191070a 0xe4c3a085748323 0xd2410d82c90492) (w 0x1eec37786130f4e 0x226c36d86b90f6e 0xe041c280db0322 0x17520c8c0810212)))) (q (q (q (w 0x1cc024812f0262 0xe540ca81d90356 0x7fc24d8349015e 0x11143e08567033a) (w 0x1ddc281842b087e 0x2be04082490962 0x175207ac08101e9 0x15e407a85ff027e)) (q (w 0xe1425880af04ce 0x222a057c0810492 0xe14307862f026a 0xbf418082f7015e) (w 0x6442588227075a 0x2be040810901b6 0x2bc1d484551135 0x36c08483810322))) (q (q (w 0x36e1c287e8815f 0x3d638181790d31 0x176a084c13b0cd1 0x20439d41358102) (w 0x64e099865a8323 0x214a122c1330c89 0x11e441e42678102 0xdc213ac7a708be)) (q (w 0x2041e5427f8102 0x48604081208617 0xf221b8c0810725 0x2041ba438d8102) (w 0xdde040837686eb 0xe621b9c08106e5 0x2043b543938102 0xc460408310872b))))) (q (q (q (q (w 0x213a189c0810625 0x2042d643998102 0xede0408746875f 0x17621dfc08109b9) (w 0x20439c43c38102 0xf2604085dc878f 0x47a123c081048d 0x204147411f8102)) (q (w 0xaa604082a8851f 0x14c2020c0810081 0x20449543cb8102 0x10ae0408736883b) (w 0x14da228c0810b5d 0x2042a244558102 0xa8604082a088af 0xe7a22cc0810da9))) (q (q (w 0x2042eb439f8102 0x9560408254894f 0x1dca254c0810b9d 0x2043e744b58102) (w 0x14ae040873e89bb 0xa2297c0810b79 0x20433c40298102 0x14d604088d08a63)) (q (w 0x48a29bc0810ea5 0x15b41ba40818102 0x85e10b84ba8247 0x121225dc2c90a39) (w 0xe520e1c4630386 0x6240e643318662 0x108c119819a8313 0x239c38d41818302)))) (q (q (q (w 0x634186419b834a 0x6260c48514831b 0x57c10e824b04c9 0x5dc0cf81a309d2) (w 0x14940e881cf02e6 0xc361df82338a96 0x4041cac12f00c2 0x1abc37a84238136)) (q (w 0x18ec12f869b0cfe 0x4cc32c81310276 0x1dc039856488c7 0x46439280908a3b) (w 0xe342e485788a77 0x14ea2a6c3230a8b 0x4bc0818565005a 0x17e437b84630a3a))) (q (q (w 0x186c09d863b0282 0x4c40998659027e 0xdcc1b583b888c7 0xaf419984d309a2) (w 0x9443b7821d043e 0x152c1e3877f0ada 0xee62e485cb077e 0x1c5429dc3a911c5)) (q (w 0x1b422b1c6f70446 0x84c125824d03c2 0x1c5c2b182650422 0xefc2a585330772) (w 0x2fc33f86af0dea 0x159401a80d70da6 0x4fc30d80cf01a6 0x4ec31d81330cb2)))))) (q (q (q (q (q (w 0x151c40b43b98e1e 0x3bc04845639136 0x14c1dc86f70a8e 0x33c069851d0aca) (w 0x17e412f869b08c6 0x50432c861b0c76 0x4c4099813f0276 0x46608c80908773)) (q (w 0xf0a231c0750f55 0xb04019451d8f4a 0x15960d282468067 0x211a1dcc3b90cd1) (w 0xdc22bac2bb056a 0x99a2b4c5690ae2 0xd3c1c9457b869e 0x16560ca865a8b07))) (q (q (w 0x21d22d6c2f705d1 0xa743f7828110f6 0x1b7c34784ca8b5f 0x20e041812e8997) (w 0x16022dac2f710c9 0x16922c0c43f05ea 0xf0a2dec47f0b92 0x16c41e145718ae2)) (q (w 0xdda2e6c4950b63 0x15b41e343778ada 0xd1e1a383c28b9f 0x12122e8c55f0791) (w 0xd0404c45d5867e 0x81410345d780b6 0x17662cc83c8840f 0x176e1fd858d0791)))) (q (q (q (w 0xc7418f82d51275 0x5a416542d58eaa 0x177610d85308597 0x134a2f4c07b063d) (w 0xbdc18c45f18a3a 0xbbe17782ce8bf3 0x48e1438123078d 0x24022f8c2510be1)) (q (w 0xad618e831f056a 0x186e1ec817b07fd 0x15a61dd834f0ad1 0x6942ecc5d90871) (w 0x18e60f182468c5f 0x16ba31dc2230a55 0x169c1df45af88c2 0x165e17085968b4f))) (q (q (w 0xa0217dc2f505f5 0x46232cc0f10582 0x1d544194115822a 0x19ae03783128233) (w 0x11ea336c7250d65 0xa1632b865d050a 0x19aa33ac13f0fe9 0x632040c0810a0a)) (q (w 0x12cc3a8418d8562 0x1ef41c542318462 0xc8417a831e8563 0x6fe1f981be85eb) (w 0x125a06ac0d901a9 0x75c0c043218962 0xe2e13d87328303 0x20f2282c4670cd9))))) (q (q (q (w 0x1e9c23c42298452 0x19e643087be8cdb 0x66a2b1c1490ac5 0x12f4014419b836a) (w 0x6d613e838a8053 0xe6a08cc27d0231 0x88c322427d8602 0x42c152815a8717)) (q (w 0xd6c40486c106fe 0x2f4093851e8cff 0x1a6e3fc84d28d03 0x160424287d70901) (w 0x6aa2c0c1dd08c2 0x4cc32b46af8e6a 0x1ace1c5865a8d63 0x1ad634c82230e21))) (q (q (w 0x1b4636185350e21 0xe82369c28704fd 0x162c1ff436786ce 0x6fc22443a1826a) (w 0x97c03241bf887e 0xb1414185688dab 0x248a2b4c31d063e 0x9741c646f38e4a)) (w 0x12cc096425d8616 0x1804116865a825b 0x45b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(14,1040418382992457758),(15,118211594018951),(20,126456119214201),(25,92369178402950),(32,517972787932479526),(33,114363102093451),(37,1058472916629209118),(49,76171514199766513923932342),(50,10604380193),(51,109412029908202684592807978),(53,114363102224523),(64,2914918868503589281814),(65,510079659085119510680716787846),(70,1121528813870399654),(73,716156463526002742),(78,14362787926),(82,963221926005094775715224895503),(84,702641815480746017),(85,15369224225),(87,133605294268622),(88,166033168121863),(90,116010692018355),(94,8523413693780991590534),(96,599232500292500697545736077446),(99,11437373169657520209951),(106,824242854582894622),(109,136903627358241),(111,73450656243292862095245459),(112,255045873673483131460744527882),(116,963870386017198219),(122,1080990366620844071),(123,1085497268072161446),(124,3689646082557309444135),(132,29),(137,16242073755),(138,7674552685026553741448),(140,1040445326866129038),(143,17594266632214),(144,1288047087694594062),(145,56630687948822),(146,131951865233441),(147,127008760782983),(148,126458200121478),(150,1121529913650462901),(154,420),(155,1121528814205796553),(156,16107815068),(158,932325396946477086),(165,1925349),(168,247607957162471252242194317318),(170,91819019944070),(171,94018043199622),(172,98416089710726),(173,124804368777350),(174,282282671486174455608686067746),(175,14905419600110310195234),(176,95117554827398),(183,194621209362531),(190,11143157534889733341224),(192,8892371075658583056529),(194,100066833784966),(195,1094498968694874259),(196,6125540270296067348021251699720226),(198,297137347494756763937762803746),(200,8120623136),(201,136350046027809),(202,9335174030106943537182),(203,62871485144761566481203340),(205,13430670897469796474912),(211,1630361895557480459),(213,11544125578),(214,9335174031210683580598),(215,15704875146),(218,14430052505),(220,15680218884401243963404),(222,1139543212648317117),(223,1058470170803470504),(225,1085496716772851885),(227,8744693534779314937998),(233,56628540162062),(238,129207784546474),(243,36272091640008663909163026),(247,100067639189650),(248,133053122240658),(257,8966135553749580955794),(259,136904768463029),(260,125358218756238),(267,12416606354),(274,1396182408629731369),(275,1139544860774596764),(276,9150670557827942711496),(278,1116979579207491614),(280,9187573055923462529205),(281,130869909619366164330332174),(290,100066161770529),(291,3355787290),(298,3800421136337516027918),(299,1085481323139948679),(302,193530153861199),(307,6107578394),(314,76473708761182573486997692),(316,14499591248083033849922),(318,1139547611231527100),(319,188022327492678),(322,111230473644551597720403998),(325,8634116677871190278351),(327,103375185313601849316196424),(328,12027736550504451858438),(333,1504264403250921486),(334,1121528814205788361),(336,7181140018),(340,8389017642),(341,1540294300586926102),(344,132505513885848),(345,129204025663563),(346,125358285906062),(350,23623032912),(351,1121530461996646552),(353,9335169527061703123170),(355,2028466291749516073564784185065478),(357,9335174029561348718773),(359,12175256455500821782538),(360,262473514573395310948597170186),(361,1139543212648112304),(362,8523422703179269283982),(366,810742502202261534),(367,213862662881379),(375,12175256457150223441930),(378,113813212414094),(380,1396182411850997810),(381,7564079388915934544008),(385,1139543211507310793),(386,3506207),(390,3689646082556168388622),(391,8523413693231168536710),(392,1504246261309030414),(393,1504245711217672206),(395,1094503917638443174),(397,7933036814230610911367),(400,1139547611231699154),(404,1080977170870444062),(407,119857237147681),(408,226506979254304),(418,114912791167120),(419,63779392602162),(422,7017998479299016757760075512365062),(427,9335137994166253363376),(428,1062978718233100426),(435,8929210537655118545042),(440,190221619183690),(441,188022327492630),(442,188022327394326),(443,1932092074401251350),(446,131955220938833),(453,819742001720664094),(454,2883664),(457,1558295504352788506),(458,3245579248065938547540564530970642),(459,13208337187767973437495),(460,68727597850680),(461,1139547611231781052),(462,7637672709877644050571),(463,344102),(464,56631426072614),(471,30790016974870),(473,68727262109756),(474,517970588104056911),(475,8121122872),(476,1982578),(477,1540294300586926150),(478,111230326070596813047300186),(479,432),(480,1058460275534078091),(481,416),(482,23879015370781403396653070),(483,428),(484,424),(485,450585),(486,193521630437408),(487,1085492868415045830),(488,1094498968359321746),(491,194620672491619),(492,194621209395299),(493,16242262243),(495,15705358563),(496,16242229475),(497,745501),(506,925775),(508,12212194965348715659298),(510,206716307046455),(519,133605830647955),(521,58829979664463),(525,13282160193960348811304),(526,262173),(529,3245579248972633123939411334455330),(533,66528239034471),(534,1080992019110232232),(535,1396179110161997862),(536,9150666051479267508390),(542,1058471271456170126),(547,1062978719843696715),(552,68727597850684),(554,4026941466),(555,563012083009732650),(556,517972787932512298),(557,2515288693821595256373964144181282),(558,307042983687456028022492430370),(561,62871780292669494613074056),(563,16175112368),(564,1094498968963571890),(567,136905372311697),(568,129758144512172),(569,50180385245267462592221979176201240582),(570,1135039063399170220),(572,139103523446984),(577,9150639029324163661929),(579,1121528812259319953),(583,13651113095330339184727),(585,1116991675178483832),(593,20267245606),(595,6912663566),(596,4026875930),(597,1360215745762869262),(598,13724936101522781667380),(599,4125806661722910743014263376384913609589063714),(602,63225945579546),(603,76473450484245344258597009),(604,136355885498548),(605,486447589735653390),(609,8671005660219421343883),(611,13208332681419566997542),(613,777497074875149304400747839515),(618,13355924648408021327914),(620,10201727009),(622,66528037625912),(623,14351864145614343323654),(624,8486466158039661658246),(625,14499438098204019736582),(626,1657391190910009447),(627,14315123789751604543522),(628,14942159955973048975366),(629,15089733908562725388294),(630,15089887040847405711394),(631,3449143),(632,8892141388778314014750),(633,3514655),(634,3547451),(635,37783101309053013479514172),(636,3186959),(638,12064621012759039246370),(639,93700606493217119598936114),(641,1139543212648169648),(642,1974448),(643,14315123807345938333762),(644,14499591230488700059682),(645,14647165183078376472610),(646,14794739135668052885538),(647,3187043),(648,1121528814205984944),(649,16309330098),(650,6125540270295956658545212006924322),(652,3318091),(653,32988167667726),(654,381),(655,1040456872678252686),(656,655392),(657,9335169527061702738093),(658,3547439),(659,282280554095039643588122443794),(660,199018853261410),(661,8121024568),(662,1896078671618916402),(663,563016481592803360),(664,458784),(665,3547447),(666,7583948832),(667,66528037625936),(668,491552),(669,1139547610224500889),(670,1711436585998639164),(671,80273610948675),(673,1139544862318485692),(674,80),(675,132506453680273),(677,3547457),(678,209),(679,2028466291749516082574179912728582),(680,1094503917571309772),(681,14942313105852063088706),(682,711649014735487006),(684,113813010046991),(685,8043748777478558138458),(686,1035908187906162790),(687,3481935),(688,3514703),(689,626470506071456647382157082764),(690,7181058074),(691,124806650757288),(692,7674777857859083001943),(693,3449175),(694,3514711),(695,1026919682631073959),(696,347),(697,3514715),(698,129207314800841),(699,1080944184179867760),(701,63228026216474),(702,1040455772025569414),(703,62129655373856),(704,596758131740188882953326665908),(705,12765664862997775466522),(706,70730536206127803474788490),(708,119856968712225),(709,3449191),(710,3481959),(711,133606435250377),(714,9335137963375833579550),(715,8670996659618042208395),(716,3481963),(717,5839142982),(719,9187564043226314358990),(721,1116972981198831736),(723,876558),(724,1026938926634991766),(725,1053922586415644778),(726,119860593516682),(727,75264524660125465249964237),(728,371),(729,3449203),(730,114363102503047),(734,7584153680),(736,8486430102296889712670),(737,1396179110161997846),(738,968361341193633816),(739,9335174031210079535318),(740,413),(742,63228495937586),(743,343),(744,335),(746,1085497266461343889),(747,72845344589573134576918664),(748,58830449360938),(749,57181517660198),(750,1515552),(751,9187564043226314096808),(752,1139547611231748280),(753,128653061349400),(754,10470162465),(756,936862535235395729),(758,113259361976353),(759,1024032),(760,1024108),(762,128652524994593),(764,114363102503110),(770,684627416971264024),(781,108211921663782136048041991),(786,8634058124475138457630),(790,1753174),(791,7181451338),(796,63225609928730),(797,8121024567),(801,119857371365409),(808,128653464518689),(812,68916298818366239090589844),(815,819735405792378934),(816,8634058125577939419334),(818,927821796849270862),(819,128653061865505),(820,32),(821,1504245711217672223),(822,139102248304828),(824,1035926881885814886),(826,927825093705998369),(828,129207784661197),(830,1117019163639873575),(831,601708682971515293573735243926),(832,8523422707028097360054),(834,8412701704141543784598),(836,1135006073687965820),(839,172630506700850),(845,563009331076087834),(855,819754100241825963),(856,131951999451169),(857,1116992773749678110),(858,1117024661197946937),(864,8966144560948835467414),(867,16912711741),(869,72845418363038630533013646),(870,9335174031210213474461),(871,1548320),(872,1117024662808625184),(873,1540287703248683087),(874,12282101793),(875,262474119626695491017844785186),(881,1396146123604934675),(885,1085494517279621265),(889,132506722271432),(910,1504246261309063238),(911,1504264403250921542),(912,8671005660219421368459),(913,56825306493165181198278796),(914,1867985),(915,623987673193697089816349540497),(916,126454307012669),(918,1058459725644046478),(919,491576),(920,127558852616358),(921,125358755643545),(933,9298240006267967209515),(934,1040445877024596103),(935,1914089222441812010),(938,125358353014929),(939,166033168457770),(940,1085496716705767594),(941,8966135553199758000274),(943,131951865233469),(944,1116992773615460380),(946,13208332681419566997559),(947,129207784521866),(948,20267753486),(950,1396182408629731366),(951,21475860536),(952,190221619118106),(954,14351864150563219456006),(955,1139543212648366288),(956,1139547611231568050),(957,199026839224427),(958,1121528813870096557),(959,3514721),(960,9335174031210683621558),(964,3416379),(965,1134987379708313724),(966,1040449725382910154),(967,1396172513092231218),(968,3481903),(969,8560329705972183736487),(971,1116992772810154000),(972,48060409819999336426815512),(973,25233924197),(974,136355616833712),(975,55617266144289887205113992),(976,136355146301483),(977,139103523528904),(978,3416445),(979,16980418748),(980,1139547611231699122),(982,8633787858466026315806),(984,1582191367446992315706533235212294),(986,10604478497),(988,132505111175335),(989,16711983288),(990,16174882992),(991,1135036313882026189),(992,129206173802669),(994,1117005969499996217),(995,113260167282721),(996,120410080493651),(997,1035947773277192231),(998,13651108582384393183287),(1001,14942272563556993163270),(1004,131957099724843),(1006,166033436753934),(1007,1117021357562339383),(1010,136349642858551),(1012,10604445729),(1013,1094503917571096749),(1014,1058470171944542346),(1015,132506453680335),(1016,1139543212648317100),(1017,138554169589803),(1019,1612345298024710199),(1021,129207784136843),(1022,1058466322848465038),(1024,1040455771018895529),(1025,1360215740929785870),(1026,175929981067296),(1028,8966104026349407748235),(1029,1139543212648317098),(1030,113260301500449),(1031,126454441230369),(1032,55616380669045303061651592),(1033,711649014735487009),(1034,1666395090623021111),(1037,3416427),(1041,1085497268072218825),(1045,1612416766616289350),(1046,1058466323049865370),(1047,206723823378488),(1048,1711436585461702716),(1050,8486470663288824971398),(1051,1094495120404332698),(1055,1026938926433157255),(1056,15302492359),(1059,1058466322915647686),(1062,124807925784691),(1067,6107578442),(1070,1040449725517127830),(1072,1139539913509396685),(1073,1139539913509298381),(1076,8486466158589753508040),(1077,202317723697231),(1079,1121523315976364201),(1080,1121529913046130869),(1082,8671005660219488985293),(1085,1121528814205984976),(1086,175925551693849),(1087,745504),(1091,8892393620597372199057),(1094,1135039063265132746),(1100,113652309244507547402813512),(1101,139103523373213),(1103,175925887434777),(1104,1085494518957547718),(1105,1085494518957662409),(1106,132506990485703),(1107,132506990485680),(1108,132506990543049),(1109,76171477315286115515400402),(1110,1094504467595583690),(1112,1085496717980950733),(1116,127008761258150),(1119,139104396075209),(1120,63475173277808086433841299),(1125,1135039612953878729),(1129,125359024046237),(1130,1044962122311057576),(1131,1085496718383489169),(1132,1085496717980852429),(1134,136904500240588),(1135,1121523315976560841),(1136,1044962122311319758),(1137,136904500150425),(1141,1139547610225008855),(1142,53199119357155448965939336),(1149,1058470171206344843),(1150,1139547061341741270),(1152,15302484168),(1154,1058460275534569670),(1155,1139543212648333516),(1156,16644751565),(1158,103916064104594),(1161,1044962120431968425),(1162,100067437764751),(1164,5903674262249538740366),(1167,1139544312226742453),(1168,1950089428668301334),(1172,6715331001493094449206),(1177,579421832554398342737652990090),(1178,819754099772031030),(1179,1085497266528559277),(1180,6715330993793694048310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2388961,get4 s2388961 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2388961 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bca155c5cf0555 0x2014385430b883e 0x93c31544b38d2e 0x18060d284a88b9f) (w 0x17ea315c837015d 0x128c27345fb8282 0x74a251c21d043e 0x1b8a37bc1a300d2)) (q (w 0x5c41cf46e3818a 0x1bfe1ee840e8df7 0x1c3e30e87e5113d 0x1dba2c0c8b10b01) (w 0xa841cf8541041a 0x1c5612881a50b92 0xaa438bc20d073d 0x1c6e2e485410ede))) (q (q (w 0x4fc2ffc13b0bfd 0x1cd60d287568e57 0xa0239bc3a3120d 0x63c2ef47398aea) (w 0x12a20c7c08d0a22 0xafa07cc45501f2 0xd1215fc4b111c6 0x34c09745df8576)) (q (w 0x3ec1c9473b80ee 0x6dc1fc82ce81f7 0x1b220dbc3eb05e2 0xf9c36c86f5091e) (w 0xb5c3b342cf87da 0x238c17e85b48727 0x1fa21fcc2350f76 0xfe4334848f84be)))) (q (q (q (w 0x1d5417d831a87f3 0x2ac01680790e66 0x1e7a17dc13104be 0x1d54048422f845e) (w 0xa5c1c4431b80b2 0xc6c004817f0056 0x97c3da80ab045e 0x1b5403c802d05f6)) (q (w 0x2606c83f90262 0x17e02f83010391 0x123a0bfc7c106b1 0x1ac22240098012) (w 0x1ac02742fb85ca 0x1d402182d900ae 0x19fc085820280af 0x1cc097406b8d82))) (q (q (w 0x1ec28f42d98206 0x15bc2b3808c8637 0xa2c2c78900811b 0x1c94057829f0632) (w 0xb5c0e181aa8517 0x21720e1c3370eb2 0x1f40ad835f01ba 0xc661f7851f00fe)) (q (w 0xdfa16cc14505b1 0x125c24d8401015a 0x7a43ad43898992 0x54c26a867683d3) (w 0x11342f8448f829e 0x13261a58412892f 0x11e22b7c5970fd9 0x244a169c50305a6))))) (q (q (q (q (w 0x112c3bd41998332 0x186433a847e8a07 0x10341fe861d083e 0x16fc30a847f8812) (w 0x163e2e481230b4a 0xc4c164861b058d 0xc94283850f014a 0x1dfc2c6838d064e)) (q (w 0xd3c1e383c90ae6 0x1584052c2870696 0x18443048603078e 0xf441a683b88a0f) (w 0xffc1c683d3064e 0x3cc1bf81790506 0x1dc12f812f0c0e 0x1844301800701c6))) (q (q (w 0x137a1a6c3490262 0x84c10a84a3014e 0x181c05f81790dee 0x1824301825f106a) (w 0xfdc18383490c22 0x1fa41df85330a4a 0x15cc283860d069a 0xf242c683c70efe)) (q (w 0x2c2053c4d90fd2 0xefc29280a700da 0x5cc1268150814f 0x6741cf84a9048e) (w 0xb141c8806d009e 0xf1c2b0871d0622 0xa0c0cb8323006a 0x97c30386110c12)))) (q (q (q (w 0x1fa403981030262 0x13e2ff84d900a6 0x24404a81990065 0x1cc029804f0e4a) (w 0x29c30a8613000a 0x1fa409884d90bfe 0x185c1ee87668067 0x158418982c50592)) (q (w 0x108c302404f878e 0xcc2e2837f054a 0x1824301825f0c0e 0x4c43f485ff0c22) (w 0xce05386150692 0xe32058c0e905b1 0x13c03680690a9e 0xd3c1dc86110c06))) (q (q (w 0xe7a027c5c90af2 0x5c410984a30eea 0xa0c144836f08fe 0x18443048603009e) (w 0x29c30a8351060e 0x16941df85330a4a 0x183430385c90b7e 0x1fa42ff80330162)) (q (w 0xc241c6403389b2 0x15b42b9827f06e2 0x13e2e483c70af2 0x184430486030619) (w 0x3a613e83b8814f 0x1e640978061014d 0x4c4302809b009e 0x163c30640a78fd2)))))) (q (q (q (q (q (w 0x2fc2e28027004a 0x181c0538077025e 0x1fa4098830704be 0x78c3f283ae804b) (w 0x2bc44d83b90702 0x9416c80b1017e 0x1fa412f86070c26 0x99a012c307071e)) (q (w 0x97c019802501e6 0x9626c87e90bfe 0x112c222819d0e35 0x104c2f882c50c2e) (w 0xcc012861f10ae 0x963f4825f0c0e 0xce417a805b032d 0xa0414985e8804f))) (q (q (w 0x9c30980338eaa 0x46414040a780f6 0x68c3d841978c26 0xffc14681cd094e) (w 0x65c30a81790dc6 0x1ec304860307a6 0xefc29985250c16 0xee20cbc3c90b1a)) (q (w 0x15a423a8199835a 0x1394191861d038e 0x185c220844b08fa 0x11dc0e68735033a) (w 0x5e43f4807b0262 0x112c2f841ad8c0e 0x202c220861f038f 0x1b2c18e81ab05d6)))) (q (q (q (w 0x6ae013838f067e 0x40409780bf06e9 0x17a43a682830c0a 0x9f609887e900f6) (w 0xc540e6843f0bc5 0x112c203840502e2 0xc8c2de847d081a 0x18640d6861504fa)) (q (w 0x183405881970356 0x5040998027014e 0xefc292807b0c0e 0xf1c2b685c90b4a) (w 0x17fc12f80250c16 0x9609884d90fd2 0x185c22683a70c3d 0xa02053c613087a))) (q (q (w 0xcfc24085e9056e 0x10dc22580a70c32 0x69416283c90b32 0x10f430b8209004e) (w 0x94307861300f6 0x4c426c87e90bfe 0x4dc3f2876e804f 0x234c2f883430896)) (q (w 0xefc2a583a70c3e 0x1fa412f86070c26 0x17242bc825c814f 0x17fc012860f014e) (w 0x9e013860b09b2 0x1a62053c4690771 0xee2058c6190186 0x229c3364137893a))))) (q (q (q (q (w 0x5441204197890a 0xf4c24681368357 0x1e4c20341ad8692 0x9f62d984ae84bb) (w 0x1cc213fc7790771 0x5040084289884a 0xade3b7865c8527 0x4b2175c4830e11)) (q (w 0xd6c1dc412d87ba 0x7ae0f583b885eb 0xee2186c4990771 0xf741dc43158936) (w 0xd3624584b88673 0xda21a8c48b07b5 0x12c41dc435b8916 0xd8e245836286d3))) (q (q (w 0xee21b0c3610771 0x122c0f8435f86be 0x7b60f683b883e3 0xf821b7c8370771) (w 0x22ac1dc43718916 0xe3e45683b88703 0x44a101c2030771 0x1ea41dc41138916)) (q (w 0xf6e24585228723 0xee21cdc39b0771 0xf441dc43dd8bc2 0xf8636083b887a3) (w 0xee2209c6cd0771 0x1d6c1dc442390e2 0x11a63c083b8887f 0xee223fc7eb0771)))) (q (q (q (w 0x61c1dc44839012 0xb0e24582c2830f 0xee2060c48b0181 0x103c1dc40df81be) (w 0x2be05783b8881f 0xee2246c5c70771 0xc5c1dc43218642 0x8c611883b8862f)) (q (w 0xd9a24cc5130771 0x18ac1dc43678916 0xa2e14583b88937 0xee215fc2bf0771) (w 0x1ac1dc41e983d2 0x127637f83b880d7 0xee2258c5510771 0x122c16743198632))) (q (q (w 0xe261c483b8859f 0xee2245c91f0771 0xf543a7412d825a 0x94426743b98792) (w 0x8c41ef84228973 0x11f40c6847a89cb 0x9609f8024831b 0xeda283c1e30ac9)) (q (w 0x14d434c4513893e 0x153e09986688a47 0x4fc30345518c8a 0x1cec03b81148ad3) (w 0x24402980928b1f 0x1da434b4597825e 0x18449c8699120e 0x14942c789290b2e))))))) (q (q (q (q (q (q (w 0xea43928545077e 0x914349889b0062 0x4ec31381410bd6 0x189a2c7c1310ad2) (w 0x5042f545b58276 0x165e2cb82448b8f 0x4c407880930489 0x24c08b85968127)) (q (w 0x16d4098809100a6 0x3c4349872481e3 0x1cc03b865e81e3 0x24c0398550822f) (w 0x45c122409381e2 0x3c42da80930172 0x3c6128872e8127 0x24c10d858f0d3e))) (q (q (w 0x35c1f080ae8127 0x1a4c1248451048a 0x17a2a8c58f0d3e 0x2e4140865f008a) (w 0x16d409886930236 0x19642a8890880bf 0x33c05c807b0237 0x17c11c8245022e)) (q (w 0x16d4098869302d2 0x33c08d405f8d3a 0x814122811700f6 0x17c49a80bb0e46) (w 0x1a742da81310d26 0x17c494824480bf 0xbc01680310b6a 0x17e04980870112)))) (q (q (q (w 0x1a5c34c844d0975 0x2ee0e287c1090a 0x10b41c784f70d2d 0xc041b183490d32) (w 0x19641c280b70a0a 0x24d411b820703fe 0x234c2d686910176 0x2e4346872304a2)) (q (w 0x1cc03d8929019e 0x1a4c02f8245022e 0x16d42c7869f0262 0x184017802d0062) (w 0x24c04380890116 0x24a4077812e80bf 0xb42da8131048a 0x17e2e3805f0126))) (q (q (w 0x15a2043c1db0629 0x3cc08f405f80be 0xe6c0e083568113 0x64420e863c8117) (w 0x229c1d381d50bca 0x22c0b587a308da 0x221a045c46d02d6 0x179433440938686)) (q (w 0x5ac3d184290126 0x99205bc3a708da 0x9042a587a10446 0x9241df81e309ea) (w 0x1cdc04580b707b6 0x4ec31e408b82d6 0x11b428984da816f 0x11b40cb40bb8bf6))))) (q (q (q (q (w 0x2ee05d80ef83aa 0x96c2f28547126d 0x2ee236816b0176 0xa2c3f788a90451) (w 0x11b40b583db015e 0x10fc22283de822f 0x11402380f707b6 0x40c0f7812f1136)) (q (w 0x116236816b02d2 0x61402280ef0bc9 0x22c08b816302c2 0x2da022c20b0262) (w 0x72402c80478446 0x5ac0ea82d3035e 0x3be05d800b08da 0x179405c83a90cb1))) (q (q (w 0x1f9410d816b01de 0x1512077c1310176 0x226c12b85ed065a 0x82c0b587970bca) (w 0x23b408841178176 0x75439d8077005a 0x3bc0228005022e 0x2ec09887e50116)) (q (w 0x254018866c808b 0x7540398055011e 0x1540a0879680ab 0x11406980cf02c2) (w 0x82c09880bb0fca 0x2ec09986b2808b 0x11a022c0450416 0x11602280bb04b6)))) (q (q (q (w 0x18a431a80a5009d 0xcbc09d86230c62 0x82c057809d008f 0x23e3e383c90abe) (w 0x12d40de82a10995 0x13d4047837103c6 0x11b42f285d5077e 0x96c3be82490116)) (q (w 0x272047c0450382 0x1f1c10580470e66 0x1540d781c900ba 0xf242af87b50262) (w 0xb4c2ea85110e56 0x23c0b585e503aa 0x11e236808b008a 0x5ac44d84290125))) (q (q (w 0x14ec26c405588da 0x1140b5804700aa 0x229445040458cd2 0x17639a8704808f) (w 0x262045c3850139 0x226202cc1d500b2 0x154c2c885b9095a 0xd3c1a580a504f2)) (q (w 0x203431285bf064a 0xc0c2e485450ac2 0x133427881f3078e 0x1904323864f08ee) (w 0x22fc03282ad0c9a 0x1ef43f483830c5a 0xc402c8595074e 0x151c1d482810fd2)))))) (q (q (q (q (q (w 0x4cc09887b500ca 0x97c02f40598156 0x24e1608090811f 0x18d204ac13f004d) (w 0x2b41f040998276 0x29610180a7081e 0x19a2043c49f010d 0x3fc31c40a780be)) (q (w 0x2ee291868c815b 0xf1a077c24d095d 0x1474418411786ee 0x47e12f86928237) (w 0x2ac16e806f0a35 0x69438a869304be 0xcfc35c84710dde 0xfbc240846703b2))) (q (q (w 0x1a2412883f307e2 0x5860b6816b02ce 0x14e40f1811f0155 0x47e37780ab8542) (w 0x5840b583ef0fe2 0x6be12487a6832f 0x1bba0cbc161032e 0x76c12487f10542)) (q (w 0xfbc0cb84990f4e 0x101a0b0c16102d6 0x65e1f883ef0df6 0xe9c0af87d30db5) (w 0x934319817502f6 0x4242b2839f0496 0x6940cb86710542 0xf941f784710dde)))) (q (q (q (w 0x76c353866f07e6 0x5ac0b681670932 0x1bbc0d780aa82eb 0x5ac1f983ef08e2) (w 0x1d2c15440ab82ea 0x9440a5811e82eb 0x5b40b380ab0d12 0x76c150411f82d6)) (q (w 0x2ac34482510932 0x47c0b5816d02ce 0x12640ed81748297 0xfbc08f814b0dde) (w 0x59c055868902c2 0x11f2055c16b02da 0x1d4409411f866a 0x15ac1b9414b80ca))) (q (q (w 0xd2405f862d026a 0x78c296416186f6 0x16ac2ae83d5026a 0x197c186857d02cf) (w 0xd6c057416b82b6 0x5d605588dc82db 0x16020bdc3a502d9 0xa020cbc8d90156)) (q (w 0x2ac39941af8156 0x70605587a2837b 0x3a0e2c0ab0701 0x2ac006400f8156) (w 0x7260558906801b 0x234a101c0ab11d5 0x2ac47142058156 0x8de0558684840f))))) (q (q (q (q (w 0x20fa11cc0ab1135 0x2ac28f42458156 0x826055820884af 0xf8213cc0ab0b51) (w 0x2ac20942818156 0xab605584b68517 0x37a192c0ab079d 0x2ac2a340df8156)) (q (w 0xd0e0558478866b 0xad21a5c0ab0ac5 0x2ac3aa42b58156 0xb5605582d486af) (w 0x1a021b1c0ab1081 0x2ac37943778156 0xe0605585ae86f7 0xafa1e7c0ab0879))) (q (q (w 0x2ac18542bf8156 0x1ae055806a8617 0x2321eac0ab0961 0x2ac18d408d8156) (w 0xf86055856e8637 0xb4a1f2c0ab0e71 0x2ac01942d38156 0x29605580a48067)) (q (w 0x9fa055c3a3057d 0x15b40ed83730692 0x30e06183c7075e 0xb1c18480c906e9) (w 0x15b419382670ee2 0x18ba133c3c70ae6 0x2052163c27304de 0xc92184c27104e6)))) (q (q (q (w 0x19aa192c29f05c2 0x9bc07d43278ba2 0x16c418440fb84e2 0x9bc13683268613) (w 0x65c0d743278d42 0xce4023847102d2 0xf52023c2c70d56 0xb1c355804708c2)) (q (w 0x215c35240478612 0xdd62e8831286e7 0xfbe323857101f5 0x9cc13681790741) (w 0x1fda023c0470d52 0x1c7a1d0c27304da 0x9bc13683c90abe 0x166a023c0470d5a))) (q (q (w 0xfc6351827104da 0x1aa419c83e106e5 0x9bc09a858b0742 0xc2402386a104e2) (w 0x702023c2c70d56 0xb1c35543098aea 0xdbc2a68042858f 0x1bc1e2404385c6)) (q (w 0x4cc137826d01e6 0x2fc040436f8c8e 0x191c099836f0502 0x10c350826f04da) (w 0x10c07284828087 0x18a2021c0470d16 0x1a2c06f81070212 0xe940874081808e)))))))) (q (q (q (q (q (q (q (w 0x14fc073828104f2 0x10c17a80470d16 0x11c345825f0102 0x11c12f868a8087) (w 0x10e02183f08103 0x1a9407d825f0c8d 0x15cc023868b0086 0x97c1f74043878e)) (q (w 0x173206fc0470d16 0x396021827104e6 0x1ff442685dd0431 0x191c099804300c2) (w 0x10e023868b0102 0x10c090823d04d1 0xefc27981db0a96 0x191c099830501ca))) (q (q (w 0x10e06f86a50102 0x2fc0b080891059 0x20432381330086 0x1a941f080df0d4a) (w 0x204323832701be 0x11e2a6878c8087 0x8da021c043058d 0x21841ea408186ba)) (q (w 0xbd40b640898672 0xa94093825706fe 0x2ba06fc339000e 0xf54232838f05ae) (w 0xd7c0e240898112 0xbfc47d849a81cb 0x55c024804d071e 0xf540ee80df01ca)))) (q (q (q (w 0x108c00640498672 0xf42006c33910de 0x6a4006857d06f2 0xf540ee80df0016) (w 0x3604480490672 0x7ac0c281630d5d 0x61c1c48137062e 0x124006815706be)) (q (w 0xce41ea81dd01be 0x1f14298400d8112 0x1a5419585368093 0x644368404d8d3a) (w 0x137a024c049009a 0x136021806d00d2 0x1a64044c1910e21 0x51448c40498092))) (q (q (w 0x54c263867281bf 0xbf402b40e5829a 0x1c22073c0af075a 0x18411940fb8b4e) (w 0x43e0218131025e 0x4ba090c0430729 0x9a2093c14700f6 0x48409881430ebe)) (q (w 0x19ec04d85c90a82 0x97c34c80cf0de2 0x40409286688243 0xf2c34c41218242) (w 0x486090861904be 0x13a2001c0430005 0x10c27541378086 0x51602184de8287))))) (q (q (q (q (w 0x3820a3c04309c5 0x10c0ae40e18086 0x5b6021847282bb 0x1f4a0a8c04302a1) (w 0x10c11941878086 0x3e602180f88353 0xefa021c0430355 0x6ae34c80f51242)) (q (w 0x21e1db8087075d 0x8220e2c41d0c41 0x140a541eb85c6 0x19a40f5807d0016) (w 0x7ae099865c8297 0xcdc23082fb0385 0x8262a689048387 0x90a0d3c2cd034d))) (q (q (w 0x8e2119c241007a 0x5142734257870e 0x9be19c83d084db 0x6fa067c0cf01bd) (w 0x98c12042718ace 0xefc27784f50b86 0xdd2139c1e3026a 0x15e41e64279850e)) (q (w 0x5141f684e68503 0x78c0cf81a30922 0x68c0a842c7829e 0x13d412184a9033e) (w 0xce446a4243877e 0x89436b8490859b 0xbd60a085fc85c7 0x7ec0d984fd0521)))) (q (q (q (w 0x14ac1db872f055e 0x73c111814d02e6 0x1494188879b03a2 0x17241df85610b7e) (w 0x18400984a7078e 0x120423084aa8367 0x1034191837d0812 0x184111852b0366)) (q (w 0xefc29280230042 0xdb42fd805f0bda 0x1fc1c2825f037a 0xd6c1bf402180ee) (w 0xe6411c82f48047 0x17c1c285fb0446 0x1fe2f281b504be 0x6ce10b879f03dd))) (q (q (w 0x2ba0e8c1410be5 0x4bc2f2810500fe 0x4c40718021048a 0x16c17e809080ff) (w 0x3320fdc1310132 0x84c04f80030a02 0x85e0bc836d0f1e 0x98c10f86f90485)) (q (w 0xe410b82458446 0x14942538757029e 0x7ec02f83bf0a66 0x4741c281bd0026) (w 0x4bc079825f01d6 0x38c010807f005a 0x10640b641fb8262 0x84c39781f5013e)))))) (q (q (q (q (q (w 0x88c3b6852b0fb2 0x53c3d083350f36 0x2442df85250a66 0x16c2e483bf073e) (w 0x14035800d0222 0xe140978013000e 0xac0b8825f00be 0x6f403f802d054a)) (q (w 0x38c098802103f6 0x7ec152837f0226 0x38c0988021025e 0x6d4102400d812a) (w 0xae3f487b50043 0x1e4003817b003d 0x16c098802d0122 0x3403287b5037a))) (q (q (w 0x362a6800d0fd2 0x7e06e810b0101 0x15dc0de88b102d5 0x56c189829b0506) (w 0x22e40b3406b84be 0x1ac16282050ece 0xf1c1a38561093e 0x1994030834902aa)) (q (w 0x78c093812f046e 0x7c400880270b8a 0x50409f80a500be 0x7c006815b04be) (w 0x24a008c02b0262 0x1cc02982050576 0x4c4008802109b2 0x1cc05440118056)))) (q (q (q (w 0x1cac2f280d7025e 0x4c400f800d0022 0x41405440118056 0xac00f8011021a) (w 0x42431b4011801a 0x7e19783130592 0x4ec3b080870c79 0xc28080cd00be)) (q (w 0x123c00f806d00d2 0xcbc059809b093a 0x16641e385610506 0x7cc171401f8792) (w 0x89c3cd849f069a 0x67c12486c7016e 0x78c28384b5029e 0x14cc2d9801f0c72))) (q (q (w 0x17241df81350b7e 0xdb43e3883507ee 0x3cc0758011001a 0x2cc1bf872b00be) (w 0x7c1ab82b4803f 0x474095825f070a 0x44439580d70bca 0x18c4087401f8022)) (q (w 0x26c1df813b0c46 0x7c12f805f0152 0x7e39580d7001a 0xf4c16383550929) (w 0x10bc3fd817302ee 0x4ec12582630c6e 0xefc09a85330b66 0x141c0f184b50c72))))) (q (q (q (q (w 0xd5c18e402181e6 0xcbc01080e68057 0x4bc12f805f0022 0x35c2f2801f00e6) (w 0x162200fc1310e56 0x942ad4021804a 0x1cb42d5406b81ae 0x5e41cf8033034a)) (q (w 0xb6418d80df0aba 0x1ec12f805f001a 0xd5c02b803280f3 0xce008807900d6) (w 0x82035c0d70129 0xa842d540218022 0x1e2c22181e304a2 0xefa03cc15b02ae))) (q (q (w 0x19dc376807f821e 0x9240bf81e30542 0x26c08080b90e46 0x2bc1d4830100f2) (w 0x17c00680210b5a 0xcc03582d904be 0xce00f805b0022 0xce01981bd0129)) (q (w 0x6f202dc1030739 0xa7c1af83510412 0x129c0e8885d017a 0x18426c800d0416) (w 0x17c1498101025e 0x34098805b04be 0x20a02dc4d901ae 0xa4c00681310202)))) (q (q (q (w 0x1ae26c80d7001a 0x21ec2fd82230731 0xeac188830106fa 0xd1411c856105ea) (w 0x8c1418299078e 0x4bc02f80610182 0x1ac005810304be 0x4c402d80af0bda)) (q (w 0x8e26c80d7001a 0x8a02dc2230e5d 0x7e008801f0066 0xa2011c25108a1) (w 0x3600f8193001a 0xffc0ce83d303b9 0x2414030828303a6 0x5e409a858b0e5a))) (q (q (w 0xcc39a86508067 0xefc292800d00be 0x1941c181af101e 0x7c3f4801f0a9a) (w 0xce25084b8801b 0x206c32881a500cd 0x75423840678786 0x10ac20686b10912)) (q (w 0x1941b8854d0982 0xcc033844b0942 0x16fc0f581930b96 0x34406880f0b92) (w 0xce00f80110c86 0x1ed401983830471 0x2ba010c021003e 0x3600680210022))))))) (q (q (q (q (q (q (w 0x36006801f01b5 0x2bc1c280230325 0x6bc0f582f7008e 0x3400f80110472) (w 0x1fa400f87b50706 0x14d430c400d803e 0x4600683850c16 0xd9200fc00d0cd1)) (q (w 0x99c1c64021801a 0x1b7c34b86ed0cee 0x97c1e3877f0d7a 0x8e00686510c5a) (w 0x1614019c2a31265 0x1421f83df0046 0x3cc12f81b300ee 0x4c4006873b020a))) (q (q (w 0x17d4016813b0c6e 0x11e333865101a6 0x1600280330e99 0x12d42998263085d) (w 0xce3808179077e 0xcc002804f0d79 0x41436f8047069e 0x1a5c03b873b01e6)) (q (w 0x17d409d863704be 0x4c4006862d0cce 0x83412040338ca2 0x13427384a3033e) (w 0x87c10e82630352 0x8f413240478a4a 0x1e2407e8047075e 0xefc2e485410786)))) (q (q (q (w 0x3e41318210809f 0x8a033c6e303c2 0x1bb433b86bd009e 0xb6405f825f0d2e) (w 0x19442fa813b0c6e 0x19c31640238dbe 0x13e1df8533001a 0x24340f782010e45)) (q (w 0x3b41ab809080cf 0x135c268870c80d7 0xc5203bc249093e 0x1ac39180770556) (w 0x8c0b083c30f4a 0xb6405f80730dbe 0x16ac081805300ce 0x34316825f0066))) (q (q (w 0x4ec31b86510262 0x242011c6670bea 0x8c10280310576 0xcc2d5805300e6) (w 0x199c2fa813b0c6e 0xefa011c6510262 0x26c06780610352 0x18dc12f86970046)) (q (w 0x194433385f50276 0x1762011c6ed0cee 0x20aa019c03d007e 0x76c0d6403d87a6) (w 0xfe0bc8765042a 0x1932029c24d0311 0x192c3298649076a 0x1ae2f7865c80cf))))) (q (q (q (q (w 0xa9a039c49703d5 0xcac1c6407784f6 0x206361871100f3 0x176429887df0d2d) (w 0x34408388c08107 0x161a043c36103da 0x1be2048c3d90286 0x5940ec40938f36)) (q (w 0xb4c2a182ad069a 0x1b9a04ac45f07b6 0xc0c11c409f8bde 0x2a619d8342814b) (w 0x9c2059c5f90cc1 0x2c17281e908fe 0x24140d740bd8672 0x1ddc41184010183))) (q (q (w 0x1f72054c0a908be 0x102c18f817100c2 0x35e08e880c819b 0x14f206dc5ef0e31) (w 0x172c02c81eb04a2 0x5340e640dd8b92 0x21e043881281bf 0x122071c23f0429)) (q (w 0xdc41f040498416 0x3860f280e081cf 0x10d2076c1910d29 0x8a207cc1a108a6) (w 0x177c080c45f117e 0xfb41f584ce8207 0x1dc415984d2820f 0x1dda084c11b0ca2)))) (q (q (q (w 0x65c1ea410b8a9a 0x44e10f826a8223 0x223208dc4250381 0x6ec169412785ce) (w 0x173a095c80b0fe2 0x14c429c821b0516 0x19dc22b86868287 0xf520aac14f02a6)) (q (w 0xe041f241579212 0x1da40114161864a 0x59e2ba820482cb 0xa82048c1530121) (w 0x1d9a0a9c1df04a6 0xf3c09e836106e2 0x4f60a582e1105a 0x51e038814709f5))) (q (q (w 0xb9c1b3416b802a 0x45a086c00b021a 0x1b8c04880c9007e 0x5e414387650dee) (w 0x162c1df85330866 0xf5c24a403f826a 0xe4405a8320822f 0x5ee0648090816b)) (q (w 0x18b20bfc44b088d 0x1f42614189801a 0x1d9437b817a80fb 0xf4c3e6833882f7) (w 0x15f403b82e88327 0xb1c12040778ece 0x686062826c832f 0x82c35984dd0cad)))))) (q (q (q (q (q (w 0x6b62a7865b0ca6 0x20120dac18702bd 0x6b42e4854100b2 0x19720d6c54f0cb6) (w 0x82c35981ad01e2 0x14cc17c40f18a9e 0x78c10583bf01da 0xb142c183bc81db)) (q (w 0x67422084490896 0x53408780f30c72 0x2fc062876d059e 0x16942b985330b66) (w 0xf1c1df8135075e 0x3411183710b92 0x3b40d6c1e30312 0x47a073c0f101ce))) (q (q (w 0x13e422080710896 0x128c00a8039033a 0x5e42538757042a 0x15040f1830704d6) (w 0x14cc29285c90b4a 0xe40b540ed877e 0x129c3ab82150dc6 0x3b40c4814102f2)) (q (w 0x78c1df85250a66 0x1a0c37c87110e0a 0xdc42a7830701ce 0x264082807e81cf) (w 0x62406281790dd2 0x88c1d780bf0092 0xefc299876d029a 0x6b4024407f83c6)))) (q (q (q (w 0x1fe07380f100fe 0x1fc2e485790101 0x1fe1b882c301ce 0x155c256836b051d) (w 0x20628685090b6e 0x994339824d0496 0xfa426e84170832 0xc54082802081cf)) (q (w 0x13fc2bb81db0e76 0x39c09081250bee 0x15b42a08533093e 0x17241df852b076e) (w 0x5040988307078e 0x82c09f80270312 0x3403e8223099a 0x8603f80f10cd2))) (q (q (w 0x540cd811f00e1 0x142c10a84f90b3a 0x93411d81a30946 0x169419885250a66) (w 0xe7c10f821d0a82 0x17241df8539094e 0x1a0c183854f0a62 0x83a076c7110df2)) (q (w 0x68c0cf841102a2 0xe7c2ed82450a66 0x41421f83d3077e 0x1cec06981b301e6) (w 0x33c2d18013005a 0x4fc03e807b004e 0x4c400685fb016e 0x1c44382867d01da))))) (q (q (q (q (w 0x3c410580210df2 0x34e024802180fe 0x5ea073c3f501cd 0x3d435f81ab0dc6) (w 0x14cc2c580e70e06 0x14ac1db856d0a82 0xf1c2e483bf026a 0x62426682230416)) (q (w 0x10cc03f802101a6 0x1b8c048876481a7 0xefc09a85330b16 0x62412a806d00d2) (w 0x1c1433e832b0092 0x8406986c30e22 0x8603f84330416 0x12608183350201))) (q (q (w 0xcec29c824904e9 0x162c1fd840d0eee 0x19f40248705026a 0x4ac1e9820b0322) (w 0x103408540498042 0x3447e407f8a56 0x4f2010c0210092 0xb5c0de4049820a)) (q (w 0x34e1ec87f68123 0x8fc097806103a5 0x8ec12140ed81e6 0x2fc06480ed073e) (w 0x14cc20a876d0426 0x1c1c0bc83bf0a56 0x88c0c481310dfa 0x3b4128805a81db)))) (q (q (q (w 0x3b607881910042 0x168a07ac3611181 0x1f406781470026 0xe7c36180610346) (w 0x18f43978047094e 0x17ec09d81410dc6 0x1c3c2f7800d0312 0xefc2a0853309ea)) (q (w 0x1c14128867d0b92 0x3b434186f90e32 0x153c10580f10042 0x3b629a86488043) (w 0x21d2057c203015d 0x1cb410340f185fa 0x53c064816c8203 0x5e43ab82150dc6))) (q (q (w 0x982082c23b0207 0x19cc257411f8416 0x7e40f1824d0206 0x150429c81130a62) (w 0xefc29985250b92 0xb3c090c1350b66 0xf844318175013a 0x12f4219820b06e2)) (q (w 0x8409a85b3099a 0x86c1458226825f 0xda429c85310492 0x86c15f413d8612) (w 0x4bc09e416d8a62 0xf9c248412f8042 0xe5c35b413d87da 0x27409083e90dd2))))))))) (q (q (q (q (q (q (q (q (w 0x12f4105887d0022 0x162c2e48541099a 0x3240a24011826a 0x924232839a82f7) (w 0x44057853902da 0x460108433025e 0x203c057c179085d 0x92c0b984ae825f)) (q (w 0x19cc0f1824d085e 0x12ba0d5c265015e 0x9a0d6c241033e 0xf74103821b0186) (w 0x81c01340c38312 0x3c40ddc13f0367 0x3c6008800d0042 0x4f410a817b09cd))) (q (q (w 0x8740f186e3033e 0xe40a780af043e 0x2be0bc84a70eae 0x98c10f821d0359) (w 0x19cc37481e30356 0x8425e8433015e 0x17242a08189099a 0xefc27a85330a4a)) (q (w 0x2be00881350b66 0x4743718141028d 0x2034331828d0072 0x1d943fb84a70eae) (w 0xefc299852502f2 0xe60c481350b16 0x5ee09f8257004d 0x6641e980390132)))) (q (q (q (w 0x3c405780210416 0x540a240118022 0x5e425386e3042a 0x53c0cf84af09ce) (w 0x87c10e82330482 0x4f40c481ab04c6 0xb84446401583c6 0x484045861e815f)) (q (w 0x12f410585ef10fa 0x16cc09e85c90a82 0x44078c1e3026a 0x3c20ccc0210866) (w 0x5fa078c0210866 0xaa442b85f1033a 0x7ac0c48643069e 0x71c220417f83c6))) (q (q (w 0x7ac0d5c2a9033a 0x6641b8801103c6 0x17242a08014835b 0x16cc1df84f50a66) (w 0x3140874015826a 0x45a0e3c189017e 0x139c0a2858706a6 0x5e40bb811789da)) (q (w 0xebc10a821f043a 0x53c0cf80f3038e 0x94415484b50466 0x6b40f1813d002a) (w 0x4d429984f50b66 0x10cc0cc8189077e 0x1b1200ac021097a 0x129a0ccc7130a6a))))) (q (q (q (q (w 0x1c1c0d6c7f70ab2 0x6620e9c1350b16 0x2440e941998bde 0x143c08183d9013a) (w 0x128c10e861f0476 0x14c443e85390226 0x1bf43838179039a 0x1504219820b0d0e)) (q (w 0xefc29985250b92 0x5400881990bde 0x211c19e82048123 0xf841e983ff0506) (w 0x5ac07181088207 0x734253819d0346 0x21409986b10c82 0x6240bc86e300ca))) (q (q (w 0x40c0f582510c86 0x1940bc803f101a 0x5400887b5101e 0x17242e580910312) (w 0x15cc1df85330a4a 0x38e09a858b078e 0x40e09a858b0359 0x40c0e880490131)) (q (w 0x2441f082e107a6 0x1b12024c0e3023a 0xe2081c707007e 0x1cbc33184a305be) (w 0x14942198179007e 0x40c1288107077e 0x5404881890092 0x4262e485cb0022)))) (q (q (q (w 0x1c0c35d832b0579 0x2440c480490212 0x1e2a024c5c90af2 0x68c06781470026) (w 0x1ec012863f0dc6 0x5040bc8757094e 0x1c1c17a86e707c6 0x14cc29281890d0e)) (q (w 0x96183811d077e 0x51c287801901a5 0x129c0a781a30946 0x5e4371872f0eae) (w 0xefc29985250312 0x6608e81350b16 0x640e8807b0201 0x10cc0a0813f004e))) (q (q (w 0x941288107060e 0x17242e5800d00fa 0x8404880150022 0x62012c04901c6) (w 0xfe0c48433007e 0xfc38180790d75 0x94408385790282 0x9408185c90b96)) (q (w 0x62400a801101c6 0x68c05640118122 0x27437180c9028a 0x128c110861f070a) (w 0x1b9c0bc842f042a 0x149410586870e0e 0x78c09e83bf0a66 0x41200ac1350b66)))))) (q (q (q (q (q (w 0x14c43ab81f9043e 0xefc29985250a72 0x1bf43838175013a 0x440e1820b0392) (w 0x5fa012c5ef0042 0x70c0dd404986e2 0x960108011004a 0x128a03cc8b1040d)) (q (w 0x9e421786e3009a 0x1b14343870702f2 0xdc409580f080fb 0x5e437140918022) (w 0x203c4068641008e 0xefc27a8533025e 0x16cc0f1813d0312 0x6ac03e40ad826a))) (q (q (w 0x2b40868767058a 0x14cc29281e3027a 0x3409a85b3077e 0xdc409581330312) (w 0x1f60488011004a 0x8740bb81b50f95 0x71c2e18215043e 0x53c0cf84b501e6)) (q (w 0x78c00a82a904a2 0x82c03e8049059e 0x4d42d983bf0a66 0xdc40958091001a) (w 0x40a00ac0210022 0x27400a80250bde 0xe6a00fc20b003e 0x4400f845f0d9e)))) (q (q (q (w 0x1aea00fc0150042 0x8e200cc6b70032 0xe404c810b0852 0x84008812b07a6) (w 0x81a008c025003e 0x3f41214039874a 0x1cbc10f80470002 0x39404c80390dba)) (q (w 0x5040138019007e 0xefc27a8433027e 0x41c0c481350b16 0x40c2e485cb04a2) (w 0x98400f81890022 0x94010820b002a 0x4612c82dc8003 0x5603f83990cb9))) (q (q (w 0x72c09b80370c71 0x10bc11281a902be 0x324062824d0496 0xebc0c4872f0a66) (w 0x193c29881e3077e 0x82c32d838b0c82 0x874126827c8033 0x17bc29c8135043e)) (q (w 0x64434186f90a62 0x78c00083f70866 0x18e40e581a8803f 0x4f40a6810f01e6) (w 0x16cc05f80c5085e 0xefc09a83af0a66 0x64010c1e30312 0x96111801f0a9e))))) (q (q (q (q (w 0x125201cc54b0edd 0x5dc1eb813706a6 0x57c27382150a1e 0x8cc079819f038e) (w 0x13d42d984550482 0x98c10f821d0a66 0x78c01083bf026a 0x62401286830df2)) (q (w 0xfdc2198019003e 0x85200cc0010a9e 0x45a00fc0c902ee 0xe432e4025833e) (w 0x63201cc3bf0042 0xcc401fc24d08b6 0x1a0c2e485390b4a 0x87c10e87110df2))) (q (q (w 0xfdc21981910a62 0x6419c812b099a 0x64406d40478002 0x55a023c0470093) (w 0x400c8047001a 0x11e21281ae8033 0xaaa03ec11b11a9 0x11ec37082070162)) (q (w 0x169410588d5081a 0xd8c202407f8b92 0x112c03f4091884e 0x1fe23884650122) (w 0x6fc46a82f7008d 0x1f2023c16902c6 0x62203ec6790122 0x11c00c800100fe)))) (q (q (q (w 0x400c820b00fa 0x6ec00c40478cd2 0xcba03ec6690746 0x5ec0c480010326) (w 0x11c09a85b300fa 0x42a023c6690032 0x400c8047083e 0x1f623a8470808f)) (q (w 0x5d42cf407f808e 0x400c807f02c2 0x1f2203fc0470f7e 0x78c31c849501e6) (w 0xd62048c1350b66 0x65a04cc14b05c2 0x84131821d043e 0x4d42d983bf09ea))) (q (q (w 0x7c24a835303c6 0x98404c81e30332 0xefc09a85330b66 0x5d404e847507a6) (w 0x82c00c804700fe 0x21ec15d830a8133 0x27600080190132 0x61408a800706cd)) (q (w 0x1ee40ec89150762 0x153428282890582 0x5d404e843b06f6 0x641058099083e) (w 0x26603f8001008e 0xf4c222819d0121 0xc0404c82db00fe 0x64c321407f8132))))))) (q (q (q (q (q (q (w 0x4d42d9818902fe 0x44c10e80ee8123 0x4f434385310a72 0x21fc04f409983c6) (w 0x244000409d808e 0x53c0124091808e 0x87410f82410466 0x7c09e803904c6)) (q (w 0x4d429984f50b66 0x4740f18189077e 0xfdc219809d0122 0x262012c0470002) (w 0x41fb84330bde 0x17242a08047097a 0x24600c81350b66 0x45a012c07f0049))) (q (q (w 0x8cc09e8241029e 0x98c10e821f003e 0xe429984f50b66 0x10cc09983bf026a) (w 0x11c1fb81e30312 0x404880250362 0xcc4125803e804b 0x1c4c29c85310226)) (q (w 0x16942a086870dfa 0xfdc21985ef0b92 0x400c8469097a 0x6ba01fc0250416) (w 0x9ba023c00b0726 0x237c023807f86ca 0x24619c8469015e 0x1094166816300f9)))) (q (q (q (w 0x49c3b382db035e 0x1da03ec33908d2 0xce403f80070016 0xfc006809100fa) (w 0x9410580010032 0x1c0968110800f 0x400c80250672 0x185c090808a8003)) (q (w 0x16cc0f1813d0416 0x1c2c25e8001026a 0x17242a0819110fa 0xe9c3e540078002) (w 0x7340af8177030e 0x93439a87290226 0x141c15080df0496 0x78c09e8007034a))) (q (q (w 0x14942e485410416 0x133409a85b3077e 0x2e0a780de800f 0x934062817304d9) (w 0xdc13981cd0496 0x5940d285070542 0x16cc09e85250046 0x14cc0f1801f026a)) (q (w 0x19a40c48001077e 0x661df85250016 0xe4405a81ff0595 0x7e00c80010416) (w 0x9a42a4877f0799 0xe6c225857e804b 0xdda012c0250492 0x18ec385403f8632))))) (q (q (q (q (w 0x14940c8805d05d6 0xeda03bc001077e 0x1741fe822301ce 0x16fc2a084cd0032) (w 0x15b41df85250b92 0x1dc0118189078e 0x1cd4381407d8002 0x149403b802300fa)) (q (w 0x6da03bc001077e 0x15940418033030e 0x161c0bb820d02de 0xa040e6818d02be) (w 0x1e8410e824d09da 0x14e425981130df2 0x149400581910a62 0x17241df85410b4a))) (q (q (w 0xfdc00c80010416 0x8e2019c08900ee 0x13203ec07b0232 0x105c040404d818a) (w 0x16fc1fe8093076e 0x88c1e3856d0b92 0x14940d281cd02e6 0x994126824b077e)) (q (w 0xfd42e485410446 0x6241fb84cd0016 0x1fe01183bf0a4a 0xe9c03884d50dc9) (w 0x13e40b784390076 0x93427684e70b0e 0xee34186f90496 0xec132820d0d1d)))) (q (q (q (w 0x5043b4817302ee 0x69403f80b7039a 0x150429284f51036 0x153c2e483bf0786) (w 0x8c00c807707ee 0xeba038c0010066 0x1360a884e7009a 0x1a40b9824b049a)) (q (w 0x3ec1cf872f00da 0x17dc3ec807d0d7e 0x49435a86570282 0x624038867b0de2) (w 0x1dc2a780010066 0x92407440338416 0x98401f816d0a72 0x7c1ef80190416))) (q (q (w 0x50a01fc0010066 0xe9c09c4025804a 0x1f6435f84d50dc2 0xf0c40d80250e12) (w 0x7c1e98019007e 0x992012c0010066 0xe6c124868f0e2e 0x13d440d85290896)) (q (w 0x17241df83c30a82 0xf4c0128023034a 0x640008033003e 0x9639a8706803f) (w 0x14942f780338e1a 0xfe000801f077e 0xdc0c382ef0a41 0x8340b782470872)))))) (q (q (q (q (q (w 0x73428c850f02ee 0x1fcc3b4815f09ce 0x93410f870d0dfa 0x149440d82810496) (w 0x55429c85310bde 0x642e483bf0786 0xfc1fb8001003e 0x1c4c38a87088033)) (q (w 0x66000801f0032 0x51c05f80fd009d 0x143c5803505b2 0x1bf418382d50dce) (w 0xeba002c061019e 0x544131824b0342 0x21ac034844f0086 0x5dc38380050d8a))) (q (q (w 0x7340b2873502e6 0x1c4c0f582f50c7e 0x169401181a50dfa 0x149400584f50b92) (w 0x400f8189077e 0x9c09d81330282 0x8c38a8019027e 0x101a002c0190002)) (q (w 0xa540d7400b8a06 0x7e1d380a48033 0xae414b84630ab9 0xcfc2f48239019e) (w 0xf2c0e8861500c2 0x149409887350ed2 0x8c002811f077e 0x13201ac0010cd2)))) (q (q (q (w 0xde00b806902e6 0xe7c33986e90d76 0x93412587350ed2 0x1494111818900b6) (w 0xfe01181a5077e 0x16c01a87350e51 0x8c1df8525007e 0x3da01ac0010cd2)) (q (w 0x8e40b884210016 0x6941e1881b073e 0x20bc240400b8046 0xc7416284370896) (w 0x17242df833f00f6 0xda01fc3c31036 0x1da41cf86310c46 0x16c126824f0496))) (q (q (w 0x2c2f2803f0f8e 0x47c1118035034a 0xefc29280230312 0x2e0008669000a) (w 0xd61df852500b9 0x78c01bc2630541 0x1bac11c403f8042 0x112c02881b8809b)) (q (w 0x96424580430696 0x5c03481730076 0x1da41cf849300c2 0x7c361804d03ae) (w 0x9c01a83f7007e 0x17ec05b813f0282 0x206c00586f90f42 0xf0c1e4852509ea))))) (q (q (q (q (w 0x43348023077e 0x47c002854f008a 0x3a40ba82be8017 0xe4405a81fd03fe) (w 0x81c0ba82b0803f 0x107c0c7825d08d6 0xd442ee83dc804f 0x7a013c41f004e)) (q (w 0x410583df000e 0x410580270016 0x652003c00b000a 0x1402280c70042) (w 0x62400583bf0a66 0x78c01b81e3000e 0x7e00380010046 0x2d40fe80ab0919))) (q (q (w 0x82c1ef801f0722 0x1c006800b0002 0x30c13d837a8043 0x1c010841f003e) (w 0xca003c0050016 0x400383bf0a4a 0x1c54012400b8bde 0x1c1df85250046)) (q (w 0x122005c00b0002 0x5cc1cf401f800e 0x106c13b84ac8043 0x92c27685930b76) (w 0x1314010872f049a 0x16fc34386fd07fa 0x1c540d282230b92 0xfdc23b82230072)))) (q (q (q (w 0x1c002854f0016 0x8600f80010046 0x8c01087150e31 0x7e00f8001000e) (w 0x1a1c126845d0a51 0xbb42f785390e1a 0x87410f88cb035e 0x11dc1e1881b0a62)) (q (w 0x1c002806307a6 0x400f820b0016 0x4fc1a081b28043 0x112c43d871505ea) (w 0x8c1e1881b0a52 0x82c03183d30042 0x2c0008007000a 0x160538001803e))) (q (q (w 0x153c32d80090051 0x1e000866900be 0x19a40038001011d 0x16f4179819a800f) (w 0xf5c24884bf08f6 0x13b411d85870b42 0x169429285b30a2a 0x92c126822b0a82)) (q (w 0x14c42e483bf026a 0x944297400b8a72 0x2a4095401f8cba 0x10cc025800b0cae) (w 0x41fb86410c9e 0x7c2a780070cb6 0x153c003865b0096 0x149412580528017)))))))) (q (q (q (q (q (q (w 0xfdc1df85390a62 0x19540d2864f0c82 0x153c00380010016 0x73c0d180028017) (w 0xc7c06580610a02 0xaac1dd82830036 0x155404d81670c9a 0x19407583570782)) (q (w 0x19043f487b50012 0x15b4003804b0312 0x2c1df8525078e 0x6e2a780010c8a) (w 0x103404b83230b79 0x10c42038801005e 0x1764162802a803f 0x1fa4032801f07a6))) (q (q (w 0x73403081710262 0xefc29281a50cae 0xefc29280071006 0x1914005801b0caa) (w 0x332003c54f0002 0x7e1a883bb0506 0x196c00380dd0015 0x35407a40218a9e)) (q (w 0xada011c14b0aaa 0x7dc22985270456 0x8c32683b30be2 0x76c07980a30042) (w 0x197412882a90c02 0x1fa43da800900b2 0x15040d2864f0cb6 0x2c00d86550b92)))) (q (q (q (w 0x1c2a780010c8a 0x1c0478668800f 0xd5c06040078002 0x34440880310252) (w 0x341fc87211026 0x1fa411a80650f6a 0x2e0b387b48013 0xe3200dc257000d)) (q (w 0x1dfc07f82d10666 0xf1c2bd84a505e2 0x195c1d988570be2 0x7ac128854f0c9e) (w 0x10cc183834f0036 0x190c3da87e90312 0x204a00dc6690016 0x21bc46f8047017a))) (q (q (w 0x24005801b0672 0x34003826107f2 0xd8413f400b8cd2 0x564186401b83da) (w 0xfe40a5801b02b6 0x15c00c401b86d2 0x123200cc357063e 0x8d4145401b8036)) (q (w 0x1fa40a580868043 0x103c20180b28047 0x2e410c872706ae 0x2c40981ed01a2) (w 0x8411a80650262 0xfe433480230fd2 0x62012c261000e 0x19a4032802500ea))))) (q (q (q (q (w 0x694226869a8033 0x116416284e0804b 0x69413083f9101e 0x149440180610caa) (w 0x1c334800d077e 0x190a013c54f0016 0x16f40e08323003e 0x237c203840d050a)) (q (w 0x15b42928171004e 0xf1c1df839f0b4a 0x62400383510b92 0x19540d286570cd2) (w 0x1ca00fc54f0016 0x195c00683df0036 0x5c0a3401b8caa 0x3f42928803039a))) (q (q (w 0x20c401285d301fe 0x8400c81eb0492 0x7c01186430036 0x1fa43da8065010a) (w 0x1c13083f9060e 0x69432b86410cd2 0x2e2a7800b0caa 0x112c162829d10d1)) (q (w 0x204a00bc3b908b2 0x139402b846f001e 0x19440d28017040e 0x341fc880f0012) (w 0x194243833f0fd2 0x107c1c3837a8013 0x9843f48009001f 0x1e33480070016)))) (q (q (q (w 0x1c002c25f0009 0x153c32b80ed000f 0x1c00080ba8013 0x1512004c00904be) (w 0x97c2a780070652 0x26000800900be 0x13c42eb81bd0f39 0xa401680d9045e)) (q (w 0x153c322865b0012 0x228c470400b8002 0x2541a882390842 0x4200bc009000e) (w 0x17bc32e801704b6 0x153c322800b0302 0x1aa008c0090002 0x7cc02940178a9e))) (q (q (w 0x13427885390a62 0x2400083c90f22 0x6941fb864f0c82 0x2c0088017003a) (w 0x8b4298400b8a9e 0x2e2a7800b0023 0x153c00581490021 0x192419685208017)) (q (w 0x2c2a780070bce 0x73a005c54f038a 0x140400181a300d2 0x149436980a10196) (w 0xf1c1df81230ada 0xa400981890002 0x190400086450cb6 0x194c00580070c92)))))) (q (q (q (w 0x2c3f480eb0a9e 0x69437d830e8007 0x34003865106a2 0x16422881ea8023) (w 0x4e004854f0cb6 0xd440088183080d 0x98c2958015081a 0x432280090026)) (q (w 0xe7a008c54f0cb6 0x93412585150316 0xefc292852b02ba 0x28c09b4013834a) (w 0x1804034806d0a2e 0x8ac3b4817d0542 0x740d2801304c6 0x190432d80010022))) (w 0xefc29283f70c9e 0x2c003854f0c92 0x38006 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,55),(1,2031774),(2,159),(3,207),(4,240),(6,1761313),(7,136905372786841),(30,1612416774937829446),(32,517972787932479526),(42,9335174030107010637969),(44,139104395444257),(47,12214255649),(50,10604380193),(51,69521278372140895469199390),(60,9187564045425337655449),(70,9187564043223227007144),(107,113254932422687),(112,284757342565075569891080462346),(124,1630371791766306861),(169,68727195131957),(178,166041959538702),(192,8892371075658583056529),(196,704545),(202,9335174030106943537182),(211,1630361895557521419),(243,36272091640008663909163026),(245,138549069316129),(259,16711778457),(280,9187564043223428407410),(336,7181140018),(440,15436898419),(474,517970588104056911),(479,432),(481,416),(484,424),(567,136905372311697),(568,129758144512172),(612,481935193746874447),(658,3547439),(710,3481959),(736,8486430102296889712670),(740,413),(768,7181139994),(801,119857371365409),(808,128653464518689),(820,32),(982,8633787858466026315806),(986,10604478497),(1012,10604445729),(1030,113260301500449),(1031,126454441230369),(1037,3416427),(1131,1085496718383489169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2388961 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0xa005c1a701c1 0x190a008c00900f2 0x203c0b28011076a 0xefc29283710fd2) (w 0x19a406b806f0312 0x1540ca4013800e 0x1fa41b88010802b 0x3403340118cd2)) (q (w 0x2c150400d800e 0x1eb4020815301f2 0x94400680110ca2 0x1ed403280150cba) (w 0x194c324864f0012 0x4c1e1881b0b82 0xc3348189000e 0x19a400787e88017))) (q (q (w 0x2e00180090016 0x8c423781810119 0x235c01e8470801b 0xa1c103846108de) (w 0x1c40683c90b1a 0x17c3f4800d101e 0xc032800b0002 0x3633481890012)) (q (w 0x79a007c3a50f69 0x3c32184d10992 0x194430082a10146 0x172412885cb001a) (w 0x1fa4103805903d6 0x19a40c4800b101a 0x1c0008003097a 0x50012)))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h24 h29 h32 h48 h55 h59 h61 h95 h96 h97 h108 h110 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u93 := (R u29 Z1447 29)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u106 := (R u110 (R u108 (R u98 Z2154 98) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2388961 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1322 82),Z2623,Z3919⟩,⟨(R Z347 u87 87),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u106 106),(R (R Z2906 u119 119) u128 128),Z4012⟩,⟨Z645,(R u110 (R u98 Z1948 98) 110),Z3427,Z4153⟩,⟨Z952,(R u108 Z2257 108),Z3763,Z952⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1400 32),Z2679,Z3940⟩,⟨(R u1 Z421 1),Z1790,Z2966,Z4079⟩,⟨(R Z748 u31 31),(R (R Z2010 u111 111) u119 119),Z3540,(R Z748 u31 31)⟩,⟨(R u29 Z1032 29),(R (R Z2328 u111 111) u125 125),Z3817,(R u29 Z1032 29)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z3961⟩,⟨Z513,(R u108 (R u98 Z1840 98) 108),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4111⟩,⟨(R u48 (R u32 Z797 32) 48),Z2053,Z3614,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u82 Z1113 82),(R u63 Z2399 63),Z3860,(R u82 Z1113 82)⟩⟩,⟨⟨Z300,(R (R u95 (R (R Z1600 u87 87) u93 93) 95) u96 96),Z2782,Z3991⟩,⟨Z555,Z1892,Z3318,Z4129⟩,⟨(R u82 Z902 82),Z2109,Z3686,(R u82 Z902 82)⟩,⟨(R u29 Z1247 29),(R Z2538 u97 97),Z3886,(R u29 Z1247 29)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1334 82),(R (R Z2645 u119 119) u123 123),Z3926⟩,⟨Z385,Z1764,(R Z2911 u128 128),Z4016⟩,⟨Z653,Z1959,Z3488,Z4158⟩,⟨(R u18 Z972 18),(R (R u108 (R Z2270 u106 106) 108) u112 112),Z3784,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1411 32),Z2690,Z3947⟩,⟨(R u65 Z437 65),(R Z1795 u97 97),Z2978,Z4091⟩,⟨(R u95 Z758 95),Z2017,Z3560,(R u95 Z758 95)⟩,⟨Z1059,(R u110 Z2375 110),Z3829,Z1059⟩⟩,⟨⟨(R u65 Z237 65),Z1500,(R (R Z2752 u119 119) u125 125),Z3969⟩,⟨Z532,Z1866,(R u108 Z3111 108),Z4116⟩,⟨Z814,Z2064,Z3618,Z814⟩,⟨Z1126,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3868,Z1126⟩⟩,⟨⟨(R u23 Z316 23),(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),Z2789,Z3996⟩,⟨Z562,(R Z1900 u97 97),Z3325,Z4141⟩,⟨(R u82 Z910 82),(R (R Z2115 u97 97) u106 106),Z3718,(R u82 Z910 82)⟩,⟨Z1265,(R u34 (R u18 Z2557 18) 34),Z3899,Z1265⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1364 u31 31) u59 59),Z2654,Z3932⟩,⟨Z401,Z1770,(R (R Z2934 u59 59) u61 61),Z4040⟩,⟨(R Z669 u93 93),(R Z1983 u55 55),Z3495,Z4163⟩,⟨(R u82 Z999 82),Z2294,Z3794,(R u82 Z999 82)⟩⟩,⟨⟨Z185,Z1424,Z2699,Z3953⟩,⟨(R u65 Z449 65),(R u34 Z1811 34),Z2992,Z4099⟩,⟨Z777,(R u48 Z2025 48),Z3575,Z777⟩,⟨Z1076,(R (R u110 (R Z2381 u106 106) 110) u112 112),Z3835,Z1076⟩⟩,⟨⟨Z247,(R u32 (R u29 Z1504 29) 32),Z2761,Z3974⟩,⟨Z541,Z1875,(R (R (R Z3200 u46 46) u61 61) u64 64),Z4120⟩,⟨(R u18 (R u1 Z838 1) 18),Z2077,Z3633,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3878,(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z322,(R u34 (R u1 Z1668 1) 34),Z2802,Z4004⟩,⟨Z612,(R u34 Z1911 34),Z3335,Z4145⟩,⟨Z917,(R (R Z2191 u44 44) u59 59),Z3735,Z917⟩,⟨(R Z1287 u93 93),(R u98 (R u82 Z2583 82) 98),Z3908,(R Z1287 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1391 u123 123),Z2665,Z3936⟩,⟨Z405,Z1780,(R (R Z2960 u123 123) u125 125),Z4046⟩,⟨(R u110 Z706 110),(R (R Z2005 u111 111) u119 119),Z3531,Z4167⟩,⟨(R u82 Z1009 82),(R Z2302 u61 61),Z3806,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1442 u96 96),(R (R Z2726 u55 55) u61 61),Z3957⟩,⟨Z486,(R u98 Z1829 98),(R Z3015 u106 106),Z4107⟩,⟨(R u48 Z792 48),Z2041,Z3594,(R u48 Z792 48)⟩,⟨(R Z1100 u24 24),(R u63 (R u48 Z2392 48) 63),Z3848,(R Z1100 u24 24)⟩⟩,⟨⟨Z287,Z1545,Z2776,Z3978⟩,⟨Z546,Z1882,(R u110 Z3223 110),Z4125⟩,⟨(R u82 (R u65 Z864 65) 82),Z2088,Z3661,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1229 u87 87) u96 96),Z2512,Z3882,(R (R Z1229 u87 87) u96 96)⟩⟩,⟨⟨Z333,(R u34 (R Z1729 u2 2) 34),(R (R Z2880 u55 55) u64 64),Z4008⟩,⟨(R u29 Z632 29),(R u98 Z1937 98),Z3382,Z4149⟩,⟨(R u23 Z935 23),(R u108 Z2198 108),Z3758,(R u23 Z935 23)⟩,⟨(R u18 Z1299 18),(R (R Z2615 u55 55) u59 59),Z3915,(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1323 82),Z2636,Z3920⟩,⟨(R Z349 u87 87),Z1746,(R (R Z2907 u119 119) u128 128),Z4013⟩,⟨Z646,(R u110 (R u98 Z1949 98) 110),Z3428,Z4154⟩,⟨Z963,(R u108 Z2258 108),Z3764,Z963⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1401 32),Z2680,Z3941⟩,⟨(R u1 Z423 1),Z1791,Z2968,Z4081⟩,⟨(R Z749 u31 31),Z2011,Z3542,(R Z749 u31 31)⟩,⟨(R u29 (R u23 Z1037 23) 29),(R u110 Z2363 110),Z3823,(R u29 (R u23 Z1037 23) 29)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R u29 Z1470 29) u31 31) u61 61),(R Z2749 u119 119),Z3962⟩,⟨Z522,(R u98 Z1841 98),(R (R Z3093 u59 59) u64 64),Z4112⟩,⟨Z804,Z2056,Z3615,Z804⟩,⟨(R u82 Z1115 82),(R u63 Z2401 63),Z3861,(R u82 Z1115 82)⟩⟩,⟨⟨(R u23 Z308 23),(R u32 Z1618 32),Z2783,Z3993⟩,⟨Z556,Z1893,Z3319,Z4130⟩,⟨(R u82 Z906 82),(R (R Z2111 u97 97) u106 106),Z3697,(R u82 Z906 82)⟩,⟨(R u29 Z1248 29),(R Z2539 u97 97),Z3895,(R u29 Z1248 29)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1341,(R (R Z2646 u119 119) u123 123),Z3928⟩,⟨Z386,Z1765,Z2912,Z4036⟩,⟨Z657,Z1962,Z3489,Z4160⟩,⟨(R u18 Z974 18),(R (R u108 (R Z2271 u106 106) 108) u112 112),Z3787,(R u18 Z974 18)⟩⟩,⟨⟨Z139,(R u32 Z1412 32),Z2691,Z3949⟩,⟨(R u65 Z443 65),(R Z1796 u97 97),Z2989,Z4093⟩,⟨(R u95 Z764 95),(R u48 Z2019 48),Z3561,(R u95 Z764 95)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R u110 (R Z2376 u106 106) 110) u112 112),Z3830,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨(R u65 Z238 65),(R u32 (R u29 Z1501 29) 32),Z2753,Z3970⟩,⟨Z533,Z1867,(R (R Z3119 u123 123) u128 128),Z4117⟩,⟨(R (R Z829 u96 96) u112 112),Z2065,Z3619,(R (R Z829 u96 96) u112 112)⟩,⟨(R u23 Z1141 23),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3873,(R u23 Z1141 23)⟩⟩,⟨⟨(R u23 Z317 23),(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),Z2793,Z3997⟩,⟨Z565,(R Z1903 u97 97),Z3327,Z4142⟩,⟨(R u82 Z912 82),(R u34 Z2125 34),Z3719,(R u82 Z912 82)⟩,⟨Z1271,(R u34 (R u18 Z2560 18) 34),Z3901,Z1271⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1366 u31 31) u59 59),Z2655,Z3933⟩,⟨Z402,Z1777,(R (R Z2935 u59 59) u61 61),Z4043⟩,⟨(R Z670 u93 93),(R Z1984 u55 55),Z3496,Z4164⟩,⟨(R u82 Z1000 82),(R (R Z2297 u46 46) u61 61),Z3800,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1428,Z2700,Z3954⟩,⟨(R u65 Z450 65),(R u98 Z1826 98),Z2995,Z4103⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2028 48),Z3579,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u18 Z1081 18),(R u63 (R u48 Z2385 48) 63),Z3837,(R u18 Z1081 18)⟩⟩,⟨⟨Z275,(R u29 Z1507 29),Z2762,Z3975⟩,⟨Z543,Z1877,(R (R (R Z3201 u46 46) u61 61) u64 64),Z4121⟩,⟨(R u18 (R u1 Z840 1) 18),Z2080,Z3639,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2488,Z3879,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨Z328,(R u34 (R u1 Z1669 1) 34),Z2804,Z4005⟩,⟨Z618,(R u34 Z1917 34),Z3337,Z4146⟩,⟨(R u23 Z922 23),(R (R Z2193 u44 44) u59 59),Z3739,(R u23 Z922 23)⟩,⟨Z1288,(R u98 (R u82 Z2586 82) 98),Z3912,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1394,Z2670,Z3937⟩,⟨Z406,Z1781,(R (R Z2961 u123 123) u125 125),Z4047⟩,⟨Z718,(R Z2006 u111 111),Z3536,Z718⟩,⟨Z1021,(R u110 Z2307 110),Z3809,Z1021⟩⟩,⟨⟨(R u1 Z207 1),(R u29 Z1452 29),Z2732,Z3958⟩,⟨Z497,(R u108 (R u98 Z1836 98) 108),(R Z3017 u106 106),Z4108⟩,⟨(R u48 (R u32 Z793 32) 48),Z2043,Z3595,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u82 Z1103 82),(R u63 Z2394 63),Z3849,(R u82 Z1103 82)⟩⟩,⟨⟨Z288,Z1546,Z2778,Z3979⟩,⟨Z548,Z1886,(R (R Z3225 u125 125) u128 128),Z4126⟩,⟨(R u82 (R u65 Z866 65) 82),Z2102,Z3665,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1235,Z2513,Z3883,Z1235⟩⟩,⟨⟨Z335,(R u98 Z1735 98),(R (R (R Z2881 u24 24) u55 55) u64 64),Z4009⟩,⟨(R u29 Z634 29),(R u98 Z1938 98),Z3384,Z4150⟩,⟨(R u23 Z936 23),(R u108 Z2200 108),Z3759,(R u23 Z936 23)⟩,⟨(R u18 Z1306 18),(R (R Z2616 u55 55) u59 59),Z3916,(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1325 82),(R (R Z2641 u119 119) u123 123),Z3921⟩,⟨Z353,Z1752,(R (R Z2909 u119 119) u128 128),Z4014⟩,⟨Z648,(R u98 Z1950 98),Z3464,Z4156⟩,⟨(R Z964 u87 87),(R u108 Z2259 108),Z3765,(R Z964 u87 87)⟩⟩,⟨⟨(R u65 Z128 65),Z1403,Z2681,Z3942⟩,⟨(R u1 Z424 1),Z1792,Z2971,Z4083⟩,⟨(R u95 Z753 95),(R u48 Z2013 48),Z3543,(R u95 Z753 95)⟩,⟨(R u29 (R u23 Z1038 23) 29),(R u110 Z2364 110),Z3826,(R u29 (R u23 Z1038 23) 29)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z2750 u119 119) u125 125),Z3964⟩,⟨Z528,Z1852,(R (R (R Z3094 u44 44) u59 59) u64 64),Z4113⟩,⟨Z805,(R Z2059 u112 112),Z3616,Z805⟩,⟨(R u82 Z1120 82),(R u63 Z2402 63),Z3864,(R u82 Z1120 82)⟩⟩,⟨⟨(R u23 Z310 23),(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),Z2787,Z3994⟩,⟨Z557,Z1894,Z3321,Z4131⟩,⟨(R u82 Z907 82),(R (R Z2112 u97 97) u106 106),Z3704,(R u82 Z907 82)⟩,⟨(R u29 Z1254 29),Z2541,Z3896,(R u29 Z1254 29)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1343,Z2647,Z3929⟩,⟨Z393,Z1766,Z2932,Z4038⟩,⟨Z659,(R Z1979 u55 55),Z3491,Z4161⟩,⟨(R u18 Z985 18),(R (R u108 (R Z2275 u106 106) 108) u112 112),Z3789,(R u18 Z985 18)⟩⟩,⟨⟨Z172,(R u32 Z1413 32),Z2696,Z3950⟩,⟨(R u65 Z446 65),Z1799,Z2990,Z4095⟩,⟨(R u95 Z767 95),(R u48 Z2020 48),Z3572,(R u95 Z767 95)⟩,⟨(R (R Z1071 u87 87) u93 93),(R (R u110 (R Z2377 u106 106) 110) u112 112),Z3831,(R (R Z1071 u87 87) u93 93)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 (R u29 Z1502 29) 32),Z2755,Z3971⟩,⟨Z534,Z1868,Z3177,Z4118⟩,⟨(R u18 (R u1 Z833 1) 18),Z2070,Z3620,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3874,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u23 Z319 23),(R u34 (R u1 Z1663 1) 34),Z2794,Z3998⟩,⟨Z593,Z1905,Z3328,Z4143⟩,⟨(R u82 Z914 82),Z2170,Z3722,(R u82 Z914 82)⟩,⟨Z1277,(R u34 (R u18 Z2561 18) 34),Z3906,Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1367 u31 31) u59 59),Z2656,Z3934⟩,⟨Z403,Z1778,(R (R Z2938 u59 59) u61 61),Z4044⟩,⟨(R u110 Z701 110),Z1985,Z3498,Z4165⟩,⟨(R u82 Z1007 82),(R (R Z2299 u46 46) u61 61),Z3801,(R u82 Z1007 82)⟩⟩,⟨⟨Z194,Z1430,(R (R Z2722 u55 55) u61 61),Z3955⟩,⟨(R u65 Z452 65),(R u108 (R u98 Z1827 98) 108),Z2998,Z4104⟩,⟨(R u48 Z790 48),(R u48 Z2031 48),Z3589,(R u48 Z790 48)⟩,⟨(R u18 Z1083 18),(R u63 (R u48 Z2388 48) 63),Z3841,(R u18 Z1083 18)⟩⟩,⟨⟨Z276,(R u29 Z1510 29),Z2767,Z3976⟩,⟨Z544,Z1880,(R u110 Z3220 110),Z4122⟩,⟨(R u82 (R u65 Z859 65) 82),Z2083,Z3642,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1224,Z2499,Z3880,Z1224⟩⟩,⟨⟨Z330,(R u34 Z1719 34),Z2805,Z4006⟩,⟨(R u29 Z628 29),(R u98 Z1932 98),Z3339,Z4147⟩,⟨(R u23 Z924 23),(R (R Z2195 u44 44) u59 59),Z3741,(R u23 Z924 23)⟩,⟨(R u18 Z1293 18),(R u98 (R u82 Z2587 82) 98),Z3913,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 Z1395 32),Z2671,Z3938⟩,⟨(R u1 Z417 1),Z1782,(R (R Z2964 u123 123) u125 125),Z4048⟩,⟨Z724,(R (R Z2008 u111 111) u119 119),Z3538,Z724⟩,⟨Z1023,(R u110 Z2309 110),Z3813,Z1023⟩⟩,⟨⟨(R u1 Z211 1),(R u29 Z1453 29),Z2736,Z3959⟩,⟨(R (R Z510 u66 66) u106 106),(R u98 Z1837 98),Z3071,Z4109⟩,⟨(R u48 Z795 48),Z2044,Z3596,(R u48 Z795 48)⟩,⟨(R u82 Z1107 82),(R u63 Z2396 63),Z3854,(R u82 Z1107 82)⟩⟩,⟨⟨Z289,(R (R Z1547 u93 93) u96 96),Z2779,Z3980⟩,⟨Z551,Z1887,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4127⟩,⟨(R u18 Z891 18),Z2103,Z3668,(R u18 Z891 18)⟩,⟨(R u29 Z1236 29),Z2525,Z3884,(R u29 Z1236 29)⟩⟩,⟨⟨Z341,(R u98 Z1737 98),(R (R (R Z2883 u24 24) u55 55) u64 64),Z4010⟩,⟨(R u29 Z637 29),(R u110 (R u98 Z1942 98) 110),Z3385,Z4151⟩,⟨Z941,Z2211,Z3761,Z941⟩,⟨(R u82 Z1316 82),(R (R Z2619 u55 55) u59 59),Z3917,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1332 82),(R (R Z2642 u119 119) u123 123),Z3923⟩,⟨Z380,Z1763,(R (R Z2910 u119 119) u128 128),Z4015⟩,⟨Z651,Z1958,Z3465,Z4157⟩,⟨(R Z966 u87 87),(R u108 Z2269 108),Z3774,(R Z966 u87 87)⟩⟩,⟨⟨(R u65 Z129 65),Z1404,Z2682,Z3944⟩,⟨(R u1 Z426 1),(R Z1794 u97 97),Z2977,Z4088⟩,⟨(R u95 Z756 95),(R u48 Z2016 48),Z3553,(R u95 Z756 95)⟩,⟨(R u29 Z1043 29),(R u110 Z2365 110),Z3828,(R u29 Z1043 29)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R u29 Z1473 29) u31 31) u61 61),(R Z2751 u125 125),Z3967⟩,⟨Z531,Z1854,(R (R (R Z3096 u44 44) u59 59) u64 64),Z4114⟩,⟨Z808,(R Z2063 u112 112),Z3617,Z808⟩,⟨(R u82 Z1121 82),(R u48 Z2444 48),Z3866,(R u82 Z1121 82)⟩⟩,⟨⟨(R u23 Z314 23),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2788,Z3995⟩,⟨Z558,Z1898,Z3323,Z4132⟩,⟨(R u82 Z909 82),(R (R Z2114 u97 97) u106 106),Z3716,(R u82 Z909 82)⟩,⟨Z1259,(R u34 (R u18 Z2551 18) 34),Z3897,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1363 u31 31) u59 59),Z2652,Z3930⟩,⟨Z400,Z1769,(R (R Z2933 u59 59) u61 61),Z4039⟩,⟨(R Z665 u93 93),(R Z1982 u55 55),Z3493,Z4162⟩,⟨(R u82 Z997 82),Z2276,Z3792,(R u82 Z997 82)⟩⟩,⟨⟨Z184,Z1423,Z2697,Z3951⟩,⟨(R u65 Z447 65),(R u34 Z1802 34),Z2991,Z4097⟩,⟨(R Z772 u111 111),Z2021,Z3574,(R Z772 u111 111)⟩,⟨(R (R Z1075 u87 87) u93 93),(R (R u110 (R Z2378 u106 106) 110) u112 112),Z3833,(R (R Z1075 u87 87) u93 93)⟩⟩,⟨⟨Z244,(R u32 (R u29 Z1503 29) 32),Z2757,Z3973⟩,⟨Z539,Z1874,(R (R Z3199 u61 61) u64 64),Z4119⟩,⟨(R u18 (R u1 Z836 1) 18),Z2076,Z3632,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3875,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u23 Z320 23),(R u34 (R u1 Z1666 1) 34),Z2795,Z4002⟩,⟨(R u108 Z600 108),(R u34 Z1906 34),Z3333,Z4144⟩,⟨(R u82 (R Z916 u66 66) 82),Z2185,Z3733,(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1282 u93 93),(R u98 (R u82 Z2577 82) 98),Z3907,(R Z1282 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u95 Z1368 95),Z2664,Z3935⟩,⟨Z404,Z1779,(R (R Z2959 u123 123) u125 125),Z4045⟩,⟨Z702,Z1997,Z3505,Z4166⟩,⟨(R u82 Z1008 82),(R (R Z2300 u46 46) u61 61),Z3803,(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1436,(R (R Z2724 u55 55) u61 61),Z3956⟩,⟨Z455,(R u98 Z1828 98),Z3004,Z4106⟩,⟨(R u32 Z791 32),Z2040,Z3591,(R u32 Z791 32)⟩,⟨(R u18 Z1094 18),(R u63 (R u48 Z2390 48) 63),Z3847,(R u18 Z1094 18)⟩⟩,⟨⟨Z277,(R u32 Z1516 32),Z2768,Z3977⟩,⟨Z545,Z1881,(R u110 Z3222 110),Z4123⟩,⟨(R u82 (R u65 Z862 65) 82),Z2086,Z3644,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1227,Z2511,Z3881,Z1227⟩⟩,⟨⟨Z331,(R u34 Z1720 34),Z2859,Z4007⟩,⟨(R u29 Z630 29),(R u110 (R u98 Z1936 98) 110),Z3341,Z4148⟩,⟨(R u23 Z934 23),(R Z2196 u59 59),Z3756,(R u23 Z934 23)⟩,⟨(R u18 Z1297 18),Z2594,Z3914,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u32 Z1399 32),Z2678,Z3939⟩,⟨(R u1 Z420 1),Z1789,Z2965,Z4049⟩,⟨(R Z747 u31 31),(R (R Z2009 u111 111) u119 119),Z3539,(R Z747 u31 31)⟩,⟨(R u29 (R u23 Z1025 23) 29),Z2320,Z3816,(R u29 (R u23 Z1025 23) 29)⟩⟩,⟨⟨(R u1 Z212 1),(R u29 Z1464 29),(R (R Z2747 u119 119) u125 125),Z3960⟩,⟨Z512,(R u108 (R u98 Z1839 98) 108),Z3086,Z4110⟩,⟨(R u48 (R u32 Z796 32) 48),Z2047,Z3613,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u82 Z1109 82),(R u63 Z2398 63),Z3858,(R u82 Z1109 82)⟩⟩,⟨⟨Z293,(R u127 (R u95 Z1598 95) 127),Z2781,Z3984⟩,⟨Z554,Z1888,Z3317,Z4128⟩,⟨(R u18 (R Z900 u2 2) 18),Z2106,Z3684,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u29 Z1242 29),(R Z2537 u97 97),Z3885,(R u29 Z1242 29)⟩⟩,⟨⟨Z344,(R u98 Z1740 98),(R (R (R Z2884 u24 24) u55 55) u64 64),Z4011⟩,⟨(R u29 Z638 29),(R u98 Z1943 98),Z3424,Z4152⟩,⟨Z951,(R (R Z2222 u111 111) u123 123),Z3762,Z951⟩,⟨(R u82 Z1319 82),(R (R Z2620 u55 55) u59 59),Z3918,(R u82 Z1319 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
