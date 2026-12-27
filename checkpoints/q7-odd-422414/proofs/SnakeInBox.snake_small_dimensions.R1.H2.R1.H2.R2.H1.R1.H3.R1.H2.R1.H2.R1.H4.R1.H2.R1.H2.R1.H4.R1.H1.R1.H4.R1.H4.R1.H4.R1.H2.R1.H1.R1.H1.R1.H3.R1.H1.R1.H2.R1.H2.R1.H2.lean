import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2576210 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 102266795671606) (lf 548875) (lf 548875)) (lf 1417385) (lf 14832738445) (lf 1693419988130267224)) (node (node (lf 25839664226311) (lf 126458199326806) (lf 25839664226311) (lf 25839664226311)) (lf 1360113478899417126) (lf 119311441748167) (lf 3522863)) (node (lf 17044108140551) (lf 1482931) (lf 14832738461) (lf 3539313)) (node (lf 121506572230805) (lf 581699) (lf 15235375275) (lf 10469720092))) (node (node (node (lf 2617368583) (lf 113262180548666) (lf 2617368583) (lf 2617368583)) (lf 127005875314855) (lf 6510207053) (lf 1958111)) (node (node (lf 113811198713999) (lf 16643981413) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446959) (lf 66526426882133) (lf 3506497)) (node (lf 100615582834823) (lf 12953510069) (lf 1013431976714764448) (lf 85771570872336)) (node (lf 18144022470681) (lf 1630279) (lf 1974511) (lf 14362001438))) (node (node (node (lf 110511187370119) (lf 126456722931776) (lf 110511187370119) (lf 110511187370119)) (lf 15637749927) (lf 50033618214931) (lf 3211529)) (node (lf 792713258540826760) (lf 132503030833297) (lf 119311441666201) (lf 3539279)) (node (lf 10805780631) (lf 864791196094234776) (lf 1612345298024710182) (lf 131951059927056)) (node (lf 35736342700049) (lf 7896134315035445444742) (lf 132507124990128) (lf 1597475))) (node (node (node (lf 10403045515) (lf 16107044931) (lf 10403045515) (lf 10403045515)) (lf 12550791339) (lf 14564368595) (lf 3490079)) (node (lf 10403111059) (lf 92487031319405306755432466) (lf 6107586587) (lf 3514795)) (node (lf 32437673615371) (lf 12550750362) (lf 136904835915945) (lf 10201374744)) (node (lf 1008911880453062808) (lf 15638012041) (lf 2007157) (lf 16643981347)))) (node (node (node (node (lf 1204359) (lf 113261912113206) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 1504245711217672206) (lf 16712114393)) (node (node (lf 25840603750411) (lf 15033172058) (lf 25840603750411) (lf 25840603750411)) (lf 97318524510351) (lf 122609976631495) (lf 3326259)) (node (lf 47832447000599) (lf 2007221) (lf 14967038159) (lf 3252619)) (node (lf 8117288054694580748428) (lf 1630403) (lf 129757540335786) (lf 131951865233436))) (node (node (node (lf 13355786375) (lf 12483076154) (lf 13355786375) (lf 13355786375)) (lf 127005338427527) (lf 6510206993) (lf 3195139)) (node (node (lf 927820697673220230) (lf 133057014022256) (lf 927820697673220230) (lf 927820697673220230)) (lf 62126769446929) (lf 66526426882121) (lf 3195205)) (node (lf 118209782145159) (lf 12953510041) (lf 1859683) (lf 95667175669776)) (node (lf 18144022437905) (lf 56630687883271) (lf 1958119) (lf 16107044894))) (node (node (node (lf 110512261243017) (lf 13825065027) (lf 110512261243017) (lf 110512261243017)) (lf 1384585) (lf 118211795902611) (lf 3293461)) (node (lf 1812111379) (lf 132504104607889) (lf 136903762026649) (lf 3342675)) (node (lf 10268876937) (lf 1116998272919339160) (lf 8781695141208057757862) (lf 10200793112)) (node (lf 88521223381137) (lf 1646665) (lf 7852679251) (lf 14362001443))) (node (node (node (lf 13624369291) (lf 16644595832) (lf 13624369291) (lf 13624369291)) (lf 4094009387) (lf 16443449557) (lf 3260709)) (node (lf 14161240211) (lf 133603213615283) (lf 53332555817045) (lf 3342691)) (node (lf 102814874558611) (lf 35738222026781) (lf 132506789159081) (lf 136349643374616)) (node (lf 352291) (lf 12175256454401242972170) (lf 136905641320661) (lf 105564793733166)))) (node (node (node (node (lf 1335435) (lf 12214640694) (lf 1335435) (lf 1335435)) (lf 56628003266567) (lf 122609439662223) (lf 942139)) (node (node (lf 43433863536647) (lf 16241279066) (lf 43433863536647) (lf 43433863536647)) (lf 1071953480082866318) (lf 999917878962176198) (lf 3506487)) (node (lf 30238650327047) (lf 170427993702422) (lf 6510321697) (lf 3473785)) (node (lf 990879889489035404) (lf 11953940565911115726914) (lf 16175177933) (lf 1335326))) (node (node (node (lf 11208417415) (lf 136351925076026) (lf 11208417415) (lf 11208417415)) (lf 8486322021408760414342) (lf 7584096329) (lf 3293443)) (node (lf 1187857) (lf 106114751783081) (lf 66526963769369) (lf 3162439)) (node (lf 963870386017198214) (lf 16711606425) (lf 827491) (lf 9664225296)) (node (lf 53328528793617) (lf 127007486189767) (lf 16040911023) (lf 11678277678))) (node (node (node (lf 1812062219) (lf 737347) (lf 1812062219) (lf 1812062219)) (lf 32438747488267) (lf 1089987672217763986) (lf 3490073)) (node (lf 3422740499) (lf 8855301943827497320592) (lf 136903761928345) (lf 3490135)) (node (lf 1269787) (lf 4094124075) (lf 66528037642343) (lf 102264782405656)) (node (lf 123705863938193) (lf 860233) (lf 134706483716307) (lf 15033172003))) (node (node (node (lf 112710479093899) (lf 13825253454) (lf 112710479093899) (lf 112710479093899)) (lf 11611234445) (lf 9003002018649834406036) (lf 3326247)) (node (lf 10182981059645553156114) (lf 133603213598867) (lf 53332555702301) (lf 3506535)) (node (lf 1286173) (lf 1581121) (lf 1117020816129196200) (lf 95667980976156)) (node (lf 1400995) (lf 927853687049044106) (lf 134706483601589) (lf 117659421818926)))) (node (node (node (node (lf 873787397950750854) (lf 136351656640566) (lf 873787397950750854) (lf 873787397950750854)) (lf 100617059377319) (lf 1071970524325265550) (lf 1999084)) (node (node (lf 96216999387275) (lf 131956428636256) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622125) (lf 999917878962077846) (lf 3375425)) (node (lf 84023517438318590189256710) (lf 12282388631) (lf 123710025212065) (lf 3219847)) (node (lf 1288047087694594062) (lf 1679561) (lf 16175177933) (lf 12885426206))) (node (node (node (lf 40133852274697) (lf 117660629778496) (lf 40133852274697) (lf 40133852274697)) (lf 7046832169) (lf 1728595) (lf 3482023)) (node (lf 97316511015053) (lf 132504104607919) (lf 123709622509769) (lf 3359055)) (node (lf 10330573015638421454868) (lf 12953395353) (lf 57731273252903) (lf 9664413712)) (node (lf 53328528777241) (lf 127008023109831) (lf 1657386792527921200) (lf 12483584058))) (node (node (node (lf 5033517067) (lf 827459) (lf 5033517067) (lf 5033517067)) (lf 102815948431499) (lf 5704933397) (lf 3391773)) (node (lf 5570453523) (lf 32439284441139) (lf 6241869907) (lf 3318163)) (node (lf 50029859676187) (lf 3959775259) (lf 136905372803303) (lf 113259898847256)) (node (lf 123708011454617) (lf 15638012103) (lf 134156727894226) (lf 15436374118))) (node (node (node (lf 918828891648401546) (lf 136353267253326) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906218125) (lf 1540279456911474710) (lf 3359023)) (node (lf 954862087250813074) (lf 4094074931) (lf 15101305037) (lf 3375473)) (node (lf 51131384569877) (lf 175926222913568) (lf 15906660555) (lf 10469531676)) (node (lf 10773348927599370633250) (lf 14832738507) (lf 2039929) (lf 126455514972206))))) (node (node (node (node (node (lf 548883) (lf 105565330604086) (lf 548883) (lf 548883)) (lf 1482921) (lf 15906480269) (lf 206716307046488)) (node (node (lf 25840603766799) (lf 131955757547606) (lf 25840603766799) (lf 25840603766799)) (lf 1360113478899417102) (lf 119311441748119) (lf 3195187)) (node (lf 30238650343447) (lf 12148170901) (lf 1008927826794610844) (lf 3277173)) (node (lf 121506572230797) (lf 614467) (lf 130857723248842) (lf 123155772080156))) (node (node (node (lf 2617434119) (lf 117660227125306) (lf 2617434119) (lf 2617434119)) (lf 127004935774343) (lf 7583948877) (lf 1949918)) (node (node (lf 113811198697611) (lf 131956831289446) (lf 113811198697611) (lf 113811198697611)) (lf 62125695688721) (lf 53332287348809) (lf 3522881)) (node (lf 118207768879239) (lf 12282405017) (lf 123709958095008) (lf 9663922192)) (node (lf 18144022470673) (lf 47834058006599) (lf 16175194343) (lf 737310))) (node (node (node (lf 110512261111943) (lf 131954281152576) (lf 110512261111943) (lf 110512261111943)) (lf 1450153) (lf 63227757748243) (lf 3211535)) (node (lf 792721505079378060) (lf 106114751733905) (lf 136903762043033) (lf 3244369)) (node (lf 10268893321) (lf 1116998272919437480) (lf 131407143526567) (lf 133050571571216)) (node (lf 53328528744465) (lf 8486430125394151096454) (lf 132507124957360) (lf 1597603))) (node (node (node (lf 11476787339) (lf 16107724912) (lf 11476787339) (lf 11476787339)) (lf 11745452171) (lf 14832804051) (lf 3522847)) (node (lf 12013723795) (lf 102816619602099) (lf 6107521051) (lf 3539297)) (node (lf 50029859659787) (lf 102816283967642) (lf 128108608430249) (lf 126454038577176)) (node (lf 1008911880453062800) (lf 1044953874296258696) (lf 66528306159701) (lf 16644333688)))) (node (node (node (node (lf 1335431) (lf 117659958689846) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 122609439695047) (lf 16712016089)) (node (node (lf 43432789794827) (lf 827482) (lf 43432789794827) (lf 43432789794827)) (lf 97318524477583) (lf 122609976631447) (lf 3359031)) (node (lf 30238650327059) (lf 16443154581) (lf 123160269340878) (lf 3375481)) (node (lf 990879889489084564) (lf 1663171) (lf 130857051963562) (lf 133051376877596))) (node (node (node (lf 10134610055) (lf 126456320278586) (lf 10134610055) (lf 10134610055)) (lf 127005875298439) (lf 7583948817) (lf 3227907)) (node (node (lf 927837190414786698) (lf 136355548954736) (lf 927837190414786698) (lf 927837190414786698)) (lf 106114751783085) (lf 66526426882073) (lf 3227973)) (node (lf 819738705199775878) (lf 16711688375) (lf 13060808269526108487714) (lf 100065222246416)) (node (lf 35736342749209) (lf 98531217785703672605851654) (lf 1958095) (lf 16241279006))) (node (node (node (lf 900812294115631238) (lf 13826023502) (lf 900812294115631238) (lf 900812294115631238)) (lf 1908905) (lf 133604958691475) (lf 3211543)) (node (lf 3422724115) (lf 7084346957107568115856) (lf 136904298930377) (lf 3359063)) (node (lf 10805780617) (lf 1116998272785121432) (lf 1071984270166769830) (lf 10939990040)) (node (lf 106113677893785) (lf 598087) (lf 7852679219) (lf 14362632278))) (node (node (node (lf 13624500363) (lf 117661569302606) (lf 13624500363) (lf 13624500363)) (lf 7315234859) (lf 16443482325) (lf 3309861)) (node (lf 14161436819) (lf 102816619585683) (lf 53332555817037) (lf 3359079)) (node (lf 102814874558603) (lf 35738221977629) (lf 136904835670185) (lf 10469228572)) (node (lf 417827) (lf 13893214411) (lf 136905641320629) (lf 11677491246)))) (node (node (node (node (lf 1597579) (lf 126456051843126) (lf 1597579) (lf 1597579)) (lf 56628540137479) (lf 131405532684431) (lf 745531)) (node (node (lf 43433863667727) (lf 16643981402) (lf 43433863667727) (lf 43433863667727)) (lf 1071953480082833550) (lf 8191327264458147414166) (lf 3522871)) (node (lf 47830836371463) (lf 170427993604118) (lf 6510288929) (lf 3506553)) (node (lf 17044242358287) (lf 1646787) (lf 16175177901) (lf 11677319198))) (node (node (node (lf 13355901063) (lf 12885450816) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 6510157841) (lf 3326211)) (node (lf 1140973577) (lf 97318524493969) (lf 123709622509781) (lf 3211591)) (node (lf 963870385950048390) (lf 12953493657) (lf 860261) (lf 13087408144)) (node (lf 53330676293663) (lf 113812943986823) (lf 16040714415) (lf 12214255651))) (node (node (node (lf 2885804043) (lf 1597530) (lf 2885804043) (lf 2885804043)) (lf 10994520700901422022666) (lf 1744981) (lf 3522841)) (node (lf 5570224147) (lf 8855301943827497287824) (lf 8265118743802991411352) (lf 3539287)) (node (lf 17044376608787) (lf 4094124059) (lf 66527500755017) (lf 105563317338136)) (node (lf 123708011454621) (lf 598025) (lf 134706483716275) (lf 15033720928))) (node (node (node (lf 95118293082253) (lf 126457662455886) (lf 95118293082253) (lf 95118293082253)) (lf 15906218155) (lf 1761367) (lf 3162411)) (node (lf 86321931657363) (lf 6863008549520194945170) (lf 12839352759550854397980) (lf 3539303)) (node (lf 33537051025429) (lf 175926223011888) (lf 1117024664621220008) (lf 100066027552796)) (node (lf 1466531) (lf 1679437) (lf 16712114389) (lf 11677679662)))) (node (node (node (node (lf 1105927) (lf 105565599039546) (lf 1105927) (lf 1105927)) (lf 96218610196615) (lf 1071978770998050958) (lf 1999068)) (node (node (lf 113809185431691) (lf 133055940280416) (lf 113809185431691) (lf 113809185431691)) (lf 35737416622121) (lf 999917328870719638) (lf 3408193)) (node (lf 84023517546404981246148614) (lf 12282290327) (lf 123710025179297) (lf 3416479)) (node (lf 1288047087694561294) (lf 1745097) (lf 16175177901) (lf 548894))) (node (node (node (lf 9740205152083120300038) (lf 12885639232) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879653543) (lf 50033618231379) (lf 3514795)) (node (lf 97317584773263) (lf 132503030849681) (lf 136904298930391) (lf 3440975)) (node (lf 10330573015638421454856) (lf 16711688361) (lf 1612345848116297798) (lf 123154966773776)) (node (lf 35736342732817) (lf 118211393151111) (lf 132507057856689) (lf 12885426211))) (node (node (node (lf 9597722763) (lf 1597541) (lf 9597722763) (lf 9597722763)) (lf 12550774955) (lf 7852466261) (lf 3359007)) (node (lf 10403094675) (lf 32439284424723) (lf 51133398278171) (lf 3375457)) (node (lf 50031738724379) (lf 102816351084699) (lf 132506789404873) (lf 117657945423896)) (node (lf 123708011454609) (lf 13490512009) (lf 134156727894194) (lf 16107044899))) (node (node (node (lf 918828892453707914) (lf 14362034262) (lf 918828892453707914) (lf 918828892453707914)) (lf 1062946280693907596) (lf 1540279456911376406) (lf 3440943)) (node (lf 954862087519248530) (lf 3557187605) (lf 123709890863261) (lf 3441009)) (node (lf 85837127663781805736280084) (lf 12953460897) (lf 15906660523) (lf 13087506460)) (node (lf 1384611) (lf 15906480331) (lf 1693419988130267224) (lf 131953073193006))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214362166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482925) (lf 1695823) (lf 136905641238745)) (node (node (lf 43432789811215) (lf 133055269191766) (lf 43432789811215) (lf 43432789811215)) (lf 1360113478899384334) (lf 122610110881991) (lf 3277107)) (node (lf 47830836387863) (lf 16443154611) (lf 15101321431) (lf 3309941)) (node (lf 121506572181645) (lf 680003) (lf 130857723248810) (lf 10469810204))) (node (node (node (lf 9597689991) (lf 12482986042) (lf 9597689991) (lf 9597689991)) (lf 100617059360903) (lf 6510207049) (lf 3162371)) (node (node (lf 113811198697607) (lf 133056342933606) (lf 113811198697607) (lf 113811198697607)) (lf 62126769446957) (lf 66526963769431) (lf 3547567)) (node (lf 118209782161559) (lf 16711606453) (lf 123709958062240) (lf 9663963152)) (node (lf 35736342749213) (lf 56630687899719) (lf 16175194319) (lf 15033171998))) (node (node (node (lf 92919001391241) (lf 133053792796736) (lf 92919001391241) (lf 92919001391241)) (lf 11879653513) (lf 102158438020455122562727954) (lf 3244303)) (node (lf 792721505079378056) (lf 132504104607913) (lf 136904298930389) (lf 3162451)) (node (lf 119307280507017) (lf 1116998272919437464) (lf 1071984270166999238) (lf 136349106503696)) (node (lf 53330676293657) (lf 8486466154191170060422) (lf 132506990739632) (lf 13825064995))) (node (node (node (lf 13624270987) (lf 16241942642) (lf 13624270987) (lf 13624270987)) (lf 12550758539) (lf 16443416787) (lf 3178789)) (node (lf 14161207443) (lf 133602945179827) (lf 12765561280206010400794) (lf 3260771)) (node (lf 50031738740763) (lf 102816283967642) (lf 136905372803273) (lf 131951596797976)) (node (lf 1335331) (lf 50033081294923) (lf 13724904574675183108148) (lf 100067235512366)))) (node (node (node (node (lf 1597575) (lf 12214550582) (lf 1597575) (lf 1597575)) (lf 56628540153895) (lf 113813078204559) (lf 136905574121688)) (node (node (lf 43433863536651) (lf 15435874394) (lf 43433863536651) (lf 43433863536651)) (lf 792729753094504590) (lf 118211661586583) (lf 3424567)) (node (lf 47830836371475) (lf 1499191) (lf 1843297) (lf 3424633)) (node (lf 990879889489084556) (lf 1728707) (lf 1941613) (lf 136349911810076))) (node (node (node (lf 11208351879) (lf 131953878499386) (lf 11208351879) (lf 11208351879)) (lf 6715398561535624495238) (lf 7584096333) (lf 3260675)) (node (node (lf 927837190414786694) (lf 136355683172466) (lf 927837190414786694) (lf 927837190414786694)) (lf 97318524526737) (lf 66526963769429) (lf 3293509)) (node (lf 963853893275631750) (lf 12282306713) (lf 16309346531) (lf 102264245534736)) (node (lf 53328528793625) (lf 98531217821732469624815622) (lf 1958063) (lf 16643981342))) (node (node (node (lf 900812294652502150) (lf 14362001475) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637749897) (lf 133605092909203) (lf 3375385)) (node (lf 5570207763) (lf 8855301943827497320616) (lf 123709622395033) (lf 3424599)) (node (lf 14563877001) (lf 1531963) (lf 1071983720075411622) (lf 95667712540696)) (node (lf 123705863938201) (lf 4899528713) (lf 64329148424243) (lf 737315))) (node (node (node (lf 86321394720907) (lf 13825163342) (lf 86321394720907) (lf 86321394720907)) (lf 4094042157) (lf 14832803989) (lf 3326245)) (node (lf 7748434236364146507923) (lf 133603213631667) (lf 53332555816989) (lf 3424615)) (node (lf 85772310036618) (lf 35738221912093) (lf 1117024664621465768) (lf 10469269532)) (node (lf 811043) (lf 13758980235) (lf 16443662549) (lf 13087653934)))) (node (node (node (node (lf 1335443) (lf 131953610063926) (lf 1335443) (lf 1335443)) (lf 88858040197222780681601030) (lf 1071978770998051014) (lf 16443613405)) (node (node (lf 81605370651179753903570950) (lf 15033213024) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1071952929991475342) (lf 999917878962176150) (lf 3277117)) (node (lf 47832447049751) (lf 1396146124410372118) (lf 1585320401323098144) (lf 3539321)) (node (lf 10551681742394114621454) (lf 1679555) (lf 1941709) (lf 12214255646))) (node (node (node (lf 13356032135) (lf 13087801408) (lf 13356032135) (lf 13356032135)) (lf 3288670247) (lf 7584096273) (lf 3350935)) (node (lf 2214731791) (lf 132503030849705) (lf 136903762043093) (lf 3342663)) (node (lf 1253401) (lf 16711688373) (lf 958565) (lf 113259361976336)) (node (lf 18143888220177) (lf 127008023060679) (lf 1974385) (lf 12215148598))) (node (node (node (lf 2885902347) (lf 15033172035) (lf 2885902347) (lf 2885902347)) (lf 102816082665643) (lf 5973385299) (lf 3244315)) (node (lf 3422773267) (lf 8855301943827363070096) (lf 9150562459341049888920) (lf 3539291)) (node (lf 17044376608779) (lf 3959840811) (lf 66528037642281) (lf 10201096216)) (node (lf 106113677861009) (lf 7047159881) (lf 134706483585203) (lf 1335397))) (node (node (node (lf 112710479126669) (lf 131955220676686) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 47834326425623) (lf 3244331)) (node (lf 99516339658901) (lf 8929043885775664726162) (lf 15101305045) (lf 3211625)) (node (lf 51129237069845) (lf 175926223011872) (lf 16040960227) (lf 102265050841116)) (node (lf 1859747) (lf 761933) (lf 16712114357) (lf 123156980039726)))) (node (node (node (node (lf 1006706695) (lf 12482797626) (lf 1006706695) (lf 1006706695)) (lf 127005338443943) (lf 1071978770998018190) (lf 1933532)) (node (node (lf 96216999387271) (lf 136354475212896) (lf 96216999387271) (lf 96216999387271)) (lf 62125695688745) (lf 1777753) (lf 3440961)) (node (lf 100615582834835) (lf 100617327796375) (lf 123709890961569) (lf 3383707)) (node (lf 1288046537603203086) (lf 1745101) (lf 132507057627309) (lf 1597470))) (node (node (node (lf 84122371432583) (lf 123158187999296) (lf 84122371432583) (lf 84122371432583)) (lf 1384615) (lf 63227757764691) (lf 3547567)) (node (lf 6493974569610265067656) (lf 106114751766673) (lf 123709622509721) (lf 3457359)) (node (lf 10268893333) (lf 16711688345) (lf 1612345848116297766) (lf 9664503824)) (node (lf 53328528777233) (lf 127007486173319) (lf 132507124990184) (lf 12886237248))) (node (node (node (lf 10403029131) (lf 15435874371) (lf 10403029131) (lf 10403029131)) (lf 11611234443) (lf 6241820693) (lf 3440927)) (node (lf 12013707411) (lf 63225878470707) (lf 6241869851) (lf 3440993)) (node (lf 32437673615379) (lf 12550815914) (lf 132506789404841) (lf 10201284632)) (node (lf 864779649611399312) (lf 15638143177) (lf 134156727763122) (lf 16107462768))) (node (node (node (lf 1171471) (lf 123159664394326) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 1540278906820018198) (lf 3457327)) (node (lf 1237015) (lf 7852171315) (lf 15101304989) (lf 3457393)) (node (lf 121506840682651) (lf 12953452704) (lf 15906463915) (lf 113260167282716)) (node (lf 1417379) (lf 13758980237) (lf 206716307144808) (lf 133052584837166))))) (node (node (node (node (node (lf 1138823) (lf 13087719478) (lf 1138823) (lf 1138823)) (lf 98967590600866) (lf 5302214727) (lf 16712114409)) (node (node (lf 43433863553039) (lf 136353804124246) (lf 43433863553039) (lf 43433863553039)) (lf 1360112928808026126) (lf 122610110881943) (lf 3309875)) (node (lf 47830433718279) (lf 1482901) (lf 15101321423) (lf 3342709)) (node (lf 720662262378037388) (lf 811075) (lf 130857723052202) (lf 126454307012636))) (node (node (node (lf 11208302727) (lf 123157785346106) (lf 11208302727) (lf 11208302727)) (lf 127005875364007) (lf 7584096335) (lf 3187075)) (node (node (lf 783705509597364358) (lf 136354877866086) (lf 783705509597364358) (lf 783705509597364358)) (lf 62126769446953) (lf 53332287348761) (lf 3178821)) (node (lf 118209782145171) (lf 12953510057) (lf 123709823844512) (lf 10939924496)) (node (lf 53328528793629) (lf 56630687948871) (lf 16175194287) (lf 15435874334))) (node (node (node (lf 110511187435657) (lf 136352327729216) (lf 110511187435657) (lf 110511187435657)) (lf 15637815465) (lf 133605092925651) (lf 3178773)) (node (lf 792721505079361672) (lf 132503030800529) (lf 123709622493337) (lf 3293523)) (node (lf 14563877015) (lf 1116992775226982552) (lf 1071984270166999206) (lf 85772107743256)) (node (lf 53330676293649) (lf 8486466157489704943750) (lf 1990771) (lf 13825761358))) (node (node (node (lf 11476885643) (lf 16643981379) (lf 11476885643) (lf 11476885643)) (lf 6862972516324592599178) (lf 14832836821) (lf 3195173)) (node (lf 12013756563) (lf 102816485367955) (lf 1810525) (lf 3309923)) (node (lf 85232590957988797898440714) (lf 35738222026805) (lf 136905372803241) (lf 133051108442136)) (node (lf 319523) (lf 50033081278475) (lf 16712114419) (lf 102266258800686)))) (node (node (node (node (lf 1204363) (lf 123157516910646) (lf 1204363) (lf 1204363)) (lf 56628540203047) (lf 122609439694991) (lf 942171)) (node (node (lf 25840603750407) (lf 16107044954) (lf 25840603750407) (lf 25840603750407)) (lf 1071953480082866342) (lf 122609976533143) (lf 3473719)) (node (lf 47832446984211) (lf 170427993702438) (lf 6510321753) (lf 3449251)) (node (lf 990878240020267148) (lf 1859779) (lf 1974509) (lf 286750))) (node (node (node (lf 13355835527) (lf 133053390143546) (lf 13355835527) (lf 13355835527)) (lf 8486285992611741450374) (lf 6510190609) (lf 3285391)) (node (lf 927837190347636870) (lf 132503030849709) (lf 66526963769417) (lf 3342661)) (node (lf 963870386017198226) (lf 16711606441) (lf 1089997568896155810) (lf 105562780467216)) (node (lf 35736342749201) (lf 118211393167559) (lf 16040911055) (lf 11677319203))) (node (node (node (lf 1138699) (lf 14362894422) (lf 1138699) (lf 1138699)) (lf 1400875) (lf 963886882651390098) (lf 3424537)) (node (lf 1812127763) (lf 8855234388183685070992) (lf 136904298930329) (lf 3473751)) (node (lf 7969714099905612644488) (lf 4094124083) (lf 1908841) (lf 100065759117336)) (node (lf 106113677893777) (lf 729161) (lf 7718199347) (lf 1335386))) (node (node (node (lf 95118293049483) (lf 123159127523406) (lf 95118293049483) (lf 95118293049483)) (lf 11879686315) (lf 16443416725) (lf 3309863)) (node (lf 1220629) (lf 133602945163411) (lf 53332555767837) (lf 3457383)) (node (lf 102264984453258) (lf 11658617006051033448476) (lf 1080992019110232232) (lf 10940022812)) (node (lf 1368227) (lf 13893197963) (lf 16443662517) (lf 113261375242286)))) (node (node (node (node (lf 1597587) (lf 133053121708086) (lf 1597587) (lf 1597587)) (lf 88859811120682653817520134) (lf 999912930287337614) (lf 16376496348)) (node (node (lf 81605370723237347941498886) (lf 126458870415456) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1450033) (lf 972895731106496662) (lf 3350935)) (node (lf 47832446984199) (lf 12282388647) (lf 123710025212121) (lf 3187075)) (node (lf 1288047087694594070) (lf 1745091) (lf 1941677) (lf 12482723870))) (node (node (node (lf 7305658333200028598407) (lf 113262583201856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288670217) (lf 12396644405983100600336) (lf 3449251)) (node (lf 3288473609) (lf 106114751783057) (lf 119311441764505) (lf 3342667)) (node (lf 48929945346069) (lf 16711590041) (lf 1892455) (lf 117657408552976)) (node (lf 35736342732825) (lf 118210990497927) (lf 7584161841) (lf 12482723875))) (node (node (node (lf 5033385995) (lf 15033983072) (lf 5033385995) (lf 5033385995)) (lf 11745468587) (lf 6241820755) (lf 3326235)) (node (lf 5570256915) (lf 1466419) (lf 9150593986187708924056) (lf 3244381)) (node (lf 32437673631771) (lf 3959840795) (lf 108807456308923179341512744) (lf 13087473688)) (node (lf 123705863905425) (lf 14564270279) (lf 133605898215603) (lf 15435874339))) (node (node (node (lf 112711552966797) (lf 133054732320846) (lf 112711552966797) (lf 112711552966797)) (lf 15906250925) (lf 1540279456911474758) (lf 3309867)) (node (lf 117108525703317) (lf 1482805) (lf 123709890928797) (lf 3285391)) (node (lf 51131384569883) (lf 1441187618913386528) (lf 16040960171) (lf 105563585773596)) (node (lf 434221) (lf 893005) (lf 1117027414004367540) (lf 11677769774)))) (node (node (node (node (lf 4764803079) (lf 13087752250) (lf 4764803079) (lf 4764803079)) (lf 100616656707719) (lf 8781650092016033906830) (lf 16376496348)) (node (node (lf 113809185431687) (lf 16107044965) (lf 113809185431687) (lf 113809185431687)) (lf 35737416622097) (lf 53332287348821) (lf 3473729)) (node (lf 118207768879251) (lf 100617260679318) (lf 123709958095064) (lf 83572547584016)) (node (lf 1318945) (lf 116561924391106) (lf 15906480301) (lf 13825064990))) (node (node (node (lf 110510650499207) (lf 12885729344) (lf 110510650499207) (lf 110510650499207)) (lf 11342766217) (lf 63228026216531) (lf 3383707)) (node (lf 720655664502898824) (lf 132504104607917) (lf 136903762043081) (lf 3490127)) (node (lf 119307280507029) (lf 16711491737) (lf 1612345848116068390) (lf 126453501706256)) (node (lf 53330676293661) (lf 127008023044231) (lf 1085498367919587504) (lf 548899))) (node (node (node (lf 11476770955) (lf 15436636262) (lf 11476770955) (lf 11476770955)) (lf 102816082649227) (lf 7852433429) (lf 3473695)) (node (lf 14161191059) (lf 63225610002451) (lf 6107586635) (lf 3490145)) (node (lf 50029859659795) (lf 12550815898) (lf 136904835915977) (lf 123155503644696)) (node (lf 1008894837687255184) (lf 14564270217) (lf 133605831098546) (lf 16241680498))) (node (node (node (lf 25839664226315) (lf 14362124374) (lf 25839664226315) (lf 25839664226315)) (lf 26941189316623) (lf 122610110882003) (lf 3506479)) (node (lf 17044108140563) (lf 7852236853) (lf 14832803997) (lf 3482023)) (node (lf 86322065875085) (lf 1597507) (lf 16040878251) (lf 117658213859356)) (node (lf 1482915) (lf 15906611405) (lf 206716307144792) (lf 136351119769646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22be15182a90fd1 0x22bc39482a10e5d 0x22c62138878915f 0x1baa459c0830505) (w 0x1c7432d48b58e3a 0x65c45cc699116f 0x22f6387867a9177 0x18c20d48bf8dda)) (q (w 0x225c2a8889c9183 0x231638e86989187 0x22ac44c84b10ec9 0x232603180a6918f) (w 0x1c42465c0a10835 0x1c4637785fd0c72 0xde4351c63d0d45 0xde431d86a0919b))) (q (q (w 0x5441af48cf8cc2 0x234e387870c91a3 0xde42fe88d58d3a 0x1c3438786fa91af) (w 0x2366015841c8df7 0x151246dc165104d 0x13041cf48dd8a5a 0x238638e867891bf)) (q (w 0x1b72471c8b70e15 0x239e38688e58e1e 0x1b6a474c5510bf5 0x1c7438548eb916e) (w 0x23be03e841a91db 0x1c2a478c71d0db5 0x23a429d88f3916a 0x10d439148f58aa2)))) (q (q (q (w 0x1b6433548f78f52 0x23e61c881f90d5a 0xc7a47dc6390ddd 0x231433c48fd847a) (w 0x23b6476868a918b 0x160a388c7110a79 0x105247fc38b071e 0xee420a49018742)) (q (w 0x241612085729207 0x106a483c71d0df1 0xfac20d490980c2 0x243631e86629217) (w 0xa52487c09f0839 0x83c140491184c2 0x54412783609227 0x19e40cc8283122b))) (q (q (w 0x1d1231fc63f0cb6 0x10d4447465b886a 0x245e47086f88cf3 0xde248cc15106c1) (w 0x13b43c4491b8542 0x1bfc32f491d911e 0xda43c0491f8cfa 0x9843cb492186ea)) (q (w 0x48c24c49238f26 0x249e0b28198924b 0x24a60d981af0e75 0x24ae0f982f10031) (w 0x24b643d83b91119 0xa7614e85550b71 0x16e22aac9070dd5 0x662375c6030df6))))) (q (q (q (q (w 0xd4c1438907923e 0x23440cc492f86a2 0x24c633e86390cbe 0x24ce0d681030335) (w 0x186249ac30105e5 0x163c2de493784e6 0x24ee2c785869273 0x177249ec7090d55)) (q (w 0x163c2c1493f8bce 0xddc45c819a9283 0x251619982069287 0x624a3c4cd0a49) (w 0x1b7a4a4c84f0f96 0x252e35086df8dc2 0x1afa35ec6ff0d79 0x18dc34646ff8dc2))) (q (q (w 0x253627e81908c6f 0x1f3e42987cf0031 0x253e412816902d6 0x1ef641a87bd0031) (w 0x1f4e3e988570031 0x1ee640f87b90031 0x148a4a6c1d31299 0x1334263839f09f2)) (q (w 0xe7a4a8c5070a4a 0xdf24a9c4f909ea 0x255e30e895584ee 0x237a4a2c3391289) (w 0x254443648df896e 0x18e433e495990a6 0x256e34f82850cfb 0xc4a4aec71d0d15)))) (q (q (q (w 0x23542ff495f91da 0x258e4ae869892c3 0x18ec34849658626 0x25a6330831312cf) (w 0x19744b5c70f0d99 0x1b2a4b7c47b12db 0x25ce38589718e3a 0xc524bac6370cb9)) (q (w 0x4ca4bbc66112ce 0x19ec142497981c2 0x201c3da801892f7 0x18f631e86808f6b) (w 0xc7a340c2ab06f9 0x129440c497d844e 0x19824bfc80f1016 0x18ec33f49818c76))) (q (q (w 0x1a1231dc661050a 0x18be33482e10c5e 0xe423e5c7cb040d 0x7cc1ae49838d4e) (w 0x19b24c2c94503e2 0xa5231ac1f90c6a 0x1b2c23d466d80c2 0x26262828622930f)) (q (w 0x262e1af806706b9 0xc7a4c6c94b06ed 0xa3a4c7c1ef03e6 0xe3424d499184c2) (w 0x9842c349938712 0x265e2d98622932b 0x16124ccc5e70bb5 0x141c311499b8a5a)))))) (q (q (q (q (q (w 0x1ae638e86b8933b 0x18324cfc3af0839 0x15742a549a18bce 0x23ec36749a3843a) (w 0x1a3645e868c934b 0x29a45ec2bf06f9 0x269e20e841500ca 0xa524d4c96f0335)) (q (w 0xda441749ab844e 0xe3c2a649ad8f16 0x154429f49af8712 0x26ce467819a9363) (w 0x188412f866d06c1 0x1ec43f680188cdb 0x264c4c78018936b 0x11b40c080fa931f))) (q (q (w 0x1f1c00c49b781b6 0xc0c07d47c79096 0xa1448f819a9373 0x12dc22484949377) (w 0x8be0f7822e8893 0x1bf24dec3dd0b85 0x1a42c349bf8c72 0x1fc425287fe9383)) (q (w 0x2716121837c9387 0xd124e3c3bd0839 0xd1a1a2c3490406 0xde21a4c201040a) (w 0x245c2dc49c9853e 0x272e1dd841c922f 0x273610082050685 0x1ce24e7c2430595)))) (q (q (q (w 0x274e44789d1886a 0x27561c4838b0829 0x275e406820f1119 0x93c4ecc2d706b9) (w 0x277612583e293b7 0xd7a4efc0330839 0x1a3414349e18602 0x279638b862493c7)) (q (w 0x279e0fc80050cca 0x17fa4f4c54f0bf9 0x12c42ff45e38bc6 0xa0c462837693d7) (w 0x189c312800493db 0x189e01a841c8c4b 0x27be18988ed0c05 0xa1a313c6270529))) (q (q (w 0x83c2a049f1841e 0x14be0fa852e93e7 0x162a4fac6390d1d 0x162a4fbc06700d2) (w 0x1cd24fcc06300ca 0x258c18749fb886a 0x21d24ffc37913fb 0x15443014a01886a)) (q (w 0x28162c785849407 0x140a31cc6390d3d 0x18e437e4a0788d6 0x178430d463986f2) (w 0x28262c786168dfb 0x21d2505c4350f51 0xa0a4fdc86f13f6 0x258c1884917922e))))) (q (q (q (q (w 0x124a507c375141b 0x124e00b88df023e 0xa42508c4e70df9 0x27d43774a138476) (w 0x27d62f086188ddf 0x16f250ac58d0c39 0xa5c2e14a178ab6 0x286e235861c9433)) (q (w 0x17fa362c7170d89 0x153c29d4a1d8bc2 0x28862e18842943f 0x288e3fd829f0e81) (w 0x288a512c27d0542 0xebc24c4a23915e 0x210a514c4b9144f 0x1c3c3764a2b8856))) (q (q (w 0x240e2d789028ddb 0x126a4afc95f0bf9 0xe7a516c031006a 0x10ac3974a2f88ce) (w 0x91c2b84a319086 0xe7a519c5bd0b82 0x126a51ac4b30972 0x132c1cf4a378776)) (q (w 0x28ee100834a9473 0x17fa51ec463073d 0x8041684a3f8956 0x257437c42d185a6) (w 0x14fc377831285a7 0x1834125856e9483 0x29162f085fc9487 0x8ba523c67d0505)))) (q (q (q (w 0x292618f822f847a 0x1d2e3ab874b0031 0xdf2525c6370621 0x29361018205059e) (w 0xe4400289e50d4d 0x1be03781868d4f 0xd1a0fdc1fb0031 0x176a4f2c37d0486)) (q (w 0xbb418f4a4f8a52 0x294e176836494a3 0x185a52ac42b1105 0xf742924a5788d2) (w 0x26364c6851494b3 0x296e3f386130fe5 0x1fea52eca510fc9 0x237c4924a5f8856))) (q (q (w 0x298623585d8924b 0x1452531c26506c1 0x12fc3064a65894e 0x92c3064a678ad6) (w 0x126c1eb849494d3 0x29b6041872a94d7 0x18bc0fc4a6f8fca 0x29c617e85cb0c5f)) (q (w 0x302539c613111d 0x16a44cd4a758802 0x65c4b684789337 0x29e6475851494ef) (w 0x4140cb4a7b832e 0x29fe17685de94fb 0x1a9a540c1db0a45 0x1762541c3e507ce))))))) (q (q (q (q (q (q (w 0x25d40cd4a858a5a 0x17542fb4a878622 0x25841ba4a89860a 0x153c2f085fa92c3) (w 0x16fa545c5450bb2 0x15642e14a8d858a 0x2a460b28196951f 0x10dc1c8893d0d85)) (q (w 0x110421d86a6927b 0x1334263839e9527 0x13162628a38898f 0x65a51cc30506b9) (w 0x129c4b74a9582ae 0x1d1a54bca7d020a 0x13254cc71f0346 0x13606380c3004a))) (q (q (w 0x2a6e28483b90935 0x284e2d98a130529 0x160a484c0691211 0x176a54ec3eb0b2a) (w 0xd841794a9f85da 0x165c1034aa1860a 0xc1455082211547 0x113c2a385d90bbe)) (q (w 0x16141e0839b07b2 0x15ca550c52d0c42 0x17c42f482070b26 0x2a9418b85da954b) (w 0x1fd2552c241073e 0x113c2828aa7884e 0xc145514aa98fda 0x1fec55485d90bbe)))) (q (q (q (w 0x8b4552839b0ab6 0x1ec42a2854d0482 0x2a8e29686210fda 0xed42ec85ed073d) (w 0x1fbc5518aa10912 0x16141f783ed00d2 0x18843f687b10b16 0xbca1f6c00f0a5a)) (q (w 0x17642ef82650be2 0x3c3d8852d07da 0x184c53187e687db 0x259c36845f18fe6) (w 0x25544a249678622 0x25564ba8310928b 0x164c1034aa1832e 0x2a8e5348a430602))) (q (q (w 0x1fea552c96708f5 0x239428a4aa98b1e 0x138423c46cd8d9a 0x1c7433186cb032e) (w 0x198e37186db0d4a 0x25b40cd46cb822a 0xf1420c48e588f2 0x18843f68aab8a12)) (q (w 0x2ab62f8806107da 0x163c557c4270ff5 0x1fbc28287f51563 0x1d340848aa49567) (w 0xb5c551849d0992 0x1f943d885e90bba 0x25be4b78196954b 0x14342854ab5822a))))) (q (q (q (q (w 0x14ec2a88aa8956f 0x13d42934aa98de2 0x65c23d819f093a 0x2aa437086610da2) (w 0x2adc3fa8793022a 0x1fc41d38aa50ffe 0x14a40a887e51566 0x18842f880670b16)) (q (w 0xfb43fc8aad0fde 0x17c630987e687db 0x151a330c26514a5 0x17c2552c2210aba) (w 0x12c428a4aad85da 0x2aee0d387709573 0x2af61f6866114b5 0xd7220cc6210831))) (q (q (w 0x1fcc2f88abf85da 0xfb61f68abd00ce 0x15e455ec5ed0bb1 0x15ec1b243ed87da) (w 0x1fb452d892b0bbe 0x2b062f685dc94b7 0xfb400c8a5b01ce 0x261a1f6c7b10fda)) (q (w 0x119c30d471d8e3a 0x17a42ee8aa3130f 0x15ec1ae4a5b8f62 0x2b0e53f82ed1547) (w 0x186a562c7f30be2 0x1b2c28a4ac789ce 0x1d344a287e88d97 0x1b2c0cf81ad0366)))) (q (q (q (w 0x2b143f285ed158e 0x1fcc3c987f51386 0x1ec428485070fe2 0x251655887ee8f63) (w 0x1452357c6af0721 0xbb45604abb9576 0x2af2560c7f30be2 0x1ea554caa90a52)) (q (w 0x2fc293827909ee 0x21439481d7007a 0x1d34541840900fa 0x127425484ab0882) (w 0x1afc368847b08fa 0x1f9408a8aa90dc2 0x1fd43f987931582 0x2acc3f883a7128a))) (q (q (w 0x296c3ff87b10fde 0xe743fb87af0fd6 0xfb400d800708a6 0x14b455e43ed8ff2) (w 0x1fd21f6c3ed08a7 0x16ac31144a98a3e 0x16ac1f686228d7f 0x14ec47986028f63)) (q (w 0x25163fc87fb0aa2 0x1a2e28a88f10d15 0x188a478c1d912a1 0x2a0e2ec8a5b8aea) (w 0x24aa368c6e10da1 0x11ac28f4aa984ca 0x1fd41f68a8308d2 0xfb63d887ef1562)))))) (q (q (q (q (q (w 0x1fba3d8c1d70a49 0x1a943494a83884e 0x124401984948d27 0x106c01784149567) (w 0x2b1655387ee9583 0x2a0a564c19f0a45 0x1242541c6230b56 0xf12565cab30786)) (q (w 0x2aaa1e2c4151582 0x16541cf4aab8c42 0xfb63f683ed1583 0x65a566c2ed0fc9) (w 0x10ac3944acf822a 0x1fa2569c1d715a3 0x2b560cf81b306fa 0x179435686d90e09))) (q (q (w 0x118c30d4ad78722 0x1fb42ca839f08ca 0x154429d43ed87da 0x2b6e4b5847895b3) (w 0x151a56ec5a90c45 0x2b862b08adf847a 0xe42571c2210a8d 0xd41e046ab8d56)) (q (w 0x1532572c5450a8e 0x1532573c223077a 0xd7a482c545120a 0x1832574c0e901d6) (w 0x179c30b4aeb8ab2 0x2bbe460858695db 0x2b1628285091589 0xf162d583eb0789)))) (q (q (q (w 0x1d32578caa70ff5 0x1862579c47b020a 0x2bde1f68af58bce 0x124424d812509ad) (w 0x1ab6356839095f3 0x2a0e3fd8a830fe9 0x2a0c57dc9530c39 0x1fea541c7ed07da)) (q (w 0x140455d4ac5958a 0x1c3c36e861d09ce 0x18642f085fb0e1a 0x1fe44e185510f26) (w 0x1c3656287ff0ff6 0x2a0c3868afb0fe9 0xfb43f6839f15ee 0x2a0e2d086228e1b))) (q (q (w 0x16841f68af71465 0x9bc2e0470d8e1a 0x1fa416487289577 0x16f2562c1b30362) (w 0x2aec2c34af78a9e 0x17a41f686189577 0x45418845e98e1a 0x2bf62d08a3295f7)) (q (w 0x1afc3f784270ff6 0x11a425485e907da 0x1fea254c70d08d6 0x2bc257fc4271466) (w 0x1fbc2d0861709ea 0x12a438683ed0b56 0x2bc607b84708953 0xfc2254c4a90c45))))) (q (q (q (q (w 0x2c062c2858300d6 0x2c0e3fc8ad90ff5 0x185a577c3ef15dd 0x2c1e2f68b0589ea) (w 0x1fbc5828aff0fe9 0x2ab43f24b058c42 0x13fc3b881a70d96 0x1fd44e1861709ce)) (q (w 0x2c1428387f30f26 0x1c342f484a90bba 0x1fba556c7f107da 0x17b45564aff95fe) (w 0x2b142e0470d8e1a 0x142457f87f4955b 0x12a4310870d0a0a 0x185a254c3ed0bd2))) (q (q (w 0x141c28f45e992a6 0x2b161dc84908e1b 0x1872229c4530951 0x114c1cf8aff87f2) (w 0xfb429685830fda 0x16f2229c4a90b52 0xd7c2f844a98ab2 0x11942ea844f01d2)) (q (w 0x114c1f687ed0bd2 0x13e41cf45f18fe6 0x1fb422985f1088e 0x17c6042819888a7) (w 0x114e1f684530c39 0x26e2297c38f0a5d 0x7bc11649b981ba 0x113e1c6844e845b)))) (q (q (q (w 0xf021e3c389078d 0x7cc17a43c18712 0x11461c6845085eb 0xfc2133c1f104cd) (w 0x7bc11843f18716 0xf0e1c483c28463 0x24d2179c1f305e5 0x1424481493583e6)) (q (w 0x288e1b88a229207 0x17922abc5330aad 0xe041d645e58a6a 0xfa61c183e8875b) (w 0xb82129c1e904a5 0x79c10a42e183d6 0x11161c28444842b 0xeaa10bc1e7042d))) (q (q (w 0x7b429543ab8702 0x112608f84488a57 0x28a251bc509146d 0x16cc4654a298a0a) (w 0x2c262838524960b 0x2a4a538c53514e1 0x18c40024a93870a 0x18ce31980048c63)) (q (w 0x12314c6290009 0x18b4002462b8c56 0x18b633281f8800b 0x7e2332c66703f1) (w 0x19ac0fc46678cd2 0xe46354839083f3 0x193a32cc71b0cb1 0x1b84328464f8e1e)))))))) (q (q (q (q (q (q (q (w 0x194e35286528ca3 0x19ca334c7170d61 0x1c64341466b8e2e 0x18a638c86288ce7) (w 0xe42332c7190cc9 0x1c2431543918e32 0x1a0e38486aa8c57 0x12352c6f70dc9)) (q (w 0x1bdc33340058dee 0x192636c86488ccf 0x18c2354c6d90d8d 0x1b6435646318db2) (w 0x195e34b86568d57 0x1a22338c6970ce1 0x1a5c31946898d2e 0x7be0f780188c67))) (q (q (w 0x620ffc1ff0031 0x79400c41f583ea 0x7c60f8801883cb 0x620f9c1f30031) (w 0x1f5400c41fd83fa 0x1ab63c880188d2f 0x62358c7d90031 0x1f7400c46c78fbe)) (q (w 0x1b863b780188db3 0x62372c7e30031 0x2c10340198e4e 0x4600882068017) (w 0x81a00ac015040d 0xe1c29542078f86 0x1194544452b8a62 0x7d61c781f48a63)))) (q (q (q (w 0x1a5a0f2c7c103c9 0x1e74356469790b6 0x1ac642f86b08d5b 0x1b62363c8650d8d) (w 0x1dec37046d990c6 0x1b9643486e48dc3 0x29c200cc7330031 0x19c4e046f783d6)) (q (w 0x1c3e0d68a968e13 0x24d238bc6e70a55 0xbc1e147198632 0x4400581f28e37) (w 0x1dbe27d85228e4f 0x17023c8c36906e9 0x39452447c187fe 0x5b41af47c38012))) (q (q (w 0x1f66074835e8fab 0x11e23eec6310d0d 0x180a3efc5ff12e6 0x56456747e391a6) (w 0x24d62cc8a3290b7 0x177a4b9c46314c1 0x188a4e0c5db08ca 0x4343194a618b5e)) (q (w 0x2b42538c19b0226 0x3ac2274a8983b6 0x13ec0e88522952f 0x2c3646a86029617) (w 0xa5c2a78b0f86f2 0x188a588c5c10b7a 0x2c4da4b138b46 0x17724dac011002a))))) (q (q (q (q (w 0x56453e4b158872 0x293e16b8a4e962f 0x2b6e32e84ab15b5 0xd7a58cc1151365) (w 0x41453b4b1b85da 0x1f7e08487de963b 0x2c7e3fe860f0fe5 0x2a243f44b2188a6)) (q (w 0x2c8e45c83749513 0x1dc2592c5930b81 0x41456d4b2782b2 0x2ca6084847895b7) (w 0x2392595c02d03dd 0x239625581050352 0x25c438586fd0bfd 0x199437a8556965b))) (q (q (w 0x1996282851e8aaf 0x6a453e46f58fe2 0x2cc628386be965f 0x1f0a599c327059d) (w 0x22bc1bc47c381d6 0x7440cf81d30fd2 0x2cde017849a966b 0x28ca59cc3f90b05)) (q (w 0x2cee2d083ed0a5a 0x26d259ec1bf1319 0x28242ae8b3f8bde 0xfe412d8a330b7a) (w 0x1fb458085830b0a 0x151a1f6c5a107da 0xe7a5a0c54f0412 0x18745a1c4ff0a02)))) (q (q (q (w 0x17b42238af0968b 0x295e2338a5695e3 0x11425a3c2c11369 0x2d2624c849101ca) (w 0xed42d1855b0a89 0x2d36164837c9697 0x2d2a5a7c3b50a89 0xccc4da4b518a5a)) (q (w 0x2d561ec85bc96a7 0x23725abc29706f1 0x14b42c148dd8b52 0x17625adc5a916b3) (w 0x176a5aec5ed088e 0x34c2224b5f8bde 0xdf2069c47708f6 0x1b5c2794b61839e))) (q (q (w 0x168449c44f38d06 0xdd44a585148daf 0x252e2f085da9273 0x2d8e2a683d90a8d) (w 0x17042f78569168d 0x1fec2c78a090dae 0x28262148729084e 0x282259ec3691679)) (q (w 0x2cec1f64a098b42 0x1f9c2028a0907db 0x1fcc30787fd0c26 0x2a0c5574a09955e) (w 0x2d641fc8b009677 0x174c30c4b478a5a 0x10142858b3a96b3 0x2d542484b3b8a1a)))))) (q (q (q (q (q (w 0x2d9e1ee86d696cb 0x2d962d0858f16ca 0xb5c17683110fc9 0x17bc17485da96d3) (w 0x158c2cb89b516d7 0x16a41da88dd1602 0x2db61cc87ed0a5a 0x2dbe528823d1369)) (q (w 0x174658085d10c31 0x163c1f6839916ca 0xd825b8c7ed0b42 0x2dd61328b7382d6) (w 0x1f9c2028b71155d 0x1fcc30787fd0c26 0xfb45574b719676 0x1ff430987e7080a))) (q (q (w 0xde21f6c7f30c1e 0x22dc3f48b778d32 0x26d40cb8569151a 0x161c1af825b02a2) (w 0xfc42f785d301fa 0x2dd430c8497052e 0x2d9c2e08aad1602 0xe643f6858f16aa)) (q (w 0x1ff43c98621155e 0x140c2028b3b0c1e 0xfb41cd850d0732 0x184c3f38b711412) (w 0x2ac42e84a098fe6 0x18841f683991412 0x1fcc30787fd16e2 0x148a1f6c4050fda)))) (q (q (q (w 0x13345794a0983a6 0x3c2274a8d893a 0xe9c23d4aad87e2 0x2ac612d8360955f) (w 0x2bce1cd83b51691 0x149259dc5050a49 0x156c2974b4996ce 0x168436b8b0116e3)) (q (w 0x2d242294b798b1e 0x2dee1f687f5163e 0xa9c08481070429 0xde423d853f0ce2) (w 0x1a8c4b888b50dd2 0x251438a870b0a56 0x1fe42a881b70c06 0x82452e41078ff6))) (q (q (w 0x11ec29f80fd0212 0x180c3858971116a 0x23743fc8551074e 0xf5c1ee87f10e9a) (w 0x149424e84b9099a 0x1fcc3ff86130fce 0xfb43fa8b1f08a6 0xde210acb7b0ff6)) (q (w 0x2cfc30c4671834a 0x1a8c33887e9117a 0x1dc41d3853b0de6 0x13f414b85290ff2) (w 0x2c045a3854f0ad2 0x163c36b85270b82 0xe6420287ed16ce 0x1fc43108b1f08a6))))) (q (q (q (q (w 0x1fd410a87930a0a 0x14a44a5494587da 0x1c2c5b4853b11d2 0x1b3c4b8869311f6) (w 0x15441d38a8d0da6 0x1d3446e81050ff2 0x127426683d707ba 0xbc4227494b88a6)) (q (w 0x14b430a85d90bb6 0x12ac0834a5d968e 0x92c2b641078e9a 0x53c4dc835e9603) (w 0x1c004803302da 0xe6c02383e3078e 0x1fa45688107167f 0x1fe41d38b010ee2))) (q (q (w 0x10141cd862114ba 0x252c29384fd0fda 0x1ffc3c986130fce 0x1fc44a287fb0fe6) (w 0x171c22982150a0a 0x41e1f687f5163e 0x2c72568cad10ff5 0xba425581a1162a)) (q (w 0x2cfc4da874d0bde 0xdf41218ad1057a 0x56452e8b01020e 0x252c29384fd0ee2) (w 0x25143fd86130fce 0x14143f887930fe6 0x10143f682150c42 0x2c7c229839b0ffe)))) (q (q (q (w 0x1872083c3ed0fea 0x2b4c3fa42158b1e 0x2a2a4a2c10707da 0x1fe432e852d11a6) (w 0x13841d083a714fa 0x2c7c23c847b0872 0x1ffc2558107033e 0x2c9c0cb494b820a)) (q (w 0x1b4c351890d166a 0x25143a681051296 0x1fcc28f86210f26 0x41c0cf83ed0fea) (w 0x1fd437a82150ff6 0x1c2c30146f587da 0x15441d38a8d12e2 0x8543fd849d0f26))) (q (q (w 0x1bd425c87f10ffe 0xfb43fa8b1f08a6 0x252c46e87f89297 0x114c37a83d707ba) (w 0x1bd61f687f5163e 0x14644a28a830ff5 0xfb43fa86f5020e 0x1fe42d48a5c928b)) (q (w 0x19744b5847b074e 0x1d34255810514fa 0x10143f68473128a 0x2c7c229839b0ffe) (w 0x184c3f38107033e 0x13f43b8879302b2 0xfb43fa86f50fe6 0x2d942d085d0928b))))))) (q (q (q (q (q (q (w 0x297c1cc894b8b1e 0x114c3f681d70e52 0x1fb44a54a5d880a 0x18d4383494b8732) (w 0xbe422d85e504da 0x180c1ba8379041a 0x1a6418983110bfa 0x197445b863711a6)) (q (w 0x279a52fc103032e 0xa9c07f81010116 0x65c0cc826d06d6 0x1a8c486837506f2) (w 0x13942038b028117 0x17742ed84390a52 0x1bcc38a85fd0bc2 0x1f94176808b0daa))) (q (q (w 0x1ebc3f587f714be 0x1d34273819f0b8e 0x13f43b8815914ba 0x252c3fd85510f26) (w 0x2db43fc81070a32 0x1f9c22989450fe2 0x1fd437a87f30c26 0x1ffc2028b1f07da)) (q (w 0x1fc44a587fb1512 0x41c37a8519128a 0xfb43fa8b1f08a6 0xedc24c408b880a) (w 0xfb616485c0820f 0x151c2a280350459 0x13962c885bc880f 0xe7a36ac565073d)))) (q (q (q (w 0x151225ac4bf096a 0x157c5a746f58abe 0x15141eb8ae48ee3 0x1344264839e8f5f) (w 0x1fe62cb861c8fef 0xbd24a2c5f50c35 0xd744a5c36101ce 0x29762d4852e93cf)) (q (w 0xc7a52fc2430b85 0xb8c1af4a8985d6 0x159c12185be9517 0xb2a546c58f0b42) (w 0xe6c5904ad184de 0x2c842b589b495a7 0x139c3fc4b038b2e 0x2c8612d835c962b))) (q (q (w 0x65a593c2ed11a1 0xba42ee4b358206 0x165430c4b4f8bd6 0x2db62cd861896d3) (w 0x1fec5bdc58f0c31 0x22c58f85e7154e 0x176454b85da954f 0x14b42d48770952f)) (q (w 0x2dfe13b80c096fb 0x2c0c1808a5b0bb5 0x132c2f3860d0c32 0x2a9c0458b1f08a6) (w 0x2e06180835c94b7 0x1f9c30c8b030af6 0x14143f98a970c26 0x132c2f3860d15a6))))) (q (q (q (q (w 0x22c58f8aa708a6 0xfac20a408b94b6 0x22c35f87ee88a7 0x2a9e1f5839e94b7) (w 0x1262569c27304cd 0x290a46cc3bb11b2 0x1862581c39b0be6 0xb042e04b838b2e)) (q (w 0x129c5944b858b26 0x6640aa8a709653 0x2e1e2ca861c94e3 0x23042c54b89873e) (w 0x1452460c5ab07de 0xe6c28148e791ce 0xa9415386349717 0x2e360a88198854f))) (q (q (w 0x28ba5c7c1150335 0x153c2a54b9187f2 0xdf415e89849727 0x2e5e1ec8414972b) (w 0x12525ccc3ef0835 0xf125cdc44d024e 0x295c1cf43c58732 0x2a425cec58f16ce)) (q (w 0xafc2e04b9f822a 0x2e8e2c785c09743 0x2e963f283310e99 0x2b5416182bd16a5) (w 0x6c439481ad0e9a 0x2b32394c1b30fd2 0x10e427085dd159e 0x2e92566c6130fce)))) (q (q (q (w 0x2b3423c8115020a 0x25c4371890d0bce 0x2b3256ac5150db6 0x1e4c28487f1143a) (w 0x2b3604587ef0fe6 0x8f41918b211369 0x1f943a682ed14a2 0x11e407e8115020a)) (q (w 0x1ffc30987e7159a 0x24344b888d315aa 0x145437186db0dba 0x2c7c3f987930fe2) (w 0x1ffe04587ef0a12 0x29a419b8b831369 0x270c25385e70e9a 0x14243f887ff093a))) (q (q (w 0x296c58f808b0fde 0x163c57a474d8fea 0x1e4c394874c8fff 0xef42a547298fea) (w 0x394562474d8456 0x270e1dc85090932 0x143e394850f0fe9 0x296e2a283dd1209)) (q (w 0x1bd2566c5990c39 0x8b237ac5af0762 0x17bc5b74ad58476 0x3f408a8ac70fca) (w 0x13743098a770fce 0x14243f8879309b2 0x2c7c3f98b150c46 0x143c04587ef0e52)))))) (q (q (q (q (q (w 0x143e04587ef0b56 0x1a6430185b706f1 0xbfc2fe45b791a6 0x1ca4288850e8f27) (w 0x10fc23c450f8fea 0x1ca621f84768a23 0x1f9e1d7844d0921 0x2e223fac92b06bd)) (q (w 0x26743f74ac792a6 0x1fbc2d5850f0116 0x132c4a9408b8116 0x2a1a287c5250a46) (w 0x17bc30d4b158206 0x2d4e29685da963f 0x2dbe1ee82470ae5 0x24125d2c5d30b11))) (q (q (w 0x3940f74ba78a5a 0x98c2c34ba98062 0x2eb612f83609757 0x12625d7c4271011) (w 0x10ac3954bb1897a 0x2054213880e9767 0x2ede214872a976b 0xd925dcc42b1011)) (q (w 0x19c0f8436584c2 0x2ef6296858a9777 0xa0a5d7cbaf1029 0x12b447c48c5918a) (w 0x5740b08632977f 0xa6414d862c9783 0x57c0b186309787 0x13ec27b839e978b)))) (q (q (q (w 0x7e25e3c51f09ef 0x2c120fcc2990536 0x443da4b0587d6 0xa2c56a4bc9802a) (w 0x2c5e44ad5805a 0x11a423085d89793 0x2f3613083609797 0xa525e7c52d1795)) (q (w 0x188a5e8ca130462 0x4144d44bd38a12 0x2f5610e85469353 0xfc25ebc2e906b9) (w 0x2f662c5858507f6 0xd7a5edc2bd06f9 0x15445874bdd85e2 0x23cc29f4b0f8542))) (q (q (w 0x36c0c848f38c06 0xf8402640db831a 0x1ed2026c0c7049a 0xe7a5efc09f0136) (w 0x16a45e787af07ba 0x8741474be18a5a 0xd84073835c97c7 0x2ece5d9881497cb)) (q (w 0x2f9e19983391791 0x17925f4c1590331 0x1702382c2fd0e0a 0x6f43b54beb8572) (w 0x2424053841a97db 0x243e1dd890e97df 0x282e3918a0b0f49 0x14f25f8c30505e9))))) (q (q (q (q (w 0x2ea424c4bf38aaa 0x8244f74ba98922 0x2fd62a2854d0a9e 0x17025fbc6ef0a81) (w 0x18f41414bf9855e 0x25964b2837897f7 0xbca5fec0e303e5 0x2ffe2ef85d9060a)) (q (w 0x1254600c3d70785 0x10ac39d4c038936 0x7c40f78294980b 0x1534120822c980f) (w 0x7143ae4c098a8a 0xda40dd83769817 0x303e4618898981b 0xeec51b84610931))) (q (q (w 0x271e2d789c69823 0x1532609c3b51811 0x2b4c2c14c15877e 0xee42a64ad38b16) (w 0x30661da839e982f 0x186c30c83ff0a05 0x2e662d58b989837 0x107260ec2a112c9)) (q (w 0xf6424c44818902 0x21c1424c1f87ba 0x12540178c009843 0x14c430c4c018936) (w 0x308e1b0835f0aee 0x3096016802f0a99 0x225a613c3b50931 0x15642a34c29841e)))) (q (q (q (w 0x1dbe3b784c69857 0x1872616c5ab0839 0x179c54f4c2f8b3e 0x16942b285bc953f) (w 0xe3425a8a969863 0x2f2c2f385d916d2 0xc045c1872696d3 0xe340758b6914d2)) (q (w 0x2da62f385db0bb2 0xfee2c283fb0b15 0x2f2e410842b0e59 0x20da48bc2a1122d) (w 0x30d641e8c33884e 0x30de04380930e45 0x30dc3cf80830e69 0x30e62138842986f))) (q (q (w 0x26a2614cc29101d 0x45423c4c3b874e 0x30d661a8842987b 0x20f43cc81b10e5d) (w 0x1e7c21387a4987f 0x310e5da88089883 0x1ea2622c1031365 0x24a461f4c419882)) (q (w 0x2a1a623c19f018e 0x109c3cf4c49822a 0x24c3cc4c4b8f52 0xadc4224c4d906e) (w 0x2c3634c4f8e86 0xaac3934c518022 0x2c3dc4c538562 0x16c41184c558022))))))))) (q (q (q (q (q (q (q (q (w 0x20b2146c291051a 0x7bc1474c578856 0x81c008800b03e2 0x316e21386d898b3) (w 0xa4414780611655 0x2084214872c9657 0x315600a8c5498bb 0x2caa62fc4271041)) (q (w 0x5462c4c6197ca 0x3186630836098b3 0x1e7462c8c6384aa 0x319e215879e98cb) (w 0x1ab2634c46308a1 0x31ae00a800b0022 0x31b630c846b0bed 0x1ef2637c42b0e45))) (q (q (w 0x31c60058011002a 0x31ce1128121063d 0x17025fcc5a717f1 0x10a441b4c7584e6) (w 0x17fa63bc72f107a 0x10a43974c7991ce 0xc0418b834298f7 0xef401b4c7d847a)) (q (w 0x32065b183c098ff 0x20e2641c52d0a99 0x151a642c841074e 0x10d44214c878a5a) (w 0x90c11e828e9913 0x165c63687f89917 0x323645a853c98db 0xd7c07980f505e9)))) (q (q (q (w 0x118c2274c8f8316 0x17da649c5dd1923 0x1040a74a1b9436 0x2fe62cd8bf8992b) (w 0x95c64bc5970b09 0x280264dc5ad1933 0x10d43964a018852 0x109c4474c9d905a)) (q (w 0x1d72650c86d193f 0x2082651c8930962 0x2f2c4164ca58856 0x32a62d285c2994f) (w 0x32ae41384ed0ee9 0x1492656c58f0b7d 0x30cc4214caf946a 0x32c621387409867))) (q (q (w 0x1712659c5ad17b1 0x10d43a14cb58c0e 0x18c1b04cb79152 0x32ee1d388089973) (w 0x2a4a288c6cd0a21 0x2e021f2c3e707ca 0x322439743e784c2 0x32ce1308cb29913)) (q (w 0x162a488c5ad1221 0x301444c4cbd84c2 0x10a439b4c0590de 0x10ac4364cbf90d6) (w 0x32c439a4cc1911e 0x32c66028a019402 0x322a661c23f0189 0x3a42ee4cc584c2))))) (q (q (q (q (w 0x14142274cc797ba 0x1254559812a9993 0x333611482929997 0x333e04e80990d59) (w 0xa4a4fec9fd06e5 0x1884668c02b0062 0x33560cf852499a7 0x335e04d809f0d59)) (q (w 0x16e266cc79d12a5 0x33761508cdb8aa2 0x337e16082c718d5 0x53a670c5d30a5d) (w 0x76c2924ce3808e 0x1eac30787a299cb 0x2ec62828bb099cf 0x15c250bc5a3142d))) (q (q (w 0x33a62e085c50b46 0x163c675c5f50c31 0x33be214872299db 0x1e8a678c5670b85) (w 0x33d63cb8cf38c26 0x15ca67bc2971199 0x33e6305824b07ba 0xf761ee83d711b9)) (q (w 0x33ee1f5859516b5 0x2aa467ec6130f2d 0x1e8c35683ef0b16 0x27042d4879d0896) (w 0x91c149444b8a5a 0x112c55e4cff8a8e 0xef41d88cfb073e 0x1872225c52d0f3a)))) (q (q (q (w 0x112c2d4879d168e 0xd841794abd8afa 0x8841f8800f00d2 0x177c182859718d6) (w 0xed45b18aad0bb2 0xfec2c2844b0736 0x2ab629685a9157a 0xfc40038b5d0781)) (q (w 0x2af41fd8aad073e 0x112c29685a90f3a 0x2b042968b5c8783 0x2ab61e08b5b0f3a) (w 0x2b942c7824b0ae5 0x14b42d4879d155a 0x112e1e08b5b0896 0x1f7a556c2e516bd))) (q (q (w 0x8f463547df8956 0x162c5ad82730bde 0x2d8c54b852d0b52 0xf04225839b076a) (w 0x2da21e0c52d0b52 0xf061e0844b8a5a 0x9746048aad18d5 0x1534120800704c6)) (q (w 0xf0446e852d0b52 0x1ab4114826684bb 0x17642ed80eb05d2 0x153412e82050bde) (w 0x97629685a90782 0x33d255ec4e70c39 0x90412e8c6b04b6 0x237429685a90a9a)))))) (q (q (q (q (q (w 0xba467a425d8782 0x165c63585ef0bb6 0xf0446e854d0482 0x16a4296825d0b0a) (w 0xf06034816e84bb 0x105a465c5071195 0x12ac3a844178832 0x12ac3a744199062)) (q (w 0x12ac3724ae59032 0x12ac3af4cfb8e96 0x129c44e4d01894a 0x1d6a681cd010ed2) (w 0x221c682c87d0962 0x263c4a44d039a06 0x319e63387a8931f 0x2b2a4d5c5b11355))) (q (q (w 0x14f2683c49107b2 0x18c1474d0991f6 0x34362d686229a17 0x1492685cd0b0525) (w 0xafc6354d0f898e 0x9743d54d11858a 0x2cd60d08b349a27 0x188a68ac2e706bd)) (q (w 0xf6c0254d178b62 0x1c8c0e387a49a33 0x98451c41c79252 0xaf41618bc89253) (w 0x347627d8d0e9a37 0x134a68fc0931011 0x31a2269c399073a 0x16b44ca4c6981d2)))) (q (q (q (w 0x12a62d184a8932b 0x30fa5f3c32917cd 0x34046824c3f838e 0x2e461c58b909a03) (w 0x2b12465c5b31195 0x168c4d14ac58a12 0x114e2d584529347 0x1c9a487c509121d)) (q (w 0x172c3824727802a 0x30462848c108e0b 0x32b25f1c5b117c5 0x16bc60b4cad8b42) (w 0x2bc625b8af0982f 0x2c5a46cc50911b1 0x8146364b178342 0x2496006892498db))) (q (q (w 0x13925e8c5b317a1 0xe4c5bc44e58b42 0x34162d3862296f3 0x2ae05580070159) (w 0x2b609780090261 0x160c2c2806b07e1 0x4c61038726825f 0x1f9a393c4ff15e1)) (q (w 0xbc466347e78a12 0x120623f848095e3 0x2d1a663c5a11649 0xe645bc4b478b52) (w 0x2e9e2d48ba696f3 0x17424e5c5091395 0x191404b45d1871a 0xac59b40978c56))))) (q (q (q (q (w 0x2cde15d85c28c8b 0x26d229fc3a70a7d 0x12624dac3270642 0x76c6374d218786) (w 0x2d8c2b94d238f4a 0x319c3914d258a8e 0x348e2138d2298cf 0x99a693c973152d)) (q (w 0x34a62c2858300d6 0x34ae45285511159 0x1b92603c015180d 0x34b60058011002a) (w 0x180a640cc810a99 0x169c5f548e791ce 0x34be070816c97d7 0x1ea698c0e10255))) (q (q (w 0x3841af4d338806 0x34de2d085c09a6b 0xd74574825902d9 0x2ba617685dd06be) (w 0x170a69cc59b0c39 0x286c5b64d3b8ad2 0x9cc1ae4d3d8b36 0x1d0c21588769a7f)) (q (w 0x4400a81f49a83 0x93c1ae4d438016 0x351e17181309a8b 0x1a526a4c01503dd) (w 0x1a40b646678cce 0x15ba34acbe506c2 0xa2420d456f972e 0x2e5e2a885fc8513)))) (q (q (q (w 0x31824cec5b31339 0x189a6a5c2610b5a 0x54c3194627814a 0x26ac297415382aa) (w 0x353e04e82949a9b 0x29762c38a5d0b11 0x354615e82c31a8d 0x1e926a9ca1b0c31)) (q (w 0xf5c5174d558a2a 0x28be24a849b1326 0x355e12d8abf18d9 0x162a6acc3b3082d) (w 0x15742e14d5b8b5a 0x357e1d3879e9abb 0x3586255810913dd 0x358e5c08c8b1a85))) (q (q (w 0x3596192832f1a85 0x2c00880150e95 0x35a612a8be49acf 0x35ae00a800b03e1) (w 0x1f1a6b6c50910d9 0x35be00a80110016 0x35c6439820f1011 0x14f26b9c8bf0509)) (q (w 0x55c3c048bf917e 0x35de0cc89271aeb 0x28126bac1651ae9 0x350c0f88d798b42) (w 0x2c19a833b040e 0xcec008833b066a 0xcec19a8015066a 0x3451e8ab29af7))))))) (q (q (q (q (q (q (w 0x2ace0438876947b 0x35f608a81030eb5 0x35ec15f8cb50c31 0x83c5204cb58b1e) (w 0x1f4c27687ce9483 0x4400a800b0dc2 0x5400587d29af7 0x5943b54d7f8022)) (q (w 0x5643ba415b82b6 0x1e5c08288229b03 0x4144054d838ea2 0x1d8a6c2cd7d0e9e) (w 0x1cea6c3c20f0206 0x626c4c1a9035a 0x546284d8b8022 0x363610789ba98a3))) (q (q (w 0x229a31dc63b17d1 0x5ba6c7c819041e 0x10226c8c013002e 0x36561d38d938126) (w 0x33726cbc1150625 0x293a31cc2a10c72 0x17f4187853d0bc2 0x293e46986370dda)) (q (w 0x2afa64bc25b192d 0x1bbc29e4d9984b6 0x366e0d583748ddf 0x367608f812303e1) (w 0x1c19b83250255 0x17bc44d4d9f801e 0x368e30988889b43 0x3686444860f1b41)))) (q (q (q (w 0x369614f80831365 0x210a344c6890e0d 0xb32457ca25115e 0x1dec2634da78486) (w 0x13ec42784c69b53 0xdf26d5c4bd0efe 0xc5c1474dad856e 0xcfc6b74daf86ba)) (q (w 0xbb42ee4db1866e 0x2836506891a9b67 0x28ea6dac0e30929 0x163c1f64a3b840a) (w 0x22dc32643ed8b42 0x36e6309887a9b6f 0xa4a6ddc8b7032d 0x20c3d0421b8436))) (q (q (w 0x36fe349830e9b7b 0x21ea6e0c26118c1 0xa9c3834dc38c1e 0x94a6e2c5e5054f) (w 0x1f0c2274dc780a6 0xab415987ca9b93 0xa046e382849b97 0x37360b489489b8f)) (q (w 0xe7a6e7c16906bd 0x83c29e4dd196c6 0x271e04f89c69ba7 0xa4a612cc251901) (w 0x17026eac0a5044a 0xfac2c34dd78b22 0x149a6edc5911bb3 0x2c2c6874ddd899e))))) (q (q (q (q (w 0x21f439b877f1bbf 0x67c0d981af034a 0x37860d5875b109e 0x378e2ef89c1089d) (w 0xa4a6f2c1cb06f9 0x10a44354de780fa 0x156e2ad85c29bd3 0x2d826f5c1110c49)) (q (w 0x10442a64b61856e 0x17844f44ded8526 0x36e66dc882293d3 0x2d4e2a88b531101) (w 0x1aba6f7c4c70a4d 0x22dc0cc4df1895a 0x22dc1ab81969be7 0x19741a78a4a9beb))) (q (q (w 0x34ec1cf4a4b832e 0x37de2f3861a9a77 0x186a6fcc33f0f95 0x165c57a4dfb8612) (w 0x37fe2a78ca89bfb 0x17044de83ff073d 0x100402685c49c03 0xb246544e0387fe)) (q (w 0xa1c0c983149c0b 0x14ac11c853c9c0f 0x18cc31286e90c5a 0xa041438089011e) (w 0x42c6f54e09841e 0x13ec26285249bd7 0x30861078c209c17 0xa02705ce0b0a45)))) (q (q (q (w 0xb6c1aa8e090532 0x257445a830f05b2 0xdd4308869911c2 0x34da16cc20f0366) (w 0x16641cf4d378b1e 0x3374169830e9c13 0x1c0c2f242d3841e 0x180c29584ad0d4a)) (q (w 0xa12352c53d0bfa 0x2243184703852e 0x3ac1794e0d811e 0x1c2c3c986a49c1f) (w 0xc3c347895d11f6 0x14b42f68dd08d4b 0x36143d047938b52 0x38062338e009ba3))) (q (q (w 0x2d4a708c91f0505 0x22142ff86030bc2 0x32062968c8096a7 0x161a709c2bb0b81) (w 0x1b5270ac26f04ee 0x16762e085c30b3a 0x1b5616382c10f95 0x2c4270bc0730185)) (q (w 0xc2430c4e199a06 0x387608e89489c37 0x1b5a571c24b15c5 0x14b45564e1f848e) (w 0x1e4e2ca87929c43 0x17f4301845b0bc9 0x389614b8d369c47 0xb0416385ef0f95)))))) (q (q (q (q (q (w 0x2d1650b8b449c4f 0xe7a714c24b0b7d 0x2de44a94e2b8ad2 0x38be0eb85229c5b) (w 0xb82718c0730321 0x20c58c47dd8fba 0x97c5b94b19853e 0x38d613783609c67)) (q (w 0x36ba71bc9751b2d 0x7bc18f4daf84aa 0x81c00a800b0022 0x9c40c74e399a8e) (w 0x32a271dc15106c2 0x5dc1ba4e3d8aba 0x1b7c34c8acf0a2a 0x38fe348895d1302))) (q (q (w 0x224a720c0a10a15 0x34cc0604e4390b6 0x59a722c09f0b82 0xd7232ac62b0caa) (w 0x247c1434e479a8e 0xd82724c19b123f 0x2941494e4b84e6 0x393e04189ba9c9b)) (q (w 0x1b2245cc8b90331 0x35c22281670cae 0xe041c2847c82cf 0x9fc149808a8caf) (w 0x9fe14b807d0412 0x1f760f580d50fb9 0x3332728c0830e71 0x25545674ccd814a)))) (q (q (q (w 0x199c1b74955822a 0x199e26c8a7686df 0x250a729c0a31425 0x109c4544e558106) (w 0x39661d389f29caf 0x353a678c2c719e1 0x175c5b44d4f84c2 0x397655881309cb7)) (q (w 0x29e45c74e5f86be 0x398e02a82869cc3 0xa52732c067157d 0xa7c72a4e67814a) (w 0x39a630787aa9cab 0x224c72884a51cc1 0x129453c885a9cc3 0x1c82735c8ab0f12))) (q (q (w 0x39b642d8b8f0106 0x203428a88eb17d1 0x23ae4bf877314de 0x2052737c4a50a29) (w 0xd72738c8130ab2 0x10a43a14e7384c2 0x56453d4e7590ee 0x39e60478bc49cef)) (q (w 0x1a9a73dc27f171d 0x1294449442f885e 0xd7a73fc5151cfb 0xab41484e8182fa) (w 0x347c3ca4e8384aa 0x3a163e686549a3f 0x11cc6c281090e91 0x35e06b86549d0f))))) (q (q (q (q (w 0x414744c0930335 0xacc10c82929d17 0x81c0088d6a9d1b 0x25146fb82f49ad7) (w 0x4c2747c16902fa 0x3a4e12d8e91867e 0x29a40a58b7f0261 0x179c57a809b00ba)) (q (w 0x3a3c17a81e302da 0x3a4a5bfc33701ce 0x2112749c361066e 0x2dfc72e4e958c1e) (w 0x397624e8337067e 0x2034307844b102d 0x3a662f38c1a9d2f 0x2ad43d1860f0f56))) (q (q (w 0x2aac20b83a11d2e 0x132400380130136 0x5b40f1869509a2 0xd6c0738e8f16fe) (w 0x2a5a555c19f02a2 0xcdc7484b7f8bce 0x37662ca8dd89d23 0x2aae72e8aab1d25)) (q (w 0x29e272ec6a31391 0x226a53cc85b09da 0xcfc6b54e938c1e 0xcfc12d8d6a9d2f) (w 0x350a74dc33706ba 0x179c4cc8e9d94d2 0x54008816c9d3f 0x160c1c58aa69d43)))) (q (q (q (w 0x3a8e7498888954f 0x22a2555caab1d35 0x2dd43634e9b8c1e 0xbb47514ea58c1e) (w 0x165c34a85869d4f 0x161a754c62104b6 0x183c3634eab8b2a 0x1f564c587d49d5b)) (q (w 0xe7a555c3311555 0x183c4424acd959a 0x3ac634c89c89d5f 0xd84127828311c2) (w 0x20c14f819f1d1e 0x3a3c1768eae9d1f 0x3a3e04581c90e6e 0x224759cdeb1305))) (q (q (w 0x3ade7548e909d6b 0x3ae608d86290c95 0x1e8443d8e8f1d6d 0x3a3e2848aab1072) (w 0xcdc19f8b210f95 0x262c4a44eb78a12 0x2aac7478eb69d77 0x38fc0e487809557)) (q (w 0x45462483111ca2 0x224c406883b094a 0x2c42747c19f0f46 0x163c55e4eb78b1e) (w 0xc4426e868a957b 0x1a2e08a84a512aa 0x1d1475ec0831891 0x91c6b54ebf8d16)))))))) (q (q (q (q (q (q (q (w 0x28142e085bd04b6 0x20542c786190ba6 0x1cac40b82e9086a 0x67c310860f1d7e) (w 0x1452502c2d70116 0x234c36f85ff1422 0x2724508c69d0d42 0x1e643d68723094a)) (q (w 0x3a3c0cf81c9140a 0x28160458aab05ae 0x102c1de8aa91779 0x8246c7852d0a9a) (w 0x390c32e8637062a 0x1a2c45688690f1a 0xb5c31081150c1e 0xb0416381309d7f))) (q (q (w 0xba448d88151a6e 0x1b8c351860f102e 0x25fc3b984ed0a2a 0x29e275fc5091d7e) (w 0x1ddc4018ec1894a 0x3afe75f8ec3908e 0x180c14b8dff0f51 0x1a8c46983791236)) (q (w 0x13b428a86e30dba 0x1e643d6876b094a 0x3a3c50281e31d7e 0xb5c555808b033e) (w 0x3a3e2c788aa940b 0x1d02762c60f1159 0xcb40054ec78b1e 0x3a5674a883a9d93)))) (q (q (q (w 0xbb4636832d1a8d 0x3b3616385c09d97 0x2812767c3ef0b0d 0x32da502caab1d96) (w 0x378c4e98cb78c1e 0xd740b4858f0af6 0x724740861d06be 0x13b473549d38a12)) (q (w 0x3022735c789102a 0x2d6c6f1840b0012 0x102e28486210a5a 0x1ea2765c6211621) (w 0xbf43ee4e6b9cd6 0x22dc4698acf0bfe 0x26cc34c869d0112 0x3b4608a82a11236))) (q (q (w 0x1a8c4868e7b06f1 0xe845c94e7b8c42 0x1b4c38a847b0c06 0x824107888d1cf6) (w 0x4542528e3f1b2e 0x224c406883b0f02 0x2daa5c9c6210f46 0x363c696853d0a52)) (q (w 0x153c16082c7114e 0x3a3c36b8d370816 0x1bb434c891b1cd6 0x3b14721865d116e) (w 0x22c40c87ad0f1a 0x25c432b8ed09c7f 0x26cc34c868b011e 0x45425282a11236))))) (q (q (q (q (w 0x1a2c2c78e6a8d17 0x246c40a4e438c1e 0x145437186a30b1e 0x1294721877309da) (w 0x183c34587889c87 0x3b462528a791d96 0x1a8c48d8ecb1cd5 0x1dcc27685150dc6)) (q (w 0x390e2528e431da2 0x180c14b8dff1cd5 0x1a8c46983791236 0x13b428a86e30dba) (w 0x38fc2528e430ed6 0x1e626ffc08b069a 0x78c5c98dff1d86 0x2aac045819f13a6))) (q (q (w 0xc8c71c49d3940a 0x390e0a08e3f865a 0x9947674e6b9a7e 0x23841404ec38c42) (w 0x246c1ae8699049e 0xc7c44782090542 0x129473581411d96 0x22c0cf88931076)) (q (w 0x39ae4e98a051556 0x163c2bd8de3196d 0xd7c1ae861d02d2 0x177a65bc1c91d02) (w 0x262c0b680e90af6 0x3b14767c35f06ba 0x36641968d6a9da3 0x3b4470d8ec506ba)))) (q (q (q (w 0x39de2768e769d8b 0x3b4673b898b0dc1 0x474768898b0d59 0x34fc71f80fd0242) (w 0x4743704ed1894a 0x31e2769ce3f0242 0x187476ac5e109ce 0x3f471f4ed78c32)) (q (w 0x3b0c7548ed31cee 0x4740fd4ed9894a 0x38fc6358edb8242 0x1e7470d8ec31d52) (w 0x67c7628ed11db2 0x28144e98e6b196e 0x22624e9caab0a12 0x1a6448d83791c4a))) (q (q (w 0x1e0c42d8a05916e 0x4546d2873b0392 0x32de41e819f101e 0x35fa735c2ed1d25) (w 0x1874139832d0646 0x39ae7358e8106ba 0x1f4a749c2c71a6d 0x38fc090811d1316)) (q (w 0x3b6c6bf4ec59a7e 0x386c7618ea91c7e 0x32dc7358ea71d8a 0x274c42b87a51112) (w 0x12bc21749d38116 0x66428a8163095a 0x44408588b70dbe 0x27246d286990d42)))))) (q (q (q (q (q (w 0x12bc353442f8106 0x17840cc85ff02c6 0x42c30d88b711a6 0x139c27584e90222) (w 0x10bc6d286990d3a 0x1cdc0418cb79392 0x1f2443f884d033e 0x3a9e3d0883910fa)) (q (w 0x26fc1878b410b71 0x1a6434f852d12ba 0xa8431c891b1102 0x18842c6858f1106) (w 0x3b1621686a69683 0x22408584ad095e 0x1b7c5f481970a2a 0x246c34c86a1116e))) (q (q (w 0x391276cc15909da 0x6c76c88830daa 0x1145a08ec31256 0x188416b82e90262) (w 0x213c3e4887f109a 0x14243bf87a110f6 0x4446dd4e459d52 0x56448d8ed90d32)) (q (w 0xe6c28182149b77 0x36ec4418a330732 0x22147228ecf0816 0x3a9c0e4877f0c1e) (w 0x21340cf86211016 0x221c41c87c910fe 0x274c43e887b0f42 0x102e284808b1556)))) (q (q (q (w 0x252469f83091d91 0x262c30e861b02d2 0x22141768e8106be 0x274c43d81e30c1e) (w 0x3aea555c40b0a12 0x39162848121023a 0x29d403e8931050d 0x17b4127826f0a06)) (q (w 0x52c104861d157e 0x38fc5288d3f15d2 0x183c44282ed1c8a 0x1e842058aab0392) (w 0x142404589d310f6 0x9cc4a5440b833e 0xe9c55a494b840a 0x350c6b5858493a7))) (q (q (w 0x102c2854aab8c42 0x1fda722c47315d3 0x132454b838f0b2a 0x179c174813114d2) (w 0x3a9e30788768993 0x22aa75dc60f0e85 0x11cc2854ecf884e 0x3b6e753886c9db3)) (q (w 0x4c41768e4b1aa5 0x163c61c4e4b86be 0x3b7e1008e4a9dbb 0x1a5417a85d30b15) (w 0x3b86310835d17ca 0x63a771c46f1371 0x1840b64ee589ce 0x1e240ac888e9dcf))))) (q (q (q (q (w 0x3bae1e184969dd3 0x3bb6750813106bd 0x2efa6fcc3371bf1 0x32fa5dfc36b0842) (w 0x21da65fce450816 0x35b4500860f0ffe 0x1d0c7638af49c8b 0x16d421487390c1e)) (q (w 0x102c65f8e451402 0x21c465b8734997f 0x20dc43c88490f8a 0x30dc6b6879f1012) (w 0x1b5c4f48618996f 0x39162da87151d8e 0x1cfc5928d5d0261 0xbdc17c830f041e))) (q (q (w 0xa6c0a8836f06be 0xdd40cc82970532 0x1a8c486869306f2 0x1c9439e87451c8a) (w 0xd343108bb70852 0x22c5008c7b02e2 0x142c65b8c3719de 0x222c27942f78116)) (q (w 0x67c17b81e28e4b 0x1a6217bc40b197e 0x1e944e4863f8c7e 0x21bc39d8087053e) (w 0x102c0cf82f7107a 0x3a9c6b642f78116 0x96c77086188e7b 0x3a5c1ae4bb78b2e)))) (q (q (q (w 0x2e1263dc3371d22 0x2edc63d4b858c42 0x3a6c4474cb7866e 0x32de0e48cb6997f) (w 0x37c231fc63f06f1 0x109428a81530842 0x1a8445b86df0332 0x13bc3574d5d8d32)) (q (w 0x3a4c55544f189e2 0x163c30c85ef176e 0x36ec43a81c90e7a 0x21243e288710efa) (w 0x1e7c404883710f2 0x7240cf8d6d10de 0x10945df85148d5f 0x1b6c14c829b06ea))) (q (q (w 0x13b445b863f0d32 0x1f6c44f88ab0332 0x1e244308ee9111e 0x1884592473d8126) (w 0x24c712863e976f 0x2fa26f8c08b177f 0x14cc44585fd11c6 0x1a3418748e38a6a)) (q (w 0x7a40f3868d850e 0xb1c2f78bc89c8b 0x3a462c78d370c32 0x22c2138df10e79) (w 0x18642f78cde9be3 0x183c3d5858f1a6e 0x37c421387a90f46 0xb1c2f78c709be3))))))) (q (q (q (q (q (q (w 0x2e142c78d370c32 0x183c42284271086 0x260a6f8cdf11076 0x37ac28a8421095a) (w 0x1db43c0816309ba 0x1db621287790f0a 0x214431984f11ab9 0x238c5f481550f9a)) (q (w 0x109406781110eda 0x22dc36f81990336 0x5561ba86990d42 0x5640498a050331) (w 0x20f43c187a51112 0x32dc28586af1be2 0x67c04582f70392 0x1abe19882f78816))) (q (q (w 0xa1a3b6c0930c7d 0x2944498824f0412 0x18fa3c2c2ed157e 0x30dc39a879f053e) (w 0x4943c248e38116 0xa7c75d87388f0b 0x22c61b87850c7e 0x2222471c8e319de)) (q (w 0xbdc0cf88e31cd6 0x238e2058ae903c6 0x183c0cc8b271089 0x38fa498c6e3121a) (w 0x238c63b4a059a7e 0x29d450348e38816 0x187430c807d04de 0x38fc0a58785157e)))) (q (q (q (w 0x183c43b82ed140a 0x22c0cf8d6d0f3e 0x38fa0a5c1c9024a 0x1db4150888f170a) (w 0x109c5df88a8940b 0x24c3c28a050c1e 0x24c3c28ea3024a 0x366471f4a058116)) (q (w 0x34f25dfc125140f 0x1ea471f8c77840a 0x28143d28bbf084e 0x1abc205819f0296) (w 0x238c17b8ae9024a 0x210c14b8b248297 0x38fc1048427050a 0x211432f8a510cfa))) (q (q (w 0x313441d860f17d2 0x20f441b87770f32 0x49447181c90296 0x102c17b808b15d2) (w 0x1cb20a5c19f0c42 0x291a17bc8011632 0x3954205c65f06a2 0x394408a8b8f053e)) (q (w 0x1abe412880d0e72 0x22c357861305ed 0x184c41342f79b72 0x67c17b46af9112) (w 0x238e0a58cf50296 0x20ac294854f1ba5 0x112c5b486ed0c1a 0x20bc32e849d0bce))))) (q (q (q (q (w 0x1dd4307885b14f2 0x223a502c801104a 0xa5c1508a479a6e 0x22dc34c837715d3) (w 0x1e0408a8369152a 0x22c5028613101a 0x33d4502cdb90d5e 0x52c0cf88e30392)) (q (w 0x32de30987389633 0x3ac2677cda50e71 0x3b043ba4d3d916e 0x2e4c6aec6131062) (w 0x20326e9c6af0116 0x374c72ac8010c26 0x129449c4dd39b72 0x1e5c3d1836909da))) (q (q (w 0x374c3b587ad0f4a 0x36437b49399b72 0x238c0e489389ba7 0x238e0a5819f1632) (w 0x24e640d86131075 0x238e198814b11c6 0x32da58cc6a106f1 0x91c1654e6b853e)) (q (w 0x139c69b86d70ff2 0x1b8c21a8515105a 0x67c045872d1cba 0x246c75b882c9d27) (w 0x32ac28a86e30d46 0x20942528e930392 0x22c0cf86211062 0x32ae471814b1b72)))) (q (q (q (w 0x39fc371835117f5 0xd646f94abd957a 0x2fee1bb89ed0d32 0x1ce421a888f157a) (w 0x2af673586131ca2 0x1b2427883cb01a5 0x44c08680890c66 0x22dc4b88a950332)) (q (w 0xddc27786110d32 0x12941b48157167a 0x1e0444587cd10a2 0x223a089c6131126) (w 0xa8414b86211746 0x724089861309df 0x22c0cf8cab157a 0x1abc471814b1b72))) (q (q (w 0xd4c0cc41138296 0x34dc43a440b8816 0x1aac1c080d28d93 0x34e5e181f90d8a) (w 0x7e629a85330bf5 0x44e089814b19e9 0x24e229ac23b0b7d 0x3172089c14b0226)) (q (w 0x184c6b646ab8a12 0x238e0988e9e8d8b 0x1aac3628429196d 0x52c35781130296) (w 0x2af671283788d57 0x22dc34c8427105a 0x20943ba809317d2 0x24c3624b3d9042)))))) (q (q (q (q (q (w 0x22dc34c89209747 0x2cf43098ba31aee 0x14240a5808b033e 0x1abc35581c90226) (w 0x24e40a58cf50296 0x262c0fa41138296 0x21ec08a880c8297 0x2cf60d9863e8d57)) (q (w 0x6cc14f80830c7d 0x2da42cb8d429747 0x2f0e19b833f15ea 0x2e8c39c860f0e86) (w 0x57c3534c5d8116 0x6cc3558cee9957 0x183c3458ec699df 0x1cac3a284a51dae))) (q (q (w 0x6cc6778ba30e6e 0x2e8c0454df3869a 0x39ae6cc800a9747 0x5ac0b487430032) (w 0xcb41918e4b0c1e 0x31746f98ba30e72 0x22dc5f44ba38116 0x272408a86990ee6)) (q (w 0x317604181b31b4a 0x37ce0d986ab1b49 0x2c6658c898117d1 0x2e8c0458c5d1be5) (w 0x3aa45468aaa9be7 0x246c3a08ec7066e 0x1cac73688b70d32 0x6cc0458df30e72)))) (q (q (q (w 0x34f45f44df39746 0x21ec3bf80831a7b 0x6cc0458df30e6e 0x13b44754df39746) (w 0x13b42174e6d8ee6 0x21fc3e488870efe 0x10be0d98c5d109a 0x1cdc3a28ec10e41)) (q (w 0x37cc6778e6d085e 0x10be5d181b30116 0x10cc27888cf14e1 0x1f3442887811cfe) (w 0x20c14f81b31116 0x3b0c7694a718116 0x1e2c1768ed11d52 0x2c6430781b30f1a))) (q (q (w 0x3974371829f14e2 0x29c60d9808b0106 0x29c443d8d3d0efd 0x6cc04580830662) (w 0x3f47548e3e94e3 0xcc43a284a51cee 0x29c439b87390e42 0x2e8c217850b0366)) (q (w 0xd7469f8d6a885f 0x29c44a5813094e3 0xe3c1c485449297 0x258e4b18d969747) (w 0x30f262ec1b31236 0x24344b88acf01ae 0x35e28a86e30db6 0x260456781511cbd))))) (q (q (q (q (w 0x3172677cd970d22 0x22c4068d3d841e 0x34dc1608aaa9be7 0x223c6788e5d8b1e) (w 0x37ce19b86211be6 0x2aac72fc25b13cd 0xcfc736c44b1296 0x37ce19b8df3111a)) (q (w 0x2e3a73fc1b31235 0x57c7624e379c6e 0xcfc2cb8bc89d27 0x183c40b833715ea) (w 0x1b8c351891a9d2f 0x34f474b4e9b8a2a 0x3a5e34c891a9a7b 0x385a74fc199116e))) (q (q (w 0xcfc6774e178582 0x33be10781b3066e 0x33c470b83371791 0x188403e8cef102a) (w 0x83c6cb4cef9a7a 0x66c678c65d0c6e 0x3aee3ff88169d47 0x33bc3078ea3102a)) (q (w 0x3aea677cd3d0366 0x33bc08a88150c1e 0xcdc7364cef9a7a 0x199a69ec8a5067e) (w 0x39b6365866789ba 0xcfc53885970261 0x183c19b8d3d15ea 0x33be6f9808b19de)))) (q (q (q (w 0x221457a85971bf1 0x33be677887b0c1e 0x19f418a89db0501 0x34f632e865f0c6e) (w 0x44c6778ea918f5 0x34dc40a4c7b885e 0x6cc4b1837899df 0x115c2e6816692c7)) (q (w 0x30f42ff8acf0622 0x1b4c38a88b712ba 0x317448d8e7b0d32 0x317625281150366) (w 0x223c6f9c58f1d95 0x224c25280d718ba 0x6cc04587cd10a2 0x2b3a06bc171069a))) (q (q (w 0x4540d98d3d1d26 0x127e24f84a30542 0x114251c2470189 0x363c2968d250a8e) (w 0x1b2a62ec6210412 0x34f424f8acf09ba 0x219c45087e118ba 0xa84307868b115a)) (q (w 0x4541a681b30b6a 0x127e044808f00fa 0x186416385ef1a59 0x183c4568e8f1a6e) (w 0x1f425288ab1c2e 0x22406b8e6d093e 0x4540d9808b011e 0xfd417e80d281af)))))))))) (q (q (q (q (q (w 0x17fc1e884570b92 0x30f428a8a871366 0x1f3444984a50c06 0x25ac46981151116) (w 0x2e3c45b86db0cba 0x363c4dd40d38366 0x3a3c69b8b45052e 0x6cc4348e7f1156)) (q (w 0x30f426c8514893f 0x1b6c069849f094a 0x197445b896b0d32 0x22c08a80d7171e) (w 0x199c28a40d38366 0x385c74840d78cc6 0x13a42188982893f 0x127c40a8e9b09d6))) (q (q (w 0x205c06b810d0c4a 0x1f404780890c1e 0x1ecc40881b30116 0x2052086c80d100a) (w 0x2f745ef8e9b093e 0x1b8c486819902a2 0x205224fc1b30a2a 0x6642c788b71d2e)) (q (w 0x127c27384dd0c3a 0x25fc086860f102e 0x22c08980d3101a 0x34e63d842f0366) (w 0x22dc2168cab032d 0x4360d9891b0d32 0x163c69b8e270c31 0x2214086849f9106)))) (q (q (q (w 0x1f2443f884d0c1e 0x172625684af10f6 0x183c442842d093d 0x12b42e48deb1306) (w 0x21ec044808f095e 0x127e426887f0f92 0x220c5a988d51235 0x22145a0858f05ae)) (q (w 0x6cc24f8ed70c1e 0x34dc44145c990f6 0x172431f82970542 0x22c069880b110e) (w 0x34e63d842f0366 0x22c5c98ebf1bfd 0x127c31f45c98366 0x34dc2c782971d96))) (q (q (w 0x221c3bf8dbb1106 0x21fc3e4887b1016 0x31ec06985c9109a 0x142c21781b30116) (w 0x10be03980be81a7 0x34a24fcdc31109 0x5ac6e645c98662 0xcb41918e6a8cc7)) (q (w 0xbb46f181f50ccf 0x351a345c16902d6 0xc8c6a98a7118da 0x632345c68b065a) (w 0xcb472546cb80e6 0x5b2345c68b1516 0x3a823f0c0070012 0x1a2c19683231d52))))) (q (q (q (w 0x1f3a408c0d30b92 0x3b7c776487f9d5a 0x1a2c408832d0646 0x61a069c0d30b92) (w 0x24aa2e4c36104e2 0x362a345c35f16ea 0x4c2408c00b002a 0x240b74305860a)) (q (w 0x440b748a1800e 0x188470a48d5802a 0x1ee2545c0c31377 0x20025a0c7cf0c26) (w 0x26c5454b5382ca 0x338a1e0c16f0782 0x36c2808b430fee 0xf0206dc07301e6))) (q (q (w 0x6cc17b80db00e6 0x36e45089791b22 0xcdc06d833f11a9 0x340098b4081b7) (w 0x2fc20789ba8783 0xf045a18047018e 0x1cc0c3818d01e6 0x235600b83c09143)) (q (w 0x1b1a0c4c0750311 0x4400589990c22 0x31546a180150262 0x36c4508337067e) (w 0x44c28581b305ee 0xdb81a6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(38,8596975459854200217740),(55,6383294111765882896523),(69,1425454),(75,1582191371073917348503010435743750),(85,113261375783055),(86,117659959230615),(105,37222907389215630917161391803781881887),(107,29319808829440770737168406),(109,2776747707274395035568159153809904489185419295),(131,8191327264457543041159),(134,84565774196360056247480059337832301881151885198573574),(137,8265145753303577272473),(151,1071986468854546636),(152,98968060395688),(165,1022419931696873606),(169,123615100178952994481725446),(170,25922400329552147678393673348104314894),(173,85768014356507),(179,282277532887434866873424109578),(196,66498483964537087903039633),(227,123154966519841),(242,80273610948643),(247,873790146729820294),(248,873792345753075846),(249,873796743799586950),(250,124804368777350),(252,206716307021912),(253,873791246241448070),(254,873793445264703622),(255,873797843311214726),(259,107214464712872),(266,1974492),(267,10847144912192706764806),(269,8781442908838773768327),(278,819750800968704134),(279,126455515504774),(280,1035927981128999046),(297,1342104577746755594),(302,16309346334),(307,837765199746654346),(319,130845172359183),(324,71939277553795348355735723),(326,55012618834602977764950150),(334,13577348635934796931113),(339,112736502093620529255030818),(360,1080969475564880016),(361,299615645646426766220475121711),(364,140212952488931117681977780938499040755743),(368,11289920815357093109778),(377,837769598330101906),(378,1089971177462849682),(386,134702188298408),(418,136352328237208),(420,136351657074840),(434,102816284008602),(439,247606446115881701997610811420),(456,14499591248083033849922),(469,12027736546106405347334),(470,12027736550504451858438),(480,13087752338),(481,1035941177416278150),(482,8486502190685307379906),(483,1035945575865442438),(494,133606166700233),(498,2028466291749516073564784185065478),(499,12550840495),(500,1486237360156401674),(502,16174817425),(504,113263389532298),(509,130857051988138),(515,71939646596776408078729384),(517,18438295681122415426134030),(523,113813011087502),(524,9150422813659485626426),(535,6383294111765278867592),(546,12470512453668838203410),(548,999917329071677587),(549,16712098023),(551,117661972979858),(552,133055135768722),(553,122059683897542),(576,8781627578416547618958),(585,67103316034431699526033555),(591,16242098262),(593,8596943934656338837640),(596,136905372827879),(602,1121515618656944322),(610,1121520016837673154),(611,1013429226861772953),(612,616567590552381529697063108761),(617,1008925627905581208),(626,16175136973),(631,1004352199289348143),(632,123314123386407213708361757),(633,247616118703174372530829410332),(635,1013431425616593053),(647,1121520017173135520),(648,284755528881373903497283764246),(661,23757471843),(663,16242229475),(664,136355885244595),(666,8892402629997260775591),(671,13208337187767973437478),(682,3023207),(683,2271889873848535090615370251567138),(685,1085498367583789232),(695,594283158540468290710104785064),(718,75264524673627466696622253),(731,127254643176554140533268512),(740,6899861494274374975636),(744,8966189606290689999052),(753,1693419988063027285),(754,1675403390463148084),(756,1099008066551611586),(760,10551893412126692425745),(786,14351864145614343323654),(787,8781650092014221738119),(788,14499438098204019736582),(789,14647012050793696149510),(790,14315123789751604543522),(791,2312442300355490579888528234397714),(792,14942159955973048975366),(793,15089733908562725388294),(794,15089887040847405711394),(795,3449143),(796,36574175493948579860832288),(797,225319595993939682890541670414),(798,3547439),(799,56519680359912118943997966),(802,999917328870269063),(804,3318037),(807,3449113),(808,3514649),(809,3547417),(810,1825580289944514897476308764278790),(811,188022327369750),(812,3416349),(813,1116971880479072353),(816,1094477526070411403),(817,7896048723000072126550),(818,123709823844567),(819,1094477526070403207),(820,3187015),(821,3186987),(822,1004405532986228875),(824,1441187618107940893),(825,3219763),(828,131947905630225),(830,3481903),(832,106114617548960),(833,14647165200672710262850),(836,3055923),(837,8965991420965426512006),(838,2029367053930761338894),(841,3547447),(842,111612980969628),(843,80273610948709),(849,3547457),(850,2454453843806680964142539766906918),(851,2028448957264014187361744988487686),(852,3318099),(853,963870381855465495),(854,80273610948638),(855,15033909344),(856,1035908187906162790),(860,3383631),(862,3481935),(863,1818831),(866,122609975541819),(867,1089951383434608754),(868,113261509738574),(869,8117346603139205382289),(870,1544788004676763680),(872,3514711),(874,8892294512816187121750),(875,1974504),(876,1080944184179867760),(879,3514721),(880,702641815480746012),(882,1116972981198831736),(885,4464621031976212299824),(886,3449191),(887,1400676665629884454),(890,1121523315976560841),(891,4316799350066922192914),(893,3088753),(894,1802357),(895,3514703),(897,1360184397399375886),(898,222109201236019),(900,130857722667147),(902,123709823844559),(903,3579060201952221806617),(904,4464634540576004128806),(907,27112915043),(908,102266595106962),(909,1035941177416278159),(910,1860035030454681622),(914,28110846098317551004565532),(915,1094492921246490777),(916,12618090910408166268998),(926,337599988618641370260476106088051382681631),(933,684627416971264024),(934,8781695141206782566535),(950,56520196945307927239196703),(951,68010268685079400624136345),(952,9187550532427432255689),(962,4929157904428282890928863957999630),(968,1441187618846146589),(969,9039999101134762950822),(983,589329584920792354225089265858),(984,1013431976445812881),(986,819735405792378934),(988,837749804301860922),(990,864771402066083904),(992,1085498366912733360),(993,1035943925054292115),(995,927821796849270862),(997,963869287847886934),(999,80273610948698),(1001,1008886590141939808),(1002,102816283852946),(1004,116011027546259),(1006,282270278373146871828672757766),(1007,4464634531228745654297),(1008,10470252679),(1009,231455318671448),(1011,8966090515553747280019),(1018,8965991420965225054342),(1019,1121515617918664857),(1020,1802413),(1023,16712098033),(1032,810742502202146832),(1069,86441553801710807428620317),(1087,133050705985670),(1111,8855301942176215605295),(1112,1117005965339533409),(1113,11142049619144025038865),(1114,3383655),(1115,3383583),(1116,1445673074652561422),(1117,1445673074652561430),(1118,132504104575136),(1119,1364647868610920486),(1120,124259713802379),(1121,9150621011627119288416),(1122,1445681871819456526),(1123,9150666047626010296409),(1124,783720353071489158),(1125,1013423729169260689),(1126,238048629882912),(1127,157784281055264),(1128,12550815771),(1129,3449209),(1130,1597626),(1131,4464634540573453582368),(1132,1071975473000079495),(1133,8264979067335235330075),(1134,133606233923782),(1135,977399330331181209),(1136,3383599),(1137,9187573042176144539816),(1138,36573216146123571549315086),(1139,4464580493531446706208),(1140,13872496542763753201752),(1141,2765597333179099147058343545027152129365901343),(1142,3088695),(1143,1071978770998050831),(1144,1013423728632537241),(1145,4464580496829713006630),(1146,36574286196931022469922886),(1147,131951059804190),(1148,2028448957264014187371642338213922),(1149,3481959),(1150,100617260703894),(1151,15973843139),(1152,1071978770998050887),(1153,127008023109834),(1154,74962256325246109491986630),(1155,1364608281359892494),(1156,1071978770997665931),(1157,1071978770998075534),(1158,3547423),(1159,1071974922706886791),(1160,102816082608270),(1161,11142297321521979711530),(1162,12549709851),(1163,34156139369243293977493518),(1164,12550750235),(1165,1441214007527989280),(1166,1080949679992873053),(1167,1292558934397468686),(1168,11806618818198368641056),(1169,94012136865822),(1170,8191322754810400415879),(1171,10551947470165694996494),(1172,134702725243055),(1173,8965991420966902775942),(1174,932354531118497878),(1175,18438295676613867996438542),(1176,7160166015588159230856585191612430),(1177,10551974489564368805902),(1178,9150670558927454314696),(1179,16375980203),(1180,12886425664),(1181,132507124711594),(1182,247617025176151133020431597584),(1183,136905506832562),(1184,132507124908234),(1185,19647258394216945615552526),(1186,16711909557),(1187,1013431975439237273),(1188,963850593868234838),(1189,8929291587603662274728),(1190,1013416029567746188),(1191,707150362641645626),(1192,1013423728632266905),(1193,123709890822338),(1194,3209981194294905790490),(1195,120959232483488),(1196,1013397887356977230),(1197,1445681871819423758),(1198,3383607),(1199,4464634540572782411798),(1200,4464634531777360658464),(1201,29319661151887798518988831),(1202,2398324453952576552982),(1203,188569935560726),(1204,157783609884694),(1205,3449175),(1206,2810143),(1207,26599578080260235488083990),(1208,3383639),(1209,133605831188693),(1210,2547999),(1211,1292563332980850710),(1212,963870386218524806),(1213,1891538234929102862),(1214,1040432131183337622),(1215,9150593984536427307062),(1216,3514655),(1217,14315123807345938333762),(1218,106115422847129),(1219,16376340693),(1220,15973753047),(1221,12550815883),(1222,29319845722916825407553568),(1223,67102135172563114608607318),(1224,1071959527463968934),(1225,122060220686486),(1226,129755929600175),(1227,14899863727),(1228,136905506963634),(1229,133606502359210),(1230,15101190319),(1231,8781650096414415986830),(1232,136905507012824),(1233,1085494517078286505),(1234,2941271),(1235,71939277553793149130899590),(1236,26599578080260235488075790),(1237,1040432130981970062),(1238,8929061886975671803965),(1239,130857387450534),(1240,13208413754460270542886),(1241,2398292919958622093326),(1242,869295345074798638),(1243,121508115734677),(1244,116560246309013),(1246,1085498366644265136),(1247,3481969),(1248,133605831123122),(1249,1040450275608486035),(1250,12953395360),(1251,1040453573605990535),(1252,1441187618040840209),(1253,1071974922706862215),(1254,136352328237229),(1255,864788446912544912),(1256,79172421296218),(1257,255042247670909141905804877850),(1258,130856783569091),(1259,1035927975893524519),(1260,12550750259),(1261,12549775403),(1262,972888033719558280),(1263,8781650092012610896007),(1264,12550840474),(1265,1400645325454360590),(1266,9150454355355659141272),(1267,1089973926376145066),(1268,206724629602425),(1269,1693419988130209817),(1270,19647258394225192691040270),(1271,4464580488581160943638),(1272,11142297321521912561678),(1273,13208332681418425950255),(1274,1933429),(1275,130857051578507),(1276,130857051480203),(1277,1080987069696835662),(1278,2398346975799809540134),(1279,2398324455052759318560),(1280,131955220938849),(1281,1693419987928932440),(1282,41376765158451283098459351780671356959),(1283,1094477526070403222),(1284,1013431976714576029),(1285,131956428898334),(1286,34154552728568326877610006),(1287,2398346975799809409046),(1288,1445722007349690400),(1289,932341341543014542),(1290,1802349),(1291,132506990731465),(1292,132507124957233),(1293,1117027414004564148),(1294,206724628684888),(1295,1612416766616289350),(1296,8781695119764224868416),(1297,1080959577744744497),(1298,1080943079768596527),(1299,8191327264457946112150),(1300,1013428127551529110),(1301,1080969468987310097),(1302,999917328870465671),(1303,8191349782456284315798),(1304,1080969473349509184),(1305,9150670558927857172680),(1306,1013429227600052418),(1307,968389382498336903),(1308,134702725243050),(1309,136352328163480),(1310,67103537422388229521866887),(1311,1693419988130127897),(1312,3837386676579804241942),(1313,9187577558973267247304),(1314,206724628684904),(1315,11812077658),(1316,8486326530506415587462),(1317,18438295712639366413369366),(1318,8855306449626147848336),(1319,127248408177052279909048358),(1320,1094477526070509718),(1321,1094477526070542490),(1322,1080981564085100561),(1323,15839469781),(1324,1049462423135264928),(1325,74962256325246109492125894),(1326,133056746307754),(1327,132507124957353),(1328,15503966415),(1329,12550619275),(1330,12986944727638752886809),(1331,1121530462063894697),(1332,136905573990569),(1333,999917328870744214),(1334,6715263390866586460175),(1335,6715398548333900587023),(1336,1067455928105058472),(1337,16107044923),(1338,8154384215269987958920),(1339,26599578134303431016529942),(1340,240187873930778806523334483997),(1341,29319845722898681519357974),(1342,10551929440923711389721),(1343,1094498968359362743),(1344,1013431976714576017),(1345,1974494),(1346,134156727935186),(1347,2029367045683685801998),(1348,842273746773524627),(1350,16712081577),(1351,1121528814340202672),(1352,10551947470165694996502),(1353,2028466291749516060052333485178886),(1354,10551803340134145040406),(1355,1099011914909532372),(1356,5756068777307792465944),(1357,1040449725517127830),(1358,130857052004557),(1359,1121529913046163639),(1360,2029367045683685834774),(1361,130307363135666),(1362,8892402627248079167657),(1363,8781713152856848720072),(1364,8965991420966903046278),(1365,1062972119686938792),(1366,133605830877365),(1367,12618036865563303206934),(1368,12550774938),(1369,8929151935873978343439),(1370,26599578080272879938953242),(1371,122609909481569),(1372,12987052816778924392473),(1373,1085498367919341741),(1374,175938034212896),(1375,133603213631658),(1376,130306356609218),(1377,1094505015673315511),(1378,1040450275608510671),(1379,123709286842562),(1380,123709958094881),(1381,569519521424225367597751271618),(1382,1085488470704062658),(1383,10551929453568162258970),(1384,7084346957107501006992),(1385,8781668103664690380938),(1386,100067437764751),(1387,289712427268365160154757873716),(1388,13208413754460270772294),(1389,10588976081698453446681),(1390,1892574),(1391,1071984270166999209),(1392,1121527164602957993),(1393,1071983720075288745),(1394,9150404799260976144438),(1395,8781690634858376011911),(1396,49482385727535),(1397,1121530463808970968),(1398,136905507045596),(1399,1071986468586119307),(1400,134156727574675),(1401,8929264585249633525961),(1402,16712098028),(1403,132507124990057),(1404,5030592245946530158944270576828599),(1405,1396163716932059167),(1406,1117025214578606280),(1407,15839371467),(1408,136355549880550),(1409,1121528264047395029),(1410,999912930488475793),(1411,133606502310101),(1412,123709555335328),(1413,1013431975707648145),(1414,176479737282648),(1415,36574175471422335386771488),(1416,72846562344876531941646368),(1417,16175128798),(1418,2029367045683685826574),(1419,10551947485558790660121),(1420,27505460689152772346716174),(1421,133603213631642),(1422,26599578134303431016529945),(1423,16309256373),(1424,12550815917),(1425,157784281153568),(1426,132507124498605),(1427,133603213631515),(1428,12618009843415447429145),(1429,71938244396500788295458962),(1430,188581009104984),(1431,10551929440373620023313),(1432,1843407),(1433,72542670444346252635504784),(1434,10551785325185745502233),(1435,1085498367650685073),(1436,1071986468854669517),(1437,123709555400864),(1438,56520861028094580783046670),(1439,315820256189040085418028718012062518943889),(1440,102264380407942),(1441,121509458231453),(1442,1085497268072104093),(1443,8966180596343327277250),(1444,1085491220154228896),(1445,1085494518957662409),(1446,132504104468625),(1447,1121529911972421813),(1448,1094507216106086601),(1449,6863008500583537827867),(1450,1085498367919333575),(1451,175933739245600),(1452,133606502326451),(1453,133606502359242),(1454,133605831139541),(1455,133605830860978),(1456,106114617417873),(1457,1071983720075436198),(1458,1085489570417098953),(1459,16175014089),(1460,16712098018),(1461,133605830910133),(1462,16376537261),(1463,1117024664621359281),(1464,1090003616613032137),(1465,102815746990219),(1466,12550643851),(1467,226503757791264),(1468,133057081884873),(1469,1999089),(1470,1121529913381937353),(1471,1121529913046384852),(1472,12550840490),(1473,1999021),(1474,132506117841041),(1475,1802445),(1476,120960507773122),(1477,1008927826257715356),(1478,1288114707726852110),(1479,10551929453568162258958),(1480,121510599155912),(1482,869297543158374545),(1483,1693419988130340967),(1484,122059683381387),(1485,8966117537701804040339),(1486,132505715441858),(1487,86441553801713007995387935),(1488,1085498367919268013),(1489,130857454854339),(1490,9039999100583060857002),(1491,9150679567226287751366),(1492,67103352950434546278785162),(1493,1071986467243679883),(1494,102816082509963),(1495,1080977172481187894),(1496,1013428126947156118),(1497,1080963975791370294),(1498,1080987068085690422),(1499,132506117865645),(1500,927841586380193809),(1501,873792346357121158),(1502,1094505566838538410),(1503,1094492919501873305),(1504,123615100291544634567647238),(1505,16712097945),(1506,122407096840658888262115334),(1507,8302034751047253639325),(1508,819754099772031030),(1509,927843787484307514),(1510,12550791322),(1511,133606166700245),(1512,69520872399639044158505094),(1513,15973671119),(1514,8781695141208057569449),(1515,133603213615274),(1516,1071980969953935498),(1517,106114483224721),(1518,133603213394067),(1520,73450766914749556885913794),(1521,1040428282691272873),(1522,12550750355),(1523,106114416058422),(1524,10551947455322220896270),(1525,132506990420143),(1526,702614870398582801),(1527,589326561720691492079577202822),(1528,1103514961828012178),(1529,1661885444017373222),(1530,589329282504743856256118611990),(1531,1400676115538296870),(1532,16174669997),(1533,160950341171325654495018606606),(1534,873796744135131270),(1535,8966135548799832473746),(1536,69521425950599287017750671),(1537,69521425950599287017750662),(1538,1080987069696835680),(1539,4827693860812459306241722286162054),(1540,71939609680754869359984774),(1541,684600475714592801),(1542,11806208973588706598929),(1543,9150666050929376960608),(1544,968391031765778567),(1545,589329282504820461436558229638),(1546,8781690634858912858247),(1547,1040455773166624934),(1548,8523364152535621886146),(1549,134155452711068),(1550,34154552728566677006188566),(1551,1049460773398061206),(1552,91277699765998297211592721),(1553,1117024113388904602),(1554,71939609680763667063554191),(1555,8523395679932774949014),(1556,8486511180284925698087),(1557,9187564047074940698790),(1558,122059683840142),(1559,14765629613),(1560,1121528814205788361),(1561,1080977173152276544),(1562,1080987069697228864),(1563,113259361722383),(1564,1080969470195392576),(1565,255042247670909129261354000398),(1566,12617969311018801094687),(1567,123158188392481),(1568,131956429406238),(1569,1080987069697146934),(1570,19647073926776208520060942),(1571,67706930240854047609593887),(1572,3209981194294905790478),(1573,131955220553758),(1574,927847080649941007),(1575,8929021365024385925136),(1576,1089970077414260850),(1577,58640023505268317957251218),(1578,837768498281513018),(1579,1080966170452377617),(1580,8781460923787441963176),(1581,8855094756801476567119),(1583,927843785403801658),(1584,8781523980229606236330),(1585,8781523980229606236333),(1586,71937986160098704962682910),(1587,131955220938782),(1588,133055739748507),(1589,98967590600734),(1590,16644980909),(1591,79172421148702),(1592,864790096045736000),(1593,824256600088977543),(1594,1085498363892572331),(1595,136355684163757),(1596,4464634536726975152160),(1598,136352328212647),(1599,69823103782471361639809159),(1600,73451025232216983602512006),(1601,1094505566838505638),(1602,8486466149785069477952),(1603,1094505566905884838),(1604,1080969473349656640),(1605,130853629149353),(1606,1860043827621675046),(1607,599229476834104884326806274201),(1608,121510397894802),(1609,9003105604190109843602),(1610,65289410570967669760229511),(1611,130857051840685),(1612,130857051742381),(1613,15168037037),(1614,1080966174814773306),(1615,131947905630287),(1616,131955220553818),(1617,1116976276981891161),(1618,927843785403482129),(1619,1080977172750008378),(1620,132506722099376),(1622,16175136944),(1623,8302034750497766260896),(1624,131956429406352),(1625,1017926778034184330),(1626,16712081601),(1627,9664159760),(1628,102814673133707),(1629,7600878270131204579382),(1630,1071980969685639343),(1631,16242311280),(1632,131955220496401),(1633,6494015114102747308174),(1634,130854434496681),(1635,16174678189),(1636,1013432525933666450),(1637,67103352950441142543122578),(1638,8781690624410935222407),(1639,788210208870621214),(1640,1071953480082710663),(1641,1004399485672153223),(1642,123709958062113),(1643,932325396946477086),(1644,123709890822174),(1645,13577348635934797389872),(1646,111225640025577860217970735),(1647,1085466478122246174),(1648,134705611301043),(1650,1013431976446140561),(1651,1982494),(1652,9150670557825929183400),(1653,16712040629),(1654,16712081589),(1655,100067370205238),(1656,10588895016903348969503),(1657,483358),(1658,1523742),(1659,238056146214944),(1660,16108036313),(1661,74959009283906837427200087),(1662,12482994206),(1663,71939609680742224103784590),(1664,1008923974476701785),(1665,1117015867252736089),(1666,16175055023),(1667,576949579732942313738684973250),(1668,1914087023150120998),(1669,1071953480082833547),(1670,1818799),(1671,8302034744449780940953),(1672,1085473625149415454),(1673,15503081502),(1674,102816485163155),(1675,15503966383),(1676,896308694488260742),(1677,7121262966551994310710),(1678,68010268703093799133618329),(1679,927841582420713487),(1680,569519521424225365398324953222),(1681,869283246352490526),(1682,74962256325246109491724454),(1683,1099011914909589718),(1684,8781713152855103619244),(1685,9150675058121249792105),(1686,1116991675178483832),(1687,85772310077578),(1688,819740354534367366),(1689,1067447680156934282),(1690,102816283811987),(1691,1974448),(1692,16175038637),(1693,72846562236835777731756201),(1695,130304678707373),(1696,1089984369185931377),(1697,124806650757288),(1698,12550815787),(1699,842273747646120104),(1700,58639543853887556504600710),(1701,106665178693807),(1702,8929246549407895470222),(1703,8781492448434473541767),(1704,7121285486199533084817),(1705,136355684122804),(1706,12987516684791496048670),(1707,136351992701101),(1708,932356187030143111),(1709,124258371362986),(1710,5030498142551914469797416797470751),(1711,927798153926205470),(1712,4464580488031405129753),(1713,8781672599017242329258),(1714,136904432869548),(1715,810742502202212376),(1716,102816082665619),(1717,98967590625448),(1718,122609975640142),(1719,927840490828922958),(1720,8486430115490425069607),(1721,1616818657659502606),(1722,85765866643483),(1723,10552240204141474078734),(1724,16175087786),(1725,8264952087524081369181),(1726,963853886832238615),(1727,1008905284121591904),(1728,6862891406993494630427),(1729,963872585039691799),(1730,963870386016215063),(1731,69518842685763405895426071),(1732,1008885483583037465),(1734,255032272593907155633241767950),(1735,9150620988537844391975),(1737,12322780866295170981919),(1738,100949106358957323512569887),(1739,1396163716931960863),(1740,133603213631661),(1741,1441187618913247257),(1742,7932973744041330139274),(1743,136901345599627),(1744,134705208270944),(1745,15033172027),(1746,2398288416358994722833),(1747,1080969475564880044),(1748,8302012226449093894172),(1749,8302030247994227081244),(1750,106114617442449),(1751,8781492452833191387309),(1752,1121509568456892494),(1753,1099011913835569335),(1754,8191327264458147258515),(1755,2351385),(1756,14362820694),(1758,963817602411536399),(1759,238047958810662),(1760,1071963376492871855),(1761,14362239062),(1762,2373324208112046637570627813646370),(1763,91284893901607603404111910),(1764,8486466160789045043374),(1765,7896017208799139078230),(1767,102816283861139),(1768,963870386016665623),(1769,4316911943906366947368),(1770,8781582524825738797191),(1771,132507124736176),(1772,130855776919722),(1773,1085498365973209258),(1774,1121520017038639257),(1775,68010268581477917295583377),(1776,8191318186330660544543),(1777,1094498968627724434),(1778,106114684526745),(1779,1071953480082833423),(1780,963883576465211409),(1782,589329282504856493531709431974),(1783,8302025737250526199961),(1784,41210591322099505170345147494805659680),(1785,8892335012771267092512),(1786,15237276345301798739990),(1787,16712098012),(1789,1802421),(1790,16712097965),(1792,8892402621749917139120),(1793,72845935015996678770720913),(1794,1085495067438227601),(1795,6288294709540321106910483858055195),(1796,1085497816552898754),(1797,9187491980682326179997),(1798,122406174417886809864421391),(1799,950361788171845811),(1800,1292559484488859662),(1801,1085498367919120529),(1802,130855441146029),(1804,41210956519377665700893663042682232864),(1805,1933493),(1806,64684283546847403920375894),(1807,16174686377),(1808,133606166421685),(1809,13873626949019069382708),(1810,1974321),(1812,1085498367919128745),(1813,8892380098803105546409),(1814,8929309622895510143170),(1815,1013431976714248337),(1816,8117346603139205333137),(1817,102816082534539),(1818,102816216883354),(1819,3209981187697836023822),(1820,6899906541266771706006),(1821,8117409660680814100507),(1822,1085494517682274473),(1823,842273747176202390),(1824,8265145765398272155791),(1825,842273747176267929),(1826,247725470450475022),(1827,842273747176341672),(1828,14206428078128464511811598),(1829,9150427334307650797722),(1830,8781582520977380917383),(1831,14508844000472858901004305),(1832,648567827518971919),(1833,932341341543014539),(1834,12483739702),(1835,1090003058870198351),(1836,108202661326189092844003375),(1837,136905506840755),(1838,1085490117823758481),(1839,1089973926376145069),(1840,41208988776503494136579753749348876319),(1841,11142045110595588571147),(1842,1094477526070419595),(1843,8781582520427289559175),(1844,16241090590),(1845,8965959893570555281543),(1847,12987052816778924843040),(1848,9187527987483609186358),(1849,12550815919),(1850,1089984369185931361),(1851,29319808829410534100279318),(1852,1002758937318736161087940681743),(1854,1116946039942357079),(1856,995398333932773533),(1857,8781492448434943303822),(1858,222849156487340519047714390022),(1859,819738700904062999),(1860,10551893420373096783894),(1861,86441406191725022686732313),(1862,8781474434036165386382),(1863,136355347628144),(1866,16241918016),(1868,1121529912912150684),(1869,34155733486843122430631968),(1870,9187577551825501847724),(1871,34154552692529633180205070),(1872,810742502202245275),(1874,8929066391127203037275),(1875,133054732132430),(1876,122608097271964),(1877,130855642677418),(1878,1089951383434608731),(1879,133055269003350),(1880,1855518783758925841),(1881,16617053857906804222961999335368351754),(1882,136126905203972540194504757103782497804303),(1883,8892402566765677649952),(1884,1744450650320982378149293051691014),(1886,26296165943672114640052241),(1892,824257699399278727),(1894,1085498367919071377),(1895,1117024657037074511),(1898,9039899958162292932640),(1900,123160269275223),(1901,16242032718),(1902,1067458671313281088),(1903,9150427334307650838682),(1905,134702188167317),(1906,707149813825765469),(1907,85772310036623),(1908,1080949679992332315),(1909,569517707998579937309006938246),(1910,842272097908883612)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576210,get4 s2576210 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576210 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62a17bc501185d 0xcc406d48a181ea 0x36c0d98a0481b7 0xde206dc33101a6) (w 0xc1430d49bb9422 0x28163098892860b 0x284625281b31375 0xa5c1508d371059)) (q (w 0x2a2e04588311422 0x184c04584ef1421 0x36c6dc8a8b140a 0x6cc20540d381a6) (w 0x21dc6fe8db081b7 0x34c2848d6d0c1e 0x13be0d9876c8817 0x102c5748a118116))) (q (q (w 0x37f46a14a8b8116 0xcdc2f38b6914d2 0xa1a5c9c8a915d3 0x18dc33e830f13b6) (w 0x2e4a5efc65d0cbe 0xa84545860f1c4a 0x102c06984c31422 0x13bc43c440b8116)) (q (w 0x102c069808b0a12 0xa8469b88aa9517 0x102c0458a8b052e 0x2a2e0118eb88817) (w 0x23c2168eb30219 0x2bdc2fe410d8112 0x21d42c786190bc2 0x26ec25784ad021a)))) (q (q (q (w 0x21c43e288490c42 0x6cc1bc869d11a6 0x1b22086c1b30c7e 0x43608682970542) (w 0x35b43078a0710ed 0x43440481250a12 0x2d12086c5091ada 0x156e310855b1c12)) (q (w 0x66433e8e630ca9 0xd341878bdf0d1e 0x1b2654381110216 0x2bde446858f1689) (w 0xdbc17c86c9041e 0xd340d98df102e2 0x21443e6888b0126 0xa7c39c829910a6))) (q (q (w 0x13bc14d82a1111e 0x17e4045810d101a 0x180a277c0d30816 0x1acc2a78391095a) (w 0xeb4210888d0a96 0x1024104820f0742 0x195402a8057050e 0x66c21280cf0222)) (q (w 0x238435c88d30332 0x5c434c869d116e 0x2034277815506ea 0x188444587cd10a2) (w 0x24c1a684730366 0x22c069840b021a 0x228c2a78c8680af 0x234c104820f0bfa))))) (q (q (q (q (w 0xe46310865d17be 0x83c451852d1829 0x93c36c868d0412 0x6640a8836117ba) (w 0x2dd417f82f90722 0x1f6c454817106de 0x6cc310873d113e 0x34dc04985f9069a)) (q (w 0xa8414c829b0c1e 0x43402b8a11052e 0xe46205808b01a6 0x33ba0f5c1eb1c89) (w 0x284414b82a10722 0x22c069840b021a 0x94c4f883ac8723 0x2f1431986770d6a))) (q (q (w 0x7ac1c0815f02c6 0x4442048b3d0532 0x6640cd842509c6 0x1a6445b88e10d72) (w 0x24c1a681b306ea 0x46e325811a83d7 0xa140b1815f1515 0x1a6445b88e10332)) (q (w 0x205471283771286 0x109c0f587b3100a 0x6cc09a80570722 0x102c086809308e6) (w 0x386a02bc08b01a6 0x31b471f41eb8b1e 0x24c02b81250f0a 0x22c20585f9021a)))) (q (q (q (w 0x224202bc0d30366 0x130c412861115d2 0xda4390410d9126 0x29a46fe8c548723) (w 0x20bc26185e7066e 0x434309860f1062 0x156a086c05701a6 0xa5c447888d0e4e)) (q (w 0x36c213820f0f02 0x214c0d9892f06d2 0x22446b68093101a 0x2bdc44743ad8c22) (w 0xeb421382d902aa 0x2144429880d0126 0x20946b6888b0f9a 0x39720aac08b0366))) (q (q (w 0x18642f785c1058e 0x1884213882d0b1e 0x20bc214872d1042 0x184c16cc60f1042) (w 0x20920aac50902aa 0x4c216cc50905b2 0xc7c447832d164a 0x36c10482970542)) (q (w 0x184c0d98621125e 0x223c7128bfa81b7 0x24c19180db084e 0x49416c86131ada) (w 0x34c02b810d02aa 0x2d5a02bc08b0366 0xb1c71e40d38d32 0x1f4c1758dce81b7)))))) (q (q (q (q (q (w 0x15a4654410d96ea 0x16344fa4155858e 0x230c66d85fd05b3 0x1f4a1d6c5f9112e) (w 0x35fa205c16b02d2 0x2bd419b833f0b2e 0xc4417c87dc8843 0x22445b895d159e)) (q (w 0x246c31f8699011e 0x13be08a834d0542 0x18641638da11afd 0x156e2c78b851a6e) (w 0x22dc16b88d1159d 0x246c2778699141e 0x369439d855b1132 0x2154045880f022a))) (q (q (w 0x432277c8890c1e 0x183c44d84ef0cce 0x21f2086c0571112 0x2262277c05709de) (w 0x18fe14b82a11a6e 0xd7c4c5811d02d9 0x13bc17686679c7e 0x434754860f1136)) (q (w 0x43602b888910fa 0x14b41de8c7d0a99 0x25744df870b075a 0xb5c49583110d1e) (w 0x226444e88570c42 0x18746ac8b4289df 0x378c04f857b0b02 0xd7c1ae81690816)))) (q (q (q (w 0x454277468d90ae 0x156c34682ed101e 0x226c31f8b750842 0x13be43e88890c1e) (w 0x142a2adc9e30629 0x6940e3878309de 0x43602b808b021a 0x3b32277ce110339)) (q (w 0x1aba346c8990b1e 0x21ba086c057021a 0x161a359c5090eda 0xbdc12d859707e2) (w 0x186217bc5090c42 0x36845b582e91546 0x234c37c83ac8d6b 0x83c142867b11c2))) (q (q (w 0x92c56f43ad8a6e 0x102c34546c98c42 0x88c60a472790ae 0x1a3239ec6210a5a) (w 0x1c9c39e8897075a 0x227417b86b51afe 0x71c3c18b750842 0x24c31086b3034a)) (q (w 0x209c045850910de 0x434444860f1136 0x18fc5df8057101e 0x22c413860f1136) (w 0x184c02b810d1112 0x1e8c02bc0571112 0xeb63108c24821b 0xd72210c62117b1))))) (q (q (q (q (w 0x2da42cb857b0992 0x15ec30c44c995ea 0x1a362648e688c7f 0x15443d48cdf1959) (w 0xba44fe86a50a9e 0x9743d385c705ae 0x234c50e86188d4b 0xa046f1867b0af6)) (q (w 0xd741af824f02d2 0x9743d3820f0d4a 0x1dac73487a1094a 0x12944dd81bf038e) (w 0x1a363d0868d0f5a 0x186430d857b1a4d 0x15c346808a8d67 0x43602b8795021a))) (q (q (w 0x16543fb83371d39 0x179c57a8b690b2e 0x1ad6213882c8d1b 0x1e5a393c6190b1e) (w 0x1ab2086c057021a 0x99471f8121023a 0x1db66738abf1b32 0x15c086879700ae)) (q (w 0x1e743468e68821b 0x276c187468d8f46 0x23844ae82810f0b 0xb84339864a91a3) (w 0xc4c06882f90232 0x19ec00d8637061e 0x93c0b482810d5a 0x1a945ba835d06be)))) (q (q (q (w 0xdcc0df81c70ed6 0x83c468869906f2 0x183c3d5825d0f4e 0x4d43ca868d0f5a) (w 0x1db43d1879708e6 0x15c045810d0f2e 0x4663108dd6821b 0xa8414b8d370f51)) (q (w 0x43602b808b021a 0x180a0e3c20f0a7d 0x11b40a7453f894a 0x5c358446d88ce) (w 0x4c41ae464b8026 0x1b82346cd6b0ce7 0x1a96008800b002a 0x33ca3b6c6b51041))) (q (q (w 0x1b62086c10d00ae 0x2346008800b002a 0x1f6c44f886111f1 0x176470785da91f3) (w 0x26ee2138876925f 0x278e0978aff0b05 0x28ca4f8cb5906b9 0x163c310812f0732)) (q (w 0x28465038c6c93fb 0x15e02b810d0f49 0x206a086c62113c5 0x188464b49e38c26) (w 0xe7c2ca8aa6943b 0x154436b88429517 0xb1c2168842954f 0x1f404480c51526))))))) (q (q (q (q (q (q (w 0xe941d484e1033a 0x2604368847b187a 0xea608a87bb107e 0x1f662ef87d91bc5) (w 0xea4348831505ae 0x129406b8c3f008a 0x28745b5884718e2 0x11cc107883d16d2)) (q (w 0x206c4018799022a 0x20ec30788450c26 0x206c23984c88753 0x16042bc89f08993) (w 0x67403e84169527 0x11ec61e83a109c2 0x2b7e08a89810da2 0x14f4553c54f154d))) (q (q (w 0x12945498adf0de2 0xea429484c9108e 0x184c307881b108a 0x1e6441e8ed91076) (w 0xea64018841041e 0x20dc5b489fd1871 0x132641d860f108a 0x153c14b8d730a79)) (q (w 0x109c42186d71a6e 0x31342648529041e 0xea441c8509106e 0x44c4018841107a) (w 0x1cba089c0570fd2 0x188421485c10582 0xb5c18a43a98b36 0x20ea3f4c35d0993)))) (q (q (q (w 0x2aa41fd49fd8c1e 0x12241cf85df15bf 0x31c439e8c09076a 0x206c5ae8a1d16d6) (w 0x20d431086130a16 0x27f4422883b0a5a 0x2b9a39ec11300ae 0x5a43de4ae78c42)) (q (w 0x1ddc5ba8ae70d16 0x31c425280d7034e 0x112c50e8b6b108e 0x184c422881b0a5a) (w 0x45441d88350c1e 0x1cf440185091072 0x44c02b8799107a 0x10f621e86a68227))) (q (q (w 0x1cf61968d9918e1 0x1cf2573c1a70eed 0x3a54309881b0646 0x15e02b81131076) (w 0x31c421383a91085 0xea60b587bc8227 0x91c39ec26f1ad5 0x2bde0d3877495d3)) (q (w 0x378a4a5c94b1aa5 0x35da57fc131002a 0x1e8c3c08093034e 0x350a59ec82510da) (w 0x2d1619c8333117a 0x2d660d381b10e41 0x378a5c9c1d506f9 0x2fa459e4bbf8262))))) (q (q (q (q (w 0x2c0088c5a967b 0x8141674bc5802a 0x2fb43914bd98406 0x24c3cb4b5996b2) (w 0x2d140864bdd9042 0x69c54a410d8b1e 0x35dc59e8774968b 0x4341bd8d36967b)) (q (w 0x2e4c02b410d80ae 0xdec0868cb086f7 0x35bc5e28d7e86f7 0xdec5008bdf857a) (w 0x43402b83390666 0x4341998bdf180a 0x43602b837b0672 0xdee6a18d6b0841))) (q (q (w 0x2aaa5efc1a30f05 0x163c69b82bf0666 0x29e60d38a789557 0x2242555caab00ad) (w 0x350c309861115fe 0x398257fc50918aa 0x2fb640687390362 0x139c5f686131939)) (q (w 0x33d457f82bd12ae 0x14246dc86af06fa 0xccc0e5833d17f7 0x2aac02b808b021a) (w 0x2fb46ae88ea980b 0x2bfc2cb861d09ce 0x67c2848db919ea 0xccc19e8bfb03aa)))) (q (q (q (w 0x4345558c050116 0x2872086c6af00ae 0x252c4c28e151526 0x1884199833d1bca) (w 0x23ac754898491d7 0x15c19c810d00ae 0x20ba02bc0570652 0x1d4a086c60f0c26)) (q (w 0x1d42417c1b3035a 0x2242475c75d0c26 0x252e08688250c22 0x1d22549cd390609) (w 0x1d9a555c1b3038a 0x2b8257fc75d0c1e 0x129c06b4ae18c42 0x20bc41c8bed820a))) (q (q (w 0x15c41d87990ea6 0x2fee284850d04fa 0x166c2f783270f95 0x139c441861d0c36) (w 0x208a602c515086a 0x24344938199164e 0x1cdc0418c050dc6 0x546a18bbe964f)) (q (w 0xaf41618321177f 0x1c92602c1cf06fa 0x145421983f508ae 0x23940cd88b70db6) (w 0x21440828e510e72 0x4400587ce8867 0x30561908725802a 0x73c1be82bd0586)))))) (q (q (q (q (q (w 0x5c45f688930866 0x21ec6028b268867 0x340c219887b1d5e 0x10ce286827d00ae) (w 0xc7c2f7823d1c71 0xbb455f8d570d66 0x340c06b88eb01fa 0x9f402b875b0eba)) (q (w 0xcac2198aff0a1a 0x1424286827d00ae 0x34445928c6a81af 0x301447b8321064e) (w 0x339c06b85090c42 0xaf46b340d781ae 0x10ce0d881ad0e3e 0x2c9e6358d5719e9))) (q (q (w 0x90c190832b0866 0x15c06b819f06fa 0x223206bc50d04fa 0x1e32602c82b0c26) (w 0x301262ec8931cee 0x1b5c46e888f0aa2 0xe844a586030a9e 0x55c32e870f11a6)) (q (w 0x2fb43c08825168a 0x23aa387c8eb18ba 0x340c6dc870f020a 0x355c776470f8a1a) (w 0x1c3c5a2c321064e 0x142413e80570656 0x3a82387c50d01ae 0xbb41af8321064e)))) (q (q (q (w 0x1c3c67a8ce71b32 0x69c3a3470f81ae 0x6e43b54c5d835a 0x1c3c62ecc5d0e92) (w 0x143413e805701ae 0x1c3e082888081af 0x2fea592c2bf1649 0xafc5db40d781ae)) (q (w 0x1d64258887897f7 0x31f6463842718f7 0x2472362c6c51041 0x22dc36d8515084e) (w 0x32763628093167a 0x14542738d391af5 0x24c59e88b70db6 0x1b162868c9d0d8a))) (q (q (w 0x18846968e8f1741 0x12c41f6871e967b 0x109c21488c7167a 0x15c5a286c518f6) (w 0xc8455b850d04fa 0x2c9a362c32b064e 0x2c9e190832b064e 0x2c9a59ecd230f51)) (q (w 0x9f402b8c5d0d8a 0x355c6b746c58a1a 0x255c0e78a00964f 0x29c46a38a93168b) (w 0x1b6c28a84e70c3a 0x2c9c0498199116e 0x22f2538ce4b02a2 0x231c3468d3902fa))))) (q (q (q (q (w 0x392c5388c7b084e 0xc84286827d00ae 0x2d12538c3270656 0x2f6a549c51509ce) (w 0x2c945494b27839e 0x30dc0cc88b70db6 0x20846b68165164e 0x2802549c6211ade)) (q (w 0x2adc5498bc5164e 0x315430987249527 0x2a4e5498bfb156f 0x2802592c4b11061) (w 0x34b2500cb2717f6 0x2a4c5008d670962 0xc84195832714e2 0x1b14286827d00ae))) (q (q (w 0x1d14258871e94e3 0x2a4e28a8c7b0852 0xdf419083270865 0x9f402b8a71033e) (w 0x280463544338a1a 0x10cc3628321064e 0x18842138a208867 0x206a362c2430496)) (q (w 0x1b8c498890d124e 0x139c25885151076 0xc24192861b108e 0x1d4c41b86c50226) (w 0x10cc3cc882f189a 0x143413e805701ae 0x44e6b5835c81af 0xaf455b44339a8e)))) (q (q (q (w 0x2ef41398b5a8d8b 0x24c65928750924f 0x2fa2500c0830335 0x31f428a4a218126) (w 0x70c3a44a718a1a 0x6b438f4b258362 0x1e22592cb250e46 0x20ea0dcc7650372)) (q (w 0x4c44cc4b4597da 0x16842c78d289333 0x2ef60158a509743 0x21b25e2c0931875) (w 0x26c20e4bfb8c26 0x49c09481f498fb 0xdc406b8a82993b 0x296c57989049953))) (q (q (w 0x22c44554af38772 0x338e1dc84989957 0x2922677c2650b15 0x3522679c1310016) (w 0x344600882070016 0x348e3c38e771119 0x109c5fdcbfb1041 0x3526539882c9a7b)) (q (w 0x32a66548d3d9a7a 0x125424d83d709ad 0x35c35f8ca89aaf 0x1740604ca986e2) (w 0x39dc3c54d5d80c2 0xc9c6b54d739122 0x2afc6cc857f155a 0xdc406b8d7b8c46)))))))) (q (q (q (q (q (q (q (w 0xc9c2194d8b9952 0xcac219cc6d0642 0x33ce1938cf29b23 0x32a66c58d911951) (w 0x362e0d883331021 0x20926c8c277059d 0x36c63ba8da182b2 0x1e02655c6bf1955)) (q (w 0x2dca6ddca951522 0x91c2a34b7384b2 0x241c1414dcd8442 0x373e34a8a5c920f) (w 0x220a6ebc6950b15 0x20b26f5c765094e 0x2acc3a14ca5994a 0x34ce13c8d329567))) (q (q (w 0x2a92457c27d115d 0xc347434aa58b46 0x249e2d489269be3 0x376a485c5ab1215) (w 0x16cc7334ddb8b56 0xf161ca83c49bf3 0x358a69ac0e31a69 0x81476f4d638b5a)) (q (w 0xbde5b982f69bff 0x3a126efc1c91bbd 0x3a940864e0990a2 0x383e0d78da4821b) (w 0x2bca70bc5a50b81 0x16b46a74af38a12 0x389e0d38e769a9f 0x224a71ec5770c45)))) (q (q (q (w 0x3916446888f19b6 0x1e9a725c2731ad5 0x32dc3964d5f9abe 0x32943098cc0996f) (w 0x41454a4ca5996e 0x39761c685d89983 0x29742c285ab07e1 0x398e20c88229cc3)) (q (w 0xd745f2816b03e5 0x6a43ae4e6786c2 0x1c82736c7a30e72 0x68c5f44e778352) (w 0x2a6654c87489cf7 0x39fe3d481a10f11 0x39de54c81a11ced 0x3a16628860f0e49))) (q (q (w 0x2132743c0e50bbd 0x1bec4744e8f8cae 0x28144184e9199b6 0x8642d689909d27) (w 0x208c25288269323 0x3a5e686808a9047 0x2d6439d8bdf0f49 0x3a762d6858497bf)) (q (w 0x3a8604582b906f9 0x239e41888e7104d 0x1e0a73fce7f0ec9 0xa8c39f4ea38342) (w 0xe5c57c4ea59146 0xa242c343978712 0x16bc57942898b5a 0x1d9c0d0878a95e7))))) (q (q (q (q (w 0x10ce6bd843295f3 0x3292759cca90d5d 0x1afc7598eb983b6 0x176a75dc4330116) (w 0x3afe5c18d430262 0x2a643b581b50e45 0x1b1465241b59cee 0x2a6627e85228d8b)) (q (w 0x1afc19086c506f9 0x10ce2198ebb064e 0x22ac44184a51131 0x18742c68e908d8b) (w 0xc9c62c4ca58bc2 0x3aee41188309cef 0x10ce5418d0d0865 0x35aa760c3a115b1))) (q (q (w 0xe341cb4ec384aa 0x1cc06343978726 0x17742348d569d8b 0x11345cd82ef024e) (w 0x22c605088b09aaf 0x1ac43de8b0f0db1 0x20bc55587989d8f 0x30403681e09d97)) (q (w 0x7143a841e1818a 0x8bc5284ecd9036 0xbac0938a489da3 0x3b5e092898e9da7) (w 0x2e62732ce650cc1 0x8bc5444ed98136 0x13b62768510845f 0x20ea76fc25f157d)))) (q (q (q (w 0x13b641c884509da 0x27f64fe86611089 0x5ac3bb8e271075 0x12c43de89fd1dc3) (w 0x27f63cc80fd0ea6 0x27f40938b451071 0x3a524fec7530f32 0x3b2c4fe8b459da2)) (q (w 0x13b45ba877693fb 0x4743de8ee10cc2 0x1e645a280fd024a 0x20e40928b4489db) (w 0x7ca276c4ed094a 0x1ddc1af82eb16ea 0x2d1641a8799034e 0x69c3bb81690751))) (q (q (w 0x27f42768b450f32 0x383c3d343a98866 0x3b92276cb0f0e7e 0x4e428a806d01de) (w 0x1a8432786df1a46 0x1d8c3d3891b0d3a 0x3be07e84ed161e 0x2c3c21388c110e5)) (q (w 0x22c0778ed10a5e 0xbac1af40ef8752 0x22c21980ef1d8e 0x2c3c69187a681df) (w 0x223430788a489db 0x3f47688b0f13fb 0x2d16045816b09da 0x2bfc587870f0f4d)))))) (q (q (q (q (q (w 0x3840b48ed109da 0x3bc5a28ec71da6 0x3be1d4808b0866 0x13b6258866115fd) (w 0x13b40338abf15fd 0x340c769874b0962 0x3b2c28680ef0962 0x183c43240ef8866)) (q (w 0xd841af81f105da 0x21fa276c11d0f9e 0x13b4768835f05d6 0xd7c17581f089db) (w 0x298c276470f86c2 0x230443644ed81de 0x339c2138d730c1e 0x21fe07e8abf0a5e))) (q (q (w 0x1842138b991db5 0x5ac033887f1da2 0xbb46f1487f89da 0x7d40b687cf021a) (w 0x22a086c125023a 0x3b444fe8a63961e 0xea4276887f021a 0x198424f410d81de)) (q (w 0x230476d487f824a 0x21fc768852f084e 0x21fe08684a501de 0x1c3a5a2c1251c39) (w 0x2d144c78d23802e 0x43425280ef10fe 0x109c35f886a90ff 0x163431c498f824a)))) (q (q (q (w 0x125463485310c3e 0x3b444fe849f1492 0x129443f808b131e 0x3bc1d4810d093a) (w 0x4360b5876a81df 0x4343b581690d59 0x3bc0df81b309da 0x198465f40ef8752)) (q (w 0xea67688cbe821b 0x1b62086c0ef0219 0x436077810d1a46 0x389c46381250d89) (w 0x223c65f8ed101fa 0x14340b587a90f12 0x1b6407083a889db 0x3be077810d09da))) (q (q (w 0x109c5fd8ed9196d 0x24e2086c0ef086a 0x2d021d4c0ef0866 0x12946dc894b1736) (w 0x3bc6028a63093a 0x33d2086c3a9021a 0x3bc1d4810d0366 0xea65738798821b)) (q (w 0x3be08680ef1a91 0x356a086c4470bb9 0x19c0348edf0a5e 0x14c676b874a89db) (w 0x7ec0ff81350695 0xe5e23983970a62 0x1c42077cd0d01dd 0x6cc3b545318a52))))) (q (q (q (q (w 0x1e7a0dfc3a9037e 0x1e9a1d4c8370366 0x1ab230fc8410366 0x24e2330c7bd0366) (w 0x11c05f47118366 0x3be0778caa90ff 0x11441cd84611a41 0x78e0f1814e88c3)) (q (w 0xe7a230c4611805 0x864147498f926a 0x1c3a4fec5a7056a 0x321441b470f975a) (w 0x39c07485de95cf 0x3be54180ee968b 0x1072388c71119e9 0x110c21e4b9b8142))) (q (q (w 0x110e652861a887b 0x2a6250aca1519b5 0x2c3c3d44bad83a6 0x32964dc814e98d3) (w 0xa4c14a82431d85 0x32fe01a84989957 0x34861cc85950bd1 0x177a086c5ed0219)) (q (w 0x35ce1778d23889a 0x12421c8c3910e59 0xdd270ec38d0712 0xa844ad43918722) (w 0xe244824ec39236 0x7d460b4ec78726 0x270e1dc89c31752 0x2b1a60bc297051d)))) (q (q (q (w 0x37c46e84ed78972 0x240c1f789c29ba3 0xc3a481c5ab11b2 0x12ac3ac49c3841e) (w 0x20544e188a29dbf 0x7bc0fd8d249387 0x3b9613a807a9dc3 0x2f423fdc9c30ff5)) (q (w 0x218c1cf4bd184be 0xe3400b8bfe9ddf 0xc1c07d4ef1871e 0x163c0974ef3829e) (w 0x1d440db87749deb 0xbc01584989def 0x6bc0d287209df3 0x31be63787a89df7))) (q (q (w 0x2c943af8d890f49 0xea61d4886e964b 0x1d7a6c4c1b31075 0x36243d14efd8356) (w 0x1e8c0d287809b13 0x1d4c0d087989dff 0x6ac3a34f018eee 0x302e605883a9e07)) (q (w 0x20d2782c427104d 0x76c1be4f078356 0x366c08188ba9e13 0x17ae2f58aea9b37) (w 0x1c92785cd891111 0x2bf2786c2c70582 0x38543e04f0f87fe 0x328444447c187f2))))))) (q (q (q (q (q (q (w 0x3b3e767889c9e23 0x1c62789c44d05e5 0xcd4789471981c6 0x3c4e19585d90bb6) (w 0x161a781c1a51e05 0x109c44e4f1584ce 0x3c661db89249e2f 0x20f43c181a50f49)) (q (w 0x25a40cb41bf837e 0x384e3108e129e37 0x3c76079811f029d 0x140a383c7071c45) (w 0x2d1c29683ff16ba 0x3f404989429e3f 0x34dc60f808b052e 0x3c8628286d71a0a))) (q (q (w 0x32dc09b87b111d5 0x17c46dd817b0c06 0x1a7445b865911a6 0xd341ba86990d36) (w 0x32da09bcd7506d2 0x154409b417b8856 0x2b744468f21111e 0x13f43c083690f46)) (q (w 0x20ec44489530a0a 0x139c309886d1126 0x19662d0898e826f 0x327a34dc3991715) (w 0x118c309886d0cb2 0x143478f869b1596 0x17445b24b8b826e 0x327c2c785a116cb)))) (q (q (q (w 0x14045a1861310da 0x41a5c5c1371716 0x163c57e41078252 0x327a791c69b1e43) (w 0x3c7c309886d1e42 0x3282792c50d0d36 0x17bc6a14f278c26 0x3cae15d8d369e53)) (q (w 0x1b6c02b8ca30a29 0x65c65b88b70576 0x3cb6286834d0852 0x21402b8e13196d) (w 0xd4c4c689431946 0xa5c286834d1e5a 0x3f42e884969287 0x163c69b8b551286))) (q (q (w 0x327c3d1886d0c42 0xe7c309886d1076 0x2e2c792850109fe 0x222209bc4e7026e) (w 0x4dc0cf86130a4a 0x16845b2839e8ba3 0x6cc62549438b1e 0x36225b2cc39131b)) (q (w 0x174609b85d10c26 0x368a5c5c58f1c25 0x2d92709c5d10a0a 0x384c76580571716) (w 0x174428283a9187e 0x2c8c54a4137826e 0x20ec3c087a306d2 0x143c07e819f0c26))))) (q (q (q (q (w 0x179c3068953183e 0xda623185e71836 0x15942e8cf271b45 0xda427e8a959686) (w 0x179c3068add1a0e 0x1ffc5214369826e 0x179c34d8f1f0fff 0xda42828a950a0a)) (q (w 0x4de09b85e70c1a 0x14921b4c1a30031 0x302254ac34d1d72 0xed45b184990062) (w 0x2a52591c5a90a5a 0x2a0c2e881371506 0x1a6c78f8f20952b 0x14142e88a950a0a))) (q (q (w 0x40c78d4b65952a 0x67c6d68b249c27 0xb1415f8f289d73 0x163c69b812f0c32) (w 0x2d9428085d11e4b 0x2a542828621026e 0x2a562808f248ba3 0x3c4c19a8b831a85)) (q (w 0x4dc2e885e714d2 0x12e44a94137869a 0x1a6c78f8f0e8ba3 0x3c3e5ce850116cb) (w 0x327a789cb4d1649 0x21b42e888891e1e 0x306a64fc1370c26 0x12ec2f38f2588ce)))) (q (q (q (w 0x12fc5a18137193e 0xf0209bc137193e 0x4dc1e0c017069a 0x1d240db876a826f) (w 0x14920dbcf011e06 0x32fc7684c9f897a 0x92c2e24cbf94a2 0x56459a4f0199d2)) (q (w 0x1df45f4879e9e07 0x3cb62828a829e53 0x3cbe39f820f0e55 0x3cc617482550261) (w 0x1fd2665cdb51995 0x3cc41af47f59c66 0x4a45284db586c2 0x5a40f84f318456))) (q (q (w 0x3cce55f8b1b00ce 0x153279ac16903e9 0x3cde2d883bf0452 0x24ac0b481f106b9) (w 0x1fd671987f51e73 0x21d43ac81c51d35 0x3cd274dc86f106e 0x3cc47994f3582d6)) (q (w 0x3ce60b58f389e63 0x3a2279dcb730021 0x1ea43b28f3d8206 0x72c1a34f3f902a) (w 0x3d0e0e78cb09e83 0x381e6b88e071011 0x26227a2c29718c1 0xfe44ca4f478b5a)))))) (q (q (q (q (q (w 0x119c5654f4987fe 0x30dc1414f4b88c6 0x3d3e2bf8abe9e9b 0x3d46231846b1b65) (w 0x3d4e451820f1029 0x16843e04f558542 0x83431a87068f83 0x3c6c1b6836b11a6)) (q (w 0x1ec477b420d8cba 0x293c34e8379194e 0x3cb441685510542 0x22c591882b041e) (w 0x141440088311e8e 0x22dc069436d9036 0x56459a8d330182 0x1e5c57a8d9f1df2))) (q (q (w 0x1d441a0812b03ba 0x143c226819f0282 0x183460f83e11a0e 0xdb42f38b7d14ce) (w 0x141440088251036 0x13f43ba85d112a6 0x2a0c62b40d3826e 0x339409b88210e5a)) (q (w 0x34e28285d101a6 0x209c4108b650d69 0x11ac393436d826e 0x209c410836d0a06) (w 0x1ad21b6c13701a6 0x4dc5a1882116a2 0x208454186b48c6b 0x1c1e09b80d3104e)))) (q (q (q (w 0x24c43968b8b00ad 0x1a8436f85150852 0x209c69b829706f2 0x1e5c0d986b516a3) (w 0x2084273881b0e0e 0x1c1e09b80d3104e 0x1ad2591c3dd1645 0x34c41388211286)) (q (w 0xdb409b84ff0a02 0x188454a86b496fb 0x2084383836d16fa 0xdb609b80d3104e) (w 0x179c34d8f250ffd 0x18342b286b48e0f 0x1c1c2808b43096a 0xdb422585e7104e))) (q (q (w 0x34e09b882101a6 0x177a1b6c9691d11 0x193c34e47079996 0x2a560818e268fff) (w 0x24aa5bec75918f6 0x12b43534b8b9a16 0x1454048808d01a2 0xa1418783130aa6)) (q (w 0x23844ae8a4f0dbe 0xde434c869d0d42 0x2c8c1cf4c57841e 0x2d7428284f91a2e) (w 0x250a653c52d1e3e 0x342e27a84f90a0a 0x35c448d8a4f0d39 0x367e43985511012))))) (q (q (q (q (w 0x21e443a85d119aa 0x1d02796c505106e 0x293a610c8a31842 0x288c6104f578aa2) (w 0x197c3b2867d0f62 0x24c1b68be90206 0x1e2445187a9041e 0x28843d34c218116)) (q (w 0x83c7ab4a218f0e 0x1a6434e88b71442 0x24c31d4a219236 0x28843c687ad1b1e) (w 0x22c2828c210542 0x3d5c34e463b8972 0x2234447820f1236 0x3cb44a9863b1126))) (q (q (w 0x342c2828d0d0116 0x40c1b6463b994e 0x1ec43a987991443 0x21042e8820f1462) (w 0x34340458f2d0c76 0x18ee6538d0b0a0a 0xa843ca80931631 0x20343b98803102a)) (q (w 0x34340458f2d0c76 0x18ee6538d0b0a0a 0x1dae3b581bb0e45 0x308628285d10a49) (w 0x21d231dc63b033e 0x23e2685c8791b3e 0x1454212836b095a 0x109634e86dd06ea)))) (q (q (q (w 0xf0c0148ef914e9 0x1bdc2ff40298932 0x3f40688029093a 0x234c31b89c30626) (w 0x22bc14d8299084a 0x22641078c57052e 0x1f6c43087891146 0xfcc27388ab113e)) (q (w 0x83c52740299a16 0x246c44b88c30d3a 0xf0e78b829b884e 0x342c34d81370052) (w 0x22c5b28d0b176a 0x329c7a58d0d0a06 0x3ca2014c63b0d36 0xa3c03e8297119e))) (q (q (w 0xc3a212c2611222 0x154421282090dde 0x14a416b8f2110ea 0x3d242818973021a) (w 0x21cc3cf8b7d00ae 0x21b443c877d1012 0x1096310869b10de 0x125a377cf4506f1)) (q (w 0x82407e89110e36 0x1a644ae830f0622 0x119c16b82610dde 0x3d242818463021a) (w 0x1d9237bc6210d36 0x22643d488c7152a 0x15c1e1888f0f12 0x3c8c5da86f70116))))))))) (q (q (q (q (q (q (q (q (w 0x329c0698029084a 0xa631d81bf0c76 0x20f441b8f231871 0xa631d8ca70052) (w 0xb5c2958bf71385 0x5ac31883630dce 0x1b641d0804f04ca 0x11342608f190932)) (q (w 0x4440858a2f0eca 0x83c1b680fd0206 0x1f6c43088a30f52 0x3b3c5da85c70536) (w 0x34340458b231a16 0x13f427f85011286 0x13e01480d31686 0xf0e44e81b30f59))) (q (q (w 0x109640781b30f29 0xa840498f5712f5 0x225c44c87a5041e 0x22c591898d0c77) (w 0xf0c21289431a1a 0x14045a1804f0752 0x13e01484fd09fe 0x13fc28089431871)) (q (w 0x13c27e883d106e 0x243479f404f8052 0x83c51043a98dc6 0x2aac77e87a48def) (w 0x1b7c0cc8d548e37 0xde434c86a1116e 0xa541f1807d093a 0x8ec1238245187e)))) (q (q (q (w 0x54417481310566 0xd841ae83b7052e 0x231e13087f518c2 0x23745b5856306f5) (w 0x259247cc3b50a5a 0x1d6469b8103052e 0x20246858d710f3e 0xb1c4708f4c9287)) (q (w 0x93c1bc837b0d32 0x18642c382970bde 0x25ce310858f1a6e 0x18ec14d83a914e1) (w 0x250c4b98bb51d9e 0x22c02b88f90e36 0x2dd417b83f1118e 0x188427e850109ce))) (q (q (w 0xa4069804f1686 0xea676e89948537 0x83c3a98ecb1441 0x21041d4808b00ae) (w 0x2dd417b83f111f2 0x20dc401883d0f32 0x14040278b430536 0xa6069802909fa)) (q (w 0x384a027ca4d13c9 0x35c43cf875902b2 0xa6e436877d1012 0xea62bf857513e1) (w 0x18dc5438d87061d 0x2ecc59e81990cba 0x308c3ea815105ae 0xa6c38389e5089a))))) (q (q (q (q (w 0xea45b58a83036a 0x34340458c370c46 0x96c34a85888537 0xce41be82cf1b22) (w 0x1744672829b03b2 0xea45418d0d194e 0xa6e06980290c46 0x18ee22685d50fa9)) (q (w 0x18ec565898509ad 0xffc1fc858904b6 0x2d7434d85031836 0x188c65383a90536) (w 0x399a14dc02901a6 0x3c641be898504de 0x2a4c607463b8396 0x22dc46986db0bf6))) (q (q (w 0x39247448d8f0cba 0x12742f080fd18ce 0x93c66585d9145e 0xd7c61189fb186e) (w 0x67c0be81cf06c2 0xea40458b6b13ca 0x18ec2d48d0d1506 0xa6c28084fd1686)) (q (w 0x34c01484e70c46 0xaac1588eec8537 0x9841ae8c6105d2 0x34d477543a98c42) (w 0x1f5426b87e1089a 0x3bb231dc10d06be 0x5b2383c2c3057a 0x18fa38dc3611aba)))) (q (q (q (w 0xffc2c148c78ba6 0x23e65ae850307f2 0x3afc38382490e35 0x27942e988c703be) (w 0x1a6c31d82e905e2 0x15c310850511f2 0x34c0148ca70752 0x4c21d4c29b0a0a)) (q (w 0xd7463082e90562 0x15ec70d463b84c2 0x3a044f2870796d6 0x90401b471b86ba) (w 0x176423f848b07c6 0x2ac463812f0c2a 0x10c0be81cf06c2 0x24ac09889e5076e))) (q (q (w 0x2d0c280871b05d2 0xea417b863b16ea 0x34c014829b0c42 0xea417b863b00ae) (w 0x34c14d86210a0a 0x3d2c60d40298052 0xa6e6a189988087 0x4ac2bd87e106c5)) (q (w 0x396c287814115ea 0x18346838c1f089a 0x179c06984bb12a6 0x5060148b69194e) (w 0x179c0a0869b0085 0x3a620a0c029194e 0x2db477642f78a0a 0x119c5a78a691486)))))) (q (q (q (q (q (w 0x141434d82f708c6 0x179c0698ca70282 0xcd475f41418052 0x60c0268cb085ef) (w 0xcdc6d3836302fa 0x15ec6a18d6305d2 0x13f45338b690b2e 0x140425a860d0aca)) (q (w 0x299c17b8b430bce 0x179c0a08af51686 0x2eea014c0d30052 0x174458d8abf020e) (w 0x662026cd7312a6 0x69458c40d3919e 0x20b4150879717ba 0x1dd440d88251506))) (q (q (w 0x50609b8d0d0116 0x3b34416855111cd 0x41c78c849d1e1e 0x209c31a80ef1056) (w 0x50428084fd1686 0x4dc418802909ce 0x20842738b50820f 0x141441387970366)) (q (w 0x141441386b5026e 0x4dc410881b020e 0x1347a78988820f 0xe5a026c029020e) (w 0x135c65f81291cca 0x2c76841419aae 0x5040928323065a 0x1a6c78f85031e92)))) (q (q (q (w 0x41c6cc8f51009a 0x241c505404d8052 0x2f461f8c37115e 0x29446d38027005a) (w 0x60c094824f0116 0x3ccc55f815102fa 0x13427e8d0d1636 0xa40838d991506)) (q (w 0x294410f8ed0804f 0x386c1328eed193a 0xffc1fc8f490b0e 0x3d4447c8f1f0a06) (w 0x141431080291b32 0x87c383834a809b 0x2afc0948a51140e 0x41c013804d1e66))) (q (q (w 0x163c5f540278052 0x35c04588210d6a 0x10cc282882706e2 0x2f609b8029004e) (w 0x33ca083c4d7092d 0x3cc479983210252 0x36641308d7b009a 0x9c05e82ed06ba)) (q (w 0x2f744d940278052 0x20b407e82a10f2e 0xcc42b28c1f1dee 0x179c2e889530c1a) (w 0x3c7c021404d9036 0x4dc2f3804d0d36 0x9c0148d0d0116 0x299c1928c548087))))) (q (q (q (q (w 0x1362f38dfd1686 0x188447c8b851ac9 0xa4013804d0a0a 0x3c9452140bd826e) (w 0x3c7c214872d017a 0x10c28288270d36 0xa409b8821009a 0x3592021c0270bce)) (q (w 0x10a026ca9f1b32 0xa4013804d0656 0x127447688e8804f 0x83c70e8863061e) (w 0x192c3f686210b42 0xe2c5ad89950b06 0x4c00b8a7f0f6a 0x17842ef82d7001a))) (q (q (w 0x21a41c7838d0bb2 0x207c2ec86150bce 0x4dc013838f071a 0xa677d876a804f) (w 0xa52021cb811c71 0xbac18e81f30056 0x2f61218c50809b 0x22a092ccab0115)) (q (w 0xe3c72e41378522 0x36146e887948283 0xe5e107855a85ef 0x2aea1d4c0931351) (w 0x25b423e43ff8b26 0xbc01283e2896b 0x1e9c6248812804b 0xb4118455b9102)))) (q (q (q (w 0x164e58a880c8463 0x17460cb8a911b01 0x1e844058d8d1101 0x192e6de87368c6b) (w 0x356a35ac0850335 0xd02383c2610d2a 0x13dc293471b8612 0x1fb625d8b3a8ed7)) (q (w 0x3032463c1db1a81 0x327a473c1571172 0x160420b48f98a0a 0x25b6708819a9287) (w 0x32435349738106 0x1ffc09c445d88ba 0x168c54746a79236 0x8c02a86328fff))) (q (q (w 0x6641428283019e 0x24c45b88e11d12 0x33e2f98aea8047 0x17ce25482770ffd) (w 0x65a3ffc50919c5 0x25ee07f81390192 0x2d0a4c6cd371151 0x6cc3d5487f90fe)) (q (w 0xce41998c509333 0x1d0c3c58b271387 0x266442281b1034e 0x6b43d549f18f56) (w 0x27c64f889fb8ece 0x67c4f885231135 0x281e4f8889b09fa 0x281e5038af90f55))))))) (q (q (q (q (q (q (w 0x251c43289530a45 0x281c4f8889b033e 0x27c668e8522928f 0x197446986fd147d) (w 0x12cc4328ed6940f 0x11a62348986945f 0x1a262f2868905c1 0x251c5878add1149)) (q (w 0x261e0eb8dee914b 0x2632521cce51a81 0x22b24c6c2970542 0x85467584e71572) (w 0x34dc16382c118a2 0xa8c4594a4d8b1e 0x22145f687669167 0x299e44d850900ae))) (q (q (w 0xfc2538ce1b1aa5 0x2ac44ca8f490e12 0x29d631085970ff2 0x9843108c8b1c8d) (w 0x14bc20789aa951f 0x165c50e8a75132a 0x26ae4a58a8f04c2 0x1d9c0e28a671375)) (q (w 0x35c673850d00ae 0x26ee44889ab0ffa 0x1eac71f80fd1365 0x1d9c08289b294eb) (w 0x165c4a5898d14ea 0x21dc0498505110a 0x26ec44d87ab0a0e 0x26ac3fe858f1152)))) (q (q (q (w 0xc841938c5094eb 0x29d62cb8a75108a 0x2f619080bd06f9 0x1d9c3a184fd130d) (w 0x6940d581af0f16 0x29d40cf80bd108a 0x22a44dd889b0f56 0x21942cb858f0b2a)) (q (w 0x314412d8dce817b 0x354c30e84fd065e 0x2f605e894b1c36 0x3a0a4ddc2251221) (w 0x1c743854a758132 0x2a3e2d8854c8e3b 0x20f2549c2270a99 0x38cc38340d781ae))) (q (q (w 0x1a2a383c5071966 0x12d40ce468b9e72 0x1f40498124952b 0x55c4aa41258c42) (w 0x67c293415785ba 0x13942ae865885bb 0x1b5a272c399073a 0xfe41f84a9f9c56)) (q (w 0x440058c069573 0x2f94484816c9577 0xe7c25483c49597 0x2e044f343c59862) (w 0x2d5405d841c95f3 0x200a591c5a50b82 0x3a2a59dc7530212 0x168447f4b3d8356))))) (q (q (q (q (w 0x4c00b801896a3 0x2a342f98d6e96ab 0xe7a5b2caeb0bea 0x12a46a185990dea) (w 0x2a342fa8b650be6 0x33c2ac85a31746 0x35ac6bc40cf95d6 0x12a636b85671a86)) (q (w 0x9bc57a852f1af1 0x16942c784a90b82 0x2092254c0cf19da 0x318a2accdbb0ba2) (w 0x3b6a2fac5a7055e 0x2bd429746f596d2 0x33c254858f0dea 0x40c0d58964819f))) (q (q (w 0x1be46b88c8c8953 0x16342cb85b91aca 0xa8457a852910e6 0x25962a7852f106e) (w 0x165c2bd8d6317f5 0x26844b287ef15ea 0x33c43a86f50a5e 0x1bd62258eda819f)) (q (w 0x33a4b2c5cf08f9 0x6ac6cd40cf8dea 0x2a366cb88088deb 0x31c023814d0ed5) (w 0x185454b414d80e6 0x14142838b4709ea 0x1a455c476b8a5a 0x188470a87f91562)))) (q (q (q (w 0x2cfc58b875880d3 0x145c27e89530efa 0x1414435886d1096 0x110a575c5070f3e) (w 0x2baa221c527093a 0x23a2575c5191602 0x1b0c34184a113ea 0x336c2c683f7086e)) (q (w 0x1fba21bc84910e2 0x3c2441b82a11b82 0x234c4df8437052e 0xf24575865d0cbe) (w 0x212c310850d12a6 0x141443c886b10ea 0x10de29b80b10a0e 0x21cc307876b10ed))) (q (q (w 0x141c436884b086e 0x202221bc50717f6 0x41408a87591c7e 0x1bf42fd468381fa) (w 0x1a0c23d89710e16 0xf441e58bfb0ff2 0x21ac43c879f079e 0x14f21e7c5070a0a)) (q (w 0x243445a819d04fe 0x23a474887150e16 0x14a429688730aa2 0x9fe6d98a7f0bc2) (w 0x67c0d589e5106d 0x28fc38a890d032e 0x1d6408285e10bde 0x9fc30d86c390f2)))))) (q (q (q (q (q (w 0x12ac0828bfb09c2 0xfcc1fb89870eb2 0x10ec43b83cf127a 0x18842868439087e) (w 0x21b442488711096 0x141443c879f10d6 0x30f21e7c0b10a0e 0x261a1f9c4ab165a)) (q (w 0x20241f98759170e 0x21e43cf886b1096 0x149a1f9c5070a0a 0x1fe40eb8e3f028e) (w 0x10ee0b48de2828f 0x2afc58d861d0af6 0x1b4c4868b170efa 0x51c3ac84ab08f2))) (q (q (w 0x1fe434183f305da 0x21b45fd860f10ee 0x141443c879f10d6 0x21d421b83cf0a0e) (w 0x284434141478a0e 0x20241e7c0fd17f6 0x1e7c4358c3d08f2 0x2a321f9c5070a0a)) (q (w 0x21cc3c982090442 0x17842f788e91ade 0x21dc3fc861b0c3a 0x25c4349870b0c1e) (w 0x21ac436884b0da6 0x141c28288790f3e 0x1fe472143f387e6 0x2024467885a886f)))) (q (q (q (w 0x1a0c21b8bfa8d07 0x7643be88370552 0x1274293819f039a 0x1e7c435886d07e6) (w 0xfce28387350a0a 0xf3c3f7c8cf032d 0x21b427e877d02b2 0x141c282879f10d6)) (q (w 0x233e27e877c879f 0x21b415483cf0d06 0x141c3cf850510d6 0xdf40348984879f) (w 0x1cd41e78837151b 0xf3e2838bfb0a32 0xfcc1e781a3119d 0xf3e28387350f3e))) (q (q (w 0xfce28385191519 0x1a0c1768d990ccd 0x68c1f988370552 0x1cd43cf84fd0efa) (w 0x51c1e7843f10ee 0x21b4282886b10ea 0x141c3ac8bfb0a0e 0xfce2838bfa879f)) (q (w 0x141c4258b87098d 0x1a0a333c1cd0a4e 0x76441b82a9086e 0x18742ca84c70a4e) (w 0xfcc333877d0346 0x21d44258759079e 0x14143cf886b10da 0xf3e28381470e6a))))) (q (q (q (q (w 0x178429688e910e5 0x25521f9cdb314fe 0x202436185dd05ae 0x10fc469887707e6) (w 0x2c5c58e865d0872 0x12ac09a886d02b2 0x1b0a1f9cbfb10f2 0x113c0c7815104fe)) (q (w 0x1654004807901f2 0x1a2c2f785ed0b1a 0x1fe430d861d16ea 0x1884307887709fa) (w 0x1e7c435886d1096 0x1df4283850510f2 0x12ac0828bfb07e6 0x1cd41e781350352))) (q (q (w 0x1e7c4358875028e 0x1e6283850510f2 0x188469283ad19fd 0x9fe0d58a7c828f) (w 0x26841d6cd210989 0x1e4283884b0bce 0xf3e283886d1d4e 0x33a1f9c5071db5)) (q (w 0x141c5c18d6f066a 0x1e4303860b0496 0x11d42044079879e 0x279a067c6ff033a) (w 0x9841c78a390c76 0x186c31087f90e0e 0x10de0d287a0879f 0x31223acde10f41)))) (q (q (q (w 0x3452305c09d007a 0x38cc30589490cc6 0x92c6b546678576 0x213c63086670bea) (w 0x67c15d85a70b86 0x199e21b877e8beb 0x67c6d688390bea 0x6ac3d045f59b72)) (q (w 0x1a0c5a688388d07 0x17d43ad8683833e 0x1b0e0cf8b4c8beb 0x4640638183130d) (w 0x1f2c4f08663007a 0x15c0a685c30496 0x213c3d08de10c42 0x20e46dc85f5033e))) (q (q (w 0x199c341875b0d86 0x20e208cc6c31072 0x10de361814d886e 0x17d60368cb90185) (w 0x100c02384f7130d 0x53a333c0c3018a 0x2e401581910a2e 0x60c4f04683807a)) (q (w 0x2fc383c075130e 0x1a0e07a803d0d06 0x1a0c3318707030d 0x1e840d5875b01ea) (w 0x1b0c41c819f109e 0x11d46dc81190daa 0x1e8208cc6c31072 0x46423ac87d0366)))))))) (q (q (q (q (q (q (q (w 0x1dfa08cc6c31072 0x1f2a08cc119086e 0x67c5ed83270642 0x1e404984ee886f) (w 0x5445c0824f1532 0xbdc0d0877f13c2 0xadc3f882970f42 0xccc3ad811906fa)) (q (w 0x10de21b819f1b72 0x10dc43e81ad0f41 0xdf221bc3330eb6 0x2f6c21b87cb0586) (w 0x5360a68437833e 0x13be28b8189098d 0x261a341c4fb0311 0x1a0e0798683109e))) (q (q (w 0x13dc0238d35029d 0x3cc2778db90d06 0x1dfc0d5875b1292 0x3784427819f029a) (w 0x1a0e21b88390f42 0x1dfc036819f030d 0x32e405f46c3829a 0x3d43e585f5048a)) (q (w 0x1a0c0368b730d86 0x5343bf8db9033e 0x20e43d081ab0eb6 0x9bc6d34245886e) (w 0x2fc063809d06c2 0xf46dc8119033e 0x1e840d5875b048a 0x261a2fac4371072)))) (q (q (q (w 0x213c2fa8075030a 0x6ac3ad814d0efe 0x17d621b88390f42 0xac3e582430189) (w 0x1724277814f13c2 0x1d6c122803d0bea 0x213c3d08de10356 0x10dc41c8db9033e)) (q (w 0x642122c14d0efe 0x67c427898700ea 0x20e43d081ab0eb6 0x13be21b814d0efe) (w 0x60c0a7802b017d 0xf40cf84ef1b56 0x20e43d081ab0eb6 0x5343bf82450cc6))) (q (q (w 0x2202277c4371b72 0x221c5b7854b0886 0xbc0168297099e 0x60405f80c70a4e) (w 0x1d6c01e84ef02fe 0x1e846f081ab0c42 0x220c0cf82450cc6 0x10dc41c8db90232)) (q (w 0x20e423a814d0efe 0x6c43d04119886e 0x53608c873710fa 0x5340cf8dab0a45) (w 0x5340cf852502e2 0x1f2c15f8a5482ff 0x20e41998de50672 0x141c3d0886b035e))))) (q (q (q (q (w 0x53408c873702fe 0x1dfc0d187a0829b 0x53608c8737029a 0x5343ad81a90f41) (w 0xd8208cc1190e6e 0xac0a7414d8e7a 0x60601580c482ff 0x16da122c5a7015d)) (q (w 0xf8a21bc65d116e 0x8d41b744758066 0x814166423584da 0xaac63042cd8406) (w 0x1c6c306436f84aa 0x10d403c887c89df 0x23122dbc7370856 0x1726150891b0126))) (q (q (w 0x28745b586c90f95 0x3a422745f58a5a 0x198e17487d88c1b 0x17d66dc85f515b9) (w 0x26fc1048c1719b5 0x1bbc34e869f149e 0x18ec44388390aa2 0x9842c2858d16d2)) (q (w 0x36e44058119109e 0x18ee31085f51102 0x18ea2dbcdcb0b6d 0x8c4147463b8402) (w 0x9542db82318522 0x36e4331863b0f96 0x16de31085f50b6a 0x9841ae8ce11705)))) (q (q (q (w 0x9845eb463b9b72 0x1f2a361cdb90d07 0x18843618c8b0c76 0x36e42fa85b704c2) (w 0x18ee15084a88b6f 0x371c18781f705c1 0x246c34c88e112ba 0x1a1e33b86870542)) (q (w 0x83c08c8ec31071 0x1ec2361c7f11016 0x38bc4a984cd899a 0x383430786868dab) (w 0x1b0c189810b10f6 0x202c42687c9041e 0x25741b88db9069a 0x4643f8891b0d32))) (q (q (w 0x183c2fa888486e3 0x21ec3d083711102 0x35ac0e789c486e3 0xd844f08ab10efe) (w 0x2f6a343c15102b2 0x3c6a361c98503aa 0x17d4440820f0d0e 0xbdc3f8880b0232)) (q (w 0x36e41b888390d86 0x93c57c46879d5e 0x46431a896d0bea 0x1cdc151864b1b72) (w 0x9cc6a946358fe2 0x29145c146c395f2 0x1544142867b11a6 0x1b0c2fa8881041e)))))) (q (q (q (q (q (w 0xcf41998985110e 0x192c151863505ee 0x1fc440586870e6e 0x21ec6dc83711072) (w 0x9dc57a8af886e3 0xdc43d045f584de 0x18be17c862e86e3 0xdc444285b71a19)) (q (w 0x9842d686ee86e3 0xdc66e183708b6f 0x1862114c2291bf1 0x8e42ab46359472) (w 0x155e0e689f08473 0x16f414b854f11ad 0x2b5420e464b8b82 0x92c65645498a92))) (q (q (w 0xdc444187cb058a 0x17042d28de88d0f 0x7540ec873710fa 0x166c45e82bf0692) (w 0x1b0e1b88883196a 0x186c2ee8af11921 0xba43d8c5ef0e37 0x127c36186870f93)) (q (w 0xba464946879b72 0x46432546c395e2 0x17842f388870b1e 0x20e424f83711106) (w 0x2dec441449f8d0e 0x220c2d0849f06e2 0x118c306437186e2 0x1a642948c8c893f)))) (q (q (q (w 0x1a1e490883a8c1b 0x1f2e40c8a031025 0xdf43f8c2430e79 0x213e70085229017) (w 0x106c20e83d71721 0x21de296842090d7 0x220e2cb8ba51705 0x1b62462c1a50f21)) (q (w 0x1c3c1138be509da 0x896130822510c6 0x16b414a80610e1d 0x89412f800710c6) (w 0x18841b78e7689db 0xb8c1758c530866 0x17c2387c32b10c6 0xde434c88b71232))) (q (q (w 0x29443a828f052e 0x2743a087a9035e 0x1b6417182251956 0x1c3c42184ed05d6) (w 0x89418f85ad04c2 0xb8e45d8374844b 0xc7414a80610099 0x218c1ae83610b5a)) (q (w 0x1b62026c261044a 0x2fa112c1270252 0x3bfc41d44ed80f6 0x11ec35587a28e1f) (w 0x184c3ba47298e52 0x1a1a467c7811177 0x20b2343c8250e1e 0x20f246bc88f02ca))))) (q (q (q (q (w 0xa84140482f905e 0x24862d68c8a9233 0x25ac2ff85cd08f1 0x255459a865d11a6) (w 0xea2e6c4ab0206 0xaac6d7403b846e 0xf9c5ec42378c42 0x90c72549c586fa)) (q (w 0xdf44e28a7115f2 0x11f422a8444938b 0x16441e2444588f6 0xfbc1318d5a878b) (w 0x27c64328e2c88ab 0x27b6483835313d9 0xd441ac88b906ed 0x1ea1a8c09313da))) (q (q (w 0x314063837780b6 0xd4c50748b9808a 0x280e0818f1b06ae 0x31421a8c2a106a1) (w 0x29161be82430612 0x20b252ace1f1a6d 0x183c73a4a8d8dae 0x33ac56e8f209533)) (q (w 0x1d9c160805718a2 0x293452a8b791a6e 0x263446686e31532 0x163c286860f04fa) (w 0xd7c0a88906949b 0x3a5465a8a709533 0x183c72b858f149a 0x3c243a14a4d9db6)))) (q (q (q (w 0x2b5614188b3052e 0x76c0618d5115f1 0x5b402e80611a82 0x93c1b0835d17ca) (w 0x3b6c049894b15aa 0x2c62061c4fd0cfa 0x183c3c581a5131a 0xecc5f286c695ab)) (q (w 0x3b6c2d5841d1db2 0x20c049874300f2 0x254c127894b00fa 0x183c27e8ad510ca) (w 0x1b5c5b88d788767 0x1eaa56ac86512a6 0x11a45c44aeb8126 0x21944a9851f10ca))) (q (q (w 0x22b424e88a488d3 0x132e5b388a90996 0x132c452cd0d0ff9 0x1e2c0ac89068997) (w 0x13f40ec8ce7115e 0x224428f852516f2 0x21941cc84c7128e 0x9840458ab3049e)) (q (w 0x279a559c4cd1296 0x252c199833d0866 0x11a6265846895e3 0x93c084896d0f55) (w 0x10cc14b8af9102e 0x1474262888506fa 0x2bac27c8947145e 0x290c4a588651db6))))))) (w 0x265c9f11152 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(17,8377647825138995449960361045000223),(18,1044953874295808135),(19,133605495595214),(20,85771571175457),(29,9740205157030922625030),(33,6899906536868590977174),(38,1080966727188471920),(39,614090802155988457352766619792),(43,123160269013145),(52,1004415979152089261),(55,6383294111765882896523),(60,131956496654414),(69,1425454),(75,1582191371073917348503010435743750),(85,113261375783055),(86,117659959230615),(94,1089994819848560754),(97,70620146176337557883139993054877179935),(103,8701861847966236941350088009269262),(105,2398292919958622126094),(107,8265145753304180457519),(109,1085494517682217105),(119,9150621010532305518689),(131,5030592243830799285141530316308630),(134,133605092925618),(137,842272098311569576),(140,14362001441),(141,118477903405421912725274630),(146,67404514336538341555822607),(151,1071986468854546636),(152,98968060395688),(155,1071953479747092526),(160,16376553667),(163,5030631862748276263157399928823974),(165,1022419931696873606),(166,842272098244427930),(169,123615100178952994481725446),(170,1085481323140030609),(171,34759827313132030967144477),(173,85768014356507),(179,282277532887434866873424109578),(189,102264245985359),(191,65287897906425678936473735),(192,6493974572909001244807),(196,66498483964537087903039633),(218,85772108693537),(219,105563586494497),(220,8855139800492855271457),(223,123158188490785),(227,108202698242195238399959087),(240,554655172533130406168439644296),(241,4543794599349140874029354768793736),(242,80273610948643),(245,1974453),(247,873790146729820294),(248,873792345753075846),(249,873796743799586950),(250,124804368777350),(252,206716307021912),(253,873791246241448070),(254,873793445264703622),(255,873797843311214726),(259,107214464712872),(262,1759395434277835278438929666337553613871212697093396447254),(266,1974492),(267,10847144912192706764806),(269,8781442908838773768327),(274,8855405529915917942896),(276,1040445325121503367),(278,819750800968704134),(279,69520134534379144305860742),(280,71939572589096243238879400),(282,247606446115881704746322771996),(283,8228117154419162079405),(284,2271889873848535090615370587144226),(290,8892407117098240786566),(297,1342104577746755594),(302,16309346334),(307,837765199746654346),(319,10551929459065653248025),(324,8707863115721195528367),(326,55012618834602977764950150),(333,1121529909959033000),(334,13577348635934796931113),(339,112736502093620529255030818),(358,1080969475833340078),(360,1080969475564880016),(361,299615645646426766220475121711),(364,958573),(366,123709823844385),(368,11289920815357093109778),(369,2398346963154150572054),(377,837769598330101906),(378,1089971177462849682),(379,117659959230487),(386,120958292951208),(418,136352328237208),(420,136351657074840),(424,34155069282443334821085215),(434,102816284008602),(436,44131105699797611298676765),(438,23878314290927109606203414),(439,8781523983528879317165),(440,14362787926),(443,918828892453724301),(445,8228175697365288943754),(456,96720928460606464999030800),(459,31131869222130632009891854),(468,217903743965704388027491803161),(469,12027736546106405347334),(470,1121530462735114434),(473,4908937403312792449193960462966815),(480,1597499),(481,1117015860943790113),(482,616566985536069413916963872962),(483,1035945575865442438),(487,68010305592077798981681327),(494,133606166700233),(498,2028466291749516073564784185065478),(499,12550840495),(500,1486237360156401674),(502,16174817425),(504,113263389532298),(505,133056008282190),(509,130857051988138),(511,132507124711597),(515,71939646596776408078729384),(517,8264983604474263158880),(523,113813011087502),(524,9150422813659485626426),(528,1017936125158047882),(530,1008906376451637281),(535,6383294111765278867592),(537,136354341593271),(539,10588976095992507539488),(541,73450582433783175621877915),(542,19109680895795185690677187267669344262),(545,68010194641357791696838704),(546,846853145309220564801958363154),(548,999917329071677587),(549,16712098023),(551,117661972979858),(552,133055135768722),(553,122059683897542),(554,124258706907275),(558,16617236399593237087901235419493253126),(560,599232500440074650135412490374),(564,8929237563651935584321),(566,8154420235271450837128),(570,8560262138231797121159),(576,8781627578416547618958),(585,67103316034431699526033555),(591,121510397894811),(593,8596943934656338837640),(596,2398324453952576544793),(602,1292580927314640918),(610,1121520016837673154),(611,1013429226861772953),(612,1396214294466838550),(613,4908900264204920041059071996321817),(614,1013431975439179921),(617,1008925627905581208),(626,1117025212497936553),(630,505131525742339326066404966536),(631,75264192533143952200892568),(632,123314123386407213708361757),(633,247616118703174372530829410332),(635,1013431425616593053),(647,1121520017173135520),(648,284755528881373903497283764246),(661,23757471843),(663,16242229475),(664,8375366808797702840358),(666,8892402629997260775591),(671,1693419987324903511),(676,4827787959671130988326080575094961),(682,3023207),(683,1013431974969450649),(684,10552375365456609140758),(685,69521130654015935863848974),(695,594283158540468290710104785064),(713,55009445431596470803570702),(718,75264524673627466696622253),(731,11806790008317904691232),(740,34155069282436737415774239),(742,2454456314547053621359369257173017),(744,86445058993852977741291542),(753,1693419988063027285),(754,1675403390463148084),(756,1099008066551611586),(757,9187573055923462799541),(760,10551893412126692425745),(761,136905372786861),(762,1121499123767713965),(773,6494042131851751071879),(774,1445780281935847462),(783,1035933474257379361),(786,14351864145614343323654),(787,8781650092014221738119),(788,14499438098204019736582),(789,14647012050793696149510),(790,14315123789751604543522),(791,2312442301262406305528384630046738),(792,14942159955973048975366),(793,15089733908562725388294),(794,129754922918058),(795,3449143),(796,36574175493948579860832288),(797,34154552728566677006180377),(798,3547439),(799,16376422571),(802,999917328870269063),(804,3318037),(805,72846562344876533820694560),(807,3449113),(808,3514649),(809,3547417),(810,1825580289944514897476308764278790),(811,188022327369750),(812,9150670554528199803074),(813,1116971880479072353),(816,7084207325725359611937),(817,1094498968627798197),(818,123709823844567),(819,4807488207722520537484926207008910),(820,3187015),(821,3186987),(822,1004405532986228875),(824,1441187618107940893),(825,842272097908900008),(828,131947905630225),(830,3481903),(832,106114617548960),(833,133603213615279),(835,1441257446358351962),(836,35365286459710967164330002),(837,1094481374629568646),(838,102816418201768),(841,3547447),(842,111612980969628),(843,80273610948709),(845,123160135016604),(849,3547457),(850,810742502202245148),(851,279801047644815880327637680148),(852,3318099),(853,963870381855465495),(854,80273610948638),(855,15033909344),(856,1035908187906162790),(857,134156727795883),(858,10551893412126692392977),(860,3383631),(862,3481935),(863,1818831),(865,9003105604190109917365),(866,9150666047630171045977),(867,1089951383434608754),(868,127008761438377),(869,8117346603139205382289),(870,1544788004676763680),(872,3514711),(874,1013431974969417873),(875,1974504),(876,1080944184179867760),(879,3514721),(880,702641815480746012),(882,1116972981198831736),(885,4464621031976212299824),(886,3449191),(887,792353563387089416319635300384),(890,2398346975798534291481),(891,31132754688364167534207001),(893,3088753),(894,1802357),(895,3514703),(897,1360184397399375886),(898,222109201236019),(899,557131657480569954641437139085),(900,130857722667147),(902,123709823844559),(903,105563585986593),(904,105565599309857),(907,27112915043),(908,12483715223),(909,1099011914104004786),(910,1697905443869343766),(914,98967590600794),(915,1098980570169991226),(916,103371053603232702131789894),(926,98967926169768),(933,684627416971264024),(934,8781695141206782566535),(949,8966158075046789882050),(950,1080977172749623354),(951,68010268685079400624136345),(952,9187550532427432255689),(962,1396218692513390630),(968,1441187618846146589),(969,9039999101134762950822),(983,589329584920792354225089265858),(984,1094492369746043058),(986,819735405792378934),(988,837749804301860922),(990,864771402066083904),(992,132505983885485),(993,1035943925054292115),(995,927821796849270862),(996,133605025603765),(997,113648177664763679797346358),(999,80273610948698),(1001,1008886590141939808),(1002,102816283852946),(1004,1094498968627798194),(1006,282270278373146871828672757766),(1007,4464634531228745654297),(1008,10470252679),(1009,231455318671448),(1011,8966090515553747280019),(1012,11437823592292419944470),(1014,136904298913952),(1015,2398292919958622126102),(1016,12081045675),(1018,8965991420966634496134),(1019,1121515617918664857),(1020,1802413),(1021,93700606493217123155705906),(1023,1040450275608486038),(1029,106114953076896),(1032,810742502202146832),(1041,8265105217604838694970),(1047,8265006119717513207839),(1063,596759038323855114533879546016),(1069,86441553801710807428620317),(1077,8781650099713622007950),(1083,8966158073946136985738),(1087,547228136170054643871311315084),(1089,1094485772139339946),(1104,8117382631936224346265),(1106,133055806062638),(1111,1080969473349263407),(1112,74959857829633376278945889),(1113,11142342353119804121105),(1114,3383655),(1115,3383583),(1116,505132735110939353507041583249),(1117,102265051111452),(1118,132504104575136),(1119,1364647868610920486),(1120,124259713802379),(1121,9150621011627119288416),(1122,1441187618846138397),(1123,73148314049365871283814513),(1124,783720353071489158),(1125,1013423729169260689),(1126,238048629882912),(1127,12483526684),(1128,1080962878159519856),(1129,3449209),(1130,1597626),(1131,1080966172666748955),(1132,1071975473000079495),(1133,8264979067335235330075),(1134,133606233923782),(1135,977399330331181209),(1136,3383599),(1137,9187573042176144539816),(1138,36573216146123571549315086),(1139,160950038533970314825782403086),(1140,13872496542763753201752),(1141,12483493912),(1142,3088695),(1143,1071978770998050831),(1144,1013423728632537241),(1145,4464580496829713006630),(1146,36574286196931022469922886),(1147,131951059804190),(1148,123709487841433),(1149,3481959),(1150,100617260703894),(1151,15973843139),(1152,1071978770998050887),(1153,8523395679932774998210),(1154,74962256325246109491986630),(1155,14508844018487257410519054),(1156,1071978770997665931),(1157,122059683897486),(1158,3547423),(1159,1071974922706886791),(1160,102816082608270),(1161,11142297321521979711530),(1162,12549709851),(1163,34156139369243293977493518),(1164,11142342363015744405542),(1165,1441214007527989280),(1166,1080949679992873053),(1167,1292558934397468686),(1168,11745444009),(1169,94012136865822),(1170,8191322754810400415879),(1171,133606166577325),(1172,134702725243055),(1173,8965991420966902775942),(1174,932354531118497878),(1175,9003105606937009897652),(1176,9150422813660022513722),(1177,10551974489564368805902),(1178,9150670558927454314696),(1179,16375980203),(1180,12886425664),(1181,132507124711594),(1182,247617025176151133020431597584),(1183,136905506832562),(1184,132507124908234),(1185,1022430928155533454),(1186,16711909557),(1187,133055806062625),(1188,963850593868234838),(1189,1982650),(1190,1013416029567746188),(1191,707150362641645626),(1192,1013423728632266905),(1193,123709890822338),(1194,3209981194294905790490),(1195,120959232483488),(1196,1013397887356977230),(1197,1445681871819423758),(1198,3383607),(1199,4464634540572782411798),(1200,4464634531777360658464),(1201,29319661151887798518988831),(1202,12618090908207934758934),(1203,188569935560726),(1204,157783609884694),(1205,3449175),(1206,14508844018487257410486286),(1207,26599578080260235488083990),(1208,3383639),(1209,14508844018487257410486289),(1210,2547999),(1211,1292563332980850710),(1212,963870386218524806),(1213,86448526675461624815624211),(1214,1040432131183337622),(1215,9150593984536427307062),(1216,3514655),(1217,14315123807345938333762),(1218,106115422847129),(1219,8302025737250526142609),(1220,15973753047),(1221,12550815883),(1222,1089933786348920879),(1223,74962293218733706215751874),(1224,842273747444818089),(1225,122060220686486),(1226,129755929600175),(1227,14899863727),(1228,1089933788496535585),(1229,133606502359210),(1230,15101190319),(1231,8781650096414415986830),(1232,136905507012824),(1233,1085494517078286505),(1234,2941271),(1235,71939277553793149130899590),(1236,26599578080260235488075790),(1237,133055873736879),(1238,8929061886975671803965),(1239,130857387450534),(1240,13208413754460270542886),(1241,2398292919958622093326),(1242,869295345074798638),(1243,121508115734677),(1244,116560246309013),(1245,842273747377438855),(1246,1085498366644265136),(1247,3481969),(1248,133605831123122),(1249,1089977224239718514),(1250,614091408352941754340254941328),(1251,1040453573605990535),(1252,1441187618040840209),(1253,1071974922706862215),(1254,136352328237229),(1255,864788446912544912),(1256,79172421296218),(1257,255042247670909141905804877850),(1258,130856783569091),(1259,1035927975893524519),(1260,12550750259),(1261,12549775403),(1262,972888033719558280),(1263,8781650092012610896007),(1264,12550840474),(1265,105565599260736),(1266,9150454355355659141272),(1267,1089973926376145066),(1268,206724629602425),(1269,1693419988130209817),(1270,160950038534037874867708354574),(1271,4464580488581160943638),(1272,8929309622895510143090),(1273,13208332681418425950255),(1274,1933429),(1275,130857051578507),(1276,130857051480203),(1277,1089954680358576161),(1278,1085468127255675049),(1279,2398324455052759318560),(1280,10551749296938616537105),(1281,19647221532257294190108697),(1282,16643981371),(1283,1292654047455272985),(1284,1013431976714576029),(1285,131956428898334),(1286,34154552728568326877610006),(1287,2398346975799809409046),(1288,9150427334307180912790),(1289,932341341543014542),(1290,13577794496696289124400),(1291,132506990731465),(1292,132507124957233),(1293,1117027414004564148),(1294,124259780747437),(1295,1612416766616289350),(1296,23878314290927109606203417),(1297,1080959577744744497),(1298,1080943079768596527),(1299,8191327264457946112150),(1300,1013428127551529110),(1301,1080969468987310097),(1302,999917328870465671),(1304,1080969473349509184),(1305,9150670558927857172680),(1306,1013429227600052418),(1307,968389382498336903),(1308,134702725243050),(1309,136352328163480),(1310,67103537422388229521866887),(1311,1693419988130127897),(1312,3837386676579804241942),(1314,9039994573341920067698),(1315,11812077658),(1316,8486326530506415587462),(1317,18438295712639366413369366),(1318,8929151926531082543136),(1319,127248408177052279909048358),(1320,1094477526070509718),(1321,1094477526070542490),(1322,1974441),(1323,15839469781),(1324,1049462423135264928),(1325,74962256325246109492125894),(1326,133056746307754),(1327,132507124957353),(1328,15503966415),(1329,52592737774265595459018784),(1330,12986944727638752886809),(1331,4908897788626556272209495295524895),(1332,136905573990569),(1333,999917328870744214),(1334,6715263390866586460175),(1335,6715398548333900587023),(1336,16644980972),(1337,16107044923),(1338,8781492448434943303819),(1339,26599578134303431016529942),(1340,29319808829440772280672285),(1341,29319845722898681519357974),(1342,10551929440923711389721),(1343,1094498968359362743),(1344,1013431976714576017),(1345,1974494),(1346,134156727935186),(1347,2029367045683685801998),(1348,842273746773524627),(1349,8781668109163658019010),(1350,127555831988282),(1351,1040455772025512102),(1352,10551947470165694996502),(1353,8781690634857772146863),(1354,26297162157915291007500302),(1355,1099011914909532372),(1356,463043373662804197161042173966),(1357,1040449725517127830),(1358,130857052004557),(1359,1085484072120631465),(1360,2029367045683685834774),(1361,130307363135666),(1362,1085494518957400233),(1363,864757655955890240),(1364,8965991420966903046278),(1365,83569393803297),(1366,133605830877365),(1367,12618036865563303206934),(1368,12550774938),(1369,599230989282759596704928047218),(1370,26599578080272879938953242),(1371,102266662387880),(1372,121509860958346),(1373,71938244414515186939265166),(1374,175938034212896),(1375,133603213631658),(1376,130306356609218),(1377,1094505015673315511),(1378,1040450275608510671),(1379,123709286842562),(1380,123709958094881),(1381,71939277553787101548609691),(1382,1085488470704062658),(1383,10551929453568162258970),(1384,7084346957107501006992),(1385,8781668103664690380938),(1386,8929309622895509848178),(1387,289712427268365160154757873716),(1388,13208413754460270772294),(1389,10588976081698453446681),(1390,1892574),(1391,601710798517813549942376390790),(1392,1121523315976691881),(1393,1071983720075288745),(1394,9150404799260976144438),(1395,8486466157489234174016),(1396,128105185681579),(1397,1089933787288428559),(1398,136905507045596),(1399,1071986468586119307),(1400,1089993168567746713),(1401,74962330121229603585056975),(1402,16712098028),(1403,6862891410292029530143),(1404,133053457809578),(1405,1396163716932059167),(1406,1117025214578606280),(1407,16241590296),(1409,1121528264047395029),(1410,999912930488475793),(1411,133606502310101),(1412,123709555335328),(1413,1013431975707648145),(1414,176479737282648),(1415,36574175471422335386771488),(1416,72846562344876531941646368),(1417,16175128798),(1418,2029367045683685826574),(1419,10551947485558790660121),(1420,27505460689152772346716174),(1421,133603213631642),(1422,26599578134303431016529945),(1423,16309256373),(1424,12550815917),(1425,72846488494897128904335505),(1426,123155504037921),(1427,106114483200145),(1428,12618009843415447429145),(1429,71938244396500788295458962),(1430,188581009104984),(1431,10551929440373620023313),(1432,1843407),(1433,72542670444346252635504784),(1434,10551785325185745502233),(1435,1085498367650685073),(1436,1071986468854669517),(1437,7084369463005371957271),(1438,86441406191734919298015257),(1439,315820256189040085418028718012062518943889),(1440,102264380407942),(1441,121509458231453),(1442,133605830647955),(1444,1085491220154228896),(1445,1085494518957662409),(1446,132504104468625),(1447,1121529911972421813),(1448,16175169731),(1449,6863008500583537827867),(1450,107212048482320),(1451,175933739245600),(1452,85771571437601),(1453,133606502359242),(1454,133605831139541),(1455,133605830860978),(1456,106114617417873),(1457,1071983720075436198),(1459,16175014089),(1460,16712098018),(1461,133605830910133),(1462,16376537261),(1467,226503757791264),(1468,133057081884873),(1469,1999089),(1471,1121529913046384852),(1472,12550840490),(1474,132506117841041),(1475,1802445),(1477,4929214851785857893864218459160710),(1478,1288114707726852110),(1479,10551929453568162258958),(1480,121510599155912),(1481,106114684493969),(1482,869297543158374545),(1483,1693419988130340967),(1484,122059683381387),(1485,8781650092015765282961),(1486,132505715441858),(1487,86441553801713007995387935),(1488,1085491767493902508),(1489,130857454854339),(1491,9150679567226287751366),(1492,67103352950434546278785162),(1493,1071986467243679883),(1494,123709957873821),(1495,1080977172481187894),(1496,1013428126947156118),(1497,1080963975791370294),(1499,132506117865645),(1500,927841586380193809),(1502,8965959893569615552647),(1503,1094492369276207272),(1504,123615100291544634567647238),(1505,16712097945),(1506,255042247670909137507758366745),(1507,8302034751047253639325),(1508,819754099772031030),(1509,927843787484307514),(1510,12550791322),(1511,133606166700245),(1512,569514986882342018429739950214),(1513,15973671119),(1514,8781695141208057569449),(1515,133603213615274),(1517,106114483224721),(1518,927843781712404495),(1519,123155772473377),(1520,73450766914749556885913794),(1521,1040428282691272873),(1522,12550750355),(1523,106114416058422),(1524,10551947455322220896270),(1526,3579078225696647274521),(1527,589326561720691492079577202822),(1528,1103514961828012178),(1529,1661885444017373222),(1530,589329282504743856256118611990),(1532,16174669997),(1533,13825949774),(1534,873796744135131270),(1535,8966135548799832473746),(1536,69521425950599287017750671),(1537,69521425950599287017750662),(1538,15436562534),(1540,71939609680754869359984774),(1541,864774697849143329),(1544,968391031765778567),(1545,589329282504820461436558229638),(1546,869295344940548186),(1548,8523364152535621886146),(1549,134155452711068),(1550,34154552728566677006188566),(1552,1013431426623226016),(1554,71939609680763667063554191),(1555,8523395679932774949014),(1556,8486511180284925698087),(1557,9187564047074940698790),(1558,122059683840142),(1559,14765629613),(1561,1080977173152276544),(1562,1080987069697228864),(1563,113259361722383),(1565,255042247670909129261354000398),(1566,12617969311018801094687),(1567,123158188392481),(1568,131956429406238),(1569,1080987069697146934),(1570,19647073926776208520060942),(1571,67706930240854047609593887),(1572,3209981194294905790478),(1573,131955220553758),(1574,927847080649941007),(1575,8929021365024385925136),(1577,58640023505268317957251218),(1578,837768498281513018),(1580,8781460923787441963176),(1581,8855094756801476567119),(1582,85772108308513),(1583,927843785403801658),(1585,8781523980229606236333),(1586,71937986160098704962682910),(1587,131955220938782),(1588,594247792663451506172773007390),(1589,98967590600734),(1590,16644980909),(1591,131951059656734),(1592,864790096045736000),(1593,824256600088977543),(1594,1085498363892572331),(1595,136355684163757),(1596,4464634536726975152160),(1597,9150512885652569923662),(1598,8781650092015765037195),(1599,69823103782471361639809159),(1600,73451025232216983602512006),(1601,1094505566838505638),(1602,8486466149785069477952),(1603,1094505566905884838),(1604,1080969473349656640),(1605,130853629149353),(1607,599229476834104884326806274201),(1608,121510397894802),(1610,65289410570967669760229511),(1611,130857051840685),(1612,130857051742381),(1613,15168037037),(1615,1013431976378761369),(1616,131955220553818),(1617,1116976276981891161),(1618,534854176644378894203255701640),(1620,106115153797167),(1622,16175136944),(1623,8302034750497766260896),(1624,131956429406352),(1625,1017926778034184330),(1626,16712081601),(1627,12483428368),(1629,7600878270131204579382),(1630,1071980969685639343),(1632,86441406101644783734988825),(1633,6494015114102747308174),(1634,130854434496681),(1635,16174678189),(1636,1013432525933666450),(1638,8781690624410935222407),(1639,788210208870621214),(1640,1071953480082710663),(1641,1004399485672153223),(1642,123709958062113),(1643,932325396946477086),(1644,123709890822174),(1645,13577348635934797389872),(1646,111225640025577860217970735),(1647,1085466478122246174),(1650,1013431976446140561),(1651,1982494),(1652,9150670557825929183400),(1655,1071980969685639307),(1656,10588895016903348969503),(1658,1523742),(1659,238056146214944),(1660,16108036313),(1661,74959009283906837427200087),(1662,12482994206),(1664,1008923974476701785),(1665,1117015867252736089),(1666,16175055023),(1668,1914087023150120998),(1670,1818799),(1671,8302034744449780940953),(1672,98967590600871),(1673,15503081502),(1674,102816485163155),(1675,15503966383),(1676,896308694488260742),(1677,7121262966551994310710),(1679,927841582420713487),(1681,1094498968694833299),(1682,74962256325246109491724454),(1683,1099011914909589718),(1684,8781713152855103619244),(1685,9150675058121249792105),(1686,1116991675178483832),(1687,85772310077578),(1688,819740354534367366),(1689,130302598029450),(1690,12550594707),(1691,1974448),(1692,16175038637),(1693,72846562236835777731756201),(1694,131955221282913),(1695,130304678707373),(1696,1089984369185931377),(1697,124806650757288),(1698,12550815787),(1699,842273747646120104),(1700,16107651184),(1701,106665178693807),(1702,8929246549407895470222),(1703,842269348726972551),(1705,136355684122804),(1708,932356187030143111),(1711,1035941169831927838),(1712,4464580488031405129753),(1714,136904432869548),(1715,810742502202212376),(1716,102816082665619),(1717,98967590625448),(1718,122609975640142),(1719,927840490828922958),(1720,8486430115490425069607),(1722,85765866643483),(1723,10552240204141474078734),(1724,16175087786),(1726,963853886832238615),(1727,1008905284121591904),(1729,963872585039691799),(1732,105559626563617),(1733,477896845173195353846318374943),(1735,9150620988537844391975),(1736,8855504605810728960144),(1737,12322780866295170981919),(1738,100949106358957323512569887),(1739,1396163716931960863),(1740,133603213631661),(1742,7932973744041330139274),(1744,837701418608730139),(1745,15033172027),(1746,2398288416358994722833),(1747,1080969475564880044),(1748,8302012226449093894172),(1750,106114617442449),(1752,837755296490446875),(1753,1099011913835569335),(1754,1094477525533655194),(1755,2351385),(1756,14362820694),(1759,238047958810662),(1760,1071963376492871855),(1762,2373324208112046637570627813646370),(1764,8486466160789045043374),(1766,8781690634856765464745),(1769,4316911943906366947368),(1770,8781582524825738797191),(1771,1071980968678867100),(1772,130855776919722),(1773,132505044361386),(1774,1121520017038639257),(1775,8302034738949739716753),(1777,1094498968627724434),(1779,1071953480082833423),(1781,8855401009271242760281),(1782,589329282504856493531709431974),(1784,83568722632727),(1785,8892335012771267092512),(1786,15237276345301798739990),(1787,16712098012),(1788,932341341542989959),(1789,1802421),(1790,16712097965),(1791,1116995524207419546),(1793,72845935015996678770720913),(1794,1085495067438227601),(1795,422000318004268870413859115859993249964059),(1796,27202970889757340920266758),(1797,9187491980682326179997),(1798,122406174417886809864421391),(1799,292759816382890001),(1802,130855441146029),(1803,132506990534832),(1804,41210956519377665700893663042682232864),(1805,1933493),(1806,122060287959235),(1808,133606166421685),(1809,13873626949019069382708),(1810,1974321),(1811,3579078226246335963158),(1812,1085498367919128745),(1815,1013431976714248337),(1816,8117346603139205333137),(1818,102816216883354),(1819,3209981187697836023822),(1820,6899906541266771706006),(1821,8117409660680814100507),(1822,15906619563),(1823,842273747176202390),(1824,8265145765398272155791),(1826,111230326070596805665177648),(1827,842273747176341672),(1828,14206428078128464511811598),(1829,130304208887976),(1830,8781582520977380917383),(1831,14508844000472858901004305),(1832,648567827518971919),(1833,932341341543014539),(1834,12483739702),(1836,108202661326189092844003375),(1839,1089973926376145069),(1840,8929287105445987958922),(1841,9150548933144977547322),(1842,133603213631627),(1844,16241090590),(1845,8965959893570555281543),(1846,83572548124705),(1847,12987052816778924843040),(1848,9187527987483609186358),(1849,12550815919),(1852,1002758937318736161087940681743),(1853,10551947454772330766350),(1854,1116946039942357079),(1855,1080949682677350433),(1857,8781492448434943303822),(1858,133052987965608),(1859,1094498966211584147),(1860,10551893420373096783894),(1862,8781474434036165386382),(1863,188030850195478),(1865,16644522104),(1866,16241918016),(1867,1818670),(1869,4868332964280764696585928882896943),(1870,129757540114602),(1871,34154552692529633180205070),(1872,132504104468526),(1873,8264843959342521901081),(1874,8855473062466562695215),(1876,122608097271964),(1877,130855642677418),(1878,1089951383434608731),(1880,1855518783758925841),(1881,1008912431886819375),(1882,136126905203972540194504757103782497804303),(1883,8892402566765677649952),(1884,1008912431148367905),(1885,9150593984536695742522),(1886,26296165943672114640052241),(1888,13208765039629923311714),(1889,4169256920475211399182),(1890,6494033124652764766344),(1891,9150666055327894225091),(1892,824257699399278727),(1893,105563317608481),(1894,7084387477404552478753),(1896,73450729886136376067539078),(1897,69521167570066619963170950),(1898,9039899958162292932640),(1900,122059683405963),(1901,16242032718),(1903,7600743172038122463310),(1904,5030631864864080928423537819074694),(1905,134702188167317),(1906,918831641232777354),(1907,85772310036623),(1908,1080949679992332315),(1910,842272097908883612),(1911,1080980472493310064),(1912,133603750527158),(1913,534854175943384603354314457224),(1914,1085498367248285900),(1916,999917878961627271),(1919,85767947296801),(1920,1117025214578360496),(1921,10551947467966604615705),(1922,1008908578696323130),(1923,878307482668359705),(1924,123708011577489),(1925,123158187950113),(1926,1085466478122246234),(1928,131956429406298),(1929,8892339555958145613857),(1930,71939794040102617791955082),(1932,8191322754810601742471),(1933,2029313002488157388822),(1934,65289927079803932852248712),(1936,136355616964808),(1939,131955220553787),(1941,16174669969),(1943,8486322008206566809616),(1945,8965991420967171367046),(1946,1022419930287661190),(1947,1040455773166362759),(1949,842272097640358027),(1950,86441110935733452277014553),(1952,74960522079073560222245021),(1953,8855446074959766757533),(1955,15101255855),(1958,11142761241211866308650),(1961,8855473083357954695207),(1962,72544035498842526474166311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576210 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xece0ac83b3120d 0x132c74a898d0f56 0x224476d89f115d6 0x34da265c78b128e) (w 0x147656a8a5515a2 0xecc0498b311db5 0x1e2c4c689471122 0x1eac234851f09fa)) (q (w 0x2c8c28e4a2f9d2a 0x147c292895313e2 0x3a54517858f08d2 0x1522234c27d10ca) (w 0x2be469585ab0af6 0x22b421986eb0996 0x13f44a9849d07ae 0x1494287829719f2))) (q (q (w 0x76c57f837d0a46 0x2a0c45488650daa 0x14762c6894b08d2 0xdf42878b331389) (w 0x2b2c1b0450f90ca 0x1e2c0ac8907049e 0x16ac4a589471122 0x339c04181d319ce)) (q (w 0x1d0c15185970a1e 0x11a454188a90a3a 0x14746a0894b04fa 0x2bc2287ca831152) (w 0x1afc26587671566 0x143c30e84fd12a6 0x11a6452846910ca 0x16b4148823b1221)))) (q (q (q (w 0xa841d944cb84c2 0x1bba1d9c1a50126 0x1a641d987fd04c2 0x69440b885b116e) (w 0x1884448894b017a 0x14144428ce71db6 0x2de445484fd0f16 0x11a4283886512a6)) (q (w 0x197c061808a8767 0x2bfc7428b1707ce 0xdf403489c30486 0x2de445483b31d2a) (w 0x13f44a985190f16 0x141c44888651296 0x11a4282888519ce 0x22a44638a448187))) (q (q (w 0x11a428382150c36 0x279a1d9c0c30ff2 0x93c287c61b1472 0x197c33e82830a3b) (w 0x24c05e80c31296 0x11a467385071db6 0x15261d98e95131a 0x6940a88c8f0f15)) (q (w 0x66c0ce8767033e 0x454061894b167a 0xecc74a80bd102e 0x3b6c0498505110a) (w 0x15242348ce70a0e 0x1ff4130850e8767 0x11a406180bd0766 0x21946e040bd9296))))) (q (q (q (q (w 0xa5c06940c38b5a 0x21941b08dc102a2 0x6cc4a582610b5a 0x27fa1d9c0bd1136) (w 0x391c1ae881705ae 0x2f444d81b3040a 0x98414882970996 0x1f448882090b5a)) (q (w 0x279a234c94b0766 0x11a455d8c991a9a 0x21941d9807d0996 0x1eac4a582610b5a) (w 0x11a653386be8767 0x1eac0d988910766 0x109c76d80bd1136 0x85405e889b1152))) (q (q (w 0x2fb45e988848767 0x7542d58ce715fe 0x10d421387431db6 0x22a405e889b1122) (w 0x186c522819f042a 0xece1d98e950ff2 0x37046738a670c45 0x16ac44888651296)) (q (w 0x34dc45484271db6 0x2932287c0bd1136 0x226c4488ce708d2 0x3a12234c08b017a) (w 0x163c15a82af0c6a 0x1b1a2a4c94b04c2 0x1c242978ab90452 0x9842d68e9d132a)))) (q (q (q (w 0x1b1e5c08e848c6b 0x165c21a87430566 0x2f942a488a90c6a 0x252c2348261179a) (w 0x143c1d980bd1136 0x226c02b89fa8767 0x11a61d98947017a 0x70e0e281c3189d)) (q (w 0x3a52287c33313cd 0x70c3b3850f1332 0x11a413080c31356 0x2f444d83b3128e) (w 0xccc62940bd9296 0x214c1ae8dc117ca 0x19e2061c2610b5a 0x214c2d68dc10a92))) (q (q (w 0x70e05e860f1296 0x37043fc8c8b05a9 0x17da1d9c2610b5a 0xd7451c8bf10662) (w 0xb52234c26117ca 0x11a430c85971242 0x70c44483b309ea 0x152413080c30162)) (q (w 0x183c42985ad1b82 0x1b1a061c94b017a 0x30c39c82b3055a 0x9842d688531b82) (w 0x30e4a580bd0c1e 0x183c42982971b81 0x70e4a585ad017a 0xece4a585ad1989)))))) (q (q (q (q (q (w 0x20346a380691a2d 0x39b46598c450a5e 0x1f3c6a780a519ce 0x2bfc03e828b00c2) (w 0x16b46e081c30186 0x2f3405e860f10a6 0x9841d98be506ba 0x14bc64c428b9296)) (q (w 0x11a62d68d47044e 0x11a440684a90f45 0xd7414589110412 0x98405e860f0766) (w 0x70c0618aff1296 0x2f941f38c528187 0x214c2d68dc106ba 0x252c0618e9504c2))) (q (q (w 0x3b9a061c0bd0c1e 0xc9c6a341c381ce 0x6844b68103101a 0xa2c4c28afe8517) (w 0x30c04580bd0c1e 0xd844a5824f00fa 0x183c3c081c31562 0xa2e673894b017a)) (q (w 0x22240818ca91019 0xece0cf81d312da 0x2bfc1d983011015 0xd84558824f130a) (w 0x30c04580bd0c1e 0x31b402143b39296 0x252c57c832b064e 0xd6c4a7802b08d3)))) (q (q (q (w 0xd34673828b0766 0x252c03e80bd0c1e 0x2bfc19385928517 0x183c4a589851d0a) (w 0x5f40e143b3817a 0x339c1d98ab10ff2 0xa5c1be819f0602 0x252c03e82d70516)) (q (w 0x22343648adc8517 0x20346a9820f0af6 0x183c6b583270676 0x96c061808b017a) (w 0x76c44444a99296 0xa8c2e5873913d6 0x20344478893162a 0x12a419081eb066a))) (q (q (w 0x197c469867d050e 0x67c48381990cba 0x30c04580bd0c1e 0x2bfc1af8151049e) (w 0x252c1ae825b130a 0x22244a687808953 0xb3c0d681a10172 0x90c0f58307120e)) (q (w 0x12a41be880b052e 0x30c04580bd0c1e 0xd7c0a8824f00fa 0xd7412d898515fe) (w 0x2f430787a31296 0x2ac4742428b8516 0x6ac58a42cf9296 0x1aac54d888c8a1f))))) (q (q (q (q (w 0x20347618a87041e 0x36244ac88888a93 0x101457f8549033e 0x22c67380af0a1e) (w 0xa2c74a807d0186 0x223c05e860f101a 0xb3c121824b195a 0x38c05e860f01ce)) (q (w 0xbd4004800f01d6 0x223a075c2d70602 0x9ac66e42cf995a 0x19bc33b821704a6) (w 0x66414180550c62 0x40407f88b711c2 0x23344d986990e02 0x223c150891b1d86))) (q (q (w 0x90c1258893195a 0x1f344288233065e 0x2d0a02ac1ab061a 0x181c30481fd004a) (w 0x187430c80610386 0xd2c12d859706c2 0xd3457f80551d0a 0x22c05e860f10a6)) (q (w 0xa2c74a807d0186 0x3ac4a582eb0602 0x31b474240ff99ce 0x3ac07f8331065a) (w 0x2a6404540eb8602 0x252c075807d0186 0xa8467380eb1a8a 0x30c045828b1d2a)))) (q (q (q (w 0x1c1c0c840ff9296 0x1ce444480f509fa 0x6ac0d78d8915fe 0x252c07f819f0e1e) (w 0x3a5405e860f10a6 0x53a080cce70516 0x131c2fb802b08de 0x16546ee87cf008a)) (q (w 0x187430d898b0e4a 0x1ce444484fd0ff2 0x6ac0d78d8915fe 0x214c4a5819f0e1e) (w 0xa2c74a80bd0c1e 0x241a10bcce701d6 0xd7c1ae8151049e 0x3ac03e894b05eb))) (q (q (w 0x3fa2a4c2a119ce 0xbd207fc101042e 0x22c4a58d37052e 0x339c075807d0186) (w 0x2f430780ff111e 0x222427e82148203 0x223c080870f1b12 0xa2c05e860f01fe)) (q (w 0x4060b4818681ff 0xc2c0808eff05e9 0x2e478680bb16f6 0x252c2c78e17052e) (w 0x1f404580bd0c1e 0x339c075828b1d2a 0x2400780af014e 0xbd2075c0c301fe))))))) (q (q (q (q (q (q (w 0x152444741018542 0x3a5405e860f01d6 0x3ae061808b0516 0x362457f89511111) (w 0x2bc075819f0356 0x339c07f8009001e 0x30c05e860f10a6 0x186a075c28b1d2a)) (q (w 0xc8c39240ff89f2 0x178463c4217865a 0x85476a8b7a8517 0x172c2e787de85eb) (w 0x173c4b88b288a93 0x164e48d8a0d0d32 0x11a22e5cd33017d 0x11a61ae8af90632))) (q (q (w 0x173e0d68ca314f5 0x1e042a481a11891 0x1e427e887b0126 0x139c2e788891312) (w 0xcd430d81511126 0x183c0f5830913c2 0x17de08186210116 0xdb46b08d6d10f5)) (q (w 0x1b244468551041e 0x224c538888f0af6 0xcec121819f195a 0x17dc742880b0496) (w 0x22c05e860f0206 0x261457f8ce70186 0x30522fbc94b04b6 0x15445204635864e)))) (q (q (q (w 0x15244b387288cdf 0x22344968af30956 0x22c20f83a10cde 0x203408180eb0186) (w 0x183c447889319ce 0xb5c1d94549817a 0x152476d80930952 0x29c42be857b0aee)) (q (w 0xcec121819f195a 0x22c742880b0496 0x261457f8ce70186 0x96c31a880d0bee) (w 0xece05e860f1296 0x271429283df0b95 0x2224254895309fa 0x139c76d85cf0126))) (q (q (w 0x15dc30d81510a92 0x278419a857d0af6 0xc040f58e1b0612 0x203408185f70766) (w 0x214c4c28aff0c6a 0x30c04580bd0c1e 0x96c1328ce701d6 0xece4a584691296)) (q (w 0x279c5f88b7b0599 0x2222166c35d17ca 0x11a63878d8909fa 0x369c4e781eb1e19) (w 0xb3412d80bd0c1e 0xb364a580c30766 0x172435b805907d1 0x8e0118d930846))))) (q (q (q (q (w 0xc4a02cc50700ad 0x83c18943e98206 0x12645d880568847 0x3f435584a98986) (w 0x339c1f48aff0846 0x2034061808b041e 0x2bfa1f4c0bd0c1e 0x3f435581030952)) (q (w 0x183c4068ce70186 0x30b476d44a9817a 0x222402b8d891d12 0x30c04580bd0c1e) (w 0x26041d98ce701d6 0x152625483e90d22 0x1c922e4c1af1401 0x1b5450e8337067e))) (q (q (w 0x14bc429894b0a92 0x12a42e487390a6e 0x3a541f486911302 0x30c0458ce70766) (w 0x385a2a4c0bd0c1e 0x3a244478edb0b1e 0x152457f81ab0c76 0xfa434889810952)) (q (w 0xb341d98e9519ce 0x2034061808b041e 0x291a1f4c0bd0c1e 0x3a54061808b1236) (w 0x12a605e860f0766 0x34dc2c68cdd111d 0x1a6425484690c3a 0xc4c347895d137e)))) (q (q (q (w 0x30c045820f059a 0x183c40683b31d2a 0x141436a44a9817a 0x6bc6c487391112) (w 0x256c4e4454990a6 0xb3a2e4c29f0106 0x3ad2167c54f0aa2 0x3b0c25784ad07ee)) (q (w 0x34dc4478b0f0c72 0x21444458bb11112 0x152410780fd0f9a 0x12a4355810315fe) (w 0x30c04583e91126 0x20341d98e9519ce 0xfa616680bd0c1e 0x2bfc43d86ab0b25))) (q (q (w 0x3b6c20e80571ada 0x3ac061808b084e 0x16a44068e9519ce 0x362428683e9111a) (w 0x12b605e860f0766 0x3ac76d80790839 0x254c28e896c895f 0x31428280470d56)) (q (w 0x1ce457f81d70daa 0x12bc049842b188a 0x339c07588531296 0xa842da85a9059a) (w 0x30c04583b31d2a 0x222440683e9111a 0x75e05e860f095a 0x1ce41f4c6670c39)))))) (q (q (q (q (q (w 0x6ac0d7846915fe 0x3ac429819f0e1e 0xb341d98e9519ce 0x2f430784ad1112) (w 0x2f43078a4703ae 0xb3469b41d7859a 0x12be2d58a8a895b 0x233228ece5f0e49)) (q (w 0x26c435586f30a92 0xa840eb83a10952 0x22c107863b15fe 0x12b44478ce70186) (w 0x183c40683b31d2a 0xcfc28e44a9817a 0x18ec57f894b066e 0x339c061808b041e))) (q (q (w 0xecc74a84ad111e 0x22342548893101a 0x8a254c0bd0c1e 0xa841bc86990d72) (w 0x1aac4b28afa8047 0x8c76d83b9125a 0xde434c895d12e2 0x203467387cd10a2)) (q (w 0x223c15081d70742 0x3a5405e860f095a 0x14dc061808b0766 0xfa444440238952) (w 0x36242348aff0e72 0x67c38781ab035e 0x3a5467380eb10a6 0x2f430782cd0766)))) (q (q (q (w 0x75e19880238046 0x183c0eb8c6d042d 0x29720ebc023017a 0x165c3fc8e6107f2) (w 0x14bc02a8d4704b6 0x109c44489890b52 0x26cc082887b069a 0x6ac15080930202)) (q (w 0x30c04583b31d2a 0x75c57f8ce71296 0x85e01180bd0c1e 0x262428285a908c1) (w 0x85c00384271112 0x26cc07e810510f6 0x1014049810105d6 0x252c01180bd0c1e))) (q (q (w 0x339c0eb8aff0356 0x22c1d98e950542 0x78472841018186 0x10c12180550492) (w 0xfbc52e8b310b2e 0x2f4307834d04ca 0x8c07580c30116 0x339c0eb8aff1296)) (q (w 0x1f3a02ac3b31d2a 0x884544824918fe 0x5f401f80be83c3 0x3aa40c187cf1686) (w 0x10c1b08be50ff2 0x2f4307885303c2 0x8c35f805501d6 0xcbc449403f9296))))) (q (q (q (q (w 0x223464b8b0f0086 0x30c045803f0a5e 0xecc74a8ce70356 0x35b443d84a70b56) (w 0x3b6c59888890d7e 0x183c4a580230202 0xfe0eb8aff017a 0x10e19783251c71)) (q (w 0x7840a889e11c71 0x2c3c21b888d032e 0x10e0d580431126 0x96c01f8e511365) (w 0x21ec08284a70086 0x1afc5988d6d1112 0x8c07580bd0c1e 0x75c57f81ab1296))) (q (q (w 0xecc74a82a119ce 0x3b6c02a80c30116 0x5d453240238202 0x1a840648e090dbe) (w 0x129c15083790d4e 0x2cc444480fd069a 0x23c044860f0356 0x10c4216843c807f)) (q (w 0x224047803f14ee 0x3f43e688511116 0x6ac5988889094e 0x3f443d89b30c1e) (w 0x3b6c35f80231ada 0x2f430782a10202 0x6ac4a580c30116 0x3a5467381d715fe)))) (q (q (q (w 0x295474240238766 0x6ac53284e70ff2 0x3a5467381d715fe 0x183c011888f0766) (w 0x1a4392403f817a 0x2cc4021ca551a6e 0x2a0c70d803f1112 0x8c447858f1296)) (q (w 0x22dc36d80bd0c1e 0x75c57f81ab0336 0xfe1d98e9519ce 0x3b6c70b8e1b1e19) (w 0x22c04180930e72 0x223c2c78ce70186 0x15605e860f0046 0x2a0c2848e1b0085))) (q (q (w 0x8c447858f1296 0xfa011c0bd0c1e 0x154011887b020a 0x2f430781d715fe) (w 0x754063402399ce 0x45425a8b8e807f 0x1562d68cbc8087 0x25ba05ec2ed0045)) (q (w 0x22bc7a640c3874e 0xe9c0d683a88193 0x225c0d6876281d7 0x6ac41741018f4e) (w 0x3b2c3af87a502eb 0x225c5f687628307 0x75e44687a71102 0x30aa0f0c4f9185d)))))))) (q (q (q (q (q (q (q (w 0x37ac44c42178b46 0xbae04987a6859b 0xea63d389730e7d 0x20421d9c9f706c1) (w 0x8dc08943e9886a 0x26d211bc3270642 0xc9c1908d7f1952 0x8de05e82371642)) (q (w 0x10b63108bd3004d 0x10b46818eb90515 0x139c70d8a1b0652 0x2342145c6190c3a) (w 0x316415c82b707d2 0xe2c2c543e98c42 0xc841f44431871e 0xa2e1458597064e))) (q (q (w 0x22ac14888b10cb5 0xaac310859b04e6 0x41454843e98516 0x1b8c48687ad1126) (w 0x67c11b88310a2a 0x221c27387690d02 0x286c2168d030516 0xfa430e82050c32)) (q (w 0x65c3d643298652 0xc9c1908d2c87d3 0x1abc19583290516 0x8dc357428b846e) (w 0xca6145808b1952 0xa2e1458eb30115 0x3a0a21ec9d51095 0x214045872b0b62)))) (q (q (q (w 0x35aa230c07d0126 0x11ea234c23d13c2 0x12b625384a98212 0x107e1c4838b083d) (w 0x2edc25ac32b0865 0x14741938d6e8a3b 0x12d419485070642 0x14be1908d6e8a3b)) (q (w 0x141c28e82bf058a 0xa2a28ec4b50652 0xa2e25a851d00f2 0x12d614582371a19) (w 0x188c65485ab10dd 0x12d4045828b046e 0x12d403c8432896b 0x147665a84b58656))) (q (q (w 0x141c29745378866 0x8da297c28b046e 0x8de29b828b07e6 0x14bc15f8c75157d) (w 0x8dc25a8621064e 0x8de28e84330516 0xa2e01a803314a1 0x29fa1f9c02d1779)) (q (w 0x12d60f881f5071a 0x3b4228ecabf1a6a 0x2c6c5a285ad0a86 0xbb40048d35063e) (w 0x2e046cc8d428a5f 0xc7c11e86230afe 0x8f4735453785da 0xbb42ed8309063e))))) (q (q (q (q (w 0x150c73281ee8a87 0xe3418f86230a5e 0x7be176853714fe 0x2afc176857f0fb1) (w 0xd2c2bf8b5e8a6f 0x147409485368a87 0x7be31181ef1cca 0x23a229bc20513cd)) (q (w 0x399428e4549894a 0x179415382388a3b 0x4e413682ff08be 0x1952136c37506f2) (w 0x740b987b7103a 0x4ec09c835300a2 0x194c1ba819b12f6 0x11e436986a3121a))) (q (q (w 0x5ce08281ab14ee 0x1cba2c9c91b0115 0xa43bb87990346 0x172e2f385d88053) (w 0x5d22e7c5a9190d 0x10b46934175826a 0x17de0d08cc08bcb 0x333231ac0091da5)) (q (w 0x16c45ea46558b5e 0x199e70e8ba88cb7 0x3c62117c009045d 0x16841ff46798732) (w 0x17260d785c887ff 0x2aea353cba30f5d 0x14146574207840e 0x1b1e0d288e68d6f)))) (q (q (q (w 0x2fb211cc5330471 0x141c6164533835a 0x1c1e0e4887e8e03 0x2cfa080c10103ad) (w 0x16b414841d7804e 0x17e4077470984c2 0x17e62d08ef481df 0x17fa1cac39509c9)) (q (w 0x2a272c4791ba6 0x86a394c3390666 0x188a10dc5b3014a 0x32c34447678afe) (w 0x4e418882fd08be 0x194c25581090bfe 0x25c438586d30d26 0x1e2e59684788d13))) (q (q (w 0x83c3d5c5511ac1 0x1f662528c788f5f 0x8e23fec4ab02e5 0x17fc1ba83d505f2) (w 0xa8446986990bfa 0x197445b81e70532 0x3a241b689b31892 0x1f7211cc1150126)) (q (w 0x2bec1b580510042 0xdd45c78acf1b2e 0xa66351890d0d26 0xdd41bc82f90469) (w 0x3c6c56788b70d32 0x379a11ac11512aa 0x16cc5e9436b852e 0xccc0e5880a87ab)))))) (q (q (q (q (q (w 0xca61948432902f 0x1872417c69b19d1 0x219621983290a32 0xca42828327177d) (w 0x8c43285970866 0x21fe45e88658642 0xc846a1868d1741 0x21fc750827d064e)) (q (w 0x441bd487f90ca 0x220655f802286f7 0x221643283211016 0x21941938bdb177d) (w 0x3682193c3290a0a 0x10ac6a443299aea 0x8dc442887f10cb 0xc9a11bc885196e))) (q (q (w 0x10cc01182370642 0x3b3441342378656 0x3174751875e8643 0x18742c78c40864f) (w 0xcae2828509085a 0x10ce65989f90995 0x16442e08ae90b79 0x62c0db487f87f6)) (q (w 0x40c4064885833e 0xecc210489b8eba 0x72c34043b38c42 0x67c4f28eca8843) (w 0x91c4d78b8a914b 0x2b7a454c21d0cb6 0x14d42a348ad8c42 0x10cc60945358aba)))) (q (q (q (w 0x325c456837b073e 0xbb45ae85090c42 0xed452d84968abb 0x188430d839f0baa) (w 0xe2408348b1885a 0x14142ae8393071a 0xbc4176812b16ba 0x5043028496820f)) (q (w 0x18841c683891746 0x1574456839e8abb 0x188409581070ee2 0x41e17882ed16ba) (w 0x29d40f1c04b03c5 0x24ac2478f3b1dc6 0x15c5d18545067a 0x130c31087710a0a))) (q (q (w 0x17643038ae10262 0x26e40f1448f820e 0x24ac1b78f3b14ea 0x4c4247838d0916) (w 0x188457087710986 0x1414083805716ba 0x187413b8c6283c7 0x15c21686210026)) (q (w 0x2412245c1310a0a 0x24ac1c983891a72 0x10b431081310916 0x15c45481e3020e) (w 0x41e2828621020e 0x78e32d824717c5 0x1e0c5928b2702e9 0x1d7c0818f031d12))))) (q (q (q (q (w 0x1d7c08189770f4a 0x1e94444886f101e 0xb5c4bb8e8882eb 0x63a245c103035a) (w 0x30dc3be815100e6 0x26044998f03032e 0x122c43684c90d22 0x82421685090206)) (q (w 0x122e0d686210a9a 0x19f4143824f10ed 0x38ec3b9448f8cbe 0x11842478be90332) (w 0x6b42458809101a 0x824176842d0a12 0xd82230c6210a9a 0x9c4592848b971a))) (q (q (w 0x67c0cc44c980e6 0x13240c7819102a2 0x31745f48746831f 0x1d64049848f031e) (w 0x1c21684610eba 0x5d41788b5d01f2 0x153410482230262 0x15c0458621077e)) (q (w 0xb5c17681071e6e 0x41e12e85090a0a 0x21da0bacd3f0c39 0xd7c31089f704b6) (w 0x15142a682411a22 0x188408385df0912 0x59441041078a12 0xd2a0c7c79f10da)))) (q (q (q (w 0x118611b897d00ae 0x153412087f91a21 0x18842ef84890a8a 0xc5c2a64241885a) (w 0x904244844d05e6 0x22c218bc621020e 0x167c692831d1d8e 0x187410086210b36)) (q (w 0x4c218ec42d0bce 0x9045ae831d0d92 0x4c218ec3170bb2 0x151c1cf824b185e) (w 0x2d74216862116c6 0x904083831d1de2 0x13265a58acc891f 0x80410e826710ed))) (q (q (w 0x4c461788b08a8b 0x179c24784c90a8a 0x17645ae842d0a12 0x2ffc071800f1de2) (w 0x9040838317063a 0x9062138d48820f 0x66218bc2570461 0x177a18ecd771b62)) (q (w 0x5ba247c44d05e2 0x3c05444c980c2 0x37469145458012 0x5643b940dd81f2) (w 0x227446185fc81f3 0xf0c423454d9132 0x1e9c5cb87ac8787 0x1abc2848d3c8abb))))))) (q (q (q (q (q (q (w 0x21fc2fc459f8a0a 0x181631085090b3e 0x2b023b8c42d1bed 0x92c124887787c6) (w 0xe345ae842d0c3a 0x9941d944898912 0x14140608cb090ff 0xbc1cf84030a12)) (q (w 0x170c43f892b076e 0x14245ae86210712 0x2c52060c6050bbe 0x21bc407875f024a) (w 0x345ae88768807 0x1984543486f8182 0x1f1c3da8985024a 0x21bc09587d30d5a))) (q (q (w 0xb5c24785090a0a 0x3f43028a7f0bbe 0x4aa092c0c1092e 0x494003866d00ae) (w 0x92430e80c1092e 0x1414121823d0496 0x29fc100848f085a 0x10ca060c6050912)) (q (w 0x49630285090c42 0xd12244cc690f59 0x381c0cc434580ae 0x18f44868693084e) (w 0x17fc63c8715123a 0x1da40818396892f 0x100c24b8819114e 0x1f405581cf0656)))) (q (q (q (w 0x27940cf823d006e 0xecc1278aa9068a 0x12742848621137a 0x178416b8485090e) (w 0x41c3028a7f0bb2 0xe4c23f85df0116 0x49402b84d707be 0x304282877116ba)) (q (w 0x1a641bc8c34820f 0xa0c16188e1110a 0xd6c01b807d0156 0x15c1d9824f1552) (w 0x2e7411d82970116 0xe4c1cc83df020e 0x49402b80dd09ae 0x11fc24384850bbe))) (q (q (w 0x2d7421685050182 0xde3b886050a12 0xdea060c7f90261 0x181401b80c102ea) (w 0xfc201bc42d0a12 0x9e402e858707fa 0x376405835c8183 0xdc6a1842d0ff1)) (q (w 0x49646f8f1c820f 0x38a20bac2431321 0xad431089fd0af6 0x41e52a810684f3) (w 0x21d443c8c7b161d 0x24c43a432b90e6 0x41c2cf43458f52 0x18742e98aa2820f))))) (q (q (q (q (w 0xdc21681070c36 0x41e0ea8dac806f 0xda1efc11f01d9 0x4c201bc42d163e) (w 0xff64ab837d0486 0x100e2c18e4b0b15 0x149c2c183f9025d 0x1e9a216c5250c42)) (q (w 0x2c0a23fc813022a 0x306c2338463150a 0x5045418b4312a6 0x350a231c0230bce) (w 0x12162e5893f0602 0x42429d89a508f9 0x9c5fd8db9074e 0x14a42ba85790ade))) (q (q (w 0xcdc5b48e5511d6 0x30142a78a83064a 0x121421c84630abe 0x29a414d80230b2e) (w 0xcfc14d44879342 0x179c2434497866e 0x121e0118af50b2e 0x1b3c47d8e591d2d)) (q (w 0x2fec08483a708f6 0x15e46b284151caa 0x36e454b85290aea 0x121c24e83d7097e) (w 0x165c602849711d6 0x8c2f38af515ba 0x17921cdc4630736 0x8c1cd85e70a5a)))) (q (q (q (w 0x14cc5e188ea87af 0x2cc4412882719ea 0xf5c41583a71042 0x8c1cd80371b72) (w 0x14cc19b88ea87af 0x36e4598882719ea 0x2094011839b006e 0x118e5a18c1a882b)) (q (w 0x8c2f38727104d 0x14ea20ac41517f6 0x206c0db82990de6 0xcd43ba8e550a9e) (w 0x13f467a83251342 0x171c19b84150a2e 0x14a440e80371b72 0x179c2f2852d1056))) (q (q (w 0x33d214cc0230736 0xdc6dc88eb0a66 0x118a20ac0230736 0x145c413841509a2) (w 0xa6414d8a6908ce 0x179c40f88251bfa 0xa661eb80230736 0x302c4eb8a030f45)) (q (w 0x322c19d808b1272 0x14b414c86130c42 0x2bd42bd8e5511d6 0x8c1cd85e70bca) (w 0x302c3668b2887af 0x2efc24283350872 0x23ac6b28e5507ae 0x36e42738dfd1786)))))) (q (q (q (q (q (w 0xa643098889006e 0x179c1cd85e5093a 0x5cc3d143d78046 0x10e44758939094e) (w 0x238c2428bc3066a 0xf5c5348af50b2e 0x184c01b8db91112 0x8c1cd85e70532)) (q (w 0x17dc19e88ea82e7 0x1bcc351890d0d0e 0x1e041d3854f0a76 0x13f45fd8cf51342) (w 0x30140b985070a2e 0x184c01b8db90a5a 0x179c2f285290532 0x24fa0b9c0230736))) (q (q (w 0xc8214cc0e901ce 0x24e447581c51b46 0x8c0b98df6838b 0x30f465d847e82e7) (w 0x11dc6af847908ee 0x21cc66d88788643 0x5cc749439b884e 0x336c2aa8ad887af)) (q (w 0x200c59d866e882b 0x211c420884315ce 0xab41598c6a88c7 0x11de174802288cf) (w 0x248c6a58b8108cd 0x12161a6879d04fa 0x2c2471784cd1721 0x1ada243c5071196)))) (q (q (q (w 0xda437044979616 0x3400980170f3a 0x12fe0da895106d3 0x12fc050886b1611) (w 0x12fe27e85070b66 0x24e2266c2b31171 0x31c419b856d03ae 0x15b2268c1b7099a)) (q (w 0x26469983e315ea 0x182c06280c7078e 0x21142688201055a 0x131c02386b70c1e) (w 0x6dc387883512a6 0x13e427e81a51b5a 0x181c2b644d1897e 0x26469983e30c32))) (q (q (w 0x182c06280c7078e 0x13f44a980470d6e 0x266156820109f2 0xf1c003802509d9) (w 0x1a9419b856d07c6 0x36a404c8047099a 0x13f43bd86b712a6 0x36b40db409989f2)) (q (w 0x12fc27e84d10132 0x2642428cf48133 0x20440d186a48133 0x1a0419c833318d6) (w 0x13f404c81b50052 0xe9c08a8a408133 0x1e240d187a8890b 0x154424244bf8856))))) (q (q (q (q (w 0x1cac39f87410e8a 0x149403c84bf0e46 0x308408c8029046e 0xa404584c7067a) (w 0x13e427e81b506d2 0x2bd401140998132 0x1e8a25fc27706d3 0x8a0abc80d02ae)) (q (w 0x7644ab44c7804e 0x1346174871a899b 0x38fc63b84bf0b39 0x3f435581511636) (w 0x188418e819b0332 0x14143d184f509fa 0x1c3c5ab44d790a6 0x22dc34c8d371076))) (q (q (w 0x214215888f09ae 0x1c3c283886d0f46 0x166c1bb44ed89fa 0x2d5c2e080c5018e) (w 0x188426b88b70d32 0x1c3c41d851909f2 0x13b439c804709fa 0x20ea1bbc85312a6)) (q (w 0x37fa26bc70f06f2 0x1aac0a88e3f0662 0xc740cd819901fa 0x7f46b486868aab) (w 0x1fcc02d860b00f6 0xa5c15080c5018e 0x155445b869909ae 0x13e42828377111e)))) (q (q (q (w 0x1c3c41d87a30a32 0x13b439c804709fa 0x39521bbc85312a6 0x134416b82e5061e) (w 0x257401185ef0bba 0x113c14a86990412 0x1c94007805f09ae 0x9d477282970566)) (q (w 0x24c05f80c50fe6 0x1ce4023837700fa 0x21b4429895309da 0x141428386210f46) (w 0x146427c84f509fa 0xdde183814e80bf 0x278a268c4fd119d 0x156426bc4d1034a))) (q (q (w 0x3f467e88b709fa 0x314772800f1de6 0x13d427e807d017e 0x17c28b851909f2) (w 0x33d426b831c89db 0x22dc02f84fd09da 0x2a5c30a812e89af 0x153c097c53b0a52)) (q (w 0x75c4208ae709db 0x13f428386210ed6 0x145c28c84f909ea 0x8c41a89530a0a) (w 0x9d412180148aab 0x2fc06283771de6 0x2fa40cb807d01fa 0x4ba2afc159034a))))))))) (q (q (q (q (q (q (q (q (w 0x75c3c3854f074e 0x1dec3be89530ed6 0x141c31080230abe 0x13e427a84fd0a0a) (w 0x22dc02f85170a32 0x4be45a84d70aaa 0x1554097855f0efd 0x146427a84fd0a0a)) (q (w 0x22d445b805f0a2e 0x13b43d3412f89ae 0x18843b581d71abe 0x146427c84f509fa) (w 0x14143d0879d0a2e 0x8c45a850719b2 0x2732097c4d7025e 0x9c457a81d7957e))) (q (q (w 0x31c02d807b1a66 0x9bc0eb44d7818a 0x90c77641d7897e 0x13b669a87d484df) (w 0x75c137837705d2 0x13e427e802309ae 0x135e67a85170a32 0x1ec69982710b0d)) (q (w 0x141c310805b1572 0x53202dc4f909fa 0x5640ad877513c2 0xd720a6c24302a2) (w 0x32920adc3610386 0xab405741c38e32 0x3bcc3528009001e 0x56c467427186ee)))) (q (q (q (w 0xd7c45d45558e7a 0x1554191830112f2 0x9c612182710056 0x3942aac5dd0045) (w 0xc04184802b0266 0x146428283770646 0x19455c455f8a2e 0x19c46388e150adf)) (q (w 0xa5c12182710abe 0x141c310805b018e 0x146427a84fd0a0a 0x4bc34c805f0a2e) (w 0xc8c099405b89ae 0x1c00780111de6 0x31412182751dca 0x13f4282805b017e))) (q (q (w 0x145c28c84f909ea 0x1542fc82d080b7 0x6404286c7103e 0x5c1c588351096) (w 0xa5c1c7800d0026 0x22dc34c8670825f 0x75c26582d484e3 0x183c3a182d1196e)) (q (w 0xa414b8b19010a 0x1e402d805f09fa 0xb4602d80791462 0x153c4208ae70a75) (w 0x1b5c376876b0a52 0x39ec32e8b790bf2 0x141c3978837010a 0xb564a984f90a0a))))) (q (q (q (q (w 0xddc07e8271032d 0x22c15a82af040e 0xb4416a8b19186e 0x13e42838159025e) (w 0xa402f85170a32 0x188402d829709fa 0x9bc07e837684e3 0x8c26886b503ae)) (q (w 0xa428b8519116e 0x141c3be805b0e42 0x9c43bb8b7709fa 0x16c14b84fd0052) (w 0x31ac2fa834283af 0x13b412183010632 0x3bcc39e8be484df 0x33d4121826f06ee))) (q (q (w 0x146427a84fd03ae 0x26dc1af41d78a2e 0x9be0a783771372 0xc44045895d1d61) (w 0xc64099879519a2 0x3f469a84ed05ae 0xa43cc862104de 0x13d42828cf50e46)) (q (w 0x13f402d85170a32 0x95c688427183ae 0x18841498291047a 0x93c2c342d1860e) (w 0x141c31085c10192 0x32430a85548193 0x30dc18e865f0cfa 0x32627e80290a0e)))) (q (q (q (w 0x2ae406482d10115 0xc1c07d80df001e 0x32627a84fd0a0e 0x1dcc40187911001) (w 0x37e104831b1b2e 0x28aa07dce0f0721 0x1ddc397883705aa 0x22c07d82d1906a)) (q (w 0x18dc34c80df0526 0x3f42e8865d116e 0x36e40e180c9029e 0x13d428285070c42) (w 0xa402f85170a32 0x9c40eb84fd00b6 0x141c27e82d08193 0x7ac1258eec81bf))) (q (q (w 0x28942e085c30b36 0x22c014862106f2 0x8c58d877281f7 0x6643bf811502a2) (w 0x1a6445b8be90336 0x22c61b80df01f6 0x13f401485050a0e 0x9bc697846881bf)) (q (w 0xa4c148825504be 0x75c13880c901be 0x145c28c84f50c42 0x32627e805b00be) (w 0x3ee191832d06f5 0xc6c07d8e15051d 0xac09980a900c6 0x2ac2a2856f1de6)))))) (q (q (q (q (q (w 0x141c310805b0192 0x146427a84fd0a0a 0x10ac546405b8a2e 0x20d44a940a98e5a) (w 0x13f43bd89528193 0x70e40f895281f7 0x70c1f080470151 0x2a602d85071042)) (q (w 0x18842e1812f12a5 0x3ec66c84f90a0e 0x17c30980a8825f 0x2dfc33183428153) (w 0x5b41b08ead096a 0x254c1c78013002e 0x13f42828045007a 0x17c02d80a909ea))) (q (q (w 0x4bc2158eee8387 0x212c0258019049a 0x141c0068013002e 0x70c4a984f909ea) (w 0x7f4776412f80b6 0x2b4406f41c383fe 0x17c7768d6917ca 0x12402081c3008e)) (q (w 0x16c054812f0726 0x127c2aa40df89fa 0x37c173835f0612 0x2a427e85050386) (w 0x4bc02080490726 0xc043ea40df80b6 0x3bb41988a108387 0x2a409784fd0092)))) (q (q (q (w 0xd0a0a1c05b0286 0x9640a185371342 0x50e00781c31dda 0x2a428b84fd01be) (w 0x16c09783e10092 0x145c27e814281bf 0x4bc1f080490152 0x1774734414380b6)) (q (w 0xb9c4f08309093e 0x17c5f2825b18d6 0x1ab428280490152 0x4bc02080df0286) (w 0x1a46a4404980b6 0xdec03c837d0856 0xce419985070dae 0x3bca02dc0490a32))) (q (q (w 0x8dc00a87290266 0x18644cd8a1a80bf 0x2a61be880b04ee 0xcf402f88bd0ada) (w 0x13f4282805b07c2 0xce4199851709ea 0x16e4a985190092 0x312439682d701b9)) (q (w 0x1ce43958c370c26 0x17c3408bdb0116 0x1cfa02fc23706e2 0x8b42a5836d041e) (w 0x204408a86810116 0x1041ed87350e56 0x16c02f83e1008e 0x13d427e85070c42))))) (q (q (q (q (w 0x8dc1b883330a2e 0x146402483390a0a 0x35d46d8404192a6 0xe2c19c840280b7) (w 0xccc3108041071e 0x141c1bd40418092 0x17e02483330672 0x22f404c833d0151)) (q (w 0x1464020805f17b6 0x31ba020c0490666 0xce46358bdb117a 0x12419980410f3e) (w 0x2792020c5190a0e 0x8dc102837d097e 0x17e19d89e48093 0x33f204cc23718d6))) (q (q (w 0xc0418480230e36 0x2c7204cc7a30132 0x23ac3ba8e630342 0x177438d84390c26) (w 0x2641b8814d0046 0xdf427e80410092 0x146419a83090602 0x1562054c2370a0a)) (q (w 0x177438d843915b6 0x173206ec23706e2 0x55c412835f02a2 0x1d740d080dd1122) (w 0x2a43c0880d1126 0xdc419a83010612 0x12404c823705ee 0x141427e85190082)))) (q (q (q (w 0x8dc02f8bbe8133 0x146402080490132 0x1e9a024c0230a0a 0x5d43b5808b18d2) (w 0x12ac27c84f5153e 0x1e7419787ad19ea 0x1040db87490f32 0x13f402485050f42)) (q (w 0x12ac344847a80bf 0x1e5417b87490f42 0x2a62b589a08133 0xd343b58d5f0131) (w 0x2a43d6805f19ea 0x10402481b70a2e 0x1e843ce85c709fa 0x17e66c85070a0a))) (q (q (w 0x96c03480c104f5 0x141c31085971562 0x8c02f8bbf19ea 0x2bd41a5405f8a0a) (w 0x2efc02080490b2e 0x29a2034c5050046 0x39452840998bce 0x2a66d98221089e)) (q (w 0x13b43ea852d045d 0x13f42838615085a 0x8c0ba85170a32 0x2a46e440c180d2) (w 0x14140ba80c11b66 0x2a6034802309ea 0x113c2bd8c8b0f85 0x2a5c2ee86190ed6))))))) (q (q (q (q (q (q (w 0x13d428286210282 0xf8a060c0690046 0x90c1258cd3078e 0x37610c831f0492) (w 0x23ac60284ab1789 0x37404580df87ae 0x10b447f852d12a6 0x2a46dc80c10c2a)) (q (w 0x6dc28c85070c42 0x141427e80410092 0x1e428b802300be 0x36e2054c06914aa) (w 0x8844d740c181be 0x1a401186210ed6 0x12ac08280c281bb 0x3741eb88eb180a))) (q (q (w 0x2a41768db900b6 0x10402481b70a0a 0x1e4011805f09fa 0x1392054c06914aa) (w 0xde44aa84ab054a 0x39541eb88eb0c26 0x25ac34c86871272 0x197445b8d4911a6)) (q (w 0x13f40db805b0ab2 0xdc452a823300be 0x2a4024804105ee 0x9b2061c0690a0a) (w 0xe9c64283a30fae 0x7e451f896f0c06 0x37638986a10956 0x22ac06fc5b70b25)))) (q (q (q (w 0xdc406e8869108e 0x37c3b2412f8d42 0x3b1a06fc7570ea6 0x264310876b0a5a) (w 0x1a452a85170046 0x65c6db812e8287 0x22c48d8462825f 0x4bc0a88ee9179a)) (q (w 0x37e1b886a101be 0x3a240a88bcd0115 0x50c06f8981032e 0x1e405482f70186) (w 0x17c034809914aa 0x141428380230b8e 0x10402481b70a2e 0x1f24011405f89fa))) (q (q (w 0x8c2f786c280d3 0x372054c05f0a0a 0x26041eb88eb0c9e 0x33d402d85590cba) (w 0x30e6dc81b705ee 0xf5c47584ab1639 0x177421c8cf500b6 0x17bc6dc81b705ca)) (q (w 0x3740618bfa81bb 0x17bc0a0876b0b8e 0x10427e85050a0e 0x8c054805f0092) (w 0x1e3446288308083 0x186c6fb85e1147e 0x234c0208375135a 0x29f445b86990cba))))) (q (q (q (q (w 0x6dc02d85051b72 0x17e2e380228093 0x12647589390092 0x4da054c981019d) (w 0x30e310807d0126 0x261c3bd81a51069 0x5ec6a440cf8052 0x16540208079130e)) (q (w 0x10430e804911aa 0x392c13b80c28093 0x163c02440c3977e 0x12667a80410c3a) (w 0x10411b84cd0691 0xa4c060808a81bb 0xe7c1f183c7004a 0x170c03c85950f26))) (q (q (w 0x146c124823d0496 0x188419c837d033e 0x17b47788cf50a0e 0x3745df861d046e) (w 0x12458f85050bce 0x3745df82430082 0x14142f38041163e 0x8740a340258092)) (q (w 0x126310852d1a52 0x186a060c4c50131 0x960118041004a 0x1c9430d830b0315) (w 0x1f40e88e8d0d96 0x1ad40cd808b0e72 0x8dc41d81ab167a 0x5440c78165101a)))) (q (q (q (w 0x36e402085070c42 0x22a06ec0250a0a 0x200c626872f1d1a 0x8dc4f240df80fa) (w 0x37c061861c825f 0x186c2f3812f106e 0x29f40ce8b2f033e 0x188408280dd04fe)) (q (w 0x2c7c2828db90a0e 0x281c67a80410046 0x36e402083d711d6 0x1043fc40c38a0a) (w 0x2bb42ca80c081bb 0x1045c340c18082 0x25c45578c04826f 0x23ac51f84ab0e16))) (q (q (w 0x14146dc8079140a 0x163c5838a9e8287 0x51c37e8142828f 0xc3477880c1026e) (w 0x10458f80dd177e 0x14146dc80c31be2 0x22c16e836c8287 0x24bc3c98209043a)) (q (w 0x9742968be10092 0x4dc0a380790286 0x3bc406e8bbf0182 0xc340208507163e) (w 0x14146dc80c31be2 0x186c30485268093 0x8a060c04103a6 0x138413f40498092)))))) (q (q (q (q (q (w 0x1064418878b140e 0x36e4020881b02e6 0x360c41287970ea2 0x4ba024c5050092) (w 0x74c060861b0612 0x9601280410092 0x2fec65b858f10c9 0x126020861d0a0e)) (q (w 0x1042ca88d5130d 0x10430e8049004a 0x1265a9880c804b 0x44a060c0990535) (w 0x30401140c3860a 0x4de02089450227 0x4dc02086090c35 0x50e4c38764826f))) (q (q (w 0x66206fc5f101bd 0x3a2408a86ab01f2 0x2a207cc09306e2 0x662054c4df09c2) (w 0x37e3cc885b01be 0x53620484df0085 0x1f462684cb0115 0x1ea40d2878882af)) (q (w 0x33c3ce898682cb 0x2372067c1b70052 0x5ee1d08ae70ac6 0x25ac23e84e10339) (w 0x70e36086bb121a 0x1cbc3ef89870ea5 0x70c204842b07ca 0x33245618803022a)))) (q (q (q (w 0x141441c80090036 0x1eec41f883b0f32 0xe7c1e48507106e 0x147447e401b906a) (w 0x1af40a6880305da 0x33c0ac80df0cbe 0x5ec00d868b0eee 0x16540ab8843073e)) (q (w 0x178430e86210b1e 0x186c2f780c30bda 0x20d441d8799004a 0x20e40118507106e) (w 0x4dc42385050082 0x37e1618f088037 0x212c2cc82c51a75 0x1874283862100f2))) (q (q (w 0x186c2f780c30bda 0x53602080250046 0x4dc19c81d3025d 0x8c30d85ef0186) (w 0x375a0abc041004a 0x3a920bdc35d0ba6 0x25b4724820f0d92 0x319c11b8bb3022a)) (q (w 0x93c2bd880b033e 0xf3c0458c3702f6 0x37c0a68157042a 0x141c310823706e2) (w 0x17bc061861d0a0a 0x10401280230c36 0x1ea431c87a681bf 0x23f20a6c7ad04ba))))) (q (q (q (q (w 0x8e20abc2ed09da 0xa844558815041e 0x197c33e8283050e 0x24c0ab837101f2) (w 0x1e428280cf029a 0x8d42708042819f 0x223c44f87db102a 0x206207cc3a70126)) (q (w 0x245c4b68551022a 0x3e604980f90542 0x23742a380350d15 0x25b42a7847f1746) (w 0x55e31082a1122e 0x55c45582391029 0x24c0b8834d01f2 0x218c0a1874081f3))) (q (q (w 0xc840548e448287 0x1be4293849d0d4e 0x19ec33f88e112d6 0xa8448b82830a9e) (w 0x67c0d781ab0286 0x141c310809301f2 0x1e6282837100f2 0x1e9c150819f0885)) (q (w 0x1eb412e87a9029a 0x22c067857b00f2 0x163c2ca824f04c2 0x17bc06180df0036) (w 0x18742c6861b0bc2 0x10401281370046 0xbb421d8b1a80f3 0x15ec04580cf00f2)))) (q (q (q (w 0x4dc282824f04c2 0x17bc06185e10b1a 0x6c01280230c36 0x18742ca858f01be) (w 0x174c1d9401b8082 0x94283801b06ba 0x6e01180410c36 0x6a012c9750339)) (q (w 0x12ac3a4401b81ba 0x19a432340418f5a 0xbec01c80f10756 0x193c09c813b08b2) (w 0x66c472865d01b2 0x193c09d40398956 0x66c01c865d003e 0xe62558103162a))) (q (q (w 0x16b42db82610861 0xd84174880a80f3 0xe741e240a986be 0x111c25b84948187) (w 0x199c5b140cf806e 0x14b401b83b507ba 0x25543d240d98b52 0x8c402b40dd901e)) (q (w 0x6c28f40df8c42 0x4de1e9845c81f3 0x24e20a1c5a91905 0x142a0a6c80314a2) (w 0x1d4a0abc0a50036 0x6c41e80570a66 0x20e441d879902ae 0x5ee31b831282af)))))))) (q (q (q (q (w 0x19ea0ebc9690339 0x83c143817b82f6 0x7e448a81d683f3 0xfcc4018115041e) (w 0x20e43cc807d1272 0xb401781431082 0x138c54a41d78116 0x55c68681d6845b)) (q (w 0x75e01b8d0c82af 0x24540ce423382ae 0x1a4449c898103f2 0x1d4c10781030626) (w 0x1f4119808b029a 0xac5d887991082 0xb4017814302ae 0x7e669b8c34829b))) (q (q (w 0x53411980ab0172 0x63405d81f88173 0x5440ac87770172 0x2ac0a6883b0f32) (w 0x2ae0ab80270466 0x30cc33e87031a6d 0x1e6403e81990cbe 0x200c107814d107a)) (q (w 0xbc0a1884107e6 0x2ac119808b005a 0x20f47908c328157 0x2ac0c186790986) (w 0x53401b802b0932 0x55c016802f0286 0x2e74421402d9272 0x1cbc41a843508a6)))) (q (q (q (w 0x53441e802d013e 0xac0ab80370932 0x24ac1b2402d805e 0x211c553895e805f) (w 0xbc04585e7041e 0x200c01688351272 0x2ff409385dd0bc2 0x1134420883501fa)) (q (w 0x3aaa055c02d0f7a 0x1bcc31e8287049e 0x83c2378541073e 0x22c07685dd0a52) (w 0xbc495848f1006 0x104c206893903de 0x126c60083a1075e 0x1f43de844d0156))) (q (q (w 0x210401b802d106a 0x16ac49d88ae8157 0x2e603280630136 0x2cc441e858f1911) (w 0x29c46480650b0e 0x1962d581d7005a 0x211a053c0371505 0x29c42188f50532)) (q (w 0x14a42f0849d0742 0x2d142ee84950936 0x2ac07380e901c2 0xb4032809b0f7a) (w 0x16c841006e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(13,1843423),(17,242),(18,1400636528287465486),(19,133605495595214),(20,105563586428961),(22,73450730012250360981348416),(23,73449401720558669591036038),(27,16309280983),(28,1349333934173743100870158449731975586219433998),(29,9740205157030922625030),(31,7121235930108675588232),(32,1116976276444995614),(33,26297162157928485549760526),(36,837769589873172507),(38,1080966727188471920),(39,614090802155988457352766619792),(42,124258371461295),(43,123160269013145),(44,122609439457433),(45,102265050619931),(47,115),(52,14362828981),(55,6383294111765882896523),(60,1441254696840339488),(69,1425454),(75,1582191371073917348503010435743750),(76,136905506881705),(84,1094480824873779354),(86,117659959230615),(92,7637816816268619423791),(94,12550856883),(96,1121529912375017644),(97,75264524601570973042974914),(100,1013431425616576576),(103,1094492921246458006),(105,2398292919958622126094),(107,8265145753304180457519),(108,1094501717474091146),(109,1085494517682217105),(110,67706560945655460399415322),(111,569520126145240954462455267481),(117,255044967790932804961032200217),(119,8486502173637977514081),(124,15101296856),(125,123709890822172),(127,16376406221),(128,1035951073960067174),(131,106114617385105),(134,133605092925618),(137,136903694647468),(140,14362001441),(141,118477903405421912725274630),(146,532375879267571227156150378632),(151,1116998822540869784),(152,98968060395688),(155,16617236399591422518548664261655207942),(160,16376553667),(161,133606166544550),(163,8966203111041788297385),(165,1022419931696873606),(169,123615100178952994481725446),(170,1085481323140030609),(173,102815746982031),(178,1080949679992610849),(179,282277532887434866873424109578),(185,2039994),(186,102816619552937),(189,166579702906902),(191,65287897906425678936473735),(192,6493974572909001244807),(193,123158188458017),(196,66498483964537087903039633),(199,113262180548635),(218,85772108693537),(219,105563586494497),(220,8855139800492855271457),(223,123158188490785),(225,101250895091998261088796686),(226,1008911882130751521),(227,108202698242195238399959087),(240,15101173933),(241,1040455770481967273),(242,80273610948643),(245,1974453),(247,133605562474679),(248,873792345753075846),(249,873796743799586950),(250,124804368777350),(253,873791246241448070),(254,873793445264703622),(255,873797843311214726),(259,8781460923237484789902),(262,1759395434277835278438929666337553613871212697093396447254),(266,1974492),(267,1121528813870399654),(269,932341891634372743),(274,8855405529915917942896),(276,1040445325121503367),(278,225331384312119664761597247502),(279,8486344547653704138899),(280,71939572589096243238879400),(283,1581239),(288,131953878376527),(290,8892407117098240786566),(297,1342104577746755594),(307,837765199746654346),(316,8892353083251245834409),(324,8707863115721195528367),(325,1094484123408851079),(326,55012618834602977764950150),(333,1121529909959033000),(334,13577348635934796931113),(339,112736502093620529255030818),(358,8855446079355061403737),(359,792700061917962330),(361,299615645646426766220475121711),(364,958573),(368,11289920815357093109778),(369,2398346963154150572054),(373,1035883994690215951),(377,837769598330101906),(378,1085434037160050720),(379,117659959230487),(395,71939572589096243238903976),(403,1008892088638775327),(404,837755294678491163),(405,41210936217151951820151936521968410656),(418,1080977167783157775),(420,136351657074840),(424,34155069282443334821085215),(434,102816284008602),(436,2040044),(437,1071952929722081295),(438,23878314290927109606203414),(439,8781523983528879317165),(440,14362787926),(443,7969808679346279465096),(458,136355616759977),(459,31131869222130632009891854),(461,911198830801286066893874798640),(468,569495943164133042764090966038),(470,1121530462735114434),(480,1597499),(481,1117015865776078881),(490,14430101679),(491,1523832),(494,133606166700233),(495,64987511238522682488291475),(499,12550840495),(500,10552654568842296770582),(502,16174817425),(504,113263389532298),(505,1094477526070321287),(509,130857051988138),(510,990898032974651552),(511,16174891181),(513,1071980969685581992),(515,71939646596776408078729384),(517,8264983604474263158880),(522,36574175493948582075613232),(523,113813011087502),(524,9150422813659485626426),(527,1071978770997993614),(528,869290946961055897),(529,1396172513025056790),(530,1008906376451637281),(535,6383294111765278867592),(537,8781668105863780753577),(539,10588976095992507539488),(542,130856783470670),(546,846853145309220564801958363154),(548,999917329071677587),(549,16712098023),(551,117661972979858),(552,133055135768722),(553,122059683897542),(554,124258706907275),(558,16617236399593237087901235419493253126),(560,5030609577711838081359729759944854),(563,810745251450986526),(564,842267699795255450),(566,8154420235271450837128),(570,8560262138231797121159),(571,12550840499),(576,8781627578416547618958),(578,31435871731116144691896351),(579,8301967174510170022033),(580,614090798835151125789106503710),(581,10552379876752817905678),(583,1094498968694907027),(585,67103316034431699526033555),(587,68010268676072201369395345),(591,121510397894811),(593,8596943934656338837640),(596,12617969311017995788313),(598,12618009843414642122777),(599,1017930077911449794),(602,73449143448125039587704966),(610,1121520016837673154),(611,14832820430),(612,102264984453263),(613,102816082632846),(617,1008925627905581208),(631,75264192533143952200892568),(632,123314123386407213708361757),(633,247616118703174372530829410332),(635,1013431425616593053),(647,2398324455051618361358),(648,284755528881373903497283764246),(661,23757471843),(663,1094506113641406611),(664,8375366808797702840358),(665,436899197472727065),(666,8892402629997194133673),(667,1089973926376087722),(671,1693419987324903511),(673,614091710547498661301961687192),(676,113643491678320666228826199),(678,113648177709826071799431264),(682,16376283314),(683,1013431974969450649),(685,69521130654015935863848974),(686,13873068562588793446430),(740,292759816852725777),(741,136905506963666),(743,133606233923750),(753,1693419988063027285),(754,1099011914909606109),(756,1099008066551611586),(757,9187573055923462799541),(761,136905372786861),(762,1121499123767713965),(764,132506319438028),(774,1445780281935847462),(783,1035933474257379361),(786,14351864145614343323654),(787,8781650092014221738119),(788,14499438098204019736582),(789,14647012050793696149510),(790,14315123789751604543522),(791,2312442301262406305528384630046738),(792,14942159955973048975366),(793,15089733908562725388294),(794,8486470650642897944723),(795,3449143),(797,34154552728566677006180377),(798,3547439),(799,16376422571),(802,999917328870269063),(804,3318037),(805,72846562344876533820694560),(807,3449113),(808,3514649),(809,3547417),(810,1040445325188653191),(811,188022327369750),(812,9150670554528199803074),(813,1044962122311000233),(816,7084207325725359611937),(817,1094498968627798197),(818,123709823844567),(821,3186987),(825,842272097908900008),(828,999917328266371207),(830,3481903),(832,106114617548960),(833,133603213615279),(836,849263441162063704976221536281),(838,102816418201768),(841,3547447),(842,111612980969628),(843,80273610948709),(845,123160135016604),(849,3547457),(852,3318099),(853,963870381855465495),(854,80273610948638),(855,15033909344),(856,1035908187906162790),(857,134156727795883),(858,10551893412126692392977),(859,1013428127350145184),(860,3383631),(862,3481935),(863,1818831),(866,9150666047630171045977),(868,127008761438377),(869,8117346603139205382289),(872,3514711),(874,1013431974969417873),(875,1974504),(876,1080944184179867760),(879,3514721),(880,702641815480746012),(882,1116972981198831736),(885,4464621031976212299824),(886,3449191),(887,792353563387089416319635300384),(890,2398346975798534291481),(891,31132754688364167534207001),(893,3088753),(895,3514703),(896,123708951281806),(898,222109201236019),(899,66800309577558125077184652),(900,102816149790862),(902,123709823844559),(904,105565599309857),(907,27112915043),(909,1099011914104004786),(910,1697905443869343766),(916,106114416058503),(926,98967926169768),(933,684627416971264024),(934,8781695141206782566535),(947,15235530923),(950,1080977172749623354),(951,68010268685079400624136345),(962,1396218692513390630),(965,8117112376371465306134),(981,36574175471421784959795225),(983,36574175471421784959868953),(984,1094492369746043058),(986,819735405792378934),(988,837749804301860922),(990,864771402066083904),(992,132505983885485),(995,927821796849270862),(996,133605025603765),(997,113648177664763679797346358),(999,80273610948698),(1001,1008886590141939808),(1004,4464634536726975143968),(1006,282270278373146871828672757766),(1008,10470252679),(1009,231455318671448),(1011,8966090515553747280019),(1012,11437823592292419944470),(1014,136904298913952),(1015,2398292919958622126102),(1016,12081045675),(1018,8965991420966634496134),(1019,1121515617918664857),(1021,93700606493217123155705906),(1022,460550267941010596314648666137),(1023,1040450275608486038),(1029,106114953076896),(1032,810742502202146832),(1035,106114348982425),(1041,8265105217604838694970),(1047,614091105974052528373028421788),(1063,596759038323855114533879546016),(1069,86441553801710807428620317),(1088,12550856874),(1089,1094485772139339946),(1101,819738701105192983),(1104,8117382631936224346265),(1106,9150404814658366873633),(1111,1080969473349263407),(1113,11142342353119804121105),(1114,3383655),(1115,3383583),(1118,132504104575136),(1119,1364647868610920486),(1120,124259713802379),(1121,9150621011627119288416),(1126,238048629882912),(1129,3449209),(1130,1597626),(1131,1080966172666748955),(1132,1071975473000079495),(1133,8264979067335235330075),(1135,977399330331181209),(1136,3383599),(1140,13872496542763753201752),(1141,12483493912),(1142,3088695),(1143,1071978770998050831),(1144,1013423728632537241),(1145,4464580496829713006630),(1147,131951059804190),(1148,123709487841433),(1149,3481959),(1150,100617260703894),(1151,15973843139),(1152,1071978770998050887),(1153,8523395679932774998210),(1155,14508844018487257410519054),(1156,1071978770997665931),(1157,122059683897486),(1158,3547423),(1159,1071974922706886791),(1160,102816082608270),(1161,11142297321521979711530),(1164,11142342363015744405542),(1165,1441214007527989280),(1166,1080949679992873053),(1167,1292558934397468686),(1170,8191322754810400415879),(1171,133606166577325),(1172,134702725243055),(1173,8965991420966902775942),(1176,9150422813660022513722),(1177,10551974489564368805902),(1178,9150670558927454314696),(1179,16375980203),(1180,12886425664),(1182,247617025176151133020431597584),(1183,136905506832562),(1184,132507124908234),(1185,1022430928155533454),(1188,963850593868234838),(1193,123709890822338),(1194,3209981194294905790490),(1195,120959232483488),(1198,3383607),(1200,4464634531777360658464),(1201,29319661151887798518988831),(1203,188569935560726),(1204,157783609884694),(1205,3449175),(1206,14508844018487257410486286),(1207,26599578080260235488083990),(1208,3383639),(1209,14508844018487257410486289),(1211,1292563332980850710),(1215,9150593984536427307062),(1216,3514655),(1217,14315123807345938333762),(1218,106115422847129),(1223,74962293218733706215751874),(1225,122060220686486),(1227,14899863727),(1229,133606502359210),(1230,15101190319),(1231,8781650096414415986830),(1233,1085494517078286505),(1234,2941271),(1235,71939277553793149130899590),(1236,26599578080260235488075790),(1240,13208413754460270542886),(1241,2398292919958622093326),(1243,121508115734677),(1245,842273747377438855),(1247,3481969),(1248,133605831123122),(1251,1040453573605990535),(1252,1441187618040840209),(1253,1071974922706862215),(1255,864788446912544912),(1256,79172421296218),(1257,255042247670909141905804877850),(1259,1035927975893524519),(1260,12550750259),(1261,12549775403),(1262,972888033719558280),(1263,8781650092012610896007),(1264,12550840474),(1266,9150454355355659141272),(1267,1089973926376145066),(1268,206724629602425),(1269,1693419988130209817),(1270,160950038534037874867708354574),(1271,4464580488581160943638),(1273,13208332681418425950255),(1274,1933429),(1279,2398324455052759318560),(1282,16643981371),(1283,1292654047455272985),(1284,1013431976714576029),(1285,131956428898334),(1287,2398346975799809409046),(1289,932341341543014542),(1290,13577794496696289124400),(1291,132506990731465),(1292,132507124957233),(1294,124259780747437),(1295,1612416766616289350),(1296,23878314290927109606203417),(1297,1080959577744744497),(1299,8191327264457946112150),(1300,1013428127551529110),(1302,999917328870465671),(1305,9150670558927857172680),(1306,1013429227600052418),(1307,968389382498336903),(1309,136352328163480),(1310,67103537422388229521866887),(1312,3837386676579804241942),(1316,8486326530506415587462),(1317,18438295712639366413369366),(1319,127248408177052279909048358),(1320,1094477526070509718),(1321,1094477526070542490),(1322,1974441),(1323,15839469781),(1324,1049462423135264928),(1325,74962256325246109492125894),(1327,132507124957353),(1328,15503966415),(1329,52592737774265595459018784),(1332,136905573990569),(1333,999917328870744214),(1334,6715263390866586460175),(1335,6715398548333900587023),(1337,16107044923),(1339,26599578134303431016529942),(1340,29319808829440772280672285),(1342,10551929440923711389721),(1343,1094498968359362743),(1344,1013431976714576017),(1345,1974494),(1346,134156727935186),(1347,2029367045683685801998),(1351,1040455772025512102),(1353,8781690634857772146863),(1358,130857052004557),(1360,2029367045683685834774),(1362,1085494518957400233),(1363,864757655955890240),(1365,83569393803297),(1366,133605830877365),(1370,26599578080272879938953242),(1371,102266662387880),(1374,175938034212896),(1375,133603213631658),(1378,1040450275608510671),(1379,123709286842562),(1380,123709958094881),(1383,10551929453568162258970),(1385,8781668103664690380938),(1387,289712427268365160154757873716),(1388,13208413754460270772294),(1390,1892574),(1393,1071983720075288745),(1394,9150404799260976144438),(1398,136905507045596),(1399,1071986468586119307),(1402,16712098028),(1403,6862891410292029530143),(1405,1396163716932059167),(1406,1117025214578606280),(1410,999912930488475793),(1411,133606502310101),(1412,123709555335328),(1414,176479737282648),(1415,36574175471422335386771488),(1416,72846562344876531941646368),(1417,16175128798),(1418,2029367045683685826574),(1421,133603213631642),(1424,12550815917),(1426,123155504037921),(1427,106114483200145),(1429,71938244396500788295458962),(1432,1843407),(1434,10551785325185745502233),(1435,1085498367650685073),(1436,1071986468854669517),(1440,102264380407942),(1441,121509458231453),(1444,1085491220154228896),(1446,132504104468625),(1447,1121529911972421813),(1448,16175169731),(1450,107212048482320),(1452,85771571437601),(1453,133606502359242),(1454,133605831139541),(1455,133605830860978),(1456,106114617417873),(1457,1071983720075436198),(1459,16175014089),(1460,16712098018),(1461,133605830910133),(1462,16376537261),(1469,1999089),(1472,12550840490),(1474,132506117841041),(1479,10551929453568162258958),(1480,121510599155912),(1481,106114684493969),(1482,869297543158374545),(1484,122059683381387),(1485,8781650092015765282961),(1486,132505715441858),(1487,86441553801713007995387935),(1491,9150679567226287751366),(1493,1071986467243679883),(1494,123709957873821),(1495,1080977172481187894),(1500,927841586380193809),(1503,1094492369276207272),(1504,123615100291544634567647238),(1507,8302034751047253639325),(1508,819754099772031030),(1509,927843787484307514),(1510,12550791322),(1511,133606166700245),(1512,569514986882342018429739950214),(1513,15973671119),(1515,133603213615274),(1517,106114483224721),(1518,927843781712404495),(1519,123155772473377),(1522,12550750355),(1523,106114416058422),(1524,10551947455322220896270),(1527,589326561720691492079577202822),(1529,1661885444017373222),(1530,589329282504743856256118611990),(1532,16174669997),(1533,13825949774),(1534,873796744135131270),(1537,69521425950599287017750662),(1538,15436562534),(1540,71939609680754869359984774),(1544,968391031765778567),(1548,8523364152535621886146),(1550,34154552728566677006188566),(1554,71939609680763667063554191),(1555,8523395679932774949014),(1556,8486511180284925698087),(1558,122059683840142),(1561,1080977173152276544),(1562,1080987069697228864),(1565,255042247670909129261354000398),(1566,12617969311018801094687),(1567,123158188392481),(1568,131956429406238),(1569,1080987069697146934),(1571,67706930240854047609593887),(1573,131955220553758),(1578,837768498281513018),(1580,8781460923787441963176),(1581,8855094756801476567119),(1582,85772108308513),(1583,927843785403801658),(1585,8781523980229606236333),(1586,71937986160098704962682910),(1589,98967590600734),(1592,864790096045736000),(1593,824256600088977543),(1596,4464634536726975152160),(1598,8781650092015765037195),(1600,73451025232216983602512006),(1605,130853629149353),(1608,121510397894802),(1610,65289410570967669760229511),(1611,130857051840685),(1613,15168037037),(1615,1013431976378761369),(1616,131955220553818),(1617,1116976276981891161),(1624,131956429406352),(1625,1017926778034184330),(1626,16712081601),(1627,12483428368),(1633,6494015114102747308174),(1634,130854434496681),(1635,16174678189),(1639,788210208870621214),(1642,123709958062113),(1643,932325396946477086),(1644,123709890822174),(1645,13577348635934797389872),(1646,111225640025577860217970735),(1647,1085466478122246174),(1650,1013431976446140561),(1652,9150670557825929183400),(1655,1071980969685639307),(1656,10588895016903348969503),(1658,1523742),(1659,238056146214944),(1661,74959009283906837427200087),(1664,1008923974476701785),(1665,1117015867252736089),(1666,16175055023),(1668,1914087023150120998),(1670,1818799),(1671,8302034744449780940953),(1672,98967590600871),(1673,15503081502),(1674,102816485163155),(1676,896308694488260742),(1677,7121262966551994310710),(1679,927841582420713487),(1682,74962256325246109491724454),(1686,1116991675178483832),(1688,819740354534367366),(1691,1974448),(1692,16175038637),(1697,124806650757288),(1700,16107651184),(1701,106665178693807),(1708,932356187030143111),(1711,1035941169831927838),(1712,4464580488031405129753),(1715,810742502202212376),(1716,102816082665619),(1717,98967590625448),(1720,8486430115490425069607),(1724,16175087786),(1726,963853886832238615),(1727,1008905284121591904),(1733,477896845173195353846318374943),(1735,9150620988537844391975),(1736,8855504605810728960144),(1737,12322780866295170981919),(1738,100949106358957323512569887),(1739,1396163716931960863),(1740,133603213631661),(1742,7932973744041330139274),(1746,2398288416358994722833),(1750,106114617442449),(1754,1094477525533655194),(1756,14362820694),(1759,238047958810662),(1762,2373324208112046637570627813646370),(1766,8781690634856765464745),(1770,8781582524825738797191),(1772,130855776919722),(1773,132505044361386),(1775,8302034738949739716753),(1777,1094498968627724434),(1782,589329282504856493531709431974),(1785,8892335012771267092512),(1786,15237276345301798739990),(1787,16712098012),(1788,932341341542989959),(1789,1802421),(1790,16712097965),(1793,72845935015996678770720913),(1794,1085495067438227601),(1797,9187491980682326179997),(1798,122406174417886809864421391),(1799,292759816382890001),(1803,132506990534832),(1804,41210956519377665700893663042682232864),(1805,1933493),(1806,122060287959235),(1808,133606166421685),(1809,13873626949019069382708),(1810,1974321),(1811,3579078226246335963158),(1816,8117346603139205333137),(1818,102816216883354),(1819,3209981187697836023822),(1822,15906619563),(1823,842273747176202390),(1824,8265145765398272155791),(1827,842273747176341672),(1828,14206428078128464511811598),(1829,130304208887976),(1830,8781582520977380917383),(1831,14508844000472858901004305),(1833,932341341543014539),(1834,12483739702),(1836,108202661326189092844003375),(1842,133603213631627),(1847,12987052816778924843040),(1848,9187527987483609186358),(1849,12550815919),(1852,1002758937318736161087940681743),(1854,1116946039942357079),(1855,1080949682677350433),(1859,1094498966211584147),(1860,10551893420373096783894),(1862,8781474434036165386382),(1863,188030850195478),(1867,1818670),(1869,4868332964280764696585928882896943),(1871,34154552692529633180205070),(1874,8855473062466562695215),(1876,122608097271964),(1883,8892402566765677649952),(1885,9150593984536695742522),(1886,26296165943672114640052241),(1888,13208765039629923311714),(1889,4169256920475211399182),(1890,6494033124652764766344),(1892,824257699399278727),(1896,73450729886136376067539078),(1900,122059683405963),(1903,7600743172038122463310),(1904,5030631864864080928423537819074694),(1910,842272097908883612),(1912,133603750527158),(1916,999917878961627271),(1920,1117025214578360496),(1922,1008908578696323130),(1923,878307482668359705),(1925,123158187950113),(1928,131956429406298),(1929,8892339555958145613857),(1930,71939794040102617791955082),(1933,2029313002488157388822),(1939,131955220553787),(1941,16174669969),(1943,8486322008206566809616),(1945,8965991420967171367046),(1946,1022419930287661190),(1949,842272097640358027),(1950,86441110935733452277014553),(1952,74960522079073560222245021),(1953,8855446074959766757533),(1955,15101255855),(1961,8855473083357954695207),(1962,72544035498842526474166311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576210 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16842c78b390bf1 0x26e01b802280cb 0x1c6c5eb833b0261 0x6bc3d440a78bce) (w 0xe7a055c8430e82 0x1d3205dcbcf07ba 0x8dc0c140e78b5e 0x8dc28380d681db)) (q (w 0x49e11b893881af 0x35c0a6c1ef0045 0x26ea06bc1270116 0x1ef406b8157814a) (w 0x30fa06bc237024e 0x20c3d44127846e 0xac4ef41d78e82 0x1c7c299873a83f3))) (q (q (w 0x8ce39b87390e46 0xef40a1c1430045 0x3664011422b8456 0xcbc192800b046b) (w 0x8cc4b984888473 0x15ec2df8a230752 0x2afc681808b049e 0x18841a588fd01fa)) (q (w 0x273c00482ed1bc6 0x8dc02b82391476 0x9244a18b808493 0xfcc176828b1bc6) (w 0x141c09381570456 0x1c00480d7029a 0x17042bc8d588493 0x273c6f185710ada)))) (q (q (q (w 0xbb41248a3b0496 0x8ac11c802307e6 0x1884283815700ae 0x55e0048237029a) (w 0x27c20b8581157d 0x241768de30516 0x5cc0abc02302ae 0x8e628486be8457)) (q (w 0x10bc764422b8456 0x27c01e81bf0646 0x92611b819f024e 0x2e1402b81271c31) (w 0x141c2d2822b17f2 0x2adc003800901ae 0xf5c2c78a551c36 0x8c541803702ae))) (q (q (w 0x15440738c0481af 0xf5c06b8d490a9e 0x3b612480ec81cf 0x49e2558b0d1235) (w 0x3a3463982e50e79 0x27c5318e4d1bf2 0x1c5467b8e4c8457 0x23ac09386030116)) (q (w 0x36e401a84a50456 0x271c487841d180a 0x1abc21a8cb7013e 0x8c2d58b3101da) (w 0x24e41eb80d71a92 0x375201ac0e7046e 0x246c1bc808b052e 0x129430187150d46))))) (q (q (q (q (w 0xdc07686af1b72 0x24e407380350a0e 0x8dc0118d4907ae 0x114201ac5ab01ae) (w 0x4a451b8c1103de 0x2401a81570a12 0x378c0748b1a806b 0x8ba06bc2ed14fe)) (q (w 0x14b417680e11ce6 0x1eb2070c03701ae 0x1da4073c8930a66 0x2582076c887113a) (w 0x38458d422b9a02 0xdc06b814b03de 0x8c01a81ef05da 0x2ab42f7863e81c3))) (q (q (w 0x95c18f8219002a 0x1184311414b85de 0x5cc01a8a491662 0x80410285ab01c2) (w 0x384177814b04ce 0x38401a8b410046 0x8be47e80148297 0x92617785970bde)) (q (w 0xc7c11e8dfb0029 0xbbc2d585870b2e 0xd4070814b1682 0x1bc436f8e6e84af) (w 0x824357853d0e22 0xf5c11b831f1662 0x95c27380e1180a 0x9242ee844d1b72)))) (q (q (q (w 0x161c2c78d490aa2 0x301429483d70b56 0x52c5a082ef0a5a 0x1f62124c0e1006a) (w 0xdc3888db913ea 0x139c59886af01de 0x3841eb8035046e 0x15e430e85790a5a)) (q (w 0x165c11742498492 0x16ac1248585155a 0x3840a58b4105de 0x173a0a5c023006a) (w 0x49c602854f0442 0x60c4758d03161e 0x141c01b80571b72 0x24e41eb802302e6))) (q (q (w 0x49e045823701c2 0x100c2c78d491182 0x38455684550b06 0x52c1f785ab0046) (w 0x352448084148443 0x2e42c3858d0b1e 0x16ac1eb8b9900c6 0x26740458c0507de)) (q (w 0xf5c01a80ef0d5e 0x14b4294814b046e 0x18e07080230442 0x22c5878eb71a91) (w 0x141c35784a50b56 0xf5c01180371b72 0x35242a886ea8173 0x161c14b858d0b1e)))))) (q (q (q (q (q (w 0x2e405182630522 0x1abc6dc8711094a 0x30140318507006e 0x16ac1f782210a5a) (w 0x52c01183d71272 0x336a031c0e1046e 0x14a414b820917e6 0x98c22a8291052a)) (q (w 0x52e2a885ab0146 0x886412835314f9 0x1854299822b140e 0x4742ee88eb0bc2) (w 0x52c5a080e301ca 0xf5c03180350b1a 0x8c01b8db919ea 0x141c35787110172))) (q (q (w 0x38e11b80e11272 0x14cc11584370441 0x4742ee88eb0bc2 0x24e45a08bfd01ca) (w 0x1abc2528023046e 0x2eaa0a5c3d71b72 0x23fc0a5822187de 0x16ac031803501c6)) (q (w 0x2e467a8023006e 0x24e428386af0e22 0x882071c23701c2 0x17bc00a42218b56) (w 0x3942ef85dd04f2 0x23fc1108b4117fa 0x38c6a48bf90b1e 0x18c01a8c050172)))) (q (q (q (w 0x1c442d580231272 0x8dc07085070d5e 0x2a9439e8d368173 0x38e710852d1af2) (w 0x23fc5ad83ef0295 0xdc2d58063006a 0x141c357871119ea 0x2e40718d49046e)) (q (w 0x37b20a5c0e10046 0x2efc09382191b9a 0x38c6a4814b0b2e 0xdc05c852d1c42) (w 0x2e62d5802301c2 0x14b47108ae3156d 0x3842cb85ab0046 0x3bc59886ae81c7))) (q (q (w 0xf5c01a80e3024f 0x2bba071c0b901c2 0xd4093414b8b56 0x2e605c80e107ae) (w 0xfbc5a08bfd1d0d 0x23fc05c852d16b6 0xd401185ab01c6 0x2f4201ac06301c2)) (q (w 0x3352031c0070146 0x1b5205cc4bd0a0a 0x92c69240e18036 0x9342b940e38a8e) (w 0x6c292412787c2 0x88600d85228433 0x85a117c0370c45 0x99a10bcd111a86))))) (q (q (q (q (w 0x16441ff85c10512 0x9262d28ddb07d6 0x2a4a126c56714bd 0x358444e42578b62) (w 0x36e212cc80f0ebe 0x28c372425d874e 0x98e0e8849684bf 0xd82136c4fd0441)) (q (w 0x2dc09d426f902e 0x9c64278b08816f 0x8dc13083e713cd 0x9ee25584a884f3) (w 0x59a13fc01b1759 0x16cc5cd416780a2 0xa2e0ec8d0e8513 0x3202147c3991269))) (q (q (w 0x2b2458742918b52 0x12e43ab8ac68533 0x13f429042a58966 0xb56152851e85a3) (w 0x7bc0958ef90e01 0x9c1d787e71452 0x14143ab89530046 0x141416a88eb054a)) (q (w 0x2d9c52b84d483df 0x2aac3af42a58b1e 0xb765b4802285ab 0x1a32172c33b1acd) (w 0x11a411e835b0f62 0x1cac042880885cf 0x14e4469860085d3 0x65455a8f1b0cba)))) (q (q (q (w 0x1f442f85e10f3a 0xd6c1498a8f0e36 0xe241be819f05ce 0x340098cfb10d2) (w 0x5c1c7838d0b96 0xdc44c287570212 0x54411b8d4b100e 0x322c5eb8130832b)) (q (w 0x2c543ce42ed86ba 0xa4c1af807d05ae 0x1d5c17682e7032a 0x201c1be819f130a) (w 0x1e720cacd4b046e 0xd740a882d712aa 0x67c10082551b6a 0x23a2173c237100e))) (q (q (w 0x218c2f083a70e3a 0x4240a0885f1096 0x33ec2d885b30b4e 0xb9c4c281950eae) (w 0x5c40385cb10d2 0xe3c006838d0026 0x8dc1b8837d1a96 0xaac341868c832b)) (q (w 0x1520cac1950562 0x9e2158c38f0716 0x96c29b4195832a 0x179c1a44279846e) (w 0x2792173c237126e 0x81411b837d0bea 0x8dc6fb834885db 0x5f434a888285df))))))) (q (q (q (q (q (q (w 0xd841ae82ed05de 0xa2a0bec27905ce 0x13f45f2816d0026 0x76405489571016) (w 0x78400d8279040a 0x25543d6417d82fa 0x78606e87d91032 0x1eb43a281b11139)) (q (w 0x17fc4768afa8517 0xb9e0d884a50e56 0x2bec08a80830049 0x282c173880f0e76) (w 0xb5c2f081e10516 0x544273835d0c32 0x255c405833d04ee 0xdf445e80a917b6))) (q (q (w 0x5f413c820506e2 0x960ca82370116 0x2434054ca6f0331 0x34e447b871512aa) (w 0x78425284e70bfe 0xb5c59041e181ba 0x5f40ca837103c2 0xcf401281d5033e)) (q (w 0x3af43d241e1846e 0x139c3ec880f0e76 0xd7c13982d70c3a 0xdc40f0815106c2) (w 0x67c0ca808b02fa 0x78611b802503aa 0x243447b89550151 0x54406e8e6f0dc6)))) (q (q (q (w 0x24dc27382d706c2 0x178430d8b6d0e36 0x5f413c837103c2 0x7540cf8195046e) (w 0x2c4c45540a9804a 0x365c1278d8f1166 0xb5c31b867d06ba 0x66c543865d0cbe)) (q (w 0x1eb43a281150106 0xdc419e80a91032 0x8dc045817d00ae 0x940ea819f032a) (w 0x8146fe8346804b 0x8dc13c80250402 0x2da42bd80a6804b 0x8c053c02515ea))) (q (q (w 0x13e11b804e8153 0x3764b689db150d 0x1d1479787ab0e7d 0x5f60eb80830e3e) (w 0x1ebc3d340dd81ba 0x1d243ca87a90f5a 0x66c6788ea483af 0x8dc0eb817d01ba)) (q (w 0x17ec16c85b881bb 0x197432f88d3137e 0x204c0cd85510546 0x29bc40c872b102a) (w 0xbdc0eb80dd15ca 0xdc4027819f0116 0x13e11b80a9032a 0x93c06ec6370fd1))))) (q (q (q (q (w 0x83c0cd8e490cba 0x78600d8a8282fb 0x38f45c0404f809e 0x13c0ed89e51c36) (w 0x13e05482370036 0x2a411b806913c9 0x22642a8825883b7 0x96644e8c29112e)) (q (w 0x2032139c5331019 0x11e427089d7062a 0x24343498971032e 0x96428a86e30db6) (w 0x17fc449427983ae 0x25544ae84dd0e16 0xa2e11b81d715f6 0x178414582730e9d))) (q (q (w 0xb5c13c84e70c36 0x9640ed819f1a06 0x22c0eb82f7009e 0x8dc1b880a9032a) (w 0x3b42a4888e84f3 0x136430d85e10202 0x234c36d851509ce 0x65c53b865d116e)) (q (w 0x75c13c835f02a2 0x76c0cf8d0305ee 0x13c0ca808b04b2 0x3b611b83710152) (w 0x244a13cc23705ed 0x18a412786410076 0x544028808306c2 0x7c3d28f1b02fa)))) (q (q (q (w 0x11ec23c80cd079a 0x194436881390276 0xc4c34786910cfa 0x1f4442a880f0ebe) (w 0x22c0cf8c29112e 0x13c0548d0303b6 0x9e40ca823706e2 0x153c7028232803f)) (q (w 0x3b4045820f1ac2 0x65411b8371009e 0x92c0f5868c8077 0xec39f40cd9c0a) (w 0x2a401280cd0e8a 0x13c428a403b81da 0x3c6c34881530dbe 0x23c3be85530626))) (q (q (w 0x21c40be81cf1ac2 0x21cc43c88490f8a 0xec3cf8d710e6a 0x340c0ed808b033e) (w 0x8dc1b8804f0152 0xee00f8279032a 0x19f432880b70509 0x83c189868f0d22)) (q (w 0x1944059813a816f 0x83c05b83130d22 0x20c01c89a88167 0x5c405987a7114e) (w 0x67c01d80b103be 0x2a468181db0116 0x65411b8371009e 0xbd4453403984f2)))))) (q (q (q (q (q (w 0x1b4c34983128077 0xec10783a708f6 0x3b4045819f0072 0x13c0548d0303b6) (w 0x9e40ca823706e2 0x33438f4039803e 0x5f404980830eb2 0x9401c87630e92)) (q (w 0x76c076808b033e 0x1e5201cc279032a 0xdc43a7803b84e6 0x7e01c8237003e) (w 0x2b7201cc5cf0045 0x14b4364404f8036 0x8c3e4868d15ba 0x261200fc01f004a))) (q (q (w 0x7ba00fc01f004a 0x56478d40258206 0x2ce28382708153 0x22f205bc5df0045) (w 0x8dc10282011e82 0x6c31140cd996a 0x54e49f802281db 0x35f2013c02715d9)) (q (w 0x392c2e04025804a 0x242431386e482fb 0x37432e41958b66 0xd440c820907d2) (w 0xa5206ec36102a2 0x2f9406e8df904be 0x2f9437240dd8b66 0x73e5098e53014a)))) (q (q (q (w 0x65408a8509110d 0x34b206ecbe501ba 0x6561ae81cf0602 0x6bc06e88811031) (w 0xdbc15688470e8a 0x2f941b08b2b032a 0x3763d688690b66 0x85a0caca2d0529)) (q (w 0x3820e7c5f30bd6 0x6fc01481b7106a 0x6943bd80e083b7 0x6fc01481b703b6) (w 0x6dc3ce80e0834b 0x6960d281bf0052 0xdc0edc0350a15 0x3aa406041df8036))) (q (q (w 0xcdc41d86131036 0x129425388470ea6 0x20e400d883d093a 0x29e441d40c1806e) (w 0x20f40ef88030182 0x20e43bb87990036 0x15c1a040c1806e 0x350c30c827718c6)) (q (w 0xdc053838f0c42 0x362c63540378036 0x77e7208056814f 0x188415982ad040d) (w 0x1c8c0d5871e840f 0x7040d78748842f 0x266c01141c1842e 0x1e74049884a842f))))) (q (q (q (q (w 0x92e2f780228467 0x8a12fc5db0045 0x24ac01142718a5a 0x9e62e9802284e7) (w 0x8a145c5d70045 0x17b401142a38bce 0xb6622380228567 0x8a173c44d0045)) (q (w 0xbc401142ed8baa 0xbc653f802285df 0x8a17acaed0045 0x2c1c01142fb94a2) (w 0xc165ae80228603 0x8a184c9c10045 0x2e9c011430b96b6 0xc6e3f380228633))) (q (q (w 0x8a18ecb5f0045 0x2dac0114321969e 0xcf66fb80228663 0x8a1a1c44b0045) (w 0x249c01143498d66 0xd6e54280228697 0x8a1b7ced10045 0x1fd4011410d821a)) (q (w 0xe46732802286f7 0x8a1c9cf330045 0x37f401143a39b6a 0xeae52780228753) (w 0x8a1d9cef10045 0x2efc01143c594a6 0xf262e58022878f 0x8a0a0c1410045)))) (q (q (q (w 0x179401143cd8cc6 0xf762a18022879f 0x8a1f0c4b50045 0xfcc01143e58a5e) (w 0xa6e14d802287d3 0x8a0a3c1470045 0x123c01140998132 0x8be117802287e7)) (q (w 0x8a06cc0d90045 0xbc01140bb8176 0x33e0678022805f 0x8a06bc0d70045) (w 0xa44011402d805a 0x9e01380228523 0x8a0e7c1cf0045 0xdc01140c18182))) (q (q (w 0xde73e88888047 0x921ffc9770339 0x38c45f3440383b2 0x104e070872a881b) (w 0x1e5220ac1ad0f29 0x203c27e87730342 0x203a20ac74f082a 0x201c0d381a30826)) (q (w 0x104e20a81a38f2a 0x13f440781b10f29 0xfa215c4130ee6 0x2f9c68d842d80e6) (w 0x11c21288030666 0x2d0c27e842b0e56 0x201c20a84130ee6 0x346c0a4842c8827)))))))) (q (q (q (q (q (q (q (w 0x200c199840d17ce 0x384209819f084a 0x68c3b94149900e 0x88440741498292) (w 0x1d3c3ca81ad0347 0x526209819f0292 0x203c293801b0edd 0x1e540d481b10e9e)) (q (w 0x1cac209819f100e 0x6f40d142218292 0x52439582210ee6 0xf3a0a4c19f0826) (w 0x74413641a384e2 0xa6432c8814837b 0x204c40c88071006 0x343450487e5073a))) (q (q (w 0xba461d41d1893a 0x52425c879506e2 0x88624e8809037a 0xdc40a489a90f29) (w 0x28d41b883a7093a 0x13f43a7822103a2 0x202456e8813100e 0x34343f241d19662)) (q (w 0x2cc440481d1010e 0x21e00d81bd0e56 0xcd417b89b31005 0x8ec0e78bc9099e) (w 0x17cc2a585c3052e 0xe9c4098e710b46 0x16d43ca81490742 0x131c28f41cf86e2)))) (q (q (q (w 0x13ba0e8c5050976 0x155c5e3824d0aca 0x1f9434c80788443 0xbdc35a8e0f116e) (w 0x21c40484fd0cca 0x39543ca81491662 0x74c40181bd0e56 0x203203cc26d039a)) (q (w 0x1af4204847d09be 0x1ad432e865f12d6 0x7440e7837105ee 0x1e540a4880905d2) (w 0x9b40e681bd0e56 0x30c262408780f2 0x141c2d282210976 0x74c4038079010e))) (q (q (w 0x2cc45dc407984da 0x6f43958079102a 0x21e2d1853480f3 0x168c2e0873d1af1) (w 0x30fa043c0870496 0x67c00d88bd170a 0x67c45e8c3e8187 0x73c1608d36839f)) (q (w 0x33a452c85c4839f 0x340dd8b5483a3 0x13e41cf80c901f6 0x73c0e882c11692) (w 0x187430c82b3117a 0x30c0cf859b0402 0x3262cd83688187 0xd7449c40fb8186))))) (q (q (q (q (w 0x1bca0ddc5a10c96 0x16f42a7853d119a 0x6ec42388a71b1e 0x35e410b852904f2) (w 0xa5c157873d0116 0x81418685a11a6e 0x178406480fb0402 0x326066859b0c32)) (q (w 0x18741a381d9105d 0x32d42cd8201040a 0x1e5a066c8bd057e 0x2094413882314f2) (w 0x6ee18683710eea 0x336064830d0199 0x168464b8aa70a61 0x2d420e7c841041e))) (q (q (w 0x73c49c41d18b36 0x2fe404585e1108e 0x18640e88953142e 0x3342cd83690c3a) (w 0xde43068d78819b 0x1cf42a788a71b1e 0x331c36b864b052e 0x166c10082050b42)) (q (w 0x22c2f080fb019a 0x7444a98a1717f2 0x166c1b4861d0c32 0x1f0428140cd861a) (w 0x187430c846b019a 0x215a064c59b0192 0x33600680130cc2 0x5207dc0170249)))) (q (q (q (w 0x163c70b82c11c36 0x5c61f8b4302aa 0x5561608ec4824b 0x15a406282450b85) (w 0x7ac0aa8015058e 0x60c5a18047024a 0x5c004819f187e 0xce400a4125801e)) (q (w 0x2d3459281cf8666 0x67c0928cb50186 0xe7c023803e824b 0x1664780403f8592) (w 0x7461648cb50732 0x32d406181cf064d 0x31720e9c125037e 0x30c0e987a5039e))) (q (q (w 0x49609281bf196a 0x73e19983390021 0x31740e9c7290d5a 0x32d406181250f4a) (w 0x69c3704221837e 0x60423642458fa6 0x914006803d007e 0x88419381cf00f6)) (q (w 0x32d416481d10186 0x4940cf81bf17be 0x1f4c0d88018807f 0x67c5a687290033) (w 0x73c65a80c3024a 0x3c4a03dccb50186 0x1ee03d8181833e 0x34dc16381eb18e1)))))) (q (q (q (q (q (w 0x60c02381550366 0x7460cf803f187e 0x1b40a781230fa5 0x102c2644221830a) (w 0x3d41bb81870246 0x311c38382c71afe 0x60c02381550442 0xe7c61f81d1033e)) (q (w 0x13fc2808125019a 0x11d2110c07b007e 0xddc70d81330b76 0x4941638d7f0646) (w 0x67c01f804702aa 0x53c01587d2848b 0x311c062818500da 0x11c0cf8221048a))) (q (q (w 0xe7c61f81d10306 0x13fc2808125019a 0xe7c5b3807b007e 0x13fc092807b019a) (w 0xe7a03dc03f0a02 0x13fc3ce850116ce 0x2ba0e8c07b007e 0x1b466b8ccf02fe)) (q (w 0x2be06380c5030a 0x74405781eb19bd 0x67c61f8183008e 0x1ec3ce839f024a) (w 0xfe01f84ff0a02 0x32d40c080c303a5 0xfe092807b007e 0x131a03dc33918d5)))) (q (q (q (w 0x33d2057c09b0d7e 0x49605780c3803e 0x1c0098c191811 0x90c183801082ff) (w 0x31743d2418186fa 0x74e1588d4a83a3 0x30fa0f5c6610fa5 0x14940c142218a4a)) (q (w 0x9b60d98842848b 0x4cc2d5850703f1 0x185a14cc03501ca 0x7e402b8df90afa) (w 0x2b42d584170532 0x4cc01580330062 0x113c2328c91006a 0xa6c2b6403381ca))) (q (q (w 0xe7c02383e31af2 0x7ec0fa81fd03fe 0x31f4229812b03e2 0x3941c6890f1206) (w 0x12342418509006a 0x11e01982d90b56 0x16ac28483d5134d 0xcc2468123008e)) (q (w 0x11c46c812a808f 0xcc241803501ca 0x6435640338b56 0x1e5c0d68750808f) (w 0x2c9c1998010815b 0x1c11c813281cb 0x1c405f41f9846e 0x12f40e58cb100c2))))) (q (q (q (q (w 0x1c40c3801311be 0x4c09f814511be 0x1c09581cb0266 0x73a038c1f9046e) (w 0x1c09581cb00de 0x141402b406f846e 0x131c2908cb0827f 0x4f4037413f827e)) (q (w 0x1be11b80070256 0x8dc14682ab039d 0x1840e5813f000e 0x1c403780670672) (w 0x1c099812b03f2 0x4ac19c80e5046e 0x73a030c237000e 0x4ac0e58061117a))) (q (q (w 0x3162030c237000e 0x4ea033c5a70842 0x1be1fa8139026e 0x1c6210833300f5) (w 0x1ee42681151d1d 0x39656280330ffd 0x1d52099c61310a1 0x5445e680590a66)) (q (w 0x21445cf8acf103a 0x45432b86d3121a 0x16209bc509109a 0xccc16480db00ce) (w 0x20cc39887790eaa 0x6cc0d881a7035a 0x26c2854067826e 0x6c42a806701b7)))) (q (q (q (w 0x4ce099881c80cf 0x19e3cd80671625 0x244440e8b9f10a1 0xe141c0804300fa) (w 0x4de48881328087 0x20cc42a82b90165 0x28439881af0362 0x824021819f026e)) (q (w 0x1b4c48686931b2e 0xdfc3cd81151d1e 0x1cc2059c84d0b42 0x14ec042854f166e) (w 0x1b3c35e88fb0812 0xe0c1c081151d1e 0x19c42e884d070e 0x168405988490f36))) (q (q (w 0xa02059c5a1045e 0x20741aa81379c4a 0x18f4349830f13b2 0xe1c10785410de6) (w 0x217405987eb0702 0x93c09b413d80ce 0x1504379863d027a 0xe0405987eb041e)) (q (w 0x19e033885d070e 0x27ca059cd930f35 0xc3a09bc3870702 0x382c42a413d93b2) (w 0xdfc3cd81a50366 0x212209fc19f1066 0xe046c9807b01ca 0x21744b886b90706))))))) (q (q (q (q (q (q (w 0xde20a2c8b5026e 0x1b4403d809b027e 0x4dc37986f10d46 0xa843cd834310ba) (w 0x1fac03388611066 0x1a4c3c28912827f 0x83c56c86f30c7a 0x218415083870702)) (q (w 0x1bec2fe41a780ce 0x18b42a782ff0b72 0x2164104820b0072 0x73e03388610f7e) (w 0xe4203823b1985 0x16e405a854f0e62 0xa14347807d137e 0x2184150830d027a))) (q (q (w 0x16340cf827100ce 0x1fac0d3885d042e 0xc3c14e862e827b 0x19ec47086370df2) (w 0x163433581cf027a 0x93c134821704a6 0xc00087bf10b2 0x19c43082a1069a)) (q (w 0x63f581a710ba 0x153c01c823d080d 0xb5c12f85e10bfa 0x234c138830d061e) (w 0x17a442a40038c6e 0x180c2c685130bc2 0x2d8c2a785b90bfa 0x1be400182090072)))) (q (q (q (w 0xdfc33d88e111a6 0x4f6138806710c2 0x91c05a80c50e61 0x1f401c8d25024e) (w 0x4f414082830412 0x19c43082a10002 0x219c0d3885d04e2 0x38a000c19f0fd6)) (q (w 0xdcc34e80030412 0x19c43082a10002 0x219c0d3885d04e2 0x5143cd40018fd6) (w 0xe4338603093a 0xe410487851231 0x257446980030a9e 0xde434c869d11c2))) (q (q (w 0x219c0d3885d0002 0x218441982a1027e 0x602f87eb00ce 0x2ca001c2230285) (w 0x212409b86f10dfe 0xe042d485ab10ba 0x43f580b38706 0x2d621388548003)) (q (w 0x2cc062c22f003d 0x609980010fd6 0x265c00040b387aa 0x6c4050873081c7) (w 0x141c42a80431222 0x219c104817301c6 0x243447d8ad90a82 0x1e6c03d86d30d9e))))) (q (q (q (q (w 0xe1c1c080b3109a 0x19c430885d0002 0x1ee03d879a8087 0x147a059cf470001) (w 0x2cc05a40e3946a 0x10c424806710c2 0x2cc368807a8167 0x1aec4b5807a826f)) (q (w 0xe0c488807d0812 0x4cc02188490002 0x1bc42a082090166 0x21741c08387026e) (w 0x1ee04d8adc8087 0x325c0f18d111a49 0x16c413083430662 0x19c09980b384e2))) (q (q (w 0xa4a000c0430002 0x184c40e4043856a 0x1684285862280cf 0x7840008805006a) (w 0x4de04d8a828267 0x2d443041338266 0x18840a640b58266 0x2d2099c001100a)) (q (w 0x212205ac13301da 0x440280b5006a 0x66a000c85100ce 0x1a8c486837906d6) (w 0x2d604d8d0c80cf 0x4ce192832f1ad5 0x10a09ec5a91811 0xcf2021c5b1043a)))) (q (q (q (w 0x1414131413f898e 0x69e197800a828b 0xd406d876701ad 0x87c1ee8622839f) (w 0x73c0f0c129063e 0x4cc05e803501b6 0x73e11b825b07c2 0x4cc05e809b03c1)) (q (w 0x3b2099c23704b6 0x73c09980d70afe 0xc8c6b540d787c2 0x35e12d80d7065a) (w 0x3b60b581691102 0x35c2099c1ab06d9 0xc141cf41cf85d6 0x35a0f0c5950af6))) (q (q (w 0xb9c0f840d78c6a 0x237c6ce8679092a 0x1d9c1f941e38732 0x37ec40541f98136) (w 0x4cc7248843033e 0x93c43a8345098e 0x30b4099c7a90eca 0x4a401588151ea6)) (q (w 0x364130808b01fa 0x7c41db809b03c6 0xae431826503f2 0x39242d5807d1395) (w 0x1ea408181ad0266 0x22640f18765049e 0x26c0158499146a 0xe640fc81f1076e)))))) (q (q (q (q (q (w 0x22c7a9881510c6 0x35c13280d904c2 0xae130826501b2 0xac0f084c70c39) (w 0xc5a015c23910c6 0x158401c40d78402 0x4a63108cc481b3 0x4ce40689d71839)) (q (w 0x1d7408481290116 0xcbc19f883b101a 0x5cc11e80d90676 0x93206cc09b10f6) (w 0x36606c888f0c42 0x36419d801b1e15 0x1cbc0d4879881b3 0x60a0e0c1c10ea6))) (q (q (w 0x1d5a0f0c33b0036 0x7820f1c79d1e0e 0x5c06641e1867e 0x15c0e98172819b) (w 0x1ea20e9c01b0486 0x7e63b288990a66 0xc4421c82d702a5 0xbdc4b8895d08f2)) (q (w 0x1e520fdc09b06e2 0x7ec407874f0a66 0x26c1b8891b0d32 0x1d4c299879883f7) (w 0xdc40fc81fb107a 0x4a40b941f98136 0x2e7419781f90116 0xa8c24e84d30282)))) (q (q (q (w 0x78406c809b0132 0x36619d801b03a6 0x427584e915ad 0x132c20784328253) (w 0x188402a8a1d078e 0x8b202ac09b079a 0x24c0e1840909be 0xe44f4825e8387)) (q (w 0xc4c16b820904e2 0x74e31b88d30622 0x264c1cf80bb184d 0x21c12040bb8136) (w 0xfcc1ad86af17f6 0x165418583eb05ce 0x9c418280bb009e 0xefc10a8318810f))) (q (q (w 0xfe4013808703e2 0xfec185806b07d6 0xc1405d83990b2a 0x16a4138809b1326) (w 0x1ae16c8494804f 0x40cd8e79032d 0x2ee26e8514810f 0x69a032c0650429)) (q (w 0x5445e641a7864a 0xe446a441e1959e 0x8d472341f9844a 0xbec524821f0056) (w 0x7e403d80bd009a 0xac1ae404d9a92 0x7ee2d58dd883f3 0x5fa0fec3bf0285))))) (q (q (q (q (w 0x85c1388595060a 0x300a0bfc5a90166 0xffc30d80fd05da 0x1ea41a2836102a2) (w 0x3d4c16b88150136 0x8bc2d6808b009a 0x13443181f302fe 0x7e417784c70056)) (q (w 0x28843b2417f8472 0x5b40cf8f530396 0x34341b083fd0116 0x122a0ffc7a9102a) (w 0x1d9407088990366 0x1a4428787411302 0x1fec7a983450b92 0x13440a88630116))) (q (q (w 0x8063d481f905ae 0x32cc14586450329 0x210a0cac0070b5a 0x21d402681ff0402) (w 0x1c1778477098e 0x8e40fc817f032a 0x7f2015c09b0056 0xac013c0270062)) (q (w 0xee452d402b82fe 0x5fe47685fe8063 0xb3448e81b90a29 0xac41641959132) (w 0xf94311402b94e6 0x76e04d81da8373 0x17fc28a82fd0251 0x22dc1e588d30db6)))) (q (q (q (w 0x2b3c55a89550cba 0x227c42181b303f3 0x4a20fec8ab102a 0x180c28a82fd07a2) (w 0x22dc46986db0bfe 0x4a60cb8aa10cba 0x18aa0ffc2e707bd 0x400242018002)) (q (w 0x82e0008630800b 0x13ca10bc0010c65 0x44c1421f8002 0x8b60008624844b) (w 0x2f02120c0010c51 0x470642438002 0x98e00087dc849b 0x24f2134c00108b9))) (q (q (w 0x404b42818002 0x6000806e812f 0x1452037c0ed0789 0x193c36d813902f2) (w 0x1bd459a865d116e 0xf32076c1b30206 0x5c419441798136 0x3e00780608517)) (q (w 0x2d22030c32703a1 0x16bc6f641d18036 0x35e2d680d68533 0xd22075c4a701d5) (w 0x121c0db429b8136 0xa60cf81bf0052 0x178c16f822d0449 0x52c12442258622))))))))) (q (q (q (q (q (q (q (q (w 0x377c3b2414b8b22 0x2ac0d981ab1132 0x210c3d4886302ca 0x7427582688157) (w 0x4ec09c851507a6 0x14434886510dbe 0x6b458a83111542 0x58c00040518206)) (q (w 0x65c4998515003a 0x19444c086df0276 0x1c12000c103035a 0x32c22f80f10c92) (w 0x7617e81ad0272 0x13ac1e8822504c5 0x24cc28a81630042 0x194c45b86e3032e))) (q (q (w 0xc4c17e801d0c9a 0x1c4c34889eb0c06 0x6b408180510002 0xce405340018962) (w 0x2c940cf88bd0666 0xce4408401d8a1a 0x1ea2010c3330d02 0x98409e405184da)) (q (w 0x32e1d981f0814f 0x127418a88ed0bf5 0x3c64c98e1d01fa 0x32c12b834b04cd) (w 0x7c41c5838903ea 0x29a09cc3e10197 0x4e40f881f50712 0x12f409540a78196)))) (q (q (q (w 0x7c2065c9931c3a 0x36fc379412b8562 0x15440578949038e 0x15dc3e386d90c3a) (w 0x22c10786bf1506 0xb5c1e488690256 0x7d41f080b70f6a 0x29c35881f1071a)) (q (w 0x2522057cb410c42 0x1f4c3a586ad0a66 0x16602c85090f9e 0x1f3c087844108f9) (w 0x79404680910416 0x67406a8444811b 0x1ab408a81c3072e 0x1b444c086a9011a))) (q (q (w 0x8cc143408d874e 0x83c379863d0123 0x32e04d80ca81ab 0x252472c808d0e2d) (w 0x1ed420280d50196 0x7d41c58ad307c2 0x1ac4057808b00be 0x23612781f1014e)) (q (w 0x93c046867f0121 0x1ac41f087b5041e 0x2b4c202808b014e 0x7c41c581f5015e) (w 0x7d44a08c5a811b 0x2bc04687d30716 0x2bc21e408d83e2 0x162048c1f1011a))))) (q (q (q (q (w 0x23442580910a0e 0xac45a0405983e2 0x5c0f88059011b 0x246713800080b3) (w 0x46a053c2070525 0xaac61f40af8482 0x362c03840d5855a 0xdf415b80d516b2)) (q (w 0xdda038c19f0672 0x1e5a08dc123007a 0x2d34625412b95ee 0x6b42868b25033e) (w 0xcd417241398472 0x14345928b270272 0x131c6fd413998ba 0x8dc04d86bf114a))) (q (q (w 0x7bc3af41398272 0x1e740d487328277 0x5960cf837c827b 0x51400680170195) (w 0x6040c340cb846e 0x34543e9418180da 0xb0c6bf840b0302 0x5ec4894181857a)) (q (w 0x93c01388971852 0xa5c11b81811702 0x32c6bf87a50206 0xaf4161813b0116) (w 0x67c0b280cb0d5e 0x2d409c82370292 0x180c24e8ce48197 0x1544189895d0e16)))) (q (q (q (w 0x1e3456e8787041e 0x52404d81a10206 0x18409c813b046e 0x5ee05a808b0196) (w 0x26c25c8cd91501 0x26c0bd818199ca 0x6020bdc0cb00c2 0x26c54041818136)) (q (w 0x67c3f6817a8353 0x1ada0bdc0cb00c2 0x5ec73f82c91c06 0x6040d0877b0352) (w 0x4ec0cf80cb00c2 0x13ec35b40618272 0x4e409d813d033e 0x148c0308b25036a))) (q (q (w 0x67c04d8061164a 0x32e0cf88f900c3 0x18209cc33900c1 0x1cf4339413b9726) (w 0x4ec09c8333057a 0xccc55b413d80c2 0xaf409c8061027a 0xccc03041398276)) (q (w 0x5c00c879c8277 0x11a00cc00d0026 0x2f7c030811f001e 0xdf2007c0cb0272) (w 0x124a08fc72904ea 0x5403b80fb1a32 0x47c02380e90672 0x26c0c5819100ba)))))) (q (q (q (q (q (w 0x4e45ef8061033e 0x325202ec13b0196 0x126203bc4c10246 0x47e04d84c107b6) (w 0x18408f83390095 0x35fa025c00f0272 0x1aba00ec2bf003a 0x237c20081870816)) (q (w 0x2f7c02e8019029e 0x1840cf800f0096 0x2fba08fc0cb0272 0x1c4263809b0b56) (w 0x2e442008187023e 0x12c0a784c111be 0x2f7c030819f001e 0x17406581390032))) (q (q (w 0x26c1dd8452801f 0x26c1dd849911be 0x1ca415f8cb10246 0x3c06581390032) (w 0x3e0cf837d00c2 0x11a00cc2c50039 0x592008c00b0022 0x32c09c813b0032)) (q (w 0x9bc4db89568033 0x1abc00ec3390d1a 0x1845ef813b001e 0x11e0658139033e) (w 0x11c00e81b1196d 0x32c09c8bdf0276 0x3e030800f033e 0x364400781250c39)))) (q (q (q (w 0x640cf837d0672 0x32c09c804700e2 0xedc4ee400f80c2 0x1d4039839f0016) (w 0x3be405f4019801a 0x8840cf809b007a 0x914007819f0136 0x76007819f0136)) (q (w 0x3c0cf809b0489 0x13dc0c28076808f 0x62025c00d0a4e 0xf408d814f01ee) (w 0x11c091804b187e 0x66007819f003a 0x26c00c8525037d 0x225a00cc00f033e))) (q (q (w 0x3d40c8401d8c3e 0x31c0aa82c70016 0x237c03a819f007a 0x12f461f81bf001a) (w 0x632023c00f0032 0x2400383e902de 0x6fc03a819f017e 0xeac33d404b987e)) (q (w 0x1f42a8820f050a 0x17403d801c80bb 0x11c055804b0292 0x130c1e1809b098e) (w 0x27404580c7052e 0x67c01e80bf013e 0x6fc00688df00ea 0x6425e800f187e))))) (q (q (q (q (w 0x6dc0a281c08033 0x3c00c8183007b 0x1fc414a4019801a 0x1c4435740478526) (w 0x264c535839e8097 0x14444c405d8136 0x186109809680a3 0xebc038c0330921)) (q (w 0xf2039c09b1452 0x714007803d83c6 0x3c02580b9001e 0x1b4263818c80eb) (w 0x67c04d816b1db2 0x3cc0ff406d80ea 0x640f5827302d2 0x3340df818300ea))) (q (q (w 0x1b461f4019801e 0x6600781bf0032 0x64007803d0172 0x662ca82f4801f) (w 0x26c24c84810935 0x8ec123854a807b 0x26c1518d0280db 0xc94725888080eb)) (q (w 0x278424f832080ef 0x26c30c80770046 0x186c4758023879e 0x340c03a849d14d2) (w 0xa8c01140758136 0x36e41978077867a 0x26c681809b06e2 0x1dc3578075094e)))) (q (q (q (w 0x1d604d8d0301b2 0x281203bc529143d 0x6c03a40978956 0x2761fa821e80eb) (w 0x1e2a04fce890115 0x2ae21f851109ce 0x66c1a9817702cd 0x1c5422b890d14fa)) (q (w 0x17842ff822b18f2 0x4143fe843906b6 0x1d404d8d130a66 0x5840ae80608173) (w 0x10d45678b8f1ac2 0x209421b81330aa2 0x37cc299888f0f9a 0x2e40808e5519ea))) (q (q (w 0x17c06d82f7080a 0x76c04d837107ae 0xd5c4b3406180ea 0x19741d08acf095a) (w 0x188413881d317ea 0x37d418840b98212 0x2fe38a870b0d26 0x17845bd85511a91)) (q (w 0x40405f85ff0c06 0x30c29988250172 0x2e608480750136 0x3952063c27117e9) (w 0x1841eb89390172 0x18604d81db06e2 0x31a05cc27100c9 0x119c38440c78c42))))))) (q (q (q (q (q (q (w 0x75c505808b0142 0x2c3c0f0808a8197 0x32c299888f086e 0x1a41d080c70202) (w 0xec3448df3095a 0x1d406d82f701ce 0xd3404d837100be 0x1e6201dc1db00c2)) (q (w 0x7c41d40cb803e 0x76c1b880cb0a66 0xee01d80610136 0x3c6c32e85390fc5) (w 0x31c44b87a5159e 0x9ec23c83a109c2 0x42444486130d12 0x1d401d889d101e))) (q (q (w 0x26c0ed837100be 0x1860f0809e8077 0x6b404d80c30305 0x7c0c1409f8076) (w 0xec04f809b0d5e 0x2ac3b4403b8036 0xec03a809b0eb6 0x2ae0ab8392813f)) (q (w 0xa6c18885e102fd 0x5441af836105ae 0x1d44055874f0252 0x1d5c3b0809f0c26) (w 0x389c3a3809b0ed2 0x1d601d80750eba 0x142c03a803505ed 0x1d4c04d875f05aa)))) (q (q (q (w 0x1d600d803b0e92 0x26c03a801f11d5 0x824189403b8076 0x8c0b9406780ce) (w 0x36401d82a3067a 0xaac06b40238076 0x236c444403b846e 0x4600a801080eb)) (q (w 0x8dc310817d01bd 0x5601180570572 0x8a04fc3230045 0x6ec41840ab866e) (w 0xd3c17140c39002 0x39544aa81150376 0x30402d83d7006a 0x30606d809b1b72))) (q (q (w 0x268a033c69300cd 0xa62021c0430822 0xf1c10e865b048e 0x31e04d82711936) (w 0x39ba033c62100cd 0x1b4c3718c3d09b6 0x3aec08a81f900ce 0x200440d88291062)) (q (w 0x8c02b805f104e 0x76c309809b1b72 0xf2c22b809c8197 0x1b8c23d8c3d1cde) (w 0x224c01b80670da6 0x222c444880d0d56 0x8c02b80cb1076 0x3040b8809b1b72))))) (q (q (q (q (w 0x17cc1e3406783b6 0x27606c809b0156 0x33d4025817300cd 0x37ec12581a280cf) (w 0x8c02b80db018e 0x108419c83c68157 0x19c19980228183 0x8c19c8014818f)) (q (w 0x5606380670156 0x223c21a81070e71 0x5401180570c26 0x26c03382370186) (w 0x26c06380c10d5e 0x5cc033802300ae 0x47405183e0802b 0x55c17d804706ba))) (q (q (w 0x1884113809f017a 0x1a2023c0230136 0x56c14640678136 0x3bb412a82af0452) (w 0x15c021804700ce 0x19e06d80150046 0x26c31081df014d 0x2ca034c02300ae)) (q (w 0x8c02b801500ce 0x54138817880cf 0x12940a881f8813f 0x198434b87cf0f6a) (w 0x3741d18d6918ca 0xf1c12a82af0452 0x1884021809f1e76 0x17c06d804706e2)))) (q (q (q (w 0x26c0118057002a 0x1b410d406780ce 0x1b61bd8621077a 0x8c02b80670165) (w 0x80c1d14067802a 0x15c04e80b28147 0x19e03380150046 0xcc0b68e3f00c5)) (q (w 0x24a41b2855501d2 0xce011820508ee 0x5b204ec2551101 0x18c1188e351ad2) (w 0x18841e38255013a 0x132a019c0330136 0x36c019826102b6 0xce00a802300ae))) (q (q (w 0x9e430c40a780ce 0x15c00a825506ba 0x8c413b80550046 0xf1c12a8621013a) (w 0x5403383e70136 0xba055c02300ae 0xe3c26580a51e6a 0xbe0ba806300aa)) (q (w 0x19c05380db0156 0x1560118057002a 0x20f431082550ddd 0x8c02b801510ae) (w 0xaa439d406380aa 0x10c034889906f2 0x27c0318eed043a 0xa442d88b70d32)))))) (q (q (q (q (q (w 0x20f404d887d0f06 0x11c40787a51112 0x8c02b801501b6 0x30fc3f7402980aa) (w 0x2cc32a82970576 0x20f4051837b02a2 0x11c407811510ae 0x8c02b801501b6)) (q (w 0x1543d2809b10fa 0x95411440438052 0x10c1d18d7f0816 0x15400a802300ae) (w 0xa4036802901b6 0x215c00a802300ae 0xcc014c0db00aa 0x4544bb8ace8067))) (q (q (w 0x203c06a820905ae 0x2741188df906ba 0x35fc0a8840b04aa 0x1e9406d86210746) (w 0x541f3809b10fa 0xcc017802300ae 0x8c02b80db0052 0x7a011c055002a)) (q (w 0x5600a80230136 0x8e29582170dd1 0x343400ac01b0029 0xa600a8b128037) (w 0xbe08a807b1b71 0x2b72019c9530a3d 0x254c3864043802a 0x34e46fd8c54808f)))) (q (q (q (w 0x12740728eba80ab 0x18e0148d4880af 0x2fec03186131e09 0x18e02780291e22) (w 0x18a018c03101c9 0x1b7405d4067806a 0x15c01781d30252 0x20a44188801104e)) (q (w 0x17c027806700c6 0xc62d7803080af 0xdd202bc61300ad 0x74c0cb869d06a6) (w 0xc46dc8037086e 0x20940278271005e 0x15c4068893111e 0x24e4014806300ce))) (q (q (w 0xa4027804a8053 0xbe00d808a8053 0x209a018c1d30d39 0x1f6a02bc8311cde) (w 0xbca033c1e71232 0xa22034c4710606 0x734168406d802a 0x26e1ca814680f7)) (q (w 0x39bc37186a31579 0x2761eb81371b72 0x209c27e809b00a9 0x317a02ac81f013a) (w 0xc6c5a0409d806a 0x16ac4878ed90982 0x27e00a84c71686 0x1ee4079818901f5))))) (q (q (q (q (w 0x20842d5890f1db2 0x1b2c55b8045084e 0x32dc0e4809f1142 0x200400084350ea2) (w 0x207c1458151013a 0x15446b87b71052 0xf5c02d882509ba 0x30f44004045802a)) (q (w 0x1b6c4108971006a 0x36e475d8e6f084e 0x235c1eb850d008a 0x209426e84e100aa) (w 0x26fc50a404580b6 0x1cb415483790d3e 0x30141eb881f028a 0x1b0204ec4fd0052))) (q (q (w 0x22c1508d95119a 0x5401a8d0d1042 0x127403d84188147 0x28c40081150f16) (w 0x209c27e809d1b72 0x138c02a88d7008a 0x16c41284dd09c2 0x540148c0507ae)) (q (w 0x1561a88e96808b 0x4dc4478035031e 0x126203dc0150c26 0x1ba424e852b1d82) (w 0x22d446982430c06 0x1a6434e80fd0222 0x1ec0248375141e 0x17c09b888f0aa2)))) (q (q (q (w 0xd5c0148c0507ae 0x5430987cd06a6 0x24c71289ec80f7 0xd4682818f0116) (w 0x283a051c01506b2 0x223a024c0490d56 0xd4051818f00aa 0xd5c1a9807b0092)) (q (w 0x11600a80450c26 0x3c52024c6db1cdd 0x170465b83f10582 0x3bc0038429051e) (w 0x542c785a1006a 0x14ec263825c800f 0x1b5c5b3854f0a3e 0x1c4138301131e))) (q (q (w 0x2f740cc865d0dda 0x19468285290116 0x20c440f85a10b1e 0x5401a88211056) (w 0x22c5ee8e9e800f 0xd4003882d1a1a 0x545414007802a 0x36e475d81f880f7)) (q (w 0x18742ca80e28147 0x1062052c015098e 0xe9c4b78bcb01c2 0x209c0528db9022a) (w 0x20ac40f88210eda 0x29e41680071002 0x1d4449880ed0001 0x641887b71052)))))))) (q (q (q (q (q (q (w 0x112451e8ed903e9 0x27c281869b060a 0x27e00a88df0a1a 0x2ae00a899f073d) (w 0xacc086844900d1 0x237c04f80ab05b2 0x542d58b050142 0x27e1d5869c80d3)) (q (w 0x1a4045820f1236 0x1a62a88435196e 0x207c28680010146 0x200441288311052) (w 0x1bd41068b348003 0x1edc4148751004a 0x12f403980328143 0x207c04e87750142))) (q (q (w 0x441385511002 0x20c403d882d014e 0x17c022882b000e 0xde2000c0150052) (w 0x1a6417c8e23054e 0x197445b82e311a6 0x36e45678955022a 0x1ec41685510002)) (q (w 0x20c441580071002 0x17c01488290f6e 0x131c10a4001808a 0xce1ec8a32800f) (w 0xebc5ce806b073d 0x169420f803d0296 0xcc36b403d802a 0x2d404540338b1e)))) (q (q (q (w 0x2fec003804d06a2 0x1dc36b404d806a 0x1546a4406b80ca 0x66432e86ed00d6) (w 0x301401a8bfb074e 0x24c74b4055802a 0x2fec0268db900aa 0x352201ac015006a)) (q (w 0x17f422d83671b8a 0xb3c3018375157a 0x22dc14b88d30d32 0xf5c0cc80d30cba) (w 0x136309888b0f9a 0x23ac6dc809713a5 0x3c9c35780e1014a 0x2140458cb71e56))) (q (q (w 0x184c4298bfb0126 0x301401a8e55009a 0x17c02280010052 0x3f401e86aa80ab) (w 0x2af434c88b7032e 0x1ae05f8602807b 0x214c034889b1946 0xf5c2a88e550c26)) (q (w 0x1de52582e280d3 0x1abc51484bd008d 0x3f44298c0500d2 0x184c72a80771136) (w 0x352403b86ab006a 0x13403e8055007a 0x301430980351caa 0x11402f80290002))))) (q (q (q (q (w 0x237c513839e8003 0x600089388053 0x3843a840358096 0x377c1e0881f0e5a) (w 0xd400a8cb711d6 0x40d581af034a 0x88c68840019272 0x1c7c0e58020806b)) (q (w 0x5453080628043 0x11676f8878807b 0xce400882b718b1 0x460cf86810666) (w 0xffc0ce8355123d 0xccc19c8c548097 0x6c43968b27009b 0x274202ac12b015a))) (q (q (w 0x184c6a4805b16c2 0x1b465b406380ea 0x2ad41d08ca1086a 0x35241178db9006e) (w 0x203444481730b5a 0x18e11b861300c6 0x2aa011c1ed0045 0xa1a034c07d1216)) (q (w 0xf5c4eb8551117e 0x64c0118c051a92 0x8c684406d8222 0x154418a808f0d1e) (w 0x35241eb89d7072e 0xd640368077980a 0x18440b0815d06ae 0x944011406d8c26)))) (q (q (q (w 0x1bb433e853d050e 0x1a40cc865d0cbe 0x15440678ca10b56 0x1abc1eb889b13ae) (w 0x36e44c98c051a92 0x3f408a810b0222 0x22c03686130c22 0x5411b803d00c6)) (q (w 0x2162138d7080d3 0x23c04482db0045 0x154402583150a7a 0x30146a483d713ae) (w 0x65c32e86370dda 0x22c11b806d00d2 0x184c308803d00c6 0x2f7a011c2371caa))) (q (q (w 0x67c6d640218042 0x6b40d8802100c7 0x1dc04540218046 0x46408a803d0042) (w 0x184411b8149001e 0x5740b080230c26 0x8603a835906ae 0x16b403180111649)) (q (w 0x18e01e888c8023 0xe8423d89a51361 0x35241eb8037083a 0x1f40498bfb0b56) (w 0x454031820f0096 0x8dc0a4800f0232 0x44045802102e6 0x4600a80230c26)))))) (q (q (q (w 0x542d080330931 0x540a58173173a 0x275c049804a8043 0x8e3098e5517f6) (w 0x36e2008c07b0021 0x1343a8403397a6 0x20941178db90a66 0xec2d68011104e)) (q (w 0x540144037807a 0x18f447782868053 0x93c294853d0de6 0xa41f581fb153a) (w 0x20b42a8881f0b56 0x22c10781731062 0x33c01e882b006e 0x4546dc81030ea2))) (q (w 0x3f411b80111002 0x44413876d002a 0x237c03880288077 0xa600a839f075e) (w 0x20a43a889310121 0xa2025c8310f6e 0x1362d58a9d060a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136352328269855),(1,127006881947783),(2,1805962143481282566),(3,16174997710),(5,98967590600839),(7,1761313),(8,1008912431885803551),(10,223),(12,16711909581),(13,175),(14,1035951072483262497),(15,14362878139),(16,72846267102443046528565398),(17,4665464296357835266842431754289174),(18,1013393482733314071),(19,15503908999),(20,7933054828629255012505),(21,16107888752),(22,8486470661638617948224),(23,46),(24,1445782482099560470),(25,130855776763990),(26,1040430481513177223),(27,1008912431886753823),(28,15571148966),(29,8855446067812470349847),(30,1892538),(31,132506185343009),(32,1116976276444995614),(33,231),(34,9150512885652033036366),(35,1013428677307334850),(36,15200662105624071036960),(37,5030498141342988650166844704153622),(38,1017931727178842265),(39,1892577),(40,1080987068757049377),(42,7121280935312784367647),(43,871584749322702885673759096864),(44,107213860454534),(45,102265050619931),(46,968390482211733654),(47,115),(48,708158222963393784590958321686),(50,16175087822),(51,11142914320168420458531),(53,299612924825264706473743867926),(55,102816619511965),(57,1013428677844263113),(60,123707273224246),(61,241),(66,69520835506116806979215399),(67,1002817873374779577945752330262),(69,1425454),(70,878298144403701894),(76,16711876777),(77,1117025213840113833),(79,11843354688057961275430),(82,123709488218306),(84,27505091709235301881978902),(85,71939019321899065150029966),(87,212942008510136900825406062598),(91,15168323762),(92,16175128782),(98,15973490875),(100,16174653495),(103,118211795427478),(105,2398292919958622126094),(112,123708078497937),(117,31133418915283602346598425),(120,4503227305167161888388241458348070),(124,15101296856),(127,16376406221),(134,14430150834),(137,136903694647468),(140,14362001441),(147,136355549880457),(151,1116998822540869784),(152,98968060395688),(159,16711868622),(160,1999043),(161,15503769766),(164,12214255649),(166,14899699895),(169,16711827634),(185,2039994),(193,123158188458017),(202,106394327572166722704310384),(210,12886179873),(211,136901479989383),(220,122058341539987),(222,15100780689),(224,105563317993505),(231,69520835506110756309753871),(232,132506252288160),(233,1896142444836610070),(247,123709487775768),(249,873796743799586950),(250,124804368777350),(253,13893214378),(254,2765619107595204950145381918234197714673066010),(256,1787947744971800582),(266,1974492),(268,15101264032),(282,12550856877),(283,1581239),(288,1769933346462318598),(294,14942074387581001416719),(297,1342104577746755594),(300,5030631862445970836595770831593519),(303,16376414386),(312,1892579),(313,873801144060690566),(319,15101075613),(320,30226687643573136355033104),(328,1040449175492542598),(337,2040053),(338,1117025213303406744),(345,2007253),(361,299615645646426766220475121711),(366,2040034),(368,11289920815357093109778),(374,16443400371),(376,124258908332215),(379,117659959230487),(381,102816619479190),(386,15168364757),(388,15168348338),(398,15168086194),(400,136903292051637),(405,41210936217151951820151936521968410656),(408,15168135349),(414,2040028),(417,2040039),(418,1080977167783157775),(436,2040044),(438,23878314290927109606203414),(439,8486344547653704138886),(440,14362787926),(461,911198830801286066893874798640),(468,2039981),(469,15532703502799871598630),(470,1121530462735114434),(481,1117015865776078881),(484,16711958738),(491,1523832),(496,6899906536317224304774),(502,16174817425),(505,124259243876499),(509,130857051988138),(513,8301904116411758010391),(515,71939646596776408078729384),(529,1396172513025056790),(548,999917329071677587),(571,12550840499),(578,31435871731116144691896351),(591,121510397894811),(593,8596943934656338837640),(598,12618009843414642122777),(599,1017930077911449794),(611,14832820430),(617,1008925627905581208),(661,23757471843),(671,1693419987324903511),(678,113648177709826071799431264),(683,1013431974969450649),(685,69521130654015935863848974),(686,13873068562588793446430),(797,34154552728566677006180377),(798,3547439),(830,3481903),(836,849263441162063704976221536281),(841,3547447),(853,963870381855465495),(863,1818831),(866,9150666047630171045977),(876,1080944184179867760),(879,3514721),(891,31132754688364167534207001),(950,1080977172749623354),(997,113648177664763679797346358),(1008,10470252679),(1019,1121515617918664857),(1101,819738701105192983),(1111,1080969473349263407),(1115,3383583),(1121,9150621011627119288416),(1126,238048629882912),(1129,3449209),(1130,1597626),(1136,3383599),(1141,12483493912),(1144,1013423728632537241),(1145,4464580496829713006630),(1148,123709487841433),(1155,14508844018487257410519054),(1157,122059683897486),(1158,3547423),(1161,11142297321521979711530),(1164,11142342363015744405542),(1165,1441214007527989280),(1170,8191322754810400415879),(1184,132507124908234),(1198,3383607),(1201,29319661151887798518988831),(1204,157783609884694),(1208,3383639),(1215,9150593984536427307062),(1241,2398292919958622093326),(1247,3481969),(1252,1441187618040840209),(1271,4464580488581160943638),(1279,2398324455052759318560),(1292,132507124957233),(1306,1013429227600052418),(1312,3837386676579804241942),(1334,6715263390866586460175),(1347,2029367045683685801998),(1371,102266662387880),(1383,10551929453568162258970),(1394,9150404799260976144438),(1406,1117025214578606280),(1415,36574175471422335386771488),(1416,72846562344876531941646368),(1457,1071983720075436198),(1482,869297543158374545),(1486,132505715441858),(1495,1080977172481187894),(1509,927843787484307514),(1524,10551947455322220896270),(1538,15436562534),(1540,71939609680754869359984774),(1554,71939609680763667063554191),(1556,8486511180284925698087),(1561,1080977173152276544),(1562,1080987069697228864),(1566,12617969311018801094687),(1567,123158188392481),(1568,131956429406238),(1569,1080987069697146934),(1608,121510397894802),(1611,130857051840685),(1615,1013431976378761369),(1624,131956429406352),(1646,111225640025577860217970735),(1655,1071980969685639307),(1658,1523742),(1665,1117015867252736089),(1670,1818799),(1672,98967590600871),(1673,15503081502),(1679,927841582420713487),(1688,819740354534367366),(1691,1974448),(1697,124806650757288),(1700,16107651184),(1711,1035941169831927838),(1712,4464580488031405129753),(1720,8486430115490425069607),(1727,1008905284121591904),(1735,9150620988537844391975),(1739,1396163716931960863),(1746,2398288416358994722833),(1756,14362820694),(1789,1802421),(1794,1085495067438227601),(1805,1933493),(1810,1974321),(1819,3209981187697836023822),(1831,14508844000472858901004305),(1834,12483739702),(1847,12987052816778924843040),(1860,10551893420373096783894),(1869,4868332964280764696585928882896943),(1885,9150593984536695742522),(1889,4169256920475211399182),(1900,122059683405963),(1904,5030631864864080928423537819074694),(1943,8486322008206566809616),(1946,1022419930287661190),(1950,86441110935733452277014553),(1953,8855446074959766757533),(1961,8855473083357954695207),(1962,72544035498842526474166311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576210 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x15a031c6930845 0x36e475d847909b2 0x1bcc29e8529009a 0x12c03186d30dc6) (w 0x5cc413881f104a 0x12e415808b041e 0x1544413803b0eda 0xdc0b98831105a)) (q (w 0x4441582371002 0x444138055007a 0x4540108db88077 0x8dc400881f01fa) (w 0x8601e803b0022 0x38143968a191c9d 0x83c010804b0a9e 0xf441580370116))) (q (q (w 0x168400882371002 0x1c6dc40218076 0xec11b8801022a 0xdb2025c0110042) (w 0x12c01b808b041e 0xf441580211042 0x8600882371002 0x840d883ed0e59)) (q (w 0x4601d8011104e 0x942018c9f1b71 0x8dc4008011022a 0x25a40434021802a) (w 0x14f429586e7104a 0x22c10780630de6 0x20043db805f1a1a 0x5cc4188551046e)))) (q (q (q (w 0xf441680211056 0x100c47c4021802a 0x8dc72a86ab1136 0x12ac01940258022) (w 0x16ac47888eb00d6 0x8dc72a80250022 0x1544010861310a6 0x352401e8c0507ae)) (q (w 0x9fc02d80228067 0xf411b8d0d0116 0x5430980250022 0x2ada010c0210066) (w 0x163c064809b1c36 0x8400882371caa 0xe2c4a0402582e6 0x842d08025071e))) (q (q (w 0x3840118bca8043 0x83c6b088eb11e2 0x154402d801b0116 0x30146a483d704fe) (w 0x46408a8011007a 0x8dc0108149001e 0x163c0e88afc8037 0x67c008803d0036)) (q (w 0x4646a81730042 0x6e04a82410c85 0x33d2010c0150d7d 0x5420d40118022) (w 0x9600a84488047 0x242a019c0151249 0x5476c4037802a 0xf600a85568077))))) (q (q (q (q (w 0x6e2025c0150299 0x540784055802a 0x15e0fa8ee0802b 0x101a02dc27d0595) (w 0x9f4604406984fa 0x1b613e836e80d7 0x162038c08d0115 0x46202cc00d0026)) (q (w 0x1ec6584075801e 0x440008cf480ef 0x4606780288003 0x21e1d483370225) (w 0x62045c0370155 0x6604387f70a02 0xca046c0370021 0x8fc03440338776))) (q (q (w 0x9c42d481270072 0x23e11e8d1080d3 0x1622011c07d0045 0x1661c7838b00b2) (w 0x97a048cc910679 0x2560a081f503e6 0xd34000c1730001 0x2760628000812f)) (q (w 0x2050c4770001 0x99400040a384b6 0x2ae1398000814f 0x2056c35d0001) (w 0xd8c00040b386c2 0x2ee04b8252816b 0x205ec09705c1 0xbec00040bf85e2)))) (q (q (q (w 0x30e19080008183 0x2062c2350001 0x1b400040c78662 0x32e79a800080db) (w 0x2066ccef0001 0x325c000404b8096 0x35e1f0800081ab 0x204bc0970d11)) (q (w 0x7c00040d987e6 0x36e5ca8000803f 0x2037c06f0001 0x184000405580aa) (w 0x1863498d968003 0x73a06ec1bd0381 0xa8448c82831226 0x36e0ea80da81bf))) (q (q (w 0x19e0f480670f75 0x2ea071ce251365 0x15ec05a40e58cee 0x16ac1f780cc81cf) (w 0x3a66b88312819b 0xb7405580e70c31 0x29c05940e78546 0x246c0ca40e781ce)) (q (w 0x65c45b86990db6 0x310407381510196 0x60c61a82dd005e 0x1d3a065c13f05ee) (w 0x2a1c2ad880f01d6 0x26424e8e9b0126 0xa8c30d834109ce 0xdc417b802f1882)))))) (q (q (q (q (q (w 0x54c16b80c30306 0x240488343027e 0x1b2004c13f0196 0x15409f81a7025a) (w 0x1560178043018a 0x30c2bd849f0169 0xcf41a086190142 0x1b616e82a30132)) (q (w 0x1b400484d31739 0x1b41d68055027e 0x261518055027e 0x16a413883b500d5) (w 0xe6c2a64055805e 0x1a7c46989bf00db 0x30d4150891b0d3a 0x16342ca839f00aa))) (q (q (w 0x186c30e85e10566 0x24263802b005e 0x163403640918306 0xa8430d861d0bc2) (w 0x1a7c4df869d11a6 0xbc0c18c351236 0x240488027098e 0x347c0cd406d8056)) (q (w 0x11ec369890d00c2 0xa4403582090742 0xbc2d482711a26 0x38da030c37100be) (w 0x2461a288151ea6 0x96419584270f52 0x21e204cc183186a 0x24343858e890c06)))) (q (q (q (w 0xe8423d86d312e2 0x88c01c81430a9e 0x18406380d50016 0x2642d482711a26) (w 0x1b41b882f71a06 0x60c004805f005e 0x1d4c07588408017 0x1863cc883d106e)) (q (w 0x12b2036c09301c5 0x1e546af87ad012e 0x21e204bc7490f4a 0x18404b806d1622) (w 0xdc417b8d030172 0x2c2d0858f000e 0x2402f802f0306 0x20dc37b8840800f))) (q (q (w 0x18ea005c7991006 0x17842ae8f3d1ae2 0x127451a87cb01fe 0x234c34c88b7009e) (w 0xbc007891b0d3a 0x7bc00584c701f2 0x24003804f001e 0x8540154061805e)) (q (w 0x1d4a030c4c700c2 0x3d544d9400b8016 0x114572809306da 0x24c07440418082) (w 0x1a644d9895d1a3e 0x116048891b0542 0x1ea43d38b0f0f59 0x2e0058041008a))))) (q (q (q (q (w 0x772020c0dd0349 0x386c27e8d430582 0xa942e0821901f2 0x16842c7809b00ca) (w 0xdc417b80410016 0xbc003804f00c2 0x1972003c04b0012 0x20dc423800103a6)) (q (w 0x602f8d131006 0xa8445581d31029 0x24c74489b30cba 0xc448d4009805e) (w 0x2443a880910f2 0x17c689802f0002 0x227446183aa8003 0xbc4078c29112e))) (q (q (w 0x2e2d5808a8013 0x1aa003c021000d 0x12bc1d88b63006a 0x9c418e830901aa) (w 0xc62d5804b005e 0x2ac09883bd0005 0xc406380cd01aa 0x1f82001c5ab04e2)) (q (w 0xbb402e8d311e86 0xacc09780b3015a 0x186c6fd85950aee 0x4fc03d84c70c3a) (w 0x1c11b809d003e 0x1c052801e8063 0x21c003c0210062 0x3d4c08a836c8063)))) (q (q (q (w 0xd601787a910ea 0x454017895d0845 0x1fdc2ca83688083 0x2a022c0070062) (w 0x29c1fd400b80fa 0xc1402a8057073e 0x16a4138802701b2 0x344c08a8000804f)) (q (w 0x9c1b8800300be 0x602280031886 0x1bcc03180fd0119 0x13401685290a7a) (w 0x83c2a880071866 0x39ba013c02f1082 0x1b4c3718c3d09b2 0xdc408a84a500c6))) (q (q (w 0x211c420883b004e 0x40178803107a 0x25740744027808a 0x246c4d986990126) (w 0x434014402d8542 0x257418882d7006e 0x246c4d9869900fa 0xbc1508007005a)) (q (w 0x15e0428ec280ab 0x15c044824d01c9 0x19c06f839b04d6 0x1a7c4708009137e) (w 0xa8448d86990d3a 0x8c1414009805e 0x93c48d869911c2 0x16ac00881fb07d6))))))) (q (q (q (q (q (w 0x15407e810b0012 0xa840008045000e 0x2272004c02f004e 0xbc1508d8f12c6) (w 0x223426e8e6e8047 0x10436f8acf112e 0x246c34c86a1116e 0x400483710046)) (q (w 0x260178027008a 0x252011c2a11365 0xa415980250076 0x2c3a012c0070066) (w 0xdc012802992fe 0xbc011807d14da 0x84405740239032 0x1bcc0b1815f0a7a))) (q (q (w 0x4d401788cd120e 0x7ec127800b000e 0x13406780110a52 0x204c3d9800708e6) (w 0x2ebc011802901fa 0x203440988190aa2 0x9c1508009101e 0x260228001005e)) (q (w 0x246c1078551013d 0x1e643ca87a70f5a 0xbc00080450012 0x137402080488013) (w 0x2264451837103fa 0x205445586c5111e 0x2402f87a90056 0x1ec02580450002)))) (q (q (q (w 0x1c26780308003 0x16c2e040098002 0xbc2d0858f0136 0xd2005c00701c2) (w 0x4608a802f005a 0x22ba005c0c90015 0x19f414282971a6e 0x20c3bb8be90cbe)) (q (w 0xbc070872f007a 0x210441d820f000e 0x4027802f1006 0xdc400580108047) (w 0x24000804f014a 0x272439540098046 0x2fa445b869901c2 0x203403c8d1f0ee6))) (q (q (w 0x4003802f0012 0x1cc02340098046 0x1c82005c007097a 0x369439c8f2f0152) (w 0xf40058371022a 0x13c003802f01c2 0x2600080230012 0x1cac536829f01a5)) (q (w 0x564017800701c2 0x2440680790ee6 0x2ea004c0010046 0x1a1433a80bd03ee) (w 0x1fc06880050402 0xa1448983130102 0x27fc34c88e112ba 0x384391829f1392))))) (q (q (q (q (w 0x1e643c78001000e 0x17c68987a7041e 0x12c01780090f2a 0x1600c80068003) (w 0x20f400180b91865 0x83c2a889ee8013 0x2e08a84a5005e 0x462c7803f0c39)) (q (w 0x20f4004800b0039 0x14400283c300ea 0x2600081a50022 0x9c401c8c250945) (w 0x31c6bf823d0b52 0x16a4001806901aa 0x3c0cf802f04e2 0x6940088005187e))) (q (q (w 0xfdc14040038002 0x1a3c25089bf19ba 0xc4c4f78485074a 0x7461488c31482) (w 0x240d988950006 0x52461f80b1022a 0x14400283c300ea 0xbc00081a50022)) (q (w 0x244c029801a8007 0x43c1d3863d050a 0x27bc4798715022e 0x129410785510a7e) (w 0x344c3d287a70542 0x144001878f0f32 0xbc00283c30022 0x30fc058805f034a)))) (q (q (q (w 0xe00080750292 0x1c08e812101ad 0x304191808e800b 0x1bc05380a3000a) (w 0xf40034005800e 0x40d280050006 0x406d80768003 0x7a001c021000e)) (q (w 0xc00381d911f2 0xe1c780018002 0x2002c00d0001 0x4c0004007871a) (w 0x2e00b80008013 0xb4c00a801f1069 0x178416b88690aa2 0x50405b83c9041e))) (q (w 0x2fc02c88070b1a 0x4021885f0db2 0x2c00480070006 0x40028071000a) (w 0x3d80090016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h40 h59 h61 h79 h92 h94 h95 h109 h114 h117 h123 h126 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576210 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4034,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z906 82),(R u98 Z1949 98),(R (R Z3095 u28 28) u59 59)⟩,⟨⟨Z306,Z4118,Z306,Z306⟩,(R (R Z1151 u31 31) u55 55),Z2198,Z3543⟩,⟨Z517,(R u92 (R u82 Z1316 82) 92),(R u126 Z2375 126),Z3832⟩,⟨Z704,(R u34 (R u1 Z1663 1) 34),(R u117 Z2745 117),(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4053,(R u1 Z100 1),(R u1 Z100 1)⟩,Z952,(R u40 Z2013 40),(R u127 Z3260 127)⟩,⟨⟨Z336,Z4149,Z336,Z336⟩,Z1191,Z2226,Z3618⟩,⟨Z546,(R u92 Z1421 92),(R Z2484 u128 128),Z3896⟩,⟨Z778,Z1746,(R u127 (R u117 Z2834 117) 127),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z176,Z4073,Z176,Z176⟩,(R u82 Z1000 82),Z2077,Z3352⟩,⟨(R Z402 u104 104),Z1224,Z2258,Z3688⟩,⟨(R u92 Z597 92),(R u92 Z1441 92),(R (R Z2620 u55 55) u59 59),Z3914⟩,⟨Z794,Z1794,(R (R Z2909 u104 104) u128 128),Z3990⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4095,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u117 Z1064 117),(R u98 Z2145 98),Z3465⟩,⟨(R u65 Z443 65),Z1260,(R u61 Z2295 61),Z3763⟩,⟨Z632,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2682,Z3932⟩,⟨(R Z826 u79 79),(R u98 Z1841 98),Z2965,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4038,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,(R (R Z1984 u47 47) u55 55),(R u92 Z3113 92)⟩,⟨⟨Z314,(R Z4124 u109 109),Z314,Z314⟩,Z1158,Z2207,Z3561⟩,⟨Z522,(R u92 (R u82 Z1329 82) 92),(R u127 Z2425 127),Z3854⟩,⟨Z719,(R u98 (R u65 Z1689 65) 98),(R (R u117 Z2751 117) u125 125),Z3957⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4057,(R u65 Z118 65),(R u65 Z118 65)⟩,Z962,(R u40 Z2020 40),Z3319⟩,⟨⟨(R Z348 u79 79),Z4162,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1202,Z2231,Z3633⟩,⟨Z558,(R u92 Z1426 92),Z2488,Z3900⟩,⟨Z782,Z1766,(R u127 (R u117 Z2843 117) 127),(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z187,Z4079,Z187,Z187⟩,(R u92 (R u82 Z1010 82) 92),Z2094,Z3418⟩,⟨(R u1 Z411 1),Z1228,Z2265,Z3706⟩,⟨(R u92 Z605 92),(R u92 Z1445 92),Z2643,(R Z3919 u79 79)⟩,⟨Z814,Z1799,(R u61 Z2918 61),Z3995⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4100,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1081 18),(R u98 Z2157 98),Z3493⟩,⟨(R u65 Z450 65),Z1268,Z2330,Z3774⟩,⟨Z650,Z1503,Z2692,Z3938⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1877 u53 53),Z2994,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4042,(R u65 Z29 65),(R u65 Z29 65)⟩,Z936,Z2002,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z319,(R Z4130 u109 109),Z319,Z319⟩,(R Z1179 u95 95),(R Z2217 u123 123),Z3578⟩,⟨Z529,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u40 Z2450 40),Z3862⟩,⟨(R Z723 u94 94),(R u34 (R Z1729 u2 2) 34),(R u117 Z2782 117),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4063,(R u65 Z128 65),(R u65 Z128 65)⟩,Z967,(R u40 Z2028 40),Z3325⟩,⟨Z353,Z1213,Z2242,Z3642⟩,⟨(R Z563 u79 79),(R u92 Z1430 92),(R u34 (R u18 Z2551 18) 34),Z3904⟩,⟨Z786,Z1778,(R u127 Z2850 127),Z3982⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4083 u109 109),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1037,(R Z2115 u109 109),Z3437⟩,⟨(R u1 Z420 1),Z1232,Z2269,Z3722⟩,⟨Z618,(R u61 Z1456 61),Z2652,Z3924⟩,⟨Z818,(R u40 (R u34 Z1811 34) 40),Z2946,Z3999⟩⟩,⟨⟨⟨Z282,Z4106,Z282,Z282⟩,(R u82 Z1108 82),Z2166,Z3506⟩,⟨(R Z484 u2 2),Z1280,Z2344,Z3791⟩,⟨Z671,Z1606,(R Z2697 u114 114),Z3943⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1900 u109 109),Z3001,Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4048,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z948,(R Z2007 u104 104),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z329,Z4137,Z329,Z329⟩,Z1184,(R Z2221 u123 123),Z3614⟩,⟨Z534,(R u92 Z1370 92),Z2465,Z3868⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1735 98),(R u126 Z2793 126),(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z159,Z4068,Z159,Z159⟩,(R u18 Z983 18),Z2064,Z3335⟩,⟨Z382,Z1217,Z2254,Z3680⟩,⟨(R Z588 u28 28),(R u92 Z1437 92),Z2604,(R Z3908 u109 109)⟩,⟨Z790,Z1789,(R (R Z2881 u55 55) u64 64),Z3986⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4087,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1057,(R u34 Z2126 34),Z3452⟩,⟨(R u1 Z426 1),Z1236,(R u61 Z2282 61),Z3756⟩,⟨Z622,(R u61 Z1467 61),Z2678,Z3928⟩,⟨Z822,(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125),Z4006⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4112,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1121 82),(R (R Z2193 u47 47) u59 59),Z3536⟩,⟨(R Z509 u66 66),(R u18 Z1293 18),(R u126 Z2369 126),Z3826⟩,⟨Z690,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u117 Z2732 117),Z3947⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),Z3071,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4035,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 Z907 82),(R u98 Z1950 98),(R (R (R Z3096 u28 28) u59 59) u64 64)⟩,⟨⟨Z308,Z4120,Z308,Z308⟩,(R (R Z1153 u31 31) u55 55),Z2200,Z3555⟩,⟨Z518,(R u82 Z1322 82),(R Z2377 u109 109),Z3847⟩,⟨Z706,(R u34 (R u1 Z1666 1) 34),(R (R u117 Z2747 117) u125 125),Z3952⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4054,(R u1 Z102 1),(R u1 Z102 1)⟩,Z953,(R u40 Z2014 40),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z342,Z4154,Z342,Z342⟩,Z1192,Z2228,Z3619⟩,⟨Z547,(R u92 Z1423 92),(R (R Z2485 u104 104) u128 128),(R Z3897 u79 79)⟩,⟨Z779,Z1751,(R u127 Z2837 127),(R (R Z3971 u79 79) u109 109)⟩⟩,⟨⟨⟨Z177,Z4075,Z177,Z177⟩,(R u92 (R u82 Z1007 82) 92),Z2080,Z3384⟩,⟨(R Z403 u104 104),Z1225,Z2259,Z3691⟩,⟨(R u92 Z599 92),(R u92 Z1442 92),Z2633,Z3915⟩,⟨Z795,Z1795,(R (R Z2910 u104 104) u128 128),Z3992⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4096,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u117 Z1065 117),(R u98 Z2148 98),Z3467⟩,⟨(R u65 Z446 65),Z1262,(R u61 Z2296 61),Z3764⟩,⟨Z633,(R (R Z1498 u94 94) u125 125),Z2683,Z3934⟩,⟨(R Z827 u79 79),(R Z1850 u104 104),Z2968,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4039,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,Z1995,(R u92 Z3117 92)⟩,⟨⟨Z315,(R Z4125 u109 109),Z315,Z315⟩,Z1161,Z2209,Z3572⟩,⟨Z524,(R u82 Z1334 82),(R (R Z2430 u79 79) u109 109),Z3858⟩,⟨(R Z720 u94 94),(R u98 (R u65 Z1692 65) 98),(R (R u117 Z2752 117) u125 125),Z3958⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4059,(R u65 Z125 65),(R u65 Z125 65)⟩,Z963,(R u40 Z2021 40),Z3321⟩,⟨⟨(R Z350 u79 79),Z4163,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1210,Z2233,Z3635⟩,⟨(R Z559 u79 79),(R u92 Z1427 92),(R Z2513 u53 53),Z3901⟩,⟨Z783,Z1769,(R u127 (R u117 Z2846 117) 127),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4080,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u92 (R u82 Z1011 82) 92),Z2100,Z3424⟩,⟨(R u1 Z414 1),Z1229,Z2266,Z3716⟩,⟨(R u92 Z608 92),(R u92 Z1446 92),(R Z2645 u123 123),Z3921⟩,⟨Z815,(R u40 (R u34 Z1800 34) 40),(R u61 Z2919 61),Z3996⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4103,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1083 18),(R u98 Z2160 98),Z3495⟩,⟨(R u65 Z452 65),Z1273,Z2331,Z3784⟩,⟨Z652,Z1512,Z2693,(R Z3940 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u117 Z1881 117),Z2995,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4044,(R u65 Z30 65),(R u65 Z30 65)⟩,Z937,Z2003,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z320,(R Z4131 u109 109),Z320,Z320⟩,(R Z1180 u95 95),Z2218,Z3579⟩,⟨Z530,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u40 Z2453 40),Z3863⟩,⟨Z735,(R u98 Z1730 98),(R u117 Z2783 117),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4065,(R u65 Z129 65),(R u65 Z129 65)⟩,Z970,(R u40 Z2029 40),Z3327⟩,⟨(R u40 Z360 40),Z1214,Z2250,Z3644⟩,⟨(R Z564 u79 79),(R u92 Z1432 92),(R u34 (R u18 Z2557 18) 34),Z3905⟩,⟨Z787,Z1779,(R u127 Z2852 127),Z3983⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4084 u109 109),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1048 u53 53),Z2117,Z3439⟩,⟨(R u1 Z421 1),Z1233,Z2271,Z3724⟩,⟨Z619,(R u61 Z1457 61),Z2655,Z3925⟩,⟨Z819,(R u40 (R u34 Z1812 34) 40),Z2947,Z4000⟩⟩,⟨⟨⟨Z287,Z4108,Z287,Z287⟩,(R u82 Z1109 82),Z2170,Z3517⟩,⟨Z486,Z1282,(R Z2354 u62 62),Z3792⟩,⟨Z677,(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z2699 u114 114),Z3944⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,(R u126 Z3003 126),(R Z4024 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4050,Z88,Z88⟩,Z949,(R Z2008 u104 104),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z330,Z4138,Z330,Z330⟩,Z1187,(R Z2222 u123 123),Z3615⟩,⟨Z536,(R u92 Z1375 92),Z2468,Z3875⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1736 98),(R u126 Z2794 126),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4069 u109 109),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z997 82),Z2065,Z3337⟩,⟨Z387,Z1218,Z2255,Z3683⟩,⟨(R Z590 u28 28),(R u92 Z1438 92),(R (R Z2615 u55 55) u59 59),Z3909⟩,⟨Z791,Z1790,Z2898,Z3987⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4089,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u117 Z1058 117),(R u34 Z2131 34),Z3460⟩,⟨(R u65 Z437 65),Z1247,Z2283,Z3758⟩,⟨Z628,Z1490,Z2679,Z3929⟩,⟨Z823,(R u98 Z1829 98),(R (R Z2960 u123 123) u125 125),Z4009⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4114 u109 109),(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1126 u94 94),(R (R Z2195 u47 47) u59 59),Z3539⟩,⟨(R Z510 u66 66),(R u18 Z1296 18),Z2370,Z3828⟩,⟨Z694,(R u92 Z1649 92),(R u117 Z2733 117),Z3948⟩,⟨(R u82 Z901 82),(R u98 Z1937 98),(R (R Z3092 u59 59) u64 64),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4036,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z910 82),Z1958,Z3111⟩,⟨⟨Z309,Z4121,Z309,Z309⟩,(R (R Z1154 u31 31) u55 55),Z2201,Z3559⟩,⟨Z519,(R u82 Z1323 82),(R u127 Z2414 127),Z3848⟩,⟨Z715,(R u34 (R u1 Z1668 1) 34),(R (R u117 Z2748 117) u125 125),Z3953⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4055 u109 109),(R u65 Z115 65),(R u65 Z115 65)⟩,Z960,(R u40 Z2016 40),Z3317⟩,⟨⟨Z345,Z4155,Z345,Z345⟩,Z1197,Z2229,Z3620⟩,⟨Z548,(R u92 Z1424 92),(R (R Z2486 u104 104) u128 128),Z3898⟩,⟨Z780,Z1754,(R u127 Z2840 127),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z184,Z4076,Z184,Z184⟩,(R u82 Z1008 82),Z2089,Z3385⟩,⟨(R Z404 u104 104),Z1226,Z2261,Z3697⟩,⟨Z600,(R u92 Z1443 92),(R Z2641 u123 123),Z3916⟩,⟨Z796,Z1796,(R (R Z2911 u104 104) u128 128),Z3993⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4098,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u117 Z1069 117),(R u98 Z2151 98),Z3488⟩,⟨(R u65 Z447 65),Z1265,(R Z2298 u47 47),Z3771⟩,⟨Z634,(R (R Z1499 u95 95) u125 125),Z2690,Z3936⟩,⟨Z830,Z1854,(R Z2990 u62 62),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4040 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,Z926,Z1997,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z316,(R Z4127 u109 109),Z316,Z316⟩,(R Z1176 u95 95),Z2211,Z3575⟩,⟨Z525,Z1341,Z2435,Z3860⟩,⟨(R Z721 u94 94),(R u98 (R u65 Z1694 65) 98),Z2753,Z3959⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4061,(R u65 Z126 65),(R u65 Z126 65)⟩,Z964,(R u40 Z2025 40),Z3323⟩,⟨⟨(R Z351 u79 79),Z4165,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1211,Z2235,Z3639⟩,⟨(R Z560 u79 79),(R u92 Z1428 92),(R u117 Z2525 117),Z3902⟩,⟨Z784,Z1770,(R u127 (R u117 Z2847 117) 127),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4081,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1012 82),Z2106,Z3432⟩,⟨(R u1 Z415 1),Z1230,Z2267,Z3719⟩,⟨(R u92 Z611 92),Z1447,(R Z2646 u123 123),Z3922⟩,⟨Z816,(R u34 Z1803 34),Z2922,(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z275,(R Z4104 u109 109),Z275,Z275⟩,(R u18 Z1087 18),(R u98 Z2161 98),Z3496⟩,⟨Z455,Z1274,Z2333,Z3787⟩,⟨(R (R Z666 u79 79) u109 109),Z1514,(R Z2695 u114 114),Z3941⟩,⟨(R u18 (R u1 Z840 1) 18),(R u117 Z1888 117),(R u126 Z2997 126),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4046,(R u65 Z31 65),(R u65 Z31 65)⟩,Z938,(R Z2005 u104 104),(R u126 Z3220 126)⟩,⟨⟨Z322,Z4133,Z322,Z322⟩,(R Z1181 u95 95),(R Z2219 u123 123),Z3602⟩,⟨Z531,(R (R Z1367 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),Z3864⟩,⟨(R Z746 u47 47),(R u98 Z1731 98),(R u126 (R u117 Z2787 117) 126),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4066,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z971 18),(R u40 Z2031 40),Z3328⟩,⟨(R u40 Z362 40),Z1215,Z2252,Z3651⟩,⟨Z565,(R u92 Z1433 92),(R u34 (R u18 Z2561 18) 34),Z3906⟩,⟨Z788,Z1780,Z2859,Z3984⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4085,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1051,(R u34 Z2119 34),Z3445⟩,⟨(R u1 Z423 1),Z1234,Z2273,Z3741⟩,⟨Z620,(R u61 Z1465 61),Z2665,Z3926⟩,⟨Z820,(R u34 Z1813 34),Z2948,Z4003⟩⟩,⟨⟨⟨Z288,Z4110,Z288,Z288⟩,(R u82 Z1114 82),Z2185,Z3521⟩,⟨Z497,Z1285,(R u126 Z2367 126),Z3794⟩,⟨Z678,(R (R (R Z1629 u28 28) u31 31) u64 64),(R u117 Z2727 117),Z3945⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 (R u34 Z1916 34) 40),(R u126 Z3004 126),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4051,(R u1 Z89 1),(R u1 Z89 1)⟩,Z950,(R Z2009 u104 104),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z332,Z4139,Z332,Z332⟩,Z1189,Z2223,Z3616⟩,⟨Z541,Z1381,Z2474,Z3881⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1739 98),Z2795,(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z172,Z4070,Z172,Z172⟩,(R u92 (R u82 Z998 82) 92),Z2067,Z3339⟩,⟨Z400,Z1222,Z2256,Z3684⟩,⟨(R u92 Z594 92),(R u92 Z1439 92),(R (R Z2616 u55 55) u59 59),Z3910⟩,⟨Z792,Z1791,(R (R Z2906 u104 104) u128 128),Z3988⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4091,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u117 Z1059 117),(R u34 Z2135 34),Z3463⟩,⟨(R u65 Z440 65),Z1248,(R u61 Z2286 61),Z3760⟩,⟨Z630,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2680,(R Z3930 u109 109)⟩,⟨(R Z824 u79 79),(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125),Z4010⟩⟩,⟨⟨⟨Z300,Z4115,Z300,Z300⟩,Z1129,(R (R Z2196 u47 47) u59 59),Z3540⟩,⟨Z512,(R u18 Z1297 18),(R u126 Z2371 126),Z3829⟩,⟨Z701,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u117 Z2736 117),Z3949⟩,⟨(R u82 Z902 82),(R u98 Z1938 98),(R (R (R Z3093 u28 28) u59 59) u64 64),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4037,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u40 Z1959 40),(R u92 Z3112 92)⟩,⟨⟨Z310,Z4122,Z310,Z310⟩,(R (R Z1155 u31 31) u55 55),Z2203,Z3560⟩,⟨Z521,(R u92 (R u82 Z1328 82) 92),(R u127 Z2416 127),Z3849⟩,⟨(R Z718 u94 94),(R u34 (R u1 Z1669 1) 34),(R (R u117 Z2750 117) u125 125),Z3955⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4056,(R u65 Z117 65),(R u65 Z117 65)⟩,Z961,(R u40 Z2019 40),Z3318⟩,⟨⟨(R Z347 u79 79),Z4156,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1200,Z2230,Z3632⟩,⟨Z554,(R u92 Z1425 92),(R (R Z2487 u104 104) u128 128),Z3899⟩,⟨Z781,Z1763,(R u127 Z2841 127),(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z185,Z4077,Z185,Z185⟩,(R u82 Z1009 82),Z2093,Z3412⟩,⟨(R Z405 u104 104),Z1227,Z2262,Z3704⟩,⟨(R u92 Z601 92),(R u92 Z1444 92),(R Z2642 u123 123),Z3918⟩,⟨Z797,Z1798,Z2912,Z3994⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4099,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1070,(R u98 Z2154 98),Z3489⟩,⟨(R u65 Z449 65),Z1267,Z2329,Z3773⟩,⟨Z643,Z1501,Z2691,Z3937⟩,⟨(R u18 (R u1 Z833 1) 18),Z1867,(R u126 Z2992 126),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4041,(R u65 Z28 65),(R u65 Z28 65)⟩,Z935,Z1999,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z317,(R Z4129 u109 109),Z317,Z317⟩,(R Z1177 u95 95),Z2214,Z3577⟩,⟨Z528,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u40 Z2446 40),Z3861⟩,⟨(R Z722 u94 94),(R u98 (R u65 Z1695 65) 98),(R u126 (R u117 Z2781 117) 126),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R u65 Z127 65),(R u65 Z127 65)⟩,Z966,(R u40 Z2026 40),Z3324⟩,⟨(R Z352 u79 79),Z1212,Z2240,Z3641⟩,⟨(R Z561 u79 79),(R u92 Z1429 92),(R Z2538 u114 114),Z3903⟩,⟨Z785,Z1777,(R u127 Z2849 127),Z3981⟩⟩,⟨⟨⟨Z194,Z4082,Z194,Z194⟩,Z1023,(R Z2112 u109 109),Z3434⟩,⟨(R u1 Z417 1),Z1231,Z2268,Z3721⟩,⟨Z613,(R u61 Z1454 61),Z2647,Z3923⟩,⟨Z817,(R u40 (R u34 Z1810 34) 40),(R u61 Z2931 61),(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z281,Z4105,Z281,Z281⟩,(R u82 Z1103 82),(R u98 Z2163 98),Z3505⟩,⟨Z459,Z1277,Z2342,Z3789⟩,⟨(R (R Z670 u79 79) u109 109),(R Z1525 u62 62),(R Z2696 u114 114),Z3942⟩,⟨(R u82 (R u65 Z859 65) 82),(R u117 Z1894 117),(R u126 Z2998 126),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4047,(R u65 Z32 65),(R u65 Z32 65)⟩,Z941,(R Z2006 u104 104),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z323,Z4135,Z323,Z323⟩,Z1182,(R Z2220 u123 123),Z3613⟩,⟨Z532,(R u92 Z1369 92),Z2462,Z3866⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1732 98),(R u126 (R u117 Z2788 117) 126),(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z139,Z4067,Z139,Z139⟩,(R u18 Z982 18),(R u40 Z2033 40),Z3333⟩,⟨(R u40 Z372 40),Z1216,Z2253,Z3670⟩,⟨Z569,(R u92 Z1436 92),Z2594,Z3907⟩,⟨Z789,Z1781,(R u40 Z2878 40),Z3985⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4086,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u117 Z1053 117),(R u34 Z2122 34),Z3449⟩,⟨(R u1 Z424 1),Z1235,Z2275,Z3745⟩,⟨Z621,(R u61 Z1466 61),Z2670,Z3927⟩,⟨Z821,(R u98 Z1827 98),Z2958,Z4005⟩⟩,⟨⟨⟨Z293,Z4111,Z293,Z293⟩,(R u82 Z1115 82),(R (R Z2191 u47 47) u59 59),Z3524⟩,⟨Z498,Z1288,Z2368,Z3823⟩,⟨Z681,(R (R Z1630 u31 31) u64 64),(R u117 Z2730 117),Z3946⟩,⟨(R u18 Z894 18),(R u40 (R u34 Z1917 34) 40),(R Z3015 u114 114),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4052,(R u1 Z92 1),(R u1 Z92 1)⟩,Z951,Z2010,(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨⟨Z333,Z4145,Z333,Z333⟩,Z1190,Z2224,Z3617⟩,⟨Z542,(R (R Z1393 u95 95) u123 123),(R (R Z2482 u104 104) u128 128),Z3895⟩,⟨Z777,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u126 Z2799 126),(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z174,Z4071,Z174,Z174⟩,(R u82 Z999 82),Z2076,Z3341⟩,⟨(R Z401 u104 104),Z1223,Z2257,Z3686⟩,⟨Z595,(R u92 Z1440 92),(R (R Z2619 u55 55) u59 59),Z3912⟩,⟨Z793,Z1792,(R Z2907 u128 128),Z3989⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4092,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1063,(R u34 Z2137 34),Z3464⟩,⟨(R u65 Z441 65),Z1251,(R u61 Z2293 61),Z3762⟩,⟨Z631,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2681,Z3931⟩,⟨(R Z825 u79 79),(R u98 Z1840 98),(R (R Z2964 u123 123) u125 125),Z4012⟩⟩,⟨⟨⟨Z303,Z4116,Z303,Z303⟩,Z1135,Z2197,Z3542⟩,⟨Z513,(R u18 Z1306 18),(R u126 Z2374 126),Z3830⟩,⟨Z702,Z1659,(R u117 Z2739 117),Z3950⟩,⟨(R u82 Z903 82),(R u98 Z1948 98),(R (R (R Z3094 u28 28) u59 59) u64 64),Z4032⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
