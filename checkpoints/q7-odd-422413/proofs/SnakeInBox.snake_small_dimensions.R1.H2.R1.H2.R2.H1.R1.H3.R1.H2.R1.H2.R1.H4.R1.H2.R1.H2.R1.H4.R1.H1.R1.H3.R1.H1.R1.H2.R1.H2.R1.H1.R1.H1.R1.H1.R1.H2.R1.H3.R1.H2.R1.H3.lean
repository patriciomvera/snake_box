import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2577747 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133055269191766) (lf 90119) (lf 90119)) (lf 102816619585683) (lf 1008925627905540248) (lf 3326247)) (node (lf 7748434236364146507923) (lf 1548349) (lf 12987084341976450695256) (lf 3359079)) (node (lf 51131384569877) (lf 15638143177) (lf 129758144315562) (lf 128653061865496)) (node (lf 25841543503883) (lf 133605361377491) (lf 1892535) (lf 102266795671606))) (node (node (node (lf 4765048839) (lf 138553498501216) (lf 4765048839) (lf 4765048839)) (lf 12685090997) (lf 990912328639266970) (lf 3391803)) (node (lf 47832446984211) (lf 12684992669) (lf 860261) (lf 3408241)) (node (lf 352291) (lf 120410416439435) (lf 139104396091597) (lf 15369207836)) (node (lf 8633913990596238000266) (lf 14832836821) (lf 14020102025498287898684) (lf 113262180548666))) (node (node (node (lf 11476787339) (lf 133056611369066) (lf 11476787339) (lf 11476787339)) (lf 828762948696850582) (lf 68725987057741) (lf 3293511)) (node (lf 5973155865) (lf 1630403) (lf 15638257863) (lf 3539321)) (node (lf 1876149) (lf 5302214727) (lf 64329148424243) (lf 14362001443)) (node (lf 166029410254886) (lf 12617996333166656798742) (lf 1056865) (lf 14631329882))) (node (node (lf 3422724115) (lf 33539064487979) (lf 139103322218701) (lf 3359067)) (node (lf 10537361547) (lf 56630687948871) (lf 1080992018976014504) (lf 3539327)) (node (lf 127005875364007) (lf 925793) (lf 7852679221) (lf 16912769148)) (node (lf 16174686381) (lf 53332287348761) (lf 3326217) (lf 119860592590926)))) (node (node (node (node (lf 1335431) (lf 15369715802) (lf 1335431) (lf 1335431)) (lf 8929043885775664726162) (lf 52233044189211) (lf 3457327)) (node (lf 10182981059645553156114) (lf 68723570860077) (lf 1843416) (lf 3506535)) (node (lf 121508719730837) (lf 58829979623499) (lf 68727060930667) (lf 10469269532)) (node (lf 58827831894059) (lf 8929188018558074372242) (lf 7852597305) (lf 117659958689846))) (node (node (node (lf 11208417415) (lf 15705350250) (lf 11208417415) (lf 11208417415)) (lf 16443220149) (lf 1810525) (lf 3522875)) (node (lf 118207768879251) (lf 9298010295745849426076) (lf 1908965) (lf 3539313)) (node (lf 1400995) (lf 8634004080183119200394) (lf 9298226494919463764140) (lf 133051376877596)) (node (lf 7315234859) (lf 14832803989) (lf 139104127525053) (lf 12483076154))) (node (node (node (lf 13624500363) (lf 138554706460786) (lf 13624500363) (lf 13624500363)) (lf 31339772715033) (lf 68725718491165) (lf 3490127)) (node (lf 972878684850667668) (lf 1459221260487196738) (lf 15504007335) (lf 3391869)) (node (lf 56628003282983) (lf 13893189830) (lf 1666395090623021106) (lf 15033172003)) (node (lf 97318524510351) (lf 14564384967) (lf 3219847) (lf 1876163))) (node (node (lf 3422773267) (lf 1414163272303001642) (lf 8265136760400524181660) (lf 3490139)) (node (lf 120407060603019) (lf 118211393167559) (lf 59930564976683) (lf 95667712540696)) (node (lf 8486322021408760414342) (lf 63227757764691) (lf 8389566517) (lf 13087653934)) (node (lf 32439284441139) (lf 5973385241) (lf 3293461) (lf 126457662455886)))) (node (node (node (node (lf 1597579) (lf 133055537627226) (lf 1597579) (lf 1597579)) (lf 7852171315) (lf 12765570287955625000986) (lf 3391797)) (node (lf 954862087250813074) (lf 12685107373) (lf 106993846205060452603936802) (lf 3359083)) (node (lf 990895282651873420) (lf 58829174300683) (lf 68727060930605) (lf 102265050841116)) (node (lf 129204361732267) (lf 5973385299) (lf 1693423835615526968) (lf 15369420854))) (node (node (node (lf 335897) (lf 16242221170) (lf 335897) (lf 335897)) (lf 31339772698647) (lf 53332555816989) (lf 3195205)) (node (lf 118207768879239) (lf 1540280) (lf 57731273482311) (lf 3506547)) (node (lf 1384611) (lf 7315497035) (lf 1657395039200706664) (lf 12214255651)) (node (lf 15906218155) (lf 52232775721031) (lf 139104060407996) (lf 131953878499386))) (node (node (lf 113811198697611) (lf 3825541145) (lf 139103322218715) (lf 3277139)) (node (lf 32437539397651) (lf 1679561) (lf 7584161895) (lf 3506557)) (node (lf 56628003266567) (lf 7583948877) (lf 134706483716275) (lf 15435874339)) (node (lf 96768768688270) (lf 118211661586583) (lf 3326211) (lf 15705071722))) (node (node (lf 10403094675) (lf 103916399648923) (lf 6510338135) (lf 3375457)) (node (lf 12550627467) (lf 127008023109831) (lf 1630362445917274154) (lf 13087473688)) (node (lf 11879653543) (lf 63228026183699) (lf 139104664330421) (lf 123156980039726)) (node (lf 63225878470707) (lf 123709622509769) (lf 3490073) (lf 138552290541646)))) (node (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 93091568025198314593337364) (lf 121510733439131) (lf 3473719)) (node (lf 47830433718291) (lf 139100906021037) (lf 8634112179769926238370) (lf 3309933)) (node (lf 1261710) (lf 120410416455883) (lf 132507057873101) (lf 117658213859356)) (node (lf 129204361715851) (lf 7852499029) (lf 68727329235005) (lf 133053121708086))) (node (node (node (lf 5033517067) (lf 131956831289446) (lf 5033517067) (lf 5033517067)) (lf 1396146124410372118) (lf 51133398229021) (lf 3342661)) (node (lf 14429642887) (lf 581699) (lf 1612345848116297766) (lf 3408249)) (node (lf 1482921) (lf 15906480331) (lf 16175169712) (lf 1335363)) (node (lf 12684992653) (lf 52232641470487) (lf 1056893) (lf 13826023502))) (node (node (lf 13892968591) (lf 12416622745) (lf 139103053766861) (lf 3424599)) (node (lf 50031738724379) (lf 1876173) (lf 132506789404873) (lf 3408255)) (node (lf 100617059377319) (lf 925775) (lf 1099011914909499570) (lf 16107044899)) (node (lf 132503030849709) (lf 1777753) (lf 3482023) (lf 16241942642))) (node (node (lf 14161207443) (lf 103366643826858) (lf 6376054863) (lf 3514795)) (node (lf 120409073868939) (lf 8486430125394151096454) (lf 130307900137643) (lf 123155503644696)) (node (lf 15637815465) (lf 118211795902611) (lf 1990887) (lf 128654538260526)) (node (lf 92487031319405306755432466) (lf 123709622395033) (lf 3260709) (lf 15369683030))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138552827412566) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 133603213631667) (lf 1008925627771322520) (lf 3359023)) (node (lf 15944596496403) (lf 33539064504349) (lf 15101296856) (lf 3408231)) (node (lf 1279072875734867994) (lf 127557845983430) (lf 1062978719843958954) (lf 131951596797976)) (node (lf 58827026571307) (lf 120410953375891) (lf 1761463) (lf 12214362166))) (node (node (node (lf 10134610055) (lf 15435874405) (lf 10134610055) (lf 10134610055)) (lf 12416622741) (lf 120960977617050) (lf 3440955)) (node (lf 47832446984199) (lf 16980091053) (lf 893029) (lf 3441009)) (node (lf 417827) (lf 129206509461643) (lf 139104396091565) (lf 126454307012636)) (node (lf 8633913991695749628042) (lf 16443449557) (lf 139104664527069) (lf 117660227125306))) (node (node (node (lf 13624270987) (lf 138554169589866) (lf 13624270987) (lf 13624270987)) (lf 1515577) (lf 53332555702301) (lf 3342663)) (node (lf 10330573028832560988180) (lf 1663171) (lf 15638257831) (lf 3187075)) (node (lf 1026919682631073954) (lf 52232104534087) (lf 1666395641519816786) (lf 14362632278)) (node (lf 20267261994) (lf 12617996332616565440534) (lf 3162371) (lf 15033172035))) (node (node (lf 1812127763) (lf 33539064487963) (lf 123709890863261) (lf 3391835)) (node (lf 12550643867) (lf 47834057990151) (lf 1925227) (lf 85772107743256)) (node (lf 127005338427527) (lf 1513271053890732108) (lf 68727329415253) (lf 100067235512366)) (node (lf 16174686377) (lf 5973401625) (lf 3178773) (lf 123159127523406)))) (node (node (node (node (lf 1597575) (lf 126458467762266) (lf 1597575) (lf 1597575)) (lf 8929061900174174208146) (lf 51133398278219) (lf 3522863)) (node (lf 99516071190675) (lf 68723570860061) (lf 15101296856) (lf 3178857)) (node (lf 846763051944411276) (lf 58829040082955) (lf 68726792478797) (lf 10940022812)) (node (lf 58827026554891) (lf 8929206032956583854226) (lf 1693423836420964440) (lf 119858981978166))) (node (node (node (lf 13355901063) (lf 16107044965) (lf 13355901063) (lf 13355901063)) (lf 1499191) (lf 53332555817045) (lf 3350935)) (node (lf 10268893319) (lf 12685090993) (lf 1941733) (lf 3359091)) (node (lf 1466531) (lf 8634058123378647646346) (lf 9298240007367613317292) (lf 138548935098396)) (node (lf 7315365933) (lf 9003002018649834406036) (lf 139104597410012) (lf 15369453626))) (node (node (lf 112161729912970) (lf 3825655849) (lf 105181121517887267174711324) (lf 3211601)) (node (lf 118759605084310) (lf 1646787) (lf 15503777959) (lf 3416479)) (node (lf 56628540153895) (lf 13893189774) (lf 16443662563) (lf 15033720928)) (node (lf 97318524477583) (lf 119311441649815) (lf 3260675) (lf 15435874371))) (node (node (lf 5570256915) (lf 1414163272303001626) (lf 9298154428528259072156) (lf 3539291)) (node (lf 120409073885339) (lf 127007486189767) (lf 58830516477995) (lf 100065759117336)) (node (lf 1384489) (lf 63228026216531) (lf 112434676543674628493180980) (lf 113261375242286)) (node (lf 63225610018867) (lf 6510288921) (lf 3162391) (lf 128656685744206)))) (node (node (node (node (lf 1335443) (lf 138553095848026) (lf 1335443) (lf 1335443)) (lf 4094107701) (lf 12765570287955624935450) (lf 3359031)) (node (lf 954862087519248530) (lf 12685107357) (lf 106994141352965631956762658) (lf 3391851)) (node (lf 990895282651824268) (lf 58829979607051) (lf 110016382146554406048989228) (lf 10469531676)) (node (lf 129205167038635) (lf 6241820755) (lf 2072701) (lf 126456051843126))) (node (node (node (lf 145138219417606) (lf 16912449637) (lf 145138219417606) (lf 145138219417606)) (lf 1396146674501828646) (lf 68725718605909) (lf 3227973)) (node (lf 12282159251) (lf 1540272) (lf 57731273482279) (lf 3309941)) (node (lf 1417379) (lf 761933) (lf 132507057856689) (lf 12215148598)) (node (lf 12685025453) (lf 52232775720983) (lf 1139544861982818492) (lf 133053390143546))) (node (node (lf 11745222791) (lf 12416639157) (lf 123709890977949) (lf 3293523)) (node (lf 50029725442067) (lf 1745097) (lf 7047274537) (lf 3539325)) (node (lf 56628540137479) (lf 647245) (lf 16309313747) (lf 15436374118)) (node (lf 96768768655502) (lf 14430134423) (lf 3350935) (lf 16107044931))) (node (node (lf 12013707411) (lf 103916399583387) (lf 6510338127) (lf 3408225)) (node (lf 14698111115) (lf 118211393151111) (lf 1630361895557480490) (lf 113259898847256)) (node (lf 12416524455) (lf 102157552558725185994768402) (lf 1135041812513980596) (lf 11677769774)) (node (lf 63225610002451) (lf 123709622509721) (lf 3522841) (lf 119861129461846)))) (node (node (node (node (lf 319495) (lf 128657893703776) (lf 319495) (lf 319495)) (lf 12416622771) (lf 121510733373595) (lf 3506487)) (node (lf 30238247673863) (lf 139100906021021) (lf 8929260084949279064226) (lf 3342701)) (node (lf 1228942) (lf 129206509478091) (lf 132507057873069) (lf 119857237147676)) (node (lf 129205167022219) (lf 14564368595) (lf 14020102025498824900700) (lf 138550679928886))) (node (node (node (lf 9597722763) (lf 133056342933606) (lf 9597722763) (lf 9597722763)) (lf 101717107957911) (lf 68725718605853) (lf 3162439)) (node (lf 14429905047) (lf 614467) (lf 1612345848116068390) (lf 3424633)) (node (lf 1876137) (lf 15906611405) (lf 16175136944) (lf 1597603)) (node (lf 15906349229) (lf 47834326425623) (lf 8658067569) (lf 14362001475))) (node (node (lf 927837190347636870) (lf 12416524441) (lf 139103053766813) (lf 3473751)) (node (lf 50031738707987) (lf 1876181) (lf 132506789404841) (lf 3441023)) (node (lf 96218610196615) (lf 7584096333) (lf 2007157) (lf 16107462768)) (node (lf 11879702697) (lf 53332287348821) (lf 3514795) (lf 16912449603))) (node (node (lf 12013756563) (lf 103366643826842) (lf 1843297) (lf 3162467)) (node (lf 8043618171440365453450) (lf 8486466154191170060422) (lf 129207851638955) (lf 10201374744)) (node (lf 15637881001) (lf 133605361361107) (lf 1990871) (lf 131953073193006)) (node (lf 102816619602099) (lf 1008925627905638600) (lf 3309861) (lf 126458199326806))))) (node (node (node (node (node (lf 1138823) (lf 123159932829786) (lf 1138823) (lf 1138823)) (lf 133603213598867) (lf 1794139) (lf 3408175)) (node (lf 29139004497941) (lf 68723570860085) (lf 15101296856) (lf 3424615)) (node (lf 103914386186389) (lf 1663051) (lf 129207784521898) (lf 133051108442136)) (node (lf 58827831877675) (lf 133605361344659) (lf 133056343752886) (lf 13087719478))) (node (node (node (lf 11208351879) (lf 15436914790) (lf 11208351879) (lf 11208351879)) (lf 16443187381) (lf 120960977551514) (lf 3473723)) (node (lf 10256777027746147745798) (lf 16980091037) (lf 958565) (lf 3457393)) (node (lf 811043) (lf 129207314768011) (lf 139104127393965) (lf 128653330300956)) (node (lf 1417261) (lf 14564368533) (lf 139104664527037) (lf 119859250413626))) (node (node (node (lf 11476885643) (lf 133057014022256) (lf 11476885643) (lf 11476885643)) (lf 31339772813337) (lf 68725987057693) (lf 3162443)) (node (lf 101165338640532) (lf 1728707) (lf 128108608413863) (lf 3219847)) (node (lf 1368103) (lf 1504253957890457670) (lf 1666395641519816754) (lf 14630469667)) (node (lf 20267261990) (lf 119311441748167) (lf 3187075) (lf 15033983072))) (node (node (lf 3422740499) (lf 33539064422427) (lf 139103322218653) (lf 3440987)) (node (lf 14698127515) (lf 12027664488512300269574) (lf 59930565173323) (lf 10200834072)) (node (lf 6715398561535624495238) (lf 1728595) (lf 68727329415221) (lf 102266258800686)) (node (lf 1080961229026328744) (lf 6510288981) (lf 3195157) (lf 13825253454)))) (node (node (node (node (lf 1204363) (lf 128657491050586) (lf 1204363) (lf 1204363)) (lf 1482805) (lf 51133398278171) (lf 3162419)) (node (lf 99516339626131) (lf 68723570745373) (lf 1859683) (lf 3211625)) (node (lf 990878240020267148) (lf 58829979639883) (lf 68726792478765) (lf 95667980976156)) (node (lf 58827831861259) (lf 8929206034056095482002) (lf 1693423836420964408) (lf 123157516910646))) (node (node (node (lf 13356032135) (lf 16108003440) (lf 13356032135) (lf 13356032135)) (lf 31339772796967) (lf 53332555817037) (lf 3547567)) (node (lf 12282175639) (lf 12617973936) (lf 2007269) (lf 3391859)) (node (lf 1859747) (lf 1679437) (lf 1974385) (lf 11677319203)) (node (lf 11879686315) (lf 1761367) (lf 139104597409980) (lf 126456320278586))) (node (node (lf 11745222795) (lf 3825655833) (lf 123709890978005) (lf 3162451)) (node (lf 118759605084308) (lf 1679555) (lf 1044962122311188646) (lf 3441021)) (node (lf 30239724199943) (lf 13893157006) (lf 16443662547) (lf 1876003)) (node (lf 96218744414351) (lf 14564384919) (lf 3285391) (lf 15436636262))) (node (node (lf 5570453523) (lf 1414163272302936090) (lf 9298167940976408625308) (lf 3244381)) (node (lf 12550627475) (lf 113812943986823) (lf 1630362445917470794) (lf 102264782405656)) (node (lf 7046897705) (lf 50033618214931) (lf 139104664576213) (lf 117659421818926)) (node (lf 63225878454323) (lf 123709622509781) (lf 3277079) (lf 131955220676686)))) (node (node (node (node (lf 1597587) (lf 15033213024) (lf 1597587) (lf 1597587)) (lf 7852204085) (lf 12765570287405265141786) (lf 3408183)) (node (lf 1237015) (lf 16980091067) (lf 106994141370980030466244642) (lf 3441003)) (node (lf 10403111055) (lf 99739700883462732043010058) (lf 110016824881924623227781164) (lf 13087506460)) (node (lf 102816082649227) (lf 5704933397) (lf 68727329366109) (lf 128655075131446))) (node (node (node (lf 2885902347) (lf 16913309820) (lf 2885902347) (lf 2885902347)) (lf 1396146674501828630) (lf 51133398294557) (lf 3260741)) (node (lf 14429642899) (lf 1507504) (lf 57731273252903) (lf 3252619)) (node (lf 1482915) (lf 893005) (lf 16175169768) (lf 12482723875)) (node (lf 11879686285) (lf 48934106488855) (lf 1056863) (lf 138550948364346))) (node (node (lf 13892706439) (lf 12416639145) (lf 139103053766869) (lf 3359063)) (node (lf 32437539397643) (lf 1876169) (lf 7584161833) (lf 3359103)) (node (lf 88858040197222780681601030) (lf 7584096335) (lf 16309313715) (lf 15704342563)) (node (lf 96218677297294) (lf 14430036119) (lf 3416479) (lf 16107724912))) (node (node (lf 10403111059) (lf 102816351084699) (lf 6376087639) (lf 3440993)) (node (lf 14698373275) (lf 127007486173319) (lf 130307900334283) (lf 117657945423896)) (node (lf 15637749927) (lf 102158438020455122562727954) (lf 1103514964915290292) (lf 15369355310)) (node (lf 63225878437907) (lf 119311441666201) (lf 3490077) (lf 123159664394326)))) (node (node (node (node (lf 581639) (lf 131956428636256) (lf 581639) (lf 581639)) (lf 12685058227) (lf 120410684874907) (lf 3522871)) (node (lf 47830433718279) (lf 12685058205) (lf 8929278099347788546210) (lf 3285391)) (node (lf 10335993998) (lf 129207314784459) (lf 139104127639757) (lf 123155772080156)) (node (lf 6862972516324592599178) (lf 14832804051) (lf 14020102025498824900668) (lf 12482797626))) (node (node (node (lf 10403029131) (lf 138553901154406) (lf 10403029131) (lf 10403029131)) (lf 12416639155) (lf 68725987057749) (lf 3211591)) (node (lf 7896026202252887867526) (lf 680003) (lf 1612345298024710182) (lf 3449251)) (node (lf 1482925) (lf 14832738445) (lf 132506990739632) (lf 13825064995)) (node (lf 1433647) (lf 12617996333166656897094) (lf 8658067553) (lf 14362894422))) (node (node (lf 1204243) (lf 833265998702641304) (lf 139103322218709) (lf 3490135)) (node (lf 50031738707979) (lf 1026937276964864194) (lf 132506789159081) (lf 3473791)) (node (lf 127005338443943) (lf 794701) (lf 8389566579) (lf 16241279011)) (node (lf 132503030849705) (lf 5973401685) (lf 3547567) (lf 16913031292))) (node (node (lf 14161240211) (lf 103366643761306) (lf 53332690051161) (lf 3309923)) (node (lf 1286173) (lf 14564270279) (lf 129758144512202) (lf 15369175064)) (node (lf 1400875) (lf 120410819158163) (lf 1990839) (lf 133052584837166)) (node (lf 102816485367955) (lf 1008925627905638552) (lf 3326245) (lf 128657222615126))))) (node (node (node (node (node (lf 1204359) (lf 14630559834) (lf 1204359) (lf 1204359)) (lf 6863008549520194945170) (lf 52233044189267) (lf 3440943)) (node (lf 46731190542357) (lf 33539064438813) (lf 1843420) (lf 3457383)) (node (lf 121506572230805) (lf 50033081294923) (lf 1941613) (lf 138548666662936)) (node (lf 32438747488267) (lf 8043744303020015894674) (lf 7852597337) (lf 113261912113206))) (node (node (node (lf 13355835527) (lf 15704342629) (lf 13355835527) (lf 13355835527)) (lf 12685058197) (lf 120410617757850) (lf 3506491)) (node (lf 10268893331) (lf 139100905906333) (lf 1876195) (lf 3482023)) (node (lf 1368227) (lf 8043708269824413548682) (lf 8855504637150434525356) (lf 131951865233436)) (node (lf 4094009387) (lf 16443482325) (lf 139104664395965) (lf 123157785346106))) (node (node (node (lf 13624369291) (lf 138554572243056) (lf 13624369291) (lf 13624369291)) (lf 3825655861) (lf 68725718556701) (lf 3457359)) (node (lf 118757524684948) (lf 1859779) (lf 15504007367) (lf 3375485)) (node (lf 30239724216359) (lf 113813078204559) (lf 1666395641519685682) (lf 14631067738)) (node (lf 166029410254886) (lf 119311441748119) (lf 3195139) (lf 1876035))) (node (node (lf 5570224147) (lf 32439015923739) (lf 139103053652125) (lf 3473755)) (node (lf 120407060603027) (lf 12027736546106338197510) (lf 59930565173291) (lf 10939990040)) (node (lf 8486285992611741450374) (lf 50033618231379) (lf 8389566549) (lf 11677491246)) (node (lf 1466419) (lf 53332287332377) (lf 3277077) (lf 15369617486)))) (node (node (node (node (lf 1335435) (lf 131956025983066) (lf 1335435) (lf 1335435)) (lf 4094074931) (lf 12765570287955625001034) (lf 3277107)) (node (lf 117108525670547) (lf 12685107381) (lf 63229100089443) (lf 3309929)) (node (lf 990895282651873428) (lf 50033081278475) (lf 68727060930637) (lf 100066027552796)) (node (lf 102816082665643) (lf 1744981) (lf 1693423836420833336) (lf 12214640694))) (node (node (node (lf 204807) (lf 16241279077) (lf 204807) (lf 204807)) (lf 31339772796951) (lf 68725987057755) (lf 3178821)) (node (lf 14429659287) (lf 12617973936) (lf 1892455) (lf 3424627)) (node (lf 10773348927599370633250) (lf 630859) (lf 7584194665) (lf 11678277678)) (node (lf 12684992683) (lf 52232775721043) (lf 139104597278908) (lf 128655343566906))) (node (node (lf 13892706443) (lf 3825639449) (lf 123709890977997) (lf 3195219)) (node (lf 1269787) (lf 1745091) (lf 1908841) (lf 3473789)) (node (lf 56628540203047) (lf 113813011087502) (lf 16443662515) (lf 1876131)) (node (lf 96768768688294) (lf 14430134471) (lf 3293443) (lf 15704342595))) (node (node (lf 10134659219) (lf 1414162721943142426) (lf 6510338139) (lf 3318163)) (node (lf 14698111123) (lf 118210990497927) (lf 1630362445917470762) (lf 10201096216)) (node (lf 860201) (lf 63227757748243) (lf 139104664576181) (lf 119858445107246)) (node (lf 32439284424723) (lf 119311441764505) (lf 3375385) (lf 133054732320846)))) (node (node (node (node (lf 873787397950750854) (lf 15369764960) (lf 873787397950750854) (lf 873787397950750854)) (lf 7852171285) (lf 121510733439179) (lf 3424567)) (node (lf 30238247673875) (lf 139100906021045) (lf 133606435250403) (lf 3457387)) (node (lf 1261718) (lf 99740291179273090748661770) (lf 139104396091627) (lf 113260167282716)) (node (lf 129205167055019) (lf 6241853525) (lf 68727329366077) (lf 131953610063926))) (node (node (node (lf 5033385995) (lf 128658296356966) (lf 5033385995) (lf 5033385995)) (lf 1396146674501730326) (lf 68725718605901) (lf 3293509)) (node (lf 12282159239) (lf 1597507) (lf 1612345848116297798) (lf 3375481)) (node (lf 1417385) (lf 14832738507) (lf 132506990739632) (lf 12483584058)) (node (lf 15906250925) (lf 52232641470535) (lf 25636634718) (lf 13825065027))) (node (node (lf 113811198697607) (lf 12416639129) (lf 121510733455517) (lf 3408215)) (node (lf 50029725442059) (lf 1745101) (lf 13282160193960349040680) (lf 3383707)) (node (lf 88859811084653856798556166) (lf 794703) (lf 16309182643) (lf 15704809578)) (node (lf 11879702701) (lf 972895731106496662) (lf 3449251) (lf 16241279043))) (node (node (lf 12013723795) (lf 846779546229620890) (lf 6376087631) (lf 3490145)) (node (lf 120409073868947) (lf 7896134315035445444742) (lf 130307900334251) (lf 119856968712216)) (node (lf 12416589993) (lf 120410953392339) (lf 1135041811574325428) (lf 126455514972206)) (node (lf 92487031301390908245950482) (lf 123709622493337) (lf 3178789) (lf 14362124374)))) (node (node (node (node (lf 4764917767) (lf 133055940280416) (lf 4764917767) (lf 4764917767)) (lf 16443154611) (lf 120960977617098) (lf 3359035)) (node (lf 47832447000599) (lf 16980091061) (lf 827491) (lf 3375473)) (node (lf 319523) (lf 129207314800843) (lf 139104127639725) (lf 10469810204)) (node (lf 8633859947400709554314) (lf 16443416787) (lf 14020102025498824769596) (lf 13087752250))) (node (node (node (lf 10403045515) (lf 131957099724906) (lf 10403045515) (lf 10403045515)) (lf 12416639127) (lf 53332555767837) (lf 3260743)) (node (lf 1253401) (lf 811075) (lf 15638257891) (lf 3506553)) (node (lf 1876141) (lf 1695823) (lf 1990771) (lf 13825761358)) (node (lf 166029410254886) (lf 12617996333166656897046) (lf 1056881) (lf 14630469699))) (node (node (lf 1812111379) (lf 1531963) (lf 123709890928797) (lf 3539287)) (node (lf 10537361555) (lf 1630279) (lf 1049465172316979368) (lf 3506559)) (node (lf 100616656707719) (lf 925773) (lf 7852679253) (lf 16241680498)) (node (lf 16174686383) (lf 6510288983) (lf 3383707) (lf 117661569302606))) (node (node (lf 14161436819) (lf 102816283967642) (lf 6510321753) (lf 3342691)) (node (lf 51129237069845) (lf 15638012103) (lf 129758144512170) (lf 126454038577176)) (node (lf 32438747504683) (lf 133604958691475) (lf 1892567) (lf 138550143057966)) (node (lf 133603213615283) (lf 977398781112287384) (lf 3211559) (lf 131955757547606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181a425c6d70d01 0x1041a5484d8d7a 0x21462688818909f 0x1c0a429c3eb0dfd) (w 0x206242ac81d07d6 0x1af435d485390a6 0x1aec35e86a290af 0xfd61fa82dc8d47)) (q (w 0x1adc42cc6d70c05 0x1af433a485b8386 0x162a42fc6bb10bb 0x1b542db486189a2) (w 0x1b5c35b48638bbe 0x175c35d858e90cb 0x21a636b86d490cf 0x1ada435c5b70ce2))) (q (q (w 0x218425b884b9096 0x1b5c30f486d89a2 0x21c61b0883890df 0x12f4439c5d90d0d) (w 0x21a643486b690eb 0x21e643088778b6e 0x184a43dc6b70b19 0xc7c20f486590ca)) (q (w 0xb0c16384fc90fb 0x220616f834890ff 0x5a441c2f10691 0x1a7a442c0230086) (w 0xd8441f48878dae 0x222e01f834a9113 0x702446c19703a9 0xd84407488f829e)))) (q (q (q (w 0x224e10182789123 0x225640784310e4d 0x1b7c2db489786c2 0x226e1b087b09133) (w 0x46a44ec14f0389 0x11c43f9489f8156 0x11d440248a188de 0x70a450c8a10fea)) (q (w 0x81400b48a38312 0x1b0c30648a58256 0x4bc0fb85f70c1b 0xbfc26284de914f) (w 0x22a61128576898b 0x16e42b482850b39 0x164435185309157 0x22b62dc850909a2))) (q (q (w 0x16b2457c21b040d 0x712458c1af0362 0x145c29a48b38c0e 0x22de2288486916b) (w 0x50a45cc51709f9 0xfe424448bb84b2 0x22fe057811a917b 0x1f7a460c0af022d)) (q (w 0x46405788c380b2 0x16408c48c5822e 0x1ef43a18016918f 0xfcc05780c69193) (w 0x23362ef86c69197 0x191a33bc6790ced 0x78c15a48cf8d4e 0x192633c864891a3))))) (q (q (q (q (w 0x8dc469c5d70c2d 0x39c074801691ab 0x198636b866081d3 0x176c31348d78ce2) (w 0x236e365862091b3 0x5a46cc8d90cd1 0x228246ec7c10e8e 0x198436348df9182)) (q (w 0x1d843ee801691c3 0x1d2c3e2801691c7 0x1e7c39b801691cb 0x23a60d982a891cf) (w 0x18e2475c2b1056a 0x23b62fe82c90ba6 0x16da477c383002d 0x118424348f18db6))) (q (q (w 0xfe41fb82dd11e7 0x117416e48f58912 0x6dc15948f788c2 0x23ee15185b111f3) (w 0x109245dc25b1175 0xfd247ec4590632 0x202447a43ef87de 0x1643f043f58f82)) (q (w 0x11e43f948ff8ede 0x1ef447a490188ee 0x241623a89038ff2 0x241e46e804f0fc1) (w 0x714484c5d90c11 0x239402787e29217 0x1f7c0278016921b 0x243423887bd0e86)))) (q (q (q (w 0x11cc23c87f4921f 0x2bc487c90f1223 0x244e08c8117014e 0x1dc248ac8590d8d) (w 0x109a48bc7e300b2 0x1643b648ef91de 0x246648b84710fbe 0x246e3c484750f15)) (q (w 0x24763fc84751011 0x5a3a7c74f002d 0x2486077891f81e6 0x11e43de87430fe6) (w 0xb1420f492388ee 0x11bc40449258586 0x11bc4094927902e 0x1b5c30949299042))) (q (q (w 0x24b643282369257 0x186a497c78d0b1e 0x12b42d545db8bb6 0x1af432c49318956) (w 0x24d636b86549267 0x1ccc00b49378d6e 0x1a9c36e49398f0a 0x18262db86091277)) (q (w 0x2b4062493d838a 0x1774305493f84ae 0xaca4a0c1c50c17 0x2516151894383ae) (w 0x1e224a3c45905b9 0x1b224a4c78d07be 0x16408e494b8d96 0xa3c0ed8142929b)))))) (q (q (q (q (q (w 0x1e8c3fc87430eda 0x13c08c494f8366 0x22ea4a9c0f112a3 0xa4414a88350ec2) (w 0x255e0eb814292ab 0xfd24acc7610efe 0x20d44ac43f588a2 0x256e02c81d092b3)) (q (w 0x1ccc3c38953002d 0x173430749538f0a 0x1dfa2fcc5f903f2 0x50a4acc95903b6) (w 0xb224aec7f90e86 0x4ac13c495f8c5e 0x12b42d649618252 0x258445d89638956))) (q (q (w 0x20d43b0814292c3 0x96412d896112cb 0x4bc2e985fc92cf 0x17f603c84228ba7) (w 0x45a4b4c04d0231 0x25b6076896b814e 0x9e24abc1db12ad 0xa44157896f835a)) (q (w 0x25ce14a827a92e3 0x1e8a4bac0f50239 0x1daa4bbc7a708e2 0x23724bcc04f009a) (w 0x25ee07a80f101da 0x4724bec197039d 0x2606078897f809a 0x260e07880ed002d)))) (q (q (q (w 0x18524c2c1df055d 0x8e4135898791b6 0x262e24b84fe9313 0x198a4c6c0ef022d) (w 0x264632b898f8d96 0x23dc24149938822 0x265e178834c932b 0x12ea4ccc2e90699)) (q (w 0x1b142f2499b8d0a 0x267647b84868bcb 0x1e324cdc5d71335 0x213430b499f8b82) (w 0x121a4d0c1c5109b 0x268e02c834b066e 0xa8c4d2c1e10565 0xea40848092934f))) (q (q (w 0xb0417d4109844e 0xb0c19b82dc9353 0x4224d5c4870692 0x32c242810980de) (w 0x41404949ad819a 0x45c1d2822700e2 0xac4056893f135a 0x5840ea493f84ae)) (q (w 0x26be1b5880a935b 0x134425d49b19076 0x1cbc3b480169367 0xea40838092936b) (w 0x1cfc00b410780e2 0x170440c49b78f72 0x26ee09381669373 0x1b7a4dec1750a75))))) (q (q (q (q (w 0x170440e46df8cf2 0x7ec13c49bf8b7e 0xc0429d49c1851e 0x1a962ec86a49387) (w 0x20124e2c3df0ed9 0x271e38e88210876 0x23924e4c4d90605 0x3cc4e5c34d0056)) (q (w 0x1d424488a10fc6 0x1a424e6c11b0232 0x274635b89cf8dae 0x46405580a7123d) (w 0xf8c37c89d38236 0x1d2c3e283ad1142 0x11e423887e300b2 0x275e17a834c93ab))) (q (q (w 0x1d2c3e289d31141 0x90c456881893b3 0xbac20089cc93b7 0x27544ec834d13b6) (w 0x11c43f18059075a 0x7640d0440188f2 0x2f401481d303aa 0x8fc03a80f301ea)) (q (w 0x273608d811913a6 0x20724eac4cf0a75 0x228402c8401139a 0x11e43f187c5075a) (w 0x11c440d88210e96 0xa2c0c4826c8803 0x3943d3871d139b 0x9724ecc0cf01ea)))) (q (q (q (w 0x207a4edc137027a 0x156c2ae848d0ab2 0xc1420e858f09e6 0x17641a786b70d2e) (w 0xf8c01581890bbe 0x1e9c457861f0c4a 0x3d44ec86f9017a 0x4644e9823f00ea)) (q (w 0x228412185b50236 0x11e43f187c5075a 0x1dc440d88210e96 0x24ba4eec4710802) (w 0x12640a785590ab6 0x1f142da85791032 0x24be3c688170e96 0x7c4140827b0f4d))) (q (q (w 0x184c36482350b3e 0x1adc35c85df0baa 0x24bc40f855d0b1e 0x1be421183e30852) (w 0x29c03c80770f1a 0x90c2da8095047e 0xeb445080ef08e2 0xc141b28426925f)) (q (w 0x1a4435584f30a86 0x3bc497811693bf 0x1dc44ee8055121e 0x22843f188210802) (w 0x10061d6847908e2 0x2072497c6bd0d5d 0x133c4eec8510a76 0x1aac2ef86b70b1a))))))) (q (q (q (q (q (q (w 0x206424785b50a8a 0x2786410855d1036 0x278e016834d0fc5 0x53c40e81df0ee1) (w 0x18542c6823310a2 0x1ab42ef85d50d6e 0x16d42a289e10d56 0x157440d8819091e)) (q (w 0x221c34849e19042 0x142442884ef0a62 0x1140cf81df103a 0xaac13d827902fa) (w 0xaae40d874b0b6a 0x141c28485371039 0x1ae44ee858c910f 0x221c2ce86c90baa))) (q (q (w 0xa04110825d02f6 0x16d44ed82ab0566 0x157440d8819091e 0x7c43d381e71042) (w 0x207c121857f13c2 0x1fd42c1878d0af6 0x25bc15942ab8802 0x1e9c15588bb0522)) (q (w 0x90c4f081e703e2 0x1e342bf88170e96 0x1fd42bd881f0b06 0x1b5c35542ab8802) (w 0x2776283853892df 0x133c2cd85070a6d 0x16d42c7858d08fa 0x14ea23ec6c70d6e)))) (q (q (q (w 0xbcc1a649e582f6 0x27a619b832893cf 0x1644f5c423084e 0xd224f6c1bd11fe) (w 0x5a4f7c2c10586 0x53c40549f180aa 0xfbc1eb49f38f16 0xc644fbc34713eb)) (q (w 0x27e61c180a9084e 0x18524e7c9cf0d8d 0x27f635689fb8d96 0x27fe1a483cf084d) (w 0x15142cf88cd0d55 0x23362da81f10516 0x11b2500c2f3069d 0xb3c492842701ca))) (q (q (w 0x280e16182c5059a 0x1c2c502c4451199 0x244c07a80e50e6e 0x1d7c12e855d091e) (w 0x4d439987530eae 0x241c50180170262 0x13c155847308de 0x15ec2bf858300aa)) (q (w 0x11b41d083d6940f 0x109c2118319068e 0x282605a80ef0706 0x1e94505c0ed022d) (w 0x15742478445119a 0x1e2c40588110e36 0xaac2378a09101a 0x2d42bd857f0b06))))) (q (q (q (q (w 0x37c08b4a09940e 0x281c05a8a09141b 0x9740bd8302940f 0xb741fe810b0442) (w 0xc641a384570096 0x1bc4ed84270846 0x13c08b823f00f2 0x8841544a0981de)) (q (w 0x284635b8590941f 0x14d430184cf0bbe 0xacc0bb81e50386 0x14a44bb8189141e) (w 0x109c0cf831904fe 0x8fc03c807713b6 0x1d0c02c82430b6a 0xfac23989190ffa))) (q (q (w 0x244c50482ab0dea 0x13c02a88c901de 0x228420087f90f7a 0x28261b087fe847f) (w 0x284e134886f0d6d 0x2324077823f022d 0x13c02a8a071142 0x1044f4423f8802)) (q (w 0x3d413f84270846 0x79c0f883650f42 0x27a63dc85450a86 0x1fb445d81e108f9) (w 0x16341f584d10de6 0x1aac2ef86b70b1e 0x1fbc2ae848f13d2 0x15fc2bd87870fd2)))) (q (q (q (w 0x1f843f387eb0b06 0x16d411f873f0fbe 0x11cc23784010486 0x3d408c423f8556) (w 0x15140f887a108fb 0x163c35b85df0d56 0x123c4e986f307d6 0x1e1c3f487ef0aba)) (q (w 0x1fac2c1857f0af6 0x1ee439f87df0fc2 0x11cc23782430b6a 0x27a605a80169177) (w 0x4741908a078172 0x279c00b4a15884e 0x211250bc0ef01e6 0x130426f4a198a72))) (q (q (w 0x14a250dc4a905fe 0x15ec41d4a1d8956 0x15e44004a1f8afe 0xd3250fca1f0ff6) (w 0x3cc00b8a218056 0x22ec08d811900ea 0xaac5018401047e 0x1d0c2c1825c9177)) (q (w 0x247a511c131026a 0x46c08c80750172 0x86c110827a923f 0x289e4a586b8944b) (w 0x22ee2008a231175 0x274c08d80af0e85 0x8fc2008a031176 0x46405c897a9177)))))) (q (q (q (q (q (w 0x15140f887a50236 0x163c35b85df0d56 0x22fc37b8a2387d6 0x202c408848f0aba) (w 0x160c2bf857b0f16 0x8fc45d88a1101a 0xaac23782430b6a 0x1d843ee891e847f)) (q (w 0x28a605a898c9177 0x28ae027805511c6 0x24a43f888031176 0xaac2398401047e) (w 0xaae5148016847f 0x2852200c04f00aa 0x285c45dc11d07a6 0x79c13f87a2942b))) (q (q (w 0x71c119817d0312 0x8ca50bc6030c26 0x28be0e38a2d909a 0x28ba518c84d038d) (w 0x67a517c1f10312 0x9ec13f8a33835e 0x1f8c07a804f146b 0x1d2c1d684791142)) (q (w 0x1544c18a34946f 0x1045194a39809e 0x2012519c27b04fe 0x3d451dc7e308ee) (w 0x1d2c51987c51472 0x28fe36185c2947b 0x290609780030bee 0x1e9a0c1c1830316)))) (q (q (q (w 0x6f440f8a2f147a 0x157c2c74a4383ce 0x13cc18582c907ce 0x17b400180a50316) (w 0x17242e6862f0b8e 0x18ec31e863f0b8a 0x128415c801f05ca 0x1a1411b84b9097a)) (q (w 0x175c35b86930c2e 0x181430385df0baa 0x11c423985b50c06 0x10044bb418b891e) (w 0x1e843d2879f0e6e 0x712185c47308de 0x62e09181f30316 0x20443ec84011001))) (q (q (w 0x11c40c5875f0fde 0x62e521846f08e6 0x7c43f58a390f5d 0x1f443ab884108e6) (w 0x79c0de818b1036 0xf9e1f5858e8317 0x177c37a855b0d6e 0xe1450b89130ab2)) (q (w 0x13c02a801701de 0x1fe43a187df0932 0x24442da84710ffa 0x8da2e3c57b1142) (w 0x1adc30b858f0766 0x181c2ad85df0bae 0xe140e385590c06 0x1543d388e50312))))) (q (q (q (q (w 0x1f8c51e8499009e 0x1d2c40b881b0fea 0x24444508a030b8e 0x16d40f3818b0af6) (w 0x24320c5c1bd095e 0x1f8c51e820500aa 0x8ca2e3c57b1222 0x62e0c585c99342)) (q (w 0x27aa2e6c6cb0d59 0x201447280ef0706 0x11dc488804d00a6 0x1f1448b8771067e) (w 0x3bc1c189ec8bdb 0x23fc3b58053136e 0x2d408b463f92f2 0x15439782aa93d7))) (q (q (w 0x25e4501863f00b2 0x11bc239891911fe 0x62e0c582ab8bda 0x27b62a289fd0469) (w 0x62e0c5814f0555 0x18542c783b30469 0x1ab42ef85d50d6e 0x163a155c5b50d56)) (q (w 0xee41d7823510ca 0xaae2da82ab0a8e 0x79c0f88a370f4d 0x1f8c2ae80590556) (w 0x15fc40f89110fea 0x62c41088190af2 0x28f602c8a388773 0x1d0c3de87df0f46)))) (q (q (q (w 0x1eb2521c47108e6 0x1fa43a987cd147a 0x79c0f88a430afe 0x28f62388a1f08e6) (w 0x1d4c3e684011015 0x11bc522c57f0fd2 0x139c0e14a4788e6 0xd9421184290b36)) (q (w 0x1aac36485450a8e 0x1ae42ef85d50c06 0x3bc2da858f0d6e 0x1f7c02780551192) (w 0x1bd2273c47108e6 0x292e1f58a499226 0x2324077891909ce 0x11cc3ef804f00aa))) (q (q (w 0x1ff440188a108e2 0x28f42388a1f148e 0x200a273c18b0772 0x291e50f8a3d8aba) (w 0x291c2bf855d1079 0xee42388a1f09ce 0x10043c3418b8316 0x160c3c287330f16)) (q (w 0x11cc237818b0773 0x1adc525858e89cf 0x71a525c4710b6a 0x290c0a28a4d8312) (w 0x1aac2a281e70482 0x123c52585df0c06 0x1fec07780b30aba 0x15f42c088c91002)))))))) (q (q (q (q (q (q (q (w 0x24643c4804f00aa 0x22843fe88030fbe 0x8fc239847109ce 0x51425e44e78316) (w 0x150c0f383b70482 0xede34086ab0a8a 0x163c1f189130df1 0x2cc1db85df0d6e)) (q (w 0x13c02a88e501de 0x1fd42ae848f0fc6 0x207c40c89111142 0x1e342be85810b06) (w 0x62c27388211036 0x28e20c5c23f0b6a 0x141c29a43b78402 0x28e6059811689cf))) (q (q (w 0x2394077853f0b0a 0x24443f1804f00aa 0x1be2525c4af1142 0x29464898a4f849a) (w 0x207c2be8a538f1a 0x15447280ef1496 0x228448887e3009e 0x15144fe82389497)) (q (w 0x1ab4365868293fb 0x20642c08a5294ab 0x15447280ef1496 0x244445087e3009e) (w 0x150c20388049497 0x1884356859f13b2 0x18142ef85d50d8e 0x45c14081c50c06)))) (q (q (q (w 0x17b4057814f0562 0x15742c1878d0b6a 0x207c2bf8819091e 0x71a529c81b0af6) (w 0xa042ce4a578c0a 0x93452986f894b3 0x208452585830f1a 0x18fa525c18b047e)) (q (w 0x4d4154463f8f72 0x39400b82b10266 0xfc501897b01de 0xc2c502871694a7) (w 0x11cc07a80e500aa 0xac408280c48617 0x296e1d28092820b 0xac406280cb051e))) (q (q (w 0x8fc1858a5294bb 0x312185ca4b08de 0x15400b8a5380e2 0x1f043a386f7022a) (w 0x8fc01f830b0fc2 0x934525847308de 0x244c373430b8316 0x297e50189b70802)) (q (w 0x297c02789130de5 0x45a52fc9eb120e 0xc2c52f8a618046 0x934525847308de) (w 0x12bc2c2848f0316 0x1fc2185c53f0456 0x161418589291456 0x8ac5258473095e))))) (q (q (q (q (w 0x1004401430b8a7e 0x24a43f887dd0ec2 0x298e07788c89457 0x1bd402a804f1226) (w 0x2914532c8a10fbe 0x11bc0c5824d0616 0xc2e525847108e6 0x1ff43f584011019)) (q (w 0x28aa522c7d10eae 0x29141858a2b8aba 0x292c237847308e2 0x20443ec84008617) (w 0x29942bd875f0fde 0x11bc0c5830b049a 0x62e525847108e6 0xc2e3c4857d1001))) (q (q (w 0xc2c2c1857b0f31 0x5140f382408617 0x29160778a388803 0x1e2402a804f1192) (w 0x62c1dc88a10fbe 0x292c237847308e2 0x17142e180028317 0x170e190834a8773)) (q (w 0x171605b80b3002d 0xfac433c8670d99 0x16d4523859f049a 0x39408c4a4b9006) (w 0x9f40d6819e94cb 0xa0414582af0f46 0x6b41574a678e86 0x29a60d1819f0522)))) (q (q (q (w 0x9fc03b8a210179 0x1a0e46d868294d7 0x28c4536c24d046d 0x29ac4bb818914df) (w 0x299c525814f14d2 0x11143fe823f037a 0x1bd453287191006 0x17143c480950fea)) (q (w 0x24443ef89d30b86 0x280c3a1818b023a 0x5d40b44a679142 0x77c29b81d30052) (w 0x1d0c28385090ffe 0x7540eb81a094d7 0x29b40a28a7183a6 0x168436385df0c26))) (q (q (w 0xa2c52584af14d6 0x1bd43fe85b512ee 0x200c5328719088a 0x17143c480950fea) (w 0x24443ef89d30b86 0x280c3a1818b023a 0x29ce533876d1142 0x13c253ac1df1411)) (q (w 0x109c2ef83050d22 0x29de2d080790d8e 0xa40be8281002e 0x29d40e981d1055e) (w 0x1d0c2da84af14d6 0x177c309823494d7 0x163c13d86b703ce 0x292c12683eb0502)))))) (q (q (q (q (q (w 0x1db45398a6b148e 0x170c2e2878914ce 0x8fc2da811d012a 0x1bd448887df0ffa) (w 0x1114501874313a6 0x62c4508a650e32 0x295a533c7f51006 0x9b452bc6210baa)) (q (w 0x624539c14f14d7 0x29ee4a586a094f3 0x74415781af0341 0x29e43b68a7514fb) (w 0x1bd422287fd1496 0x3cc067874313a6 0x1c64401828b01ea 0x77c29d4a4b94ca))) (q (q (w 0x1ffc267876d14f3 0x9b4430858b0312 0x177c2ea861f0d72 0xfac2cf86c70d92) (w 0x1e242c087fb0aba 0x25dc1458a4b0616 0x111453380cf01ea 0x200c4e986f50e32)) (q (w 0x16d43fa87fd0e86 0x22845328a03047e 0x221c53b4a4b8316 0x50c014817511ca) (w 0x68407a828f023a 0xabc0be81af0b86 0x22842da81d303a2 0x1f8c40d88170e96)))) (q (q (q (w 0x132c42848879222 0xc14278817d03aa 0x1a84298834b069a 0x1b242ef85d50d22) (w 0x207428485a10d8e 0x206c2da888703be 0x272a348c9110fc6 0x4742e1888783fa)) (q (w 0x1e9c4ab80f504f6 0x205c140828b055e 0x1d2c532871d1042 0x9ec443811c9397) (w 0x170c0d080f5051e 0x24444f148878e96 0x17f408e49e388e2 0x75c44345fd81de))) (q (q (w 0xa40e981d512ae 0x170c4728817023a 0x752533c5fd0e96 0x255c0eb888713c6) (w 0x10a42fe88e5102e 0x24443f185c30d22 0x29f4238874b1142 0x1a442148a6701ea)) (q (w 0x170c410823f1396 0x292c23887e30e96 0x1a460c588a11222 0x7c42ae824d0555) (w 0x151a443c579103e 0x11c444349578aba 0x7042008544910f 0x17542eb86050d5e))))) (q (q (q (q (w 0x1e9c31086230312 0x157424780f513b2 0x2dc40f8819023a 0x1006450857d0b02) (w 0x295a4e5c9090381 0x23524ecc269029e 0x53c53748d5849a 0x11c404f88871032)) (q (w 0x3bc47248878312 0x1e342e28401023a 0x1be423e87a7110e 0x1f8c3a589d30b86) (w 0x1006450891108e2 0x11f611b88650b21 0x206c34884010ee1 0x8fc52584711042))) (q (q (w 0x10064508a030316 0x1884348c6cb0c09 0x221e1ce846c90cb 0x274e093812903a9) (w 0x274c50a49e394e2 0x285650184010316 0x1cdc247855d1409 0x1ccc3a9875f0e16)) (q (w 0x238c47280170eae 0x78c15482ae940b 0x2812525c1370272 0x3d407780e513ce) (w 0x15fc2c1818b01e6 0x281650184010af6 0x157439b81f113f9 0x1cbc13f814f091e)))) (q (q (q (w 0x1d5c39987530ebe 0x254094812b0ec2 0x2854502811d1176 0x15ec2bf85830316) (w 0x1fba3b0ca030802 0x1e1a4fec81f08e6 0x2082502c78d08e6 0x108a50ac7f108e6)) (q (w 0x7543b54a5781ea 0x109c0a2814f0092 0x2d41e98237136e 0x47430980950172) (w 0x1e8435b80f50bbe 0x9341f588cd0b1e 0x1c5c379848f088a 0x16d423987eb0fd2))) (q (q (w 0x109a533c55d0afe 0xf4c4728a6f8092 0x9fc08e80b9016a 0x79c0f887a701ea) (w 0x299c37c824d13c2 0x281450a8a65117e 0x160c0c5876113fa 0x1d86200857b0afe)) (q (w 0x28ec23784730fc1 0x1bdc1268a2293c3 0x160c3c585b5117e 0x15ec23788110aba) (w 0x20344058811091e 0x288e2bd857f08de 0x9aa51dc2810561 0x188c51d859f0812))))))) (q (q (q (q (q (q (w 0x1abc2ef85d70d8e 0x16d40f885450d56 0x2e452889ec94cf 0x160c3c6811d012a) (w 0x260a538c57b103e 0x1f145388a7793ce 0x157453387a70e96 0x15fc40c881b091e)) (q (w 0x1e342bd881f100a 0x2784511823f0b06 0x62c20087611252 0xd3c02488e494e3) (w 0x9fc1ea80b9016a 0x29c40f38a77023a 0x123c2ae8a670f4e 0x1e3440c881f100a))) (q (q (w 0x288c3e2874b1036 0x8fc3b0892913c2 0x15ec2bf85830316 0x273c279418b8802) (w 0xfbc527858e847f 0x9ba200c7c507b2 0x1774314476183e2 0x13f428385a08bbb)) (q (w 0x1c6424d84450516 0xbcc17a87f91006 0x18a623885b5069e 0xa2c4e7c55d0b3d) (w 0x18a450a8717088a 0x280c07780e5002e 0x14fc239818b0b6a 0x37c145871a8c53)))) (q (q (q (w 0x157428388dd0b3a 0x126c1a784fd05e6 0x24a44f087c10afe 0x16d431488a1124e) (w 0x18a629f846f0316 0x16d4222828b0b3d 0x293e05c811a9447 0x288c38d80df11ba)) (q (w 0x11bc45089290aba 0x299e30f85df0d8e 0x1c5c538c55d1445 0x299c18f80e5142a) (w 0x11cc0c580450c52 0x187c2ef86c70252 0x1c5c45d87188c53 0x1fc445d880294cf))) (q (q (w 0x280c5328a6714e2 0x1bda538c47108e6 0x29c445080af049a 0x18a408e8095046a) (w 0x1b1c0f8812908de 0x175430a861f0bbe 0x223c40546298c42 0x14c52f4a7191fe)) (q (w 0xc7c3b5824d14bf 0x28ac2a38365084e 0x11c4239846f0316 0x11bc52f876a9457) (w 0x1544774a5f88e6 0x15741f348ef863e 0x28ac4778a1514be 0x7c4094818b0b6a))))) (q (q (q (q (w 0x1abc30f85df0d6e 0x280c02086230bae 0x1814314857f14e2 0x11cc0be86210baa) (w 0x1543b54a2b88de 0x28ac077801700a6 0x29c450180410252 0x175430286290afe)) (q (w 0x11bc239817d0c42 0x126c18f84fc9457 0x67441287e90362 0x28ac0de81c7029e) (w 0x62c2bf8a711406 0x5f4094847308de 0x1754302825f0a7e 0x28ae31480410c42))) (q (q (w 0x6c42a2848d09f9 0x53c18f819d148e 0x24643ef81bd038e 0x11c4239818b1142) (w 0x7c412f817d0252 0x1abc31085d50c0a 0x18a402086230bae 0xf9e12683e68c53)) (q (w 0x26da314ca2b0c51 0x23bc08b8023016a 0x4a4239818b0082 0x29bc00b4a2b9406) (w 0x2e405a8a5f87a6 0x4a45018a2b023a 0x10402a89e89457 0x27843e08119022e)))) (q (q (q (w 0x27a6094846f1456 0xe7408b80790711 0xc7c515c427084a 0x27a445087bd0fbe) (w 0x62c3148761019e 0x14fc0be847108e6 0x27a603c81168c53 0x1e8c18f80f51455)) (q (w 0x62c45087bd0fbe 0x16a515c47108e6 0x47447787a1032e 0x62c003800d016a) (w 0x14fc3148a2b08e6 0x297a537ca030252 0x28ac53781170172 0x280c094853f0c52))) (q (q (w 0xc7c02a8a0094bf 0x11407787a1002e 0x62c5018a5f01ea 0x14fc3148a2b08e6) (w 0x1544f34a5f8252 0x29de237897b14df 0x8dc53ec0950239 0x177c301861314e2)) (q (w 0x1bdc12683e70d6e 0x1dbc0a78a7711be 0x202c3d2855d032e 0x15fc52f892913c2) (w 0x62c2da86291456 0x14fc0be847308de 0x22842c1878a8c53 0x5c02c8a0094bf)))))) (q (q (q (q (q (w 0x3d402280ef033a 0xc7c27e81b113fe 0x1e443c389ff8936 0x280609485830afe) (w 0x674538c0590695 0x6c4515825f008a 0x1e242c0849b09fa 0x1f7c18f87f90252)) (q (w 0x11cc29f8a031402 0x11bc3148a5f08e2 0x25340ce4a7f8316 0xe741c4800d0166) (w 0x6c453f8427084a 0x97c2c0849b09fa 0x1f7c5158789063e 0x297c5018a010ff2))) (q (q (w 0x11bc0c5853f0c52 0x18a6094847108e6 0xe141a58055121d 0x28060c5831f084e) (w 0x232453fc0550695 0xc7c500804501de 0x11cc0c587df1002 0x27fa540c4710c52)) (q (w 0x2a042bd87ef1062 0x4a4239818b1406 0x11c43148a1f095e 0x22842bd881093ff) (w 0x11bc31489ff1503 0xc7c24d85048c53 0x27fe3f788310ebe 0x1db4541c14f0979)))) (q (q (q (w 0xb42ef81d50d02 0x16841a786c705be 0x1c64464828b00aa 0x394079842912ee) (w 0x109c20f80f501de 0x140424685530a0e 0x200c3ef831f0a0a 0x2a0450189ff0af6)) (q (w 0x16d450f830b095e 0x11c4239846f0316 0x10a42cd46818c52 0x3bc2ef84250d8e) (w 0x1542a2890f0d56 0x291c3c4834f03e2 0x141c2578581098e 0x1414280848d0936))) (q (q (w 0x200c3ef8a2b063e 0x62c2da87f90e86 0x14fc314847108e6 0x126a4ffca030d02) (w 0x27fa515c12d094e 0x221408b4a4793d6 0xc7c239873f148e 0x27fc2bf8a2b0a0a)) (q (w 0x62c314853f1406 0x1cfc503811d0d02 0x14141928473063e 0x1a0429f857f1456) (w 0x280c4ff818b0c52 0x9ac43786c6910b 0x7c41458a23148f 0x3d407287a10e2e))))) (q (q (q (q (w 0x28542ae8885019e 0x28ac282831f140a 0x280c4ff85830afe 0x14fc31484730316) (w 0x27dc45f48858d02 0x151c1f383650dee 0x177c2ea86ab0d72 0x1f042da86c70d92)) (q (w 0x29dc3d281f10aba 0x15408d46ab88de 0x1c6c06f88dd13ef 0x29dc3d286ab1446) (w 0x1f043a38a070aba 0x11142cd46ab88de 0x281c355811693ff 0x13fc28283390646))) (q (q (w 0x1d1c52f857f0936 0x249c49489e10f82 0x1a0429f88851142 0x18a60c5846f0c52) (w 0x1e9a340c1e71459 0x1aae0f381f104fe 0x281c4868323069d 0x1f141ea80b9016a)) (q (w 0x1412442c33f0e96 0x167a494c045008e 0x271c38e828b148e 0x1e9c0f888e501be) (w 0x1d2c3e285b51306 0x279c50ac0cf1042 0x1f142bf8a2b1252 0x15740c58885022e)))) (q (q (q (w 0x1e342bd881f1042 0x22844f086290b06 0x45c4948a1500aa 0x28ac40f855d110a) (w 0x160c2bf857b0f1a 0x1f140c588a113c2 0x247a4f3c6291042 0x244420083d7004e)) (q (w 0x107c18f831d0fc6 0x167c2a3842906ca 0x175c35b86c70d5e 0x9ac30f86230bbe) (w 0x1f140c585b503e2 0x18a441088170e96 0x5f4136440193ce 0x2856283859c8c3f))) (q (q (w 0x15ec48889f70fc5 0x10063148401103e 0x1f8c511c31f14fd 0x18a40c585831222) (w 0xc7c1a74a4793ce 0xac48887e314ef 0x23940c581150172 0x18a44f380ef01e6)) (q (w 0x2a1e18f834a950b 0x279c0c589110fc6 0x157440f4a898c52 0x1545444a8b8af6) (w 0x100454589110fc6 0xa2c523878d150a 0x3cc3d3871d11ca 0x208407a80ef01ca))))))))) (q (q (q (q (q (q (q (q (w 0x100606789e70c52 0x1d2c523ca07022d 0x18a43e28401150b 0x160c355878c9513) (w 0x2072355c57b103e 0x10c2824a8d86b2 0x28ac5448a8f8082 0x1f140c5857f0af6)) (q (w 0x15741554a898c52 0x109a549c1f11523 0xc7c4878a9593d2 0x2a2448887e300aa) (w 0x10044f386290316 0xe2450087e29513 0x4741e980791222 0xe7454486290f8a))) (q (q (w 0x279c2008427084a 0x281c48887e29403 0x4745008325063e 0x1d2c4f384011512) (w 0x62e0c586290f8a 0x10063f184710fbd 0x18a648888a1063e 0x28424f3c3610fd9)) (q (w 0x13442c84a0189a2 0x11cc39f8a469423 0x18a418f83250586 0x2a2628b84fe948f) (w 0x2a5e3b8814f0b91 0x2a1254cc55b0a89 0x291c31482c3064a 0x18a44428116948f)))) (q (q (q (w 0x1e92542ca4713c2 0x2a6e0f381f112e6 0x93447f814f0b92 0x237c50386f7023a) (w 0x297c54087471016 0xcfc1918a8508de 0xb0c0c58a4713c2 0x1be246fc6290afe)) (q (w 0x2a5c1eb824d07de 0x206440b8053004e 0xb0c3a58a070afe 0x3bc472841d063a) (w 0x3d43d381f1008e 0x207c2c1878d11be 0x16aa523c6290af6 0x291c48f4a858ab6))) (q (q (w 0x291e31482c30e96 0x1e9a54ec19703a1 0x15454b898303e2 0x160c3c6811b00b2) (w 0x15ec40f857f1032 0x237c023874b140e 0x291c4f082c30c52 0x2a7e1f780ca952f)) (q (w 0x2a5c121824d0df2 0x281c52389e10636 0xb0c3a588170f1a 0x237c02386290b06) (w 0x1f44fa86f6948f 0x249c52f88dd049a 0xc7c18d8055068e 0x237c02386290586))))) (q (q (q (q (w 0x1bca4faca4708de 0x1f9c18e824d153e 0x46c4fa89e1140a 0x18a42c182c3140e) (w 0x291c23988df008e 0xc7c3a349f58486 0x7c42e44a978e7e 0x25ec0a787a5153f)) (q (w 0x297c540880b11fe 0x27d42bf831f00aa 0x11cc54b8a070236 0x237c0238a4708de) (w 0x1fb2550c2c30c52 0x13fc2c8851709a2 0x23ec2ef819d0d6e 0x53c1ec82330c26))) (q (q (w 0x14c013876b07ae 0x3bc3d0801703e2 0x1fa420e841b01ea 0x2a844f08a0513fa) (w 0x62c2da89f50236 0x15fc2bd8a2b0b06 0x11bc2398a97140e 0x18a446f8047148e)) (q (w 0xa042d746298586 0x145c2d548df8ab6 0x22ec02788ee93eb 0x291e12686f491df) (w 0x90402c817102cd 0x1c03c807f023a 0x11542d48389055e 0x16042be8427084a)))) (q (q (q (w 0x14c00b41678b06 0x45c07a80ef033a 0x147c48f8041140e 0x28ac28284fd0252) (w 0x152254bc57b0afe 0x10408c4aa183e2 0x126a552c0451547 0x126a553c57d0b02)) (q (w 0x672554c12d058e 0x46c02a805912f6 0x2aae0948045140e 0x46408b804f140d) (w 0x672555c1291556 0x11402a80591306 0x2ab609481170236 0x14144f087c5110a))) (q (q (w 0x15ec55484fd0a3e 0x18a449388a10afe 0x1f0455548858316 0x13f428f888508de) (w 0x15fc2bd8aa90a0a 0x62c450892713c2 0x4a428248858c52 0x15fc2bd88ef1456)) (q (w 0x251a477c427058a 0x2aa620f894788aa 0xbbc555c921084d 0x279c3f142ef879e) (w 0x1f1423987b8955f 0x100648884009563 0x2ace07b8383084d 0xac464847111c9)))))) (q (q (q (q (q (w 0x2a5c2004ab587aa 0x2ad41a78ab79562 0x46408d80f301de 0x2ae644286290316) (w 0x22143148ab70315 0x13f428f819c956f 0x1cec16380f50a0a 0x2a52477ca9711de)) (q (w 0x23bc4878a9581de 0x2adc027805500b2 0x2ae444286290316 0x4f42ba88b08c53) (w 0x23be1d18574910b 0x108a487c29504f9 0xf5a074c45b01d2 0x2a5e00a83ef0152))) (q (q (w 0x16ba55bc14f145d 0x1a443564ab9843e 0x150c2838a849577 0x2af6442819e950b) (w 0x9f455fc2970411 0x156c2d74ac19466 0x108a562c4291587 0x115455e4ac781ee)) (q (w 0x9a255ec42304fa 0x1a9c34b4987930e 0x13cc564c6250d2f 0x207c3d381890ec2) (w 0x16c411485aa9597 0x6bc0d981d0959b 0x2b460b881d0959f 0x7540b8802902d1)))) (q (q (q (w 0x11bc3a34ad383a2 0x1140ea47478e96 0x2b5e3b88ad593c6 0x205c177c2ef05b9) (w 0xbba56cc2c10e96 0x2b64239873f0fce 0x278420f845508b2 0xf3c160818b0696)) (q (w 0x16ac114857485df 0xb5c1e7c3390b62 0x278419487e70836 0x11c2bd86290316) (w 0xb5c19b83ce8e7f 0x18a40c589270656 0x1a0c3b043cf8af6 0x123c0a78189097a))) (q (q (w 0x1d7c4e9872f0e6e 0x5c3ab87330ea6 0x11cc39f82f312f6 0x15fc2c1862908de) (w 0x3bc06782df0af6 0xb041778047079e 0x2b5a341c3d5023a 0x2394247802d1596)) (q (w 0x206c3c68819103e 0xf3c077868301ea 0x33c1778305008e 0x18a416083d5023a) (w 0xbbe2bd857f0b06 0x9aa341c74b123d 0x624278492783e2 0x13c4564826c9597))))) (q (q (q (q (w 0x11cc1a6873e9593 0xbbc02383cf0d06 0x1a0e2378a5e879f 0x1ccc502878d1176) (w 0xd344f0473f8b06 0x740c14a5f85de 0x12f410b808302de 0x30c1f3859109e6)) (q (w 0x17bc35b86930d0e 0x18642ef85d50bb2 0x53c11b86130c2a 0x1dac24783eb049a) (w 0x1edc3f287e90de6 0x299c4fe87eb0e7a 0x11cc52f88bb01d2 0xeb4314818b0b6a))) (q (q (w 0xf4c04a83050af6 0x124569873f015e 0x47405c80b5002e 0x762c1857f079e) (w 0x16b43d38abf04fd 0x13b427985070312 0x18542ad85d50d26 0x1dc4247823513da)) (q (w 0x206440f86ab14a2 0x124569801d1036 0x160c314818b002e 0x254182857b0afe) (w 0x1cfc08e80b9016a 0x1b2c349401d879e 0x29b4279861501d3 0x26d439b814f0312)))) (q (q (q (w 0x274c373827f091e 0x4ac3ab87530ebe 0x1cfc00e800f0252 0x25405a80af0172) (w 0x18a418283cf023a 0x109a00ec57b0afe 0x26da10bc11d07a6 0x247a1e7c8e508e6)) (q (w 0x3cc07783cf0012 0x741a789e1042e 0xd3c558401d85de 0x76177801d0586) (w 0x85e22a837b083d 0xbbe00e834b0801 0x16bc2ac821d040d 0x17f455a811a8bb3))) (q (q (w 0x7445084010642 0x15f42ec45fd85de 0x184e12a82ae8bb3 0x7420085fd0699) (w 0x17f420d81188bfb 0x7600e88a105de 0xbbe2bc84990ab1 0x1a522fec2950b59)) (q (w 0x13b434ac6af0d7a 0xc141b285070a86 0x1aae21284230b62 0x1a562a1869509e5) (w 0x284a357c5dd04d1 0x16043c483e703e2 0x62434a848f0ff6 0xe1403f88011486))))))) (q (q (q (q (q (q (w 0x1094211830506ca 0x1fd448889190b6a 0x5c07786290ffa 0x1004027874300aa) (w 0x1a5645087bd003a 0x1ffc39fc4d90a69 0x171408b48bb86c2 0x1d0c02a801701de)) (q (w 0x1ef400e8401009e 0x1b5c50b45c59142 0xf9c126814f0d6e 0x22ec3fd85c50f12) (w 0xa0434a89470b52 0x244448c818b0b6a 0x3bc3fc86290ffa 0x13c3a18055002e))) (q (q (w 0x22843de801d0802 0x127426645c58fea 0x1fec2bc82eb09b2 0x1ffc50b8145029e) (w 0x93435b83610bbe 0x244448c85b507ce 0x5c07786290ffa 0x1fd4027874300aa)) (q (w 0x1fe44a3801d0802 0x1a560c588a10f7a 0x14d40b383470605 0x218412184cf0ffe) (w 0x177c35b858f0b16 0x25dc247818913be 0x1e242c083b70ff6 0x251c1fe86950616)))) (q (q (q (w 0x1ff40c585b508aa 0x24640de87f90c52 0x15400b80ef1222 0x22843de804f0e86) (w 0x2fc1f5801d0802 0x27243fd41678fea 0x4f43558527091e 0x15d440082dd07fa)) (q (w 0x16bc1a3838506fa 0x59c21284230b62 0x1fe431487fd0b8a 0x15400b80ef11fa) (w 0x1ef400e804f0e86 0x2fc20088a10316 0xc0e0a284cc82cf 0xb742938a2f09b2))) (q (q (w 0x1fc1be81bb1486 0x18a421185af0b56 0x23f4488801d1232 0x1004450818b01de) (w 0xff44e48a088b8b 0x62c2e28455128e 0x13c02a80170ffa 0x7420080bf1142)) (q (w 0x1fd40b38a1f0ab6 0x18a43fc8579093a 0x1e2412687430f7a 0x10921fec7fb0b02) (w 0xff41a382eb128e 0x3bc3fc818b0ff6 0x13c3a18055002e 0x22843de801d0802))))) (q (q (q (q (w 0x5c54a88a087fb 0x1004027874300aa 0x1a4a2e2c01d0f7a 0x13cc0e186918d22) (w 0x62448787a28d2b 0x244448c818b02fa 0x5c07786290ffa 0x1004027874300aa)) (q (w 0x1aae45087bd003a 0x79c2eb86170465 0x223c34082ee9177 0xc2c1c2824d029e) (w 0x2464450848f1002 0x1fe431487fd1222 0x13c3a18055002e 0x156c3de801d0802))) (q (q (w 0x1a5435583fd02ce 0x1ff42e283050d56 0x7448889190c52 0x15400b80ef1492) (w 0x10043a187bd009e 0x243a0b3c01d1142 0x20643d6846f12f6 0xff6003857f0316)) (q (w 0xff22e2c90f0315 0x243a340c167113a 0x5434087811306 0x160c0c580070026) (w 0x13c4f8468182ce 0x1aae3c28733140a 0x1cce2bd85831581 0x1ccc3d084730f4d)))) (q (q (q (w 0x62c00b803f009e 0x9fa3a1c01d0c52 0x1d1c39b891181ea 0x11bc48347378256) (w 0x278419f8055121a 0x11cc02a87a08e8f 0x743cf87a70e86 0x3d439947438e6e)) (q (w 0x18a40c587470e86 0x13b2399c737003a 0x1ec418285350a0e 0x133c2688383084e) (w 0x11bc24784b90f4a 0x1e043d387b3029e 0xff42bd85830b8a 0x1a1430285d50d26))) (q (q (w 0x1ccc34086070bae 0x1e9a1fec167037a 0x3bc07687a508de 0x62439983fd0d03) (w 0x1cde0be81bd02ce 0x1c043d7824d153d 0x5c07789f90b8a 0x20343f5804f00aa)) (q (w 0x21042378473029e 0x1d5c4148795106e 0x5f439b881b0fa2 0x15fc2c1801d0c52) (w 0x211239bc1670af6 0x11bc405474386c2 0x1a0c3c6490d9032 0x247e4f581668d07)))))) (q (q (q (q (q (w 0x1d8440f846f1501 0x223c30285d50c42 0x33c077890d0d06 0x15ec2bf8583123e) (w 0x1eba341c73702ce 0x1a0431483fd0b8a 0xe9c2d843fd8d06 0x22c40d888850b8b)) (q (w 0xff40cf813f035e 0x18a40c5800d0026 0xff60de81670af6 0x3d4519813d0411) (w 0x4a402081a3033e 0x109a340c57b0b06 0x1fa2341c2c3058a 0x1814447881908e6))) (q (q (w 0x27f43b086210baa 0x5c4f783ce910b 0x22140678116879f 0x15fc1e780b900aa) (w 0x1ccc2c186ab0af6 0x18a400e87470d02 0x53c51643cf837a 0xf4c08b4885911e)) (q (w 0x7401f8043084e 0x244c0678760921b 0x9342ea86e70c42 0x1d7c4478ab70c0a) (w 0xf3c00487570ea6 0x1d1c3408733121a 0x6f439b83fd0d56 0x15fc2c1801d0c52)))) (q (q (q (w 0x19321e7c1670af6 0x281c4c643fd8d86 0x1643978769136a 0x18fc47f897900aa) (w 0xf3c2f6846f08e6 0x59e00e862902ce 0xecc177855b0b1d 0x185c119823703ce)) (q (w 0x181c2ef85d70d6e 0x25dc0c4888f0c06 0x161452885c7070a 0x18a440d88170b6a) (w 0x1d2c00b80ef037a 0x13c23887c500aa 0x8ac25788a10802 0x741d68919029e))) (q (q (w 0x1a52177c16708f2 0x3bc1b28427060a 0x15f440f848f1142 0x1e341db89770312) (w 0x15400b81bd05de 0x1f143a58401009e 0x246431484711036 0x59c23c801d075a)) (q (w 0x175430281c2879f 0xedc451897688e7 0x5c0de82ef0f1a 0x1d2c200804f00aa) (w 0x18a4238881b0f8a 0x11e400e83ad1232 0x1b0c32245c782ce 0xb2418a862f0bdb))))) (q (q (q (q (w 0xa0438e826d01aa 0x157c21285ad08b6 0xc1428383310ab6 0x1ab427984ef0a86) (w 0x18142ea86210d26 0x123c0c483cf0b8e 0x15f41db881f12ee 0x11d40c582ef0f1a)) (q (w 0x18a440d88150f86 0x3bc23c8919037a 0x1f1402a874b002e 0x74200804f08e2) (w 0xbbe0b383ad1142 0x28dc03f82951579 0x6f440b86290316 0x3bc2bc84791232))) (q (q (w 0x1f1402a874b002e 0x228400e8401009e 0x11c41778819075a 0xbac26643b782ce) (w 0x16bc2c88947099e 0x5142ad82810766 0x28bc1558269046a 0x185c1db897703e2)) (q (w 0x181c2ef85d70d6e 0x24640c585b50c06 0x127440f881b08f2 0x294440b86290af2) (w 0x1543a5801701de 0x74200804f0f8a 0x16043c683ad1142 0x59c23882ef1032)))) (q (q (q (w 0x7423c89190386 0x62e3108167075a 0x206c0c483b712ed 0x7423c89190c52) (w 0xbbe0b38471075a 0x246417784730315 0x740b383ad08f2 0x59e2ae87f0803b)) (q (w 0x62e02a80591369 0x62c3b58053136d 0x45c01f88ff01de 0xc7c21342ef8236) (w 0xede02a889e8767 0xf3e13f81291469 0x2842200c2950b5d 0x14242d0445b8b6a))) (q (q (w 0xe6c1ce84828b8f 0x13cc1a184bc8bbf 0x17542eb86930d0a 0x6240e386050c0e) (w 0x1af43424343891e 0x175e22782dc8bab 0x107a301c3a105b9 0x5e426f4617889e)) (q (w 0xb72314c5350a72 0x8da31fc3ed07e2 0xbf416e46459462 0x198e4fd86628c9b) (w 0x1882340c63f07ad 0xcdc211447388e6 0xcdc20b86808c43 0x1a1642584b88d03)))))))) (q (q (q (q (q (q (w 0x1b02349c44d0bad 0xf8c2c746ab9282 0x1cce54284ec8d5b 0x13c239bc19903a9) (w 0x24542d047478d2e 0x16d40c485090386 0x212e0dd88f88e97 0x1f3244fc059069d)) (q (w 0x1aac22d48a1829e 0x11d446446ab829e 0x1b9c00b48f991ba 0x11dc40446e78de2) (w 0x884159490d8fce 0x4f40f28913856a 0x1b1c2d049158272 0x213642682369233))) (q (q (w 0xb240018a3f0c5d 0x21c041802f123f 0x87415840838186 0x2902043c8af040e) (w 0x15da4bbc1e903de 0x11aa2d3c5a70452 0x5a4bcc2950526 0x11dc4db41318262)) (q (w 0x5dc12e498391ba 0x1e1a4e4c2b30562 0x1bda4efc78b08ee 0x203a4f0c6f308ee) (w 0xffc24449f186b2 0x27ee16882d713f3 0x24043f084750fbd 0x1d86432876093fb)))) (q (q (q (w 0x464502c0750235 0x1fe423c87e6940f 0x26dc23c88c89413 0x23b6476812e9423) (w 0x624509c47304d9 0x16aa516c7fd142f 0xe6c20f4a2f8746 0x1ef423c87b89463)) (q (w 0x1fac23c87fc9467 0x1dac23c876c946b 0x1ffc23c87ec946f 0x1e8c23a87a4947f) (w 0x1fcc06c87189487 0x1fec23a880a9493 0x1db423a876e94a3 0x1bd423a86f694bf))) (q (q (w 0x1ffc23a880e94cf 0x126625384989503 0xbda542c0790179 0xd643bd4a9585fa) (w 0xc7c1a44a9f8ed6 0x2ad622885ae9563 0x4ba55bc5af0efd 0x188421345f98bf2)) (q (w 0x16dc434858e8c43 0x120255ec55d10d3 0x263c36c486b90d6 0x2b062db840f157f) (w 0x2b5e23785bd085e 0x126e2bd857f0935 0x7c420886630469 0xc3c48f466386d6))))) (q (q (q (q (w 0x11c1944ad9860e 0x14a256dc423083e 0x3d413d45298676 0x13cc133854895bb) (w 0xf441e583aa95bf 0x2b8e0f1853695c3 0x247a572c50909d9 0xb72573c36d06ce)) (q (w 0x14a2574c3f907ee 0x2bae29d8535036e 0x9e2576c69f0a61 0x23b2577c21f0452) (w 0x10bc2094af183d6 0x2b4656881d495e7 0x1202445c0471115 0x13f246bc41111ae))) (q (q (w 0x176c32e4af58a3a 0x1dc257bc2350bb7 0x145c3bf4af986ae 0x2bf6217877e95f7) (w 0x16fc2dc8afb0ef5 0x196442e848095f7 0x145c1aa877a90bb 0x18e41644aff8efe)) (q (w 0x21ac2178afe8c73 0x145c57e848095ff 0xd5436b877b0ce2 0x5c44dd4afd8caa) (w 0x2c0e15282b09603 0x1b7e2db86df0cb9 0x19cc2404b058782 0x166c583c6c90d96)))) (q (q (q (w 0x1b642db4b09885e 0x2c36222886a9617 0x10c43bf829b0e19 0x10bc55b8b0f885e) (w 0x2be657c876a956f 0x156c2b68b090efd 0x2c46217886a9613 0x1b6255bc429156d)) (q (w 0x16dc364c6c90d96 0x1dc2589c59b0db3 0x24ec3434b158906 0x1dec26884b70b6e) (w 0x24ee027811c8d0f 0x1da42bd82fb0691 0x2c661b0877a962f 0x168258dc6790cb9))) (q (q (w 0x2bfa364c5b70d92 0x2c764e28aff88ee 0x2c7e37483f70911 0x19e432e83c1013e) (w 0x2c8623b82e11132 0x15ec3b68b1d0ee2 0x1ddc3b78b170ed6 0x1b82591c57d0ec6)) (q (w 0x16dc1378b258bba 0x2ca61ec8488964f 0x15ec58e87711646 0x2aac3b78b170ed6) (w 0x2c22555c7690e5e 0x191c1a24b098a0e 0x2c52323c6dd0d4e 0x15ec52f876f1612)))))) (q (q (q (q (w 0x2c52353c3a70746 0xe9c3538b09938a 0x1daa353c57b0746 0x218c5764b1786aa) (w 0x145c3bd8aed89a2 0x1ddc2838b110efe 0x15ec52f876f0ee2 0x1876316861c963b)) (q (w 0x2c8e2db82350dc2 0xf02595c0430231 0x10c3b582e114fa 0x2c8a596c9290646) (w 0x1c32597c09f049a 0x10a422f85a10516 0x2cbc37483f70756 0x5c45280730eca))) (q (q (w 0x1af43638659165a 0x16dc36a86db0dae 0x1db43b187690e5e 0x15f42ac81e70af6) (w 0xfdc24140738eee 0x23dc3b18b2f0dd2 0x1dd458e80730efe 0x1da43b6857d0a0e)) (q (w 0x15640f3857b14be 0x1ce55584f50d4e 0x27141d5c4890ee1 0x1ce2bd807307b2) (w 0x1b563b4872f1241 0x22943b2828b0d91 0x115c1d3870d0ab2 0x2c2236dc7690852)))) (q (q (q (w 0x1b54211492187b2 0x156236dca370db6 0x11542b6842300f6 0xc9400b86db0efe) (w 0x13d42bd8073063e 0x141c3b4872f1556 0x1b6e121858c80e7 0x1dc43bd8a7f162d)) (q (w 0x2c26145826a9557 0xc7c3b583571629 0xe8c1d386a7083e 0x2c7605581168d4f) (w 0x78c596c9e5055d 0x29fc57f876a9663 0x1dc4039857b138a 0x17643bf4aff8ede))) (q (q (w 0x1cbc214842f156e 0x2ade0bd82b48bb3 0x21aa599c1e30a76 0x271457f84f50bb2) (w 0x1cc35380070ee2 0x17662bd8a5f0ede 0x1ddc53f8b210ed5 0x1cc3b6857d0ec6)) (w 0x2bfe2ec857b0ede 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(14,1835103),(57,330793843793463088278397146067450700234798),(65,381132868086438622484051445136945460723722),(67,837769598262853778),(116,3416427),(130,828748653502079126),(131,121508115734677),(132,121508719681685),(152,873791246241448070),(179,1135020363647705166),(193,17780452848007417922643620327522975750),(197,932325396812218414),(267,1139544311086096586),(287,1715930288477519914),(341,35063091947850996377903154),(375,82469412519982),(385,1044962122311188519),(389,7651115062),(417,284758551601769319140658896934),(469,118758933528622),(473,1058466323049865370),(475,13892788359),(476,14351864145614343323654),(487,8633918497494601515146),(499,13872528067960070660121),(503,8412692696941886718105),(506,1139534415615172698),(510,3187027),(512,139104597278907),(557,13872460506818700574776),(569,21139677226),(574,38689463546783022402813974),(588,1053968771877191842),(589,1026945524040220834),(610,1049464070858932391),(627,16175136877),(660,9298226494919463903404),(723,1103507267864133821),(737,120410415939723),(738,1139545411738575036),(739,114852675792884724251983932),(740,252231819058339878),(742,3416435),(745,15089887040847405711394),(746,3449191),(747,68917073748282960657318082),(748,2709863168356049646413728616279663232458686510),(749,2810167),(750,3547451),(751,15101239507),(754,3219733),(758,3187019),(764,2312442300355490579888528234397714),(766,139104597409979),(769,8412710712439907877058),(772,20335034462),(773,3547439),(774,3186995),(777,103366375375017),(779,1013430326776144074),(782,3547447),(783,1414224295265525786),(784,120410617782426),(788,1085497268005273800),(796,1837523629186318402),(799,8412728726839155589314),(802,2066283060076317294614),(803,1724930339631611974),(804,3514703),(806,8412692695292619317442),(816,3383643),(817,19109559213719382430917492921807880214),(827,3514721),(832,4624946529451491453781758189256854),(833,14698438810),(834,1697914241036337190),(835,594263811852966175834322288686),(840,2973999),(841,8412728729038447247554),(842,481939041164845098),(843,3481963),(849,3088753),(850,3481969),(851,4969792063391277689944280658870318),(853,34155954861282805223448623),(854,13872528067959399579673),(855,1950091627960090666),(868,4722929492203003412540),(874,986383986308726830),(876,25569525854),(877,1693455173307760744),(879,23019389022),(883,684627416971264024),(921,7505387898412235848170025041674314),(923,1058442130840731787),(927,132506990731465),(929,133057014022241),(931,1914089222441615402),(933,309519165923780306318972641327),(935,1031430977094762630),(944,11179244855064420237338),(1061,1941677),(1062,1364621477110136854),(1063,113813010866315),(1064,1035951067181686880),(1065,1035951069798907993),(1066,1080987066072694873),(1067,3449209),(1068,3383599),(1069,25300426794),(1070,12655042948649678766168),(1071,3088737),(1072,13872528067961144795224),(1073,27717009502),(1074,2580783),(1075,1715941834557685816),(1076,576524530286788664),(1077,576514084926357592),(1078,38689906381256623525658694),(1079,3383611),(1080,131956831207521),(1081,3481959),(1082,1914086473058533414),(1083,25301090398),(1084,4722888962555740143704),(1085,1855553423006302264),(1086,1058466873409683663),(1087,15839617219),(1088,13893189703),(1089,127008023109834),(1090,3800281511003225972778),(1091,9298167940976341516444),(1092,131957099675745),(1093,13892804747),(1094,1058448728514674830),(1095,1360143716006092842),(1096,131956025860186),(1097,1094478076094898346),(1098,8855419025868775497821),(1099,1080983767806124125),(1100,28723642462),(1101,131953878376506),(1102,166033168457775),(1103,113813011087535),(1104,1035935120370294823),(1105,166033436925999),(1106,8965991420966902775942),(1107,2312442299146564760273899059691538),(1108,1135041811574325433),(1109,1711436585125765173),(1110,4612194984016065790008),(1111,6863022061418588684434),(1112,139104596893867),(1113,28186107942),(1114,139104396075240),(1115,16980386011),(1116,1139543212648317130),(1117,1896113853172211750),(1118,15101141145),(1119,14429659278),(1120,14429667481),(1121,963866537121988686),(1122,788214607453536334),(1123,13892968602),(1124,963850593868234838),(1125,123709487784084),(1126,2535588437305806314868764947439645),(1127,3481935),(1128,16174743721),(1129,3449143),(1130,1896045682243084310),(1131,316941969976585272188461531162),(1132,2842939),(1133,3416379),(1134,981864992377716826),(1135,139102985822269),(1136,3121499),(1137,1134987379708313724),(1138,1008886590141939808),(1139,837749804301860922),(1140,9298010295745849467036),(1141,1135009373028253852),(1142,247613398103490327562007412770),(1143,1103514964915331252),(1144,28186771550),(1145,16980385997),(1146,1139536065151385753),(1147,9335079445721964413122),(1148,8043744266731232739423),(1149,16980345005),(1150,1139531116141191322),(1151,981863339888590894),(1152,119861129502799),(1153,1139534415145410646),(1154,9335065928871204085851),(1155,8043438020307035308110),(1156,3481903),(1157,28521652262),(1158,125908712800351),(1159,139100771664026),(1160,120409074057386),(1161,1482928),(1162,16107610286),(1163,1008884938055467054),(1164,15200693646215699202108),(1165,981902378725531702),(1166,125908712865887),(1167,247613398103490317664657686534),(1168,990909577443352622),(1169,963855541401804879),(1170,14765744323),(1171,11585073225236054728730),(1172,129207784136843),(1173,3383607),(1174,1697887849535553558),(1175,3449203),(1176,16980418780),(1177,3449175),(1178,3383639),(1179,3088727),(1180,819735405792378934),(1181,113809789468811),(1182,70375052795942),(1183,15100993689),(1184,29058523174),(1185,12617900205),(1186,16979976365),(1187,9335079443522806939842),(1188,1008923976489705526),(1189,3416445),(1190,113811198787734),(1191,7896057741189812011054),(1192,13892796555),(1193,6899902018972895789110),(1194,851283146326614140),(1195,1666400589322010674),(1196,1135006074023149614),(1197,113811266068650),(1198,963869287847886934),(1199,1747451636638908482),(1200,9334899280843732517017),(1201,16980418748),(1202,1135006073687965820),(1203,6936818046561479237756),(1204,11745312907),(1205,10336018579),(1206,12550611091),(1207,3383667),(1208,102816686686381),(1209,139100771729562),(1210,120409073827982),(1211,16616688732438838669006218255830958086),(1212,8154442781860312883387),(1213,102814740168794),(1214,1058448728581857446),(1215,96217603424395),(1216,102816082477195),(1217,8043708237934213775455),(1218,132503769120943),(1219,1400652473420890154),(1220,18136064257745605194104854),(1221,1094504467595583658),(1222,14698070163),(1223,3416411),(1224,2842967),(1225,12654889823513367691290),(1226,9335079445721628868802),(1227,127008023109774),(1228,118211393167502),(1229,1896072624640409638),(1230,1139536065151434946),(1231,123157517180982),(1232,20871241766),(1233,123708951339183),(1234,16174776493),(1235,16980517037),(1236,1035945575462789254),(1237,8412728724089839616198),(1238,1040432130981970062),(1239,8486484121853924925523),(1240,8929260079443331440723),(1241,1612350795918393382),(1242,783706608773414958),(1243,927821796849270862),(1244,126458870636646),(1245,1035923583082487942),(1246,132502963691687),(1247,16107962497),(1248,102816619602090),(1249,132505715417264),(1250,963865984279191598),(1251,9298167939323382202461),(1252,103366308298904),(1253,233649375363110),(1254,94905289007684416478355482),(1255,14020102025498757660732),(1256,3088747),(1257,11745386638),(1258,16174678121),(1259,127007485706375),(1260,31132053730108164335329322),(1261,101717040799896),(1262,16174678125),(1263,981897980679020598),(1264,981897978665754648),(1265,8633913992245169733770),(1266,132503567728809),(1267,131955220553806),(1268,14161232019),(1269,14429667475),(1270,35063091961344752762634262),(1271,1695939),(1272,131956025802831),(1273,8486484158686758821927),(1274,1139544862318485724),(1275,13892763783),(1276,1013427578131251352),(1277,123709421101208),(1278,119861130412127),(1279,114852675792886373586575389),(1280,15200693639618293858360),(1281,138553499279555),(1282,10403078286),(1283,1204366),(1284,125908444364895),(1285,12550586515),(1286,10537320595),(1287,9298010295746184970396),(1288,7896134285344537362527),(1289,270248416389709850),(1290,14020592919508079771708),(1291,481918149437284378),(1292,1090000864007831664),(1293,15637995688),(1294,1135037413930401964),(1295,7651246166),(1296,113809588076679),(1297,129207314800775),(1298,102816753819802),(1299,3121529),(1300,14698602643),(1301,133056343859394),(1302,70730056041261911670906906),(1303,1139540462862541013),(1304,990912329109119178),(1305,117661570195551),(1306,1053959974374162527),(1307,963883581632667694),(1308,12282183827),(1309,1507389),(1310,1135024761694216278),(1311,1080981572138434655),(1312,2028404384168011861222355525255174),(1313,981902378993967162),(1314,14698340499),(1315,963853888912826423),(1316,8043744272225300602907),(1317,9298244482926741102748),(1318,1360145915297783846),(1319,14429569159),(1320,1035947775424774239),(1321,828747553856209043),(1322,3039591),(1323,120960977617083),(1324,14020376746725965987948),(1325,977380085656101010),(1326,6899911031670984327314),(1327,981902378188660782),(1328,10335936647),(1329,8080637759826454167638),(1330,14698127502),(1331,981902376712265752),(1332,8633904984496494887050),(1333,2213875027064503189530),(1334,1396146123604959254),(1335,14430101639),(1336,13893189807),(1337,31132053730108164133961754),(1338,963867638781190230),(1339,1058466322848465038),(1340,16175136943),(1341,3121521),(1342,10335928343),(1343,13893189767),(1344,1080983771698561119),(1345,13208332681418425950255),(1346,7896156823134823178374),(1347,129207314800782),(1348,1139543212648317098),(1349,1008924522420543584),(1350,131956428505167),(1351,129207784038539),(1352,37783175041983912020992050),(1353,37783175041983912222326839),(1354,8006850811573256601734),(1355,68916704763853643288092819),(1356,1666466560019808306),(1357,76472601564659003238572083),(1358,1058448728581857422),(1359,131955221184558),(1360,13651108582383788974135),(1361,11476877451),(1362,1400971),(1363,1026945522630844578),(1364,76472970792326687528386754),(1365,8855446072759468220462),(1366,932351787037712534),(1367,131956429406286),(1368,129207314800838),(1369,986406529451647123),(1370,1139544861244612796),(1371,15637807273),(1372,1139531664621740211),(1373,3039535),(1374,4722929496051294076984),(1375,3137883),(1376,4722789871818260496458),(1377,139102986403957),(1378,139100838338653),(1379,990912328639144083),(1380,32644945066126123295129626),(1381,13355929156954310008879),(1382,139104060407989),(1383,103915594293390),(1384,96218677321870),(1385,69519950030907411973464206),(1386,8633913992245169840270),(1387,563003285842837578),(1388,2028466290842674116881873765548038),(1389,70730278001252019864174786),(1390,120409141239986),(1391,7505387856700126030729720984199195),(1392,73752592532275843088703636),(1393,132506990739625),(1394,13356005721448725102666),(1395,2028466291749516060049034950295558),(1396,8412728726838417309849),(1397,9298244509318241878237),(1398,576522881958994014),(1399,134702725243050),(1400,19109680888365429465769129103696658466),(1401,104576695519584698008944666),(1402,1139539913509281994),(1403,1544765462205054998),(1404,123159128162350),(1405,1067482315981070382),(1406,466906790561699798685503918050647640498222),(1407,22199199075172758581714426895270612237717827420206),(1408,1035925232752582790),(1409,16980050077),(1410,4722789869618968707094),(1411,14056995498251604688984),(1412,11585118260681968427034),(1413,27918336094),(1414,4722929486155689426973),(1415,57128644842754463595454510),(1416,4722929486155689451608),(1417,4722929496601989464156),(1418,990910676955037742),(1419,927837188334034990),(1420,131953073070126),(1421,3514711),(1422,10336018567),(1423,1013427025824038936),(1425,4722789852024635015190),(1426,3137851),(1427,4722789853673566847002),(1428,1843289),(1429,13624361099),(1430,132503769055401),(1431,4722789869067065245721),(1432,16174776489),(1433,1974441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577747,get4 s2577747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea4590c0ab018d 0xf641f186e90906 0x15ec039876d15fe 0x2cbc58f4aff8bb2) (w 0x15ec3b6857d0ec6 0x15642bd8a5f03ce 0x1a9c2ec8aff09ea 0x141413a819c8bb3)) (q (w 0x9e43b245558aaa 0x13dc36482810516 0x2aac28d85550ab2 0x11343bf870d003a) (w 0x107c10b842908ae 0x14283872f084e 0x1ce2ec80730d4e 0x16da10bc3d90905))) (q (q (w 0x155617084578c8e 0xc1418f876b146e 0x15ec3b685d900e6 0x1ce57d85790eee) (w 0x17661a48a7f05f5 0xd54323c4870ee1 0xce42bd85d90ed6 0xb7428c877b0676)) (q (w 0x15e43ba876900e6 0x1dec1b0877080e7 0xb8457e83bc8d4f 0x1b0c3174aab8ed6) (w 0x159c24a82c90cf6 0x1a2443084b70c5f 0x197436b86790d6e 0xb8426883bd0caa)))) (q (q (q (w 0x18dc33786b28cab 0x12da32ec2c90ad6 0xd4432a468989a2 0x18ce31982c88cab) (w 0x1dac51b89210ca9 0x147419d85d90efe 0x1dcc39687670672 0x1db43bb84e30ed2)) (q (w 0x2c5232ac77b15f6 0xb741cd839d1632 0x14fc3b487750caa 0x15ec2bc807306ca) (w 0x1414020834e8cab 0xbee17d80170646 0x199420783050bb1 0x235a32cc6590d7a))) (q (q (w 0x27c3748b1d019e 0x1cbc17d8659077e 0x10bc3b687630ed2 0x1db43bb89c51556) (w 0x1dbc52f8b1515f6 0xdfc1bd839b073a 0x145c28c877f05ba 0x15f42bd85530caa)) (q (w 0x1dd403983650af2 0x213c28040738ed2 0xdfe18d85d885f7 0xb7232acb170ed2) (w 0xc7430b465986fe 0x195632a877a8c2f 0x16da31bc6370591 0x6b429c46658dba))))) (q (q (q (q (w 0x19a633c86688daf 0x16da36ec0f9084d 0x1b5c280472f964a 0x235e43c877a8daf) (w 0x1dda343c6870eed 0x18a43bd48d791ae 0x13f402483269243 0x19d42404aab89fe)) (q (w 0x1cbc1354afb885e 0xbee19182fa8e5f 0x11c443e844d0ee1 0x104257ec76d14be) (w 0x2afc2084aff819e 0xe842444abf8b6e 0x2c5e3538b15890e 0x38c58ec29304f5))) (q (q (w 0x2c960bd82ae963f 0x1cc3ba8629162d 0x235c3178686962f 0xb843b9872d0ece) (w 0x23dc2d5462f8eee 0x138c594862e966b 0x1dfc314876b065a 0x1cc29f8659166a)) (q (w 0x2c5c16e857b0eda 0x195259bc7750ed2 0xb7459b87710c52 0x1cc3b48775162e) (w 0x2bf432c46558af6 0x2bf63b48775146e 0x1ddc3bd8b2910f1 0x15ec57e86550ab6)))) (q (q (q (w 0x2c5e03987750c52 0x1dbc2b68afb0efd 0x1dac18d831f05ba 0x218435d86bd06aa) (w 0x24842ad87690eea 0x13f458b8771138a 0x1cc3ba86550a96 0x19562bd8afd0eee)) (q (w 0x1dd432a85bf1241 0x46a32ac57900e6 0xef235dc117007e 0xb1c51546bd926e) (w 0x126609684989243 0x592105c12b0415 0xb141c34165824e 0x15d62568574870f))) (q (q (w 0xbda24ec12d0939 0x4ac10442f78582 0xe2e162838a8413 0x6820cec1290339) (w 0x4a40cf41a18252 0xc9e1618326833f 0xe321c4c2c50711 0x49c0b4438d858a)) (q (w 0x131625484c482d3 0x15ca17cc2c105f1 0x4ac1034573895a 0x22a625688a8840f) (w 0x68a2bbc4ad0aed 0xb0c19541a38252 0x149e25585268657 0x1382194c2c30651)))))) (q (q (q (q (q (w 0x12ac29544e18952 0x137e25484de8a57 0x62a457c12b115d 0x12b4477418b809e) (w 0x28ae0968aa691df 0x169a54ac2c11529 0x4b424d45a7874e 0x21862df88608937)) (q (w 0x15aa26bc4a109ad 0xaec18b456b894a 0xc5615d8314862f 0x7da0fcc12303f1) (w 0x47c0aa41f78246 0x1456251851482ab 0xdd2289c4a30a25 0xaf41b94375857a))) (q (q (w 0x55e08f815686e7 0xb92173c2b905cd 0x49424942e58572 0x124609284908927) (w 0xf9a24ac1250929 0x13439b43e78b82 0x2a9e2378af28e6f 0x259a436c5bf10d9)) (q (w 0x4a4534495592aa 0x274e4e98ad292cf 0x21a2e1c04f0b85 0x48c45340878256) (w 0x60e0908182914f 0x1a02534c2bb15b1 0x11bc58846818586 0x2b6615e8ae695a7)))) (q (q (q (w 0xa573c2d11355 0x174400145cf8b9e 0xe2e580028ba3 0x4ba2e5c5f7025d) (w 0x184410c412f8bf6 0x17de31882c88433 0x16da164c6350591 0x1b2c10c45b78dc2)) (q (w 0x17c633c85f08433 0x17ca2fac6790be9 0x1b0c33d45f38c5a 0x1846361863a8bf7) (w 0x193a2f5c6c30bd5 0x1b142fb462d8d8a 0x18c635a86328bef 0xb22001c69d0005))) (q (q (w 0x19bc2f442c98d3a 0x18ce33786408bd3 0x173a31ac66f0ca5 0x19bc31b45cf8cde) (w 0x178631585e08c6f 0x1742300c62b0c01 0x49c00b45d18c56 0x4d609a8016824f)) (q (w 0x5a096c12d002d 0x4ac00b41298252 0x4ce09980168257 0x5a315c739002d) (w 0x1d7c00b463b8ea6 0x193e3ad80168c83 0x5a329c70b002d 0x240a140178eae))))) (q (q (q (q (w 0x3e00781428013 0x50a009c0130285 0xafc24941438e76 0x124615f84908927) (w 0x124a24ac2bf0929 0x127c2484493893e 0x125624f84948923 0x1262337c7c90e9d)) (q (w 0x129c24e4679858e 0x13160ba84c4893b 0x169a33dc2c71455 0xb1c24d45a7895a) (w 0x4b6163812c8937 0x50a315c2b70c55 0x1f3431d41438f92 0x19063ec86408c77))) (q (q (w 0x194a327c7d50c9d 0x1f4400b46538e2a 0x1a7614a8960802f 0x2b9a35ac5bd15a5) (w 0x11d433146c385b2 0x1da42ef82dc8cc7 0x18da2efc6550eea 0x1af443046c587ba)) (q (w 0x18a410b862e8d7b 0x28dc3b585b9066e 0x1db432c84fd0efe 0x15342bd8553166a) (w 0x1da42ef82d7065a 0x1cc271853f0eea 0x14ea039c5790caa 0x6dc09b85df89be)))) (q (q (q (w 0x1956314862f943a 0x22ba365c0d91611 0x2409546e18476 0x118c243470b801e) (w 0x1cee21484868e73 0x2c2a3a7c8f30efd 0xc345604753931e 0x1d6e51388608eaf)) (q (w 0x67a3afc4d311d9 0x1f41e748f3808a 0x24dc1df4961801a 0xc642ec4a2b8b1e) (w 0x2b9e58a82dc95a7 0x1552579c7690eea 0xcdc2ec876b061a 0x2bcc3b687770ed2))) (q (q (w 0x1de43b7857b14be 0x18a2039c48700e6 0x1dfc3bd85558a42 0x2bcc3ba85b90b7e) (w 0x1cc227848694bf 0xcaa039caf314be 0xd341a48a5f8086 0x14ec0db8a1c95f7)) (q (w 0x6ec2934a1d8a6a 0x38c13d4afd8b5e 0x2c46171891e9613 0x168258bc5d10cfd) (w 0x90c4a582b10502 0x1d8c04f8b231616 0x67a101c1e70406 0x29ec2ce4b358082))))))) (q (q (q (q (q (q (w 0x4c00489b494f7 0x9344344b37801e 0x2cee00380fa9673 0x1de43bd85090d91) (w 0x2cf6284877a8d93 0x16c259fc2950b61 0x15e40394b418672 0x2d0e14082b280e7)) (q (w 0x10425a2c94b0b3d 0x26441df48e191c2 0x28ae04f8a2a968f 0x167a5a4c2430561) (w 0x238614580d911c2 0x103c2a184e50b35 0x19844b784e59296 0x2d2e2ae86b70d72))) (q (q (w 0x10c00289a90699 0x10425a7c32b169b 0x2d462cf86cb0a82 0x13f25a9c51b0a71) (w 0xa6c2d74b558a0e 0x2d660d8852a96af 0x49a5adc4fd0a0a 0x9345154b5d804a)) (q (w 0x144c31b86989457 0x2c5e58b849096bf 0x123c43089d115c9 0x29fc4da49d18aba) (w 0x1d8a5b0c41d1116 0x157446b8b390b02 0x2a5c05889b49673 0x238621d88e0952f)))) (q (q (q (w 0x2d8e288850f11d9 0xad415881b303c9 0x2d9e04a811696cb 0xa441594b69819e) (w 0x2bf42d54b6b83c2 0x2d6e18f8b5a95fb 0x2d4621d80d916a1 0x15d25b6c2290b61)) (q (w 0x79c13d4b6f8452 0x95c1584b71819e 0x45c3348afe96e7 0x4a42a180ab0d62) (w 0x13f4280848d0336 0x2cf42cd4aff8ed2 0x19a426786d115d6 0xc345a5840f0b16))) (q (q (w 0x1d944b68aff0ef2 0x1db44fd836b11c2 0x1df42ae85930eea 0xcdc19d842900e6) (w 0x1b4657984630e1a 0x1dec3bc830d13a1 0x126c3bb862909fa 0xcec19b86d10afe)) (q (w 0x2bcc039877d0eea 0x2bcc3a783d9090e 0x1b46244876f0ed6 0x1d3e2d58b6f0b61) (w 0x2cda470c33709f9 0x2c3c2d84aff8eea 0x5b426b4b0f8852 0x28be1d08a2e89af))))) (q (q (q (q (w 0x2b7c20a4b378e9e 0x2cf6284859a95bf 0x166c2cf81ab0a25 0x2d2e2bf86288a27) (w 0x14d25b7c4cf09cd 0xb8c1a24b7585fe 0x2de624b84fc96ef 0x162c2c882150ad5)) (q (w 0xf040338374842b 0xe7c3a74b7b877a 0x394211439f8b56 0x162c26b858e96fb) (w 0x1adc2fb868d09af 0x18c4336844a8d1b 0x150c03683728897 0x19f4248406d8a8a))) (q (q (w 0x146418e84fc8c63 0x2c1e583859e8cdb 0x144e31b86990a25 0x16c413981af0339) (w 0x2a5c1eb46998846 0x1da434c894716ea 0x105c3a746998eea 0xc74192869906ee)) (q (w 0x15fc49084fd09fe 0x157459e46998a2e 0x2dd61928424952f 0x8225bfc4450901) (w 0x2e0e13e8b81843a 0xc0445a4b8584fe 0x2c405489b4970f 0x109403e83888153)))) (q (q (q (w 0x113c18e86170163 0xd5c3234b8985ae 0x2e3636c859e9717 0x1a1a5c7c3011439) (w 0x1d8a5c8c77705c2 0x2e3c2444b938afa 0xf641218868971f 0x167c14084890562)) (q (w 0x1df42ae8b8b0852 0x252c3bf83570ee2 0x27c5824b8b9616 0x15f43bb876305c2) (w 0xb841de4b058af2 0xfe458286e8972b 0x1db4244807307b2 0x2c165c583570ee2))) (q (q (w 0xf641fc8b390dd1 0x258259cc77f0912 0xb841e0407f80fe 0x9ec0d688f292c3) (w 0xa0410182790566 0x1dec3bc86c90a12 0x13f40c9852a8407 0x4240664b978a0a)) (q (w 0x1222084c2b10196 0x1b463688b9987e2 0x2e6e16884d91439 0x2c16582857b1715) (w 0x29a25c5cb870911 0xefc1e183dd05c6 0x33c0698117012a 0x24cc4c78411081e)))))) (q (q (q (q (q (w 0x1dcc1b588f11616 0x2e643b64b9d8e5a 0x1144386876f173a 0x121c21488f708ca) (w 0x1dc458287750ed2 0x1d3a5cec77d06ae 0xca42124b9f8a42 0xe24006807d1743)) (q (w 0x13644904ba395b6 0x2aae28b88b51556 0x45c3bb809512c1 0x263c20980cf0af2) (w 0xc344788b0b1266 0x2e2c1ec876d0ef2 0x10a419f84890da2 0x1cc24384510ede))) (q (q (w 0x2c141ab8771173a 0xeae1ab83aa8da3 0x93404e860102a9 0x12ec1e0867f04a2) (w 0x134417084950b22 0x138c2bc87771722 0x17544998b9d0a7e 0x5563bd88f110ae)) (q (w 0x104c1a880d715b1 0x1de4186875716ee 0xfe43b686e902aa 0x233c1d583d907e2) (w 0x1dcc5858665131e 0x119438684290e5a 0x1cc24384510ede 0x2c141ab8771173a)))) (q (q (q (w 0x2df20aac6d10ef6 0xcec5ac435186ca 0x13b21d5c4fd0a0a 0xd9418285430b2a) (w 0x1c340728423084a 0xc143994595888a 0x1806211842506ca 0x14d2368c2e10689)) (q (w 0x2c420f47338a32 0x39e07384228163 0x2bd24b0c2a50b61 0xa642d84af5863a) (w 0x1ec1044b058a3e 0x150a5acc27904fa 0x16c25bbc8f1125e 0x2bca153c51f054e))) (q (q (w 0x17425bec2d305ae 0x1d9456f818d06e2 0x10b42158b0f0c72 0x13cc39687670ee6) (w 0x1c325c8c4ed0a0e 0x2e762148431054e 0x2e525d2c0a114d1 0x23c25cac6df06d6)) (q (w 0x6ec2d74ba7925e 0x2eae21485a09753 0x12da5d6c0f504f9 0x148c2d64baf8682) (w 0x2ece14882ae9763 0xd225dac28b0ec9 0xc144404bb78636 0x2d461458b509103))))) (q (q (q (q (w 0x19841de8881081d 0xb5c0584bb9926a 0x2c25ddcb5b0756 0x1dc25dec87d0736) (w 0xbf42ec4bbf90d6 0xe6c43e4bc18692 0x2f1618c80b09787 0x6725e3c31b05b9)) (q (w 0x17b418b4bc98362 0x147c2d64bcb92be 0x2f3e16b8bc4979b 0xb9a5ddc31f1775) (w 0xb9e1df83bd003e 0x1d3e16e851d0e9d 0xcd62cd83350a25 0xc8c289c84f0a09))) (q (q (w 0x2e1c51783fa97a3 0xe845e14bd38a2e 0x2f5617583489787 0x10945b0c07d16c1) (w 0x12025ebc31f10fa 0xd6c2fb485f90be 0x2714435435b8c7a 0x18f62fb863c97b3)) (q (w 0x12e4010835b05c9 0x1dcc3bd868709a2 0x2bfa1adc1550ece 0x11a2343c2a3053e) (w 0x1b1c19a4bdb85a6 0x218c29687670ee6 0x2f763bf84e30aba 0x2b025efc2e91695)))) (q (q (q (w 0x2a45ef83d706ca 0x13f43b783050646 0xf645ee85170d32 0x2c641f586e907ca) (w 0x126c3b8877d177e 0x2a60aa876b0eea 0x175424783ad06b5 0x1ddc43583e511e2)) (q (w 0x52c25c435b8afe 0x142c578469989a6 0x15742cd85450a1a 0x12e4116858c95e3) (w 0x2efe14a8278845b 0x14d428384ef02fa 0x7c43b2822d099e 0x3a435b854503ce))) (q (q (w 0x2bc43bf835b1616 0x21ac1f285d50d32 0x218c36388f1125e 0x1d8c2bf8777091e) (w 0x1dcc3b3872d0b06 0x190c2f08032845b 0x12dc25c802105ca 0xfac34c822d0b0e)) (q (w 0x123c47885d510d6 0x1d8c3bb80a90ef2 0x5541d685830afe 0x2ee2054c77d0ee2) (w 0x2a45ec422d86d6 0x2ccc34340a98ee2 0x22d21adc2430562 0x190e4908587897e)))))))) (q (q (q (q (q (q (q (w 0x104a301c3370c05 0xd2a578c8990cd2 0x3dc2134bdd8646 0xce429a4bdf870a) (w 0xdfe168837e97c3 0x145c5c38a2f05b9 0x220c52f834c945f 0xb5c1fd4a5f85e2)) (q (w 0x11c08c4be385a2 0x18ba5f3c34f17cb 0x874103462f8672 0x22a411482b0840f) (w 0x2f8450e42298aee 0x18be31786288aef 0x9fa5f0c4db15c5 0x15ec5ec4be9840a))) (q (q (w 0x2fae11380cc97b3 0x2a63b88bd90151 0x28725ecc6370d65 0x10a45eb4bed899e) (w 0x2f5e0aa876b0152 0xe0c16e818b1331 0x108c3ba876906ee 0x1c3407284250632)) (q (w 0x5543b58429088a 0x2a43bf842f0ede 0x2d9c1df49998ee2 0x12bc2ae868d126a) (w 0x2c6429687670ee6 0x108c1b289990eda 0x1df43b7842901ca 0x10f422084450e1a)))) (q (q (q (w 0x1dc43bf80a9085e 0x3a42e685948d1b 0xc7c3bc848f1616 0x111438680e5084a) (w 0x2a4217876f0852 0x16560aa876b0ee2 0x16543bb847f0d19 0x1dc4054877f0efa)) (q (w 0x39e1c280e68b2b 0xb7c346c18b0699 0x226458d8351077a 0x165407389990eda) (w 0x111438681550ed6 0x1dc43bf842f0ede 0x1dc423f80a90852 0x15fc3b645958152))) (q (q (w 0x13fc191819c9333 0x145c5ce8b0f09fa 0xdc401085d0973b 0x63425c84b70d36) (w 0x1d94267851515be 0x13cc58785350352 0x2bec182852109da 0x164c39687670692)) (q (w 0x123c296876f085a 0x37c04045158ef2 0x23c2ad81e715c2 0x62c2a1854906f2) (w 0xb74182840b0696 0x14d4283852109da 0xb7c17484b7099e 0x3a42e685d50a2a))))) (q (q (q (q (w 0x226458588f10cd2 0x1a9c5ce8779091e 0x1da44cc87771242 0x1c343b6877d0eea) (w 0x16543b8876f0862 0x5543b580a90852 0x2a423f87708103 0x257c30882e6811f)) (q (w 0x102e58d86b086f3 0x10a4353851712c1 0x1dc405484310e1a 0xde228ac5950ede) (w 0x1d9c3b988991636 0xb5c5cf437982aa 0x10ac25783788d37 0x1dbc1b580a9085a))) (q (q (w 0xde63b880810efa 0x18e45c883130ba1 0xef42a4801f00ca 0x19a407485cd077e) (w 0x123c44c8b0b1636 0x14543bc83790eee 0x165439687670ee6 0x1dc4054842b085a)) (q (w 0x1dbc3be808106d6 0x7e054877108fe 0x3bc0c5406597ae 0x2044eb86d48103) (w 0x2a421483650846 0xc4e00f81550ed6 0x14ec1bcc17102c9 0xdf416e84d9099a)))) (q (q (q (w 0x204211818b00aa 0xc641a687750ed2 0x1dc42c08b190692 0x1dac00f80a90852) (w 0x1943b4849d02aa 0xb7c36f83bc86fb 0xc4c2bf876d06fa 0xc4e3b8857f138a)) (q (w 0x133c29785350ef5 0xd3428382df096e 0x3a42ea808109da 0x1de42478b0b11e2) (w 0x107c211887d060a 0x5543b580a90852 0x1df41898777003e 0x17345b0860086fb))) (q (q (w 0x1de42478b0b01d2 0x2a4214837d00ca 0x5543b5801f0b2a 0x7e3be83130eee) (w 0xcaa032c55505b9 0x17640328b4d05ae 0x156c46b43138af6 0x28c269803286fb)) (q (w 0x1acc1e08215013e 0x18e431b82df0bc2 0x1dec18982d115f6 0x23c458d885706c2) (w 0x1d8c3bb876d1132 0x14542be85790af6 0x1d9c3b987750ed2 0x16542c981550ed6)))))) (q (q (q (q (q (w 0x10ac216801f0a7e 0x23c3b880a90ede 0x23e16b85268067 0x107a189c57b003d) (w 0x11fe18c88fd16c2 0x81a269c579003d 0x108c2ac807b04e2 0x26d4176868c84e3)) (q (w 0x2d8416e84250642 0x15f4138837b070a 0x1dac23f87750ed2 0x2a421485af02aa) (w 0x7c5eb87690932 0x7e26980330b2a 0xce00f84d306f9 0x7c2ad835b10d1))) (q (q (w 0xd3200fc0330b2a 0x271400f403385da 0xefa00fc7710626 0xdac1de40a986d6) (w 0xbb62ae88d684e3 0x28aa189c487003d 0x28021adc55d06d6 0x11fe3bd837d90c6)) (q (w 0x2ccc57f829d0215 0x12c06f811700de 0x1ddc23f85350a36 0x9341ad877d0af2) (w 0x62c06f8a390ec6 0xc041ec877f0ede 0x18fc3b68ae90dd2 0xd342298afb0646)))) (q (q (q (w 0x2bcc24482fd0692 0x1dac00f831308c6 0xd6e3b4877502aa 0x1dac178862905d9) (w 0xbb61ec877502aa 0x1d940c5896d13f5 0x195c2ee898f16a2 0x2ee413886c70cbe)) (q (w 0xd2c176876d06d6 0x1b0c19b833b05be 0x121c1ec846b05a2 0x1dac00f8b7d0912) (w 0x1dfc3b7843b02aa 0x9b20c5c35b0e1a 0x20421042ed91b2 0xc641a4834b078a))) (q (q (w 0x1dac00f863f089e 0x2063b4877502aa 0x7c2278b3915e5 0xf1600f84870316) (w 0xc0417e8ab11439 0x113c5e2442195e6 0x2041e2842108ff 0x5543b5801f16fa)) (q (w 0x7c244818b0a7e 0x62e04f82368103 0xd6c5be846b090d 0x2043be807305a2) (w 0x80c5da43c5803e 0xc7c24384290d92 0x10843b686e90692 0x1dac1f883f905fa))))) (q (q (q (q (w 0xd6c386877f02aa 0x2043be807305a2 0x7c24483c5003e 0x80e47b874e8103) (w 0xc1418984291581 0xbf43b6834906d6 0x1dac5be820307e2 0x2043b4877502aa)) (q (w 0x202189c77d003e 0x7c3b48775133a 0xf1617e8afa86b7 0x1dac189835b05a2) (w 0x2bea189c76f02aa 0xd6e16882fd170e 0xc4e00f83130911 0xfe4374824d1725))) (q (q (w 0x21dc2c8442180e6 0x1ddc268842109a7 0xc4c1ec877b0af2 0x108600f8489003e) (w 0x12241688a2f0789 0x108403987690eea 0x7c0aa876b0626 0x7c04088b70102)) (q (w 0x7c2dc877e803f 0x1da4180899c80e7 0x15bc2d740818eea 0xc4e5a3840e82ab) (w 0x1df42bc84990ab1 0x27c189836506d6 0xac4129821b0ec6 0x1ba424384290b46)))) (q (q (q (w 0x2ba43438aff0eda 0x148c0f1830d0c7e 0x14d429d87790a42 0x1da41ec8081116a) (w 0x15bc2d640818eea 0x1dbc04084888627 0x2a7c0398af90ed6 0x10862ee826c8103)) (q (w 0x19ac28ac61d046d 0xb7419d85348b2b 0x180604f86628bc3 0x191c335c5c1003d) (w 0x16fc3bd835b11ee 0x20400f87750ed2 0x1224039866b0ee2 0x1dfa039c66b0ee2))) (q (q (w 0x17043b885b9116e 0xac200fc073003e 0x6dc2d64073844a 0x191e2228b068103) (w 0x19ae09c813d03c9 0x1a1e2b4856716c5 0x792346c0d90821 0xd5c3c341b5836a)) (q (w 0x1e3236ac78d0d93 0xd843cb470d86c2 0x1d3e06f89388e5b 0x70a3b2c3590f2d) (w 0xd643c3476982fa 0x1dbe38687968ed7 0x1baa3b8c3550f2d 0x65c13f477387d6))))))) (q (q (q (q (q (q (w 0x1de614585a08eef 0x1d3a3bfc4d516c5 0x66c13f474f81c2 0x118c22f82dc90fb) (w 0x236607a842691af 0x258613e821d04fd 0x1e44009800f1271 0x26d622e85b09333)) (q (w 0xde24e2c55d0a85 0x73a0e5c0250396 0x244cc437983be 0x130e26181ce9333) (w 0xd3a500c19704f9 0xe6c1c34a9f80a2 0x2b440b481d49583 0x9c41b5899295bf))) (q (q (w 0x2b8601681d49327 0x175a579c31f1779 0x1f420f45d78742 0x6840e7441f884a) (w 0x2c1e071811895f3 0x2c3e1d0839b0845 0x161258cc0590699 0x9e259cc4990ab2)) (q (w 0xb458c4b4783fe 0x3c4076893896c3 0x13fc19c832696fb 0x2d840ea4b878a0a) (w 0x8525b0c05915be 0x1e444cc421597b2 0x2e4612d82b49333 0xa745c9c2590561)))) (q (q (q (w 0x2e7e102827a973b 0xd2c1a683370c99 0x2ed614e82b08c9b 0x16c25dcc4cb02d1) (w 0x2f25dec1b3036e 0x5a25e2c02b07aa 0x215c4304bd782ea 0x2fbe0ae81ce97b3)) (q (w 0x2fc6148828f1331 0x2fce13e807b04f1 0x12a5fac60b0385 0x6e6086810f0372) (w 0x2fde12c825b1331 0x116a5fcc1df0a71 0x1512496c14f125a 0x29542a14bfb83e2))) (q (q (w 0x1dc011812a94ab 0x2ffe0ec853897fb 0x30062ae824d13d9 0x13bc601c6910381) (w 0x301e30581c6980b 0x245e0de8359122d 0x4aa604c0b911c9 0x4dc0d04c0b80ee)) (q (w 0x1144f18adf02d2 0xd643f14c0d95be 0x752608c81d181f 0x227a609c129024e) (w 0x2b7a60ac2c10586 0xd341a582f10092 0x2f9e0278be685e3 0x173a4e5c1891395))))) (q (q (q (q (w 0x21941344c17830e 0x1d840e14c198386 0x306e0bb82b08ec3 0x2f262828bc909f9) (w 0x1892348c69109e1 0xc7c2824c1d9216 0x5440a48a40983f 0x30860f8854682a3)) (q (w 0xc14611c5070a01 0xae431e82e4984b 0x18f62e6854685cb 0x2902613c1f10465) (w 0x14aa614c2bf093e 0x1e408e4c2b8376 0x2cc4644c2d81de 0x1da413f4c2f816e))) (q (q (w 0xe241ce84249863 0x3405e4c338dba 0x61c5204c35800a 0x21402f802f02fe) (w 0x30c018826904d6 0x186c30a85f111b6 0x289c2ce405f846a 0x30de1ce83889483)) (q (w 0x9a261cc14f1031 0x237261dc1e9050a 0x32c61ec0a70156 0x30fc39c8ae8987f) (w 0x23e261fc7c1003a 0x4641a6802b00ea 0x275a620c9fd0236 0x192c1b14c4380aa)))) (q (q (q (w 0x11242238b630bee 0x201c480801d08f6 0xd8e23a87bf0e8a 0x13ba2fbc5250b61) (w 0x14aa325c189091e 0x67427f8bc90636 0x31142468c00988b 0x7c460c8189101a)) (q (w 0x1aaa622c813037a 0x15e4528824d07c6 0x78c5408c451022 0x240402a89070026) (w 0x290c23a89fd123a 0xa945338c41013e 0x247461f8293176a 0xac415a81b30502))) (q (q (w 0x23e261fc4751236 0x30f41db811714a6 0x27ec2354a5393fa 0x74622c487162a) (w 0x2400988f8988f 0x24b45284c49923a 0x17c0f888110af2 0x31240f18a81049a)) (q (w 0x311c244829f07b2 0x1d14403801d1486 0x299c0d982810f7e 0xd8c2ce4c478e36) (w 0x7ac35c894b139e 0x20442ae8a910b1e 0x9344968a510af2 0xf6404f84750b6a)))))) (q (q (q (q (q (w 0x5ac0f18a810912 0xa3c14a8c491026 0x294c533809f188e 0xa040d98c3f0e36) (w 0x7448d82b1056a 0x26a4361436388ea 0xedc1fb8ae907f2 0x1b0e4fe891d003a)) (q (w 0x9044dd81710569 0x241c51c80b300f6 0x6f44fe890100aa 0x2dc05988f89377) (w 0x294c4dd811a94a7 0xd8e23a83630b02 0x204c54088ad1019 0x6ec151853909fe))) (q (q (w 0x26ee52882b3035e 0x203422d818910b5 0x6dc0f084ff1502 0x31241f189bb035a) (w 0x95c12a825314ce 0x45c4bd8a430486 0x27f4529811b00aa 0xd8c48e867b14a2)) (q (w 0x23da42dc58108ea 0x121c00e89bb878a 0x7447a848913f6 0x7261fc9fd123a) (w 0x219c54b4c47890e 0x29442bc88110aba 0x26aa355c5b50d56 0x2bac180817b1436)))) (q (q (q (w 0xf641d086ab1502 0x24744fe8243003a 0x20344098c470852 0x246c00e8c3f0912) (w 0x182c61846ab8f82 0x163c52186c112f6 0x2a442ae8a9303ce 0x2132433c4750b6a)) (q (w 0x53c53381c5013e 0x20442bc8a510d86 0xf6423a87c110ce 0x122458a864d00aa) (w 0x27f43e08243003a 0x121c23a8813123a 0x290a326c91b003a 0x16b4140829500be))) (q (q (w 0x7140a284cd09ea 0x8d42ad86191212 0x1efc3a288070556 0x290a02fc09f08ea) (w 0x17c0f88a9b01da 0x1c6c17e83010692 0x310c23288f7120e 0x15e440884871882)) (q (w 0x28bc540892d14a2 0x299c4fd83d9013e 0x1aac32688f50912 0x240400e885b1236) (w 0x11d43e089fd123a 0x26a202fc3630486 0x14242ce42ab85fe 0xd8e10e820a85ff))))) (q (q (q (q (w 0x2f92326c2fd1351 0x13c1a589fd009e 0x26a202fc9fd00be 0x2f9c0228c35135a) (w 0x1aae08c811b000a 0xd34445802b11b9 0x23fc08d811900ea 0x27f402f890108ea)) (q (w 0x1b0e247854480bf 0x1d1627f83390a09 0x702426c3590f41 0x53c49e46098c12) (w 0x219e61c878c90b7 0x23fe18e844f0849 0x20e2483c0e3022d 0x1f7a368c7ed0da2))) (q (q (w 0x30ac13e491b86aa 0x16da496c74509fe 0x2432046af8d5e 0x2249ec831001e) (w 0x239a4d6c1db03ae 0x286e3d5800f0012 0x240948127039d 0x46a521c143001e)) (q (w 0x25aa528c0ab00a6 0x14e43cb4a8181de 0xfc5ae4a9186b2 0x1e1a549c1d1039e) (w 0xd5c3d047718ee2 0x286e0098a1a9537 0x9f25aec359136d 0x2fcc5494be581e2)))) (q (q (q (w 0x290e0098a429857 0xe2a615cc2b04f9 0x15d21c5c419073a 0x16c4618c5ad074e) (w 0x2906520858c9873 0x30fe05380ed0239 0x310602680530269 0x9e242fc85f0b1d)) (q (w 0x5cc0e74c498442 0x30c45824c4b82ee 0x9e2582c2990a3e 0xa645ac423d847a) (w 0x31361ce83869863 0x6c42e2c5c50ae9 0x2ea42d548b19162 0x313e1b0882c9753))) (q (q (w 0x1fba628c3570fe1 0x148c5ff4c5386ae 0x63c567827c98ab 0x312610d8c4898af) (w 0x279a2b9c5c50ae5 0xd8439345c586ae 0x10bc218872a93cf 0x3c407688e498b3)) (q (w 0xd643274c5b8f4e 0x1f841aa880e98bb 0x31861f586e298bf 0x1ec2631c3eb0ded) (w 0x10c4388484d909a 0x77c3b24c658f4e 0x319e28b85368ecb 0x73c029817302d1))))))))) (q (q (q (q (q (q (q (q (w 0x26c0414c6983a2 0x174c33f84928107 0x12241f8899c8927 0x31b656a811898d7) (w 0x27aa637c0df13d5 0x188419449eb81da 0x31444104329884e 0x31ce1ab87c498e3)) (q (w 0x2a3655785c51519 0x472557c20904f5 0xd5c3f04c7580b6 0x2abe5128aae98ef) (w 0x316438d84451025 0x31e60b387ee98b3 0x9f263dc55d1081 0x31f607881190082))) (q (q (w 0x2ff608c8bfd04f5 0x1e4a42ec85d0151 0x1045c24c7f891e 0x2ff663e8bfc9903) (w 0x2ac0658a5b0189 0x320e14782b094b7 0x3216187830715b1 0x65c643c33b0a4d)) (q (w 0x3124644c5af0b5a 0x302c08b4c8b844a 0x43c19e804a991b 0x65c5c3433d8216) (w 0x3246014811a991f 0xa3c649cc490561 0x325e0cb8504992b 0x1f7a64cc5791671)))) (q (q (q (w 0x13342c24c9b86ae 0x312c5214c9d893a 0xca264fc291051e 0x11aa4f4c00d13d2) (w 0xaca650c2d105a6 0xa544878ca38392 0x271e62c89c6994b 0x121a653c3570fd5)) (q (w 0x32a65738ca19942 0x15640cb85790931 0x545cf807d17e6 0x16b464385ae8933) (w 0x85a655c225190f 0x322c15842178852 0x10646264c8b851e 0x32b62ac857b189b))) (q (q (w 0x32be011802903a5 0x312c0e980410341 0x32c60bb8173026e 0x2482659c4d10a61) (w 0xa541574cb58aa2 0x145c5b689f4996f 0x32e64798a2496db 0x104a65dc5170b59)) (q (w 0x295425b4cbd861a 0x32fe18084e094ab 0x28aa660c18909dd 0xc44764a2b87c6) (w 0x16e42e0882091db 0x123c43a86649987 0x2bc606c8af090eb 0x1bd2662c3e30dd9))))) (q (q (q (q (w 0x1baa663c6eb0b06 0xdac3464cc987c6 0x33360dd85389997 0x333e1ef83e30df1) (w 0x33463fa83eb0de9 0x334e0ed82550569 0x335607780f3024d 0x1f7a667cccf19a1)) (q (w 0xaba668c6f307c2 0x73a66bc1d70546 0x2b40654cd98082 0xbc602882f099b7) (w 0x122266cccd903a5 0x337e1688cdd95d2 0xdac054840b0a91 0x5e40ba81d28817))) (q (q (w 0xb44195834a99c3 0x33961aa87b899c7 0x49e0938c15136d 0x339e2148423138d) (w 0x2bba674c2930561 0x7844cc4ceb832e 0x114c2434ced83c6 0x33c631f848899df)) (q (w 0x43c089803d0095 0x43e2b882dc807b 0x277c3c483f10bad 0x1e443c2833f08f2) (w 0x2ac49c49df803a 0xb1c24e4cf3814e 0x19ee253867a893b 0x17a24dc4a70935)))) (q (q (q (w 0x1f41c5405f875a 0x14a625585288717 0x2fda617c0bb185d 0xb45dc4bf784ae) (w 0x180e16186029773 0x72679c0ad19e5 0x4c3854905920a 0x273e2dc89ce8e17)) (q (w 0x2a22e3c5bb0b8d 0x49461440a988ea 0x2c1609e8b049853 0x2b6a659c5bf1965) (w 0xaec5e54cf5924a 0x2e5623b8b949797 0x322a178c00505e1 0x4e452d4c8b827a))) (q (q (w 0x27a607789e894b7 0x2af243cc5bf10f1 0xb445694abd8b72 0x2d8e2518b6295a7) (w 0x1dfa555c2cb1555 0x16f4323477f8942 0x1a1e25186868c8f 0x1d7a0a8c11f02a1)) (q (w 0x24945d1475f8942 0x13fc02483269747 0x50c3854cf789fa 0x9c623a82708e17) (w 0x2a5a102c2050931 0x1c52d44998b7e 0x1d5e23b875694b7 0x264a54bc2d11555)))))) (q (q (q (q (q (w 0x11d4116499388ea 0x11c20d832a845b 0x286e3d58a1a9557 0xcf267cc43b139d) (w 0x3414e808d01be 0xcf62148422811b 0x2cea67dc48f0971 0x276c1574b3b800a)) (q (w 0x94c14f82ae99fb 0x34061ab871699ff 0x124681c1b10341 0x33646814d0589f2) (w 0x94c1574d03839e 0x94c5214d079486 0xb8425d4d0984aa 0x343633f84949a17))) (q (q (w 0x2bfe12a825315fd 0x343e25484ab0a6d 0xd8a688cd030a71 0x1c01182410afa) (w 0x344e06f8a3886c7 0x1fa268acce31351 0x134441e4d1786b2 0xb2c16789f89a33)) (q (w 0x346e21d85c693f3 0x13fc27e80490339 0x1240d6819c9a3b 0x16b24c5c98b16f2) (w 0x1540194b798aea 0x2cc05b8c129a3f 0x15c5104d218236 0x349614589ce9a47)))) (q (q (q (w 0x34860e481991a41 0x349e27f87450a55 0x20da694c4d11075 0x4c6094d2b89a2) (w 0x50c4d6800f1a5b 0x18ea697c1d703b6 0x75c4d6800f0026 0x20941298d3183b6)) (q (w 0x201405487f49a67 0x1a1c2d04d35903e 0x28f44004d378b3e 0x34e618684f2947b) (w 0x97269dc3c90691 0x141c5484d3d93ca 0x74c262834c9523 0xa441478a42898b))) (q (q (w 0x13e627c83489a7f 0x27046a0c8f304f5 0x2cfa6a1c28f027a 0x78c3094d458a2e) (w 0x351e28b85388c27 0x14ea6a4c36b0a85 0x15cc5d84d4b89ba 0x118c31f4bb18a46)) (q (w 0x8f60d6823c9a9b 0x4ba6a7cb290b1d 0x129c684428d851a 0x20c42ae88349a13) (w 0x238c2ae893c9aa3 0x3544004800f0026 0x35561ac87ee9aa7 0xd643f84d57908a))))) (q (q (q (q (w 0x3c009812c9ab3 0x1c2a6adc4a70012 0x75c5d94d5d83f6 0x211c2ae88449abf) (w 0x1ca421d88109ac3 0x1d963b287869ac7 0xd22664ccc90f11 0xd2a5e0cbc10582)) (q (w 0x13442c64d658392 0xb0c1668b969acf 0x57c1204b97858e 0x1b726b5c1e51ad3) (w 0x79415746dd864a 0x32ae09e8caa9adb 0xa440c988931609 0x2c161f180a89127))) (q (q (w 0x321c61c808f0ae9 0x23c0db8c38811f 0x349c0db84fe9adf 0xcf61b2833c9ae3) (w 0x273a6b9c3e310f1 0x28526bac5b90db2 0x76c5f74d778d8e 0x42608484849af3)) (q (w 0x2d8a6bdc1971af1 0x16ec2cf85a10aca 0xf8c04f847c9afb 0x7c411a447d849a) (w 0xa5e14b827a9aff 0xc7c1a681cb1939 0xa046ba84790de6 0x163c12182b50562)))) (q (q (q (w 0x15e421387050aba 0x1bd42dc86f10b02 0x10a41a484170836 0x13445758702993b) (w 0x1bcc5588c9d0dfe 0x18fc17e86f508f2 0x1bc437e844f0bae 0x3276267859307b2)) (q (w 0x1c04280817d1425 0x1bb414580d90e96 0x13c38186e713d6 0x1bf453f834b0c52) (w 0x1b8c53886e91106 0x18fc301833b08c6 0x1bdc4f08a6707e2 0x118e21486f10dfa))) (q (q (w 0x1bac354814f1281 0x13442848a390a62 0x15437487030dce 0x2c64575841b0642) (w 0x1bf437f8bc1069a 0x2ac438085b90b26 0x1aa637a84790de6 0x1d2e24c85790e09)) (q (w 0x742448c9d08c5 0x1a9442b85b90a62 0x10a43a586cf0d9a 0x2e6c38187010a12) (w 0xb7438382eb1562 0x299c226844f08a2 0x7437886fd0afe 0x1d2e244801c8d9f))))))) (q (q (q (q (q (q (w 0x1d2c17e83010d51 0x1bf422682dd0d9e 0x1144383844f0de2 0x8fc4e746a9803a) (w 0x9ec13f828102fa 0x331c2ae88cd0dda 0x106c19080231816 0xd241a683050d02)) (q (w 0x1c1c22986e30852 0x1c1424783ad08a2 0x1c0436786ff0af6 0xb7435482e91562) (w 0x113c37886fd089a 0x118c3a5423f803a 0x23da174c23f003a 0x299c17487071732))) (q (q (w 0x7437886fd047e 0x3cc5958426847f 0x1bd431f874a85d3 0x1bcc4f08479089e) (w 0x1bc437e801d047e 0x118e02c84c4847f 0x1bf400780130dcd 0x5a262c6fd0012)) (q (w 0x20a4009800f0012 0x4c00481288d03 0x3c00489b68d53 0x1e1a367c7e70026) (w 0x228a373c7e9029e 0x242445148cd8c16 0x62434888a29283 0x151455d81c08d23)))) (q (q (q (w 0x12a4255853493c3 0x299e0c48ac89427 0x73a55dcd0f1485 0x1e52564c14502fa) (w 0x21aa595c7810312 0x207c38285c107d6 0x10c446e4b99803a 0x2464ec65311ca)) (q (w 0x2392663c00f0026 0x205c00780130012 0x4c004863a9b03 0xac26c1c825001e) (w 0x4c49e4d85853e 0x233646685b6927b 0x19926c3c14f0c11 0x7bc11c4d898b76))) (q (q (w 0x30861b58c209b17 0x18742c684b3184d 0x12ce43185b70d6e 0x1e546c6c14f106d) (w 0x12226c7c1c51146 0x104a6c8cb1905fa 0x56c0e942ed85da 0x2c2c3438b4482b7)) (q (w 0x6e457184290ffe 0x8c61a88c900de 0x1d043dd81170232 0x2d162dc816b0a0e) (w 0x1fd26c9c5b90b41 0x10f431b4d9586c2 0x16741cb8b629b2f 0x2ff65fe8116872f))))) (q (q (q (q (w 0x365a6ccc3250a09 0x36543ff44418882 0x92c12385d29b2f 0x367651e858c9b37) (w 0x162629885890b39 0x165e2c685970a61 0x16da6cfc0df12d5 0x28f45fd4da197ea)) (q (w 0x1a5c2774bfb9002 0x369618f841e9b47 0x23226d3c88b1191 0x13ec2134da980a6) (w 0x16da27dc3850ab2 0xc6c28044218842 0x14026d6c5191b57 0x187a6d7c519063a))) (q (q (w 0x46c08c89d3019e 0x36c602288c88c3f 0x23226d9c3570fe9 0x36d6029804d1502) (w 0x1d40e88caf1b61 0x168427484129b63 0x36de0ef82b289d3 0x25726dcc2a112b9)) (q (w 0xad41508dbb84b6 0x1a1a6decb9d0566 0x163411b85310296 0x16d435c86150d42) (w 0x5140e7468789a2 0xad45678a0e8d43 0x1fd26dfc2b31b7a 0x75c4ae4a7594ea)))) (q (q (q (w 0x37066de8b9d03b6 0x36e223fc2d708fd 0x1cec2e34db9853a 0x8cc0d786a08b8f) (w 0xacc15a8243141e 0xd64461861e8d43 0x230e2dd8b0b11b6 0x29246e1cdb50231)) (q (w 0x11407d4dc5819e 0x1644628a0703aa 0x31b26e3c9fd1202 0x2a0462088c90e6e) (w 0x29440b488c31b8e 0x1c6414587ff0af2 0x77c3de87a3173a 0x371e0ed81d712ba))) (q (q (w 0x3ea343c8db0d0d 0x16408c8a070d56 0x1f7a355cca113fa 0x1ffc02c8dc986b2) (w 0x187c04a86869b97 0x9344618dcb0236 0x1fec3c487410f76 0x1bd40ef87ff0af2)) (q (w 0x372230fc7a31b8e 0x117c05e82dd1a3e 0x27ec620803d0236 0xac438c8223011a) (w 0x365430f82810516 0x25743d187bd0ff2 0x77c3ff81db03ae 0x51439b461f9b8e)))))) (q (q (q (q (q (w 0x29c14589891192 0x46c38c80cf012a 0x1645ce88c5076e 0x248c6e146878fbe) (w 0x2622461ca511202 0x2b5408d8145012a 0x1f7c462868700b2 0xa2c6e2872f1186)) (q (w 0x16ec3d18b9d0e32 0xb7468f89fc8d0f 0x25405e845f1646 0x27ec08d8a65007a) (w 0x23412182231882 0x1ef43fc8db9176a 0x35f2461c95d0f12 0x2c8c2cf82490ac6))) (q (q (w 0x45c24380950852 0x1cbc43180cf0d8e 0x7c42dd87410f76 0x3002124c7190516) (w 0x349c08b848d012a 0x72462089e901de 0x77c2c987bd00b2 0x158e0ed81d712ba)) (q (w 0xa46368a771b91 0x46c50380bd178a 0x230c12486ab0ac6 0x164c34386f51b2a) (w 0x16ec0ed81d712ba 0x20040f881df0ffe 0x9263d187890c3e 0xaa40d7857918d1)))) (q (q (q (w 0x36f415982b50ac7 0x187e12489130b26 0x2462343cccf10d5 0x114c4fe8863168a) (w 0x12c037810d0852 0x37c6d989fb022e 0x14c2dc87df1192 0x5ec66c81d300b2)) (q (w 0xad46dc82a102e6 0x158c086c2b30502 0xad415989130b26 0x16da2b1c2490c3e) (w 0x16430e8db513fa 0x7c42c98dbf0d42 0x16e46de87a31002 0x4344ed82a88c3f))) (q (q (w 0x244c15a82b30b26 0x1e2412485630c3e 0x92667787f2821b 0x76c0eb821b12b9) (w 0x1fd22b1c2b30562 0x1ef43fc836111ea 0x16a429c461f8ffe 0x1aae5eb853a8d43)) (q (w 0x312461c5790ff5 0x14e2462c221044e 0x945eb45a58b4a 0x246666788689203) (w 0x2ae2491cd4b05b9 0x7448c4ab9843a 0x46c6d881189233 0x2f5e06e8b26968b))))) (q (q (q (q (w 0x2a12089c3a50225 0x45c08c84230046 0x2d121d2c0cf1492 0x7c43974a8580b2) (w 0x300614385ca968b 0x1ffc1ac8d910fbd 0x77c53a848711ee 0x43440187bd0ff2)) (q (w 0x310611285ae94eb 0x31b60bd8c671961 0x310614f8c41055d 0x27d44dec9bd1a05) (w 0x169408688030b56 0x200c62082a312ba 0xacc53a8d97021a 0x16fc6b345a594ea))) (q (q (w 0x169624385a493eb 0x5740e980591235 0x2b8c3ff84d10ff6 0x19d442b8591099e) (w 0x1bd4667824d0902 0xa8c2d4895d1722 0x170400e8429053e 0x200c3c482b30fea)) (q (w 0x246e2d28a75021a 0xa04625817d0841 0x2a144fe4ae3856a 0x31b43ff85bf15c6) (w 0xa7c151895d056a 0x1e8c2288a4914ea 0x434401891b08ca 0x43653a82b30b4a)))) (q (q (q (w 0x2f222d2c2a312b9 0x1ff2289c31f0a26 0x61c2e8491b949a 0x9a40a680630cfe) (w 0x309c6bf89270922 0x1eec4008bfb03e2 0xcec16e4a758e82 0x8ca542c5391386)) (q (w 0x51c1194987930e 0x228c3fe4ae38496 0x352e0c487fc9883 0x12e26b3c1e112b9) (w 0x51c4bb4d7d892a 0x36c60bf8187029a 0x53c11c4db3838a 0x15e408b87fb012a))) (q (q (w 0x36f60a78a1e9b6b 0x182c29f8789038a 0x1fd42de801d0b6e 0x36fe086876d1006) (w 0x232412680ab0de9 0x25403a80f3046e 0x2926e1c11b0232 0x17ac0e08b23029a)) (q (w 0xa2415885cb0486 0x236c61d82690502 0x2962db860b1616 0x10a421784230fe5) (w 0x1ac05282651aea 0x2b8c3a087f7019e 0x16f400e85b70c3a 0x2961b281f10fea)))))))) (q (q (q (q (q (q (q (w 0x90c2fd84b30921 0xa0414282b10b96 0x2c9c493818902fe 0x151c57183e7014a) (w 0x173430e86b717f6 0x2c2c2db886311b6 0x36fc4008a3d03e2 0x1db43c487410fee)) (q (w 0x16f400e87a3021a 0x1aba052c8030fea 0x99c44742658312 0x33c2bc8db50ff6) (w 0x16dc259c61d0c16 0x168427387fe8bd7 0x1fec36086d308b6 0xf6418085790966))) (q (q (w 0x6e422f82dd0912 0x29c37a89fb049a 0x102402788c900de 0x1fcc52485eb13fa) (w 0x8c2dc87bd0ff2 0x1be0678119022e 0x1fe45368cdf0de9 0x53c4d081b98f7a)) (q (w 0x113416e853f143e 0x2540378487089e 0x1ef43fc80cf022e 0x5ac00c897680df) (w 0x1eec06f8db91192 0x12f2204c7410fee 0x36cc13644b3892a 0x16dc39788db0c16)))) (q (q (q (w 0x1d043fb87bb1616 0x200c052806f0b72 0x1e8c3c4810d0eda 0x328458a865889cf) (w 0x1bd22f5c7bd0ff2 0x45c04a80a714da 0x13c46485eb01be 0x17ae30388d300aa)) (q (w 0x3ec11b84091691 0x4645038bdd012a 0x181c46985eb0236 0x1fec0a781c50f46) (w 0x4343b680a50f12 0x102460e826a8813 0x27f4539818702fe 0x139c3d1880300de))) (q (q (w 0x2942bc87fb029e 0x1026086876d0f12 0x25dc2e88d0d0d31 0x6443984e783de) (w 0x3cc46486191312 0x4645038dc3012a 0x1d043fb87bb0236 0x1a6601f8a628bd7)) (q (w 0x25422681b905b9 0x1a6408b848711fe 0x175413584e70032 0x181430388db11a6) (w 0x61c0bf85eb038a 0x1fec0a7840914e6 0x1fdc3dd84e30af2 0x14fc3de87410ff2))))) (q (q (q (q (w 0x1db440180a500de 0x28b43d18789021a 0x2943d1878900de 0x1be401810d0eda) (w 0x37c4fe89f71191 0x45c08d803f01ca 0x199411b80950373 0x714303890911a6)) (q (w 0x15e43fd8409829e 0xa043c48b490eda 0x16e4037828b0e32 0x1be08687a31006) (w 0x234c4938b690471 0x139e302860711b6 0x20040f8814f113a 0x1ac61445eb8f12))) (q (q (w 0x151c0c3817f048e 0x18741348a7517f6 0x16dc39788db0b9a 0x20040f882651616) (w 0x53451e88030b72 0x92438c406b828e 0x27b2124c0d101b6 0x172c33e82470922)) (q (w 0x5fc12483b90b9e 0x45c04a8c19030e 0x1d043fb87bb019e 0x291c2c7424783e2) (w 0x12145c483d915d2 0x273c20384290fe6 0x215c49786c70a8e 0x91c493862310de)))) (q (q (q (w 0x7c43de87f90ffa 0x273a203c5b91002 0x21bc36386998e76 0x1abe0f8818904d2) (w 0x139e0f884e70389 0x101c035486f9002 0x1abc437814d028e 0x200c3c488010bd6)) (q (w 0x1adc6a7406b947a 0xa045a48c271256 0x200c40085b9147a 0x2c8c5b48b26880f) (w 0x2e9c5fd84910312 0x200c2dc880103e2 0x18644a084908bd7 0x6e404a823513da))) (q (q (w 0x51c2e9867f0bd6 0x2d2438c8409080e 0xa041458289050a 0x1fdc2dc8a3d00d6) (w 0x20040f888030e82 0x8c02d406b8f12 0x294037806a8373 0x1ae086876d0f46)) (q (w 0x2f5a037c261038d 0x19c1b985cf030e 0x17342a285490abe 0x1692052c6351616) (w 0x216c4614373853e 0x15842a244078b82 0x102633e812f0922 0x1c6459182431605)))))) (q (q (q (q (q (w 0x10242e780d100c6 0x61c0bf81c5029a 0x249c132826915c6 0x1874203880103e2) (w 0x16dc46d85cd0c16 0x1fdc3dd885b1616 0x1db43c487a30e82 0x170400e806b021a)) (q (w 0x78c63340638fea 0x99626784d10ffe 0xdcc4ae85170625 0x99626882650ffe) (w 0x9943ff81e118cd 0x702132c4cf09a2 0x53c037440782fe 0x138c1328d7c8b4b))) (q (q (w 0x366c33f891b0a7e 0x175420385a50466 0x16dc478860b0c3a 0x743a087f70b82) (w 0x1ac3d1814f0fea 0x4343b6878900c6 0x18745a48c2684cb 0x200414085c10b6e)) (q (w 0x1e243d1814f04ca 0x1fd400e810d0eda 0x182c037426580c6 0x1fd403185c10b6e) (w 0x1e8c086876d003a 0x1bc5a4823280df 0x187403182810f12 0x743fa85c10b6e)))) (q (q (q (w 0x101e2e08da080df 0x151c33f85610ba5 0x102405280670922 0x2c8a033cb0b0b9a) (w 0x10242e780671692 0x101c0c4818702fe 0x51c461880103e2 0x2c2c2e6806f029a)) (q (w 0x1d043fb87bb0b82 0x4343b687890f46 0x18c14087f5003a 0x2da411b406384ca) (w 0x181c46d88d304da 0x287a033c1c70c0a 0x2572037c78910b6 0x7840f183730626))) (q (q (w 0x2272052c5171a8e 0x2ca422d426590b2 0x1ffc13286b7080f 0x7c440087fd014a) (w 0x1e240f8806f143e 0x19e0c4806680df 0x1e240f8806f1b7a 0x9961d08a8480df)) (q (w 0x19c2a3c14f1185 0x16fc3ff80a50ffa 0x1e240f8880100de 0x29420387fe80cf) (w 0x16dc4008a1f00df 0x16fc6de8c070d82 0x20043c480a50ffe 0x156403e8cac880f))))) (q (q (q (q (w 0x1ffa2f5c5af0b4b 0x16344ae84d103c2 0x45c2f5855b0ade 0x5dc33c8645012a) (w 0xac41598a1f0af2 0x20043c48c070d82 0x101c14088010a8e 0x1e240f8806704c2)) (q (w 0x96c6b3464583ce 0x1abe1588b930566 0x234c2f58b67046d 0x70412e86070ade) (w 0x15e4159867902ee 0xa0435787890562 0x19142df87ff1b7a 0x79c0338261080e))) (q (q (w 0x19e3c481f11002 0xad41b981e30c3d 0x93437a82431692 0x1e243d1806704c3) (w 0x18c035810d0eda 0x1e246de898680cf 0x1adc03744078a7e 0x53c42d82331256)) (q (w 0x1ffc2df85790ff6 0x101c0c487fd014a 0x101e3c482610f12 0x151e3c485470465) (w 0x53c0e0806f1a95 0x242435b85b7143e 0x151c30c892b0c3a 0x1fea037c53f0f12)))) (q (q (q (w 0x1ff40c48579110a 0x1bc2df87ff014a 0x101c1408b490f12 0x1ac086876d0f46) (w 0xaca037c06700c6 0x2a62052cb9106e6 0x145c54485ad091a 0x9bc0be81890ffa)) (q (w 0x2922203c8db0b9a 0x1e221d2c3a508a2 0x1d822a3c76d0b92 0x8d404a8117019e) (w 0x1e24134862311a6 0x25c2e745c99002 0x234c49782350812 0x173c2b0812e8bd7))) (q (q (w 0x188c4938249048e 0x6240c3817f0bd6 0x1d043fb87bb0b92 0x91e37a88010f12) (w 0x2c8c5938097182d 0x27f41ad81e48b93 0xa1c244812f0b92 0x119447b8719074a)) (q (w 0x8341128ab5090e 0xacc4ed817712ba 0x1bd412382810562 0x53c0a681471206) (w 0x1fe43fb87bb0a8e 0x1db43c487bd0e82 0x139e2738788848f 0x5fc20482490b9d))))))) (q (q (q (q (q (q (w 0x17341348189030e 0x25411a861511b6 0x1fdc3dd80cf022e 0x2e4c4ae42498e82) (w 0x2940f081e306e6 0x61c0bf85ea814b 0x29437a81c31146 0x9ac31286231212)) (q (w 0x53c0a681470492 0x1d043fb87bb09ce 0x1ffc3b688010f12 0x228a052c2470b7e) (w 0x2e2c20387fd0c0a 0x121c23288f7074a 0x5dc0f0895d1726 0x29414082b10566))) (q (q (w 0x1fe412385bf0ffe 0x984400876d0f7a 0x1e243d1806700de 0x18e031806b021a) (w 0x19e0d681b70a01 0x16b2035c18904d1 0x774636406f8442 0x1be112806e814b)) (q (w 0x2be2086c48f0a91 0x9260ac824799b2 0x123c58580e909e5 0x35d410b887884c3) (w 0x101e21d8102874b 0x121a273c30d1595 0x1574395454788ca 0x1ad43c545c98e52)))) (q (q (q (w 0x187e1b088468bd7 0x2a0a311c3df0901 0x15c0ea462585c2 0x34042228c508c8b) (w 0x31da360c6230d5f 0x2e3237ac481085e 0x17ac3cd4761885e 0x50c00786a88bd7)) (q (w 0x216628e8daa8d53 0x21be27e82c3178d 0x24f2442cd4104f1 0x10bc40748c39062) (w 0x10fc31c48ff908e 0x12842c546398886 0x64c5ac4903894a 0x263c19784129237))) (q (q (w 0x1c2a495c42d1616 0xdc18b493d843e 0xc5e26d853a806f 0x31a4bbc14f1a15) (w 0x12f24c3c3a10752 0x7fc13d49a185c2 0x4400a863a93db 0x1fac28487ec945b)) (q (w 0x240098652948f 0x4c3274a49801e 0x1522531c00f0012 0x2032539c1f106d6) (w 0x2a5a53ac843085e 0x3742e74a858ade 0x6ec29b40db81b6 0x2a660d686a8952f))))) (q (q (q (q (w 0x53c67d4acb82f2 0x23c0f1870a95c7 0x2ec257cc29512c6 0xf7c4344b678546) (w 0xa8c14f8d5a971b 0x4f414f8c86974f 0x31445868d00978f 0x1ec40c4883e97af)) (q (w 0x301e14f8b9297f7 0x347260bc73f1241 0x218c6bb4c198956 0xb0c19281309853) (w 0x4f42b78c8698cf 0x31de0f18d4698db 0x237266fc1e1055d 0x33ee009800f0012))) (q (q (w 0x298a680c51717c1 0xb8441c4a63905a 0xd5c1f586f29a17 0x33ee4048cfa9a1b) (w 0x2efa686cd0d0901 0x258c6ae8d418d52 0x353e1f587069a97 0x359e38b84450fe1)) (q (w 0x3146240842f18a1 0x35de42384450e4d 0x353a47fc36111fd 0x200a6becd0d085e) (w 0x31426d0c70707c2 0x271c3434c519afa 0x35f612a88d08d0f 0x167a6d5cabd1185)))) (q (q (q (w 0x2426d9c803147a 0x24608581110752 0xccc42b83990429 0x21ac47884d110f2) (w 0x44609e8b668217 0x248410ac5171a39 0x1bd25b3c5810222 0x1bd6628881318c6)) (q (w 0x215247fc8ff0901 0xb5c2014c5186c2 0x36ae6d589648807 0x1ffc3fd8a3d10f1) (w 0x2af44224db5999e 0x6244214dbd908e 0x7ec6a14dbf8f6a 0x337e1518cde83f7))) (q (q (w 0x350e29181e10a79 0x2f32040c081190d 0x147c2b98bcd8546 0x31943d245738546) (w 0x370e0f1831698cb 0x37165ce82a114c5 0x298a6e3c1b703c9 0x30a468e4dcb86c2)) (q (w 0xa840f189651aa6 0x1b0a614c2b50502 0x1b0e422883f1ac2 0xbfa63dc50918f5) (w 0x20f441d88370aba 0x7845a942ff9072 0x37362848b1296a7 0x218c33886c11935)))))) (q (q (q (q (w 0x373e09485049937 0x35da524c7211491 0x365a6bbc86b06c2 0x365e23d8d7707be) (w 0x2ece5d981931ae1 0x109a323c3df0c8d 0x2c2443c425110e 0xc7616b831d0756)) (q (w 0x1a1a6e8c31f0b89 0x30a4158468788f6 0x30a649081bd176a 0x6f434385131935) (w 0x141c68e4dd39242 0x160c6148dd29bab 0x3182614c57d0b02 0x2f5c6868d4f088a))) (q (q (w 0x1a025ebc8630ce2 0x23360f18a1b119a 0x2ed415882b50542 0x20f4130884898c3) (w 0x11141828dbf1086 0x162c16985c90162 0x2b4c50e84cf09be 0x21ac35b8a030852)) (q (w 0x333c4318bd70d0e 0x3184525826188f6 0x15f42c08c290b06 0x1c0c1f087fe8b93) (w 0x254607089508d0f 0x35da501cb0d13cd 0x6725ebc47b199e 0x2f9c3f64aa5954a)))) (q (q (q (w 0xd841ab82df0c9e 0x36d447889330782 0x2dc05d847b199e 0x16040b88241012a) (w 0x2ed415a8b650416 0x15f42e481bd1a26 0x30a46288d769853 0x2c022e4c47b0b92)) (q (w 0xad41058241004a 0x46c6898581173a 0x23144744b01815a 0x15f458082b1056a) (w 0x6f42e488e9815a 0x78454b82b28b93 0x2c0601f80fa952f 0x30a631d837d0c9d))) (w 0x31463208abd11c5 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(14,1835103),(15,11677712430),(25,113812943519879),(27,12175328513094859710491),(30,8117486230121823314068),(47,14630510679),(49,117660227911766),(50,76473450457222096153542850),(51,129206173704365),(53,11585037196439035723823),(54,916177787583101432530488442964),(55,139104060121269),(57,16443211957),(63,1053958323832209555),(64,9335151511563211866289),(65,3122240455364105195389350213347628507411333127),(67,102266796662930),(70,99517346324627),(71,76473487395749536770457772),(72,56826155056903920744022156),(82,9335137971074227364009),(84,12618090910408166268950),(88,8929215044004330766538),(109,122407096840672632358789126),(115,1094495670428213395),(116,3416427),(130,828748653502079126),(131,121508115734677),(132,123709555146905),(133,21270163233633991685543990854358335554),(134,13651108587333000773682),(135,76473598022154291630325941),(136,139104463233197),(137,8117544790661948219532),(147,6457112607209724887118),(148,873792345753075846),(149,873796743799586950),(150,124804368777350),(151,14905419600110310195234),(152,873791246241448070),(153,873793445264703622),(154,873797843311214726),(161,107214464712872),(168,2089335797133173826439968242941962),(170,1139544311153000629),(171,10847144907794660253702),(173,792729753027199111),(178,819750800968704134),(179,1135020363647705166),(180,1035927981128999046),(193,2170465435547780508135207559380998),(197,11437373169657520111641),(206,837765199746654346),(207,1053937981860438154),(208,1053944578930204810),(209,1053944579064422538),(218,1080961229026295949),(220,927837190884548746),(229,100067437764751),(251,11289920813158069854226),(252,11289920815357093109778),(253,1053945129424298158),(257,626470808561485763231843156162),(258,9003105586046356021395),(259,851282596369686674),(260,1089971177462849682),(261,1089973376486105234),(266,76473450479738993033724076),(267,15100256345),(268,126034796609696959604080660),(276,16913440980),(278,124829228345221518832894039),(286,6936818046562217631917),(287,121506236194840),(291,8633913992795529773222),(292,70729023460506727251017897),(304,188590895154805386962973924582324362704665931563122735),(306,8892357585753643434160),(312,12618090910408166268998),(326,1000293334364073782189368819741),(331,1139513522210095258),(339,1139539913106366621),(341,1049465171377447046),(356,1805998431794724930),(370,30226318708691662163992582),(371,846849518089057878094811643982),(372,14698561675),(374,232760536037143348928926007322),(375,82469412519982),(376,968387731553378443),(379,963883583378350214),(380,1035941177416278150),(381,129758144356491),(383,7707939644316302170567715534454844),(385,1044962122311188519),(389,7651115062),(393,1139544312226742453),(394,12175256455500821782538),(395,132506654736553),(398,623994928667413969166757707981),(403,981897982156300426),(404,8634062630277010899082),(405,1053962173263995018),(410,63140926257732844179407102635525439554),(414,120406858768467),(417,284758551601769319140658896934),(424,120960977182803),(429,9335137988668561154249),(433,57128607994349596349423751),(441,1139528366153859158),(442,12470512453668838203410),(444,132502896591014),(446,4722875446258695864376),(447,8671005660219421860034),(451,981902380739747986),(452,1089988771796639890),(453,133055739748507),(454,1089990970954113170),(459,4237315833064222390840973515113054889549561890),(463,1139543762471190739),(466,557110800890446682053399003196),(469,9298240006267967611082),(473,1058466323049865370),(475,13892788359),(476,14351864145614343323654),(482,8634058130525741744329),(487,8633918497494601515146),(499,1693417238075727897),(503,8412692696941886718105),(506,1139534415615172698),(510,3187027),(512,139104597278907),(513,1008925627301560472),(515,10478313633852252463130),(516,67133518563449852033142546417290903586),(517,284755831186615783449415794710),(527,120960977551507),(528,4722789854223926640666),(544,14942425704640249831490),(549,307039356319764441765379588124),(555,576512434652135494),(557,13872460506818700574776),(561,128106997612719),(569,21139677226),(574,4722834905063338852377),(575,8929237562002467578061),(584,194620672491619),(585,282281160255261575416230772770),(586,194621209395299),(588,14020088509202183315548),(589,1859799),(590,16242262243),(601,108211921663782136048042022),(609,1049465718582927530),(610,810742502202212376),(617,576517933217022008),(619,113652309276032744794407000),(623,128108541313192),(624,131957033337000),(626,4650209049288385189583074884517069763633700946),(627,109411771653779054783848495),(628,517286689427102108695301729244003095109658),(636,1067482318196228267),(637,604188190085763263703031169171),(649,8670987648569691291822),(650,1950089428668301334),(659,1080994218401956012),(660,1135037413930541228),(661,1135039063399170220),(675,16980385949),(682,9335137995266369102024),(689,963873686364217430),(693,13724936101522781667380),(697,1139543762403754157),(698,134706416484532),(699,1135039612953886923),(707,1139543212648358115),(708,940945655755223049760129122361),(714,1562779860714438678),(715,931042135440940007560667701304),(722,9003105606939358675099),(723,16443482301),(731,28992077918),(737,14698537099),(738,16107815009),(739,14020538874662478503996),(740,623978001639669787037960749103),(741,14315123789751604543522),(742,3416435),(743,14942159955973048975366),(744,15089733908562725388294),(745,15089887040847405711394),(746,3449191),(747,68917073748282960992862402),(748,8486466158039662133442),(749,2810167),(750,3547451),(751,1085493967456698536),(752,72846340947973834312057026),(754,3219733),(756,3318037),(757,9298140897930449190966),(758,3187019),(760,3514649),(761,3547417),(762,3514653),(763,1139531665762648237),(764,2312442300355490579888528234397714),(765,3187043),(766,139104597409979),(768,2332704912893443004169322554933273),(769,1026942225639629000),(772,576512432504389670),(773,3547439),(774,3186995),(776,3187015),(777,132503769112745),(779,1058469622188753101),(782,3547447),(783,138554572243041),(784,120410617782426),(785,12987084341976450695255),(786,108202661326189092844003375),(788,1085497268005273800),(789,80273610948675),(790,3219795),(791,76171219020333937954742472),(792,222108463186019),(793,3318087),(794,3318099),(795,1824012830304206914),(796,15052993577442286780445),(797,1035908187906162790),(798,1878064824006098994),(799,8412728726839155589314),(800,1089951383434608754),(801,1139543762806857955),(802,932341341542989959),(803,37783211944483109065949213),(804,3514703),(805,109412029912708484048576559),(806,1035947225669755014),(807,1080944184179867760),(809,702641815480746012),(810,76171219020333937954750664),(812,581901340111435754874072531138),(814,307044495029306091031446962228),(816,3383643),(817,2332704912893443004169322554933270),(818,28455207006),(820,3514715),(821,131953543487662),(822,1085496717980950733),(823,125903880405126),(827,3514721),(828,15705358563),(829,1859767),(832,1053941280395296874),(833,14698438810),(834,1697914241036337190),(835,8855401009271242760281),(836,1612350795918622790),(838,104575551798932480008347677),(840,486447588594638895),(841,8412728729038447247554),(842,481939041164845098),(843,3481963),(844,1711491561848463420),(845,1139543762806735053),(846,1139513522478481561),(848,1139543211708489904),(849,3088753),(850,3481969),(851,131956429144110),(852,1026919682631098536),(853,8892366571509669748870),(854,13872528067959399579673),(855,1135020366264803421),(858,68725987041368),(861,1228939),(862,287236245069065002984273494086),(864,871585957584304625452449513559),(865,916151800327122249299727802418),(866,14942313108601580388418),(868,113261912268854),(869,11585118278274758623261),(871,927840490828922958),(872,827016490278240978391689519178),(874,123159128227894),(875,1085497268340605101),(876,25569525854),(877,1693455173307760744),(878,1058466323049701515),(879,23019389022),(880,837771247530205330),(883,8486430115490425069607),(890,871585958027251676399067209822),(901,1026919683100868776),(902,123157517049910),(918,131953609941046),(919,4722789854223926706202),(921,132506923630797),(923,129204361674891),(924,15101173917),(925,1843293),(927,132506990731465),(929,133057014022241),(930,129207784546474),(931,1914089222441615402),(933,1769567),(935,819741454247182390),(937,23287824478),(939,4722848418613416312911),(941,1715935237286715480),(943,259998541189180248672323338274),(944,38690238436157450376405052),(946,927841590676152374),(948,20268277807),(949,113261912399926),(951,131956429209654),(952,1080977172481187894),(953,819738701575430198),(955,1058448728716075162),(956,114852675792881974466011165),(959,309519165997612314212440637474),(1061,1941677),(1062,131955221282874),(1063,113813010866315),(1064,1035951067181686880),(1065,1035951069798907993),(1066,1080987066072694873),(1067,3449209),(1068,1139539912234213546),(1069,576517383460937775),(1070,2596433184796368979650289248952342),(1071,38689906309194081282752568),(1072,1693417239149863000),(1073,27717009502),(1074,2580783),(1075,8486511180284925698087),(1076,576524530286788664),(1077,576514084926357592),(1078,4280153588489935061062),(1079,71335294353922738880110792),(1080,131956831207521),(1081,3481959),(1082,38689869460746878073749542),(1083,25301090398),(1084,522479686094930008),(1085,1855553423006302264),(1086,1058448728715903115),(1087,15839617219),(1088,13892149319),(1089,127008023109834),(1090,8633923006042299809964),(1091,76170591763467142023053466),(1092,131957099675745),(1093,13892804747),(1094,1058448728514674830),(1095,1360143716006092842),(1096,131956025860186),(1097,1139539910891856045),(1098,8855419025868775497821),(1099,1080983767806124125),(1100,28723642462),(1101,131953878376506),(1102,166033168457775),(1103,113813011087535),(1104,1035935120370294823),(1105,166033436925999),(1106,8965991420966902775942),(1107,282280554095039643588122443794),(1108,138554908508345),(1109,1711436585125765173),(1110,4612194984016065790008),(1111,837771247731761298),(1112,9335142475773030801579),(1113,28186107942),(1114,139104396075240),(1115,16980386011),(1116,1139543212648317130),(1117,1896113853172211750),(1118,15101141145),(1119,14429659278),(1120,14429667481),(1121,1089970077414260850),(1122,103915996782742),(1123,13892968602),(1124,963850593868234838),(1125,123709487784084),(1126,4888640126640130367318433047756847),(1127,3481935),(1128,16174743721),(1129,3449143),(1130,1896045682243084310),(1131,8412728729037172129949),(1132,120410617757883),(1133,3416379),(1134,981864992377716826),(1135,139102985822269),(1136,1062978719844114637),(1137,1134987379708313724),(1138,1008886590141939808),(1139,837749804301860922),(1140,9297996783847657029785),(1141,1135009373028253852),(1142,247613398103490327562007363609),(1143,134706416525492),(1144,28186771550),(1145,1053937981860438171),(1146,1139536065151385753),(1147,9335079445721964413122),(1148,8043744266731232739423),(1149,16980345005),(1150,1139531116141191322),(1151,871585958838962445641595994200),(1152,1049465169229701263),(1153,206716776783960),(1154,1139528363737342043),(1155,12550643862),(1156,3481903),(1157,28521652262),(1158,125908712800351),(1159,139100771664026),(1160,120409074057386),(1161,1482928),(1162,16107610286),(1163,1008902533395914848),(1164,8265105198913611006008),(1165,73148682903179255057121453),(1166,125908712865887),(1167,247613398103490317664657686534),(1168,16242229475),(1169,72846193301954303540723881),(1170,14765744323),(1171,11585073225236054728730),(1172,129207784136843),(1173,4722803383716654194714),(1174,76171182131347188388020378),(1175,3449203),(1176,16980418780),(1177,3449175),(1178,3383639),(1179,3088727),(1180,819735405792378934),(1181,113809789468811),(1182,1103507265045233832),(1183,15100993689),(1184,233653402034223),(1185,12617900205),(1186,16979976365),(1187,9335079443522806939842),(1188,1008923976489705526),(1189,3416445),(1190,113811198787734),(1191,7896057741189812011054),(1192,13892821131),(1193,6899902018972895789110),(1194,842274846687830140),(1195,1666400589322010674),(1196,1135006074023149614),(1197,113811266068650),(1198,963869287847886934),(1199,1747451636638908482),(1200,102816485294234),(1201,16980418748),(1202,1135006073687965820),(1203,1053943479552794762),(1204,11745312907),(1205,10336018579),(1206,12550611091),(1207,3383667),(1208,102816686686381),(1209,139100771729562),(1210,120409073827982),(1211,108202698242195238399959087),(1212,8154442781860312883387),(1213,102814740168794),(1214,1058448728581857446),(1215,96217603424395),(1216,102816082477195),(1217,8043708237934213775455),(1218,132503769120943),(1219,121510330310806),(1220,18136064257745605194104854),(1221,73450951463264431780536494),(1222,14698070163),(1223,3416411),(1224,2842967),(1225,34760011924706101771681818),(1226,9335079445721628868802),(1227,127008023109774),(1228,819754099772031030),(1229,1896072624640409638),(1230,1139536065151434946),(1231,123157517180982),(1232,13208332681419566997542),(1233,123708951339183),(1234,16174776493),(1235,16980517037),(1236,1035945575462789254),(1237,8412728724089839616198),(1238,1026919682966675591),(1239,8486484121853924925523),(1240,8929260079443331440723),(1241,1612350795918393382),(1242,1139540463198052540),(1243,927821796849270862),(1244,126458870636646),(1245,42041582015113887117391614792538095810),(1246,72846525442416925302186153),(1247,16107962497),(1248,102816619602090),(1249,132505715417264),(1250,1666400589322141778),(1251,1135030266030686301),(1252,103366308298904),(1253,1914088669464354854),(1254,94905289007684416478355482),(1255,1711436585595797564),(1256,37783175123059703584325706),(1257,8486322025257252348046),(1258,16174678121),(1259,127007485706375),(1260,31132053730108164335329322),(1261,101717040799896),(1262,16174678125),(1263,8154438261760695328822),(1264,35063091961341453690814502),(1265,8633913992245169733770),(1266,132503567728809),(1267,131951865110556),(1268,128657558978707),(1269,14429937811),(1270,1094478076094881946),(1271,1695939),(1272,131956025802831),(1273,8486484158686758821927),(1274,1693417239149862968),(1275,13892763783),(1276,123709421019288),(1277,123709421101208),(1278,119861130412127),(1279,114852675792886373586575389),(1280,1058449279075868826),(1281,72541305137558226152964184),(1282,10403078286),(1283,1204366),(1284,125908444364895),(1285,12550586515),(1286,10537320595),(1287,9298010295746184970396),(1288,7896134285344537362527),(1289,1974501),(1290,14020592919508079771708),(1291,481918149437284378),(1292,1090000864007831664),(1293,837768498281513018),(1294,1135039612953886924),(1295,7651246166),(1296,113809588076679),(1297,129207314800775),(1298,102816753819802),(1299,3121529),(1300,14698602643),(1301,38689906295679433438584857),(1302,126456924520550),(1303,76473450479740094625972418),(1304,990912329109119178),(1305,117661570195551),(1306,1053959974374162527),(1307,963883581632667694),(1308,12282183827),(1309,1507389),(1310,1135040161366581334),(1311,1080981572138434655),(1312,38690238436163498361192504),(1313,8412526042313250930856),(1314,14698340499),(1315,8855491110951476633678),(1316,810742502202245148),(1317,9298244482926741102748),(1318,1360145915297783846),(1319,14429569159),(1320,11745304711),(1321,8043744287073070301279),(1322,35063091988392191936053318),(1323,120960977617083),(1324,14020376746725965987948),(1325,828755250638954631),(1326,6899911031670984327314),(1327,8634116677871190270156),(1328,10335936647),(1329,1080962878159519856),(1330,14698127502),(1331,32644945066126123295170586),(1332,247615514018881117781284241414),(1333,2213875027064503189530),(1334,1396146123604959254),(1335,14430101639),(1336,13893189807),(1337,111829881506892948957519927),(1338,9298212975316300472413),(1339,1058466322848465038),(1340,16175136943),(1341,13614273655877214765116),(1342,10335928343),(1343,13893189767),(1344,14698094739),(1345,13208332681418425950255),(1346,626471715477242924436937056437),(1347,129207314800782),(1348,1139543212648317098),(1349,1008924522420543584),(1350,16107962574),(1351,129207784038539),(1352,819751896520187958),(1353,7158129430352400441490),(1354,977398780709625990),(1355,16175136941),(1356,1026919682966642856),(1357,113262180704314),(1358,1058448728581857422),(1359,932356186829086859),(1360,13651108582383788974135),(1361,11476877451),(1362,102266259734699),(1363,12765709902292852490266),(1364,76472970792326687528386754),(1365,1053963822531436699),(1366,932351787037712534),(1367,73146948904731627220058258),(1368,129207314800838),(1369,986406529451647123),(1370,1139544861244612796),(1371,15637807273),(1372,139102986346675),(1373,8892141388229699272872),(1374,563013181648863288),(1375,4722789871818260496410),(1376,981904030141407378),(1377,139102986403957),(1378,139100838338653),(1379,990912328639144083),(1380,96768767647783),(1381,1049464069583937707),(1382,139104060407989),(1383,103915594293390),(1384,96218677321870),(1385,8486488679886425268418),(1386,8633913992245169840270),(1387,563003285842837578),(1388,247615514129579597171806781446),(1389,70730278001252019864174786),(1390,120409141239986),(1391,8486322025257252274310),(1392,896312544523829383),(1393,108203104088588605979025455),(1394,13356005721448725102666),(1395,1026944423790444738),(1396,8412728726838417309849),(1397,9298244509318241878237),(1398,576522881958994014),(1399,134702725243050),(1400,38689094629935189449990173),(1401,73148683047312037668110543),(1402,1139539913509396685),(1403,1544765462205054998),(1404,626470808524407602758475456684),(1405,1053962173465329862),(1406,9335151511563212128460),(1407,833266548055834670),(1408,8043618171440365453455),(1409,16980050077),(1410,12618090910408098652182),(1411,12550643854),(1412,103366643826845),(1413,27918336094),(1414,4722929486155689426973),(1415,120411087610010),(1416,16617114724944771795730637837180223498),(1417,4722929496601989464156),(1418,1843413),(1419,262474119589653374185372729350),(1420,13893157039),(1421,3514711),(1422,102816283861146),(1423,12550815901),(1424,118757524668551),(1425,4722789852024635015190),(1426,128105722544297),(1427,4722789853673566847002),(1428,1843289),(1429,8633913996085943459883),(1430,132503769055401),(1431,4722789869067065245721),(1432,16174776489),(1433,1974441),(1434,1053937981860438159),(1435,1139543762471190745),(1436,604185469818179189645885489330),(1437,981886983818403975),(1438,114852675792886373922201692),(1439,139104060407995),(1440,1139531665762771132),(1441,1441853),(1442,38689869402176441069002778),(1443,1094478076094881962),(1444,1540153),(1445,1085497267870949576),(1446,8486466158039729242251),(1447,579425459663930110101102878920),(1448,63145348290971402350547985950191345693),(1449,16175161517),(1450,129207784521837),(1451,1139544860908806301),(1452,8929070911221921120426),(1453,76171182131347190535807180),(1454,927821796849270897),(1455,277331515939669829996165742636),(1456,1035941725963935914),(1457,309519165997517728723721584674),(1458,131953744789672),(1459,76473487400253686019449006),(1460,221207),(1461,16174768301),(1462,1139543212648267957),(1463,16174129257),(1464,103366642786331),(1465,12617965721),(1466,1058466873409224843),(1467,4722888963654916227154),(1468,9335142502163457474740),(1469,6937420966373282454330931436748870),(1470,842273196279382070),(1471,106390195055573523063570461),(1472,1089975025887764626),(1473,73146911988722182323912850),(1474,8929066404872709161106),(1475,8670987648019868237962),(1476,8929282601297611768013),(1477,1139543212648308937),(1478,4722888953759043084344),(1479,9298244509317771919561),(1480,11812544665),(1481,12617949337),(1482,38689869442725882091987023),(1483,1135039063264878779),(1484,1089994265327452252),(1485,1135039612953878729),(1486,12147990681),(1487,1094478076094660755),(1488,70730278001249820706291850),(1489,599233709292125307270466224332),(1490,16617195862012337906097606355501375494),(1491,139103456174248),(1492,139104597278893),(1493,14020520861914041778236),(1494,120409141239978),(1495,13208337187768711635019),(1496,9335142504910625865901),(1497,76171182131347188388135085),(1498,12349513885),(1499,129206509478086),(1500,109413622153383),(1501,623994928667413969166757707983),(1502,139102986313901),(1503,139100771729578),(1504,1035947225669820618),(1505,1058466323519676623),(1506,896316391606640786),(1507,1139544862251368629),(1508,8670987639222433071242),(1509,32040223946947669793529866),(1510,139104597401773),(1511,8929215044004330725581),(1512,129207784562827),(1513,9335137998014879834326),(1514,127007486197961),(1515,623994323244917644960673308766),(1516,1896079222381535320),(1517,8265136760399987286172),(1518,129206508961931),(1519,1094495119531794579),(1520,132506990731433),(1521,123159866687693),(1522,103366643761291),(1523,13893157003),(1524,1094477525197996179),(1525,972881435710365849),(1526,1135039612953657449),(1527,1040428282691272873),(1528,851283146125410358),(1529,103366643761299),(1530,29058523178),(1531,101716369547318),(1532,16175169711),(1533,8855491099955487432747),(1534,106665245892762),(1535,132506990272685),(1536,960671695881713977011655163933),(1537,199564514902054),(1538,3984978658960616013862),(1539,16980025497),(1540,8265109701964690702432),(1541,873796744135131270),(1542,579425458483194356600140841094),(1543,123159127662688),(1544,131956429406304),(1545,7158124910807975280774),(1546,13893132463),(1547,1090003616814358729),(1548,8671001163215454716076),(1549,12617916585),(1550,21139677222),(1551,1058470171944542378),(1552,111829918476942290041921591),(1553,129206173646957),(1554,129204025663563),(1555,11437499272096421175334),(1556,4868347801425356497524827739586616),(1557,7158183480145401471146),(1558,120410684416142),(1559,100615448510550),(1560,76473487157030168680571050),(1561,599229175598864247485581377675),(1562,963870386017198219),(1563,1089992620221554834),(1564,1139543762470928564),(1565,11585118260682304167978),(1566,981868841540862042),(1567,102814606057614),(1568,11142887380486889889839),(1569,15503843463),(1570,9298172442926902378648),(1571,1802335),(1572,102816753819818),(1573,101716571013289),(1574,995413179554291858),(1575,16108003425),(1576,623994925198989183559582548024),(1577,133054732320865),(1578,139104395583661),(1579,842269349196808334),(1580,1135026963334570077),(1581,1008891537675518010),(1582,1080944184179867727),(1583,1080983771161567322),(1585,981868288160776281),(1586,8265123232005697019962),(1587,8670956114573656211590),(1588,8486335539904828006570),(1589,1139536065151557826),(1590,9335147007963584495797),(1591,14429692051),(1592,138553499172988),(1593,15033983055),(1594,7600842269375960531078),(1595,139104396075177),(1596,1135040160829710414),(1597,8929278042715557077101),(1598,12617998475),(1599,8486321992267675230262),(1600,73146911988708436817862795),(1601,12550865077),(1602,247615514129579598823825883142),(1603,9335151511563211866284),(1604,626471413208682846405227020459),(1605,1139542659670909103),(1606,873796744336457862),(1607,71032730812578761746538634),(1608,11208343687),(1609,103366643851434),(1610,12550840490),(1611,1058470170803527855),(1612,604188190048847275151204991154),(1613,76170222770012479430598750),(1614,67707889381477186628796509),(1615,68915745429568572125208746),(1616,1135030815786868892),(1617,103365838463119),(1618,1139513521807245455),(1619,128656685744225),(1620,76170739364449026179612828),(1621,9335133493863080468661),(1622,73753441132047226266411154),(1623,96768768532615),(1624,1053944579802652841),(1625,202317723697255),(1626,134705611301043),(1627,139100771778736),(1628,70729060363004822636822699),(1629,1139544862318485692),(1630,104576031423286146071388186),(1631,131957033476264),(1632,13355929156955920621615),(1633,16913268865),(1634,837753099548024890),(1635,564568365803622983227350941789),(1636,963870386016690230),(1637,856689267271199337875698573341),(1638,132503836164269),(1639,123159664853081),(1640,7896134288640320413774),(1641,12282355881),(1642,986394982230483078),(1643,139100570378413),(1644,96768768655499),(1645,118759605330073),(1646,1026944423790395545),(1647,139104395657389),(1648,128104850071694),(1649,8634058125027780444298),(1650,113262784815201),(1651,9298167934925336166493),(1652,12550865053),(1653,1103511113872875695),(1654,1085467577835462710),(1655,15101288605),(1656,1026944424528675010),(1657,84122774093878),(1658,8634067138824709456076),(1659,8707921672962785788108),(1660,14020088509200706535453),(1661,981883686357368922),(1662,846776797316358296),(1663,139100503318704),(1664,1139543212648358057),(1665,8744810635517526139046),(1666,130305752514731),(1667,68915708518061078327165096),(1668,8375655076012326510764),(1669,8855473044873370263623),(1670,106393072869263254324232284),(1671,16175112368),(1672,8892384588107202551974),(1673,12282208403),(1674,4746653365566915461945481910894726),(1675,126457662546022),(1676,1135033558256984169),(1677,114852565058373786857340957),(1678,8707921672960638042284),(1679,13893181575),(1680,8670843513588392779947),(1681,113811198763143),(1682,14020088509200773636125),(1683,9298240006267967209642),(1684,1089997561312190569),(1685,1053968764226060393),(1686,4624869764775942602002249773301894),(1687,1026919682966675598),(1688,8486529193589360418918),(1689,8486335540454650929254),(1690,846824135148410040490903928854),(1691,7707632599820793059935603361382434),(1692,13355924648408021327914),(1693,119311441715402),(1694,8892163909526706585752),(1695,8412566580757278351528),(1696,76472970648195005167272104),(1697,139104396050605),(1698,1139543212648267963),(1699,139104396075184),(1700,13651113095330339184727),(1701,76471494908670757804802216),(1702,68917073748281861346967709),(1703,1134990677303369817),(1704,138554707320949),(1705,9298248983227028275317),(1706,133054732320881),(1707,133057014775922),(1708,138552290541681),(1709,124806650757288),(1710,8412557571359201657000),(1711,102816686661805),(1712,1135040163111411824),(1713,8929206002164486258781),(1714,932356185419800747),(1715,9298086840441269624910),(1716,6789226075724801294471),(1717,4868233922125782007180831629688967),(1718,8855283933277278535848),(1719,76473487395749536770457777),(1720,9298240006267967250602),(1721,4280153588489666617369),(1722,563013181648896060),(1724,127005338452137),(1725,1058472918575866025),(1726,16174735529),(1727,11437499272096421175318),(1728,1008905284121591904),(1729,1035926881885814886),(1730,16980050101),(1731,4722830405312002252842),(1732,233104854622302),(1733,11437247068317056942099),(1734,8634112112688173015079),(1735,11142887389289425362991),(1736,123708951306415),(1737,1711436585126035516),(1738,123159664533590),(1739,76171182036733109346246750),(1740,1058470171944239243),(1741,15089887043596923011106),(1742,931007080798429660733552377912),(1743,10537345171),(1744,9298122867041077305433),(1745,1914089222441812010),(1746,1058466873409659027),(1747,7896138793892503928918),(1748,7895994673756424454230),(1749,623994926453520921650860326968),(1750,1085496716705767594),(1751,1085496717511073962),(1752,2028404386284037923464322595741730),(1753,940910601112712702931940065340),(1755,16174776495),(1756,963874235381686358),(1757,7896039728446342111318),(1758,76171255940778802958499896),(1759,9298212957725321977899),(1760,963866538062061654),(1761,16175128745),(1762,8855288428079671877744),(1763,1080994214576505000),(1764,117661569523798),(1765,1080962878159519841),(1766,38690238436166247341867100),(1767,71032730740514567887077510),(1768,1080993117883687009),(1769,2810223327396775844551434320544134194357059631),(1770,8670987630425534726253)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577747 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98612a8dd304c1 0x36aa4d2c2a11349 0x46401d80910542 0x31466898c5101c2) (w 0x13146a983eb10d1 0x95c1298243134a 0x31862e4857d04aa 0x15f4630858104c1)) (q (w 0x1712130c5c904ae 0x2f5c62880b713ee 0x11ec2c18ccf04c2 0x95412b82530486) (w 0x2372130c57d0b92 0x2543208c2f10ba 0xcdc55545c98166 0x31464128d309557))) (q (q (w 0x15ca630c2211955 0xb345694573827a 0xdfe166837e95a7 0x2321b1c02506c5) (w 0x96c084408d827a 0x27fe2de89fe8213 0x2d7a5d8c13d1761 0x48c6d84b5f8946)) (q (w 0x29062dc8a409957 0x188a3b0c5bd0ec1 0x11bc42e462388e2 0x115e23b845690bb) (w 0x32f2238c4710d81 0x11d420546c188ee 0x99668782648817 0xc72237c46f0ec1)))) (q (q (q (w 0x10c619431d8cda 0x9e4255870a88eb 0x2572336c9c109fe 0x25946a98a490c8e) (w 0xa04149828f03c6 0x191e5b582b1056a 0x9da3b0cb7f1491 0x8c11d803b0252)) (q (w 0x344c08c81170122 0x19dc3b080e30526 0x354c667858f0d7e 0x94c5fb814312ca) (w 0x8ac323824304aa 0x9845b5847b0afa 0x14244ff423b8b06 0x298c4b28d531492))) (q (q (w 0x2cc09442778d02 0x31e44304647816e 0x358235fc7ed0fd2 0x1d862cf85a118f6) (w 0x2e82361c6c31071 0xca41c4839d05ae 0x9fc09580551383 0x259e341847512ce)) (q (w 0x9d40948d6b055d 0x2e5c5d98d2704e6 0x1eea4ffc5811242 0x2e8615c87d704e2) (w 0x1c0c3ff8d610d59 0x2f5e11d8bd69767 0x8ec30f8a3b0ec1 0x8ec47f86731296))))) (q (q (q (q (w 0x32a30fc47b138e 0x2f5c056861f07b2 0x9f40d68b348c3f 0x38c1498119055a) (w 0x46451c8966855b 0x6f4156861f01ea 0x13c64d42ad84c2 0x8c0568ccf0b92)) (q (w 0x11ec4e38119022e 0x3c450188e28b93 0x2dc4ff461f81da 0x11ec0de8ccf0c3e) (w 0xab42e480ed01e2 0x187a156c2610476 0x3b407888c907be 0x187c52d8b648c3f))) (q (q (w 0x9840de85c9055a 0x4ac13f42ad8476 0x28e401184750c8e 0x3d43418119022e) (w 0x11d467482ac88eb 0x2eca156c57d04c2 0x23fc33a885706c2 0x172623d8ccf0486)) (q (w 0x344c04881b50565 0x94c12a80e30526 0x8ec2e441b584ae 0x98423a82ad04ae) (w 0x9e211dc5830afa 0x30e40db819f15f2 0x21aa0fdc29503f6 0x6c43544261912e)))) (q (q (q (w 0x17263858d40855b 0x7ec12a82531126 0x258c63e82b10566 0x7ee11d81bd052a) (w 0x171447e8527073d 0x98443584290846 0x10a46e88424873f 0x6f45b3826110d6)) (q (w 0x35a409845c58476 0x3bc21489250416 0x4e4130886b01e6 0x57c63385048c3f) (w 0x4e433d820b0482 0x16bc34d810e82bf 0x982087c141128e 0x3ea339c23b1606))) (q (q (w 0x46c064803f00e2 0xf6466780ad022e 0x2c0c0fd847b0ce6 0x249409846738476) (w 0x3bc30f8429016e 0x7ec1cf886b01e6 0x19cc15882a31606 0xe7e0de8b650476)) (q (w 0x187e1ec8cdb199d 0x372a1cfc47b073e 0x333c435842911f6 0x954129825708f6) (w 0x57a1cfc23b073e 0x2f240778c67016e 0x19ec2e2892904c2 0x2d9411d8b03037a)))))) (q (q (q (q (q (w 0x7ec1cf8573154a 0x8ec0de847b0c3e 0x13442c0887082bf 0x95c5318ccf09a6) (w 0x57c121825504a6 0x8ec23d839f0ae6 0xad414f88cc82bf 0x18ea130c2b119be)) (q (w 0x3c00485070c96 0x160449885ab0026 0x21ac2ad80e90852 0x230c3408b8d1616) (w 0x9541218a1b12ba 0x98412b8ccf04a6 0x7ec0af81bd16ce 0x57c4d3847b0476))) (q (q (w 0x6b40cf415f8476 0x333c12b861e83f7 0x9861298d848477 0x57e2c1857d02bd) (w 0x16721cfc5091035 0x252c223858b0efe 0x2c2c6ba824f10ae 0x15741458abd11e2)) (q (w 0x159c1288b628b57 0x162c2c885310ad2 0x263c2e684e48b8b 0x162c258854289cb) (w 0x24d44b7885704e2 0x9c61b586c70d9a 0x1d7a258c8a31035 0x142c286836903da)))) (q (q (q (w 0x123c6608b770a8a 0x24bc33286970aba 0x3ac58e41ed91e2 0x142e2848aec81d7) (w 0x25408b89f718b5 0xb8449a87e31a6a 0xdac43086bd0d6e 0x8ec40f87f5100a)) (q (w 0x8ee40e825f08ea 0x333c2a1c25711d1 0x20842ae823b10f2 0x206211dc81d103e) (w 0x57c0de823b0b02 0x187e1298c828477 0x192e6be8b6b1b02 0xa040d98dd50b39))) (q (q (w 0x7b415882b51036 0x333c48c858b0486 0x1fd43a487c3037a 0x1b1c35b88210aba) (w 0x192c3d3881910c6 0x57c40f892102be 0x8ec32585430b02 0x20320f6c15f037a)) (q (w 0x142c4a5872519f2 0x8ee2ae88610d72 0x203c21d8271139d 0x8ee2ae823b0e4e) (w 0x1b1c1ac822d0fd1 0x20e440582ff0876 0x1c02116c23b0e46 0xf8c37f87030a16))))) (q (q (q (q (w 0x191c556422d845a 0x2e5c6938cf70336 0x14ac1408921045a 0x8ee3ec8ae6845b) (w 0x11d465089fb045a 0x9c63ee8ae6845b 0xa4c09d8ca1045a 0x11d41588b650522)) (q (w 0x8b60f689fb037a 0xa4426283e31579 0xacc11e81e485ff 0x94c12a824305fe) (w 0x9c211ec1bd045a 0x20c411d4271906a 0x6d46508271047a 0x27ec0de8475045a))) (q (q (w 0x33a4654422d83da 0x32a211dc7f90f7a 0x1ef43fc823b036a 0x11d40f689fb045a) (w 0x2c541ff41b5837a 0x16040da422d8912 0x2c120dac1ed127e 0x35d438388130dbe)) (q (w 0x21044a08d888477 0x8f63d98849108a 0x1fec3ff850b0ff9 0x114c11d42719006) (w 0x121c214823d04e2 0x82c68e8241012a 0x5c429582a91a26 0x2d9414081b30cd6)))) (q (q (q (w 0x24fc4fd82b1056a 0x6f449081b503da 0x12241ec8abc836b 0x8ee43b8bb28417) (w 0x7b40da82430415 0x34641f184d28417 0x8ec10588030e0e 0x7b449f81b50486)) (q (w 0x8ee49f8c448417 0x134a11eccc50f45 0x200442283e31a52 0x6d4121820b0e0a) (w 0x6d62c081ed127e 0x1c42105c0d90e55 0x1a32120c7a50876 0xf8c43442718ea6))) (q (q (w 0xbfe2628d5312ba 0x38c208843b1491 0x2c1404a8117019e 0xdac35b89350cc2) (w 0x354c67d895d0d5a 0x94c4618965098a 0x2da4208450b8486 0x1b1c49a8661160a)) (q (w 0x257421d836b139e 0x230c4b284c519f6 0xa04149828f1492 0x2dac23a850b0562) (w 0xbfa23ac93f1afa 0xacc121825303c2 0x6d449f8d7d0562 0xfc02d450b83da))))))) (q (q (q (q (q (q (w 0xa0439d8d748a87 0xad40d98d7d12ca 0x2dc1b1811a8c8f 0x192e5da8c4486c7) (w 0x6d4285893f0c8e 0x192c461464783da 0x35f415a81b30c8e 0x142c0f681b5127e)) (q (w 0xbfc4d28c448a17 0x24fc6be824304a6 0x142e28581ed036a 0xe2416582e90269) (w 0x33bc1548b15045a 0xac415a83630366 0x8b2323ca45127e 0x6ec244853d0602))) (q (q (w 0x94c17f81e10566 0x11d428586470486 0x7b40da8d7d127e 0x134c55e8d18836b) (w 0x117c089848483db 0x90c12a82fe8227 0xa4414788c288bf 0x4dc33d8d1c88eb)) (q (w 0x32cc28384b10a17 0x199440c869f1212 0x1e9c6c0858110c6 0x12c60af81bd103a) (w 0x191e29389bb166d 0x142c325c5a9090d 0xa5409d84890c8e 0x239a323c2b10546)))) (q (q (q (w 0x1e843238a450b86 0x6f43cf87b106b2 0xac414a836313f6 0x1f7c66587168cc3) (w 0xb8440546738fc2 0x45a33ac3c10152 0x19d22a1c11b0a86 0x150c04a8c411652)) (q (w 0x10a42d4850b0ce6 0xa940de8647090e 0xa541b189fb0b02 0x24244fc88b70562) (w 0x2c2c3328933131e 0xa8c258866111e2 0x6d413082b1052a 0x1f643238d5486c7))) (q (q (w 0x6f41b188b7108a 0xa5415184b113f6 0x24fc0da82610562 0xac414a82a30962) (w 0x12121b1c1b504c2 0x1986228850b966e 0xdac34684290a15 0x263c325866119f6)) (q (w 0x286c4618a491616 0xa94258836306e6 0x98415882950546 0x35745df4363836a) (w 0x30e46b7851f055a 0x250440d44b192c6 0x1e9c6c085730cca 0x23dc1e284888a17))))) (q (q (q (q (w 0x202330c4510c97 0x15cc22e86738aea 0x142c24381bd03ca 0x95415984b102be) (w 0x12c60da826106c6 0x10e401c8121123d 0x105404c809d0842 0x2c1406c8ba10d1a)) (q (w 0x23c449983e306d6 0x30a204ccb0b131e 0x2400780130b02 0x26467d84511262) (w 0x134c43484a10abe 0x131450d8a4907c6 0xa941b98d811186 0x12c414082950546))) (q (q (w 0xd8c121825504ae 0x2660da826102be 0xdac6a582711435 0x11442328cfb1492) (w 0x57c6c084870852 0x9846be89a71186 0xd8e45b8cfa84e3 0x1a040c4842101b2)) (q (w 0xa945b38a1b1492 0x25741388281052a 0x2644d38d7d1b02 0x6d4130815f037a) (w 0x12241e2822c8133 0x6d61af863682bf 0x349a0afc9fb02bd 0xdb445342718376)))) (q (q (q (w 0x364405420f841e 0x15f404c435f8e46 0x32cc35188608133 0xf163a1881e86e7) (w 0x19b20acc15912f9 0xf7c3d344a1832e 0x2e5c61544b18f46 0x7b4694450b832e)) (q (w 0xf8c37f41ed89a6 0x75c285466d8ff6 0x349438346758942 0x36ca351c6e30e0a) (w 0xf8c40187190516 0x1b1c24184290d46 0x3602351c3d910c6 0x1af614782911b2e))) (q (q (w 0x1be438e85ab0f4d 0x1d24410881f103a 0x333c35e8d970f86 0xa440cb8d268b57) (w 0x215c4308d828d7b 0x14241f1859d0d9a 0x354c4b28a63098a 0xa3c148868112ba)) (q (w 0x94c6d546df8502 0x75c0ed82b10486 0x1b7e35e86de8ec3 0x333c49081db0ec2) (w 0x90c12a8daa8ec3 0x244c15982b50522 0x2f623b0cccf0ec2 0x354c62886cd07be)))))) (q (q (q (q (q (w 0x253c5318d8104ee 0x357c0ed828f0d7a 0x1d8412b82b50562 0x9de12f86a71242) (w 0x19d453188ad0d01 0x75c6998ccf12b2 0x2dcc121825302ee 0x9dc14982b10566)) (q (w 0x26435385811242 0x90c12982fe84ef 0xac217fc1d703b6 0x16ae0ed82ff0b56) (w 0x23123b0c2530561 0xac4056c2a9015a 0x16ae0eb85ab04ae 0x333c0f6c1ed1b79))) (q (q (w 0x21840b081ce90c3 0xaa41218257035e 0x16ac48982b3056a 0x354c43c8c5082c3) (w 0xbfc158829d14c6 0x75c0ed8161199e 0xf7c43c45ab8b02 0x37146c08d5318a2)) (q (w 0x16ac5b98dc1173a 0x5840ed81d70b02 0x117e12b845e8b57 0x244c15982b50542) (w 0x1a9c13b81610b56 0x26400f41618132 0x25741f188ac84ef 0x1a044ac84c514c6)))) (q (q (q (w 0x19d412182531a66 0x1b7c0eb81db0562 0x264490827703b6 0x29ec65945ab8b02) (w 0x314435e86810a12 0x76c53182811242 0x354c2c081b3051e 0xa3c4ac827703b6)) (q (w 0x16ac12b82b10366 0x160436f45ab8132 0x95c12a8aff1a12 0x16ac15982b50522) (w 0x364411645ab8132 0x218c35b83590d7e 0x211434c88468ceb 0xa0443186c70cea))) (q (q (w 0x7c2c082ff0562 0x36ca33ac1610132 0x121421486a3198a 0x19d4351c6d907b2) (w 0xbfc158828102c2 0x19d604c85ab003e 0x13145318d531ae5 0x19d414e8db918a2)) (q (w 0x75c0ed82ff0562 0xbfe04c801f0b02 0x95c15881d70159 0x354c1d288c2815b) (w 0xa746e2895918a2 0x75c0ed8161015a 0x2642d5801f0b02 0xbfc12b82b10502))))) (q (q (q (q (w 0xa0435181ec815b 0x16ac0b0845f0542 0x95c12182b31226 0x2b62c080ad056a) (w 0x7c0ef89131575 0x333415941619afa 0x2b40b082ff83c2 0x200a04cc57d0132)) (q (w 0x250a056c82107be 0x8417243a58542 0xd643f540218972 0x16342688d8285cb) (w 0x140222fca631aa6 0x19ac15445ab9aca 0x31744db46758366 0x1a9e1298bb48d47))) (q (q (w 0x26235ec43b1a49 0x160c13b40998b06 0x12840ed815884ef 0x35ba0acc2950ae6) (w 0x56414a82b30c3e 0x56604c82771242 0x184c0ef8c551a0d 0x12842be81588943)) (q (w 0x26414a896304ee 0x128668b883882b3 0xb7c1708b190d9d 0x123c47885d50d12) (w 0x230c4ae868114c6 0x98415a8c5103b6 0x184e13b809919ae 0x32cc2838d2109fd)))) (q (q (q (w 0x50c53186650d4a 0x98415a8c5103b6 0x26466b89210c26 0x5f4134461384ee) (w 0x15f4309461f8502 0x360c1f1837c8c27 0x2514262895d14c6 0x90c129825704aa)) (q (w 0x94e13b80990c26 0x3602124c1db0491 0x207212bc95d07be 0xad2262c7ff07be) (w 0x334c531461383b6 0x160c12946bf928a 0x1b66451883684a7 0x33fc5218d470491))) (q (q (w 0x9dc0ef8c551a1e 0x26604c815904a6 0x2620acc2e5107d 0x4a469340998b02) (w 0xc8407984248493 0x9de60a8c1284a7 0x9fa172c0e317f9 0x38c32946df9816)) (q (w 0x6646cc486181da 0x224e16f8afa90ef 0x225e09181250a91 0x432427c049109d) (w 0x6bc5d8410d86d6 0x18a2462c2151512 0xd2416882d90672 0xb5c03248cd95f6)))))))) (q (q (q (q (q (q (q (w 0x23f628d8bfe91d3 0x23fe54481af0429 0x34e248cc9251b9d 0x106c243491f891e) (w 0x14c33d80051792 0x24d600e80b70236 0x7414588b70fe1 0x250e3d08717142e)) (q (w 0x236c0a881f504dd 0xc4430282870506 0x123c34a88a3142e 0x1e8c38c83430312) (w 0xc2c3fd87bb0fee 0x24d451a894308f2 0x39408d8053146e 0x160405b822b019e))) (q (q (w 0x45a0a8c0b7022e 0x54605b815101ea 0x5460a880b713ed 0x7d61d783b114a9) (w 0x27da0a8c58302a1 0x54400289fd14a6 0x202c23b87e882a3 0x203c23b87ec850f)) (q (w 0x129c09f8c188623 0x5462c181508687 0x7213bc05904ed 0x3e461943af932a) (w 0x11341c440f9801a 0xec600e8427084a 0xf644e883051781 0x2744440886c8d2b)))) (q (q (q (w 0x20c44148d51091e 0x4400a864e8f47 0x6ec4778ab490db 0x24d62288b37027a) (w 0x2cdc49a8af30a4d 0x120c00e847f08a2 0x7422885830afa 0xb5c19c80b088ff)) (q (w 0xec40798a109287 0x29145084947883e 0x24d44a18527064a 0x114423f8947166e) (w 0x120c0a8857d003a 0x11fe2c1801d08a2 0x5c31d86950c81 0x54452288e30c9e))) (q (q (w 0x15f4490847f1776 0x94e00e848304a6 0x134424781f50eb5 0x19042ae85090b36) (w 0x193c46480170c76 0xec20fac5b511c6 0x29140fa80f30642 0x248423f8bbb02a2)) (q (w 0x160c12984290afa 0x2844079811883eb 0x94e0fa8151148a 0x3cc12980430761) (w 0x15f40a88a451422 0x462021c58303ea 0x191a0fac04f1116 0x19842b9895d04aa))))) (q (q (q (q (w 0x241413089fb188e 0x1643de87f3123a 0x7402f8c2f0236 0x7408b80df0476) (w 0x17c61781511192 0x160c021857d03ea 0x8ec2c189fc8477 0xfc403240438086)) (q (w 0x12a42bb406587da 0x12a432a423b8c5e 0x22dc00e4253943a 0x8ec18085768763) (w 0x122411dcbc1063e 0xec61d88043003a 0x19344748a2f1199 0x740a8848906b6))) (q (q (w 0x17c3de891d0086 0xb4450e43ed8762 0xaae46682ab1352 0x311c1d08d1308d5) (w 0xdfc5e888f90912 0x10c00e81510556 0xec41f6857d1242 0x1941d740438b06)) (q (w 0xba2032c01d1426 0x11345228a110712 0x27f42be8151188e 0x1fc2021c043003a) (w 0x10a0a8c81308ee 0x13c5ee40438b06 0xba61c18ac68557 0x2a92021c5810085)))) (q (q (q (w 0x90c6bf4383835a 0xc8407c43af812a 0xb0c18d863e81f3 0x117c51384988763) (w 0x20b441a88311052 0xfb60a0813b027e 0x2ba42c7824d047d 0x117e00e85b507b2)) (q (w 0x11fe441833714bd 0x260a254c76b0f2d 0x149e0058011002a 0x2ff2000c0010105) (w 0x277c3c3408381ea 0x22b4516462f8086 0x2c43687d10fba 0x16d412983ed0bae))) (q (q (w 0x113c228842907b2 0x7242ef4253803a 0xeac5e485051666 0x3d4079841b04a6) (w 0x15fc1e6811b022e 0x1144126849b0af6 0x94e00e83f3047e 0x22b43f584771019)) (q (w 0x2d2c27e82870622 0x54419d849b0afe 0x180c12688f70c7e 0x18bc129890d0a4e) (w 0xf641f98c47047e 0x121a0a8c74b003a 0x282451982878d26 0x5460a889fd003a)))))) (q (q (q (q (q (w 0x1bca188c4790fe1 0xf244d543ab87c6 0x54400e8489162a 0x93450983ec879b) (w 0x121c1f98429047e 0xb643c88a5f0912 0x10c00e85b5079a 0x30321f6c57b02a2)) (q (w 0xf2c609894d01da 0x16458c82f105e6 0x72178c9ef0086 0xfb40a889ef133a) (w 0x53c342859085e7 0xbc411f8775049a 0x122424383d907e6 0x2094416848f09a2))) (q (q (w 0x20a44188a5f00ca 0xfb417982d90f22 0x10c00e85b50af6 0xd2a032c15113de) (w 0xec469d42f19556 0x46a179c01d02a2 0x2d9402c8b190796 0x50409d8a1304ba)) (q (w 0x743a583f305e6 0x1960a880650086 0x121a124c1330491 0x1d2c1e6879104a6) (w 0x1960328043003a 0xd2c53f804f1191 0x8b4243896d0c06 0x24743a58151003a)))) (q (q (q (w 0x19402f804300c6 0x744f7828684a7 0x3232179c25302a2 0x106c1908559076e) (w 0x129c2bc8bc1082e 0x7424387c9095a 0x2a0407c866e8763 0x215c2c7824311d6)) (q (w 0x126441286cd1886 0xec44188d510f46 0x284c5ad882d1052 0x129c0a083d90b6a) (w 0x20d4229842905b2 0xffc243815107ea 0x743a5806505b6 0x1961798253080a))) (q (q (w 0x27f407cc3f10e95 0x720a8c01d00ca 0x2ff207cc06501f2 0xaac47c80ed12f2) (w 0x18c2438d1f02be 0x10c00e88bd01f2 0x19416982d10596 0x92202fc15100be)) (q (w 0x3cc5ba4151825a 0x94e18888028493 0xb6e38c84790e2d 0xbce40084790fdd) (w 0xb44165845f0c5d 0x13ec5f4431185aa 0x8c05e8c0b13d2 0x46408b85a7186a))))) (q (q (q (q (w 0xec602180f517fa 0x168437385150da5 0x14d40ef8507146e 0x18bc02185b504ca) (w 0x34da1e5c4290e96 0x11f435c814b1296 0xf2c51f84d108b6 0x1cf43f487a10516)) (q (w 0x18c23c809f0f6e 0x10c2da85790762 0x10a418083d90596 0x18bc45e823f049a) (w 0x121c22982db0e96 0x3e402f801d00ca 0x18c23c87a0847f 0x167c140828b0106))) (q (q (w 0x157418886b91296 0x114c16d823f05e6 0x16d43a584870852 0x1941658043003a) (w 0x22dc07c825300be 0x47211fc05f003a 0x22a415842539816 0x45c6058b390b4e)) (q (w 0x2ac420b841b00aa 0x2f041a685c308a2 0x15e43a5848705fa 0xb4c1658043003a) (w 0x3e411f805f00ca 0x5940b982b4803b 0x12742c284cd0396 0xd345588b1900aa)))) (q (q (q (w 0x10c3a5830105fa 0x3e411f805f00ca 0x214476401d803a 0x27343c040438186) (w 0x2ee202fc7950e1e 0x1964f181a1026e 0x3e607680f10c9d 0x46a11fc19515bd)) (q (w 0x283a16dca07017a 0xbce15a82b313b6 0xc4641687d505b9 0x21604281e90431) (w 0x2f2210cca8f0231 0x145c67b43b1982a 0xf3615f8b168797 0xfb62df85b9108d))) (q (q (w 0x210c3f886c11025 0x82e105881287eb 0x211a20bc24d0e01 0x743a9445b86aa) (w 0x36414582ec88bf 0x746c34477803a 0xcee19d862888f3 0x11f6125814b046d)) (q (w 0x2a9224cc0770dc1 0x7443144fb835e 0xe7e1cf881c8a2b 0x139a293c98f0d81) (w 0x7443545b58a12 0x177e12d86128baf 0x21aa309c5bd0bad 0x18be00e880518c6))))))) (q (q (q (q (q (q (w 0x1fb2323c2d117b5 0x16fc41f464d8b7e 0x19862df880e8cab 0x14f2342c5c10fc5) (w 0x17046c04695964a 0x1b4e0f181e10d9b 0x624370c5c11035 0x20123a5c01d003e)) (q (w 0x9342ca47538b82 0x1e5c381814f0d1a 0x165600e88390e4e 0x23da3adc5bf1071) (w 0x1704317477587e2 0x74240462f900a 0x1e8e45283ce8903 0xb92412c3f30911))) (q (q (w 0x338427042e58526 0x1fac52384ee90c7 0xe7c410486b8fe2 0x21b66a68488873f) (w 0x1e5a454c1950251 0x20e2456c839029e 0x24544e4489d913a 0x23ae00e8abe91d3)) (q (w 0x217a476c51717f1 0x741de485f803a 0x104e00e8412877b 0x103a208c01d0821) (w 0x741e0440f803a 0xf0e00e83c28783 0x10521dfc01d077d 0x741a24415803a)))) (q (q (q (w 0x23e600e8abc868b 0x2cba482c01d1645 0x74434490d803a 0x16de00e85b690d3) (w 0x2c2a478c01d11e1 0x7444c491d803a 0x199600e86649133 0x2c9a49ac01d1455)) (q (w 0x745bd4943803a 0x256600e8b50928f 0xb9a00fc01d003d 0x7436842e7803a) (w 0x259e00e8af08da3 0x21d2346c01d0d19 0x745bb4875803a 0x21e600e887892df))) (q (q (w 0x35d24bcc01d1625 0x74397497d803a 0xbb600e82ec8e5f 0x13a24c1c01d1b11) (w 0x7430444e9803a 0x216e00e885a8c13 0x1082495c01d1255 0x746864421803a)) (q (w 0x26ee00e8b44932b 0x7b2085c01d0215 0x741be41ed803a 0x273600e8dcc86fb) (w 0x1bd24e7c01d16fd 0x740b046f5803a 0x134e00e84d282c3 0x13924e8c01d1619))))) (q (q (q (q (w 0x7404c44e5803a 0xb841868344803b 0x176419c8b4e8133 0x5dc46143398a72) (w 0x27e658d83c093bf 0x11da4fecaf7077d 0x219403544778876 0x146c36b48659146)) (q (w 0x1b5e06c82ec8a37 0x4dc0bb85290a79 0x1c8c14587ac93ff 0x5a601281689407) (w 0x24060e7890103a1 0x19024efc1ad13bd 0x230a504c0ab014e 0x8da507c25b04b2))) (q (q (w 0x41c0634a119956 0x3c443e40c7890a 0x1b1c5d5848690fb 0x247250ec5090a2a) (w 0x6244a14a279296 0xf5c2bf82f89457 0x28b617e8ab085f3 0xca2519c0f50849)) (q (w 0x1ab251ac0f700f2 0x1ab6582855d126e 0x6545688c57001d 0x28de1b588ea926f) (w 0xf0251cc1c3003d 0xdac20a45db8bb6 0x291e11085ae947f 0x34b2529c337064d)))) (q (q (q (w 0x67a52ac00f0012 0x6b4427832b1aca 0x29ee6248b58909f 0x1b02547c1f10f61) (w 0x7c44f04aab8cd2 0x19ec64c49e1829e 0x6a41364aad8ab2 0x11445d141ab8356)) (q (w 0x2afe0f889fc957b 0x1b02573c281142d 0x19241a24aed8852 0x148428b8cf495e3) (w 0x2bde43f87d095e7 0x363c3d6885b0f01 0x2bfe1b5841095f3 0xaca585c36b0785))) (q (q (w 0x2c361518bcd0102 0x1672589cb1b0785 0xa642fb4a27944e 0x17de31e891c8533) (w 0x327c15a463d86d6 0x2c5e0cb81df1856 0x104a591c0ed1b51 0x1d1c3324b25860a)) (q (w 0x2c9e46b84868e8f 0x10bc2404b2f917a 0x2d461d48092968b 0x63c14881d71855) (w 0xa3c148895c96b7 0x2dce34b866496cf 0x2dd628485bb144d 0xedc48e85270fbd)))))) (q (q (q (q (q (w 0x2eb407887f31192 0x5a40e74527819e 0xa54401416983a2 0x2dee2dd8b778562) (w 0x1db43c4806310b6 0x164c51d8db296ff 0x121c21485150d8e 0x2dec5bf87fb0af2)) (q (w 0x36540318b7700c6 0x2dee4588a7a96ef 0x32d43fe8a530a05 0x17f429380ab13ee) (w 0x6dc21488c9177e 0x2ff42df8579035a 0x20c47d896d18fa 0x9644aa8b7b0566))) (q (q (w 0xa542c98b770f7a 0x13dc656452780c6 0x28942008bc701da 0x86c0378c49044a) (w 0x18c14a852d1392 0x2dee5fa85b692ab 0x2e3653d8b7f82fa 0x149c5bb85bf12aa)) (q (w 0x149e3b68063052a 0x200c2dd86090ed9 0x9646dd46098a4e 0x181c45d827892ab) (w 0x90c3c4876d038a 0x1db245dcb7700c6 0x149c40185bb16f6 0x1fec2bc8a7b02fa)))) (q (q (q (w 0x2ddc3b68789029e 0x18263048b9780c6 0x18240be8b971175 0xf642448cce8c13) (w 0xe5a45dc5bb06fa 0x28f46d988f903d6 0x22ec3fd85791002 0x145430e86c70466)) (q (w 0x1e243dd87410b6e 0x149c40185bb0486 0x25545b3816b0502 0x2ddc03186090522) (w 0xf642428cce82d7 0x20044be88f90852 0x5ac0a787fb0af2 0x1824140829112aa))) (q (q (w 0x90c3b6878900c6 0x5ae293880316ee 0x104a0f5c4650909 0x2c8c08b42338862) (w 0x2541cbc9810236 0x5ac3c48063046e 0xac2293c8f111a6 0x18c0de825f129e)) (q (w 0x5ac2938243056a 0x19146e445278b7e 0x28045f9803f1192 0x65c44681cf129e) (w 0x18c0b581bd04be 0x3722293c527028a 0x3c4464802b1632 0x5ac031839701da))))) (q (q (q (q (w 0xe5c2b1827a872f 0x1fea0b5c16b00c6 0x167451e85791966 0x199428a86a50d8e) (w 0xa5440185bb0a12 0x149c3fe816b0502 0xa54159416b80c6 0x5ac3ff81df072f)) (q (w 0x77c3ff452780c6 0x145443d456382d6 0x191628a86b68c13 0x2d9c4c282430c11) (w 0x158c18b853b099e 0x1ffc03185b9147a 0x1614293880302d6 0x1d0625f85348a4f))) (q (q (w 0x5ac3ff85870939 0x93443445879242 0x5ac3a087fe90f7 0x29ec15847419242) (w 0x1d04031849d09ee 0x28f42dc8a268e83 0xa045b38be10a0e 0x5ac3ff80630e82)) (q (w 0x161e2c388031242 0x2a22181c3030ff5 0x161c0b587ff0ed2 0x36723a0c5270eda) (w 0x1da65b382af0486 0x5ec1578a3d14b1 0x1da640184cf0ed2 0x22ee2938b7f0ed9)))) (q (q (q (w 0x1da628385330ed1 0xb7c0e2885b0605 0x13fc1828769068a 0x19243a088bb0a0a) (w 0x226435b86c70c16 0x1e2403185150b6e 0x1f7c2c3816b0ffe 0x1fca181c5270eda)) (q (w 0x7cc4ab8371175a 0x7140a3814d0306 0x25745b3817d041a 0x18c0f081e30386) (w 0x1ffc3c487bb0fee 0x16dc305880102d6 0x149c3b688f1125e 0x14ec3b485388307))) (q (q (w 0x5ac3ff88030306 0x145436386b70ffa 0x9720c1c0630606 0x1a7453d817b1972) (w 0xa54088853b196e 0x10a436087f283e7 0x243c20080cf01ea 0x70c4ae817d15de)) (q (w 0x60c08881f303c6 0x1ff40b587ff00c6 0x226433485b70c16 0x149c3b687df0606) (w 0x9765f98da68307 0xd2c53f8b3504fa 0x18c2bb81e316ce 0x14d40db81830a4e))))))))) (q (q (q (q (q (q (q (q (w 0x138c0b587ff0a76 0x13340e5834c8607 0x213c12e890e86e3 0xdc417582f5021e) (w 0x78c14a895d0b0a 0x14ec0db85870f7a 0x1ffc29a852100c6 0x60c271830302d6)) (q (w 0xc0e42d87fa84bb 0x23240fe80ed04f5 0x2f442c2837105ea 0x167414081e312ba) (w 0x145440186c7147a 0x18c12e87fd116a 0x6dc28381830b0e 0x5ac3ff853b0a6a))) (q (q (w 0x133c51e86088307 0x136c5b382af0486 0x18c0b587ff0306 0x7f428b81f283fb) (w 0x5ac3ff80630a72 0x1b6c15841f38a4e 0x28f20fec5150d6e 0x14cc0fe855b0bfa)) (q (w 0x133c0318b6703e6 0x5ac3ff818309b6 0x1db442d87888307 0x60e29381830ff6) (w 0x3124512851711e5 0x7f615881f380de 0x200c14a81110a4e 0x5ac3ff80630b72)))) (q (q (q (w 0x114557425d8306 0x78c0cf82af001a 0x30e44ae8b590a2e 0x200c088829504ba) (w 0x18c29381830b72 0x2cc20c1c16b0ffe 0x1ffc031895d052a 0x78429c425d82d6)) (q (w 0x5ac4d387fe85eb 0x2ab41028c4c8a4f 0x10040228517033e 0x15bc5df82970bfa) (w 0xa54293825d03fe 0x60c0b587ff0f7a 0xc343a3420580c6 0x106403e838684bb))) (q (q (w 0x136c1814297873a 0x200c2dc878916ce 0x18c0b587ff040a 0x253c55b8b668607) (w 0xc0e031830304be 0x11e450f44198566 0x25740ff827902fa 0x60c29f878903c2)) (q (w 0x1ffc10288030b72 0x5e4181806302d6 0x77c00f40638832 0x1ffc20c80630607) (w 0x14fc50f406382d6 0x158c3b6885b0306 0x81440185b90f12 0x5ac29d87fe8307))))) (q (q (q (q (w 0x2612031c18300c6 0xc3420a416b84b2 0x1e2c3c3879506d6 0x2a1467641838f32) (w 0x16c46a388f708a2 0x138c28b8af70b5a 0x8163cd87970f22 0x33b4037c06f0561)) (q (w 0x1e5c2dc879b0a72 0x7f43c044158b7e 0x33b40ef87630d22 0x1e2c18685230a0e) (w 0x192a0fec2b308a2 0x11440fe878713de 0x14843ca899f0f22 0x16fc3cb85b90f36))) (q (q (w 0x7f620a899f090e 0x23dc228835b0911 0x145c1028af70b62 0x1e6c3c881fd09c6) (w 0x267c2df87970b72 0x1e5c6a3879a83fb 0xa7c6768538840b 0x16e43cb879b03fa)) (q (w 0x26f400f44158b7e 0x1c3c18680d914ce 0x141c3ca87810a8e 0x270c31f83fe8833) (w 0x249456d84830736 0x1e443c384190f16 0x8145c882950502 0xa7c67682a31332)))) (q (q (q (w 0x16fc3cb8521133e 0x16e43cd84150b52 0x33c533441983fa 0x340c1828b0f0ec6) (w 0x5d42ec82dd0672 0x14ec4e1863f062e 0x16a420c848313de 0x1e5420a85070a42)) (q (w 0x1e046768999040a 0xa0414a829f0546 0x16e43cb879b03fa 0x7f63c8899f0b7e) (w 0x8162ec8337169d 0xc5219cc3370691 0x10843c04315865e 0x33c140817d04e6))) (q (q (w 0xac40bb8a98882b 0x36420944198566 0x1645be81188a4f 0x15e424e84cc8ac7) (w 0x164691811a8aef 0x2b7c26581d48b0f 0x12403244cb80b2 0x1641a6834b0996)) (q (w 0x2c62032c5870ac6 0x8ca2b1c5870996 0x281c49c423381b2 0x161c03285630332) (w 0x117c0c1406580b2 0x15fc49481fd00c6 0x7544e984c90af2 0x46c06780f3008a)))))) (q (q (q (q (q (w 0x281c49c80650232 0x1943b28cae8307 0x1d920c1c11b0306 0x25643cc456380ca) (w 0x31a415185790f36 0x244c20a8c4b1486 0x1b1c2ee82b3056a 0x226428a85b70cd2)) (q (w 0x1e2c3c0870f0f22 0x13449c80ed01de 0x10562b1818300a6 0x1a322b1c265090d) (w 0x1e2c3cc836b0e76 0x10560fe84148bfb 0x1e642fe89911609 0x27e444c45fd880a))) (q (q (w 0x17f2325c2e10c13 0x1e1c32587930af2 0x25f43cc45fd83fa 0xa2c32587930af2) (w 0x121c21484510f36 0x2543c385fd0f16 0x9722fec1fd022e 0x1e544f4878b1522)) (q (w 0x9fc3bb817d0392 0x7f466485fd0f02 0x302c38780650f0e 0x18c67986eb0f0a) (w 0x24e420a8117016a 0x60e0c18053009a 0x1ab220ac3850651 0x76c0fe82b50486)))) (q (q (q (w 0x1e6c1d2808d1332 0x33cc375809508ca 0x24e408b80b500c6 0x1e2c08c805312d2) (w 0x192a2fec18319de 0x15e43c981fd1992 0x121c2fe87990d5b 0x25467980b500c6)) (q (w 0x25a408b80531272 0x17f603287870232 0x23c2356c6ad00c5 0x1e64582893303fa) (w 0x25405c80630d5a 0x29443c5811b0dd6 0x17f43a780e500a6 0x60e0c180650f0e))) (q (q (w 0x60c3c680650d91 0x60e2ae897880cb 0x257a0fecad90779 0xbf430145fd86ba) (w 0x1b261a5834d0d5b 0xd3424386ad0911 0x11941f646ad8696 0x11441f646db890e)) (q (w 0x1f543ba83ec8e83 0x1d1e2438489105a 0x36427f8a17107d 0x16a43d88aa50cf6) (w 0x9541588281052a 0x2c343bd826114c6 0x122413088ef090e 0x98435f880f0afa))))) (q (q (q (q (w 0xd044fc86268d7f 0x312c0be86d704da 0x76c3d882b501b2 0x27245318281052a) (w 0x25143818797013e 0x3214208434187da 0x233c4c780010da2 0x197c32d86570be6)) (q (w 0x15e441c82e10782 0x3641a98663108a 0x1fb41a08c8b0f62 0x20ac3ac87d31632) (w 0x1e5c04f824d07da 0x2c9428040018e06 0x79c30d8b390cd2 0x53c1b28989046e))) (q (q (w 0x21142bc88390b2a 0x1ec455280d90cc6 0x169c14a82a30b52 0x1dec48a89c90502) (w 0x1e5c126809f0002 0x2ba417e87030d7e 0x203c1f6846111ee 0x10a43a083d90e4e)) (q (w 0x1ffc24384890db6 0x207441687d50e8e 0xd063348a3e8003 0x165600e85c10001) (w 0x2e0a279cb7309e5 0x108a331c87d0336 0x153c2a6827b0b4e 0x6ec2d485288a9b)))) (q (q (q (w 0x330c4d389be8a9f 0x7660ec801e8d7f 0x26ca36dc9410cc9 0x7c44a14741876a) (w 0xafc27687ce8e8f 0x6b46a347638576 0x314a3b2ca89042a 0x1fc1944769867e)) (q (w 0x230a07bc00d01ee 0xacc1588177044a 0x2c0c51284188edb 0x1dee071829b04fa) (w 0x65c0e881711119 0xac410d841882e3 0x1fee63b880e8f13 0x80e1fb83f90405))) (q (q (w 0x1fea14dc29b1611 0x66c5f247fb86c2 0x294c68f886e8337 0x16c465d84fd074e) (w 0x190c0cdc19b0a2e 0x213e28b8af69007 0x1fac3f4810d0fbd 0xefa437c7e10fde)) (q (w 0x23c449985d7067a 0x21f61708b0a867b 0xefa14cc4610531 0x207245dc64b1362) (w 0xd5460746878d0e 0x217e2e0885e86ab 0x2f2a42ec85d101d 0x17043d343918722))))))) (q (q (q (q (q (q (w 0x1ee23a5c74b122b 0x27c1e0494193de 0x231a4a7c3e11287 0x298a4aac059140a) (w 0x347457d49898b7e 0x23dc2d482fd0cf6 0x122424388b708c2 0x95409b8cd30562)) (q (w 0xfb44df85bf0faa 0x95600e864d0276 0x298a2d4c8b70cc1 0x264a33dc3ed04c2) (w 0x198457d80d905be 0x23ec214846108a2 0x1c0c1f1867b0ae6 0x1ffc422872711ea))) (q (q (w 0x16fc41687b10faa 0xfb42c1857d0a8e 0x95400e864d137e 0x19ee2dc896484ab) (w 0x19ea4c9c5b91091 0x180c0f08ca10d4e 0x121c5e0823b04ca 0x330c4a08a130912)) (q (w 0x9542c18581003a 0x26c6661801c8477 0x8ee12a8d7d0475 0x35f44d382610d99) (w 0x95411d801d1367 0x121c1ad88f6937b 0xd6e5098489116e 0x95411d89bd1282)))) (q (q (q (w 0x269c13086ce8477 0x95611d82551afa 0x9543f885b90039 0x77c15a423b8476) (w 0x16542df801c84ab 0x26f6147867a8b2b 0xd6a3b0c67b0ec2 0x9844d986cf0286)) (q (w 0x746be8b6b0ec2 0x2f3a11dc5950476 0x4f4618459588b2 0x116622c869a93f3) (w 0xab2500c0550239 0xa7c63642ad8956 0x21860788860940b 0x2d124e7c5bd139d))) (q (q (w 0x3451a4a258b7a 0x10560068414944f 0x2baa4dec2951379 0x284c3144a359426) (w 0x2d344f785d88c53 0xc7657a831c8bb3 0xcea042c2830109 0x5ec4ff433b85a2)) (q (w 0x50e0a18a5493ff 0x27320f9c13d03e5 0x16f44e845bb8b76 0xbe605782f8939b) (w 0x198a49bc0f1126d 0x16fc2cb4663801a 0x7b61f681ec8b2f 0xdf22e2c5bf0b89))))) (q (q (q (q (w 0x914042437d8b7e 0xcee16c833a810b 0x24da0c1c5b90305 0x9640044937809a) (w 0x15342ac49d184b6 0x56e02b815a8a9b 0x28f655682c70ab1 0x13c24b8c9db12e1)) (q (w 0x137429e4a559806 0x296606c871c89bb 0x26c400e89b3137d 0x741f68b8f1363) (w 0x113c226883505ba 0x7422885b90fba 0x99424448359362 0x26ce0ef85b90fba))) (q (q (w 0x106c47180b7022d 0x2a945228505064a 0x35f413281e10ec2 0x16e43ee89b30912) (w 0x20d42be85811242 0x26c400e845107da 0x2dc24389b0816f 0x61ac8000816f)) (q (w 0x18da3b0c5b91025 0x55221ac439086a 0x2b3c1594155853e 0x16e43da443983ae) (w 0x82e2dc820a906b 0x31124d9c93f1361 0x2dc4d889b30b06 0x291639d86c09367)))) (q (q (q (w 0x299e4518605131e 0x286c10a80d90d02 0x172253fcd5b037a 0x29fc2e4c29512c6) (w 0x26cc1308cfb1492 0x5846be80b71362 0x8ea130c23b05fe 0x1a9c67d816114ce)) (q (w 0x35f405b89b104c2 0x19ec00e40b785fe 0x5840de82151367 0xbfc13086a71ab6) (w 0xec0484a7f9afa 0x8c33d805b054a 0x344c08c8117003a 0x1a0405b80cf127e))) (q (q (w 0x8ec19f8a1b14fe 0x9843538161037a 0xee17f8d7d1362 0x1a9c01d85c91365) (w 0xee6be82ff04c2 0xa8c22e86730565 0x16fc393409191f6 0x5862df87b0816f)) (q (w 0x11ec01d80010039 0x194a00ec23b1362 0x175a01dc8e3139e 0x14ac67b423b8d5e) (w 0x7466b881d084c3 0x146429c8acb0a69 0x6440b445358e8a 0x64629a83ca82d3)))))) (q (q (q (q (q (w 0x14d63f0842f0fe1 0x109a339c2e10779 0x1a2a212c425186e 0xa32345c2e70c22) (w 0xab4282428d8426 0xb409342ad89fa 0x2122016c88d01da 0x342c3f646a79ac6)) (q (w 0x17861d085e08d5f 0x1bfa3a2c01d00c5 0x19cc1df8793013e 0xdac2bf8062927f) (w 0x26ce00e87989363 0x6dc09e857b16f1 0x29fe5de845d0366 0x1a2222fc45f0d81))) (q (q (w 0x23da542c2e1091e 0x2a4623287210e2a 0x236c49388df1841 0xa944e448df8b9a) (w 0x18f43f74a99803a 0x1c8a31ec7df0fc2 0x19923efc72710f2 0x43441c48cf919e)) (q (w 0x1ffc422880f107e 0x1fcc542880a821b 0x2dc42fb47f3901a 0x1222556c36b146e) (w 0x8425b4aaf997e 0x291e1128a468043 0xdac05489910d19 0x2ade04f864a9323)))) (q (q (q (w 0x9ec13e81ff0831 0x2b3e0c384789597 0x2eda56cc0a11b15 0x25e21e4c63f0792) (w 0x6ec6c045bd8b7a 0x123c3d641bb8442 0x31fc3ca4adb8f5e 0x2f0c51682dc95d7)) (q (w 0x2bd624d8504945b 0x189257bc00d1709 0x11e447884eb0baa 0x13ae17088cf068a) (w 0xf2a467c8a50eed 0x8da470c51711c2 0x19fc6cd84d3076a 0x199443984b9092a))) (q (q (w 0x27b21dac5b70c3a 0xa3c5a349ed851e 0x1cbc65584209613 0x2c361918a9e9617) (w 0x2992591c55d1841 0x1222530c0e514c2 0x1fda532c4df0602 0x127c403882f1a92)) (q (w 0x8c510449f894a 0x201e58d83be8fef 0x2cc603c80750765 0x1460028051047d) (w 0x1c6211fc3610e39 0x12444b783690afe 0x14443bf85d30cfe 0x1c7c4be81830426))))) (q (q (q (q (w 0x16ec2df87130e12 0x163c2c5816d0aba 0x19142ae88790b7e 0x15742df852d0fbe) (w 0x8fc39d823f1652 0x9c613884fe847f 0x11f40a5874109a5 0x16dc30e84d10496)) (q (w 0xdac55f424b8b7e 0xfc42908b4a88fb 0x16ac0ce45118c7e 0xc6c28c851b0a72) (w 0x1644cb419d9b5a 0x74458489208a37 0x65c54e81df1a5e 0x2dac0bd8a4283a3))) (q (q (w 0x16ae68782b51226 0x16ee40d845f0fc5 0x283c12c82911235 0x3c432045d3803a) (w 0x191608d81190172 0x269c5df819b1669 0x16fc4c98845052a 0x1e6442d80531062)) (q (w 0x66e029877d003a 0x8245c082751925 0x190450f849b0336 0x7408b80f501e2) (w 0x66e4f58645075a 0x4540118c810c81 0x744f586450336 0x66e00e8af6822b)))) (q (q (q (w 0x20444c986a708bd 0x20c4401866a84eb 0x277c0cb80ed0c82 0xac453d82b301e2) (w 0xac42e98c45003a 0xb963ec82e5022a 0x1cfc1a484f50999 0x36b416e84d905d6)) (q (w 0x28d426089aa88bf 0x2c54243845f1736 0x1b240e5885b1076 0x1f644188489090e) (w 0x1d5a260c7991326 0x142a219c43306ce 0x142e0cb82711ae2 0x7560b1805303a9))) (q (q (w 0x9f40ea80f10259 0x65c6bd847517e6 0x3552322c50b1242 0x134320470980b2) (w 0x1dc505471380a6 0xac238cc01d0412 0x1c6638c828f0436 0x273a38fc077022d)) (q (w 0x1040cd474187be 0x1f7e08b81191412 0x282407185d314b9 0x174e4b687df01e2) (w 0x9e40fdc1fb0565 0x283c52d48038e32 0x174c401829108ea 0x1f7c07180f10c82)))))))) (q (q (q (q (q (q (w 0x60400145d392da 0x17e40fc860f0386 0x30c11b80610036 0x17cc30e821109aa) (w 0x243443d84d30c16 0x45440083e30b6e 0x97c41787d70eba 0x743cc824d0efa)) (q (w 0xe42285d30e0a 0xc04f81151001 0x174c382801d0f32 0x1002001c8450b7e) (w 0x1a9c14a88fb0eda 0xb940fd40618852 0x3d438c8bbf052a 0x174c5cc418181e2))) (q (q (w 0xa4c3b68b5683f3 0x10a421780611092 0x2dac408881f03f2 0xbac27c41f98006) (w 0x20ec2bf822d0e7e 0x1b24260885b166a 0x121c244835b04ca 0x1e643be87d91062)) (q (w 0xc5b585d3003a 0x2e3415841f983f2 0x2f8445d41fb803a 0x1842d0850707c6) (w 0xa5414984751092 0x743cc809f0502 0x24cc08a880103f6 0x1fbc48e894b11e2)))) (q (q (q (w 0x174c382877d03f2 0xfac38240618006 0x35144794115903e 0x21245df89730222) (w 0x4542eb8429088a 0x1c642e98003103e 0x7e60f18922822b 0x1c640fc847515b9)) (q (w 0x20c43ec844f0006 0xe0308487089a 0x1c6407581150e51 0x25ca001c00300c2) (w 0x170440f89930302 0x70a001c7190006 0x1f641ad40619956 0x4562e0881f1326))) (q (q (w 0x204439480d914cd 0x264c2a381150fde 0x4563d985c1103e 0x45442086431189) (w 0x45600189930efa 0x45608a85bf1089 0x1eca0c0c0cf0231 0x2cbc38241f98db6)) (q (w 0x1e643ec8831013e 0xa045a441fb803a 0x32ac585890504cb 0x16dc30581c3038a) (w 0x11e40be8b8685cb 0x19044fb8a1f0936 0x45c40080df01c2 0x1f5c172809503f6))))) (q (q (q (q (w 0x210400e8799105e 0x4ba0fdc7b303f2 0x51c48280db048a 0x7140bf8267029a) (w 0x1c142db860b0386 0x1d744a88a09048b 0x743cc882f0fae 0x99e0678117012a)) (q (w 0x20c41d68b2f1869 0x2bc12244758fb2 0x99c02d84751002 0x60408b80950046) (w 0x1f5c3ae81fb019e 0x204400e8799105e 0x1df400187b3022a 0x1f641ad84c083f7))) (q (q (w 0x2c2c0e24245803a 0x1f5c424828b04cf 0x36400e8799105e 0x182c40887b30e52) (w 0x2c2c0c544758b6e 0x33c412682811002 0x23d442c87051392 0x1f5c122866b08ea)) (q (w 0x1e643ec8831105e 0x1df40fc8841003a 0x1ecc0fd872901b2 0x16dc30e88110006) (w 0xa04133418b822a 0x1e6441787d70566 0x1ecc39480d9003a 0x9162db860b1022)))) (q (q (q (w 0x45412283830315 0x62e0fd877d0006 0x25408b8b3b0a85 0x1ca406c818b05ca) (w 0x1e6441787d703f6 0x45440887b3003a 0xb920c5c77d0006 0xf7c31183bf081a)) (q (w 0x743cc882f0fae 0x7ee44c86771636 0x1ca44d38a0f1605 0x27c31187050862) (w 0x19dc00e879903f6 0x1ecc3be83c51132 0x207c08a88110006 0xf7c35a41fb8316))) (q (q (w 0x7ec424881f048b 0xe420fdc18b1022 0x259c133c1870312 0x11e42eb892b11d6) (w 0x15fc394883b0862 0x45c32080cf1b3e 0x22fc1db80af009e 0x1fbc00e8799105e)) (q (w 0xa943b685ae8707 0x10a4218872911f6 0xfac35a85d71092 0x204440083830e0a) (w 0xc3d9877d03f6 0x1da40c5881f022a 0xa1a08ac18b103e 0x20c43ec818b917a)))))) (q (q (q (q (q (w 0x24345088b7a83f7 0x113c6788801013e 0x16dc30e882f0fae 0x1f643d988b71326) (w 0x743cc824d1062 0x207c0fd84870e0a 0x1df400181150ed2 0x24842638ab083f7)) (q (w 0x7ec3f780030a26 0x16fc36d4115822a 0x7e2143c8410f66 0x7e6420881f0b82) (w 0x7e41ad89930db5 0x1ecc3ec8287108a 0x7ec3f781151082 0xad2001c77d0006))) (q (q (w 0x158c2444115941e 0x7ee1828aa683f3 0x25fa143c4c91241 0x15fc2648c351252) (w 0x1cdc002801d15be 0x275a1c1c04d0332 0x15fc400439180ae 0x113e0708968878b)) (q (w 0x66e00181950335 0xa601480231119 0x190460580750eed 0x11d600180290fb2) (w 0xa1c44644c18336 0x11d4260803f1252 0x3c40cd403f8006 0x1d43ec86de8337)))) (q (q (q (w 0x2862143c19b0c82 0x210412e85071aaa 0x32944c944758fde 0x20440be807508ea) (w 0x66c320803f144e 0xa1e14380030392 0xa1c23ac0750231 0x11d2143c19b0c82)) (q (w 0x66c320800300b2 0x77c040419b850e 0xa544a282b30eda 0x2c643f742878006) (w 0xa1c06780f504ea 0x21040018b070232 0x66c01f80230056 0x32cc26a8492807f))) (q (q (w 0x13c457281850a62 0x20bc3ae834b060a 0x22ac4c186970d4a 0x212428a86c70a12) (w 0xa1e02c80028337 0x1ecc4208d550336 0x11d4320419b807e 0xa1c691834b0646)) (q (w 0x17fa0cdc0030336 0x66c6aa44758c5a 0xdd423a81568337 0x11d61f1894286eb) (w 0x1082249c6c90911 0x124a260c5931326 0x355439c803d00b2 0x76c42288c30446))))) (q (q (q (q (w 0xac439481d703be 0x1304140828b0566 0x1d0a260c0031062 0x16ba264c00303be) (w 0x5d412344f98ae2 0x13043d94175826e 0x91e001817d032e 0xd8442284630a75)) (q (w 0x118e00184c918a6 0x3554001831b14e1 0x118c244881e8637 0x13261d084868983) (w 0x76c461829d1889 0xc15a82b103ae 0x1f644188ae9080a 0xb72298c463103e))) (q (q (w 0x1f644188ca10992 0x13262028463103e 0x132401e82870925 0x3554231881f1062) (w 0x312c46182210446 0x276c4248003048e 0x2ba41e283ad0a62 0x211418d88310982)) (q (w 0x74231881f0fb2 0xf43848180807b 0x8da01ec8450006 0x7bc26a83bf06ea) (w 0x2c6c30e856705c6 0x21a4304890509a6 0x27c12688990b6e 0x2ba451687050fde)))) (q (q (q (w 0x6f43ec883107b2 0x12bc231881f0006 0x122440885bf078a 0x207c00e8799007a) (w 0x211418d87b308c6 0xeb416d403d9092 0xf1441887d911ea 0xa1c231881f0b02)) (q (w 0x355c01e80030722 0x190414a8bf2807b 0x325c2638a9f0303 0x602111c003032e) (w 0x65c1c882230646 0x21146aa8003007a 0xf601e80030c8a 0x7e20c0c4c30a75))) (q (w 0x118c40f803d0fb2 0xf6001803d03be 0x6bc0d0803f1415 0x74c0e78cd90e26) (w 0xfe00182b3007a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,131950053163087),(1,16241770610),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(14,183),(15,1425454),(16,7261360160768999016161786257326156),(20,1058448728514551943),(22,581891969423525055727873900622),(25,113812943519879),(27,12175328513094859710491),(29,871585955739585187585261838424),(30,133056679436402),(31,1089998115229188210),(33,3122240455364267479428002563906189049081307158),(40,8486434621845811880075),(47,6369256027706776000641441565368346),(48,747746009309096012116107059239),(49,14362787926),(50,12215246902),(51,129206173704365),(53,11585037196439035723823),(54,916177787583101432530488442964),(55,139104060145845),(57,16443211957),(63,1053958323832209555),(64,9335151511563211866289),(65,120409543901371),(66,126034796605192810220724249),(67,102266796662930),(70,12147990675),(71,76473487395749536770457772),(72,76473487395749539253485741),(76,12322906983029065572431),(82,9335137971074227364009),(84,12618090910408166268950),(86,1135030265761988697),(88,8929215044004330766538),(91,131951865372700),(99,8302007709655259881622),(109,122407096840672632358789126),(115,1094495670428213395),(116,3416427),(117,120409074057373),(123,8634062628076712738963),(124,1080966725309087856),(130,828748653502079126),(131,121508115734677),(132,123709555024025),(133,2596455472855711875676756696039490),(134,7505090788874315469965556129333298),(135,626470808782806145974608036021),(136,139104463233197),(137,1013427026764472460),(138,1089967878390882418),(147,6457112607209724887118),(148,873792345753075846),(149,873796743799586950),(150,124804368777350),(151,14905419600110310195234),(152,873791246241448070),(153,873793445264703622),(154,873797843311214726),(161,8412526041763293757582),(168,76171182131329593450250374),(170,139104530170037),(171,10847144907794660253702),(172,131957100494954),(173,932341891634372743),(175,8634089656273358938264),(176,131953878638650),(178,819750800968704134),(179,1135020363647705166),(180,71032878224385271357874344),(181,1085470876437438617),(184,1058448728514699406),(186,8634125667475641458857),(192,1085494515601891498),(193,68727195140188),(197,1026944424797028505),(200,626470506330030860124707995828),(205,9298248967281156440177),(206,8892389103253648261258),(207,1053937981860438154),(209,1053944579064422538),(213,1414190210337841178),(218,1824019978203594818),(220,927837190884548746),(221,8744765601171123798112),(229,100067437764751),(232,76170997641389552667320462),(234,127005338452103),(236,132503030833198),(245,139103322177693),(246,9298249016216268767288),(249,9335137971623983227054),(250,1695883),(251,11289920813158069854226),(252,132506252230832),(253,12766061198457352970266),(254,56826525286097205461726659307928371206),(257,626470808561485763232178651289),(258,579425459774628592790361669826),(259,851282596369686674),(260,1089971177462849682),(261,9298140883638945275931),(263,18943527406226800704871739053606010920),(266,76473450479738993033724076),(267,15100256345),(268,129207784128651),(276,16913440980),(278,123709421060248),(281,12765583798203610259485),(285,9298086840443350032472),(286,963872585039945786),(287,702630269064978460),(288,8043618171438351753274),(290,68725987041367),(292,129207382007947),(293,13208377720164619575337),(297,7158142929604531273862),(298,16174743727),(299,8265105214309727010905),(302,4722852930459380867114),(304,623994324019996184319509495980),(306,499769),(307,2028461338780248631477518563926059),(312,9298240006267967348906),(314,623994927855401383972806713370),(315,932341339932147846),(323,133054799667314),(326,1000293334364073784938147889181),(331,121510397894811),(332,1139534414541709485),(333,139100771729565),(339,1139539913106366621),(341,15772278923),(342,1058470170803470504),(356,1805998431794724930),(365,963870386017124486),(370,316942875637783676450943221782),(371,103375185313602399407587406),(372,990912328974688403),(374,27808651491857247890653210),(375,82469412519982),(376,1053963822732370062),(377,9297996782747675492504),(378,16175169709),(379,963883583378350214),(380,65289927305010855409819782),(381,129758144356491),(383,1974445),(385,16174686254),(389,7651115062),(392,1080980472493310064),(393,1139544312226742453),(394,1486237360290619402),(395,132506654736553),(398,8929282601847367581901),(403,981897982156300426),(404,8634062630277010899082),(405,1053962173263995018),(410,63140926257732844179407102635525439554),(412,121509928083654),(413,132506587996365),(414,66194370797589734380724246),(416,15827824379233561034778),(417,129207985717422),(418,183623744045126),(424,120960977182803),(426,123159127662671),(429,1139543211977072834),(431,8486484144393913065499),(433,9335065910180782080090),(440,70126220951337874474057905),(441,522479686430548056),(444,132502896591014),(446,62129319903288),(447,1058472370632253645),(449,129204361560203),(451,981902380739747986),(452,1089988771796639890),(453,133055739748507),(454,1089990970954113170),(456,127007485976711),(459,16980074672),(463,9298240005718076661856),(466,11745468573),(469,927825092095434830),(471,11437814574651831443511),(472,71032730763036967359168650),(473,1058466323049865370),(474,1427402879079656398792414806301975082650877986),(475,13892788359),(476,14351864145614343323654),(478,1540279456911474758),(479,1540279456911474710),(480,1540279456911376406),(481,1540278906820018198),(484,71032804631086303169601730),(485,76473450479738995181469900),(486,32040297801453765893636102),(487,8633918497494601515146),(499,1693417238075727897),(502,16913399937),(503,8412692696941886718105),(506,856730678146176996341057290266),(510,3187027),(512,139104597278907),(513,1008925627301560472),(515,10478313633852252463130),(516,67133518563449852033142546417290903586),(517,34760233285634986286137366),(519,1558296054712647754),(520,1558296054712647706),(521,1558296054712582170),(522,8966171582545995710611),(523,1053925882802413623),(524,125356943507627),(527,120960977551507),(528,576493741612023834),(530,8929210537655118545042),(537,38690238395621754725376079),(538,14942313110800871997469),(540,11745468558),(544,14942425704640249831490),(549,307039356319764441765379588124),(551,11745337483),(555,576510785384693830),(556,1139543762806726861),(557,1135039055814991951),(559,4888642616122395453819870019666086),(561,16241279073),(567,563013731606028348),(568,106394770212927810724175959),(569,21139677226),(570,1540278906014588953),(571,4612095886679368613917),(572,576517380843626538),(574,284753715345052498620337020950),(575,8634116679520659103951),(576,1585337444088905816),(584,194620672491619),(585,1026944424931352718),(586,194621209395299),(588,102266997989527),(589,1859799),(590,16242262243),(591,1666464917665529957),(592,131956832059494),(596,131955221250102),(600,1008923976758140986),(601,108211921663782136048042022),(608,16242114674),(610,1080987070233444441),(613,7637848362908904669318),(617,70375724220472),(619,113652309276032744794407000),(622,1085497266058690729),(623,128108541313192),(624,131957033337000),(626,8458081755156015649691427482067026),(627,109411771653779054783848495),(628,63145347830456800377835441619514777626),(629,38689574294818503111663663),(633,576519582752784426),(636,1139531666299519157),(637,103916332499115),(645,9298240006267967332527),(648,76473450448213247967027394),(649,8670987648569691291822),(650,3383424),(653,127008023109807),(659,12765561280205473407005),(660,1135037413930541228),(661,1135039063399170220),(666,9298140911124588765262),(673,113261375832198),(675,16980385949),(678,73450582456313818746601626),(679,130307833176253),(682,9335137995266369102024),(689,1085491219818627248),(693,13724936101522781667380),(697,139104463184045),(698,134706416484532),(699,1053969871657287846),(707,13892968583),(708,940945655755223049760129122361),(714,9335142492817743012045),(715,113652604410425475460472888),(722,9003105606939358675099),(723,16443482301),(724,1139542662220619866),(725,1085495615851724975),(730,896306371543924372040243961903),(731,3539072),(733,579423645832091459789945266202),(734,563013732344275036),(737,14698537099),(738,7627097172625043414827056494821401),(739,14020538874662478503996),(740,1139513522142937256),(741,14315123789751604543522),(742,3416435),(743,14942159955973048975366),(744,15089733908562725388294),(746,3449191),(747,70375254491224),(748,1035945575932559499),(749,1400667868462891030),(750,3547451),(751,11745435801),(752,72846340947973834647601346),(754,3219733),(756,3318037),(757,9298140897930449190966),(758,3187019),(760,3514649),(762,3514653),(763,576524531696025650),(765,3187043),(766,1747451637511389250),(768,2332704912893443004169322554933273),(769,1026942225639629000),(773,3547439),(774,3186995),(776,3187015),(777,68725987049560),(779,1058469622188753101),(782,3547447),(783,1414234198319259698),(784,120410617782426),(785,1585337444088905815),(786,108202661326189092844003375),(788,132506990723272),(789,80273610948675),(791,1008926173499719770),(792,222108463186019),(793,3318087),(794,3318099),(795,1824012830304206914),(796,15052993577442286780445),(797,1035908187906162790),(798,599228873367427325788653469746),(799,8412728726839155589314),(803,1008927827197239452),(804,3514703),(805,4722830402015615115286),(806,131955220815950),(807,1080944184179867760),(809,702641815480746012),(810,131957099864170),(812,581901340111435754874072531138),(814,307044495029306091031446962228),(816,131956026122330),(817,8929282580404407320715),(818,3473536),(820,3514715),(821,131953543487662),(822,1035945572240769113),(823,125903880405126),(825,12618036865563303231567),(826,76171181924159614625366172),(827,3514721),(828,15705358563),(829,1135006073687965825),(832,1053941280395296874),(833,14698438810),(834,123159127793742),(835,8855446079355061403737),(836,1612350795918622790),(837,109118173252582246693093454),(838,12765561280206010277917),(840,486447588594638895),(841,8412728729038447247554),(842,1085497265186275497),(843,3481963),(844,1711491561848463420),(845,1139543762806735053),(846,1139513522478481561),(848,1139543211708489904),(849,1080977170065604742),(850,3481969),(852,1026919682631098536),(853,8892366571509669748870),(854,125359426756750),(855,8855473096552094556231),(858,68725987041368),(861,1228939),(862,14020088509200706527261),(863,15033802881),(864,12765628834750780792858),(865,916151800327122249307646722098),(866,14942313108601580388418),(868,1026942225639661710),(869,11585118278274758623261),(870,1008905284121591937),(871,927840490828922958),(872,100954161410918088182521930),(873,1085490667579646081),(874,123159128227894),(875,27808651491857247890653213),(876,11142887389284056653871),(877,70375925309487),(878,1058466323049701515),(880,128657893892202),(883,8486430115490425069607),(890,106394770266998495654183009),(901,1026919683100868776),(902,123157517049910),(911,12013748371),(918,131953609941046),(919,576493741612089370),(921,132506923630797),(925,1843293),(927,132506990731465),(928,1585335794821423133),(930,1753174),(931,4722884429266077171738),(933,8634085135078860529707),(935,819741454247182390),(937,123159933100122),(939,4722848418613416312911),(941,131956831428710),(943,259998541189180248672323338274),(944,138553095888986),(945,199027308986435),(946,9335137998015013798062),(949,113261912399926),(951,131956429209654),(952,1080977172481187894),(953,819738701575430198),(954,76472970819354333613318338),(956,114852675792881974466011165),(957,139103523266717),(959,309519165997612314212440637474),(964,125356943499435),(977,601709588411321238805166506118),(1017,7261682063566961941832633420562511),(1019,13892771975),(1021,9335110967067574804570),(1027,1932092624492707862),(1042,15101255833),(1050,138550948405306),(1061,1941677),(1062,131955221282874),(1063,1139543212648063082),(1064,1035951067181686880),(1065,1035951069798907993),(1066,1080987066072694873),(1067,3449209),(1069,70375656841263),(1070,39881261755788483058145475530374963222),(1071,522470889263661112),(1072,102814740168732),(1073,1080992017096761486),(1074,481918149437308975),(1075,8486511180284925698087),(1076,70376529526840),(1077,896344759624742151614636867626),(1078,8412728729038178762909),(1079,7505090787060779112545627602010162),(1080,131956831207521),(1081,3481959),(1082,4722884455657577693222),(1083,1058470171944280203),(1084,63779258556504),(1085,576524529883865113),(1086,103367400792108542871592982),(1087,15839617219),(1088,13892149319),(1089,127008023109834),(1090,8633923006042299809964),(1091,76170591763467142023053466),(1092,131957099675745),(1093,13892804747),(1095,1360143716006092842),(1096,131956025860186),(1097,1053962173465329735),(1098,8855419025868775497821),(1099,203417369329699),(1100,3506304),(1101,131953878376506),(1102,11142914410882491932719),(1103,113813011087535),(1104,1035935120370294823),(1105,166033436925999),(1106,8965991420966902775942),(1107,282280554095039643588122443794),(1108,7158178969948368552070),(1110,8855473083357954695207),(1111,837771247731761298),(1112,9335142475773030801579),(1113,28186107942),(1114,139104396075240),(1115,16980386011),(1116,1139543212648317130),(1118,15101141145),(1119,14429659278),(1120,14429667481),(1121,1089970077414260850),(1122,76473487400253688703828142),(1123,13892968602),(1124,963850593868234838),(1125,123709487784084),(1126,8892384612299277197510),(1127,601709890642776143012215996550),(1128,16174743721),(1129,3449143),(1130,1896045682243084310),(1131,8412728729037172129949),(1132,120410617757883),(1133,3416379),(1134,981864992377716826),(1135,8458391268877788209022059355234330),(1136,76473450479738995382894798),(1137,1134987379708313724),(1138,1008886590141939808),(1139,837749804301860922),(1140,1080967276877168792),(1141,576511335945879578),(1142,139104396075183),(1143,134706416525492),(1144,3440768),(1146,1139536065151385753),(1147,9335079445721964413122),(1148,68727194976312),(1149,16980345005),(1150,132506923163821),(1151,76473450479738993235148974),(1152,8597218666330316988586),(1153,206716776783960),(1154,576491542320398358),(1155,12550643862),(1156,3481903),(1157,28521652262),(1158,576508584750628889),(1159,139100771664026),(1160,120409074057386),(1161,1482928),(1162,123157785616442),(1163,1008902533395914848),(1164,581900130890490747562029564038),(1166,3408000),(1167,109412029908202684592807978),(1168,16242229475),(1170,14765744323),(1171,11585073225236054728730),(1172,129207784136843),(1173,576514084724908058),(1174,76171182131347188388020378),(1175,3449203),(1176,16980418780),(1177,3449175),(1178,4722888948260679376921),(1179,1026923531458699403),(1180,819735405792378934),(1181,113809789468811),(1182,1103507265045233832),(1183,846820506821127387566534443087),(1184,1597518),(1186,16979976365),(1187,846853145309220565352855535686),(1188,1008923976489705526),(1189,3416445),(1190,113811198787734),(1191,12618009843414642122777),(1192,13892821131),(1193,6899902018972895789110),(1194,13892968595),(1195,1666400589322010674),(1196,7708172398800220013494626989596701),(1197,113811266068650),(1198,963869287847886934),(1199,1747451636638908482),(1200,102816485294234),(1201,16980418748),(1202,1135006073687965820),(1203,4722780864068108902429),(1204,11745312907),(1205,10336018579),(1206,12550611091),(1207,576524531696156754),(1208,842273197823205528),(1209,139100771729562),(1210,120409073827982),(1211,108202698242195238399959087),(1212,576529479565672540),(1213,102814740168794),(1214,68727195009084),(1216,102816082477195),(1218,132503769120943),(1219,121510330310806),(1220,1080962878159519873),(1221,73450951463264431780536494),(1222,14698070163),(1223,3416411),(1224,284754017687192385712879280150),(1225,138554706501746),(1226,12987435652986237100124),(1228,819754099772031030),(1229,1896072624640409638),(1230,1139536065151434946),(1231,123157517180982),(1232,13208332681419566997542),(1233,123708951339183),(1234,16174653597),(1235,16980517037),(1236,1035945575462789254),(1238,1026919682966675591),(1239,8486484121853924925523),(1240,1040431577198977107),(1241,16241279030),(1242,1139540463198052540),(1243,927821796849270862),(1244,126458870636646),(1245,4722884429816101527578),(1246,851283145454321793),(1247,16107962497),(1248,599233709255209296722970951818),(1249,132505715417264),(1250,1666400589322141778),(1251,1135030266030686301),(1252,103366308298904),(1253,1914088669464354854),(1254,68725987016733),(1255,1585335794821431325),(1256,1026922431410020487),(1257,8486322025257252348046),(1258,16174678121),(1260,31132053730108164335329322),(1261,101717040799896),(1262,16174678125),(1264,287236849531992808752303956010),(1265,8633913992245169733770),(1266,132503567728809),(1267,131951865110556),(1268,128657558978707),(1269,14429937811),(1270,133603213615258),(1271,1695939),(1272,131956025802831),(1273,8486484158686758821927),(1274,1693417239149862968),(1275,13892763783),(1276,9335142475223409205418),(1277,123709421101208),(1278,26599578134316626766872598),(1279,9298244509317503328425),(1280,113809789468807),(1281,8486340029207381065789),(1282,1139544312495554741),(1283,1204366),(1286,10537320595),(1289,1974501),(1290,14020592919508079771708),(1291,481918149437284378),(1293,837768498281513018),(1294,8301611362648662564924),(1296,113809588076679),(1297,129207314800775),(1298,1585335794821455960),(1299,8634062628076712550547),(1300,14698602643),(1301,4722848400468722704410),(1302,71032804604064704868483266),(1303,76473450479740094625972418),(1304,990912329109119178),(1305,120960977551547),(1306,1135039612953886941),(1307,4722884447410435317786),(1308,20268302378),(1309,1507389),(1310,9003105611336935686322),(1311,12765664862997775466522),(1312,4612208495364770594872),(1313,8412526042313250930856),(1314,12766160267753147719706),(1315,139102986379445),(1316,810742502202245148),(1317,9298244482926741102748),(1318,1360145915297783846),(1319,14429569159),(1320,11745304711),(1321,995415378242396298),(1322,3984978645766476480550),(1323,120960977617083),(1324,8264843959346414444571),(1327,8634116677871190270156),(1328,14698127495),(1329,1080962878159519856),(1330,128108541517992),(1332,247615514018881117781284241414),(1333,2213875027064503189530),(1334,1396146123604959254),(1335,14430101639),(1336,13893189807),(1337,111829881506892948957519927),(1338,9298212975316300472413),(1339,1058466322848465038),(1340,16175136943),(1341,8929070911222122463402),(1342,10335928343),(1343,1139534415212716205),(1344,14698094739),(1345,13208332681418425950255),(1346,108203104115611853010952271),(1347,129207314800782),(1348,1139543212648317098),(1349,1008924522420543584),(1350,16107962574),(1351,8855274888140710928435),(1352,1139534415615557660),(1353,7158129430352400441490),(1354,977398780709625990),(1355,16175136941),(1356,139100301795480),(1357,113262180704314),(1358,1058448728581857422),(1359,932356186829086859),(1360,13651108582383788974135),(1361,11476877451),(1362,102266259734699),(1364,76472970792326687528386754),(1365,15827788350986566361114),(1366,465521976776258930930501771351),(1367,131957033541800),(1368,129207314800838),(1369,986406529451647123),(1370,1139544861244612796),(1371,38689426653311919024693273),(1372,139102986346675),(1373,8892141388229699272872),(1374,5132048863433349210006662137102540),(1376,981904030141407378),(1377,139102986403957),(1378,139100838338653),(1379,990912328639144083),(1380,96768767647783),(1381,1094500066394595482),(1382,139104060407989),(1383,4722830386070548766731),(1384,96218677321870),(1385,1035948325181448397),(1386,8633913992245169840270),(1387,563003285842837578),(1388,11437373171306787553299),(1389,8634112156672665083962),(1390,120409141239986),(1391,8486322025257252274310),(1392,896312544523829383),(1393,108203104088588605979025455),(1395,851239157404917786),(1396,8412728726838417309849),(1397,8634112154473641828406),(1398,12766142253354638237722),(1399,134702725243050),(1400,235850546364486),(1401,76473450488742895968469198),(1402,129207046324394),(1404,91282533493061179851931695),(1405,1053962173465329862),(1406,9335151511563212128460),(1407,12765664863547799822362),(1408,8043618171440365453455),(1409,16980050077),(1410,12618090910408098652182),(1411,12550643854),(1412,133603213615274),(1414,1058459725174530187),(1415,120411087610010),(1416,16617114724944771795730637837180223498),(1417,1932092074401251350),(1418,1843413),(1419,8892389114797782163631),(1420,13893157039),(1421,3514711),(1422,102816283861146),(1423,12550815901),(1424,118757524668551),(1425,111830250518335616813850679),(1426,1558357077675171866),(1427,1026944423521960093),(1428,1843289),(1429,8633913996085943459883),(1430,132503769055401),(1431,1026944423119003801),(1432,1058466322848080019),(1433,1974441),(1435,1139543762471190745),(1436,604185469818179189645885489330),(1437,981886983818403975),(1438,114852675792886373922201692),(1439,139104060407995),(1440,1139531665762771132),(1441,1441853),(1444,1540153),(1448,995394484165582994),(1449,16175161517),(1450,129207784521837),(1452,8929070911221921120426),(1453,106665178685613),(1454,927821796849270897),(1455,33853944816845430664478764),(1456,1035941725963935914),(1457,309519165997517728723721584674),(1458,131953744789672),(1460,221207),(1461,16174768301),(1462,1139543212648267957),(1463,16174129257),(1466,563013732679901244),(1474,8929066404872709161106),(1475,8670987648019868237962),(1476,8929282601297611768013),(1477,1139543212648308937),(1480,11812544665),(1481,12617949337),(1482,38689869442725882091987023),(1485,1135039612953878729),(1486,12147990681),(1487,1094478076094660755),(1490,16617195862012337906097606355501375494),(1491,139103456174248),(1492,139104597278893),(1495,13208337187768711635019),(1498,12349513885),(1503,139100771729578),(1504,1035947225669820618),(1505,1058466323519676623),(1506,896316391606640786),(1507,1139544862251368629),(1508,8670987639222433071242),(1513,9335137998014879834326),(1514,127007486197961),(1519,1094495119531794579),(1520,132506990731433),(1521,123159866687693),(1523,13893157003),(1524,1094477525197996179),(1525,972881435710365849),(1526,1135039612953657449),(1527,1040428282691272873),(1528,851283146125410358),(1530,29058523178),(1533,8855491099955487432747),(1536,960671695881713977011655163933),(1538,3984978658960616013862),(1539,16980025497),(1540,8265109701964690702432),(1541,873796744135131270),(1544,131956429406304),(1545,7158124910807975280774),(1546,13893132463),(1547,1090003616814358729),(1549,12617916585),(1550,21139677222),(1551,1058470171944542378),(1552,111829918476942290041921591),(1553,129206173646957),(1554,129204025663563),(1555,11437499272096421175334),(1558,120410684416142),(1562,963870386017198219),(1564,1139543762470928564),(1565,11585118260682304167978),(1566,981868841540862042),(1567,102814606057614),(1569,15503843463),(1570,9298172442926902378648),(1572,102816753819818),(1575,16108003425),(1579,842269349196808334),(1580,1135026963334570077),(1581,1008891537675518010),(1582,1080944184179867727),(1583,1080983771161567322),(1584,1139542662825058485),(1586,8265123232005697019962),(1588,8486335539904828006570),(1589,1139536065151557826),(1591,14429692051),(1592,138553499172988),(1593,15033983055),(1594,7600842269375960531078),(1595,139104396075177),(1598,12617998475),(1602,247615514129579598823825883142),(1603,9335151511563211866284),(1604,626471413208682846405227020459),(1605,1139542659670909103),(1606,873796744336457862),(1607,71032730812578761746538634),(1608,11208343687),(1610,12550840490),(1611,1058470170803527855),(1614,67707889381477186628796509),(1616,1135030815786868892),(1617,103365838463119),(1619,128656685744225),(1621,247607957310063223079140941863),(1623,96768768532615),(1624,1053944579802652841),(1625,202317723697255),(1629,1139544862318485692),(1633,16913268865),(1635,564568365803622983227350941789),(1636,963870386016690230),(1638,132503836164269),(1639,123159664853081),(1640,7896134288640320413774),(1642,986394982230483078),(1643,139100570378413),(1646,1026944423790395545),(1647,139104395657389),(1649,8634058125027780444298),(1650,113262784815201),(1651,9298167934925336166493),(1653,1103511113872875695),(1654,1085467577835462710),(1655,15101288605),(1656,1026944424528675010),(1658,8634067138824709456076),(1661,981883686357368922),(1662,846776797316358296),(1664,1139543212648358057),(1666,130305752514731),(1671,16175112368),(1672,8892384588107202551974),(1673,12282208403),(1674,4746653365566915461945481910894726),(1675,126457662546022),(1676,1135033558256984169),(1677,114852565058373786857340957),(1678,8707921672960638042284),(1679,13893181575),(1685,1053968764226060393),(1690,846824135148410040490903928854),(1694,8892163909526706585752),(1695,8412566580757278351528),(1697,139104396050605),(1699,139104396075184),(1702,68917073748281861346967709),(1703,1134990677303369817),(1705,9298248983227028275317),(1706,133054732320881),(1708,138552290541681),(1709,124806650757288),(1715,9298086840441269624910),(1718,8855283933277278535848),(1724,127005338452137),(1725,1058472918575866025),(1727,11437499272096421175318),(1728,1008905284121591904),(1729,1035926881885814886),(1734,8634112112688173015079),(1735,11142887389289425362991),(1737,1711436585126035516),(1743,10537345171),(1744,9298122867041077305433),(1745,1914089222441812010),(1746,1058466873409659027),(1751,1085496717511073962),(1755,16174776495),(1759,9298212957725321977899),(1761,16175128745),(1763,1080994214576505000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577747 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45c0678cd504e9 0x16dc30e8237012a 0x25144ad89930fde 0x58c46181af0542) (w 0x90c01f814502ba 0x1f6415982b51226 0x1e6401e88410006 0x164356403d803a)) (q (w 0x207c41883590fde 0xf40ef884508c6 0x1f642b1403d8006 0xc0ef8463103e) (w 0x120c47b8528807f 0x14e448081b1007e 0x1f6441881df0a76 0xf4231881f0006))) (q (q (w 0xa1c1a5403f8456 0x211441886031aaa 0x207c24384c1007e 0x2adc3f7403f88c6) (w 0xf6417e88011632 0x20ec001848919e2 0xb4466e8705007a 0x20c43ec8463103e)) (q (w 0x77c4e141a1807e 0xc24485bf108a 0xfc0d08463103e 0x20c46788584807f) (w 0xf4231881f0fb2 0x13020d0c2d10456 0xf441d837d07b2 0x2c5c59382f28447)))) (q (q (q (w 0x8ac3ec8831022a 0x118c40f88fd0342 0x45600181df007e 0x211408a88ed0005) (w 0x355208ac03f0446 0x3241f983f70cb2 0xa7c11385bf0336 0x77c0eb88c3108a)) (q (w 0x1c1415a85df0562 0x1f644188243049a 0xf4231881f0006 0x26cc08a81a1007e) (w 0x1bf437883c88007 0x21cc010403d8de6 0x134443c86650abe 0xf641d686fb0b7e))) (q (q (w 0x1bf4378863f065a 0x69c3af40218006 0x162c2ce84ef0426 0xe4c35b86c70d2e) (w 0x60c4b785150cca 0x141c2ae85b911f2 0x1b942aa86290e0e 0x123c19686fd0dde)) (q (w 0x84381403f8dfe 0x15ec001848f007e 0x18fc1f883d90dfe 0x15fc38086fd0de2) (w 0xfe2bc80028043 0x861ac803d0041 0x1c0a01ec28b12f9 0x15745ba40218042))))) (q (q (q (q (w 0x1bc428880208193 0x216c37441158dfa 0x66e00e86eb03be 0xabc29e82811429) (w 0x90c2c584cf0336 0x145443486b70d8e 0x842bf86ff07b2 0x8608a87070b72)) (q (w 0x15740cdc57b0005 0x122408a87070042 0x45628384e68043 0x25f44dd840d0bed) (w 0x9a20d0c55d03e2 0x16b2109cc271592 0x199c1408697022a 0x62418686c105da))) (q (q (w 0x10ac216895e822b 0x89e2df87028447 0x3222123cc730f71 0x75c2e48b090ade) (w 0xa541cb81df03b6 0xb1c1618c9684eb 0x76c64585c8850f 0x17042eb42a183be)) (q (w 0xa5415082b2855f 0xa840c789f88543 0x1be213ac01d04ea 0x4f445842a18b82) (w 0xbb614a801d13f2 0xa5400e81ad19f9 0xc6e00e89c8835b 0x33f21a5c13d052a)))) (q (q (q (w 0xa5400e8b3f1b8e 0x16fc4344375826e 0x122445e83d90622 0x90c0db85ad0ab6) (w 0xacc5b5834b08ba 0xa5414c88fb0562 0xb3459088a48533 0x191c2b683fb08d2)) (q (w 0x41c07a82790b5a 0x31f45658419036e 0x258c3bd88fb0566 0xa64176813d052a) (w 0x1e3448686f8820f 0x10a466789bf0bae 0x740318cdf06ea 0x9e40f3829904ea))) (q (q (w 0x276c14a8107035a 0x23a2083c01d020e 0x27c3cb41ad803a 0x7cc0d642998e06) (w 0xdac1f186f683e7 0x34d2176c3c10786 0x2172188c6f9013e 0xd2e40e8299112a)) (q (w 0x744e4827503e5 0x22b20f9c2950562 0x1a74158437586c2 0x41e14a810703e6) (w 0x31ac031809f08f9 0x20a43e8848907b2 0x1e5412685c11036 0x22dc40641f3803a)))))) (q (q (q (q (q (w 0x7ce2e0881b03e6 0x53c17085db046d 0x18c04f8579106e 0x122463587eb07b2) (w 0x9340f9800306b6 0x20a43e8801d0f2a 0x1c020f9c5c11036 0x16e46df81f311ea)) (q (w 0x206c41487d10f5e 0x41a0f9c83f0b82 0x206c41487d118d6 0x16e442143978b82) (w 0x7ce0f983970787 0x7ce0f9852d0ca9 0x6e21cbc1bd0e95 0x7408b8119186a))) (q (q (w 0x150c03a80bc8373 0x1d600e81b91676 0x121c230846515d2 0xd6c63588b70912) (w 0x1eac3cf81bd02c2 0x17221e2c1f30312 0x29ec0ff817714fe 0x41c5df82b10566)) (q (w 0x5f400e83c5052a 0xf262dc87dc878b 0xfee0a0813b0cf5 0x19ec0f189ff0569) (w 0x5f41f68b6b192a 0x1fc2206c487078a 0x2ca4054445d8b72 0xf14206883488c7)))) (q (q (q (w 0x17220f9c1f30312 0xac41598c4902ee 0x26fc5b58cc3052a 0x5de0be81f3072e) (w 0x7ce00e85bf0f2d 0x1c1a1cbc5b91079 0x123c4dc43c58b72 0x15ec2bf84ef0006)) (q (w 0x181407485ad0a0e 0x12b449e41c18382 0x86c4b1870a881b 0x11a60f181e10562) (w 0x7840f1821b0cf5 0x130e2dc879a8983 0x11a623484c10561 0x22bc03dc07b022d))) (q (q (w 0xfb224cc01d0932 0x29fc34e44c188d2 0x41c00e82b11392 0x1304158821b0932) (w 0x11a61598469137e 0xa54103807700f5 0x11a41f6801d00f7 0x1266666867a840f)) (q (w 0x13061038469043a 0x1302261c01d0985 0x19ea260c2071666 0x87426081b303c6) (w 0x11a2103c20708d2 0x1ee103801d00f6 0x223a103c1f113b1 0x244c24c421d8c16))))) (q (q (q (q (w 0x7469e44699722 0xacc15a84690442 0x6f44de88848443 0x8840f081e300f6) (w 0x299451a848688d3 0x13062bd80628933 0x88466181e30931 0x1d8410586c08933)) (q (w 0xf24214869311ae 0x70c302898f090e 0x8840f083fb02ee 0x2e6c23488350786) (w 0x285a264ccc30932 0x27ec10582591476 0xb7434988d708fe 0x132422e8b15090e))) (q (q (w 0x11a441a84991736 0xf241fd867b0786 0x330c11081e303c2 0x1d2234c35b0787) (w 0x11a42448775020e 0x11844a081bd19ba 0x284c1e1846508a2 0xa7c27c4469890e)) (q (w 0x148c29086cd05ba 0x6cc366447f9262 0x6ce2d88539159a 0x55429d849d06e1) (w 0x11fc36684d905d6 0x746e181b30a46 0x123c001437193de 0x1b34283815509de)))) (q (q (q (w 0x6ce0f181e10366 0x141c25d888114a9 0x6cc29d8539099e 0x181430380e90baa) (w 0xdc44dc814f038e 0xf0c4cf86e102ee 0x6ce2348685003a 0x22121b8c5c10f89)) (q (w 0x964366447f852a 0x11f224cc2b1134e 0xa84667809f049a 0x11f600e8063133e) (w 0x269c264c29f0d99 0xa8c26444998932 0x27842ad81c08993 0x15fc4dc814f091e))) (q (q (w 0x267c26486e102ee 0x70600e83c308d2 0x70426ac53f0b09 0x59426644e7803a) (w 0xb7462184d905d6 0x1d4c22a859512c6 0x12740e084e708fa 0x1a140de801d0a7e)) (q (w 0x126426481b306e2 0x197a0b2c3c308d2 0x2ce41b283bf043a 0x1afc04f86cd0ade) (w 0x15ec4dc8063199e 0x267c03d81770af2 0x12641508371003a 0x22120e0c4690786))))))) (q (q (q (q (q (q (w 0xc0b2891512e2 0x6f400e84990382 0xf0c23484c900f6 0x446088888482cb) (w 0x2cb20e0c57b020d 0x78c29c81e30a9e 0x53c2478c04843b 0x6cc10e81648543)) (q (w 0x6ce0f1869482cb 0x181c2ea89770981 0x71c267801d133e 0x26e40a781e30a7a) (w 0x59400e899f17c2 0x81c4cf421d82ee 0x8740014207803a 0xa045f089b9040e))) (q (q (w 0x5dc0d98295122a 0x27544bb41b38786 0x181c2ea857b00c6 0x78c0b28177038e) (w 0x81e00e899f029e 0x81e1038dc31371 0xc15083171371 0x78c0d98507040e)) (q (w 0x744cf86e102ee 0x19cc5c98cce8367 0x1b342b7855906ca 0x18c4bb84cf1a86) (w 0x181c49985d50af6 0x53c15081c70006 0x1ec0bb86791372 0x744cf86e102ca)))) (q (q (q (w 0x71e1e181b30992 0x1c006807918e9 0x9bc0678427084a 0x15e448a800303e2) (w 0xc342bf8753020e 0x236c07484f1060a 0x5dc0de81c30c0a 0x267c3708165067e)) (q (w 0x71e0e383c3003a 0x16c421489b1081d 0x1d4c1868003003a 0x1cfc1b88313021e) (w 0x13240f086cd0dc2 0x22144f08914821f 0x26e424785ad0ab6 0x1b8403d81bd021e))) (q (q (w 0x18144c7801d133e 0xc4c00181770386 0x71c28381e10d9a 0xf0c0d984c902ca) (w 0x43e0e385070a72 0x16c07dc0fb0231 0x7840098009001e 0x11942bd81070566)) (q (w 0x6f42d8831308a2 0xc341b141b392c6 0x71e3408a1b0d22 0xb1414b8cdd0371) (w 0x15bc0aa857b147a 0x1ec0de81c1038e 0x1484291850712c6 0x59419f810f0366))))) (q (q (q (q (w 0x36408a41b38786 0x67c5df879f022b 0x443e887c10e2a 0x5941e1807b037a) (w 0x10a42d18c6b040f 0x151c5c9848700ea 0x1ec44281c7067e 0x12ac2838523037a)) (q (w 0x1d61e18165021e 0x120c31f85711579 0x1d42288925156a 0x148c2908885038e) (w 0x1ec0de84ab0a0e 0x43c0b2833f0786 0x1bc2ba40758366 0xf0c08789b50b5a))) (q (q (w 0x33ea037c1b300ea 0x10a422885a7022a 0x1a0450d8a49090e 0xa5415282a3053e) (w 0x43c0b283c300de 0x81c26e88f680df 0x10a422885a70a9e 0x78c09d8137021e)) (q (w 0x1d61e182a500de 0x1d603a8487021d 0xaca087c4511249 0x1be03781e300ea) (w 0x11ca000c0010c99 0x3642d4407582ee 0x8946b64115937e 0x4fc4c441659312)))) (q (q (q (w 0x29aa0d9c1410276 0x7040b08177022a 0x53c4df8547016e 0x1bc0f985790eb6) (w 0xa0460d82b2838f 0x12ea103c003038e 0xd9c1dd83090ebe 0x104c11b8123057a)) (q (w 0x234c2ea826f0822 0x181430388db131e 0x1d6c330814f111e 0x10a4228824300c6) (w 0x23ec5b2857b0af2 0x7408a81c70506 0x19540f98177037a 0x28144c481a502c2))) (q (q (w 0x48e03789bf0382 0x26fc0918547016d 0x48e103800300de 0x2dc03a811504dd) (w 0x11fc0b081f102ee 0x48c0de807b026e 0x26fc2a3806f03e6 0x894048407580de)) (q (w 0x2044df82b102ca 0xa7c4c4407b8566 0x6f403d40818546 0x1d404081230a7e) (w 0x1be03783ed00de 0xf1203aca0701f5 0x1ee46984c314da 0xf24243833b19e1)))))) (q (q (q (q (q (w 0x27c031857f07da 0x50400e860700f6 0x1ee0e284c3078a 0x23da048c29f0565) (w 0x145c5b68313182e 0x16fc0838703042a 0x4f40de86f10042 0x3ee14f806f0282)) (q (w 0x2db443f8b8b11ed 0x48e03781410a2e 0x2440de866b00f6 0x213c3ea407b80f6) (w 0x24627183c90b7e 0x2c5439f857f07fd 0x130c0a783970912 0x69629981f882ef))) (q (q (w 0x15fc24482fd0459 0xa3c13c41c1899a 0x130c0f381f1106a 0x69c1a98042838f) (w 0x70c39580cf0206 0x17c42fa8453084e 0x186430d87611212 0x8d4205836506d2)) (q (w 0x117404f81c713fa 0x33c422f83d900c6 0x24400e8489162a 0xf14261806f0282) (w 0xc21488330fb6 0x70424684f509ee 0x14642438579034a 0x2442dc824d02ee)))) (q (q (q (w 0xf14037811f028a 0x1ec261814f072e 0x15fc08340438246 0x2dc1f189908247) (w 0x19842148465013e 0x2ad42d7800300c6 0x740b285790afe 0x3ec040813d037a)) (q (w 0x53c3ad812302c2 0x10c1f6807b03e6 0x10c04089c88087 0x172410a407b803a) (w 0x3ee03781bd1ab6 0x1ec07d81e11a8d 0x19ea03dc04300de 0x10c03d83ed16a6))) (q (q (w 0x78c0fc404380de 0x1bc04883ed0086 0x59621488de80f7 0x34040bbc1bd0359) (w 0x696037804300f6 0x189c2fa873b0205 0x15e408a8003124e 0xa040f9812302c2)) (q (w 0x34040d282a5016e 0x40e037804300f6 0x22cc0f9814f11a9 0x40c3ad81f3029e) (w 0xc60e8926834b 0x69404f80630af6 0xa0414a8161022a 0x1d6c0a7801d1392))))) (q (q (q (q (w 0x2a6405b81f30206 0x89c021813900f6 0x1bc021807b18ee 0x6cc47a83ec8087) (w 0x1ee03780910086 0x48c45e83431339 0x1bc0488043037a 0x26f45c9867a816f)) (q (w 0x2094031410396d6 0x189c334841106d6 0x82c4c58003124e 0x2e4c5ce89130502) (w 0x20d426181bd003a 0x62c3b08be10206 0x2dc037809100f6 0x19ec02184870852))) (q (q (w 0xbd405b807b17c2 0x4fc1fd410380f6 0x40c28c8cdd022b 0x10c0378091022a) (w 0x33205bc0b700f6 0xb741d4867b04b2 0x2ccc08a848715d2 0x301c07d40cd917a)) (q (w 0x137c3998a97019a 0x2dc0378091117a 0x10e021807b1666 0xb7419b84bf1171) (w 0x32ec1d38371116a 0x132428b89630b62 0x330c03789bf1a02 0x330c28b873f0086)))) (q (q (q (w 0x1ee02189bf00de 0x33c20d84130ea5 0x34743028973131e 0x7840f1888f081a) (w 0x16c46a38cbb0852 0x145c00e899f037a 0x2a240be807b1372 0x330c4df88b9060a)) (q (w 0x23fa048c06f0086 0x1bc0de8091052a 0x2460218cc3137e 0x1bc6618c77174d) (w 0x2de0488043137e 0x2dc6a383130da5 0x145c03d80911242 0x1bc02189bf1986))) (q (q (w 0x10c6db801e8087 0x322c4c4406f937e 0xacc0ef81d703b6 0xac203dc043003e) (w 0x75c0ed898918c2 0x10c00f82b303be 0x76c03989888123 0x7c15981df03ae)) (q (w 0x16400040b78086 0x11941c180750003 0x24405b8ab50b5e 0x76c4c48c0708f6) (w 0x77c03d806f03ae 0x1be021801f0566 0x2040b9800103a5 0x7c23d806f056a)))))))) (q (q (q (q (q (q (q (w 0x1a8403740018086 0x2944df40018002 0x7c15a80010d9a 0xa5414f82a30086) (w 0x152c001400180de 0x121c6a389be80f7 0x76c04040018002 0x7c000809183be)) (q (w 0x7a000c06f0086 0x24603780430122 0x10c00f8abb0101 0x206037829f0546) (w 0x7c03782951961 0x20415a80010086 0x279452540018122 0xfb40ef822080df))) (q (q (w 0x6021801f0002 0x25a2021c5ab0a75 0x2874340408181e6 0x25946ad8a630a16) (w 0x75c0ed8281051e 0xbc446340918002 0xd64367848700b2 0x2de6ad8a630a16)) (q (w 0x2dc10d8add1889 0x76c0eb80910562 0x2de5f480028123 0xbb2066c3d9077d) (w 0x77c02140fb85be 0x40e695883e8087 0x41b5855d12dd 0x10dc2878978822b)))) (q (q (q (w 0x2b142eb41398002 0x58600083eb10f6 0xa0b9c3810005 0x7fc00141a58afa) (w 0x7062ac80028367 0xa0e1c4970005 0x14fc24e41c7914a 0x7fe2a8800283e7)) (q (w 0x822103c5530005 0x424042098a7e 0x856000858e8417 0x162a10dc0010b21) (w 0x42c6421d8002 0x8961bd80028443 0xe32113c53f0711 0xe14001426f8a7e))) (q (q (w 0xa862ab8002852f 0x1672151c0010b35 0x42cf42eb8002 0xbc629f892085db) (w 0x241217ac53f11dd 0x448643098002 0xc5e00085148627 0x135a19bc00110d1)) (q (w 0x42db43438002 0xda600088f086c7 0x22621b8c0011239 0x4332437b8002) (w 0xe0e00087568703 0x25621c2c0011269 0x14fc05843898002 0xe365ef80028163))))) (q (q (q (q (w 0x2e521cbc53f1711 0x14fc59b43a78002 0xeee29f869a8753 0x2e12073c0e70005) (w 0x14fc1c543c38a7e 0xf162d280028717 0x21d21e4c00112cd 0x2e7c00143ed8002)) (q (w 0xffe000896e87f7 0x30e2205c53f1aa5 0x14fc047440d8a7e 0x1046000872e811f) (w 0x13a220dc00108ad 0x448144278002 0x1156000885a886f 0x24aa19ac0010669))) (q (q (w 0x421044578002 0x117600086228843 0x265222fc00108e1 0x14fc5ac44698002) (w 0x11ce00089ba88e3 0x7b2085c0010215 0x14fc2b941ed8a7e 0x120600086f488fb)) (q (w 0x134a24bc53f0d85 0x43bc44998002 0xc7629f831c893b 0x231225dc00109c9) (w 0x14fc22c44bf8a7e 0x11e6000847888b3 0xa260c00111d5 0x451b44c38f46)))) (q (q (q (w 0x134e29f89c08993 0x2be226bc53f14f5 0x28f400144d98002 0x137e000874689bb) (w 0x192a20ac4150005 0x427944e58002 0x976000825c89cf 0xcf2274c53f0cc5)) (q (w 0x14fc437433d8002 0x80e29f820289e7 0x17da11dc0010475 0x153400144f58002) (w 0x109629f842489ef 0xa086c53f0219 0x4515415582aa 0x143e0008b3c89f3))) (q (q (w 0x18f2288c00110f5 0x2ab228ac0010a7e 0x456745218002 0x14c64f680028a47) (w 0x16ea29dcb090005 0x4275453d8002 0x127e29f849e89d7 0xb922a1c8cf0005)) (q (w 0x421942e58002 0xed600083b48867 0x6822a5c0010b11 0x436d41a18002) (w 0xc4629f83108a9b 0x442000c0010695 0x281400141118a7e 0xd2e1aa881c8007)))))) (q (q (q (q (q (w 0xda21aac053149d 0x5f426f453f91a6 0xdce1b987968a9f 0x4b40ef8bbf0a15) (w 0x3b40788a930256 0x150a2a8c287032e 0x356c49b8d7b05e2 0x25841438b5b094e)) (q (w 0x1aaa2a9c1970aa2 0x142c0ef83790afe 0x65c2a8890f0aa6 0x19c22aac01d06aa) (w 0x27ac3514557862e 0xd5408c804d00b2 0x2aac1bd45598086 0x106423845638876))) (q (q (w 0x15b614a866f003a 0x15b414a8db71915 0x2184067856311c6 0x26dc2aa801712f6) (w 0x3b41aa80f104ee 0xdc22aac19b0ab2 0x141c6c94559931e 0x15be2c189388adb)) (q (w 0x10ec145842704d9 0x66456f442781b2 0x1e1a026c005009a 0x123c6d1419984ba) (w 0xf7c402425d8702 0x6660cc87948ae3 0x1e020bac17902e9 0x5e63d787ad15c6)))) (q (q (q (w 0xaba2b9c429055d 0xc222bac7a718ca 0x964062457983e2 0x15f60f884f88af7) (w 0x137626e855b066d 0x1322230c46117c5 0x27343cd458581b2 0x15ca2c4c3d90e1e)) (q (w 0x1e443ba878d07b2 0x9944be45738f0a 0x10a42b9879b11f2 0x15fc3c9457387b2) (w 0x33ac0be879504ba 0x2cfc17a850715de 0x18dc146458b8802 0x143c0648449088e))) (q (q (w 0x29e43cb40c982da 0x1cc43c787950192 0x326267879b0f06 0x5b6140850705d5) (w 0xa360ef89850a6e 0x35ec0f38bf104f1 0x142c24682f10a8a 0x133c0648197051a)) (q (w 0x1adc363892f043a 0x23e418b83690486 0xf642c5879b0aba 0xaba064c5730e1e) (w 0x15cc243428d87b2 0x1c3c1ec89cc888f 0x1474292847e8893 0x221451783728a1f))))) (q (q (q (q (w 0x87c283850f027a 0x100459f855b05ea 0x1e44224879b052a 0x1cb217ac3d90f0a) (w 0xbd43c643738776 0x3242bf8793088e 0xb4420140c98ae6 0xc543af8bae85eb)) (q (w 0x13b40c681850ac2 0x1e4c575825d00da 0xda449785d50e62 0xb2432883810d2e) (w 0x1e0c3c7895f0bda 0x1b61d6857f09c6 0x1e545178ab10ee1 0x1e143c882fd00da))) (q (q (w 0x28bc3b8406d8f16 0x9763c287911786 0x2bf42768dc315d5 0xc144cc825d0f2a) (w 0x16bc5d48aa9053e 0x1b416e83a306ee 0x1e2c1d4850705ea 0x10a42188443087e)) (q (w 0x273415786970f36 0xf643c287910702 0x1e3405f80c90f02 0xf2036c70f088e) (w 0x1164396425d888a 0x1e6c10584310f16 0xfbc18b867104ba 0x111c3c6806d0dd6)))) (q (q (q (w 0x1e143c880c90f02 0x602036c70f07b2 0x2cac575801f03be 0xc1468284f109da) (w 0x2c2064c5070f2a 0xe0434b80c91462 0x2f4c1d4806d020e 0x11ec03683610f2e)) (q (w 0x1c3c218878b0852 0x1cec2c240b1851a 0x1c3c3c581070f02 0x2c43c6806d00c6) (w 0x1b6058878d116e 0x1b1c15882810d31 0x1e6c47c83170486 0x1622058c3d900da))) (q (q (w 0x2c43c6406d80da 0x1e44597406d80da 0x14bc3cb40b18f0a 0xa7417582b519da) (w 0x1b1c10e82b10502 0x23e418b82430d6e 0x32603683d90aba 0x3240c0c5470f35)) (q (w 0x24cc1b4428d80da 0x2b0c19b42eb8152 0xf6415282b10486 0xbac14983fa85eb) (w 0x15408b8953012a 0xbf619f8b0701c6 0xee40fb80dd0821 0xbc04485e30c1a))))))) (q (q (q (q (q (q (w 0x1cc419b80c30ad2 0xbe18b85ef0f06 0x1e5c2e2852f0a95 0x90c15a8bb519da) (w 0x3f43c18731005e 0xc5c36386b70d3e 0x17a404480c2805f 0xa24158812f0486)) (q (w 0xdb40178281050a 0xbac01883bf06ce 0x17bc07e87310f1e 0xbe1bd8b1b062e) (w 0x25408b89f70e9d 0x332403186eb005e 0x18c17e87810302 0x33bc3c5402f9992))) (q (q (w 0x21b4243402f805e 0x1e143c8802f0063 0x19cc6428344805f 0xdec04e86491636) (w 0x353403182e109ca 0x1e143c887310f1e 0x121c3c583d90dd6 0x1e1c146803f0f26)) (q (w 0x1222017ccef005e 0xbc244409d851a 0x33c239402f8162 0x37643983808163) (w 0xd8a0c0c4b10ae9 0x296440241f797ea 0xbf65c38c60850b 0x360218ac0b51811)))) (q (q (q (w 0x2fb410e429f853e 0x215c2c983d90aba 0x1a3c1a1433786d2 0xdde146870c86db) (w 0x18c173c36b05cd 0x1014257878714be 0x11042ae836c8747 0xd0a1ddc7830f1e)) (q (w 0xd0e1cc83930d16 0x112c4af86110745 0xccc2bf80630686 0xabc1b488571266) (w 0x12bc1ec8593145e 0x1e443c287830f1e 0xa343c6806d01fa 0x215c1dd43438a5a))) (q (q (w 0xd0c3cd82af06d2 0x1e3425783d90a5a 0xddc3cb4343851a 0xbd403643438686) (w 0x1ad43cd82af0852 0xf643c5828d0f1a 0xe641c983fe85eb 0x28b457583370896)) (q (w 0xd5c3cb87870686 0x1e143c1878f06c2 0x101403680fd0f22 0x1e34157833305ea) (w 0x1e3207ec3d9051a 0x1b4233828d06e6 0x326064879b01fa 0x49c4718563002d))))) (q (q (q (q (w 0x30fc285886112f6 0x15741c240fd819e 0xa3612688f8824f 0xbd604f82eb1026) (w 0x157447c822f09e9 0x1bdc383836b05d6 0x27c6bf43378dd6 0xdce49783688687)) (q (w 0x1f8a109c1f10425 0x82c188437799a2 0x26da1c2cb1b0cee 0x25ec51f8017061a) (w 0xe8e2ac80cf01da 0x9da1ddc0f112d1 0xeec1f7cc4312aa 0x111e1ac8a628807))) (q (q (w 0x24454644498d9e 0x18c1dd83a314a2 0x464071801d03be 0x24401485508123) (w 0x41c20181190236 0x74c0b182da8123 0x3f408c43a3803a 0x74c0b181f30746)) (q (w 0x24402183bb153a 0x370c69f4091820e 0x3f60ef8d0f1b6e 0x24cc51380fb0aed) (w 0xda404a80bd02f6 0x9cc5c88117056a 0x18c6bd815d17de 0x100c2248053003a)))) (q (q (q (w 0x112207dc28f01fa 0x100c14780fb03b6 0xac207dc09101fa 0x328c07ec01d09ae) (w 0x13d2048c09101f6 0x24400f40fb86d6 0x3bc07988e682c7 0xe8e21d8afe82f7)) (q (w 0x11cc264859909e9 0x1eaa201c1f106d6 0x24c2224c585020e 0x1f24041445188a2) (w 0x114c390803d0f56 0x20e214897d0502 0x14844ab82630f55 0x20c404836b0992))) (q (q (w 0x25f41b48281125e 0x4fc09d89650816 0x20b2041c4290282 0x90c1be82638c52) (w 0x360c25582d50562 0x2ca40a0813b027e 0x114e041803f0502 0x116625582d50c51)) (q (w 0x1164416824b16c5 0xfc6c187c70e9a 0x1e440a0813b027e 0x364c1b485d5034a) (w 0x10a417685670ad2 0x259422983711296 0x20c0a0813b027e 0x98c5a489f48107)))))) (q (q (q (q (q (w 0x25f41b4828110ae 0x15fc0cd8d830816 0x12ac16a80830ff2 0x50409f813b12ca) (w 0x1eaa041c4870852 0x1b0406c824b8b92 0x4ec0a08371131e 0x10a416a8a91027e)) (q (w 0x20c22888091262 0x224c34442639052 0x5042bf8d83091e 0x175416c813f0276) (w 0x1f9c509882d06d2 0x20c228882904c6 0x98c224895c84c7 0x2a4409f813b0282))) (q (q (w 0x2024498842905aa 0x92a131c08308a2 0x13fc182817d0dae 0x129c0a08263055a) (w 0xb54548813f0276 0x12ac25685ad0502 0x114440489310852 0x79c0e0413b8106)) (q (w 0x1a3406c83650822 0xdc44c781070f56 0x10a4404813b0336 0x24c454884510502) (w 0xb5425380830b5a 0x313a041c4ab095a 0x20e04188171426 0x84a09dc17d08f1)))) (q (q (q (w 0xdea09fc2430502 0x115400f41419626 0x121c3498ac08427 0xb1405e88bd0912) (w 0x1222125c08300f2 0x92e3fb824b078e 0xe74113c2270349 0x92c05d80790906)) (q (w 0x98c1cd822684c7 0x2ee12580bb00f2 0xe1c169803f0bb1 0x2540a0422784de) (w 0x1fdc05e424b86ca 0xe1a131c01d00f2 0x98a169c2d70632 0x32cc327426387a6))) (q (q (w 0x238c32d8a890d4a 0x18ec12b8ad7077e 0x4b427f803f0a0e 0x4a40998131026a) (w 0xc8c61e826f11ca 0xd941628095063e 0x2ac18280bb00f2 0x7413180af00c6)) (q (w 0xb4c113832a8177 0x98c05d8079015e 0x244445188e6844f 0x182c0948277003e) (w 0xb14605801706c6 0x2ac11383210176 0x255a05dc26300f2 0xb7c125422783e2))))) (q (q (q (q (w 0x92e00e83d100c6 0xd22131c18908f1 0x219a05dc0bb0496 0x53c1f6424b86ea) (w 0x9be49c863b002e 0x1e32169c25b11a1 0xb5619b82f50bd6 0x23d216bc08305b9)) (q (w 0x20c32c42d98106 0xc660418ae885bb 0x3a009c0830025 0x20c004400f8106) (w 0xcde0418a2e8013 0x180a1c3c0831359 0x20c521439b8106 0xf1e0418cc6873b))) (q (q (w 0x1aa21e8c08319b9 0x20c34943d38106 0x50e041814287db 0x2cba224c0830ef5) (w 0x20c36444518106 0x11660418cf088a7 0x80a20cc0830831 0x20c4e842038106)) (q (w 0x120e04185e088cf 0x124a0c8c0830321 0x20c0c544938106 0x74604181d08317) (w 0x28b2253c0830f11 0x20c63544ab8106 0xc60418030895b 0x77c041c54d003d)))) (q (q (q (w 0x300226bc7a71036 0x34443283b90506 0x5342be81f101aa 0x1d24433803f028e) (w 0x743c688150f86 0x27c53640d1803e 0x206c0688a4c8507 0x3461b1860b003e)) (q (w 0x244c15a89e51b01 0x346068871d134a 0x244c15a8cb10739 0x14e2285c9a509e3) (w 0x34465882b30376 0x135c15a84d70f4e 0x8dc04a811a81a3 0xda44698ad5028a))) (q (q (w 0x14f20ddc01d0f1a 0x316c40289c70b0e 0x97c13a80e301ea 0x245c40e44d7819e) (w 0x6ee26b80d10376 0x6ec46380d11821 0x135c021834a89af 0x6ee0dd88c70fc6)) (q (w 0xad415881db053d 0xa7e0dd824319ae 0x90c15882810a95 0xc5c34f86c70697) (w 0xa7c410881d073e 0x10c06841bb8376 0xafc4e241bb8376 0x24bc01f829f857a))))))))) (q (q (q (q (q (q (q (q (w 0x15741ff439f86d2 0x1f6a1ffc2bd057e 0x139a1cfc123073e 0xafc15d801f0312) (w 0x27743b141898f3a 0x77c271837101d2 0xdea0c4c39f0312 0xaec15c839f95e2)) (q (w 0xaf415f8aa089af 0x135e26b87b689cf 0xfc1b9c37309cd 0xcdc23083a889cf) (w 0x173414f87db0a2e 0xae41ec83bd0cae 0xcde3dd82bd056e 0xea627381230f39))) (q (q (w 0x10a40c5840f0f7d 0xef41ef87c3090a 0x1ac43778b1b0cd2 0xea43ed829f024e) (w 0xae42bf87bb066e 0x1f3c15e82b70576 0x18aa093c03f0312 0x1644aa811b0fee)) (q (w 0x135c093822b009a 0xafc06e84bc8313 0x6243b3814f0572 0x9520c4c1270f96) (w 0x2dbc27642558486 0xe042ea8697096e 0x1f3c15f82b906d2 0xaec09387cb0312)))) (q (q (q (w 0xfc34487ca824f 0x62606e82bf0572 0x1f2c06ec0dd0d11 0x1f4c15f82b90246) (w 0x6243e9429f824e 0xa7c3ed83ff024e 0x6241b9879c8313 0xafc15c80dc8313)) (q (w 0x3763e581270fa6 0x37606e8189007d 0x1e0a093c1dd03a5 0x33d206ec0dd003a) (w 0x574093418988da 0x57655c8208824f 0x5c462b89610285 0x2e450041dd832e))) (q (q (w 0xade1f582ae853f 0x5a20d7c1af07a5 0x10ac32e4137826e 0x317a0b4c0dd085a) (w 0xbca15cc2af0862 0xaee0ef801d19de 0xaf62ad83650381 0x86a15fc8e116d9)) (q (w 0x29a420d433789a2 0x26843a8437387ba 0x6421d4c11f024a 0x3745884191857e) (w 0xef62ab845c857f 0x1fb4272803f1071 0xf741d984dc87bb 0x1c0c1f1829701de))))) (q (q (q (q (w 0x1c0c12687ff1502 0x45c04a80a700ee 0xece3cb80ef0336 0xeca1eec4c5055d) (w 0x253400f43b3834a 0x103e077871e87ff 0x28e220dc28112f9 0x2632215c3811212)) (q (w 0x272c1c0442d80f2 0x12f600e879688c3 0x2b1c140842912f9 0x25cc42383b3085a) (w 0x103e077840f04f6 0x298a216c1bd1471 0x1ffa26bc25b04b2 0x2a043818a290626))) (q (q (w 0x1ec400e879703e2 0xb621d9c3b3081e 0x121c40e440f802a 0x37c1d98429112a) (w 0x54c25944dd92d6 0x20e44af8c850bf6 0xc3c18382bf007e 0x19a443984130d82)) (q (w 0x13041bd838106ce 0x1fb446587ff0b0a 0x203c415875900ba 0x3e43d88071019e) (w 0x37c39383b3000e 0x137400e879712d6 0x308c24e44b381ba 0x5f45fd86c7060a)))) (q (q (q (w 0x203c21083170792 0x1ec414583b3019e 0x255416c8847003e 0x1c07c80150966) (w 0x13744b580df0e4e 0x115c13382ae8967 0x7c1e484790982 0xcfc41588bf00b2)) (q (w 0x1ec4067880f1072 0x1c9c1d9800701f2 0x37c259881d09ba 0x1e5c3ff896b0afe) (w 0xf7440e4267803a 0x12cc26e8267075a 0xeb426282b884cf 0x135a15cc81d0e4e))) (q (q (w 0xac41598501036e 0x8cc3608305107e 0x137c334828102fa 0x1ffc0cd837b08e6) (w 0x1ec4067880f0572 0x1c9c1d9800701f2 0x743cb896b01be 0x1fb4259881d09ba)) (q (w 0x225410540df84ce 0x1a1c00e8000836f 0x606f83b30ffe 0x10a458d80cd0915) (w 0xdac6bf86010c36 0x3363cb80d9049a 0x15fc456824d184d 0x187406f8703003e)))))) (q (q (q (q (q (w 0x2b7a133c79706c6 0x16428d80cf0a9e 0x1c3cb8267129a 0x7a133c19b0b06) (w 0xd8c305889d12aa 0xf762c082b9897a 0xae401f80cd0001 0x99c3ff87270532)) (q (w 0x1c0c1ee83b3101e 0x8da000ca0d01be 0x1e5c415823500c2 0x3741b1861d0c16) (w 0x1c0c4aa801f049a 0x404a80b30f2e 0xfc357400181be 0xdec58d80a90782))) (q (q (w 0xa641f18061901e 0x37c3818c6f0ffe 0x2ce11580010766 0x2ce0598d130f2d) (w 0x211c15882fd1391 0x137c1c4828102fa 0x19a40cd849b08e6 0xd8c1bd86c70bba)) (q (w 0x406f800d062e 0x203c059872701b2 0x33600e87970766 0x1ffc14c8b2900c1) (w 0xecc00080df019a 0x21541574001803a 0x2cc000881d112a 0x6da000c0df0766)))) (q (q (q (w 0xc5c3388c6f10aa 0x1861d9881d01be 0xabc423829b1129 0x203c10080b38d6a) (w 0x207400087b10766 0x33606f80610d0e 0xa6417581c70165 0x1843ff8687019a)) (q (w 0x3400a8007103a 0x1ec406f83b3101e 0x53c14140618002 0x20e423c801e8167) (w 0x70401f8b390aa6 0x5f414082ed0ab6 0x5400380b707f6 0x1e44f5801d0f2e))) (q (q (w 0x3b44b98847022e 0x2c6c23180010f62 0x10ec18b837b0d8e 0x27ac04a88470ffe) (w 0xecc407811712e6 0x18400087b101da 0x540038c8d0e4e 0x43d880ed001a)) (q (w 0x241c03b8b1c80c3 0x43d880ed00c2 0x18606e86c48003 0x174203cc0dd0b9d) (w 0x37422540cd81ba 0x6de06e82c881bf 0x257a100c0dd0c6d 0x3741dc423581ba))))) (q (q (q (q (w 0xa6606e877e84cf 0x2d7a14dc0dd0ebd 0x37422042b981ba 0xbb606e8caa8593) (w 0xcd217ec0dd0c71 0x37406d433581ba 0x42e06e810a81b7 0x17f20dac0dd0369)) (q (w 0x37421a43b981ba 0xb9606e82e487bb 0xc2206ec0dd0445 0x7467641e783ce) (w 0xfee00e83c28447 0xb6a043c01d010d 0xb40ee42db803a 0x44614a8110805b))) (q (q (w 0x242188c3110fe9 0x7417940918aaa 0xe161d6838485e7 0x24621d6c4551031) (w 0x170c09685c31b4a 0x5cc211441f883e 0x146417d819c82e7 0xdec2a08806833b)) (q (w 0x93404f85110612 0x10d6485838085f7 0xd6134803504d5 0x9ae14481ab1b25) (w 0x2c7c14984a704f9 0x934379428981c6 0x1106489839c8527 0x112e15a89131a79)))) (q (q (q (w 0x107a133c2670b95 0x112a20fca23063e 0x324413b444b83be 0x118e43184cc88af) (w 0x8e453e80cf09bd 0x7c40be81450a7e 0x74c29984fc8917 0xb2c23184cd13c6)) (q (w 0x4b424582c30582 0x239c49c803f0252 0xa040b586f083a7 0x9546bf8a41013e) (w 0x238c156855d0a7e 0x141c26788b909b6 0x5ae09682c309fa 0x7c41898b910de1))) (q (q (w 0x95647382cb09c2 0x133412a816b1a21 0x4b40e981cd0392 0x8ac09488e70582) (w 0x68e5e481a282d7 0x5ac0e6c57f0e89 0x4a4161812d0346 0x5ac2c0878482d7)) (q (w 0x48c0b5c03f0252 0xb1446c816a8347 0x1f420b5c1290586 0x252c25d82a316aa) (w 0x72c15a41d38586 0x90c04a84cd0236 0x87410a80a9099e 0x1cec0e986b90cae))))))) (q (q (q (q (q (q (w 0x1574160812d07b2 0x12242bf88c906d6 0xdc20e5c8e311ba 0x72c472842f03a6) (w 0x15fc464836b0aba 0xfc47188dd025a 0x68c2c0812902d6 0x68e0be842a82d7)) (q (w 0x29a20e5c9410251 0x66c46441d387b6 0x10841458652842b 0x238c34180cf01ca) (w 0x2364473817d021e 0x87609482c3058a 0x137c0cd845d1191 0xdec33b801d1272))) (q (q (w 0x1a0c49280cf0852 0x2364473821d11ca 0x4a416182c502fa 0x8ae1ab81ca843b) (w 0x7f212ac2e1073d 0x95410a41fd8146 0xa1c00b830d123e 0xe0434b88dd02fa)) (q (w 0x72c09481a3043a 0x10620b5c16b0c76 0x2c0c1528465148e 0x7245a184208397) (w 0x239c329807501b2 0x68c10e88dd02d6 0xa04651407582fa 0x7c406782690232)))) (q (q (q (w 0x7020e4c17d09be 0x1d40e581c90452 0xb3c162812d010e 0x24e447383630bba) (w 0x8ac3e2816b003a 0x11d203ac1290346 0x1e5a0b5c7030d5e 0x5403a41c1951e)) (q (w 0x11cc13283088397 0x291c54c421583e2 0x1be2132cb030457 0x27dc47240218042) (w 0x9a66378951062a 0x2992143c28d0f69 0x120c1cd81e31106 0x122424381f907e2))) (q (q (w 0xa8e126837c851b 0xa960d6867505e5 0xab64be843b047d 0xc5619f89410519) (w 0x8fe395823f0e4d 0x312097c2c9025d 0x1c6038801304b6 0x106212dc9f30389)) (q (w 0x145c3438189f6 0xe7e000864e8737 0xed61da899b06d1 0x1a02097c569025d) (w 0xfc61698c07134e 0x29d454085c3002d 0x1fac41f83b707e2 0x10ae157835706c2))))) (q (q (q (q (w 0x244c1598ccd0d01 0x2fac158446385a6 0x118c0f0868104b2 0x222421583d905a6) (w 0x9344ea849884b3 0x964380801d0f2a 0xd8441f81df107e 0x10ae12c870107d6)) (q (w 0xfac54c86b51085 0x118e39282590e02 0x15740b980e70179 0x1adc10583e70852) (w 0x2a6442183170ce2 0x20340728a61022e 0xfac00e879508c6 0x5ce39282590e02))) (q (q (w 0x22418480690841 0x4bc2cc85e702fe 0xe640b780df036e 0x82c1f3821b0666) (w 0x17bc33886b70186 0x101418b83eb049a 0x10ac00f88270eaa 0x743ca82590e02)) (q (w 0x5a2034c173041a 0x289410583e70af2 0x203418b86710d6e 0x1e54126882700d2) (w 0x96438083eb003a 0x217a034c173041a 0x210c53a85310aba 0x1e54126844901c6)))) (q (q (q (w 0x96438083eb003a 0x37e3d781730e4a 0x1ebc06f81e701d5 0x964380824d00d2) (w 0x1a6392801d0f2a 0x38400b8a6f194d 0x27c3fe8c6f022e 0x1e543928069012a)) (q (w 0x1a612c8701003a 0xa0406a818704d9 0x33420081610f5e 0x10a417e884311b6) (w 0xabc4e683710ab6 0x7c41387550a22 0x26c03483eb0856 0x1c0400e8795012e))) (q (q (w 0x844184409784b2 0x93410086b30ad6 0x1e5412c8701012e 0x110c21f8827003a) (w 0xfac2888069088a 0x743ca82590e02 0x96438083eb055e 0x96415b87008137)) (q (w 0x3fc080892681ab 0x18542f888db0186 0x58206fcd7f0c36 0x210c06f87af052a) (w 0x25c04d80d5088a 0x1c0412683eb00d2 0x1a600e879504b2 0x7a04bc18f003d)))))) (q (q (q (q (q (w 0x5c400f409b98ae 0x37e0ee801e81ab 0x10a421882650dc5 0xb9c30880dc81c3) (w 0x3761bd82af1636 0x10f44a383fd0469 0xda415789330666 0x3fe4e382ae81d7)) (q (w 0x40600e81d7026d 0x2c2097cc97003d 0x70408640b18502 0x6fa086c3710b9a) (w 0x1dba090c121023e 0x33433f4137803a 0xce457d40cd892a 0x1e9c2588a2482c3))) (q (q (w 0x5c62bf84b082d3 0xdb202ec05d114d 0x2f541f641738592 0x11743d3418f883e) (w 0x6fe22e81cc836f 0xcd20e0c53d1009 0x77621786b507ca 0x1ea43da87a50aba)) (q (w 0x7720f3c3170d8e 0x13ba0eec3170d8e 0x1bfa0c2c1850a1a 0x364a100c72308a2) (w 0x1c5a106c413184a 0x317a108c7eb084e 0x6ec00f421b944a 0x8d600e86d48377)))) (q (q (q (w 0x204a12cc3f907d9 0x84215bc5450aba 0x8464a5898f11b6 0xb263d2817105d5) (w 0x206a17ec2fb0dd9 0x2b8456f430980d2 0x177c6c14333869e 0xdb65ce83a50673)) (q (w 0x3321ccc5df0d9d 0x136400f40cd824a 0xa4c1d58336824b 0x84a149c7ed0fd2) (w 0x1e8219bc01d0896 0xe963d687a510fa 0xeae2448ad30955 0xf960a782830dd9))) (q (q (w 0x121c11683011469 0x62c18a8489116e 0xbce0ef82f28603 0x1eb43d882a30dd9) (w 0x1f8410887f08547 0x124c1a38bc08423 0xc54244848702c2 0x28c1e68a7282c3)) (q (w 0x137a18ac4af039a 0x2840e643cd830e 0xb243a24315862a 0x6fa164c03f0afe) (w 0x9da0dfc37b0cee 0x255444f8bc50156 0xbbe19f801f05de 0xfae0778b31022d))))) (q (q (q (q (w 0x27dc02a8bc514ed 0x144c1f5812d076e 0x7418f82ef037a 0x2b52177c5c3080a) (w 0x231c02c895508ae 0x228c0b884d887d7 0x2ec2118429055e 0xd8c305801d022e)) (q (w 0xbbc1f5801f0612 0x1fdc4fb43f98b86 0xfe4067857d02f6 0xbbc1f5801f0612) (w 0x228c3d3417b8b86 0xc241b1860b02f6 0x170c17783eb003e 0x7401f84d882f7))) (q (q (w 0x170c17783eb003e 0x5ee1b1860b02f6 0xa0408b83af0561 0x7c42be806b019e) (w 0x1d453784d480d7 0x7416489d3009a 0x2a7a164c09500b2 0x1402280470996)) (q (w 0x25410a82c907d6 0x1644aa80cf0236 0x226a002c01d118e 0x372023c2f10eca) (w 0x12bc2bf87450962 0x11e3d487a5008e 0x309c1218b0313cd 0x31bc39142c9829e)))) (q (q (q (w 0x224411982c90c76 0x29bc57a83050646 0x7423e84d5154a 0x19a41788765003e) (w 0x8ce1b1861d06f6 0x1fec4078b6d19f5 0xb260df83610852 0x11f416483df01b9)) (q (w 0x12bc2bf8745093e 0x24bc19f80470466 0x7a023c00506d2 0x6d440e4233875a) (w 0x123424887650cfa 0x1d145398c210abe 0x201411984af0afe 0x24bc02388150f4e))) (q (q (w 0x11e271800506d2 0xd840dac55d03b9 0x138c3d487a50f6a 0x1bdc082811683bb) (w 0x1c6c1f38243012a 0x9742ae8c270472 0x7c400e881313e6 0xac40588116820b)) (q (w 0x309c11c8243012a 0x14b40da423383e2 0x1adc00e810506ea 0x53c411883d062e) (w 0x7741b1861d0466 0x2372082c4e3003e 0x254437b83b71b3e 0x157462c83e703bb)))))))) (q (q (q (q (q (q (w 0xc5c35b8813037e 0x1d1405680dc8473 0xcfc217857f1066 0x41411c81bf095e) (w 0x4160bd8047000a 0x100c53980db0c61 0x53438e82690e8a 0x20841198389029e)) (q (w 0x4143d38749100a 0xdec33484e3008e 0x1b1c1b185dd0c3a 0x7c1b4892f062e) (w 0x712023c17b000a 0x5e43d68a83096a 0x1754305801d15b6 0x177400f806b06d2))) (q (q (w 0x732082c3630c3a 0x1e9c3d4833f01ba 0x4140b884af0f4a 0x1400f830900d6) (w 0x11c1b1861d0bba 0x2884609400582f6 0x1644aa804d0236 0xfc082c01d008f)) (q (w 0xa9c26b8b0282e3 0x42c21480e1112a 0xf7c22e80b3086e 0xd8c30e837b0cee) (w 0x21c42c983170d6e 0x16b2070c03f1122 0x1d9428b807b174e 0x1d14070807b9666)))) (q (q (q (w 0xed2070c01f0336 0x2144659888f0352 0x1a7c1b1860b103a 0x1d2440a801f062e) (w 0xb4c6c0410b9032 0x1be4603810b134e 0x38440c88670166 0x187400e8171003e)) (q (w 0xfc271817b06c6 0x386002819b0e8a 0x42e3d281690f69 0x117405981dd18b1) (w 0xedc47141699016 0x316438389511b3e 0xf7c22e80b30d6a 0xd8c30e837b0cee))) (q (q (w 0x5c435a883c82e3 0x11c00f816907be 0x18741bd8677003a 0x367c472404786c6) (w 0xa6a0b4c3b712a2 0xcc41da836703d2 0x1304135849d0d96 0x271c38e82850826)) (q (w 0x219c05986f902d2 0x208440c8105003e 0x11c40a8749100a 0x66c3a280e10216) (w 0x19a400e84e3007e 0x177430e837b0cee 0x5ec18b86c706c6 0x222c1f54047800a))))) (q (q (q (q (w 0x182c00e8125118e 0xfc02380e186c6 0x1141f54005800a 0x9da023c8c716c2) (w 0xe72082c955009a 0x77c15a8913014a 0x132c58640a5897e 0x231c1f78391008a)) (q (w 0xe441558276808b 0x32bc08d410b92aa 0x7402c810503be 0x9b40be820c82d3) (w 0x202c3d68a0306be 0x10e4093844082e3 0x363a093c05903be 0x7c00e83630c16))) (q (q (w 0xbbc3c085c307d6 0x25419e417b803a 0x24e4077c0ef022e 0x15fc3a289491886) (w 0x143c685c302f6 0x252406e417b803a 0x1e3c19f857f0e8a 0x376257801d0f1a)) (q (w 0xbc43b281b50f35 0x138c296878b0f1e 0x88c6a341a9803a 0x1ad4214879b16da) (w 0xdec4a4867708ba 0x5a40d4819b0616 0x7409b878b0f1a 0xc240238082826f)))) (q (q (q (w 0x5ec00e8781026e 0x3743c54083800a 0x140bd801d0106 0x1c0a002c083007e) (w 0x20e1d9864f14a2 0x54206ec0051519 0x8ca09bca2906aa 0x18ec4738169829e)) (q (w 0x2964d380a482f7 0x31a41548a6100e9 0x77c15a89130566 0x6a600e88770202) (w 0x1074013c02707ad 0x8ec08b811b07b2 0x2f240bd8a610172 0x187451481a9003e))) (q (q (w 0x6fe17880a506c6 0xbc40df80f30431 0x8cc1ab86e6837f 0x740df84d483bb) (w 0x6a451484d4837f 0x18741198867003e 0x2940df87a706c6 0xbc4002801d01ba)) (q (w 0x6fe1788b868353 0x8361c0813d1549 0x6fa10cc9290431 0x27cc11941bf841a) (w 0xd8c30e801d0f4a 0x1341aa88e48447 0x4fc0f34239803a 0x138c0ef82b50566)))))) (q (q (q (q (q (w 0x187417881910a5a 0xd7a09fc3630bba 0x8640df4243829e 0x7a12ec2f1027e) (w 0x1c744338c6f0472 0x18742ee83890466 0xdec1b186c70cd2 0x1e9c4028821062e)) (q (w 0xbc40c8801d04ba 0x28c05081d28473 0x1ed41d286b515ae 0x225c1bd8b1b0f42) (w 0x7741b4892f06d6 0x24bc00f849f0446 0xd8c1b4813f0c3a 0x64411c8745003a))) (q (q (w 0x2da40a0413f85e2 0x20841b582e10806 0x1e9c40288190fc6 0x64411c8745027e) (w 0xbc400281a901ba 0x356c0398cba827f 0x269c68080a5174e 0x12c42ae817280e7)) (q (w 0x1d143d487b5036e 0xc5c35b837b0cee 0xde430f82b2814b 0xd444ab414183be) (w 0x10a407788e30076 0xdec33b83df055e 0x117a01dc369125e 0xc9421240ef94c2)))) (q (q (q (w 0xea079c00d01e6 0x29433b81f101de 0x3cc3a2852d06f6 0x1cc2bf84af000a) (w 0xd201dc13f01ba 0x298403c871d0516 0x1244472867d0032 0x1be41b785451502)) (q (w 0xc4c27a85dd125e 0x15743a4836306d2 0x20843d380f303e2 0x15fc3a280730076) (w 0x4fc25784e301ba 0x8641068b868077 0xf7c10d845a814b 0x732079c45d0a6a))) (q (q (w 0x5ce0f8855d01f6 0x6460f88a73056d 0x2920d4c219170d 0x64424680a58282) (w 0x8cc0a2857f0e8a 0x18742ee892f03e2 0x138c1b1836903ce 0xec00280730a5a)) (q (w 0x20820a0c13f01ba 0x5043d3880502e6 0x4fc01d80dd00e6 0x27a405884d28077) (w 0x2c60408945190e 0x6142b2818d04cd 0xdbc05887f110d6 0x7c2a285490ab6))))) (q (q (q (w 0x123c0a5815309e6 0x1cf40f8806b0466 0x18743d087e90fca 0xda449783630bba) (w 0x2c63a2837101d2 0x7c09fc1df09e1 0x77c63482b48283 0x6bc159414b803a)) (q (w 0x54e0ef814b1226 0x34420c2ca9b01a1 0x8cc00f814503be 0x18742ee818500d6) (w 0x140c2c30906c6 0xe6201dc0dd0076 0x301c19c418d980e 0x1ee476807a835f))) (q (w 0x359c12480e7136d 0x1c1a0dbc45d0852 0xf7c169843701d6 0x1adc202803f02a6) (w 0xeb862e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16107331696),(1,1139542662825025650),(2,123159195435194),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,1053922586415644778),(14,183),(15,1425454),(16,118207701319704),(19,7969961829221199372423),(20,1058448728514551943),(22,71031734548770147531833422),(23,123707273224246),(24,123709488119965),(25,113812943519879),(26,1414163272303001611),(27,12175328513094859710491),(29,1008912981642076215),(30,563013181514407965),(31,1892466),(33,16174768303),(34,1058472919918100655),(35,8634112168222302585007),(38,1058472368484507787),(40,8486434621845811880075),(46,363988829625352855464335212584),(47,6369256027706776000641441565368346),(48,1824012830639841356),(49,14362787926),(50,12215246902),(51,129206173704365),(52,15704342625),(53,94912114339046875116003375),(54,977381185167450166),(55,9298244482926204231836),(56,6641602570893766344851),(57,9335137998015349342323),(58,94018043199622),(60,1823976541990764550),(61,1139543212647989362),(63,1053958323832209555),(64,14698274955),(65,8855423539915508285464),(66,126034796605192810220724249),(67,12483715218),(70,12147990675),(71,76473413581726354863652979),(72,1040434330005241971),(75,102815948431406),(76,12322906983029065572431),(77,842268248410013742),(78,123707272880182),(82,52177087477172558880691814080847503410),(84,12618090910408166268950),(86,1135030265761988697),(88,39881586526911833881514015707781251127),(89,11437445244293988343833),(91,842266599142613106),(93,14161666199),(99,8302007709655259881622),(100,119309226369078),(102,4206335084793312657414),(104,1085496168090648672),(106,1058448728111824942),(109,14942272559708702466054),(110,131956429308090),(111,1058448727105191982),(112,128658297184442),(115,990912325082046578),(116,3416427),(117,5111763973414301997917644033409048),(119,106394770271502094140448855),(121,106394770366084288149725271),(123,8634062628076712738963),(124,1080966725309087856),(125,522480784801194034),(126,103366643761267),(127,9298167939323382210648),(128,129208052736173),(129,1080992568865276009),(130,8671005656369453195398),(131,16980295867),(132,123709555024025),(133,129208120107183),(134,4868357730336064831845895062315120),(135,139103322202307),(136,76473450475213952392740979),(137,1013427026764472460),(138,563013181917323351),(144,20267261987),(145,16980435131),(146,11142887389289694806190),(147,132506654990511),(148,873792345753075846),(149,873796743799586950),(150,124804368777350),(151,1058470170803527726),(152,873791246241448070),(153,873793445264703622),(154,873797843311214726),(155,623994324019964657472044916874),(156,563013732679770189),(157,94015156838447),(159,1085496165540421804),(160,1085496165540397102),(161,810744151738220686),(165,132506587619498),(168,76171182131329593450250374),(169,132506587619496),(170,139102986346610),(171,10847144907794660253702),(172,131957100494954),(173,932341891634372743),(174,9335043393282626437235),(175,8634089656273358938264),(176,8892384612299747049679),(177,8523359635189950996526),(178,8458391237142673787398800298926106),(179,1135020363647705166),(180,11437499296285878313007),(181,846823530906807084781516021815),(182,1711498163213279348),(184,517286693199902678962199380812900195942492),(185,8522958775235260145719),(186,1053970418393014441),(187,131954013044783),(188,7261682063565781206096727329161263),(189,6288116485770526789270304882876463),(192,8265123247400873590842),(193,68727195140188),(194,72846414716927482558046263),(196,5111746643766533032005462230925468),(197,123709756555417),(198,9334980339039082848334),(199,71032915311551844401627330),(200,916151799441115509039779242039),(204,70729761325728686972256298),(205,1761394),(206,1085496716705767610),(207,1053937981860438154),(208,4612203982416341590071),(209,1425579),(210,1499250),(212,1058470171877425322),(213,1414190210337841178),(214,131954013225112),(215,9335088425430139740262),(217,102816485367922),(218,37783175118555553999888475),(219,58491143563654433382129078906638753870),(220,963883581633151128),(221,128657893621806),(223,581901339742464830306996273267),(224,70730425570698803507068954),(225,129208120270962),(227,7158178972145177116786),(228,11585343502240350429239),(229,107213860454534),(232,9298217485518434066574),(234,127005338452103),(236,132503030833198),(245,139103322177693),(246,9298240003511738368056),(249,15705333875),(250,1695883),(251,385066),(252,132506252230832),(253,12766061198457352970266),(254,465522895143708307142464793062095699763210),(255,134705409581170),(256,8486515690482025332760),(257,76473229073769164979773555),(258,579425459774628592790361669826),(259,15235440754),(260,819754100241612915),(261,193520556802136),(262,12483674283),(263,18943527406226800704871739053606010920),(264,1032518163724700995378880299067),(265,11677786167),(266,517946396431826966),(267,15100256345),(268,15772434571),(270,986382336437338246),(272,206715971502136),(273,69521278245990073559867439),(274,120410819158130),(275,13651153627725911515191),(276,16913440980),(277,1139531664420216984),(278,123709421060248),(281,1396179110363324454),(282,15034073142),(285,1135020366264803416),(286,963872585039945786),(287,1135039057962623004),(288,8043618171438351753274),(289,569518310284093817358737793051),(290,68725987041367),(291,15034073283),(292,129207382007947),(293,8855473106452396498983),(297,7158142929604531273862),(298,56630687948874),(299,8265105214309727010905),(300,8302030249098034561177),(301,11142869368293846368303),(304,623994324019996184319509495980),(305,481941788937347119),(306,139102986150040),(309,114859537981668596111482906),(311,4746653354684074017435684610555951),(312,9298240006267967348906),(314,16980074671),(321,1396163716931960857),(323,76169189342479397511684121),(324,1532061),(326,1085491219684516034),(329,931003453578212943472978673719),(331,120410684416114),(332,37783101318067909449646114),(335,118211392782471),(336,14161436786),(337,72544035516904756356792375),(338,9298239979326442537112),(341,15772278923),(342,5755947164180304060476),(343,6510313560),(348,4132561623150076985388),(349,76171218979795491175653528),(350,1017911380173275219),(351,2028456387322359838346022978994186),(361,16174620825),(362,623989487689330232623090040919),(363,116561924391106),(364,139103321997465),(365,117657945882758),(366,71032878368520252790735042),(370,3689614557359649275926),(371,846849518568709254457613541454),(372,990912328974688403),(373,517963990832963606),(374,30225322453892447301099559),(375,129207314800826),(376,15436898419),(377,9298244482926137016472),(378,76170369934100116869144601),(379,963883583378350214),(380,65289927305010855409819782),(381,517962341498150937),(382,56220658940241005825703991),(383,1974445),(384,8892384609550565236930),(385,16174686254),(388,15705309290),(389,7651115062),(392,6937138747480824195424324179132471),(393,47832447205401),(394,61481480326429051585099423284946198538),(395,413),(396,1013429226861772953),(397,12617941144),(398,8670987648570161209459),(403,981897982156300426),(404,8634062630277010899082),(405,1053962173263995018),(409,69520872489714885332385934),(410,940872213068901052624753360980),(411,132501352538167),(413,132506587996365),(414,8080367511959618904086),(416,15827824379233561034778),(417,93695994163116321169399833),(418,183623744045126),(421,14021182889409192493113),(426,14429839495),(429,1139543211977072834),(431,8486484144393913065499),(433,432),(436,420),(438,1035924132099989606),(440,416),(441,2028466292354126557321937119494150),(443,8265105228602035347534),(445,428),(446,62129319903288),(447,1058472370632253645),(449,481935743771099215),(450,8701708382996231959396763923308599),(451,98967926202503),(453,121510196109427),(454,986399381619105906),(459,8670983144970533838963),(461,8670987648019868237959),(463,131950657454192),(465,104576695600647841765367834),(466,6937153602761000625204830342168598),(467,4243215057748501389391),(468,1612415116274950179),(469,71032878418063697452327106),(472,71032730763036967359168650),(475,13892788359),(476,213311967469652),(477,12550791307),(478,6510313559),(479,1540279456911474710),(480,1540279456911376406),(481,6899902032168378056819),(482,9003029042994028437618),(483,67707889489577873350295645),(484,414381198463688733),(485,76473450479738995181469900),(486,4243016879570935824395),(487,8633918497494601515146),(488,123708749922457),(489,98967590625448),(494,1824012830908309533),(498,767579045015821967696052281391),(501,1053956124741853322),(502,1013431426891710658),(504,1139543212580610154),(506,856730678146176996341057290266),(509,842266599142604915),(511,113809789468718),(515,10478313633852252463130),(516,67133518563449852033142546417290903586),(517,9297969755651815940211),(518,1139540460714754163),(519,139103321661587),(520,32989308665882),(521,1558296054712582170),(522,8634062628074497925234),(523,1053925882802413623),(524,12617941163),(525,103912238375004),(527,129207382008015),(528,32989308600346),(531,940939013525403961419945697309),(534,20267261994),(537,4612167953621134778447),(538,385062),(539,25233760344),(547,1080962878159519823),(549,132503366394008),(551,11745337483),(552,123708078530713),(553,121510599188622),(554,6912663599),(556,123709488201922),(558,193520556802135),(559,12987642848257789141079),(560,58827831894054),(563,101716369547399),(564,1585380328733417564),(567,563013731606028348),(568,6936818044912748806259),(569,517946946456313882),(570,1540278906014588953),(571,4612095886679368613917),(572,56628540203050),(574,139103992914035),(575,9335106446426121814188),(576,12987642854858214801505),(584,194620672491619),(586,194621209395299),(587,916151800253308249208303517746),(588,6980042808),(589,1859799),(590,14020088505352482938909),(591,1666451723256750181),(592,131956832059494),(596,131955221250102),(598,139103322169538),(605,1032479775976032704315389599826),(608,50583642456090),(609,579414578187675272741955616882),(612,517964540790104090),(618,126458199982195),(623,517946396431958042),(626,463919145969901590),(628,8670811987839701573747),(629,3948067150369521066031),(635,68312389427989571186147442),(636,481917599077490714),(645,8892384588107202551965),(648,63777580441625),(650,65894353303266140340469810),(657,463903200903553035),(659,12765561280205473407005),(660,1135037413930541228),(661,1135039063399170220),(664,102816485163122),(666,9298140911124588765262),(669,102816485294194),(671,311),(673,581890458266250536891381235826),(675,16980385949),(682,14429937839),(689,4612167953620597448730),(693,13724936101522781667380),(694,1711498158918041660),(695,968354193495605302),(696,1008926169338945623),(699,1053969871657287846),(701,99516071198868),(706,4243165518152532975645),(715,113652604410425475460472888),(723,16443482301),(730,896306371543924372040243961903),(734,563013732344275036),(737,14698537099),(739,14020538874662478503996),(746,3449191),(750,3547451),(751,11745435801),(754,3219733),(758,3187019),(760,3514649),(762,3514653),(773,3547439),(777,68725987049560),(779,1058469622188753101),(782,3547447),(784,120410617782426),(786,108202661326189092844003375),(788,132506990723272),(791,1008926173499719770),(793,3318087),(794,3318099),(797,1035908187906162790),(804,3514703),(807,1080944184179867760),(820,3514715),(822,1035945572240769113),(825,12618036865563303231567),(827,3514721),(828,15705358563),(832,1053941280395296874),(833,14698438810),(838,12765561280206010277917),(855,8855473096552094556231),(858,68725987041368),(861,1228939),(862,14020088509200706527261),(864,12765628834750780792858),(871,927840490828922958),(872,100954161410918088182521930),(876,11142887389284056653871),(878,1058466323049701515),(883,8486430115490425069607),(925,1843293),(928,1585335794821423133),(930,1753174),(949,113261912399926),(953,819738701575430198),(1017,7261682063566961941832633420562511),(1019,13892771975),(1042,15101255833),(1061,1941677),(1062,131955221282874),(1065,1035951069798907993),(1067,3449209),(1072,102814740168732),(1075,8486511180284925698087),(1083,1058470171944280203),(1088,13892149319),(1091,76170591763467142023053466),(1099,203417369329699),(1104,1035935120370294823),(1105,166033436925999),(1108,7158178969948368552070),(1115,16980386011),(1118,15101141145),(1119,14429659278),(1120,14429667481),(1123,13892968602),(1125,123709487784084),(1126,8892384612299277197510),(1132,120410617757883),(1137,1134987379708313724),(1138,1008886590141939808),(1148,68727194976312),(1159,139100771664026),(1160,120409074057386),(1170,14765744323),(1172,129207784136843),(1174,76171182131347188388020378),(1175,3449203),(1180,819735405792378934),(1181,113809789468811),(1183,846820506821127387566534443087),(1186,16979976365),(1187,846853145309220565352855535686),(1191,12618009843414642122777),(1195,1666400589322010674),(1200,102816485294234),(1202,1135006073687965820),(1205,10336018579),(1206,12550611091),(1210,120409073827982),(1211,108202698242195238399959087),(1213,102814740168794),(1214,68727195009084),(1216,102816082477195),(1219,121510330310806),(1233,123708951339183),(1234,16174653597),(1235,16980517037),(1236,1035945575462789254),(1239,8486484121853924925523),(1243,927821796849270862),(1251,1135030266030686301),(1254,68725987016733),(1255,1585335794821431325),(1268,128657558978707),(1271,1695939),(1272,131956025802831),(1273,8486484158686758821927),(1275,13892763783),(1277,123709421101208),(1280,113809789468807),(1291,481918149437284378),(1293,837768498281513018),(1300,14698602643),(1305,120960977551547),(1311,12765664862997775466522),(1314,12766160267753147719706),(1316,810742502202245148),(1320,11745304711),(1321,995415378242396298),(1323,120960977617083),(1334,1396146123604959254),(1335,14430101639),(1336,13893189807),(1340,16175136943),(1344,14698094739),(1345,13208332681418425950255),(1346,108203104115611853010952271),(1347,129207314800782),(1349,1008924522420543584),(1350,16107962574),(1352,1139534415615557660),(1353,7158129430352400441490),(1354,977398780709625990),(1361,11476877451),(1367,131957033541800),(1368,129207314800838),(1369,986406529451647123),(1384,96218677321870),(1385,1035948325181448397),(1386,8633913992245169840270),(1387,563003285842837578),(1388,11437373171306787553299),(1393,108203104088588605979025455),(1395,851239157404917786),(1398,12766142253354638237722),(1401,76473450488742895968469198),(1407,12765664863547799822362),(1408,8043618171440365453455),(1409,16980050077),(1410,12618090910408098652182),(1415,120411087610010),(1418,1843413),(1420,13893157039),(1421,3514711),(1425,111830250518335616813850679),(1426,1558357077675171866),(1428,1843289),(1429,8633913996085943459883),(1433,1974441),(1437,981886983818403975),(1440,1139531665762771132),(1441,1441853),(1444,1540153),(1448,995394484165582994),(1454,927821796849270897),(1456,1035941725963935914),(1475,8670987648019868237962),(1477,1139543212648308937),(1481,12617949337),(1485,1135039612953878729),(1486,12147990681),(1490,16617195862012337906097606355501375494),(1491,139103456174248),(1503,139100771729578),(1504,1035947225669820618),(1507,1139544862251368629),(1523,13893157003),(1539,16980025497),(1541,873796744135131270),(1546,13893132463),(1551,1058470171944542378),(1558,120410684416142),(1562,963870386017198219),(1565,11585118260682304167978),(1567,102814606057614),(1570,9298172442926902378648),(1580,1135026963334570077),(1581,1008891537675518010),(1582,1080944184179867727),(1591,14429692051),(1592,138553499172988),(1602,247615514129579598823825883142),(1607,71032730812578761746538634),(1614,67707889381477186628796509),(1616,1135030815786868892),(1623,96768768532615),(1638,132503836164269),(1639,123159664853081),(1649,8634058125027780444298),(1650,113262784815201),(1651,9298167934925336166493),(1655,15101288605),(1658,8634067138824709456076),(1661,981883686357368922),(1674,4746653365566915461945481910894726),(1675,126457662546022),(1676,1135033558256984169),(1677,114852565058373786857340957),(1679,13893181575),(1703,1134990677303369817),(1708,138552290541681),(1709,124806650757288),(1724,127005338452137),(1728,1008905284121591904),(1729,1035926881885814886),(1734,8634112112688173015079),(1744,9298122867041077305433),(1751,1085496717511073962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577747 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xabc3398393128d 0x125433e83df0c6a 0x253c075801f0c4a 0x2c6c20284e305c2) (w 0x3ae1b485d506f6 0x1c8c12480e70c75 0x20f422e87410852 0x19dc07781b701d6)) (q (w 0x66c3a2803f06f6 0x1401d80dd00f6 0x86400c88e481cf 0x189456c848d019a) (w 0x54c00f814f0a46 0x11d437c82d31502 0xb8458d861d0baa 0x1f8c1bd836306d2))) (q (q (w 0x138c07387a71032 0x3740cd8745007e 0x1172066c0050076 0x12340d440e78a6a) (w 0x3ae00f820d0c4a 0x3ac41e82451015 0x19dc0738b3302a6 0x39e1b485d506f6)) (q (w 0x54c23a82d30df1 0x20643f180eb05c2 0xda458d85d501ce 0x1d1403d80cd06f6) (w 0x1406e803f0336 0x2cc00f407b8076 0x1b3c169844b0de6 0x1fa422e842902aa)))) (q (q (q (w 0x18741bd86770e8a 0x269c00e819b06c6 0x98c00f40cd807e 0x54c50d8d8301cf) (w 0x6a64d382d3180e 0x2bcc67a82d10c51 0x24fc15783650852 0x2c6c06681a9199e)) (q (w 0x740cd874506f6 0x285a066c03f0612 0x60414084610486 0x554132801f0636) (w 0x333c15784290896 0x7406681a90336 0x95a066c03f0612 0x2f419e82d3173a))) (q (q (w 0x26940728117012a 0x14077845f003a 0xdec0cd86770e8a 0x37406880cd13d2) (w 0x3be002803b00f6 0x22fa0aac2110f41 0x33ea0c0c8c11602 0x2e7412b89650d6a)) (q (w 0x19dc24089a505a6 0x1d120dbc0d106f6 0x66c0db8c59077a 0x3bc068c0d1019a) (w 0xec002807b01ba 0x1ee00e80648077 0x1601d80050469 0x1f543e289ef19c9))))) (q (q (q (q (w 0x2284230403b800a 0x37660a801f007e 0x1412077c9ef0009 0x4403a82c3058e) (w 0x140dbc0150016 0x616077803b030a 0x34419480e50311 0x3bc0c28505019a)) (q (w 0xb343e280750076 0xb3c00880150586 0x14163800b058a 0x1bdc12683428077) (w 0x3462bf8852819b 0x271a072ca71003d 0x19dc1058429083e 0xd5c1bb40ef86f6))) (q (q (w 0x34466741858476 0x73625a84988313 0x60446080af00e1 0x22dc603854709aa) (w 0x8aa038c47d003a 0xdf20e9cb0308ca 0x1f5425641dd9652 0x1c4010824d03ba)) (q (w 0x1f34256407188f6 0xf8c17d407180e2 0x7403884d483cf 0xec2105c19b00e3) (w 0x84616380110586 0x121c5e084291649 0x19a437186f701b2 0x9340e6421b86f6)))) (q (q (q (w 0xf6410d84750506 0xd8c30e837b1636 0x7361ec87450546 0x86e0828b3b118d) (w 0x1bfc1af809f05c9 0x7c0e687ad1046 0x12242a382d90436 0x1d1400e82ef0422)) (q (w 0x1d45c341cd8416 0xb1c0058011002a 0x6be4a281ae8423 0x73445b821105b1) (w 0x7f427242118076 0xc3c24483d9086e 0xb844f88255065e 0xa4c1d487450526))) (q (q (w 0xda458d86b70baa 0x8ae3a2837b062e 0x15ac20983dd0d65 0xa0c00d8395190a) (w 0x19a430e80c3127e 0xd8c0f485f11636 0xc4c126851106f6 0xd7c3f4866d013e)) (q (w 0x1d4441186ff1016 0x84411587ad0e46 0x1d140e688b70a8e 0x1c42c9801d0416) (w 0x540bd401b8076 0x1c616c83b70022 0x18740358d8d0465 0xa8a0bdc3630bba)))))) (q (q (q (q (q (w 0x1874038817b1652 0x74023801f06c6 0x1e7c06e87d080e3 0xb64256815e81bb) (w 0x1c645b807101ba 0x1a0206ec40f0301 0x25142ef818d150a 0x5ec42641af835e)) (q (w 0x1d1408681af003e 0x1754603854701ba 0x22dc038801d06d2 0x6be360883681bb) (w 0x1ec43d684d102f1 0xda42ea801d02f6 0x10a42938a9082f3 0x1ee43e88487061a))) (q (q (w 0x5ee165879f0f82 0x10a42c283830e49 0xf6411e848503d6 0xa4c3f9836b127e) (w 0x5ec2568745021a 0x19a458d88b701ba 0x175418b86b706f6 0x376038801d06d2)) (q (w 0x111c0c6417b8336 0x1b620c6c9450bbe 0x7c4268435029e 0x6361b1860b031a) (w 0x1c020e6c23d0545 0x26437b41e988ea 0x26617081e908ea 0x6be405835f035d)))) (q (q (q (w 0x73424384290132 0x5ec3a2818d0526 0x3740018547116e 0x2c6c33486b700e2) (w 0x6c1bd83170c92 0x594264401b8076 0x266040813680e3 0x255c1b2861708b1)) (q (w 0x26400f814f107a 0x187442681f10466 0xbbc1b4892f06c6 0x1e8426889768133) (w 0x135206ec7b10f5a 0x141204cc01d0132 0x4400a82c3043a 0x26617880990016))) (q (q (w 0x2045408a5102a1 0xa4c1ac816a826f 0x2c6c3a2813702cb 0x66c18b86b706f6) (w 0x4de10982ef0132 0xec09b82ef0941 0x21c1e241378036 0x5434189250452)) (q (w 0x26409b82c7059e 0x165a043c03b0036 0xab426882811692 0x53c11987b10f6a) (w 0x4de35e883c8133 0x1adc36380990f5a 0xd8c18b861d0d3e 0x41411f801f0446))))) (q (q (q (q (w 0x5ee00e8a6f0062 0x12c16b829d0225 0x347c4fb8caf070e 0x40402689a30436) (w 0x262025c01d020a 0x53c11981cd08a2 0x1adc34f83630c3a 0x20f204cc223062e)) (q (w 0x88c04c87ad1646 0x24bc00f817b0e8a 0x54204cc04b06d2 0xb745f38987014e) (w 0x11442438ca11352 0x13443814113876e 0x18740a784b90166 0x5ee1b485d506c6))) (q (q (w 0xc4c14182ed0859 0x5ec0e686ff1046 0x44c0d68271091a 0x187404c819b0e8a) (w 0x7c10683630c16 0x6c043803b0096 0x93459484988133 0x4dc405417b89a2)) (q (w 0xc411f817b0f5a 0xd541cf88250042 0x1b1c23d801d009a 0x68441e4137862e) (w 0xa04536814f0f5a 0x2540578021035a 0x7c0df82230d76 0xd8c30e847b026e)))) (q (q (q (w 0x2840518372815f 0x1e841d283a705c2 0x28e1bd8b1b0f4a 0x7c41ac81670a29) (w 0x4dc39a80a2826f 0xda4497849f0e8a 0x26bc113883c8147 0x28c1cf41378f5a)) (q (w 0x24bc3a2813714a2 0xc9c28040a386d2 0x7344fd81c90a56 0x74080804d0146) (w 0x372051c3630bba 0x4dc051801f02d2 0xd8c30e80af0e8a 0x66c1b4892f0baa))) (q (q (w 0x4c045857a8147 0x177c5288151014e 0x4e00e804d0202 0xb8425b84d102d5) (w 0x2242f285fe8117 0x32140b7847702ae 0x30c24c82e306ce 0x11d461d893f03de)) (q (w 0x27c189824d0506 0x208c405883d0cda 0x14040be808b0dfe 0x14ac19383a9091a) (w 0x7344fd829304c2 0x6f4080804d0026 0xdec58d85f1003a 0x1adc1b185dd0c3a))))))) (q (q (q (q (q (q (w 0x1d141b485d5062e 0x6c04380990146 0x84c25040138076 0x14aa009c0990026) (w 0xb3403a85031096 0x2c00880150586 0x4e00d8013058e 0x20a043c259090d)) (q (w 0x2fc0408a5116ba 0x3842508a810426 0x2041aa8b5c8113 0x5e40f8801f092e) (w 0x24bc0cd8a29109a 0x1d12045c0e106d2 0xdec58d808b02ca 0x22407083170d6e))) (q (q (w 0x210c591880c8113 0x2a14058408b8f5e 0x1d1400e810d0116 0x14241a581dc8133) (w 0xc5c363869f1ab2 0x109c22787268147 0x1ec440788470c9e 0x29440ac80a30002)) (q (w 0xd8c2ee837b0cd2 0x1faa000c3170d8e 0x53c230810312ee 0x1754000801f01ba) (w 0x20943a2808906d2 0xdb400f400181c2 0x20f421385b50e46 0x20e440587e9106e)))) (q (q (q (w 0xdec33480010f5a 0xc5c36383630bba 0x224070837101d2 0x93459481ec8003) (w 0x4da010c47b0042 0x175401087450132 0x2240708369125e 0x592010c19b0002)) (q (w 0x418b86b701c2 0xdec58d80210e8a 0x600d803b0026 0x4e04f80cf05c9) (w 0x6e3a281b9003e 0x8608c8b3b05b5 0x22628b8b8b0c51 0x13940d4809f0dd9))) (q (q (w 0x1c0204cc7a10f5e 0x98c1f880a38166 0x7c1b1861d0132 0x6ba04cc9a7027e) (w 0x1eb43f485470e76 0x1d141bd86690132 0x12b445b835b07b2 0x401d80890912)) (q (w 0x52c07387d08133 0x43c03a83490796 0xb0c166879f0f9a 0x2c1608011002a) (w 0x401d8099058e 0xdfc18c83368133 0x7e2053c28d0912 0x23431d40af83be))))) (q (q (q (q (w 0x29c23580551b06 0x121c1bf845303c6 0x7e417f82ab162a 0x236177828d0912) (w 0x29e0c582bb0425 0x2c6243833b08b1 0x7c07580b30de5 0x121c19d83d08187)) (q (w 0x18742ea87450186 0x29c1b183690162 0xc4a053c0af011a 0x1d140fb81c505da) (w 0x62c6d786ff08b2 0x182c41187ad041a 0x2bc00f80a706c6 0x114421481708187))) (q (q (w 0x4c0dc40dd890e 0x2c43a280dd0dfe 0x19a42ee86c70186 0x20f41bd8363062e) (w 0x7c05387ad1046 0x401d808d015e 0xc040b040138132 0x62c15d8124811b)) (q (w 0x29e00e83630c16 0xfcc003807d05f1 0x1eba03ec1811182 0xd9c15c40af89d6) (w 0x1a3424e826b060e 0x1c9440680d90792 0x2bc23080b19086 0x7c0a7807d0e8a)))) (q (q (q (w 0x22f4214815302aa 0x14b42438b3308a2 0x17741bd866906e2 0x23418b86c706c6) (w 0xbcc09240af814e 0x741b1860b0062 0xf9423080a28187 0x28e1b1861d029e)) (q (w 0x7c0a9817514f1 0x2bc06187450146 0xc409f801a8147 0x80439180bf134a) (w 0x20dc41e880b084e 0x29c05187ad1046 0xc5c33485dd0d8e 0x4c046837b06c6))) (q (q (w 0x4e04c80010076 0x7c13185050fa1 0x1e7c3e680750296 0x2c00880150586) (w 0x60008013058e 0x33401a83150151 0x24bc09082fd03e2 0x2c6c305861d0bba)) (q (w 0xa041bd836306d2 0xf64022801f035a 0x138c00e82d90912 0x15fc3a2803f05de) (w 0x18cc03082e68027 0x45409c84910cfa 0x1ec43da87a50aba 0x6e1bd8b1b067e)))))) (q (q (q (q (q (w 0x8fc2c2803d1025 0xc624384510852 0x33414080db08e5 0x124433e8031035a) (w 0x8cc0c8811f029a 0x1874497849f0036 0x7c3a2836306d2 0xbbc2bf80130216)) (q (w 0x4e01f84e3095e 0xf4400dc23d05f9 0xf2018c3970e8a 0x7c418987070e76) (w 0x33bc11f87450062 0x15fc45b839707a2 0x3c5c34031807e 0x301c0848d5b07a6))) (q (q (w 0x6c3a240358406 0x36418986e28037 0x6c0f880cd00e2 0x1d141b183710c3a) (w 0x11f401a81d3008b 0xc4009803f0afe 0x23e411780a8806b 0x3ec248867d00c2)) (q (w 0x1e942ae81150272 0xdec58d87b10f6a 0x1c60e4820c80c3 0x2e1a04cc02b0235) (w 0x644246821900e2 0x15fc3a2849f00c2 0xd8c1b485dd125e 0xc400984e3095e)))) (q (q (q (w 0x7a018c035007e 0x15c00f4035832e 0x14e029801e80af 0x7a02dc1bd00b5) (w 0x6f40cf4061839e 0x29e0ca801e8147 0x7a057c1db003d 0x75c00f405980b2)) (q (w 0x3360de81e48187 0x7a06dcad5003d 0x6f403f40dd95a2 0x38658c801e80ff) (w 0x7a073cc15003d 0x294400f40e9870e 0x3ee549801e81d7 0x7a080cc8f003d))) (q (q (w 0x21dc00f4103928a 0x42e4c0801e8213 0x130a086c1bd079d 0x50c00f4115837a) (w 0x4de463801e824b 0x3da032c065003d 0x56c00f40f7837a 0xb6016801e8273)) (q (w 0x7a09fcb61003d 0x14400f41438a86 0x52e0e8801e80a3 0x442014c029003d) (w 0x6f40dc4111837a 0x55e0de847e829f 0x7a0adc8a9003d 0x75400f404d809a))))) (q (q (q (q (w 0x5962aa801e82c3 0x7a0b3c3bb003d 0x142c00f40918122 0x5ae13a801e82d3) (w 0x7a021c043003d 0x35e400f416f8576 0x5d60de81a282e3 0x7a03dc07b003d)) (q (w 0x6f41064127824e 0x5ee1f5801e82f3 0x7a082c105003d 0x20c00f41818666) (w 0x11e023801e8107 0x7a0a9c153003d 0x12c00f40818102 0x12e0de82a4803f))) (q (q (w 0x63600580110395 0xc0c0a9816900dd 0x1e406783cc80df 0x28604a80a1022e) (w 0x54e24681910385 0x7401d87850009 0x63a01dc8b7000b 0x5a6002831f036e)) (q (w 0x21c0c7c41711f1 0x210c3e8848907b2 0x65e2bf801a832b 0x1ac3cf8489010e) (w 0xd8c30e85dd032a 0xec0b4803f02f6 0x21e00080050b86 0x1403981b70025)))) (q (q (q (w 0x1401880008027 0x8c447c416993de 0x2c6c3da87a50152 0xdbc1df40a986f6) (w 0x124433e80a100f2 0x5340548191030e 0xf6409081c5085a 0x15fc244812700c6)) (q (w 0x182c497801302d2 0xdec1b183691636 0x1400e84e3007e 0x4e0438001095e) (w 0x21c16c857f02bd 0x1e600280010026 0x39c3cf806b0fa1 0xd8c30e85dd00f2))) (q (q (w 0x1e60008013007e 0x11442ae82410975 0x15fc031801b06d6 0x14000801d06e2) (w 0x4c3d780790f6a 0x401f80870f4a 0x16406d81368153 0x18c0a2808b00d6)) (q (w 0x1774497857f0466 0x741b183690c3a 0x1e40008013010e 0x27bc00080a9007e) (w 0x1e617d87008027 0x27c05086fb0811 0x8540a68147034e 0x8cc090847309be)))))))) (q (q (q (q (q (q (q (w 0x6c03180cf03e2 0x62c2bf816f029e 0x12bc2718013003a 0x24bc1b1861d0c16) (w 0xfc018807306d2 0x286a043c001000a 0xa045c982b303c2 0x22e16987b512fa)) (q (w 0x8cc0a981450149 0x1f4031808b03e2 0x114424388bd0852 0x177430e8013003a) (w 0x1cc1b4892f06c6 0x4002803f0062 0xfa419a408b810e 0x157424382870852))) (q (q (w 0x138c3d487b50dda 0x1cc18b86c70a5a 0x4002803f0062 0xc0c030408b8116) (w 0x18c0a980a48143 0x7c411981450afe 0x177449780870116 0x1cc1b183690c3a)) (q (w 0x740008031007e 0xc60db80050026 0x112039c0131099 0x15dc2a382f7117a) (w 0x5c40b08aaf0afe 0xc400280010026 0x21e0358158808b 0x8cc0388145008a)))) (q (q (q (w 0xd8c2ee861d0026 0xfc01d80730062 0xb4c50d403b8002 0xfc4d3801b180e) (w 0xec00284ad0002 0x1ac1f880788037 0x122403183d90036 0x269c0a0803f095a)) (q (w 0xd8c2ee861d0076 0x4002801d0062 0x40c0a080448037 0xfc119806b028a) (w 0x6343cf87d1021e 0xd8c2ee861d0036 0x6e00080050062 0xee0c1821711f1))) (q (q (w 0x204041816116b9 0x177405f8a81010e 0x1222022c3630c3a 0x2abc266857f152a) (w 0xa6203cc17102c2 0xec1c98221010a 0x8fc3808417007a 0x1adc1b8804519de)) (q (w 0x255c41f811f062e 0x15741b4892f03e2 0x51403c806b1086 0x18742ee81f30466) (w 0x5cc406403d86c6 0x1e40358843007a 0x7cc0388233028a 0xd8c2ee861d0026))))) (q (q (q (q (w 0x1401880010036 0xfc000403d80e6 0x66c116403d807a 0xd141a982be808b) (w 0x10cc2b180d701a6 0x1e943888063061a 0x740c5845100fa 0x1ea439a837b0c92)) (q (w 0xfa039c0050f42 0x1ed43d78073032e 0x6c01e8b9b0026 0x282039c0010062) (w 0x1c4119806b028a 0x1ae1b185dd0c3a 0x2c445182ff0281 0x554214807d00c6))) (q (q (w 0x4c0c58451090e 0x19a418b86c706e2 0xd8c2ee860b06f6 0xf45cd852d003a) (w 0x4018801b000a 0x63c421401380e6 0xfc242806b07b2 0x1401e8b9b07da)) (q (w 0x1cc00080310036 0x5cc01f40718026 0x1cc038880d1086 0x1c6018801b0002) (w 0x4c038806b0089 0xc401e8b9b00e6 0x4e00d8001000a 0x14241a5803b007d)))) (q (q (q (w 0xfa01dc7dd0faa 0x1e7c3e8803b00d6 0x1b1c000801b0026 0x1401883170d3e) (w 0x4e03684888003 0x17200dc01d0139 0x93c49c841102fe 0x154140842104a2)) (q (w 0x5dc06c82ab0932 0x66c1ec86eb0042 0xbbc24482d90f16 0xbc38787850f1e) (w 0x1e5c3c984d10036 0x7403d80050f02 0x743cb876b0002 0x66c08940218002))) (q (q (w 0x1e14177801f0096 0x400e801b005e 0x1e5c3b58021000a 0x1200fc01d0002) (w 0x8600e8001013a 0x6746508b1505ad 0x4017878505de 0x15b2018c005003a)) (q (w 0xc1424385010852 0x1b1c018878704aa 0x2243cd828b062e 0x84032830b02f2) (w 0xbc3878781003e 0x740008793000a 0x1e5c023876a803f 0x8600f8001003a)))))) (q (q (q (q (q (w 0x1e2c18d80d915cd 0x1c3c3c288b705b2 0x8400e8795005e 0x1e0400f801b0006) (w 0xe00e8001000a 0xc3cd828b0b8d 0xbc38787810f2e 0xc5c3638795000a)) (q (w 0xe000801d003e 0x13e450b81ab041d 0x52406c81990ce6 0x1e2c1ec8b2b08c2) (w 0x22dc244814100c6 0x1e3c3c089a7095a 0x14017870f0f0a 0x17741bd8b1b0f2a))) (q (q (w 0x400e878706c6 0x62c0cd814e8043 0x109c02f878b019e 0x234010879b00de) (w 0x19a42ee801b0006 0xc5c1bd83630d8e 0x1e143c0801f0f2a 0x1e4c002802f0e1e)) (q (w 0xfa001c01d0002 0xc002802f0026 0xd32000c001003a 0x97c00040039a2a) (w 0x40cd8106800b 0x4bc02b812c8027 0x14418f8181071a 0xbc40d28001006a)))) (q (q (q (w 0x6e000831f025e 0x200fc1b30001 0x64c0004021851e 0xc601a8000805f) (w 0x201ac1c70001 0x3c4000403b81ea 0x1160718000807b 0x2023c0ed0001)) (q (w 0x9f4000404b84f2 0x17e13d800080bb 0x2032c27f0001 0x29c000406b812e) (w 0x1be14a800080db 0x2038c2910001 0x25b4000407384e6 0x1ee4bd800080f3))) (q (q (w 0x203ec07f0001 0x25d4000407f871a 0x20e05b80008103 0x2042c92d0001) (w 0x243c000408787f6 0x160028c5a8113 0x2045cc3f0001 0x26c000408d8202)) (q (w 0x26e36e8000812f 0x204ecbbf0001 0x218400040a18216 0x29e07c8000814b) (w 0x2054c2890001 0x45400040b1821a 0x2fe2388000816f 0x2069ca570001))))) (q (q (q (q (w 0x35400040d79466 0x36607b800081ab 0x206dc4e90001 0x236400040e385d2) (w 0x3b61e1800081cf 0x2078c4f70001 0x14c4000402d805a 0x3de29d800081eb)) (q (w 0x207cc1430001 0x52c000405180a2 0xa601480008203 0x2081c1070001) (w 0x258400041078222 0x43648880008217 0x2087c1570001 0x594000411182b6))) (q (q (w 0x4560b380008227 0x2048c0910001 0x3f4000411f82c6 0x49e0b5800081fb) (w 0x2021c0430001 0x2acc00041238246 0x606f8000825f 0x25e04b80dd0249)) (q (w 0x44401a829701e1 0xf4c057813901bb 0x1ae036806b01ea 0x1b63cd87410e1d) (w 0xb5a057c0cf00b9 0xce02b803315a6 0x1940958057012d 0x23202bc0830216)))) (q (q (q (w 0x128c2de40839252 0x44c26a4097894a 0x16401680e081bf 0x38404c8002805b) (w 0x266089805900a2 0x13407c80530001 0x170c035805681e3 0x37c01d80f10cf2)) (q (w 0x14c10e810c80d7 0x108c04080a10542 0xabc19e8429012a 0x1ac01d841507be) (w 0x18c06f803b01e2 0x3c40dd406b8226 0x1ae01d806b01be 0xb619f804d0059))) (q (q (w 0x147c0338a530b65 0x12c00f81ff1ab6 0x14c06a8101174e 0x3ec0168083025a) (w 0xc402680f1008e 0xcaa00fc06b01be 0x44c07282051682 0x392016c05919c6)) (q (w 0x19a42b880ad03f6 0x271c089837b055e 0xb402280cf00c6 0xc01583ff00e6) (w 0x4fc070811300b2 0x6ec035801f00a2 0x10c0794003803e 0x49c18b867100c6))))))) (q (q (q (q (q (q (w 0x6ec03580030226 0xa40824003803e 0x158c4db401f8132 0xf406780a500f6) (w 0x7c08d402b808e 0x74001401f80b2 0x113411284228007 0x66c01980dc805b)) (q (w 0x170c00d80570cf2 0x42200dc003005a 0x182016c09b040e 0xb407c802501d2) (w 0x601880010216 0x2f2012c0211725 0x44c08b811900a6 0x6c001818b082a))) (q (q (w 0x601d80df0002 0xa408d401b803e 0x234023812d00a6 0x406f804d01e2) (w 0x444032401f8036 0x14c116803500f2 0x45408c80a91942 0x37c0018113024e)) (q (w 0x29144db40298002 0xc075807b002e 0xb6023803d019e 0xb408981271889) (w 0x4001837b0cd2 0xa4022801b003e 0xe264807a8003 0xfc000c01d0001)))) (q (q (q (w 0x7e036878c8037 0xaca014c1d91999 0x6c08f80c300e2 0x5d4000c1130002) (w 0x210c68c8ae28037 0x2922016c79b107a 0x1a044b28cfb1a36 0x10340d8808e8063)) (q (w 0x13fc0b6805c8067 0x87c5e340438276 0x1c1a026c13d021e 0xac2028c813160a) (w 0x4a407640538042 0x45c011805a80af 0x5d407640598232 0x402d825280bb))) (q (q (w 0x82409e80a280c3 0x472033c0b101da 0x402d8057016a 0x219c21a406b81b6) (w 0x3402d808a80db 0x17602e80008103 0x3405a805b0239 0x20e06d8056801b)) (q (w 0xb5202ec00700b9 0x2802045c063199e 0xf541a7408d8fee 0x302c05840498092) (w 0x2c2047c0010b86 0x1c033409980ee 0x10602080ec800f 0x31c2035c01d00d5))))) (q (q (q (q (w 0x30b41408ce712fa 0x36c030805b00be 0x1ac091808b0152 0x400e80830102) (w 0x16e00e806b09aa 0x402fc1750111 0x21c551805680c3 0x4006806b803a)) (q (w 0x24e4275863a801b 0x3640454087936e 0x34081806b0102 0x17400e800100b6) (w 0x2e1c034400d803a 0x4b404e89650056 0x4a409881350266 0x11c01e80050256))) (q (q (w 0x2e1a02dc00d0076 0x4178803d02ea 0x176006857f0076 0x740268033017d) (w 0x2bb4373403380de 0x41c0e2815d13e6 0xdec33480cf0066 0xce00e83630c16)) (q (w 0x11a417f84670195 0xfd40e0861307b2 0xc2401989c7151a 0xdec334867700ba) (w 0x33c000857f0172 0x3401d8047008a 0x119c029403380b6 0x2a3416982ff0012)))) (q (q (q (w 0x16c01981030116 0x3600e800d0076 0x212019c31f025d 0x25c0da404d82ea) (w 0x18bc27180ef1a9e 0x2a2c0214053938e 0x14c3c688211032 0xbc400e83170d8e)) (q (w 0xbc4019804d0a5a 0x20c054805f0afe 0xa7c460801d0002 0x2c3c1eb4033801a) (w 0x4bc310846d068e 0x4ac08e807d01c6 0x170c04780a90162 0x122021c29f0002))) (q (q (w 0x15c076893b009e 0x126006829f003a 0xd8c305824b0389 0xb7c5418772809b) (w 0xabc06888cd091e 0x7418483690baa 0x31bc4e3804d00da 0x15fc03080430092)) (q (w 0x7400088c10066 0x141c2de4033801a 0x27427f840b12ca 0x4d40998c9d025a) (w 0x1409581290262 0xec0238045007a 0x16019800d14de 0x327413788810825)))))) (q (q (q (q (q (w 0x11401e80cf00f6 0xec1bd8669008e 0xcc0028a6f0afe 0x16006801d0002) (w 0xc7455884c705e1 0xce081831f110e 0xdec07783850f19 0x12bc0c48043938e)) (q (w 0x34019801d00c6 0x25ac00281030152 0x17b401b8ad68093 0x1bdc1dc836b15fe) (w 0x36841f083db06ba 0x24bc24f837b0cd2 0x30411b403786d2 0x1e3443386f9013e))) (q (q (w 0xd8c021861d006e 0x271c2718063067e 0x20c019896b0092 0x7400281030002) (w 0x3404680a9001a 0xcc03380008067 0xde00681f5003a 0x34019808f022d)) (q (w 0x12666782ae8087 0x1243c68ccf0621 0x2c6c08180a9138e 0x25ac002801d06f6) (w 0x7d40038043006e 0x3400e80010066 0x740018062800f 0xec02289c7019e)))) (q (q (q (w 0xe0028103000e 0x1c6c37b83e1139d 0x132433888051026 0x271c00183b7062e) (w 0x1c067803b008a 0x34002810300c6 0x1040334003803a 0x1e00d8064800b)) (q (w 0x363c581e70ded 0x740418077000d 0x1e08b81190046 0x46408b80b50009) (w 0x6e0038001003a 0x6c05e8c350131 0x8c00e8001000e 0x12003c1170232))) (q (q (w 0x1c03c8083003a 0x7408b81190046 0xac47140058002 0x1e023803d002e) (w 0x6e00184ad0205 0x2e1a015c3a300a1 0xec01e812d0252 0xde00280470067)) (q (w 0x1cc2bf82f10735 0x10601d8177045a 0x11ac1d080270235 0x121c05c838b0676) (w 0x14022803b0afe 0x2e9437940278006 0xf6406482f505d6 0x132444b8429090a))))) (q (q (q (q (w 0x127c006836b147e 0xdec1b48669125e 0xb5c1c7801d00c6 0x104013804393f6) (w 0x33c00080370032 0xec001801b1942 0x10a013c005008a 0x1140018ca1019e)) (q (w 0x6c01380070032 0x211a00cc0050076 0xa0412d8407005a 0x17d400e8177047e) (w 0x17541b1860b06f6 0x14a4314402d86d2 0x15fc01682ff090e 0x6c65080270032))) (q (q (w 0xec02280cf0002 0x106a00cc0050006 0x4a447180bf0876 0x11c01e807b014a) (w 0x64012801d000a 0xbc05f40278036 0x24c062846700e2 0x9c05580c707ee)) (q (w 0x740028047008a 0x9e0018019004a 0x119c038841901f9 0x31c1fb8093018a) (w 0x6c01380070156 0x1140018019004a 0x5da003c005008e 0xc000806f06b6)))) (q (q (q (w 0x3345a14019800e 0x4cc09880a70062 0x1b1c0238045007a 0x1401d8001062e) (w 0xdec1a0800c8037 0x131c031834f060a 0x9c402a82f10936 0x40bb815100e6)) (q (w 0x64023803d019e 0x1c002801d0076 0x1c146822c804f 0xec00180191942) (w 0x32016c005008a 0x25405c80630056 0xdec4fb8b1b0cd2 0x5dc01380210036))) (q (q (w 0x6400e802d047e 0xec02280cf0002 0x18a006c007000a 0x121c5a888cb0992) (w 0x4d4471843b003a 0xb641db807b014a 0x1140238007001a 0xc00280cf007a)) (q (w 0xfa002c19b0007 0x4a460f40078006 0x2a1c03f8055025a 0x2ca006c003063e) (w 0xc00940198a7e 0x360fa800c8027 0x401d83ab029d 0x6e6228003007e))))))))) (q (q (q (q (q (w 0x6637c80191031 0x8608180a90309 0x1c00c80ff001a 0x140818063199e) (w 0x36054801d0002 0x2ec1908a01016d 0x34c06b803b0042 0x641578429138e)) (q (w 0x40c0318ccf000e 0x74000800d000a 0x2da006c0030152 0x45c08c8c350046) (w 0x6600e80030002 0x6600c803b1889 0x1408180a90035 0x6608180a90032))) (q (q (w 0x2732006c00d000a 0x40c031879b07c2 0x1c3c375878d000a 0x6400e80a9001a) (w 0xd4086400d800a 0x2ac03c80030252 0x66006803b022e 0x360423c817d01ed)) (q (w 0x19dc00f845f1032 0x4054801306f6 0xc01f801d00c6 0x2a3416982ff000a) (w 0xaf42374005801a 0xf1c06782810982 0x640328cfb0096 0x4b409a88e311ca)))) (q (q (q (w 0xd409981290262 0x2a41db807903ea 0x340018013000a 0x140c5800c800b) (w 0x1c22a8d168027 0xe40fe40198002 0x1abc36884790782 0x192409080191072)) (q (w 0xf6421b837b1636 0xc64196836910ae 0x182c009825b0912 0x74412806306c6) (w 0x40068005000e 0x5a003c01d0952 0x2402c80870066 0x2ccc01f82ff001e))) (q (q (w 0x1e40128001000e 0xc002882500c6 0xf12000c01d001a 0x4b402580650b4e) (w 0xedc0fa80350252 0x1403c8001090e 0x2c000c003001a 0x1616280008007)) (q (w 0x2003c2c10001 0x5400040098022 0x3616180008017 0x24001800b00e9) (w 0x2c62e87b8801f 0x4600480010006 0x2009c1b70001 0x11543e64015848e))))) (q (q (q (w 0x24000856f0afe 0xe0a001c0030016 0x1f3401f836b0e76 0xc3400187bd04aa) (w 0x4c3e880e70f82 0x1400080150f72 0xa40574003801a 0x1f3401f8091147e)) (q (w 0x39c3e0830d04aa 0x44c3de837b0cd2 0x1ee400987d10006 0x14000800f0022) (w 0x1c1a44001801a 0xd0002 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h31 h55 h59 h60 h61 h79 h80 h95 h96 h123 h124 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577747 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4121,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1273,(R Z2274 u124 124),Z3506⟩,⟨Z455,Z1500,(R Z2458 u16 16),Z3784⟩,⟨Z690,(R u98 Z1839 98),(R (R Z2750 u119 119) u125 125),Z3935⟩,⟨Z1026,Z2102,(R u127 (R u123 Z3062 123) 127),Z4034⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4140,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1325 82),(R Z2324 u111 111),Z3591⟩,⟨Z528,(R u96 Z1540 96),(R u34 (R u18 Z2557 18) 34),Z3827⟩,⟨(R u18 (R u1 Z836 1) 18),Z1893,Z2793,Z3954⟩,⟨Z1074,(R u98 Z2154 98),(R Z3201 u61 61),Z4053⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4159,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1388 u95 95),Z2343,Z3649⟩,⟨(R u4 Z585 4),(R u98 (R u65 Z1689 65) 98),(R u123 Z2628 123),Z3864⟩,⟨(R u82 Z914 82),(R u40 Z1959 40),Z2922,Z3995⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R Z2195 u59 59),(R u63 (R u60 Z3270 60) 63),Z4084⟩⟩,⟨⟨(R u1 Z414 1),Z1452,Z2369,Z3733⟩,⟨(R u79 Z646 79),Z1763,(R Z2699 u124 124),Z3886⟩,⟨Z961,(R u40 (R u8 Z2031 8) 40),(R u60 Z2969 60),Z4016⟩,⟨(R u96 Z1223 96),Z2230,Z3359,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4126,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1285,Z2280,Z3540⟩,⟨(R Z484 u2 2),Z1509,(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3791⟩,⟨Z716,Z1860,Z2755,Z3941⟩,⟨Z1038,Z2114,(R u60 Z3086 60),Z4039⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4144,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1332 82),Z2329,Z3596⟩,⟨Z542,Z1551,(R u98 (R u82 Z2583 82) 98),Z3832⟩,⟨(R u82 (R u65 Z862 65) 82),Z1901,Z2804,Z3958⟩,⟨(R u18 Z1083 18),(R u98 Z2161 98),Z3223,Z4057⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4166,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1402,Z2349,Z3686⟩,⟨(R Z614 u80 80),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u123 Z2635 123),Z3874⟩,⟨Z924,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z2938 u59 59) u61 61),Z3999⟩,⟨Z1158,(R u123 Z2204 123),Z3320,Z4090⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1469 u31 31) u61 61),Z2377,Z3739⟩,⟨Z653,Z1777,Z2710,Z3922⟩,⟨Z967,Z2067,(R u60 Z2978 60),Z4021⟩,⟨Z1236,(R u60 Z2239 60),Z3418,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4130,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1297 18),(R Z2299 u61 61),Z3564⟩,⟨(R Z509 u66 66),(R u96 Z1528 96),Z2511,Z3801⟩,⟨(R Z721 u80 80),Z1868,Z2768,Z3945⟩,⟨Z1053,(R u34 Z2119 34),(R u60 (R Z3096 u59 59) 60),Z4043⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z4148,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,Z1349,Z2333,Z3633⟩,⟨Z547,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2597,Z3840⟩,⟨(R u82 Z901 82),(R u34 Z1911 34),(R (R Z2881 u24 24) u55 55),Z3983⟩,⟨(R u82 Z1109 82),Z2175,(R (R Z3227 u125 125) u128 128),Z4061⟩⟩,⟨⟨Z342,(R u60 Z1414 60),Z2358,Z3703⟩,⟨Z624,(R u98 Z1735 98),(R u60 Z2652 60),Z3878⟩,⟨Z936,(R u40 Z2014 40),Z2947,Z4005⟩,⟨(R (R Z1179 u95 95) u119 119),Z2211,Z3327,Z4094⟩⟩,⟨⟨(R u65 Z437 65),Z1479,(R u63 Z2388 63),Z3758⟩,⟨(R u79 Z658 79),Z1789,(R (R Z2724 u55 55) u61 61),Z3927⟩,⟨(R u82 Z997 82),Z2083,Z3010,Z4025⟩,⟨Z1248,Z2254,Z3437,Z4113⟩⟩⟩,⟨⟨⟨⟨Z88,Z4135,Z88,Z88⟩,Z1311,Z2309,Z3577⟩,⟨Z516,Z1535,Z2537,Z3816⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1880,Z2782,Z3950⟩,⟨Z1065,(R u34 Z2134 34),Z3196,Z4047⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4154,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1367 u31 31) u59 59),Z2338,Z3641⟩,⟨(R u79 Z556 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2616 u55 55) u59 59),Z3859⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3991⟩,⟨(R u82 Z1119 82),Z2183,(R u63 (R u60 Z3265 60) 63),Z4080⟩⟩,⟨⟨(R u79 Z346 79),(R u96 Z1432 96),Z2363,Z3719⟩,⟨Z628,(R u98 Z1740 98),Z2679,Z3882⟩,⟨Z948,(R u40 (R u8 Z2021 8) 40),(R Z2963 u125 125),Z4009⟩,⟨Z1212,Z2223,Z3335,Z4098⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1495 u95 95) u125 125),(R u63 Z2399 63),Z3763⟩,⟨Z664,Z1795,Z2736,Z3931⟩,⟨(R u82 Z1009 82),Z2094,(R u127 (R u123 Z3055 123) 127),Z4029⟩,⟨Z1260,Z2267,Z3493,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4123,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1274,(R Z2275 u124 124),Z3536⟩,⟨Z460,Z1506,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3786⟩,⟨(R (R Z695 u6 6) u16 16),(R (R Z1850 u68 68) u104 104),(R Z2751 u125 125),Z3936⟩,⟨Z1027,Z2103,(R u127 (R u123 Z3063 123) 127),Z4036⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4141,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1328 82),(R (R Z2325 u111 111) u125 125),Z3593⟩,⟨Z532,(R u96 Z1541 96),(R u34 (R u18 Z2560 18) 34),Z3828⟩,⟨(R u18 (R u1 Z838 1) 18),Z1894,Z2794,Z3955⟩,⟨Z1075,(R u98 Z2157 98),Z3220,Z4054⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4161,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1394,Z2344,Z3651⟩,⟨(R Z588 u16 16),(R u98 (R u65 Z1692 65) 98),(R u123 Z2629 123),Z3866⟩,⟨(R u82 (R Z916 u66 66) 82),Z1969,(R (R Z2933 u59 59) u61 61),Z3996⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R Z2196 u59 59),Z3317,Z4085⟩⟩,⟨⟨(R u1 Z417 1),Z1453,Z2370,Z3735⟩,⟨(R u79 Z647 79),Z1764,Z2700,Z3918⟩,⟨Z962,(R u40 (R Z2032 u36 36) 40),Z2971,Z4017⟩,⟨(R u96 Z1226 96),(R u60 Z2233 60),Z3412,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4127,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1286,Z2281,Z3543⟩,⟨Z488,Z1510,(R (R (R Z2487 u80 80) u104 104) u128 128),Z3793⟩,⟨(R Z718 u80 80),Z1862,Z2761,Z3942⟩,⟨Z1039,Z2115,(R u60 (R Z3092 u59 59) 60),Z4040⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4145,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1341,Z2330,Z3613⟩,⟨(R u79 Z543 79),(R u96 Z1643 96),(R u98 (R u82 Z2586 82) 98),Z3833⟩,⟨(R u82 (R u65 Z864 65) 82),Z1903,Z2805,Z3960⟩,⟨(R u18 Z1094 18),Z2166,(R (R Z3224 u125 125) u128 128),Z4058⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u60 Z1403 60),Z2354,Z3690⟩,⟨(R (R Z616 u68 68) u80 80),(R u98 Z1730 98),(R u123 Z2640 123),Z3875⟩,⟨Z926,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u123 Z2940 123),Z4000⟩,⟨Z1161,Z2205,Z3323,Z4091⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1470 u31 31) u61 61),Z2380,Z3741⟩,⟨Z654,Z1778,Z2719,Z3923⟩,⟨Z970,Z2076,Z2990,Z4022⟩,⟨Z1239,(R u60 Z2242 60),Z3422,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4132,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1299 18),(R Z2300 u61 61),Z3572⟩,⟨(R Z510 u66 66),(R u96 Z1529 96),Z2512,Z3803⟩,⟨(R Z723 u80 80),Z1872,Z2776,Z3947⟩,⟨Z1058,(R u34 Z2122 34),Z3177,Z4044⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),Z4151,(R (R u4 (R Z165 u2 2) 4) u36 36),(R (R u4 (R Z165 u2 2) 4) u36 36)⟩,(R (R Z1363 u31 31) u59 59),Z2335,Z3635⟩,⟨(R u79 Z550 79),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2598,Z3848⟩,⟨(R u82 Z902 82),(R u40 (R u34 Z1916 34) 40),Z2898,Z3984⟩,⟨(R u82 Z1113 82),Z2177,(R Z3228 u125 125),Z4062⟩⟩,⟨⟨(R u79 Z343 79),(R u96 Z1421 96),Z2359,Z3704⟩,⟨Z625,(R u98 Z1736 98),(R u60 Z2656 60),Z3879⟩,⟨Z937,(R u40 (R u8 Z2015 8) 40),(R u123 Z2952 123),Z4006⟩,⟨(R (R Z1180 u95 95) u119 119),(R u123 Z2212 123),Z3328,Z4095⟩⟩,⟨⟨(R u65 Z440 65),Z1481,(R u63 Z2390 63),Z3759⟩,⟨(R u79 Z659 79),Z1790,(R (R Z2726 u55 55) u61 61),Z3928⟩,⟨(R u82 Z998 82),Z2086,(R Z3013 u124 124),Z4026⟩,⟨Z1251,Z2256,Z3439,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4136,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u82 Z1316 82),Z2311,Z3578⟩,⟨Z520,Z1536,Z2538,Z3817⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1881,Z2783,Z3951⟩,⟨Z1069,(R u98 Z2145 98),(R Z3198 u61 61),Z4049⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4155,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1370,Z2339,Z3642⟩,⟨(R u79 Z557 79),(R u34 (R u1 Z1666 1) 34),(R (R Z2619 u55 55) u59 59),Z3860⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3992⟩,⟨(R u82 Z1120 82),Z2185,(R u63 Z3266 63),Z4081⟩⟩,⟨⟨(R Z349 u72 72),(R u96 Z1437 96),Z2365,Z3721⟩,⟨Z637,(R u98 Z1742 98),Z2680,Z3883⟩,⟨Z949,(R u40 Z2025 40),Z2965,Z4010⟩,⟨(R u96 Z1213 96),Z2224,Z3337,Z4101⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1496 u95 95) u125 125),Z2435,Z3765⟩,⟨Z669,Z1796,Z2745,Z3932⟩,⟨(R u82 Z1011 82),Z2096,(R u127 (R u123 Z3056 123) 127),Z4030⟩,⟨Z1262,(R Z2270 u124 124),Z3495,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4124,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1280,Z2276,Z3538⟩,⟨Z471,Z1507,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3787⟩,⟨Z703,Z1852,(R (R Z2752 u119 119) u125 125),Z3937⟩,⟨Z1032,Z2109,(R (R u123 Z3068 123) u124 124),Z4037⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4142,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1329 82),(R (R Z2326 u111 111) u125 125),Z3594⟩,⟨(R Z534 u15 15),(R u96 Z1542 96),(R u34 (R u18 Z2561 18) 34),Z3829⟩,⟨(R u18 (R u1 Z840 1) 18),Z1898,Z2799,Z3956⟩,⟨Z1076,(R u98 Z2158 98),Z3221,Z4055⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4162,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1397,Z2345,Z3661⟩,⟨(R (R Z612 u68 68) u80 80),(R u98 (R u65 Z1694 65) 98),Z2630,Z3868⟩,⟨Z917,(R (R Z1984 u7 7) u55 55),(R (R Z2934 u59 59) u61 61),Z3997⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2198,Z3318,Z4086⟩⟩,⟨⟨(R u1 Z420 1),Z1455,Z2371,Z3737⟩,⟨(R u79 Z648 79),(R Z1768 u36 36),Z2706,Z3920⟩,⟨Z964,Z2064,Z2972,Z4018⟩,⟨(R Z1231 u72 72),(R u60 Z2235 60),Z3413,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4128,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1288,Z2283,Z3553⟩,⟨Z491,Z1520,Z2488,Z3794⟩,⟨(R Z719 u80 80),Z1866,Z2762,Z3943⟩,⟨Z1043,Z2116,(R u60 (R Z3093 u59 59) 60),Z4041⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4146,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1343,Z2331,Z3620⟩,⟨(R u79 Z544 79),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u98 (R u82 Z2587 82) 98),Z3835⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,Z2859,Z3981⟩,⟨(R u82 Z1103 82),Z2170,(R (R Z3225 u125 125) u128 128),Z4059⟩⟩,⟨⟨(R u79 Z340 79),(R u60 Z1404 60),Z2356,Z3697⟩,⟨(R (R Z617 u68 68) u80 80),(R u98 Z1731 98),(R Z2643 u119 119),Z3876⟩,⟨Z934,(R (R (R Z2009 u104 104) u111 111) u119 119),(R u123 Z2941 123),Z4002⟩,⟨Z1167,(R u123 Z2206 123),Z3324,Z4092⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1471 u31 31) u61 61),Z2381,Z3745⟩,⟨(R u79 Z656 79),Z1779,(R (R Z2721 u55 55) u61 61),Z3924⟩,⟨(R u18 Z985 18),Z2077,Z2997,Z4023⟩,⟨Z1242,Z2250,Z3427,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4133,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1303 18),(R Z2302 u61 61),Z3574⟩,⟨Z512,(R u96 Z1530 96),Z2513,Z3805⟩,⟨(R u79 Z761 79),Z1874,Z2779,Z3948⟩,⟨Z1063,(R u34 Z2126 34),Z3194,Z4045⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4152,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1364 u31 31) u59 59),Z2336,Z3637⟩,⟨(R u79 Z551 79),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2604,Z3854⟩,⟨(R u82 Z903 82),(R u40 (R u34 Z1917 34) 40),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3985⟩,⟨(R u82 Z1114 82),Z2179,(R u63 Z3235 63),Z4064⟩⟩,⟨⟨(R u79 Z344 79),(R u96 Z1425 96),Z2361,Z3716⟩,⟨Z626,(R u98 Z1737 98),(R u60 Z2665 60),Z3880⟩,⟨Z938,(R u40 Z2019 40),(R u123 Z2953 123),Z4007⟩,⟨(R (R Z1181 u95 95) u119 119),(R u123 Z2216 123),Z3331,Z4096⟩⟩,⟨⟨(R u65 Z443 65),Z1490,(R u63 Z2394 63),Z3760⟩,⟨(R u79 Z660 79),Z1791,Z2732,Z3929⟩,⟨(R u82 Z1000 82),Z2089,(R Z3015 u124 124),Z4027⟩,⟨Z1254,Z2258,Z3456,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4137,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u82 Z1319 82),Z2320,Z3579⟩,⟨Z521,(R u96 Z1538 96),Z2539,Z3823⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1886,Z2787,Z3952⟩,⟨Z1070,(R u98 Z2148 98),(R Z3199 u61 61),Z4051⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4157,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u123 Z1371 123),Z2341,Z3644⟩,⟨Z562,(R u34 (R u1 Z1668 1) 34),(R (R Z2620 u55 55) u59 59),Z3861⟩,⟨(R u82 Z910 82),(R u98 Z1949 98),(R (R Z2911 u104 104) u128 128),Z3993⟩,⟨Z1129,(R Z2191 u59 59),(R u63 Z3267 63),Z4082⟩⟩,⟨⟨Z406,(R Z1444 u124 124),Z2367,Z3722⟩,⟨Z638,(R u98 (R Z1745 u66 66) 98),Z2692,Z3884⟩,⟨Z950,(R u40 (R u8 Z2026 8) 40),(R u60 Z2966 60),Z4011⟩,⟨Z1215,(R u60 Z2226 60),Z3339,Z4102⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1497 u95 95) u125 125),Z2436,Z3773⟩,⟨Z671,(R u98 Z1827 98),(R (R Z2747 u119 119) u125 125),Z3933⟩,⟨Z1023,Z2097,(R u127 (R u123 Z3057 123) 127),Z4031⟩,⟨Z1267,(R Z2272 u124 124),Z3496,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4125,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1282,Z2277,Z3539⟩,⟨Z472,Z1508,(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3789⟩,⟨Z704,Z1854,Z2753,Z3939⟩,⟨Z1037,Z2112,(R u60 Z3085 60),Z4038⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4143,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1331 82),(R (R Z2328 u111 111) u125 125),Z3595⟩,⟨(R u79 Z539 79),Z1546,(R u98 (R u82 Z2577 82) 98),Z3830⟩,⟨(R u82 (R u65 Z859 65) 82),Z1900,Z2802,Z3957⟩,⟨(R u18 Z1081 18),(R u98 Z2160 98),Z3222,Z4056⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4164,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u60 Z1398 60),Z2348,Z3684⟩,⟨(R (R Z613 u68 68) u80 80),(R u98 (R u65 Z1695 65) 98),(R u123 Z2634 123),Z3873⟩,⟨Z922,Z1997,(R (R Z2935 u59 59) u61 61),Z3998⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2200,Z3319,Z4088⟩⟩,⟨⟨(R u1 Z421 1),Z1464,Z2375,Z3738⟩,⟨Z651,(R Z1769 u36 36),Z2707,Z3921⟩,⟨Z966,Z2065,(R u60 Z2977 60),Z4020⟩,⟨Z1235,Z2236,Z3417,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4129,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1293 18),(R Z2297 u61 61),Z3559⟩,⟨Z492,(R u96 Z1527 96),Z2499,Z3799⟩,⟨(R Z720 u80 80),Z1867,Z2767,Z3944⟩,⟨Z1051,Z2117,(R u60 (R Z3094 u59 59) 60),Z4042⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z4147,(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,Z1344,Z2332,Z3632⟩,⟨(R u79 Z545 79),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2594,Z3837⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 (R u34 Z1906 34) 40),(R u40 Z2871 40),Z3982⟩,⟨(R u82 Z1107 82),Z2171,(R (R Z3226 u125 125) u128 128),Z4060⟩⟩,⟨⟨(R u79 Z341 79),(R u60 Z1410 60),Z2357,Z3699⟩,⟨Z618,(R u98 Z1732 98),Z2647,Z3877⟩,⟨Z935,(R (R Z2010 u111 111) u119 119),(R u123 Z2942 123),Z4004⟩,⟨(R (R Z1177 u95 95) u119 119),(R u123 Z2210 123),Z3325,Z4093⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1473 u31 31) u61 61),(R u63 Z2385 63),Z3756⟩,⟨(R u79 Z657 79),Z1781,(R (R Z2722 u55 55) u61 61),Z3926⟩,⟨(R u18 (R u4 Z986 4) 18),Z2080,Z2998,Z4024⟩,⟨Z1247,Z2253,Z3432,Z4111⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4134,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1308 18),Z2307,Z3575⟩,⟨Z515,Z1533,Z2525,Z3806⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1875,Z2781,Z3949⟩,⟨Z1064,(R u34 Z2128 34),Z3195,Z4046⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4153,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1366 u31 31) u59 59),Z2337,Z3639⟩,⟨(R u79 Z555 79),Z1659,(R (R Z2615 u55 55) u59 59),Z3858⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R (R Z2907 u119 119) u128 128),Z3986⟩,⟨(R u82 Z1115 82),Z2181,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4079⟩⟩,⟨⟨Z345,(R u96 Z1426 96),Z2362,Z3718⟩,⟨Z627,(R u98 Z1739 98),(R Z2670 u36 36),Z3881⟩,⟨Z940,(R u40 (R u8 Z2020 8) 40),(R u123 Z2954 123),Z4008⟩,⟨(R u96 Z1210 96),(R Z2218 u111 111),Z3333,Z4097⟩⟩,⟨⟨(R u65 Z446 65),(R Z1494 u95 95),(R u63 Z2396 63),Z3762⟩,⟨Z663,Z1794,Z2733,Z3930⟩,⟨(R u82 Z1007 82),Z2091,(R Z3017 u124 124),Z4028⟩,⟨Z1259,Z2262,Z3488,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4138,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1323 82),(R (R Z2323 u111 111) u125 125),Z3589⟩,⟨Z522,(R u96 Z1539 96),(R u34 (R u18 Z2551 18) 34),Z3826⟩,⟨(R u18 (R u1 Z833 1) 18),Z1892,Z2788,Z3953⟩,⟨Z1072,(R u98 Z2151 98),(R Z3200 u61 61),Z4052⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4158,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u123 Z1377 123),Z2342,Z3647⟩,⟨Z565,(R u34 (R u1 Z1669 1) 34),(R u123 Z2622 123),Z3863⟩,⟨(R u82 Z912 82),Z1958,Z2912,Z3994⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),(R Z2193 u59 59),(R u63 (R u60 Z3269 60) 63),Z4083⟩⟩,⟨⟨(R u1 Z411 1),Z1447,Z2368,Z3724⟩,⟨(R u79 Z645 79),Z1746,(R Z2697 u124 124),Z3885⟩,⟨Z951,(R u40 (R u8 Z2027 8) 40),(R u60 Z2968 60),Z4012⟩,⟨(R u96 Z1217 96),(R u60 Z2229 60),Z3341,Z4103⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1499 u95 95) u125 125),(R u40 Z2446 40),Z3774⟩,⟨Z678,(R u98 Z1828 98),(R (R Z2748 u119 119) u125 125),Z3934⟩,⟨Z1025,Z2100,(R u127 (R u123 Z3061 123) 127),Z4033⟩,⟨Z1268,(R Z2273 u124 124),Z3500,Z4120⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
