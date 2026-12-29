import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2538712 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 119858981978166) (lf 90119) (lf 90119)) (lf 133603213631667) (lf 14430134423) (lf 3227907)) (node (node (lf 10403094675) (lf 16108003440) (lf 10403094675) (lf 10403094675)) (lf 4094009373) (lf 1053968771944571042) (lf 3178821)) (node (lf 1417379) (lf 14564270279) (lf 62129722712109) (lf 3391859)) (node (lf 6862972516324592599178) (lf 132505178595533) (lf 139104933028083) (lf 16643981336))) (node (node (node (lf 10134560903) (lf 128655343566906) (lf 10134560903) (lf 10134560903)) (lf 16443220149) (lf 1117012018962530504) (lf 3391773)) (node (node (lf 30238247673875) (lf 133057014022256) (lf 30238247673875) (lf 30238247673875)) (lf 4228309039) (lf 1612345848116297798) (lf 3490127)) (node (lf 56628540137479) (lf 58829979607051) (lf 139104396091597) (lf 3539321)) (node (lf 12685025453) (lf 102157552558725185994768402) (lf 1990887) (lf 16241279004))) (node (node (node (lf 352267) (lf 117661569302606) (lf 352267) (lf 352267)) (lf 12282388631) (lf 990912328639266970) (lf 3326251)) (node (lf 1269787) (lf 1745101) (lf 66528037642281) (lf 3539291)) (node (lf 7046832169) (lf 5436448843) (lf 132507057660081) (lf 196624)) (node (lf 11745444006) (lf 7852433491) (lf 16712114393) (lf 1876003))) (node (node (node (lf 5301739531) (lf 133055269191766) (lf 5301739531) (lf 5301739531)) (lf 103916399648923) (lf 16980353229) (lf 3522871)) (node (lf 10478164998020038606860) (lf 118210990497927) (lf 1630362445917470794) (lf 3441003)) (node (lf 58827831877675) (lf 12322848423588720623686) (lf 16443662547) (lf 229400)) (node (lf 131953275011240) (lf 52232775721031) (lf 139104597278908) (lf 11677491246)))) (node (node (node (node (lf 1138823) (lf 128655075131446) (lf 1138823) (lf 1138823)) (lf 8929061900174174208146) (lf 66526426882133) (lf 3326211)) (node (node (lf 14161207443) (lf 16644874360) (lf 14161207443) (lf 14161207443)) (lf 68723570745373) (lf 827491) (lf 3293509)) (node (lf 1876137) (lf 14027399305) (lf 68727060930637) (lf 3539315)) (node (lf 8633913991695749628042) (lf 16174948557) (lf 134706483601589) (lf 11677319196))) (node (node (node (lf 13355901063) (lf 138550948364346) (lf 13355901063) (lf 13355901063)) (lf 34638307581975) (lf 52232909905995) (lf 3195173)) (node (node (lf 47832446984211) (lf 138554706460786) (lf 47832446984211) (lf 47832446984211)) (lf 1441222253663977520) (lf 15638257891) (lf 3342675)) (node (lf 96218610196615) (lf 129206509478091) (lf 9298226494919463764140) (lf 3391869)) (node (lf 8707709976289488486540) (lf 118211795902611) (lf 1892535) (lf 11678277678))) (node (node (node (lf 11476770955) (lf 126457662455886) (lf 11476770955) (lf 11476770955)) (lf 136901614297257) (lf 1810525) (lf 3440943)) (node (lf 50031738724379) (lf 1630279) (lf 132506789404873) (lf 3309923)) (node (lf 12416524455) (lf 7315529805) (lf 132506990543024) (lf 12214255632)) (node (lf 3288719377) (lf 14832804051) (lf 1121530463204868280) (lf 15704342563))) (node (node (node (lf 5301985287) (lf 15369715802) (lf 5301985287) (lf 5301985287)) (lf 103366643826858) (lf 6376054863) (lf 3473723)) (node (lf 1335331) (lf 1035945575865450695) (lf 130307900334283) (lf 3178861)) (node (lf 58827831861259) (lf 13960339658) (lf 1099011914909499570) (lf 12214255640)) (node (lf 32439150206995) (lf 12617996333166656897094) (lf 1056831) (lf 11677769774)))) (node (node (node (node (lf 1335435) (lf 138550679928886) (lf 1335435) (lf 1335435)) (lf 7852236853) (lf 66526426882073) (lf 3482023)) (node (node (lf 1220629) (lf 131956831289446) (lf 1220629) (lf 1220629)) (lf 103916332548268) (lf 1876195) (lf 3424585)) (node (lf 1026919682631073954) (lf 8560262142083443769480) (lf 110016382146554406048989228) (lf 3342709)) (node (lf 4094042157) (lf 50033618231379) (lf 9298276040563618513076) (lf 13825064988))) (node (node (node (lf 22541129293831) (lf 827459) (lf 22541129293831) (lf 22541129293831)) (lf 11437260579116744491030) (lf 12765570287955625000986) (lf 3326245)) (node (lf 14429642887) (lf 614467) (lf 1044962122311188646) (lf 3473751)) (node (lf 127005875364007) (lf 120410416439435) (lf 62129722695729) (lf 3539325)) (node (lf 3288719399) (lf 120410953375891) (lf 70926621122649) (lf 12483584058))) (node (node (node (lf 13624500363) (lf 136353267253326) (lf 13624500363) (lf 13624500363)) (lf 1531963) (lf 68725718556701) (lf 3277107)) (node (lf 12550627467) (lf 47834057990151) (lf 132506789159081) (lf 3424615)) (node (lf 15637815465) (lf 14832738507) (lf 64329148555315) (lf 14630469648)) (node (lf 3288670225) (lf 16443449557) (lf 14020102025498824769596) (lf 16241279011))) (node (node (node (lf 1204243) (lf 133055537627226) (lf 1204243) (lf 1204243)) (lf 1548349) (lf 1777873) (lf 3350935)) (node (lf 811043) (lf 1035945575865442438) (lf 129758144512202) (lf 3285391)) (node (lf 96218878664843) (lf 62127843434573) (lf 66528306159669) (lf 14362001432)) (node (lf 63225878470707) (lf 12617996332616565440534) (lf 8658067569) (lf 131953073193006)))) (node (node (node (node (lf 188423) (lf 119859250413626) (lf 188423) (lf 188423)) (lf 16443154611) (lf 14564384969) (lf 3457297)) (node (node (lf 46731190542357) (lf 131957099724906) (lf 46731190542357) (lf 46731190542357)) (lf 516155) (lf 1892455) (lf 3359055)) (node (lf 56628540153895) (lf 58829979623499) (lf 132507057873101) (lf 3424633)) (node (lf 90673421238059478307651596) (lf 63228026216531) (lf 2040051) (lf 1875996))) (node (node (node (lf 13423149193) (lf 16107044931) (lf 13423149193) (lf 13423149193)) (lf 101717107859607) (lf 121510733439131) (lf 3522857)) (node (lf 48929945346069) (lf 11953940565911115726914) (lf 62129454243881) (lf 3391835)) (node (lf 8486322024707295297670) (lf 1053955576194228362) (lf 13577380161132188794928) (lf 3441023)) (node (lf 96768768688294) (lf 1089990970819895442) (lf 1693423836756607080) (lf 14362001443))) (node (node (node (lf 42333143965709) (lf 15369683030) (lf 42333143965709) (lf 42333143965709)) (lf 11584834534455804051482) (lf 16980353243) (lf 3408183)) (node (lf 981886983751221386) (lf 98531217785703672605851654) (lf 8855486620552901755048) (lf 3211625)) (node (lf 1400875) (lf 15906611405) (lf 1666395641519816754) (lf 16107044880)) (node (lf 132503030849705) (lf 9003002018649834406036) (lf 139104664395965) (lf 16912449571))) (node (node (node (lf 3422773267) (lf 15436914790) (lf 3422773267) (lf 3422773267)) (lf 8389107771) (lf 106993846205060452603936802) (lf 3473729)) (node (lf 1859747) (lf 7047159881) (lf 129207784521898) (lf 3457393)) (node (lf 102816082649227) (lf 62127843434513) (lf 68727597867061) (lf 15435874328)) (node (lf 92487031319405306755432466) (lf 119311441649815) (lf 1056881) (lf 102266795671606))))) (node (node (node (node (node (lf 548871) (lf 12214640694) (lf 548871) (lf 548871)) (lf 133603213598867) (lf 14430036119) (lf 3260675)) (node (node (lf 12013707411) (lf 16241279077) (lf 12013707411) (lf 12013707411)) (lf 8389107757) (lf 1089997568963535010) (lf 3195205)) (node (lf 1482915) (lf 15638012103) (lf 68726792478797) (lf 3424627)) (node (lf 8633913991695816810658) (lf 14027448521) (lf 136905641320661) (lf 16912449560))) (node (node (node (lf 11208302727) (lf 131953878499386) (lf 11208302727) (lf 11208302727)) (lf 9002857885867424759956) (lf 1794139) (lf 3490077)) (node (node (lf 47830433718291) (lf 136355548954736) (lf 47830433718291) (lf 47830433718291)) (lf 175926021685296) (lf 1612345848116297766) (lf 3539279)) (node (lf 88858040197222780681601030) (lf 99739700883462732043010058) (lf 139104396091565) (lf 3187075)) (node (lf 11879686285) (lf 102158438020455122562727954) (lf 1990871) (lf 16643981340))) (node (node (node (lf 614411) (lf 119860592590926) (lf 614411) (lf 614411)) (lf 12282290327) (lf 120960977617050) (lf 3391789)) (node (lf 50029725442067) (lf 1876173) (lf 108807456308923179341512744) (lf 3318163)) (node (lf 7046766601) (lf 6241755211) (lf 132506789224625) (lf 229392)) (node (lf 1450033) (lf 7852466261) (lf 16712016089) (lf 1335397))) (node (node (node (lf 5301739527) (lf 136353804124246) (lf 5301739527) (lf 5301739527)) (lf 103916399583387) (lf 1135028616763703500) (lf 3359035)) (node (lf 10478164998020038557708) (lf 127008023109831) (lf 1630362445917470762) (lf 3457387)) (node (lf 32438747488267) (lf 114912858300615) (lf 16309313747) (lf 286744)) (node (lf 1466419) (lf 52232775720983) (lf 139104060407996) (lf 113261375242286)))) (node (node (node (node (lf 1204359) (lf 131953610063926) (lf 1204359) (lf 1204359)) (lf 1482805) (lf 48934106603545) (lf 3350935)) (node (node (lf 12013756563) (lf 16912449637) (lf 12013756563) (lf 12013756563)) (lf 95509714816837451367415836) (lf 860261) (lf 3342661)) (node (lf 1482925) (lf 15638143177) (lf 68727060930605) (lf 3178869)) (node (lf 3288703019) (lf 16174948553) (lf 139104933028053) (lf 12214255644))) (node (node (node (lf 13356032135) (lf 13825065027) (lf 13356032135) (lf 13356032135)) (lf 1396149973036711974) (lf 52232909905947) (lf 3227941)) (node (node (lf 12282159251) (lf 138555109113976) (lf 12282159251) (lf 12282159251)) (lf 175930450886704) (lf 15638257863) (lf 3359063)) (node (lf 127005338443943) (lf 129207314784459) (lf 9298240007367613317292) (lf 3416479)) (node (lf 1433647) (lf 133605361361107) (lf 1761463) (lf 12214255651))) (node (node (node (lf 13624254603) (lf 128656685744206) (lf 13624254603) (lf 13624254603)) (lf 101717040857256) (lf 51133398294557) (lf 3522863)) (node (lf 10404224881745549475850) (lf 47834058006599) (lf 132506789404841) (lf 3342691)) (node (lf 15637749927) (lf 7315628109) (lf 132506722107568) (lf 12482723856)) (node (lf 7583703087) (lf 16443416787) (lf 2072701) (lf 15704809578))) (node (node (node (lf 3288473613) (lf 126458467762266) (lf 3288473613) (lf 3288473613)) (lf 103366643826842) (lf 14832836817) (lf 3506491)) (node (lf 319523) (lf 963883583378350214) (lf 130307900334251) (lf 3244397)) (node (lf 90067113590792198824411146) (lf 13960339654) (lf 2007157) (lf 12482723864)) (node (lf 63225878454323) (lf 12617996333166656897046) (lf 778303) (lf 15369355310)))) (node (node (node (node (lf 1335443) (lf 12482797626) (lf 1335443) (lf 1335443)) (lf 11363716799950764785684) (lf 66526426865689) (lf 3514795)) (node (node (lf 15944596496403) (lf 133056342933606) (lf 15944596496403) (lf 15944596496403)) (lf 138551150198964) (lf 1908965) (lf 3244363)) (node (lf 1368103) (lf 1663051) (lf 110016824868412175078228012) (lf 3252619)) (node (lf 7315267629) (lf 63227757764691) (lf 9150688575524852891828) (lf 14362001436))) (node (node (node (lf 22541666230281) (lf 1876035) (lf 22541666230281) (lf 22541666230281)) (lf 101717107957927) (lf 12765570287955624935450) (lf 3162407)) (node (lf 14429905047) (lf 680003) (lf 1908841) (lf 3490135)) (node (lf 127005338427527) (lf 129206509461643) (lf 62129722499121) (lf 3359103)) (node (lf 3154468903) (lf 133605361344659) (lf 66528306077785) (lf 548899))) (node (node (node (lf 15944059559947) (lf 138552290541646) (lf 15944059559947) (lf 15944059559947)) (lf 33539064487979) (lf 68725718491165) (lf 3309875)) (node (lf 14698111115) (lf 56630151012359) (lf 136904835670185) (lf 3457383)) (node (lf 12416524425) (lf 15906480331) (lf 64329148424243) (lf 1875984)) (node (lf 7583703081) (lf 14564368533) (lf 14020102025498287898684) (lf 16241680498))) (node (node (node (lf 1812127763) (lf 136354072559706) (lf 1812127763) (lf 1812127763)) (lf 4094124085) (lf 14765719760) (lf 3375425)) (node (lf 1368227) (lf 1646665) (lf 129758144512170) (lf 3375473)) (node (lf 129204361732267) (lf 44535523155985) (lf 68727329415253) (lf 14630469656)) (node (lf 63225610002451) (lf 119311441748167) (lf 1056893) (lf 133052584837166)))) (node (node (node (node (lf 319495) (lf 12483076154) (lf 319495) (lf 319495)) (lf 12685090997) (lf 16711885015) (lf 3424537)) (node (node (lf 12080816274) (lf 133056611369066) (lf 12080816274) (lf 12080816274)) (lf 516151) (lf 57731273482311) (lf 3408207)) (node (lf 30239724199943) (lf 58829979639883) (lf 132507057873069) (lf 3449251)) (node (lf 11879686315) (lf 50033618214931) (lf 2040039) (lf 15435874332))) (node (node (node (lf 1138699) (lf 16241279043) (lf 1138699) (lf 1138699)) (lf 12416639127) (lf 121510733373595) (lf 3162411)) (node (lf 48929945346057) (lf 1679561) (lf 66527500755017) (lf 3440987)) (node (lf 1384489) (lf 1053962173263995018) (lf 13577380161131920359472) (lf 3473791)) (node (lf 96768768688294) (lf 1089990970954113170) (lf 1693423836756607064) (lf 14362632278))) (node (node (node (lf 11543879818) (lf 126458199326806) (lf 11543879818) (lf 11543879818)) (lf 11584834534455803985946) (lf 139103053766869) (lf 3424567)) (node (lf 51129237069845) (lf 118211393167559) (lf 9150634525732254580904) (lf 3342697)) (node (lf 32438747504683) (lf 8707854109071898132620) (lf 1666395641519685682) (lf 16241278992)) (node (lf 97318457409704) (lf 1761367) (lf 139104127525053) (lf 16912769148))) (node (node (node (lf 5570256915) (lf 15704342629) (lf 5570256915) (lf 5570256915)) (lf 68723570860061) (lf 106994141352965631956762658) (lf 3506497)) (node (lf 434221) (lf 7047028745) (lf 1941613) (lf 3482023)) (node (lf 129205167055019) (lf 62127843418129) (lf 66528305913909) (lf 15704342552)) (node (lf 102816619602099) (lf 14564384919) (lf 3162371) (lf 12214362166))))) (node (node (node (node (node (lf 548883) (lf 15369420854) (lf 548883) (lf 548883)) (lf 6863008549520194945170) (lf 972895731106496662) (lf 3285391)) (node (node (lf 10403111059) (lf 16242221170) (lf 10403111059) (lf 10403111059)) (lf 8389107741) (lf 1089999767986790562) (lf 3227973)) (node (lf 1417385) (lf 14564335817) (lf 68726792478765) (lf 3473779)) (node (lf 8633859947400709554314) (lf 132505178595529) (lf 139104664576213) (lf 286748))) (node (node (node (lf 13355786375) (lf 133053390143546) (lf 13355786375) (lf 13355786375)) (lf 1499191) (lf 52233044189267) (lf 3522845)) (node (node (lf 30238247673863) (lf 138554572243056) (lf 30238247673863) (lf 30238247673863)) (lf 1441222253663977520) (lf 1612345848116068390) (lf 3162451)) (node (lf 88859811084653856798556166) (lf 99740291233316286277107722) (lf 139104127393965) (lf 3219847)) (node (lf 15906250925) (lf 120410953392339) (lf 1990839) (lf 16912449564))) (node (node (node (lf 5033517067) (lf 13825253454) (lf 5033517067) (lf 5033517067)) (lf 828762948696850582) (lf 120960977551514) (lf 3359023)) (node (lf 32437539397643) (lf 1876181) (lf 108807751488355205353373736) (lf 3514795)) (node (lf 10920940892388331929608) (lf 7315497035) (lf 132506990739664) (lf 1335312)) (node (lf 3288719405) (lf 7852499029) (lf 16711884985) (lf 15435874339))) (node (node (node (lf 5301985297) (lf 138552827412566) (lf 5301985297) (lf 5301985297)) (lf 102816351084699) (lf 6376087639) (lf 3391803)) (node (lf 1269911) (lf 118211393151111) (lf 1630362445917274154) (lf 3506539)) (node (lf 58827831894059) (lf 114363102478534) (lf 16309313715) (lf 1335320)) (node (lf 32439284441139) (lf 48934106488855) (lf 1139544861982818492) (lf 117659421818926)))) (node (node (node (node (lf 1335431) (lf 133053121708086) (lf 1335431) (lf 1335431)) (lf 4094074931) (lf 66526426882121) (lf 3416479)) (node (node (lf 14161240211) (lf 16913309820) (lf 14161240211) (lf 14161240211)) (lf 139100906021045) (lf 893029) (lf 3211591)) (node (lf 1876141) (lf 14564270217) (lf 62129722466349) (lf 3277173)) (node (lf 3020251149) (lf 1080978823360118984) (lf 139104933028021) (lf 12482723868))) (node (node (node (lf 891803995751907463) (lf 14362001475) (lf 891803995751907463) (lf 891803995751907463)) (lf 1396149973036711958) (lf 50033349713947) (lf 3260709)) (node (lf 14429642899) (lf 175930450870320) (lf 15504007335) (lf 3408215)) (node (lf 100616656707719) (lf 120410282221707) (lf 1974385) (lf 3441021)) (node (lf 26941189349415) (lf 120410819158163) (lf 1117025763931635894) (lf 12215148598))) (node (node (node (lf 11476885643) (lf 131955220676686) (lf 11476885643) (lf 11476885643)) (lf 136351858475188) (lf 51133398229021) (lf 3162419)) (node (lf 12550627475) (lf 56630151028807) (lf 136905372803273) (lf 3359079)) (node (lf 12416589993) (lf 100344827939109294114947084) (lf 1085497268139327664) (lf 13825064976)) (node (lf 3288702993) (lf 14295916693) (lf 14020102025498824900700) (lf 16107044899))) (node (node (node (lf 5435957257) (lf 128657491050586) (lf 5435957257) (lf 5435957257)) (lf 103366643761306) (lf 1810649) (lf 3522875)) (node (lf 352291) (lf 1035941177416278150) (lf 130307900137643) (lf 3309933)) (node (lf 90068884478223274941366282) (lf 13893189830) (lf 68727597867123) (lf 548888)) (node (lf 63225475784723) (lf 12617969311018801217558) (lf 210015311609918) (lf 126455514972206)))) (node (node (node (node (lf 89070240874630) (lf 113262180548666) (lf 89070240874630) (lf 89070240874630)) (lf 12416622771) (lf 66526426767385) (lf 3547567)) (node (node (lf 46732801122323) (lf 136354877866086) (lf 46732801122323) (lf 46732801122323)) (lf 138551150198956) (lf 1941733) (lf 3342667)) (node (lf 30239724216359) (lf 50033081294923) (lf 110016824881924623227781164) (lf 3375481)) (node (lf 7315365933) (lf 63228026200147) (lf 9298262528114529304756) (lf 14630469660))) (node (node (node (lf 40133852274697) (lf 15435874371) (lf 40133852274697) (lf 40133852274697)) (lf 101717107957911) (lf 12765570287405265141786) (lf 3211559)) (node (lf 963870385950048390) (lf 811075) (lf 66528037642343) (lf 3539287)) (node (lf 8486322024707362447522) (lf 129207314768011) (lf 13577380161132188991568) (lf 3383707)) (node (lf 11142112670088899674150) (lf 981902380739747986) (lf 70926621024345) (lf 13825064995))) (node (node (node (lf 24740957888523) (lf 119861129461846) (lf 24740957888523) (lf 24740957888523)) (lf 32439015923739) (lf 14832853205) (lf 3391797)) (node (lf 14698373275) (lf 56630687883271) (lf 9150666052579048063176) (lf 3506535)) (node (lf 15637881001) (lf 14832771277) (lf 63228563054643) (lf 15435874320)) (node (lf 7583703057) (lf 16443482325) (lf 139104664527069) (lf 16643981347))) (node (node (node (lf 3422740499) (lf 138553095848026) (lf 3422740499) (lf 3422740499)) (lf 4094124077) (lf 1859683) (lf 3408193)) (node (lf 1400995) (lf 5973286983) (lf 129758144315562) (lf 3408241)) (node (lf 102815948431499) (lf 62127843434569) (lf 68727329415221) (lf 827416)) (node (lf 63225878437907) (lf 14564384979) (lf 8658034801) (lf 136351119769646)))) (node (node (node (node (lf 581639) (lf 15369453626) (lf 581639) (lf 581639)) (lf 16443187381) (lf 16711885013) (lf 3522841)) (node (node (lf 14228299922) (lf 136355146301546) (lf 14228299922) (lf 14228299922)) (lf 516143) (lf 57731273482279) (lf 3440975)) (node (lf 56628540203047) (lf 50033081278475) (lf 139104127639757) (lf 3473785)) (node (lf 12684992683) (lf 63227757748243) (lf 2040023) (lf 15704342556))) (node (node (node (lf 2885787659) (lf 16643981379) (lf 2885787659) (lf 2885787659)) (lf 100617327796375) (lf 120410684874907) (lf 3244331)) (node (lf 1261056275853262868) (lf 1745097) (lf 66527500754985) (lf 3473755)) (node (lf 3288670247) (lf 1053962173398212746) (lf 132507057856721) (lf 3506559)) (node (lf 11812593834) (lf 1744981) (lf 1693423836756508760) (lf 14630469667))) (node (node (node (lf 13691363466) (lf 128657222615126) (lf 13691363466) (lf 13691363466)) (lf 11584834533905444192282) (lf 139103053766861) (lf 3473719)) (node (lf 10478020865789331144716) (lf 127007486189767) (lf 9150666052578913616040) (lf 3359083)) (node (lf 58827026571307) (lf 1695823) (lf 1666395090623021106) (lf 16643981328)) (node (lf 131953275027628) (lf 52232775721043) (lf 139104597410012) (lf 100067235512366))) (node (node (node (lf 5570453523) (lf 15705350250) (lf 5570453523) (lf 5570453523)) (lf 4094074909) (lf 106994141370980030466244642) (lf 3522881)) (node (lf 10773348927599370633250) (lf 99135754527527676485877768) (lf 68727060930667) (lf 3539313)) (node (lf 129204361715851) (lf 62127843385361) (lf 112434676543674628493180980) (lf 16107044888)) (node (lf 133603213615283) (lf 14430134471) (lf 3187075) (lf 113261912113206))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126456051843126) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8929043885775664726162) (lf 1777753) (lf 3293443)) (node (node (lf 12013723795) (lf 16643981413) (lf 12013723795) (lf 12013723795)) (lf 68723570810909) (lf 1876069) (lf 3260741)) (node (lf 1482921) (lf 15638077641) (lf 59930564993069) (lf 3506547)) (node (lf 8633913990596238000266) (lf 16174948559) (lf 139104664576181) (lf 1335324))) (node (node (node (lf 11208417415) (lf 136351925076026) (lf 11208417415) (lf 11208417415)) (lf 30239992635415) (lf 51133398278171) (lf 3178789)) (node (node (lf 47832447000599) (lf 136355683172466) (lf 47832447000599) (lf 47832447000599)) (lf 175930450886716) (lf 1612345298024710182) (lf 3277139)) (node (lf 100617059377319) (lf 120410416455883) (lf 8855504637150434525356) (lf 3375485)) (node (lf 15906349229) (lf 133605092925651) (lf 1892567) (lf 11677319203))) (node (node (node (lf 10403029131) (lf 15369617486) (lf 10403029131) (lf 10403029131)) (lf 136901614297269) (lf 120410617757850) (lf 3408175)) (node (lf 50029725442059) (lf 125358554317000) (lf 136905372803303) (lf 3162467)) (node (lf 11879653543) (lf 6241787981) (lf 132506990739632) (lf 11677319184)) (node (lf 3288719401) (lf 14564368595) (lf 136905641238745) (lf 15436374118))) (node (node (node (lf 5301985291) (lf 14630559834) (lf 5301985291) (lf 5301985291)) (lf 846779546229620890) (lf 6376087631) (lf 3440955)) (node (lf 1261718) (lf 127007486173319) (lf 1630361895557480490) (lf 3539307)) (node (lf 58827026554891) (lf 114363102478534) (lf 16309182643) (lf 11677319192)) (node (lf 63225610018867) (lf 52232641470487) (lf 1056863) (lf 119858445107246)))) (node (node (node (node (lf 1204363) (lf 136351656640566) (lf 1204363) (lf 1204363)) (lf 7852171315) (lf 48934106505241) (lf 3449251)) (node (node (lf 14161436819) (lf 128658296356966) (lf 14161436819) (lf 14161436819)) (lf 139100906021037) (lf 958565) (lf 3342663)) (node (lf 1876149) (lf 15638012041) (lf 68726792233005) (lf 3309941)) (node (lf 7315234859) (lf 1728595) (lf 139104664330421) (lf 548892))) (node (node (node (lf 13745036271623) (lf 14630469699) (lf 13745036271623) (lf 13745036271623)) (lf 1396149973036613654) (lf 12765570287955625001034) (lf 3309861)) (node (lf 12282159239) (lf 581699) (lf 15503777959) (lf 3424599)) (node (lf 100617059360903) (lf 129207314800843) (lf 62129722695761) (lf 3506557)) (node (lf 3288719403) (lf 133605361377491) (lf 2039929) (lf 12482723875))) (node (node (node (lf 13624369291) (lf 133054732320846) (lf 13624369291) (lf 13624369291)) (lf 136351858475176) (lf 68725718605853) (lf 3195187)) (node (lf 14698111123) (lf 56630687948871) (lf 136905372803241) (lf 3408231)) (node (lf 11879653513) (lf 14027432139) (lf 1990771) (lf 14362001424)) (node (lf 7583703085) (lf 14832836821) (lf 14020102025498824900668) (lf 16107462768))) (node (node (node (lf 10035389090457605734408) (lf 131956025983066) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 102816283967642) (lf 1810641) (lf 3277117)) (node (lf 417827) (lf 1035945575462789254) (lf 129207851638955) (lf 3342701)) (node (lf 102816082665643) (lf 1712209) (lf 66528306159701) (lf 13825064984)) (node (lf 32439284424723) (lf 12617996333166656798742) (lf 8658067577) (lf 128654538260526)))) (node (node (node (node (lf 1105927) (lf 117660227125306) (lf 1105927) (lf 1105927)) (lf 12685058227) (lf 14564384981) (lf 3383707)) (node (node (lf 29139004497941) (lf 138553901154406) (lf 29139004497941) (lf 29139004497941)) (lf 138551150149804) (lf 2007269) (lf 3440973)) (node (lf 56628003282983) (lf 58829174317131) (lf 139104396091627) (lf 3408249)) (node (lf 7315234829) (lf 63227623530515) (lf 9298276040562678857908) (lf 827420))) (node (node (node (lf 11275411590) (lf 15704342595) (lf 11275411590) (lf 11275411590)) (lf 12416639155) (lf 121510733439179) (lf 3424553)) (node (lf 13745439023113) (lf 630857) (lf 62129454243913) (lf 3359067)) (node (lf 8486322021408760414342) (lf 981897982156300426) (lf 13577380161132188991536) (lf 3408255)) (node (lf 97318524510375) (lf 1089988771796639890) (lf 13872528070710125199448) (lf 13825761358))) (node (node (node (lf 24740957921293) (lf 14362124374) (lf 24740957921293) (lf 24740957921293)) (lf 11584834534455804051498) (lf 14832853197) (lf 3359031)) (node (lf 120409073868939) (lf 98530627489893313900199942) (lf 9150666052579048063144) (lf 3539303)) (node (lf 8560118009301034123400) (lf 15906513101) (lf 1666395641519816786) (lf 15704342544)) (node (lf 132503030849709) (lf 14832803989) (lf 139104664527037) (lf 16644333688))) (node (node (node (lf 5570224147) (lf 15435874405) (lf 5570224147) (lf 5570224147)) (lf 4094124061) (lf 63229100089443) (lf 3440961)) (node (lf 1466531) (lf 7047028807) (lf 1062978719843958954) (lf 3441009)) (node (lf 129205167038635) (lf 44535523123217) (lf 68727597867093) (lf 1875992)) (node (lf 92484965266054652776169490) (lf 14564384967) (lf 1056889) (lf 138550143057966)))) (node (node (node (node (lf 2617434119) (lf 126456320278586) (lf 2617434119) (lf 2617434119)) (lf 12685058197) (lf 16711885001) (lf 3244315)) (node (node (lf 1237015) (lf 138554169589866) (lf 1237015) (lf 1237015)) (lf 4228341815) (lf 57731273252903) (lf 3457359)) (node (lf 56628003266567) (lf 58829174300683) (lf 139104127639725) (lf 3506553)) (node (lf 15906218155) (lf 63228026183699) (lf 2039991) (lf 16107044892))) (node (node (node (lf 221195) (lf 16912449603) (lf 221195) (lf 221195)) (lf 12282388647) (lf 120960977617098) (lf 3309867)) (node (lf 1261056275853262856) (lf 1876169) (lf 66528037642313) (lf 3490139)) (node (lf 7046766631) (lf 1679437) (lf 132507057856689) (lf 3539327)) (node (lf 11812593830) (lf 6241820755) (lf 16712114409) (lf 14631067738))) (node (node (node (lf 3154255883) (lf 131955757547606) (lf 3154255883) (lf 3154255883)) (lf 103916399648939) (lf 16980353237) (lf 3506487)) (node (lf 10478164998020038606868) (lf 113812943986823) (lf 1925227) (lf 3391851)) (node (lf 32438613270539) (lf 5436465227) (lf 16443662563) (lf 16912449552)) (node (lf 131953275027624) (lf 48934106587159) (lf 139104597409980) (lf 102266258800686))) (node (node (node (lf 10134659219) (lf 16107044965) (lf 10134659219) (lf 10134659219)) (lf 8389107765) (lf 133606435250403) (lf 3547567)) (node (lf 1384611) (lf 14027399367) (lf 62129722712141) (lf 3359091)) (node (lf 129205167022219) (lf 14027448525) (lf 112434676557187076642734132) (lf 16241279000)) (node (lf 102816619585683) (lf 118211661586583) (lf 3195139) (lf 117659958689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1a289c48d0a25 0x1282456c1d50396 0x128a457c2af056a 0xb1a458c0eb01e2) (w 0xdbc1b448b3860a 0xdb417f8368916b 0x22e6456853a916f 0x19cc366c7350d99)) (q (w 0x22f639a86729177 0xaac33ec6150cf9 0x230638d8718917f 0x23162dc88c38cee) (w 0x1c6c37b48c78556 0xaaa465c7191193 0xc1c1b548cd83aa 0x234639a8644919f))) (q (q (w 0x234e14e829b0fb9 0x17b246ac4b50b6d 0x1c5246bc6170e66 0x1cd439948d98e6a) (w 0x2376366871491b7 0x18ba46fc7350cc5 0xae407e86890d86 0x238e30886d291c3)) (q (w 0x236c38a48e5894e 0x239e46a85ed11b7 0x1912474c7150b71 0x236432b4645917a) (w 0x23b6197843e91d7 0x22ca477c2e506d9 0x23ce1b588f1869e 0x1bca47ac34f06d5)))) (q (q (q (w 0x1c7a47bc7330e6a 0x5ec0e048f98c26 0x23f608e81b491f7 0x17b247fc1cb0555) (w 0x185439f49018e7a 0x9dc3cf49038bda 0x241e164836a920b 0x242614c829b0ff1)) (q (w 0x22e2479c8f306d9 0xa643ef490b896a 0x80c00a490d853a 0x1c8c326490f81ee) (w 0x244605980e68c9b 0x14da489c2790549 0x12d448ac5bd1196 0xb1a48bc5ef09fa))) (q (q (w 0x246617f82ed0702 0x177a48dc1d70379 0x19ca48ec19d033e 0x145c2a2491f91be) (w 0x248e28b84f09243 0xaa2492c7bb0029 0x1bec34f49278532 0x24ae36286a09253)) (q (w 0x19d232dc60f0cb5 0xaa4496c7290e56 0x24c639a86b6925f 0x1992309c6130cd5) (w 0x184c35f46658e56 0x19ae3df80148c27 0x21923dfc9310e4d 0x52499c87508ca))))) (q (q (q (q (w 0x1ec400a49358fb6 0x24de1c182c68f63 0x24da49cc2e306c9 0x1ce42f6493788ae) (w 0x240e48186609277 0x24f6230845f058d 0x24fe22e83270889 0x2506233846910a9)) (q (w 0xb1a4a1c40306d9 0x1194400494586fe 0x119443449478ffe 0x34c00a494990b2) (w 0x11a43dd8855019e 0x1cd432b494b88ce 0x23e647c85ba929b 0x19ca4a7c8c30b75))) (q (q (w 0x254e1178951929a 0x255624a84970bb9 0x1aaa4abc71b0d5d 0x256e38a89598e6a) (w 0x524aec5bb07de 0x1bec39d47ad8f5a 0x192e30a864a92bf 0x1a7247cc8f90d65)) (q (w 0x258e1f7896192ae 0xb1a0b8c1710379 0x1cac394445d88ba 0x259e45e86aa92cb) (w 0x18b40fc86050ca1 0x21643dd81108c0b 0x25a634082b88f77 0x25ae24a84970bbd)))) (q (q (q (w 0x1f6e44687db0221 0x18c24b6c2430381 0x702305c0fd0c16 0xcc4222463182f2) (w 0x25c6044844292df 0x19aa4b9c0d501cd 0x25d606a80d1019a 0x13d24bbc0d101cd)) (q (w 0x11fc279497982f6 0x25ee067801488ff 0x1a624bec131037d 0x1cac35c497f8e6a) (w 0x10c44c1c6ad1303 0x261e171836a930b 0x24f44c4c2db06d5 0x26362fb88629317))) (q (q (w 0x263e42983871149 0x12944c8c8e30d61 0x26564a982a29327 0x1444cbc1310381) (w 0x26661b5836905de 0x266e449839910d5 0x267613c82770f49 0x17b415488bd0e65)) (q (w 0x1e6a4d0c285133f 0x20924d1c81f04ee 0x1fda4d2c7a104ee 0x227a4d3c789050a) (w 0x12924d4c79d050a 0x1ea400a49ab896a 0x1ede3db8014935b 0x152a4d7c1790379)))))) (q (q (q (q (q (w 0xc1c26d49199232 0x1cf24d8c5490a8e 0x7ec134473d8d8a 0xc14185854a9367) (w 0x26de30886f8936b 0x26e60ce81a709e9 0x26ee24a83570a55 0x1c544dec7350db9)) (q (w 0x14d446585bc937f 0x270e173836a9383 0x271630b866304b5 0x93612781070499) (w 0x6fa127c1c90555 0x1c6c38149c78386 0x1bfa4e5c6671393 0x273e33989cd8e6a))) (q (q (w 0x1b724e8c2e506d5 0x76a36ec2a7117a 0xb9401648bd829a 0x275649682a693a7) (w 0x1cac32c49d78ba2 0x276e38a85bc93b3 0x1c642e8860f0e59 0x217c2d188a08c1f)) (q (w 0x1d6c2d1874e93bb 0x278624a852893bf 0x278e2d385a31125 0x278c42d85a110c1) (w 0x13f425a89c093cb 0x86c13549c18bce 0x259438b49e7842a 0x27ae2dc85cd13d3)))) (q (q (q (w 0xa9a4f6c16f0379 0x247c12c49ef8ce6 0x6124f9c2a713e3 0x27d6135826f033a) (w 0x189c4fbc7230bf5 0x59c4fcc0fd000e 0x12cc2dc416782ba 0x27f62b785ba93f7)) (q (w 0x8b24ffc72b0e01 0x1c5432c85bb07c6 0x1bfc38086170c1a 0x16ea306c5eb0bce) (w 0xf9c1ee822d11d6 0x17ac2f3860d0ab6 0x15b42cd886287cf 0x18364f2886510b6))) (q (q (w 0x1bfe380872b0d9d 0x1c0644a85a710c5 0x1c042cd859d10b5 0x16642ce88608e03) (w 0x229c2d188629403 0x16944304a039402 0x168c4064a058ffe 0x1a502ca050b56)) (q (w 0x27922fdc5fd0bf6 0xbfc17745fd83e2 0xdb41b485a9140f 0x240078331016a) (w 0x282e4b286f49413 0xdaa504ca0901cd 0x25c40734a0d8052 0x34c5044971819e))))) (q (q (q (q (w 0x7c42b683e69413 0x28462b6855a941f 0x23ae11788eb0b79 0x281e1b68a0706d1) (w 0x7040df819b030d 0x285613882a69427 0x21c30b826b0ce6 0x9c11780b50cae)) (q (w 0x27c2f585e70226 0x3cc07a81c0942f 0x96a509ca131433 0x9e41538a1b923e) (w 0x4d250ec5eb0bce 0xc2401c413581e6 0x110a09ac13513a6 0x14422349d381aa))) (q (q (w 0x2886028826e943f 0xb1a511c1c30555 0xd942958a25870a 0x11141fe83a506b2) (w 0x7c412e43fd888e 0x18543364a278bd6 0x28a62b685d08c2b 0x28ae420859d10a1)) (q (w 0x39a516c32f09e1 0xcbc4774a2f815a 0x28ce04f80e69463 0x129a51ac0ab01cd) (w 0x12442414a37823a 0x184432e4a3981f2 0x13402784f89477 0x56427d84f2947b)))) (q (q (q (w 0x198c0ac825a947f 0xdb2331c6170382 0x67c1fe4a41865e 0x28e419784f909e2) (w 0x16f21fec5a70b46 0x145c2794a43896a 0x18463088678948b 0x702523c56b0bb9)) (q (w 0x6fa524c11302b2 0x9dc4f94a4b8056 0x6f24f9c5eb0bce 0x184437c4a4d82f6) (w 0x1782527c2ab0c23 0x27ca528c56b04e2 0x20543c88a5383e2 0x295e33982aa94ab))) (q (q (w 0x39a52cc5170bb9 0x16743ff4a5b8112 0x7c42ae4a5d8b3e 0x166c2cc848294bf) (w 0x16942d4848294c3 0x117622d845c94c7 0x299621c840101cd 0x8b2533c3d10b25)) (q (w 0x291a534c2a712a2 0x29ae2ab8a4789f6 0x19a4536c6fb0dc5 0x178c11085dc8cd3) (w 0x67c0d281bc94df 0x6740d081bc94e3 0x29d653885e314e7 0x4da53bc1470379))))))) (q (q (q (q (q (q (w 0x6f40e08147004e 0x284c02681c094f3 0x28ee51d86d294f7 0x26b253ec1f104b1) (w 0x96a53fc0151432 0x2a060b284e50cd2 0x1b7a541c4fb0bb9 0x196632c86df8e56)) (q (w 0x2a160738401088d 0x2a1e27d856b0bbd 0x19a612d866909c5 0xdaa544c3cb076d) (w 0x15042934a8b870a 0x1c0423b8a02951b 0x9c427d85e2951f 0x1c0c38d86e09523))) (q (q (w 0x1512381c55709c2 0x44c2584a938992 0x2a5e27d8544952b 0x1a9254cc3d50bc5) (w 0x2a6e34086a58e46 0x128254ec2b90742 0x15b44294a9f8966 0x25ee4bd88729543)) (q (w 0x11ca49bc455126d 0x2a9622c8aa3870e 0x27d2553c0cf0f61 0x23324fac26f01ea) (w 0x1d62466c5eb0bce 0x16f2554c7f10392 0x72c5544aab8822 0x22b45544aad8356)))) (q (q (q (w 0x2abe2f38a429553 0x9ba558c4fd0ba5 0xb741b54ab382b2 0x2ade01380e6956b) (w 0x1b4255cc4fd0a71 0xb8c1b64abb8e36 0x2afe22b82c6957b 0x6f2560c3cf058d)) (q (w 0x236434c4ac3809a 0x33c07346998b76 0x2b1608581e091b3 0x15142a4815109b5) (w 0x105c20c82c6958f 0x2b2e20f82c69593 0x1ae2566c301058d 0xf2416346b993b2))) (q (q (w 0x2b3e22a8abe93b3 0x772568c4110b75 0x19a20eec1df020a 0x6740dc41df8bd6) (w 0x78c13741b98342 0x29ae53584e08cd3 0x8ba569c04f06d1 0x70251dc4a51476)) (q (w 0xcd42234ad582fa 0x2b6653684e495af 0x251256dc30106d5 0x119449249458706) (w 0x1d9400a4add8cd6 0x211c23388688ecb 0x185c39385d295bf 0x1c4fb868095c3))))) (q (q (q (q (w 0xd401789f78572 0x2f405f80990126 0x7940f789f895c7 0x1764110859695cb) (w 0x214423388728b2f 0x3fe07f801495cf 0x2ba633584670f6d 0x1ff2575c38b058d)) (q (w 0x1dca576c80108ce 0x2102577c76f08ce 0x2bc64a0884308ca 0x2bce42c8469108d) (w 0x2bd63db84691249 0x177257bc1c30a99 0x11a442e4af987a2 0x11a43a64afb9096))) (q (q (w 0x11a43f24afd8e9e 0x11a44264aff8fc6 0x119440c4b0190be 0x3243c94b03902e) (w 0x4743f94b0590aa 0x8b411781f11126 0xaac33986170cae 0x21aa30bc5eb0bce)) (q (w 0x1f9a32bc85b08ca 0x1dca583c7e508ca 0x1de2584c77108ca 0x17ac1164b0b823a) (w 0x13f422785d2961b 0x11944374b0f8bce 0x12442404b1190be 0x2c4e18082ea8903)))) (q (q (q (w 0x17824f8c9f1124d 0x25441554b1588b2 0x181407e4951845a 0x111c1a884428c0b) (w 0x17b446d85ba962f 0x1cda58cc56d11b7 0x17b42178b1b9302 0x2c7e01980be963b)) (q (w 0x120e2d185a70905 0x7c421886b90459 0x27da35cc29f0732 0x1772590c315063a) (w 0x13c19c4b23834e 0xa9a592c443087e 0xa9a593c5f3050a 0x14a24a7c5f7129e))) (q (q (w 0x354135452986b2 0x139c12a855c9653 0x10bc57086b69657 0x2b8627e84e08d6f) (w 0x27da596c4c70a95 0x152a597c39b0722 0xaac2de81c30966 0x2b2e20e8aca9663)) (q (w 0x14a2575c38915d5 0x2cce2a58545034a 0x1b8e37186fb0d79 0x9a259ac4e7085e) (w 0x70259bc2190442 0xc4c1b44a7794ee 0x155c36287069673 0x14742784b3b8d7e)))))) (q (q (q (q (q (w 0x8b259fc329167b 0x9c413649039206 0x1fc428b87f69683 0x1e225a1c5f50bde) (w 0x1aca5a2c5cd089e 0x17b239ec5ed0e7a 0x1ca43958b478e6e 0x1ca439587369693)) (q (w 0x1a2e34582b88e6f 0x8a6253822907dd 0x12842f6895f0da5 0x16f2369c7f1096a) (w 0x1fc425a84a111ba 0x24b42e948dd8fda 0x2d2e1c3836892bf 0x13e2397c6c50e5d))) (q (q (w 0x16142af852b033e 0x1b143594b4d8582 0x17b439b85d2969f 0x81400781808e6f) (w 0x24f42f0821704be 0x15a427c819f0a56 0x81423a88dc840b 0x81616087eb0f52)) (q (w 0x1d9a3d4c0b501cd 0x1b1435983ef014e 0x237623382cf1202 0x17b412e86150e7d) (w 0x2d4e208876696a3 0x14d25aac455087d 0x12d45abc8d51196 0x2d125acc7ed0fe2)))) (q (q (q (w 0xb3c1b086a10e5e 0xdbc5ac83870fc6 0xc4c3f684fb08e6 0x1f9c2cc87f50fca) (w 0xf442b585a3160e 0x2d4c2c287f707aa 0x16643fa85a30fca 0x198633f86608d43)) (q (w 0x1d9c397c0a71205 0x1f945adc7dd168b 0x15a446981e30b46 0xe1c1b54b5d8b4a) (w 0x2d861b7853496bf 0x1f942d288d316b5 0x15a40f185a3160e 0x1044053895c96b7))) (q (q (w 0x2a8c3f182cf0ece 0x1fac3508b07169a 0x1f942d287dd0fda 0x15ac2cc87f50b46) (w 0x258a350c3d507a2 0x1d9c1b08411014e 0x2bfc167847306de 0x10fc189832f0fc6)) (q (w 0x1fb41e883d50d42 0x168c3f285a50fba 0x1f8a350c5990fea 0x81416482cf06da) (w 0x1fd43f285a50fda 0x8162d186a10b32 0x8a635686cf0451 0x113c39587290ba5))))) (q (q (q (q (w 0x9a413887890452 0x11d42b284eb11ba 0x1fdc16784fb16ba 0x1f942d287dd0a2e) (w 0xa7c46e42298b46 0x2d2c3f182290fbe 0x16943ee87ed040a 0x2c1c3f386a10fca)) (q (w 0x1fd43f28b530b46 0x276a102c5a30b32 0x13a45ad42298e6a 0x2d54102c6a1040a) (w 0x1f7c14f8b4489d7 0x78c22a844301aa 0x13a4197856915fe 0x1f94350820509d6))) (q (q (w 0x16842d285a30fba 0x2d0c2cc87f4840b 0x106c2394205840a 0x1a86210847289d7) (w 0xd5c1ac85a30b32 0x8163f58205058e 0x1ca61ac835708e5 0x17b246ec0d50fbd)) (q (w 0x1c8c34048f791ee 0x15dc23e82b90d8e 0x14d446a84a106ea 0x1b1437987150daa) (w 0xfa435586b30e6a 0x1282340c2cf096a 0x232429a46b3896a 0x1a041f483710d5e)))) (q (q (q (w 0x13e21b8c4b5059e 0x1a1415c46818626 0x232619983688d0b 0x1f8c57f8b5306e1) (w 0x14741ab83690fee 0x1fa43d387e106a6 0x1f943f684fb09be 0xdc63f887f51686)) (q (w 0x1bec38e8b530b79 0x11cc1b785350df2 0xdc416383c70792 0x153c3f587f1096a) (w 0x1fb4102838f09f6 0x2d0c2d187e50b42 0xa9a1b8c5990fea 0x1cd433988d3134e))) (q (q (w 0xb3c5a983e90d56 0xf245838aa30fc6 0x146416383ab078e 0x1fd45a183710a2e) (w 0x168c2cc87ed0fca 0x8141c785a10b4a 0x16042ee42058fd6 0xa7e14f88dc86e3)) (q (w 0x1aae4a2832906d1 0x17c43fb893d06e1 0x2a41f846f98fd6 0xb1a054cb2f1642) (w 0x115c21f46ab8d56 0x12dc45c48dd8656 0xe6c1c880191642 0x1cd437983e907de)))))))) (q (q (q (q (q (q (q (w 0x1ce438d86af0e66 0x1cec37d869f06c2 0x1a2415c439b859e 0x22e639d85ec8d13) (w 0xe041b4495d8df6 0x4fc26249638652 0xb1a5a1c4a1094e 0x2a6c15c496392c6)) (q (w 0x1afe36286be9537 0x1fc25a2c0d7088d 0x1b4c3f648e791ce 0x239e47387ec8da7) (w 0x1ccc39a86f31215 0x1cd63f887ed0bda 0x1d9c20889a7129d 0x2d56160838c969b))) (q (q (w 0x17725adc387158d 0x8044694b5d88b6 0x14419b4201921a 0x39a5b1c4f309e2) (w 0x2cc4694b658182 0x2da606a890c96cf 0x2c1c5b5c45511d9 0x2dbe22f85dc96db)) (q (w 0x17bc3fb8b718b0a 0x2dd62ee87f696e7 0x2d8c23a88d30da5 0x1f8c16782c10846) (w 0x78c12b4b778fda 0x13cc2b4866d02b2 0x1b4c39f84750cfe 0x1e243ef827b0bda)))) (q (q (q (w 0x1154221829f01aa 0x16943ee8b770fce 0x2dbc3fb85990fea 0x1f943f182cf040a) (w 0x2a2336c7ed0b46 0x12ec090831d062a 0x1a7c25084a706c2 0x1c6c37d86af0da2)) (q (w 0x234c2f687390e76 0x1f842118b6308ea 0x16943ee87e90f4e 0xef416085990fea) (w 0x168c3f287e3059e 0xd844ae869e8153 0x10fc2218313053e 0xdbc05487e708aa))) (q (q (w 0x1f8c167866d158e 0x16943ee87ed0fd6 0x8142cc85a30fca 0x1fd45a987e48153) (w 0x234a336c5a30b32 0x8a4399469f8b4a 0x19b434f82298bda 0x1fd43f687f1096a)) (q (w 0x2c6c218466d8b32 0x2d6c33646af8bda 0x166410287eb0152 0x19b604883d88153) (w 0xe6c391837512d1 0x1b4c2bb847d0d8e 0x1e9c3f085ed11ce 0x1fc43f682cf0fd2))))) (q (q (q (q (w 0x1b4649e85dc8737 0xe6e5a988d30735 0x1b4e3f1833f09be 0x1b4c399caeb158d) (w 0x1b443fb88dd0fce 0x1694102854f0d56 0x16643fa85a30fca 0x2a63f580a9058e)) (q (w 0x1fac57f8b6d0d55 0x1fc448587ec8da7 0xb3c1b0473986de 0x1c6c37b87388e77) (w 0xf5423985b90e32 0x1fc425a856b07a2 0xd3c35047198fda 0x1c6416383510e73))) (q (q (w 0x13c42cc87f50fd6 0x168c36980a90abe 0x1a641b04719840a 0xe1c3f182cf16a6) (w 0x1fac38c8ac706de 0x16643fa87e50fda 0x157c27883130ad6 0x8142d186d30152)) (q (w 0x2dcc39987f08153 0x16643fa80a90bea 0x1512054c2050fd6 0x1684054455f898e) (w 0x1be42fa87f48153 0x1b4e1b7890a8d33 0x822240c0f90901 0x3cc09c420981ee)))) (q (q (q (w 0x164e24b85928273 0x12122cac4970b29 0x3dc103448581f2 0x60607a8180840f) (w 0x61a0c1c0f50305 0x3d40c2418781ea 0x4de0798136830b 0x6222c8c4970b21)) (q (w 0x1254293418981ea 0x135e24984d68a4f 0x136226ac49309a9 0x124c26e44d98926) (w 0x14ae24a852a89bb 0x299a26dc49309b5 0x3e453046f9892e 0x1cce07c8a628e33))) (q (q (w 0x120a2cbc3d50b2d 0xa8414f448381f2 0x5b6076816c853f 0x130a46ac5f511a9) (w 0x123c2be44c38916 0xc9615883248afb 0x1312191c2b10645 0x123c2bf44c58916)) (q (w 0x7e607781f88aff 0x48a0fbc0ef03ed 0x123428a412381d6 0x144624685108a2b) (w 0xe821d1c2b30745 0x3b40b543a18566 0x496075812482d7 0xb5a16cc2af05b1)))))) (q (q (q (q (q (w 0x3c423d42d7855e 0x11e6078847888f7 0x2a3223ec0f108f9 0xa6448948e7892a) (w 0x298614d822a92bb 0x25ea50cca1914f1 0x3b40b3497b8fae 0x298e1588b2082cf)) (q (w 0x2682533c2b3165d 0x90c50b49a18be6 0x181e3038006942f 0x1a304c609000d) (w 0x180400345ff8bfe 0x1e30180068c03 0x3f2301c62701f9 0x18ac07e46278c52))) (q (q (w 0x18ae31680fc8c53 0x51207ec62f01f9 0x18e40a2462d8c6e 0x6663218198828b) (w 0xae2109c6550425 0x1a1c15c462f8d06 0xbf634882fc8573 0x17b21a6c6970699)) (q (w 0x1cac31045ed8e7e 0x66639581988c43 0x186a109c72b0425 0x1c6c316461b8e36) (w 0xbf638d82fc8c5b 0x188a30cc6fb0c31 0x19fc30e46238d8a 0x189633f86248c3b)))) (q (q (q (w 0x1b1a0a2c67f0289 0x1c8c31946378e46 0x18e6391863a8c67 0x17fa31dc7250c9d) (w 0x1c9431345ff8e4a 0x18be392862e8c4f 0x18a2300c7130c01 0x1c4c34246298e26)) (q (w 0x1e37880068c87 0xae2315c6f10c55 0x1b0c30342b98de2 0x193e36186888c0f) (w 0x1822320c6710c81 0x3cc00a46098ce2 0x40e081801481e7 0x5207cc0f90029))) (q (q (w 0x3d400a40e981d2 0x3de07b801481eb 0x52080c1010029 0x1f1c00a46558f86) (w 0x19fe3e980148ce3 0x52341c7cf0029 0x1f5c00a46858f0e 0x1a263e580148d0f)) (q (w 0x44200ac7450029 0x44088400d801a 0x4e00981108023 0x11e2088c2b508f5) (w 0xad423e4479856a 0x446244811088f7 0x11ea23cc48908f1 0x1244242447b8912))))) (q (q (q (q (w 0x121624b859688fb 0x25722cbc35711cd 0x17d448546918be6 0x1b0e00489988d2f) (w 0x128235cc4650d71 0x234c39a46c59322 0x2d8c1b785ef1546 0x16642b184730fea)) (q (w 0x2c1c36887f70b4a 0xf241d383c70796 0x8143f582c70756 0x2b1c1cd46c78152) (w 0x17bc195834f0fce 0x13c43fb8aff0fc6 0x1b443f286ab0fea 0x15842d185990ac6))) (q (q (w 0x1b1c160833f0b4a 0x81426f854f0fd6 0x1cea054c5a10152 0xe6e3f182058636) (w 0x13ec27e86d10fed 0x1fbc3f584b50a6a 0x260434d45638152 0xdbc1c3839a8d8f)) (q (w 0x41426d854a8de3 0x2b1c37dc9e1034a 0x24a437887348e27 0x1f9c3f28b071172) (w 0xdbc3fb85ef0fda 0x3407b471b88e6 0x158c3f847238022 0x1c961b783890ac7)))) (q (q (q (w 0xe6a395c277054d 0x2d1a1cdc36f06fe 0xc6c58e47359302 0x1cfe4f488d48e77) (w 0x1d1625d84bd11c1 0x19ca3c3c04d0309 0x181c32947c391ae 0x1f1e4ad83ea8ca7)) (q (w 0x1fc23e5c32706d1 0x1a661ab83890d32 0x1fbc1b786f10ac5 0x16643fa87e50152) (w 0x158e2d18b070fce 0x1bc646b8673164d 0x1fdc3c485690402 0x120422f83c907aa))) (q (q (w 0x168c58387eb058e 0x161438d42018152 0x168c05487ef07a2 0x1cba38dc5990fea) (w 0xf1c2b4876703c6 0x24a438d856308e6 0x1a7c46b88b90de6 0x1f743f684810402)) (q (w 0x1fac16387e50b4a 0x17dc05485a3160e 0x16f2100c5990fea 0x22b452745639182) (w 0xe1c3f886970e37 0x16643fa87ed06de 0x12d459887f08f9f 0x253433b87150b7a))))))) (q (q (q (q (q (q (w 0x29c0f1822d0cb6 0x101c1e887670ad2 0x12043f687cf08e6 0x16643fa85a30fca) (w 0x110c14f80a9164a 0x1fac16384550756 0x17dc2d287dd0402 0x299a100c5990fea)) (q (w 0x10bc0908375007e 0x1afc25285350866 0x235c4808abb0de6 0xc6c167869f1276) (w 0x1fc43f184fd096a 0xd5456383690fee 0x11241ac8351127a 0x1fb43d387e90fd6))) (q (q (w 0x1fd43f285a50fba 0x2c1c100833f0b32 0x2a43f787e70b46 0x24a41cd86a0853f) (w 0x1fb414f88d31172 0xb042cc87e50b4a 0x1f9c2d18b070402 0x2b1a054c0a90fde)) (q (w 0x1fdc3f8829f8a42 0x1fac34c85ef0bea 0xdd610085990fea 0x2bfc2b088f70e49) (w 0x168c1a7837f087e 0x115c46985990fea 0x2a422b86a10b4a 0x166410082c106ea)))) (q (q (q (w 0x10d2054c7ed0b46 0x6944f042019306 0x22e21bac5450a96 0x1fbc3f88ae114da) (w 0x17840d385268737 0x14e234fcb6f0d33 0x1f3e1b78725915a 0xb2e16882cb13ed)) (q (w 0x1f4e05780ab01f1 0x1f5e13c8611124d 0xda2473c9b70a71 0x257c15448f786a2) (w 0x264604483b49217 0xaaa4ccc6090d95 0x2b4c4874a798f86 0x230c2de490f84da))) (q (q (w 0x70c2598a8d8556 0x26b258dc5490a8a 0x2c760088013001a 0x362590caa914f1) (w 0x13f439b4b2f8016 0x267a39bc7ef0fe2 0x1141914b5b9552 0x2c9c3c4432389c6)) (q (w 0x2dde4d38b5a96e7 0x3045bcc38f0885 0x2df61a7843e96f7 0x1742054c5a10151) (w 0x1b4c4d386f512ca 0x1fcc2b684490fe2 0x1fac163845f0fee 0x298a37ac0a90fda))))) (q (q (q (q (w 0x1b1c2174b7f873e 0x30c20689f68d8f 0x10c41f4831d062a 0x1f941cc82cf085e) (w 0x235c03188d30b56 0x174439389591262 0x1f8c3a38467134e 0x1f843f486f5070e)) (q (w 0x1e2422483bd0f4e 0x1fd42b684550fce 0x117c3fb80a90fe6 0x1bd63f687eb058e) (w 0x174439688c10b71 0x12d43fb856d134e 0x2a43f984490fe2 0x1fb43f582c708be))) (q (q (w 0x2e063df84308e5b 0x1d9c167841107d1 0x10bc18983690fc6 0x2a43f987e50732) (w 0x234c1534b838fda 0x24c44d38b830b56 0x1cc4393867d12b2 0x112456384fb0b9a)) (q (w 0x1fcc2b684550fce 0xb1c22f87f70152 0x1fd437a872d0fd6 0x24b64968b269707) (w 0x17ac56384fb0b9a 0x112437a872d1706 0x1fcc3fa856d0f12 0xb1c22f87f70152)))) (q (q (q (w 0x2d242e846f58fd6 0x11242d489a711a6 0x2a43f987f50ada 0x1fac163845f0fee) (w 0x169c583472d8dea 0xb1c22a86f50e5a 0x234c37846f58fd6 0x1e2422f87f70b3e)) (q (w 0x1bc637a87eb058e 0x1bc4396c59d160d 0x1bd43f582c708aa 0x10bc35f86d48de3) (w 0x1bd618d82cf0942 0x15223e1c7c3054d 0x25940e185d309f6 0x2d264d38b471342))) (q (q (w 0x1cc45c1c67d0559 0x24177836a970b 0xda45c4c33b170f 0x2bc05589ac9717) (w 0x2e3e1e585e0971b 0x113c142892f0ba1 0x67c2954b918ada 0x2e5627884f91727)) (q (w 0x113c142892d0ba1 0x232c34b492d8ada 0x1f9420884b50b7a 0x16a42d587670fda) (w 0x2a443e74b9791a6 0x235c33986f30552 0x1e2449687f7115a 0x1fc41b78b970de2)))))) (q (q (q (q (q (w 0x1bc423980a90fe6 0x13f45ac4a918fea 0x183c2dd4b978ada 0x15b422782850c1f) (w 0x2e6e13887c29733 0x24b45cec7f70bc2 0x19f413882ac925b 0x1fdc39085e1173f)) (q (w 0x12d45cc88ad0b7a 0x1e2446985a90fda 0x101c1e88789125a 0x1fac16387f11522) (w 0x2a43f987f50de2 0x130c30486da925b 0x2a464ff85568987 0x2e863ee85a90fd9))) (q (q (w 0x1e225cecb191739 0x2e8e3b384111732 0x1fbc5d2c51716c5 0xfa43588929040a) (w 0x16a439987ed059e 0x2e8c3fb847306de 0x1fac46987670822 0xe6455187e30846)) (q (w 0xa9c52885ba974f 0x1ad44ac867d0e2a 0x29c1678ba09753 0x1fdc5d483eb07d2) (w 0x2e9c5a987671632 0x2d4e55187e30732 0x1bb25d0c5ab11a5 0x2dca288c5110c9e)))) (q (q (q (w 0x2e845b9c8d70ce6 0x1fcc3788b530fca 0x169c3f64ba78152 0x1fbc24d84e09753) (w 0x15ac27d85170b72 0x298c2f085e306c2 0x24ac153806304e2 0x240433987150dbe)) (q (w 0x169c3f688d7168e 0x1e9c3f48ba70fee 0xdbc3a38ba1073e 0xef45a987e508e6) (w 0x1fcc3788aa30fc6 0x2e9e3f582c70152 0x12ec16682fd1275 0xd420a85a70fda))) (q (q (w 0x2e841b78767174e 0x2d4c3f284730e8e 0x1fcc3788aa30fc6 0x172c4d340358152) (w 0x155c23b87ee85fb 0x17842f1856b0a2e 0xa9c13882fd0fee 0x235c5a3867313fe)) (q (w 0x1f945d080351752 0x2a43f986f116a6 0xbf653686b0806b 0xb3c23b83e909c2) (w 0x1f8a25dc3990636 0x16a43f684bb1716 0x177427d85170fde 0x1bc44698ba30fee))))) (q (q (q (q (w 0x101c21180a90fe6 0x105c3f2847107a2 0x2e743f582c7006a 0x24b401a840707a2) (w 0x1fd437887eb058e 0x1fc201ac0a90fe6 0x13ec516492d972e 0x1ccc4968b590fde)) (q (w 0x234c3f5856d0b52 0x24b63b3841106de 0x354293832f0889 0x1fdc58a85dd034e) (w 0x1f944e983cb125a 0x234c239838d0b56 0xb1c05487f3121a 0x2b82496c6f10fd6))) (q (q (w 0x15b423b88d5137e 0xf1c5b48442937f 0x1fac163892d145b 0xd43f387f50de2) (w 0x2d4e06a8444925b 0x24a41b08b598626 0x274c1c783e90d62 0x16ac3f28411059e)) (q (w 0x1f8c486836f0ece 0x16a43f68aa308e6 0xb1c4968a2d11a6 0x1f9c3fa86f10fd6) (w 0xe34239492d806a 0x2da621e8368945b 0x253a5cbc92d1641 0x2d325d0c7670822)))) (q (q (q (w 0x2e825a6c5cb0ada 0x178c2ee82710ad6 0x2c945a687f70a2e 0x1bc455180a90fe6) (w 0x1d9c2088b9c969b 0x1fac1638b4d0796 0x2d3637880a90fe6 0x1e243ef82770f85)) (q (w 0x1f941d2844301aa 0x1fac1638b97169a 0xd43f387f50de2 0x2e6c58a4b4d925a) (w 0x2d341e88b730fee 0xb1c01a87e7125a 0x1c6c36940358fd6 0x2a8c3f885eb08e6))) (q (q (w 0x2c1c5d484670fc6 0x294c3ee471b8fce 0x3543c487df0b56 0x8aa496c0c115fe) (w 0x182c08987dd03ce 0x130434584b10b52 0x140427f84b3097e 0x1b4c3e7853b0fda)) (q (w 0x19cc33c894d136e 0x1fbc23e88ad119a 0x23b41b187f10e8e 0x10fc221892d1546) (w 0xef43d387e10fd2 0xdbc3f9871b0bd6 0x13ec5ba46d388e6 0x26dc2dd87cf0ada))))))))) (q (q (q (q (q (q (q (q (w 0x233433b86791182 0x1d9c3a387f10822 0xe943f28aff1546 0x1c6c23986d30796) (w 0x2a0c27046d38fe6 0x19cc2b689bd0fee 0x27cc153894f0aa2 0x2a43f987f504ee)) (q (w 0x1f7c3c483130bd6 0x2db406080d50fde 0x2c1c57f843f0886 0x101c20b83c707a2) (w 0xb1c05480350da6 0xd63fa86f10fd6 0x1fda369c279054d 0x1424470471b8ada))) (q (q (w 0x1414470450b8a16 0x9e44a7492d8a06 0x2d36142894e9507 0x2db601a859f11a5) (w 0x1d9c4ab80a707e1 0xb3c1cc8b759276 0x16743f687dd0fca 0xd43f1859b0b3e)) (q (w 0x2a43f987e716da 0xb6634782d8972f 0x162c347c6990bb9 0x1fc44568a788d33) (w 0x1bc45cb8aa31737 0x1fac1638035083a 0x3042224b9796da 0x162c2ee4ba18626)))) (q (q (q (w 0xe3c189843e9747 0x24ac1f88361174f 0x29c49d890112ae 0xdbc3f182cf0ece) (w 0x166c3f6841d08e6 0x16743f2859f0fba 0x2e561978b949753 0x2e543f784fd0f9d)) (q (w 0x1fc42e588d70de6 0x28f413181808f9f 0x149c197844509f2 0x162c2f085dd034e) (w 0x2ea455187cf0fee 0x2db45cb84730e32 0xb1c01a841d0de2 0x9e44cf47cf8fd6))) (q (q (w 0x2e5e308853a96db 0x167457f4ba98556 0xa144978b0e9757 0x2e5c154492f8bd6) (w 0x78c19789f4961f 0x253406a8b0d088a 0x233430b86730fbe 0x28243b388ad014e)) (q (w 0x167c2ce87dd0fca 0x1fc43a3872d0b36 0x10743e78bab1546 0x1fac16386f1006a) (w 0x8842f140358152 0x1cb611085928de3 0x178a3e7cb3b085d 0x13c2396c5dd0e5a))))) (q (q (q (q (w 0x1fac58e4b0d86a2 0xc6c23b84e0963b 0x2cee27d85170fde 0x2be25cbc60b0ddd) (w 0x2eae3968af9879e 0x173236ec6dd09c1 0x169c5634bad89fa 0x2ec62598a96975f)) (q (w 0x15125d9c31b0fdd 0x151a5dac30305fe 0xfba5dbc549060e 0x17ea168c2d10032) (w 0xd0c1b04bb9807e 0x643044347868e 0xe8c35483610086 0x1de1f483ef00ee))) (q (q (w 0x15642ab807d0741 0x146419584f09777 0xd840218324977b 0xd2c1a184e0864b) (w 0x2f0630586da977f 0x2eb254dca9b1775 0xa3c0c24bad8ada 0x1440c24bc384de)) (q (w 0x2f1e10b8206978b 0x2f2e1378bc984da 0x2f36182830b1241 0x2f3e33081e30459) (w 0x2f46222808d076d 0xb0422b832b11ba 0x2f5616783e897a7 0x11ca5b9cb730fed)))) (q (q (q (w 0x73c07e4bd788c6 0x13c40bb852a97b3 0xe2401a4bdb89f2 0xdd25eec4730716) (w 0x156a5efc2bb0992 0x15c45ec4be1871e 0x27f446d82ab0c9e 0x1fa44ed84c1097e)) (q (w 0x230446b87a70fc2 0x101c2f6867d1276 0x22e44db872497b3 0x2f8e19c84448e4b) (w 0x2c941db800f011a 0x2e742b588da97cb 0x2e6c3fa8bdd080e 0x132451c4b9d8fe6))) (q (q (w 0x2f9e28b892116c6 0x139c0ac8b41054d 0x3243f687df08ee 0x1f9421985a70182) (w 0xe6435f86df0cfa 0x1cec4808b470bda 0x1f9c3c484490636 0x1fcc5b98b9d08b2)) (q (w 0xde40ea853a9683 0x1fbc5f38b9a97d3 0x118422c846f1682 0xd743f58b9d127a) (w 0x168c3f24b4196e6 0x2fae1478b1c973b 0x236c528ca51054d 0x1fd45f6c5ed0cfa)))))) (q (q (q (q (q (w 0x2fbe5ee840716e6 0x13ec2f1827116b5 0x2dcc239836f0e4a 0x2fb2392cbef0fe2) (w 0x2dcc3fa8725080e 0x1cec1c8857c8e4b 0x248431587ef0e1a 0x50455481cd0422)) (q (w 0x16f415582a70966 0x1d9c3a3841111b6 0x153c2e587a70fd2 0x19f449d88c10892) (w 0x2d0423787f50bda 0x2dcc39284590fce 0x1c42108cb41173a 0x166c3f6470d8c16))) (q (q (w 0x13e41ac8b928e4b 0x16743f2473b89e2 0x2d062cd821091b7 0x1fda5c9c1c30551) (w 0x17725a4c7891692 0xc4c5354b9d8a42 0x29ae2218445071e 0x22ce1e783551165)) (q (w 0x10fa5f7c5190a89 0x26e42f14bd197a2 0x7ac2ac49b98a3e 0x1904305816b0aea) (w 0x2cf2320c7a70fd2 0xa3c2f14b3d8656 0xa342f04bf18a3e 0x22c1034bf38b1a)))) (q (q (q (w 0x2f425fac26904da 0xd41b082bd0626 0x2fde3f28bd3059e 0x1fb4480892b0b3a) (w 0x844239836f1682 0x15cc2ab4bf98fce 0x62c320838f0d16 0x138c21f84b70972)) (q (w 0xc7c18b85390a6a 0x1bcc4e486df0626 0x235c49d8b470736 0x1fa45a087ed08ee) (w 0x11cc1b787f30fc2 0x1fdc5fc87ef09fa 0x62e3f38bdd0fe2 0x19062a581c314f1))) (q (q (w 0x2d063f584cd15d6 0xa144d085330ba5 0x2d22299c8d70e4e 0xd825a4c7eb15d6) (w 0x1fc439d83130a66 0x16743f282cf1692 0x28e43c484490fee 0x166c3f689011256)) (q (w 0x8443f3818b08aa 0x180c31c816a8a67 0xa2418f84e30c73 0xe6c27e828704f6) (w 0x4fc5a087f10e6e 0x1fa416784a1094e 0x1e2422487f70f4e 0x2d1c36f893b1576))))) (q (q (q (q (w 0x1fb43f987ef08ee 0x115422b80350b36 0x236c10887e70316 0x1c920c5c5330422) (w 0xdbc480892b17ee 0x8440c5845908e6 0xa1e108859d0fce 0xb041a7859d17a1)) (q (w 0x62c22c821108e6 0x27242ab42898fce 0x16745f2439b9276 0xa1c1448035057a) (w 0x8441ae818b08b2 0x11dc54f418b8fce 0x70c3f6854d059e 0x1e245bb89a10b36))) (q (q (w 0x1fdc3f7893b1576 0x2f4447883530422 0x2b2c5e98457083a 0x106c3f287e70fd6) (w 0xa1e3f982110316 0x9c45ad8af70551 0xd4c2ee85e30b8e 0x19cc1438bd111e2)) (q (w 0x107420d845711ae 0x1fac3f3818b1596 0x8842ca418b8422 0xa260cd81da850f) (w 0x14ce15e82c10069 0x1fb43ee82cf16e9 0x62c1cc859b0b3e 0x14ea0c5c2110fe6)))) (q (q (q (w 0x62c46d47258fae 0x29c3ee418b8422 0x248239bc2490ece 0x26f457047d795d6) (w 0x23c61ca8b7e91b7 0x2fba54fc39917a9 0x1cf454f4af795d6 0xd641a9843e9683)) (q (w 0x2d6e1aa82c69693 0x2faa5bac5230bbd 0x16640c54b778436 0xb045e8418b8422) (w 0xda2108cb950e76 0xf1c5e84b7f865e 0xf1c4764bd591da 0x2fae1938bd097bb))) (q (q (w 0x15fa5f7c19f0301 0x2fde2ab855d041e 0x23b25fcc1d10c15 0xb1a5fdc3d50796) (w 0x2e8c16346998d32 0xcbc1084ba388ba 0xb1c28e872c8423 0x2f761e78bdc97fb)) (q (w 0x128a346c62f0d19 0xdaa5ffc4bd0232 0xd445604c018606 0xc8e1918ae09583) (w 0x1512570c30306c9 0xe045124c0386a6 0xe142668374944b 0x2be41634c05858e))))))) (q (q (q (q (q (q (w 0x23ca603c517179a 0xd4c37d4c098602 0x302e60183748df7 0xdd237dc6fb158d) (w 0x2762606c36b0606 0x19440fb49d986a2 0x303e0ac84e68ca3 0x1c1a1d6c3ad0885)) (q (w 0x14843964c11969e 0x5a44fc4c138582 0x24fc5b4843e82d3 0x2ad4163493f864e) (w 0x305616f836a96d3 0xfa260bc39907d5 0x2b6c01a4c198732 0x30762b6894e9837))) (q (q (w 0x307e217898307e1 0xdac164873d1831 0x184c12d473d8fca 0x30865bf8c048c27) (w 0x2f42611cadb08e5 0x3096565841b08ae 0x1fac29989450e79 0x101c20d818b0fc6)) (q (w 0x2ff649e8bfc8e7b 0xd419f8bd90fe9 0x251456d873d0fe2 0x1fac0c587e30a66) (w 0x267a39ec7f30fce 0x70c2e385e504e2 0x24f429085490a8a 0x14cc4a2841f1596)))) (q (q (q (w 0x62c3f18b730fd6 0x14cc4a2898697b3 0x148456384210fd6 0x1fac2998945006a) (w 0x2f640c587e316e6 0x14cc4a2873d15b6 0x1cf63f5818b0fc6 0x19061b583030c81)) (q (w 0x1cf4239893d1642 0x62c3f18533128a 0x2e6a39ecb730fd6 0x251439e80a90c82) (w 0x1fac0c587e30a66 0x10fc1f983668c83 0x11cc49f8c1a86cf 0x25145b9864108b2))) (q (q (w 0x62c3f187eb0a66 0xfce2b58b148317 0x1fda320c0c90d71 0x1cf60c586b98be6) (w 0x171c236851d0bb9 0x17042ee493f9596 0xc6c36382049643 0x2dce2fc87f08d8f)) (q (w 0x11dc3624b9b8316 0x1fb43f782cf153e 0x151425984c7127e 0x2a429087e50fe6) (w 0x101c20f8acb0836 0x22f42e444c78fd6 0x152c291893f8baa 0x24f45ecc4cd0a8a))))) (q (q (q (q (w 0x1f9c3f584c708e6 0x161c2ef44c78fc6 0x309e2fb87f49837 0x2e6c39e818b098e) (w 0x30a629e85dc898f 0x1fbc102892b0dc9 0x177452c87e51676 0x162c2cd87ed0b3a)) (q (w 0x2bac22f836f0fc6 0xe2c05487f30fd6 0x1cf45cd84c7184e 0x1ab2263c18b0fce) (w 0x185412d4a919522 0xb1c1ac85449677 0x15142e385dc9857 0x17e43f88c2d8a42))) (q (q (w 0x107c565893d06fe 0x1cf4263818b0fd6 0x1fc2617c18b184e 0x1fac49e85f917b2) (w 0x1cf40c58c2f08e6 0x2dca5ecc18b184e 0x62c5ec8b73870e 0xf1c59244c7898e)) (q (w 0x148428b82c717b3 0x9bc04783b6985f 0x61414880d50886 0x17e43f8854d0342) (w 0x178c2ee858d0b8e 0x2f4c5e88353065a 0x2b2c20d841d0152 0x1fdc22c87eb083e)))) (q (q (q (w 0xcb60c584c70be6 0x1fac0548c2f1755 0xcb4613454d88b2 0xd3c5e84c2f8316) (w 0x30c6565841b083a 0x1fd42a685f50fe1 0x30bc18280a91862 0x1fac2f987f708b2)) (q (w 0x2b2a2a6c4c70316 0x15343f5832d06fe 0x1ae2196c18b184e 0x131c0c5847308b2) (w 0x181c387454d865a 0x18c5fb81f300c2 0x1ab433089ff045a 0x2c7439b83f10d6a))) (q (q (w 0x11dc1c7821b0fba 0x2c942e4859f059e 0x14f43f987ed0fde 0x2c5452c87e50a46) (w 0x2e8c3a380a90b36 0xe2c1de858b0b3a 0x11645cd8aeb0712 0x1fac2d7873d0b96)) (q (w 0xcb426387a70fc2 0x62c613854d0fc6 0x17c461087f08153 0x116422a84570fee) (w 0x15365b987eb08e6 0x17d43fb8aa50fe1 0x2a42a687f50bde 0x2a60c584c7065a)))))) (q (q (q (q (q (w 0x62e2f4856d0c1d 0xcb62bc85770a15 0x10c2263c5a50fe5 0x1664103454d8192) (w 0x9c04480f28c1f 0x1cde05880e68d73 0x9b239ec1bd0fb9 0x5ec1374b7382f2)) (q (w 0x96c0ac81bc9737 0x309e0bf826e9843 0x180a617c6111571 0x2572618c1c5038e) (w 0x242250dc2791436 0x85c1374c3392e6 0x85c0064c3584da 0x51c136826f14e6))) (q (q (w 0x1eb261bc1bd0382 0x30e640280130022 0x1cc261dc45f0bc5 0x7345fc48bf917e) (w 0x30f60068c3897f3 0x5ec4bc85410379 0x31061e383b4987f 0x310e53b81370381)) (q (w 0x2612622c2170bc1 0x2f524c2cc190732 0xf3c55f4bd5865e 0x1114046843e957f) (w 0x312619d8368988f 0x312e20e8af71595 0x31361e783c70885 0xc04627c02905dd)))) (q (q (q (w 0x31463fe836b1866 0x1e2c1b9806115c5 0xc4c1b087690e92 0x1eac3fd846d088a) (w 0x1ad430e84071006 0x1ac449480e7013e 0x314e2f5890901aa 0xfa41c7846d0885)) (q (w 0x17ac20382cf18a6 0x313a629c90901aa 0x314461988f3060a 0x20141ed8c530ffa) (w 0x126448480d5189a 0x3541fd80e69867 0x110c4b883b6989f 0x201c2d0846d18a3))) (q (q (w 0x313462787ff1866 0x2642619c90901aa 0xa3461c4991878e 0x2e6425888110256) (w 0x30e62d0880d08fa 0x15a41f7856b11f1 0x201c24085ad059e 0xdac3fe8c3911f3)) (q (w 0x11c418583010f16 0x17a4203880f0842 0x1ffc40089090bd6 0x29cc6198991013e) (w 0xc141774c4d91a6 0xc6c3fe836911e6 0x1ac453684e70626 0x201c1cc847707d6))))) (q (q (q (q (w 0x31342cc859b101a 0x20042f58407100a 0x202404f87ff1866 0x12042b485ac989b) (w 0xe643e385bc989f 0x168461c880d0966 0x1e2c1b48b13189e 0xcec20e880f08e2)) (q (w 0x5ec62682c107a2 0x9ac1378a7302b2 0x101c005800f010e 0x234c48485eb0bd2) (w 0x264404f87ff1002 0x25644ed47c79866 0x12c41f584b313b7 0x1684406847d0732))) (q (q (w 0x7f40ec800c9627 0x9c425a826b1016 0x19f438a82ad0b7a 0x17a440286b512b2) (w 0x30e60e188d31212 0xdac1b6834f0675 0x2a7c17e84e6989b 0x166c406880708ee)) (q (w 0x314e18d84070b32 0x16b41678c3907dd 0x314c4078b13100e 0x5ec4048c4d0ffa) (w 0x30dc0df815902de 0x2d400480270052 0x17a420388050f8e 0x200446989090bd6)))) (q (q (q (w 0x1f1e04f87ff1866 0x314c4078b1311f1 0x5ec4048c4d0ffa 0xa40e0815904ca) (w 0x34404287ad004e 0x17ac2f484070f8e 0x1ffc40088d31212 0x1f1e6198991013e)) (q (w 0xfa41b9806114cd 0x25fc4ac8749040a 0x16ec210871505e6 0x313c00b856b07a2) (w 0x3341328c410f5a 0x101c40187ab01ce 0x24240bc87c70bd2 0x564629880f11a6))) (q (q (w 0x17ac61988011012 0x23e63ff8807059e 0x20442728a870b75 0x1aec5cc8a6d1182) (w 0x98c21a878b0d7a 0x17ac2f484070182 0x56461988011212 0x2a1e2f088109323)) (q (w 0x20341cc899101cd 0x314c40788f90b42 0x1f1c3ff85eb02b2 0x30cc40087fd0636) (w 0x80454f48f99012 0x260c1f442018732 0x7f41344991886a 0x204453a800d051a)))))))) (q (q (q (q (q (q (q (w 0x2c4e4028449089e 0xa0425e870d0af9 0x12942dd828504fa 0x19f447188c1055a) (w 0x10cc36086bd0d76 0x203c4c883911626 0xb3c100880d0b32 0x1e2c3d68133100e)) (q (w 0x3340e18113028e 0x6f40e080c101a2 0x1ff418d88f901ce 0x17a420388030f56) (w 0x200446989090bd6 0x20243e387ff1866 0x15a41e884208723 0x113c543470d8b32))) (q (q (w 0x16b44c285c10892 0x994131870d101a 0xb9c01584810382 0x31043d682c90602) (w 0x3440668c4d0f16 0x101c1c880e70182 0x200446989090bd6 0xe463e387ff1866)) (q (w 0x23e6015847106d5 0x70406880cd0f5a 0x802543c17b01ce 0x4cc4038a390d02) (w 0x201461b81c10182 0x1eb2340c54f02f6 0xcda61bc0d1019a 0x30e627c84f306a6)))) (q (q (q (w 0x1ff43408c3701cd 0x20042f58407150e 0xe443e387ff1866 0x25e2340c90911a6) (w 0x174c21984fb0626 0x1b3c40886bf12ca 0x129c589828d0daa 0x29cc0898147001a)) (q (w 0x30dc3c58a4d0382 0x9a413782710182 0x5ec40284750aca 0x39a589c5a1100e) (w 0x310627c8c39009e 0x20043fe82cf1626 0x2c4e2d0880702f6 0x2c4c62188f90381))) (q (q (w 0x5ec340880d0b42 0x17a43ff87c70722 0x30cc46989090bd6 0x5ec5438c408723) (w 0x11c420c8bae8d03 0x138425a84fb1016 0x1af44718a6d0946 0x167440788050866)) (q (w 0x201c1ed8a0508ee 0x304c0f047c78b4e 0x113c4088a751592 0x1ff418d87c70892) (w 0x51c0898c4d0f16 0x6f40e080c101a2 0xfdc2ce880101ce 0x120c1fd86811012))))) (q (q (q (q (w 0x30cc2f585a3100a 0x1f1e1c8890911a6 0x202c37084b50ac5 0xc6c408852109ce) (w 0x1ff419e8b9906b6 0x11b41b5878b00b6 0x20042f4840708e2 0x1a04404847707ee)) (q (w 0x2814619848307f6 0x5642d3880707b6 0x234c3e3816f02f2 0x203c4028ac91212) (w 0x30f219ec3910b3a 0x80c1354391900a 0xdac1a88acc87f7 0x12d4546456386d2))) (q (q (w 0x12bc09b46818396 0x6840d285e28f8f 0xa420180b491f3 0x9b40458268950f) (w 0x2b360d08548951b 0x2c4e2b083cb0b25 0xe2619c1130381 0x11742214c3d82a6)) (q (w 0x314e1c283649883 0x81a37fc6ff0aad 0x67c0de4c558432 0x4140eb89b098af) (w 0x316e05688d898b3 0x29a62f585e714d1 0x68462ec217052d 0x318613b8a6898bf)))) (q (q (q (w 0x3da631c9530555 0xf245ad4c65810e 0x61a5adc447088a 0x284c6218137020a) (w 0xa9a633cc43009a 0x31a613b895392a6 0x272635c5eb0bce 0x2f2a04ec22307a6)) (q (w 0x179c4a843d382f2 0x30bc4ae49518bd6 0x4bc509495d83aa 0x17ac2f38952985f) (w 0x3d407981c092a7 0xb8c0288c4298db 0x11ea637c36b06d2 0x6403a81f11332))) (q (q (w 0x8ac253816502c6 0x253436681b5045e 0x179c155867311a2 0x249a4ccc11d0bd6) (w 0x7244cc4c7184ee 0x31ce0f88a689333 0x13c263ac0a718d5 0x2d6a5f7c4f917de)) (q (w 0x31de1b6836905fe 0x27e263cc32f09f1 0x155a08bc11f022e 0x7c42ad411f88ee) (w 0xabc34682d698f7 0x1a364ff855a85af 0x8aa63ec64b0369 0x19140da4c7f83e2)))))) (q (q (q (q (q (w 0xad424489f88c8b 0x12542a288809903 0x25341154c838926 0x17641434c858ce6) (w 0x17660d3852a850f 0x296a489c1c91225 0x2ac4924a5b819e 0x2f0c1354c87815e)) (q (w 0xedc1e484449787 0x2d25a2cb451913 0x39a645c009001e 0x22d429c4c8d990e) (w 0x27a64f485ce916b 0x3032545c2df1515 0x2e3c6204c0d870a 0xbba22dc2bd08b6))) (q (q (w 0x29c6314b8f870a 0x724647c5eb0bce 0x324623287511612 0xcea649c5250bc5) (w 0x12cc1a989331242 0x16ec2de8b1b0ada 0x2c4446083871696 0x104415586810cee)) (q (w 0x16a443988710cae 0x17ac2f3859f0b4a 0x1d440e48b0915e2 0x15ac3364c9588ca) (w 0x11c420885bb017a 0x21cc1dd894508de 0x16844e188c10c36 0xaac32b86770b36)))) (q (q (q (w 0x251c64880a7023a 0x17ac2f3800b192a 0x7245848af11292 0xfb2336c4650ea2) (w 0x154c17d860905b2 0x253c2de80bf00be 0x21cc43882710822 0x9ac4ac88c10c36)) (q (w 0x19cc33b859b0b42 0x2544155865703c6 0x3244053811d0236 0x1ef44a085eb0bce) (w 0x1d440e48b09105e 0x28d4400405f88ca 0x1c4232897500be 0x59423b84e280bf))) (q (q (w 0x2c6c49084fb10da 0x2c4449984b3070e 0x10443408c1d0b7a 0x16a443988710cae) (w 0x17ac2f3859f0b4a 0x21c216cc46515e2 0x254432b81f10b42 0x251c64880a7023a)) (q (w 0x19dc4de88c105b2 0x2c0c13b8c710ce6 0x7243368add00be 0x179c3ca87511612) (w 0x2ac56e405f88ca 0x15b443a42d9815e 0xf3c2b1466d90e2 0x7c463045639166))))) (q (q (q (q (w 0x195c08e8c90992b 0x32462cf859b128e 0x14e42fd850d0c05 0xdec01780970126) (w 0x179c57180bf017a 0x241998a068a1b 0x32666488872992f 0x3264555c5e71555)) (q (w 0x179c15586771182 0x1d440e48b090bd6 0xbba64cc4b308ca 0x167c4394c9b8606) (w 0x24c01784c2993b 0x2f405f850d056e 0x2b4c5198b1f15c6 0x20bc3de88670932))) (q (q (w 0xade208803b08ca 0x1394270815d1901 0x25c049802f152e 0xc4c51980bd017e) (w 0x21b45888a0715a6 0x195c64b84b5097a 0xec00487bd056e 0x32643ca8af100be)) (q (w 0x186c33989bd0822 0x23045558679136e 0x7242f382ab0cee 0x324443985eb0ea2) (w 0x2002017cb0908ca 0x195c28680a70b52 0xe1c58886810982 0x186c4db8aab005e)))) (q (q (q (w 0xaac33b86791182 0x72464888730822 0x179c3ca87511612 0x20bc3de88670bd6) (w 0x2bc402f803b08ca 0x1bf433e88cc805f 0xade18082ee80bf 0x313a261c4af0381)) (q (w 0x15ac2d0856909de 0x104460e894f10e2 0x2c2414285eb0b5e 0x2f5a286c4650f2a) (w 0xbbc15d82bd083e 0xda428688730b36 0x172c2328af106d6 0x253411781130382))) (q (q (w 0x27c2f58b270ce6 0x2b7404482d9128e 0x2c1c1b5802918ca 0x11943ca802f15e2) (w 0xbbc2cd872c8a1b 0xaec160846106a6 0x2c0c137817b0676 0x3941b48871192a)) (q (w 0x251c04f850d1266 0xdac0148c6505b2 0xbc58384650f2a 0x15ac4a7450d95e2) (w 0x13bc581856904ee 0x104415d833b02f6 0x16844398a1905de 0x3194044850d0b32))))))) (q (q (q (q (q (q (w 0x17ac01482d915ba 0xdac1b48b090f2a 0x11940178af1160e 0x44c331867285b3) (w 0x179c13b8c75054e 0x11dc438450d8bd6 0x26f427384730e1a 0xb041a88673076a)) (q (w 0x21b419d84810556 0x564132817b0386 0xac32b81c1037e 0x25d406689c305be) (w 0x17ac2f3850d1606 0xc4c1b58b090f2a 0x39c0608af106d2 0xbc583846505b2))) (q (q (w 0x7842f186fa8a1b 0x5342cf835106a6 0x5ec0b782450676 0x7040df826504c6) (w 0x25d44e182df0056 0x198e073836b06d2 0x9dc2f585e7054d 0x200433187951606)) (q (w 0xb644a48af10a1a 0x1c360178b0708ca 0x24840f08a7109e5 0xcec0de847308c6) (w 0xaec15e830108ea 0x195c1778c9b094e 0x70453b81130262 0x237c366825b02b2)))) (q (q (q (w 0x9dc005870d0ce6 0x20043318b0301b2 0xb6407380c10a1a 0xda43ca89490bd6) (w 0x2bc4583836b0592 0x322a16cc465005e 0x14407381c10486 0x2c1c1b482d9009e)) (q (w 0x2aba16ccaf1005e 0x179c20882ab1186 0x195c64e850d8bd6 0x44c64788010262) (w 0x754584802f160e 0x2bc416c83871622 0x21b2331c4650ea2 0x2c0c4db817b1572))) (q (q (w 0x21d41558c950cf2 0x160c2c580a710e2 0x179c2cf85c9128e 0xdbc58487950bd6) (w 0x7542388949128a 0x5440a687511622 0xe1c0e0819b03c2 0x2c1c33181bf05b2)) (q (w 0x160e232802f15e2 0x13ec19685dd1265 0x16ec29c84bf0ad6 0x19e446089b71556) (w 0x21cc20882ab0cee 0x66c0f0813b0b06 0x75433181c1037e 0xdbc1c3846f1622))))) (q (q (q (q (w 0x2c1c3a88b0905b2 0x219c3de882f005e 0x2bc42f585e708ca 0x14c02b89f8805f) (w 0x30c04980de80a7 0x160e23b855885b3 0x13e2331c4cd0a89 0x1d62386c4f306a6)) (q (w 0x2a5e42689f980ca 0x14ea581c2e90059 0x115c2224b0786f2 0x146c279432b8656) (w 0x31d62fc88a4963f 0x1c3427985d904d9 0x32062cf88268bb3 0x18fa648c4c70fb9))) (q (q (w 0x19fa0b5c16b0c0e 0x18fe4428011001a 0x4400680f50375 0x3266008800d01e6) (w 0x2074008800d0f61 0xde42a4880a993f 0x4c64f4ca186de 0x113c2f18810993f)) (q (w 0x4c64c4ca38892 0x10e41e483b89933 0x329e09781c0994b 0xa142278b851561) (w 0x177c1ea8592970b 0x16e2655c5e31953 0xd5c4f049e993d2 0x39a656c5470a96)))) (q (q (q (w 0x75c0df4caf819a 0x32ce539826c9963 0x9a265ac7331871 0x5240dd4cb78436) (w 0x32a45f84cb9829a 0x39a654c28f0a3e 0x8dc1344cbb84ca 0x32fe47286bc997b)) (q (w 0xed2660c28f17e9 0x2a642c943b58792 0x7040b98a129533 0x31662918c589987) (w 0x32da659c16f1965 0x2a642c84cb7842a 0x43428d89b09533 0x331e575854a998b))) (q (q (w 0x151a664c4fb1945 0x2945714ccb8a2e 0x333e18d8360999b 0x2422668c04d030d) (w 0x16741264cd38b56 0x2c5c19c4cd58b56 0x316c07a4cd7888e 0x33660bc80d50e6e)) (q (w 0x2c7266dca2f01e9 0x3541364cdd853a 0x338663280e699bf 0x226a550caa1109d) (w 0x15b43ad4ce38ada 0x15b44384ce58ebe 0x33a6103826e99cf 0x149a675c5810bbd)))))) (q (q (w 0x4a40df4ced86b2 0x33c60bd8c3899df 0x313a679c29b100d 0x12c42d64cf58b42) (w 0x33e614d874899ef 0x33ee15d82bd08c5 0x5ec67ec5a10901 0xfec0468a8d0ad2)) (w 0x19ff 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,80273610948624),(23,119861129502807),(26,918844286824349742),(41,16616688715103144019930474951534026758),(47,202867479404561),(59,31243321877580584061201579937868077580969868541986),(78,73752481730198266766049426),(84,95663820357678),(116,80273610948643),(121,91819019944070),(122,94018043199622),(123,98416089710726),(124,124804368777350),(126,14905419600110310195234),(127,92918531571846),(128,95117554827398),(129,99515601338502),(136,194621209362531),(139,17115838850114959986196219847254360074),(143,13651113095330943262802),(145,10846928735012546469894),(146,10847144907794660253702),(154,4665486586230788757687765520531591),(155,1035927981128999046),(156,1035927981531652230),(162,15975348768584749072392),(179,2170465435547780508135207559380998),(180,145657469730894100294040714567449183404038),(181,1338782648789837784812605715595270),(182,10994736874783114616842),(184,96768768712843),(192,837765199746654346),(193,1053944579064430763),(194,1053937981860438154),(195,1053944578930204810),(196,1053944579064422538),(197,37783396492987540009639996),(204,126034501461787381667807244),(220,103915594293414),(238,16107577518),(239,267427390867306544109615136794),(251,11289668611578937106450),(252,11289920815357093109778),(256,2332732148481149351820365128089626),(258,826976288808761382545797021775),(259,1089971177462849682),(260,1089973376486105234),(264,623994928667413969166757707983),(265,15385107008019447037972),(276,4722911475605470642238),(294,16644513974),(295,1441222253663870993),(323,1103514964445528253),(324,97318457401512),(335,626472622171585122908373622984),(347,1035947225669755014),(348,14794739153262386675778),(357,16617114724944771795730637837180223498),(360,12617996333166656872455),(363,247614002861602096447494873094),(364,85837127803408787347546131),(382,2974039),(401,60154260313955814260865013033078472780),(402,6775141880085588885621298107613254),(405,129207314784410),(406,20771641895413477735266988153133924386),(414,119309225943094),(419,12322848430735546228806),(422,126941195970631135958482956),(435,66499000730108219992170698),(440,1139547611231781084),(442,9298244509318241714380),(456,819754099772031030),(461,38689906390261073732845630),(464,12470404365078758055954),(465,12470512453668838203410),(470,990912328840200339),(474,995415378779332754),(489,73146911988719982226849931),(499,36574286205933822939684914),(505,139102919295093),(509,1094478076094660755),(510,76170997632377407489564826),(557,9335079442422892560538),(558,1139536064883155144),(572,194620672491619),(573,194621209395299),(574,16242262243),(575,1094504467595583658),(576,15705358563),(577,15302680791),(578,136355885326525),(605,2332744531810993868252225357930575),(609,127006949105834),(610,13282196226605859799080),(611,100616991817774),(618,1117024664621465800),(619,1117024664621465768),(620,1080992019110232232),(621,1117020816129196200),(622,1117024664621220008),(629,136903963369680),(645,20771479616325677961960456857401491490),(646,36574175471426185153871897),(648,2271899778577775247328590166507564),(649,13429788191944845393964),(650,13429788193594314162220),(659,1080994218401956012),(660,9298226494919463903404),(661,1135039063399170220),(665,117109666349102),(678,104575551798932480008347677),(687,1121528814205984976),(689,125359158403279),(702,13724936101522781667380),(703,13724936103172250435636),(705,13651113095330943262770),(712,1135043461982863540),(713,1117027414004367540),(714,1135041812513849524),(715,1067481768574460076),(748,76171182131347188388020378),(758,237503102304318),(765,14351864145614343323654),(766,459414444951658547),(767,14499438098204019736582),(768,14647012050793696149510),(769,14315123789751604543522),(770,2312442300355490579888528234397714),(771,14942159955973048975366),(772,15089733908562725388294),(773,15089887040847405711394),(774,1135024761694109782),(775,1121496374854443154),(776,3023169),(777,12802319643320634392602),(778,3547451),(779,599232498668646706283530289174),(780,3481873),(781,3449113),(782,3547417),(784,3416349),(785,3514653),(786,3547421),(787,14499591230488700059682),(788,14647165183078376472610),(789,14794739135668052885538),(790,15532626910815719833608),(791,14499591248083033849922),(792,102816082608267),(793,3186983),(795,3187043),(796,2028384577127457100133599765872650),(797,3219763),(799,8929034874177625145458),(800,284754017687187866719820685334),(801,14647165200672710262850),(802,11843088944889862635558),(805,3547439),(806,3186995),(807,14942313105852063088706),(808,14757656497436332810258),(809,11326598117525976858630),(810,80273610948709),(811,1035947775424774239),(812,2974007),(813,3449143),(816,3547447),(817,1121528814205796553),(818,3416379),(820,102815746965555),(821,981864992377716826),(822,9298249004114326233178),(824,1035908187906162790),(830,3547457),(831,1089951383434608754),(832,38690090848697359949873199),(833,1080944184179867760),(834,80273610948636),(835,1116972981198831736),(836,1053922586415644778),(837,15052993570294320398402),(838,1878064824006098994),(839,9335151511563212128460),(840,175930249535536),(843,13577587331113430081616),(844,626472924366164552817562976456),(847,76473561182725833756418252),(848,9150575970139932065992),(850,3187027),(853,1058471270986408136),(855,38689094629935189986885658),(857,13208413754460270772294),(859,2596457946921700691196017059119164),(860,116009685147786),(863,3514715),(865,64685206127272410331078795),(866,1544791853705740358),(867,2170472871651972895427733620392015),(870,3383655),(872,1139544861982884040),(873,1441222257891852347),(878,38689611206327096018714684),(879,3416427),(881,2974043),(888,1139545411738632373),(890,17780534069267299817583672046115242063),(892,1117027414004408500),(893,5111781311226121239412233716981960),(895,1616856045618741330),(896,8053899350),(897,35063092006408789468790858),(902,129207784546474),(905,5111781311226121239412233716990152),(908,16711975139),(909,9297942706013082640430),(913,8412526043962317013138),(914,38690238422650498845204528),(916,15906570445),(917,1441222253663969309),(918,9335169527061367455956),(919,38689094607401247119392793),(921,15302680759),(922,190773858123838),(923,14429667463),(924,74961518347386323283304648),(925,9298240006267967611082),(926,819751900613623854),(927,14056963983500848717912),(930,20106703344301110340738612848971055138),(946,80273610948632),(963,1053937981860438171),(980,963870386151374982),(982,819735405792378934),(984,837749804301860922),(987,927821796849270862),(989,963869287847886934),(991,3121499),(993,70375052918844),(995,896316392680513670),(997,120410483581133),(999,287236849347507371761057022026),(1001,124806851911818),(1003,9335137998015416795348),(1005,1135006073687965820),(1110,11677868081),(1111,196819561537603),(1112,196819561537571),(1113,125359158403281),(1114,111228813266389900884541488),(1115,13893189833),(1116,233105055793214),(1117,2941249),(1118,101716705263788),(1119,209465555533872),(1120,3449209),(1121,3088705),(1122,1445725857251229800),(1123,4722911482203211284528),(1124,129206576603275),(1125,3088753),(1126,175929444524049),(1127,128106997817542),(1128,3383599),(1129,12215238719),(1130,13872496542763753201752),(1131,227057741840446),(1132,14698070163),(1133,15237573616967099367498),(1134,129207314825421),(1135,3383611),(1136,2028448957264014187371642338213922),(1137,3481959),(1138,1914086473058533414),(1139,15680308985535077679152),(1140,1855553423341944936),(1141,316949223900419811094057762838),(1142,1058466873409683663),(1143,118211393175687),(1144,2332724719933924086383570313297926),(1145,1026940026280861894),(1146,113813212455110),(1147,121509995208909),(1148,139102986313901),(1149,129205167055014),(1150,91277699689437103546294314),(1151,1441222257086545967),(1152,235304079048766),(1153,4722789855323169898518),(1154,131948912025659),(1155,13960339527),(1156,12483739711),(1157,38690238400125902430634032),(1158,12483674175),(1159,601701730873113600380110192774),(1160,14429905050),(1161,96718788498637245863288849),(1162,38690090848700109802897456),(1163,37783396483988588098945072),(1164,596757225119620152176533700742),(1165,132502896615594),(1166,139104596893867),(1167,2629947),(1168,1139543212648366288),(1169,1139543212648317130),(1170,963850593868234838),(1171,1441222253529751600),(1172,3481935),(1173,3514703),(1174,20771398481735503198137239968799850530),(1175,316950433158366405587282296861),(1176,3383643),(1177,1135026967227105375),(1178,1134987379708313724),(1179,1026942225773895887),(1180,1040449725382910154),(1181,230906032537662),(1182,139103523545288),(1183,5132066195500851833466810956890284),(1184,119861129502799),(1185,118211393175703),(1186,125358554357967),(1187,981902378725531702),(1188,125908712865887),(1189,963855541401804879),(1190,3383607),(1191,544999332492329020),(1192,427872204525797398),(1193,427874953640329238),(1194,16980418780),(1195,3449175),(1196,3383639),(1197,3088727),(1198,38690238422652148112646161),(1199,11843386224800560807996),(1200,2810191),(1201,8892389114798990287048),(1202,3416445),(1203,2810177),(1204,14315123807345938333762),(1205,16980418748),(1206,100617059385495),(1207,990912328437547147),(1208,14765744275),(1209,14698373270),(1210,102814740168794),(1211,12550586507),(1212,1062978718233223343),(1213,9150283194377475915866),(1214,127005875372207),(1215,3383631),(1216,3416411),(1217,2842967),(1218,284754622187009192525403045914),(1219,127008023118031),(1220,118211460325577),(1221,9335079443522538569935),(1222,136353804197974),(1223,1135022013384884302),(1224,232760233695066539720165605402),(1225,1544791853705510950),(1226,2287666511357417930774),(1227,127005875364010),(1228,2089323418942223355135155673251857),(1229,8929260079443331440723),(1230,16911933499),(1231,576512433511170096),(1232,563001634628960285),(1233,126456320278589),(1234,133053390143549),(1235,138550142541870),(1236,138554169442365),(1237,13208413754460270542886),(1238,783706608773414958),(1239,102816149790859),(1240,74962293209726508034556072),(1241,846779546565255338),(1242,132505715417264),(1243,3481969),(1244,1139539913106604205),(1245,1135039063399211180),(1246,3383659),(1247,309521584070648513799190675530),(1248,309521583996834513707028119632),(1249,127007553347719),(1250,15237289861050295205914),(1251,11745411121),(1252,3449203),(1253,3039547),(1254,3383667),(1255,3039553),(1256,118211460325511),(1257,120960977617083),(1258,209465555533884),(1259,4722929496600915460156),(1260,1026942225236975816),(1261,1544805049053282392),(1262,131949046661206),(1263,7651115024),(1264,1135037413930401964),(1265,14429339750),(1266,7651246166),(1267,102816753819802),(1268,38690238458685894813351996),(1269,38690238458685894813352028),(1270,102816149790893),(1271,226507985764412),(1272,38687913894181690166083610),(1273,427874403548897306),(1274,8633918497494601515146),(1275,2028448957264014187361744988487686),(1276,131948912173103),(1277,1693481561586868340),(1278,13872528070710057959509),(1279,3416435),(1280,16711041110),(1281,8053997654),(1282,7651115062),(1283,1035945575932575878),(1284,120410886234251),(1285,3121521),(1286,114363102060679),(1287,37783396492989189209940023),(1288,13651153631026661179442),(1289,1053944579131490442),(1290,175934545068094),(1291,64684431183852038519513143),(1292,1035927981598785687),(1293,38690238192942176690061338),(1294,563002184183398426),(1295,986403778591932555),(1296,914333540640047243),(1297,175933739761726),(1298,1085492868750647503),(1299,94904920018759747295854618),(1300,114852675792889122835365948),(1301,113257751429198),(1302,8855428066059688181960),(1303,14429667475),(1304,1058466323385409671),(1305,1261591),(1306,12282183827),(1307,13208332681418425950255),(1308,16242229475),(1309,31435871654545605177688086),(1310,129207784136843),(1311,129207783759915),(1312,129207314800838),(1313,13872528070709923864664),(1314,1139543212648317098),(1315,139102985822317),(1316,11744403495),(1317,109413219557511),(1318,129205167063215),(1319,202868485767216),(1320,11807055738834707718206),(1321,4243179011357081313306),(1322,62266542416915011635437594),(1323,226507985764400),(1324,1139544862318485724),(1325,14698569875),(1326,16710811702),(1327,13651108582383788974135),(1328,170427993702438),(1329,2028466290842674116885172300431366),(1330,121510733471955),(1331,2028466291749516060052333485178886),(1332,427874953640427542),(1333,7505387898412236316570225952514146),(1334,3481963),(1335,139104060407989),(1336,15906234541),(1337,12685009069),(1338,139102986297517),(1339,11745444009),(1340,70375052918832),(1341,1053944579131490459),(1342,94904919870141509616984090),(1343,80273610948654),(1344,267427389981714209783853473818),(1345,4612231017759880233019),(1346,120410953302170),(1347,109413622014098),(1348,1103514963975757970),(1349,132505044328583),(1350,103366643761299),(1351,65977879126102),(1352,1544798451580813394),(1353,1085497268072218825),(1354,1044962122311188519),(1355,131955220676655),(1356,9150688575525389566132),(1357,503637179181652529255754080857739783372866),(1358,2028463815567242959403672777801746),(1359,846785747288966696202599587919),(1360,9298248997517256466510),(1361,132505916866767),(1362,1139543211574493391),(1363,8080511659036887793722),(1364,16107552817),(1365,13872496536165475344409),(1366,16106528815),(1367,13872496541113814605912),(1368,114852675792884724251983932),(1369,102816283836459),(1370,127007553347785),(1371,11208441991),(1372,111225898334040836727767088),(1373,3449191),(1374,127008023109834),(1375,1026942225773961416),(1376,1026942225639629000),(1377,96768768565387),(1378,131953543487656),(1379,74962293209726508034818248),(1380,125358889951436),(1381,136904500256972),(1382,1085497266528559277),(1383,125359158419656),(1384,13872528070710125060121),(1385,114363102093451),(1386,129204361674891),(1387,1058466323049431179),(1388,1914089222441615402),(1389,119310971953353),(1390,8043744266731232739423),(1391,125908712800351),(1392,1049453076279804105),(1393,381132868086438622483239765877504878977034),(1394,16616688732438838669006218255830958086),(1395,1117012568180719711),(1396,8043708237934213775455),(1397,132506453704913),(1398,981897980679020598),(1399,119860592631832),(1400,119861130412127),(1401,125908444364895),(1402,7896134285344537362527),(1403,8892389116999087325389),(1404,139104060383445),(1405,1053959974374162527),(1406,117661569376272),(1407,963883581632667694),(1408,1080981572138434655),(1409,569517103203583678677785837703),(1410,981902372282785819),(1411,111225898279992691517685777),(1412,119861129502744),(1413,1035858154019414040),(1414,1062978719844114637),(1415,38689795660247137822146608),(1416,1080983771698561119),(1417,136355885244596),(1418,139104597270716),(1419,120410617782426),(1420,38690238458685344117882942),(1421,72846488431803298042544190),(1422,810743601982406702),(1423,1085496717980573866),(1424,1139547610761887961),(1425,1139544860908822701),(1426,8634067138824709456076),(1427,175930249560093),(1428,120409141239986),(1429,7505387856700126030729720984199195),(1430,1121528813870252208),(1431,981886983751155847),(1432,931027632500442599685479923774),(1433,76171219020335037466517712),(1434,264948790558054204299589271594),(1435,134702725243050),(1436,13960339531),(1437,15975159623998677270554),(1438,1139539913509396685),(1439,1139539913509298381),(1440,2596433186609757704566984049025086),(1441,7302553858654636807934968194465862),(1442,599229175598864247485581377675),(1443,228707009282110),(1444,130306826453197),(1445,16174932170),(1446,4612231017759880232989),(1447,3514711),(1448,38689094494809606832078874),(1449,120960977551547),(1450,1080981022584717512),(1451,2596448045819939095722619451408464),(1452,120960977428555),(1453,8412701700842472407194),(1454,1139544861982810325),(1455,16174932166),(1456,13577744960948678787176),(1457,8707921672962785788108),(1458,1228827),(1459,118209178165311),(1460,8523422699331046203596),(1461,1058466323251216591),(1462,4722929484504274264112),(1463,139104597410005),(1464,139104530301141),(1465,846779546028163211),(1466,1139544862318100653),(1467,76471531802160004332847150),(1468,120960977158227),(1469,120960976576539),(1470,990912328639324365),(1471,129207314809039),(1472,14056842373115293614106),(1473,238052857839664),(1474,38690238422652148850753565),(1475,8486466158589753491595),(1476,4746653365566915466453483746058440),(1477,579425459663930110651060027592),(1478,824254399454986286),(1479,72846267097940547285344390),(1480,316950433453550337362684674077),(1481,1441249196128059452),(1482,76171182131347190535807180),(1483,13466573562360965169186),(1484,38690238458685343916556317),(1485,1058448728716075162),(1486,1139544862318362829),(1487,238056952037424),(1488,120960976511003),(1489,76473745632148873740386504),(1490,76473450479738995181469900),(1491,120960976576587),(1492,4722875446807511941168),(1493,9335169527061367455961),(1494,940873120095347694268727517276),(1495,74962293209725407650775240),(1496,132505110683753),(1497,8633859902864313901102),(1498,132506990485703),(1499,132506990485680),(1500,14351864145614947368966),(1501,916177787583101432530488442964),(1502,1085496717980950733),(1503,1630361895557636173),(1504,13318999609771288756258),(1505,76473192009122789901680778),(1506,1053953924913266859),(1507,1089975025887764626),(1508,73146911988722182323912850),(1509,8929066404872709161106),(1510,1139543212648243401),(1511,1950157049103310870),(1512,8929215044004330766538),(1513,1090000317138518221),(1514,73148683047312037668110543),(1515,9298140916629865365708),(1516,70730278001255868624650444),(1517,76171182131347189529133243),(1518,1058466323519676623),(1519,9298244509318174605513),(1520,1666447868389384242),(1521,70730278001249820706291850),(1522,599233709292125307270466224332),(1523,5132048865549338324706838818947273),(1524,13577380161131920351249),(1525,73148129640483477639520461),(1526,76472675234545006568734782),(1527,8670987639222433071242),(1528,1139539913106481325),(1529,1139547609687875765),(1530,8929070911221921120426),(1531,921139219441970303187357958226),(1532,15089887040847741206545),(1533,1103511116020621519),(1534,76473708765686172980248776),(1535,13208413748962376736809),(1536,128107064975561),(1537,1085495067505434827),(1538,623997044324487280414646984908),(1539,9335137998015148269772),(1540,1026940026280861897),(1541,9298244509318241714379),(1542,9298244509316563960009),(1543,1630397080533745738),(1544,3039575),(1545,9335169527061703000269),(1546,114363102470279),(1547,103367400751576146292432918),(1548,103367400751576146292432966),(1549,1139544312226742453),(1550,4612231017210124419132),(1551,232760536037201907819716591638),(1552,94907170881826359653916698),(1553,120960239395017),(1554,75264561522083467676516554),(1555,1058448728715903115),(1556,9335151512112900833489),(1557,72846340947973834312122568),(1558,76473745654662473696542925),(1559,8633913996643820191879),(1560,14315123789751940145186),(1561,11745443879),(1562,102816485294234),(1563,842273196279382070),(1564,8670987648019868237962),(1565,139104060350652),(1566,13423288457),(1567,8892389104352958570671),(1568,9335079442422691332250),(1569,1035927981598785670),(1570,1139544860908757171),(1571,120960977551507),(1572,8634058125577939419274),(1573,9187564045425740382425),(1574,1053962173465280650),(1575,614092012594657280801826586802),(1576,8929215044004330766490),(1577,1085481323207401670),(1578,1103514961828012178),(1579,130303940485293),(1580,76473708761179824573505709),(1581,14698602643),(1582,138551150141612),(1583,138551150141617),(1584,3505147116622755110934),(1585,4722645736286333485078),(1586,98416425255046),(1587,70730646787499311108415622),(1588,38687913889675890709995542),(1589,3505147116621949804566),(1590,96217066455174),(1591,64987437582166171482939526),(1592,1441222253462552605),(1593,4243179011907105775638),(1594,138554572284028),(1595,1026941125456904346),(1596,1058470171944542378),(1597,13651113095329265180727),(1598,15975159617400802197542),(1599,11437499273745889943590),(1600,102266863288378),(1601,15369633904),(1602,1445689568937787430),(1603,963870935705796694),(1604,73148092724475682144600210),(1605,117659959222411),(1606,963870935907123286),(1607,3505273217412187340825),(1608,95665162469422),(1609,1139531665762648237),(1610,4243179011357081313302),(1611,1058472370632253579),(1612,8412526042313250930856),(1613,1049465171377447046),(1614,119859049332826),(1615,8412553066109837049914),(1616,71333338764784021524627473),(1617,71333560152741101678542877),(1618,1089992620019769490),(1619,100617059385479),(1620,76473708765686170228523181),(1621,9335169527061367193780),(1622,9298244509318241452204),(1623,12550586515),(1624,132502896615590),(1625,102816082665626),(1626,71032804599555056316268682),(1627,102816753819818),(1628,101716571013289),(1629,102816351084694),(1630,846779546699489450),(1631,1562805702123634726),(1632,76473487157030168680571050),(1633,837765749569536138),(1634,74962293205222904917500072),(1635,1085495068847669424),(1636,56826228627673894269403165),(1637,1139543212648366256),(1638,3122240455364105195389047207106953556619509767),(1639,100949253964441708053258310),(1640,1053944578930204827),(1641,14429929535),(1642,1761465),(1643,8634062630277010899082),(1644,986406528444915883),(1645,968367938464727174),(1646,810743601982406719),(1647,120409141239978),(1648,98416626581638),(1649,8929278042715825545322),(1650,1135040155125456912),(1651,8929205985121787617370),(1652,73146911988722732079726738),(1653,1139547611231781052),(1654,1080994218402095276),(1655,96768768680071),(1656,71032730812578761746538634),(1657,126456051843135),(1658,614092012926716688527107997874),(1659,614091408057942482793086238886),(1660,12214329360),(1661,138553297944777),(1662,16309371107),(1663,73753440960891748728823955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2538712,get4 s2538712 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2538712 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33b62ef8ced0bc1 0x10e41da4d01843a 0x340e2b485a3076b 0x6fa642cc850549) (w 0x5342a34d05804e 0x342625a85369a0f 0x2bac5ef4d0b8396 0x1bc452c4bdf857a)) (q (w 0x24f42f146f18a2e 0x163414685de9a1b 0x32dc3c389e69a1f 0x344e57584729a23) (w 0x10ca68ac5170bbd 0x1bfc2504d178636 0x34660b284e28dff 0xa52326c64d0c05))) (q (q (w 0x22e2149c2930216 0x307a14ac47711ca 0x10443b548e58732 0x10443f24d1b904e) (w 0x1d9c2cf85ab0fea 0x10443b44d1d8fba 0xc1c26e4d1f901e 0x1d94208868689bb)) (q (w 0x2bc097802c9a43 0x2d5615e8b549a47 0x349606780d301e5 0x1572693c17d0379) (w 0x30461cc8c171822 0x5440a5c14b037d 0x303615d8c0c9a53 0x34ae15d833b116d)))) (q (q (q (w 0xc6c23b8cbf0869 0x3340794cbf8bd6 0x3192696c0e701a2 0x34be135826d02f2) (w 0x88a698c29b0ffd 0x174404881e30ad6 0x19944b280df04b2 0xb1a699c27b0c42)) (q (w 0xa442f14d358b1e 0x1c6624887189a6f 0x120a399c4910e65 0xf6c01744838922) (w 0x165e0d28596805f 0x3292143c3d5050d 0x12542944ca5811a 0xcf614d833c8a53))) (q (q (w 0x1f1a643c0b3190d 0x16145ae47c78056 0x2ae62f88ab896bb 0x198a391c0130e45) (w 0x17bc5144d39870a 0x2ac62f88ab09453 0x316260bc465182d 0x119c1024c59821a)) (q (w 0x2a7e2338a9e840b 0x3232182c30515b5 0x42c6544adb9222 0x32a62fa8d0a991b) (w 0x2eba5ccc5ef1731 0x119c5a04baf8b3a 0x286e14c8a1a9683 0x244a637c00918dd))))) (q (q (q (q (w 0x17e44ae4913853a 0x5ae076816a92bb 0x116a685c29b11fd 0x414662445b858a) (w 0x2c662f78b18998b 0x2e42168c46905a1 0x17c44974b918bde 0x275e2f989d6925f)) (q (w 0x142a392c5f10e49 0x119c100450b891a 0x264623289908403 0xcb260fc465183d) (w 0xa645b6432d891a 0x34ee14d8c6296db 0x1d1208bc0eb022d 0x17e45c247458916))) (q (q (w 0x309620e8c24970b 0x1bd2340c29d0d01 0x17dc58d46f588d2 0x2cc62fb8b309637) (w 0x33fa60cc4651831 0x17d45d642038406 0x286e2f98a1a975b 0xf4a489c5f31225)) (q (w 0x17e468543d3801e 0x2f9e15d8be699ff 0x1b1a4c2c4651309 0x17cc5b646c788d2) (w 0x2e160ea8b8496db 0x12ea472c46511c9 0x17e434044bb88d2 0x12b42b28a388d03)))) (q (q (q (w 0x13c21d833a9a17 0x327e40e8c9e9a7b 0x20a469fc28513ad 0x350e23b84a29a83) (w 0x31da597c009165d 0x13fc4704d45865e 0x167c26d4d478a02 0x278615d89e09a93)) (q (w 0x352e0df81271931 0x39a6a6c1870379 0x1b2c23d4d4f811a 0x354669280e688f7) (w 0x2e3e1b48b8f06d9 0x354e24984950a8d 0x355642982cf112d 0x355e09881271361))) (q (q (w 0xbba4f0c9e109b5 0x281a6accc4d1a56 0x276c1f74d5b80a2 0x17ac2f482cf096a) (w 0x225c25a88aa93b7 0xb041e48a2c9abb 0x1440c04a2d857a 0x1fd26afc4f309e2)) (q (w 0x2bc6364d618b3e 0x25b40734d638156 0x25b61b48ad300a2 0x26426b2c32f1425) (w 0xc042394d678732 0x13cc386852a9ad3 0x224c25a88a68a57 0x440098c6c9ad7)))))) (q (q (q (q (q (w 0x4bc05782449adb 0x35c605588d89adf 0x3400880130d0d 0x15b44324d739112) (w 0xc6c2734d7590c2 0x246e0b7891a9aef 0x1f926bcc08504d5 0xe642ab4d7b8b56)) (q (w 0x148c54c8b749afb 0x2c1e25a8b069aff 0x223216bc41305ad 0x360644488850ada) (w 0x1a1c49a856d0c7d 0x360400680110026 0x17602e81a89b07 0x3e26c2c17b09e5))) (q (q (w 0x124400680110026 0x36260fd87229b0f 0x362e3ad8379109d 0x3636452856d1141) (w 0x363e3d1844f10e5 0x36463d0844f10e1 0x88a315c62b0cdd 0xdb21e6c3cd0796)) (q (w 0x15b4407466f9496 0x23c1354a4b901a 0x33f667e8568811f 0x183a6c9cd1f0ffd) (w 0x2b82307c269151a 0xda2570c4d9060e 0x12d42dc4d9588e2 0x24c04b80529b2f)))) (q (q (q (w 0x2ae26ccc0e101be 0x2ae2505cab11416 0x42c6804d9b936e 0x36762088c169a03) (w 0x17ac2278b811451 0x6942794b818732 0xe6437a4d9f8a56 0x49e09381be9b43)) (q (w 0xda24f0c9e11959 0xe1c2a54da380a2 0x1de16780769b4b 0xa1e143846d0b91) (w 0x23ae20880a711d5 0x9aa6d3c1f10459 0x169c5844da9851a 0x261c6d5c777126e))) (q (q (w 0x115422b8b689b5b 0x1ddc6d58dad1612 0xa140ea890a96d3 0x30343be874109fa) (w 0x179c224832f0ef6 0x115416387610bd6 0x11643c184570eee 0x1674584490b86d2)) (q (w 0x7245c84dab9216 0x15b469f87609b5b 0x1e042f585a30efe 0x242c5848dab1b5f) (w 0x179c6314dab8892 0x262c3c14c638bd6 0x1ddc4858b091b56 0xa140ea8b0e9217))))) (q (q (q (q (w 0x12d4587c5eb0bce 0x1e0c2ce87610f02 0x24f43be87411612 0xdbc1c18387126e) (w 0x1ddc5b487791216 0x1dc42ce8dae9217 0x2bbc23484590f06 0x242e224890b0ede)) (q (w 0x2da605580af0ec9 0x1a22591cb230bc1 0x21f40098011001a 0x4c00680f49b57) (w 0x4400687b69b5f 0x1ff26d8c8470026 0x2a26d9c849023a 0x11dc6d04db5921a))) (q (q (w 0x1fe03f80e69b43 0x21aa540c2991501 0x19641154db788ee 0xa8423b811d1a32) (w 0x62402e465983e2 0x6260f8882080bb 0x36e63ad8065109d 0x31fa51dc11d1475)) (q (w 0x246a64c7f8532 0x4c00686709a9b 0x18fa6ddc8790022 0x31f42f6463f8026) (w 0x203c08e889498fb 0x72c5278ca89b7b 0x37060bd8a769b7f 0x23ea322c6450549)))) (q (q (q (w 0x367c0de4dc3825e 0x31ee1cc8c7a9b3f 0x257a6e2c09f16c9 0x228a6e3c6910be6) (w 0x10ca6e4c5f90bee 0xcd427c46138c26 0x49600f81249b97 0x2a7621283bf1539)) (q (w 0x2492326c64d03ed 0x29b42714dcd99de 0x96c5d084e69b9f 0xda25d0c8df137a) (w 0x4bc6964dd18662 0x37560ac8dce9ba7 0x19ba6ebc32f1695 0xa6446b4dd983c2))) (q (q (w 0x1f0e14c87c29bb7 0x1eea59dcb3b0bd9 0xdaa6eec1d903ae 0x37865638ddf976a) (w 0x15726f1c1c30379 0x15ac2b443a18742 0x2a8c224843713ae 0x1c4c5a583750616)) (q (w 0xa6442c83870f96 0x379624082790b96 0x21643e58c09058d 0x37a60ea874e9bcf) (w 0x379c23984491b8e 0x15ac67e83ab128a 0x217c27e84b513d2 0x17cc42c88631bca))))))) (q (q (q (q (q (q (w 0x27a642d84df04f2 0x1f1a6e3c4551809 0x96c0ac81c114ee 0x371412c4de5960a) (w 0x253446f8da71bd7 0x37be0f882991bdb 0xa641b58b7f1bc9 0x12d40ea87249bcb)) (q (w 0xdbc1c3874f10be 0xa9c33988df1bca 0x216c13c85f30532 0x37960158c4c8e4b) (w 0x37c60e08c430012 0x37ce582825b02b2 0x9e414c88df13d2 0x280c392885d0b32))) (q (q (w 0x17cc14c89ef0a9e 0x1a2a392c81704f2 0x143c5718413082a 0x17ec0e186030332) (w 0x4640df80530c12 0x27c4a981130242 0x30412a80c501ce 0xa9c33b861b0cea)) (q (w 0x79413c82990be6 0x15ac04e425583de 0x14a04ec407129e 0x24423a80dd17fe) (w 0xeac2c483d90ad2 0x34cc224809d1a26 0x8bc3dd80cf014a 0x44c0a381d701ce)))) (q (q (q (w 0x5640e081bd1432 0x1e4c149825504b6 0x20b43a78771049a 0x172c3dc885910ae) (w 0x25342a78a030b32 0x19d431086cd11be 0xa9c33988d715e2 0x9e442d87250be6)) (q (w 0x205c0f781e50532 0x37ac116409d8ffe 0x19cc46f894d013a 0x17cc14c8279054e) (w 0x1d3a04ec7ff102e 0x27442f84b517d2 0xa641538679136e 0x216c40b82790be6))) (q (q (w 0x153c50187251082 0x37b4339409d8b42 0x9e42f98299054e 0x9563ff886103e2) (w 0x205a287c1591bc5 0x2bc204ec09d04aa 0xa6446f88d71be6 0x162614c8c2084ab)) (q (w 0x1f2a095c12b037d 0x115c5f5472586fe 0x28cc11647cb8582 0x96406081e30532) (w 0xa9c339894d11be 0x2740f187ff0532 0x27640b82790be6 0x332a2c4c8df0b11))))) (q (q (q (q (w 0x15ac4fd49e98996 0xdc42ee854710c6 0x34ce6ed881697d7 0x162615385890ce5) (w 0x12d42dc8a470a6d 0x37b62cc88629bd7 0x267a6f9c94508e5 0xf042bf4df58532)) (q (w 0x15fe31986028783 0x2c54221856b17c1 0x2f862668cc68c67 0x37d26fbc67d054d) (w 0x205c3c98df584ee 0xa6453e4df98386 0x37ee0ec885e94fb 0x37f60738c8b0671))) (q (q (w 0x5840b44dff888a 0x96412d801703de 0x21046ff80c11296 0x101c2de8de7097a) (w 0x33f423983c704aa 0x15042908df910ba 0x13ec684885f0a2e 0x16642ee885b10c6)) (q (w 0x1ee442b882d0b42 0x19cc46f809d10ca 0x19e44db86771182 0x9dc14c87ff0546) (w 0x82c0e188170f26 0x68414882170442 0x29f46e28da682c3 0x25340b0816990c2)))) (q (q (q (w 0x1ffc151867311be 0x205c3c982770532 0x34246fd41618386 0x13ec0d288630f76) (w 0x178c42d85810b0e 0x252e0e185a10bc2 0x29f406086331609 0x5844a5886103e2)) (q (w 0x273446f809d10ca 0xa8c33c89b70ce6 0x1e4c13b82990ffe 0x2c120b0c1c3102e) (w 0x29f423b80c114d6 0x166c2cc885b10c2 0x21744e689bd11be 0x75c0ec87bb0de2))) (q (q (w 0x17dc2fc886310be 0x21940b0879304ee 0x1ffc1518673013a 0x205c3c982770532) (w 0x41c09b41618386 0x69c0df8d4d0522 0x21945f585170c67 0x37b24a5c161013a)) (q (w 0x217c3a781d51bd6 0x21942d0885b1296 0x26dc33b88c1013a 0x9dc14c82a70cf2) (w 0x237c0b488170f26 0xa641538673129a 0x205c3c982770ffe 0x12d4689885e82d3)))))) (q (q (q (q (q (w 0x101c33b88c10b72 0x1604431894f054e 0x178442d856b0b0a 0x219414c88590b42) (w 0x205c3c98277013a 0x37bc339416982d2 0x5a44308299054e 0x205c3c982770ffe)) (q (w 0x175c2df854682d3 0x177452c86328b03 0x344a2c0c59b0b02 0x16042f0858b0b82) (w 0x17dc2fc886310be 0x58404e886510b2 0x12f4316416182d2 0x18a430080310232))) (q (q (w 0x5b426f82548063 0x216c43180310c7a 0xf40c685a10b32 0x38443081e503de) (w 0x188453e825b04b2 0x19cc33a867711be 0x1164582874f18e2 0x1ee442b882d0386)) (q (w 0x21940d587ff0532 0x9dc0b08449013a 0x1622018c8170f26 0x219414c8459160a) (w 0x1e4c13b8161013a 0x2802018c031102e 0xa8c33988df14fa 0x2c145f082770386)))) (q (q (q (w 0x24f422c845f0f26 0x17dc2fc886310be 0x205c14c88590062 0x58404e88650ffe) (w 0xf62fa8d968063 0x131204ec11d0e01 0x58625184a705ee 0x2ffa0b4c1c90e9d)) (q (w 0x7bc572860908f6 0x15641e0855c82db 0x11e42b88558831b 0x15220f2c6c901fa) (w 0x6411742558a2e 0x56c4a686cd02da 0xa94322867302c6 0x1ee442b882d02d2))) (q (q (w 0x5b608e85f70532 0x5b40b281690c89 0x5b608e85f70532 0xf0614c81691909) (w 0x17dc1e081f102d9 0x9dc3c9416d823a 0x17f40b6c16d08f7 0x1ffc01887e510c6)) (q (w 0x7944f24581902e 0x1cc0b1815b0c0e 0x2734116825904ae 0xa94339894d11be) (w 0x1ee442b882d02d2 0x45408d816d0532 0x27ba08ac5f70782 0x4540b2825711be))))) (q (q (q (q (w 0x218c2fb82990b02 0x205c3ff80310fca 0x340a08ac81708f6 0x45208dc569011a) (w 0x27463f416d8b32 0xa641518673129a 0x1ffc3f281690b5e 0x205c0b6886108f6)) (q (w 0x1694018c1150062 0x13e40268c76813b 0x5b626787ba822b 0x177a0f2c16504ad) (w 0x1572152c21d0436 0x2edc68643c188ee 0x162613885e48b03 0x16e42de83c30af9))) (q (q (w 0x17965cb85148baf 0x5822fec3450a29 0x1f0a0b0c60b0db6 0x205c43282790be6) (w 0x18ce0e1897c8c53 0x5f450d8c8716c9 0x28e440b84f302b2 0x151a31ec0310b4a)) (q (w 0x13ec31e81c313f6 0x19dc4b288c10b9e 0x205c13c85f30cea 0x17cc14c82a710c6) (w 0x231231ec81704f2 0x217c15386db896a 0xa642d28d750c7a 0x205c43282790be6)))) (q (q (q (w 0x18f642d803110c6 0x2a7425082f50b6d 0x7ac5df85050e8a 0x28a42e783bf00fa) (w 0x2594460811f0b06 0x19dc36689bd139a 0xa9c23b86730cea 0x16944308d7505eb)) (q (w 0xa643dc8857105a 0x205c43282790be6 0x216c314803110c6 0x16a43f2863d10ba) (w 0x5a45b643bf8062 0x14161df881710ca 0x357c279819b1989 0x19f40b486908c53))) (q (q (w 0x18a427d85cf0e62 0x6ac40b82790be6 0x1b6c348463d9472 0x216c31e885f0396) (w 0xefc40b88650be6 0x16a4431809d1aea 0x20b417a43bf8062 0x17cc14c87b910ae)) (q (w 0x16a442d42f584f2 0xefc42e82f50c7b 0x141404e88611aea 0xc440b886510c6) (w 0xbd65828816813b 0x276018859f0139 0xaaa1dfc3871bc1 0x1b6e2fb85058532)))))))) (q (q (q (q (q (q (q (w 0x349c1c38389066d 0x1cc628b854909e2 0x1cc43e1cde910bd 0x235c33986db0386) (w 0x205c43185f70532 0x1cc6018809d0e66 0x3164462c6f11a6d 0x1b6c3e1894b8a2e)) (q (w 0x1cc422c88d70ce6 0x218c2fb82990b52 0x1cc640b8031013a 0x1b6c0e1847b1841) (w 0x17dc14c8b470cca 0x17dc17a8d330ce6 0x3342332c81710c6 0x1b6c0e181bd14ea))) (q (q (w 0x2d1c36f89ff14d6 0x216c46b84770ce6 0x217433284590b52 0xa642d288610e62) (w 0x17dc04e8031102e 0x17dc6ed466590c6 0x134416346db902e 0x17dc28288168e63)) (q (w 0x218c36d867302d2 0xc20b4c6650fca 0x252a0b4c1690b3e 0x21641df8af108b2) (w 0x2bc2282c0310b52 0x2c921dfc859077e 0x1cb455186658796 0x11645d585dd1826)))) (q (q (q (w 0x16942d48505077e 0x292425143bf8062 0x19cc46f86cd04b6 0x16e42a88299054e) (w 0x19dc46f88c104b2 0xbd423d82a70ce6 0x21842f388170532 0x16a442d84b50b4a)) (q (w 0x5a41df885f0062 0xa4217ac863013a 0x178c2ee822114ea 0xbd604e82f508b2) (w 0x249c3398b051389 0xefe0b285e70532 0x21742d487330c51 0xe1c2a481c3077e))) (q (q (w 0xc457882f50fca 0x141640b816908f6 0x42c0ce8a991239 0x21743998d5f09e6) (w 0x141442f81cb077e 0xc440b85a508f6 0xbd43f28169013a 0x2a8c3148b2488f7)) (q (w 0x2eac60987331626 0x88401885a50b52 0x88622c85e30bba 0x11cc42d836f0d2d) (w 0x26dc2d28bab0b52 0x217c0e589270cf2 0x11642f182710442 0x205c17a87e508f6))))) (q (q (q (q (w 0x5a42f3809d0062 0x25b419d422190c6 0x145c290838706d2 0x23343088d0885eb) (w 0x217c3a785e703aa 0xc42d4885b05ea 0x5a4578822109f6 0x77a17ac863013a)) (q (w 0x9dc4f9894f0aa2 0x2a8c3c98b05080e 0xefa0efcaf10532 0xc0c13b89190386) (w 0x117c3c98a8b05ba 0xdac0b281df127a 0x216428b838710ba 0x18f20efcaf109f6))) (q (q (w 0x1f940ef885f1b7e 0xa642d2886105ea 0x179c04e8031102e 0x88427d886302d2) (w 0x19f44608b3083bf 0xc4c27086e70dc2 0xe1c551840706d2 0x4bc1218d5085eb)) (q (w 0xf1c2398541037e 0x11dc17a8b2517ca 0xa6428b852110ba 0x88427d8863102e) (w 0x216c2d2886108b2 0xc404e81df0b52 0x37a45278d08877f 0x16a442d83bf10be)))) (q (q (q (w 0x179c01888170532 0x88427d886302d2 0x216c23b82f4877f 0x2c5433e8a1485eb) (w 0x2f9468c83cb0dce 0x216c17a8477164a 0x21742d285a910c2 0x205c14c85170a42)) (q (w 0x218c0b485e70062 0x77c22c822109f6 0x2761df87e5013a 0x205c31e82991b7d) (w 0x218c0b485e70062 0x27442f822109f6 0xc42cf83bf0fca 0x5a66cd8678813b))) (q (q (w 0x77e3d0856d0f49 0x7e2110c3991421 0x67414b41f98ca6 0xfc217ac26b04de) (w 0x2a21dfc2af0566 0x70c08981b1037e 0x3bc03c81f88363 0x11ee0e882aa83f3)) (q (w 0x1e42145c62b0515 0x97c0de4505850a 0x235c339824e8aa3 0x18a614e87668c23) (w 0x18fa315c0111b5d 0xa744d6463d910a 0x1fcc54f87ec8c7f 0x2292329c7e70fc6)))))) (q (q (q (q (q (w 0x1ba236dc79f050a 0x1ec2fd47c38bf6 0x19c1af8433085e 0x122c2db406780d2) (w 0x3043344069891e 0xa9c47f86da80f7 0x19a613b874286bf 0x32e300861f0195)) (q (w 0x180642584fd1099 0x187e42980650ebd 0x4400680130d05 0x252e4de84e6924f) (w 0x18aa1c9c39313ed 0x27160a8896d8336 0x207c4118d97104d 0x44006866a9403))) (q (q (w 0x220449340138026 0x293e1678890924f 0x214a009c8690025 0x18042e94ae58c02) (w 0x35d42e84b0590a6 0x357a589c86510c6 0xf542ca4b978a2e 0x2fae0bf84f88b2b)) (q (w 0x23ca610c4b50451 0x149433242e385c6 0x14962f085e30b26 0x338a332c32f17dd) (w 0x30043894c8589fa 0x32aa662c3750926 0x13c5034cd18b3e 0x1d74032885099c7)))) (q (q (q (w 0x340e1a88d3c99fb 0x96a12cc29904b1 0xa6412e425b8532 0x95e14c825684bb) (w 0x34025efc2bf17bd 0x119c6674d018436 0x2fa62fc8be8999f 0x35e257bc2c315ed)) (q (w 0x17e447f4d19810e 0x34262fa8d0891ff 0x26c2127c29d049d 0x117c34f49b19aa6) (w 0x349e0858d7e8d3f 0x18e2516c3c71459 0x33451a463981da 0x144624685109a67))) (q (q (w 0x2f82309c2990c25 0xacc54e4be1857a 0x179624685e4953b 0x2d4248ccd531231) (w 0x17e46df4b518532 0x28ee1508a3a9a6f 0x2cea53cc29b14f1 0x119c0334b3b8532)) (q (w 0x34f614c8da680cf 0x345a47fc29d11fd 0xa640f24d1788ce 0x1a7e2c2869e83cb) (w 0x30426a8c5f7049d 0xa7469b446588ca 0x29e62fb8a789823 0x1da5d0c2991741))))) (q (q (q (q (w 0x2ac07a407788d2 0x357e0738d37815e 0xedc1e482c117c5 0x9040734be399ae) (w 0x35fe684886e9af3 0x155a5d6c9651759 0x23044e485b70936 0xe6421889850d76)) (q (w 0x16de22c84728937 0x164c2398bfb16a9 0x366e22c8b150df2 0x205a6d3c47708c9) (w 0x3243d248179a36 0x2064227878c9b5f 0x37162d486709b7f 0xfbc60b82cf10d5))) (q (q (w 0x379e1df882c9bc3 0x37ae42e84110ef5 0x19426f6c1ff01ed 0x10443bc4007800e) (w 0x27844d8465190b6 0x173c22781de93c3 0x339e2e78ce70ba6 0x27826f7c37d0c9d)) (q (w 0x18e20a5ccad0296 0xdec6f74045808a 0x26c462b814a8c73 0x21ac6bf88728297) (w 0x35fe0978d2498af 0x84a6f7c15904ad 0x5bc3154df9812e 0x37fe07a852a9bf7)))) (q (q (q (w 0x26ea6cfc17b1b3d 0x6f427a8369034a 0x1a0a700c17d0666 0x1fc2701cd3312ee) (w 0x20dc2854e05853a 0x8f40e04e078f92 0x9ac0ff80f49c13 0xcbc5034e0b84da)) (q (w 0x383e06686849c1b 0x1a1a6e5c17d1b95 0x3172708c0cd01a2 0xb3c4274c5d963e) (w 0x35e66bc826e9c27 0xa743084e1582fe 0x385e27d84e48c23 0x224a1e0c3990781))) (q (q (w 0x384e60b83ef1c26 0x349a14fc29f058d 0x38665cb8a45033a 0xa7a70dc353158d) (w 0x281a1c0c2c10702 0x6745cb4e1d8626 0x3c5a24e1f948a 0x388666f8e0b00a2)) (q (w 0x2f0a5b9cb731c15 0xaf437d4e0b81ee 0x8646224e23858a 0x2896512836a8433) (w 0x35da553c299154d 0xe741c94c4588ee 0x17ac2f389f08727 0x389605780e693e3))))))) (q (q (q (q (q (q (w 0x2f8a713c3271595 0x2052714c00b0012 0x274234879113e6 0x28b651683b69c57) (w 0x12f42de83e10949 0x56c303811701fa 0x1b34460825b02c6 0x19dc0f581f511be)) (q (w 0x72463889f10ce6 0x96a0adc2770bce 0x7ae6388163923e 0x6fc0e081c302b2) (w 0x9dc0ad8aff025e 0x1ed442788490f22 0x2144422882b102a 0x5c2f3809d08d2))) (q (q (w 0x16940608afd0b3e 0x25cc05780e70b52 0x143444c41f5815e 0x129644e888f0ef6) (w 0x207c303c50d0ed5 0x14343f84e2d9046 0x38c60a681e09c5f 0x38ce455850d0f05)) (q (w 0x31c423b8ba10ce5 0x179c3d188a704ee 0x1d840ad877e9c6b 0x1db43b187750e82) (w 0x38cc22c8e350a1a 0x228271ac1651436 0x228c3cf875902b6 0x38d43e6883910fe)))) (q (q (q (w 0x209c303882282b7 0x5940f5415b82b6 0x56c40f879b1346 0x38bc3b3415b8bce) (w 0x12940ad87f50fda 0x86c122415b9552 0x2c540d38291042e 0x10841e88e2315f2)) (q (w 0x340c1b584730056 0x56c5458b4b070e 0x167c00b80090cca 0x39c06a809d0182) (w 0x16942d48733015e 0xa446cd415b83ea 0x2d2c10881e1020e 0x6fc6618a13065e))) (q (q (w 0x1ccc2d2815b025e 0x2bc0fa80e701aa 0x28e20adc59f0012 0xcbc5208bef05ce) (w 0xf8437f41f58012 0x98c58a43dd87ba 0xf8619784f9172a 0x37ea303c2e71481)) (q (w 0x366e0df81c1029a 0x27c26fdc2851839 0x1943fa49f1933a 0x56a717c75d10a2) (w 0xb5c2de415b8b56 0x19dc36688c10942 0x23341bd837d0ce6 0x179c25a81d51752))))) (q (q (q (q (w 0x386c19d42d78bd6 0xb5c5888b4b070e 0x2442e8d2b08ee 0x218c4a08949002e) (w 0x195c578802f10ae 0x14dc49e8a469283 0x23044db82df0b72 0x19dc33c886506d6)) (q (w 0x2ea44668b9106de 0x17ac2f384b503aa 0x24cc6d687e48a6f 0x2b1c015851711f6) (w 0x2c44545838706d6 0x281432b89410a6e 0x2c2459787930b52 0x2154431874f15b6))) (q (q (w 0x8942f5894915e2 0x56c017859f0012 0x21ac233884882b7 0x21bc233884c8a6f) (w 0x291e23387509283 0x19b256dc33b1695 0x56a336caa108ce 0x26740f2415b8b56)) (q (w 0x17ac6a0878c83cb 0x244c48f81e49a83 0x7963ae88ab104e 0x1044155896707d9) (w 0x39a1f6c5eb0bce 0x5e4137491f81a6 0x35044ce89d692cf 0x179c25a8ba89b5b)))) (q (q (q (w 0x24f42394e1b8bd6 0x2334334874a9c6b 0x7fc5e14669854e 0x3c06b8b449c6f) (w 0x322664484469c73 0x149c08581a70a49 0x116459283a50e5a 0x38ee01b83108a4b)) (q (w 0x17ac6d64e3d89ae 0x16e40ea8ce49b5b 0x38fe25a85e71c36 0x1c741b489b716c1) (w 0x101c4df88d50626 0x235625a84fd0bce 0x22346c084fd16ad 0x2d5e25a85e710fa))) (q (q (w 0x2d860e181bd1551 0x42c0d386f91629 0x149a720c4591756 0x11645d58e4117aa) (w 0x19f463847cb8f96 0x143437e87610ed6 0x22b62f388ad0d2e 0x2824456897118d9)) (q (w 0x11cc1b7815b013a 0x22b622c85a50f96 0xcc452d8c6d1c15 0x116406a84450886) (w 0xeb606783ac97ab 0x2f544568a090ce1 0x11cc4a283ad02b6 0x11644aa85a50f96)))))) (q (q (q (q (q (w 0x25ba456c15b1c1a 0x22b4341496f81a6 0x11cc4a283ad0d0e 0x25542d2815b0f96) (w 0x167c22c896f0b56 0xb041a98bd08f97 0x32240698af4915b 0x14343b74bd5988e)) (q (w 0xcd44b88af49c87 0x390445685271c8b 0x11643e58bd51756 0x1dba293c15b0b4a) (w 0x39145f248ad88d2 0x149c239834f16aa 0x169422c87cb17aa 0x11a4428452782b6))) (q (q (w 0x149a720c8630f97 0x2352293c5ab0b3e 0x1a24338867f0ada 0x25c449a86830d0e) (w 0x28e4293821102b6 0x270246ac96f0b4a 0x1a1c34486711a42 0x25c449a8683124a)) (q (w 0x25bc46a847306de 0x28e4293821102b6 0xf7439f48d58b4a 0x13f42e684b508ee) (w 0x1a24338867f0ada 0x24d434189250d0e 0xcc464443dd8bce 0x56c6b883dd01a6)))) (q (q (q (w 0x169451c85270422 0xf762d588d50892 0x34c2d28a2d0885 0x1cfe0ad83dd15ea) (w 0x214239cc2bb0e71 0x235623488491c86 0x41404e82971c41 0x75471e88d5020e)) (q (w 0x149c2d2846d08de 0x34c57e8b0105e2 0x1cfc22a8457058e 0x2bcc0ad8d7115ea) (w 0xf762cf85ab07ba 0x144120826f0139 0x56c6718a0701ce 0x272293c3dd005e))) (q (q (w 0x56c49280e7019a 0xf74293802f190e 0x224c4d18c1c8a4f 0x16ac293473f912e) (w 0x17ac2f386688a4f 0x149c2d58af08cd3 0xadc1b543dd87ba 0x56c22c8aa30a4f)) (q (w 0xa7a4e0c3dd070e 0x302a6b8c4170832 0x1c4a37dc6fb0926 0x35c2710c3750926) (w 0x38826b8c3870836 0xdac16d8ac706b2 0x38f637d83689c43 0xcbc37d830b1815))))) (q (q (q (q (w 0x15b46d64e4386d2 0x19fc07a826f1c8f 0x392607b8687126a 0x27042cf87251989) (w 0x56c70683dd070e 0x26f470e84e09383 0x13ec0e182ab0ce6 0x326c5da8477198e)) (q (w 0x17ac2f3836b10ba 0x2a8c22f8e350cae 0xbc1c389490a4e 0x38360bd81da998b) (w 0x1f5c5228c8d02a2 0x117c04e8cc504aa 0x56c2cf85271546 0x21844a483dd070e))) (q (q (w 0x27042d28a39005e 0x38765cc8792998b 0x24cc203802f10aa 0x112469f87929c97) (w 0x218c6ba8e4b1546 0x21841ee85eb0b3e 0x331449985a5005e 0x12542a249c19382)) (q (w 0x35c471a4cc58926 0x2702725c387198a 0xf1c5f249c18b56 0x16946098c07164a) (w 0x2bc41ee84590b3e 0x2f92726c9c115e6 0x167c7268e451c46 0x56c57885a517aa)))) (q (q (q (w 0x1ce2711c9c107ba 0x56c5ea8e230582 0x27042cf8af10b4a 0x37ec3c8473988da) (w 0x11a4427885310a2 0x1f2a711c5eb013a 0x1f2e711809d0822 0x1f2c06a8a3515e9)) (q (w 0x242c0ad859f0b4a 0x2bc439c847308b2 0x9041374e239382 0x39360288d789c8b) (w 0x354711800f168a 0x242c2cf85a50f96 0x2bc439c847308b2 0x1f2c45647399382))) (q (q (w 0x5945d047cb813a 0x213c40a867308ee 0x72423482a91092 0x7041378aff013a) (w 0x116c121824104e2 0x1440698afb01ce 0xeb45ea8af5066a 0x115457e85eb0bce)) (q (w 0x56c579873915d6 0x27041ee8af10b4a 0xeb47268af4915b 0x2bac22a80d5088a) (w 0x2bc40ad8af30e72 0x19ca0adc9c107ba 0xf7648981651296 0x22b40ad859f0f95))))))))) (q (q (q (q (q (q (q (q (w 0x20620adc9c10b4a 0x214a39cc81508ce 0x56a456c87508ce 0x2b4c220415b8b56) (w 0x44419149138662 0x18e432186c90d26 0x26dc5828ab908a6 0x12fc2bb89bd12ca)) (q (w 0x253c33986750cf2 0x7544668c1d122a 0x1e4457e8411050a 0x108c2f585e70ede) (w 0x20ac4228b0115e2 0x11a4429860115f6 0x119c1bc87508223 0x1f8c23387e68647))) (q (q (w 0x1a4e523874c8c03 0x1b263c884670f29 0x2eaa4a5c5eb1505 0xd5e20d8ac906ae) (w 0x173a0adc5a902b5 0x17ac2f389c193aa 0x291e5be8b2493ab 0x149639687290a49)) (q (w 0x2d22394c9cb14f9 0x16745648bab07ea 0x149657585249397 0x19f44608a510b71) (w 0x17ac2f386fd0dee 0x1bf613185e28def 0xc9c5644a5189e6 0x21e45ab88809507)))) (q (q (q (w 0x2d1608e8c62960b 0x56c4058e1b100d 0x2df61988e3896af 0x2b225d0c1d51751) (w 0x14645644bd58652 0x2f565ea83689c47 0x1064726c889058d 0xa145584e4f8836)) (q (w 0x38864c38e209ca3 0xd441ac8939158d 0x27ae2f389ea9273 0x225a39fc73f1129) (w 0x37ee449879b1bf6 0x1d243fc837912b9 0x202c40887fd1012 0x363436d894e9ca7))) (q (q (w 0x230c3344e558bd6 0x209a461ce55155e 0x395e45387a314a6 0x354729873f1186) (w 0x1cfe0ad85eb0182 0x394e0ea83791c35 0x1ff440788070e92 0x208a72cc15b1016)) (q (w 0x396e450879f14a6 0x224c3cd8a53103d 0x22b43368b4c9cbb 0x148458d4e5f8bd6) (w 0x11c02d4e618bd6 0x398e08e8a60808f 0x239a000c0011999 0x339433c837903aa))))) (q (q (q (q (w 0x179c4a782a71542 0x388c58d48e78bd6 0x333620385eb198a 0x2372711c8c31bf5) (w 0x25545fe8ac9075e 0x2ebc39f4e65882e 0x2c941618b491396 0x110c2d385a3080e)) (q (w 0x3334711473f87ea 0x237472784070bd6 0x110c06a873f1cca 0xfd42d385a3082e) (w 0x12d40ea891487eb 0x39845d5894109f6 0x1b243498ac91cbe 0xfd456f8ae70a6e))) (q (q (w 0x101c2f385a30b4e 0x36045a6879887eb 0x21b239fc5eb111a 0xfd246ec84b08ce) (w 0x321447343f588da 0x24562f58285129e 0x27f429c85711a8d 0x26dc26084bf0b76)) (q (w 0x19dc33c8ba91182 0x214c0ea88cd06f2 0x1f6441f888b0ebe 0x395448a88a9113e) (w 0x226a5a4c5eb0bce 0x1a9427e84791776 0x12d44b489d50c6e 0x14d25a6c48b0b66)))) (q (q (q (w 0x16e4642856d1b16 0x20dc5a64baf8bce 0x23341bc8168969b 0x1e443a1879d03aa) (w 0x11ca642c79f0f4a 0x2fa46724ccd87ea 0x239c4ea85b31542 0x1e646c08d3e91cf)) (q (w 0xb1c2f58d47911a 0x112422b84550b46 0x362e1fa85b7199a 0x142c711c1e71bf1) (w 0x130441787bd10e2 0x16e42098415089e 0x179c3368e5f0ba2 0x230433a8965050a))) (q (q (w 0x2bb42f58b270cee 0x275a730c8ad02b6 0x1b2414285a30cda 0x38d44568ccd0892) (w 0xfd46c58adf15ce 0xeac59243f58bd6 0x2b3c3504ccd8582 0x1a861fa8af315e2)) (q (w 0x2bf4286c1d50a19 0x11a458081110ede 0x2b3c66686a08223 0x362e1fa8af115e6) (w 0x2c6c58081d511a9 0xc40f1856909d2 0x110c06080d51c56 0xf442d08afd087e)))))) (q (q (q (q (q (w 0x11cc35084070756 0x2bcc567815b0bd6 0x362e6c583f515e2 0x3902733c46910a5) (w 0x2f626c5c3f51b16 0x2b3c23986a10582 0x1a861fa8af315e2 0x11a44278a550ff9)) (q (w 0x110c06080d50062 0x2bc40ad8473078e 0x2f66208876e94ab 0x1a845e98a55058d) (w 0x2bcc5788acf1b16 0x17ac59343f587ea 0x202c73188908d43 0x1d4c5c28c8294ab))) (q (q (w 0x21a443e888d0f32 0x226c5c288709b17 0x77c2b68ce51b1a 0x13f425a89ea9cc7) (w 0xa1436d879d0f36 0x27ae2f58e6313ae 0xb5c36681210945 0x23346ae84770ce6)) (q (w 0x227c3af88a5112e 0x27ac454888b1022 0x1124710890b0b4e 0x398e0ad83db06ba) (w 0x1d6a734ce3d07e9 0xc4c3ab875f137e 0x1c8433e8369119a 0x37ec7348e55155e)))) (q (q (q (w 0x11cc203841705c6 0x168c1fa85eb1cc6 0x105c1718ac6937f 0x38842e9847309f6) (w 0x2e1433a88a312ca 0x363c3ae82850d42 0x21cc1fa85e70f46 0x362c4df889d1156)) (q (w 0xda41a98baa85c7 0x39c0668c66937f 0x31bc17283f918da 0x2b221fcc15b06d6) (w 0xfd449e8e35137e 0x34ea4dfc2e30b46 0x75416b8121014a 0x121c2f387770ea6))) (q (q (w 0x11dc16bc15b100a 0x392c43c888118cf 0x222443e8885130e 0xd742d182e3137e) (w 0x27aa171c3f507b6 0x1e7c452886f089e 0xb942768c42930f 0x26fe0ad836b06d2)) (q (w 0x31be2f3828519cd 0x31fc07380cd1051 0x225c49a811d015a 0x31bc0ef4ce79152) (w 0x25344b28ce70b9a 0x179c6a886730cea 0x1d7c69f874298df 0x1012672c5eb19ca))))) (q (q (q (q (w 0x362e1728d3b8162 0x31bc4088a4b0b99 0x93c33a89651b16 0x13ec1e489bf006a) (w 0x179c49c8ac7058e 0x38d467285a71192 0x11cc224815b07ea 0x20a249cc2e30b46)) (q (w 0x77c1968d99133a 0x16e468484890242 0x1acc4d588b1115e 0x1b3431088c1136e) (w 0x19cc33a86770cf2 0x19a425a81d5082a 0x179c72e8e5b1186 0x292c6d648c399ca))) (q (q (w 0x18ac09d88c31022 0xa4c060808b0446 0x100c0b9817b01ce 0xdac6218c6d0592) (w 0x5ce0ad824d1192 0x88e4498b910f35 0x5640da811d10d6 0x31bc67384fb09e6)) (q (w 0x19cc4a688d11472 0xa4e2f585e70556 0x20045028b910f15 0x2aa401a82931022) (w 0xb1c1eb83d502e6 0x1cec4ec83511b16 0x17ac2f38ce51272 0x56c22488c907b6)))) (q (q (q (w 0x169c51c84731216 0xfd471a82e30b46 0x33450d882682e7 0x1a1c05680e70182) (w 0x13cc4ec81591b16 0x2b1c45181d50e76 0x19d44b285d309f6 0x1d743d186a1050a)) (q (w 0x179c71a81731156 0x28e423984491192 0xb8c2d183f50b4e 0x5ec47e87ea82e7) (w 0x13cc14888d102b2 0x23340ea85df0ce6 0x21e43a9892708c6 0xb1424a8805198a))) (q (q (w 0x42424b810d0586 0x169c51c8173021e 0x168c0ad85eb08e6 0x2f541fa417385c6) (w 0x19f446687528527 0x169c43c8aaf0e42 0x4344448cc5124e 0x101c149810f0212)) (q (w 0x37fa0b9c2e302e6 0x168c6a342938202 0x16dc2398449159e 0xd9a171c1730bd6) (w 0x5cc1fa8a83157e 0x152c440436785c6 0xfe423b82d703b6 0x4241ed835d10fa))))))) (q (q (q (q (q (q (w 0x124c2d38879021a 0x11b4442873f1cca 0x101c1b388890b46 0x5ce0b983f505c6) (w 0x142c01981190c59 0x2abc25a81d5082a 0x13ec32b8ac71622 0x15e42bb85d30b42)) (q (w 0x275c4b288c11aea 0x1a8414286750cee 0x218c3a78e3510ca 0x25243dc882d0f26) (w 0x17ac2f3802f128e 0x242c0ad844902e6 0x10dc1b442d788e6 0x29a439f81e30ad2))) (q (q (w 0x1e640538411050a 0x21644448805111a 0x16dc5678491092e 0x56c239890b05ae) (w 0x2c4216bc17307ea 0x174c55784fb158e 0x19d433b89651182 0x1e4c22786a1050a)) (q (w 0x252416b84070bce 0x195c017886310aa 0x5cc2d0893302e6 0xda4004833a85c7) (w 0x2abc5888c070a4e 0x9c415386771182 0x108416085850bc2 0x168432b82e3127a)))) (q (q (q (w 0x101c1fa85eb0bce 0xbc431894905ae 0x387443142e382e6 0x218442a82d7080e) (w 0xd9e0b9802f05c6 0x2b4c1eacc8b01cd 0xfe60ad83d78676 0x9bc201c08701cd)) (q (w 0x23242768add019a 0x16b44e1836907f2 0xb8c5d582c107ea 0x24cc49e80310842) (w 0xbc0ad894906ce 0x792171c2d702e6 0x2aa425289f11c5a 0x390c0f18a7b006a))) (q (q (w 0x168462782ef0056 0x30406a803106d6 0xb040ad85e70886 0xf1c1fa82e317ba) (w 0xb5c0b9842107a2 0xd9e525881083cb 0x40c06a8a0f193d 0x40449280ff126a)) (q (w 0xeb4221867f0f5a 0xf1c489815b1386 0x79416b81730842 0x16b417183f5159e) (w 0x2b3c0f2815b02e6 0x274c413446385c6 0x1e043d180a7192a 0x118c431880f114e))))) (q (q (q (q (w 0x2b3c21083c703ca 0xb8c16b817302b6 0x40c1738c4e83cb 0x354148836b042e) (w 0x1a3c62085e10a46 0x2be41e383d1075a 0x25bc21082c117ba 0xfd40ad81e508b2)) (q (w 0x79617182d702e6 0xb5c0b982c50841 0xb8469d417383ca 0x106415e83b915d2) (w 0x11dc6dc41e595e2 0x21c216bc11d094e 0x1802171c84f08ce 0xb5c25384e31492))) (q (q (w 0xaac33986cd137a 0x24645da81c309f6 0x17ac2f382c90606 0x11dc0ad8aed057a) (w 0x2c1fac53705c6 0x118c6a7840488c7 0x2bc420c81e5015a 0x241fa41e591ba)) (q (w 0x18040e48b4487eb 0x39464a873907a6 0xee41fa8405013e 0x2f9c46e81e5001e) (w 0x1b240ad8aed057a 0x14dc2d182e30d26 0x10642398cfb0b4e 0x3f20f2caf102e6)))) (q (q (q (w 0x237423b850117fe 0x15c427d863916c6 0x16e468488450826 0xc8c45888af155e) (w 0x386c36688c1136e 0x12d433986770cf2 0x7944a088cd03aa 0x14dc24185a305c6)) (q (w 0x179c57786930b4e 0x2b9c0ad8aed0576 0x26240f2c17315e2 0x2ad40f2432382e6) (w 0x300449043f582e6 0x144c07d857c88c7 0xf0c31c86ed0e1e 0x26dc2dc8aaf1a12))) (q (q (w 0x19dc33c837b1182 0x75446684b51c36 0xfe426f84631622 0x195c2d6854f116e) (w 0x179c67d85cb07ea 0x215c41681e50576 0x1d3c431815b02e6 0x794611802f0646)) (q (w 0x36f463140fb82e6 0x7960ad880f0fea 0x1742191c1d51415 0xdee45286db1b1a) (w 0xf0e4508c951045 0xfd61bc82851415 0x275a231cce50eb9 0x225c14284678ada)))))) (q (q (q (q (q (w 0x17ac380879b13c6 0x1c6c3f944a587b6 0x144c5a283668a27 0xaac33b88c10b72) (w 0xd9e0ad85eb0bce 0x1fdc4d3851313ad 0x14450c83670392 0x10040728e49088e)) (q (w 0x17ac04f80ad0162 0xd9e0ad8ce5094a 0x11241b38a650809 0x174c08c892c86cf) (w 0x15d436689650946 0x275c33986750ae6 0x1e8c54782850d42 0x221c455889d114e))) (q (q (w 0xd9c40787d5107a 0x12cc2d18303094a 0xf6c17985eb0bce 0x169c224815b0832) (w 0x286450f8e4886cf 0x2b4058840101ca 0x3ca293c5a302b6 0x10140698a7b05c2)) (q (w 0x25cc62d8a6501ce 0x149e22485270832 0x342425a8be915c9 0x19d44b28ce506f6) (w 0x179c1558679136e 0x149c5548e2f0bd6 0xd9c59985a3094a 0x169c22485b7057e)))) (q (q (q (w 0x5cc07d841908e6 0x39456b8e4886cf 0x168c05680b10802 0x31b41708404894b) (w 0xb8620c80cf0872 0x174c2e6828503bd 0xb8407341df8bce 0x10ec5f742e19b96)) (q (w 0x120c07380d501a6 0x11cc2248367094a 0x5cc07d84190b6e 0x149e0ea8e1a8873) (w 0x15f65508e531b19 0x129424182e10871 0x16dc239844906ce 0xb860b980fb0832))) (q (q (w 0x174a149c0f90525 0x219408c8965125a 0x318c3dc882d10ae 0x104432884130cea) (w 0x9c458d82ab1b26 0x9ac29481c30416 0x284c65881bf0c56 0xbcc2f585e71432)) (q (w 0x2ccc268890b0892 0x322c04f8173057e 0x27921b3c0e502b6 0x230455587ff168a) (w 0x2bfc0e4824f0cee 0x335c2b386b906ce 0x179c04f8c8b01ca 0x153c57d815b15fa))))) (q (q (q (q (w 0xb84720890b0b42 0xafc59984b301f6 0x44c475436782e6 0x2bd4234802d0ffa) (w 0x35406780d30062 0x39c0ad85eb0bce 0x12cc181830f06ce 0x390448582bf1666)) (q (w 0xc3e07d82e102e6 0x75442083f510c9 0x2bf45808111190a 0xc3c2d6436795f6) (w 0x39040b9836717be 0xc3e22482e102b6 0x279447d8b4515fd 0x230455587ff0062))) (q (q (w 0x17ac2f382ab0cee 0x6fc57f436782b6 0x12cc1b381c30392 0x2a1c01380210622) (w 0xfd604f815b016a 0x5ec58d84110061 0x56c2f58a1909da 0xc440a780368873)) (q (w 0x12cc1b340378a96 0x2bfc09c80370392 0xecc17884470872 0x27c07283f50016) (w 0x2bf472080fb02e6 0x16842a7815b05c2 0x3664311867a806f 0xa143508c6b0232)))) (q (q (q (w 0x1e4440a8849014e 0x211441587fd10a6 0x2bd40778469002e 0x3540698e2b0062) (w 0x11240ad8afd0182 0x23642d080e71216 0x11b407d82e1006e 0x279201bc30f1216)) (q (w 0x168446a8841160e 0x7542a78e410bce 0x2bf44668679136e 0xb8401b8b010273) (w 0xd9e7338864806f 0x13ec0e188bf03bd 0x179c2648a930a96 0x27ec18841df8bd6))) (q (q (w 0x2a1c1fa80210ada 0x860ad85e7016a 0x2bfc4eb80651541 0x9bc135817b04e2) (w 0x821d9c3670bd6 0xecc4b98afd010e 0x2c0446686771182 0x1f2c06a85ad03be)) (q (w 0x11b4485830f006e 0x2bf472081730892 0xb841b380fb02b6 0x75448b89e48043) (w 0xc2c1ba8b010222 0xaec57d8473080e 0x1e4201bc36715fa 0x9ba088c79308d2)))))))) (q (q (q (q (q (q (w 0x111422184ed0ace 0x7bc30441df81aa 0x1dbc00080a718c2 0x1a2c02b819902be) (w 0x1ff440a88490e8a 0xc4234882b0f6a 0x70c2e9845303be 0x152c2bb857909f6)) (q (w 0x253c03485bd0a8a 0x4e4203830b1602 0x153c01b85a108e6 0x5cc17985eb0bce) (w 0x3ec0ad8afd1c82 0x19d44b282850042 0x1a8433b861b1182 0x617083670222))) (q (q (w 0x314201bca5b076d 0x43e5806981aa 0x3ec1708173057a 0x37745e240018042) (w 0x3546d4826f088a 0x8622c815b0062 0x29c647849f07d9 0x11a43fe88490ede)) (q (w 0x19dc46085bd0042 0x69c4da82a70386 0x2c5434785dd04e2 0x2c941c785610ace) (w 0xaec0ad85eb0bce 0x862d0840708b2 0x8409c8c071601 0x8672082bf0576)))) (q (q (q (w 0x1ff43b78c8f1081 0x19e44db853906f2 0x2c0408981d5119a 0x13ec28b84e90962) (w 0x2f445d58be50b5a 0xaf415d85e70042 0xc2c22c815b15fa 0x5cc00085b70602)) (q (w 0x213a000c2e101f6 0x216a010c86108d2 0x2624000415f91aa 0x2dfc07d419982e6) (w 0x5cc60681a78002 0x77e07d84590002 0x7be0008ab502e5 0x10ec6368403189d))) (q (q (w 0xda416f8331086e 0x3ec0b9815b06d6 0x313a170c1990002 0x10dc21d82df19c2) (w 0x5cc0ad88b706d6 0x15ac0cc800101f6 0x282422485eb13ae 0x3ec000819903de)) (q (w 0x1e4c286879a861f 0xa143a182850db6 0x242c0f78199061e 0x3ec22c81df034e) (w 0x22940ea8e32834f 0x69c432875f112e 0x11640f7819903be 0x2dfc17041a781f6))))) (q (q (q (q (w 0x275c08e856b0fea 0x2254053828512a6 0x218c40788ab0f46 0x112422c890b034e) (w 0x56c0cc80010bd6 0x11ca07dc1ef01f6 0xafc15e80fb1812 0x2752000c00102e6)) (q (w 0x236c33940fb850a 0x29543f8417388ee 0x69e05389508333 0x56c3ff84690ff9) (w 0x1dbc234877083bf 0xb862cc800083df 0x1d5a187c59d15e1 0x46464743b397d2))) (q (q (w 0x133459943ed8a16 0x457d8ab11602 0xfd61b38af30892 0x1ed451583ed1091) (w 0x2bfa1f6c1d51056 0x11a4032803102f6 0x13cc3318b0107da 0x25942e984fb07ea)) (q (w 0xa9c2b985750cea 0x2b3c14282f313ae 0x2bf41b381df0042 0x1c642cd8af30222) (w 0x242c18784590b3a 0x56c2f585e70892 0xfb617080010b5e 0x11a40538c951029)))) (q (q (q (w 0xfd60ef815b0062 0x7bc010841d00d2 0x13ac2398af10222 0x1a6170800107da) (w 0x1674034835107f1 0xda403443ed8002 0x5440cd8e0c87f3 0x100e2a484f30a8a)) (q (w 0x24cc142895f164d 0x179c20184fb0a2e 0x1e4c0ad80310bd6 0x4743224437805e) (w 0x13cc0ac817b0fca 0x179c14285d309f6 0x1e4c0ad80310bd6 0x5ec16f8c428873))) (q (q (w 0x9a224fc15b06d6 0x5640f184f30bb6 0x1f9408e81b50456 0x10e4432893d093e) (w 0x19d4468894d12ca 0x2c440ea88cd0ce6 0x1d3c1fc83ed086e 0x297438089490062)) (q (w 0xbc2ce87190b36 0x42d7815b0bd6 0x30121f6c44900d2 0x4143e343f9998a) (w 0xa1a21bca13030e 0x9ac65982970436 0x31b40738087086e 0xb7c181843b1886)))))) (q (q (q (q (q (w 0xb840ad836b06d2 0xfb42ce8a0908b2 0x21e03480010b36 0x20844118e511051) (w 0x11dc1ee449f8f1a 0x203440387490fba 0x127c30b88111012 0xc4c21d80e7013e)) (q (w 0x1124170815b06d2 0xaac33a89650b36 0x115c22a83f91552 0x403483ed08b2) (w 0x21921eec5eb0bce 0x1e4c42e885f1ca2 0x1e2c728880a893f 0x127c0d388111012))) (q (q (w 0xf7406a89f503c6 0x179c155867512ca 0x242c224815b0bd6 0xfe4554859d1412) (w 0xfb422c845708aa 0x39a1eec00100d2 0x21c177843b0052 0x1a41ee836b06d2)) (q (w 0x42cd859d07da 0x21e03483ed16fe 0x12cc23b89070941 0x13ec2af85450cae) (w 0x2c4436689650ba6 0x2c9c5c286730cea 0x17ac2f3844f050a 0xb84430885500d2)))) (q (q (q (w 0x13ac017874f0f26 0x36521eec001010e 0x21942e085dd06a6 0x252442e8acb07ba) (w 0x11cc2758069005e 0x1b721eec001010e 0x1f6c14284fd08ee 0x22144aa88791102)) (q (w 0x4343cc8cc510fa 0xc4c713810f0212 0x179c1ee859b17a2 0x13ac03482e10bd6) (w 0x40438473083a 0xfb64a486aa87bb 0xf741f6832f17a1 0x13ac239841d083e))) (q (q (w 0x41708069010e 0x1a62f58d3e8003 0x21e000836f0a4d 0x2332170c46f0001) (w 0x41b781d502d2 0x27344178a9a82d3 0x104c2468503089e 0x3ec0348673082a)) (q (w 0xbc36486a11cbe 0x2b9c33688ad05c6 0xe821eec2e308ee 0x182433986a9139a) (w 0x314153882f0f7a 0x9dc05080a50192 0x179c0f88c9514a6 0x2ba21d0c02f0bd6))))) (q (q (q (w 0xfb657880ad0162 0x2ba41fcc3a90809 0x115e1f68af105da 0x6fc0e085970df9) (w 0x1cdc01582d70c02 0x237457880010592 0xb5e170815b15da 0xac40b381bd0c01)) (q (w 0x150427184e102b2 0x123c2b881f309f6 0xf2c2ab855d0bba 0x2ffc16b8405071e) (w 0x1ce436689bd139a 0x250457583bd0742 0xd5c3648693010e 0xb84577800115be))) (q (q (w 0xb8c46e847715e2 0xb5e00b815b15da 0x1784677858f1931 0x180413881c318b2) (w 0x19cc12782a70556 0x179c1f6845705ae 0x21c4a08aeb0bd6 0x2b7c1ee83570d26)) (w 0xb845778ae70002 0x168c46e85a70a6e 0x2d795e2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1704031),(3,1338782651207984607975840436797446),(6,1026919682631073927),(8,1026919682631073931),(9,981883686357368922),(10,80273610948624),(16,1089988771393192031),(23,14630510679),(24,117660227911766),(26,918844286824349742),(27,1089991520709935315),(30,1693419988130340967),(34,247610677356250354299502420008),(35,11543994509),(41,16616688715103144019930474951534026758),(46,4787228084062333391904306187575434),(47,202867479404561),(51,7890714018136336801458602056736802),(52,563013731471818781),(59,3813882065134531181969828853543102339344777250),(61,102815746121755),(63,10335985811),(67,544997684231790609),(71,950362888018804883),(78,14362820694),(84,95663820357678),(101,163425615864559321056148537350),(116,80273610948643),(121,91819019944070),(122,94018043199622),(123,98416089710726),(124,124804368777350),(125,563013732344258589),(126,14905419600110310195234),(127,92918531571846),(128,95117554827398),(129,99515601338502),(136,117661569376284),(138,71032804635591001771688075),(139,2089335797133173826439968242941962),(141,9003105606939358675099),(143,13651113095330943262802),(145,10846928735012546469894),(146,10847144907794660253719),(147,100617126535337),(149,127005405601961),(154,4665486586230788757687765520531591),(155,1035927981128999046),(156,9150679552930958155871),(162,15975348768584749072392),(165,623996742093032377854448754856),(173,1499231),(175,614087780616310724727690485808),(176,487304290122605574901487157182466651111458),(177,1445688469694529562),(179,2170465435547780508135207559380998),(180,563012083009708049),(181,163425616307353245215308726278),(182,75264524651110567131840598),(184,96768768712843),(185,97020909228068505394143306),(192,837765199746654346),(193,1053944579064430763),(194,1053937981860438154),(195,1053944578930204810),(196,8633913959255793655859),(197,37783396492987540009639996),(198,921139219441970303187357696050),(204,93700606493217123155705906),(211,3505273217412321640473),(216,51681207656487),(220,103915594293414),(238,16107577518),(239,117661569376310),(242,74961887102073227461394454),(245,38687840102695747849527322),(247,117661569376280),(250,73148683042801838890270855),(251,11289668611578937106450),(252,282270278373146871828672757766),(256,284757342233196325944452268058),(257,9003105586046356021395),(258,100949254004974105169363023),(259,1089971177462849682),(260,1089973376486105234),(264,623994928667413969166757707983),(265,15385107008019447037972),(268,139102986346675),(272,111830250545370408986271794),(273,599232496860982904292221894704),(276,4722911475605470642238),(294,16644513974),(295,175930450763793),(298,1139543212648169648),(299,1414163272303001642),(300,1414163272303001626),(301,1414163272302936090),(302,1414162721943142426),(323,9187568547375361794232),(324,97318457401512),(325,2515266397298923014271456770277404),(329,9298240006262598221958),(330,316947410622438425180156444710),(335,626472622171585122908642083016),(338,139104060121269),(347,1035947225669755014),(348,14794739153262386675778),(357,16617114724944771795730637837180223498),(360,1540279456911450119),(363,74962034874231486789271647),(364,85837127803408787347546131),(368,1810527),(369,1089990970416447583),(378,1135009922515615898),(382,2974039),(386,14564319433),(391,136903829078111),(401,37783101309053563100954641),(402,6775141880085588885621298107613254),(405,129207314784410),(406,2535600817311215543840439949131810),(414,14564114495),(419,12322848430735546228806),(422,126941195970631135958482956),(427,76473487341698646607061201),(431,11807051246230196174895),(435,1135024767666978911),(440,1139547611231781084),(442,9298244509318241714380),(445,940910601112829796524198068316),(448,626472622171585122908306514120),(456,819754099772031030),(457,19109680895795185690677187267669344262),(461,38689906390261073732845630),(464,4421850049427287630150955157397529),(465,12470512453668838203410),(470,120960977641619),(473,13577857542692556046415),(474,995413179554291858),(479,1540282755446235158),(480,111829881547431942942285874),(481,599235521425994181610370736150),(486,7859263338288086687922),(489,8929066404873044705419),(490,117659959246987),(491,579421832738870292026138124470),(496,4949502225542595383057993164087451),(499,36574286205933822939684914),(505,139102919295093),(506,64685132245673788167135257),(508,7969961830873688096915),(509,1094478076094660755),(510,76170997632377407489564826),(513,8892393622247847887035),(539,70729503089366741116346506),(540,517268248376557092912919931327312816431152),(557,1139531116543705242),(558,1139536064883155144),(561,9298276038904484954128),(562,34760233285634986286137366),(563,4612231017210392854588),(572,194620672491619),(573,1441222253663821841),(574,16242262243),(575,1094504467595583658),(576,15705358563),(577,1859799),(578,136355885326525),(589,174244678790001011511763133071718060056602),(605,284758853980834210783664201807),(609,127006949105834),(610,13282196226605859799080),(611,100616991817774),(618,1117024664621465800),(619,1117024664621465768),(620,1080992019110232232),(621,1117020816129196200),(622,1117024664621293736),(642,113258086907965),(647,11744452651),(648,277331515939597768003812868140),(649,9298248979925070422062),(650,13429788193594314162220),(658,2821381867936002919268140590178967249487536334),(661,9298240006267967209642),(665,117109666349102),(667,1035947774887903327),(678,104575551798932480008347677),(680,851283145924149423),(687,1121528814205984976),(689,125359158403279),(702,5111766455642384851323760572882961),(703,10884029392041627942946),(704,9335137998564903846064),(705,13651113095330943262770),(708,1139544861982818365),(712,1135043461982863540),(713,1117027414004367540),(714,1135041812513923252),(715,130307833077937),(747,931043344366755122988932988980),(748,76171182131347188388020378),(754,307042983687456028022492430370),(758,237503102304318),(765,14351864145614343323654),(766,13429788193594314154028),(767,14499438098204019736582),(768,981897980142149678),(769,14315123789751604543522),(770,2312442300355490579888528234397714),(771,1058472920723611783),(772,15089733908562725388294),(773,15089887040847405711394),(774,1135024761694109782),(775,9187325328253854843050),(776,70375052795921),(777,232760536037143348928926007322),(778,3547451),(780,3481873),(781,3449113),(782,3547417),(783,138552290541615),(784,3416349),(786,3547421),(787,14499591230488700059682),(788,11677458456),(789,1026919682631098536),(791,14499591248083033849922),(792,102816082608267),(793,127005875363889),(795,3187043),(797,3219763),(798,1089970077414260850),(799,783706608773414975),(800,284754017687187866719820685334),(801,14647165200672710262850),(805,3547439),(806,2028384577732141402395546015252498),(807,14942313105852063088706),(808,1035945570160394329),(809,6937183316949163745137512682283054),(810,80273610948709),(812,34760602292582298973298735),(813,3449143),(816,3547447),(817,1121528814205796553),(818,71032730817082911062605962),(820,175934343618655),(821,981864992377716826),(822,76171255841751290015031391),(823,932356185352691847),(824,1035908187906162790),(830,3547457),(831,1089951383434608754),(832,544997684231733295),(833,1080944184179867760),(834,80273610948636),(835,1116972981198831736),(836,1053922586415644778),(837,15052993570294320398402),(838,1878064824006098994),(839,9335151511563212128460),(840,175930249535536),(841,119860592631824),(843,13577587331113430081616),(844,626472924366164552817562976456),(847,9335147007963584700620),(848,175930249830429),(850,3187027),(853,1058471270986408136),(855,38689094629935189986885658),(857,13208413754460270772294),(859,2596457946921700691196017059119164),(860,116009685147786),(863,3514715),(865,64685206127272410331078795),(866,1544791853705740358),(867,264950301641537240492568870991),(868,119860592631836),(870,3383655),(872,1139544861982884040),(873,1441222257891852347),(877,138554572144701),(879,3416427),(881,2974043),(888,1139543212648267957),(890,2170475350252355925755882562535503),(891,13614836658057773908063),(892,1117027414004408500),(893,623996742093032377856596467912),(894,9335115471767922368667),(895,35063091988392191936053318),(896,8053899350),(897,35063092006408789468790858),(902,129207784546474),(905,5111781311226121239412233716990152),(908,2040035),(913,1026919683100868776),(914,14698537165),(916,13688002049638943612954),(917,1441222253663969309),(918,9335169527061367455956),(919,38689094607401247119392793),(920,8892380107599735521449),(921,1859767),(922,190773858123838),(923,14429667463),(924,981897980947456058),(926,819751900613623854),(930,2454431560583041301546289728946210),(946,80273610948632),(963,1053937981860438171),(980,963870386151374982),(982,819735405792378934),(984,837749804301860922),(987,927821796849270862),(989,963869287847886934),(991,3121499),(993,13466420430076284846086),(995,109413622153383),(997,76171477310770969337872479),(999,287236849347507371761057022026),(1001,124806851911818),(1003,9335137998015416795348),(1005,1135006073687965820),(1035,1117010367815032890),(1110,1135026966690234463),(1111,196819561537603),(1112,196819561537571),(1113,125359158403281),(1114,111228813266389900884541488),(1115,13893189833),(1116,233105055793214),(1117,2941249),(1118,101716705263788),(1120,3449209),(1122,76473450484247542745219244),(1123,4722911482203211284528),(1124,129206576603275),(1125,3088753),(1126,175929444524049),(1127,128106997817542),(1128,3383599),(1129,12215238719),(1131,227057741840446),(1132,14698070163),(1134,1053962173397418079),(1135,3383611),(1136,2028448957264014187371642338213922),(1137,3481959),(1138,34760011924705551143452694),(1139,61149599572551493680587182045848657980),(1140,1855553423341944936),(1142,1058466873409683663),(1143,118211393175687),(1144,2332724719933924086383570313297926),(1145,1026940026280861894),(1146,113813212455110),(1147,121509995208909),(1148,139102986313901),(1149,129205167055014),(1150,91277699689437103546294314),(1151,21475762223),(1152,235304079048766),(1153,4722789855323169898518),(1154,131948912025659),(1155,13960339527),(1156,12483739711),(1158,12483674175),(1159,601701730873113600380110192774),(1160,14429905050),(1162,41875590789767136378211655800012341277),(1163,37783396483988588098945072),(1164,72846340956976084891861126),(1165,132503701938349),(1166,139104596893867),(1167,14698070155),(1168,1139543212648366288),(1169,1139543212648317130),(1170,963850593868234838),(1171,1080962878159519856),(1172,3481935),(1173,3514703),(1175,37783101309055213106495517),(1176,3383643),(1177,1135026967227105375),(1178,1134987379708313724),(1179,1026942225773895887),(1181,230906032537662),(1182,139103523545288),(1183,5132066195500851833466810956890284),(1184,1080983771161690207),(1185,118211393175703),(1186,125358554357967),(1187,981902378725531702),(1188,125908712865887),(1189,4612231017760350208059),(1190,3383607),(1191,544999332492329020),(1192,427872204525797398),(1194,16980418780),(1195,3449175),(1196,3383639),(1197,3088727),(1198,4612194984014522048529),(1200,2810191),(1201,8892389114798990287048),(1202,3416445),(1203,842270998598467723),(1204,14315123807345938333762),(1205,16980418748),(1206,1026919682966642856),(1207,120960977592459),(1208,14765744275),(1209,14698373270),(1210,102814740168794),(1211,12550586507),(1212,1062978718233223343),(1213,9150283194377475915866),(1214,127005875372207),(1215,3383631),(1216,3416411),(1217,2842967),(1218,34760011924706101771681818),(1219,5111766455643418359939774236459103),(1221,9335079443522538569935),(1222,136353804197974),(1223,1135022013384884302),(1224,27506309415048039130251290),(1225,1544791853705510950),(1226,2287666511357417930774),(1227,127005875364010),(1228,2089323418942223355135155673251857),(1229,8929260079443331440723),(1230,16911933499),(1231,576512433511170096),(1232,563001634628960285),(1233,126456320278589),(1234,133053390143549),(1235,138550142541870),(1236,138554169442365),(1237,13208413754460270542886),(1238,783706608773414958),(1239,102816149790859),(1240,9150670557827942449320),(1241,846779546565255338),(1242,132505715417264),(1243,3481969),(1244,1139539913106604205),(1245,1135039063399211180),(1246,3383659),(1248,4722929496601989201980),(1249,127007553347719),(1250,1049464069583937707),(1251,11745411121),(1252,3449203),(1253,76473487341698646741295319),(1254,3383667),(1255,3039553),(1256,118211460325511),(1257,120960977617083),(1258,563013732344258620),(1259,563013731270246460),(1261,299615645461891783585207672854),(1262,131949046661206),(1263,7651115024),(1264,623996742093032377854448730280),(1265,14429339750),(1266,7651246166),(1267,102816753819802),(1268,9335137998015349260457),(1269,41875590804630883204626632744700207196),(1270,102816149790893),(1271,226507985764412),(1273,427874403548897306),(1274,8633918497494601515146),(1275,2028448957264014187361744988487686),(1276,131948912173103),(1278,13872528070710057959509),(1279,3416435),(1280,931005871798895159291025457210),(1281,8053997654),(1282,7651115062),(1283,1035945575932575878),(1286,114363102060679),(1287,37783396492989189209940023),(1288,13651153631026661179442),(1289,1053944579131490442),(1290,175934545068094),(1291,64684431183852038519513143),(1292,1035927981598785687),(1294,563002184183398426),(1296,914333540640047243),(1297,175933739761726),(1298,1085492868750631110),(1299,94904920018759747295854618),(1300,14020088512500852293692),(1301,113257751429198),(1302,8929305113247897731218),(1303,14429667475),(1304,1058466323385409671),(1305,1261591),(1306,12282183827),(1307,13208332681418425950255),(1308,16242229475),(1309,3837386676579804241942),(1310,129207784136843),(1311,129207783759915),(1312,129207314800838),(1313,13872528070709923864664),(1314,1139543212648317098),(1315,8634067138824709480654),(1317,9150675031733708955702),(1318,129205167063215),(1319,8855473044873370263623),(1320,76473266012298258220015771),(1321,4243179011357081313306),(1323,226507985764400),(1324,1139544862318485724),(1325,14698569875),(1327,13651108582383788974135),(1328,170427993702438),(1329,2028466290842674116885172300431366),(1331,2028466291749516060052333485178886),(1332,427874953640427542),(1333,7505387898412236316570225952514146),(1334,3481963),(1335,139104060407989),(1336,15906234541),(1337,12685009069),(1338,139102986297517),(1339,11745444009),(1340,66526762164272),(1341,1053944579131490459),(1342,11585073225236054728730),(1343,80273610948654),(1344,32644945066126123295170586),(1346,120410953302170),(1347,109413622014098),(1348,1103514963975757970),(1349,132505044328583),(1350,103366643761299),(1351,65977879126102),(1352,1544798451580813394),(1353,1085497268072218825),(1354,1044962122311188519),(1355,131955220676655),(1356,9150688575525389566132),(1358,247616723276773655335487995922),(1359,103367400792108542938767439),(1361,132505916866767),(1362,1139543211574493391),(1363,8080511659036887793727),(1364,16107552817),(1366,16106528815),(1369,102816283836459),(1371,11208441991),(1372,13577366650333239574576),(1373,3449191),(1374,127008023109834),(1375,1026942225773961416),(1376,1026942225639629000),(1377,96768768565387),(1378,131953543487656),(1379,74962293209726508034818248),(1380,125358889951436),(1381,136904500256972),(1382,1085497266528559277),(1383,125359158419656),(1384,13872528070710125060121),(1385,114363102093451),(1386,129204361674891),(1388,1914089222441615402),(1389,8892384605701469208714),(1391,125908712800351),(1392,8855486620551492485288),(1393,381132868086438622483239765877504878977034),(1395,1117012568180719711),(1397,132506453704913),(1398,981897980679020598),(1399,119860592631832),(1400,119861130412127),(1401,125908444364895),(1402,7896134285344537362527),(1403,1085496718383546573),(1404,139104060383445),(1405,1053959974374162527),(1406,117661569376272),(1407,963883581632667694),(1408,1080981572138434655),(1409,569517103203583678677785837703),(1410,343045836833112709596349828557832050114640),(1412,119861129502744),(1413,1035858154019414040),(1414,1062978719844114637),(1415,37783101295544413486030865),(1416,1080983771698561119),(1417,7707939646129764596837884078243900),(1418,139104597270716),(1419,120410617782426),(1420,4612231017210527285310),(1421,8892393607397393498174),(1422,810743601982406702),(1423,1085496717980573866),(1424,1139547610761887961),(1425,139104597278893),(1426,8634067138824709456076),(1427,175930249560093),(1428,120409141239986),(1429,7505387856700126030729720984199195),(1430,1121528813870252208),(1431,119859250946183),(1432,113650834045464184061886526),(1433,76171219020335037466517712),(1434,264948790558054204299589271594),(1435,134702725243050),(1436,13960339531),(1437,4722789854223926640666),(1438,1139539913509396685),(1439,1139539913509298381),(1440,316947410474810426097557692478),(1441,7302553858654636807934968194465862),(1442,3800457151388559204374),(1443,228707009282110),(1444,5111766455643418251800055120592925),(1445,16174932170),(1446,18581704767539140737600201831164309459507468294238144517701692),(1447,3514711),(1448,4722789853673566847002),(1449,120960977551547),(1450,131955691233486),(1451,72544035224139443959414832),(1452,120960977428555),(1453,8412701700842472407194),(1454,1139544312226996437),(1455,16174932166),(1456,16107520049),(1457,8707921672962785788108),(1458,1228827),(1459,118209178165311),(1460,100615448510488),(1461,1058466323251216591),(1462,68725785452592),(1463,139104597410005),(1464,139104530301141),(1465,6936818045462168944774),(1466,1139544862318100653),(1467,76471531802160004332847150),(1468,120960977158227),(1469,120960976576539),(1470,8929210537655454359691),(1471,129207314809039),(1472,2535600816705940878209742134288410),(1473,238052857839664),(1475,8486466158589753491595),(1476,4746653365566915466453483746058440),(1477,579425459663930110651060027592),(1478,824254399454986286),(1479,8892366589103936454790),(1480,37783396492986988508872733),(1481,1441249196128059452),(1482,76171182131347190535807180),(1483,76473450479738993033724076),(1484,4612231017210325958685),(1485,1058448728716075162),(1486,1139544862318362829),(1487,238056952037424),(1488,4722875446807511941137),(1489,76473745632148873740386504),(1490,76473450479738995181469900),(1491,120960976576587),(1492,4722875446807511941168),(1493,9335169527061367455961),(1494,126035128925842303265628252),(1495,62481180327858898616388028129340096607),(1496,132505110683753),(1497,8633859902864313901102),(1498,132506990485703),(1499,132506990485680),(1500,14351864145614947368966),(1501,916177787583101432530488442964),(1502,1085496717980950733),(1503,1630361895557636173),(1504,13318999609771288756258),(1505,76473192009122789901680778),(1507,1089975025887764626),(1508,73146911988722182323912850),(1509,8929066404872709161106),(1510,1139543212648243401),(1511,1950157049103310870),(1512,8929215044004330766538),(1513,1090000317138518221),(1515,9298140916629865365708),(1516,927808049665204302),(1517,76171182131347189529133243),(1520,1121528813668868272),(1521,599233709255209296722970951818),(1522,599233709292125307270466224332),(1523,626470808782878213465190285513),(1524,1657386792259280913),(1525,1058470170803527819),(1526,76472675234545006568734782),(1528,1139539913106481325),(1529,1139547609687875765),(1530,8929070911221921120426),(1531,921139219441970303187357958226),(1532,15089887040847741206545),(1533,1103511116020621519),(1534,76473708765686172980248776),(1535,13208413748962376736809),(1536,128107064975561),(1537,1085495067505434827),(1539,9335137998015148269772),(1541,9298244509318241714379),(1542,1135039612953682121),(1543,1630397080533745738),(1544,544997684567400495),(1545,9335169527061703000269),(1546,114363102470279),(1547,12618090910408166268950),(1548,12618090910408166268998),(1549,1139544312226742453),(1550,4612231017210124419132),(1551,27808651550416138681237526),(1552,38690090848697360352739390),(1554,9187568545176204550346),(1555,1058448728715903115),(1556,9335151512112900833489),(1557,72846340947973834312122568),(1558,76473745654662473696542925),(1559,8633913996643820191879),(1560,14315123789751940145186),(1561,11745443879),(1562,102816485294234),(1563,842273196279382070),(1564,8670987648019868237962),(1565,139104060350652),(1566,13423288457),(1567,8892389104352958570671),(1568,9335079442422691332250),(1569,1035927981598785670),(1570,109412029908202684592807978),(1571,120960977551507),(1572,8634058125577939419274),(1573,9187564045425740382425),(1574,1053962173465280650),(1575,614092012594657280801826586802),(1577,1085481323207401670),(1578,1103514961828012178),(1579,911198831170329092483483123760),(1580,9335169526511208620205),(1581,14698602643),(1582,76171219024835335941415082),(1583,138551150141617),(1586,98416425255046),(1587,4644971415486526349133484617547854),(1588,38687913889675890709995542),(1590,96217066455174),(1592,1441222253462552605),(1593,4243179011907105775638),(1594,138554572284028),(1595,1026941125456904346),(1596,1058470171944542378),(1597,111829918476942290041921591),(1598,38689094494803559316799526),(1599,1396179110363324454),(1600,102266863288378),(1601,15369633904),(1602,9298240005716868587548),(1603,100615448510550),(1604,8929210537655118545042),(1605,117659959222411),(1606,9335169527061300076717),(1608,95665162469422),(1609,1139531665762648237),(1610,4243179011357081313302),(1611,1058472370632253579),(1613,1049465171377447046),(1614,119859049332826),(1615,837768498281513018),(1616,71333338764784021524627473),(1617,71333560152741101678542877),(1618,133055739748507),(1619,100617059385479),(1620,13577348635934797389871),(1621,9335169527061367193780),(1622,9298244509318241452204),(1623,12550586515),(1625,102816082665626),(1626,71032804599555056316268682),(1627,102816753819818),(1628,101716571013289),(1629,102816351084694),(1630,846779546699489450),(1631,19109822912278910582534009236425588762),(1632,76473487157030168680571050),(1633,837765749569536138),(1634,16175112400),(1635,1085495068847669424),(1636,56826228627673894269403165),(1637,1139543212648366256),(1638,8966171583096624423118),(1639,12322906976431257542726),(1640,9335142502161846821044),(1641,14429929535),(1642,1761465),(1643,8634062630277010899082),(1644,986406528444915883),(1645,968367938464727174),(1646,810743601982406719),(1647,120409141239978),(1648,98416626581638),(1649,8486466158036507517062),(1652,73146911988722732079726738),(1653,1139547611231781052),(1654,9335151511563211866284),(1655,96768768680071),(1656,71032730812578761746538634),(1657,126456051843135),(1658,614092012926716688527107997874),(1659,614091408057942482793086238886),(1660,12214329360),(1661,138553297944777),(1662,136353267253295),(1663,175929444196399),(1664,1139542662825058485),(1665,128657693171867),(1666,96768768532615),(1667,1085497268139139241),(1668,13577348635934797389872),(1669,15235178663),(1670,1139540463399272636),(1671,1139547610761617589),(1672,8633918501343362138284),(1673,1085492869287575764),(1674,1139544862318485692),(1675,12765628834750780792858),(1676,103366643605651),(1677,1116994968142667834),(1678,95663484747822),(1679,1116992769119412278),(1680,9150242661980829327447),(1681,891813343278465159),(1682,120407731691654),(1683,9335169527061702738093),(1684,15637799081),(1685,1053962173465305226),(1686,102815545606278),(1687,6936818041062713122950),(1688,117659958689855),(1689,12550856851),(1690,9335156008563756302517),(1691,100616790794378),(1692,1121528814205788361),(1694,1396179110363324438),(1696,9297996746458355433530),(1697,13208386729564038815782),(1698,1058471271456170138),(1700,1049465170437791912),(1701,8412539555311223431340),(1702,8633913992795529773191),(1704,175929981001745),(1705,16175112368),(1706,9298194954321929101383),(1707,614091105974070521880817033383),(1708,70730646931632093517660294),(1709,8486466158037581258886),(1710,9298276032309361516649),(1711,100616790818954),(1712,100616991866926),(1713,100617059229834),(1714,66196326490280453752537226),(1715,34759975017706604842237978),(1716,120960239345863),(1717,9150675058121249792105),(1718,8412526041763293757574),(1719,828762948696924295),(1720,76473450457222096489210063),(1721,1116991675178483832),(1722,9298249001915302977622),(1723,13355924648408021327914),(1724,102816619511962),(1725,100616991588398),(1726,13651113095330339184727),(1727,986388935453499547),(1728,1135043461781430389),(1729,76171477310752275358351477),(1730,1062978719843836079),(1731,124806650757288),(1732,8412557571359201657000),(1733,972895731106570375),(1734,9298249016208954138736),(1736,1089990964980629597),(1737,1117010367546597430),(1739,13872528070710125273191),(1740,3166841946425577600608726120151796729356886022),(1741,8412557572458780418214),(1742,103367622207080622914215958),(1743,9298240006267967332527),(1744,284758551638698843234070356047),(1745,114363102224523),(1746,132506722099376),(1747,284758551601751309691830812694),(1748,1139513522210095258),(1749,1053941280395296874),(1750,9297996751407567069276),(1751,1134975281925677083),(1752,927840490828922958),(1753,8486430115490425069607),(1754,102266259095598),(1755,8486484121854260568154),(1757,1035926881885814886),(1758,9150620988537844391975),(1759,981886981737521210),(1760,129205167055017),(1761,1058448729051619463),(1762,824239005419749478),(1763,5111783787106199801161736708022476),(1764,16644964481),(1765,1058470171944280203),(1766,64684025391519459930357846),(1767,1914089222441812010),(1768,120410483581067),(1769,842273747377643670),(1770,1914123857125269602),(1771,132506923524303),(1772,72543187038747609777111175),(1773,227057741840443),(1774,8892294512816187367510),(1775,1085497266528706761),(1776,6937153602757642903437406078885910),(1777,11745443889),(1778,8634058125025498710151),(1779,1540348726613663766),(1780,117655328178225),(1781,1053959968669909081),(1782,842273747645841542),(1783,1414224295265525810),(1784,70730646931628243549544618),(1785,1026941675816779983),(1786,576512433309745181),(1787,238052857856060),(1788,126034796609695310135140377),(1790,70730056581773041457348762),(1792,9298240006266692165771),(1793,8855279429126284427376),(1794,131953073193023),(1795,4746393366420488496021469271588904),(1796,824257149844930711),(1797,626468388938715869480406302854),(1799,842258351731556380),(1800,1116995522328051832),(1801,6937183316948720518830955654995990),(1802,1058448729051447435),(1803,1630433364417265706),(1804,626472622208528154501192302766),(1805,4464621029226829185072),(1807,76473450479738993235148974),(1809,1032477055855797356682901954585),(1810,12282183815),(1811,9187505489833484738763),(1812,73148646149317541103878279),(1816,131953811923116),(1818,1139536064547520712),(1819,626468388938756412872705859722),(1820,8929210537655118815371),(1821,70125667467947571359842438),(1822,623996742093032377856596500680),(1823,931007080798010817721802678352),(1824,1117010369157464159),(1826,842273747041992855),(1827,76169189387533539552780380),(1830,1117009269512274040),(1831,977399330868134008),(1832,14020088508102268911645),(1834,76171255940783751968841816),(1835,74962329877974192019136538),(1836,9150666050928168919094),(1837,73148867361571555372359706),(1838,73148498426684583623188506),(1839,623994927855626567801660702749),(1840,41875590750153054973469503417521250329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2538712 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18040e48a331689 0x1ce416b80d107a6 0x250457583bd0742 0x2bbc3648693010e) (w 0x169c171853708ee 0x2bc40008ae70b46 0x56c5768adf11ba 0x14da16bcaf10b3a)) (q (w 0x2bc457385a7010e 0xb5c349838b1282 0xb5e578859d0002 0x228a1eec087111d) (w 0x416b8387130e 0x5a44f5889c87db 0x118c0ea8ba91aba 0xdbc2f585e707da))) (q (q (w 0x115e00082d7070e 0x35740b483dd1139 0x17ac2f381d51752 0x1d0a1eec00106de) (w 0xf743a8875f089e 0x393a1f6c3ed08ae 0x101c20b8ac9160a 0xe1c2d3837f06de)) (q (w 0x25544a244578002 0x41c3837f0d3e 0xe8623b83a088c7 0x2264448879f1046) (w 0xe1c0ad88a11016 0x397224fc00105ae 0x21ac3cd881f0192 0x1e8c1d08826894b)))) (q (q (q (w 0x127c6b584b5113a 0xe843a544e9894a 0x7543ab875b0e86 0x179c25284e91752) (w 0x127c000836f0bd6 0x201c04387488743 0x56c24f83a1101e 0x127e0648a528743)) (q (w 0xfb2274c0870ea5 0x1a0a1f6c5a70b46 0x139a275c0cd01a2 0x160c21481e31566) (w 0x11dc4de89cd023e 0x9c469780e68853 0x19cc12782a70a66 0xe846c584eb0852))) (q (q (w 0x179c4a283bd0796 0x15ac4aa84710bd6 0xdfc23783ed0d1e 0x1d6444c85a31142) (w 0x1df42d3889110de 0x140e00082d7070e 0x193c1388e2301f9 0x140427f85e301fb)) (q (w 0x13044db853909f6 0x223c41a87c5097e 0x19e43cd89e310ee 0x21c5ab8ba90cea) (w 0x17ac2f381d5119a 0x142e2d3800106de 0x13ec0de86fd0851 0x14d40e18aa90e2a))))) (q (q (q (q (w 0x12d470d86f70b72 0x1d5c4ef87510eaa 0xbc1b785e70a16 0xe1c347856b0b4e) (w 0x142e00082d706fe 0x384446684290ce5 0x21cc3ae8895114e 0x168c1d0850b113a)) (q (w 0xef4281856b0b4e 0x25544a283cb1b16 0xe1c23783ed0d1e 0xb5c000847106fe) (w 0x1d0425a8ba08743 0x140c1d087810ef2 0x41b785eb0bce 0x3ec3c943a18b4e))) (q (q (w 0xe1c588893309fa 0xe8442e800105ae 0xe84017860d005e 0x12d402f853487db) (w 0x179c49984fd07da 0x2c4442e886306de 0xe8416b874f070e 0x343202fc001005e)) (q (w 0x13ec28084ff01fa 0x26dc25f84c10a72 0x1e4c33a86791752 0x2c242b588cd03aa) (w 0x1a7c49e88610d1e 0x1d3c4a283bd00be 0x20b442b885d1622 0x218c4a489470f72)))) (q (q (q (w 0x56c2f585e70742 0xe1c1bf802f06de 0x17e00082d70706 0x17a07ec1791885) (w 0x75449743a18b3a 0xe1c588885d10aa 0xb5c3c980010e9e 0x1a621f6c3a1005e)) (q (w 0x25241f68865127a 0xe1c1c1805f0742 0x401782d706fe 0x1124034879880bf) (w 0x47c4e786a085af 0x2284448879f1b1a 0xe9457588a31132 0x42378a47071e))) (q (q (w 0xe862d385a300be 0x2bac22a83a5148d 0x17c00083a1114a 0x47c4e782aa8743) (w 0x70c16b8a47071e 0x354c4428d8110f2 0xe8443e888d1102 0x17ac2f385a30b4e)) (q (w 0x209208fc05f0002 0xb5e3ad889b12ba 0x142427e84511699 0x24544738a29097e) (w 0xa1402f8423175e 0x1d721d0c52d190a 0x10a644e83ed82d2 0x41b782d70742)))))) (q (q (q (q (q (w 0x19d44b28673139a 0x19e44db86771182 0xe862968c850d42 0x337c281cbc704dd) (w 0xec419c80510a13 0x3542228443069e 0x40ad846f0742 0xe8608f83db00be)) (q (w 0x142e3ad81691135 0x9e4286c1d50e95 0x25944db85cf1572 0x15b42dd87170e3a) (w 0x13f4000836f0bce 0x9f46fc43ed87da 0x13fc345860b03ce 0x13042d985390a02))) (q (q (w 0x19d433c8ba9136e 0x233420a81d50826 0x1e943c1875f1692 0x41b785eb0bce) (w 0x20fc3ec889f0a5a 0x56c40888a91116 0xe862d183a08a03 0x22ac2d18501023d)) (q (w 0xd5c292411f8742 0x255452383af074a 0x17c000811f08b2 0xe8649b8000823f) (w 0x362c4b783ad0d05 0xdfc1638ac9074a 0xe840008383070e 0x1a240b480148a03)))) (q (q (q (w 0x140422b8d8b126a 0xeb41d2896f0b46 0x41c1837f058e 0x115e02f811f0742) (w 0x115c4e580e50809 0xe9421f844306c6 0x17c1d085a3058e 0x408f838306fe)) (q (w 0x169c63388788743 0x21f444085a30c7a 0x43c084810d1112 0x47c1ae83870742) (w 0x31ca08fc3db0002 0x47a1d0c74b04f2 0xa14191411f8b3a 0x2bac5808afd0647))) (q (q (w 0x44457d8af306ce 0x4224811f06de 0x115e02f845508b2 0x1e62280c881058d) (w 0x21f43a9888d0646 0xe1c1c18501126e 0xd5422c845508ae 0x17c000836f0892)) (q (w 0xeb471487a886ab 0x47c0ad87cb01aa 0x2bac02f8355199a 0x115e08f800115e6) (w 0x32241038a2115e9 0xfd406a828d1c52 0x2a2458a811103de 0x8422b8a47075a))))) (q (q (q (q (w 0x40ad8aeb199a 0x47c579835500be 0x14960b48afc88af 0x47c22b8b0115f6) (w 0x253c2d086508a4f 0x17742f1856b04e2 0x26dc29c84fb0e5a 0x233404381d50cf2)) (q (w 0x17ac2f38afd16aa 0x115c5808e4106de 0x47c000852706ce 0x15ac67a445786aa) (w 0x39544a781e30756 0x29c208828514d2 0x17c2f5879f0efa 0x202c451811f10be))) (q (q (w 0xe0c1c3850102b6 0xd74000898f06fe 0x354411452788ae 0xf2c1f38c4103e2) (w 0x118c34788a10ad6 0x228c40585010a4e 0x17c0ad885f1102 0xe1c1bf8355023e)) (q (w 0xf9e00084570706 0x142c1f68a0f1041 0x56c08f803107ce 0x12d42d087548a4f) (w 0x179c27e81690a6a 0xf72294c00106de 0x26dc29487570b42 0x14a61f386690cf2)))) (q (q (q (w 0x1d222b0c1690e81 0x10a22b9c80902d2 0x142a214c3e70a52 0xf9c2938d1b141e) (w 0x149e0ad811f0062 0x142c6c983ed1011 0xf9c08f815b0a4e 0x5a41f343ed8852)) (q (w 0xfb61f6875d113a 0x25440f885a11151 0x1d7c1f381d507ba 0x47c01880a71052) (w 0x1e0c0ad83ed1022 0x13a443c43dd87da 0xfb61d585a1058e 0x2ea40a88cef1551))) (q (q (w 0x17ac2f384b309ba 0x3932214c00106de 0x33da1f6c3ab07da 0x1ae421483ed08fa) (w 0xd8c0738a5b016a 0xf7406a8443088a 0x47c02f815b12de 0xe0c1c3837f06aa)) (q (w 0xf761f3800108ae 0x1dfc3b583e31a79 0x179c56885bb0ed2 0x395c40743e382b6) (w 0x19dc4a688c107c6 0x35433480310ce6 0x15ac1e58c410182 0x2554347894508c6))))))) (q (q (q (q (q (q (w 0xe1c1c183e707ba 0x56c1aa845706fe 0xd5608f805f0002 0x1b6c45080a718e5) (w 0x56c405877d1046 0xf8e2b0877a87bb 0x7540b48189034d 0xc41f180a70742)) (q (w 0x1fe20c4c15b023e 0x624404874912ba 0x41b7815b05ae 0x1e940538c948313) (w 0x20443c188291152 0x47c01883dd0312 0x2b3c666418982b6 0x17c000838b15d6))) (q (q (w 0x2c0216bc11f15e6 0x47c57d82d70a4a 0xb5c639802085af 0xd9c40a80a704f2) (w 0xc423481df03de 0xd5216bc15b023e 0xe1c0c443a18b32 0x62616b83a10002)) (q (w 0x125c249824b0b91 0x37f216bc10f0212 0x56c2378445069e 0x17c06a811f0002) (w 0x9bc4de8c0e8743 0xa9c1eec1e30ce6 0x1b6c4488a6908ee 0x179c40588991142)))) (q (q (q (w 0xc4c1c3815b0bd6 0x166c2cc80e7013e 0x35400082e1088a 0xd540c483a100be) (w 0x1d540b98b2687cf 0x5a62f581690e86 0x79c4db8e070a71 0x12e425b81a70cf2)) (q (w 0x223c58781d5119a 0x5a43ab885d0f3a 0xdbc2f383e30a16 0xedc1de859b0626) (w 0x111452d83550b32 0x35417084430002 0xf9c08f805f0312 0x5a61f3815b0ae6))) (q (q (w 0x233423b83dd034d 0x1e0c454889703aa 0x204444f88650ebe 0x16642cd83e702d2) (w 0x35417084450626 0x47c02f815b0312 0x1664010416986aa 0x7bc1aa811107ea)) (q (w 0xe0c34c411f823e 0x2554000837f070e 0x17e02f845906aa 0x5a402f83a1023d) (w 0x47e2d18af080bf 0x5a608883f50041 0x114c4e68a9d1421 0x19cc0508415091a))))) (q (q (q (q (w 0x325472f80fb1b5a 0xbc2f586c9164e 0xb8c0f8866d115a 0x2b9c39c815b15da) (w 0x2bc42ce8aef023e 0x2bac1d583d882e7 0x423881391602 0x186c05e809115e6)) (q (w 0x2c9c4a586770ad6 0x10440ef80a70bd6 0x20541b381111c82 0x5cc2d1803108d2) (w 0x168c0f7815b05c2 0x105405289f68313 0x1cc062845108a6 0xdec72a879f0786))) (q (q (w 0x1f3441c887f1cb6 0x9e4153867512ca 0x37ba039c5eb0bce 0x13ec4f184f303e2) (w 0xdbc03988e71c7e 0x19cc46f805f0002 0x19e44db86771182 0x17ac2f38279054e)) (q (w 0x28fc12b40738906 0x228c0ea81f10a72 0x3964039875d114e 0x237c02f800106de) (w 0xa9c33c89b70ce6 0x169c2f585e704f2 0x1ce0c487cb0906 0x39743ad883b1331)))) (q (q (q (w 0x275401a8a4b14fa 0x13cc01584fb0382 0x3b40ac82c905da 0x3040728a1d080a) (w 0xe2457583a50886 0x169c24180730716 0x9e4153867311be 0x5cc02f85eb0bce)) (q (w 0x56c0c487cb05c2 0x1ba039c00108e2 0x8bc0e681970176 0x11e471f849d0a22) (w 0x16e431b86a51776 0x230430c834b12d2 0x104c20a894d139a 0x19dc33c8d4113aa))) (q (q (w 0x2c9c2b68c1d0ce6 0x1d2c3c68825050a 0x209c3fc881b1026 0xdbc2f585e700e6) (w 0x108c02f84df0002 0x6243e583db02e6 0x15f423c407382b6 0x1b2c2ad855d15d6)) (q (w 0x18244e6838f074a 0x30406286730886 0x294c15380a1014a 0x22a413b81f118e6) (w 0x20fc3af87a51052 0x1cc45588110fb2 0x137c00085eb0bce 0x1f2c170817300be)))))) (q (q (q (q (q (w 0x1822039c15b0312 0x2944f9868b018a 0x104c20a834b0142 0x275c4ea8c730f32) (w 0x1f0424385eb1296 0x20140f882791066 0x2074050c88502b6 0x1cc444888d1b02)) (q (w 0x2de450840738312 0x19cc4f989cd0182 0x179c13c82a70ec2 0x1da40f887810bd6) (w 0x1e0c3b5877f02b6 0xb840b9818900e6 0x5a205dc59900e7 0x2ec2ce81ef0b3a))) (q (q (w 0x21c0af407380e6 0x2c0457e81d50b42 0x2bcc72083ab15d6 0x35417085a30886) (w 0x2ee0398001023e 0x1a9c5b184751775 0x20bc15c89cd0712 0x113c1a586731282)) (q (w 0x105427d848d1cc2 0x3ec0348b270826 0x42f586c91cbe 0xb8c456802f00be) (w 0x2ec5778ae70cda 0x9bc0bf80f480d3 0x31602f815b178e 0x354221840112e5)))) (q (q (q (w 0x5ec0328afe81f7 0x210450881e304de 0x253c3398411139a 0x44457e82850d42) (w 0x39042b6805f0bd6 0x3ec0f783670042 0x3541708443071e 0x1a603980bb00d2)) (q (w 0x317466f40bb8b32 0x3ee06a805f04de 0x7240328db30369 0x3ec0ac817b006a) (w 0x56c2f585e70716 0x17c06a832b0002 0x3ec4b88a2c81f7 0x2bf4593867311a2))) (q (q (w 0x110c2ce83670222 0x28e418780d505c2 0x1cc034859b0176 0xeac5b540698bd6) (w 0xbc5ca84910d56 0x17c0ad85a30062 0x1a41c1838706fe 0x396c40540738002)) (q (w 0xaac33c89b70a72 0x310c27a8aa909f6 0x3640268333157a 0xdbc2f585e70182) (w 0xc4000838700be 0x391a05dc15b005e 0x1a1c49a8685089e 0x129207dc66b0cfe))))) (q (q (q (q (w 0x27c0f28b57168a 0x380407380351552 0xdfc02f836f0bce 0x40348383070e) (w 0x1a405d80fb00e6 0x2843bb40bb80e6 0x22244468d81103a 0x13c408589ba8143)) (q (w 0x10141ec83630b22 0x3640728081011a 0xbc018838700be 0x4238846f02b6) (w 0x1cdc51780ba81f7 0x2ee0ad802f0062 0x1a405d8a3d01f5 0xb1a05dc07300be))) (q (q (w 0x169c24180bb0142 0x4034838306fe 0x56c017803100e6 0x1eb424f86848143) (w 0x56c33587b10cfe 0xc42ce80a08177 0xa4a050c15b005e 0x2b3c4b78c470c0e)) (q (w 0xcbc5ca84911472 0xdfc02f80730142 0x40348383070e 0x27940438a0280e7) (w 0x153c2d18b110e9e 0x403480a1870e 0x2b41fc40fb805e 0x21ac1118896823f)))) (q (q (q (w 0x17ac6de8b57023a 0x167407d836f02b6 0xe0c2f380350b4e 0x120c1bf8d9f1552) (w 0x1a41c3805f00e6 0x4d4080415f8002 0x14ac06680e5020a 0x57c0da81590bb2)) (q (w 0x2aa4155867311a2 0x2f6c1998d9f006a 0x17ac2f384830b4e 0xe1c1c1837f02b6) (w 0x1cc02f80690002 0x259438c8438826b 0x113c33a870110c6 0x1e4c0ea88cd1722))) (q (q (w 0x21544998b110e9e 0x17ac09a88610ffe 0x4034838702b6 0x3ee07d802f00be) (w 0xcbc5ca849116b5 0xe0c03980fb01aa 0x4034837f070e 0xe245d2406980be)) (q (w 0x2b9c29b80871282 0x4241859d0b4e 0x1a4c578805f00d2 0x29642c28aea80e7) (w 0x17c22c89550002 0x166409c40fb80d2 0x168c03980fb1602 0x394200844281f7)))))))) (q (q (q (q (q (q (q (w 0xa4209ac06908b2 0x145c70c8a9918b2 0x17c0348a590de2 0x35ac513874a8273) (w 0x14e429a815903aa 0x10f446f89b709f2 0x396c33486730cf2 0x41b785e70182)) (q (w 0x1a422c813900be 0xbfc27d840501ce 0x2d5472c838d0e5a 0x169c00083570272) (w 0x4d42ce8483167a 0x1a402f845912aa 0x142209ac07301f6 0xe941d8872d09da))) (q (q (w 0x4d406a84450886 0x116402f815b0b3a 0x4d607d806900e6 0x17c5448a591459) (w 0x25c4034807308b2 0x4441fa80d50886 0x84034807308b2 0x8607d813503de)) (q (w 0x1ce01780010142 0x280429a8a271ad5 0x19e446f88c1136e 0x396c33486730cee) (w 0x841c3836f0bce 0x21c40340a18002 0x56c40787491016 0x21e0008021070e)))) (q (q (q (w 0x15ac0ac84fb0141 0xd8c1ec84f909e2 0x3641d4811f0102 0x251424180c1147a) (w 0x40398357010e 0x169c010805f12aa 0x28603482e10b3a 0xd8c199811f0175)) (q (w 0x25541ab8021128a 0x1a4000805f00e6 0x250c01040bb85c2 0x28439b80bb01ce) (w 0x17c52880688143 0x13ac63686968177 0xe1c1b786711c22 0x3ee06680010042))) (q (q (w 0x1bc06e80b70ef9 0x2d140f981e700a6 0x1e7c45088910332 0x1f3441c887f0eb2) (w 0x29dc01a8aa90a72 0x3ec00b800d0276 0x253431089b70c32 0xa9c33986750cf2)) (q (w 0xf2c2f08271051a 0x179c27c8363080a 0xe0c1c3836f0bd6 0xd5c043815b128a) (w 0x3045f8859d0b4e 0x41bf80e5147a 0x120c05d84fb12aa 0x14e02f802100d2))))) (q (q (q (q (w 0x14c27688ef01e9 0x120c51e80cd0176 0x47a029c02100be 0x9b427c80c506c6) (w 0x1cdc02f84830002 0x5fc66d406f8042 0x284029873700de 0x840008357128a)) (q (w 0x17c170895500e6 0x10946cc405380d2 0x3fc23a80170aae 0x30406880cd0176) (w 0x218442b882d0f72 0x19cc4e6879300e6 0x9c42b586750c42 0x2fc42c787bb0bc6))) (q (q (w 0x162c43184c10062 0x26dc29c84fb0bba 0x251402f88cd0cf2 0x21543b8815b1752) (w 0x2c443a781d506de 0x14c42c893d070e 0x841c18069005e 0x1be2f385eb0002)) (q (w 0x38402b805911c1 0x1564215842503ce 0x215c41687b90aae 0x1e4c1de807310c2) (w 0x19d43108673139a 0x12fc2f182710ad6 0x17742c588630982 0x19e44db853909f6)))) (q (q (q (w 0x1ffc5d48945119a 0x7541b7885502b6 0x24f41c38b110e9e 0x1a4017805310b2) (w 0x17ac00080210706 0x285c25840578bce 0x11d4278836301ce 0x162c2d6806f00ae)) (q (w 0x26dc29c84fb0bba 0x7545d486790966 0xdbc2f585e7119a 0xe1c58887ff00e6) (w 0x216449e89450e9e 0x17c01080010706 0x14c034815b0062 0x6fc0fa402f805e))) (q (q (w 0x41c081802b03c2 0xeac58a82911482 0x255406a894517f6 0x111421f89b912de) (w 0xbc1978459188e 0x17c0348021070e 0x8646b80018002 0x1b4a017cdaf10e9)) (q (w 0x45b640538532 0x166000873480af 0x4064827b0c25 0x1a608c822e80bf) (w 0x345a037c0011bb5 0x17dc42840739302 0x2862fb8872810f 0x2eda05bc1c31aa5)))))) (q (q (q (q (q (w 0x41c14840bb8a2e 0x37620c893c818b 0x22aa070c001133d 0x214a07dc5f30bee) (w 0x17cc30f40ff8a0a 0x47e2f988748223 0x1d2209ac3790645 0x1c8a09cc755023a)) (q (w 0x9b413581fd02de 0x57e0ec8cee82b7 0x31d20b4c00d1ad9 0x5e407a41738be6) (w 0x224408e880a8313 0x666000893a832f 0xaaa0d3c00114f1 0x435741df9bc6))) (q (q (w 0x7be28b8d0c83cb 0x10ca0fac00107d1 0x421842238002 0xb86000842e8527) (w 0xfc2171c00107dd 0x41f542ed8002 0xc3e000843485ff 0x2682199c00106c1)) (q (w 0x435b434b8002 0xd5e0008b1886ab 0x1cba1b0c0011205 0x42f643678002) (w 0xe360008b4686f7 0x22e21d0c0011201 0x43e743a98002 0xc9600083248763)))) (q (q (q (w 0xd1a1e1c00116a1 0x405443478002 0xf760008b348153 0xa521f1c0010a99) (w 0x41cd42958002 0xf9e0008df48737 0x184a1f4c0011b69 0x463e43eb8002)) (q (w 0x6c600081b087db 0xefa1f7c0011675 0x461043bf8002 0xfd6000849a87e3) (w 0x8a21fcc0011bc1 0x46f342298002 0x105600086108827 0x2fb220cc0011c25))) (q (q (w 0x18c53340018002 0x1096102837300c2 0x9dc09080c703f1 0xa8c117822d1a2e) (w 0x1a6c33e86611302 0xb3c60f84250d46 0x1f4441d88830636 0x286407341f98bd2)) (q (w 0x34ac6d18ad30853 0x1dfc05381f9109e 0x167c5018893101a 0x18f42cd875b0416) (w 0x148c0e181d91136 0x13345f087a11242 0x21c4179838b0cc6 0x16bc4428459127a))))) (q (q (q (q (w 0xda41a98b8883f3 0x2c82215c3870a92 0x30b4565442f86a6 0x107c0fc893e8863) (w 0x7e622481a5099a 0x7e4219c5f31151 0x107c5f086631546 0x300a21ac387110a)) (q (w 0x10e61c38acb0b86 0x10e4551893d0865 0xe1c442843506d2 0x198c0fc8472886b) (w 0x7e6442841f17c2 0x24f421888851c69 0x7e6219888503f2 0x5240328d9b0151))) (q (q (w 0x172410d863d0522 0x17742f0853d0a46 0x10c642788850bd2 0x10f603281bd0151) (w 0x10d449e858b0861 0x2bac20e875b0716 0x7e621981f9110a 0x2192218cb4f05c5)) (q (w 0x1b140fa44358be6 0x11a228cd55112e 0x11e2a4835b0346 0x1e0a229c5f31021) (w 0x17cc44b44578be6 0x11a64c981f488c7 0x223223cc49115d5 0x113c02f448d8be6)))) (q (q (q (w 0x126e2f9885280bf 0x2a224ec38f05d9 0x16640fc449f837e 0x12de2f9889e894b) (w 0x1722178c2f11c75 0x5f44cb44b99896 0x22a414287a0897f 0x13a62918acc8983)) (q (w 0x19ca282c0d1184d 0x5641f745098042 0x14462fb80008a17 0x2bc6b18d5b0381) (w 0x1412292c5a90486 0x1ccc67889770482 0x8f462f81ba8483 0x14a64ad8ad08a4f))) (q (q (w 0x14a211bc23704dd 0x42295cd9d0ada 0x14de0bc8a771966 0x1536356898105c1) (w 0x15742ab820f0c99 0x2a244e945618532 0x34b22b9c459162a 0x23ec62645798266)) (q (w 0x15e64bb857905ce 0x7922bec46f06d5 0x19405445918732 0x2bdc265829e8b6f) (w 0x173615d82c10712 0xcca2ecc7310fad 0xe6418745e786de 0x17b63948c7a8bd7))))))) (q (q (q (q (q (q (w 0x326a300c4770de9 0x30447980e70052 0x302c1a9855f083a 0x123456583890652) (w 0x181e07d81730836 0xe6430389071321 0x12941898e27023e 0xe2420d8435080e)) (q (w 0x5cc24680fb1596 0x3ec565838906d2 0x227a303c173091a 0x12cc228847709e2) (w 0x15141cc88971472 0x2afc1ac811f0abe 0x107c20384a50a9e 0x2b2c1c4841b086a))) (q (q (w 0x181c0b9848d01f6 0x47c1cc846886b3 0xedc0e084410226 0x16c0ed800f0092) (w 0xd6c25984cf0346 0x153c2a280470a92 0x10d420e8407094a 0x3ec56583890836)) (q (w 0x47a023c173091a 0x146444f84bb184a 0x225c6aa804709f6 0x10d420384a50a9e) (w 0xd64303849b0836 0x5cc24680fb1596 0x1452023c0fb0b36 0x139c0c780410f86)))) (q (q (q (w 0x2d3c36f82d109c2 0x12841ce86d50d9e 0x11dc2a284b308a2 0x101c29684a5113e) (w 0x126c41f87d9067e 0x157c6aa88970626 0x2b2c1c4804706a6 0x106c21a8173091a)) (q (w 0x20a2024c60701f6 0x47c100802f0806 0x225c51c804917a6 0x11c18983530abe) (w 0x12942a786070936 0xe2420d8435080e 0x5cc24680fb1596 0x165425c40478be6))) (q (q (w 0x76a024c107029a 0x13b41b587c70382 0x6942cf804906d2 0xe1c6d285451666) (w 0x153c023848d1546 0x16e07d8173094a 0x29c0d1c59f08a5 0xb2447282d188ae)) (q (w 0x2b3c189811f0892 0x12942468aa306d2 0x16c2668387008e 0xdac0b980fb086a) (w 0xcda02dc173070e 0x29c22b433f86a2 0xd6e2f9882886b3 0x1b0430a8a7d0345))))) (q (q (q (q (w 0x26743d2802f07c6 0x129408f83990be6 0x442017c0fb02e6 0xd6c67880a900b6) (w 0x28e422485e9005e 0x11cc02d854f0b36 0x5cc2528435008e 0xbc1ad445181f6)) (q (w 0x23941898beb005f 0x5cc252811f06b2 0x112422881a301f6 0x166c23182cf1472) (w 0x11c252854f08e6 0x16c24d80fb02e6 0x115401b41a3886a 0x5cc252854f08e6))) (q (q (w 0x34f201bc04701f6 0x30412e86670cb6 0x13e40ac8037088e 0x10d41ac859b1472) (w 0x167c229835b03e2 0x5cc252854f0346 0x1f1c188403781f6 0xda12ec1370046)) (q (w 0x76c0e088fb09da 0x167c28d804904ba 0x2b3c266866317c2 0x1234239859b0346) (w 0x5cc02384a50a9e 0x180425b403781f6 0x1334567811f0732 0x126c21a8b330966)))) (q (q (q (w 0x166c231844900b6 0x11c252848d08e6 0xde01b80fb02e6 0x2a40de817b005d) (w 0x28e45b185410222 0x17a4224859b159e 0x10d407d84a50a9e 0xdc1c5838900b6)) (q (w 0x34f2017c48d02e6 0xe6417686b50cc2 0xd640b984a5023e 0x10d407d859f08a6) (w 0xccc5d382ec808f 0x197432f8929169e 0x126c0238d3d0093 0x129401b836f00b6))) (q (q (w 0x167c229835902e6 0x11e21a802f01f6 0x150452681110151 0xe2402d85e916c6) (w 0x153c2cd8a39006e 0xd6c07d8173094a 0x30fc05441a3808e 0x17a419981110626)) (q (w 0x5cc1b7805b0936 0xbb41c789d28223 0x68c088869d12ae 0x114c1ac804706b6) (w 0xdc21a80fb0b3e 0x166c231402f805e 0x10d407d8047859e 0xbe017805b0936)))))) (q (q (q (q (q (w 0x24a41ad8b590665 0xbb402486b11a7a 0xe3c2cf845306b2 0x3ec2528acf164a) (w 0xdbc02d849b086a 0xdc246838b0712 0xbb2024c02f02e6 0x333c34e895705a2)) (q (w 0x1294024811f0732 0x126c21a80fb02e6 0x12dc01b836f00b6 0x10d407d8047005e) (w 0x5aa017c05b0936 0x16740174037822e 0x262c551402f81f6 0x37241c38cc51ae2))) (q (q (w 0x11e01785a70b3a 0x24f2024c5f7104d 0x2a8c1c38cc51bbe 0x229a02dc02f1b92) (w 0xe642b480fb8bee 0x19f41514111871e 0x9dc1f186c1022f 0x11242f485f70f46)) (q (w 0xc0c6d281c30142 0x2a8c49e845906d6 0x37241c38cc5005e 0x5ce33982a2823f) (w 0x9dc064825911be 0x4440f185f70f46 0x17a4128809d023e 0x70c16e84810142)))) (q (q (q (w 0x11641b583031b4a 0x33140178aa3127a 0x9b208fcdc9070e 0x47c02485f71c22) (w 0xb7c2ed85d5008e 0x24f402d851706d6 0xe1c662802f1546 0x368c695411f9b92)) (q (w 0x24f402d8517023e 0xe1c5518cc508b2 0x312202dc02f1b92 0x17e4280411f9b46) (w 0xb1422f86988347 0xbc1c1837f0346 0x61c0048d5a84b3 0xd66060829285a3))) (q (q (w 0x96602d838704b1 0x21ba1adc5f91141 0xe262fc885f0732 0x9642398461023d) (w 0x9dc1f54259805e 0x17e4437879f1046 0x1e7c064882287c7 0xc4c2fc83e310de)) (q (w 0x5640bd844906d2 0x1df405382ec87c7 0xb8418983650592 0x191c324898112ae) (w 0x2244405811d036a 0x2ab42fc885f10de 0xd6c1c483e30152 0x11242cd859f0b32))))) (q (q (q (q (w 0x16c02385e908e6 0x5ca1b2c25902b2 0x2aa408e81b511a2 0x17220b9c5e90152) (w 0xa44083821b15c2 0x202c448817302f6 0x56402d859f0b36 0x17e4138802f123a)) (q (w 0x117c2f085dd09da 0x68c017858b04b2 0x16c1b2838306fe 0x6d60838dd882e7) (w 0x29621b2cd3912c5 0xd942c583e3927a 0x5cc28b805b1a72 0x331212cc259005e))) (q (q (w 0x5cc12c83eb870e 0x133c0a6854a82e7 0x14842668b8a84b3 0x9542a48b2d0a96) (w 0xb7c2cf8c42886b 0x76c1b584518b36 0x2a8c49e8d390a46 0x10d41f5817304b2)) (q (w 0xbc023805b070e 0x114e2ea847284b3 0x115e017853f0b92 0x291419d835108e5) (w 0x157c1b48a39170e 0x9642cc84571a72 0x11c0178387086a 0xda212cc17300b6)))) (q (q (q (w 0x17540d4805d0096 0x24f418185c9050e 0x1664239846106d6 0x167c660404b821a) (w 0x9640b981dd0096 0x12e017805b0b32 0x12c1b584511279 0x16c086847302e6)) (q (w 0x1c64279404b805e 0x16c0b9804b0a3e 0x17e4493404b805e 0x32413b85ec80bb) (w 0x15ac5fa880b1046 0x134c2e4859f050e 0x217c43785010f3e 0x5cc025805d0bf2))) (q (q (w 0x16641ad846108be 0x964239802f00b6 0x300426c404b808e 0x41c2c685c90b36) (w 0x964017805b0096 0xd6c32088228097 0x202c053859904d2 0x85410d82470efa)) (q (w 0x12c224817300b6 0x1e7c437804710be 0x17612c84730bf2 0xb241ad8b3911c9) (w 0x1df41888599014e 0x9240a981551016 0x21bc280805d124e 0x16c02385f910be))))))))) (q (q (q (q (q (q (q (q (w 0x11cc230845f0892 0x176025802f04b2 0x92a0d4c59f00b5 0x174082810b0b3e) (w 0x208a025c05b0096 0x34f4116830f00f6 0xa8c339894d1262 0x13e413883990626)) (q (w 0x1a3c2f08b6106b6 0x5cc2f487190b32 0x21bc22f805b0b16 0x68c017877d014e) (w 0x217c025838306fe 0x9642fc880b008e 0x6d4148404b8352 0x13e41f080f50302))) (q (q (w 0x147c2f08445188e 0x2e8c2c58c97065e 0x25541c181a30d32 0xbc22c84730e4a) (w 0x11c02587190b36 0x26c1ec405b80b6 0x12c552805a80bb 0x107c6e4404b805e)) (q (w 0x1ee2fb889c80b7 0x12a0b9c5f71ae5 0xac5094181860a 0xa4454081030152) (w 0x1ec1d689d30092 0x2be427d83c70bd2 0xbc1e885e104e2 0x70405441a98182)))) (q (q (q (w 0x2d7c20e81a8836b 0x2be41e385231882 0x12c1f5845d058e 0xc9c189802f0302) (w 0x2b2a0d4c32f0662 0x6a46e4845912aa 0x6a6017804b064e 0x107412cc59917a1)) (q (w 0x12c0238dc908b2 0x6a45a581a9005e 0xc9e2fb86868353 0xda41f0c37f0345) (w 0x37240258181083a 0x10746e444519696 0xbc1948c070346 0x115e22881810096))) (q (q (w 0xadc4c8802916c9 0x118e203836b0592 0xe1c22b83811711 0x11c0178dc91112) (w 0x17dc22881a90302 0x11a421c804a88d3 0xe64231443988a2 0x10e442f886f06b6)) (q (w 0x2b04565835306e2 0x6a40c08047005e 0x12c2fc84510626 0xdc62fc8c8308d2) (w 0x10741b8838707c1 0xdc623481810096 0xf8606485f70f45 0xbc2f085a90a05))))) (q (q (q (q (w 0xe641f089908873 0x153c21c809d0092 0x11a62d080fa88c7 0xe1c1b582c908c6) (w 0x2840078051009e 0x107422b833b1b92 0xb1416083d1079e 0x6a40258407008e)) (q (w 0x6a61b884510626 0x60402580470841 0x17e441140478352 0x6062fc879e8097) (w 0x11a0d4c5f910dd 0x1df2023c3710b36 0x17e442f43718bf2 0x115e35f8d1688a3))) (q (q (w 0xf1438144638dca 0x1b844e4842717ee 0x14471c43c589c2 0x2b2c03d448d830a) (w 0x11c56580868937 0x7e60fc80fa896f 0x12e62fb8acb1129 0x134e2b4873319e9)) (q (w 0x17dc3c080a7101d 0x17a4116880e8a03 0x1ad433085f70a07 0x12e4167850105c6) (w 0x134c0f185a10b4a 0x12dc1e383d1080e 0xbc16282c1180e 0x146e20e8417131a)))) (q (q (q (w 0x10e4258800b05d5 0x564265854b028e 0x12ec27281730972 0x178427d8523051a) (w 0x3041f080491756 0x1ab45368981061e 0xf4415e84070d62 0x126c25b831b08e2)) (q (w 0x146c0fc839908fa 0x2c940508417131a 0xb041e382c5180e 0x10740178047079e) (w 0x305c2d4850085d7 0x12dc1758a9f0972 0x7e42038417131a 0x301c59280a10a36))) (q (q (w 0xbc02383cf078e 0xbae16082c5083a 0x105e3a481a70eb9 0xb8221cc45917c9) (w 0x13ec4c08bab0892 0x2a7c25d83990d5a 0x263421c80a10636 0x101c0178ac90972)) (q (w 0x12de03d8047010e 0x43c084810d02e5 0x146e2308c128973 0x8bc28fc5f7101d) (w 0x140460b86b50cc2 0x12c405085a90226 0xc2c180898d0872 0x12dc1638ac908fa)))))) (q (q (q (q (q (w 0x17a425c851b180e 0xbac2038047005e 0x15a656584b783f2 0x21e41708983153d) (w 0x157c224831b0732 0x255442c887d10d2 0x10e42b48495108e 0x11c42038047005e)) (q (w 0x12dc20d81f905d6 0x7e42308c2c83f3 0x7e625b8471005e 0x248424985c707c5) (w 0x107c238802f03f2 0x126414f41f9896e 0x129425c82eb005e 0xc2c23881f90a9e))) (q (q (w 0x10e62fb889487c7 0x10e426584e902e5 0x153c252847107c6 0xbc0fc85e314de) (w 0x33f21f1c4710a8a 0x7e42a784a5008e 0x12de2fb85e90152 0x44c5098a7b07a9)) (q (w 0x7d435a8661045e 0x1694167851f0a02 0xa341c785a10872 0x161c10c85e109a6) (w 0x12dc4da81d902e6 0x148456482c7131a 0x101c2f483e30a46 0x11c043802f05d6)))) (q (q (q (w 0x7e42a784a50972 0x178c0d0862a87c7 0x95423f86f10996 0x2f3414f85171242) (w 0xbc175847107c6 0x7e42a784a50972 0xbae2d081f8853f 0x307c35a8bcf0221)) (q (w 0x169428f850105c6 0xf8e4c680a10bd2 0xf8c23fc5d50a89 0xbac2408439059e) (w 0x28424d898d0636 0x118406e8bcd0616 0xa7c224893d08b2 0x153c25280870972))) (q (q (w 0x11c017847103f2 0x16646e440dd880e 0x166c6e441f981ba 0x17e4448429f81ba) (w 0x6c03c816a85d7 0x11942738b2b031e 0xb3c25d84a7007e 0x238c41c889108ee)) (q (w 0xc3c4ff86b114da 0xe6417f86ad1302 0x101c14f85f90636 0x11440fc835b0356) (w 0x6e06e8dc90836 0xbaa0b5cb650401 0x27c0b5829f8b36 0x101c0fc835b0036))))) (q (q (q (q (w 0x3746e4841b08a2 0x17e44fc401b8636 0x17a400d80a901ba 0x7e654881f48037) (w 0x16c0d18461085d 0x3740178dc9083a 0x68c230841b04b2 0x6a402d8dc9083a)) (q (w 0x6e01780dd0036 0x96602385f91099 0x17e444c851d1641 0x372420e81a308c2) (w 0x96400d802f00b6 0x2584176401b81ba 0x226447d80a880b7 0x333c089811d0096))) (q (q (w 0x1984494822f1a7a 0x29c17686b50d62 0x17e42cf880b0bd2 0xe642cd82eb059e) (w 0x16641ad859d08a2 0x3762fc877d1b92 0x6a400d847306de 0xc2e22689f68347)) (q (w 0x6c239804716a9 0xe3c4e9804a8837 0xdc405382ed1a7a 0x1a8c34e866112ae) (w 0x106c5e883130666 0xbac228835b059e 0x166c2ce85991016 0x11cc1b781a30b3e)))) (q (q (q (w 0x12e2fc8dc90036 0x12c22c80dd0351 0xb3c14f40dd805e 0x7cc0908a628347) (w 0x2b8c116822f0816 0xc7435a861d0cc2 0x29c1c488e505da 0x166440582eb06b6)) (q (w 0x37242f4859f0b36 0x112443f88390f9a 0x60422c81a905e6 0xdc43ac837308a2) (w 0xbc025893d01ba 0x37240d185f91102 0x12e6e4859d08a2 0xccc166806113ed))) (q (q (w 0x1134239836f00c6 0x24ac35f8d170892 0xdc11740638636 0x1a1c0f881e70076) (w 0x27c05680b10a06 0x17a416482d3080a 0x147c159838f0036 0x24f45374037910e)) (q (w 0x31640ec838b02e6 0x12cc05485470a8a 0xdc25384a11b7a 0x139c27084fb031e) (w 0x18c372865f0daa 0x1f5444387a30eba 0x1ec2fb831b151e 0x12e428d8439174a))))))) (q (q (q (q (q (q (w 0x16742d585a70906 0x6c023802f0bd2 0x153c21182b30096 0xde1cf83950732) (w 0x13c45d2834f0805 0x376023802f0a2e 0x534575858b0b91 0x1eec26785470a8a)) (q (w 0x56427d8d0f1982 0x18c37284e709c2 0x37442e831b151e 0x16bc38c874f0e02) (w 0x1ee442b87930b3e 0xdc4c6809d10b2 0xacc025801b005e 0xe541cc854f0846))) (q (q (w 0x5645e54037873e 0x8bc32e8a6d09ce 0xc9c1e980a9023a 0x17a404f80ad0162) (w 0x1ec23b80e70a3e 0x169c241843901ba 0x26341f080490b56 0x3042a784230096)) (q (w 0x2bac23f8d1280c7 0x18aa090c58b0b7e 0x9ac2e4814d042a 0x176c2668be104da) (w 0x38a0c0c523127a 0x9c404882a300d6 0x60468985e107b2 0x1384373867d0c4a)))) (q (q (q (w 0x11bc331406b89f6 0x48403585dd127a 0x1c6406e885d151e 0x27442c87930e9e) (w 0x12c00d802f0bd2 0x109c031859d0b5e 0xe6401b80c1085a 0x28ea01bc423071e)) (q (w 0x1b5a035c51f0a02 0x44423a84a1022e 0x161c2ef8271042e 0x28ec0548c5902e6) (w 0x140425984d10386 0x16942a285490a3e 0x2a4c4c68439059e 0x2bac689893d0b46))) (q (q (w 0x12e407d85e916e2 0xdc252802f0036 0x30421440918096 0x1afc2728d1702b2) (w 0x8b432e865f14da 0x11242ea8cf503c6 0x26a06ec31b09f6 0x33d4041c0830432)) (q (w 0x374689858507b2 0x16842d2851f0a02 0x1ec00d84b90bd2 0xf6c017804b0a2e) (w 0xf6404184d281bb 0x1092041c45f0b0a 0x19743ea875d1252 0x1ac116848b0b6a))))) (q (q (q (q (w 0xf8c2d28d9307be 0x108c2f484990902 0x344c224807b0636 0x78c25c804b0036) (w 0x1ae1c783db09a6 0x1ac071c5a10871 0x17542f480dd0152 0x20c16382f31a26)) (q (w 0x6c07d851707b6 0x12e401780910a42 0x12c1c78037094a 0x1ac16780e280d7) (w 0x12c01b84a501f6 0x1ac2d1898c80d7 0x12c01b84a501f6 0x332c25489b0806f))) (q (q (w 0x67408288f9148a 0x145c3788c3b0522 0x344c239834f164a 0x28422c843f13a6) (w 0x6c023802f0972 0x26c066807e80d7 0x1784291821f0522 0x2bac23783d90bba)) (q (w 0xe3c01b806b0242 0x1fe017801b0096 0x2d0c14081191781 0x198455d82a3045e) (w 0x138c37386e10cfa 0x24509826902b2 0xbc412e820b042a 0x29c45e814d0026)))) (q (q (q (w 0x176c0e18477059e 0x20042e484fb0a46 0x1dcc43388550f2a 0x2f84436886b0f7a) (w 0xbcc2668be70cc6 0x1fc239893d08b2 0x14b402385e90242 0x153c017801b0b5e)) (q (w 0x16742cd859f094a 0x12c1c7803700d6 0x255422c886880ff 0xde01b802f00fe) (w 0x1fe29085171649 0x20e007805119d1 0x38d2048c1a10a8d 0x26e24a84cd0a7a))) (q (q (w 0x333c41682d31771 0x1c2c239836f040a 0x3bc03c83c50892 0x16742ae830f05c2) (w 0x1b944e4892b0d7e 0x16bc23b84e10dc2 0xb2c38040dd8636 0x1134239836f199e)) (q (w 0x30c06384490896 0x24ac35f830f05c2 0x1e6c3e288770636 0x150421e40c3906a) (w 0x31e2cd84730eaa 0xa8c1258cb71345 0x167c66381c3029a 0x31c22f85d50b92)))))) (q (q (q (q (q (w 0x19ec37284e502b2 0x17a418d80dd0186 0x13ec24a85af0b96 0xdc252859b0136) (w 0x30e017801b0096 0xbb43588dd50381 0x76c05382cf04ba 0x331c4008855029a)) (q (w 0x17542e4859f0b3a 0x13ec68982c715d6 0xdc04d85210a46 0x12942cd886b08ee) (w 0x6c02584950ee6 0x8ba063c0c3005e 0x198415180dd8362 0xb3c17686b50cfa))) (q (q (w 0x2154071c271014e 0x167c2ce85e11002 0x1dcc063858b08be 0x166c2f480c310d6) (w 0x2172061c02f006e 0x16742f0880901c6 0x31e2c5845f0b3e 0x284c4c083590301)) (q (w 0xbc417680090d5a 0x76c05382cf04ba 0x331c404885d029a 0x17542e4859f0b3a) (w 0x344c1638aeb0892 0x21b4447877b018e 0x125402385e90186 0x26c28b85210a46)))) (q (q (q (w 0x6c02580370b36 0x20c5f140c3805e 0x86c14880d516a6 0xeb41d28b150b92) (w 0x1fc689859f0b16 0x145c04d80c308b2 0x6c02384950a46 0x12c252854f005e)) (q (w 0x26e2c58b6e8107 0x26c2ee84971a25 0x31e18d83b08187 0x6c02584970241) (w 0x1b1c6d540e3805e 0x5343dd80131b76 0x151c5d2809106de 0x167415285df0a8a))) (q (q (w 0x116423080e30b92 0xbc51c80c30892 0x153c01b801b008e 0x166c041804b094a) (w 0x133424986d08027 0x12c04180130b7e 0x7c428f4013805e 0x263414685ab0092)) (q (w 0x12cc268860102e6 0x13ec2ef854509d2 0x12c23b84e10aba 0x1af4536802f0026) (w 0xc6c17086bb1392 0xb2454a4083806e 0x147c28082ed045e 0x26342d480918bd2))))) (q (q (q (q (w 0x20c21c84c90b4e 0x1b0435d866112ae 0x1ec23e831b05c2 0x112449e846f17ce) (w 0x12c25c8037008e 0x4c050854f005e 0x196c4ab80908107 0x105c0d780a88123)) (q (w 0x13940ac843d037a 0x17a42d480910dc2 0x2632061c013006e 0x4c06180e38b4e) (w 0xc2c06541118636 0xb4c166803f07c2 0xb840778079055e 0x1afc2ae8333061e))) (q (q (w 0x1b9424789c91256 0x11dc27087030dc2 0x13ec18d81110872 0x15041de807b08fa) (w 0x29642ee836f0a7a 0xdc04184731a26 0xbc00d804b0972 0x1e600980a10a9e)) (q (w 0xdbc1028063061d 0x1c1c23989290d7e 0x31c2ab84490e0a 0x2e9403d831b08ee) (w 0x6c02384991472 0x12c2a7851b006e 0x15ac00980a1005e 0x16dc20b406380f2)))) (q (q (q (w 0x151c0e181d90107 0x16a414781730996 0x12c2f483e10092 0x2632063c013005e) (w 0x5cc2d384cb0122 0x12401785a9051e 0x31c18785ed0d76 0x15ac01b8d0d04e2)) (q (w 0x18c21c85a90a3e 0x1ec18d854f08fa 0x2bac2c7838b0142 0x1e400984b90096) (w 0x150406140c7805e 0x10e406384fb0a7a 0xc6c2a7847d00c6 0x12c00980a100f6))) (q (q (w 0x4c031843901c6 0x1754549893c818f 0x70c04140cb88e6 0x361c19b89e912f2) (w 0x1240f18bf10a0a 0x26342808d3d045a 0x155c38486610b4e 0x163c28b8ba508ea)) (q (w 0x32c2378aeb018e 0x18c21c85a90a3e 0x12e401b80470bd2 0x4c2a7851b0036) (w 0x1e42b5802f0096 0x238c36c8b4280c7 0xac418b87050c5e 0x155c24585b505f2)))))))) (q (w 0xb3c37f81f90e06 0x6cc0da407988ee 0x129c271811302b2 0xb3c2f488e314da) (w 0x107 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9335043363591919697982),(3,1338782651207984607975840436797446),(6,1026919682631073927),(8,1026919682631073931),(9,16711163983),(10,80273610948624),(13,1777793),(16,27717009470),(23,2064513),(24,117660227911766),(26,918844286824349742),(27,8657723471),(30,1693419988130340967),(34,247610677356250354299502420008),(35,1695873),(36,136351925149754),(37,16107184207),(41,175930451402811),(43,8389091376),(44,23287824446),(45,1508753709428424726),(46,73752592536779443454509202),(47,4612095886679368613917),(49,119855425413199),(51,7890714018136336801458602056736802),(52,11437445230550092947478),(53,1117025212832948314),(55,27717009467),(57,15385066493217537122330),(59,3813882065134531181969828853543102339344777250),(60,175604977469897564060945623318035337723983),(61,136355146375274),(63,76473450488742895968469198),(65,1052288025235234467167957868623),(67,136353267327054),(71,950362888018804883),(72,8539508531523059748422268704448594),(77,139104932954325),(78,14362820694),(80,136354072633434),(84,11677450286),(91,16175112241),(93,1139543212648112304),(97,38552297673983099102879683107799818314),(98,103916332482729),(110,1396149973036703766),(112,70372905418800),(116,80273610948643),(121,91819019944070),(122,94018043199622),(123,98416089710726),(124,124804368777350),(125,136355683246194),(126,8486344547104015343750),(127,138552290164797),(128,95117554827398),(129,99515601338502),(138,71032804635591001771688075),(141,9003105606939358675099),(143,8634058125577939419307),(144,9335174032310597877976),(145,10846928735012546469894),(146,10847144907794660253719),(147,100617126535337),(149,127005405601961),(154,37783101309053563033591825),(155,1035927981128999046),(156,1035927973007777808),(162,15975348768584749072392),(165,623996742093032377854448754856),(173,73450656103665879947215002),(175,132502896582791),(176,487304290122605574901487157182466651111458),(177,1445688469694529562),(179,2170465435547780508135207559380998),(180,1026919682832433320),(181,371416772203367158193119158346),(182,75264524651110567131840598),(184,96768768712843),(193,1053944579064430763),(194,1053937981860438154),(195,1053944578930204810),(196,842269349062525062),(197,37783396492987540009639996),(198,921139219441970303187357696050),(203,8855473083357954695207),(204,28186771518),(211,8120623152),(216,4161151015),(220,103915594293414),(238,16107577518),(239,1441248099435544638),(242,4722780864068645797914),(245,38687840102695747849527322),(247,9335137998015148130492),(250,1540279456911474758),(251,11289668611578937106450),(256,284757342233196325944452268058),(257,9003105586046356021395),(258,100949254004974105169363023),(259,1089971177462849682),(260,1089973376486105234),(264,623994928667413969166757707983),(265,15385107008019447037972),(268,139102986346675),(272,111830250545370408986271794),(273,1558296054712582170),(276,576527279736946750),(283,842274847426166938),(288,8670951612624504545455),(294,16644513974),(295,175930450763793),(298,1139543212648169648),(299,1414163272303001642),(300,16107184206),(301,1414163272302936090),(302,574473699432974587808892387495),(323,9187568547375361794232),(324,97318457401512),(325,2515266397298923014271456770277404),(329,1558296054712647706),(330,38689869460746876463071270),(338,139104060121269),(347,1035947225669755014),(348,14794739153262386675778),(360,70730646913613845308473515),(363,136904567357622),(364,85837127803408787347546131),(368,1558296054712647754),(369,1540279456911376406),(374,1540278906820018198),(376,4706088545755149215797724698706054),(378,1135009922515615898),(382,2974039),(383,1540279456911474710),(386,14564319433),(391,1558295504352788506),(401,37783101309053563100700689),(402,827043686533867342118183862342),(405,129207314784410),(406,2535600817311215543840439949131810),(409,1504246261309063238),(414,14564114495),(415,995415378242396298),(419,1504253408134668358),(421,68723637878813),(422,126941195970631135958482956),(426,316950432973831408656149200956),(427,563016481593032766),(431,11807051246230196174895),(432,576494840855281686),(434,75264524664632914107597007),(435,4722758330125778305049),(442,9298244509318241714380),(445,28992077886),(448,626472622171585122908306514120),(454,27918336062),(456,819754099772031030),(457,19109680895795185690677187267669344262),(461,4722888963654916128830),(464,28723642430),(465,12470512453668838203410),(468,28455206974),(472,35063091961364546388115530),(473,13577857542692556046415),(474,995413179554291858),(479,188022327369750),(480,111829881547431942942285874),(481,576493191252230170),(486,7859263338288086687922),(489,8929066404873044705419),(490,117659959246987),(491,579421832738870292026138124470),(494,32342381650910976496189482),(499,70372703993885),(500,12483674158),(501,16175112399),(502,4722645732437975711782),(503,576493741612023834),(504,4722911480553876947006),(505,139102919295093),(506,21270102391357545350548015330831818778),(508,846820508149126327687409426454),(509,1094478076094660755),(510,76170997632377407489564826),(513,8892393622247847887035),(521,188030850195478),(522,8590319633),(524,846824135369716858559388114966),(533,596757829582484924594896044208),(536,1932092624492609558),(537,138554706501746),(538,626472924402985975673557475504),(539,70729503089366741116346506),(540,136354877939814),(542,792726998207676433),(553,1139545411805708496),(555,15827788350986566361114),(557,1139531116543705242),(558,1139536064883155144),(561,13392818133256905547802),(563,4612231017210392854588),(564,136354945048690),(572,132506386596049),(573,1441222253663821841),(574,16242262243),(576,15705358563),(577,1859799),(578,136355885326525),(582,599233709255209286278952878251),(590,1540347076876484630),(591,96768163823662),(594,136905371951218),(604,16644874369),(605,284758853980834210783664201807),(607,1058472918307430539),(608,138554706378813),(609,127006949105834),(610,13282196226605859799080),(611,100616991817774),(617,74962403921718345767469234),(618,1117024664621465800),(619,1117024664621465768),(620,1080992019110232232),(621,1117020816129196200),(622,1117024664621293736),(628,1139543210836074669),(629,1080966725309087856),(640,1116992771803766807),(642,129205167079563),(644,21542993982),(645,770185909051547674),(646,102262165159985),(647,11744452651),(648,1139531660124684350),(649,9298248979925070422062),(650,13429788193594314162220),(653,1139547061408899277),(655,136351656714294),(658,963884131993116823),(659,76169300329238650061930647),(660,12655042961845294653465),(661,316950433453550337364362207254),(665,117109666349102),(667,8412557569709665632395),(678,1544785255830536266),(680,851283145924149423),(688,503637012723911955489638223225871143288850),(689,125359158403279),(697,76473487301162949479456914),(700,69823509795508911151956103),(702,14832754886),(703,10884029392041627942946),(704,9335137998564903846064),(705,13651113095330943262770),(708,1139544861982818365),(712,38689869393186286123597850),(713,1117027414004367540),(715,130307833077937),(742,76473708761182573352820905),(747,931043344366755122988932988980),(748,76473450479740094290428073),(754,307042983687456028022492430370),(755,1504317179809054790),(757,12765664862997775466522),(765,14351864145614343323654),(766,13429788193594314154028),(767,14499438098204019736582),(769,14315123789751604543522),(770,2312442300355490579888528234397714),(772,15089733908562725388294),(773,15089887040847405711394),(775,9187325328253854843050),(778,3547451),(782,3547417),(786,3547421),(787,14499591230488700059682),(788,11677458456),(789,1026919682631098536),(791,14499591248083033849922),(792,102816082608267),(793,127005875363889),(797,3219763),(798,1089970077414260850),(799,783706608773414975),(801,14647165200672710262850),(805,3547439),(808,1035945570160394329),(809,6937183316949163745137512682283054),(810,80273610948709),(812,34760602292582298973298735),(813,3449143),(816,3547447),(817,1121528814205796553),(818,71032730817082911062605962),(823,932356185352691847),(824,1035908187906162790),(830,3547457),(831,1089951383434608754),(832,544997684231733295),(833,1080944184179867760),(834,80273610948636),(835,1116972981198831736),(836,1053922586415644778),(838,1878064824006098994),(839,9335151511563212128460),(840,175930249535536),(844,626472924366164552817562976456),(847,9335147007963584700620),(853,1058471270986408136),(857,13208413754460270772294),(863,3514715),(865,64685206127272410331078795),(870,3383655),(879,3416427),(881,2974043),(888,1139543212648267957),(892,1117027414004408500),(893,623996742093032377856596467912),(896,8053899350),(902,129207784546474),(905,5111781311226121239412233716990152),(908,2040035),(913,1026919683100868776),(917,1441222253663969309),(918,9335169527061367455956),(921,1859767),(923,14429667463),(926,819751900613623854),(930,2454431560583041301546289728946210),(946,80273610948632),(963,1053937981860438171),(980,963870386151374982),(982,819735405792378934),(984,837749804301860922),(987,927821796849270862),(989,963869287847886934),(991,3121499),(995,109413622153383),(1001,124806851911818),(1003,9335137998015416795348),(1005,1135006073687965820),(1035,1117010367815032890),(1111,196819561537603),(1112,196819561537571),(1113,125359158403281),(1114,111228813266389900884541488),(1115,13893189833),(1117,2941249),(1118,101716705263788),(1120,3449209),(1122,76473450484247542745219244),(1123,4722911482203211284528),(1124,129206576603275),(1125,3088753),(1127,128106997817542),(1129,12215238719),(1132,14698070163),(1137,3481959),(1140,1855553423341944936),(1142,1058466873409683663),(1144,2332724719933924086383570313297926),(1146,113813212455110),(1147,121509995208909),(1149,129205167055014),(1150,91277699689437103546294314),(1151,21475762223),(1154,131948912025659),(1156,12483739711),(1158,12483674175),(1159,601701730873113600380110192774),(1160,14429905050),(1163,37783396483988588098945072),(1164,72846340956976084891861126),(1165,132503701938349),(1167,14698070155),(1168,1139543212648366288),(1169,1139543212648317130),(1170,963850593868234838),(1171,1080962878159519856),(1172,3481935),(1173,3514703),(1176,3383643),(1179,1026942225773895887),(1182,139103523545288),(1185,118211393175703),(1186,125358554357967),(1190,3383607),(1191,544999332492329020),(1194,16980418780),(1195,3449175),(1196,3383639),(1197,3088727),(1198,4612194984014522048529),(1202,3416445),(1203,842270998598467723),(1204,14315123807345938333762),(1205,16980418748),(1206,1026919682966642856),(1208,14765744275),(1209,14698373270),(1210,102814740168794),(1211,12550586507),(1213,9150283194377475915866),(1214,127005875372207),(1215,3383631),(1216,3416411),(1217,2842967),(1218,34760011924706101771681818),(1222,136353804197974),(1224,27506309415048039130251290),(1226,2287666511357417930774),(1227,127005875364010),(1229,8929260079443331440723),(1230,16911933499),(1233,126456320278589),(1234,133053390143549),(1235,138550142541870),(1236,138554169442365),(1237,13208413754460270542886),(1238,783706608773414958),(1239,102816149790859),(1240,9150670557827942449320),(1241,846779546565255338),(1242,132505715417264),(1243,3481969),(1246,3383659),(1248,4722929496601989201980),(1249,127007553347719),(1250,1049464069583937707),(1251,11745411121),(1252,3449203),(1256,118211460325511),(1257,120960977617083),(1261,299615645461891783585207672854),(1262,131949046661206),(1264,623996742093032377854448730280),(1267,102816753819802),(1268,9335137998015349260457),(1270,102816149790893),(1271,226507985764412),(1274,8633918497494601515146),(1275,2028448957264014187361744988487686),(1278,13872528070710057959509),(1279,3416435),(1280,931005871798895159291025457210),(1281,8053997654),(1282,7651115062),(1283,1035945575932575878),(1286,114363102060679),(1289,1053944579131490442),(1290,175934545068094),(1292,1035927981598785687),(1297,175933739761726),(1298,1085492868750631110),(1300,14020088512500852293692),(1301,113257751429198),(1303,14429667475),(1304,1058466323385409671),(1305,1261591),(1306,12282183827),(1307,13208332681418425950255),(1308,16242229475),(1312,129207314800838),(1313,13872528070709923864664),(1314,1139543212648317098),(1318,129205167063215),(1319,8855473044873370263623),(1323,226507985764400),(1324,1139544862318485724),(1325,14698569875),(1327,13651108582383788974135),(1328,170427993702438),(1329,2028466290842674116885172300431366),(1333,7505387898412236316570225952514146),(1334,3481963),(1335,139104060407989),(1336,15906234541),(1337,12685009069),(1338,139102986297517),(1339,11745444009),(1341,1053944579131490459),(1342,11585073225236054728730),(1343,80273610948654),(1346,120410953302170),(1347,109413622014098),(1348,1103514963975757970),(1349,132505044328583),(1350,103366643761299),(1351,65977879126102),(1355,131955220676655),(1359,103367400792108542938767439),(1361,132505916866767),(1362,1139543211574493391),(1363,8080511659036887793727),(1364,16107552817),(1366,16106528815),(1371,11208441991),(1372,13577366650333239574576),(1373,3449191),(1377,96768768565387),(1378,131953543487656),(1379,74962293209726508034818248),(1380,125358889951436),(1381,136904500256972),(1383,125359158419656),(1384,13872528070710125060121),(1385,114363102093451),(1386,129204361674891),(1388,1914089222441615402),(1389,8892384605701469208714),(1393,381132868086438622483239765877504878977034),(1397,132506453704913),(1404,139104060383445),(1409,569517103203583678677785837703),(1413,1035858154019414040),(1414,1062978719844114637),(1417,7707939646129764596837884078243900),(1418,139104597270716),(1419,120410617782426),(1421,8892393607397393498174),(1422,810743601982406702),(1423,1085496717980573866),(1425,139104597278893),(1426,8634067138824709456076),(1427,175930249560093),(1428,120409141239986),(1429,7505387856700126030729720984199195),(1431,119859250946183),(1432,113650834045464184061886526),(1433,76171219020335037466517712),(1435,134702725243050),(1436,13960339531),(1439,1139539913509298381),(1440,316947410474810426097557692478),(1445,16174932170),(1447,3514711),(1449,120960977551547),(1454,1139544312226996437),(1455,16174932166),(1456,16107520049),(1457,8707921672962785788108),(1458,1228827),(1459,118209178165311),(1460,100615448510488),(1464,139104530301141),(1465,6936818045462168944774),(1466,1139544862318100653),(1467,76471531802160004332847150),(1469,120960976576539),(1470,8929210537655454359691),(1471,129207314809039),(1472,2535600816705940878209742134288410),(1473,238052857839664),(1475,8486466158589753491595),(1476,4746653365566915466453483746058440),(1478,824254399454986286),(1479,8892366589103936454790),(1481,1441249196128059452),(1482,76171182131347190535807180),(1483,76473450479738993033724076),(1484,4612231017210325958685),(1485,1058448728716075162),(1486,1139544862318362829),(1487,238056952037424),(1489,76473745632148873740386504),(1490,76473450479738995181469900),(1492,4722875446807511941168),(1493,9335169527061367455961),(1494,126035128925842303265628252),(1496,132505110683753),(1497,8633859902864313901102),(1498,132506990485703),(1499,132506990485680),(1502,1085496717980950733),(1503,1630361895557636173),(1504,13318999609771288756258),(1505,76473192009122789901680778),(1508,73146911988722182323912850),(1509,8929066404872709161106),(1510,1139543212648243401),(1512,8929215044004330766538),(1515,9298140916629865365708),(1516,927808049665204302),(1520,1121528813668868272),(1521,599233709255209296722970951818),(1522,599233709292125307270466224332),(1523,626470808782878213465190285513),(1524,1657386792259280913),(1528,1139539913106481325),(1529,1139547609687875765),(1530,8929070911221921120426),(1531,921139219441970303187357958226),(1532,15089887040847741206545),(1534,76473708765686172980248776),(1535,13208413748962376736809),(1536,128107064975561),(1539,9335137998015148269772),(1541,9298244509318241714379),(1542,1135039612953682121),(1544,544997684567400495),(1546,114363102470279),(1547,12618090910408166268950),(1548,12618090910408166268998),(1549,1139544312226742453),(1550,4612231017210124419132),(1551,27808651550416138681237526),(1556,9335151512112900833489),(1557,72846340947973834312122568),(1559,8633913996643820191879),(1560,14315123789751940145186),(1561,11745443879),(1562,102816485294234),(1563,842273196279382070),(1564,8670987648019868237962),(1565,139104060350652),(1566,13423288457),(1569,1035927981598785670),(1570,109412029908202684592807978),(1574,1053962173465280650),(1575,614092012594657280801826586802),(1577,1085481323207401670),(1578,1103514961828012178),(1579,911198831170329092483483123760),(1580,9335169526511208620205),(1581,14698602643),(1586,98416425255046),(1588,38687913889675890709995542),(1590,96217066455174),(1592,1441222253462552605),(1595,1026941125456904346),(1596,1058470171944542378),(1597,111829918476942290041921591),(1599,1396179110363324454),(1600,102266863288378),(1603,100615448510550),(1604,8929210537655118545042),(1605,117659959222411),(1606,9335169527061300076717),(1608,95665162469422),(1609,1139531665762648237),(1611,1058472370632253579),(1613,1049465171377447046),(1614,119859049332826),(1615,837768498281513018),(1616,71333338764784021524627473),(1617,71333560152741101678542877),(1618,133055739748507),(1619,100617059385479),(1620,13577348635934797389871),(1621,9335169527061367193780),(1622,9298244509318241452204),(1623,12550586515),(1625,102816082665626),(1626,71032804599555056316268682),(1627,102816753819818),(1628,101716571013289),(1629,102816351084694),(1630,846779546699489450),(1631,19109822912278910582534009236425588762),(1632,76473487157030168680571050),(1633,837765749569536138),(1634,16175112400),(1635,1085495068847669424),(1636,56826228627673894269403165),(1638,8966171583096624423118),(1639,12322906976431257542726),(1640,9335142502161846821044),(1641,14429929535),(1642,1761465),(1643,8634062630277010899082),(1644,986406528444915883),(1646,810743601982406719),(1647,120409141239978),(1648,98416626581638),(1649,8486466158036507517062),(1653,1139547611231781052),(1654,9335151511563211866284),(1656,71032730812578761746538634),(1657,126456051843135),(1660,12214329360),(1661,138553297944777),(1663,175929444196399),(1664,1139542662825058485),(1665,128657693171867),(1666,96768768532615),(1667,1085497268139139241),(1668,13577348635934797389872),(1669,15235178663),(1670,1139540463399272636),(1671,1139547610761617589),(1672,8633918501343362138284),(1673,1085492869287575764),(1674,1139544862318485692),(1675,12765628834750780792858),(1676,103366643605651),(1678,95663484747822),(1679,1116992769119412278),(1680,9150242661980829327447),(1681,891813343278465159),(1682,120407731691654),(1683,9335169527061702738093),(1684,15637799081),(1685,1053962173465305226),(1687,6936818041062713122950),(1688,117659958689855),(1689,12550856851),(1690,9335156008563756302517),(1691,100616790794378),(1697,13208386729564038815782),(1698,1058471271456170138),(1700,1049465170437791912),(1701,8412539555311223431340),(1702,8633913992795529773191),(1704,175929981001745),(1705,16175112368),(1707,614091105974070521880817033383),(1708,70730646931632093517660294),(1711,100616790818954),(1712,100616991866926),(1713,100617059229834),(1714,66196326490280453752537226),(1715,34759975017706604842237978),(1716,120960239345863),(1717,9150675058121249792105),(1719,828762948696924295),(1722,9298249001915302977622),(1723,13355924648408021327914),(1724,102816619511962),(1725,100616991588398),(1726,13651113095330339184727),(1727,986388935453499547),(1729,76171477310752275358351477),(1730,1062978719843836079),(1731,124806650757288),(1732,8412557571359201657000),(1736,1089990964980629597),(1737,1117010367546597430),(1739,13872528070710125273191),(1740,3166841946425577600608726120151796729356886022),(1741,8412557572458780418214),(1742,103367622207080622914215958),(1743,9298240006267967332527),(1744,284758551638698843234070356047),(1745,114363102224523),(1747,284758551601751309691830812694),(1748,1139513522210095258),(1749,1053941280395296874),(1752,927840490828922958),(1753,8486430115490425069607),(1755,8486484121854260568154),(1757,1035926881885814886),(1758,9150620988537844391975),(1759,981886981737521210),(1760,129205167055017),(1761,1058448729051619463),(1762,824239005419749478),(1763,5111783787106199801161736708022476),(1765,1058470171944280203),(1766,64684025391519459930357846),(1767,1914089222441812010),(1768,120410483581067),(1769,842273747377643670),(1771,132506923524303),(1774,8892294512816187367510),(1778,8634058125025498710151),(1780,117655328178225),(1781,1053959968669909081),(1782,842273747645841542),(1784,70730646931628243549544618),(1785,1026941675816779983),(1787,238052857856060),(1792,9298240006266692165771),(1793,8855279429126284427376),(1794,131953073193023),(1796,824257149844930711),(1797,626468388938715869480406302854),(1799,842258351731556380),(1802,1058448729051447435),(1803,1630433364417265706),(1807,76473450479738993235148974),(1810,12282183815),(1816,131953811923116),(1819,626468388938756412872705859722),(1822,623996742093032377856596500680),(1826,842273747041992855),(1832,14020088508102268911645)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2538712 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fdc3888bf90545 0x16c4077820f0eba 0x1ac438281f50aba 0x1e424780830cf2) (w 0x172c2f482cf08ee 0x12c00980370a5a 0x29f40244079805e 0x199c2228b530182)) (q (w 0x30c28f80910626 0x150403c84390b52 0x1ec23e84fb0a7a 0x29642ee898d04e2) (w 0xef41e583a5162a 0x116403584731a26 0xdc2a780630846 0x6c02580130972))) (q (q (w 0x4c2348049805e 0x1404167805a80c7 0x2842d2898d040a 0x344c1b78ccd0b46) (w 0x12e401b804708e6 0x12407d801b0096 0x18c009807b0872 0x1ae2d2850080b7)) (q (w 0xc6c4c682cf183e 0x112422c80a10b46 0xbc01b807b00b6 0x18c21c804901f6) (w 0x1ac176405b8026 0xb3c25086d5169e 0x2e942d18475131a 0x1f5c22c84610966)))) (q (q (q (w 0x16c28b8b711a26 0x12407d80630872 0x4c25c8037008e 0x4e017801b0096) (w 0x116449e846f17cd 0x1262468182806f 0x178410d8c290b91 0x344a025c58d08e6)) (q (w 0x6c01788470136 0x4c12c8047010e 0x7246d9899480b7 0x1dbc053849f0ffa) (w 0x28ac2cf81490ffa 0x14f42a08db10b92 0x1784138805b0a46 0x12c2c5859b0e9a))) (q (q (w 0x17dc2f484731a26 0x9640238847010e 0x12e017801b0026 0x16e27186e30525) (w 0x7044f381590182 0xe6417880091426 0x1724515859d04ba 0x198c6d884fb0baa)) (q (w 0x11242fb81d903ae 0x11bc2a584591086 0x212423b893d099a 0x153c02580371096) (w 0x129401788470036 0x4c12c8047010e 0x36c4688881480c7 0x13ec291814d0cb2))))) (q (q (q (q (w 0x211c09086630b92 0x18c054884b099a 0x11bc2a585e90ffa 0x12c01b893d099a) (w 0x6c04384a50a9e 0x21240178259108e 0x21c2cf80470026 0x21c2cd8013008e)) (q (w 0x295a009c0470026 0xe64149401b8042 0xa459780e6805f 0x18ac687836b1936) (w 0xd44274833b148a 0xda42ee85df170e 0x133426785bf0a7e 0x167421a8719198a))) (q (q (w 0x12e1eb8368808f 0x12a031c39905d9 0x1514290859d0b3e 0x2a942cd80471242) (w 0x12e01089ee808f 0x1e6138806b8026 0x1722023c387008d 0x2a203dc4cf1a0e)) (q (w 0xd3c5b1408391a6 0x1fc2ee408789e2 0x1fe1cc884308b2 0x15742b5838f1456) (w 0x27242d781f10ab2 0x167c3fe829b0332 0x1fa048c013008e 0x16bc515884f071e)))) (q (q (q (w 0x29aa03fc56b008e 0x6644e4845901aa 0xa6c009838d0dbe 0x24440a859f0ffa) (w 0x1782050c047109e 0x1ec6d840c3942a 0x9ac6d485db051e 0x30c22485910182)) (q (w 0x15740f180a11086 0x6644e4856b00fe 0x1ff414d80210ce6 0x24440a80130b3e) (w 0x11c2d78a2b109e 0xe64050884280f7 0x16bc515807b0736 0x4c2cf87fd0536))) (q (q (w 0x213c23b8047109e 0x166c02388490b32 0x1fe22c833e80f7 0x145c278805114b2) (w 0x11c03d884b148a 0x36c426787d68123 0x162c03f85e3033a 0x13c402880910b1a)) (q (w 0x212c28b8847148a 0x1ee38c804700f6 0x128a03fc15109ad 0x7540d340918362) (w 0x30e5a782ec8143 0xe82063c28f1925 0x72c00d40cb8026 0x3ee346838c81c7)))))) (q (q (q (q (q (w 0xea2088c1d501c1 0x29b41d4411795b2 0x13f42f889c08243 0x60620a874e82e7) (w 0x17e407141838026 0x68603a860481c7 0x77a0d1c20d0c09 0x4c01041a982f6)) (q (w 0x35dc2aa830e8367 0x37a415541b58636 0x840098d310ce6 0x33b20fccd310026) (w 0x9a2106c10b0b1a 0x298449281e302f2 0x177a10ac1130266 0x1ffa10bc28d166e))) (q (q (w 0x5ec522421f834e 0x117c2648cc68497 0x163c6894259927a 0x96400085e1080e) (w 0x8433982a704e2 0x1eec0e1885f10b2 0x19cc0ef816f0256 0x70c01881f90042)) (q (w 0x4ae6988013043e 0x56427184fb0b01 0x29b415381df04e2 0x11dc01083a90ce6) (w 0x70c698812b10b6 0x218442c8013043e 0x7e442f824b10ba 0x5b42a3412b8062)))) (q (q (q (w 0x5bc27184fb1a1e 0x29b401881bd02b2 0x217c0098d310752 0x843398a2303f2) (w 0x4c42e885b08ee 0x4ac431859b1a62 0x217c01888610496 0x1264380412b83f2)) (q (w 0x87e29f81bc82db 0x2932125c1f910be 0x9660bd84f30a82 0x9c454682150381) (w 0x19d44a689650b9e 0x70c69882ab0ce6 0x13cc27d85ef0ffe 0x152a10ac03102f6))) (q (q (w 0x13cc10a824b04b2 0x7e442f803102f6 0x1ffc0e181a6842b 0x23a2148c1bd0497) (w 0x32b42598d310042 0x854148816f0496 0xc40b685ef1aea 0x4ac43281f910be)) (q (w 0x8560e1801a82db 0x242148c92b0741 0x11dc1d484b311c6 0x5bc42e8cad0036) (w 0x34c410a81bd02f6 0x217c01888610026 0x5b442d812b03f2 0x6f412588628123))))) (q (q (q (q (w 0x11f40bd8a390b36 0x231a048c0310122 0x15242a281c30966 0x2440c087e48257) (w 0xed426940918026 0x80c08381fd02b6 0x45e18d811682db 0x37740de81791b99)) (q (w 0x80c28b816d0f76 0x5b642c85e10bbe 0x175416389b51a25 0x37742c288590a42) (w 0x161c6ee85810b0e 0xc4048885902da 0x2442cc81f910be 0x5b4698807882db))) (q (q (w 0x2164575812a82db 0x14246a8874e8257 0x4c2a78a030fca 0x5b60b68d310122) (w 0x606135878704d1 0x15ac2c2812b10c5 0xa3c2918b7519d6 0x2440fc885f02da)) (q (w 0xc669880130062 0x21940098509164d 0xc63c98d310062 0xc3a048c01306f5) (w 0x1ff440483990636 0x5b6406812b9002 0x20fccc0d159d 0x11645528407067a)))) (q (q (q (w 0x2cc2000c013101e 0x84101c6730e2a 0x203c5518407067a 0x40fc83870026) (w 0x16845634001900a 0x12ac21541f99756 0xcf4070424b8a7e 0x17842a582710386)) (q (w 0xb1c1b583d10496 0xc140fc85211592 0xe1c00988051546 0x243c13441f98002) (w 0xa7e1f387f88497 0x24640e1811f0496 0xb7c18185db0b5a 0xdac5da82db05ba))) (q (q (w 0x117c230893d0f16 0xe1c009880503f2 0x12ac38940018002 0x23dc0fccc0106d6) (w 0x2a8a125c3871666 0x2014000824b0842 0xdaa151c2c10576 0x7e41ba42cb87ee)) (q (w 0x92c55182cb0546 0x640283870002 0x7e61b483511711 0x70c0ac81650e79) (w 0x185413b83e704b6 0x30440487f906f6 0x16742cc8be282cb 0x2f8a125c00b0012))))))) (q (q (q (q (q (q (w 0x96e005800906ba 0x203c2fa8a43100d 0x81614882048547 0x1ab44088bad1015) (w 0x12ac171845d1816 0x2014164836305ba 0x203c2d0880d0892 0x20242d380310b36)) (q (w 0x39c04f8d930afa 0xce42cd85a70876 0x169c21d83d506a2 0x2e6c0138c648597) (w 0x1fe446982cd91f6 0x305c40042db8532 0x19cc408895908b2 0x1e2c13b872b183a))) (q (q (w 0x364c018880f0532 0x166c2d3880d0026 0xf4c3d642dd8b42 0xbae2d180b1015a) (w 0x5e41e985a11431 0x356424289d285e3 0xbe62d0859909a6 0x11e40280471b8d)) (q (w 0x202c72884591021 0x26f43c58727008e 0xc4c27384490ac6 0x281c23b8b1713a6) (w 0x201440385ad1ab2 0xbe4406826f02b2 0x34bc63287ad0112 0xbc4166880905d6)))) (q (q (q (w 0x31da023cc3701ce 0x2042182c8050596 0x2004695852b127a 0x166c4078805060a) (w 0x19f40e182ac8617 0x305c25786b5037e 0xc2c4e98801189a 0x2034023859b1b26)) (q (w 0x4c3b4808905f2 0xb343d68c6504e2 0xbac1788d2f0062 0x11e61b80e7013e) (w 0xbae2a18d2903c1 0xbe62d0847d0961 0x202a185c3831745 0x204455c8327870e))) (q (q (w 0x139c4de86f30616 0x201440685ad08ee 0x2185c80706de 0x2dc44a240018b32) (w 0x440589171022 0xc2c2cc880f1b26 0x165c17582f9100e 0x20141668809189a)) (q (w 0xc4c1a781c301ce 0xfc4193400186da 0xc2e009880f1b26 0x1e2c04d805f1021) (w 0xa64402830b128a 0x12c4403405f9002 0x13bc27682eb00be 0x43fc8a131482))))) (q (q (q (q (w 0xdb40cd81590626 0xa46828a0d0382 0x240738ab70162 0x150c69484dc8003) (w 0x359202fc59b0962 0x9dc0f542eb81aa 0x1fe43c5801303d7 0x6fc47d81590386)) (q (w 0xc2e00080c10382 0x2fd46cf856504d1 0x7840858bf114e6 0x5ec526846f070e) (w 0xc2c015836b0252 0xc2c0158a4101b2 0xc2e000800b0012 0xe446a6859714dd))) (q (q (w 0x24509812914ea 0x1d244ae880a864f 0xdbc1938811070e 0xdb41b58c4d0876) (w 0x243fc8a130056 0xc9e18588090002 0xdbc1c383231015 0x1d246868ca31022)) (q (w 0x1e2c69588050b2e 0x98c40481bf1002 0x354626802b0382 0x4193830b0012) (w 0x202c2cc86fa867f 0x139423b84fd101a 0x204435e8a6d09ce 0xc4c2f18ca30446)))) (q (q (q (w 0x47c1b481f906a6 0x7040ac8263067e 0xb94173802b100e 0x20046268d2b0f16) (w 0xc2c404832701aa 0x600480010182 0x10da0fcc4c31885 0xdac1b481f900a2)) (q (w 0x13454380e685cf 0x11c0fc8437001e 0xc1409b430b8002 0xcec0828d2512e2) (w 0x1440c387ad1426 0xb9c185836d069e 0x25c2082c001008e 0xb2e3d6833b0596))) (q (q (w 0x169c165804f07a9 0xdb41a781051886 0x402382e70616 0x29c453b81e0820b) (w 0x310c25684f30a82 0x7e40de836b0382 0x7aa0fcc001020a 0x1d24405801303aa)) (q (w 0x1fe4060878b070e 0x40fc8159008e 0x31c4064816283d7 0x4c40081d504ee) (w 0x1d243c588ed1016 0x2243fc846f070e 0x56402381eb01ce 0x4140fc817d0f5a)))))) (q (q (q (q (q (w 0x9dc1f741638002 0x4c3c581eb8192 0x5640b18b7f1002 0x11c3fc810503f2) (w 0x1640b640018002 0x169c25680311872 0x70453b81370b42 0x9dc064850b0002)) (q (w 0x4c00787f91212 0x36c17040479002 0x18744c080bd02da 0xe646ce86b50d5a) (w 0x166c406880f1b26 0xc6c01887690b42 0x16640088090ffa 0x313c171856b0a51))) (q (q (w 0x1da4009880f1b26 0xbf46bb40db8062 0x20341cc847705da 0xb3c06d81058b32) (w 0x20240ac8059100e 0x224166826f0062 0x39c04f8c65015a 0x1ff44008047186e)) (q (w 0xcca023c00f0002 0x15c14881c31942 0x201c50c82cf09da 0xb6c3a487f905ba) (w 0xc4c04f8811059a 0x39c22c803119ae 0x25c462d8a5b088e 0x3c0098047019e)))) (q (q (q (w 0x2a12023c0010ffa 0x39c50c8c8b00a2 0x56462140ad81a6 0x2b440080c907de) (w 0x9dc00980470f5a 0x70c07040ad8ff2 0x2b42d387a91586 0x11c3d6801304ee)) (q (w 0x25da056c7f90532 0x2b461b80c985e2 0x162023c0470f5a 0x1663fe85a104b6) (w 0xb8c1358b9f0d69 0x92c66b8d930ace 0x4c005800917c6 0x1b466740ad8062))) (q (q (w 0x1ac430e8929017e 0x1da46c982e30d6a 0x2b440081050062 0x202402c8807059e) (w 0x27c00487fd059a 0xa7c68281c30062 0x1d240e081c302b2 0x2c40138d050026)) (q (w 0x166023800101ce 0x442036c78b01ca 0x1fe413b89090026 0x202c28b88c4815b) (w 0x1e2c22c8a75015a 0x15c28783ee815b 0x9dc0b280ad1022 0x243fc890901b2))))) (q (q (q (q (w 0x16406080470016 0x2b600987490f16 0x12cc01981d10289 0x202c3128cad1b32) (w 0xa1468b81350d82 0x1fec4018811089e 0x1392019c8090f56 0x24c44de8d171992)) (q (w 0x4c15640db8636 0x15ac3a285b8820b 0x11345f985e1101e 0x1eac3fd84490896) (w 0x2032088c20b0026 0x139423b84fb1836 0x161c2d6413589ce 0x11242028bf30bc2))) (q (q (w 0xc3c68b833d071e 0x1b9436f86bf071a 0xc6c1c88033026a 0x20240ac816f04c6) (w 0x201c0608a4d037a 0x24f4236825c8067 0x85c2f085970a7e 0xe440f08b37051a)) (q (w 0x11b41884145900a 0x183c03f846f127a 0x42c0eb8a7314ea 0x1fe0db8805028a) (w 0xa1468b8b830d81 0x202403f8811089e 0xab203fc1c30026 0xb3c13884a71176)))) (q (q (q (w 0x120c685803104d2 0x6dc03f8cf108ea 0xac40380330386 0x44c09981290046) (w 0x30400b80090ffa 0x20043b480130e92 0x1b9408884568047 0xc6c08281350502)) (q (w 0xce06d87150ce6 0xbe203fc2850559 0x359c2de82c90966 0x20344078d930062) (w 0x4c2d0859b0b4e 0x1a6c65180728223 0x14e41648ccf09f6 0x53c405802d06f2))) (q (q (w 0x201c019896d03b2 0x1c5403f88110222 0xc6c06d86730de6 0x56413181c31012) (w 0x8c0e081bf11f6 0x4c05680d51002 0x164060806d0e92 0x43fe8805008e)) (q (w 0x4c07040018f16 0xe82019c2770047 0x662023c2cf0862 0x1b64ab80598026) (w 0x1ce5f18a5b19ad 0x9ba056c12f1c05 0x2b40e040db847e 0x2b40dc89268223)))))))) (q (q (q (q (q (q (q (w 0xc6c0b541358436 0x32e413180e6828b 0x97c0e04135826a 0x4d60568135048a) (w 0x22920a7ccbd0489 0x21bc6cd8b991a02 0x228c06a84110f3e 0x9142cf877d04d6)) (q (w 0x217c088817b1976 0x169445088810b56 0x259a056c135015a 0x2ac057868309d6) (w 0x4460568e09015a 0x2b408881791a6d 0x30641cc854c815b 0x227c227879c8223))) (q (q (w 0x48609084e6826b 0x2f220b1c0130035 0x35620b2c50502fe 0x4c090416b8052) (w 0x6e6009838c82db 0xf944d541f993fe 0x92e0f883c28437 0x20da12dcc0700f5)) (q (w 0x97615882b509c2 0x452148c51906c9 0x5444904115865e 0x75c391429f84aa) (w 0x18e167806283af 0xb2e22c84610675 0x21b2063c461018d 0x1f9a166c8710b06)))) (q (q (q (w 0x1f943f787ed1b4e 0x7241a542db8fe6 0x4c14e83a085bb 0x156c1cc82cc85cf) (w 0xbc61428742859b 0xbe60a489e70c55 0x3ca17ec0a705c5 0xc160df89af1a0a)) (q (w 0x359a185cb8d01cd 0xb41b482c90626 0x1fd4122841102a6 0x98458e859f025a) (w 0xa643ef828d051e 0x3054355412d8182 0x305401a4153928a 0xa643ef8181018e))) (q (q (w 0x1fac2f48533128a 0x1afc59c830e8623 0xc440f1855d0e0e 0x4b40a987ef08ee) (w 0x26b44e887e50732 0x34406687e7171a 0x1d9c3f980c101aa 0x1fac2f48533128a)) (q (w 0xa643ef85a90fda 0x325c20882da825b 0x2e343f285730fea 0x39c488809f0b3e) (w 0x1d9c13581e303fe 0x4b414c87df0b52 0x1f7c12f8d7883ff 0x368c5c6425f8532))))) (q (q (q (q (w 0x7fc12f826f01ce 0x17a42998945025a 0xa643ef87eb0fc6 0x144c1fa412d8b4a) (w 0x167c68e87e50fea 0x113c2f487ed0b56 0x1e242d287f30fee 0x1f7406080d50fce)) (q (w 0x1f742d482990fbe 0x260459c82e083ff 0xe6404f8c170d5a 0x1fac2f48533128a) (w 0x1f9c3c48d1d089e 0xa643ef854f16fa 0x2e3405987e50fee 0x39c3ee84c70fba))) (q (q (w 0x1f743f1812d03fe 0x782096c29d0536 0x20ffc26714e6 0x35a212fc12d0536) (w 0x358c36182db99f6 0xc46211836b0166 0x2a8c09885ab056d 0xa6459788231426)) (q (w 0x15142e18420864f 0xc9c2d580ad1546 0xb041a987271ca2 0x88c695833b1262) (w 0x39c0608ad31a06 0xdac2e584230622 0xc9e26f83690626 0x5342cf8ac703c1)))) (q (q (q (w 0x6fc0b782651ade 0x4bc2bc81c106a6 0x25d44348d2b0676 0x39c569836901aa) (w 0x284c6bf8818867b 0xa640738ad3067a 0x1b0c6e882da867b 0xc9c19e80b31ac6)) (q (w 0xb6e1b585cb09be 0xcf44368dd11ac5 0x23ec0978974864f 0x2dfc6b1881901ce) (w 0xc9e14c83271192 0x2f5a19fcdd311f5 0xd3e15b82ef057a 0xcfc59785ab0b52))) (q (q (w 0x23241948d6301ce 0x108c1b4836b0b96 0x36640e8807e86a3 0x5c33e862500ff) (w 0x1dec1118c6d0d82 0x25dc07380c1019a 0x21ec3e488370622 0x17a414c83511042)) (q (w 0xda418982850b96 0xcfa188c2db064e 0x1d5c3a588c91ac6 0xb6e14c82db0622) (w 0x2cc6b184bf192d 0x17443df830e8623 0x281c2b583990626 0x2042d583d9013a)))))) (q (q (q (q (q (w 0x206406c8b2f011a 0x38042d48a39172a 0x20742d28945104a 0xcfc060847108de) (w 0x17a414c831101ce 0x3661c3837f0b96 0x31b406785ab1ab1 0x35ba1a8cd6301ce)) (q (w 0x5bc13281e1029a 0x4bc0e081bf1426 0xd421accd6301ce 0x208a1a8c3590b52) (w 0xc8e3a588210646 0x18c453b823d03fd 0x25dc18280d102f2 0xd44007832303ff))) (q (q (w 0xb6c1b7838701b2 0xa14096825f0532 0x7fe00781fe81b3 0x256404e82c90939) (w 0x24441b68441013e 0x34c198891f0de6 0x208c6df81d51572 0xe1c0ff874b1042)) (q (w 0x97c096829906de 0x2a8c0ff42db8892 0x2cc4cb8819056e 0xdac19e8da31ba2) (w 0x97c14c800905b6 0xcf216dc449025a 0xb6c6b18351070e 0x2e5216dc12d04be)))) (q (q (q (w 0xdfc1c38dbf0e66 0x137c1888327067e 0xa6406c844f05b6 0x3662e5812d04be) (w 0x265c1c38c0d170d 0xc443c6817903fe 0x172c14c80b31ac6 0x7fe096825f01b2)) (q (w 0xe1c5a5859f0df5 0x1a141a88d2b0af2 0x25dc19f80d5019a 0x3640ff80e70f1a) (w 0x4b412f82990b96 0x2a8c2cf842081b3 0x2d2c19d8d030582 0xcfc06a83511a56))) (q (q (w 0x2c520ffc0e70b56 0x375c54481e1018a 0x330c1758459087e 0x2cbc2d581bf1426) (w 0x1694073800b025e 0x28042b583d8818b 0x23041c3894508e2 0xb2435d836b0afa)) (q (w 0xe641898991061e 0x167c04e8a07102e 0x23404088190b56 0x16a40628c6d154e) (w 0x207441485a5104a 0x3042f4829903fe 0x16ac177408181ce 0x1341b688b7132e))))) (q (q (q (q (w 0x39c0408009009e 0x1340598524809b 0x3440bc8e44809b 0x97c06c804c809f) (w 0x24671404d825a 0x2362a081e08103 0xa9422484fb00b5 0x10445cc88530bc2)) (q (w 0x1dbc10e847710a2 0xe646cd88490b3e 0x98c4278d6f0b52 0x7042d2815904ca) (w 0x210c6368791025e 0x211c06080d5019a 0xcfc42585ab1082 0x4b412f8299102a))) (q (q (w 0x20544bb80e7009a 0x1eda02dc299009a 0x16c05780ab009e 0x4b412f804d102a) (w 0x23d41b6404d8532 0x16e0858cc0809f 0x39a062c0d51c49 0x34470740d99a32)) (q (w 0x7fe0bb8b1e825b 0xfa212fc2c10d3d 0xafc5f042db96ee 0x14e2f98052857f) (w 0x3002175c2a111f9 0x3c71b4305860e 0xc8e14c872a860f 0x2b1a193c5f708f5)))) (q (q (q (w 0x25ac686433d998a 0xd664ed804c86a3 0x17321adc1090bb1 0xa6401943638586) (w 0xd9665f804c8067 0x14da1b8c5f91751 0xa74153437f81a2 0xe2615983928707)) (q (w 0xd7a0b2c00f02c9 0x4c154435f853a 0xe462fa83f08553 0x259a016c3010059) (w 0x6c44d540d781ae 0x27fc166899a8603 0x27142a242cd81f6 0x1c3428c80870a92))) (q (q (w 0xa144144393974a 0x75a1cfc99d0f1a 0xb3c0fa41d783b2 0xeb61728c4c874b) (w 0x3ca1dac3871b45 0xef647d80cd0056 0x17e27781b700bd 0x21320dbcd911151)) (q (w 0x22cc61543c3949e 0x29c3bc43c5879e 0xf3e1d282ff100e 0xd821e8caa901c1) (w 0x364c15143d5813e 0xf5e00985908547 0xe6a1ecc0130751 0x11dc359439b8026))))))) (q (q (q (q (q (q (w 0x33140f043df859e 0x80a1f0c109021a 0x2dc41ad43e38822 0x198406e435b8a2e) (w 0x1a3a06ec37b0036 0xf9615d82bd0b26 0x337a153c013054d 0xf9e14785e3033e)) (q (w 0x21bc44c83c11121 0x14e21f4c85f1142 0x27244db83e90396 0xd414e81990752) (w 0x31c00989ed0b52 0x9a40f181a509f6 0x148c5f883e5033e 0x11cc1b7828f0bc6))) (q (q (w 0x42c591859f0df2 0x22d201ac5ab07ce 0x27244db83e916c2 0x4c2d581990752) (w 0x78c681835d009a 0x13ec0cf826904da 0xd42d48459051e 0xf96147810b19a2)) (q (w 0xf941f3c59f1919 0xa3c0858cd087cb 0x2a433e88fe87e3 0x1f9a1fac01306f6) (w 0x1fb43f787e50976 0xfd414e8d1d1922 0x1f8a1fbc5ab044a 0xfdc42888491822)))) (q (q (q (w 0x1fc414e859087ef 0xfdc42f88a110de 0x167c2d5823f0376 0x30413484490026) (w 0x13ec0d2819f04da 0xd422c828f07e2 0xd62d483e507ce 0xa3c01a859f1a4d)) (q (w 0x167c3ae40358b4a 0xb8449887271452 0xc6c2d2875b0732 0x113c67c85ab0e9e) (w 0x107c355419f850a 0xd2427041bb883a 0xb04148423f8682 0x208423b881e851f))) (q (q (w 0xd0656980e68523 0x95612a829f03b5 0xa7e28b8b0d1749 0xab21a4c3871559) (w 0x33b43aa827103aa 0x19ec0098ad10ad6 0x19c21f2c52d0e3e 0xa6440f8977195e)) (q (w 0x56470b854487cf 0x57c0e080390612 0x224416484b31a46 0x19441f28d670b7a) (w 0x1afc44987790026 0x1aec46086bd14da 0x266c07380c1061e 0x16ac42d812f0b4a))))) (q (q (q (q (w 0x134062886b0636 0x1fb41f3833f111e 0xa6440f8035053a 0x167c44a430999e6) (w 0x1fa184ccf30612 0x225a03fc44f050a 0x19f4312807f0612 0x30418d830f0d82)) (q (w 0x39c435899b111e 0x5c06285a5067e 0x21dc3aa879b07ce 0x13400987c5106a) (w 0x1fb43bc85ab10b6 0x33cc14c881f053a 0xc261c38a0c80ff 0xf9644b82850f35))) (q (q (w 0x13641f3c2df119d 0x342768cb687e3 0x314c19d81ff0806 0x2415d82df070a) (w 0x169451c80c51a92 0xfc42d481550926 0x13520aac5a902aa 0x215a0ffc59f07ce)) (q (w 0x122443388831afa 0x1d400342df891e 0x10aa1c2c20f00eb 0x167c69584db02a2) (w 0x31400485a903fe 0x1d74110875e82a3 0x7fa110c75b0ea2 0x21921f3c5a916be)))) (q (q (q (w 0xb763a7879305ba 0x17ac43a834b0f29 0x21c40db822287e3 0x27fc11081c907e2) (w 0xb741d0838d0d7e 0x99452284f90626 0x3140098e250182 0x2a42d285a91472)) (q (w 0x78c1ae804d1b86 0xac01481b7848a 0x7fc2cf815107ce 0x6a0a8c1550b52) (w 0xd74009804d155a 0x6fc0b78e3082ab 0x554054812f0382 0xe320aac35d009a))) (q (q (w 0x99471241ff859a 0x370c6268029048a 0x314004812f0382 0x23fc1f4422182aa) (w 0x27fc1bd867d0152 0x1342d48221071a 0x3141ae85a50026 0x9a40ac83ec859b)) (q (w 0xb7600982450226 0xf9e00480291899 0x78c1f38de50489 0x5540628009059a) (w 0x38613880e0859b 0x4c55480a905ba 0x389216ec35d009a 0x3042f5426184c2)))))) (q (q (q (q (q (w 0xf9e27c826d0626 0x224c4508ca9114d 0x217c654886287d3 0x315c1f483e710b6) (w 0x389413284f309f6 0x2aa40548a3904c2 0x8437983a10d7e 0x13400985a90442)) (q (w 0x167c062835d0b4a 0x2bc16e4261859a 0x5560aa822104c2 0xe1c0aa42218612) (w 0x167c0a381b684c3 0xd4c45e81db0676 0xda42a58545034a 0x314004822104c2))) (q (q (w 0x38f20a3c15502a2 0x370c54585a9070e 0x47a0a8c155028e 0x5441c383e10702) (w 0x6fc0e08a8b0b52 0x51c6e180c5025e 0x8220a3c59f02aa 0x30ba0a8c2450b4a)) (q (w 0x2407e41558012 0x6960838ac481fb 0x6de05580af0d09 0x1c546cb85a70f35) (w 0x1e4c2b685f50042 0x1e8c1ab87610822 0x46410d82288413 0xdec33084b500d2)))) (q (q (q (w 0x7543ab40698bea 0x86e14e84c68233 0x16a4110c00111a5 0x28cc60f42298536) (w 0x15840e882ac84c3 0x18944e4819f05b2 0x63c36086bb0cfa 0x17a41ee82e106aa)) (q (w 0x11dc142844f0536 0x19fc1cc804d0636 0x195467885a50d12 0x1f4c6438b6901d2) (w 0x1341ae84230ce2 0x67e05780ab0452 0x3445b9852704dd 0x6da166c0af02f2))) (q (q (w 0x67e2e582cd033e 0x19fc5c0859f0d0d 0x30406689250b4a 0xa140cf85ab01ce) (w 0x2c4c1cc889a836f 0x24c44b28d170526 0x70c15686730cea 0x1342f4859f037e)) (q (w 0xcfc09785a50b56 0x6dc142844f0182 0x67c07385cb033e 0x1042ba8074836f) (w 0x35dc17685570aba 0x1aec53689571392 0xc6c23b830f0d7a 0xcfc3d0879d0732))))) (q (q (q (q (w 0x30409680170b4a 0x1e3c3c982cf01ce 0x25dc0db879b0f0a 0x13414c85ab033e) (w 0xa6c00082290536 0x4b61b78bb080eb 0x1694412856d1901 0x67e14c80751212)) (q (w 0x2744128817153d 0x25642cf85ab0b4a 0x17a40cf85d10e4e 0x2424114881f009a) (w 0xe7c21182991b7e 0xbb203ac5cb00ea 0x18944ab80df0172 0x261414986c10d76))) (q (q (w 0x13ec27b40b98732 0x1fbc4b2817f0ba6 0xbb4189831b0d5a 0x1f94167839904c2) (w 0x17a404f8b67171a 0x24343f68083009a 0x1e2422785cb134e 0x153c51c8075053a)) (q (w 0x20a06fc0e70452 0x37c14e819f8436 0x1d40cf40df80ea 0xb3c05c419f853a) (w 0x3040cf8d7b009a 0x269c227876701be 0x1fb404185cb0f12 0x1d603a8229053a)))) (q (q (q (w 0x3b40788d770f91 0xa14219804a8173 0x19fa06fc8a90f42 0x38945b940ed819a) (w 0xd62078c29b101a 0x27c453877f0822 0x16a444980e70b3e 0xa6c40685ab10c2)) (q (w 0x2034653867e833f 0xa7414d80d10fe6 0xa64412808b04ca 0x366a0dbc19f0117) (w 0x35bc454833f1a02 0x19fc03a80af025e 0x3343f9880d10e2 0xa7414d80d501a2))) (q (q (w 0x14b414c8825110a 0x1ca0cfc1b7033e 0x22a403a887101ae 0x20342d5804d06ba) (w 0xa743f98b9b0536 0x357a039c299104a 0x1cc6d4826f06fe 0x209414d880d110a)) (q (w 0x1ce14e87f30532 0x139406bc44908c5 0xa9418d85e109f6 0x226c0ac8263043a) (w 0x22a419f81c11b36 0x1d46b1812f1ade 0x34406688710cfe 0x203403980c101aa))))))))) (q (q (q (q (q (q (q (q (w 0x221414e829b0fe6 0x1ce14c8825009a 0x1544078408b8116 0x209444281fb03ae) (w 0x228404580730532 0xa6c4064073833e 0xa743f9407380e6 0xdac01b407380e6)) (q (w 0x3c608a86648117 0x1d6c00984150fe5 0x4c0398020822b 0x67e03982ab0ce6) (w 0x6de12a84e91a4d 0x67a0ebc2151a09 0x1d6c45081d50bf2 0x1cc10a81bc833f))) (q (q (w 0x5ec45085f9022a 0x4520fdc115134a 0x8c4406421b935e 0x27c03981e3047a) (w 0x38413342298226 0x86c0e181c10452 0x5e4039837b0cc2 0x3860688013022a)) (q (w 0x34bc13880730095 0x19fc0428013022a 0x75c08a408581c2 0x21603980850026) (w 0x37a070c97d1019 0x104417e41d780e6 0x8a60398b928437 0x8520f7c0bb03dd)))) (q (q (q (w 0x2edc1a8423180e6 0xfbc12889a484ab 0x35ac29d42618026 0x5bc01a805a84cf) (w 0xa4e0ea875a80b7 0xab62fc80730036 0xbbc50380511a55 0x6a40298824859b)) (q (w 0x39a029c11500e6 0x3b6042897701da 0x6a607380c104c1 0x6a404f8c690f41) (w 0x1cc0ac80ed104a 0x45409981130026 0x4540df8115037a 0x4c118811501c2))) (q (q (w 0x221449e84c081c3 0x37603980dc81db 0x56466c811710e1 0x269461d81df09f6) (w 0x374053886101be 0x4543bf804b04e2 0x1cc01086731136 0x67c1c38aeb109e)) (q (w 0x1be206ec8850026 0x17842e182c70b1e 0x152c2a484730a42 0x70c06f827101da) (w 0x1cc442801b0096 0x3760cf801301ba 0x1164652808f0771 0xc0c68985ad080a))))) (q (q (q (q (w 0x152c4da82bf010a 0x12c0e18271134a 0x1cc11280e10036 0xaf415688a115d6) (w 0x52a047c88501ba 0x134445381a70386 0x2bac0478375099a 0x45444282ad1142)) (q (w 0x37415e82bb01c2 0x22c689408f8026 0xaf44908bcd0606 0x22a40f781fa8117) (w 0x6c02982710386 0x4c01086730096 0x6e0478073110a 0x145c045859f0679))) (q (q (w 0x167c182833c8097 0x203407083870a8a 0x101c10140538036 0x26cc4d2408b80e6) (w 0x764114811f0c7a 0x176c1b58303198e 0x11cc552893d08be 0x148c2cf88a70116)) (q (w 0x8433980530a42 0x1cc44283870096 0x203408a801301c2 0xa4c684404b8036) (w 0x84379859f114e 0x384449804b1142 0x6c40680730026 0xe44453405389f6)))) (q (q (q (w 0x224c03988851596 0x1cb2047c40701c2 0x11cc04782c100a6 0x20342cf804b1142) (w 0x26946fb408f8036 0x376039801306f6 0x36a06fc2cd0381 0xdac16680df1a06)) (q (w 0x3746c2814706d2 0x14c04784590b56 0x203407081151472 0x167c13340538036) (w 0x14c1b7875b03aa 0x12c45080210de6 0x203400980e100e6 0x1044288404b8036))) (q (q (w 0x2814039877f00a7 0x6c406859f114e 0x23e442838b127a 0x1bcc55d830104cd) (w 0x23c45080210332 0x28142cf82cf114e 0x2034009807306de 0x224c025884f0036)) (q (w 0x148419e401b81c2 0x2d9468b408f8576 0x213c51c829f1136 0x112435f80e10096) (w 0x67c042845910e2 0xe8400d847301ba 0x1622025c0730026 0x15242a282290b8e)))))) (q (q (q (q (q (w 0x6c4428acb0a42 0x1cc00980210ce6 0x21615688a10096 0x8400d808b114d) (w 0x228402580730026 0x11b4042401b855a 0x6e0eb804b0036 0x1572010c4590889)) (q (w 0x17ec32181ed072e 0x14542f286e90dd6 0x740c981410a62 0x350c1f682f70086) (w 0xe344ff83a911c6 0x7623b8121068a 0x6a021c56d02e5 0x2be4210404b8b46))) (q (q (w 0x37da039c517179a 0x216009837b04ee 0x6a045c5a10035 0x6b412b40db8b32) (w 0x3ea06ec1f118fe 0x37e0f8824b16f6 0x3863be80a71015 0xe643b9841110e5)) (q (w 0xd42076c2e305da 0x110a07dc2bb0a42 0x153c2d6411588b2 0x4863308090823f) (w 0xf520a5c0751051 0x1946d941738026 0xebc00d41938272 0x67e2d2801a8333)))) (q (q (q (w 0x6a0d4c1fd0035 0x4c15541ad8b0e 0x7b62a7820683af 0x16ea0fdc54f0771) (w 0x4c2de41fd8026 0x81e00985b88407 0x6a114c3a70035 0x153c1db42318756)) (q (w 0x9862a783ba8497 0x174a133c0130a69 0x4c2e842938026 0xab6009853a8557) (w 0x1be215fc54f1471 0x4c4fe42cd8a9e 0xb76009836085b3 0x6a17ec01306cd))) (q (q (w 0x97c00d430196e2 0xc165ae801a84bf 0x2f92184c0130a65 0x153c5e843458a9e) (w 0xd4e0098b4086a3 0x1ba1aac54f17f9 0x153c108406f8026 0xd5e2a783d28423)) (q (w 0xa5208dc11b0035 0xfec00d42958026 0xd862a78d2686b3 0x32aa1b3c54f1b05) (w 0x153c14343758a9e 0xdee00985d6850f 0x93a1bfc01307d9 0x153c329424f8026))))) (q (q (q (q (w 0xe2e00984148703 0x2df21c6c54f0831 0x4c0ef43978a9e 0x56e0ad801a83bf) (w 0x146a0f2c01303c9 0x153c02443a18a9e 0xe9e2a78be28093 0xda1d4c54f17e9)) (q (w 0x153c62a40378a9e 0xc8e00983228757 0x11a1c1c0130705 0x4c08b40478026) (w 0x5962a78164822f 0x2f2a102c0130409 0x4c1af43af8a9e 0xede2a78c8886bf))) (q (q (w 0xf4200dc35b0035 0x4c0f5435b8026 0x856009821483d7 0x7fa0dbc54f036d) (w 0xb7a0ffc54f0026 0x153c02d42df8a9e 0x76009801c80b7 0x208a009c01301bd)) (q (w 0x241d640df920a 0xee610a81be875b 0x16ac1ddc0010536 0x28ac5478d7687a3) (w 0x112c3a243d390e6 0x20ac3c88d43089a 0xf5607781b51092 0x7445df85e509c5)))) (q (q (q (w 0x1d44142847703aa 0x3bc1ea879510d6 0xc5c2f243d58322 0x7540e884e709c6) (w 0x210c3a8828508ee 0xf760c8879510d6 0x212418c8745040d 0x88c15983950aa6)) (q (w 0xf541ee81e5036a 0x1afc0d9871507a6 0xf6453688e30196 0x7ea103c19101de) (w 0x3ec5648405079a 0x4644d48dab1132 0x5bc131820710fa 0x77c0b1806b02b2))) (q (q (w 0x169c2ce80c107b6 0x12c0d986730226 0x63c3a240fb83c6 0x8ac0f380fa8233) (w 0x1674058800b049a 0xf44094802b0226 0x414d80590cb6 0x3541d6804b0b56)) (q (w 0x29c404640b18e6e 0x29346788d8506d6 0xf4401581290162 0x1cdc06a80090906) (w 0xd640c4826c811b 0x3340688c6c8163 0x23463640fb811a 0x322046c0fb145e))))))) (q (q (q (q (q (q (w 0x23607d808d1222 0x326004817d1885 0x178c2f085211a69 0x11dc6e740fb821e) (w 0x2124425812987b2 0x36dc271416f809a 0x45e1ec8a6d022e 0x1fdc05480750fcd)) (q (w 0xa640a5881882fb 0x208414a881e8297 0x7ee25a8d42831f 0x1343838b4f153d) (w 0x207c148839b0aae 0x88403542078732 0x9363fc878b04ee 0x8a036c06d182d))) (q (q (w 0x43ee43198386 0xe562b581fc86b3 0xf62003c20f000d 0x21440a43ad91c6) (w 0x9c412a40858f22 0xa6c291821500d6 0x5860e3816084ab 0x9aa0b3c2d302cd)) (q (w 0x59c14a42d380f2 0x11dc08e8d7717fe 0x49411541678542 0x3441ab4125845a) (w 0xf362d480828457 0x3cc03c80cd01b1 0x4099829b0456 0xc6c3db40018b52)))) (q (q (q (w 0x3344ba85eb0d12 0x41dd40798182 0x32a000c3cd0b52 0x296c1d340c38186) (w 0x8ae14287988267 0xe9e06780d30f61 0x211c5b1820510f9 0x21a424a82c30922)) (q (w 0xb5e2cf82d68777 0x21a21e6c29b1009 0x11644aa406d80da 0x10fc235836887a3) (w 0x13f423b84e10626 0x2e541c7888110fa 0x1b7c42382ff07d6 0x1640dc804712ae))) (q (q (w 0x29c03683d10fb6 0xf3416b84070eee 0x167c6dd8031100a 0x43c06d859b0b3a) (w 0xb0c08681090922 0x2224115846680db 0x4243ed844900da 0x1f6a16bc10f021a)) (q (w 0x43c084810d0456 0xaa405b88808457 0x22c6dd88890722 0x19f40878109021a) (w 0xcb205bc06d0122 0x1a641987c100d2 0x1a444083191aa5 0xa4c15580b7081a))))) (q (q (q (q (w 0x6e455d89650456 0x1f6c036888900b2 0x4340458dbb0892 0x67c402810f0212) (w 0xf4444406985ae 0x23440e40b780da 0x43408481db04f2 0x230405b88811aa6)) (q (w 0x36ec1b3846700b2 0x1a442c85a70096 0x4243ed806d1112 0x1a6224810f021a) (w 0x47c63d80011039 0x2de112806d07b6 0xea440e827b0f31 0x13f4272827102b2))) (q (q (w 0x1244108887d0086 0x1b7c112852d0fb6 0x434084810f0372 0x10e16283510626) (w 0x36140ac80131039 0x21a4021834509e6 0xb0c24881ab016e 0x1a44448495058a)) (q (w 0x43c02c89c906ce 0x1b41ed810d0212 0xf46dd404387ea 0x230402188590b4e) (w 0x424087836700b2 0x10e0368889021a 0x22241c884110eed 0x12c6dd803100da)))) (q (q (q (w 0x42411280430116 0xf2021c10f021a 0xd9c6dd80591182 0x10c402819f0b52) (w 0x434084806d1112 0xc4c199403d821e 0xeec167892906a2 0x67c2d48dbb07b2)) (q (w 0xb140868109021e 0x124c2a2836f00d2 0x22041f58847092a 0x2072021c3db007a) (w 0xccc1898b530d22 0x15141b783bb059e 0x354c0e184950926 0x24a4048867d108e))) (q (q (w 0x17c05441db87b2 0x13cc19980650592 0x12441a883450626 0xdbc24a82c50586) (w 0x2da02fc08b108e 0xd9c02f886900ca 0x24a40ed88790116 0x1b402c83d91392)) (q (w 0x43c08681090fb6 0x15143a98d5300d2 0xfac42384950926 0x20141ed803d1102) (w 0x23405440438086 0x4c175881d00bf 0x12442798b6302b2 0x201402584950586)))))) (q (q (q (q (q (w 0x4342d38dbb0b56 0x244325810f0212 0x21a40b3805e8027 0x79c0f88b25103a) (w 0xe6c2ac838f00fa 0x1b7c009887d08ee 0x1640dc8abb1392 0x12c4028dbb06ce)) (q (w 0x10c42c85ab0b4e 0x354c1f581c3108e 0x43c034803d1102 0x121c161810d0212) (w 0x4e03688891066 0x3374062829716e5 0xf3440e886901aa 0x1f6c009829900ea))) (q (q (w 0x4e0868109021e 0xc6c08885b30761 0xb3c6d0839908ee 0x2d8c6dd87bb10fa) (w 0xd740cf85a90b56 0x1244087804d079a 0x1254161810d0212 0x2554224806d1112)) (q (w 0xf600983d110d2 0x125c2ef8271054d 0x4c048867d092a 0x9c40114013807a) (w 0x67c1cb8260807b 0xbfc4ad82028087 0x1a6071882280bf 0xbd2036c261033d)))) (q (q (q (w 0x165c0d285dd03da 0x351401381bf1426 0xe1c07280b51916 0x9844a283c90796) (w 0x2de00980890802 0x8a405a80270771 0x2241ae804d016e 0x58a013c013128a)) (q (w 0x13401380a90692 0x22405a402786ba 0x2d41ff836a816b 0x67a013c027141a) (w 0x11cc1e480b58496 0x2de01380b30112 0x22405b83c70169 0xe7a05ac0270166))) (q (q (w 0xbfc22d8d210086 0x32c1ad8b4f04e2 0x1b41c7835d009a 0x2740218c8680db) (w 0x1b205bc0b30112 0x3514130406d8b3e 0x1b2062c013033e 0x1b60098945070e)) (q (w 0x6fc0b8813105a1 0x8a084c1c316c2 0xcc4130825f073e 0x3141ae804d140e) (w 0x4242d48c6d0086 0x3140368c6d0086 0x25141c380e5016e 0x9c05780b3016a))))) (q (q (q (q (w 0x9e0098089013e 0xb1a021c19306fd 0x4c49e406d8026 0x2ce00983fc8113) (w 0x2b2a05ac01315d5 0x4c00840b78026 0x36009800c8023 0x1a62062c0131745)) (q (w 0x4c1aa41098026 0x43e0098c76821b 0x24da088c0131a25 0x4c65a41318026) (w 0x5c60098d8882cf 0x366a0c9c0131aad 0x4c0ad41db8026 0x8460098ace82b7))) (q (q (w 0xda0b4c01302d1 0x4c4b640378026 0x8ae009825a8453 0xbe2125c0131a95) (w 0x4c0a9425b8026 0x97e00983c482a7 0xa3a0ddc0130375 0x4c6a2427b8026)) (q (w 0xa4e0098392851f 0x37ca154c0131449 0x4c07842ab8026 0x4e00981ee81e3) (w 0x17a0f7c0a7045d 0x15b41cd405f8822 0x22a161c2b3056a 0x1db2162c1ab0002)))) (q (q (q (w 0x20b420982c7814e 0x20c1738b4f0b4e 0xefa041c225058a 0x15743838b4f058e) (w 0x22c15982b503e2 0x20b2041c0831026 0x4a041c0830b4e 0x75c15381c304e2)) (q (w 0xacc15a8a5e858b 0xabc06142d783f2 0x20b4163882d0566 0xb1e16b80c38096) (w 0x361410f82150a95 0xafc163881302f6 0x204a10ac0830186 0x30c15f82d704b2))) (q (q (w 0x129a10ac2150106 0x1f8410fc11d075a 0x20d415a82af042a 0xabc10f42158106) (w 0x104a12cc835056a 0xa6c10a42c78b3a 0xccc09684e0842b 0x2aec4948a6d0942)) (q (w 0xac4157805907b2 0x20c41a829b056a 0x129a096c215106e 0x5b455d81591866) (w 0xad415882af00b2 0x20c41a8215106e 0x87a096c12d009a 0x20d409687e10542)))))))) (q (q (q (q (q (q (w 0x4b615a82af0106 0x36c41a86b31079 0xeb415a82af0116 0xad41578a36842b) (w 0xbd61508214843f 0x11241708b29105d 0x1afc2ae81e30bc2 0x164065856b1392)) (q (w 0xacc15a82b10736 0xb0c41f803d0542 0x20e40e582a1107a 0x166c41a403d825a) (w 0xa8402c8abb043e 0x1f8201ec7e1007a 0xf4096883905ea 0x1f8415082d6807b))) (q (q (w 0x96201ec03d1026 0x1f84150803d0116 0xd7402680c2807b 0x20f411382c68187) (w 0x272435984a70aba 0xabc02c89571576 0x4b441c82b3056a 0x20d4061835d009a)) (q (w 0x72e14c82d68187 0x20e40e582990429 0x9720e5c813025a 0xccc089852f11f6) (w 0x24a453684a1094e 0xabc02c83d91576 0x20d401e82b50562 0x30c415812d1072)))) (q (q (q (w 0x157201ec29b0396 0x20c01e40c383f2 0xf40cf87fa807b 0x11645e681108107) (w 0x16ac3fd412d857a 0xad406141cb807a 0x1fea061c0830566 0x22ba0fcc03d0b52)) (q (w 0x2d3c55d81f50b66 0x20f4065839b00b2 0x20d40e5882d0b3e 0xabc3f0829d03f2) (w 0xf43fd82b3056a 0x9d403541cb8106 0x18d431d862703ee 0x129c457813f0246))) (q (q (w 0xe6c02c820f1576 0x20c415a82af0186 0xacc00280030f66 0x20c0e581ab007a) (w 0x18d431d81f68187 0x157409f81230ae2 0x27fc25388af0aae 0x7d435886ad11c6)) (q (w 0x16ac416876d0822 0xabc41a80c30532 0xacc0028003056a 0x72c0d5803d0ff6) (w 0x1fec2d48083107a 0xf43fd859f007a 0x1605688228007 0x5a201ec21903d9))))) (q (q (q (q (w 0x5ec6e08cb3186a 0x2b614e806a8107 0x1614c80051c09 0x1fe2061c13319ad) (w 0x4ce14d82990b3e 0x12846bb856f0231 0x208414882070976 0x29b447182cf0f5e)) (q (w 0x1341cc83a50d62 0x4660018299103e 0x333a0e5c29f0de1 0x20841488119047e) (w 0x316464f820b0396 0xb3c15f890d06ba 0x29b449484230296 0x207c0268a9f0d62))) (q (q (w 0x1d2a08cc5af0532 0x140a5c4b517d2 0x26dc14d87f90232 0x207c0268a9f0d62) (w 0xa6c3fc8c810532 0xe7c0c541198532 0xc4c1a389231052 0x13414c8333064a)) (q (w 0xfcc1cf418b89be 0x7de08281fd04e2 0x1a8c34e867d1182 0xdcc1bb838883f3) (w 0x13430486950316 0xc14c881b0f5e 0x7da030c04d00c2 0x1ad44ac867d0e2a)))) (q (q (q (w 0x7d41ce80608317 0x70c41381f90316 0x4bc0df8a7b0b3e 0x1fe407383a7002e) (w 0x243414c88190536 0x70402883b680c3 0xa4447184a70226 0x358c1718dcb0d62)) (q (w 0x18404f80ab01ca 0xf6c15f829b0ff2 0x2434026881f059e 0x18614c88190e96) (w 0x12d410188cb17d1 0x3960268299104e 0x1440f874b0b3e 0xa643fc811900c2))) (q (q (w 0xa6440b40618536 0x274030859f0233 0xa6414d87f919a6 0xa6c14c87f9033e) (w 0xa6c14c87f90b52 0xa642d487f880c3 0x49c030418b8536 0x243414d82990ff2)) (q (w 0x464072874a824f 0x62c40f81330b56 0xa6c14c87f9000a 0x140ec8126800b) (w 0x25cc002c061121a 0x1f9c5368d7680c3 0x5d402480e58d62 0x27c72282e302b2)))))) (q (w 0x1406887e5009a 0x1f9a08cc29d0fde 0x11dc08c8061028a 0xa743f282cf0fde) (w 0x34468e8e15009a 0x1fb42d580050536 0x46614e819f0b52 0x93c29d0616)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127006143307822),(1,67),(2,1523775),(3,2373205349243847972272472651284486),(6,98967590600839),(8,98967590600843),(9,1139543212648005808),(10,80273610948624),(13,9335137998013537263730),(14,11327920130544305618217787722030965290764719144994),(16,139102919409818),(17,4161241136),(19,14161666199),(22,8006792242784579420295),(23,12765664863547799822362),(24,14362787926),(25,3959816221),(26,139100771770541),(27,9335137998014678417523),(30,9335043393282626437235),(33,69520835506088766144372778),(34,247610677356250354299502420008),(35,3800425643785434152982),(36,70730241085226080816947315),(37,1761394),(38,639039),(39,13893214406),(41,9335043359741347086361),(43,8389091376),(44,3440702),(45,1139513521807401075),(46,73752592536779443454509202),(47,4464580488033216962582),(48,14698070079),(49,103367400792108542871592982),(51,7890714018136336801458602056736802),(52,1080966169311526959),(53,507964),(54,14228750536),(55,3383355),(57,9335169526511544508630),(58,8389353535),(59,3813882065134531181969828853543102339344777250),(60,7018293141068443015225189143044183),(61,1139547611097399374),(63,126453904359487),(64,1035945575932190859),(65,129205167055002),(66,113262180548670),(67,8707921672962785812686),(68,16980353224),(69,1892466),(70,14429937839),(71,9335169526511208890573),(72,3539006),(77,139104932954325),(78,14362820694),(80,66528037232657),(84,11677450286),(86,491567),(88,6936818041062712983666),(89,9298217479472999424154),(90,16174973137),(91,16711885004),(92,1630431714076123171),(93,1139543212648112304),(97,70730241085243671794761843),(98,9335174027361318961352),(99,139101979762861),(100,1058472368484507787),(101,3506238),(107,13393331551860762992666),(108,103366643630227),(109,2039922),(110,777520040665260331767813251119),(111,131953878499389),(112,1080963973643952151),(113,7583809583),(114,849292759826888742563245047850),(116,80273610948643),(118,103372308143959300899389462),(120,8670987648569691291822),(121,91819019944070),(122,94018043199622),(123,98416089710726),(124,124804368777350),(125,9335137989766931775669),(126,1035930730847658123),(127,138552290164797),(128,95117554827398),(129,99515601338502),(130,21475328048),(132,76473745650166570851860680),(134,9335169523211465982067),(135,120410416431258),(136,132505916866772),(138,139102919475354),(139,569518308771681508285745709098),(140,100616992022591),(141,9003029042994028437618),(143,1117019165787865203),(144,2547774),(145,10846928735012546469894),(146,767611684168092490135369007144),(147,100616992145471),(148,4243237584543737692202),(149,7018293144695921571928420030791706),(150,1139543212648259785),(152,121510733422799),(154,1135035756072116315),(155,1035927981128999046),(156,1035927973007777808),(162,371416772350995155627658633295),(163,963884132261617799),(165,111228038138338988257828922),(167,56826413428427738337034390),(168,56221839838157080735432850),(169,129206845038727),(170,1053944579668435079),(173,6936818041063652671602),(175,132502896582791),(176,3991996744684384869592982791661288652735299618),(177,507952),(178,8670811987839701573747),(179,8670951612624236003466),(180,98967791960232),(181,579425459663930110100766908554),(182,481939041164967978),(183,70730646877534465519370282),(184,842273747646120104),(185,83017289097266),(190,138553096257582),(192,8633923006042299809964),(193,14362001455),(194,1053937981860438154),(195,1053944578930204810),(196,842269349062525062),(198,921139219441970303187357696050),(199,579425458482892557694504747046),(201,74962293209700666021634215),(203,8855473083357954695207),(204,120410953375858),(207,1499250),(208,2312442300355490579888528234397719),(209,2312442301262406305528384630046738),(210,16107610289),(211,8120623152),(212,102816485367922),(214,139104664068210),(216,4161151015),(217,3383358),(218,7343088965789655503642497999257626),(219,76473708761182572010389619),(220,3407934),(221,136904970019023),(229,76473450479738995181469877),(235,21475344432),(237,842274847224881318),(238,16107577518),(239,175933605888062),(242,414381199000584218),(245,50031738830877),(246,819754100241612915),(247,11437373172956054994969),(253,108203325485551235583762470),(255,579425459663488706752232800306),(256,284757342233196325944452268058),(257,206716307046488),(258,32342566113845914806902846),(260,9150148073742861320220),(262,9335174029561348718773),(264,14832853192),(265,15385107008019447037972),(267,1139540460647653546),(269,12618117929805699014681),(272,12214329398),(273,1558296054712582170),(276,98967926169768),(277,9335174030111171772494),(280,120410819158130),(283,842274847426166938),(287,1630361895557537869),(288,8670951612624504545455),(293,824257699667894444),(294,12483739702),(295,21475221521),(298,139104395567159),(299,1414163272303001642),(301,6899915544067912818842),(303,1085495068377948360),(304,981902380672106611),(307,1657386792527921232),(317,1121528814138679501),(323,9187523505329626611827),(324,97318457401512),(325,2515266397298923014271456770277404),(327,129207314800794),(328,8634112156672665083962),(329,76473450479738995181469876),(330,4243233078742872473638),(337,113648177664781276614107190),(338,139104060121269),(339,21475344444),(340,132505379922118),(341,120960776306895),(342,1657386792259289136),(347,1035947225669755014),(348,14794739153262386675778),(351,15436898419),(354,1441290985154633790),(357,1139539363417907338),(358,1117027412326383731),(360,70730646913613845308473515),(361,102816283836478),(364,1693419988063027285),(365,9334903783343110029358),(366,34088551858198),(367,1666451723256750181),(368,1558296054712647754),(369,1540279456911376406),(371,3506223),(373,11142297321521979711530),(374,1540278906820018198),(376,8389107728),(382,391847256133091353),(383,1540279456911474710),(384,139104060350578),(386,1139540462795399282),(387,76473192009125538680750227),(388,14295613486),(389,824254399656312878),(391,1558295504352788506),(392,1058459724167897239),(401,21475319837),(403,1441218405373124625),(405,129207314784410),(409,1504246261309063238),(414,9150670557827942711496),(415,1058448729051619478),(416,114363102052491),(419,1504253408134668358),(420,114912857038895),(421,68723637878813),(422,126941195970631135958482956),(423,623991301078203800547227132038),(425,34760417753075723381891134),(427,6899902034917157068915),(428,12214255662),(431,175938773844015),(432,9335169526508390031475),(433,9335169526511544410281),(434,2332742054721546701964535277076506),(440,508963937866727472),(442,9335169523759611019379),(445,113652751979878864227467316),(448,6937153602761000571161634881069102),(449,21475328047),(450,2373205349243847972272472986828806),(453,385041),(454,846820507706404471567714803734),(458,206724628684888),(461,522480785270915134),(463,16912957501),(464,1139547061341495411),(465,12470512453668838203410),(469,1103481976277581939),(471,6899902032168378056819),(473,13577857542692556046415),(474,132505044082827),(475,8080637785666051260531),(478,8670866033785418506378),(480,111829881547431942942285874),(481,8855473096552094556231),(487,103371643899028217363316815),(491,4243165518152533000218),(492,3473470),(495,886401642377635721902182555727),(497,124528251687765581784137753),(498,138553900974141),(508,846820508149126327687409426454),(542,792726998207676433),(553,1139545411805708496),(572,132506386596049),(576,15705358563),(610,13282196226605859799080),(629,1080966725309087856),(646,102262165159985),(702,14832754886),(703,10884029392041627942946),(715,130307833077937),(755,1504317179809054790),(757,12765664862997775466522),(765,14351864145614343323654),(766,13429788193594314154028),(767,14499438098204019736582),(769,14315123789751604543522),(773,15089887040847405711394),(778,3547451),(782,3547417),(787,14499591230488700059682),(788,11677458456),(791,14499591248083033849922),(793,127005875363889),(799,783706608773414975),(805,3547439),(808,1035945570160394329),(816,3547447),(817,1121528814205796553),(823,932356185352691847),(824,1035908187906162790),(830,3547457),(832,544997684231733295),(833,1080944184179867760),(835,1116972981198831736),(836,1053922586415644778),(857,13208413754460270772294),(863,3514715),(870,3383655),(879,3416427),(888,1139543212648267957),(923,14429667463),(930,2454431560583041301546289728946210),(946,80273610948632),(980,963870386151374982),(987,927821796849270862),(995,109413622153383),(1112,196819561537571),(1120,3449209),(1132,14698070163),(1137,3481959),(1144,2332724719933924086383570313297926),(1149,129205167055014),(1160,14429905050),(1165,132503701938349),(1168,1139543212648366288),(1169,1139543212648317130),(1170,963850593868234838),(1172,3481935),(1173,3514703),(1185,118211393175703),(1191,544999332492329020),(1195,3449175),(1196,3383639),(1204,14315123807345938333762),(1209,14698373270),(1210,102814740168794),(1211,12550586507),(1213,9150283194377475915866),(1215,3383631),(1216,3416411),(1217,2842967),(1218,34760011924706101771681818),(1233,126456320278589),(1237,13208413754460270542886),(1240,9150670557827942449320),(1243,3481969),(1246,3383659),(1249,127007553347719),(1251,11745411121),(1252,3449203),(1257,120960977617083),(1262,131949046661206),(1264,623996742093032377854448730280),(1267,102816753819802),(1268,9335137998015349260457),(1274,8633918497494601515146),(1275,2028448957264014187361744988487686),(1279,3416435),(1282,7651115062),(1283,1035945575932575878),(1286,114363102060679),(1304,1058466323385409671),(1305,1261591),(1306,12282183827),(1314,1139543212648317098),(1318,129205167063215),(1328,170427993702438),(1329,2028466290842674116885172300431366),(1334,3481963),(1335,139104060407989),(1337,12685009069),(1339,11745444009),(1343,80273610948654),(1349,132505044328583),(1350,103366643761299),(1355,131955220676655),(1359,103367400792108542938767439),(1361,132505916866767),(1362,1139543211574493391),(1366,16106528815),(1371,11208441991),(1373,3449191),(1386,129204361674891),(1389,8892384605701469208714),(1393,381132868086438622483239765877504878977034),(1409,569517103203583678677785837703),(1413,1035858154019414040),(1421,8892393607397393498174),(1427,175930249560093),(1428,120409141239986),(1429,7505387856700126030729720984199195),(1431,119859250946183),(1439,1139539913509298381),(1445,16174932170),(1447,3514711),(1455,16174932166),(1471,129207314809039),(1478,824254399454986286),(1479,8892366589103936454790),(1483,76473450479738993033724076),(1486,1139544862318362829),(1497,8633859902864313901102),(1502,1085496717980950733),(1504,13318999609771288756258),(1505,76473192009122789901680778),(1515,9298140916629865365708),(1516,927808049665204302),(1524,1657386792259280913),(1528,1139539913106481325),(1529,1139547609687875765),(1542,1135039612953682121),(1560,14315123789751940145186),(1563,842273196279382070),(1564,8670987648019868237962),(1566,13423288457),(1570,109412029908202684592807978),(1574,1053962173465280650),(1580,9335169526511208620205),(1596,1058470171944542378),(1599,1396179110363324454),(1603,100615448510550),(1605,117659959222411),(1614,119859049332826),(1622,9298244509318241452204),(1625,102816082665626),(1633,837765749569536138),(1642,1761465),(1648,98416626581638),(1654,9335151511563211866284),(1656,71032730812578761746538634),(1661,138553297944777),(1663,175929444196399),(1665,128657693171867),(1668,13577348635934797389872),(1669,15235178663),(1671,1139547610761617589),(1674,1139544862318485692),(1675,12765628834750780792858),(1678,95663484747822),(1679,1116992769119412278),(1680,9150242661980829327447),(1681,891813343278465159),(1684,15637799081),(1685,1053962173465305226),(1687,6936818041062713122950),(1689,12550856851),(1697,13208386729564038815782),(1702,8633913992795529773191),(1708,70730646931632093517660294),(1711,100616790818954),(1712,100616991866926),(1713,100617059229834),(1723,13355924648408021327914),(1731,124806650757288),(1737,1117010367546597430),(1742,103367622207080622914215958),(1743,9298240006267967332527),(1758,9150620988537844391975),(1760,129205167055017),(1762,824239005419749478),(1769,842273747377643670),(1771,132506923524303),(1778,8634058125025498710151),(1781,1053959968669909081),(1782,842273747645841542),(1784,70730646931628243549544618),(1797,626468388938715869480406302854),(1807,76473450479738993235148974),(1810,12282183815),(1822,623996742093032377856596500680),(1826,842273747041992855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2538712 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x112438a83950bc1 0xe044c2826312b2 0x3540be87e702ce 0xd7468e81270182) (w 0x1f9416780050536 0x1342d487ed0b56 0xa740cf859f0fea 0x34740a241278232)) (q (w 0x49c3f780610fce 0x1340cf8119171a 0x1fb42d587e50536 0x91208cc5a9053a) (w 0x46400281c104ca 0x4640028dd301ce 0x34cc0c48e44824f 0x49c05780050232))) (q (q (w 0x80418d86888267 0x321c3388d210482 0x30406880d512ea 0x2bc0cf859f0266) (w 0x16a408c8d33024e 0x466002804d06ba 0x67c031898300f1 0x2bc11c897511f6)) (q (w 0x464026835d013e 0x1a093c00501a2 0x155c00c80410146 0x27246bb82ed0782) (w 0x1af435d8a6d12ae 0x1a2403c839908ee 0xa644ba80e90eca 0x334068829b06ba)))) (q (q (q (w 0xc02682cf000a 0x155c0208384800f 0xa6423b8d770782 0xc1cc804d0536) (w 0x37ac2cf889c8033 0x6203cc11919aa 0x1af435d8a6d1392 0xc6c1b285eb01d6)) (q (w 0x661cc804d059e 0xbcc1748c3d1a45 0x2614100844b14c6 0x1dec3ce80790146) (w 0x335400c887b0f92 0x1c00b82cf0182 0x34424c82bf19e2 0x1341ae800501aa))) (q (q (w 0x2b8c3ab40198232 0xc743bd879d00f2 0xc3c16f83150636 0x29b44c089ff0172) (w 0x1ad435886ad0c3a 0x33541cc801900c6 0x126415f8cf10182 0xd7400280d501a2)) (q (w 0x660018119009a 0xd1c11f85070699 0x18bc3138055063e 0xbec09186350bfe) (w 0x50c04b80990126 0x2fc05e84a70942 0x187449488e314da 0xfe435a86b112ae))))) (q (q (q (q (w 0xb3c24c829d0536 0x1560018477009a 0x3543b984111939 0x4bc4e34079800a) (w 0xccc18b87448127 0x2304495820305b2 0x13ec27186e10dca 0x167c152815910e6)) (q (w 0x1340b8800d029e 0x1423b87bd0232 0x41c0ed40978006 0xa0443a8035012e) (w 0x414138827d050a 0x1409781190126 0xb643a2409790da 0x138c37088c10406))) (q (q (w 0xa940ac887309f6 0x21d40ed81c10b3e 0x41413e82850502 0x25c3a8809306e6) (w 0x140978119009a 0xc43684770f7a 0xc7c02084e68127 0x4fc09186350bfe)) (q (w 0x1b344de84a70942 0x15405180930ce6 0x1dcc436847700f2 0x643de88670f2a) (w 0xafc6788007002e 0x34414e829b06ba 0xb3c24c800501aa 0x67c0018127009a)))) (q (q (q (w 0xbcc2cf810c800f 0x1d1c57180a314c6 0xc7435a83090c3a 0x80454f844d0896) (w 0x1fa402682cf130a 0x18a400b829d0f4e 0x10446b040198006 0x2eca020c629053a)) (q (w 0x67c02082010032 0x18fc0be87e70f12 0x30414e804d000e 0x1406680d501a2) (w 0x2bc2d4807e800f 0x3340688dc48033 0x1e0038019000a 0x5642f080d71aed))) (q (q (w 0x76c0e0828d043a 0x216c23b8005009a 0x16a40cf886510ba 0x21540978075067e) (w 0x1c3f28925190e 0x30406880d5019a 0x46466a8005053a 0x39a00cce25000f)) (q (w 0x6241374041800e 0x1402080ab046a 0xa743f28019000e 0x1200cc11919aa) (w 0x76c003811913ce 0x392020c119000a 0x67c030838108ee 0x1fb400c804d06ba)))))) (q (q (q (q (q (w 0x10442d4823b053a 0x46431481590032 0xa74002817f0fde 0x91c00840198082) (w 0x5d400c87f50492 0x10408c8005053a 0x104003829d0616 0x4640028007046e)) (q (w 0x6613780048023 0x46400882391ba5 0xb6c1354041800a 0x5240038005053a) (w 0x10408c80110466 0x2ca40ce825a809b 0x10400c804d02fa 0x46400380110466))) (q (q (w 0xa6c1108005053a 0xfc1a389f6800b 0x102453182e1061e 0x1e0018399081a) (w 0x32a008c0050241 0x140484019800a 0x10600281b2807f 0x1aa026c1cb0525)) (q (w 0xb7202ac00501be 0x140354061800a 0x1d600282fc80d7 0x1e60028aad02c5) (w 0x1e7a03fc00507ad 0x140d986730646 0x1408e81ee8123 0x208c06682d28127)))) (q (q (q (w 0x217a04bc0050122 0xb7405480e1011a 0x78c6f6880b00f2 0x208c007800b012e) (w 0x1aa048c0050122 0x140eb409784e2 0x2ae002822c8133 0xa9a05cc005045d)) (q (w 0x141a540bd800a 0x32e002894e817f 0x16206bc005164d 0x140dc4059800a) (w 0x39600283d881bf 0xae2074c0051635 0xc4b441058006 0x466001862e821b))) (q (q (w 0x17fa090c0030bf5 0x141a941278006 0x2a600280a88267 0xe6a09fc0050529) (w 0xc03b4143800a 0x8e002802280ef 0x6c2033c00300cd 0x141b84145800a)) (q (w 0x53e00281de8293 0x10f20b3c00503c9 0x140b14171800a 0x5d6002832682c7) (w 0x5b2023c005008d 0x14102416d800a 0x38e00280e282fb 0x8220c5c00503fd))))) (q (q (q (q (w 0x14029419d800a 0xc002801c80a7 0x7600281728007 0x10a0b9c00507c5) (w 0x140424043800a 0x4a60028128810b 0x63a08bc005022d 0x14092418f800a)) (q (w 0x1a60028068824b 0x2e2002c0050589 0x2a40cb803f0cc2 0x10433941b19016) (w 0x6e613880bc8367 0x43a0ebc3bd0105 0x432087c0d30662 0x238c072410d8242))) (q (q (w 0x2d3c00c41db9a86 0x5340b441df85fe 0x6fa0a6c1bf02a2 0x24661814d034a) (w 0x546005812f11f6 0x21e1c38541010d 0xaf45eb830d0059 0x16a415f80870576)) (q (w 0x4bc0a8819f037e 0xb401c8b02805b 0x24661814d020e 0x23ec00585ab0b52) (w 0x13b419e402d825e 0xb401ccb4b1516 0x167c0df82bf010e 0x7040a8819f0b52)))) (q (q (q (w 0x21c01c81cb025e 0x330c0a681bf0382 0x167c2d482bf0012 0x23ec0058151033e) (w 0x1164378402d825e 0xe41cf80228073 0x2c0a68151005a 0x70c00488fb1986)) (q (w 0x58a016c12f037e 0x2bc01640398386 0x2540f48212805b 0x46431382730af6) (w 0x21e0918635024e 0x2a2001c0030251 0x6743cf4095949a 0x6fc05441078f4a))) (q (q (w 0x48e6e080a88233 0x2a2093ccb30151 0x20c054414d829e 0x11e05380468107) (w 0x4920a2c145027d 0x6f405441258afe 0x5461cf806a829f 0x2a20b4c1d502c5)) (q (w 0x45c0b7419d8c66 0x138c2fe816c822f 0x1bbc388818d04a6 0x272413982750c16) (w 0x4f40ed416d80b2 0x1ac0b1816d0282 0x114270414188ee 0x350c27d84bd0252))))))) (q (q (q (q (q (q (w 0x206c0df81130326 0x92c10581ab1042 0x8fc27f8266808b 0x5b60e080a88253) (w 0xdea00dc3630035 0xcf20b7c60b0e22 0x63628b89210606 0x38f20aac1550151)) (q (w 0x4420c9c387181a 0x18c43941a58602 0x66c00941bd912a 0x4e70f8a45172e) (w 0x6920cdcbd910a1 0x1ce22c851700e6 0xeda0d2c2310885 0x34e00780d3066a))) (q (q (w 0x31e451880cf01e9 0xdaa059c10f0166 0x2a20c6c387031a 0x4bc054417b82f6) (w 0x6fe0ec80a8825f 0x2a20c2c1ab0309 0x6ac0ee417982f2 0x72e53980a88383)) (q (w 0x2a20eccad50151 0xd5c05441db94ee 0x7960d58bc283bb 0x2a20f4cc590151) (w 0x23ec05441ef99e2 0x7de69780a883eb 0x2a20fccd630151 0x34a405441fd8cde)))) (q (q (q (w 0x8066a680a883ff 0x382a078c1ab01e1 0x6ac00942038356 0x56e0ad80a88027) (w 0xa22102c1ab13e9 0x6ac02442078356 0x8260d583068093 0x2a20c0c1ab0301)) (q (w 0xc44054415f82be 0x75e0eb80a88417 0x2a20dbc1ab036d 0x3f4054420f9be2) (w 0x84e6cf80a881fb 0x2a202dc05b0151 0x246c05441898312 0x2c605880a8842b))) (q (q (w 0x2a2064c0c90151 0x6ac0d8408d811a 0xb601680a88357 0x30e2022c0450151) (w 0x70c0b840a982b2 0x44c0e1811882e3 0x31fc10cc1630363 0x5ba10ec03f0cc2)) (q (w 0x1c540e981cf04e6 0x5be02081a700d6 0x5220e7c2710045 0x143441141d386f2) (w 0x1040d38673000a 0x1e7c0ea8742843f 0x19cc10f81a70646 0x10433980050082))))) (q (q (q (q (w 0x7540e9400582a2 0x208c40a874b096a 0xc8c3d141d3903e 0x8860208673043f) (w 0x1d72002c005104e 0x14340b1422783aa 0x123c2448558845b 0x65e0cb8c7e845f)) (q (w 0x874116c22d1045 0x8ce00280db0463 0x89403480e3032d 0x36c119803f0cc2) (w 0x2cfc1154197800a 0x47463f423386ba 0x8d601f8661112e 0x2e3c278854103f9))) (q (q (w 0x2ce19780b316fe 0x198430a827901b9 0x15e11a803f00ae 0x65c15f823302a1) (w 0x37600280db000a 0x8a4138858d1a29 0x56405d8257037e 0x2ef428b8a45018a)) (q (w 0xc4c2f386628177 0x2ef428b8923018a 0x2ee05d804c837f 0xb3c0a881bf0099) (w 0x207c40a859d0062 0xafc06e8197044a 0x6fe00280191256 0x6fc0f880bb02a1)))) (q (q (q (w 0x374002803f0c2a 0x15a05dc197057e 0x6fc15f81970026 0x4e00280db0176) (w 0x49202bc0cf051d 0x9d4139813d01d6 0x1984035816318fe 0x1644e4822f007e)) (q (w 0xcbc1db40bb83e2 0x3761cf80bc819f 0x12075c387036d 0x2ea002c0130b36) (w 0x2fa43a040138932 0x1a603482308177 0x2b413b80e30f3d 0x36c034c0690462))) (q (q (w 0x209c28681a6815b 0x5ba092c823015a 0x268c3cb8785096a 0x1ac191822100aa) (w 0x49404580410ce6 0x54405680690b96 0xec0c3814e80ab 0x180c3b580a50242)) (q (w 0x7cc0f3874b03a2 0x4640898a610172 0x1ac33081c30322 0x15412a803f034e) (w 0x209c002881b0f5e 0x29840d881a68077 0x1f540a0889480d3 0x172c2968069113a)))))) (q (q (q (q (q (w 0x37c36f803f0cc2 0x7c402c89c9045e 0x4c02a80050076 0x165c18240138076) (w 0x83c3e3836b0552 0xb440a781db02da 0x22c12a8005044a 0x1daa01dc0550096)) (q (w 0x207c40a82cf0436 0x2d3c0258031104e 0x4c045803b0032 0x86c3b04069844a) (w 0xc8c04289a3059e 0x19cc0258031017a 0xec00c8b4f0082 0x1a411280130116))) (q (q (w 0x1043398069043e 0x1d2c19187428027 0xee02086730716 0x79c14540138026) (w 0x4dc530813b00d3 0x64408c82010226 0x89403581630386 0x1ebc12a85cb000a)) (q (w 0xfc33080551036 0xbdc5e084c4814b 0x4dc0c78d430276 0x70c08c82010226) (w 0x1ac0b1828104fa 0x1ebc2d782550a5a 0x2aec40f88211036 0x4c00280db00b2)))) (q (q (q (w 0x1a2056c22500aa 0x58c5308191038e 0x1a601f866100d6 0x4860ae81c505d5) (w 0x58c034827d02c1 0x154296829100d6 0x206c3d785af0b96 0x48402c8abb023a)) (q (w 0x207c009803f0c96 0x292002c0051042 0x874002c005015a 0x93c08e875480ab) (w 0x1043398c7f00aa 0x36c002803f0cc2 0x16009859b0026 0x4e15d825f1739))) (q (q (w 0x104339800501b9 0x9fc0e381a0800b 0x2f40b18a610172 0xfc33080410ce6) (w 0x1a6002835880ab 0x6435f8b2b0bd5 0x37c36f80591392 0x236453f40a58732)) (q (w 0x932056c10f03f2 0xc8c3ca40dd800a 0x27450383130bd6 0x6433e86bf0b56) (w 0x30401680ad007e 0x374105822d01ce 0x1a2090c0dd033e 0x90c0b641258b56))))) (q (q (q (q (w 0x20402880e7026f 0x2b40928a071ab2 0x206090806902aa 0x204090c5a901b9) (w 0xd02092c18d0103 0x23c19d83b5026e 0x55405683871696 0x23e0348081024a)) (q (w 0xd3a056c0b30101 0x2d2c1b583290b56 0x2040568387005a 0x64c04782bf00d2) (w 0x1a42cf8081011e 0x1a42d48069033e 0x23e1648b5e8103 0x3c4087805701f1))) (q (q (w 0x1e404040578102 0x2ce01987a2815b 0xadc15e8cfb0221 0xdac07585ab05de) (w 0x20402b8387033e 0x1a1a02bc0dd015a 0xd02078c97b146a 0x2a9416580ed013e)) (q (w 0x16ac04e82b71546 0x2d2c1b5819f0592 0x2d3c05683870326 0x15e06e80570032) (w 0x2bc0738dd7165d 0x3e6056805701ba 0x114a092c3870159 0x9c42f080fb059a)))) (q (q (q (w 0xda419e8d03017a 0x39c545819f024a 0x19cc02b80ad015e 0x64c06e80f90082) (w 0x15e09080ad01f2 0x2b61ae827b0455 0x8c057c1c90e91 0x143fc878b04ee)) (q (w 0x15c2cf808101f3 0x15c0e9882680af 0x2144029876e8103 0x12d402980ba81f7) (w 0x2ce11380b28177 0x2ee22c80bb01f5 0x1bc3398323020d 0x2ec029877881f7))) (q (q (w 0x27405980fb08b2 0x16ac040806f0de6 0x372037c05701ba 0x52c40f40818b56) (w 0x2ee02b8827102a 0x1c0ec80710029 0x4cc4d5801f0226 0x1d343a882cf00c6)) (q (w 0x24a4016816303aa 0x22c400c86bf169e 0x1e07288e3096a 0xdf419082d5010d) (w 0x2943598129032a 0x7ec6848023055a 0x210c0ea817508ee 0x15c002874d1096)))))))) (q (q (q (q (q (q (q (w 0x19f453689b701be 0x238c25a88b1007e 0xf7c1d9400581ca 0x15c25a8007000a) (w 0x2cc07288e3136e 0x140b48754800b 0x1607289b70176 0x1e421819b0719)) (q (w 0xb3c0de865107f1 0x12003c0ed000e 0x2724040809d05be 0x1606e806f00b2) (w 0x244069802d0d05 0x18e01c8118803f 0x7c44c8219027d 0x3742d5809d0786))) (q (q (w 0x7e002889100ae 0x27409984110ef9 0x228c00f886f0b56 0x374002884d1122) (w 0x167c06e400580ae 0x167c0344005800a 0x374002819e803f 0x15c54b80e3000b)) (q (w 0x8a002c121000a 0xc8c3b04023833a 0x16ac04e80530ed6 0x10433980dd08b2) (w 0x34c078406982a2 0x2272016c423005a 0x274167802d028a 0xcc01185ab112a)))) (q (q (q (w 0x1e8c13b805710a2 0x194034882701ba 0x15c03488510eba 0x15c02681508047) (w 0xb60028023057e 0x58c0e181cd0089 0x143a5881f0522 0x1160728a6d11c6)) (q (w 0x4ca032c0570109 0x268c3b087950822 0x104339806b0646 0x1142d5809d00ca) (w 0x374002802d03d2 0x3742d481510046 0xcc0ac8170800b 0x214441387a303d6))) (q (q (w 0x1d74011887300ae 0x7c002c03b000a 0x167c002401f81f2 0x67c06e4005803e) (w 0x7e1288005800a 0x33b2011c0830009 0x6a4002402d8756 0xee14680048067)) (q (w 0x12022c1770009 0x5ec002405782fe 0x1a606a800480cb 0x12037c0d10009) (w 0x9a40024071819a 0x20e13680048103 0x12042c26b0009 0x5e4002408784de))))) (q (q (q (q (w 0x27613180048123 0x12052c9e70009 0x2fcc00240b397e2 0x33661b80048177) (w 0x12068c9730009 0x77400240d3951a 0x3760f2800481ab 0x12078c1ef0009)) (q (w 0x49c00240f983ea 0x486687800481f7 0x12092c1f70009 0x25dc00241278406) (w 0x4ce0ad80048253 0x1209bc4eb0009 0x274c002413b840a 0x5067228004827b))) (q (q (w 0x120a2c2090009 0x604002414b842e 0x25604a800482a3 0x12091c1230009) (w 0x31c002415582ca 0x36606c8004818f 0x120adc3af0009 0xd4002415d9652)) (q (w 0x5860eb8004806b 0x1207ec0fd0009 0x51c00241658426 0x16e02d8004828f) (w 0x120b7c1890009 0x2c40024171842a 0x23604680048163 0x12000c0010009)))) (q (q (q (w 0x7c0d140059bda 0x7e00f805482eb 0x46202ac1c30131 0x31143fe40999bca) (w 0x2020bbc8071002 0x2782016c0d3005a 0x212069ccad03fe 0x23408f417983c6)) (q (w 0x5fe04f80d082f7 0x39c011816b1899 0x21b2011c08d01fa 0x112427d807f022e) (w 0x357a08bc0bb0242 0x11540d240918122 0x2160dc80848243 0xb20b5c1771011))) (q (q (w 0x5640a6402d812e 0x5de1388178829b 0x2dc2e185c10025 0x2160f180848027) (w 0x1d02003ca33000d 0x38405387810142 0xc407082a30143 0x57205bc0410e2a)) (q (w 0x5fc05581e30372 0xd6401f867d0cc2 0x594685808082bb 0xe1c0f080b30396) (w 0x48c04a836b0afa 0x256032816101f2 0x29fc04a80390131 0x57407e802300e2)))))) (q (q (q (q (q (w 0x342c0e78080812b 0x3c40a781c301f2 0x2540ae80650192 0x266151880a80cb) (w 0x2dc04c80850155 0x10433e86610e2a 0x4ca042c08d007e 0x21404b80b102be)) (q (w 0x11c338408582f6 0x462023c7651a42 0x28405c811300aa 0xfc330867d0062) (w 0x23402087150132 0x11e02387b680ab 0x34c0d6811b0bc1 0x3401981630386))) (q (q (w 0x1ac138804702be 0x1bc240808d0062 0x1541ac817100e2 0x5ec04a8065010a) (w 0xa5c05282868067 0xdac5068303024a 0x4f408a81310422 0x39c06d802701f6)) (q (w 0x30a011c0330046 0xcc06d808d01aa 0x72013c0650046 0x5ac073806b02ee) (w 0x394536815b02b2 0x760328023004e 0x74011c09701b1 0x1aa00ec03301b6)))) (q (q (q (w 0xe640a1402781fe 0x2124421884b08ee 0x21bc0b48750808f 0x103c205810c80ab) (w 0xf3c1a1831d0ef6 0xe6403f85eb036a 0x3bc0f9804700aa 0x33b400b856b0316)) (q (w 0x1c40ac809d02de 0x4ac0728a6d169e 0xb7c06080190d7e 0x25403480591392) (w 0x234018801d00ca 0x19402d802d00b6 0x17ac18d8134805b 0x35c3ca404780fe))) (q (q (w 0x9c023805590ea 0xfc33e80190d7e 0x340a68116804f 0x16c0168a7f02be) (w 0x1bc0608031004e 0x25401f867d00e2 0xcc032801d00d2 0x7601980db011a)) (q (w 0x23c2013c12f01e5 0x59c17988410f72 0x1124044802f0446 0x72016c0190d7e) (w 0xce043802f8122 0x14094823d02d9 0x74712802f0066 0x1c40138062805f))))) (q (q (q (q (w 0x7600e802f00de 0x291428b814b1b0d 0x74000808a804f 0x760d781628003) (w 0x47400e8003027d 0x22ac6ce87828007 0x9f405e401d90ea 0xce01d820c805f)) (q (w 0x408780050275 0x11e07a815a8077 0x16e0668cff026d 0x56c0f6810b0309) (w 0x338409d40638276 0x38c0d540658002 0x1fe073809f0b4e 0x250a023c155008d))) (q (q (w 0x20c0c280e700a2 0x16741c1827106c2 0x2160e481ce8107 0x16a450380510281) (w 0x1de43b18002811b 0x2ab2001c7750ef6 0x24615f8043009a 0x21a011c023008d)) (q (w 0x39a002c00501ea 0x1402b80478282 0x2e2002c023146a 0x5ac12780238272) (w 0x19f433086df0b4e 0x27c010803f01be 0x56c073815900a2 0x1460008005024e)))) (q (q (q (w 0xe2c03582f10ebd 0x144043c00100af 0x3c03240518f52 0x11a028c00500a2) (w 0x60a01ac0350092 0x2d3c2d48035000e 0x15c000859f0032 0x400280511222)) (q (w 0x19f40418078800f 0x64c03f4035807e 0x42d380350b3a 0x1ea401ac007000a) (w 0x1d2403a8740808f 0x3740f180310716 0x11c0028001001e 0x39a007c087006a))) (q (q (w 0x40a28127011a 0x14003800f1222 0x2fc00e8182806b 0x645a78aad020e) (w 0x39c04f80ed011e 0xd400c8b4f0076 0x3c488859f0306 0x160008005000e)) (q (w 0x2ab402140078e6e 0x145c19580c4801f 0x3c02b804d025a 0x5642cd82bf0002) (w 0x3e002800b02b6 0xfc33e809b06bd 0x28341b6838709da 0x3c07381530052))))))) (q (q (q (q (q (q (w 0x14005800102b6 0x2c004800100c6 0xe44f4400f800a 0xdc08f8a6f001a) (w 0x3c00380790a2e 0x14005815b008a 0x7600080570002 0x228c3be839900bd)) (q (w 0x12c4259814910de 0xe1c1a484ef023e 0xa4506836d06de 0x2adc07380cf013e) (w 0x2c000815b003a 0x3c0038031000a 0x2c004800100c6 0x160028e25000a))) (q (q (w 0x3d408182970101 0x1c403780f70202 0x2140404007800a 0x2607b80f5002a) (w 0x2e038806f0002 0x166c15f80a90121 0x1bc00080570b3e 0x13d2007c00500d2)) (q (w 0xcdc5378375013a 0x1e41d08517006e 0x14034806f0002 0x3e0008057001e) (w 0xc12780a70045 0x166c2ce80310256 0xfc330867d0b96 0x1a400782e70d7e)))) (q (q (q (w 0x15c00080050182 0xf2001c59f0002 0x345c12a81510892 0x1d343a8874904e2) (w 0x1e41c5806b0eae 0x1c406082e70d7e 0x14000800f00d2 0x2e0058004801f)) (q (w 0x1d743a8802d00a5 0x272416f80c10e82 0xe2c002806900b2 0x2c00b85ab0306) (w 0x15c0018001001e 0x2ec02e40038002 0x16c0a9845f0b16 0x6ec130803f0cfa))) (q (q (w 0x42ce80ad0b3e 0xc002806900e2 0x2c07580788017 0x22005c0030002) (w 0x55a004c07100de 0x9401585c50b86 0x31c02782ab001a 0x34ac04481090582)) (q (w 0x2403780330382 0x14034800b0006 0x4c03d40098002 0x26004800306ba) (w 0x2b6a006c0790001 0x14034806f0742 0x2c004800d0006 0xfc33e835e8013))))) (q (q (q (q (w 0x152005c0090002 0xfc35f867d0bd6 0x1674189803105ce 0x2406080011696) (w 0xc005800500d2 0x51c08f40058b3e 0x1c4e1836b05ca 0x2c1c380050012)) (q (w 0x1606d80038006 0x12a003c003033d 0xc04540098006 0x204406b878a8017) (w 0x58c0e2801e801f 0x1a40cc81148027 0xa0c08e801e802b 0x1dd43b187830ef2))) (q (q (w 0x3840d5401780d6 0x7e000801d81c6 0x95401382071361 0xc00085170036) (w 0x2e408e83e48037 0x29c01f806b0cc2 0x7c00d80170002 0x404580090062)) (q (w 0x412011c0050006 0x1d2403b86a706e6 0xf3c2bb80a30746 0x25fc4ac80cb05c6) (w 0x2d44088173050a 0x1a04179880b00e6 0xc46c9806d059e 0x1a4195804b0242)))) (q (q (q (w 0x200c3d580010846 0x201c3c5880f0ed2 0x364a012c0030116 0xc00086810096) (w 0x11e40744027901e 0xa628b804d0602 0x347c01481b3001d 0x94013880b140a)) (q (w 0x1ff4407808b100e 0x3e00180050046 0xaec19c8c8b01a1 0x116401081110842) (w 0xc0348121002a 0x3c002800d00ae 0x22c00f40158002 0x7e00480310006))) (q (q (w 0x18453080a71615 0x412a815103c6 0x30c2010c03f0cc2 0xbc0be844900ce) (w 0x1e2c400880700a6 0x1ff44048769101e 0x9c401087ab1006 0x58c03586730d7e)) (q (w 0x2401880410032 0x22c00a8001001e 0x15c002801f0006 0x24a003c0070002) (w 0x1400d400f8022 0x744ee40118016 0x2c000801101c6 0x3a2008c003033e)))))) (q (q (q (w 0x1a044058517070e 0x201c407804b1b26 0x2c00280010022 0x1e0018007033e) (w 0xc403582710041 0xc0cf800d0096 0x58a003c00b000e 0x4003800d815e)) (q (w 0x22aa003c003033e 0x221c3ea8dbd0026 0x5d2008c0030002 0x21dc3e281df00fa) (w 0x3c053841100ea 0xc400b80030002 0x58c0e281c70012 0x67c002801100d6))) (q (w 0x2c00080070006 0xc0cf8001001a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h28 h32 h55 h59 h61 h79 h80 h95 h96 h97 h112 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2538712 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4040,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1274,(R u123 Z2212 123),Z3321⟩,⟨⟨(R u65 Z437 65),Z4146,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1514 32),(R Z2537 u97 97),Z3632⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),Z2757,Z3835⟩,⟨Z1070,Z2040,Z2992,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4060,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1332 82),(R Z2273 u76 76),Z3452⟩,⟨⟨Z515,Z4162,Z515,Z515⟩,(R u63 Z1571 63),(R (R Z2615 u55 55) u59 59),Z3686⟩,⟨Z937,Z1872,Z2793,Z3864⟩,⟨(R u82 Z1113 82),Z2086,(R u127 (R u123 Z3055 123) 127),(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4103,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u123 Z1383 123),(R Z2324 u111 111),Z3525⟩,⟨Z618,(R u98 Z1739 98),Z2665,Z3741⟩,⟨(R u18 Z983 18),(R u34 Z1906 34),Z2901,(R (R Z3895 u72 72) u76 76)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u34 Z2125 34),(R u123 Z3100 123),Z4002⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4121,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1479,(R u112 Z2369 112),Z3579⟩,⟨(R Z695 u16 16),Z1781,(R (R Z2721 u55 55) u61 61),Z3805⟩,⟨Z1032,(R Z1979 u55 55),(R u123 Z2941 123),(R (R Z3918 u76 76) u78 78)⟩,⟨(R (R Z1234 u72 72) u96 96),Z2175,(R (R Z3226 u125 125) u128 128),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4045,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1286,Z2226,Z3327⟩,⟨⟨(R u65 Z447 65),Z4150,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1520,(R u34 (R u18 Z2551 18) 34),Z3639⟩,⟨(R u82 Z909 82),(R u98 Z1838 98),Z2767,Z3841⟩,⟨Z1075,(R u112 Z2051 112),Z3001,(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4064,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1358,Z2287,Z3489⟩,⟨⟨Z528,Z4166,Z528,Z528⟩,(R u32 (R Z1630 u16 16) 32),(R u123 Z2622 123),Z3706⟩,⟨Z949,Z1881,Z2804,Z3874⟩,⟨Z1126,Z2094,(R u127 (R u123 Z3062 123) 127),Z3982⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4108,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1429,Z2329,Z3539⟩,⟨Z628,Z1746,Z2679,Z3773⟩,⟨(R u82 Z998 82),(R u34 Z1917 34),(R (R Z2909 u119 119) u128 128),(R Z3901 u72 72)⟩,⟨(R u32 Z1190 32),(R u98 Z2148 98),(R Z3123 u128 128),Z4007⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4126,(R u7 Z319 7),(R u7 Z319 7)⟩,(R (R Z1495 u95 95) u125 125),(R u63 Z2399 63),Z3594⟩,⟨Z830,(R Z1793 u97 97),Z2732,Z3810⟩,⟨Z1043,(R (R (R Z2008 u71 71) u111 111) u119 119),(R Z2963 u125 125),(R Z3923 u76 76)⟩,⟨Z1241,(R Z2191 u59 59),(R u63 Z3236 63),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4049,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1306 18),Z2233,Z3335⟩,⟨⟨Z459,Z4154,Z459,Z459⟩,(R (R Z1547 u78 78) u96 96),(R u98 (R u82 Z2577 82) 98),Z3654⟩,⟨(R u82 (R Z916 u66 66) 82),Z1850,Z2776,Z3849⟩,⟨(R u18 Z1087 18),Z2065,Z3013,(R Z3949 u78 78)⟩⟩,⟨⟨⟨Z147,Z4087,Z147,Z147⟩,(R Z1367 u59 59),(R Z2299 u61 61),Z3496⟩,⟨(R u79 Z556 79),(R u34 (R u1 Z1666 1) 34),(R Z2643 u119 119),Z3721⟩,⟨Z961,Z1893,Z2872,Z3879⟩,⟨(R u7 Z1135 7),Z2103,Z3083,Z3986⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4112,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1447,Z2348,Z3559⟩,⟨(R u79 Z658 79),Z1764,Z2692,Z3787⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),Z2921,(R Z3908 u72 72)⟩,⟨(R u32 Z1199 32),(R u98 Z2157 98),(R Z3200 u61 61),Z4011⟩⟩,⟨⟨⟨Z406,Z4130,Z406,Z406⟩,Z1500,(R u112 (R u80 Z2479 80) 112),Z3613⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1798 u97 97),(R (R Z2747 u119 119) u125 125),Z3823⟩,⟨Z1052,Z2014,Z2969,(R Z3929 u76 76)⟩,⟨Z1248,(R Z2196 u59 59),(R u63 Z3266 63),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4055,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1323 82),(R u112 Z2254 112),Z3395⟩,⟨⟨Z472,Z4158,Z472,Z472⟩,(R u63 (R u32 Z1557 32) 63),Z2594,Z3680⟩,⟨Z926,Z1860,Z2782,Z3860⟩,⟨Z1100,Z2076,(R u127 (R u123 Z3045 123) 127),(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z4095,(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,Z1375,Z2309,Z3515⟩,⟨Z569,(R u34 (R Z1729 u2 2) 34),Z2654,Z3735⟩,⟨Z969,(R Z1901 u97 97),(R Z2883 u55 55),Z3883⟩,⟨(R (R Z1176 u71 71) u95 95),(R Z2115 u97 97),(R (R Z3093 u28 28) u59 59),Z3995⟩⟩,⟨⟨⟨Z262,Z4117,Z262,Z262⟩,(R Z1470 u61 61),(R u112 Z2358 112),Z3574⟩,⟨(R Z669 u78 78),Z1769,Z2696,Z3794⟩,⟨Z1023,(R u98 Z1948 98),(R (R Z2934 u59 59) u61 61),(R Z3914 u72 72)⟩,⟨Z1215,Z2166,Z3222,Z4015⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4142,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1504 32),Z2511,Z3617⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),(R (R Z2752 u119 119) u125 125),Z3829⟩,⟨Z1063,Z2021,Z2978,(R Z3934 u76 76)⟩,⟨Z1260,Z2205,(R u63 (R u32 Z3273 32) 63),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4042,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1280,(R u123 Z2216 123),Z3323⟩,⟨⟨(R u65 Z440 65),Z4147,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1515 32),(R Z2538 u97 97),Z3633⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),Z2761,Z3837⟩,⟨Z1071,(R u112 Z2042 112),Z2994,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4061,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1337,Z2276,Z3456⟩,⟨⟨Z516,Z4163,Z516,Z516⟩,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R Z2616 u55 55) u59 59),Z3688⟩,⟨Z938,Z1874,Z2794,Z3866⟩,⟨(R u82 Z1114 82),Z2089,(R u127 (R u123 Z3056 123) 127),(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4104,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u123 Z1387 123),(R (R Z2325 u111 111) u125 125),Z3528⟩,⟨Z625,(R u98 Z1740 98),Z2670,Z3756⟩,⟨(R u18 Z986 18),(R u34 Z1910 34),Z2904,(R (R Z3896 u72 72) u78 78)⟩,⟨Z1182,(R u34 Z2131 34),(R u123 Z3105 123),Z4003⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4122,(R u7 Z307 7),(R u7 Z307 7)⟩,Z1481,(R Z2380 u78 78),Z3589⟩,⟨(R Z697 u16 16),Z1789,(R (R Z2722 u55 55) u61 61),Z3806⟩,⟨Z1037,Z1985,(R u123 Z2952 123),(R Z3920 u76 76)⟩,⟨Z1235,Z2177,(R (R Z3227 u125 125) u128 128),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4046,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1288,Z2227,Z3328⟩,⟨⟨(R u65 Z449 65),Z4151,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1525,(R u34 (R u18 Z2557 18) 34),Z3641⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),Z2768,Z3842⟩,⟨(R u18 Z1077 18),(R u112 Z2054 112),Z3003,(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4079,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1363 u28 28) u59 59),Z2289,Z3491⟩,⟨⟨(R u79 Z550 79),Z4167,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u32 (R (R Z1631 u16 16) u28 28) 32),(R u123 Z2628 123),Z3716⟩,⟨Z950,Z1886,Z2805,Z3875⟩,⟨Z1129,Z2096,(R u127 (R u123 Z3063 123) 127),Z3983⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4109,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1441 u76 76) u96 96),Z2336,Z3543⟩,⟨(R Z639 u15 15),Z1751,Z2680,Z3774⟩,⟨(R u82 Z1000 82),(R u34 Z1922 34),(R (R Z2910 u119 119) u128 128),(R Z3902 u72 72)⟩,⟨(R u32 Z1191 32),(R u98 Z2151 98),Z3177,Z4008⟩⟩,⟨⟨⟨(R u7 Z356 7),Z4127,(R u7 Z356 7),(R u7 Z356 7)⟩,(R (R Z1496 u95 95) u125 125),(R u112 Z2472 112),Z3595⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1794 u97 97),Z2733,Z3813⟩,⟨Z1044,(R (R (R Z2009 u71 71) u111 111) u119 119),Z2965,(R Z3924 u76 76)⟩,⟨Z1242,(R Z2193 u59 59),(R u63 Z3246 63),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4051,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1311 u28 28),Z2239,Z3337⟩,⟨⟨Z460,Z4155,Z460,Z460⟩,(R (R Z1549 u78 78) u96 96),(R u98 (R u82 Z2583 82) 98),Z3665⟩,⟨Z917,Z1852,Z2778,Z3854⟩,⟨(R u18 Z1089 18),Z2067,Z3015,(R Z3950 u78 78)⟩⟩,⟨⟨⟨Z158,Z4088,Z158,Z158⟩,Z1369,(R Z2300 u61 61),Z3498⟩,⟨(R u79 Z557 79),(R u34 (R u1 Z1668 1) 34),Z2647,Z3722⟩,⟨Z962,Z1894,Z2875,Z3880⟩,⟨(R u7 Z1141 7),Z2109,Z3085,Z3989⟩⟩,⟨⟨⟨Z249,Z4113,Z249,Z249⟩,Z1452,Z2349,Z3560⟩,⟨(R u79 Z659 79),Z1765,Z2693,Z3789⟩,⟨(R u82 Z1010 82),(R u98 Z1937 98),Z2922,(R Z3911 u72 72)⟩,⟨(R u32 Z1200 32),(R u98 Z2158 98),(R Z3201 u61 61),Z4012⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4131,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1501 32),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3614⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,(R (R Z2748 u119 119) u125 125),Z3826⟩,⟨Z1053,Z2015,Z2971,(R Z3930 u76 76)⟩,⟨Z1251,Z2198,(R u63 (R u32 Z3268 32) 63),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4057,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1325 82),(R u112 Z2255 112),Z3434⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),Z4159,(R (R (R Z506 u66 66) u76 76) u78 78),(R (R (R Z506 u66 66) u76 76) u78 78)⟩,(R u63 (R u32 Z1560 32) 63),Z2597,Z3682⟩,⟨Z934,Z1866,Z2783,Z3861⟩,⟨(R u82 Z1103 82),Z2077,(R u127 (R u123 Z3049 123) 127),(R Z3955 u78 78)⟩⟩,⟨⟨⟨Z194,Z4097,Z194,Z194⟩,(R u123 Z1377 123),Z2311,Z3517⟩,⟨Z574,(R u98 Z1735 98),Z2655,Z3737⟩,⟨Z970,(R Z1903 u97 97),(R Z2884 u55 55),Z3884⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2116 u97 97),(R (R Z3094 u28 28) u59 59),Z3996⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z4118,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,(R Z1471 u61 61),Z2361,Z3575⟩,⟨Z678,Z1777,Z2697,Z3800⟩,⟨Z1025,Z1955,(R (R Z2935 u59 59) u61 61),(R Z3915 u72 72)⟩,⟨(R (R Z1229 u72 72) u96 96),Z2170,Z3223,Z4016⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4143,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1510,Z2512,Z3618⟩,⟨(R u18 Z894 18),(R u34 Z1815 34),Z2753,Z3830⟩,⟨Z1064,Z2027,Z2981,(R Z3935 u76 76)⟩,⟨Z1262,(R u123 Z2206 123),Z3317,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4043,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1282,(R Z2218 u111 111),Z3324⟩,⟨⟨(R u65 Z443 65),Z4148,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1516 32),(R Z2539 u97 97),Z3635⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),Z2762,Z3839⟩,⟨Z1072,Z2043,Z2997,(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4062,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1341,Z2277,Z3458⟩,⟨⟨Z520,Z4164,Z520,Z520⟩,(R u32 (R Z1628 u28 28) 32),(R (R Z2619 u55 55) u59 59),Z3697⟩,⟨Z940,Z1877,Z2799,Z3868⟩,⟨(R u82 Z1115 82),Z2091,(R u127 (R u123 Z3057 123) 127),(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4106,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1388 u95 95),(R (R Z2326 u111 111) u125 125),Z3536⟩,⟨Z626,(R u98 Z1742 98),Z2673,Z3763⟩,⟨(R Z995 u28 28),(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128),(R Z3899 u72 72)⟩,⟨(R u32 Z1184 32),(R u34 Z2134 34),(R u123 Z3107 123),Z4005⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4123,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1490,(R u63 Z2394 63),Z3591⟩,⟨(R u80 (R u79 Z751 79) 80),Z1790,(R (R Z2724 u55 55) u61 61),Z3808⟩,⟨Z1038,(R (R Z2005 u111 111) u119 119),(R u123 Z2953 123),(R Z3921 u76 76)⟩,⟨Z1236,Z2179,(R Z3229 u128 128),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4047,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1293 18),Z2231,Z3331⟩,⟨⟨(R u65 Z450 65),Z4152,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1533,(R u34 (R u18 Z2560 18) 34),Z3644⟩,⟨(R u82 Z912 82),(R u98 Z1840 98),Z2769,Z3847⟩,⟨(R u18 Z1082 18),(R Z2060 u72 72),Z3004,(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4081,(R Z139 u71 71),(R Z139 u71 71)⟩,(R (R Z1364 u28 28) u59 59),Z2294,Z3493⟩,⟨(R u79 Z551 79),(R u32 (R (R Z1632 u16 16) u28 28) 32),(R u123 Z2635 123),Z3718⟩,⟨Z951,Z1887,Z2859,Z3876⟩,⟨Z1130,Z2097,(R u123 Z3068 123),Z3984⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4110,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1443 u76 76) u96 96),Z2338,Z3553⟩,⟨(R u79 Z656 79),Z1752,Z2690,Z3784⟩,⟨(R u82 Z1007 82),Z1929,(R Z2911 u128 128),(R Z3906 u72 72)⟩,⟨(R u32 Z1196 32),(R u98 Z2152 98),(R Z3198 u61 61),Z4009⟩⟩,⟨⟨⟨(R u7 Z360 7),Z4128,(R u7 Z360 7),(R u7 Z360 7)⟩,(R (R Z1497 u95 95) u125 125),(R u112 (R u80 Z2474 80) 112),Z3596⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1795 u97 97),Z2736,Z3816⟩,⟨Z1046,(R (R (R Z2010 u71 71) u111 111) u119 119),Z2966,(R Z3926 u76 76)⟩,⟨Z1245,(R Z2194 u59 59),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4053,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1316 82),Z2243,Z3339⟩,⟨⟨Z469,Z4156,Z469,Z469⟩,(R (R Z1550 u78 78) u96 96),(R u98 (R u82 Z2586 82) 98),Z3670⟩,⟨Z922,Z1854,Z2779,Z3858⟩,⟨(R u18 Z1094 18),Z2070,Z3016,(R Z3951 u78 78)⟩⟩,⟨⟨⟨Z159,Z4091,Z159,Z159⟩,Z1370,(R Z2302 u61 61),Z3500⟩,⟨(R Z562 u76 76),(R u34 (R u1 Z1669 1) 34),Z2652,Z3724⟩,⟨Z965,Z1898,(R Z2880 u55 55),Z3881⟩,⟨(R Z1151 u55 55),(R Z2112 u97 97),Z3088,Z3993⟩⟩,⟨⟨⟨Z255,Z4114,Z255,Z255⟩,Z1464,(R u112 Z2356 112),Z3564⟩,⟨(R u79 Z660 79),Z1766,Z2694,Z3791⟩,⟨(R u82 Z1011 82),(R u98 Z1942 98),Z2932,(R Z3912 u72 72)⟩,⟨(R u32 Z1202 32),(R u98 Z2160 98),Z3220,Z4013⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4132,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1502 32),Z2488,Z3615⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1801 34),(R (R Z2750 u119 119) u125 125),Z3827⟩,⟨Z1057,Z2017,Z2972,(R Z3932 u76 76)⟩,⟨Z1254,(R u123 Z2199 123),(R u63 Z3269 63),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4058,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1329 82),(R u112 Z2261 112),Z3439⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),Z4160,(R (R (R Z507 u66 66) u76 76) u78 78),(R (R (R Z507 u66 66) u76 76) u78 78)⟩,(R u63 (R u32 Z1562 32) 63),Z2598,Z3683⟩,⟨Z935,Z1867,Z2787,Z3862⟩,⟨(R u82 Z1107 82),Z2080,(R u127 (R u123 Z3050 123) 127),(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4099,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1381,Z2320,Z3521⟩,⟨(R (R Z588 u16 16) u28 28),(R u98 Z1736 98),Z2656,Z3738⟩,⟨(R u18 Z971 18),(R Z1904 u97 97),Z2897,Z3885⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2117,(R (R Z3096 u28 28) u59 59),Z3997⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4119,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,(R Z1473 u61 61),Z2363,Z3577⟩,⟨(R Z692 u16 16),Z1778,Z2699,Z3801⟩,⟨Z1027,Z1958,(R (R Z2938 u59 59) u61 61),(R Z3916 u72 72)⟩,⟨(R (R Z1232 u72 72) u96 96),Z2171,(R (R Z3224 u125 125) u128 128),Z4017⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4144,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1512 32),Z2513,Z3619⟩,⟨(R u18 (R Z900 u2 2) 18),Z1824,Z2755,Z3832⟩,⟨Z1065,Z2030,Z2990,(R Z3936 u76 76)⟩,⟨Z1268,(R u123 Z2210 123),Z3318,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4044,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1285,Z2223,Z3325⟩,⟨⟨(R u65 Z446 65),Z4149,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1519,Z2541,Z3637⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),Z2763,Z3840⟩,⟨Z1074,(R u112 Z2045 112),Z2998,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4063,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1355,Z2283,Z3488⟩,⟨⟨Z522,Z4165,Z522,Z522⟩,(R u32 (R (R Z1629 u16 16) u28 28) 32),(R (R Z2620 u55 55) u59 59),Z3703⟩,⟨Z948,Z1880,Z2802,Z3873⟩,⟨(R u82 Z1120 82),Z2093,(R u127 (R u123 Z3061 123) 127),Z3981⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4107,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1424,(R (R Z2328 u111 111) u125 125),Z3538⟩,⟨Z627,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2678,Z3765⟩,⟨(R u82 Z997 82),(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128),(R Z3900 u72 72)⟩,⟨(R u32 Z1187 32),(R u98 Z2145 98),Z3111,Z4006⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4125,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1494 u95 95),(R u63 Z2396 63),Z3593⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z1791,(R (R Z2726 u55 55) u61 61),Z3809⟩,⟨Z1039,(R (R Z2006 u71 71) u111 111),(R u123 Z2954 123),(R Z3922 u76 76)⟩,⟨Z1239,Z2183,(R u63 Z3235 63),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4048,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1297 18),Z2232,Z3333⟩,⟨⟨(R u65 Z452 65),Z4153,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1535,(R u34 (R u18 Z2561 18) 34),Z3651⟩,⟨(R u82 Z914 82),(R u98 Z1841 98),Z2773,Z3848⟩,⟨(R u18 Z1083 18),Z2064,Z3010,(R Z3947 u78 78)⟩⟩,⟨⟨⟨Z146,Z4083,Z146,Z146⟩,(R (R Z1366 u28 28) u59 59),(R Z2297 u61 61),Z3495⟩,⟨(R u79 Z555 79),(R u34 (R u1 Z1663 1) 34),(R u123 Z2640 123),Z3719⟩,⟨Z960,Z1892,Z2871,Z3878⟩,⟨(R u7 Z1132 7),Z2102,Z3071,Z3985⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4111,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1445 u76 76) u96 96),Z2339,Z3555⟩,⟨(R u79 Z657 79),Z1763,Z2691,Z3786⟩,⟨(R u82 Z1008 82),(R u98 Z1932 98),Z2912,(R Z3907 u72 72)⟩,⟨(R u32 Z1197 32),(R u98 Z2154 98),(R Z3199 u61 61),Z4010⟩⟩,⟨⟨⟨(R Z379 u16 16),Z4129,(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R Z1499 u95 95) u125 125),(R u112 (R u80 Z2476 80) 112),Z3602⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1796 u97 97),Z2745,Z3817⟩,⟨Z1051,Z2011,Z2968,(R Z3928 u76 76)⟩,⟨Z1247,(R Z2195 u59 59),(R u63 Z3265 63),Z4029⟩⟩⟩,⟨⟨⟨⟨Z88,Z4054,Z88,Z88⟩,(R u82 Z1319 82),(R u112 Z2250 112),Z3341⟩,⟨⟨Z471,Z4157,Z471,Z471⟩,(R (R Z1552 u78 78) u96 96),(R u98 (R u82 Z2587 82) 98),Z3674⟩,⟨Z924,Z1855,Z2781,Z3859⟩,⟨(R u18 Z1095 18),Z2074,Z3017,(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z4093,(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,(R u123 Z1371 123),Z2307,Z3510⟩,⟨Z567,(R u34 Z1719 34),Z2653,Z3733⟩,⟨Z967,(R Z1900 u97 97),(R Z2881 u55 55),Z3882⟩,⟨Z1156,(R Z2114 u97 97),(R Z3092 u59 59),Z3994⟩⟩,⟨⟨⟨Z261,Z4116,Z261,Z261⟩,(R Z1469 u61 61),(R u112 Z2357 112),Z3572⟩,⟨Z664,Z1768,Z2695,Z3792⟩,⟨Z1021,(R u98 Z1943 98),(R (R Z2933 u59 59) u61 61),(R Z3913 u72 72)⟩,⟨Z1212,(R u98 Z2161 98),Z3221,Z4014⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4141,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1503 32),Z2499,Z3616⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),(R Z2751 u125 125),Z3828⟩,⟨Z1058,Z2018,Z2977,(R Z3933 u76 76)⟩,⟨Z1256,(R u123 Z2204 123),(R u63 (R u32 Z3271 32) 63),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4059,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1331 82),(R u112 Z2266 112),Z3445⟩,⟨⟨Z512,Z4161,Z512,Z512⟩,(R u63 Z1566 63),Z2604,Z3684⟩,⟨Z936,Z1868,Z2788,Z3863⟩,⟨(R u82 Z1109 82),Z2083,(R u127 (R u123 Z3051 123) 127),(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4101,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u123 Z1382 123),(R (R Z2323 u111 111) u125 125),Z3524⟩,⟨(R (R Z590 u16 16) u28 28),(R u98 Z1737 98),Z2664,Z3739⟩,⟨(R u18 Z974 18),Z1905,Z2898,Z3886⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u34 Z2122 34),(R u123 Z3099 123),Z3998⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4120,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1478,(R u112 Z2367 112),Z3578⟩,⟨(R Z694 u16 16),Z1779,Z2700,Z3803⟩,⟨Z1031,(R u7 Z1962 7),(R u123 Z2940 123),(R Z3917 u72 72)⟩,⟨(R (R Z1233 u72 72) u96 96),Z2174,(R (R Z3225 u125 125) u128 128),Z4018⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4145,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1513 32),Z2525,Z3620⟩,⟨(R u82 Z901 82),(R u98 Z1826 98),Z2756,Z3833⟩,⟨Z1069,(R u112 Z2039 112),Z2991,(R Z3937 u76 76)⟩,⟨Z1273,Z2211,Z3319,Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
