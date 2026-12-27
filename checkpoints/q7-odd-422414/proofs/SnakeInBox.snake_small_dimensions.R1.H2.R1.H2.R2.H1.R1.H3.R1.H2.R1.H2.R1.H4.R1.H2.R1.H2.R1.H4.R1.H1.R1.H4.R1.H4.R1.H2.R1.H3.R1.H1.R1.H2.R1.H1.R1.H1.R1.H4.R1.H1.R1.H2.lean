import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2561499 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 3288670225) (lf 66526963769429) (lf 3342667)) (node (lf 5570256915) (lf 66524279136297) (lf 133606435250403) (lf 3539325)) (node (lf 17044242358287) (lf 56630151012359) (lf 64329148424243) (lf 14630469662)) (node (lf 12416524455) (lf 114912858300615) (lf 3522841) (lf 16241279043))) (node (node (lf 1269903) (lf 63225610002451) (lf 12765570287405265141786) (lf 3473755)) (node (lf 12215058583) (lf 1414163272303001642) (lf 1612345848116297766) (lf 119856431841296)) (node (lf 53328528777233) (lf 15638012103) (lf 68727597867093) (lf 1876003)) (node (lf 11745468587) (lf 114912858316945) (lf 3309861) (lf 128657491050586))) (node (node (lf 17043571204103) (lf 4094107701) (lf 68725718605853) (lf 3424615)) (node (lf 32437673631771) (lf 68723570860077) (lf 1925227) (lf 113259898847256)) (node (lf 1482921) (lf 129207314784459) (lf 68727329235005) (lf 133052584837166)) (node (lf 7315267629) (lf 16309248211) (lf 3309875) (lf 16242221170))) (node (node (lf 44533509398543) (lf 1396146674501828646) (lf 6510338079) (lf 3391859)) (node (lf 85837127663781805736230924) (lf 175925887369248) (lf 68726792478765) (lf 113260167282716)) (node (lf 100617059377319) (lf 7315496973) (lf 3350935) (lf 113262180548666)) (node (lf 25841409253391) (lf 14832836821) (lf 3375425) (lf 25841409253391)))) (node (node (node (lf 2617368583) (lf 97318524493969) (lf 66526963769369) (lf 3490127)) (node (lf 10182981059645553156114) (lf 3825541145) (lf 1876069) (lf 3441023)) (node (lf 10551960965571011592206) (lf 15503843527) (lf 1666395090623021106) (lf 15435874334)) (node (lf 15637815465) (lf 936862535504150670) (lf 3375389) (lf 13825212494))) (node (node (lf 1663131) (lf 92487031319405306755432466) (lf 120960977617098) (lf 3318163)) (node (lf 84122774184073) (lf 103916399583387) (lf 127558852821190) (lf 126453501706256)) (node (lf 6509830169) (lf 15638143177) (lf 134706483601589) (lf 983075)) (node (lf 15772000427) (lf 14027432081) (lf 3309863) (lf 827488))) (node (node (lf 43433863553039) (lf 7852236853) (lf 53332555702301) (lf 3211625)) (node (lf 50031738740763) (lf 8389107757) (lf 1630362445917470794) (lf 15369175064)) (node (lf 1876149) (lf 14698537163) (lf 1711436585662906428) (lf 12214362166)) (node (lf 12684992683) (lf 6241820755) (lf 3424567) (lf 1876092))) (node (node (lf 7674566190327676371080) (lf 101717107957927) (lf 53332555800657) (lf 3277173)) (node (lf 121506572181645) (lf 680003) (lf 15906726061) (lf 15369207836)) (node (lf 100067236446375) (lf 14832771277) (lf 3547567) (lf 15369453626)) (node (lf 1360112928808026126) (lf 9003002018649834406036) (lf 3506497) (lf 1360112928808026126)))) (node (node (node (lf 92919001391241) (lf 11879653521) (lf 14564270233) (lf 3162451)) (node (lf 1237015) (lf 101717107974297) (lf 958565) (lf 83572547584016)) (node (lf 53328528793629) (lf 5973286983) (lf 134156727763122) (lf 1015838)) (node (lf 32438747504683) (lf 1712209) (lf 3440927) (lf 128656685744206))) (node (node (lf 1207006484530167821) (lf 133603213631667) (lf 120410617757850) (lf 3490145)) (node (lf 6789122479188201341064) (lf 103366643826842) (lf 1908841) (lf 9664692240)) (node (lf 10805772432) (lf 58829174317131) (lf 66528305946681) (lf 11677491246)) (node (lf 15772115115) (lf 63228026200147) (lf 3326251) (lf 16241279072))) (node (node (lf 9961593105863934074886) (lf 16443154611) (lf 121510733455517) (lf 3457387)) (node (lf 12550643867) (lf 103916399599773) (lf 130307900334283) (lf 10201530392)) (node (lf 56628003282983) (lf 1679437) (lf 3187075) (lf 12214640694)) (node (lf 15906250925) (lf 5973385237) (lf 3211577) (lf 15436054630))) (node (node (lf 7674638256168252833928) (lf 828762948696850582) (lf 12986944728738600517664) (lf 3424633)) (node (lf 8117288054694580748428) (lf 827477) (lf 1941681) (lf 10469965852)) (node (lf 1384489) (lf 1695823) (lf 3244303) (lf 12483231802)) (node (lf 96768768688270) (lf 14161600663) (lf 3195205) (lf 96768768688270)))) (node (node (node (lf 1171597) (lf 63225878454323) (lf 51133398212635) (lf 3178841)) (node (lf 30238650327059) (lf 33539064487979) (lf 2007269) (lf 100065222246416)) (node (lf 53328528793617) (lf 5436416009) (lf 66528306159701) (lf 548899)) (node (lf 10994520702001000833058) (lf 53331750395921) (lf 3178789) (lf 14630518874))) (node (node (lf 95118293082253) (lf 1482805) (lf 68725987057755) (lf 3309923)) (node (lf 7969822190145161576584) (lf 4094124085) (lf 13282196222757233557544) (lf 95667712540696)) (node (lf 811043) (lf 12175328519691929477186) (lf 1693419988130136120) (lf 11677769774)) (node (lf 3020251149) (lf 12470512450370236071954) (lf 3522863) (lf 15436914790))) (node (node (lf 13892968591) (lf 1499191) (lf 121510666272924) (lf 3342701)) (node (lf 119859250954395) (lf 4094107681) (lf 129758144315562) (lf 95667980976156)) (node (lf 56628003266567) (lf 6241787981) (lf 3260675) (lf 133053121708086)) (node (lf 1433647) (lf 14564368595) (lf 3506491) (lf 16241328242))) (node (node (lf 1812127763) (lf 3825655861) (lf 63229100089443) (lf 3219847)) (node (lf 8117414157133615890572) (lf 1745101) (lf 15638077617) (lf 12214255646)) (node (lf 3288670217) (lf 100948774286038799349235726) (lf 3211543) (lf 786499)) (node (lf 3288719405) (lf 118761350283414) (lf 3342661) (lf 3288719405))))) (node (node (node (node (lf 1006706695) (lf 11215841098488869093392) (lf 53332287332377) (lf 3359055)) (node (lf 5570453523) (lf 66524279136281) (lf 128658297356515) (lf 3359103)) (node (lf 10551960966121102983190) (lf 12027736542807803314182) (lf 1666395641519816786) (lf 786462)) (node (lf 11342766217) (lf 114912858300559) (lf 3244315) (lf 983107))) (node (node (lf 1400975) (lf 63225878437907) (lf 121510733439179) (lf 3490139)) (node (lf 1253401) (lf 1414163272303001626) (lf 1612345848116068390) (lf 9664462864)) (node (lf 6509830173) (lf 13490512009) (lf 68727597867061) (lf 15435874339)) (node (lf 129204361732267) (lf 14027448521) (lf 3326245) (lf 133055537627226))) (node (node (lf 43431850270727) (lf 3825639445) (lf 68725987057749) (lf 3457383)) (node (lf 50029859676187) (lf 68723570860061) (lf 59930565173323) (lf 119856968712216)) (node (lf 1876137) (lf 14698520779) (lf 68726792364093) (lf 11677925422)) (node (lf 7315365933) (lf 133055538430163) (lf 3326259) (lf 983141))) (node (node (lf 82209907429036952849072140) (lf 1396146674501828630) (lf 6376087631) (lf 3424627)) (node (lf 121506840682651) (lf 175925618933792) (lf 13429720636300764741676) (lf 119857237147676)) (node (lf 127005338443943) (lf 14027432139) (lf 3449251) (lf 119859250413626)) (node (lf 1360113478899417126) (lf 16443449557) (lf 3408193) (lf 1360113478899417126)))) (node (node (node (lf 4764852231) (lf 11879702697) (lf 66526426767385) (lf 3539279)) (node (lf 99516339658901) (lf 8120639529) (lf 827491) (lf 3473791)) (node (lf 1318945) (lf 126457663258823) (lf 133605898215603) (lf 15704342558)) (node (lf 12416524425) (lf 114363102478478) (lf 3490077) (lf 13825253454))) (node (node (lf 1663147) (lf 102816619602099) (lf 990912328639266970) (lf 3375457)) (node (lf 119307280507017) (lf 102816351084699) (lf 127558852821158) (lf 128652524994576)) (node (lf 6509830161) (lf 8560262142083443769480) (lf 134705476960436) (lf 1015843)) (node (lf 12550791339) (lf 14027399313) (lf 3162411) (lf 1876064))) (node (node (lf 25840603750407) (lf 12416622771) (lf 68725987057693) (lf 3309929)) (node (lf 50031738707987) (lf 8389107741) (lf 1630362445917470762) (lf 126454038577176)) (node (lf 125356406571176) (lf 15772278987) (lf 1711436585126035516) (lf 113261912113206)) (node (lf 11611234445) (lf 7852433491) (lf 3473719) (lf 128658296356966))) (node (node (lf 7674638247921714299016) (lf 100617327796375) (lf 53332555735073) (lf 3309941)) (node (lf 121508719730837) (lf 811075) (lf 15906480301) (lf 126454307012636)) (node (lf 126455515512999) (lf 15906513101) (lf 3383707) (lf 126456320278586)) (node (lf 97318524477583) (lf 14564352199) (lf 3522881) (lf 97318524477583)))) (node (node (node (lf 110511187435657) (lf 1466419) (lf 119311240331416) (lf 3277139)) (node (lf 17044108140563) (lf 101717107875993) (lf 1876195) (lf 85771570872336)) (node (lf 2214846489) (lf 7047028807) (lf 133605831098546) (lf 11677319203)) (node (lf 58827026571307) (lf 53331750412365) (lf 3473695) (lf 133054732320846))) (node (node (lf 10537279629) (lf 102266796671155) (lf 1810525) (lf 3514795)) (node (lf 7969714099905612644488) (lf 103366643761306) (lf 66527500755017) (lf 85772107743256)) (node (lf 319523) (lf 58829979623499) (lf 66527500640313) (lf 113261375242286)) (node (lf 1417261) (lf 63227623530515) (lf 3359023) (lf 983136))) (node (node (lf 11745239183) (lf 12685090997) (lf 121510733389981) (lf 3178861)) (node (lf 14698127515) (lf 103916332548268) (lf 129758144512202) (lf 10201563160)) (node (lf 56628540153895) (lf 5436448843) (lf 3195139) (lf 15369420854)) (node (lf 12684992653) (lf 7852499029) (lf 3359035) (lf 133056611369066))) (node (node (lf 1543675923) (lf 101167352037526) (lf 12986944728738600452128) (lf 3449251)) (node (lf 8117414157133615939732) (lf 11953940565911115726914) (lf 15906513073) (lf 10469998620)) (node (lf 3288670247) (lf 44535523139655) (lf 3457297) (lf 12483264570)) (node (lf 96768768655502) (lf 14497235142) (lf 3227973) (lf 96768768655502)))) (node (node (node (lf 1269901) (lf 63225475784723) (lf 12765570287955625001034) (lf 3211609)) (node (lf 30238650327047) (lf 33539064487963) (lf 1892455) (lf 102264245534736)) (node (lf 6509830175) (lf 7047159881) (lf 66528306159669) (lf 13825064995)) (node (lf 10994736874783114616866) (lf 53331750363153) (lf 3195173) (lf 14630559834))) (node (node (lf 112710479126669) (lf 3825639475) (lf 53332555816989) (lf 3342691)) (node (lf 7969822190145161560200) (lf 4094124077) (lf 15638257865) (lf 100065759117336)) (node (lf 434221) (lf 120410416455883) (lf 1693419987324829752) (lf 15369355310)) (node (lf 7315234859) (lf 14698586323) (lf 3211569) (lf 15704342629))) (node (node (lf 113261375783055) (lf 31339772796951) (lf 121510263619740) (lf 3285391)) (node (lf 1286173) (lf 3825606689) (lf 129207784521898) (lf 100066027552796)) (node (lf 56628540137479) (lf 7315529805) (lf 3285391) (lf 12214796342)) (node (lf 26941189349415) (lf 14832804051) (lf 3522875) (lf 16241361010))) (node (node (lf 3422740499) (lf 3825655849) (lf 106993846205060452603936802) (lf 3375485)) (node (lf 18144022454295) (lf 1876181) (lf 1712305) (lf 12482723870)) (node (lf 7046832169) (lf 12322848423588720623630) (lf 3277079) (lf 1876035)) (node (lf 3288719401) (lf 14497136790) (lf 3211591) (lf 3288719401))))) (node (node (node (node (lf 2617319431) (lf 97318524526737) (lf 66526963769417) (lf 3408207)) (node (lf 46732801187861) (lf 3825639449) (lf 133056343867619) (lf 3383707)) (node (lf 10551960966121102983182) (lf 13893181639) (lf 1666395641519816754) (lf 827422)) (node (lf 15637749927) (lf 113813078204559) (lf 3293467) (lf 1015875))) (node (node (lf 1663119) (lf 92484965266054652776169490) (lf 121510733439131) (lf 3539291)) (node (lf 84628054252200188107210772) (lf 1414163272302936090) (lf 1612345298024710182) (lf 9664503824)) (node (lf 2214797329) (lf 14564335817) (lf 112434528969722038816768052) (lf 15704342563)) (node (lf 12550774955) (lf 114912858284177) (lf 3162407) (lf 14630715482))) (node (node (lf 25840603766799) (lf 7852204085) (lf 53332555767837) (lf 3539303)) (node (lf 32437673615379) (lf 4094074909) (lf 59930565173291) (lf 10201333784)) (node (lf 1482925) (lf 15772262603) (lf 1711436585663037532) (lf 11677958190)) (node (lf 7315234829) (lf 1744981) (lf 3359031) (lf 1876088))) (node (node (lf 88520417992841) (lf 1396146674501730326) (lf 6376087583) (lf 3506547)) (node (lf 121508719730843) (lf 581699) (lf 13429788191944442740780) (lf 10469769244)) (node (lf 127005875314855) (lf 14832738507) (lf 3482023) (lf 12483035194)) (node (lf 1360113478899417102) (lf 16443482325) (lf 3440961) (lf 1360113478899417102)))) (node (node (node (lf 2617434119) (lf 11879702673) (lf 12691900403601361141784) (lf 3178833)) (node (lf 117108525703317) (lf 8120639513) (lf 860261) (lf 3506559)) (node (lf 18144022470673) (lf 1646665) (lf 134156727894226) (lf 16241279006)) (node (lf 8560118009301034123400) (lf 114363102445710) (lf 3359007) (lf 15369617486))) (node (node (lf 909820593553129612) (lf 133602945179827) (lf 120960977617050) (lf 3408225)) (node (lf 101715094446217) (lf 846779546229620890) (lf 127558852591782) (lf 133050571571216)) (node (lf 88521223381137) (lf 1663051) (lf 66528306077785) (lf 100067235512366)) (node (lf 129205167055019) (lf 941365585509941392) (lf 3244331) (lf 15435874400))) (node (node (lf 43432789794823) (lf 12685058227) (lf 105180088500219139439820828) (lf 3342697)) (node (lf 10404224882845128286226) (lf 95509714816837451367415836) (lf 1630362445917274154) (lf 128653061865496)) (node (lf 1368103) (lf 15772377291) (lf 3129438) (lf 119858981978166)) (node (lf 15906218155) (lf 6241853525) (lf 3506487) (lf 133056342933606))) (node (node (lf 7674638256168252850316) (lf 101167352135846) (lf 53332287299617) (lf 3252619)) (node (lf 121508719730829) (lf 598083) (lf 1067481769849749676) (lf 128653330300956)) (node (lf 126456052383911) (lf 15906611405) (lf 3178765) (lf 128655343566906)) (node (lf 96768768688294) (lf 14564352151) (lf 3547567) (lf 96768768688294)))) (node (node (node (lf 110512261243017) (lf 32439284441139) (lf 1794139) (lf 3293523)) (node (lf 17044108140551) (lf 101716906541208) (lf 1908965) (lf 9663922192)) (node (lf 53328528793625) (lf 5973352521) (lf 2007157) (lf 12214255651)) (node (lf 58827831877675) (lf 53331750412361) (lf 3490079) (lf 13825409102))) (node (node (lf 13758603405) (lf 133053122248883) (lf 53332555817045) (lf 3539297)) (node (lf 7969822190145161576596) (lf 102816283967642) (lf 66527500754985) (lf 10200793112)) (node (lf 352291) (lf 58829979639883) (lf 1693419988130267224) (lf 119858445107246)) (node (lf 3288703019) (lf 63228026183699) (lf 3408175) (lf 1015904))) (node (node (lf 13892722831) (lf 16443187381) (lf 121510666338508) (lf 3244397)) (node (lf 120409073885339) (lf 103915929829532) (lf 129758144512170) (lf 10469228572)) (node (lf 30239724199943) (lf 6241755211) (lf 3219847) (lf 126456051843126)) (node (lf 15906349229) (lf 6241820693) (lf 3391803) (lf 15704457322))) (node (node (lf 1812111379) (lf 100617260679318) (lf 12986944728738332016672) (lf 3506553)) (node (lf 8117414157133615939724) (lf 1679561) (lf 1908945) (lf 286750)) (node (lf 3825541159) (lf 44535523139599) (lf 3178773) (lf 13825065027)) (node (lf 96218677297294) (lf 118761350283414) (lf 3260741) (lf 96218677297294)))) (node (node (node (lf 1400973) (lf 32439284424723) (lf 12765570287955625000986) (lf 3359067)) (node (lf 10256632912558071889926) (lf 33539064422427) (lf 57731273482311) (lf 9664225296)) (node (lf 53328528777241) (lf 14027399367) (lf 68727329415253) (lf 14630469667)) (node (lf 10994736881380184383522) (lf 12396576851988690042896) (lf 3227941) (lf 15369715802))) (node (node (lf 112711552966797) (lf 4094074931) (lf 68725718605909) (lf 3359079)) (node (lf 1269787) (lf 4094124061) (lf 15638257833) (lf 102264782405656)) (node (lf 10773348927599370633250) (lf 129206509478091) (lf 68727329366109) (lf 126455514972206)) (node (lf 4094042157) (lf 16309199059) (lf 3162419) (lf 15705350250))) (node (node (lf 1187857) (lf 31339772698647) (lf 6510338139) (lf 3482023)) (node (lf 85837127663781805736280084) (lf 175925887434800) (lf 1941613) (lf 102265050841116)) (node (lf 88859811084653856798556166) (lf 5436448781) (lf 3293443) (lf 12214829110)) (node (lf 26941189349391) (lf 16443416787) (lf 3277117) (lf 1015928))) (node (node (lf 5570224147) (lf 3825655833) (lf 106994141352965631956762658) (lf 3391869)) (node (lf 18144022454287) (lf 125358554317000) (lf 129757943038128) (lf 548894)) (node (lf 7046897705) (lf 12322848423588720590862) (lf 3375385) (lf 15435874371)) (node (lf 3288719377) (lf 14094483606) (lf 3244363) (lf 3288719377))))) (node (node (node (node (lf 1543626759) (lf 11879702701) (lf 53332287234073) (lf 3457359)) (node (lf 10182981059645284720658) (lf 8120639541) (lf 133056612303075) (lf 3408255)) (node (lf 10551960966121102950414) (lf 15503794375) (lf 1666395641519685682) (lf 1875998)) (node (lf 12416589993) (lf 114363102478534) (lf 3326235) (lf 119860592590926))) (node (node (lf 1400987) (lf 92487031301390908245950482) (lf 121510733373595) (lf 3244381)) (node (lf 84628054252200188107210760) (lf 1414162721943142426) (lf 127008828350631) (lf 15369109520)) (node (lf 53328528744465) (lf 15638077641) (lf 112434676543674628493180980) (lf 16241279011)) (node (lf 129205167038635) (lf 14027448465) (lf 3211559) (lf 14630748250))) (node (node (lf 43432789811215) (lf 4094074901) (lf 68725987057741) (lf 3178857)) (node (lf 50029859659795) (lf 8389107765) (lf 58830516477995) (lf 10201374744)) (node (lf 1876141) (lf 129207314800843) (lf 1711436585663037500) (lf 102266795671606)) (node (lf 11879686315) (lf 5973385299) (lf 3408183) (lf 1015909))) (node (node (lf 6493974569610265067656) (lf 1396146124410372118) (lf 6375989279) (lf 3539315)) (node (lf 121508719763613) (lf 614467) (lf 15906726093) (lf 10469810204)) (node (lf 127005875364007) (lf 15906480331) (lf 3514795) (lf 12483076154)) (node (lf 1360113478899384334) (lf 16443416725) (lf 3473729) (lf 1360113478899384334)))) (node (node (node (lf 4764917767) (lf 11879686289) (lf 14564368537) (lf 3260753)) (node (lf 116560313417877) (lf 94300641405253634983526424) (lf 893029) (lf 3539327)) (node (lf 2214846493) (lf 5436416071) (lf 134156727894194) (lf 983070)) (node (lf 1400875) (lf 113813011087502) (lf 3408159) (lf 126457662455886))) (node (node (lf 1207006484530069517) (lf 133603213615283) (lf 120960977551514) (lf 3440993)) (node (lf 119307280490633) (lf 103366643826858) (lf 127008761233574) (lf 9664659472)) (node (lf 10805805200) (lf 50033081294923) (lf 66528306077753) (lf 102266258800686)) (node (lf 15772016811) (lf 1728595) (lf 3309867) (lf 15704342624))) (node (node (lf 43433863667727) (lf 12148170901) (lf 105181121517887267174711324) (lf 3391851)) (node (lf 10404369013426366930962) (lf 103916399665309) (lf 1630361895557480490) (lf 133051108442136)) (node (lf 30239724216359) (lf 1053962173398221003) (lf 3162371) (lf 12214599734)) (node (lf 12685025453) (lf 7852466261) (lf 3522871) (lf 15436021862))) (node (node (lf 7674638256168252850312) (lf 101167352135830) (lf 12986944728738600517712) (lf 3375481)) (node (lf 6936696433977169445004) (lf 696397) (lf 1941713) (lf 133051376877596)) (node (lf 126456052433063) (lf 8707854109071898132620) (lf 3162383) (lf 133053390143546)) (node (lf 792729753094504590) (lf 14564253847) (lf 3178821) (lf 792729753094504590)))) (node (node (node (lf 109962438246537) (lf 63225610018867) (lf 51133398278171) (lf 3342675)) (node (lf 30238650343447) (lf 1531963) (lf 1941733) (lf 95667175669776)) (node (lf 2214846481) (lf 7047094345) (lf 68727597867123) (lf 12482723875)) (node (lf 58827831894059) (lf 53331750412305) (lf 3522847) (lf 13825441870))) (node (node (lf 13758734477) (lf 133053390684339) (lf 53332555817037) (lf 3162467)) (node (lf 7969822186296669536392) (lf 1548349) (lf 13282128667113555558440) (lf 10200834072)) (node (lf 417827) (lf 12175328513094859710530) (lf 1693419988130267192) (lf 11677728814)) (node (lf 4094009387) (lf 12470404363979179180050) (lf 3457327) (lf 15435874405))) (node (node (lf 113811198713999) (lf 16443220149) (lf 121510666338460) (lf 3309933)) (node (lf 14698373275) (lf 4094107697) (lf 1062978719843958954) (lf 10469269532)) (node (lf 56628540203047) (lf 7315497035) (lf 3227907) (lf 128655075131446)) (node (lf 8707709976289488486540) (lf 7852433429) (lf 3473723) (lf 15704490090))) (node (node (lf 3422724115) (lf 1515577) (lf 1859683) (lf 3187075)) (node (lf 8117414155484147122316) (lf 1745097) (lf 1908913) (lf 11677319198)) (node (lf 3825606697) (lf 12322848423588720623686) (lf 3277077) (lf 14630469699)) (node (lf 1450033) (lf 14497235094) (lf 3293509) (lf 1450033)))) (node (node (node (lf 1663117) (lf 63225878470707) (lf 12765570287955624935450) (lf 3391835)) (node (lf 12282175639) (lf 32439015923739) (lf 1612345848116297798) (lf 113259361976336)) (node (lf 2214830097) (lf 14564270279) (lf 68727329415221) (lf 786467)) (node (lf 102816082665643) (lf 14027448525) (lf 3260709) (lf 126458467762266))) (node (node (lf 1171471) (lf 7852171315) (lf 68725718605901) (lf 3408231)) (node (lf 17044376608787) (lf 8389107771) (lf 1049465172316979368) (lf 10201096216)) (node (lf 1417385) (lf 13893214411) (lf 68727329366077) (lf 128654538260526)) (node (lf 3288702989) (lf 133605361361107) (lf 3277107) (lf 16241279077))) (node (node (lf 44532435656719) (lf 30239992635415) (lf 6510338127) (lf 3359091)) (node (lf 85837127663781805736280076) (lf 175925887434784) (lf 68726792478797) (lf 10469531676)) (node (lf 88859811120682653817520134) (lf 7315628109) (lf 3326211) (lf 12482797626)) (node (lf 26941189316623) (lf 14295916693) (lf 3350935) (lf 26941189316623))) (node (node (lf 3422773267) (lf 8120639543) (lf 106994141370980030466244642) (lf 3416479)) (node (lf 18144022421519) (lf 1630279) (lf 1990771) (lf 13825064990)) (node (lf 11879653543) (lf 12322848423038629232654) (lf 3490073) (lf 15704342595)) (node (lf 3288702993) (lf 1777753) (lf 3293515) (lf 3288702993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbf23efc3c107e5 0xc741c547e1864a 0x1a1431e47e3871e 0x1636342858c8c7b) (w 0x102436547e58bc2 0x1fa634285e08fcf 0x40a3f5c7e505c1 0x117408d87ed8192)) (q (w 0x1fbe3d2870f0ee2 0x17aa3f8c0230715 0x1f9c3d645eb8ad2 0x159c2f447e78f9e) (w 0x19c23f9c59505c6 0x1fde2f287f58ce6 0x12a23fcc0c90ec9 0x104417e47fb8902))) (q (q (w 0x19c4339862e8ffb 0x14e43ffc4750ce3 0x46c23084749003 0x20162c6862a9007) (w 0x159c346c68d0a99 0x41c404c595100f 0x15ac341854c9017 0x18aa407c66f101b)) (q (w 0x201440148118d0a 0x18ac34286829007 0x11d440ac54d1027 0x206634285d2902f) (w 0x18a42d0481b8c56 0xbcc40ec13d0bee 0x203e4078538903f 0x1294321c5650c85)))) (q (q (q (w 0x208e0c0826e9043 0x16ca401c8030205 0xd1c21445b38fd2 0x209e13b826e904b) (w 0x1f82414c3c10851 0x20b61c6882b86c6 0xbf2417c0250719 0x165a1d0c3a1074a)) (q (w 0x55c0f143a58ad2 0x20ce118826e9063 0x164a41ac231055d 0x9ba41bc5b70cba) (w 0x32408248398122 0xe3a41ec11b1077 0x84217482d905a 0x1184380483f871e))) (q (q (w 0x1194381484188ba 0x792420c8410f32 0x1bdc37d8843832e 0x46c08b86a2908b) (w 0x16f633b85bc908f 0x89e09e82270b32 0xb72424c27f04c1 0x954295484b857e)) (q (w 0xc7419283fa909b 0x21461cf82fc909f 0x1362429c31d0616 0x81c27481f1004a) (w 0x25c08348558346 0x20642f04857822a 0xafc16f82a110b3 0x16dc0f3485b8236))))) (q (q (q (q (w 0x41c2c9885d8aca 0x189c33685f290bf 0x12aa226c44d05e6 0x1f94083486182ce) (w 0x19fc316486385c2 0x186c20648658cfa 0x15ac33d45558aaa 0x219e31986308c37)) (q (w 0x21ae23988698bd2 0x1822303c65d0c0d 0x158c2e446098c66 0x172640284728ac7) (w 0x21b633e867f0bc5 0x1a1430e486f85c2 0x1762438c62b0c3b 0x19fc2ea48738ace))) (q (q (w 0x188a43bc58f10eb 0x34c3b1487390e6 0xc241c3487981a2 0x1a26344854c90f7) (w 0x16da3fec40f0ff9 0x21742f345658aca 0x21f6246853690bb 0x14e243fc6850b89)) (q (w 0x21fc2f048818fee 0x221610982a29107 0x1642443c5670b99 0x221c13348898ac6) (w 0x197434548878b2a 0x79c2dbc54d0b6e 0x16e62b485b89117 0x19f2446c16704e9)))) (q (q (q (w 0x159c2ca488f8cfe 0x15ac2e982a28acf 0x9fc3d9456b8bc2 0x19e42cd45958e9e) (w 0x16fa2e8c13d0ba2 0x156e2cf82290ab6 0x52a2e9c5ef05e5 0x15842d148918f92)) (q (w 0x90c40e4561827a 0x840fa424385e6 0x67c15982af04d2 0x168e24c850e84d3) (w 0x9c157481d8926 0x205423948938562 0xb8244bc703112b 0x84c158489990d2))) (q (q (w 0x227624084d49137 0x180a44fc85d05c1 0x228631586038d0a 0x144a451c67f0c3d) (w 0x181c2c948a58902 0xbcc2aa85f0914f 0xe3401283868aab 0x22ae1a484289153)) (q (w 0x1bca456c16703e9 0x1a0a457c2bf057a 0x1a0e2a682e10fd2 0xa3a3f4c7f3020d) (w 0x1c22147c7c30ba2 0x1c2a2e8c7ad08c2 0x22c638687f388f2 0x1ec4459c4790f5d)))))) (q (q (q (q (q (w 0x23a45ac8b108c2 0x11843d548b7849e 0x126428648b98e0e 0x6ac0f848bb8926) (w 0x13ac27e48bd80b2 0x11043cc48bf873e 0x1362460c6e50f6a 0xa92461c1c903aa)) (q (w 0xb8a462c2c3032e 0x19cc33148c783fa 0x7401180668cc7 0x232e342865e9193) (w 0x23362a4886d05bd 0x171a467c3bb05f9 0x197a468c6610cfe 0x19bc29d461b8c36))) (q (q (w 0x92c12982b08cbf 0x15ae2b582de91a7 0x166446ac6770a9d 0x64c46bc13d0002) (w 0x236e258853691b3 0x14e246ec5190a71 0x145c38748df8812 0x238e33f866091c3)) (q (w 0x18fa472c19703d1 0x1c42330c6610cfe 0x16cc17048e191c2 0x153c00045b383ca) (w 0x145c283454f8aa2 0x16d633f85b48aa3 0x1b42473c3db08b5 0x1d0a474c27d04fe)))) (q (q (q (w 0x1cb2475c771032e 0xbfc1fa48ed84fe 0x23be1d182fc87eb 0x15222b4c5690bb5) (w 0x134a2edc44b0586 0xa0c46f48f1868e 0x23ce0ab84a491bf 0x19ea242c4930909)) (q (w 0x23de15188f59032 0x136a47cc2b50ec9 0x152247dc0270052 0x9426d48fd91ee) (w 0x118437f48ff8046 0x119c381490188be 0xd1c480c9010f12 0x6b40f849039082))) (q (q (w 0x1d3c23086f8920b 0x184433b8598920f 0x118437b4909827a 0x1184385490b8e6e) (w 0x1974328490d8f5e 0x7c22ebc5d70ca3 0x7c2487c1c9039e 0x87c151491182fe)) (q (w 0x24560cb84cc9227 0x175e26685d70549 0x133a48bc67f0c9d 0x15a4150491988f2) (w 0x16d62da864e9237 0x17bc308c6770c21 0x247628b87968c9f 0x10c248fc30507f5))))) (q (q (q (q (w 0x19cc32049218782 0x19ce411816a8c83 0xe2a411c309071d 0xf8417e49238042) (w 0xda442783f7124b 0x24a61828386924f 0x10b2495c31f07ed 0x84c13a492d86ca)) (q (w 0x24c609f8294925f 0x17ba499c67304e9 0x17be179800111aa 0x87610a821d11ad) (w 0x143a46ac2570a55 0x8c413a493588ee 0x24e611882b4926f 0x11c2241c4930905))) (q (q (w 0xbe422c48999132 0xa41c7445788ae 0x24ee1e0842c88b3 0x143249ec3c107ed) (w 0xefc216893f87ca 0x250e1a383869283 0x1a62495c92b07f9 0x251e3968945808a)) (q (w 0x207a2adc55b0279 0xa2c1eb8361038a 0x37c2a4854b050e 0x162433d82df01ba) (w 0x201423841c58bc2 0x10a405e84330206 0x10c21b0c3c11242 0x19fc2c74589925a)))) (q (q (q (w 0xa8c43b8104925b 0x203a4a4c2bf022e 0x2054238494b8a2e 0x25364518686902b) (w 0x10e44a7c54d0836 0xcbc2f7495188ba 0xb2c06181c4865f 0xc7425641c5821e)) (q (w 0xa42144953864e 0x41a4abc42d12ab 0xb7a4acc2631112 0x220416f495b8596) (w 0x13b61b684ec9103 0xfa61f883ef07d1 0x1fb430fc92d0c3d 0x107a496c0c9083e))) (q (q (w 0x14e24aec3350186 0xaba4afc47105b2 0x40a4b0c25104ae 0xc241fe49638182) (w 0x259e21c841e92cb 0x248a488c91103e9 0x21c423849238052 0x177c3004969883a)) (q (w 0xcde00083370abe 0x1bda300c2310a1d 0xcc016496b822a 0x25be0d8893892db) (w 0x25c60b284bd0955 0x11c24b9c39508e9 0x10e43a249758812 0x5aa4bcc81512ef))))))) (q (q (q (q (q (q (w 0x20243f6497b82fe 0x25f631684709013 0x20524bfc6870a99 0x202439749818896) (w 0x10e440a49838dee 0x19f433f8686930b 0x261e2a286878a9a 0x262628a87450872)) (q (w 0x248a2fcc5f905e5 0x6c411882b509de 0x119408a89829317 0x262c39b89838dee) (w 0xfdc048809f0d72 0x201c311498b87c6 0x25a421b83370842 0x157c2ef86170772))) (q (q (w 0x45404a80930002 0xfdc20786b91306 0xf1426087130e62 0x1cbc37b80c908ba) (w 0x27c4c186b8866f 0xcde1b883370122 0xfdc403c09f0d71 0x1cdc19b83ff0812)) (q (w 0x1d0c4c585110462 0x11744c4433789fe 0x17124c1c73709ba 0x45413184711022) (w 0x1d1421c86f7012e 0x1ae4141845d0426 0x144439683ff081e 0x1a2c2a648119306)))) (q (q (q (w 0x18ac1c884728d17 0xfc34289898716 0x46c13189590b8a 0x10e42e2c72d11da) (w 0xfdc04886f70e8a 0x1444109845d1022 0x1cd419b87431306 0xafc39743378e6e)) (q (w 0x118c09489788d0b 0xffc20787370d72 0x15a4347481187e6 0x20424bcc54d054e) (w 0x1cd419b87330616 0xa8c40d8472866f 0x248c39783910586 0x1444185821301ae))) (q (q (w 0x1b6408880bd07e6 0x152a408c6f701a6 0x206e16182a311ea 0x1cdc48588110e89) (w 0x10a421983e107ca 0xc2a19bc3370862 0xf8c408c3f30696 0xcde19b84d10a1a)) (q (w 0x134631a85eb12b5 0x1a3c2e7c5ed0b9d 0x205247ac54d04c6 0x25c411949838252) (w 0x594133872c9317 0x52c25e84ab029a 0x19f433f85c709d2 0x137439d84390a8a))))) (q (q (q (q (w 0x14541fb87370122 0x144c10983e30a52 0xcdc240850d0e8a 0x26362e782668cfb) (w 0x250233ec67d0e69 0x14341f2867d12aa 0x136a19bc3370902 0xfca33ec38b0046)) (q (w 0x139c17e49418616 0xcde39d833712ab 0x9b24c7c3ff07ed 0x5040b5499182d6) (w 0x46c37b499384da 0x265e1de82fc932b 0xcde19b873b09ce 0xbca4ccc30b07f5))) (q (q (w 0x19fc4bf45f38be6 0x19fe15285d58baa 0x107a4cdc0c9054d 0x6c4397499d8192) (w 0x26860138588933f 0x15322fbc5f705e5 0x1fc426c49a388ca 0x144c128852a8fe3)) (q (w 0x23b416f49a58a1a 0x26a61cf87f0934f 0x1cec17e8337067a 0x26b64ca88149357) (w 0x26ac39b894107fe 0x1d1439b845d0872 0xdec45084729357 0x268426c49af808e)))) (q (q (q (w 0x1cec17e8341066e 0xbca4d0c9ab0e6a 0x98c396464f8c9e 0x188e31986229357) (w 0x10c24d8c0d70861 0x25e439749b3804e 0x10c40c780bd0556 0x267a155c21309b2)) (q (w 0x18d42f685970fda 0x1a5c21c811908e6 0x10a41a389408b2f 0x13462688470933f) (w 0x13544dac02b09a5 0x17562ea82a2936f 0x24404f85c50ded 0x176415f82a08b8b))) (q (q (w 0x102423786310c66 0xe2c1c885c50d72 0x63c0d880230e5e 0x25041fb881109b2) (w 0x84c39b8743066e 0x4a44c245c58a22 0x17141ff87fd0d72 0x10e44d082f90e76)) (q (w 0xe9c2cb45c58e6e 0x1364011838b0722 0x165e048834b0dee 0x18c6476828d100d) (w 0xf8c4a0859707ed 0x268419b87370b8a 0x17163fb82de8b2f 0x10a22cbc5970e89)))))) (q (q (q (q (q (w 0x1cd44a083e1069a 0xaaa3fbc9a10b2e 0x1cd419b87f7068e 0x267a155c5110b2e) (w 0x1cd415583e307ca 0xaae48589a10b2e 0x10e44d1881308e5 0x15344a6841c8b2f)) (q (w 0x201e18483f28fef 0x204644e84811369 0x412155c3370556 0x12644264813808e) (w 0x14ae24c852a909b 0x235225fc495097d 0x4d40cd48d587ca 0x12de24684b68337))) (q (q (w 0xc0a293c4910a4d 0xb9c19c430385ca 0x67609a819c8673 0x149225cc48d0971) (w 0x4dc11445258922 0x89609b82248453 0x138a272c48f09c9 0xba41db44e3891e)) (q (w 0xee617483b8876f 0x57a0ccc1350331 0x4cc0ae415f8266 0x11f609c847c82bb) (w 0x11fa23dc13908f5 0x118442b447f8272 0x1fb623287ec90af 0x20f24a6c45d12cd)))) (q (q (q (w 0x4dc113483d88c2 0xa3e394828e844f 0xcba46cc13511b1 0x11744c2432f85ce) (w 0x200e230880292cf 0x165a4b4c45d12d1 0x1574000459788c2 0x157e2af80008abb)) (q (w 0x22a9c5530001 0x156400045578aae 0x15662cc813c8003 0x4f22ccc59b0279) (w 0x167c09e459b8b3a 0x4f62d0813c8b3b 0xbca2cfc5f105e5 0x1a3c2a642f38bea))) (q (q (w 0x15ce32e85728a9b 0x162a2bfc6330afd 0x17b42c0458b8c66 0x168633b86368b03) (w 0x16922b7c6770add 0x19dc2d545a58cee 0x154e33c85528b57 0x167a2ccc6790b31)) (q (w 0x19b42ab459f8cf2 0x166e336859a8aaf 0x183a2f6c66d0be5 0x196c00045f18cb6) (w 0x167632d859c8003 0x1612179c65b05e5 0x18a42ff45858c52 0x17d631486148be7))))) (q (q (q (q (w 0x17da2aec6290ab9 0x177c2c345f78c52 0x16c62ef85b08b0f 0x157a2e1c5df0b85) (w 0xbac23e455f8bbe 0x11ee175847a88fb 0x11f223fc2eb08fd 0x122c23d447d8916)) (q (w 0x11fe245847e88f7 0x2352243c493090d 0x119449645df8932 0xaac39d89968bff) (w 0x185615e82de8c1f 0x18a625984b5103d 0x1702319c80d0bc1 0xf6c49f46378aba))) (q (q (w 0x143c1ee85128cb7 0xdfc45381048cbb 0x19de16485608cdb 0x158233cc3091151) (w 0x18cc171468f82f6 0x24b61d7851091ab 0x209a49ac2131269 0x35439748278426)) (q (w 0x256c16f86d9057e 0x2f41d7842c927f 0x1a342b38102930b 0x267e2f582de932f) (w 0xdfa4d0c63305bd 0x14042a449a38c0e 0xb2c43785488a03 0x1bda437c5170882)))) (q (q (q (w 0x2441fd49b58206 0x26ee33c87329373 0x195a41cc2131071 0x70c4dec4e30bee) (w 0x166432484b6937f 0x2444cb86f69383 0x24fc13b88ed04de 0x23b605e880d0bc2)) (q (w 0xcb449fc0bd085d 0x27161d783f69387 0x253a4e3c64f0771 0x2c181494f866a) (w 0x5f60be84b69393 0x1bda4e5c80f0a6a 0x107c1bd847301fa 0x1a34451860910ce))) (q (q (w 0x106a4e6c33512fe 0x12041d784d3065a 0x158432c49cf8556 0xddc2fd89c88cb3) (w 0x1014234859f06f6 0x274e09482de93a3 0x11d24eac88f0a89 0xf0c1f949d7932a)) (q (w 0x15240e184e293b3 0x195427149db8a8a 0x15241c989be89c7 0x265428b84730a8a) (w 0x223c39887390e8a 0x1d0c200840512fe 0xc1c25d84a893bb 0xdfc026855e93bf)))))))) (q (q (q (q (q (q (q (w 0x1cc41f986f705fe 0x27341c985f90e26 0xcd44a783af076a 0xffc202840113ba) (w 0x219c30487310e72 0x15224eec7430d1a 0x27743a2851712be 0x25fc43387f5111e)) (q (w 0x257e3a1868d0d12 0x257a4eec09f02d1 0x184c1dc495f92ee 0xbcc37b80c713c3) (w 0x27344518393083e 0x1ce419a894f12fe 0x12044ef49cd8e62 0x279604083b893c7))) (q (q (w 0x106a4f3c9e3066d 0xdda4f2c94d13ca 0x127a4e4c37b1392 0x18e44f2847f06e6) (w 0xe4c17985f70c26 0x219c2a284730a5a 0x1a3432088a3111e 0x279c39e868912fe)) (q (w 0x1d04398873909ba 0x101420089cd0e7e 0x13f40fb82e293cf 0xdcc24f84b10a66) (w 0x11cc39e839106e7 0x19044518867139e 0x25fc34689510bd6 0xaac1d7854d0d12)))) (q (q (q (w 0xd442fb863908fe 0x1cec15583bd05fa 0x1cfc3a087310e72 0x279c2028401139a) (w 0x184c1b989e4939f 0x11cc1c8839305e6 0x17ac32088a310ce 0x1534344897f0d1a)) (q (w 0x278c4db873d08ee 0x273439f89e7139e 0x10143a087310e72 0x1d0c3a289950802) (w 0x26921b9c9ad12be 0x1204269495f8902 0xdce4bb8372939b 0x14324bbc30707f5))) (q (q (w 0x27961f189cf877a 0x12b24f3c09f07f5 0x1fd44e549e9860e 0x272e2cf86490d12) (w 0x5f629a817d0a71 0x5f24f5c25b0449 0x113a324c59f0c92 0xeda227c5ed0c4e)) (q (w 0x189e28285030106 0x27b6273834109a5 0x275a4f7c0d3085d 0x1ce428b89cb072a) (w 0x126c34688670e62 0x275e1e089569397 0x10cc3a189cb0e82 0x110c22383730e6a))))) (q (q (q (q (w 0x151c0e082e09397 0x11ac143813d0592 0xdda235c7130e72 0x189c24e84790672) (w 0x174c2fe861108d6 0x12d425985ed0bee 0x1ce44a585170a6a 0x198c2a685eb0e62)) (q (w 0x25fc44786890fea 0x110c223868d0c12 0x127621989d688d7 0x1d0c4e5846b0e79) (w 0xdcc39a849d0e82 0xcb44f7446b8e8a 0x1004398873913a2 0xd344f745fd8866))) (q (q (w 0x17f423c873f1397 0x1b6422387350866 0x198c30486270896 0x174c30886890d1a) (w 0x1cc439c84470a2e 0x26d22fec401080a 0x17f43a249b58122 0x11ae1b9874308d6)) (q (w 0x13222fec2ff07f5 0x1d024e8c35f06aa 0x1cd421989d708d6 0x34c22d446b86e6) (w 0x11ac4d649f19242 0x15244328470935b 0xb7c434847090cb 0xb0c10f88fc93e7)))) (q (q (q (w 0x34c06b86d90e5e 0xd343968431017a 0x1ae41ff83f7013e 0x189a47ec5170812) (w 0x184423d89db0c36 0x17dc2e986390cae 0xeac08c86968c37 0x219c19584730dee)) (q (w 0x27c0b48665002a 0x11dc1fd84ad0a06 0xbf44ef83070976 0xeec30d83510726) (w 0x1cec26088fd075e 0x10141ff87310e72 0x102435c87350802 0x1b6200ac49b0a2e))) (q (q (w 0xbf42a78451017e 0xdfc2168589009a 0x26d417f86f7017a 0x1cc439d83f707e6) (w 0x1a12195c3ff0e26 0x141c10988ed0562 0xe9428b832b075e 0x182434486630a9a)) (q (w 0x272423682b70d1a 0x17ec30886270986 0x152426f859f0ba6 0x198c44786090a8a) (w 0x277c344897f0d1a 0x126c00a873f090e 0x101439a87310e72 0x563a085170802)))))) (q (q (q (q (q (w 0x151426e834d09a5 0x193c313446d8a2e 0x1cfc23c84df0987 0x198c447854508da) (w 0x1cf4242868912fe 0x1ce43a08517002a 0x100420287350e62 0xbd417b89f0802b)) (q (w 0x11b61e082ab069a 0x11cc08383750655 0xffc37b83f70122 0x151426f85d3132a) (w 0x100420287310e72 0x25fc447854d074a 0xc1c34688670c12 0x23d2195c3ff07e6))) (q (q (w 0x145429885110426 0x120c32d89a48b3f 0x11b439f859f0656 0xfdc048809f0e5a) (w 0x1cec00a83c113ae 0xdcc39a83ff08d6 0x1d0c4d684090d72 0x34c49040158e8a)) (q (w 0xdce1a6842e8657 0x264a0c6c0110319 0x14aa235c52b109a 0x93411a446d84ae) (w 0x40a11ac2b50566 0xa0c131459f8b92 0x84c11882838e5a 0x195e01582b28c37)))) (q (q (q (w 0x6c4332c0d10565 0x1a5e2f082e28d0b 0x152236cc2bf0d05 0x11040e247138a62) (w 0x5600a8736838b 0x224a476c6870a91 0x2444e248fd8462 0x84c1d785069327)) (q (w 0x26d6118826c935b 0xbf24e4c4470bf1 0x66a4edc45308a2 0x12aa2d6c59b0b5a) (w 0x92c11b49f182d2 0xb8a4fac27504e6 0xf6441549f784ee 0xf841b487e09057))) (q (q (w 0x27e615f82de8fc3 0x140a4fdc2bf05c1 0x2e24fec6890cc6 0x8ac13749ff8022) (w 0x226615f88989403 0x24fa501c36905f9 0x8c4158493f8866 0x26461188990940b)) (q (w 0x2092503c3090951 0x16642dd4a0987b2 0xd2c1c742038406 0x8c26b459980aa) (w 0xebc20d832d071e 0xe0426945bb87e6 0x11cc315861d0b76 0xe061c880150e66))))) (q (q (q (q (w 0xe0431684dd13a9 0x20921c0c39108e6 0x21ea1eec3e507ba 0xe4444a45bb905e) (w 0x282e12b82b093ab 0x1412506c9db085d 0x19f2507c51f042e 0x145c1c0467d8696)) (q (w 0x28261f08a088703 0x26544ea80151375 0xffc1c0867c9377 0x1d144dd8485102a) (w 0x543998735132a 0xe063a187410e6e 0xbf41dd8a09100d 0x1cec43d839f0746))) (q (q (w 0x543998381068e 0x134c277867c9377 0xe041a389bb090a 0x10ba1c0c0150e66) (w 0x28461a389bb9246 0x10241fd89dd0d71 0x145c2a449dd87fe 0x281c27a86789427)) (q (w 0x2856338847089eb 0x121c00a84f50e65 0x224c39744f58702 0x141415b82bf0426) (w 0x19ec3a285170a92 0x11e43448663101a 0xe0439f84f50e7a 0x12821c0c7410e86)))) (q (q (q (w 0x89a27ac4b502a6 0xcb41c54a178476 0x286e18282aa9433 0x149250ec2ff093d) (w 0x2492292c5f70cd6 0x25ac1b0466b86ca 0x27c35c83490dee 0xd8604880150e66)) (q (w 0x287e02a834b0715 0x19ce1188673126d 0x1bda50dca1b07e5 0xcfc1c5803f1076) (w 0xaac1f583869443 0xcf41c342ab867a 0x28961cf88ee9447 0xbf2510c39f1441))) (q (q (w 0xef439d83371352 0xe8c49443379436 0x26a619f887a9253 0x120c4d283eb1151) (w 0xbd417c82ab1352 0x5439983810e76 0x1ae44b588148557 0x1cdc39d82ab0ffa)) (q (w 0x1fb437b42ab87fe 0xa0a37bc9650122 0x1cbc37b873506c2 0x84c4b280910c36) (w 0x25ac28685110906 0xef41f183a50b9e 0xbf430786350d72 0xe7c1d1846f0ffa))))))) (q (q (q (q (q (q (w 0x1cdc39d82ab0722 0x1d0c00a87330702 0x137427e428387fe 0x19e41de8a248557) (w 0xf8e39d8361900e 0x183a30dc3051151 0x186a19bc337067a 0xcde19b860f8746)) (q (w 0x27c31882131355 0x18c61fb85130122 0xad415b8231134d 0x1cbc1c580230566) (w 0x1cd45108923067e 0x18c41de83c105fa 0x11cc20483910d72 0x158c241873b08e2))) (q (q (w 0x15341d285eb0d12 0xf8c19b880d0c56 0x183c4ca80150e66 0x1cdc14180150e66) (w 0x892141c7430702 0x63c26743378b7e 0x14d41c887fe8703 0x12bc25e89dc87c7)) (q (w 0x233a318c309140e 0x20941d1c39f0746 0x1cd4219873b1422 0x1ccc39b82830872) (w 0x145c1f146b9802a 0x281c25887430cf2 0x189c18b864e87c7 0x11d43a185170a6a)))) (q (q (q (w 0x25fc315866f11c6 0xf8c39e8479101a 0x111c22187310e72 0x1d1439b82830872) (w 0xf8e00a87330e7e 0x130a318c6310e85 0x238c3a18517080a 0x18c439e847912fe)) (q (w 0x110c398873907c6 0x1cdc1418439088e 0x1cfc3a280150e66 0x14d418b8648802b) (w 0x1ae4243801487c7 0x1cd424e87450e82 0x1cdc14187450872 0xa0e1ec83c2802b))) (q (q (w 0x5a224ec021071d 0xdac17e44c382fe 0x1cdc4ca80148c63 0x192628b8880802b) (w 0xfca327c8730549 0x25c4ac46b98846 0x136427881f08def 0x1cce21c88988e5f)) (q (w 0x90a39bc1ab0565 0x5dc0df835d07a2 0x1be2121c0df01ba 0x112c26843d18236) (w 0x1ce6146875a89a3 0x27ea39dc1ad0569 0x136a39ec43910d6 0xb0c2a5473f8902))))) (q (q (q (q (w 0x21ae0d882b48fff 0x21ce02a83a70715 0x27ca440c0590715 0x52a44cc409051a) (w 0xb7a467c2d1059e 0x15224b5c287058e 0x265616382df048a 0x269e0fc81fb0ab1)) (q (w 0xb7a4d4c0c70ab9 0x4f24d5c2b9050a 0xad24eec1f903f6 0x52a4f9c2b3049a) (w 0x145c2814a118ea6 0x7ae0f584c29437 0x7c2261c20d03e1 0x12044f24a2189e6))) (q (q (w 0x289e10381f093cb 0x7d2514c059071d 0x12aa515c91102da 0x21c420d4a2d82c6) (w 0xcc42664a2f88e2 0x28c60b181ec8663 0x28ce06184650209 0x21041f880210861)) (q (w 0xa5251ac901070a 0xb5409f80170166 0x22dc11b82b3025e 0x241c13982750496) (w 0xf6c4ed83eb02ae 0x248421784311216 0x8c02a802100b2 0xc140a688411172)))) (q (q (q (w 0x240418485d1070a 0xc2424e4017946a 0x23da24ec901070b 0x23de288854b0426) (w 0x10b2483c4311081 0x79a51ac2fd07c2 0x842154a37829a 0xd241c3838f0fc2)) (q (w 0x210448088b91473 0x15a44624a3b87e6 0x7c42ed890b0d02 0x196c38684fb11c2) (w 0x841b486fb05fa 0x2f449180d7004e 0x22e44ed86d5120e 0x243438887031082))) (q (q (w 0x28ec182849b0906 0x210448088ab1202 0x176e48088410692 0x238425286610a05) (w 0x22d438683af002e 0x214c1c582ff0782 0xc1417e833f0936 0x22e442085db0776)) (q (w 0xd241c346619202 0x198451289011082 0x176c1dd89011172 0x16e451b45db9082) (w 0xbf41b5867c8cc3 0x240426988b9060a 0x24a417e49079206 0x241c4a1836b146f)))))) (q (q (q (q (q (w 0xf041dd848509a6 0x240c42089011172 0x250c3f083f2920f 0xb0c47b4943904a) (w 0x136437d848509ba 0xf7401380d709b6 0x2f4219836905fa 0x276c36a89030862)) (q (w 0x24044128943060a 0x10c449188b91082 0x1c442ed8903120e 0x176e24d88411202) (w 0x22e447bca39100d 0xd2442049438612 0xda451b4a3d9202 0x127445c887b085e))) (q (q (w 0x176c3848a3d1082 0xeec47b449d9202 0x176c3848309093a 0x127642089011172) (w 0x176e42089431201 0x10a447bc3691245 0x24044a1c33b0b12 0x137440d4a379082)) (q (w 0x9c06b84d90eca 0x144405e86e50426 0x24843da843308a2 0x2104481882507ba) (w 0x28ec1828a3705fa 0x127423088b91202 0x120c32d88aa87bb 0x22e451b82fd07ba)))) (q (q (q (w 0x28ec18285db1082 0xb0c37243dd9202 0x206e21984510a92 0x30421584510dc9) (w 0x12d44844a37817a 0x127c31381950432 0x18f446582a50546 0x1a0433d82c30ad2)) (q (w 0x1054228881b0dca 0x118438f87a91082 0x22ac28b83c5093a 0x26c43b28a370f66) (w 0x243445a83490f6a 0xbfc2ed85d11082 0xf743d889011476 0x136a31ec49d08c2))) (q (q (w 0x210431e89031366 0xf762ed83dd090a 0xc141ee894305f9 0x240442088b91476) (w 0x176e0ed84ca87bb 0x18f61c3892910a1 0xeec17e839f1201 0x26ec45c884107ba)) (q (w 0x20fa40dc8411202 0x2104480881b060a 0x206e42089010692 0x63c0cb821311f1) (w 0x16e447181e90a12 0xebc25086450c7e 0x243440d84250f62 0x12742308907116a))))) (q (q (q (q (w 0x174442083dd0782 0x79c0fb84fc884b 0x191421285b90962 0xbf4252890b06da) (w 0xc1401f801700b2 0x22d41c3838b05fe 0x22e443d85d1120e 0x108c1dd83c11202)) (q (w 0x5e42083dd1036 0xeec40d836911dd 0x5c45c884107ba 0x162451a40179202) (w 0x108e12682d487bb 0xf6c5014425839e 0x127618e8431085e 0x144c28682510465))) (q (q (w 0x18fe0138a2a8ba3 0x19161c6882b07f5 0x1ed240dc4e10a8d 0xc7c185482b857e) (w 0x144a41fc3fd07ee 0x94428948418782 0x235a428c3c10a1a 0x8cc28948b5836e)) (q (w 0x8d245cc3c110a2 0x59c13948ef8356 0x12bc0c2816891f3 0x47c17041698952) (w 0xe9c491411f857a 0x7f41d386a28953 0x240e23b84ce9203 0x12ba2dac5b50999)))) (q (q (q (w 0x12741c549078612 0xc1c17e449d871e 0x242e18481689213 0x5040c0823704dd) (w 0x235a486c9f502d6 0x140a0a8c15902a2 0x16ac2ac494388f2 0x26ee47185069367)) (q (w 0x982501c5b903c5 0x281c3dc4a35843e 0x259251bc493092a 0x191618488230c8a) (w 0xfae1ec83eb1059 0x28ee175848b11ad 0xfea51ec3090959 0xf72190c3290642))) (q (q (w 0xf761fe83f7060e 0x186a51fc3ff07f5 0x7f44fd461b909e 0x28661c88a189483) (w 0x24ba521c1570f59 0xd9c26d492f829a 0x13c34a4a4589aa 0x11434f4a478092)) (q (w 0x202a523ca470dfe 0x290c3a74a49809e 0x292e1e0850c9487 0x1d8437f80c10dc1) (w 0x293e06086e4949b 0x1532528c4e909a9 0x294e15f891b9236 0x29560cc855d0b5d))))))))) (q (q (q (q (q (q (q (q (w 0x7c252bc7c10295 0x296e1598a598042 0x296252ec7070295 0x19744264a5f840e) (w 0x285429c484d8a1e 0x298624084aa942b 0x7b2531c253055d 0xaca532c1870302)) (q (w 0x298a0cfc19f121e 0x10ec3794a638496 0x10243594a678872 0x10243614a698de2) (w 0xc8425f4a6b8f4a 0x1d9421d86dc94db 0x29c6301837a94df 0x11f62b0863b08f9))) (q (q (w 0xdfa31dc33506ed 0x268c3104a7385fe 0x1e9a310c41b05fe 0x268e53386e30896) (w 0x1f42533c91d0f25 0x145c28d872b0c52 0x145c3564a75891a 0x11e43aa4a778d62)) (q (w 0x29ee012892094f3 0x24b253ec1ad09b5 0x268c460492d8a2a 0x29fe05083f69183) (w 0x2a060d5805303e1 0x2a0e105820714b9 0xabc15a81cf14b1 0x2a1e0d18a50950b)))) (q (q (q (w 0x7ca1d6c2f90759 0x61c0c08a650046 0x83c1088a5c9513 0x2ce00980b29517) (w 0x27ae11d807b13d5 0xcd4346860906f5 0xfc0f84a8d88c6 0x260e00b8982951f)) (q (w 0xbf2548c335083d 0x35421643ab8756 0x1cce00b87329527 0x1c0254ac1970995) (w 0xe7c5114a978872 0xca418f87fa9533 0x1b5415b80f68653 0x6c44c58a5c9537))) (q (q (w 0x12044e684db039a 0x2a7625e84fc9317 0x15142a384411535 0x14541f3880d0cf6) (w 0xa41de850d0e22 0xd343808463003e 0x137418382fd0cb6 0x1c1c01584d5148a)) (q (w 0xf9e18486ff0902 0xef428685291315 0x9ba4c5c4810cba 0x262c4aa4a9b909a) (w 0xc1c1f389cd0e0e 0x139c25d82fc87cf 0x2974116865d12ab 0x6bc0d489cd02d2))))) (q (q (q (q (w 0x12bc0c287070056 0x6a61f387fb0902 0x5a24c5c5bd0ab1 0x14a44e7416983b2) (w 0x1c1c528895514ba 0xf9c3fd84af030a 0x61624081a909aa 0x23520d4c3470715)) (q (w 0x1a2a1f3c12904fa 0x1ad23fdc4791042 0xcd43eb48218812 0x7cc01181ec92ab) (w 0x2a7e0c2870c939f 0x248c01384fb03e1 0x10cc21688c09543 0x1a5409587029547))) (q (q (w 0x13c3a54847908e 0x13b624b84ec954b 0x289a4cec4651339 0x118c4ae41a38346) (w 0x204e233881292bb 0x1a32232c4651075 0x4e451d483b88c2 0x269645d89a4944f)) (q (w 0x14924e3c2e9138d 0x4d452a45258922 0x1cf622e873c9477 0x18a20a8c13302a1) (w 0x146453a4629891a 0x253e231894e94ab 0x14244cc1291131 0x143a2b8c5570ae2)))) (q (q (q (w 0x10b253ac65d0a56 0x11e42504aa78866 0x2aae1a3849c9553 0x2ab63cb83970d61) (w 0x2abe34983970dc1 0x2962558c24d04dd 0x142c2424ab3804e 0x2ade04f86b4956b)) (q (w 0x133a55cc7c50295 0x27c1374abb866a 0x2136118884c957b 0x26d453a81650905) (w 0x145c3e44abf8462 0x2b060a587c50f82 0x52a561c4930295 0x16742ee4ac58456))) (q (q (w 0x177628b875a8b3b 0x157a05fc0bf0abd 0xd344d84ac7812a 0xacc1688ac49593) (w 0x8ac1564acb856a 0xbc0704acd859e 0x27262b089c8805f 0xfdc1fe831f1249)) (q (w 0x2b360688acc924b 0x9b2567c22b05a9 0xebc5534ad182ce 0x8c015838a954f) (w 0x9cc0b28ac495a7 0x1a1c5094ad584de 0x107449685488d0f 0x2034311867b125b)))))) (q (q (q (q (q (w 0x2a9c2834ad78d1a 0x1c340c2870a95b3 0x2b6e10f8262830b 0x29965318a651585) (w 0xdfa505ca0b0c01 0x248256ec68d0c12 0xb7256fc0270056 0x1ef40a5485d90ba)) (q (w 0x2b8e06086e295c3 0x16d60cb85b51085 0x1e622ebc1970bad 0xbf2572c789066a) (w 0x3245714ae78752 0x5340c781ec95c7 0x2bae204881495d3 0x2bb600b87650d7a))) (q (q (w 0x5c3d88aeb0d9d 0x48408e869095d7 0x48606186dc823b 0x2bbe0ab80970d95) (w 0x52a578c7ab0295 0x280c2a64af38f72 0x1d6c0ab87ce9407 0x1624492842c95eb)) (q (w 0xc943ef4af78782 0x119c3364325863a 0x136c55a82b48cdb 0x2ad64d880d70362) (w 0x212425085151269 0x1fd42b186410a6e 0x2be61a084d8926b 0x1e2257dc4f109a9)))) (q (q (q (w 0xec22a4afd809e 0x235257fc0f301de 0x51449848d584fe 0x24c6327841e828b) (w 0x2122580c43301e9 0x7042a34b038b9e 0x2c1e22185f6960b 0x19da584c28d13a5)) (q (w 0x14844e34677858e 0x150c4ea84fc9617 0x17e22a1c01709ba 0x136a4eac4470886) (w 0x6740f14b0d869a 0x25ce2028972961f 0x11f2583c447160d 0x28b223ec5170a46))) (q (q (w 0x340ae4a2d897a 0x2c4603d822882bb 0x271a542c1ab1509 0xcc0774b138102) (w 0x2c5e0d781f0962b 0x19442654b1991fe 0x2c7602c81f09637 0xd3455a4b1f835e)) (q (w 0x19ec3898814956b 0x25cc2b089d5101a 0x2034315896b05be 0x150a590c80d0bc2) (w 0x2034337853f11b6 0xd241c54543802e 0x166c27148db80aa 0x118408d89a089c7))))) (q (q (q (q (w 0x2c8e0fb884a8b37 0x2c96273833d09b1 0x225257cc4e715f1 0x228c4964b27872e) (w 0x2c1c09e492d911e 0x2cae04d854e9653 0x17ba0f7c18f03dd 0xf5c0398007062a)) (q (w 0x11c4239854906ba 0x37c06e81050206 0x162c2b388670cf6 0x112c15185d91032) (w 0x1ce23082c30182 0x128425283130971 0x37e23f84f481bb 0x15641aec0c50a9d))) (q (q (w 0x2cae04c8b2a965b 0x246a597c40508dd 0x168423d491b832e 0x2cce2f082dc9663) (w 0x4f423d851b0a09 0x12c2ae4b358c72 0x2ce60c881e2966f 0x2cee21c80c91259)) (q (w 0x136c47f80270939 0x2cfe58389dc967b 0x221606488851675 0x89c0a881fb03c5) (w 0xeae1d483aa83c7 0x8fc4de81970541 0xd6c1e785250276 0x2064447854b0a92)))) (q (q (q (w 0x1ccc2f085e3062a 0x10e415f82e10e7a 0xa8403f8a168277 0x59c4e74733854a) (w 0x285e23c85088e7b 0x149a59dc4331129 0x149e29b853b079e 0x3d232cc65909c9)) (q (w 0x193406e4b41825a 0x934129826c9687 0x2d16027846484db 0xb4a5a3cb3713b9) (w 0x145c3794b498116 0x9fc36d4b4b8dde 0x18de31b8228969b 0x2d3e3ee84390f49))) (q (q (w 0x19925a8c9a90279 0xadc3414b538356 0x155c2c180ce96ab 0x41c41b81e896af) (w 0x2d662ae89dc906f 0x5340ef81f30029 0x18da5adc1f7007e 0xb8a5aec13700fe)) (q (w 0x16741664b5f8402 0x167602c8910859b 0x218a5b0c4390a91 0xb2c3704b63808a) (w 0x2d9e13c855896cb 0x2d8a5abc04d16ad 0x11c4054b6383fa 0x10e41cb878696d3))))))) (q (q (q (q (q (q (w 0x23b25b5c47108ea 0x2a9437c48ed8872 0x23a439c86ba954b 0x2db602781068e73) (w 0x17ba445c1571115 0xed41e383530096 0xe9420e841f1466 0x153440a88a3062a)) (q (w 0x30c21d897f112a 0x1eec3bf872516df 0x1f025b8c7d30dda 0x10e435048bb9176) (w 0x2a5c3884b738d62 0x165e1cb8596952f 0x111622484450bf1 0x1dfa1fcca7307f1))) (q (q (w 0x11261748777129e 0x28ca330c66104e5 0xa2c33b4a33874a 0x2dd6165868694e7) (w 0x19825bbcaad1129 0x1986405854d0122 0x11925bcc2130ba9 0x1b6433f856703ba)) (q (w 0x2dee06482bf0d1a 0x2df6248848d0a69 0xa1c14582bb0279 0x9dc1394b7f8bee) (w 0xa740f24b81829a 0x79c5c082e2853b 0x2e0e1098abc9703 0x1c3c37c827f1341)))) (q (q (q (w 0x2e160c781e89343 0x15142a4835b137d 0x228c1a9841e937f 0x2e1e21b897f112a) (w 0x27525c4c39100e1 0x9440a54b8b8cee 0x2e3615b81d684a3 0x3c25c7c0c90e8d)) (q (w 0xdba5a4c0f51692 0x2340784b918052 0x22c0584b9388a2 0x23ae47587d48163) (w 0x2724ffc29313fd 0x2cac4d345798af2 0xa441168abc972b 0x2e660198068972f))) (q (q (w 0xe40d384e903ad 0x2e465c880f49737 0x3325cec21f0ba9 0x204066c5570b06) (w 0x48c09586928aaf 0x2e7e23b84a48b07 0x2972597c395165d 0x1bc25d0c2d1059e)) (q (w 0x9fc3ca4b4d969a 0x9fc55c4ba38e96 0x19542724a119422 0x1c743bb881e974b) (w 0x60c0b54ba78f36 0x1f5c21c87a08307 0x157c5c385f89753 0x3fe02580ff0202))))) (q (q (q (q (w 0x25724cdc1971335 0x71c0a54bab8876 0x2eb60ab8aa8838f 0x2eac0888a330c49) (w 0x1c3c06088c49467 0x2ebe3b887dd0de2 0x2ec63b984650e21 0x2ece3b0804f0df5)) (q (w 0xee25dac11112c5 0x4343724bb78c22 0x46c09486b4821b 0x1b0420487949773) (w 0x2ef620487709777 0xe5c35784090d21 0x2efe23884731776 0x47435981270d25))) (q (q (w 0x1b4c20487dc823b 0x2ef65de86bc824f 0x1e5a5e0c44b0de1 0x2ab25e1c6e10896) (w 0x2f1623a84710872 0x2f1e5df8439024d 0x2f125e0cbc10fb9 0x25bc2414bc7978e)) (q (w 0x292452689969793 0x1e9c5358b6a9797 0x2f365df8bc716e6 0x1e9a5e7c3650059) (w 0x129c1fe4bb19762 0x1dcc06487a697a3 0x2ef45da8a6897a7 0x2f561b48454976b)))) (q (q (q (w 0x11435080c90d35 0x1f525ebc1070206 0x34c2154baf975e 0x1e4c1cb86ac97b3) (w 0x1e4c4a5879697b7 0x1dcc0cb87d697bb 0x2f8628b854697bf 0x29c25eeca4917b9)) (q (w 0xfea538c62b072e 0x6c426d4be38612 0x197e406865e97cb 0x13c5d980c90f0d) (w 0x104a5f3c1070206 0xc7e1fb83fd063e 0x1d8a537ca6f0ec5 0x1a1a5f4c6dd0186))) (q (q (w 0xf7c45b4beb8872 0x27c55e83f7016a 0x2fb604f89fe916f 0x1b8a195c34d0655) (w 0x1e825f7c9630fda 0x112c5574bf196e2 0x2abe40a8817155a 0x2efc093844b14d1)) (q (w 0x2034315811d155e 0x2efe5768770823b 0x18ea5f9c62b1799 0x8ac505463b88c6) (w 0x25ce22f89729417 0x2ac25cdc20f1735 0x123c4de4ab184a6 0x11f609c847c937b)))))) (q (q (q (q (q (w 0x2d8a271c48f09c5 0x123c32c4b63822e 0x1186230859e8cb3 0x872039c11100e5) (w 0x119c524421d826e 0x167e0a08abe88cf 0x2212524c46315b9 0x11745b7488588ba)) (q (w 0x1436240850c957f 0x2cba550c0591541 0xb445cd445f88be 0x118e2318a9095bb) (w 0x23b223ec49108f9 0x48c268445d88ba 0x23b60888abe89a3 0xeb2548c39706f5))) (q (q (w 0x7340a543ad85ee 0xcde0008336839b 0x160c351810d0e05 0x1d944c086dc821b) (w 0x1143304abf8ee6 0x26e617f89b88cc3 0xa8a597ca690dc9 0x2e6e1618b6f8182)) (q (w 0x20fa5fac3ff1389 0x202c048826f135a 0x26b64bf88e3148e 0xf044ab865b1349) (w 0x2116422870a97ef 0x127a5fcc03706dd 0x258c23c80910bfa 0x2cbc35a86cf0d9a)))) (q (q (q (w 0x24bc25245fd87fe 0xfec1d782ff0a12 0x2cbe23c892f87ee 0x29ea5fdc161139d) (w 0x29ee56f81f114b2 0x29d258bc053162d 0x25bc5fec4831416 0xcc5a04bff8462)) (q (w 0x19dc4ee86829683 0x300640a89d5160e 0x2cba601c2b70559 0x3445ff4b2f813e) (w 0x3016091811b0daa 0x301e16f82bf0edd 0x2832604c5310a2e 0xcc0364c0b81a6))) (q (q (w 0x303e0968053181b 0x1acc36188ed0d9d 0x1b1c35b86bf0d6a 0x1e7c47687cc9823) (w 0x1df43db87090dd6 0xadc2d948ed8e46 0x304e15a82b1031e 0x166a60ac0d10da9)) (q (w 0x20243cf4c17856e 0x243260cc76b0e12 0x60c0354c1b89fe 0x2ed435a418392f6) (w 0x29aa4bdc091013e 0x27c35a8bbd0fda 0x28c18f4bb58122 0x15ec1dc809d078a))))) (q (q (q (q (w 0x1f42af80010c2e 0xe943f68465000e 0x11c44b48635075e 0x6bc586409d8192) (w 0x2444cb8ab68773 0x48c08d86d48af7 0x93c0858b150247 0x1bfa126c237049a)) (q (w 0x7dc4e749698236 0x2c5608d8708961b 0x18a260ec0d10245 0x2c244d5865f0576) (w 0x307e40685e1051a 0xe6c3418b7f05c5 0x18640685e100c2 0x4b45bfc01300d1))) (q (q (w 0x18d41d287ee9843 0x1ca404e84710122 0x1c3c3d287710f06 0x187419f8988813b) (w 0xef4182841d05fa 0x1fbe1fb83fb075e 0x2442ff8a1908c1 0x1f1404e83ff0fde)) (q (w 0x1e943b8870f0192 0x20545fa841c813b 0x1f522ffc68d0c46 0x2442ff47ef956a) (w 0x2444134989932e 0x28664cb859b0baa 0x2f16406862b1789 0x2662319c633118d)))) (q (q (q (w 0x20fc1e182f707b2 0xebc47085069333 0x27c49983f70426 0x198c1ff84090d6a) (w 0x2fd63868689102a 0xffc2048ab7125d 0x1a2440a86410cc6 0x2c62611c70d1162)) (q (w 0x308c278c4d509e2 0x12143848bf50356 0x1ad25faca971633 0x19cc2f0809f1612) (w 0xac40d582b7101a 0x19ce5fa8231056a 0xad41598a51159d 0x2cbc3774acf8362))) (q (q (w 0xffc20480c31822 0x198c4d188151312 0x1a244768b710c82 0x2cbc37648ed802a) (w 0x30c35986eb0dde 0x20544c483ff0812 0x1a2432086631346 0x2dc63398485159e)) (q (w 0x133c0ed8b550565 0xe2c17f832d0ff6 0x11e44bf8917071a 0x18cc13b866096ab) (w 0x1545aa466183fa 0x2e925facad30d62 0x132426785ed0326 0x2fd43cb833512e6)))))))) (q (q (q (q (q (q (q (w 0x1a3443384790f0a 0x1f6c3e8897f122e 0x10dc1c886611752 0x205c4b38b7d086a) (w 0x5434487f5102a 0x2fd65698b54974b 0xfc5dd8c11874e 0x27c40584670d22)) (q (w 0x190423c892f0122 0x19841ff86890cc6 0x225428b89be9847 0x1eec3bf8ba90fae) (w 0x1024406867b1846 0x3da611c4050802 0xf0c1ef82d107b6 0x24cc1fb89ff158a))) (q (q (w 0x3096019809f025a 0x309e3e086ad0d9e 0x1ee43f38c250d51 0x10243308c271846) (w 0x19cc00a8ba507fe 0x14c2614ba596e2 0xbfc3fd8ae0984b 0x7d41c68207029a)) (q (w 0x2f1402c88bd0b3a 0x259c1c887db0fa2 0x6ac6128acd102e 0x30a6103814a95c3) (w 0xfc0fa81f102c2 0x24404f880b0d92 0x22f42ce8c289857 0xf0c17b82fb0616)))) (q (q (q (w 0x102461583f707f6 0x2b343398ae107fe 0x2b865b88ba50356 0x2c2403580110da5) (w 0x20342f08967178a 0x1ae008806a974b 0x14c422e89ad024e 0x19842cd8c2704ee)) (q (w 0xadc5d283ff0812 0x136c1a5801f0d0a 0x125c528814b09de 0x545b88acd09aa) (w 0x23fc0d88afb03e2 0x2ffc3398ae1090a 0x24bc141883e935b 0x1e8c3c384670122))) (q (q (w 0x1546084ae18f3e 0x2b3c5f8847915c2 0x198c32087a3090a 0x1e7c33086a10d12) (w 0xe4402a8bf4959f 0x308c23c881715c2 0x198c32087a30f42 0x1e7c33086a10d12)) (q (w 0x1e9a570c673135a 0x1a1426e82b717c2 0x2b3c57081b109aa 0x1214339880d0cf6) (w 0x2dd2339c9ad0f46 0x2b3e3d386e31182 0x1a1c2fa8443076d 0xab411282b70b82))))) (q (q (q (q (w 0x14144fe82130106 0x145c3448663052e 0x11e427887a08beb 0x1e9c2f0896b0bea) (w 0x1cd40d58259101a 0x1e7c24287a30ce6 0xb7a2facbff135a 0x1e1452a82e3037a)) (q (w 0x203c2f084370fb6 0x203440a89670cbe 0xad40d68bfc8ce7 0x12cc60049ad8462) (w 0x252c4b585350516 0x178434487f50a2e 0x106433f4a55901a 0x2a5426786590386))) (q (q (w 0x1f44143828b08f2 0x1f6c3398ba90e56 0x25fc48b877317be 0x106640a843712ce) (w 0x2432339c0911831 0x1c4254ac409176a 0x24343b980911012 0x1a342b38a9512ce)) (q (w 0x307c35a4ae18bea 0x2dc637d86f50dfa 0x19cc5b888090ee5 0x10d44b38091013e) (w 0x1baa339c815086e 0x3dc37686ef0ff6 0x9dc1378237049e 0x7dc34182e3056e)))) (q (q (q (w 0xe340f8801f05fe 0x164569814d0716 0xe44339899913ea 0x205440b84330876) (w 0x18a207bc80d0bc2 0xe4411c8895086e 0x7c40d08ad30296 0x166c17181f7037a)) (q (w 0x4e417588b10a66 0x1a2432084a50946 0x164200880d0bc2 0x93e1458b5e846f) (w 0xae42b7856100a2 0x1c2e985f90576 0x3242328b871432 0x1edc3b587091832))) (q (q (w 0xbec11b87230efa 0xbfc1b8814d02c2 0xfec4cc89f50786 0x10042028bb507ee) (w 0x178407b83ff0812 0x764346880d0ace 0x182028cae10bea 0x1ac45d88435086e)) (q (w 0x1f1c3b9872b0f0a 0x259c40a88170ace 0x288426b40618d1a 0x6bc1a580590716) (w 0x1b3c15f8bea81ef 0x1845de8409024e 0x309407b8999013e 0x12145708051035e)))))) (q (q (q (q (q (w 0x25e438b40518bea 0x1c4211bc135026e 0x277226bc7d71336 0x259c3b94533850e) (w 0x24cc10984d68adf 0x1e1460f86d3013e 0x15bc21b84350e56 0x15342b48967102a)) (q (w 0xb8a339c5f5002a 0x17dc4ee868314e6 0x25ac4a883330bf2 0x1dcc199c80d0bc2) (w 0x1d9c3af87170eda 0x135a375c4050802 0x324385819714a6 0x1df62a685690bfe))) (q (q (w 0x15a43be843909ad 0x253c385477d8a9a 0x17fc0648a218dfe 0x84c3be86ea94e7) (w 0x2ed44c78933075e 0x5434685670812 0x19cc3e846eb8bea 0x3fa339c6eb12ce)) (q (w 0x1c445d8880900f6 0x1f1c395878509ae 0x15342b4868d0ace 0xcb4440876081ff) (w 0xfdc1d78951129e 0x22541ff809f0722 0x1dcc21c896715da 0x4b436944d78eda)))) (q (q (q (w 0x8340198c1f00da 0x10dc460839100a6 0x205440b8061086a 0x259c3e8872b0f0a) (w 0x29cc19688808dd7 0x2ed44c783af12a2 0x1a3444a85670722 0x149a3bec4390812)) (q (w 0x19a431485610516 0xbcc2fc82bb0572 0x3243fa8b871432 0x1cac3c287110d12) (w 0x10143be87d10f8e 0x13fc26b86eb0802 0x135e02885f50ce6 0x17dc29889dd05c5))) (q (q (w 0x254444a8353137e 0x19ec2f0843912d6 0x149e2028401101a 0x2ed44c783af0ee6) (w 0x1a342b3856f0812 0x13043b3875f0e2e 0x7ec399456f802a 0x136c0c78a528cd3)) (q (w 0xcb449982130a16 0x2ed44c783af12a2 0x259c204868d0ace 0x17d402884d70ade) (w 0x1bae5a287968ce7 0x159c0308711143e 0x1df640b83910d1a 0x142c388867d0dd5))))) (q (q (q (q (w 0xfec1de88531266 0xffc2048bb5131e 0x1f2434685670efa 0x14426b856f002a) (w 0x1362339c6730bea 0xd2c58f888109e6 0x10e459344f3835e 0x30943b9869b0ec2)) (q (w 0x2fea33ec4f3035e 0x6bc27846eb8416 0x32421c898889e3 0x10245cb86b5024e) (w 0x6bc612867d178a 0x21542788ac309e6 0x14426b86730dd6 0xffc49740518bea))) (q (q (w 0x151c0e0862889af 0xafc36c896b0a6a 0x19bc2f084430a2e 0x20541ac880d0cf6) (w 0x5840f644f3902e 0x101459f41618416 0x295436c896b0d0e 0x19ce40685e1057e)) (q (w 0x1014223828b174d 0xb7c2a381c10802 0x1b64279896b0d0e 0x1c743bb8517057e) (w 0x1e9c406867b0bc2 0x1443b187a30f3e 0xc3c25144f38bea 0x1ddc3148ba70cfb)))) (q (q (q (w 0x303c35047c98e3a 0x273c0a687c903fe 0xa2c36181f70722 0x110c4b582df1612) (w 0x178432088c1088e 0x1a2440a88170db2 0x22063d382bf101a 0x7ec39981db0f91)) (q (w 0x25ac22182df03f2 0x17843cd82bf0db2 0x15a43448641101a 0x205440b83590a9a) (w 0x1e7c27f82590f4e 0x14c458385488f93 0x1b644b582df13ba 0x203433d85e1057e))) (q (q (w 0x1f243d38a73880a 0x1c743cd8777002a 0x214c27e47c98ec6 0xfec53684dd077a) (w 0x14c45da8547131e 0x159c1ff840903ee 0x220436c859b0cf6 0x1c0415f880d0d1a)) (q (w 0x13cc3e486eb0f4e 0x1443ce879f0ec6 0x1c9c59040518bea 0x13ce28b8a670f02) (w 0xc5c3c087271801 0x205c27985350a0e 0x19bc5be86890cc6 0xa1c34181fb03f2))))))) (q (q (q (q (q (q (w 0x13ce40685e105be 0x151c155c4b10555 0x285c3eb45f58a6a 0x84c27987d10fb6) (w 0xac15982b5056e 0x10b421783af0692 0x205434484330cc6 0x1a0a279c051002a)) (q (w 0x2192429c1f103ee 0x9442948818a2e 0x2054219842f0356 0x1442798737056e) (w 0x1aa279c051156a 0x1ab4575806b8422 0x1ac0934a1794ae 0x141c2a88ac114ee))) (q (q (w 0x2c641c88661142e 0x10bc1d78433112a 0x8c109822b0862 0xac40d2802b003a) (w 0x13cc34486630566 0x2c843c9406b80a2 0x84c28387810e4e 0xebc1a4802b056a)) (q (w 0x10cc247842d085e 0x198c33d85490a8e 0x49a50bc80d0d12 0x1f443ed87d7165e) (w 0x7ec2988a1714ef 0xadc34182df03f2 0x1784320866300d6 0x14400a880d0d12)))) (q (q (q (w 0x2f6a035c4f307fe 0x10bc21988950d0e 0x30944298059004a 0x198c49748538356) (w 0x1a2461584790c82 0x1f443ed87d70456 0x6ac4298711056a 0x1440358737056e)) (q (w 0x2ad4279840907fe 0x1504388406b80a2 0xa34584880f17ba 0x13ce40685e1102a) (w 0x1b3c35f86b70ce5 0x13cc35e86d30d96 0x19bc5be8091013e 0x1441a4890d101a))) (q (q (w 0x2cfa279c06b002a 0x1dac3e889fb12d6 0x13cc21745418e46 0x13ce02888150866) (w 0x1dac3b789430ed9 0x1cde6048549057e 0x27f41fd852d1439 0x1f5c3698479013e)) (q (w 0x10cc39b87d10fb6 0xffc218842f075e 0x1904406867b0bc2 0x1db2429c6890cc6) (w 0xbac24584790ce6 0x19ce2a88503026e 0x1efc3c0872714e5 0x122c2a049438ede))))) (q (q (q (q (w 0x250c281867305d6 0x17842028c090e6e 0x1a24331880d0cf6 0x2f7c48c87d68a83) (w 0x2ef2339c7d10fb6 0x10cc04f8687057e 0x15041d7842d131e 0x214c19686731286)) (q (w 0x19ce204897f122e 0x151239bc34d0861 0x246633d85e11812 0x24643698c211559) (w 0x127417e88950722 0x125c26e843308b6 0x134c21788ff003a 0x20344f6840909b6))) (q (q (w 0x19cc39b83bb069a 0x1ac00a848509e6 0x2c14341401d80a2 0xbac4ea86770ac2) (w 0xc5c1d789fd0272 0xa2c29a8b7d085a 0x19bc33d8433050e 0x203440a88171296)) (q (w 0x19f458344f38a2e 0x6540f6813d029a 0x14bc19684cd031e 0x17d4217828b0a7a) (w 0x10cc1c8896b05be 0x19bc33d8641122e 0x205440b81f70bc2 0x1b64406868912fe)))) (q (q (q (w 0x1e0439387d3057e 0x13cc3b787cd0f7e 0xb7c145865889e7 0x132428d8299032a) (w 0xcb44fe8509099e 0xd64216842f075e 0x178433189170866 0x25fc40a881708f2)) (q (w 0x1dcc3eb880d0d12 0x13cc3e8872b0fb6 0x2054219837289e7 0xe8c1c5437389e6) (w 0x1ac1b9801c8747 0x11c548437380a2 0x1b6437d87610d36 0xd2426181f103ee))) (q (q (w 0x13ce19680250056 0x13cc24284f110a5 0xdcc34686090812 0x1ae028806b003a) (w 0x1ac320866314ed 0xdcc1ff83b90d12 0x760288485003a 0x17f423c852d13f9)) (q (w 0x2ef43f386cf0d9a 0x1a24320868d0ace 0x24ec00e406b8812 0x11444d2437380a2) (w 0xfdc39b897b0906 0xffc20485670782 0x745ff88150d1a 0x761b9843300a2)))))) (q (q (q (q (q (w 0x23b4028cacf0f45 0x7406889a31632 0x10245da898e86e7 0x1e8c52a87a689e7) (w 0x10645be87770f3e 0x159c54a880d0cde 0xdcc00a82370d1a 0x1421b9c01d017a)) (q (w 0x268c58c89a31312 0x14600e80bd01a2 0xe9408180610e01 0x24404f8bcd0c6a) (w 0x14405e8aa11332 0x740138373184a 0x27c2c68bf28833 0x10245508999176a))) (q (q (w 0x740138c250832 0x1bb2028c05106e6 0x19fc0cb8bdf1302 0x248a1b9cabf115e) (w 0x205c55784198722 0x34c1b98015184a 0x17d606b80bd004e 0x1dcc5ef88af0cfd)) (q (w 0x27dc45b45418a82 0x309452c812f03ee 0xebc0358541002a 0x20342bd85e1131e) (w 0x9c20483ff017a 0x14406b85f501a6 0x23ec00e4051803a 0x29d2028c051090a)))) (q (q (q (w 0x8c4300802712c2 0x1ae2418051003a 0x1a407c80ad04e1 0xadc109812d0306) (w 0x25e403086d30af6 0x10cc21a8c1f054a 0x1dcc3e8878517be 0x15a41c8801b0042)) (q (w 0x2e1c4b3881506e6 0x2f411b854d102e 0x7403587c9002a 0x3fc3b940ad80a2) (w 0xe945da85ff0872 0x1f2400e80bd0a9a 0x1024035801500a2 0x2b605684050802))) (q (q (w 0x1844918b6b0f4d 0x2054315839116e6 0x49a030c80d102e 0x17fa07fc891172e) (w 0x1b643b1412f8872 0x15341d28bb5025e 0x7dc030840901fe 0x1bac61281f114be)) (q (w 0x7405e8021004e 0x2fdc0358051015a 0x2642030c0510906 0x230c16a814114c6) (w 0xa401380d11126 0x259c3be406b8462 0x2ed42858932815b 0x23ec2a683a509e6))))) (q (q (q (w 0x1f242b780ad0812 0x144030806b002a 0x9c397406b803a 0x1ac056c0290042) (w 0x6a2035c061003a 0xbdc1f0894109de 0x139c1e0842908b6 0x8401380d309b2)) (q (w 0x144030801d0052 0x4a4348401d80d6 0x118c37f40518256 0x1c0454b80618e16) (w 0x211c08d8a8a80d7 0xa44126827081ff 0x1b40c180ff159a 0xcc1d38ad300aa))) (w 0x48c423810b1332 0x3fe00e8bb9013e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(10,11677712430),(11,95),(14,8486326499165166354464),(23,47193029763942231168648881861938020368),(40,83572548182049),(48,104580717400684026562592794),(53,104580717454789894656475162),(57,2535548817783202240660741470543901),(78,2709837302242973040768950392800304897796259872),(86,15772016795),(88,55617266144289887205113992),(89,65289410570967669760229521),(95,123615100178952994481725446),(102,163425615864568328805763137542),(110,108816532174561988472799270),(111,886472062527993705985995104297),(123,129207784562863),(127,4908912642394984978560961804509278),(134,10470162465),(142,7600761203482753245278),(143,1441184319573041169),(144,6862891406993494630427),(145,10469777441),(147,83571206004825),(157,170161124192848317613737095552941628448800),(158,14905419600110310195234),(162,12416557208),(168,255045873673483133110347685906),(174,10847144907794660253719),(175,10847144912192706764806),(176,100617059385513),(180,1040455772025569327),(190,113652309244507546731610184),(194,127001244287006),(198,70124486732194071539032209),(204,1342104577880981547),(205,1342130966160048171),(206,1342130966965354539),(207,842269349196808334),(209,129204361732238),(212,1058466322915647630),(226,68457777383735339923533166140278956061),(227,1026919682966642856),(230,1067478468093370536),(241,3367567710853278892426797391595888968754085906),(245,100067437764751),(247,792729752825872427),(257,247603725700719154157431570448),(270,247607957310063223078939590662),(274,11289668611578937106450),(275,282280554095039643588122443794),(276,11289920815357093109778),(282,1089973926376063130),(289,212523165492200682788326650029407069528578917757329434),(294,73146875081709490449162273),(295,1441218403963764753),(296,1103507265045233832),(308,6936818046562217615533),(310,103916131229862),(321,133055538471123),(327,36269877760486248263516184),(334,91276150149420264703877134),(341,114361021341801),(358,2515266397298923014271456770277404),(377,14794739153262386675778),(385,1468229558448218118),(399,116562326651030),(400,15638012054),(402,133605361328329),(404,1094503917571219657),(405,133606435152029),(407,2028466290842674116885172300431366),(408,13355929156954645700650),(409,93547158588536098905307678843261641297928318999609376),(411,163425616602537183590800834566),(412,1486246157188956235),(430,117570471193471488694116358),(432,1094501718346629327),(448,1630397080533745738),(450,127007486197915),(464,1026937277300465809),(465,8412701701942319595662),(466,3547423),(469,125358554357905),(470,117112015798416),(475,1522266157712302098),(476,129207784661167),(488,100062068129825),(494,8523422703179470684310),(497,62476170260686008290953803965177364546),(499,436900844592824345),(500,9003002016999626956948),(501,1026940026213752974),(506,118761349890119),(508,827009235985201316192515080206),(524,13892804689),(529,103915862720668),(530,103915862761628),(546,123314123386407213708361757),(548,1053962165746786371),(550,2028478672963555933725056765018140),(551,2515266406971510306941989988876316),(555,14832844956),(556,113812742299790),(558,563013731606028348),(559,12987052816778924777545),(560,29319845686869884500394006),(561,12765628834750780792858),(562,10551947470165694996494),(563,355810211233259542),(565,9039940540592490430638),(566,16443408573),(573,194620672491619),(574,37783396502000237560561704),(575,194621209395299),(577,15705358563),(578,16242229475),(579,16242262243),(590,8412701699742960402574),(596,13892804753),(603,1621353597059530792),(604,1621361843598065704),(607,128108541313192),(609,96218677125262),(616,4612122919274195386397),(619,916183834684220846887121207385),(625,32947139636544433371283490),(626,1639378441399271468),(630,130307833176236),(632,15772434607),(634,13208413748962376736809),(640,114852565067372739238002739),(646,1099011915513651410),(658,297140974714950986839901093940),(659,11419330881028531043218062411377556080211228114976),(661,16443408564),(665,122105972343534686463975458),(673,435792677224919825453704216608),(678,3539038),(679,1751936541212688390),(680,13651153631026661179442),(681,1769950939722170374),(682,297135835857880420980431011864),(683,205517995937372218446829543430),(684,14315123789751604543522),(685,2312442300355490579888528234397714),(686,1823994135250616326),(687,1842008533760098310),(688,15089887040847405711394),(689,3449143),(690,3481903),(691,3514655),(692,3547451),(693,2213875032012842336282),(696,193138595101796551330933891078),(697,3481873),(700,14462490561363849658374),(703,3514649),(704,3547417),(705,85771571437601),(706,3318043),(707,3350811),(708,120410617782426),(709,3514653),(710,3383583),(714,12214599737),(715,37782510941178460310331409),(716,129206509420689),(717,53330340937759),(718,113811198918825),(719,8966171564952333508777),(720,3187043),(721,133606032556210),(722,3186983),(725,3186987),(726,262473513392659557448776220706),(728,3350827),(729,2213825487468602064910),(730,32644945066125572801159182),(731,2482270),(732,3547439),(733,127007553347782),(734,3186995),(737,3350835),(738,207261968826400),(740,10588867999156358742048),(743,3547447),(744,1094498968359354550),(745,14315123807345938333762),(746,423371354281492506),(747,32644945066126123295170586),(749,109411771653782901061181479),(750,819723859510845494),(751,16443482301),(757,3547457),(758,14647165200672710262850),(759,247613398103517356855681761286),(760,3285329),(761,3318091),(763,14942313105852063088706),(764,15052993570294320398402),(768,1099011914909311159),(769,3383631),(771,3481935),(772,3514703),(775,1695945),(776,3187027),(778,1441184320109936669),(781,13893181590),(782,3383643),(783,2842911),(784,492728548786953075409384194062),(785,3514715),(787,111838108835827811588194388),(788,2454431560583041301546289728946210),(792,1067478470241165512),(793,423369154452783121),(795,282270278373146871829142585350),(797,12322906976431257542726),(798,1026937277166207174),(799,1035927981598662798),(800,3449191),(801,3481959),(802,1040456872140914830),(804,37783396492985339107278880),(807,1562782060006162458),(808,3481963),(811,111613048217754),(812,37480722140563735033741346),(813,133605831188693),(814,133605831123122),(815,544992735825428536),(816,6751931695183339708433),(817,3449203),(818,103366643761309),(820,427413596380028176164827685574127175172138),(821,1026942225639629000),(822,23879015370781403396653070),(824,3088737),(827,15089999657227509891106),(828,15503851727),(831,423371354281426970),(833,51681073430560),(834,129205234262173),(835,4612231017210527318076),(836,3440734),(837,3473502),(838,3506270),(839,123616539322239865447612450),(843,226503153811488),(860,995415928669298886),(876,563001634427633696),(885,12282355881),(891,232749654376493142173167067150),(905,114852565094394337404878905),(921,52174511276858908223245567086349860904),(924,12215058489),(925,1058448728716075162),(926,127005875372207),(927,1094503917571096746),(1007,133605361385670),(1008,125359158403281),(1009,113813011112078),(1010,2629919),(1012,28411823012470417455759374),(1013,157783945510944),(1014,10551947470165694996502),(1015,1035948323368796266),(1016,1062978718636040394),(1017,1053905541636317214),(1018,3449209),(1019,423388948615282714),(1020,837722313356206107),(1021,4243233078744483151910),(1022,125358889861273),(1023,14020088505352482938909),(1024,299616551934922587820161171488),(1025,29319698112917294823981078),(1026,2892063),(1027,127008090243279),(1028,3468397745861227175958),(1029,423355959239426062),(1030,3383390),(1031,544999332895195192),(1032,133606502392039),(1033,10551893412126692425745),(1034,436900847076180000),(1035,436900846807679008),(1036,3383611),(1037,14020088509751536091181),(1038,16309330098),(1039,2028448957264014187371642338213922),(1040,684613670324084766),(1041,127007486197902),(1042,1058466873409683663),(1043,100615380738099),(1044,133605428519114),(1045,6442950715),(1046,8412692695292820635790),(1047,114363102486726),(1048,11142297321521979711530),(1049,1094477526137757846),(1050,1094478076094898346),(1051,232746933813729620145547165710),(1052,101167351095319),(1053,28723388447),(1054,10551974509357457203214),(1055,126457931743382),(1056,133605831172274),(1057,11142315338119512449038),(1058,91282533294896190184472590),(1059,1179681),(1060,1396182408629731366),(1061,1441220604195176496),(1062,1094498966815842487),(1063,14027399318),(1064,133605831172277),(1066,15772016813),(1067,10551974489564368805902),(1068,2629947),(1069,37782510797050629058805791),(1070,2213861516815712436238),(1071,232747236229651964539936358414),(1072,1044962122311065775),(1073,28411970586423007132172302),(1074,309520072249205632218914324512),(1075,3514721),(1076,2892097),(1077,129205167079578),(1078,3121473),(1079,37783396492986987569217565),(1080,2892123),(1081,13893189777),(1082,3416379),(1083,2580767),(1084,86322065391674),(1085,127007553347786),(1086,1693419988130242616),(1087,3383607),(1088,2535600816706162270679768838406176),(1089,2629943),(1090,8458542304514273450104985848602655),(1091,1292563332980850710),(1092,2547999),(1093,3800452647788931833870),(1094,1040432131183337622),(1095,3416445),(1096,98967590600828),(1097,12617998514),(1098,436900847076114464),(1099,423388947876675614),(1100,4464548966684787441689),(1101,103366643630131),(1102,1094504467595583658),(1103,2213825487468333629454),(1104,2892111),(1105,3416411),(1106,1094503917571162290),(1107,2744607),(1108,13960339654),(1109,120960977617103),(1110,1040432130981970062),(1111,10469482555),(1112,1089999759597133854),(1113,1053905541636317280),(1114,2028404386888390116774549011972102),(1116,1094498968963334326),(1117,15369650290),(1118,113812004274351),(1119,1044948926762188973),(1120,14631010397),(1121,129206173802669),(1122,94905289007684416478355482),(1123,1441182670238515217),(1124,792727553399988360),(1125,3383667),(1126,4612208486565724749856),(1127,1026924631440031901),(1128,3039543),(1129,102816753819802),(1130,544987235649716256),(1131,247607957051759260403119570950),(1132,2170465435547780508135207559380998),(1133,120410483581073),(1134,13872496542212319518776),(1135,13872496542762679066649),(1136,7852679198),(1137,3416435),(1138,11142315338119445266446),(1139,121510196510876),(1140,10201014327),(1141,1053944579064004651),(1143,1089973926376104090),(1144,1062978719844098255),(1145,13208332681418425950255),(1146,423369154989801494),(1147,121509928083611),(1148,1040432681274695830),(1149,15772434587),(1150,133603280773303),(1151,15772434575),(1152,941366128016760879),(1153,1630427866859126826),(1154,1058448728581857422),(1155,127008761307302),(1156,1040456872476901575),(1157,1040455772629549230),(1158,8929260061856581927062),(1159,103915594293390),(1160,96218677321870),(1161,11585073225236054728730),(1162,13355929156954310008879),(1163,3416427),(1165,3948026603128125538351),(1166,927808051544481870),(1167,118761148981398),(1168,133605361270938),(1169,13960339611),(1170,1026942225169875094),(1171,1026942225169916054),(1172,13893189833),(1173,14094508182),(1174,8458366497383650343857979038072858),(1175,916183835901854593781913673826),(1176,232760536037143348928926007322),(1177,1035928531555958934),(1178,1042418959786412277014991396902),(1179,1094477526070509718),(1180,1094477526070542490),(1182,133605361385622),(1183,120410079993883),(1184,1035946675645563080),(1186,6715263390866586460175),(1187,6715398548333900587023),(1188,309513421755047010233657466894),(1189,4612231017210527285304),(1190,12765709902292852490266),(1191,481935743771099215),(1192,563003285842837578),(1193,127007620407462),(1194,1053910488633172043),(1195,14765744338),(1196,232749654376493142173167042574),(1197,1441220603993653277),(1198,104576031414278396255133725),(1199,8966176092744169717970),(1200,134702725243050),(1201,86441664356061815668711446),(1202,127007687565462),(1203,563003285842886688),(1204,113256207859745),(1205,1441220608355901472),(1206,7453250304037310570638),(1207,1094503914618151066),(1208,127008761110697),(1209,12987052816778052313120),(1210,106389936675054052161355801),(1211,127008090169494),(1212,423370803921633306),(1214,15348127970173423124512),(1215,3407966),(1216,4612122919274195189789),(1217,53332488683545),(1218,120960976576539),(1219,563013732344250460),(1220,29319919527921810527215642),(1221,11326751249810657181730),(1222,1950088878576943126),(1223,14094090329),(1224,73450729886136926427529384),(1225,14496194583),(1226,14020966716625668972576),(1227,423355959239458838),(1228,1089997568292274326),(1229,94904624852840169098043423),(1230,12765561280205473407007),(1231,238048294404128),(1232,819706813254729758),(1233,119857237205085),(1234,133605831114962),(1235,14315123789751940145186),(1236,122407096840658888262115334),(1237,1441184319908610073),(1238,8966153550553756852378),(1239,1967626492089843368627883596832785),(1240,120410617757883),(1241,11031603344631304355874),(1242,1094477526137757862),(1243,15839617250),(1244,14496096279),(1245,1878064824006098994),(1246,32947139672586426409041964),(1247,63140865388218089759925032312006836290),(1248,259998239548003133278107533346),(1249,120960976511003),(1250,14496743507),(1251,34458075586179676921987090),(1252,170157800778040556971716553478144728039458),(1253,129207382007965),(1254,1094504467595583690),(1255,11812593830),(1256,1630361895557636173),(1257,1441205211099496473),(1258,123315045737123898500644930),(1259,16309256411),(1260,1089990971088339142),(1261,1026942225773822109),(1262,14905419600110645796898),(1263,15503999177),(1264,1801502528748806162),(1265,133606435250377),(1266,1094503917571219669),(1267,118760544854169),(1268,127558852616358),(1269,1378133375638200343),(1270,129207784661197),(1271,120960977551517),(1272,8560329705972183711912),(1273,102816485294234),(1274,1089973376687325334),(1276,1441220604195176480),(1277,1441220604195110944),(1278,522480785271013458),(1279,65288746528717261354746001),(1280,842274297670443158),(1281,423364756406353958),(1282,1094478076094898330),(1283,127558852821199),(1284,1058466323519676623),(1285,8966135536155247419546),(1286,8412701696994047139994),(1287,13651153627726985224245),(1288,819754099772031033),(1289,14020088512500852293692),(1290,299616551934922590019721297952),(1292,453115374297832969643344781338),(1293,13651153631026661310546),(1295,129206576603281),(1296,8634004018602950934558),(1297,1058460275534569670),(1298,125358554357967),(1299,3652689537967054798854),(1300,113813011087535),(1301,1035927981598785678),(1302,127008761045161),(1303,240188780772735502628699062304),(1304,1040428282691272873),(1305,32342344752912628957028366),(1306,11437499272096421175334),(1307,15369625702),(1308,8412701705241055846598),(1309,19949416053143706691321862),(1310,127558852665510),(1311,13288783961),(1312,11806479189566281744401),(1313,1035927976296177703),(1314,129207784546474),(1315,113259361722383),(1316,409871001766641678),(1317,134156727894235),(1318,927843788289327131),(1319,702614322387607579),(1320,129207784284330),(1321,563001634427650090),(1323,1089970077414260850),(1324,96768768688283),(1325,846779546095444138),(1326,98967590600734),(1328,1094503917638443174),(1330,8375664084311025746090),(1331,1089984367642452046),(1332,702645111263797276),(1333,981868288160776281),(1334,128108541051030),(1335,981886983817895994),(1336,106691282672723124969152526),(1338,133605830852786),(1340,8486321992267675230262),(1341,133605361057967),(1342,1058470170803527855),(1343,118761350152344),(1344,102816149790865),(1345,98967926202398),(1346,102816284008621),(1347,129207784300717),(1348,12416573609),(1350,481935193277063182),(1351,96768768688143),(1352,100948885029553636389298190),(1353,990912328639144093),(1355,119853277749278),(1356,129206509478086),(1357,1094498966547349654),(1358,1062976519612530857),(1359,129208119345182),(1361,115459191160925),(1362,927841582420713487),(1363,120406858768467),(1364,13208386729564038815782),(1365,8670996655768945770638),(1367,62265435742876078841724960),(1368,103916131229846),(1369,11812593819),(1370,129208053096635),(1371,100615447625752),(1372,98967590600824),(1373,13355924648408021327914),(1374,101167352135833),(1376,1089970077414260853),(1377,124806650757288),(1378,8412557571359201657000),(1379,123615100178952994213257234),(1380,129207314825403),(1381,68915671624569631903293594),(1384,1040432681274720431),(1385,13960339627),(1386,69823878640316744065187990),(1387,601692660903777071975251804186),(1388,111833718681875605451677746),(1389,11437499272096421175318),(1390,1058448728380383377),(1391,16309248171),(1393,981870484633411611),(1394,981897975645864011),(1395,1026937277300408465),(1396,96768767647783),(1398,6862873409089941487648),(1399,69518842685763405895426071),(1400,98967590600800),(1401,1035926881885814886),(1402,1035927977906790439),(1403,1094500068474699926),(1404,129207314784426),(1405,129207784317098),(1406,927794302950825999),(1407,539805937133561809179447034001),(1408,6936696433977169379421),(1409,1950125162796302374),(1411,122408351372412926619615298),(1412,1441218407722090521),(1413,2535600817311252396802238707204114),(1414,11745411121),(1415,747805852612901954708832616486),(1416,11289920815357093109783),(1417,34458075586179676921987099),(1418,126450683093025),(1419,129204428857489),(1421,1914089222441812010),(1422,113811266068650),(1425,1441249195926708280),(1426,129206509478058),(1427,3579091739247462580241),(1428,20771215915288153484462606280588328994),(1429,14351864157160289329175),(1430,16616688732437931716369072554770653190),(1432,213862125977699),(1433,226503422312496),(1434,549957784193497929607120731413282958934050),(1435,122406174417886809864421391),(1436,11142099159290017587238),(1437,995348850271715360),(1438,8670996659618042208458),(1440,8117414155484147163281),(1441,123323642009937538569273382),(1442,86441553765684210439553055),(1443,2028404384168196360188290884845583),(1444,544749838682580024830702329996),(1445,1089956879851757596),(1446,100066027577372),(1447,119854821285981),(1448,16617195810009183558124995084640542726),(1449,103366643802269),(1450,2319559285521148136200944897355466916588019744),(1451,14955417426364607916704153666395979791),(1452,247607957051781782249547120646),(1453,51680335159311),(1454,34456821090472030252523526),(1456,14020088509750865256508),(1457,3468258127675641741329),(1458,927827293534535741),(1459,117269494108169190139822114),(1460,3468343687822224572433),(1462,86441664446142054620454934),(1463,11584825526706189361181),(1465,981863890114289680),(1467,62264992930946317265109024),(1468,806196014372839450),(1469,37782400260703023943385119),(1470,206716307021912),(1471,62871558931738411075223692),(1472,792372905794208177751364730894),(1473,101167351930931),(1474,1360181098864492558),(1475,3579091738697572548634),(1476,6493974569610130817105),(1477,2535548817784198423396314847182882),(1478,8707655931444491026493),(1479,6863008500583537827867),(1480,584374197137547170308611612812),(1481,66196547657538609962229900),(1482,2028404385075001414378051304939543),(1483,133602945179801),(1484,7674566196924947480712),(1485,11585118260681968443421),(1486,4243174508307478405146),(1487,1612413468081176614),(1488,851283145185796126),(1489,113261912113209),(1491,539769061058762446553242501160),(1493,104576031436796394391986205),(1494,108203104088588605979025455),(1495,11585609222867454459951),(1496,10552519497143533436942),(1497,927843781712404495),(1499,1751962932847730706),(1500,10201341985),(1501,927825092632322126),(1502,837753100084912186),(1503,837753099749113888),(1504,85769960824925),(1505,927827291655610446),(1507,871572052945076637018148790304),(1508,8966153572544257908890),(1509,510087516991996268718086938646),(1510,871575681714819895502048051232),(1511,8154384211972057055372),(1512,1040456322586566806),(1513,981886981669904411),(1514,121510666338513),(1515,5801308944721869864786460504481814),(1516,990912328639266973),(1521,127008090218646),(1522,129207784521915),(1523,5801308950768048489361797980348438),(1524,8043618171433854951451),(1526,7969817691493806317713),(1527,708167594684214036332414230550),(1532,8707854109071898132653),(1535,1094501165839081626),(1537,842270998262923325),(1538,8966153550553756213281),(1539,96722994631040267217993760),(1541,1026941125121343645),(1542,7674638256169058181262),(1545,56523849801454888566390798),(1546,102814739316764),(1547,103910358843423),(1549,8486340044054076768371),(1550,102814739865633),(1554,11745443985),(1556,1026919682966675624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561499,get4 s2561499 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561499 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c42384a91331 0x3fe00e80ff1772 0xcb41d78873107d 0x4be21c894d083a) (w 0x78a0c1c3a7143d 0xafc0cb891b09c2 0xc045cf84d283c7 0x106c197832d02b2)) (q (w 0x20fc37f83af08be 0x13740f1870b0306 0x152c06585230a42 0x1c4415f812f08ba) (w 0x19ec31584ff152e 0x16e43448641101a 0x1c044bf88a30a9a 0x1bec37a86fd0e0a))) (q (q (w 0x2ee412c809f0236 0x301400e8b15108e 0x3fe07f801d002a 0x10443fe83431419) (w 0x52c0d28aca825f 0x24cc115812f13fe 0x211c08d8707013e 0x4be091810b1772)) (q (w 0x9345dc809f1265 0x7407f8847025e 0xd3424189a4825f 0xcc5c983c10862) (w 0x48c4238bb90216 0x34c00e80ff025e 0x3fe00e80ff0246 0x1bfa097c4791575)))) (q (q (q (w 0x1c0438588b11576 0x196c22a41e38236 0x245c0f18b49046f 0x120c1d483a712fe) (w 0x63c0d081ab00da 0x30940198053162e 0x2c540918bb90216 0x3fc00e8847041a)) (q (w 0x211c1068ab283c7 0x78e07f801d03c6 0x2b9a126c11b0e0d 0x23245c9806d0026) (w 0x834612803300a6 0xdce1d3838c84e3 0x2ee407f810b04e1 0x78c1268123108e))) (q (q (w 0x78c09180d3003a 0x29043ee401d803a 0x2db20f1c7710e86 0x9c63ca89990122) (w 0x60c5698b550fa9 0x1abc13883a700aa 0x1c3c08d87d90cc2 0x743e7868d0ace)) (q (w 0x1dc45bd87dc84e3 0x1c3c08d87a504e2 0x236a138c01d0e86 0x11e43f744a9874e) (w 0x24cc1d782130a12 0x1e545b68091107e 0x1f6433086af0952 0x1a24331868d0ace))))) (q (q (q (q (w 0x2432279c7cf0e86 0x12a43ca8b6d0122 0x178427981e30d5e 0x46c346880d0ace) (w 0x9c400e87430e1e 0x7f409d87dc83c7 0x1c3c08d87c30f06 0x27421c87dc8277)) (q (w 0x46c09d86af00aa 0x1dc43d284ff0e1e 0x21d415f88848277 0x2d142c787dd04e3) (w 0x2ffc3b8813b0f2a 0x1c3c08d82590f4a 0x4ee0f1801d0e86 0x7f4082829d0d05))) (q (q (w 0x12a424e86af007e 0x1a342b387c50692 0x2bda279c54d0b72 0x13cc3ca8b6d0122) (w 0x46c3e2868d0ace 0x4ec5ff87710e86 0x4ee00e870f03c6 0x81c3418ac51805)) (q (w 0x1bac3e288bd03ee 0x165c3ca41e38356 0x30943ee86af03c6 0x13ce3d2811b0356) (w 0x5341fe82ff0ff5 0x198c49789f507d6 0x202434480910c82 0x3dc02c87d508f2)))) (q (q (q (w 0x1f6424287cf0f8a 0x4bc3ea40f78ee2 0x8346128b17031e 0x159c48b88130d5e) (w 0x3dc3ca868d12fe 0x1e9427987710192 0x4ec387811b0f9e 0x135a07bc01d0fb2)) (q (w 0x309408e8aaf013e 0x1f140d581e31596 0x198c32084790dd6 0x4761dc87d50d12) (w 0xe8c1c88b3b0855 0x78e1a480590716 0x374180835d0c8d 0x5dc4e7814d0ff6))) (q (q (w 0x1b642cd8a1903ee 0x78c3ca87dd057e 0x1a24320811d0ee2 0x3dc1dc87d508f2) (w 0x1e0c39484850fb2 0x1c3c08d87cf0f8a 0x27206ec13b003a 0x13fc387811b00b2)) (q (w 0x204c61286ae813b 0x189449883a5031e 0x3de0648463066a 0x2ae43168b971799) (w 0x6bc42a8271184a 0x2743ca80f70faa 0x46c12c87a50872 0x1f7415f86eb0e1e)))))) (q (q (q (q (q (w 0x2ae204ec01d0ee2 0xd34103848310a2 0x26b404e892114f6 0x7409d86eb01ba) (w 0xb7c41382a2813b 0xad206ec5e90bb2 0x35c21740f78356 0xef4403411d8686)) (q (w 0x78e1d789568277 0x1f7a1d1c2171091 0x6ac51544d79212 0x15061a6882889e7) (w 0x1e9a2b7c1b109b1 0x15ee3eb879708c6 0x1c022fac0171341 0x32420e45fd9442))) (q (q (w 0x11c35845ff802e 0x198615f88988c4b 0x1ad21d6c3ad17a9 0x5c381870f0cc2) (w 0x19ce15f85f48cc3 0x1eba33ec9690f11 0x46c380472f8236 0x1d0e397870a8e6f)) (q (w 0x2b5a3bec0c7138d 0x1b623e4c01716f2 0xbdc22a46d9802e 0x29c423947e785ea) (w 0x12600b83970092 0x1a8a3f7c3af129d 0x14602886c5024a 0x204c092c61f08c5)))) (q (q (q (w 0x166c4478712904f 0x1c4e00b897f102a 0x5c0ab85b703d1 0x117c26f89c690a3) (w 0x215639b879890a7 0x2044240836d046d 0xe544ca8524846f 0x17ac44783cf0726)) (q (w 0x25fc22e8967112a 0x204a408c0170a9a 0x172600b83970b92 0x2542458c3751339) (w 0x19cc19a809f138a 0x1c0c37f870b0cc2 0x19ce06487c88cc3 0x152a330c2bf0cc2))) (q (q (w 0x219c065852110a6 0x17f43e4845d111e 0x1c1427f897f0d1a 0x1c0c38780170e16) (w 0x198433e8853857e 0x10cc15f86730866 0x32432785fe8cc3 0x127c297884a8bff)) (q (w 0xcbc4de83010382 0x32c290854b08be 0x17ac44788670c82 0x1a243e4845d12a2) (w 0x1c242a6897f0d1a 0x1bf437a86ff0e1e 0xafc2ff87030e0a 0x11dc0c7832f802e))))) (q (q (q (q (w 0xdb41b284d309b2 0xebc1ed845506a2 0x198426082371282 0x1c4a2ffc7e70866) (w 0x1c0439b87a5057e 0x10cc2ff864f8f32 0x228c4588bb08bff 0x15344bf8895074a)) (q (w 0x5c38887a7052e 0x1e5c3da84330236 0x1f222ffc5ff0e22 0x8e42954661857e) (w 0x212e06486608a57 0x22c6140815304c9 0x2212425c84b0dfd 0x22de2c7888590ea))) (q (q (w 0x1e2437f867d0e25 0x214a46dc795057e 0x25f2330c6610192 0x1ecc38782710236) (w 0x10cc33088da90a7 0x193e219864f046e 0x2052425c84b0f0d 0x198446dc7990e6e)) (q (w 0x198600b83ff1096 0x1bfc33e827112f9 0x9c600b84330f12 0xcba339c6730e05) (w 0x1244290845f138e 0x1f2422e88670196 0x5c27f86730d1a 0x5c42940cb857e)))) (q (q (q (w 0x11dc0c780ca865f 0xcbc26084d309b2 0xd441ff843304e2 0x198446d836506da) (w 0xf8422a83ff0866 0x32e00b864f0bfe 0x1f5c24187ef1349 0x205408d871084e3)) (q (w 0x17fc3da83ff0866 0x1b32065c0170196 0x219c3d787d512ea 0xcbe00b868d129e) (w 0x5c3cc8a6b1029 0x50c24a89f08a43 0x43c38145ff8926 0x7ca327c1230dca))) (q (q (w 0xa1c2ac4661841a 0x1b364c186c08ce7 0x11aa3e4c73905c5 0x1e5a235c6010462) (w 0x129c54d47ef96ca 0xd942b7484b87f6 0x16dc0f2456f86da 0x1f5c4ae871090a7)) (q (w 0x1a6246dc7970de6 0x122476c6a902ae 0x5434d8765066a 0x242600b87610eda) (w 0x24363f383e10825 0x1bec34d85970ec9 0xe5c4d749198ec2 0x24665a98918925f))))))) (q (q (q (q (q (q (w 0x2d4c5df49318216 0x32c2198931025a 0x24c622b80e70216 0x32c4988b530ec5) (w 0x26a2498c45701ce 0x2f9c08289dd012a 0x18d42f583a505c6 0x2ef414682c708e2)) (q (w 0x1d9435e87710e26 0x1d9c3af86fb1766 0x1b3249dc0170e2e 0x225a366c7891776) (w 0x7dc4294897802e 0x52a429c017002a 0x214c0d284ed153a 0x63c11782310bfe))) (q (q (w 0x291c48482b30562 0x42c0658433075a 0x5422b80e301ce 0xebc19743ad802e) (w 0xac41188a7f0d9a 0x10cc1d6812d1276 0x38c073810b0196 0x5c498801508ae)) (q (w 0x4b431986a0865f 0x28143a6852104fe 0x5419787630f4a 0x42c06584331262) (w 0x5c22b80e301ce 0x42c0658918865f 0x115c486812d01ce 0x20543cc43ad865e)))) (q (q (q (w 0x42c21983ad09db 0xeb600b832f07fe 0x1a8a290c0170b6d 0x63c0f281fd12ce) (w 0x10cc48485210566 0x13b400b801507fe 0x4b41d68015148e 0x10cc19783ff121a)) (q (w 0x38c073810b0196 0x119a197c01708ae 0x1ac409686d3012e 0x1d745a987450092) (w 0x1c443da8a05066a 0x1e5c3d387730fae 0x42c07380e3065e 0x12622b80cb0866))) (q (q (w 0x106c23180430aad 0x18ac301861d06f6 0x5c19a839708e6 0x38e00b892e8087) (w 0xe4c4e380c708c5 0x253c20084050c46 0x5c4b3883b112a 0x10cc37d877101cf)) (q (w 0x1dcc197c76709fe 0x1bea1d6c76d0eca 0x1d941d684ed8236 0xfe21d6c0cb0ec2) (w 0x2da41d786070122 0xcd4023894f0d16 0x1e243d787030d46 0xe6440f43f9802e))))) (q (q (q (q (w 0xb241008401080a 0x23544b38895058e 0x1bfc3a5869f0e26 0x1e2c3ba871b0f2a) (w 0x10c34a4521802e 0x10e38586fd0dea 0x1aac35786a501cd 0x10e29080430b2e)) (q (w 0x26c2918b5108c5 0x203c0ff82011146 0x23544bf8b6907fe 0x1a8c3a7859507f2) (w 0x1c7c3c487af0e06 0x10c3d987a90ef2 0x13fc2198043802e 0x39e065845701b6))) (q (q (w 0x21340a281ab14c9 0x59c13a89b5013e 0x2ddc3da43f98462 0xeb421983f901ce) (w 0xadc5a940e7802e 0x20342f082df07f3 0x2c4a290c0170b2a 0x17f403585578802)) (q (w 0x2042035c70f0e0a 0x1ac5a982b70e26 0x11241c983951146 0x13fc4b3889512fe) (w 0x165e00b84330a42 0x15ec4a784010ef9 0x1f1c3eb87110fba 0x165c1c983951146)))) (q (q (q (w 0x13fc40a889512fe 0x148600b84330a42 0x2bc22cbc163139d 0x224455c8ba10e26) (w 0xb3c15b84330b2e 0x16de1068b5305a2 0x39e22b83ad01ce 0x165c0a5824d15e1)) (q (w 0x8345a982cf05a2 0x115c1d680e7108e 0x10cc59386a081cf 0x16dc00b87870f32) (w 0x39c3b187990e6e 0x2422073c4570196 0x2f441343ad8866 0x10c0fe82311826))) (q (q (w 0x1e243d786a30e06 0x165e52384ff0f6a 0x10e00b804316ed 0x2f1c04f884b126d) (w 0x205440683ff0c56 0x165c02180170462 0x5c06d84ff002a 0x115c0658433075a)) (q (w 0x494082404381ce 0xcbc3b64125802e 0x32c3b287730ec2 0x26c4ca8b58865f) (w 0x49444785e10102 0x25fc406894f08ce 0x1c0c3a7804f11aa 0x1c7c3c487af0f66)))))) (q (q (q (q (q (w 0xeb600b87a90ef2 0xccc4d380c7176d 0x100420282c71312 0x1d2c40a859b11aa) (w 0x1e543c886ff1746 0x13fc3c587750e36 0xcce00b8015075a 0x20544bf88a300d5)) (q (w 0x5c44b8393072a 0xdfc1d783f480d7 0xfd600b8335129e 0x149c2cbc401138d) (w 0xfd439287bb0faa 0x159c0488105018e 0xffc18a83930c0e 0x1a2c34684670892))) (q (q (w 0x13c27f8815112a 0xebc31043f5802e 0x112600b83f707f6 0x13fc19983f500d5) (w 0x10cc0738015075a 0xffc224406b802e 0x10141c989c6875b 0x225423383c700fa)) (q (w 0x1ed43ee894f102a 0x1f1c3cb87d70e22 0x5427f843300d6 0x19a035c01701ce) (w 0x8c2cf82110316 0x3b416882b50296 0x207447e80e5059e 0x12422b806b0462)))) (q (q (q (w 0x2e9a021c32f0086 0xe4c44785e1132a 0x7ec0fc8401080a 0x205444a897f101a) (w 0x5c3d2874d11aa 0xadc389870080d7 0x1d8c3d2806b11fa 0x1e1c3d387990e6a)) (q (w 0x39c06584330086 0x1ae27687648087 0x14445ae83e10a55 0xbfc109815507e6) (w 0x3ec1bf88f504ca 0xebc2318703009e 0x253c45185630c0e 0xcd44bf86890d16))) (q (q (w 0x1e243d7874f0b2a 0x5427f84330ef2 0x2406640ed802e 0x24417f826506fe) (w 0x1bd437e83f707e6 0xd4458540cd802e 0x3341ff87fd101e 0xebc231845f0102)) (q (w 0x228c31585630c0e 0x2034344868b129e 0x1be419a827f12fe 0x1c44385870f0e0a) (w 0x3b400b8bb90236 0x36c27f84330bfe 0x39c02180cb0cfa 0x62c46440cd88ae))))) (q (q (q (q (w 0x52c2cf8187108e 0x39416782d1056a 0x334118881d11fa 0x115c021804900d6) (w 0x10e02188550196 0x1263b0894f0ed9 0xfe438940cd8866 0x1e5c3ca86ff01cf)) (q (w 0x253c3d740ed8f12 0x33429080ec8317 0x26941d780cb08ae 0x10cc02184830cb6) (w 0x3b406889ac81db 0x26941d78457019a 0x10c241865b0196 0x17f44a7872e819b))) (q (q (w 0x10cc06680ed8cfa 0x120c32d89a5075e 0xccc3cb40cd8086 0x62c1fa8270865f) (w 0x26941d785fd065e 0x11ac00b80150906 0x33402480ed0906 0x32c21989a5075e)) (q (w 0x12602184830cb6 0x1c043cc873701cd 0x3363d287a70866 0x8a425a81c31315) (w 0x8e429b89870a92 0x1ec2878a750a2a 0x158c42482650426 0x9fc0ab888f0cde)))) (q (q (q (w 0x1d344bf880d0d12 0x1e94066873508d6 0x1e6c32d84ff0866 0x1e7c3b187a70e3a) (w 0x10c2418049002e 0x2d4a021c4570196 0x6943324049919e 0x38e08c80e2819b)) (q (w 0x17e42d080df0ced 0x20541c984010ba6 0x1bec08d859b112a 0x1a24433864108be) (w 0x10cc3a3827f0d1a 0x1d8438b84c109fe 0x1dcc3b8875f0ece 0x10c11b876b0eca))) (q (q (w 0x7206fc0170196 0x1d9406f801d802e 0x32c3b88043046e 0xf6c1f089408197) (w 0x7dc15b8a5a81bf 0x9fc49a40e785be 0x37c2b7845481db 0x10c11b87e70196)) (q (w 0x55c57787088087 0x62e12482cc8197 0x1c3a073c0e705c5 0x1d3a11bc7b30236) (w 0x5c3fb427187a2 0xcce5338794865f 0x15aa1e8c0171429 0x23e413a82770426)))))))) (q (q (q (q (q (q (q (w 0x5c08143f582ce 0x41e00b81068207 0x11c21fcc01708e9 0x5c0824449802e) (w 0x42600b8108820b 0x107220fc017083d 0x5c20d441d802e 0x115e00b84728837)) (q (w 0x1082235c01708dd 0x5c1bd4421802e 0xdf600b837c86f7 0xdda1bcc01706f1) (w 0x5c1bf4377802e 0x11be00b886286ff 0x217a238c0171015 0x5c3f44473802e))) (q (q (w 0x13b600b895888eb 0x2522290c0171029 0x5c4a54527802e 0x15ae00b89628a57) (w 0x20322b7c01711e9 0x5c407459f802e 0x153600b854c8b43 0x25fa2dbc0170d11)) (q (w 0x5c34645ff802e 0x199600b868a8c43 0x265a344c01712f1 0x5c44c468b802e) (w 0x5600b80148d1b 0x294a366c017102d 0x5c3fd472f802e 0x1cde00b89fc8e6b)))) (q (q (q (w 0xf9a3a2c0171001 0x5c44a43e7802e 0x1f9e00b89868efb 0x1752343c0170d0d) (w 0x5c46a45d5802e 0x1fde00b891a8fd3 0x24b2341c0170d05 0x5c50147fb802e)) (q (w 0x202e00b888a9003 0x2d6a268c01709a1 0x5c5c3480d802e 0x19fe00b867e901f) (w 0x2da2408c01716c5 0x5c5bd4815802e 0x1bde00b86f6902f 0x20da413c0171739))) (q (q (w 0x5c5484837802e 0x214e00b8bee9097 0x197a42fc01717ad 0x5c5e5465f802e) (w 0x222e00b8be690c7 0x220244ac0171301 0x5c07f4881802e 0x18ce00b863281ff)) (q (w 0x2022432c01710c9 0x5c5b64809802e 0x233e00b8a2e9133 0x188200bc0170139) (w 0xcd42da409d8c46 0x40c3f681208b6b 0x235602381068243 0xdf247ac33b10f5))))) (q (q (q (q (w 0x201422b49099372 0x246601980f0921b 0x100e20184070bf1 0x412203c86907f1) (w 0x47e060811f0fca 0xdf2434c0550719 0x13ac5fc491b809e 0xe4c21b8456925b)) (q (w 0x24c60158822925f 0x157a49ac0c10209 0x2042f7493b8126 0x1d42f749438792) (w 0x5d445a43d587aa 0x79c0f28079001a 0xe942dc8107020a 0x10e43ed41758482))) (q (q (w 0x12f4149818c916b 0x228422b418d82ca 0x101e20388c69143 0x17ac171817505c1) (w 0x29403a810282eb 0x16e45c040758126 0x46c38648c78bd6 0x3c43f080ba9293)) (q (w 0x25361d2854c9297 0x25243d849598212 0x257644785fe9293 0xec07880af00e1) (w 0x25a62cf8b3292c7 0x106a4bac1ad1221 0x1fec31649798872 0x25ee0b384ae8ff7)))) (q (q (q (w 0x10824bec4790fa9 0xe94082461f8c3e 0x68c0a5497f8c16 0x70c0dd82a48347) (w 0x25fe4bf837a9303 0x260e064861f08c9 0x41234bc59f0d2d 0x21dc1524987808a)) (q (w 0x1d9430a86e49313 0x214c09087629317 0x214e33185b68243 0x39a4cbc43308ad) (w 0x26ec2ff4999835a 0x267e4cf854c933b 0x11224d0c3470861 0x1f9408149ad8872))) (q (q (w 0x38e19a80e2935f 0xea601d83a900e1 0x19924dcc04f0209 0x1ec2ad49bb8ca2) (w 0x156e11e855a937b 0x18824e0c17b1381 0x7ac1c649c58c12 0x27de03f80ce938f)) (q (w 0x10824fec4390ef9 0x25742a54a03866a 0x1c0ca88d68a97 0x159c3458105054a) (w 0x28562ff88750c42 0x235a50bc44b0ef9 0x5e400181bd048e 0x29c1718075014a)))))) (q (q (q (q (q (w 0xafc2a54075820e 0x91e28b87e682f3 0xb7c0ff82010ce5 0x43c30a454b85c2) (w 0x1d603a82de8c2b 0x133a339c9af05bd 0x9fc3b844cf9376 0x26be1af84e28fcf)) (q (w 0x26342a649bb8a8e 0x286628b8504931b 0x28c2344c21f0d11 0x220c4fc4a1d8416) (w 0x13243bf4a2195b6 0x1082517c2e705d6 0xae409e4a41875e 0xaec596810494a7))) (q (q (w 0xe9404d827904f6 0x153423886970d06 0xa8c15c855894ab 0x2d9a52dc1011656) (w 0x296c345856f06ba 0x8762a68569043a 0x8724d7c1c1135d 0x295415d827b009a)) (q (w 0x167c2f082e105c6 0x98414c82de843b 0x2cf252ac17302ee 0x4b40594a5b868e) (w 0x9f404b84748167 0x9f408986f694bf 0x2dc03280b494c7 0xeac512805a80cb)))) (q (q (q (w 0x2de027837e80b7 0x24fa239c04508e5 0xa44500493f865a 0x10bc47384309403) (w 0x299e15b868291cf 0x8ac0b08c2903d9 0x1b14089870282c3 0x22cc3d64a6b9772)) (q (w 0xb844368b609167 0x29c60d5816090db 0x2da539ca970e05 0x2462453c899114e) (w 0x42c327884701a2 0x93612687aa94ef 0x230606b80d11181 0x241c411834b090d))) (q (q (w 0x2a2e345870294ff 0x1122548c1ad09a9 0x24d43884805900a 0x119254ac7730de6) (w 0x10e40714a9b929a 0x604469814a81c7 0xe3c1b1838c953b 0x2ab605e80f09543)) (q (w 0x20e634588390ba9 0x2b0c37082d111f9 0x2abe13b829309a2 0x10e43c383c11525) (w 0x23f415b868d0866 0x102414684d10dc2 0x2abc2538a3e8d1b 0x2af404f8a7504ea))))) (q (q (q (q (w 0x7434686c1172e 0x8c43c487970f2a 0x2894417863c8d1b 0x52c5428932905f) (w 0x2e5c55e809f0526 0x20741b0801d0da2 0x1fec22b43618462 0x35c60e83910f4a)) (q (w 0x1f7405e89231182 0x24c601189308ff7 0xad41c2c0290709 0x2c92498c2311262) (w 0x29d44998483035a 0xd845cb809f0ffa 0x2074498801d0da2 0xe0c27e43618462))) (q (q (w 0x243c10384e91186 0x120c5368af104d2 0x27c53a82931266 0x1b141188b97157a) (w 0x248c15a426986c2 0x204400a438395a6 0xe9c27d86a3117a 0x1c0c47e82b70706)) (q (w 0x1c0a487c2310122 0x2404351885d008a 0x23f41c182b7074e 0x540a682770462) (w 0x243c446827504de 0x9a6118836104d2 0x14445e86330029 0xe0c1d384fb0d46)))) (q (q (q (w 0x28c11887b3051a 0x2f2432e426984d2 0xe0c15b8a250ff6 0x9a4498801d11fa) (w 0x9a63468231103a 0x72454e8ac30b45 0x94c0c082311272 0x8c41378275140a)) (q (w 0xaa61548a588393 0x120a0e6c4970399 0xd8642083c117a2 0x6321c1c1a714a1) (w 0x44c52f418d8422 0x168e08c85c889f7 0x16b206fc2f701bd 0x43c08f42f7826a))) (q (q (w 0x16b624689c0823f 0x258a2e4c2e91285 0x1fac082468d825a 0x3da3f5c04503fa) (w 0x9fc37c40f781ae 0x21760fc85ac8ff7 0x8a2441c8831091 0x18c41c549018132)) (q (w 0xb0440d46318fc6 0x106c05e8b008583 0x1894388481b8842 0x10bc43c86dc8c4b) (w 0x243e20a84330896 0x25d21a7c363069d 0x22dc41e436391fe 0x25c3a6483d857e))))))) (q (q (q (q (q (q (w 0x236c3d348b78d86 0x36400d80f891b7 0x1af414687708037 0x1e1c064876081b3) (w 0x32450149318dfe 0x250e4aa87a69267 0x46608c83970ef9 0x99c132823b16b9)) (q (w 0x42c07a864e92ab 0x27063fd870e92c7 0x18823f3c7e70e8d 0x9fc4fc4a0390ce) (w 0x1c0a51fc7a5140b 0x10e43cb4a5f95fa 0x1b74165877294db 0x6c07948af915e))) (q (q (w 0x29b653687868037 0x30a2549c6290b59 0xec07a4a9d8416 0x134c0e684da955f) (w 0x134e1a48c0a839b 0xa9c15f821f0fb5 0xfc1bf42a5854a 0xfe41ca89d4854f)) (q (w 0x6d417b44db8892 0x1c3a55fc2a105ef 0x90a565c6b5051a 0x6fc0704243862a) (w 0x17e42bb8561010e 0x11f4265408785e6 0x6fe1af844c81c3 0xdea226c09d08c5)))) (q (q (q (w 0x2b8c5f44577866a 0x2b3e15e86e0959b 0xdba569c1970cfd 0x2e3c3a64ad7804a) (w 0x74c0e5883495c3 0x74e49080428397 0x9ec4d38b390ab1 0xd6c264483584f2)) (q (w 0x103c1fb435386a6 0x23a44e94ae3877a 0x11e43b549d38da2 0x29e43ab4ae78eda) (w 0x2bae18c83d494f3 0x67225cc64d0971 0xc042f74aef8b5e 0xd4c18783b50762))) (q (q (w 0x15dc4a7847906fe 0x19943288607066a 0xdf4188846a8aef 0x1df4303886701fa) (w 0xdf61ca86650c42 0xca64f2832905f9 0x17be0fe804502e9 0x27960c781f71001)) (q (w 0x1fb2578c5ef0a99 0x2e323f2c9f90fca 0x2bf617182df03ee 0x3d2058c2910161) (w 0xf601e81d706da 0x13ca0ebc34b0fe1 0x10bc4d1436d80b2 0xfc23844f38866))))) (q (q (q (q (w 0x15340a68b028fe3 0xacc109802103ea 0x1bc445781ab1126 0x22ba580c6db056e) (w 0x52582c2b711fa 0x1b743768b0b95a6 0x8406b873f115a 0x7405e8029004e)) (q (w 0x2c4e58286f10dca 0x1b644cf8b070a65 0xbf400a86dd061a 0xd0c1df88ad1272) (w 0x10bc551802b004a 0x1ba421989a31626 0x1bcc36f86d70dce 0x2c1437886e5003a))) (q (q (w 0x138443a8668877f 0x5e42ff86d9133e 0x1bb400a86dd032e 0x941a688ad1272) (w 0x96437986e70056 0x13fc37886e5003a 0x248458983bf160a 0x14c422e41799626)) (q (w 0x1bcc299c99f0a42 0xefc58286f10dca 0xb521dfc1790dc6 0x29c44498a8504da) (w 0x21cc349426d82ce 0x19a623388110dc2 0xb5455880910daa 0x1512408c015056e)))) (q (q (q (w 0xacc26e867b1182 0x14140d884d91196 0x2b144b88477090e 0x1bcc40888930426) (w 0x9b41df8b4b0dde 0x1ba437886e5003a 0x1a2c1ff899284db 0x230460a8521133a)) (q (w 0x224c1598213017a 0x1bc43728b4b0dde 0x9b61df826d034a 0xadc50988c109e5) (w 0x1bcc2cf867b04da 0xefc37786f10dca 0x1b842b389b884db 0x1a4c04884a901ba))) (q (q (w 0x22b400a87eb0cd2 0x13cc05e80210daa 0x1bc4372801d1346 0x1a1c13688af0dba) (w 0xefc37786f30de2 0xa8206ec26d115e 0x29a413b85691706 0x152444088cd0d02)) (q (w 0x3740c7802709e6 0x2d2c13686dd115e 0x1b9437883bf0dde 0x1a1c37940dd8de6) (w 0x14cc371426d8de2 0x1bcc13686ef02f2 0x22ba0bcc6f10dca 0x2ca2136c2b70566)))))) (q (q (q (q (q (w 0x7ec0fc828712e6 0x167c341899f0c56 0x5e44d183490dc2 0x94456801504da) (w 0x7406e80290056 0x1bc436f86d70dce 0x267a06ec6f30dca 0x239a0bcc0dd169a)) (q (w 0x22bc08e88c10cae 0x10cc4d18179056e 0xcc437041798dca 0x27741c585430bee) (w 0x1fa448b839103ee 0x100420285ff0efa 0x6c400a86ed0a42 0x63c0d580230056))) (q (q (w 0x1bc436f86d70dce 0x3745a686db0dca 0x22bc37982c702f2 0x15bc5ca801482f3) (w 0x1b5c3738b010fd2 0x2d3436d86f10dbe 0x84c37982c701ba 0x5e41598c151126)) (q (w 0x2d344cf88af056e 0x12aa06ec64f01ba 0x1d2450a417989ee 0x4d403d825b0ea2) (w 0x175434582010476 0xafc36c899f0cfe 0x292c2ef82b284db 0xcc61e0842d0ba2)))) (q (q (q (w 0x281c48384f9138d 0x2a8417e43bf8612 0x13de33c804289e7 0x13dc51287e10275) (w 0x28dc279413b8086 0x21c420d44f38612 0x201c1de84f289ef 0x4e455d872489f3)) (q (w 0x1041ae45df826a 0x2cb232bc1070206 0xc5c54946699356 0x197c12481bd07a6) (w 0xd644cf86970b42 0x1c9c501844907f2 0x102414681290f02 0x1a5a1e9c7d90d9e))) (q (q (w 0x101a349c1fb0512 0x4a6094828d0812 0x3d21e9c3d30f61 0x101e09680d50066) (w 0xffc03480e90175 0x276c29083a10026 0x4b4203843308a2 0x1a2c03e84208177)) (q (w 0x3a63108623018e 0x101e07484a90f45 0x25241d3838b065a 0x1dbc48a87d28daf) (w 0x1bbc3d180bb0352 0x174c222843706be 0x1d043e087bf0f02 0x199432887b107a6))))) (q (q (q (q (w 0x1a0c15b869704ee 0x10143ec40bb9292 0x1b5c2a7855f0176 0x1ec422b86cd079a) (w 0xe2c196862110ce 0x1e040ba804b074e 0x1efc39389490a9a 0x743ac40bb8e82)) (q (w 0x28c206830904fe 0xe7417783d30f62 0x1332177c371062a 0x7840a8847f0386) (w 0xc243e684a3093e 0x11241ac839d062e 0x18e4306861905de 0x1743d88b370a9e))) (q (q (w 0x16dc320862110ce 0xcb41b886650ca2 0xe9c1c682ff0716 0x12c34b86830482) (w 0x25242a6878102ea 0x2ec3a087bf0e4e 0xe2c1968949080e 0x22d43d840bb874e)) (q (w 0x1bbc0968c0c8387 0x1e8c0e1841f0186 0xcb405d81f70952 0x188431183d30716) (w 0xadc4cf40bb874e 0x2ee02a80ba8387 0x7dc3e0868d0ff9 0x1c9c2a6878102ea)))) (q (q (q (w 0x13c08280bd0f7e 0xe441e985670e82 0x10cc05d87930d9a 0x188443387b10892) (w 0x9dc0e142419292 0xdba079c0b501e6 0x4417e8a5709d6 0x1b403880250026)) (q (w 0x3cc046808b0066 0x11241c884330482 0x219c3d887c10d9a 0x5d40fb84670122) (w 0x1efc393854d0f02 0x1e4c0278105017a 0x159c4a487410176 0x70e1e9812d0c42))) (q (q (w 0x295c01e80eb1259 0x94009801105fa 0xcc03680710046 0x1f04046808b0756) (w 0xf142fc403d825a 0xadc1c9867715fe 0x267c3be837d0fb6 0x3cc13b843313b6)) (q (w 0xffc01e80b3016a 0xf4c3e0812d0386 0x7dc23380910f62 0x15343c0817503f6) (w 0x41405e87bf0e4e 0x1d0405d8793009e 0xf631085671292 0x15b404282c5005d))))))))) (q (q (q (q (q (q (q (q (w 0x153c2fc844513ba 0x3c1c980bf0aba 0x13c05b837b061e 0x21a017c07903f2) (w 0x26541658549079e 0x1df41be83930fb6 0xcb421784330a42 0x1bbc06187a3005e)) (q (w 0x7ec05e8079007a 0x13c2338175020a 0x223c2f080bb0f26 0x15342c585670c12) (w 0x1c9c31085ff0b3e 0x28c3a087bf0f02 0x1741e989490f62 0xf62d68536805f))) (q (q (w 0xcb421988a106f5 0x10a2042c431085a 0x1634196862b132e 0x21405e810512fe) (w 0x1e043938af0810b 0x1ab44a487410f7e 0x162c121402f805e 0x188444a8a17133e)) (q (w 0xbc38640878896 0x2ce13e899e805f 0x7dc13f873d0eb1 0xafc01786d9133e) (w 0x18da05dc76f0fb6 0x2644068261047a 0x1c9c34581050136 0x15342e783a50f02)))) (q (q (q (w 0x3ae05e889a817f 0x2e6c079c8771269 0x906125888c8387 0x100a121c02b071d) (w 0x266460342c59276 0x72177c949005e 0xbbc13f87590e7a 0x167c2f087d9005e)) (q (w 0x12405d42ef8fb6 0x28b401789490f82 0x9fc4cf4049805e 0x240413040bb8cee) (w 0x9fc458815313f2 0x1efc393896b0176 0x17842db85631292 0x1f3400e87590b3e))) (q (q (w 0x27542e0870d0092 0x1bbc3ec8405160e 0xbbc24387db142e 0x1df436687bf0f02) (w 0x23e400e40499292 0x1d6413b82ef813e 0x7dc01787e90d2e 0x1b3420486cf0092)) (q (w 0x1b3a024c7d91292 0x1fa4146875905de 0x1a5c13b802f0fb2 0x92440f42ef9292) (w 0x14dc0de83150802 0x16dc3fa82df0cbe 0xba124c59f0bc2 0x1004290437d80a6))))) (q (q (q (q (w 0xe6409e8b070bee 0x25ac12781ff0736 0x721ccc59f0bc2 0x3ac05f439b82ce) (w 0xb7c3b782b70e1a 0x1d6413f884913f2 0xdf40f9814d0736 0xbc0fb85b70ac6)) (q (w 0xe64356859f0bc2 0x12417787db0fb2 0x1c9c3c087bf1292 0x73c532402f8f62) (w 0x267c14d856e8093 0x11c48440bf8d16 0x14bc4cf40eb91aa 0x2b4402482ae8537))) (q (q (w 0x2a72024c16703da 0x8b6568873d045a 0x17b410d83b30a11 0x196432986550a9e) (w 0x2c0e0817b09ca 0x2aa40f488010626 0x1994321854d0b72 0x133c1ab85ff11c6)) (q (w 0xf6c288421b88f2 0x84c56842ef87ca 0xdf64e2863a86af 0x1a1c41384171339) (w 0xa821d9c517043e 0x173c2b48a3515d2 0x10dc2e943c5843e 0x210401743d3886a)))) (q (q (q (w 0x1a244c2899c880f 0x2214017440d843e 0x1a64023874a882f 0x1abc02387948853) (w 0x11163668702886b 0xba128c49904a1 0x764485447f8a26 0xc96192802e899b)) (q (w 0xba272ca75005d 0xa4514450f8a1e 0x253408245138612 0x1cd453e87d48b17) (w 0x53417f802f090a 0xdb40fa8a2904d2 0x1f3c1b880590052 0x73c58e45138a26))) (q (q (w 0x16744f982b31572 0x1f1453845138a26 0x45c341459d82ce 0x7b402981f70d5e) (w 0x1c3c15982b703ea 0x267c0ff8b668bdb 0x1f0c3c18b2b0d06 0x183608b81710e52)) (q (w 0x45c306888711a9 0xadc15a82130f2a 0x5343ad870f0566 0x5b40bf8a810d5e) (w 0x5b628985ed1272 0x5fe3ea8a8d0f49 0x14f42bb8a9d151d 0x1f1439487c30f06)))))) (q (q (q (q (q (w 0x84c2db86630a0a 0x194423c83350992 0xd8c0d145778cca 0x1f742bb87d511fe) (w 0x1e9428987950f8a 0x1f3c01789f3090a 0x5ec46b41a382da 0x6cc341800f00fa)) (q (w 0x45c40a87351552 0x1abc0a6814b0e1e 0x147c6128a710dd6 0x198c28485050fba) (w 0x1f5423c85b70c82 0x23bc15b81a30772 0x1e0c10989f30566 0x1e543e287290f86))) (q (q (w 0x121401785130f9e 0x14f439b416d82da 0x199432884c9129e 0x5b415a41a3866a) (w 0x25d40cf8ab882db 0x230a0d9c1ad13e6 0x27cc1598ab9004a 0x23ba0d9c1b3035a)) (q (w 0x58c0c48a610b3a 0x5b415a81b31462 0x6260108163835a 0x5fe0bf83970f65) (w 0x45e35781170e1d 0x159c42589c31025 0x199431084330c0e 0xfc3d983970efa)))) (q (q (q (w 0x1abc3878795022e 0xfc0bf411780a6 0x45e08b81890f2a 0x16408b80530d5d) (w 0x5fe4c78448822f 0x1754197867b0a01 0x13c2c541898b3e 0x1e1c40b87608367)) (q (w 0x138a1b1c1b30f2e 0xafc15145018382 0x14a4286453d8192 0x9e455f452992be) (w 0x23522bbc177043e 0x25b22c5c397121a 0x276c5ec459d80a6 0x7844c645ed8692))) (q (q (w 0xba0f0c689043e 0x2084387460d913a 0xf061e0802e8c33 0xba117c22f005d) (w 0x120401745118a22 0x121e27f84868903 0xf0a285c50b005d 0xef401743c389fe)) (q (w 0x8c6118802e877b 0x121231bc921005d 0x2694017448589fe 0x19564b7802e8ca7) (w 0x276232cc937005d 0x278c01746ad89fe 0x196e32d802e8d9f 0xba32ec65d005d))))) (q (q (q (q (w 0x1f7c01746d7939a 0x1ba64c8802e8dbf 0x27d2375c8b9005d 0x13fc47746ed89fe) (w 0x1c36426802e8ddf 0x2b02393ca4b005d 0x1804017474189fe 0x1d664da802e8c03)) (q (w 0xba2e8c5d1005d 0x20cc017476f95be 0x1e4e505802e8f03 0xba3d1c93d005d) (w 0x1cfc01747b195ee 0x1436286802e8e7f 0xba3dfca7b005d 0x20a401740438086))) (q (q (w 0x1f3647e802e8f83 0xba26bc4d7005d 0x13fc19940ed81da 0x1f4e49c802e8667) (w 0xba3ecc8a5005d 0x9a401747db94c2 0x7260e4802e84d3 0xa0a11ac4ff0469)) (q (w 0xd84017428389fe 0x1f7e27f8a7e86c3 0xba3f5c81d005d 0x74c01745418a82) (w 0xa9627f82a483a7 0xba195c32b005d 0x20f401741cb8396 0x4ee09d802e89ff)))) (q (q (q (w 0xba406c9d7005d 0xca40174811960a 0x13e627c802e8653 0xba40acae3005d) (w 0x8b401743318662 0xbbe177802e845b 0x1132017c529005d 0x8140a544418882)) (q (w 0x1ce434b42058412 0x113610f856e8413 0x14a633284791635 0x153240ec2bf0a8d) (w 0x221c084481f9606 0x20a608886f89043 0x1d72419c3ff0a41 0x20a436d88330896))) (q (q (w 0x151a414c74f0db6 0x6fe28b8a13037e 0xffc3ad87390a55 0x20f605780689067) (w 0x17e415d868f0d2d 0x146428d829b0a5e 0x11ae315846a8537 0x1442169c1cf05a5)) (q (w 0x1ce403a468f8426 0x9c439c89f880eb 0xddc1c884fc9083 0x6860d08b1c909b) (w 0x171613f85c50a6d 0x43e08780c30365 0x576131815d04c1 0xe6107803900e1))))))) (q (q (q (q (q (q (w 0x44637181110f31 0xcc2107c0d70dd5 0x1a3a107c20f0ede 0xb0c43282a30a2a) (w 0x1b6c3ae82710e8e 0x40c048892508a6 0xe941e080bd0df2 0x1d3c22486350ad2)) (q (w 0x10cc1ff82710ea6 0x21043ae4331901a 0x1d1c19885890ffa 0x112431a85eb0782) (w 0xffc13887530e9e 0x1aea198c80d0866 0x1ec43fe809100ea 0x1c543a8842706ca))) (q (q (w 0x16041d285eb0e92 0x1d4c3a784490c6a 0x203421983ff04e2 0xf0419889b10df2) (w 0xe4423086f880eb 0x1d3c4d080bd1246 0xf0413888070906 0x2444068433041e)) (q (w 0x1d72198c0750f46 0x13742c7888f0ffe 0x1be436d84d90ad6 0x2b24195876f0e8e) (w 0x20342198271084e 0xf0403a87a30122 0xd941a6863686cb 0xe942b586f886cb)))) (q (q (q (w 0x10cc13885490d02 0x1b6c16187a30122 0x120c183875d13b6 0x1d4c03a86df041e) (w 0x1cc37c42c3901a 0xb0c28a85110426 0x1d2438a87510e8e 0x1d3c4ed86db0782)) (q (w 0x83c24183070eba 0x20343a980750dbe 0x7d4396407386ca 0x1dbc1968025114e) (w 0x129c03986f91362 0xf0413883650906 0x24436f82ff041e 0xcc43a580750f46))) (q (q (w 0x110c2ee83e280e7 0x1d3c1ff87490ea2 0x62a03ac75b06b2 0x5ec0de83170536) (w 0x1f24584865f0b42 0x1d6c3fe86bb0e72 0x1b344b384370bc2 0xffc3a685210b3e)) (q (w 0x9c43a487150ea2 0x1d3c41480db0ea6 0x197c18b844e8317 0x1d44419873911ba) (w 0x1fd441480db0e92 0x148436683590b6e 0x1d6c13883ff0e9e 0x62c20a87530ffa))))) (q (q (q (q (w 0x189c23c80748317 0x14d418b82f30c26 0x1d44366875b0fea 0x16dc331874906a2) (w 0x259c2ee85210886 0x62c13883ff0e9e 0x1d44f6875680eb 0xbcc309862708ee)) (q (w 0x1fd43318535062e 0x16dc366874d0886 0x1d6c2ee89670a42 0x9c43a4875107fe) (w 0x1d740c583510e9e 0x62e273836e80eb 0x15342f08b230789 0x231a107c2bf0b3e))) (q (q (w 0x2d3c3d9429b8122 0xcc613f82de8587 0x14da1b2c39707f1 0x53425543c5896a) (w 0x1254249804f03ce 0x109e13b883887c7 0x113e24b849311e1 0x12d624984990e4d)) (q (w 0x207a2b5c04f0e0d 0x544f88af302ae 0x5240a184950926 0x1a1a2d0c753028e) (w 0x10cc295852105b2 0x1ef40d884d48d03 0x16dc331850508f2 0x5243a084970926)))) (q (q (q (w 0x1a3e1098143028e 0xebc4ab898f0d01 0x1ee4255826b133a 0x125424982130d1e) (w 0x12d43e287410f56 0x5240a381431122 0x9bc04f86c88d03 0x1a3e2958277051a)) (q (w 0x35c2b58b850569 0x19942b28a070f1a 0x5340b584950926 0x1024364809f04ea) (w 0x1f143d581430d1e 0x224425a8681002a 0x5ae0a481470286 0x198c282821301ed))) (q (q (w 0x2bcc3de84790b6e 0x1d040b588611522 0x12d424b84950926 0x5ae0a481470286) (w 0x7dc2d685430a51 0x25ac34b818f0592 0x14dc12680e705be 0x14ac3fa85e1080a)) (q (w 0x1eac39085b70b3e 0x2a443de87c5096a 0x12d43a084970926 0x50c0a48a111122) (w 0x1e322a1c14702d6 0x113c4f2832d109a 0x1cd43de84d5039a 0x99404883fb05fe)))))) (q (q (q (q (q (w 0x55c2b1860707fe 0x2bcc2db86650a56 0x28442a1801513e2 0x125c24a84930f8a) (w 0x224425a816b0ea6 0x5ae0a481470286 0x834353812b0d2d 0x27f2095c7ab03ee)) (q (w 0x4ac27e8391049a 0x1eac0b5879d092a 0x5240a381431122 0x50c12c8a11092e) (w 0x1f12095c1470292 0x1d4c43087ab003a 0x4ae24a84930256 0x1e342d683e314b9))) (q (q (w 0xb1c3fa8a370a6e 0x16dc2dc84050592 0x1c842a6852b0d0e 0x10e40a381490286) (w 0x543dc87c50f56 0x9341ad877c839b 0xb1c3fa85370c52 0x91c2db84010592)) (q (w 0x1d040e6852b0d0e 0x10e43bd87210f8a 0x22443d5816b0f3a 0x4ac0a481470286) (w 0x93624d80fe839b 0xb64449826b02fd 0x167c343862b056e 0xf0c12687b90956)))) (q (q (q (w 0xbec24987c51422 0x51c0a48143092a 0x7343d5879d0872 0x50c448816b0256) (w 0xdb2095c149028e 0x1ef44a7878d140e 0xebc3e285a11522 0x1fac45d86010426)) (q (w 0x5ac3ce84390256 0x125c24a84990926 0x51c0a188910f56 0x74119412b8292) (w 0x4ac3d581490fd6 0x1d4a0b5c7c50936 0x10cc24d840d003a 0xafc22e879d0d0e))) (q (q (w 0x78c39b41cd8f56 0x63c26a87bd08f2 0x1174219879d039a 0x124c0b587410d0e) (w 0x1da415f87ab092e 0x51c0a188910256 0x27220b5c7c50292 0x1a1c10c8401080a)) (q (w 0x7ec0fc850f0d1e 0x124c3fb88010426 0x1dec39084890932 0x1ef40cb82bf0f56) (w 0x125c00a89b713e2 0x50c448812b0ed2 0x5343e28149028e 0x12540b587b90956))))) (q (q (q (q (w 0x8cc3f541cd8926 0x1d4c508820f0292 0x5ac3dc81cd10c2 0x4ac3b484950926) (w 0x5240a381431122 0x50e02a88468257 0x3fe02c80ff0e1d 0x1a5455b81290e1d)) (q (w 0x54012887b0722 0x115a07fc05901fe 0x3c436a843b09ee 0xcb400f80290722) (w 0x3fc098838f071a 0x29ac38183f1075e 0x1c041ed83df013e 0xe9c43440ff8776))) (q (q (w 0x3fe1f880ff0253 0x20ba0a3c3a110d1 0x4ac0a341498256 0xfc407f8148828f) (w 0x1541d0838881ff 0x24453587f082d7 0x7361c780ff013e 0x217c0f1c0c90c3d)) (q (w 0xb8a107c6a10d36 0x178446c81dd050a 0x1a4c07484cf0096 0x9a423c84710b3e) (w 0xd2c350820f0d56 0x1a7434886a90692 0x8ce19683710d4a 0xebc119804508e1)))) (q (q (q (w 0x1f7c4a984f88467 0x7f4239424d8936 0xbec15a820e85f7 0xa4126814d04d6) (w 0xebc11983490056 0x7341c68051065a 0x24407f83ed013e 0x78e0f187ec841f)) (q (w 0x1a0c15b82ad0d36 0x4c440d42338d42 0x2741d78421159a 0xa2402086688263) (w 0xe9417181070206 0x1d8c15d854d0bd6 0x1ddc38e879b0d86 0x14415b82ad0262))) (q (q (w 0x10402886828083 0x7d41358233003e 0xac01481f103ee 0x14410780150692) (w 0x3fc0e6832d013e 0x7340128091075e 0xa407840418252 0x78c3b24051803e)) (q (w 0x4ac0b540ff8f32 0x4c609689188253 0x115a020c3f10081 0x5220b5c6a316e6) (w 0x195c2e941cd877a 0x1ddc38e879b0ec6 0x159c5e98439088e 0x1a2c36683cd16e6)))))))) (q (q (q (q (q (q (w 0xe3a0f8c77d0c42 0xe32107c34b0fe2 0xe444fe42338fe2 0x1c04388834b070e) (w 0x244423820f0e06 0x83e1f8859907e2 0x83c1dd83470c79 0x18f2107c12b07e2)) (q (w 0xd2409583bb07e2 0x9ae12181f4849b 0x1c3a156c9510e21 0x55c5d682650a5e) (w 0xcb41c78059002a 0xebc3f98737055a 0x15342e787010e16 0x1c240e685b70c82))) (q (q (w 0x93410783f10122 0x73638180410df2 0xfc42dd83bd1449 0x2c72156c12b039a) (w 0x242c02c8243077e 0x73415682fb890e 0x73610783f10082 0x164156c2431455)) (q (w 0x83c02082fb02de 0x144327416f87e2 0x164135420f8216 0x217c098812084d7) (w 0x14400c838e8243 0x784537401981e2 0x2b340888109083a 0x48408582710032)))) (q (q (q (w 0x42601084588033 0x18842b386230032 0x244050826b002a 0xf6c1ef81cd075e) (w 0x9341f683f10d5a 0x8d200cc04102de 0xe3c34580bd0056 0x6453b8471007e)) (q (w 0x24435683df07b6 0x9341f883ed0082 0x23b44aa4019839a 0x251c022804b0d3a) (w 0x173c14b836d002a 0x4462a6868b08e2 0x281c090c50b0569 0xe3c27c802b064e))) (q (q (w 0x242a0b7c5bb0936 0x5bc02c80230242 0x2440a381110212 0x641de81cd07da) (w 0x8ca084c04107e2 0xab400a41118122 0x11c42b3803f10be 0x7c407f41218c42)) (q (w 0x28a4279832d061a 0x48424d83af00b2 0x4ac1de83910742 0x544a6885e81ff) (w 0x42408883a101fe 0xef40e6824d0122 0x4ac02083f10032 0xef41d0884681ff))))) (q (q (q (q (w 0x42609580ff0032 0xcfc00f8b7f05f9 0x211c088c0550252 0xfc400c83bd0212) (w 0x10407f810b0142 0xe8408840198256 0x103c41640418256 0xfca050c12b07de)) (q (w 0x2f3c07a40ff8032 0x4ac17e4035806a 0x44609587fc8213 0x52a090c12b124d) (w 0x4ac3f041298256 0x52e09589da828f 0x19120b7c12b1471 0x4ac24e41cd8256))) (q (q (w 0x7c609583dc83c3 0x2892119c12b07d5 0x4ac335424d8256 0xab60958ac484d7) (w 0x2b5217dc12b1249 0x4ac3d842fd8256 0xc9e0958a0c861b 0x135a19fc12b0c79)) (q (w 0x4ac1d5435b8256 0xe26095894a870f 0xe820e3c12b038d 0x4ac52d43a18256) (w 0x58609581608757 0x18c202dc12b00b5 0x4ac26943dd8256 0xf8e0958a9c87bf)))) (q (q (q (w 0x4ea1f5c12b1555 0x4ac194413b8256 0xbe095802e8653 0x17b2116c12b0459) (w 0x4ac10243ed8256 0x8160a68a3c8257 0xd640528aeb014d 0xfbe241840686b3)) (q (w 0x286a203c25d0d2d 0x133a206c2e905d6 0xbac1738015032e 0x645f1443b8ebe) (w 0x2a3c1bf444f900e 0x18842678609031e 0x116617582e705ca 0xddc02f87e90f05))) (q (q (w 0xb94310860906fe 0x7dc106869d05ce 0x2dc37e405f88b2 0xb9c17286210c12) (w 0x17e3ba805f002a 0x15342e782051091 0x17c25e8783040b 0xf8c0d044598426)) (q (w 0xb7429f85368343 0x9fc10281db0962 0x245c3c18849145e 0x133c2f0866f0b9e) (w 0xb9c2cf854d0bfe 0x5402f84c105d6 0xb761ff844e840b 0x116409481a10409)))))) (q (q (q (q (q (w 0x17c109822f0f0a 0xabc60b87788343 0x63c37e878304fe 0x68417382eb099e) (w 0x19bc16e85388343 0x9fc28b840d1196 0x68402f87830f0a 0xfc4c187768343)) (q (w 0xe7c550811b11ea 0xba417381110ef2 0x1e0a102c44f0612 0x16442d687f50a76) (w 0x215c34e821503fe 0xfc02b8a6309f6 0x10ec24d82ed0e32 0x1afc13e844f07fe))) (q (q (w 0x17c0d0875f040a 0x15c119816e80af 0x1ddc22783090ef2 0xba4173809703c6) (w 0x1d7c10286bf0226 0x15e37e805f0342 0x1f645438a2d04a1 0x17e1e084810a1a)) (q (w 0x44e4cc89f90ebd 0x103402f89790eed 0x44c2f0861d1196 0xb9c3c1878504fe) (w 0x1de402b877f05d2 0xcfa02fc7790236 0x271405b41139412 0x4241f285408343)))) (q (q (q (w 0x120436789ed0e4e 0xb9c17281a083c7 0x113c18481128343 0x6843ba8113868e) (w 0x17c39880570efe 0x29ac21c88ce840b 0xb9c08887850ef2 0x113c54c83ff05d2)) (q (w 0x1ddc02b877f0612 0x6843ba4057840a 0x17c39880570343 0x145c39b40578dfa) (w 0x25e202fc2e905d6 0x1c4a102c2e905ce 0x10cc1958ac9115e 0x25443bb83c10a82))) (q (q (w 0xba417386fd0236 0x8563c287790f06 0xf04329865b12ad 0x120c4a8877704a3) (w 0x1de417482e7042a 0x1e0c3c2805f0f0a 0x118202bc05700bf 0xc32090c1210122)) (q (w 0xd240f042158122 0xf96429850885db 0x48621983910241 0x160c05e89230dfa) (w 0xd2445583df0c6e 0xf043bc860f0952 0x10ee2618730881b 0x168c34e866d009e))))) (q (q (q (q (w 0xb9c17280bd0042 0x11663bc86fd0236 0x162c34e88a70875 0xc3431b8091004a) (w 0xb9437e811b08b2 0x1dd43b7877905ce 0x10cc4ab440d881a 0x1c32206c3c1081a)) (q (w 0x1874235443b94ca 0x81222cc2050872 0x10343bb8785013a 0x90c456409d8ef2) (w 0xba417583e4840b 0xaf45b74243813a 0x24401f81cc85d3 0x113c0a3887a87cb))) (q (q (w 0x113c1418964828f 0x1ddc22c87848507 0xffc454816f0722 0x1de400c844f0612) (w 0xf640a4440d80be 0x17c227830912ca 0x68637e81a1081a 0x223445680910fe1)) (q (w 0x90c2678213031e 0x1bf408d82eb05ce 0x17c3bc80570e92 0x1a72121c1a10e62) (w 0xdfc1cb803f0cc2 0x271417382e506ee 0x15c3a481670ef2 0xb9602f81a10e62)))) (q (q (q (w 0x23e413b89990dd9 0x1de437e811b013a 0x17c0d0873102ce 0x90c3bf80570e92) (w 0x1f7a121c54d0bd6 0x90c0488107007e 0x15341d282e50eea 0x2740d0873102ce)) (q (w 0x15c3a486fd0236 0x42202bc05f0ef2 0x24c563405f860e 0x146c2d6409d80ae) (w 0x15820d0c53b0a72 0x10b2121c1f903f6 0x42206fc3bb01be 0x27cc09442e58776))) (w 0xb9e0d68975033e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134342),(10,1425454),(11,126456119378017),(12,14161666199),(13,66498963705999737239085204),(14,126456119107681),(23,1058472920119418994),(26,61964384996721368115658894),(28,7674624745370176069768),(30,62476170260686007257792003055032827938),(32,7822351841238105399441),(33,121510666289266),(36,69823841746828046554751146),(40,990903529190432916),(43,67),(45,116562259722383),(47,127007821758663),(48,104580717400684026562592794),(50,65288783350142316842197135),(53,12482723873),(57,120408737988662),(58,119309226369078),(66,542281209391555010140188172302),(67,20771215915279992792381778674554478618),(78,1841990941372784663),(80,977394928861765774),(86,15772016795),(88,55315034689386229911437448),(89,32989040082969),(91,12322780866295170981919),(93,1012672735531866478068896120864),(95,2176968032515577339926),(101,8486186851289478258711),(102,103366643785885),(108,102264782405689),(110,1277980),(111,1035948325114331290),(112,60150102410084754279964678472482504744),(113,37782879903088132489469969),(115,11806758476523107713056),(116,409868250168680467),(117,827030392408090240864179445777),(118,127243907139973097386860582),(121,11621714496409299034126),(123,120409074057391),(127,118761148956823),(129,1288047087694594070),(130,1288047087694594062),(131,1288047087694561294),(132,14228750536),(134,10470162465),(135,409870999954382877),(136,14564294809),(137,129208120205519),(139,102816082419832),(140,436899746691670033),(142,120960977576123),(143,2176931990524217401358),(144,66800900107524870496313370),(145,10469777441),(146,264946977058585738679398121486),(147,83571206004825),(148,12081004712),(149,98967926202513),(151,109412029908202684592807978),(152,8117274542246364086417),(157,127008425853042),(158,14905419600110310195234),(161,13892706337),(162,12416557208),(163,127008425763018),(164,14228775110),(165,121510733349021),(168,255045873673483133110347685906),(174,767611684168065468537604784168),(175,10847144912192706764806),(176,6899906540717217235110),(177,1058448728514576504),(180,1040455772025569327),(181,12987489691780497276944),(182,8486344543255389225080),(183,986407629500309702),(186,8782530966338077492384473463119886),(188,127008761061542),(190,113652309244507546731610184),(191,12987453666283154538528),(193,15772278929),(194,127001244287006),(196,37783175028475312430604314),(197,8670960620924479029388),(198,1040432130579177617),(204,1342104577880981547),(205,1342130966160048171),(206,1342130966965354539),(207,842269349196808334),(208,62476170258210127769589112657001414690),(209,37783175096033157212422223),(212,1058466322915647630),(217,355810211233259546),(223,4237311749011185027091816076414821594164592668),(225,37781108803955435071840270),(226,68457777383735339923533166140278956061),(227,98967926169768),(228,842273745968218226),(229,842273747243212914),(230,127007485771918),(233,995408780903792754),(235,129758144364751),(240,986402131404865678),(241,129208120205426),(245,100067437764751),(247,792729752825872427),(248,1040451924539949206),(257,247603725700719154157431570448),(258,8523328116040612044942),(260,100065759068192),(263,120959903367201),(266,120406858940439),(269,1382802750310584181911351040286974821047517218),(270,2028436574840827119644608366379039),(274,11289668611578937106450),(275,282280554095039643588122443794),(276,11289920815357093109778),(278,1040432681274695794),(279,102816485367922),(280,102816619585650),(281,119311173279886),(282,842273197286178931),(283,983073),(288,8523229028602338467990),(289,15089887040847741313058),(291,563016481593196636),(292,1349336658593059352075972732687357361057447968),(294,14228791503),(295,1441218403963764753),(296,15168397426),(308,102816619053134),(309,121510599155912),(310,450647957179610338971116322833),(312,12214255649),(321,1040451374582775923),(327,36269877760486248263516184),(333,130872971697813208642543630),(334,91276150149420264703877134),(338,11585073224686030372890),(339,1504280895925338182),(340,851283145722814619),(341,114361021341801),(342,842273747646120104),(352,14020088509751536082989),(353,14630715485),(354,16617317561419301641822435184342130694),(358,2515266397298923014271456770277404),(361,103916332548273),(366,15503843417),(370,120410684883144),(371,1058448728514576526),(372,1414162721943052317),(374,120410416038030),(375,121510330515570),(377,14794739153262386675778),(379,32040223802816536785543208),(381,121510129402006),(382,8523238036351483216022),(385,1468229558448218118),(390,120406859235442),(399,116562326651030),(400,15638012054),(402,120410550640754),(403,986399382491603098),(404,1058472920589369458),(405,129207314391154),(407,50583642456090),(408,1441218405239021600),(409,113257550340174),(411,163425616602537183590800834566),(412,1486246157188956235),(415,116562125734086),(423,1053962173599563979),(425,1630361895557537869),(427,1040432681274695731),(428,25577393817150391245302906748612852972202871668742),(429,8523382169133691535474),(430,117570471193471488694116358),(432,8634062612682207576178),(433,65894058065251029718655002),(434,12986944725439192760337),(438,1035941726299537583),(441,113812742217870),(444,12322785372643846045710),(445,1504246261309063182),(446,481935193277063238),(447,1504245711217672206),(448,1630397080533745738),(449,129207784399021),(450,15503843483),(451,14228791441),(452,4239479217460481894408915371786376),(460,20771641853318679663114797128268120081),(461,824254950284402785),(464,116562259992721),(465,11437526324480443850790),(466,3547423),(468,7563957791726800871560),(469,129207784661199),(470,45338112846334656269336590),(473,37783396492986988374745143),(475,1522266157712302098),(476,129207784661167),(478,14295916658),(479,1040455772629549233),(480,14698569842),(481,119860996235379),(482,13872496542763081728041),(488,36574286124867380446691360),(489,117269494288334069109948482),(490,2028471240184721324206693776793606),(494,1067469673812541582),(495,120410416414877),(497,12081045679),(498,127007484731407),(499,53330005327897),(500,9003002016999626956948),(501,1058466322848104590),(502,986403781008228509),(503,1053968771340189810),(506,571983612963129055019895357466),(508,1585320401054597152),(513,123314123386405014953541657),(515,247724370401951767),(523,1032479775902164654429017956383),(524,13892804689),(525,1558296054712647754),(526,1558296054712647706),(527,1558296054712582170),(528,1558295504352788506),(529,103915862720668),(530,103915862761628),(531,55310570122401846132989978),(532,7600878292668978028559),(538,927820696128839695),(541,56524108186546137071960178),(544,4612167953620597448730),(546,48383880593438),(548,1585320401323098144),(550,517946396499173398),(551,15503917263),(555,1585320401323032608),(558,563013731606028348),(559,12987052816778924777545),(561,12765628834750780792858),(562,10551947470165694996494),(563,355810211233259542),(566,16443408573),(567,2213825479221526577166),(568,17594266599438),(570,2066251526631850164238),(573,194620672491619),(574,37783396502000237560561704),(575,124258908258418),(576,129208120270962),(577,15705358563),(578,15436898419),(579,15705333875),(596,14698537105),(603,1621353597059530792),(604,1837534625711849512),(607,128108541313192),(614,1040455772629549103),(616,563003285641297949),(621,8276094665860160089353458796740640),(625,32947139636544433371283490),(626,124256894992498),(630,16926990841650492131688462),(632,15772434607),(633,8523350638987691802726),(634,13208413748962376736809),(639,37783138157505163081015310),(640,32947139636544433706827810),(645,124808731189362),(646,1099007517198532722),(647,134155586650226),(648,134154512908402),(649,932347938948333688),(656,53332488683552),(658,297140974714950986839901093940),(659,37781108803954884980383758),(660,517973337956999210),(661,563016481593032760),(665,37783396411922746918273056),(670,11585118278274758623263),(677,960738189015586722443776229393),(678,432),(679,1751936541212688390),(680,13651153631026661179442),(681,1769950939722170374),(682,297135835857880420980431011864),(683,2454453842597533747582325095989275),(684,14315123789751604543522),(685,2312442301262406305528384630046738),(686,1823994135250616326),(687,1842008533760098310),(688,15089887040847405711394),(689,3449143),(690,3481903),(691,3514655),(692,3547451),(695,30790016974870),(696,193138595101796551330933891078),(697,3481873),(699,52174531574135881641439197620817240110),(700,14462490561363849658374),(701,104580717454789896468922394),(703,3514649),(704,3547417),(706,3318043),(707,3350811),(708,120410617782426),(710,3383583),(714,12214599737),(715,2454453842597533747582325095989266),(717,53330340937759),(718,7453272829182474403985),(719,413),(722,3186983),(725,3186987),(726,31738066224962816346259490),(728,3350827),(729,2213825487468602064910),(730,267427390608980068933149515790),(731,420),(732,3547439),(734,3186995),(737,3350835),(738,4464634540573118095392),(740,247616118444883924500303011846),(743,3547447),(744,1017928976990388338),(745,14315123807345938333762),(746,32989308665882),(747,32644945066126123295170586),(749,109411771653782901061181479),(750,819723859510845494),(751,1630431714076123171),(757,3547457),(759,1072086299601811589398001868817),(760,3285329),(761,3318091),(762,100059584921630),(763,14942313105852063088706),(764,15052993570294320398402),(766,8634058124470709272606),(767,416),(768,1099002566443196530),(769,3383631),(771,3481935),(772,3514703),(774,1062978720179241074),(776,3187027),(778,1441184320109928477),(780,83569393999902),(781,13893181590),(782,3383643),(784,428),(785,3514715),(786,79173159346191),(787,111838108835827811588194388),(788,2454431560583041301546289728946210),(793,30789479956497),(795,120410080493682),(797,12322906976431257542726),(799,1035927981598662798),(800,3449191),(801,3481959),(804,37783396492985339107278880),(807,1277985),(808,3481963),(809,124259042738290),(810,1058448729051447410),(811,7890565457472423925014783756255249),(812,842273746773524594),(813,124259646742642),(814,124259109585010),(815,66527433523256),(816,96218408689806),(817,3449203),(818,424),(824,3088737),(825,2213861508018545573910),(827,15089999657227509891106),(828,15503851727),(830,13825064993),(831,32989308600346),(833,4026925088),(834,129205234262173),(835,563016481593065532),(836,517946396431958042),(837,17594266632214),(838,4462667441652123926058495919726737),(841,25841274978329),(843,3758489632),(860,995415928669298886),(870,53332220182560),(875,1062978720179503218),(876,68723436552224),(884,69520134538887693346340978),(885,1017933924792713330),(886,837770147146154099),(887,842273197621723251),(891,16926990841650492131713038),(902,1017916332539568242),(905,37783396411922744837668895),(919,68723436568618),(921,52174511276858908223245567086349860904),(922,517972787932479526),(923,63779392733266),(924,12215058489),(925,1058448728716075162),(926,127005875372207),(927,1058472919582457970),(929,15704342561),(930,36574286124865180886564896),(940,842274297670320242),(951,14698242162),(958,53332488618016),(960,842274297670189170),(969,8338770595064497520754),(977,120411019985010),(991,120408335835250),(992,120960977551474),(998,103366643867762),(1001,842273747041992818),(1005,1058473471284396146),(1009,113813011112078),(1010,37782289436121743336136726),(1011,102266795671609),(1012,66524144861216),(1014,10551947470165694996502),(1015,113260167282749),(1017,1053905541636317214),(1018,3449209),(1019,481918149437308975),(1020,837722313356206107),(1021,100063678767134),(1024,26391433527334),(1025,29319698112917294823981078),(1026,1292586425544015904),(1028,409860003831472150),(1029,463901001410535438),(1031,436899196801646618),(1032,100615783858237),(1033,10551893412126692425745),(1034,117108257243250),(1035,4612095878432226017311),(1036,3383611),(1037,856711332602670283501880361034),(1038,1711436585663037499),(1040,16624574865262352122691598),(1041,127007486197902),(1042,1058466873409683663),(1043,517946946456313882),(1045,6442950715),(1048,11142297321521979711530),(1050,7870322672225898957079418149060642),(1051,14206428078128464511811598),(1053,28723388447),(1054,537328847096122236276697055372),(1055,126457931743382),(1057,11142315338119512449038),(1058,91282533294896190184472590),(1059,1179681),(1060,1396182408629731366),(1061,12322861933837510909966),(1063,14027399318),(1064,463901001343385614),(1066,14630469665),(1067,10551974489564368805902),(1068,2629947),(1069,37782510797050629058805791),(1070,31738066224962816346284066),(1073,62266542601536204991356950),(1074,37783211944482009621430304),(1075,3514721),(1077,129205167079578),(1078,37783211944481457986469920),(1079,37783396492986987569217565),(1082,3416379),(1084,86322065391674),(1085,127007553347786),(1086,1693419988130242616),(1087,3383607),(1088,309521584070576447957808676896),(1089,1445722004530806822),(1092,2547999),(1093,708167596529302768272017711126),(1094,1040432131183337622),(1095,3416445),(1096,98967590600828),(1098,563003285641101341),(1099,50582903848990),(1100,10551893420373096783894),(1103,2213825487468333629454),(1105,3416411),(1108,13960339654),(1110,1040432130981970062),(1111,12483526717),(1112,11437526317883373985814),(1113,1053968764360220768),(1115,8043600154838469697559),(1118,113812004274351),(1119,1044948926762188973),(1120,12550627421),(1122,94905289007684416478355482),(1124,792727553399988360),(1125,3383667),(1126,4612208486565724749856),(1128,3039543),(1129,102816753819802),(1130,10551893412126692392977),(1132,2170465435547780508135207559380998),(1133,104580717454789898616668252),(1134,13872496542212319518776),(1135,13872496542762679066649),(1136,7852679198),(1137,3416435),(1138,11142315338119445266446),(1140,10201014327),(1141,1053944579064004651),(1142,8486322008206566809616),(1145,13208332681418425950255),(1146,1040451924406165709),(1147,121509928083611),(1148,1040432681274695830),(1149,15772434587),(1153,1630427866859126826),(1154,1058448728581857422),(1159,66196141946244982651985978),(1160,96218677321870),(1161,11585073225236054728730),(1163,3416427),(1165,12322785372643577421855),(1166,927808051544481870),(1167,118761148981398),(1172,13893189833),(1173,14094508182),(1175,12986944727088460570656),(1176,981897980947316763),(1177,104576031409769848825667615),(1178,10551803340134145040398),(1183,120402764980251),(1184,1035946675645563080),(1185,1053962167894270027),(1186,6715263390866586460175),(1191,481935743771099215),(1192,563003285842837578),(1195,14765744338),(1196,17044175241230),(1197,1441220603993653277),(1198,381),(1200,134702725243050),(1201,990895282450432033),(1202,127007687565462),(1203,563003285842886688),(1204,4026990640),(1205,1441220608355901472),(1208,127008761110697),(1209,12987052816778052313120),(1211,127008090169494),(1213,1040455772025577647),(1214,1053908291220725859),(1216,1414190210337841178),(1219,10551749296938616569873),(1220,1292566082363932698),(1221,11806753962473153822752),(1223,14094090329),(1225,14496194583),(1226,14020966716625668972576),(1228,11806974655902626807840),(1229,94904624852840169098043423),(1230,63779392602162),(1231,4026990624),(1235,14315123789751940145186),(1236,122407096840658888262115334),(1238,12987070831177367224352),(1239,32947139713105627372126242),(1240,120410617757883),(1241,11031603344631304355874),(1243,15839617250),(1245,63140865388218089501526482497327923234),(1246,2312442300355490579888528234397719),(1247,63140865388218089759925032312006836290),(1248,12214280222),(1250,335),(1253,129207382007965),(1255,11812593830),(1256,1630361895557636173),(1257,11806600820294681067575),(1258,123315045737123898500644930),(1262,14905419600110645796898),(1263,15503999177),(1264,1801502528748806162),(1267,118760544854169),(1268,127558852616358),(1269,1378133375638200343),(1270,129207784661197),(1271,120960977551517),(1273,102816485294234),(1275,10404369013427910443035),(1276,1441220604195176480),(1277,1441220604195110944),(1278,563003285842821152),(1279,65288746528717261354746001),(1280,842273747780182166),(1282,11806479223651947700256),(1283,127558852821199),(1287,13651153627726985224245),(1289,14020088512500852293692),(1291,563003285104230429),(1292,13651153631026661310514),(1294,127005338452137),(1295,129206576603281),(1296,37783174879837282938126358),(1297,1058460275534569670),(1299,3652689537967054798854),(1305,32342344752912628957028366),(1306,11437499272096421175334),(1309,19949416053143706691321862),(1311,96722108912585906745434144),(1312,1558361475654434842),(1313,1035927976296177703),(1314,129207784546474),(1315,113259361722383),(1316,409871001766641678),(1318,927843788289327131),(1319,702614322387607579),(1320,129207784284330),(1321,122105197404644304371384354),(1322,792375319070627035314632597536),(1324,96768768688283),(1327,113256140496911),(1330,8375664084311025746090),(1331,12683968544),(1333,1245217),(1334,981897974974750798),(1337,14630494238),(1339,120958829625377),(1340,8634112154473641828406),(1345,98967926202398),(1348,12416573609),(1349,52778705829910),(1354,10552375365462783164430),(1355,119853277749278),(1356,129206509478086),(1357,409860003831472142),(1359,129208119345182),(1362,927841582420713487),(1363,120406858768467),(1364,13208386729564038815782),(1366,8117288054694178029595),(1367,66498484090639526938230929),(1369,11812593819),(1370,129208053096635),(1372,98967590600824),(1373,13355924648408021327914),(1374,101167352135833),(1377,124806650757288),(1380,129207314825403),(1381,10201014302),(1383,927827290380279867),(1384,1040432681274720431),(1385,481918149437284378),(1387,8707854109071897649292),(1388,111833718681875605451677746),(1389,11437499272096421175318),(1390,1058448728380383377),(1392,8043618185727237677083),(1394,981897975645864011),(1395,8634112156672665083962),(1398,6862873409089941487648),(1399,1819512527466627115),(1400,30225580672271335360290833),(1401,1035926881885814886),(1402,1035927977906790439),(1404,129207314784426),(1405,129207784317098),(1406,96722773211589328304013344),(1411,122408351372412926619615298),(1413,783685163061567514),(1414,11745411121),(1415,747805852612901954708832616486),(1416,11289920815357093109783),(1418,126450683093025),(1419,129204428857489),(1429,14351864157160289329175),(1432,213862125977699),(1434,549957784193497929607120731413282958934050),(1435,122406174417886809864421391),(1440,8117414155484147163281),(1441,123323642009937538569273382),(1442,86441553765684210439553055),(1443,2028404384168196360188290884845583),(1446,100066027577372),(1447,119854821285981),(1451,14955417426364607916704153666395979791),(1454,34456821090472030252523526),(1456,14020088509750865256508),(1470,206716307021912),(1476,6493974569610130817105),(1477,2535548817784198423396314847182882),(1480,584374197137547170308611612812),(1481,66196547657538609962229900),(1484,7674566196924947480712),(1489,113261912113209),(1491,539769061058762446553242501160),(1493,104576031436796394391986205),(1494,108203104088588605979025455),(1495,11585609222867454459951),(1496,10552519497143533436942),(1497,927843781712404495),(1501,927825092632322126),(1502,837753100084912186),(1504,85769960824925),(1505,927827291655610446),(1513,981886981669904411),(1522,129207784521915),(1526,7969817691493806317713),(1542,7674638256169058181262),(1549,8486340044054076768371),(1554,11745443985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561499 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbea175c3470c6d 0xc7a1a3c45507b6 0xbea18fc3f707c2 0x262408142e585ca) (w 0x424194897686ef 0xf841de83f687c3 0x139c36b43298652 0x12041948a450056)) (q (w 0x101c3a881748653 0x119c02781e70266 0x15c33285650a9a 0x103602b8b2a87c3) (w 0x14d222ac0910399 0xc46259849f0622 0x262a213c427133d 0x2cac1e94459851a))) (q (q (w 0x1b34290839507a7 0x2224081446180ae 0xc844f4446b84c6 0x11ce1d08a1e8643) (w 0x1cca244c9c51235 0x15a417082df02ee 0x193425b44938bd6 0x125e4cc8014892b)) (q (w 0x15944728b471001 0xf4a24cc0570cca 0x15c46c43d380ae 0x71602b81c4893b) (w 0x1572000c0570001 0x15c2af44ab80ae 0xbce02b82f28967 0x174a25ac0570bed)))) (q (q (q (w 0x15c2fc44c380ae 0x134e02b854e899f 0x149226ac0570aa5 0x15c4d444d780ae) (w 0x13e602b8a3a89ef 0x18a20a8c05702a1 0x15c58344fb80ae 0x149602b89d48a37)) (q (w 0xd72297c057166d 0x15c4df435d80ae 0x150e02b8b5c8a83 0x5d22a7c05716ad) (w 0x15c201417580ae 0xf5602b83d48807 0x155210ec0570439 0x15c2b8455380ae))) (q (q (w 0x136e02b84da8aab 0x17ba2aec05715e1 0x15c19b455f80ae 0x21e02b8086866f) (w 0x9222b5c0570cad 0x15c10d424980ae 0xe6602b83988437 0xb122b8c0571715)) (q (w 0x15c0df42c580ae 0x15e02b8358837f 0x1f4a1accb1104c9 0x178416f458381a2) (w 0x1f3444c82b70b1a 0x167c2f0458b8122 0xdb61b680148b33 0xb822d0c99513b9))))) (q (q (q (q (w 0x16e4082829d853a 0x18842a685670bd6 0x16ee1a486368b47 0x16ec01083490fc5) (w 0xf0447b89568ba7 0x13bc26c45ed8b76 0x42432d84830352 0xd2401080270bda)) (q (w 0x16ec1e089570ba6 0xd242dd80211046 0x5241ec816e89df 0x21120b7c309089e) (w 0x16ee00a869503fa 0x211c08380911835 0x15342b385b90b76 0x13bc01f80590c42))) (q (q (w 0x1b122ddc16f0952 0x103c1fc87b308b2 0x293c3b2445987fe 0x1df22e9c7031516) (w 0x2442e9801d1782 0x219c2f5845907ee 0x4341dd86210a9a 0xe4412683bb07da)) (q (w 0x5bc49484a90716 0x22fa1f6c5bb0692 0x108c212813f097e 0x8c17282b3056a) (w 0x24a40f080190296 0xfb406b89b1085e 0x121200cc34902de 0x13bc00c83ab02de)))) (q (q (q (w 0xd24411863e8033 0xd240f0801900b2 0x28143ea416f80b2 0x7863eb87570eda) (w 0xcfa172c14305d9 0x1a1a1f6c3490776 0x10cc54a8baf115e 0x15342b486210ace)) (q (w 0xfb418283df046a 0x10bc0a384850756 0xfc0b780150032 0x18dc17282ed0046) (w 0xb961a484310692 0x1a8c52180451041 0x12a408688970242 0x10cc17d82130122))) (q (q (w 0x1cc3e083c105de 0x12141ee839106d6 0xd241d584d90352 0x2f40b780150032) (w 0xb9401080d3004e 0x1b5450b87108243 0x1cd435441a98e06 0x6a44c386ab11da)) (q (w 0xe4437586210ace 0xe3c086838b05fe 0x2f400c83490952 0xb9406b802101a6) (w 0x5bc00a81210906 0x43611082668033 0xb9401088230031 0xf0421640198692)))))) (q (q (q (q (q (w 0x88426984c28243 0x13e20b7c26311ba 0xcd455d84c90376 0x2aa432186648353) (w 0xb9624d801c8377 0x1bcc51983610f4d 0x162c32c81c901a2 0xb943e884810fae)) (q (w 0x8c413b870d0fba 0xb963b98269009e 0xa4460873f11b5 0x160c3ee801d01ae) (w 0x163c0c788a30fa6 0x2440a68899106e 0xdc417287810eb2 0x1ed43b98269009e))) (q (q (w 0xb9608d87b48053 0x2234176c0290029 0xbbe3b982e50462 0xbba024c1ab0091) (w 0x1c342418145013e 0x1220a2c7730e22 0x9a2024c4830462 0x22440c086590b16)) (q (w 0x12400a87cd04a6 0x1c3413b8711028a 0x73c15440498ee6 0x6b4157873b0876) (w 0x1dcc1188029002a 0xbb2014c7110092 0x290423f4049852e 0x7dc48284831286)))) (q (q (q (w 0x1e9c45185e105c2 0x3dc010858f0b1a 0xadc3e980bd0206 0x1f3456880910356) (w 0xa4024823104de 0xa63888269052e 0xa4024c2e50e21 0xb2414585588053)) (q (w 0x17844b586830d2e 0x96c34541458b3e 0x10dc1ea41818baa 0x11241fc83190006) (w 0x15fc43380a7014a 0x1bdc131846b0b9a 0x15a0d6c097022a 0x215c22483f90006))) (q (q (w 0x159c43380a70206 0xe04b81150afe 0xf5c04484d30ae9 0x29c052800500ee) (w 0x150a002c23f022a 0x2421b831702de 0x40c42b844907f2 0x15f42c0858d0c6a)) (q (w 0x14ec132823f000a 0xc33a85cd11be 0x102408a8097035a 0x1626985588007) (w 0x303202bc4810ba1 0x211c02981230216 0x14a203bc847070e 0x21c34140898436))))) (q (q (q (q (w 0x173c2a640878596 0x29e12088f8814b 0x45648988590661 0x1f1c433897307a5) (w 0x1df2091c4390e56 0x18241c9837b06aa 0x31c269416f8c42 0x86e24389de835b)) (q (w 0x7dc4ee873d0029 0x9062af8634847f 0x13412dc4d50af1 0x130a154c4650fda) (w 0xb9620684610802 0xae415d81730405 0xbb619887e91092 0x144203bc20d00ed))) (q (q (w 0x17ea125c2550496 0x10344ac425589aa 0x53c0aa855906ba 0x16e40f281e70322) (w 0x28422741558a9a 0xd0c19340a1839a 0x73624186528323 0x71a0f2cb150f59)) (q (w 0x71e0f981f5030e 0x520f9c9ef0c9d 0x167412282db02aa 0x3ec0c78549089a) (w 0x1754397867b01fa 0x1c0c15f821f0b3e 0x1ac327871f0f52 0x12ec4f440fb908e)))) (q (q (q (w 0x7dc0f5880b03ca 0x1a40388015007e 0xcc085838700ee 0x211c53580130c9e) (w 0x4a203bc0fb04b2 0x2c44ff884f0072 0x42c03b8271013e 0x114c08884510866)) (q (w 0x211c535814b0026 0x34c0f9801903a6 0xb4a01cc0490c9e 0xcc09880f50116) (w 0x19c18e86b900ef 0x444084801300d2 0xcc01283431726 0x211c3278a6b0216))) (q (q (w 0xe6327803901a6 0x1132058c2bf0d0d 0x106a07dc82705b2 0x1814451893314e6) (w 0xf0a07ec63b066a 0x234098415585f2 0x193c0aa8109068e 0x556535809f108e)) (q (w 0x8dc343848914e5 0x8401388ad002a 0x3f43a1832902aa 0x21540358391057e) (w 0xc2c17f867d0072 0xebc535809f063a 0xe441be40fd8092 0xbfc33e803910aa))))))) (q (q (q (q (q (q (w 0x26dc25386ec82ab 0xdac0aa87430652 0x27c07e83f70222 0x3f618e830b14d6) (w 0x211c535840f070d 0x14f45398a1282ab 0x199c46585690cf6 0xebc10f85170a0e)) (q (w 0x74e15f83f70652 0xfc402b82bf0765 0xe442a806b03a6 0xc2c11b804904e2) (w 0x15e07e8155063a 0xe4402b837d0e85 0xbfc33e803910aa 0x3f61de83f280af))) (q (q (w 0x2441ed8aad01f5 0x3f408583fb07e6 0x279c1388387011a 0x211c327803314d6) (w 0x15e02b815500d6 0x15e02b83a7108d 0x25a40fb81431819 0x3ee32788470216)) (q (w 0x55613b8abd0b29 0x145c2878a1f0905 0x14da0e9c8470a2a 0x7dc0e985470556) (w 0x14f4109815512d2 0x21d408d8049057e 0x167c33785ff111e 0xafc07d41d3846e)))) (q (q (q (w 0x1c0c00e89c10092 0x2154035805703a6 0x3ee53582370072 0x26da0e9c5171039) (w 0x1240e984dd090a 0x1ac11b859f0cf6 0x11740aa853683d7 0x84c10c829909f6)) (q (w 0x4bc0d185050762 0x177c23c84df09c2 0x17fc47189170e86 0x74c0f582370a2e) (w 0x19bc02482370cf6 0x3ec33e81e50b3e 0x29ac035803910aa 0x68e2b084ce82ab))) (q (q (w 0x25a20f5c3450315 0x7434689c103ee 0x108438182b7017a 0x1d0c19a89331036) (w 0x188c085811103d6 0x211c01982370c42 0x1a4010807683d7 0xc2c19181f380e2)) (q (w 0x20fc1d781eb07f6 0x1ac02180570216 0xcc33e803910aa 0x55432780fb14d6) (w 0x202c00a41eb908e 0x1a40fb812b007e 0xcc04580a900e2 0x1d0c0c581088257))))) (q (q (q (q (w 0xebc1de8421066a 0x62e310862310aa 0x4c0c580ab1281 0x14405e802100d2) (w 0x27c138812b01e2 0x19f40f2803303d6 0x193c02b810b108e 0x29ac0aa80390086)) (q (w 0x84036405181f6 0xcc00d813105a6 0x4ae01981f281f7 0x8da0aacc250029) (w 0x10c21980490d0e 0xafc0288039089e 0x3ea0c5c04900d6 0x23405a801b04a6))) (q (q (w 0x42c04f83f70786 0x211c32780570072 0xadc41340fb8316 0x7ae078801b017a) (w 0xfdc054c0a90255 0x15c085808d0786 0xe40c588470c9e 0x42c07d827103d6)) (q (w 0x193c019806b0072 0x3f207dc18b108e 0x83400a40fd87d2 0xdbc095c4dd0bae) (w 0x94c05a80fd0212 0x1d0c094833504ae 0x1cfc0088013039e 0x9c15b806900da)))) (q (q (q (w 0x83c00d80bd0042 0x1ac02b810b01e2 0x113c33e803910aa 0x211c327803300a2) (w 0x2a200dc0fb0316 0x62c42380570216 0x2e2013c64f0036 0x2a60088071030e)) (q (w 0xb4c0ea8ad700d9 0xc1c08480a90252 0x15c085802707f6 0x62c423803300a2) (w 0x193c00d808d0116 0x4240e88b90804f 0x1b400880130252 0x9c4b1802100d2))) (q (q (w 0x62c00d808b011a 0x42c32788470066 0x8441e401b80ae 0x193c085896301f2) (w 0x2c40214027908e 0x10cc13581470092 0x10440288057004e 0xcc11b803900d6)) (q (w 0x9e00d88470c9e 0x2a62198a130091 0x223c05480770d19 0x211c327810b0bfe) (w 0x13740fb85b480ef 0x1cfc1b7868d0e86 0x19f400a80770086 0x9401180530042)))))) (q (q (q (q (q (w 0x14402b803f0286 0x42401c885500d6 0xcc11b840f0822 0xadc00d88470c9e) (w 0xcd40954021804e 0x83c3a180bd06de 0x215402183290262 0x19f4423864f0066)) (q (w 0x13744ae81d28047 0xcc107836e80a7 0x1da054c8470c9e 0x8c02980a901ca) (w 0x1b405580af0092 0xadc01084f300d2 0x42411b8033004e 0x1044327884700d6))) (q (q (w 0xe4085801b081e 0x29ac028849b00ae 0xc940128b988037 0x48431b814b0026) (w 0x193c535810b01aa 0x3d2010c01b108e 0x34423980330086 0x21aa011c01b0216)) (q (w 0x9e00d864f01a2 0x15342e782db04c1 0xfc0f281571016 0x1674016873f002a) (w 0xe6423864f0066 0xe4012838700d1 0x4a400880270426 0x42c01182d1059e)))) (q (q (q (w 0x211c019802114d6 0x34432a82710362 0x10a011c01b0c9e 0x8c0468a770306) (w 0x193c00d802114d6 0x8440384023908e 0x2340948011070e 0x258c53b82d1059e)) (q (w 0x42c01681430086 0x6c068802114d6 0x9e423864f0066 0xe604582cf01dd) (w 0x44024c2111191 0xcc01c81a50252 0x29ac32780d1108e 0xe22028c10b0036))) (q (q (w 0xd3c0c383a1011a 0x14e008806900ce 0x23402083050211 0x3d407780350086) (w 0x94029812905a2 0x8c01c8051004e 0x42c01080d10066 0x211c3278a6b0036)) (q (w 0x6c16880cc8043 0x8441d440238c9e 0x4a4008810b0222 0x193c4238a6b0046) (w 0x34411a8020804f 0x4a45f6801b0c9e 0x42c53588470046 0x193c0688039004e))))) (q (q (q (q (w 0x124085801b14d6 0x34401c81290022 0x193c535801b0216 0x211c0198023108e) (w 0xf3c26b40118c9e 0x6242998995072a 0x10e44fe896716c2 0x17fc447880f057e)) (q (w 0x153200dc59f0bc2 0x8cc1fe402182ea 0x264c197402387f6 0x24bc17240278d16) (w 0xce2cf862b1012 0x1cd201ac0c70d15 0x2772004c0090016 0x81c00a400b89ee))) (q (q (w 0x1060cf80148073 0x10e1d288990029 0x52024c0e70029 0x266437d405185ce) (w 0x15e25585a880a7 0x15da033c7f90f31 0x1b644fc806985ae 0x17fc43a859f0bc2)) (q (w 0x4d409981e880e3 0x14e502805280ef 0x1aba045c1c711f1 0x2363b8870f0a4e) (w 0x52c22b80131711 0x124a054c12d0866 0x25ac4d340ab83f2 0x2d65be87c2815f)))) (q (q (q (w 0x22e0b380a70115 0x2e63be8375083d 0x10d2066c0910651 0x22a072c03f0cc2) (w 0x1a2c0828091007e 0x1bb2045c6210ace 0x2f4c21c8aed013e 0x19c0b380c90ee2)) (q (w 0x7dc39e40e78116 0x39c3b187a70db2 0x1d1c4b982e481cf 0x219c49787670ee2) (w 0x87c17640ef8c42 0xf6164803c81e3 0x145c4b5869712e6 0x1c5c3f387710662))) (q (q (w 0x19c0648ae117a6 0x15342f5862110ce 0x1d7207ac59f0cde 0x2e416184390246) (w 0x18842b381050d16 0x1d3c50287b48173 0x1d9407dc7b301f3 0x228c24d80f50172)) (q (w 0x39c2a685eb0bfe 0x3ae1ff80ea81eb 0x6f417681a1072e 0x9fc4b9821f0662) (w 0x1d8c3d2874d043a 0x3d438e879b0f32 0x18242b3849b01ce 0x173c2f5862110ce)))))))) (q (q (q (q (q (q (q (w 0x7642cf866f0a9a 0x3c52440e78022 0x19dc20084ce81eb 0x2ec421c89670a66) (w 0x24bc4b9817503f6 0x119403387670ee2 0x188443385670366 0x39c00a804f00ee)) (q (w 0x3f6008854d0b72 0x146415c85c502bd 0x133c4d385a7096e 0x12cc26984d50c9a) (w 0x2da085c1fb001a 0x17cc2558339001e 0x48e0f4829f166a 0x7ec0fc810b11ca))) (q (q (w 0x6cc445829d018a 0x1d8c3d2897302de 0x3f43cd879910aa 0x39c00a804f00ee) (w 0x182443385eb0b72 0x18842a688e30ace 0x39e1b8849b0bfe 0x1d9207ec4ff0fb9)) (q (w 0x120427840ef81de 0x165c4a7412b81ce 0x1d9c3b8876d08be 0x2f4c4978439135a) (w 0x4c603380c9018e 0x22c05c80fb01dd 0x4ac2ef81310d16 0x17fc48b88a301ce)))) (q (q (q (w 0x15342f5862110ce 0x119c066813081f7 0x219c07d80150366 0x33600880e70c42) (w 0x25ac3a6851b047d 0x17ac198871312e6 0x153436c82bf10ce 0x1d8c3d287a70c42)) (q (w 0x1c743cd879910aa 0x102c2d640cd819a 0x1a5c29585370592 0x1c5c35e80d9133e) (w 0x1dc428b859f0cde 0x244586846e81b3 0x39e0b383f501ca 0x1d6c3ee82bf1225))) (q (q (w 0x4ae3a882f681f7 0x2782098c09107e9 0x9dc1ab41338002 0x163c43a87e50a7a) (w 0xafc08a41438fda 0xafc0988142828f 0x83439e41438192 0x20241f28a9a830f)) (q (w 0x22c1b180148317 0x14820cfc0cd1262 0x1dcc3b2843905ba 0x1e5a0cfc19f0316) (w 0x1d843ca874b140a 0x1f9c2958772838f 0xffc0c581cf8ee2 0x15342f581c7089e))))) (q (q (q (q (w 0x294a0c5c0cd033e 0x12ac2a5824f0576 0x50c00a41d189a6 0x9345114143902e) (w 0x796369840f0222 0x267a0a1c1430f2d 0x1e5c15f81431746 0x8120a1c0cd0ec2)) (q (w 0xd9c27e405980b2 0x7dc258824d067e 0xb8c29d840f0222 0xc2f587f50d7a) (w 0x26b426886350c5e 0x1d9438b876707fe 0x1dc43b987470fce 0x200c3f287b48007))) (q (q (w 0xef439c89650122 0xe441cf824d0222 0x32422783ff0cf2 0x62c22783090006) (w 0x2392001c19f0286 0x12bc1c6814d007e 0x16618480588287 0x904350418b8f0e)) (q (w 0x22a41c883a707f2 0x113c18483ff0f32 0x67e00a879b0e3a 0x2ae2a680ab0db1) (w 0x3343c3818b033d 0xafc4cf40cd8006 0x3343a6827f0f4e 0x4400187630f4a)))) (q (q (q (w 0x3360d788ac8007 0x62e0d9808b0029 0x15620cfc1670dd9 0x101423041eb881a) (w 0x212a019c8090066 0x62c0238119127e 0x18243b087650d36 0xfc06641f38c42)) (q (w 0x3360cf809108e2 0x1824062810b0245 0x16e403b84710c42 0x6cc0fc81fb0a9a) (w 0x1a94091c97302de 0x7f4351869f0d5e 0x33400a8a470b46 0x17fc31588e303e6))) (q (q (w 0x130420a849b0b3e 0x111c22b40cd8006 0x100c26d41f38726 0x7cc142856103eb) (w 0x57c4ee889e840b 0x136a103c289050a 0x17a443381f3058a 0x12ac2d3820713f2)) (q (w 0xafc04a809d09aa 0x81e102828e813b 0x112c343420f8432 0x8463b986dd115e) (w 0x2774271851b048d 0x7ec0fc877312d6 0x545d9817502de 0x1dc43b28973030e)))))) (q (q (q (q (q (w 0x13043b387170ec2 0x167c315854d0bd6 0x86456c89948467 0x27e404e828f0a3e) (w 0x168c3ee81fb03f2 0x61c00a8467009e 0x1ecc0c580bd018a 0x126c3e187290f2a)) (q (w 0x19ec2a685eb04b2 0x8fe2ff88e30b3e 0x48a0eec1dd0cfd 0x167c31587970f8e) (w 0x151c22384e28247 0xafc28b896b0d0e 0xa740fd81f90246 0x15342dc85eb00ee))) (q (q (w 0x1b62091c59f0cf6 0x1c6c3cb835d015e 0x2be027804b0f16 0x9064b589bb0d0d) (w 0x7e43da82bf0a2e 0x1dc14e812303f6 0x15342dc85eb015e 0x1b62091c59f0cf6)) (q (w 0x4143cb82bf03ba 0x61c00a81230316 0xe944718233047e 0x126c066854d0bfe) (w 0x3362608003082a 0x9020eec47b0c4d 0x163c2c6888f0bc2 0xde4196890e8467)))) (q (q (q (w 0x180c43382ff08ae 0x2442f085e907f6 0x14da11fc47505c6 0x15c42d684570ce2) (w 0x9063a28405058e 0x233425b851b0c95 0x7fc10082410b8a 0x1d141ff8405047e)) (q (w 0xc24d87730a2e 0x1d1c3b887170ece 0x1d841cb80470fce 0x8fe066869b0eca) (w 0x7cc2b681b90061 0x219c20682a100c6 0x179c2f488190ae6 0xafc4fd846f0bc2))) (q (q (w 0x1f7410f8397023e 0x1ca43ad86af086a 0x1b643f4875c8063 0x184c31c81dc80c7) (w 0xc208fc2f3096a 0x18c3ca403180c6 0x10342b540318062 0x17642ac85670373)) (q (w 0x8040ff806904f2 0x66c25585ae80d3 0x288442d809b0337 0x7fc04680c500d2) (w 0x1abc21a87dd043e 0x1a63e187290eb6 0x1b341d2860901d5 0x572046c54d0c42))))) (q (q (q (q (w 0x3ae2d48b3511a2 0x26404d815d8956 0x9fc0ff820109da 0x1cac3e386b1043e) (w 0x232122c49b0eba 0x52c4e5408d872e 0x1b6c1fd8307049f 0x8cc46a89350122)) (q (w 0x1d434c81ff0402 0x33426080030e2a 0x7fe28b823f057e 0x4d40da851b01d5) (w 0x2334246817b0636 0x9fc2e2885b0c92 0xafc28b81ff043e 0xc4034849b048a))) (q (q (w 0x3ae26080cd047e 0x9fc0a381011441 0x1a407584290c4a 0x1304066823f0062) (w 0x1d2c03887968063 0x33426080310f16 0x223c0df4031847e 0x1a62f183cd0636)) (q (w 0x70c32488cd0b8a 0xafc28b821f140a 0x1ed43a78595008e 0x1ea43d987890d46) (w 0x1ca42ae86ae808f 0x238c09140eb8f86 0x1a7a091c1b30bfe 0x48c3c5871b0aba)))) (q (q (q (w 0x8fc023803101d6 0x130400184150936 0x18440ee4031819a 0x47a023c4c30c72) (w 0x14e40f989730802 0x17a446587f510ce 0x126c17185e10bca 0x1d843b38003082a)) (q (w 0x3ae3b885170eca 0x19bc20282c70079 0x1c5c2cf81cf133e 0x1dc43b985170fce) (w 0x1d943b980eb007b 0x334260849b0fce 0x1f0c260807081d7 0x20d208fc75b0fba))) (q (q (w 0x267c12e85b9081a 0xafc08f84670a9a 0x1ca43ca875b0fba 0x146c023411f8f86) (w 0x284c0f989730886 0x17a4465888f10ce 0x145c3a885e10bc6 0x7044ae8546808f)) (q (w 0x27ec4fc81770406 0xafc28b804712d6 0x126c3a887150eba 0x93a023c4c1082a) (w 0x53404886f30642 0x20644248adb05d2 0x87c17185e110fe 0x29451a41bf84fe))))))) (q (q (q (q (q (q (w 0xaec15c820302e6 0x1f1c395827f00ba 0x5cc0da815c814b 0x212456d82a1001a) (w 0xcc42f0887f1032 0x130424d80c5014a 0x1f1c395827f043e 0x21d40cd82a4814b)) (q (w 0x80c0b98a350b8e 0xaec15c80990136 0x6fc052811508d6 0x174260872b0f8e) (w 0x1492052c27f043e 0x26c202848d0966 0x171446680c5026a 0x51c42d8a210c92))) (q (q (w 0x9fc05282bf0a2e 0x10540918047043e 0x174075811f0982 0x126c00180cd0062) (w 0x101422385c88063 0x1924466809b0aa2 0xafc0a38a211196 0xccc3cb85e1043e)) (q (w 0x1c6c0e3874b1746 0x3ac08f80310f16 0x3040344031819a 0x281432485c5119a) (w 0x165415f8517028e 0x1ea43d987b50e9e 0x105406680eb0062 0x78c00140318006)))) (q (q (q (w 0x4400180190062 0x1dc410887648063 0x1e5c0278a94808f 0x1cf400a8baf0d0e) (w 0x1a0c2b3856903ee 0x22bc02ec6210a9a 0x1d72034c4330062 0x30448980fb0d0e)) (q (w 0x15344cf8569169a 0x1a42198047115e 0x52c018821a80d3 0x1ed2034c00300d2) (w 0x1ac11b811b0162 0x42a034c43300d2 0x23940b780770dce 0x13c4b980c1018a))) (q (q (w 0x126c5e181230316 0x15342dc859f0c56 0x1b940608ad280d7 0x2ebc431806b0f5e) (w 0x15a40fb873d002a 0x22bc2a6805d0d06 0xc40018415008e 0x1a6c15b8b40808f)) (q (w 0x2f43b281190d0e 0x154202ec7710316 0x5f44c783af13ee 0x149428d85870c96) (w 0x105424d809f00ba 0x145c3b2876701b6 0x198c2cf866f0316 0x25cc06c87710b6e))))) (q (q (q (q (w 0x20ec2f5886712d6 0x1dc43b287730a9a 0x96a02ec49b0ec2 0xfc4376406b801a) (w 0x41c048819e814b 0xcb41bf860b074a 0xbfc07280a50856 0x39c4bd8167017a)) (q (w 0x239404e806a8163 0x2c400a804f08ce 0x1f740c582bf018a 0x1ca43ca87b30faa) (w 0x964243849b0f86 0x22b2035c54d0b72 0x294216402b8056 0x22c4bd839b017a))) (q (q (w 0x15c0af409d890e 0x210c03b8173001a 0x13c23388e5018a 0x96424d81230316) (w 0x11c202bc54d0b72 0x2bc1ae8499001a 0x1cbc33f89a70446 0x65c15f86d912d6)) (q (w 0x1e2c38d87910f2e 0x15e2cf85e100ae 0x10ac19682a70055 0x2f417f80a50f12) (w 0x22c4bd8167013a 0x10540358057002a 0x18240018069090e 0x11c02e80310c42)))) (q (q (q (w 0x80a015c00300d2 0x5dc13c8195011a 0xafc4fc87f70e5e 0x1ecc3ee821f043a) (w 0x1f0c39487710eb6 0x167c2f081e1038e 0x1fa2023c02b0062 0xf63b28747007a)) (q (w 0x1d7439587c701e1 0x176145820280af 0x25ac16087510e2a 0x15c28b8a0513f2) (w 0x122c178862680af 0x408586130922 0x1dc0b7800d018a 0x13c23388e50366))) (q (q (w 0x17844b9808d00ae 0x158c2cf867b0c56 0x15342dc85b70cc6 0x11c01e80f900c6) (w 0x105424d81c703c2 0xac2cf85e10006 0x136a000c0110062 0x7cc4b984cf0802)) (q (w 0x400c80028057 0x10d41cb80848003 0x153201ec7950d5e 0x13c2d981f90926) (w 0xf40c3801511d6 0x1f0c1e087dd057e 0x1e5412c87b30ee2 0xc411b80030002)))))) (q (q (q (q (q (w 0x1852023c0030032 0x178406082bd0302 0x7c05440578b3e 0x274c05e86370242) (w 0x1f7415f89f90302 0x18ac2f083c1007a 0x1ca410e81f70b3e 0x15c37887950f86)) (q (w 0x1dc411b80010006 0x7e023875b0f66 0x1a2c21980bd0241 0xffc4b280910a42) (w 0x7c001844f0782 0x7e00082370f66 0x1dcc457844b0e25 0xf63b2801f0dba))) (q (q (w 0x112445680430c69 0x10cc3b78025177a 0xc340908091013e 0x1d8420a88790c6e) (w 0x1d940018001007a 0x3740608672804b 0xc3201ec22d04ee 0x92c14a809f01a6)) (q (w 0x10e1e0822d1512 0x2441ff88051131 0x1144229892b06b6 0xf044ab84330296) (w 0xc3404f86b2808f 0x267c05e80c1051a 0x400188af0316 0x2c2a034c025003e)))) (q (q (q (w 0x1e445268acf0116 0x1a6012803100d2 0x27c2198bbb0891 0x167c18681210c56) (w 0x10c00a804701a6 0x11e000800300d2 0x231201ec1310079 0xf400a8a5f01e6)) (q (w 0xf615f86e50182 0x12b4048814d106d 0x65c25d83071256 0x255c00a814b14be) (w 0x1ebc3da803d0086 0xc01883c1008e 0x52012c0250002 0x2f41864031830e))) (q (q (w 0x44012403d8122 0x170c1ac8848804b 0x158c101802b02e6 0x23416381bd10ce) (w 0x1fa42cd883b0b6e 0x1d8438b87670ee6 0x9400f87e70e8e 0x197a021c1d90002)) (q (w 0x1cac4b983ff0b5a 0xae443387a30f2e 0x20ec0de8091057e 0x9fc03180bf0b36) (w 0x26c083404780e6 0x10c24d804680d3 0x9400f80010006 0x119c01e81b28087))))) (q (q (q (q (w 0x10c00a80470ec2 0x7c00080030936 0x20ac4cf4001804a 0x9400087650b2a) (w 0x600180190022 0x1a2401f81ef0029 0x87c0648a9b1336 0xeaa001c54d0ad2)) (q (w 0x12141dc401f890a 0x150201ec015004b 0x27f44b389730802 0x1d8c3b085170872) (w 0x18ac3b387710ee6 0x6a021c59f0cf6 0x1e943ee87950192 0x11e021801d0037))) (q (q (w 0x1b644b5898100b9 0x2d1440981d313f2 0x1ea43d987b50f12 0x1e6403387650e3e) (w 0x159c2cf867b0bc2 0x1762a685690c42 0x188431180c90171 0x1e9c502874c80d7)) (q (w 0x11c00d81c700d6 0x167c2f0805d0086 0xf1405d401b8002 0xac00e87470fce) (w 0x1dcc3b587610a2e 0x18ac3b387170ee2 0x10e000859f0cde 0x2672023c5010a8d)))) (q (q (q (w 0x147c10c8995154e 0x7e405e8205051e 0x5dc01280150366 0x1f743ca89f90db2) (w 0x18ac2f087c30e52 0x7412c859f0cf6 0x17620689a6804b 0x1b64038827908ce)) (q (w 0x1ca43ee875b13f2 0x1ae2cf85e10f86 0x80c2ac835d1025 0xaec0ad817302ae) (w 0x87c19888490572 0x1f443ae87c70e56 0x1c54145850080e3 0xafc4fc896b0a8e))) (q (q (w 0x1c428b8a0503e6 0x940e3806b00c6 0x19ec31585e10086 0x158c31085670b3e) (w 0x4260801b0b6e 0x151c14589ae8037 0x27e436c896b0a92 0x1ecc3da8517057e)) (q (w 0x6c012c7650e3e 0x13042cf85e10cf6 0x2d3c06481888037 0xeac021c7dd0f4a) (w 0x1ae3b887dd057e 0x259c20084050a81 0x167c33d843913fa 0x1c400f876280e3))))))))) (q (q (q (q (q (q (q (q (w 0x13043b387730a2e 0xaec52a81ea803f 0x1d7419882a50572 0x1cac404801d00c6) (w 0x17843d38bd30f8e 0x15a42db85630b3e 0x1c7427140858a9a 0x117414584470382)) (q (w 0x27e44b587130a8e 0x21428b82bf0db2 0xeac2cf867b0bc2 0x1304242806b003e) (w 0x178433d80250002 0x6e00d84c10b3e 0x1df426f83990739 0x146c0158145048e))) (q (q (w 0x17042e185bd0be2 0xd4c3be401f8b7e 0xb242b8840109f6 0xcc427a81cf0a6e) (w 0x7c112825904fe 0x25ac18885050106 0x19bc3208663122e 0x16dc2ff85eb10ce)) (q (w 0x145c31087370b3e 0x1dcc3b58ae70a9a 0x1d9c38b87710eda 0xc30b83b6803f) (w 0x53404c83cb0ac2 0x142428282b90576 0x28d427a81f70ade 0x18c10f827f0662)))) (q (q (q (w 0x1904331801d0eba 0x11e42db85eb0b9e 0x1f1c39587d70a9a 0x6c00f87d10fba) (w 0x83c28240038002 0x9639487c30582 0x1ae0ca84e10995 0x94102851f051d)) (q (w 0x1262012c7290f86 0x1fdc062821902a2 0x1f0c00a88eb15a6 0x1e52042c7d50e52) (w 0x964012808b8032 0x267c0bb85b70cc6 0x80a012c6d9057e 0x1d6c13c85590372))) (q (q (w 0x1ac04281d9004a 0x219c33d891702ee 0x1b64021899f0ace 0x18842cf84790bfe) (w 0x1f0c39487cf0faa 0x6c00f8003057e 0xa2c02340258002 0x267c33d8447050e)) (q (w 0xafc2cf86d90e26 0xc440d140438e4a 0x29e43aa87510e2a 0x9fc143828b0582) (w 0x19ec32084470886 0x1c4c4cf80430cde 0x145c15f859f0b6e 0x7c0018025003a))))) (q (q (q (q (w 0x68a001c0010036 0xb040bb89d10792 0x267c343896b0622 0x19bc33d8641122e) (w 0xafc36c87370bc2 0x145c2cf85b70bfe 0x1ea43d987ad0f6a 0x22cc3d787650e3e)) (q (w 0xe000801b0006 0x150200dc4f10029 0x7e22b8449062a 0x120a012c1531091) (w 0x48422886530656 0x30437980bd0782 0x40018bd30ee6 0x1f7400e87b48087))) (q (q (w 0x1ed2035c001008f 0x1cac3e387970066 0x4c08440338f4e 0xe84036806f0076) (w 0x1ac440a812d0066 0x7dc37981d10da6 0x18c02b8099012e 0x1784048806b0eba)) (q (w 0x167c345803f000e 0x1f1c39587a71536 0x1dcc02180030fba 0x2441e0883e8027) (w 0x10c000868b0032 0x2c5a009c0030026 0x13c21a8015041a 0xdc43d287b301fa)))) (q (q (q (w 0x267a019c0030ee2 0x115a021c75b0302 0x105c00b862d0832 0xafc3d287b30586) (w 0xc01987950ee2 0xafc3d280c90086 0xce00080130ee2 0x109a021c01d00cd)) (q (w 0x743b2406b857e 0x4021806b00df 0x922035c0330026 0x1c40f988b10a5a) (w 0x19c077896713fa 0x1fa42db85630c56 0x1d8c38b876704fe 0x167c2f08ae1140a))) (q (q (w 0x2b84502876b0982 0x1a6a042c59f0bc2 0x19c4fe83990306 0x24c43b187170ece) (w 0x2b843f48a05010a 0x1d8a033c59f0bc2 0x4aa042c71701de 0x27e4502867f0516)) (q (w 0x6cc04282bf00c6 0x167c2f0896b0982 0x1ac01980670d16 0x1d92031c0130002) (w 0xcf41c5839113fa 0x25c35e88150212 0x8c18287630e8e 0x1ec12d40858122)))))) (q (q (q (q (q (w 0x28142ea828d0e2a 0x71c04282bf13f2 0x41401f800700c6 0x17842b380670d16) (w 0x4035859f0c42 0xce01980030026 0x4ca031c2c90d05 0x118c0748421087a)) (q (w 0x4140038623066a 0x19e34586210ace 0x1ae000806f0ee1 0x109c06480430f49) (w 0x4c000806b057e 0x22c42ad82628087 0x150c012855880df 0x31c037809b081a))) (q (q (w 0x259c1ff8026804b 0x943b280278872 0x1f9c4b583310592 0x1dc43b587630e8e) (w 0x16dc2b187670e2e 0x4c000859f0bc2 0x28fa037c0030086 0x1d32042cae10192)) (q (w 0x1ec00385550552 0x4145698181026e 0x214136868b0baa 0xafc4fc87390146) (w 0x784310856700de 0xcc009859f0bc2 0x27740a240338086 0x17844b5852f09a6)))) (q (q (q (w 0xd340e640438b3e 0x267a037c6f108a2 0x1bc00e86c5051a 0xc3431b8121013e) (w 0x151a037c0bd0782 0x1ba042c491091e 0xcc00180010182 0x1be009806b057e)) (q (w 0x8ec0bb81b5040d 0x178431582a313f6 0xddc2c7858d10ea 0x1f0c15f81030ce6) (w 0x24441f408d8e52 0xf0412c8371011a 0x89a045c7b30116 0xa1c03d81b5010a))) (q (q (w 0x175433f81770cf6 0x1b642cf899f0d16 0x1bc15f82590116 0x4c001800100d6) (w 0x1fc2a7406b8066 0x36c037c56f08e2 0x2443a3871708b6 0x120c17580df0ec2)) (q (w 0x1bac18681210b12 0xcc20a80010782 0x2f403587e70006 0x114c36e408b8d16) (w 0x1d941a084d10f82 0x1e8c35e83ff0222 0x120c0458091012e 0x4c00180010dd6))))) (q (q (q (q (w 0x1ac3f387470066 0x120c1958b4c8117 0x267c03986eb00ae 0xcc035808b057e) (w 0x600080030026 0xe088891f0211 0x5d2000c0110001 0x1a2009c5b900ee)) (q (w 0x9c3cb4033809a 0x1a6069819080af 0x52035c4690a81 0x1bc345408b8f7e) (w 0xfec1dd805e80df 0x236088805f87ee 0x2763cf80270fa1 0x1272051c3c90a41))) (q (q (w 0x99c0258221042e 0x2962db856308e2 0x99c132823b0a85 0x2bba054c1570096) (w 0x214440581b50956 0x2be04c809b0202 0xc1408880ff0005 0x2a408340038212)) (q (w 0x2a61d285cf0206 0x1f02058c51700e1 0x2e647a833b06d2 0x5200fc401003d) (w 0x7b400a40bf835e 0x31610580148183 0x52064c1ab0029 0x22f400a40cd82ce)))) (q (q (q (w 0x366488801481a7 0x5206dc1d90dd1 0x2a0c00a40df8dde 0x39e52c801481cb) (w 0x52075c9cf0029 0x2b400a40ef94ca 0x3c65598014815b 0x52079c73b0029)) (q (w 0x3dc00a40f9943a 0x3ee568801481ef 0x16a07ec1610029 0xf8c00a405b83b2) (w 0x4260b1801481ff 0x52085c16d0029 0x144c00a4115822e 0x4661cd8014822f))) (q (q (w 0x52029c0530029 0x16400a40a7814e 0xafc008899e802b 0x96437d89c10e22) (w 0x205400140598002 0x124424585048007 0x47e21988cc8237 0x4860c981f91061)) (q (w 0x99416381fb1379 0x178416f869704c2 0x48e2a685cf0b3e 0x1be2095c6770929) (w 0x74098c0590002 0x438180010e1e 0x1c3c00e87028267 0x4c400a8132828b))))))) (q (q (q (q (q (q (w 0x2a5c15f8880802b 0xb7454f81130e22 0x4cc38786fb0e06 0xcb448141318002) (w 0x65c184887b0286 0x1b342dc89170722 0x4c4385854d0bfe 0x4cc16e80150df6)) (q (w 0x4400087030002 0x2ae15f80aa802b 0x284c098c51b13b9 0x50e36c896b057e) (w 0x16400080310df1 0x25cc0a18710828f 0x167c43385e10cf6 0x1bec38781470c42))) (q (q (w 0x5437f87050dea 0x50e00081330e06 0x1bec02c80ab0e21 0xc40cb80010e0a) (w 0x4cc37d8143030a 0xc602c80010df2 0x68a055c9f90e21 0xa2c15d84050802)) (q (w 0x3940754143850e 0x1be4066809f014e 0x166099800100b2 0xd92053c0ab0df5) (w 0x17a443387030c32 0x1bfc02c8acb014e 0x40188695002a 0x5bc0a1868280b3)))) (q (q (q (w 0x1bd438784450d2e 0x1c0c1cb87030e0a 0x5452386ff0df6 0xc434a805903fa) (w 0x7d2000c0110002 0x22543cb401583e6 0x2018c7890dc2 0xdb40004059852e)) (q (w 0x2ae55a8000814f 0x2064c0c90001 0x8ac00040df81be 0x3ae117800081cb) (w 0x2099c2cf0001 0x6c40004143834e 0x35e06b8000828f 0x206ac0d50001))) (q (q (w 0xabc00040d181a2 0x576159800082b7 0x20b0c2b10001 0x1640ce4163856a) (w 0x5b602c822882cf 0x6620b9c0590449 0x164067417780b2 0x5f61188000819f)) (q (w 0x20c0c1a50001 0x34c000418785a2 0x6264b0800081a7 0x20c5c6850001) (w 0x16427c40db81b6 0x65602c89ea8323 0x2020c0410001 0xab4000419791a6))))) (q (q (q (q (w 0x66e56480008333 0x20cec6010001 0x164587419f8eb2 0x69617e80008347) (w 0x20d3c7930001 0x3bc00041ab8e1a 0x6be02c82cc81df 0x20d8cadd0001)) (q (w 0x1f34000411d823a 0x1260248000836b 0x20dccbe50001 0x3cc00041bf8fa6) (w 0x70624b800081e7 0x20e1c2690001 0x3f400040f781ee 0x71e0e4800081fb))) (q (q (w 0x20e4c2350001 0xe0c00041cd9182 0x7465008000839f 0xcda0e5c1cb0001) (w 0x42400041d380b2 0x42e08580008213 0x20ecc9f30001 0x45c0004115822a)) (q (w 0x7762c18000822f 0x2028c0510001 0x1640d440018052 0x1be02c806e8053) (w 0x92057c059015d 0x1642ad402580b2 0x2a602c80a88353 0x4a202cc0590245)))) (q (q (q (w 0x29e428440d981b2 0x48e04c807b00fa 0x267a020c04101b1 0x177428140d98b2a) (w 0x1f3a0f0ca790eba 0x35c0e441e392fa 0x3fc04541c98192 0x2ac0e483ef01d6)) (q (w 0x2fc01e81be8157 0x28643da403d81ae 0x30408c82131166 0x198c064810b02c6) (w 0x139208cc03d0b6e 0x5820d3c17d034e 0xe4062819914ce 0x120c0d3811903ee))) (q (q (w 0x35c0558011007a 0x2ae1098160807b 0x1d543a6812f0e95 0x4663f486f8818b) (w 0x1420b0c8fb01bd 0x40c08380bd007e 0x586242816080a3 0x9fc0ccc5eb0381)) (q (w 0x1d743ee81a78a9a 0x69e0d387a48393 0x5fc28580ad01e5 0x163443380510122) (w 0x9fc0e085e10bd2 0x9a028c01b0872 0x14408480f3817a 0x1460e48161034e)))))) (q (q (q (q (q (w 0x1c42f585310091 0x1d6c3a6854d12ce 0x13040e480510ea2 0x16640294051817e) (w 0x72437c870f1382 0x1532028c03d00a2 0x14602885950332 0x2fc0288155108d)) (q (w 0xac27a867680a3 0x1e843d3833108f2 0x1e9438e879b0f3e 0x15342f5874d0f0e) (w 0x1994321859f0c56 0x9fc064804880a7 0xa2024c54d0bd6 0x78c4a78033076a))) (q (q (w 0x1245a787950faa 0x1994328854d074a 0x16c40bb410980a6 0x314015845d036e) (w 0x1d6c3a5875d0bba 0x14c08487510eae 0x1994328859f0c56 0xac27a80ba80a7)) (q (w 0x1c3c38886ff0fe6 0x1be437a87050e12 0x190c2cf862b00a6 0x144053803d0cca) (w 0x54c0b6884880a7 0x1bc33b85c30132 0xcc4015896b12b6 0x1e6c3cf87a704fe)))) (q (q (q (w 0x17ac3c387a50e3a 0x167c315854d0b9e 0xe540d684c280df 0x24bc231894f078e) (w 0x1f544b389fd0066 0x1ca43ee8b4f0f2a 0xe9403780490f86 0x188c2cf862b0a9a)) (q (w 0x165c4a840498c42 0x24bc4b9896701d2 0x1d343a5875d066a 0x1243a887570eb6) (w 0x155a024c59f0c56 0x184290845f125e 0x1c0454b86ff0bfa 0x14c02487050e1e))) (q (q (w 0x167c310862b0c46 0x12602880a7007a 0x1ed4163802500cd 0xcc0de8191025e) (w 0xe942e786510fd2 0x1534332859501d2 0x1ebc3d980d915ca 0x1ea438f87990f12)) (q (w 0x1243a787030f5a 0x4402880a7007a 0xce00e8116804b 0x6fa00dc4850035) (w 0x9405f801b015a 0xce06480328037 0xbcc21f84df048d 0xec41da81730b7e))))) (q (q (q (q (w 0x25ac39b85050622 0x17ac12c87b50a2e 0x190c2cf866f0a9a 0x1eb42db86630cca) (w 0x22cc3d787990f52 0x6c01987b30022 0x42a019c025007a 0x2eac0c786f101a2)) (q (w 0x1e943ca87d5025e 0x1884311870f0f9e 0xf400e86650ca2 0x126019801b004a) (w 0xa402683011491 0x2b943c4801101d2 0x1eb43cc87af1166 0x199432880490e06))) (q (q (w 0xa601e801b0066 0x67432e846d0369 0x6c241802902fa 0x764020401b804a) (w 0xa608c870e804b 0x1fec388895b0da9 0x1c34540338e1e 0x1e3108567020a)) (q (w 0x110201ec4b30055 0x1d2c3a686db0186 0x10637c87570eba 0x1d3a024c8830661) (w 0x1d5c3a5874d1466 0x34c04585f50092 0x183432780dd029a 0x4540ea81870182)))) (q (q (q (w 0x4a407f8213007e 0x7640b18025056e 0x37c06480f902ba 0x12606b80258036) (w 0x92026c0ad0049 0x6c1df805181e2 0x1bc2029c04d090e 0x1f543d287950882)) (q (w 0x34402087e90fba 0x14c024805103ee 0x4401280bd009a 0x941c2801a8083) (w 0x136068864e8093 0x6c2408afb01cd 0x1e6438e808680a7 0x223c20e857b010a))) (q (q (w 0xb842f085e30c3a 0xadc1d780f7039a 0x3440ad851101ba 0xe409480eb0312) (w 0x3e405e805103ee 0x324020801b00a6 0x940268049004a 0x3ec0778178804b)) (q (w 0x32406080fd0072 0x6e00d8025019a 0x158c13080cb0add 0x2bc08240258b6e) (w 0x26cc0d1403988e2 0x85c13c82608083 0x12402e82648093 0x1f1c13f804d8fd2)))))))) (q (q (q (q (q (w 0x16dc2b187dd0e56 0x1dc01c405182ae 0x19942b286210ace 0x123409c80428073) (w 0x8c17f84a3094a 0x199432180910132 0x994025803f02ae 0x55c260803904fe)) (q (w 0x8e00d85b70ac6 0x2e8c3c5871b0099 0x13602785b70ac6 0xe402881570046) (w 0x18a011c01b0982 0x12942978a2713ba 0xe3419682ff01d2 0xfac1d387a50716))) (q (q (w 0x1e54357804902e2 0x8c3e187291572 0xfc025804f008a 0x6c0ab80510072) (w 0x190c24281cf0982 0x8e2db85630cca 0x14dc024c31b0255 0x9fc19881710a56)) (q (w 0x1f3c3e88af30a2e 0x19bc01187230f6e 0x12140e7859f0bc2 0x14dc02485388047) (w 0x9fc2f0866f0662 0x158c05588488093 0x55c4cf85b7056e 0x8c384870f0ff6)))) (q (q (q (w 0x1d440a840238036 0x1760b381e880a7 0x7e44d385ab00a6 0x11c4082801300f2) (w 0x15343a887150982 0x19942b286210ace 0xe2c19680e880a7 0x10c1f583a70e9a)) (q (w 0x14c01f804b154a 0x15742f0869912d6 0x1be43ae875b0b3e 0x8c38a87510eaa) (w 0x7ac05240238036 0x1cd427a80890326 0x1cac3e387d708f2 0x55c1d186650c86))) (q (q (w 0x4f2030c5b70ac6 0x2eb425584f5091a 0x48c04d819308f2 0x11c403b88510072) (w 0x198c33286430aca 0x16dc2b181570746 0x5ec2598b4280df 0x11c440581230136)) (q (w 0x55c25085b70cc6 0xeda043c6650c86 0x191c325861109ee 0x26741e3831b096e) (w 0x97412f852b0a6e 0x145c2cf866f029e 0x5ec29b40898136 0x79c0f4849d0502))))) (q (q (q (q (w 0x10a044c0890746 0x19bc091827f10fa 0x145c2db86630b3e 0x98409b806f0096) (w 0x158c030827f04ca 0x1e52030c1570b6e 0xbfc01f804f06e6 0x157447980870d5e)) (q (w 0x1843e1872903c6 0x122030c6650c86 0x1f4428b87e903f6 0x18439187b70f9e) (w 0x12030c01b0b3e 0x2144294800909c2 0x3c4e08264800b 0xe8c1108005093a))) (q (q (w 0x55c27a88f30a0a 0x1c3c38587110fe6 0x1bd4382870911c2 0x158c332864300c2) (w 0x6c002c5b70cc6 0x151c1af85c88013 0x20c0e9823d0d0e 0x564007873480c3)) (q (w 0x159c238810500c2 0x198c282867b0c42 0x199432183110b6e 0x1a1a030c59f0cde) (w 0x12cc3a7823d0a4a 0x20c030804b03a6 0x17743ab85050622 0x7843ae8a790eb6)))) (q (q (q (w 0x1c543a887550df2 0x19bc32186630012 0x8c2cf86650b6e 0xe9c0b540238036) (w 0xfac037c38d0722 0x12cc25c4083807e 0x79c007831302f6 0x8a043c7350376)) (q (w 0x55c40040238022 0x2963f487ce8117 0x2940fd859f0091 0x1c8c00d87d10a2e) (w 0x102052c7cf0f6e 0x1fa413d82c90f86 0x22c09a86970d06 0x144332856502ae))) (q (q (w 0x432020c01b0982 0x1343ca40518132 0x289c25282ff0106 0x1040fd81f900a2) (w 0xe4025804f008a 0x55c26080230472 0x1994321862110ce 0x6c05285b70ac6)) (w 0x73 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12281938034),(1,932357283320610930),(2,70730646769448070905454624),(3,17594266632199),(4,8634112154473641467936),(5,2028466281170160629202035841130502),(8,33),(9,130869909538296972857040910),(10,1010265462141132823406800273433),(11,126456119378017),(12,1794255),(13,46),(14,126456119107681),(15,517287686287241817771462964808039732551712),(16,30224916589484681816432654),(17,1035927981934198899),(18,8486186851839771033647),(19,4612122917621169643546),(20,100058779615262),(21,1010265462141227400649450840096),(23,1058472920119418994),(24,927827291051507744),(25,1441251946785931294),(26,409845160357314579),(28,581901338414065030778635681823),(30,58488567415348471098147049677762215942),(33,20771641853303566356222539050877313030),(35,15436537980),(36,68457777383740176032766089021243015200),(38,34231312589625696485019675499719548943),(41,4766816898164274765697350507945998),(43,62263258788374151342317594),(44,20771499876439061652454516574141038624),(45,116562259468335),(46,91284894117779835560706062),(47,1040451924943011990),(48,766338323979549662432692617156279226226894935412407787534),(49,68722698330144),(50,65288783350142316842197135),(51,2535583483127539207611893380538394),(52,120410282197149),(53,63140865388218089759947553059124158536),(55,106393515838857488785211408),(56,309521584107510472900524859424),(57,120408737988662),(58,119309226369078),(59,166029410197518),(66,208915598712892),(67,411081039993172492321773273191351543021582),(68,10381271327748231944895012817234088831044438782603904481494804422646153222),(70,1040451924137287830),(78,69521277867677805363585050),(80,127007485796494),(81,436897548071493664),(82,1035891143059365920),(84,1072090532207275337998464704534),(85,12617728051),(87,262474420197709230964178378775),(88,309521584070616984753105756192),(89,32989040082969),(90,25233760344),(91,12322780866295170981919),(92,1040451924339040370),(103,1270064574820999186),(104,1286299),(106,14698127515),(107,1794203),(109,8486331036854419079215),(110,1277980),(112,60150102410084754279964678472482504744),(113,37782879903088132489469969),(114,12282405043),(118,127243907139973097386860582),(121,5719053666135803428895),(122,3357663246469174509575),(129,1288047087694594070),(130,1288047087694594062),(131,1288047087694561294),(135,409870999954382877),(136,14564294809),(137,129208120205519),(140,819721655856398366),(141,203417369485362),(142,14765744333),(143,8154023894308744527904),(144,11142315362309238022189),(145,916146359717950851494646571027),(146,264946977058585738679398121486),(147,83571206004825),(148,12081004712),(152,2535548817784198423388617460539426),(153,12685058205),(157,127008425853042),(158,14905419600110310195234),(161,15772000427),(162,15436537886),(163,1925291),(164,14228775110),(165,121510733349021),(168,31133529438104465258635282),(175,10847144912192706764806),(177,11946770586),(180,1040455772025569327),(183,436892599731879950),(185,1378131176279400466),(186,1072086298937728802744458010638),(190,12282388594),(192,1417387),(193,15772278929),(194,127001244287006),(197,15772123293),(198,1040432130579177617),(202,168229104672791),(203,12416622746),(205,15772377298),(206,134155586691186),(207,101167352037490),(208,62476170258210127769589112657001414690),(210,1040432681274671254),(212,282280554353289553171869614098),(213,124257230577778),(215,307039355139001662269479469084),(216,129204227383441),(217,355810211233259546),(218,12617965682),(220,15772434634),(225,12281856078),(226,8356662278288005361759417547350045),(227,100615649935474),(229,100616924930162),(231,15772434605),(232,100617461899414),(233,1992482575181083197446),(235,129758144364751),(236,12148097178),(238,100616723734642),(240,111834272426507672302010422),(241,1053968764695896163),(242,8670947109575370702872),(248,1040451924539949206),(249,12987070831176561827872),(250,8276094665860160089348510792810521),(258,479138343840596640478122039811007288967193),(260,100065759068192),(266,120406858940439),(281,390664928867130294257962794742765569982496),(288,93547158688892175056152168894401340796468004322033696),(289,15089887040847741313058),(291,563016481593196636),(292,164713947582160565438961470180779509432352),(294,14228791503),(296,15168397426),(298,179772432990214),(321,1040451374582775923),(327,36269877760486248263516184),(333,130872971697813208642543630),(353,14630715485),(370,1349331213576606419231832020547063060069867543),(385,1468229558448218118),(399,121510128976022),(403,986399382491603098),(404,129208119640178),(408,1441218405239021600),(409,113257550340174),(445,1504246261309063182),(448,1630397080533745738),(466,3547423),(470,45338112846334656269336590),(478,14295916658),(480,14698569842),(488,36574286124867380446691360),(496,6714970653592272502815),(499,53330005327897),(501,1058466322848104590),(515,247724370401951767),(518,1751930493898842135),(551,15503917263),(554,127007485706263),(563,355810211233259542),(568,17594266599438),(573,194620672491619),(574,37783396502000237560561704),(575,124258908258418),(576,129208120270962),(577,15705358563),(578,15436898419),(579,15705333875),(590,264949393471234821048244518918),(597,222653386473478),(602,1824012830304206920),(609,1747451636638908488),(614,1040455772629549103),(635,14942272545964605792262),(646,1099007517198532722),(656,53332488683552),(661,563016481593032760),(663,14942074387581001416719),(678,432),(680,13651153631026661179442),(681,36271464338120168576712728),(686,3689560502618242146321),(687,130869909533786226404089873),(688,15089887040847405711394),(689,3449143),(690,3481903),(691,3514655),(706,3318043),(708,120410617782426),(710,3383583),(719,413),(720,67133721895107046980672862445612843040),(722,3186983),(725,3186987),(731,420),(732,3547439),(734,3186995),(743,3547447),(749,109411771653782901061181479),(750,819723859510845494),(757,3547457),(762,100059584921630),(767,416),(771,3481935),(772,3514703),(774,1062978720179241074),(781,13893181590),(784,428),(793,30789479956497),(800,3449191),(808,3481963),(815,66527433523256),(817,3449203),(818,424),(827,15089999657227509891106),(828,15503851727),(833,4026925088),(835,563016481593065532),(837,17594266632214),(841,25841274978329),(843,3758489632),(905,37783396411922744837668895),(923,63779392733266),(924,12215058489),(958,53332488618016),(977,120411019985010),(1005,1058473471284396146),(1012,66524144861216),(1015,113260167282749),(1018,3449209),(1032,100615783858237),(1042,1058466873409683663),(1060,1396182408629731366),(1070,31738066224962816346284066),(1074,37783211944482009621430304),(1075,3514721),(1078,37783211944481457986469920),(1079,37783396492986987569217565),(1086,1693419988130242616),(1095,3416445),(1100,10551893420373096783894),(1113,1053968764360220768),(1115,8043600154838469697559),(1125,3383667),(1126,4612208486565724749856),(1136,7852679198),(1140,10201014327),(1149,15772434587),(1163,3416427),(1166,927808051544481870),(1185,1053962167894270027),(1186,6715263390866586460175),(1197,1441220603993653277),(1202,127007687565462),(1203,563003285842886688),(1205,1441220608355901472),(1208,127008761110697),(1209,12987052816778052313120),(1226,14020966716625668972576),(1230,63779392602162),(1231,4026990624),(1235,14315123789751940145186),(1238,12987070831177367224352),(1248,12214280222),(1262,14905419600110645796898),(1263,15503999177),(1270,129207784661197),(1278,563003285842821152),(1283,127558852821199),(1287,13651153627726985224245),(1289,14020088512500852293692),(1292,13651153631026661310514),(1297,1058460275534569670),(1313,1035927976296177703),(1320,129207784284330),(1333,1245217),(1334,981897974974750798),(1337,14630494238),(1340,8634112154473641828406),(1355,119853277749278),(1356,129206509478086),(1359,129208119345182),(1362,927841582420713487),(1364,13208386729564038815782),(1367,66498484090639526938230929),(1372,98967590600824),(1374,101167352135833),(1377,124806650757288),(1381,10201014302),(1402,1035927977906790439),(1404,129207314784426),(1406,96722773211589328304013344),(1432,213862125977699),(1434,549957784193497929607120731413282958934050),(1440,8117414155484147163281),(1489,113261912113209),(1491,539769061058762446553242501160),(1501,927825092632322126),(1504,85769960824925),(1505,927827291655610446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2561499 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xcc42481330155 0x55c01180390e1e 0x16dc2b1859f0bc2 0x1d32019c01b014a) (w 0xfc55280b107d6 0x130411c80530e9e 0x1d6c00d86f90ea2 0xcc3aa80230eba)) (q (w 0x762004c0090067 0xe9c1c5832d0702 0x194401f8aa5128a 0xe63ab86f90cca) (w 0x1d6c0f085dd00c1 0x16dc331875d0072 0x1be43aa87510e2a 0xcc004875714f2))) (q (q (w 0x2600880230036 0x223c21c801f1359 0x7e2c6862b0b1e 0x8e004848511f5) (w 0x12019c5170091 0x1d6a002c01b0046 0x1d743a887150086 0x1a2c00381050246)) (q (w 0xe9433180050df2 0x8c05e854d0b6e 0x1fa2002c01b0012 0x13c3ca804d03be) (w 0x260ef8264800f 0x1362011c40703cd 0x2201cc34d028e 0x153410480418b9e)))) (q (q (q (w 0x11ec507404591d2 0x13627b863913ba 0xebc0f4825f0a11 0x2be42c48477031e) (w 0x198c2a685b913da 0x14ac36840518b6e 0x2341ff86d311d2 0x24400d805100be)) (q (w 0x6bc10b8b3480a3 0x1f7408784f70662 0x1e92029c7c70f4e 0xca026c7c3009a) (w 0x17e13f851710fa 0x1360fd866f009a 0x14402680530f2d 0x1dc05e81f903f6))) (q (q (w 0x16e433181050046 0x25c04d85670bd6 0x18842a6859f0b6e 0x130424d801b08e2) (w 0xce0fd8032809b 0xc9c21787ef023d 0x1e5c04682f50682 0x136026800480a3)) (q (w 0x1c1437a80330051 0x1c44019c70f0b3e 0x126c00d804d00a7 0x1c00d404d800a) (w 0x126c00d8053009a 0x1034261404d800a 0x126c4b981a10802 0x2341a887b50f8e))))) (q (q (q (q (w 0x14e04b86d30122 0xdec18782550605 0x14a041c943016e 0x6c13f87e903f2) (w 0x167c337862110ce 0x182424d87dd0106 0x15342dc801b00ee 0x1884238809b0132)) (q (w 0x4b40a58aae80a7 0x267c4ad82b70de2 0x7a2045c54d0bd6 0x9e412e80a5893a) (w 0x1e94045808c814f 0x267c16389dd09ee 0x1f0c36886af014e 0x26404880770faa))) (q (q (w 0x41405e809b012e 0x7ec0fe86210ace 0x15342dc84710046 0x8c0fd805f0036) (w 0x11c42cf866f0936 0x15342dc801b00ee 0xcd41d685208047 0x17e3d282c30f66)) (q (w 0x121c4ef802300a5 0xccc04487948047 0x8c3c587910f2e 0x41403b80990136) (w 0x18842b3849b08e2 0x19bc2a685cf0b72 0x14003801b0b3e 0xca003c04d0036)))) (q (q (q (w 0x1c4400d80050936 0x2840224007800e 0xfc00280070036 0x4f404d84f68047) (w 0x44428b86d08067 0x93423b8a230e6e 0x7941d783d9099a 0x25c184844f12ca)) (q (w 0x1c00d84710122 0x11540114045800a 0x11401f8007000a 0x11624384cc8047) (w 0x14003801b0046 0x1408980068047 0x1c3c4e083d0809b 0x1c0c53983ff11c2))) (q (q (w 0x8c0038005089e 0x6c0038045009a 0x25ac1214007800a 0x8e2a685eb07c2) (w 0x1d4438a80458056 0x188443386f90eb6 0x6c3a7875d0e96 0x1c03a844f000e)) (q (w 0xa6c2334005800a 0x4a2003c04f0a9a 0x58c0cb81650286 0x2a026c26f04ea) (w 0x19dc0fa400b92d6 0x186030873680a7 0x7cc1028053133d 0xb7a029c62110ce)))))) (q (q (q (q (q (w 0x7e40fd82050cee 0x17843158015802a 0x16940af80a480eb 0x7c2044c1fb134e) (w 0x1341098551075e 0x10040518506814b 0x25cc59a84b50a32 0x219c3da87dd02de)) (q (w 0x16dc331811b0c42 0x14741ca85528147 0x2f04282877d0a42 0x2ae40e781b108ee) (w 0x5bc03a86d1031a 0x7f42cf87b30d5e 0x28c2db86630236 0x7ec2a685b900ee))) (q (q (w 0x29e24d84c103f2 0x145c4d38b310a09 0x46c05180a712d6 0x1dc026821301ca) (w 0x24405e81f903f6 0x1c2f585b90cc6 0x15342db84670366 0x28e260804f0936)) (q (w 0x29e03b84ab13b9 0x20a051c0a30035 0x13c4a187a701ea 0x1b4c14681a08157) (w 0x192056c7dd024e 0xb413b852107fe 0x6040478afd0866 0xdc08e80690686)))) (q (q (q (w 0x23409482f909d6 0x25cc05580ad03a2 0x126c3da87dd0d62 0x1884433860912e2) (w 0x2442cf866f0bd6 0x119c0d98079017a 0x13c2a685b900ee 0x6c00381fd03f2)) (q (w 0xb6051848713be 0xa3c219851f0a91 0x234045811d05ae 0x1abc02f80750da2) (w 0x9643ea87c30f66 0x16e403b859f0cf6 0x7ec0fe81f90a9a 0x21409840378036))) (q (q (w 0x217429b82d70d0e 0x19bc310886712e6 0x17ac4b5859f0cf6 0x1412032c5170a9a) (w 0x5cc05b81e9098e 0x2242de800f001a 0x1ea43d7800f934e 0xdc4b5851700ca)) (q (w 0x126c12c89df005a 0x17ac3108609090e 0x2f404885b70cc6 0x1dc23381b300f2) (w 0x1c027854d0b72 0x1e002801b0146 0x29c2d5800d00b9 0xb60fc8079134e))))) (q (q (q (q (w 0x69413984a7039d 0x23341ff827707f6 0xde28f82c710ca 0x19621c844b019d) (w 0x198c3108609001d 0x15342dc80770b6e 0x1004035400f809e 0xb5c29c8241080a)) (q (w 0x1644119888f0fea 0x198c2a840698b1e 0x10c2db808100fe 0x1a408381030096) (w 0x2eea035c1f903f6 0x1fd40528539013e 0xb8c2f085e51196 0x139c01c40858f2a))) (q (q (w 0xa34360809f011a 0x1e5c3ca891d010a 0x37415b818a8073 0x1e1c061808590da) (w 0x130403580bd0072 0x1c6c3ca891d0f2e 0x22e00d849b0f16 0x1e1c01cc0d70071)) (q (w 0x1ac0458103003e 0x1c6c3c5849b0036 0x1c3cb8795123a 0x2eea00fc0050982) (w 0x1463ca853900a2 0x69450981b11785 0x19ec028827705ae 0x247405288cb0cde)))) (q (q (q (w 0x7f434f87970f2a 0xa4c36040518036 0x6c404a81a50252 0x30c4ee80dd09ee) (w 0x3945368787006e 0x1e2c05e804d00a2 0x1a7c04887970e36 0x154201bc01b03fa)) (q (w 0x10c331807b00fa 0xdc082804b0b6e 0x6c0fc81fb00d2 0x247438d878b0936) (w 0xde26087970f2a 0xe43c3886f0109 0x1e5448e801f006e 0x7e00280070f2e))) (q (q (w 0x10c040807f0aa1 0x198c34584710096 0x131412340378b6e 0x34282806503d2) (w 0x40403c808902e6 0x27742c285b70cc6 0x2672006c9a70b7a 0x41201cc07b00fa)) (q (w 0xe44ee800d0a5e 0x12c021400d806e 0xe40068021009b 0x16e41d2896b006e) (w 0x7c3c8854d0bd6 0x1e2c24d82590036 0x1e5c3ca891d0e36 0x1c3c48005000e))))))) (q (q (q (q (q (q (w 0x1c0238004800f 0x5d44b5802c801b 0x1dc2f587b70f9e 0x5c3d9401f8b72) (w 0x8600d81b3017a 0x269c0a885ab00b9 0x16e403b817503f2 0x127c18081d2805b)) (q (w 0xb4246848b0236 0x1e400f802112d6 0x13c23381b300ee 0x15342dc85eb04b2) (w 0x6c2db86630c82 0x25ac016401f8982 0xdc01c854d0bd6 0xdc01c804d0043))) (q (q (w 0x1e2c38d87950666 0x6c260801f0f1e 0x14140ca899e803f 0x12ac28f82c70b82) (w 0x7e4043815902a2 0x1f543e781e302ea 0x1dc2db86630f86 0x1e42a685b9009e)) (q (w 0x5d2023c4670366 0x1dc3db87cb001e 0x1e42a685b9009e 0x182007c4670366) (w 0x16e403b802108f2 0x74a010c5170a9a 0x1eec08d8aa902b2 0x25ac0078021091a)))) (q (q (q (w 0x1dc03c80470a2e 0x17ac02784670366 0x198c320854d0b72 0xe4026400f8b6e) (w 0x1e541998021006e 0x3c3c7878b0e36 0x6c003800d003e 0x1c0a003c00504b2)) (q (w 0x7ec006c5610056 0x3e38286f503f2 0x1a5c164828b0019 0x1c444b5800f0d06) (w 0x18842a688670bd6 0x6c37f87050dea 0x6e2003c0070e1e 0x1f72006c4850696))) (q (q (w 0x7e3d987a5135a 0xa0a023c1830d61 0x157c02380370122 0x11e089854d0036) (w 0x4dc09c8a190e55 0xffc05a801f008e 0x1884433844f0226 0x16dc331859f0cde)) (q (w 0x1b4c04f8282808f 0x14d432f8517051a 0x113c1ff859f0cde 0xffc258801f00a3) (w 0x121c2278019140e 0x143108867008e 0x1c006801f800e 0x1e940798016808f))))) (q (q (q (q (w 0x141200bc7dd0f66 0xdc025803903a6 0x1ed4010896b0a2e 0x1c7c45987ad0f52) (w 0x17ac12c8017003a 0x642db86630a9a 0x14003801f0036 0x2b2c1e84017808e)) (q (w 0x2a641ff8a730222 0x1c3c184844f0226 0x1c00b88e10e06 0x142006c007001a) (w 0x64503870f0962 0x5c0068487000e 0x1400b8145000a 0x2f40e340058022))) (q (q (w 0x6c44c81050122 0x6c02780050386 0x1d72003c0050386 0x1d443a786bb002a) (w 0x56054854c801b 0x1a5c00bc1f900b1 0x95c5288128803b 0x67c0da814702ca)) (q (w 0x14240819d0356 0x7a40c781dc803f 0x50409f814d05aa 0x1406d819f036a) (w 0xf8400d40218036 0x1b041f3874a806f 0x1b4201bc0370f12 0x1b1436386d3007a)))) (q (q (q (w 0x1dc00680970136 0x219c2f585b900f2 0x18842a681b308ce 0x11c2006c01b009e) (w 0x1e5c04b805903be 0x1e2c38d86c10e96 0xdc0fc8739001a 0x36535801b000a)) (q (w 0xde05982c900b1 0x1c442cf807507cd 0x29ac00d87050dea 0x1ad437c87030dfe) (w 0x18c029400d801a 0x1c0c349871100ea 0x1c37a87050d6a 0x6c310859f0ace))) (q (q (w 0x29ac00680050386 0xe61e0819a801b 0x290c3da827d006d 0x1c7c3d486c50e9e) (w 0x3201bc0050036 0x2bc01340198032 0x1adc36986cb007b 0x1ba023c0970d8a)) (q (w 0xef4209403f807e 0x11c404889650c36 0x167c319862b007e 0x1400d844f0612) (w 0xdc40e187390032 0x176a01fc005001a 0x245c02c853f08fa 0x167c2ff81f90092)))))) (q (q (q (q (q (w 0x1c4401485f50d26 0x1ad437c81850e1e 0x126c01f86f50e0a 0xdc40e187390036) (w 0x11c2014c005001a 0x6c2a686970082 0x11c401a804c807f 0x1d443a6875b0eba)) (q (w 0x6c00c803f0e2a 0x341b881c30e72 0xc7c4124019800a 0xb201ac0910782) (w 0x10c2a6899f058e 0x1d6c3ae80950126 0x1c543a886bb0eaa 0x6401a88b7008e))) (q (q (w 0xa439c801b0982 0x1400683710386 0xd620489668033 0x1aec3a6875b0eba) (w 0x11c40ef8265006e 0x15342e7801b0d2e 0x10600283710386 0x9436386b70351)) (q (w 0x1400d80970132 0x1d7401a8036804b 0x22dc01286bb0eb6 0x267c0fc81fb0082) (w 0x6424182510d2e 0x70c01487390036 0x66002800d06e2 0x1c1437a80170231)))) (q (q (q (w 0x5e37c80050036 0x1c24387871102ae 0xa400c86f9004b 0xdc40e1801b0e72) (w 0x360088005001a 0x1ca457a801d0fb9 0x66002801b0f86 0x153423380a90f1d)) (q (w 0x6a00ec01b000a 0xe200ac005002a 0xf400a4029800a 0x1ca43d987a50fba) (w 0x151201ac01b0f9e 0x2dc3c4879714da 0x172c2e38607111e 0x12f43ed814d04ce))) (q (q (w 0x1454094821309ba 0xbc23f860d065a 0xfc40a381b90a1a 0xca4048816905fe) (w 0x1424081cf0036 0x7ec124402f8052 0xf840b785310a5a 0x1d744fe807112ce)) (q (w 0x1d343ad874b154a 0xbc38a87510e9e 0x133401484c10036 0xbe002801b0902) (w 0x1eb43e880450f1d 0x6a201bc7b70e46 0x3b4424848d026e 0x7ec01b803982ae))))) (q (q (q (q (w 0x219c2b1809903f2 0x16dc00e87e9133e 0x130401a827f0c42 0xaa00ec0050036) (w 0x1d74310802310ce 0x1d443a7875b0e96 0x6c00e80238e2a 0x75a00ec02f0052)) (q (w 0x244001839f09ce 0x3401a827f007e 0xb2015c0050982 0x153429180c7009a) (w 0x1d6c3ae8071004e 0x1d443a7874d0eaa 0x130400d802b0e2a 0x7600e802f0052))) (q (q (w 0x1be44e08a9f0049 0x76002801b003a 0x72c0a184e915f9 0xa4c14881ab1586) (w 0x15942f0802104ee 0x1c02785930b1a 0x7c0e1800d0036 0xb8a003c01d000a)) (q (w 0x18ac2918531001e 0x167c03885210bc2 0x1c0c54b870f0e02 0x70c00080070e0a) (w 0x1400d8029003a 0x1fa2000c0110982 0x11c43ca8ba30012 0x1e2db856308ce)))) (q (q (q (w 0x3541ff81b30061 0x24410a87a3017a 0x3e00d8005000e 0x3c22780b90221) (w 0x14039800d000a 0x1e54027805e801f 0xb945d3401d8faa 0x197c29b84010922)) (q (w 0x25cc041896b10ba 0x19bc31585e102de 0x26c04c86070b3e 0x1fa40fd81f904fe) (w 0x7e332856500ee 0x1e5c3c584f70b41 0x41400f878714da 0x15942cf85e100ee))) (q (q (w 0x7e3f4809b0cca 0x13c08080570f0d 0x2c033401f803e 0x1ed43d787990f12) (w 0x1fa400f87a90e3e 0x1c048809b003a 0x188444785e10ace 0x126c00d85ff0b3e)) (q (w 0x1e000800f000a 0x113c184840f0291 0x2d02003c00d000e 0x38c0928699017a) (w 0x3400d8aa50e96 0x16c33c401d8872 0x7422780a1081e 0x1d3400680050276)))))))) (q (q (q (q (w 0xadc16586db0036 0x1d743a684390e26 0x1c3a787570eb6 0x942003c001001e) (w 0x1c0008483000a 0x265413d8032801f 0x6400a8121004e 0x1f543ee87a50586)) (q (w 0x1f0c3e787290f66 0x19942b2859f0bc2 0x2423840158036 0x27400587d08013) (w 0x17843db87230f3e 0xe400d400b8b3e 0x1eb200cc563000a 0x26404d80190016))) (q (q (w 0xcc40fc81fb0012 0x223c00a827f0fd2 0x158c2cf85e10bfe 0x400d800f0b6e) (w 0xec0014007800e 0x11c40fb809100da 0x31c096804d0026 0x71402a80270db6)) (q (w 0x27f434c84050722 0x1d34011855d12ce 0x1d443a7875b0eba 0x167c2a680070e2a) (w 0x34002801b001e 0x12429f80e08007 0x55c0ed81f9122e 0x17d42ff859f029e)))) (q (q (w 0x1bd438880170232 0x270437c801b0e0a 0xc000870b0e1e 0x34440882de8003) (w 0x27c55e81c704ee 0x1784002817d001a 0x880010b3e 0x0)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h69 h79 h95 h96 h107 h120 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2561499 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u32 Z1199 32),Z2235,Z3670⟩,⟨(R u1 Z424 1),Z1403,Z2525,Z3879⟩,⟨Z735,Z1765,Z2922,(R Z3971 u79 79)⟩,⟨(R u82 Z998 82),Z1985,Z3439,Z4097⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1251,(R Z2302 u61 61),Z3738⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R (R Z1469 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3908⟩,⟨Z792,(R u98 Z1828 98),Z2977,Z4002⟩,⟨(R u69 Z1052 69),Z2041,Z3495,Z4128⟩⟩,⟨⟨Z305,(R u18 Z1299 18),Z2339,Z3787⟩,⟨Z621,Z1509,Z2700,Z3928⟩,⟨(R u82 Z907 82),Z1886,Z3196,Z4031⟩,⟨(R u18 Z1089 18),(R u107 Z2102 107),Z3560,Z4148⟩⟩,⟨⟨Z363,(R (R Z1363 u31 31) u59 59),(R u63 Z2392 63),Z3835⟩,⟨Z697,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2762,Z3949⟩,⟨Z948,(R u34 Z1924 34),Z3328,Z4053⟩,⟨Z1141,(R u98 Z2154 98),Z3614,Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1214,Z2242,Z3686⟩,⟨(R Z484 u2 2),(R u32 Z1411 32),Z2541,Z3883⟩,⟨(R Z750 u31 31),(R u107 Z1789 107),(R (R Z2938 u59 59) u61 61),(R Z3975 u79 79)⟩,⟨(R u82 Z1009 82),(R Z2006 u111 111),Z3451,(R Z4105 u112 112)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1260,(R (R Z2323 u111 111) u125 125),Z3756⟩,⟨Z593,Z1481,(R (R Z2641 u119 119) u123 123),Z3912⟩,⟨(R u32 Z796 32),(R u98 Z1839 98),Z3001,(R Z4013 u124 124)⟩,⟨(R u69 Z1059 69),(R u120 Z2053 120),Z3505,(R Z4133 u112 112)⟩⟩,⟨⟨Z310,(R u18 Z1306 18),Z2344,Z3794⟩,⟨Z634,(R u32 Z1515 32),(R (R Z2721 u55 55) u61 61),Z3933⟩,⟨(R u82 Z914 82),(R u69 Z1893 69),(R (R Z3200 u61 61) u64 64),Z4036⟩,⟨(R u82 Z1107 82),(R u34 Z2122 34),Z3575,(R Z4152 u126 126)⟩⟩,⟨⟨Z401,Z1369,Z2446,Z3847⟩,⟨Z715,(R u34 (R u1 Z1668 1) 34),(R u120 Z2783 120),Z3954⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1942 98),Z3339,Z4058⟩,⟨(R (R Z1155 u31 31) u55 55),Z2166,Z3618,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z184,(R u120 Z1227 120),(R u107 Z2258 107),Z3697⟩,⟨Z512,Z1423,(R u34 (R u18 Z2561 18) 34),Z3895⟩,⟨Z781,(R u34 Z1801 34),(R (R Z2961 u123 123) u125 125),(R (R Z3980 u79 79) u126 126)⟩,⟨Z1025,Z2011,Z3463,Z4109⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z1274,(R (R Z2328 u111 111) u125 125),Z3762⟩,⟨Z612,(R (R Z1496 u95 95) u125 125),Z2647,(R Z3917 u126 126)⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z1855,Z3087,Z4020⟩,⟨(R u69 Z1069 69),Z2070,Z3525,(R Z4138 u112 112)⟩⟩,⟨⟨(R Z323 u5 5),(R u82 Z1323 82),Z2362,Z3806⟩,⟨(R u69 Z652 69),Z1534,Z2732,(R Z3938 u124 124)⟩,⟨Z924,Z1905,Z3318,Z4042⟩,⟨(R u82 Z1115 82),(R u34 Z2132 34),Z3582,(R Z4157 u126 126)⟩⟩,⟨⟨Z405,(R Z1391 u123 123),(R Z2458 u64 64),Z3860⟩,⟨Z719,(R u34 Z1726 34),(R u128 (R u120 Z2900 120) 128),(R Z3959 u124 124)⟩,⟨Z970,Z1958,Z3385,(R Z4063 u124 124)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u107 Z2211 107),Z3633,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1242,Z2285,Z3725⟩,⟨Z524,Z1452,(R u98 (R u82 Z2587 82) 98),Z3901⟩,⟨Z786,(R u34 Z1812 34),Z2968,Z3989⟩,⟨(R Z1044 u5 5),Z2026,Z3488,(R Z4124 u112 112)⟩⟩,⟨⟨Z287,Z1288,Z2332,Z3773⟩,⟨Z616,(R u32 Z1501 32),(R Z2673 u56 56),Z3922⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1877 u5 5),(R (R Z3094 u59 59) u64 64),Z4026⟩,⟨(R u18 Z1082 18),(R Z2088 u43 43),Z3543,Z4142⟩⟩,⟨⟨(R u69 Z342 69),Z1341,(R (R Z2379 u112 112) u126 126),Z3817⟩,⟨(R (R Z667 u73 73) u79 79),(R u32 Z1618 32),(R (R Z2750 u119 119) u125 125),Z3943⟩,⟨Z936,(R u34 Z1916 34),Z3323,Z4047⟩,⟨Z1129,(R u98 Z2145 98),Z3595,(R Z4165 u124 124)⟩⟩,⟨⟨(R u1 Z417 1),(R u32 Z1395 32),Z2499,Z3868⟩,⟨Z723,(R u98 Z1739 98),(R u120 Z2904 120),(R Z3964 u79 79)⟩,⟨(R u18 Z982 18),Z1980,Z3424,(R Z4085 u112 112)⟩,⟨(R u32 Z1184 32),(R (R u107 Z2220 107) u123 123),Z3641,(R u32 Z1184 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z1205 u56 56),Z2236,Z3680⟩,⟨(R u1 Z426 1),Z1404,(R (R Z2537 u81 81) u97 97),Z3880⟩,⟨(R Z747 u31 31),(R Z1770 u43 43),(R (R Z2933 u59 59) u61 61),(R (R Z3972 u79 79) u112 112)⟩,⟨(R u82 Z999 82),Z1988,Z3445,(R Z4099 u124 124)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1254,Z2307,Z3739⟩,⟨Z565,(R (R Z1470 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),(R Z3909 u112 112)⟩,⟨(R u32 Z793 32),(R u98 Z1829 98),Z2978,Z4005⟩,⟨Z1053,(R u120 Z2043 120),Z3496,Z4130⟩⟩,⟨⟨Z307,(R u18 Z1302 18),Z2341,Z3789⟩,⟨Z622,Z1510,Z2706,Z3930⟩,⟨(R u82 Z909 82),(R u69 Z1887 69),Z3197,(R Z4032 u124 124)⟩,⟨(R u18 Z1094 18),(R (R Z2115 u73 73) u97 97),Z3561,(R Z4149 u124 124)⟩⟩,⟨⟨Z377,(R (R Z1364 u31 31) u59 59),(R u63 Z2396 63),Z3837⟩,⟨Z701,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2776 u56 56),Z3951⟩,⟨Z950,(R u98 Z1932 98),Z3333,Z4055⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),Z3615,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u120 Z1215 120),Z2243,Z3688⟩,⟨Z497,(R u32 Z1412 32),(R u34 (R u18 Z2551 18) 34),Z3884⟩,⟨Z777,(R (R Z1795 u67 67) u97 97),Z2958,(R Z3976 u79 79)⟩,⟨(R u82 Z1010 82),(R (R Z2008 u111 111) u119 119),Z3456,Z4106⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1262,(R Z2324 u111 111),Z3758⟩,⟨Z600,Z1490,(R (R Z2642 u119 119) u123 123),Z3913⟩,⟨(R u32 Z797 32),Z1850,(R (R Z3017 u124 124) u126 126),(R Z4015 u126 126)⟩,⟨(R u69 Z1063 69),(R u120 Z2056 120),Z3517,(R Z4134 u112 112)⟩⟩,⟨⟨Z317,(R u82 Z1316 82),Z2345,Z3799⟩,⟨Z637,(R u32 Z1516 32),(R (R Z2722 u55 55) u61 61),Z3934⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u69 Z1894 69),(R (R Z3201 u61 61) u64 64),Z4038⟩,⟨(R u82 Z1108 82),(R u34 Z2125 34),Z3577,Z4153⟩⟩,⟨⟨Z402,Z1381,Z2450,Z3848⟩,⟨Z716,(R u34 (R u1 Z1669 1) 34),(R u120 Z2795 120),Z3955⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1943 98),Z3341,Z4059⟩,⟨Z1161,(R u107 Z2198 107),Z3619,Z1161⟩⟩⟩,⟨⟨⟨Z185,Z1235,(R (R Z2275 u112 112) u124 124),Z3703⟩,⟨Z513,Z1428,(R u98 (R u82 Z2577 82) 98),Z3896⟩,⟨(R u32 Z783 32),(R u34 Z1802 34),(R (R Z2964 u123 123) u125 125),Z3981⟩,⟨Z1027,Z2013,Z3464,Z4111⟩⟩,⟨⟨(R u69 Z275 69),(R (R Z1282 u73 73) u81 81),Z2329,Z3763⟩,⟨Z613,(R (R Z1497 u95 95) u125 125),Z2655,Z3918⟩,⟨(R u18 (R u1 Z833 1) 18),Z1860,Z3091,Z4022⟩,⟨Z1076,Z2074,Z3536,(R (R Z4139 u112 112) u124 124)⟩⟩,⟨⟨(R u69 Z329 69),(R u82 Z1325 82),Z2364,Z3810⟩,⟨(R u69 Z653 69),(R (R Z1548 u96 96) u126 126),(R (R Z2747 u119 119) u125 125),(R Z3939 u126 126)⟩,⟨Z926,(R u34 Z1906 34),Z3319,Z4043⟩,⟨(R u82 Z1119 82),(R u34 Z2134 34),Z3589,Z4159⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1392 u95 95) u123 123),(R Z2459 u64 64),Z3861⟩,⟨Z720,(R u34 (R Z1729 u2 2) 34),(R u120 Z2901 120),(R Z3960 u126 126)⟩,⟨(R u18 Z971 18),Z1959,Z3395,(R Z4064 u126 126)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3635,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1245,(R Z2297 u61 61),Z3726⟩,⟨Z529,Z1453,Z2594,Z3902⟩,⟨(R u32 Z787 32),(R u34 Z1813 34),Z2969,Z3993⟩,⟨(R Z1046 u5 5),Z2029,Z3489,Z4125⟩⟩,⟨⟨Z288,(R u18 Z1290 18),Z2333,Z3774⟩,⟨Z617,(R u32 Z1502 32),(R u120 Z2679 120),Z3923⟩,⟨(R u18 Z894 18),Z1880,(R (R Z3096 u59 59) u64 64),Z4027⟩,⟨(R u18 Z1083 18),(R u107 Z2091 107),Z3546,Z4143⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),Z1344,(R (R Z2381 u112 112) u126 126),Z3823⟩,⟨Z671,(R u32 Z1623 32),(R (R Z2752 u119 119) u125 125),Z3944⟩,⟨Z937,(R u34 Z1917 34),Z3324,(R Z4048 u124 124)⟩,⟨Z1130,(R u98 Z2148 98),Z3596,(R Z4166 u126 126)⟩⟩,⟨⟨(R u1 Z420 1),(R u32 Z1399 32),Z2511,Z3873⟩,⟨Z725,(R u98 Z1742 98),(R u128 (R u120 Z2905 120) 128),(R Z3965 u79 79)⟩,⟨(R u18 Z983 18),(R Z1982 u55 55),Z3427,Z4088⟩,⟨(R u32 Z1187 32),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3644,(R u32 Z1187 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1211,Z2240,Z3682⟩,⟨Z478,(R u32 Z1406 32),(R (R Z2538 u81 81) u97 97),Z3881⟩,⟨(R Z748 u31 31),(R u107 Z1777 107),(R (R Z2934 u59 59) u61 61),(R Z3973 u79 79)⟩,⟨(R u82 Z1000 82),Z1997,Z3447,(R Z4101 u126 126)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1256,Z2309,Z3741⟩,⟨Z588,(R (R Z1471 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3910⟩,⟨(R u32 Z794 32),(R u98 Z1836 98),Z2989,Z4007⟩,⟨(R u69 Z1057 69),Z2044,Z3498,(R Z4131 u124 124)⟩⟩,⟨⟨Z308,(R u18 Z1303 18),Z2342,Z3792⟩,⟨Z630,(R u32 Z1512 32),Z2707,(R Z3931 u112 112)⟩,⟨(R u82 Z910 82),(R u69 Z1888 69),(R (R Z3198 u61 61) u64 64),(R Z4033 u126 126)⟩,⟨(R u18 Z1095 18),Z2117,Z3572,(R Z4150 u124 124)⟩⟩,⟨⟨Z384,(R (R Z1366 u31 31) u59 59),(R u63 Z2398 63),Z3840⟩,⟨Z707,(R u34 (R u1 Z1663 1) 34),(R Z2779 u56 56),(R Z3952 u112 112)⟩,⟨Z952,(R u98 Z1936 98),Z3335,(R Z4056 u112 112)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2160 98),Z3616,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u120 Z1218 120),(R Z2247 u43 43),Z3689⟩,⟨Z498,(R u32 Z1413 32),(R u34 (R u18 Z2557 18) 34),Z3885⟩,⟨Z779,Z1799,(R (R Z2959 u123 123) u125 125),(R Z3978 u79 79)⟩,⟨Z1021,(R (R Z2009 u111 111) u119 119),Z3460,Z4107⟩⟩,⟨⟨(R u69 Z244 69),Z1265,(R (R Z2325 u111 111) u125 125),Z3759⟩,⟨Z605,(R Z1494 u95 95),(R (R Z2645 u119 119) u123 123),Z3915⟩,⟨Z814,Z1852,Z3085,Z4017⟩,⟨Z1064,(R Z2059 u112 112),Z3521,(R Z4135 u112 112)⟩⟩,⟨⟨Z318,(R u82 Z1319 82),Z2351,Z3800⟩,⟨(R Z639 u5 5),Z1525,(R (R Z2724 u55 55) u61 61),Z3935⟩,⟨Z917,(R u69 Z1898 69),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4040⟩,⟨(R u82 Z1109 82),(R u34 Z2128 34),Z3578,Z4155⟩⟩,⟨⟨Z403,(R (R Z1389 u95 95) u123 123),Z2453,Z3854⟩,⟨Z717,(R u34 Z1714 34),(R Z2804 u126 126),Z3956⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1948 98),Z3372,Z4060⟩,⟨(R (R Z1177 u95 95) u119 119),(R u107 Z2200 107),Z3620,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z187,Z1236,Z2276,Z3704⟩,⟨Z517,(R (R Z1446 u96 96) u124 124),(R u98 (R u82 Z2583 82) 98),(R Z3897 u79 79)⟩,⟨Z784,(R u34 Z1810 34),Z2965,Z3983⟩,⟨Z1032,Z2016,Z3465,(R Z4112 u124 124)⟩⟩,⟨⟨(R u69 Z282 69),(R (R Z1285 u73 73) u81 81),Z2330,Z3764⟩,⟨Z614,(R (R Z1499 u95 95) u125 125),Z2656,(R Z3919 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1866,(R (R Z3092 u59 59) u64 64),Z4024⟩,⟨(R u18 Z1077 18),Z2083,Z3538,(R (R Z4140 u112 112) u126 126)⟩⟩,⟨⟨(R u69 Z330 69),(R u82 Z1329 82),(R (R Z2376 u112 112) u126 126),Z3813⟩,⟨Z654,(R (R Z1552 u96 96) u126 126),(R (R Z2748 u119 119) u125 125),(R Z3940 u79 79)⟩,⟨Z934,(R u34 Z1910 34),Z3320,Z4044⟩,⟨(R u82 Z1120 82),(R u34 Z2135 34),Z3591,(R Z4160 u124 124)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1393 u95 95) u123 123),(R Z2460 u64 64),Z3863⟩,⟨Z721,(R u98 Z1735 98),(R u128 (R u120 Z2902 120) 128),(R Z3961 u79 79)⟩,⟨(R u18 Z972 18),Z1962,Z3412,Z4079⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R u107 Z2218 107) u111 111),Z3637,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1247,(R Z2299 u61 61),Z3733⟩,⟨(R Z536 u43 43),Z1455,Z2597,Z3904⟩,⟨Z790,(R u98 Z1826 98),Z2971,Z3997⟩,⟨(R Z1048 u5 5),(R Z2034 u56 56),Z3491,Z4126⟩⟩,⟨⟨Z293,(R u18 Z1293 18),Z2335,Z3784⟩,⟨Z618,(R u32 Z1503 32),(R u120 Z2680 120),Z3924⟩,⟨(R u18 (R Z900 u2 2) 18),Z1881,Z3194,Z4028⟩,⟨(R u18 Z1087 18),(R u107 Z2093 107),Z3553,Z4144⟩⟩,⟨⟨Z353,Z1349,(R u63 Z2385 63),Z3830⟩,⟨Z694,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2753,Z3945⟩,⟨Z940,(R u34 Z1918 34),Z3325,(R Z4049 u126 126)⟩,⟨Z1132,(R u98 Z2151 98),Z3602,(R (R Z4167 u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z421 1),(R u32 Z1400 32),Z2512,Z3874⟩,⟨Z726,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u120 (R Z2908 u119 119) 120),(R Z3967 u79 79)⟩,⟨(R u18 Z985 18),(R Z1983 u55 55),Z3432,Z4091⟩,⟨(R u32 Z1190 32),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3665,(R u32 Z1190 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u120 Z1212 120),Z2241,Z3684⟩,⟨(R Z483 u2 2),(R u32 Z1407 32),(R (R Z2539 u81 81) u97 97),Z3882⟩,⟨(R Z749 u31 31),(R u107 Z1780 107),(R (R Z2935 u59 59) u61 61),(R Z3974 u79 79)⟩,⟨(R u82 Z1007 82),(R (R Z2005 u111 111) u119 119),Z3449,Z4104⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1259,Z2311,Z3745⟩,⟨Z590,(R (R Z1473 u31 31) u61 61),Z2636,Z3911⟩,⟨Z795,(R u98 Z1837 98),Z2990,Z4011⟩,⟨Z1058,(R u120 Z2047 120),Z3500,(R Z4132 u126 126)⟩⟩,⟨⟨Z309,(R u18 Z1305 18),Z2343,Z3793⟩,⟨Z631,(R u32 Z1513 32),Z2719,Z3932⟩,⟨(R u82 Z912 82),Z1892,(R (R Z3199 u61 61) u64 64),Z4034⟩,⟨(R u82 Z1103 82),(R u34 Z2119 34),Z3574,(R Z4151 u126 126)⟩⟩,⟨⟨Z400,(R (R Z1367 u31 31) u59 59),(R u63 Z2402 63),Z3841⟩,⟨Z713,(R u34 (R u1 Z1666 1) 34),(R u120 Z2782 120),Z3953⟩,⟨Z961,(R u98 Z1937 98),Z3337,Z4057⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2163 98),Z3617,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u120 Z1224 120),(R u107 Z2253 107),Z3692⟩,⟨(R (R Z510 u66 66) u73 73),Z1418,(R u34 (R u18 Z2560 18) 34),Z3886⟩,⟨(R u32 Z780 32),(R u34 Z1800 34),(R (R Z2960 u123 123) u125 125),(R (R Z3979 u79 79) u124 124)⟩,⟨Z1023,(R (R Z2010 u111 111) u119 119),Z3462,Z4108⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1268,(R (R Z2326 u111 111) u125 125),Z3760⟩,⟨Z606,(R (R Z1495 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),(R Z3916 u124 124)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z1854,Z3086,Z4018⟩,⟨(R u69 Z1065 69),Z2064,Z3524,(R Z4136 u112 112)⟩⟩,⟨⟨Z320,(R u82 Z1322 82),Z2354,Z3803⟩,⟨(R Z643 u5 5),Z1532,(R (R Z2726 u55 55) u61 61),Z3937⟩,⟨Z922,(R Z1899 u97 97),Z3317,(R Z4041 u112 112)⟩,⟨(R u82 Z1113 82),(R u34 Z2131 34),Z3579,(R Z4156 u124 124)⟩⟩,⟨⟨Z404,(R (R Z1390 u95 95) u123 123),(R Z2456 u64 64),Z3858⟩,⟨Z718,(R u34 Z1723 34),(R u128 (R u120 Z2899 120) 128),Z3958⟩,⟨(R (R Z969 u67 67) u81 81),Z1955,Z3382,Z4062⟩,⟨(R Z1178 u119 119),(R u107 Z2205 107),Z3632,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1239,Z2283,Z3706⟩,⟨Z518,Z1447,(R u98 (R u82 Z2586 82) 98),Z3900⟩,⟨(R u32 Z785 32),(R u34 Z1811 34),Z2966,Z3985⟩,⟨Z1038,Z2020,Z3467,(R Z4113 u126 126)⟩⟩,⟨⟨(R u69 Z283 69),(R (R Z1286 u73 73) u81 81),Z2331,Z3765⟩,⟨Z615,Z1500,(R Z2670 u56 56),Z3920⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1875 u5 5),(R (R Z3093 u59 59) u64 64),(R Z4025 u112 112)⟩,⟨(R u18 Z1081 18),(R Z2086 u43 43),Z3540,Z4141⟩⟩,⟨⟨Z336,(R u82 Z1332 82),(R (R Z2378 u112 112) u126 126),Z3816⟩,⟨(R u69 Z664 69),(R u32 Z1617 32),(R Z2749 u119 119),Z3941⟩,⟨Z935,(R u34 Z1911 34),Z3321,Z4045⟩,⟨Z1126,(R u34 Z2137 34),Z3594,(R Z4161 u126 126)⟩⟩,⟨⟨(R u1 Z414 1),Z1394,Z2488,Z3866⟩,⟨Z722,(R u98 Z1736 98),(R u128 (R u120 Z2903 120) 128),(R Z3963 u79 79)⟩,⟨(R u18 Z981 18),(R Z1979 u55 55),Z3417,Z4083⟩,⟨Z1182,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3639,Z1182⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1248,(R Z2300 u61 61),Z3735⟩,⟨(R u107 Z548 107),Z1464,(R (R Z2615 u55 55) u59 59),Z3906⟩,⟨(R u32 Z791 32),(R u98 Z1827 98),Z2972,(R Z3999 u112 112)⟩,⟨Z1051,(R u120 Z2040 120),Z3493,Z4127⟩⟩,⟨⟨Z300,(R u18 Z1297 18),Z2337,Z3786⟩,⟨Z619,(R u32 Z1504 32),(R Z2697 u124 124),Z3926⟩,⟨(R u82 Z906 82),(R u69 Z1882 69),Z3195,Z4029⟩,⟨(R u18 Z1088 18),Z2096,Z3559,Z4147⟩⟩,⟨⟨Z362,Z1355,(R u63 Z2390 63),Z3833⟩,⟨Z695,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2761,Z3947⟩,⟨Z941,(R u34 Z1922 34),Z3327,Z4051⟩,⟨Z1135,(R u98 Z2152 98),Z3613,Z1135⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1401 32),Z2513,Z3875⟩,⟨Z729,Z1746,Z2912,(R Z3969 u79 79)⟩,⟨(R u82 Z997 82),(R Z1984 u55 55),Z3437,Z4093⟩,⟨(R u32 Z1196 32),Z2223,Z3668,(R u32 Z1196 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
