import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2577041 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131953878499386) (lf 90119) (lf 90119)) (lf 129204361715851) (lf 7852499029) (lf 3293443)) (node (node (lf 25840603766799) (lf 138554706460786) (lf 25840603766799) (lf 25840603766799)) (lf 102816619602099) (lf 68725987057749) (lf 3342661)) (node (lf 118207768879239) (lf 1630403) (lf 56631493189671) (lf 3187075)) (node (lf 87421510402190) (lf 14832738507) (lf 132506990739632) (lf 11677319203))) (node (node (node (lf 2617368583) (lf 16107724912) (lf 2617368583) (lf 2617368583)) (lf 11879686315) (lf 12617996333166656798742) (lf 3244315)) (node (lf 96217938911367) (lf 16443154581) (lf 15101305037) (lf 3424599)) (node (lf 1269787) (lf 5839069255) (lf 132506789159081) (lf 10939924496)) (node (lf 1368227) (lf 1712209) (lf 16309182643) (lf 1335397))) (node (node (node (lf 110511187435657) (lf 15369715802) (lf 110511187435657) (lf 110511187435657)) (lf 1360112928808026126) (lf 123709622509769) (lf 3211559)) (node (lf 1812127763) (lf 103916399648939) (lf 53332287299617) (lf 3260771)) (node (lf 14698373275) (lf 7047094345) (lf 1941613) (lf 1335448)) (node (lf 1324083581831888902) (lf 132505178579089) (lf 1990839) (lf 117659421818926))) (node (node (node (lf 13624270987) (lf 15705350250) (lf 13624270987) (lf 13624270987)) (lf 7583703085) (lf 12765570287955625000986) (lf 3506491)) (node (lf 10268876947) (lf 139100906021045) (lf 133606435250403) (lf 3342701)) (node (lf 14832607373) (lf 7181262859) (lf 139104396091597) (lf 10940039198)) (node (lf 1400875) (lf 102157552558725185994768402) (lf 1711436585126035516) (lf 1491045)))) (node (node (node (node (lf 1335431) (lf 14362894422) (lf 1335431) (lf 1335431)) (lf 8633913990596238000266) (lf 14295916693) (lf 3514795)) (node (lf 2080497675) (lf 133602810945683) (lf 123709890978005) (lf 3244363)) (node (lf 100615985488007) (lf 696397) (lf 1612345298024710182) (lf 3416479)) (node (lf 10671538318) (lf 15906513101) (lf 1990771) (lf 12482723875))) (node (node (node (lf 4765048839) (lf 16913031292) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 14430134423) (lf 3490079)) (node (lf 1187857) (lf 12282388631) (lf 6510338139) (lf 3490139)) (node (lf 50029859659787) (lf 5839052807) (lf 59930564976683) (lf 13087408144)) (node (lf 160535408902178) (lf 7583965257) (lf 7852679253) (lf 15704342563))) (node (node (node (lf 1812062219) (lf 133055537627226) (lf 1812062219) (lf 1812062219)) (lf 792729753094504590) (lf 123709622395033) (lf 3326251)) (node (lf 5570256915) (lf 846779546229620890) (lf 12986944728738332016672) (lf 3424615)) (node (lf 120407194820747) (lf 14564270279) (lf 68726792478797) (lf 1597592)) (node (lf 127005338443943) (lf 132506252353681) (lf 133056343752886) (lf 15369355310))) (node (node (node (lf 1207006484530044938) (lf 16242221170) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 132503030849709) (lf 121510733373595) (lf 3375425)) (node (lf 1237015) (lf 16980091061) (lf 1876069) (lf 3482023)) (node (lf 120958896783500) (lf 120410282221707) (lf 9298226494919463764140) (lf 10603749406)) (node (lf 32438747488267) (lf 120410819158163) (lf 139104597410012) (lf 16107618416)))) (node (node (node (node (lf 1597579) (lf 15033983072) (lf 1597579) (lf 1597579)) (lf 4094009387) (lf 16443482325) (lf 3293453)) (node (lf 3154239495) (lf 133603213598867) (lf 139103053766869) (lf 3457359)) (node (lf 7896026205551422750854) (lf 1745091) (lf 1044962122311188646) (lf 3383707)) (node (lf 6509830175) (lf 5436432455) (lf 1666395641519816754) (lf 1597603))) (node (node (node (lf 13355835527) (lf 15369683030) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 5973401685) (lf 3326241)) (node (lf 114908697059469) (lf 33539064487979) (lf 778331) (lf 3375457)) (node (lf 10671579283) (lf 127007083520135) (lf 1630362445917274154) (lf 15369109520)) (node (lf 1482921) (lf 62128917192781) (lf 139104664576213) (lf 16241279011))) (node (node (node (lf 5033385995) (lf 126458870415456) (lf 5033385995) (lf 5033385995)) (lf 96768768655502) (lf 1008925627905540248) (lf 3522863)) (node (lf 14161191059) (lf 102816283967642) (lf 15101296856) (lf 3260777)) (node (lf 8043618172539877081226) (lf 15638143177) (lf 110016382146554406048989228) (lf 1245285)) (node (lf 127005338427527) (lf 1728595) (lf 860249) (lf 133052584837166))) (node (node (node (lf 13758505101) (lf 131956831289446) (lf 13758505101) (lf 13758505101)) (lf 132503030833297) (lf 120960977551514) (lf 3506497)) (node (lf 1252047976952643590) (lf 4094042145) (lf 958565) (lf 3424627)) (node (lf 18144022454295) (lf 1679437) (lf 62129722499121) (lf 123155906297886)) (node (lf 90067113590792198824411146) (lf 8929206034056162730178) (lf 1139544861982818492) (lf 13087752250)))) (node (node (node (node (lf 1105927) (lf 15435874371) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 48934106587159) (lf 3162391)) (node (lf 87420906365063) (lf 12148170901) (lf 16980353243) (lf 3162451)) (node (lf 972861642219094152) (lf 1745101) (lf 7584161865) (lf 3506559)) (node (lf 319523) (lf 1504253957957566534) (lf 16443662547) (lf 14631067738))) (node (node (node (lf 84122371432583) (lf 133055269191766) (lf 84122371432583) (lf 84122371432583)) (lf 25841409253391) (lf 6510288981) (lf 3260709)) (node (lf 936845489248256140) (lf 1414163272303001642) (lf 778271) (lf 3514795)) (node (lf 12550627475) (lf 5436416071) (lf 129758144512170) (lf 133050571571216)) (node (lf 1876149) (lf 62128917192721) (lf 1103514964915290292) (lf 12215238702))) (node (node (node (lf 11476770955) (lf 138553498501216) (lf 11476770955) (lf 11476770955)) (lf 3288719377) (lf 51133398278219) (lf 3277107)) (node (lf 12013756563) (lf 68723570860077) (lf 1859683) (lf 3457387)) (node (lf 12684845197) (lf 6107537483) (lf 132507057873101) (lf 16107372656)) (node (lf 11342766217) (lf 63228026216531) (lf 68726792364093) (lf 1597622))) (node (node (node (lf 17043571204107) (lf 133056611369066) (lf 17043571204107) (lf 17043571204107)) (lf 1466419) (lf 53332555817037) (lf 3195205)) (node (lf 87421443301511) (lf 581699) (lf 2007269) (lf 3252619)) (node (lf 10551960966121102983190) (lf 6241787981) (lf 1657386792259289136) (lf 128653464518686)) (node (lf 102815948431499) (lf 1744981) (lf 3187075) (lf 12483076154))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133053390143546) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167022219) (lf 14564368595) (lf 3326211)) (node (lf 2080514063) (lf 100617462112403) (lf 68725987057741) (lf 3162439)) (node (lf 118209782161559) (lf 1663171) (lf 1612345848116297798) (lf 3219847)) (node (lf 87421510402190) (lf 15906480331) (lf 132506990543024) (lf 11678277678))) (node (node (node (lf 4764852231) (lf 16241279043) (lf 4764852231) (lf 4764852231)) (lf 12684992683) (lf 12617996332616565440534) (lf 3359007)) (node (lf 711647915559436422) (lf 1098981675319574676) (lf 16980386013) (lf 3490135)) (node (lf 32437673615379) (lf 6912811079) (lf 1049465172316979368) (lf 95667175669776)) (node (lf 1400995) (lf 6510223437) (lf 1099011914909499570) (lf 1876131))) (node (node (node (lf 110512261177481) (lf 126458467762266) (lf 110512261177481) (lf 110512261177481)) (lf 97318524510375) (lf 123709622509721) (lf 3260711)) (node (lf 3422740499) (lf 103916399648923) (lf 12986944728738600517712) (lf 3309923)) (node (lf 102815008776339) (lf 5973286921) (lf 68727060930667) (lf 11678187566)) (node (lf 1324114368157466630) (lf 132506252353737) (lf 1892567) (lf 119858445107246))) (node (node (node (lf 11476885643) (lf 16107044965) (lf 11476885643) (lf 11476885643)) (lf 7583703057) (lf 12765570287955624935450) (lf 3522875)) (node (lf 12147957909) (lf 12685107373) (lf 8634112179769926238370) (lf 3285391)) (node (lf 103364428988556) (lf 58829979607051) (lf 139104396091565) (lf 95668115193886)) (node (lf 32438747504683) (lf 102158438002440724053245970) (lf 139104664527069) (lf 1876150)))) (node (node (node (node (lf 1597575) (lf 14630469699) (lf 1597575) (lf 1597575)) (lf 8633913991695749628042) (lf 14832836821) (lf 3547567)) (node (lf 3154239499) (lf 102816619585683) (lf 123709890977997) (lf 3293515)) (node (lf 118208171532423) (lf 11953940565911115726914) (lf 15638257891) (lf 3473789)) (node (lf 87421510402190) (lf 14027432077) (lf 64329148555347) (lf 12483584058))) (node (node (node (lf 9597689991) (lf 119861129461846) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 972895731106496662) (lf 3522847)) (node (lf 44533509398543) (lf 12282290327) (lf 794719) (lf 3244381)) (node (lf 50031738740763) (lf 6912794631) (lf 58830516477995) (lf 117657408552976)) (node (lf 1384611) (lf 7584096337) (lf 68727329415253) (lf 15704809578))) (node (node (node (lf 2885804043) (lf 138553095848026) (lf 2885804043) (lf 2885804043)) (lf 96768768688294) (lf 1008925627905638600) (lf 3359023)) (node (lf 5570453523) (lf 103366643826858) (lf 123709890961617) (lf 3457383)) (node (lf 120409073901723) (lf 14564335817) (lf 68726792478765) (lf 14362542166)) (node (lf 100616656707719) (lf 1080987069898653896) (lf 7852597337) (lf 126455514972206))) (node (node (node (lf 9731940491) (lf 16912449637) (lf 9731940491) (lf 9731940491)) (lf 97318524493969) (lf 120960977617098) (lf 3408193)) (node (lf 47830836371475) (lf 16980091053) (lf 827491) (lf 3539313)) (node (lf 990895282450497676) (lf 129207314768011) (lf 9298240007367613317292) (lf 13087522846)) (node (lf 58827831894059) (lf 133605361377491) (lf 139104597409980) (lf 16241836146)))) (node (node (node (node (lf 1335443) (lf 1876035) (lf 1335443) (lf 1335443)) (lf 3020251149) (lf 16443416725) (lf 3375377)) (node (lf 3154370575) (lf 8929043885775664726162) (lf 14832853205) (lf 3490127)) (node (lf 119307280507029) (lf 1679561) (lf 1908841) (lf 3408255)) (node (lf 6509830161) (lf 5436432399) (lf 1666395641519685682) (lf 14362001443))) (node (node (node (lf 11208417415) (lf 126458199326806) (lf 11208417415) (lf 11208417415)) (lf 26941189349415) (lf 53332287348809) (lf 3178789)) (node (lf 114908697043081) (lf 33539064487963) (lf 6376087583) (lf 3408225)) (node (lf 10671579275) (lf 1035945575462789314) (lf 1630361895557480490) (lf 126453501706256)) (node (lf 1876137) (lf 53331750395921) (lf 139104664576181) (lf 16241680498))) (node (node (node (lf 5033517067) (lf 128657893703776) (lf 5033517067) (lf 5033517067)) (lf 96218677297294) (lf 1008925627771322520) (lf 3211569)) (node (lf 10403111059) (lf 1548349) (lf 15101296848) (lf 3309929)) (node (lf 10403094669) (lf 14564270217) (lf 110016824868412175078228012) (lf 1876120)) (node (lf 8486285992611741450374) (lf 50033618231379) (lf 206715971502168) (lf 138550143057966))) (node (node (node (lf 13758734477) (lf 133056342933606) (lf 13758734477) (lf 13758734477)) (lf 132503030800529) (lf 120410617757850) (lf 3522881)) (node (lf 87421443301523) (lf 401441) (lf 1876195) (lf 3539315)) (node (lf 18144022454287) (lf 5436448843) (lf 1657386792527921232) (lf 10604027934)) (node (lf 90068884532266470469812234) (lf 8043744303020015894674) (lf 1139544861982818492) (lf 117660227125306)))) (node (node (node (node (lf 1006706695) (lf 15436636262) (lf 1006706695) (lf 1006706695)) (lf 4094009357) (lf 47834326425623) (lf 3211543)) (node (lf 96216999387271) (lf 16443154611) (lf 139103322218709) (lf 3277139)) (node (lf 118757524684948) (lf 1876173) (lf 13282160193960349040712) (lf 3539327)) (node (lf 352291) (lf 1504253957957566478) (lf 16443662515) (lf 15033172003))) (node (node (node (lf 92919001325703) (lf 138552827412566) (lf 92919001325703) (lf 92919001325703)) (lf 1360113478899417126) (lf 6510288969) (lf 3309861)) (node (lf 936845489248256136) (lf 1414163272303001626) (lf 1843297) (lf 3539297)) (node (lf 14698111123) (lf 5973286983) (lf 1062978719843958954) (lf 138548129792016)) (node (lf 1026919682631073954) (lf 101553901350691461164236816) (lf 1135041811574325428) (lf 102266258800686))) (node (node (node (lf 13624254603) (lf 15435874405) (lf 13624254603) (lf 13624254603)) (lf 7583703087) (lf 51133398212635) (lf 3326259)) (node (lf 14161240211) (lf 8389107757) (lf 63229100089443) (lf 3178861)) (node (lf 14832328845) (lf 7181279307) (lf 132507057873069) (lf 16241590386)) (node (lf 15637749927) (lf 50033618214931) (lf 1711436585663037532) (lf 14362787926))) (node (node (node (lf 1140973579) (lf 138554169589866) (lf 1140973579) (lf 1140973579)) (lf 63225878437907) (lf 68725987057755) (lf 3227973)) (node (lf 100615985504407) (lf 614467) (lf 1892455) (lf 3375481)) (node (lf 10551960966121102983182) (lf 7315529805) (lf 132507057856721) (lf 131951999451166)) (node (lf 129205167038635) (lf 5973385299) (lf 3195139) (lf 15369453626))))) (node (node (node (node (node (lf 1138823) (lf 138550948364346) (lf 1138823) (lf 1138823)) (lf 6862972516324592599178) (lf 14832804051) (lf 3350935)) (node (lf 3154255887) (lf 102816485367955) (lf 12839366271999406669900) (lf 3211591)) (node (lf 100615985488019) (lf 1728707) (lf 1612345848116297766) (lf 3375485)) (node (lf 10671571094) (lf 13758980237) (lf 132506722107568) (lf 1490979))) (node (node (node (lf 2617434119) (lf 16241942642) (lf 2617434119) (lf 2617434119)) (lf 11611234445) (lf 14564384979) (lf 3408159)) (node (lf 783705509597364358) (lf 100617327796375) (lf 16980353237) (lf 3359067)) (node (lf 50029859659795) (lf 56630687899719) (lf 1925227) (lf 12214992912)) (node (lf 1466531) (lf 7583965261) (lf 2007157) (lf 15435874339))) (node (node (node (lf 900812294652559497) (lf 128657491050586) (lf 900812294652559497) (lf 900812294652559497)) (lf 97318524510351) (lf 119311441666201) (lf 3162411)) (node (lf 5570224147) (lf 103916399583387) (lf 12986944728738600517664) (lf 3342691)) (node (lf 120407194820755) (lf 99135754527527676485877768) (lf 62129722712141) (lf 1491096)) (node (lf 100617059377319) (lf 123709085524113) (lf 1892535) (lf 123156980039726))) (node (node (node (lf 13624369291) (lf 16108003440) (lf 13624369291) (lf 13624369291)) (lf 11216124826914795126800) (lf 12765570287405265141786) (lf 3277117)) (node (lf 14295441557) (lf 139100906021037) (lf 8929260084949279064226) (lf 3375473)) (node (lf 120956615032972) (lf 99740291233316286277107722) (lf 132507057627309) (lf 12215107614)) (node (lf 58827026571307) (lf 102158438020455122562727954) (lf 139104664395965) (lf 15436529766)))) (node (node (node (node (lf 1204363) (lf 14631329882) (lf 1204363) (lf 1204363)) (lf 1417261) (lf 16443449557) (lf 3383707)) (node (lf 25840603750407) (lf 133603213631667) (lf 139103322218715) (lf 3342667)) (node (lf 118209782210711) (lf 1646787) (lf 15638257831) (lf 3539325)) (node (lf 2214846481) (lf 15906611405) (lf 64329148555315) (lf 1597475))) (node (node (node (lf 10134610055) (lf 123159664394326) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 1777753) (lf 3178785)) (node (lf 82209907429036952849072140) (lf 100617260679318) (lf 6510338079) (lf 3342685)) (node (lf 50031738707987) (lf 56630687883271) (lf 1630362445917470794) (lf 119856431841296)) (node (lf 1417379) (lf 6510223377) (lf 8389566549) (lf 16107044899))) (node (node (node (lf 5033287691) (lf 15033213024) (lf 5033287691) (lf 5033287691)) (lf 792729753094504590) (lf 1008925627905638552) (lf 3457327)) (node (lf 10134659219) (lf 103366643826842) (lf 123709823844560) (lf 3178857)) (node (lf 120409073868947) (lf 15638077641) (lf 68727060930637) (lf 14630977626)) (node (lf 100617059360903) (lf 1008921229187940496) (lf 958569) (lf 128654538260526))) (node (node (node (lf 112711552835723) (lf 16913309820) (lf 112711552835723) (lf 112711552835723)) (lf 132503030849705) (lf 990912328639266970) (lf 3440961)) (node (lf 47830836371463) (lf 499761) (lf 860261) (lf 3359091)) (node (lf 120958896734348) (lf 981896882577490058) (lf 1974385) (lf 117658348077086)) (node (lf 58827026554891) (lf 120410953375891) (lf 139104597278908) (lf 16912924796)))) (node (node (node (node (lf 1597587) (lf 1597541) (lf 1597587) (lf 1597587)) (lf 7315234859) (lf 1761367) (lf 3490065)) (node (lf 87420906365067) (lf 8929061900174174208146) (lf 139103053766861) (lf 3211601)) (node (lf 119307280490633) (lf 1745097) (lf 7584161895) (lf 3441023)) (node (lf 1297089471455674384) (lf 5436399631) (lf 1666395090623021106) (lf 14362632278))) (node (node (node (lf 7305658333200028598407) (lf 128657222615126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189349391) (lf 6510288983) (lf 3195173)) (node (lf 792713258540826760) (lf 33539064422427) (lf 778327) (lf 3440993)) (node (lf 12550660251) (lf 963880284776317062) (lf 130307900137643) (lf 128652524994576)) (node (lf 1482925) (lf 62128917192777) (lf 139104664330421) (lf 16912449571))) (node (node (node (lf 9597722763) (lf 131956428636256) (lf 9597722763) (lf 9597722763)) (lf 1450033) (lf 1794139) (lf 3309873)) (node (lf 12013723795) (lf 4094124077) (lf 15101264080) (lf 3359083)) (node (lf 12684845205) (lf 8560262142083443769480) (lf 110016824881924623227781164) (lf 15436284006)) (node (lf 8486322021408760414342) (lf 63227757764691) (lf 2072701) (lf 12483739706))) (node (node (node (lf 918828891648401546) (lf 138553901154406) (lf 918828891648401546) (lf 918828891648401546)) (lf 797232803100295312) (lf 1810525) (lf 3547567)) (node (lf 100615582834835) (lf 175925887369248) (lf 1908965) (lf 3277173)) (node (lf 18144022421519) (lf 6241755211) (lf 1657386792527921200) (lf 15369224222)) (node (lf 102816082665643) (lf 8929188018558074372242) (lf 3129438) (lf 119859250413626)))) (node (node (node (node (lf 2617319431) (lf 15705071722) (lf 2617319431) (lf 2617319431)) (lf 7315365933) (lf 12617996333166656897094) (lf 3277079)) (node (lf 96217938927759) (lf 12685058197) (lf 15101305045) (lf 3293523)) (node (lf 118757524684936) (lf 1876181) (lf 132506789404873) (lf 10201726992)) (node (lf 417827) (lf 1504253957957533710) (lf 16309313747) (lf 15033720928))) (node (node (node (lf 110511187370119) (lf 123159932829786) (lf 110511187370119) (lf 110511187370119)) (lf 1360113478899417102) (lf 123709622509781) (lf 3326245)) (node (lf 936845489248239752) (lf 1414163272302936090) (lf 53332555800657) (lf 3162467)) (node (lf 12550627467) (lf 7047028807) (lf 129758144315562) (lf 10604445726)) (node (lf 1368103) (lf 132506252353741) (lf 1990887) (lf 11677491246))) (node (node (node (lf 10403045515) (lf 15436914790) (lf 10403045515) (lf 10403045515)) (lf 62125695688721) (lf 50033349713947) (lf 3391803)) (node (lf 14161436819) (lf 1423205656064114732) (lf 106993846205060452603936802) (lf 3244397)) (node (lf 14832279693) (lf 7181393995) (lf 139104127639757) (lf 16912679036)) (node (lf 15637815465) (lf 63227757748243) (lf 1711436585663037500) (lf 14631223386))) (node (node (node (lf 17043571204103) (lf 133057014022256) (lf 17043571204103) (lf 17043571204103)) (lf 1378133375235407890) (lf 68725718605909) (lf 3260741)) (node (lf 118208171548823) (lf 680003) (lf 57731273482311) (lf 3424633)) (node (lf 10551960966121102950414) (lf 7315628109) (lf 132507057660081) (lf 133051511095326)) (node (lf 102816082649227) (lf 6241820755) (lf 3227907) (lf 126456320278586))))) (node (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (lf 8633859947400709554314) (lf 16443416787) (lf 3482023)) (node (lf 25840603750411) (lf 133603213615283) (lf 12839492372788973043788) (lf 3424585)) (node (lf 118208171532435) (lf 1859779) (lf 1612345848116068390) (lf 3391869)) (node (lf 10671571086) (lf 14832771277) (lf 1085497268139327664) (lf 1491107))) (node (node (node (lf 4764917767) (lf 16912449603) (lf 4764917767) (lf 4764917767)) (lf 15906218155) (lf 119311441748119) (lf 3473695)) (node (lf 783713206178758790) (lf 12282388647) (lf 16980353229) (lf 3391835)) (node (lf 32437673615371) (lf 6912925767) (lf 59930565173323) (lf 102264245534736)) (node (lf 1859747) (lf 6510223433) (lf 8389566579) (lf 15436374118))) (node (node (node (lf 1138699) (lf 131956025983066) (lf 1138699) (lf 1138699)) (lf 96218744414351) (lf 123709622493337) (lf 3309867)) (node (lf 3422773267) (lf 102816351084699) (lf 12986944728738600452128) (lf 3359079)) (node (lf 102815008776331) (lf 14027399367) (lf 62129722712109) (lf 12483493946)) (node (lf 96218610196615) (lf 132505178546321) (lf 1761463) (lf 11677769774))) (node (node (node (lf 13624500363) (lf 16241279077) (lf 13624500363) (lf 13624500363)) (lf 97318524526737) (lf 121510733439131) (lf 3350935)) (node (lf 954862087250813074) (lf 16980091067) (lf 8929278099347788546210) (lf 3457393)) (node (lf 120958896783508) (lf 129207314784459) (lf 8855504637150434525356) (lf 102265185058846)) (node (lf 58827831877675) (lf 120410953392339) (lf 139104127525053) (lf 15704965226)))) (node (node (node (node (lf 1335435) (lf 15033172035) (lf 1335435) (lf 1335435)) (lf 3288703019) (lf 14564368533) (lf 3293449)) (node (lf 2080497671) (lf 133602945163411) (lf 15101305051) (lf 3359055)) (node (lf 7896026202252887867526) (lf 1679555) (lf 15504007335) (lf 3359103)) (node (lf 53328528793617) (lf 8707854109071898132620) (lf 1666395641519816786) (lf 1335363))) (node (node (node (lf 11208351879) (lf 14362124374) (lf 11208351879) (lf 11208351879)) (lf 8707709976289488486540) (lf 53332287348821) (lf 3244321)) (node (lf 82209907429036952849072136) (lf 1531963) (lf 6376087639) (lf 3318163)) (node (lf 10404224882845061103626) (lf 98531217821732469624815622) (lf 1630362445917470762) (lf 123154966773776)) (node (lf 1417385) (lf 7583965201) (lf 13724936101522781798484) (lf 16107462768))) (node (node (node (lf 2885902347) (lf 15369764960) (lf 2885902347) (lf 2885902347)) (lf 96768768688270) (lf 977398781112287384) (lf 3506479)) (node (lf 10403094675) (lf 103366643761306) (lf 123709823844560) (lf 3211625)) (node (lf 120409073868939) (lf 14027399305) (lf 68727060930605) (lf 15033630816)) (node (lf 127005875364007) (lf 1080978823225868432) (lf 958553) (lf 131953073193006))) (node (node (node (lf 11611021453) (lf 128658296356966) (lf 11611021453) (lf 11611021453)) (lf 132503030849681) (lf 120960977617050) (lf 3473729)) (node (lf 1252017190627065862) (lf 499745) (lf 893029) (lf 3391859)) (node (lf 1302559) (lf 1053954476615417994) (lf 62129722695729) (lf 119857371365406)) (node (lf 58827831861259) (lf 133605361344659) (lf 139104060407996) (lf 12482797626)))) (node (node (node (node (lf 873787397950750854) (lf 1876163) (lf 873787397950750854) (lf 873787397950750854)) (lf 4094042157) (lf 48934106587207) (lf 3522833)) (node (lf 96216999387275) (lf 12685058227) (lf 14832853197) (lf 3342673)) (node (lf 84122707067016) (lf 1876169) (lf 7047274569) (lf 3473791)) (node (lf 1335331) (lf 5033746447) (lf 16443662563) (lf 14630469667))) (node (node (node (lf 145140366778374) (lf 131955757547606) (lf 145140366778374) (lf 145140366778374)) (lf 26941189316623) (lf 5973401673) (lf 3227941)) (node (lf 936828446616682632) (lf 32439015923739) (lf 6376054815) (lf 3490145)) (node (lf 14698143899) (lf 1646665) (lf 129758144512202) (lf 131951059927056)) (node (lf 1876141) (lf 53331750363153) (lf 1135041812513980596) (lf 16912769148))) (node (node (node (lf 10403029131) (lf 133055940280416) (lf 10403029131) (lf 10403029131)) (lf 3288719405) (lf 52233044189267) (lf 3162419)) (node (lf 14161207443) (lf 8389107771) (lf 123709823844560) (lf 3391851)) (node (lf 14832328853) (lf 1663051) (lf 139104396091627) (lf 15704719466)) (node (lf 11879653543) (lf 63228026200147) (lf 68727329366109) (lf 1491011))) (node (node (node (lf 1171471) (lf 131957099724906) (lf 1171471) (lf 1171471)) (lf 1080961228892078224) (lf 53332555817045) (lf 3178821)) (node (lf 118207768879251) (lf 1597507) (lf 1941733) (lf 3309941)) (node (lf 17044242358287) (lf 7315497035) (lf 1657386792527724592) (lf 126454441230366)) (node (lf 129204361732267) (lf 8929206032956583854226) (lf 3162371) (lf 123157785346106)))) (node (node (node (node (lf 1543626759) (lf 16107044931) (lf 1543626759) (lf 1543626759)) (lf 7315234829) (lf 12617996333166656897046) (lf 3293463)) (node (lf 96217938911371) (lf 16443220149) (lf 139103322218701) (lf 3342675)) (node (lf 118757524668552) (lf 1026937276964864194) (lf 132506789404841) (lf 86871082516496)) (node (lf 811043) (lf 1504253957554880526) (lf 16309313715) (lf 1876003))) (node (node (node (lf 92919001391241) (lf 14630559834) (lf 92919001391241) (lf 92919001391241)) (lf 1360113478899384334) (lf 119311441764505) (lf 3162407)) (node (lf 1204243) (lf 1414162721943142426) (lf 53332555735073) (lf 3228003)) (node (lf 14698111115) (lf 5973352521) (lf 129207784521898) (lf 1245219)) (node (lf 56628003266567) (lf 123709085556881) (lf 1990871) (lf 13087653934))) (node (node (node (lf 11476787339) (lf 15704342629) (lf 11476787339) (lf 11476787339)) (lf 3288702993) (lf 12765570287955625001034) (lf 3440955)) (node (lf 7748434236364146507923) (lf 12685107381) (lf 106994141370980030466244642) (lf 3309933)) (node (lf 14832607381) (lf 6107521035) (lf 139104127639725) (lf 10603487262)) (node (lf 1044931881915957384) (lf 63228026183699) (lf 1711436585662906428) (lf 15033876576))) (node (node (node (lf 1140973575) (lf 138554572243056) (lf 1140973575) (lf 1140973575)) (lf 1378164161560985618) (lf 68725718605901) (lf 3293509)) (node (lf 100615582834823) (lf 811075) (lf 57731273482279) (lf 3449251)) (node (lf 10551960965571011592206) (lf 14027432139) (lf 132506990739664) (lf 138549069316126)) (node (lf 129205167055019) (lf 6241853525) (lf 3260675) (lf 128655343566906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c8a441c4ef0aa5 0xe62442c26304b6 0x140a443c3ab0956 0x1412444c2f905fe) (w 0xc7a445c199033e 0x22142bc488d8696 0x1b1e38886c6911f 0x19a4311c7110c45)) (q (w 0x224e28a88509123 0x5e244ac7110cd1 0x182c33948978256 0x226609082cc8ce7) (w 0x1fda44dc6ff0df9 0x111418f489d8256 0x2286388864a913f 0x1ad637e86ff0d69))) (q (q (w 0x1bf60c884ad0991 0x1ac2451c5150ba5 0x1c3c2fa46238c46 0x1c44358460d8c1a) (w 0x229e388870e914b 0x22ae2fa88a98d62 0x181c36548ad8992 0x1bea458c509115f)) (q (w 0x192a453c5f5114e 0xdfc446464b912a 0x22d638886e49167 0x17d42bc88b78e1e) (w 0x18ae305862a9173 0x18dc45dc6f90db9 0x22ec33d48bd8aa6 0x18522a9c30b0aa6)))) (q (q (q (w 0x7fc12946158d72 0x22fe38c85f49177 0x14da460c6290c12 0x5ea461c303060e) (w 0x231e0c888c58256 0x8f2447c515111d 0x63439748c983d6 0x17442bc48cb8322)) (q (w 0x1ac437284c9119b 0x6941488016919f 0x195e380865691a3 0x9fe0d4827f0c66) (w 0x14f2469c10d0315 0x226246ac24f00c2 0x155c2bf489985a6 0x134c20188b291af))) (q (q (w 0x2366238846f09a2 0xc2c35586f90cf5 0x155c29b4485890a 0xbd4448817c91b7) (w 0x237622484d49123 0x1ace38387090d65 0x62246fc2e70599 0x3f40c248e181fa)) (q (w 0x1f6a471c7630f82 0x23960c280fb01fa 0x239e4048795002d 0x19c435bc6b90d6d) (w 0x23ae374869091d3 0x1a4a476c3c309a9 0x23be32786938d72 0x23c609d813f002d))))) (q (q (q (q (w 0x1ac4352c7110d49 0x1986304866091e7 0x1aa247ac7090cb9 0x23c43fa46618cc2) (w 0x5a478c7f10f16 0x4f43ccc80d0f32 0x23c647881410272 0x23de3db8829002d)) (q (w 0x1e763ce8811002d 0x1e2e3f8878b002d 0x17d247cc1310266 0x126c18f47158e2a) (w 0x10fc44f48fb893e 0x227e47482f4887f 0x23a625884b51055 0x20b2326c6070c99))) (q (q (w 0x1db247ec4ab096a 0x5a47fc4b9096a 0x52400b47a38f46 0x20243ca882b028a) (w 0x11aa480c4b1096a 0x17a2481c303060a 0x1a82482c4f709f2 0x1e1c00b46a18dfe)) (q (w 0x1ba438b47878fb2 0x19463058650920f 0x1f6a484c495063d 0x1c1a485c7df086a) (w 0x1824314490d8e12 0x20c43ca81ba8c13 0x1e5633b830a8c53 0x243e27b84f90bd5)))) (q (q (q (w 0x1ede43687b70375 0x18160d486050c79 0x61a31ec30b0d02 0x3cc0c24911813e) (w 0x1e6248ac1431227 0x245e0a581470286 0x62a48cc1ff0495 0x24760a3891b813e)) (q (w 0x6a248fc1ff0a79 0x5140c248bd917a 0x248e388868e9243 0x1c2435349258d62) (w 0x24a64758626924f 0x24ae43983d91085 0x17d417a88950e1d 0x24b628a8506912b))) (q (q (w 0x24be3c187bf002d 0x1df4498c4db0ef1 0x24d626d88529267 0x74a49bc1fd049d) (w 0xd3429141d38342 0x1c6249cc5830b02 0x23040be47198d72 0xc5c18e844a9277)) (q (w 0xd2c1a88584927b 0x181e30386e6927f 0x1b52373c4350f81 0x1bfc37846d58e22) (w 0x2d232fc65f0de3 0x1bb24a0c05900be 0x17c0c346ed8e22 0x42c08380168e23)))))) (q (q (q (q (q (w 0x25162c1887c9287 0x17da2b4c4f70ad1 0xc31989478e02 0x7940f689498352) (w 0x1bbe38486ee9297 0x9024a6c5a71075 0x171c3ef494f83d6 0x1dfa47ec8fd12a3)) (q (w 0x170441c49538b4e 0x1faa4abc7db12ab 0x255c4acc5c70b7e 0x8f432582f492af) (w 0x256e13c82ac8c97 0xa47ec4ab11f9 0x61a2fbc5f90bee 0x169c2c945f9826e))) (q (q (w 0x944110820892bb 0x68c129495f84a6 0x198a4afc95f0342 0x13cc272460b8c16) (w 0x19429f4663834e 0x18429f496180c6 0x155c29c496380be 0x1a3e45a868e92cb)) (q (w 0x17a245ac5a50bd1 0x171427249678aae 0x124448444e58b82 0x25a620685b89213) (w 0x163c45ac5411169 0x25b60a6846e92d7 0x17a236cc6e90db1 0x93a4b7c5ef053e)))) (q (q (q (w 0x93a4b8c2230452 0x18c129497383ae 0x1c2436b497592be 0x25de20383f48daf) (w 0xae24bcc5410bdd 0x14742bf497b8c16 0x25fe2a0857e92fb 0x17ba4c0c1070309)) (q (w 0xc1423949838822 0x10a40c249858606 0x1a6638086988853 0xc2c1f089878cee) (w 0x262e28985029313 0x26363e782590e6d 0x26324c7c23104b6 0x7841684885910a))) (q (q (w 0x26462a18576931b 0xc7a364c6ff0d91 0x6d413b49938916 0x160c0ee852284ef) (w 0x103418f49958afe 0x10f4220831e932f 0x264a4cdc42b1333 0x25ac29649938912)) (q (w 0x2676100825292d7 0x8f24cfc6d90a61 0x1d0400b49a18c9a 0x251c33b47418e92) (w 0x16ea33bc30b0006 0x5a2ddc5e5053e 0xf0c18f41ab8356 0x251e04a81868bcb))))) (q (q (q (q (w 0x1d324d1c4b10fb9 0xe1c26849a58962 0xc6422789a789aa 0xa3416849a98626) (w 0x134c1a584d09357 0x26be20685e8935b 0xc7a271c4f309c5 0x1312021c1b30086)) (q (w 0x12342f6489f913e 0x26ce2f687d29363 0x26d6239838108dd 0x134a312c7090c49) (w 0x22ac26249b7877e 0x26ee49387129373 0x11ec4dec5f508be 0xd7c33b49bf8952))) (q (q (w 0x1941b749c186b2 0x16524e1c46f08d6 0x174a4e2c533056e 0x14b24e3c5130b4a) (w 0x189435349c98a86 0x18960958463112e 0x1a9e1ed83d30ced 0x272e2248447063d)) (q (w 0x13122f2c3bd0bc9 0xa7c16549cd85de 0x188c26449cf8536 0x188e04183ad02f6) (w 0x177a4b9c97304a5 0x273621a85a7139a 0x23ce23088f30989 0x131a4e8c55d0a6d)))) (q (q (q (w 0x2540c049d38756 0x1c5e38b85f493ab 0x1a461cf86910dd2 0x24ea374c8c102f1) (w 0xeac2b949d78106 0x276e1d384c893b3 0x74a4eec4751371 0x1c6435141d783ae)) (q (w 0x1c4c2fa47198bea 0x11ec17387d293bf 0x46a4d9c47b1366 0x26e24f0c74301d2) (w 0x11d44d949e388f6 0x1c1c38487129367 0x176c389c5f50e0f 0xc2a4f3c47b13cb))) (q (q (w 0x46c3a146818d02 0x27ae38285dc93d3 0x140c2fa89070d95 0x1d0a365c7cf0a2a) (w 0x229426149078206 0x1ae4351470f8e1e 0x22962e087b88d47 0x1c6a4f6c3a109a9)) (q (w 0x27be2fa82bf0c16 0x15ca4f8c061030d 0x1c1c2ee49f38742 0x1c244ef47078bea) (w 0x27d621684d08e13 0x10724fbc8a71145 0x22dc2fa49f9864e 0x27ee28a8502916f))))))) (q (q (q (q (q (q (w 0x197233dc67b0615 0x1c2615e865d8e12 0x27f60f083570a79 0x27fe1b3848b08d5) (w 0xc2a500c0e90311 0x1abc191867f8cfe 0x12cc2fa4a038a06 0x281e10c8552940b)) (q (w 0x17d235ac6b50ba5 0x26400b470f8e1e 0x4cc4a181890262 0x64c47187630e46) (w 0x10543df87830322 0xe6c49284c68f07 0x261c18549438106 0x1aa635c86a8930f))) (q (q (w 0x1f3a35cc14f08e5 0x1b2c3e54a0993ee 0x282650487ca8d97 0xdb2505c4910bd1) (w 0x283629c853700ce 0x1ee2507c65d0575 0x17a43e94907920e 0x131a508c47508f6)) (q (w 0x22a623d8a051152 0x1182455c8ab098d 0x13524ddc5f51376 0xe62502c4d30816) (w 0xc9c4434a13864e 0x285e041817a942b 0x138a331c3070cc5 0x69414a44e3834e)))) (q (q (q (w 0xfce18283f2852b 0x139a2dcc4f90b71 0xc0419944e7834e 0xc0618083348667) (w 0xfda149c1a50525 0x68c1024335860a 0x8260d18208840b 0xdb2103c1a3040d)) (q (w 0xc141f8436d8606 0xfd618283f487e3 0x16da0eac1a103a9 0x68c10543f789f2) (w 0x159e27b85668417 0x22ca1b7c30306dd 0x13dc2b545b78606 0x148e27a85228ad7))) (q (q (w 0x25a2459c30512ed 0x69c272496989f2 0x16ee20885ba89cb 0x16ba28dc4ed0a35) (w 0xbe419745af89e2 0xd9617d8364865f 0x9f20f9c19b03e5 0x6640e0427d833a)) (q (w 0x155627785548383 0xf922a8c4ef0aa1 0xbf41f043e585fa 0xf8e17e83e287c3) (w 0x70a0f8c19b03e1 0x67c26e41c38332 0x137e0cf84de89bb 0x267244bc4b3112d))))) (q (q (q (q (w 0x12b44634977813e 0x9fe0ce827e918f 0x27024a5c19b1295 0x12e431142fb85f6) (w 0x267625489e28c47 0x23ca353c2fd0d4d 0x12b445448f38952 0x180630080029153)) (q (w 0xa301c6030005 0x17f400145fb8bf6 0xe2ff80028bfb 0x6a22ffc6330351) (w 0x18dc0d446338c6a 0x18de31c81a88c6b 0xc2a0d4c63b0351 0x19f418546398cf2))) (q (q (w 0xd1634383448617 0xd122fac71b0be9 0x19d430b43458dfe 0x18ee38086bc8c2f) (w 0x186233ac7010d05 0x1c0431f46198e02 0x191638086448c7f 0x18ca2fdc7030bf5)) (q (w 0x1c0c31c46338e06 0x19e637c86be8c73 0x18d22fec6f90bf9 0x1be433d46358df2) (w 0x19f637186c08cf7 0x1b42321c6e30c85 0x1b8c00146838dc6 0x18de37186368007)))) (q (q (q (w 0x183a185c6e30615 0x1abc308460f8d5e 0x187e357861e8c23 0x1a72343c6af0d15) (w 0x1abc300468b8d5e 0x19fe357867e8c03 0x1922318c6670c61 0x199c32d46498cce)) (q (w 0x180e33386028cb7 0x5a0d0c1a1002d 0x65c00b41a7834e 0x68e0d18016832f) (w 0x5a0d2c1a5002d 0x1e3c00b41ad835a 0x1a763d080168ccf 0x5a357c761002d))) (q (q (w 0x1ecc00b46bd8f4e 0x1b063d780168d7f 0x5a368c7ab002d 0x240dd40178e42) (w 0x3e00781ba8013 0x6ea009c0130375 0xbfc26e41bb8f22 0x137e17f84de89bb)) (q (w 0x137a26ec4eb09b9 0x205c3d144df89d6 0x1be618384e28dc7 0x1392273c4f309cd) (w 0x13e42dd44e5860e 0x69e18381a68b77 0x199a0cbc78d032d 0x205434e466785ee)))))) (q (q (q (q (q (w 0x6ee40b81ba8d3b 0x1af2357c76b0d5d 0x209435f46bd9036 0x1b0641086c08d7f) (w 0x5a368c81d0da1 0x12cc31240178e52 0x188e0c786228c4b 0x1bfe21b84310cfd)) (q (w 0x1c061d083bf111d 0x11942118177073d 0x1c5c49386a111d6 0x284a381c9df0e2a) (w 0x148c2c2471b86ba 0x1c862b4822b035e 0x24342ba82ed0bb9 0x1d8638b89df0c0e))) (q (q (w 0x1e3e00780090349 0x11923c8c47509a5 0xd744de47a186ba 0x18f23d3c4750f47) (w 0x145c31e47ab867e 0x1ece03182068f5f 0xb441668223040d 0x223e00680db102f)) (q (w 0x11824dec60d0cd1 0x1c1449385df1132 0x15da44cc60d13be 0xad429849c1916e) (w 0x249c36b85dd08ca 0x278e30689df0e0a 0x5ea509c5611329 0x28661cf89299252)))) (q (q (q (w 0xb3250dc22d0acd 0xb6c3024a1d826a 0x61c02a8164943f 0x11fc35340558266) (w 0x61c090846308ca 0x1dc041807b0ec6 0xe6c39183290642 0x134c1d083c90732)) (q (w 0x15ca03dc7810f8e 0xa740734a21916e 0x6140b28169019a 0x39e25089b6819b) (w 0x3c0098009125d 0x24be1d78576853b 0x622494c9290735 0xebc49449b780ee))) (q (q (w 0x150c4e049298106 0x288e1e8846e9383 0xe72512c37f08d5 0xf7c17d4a278656) (w 0x28a6258846108c6 0xc7a515c7130bbd 0x1efc3e48a2d893a 0x163c29385da945f)) (q (w 0x164a293c90d08be 0x277c44c86ef04f2 0x28c62a085369133 0x15aa519c4070bd9) (w 0x28de29f8a35844e 0x1342483c90713d1 0xbc0d049e9945e 0x28e62e287b8945f))))) (q (q (q (q (w 0xc7c4f484470e85 0x1b7a4f4c7bf0f92 0x87451dc5510cfe 0x28fe2e187ca947b) (w 0x290631986cf0a35 0x622521c3cf0999 0x230450b4a458132 0x292603b8a00948f)) (q (w 0x292e2a7854d0c79 0xd5c526c12108e1 0x29461ab846a949f 0x17ba529c3270a05) (w 0xa7c2dc4a55853e 0x269e4d389e894af 0x296609082790599 0x296e0c2811302c9))) (q (q (w 0x15fc28988a70ba5 0x2822453c5a70ab2 0x29762d38a099472 0x229c26987a70f99) (w 0x27a41ec8a5d077a 0x1d0a3d3c8a50fa2 0x1e9c3e08a5d8886 0x295c2f747a7885a)) (q (w 0x134c1c48a578bd2 0x22943d387d3093e 0x269c3e189e90632 0x297e03b839a8f4f) (w 0x1552530c3810a6d 0x14cc531c52d042a 0xa763e4829c94cb 0x1f421f1c98707c5)))) (q (q (q (w 0x3043014a67914a 0xd742988465009e 0xca423c868114d3 0x107420f845f0642) (w 0x277c35089270dae 0x1f341fc835d0e2a 0x15042b08557063e 0x1ef43e387c90f7e)) (q (w 0x278420f4a6b8f02 0x295c20987150d42 0x29ac2c484751422 0xcba4f0c7c507b2) (w 0xe6c44380238046 0x83c15e432f8756 0x17b40d487bb05a6 0x1e043e385a51366))) (q (q (w 0x11642c7488788ea 0xd7422d84dd110e 0x19fc34286c3065e 0x15dc28a85190c72) (w 0x11e43de87c70ae6 0x17d430583ab08ee 0x22fc34987150de2 0x241a197c60d0dca)) (q (w 0x221e5088a570826 0x10542c4832f0a82 0x162444349b388ea 0xeac3874a6d88ea) (w 0x146e28d85d28e1f 0x1c5444d84db0b16 0x19ec36786dd14ca 0xd743d183d70c72)))))))) (q (q (q (q (q (q (q (w 0x1f2a532c9df0dae 0x10741938a6f9472 0x26cc3e083d914e3 0x14b24d9c7150d42) (w 0x1f34539c35d09b6 0x1f2c53ac5410aae 0x27843e085c314da 0x277c36b89b30f9e)) (q (w 0x28e44ca49b38f8a 0xe8c53287cd0aae 0x1adc26183a1074e 0x1ef43e387c9117e) (w 0x278638787cf0fa6 0x1f0c3e28a671366 0x11d444349b38fa6 0xe6426d8022910f))) (q (q (w 0x1f341ae852d0736 0x150419787cf0aae 0x22fc36b8693110e 0x18e4342858913be) (w 0x1ef43e38479097a 0x10e421a843b0dce 0x1294253831e865f 0x17aa536c5ef1473)) (q (w 0xbd416989070542 0x9541398271053a 0xe841d685830e46 0x1e0c26342a1898e) (w 0x289c51449078756 0x238c470812100ee 0xa840c884c10ec6 0x1f2c48387cf14ea)))) (q (q (q (w 0x1b5c34986b70b86 0x277c45f8673124e 0x10ec3c087c70bea 0xcbc3a18439086a) (w 0x1b9a150c6e70f86 0x1f4c15087d10b7e 0x1c3a150c7c51366 0xcbe3e787c5085a)) (q (w 0x29ba470c6050dc1 0x1f141d585730a2a 0x238e3e787170c0e 0x1504508840d14ad) (w 0x11d43e2858911c6 0xcbe3e9832f14ce 0x17aa471c42d13c1 0xa742e985a505d2))) (q (q (w 0x15fc13982710a26 0xe841d687230b06 0x1c5435b889b0986 0x26ba4d9c7d3117e) (w 0x238c3e249af8816 0x9cc138829c91c7 0xa844718a66853b 0x29d451f48e38f86)) (q (w 0x1f041ec8a6a93c3 0x28464ef86d713c2 0x2844513c9af14ad 0x11d4533842d0b12) (w 0x1f14150832f11c6 0x8a150c7d30f86 0x18e41cd83990d0a 0x2992197c43b097a))))) (q (q (q (q (w 0x1a1626183a70746 0x10ec21c8a4b0bb5 0x169c4ef870f121a 0x28462a185da91c7) (w 0x1d0a471c47b11c5 0x98431e47838f06 0x15cc2bb85191453 0x11e438b86070756)) (q (w 0x12ec1504a3f88ee 0x1ef43c088e308aa 0x1adc4834a658f8e 0x1c3c3738743117e) (w 0x295c2a08a3e920f 0x11d453283150b12 0x1e0447187d3120e 0x1542471c7c70f7a))) (q (q (w 0x171c3dc49078dba 0x26ca532c6e7147f 0x25fa4d9c7d30aae 0x169c2e985db0a26) (w 0x243438a889b1366 0x1adc26183a113be 0x152c0d4497f917e 0xf5c2d3867f0bb6)) (q (w 0x25fc3e687a30d0a 0x299426183a70746 0x22fc4ef86b7121a 0x1f3c3c087bd0f8e) (w 0xd74197468591c6 0x1f1c2ab8a750f9a 0x1f4c23b84790f7a 0x1f4a197c43508f6)))) (q (q (q (w 0x1b9c216847b110e 0x277c34986d7065e 0x1f3c3428589117e 0x27843e9432f91c6) (w 0x25fe18a8a56910f 0x1f4c25d82a18542 0x221e2c48455110e 0x15042ab8a690f99)) (q (w 0x1a0415087810f7a 0x107c20e83290642 0x1b5c44387c107b2 0x22fc4ef86a30d52) (w 0x115425d87bd0f8e 0x11dc23c84750b12 0x1f3c342847b0fa6 0x1602150c32f11c6))) (q (q (w 0x6a2197c583069a 0x8c1cc434d85b6 0x7c1cf40238736 0x14da342c3290842) (w 0x16bc2e9488789c2 0x1f442de87ca91c7 0x27862de87d09367 0x270a150c2a114cd)) (q (w 0x299e3df85570ac2 0xe74283801b0381 0xc2c1d38517068a 0x1b243de87c70c86) (w 0x145c33f834c8037 0xf942d385d30bba 0x1f4c241801b0d36 0x1ef43e3854114ce)))))) (q (q (q (q (q (w 0x226c23a87c30f02 0x22fc34989df121a 0x108406283fd07a2 0xc9c38a86a1083a) (w 0xde41ba8398868b 0x160414e83cc869b 0x295c18a83190afe 0x169414f85d30a26)) (q (w 0x180a14ec5ef0bd2 0xe64391804d00fe 0x15fc1d083c7073a 0x265214fc7810f7a) (w 0x190e27d87c90742 0xe64026801f0c05 0xa7c3214723873a 0x108420e80c50e46))) (q (q (w 0x1e043e083270dce 0x144c28b86810f7a 0xa743e985a70ba6 0x6c34d83e50b12) (w 0xff40628345069a 0x226c349841d0842 0xc9c38a88bf0d42 0xa8425d87bd0f8e)) (q (w 0x6e37387c108ea 0x107421080c507c9 0x6e00d8a6e853f 0x107421083dd0e45) (w 0x1aac356867b0642 0x4dc0c14345890e 0x1a7a321c1750ec6 0x108406283e50e46)))) (q (q (q (w 0xe0c1b746ad883a 0x6a41d3867e8e47 0x3a403b86428ec7 0x261e4c3829e8c87) (w 0x299e31c86cf0a35 0x153c2bb82170bb9 0x174c28c867f0352 0x243438a889b0b4e)) (q (w 0x29a638b860713be 0x29ae2b985d70ba5 0x1ef43e38a6913c1 0x15da534c7cb0f02) (w 0x29a43e74a6f85e6 0x120c2408a6b0a2a 0x1c5c30387151136 0x29ba534c7cf0756))) (q (q (w 0x1ef43e3834506fa 0x1c5435083ab0f02 0x132438b86070d26 0x27841d588bf0d6e) (w 0x1b9c00d8a690f9e 0x121a1a2c2a10f82 0x1f2a243c67b0d56 0x162c3564345868a)) (q (w 0xc9c45186cb083a 0x1e043de834509f6 0xeac37387c10542 0x1a4c38a889b0d42) (w 0xd1600d87cf117e 0x6c1a284011411 0x32c1f0401b8dce 0x14da1a2c5910b1e))))) (q (q (q (q (w 0x281a2c5c55906ce 0x14542b9857906fa 0xdf41ba852c8d57 0x6e51f801a8d5b) (w 0x15844e183d114e1 0x27343e9829d0aae 0x1a8444d890d0d6e 0x1efc38a89df117e)) (q (w 0x1f0415087c30976 0x162400d870f0f9e 0x273424c87d2853b 0x277c45f890d0d6e) (w 0x1f0415087c3053a 0x1b2e4d9829d8036 0x277c48682ef0bbd 0x1b9c2d689868dcf))) (q (q (w 0x1ef43e386cb064e 0x26e414e87c10542 0xe8c1d387150d42 0x6c45f86b70986) (w 0x190c528839e8d97 0xc9c20e842107a2 0x1c5435089b91366 0x1f4c24c88bf0d26)) (q (w 0x1f0c3e0829d0d96 0x26e214ec01b0542 0x6e14e801b0f06 0x177c14ec6b30989) (w 0x6e532801a8543 0x16e2321c5a71421 0xb9410346b38536 0x165c29c46cb85a2)))) (q (q (q (w 0x1b9e0a082cc8b2f 0x1e0e16782970525 0xd4446b47cb85a2 0xd442bf434b8696) (w 0x26ce09e82ce930f 0x36c1fa49cd8406 0xd9c4ff89e188e2 0x1342503c3190916)) (q (w 0x1f243df87431396 0x1f123a1c01b0f8a 0x281c3a1801b091e 0x229a3a1c01b0f8a) (w 0x27a41de89a7085a 0x1f12453c01b0f8a 0x134a4d3c01b0f4e 0x26b44d34a118bca))) (q (q (w 0x177a4d3c01b0f8a 0x24342c984610566 0x1c544ef86f1124e 0x1f0c1ec89a708ea) (w 0x1f442d387c10e86 0xc6450847438fa6 0x11aa4d3c7c90f7e 0xdfc09d831907ea)) (q (w 0x26b426988d913d2 0x6c3e287c90f7e 0x28fe00d87c5091e 0x11d42a1807b0f9d) (w 0xf641ae87a313c6 0x249c3498a3f0f86 0x1d0c3e689df117e 0x169c3e0801b0f8a))))))) (q (q (q (q (q (q (w 0x1ee3dd87d30fa2 0x1f143e487bf1421 0x1ea3a1c3150036 0xb5c44a407b914a) (w 0x1f2645387d08f77 0x27a2453c5410b0d 0xf643d149a7934e 0x269c23a848b0f86)) (q (w 0x1f144f487c90f9a 0x1f263e887c10036 0x6c3e2848f0e85 0x22624d3c7d30f92) (w 0x1f0c1ec874308ea 0x1f442d387c1134e 0x1d0e3e9807b0f92 0x177a3e4c0ed05f5))) (q (q (w 0x22943a148998b9e 0x11c40a683f48e87 0x122c269837f08d6 0x1f143d389e90632) (w 0x223a03dc07b0036 0x1bfc504488f81ba 0x176c10e854d0352 0x1f1c4d684750bbe)) (q (w 0x1f3c3e087810f7a 0x1f442d389df121a 0x6c3e2807b0fa6 0xc9c210407b8e86) (w 0x1ee452807a8e87 0x17842ef85ad1495 0x14dc0fd856a8b5b 0x15342b947818a7e)))) (q (q (q (w 0x10f426847bd874a 0x2974268443d9422 0x1f1e00d87c500f6 0x269e00d87c5091e) (w 0x1e9e3d3844111d9 0x1ea453c513114d 0x1e9e00d87c50f4e 0x12842e186631419)) (q (w 0x190c2ed87cd0a82 0x1e9c3e789df121a 0x169c4d387c708ea 0x1ec3e987bf0fa2) (w 0x1ec2df801b0f8a 0x190e1ab847080f7 0x27a41c4831914ad 0x1ec25189ad09a6))) (q (q (w 0x295a00dc01b0f8a 0xdbc238407b8ac2 0xfd400680db0f4f 0x229400d47bf9386) (w 0x125c249831e8037 0x14fc1c68a348f8b 0xd5c4b547c78a6e 0x1f36237847107a2)) (q (w 0x1f3e1ee80eb0845 0xe1e20583871119 0xbd23e9c9e108d5 0xd9c4e8488d85ae) (w 0x157c17285ee914b 0xb3c06c829292d7 0x1bc42c749a78596 0x16dc26949d18e2a))))) (q (q (q (q (w 0xfc08e49e18fa6 0x27a61ec89f893c7 0x8b42f64a098e32 0x28d623a8a4c941b) (w 0x17aa51fc06f0169 0x156418f4a4d8ac6 0x2976113820494a3 0x194e13286330ca5)) (q (w 0x295a3e2c7c508e1 0x177a532c31f0aba 0x9843024a698b4e 0xd2c4d7831e94d7) (w 0xc642254a6f8aae 0xd442254a718626 0x26541c1872086a3 0x29d6161846e8e43))) (q (q (w 0x1bda53bc65904f9 0x1ad42644a798cfe 0x1ee18c807a8d6b 0x17b42f483891435) (w 0x29ee18c85669437 0x60a53ec3d9083d 0xf6420e4a7f8262 0x2a0e08281849503)) (q (w 0x2992330c6610579 0x196c3404a6591f6 0x23ec2684a8584fa 0x2a262d985ea950f) (w 0x134a545c0dd07e9 0x3ec0c44a8d891a 0x181c1d58578951f 0x11ec17387ec9523)))) (q (q (q (w 0x2a560fe82ce9527 0x29254bc1310f0d 0x7fc16840a58462 0x2a6e0f0824e9533) (w 0x292a54ec35d08c5 0x4cc54b4a9f8a32 0x2a862a68576952f 0x17fa551c20305a1)) (q (w 0x4a43004aa584ae 0x12845164aa7824a 0x2aa61bd8554945b 0x11ca555c2570351) (w 0xa5c1684aad8296 0x1e1a558c2cf155f 0x2ace3f18013001e 0x1c9255ac5a70b1d))) (q (q (w 0x5041674ab7875a 0x2ace0048ab29573 0x94255dc50d0495 0x9bc1274abd8136) (w 0x2b060ff82ce957f 0xfca561c1db0a45 0xa5c2f643f38806 0x11c406d846a958b)) (q (w 0x2b26104824a958f 0x61a565c26f04a1 0xd742994acd826a 0x138c2d185c8959f) (w 0x14e41c1836c89c7 0xc542284ad18a7e 0x29e4471444d889a 0x29e63f18ab288a3)))))) (q (q (q (q (q (w 0x5b2559c2910599 0x28da569c169019e 0x92a51bc88709c2 0x3641654ad58392) (w 0x8a42c14ad7859e 0x2b6e2de87ea95b3 0x14ba56ec90908dd 0xa6c1494adf8a82)) (q (w 0x2b8e2a0857695c3 0x2b9606a802d0349 0x2b9e0d782691271 0x15d428282330a5d) (w 0x1c2c30388af0db2 0x2ba606a81a48e17 0x2482575c54b0bb9 0x8444a44921820e))) (q (q (w 0x2bbe0fe87ca95db 0x2bc60d181a104a5 0x297629f8a5d0a6d 0x41e3a581070e81) (w 0x163a579c1bf1291 0x197c2c94af589b6 0xd5c2a0853c8cbf 0x2be6377859295ef)) (q (w 0x17aa57dc6510475 0xd5c2994afd8536 0x2c06116856a95ff 0x11c2581c2591119) (w 0x2c1e09b8b058932 0x2c26084810511cd 0x11c2365c6cb0599 0x2c2e35c83f5080a)))) (q (q (q (w 0x2b72586c40507e9 0x261418a84911466 0x28ce0de823a8923 0x2942587c5a71095) (w 0xa52528c583127e 0x136c2c84b11852e 0x14e41c1853e9627 0x214049871e962b)) (q (w 0x2c66193839c962f 0x24ea58dc3af0af1 0xebc3974b1d8126 0x2c8609a8184963f) (w 0x232a591c55b0a71 0xeac1cd4b25817a 0x14e458082ce964f 0x25ec2fa4b01962a))) (q (q (w 0x191a594c2d712f7 0x1afa323c1f10c02 0x2cae434800f0012 0x3c00481a30495) (w 0x3c00481a10376 0x2840c44b2d8376 0x244a598c0f9165f 0x1740514b33828a)) (q (w 0x92c02e8a2e966b 0x51c1674a2f849e 0x2ce656b8a2e966f 0xb3a596c0131659) (w 0xc9c3bb4b399672 0x119c20283349677 0x2400786ae866b 0x2cf63ba80130eea))))) (q (q (q (q (w 0x10462f584110b71 0xebc38f4b3f8bde 0x16141c485689683 0x3ec0c24b438b02) (w 0x2d1e06e8472968b 0x25aa5a4c4e515a1 0x1046172855f0822 0xdba4b5c2e5134d)) (q (w 0x3744d3c473136a 0x260e4c185b8936b 0x17a25a5c03d0231 0x7dc4af4a0d941a) (w 0x158c5734b4d84a6 0x7dc2af8538969f 0x7d44b882ce96a3 0xfde4c183f692e3))) (q (q (w 0x24e24c1c1cd04a5 0x13222adc1b70ab6 0xc641e64b538756 0x2d5e2f2858496ab) (w 0xe625acc5570b01 0xd741cd4b5b86ba 0x2606098898096bb 0x28404e809f002d)) (q (w 0x23ce23d88f296bf 0x51c0c3805f059d 0x61c57282cc96c3 0x2d8e26d87e495cb) (w 0x1a9a572cb6115c9 0x159a5b0c35f06b2 0x6941684b65871a 0x2da60ff8ad096cf)))) (q (q (q (w 0x1de2271c5bd09c5 0x2d942f64b6b8a86 0x11d44fa4b658bd6 0x2db60e38abc93eb) (w 0x2dbe04d80970d5d 0x9ac0e3809b0491 0xefc1e2831e96e3 0xb4019825096e7)) (q (w 0x2dde0fb8b2296eb 0x15cc10b83790f55 0x85e2ba85dd0bb6 0x1eae1b5813f08e1) (w 0x761a1801d006d 0x84c00e860f0351 0x2d5200ec0ad015e 0x14542ba4037862a))) (q (q (w 0x2cf2109c25b015f 0x4621a1c27104e6 0xb9c55c460f8082 0x2de6061827c96ab) (w 0x29562ab8a5512cd 0x13325bdc077049d 0x155c2f54b7d8bca 0x277c4938a9c96ff)) (q (w 0x2e0e1ae876e9703 0x11ba5c2c3c7063d 0x150c5104b878282 0x2e2617485ec9443) (w 0x1dba5c5c1eb0a5d 0x22c438b4b8d88f6 0x171c3a548b189b6 0x8b449c4b8f8e8a))))))))) (q (q (q (q (q (q (q (q (w 0x10d43a74b91836e 0x2e5619385069727 0x133418a8319079d 0x2e4e5c9874a972f) (w 0x239a5ccc35d10f5 0x1b942b94b9b8b8e 0x2e7e02f824a973b 0xc6424d85670be5)) (q (w 0x2e8e21a876c9743 0x80446a4ba58b8e 0x2e7e5cf825091ab 0x2e9e18989cb11d9) (w 0x9425d4c3c9162d 0xb425d5c1dd03b6 0x414145818b048e 0x2ebe04f8936975b))) (q (q (w 0xb3416781fd15d1 0x1c7c0c987709763 0xeac3f448cb9196 0x2ed60f0853c9767) (w 0x8f25dbc48f11b1 0x38c08f4bb5976a 0x2eee049817c9773 0xc7a5dec09302f5)) (q (w 0x3e43c34bbf8b6a 0xc1c2734bc181e6 0x139627984e489cf 0x2c2219ac0db0669) (w 0x3ec5e0410d821a 0x282e2d88a0a9613 0x29f23c7c0130f1d 0x3e45224a7d895e)))) (q (q (q (w 0x2d3e0db8b4e9783 0x285a38dc4b10e35 0x12cc4624a178972 0x27a625889e8918b) (w 0x22fa25bc4b70f9d 0x6d420844ad895a 0x1f3e48189c28823 0x28221f1c2fd07c5)) (q (w 0x66c3234a098962 0x124618e84908c8f 0x1a122adc1af0ab5 0x12e44944685896a) (w 0x292e2778a4a9253 0x2bca54fc4ed153d 0x13b43d74af38332 0x1efe48187be8f5f))) (q (q (w 0xdb2381c4b90e05 0x2f0e29b853900ce 0x2a023c7c1bb0f1d 0x12ac5934a81895e) (w 0x274e25589d2964f 0x2bba573c1b715cd 0x12ac3874aef801a 0x1e8e25887a28e1f)) (q (w 0x1aca5e2c4b50c19 0x2b6c3f246b38b36 0x2f1e23a846e95b7 0x1fa25e4c21d0c79) (w 0x136c2824bcb8a2a 0x2f3e1d6873a979b 0x19c113c2270411 0x2e7c1134bd18a6a))))) (q (q (q (q (w 0xc4c2b442278496 0x2f4e36284de8ad3 0x16020a2c1451505 0x21d25eac4f509ee) (w 0x71449c4bd7864e 0x17045884bd9839e 0x2c46003802d055a 0x2a0a291c5690a45)) (q (w 0x4cc0c345698262 0x171c41b4bdb813e 0x2f7e2e3882c97bb 0xc5418c84051485) (w 0x14dc03382049487 0x7025f1c53917c3 0xc943534be58c82 0x4140848af097cf))) (q (q (w 0x2fae04e818897d3 0x1db25f6c0e302d9 0x2c542b54bef8b8e 0x14544394bf18a72) (w 0x2fd628a886e97e7 0x20e25fbc01315e1 0x7dc125494d929a 0x2fee1bf872097f3)) (q (w 0xab25fec1c50559 0x2ffe00380d303a6 0x163a600c5630bdd 0xfdc5264c0387b2) (w 0x12342f74a4d8ac6 0x301e2508998980b 0x21b643485a710d9 0x4c47b85a71655)))) (q (q (q (w 0x21b64368009001e 0x240078013034d 0xa043c74c0989e6 0x303600981a09817) (w 0x21f2607c3af0e71 0x1992608c87f0b4e 0x2b8c48f46658c6e 0x13341bf836e95c7)) (q (w 0x30564a9877c9827 0x2d1e0a68b470599 0xc1c181830f0f01 0x190e3218530982f) (w 0x3ba60cc14108e1 0x305260dc5fb0c36 0xdac35c4c158b82 0xb3c1718c0a983b))) (q (q (w 0xa041644c1f85a2 0x26c1294c2185be 0x2cfc53d85b89847 0x1adc5a94a7b96ca) (w 0x308609e8c2096a7 0x2cfa612c6ef0b21 0x14e2613ca7b0456 0x15e2614cbf10456)) (q (w 0x18cc5f24b419682 0x148e2918b429857 0x29a25e3c3d1178d 0x145428247138e26) (w 0x1c6453e4c2d9266 0x28ba617c76f0e33 0xc9c2844c31829a 0x2a7c21b85d29867)))))) (q (q (q (q (q (w 0x1c2c2ee4a9f9496 0x1c2e2a185a70a2a 0x23f261ac2e10599 0x27c42394c3789aa) (w 0x266c08581070292 0x41e3a587490ea6 0x1cf408384670851 0x122418f83470972)) (q (w 0x1d2447e87530916 0x30dc25a874b134a 0x12d4245874b1332 0x1d243a988fd134a) (w 0x4140848740820f 0xf4432f82be8853 0x119e238846b0242 0x4c00780090da1))) (q (q (w 0x2304462465f90c2 0x7d456b499b8106 0x4c00481a2934b 0x30e626d884293e3) (w 0xc7a61dc35d1079 0x7ac3f34c3d8782 0x243ce4c3f8faa 0x2d6a620c00f0026)) (q (w 0x12c43d04b5b8962 0x2d765ae87e69887 0x3102622c00f002d 0x2435e4c41909e) (w 0x311e42e800f0026 0xe6a595c0131655 0x17d2477c23d11de 0x12e450c4afb95f6)))) (q (q (q (w 0x4400a81509433 0xc9c049839e9893 0x28661938a189897 0x612626c0930ee1) (w 0x96c17a4c4f805a 0x314e27881a898a3 0x40607b81010345 0xe6c193835d10dd)) (q (w 0x20244e54c55873a 0x315e22188310942 0x118a62cc40d089d 0x71c12846618cc2) (w 0x317610c85dc98b7 0x1c5a62fc4810cfd 0x4cc4734a919522 0xec45e44c619662))) (q (q (w 0x612631c5790aea 0x131a572c13515ca 0x10ec34083b10d56 0x10ec33f4c658872) (w 0x8b459c4c678872 0x11d421684ce98d3 0x31ae0f08530899f 0x15cc456854518cd)) (q (w 0x6a41d587170c0e 0x31b624187ae98cf 0x31be24184810d01 0x276a638c36b0a7d) (w 0x120c62f49db8876 0x31ce1a085d298bf 0x8ec11e80210385 0x31de14282cc98eb))))) (q (q (q (q (w 0x31e617a82d50c09 0x4e44734c7b84b6 0x31fe06483e298fb 0x244a0b1c06b02c5) (w 0x18fc63a4c818262 0x10044514c838bfe 0x10e431f89b918ea 0x17d434085ff0ca2)) (q (w 0xbd40f58c7b05aa 0x115c1fe898898eb 0x26260f08afe88af 0x154a57fc09d030d) (w 0x25c49b455386fa 0x31ee36c852e926f 0x321621c843b1495 0x183438288991371))) (q (q (w 0x276c3028c6f1133 0x251a643c60d0d62 0x26242384c898266 0x49c2fb498985a2) (w 0x32361d588ac9917 0x18a231ac635120d 0x2dca483c26d04d2 0x272c26a84d1093a)) (q (w 0x32463958c8f81ce 0x20b2649c041063d 0x20c40c8818d1922 0x2c6a648c74b1012) (w 0x32043a54c9584c6 0x325e050809f11ce 0x29fa64cc06311cd 0x2ccc4734a7f81e6)))) (q (q (q (w 0x326264dc0a1013e 0x3266069824f16ea 0x61c0698c610e95 0x2a6a630cc970312) (w 0x19740bd82bd00ee 0x326c0c3465d9182 0x230659888e91202 0x2d62126c1e10499)) (q (w 0xec451449018a3e 0x2a6e50b872a9453 0x272a64bc32f1211 0x2dcc26b4c9b8712) (w 0x2fac64c8186993b 0x259a64cc72b013a 0x103c0b64c9f8b4a 0x328626988fc881f))) (q (q (w 0x1344269844716e5 0x329612d87ba9947 0x1352653c3c11785 0x1cac1e48a0514a2) (w 0x95412d8259106e 0xc7a528c8091062 0x32a62c1893f071a 0x130a645c1231915)) (q (w 0x11ec2ef4cab8876 0x25ee0f5897a995b 0x1802657c1910ed9 0x1192658c08d010e) (w 0x155c2c14cb3809a 0x20dc39583c9196b 0x32de12a825b04b2 0x135265cc3c909a5))))))) (q (q (q (q (q (q (w 0x32a265dc3a1085a 0x326c513440b8816 0x326e24684d309a2 0x4ac41584a311b1) (w 0x236640488310242 0x2aaa65ec5c10fb5 0x4dc4724cbf98be 0x22b2660c47b1056)) (q (w 0x1814637843b18e6 0x1bec38285dd0432 0xb5c389860d0f76 0x1e4c41788070322) (w 0x20e43f9882d11fa 0x1db4660871298e7 0x32f441c894d18e6 0xb5c41688fd0e96))) (q (q (w 0x14f2639c7f31076 0x2e12660c2210456 0x31c13f4b858782 0x274a661c2bd0572) (w 0x2bf41564cc588f6 0x189433080e905a6 0x90c3148a5508ea 0x7842ab87db04da)) (q (w 0x3c2312c7f30256 0x1ba40bd80c500fa 0x14bc15882b50b2a 0x198626d859480fb) (w 0x5f40bd80271915 0x22c412780770bfe 0x14bc0de81e103ce 0x6c449c8541044e)))) (q (q (q (w 0x277c36b85f50c56 0x12644154afd89b6 0x1896483862514aa 0x24e41d08a5f1755) (w 0xd5c3128cb516b2 0x20c42ab89650a6e 0x189645f8693169e 0x22ac1588aa90a5d)) (q (w 0x17bc2d284750b22 0x297e16985d50bd6 0x187c52f854100f9 0xb5430281a90dc2) (w 0x95413788950e56 0x18ac41b8793105e 0x277c37786d70bea 0x2e7c564407d8fe6))) (q (q (w 0x18a452fc1c50c3f 0x20d426d807d15fa 0x255c4198b4f0c4a 0x201c3b685c509ca) (w 0x1fcc3c98831105e 0x20dc3ed882d11fa 0x225203ecc7318c2 0x1834467462585a6)) (q (w 0x2bf607a88e69593 0xb5405783b11179 0x183444a86e5119e 0x1fcc3c9882f1757) (w 0x31946464cc78a4a 0x1e4c417880714d6 0x183437286b10a4a 0x23f42e28833198e))))) (q (q (q (q (w 0x31963ed85d5105a 0x17ac21c85a513ed 0xb4c1da854118c6 0x145444a88cf015e) (w 0x319a631c60d0dca 0x1e4c417880704c2 0x318c41688fd0a2a 0x1e4c41788071066)) (q (w 0x20d42e2882d11fa 0x1f463987db18ca 0x2f844b2407d8f82 0x8c40da8cbd0cc6) (w 0x2f8603e8c730aae 0x2932631c0850735 0x14dc03382050446 0x2f8465e866312ca))) (q (q (w 0x31cc2ab807d0462 0x25f61e3897c840b 0x8163ed85c50409 0x1e4c4178bab1065) (w 0x175441688fd0fe6 0x20dc12d8c730a4a 0x1f6a102c07d040a 0x8161028bab8b8a)) (q (w 0xb54470c8e10aa9 0xc8c33d4be1912a 0xc7c36e850307f2 0x1cac2aa85130782) (w 0x95c2c08583065e 0xddc5f0825504b2 0x136c5c585330a82 0x201c2b68cbd1072)))) (q (q (q (w 0x20243c98831105e 0x1b5c41981eb0baa 0x23f438a86c913be 0xed463a4be18fe6) (w 0x20dc12d88cf0762 0x183433486fb17c2 0x23f43c9882f100e 0x2eac41a87f3105a)) (q (w 0x1f603e8c73040a 0x20cc102c5151171 0x2f864db88c89173 0x6245e0805d11cd) (w 0x319607d856911ca 0x2f82633c97d14d9 0x1b5c2994be18ca2 0x1caa639c4db13be))) (q (q (w 0x64c3b6874b18ca 0x20b43ed807d0322 0xdf410c863480fb 0x20e44a687130bba) (w 0x1eec30687050b82 0xb5c3c9882f0ada 0x14943ed87f31076 0x1c4c4fa89f698cb)) (q (w 0x20dc2e08839129a 0x20ec16b807d18ca 0x319641987db0fe6 0xff40d487af1405) (w 0x1774356858f0a96 0x20e44a6871309b6 0x1b5c37786c9197a 0x18344ef87150e0a)))))) (q (q (q (q (q (w 0x201c4198c65106a 0x20ec16b8793105e 0x280e3ed85c50fe6 0x226c53489f51145) (w 0x3196335866d121a 0x31d6281833b0ba5 0x1ab42a587af08ae 0x29a42ee83fd0196)) (q (w 0x243444d8af51626 0x19b436386d50dda 0x115e26d86690cd6 0x280c3a588c111fd) (w 0x8842ad46c78f82 0x22322adcbe30a72 0x1774386867314a2 0xb5c03e855b0a82))) (q (q (w 0x156e33182310fe6 0x20dc12d8c651119 0xb5c03e88330ab6 0x20e436387f31076) (w 0x1f6c2e28cbd129a 0x281465484d48ab7 0x1cac36ac3c909a6 0x2c0c41b82550e1b)) (q (w 0x136c22b870b111a 0x1e4c418882f100e 0x20ca22bc2d71012 0x156c41a84570b8a) (w 0x280c65e8839129a 0x1fcc03e883b0d8e 0x24c46244578fb6 0x155c2ae83ce8ab7)))) (q (q (q (w 0x17bc26989ad191e 0xbd4169874b0946 0x2a6a2aec8091062 0x2024418874b191e) (w 0x1f445f86090d8f 0x20ac385c7f30256 0x23541de836c9183 0x23562ab85830a6e)) (q (w 0x280e41b82631931 0x19a42ae825511aa 0x1f4460876d0c1a 0x23563ed845709ca) (w 0x115c17688d90cb9 0x197612a87f300fa 0x1db45018a6f09a1 0x19a42ae82550cba))) (q (q (w 0x235424688a50c1a 0x1f4404883109ca 0x1db232ec7db08ae 0x230646088d598c2) (w 0x48463086c70ed9 0x182436b86ef0f9a 0x20cc26d88bf13be 0x20d4460848d0b8a)) (q (w 0x1f6c2e088390cba 0x157232ec45700fa 0x115c03e8cb7137a 0xc7a363c65d0f82) (w 0x2a3c3a548c18a42 0x1f6c3f988c900ee 0x964386883691b3 0x194446c825504b6))))) (q (q (q (q (w 0x20d4385876d0bea 0x1f440488310d8e 0x1572363c65d0f82 0x22cc2f4455d996e) (w 0xd5c2a08ac708d6 0x1b5c26d8c731716 0x20e42e289df1066 0x1fcc0f587db0b82)) (q (w 0x12344de855d106a 0x19743e086c71056 0x2ba2aec45700fa 0x23a42ae465d85da) (w 0x170464d874a8abb 0x1f6c40488310aba 0x1d2a22bc45700fa 0x20c42688a11088e))) (q (q (w 0x1c4c4aa455d9012 0x11d43ed87f305ae 0x20ec03e855d0d8f 0xf0c46e874a8e17) (w 0x2024418855d11f6 0x23522aec07d0e16 0x2eac45c470b9922 0x20dc03e84d30742)) (q (w 0x1c2c3e0825b0aba 0x15762ae883708ae 0x3302363c83b0d8e 0xf1446e470b80c2) (w 0x1b1c251855c8e1b 0x4dc474407d80fa 0x1576648876d11ca 0x1d2a363c1370309)))) (q (q (q (w 0x1f622b807d0aba 0x2d0a22bc3d912b9 0x7f44d9455d83ea 0x189631282cc9173) (w 0x6f411b82510035 0xb7246ac25500ee 0x7fc61142dd8cca 0xeb41d587368ccb)) (q (w 0x25561d6873291b3 0x28aa4d9c2551129 0x99c12749bd88f6 0x28ae04987649407) (w 0x942528c3ad0e59 0x225254dc26b038a 0x3c4f84af584b6 0x106423049f18376))) (q (q (w 0x26e445f86e90d52 0x308e19388b09757 0x1ce2595c8691655 0x9643924c65810a) (w 0x14842c24c9985ea 0x19c29a87229953 0x308e0de8c228e47 0x2aaa5c6cb8d0efd)) (q (w 0x3242fb4cb78cfe 0x22c1c9846308be 0x4ac5d54cbd8122 0x330609586e89757) (w 0x30025cac1bd1729 0xce414f4c0185d6 0x13c427685d2998f 0x19fc16a81a89993)))))))) (q (q (q (q (q (q (q (w 0x19da665c3b7112a 0xdec51e4ccd824a 0x118a2edc5db0bbe 0x22ac4938a3d86e6) (w 0x31f2667c47913be 0x1bc0b44c7d827a 0x3c6058c3499a3 0x335650f8c6e99a7)) (q (w 0x311600480131889 0x1f5266bc29b0f1d 0x1c40b24cd98256 0xbae1758cd099b7) (w 0x334624980e502c9 0x59a66ec0e3022d 0x329a66fc0e305d2 0x3c2653ccb50aae))) (q (q (w 0x3ac3744ce18c36 0x338e0468cb1154e 0x46c08b83531471 0x17f4310812e99cb) (w 0xc9c4fd412f8192 0x339e07a86ae8c43 0x602655c3a71955 0x33a607c81818132)) (q (w 0x33ae17182df1679 0x2b3a676c13313a9 0xe9c4564cef83d6 0x4c3604cf18866) (w 0x18f2679c00f0012 0x18f63d68863103e 0x2d0a67ac4770d01 0x211267bc581045a)))) (q (q (q (w 0x19da67cc87b08f6 0xe9c0df8cfb87aa 0x22c420e836106b6 0x10d46258b19096e) (w 0x1a8438b88eb064e 0x333c3404cfd8e2a 0x2340ba81770c06 0x31460d4cff810e)) (q (w 0x108260dc421083a 0x238a5f3c41f17ce 0x11dc37b86810a2e 0x26744dc8ce30c06) (w 0x21c5f3817501d6 0x183437d8435011a 0x28f25f3c7150d42 0x11e44dc84c302e6))) (q (q (w 0x277c358892717ce 0x118251ec4350c1a 0x2f9e1ec8a7d02e2 0xd8e094836308c9) (w 0x338e0ee822113e1 0x21da680c9e910dd 0x1dfa681c80103d6 0x6aa682c805118a)) (q (w 0x1cf2683c30306d6 0x243cc4d098322 0x33ca685c013001e 0xc9c4384cf390ca) (w 0x20042ad88469a1b 0x342e4208d0a9a1f 0x344626383ad0e39 0x2f3a622c7311889))))) (q (q (q (q (w 0x344e26484c508f6 0x1d7268ac3ab10c9 0xb3a68bcd1108f6 0x25342ef4d19826a) (w 0x10042284d1b9076 0x34762ab8be288a3 0x2e1c16684911515 0x1d32248c1410932)) (q (w 0x34144254a8b9a2e 0x114e18c84529a0b 0x21ea68bc3ad0e71 0x14fa68fc80503d6) (w 0x246064d218406 0x2652606c00f0376 0x27742f6497f92fe 0x349614d82949a47))) (q (q (w 0x1c3c30685d71739 0x1c3e1d5851513ee 0x1dea5cec51f1685 0xed42284d278756) (w 0x26e44fb86fb0762 0x114628a860d115a 0xeac2648bc50d61 0x97445b8b1a978b)) (q (w 0x21dc6088b12916f 0x136c3e64d2990fa 0xd9c3e387d28f9b 0x5240c347c78632) (w 0x4245224d2b812a 0x34be2d389f69a5b 0x314a214c0fb0851 0x12d458c4c538332)))) (q (q (q (w 0xd8e25983629633 0x2e9a259c02f1621 0x12d46254b11861a 0x276e25589da974f) (w 0x293249ccbd51271 0x100c5214a4d836a 0x2eb60a18bac9487 0x28ea5ffc0d917fd)) (q (w 0x13bc31a4a3b89de 0x154e27785528c6b 0x1f12470c4ef11c1 0x12bc62a47c5930a) (w 0x2c7625c8b1c9897 0x1a42248c2e70921 0x12e452346918962 0x12be2578be6948f))) (q (q (w 0x725f3c4b11979 0xc5c588401d8336 0x12ae2558caa9623 0x102a54ec4b11539) (w 0x12a44de440b97aa 0x1f1e2c587c68953 0xe6a258c4b11335 0x184585499b875a)) (q (w 0x42408281a2937b 0x32ae694887098ab 0xfd420283190f4d 0x2a0440347a7934e) (w 0x2d9a65ec2f91046 0x2a0c01689bd18aa 0x52c4c28187030a 0x34a6057884696cf)))))) (q (q (q (q (q (w 0x2efa698c4db0d79 0x6e448485ed00f6 0x26f600689bc9a67 0x149e49386ef0a4d) (w 0x2c6269ac5130b0d 0x1eba69bc5790d1e 0x27442a4854b07aa 0x1b642d384db1716)) (q (w 0x2e5c2dc45498e2e 0x2e5e24689b112d2 0x113a69cc8eb1631 0xf3c502c4d5140a) (w 0x1842364d3b9352 0x127420784d09a7b 0x34fe1e88b86881f 0x13526a0c5c517e5))) (q (q (w 0x12242458b731396 0x111c50844899946 0xc9c421448b89a2 0x2ba6a1c42114fa) (w 0xebc58c4d458a86 0x35261168bf09a8f 0x6926a5c1c51231 0x10d43fb4d4d8516)) (q (w 0x305c59c47f38fe6 0xc53b4c1783fe 0x21d45eb88b094ef 0x148c49c4d4f90f6) (w 0x22046a7883a8a47 0x216421a883a9273 0x2e465c885229a9f 0x30b63bd8c2d0eed)))) (q (q (q (w 0x2bea6a8c4db10f5 0x292c10b4d5389fe 0x34a66948842842f 0x35563bd89f70eed) (w 0x1882036c06d071d 0x10d442a462189b6 0x34bc4014d57906e 0x356640288010ffa)) (q (w 0x2c626adc1a317e1 0x34bc3ad4d5d8756 0x2e4c3ac875d0eaa 0x2eb41564d5f8976) (w 0x2d7a5d6c28b020a 0x8b456b4d618326 0x171c2e08d5e845b 0x2d4e5a986709abf))) (q (q (w 0x358e07d8d610311 0x34bc47b4d65975a 0x1dfa6b3c6bf0d7a 0x34be3bb877d1a5e) (w 0x2d4e1698b5305e9 0x4f45a28c151aa9 0x1ddc60a89f69aab 0x6446aa8d67122a)) (q (w 0x225260acd5f191a 0x31bc62f8a1f1556 0x4d45a24d559372 0x35540c8877b1ad3) (w 0x183437d85d30a2e 0x218c43f88711822 0x6c60a87ad103e 0x25845804d6b9abe))))) (q (q (q (q (w 0x211c69f89d09603 0x26e44ce84db08ea 0x2c0269fc87110ee 0x8b43604b0183fa) (w 0x2c040ff853917e2 0x6446b2877a845b 0x304443e822d1a7e 0x357c6b58c1510fe)) (q (w 0x171c6ab422d8cc6 0x145452587609603 0x1e4c4038833129a 0x10d425d85c71a9e) (w 0x8b4580843b0872 0x19fa116c5c10976 0xb540d489f70b52 0x21d444083b1076a))) (q (q (w 0x22b457a87b5104e 0x1746b34a4b994a 0x3ec2b481850312 0x292e52581911a5e) (w 0xaf43bd81211689 0x35540f18bf18322 0x120c24085170f5e 0x304416b85df0ba6)) (q (w 0x1eb440f887f10e2 0x357c6ac8cc91496 0x183438286fb0036 0x292e11685f50c16) (w 0x10d460ac5c700f9 0x292e1168a4b1a7f 0x1eec2d385710bb9 0x359643a887305ae)))) (q (q (q (w 0x6a453582d51129 0x27dc200867f0d02 0x359428a88891116 0x1b241d883b51992) (w 0x22b44dc86fb0e0a 0x358a6b2c60d0e2a 0x6446978d678ad2 0x8b45258d591aca)) (q (w 0x2fc444a4a4b9abe 0x17743d78219042a 0x182c24184810ba6 0x17d438986fb0e0a) (w 0x21c440f87ad0c1a 0x21fc16b887d1822 0x11ec14e8cac97e3 0x35645258bf0853b))) (q (q (w 0x8b469f8d5f045a 0x292e28a8a90845b 0x8b2548cc890d81 0xb94669422d8b82) (w 0x171c3f94bf1859e 0x2fc40fc8cd2995b 0x2f165e2874a97e3 0x17c610985410be1)) (q (w 0x2e3a5e2c5c71789 0x2b925c7cbc5086a 0x2e3c684874905ce 0x30bc3b64b8f845a) (w 0x8741094bc58efa 0x183444a86e505ba 0x30be12d87730ebe 0x80c0fc828114f5))))))) (q (q (q (q (q (q (w 0x84a669c2cf059a 0x226c30388a3116a 0x227c336866f08ea 0x334a337c2d305ea) (w 0x6c12d889505a6 0x209244fc22d0b82 0xb340d1828d0e32 0xb4238cc2e7059e)) (q (w 0x26140d188b595d2 0x3d447387190f32 0x8f2697c0e90206 0x3ac20083b519fe) (w 0x27dc4dc88ad0ca2 0x199c3cc85f50e32 0xa2c5cd869d032e 0x19bc16782cd03c2))) (q (q (w 0x96c15785d5185e 0xa2c31247198036 0x6c12d87190d7a 0xb3414581a28c4b) (w 0x26145a98719859e 0x8b45a2889f0c4a 0x18965c7801b04b6 0x1b942d284750be1)) (q (w 0x6c30689f71372 0x2d4e09e86248be3 0x17c2617c1390d79 0x6c12d8c2f0cde) (w 0x17c6116862516a6 0x28ca312c10315f9 0xbd433482ad1142 0x1c6416882d303c2)))) (q (q (q (w 0x18945cd80150516 0x2e3c00d825b113e 0x2e6a337c5f1086a 0x10d4337813d0272) (w 0xa3453d45f18be2 0x1c6410181f90502 0x1dac17382cf059a 0x6445c7822d168a)) (q (w 0x3ec67341f98be2 0x4d409c86ae8cdf 0x17c40c881f9027a 0x17c61738cd283f3) (w 0x17c244fc09319f9 0x1c622f8c22d0b82 0x28ce00a88a185ce 0x7e411685f10d82))) (q (q (w 0x4f409c86c08be3 0x7e60fc85f115fb 0x2f222f8c3b519e9 0xec4444888b09de) (w 0x1b9446786c90426 0x96c306871515ea 0x96c5644b538a2a 0x1c72564c01b0756)) (q (w 0x1dda5c7cb45128e 0x2e3c5e4c3ab040a 0x6c12d81930322 0x17c42644b8f9592) (w 0x187407884351756 0x23404386030006 0x333c3588609118a 0x4ac660860d117e))))) (q (q (q (q (w 0x11442d489f68be3 0x22245a984ef0872 0x1b9436483b50426 0x96c3068715040a) (w 0x38408b4b538a2a 0x6c2ea8b529757 0x2a0c2f8877696a7 0x1ff442d88190f4a)) (q (w 0x59a2f8c843017e 0x11bc0688af505a6 0x2d4c35e85f10932 0x6c5c781f9045a) (w 0x2d4e17480128be3 0x30be51c82eb02ce 0x1d04357866f0309 0x19bc5418bc88cdf))) (q (q (w 0x2e3c12d85f10322 0x4cc5e445f18036 0x2b240c8801b04b6 0x96c5254b8f8be2) (w 0x292c09886bc9497 0x6c12d8b8f1792 0x17c62f88ac90322 0x322439b898f1995)) (q (w 0x22b44dc837908ee 0x211c431881f0f5a 0x10d447287589497 0x2e3e20f807c9593) (w 0xf440c588d301d2 0x11d4238846f00c2 0x6c56489b91496 0x292e45f86a31002)))) (q (q (q (w 0x22fc3048d0f0035 0x904280839e9593 0x21dc68185330126 0x2b24582835706d6) (w 0x194436b8a4b0ef6 0x22fc2fa89df0d26 0x21c40fc822d0036 0x343c3bd4a4b8be2)) (q (w 0x182400d81331593 0x17c4525813f117e 0x2a0c5644a4b83f2 0x1f2564c8bf0c12) (w 0x11bc1ab83ed174e 0x1a4c4dc847508e2 0x2a0c3bd8d3f117e 0x1dea564c6c11592))) (q (q (w 0x22fc3048131177a 0x292c3608ac90242 0x17c443881f90036 0x1dec2b48a9083f3) (w 0x7e40c981910e6e 0xb9c16741f98be2 0x87405745f183fa 0x1a045358605112a)) (q (w 0x222444589f70802 0x1c5436486e50a2a 0x292e30686fb1992 0x17c4535cd3f1919) (w 0x8061008c708be3 0x17c60fc85f10459 0x26e41d883b51495 0x4f453543b1915a)))))) (q (q (q (q (q (w 0x2ff400945f18be2 0x1c643128c3505ca 0x20243a588310516 0x10d42e3862591ce) (w 0x28cc35e4a4b8762 0x7e41168a6b1496 0xa2c1684a338be2 0x10d45cd4a4b83fe)) (q (w 0x17c409c86bd0762 0x19ba1d8ca6b1466 0xb9c45c85f18322 0xa5c14c81629173) (w 0x6445e24163852a 0x6446164a33886a 0x2a465ca82ac94d7 0xf44564c49908dd))) (q (q (w 0x2a44074841f1466 0x10d425d88cb02c6 0x1a8c48885c100fa 0x145438a86c9117e) (w 0x1dda0b1c8b90b8e 0x24440b188b98322 0x24f461741638be2 0x2eac08d803f0082)) (q (w 0x171c07080150976 0x342407a84bb1196 0x7e411681631506 0x170451941638762) (w 0x5b22f8c07d01d2 0x6e414b829919ca 0x340088a91052a 0x17c42e0807d1a12)))) (q (q (q (w 0x171c38a86c90a2a 0x4f4099813f1172 0x358c3a045f180ae 0x58c2f8856903f2) (w 0x1aba519c22d0762 0x2c1609c8a918322 0x17b4535855f16a5 0x24f42258a39135e)) (q (w 0xfc02085c1037a 0x171c5d582ad0236 0x1c5436489f70b4a 0x5425d88cb1a12) (w 0x34c0678d3f1172 0x28cc5828a9101b2 0xec411681630be2 0x20dc6ab874282c7))) (q (q (w 0x62c46986a301d2 0x21c425d809f117e 0x236458088ac8763 0x1b04082818b013a) (w 0x58c0fc84bb0762 0x4cc09886c08763 0x2e7a1d8c1630762 0xb4c0e2889504aa)) (q (w 0x157e0fe82cf17e2 0x3ac3018cf10d01 0x2ac66545f1803e 0x38c1358cf28157) (w 0x1ac0b282eb0172 0xe843ac80ab0e6e 0x26e4456847508ee 0x1dc431881f0f5a))))) (q (q (q (q (w 0x4ac4638ccf1a7e 0x200445f8609108e 0x2da3a1c8650abe 0xfe418f87590082) (w 0xda446c89db090e 0xde4238806100b6 0x26e445684750742 0x444328863103e)) (q (w 0x2c0422a860d0d62 0x1dec2ea84bb0e86 0xab46ab8d2e86d3 0x33cc0e285c70eb2) (w 0x1c6414582e105ca 0x540fc822d0976 0x2eaa3a1c1630d82 0x59c1748cf3007e))) (q (q (w 0x1d6439b80e105d6 0x231c23b80e90156 0x207c3d688471982 0x11d445f860910c6) (w 0x234e4dc88ad06f2 0xf441f689f9106d 0x26e423a88d308de 0x1b0469f88bf0d46)) (q (w 0x8b41b487431002 0xec43bd887103f2 0xda609e822d82c6 0x225400782d317d9) (w 0x2e401f825504ce 0x2ac3ac8737016e 0x22b423a84770742 0x218c40f87ad1372)))) (q (q (q (w 0x18244638d3f10ca 0x211c40088bf199e 0x17402b81210ef6 0xec40fc8369027e) (w 0x17c21b4c22d02c6 0x1eb441b87438112 0x333c3748863103e 0x22fc304817b108e)) (q (w 0x211c4dc84770b8e 0x2c0409083b10ef6 0x4ec0b1822d0976 0x8b40b183690d82) (w 0x6446b3877a845b 0x7e40b1822d0eb2 0x7e606283e282c7 0x5aa116c4351411))) (q (q (w 0xa6c2dc80590826 0xb9c2f682cf059a 0x1ac44dc8d1308ea 0x2e4c64480598c1a) (w 0x1d3425d85c1168a 0x8b43be416b968a 0x5ac3bb876f0eda 0x16520b5c5c70b82)) (q (w 0x180c116c19d033e 0x3b407583250d02 0xda61ec8a7d1502 0x116c0f085410a61) (w 0xb9c0bd82cf0bde 0x22043d88879147a 0x1bc4351860906d2 0x33244ce89df0dae)))))))))) (q (q (q (q (q (w 0x11dc23a87151136 0x22fc35b84c508f2 0x3ac19c86768763 0x21cc53e8a8101da) (w 0x22b435183b10f4a 0x11dc38a889b1992 0x22fc35b84c508f2 0x104e0f08ade8763)) (q (w 0x136c17382cf0bde 0x20cc41c88351076 0x267465e84750762 0x22fc35b86a3098a) (w 0x2a121d8c9df0dae 0x27942c883df06f6 0x277c6a7894d0a4e 0x20bc40387150de2))) (q (q (w 0x104c59f43df9072 0x2fc417382cf0362 0x11ec1ef88a88827 0x20d426d84131a9e) (w 0x10ec41988311072 0x1b5c1d884350872 0xabc25d801b13be 0x21a42af43b1808e)) (q (w 0x21742af44139102 0x157c41d452790ea 0x104c29383691062 0x32f4664847708f2) (w 0x1a8c02389b9133a 0x1c54378889b117e 0x25342a089e68827 0x157c5cf8bd91a9e)))) (q (q (q (w 0x104c21a8831120e 0xec40fe8c210976 0x2e21d8c5c102c6 0x16645680590742) (w 0x10d46a7847b1a35 0x1c1444a825500b2 0xb4c02d84bb0c1a 0x27344b289630a7e)) (q (w 0x5ac0b183b10406 0x227a02cc5c10cc6 0x210c3cb883f1016 0x2a1202dc82b108a) (w 0x16442c785170196 0x212c24085a70ba6 0x1ab402d87c30abe 0x26e437d86f10dae))) (q (q (w 0x183426d871513be 0x20fc40582af108a 0x20ac21a88431082 0x212c2d3870680b7) (w 0x27344b2854105a6 0x212402d82030a72 0x58c2e0866300b2 0x25c55f405982d6)) (q (w 0x1662e3805880b7 0x5ae2ca83391509 0x136c1ec841d017e 0x20ec440887511ee) (w 0x332423b847919f2 0x26e4456899d197a 0x1bc444d88bf0d46 0xf7c45543b18e2a))))) (w 0x20e441a847b09b6 0x10e421d8d4f1066 0xec625d83b1086a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,11677712430),(14,45195780318025012126042923592916803598),(17,827042477460491792596444201032),(27,123159598211216),(33,7822338328240803946633),(42,120956950577291),(44,38219726907154816141339714305391312928),(45,1085463728873414795),(54,71334740861516989502693515),(61,1139543762806735053),(62,14362820694),(82,648596970684858415),(85,1115169305105029354649336339955677418265649167),(87,1657386792527913008),(102,8117522242974715674764),(115,15101173905),(128,7932973744041330139274),(131,14832304223),(134,824246153117778006),(151,205517995937372218446762295302),(162,120408805466259),(177,8855473083909187313758),(181,4125794408234286744328619875719339206968295442),(192,716157013214765191),(203,80273610948643),(208,873790146729820294),(209,873792345753075846),(210,873796743799586950),(211,124804368777350),(212,222108060057634),(213,873791246241448070),(214,873793445264703622),(221,107214464712872),(224,161631296610310),(225,161635054706694),(233,1035923583082487942),(234,1035927981128999046),(235,1035925232752582790),(248,10994520702001000833034),(249,10994736881380184383498),(252,282280555275775397087943393303),(256,1058470171944280203),(258,508963389050585136),(259,1053937981860438154),(260,1053944578930204810),(261,1053944579064422538),(265,1657386792527913007),(267,4237642504136466491769223306672095225784582178),(275,8744810635517526139046),(278,203417369329699),(294,792729752825872427),(315,1080963428250878096),(318,168229171781650),(319,513465336524537874),(329,1089971177462849682),(330,1089973376486105234),(334,309520072249205631669158510624),(335,6937420966373282454330931436748870),(336,309520072249205632218914324512),(366,4575242923781703172130),(373,1139531663614886033),(381,247615514018863101733507317766),(384,117661167575174),(389,14794739153262386675778),(407,132506990485680),(409,126458200129735),(410,133055739748507),(417,8892141388778314014750),(418,916177787583101432530488442964),(421,1139543212648243401),(422,1504253958830006342),(424,1049461873044013268),(433,12765628834200420605963),(434,12175328519691929477130),(436,33801038947253083342561130401299748573454094557194),(438,119860459298954),(439,128656552321162),(451,1026942225639678146),(472,23021349496673258332080553716020301215906568552480),(496,12470404365078758055954),(497,282280555275775397087943393298),(498,12470512453668838203410),(504,1089990970954121427),(505,981904030141407378),(506,1089988771796639890),(507,1103514965451964596),(517,8892326058356624605360),(519,123709353853068),(520,1139543762403811501),(532,100615985488010),(542,8892357587952868188354),(543,8412692696941886718105),(550,123159866687640),(552,20605346409166594728574073838160592928),(553,1008925627301560472),(555,13651153627726515724338),(563,544759813427198308464242081834),(578,247617025508246573941046968386),(579,307039356319764441765379637314),(580,8412728727937257513105),(581,8892357587952868016281),(584,1139543761330290875),(596,563013731606028348),(597,193520556802121),(598,28723388447),(599,7018560508610361091499881717309471),(600,409860003831472145),(601,851282596436500615),(603,12618090908207934595091),(615,123709017530457),(622,194620672491619),(623,194621209395299),(625,604188190048847275151204991154),(626,1859767),(627,16242262243),(653,113652309221987349571502152),(657,76171219020333934464827560),(676,170160293283386466029647195974474408517666),(680,13429734148749316948012),(681,307042076882487431396084695084),(682,13429788193594314162220),(685,10551947470166701637663),(686,623994626214584604382704558251),(691,1080994218401956012),(692,12282224787),(693,1135039063399170220),(709,1085496717980950733),(715,1103515515208163498),(726,7707625168553300273467448931876898),(727,1675407238955417684),(731,1026940026280878283),(733,16443482301),(749,517249969260297448407461202620828797698114),(754,8892357587952331268290),(760,9135466947420898994633011450401913398487471480842),(762,3539038),(763,14351864145614343323654),(764,14698143886),(765,14499438098204019736582),(766,14647012050793696149510),(767,213311967035426),(768,14942159955973048975366),(769,15089733908562725388294),(770,224856839127074),(771,3481969),(772,3514655),(773,3547451),(774,3383390),(775,7969898747490334834833),(776,3318029),(778,3514641),(779,3547409),(780,3186967),(783,8633913992795529773222),(784,13208386732862775025751),(785,436897544447148049),(786,5131979524584721123545809461231702),(788,963869287847886934),(789,3547423),(792,3350817),(793,216060746104866),(794,4132561623149539852322),(795,220458792615970),(796,14499591248083033849922),(797,3187043),(798,8854941604723439501356),(799,3186983),(801,109415904228889360551731242),(802,3186987),(803,163425616307353245215308726278),(804,3350827),(805,2213825487468602064910),(806,3481903),(808,3547439),(809,33853612518726032263757840),(811,3186995),(813,3350835),(814,1657386792527913021),(815,1053941280395296874),(816,13651108587333000773682),(817,16242229475),(818,8670811983992216232071),(819,80273610948675),(823,6752201965593921896478),(825,3547457),(826,3187015),(827,2028448957264014187361744988487686),(828,3252579),(829,14647165200672710262850),(830,3285347),(831,14942313105852063088706),(832,15052993570294320398402),(833,3285353),(834,12619077197077225750535),(835,3318091),(837,3318099),(839,3023183),(840,50032745693198),(841,3514703),(844,3187027),(846,80273610948709),(848,3449175),(849,3514711),(850,3383643),(851,2028466291749516060052333485178886),(852,3514715),(853,500916249433730844048614312445708524388418),(854,1630361895557636173),(855,711649014735487006),(857,16443408563),(858,35062686128492424460894240),(859,3514721),(860,986403780672577675),(862,1035908187906162790),(863,1089951383434608754),(864,1080944184179867760),(867,14698143894),(868,3449191),(869,76473192009122789901680778),(872,1053922586415644778),(874,8892357587951123038353),(875,3416427),(876,3481963),(881,125903880405126),(883,120409141239986),(884,423355959239458838),(886,3383667),(887,3416435),(888,3449203),(892,15705358563),(894,1585320401054597151),(895,14942313108601580388418),(896,111229477380744087111344231),(897,3357699279667662995487),(900,423371354281426970),(901,1058443230822129803),(902,123708548259985),(903,4612194981816639930456),(904,94018915745931),(905,563013181648896060),(906,3440734),(907,3473502),(908,58639839069354975732777094),(909,12322906983029065572432),(912,623994626214575619725585899720),(913,15906463915),(928,83572682735750),(929,1115169305105090209305787530566639819151302671),(944,4612208498113818460254),(945,247617327407619547476204552226),(960,76171182131347189529133243),(961,73146911988722182323912850),(963,100065357152390),(965,837749804301860922),(967,1026919683100868776),(968,15101198429),(970,14315123807345938333762),(972,981864992377716826),(974,1008886590141939808),(976,12765628835850292445210),(977,58830046847058),(979,73148646149317537614151818),(981,129207382007947),(983,31738103172507354574192674),(985,1053937981860438171),(987,1135006073687965820),(989,563001634427633696),(990,1657393389933232205),(991,73148646153823890047664332),(994,1026941125121343642),(995,76171255918323485374070989),(996,16617195862012337758510131421869432850),(997,8929066404872709161106),(998,7505387898412236316570225952514151),(999,1053963273782313164),(1001,8929215044004330766538),(1017,1008923976758140986),(1035,8633918497494601515146),(1078,9298248983227028275317),(1089,13429788191944845393964),(1090,131953073455153),(1091,1094504467595583690),(1092,196819561537603),(1093,196819561537571),(1094,1441220604195110944),(1095,1053958323832209555),(1096,28411970586423007132172302),(1097,1035951067181686880),(1098,51681073430560),(1099,10551947470165694996502),(1100,4612122919274463854624),(1101,3449209),(1102,8264979067335235330075),(1104,76471716269599640574312582),(1105,1693417239149863000),(1106,1139539913509396685),(1107,1085481871217631337),(1109,436900847076114464),(1110,436900846807679008),(1111,3481959),(1112,4243233078744483151910),(1113,1103514963975757970),(1114,58639802099289691528446086),(1115,508963938806128657),(1116,1035914782559707169),(1117,1058448728514674830),(1118,37480722275698114281439266),(1119,3506270),(1120,72846377841457033391915177),(1121,15839617219),(1122,10551947470165694996494),(1124,11142315338119512449038),(1125,123155906691105),(1126,1657386791252656176),(1127,124523528821368309623947296),(1128,8965991420966902775942),(1130,51680335159311),(1131,1139543212648366288),(1132,131951059804241),(1133,1139543212648317130),(1134,123709018415257),(1135,139100771729562),(1136,4575296993366718644258),(1137,113652751979875015265550420),(1138,87421510426710),(1139,963850593868234838),(1140,14631485535),(1141,3481935),(1142,132506252411081),(1143,28412708573288342992797710),(1144,85221144477754),(1145,37782510941183411468107802),(1146,3416379),(1147,1134987379708313724),(1148,837756952268292154),(1149,9335079445721964413122),(1150,1835103),(1151,14362591327),(1152,9335137998015349260457),(1153,14765744323),(1154,16980418780),(1156,9335079443522806939842),(1157,123159665098841),(1158,3416445),(1159,16980418748),(1160,96217939001483),(1161,87421510426771),(1162,102815008759955),(1163,842260551895662682),(1164,1058448728581857446),(1165,788217356300238987),(1166,842269348257251467),(1167,1062978718233223343),(1168,120410952949907),(1169,3383631),(1170,2892111),(1171,3416411),(1172,4169297444625050714129),(1173,8929260079443331440723),(1174,1612350795918393382),(1175,1657386792527462417),(1176,8633787858466026315806),(1177,8929278060856559296542),(1178,8634085096041432768608),(1179,842269899086766219),(1180,623994928446030515680660144166),(1181,423355959239426062),(1182,125909115543766),(1183,132505715417264),(1184,792727552393306248),(1185,240188780772685955332860796945),(1186,8929287095548503801968),(1187,87421510361227),(1188,30225580658760535538483206),(1189,32342455320769489149247494),(1190,1135040161366581334),(1191,11142315338119445266446),(1192,15034146912),(1193,1134993975368638494),(1194,1035907085978312785),(1195,933974),(1196,1761394),(1197,100616455241779),(1198,1666400589322010674),(1199,8633913992245169733770),(1200,129207784136843),(1201,129207784038539),(1202,1139543212648317098),(1203,1139544862318485724),(1204,134706416525492),(1205,76473487157030168680571050),(1206,990912328639144083),(1207,139104060407989),(1208,842269349196808334),(1209,96218677321870),(1210,8633913992245169840270),(1211,1058442130840871051),(1212,139102986403949),(1213,3948026603128125538351),(1214,1085497268072161425),(1215,626470808782882723663229714640),(1216,14429708435),(1217,824254950485901447),(1218,14698438810),(1219,1085497267132694729),(1220,896335087443210298913547182178),(1221,1612416766616289350),(1222,102816283836459),(1223,131951059410991),(1224,13577366650333239574576),(1225,8412728729038447247554),(1226,8892393619499203035336),(1227,9039931536143424225474),(1228,8412728726839155589314),(1229,12322861942083848118286),(1230,563003285842886688),(1231,1914089222441615402),(1232,1914056233065988110),(1233,14631223391),(1234,846779546028318867),(1235,1053962723422060682),(1236,123709421101208),(1237,1094477526070542490),(1238,15101296841),(1239,139104060383445),(1240,1139544861244612796),(1241,97313087782944),(1242,8634062613231090950282),(1243,10671538191),(1244,436900847076180000),(1245,423388948615282714),(1246,73148092724462484783751307),(1247,563003285842837578),(1248,4612194984015461744688),(1249,8634067138824709439682),(1250,7505387856700126030729720984199195),(1251,206724629602392),(1252,13356005721448725102666),(1253,8412728726838417309849),(1255,134702725243050),(1256,522480785271013458),(1257,1585329197751697440),(1258,716157013214765195),(1259,423355959239426065),(1260,1657386792527921249),(1261,193520556646432),(1262,995348850271780896),(1263,3407966),(1264,599231896087867832412541731028),(1265,972870438513459345),(1266,563013732344250460),(1268,12618090917005437370455),(1269,1855551773738893372),(1270,15101263953),(1271,423370803921633306),(1272,1026919682631098536),(1273,1657439569421631592),(1274,15100256345),(1275,522479686094930008),(1276,12618036868861905264722),(1277,1612350795918622790),(1278,129758143275051),(1279,1058469622188753101),(1280,10671472663),(1281,788225053955334286),(1282,1013427577862815896),(1283,8929282601297611768013),(1284,517970588104065111),(1285,1139544312226996437),(1286,139104597278893),(1287,423371354281492506),(1288,8892357587952868163778),(1289,76473450457222095885148360),(1290,12322934004627232448586),(1291,1288047087694594065),(1292,31133049921829493402714126),(1293,9335151511563212128465),(1294,103366643826847),(1295,1842040973782655010),(1296,4612194984016132948048),(1297,120960977158227),(1298,990912328639324365),(1299,1139543762471190745),(1300,2292159902540046377451316576657442),(1301,100066161713167),(1302,1026944424931295426),(1303,7158129430352400441490),(1304,129207784521837),(1306,120410079993883),(1307,76171292834334579537576138),(1308,1139536064882999490),(1309,277331515939597768003812868140),(1310,1271282689268734519517719133286386367656615951),(1311,792728651904958600),(1312,33853797224887238302990370),(1313,1080987619922960528),(1314,87421241925767),(1315,17594266632209),(1316,10670497807),(1317,8670811988390866796691),(1318,1139543762806472877),(1319,120960976511003),(1320,981863890114265169),(1321,1612345848116297815),(1322,1139543212648267957),(1323,1139543762471190740),(1324,103366642786331),(1325,8117544760972852535436),(1326,8670987639222433071242),(1327,70729023460506727251017897),(1328,1062978719844114637),(1329,7383693401798483610300883088785451),(1330,626470808561485763231843156162),(1331,62476068838734469718318642029392363586),(1332,1711436585595797564),(1334,9335115476166841483452),(1335,76473450479740094625972418),(1336,123159866687693),(1337,13355960682703672369243),(1338,8117553796212002873523),(1339,19949416075656205592248326),(1340,100067639132328),(1341,76473487395749536770457772),(1342,12618090910408166268950),(1343,87421443268750),(1344,12618090910408166268998),(1345,100615985512595),(1346,247613398103517356857292644370),(1347,9335079445721628868802),(1348,1139544312226742453),(1349,871585958027008477619062292512),(1350,139103322202320),(1351,100615985504398),(1352,5829828728713110102049),(1353,6973711533054597242971),(1354,846779546028163211),(1355,100066229706886),(1356,1058448728716075162),(1357,824254950418817166),(1358,1558304301117038618),(1359,7626495531045867648397989466619938),(1360,13577366650331427610672),(1361,1058448728715903115),(1362,1747451634289860642),(1363,122407096840658888262115334),(1364,13429788193594314203180),(1365,1819509228327788578),(1366,986403780672577695),(1367,851283146058317978),(1368,102816485294234),(1369,1094478076094660755),(1370,1666400589322141778),(1371,100065222598737),(1372,120409141239978),(1373,1049465718582927530),(1374,792729752825897095),(1375,1085463728873414798),(1376,1058449279075868826),(1377,128108541313191),(1378,1139544860908757171),(1379,120960977551507),(1380,139102919475354),(1381,1085463728604979342),(1382,12550660238),(1383,1630361895557619754),(1384,1058470171877130378),(1385,120958896726156),(1386,1040428282691272873),(1387,103366643761299),(1388,1085497266528559277),(1389,12214747238),(1390,76472970792326687394119834),(1392,1103514961828012178),(1393,911194900759269116913597939760),(1394,106665245892767),(1395,1085497268004839597),(1396,873796744135131270),(1397,14020088509751536091181),(1398,247607957383796146830655438854),(1399,8929066404873044705419),(1400,7158124910807975280774),(1401,255045873673460613462607675402),(1402,508958438966288416),(1403,129204025663563),(1404,1878064824006098994),(1405,423364756406353958),(1406,1080966725309087856),(1407,96217939001489),(1409,11806479189566281744401),(1410,56523111936245023673950241),(1411,139102919409823),(1412,87421443301514),(1413,599229175598864247485581377675),(1414,1089992620221554834),(1415,1135026960717471834),(1416,132506252288153),(1417,13651113095330943262770),(1418,129207784546474),(1419,86871082655759),(1420,1504258906229702670),(1421,1657386792259026961),(1422,25840670990358),(1423,1008885488952279121),(1424,12550660246),(1425,1085496717980573866),(1426,67707520536664406315245599),(1427,1504264404458881038),(1428,563001634427650090),(1429,1089970077414260850),(1430,8412526042313250930856),(1431,96217938968711),(1432,96217938993287),(1433,120407194804371),(1434,711653962940539014),(1435,846779545692659851),(1436,7158183480145401471146),(1437,1035914781552861214),(1438,810742502202261534),(1439,1139543762470928564),(1440,111227005224253652019314718),(1441,9298244509318241452204),(1442,100615985512601),(1443,986399381686542483),(1444,8670996655217579475082),(1445,7969898747490334834823),(1446,6862977020473640075402),(1447,1139543212312354989),(1448,1139539913509036205),(1450,139102919286954),(1451,72846340947976033335263408),(1452,1139543212648366256),(1453,1504261105521393734),(1454,100953939833754847493619726),(1455,788217355763310608),(1456,247615514129579596624601300998),(1457,1035927977571737699),(1458,9335151511563211866284),(1459,8929210537654112149663),(1460,8670987648018593210506),(1461,8633787863964255625246),(1462,792729753027223687),(1463,6457072074813548388382),(1464,788223404620783751),(1465,8412728724089973784721),(1466,96768768532615),(1467,1085496717980590253),(1468,168229171781655),(1469,96768768688143),(1470,72846193360509896266252482),(1471,1139544862318485692),(1472,481936843349909530),(1473,981871587366625310),(1474,8892357580805304238225),(1475,120960977617083),(1476,139104597278901),(1477,13355929156955920621615),(1478,9298140884736309698590),(1479,103371053621235555769139222),(1480,76171219020333935337275560),(1481,123159664853081),(1483,626470808745939689869910900880),(1484,1135035757280059467),(1485,824239005419749462),(1486,76171219020334484220641449),(1487,96768768655499),(1488,626471413208890032881357258924),(1489,963857188186169374),(1490,824245599737683998),(1491,12322888959833321889823),(1492,8892344068353730928655),(1493,84122707058824),(1494,842273747377578131),(1495,842269899086880907),(1496,58639839069350577686372486),(1497,131953609941073),(1498,91282607302564259926761486),(1499,1026944424797028506),(1500,118759403757704),(1501,10551960974367507341334),(1503,76473598022154291630325941),(1504,87421443252359),(1505,1062978719844090060),(1506,599228873367211134312962572310),(1507,120406858768467),(1509,131953610006631),(1510,13208386729564038815782),(1511,1134986279256858705),(1512,130305752514731),(1513,224308023345251),(1514,16175112368),(1515,1135033558256771143),(1516,72846488521905530851418279),(1517,11745353867),(1518,131953677172822),(1519,123157584019542),(1520,130872086713497819736834095),(1521,8707921672960638042284),(1522,215507366371334),(1523,7890714018136336801451453955981327),(1524,58639654547857848767987850),(1525,96217938968721),(1527,100615917846558),(1529,1089997561312190569),(1530,1053968764226060393),(1531,4624869764775942602002249773301894),(1532,1058442681200779430),(1533,623994626214575619725384573128),(1535,8486326528306989719699),(1536,139104395952301),(1537,13651113095330339184727),(1538,1139540463198101692),(1539,8412728729038313152706),(1540,124806650757288),(1541,8412557571359201657000),(1542,1026919682631073959),(1543,1089950282312196177),(1544,1135040163111411824),(1545,8634089657373004750986),(1546,12483747926),(1547,76171182131326297667141807),(1548,120960977551547),(1549,56826403584211640457302576023856037894),(1550,1058466323049701515),(1551,8412557571358597644442),(1553,6161730493406922915927),(1554,1878064824006230066),(1555,76473487395749536770457777),(1556,9298240006267967250602),(1557,3689556004516642701318),(1560,66195846802871445708161179),(1561,1612345298024849446),(1562,1139513522210095258),(1563,14497218655),(1564,8486484121854260568154),(1565,1008926170479853643),(1566,72846193301957052722593937),(1567,1053944579600277547),(1568,1008905284121591904),(1569,1558304301049856026),(1570,810742502202146832),(1571,1035926881885814886),(1572,981891933634019483),(1573,100953940049925980071526414),(1574,1008893184392421391),(1575,87421510344839),(1576,1441214007192444960),(1577,222109200908327),(1578,7158160953350030549130),(1579,1013431426757107798),(1580,1103501220080320664),(1581,792729753027199111),(1582,14020088509748381884461),(1583,122408351372412926619615298),(1584,117659489525846),(1585,12322848423588384858129),(1586,1089950282311655439),(1587,626470506366937860168910078097),(1588,71636012991137276994363562),(1589,1630397080600928330),(1590,2535561198998127675159085391904802),(1591,123315045737123898500644930),(1592,1058470171944239243),(1593,4243233078744483184682),(1594,113652235435006656753975369),(1595,846779546430816403),(1596,123624471422195408778313760),(1597,1914089222441812010),(1598,963873134997454934),(1599,282280555275775397087943393307),(1600,10671562899),(1601,747746615026334872448526532642),(1602,37783101318063511738794018),(1603,2535548817784235289859564826279968),(1604,10671497355),(1605,117570471193471488694116358),(1606,508960090515767328),(1607,1026944423118971025),(1608,117653515804703),(1609,68916594056362102688456841),(1610,202317723664401),(1611,626470506366924345523415040176),(1612,11806735941475158581280),(1613,76473487341701395520176281),(1614,68917073743777711762456721),(1615,1139543212648267893),(1616,14765654111),(1617,8412728728487013326993),(1618,4612194976866287083552),(1619,76473450479738995181224081),(1620,1085481872895901865),(1621,916151800327122249307646722098),(1622,1008908583394025530),(1623,963857188186144801),(1624,122406174417886809864421391),(1625,104575551794423928820195339),(1626,1139543212648169648),(1627,247613398103517356856688631842),(1628,132506252443793),(1629,15100223569),(1630,12618662935181008764995),(1631,2535548817784198423396314041933858),(1632,3468397745861227175958),(1633,94904883147790148037869610),(1634,12987070839973862924320),(1635,56831352556529929865878990329846833225),(1636,25233760344),(1638,136128068440738034159215693611858126782470),(1639,3579091738697572548634),(1640,986405426718515340),(1642,309515236545922659105995464738),(1643,1103507265045233832),(1644,837769592356200475),(1645,990904628299333777),(1646,99516071198856),(1647,1139531664151756953),(1648,1765458334472880134),(1649,1049464069583937707),(1652,716157013416091783),(1653,851283145185804318),(1654,87421241925771),(1655,13355924648408021164079),(1657,1080962878159519856),(1659,9298244509318241558704),(1660,9298212975316300472413),(1661,156546505898354161178027518096747805097990),(1664,846821717517667809981486530647),(1665,8855491099955487432747),(1666,708177872841491411418101317646),(1667,8670956114573656211590),(1668,86871619936289),(1669,981883686357368922),(1670,1080990361923018823),(1672,106391080584857454042120224),(1674,131956764057681),(1675,1089950282312065105),(1676,103366643761311),(1678,76473450479738993033724076),(1679,9298212957725321977899),(1680,1058470170803527819),(1681,76473560948463328129908768),(1682,1103514962096447634),(1683,1080950778497736734),(1684,111230030877649032968880176),(1685,120407194738827),(1686,100615985438855),(1688,69518621698681124309262435),(1689,626470808782806145974608036021),(1690,1085497266528452713),(1691,34155991790799201516257294),(1692,1914086472320417806),(1693,8855450582957910327440),(1694,8117553796209653702795),(1695,102266863099993),(1696,1089971722788937833),(1697,846820508149126330986011484182),(1698,13577366650333239762992),(1699,12322934004626560786446),(1700,76171182140359338062487722),(1701,8670811988390934077609),(1702,7158178974346951868550),(1703,1135030265761988697),(1704,9298212923639857995875),(1705,31738103240071243381465130),(1706,20771215915288456306240349591134552096),(1707,1080987070233444441),(1709,5111761502371808633840335143911558),(1710,12322934004627232448526),(1712,6457076578413041164321),(1716,102816619421849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577041,get4 s2577041 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577041 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1af41efc3d90cc1 0x202440e882504f2 0xec445086cb002a 0x1c5437885c7055e) (w 0x32dc44a441380b2 0x1074293c2d30672 0x22043da871907b2 0x11dc23c88291076)) (q (w 0x22b44ce8cbd1992 0x226c45f86a31372 0x176c455455f8e2a 0x20bc4a685b988f6) (w 0x10e421d8d4f100e 0x6c25d855f086a 0x22822afc60d0e0a 0x157c2ab85370606))) (q (q (w 0x58c2b684130a4a 0x104e02c85c70cc6 0xb4429f83030349 0x348a2afca4b03fe) (w 0xb9c18882cd0d66 0x198c2af83b11142 0xc4620982af00b2 0xec418884350c49)) (q (w 0x198c209855f055e 0xc462e085c700b2 0x169c2e985171aa9 0x25fa209c7151136) (w 0x104c42586cb0aae 0x26e445684750742 0x1f0c2e3882b086a 0x1e5c41f880b02c6)))) (q (q (q (w 0x1e64421828b1082 0x1896188884900b2 0x174c2c885171509 0xab2330c5a70902) (w 0x4c3a681c501ea 0x19844258b4f186a 0x202c15789b90d5a 0xa2c05f8841107e)) (q (w 0x1c54378889b09b6 0x198642189df0dae 0x198421a85c71055 0x2124312855f108a) (w 0x1643cc81630cc6 0x2a0202cc5c10622 0xc46351888117ae 0x1d542ad8b450eed))) (q (q (w 0x2312312c9e90ffa 0x1d6c5a2877d147a 0x189443988030f62 0x22fc3518cbd0c12) (w 0x10d438a889b1992 0x189602c801b00fa 0x1c22330c55b0eed 0x14cc470821d08b6)) (q (w 0x1ed443a84db1716 0x201468f888119f2 0x11e44ce89df0dae 0x171c31246b39372) (w 0xcb419c86a68c4b 0x29f4210841f0f62 0x1df2196ca7d10e6 0x17c4462470793d2))))) (q (q (q (q (w 0xda440187b10be3 0x1bc445f86a30c12 0x26e423c84770e2a 0x1a8c02387070f87) (w 0x17c43fe4707917e 0x246c38387770f4a 0x32f4664832d01d2 0x1a8c44d847708f2)) (q (w 0x1c544dc88ad0c12 0x1f421a8047117e 0x17c631280590b8e 0x66c0ce89ef0f11) (w 0x17c62e085f08e0f 0x235a42eca13063d 0x11d41d08967138e 0x1c544dc88ad1136))) (q (q (w 0xf640b58a80913f 0x1c5437888bf0d46 0x11dc23c8c1502d7 0x183435884c50992) (w 0x136c05f87ef0ff2 0x12ec65687fd0ffe 0x2f123f7c8030f16 0x156c3be48a99982)) (q (w 0xc422adc66113d2 0xc4621a88bf133a 0x34744b282231499 0x169c16b829c8cc3) (w 0x18962e08624853b 0x5aa188c31100f9 0x200c3ff80bf09b6 0x1afa0b5c7fd0f16)))) (q (q (q (w 0x10d435e88c79412 0x17dc1b180ee91a7 0x18646808a090f4a 0x2a0401383390f2a) (w 0x2fc66483d914fa 0x2ac55f8738920f 0x2d143be88c500ee 0x234c48387b10eb6)) (q (w 0x11e46648cbd02d6 0x182435186a908ee 0x22fc4dc88ad0df6 0xc445a782090c1a) (w 0x189403e843502c6 0x23da055c0590be2 0xa763c586bf053a 0xdb2188c0590621))) (q (q (w 0x18962ab853700f6 0x18941c0c38106d9 0xc442ab86258a6e 0x198c0b185f10156) (w 0x183438285b88157 0x2ae2e380aa8623 0x2aa2dcc1ef0579 0xa5c2f940ab8b82)) (q (w 0x294a2f8c2950536 0x1504421857f0a26 0xe840f584db0a5e 0x22b442286c90dae) (w 0x212c44f871513be 0x1e5c41f880b0826 0x10d442487f51086 0x177410c87ae91a7)))))) (q (q (q (q (q (w 0x169c16b87bb0ba6 0x183438286fb0902 0x241e45689b906f2 0x14141db867f18a5) (w 0x79c02d87af0e5a 0x15041ea852f03c2 0x9e42f885950b22 0x1b243cb883f1016)) (q (w 0x277c36b87150de2 0x141642484db0fea 0x22fc35180e91a85 0x1ebe61182ac8be3) (w 0x227c42285050be2 0x11d41bc89071096 0x1e5c40589b9115a 0x10d442487f51086))) (q (q (w 0x1f4469801b0f32 0x714125450582c6 0xa0c3d745f184da 0x1d3407a85f10026) (w 0x2d3c44f8209108a 0x1e5c40589071096 0x21243fa88431082 0x1414006807d086a)) (q (w 0x58c03e88d30036 0x1662e380590156 0x2aac6aa868b198d 0x22b44dc87bb0902) (w 0x2ae45f86a3086a 0x174c5c582ed1aa5 0x17b42f785a50a82 0x183437d843505a6)))) (q (q (q (w 0xa0e0f589df0dae 0x1623d7c3390a0d 0x88c68e40598b82 0x34585497f92ca) (w 0x2a5438c49c780ce 0x279e1b58b0a939b 0x2fea4f4ca4b0abe 0x1ec46434a138636)) (q (w 0x3552519c5a71046 0x164c1a088230f62 0x1bc44568a330ba6 0x95c37d8cc90e2a) (w 0x107251ec60d112a 0x28f441d8a4b97ae 0xb3c16882d304f2 0x28f645f86a300ce))) (q (q (w 0x199c35f841311ed 0x223c51e86bd032e 0x11bc2388cc907a2 0x26e430684750df6) (w 0x26cc1274a3d8036 0x34585806100ce 0x174c45385dc80cf 0x14c4145898c914f)) (q (w 0x169c2eb88790d7e 0x1c1436b8255114e 0x277c44a83a10df6 0xd5c4dc88ad0c1a) (w 0x2734169816308e2 0x26364ee8059130a 0x136c23a86d71311 0x21ec4dc89df0516))))) (q (q (q (q (w 0x263447b88751102 0x28f44e682d300ce 0xb3a033c059130a 0x26264c28719138e) (w 0x1afa4c6c00d13cd 0x1af40cb86670826 0x75c2c049b38d3a 0x14d415681d303b6)) (q (w 0x11d4237847101ae 0xa2c16885a70542 0x95c51988a68543 0xe8437d870504aa) (w 0x219c456860d112a 0xa8600d89b30542 0x1a8c23783d11495 0x20ec4dc88bf08ea))) (q (q (w 0x2624169898d0542 0x198c0b1806713d2 0x2252033c5c700b2 0x253416985df197e) (w 0x26243c98807105e 0x10ec21a84bb1a9e 0x6c2e3860d0e0a 0x2742150c06700b2)) (q (w 0x1c4c26d84751446 0x20cc41c894d106a 0x273416985c71a9e 0x1644c284bb0542) (w 0x31c2033c067086a 0x19c150855f03fe 0x1242033c0590cc6 0x19e03380590b8e)))) (q (q (q (w 0x2f54150c5e7192d 0xc7418a87208bcf 0x171c45683a107ea 0x104a390c163001a) (w 0x21ea419c95d033a 0x20ce4198d1f18e6 0x1ff443a8cbf1119 0x1ec405548398f4a)) (q (w 0x20e441988031102 0x1f420e82f90672 0x1a8c33488ad1372 0x332438a86f1117e) (w 0x23da055c60d0df6 0x2ac1f688339366 0x11c41e883570e42 0x11544dc847508de))) (q (q (w 0x2ae02c80670036 0xbe419c83271071 0x332423783d1083a 0x19a437d86a308ea) (w 0x183445f89b9115a 0x20ca390c01b00fa 0x11bc23883ed06d6 0x6c055872113ba)) (q (w 0x19c69f805900ce 0x181462e88948157 0x67c17f8c6f143e 0x11bc1a083d113a2) (w 0x1c1423a85d31992 0x18344dc88ad0df6 0x1ebc62f47218b4e 0x79c12581a9037a))))))) (q (q (q (q (q (q (w 0x17341ab853103c2 0xe8445384710bae 0x1c1436486d708ea 0x26e445682550df6) (w 0x1eec306871513be 0x208c3d8887905ae 0x1c84401887310ce 0x14b40f388e08f5f)) (q (w 0xde423883570a66 0x22b426d86d708ea 0x201443d89df1372 0x1ebc43a87b51102) (w 0x324c5d547af8ada 0x1afc68b80d707d2 0x11bc238875b06d6 0x26144dc88ad08ea))) (q (q (w 0x198c2c5872110d2 0x292c03e47218f5e 0xf441b588f707da 0x1a8c23a846f08e2) (w 0x1ebc39088bf1372 0x58c02c80670156 0x1d5a055c0671a7e 0x1c863aa875b0f9a)) (q (w 0x40e0748103171d 0x17541fa83f9090d 0x74c0eb8ca88f5f 0x3741f482ad10ba) (w 0x107417c83390f5e 0xe8422a85c700fa 0xf4423a890506f2 0x75e14d8ac483a7)))) (q (q (q (w 0xf44390810303a5 0x22b4664847508de 0x1bec02c89851372 0x1bc445f86a30c1a) (w 0x19844ef86d70e2a 0x19c0b180ab0cc6 0xdba081c0671a7e 0xfe43ca41d39236)) (q (w 0x3402383f50bee 0x1e943bb80eb06de 0x107c20e802705f2 0xce40e9832707a2) (w 0xf4420f841d01d2 0x3324237847100f6 0x1bec351847506f2 0x22fc44f89b9115a))) (q (q (w 0x171c03e84350c1a 0x1640b181030156 0xd5202cc5c100ce 0x23da021c5210086) (w 0x19e09c8799133a 0x171c033843518f9 0x19e02c813d00b2 0x210c42484131095)) (q (w 0x1bec3598cc91016 0x6c3838d3f0c1a 0x4840b1856d00ce 0x4f402c406780b2) (w 0xabc1d888f08157 0x2ae02c80ab0b8e 0x1414081c99d1271 0x94c0de800d0156))))) (q (q (q (q (w 0x164031806700ba 0x18e0558d3f0b8e 0x40a033c29d0f31 0x34c06c82ad037a) (w 0x164055806300ce 0x212c48387f480c7 0x202c3cb88431092 0x40c2e380628207)) (q (w 0x18e0558d3f0156 0x199c35e8197120d 0x4ec3c586bf11ee 0x34fc0a0813f0157) (w 0x18e02c80630282 0x23dc47383d911e5 0x48409c87990d7e 0xc42081c66312c2))) (q (q (w 0x20ac4a68807105e 0x353c21a84390876 0x15b425d85c70206 0x16403181630a4a) (w 0x162081c0590282 0x74e031866312c2 0x22041b483d91965 0x267423b8cbd10ea)) (q (w 0x212c48388f08537 0xa6c40588431092 0x33240988b8d02f6 0x1a8c35486f106f2) (w 0x26e445686fb0c12 0x1c1c30688bf0e2a 0x9fa14dc07d0242 0xa6c033427f841e)))) (q (q (q (w 0x171c02c810303a6 0x2aa033c1031a7e 0x19c69f866312c2 0x18e02c80630206) (w 0x1bc423b836306d1 0x1abc66786a30d52 0x22fc38a89b907b2 0x199c35e88e7026a)) (q (w 0x1e642e386bf0d3a 0x164090813d0da2 0x14dc18181a280cf 0x19c2ab896512c2) (w 0x18c331805902c6 0x2e6a033c0590272 0x19c21a8059027a 0xab2033c0590272))) (q (q (w 0x11d448181a50342 0x10d437489b901d2 0x5340a786af1736 0x16409080670296) (w 0x1af45048b9a80cf 0x16409987990d7e 0xf643d08d008157 0x21cc3e1877c8207)) (q (w 0x14141968cbd0206 0x544023812100fa 0x22fc35486a300b2 0x33244dc88ad06f2) (w 0x19c055860d0df6 0x2ae0338d3f0b8e 0x1fba0e9c0590262 0x1a8c304807d0ab6)))))) (q (q (q (q (q (w 0x34fc006801b117e 0x234c03381d30156 0x19c03e81630036 0x1df43a188c48537) (w 0x32f40b588a90206 0x1a8c304870708ee 0x22b41bc88bf0d52 0x183437d8cc91372)) (q (w 0x142420d89d08207 0x94c15181bd0b4a 0x5ec26d82e900ee 0x1dbc4228d0b0dd2) (w 0x17c408188431092 0x1b2414d8b4f0412 0x48445f87150c12 0x34fc067800d00c6))) (q (q (w 0x16405580d903a6 0x171c033807d02c6 0x155c4b086248157 0x18c33180590156) (w 0xa0c38440ab82c6 0x1b443c586bd03d6 0x17b417c852681b3 0xf4445983f9083a)) (q (w 0x364032846b0fa6 0x11d4090870700fa 0x22b41bc88bf0d46 0x183437d8cc91372) (w 0x1614561822681b3 0x17b4169889504aa 0x1f3c18a8407132a 0x241406c801b0f7e)))) (q (q (q (w 0x22b423a83a100f6 0x2ac0b180591372 0x1f3a06cc06700c6 0x36c4dc847500f6) (w 0x2ac0b1805901b2 0x19c69f85c700c6 0xc0c09d81a280cf 0x155c4b289610a6e)) (q (w 0x198c03180ab00ce 0x1662e0805902c6 0x251c031c1930e39 0x2a743bc406781f6) (w 0x2e4c5a28cae8157 0x1df206cc4bb086a 0x6443b787771412 0xa2c44780de81b7))) (q (q (w 0x5ae4a989d08207 0x32bc06dc43501b5 0x614033866e83a7 0x74c033c16f1506) (w 0x1e620e9c5c700b2 0x4d469f86bd118e 0x4d460a81310266 0x4f4582422783a6)) (q (w 0xa0c06d807c8507 0x1640e982270b8e 0x4dc03340db8b82 0x11d4389877e80cf) (w 0x26245c382d305ce 0x6442e3877d07ea 0x232c548806b19a2 0x74e0338d090976))))) (q (q (q (q (w 0x7c0df82f3047d 0x10d419384211836 0x6443af8769008e 0x17d43508651182a) (w 0x22e454881d30e2a 0x16406d80670036 0xc7c49f89e2808f 0x6443ba8ceb0686)) (q (w 0x37c3e382df07d2 0x171c08188a10e32 0x198c25d88cb0516 0x38407a800d002a) (w 0x2f8a081c0671a12 0x120c2a08a3b041a 0x1c4c2ee87790902 0x174c16b85170a92))) (q (q (w 0x1da42b689530efe 0x183438286fb0ebe 0x74e21a87670036 0x126433087cd0ef1) (w 0x74c60a42278efa 0x277c37886d7044e 0x40c0c8877d0e2a 0x22e40b18663008e)) (q (w 0x170402c80db00ce 0x4fc09d8a90808f 0x36c03380470207 0x136c567404780b2) (w 0x1df4499816a83a7 0x228406f83d10322 0x5445c855f0516 0x342454880e101ea)))) (q (q (q (w 0x6443ba416b8cc6 0x2e40208c3c844f 0x1ac04b894119a2 0xa0e137801100b6) (w 0x89c14185c102d5 0x19c68484bb1196 0x58c02c804701b6 0x177410a8c6c82d7)) (q (w 0xb5c59483d50e26 0x254c3bf85d30b26 0x1c1437d875f0ed2 0x305438a86f10c1a) (w 0x3d406f82791592 0x6443b3877d01c2 0x232c11382831522 0x58c0238d090976))) (q (q (w 0x36c03388b902d6 0x27e403e429b80b2 0x1a8414d83d107da 0x89c1418a910e2a) (w 0x342425d88cb1172 0x19c0b58163008e 0x3620b5c05901b6 0x36602c816b0b8e)) (q (w 0x3641f7828f01bd 0xa0c54880f501c2 0x232c684804702c6 0x36c03382270976) (w 0x36c033810300b2 0xf7467d404780b2 0x2d9c25a807c80b3 0x23a42e388ff0b82)))))))) (q (q (q (q (q (q (q (w 0x36628a8c9480cf 0x1b2a033c5c700cd 0x53c58540db8516 0x12342b54103801a) (w 0xc641c187d282d7 0x13d427b857e851f 0xa7615482d08537 0x289a188c25b0ae9)) (q (w 0x1d92196c9990712 0x270a1aac0670972 0x10944ff4369944a 0x42c52243b19332) (w 0x32821eec3550217 0xfa647e8443020e 0x30da1f6c9210dc5 0x3f45f543e987d2))) (q (q (w 0x104e19a818487df 0x356a25cc4b50fb5 0x12e20d6c1a7035a 0xfa61f4850580ce) (w 0x1d2a293c263125d 0x325439a44b5896a 0x156e64a87e88a93 0x150c298455f8e4a)) (q (w 0xd5407e811a8c4b 0x199e1f488fd0996 0x132c1aa84130855 0x268a209c3e911fa) (w 0x110c26844cb80ce 0x134447e466f91fa 0xf0c4c9843c8d67 0x1e1a383c3e911fa)))) (q (q (q (w 0x1c86033800b0022 0xda6268842506d1 0x248439087070fd1 0x1096265835500ce) (w 0x6e40d981b714f1 0x41a212c067084a 0x264c1a3841301fa 0x132c1f4835511fa)) (q (w 0x23f4490872106d2 0x16fc26583e906aa 0x34ac1ee83ec86d3 0xc5c18d83cf06aa) (w 0xfa4212856d06d2 0x208418f43178996 0xc5c282436990ca 0x1d4c1d886b2862f))) (q (q (w 0xc5c48188fd096a 0x61a083c1070996 0x41a18bc96112c6 0x55c33343b18cde) (w 0xec41aa80fd030a 0x155c5e14107820e 0x19c08384b886ab 0x1de2083c60d00cf)) (q (w 0x11821d8c76f0f46 0x214a1eec0670256 0x64c39a43e98322 0x104e0c8876e87db) (w 0x1eea212c3e90ef1 0x23b4516446180ce 0xfb61f68852896b 0x1cea031c0630e9d))))) (q (q (q (q (w 0x12e60338bcf18c6 0x20f2265c0671131 0x2e0442945058826 0xf1426a460d80ce) (w 0x199e64486d0878b 0x22aa337cb6b0ef5 0xeac42346b380ce 0x1c861ae89c88e0f)) (q (w 0x1d0e07080f70231 0x23ea3d0c557065d 0x19c44a44418882 0xa1c0fa878e8f5f) (w 0x1f0e1d689428f77 0x4ba3e6c1af1739 0x117c54e804900fe 0x1ac449186a50736))) (q (q (w 0x19c1ae83ad098e 0x4be03387c280ff 0x1a9616787bb0599 0x2af23ddc43918fd) (w 0x68c51747c383a2 0x205a3f7c13d0272 0x10e41f1480b91a2 0x20ce1368c5a87c7)) (q (w 0x1d0241cc139034d 0x4f441c485d9912 0x4be0c7812e9073 0x285a44ac1fd0345) (w 0x19c38a4899831a 0x19e633c86dc8e2b 0x227e3ef81910ec9 0x26ea450c1070d61)))) (q (q (q (w 0x2e0c3bc48a780ce 0x4be1ae812e9153 0x5f20bcc06702f1 0x19c20e417d80ce) (w 0x132603384c8883b 0x5ea262c0670989 0x19c0bf417b80ce 0x118e033846282ff)) (q (w 0x131a22fc06708bd 0x19c26144c780ce 0x108603384208987 0x107a211c0670845) (w 0x19c232441f80ce 0x22ae03388ce88cb 0xe721cdc0670735 0x19c1cc439d80ce))) (q (q (w 0xe7e033839e8733 0x24ea448c0671121 0x19c4dc48c780ce 0x1d860338760919f) (w 0x277a2fac0670be9 0x19c45f48d380ce 0x1c5e0338716917f 0x27ba011c0670045)) (q (w 0x19c14f48e980ce 0x1ba603386e8853f 0x6a1a6c0670699 0x19c456401b80ce) (w 0x23ce0338b28915b 0x22c247ec0671441 0x19c4e848b180ce 0x1ad603386b491ff)))))) (q (q (q (q (q (w 0x2d72483c06713ed 0x19c477492180ce 0x24be03389e491df 0x283a389c0670e25) (w 0x19c4bd493980ce 0x250603389c09277 0x2bea4a1c0671949 0x19c46a494d80ce)) (q (w 0x25ee0338cce91ab 0x275a384c0670e11 0x19c688498980ce 0x268e0338af4931b) (w 0x1c3a228c06708a1 0x19c45b470f80ce 0x26ce0338d42916f 0x2a2a4cdc0671335))) (q (q (w 0x19c02349b980ce 0x58e0338162808f 0x8124ddc0671919 0x19c660420580ce) (w 0x19e0338bba9383 0xa940d2802d04a5 0xb44c141a58516 0x271e127801a9307)) (q (w 0x7524e4c6a30841 0x20d24e8c24f005e 0x20aa4ebc35d1896 0x5f24eec8431632) (w 0x102c26a49df8106 0x278e049839c8817 0x131a036c56500d9 0x307a4f2c3a308f2)))) (q (q (q (w 0xeac26449e78282 0x13c0128aec93d3 0x5ec11f823d0182 0x27be315865102fa) (w 0x131a2b1c56315b1 0x22344414925924a 0x27bc17a49f783d6 0x4c435f49ef8ce6)) (q (w 0x27e66768bc1030a 0x1ce2450c8a10985 0x1df43ad819313f2 0x322435f49ff8322) (w 0x27fc507c0f301f2 0x64c3be875b0e72 0x10d445049ff8322 0x3e407986be9143))) (q (q (w 0x288e049817e9443 0x2da512c1610179 0x18ac2fa415b82b6 0xe6c4fe823c9467) (w 0x97639c825d18ca 0x1c124fec1471545 0x215a51ec5e1020e 0x16b2522c9ff0946)) (q (w 0x292e16b81070e0a 0x200c09a8b450fd5 0x1ec441188671496 0x6343be888108ea) (w 0x2c4443e8a45066e 0x215c4128869145a 0x27e2522c73913fe 0x21a464749f9941e))))) (q (q (q (q (w 0x283e4ff8857104a 0x45405e4a45948a 0x29ae0388a5382ca 0x6343be838b14b5) (w 0x21a44e58a0f0e72 0x215c52284d1104a 0x27fc42b84d313fe 0x97443c4a5b948a)) (q (w 0x1c5c32688eb1192 0xef41c4887d18ca 0x134c26883a11396 0x27fc42b882510d2) (w 0x96409a8803148a 0x4cc35f8b310fa2 0x6343be8a5b0262 0x9763ad8a0f0e72))) (q (q (w 0x135a4ffc1ff12e5 0xaa44fe4a0f9396 0x29162728b69123a 0x296e14580d305a1) (w 0x2a160a680d7134d 0x302c125870b04a5 0x3a385c1fd054a 0x25ce0fe897112e6)) (q (w 0x26464c8868f0735 0x2a02545c3d9114d 0xe841cc4a958d46 0x2af61ec84649547) (w 0x3e007800917ed 0x6a4e8c9d10495 0x1b6c2aa4ac384a6 0x168c27284e2958b)))) (q (q (q (w 0x87410a82bc89c7 0x2b7e24687be95b3 0x134224fc49f00f5 0xf145434aed8946) (w 0x2bd645d801a878b 0x2a1a57dc4751539 0x155c3e74a8791da 0x5400b4b018ac2)) (q (w 0xe841cd4b058022 0xf642114b0b899a 0x155c4618a6c9653 0x14dc1bf8bc296a7) (w 0x2d9e303871696bb 0xe02192c3250a05 0xb4c3d7406580ca 0x1c5c30388cc8703))) (q (q (w 0x280e0fb8a02919b 0xe6a5b5c6a30845 0x2be446949d793ae 0x33325c0c3d915f3) (w 0x11fc23e846506c6 0x1e8c1948321124e 0xc861ae870311a6 0xd8e27884eb11fd)) (q (w 0x2e0e0cd819f0a65 0x1c0c1b182f90641 0x234c36b8b8307b2 0xe5c211432186ba) (w 0x198a1b1c46502fe 0xd744c84b838a1e 0x181c57188349323 0x24a4313835706ba))))))) (q (q (q (q (q (q (w 0xebc03e818d02f6 0x24a647587168c4f 0x4d403e4ae38736 0x2e3c313876c971f) (w 0x6c5608121106e 0x17fc32281f3047a 0xbd405682d30436 0x20bc33986510c2e)) (q (w 0xebc2b682af0f26 0xd7441a835f00fa 0x6a430880688437 0x193c30a80ad043e) (w 0x150448f87c1176a 0x20bc10d86eb0aee 0xd5c03e83af0f26 0xd7441a835f06b2))) (q (q (w 0x1d2c09a88e480d3 0x1f4034818d0eda 0x2b61d78ae280d3 0x239a10dc2590f5d) (w 0x87e5e08c89122a 0x1db2308cc910ed9 0x20b40c8874b043e 0x2c840868744843f)) (q (w 0x20c44048c8f128e 0x267c38b461580fa 0x189e2508cda8c2f 0x184230ac6150c21) (w 0x87c03e8615026a 0x64c416421f80fa 0x612308c21f0e56 0x1db230ac0f9171e)))) (q (q (q (w 0x87c3958615031a 0x28b424546158e96 0x44c02a464f9622 0x1a4056405598ae) (w 0x154268848f1056 0x1f0412c864f106e 0x31840c288e700ee 0x1db463e8915159a)) (q (w 0x185403e818d0e96 0x202410f872b0c22 0x3fc08b40559062 0x11ec262403b8076) (w 0x2b6016811880d3 0x2f210fc51f0b09 0x5921e0c0710782 0x24c4f7461181c2))) (q (q (w 0x1bae21688ce8c2b 0x5ea180c0310601 0x1b6438b47938126 0x245608389ea8f83) (w 0x374149499f8a86 0x2b8e30a85f493d7 0x2e3e651870d11f5 0x273e17089cf0bd5)) (q (w 0x94428883470601 0xc0628f81c9043e 0x147e2c08c691685 0x185a011c6750045) (w 0x1ecc165461786ba 0x11ec3594675859a 0x147e2ae851e8f67 0x157617182df1659))))) (q (q (q (q (w 0x1f743f383d91885 0x7c0f38948972b 0x1ba40bd82bd0096 0x234c47a88bf0c12) (w 0xaf6494871a8097 0x1c6e1d483a50d01 0xc9c4a4c9c9117d 0x61458487449393)) (q (w 0x2ed635188be973b 0x2eee26d8acf0fb9 0x1c4a5dec26308c1 0x24445ce4bc585ae) (w 0x2a5c59887449223 0x2a5c0c249119222 0x2f265848184973b 0x24ba51ec2d71479))) (q (q (w 0xf0c4c9492f8b4e 0x247e2ab891e979f 0x2f5617a825f0bfd 0x14225f6c6a70839) (w 0x33ca5f8c4df037e 0x2fde17181c505be 0x27325fdc2a705a1 0x2bf45fb81cd1042)) (q (w 0x6341c04bf7839a 0x9543bd8737139a 0x92c48e809700ba 0x145fb882104a6) (w 0x1bc4655491d83fa 0xb0438a8a7b139b 0x246613c89190496 0x273661389cd0e29)))) (q (q (q (w 0xd5c3bd818d1431 0x14fc03b80a10242 0x273445d81ff1582 0x1eba50cc66310e2) (w 0x94c050877b031a 0x1cdc50c82d30582 0x6bc48c825504d6 0x14e44e6491984f2)) (q (w 0x7d412582290456 0x171c41b891919e6 0x2fdc2e085c50cc6 0xa2c360828104f2) (w 0x8ae5fb82ad123a 0x94c4c1805d0d81 0x73457e49198456 0x8ac52d82d11232))) (q (q (w 0x1dec0c688909233 0x25c12a809f0e6e 0x94c12581a500ee 0x20841698919054a) (w 0xb2a04bc22b01d2 0x25e11580970552 0x1d6442a8c8f0e6d 0x9543d78191031a)) (q (w 0x219441082ab04a2 0x7f462a82d30ef6 0x6961158821012e 0x1b0407ac0f50eb1) (w 0x8ac0fe81a5005a 0x3fc3ac41a5812e 0xaa416680d30d82 0x25c0d2822b03fa)))))) (q (q (q (q (q (w 0x6963e08532812f 0x2002115ca810fb9 0x18d23e0c8470256 0x80c3c1491986fa) (w 0x16ec237478393fa 0x166e2cd8599059a 0x267a2ddc5a70b21 0x96c11d491d85ae)) (q (w 0xcc619885108477 0xf92288c26d15a9 0xf96210842307f6 0x269a1fdc2191231) (w 0x223e006814d111e 0x77665a81dd11ad 0x34624c1c4a309a5 0x2fcc2bc49cd85ce))) (q (q (w 0x111c2248a6493fb 0x28761738a1c9433 0x20f252dc203166d 0xe7a209c4130946) (w 0xd5c51a4a658126 0x2bf6134878e946b 0x2cde14085f10496 0x1d3a5a0cb410ef5)) (q (w 0x24d44284bf79a12 0x233c5e3841e926b 0x2ca25e3c7150d42 0x2d9c2bc4bfd864e) (w 0x2c4e589884496cf 0x164e2c983d91092 0x213a60dcb8d0ee1 0x2c7c42a4227844e)))) (q (q (q (w 0x309446948d991b2 0x24ce3be87771266 0xe72519ca331189 0x20c3924b1f875e) (w 0x297e52f8b2c983f 0x30862e38c590bd9 0x30c2611c3d10839 0x9b41804c25858a)) (q (w 0x25ae0da896a8603 0x2df2460c8c116ad 0x2df25abc31f127e 0x13124ccc48d1332) (w 0xc9c6114b7d886a 0x284084818a9847 0x72c1564c278296 0xcb44f041cb81fe))) (q (q (w 0xcb62688a8d081a 0x1b9a206c25b1a05 0x7ec59146e785ce 0x125624a807a83f7) (w 0x2a12147c38d051d 0x3406d49e1801a 0x2a164c28bb681b7 0x29b24cac29b1329)) (q (w 0x22943e3490f921e 0x3e0dd800e8f8f 0x10a452c4ed1481 0x51c4b94043862a) (w 0x16617e805892e7 0x27da3c1c00d0f05 0x53c4de49f7842a 0x10e1e38042937b))))) (q (q (q (q (w 0xa0a1e3c09f12e5 0x4bc03f4283827e 0x4be2cd85a280ff 0x138e27183070b45) (w 0x2baa2cdc2571149 0xf9c4cc42d985b2 0x22961ab8aa28b47 0x159c2e085c7051d)) (q (w 0x100c53789c2851f 0x240c4828a11077a 0x23544964567951a 0x26664eb89dc92e7) (w 0x1dec3bb8b3b1259 0x15f45ae49c38eda 0x275e22b876e8afb 0x1cb44238d471085))) (q (q (w 0x24a46a349dd9056 0x29b649489989483 0x1cba551cd390e2d 0x164c4954aeb84b2) (w 0x27fa2c9caf90dde 0x75c3c7492b92c6 0x24ae4958b689647 0x15fa2b5c56b1785)) (q (w 0x15645ae858319c6 0x15c0b64559962a 0x4ac621405782a2 0x1c00680a296bb) (w 0x2e665cc884a985b 0x63e0c783ad0d65 0x1e4a2acc55906a9 0x1c7a3c9c8bf0c12)))) (q (q (q (w 0x2eaa617c77b04c6 0x10fc3a140f781ee 0x30de049877a8e87 0x59a5c4c5b31711) (w 0x9b457e405780ae 0x30f6193841c95fb 0x2c362388b0d08e5 0x312e20e83270fc9)) (q (w 0x314e3f480af0fc9 0x31ba442c8850f5d 0x315e26284c9074e 0x3166133826b1679) (w 0x1c4a62dc141176d 0x1dd46474c5d88ea 0xe451f4c618ed6 0x26b44cb4a3f8136))) (q (q (w 0x28b24cbc4a315da 0x34da3bac7750ed6 0xd741cd4c638a2a 0x31b62a1857298d3) (w 0x1824638ca170e49 0x7ac3844c73917e 0x31fe26e88fe98fb 0x1cb2643c18d0e49)) (q (w 0x33643ee4c8d831a 0x21f464a87389923 0xe242b983689927 0x2ca21b4c5410742) (w 0x15ce3b7877d1676 0x21e2594c26d1201 0x2e0630b88351702 0x15da628cc510fd1))))))))) (q (q (q (q (q (q (q (q (w 0x25a42684c9784b6 0x283625181b5141a 0x211441586211085 0x2a2c52c8af89943) (w 0x17045064a5987b2 0xc1c181853e941b 0xdec2964ca583fe 0x136c3fe4cab86e6)) (q (w 0x2d8c3f34cad8ffe 0x32be21a88ac96c7 0x9d2659ca2d09a5 0x2a6265bccb503ba) (w 0x29841aa4cbd91a2 0x6343bd43558aae 0x321c3b24a618e6e 0x1ca4398864e990f))) (q (q (w 0x32fe0c687318e3a 0x17e2660cbd904a1 0x27ba627c137189e 0x462040c2590102) (w 0x24145914cc78806 0x16441ec8b0e9997 0x300c4174b0f8b2a 0x13c4275883f10ce)) (q (w 0x1cb422b873a9807 0x33364eb877e88af 0x234a667cc8d0edd 0x351443c45938b26) (w 0x224a668c8731102 0x96c5b382051172 0x1dec0c8885499a7 0x2042fa4cd399a6)))) (q (q (q (w 0x33662e082948103 0x1cc117838d02d1 0x8be2048cc680e7 0x14c21c6ccd90559) (w 0x6c413b4cc78722 0x96c46688ac84ef 0x233c2e784a899b3 0x85e2e8821699b7)) (q (w 0x159a671cd490a71 0x7f45574567891a 0x1cd21e3cbb1078e 0x16ac63f4aaf84c6) (w 0xd7430082fb0d86 0x1a3c58d45ab86be 0x67c56787a88d1f 0x321435a4b1b8336))) (q (q (w 0x2e822b8c56f0ae2 0x2dcc4cb840f00de 0x39e25184d301ce 0x305a207c4cf1539) (w 0x133e0ff8ce31852 0x122a35acb330d7d 0x330a245cb111326 0x102c269499785da)) (q (w 0x21f436a87388817 0x21a412a825b04b2 0x193a36ac7d1104a 0x2dce3ad882510d2) (w 0x21a45c78d411925 0x2e8643e875b104a 0x200c6b486150ef9 0x2dcc5d08881111a))))) (q (q (q (q (w 0x208c3d887eb0daa 0x17d43ad87d110ce 0x41c33487170c0e 0x314232461584ba) (w 0x96c57146d58dd2 0x1f4443388230f62 0x49436a4ae384ba 0xd4236ac8bf0d52)) (q (w 0x2cac01d81df01ca 0xbc05e8cdd00de 0x2ec3ad86150072 0x1d6c07081150d7e) (w 0x19fc1fc831e822b 0x45408b8aab0082 0x10fc3f58a5300d6 0x3a4412886914d6))) (q (q (w 0x208c4f78255163a 0x48443387b10bea 0x18243e8809302f6 0xe9c1d183a10eb6) (w 0x215c2628475115a 0x185412e88bf0d6e 0x1bc0218b2a822b 0x2ec05e831f0062)) (q (w 0x209443480390782 0x2cac2b2838e8063 0x184020803f063e 0x1afc03580b9017a) (w 0x38407280e30062 0xe8423a81150236 0x209443488ad098a 0x1adc571887d10ae)))) (q (q (q (w 0x27bc12a8b1d01d2 0x219c3d885f51046 0x185412e87d10126 0x1b2021c75b117e) (w 0xc7c595807302be 0x17c0308041007e 0x1afc03580b9017a 0x3940718b850062)) (q (w 0x46c412886901c2 0x21f43ad8043085a 0x95458e80e915c6 0x1ec42fa882313de) (w 0x24c0bd812110ce 0x22fc304825d0fa2 0x11d4492839a8063 0x10e239846f06ae))) (q (q (w 0x219c41187b10101 0xc439c825d0fa2 0x32dc2b18a4c8063 0x1ce12e87ae80db) (w 0x1ec4302843b0d01 0x185442b88671046 0x45657288028173 0xffc23c80b905aa)) (q (w 0x1cc16986b3115a 0x215c3e8882504b2 0xc43be861504ba 0x27e43ad40738742) (w 0x1ce405cc0310efa 0x34ac35a407380e6 0xc43be875b1782 0x10c07e83f482bf)))))) (q (q (q (q (q (w 0xdc09b8b33030a 0x185412e885718ca 0xe84018877d0eb6 0x1f44039884902be) (w 0xb4c16b8114806f 0xc6018877d104a 0x1f4405c821b0e71 0xc6018804384ba)) (q (w 0xb4c01889791101 0x255a021c4750086 0x9744568073886a 0x345c30a8857022b) (w 0x57e30a885702be 0x215c68b8c6518d1 0x1a4c05c88490c2a 0x21e40af87d1117e))) (q (q (w 0x1b940218c9682bf 0x21f41dc81070d66 0x2e439c815f00da 0x97401b80311102) (w 0xc63e8861510ae 0x1faa01bc4351375 0xdec45e40438b8a 0x209443483c680db)) (q (w 0x95444840b98062 0x1c2c4ff8d4b00ee 0x2b0454c87cb05a6 0x7f400680e910d2) (w 0xb445d415f8062 0x34c54c40338066 0xcc41286bf15d2 0x57c3be421b8062)))) (q (q (q (w 0xcc4128869078e 0x22ea019c21b0062 0xcc02e89611706 0xce12e80310436) (w 0x484074825d0dd1 0x1df20afc1470efa 0x24dc5d7873913be 0xa943f5421b8062)) (q (w 0xd441c082c886a3 0x1df4463807704a6 0x182410d82550172 0xc40fe80e9117e) (w 0x22d205cc25d02be 0x2e435f80d3104a 0xe84607894482bf 0x185c349854118d2))) (q (q (w 0x34c57f8879117e 0xcc4f0884903c2 0x91403b80b90d7e 0x231c3be815f0062) (w 0x86e074825d00ee 0x1eba122c0d3030d 0x22042a1854b04ca 0x23c553865505ce)) (q (w 0x1ec4463898902f2 0xb4c01882311046 0x9120bcc8bf0c12 0x185c0bc877d0436) (w 0x3a412e89e11092 0x57c0f0803310f2 0x1afc06980311762 0x1d6a019c8250172))))) (q (q (q (q (w 0x1faa05cc0051442 0x1ebc16982cd0552 0x4840188b7504aa 0x2e43be80e90dd2) (w 0x2dda019c25d0066 0xa844b340b98a1e 0x5e616b870882bf 0x243a10dc7a116a5)) (q (w 0x11641cc4245865e 0xf6c075836284cb 0xb3c63588788543 0x30640a083571582) (w 0x233c42484750bb2 0x22344018073133a 0x41c33480311102 0x1ebc16987170db2))) (q (q (w 0x8745c042a984ba 0x9e460588491256 0x17b415684910b4a 0x11c0e685c709ca) (w 0x83410887eb0b8a 0x21a443387b105ba 0x9743d782d30062 0xcc15482af0baa)) (q (w 0xce12e88cf08ea 0xab40d881b51645 0x1c07f81cd071a 0xb262e28046841b) (w 0xcc3f5875b041a 0xc443488cf08ea 0xce03982a904ba 0x91c017804713a1)))) (q (q (q (w 0x93c0f08cc680e7 0x1434439850700e6 0x1c5c36c803103b6 0x161428985830a82) (w 0x1c5436483ab10fa 0x21ca039c1150742 0xe44283820d8086 0x1cc12581e10a62)) (q (w 0x150438b86d90062 0x144c65a88790b06 0x1b241d5887d0b0a 0x95408a83a10e2a) (w 0x26c68b40738066 0x83427d87eb008e 0xc403981bd04a2 0x1ce0198255022a))) (q (q (w 0xc404d82c90fd5 0x19fc21c88ce841b 0xedc1d981a918be 0x73c023424784be) (w 0x9443f581cf839a 0x1ce40188255041a 0xcc0398881048e 0x208c433825d022a)) (q (w 0x2e412540338f62 0x2e60e8866480e7 0x1ce0fb826900e5 0x28b208ac69f07c9) (w 0xcc42b882510d2 0x10c5f98c6c841b 0x128c4d642478742 0xb764e5875a8553))))))) (q (q (q (q (q (q (w 0xcc42b882510d2 0x1df4547875a865f 0x1a4c58c80770106 0xe840218873117e) (w 0xf2439c87eb12ae 0x2c621a8c03310ae 0x1a4c36489fd12e6 0x41c45f87150dca)) (q (w 0x255c193835110fa 0xd4602188730742 0x14546498b8f0eb5 0xcc42b882510d2) (w 0x1b942b6804310e6 0x15844ca4363820e 0x128c266438f8626 0xece1a8803310ae))) (q (q (w 0x10c1a8838f065d 0xd461b1887d0766 0xd8e01984d310ad 0xd8c19783130419) (w 0x11842678802841b 0x1ce4123826310f2 0xcbc08383bf0dca 0x215c12e803110fa)) (q (w 0x220402186630066 0xb72123c20d06a2 0x21a41068247077a 0x8360198857104a) (w 0x91e0198b7310ad 0x118440184cf19a1 0x2204331825d0062 0x21f408386e506a2)))) (q (q (q (w 0x23f216ec043048e 0x133c43c8bf313da 0x198c01988570062 0x10c10683511102) (w 0x1342021c24710fa 0x1df44628849091e 0x7841278077013a 0x1ce40218803132e)) (q (w 0xb7412a826304c2 0x215c12e803110ce 0x22fc304820d0066 0x91c43e85f50c16) (w 0xce3478b1e8063 0x2712021c12b02fd 0x12641e8847106ae 0x2382106c1211592))) (q (q (w 0x2f344a682190ade 0x6941bb8717115e 0x169c4cf424789b6 0x9762e38744849f) (w 0x2d6a16ec45b0735 0xbcc2bc432f9252 0xd8e26d872086a3 0x155c1a589af089d)) (q (w 0xece2de8030871f 0x10cc2608b610731 0x1a4c19389c90846 0x1e521dbc8bf0d46) (w 0x130a1dec47708f2 0x2fc45b0426584ca 0x18ec5f3839f06ba 0xe9c1d184bf0f2a))))) (q (q (q (q (w 0x1aa435b88af04ca 0xf4c1ec88bf0e2e 0xf641d94265864e 0xf1e2b4885c877f) (w 0x342403187451a5a 0x22b43b843e58e9e 0x108c1ec874c889f 0x2a1c220843c8923)) (q (w 0x13062b38a868883 0x11ba261c4f919ad 0x16fc3ed44c5891a 0x123448144f98062) (w 0x14361188a5c8a0f 0x17a2021c0930085 0x20c6a345318b2e 0x7bc1b085328a97))) (q (q (w 0x1e8c2eb88fe83df 0xd7438b86d90a5a 0x14641d483508ac7 0x159e3ba8ca28acb) (w 0x159608386e50ac9 0x159e3b58b110acd 0x18d22cbc18d0e65 0x63439e45bd8432)) (q (w 0x324463945bf8e3a 0x18565fa88768bb3 0xf6432ac5a711fd 0x4a41af84648ccb) (w 0xa8609282a08d1f 0x1a7e40089fb0ff9 0x1daa35ac26917f1 0xfac01846bf8126)))) (q (q (q (w 0xa562c4829487d7 0xc22e0c5c10061 0xa240184287850e 0x16ce2d980308513) (w 0xc2270c4e10061 0x1624273470b91a2 0x16762ce803089cf 0xa4a2cfc59f0061)) (q (w 0x16c401842938b12 0xfc62c483f08b63 0xc21fac58907e9 0x16242e445a18b42) (w 0x16662cc80308b93 0xc2146c28d0061 0x162445942918522 0x198e2c486628e43))) (q (q (w 0x295a39cc58912d1 0x282c018475b8b12 0x1df644380308eeb 0x1f4a3d8c5890f7d) (w 0x162450347bf8b12 0x1f4e2c48a268fa3 0xc203dc58900f5 0x162457747eb946e)) (q (w 0xfde2c483f69007 0xc219ac5890669 0x162420848239566 0x20962c48a4c8823) (w 0x21b2424c5891821 0x162459f48578b12 0x219e2c48a7a90bb 0x2e5a434c5891935)))))) (q (q (q (q (q (w 0x1624699486d8b12 0x1f1e2c487c690e7 0x198243cc5891379 0x162424a46618b12) (w 0x40e2c48102892b 0xc2352c6a50061 0x162424f480b9016 0x21f64d58030893f)) (q (w 0x2b7a3d3c5890f4d 0x138c01848818b12 0x221e2c48ae089c7 0x1f2a3c1c5890f05) (w 0x162419647cb8b12 0x22462c48a18865b 0xc2459c5891265 0x16244b5412f825e))) (q (q (w 0x22f62c48b0c916b 0x15ca468cb890061 0x16242c945738b12 0x23f62c48c028b27) (w 0x3492487ccbd0061 0x16244f549258b12 0x24ae54480308b13 0x3252018c5310061)) (q (w 0x225416745319126 0x34c40d248239046 0x24ce0f085c312b2 0x24424a2c5c70f0d) (w 0x4cc48d494d8b8e 0x17b42b08bbe9237 0x31ea4abc1b90bde 0x14ba4b4c71709b6)))) (q (q (q (w 0x1c5c36c86171872 0x25ce21a883c92d7 0x1fd24bcc6510be9 0x185c3f349898c2e) (w 0x2b4c0a88168932f 0x267e28a8bcc82a3 0x1f7a4d5c3b51451 0x2e724d7c7e91376)) (q (w 0xcd44ac49bd9612 0x23c0bf43358856 0x271621f87448857 0x1ec2229c31308a5) (w 0x149a4f5c7cf0806 0x127c3e987e90a82 0x272c5c788fb0e4a 0x1b943ec87e30892))) (q (q (w 0x100c3df48fb820e 0x28400d49f988d6 0x322c2dc84dc93fb 0x146a2dcc63b0bee) (w 0x16e436685ff0a9e 0x93a2dcc2d70bba 0x18dc26e851b05b6 0x9f432c867d0d06)) (q (w 0x257447f84fd0b72 0x1e143f0841b067a 0x1c5437887050fae 0x1bec2e985f50c16) (w 0x3b421685a7020e 0x24743ea441b81d6 0x193c5c387e70fd2 0x8ac20e87d107a2))))) (q (q (q (q (w 0x13f63ed87d90fc6 0x1a042428a1f0e25 0x106c53e841f07aa 0x28b41b884fd067a) (w 0x110c22489cb0fb6 0x1f8c3eb87850fc2 0x1a8c3b284bb0fb2 0x41c37d85d3117e)) (q (w 0xcf63a2842d0b4e 0xe843498c690fb9 0x22fc43487e7183e 0x1d144488b8f1306) (w 0x1f8c3b2833d0fda 0x11f4185433d8fb2 0x3bc2d5861d08be 0x2a044ae80270186))) (q (q (w 0x1e143f083d914fa 0x110c3ed816f0fae 0x1aa435189cb06e2 0x241c38a86f1117e) (w 0x1fb42d385d30a32 0x10b408386fb11f6 0x1f6419e864f0fd2 0x3441fa441b8fc6)) (q (w 0x1f7409b846d02ca 0x32cc1bf838b0836 0x11244e58447145a 0xcf43ec87e30886) (w 0xc7c1c580cc81a3 0x3460688744819b 0x34d219ecbb514f9 0x1ebc2e987e904aa)))) (q (q (q (w 0x1fb42d3824f0322 0x5a437d82d305ce 0xe0c1c281070fce 0x125c3e2837f06ce) (w 0x1f643f1843f088a 0x50406887df085a 0xd4c08b41698e8a 0x100c1fa844b01c2)) (q (w 0x2f1c23a80e9170e 0x3443ef842d119e 0x1f7c0c887db0282 0x5a60b4874501a2) (w 0x4a40bd804d1579 0x233c19c83bd0bee 0xcf407580ed115a 0x13645f86a90c12))) (q (q (w 0x22fc351822b0322 0x1f5c3c287e10fb6 0x1d9406887df085a 0x6443ef43678fba) (w 0x27a43f4438381a2 0x233c3f6847500f6 0x22fc35b8383133a 0x1f643f18367087e)) (q (w 0x1d9406887df085a 0x1d940b487450fba 0x34437587de80f7 0x3443ef819108ea) (w 0x3444d741698eca 0x31e43404367885a 0x1f721c1c3b51356 0xae4095858d041a)))))))) (q (q (q (q (q (q (q (w 0x1d8c0f382d50e12 0xe0c3f489670fce 0x16942d485a70fda 0x1f5c3c287e10ba6) (w 0x1bc437d86690faa 0x1b642fa860b0e2a 0x1bf446783790e2e 0x64408386b1085a)) (q (w 0xae606887df0eca 0x13ec47f88d716c5 0x31bc28d83fd0fda 0x18cc30286cf0d02) (w 0x10b43eb87850fc2 0x41c37d80d10fbe 0x9542c243858ada 0xd9c1c282d505ea))) (q (q (w 0xae428983410b9a 0x1bf446783a106f2 0x41c33486b10322 0x1d9406887df085a) (w 0x1ee0b4807b0faa 0x239215cc6b10991 0xe1c20a8347066a 0x3f607e87e30fb2)) (q (w 0x1f7a19ac20515b5 0x1e1a1a3c4a30326 0xd9e676860f01c2 0x28e41b38c891611) (w 0x183a1b3c7d90fc6 0xd9c67480f902ae 0xd9e3f187d91472 0x56e674809902b5)))) (q (q (q (w 0x60c05b806b1611 0x60c04a8bc88307 0xd9c1c3815b152e 0x1f8c3ec8a390082) (w 0x128c1a38725113e 0x2e3c44f415b8e8a 0x1e1a1a3c7d90fc6 0x25404c8a970c22)) (q (w 0x2a5a058c1870162 0x2c605883679782 0x1ac0a98b09022d 0x2c605880b70306) (w 0x2c404a80991379 0xbac66f8a788163 0x2c401c803f152e 0x1d140ad83470163))) (q (q (w 0x1fa413183348307 0x2bb432783a101a2 0x64c3ef874509a6 0x1c940ad87d90fc6) (w 0x318c56d415b8306 0xbae3be87e48307 0xcd644f8367030d 0xd1e3ec87e3191e)) (q (w 0xd9e04a80990f0d 0x34c44f86271395 0x1f643f18b090f0e 0xd1c08b802d023e) (w 0x5940b4895881a7 0x254035805d0222 0x45c01680d3001a 0x227a069c347023e))))) (q (q (q (q (w 0xd9c3ec87e3191e 0x34e1a380d301c2 0x396072815d1939 0x227c1b38a971225) (w 0x1f8c64780d30072 0x1f6464740d38fb2 0x2cc50741698fc6 0x2ce0208a2d00e2)) (q (w 0x34e0b480d30669 0xbaa0b4c1830fb5 0x25045b387e70a2a 0x16dc1d082630712) (w 0x1fa406889cb088e 0x1f7c32784d109a6 0x1fb43ec87e30326 0x60e069872502b6))) (q (q (w 0x112446e834f023d 0x1f8c0c987df145a 0x60c06987250fb2 0x110c1d081688307) (w 0x134426987e901a2 0x64c12c87df0c9e 0x1f643f1818502ae 0x2cc43dc80851612)) (q (w 0x3843c380d30e4a 0x1b9429341578306 0x18429e81070a82 0x1f744c887e700be) (w 0x13543f4848f0742 0x9643ef864f09a2 0x1fb43ec87e30326 0x34c392808502b6)))) (q (q (q (w 0x6140898bdb0f72 0x55c09981870306 0x55e5208ada8227 0x34e0698113190d) (w 0x1c44e580e50231 0x1f643f18cb280e3 0x44e5bd801a81cb 0x2eda0adc4b509a1)) (q (w 0x34c3a24169826e 0x1f64647874481a7 0x29fc3c341838fc6 0x2143dc8b3117b6) (w 0x31c2d542eb80ee 0xca41ec8a8b12ba 0xe6c1ce8a4102ae 0x1bc407e87db05d6))) (q (q (w 0x22fc38a87450d26 0x179419b87dd0fd2 0x28b4247849d0742 0x134426a87ed08ea) (w 0x1f5c3c287e115da 0x60c39287d90fc6 0x1f943be892081fb 0x22fc520869302af)) (q (w 0xe2417581690fba 0x1fa43ed83a106fe 0x1124327844301ca 0x3f406887451396) (w 0x60c39287d90fc6 0x3f6520815681cb 0x41c28a86e50ab5 0x60c39241578fd2)))))) (q (q (q (q (q (w 0x1f8c0ad87e502ae 0x1d120abc0d10fb2 0x1f640adc7e30c9e 0x137453b859485d7) (w 0x9c22e8aa70d86 0x31a41cd80c10252 0x277c50b8b1f1466 0x1f5c3c28725183e)) (q (w 0x22fc349860901a6 0x1c941d787150de2 0x1f7417587e90306 0x55c27d80e50eca) (w 0x123c06884cc82af 0x293c1cd42eb82ae 0x34c3928c1f142e 0x182424780e50eca))) (q (q (w 0x55c45f81830d26 0x2eda0abc2eb0742 0x1f8c52385d90242 0x60c39280d30fb2) (w 0x17ba175c0e50eca 0xb9c4c183358712 0x16dc1c480fc868f 0x193c26987e90742)) (q (w 0x110c3ed84470e4a 0x1c5c4758765183e 0x1f6462d87dd1396 0x3940ab82eb0fc6) (w 0x193a07ec18309a2 0x1faa1a7c7e30fb2 0x1f94490839b06ae 0x1f6c38b8aa311d6)))) (q (q (q (w 0x1fa460f8959075e 0x3f425184a1069e 0x60c39280e50eca 0x1f8c3ec8c5b0fba) (w 0x3963a2815705d6 0x3f60d781f513a1 0x2c0088a911021 0x10b4074833c8307)) (q (w 0x3dc5dc8bab00aa 0x3de17480411256 0xd3e1d887a307d1 0x138a1b3c0150e85) (w 0xd3c1e883d90512 0x11d407b85570bc6 0xd9c02a84990826 0x541138a390082))) (q (q (w 0x3de2538bf71196 0x1be138806f0179 0x1bc00982731951 0x28e45c2804101ee) (w 0x54465822717ee 0x2ee462040f7894a 0x9c6020806f04e6 0x1ac08c802d0f39)) (q (w 0x9c459280bb02ba 0x2e140c88bf70082 0x3dc0c1831f1196 0x138a08cc4a5094e) (w 0x4ac2d987f7050e 0x1a8c354860d095e 0x24fc1398c41117e 0xd2c22283f300aa))))) (q (q (q (q (w 0x1bc0c88119085a 0x60c18f8b850082 0x11d44658bf70826 0x129c24c84a501ee) (w 0x1bdc2d7851a8233 0x99431c867f0d9e 0x1bec1d183d907a6 0x41c45086930762)) (q (w 0x1754137801b117e 0x1d7c3b487730ada 0x232c19b876f0ee2 0x111402a834b085a) (w 0x126423a893f17ee 0x12943b584a7063e 0x2b405342658232 0x2ec0ae806b16de))) (q (q (w 0x2ee41a1406b817a 0x2e14020826500d6 0xc7c07b88cb17ee 0x129425381190ed6) (w 0x128c1f2406b844e 0x2f62e380d2815b 0x299a07bc6d30a35 0x120444d85d30682)) (q (w 0x233c38a88ad06f2 0x1f5c3f084fb0b4e 0x3443ef842d01a6 0xf5420088fe8233) (w 0x9961a0832482bb 0x1b4c28d8cd5049d 0x169c2e983410cfe 0x1f5c3c287e10902)))) (q (q (q (w 0xde406887df085a 0x125408c87ec84e3 0x1f7c06989bb0fd2 0x3da08cc42d01a2) (w 0x1f5c3f08c5f0b4e 0x4642e189ea81ef 0x34c46784750fba 0x46606887df085a)) (q (w 0xe9c53780f70fd9 0x1c5445681191136 0x13ec2168455119e 0x1f7c3f187d901a6) (w 0x1ce208cc56d01a2 0x2a4c50e85ed03ae 0xa2623a80d10fbe 0x79c13d812d057d))) (q (q (w 0x19fc30c81a901de 0x9c19c87e7077a 0x1fa419e8a8114de 0x1d1421f83830fb6) (w 0x1f643eb87850fc2 0x11e423b88ad0fc6 0x234c47a87150d42 0x1f540b781070cd2)) (q (w 0x233c4ce87ed0512 0x34c21680d10fbe 0x134115412d8fba 0x8ac4e287da8457) (w 0x1c54350812d0eca 0x1e143f0842d0fba 0x1f8c3ec80d30fae 0x11ba096c0d10fbe))))))) (q (q (q (w 0x4643f2822b9846 0x10fc3ed89bb0fd2 0x233c23a87e30fb2 0x34c21680d10fbe) (w 0x1ec09b87150d42 0x34f44a24119825a 0x17e40c28c4f084e 0x4dc08c844d1302)) (q (w 0x10b4467847500f6 0x4b406887df01a6 0x129c058807a8233 0x2adc08c80d108a6) (w 0x1f7c069842d115a 0x9c203dc7ed01a2 0xc2c34d834509b6 0x22b444d85d30682))) (q (q (w 0x1bc43eb83710fc2 0x169c46784810e2a 0x34c21687df133a 0x34408c8a71082a) (w 0x13742c58bca8163 0xd1426c80b10fce 0x317c18586c30d36 0x226c37885d30682)) (q (w 0x1c5445687dd0902 0x169c20a899d119e 0x1f5c3f0842d14e2 0xdc406887df01a6) (w 0x3dc07b0232 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,8412526041763293757582),(9,1026919682631073939),(11,657604719695413264),(13,1425454),(14,45195780318025012126042923592916803598),(17,117580358841978371581755464),(24,9335115480016474161266),(25,4169432573505733533710),(27,62128917241888),(29,824251650810216583),(33,10551947470166701629462),(35,126456119214177),(37,17780452848009836216964170560007520274),(38,156546506101198067882503672122308911431711),(42,14362001441),(43,66498963705999737104793746),(44,2332724718724998253256490438705158),(45,1085463728873414795),(49,123155504037921),(50,121510666264731),(51,1288055334098952214),(52,12987070831177367224352),(53,9335137991967364071457),(54,37480722275698114616983586),(55,1085481871016599688),(56,564568667149512562060475605128),(57,1085496718316134573),(61,14564114547),(62,14362820694),(63,2170458015767001554963035999961105),(64,30225580672271335360290833),(75,1080966727188471920),(82,648596970684858415),(85,104580717184511244448808986),(86,139103053217825),(87,1657386792527913008),(89,68917073626649482337820809),(92,8671010148973494280327),(94,1761313),(102,4624934147330646503405674533437592),(105,1490977),(108,202317723656209),(109,76473192009125538680750227),(114,1843382),(115,626470204061682467768628641937),(122,1080964526017503344),(123,62477407509958681201685172551951253576),(126,8486344547104082747565),(128,7932973744041330139274),(129,8080637785668265795699),(131,413),(133,118208171483271),(134,824246153117778006),(137,96768432128015),(138,1010262439420710375717817466898),(151,68312389427989571186147442),(162,120408805466259),(168,66498963705999737104728202),(171,15100985459),(173,132506252230838),(174,517967839459205205),(175,5132053817309495511269981197672624),(177,1080990366688133217),(180,1026944424797028511),(181,72544293947000115701579948),(188,68723436503066),(189,1288047087694594062),(190,1288047087694561294),(191,1288046537603203086),(192,716157013214765191),(193,1008913529519095841),(199,53332488216593),(203,80273610948643),(208,873790146729820294),(209,873792345753075846),(210,58830449360938),(211,124804368777350),(212,222108060057634),(213,873791246241448070),(214,76171182131329593450250374),(221,107214464712872),(224,161631296610310),(225,161635054706694),(229,824256599686324359),(231,100617059360865),(233,13355960682153648021546),(234,1035927981128999046),(235,139102986346675),(238,1139543212648169641),(247,1630361895557357579),(248,10994520702001000833034),(249,10994736881380184383498),(252,282280555275775397087943393303),(253,1085496717980688557),(256,1058470171944280203),(258,62129319837744),(259,1053937981860438154),(260,1053944578930204810),(261,1053944579064422538),(262,7505387898412198954681877622382619),(265,1657386792527913007),(267,517290344743221007295900143432810837327906),(269,9335137998015148032176),(271,1085494517749383337),(275,125909115060257),(277,103371275130816214342500439),(278,203417369329699),(279,959382729375531144),(285,1360149213027319846),(290,9335137998562622144688),(291,2515303550009019421659707774124066),(294,792729752825872427),(295,563013182924087356),(302,1761432),(306,13208332681419567013961),(315,131953543487632),(318,168229171781650),(319,4206308036809350012946),(321,72846193333463555261997195),(323,102816485367922),(326,102816619585650),(327,8855504637149830373548),(328,102816350888050),(329,819754100241612915),(330,837768498751094899),(333,16175112400),(334,842273747041992855),(335,846853145309220565352855535686),(336,104584702257691367991140371),(340,16980385993),(348,1855536378696826912),(350,481941791085092944),(356,12282019937),(364,14020088509751536082989),(366,12322843926036473929742),(373,15101018294),(381,247615514018863101733507317766),(384,8892371099301103132841),(389,14794739153262386675778),(392,1657386792527921199),(395,129207784169611),(400,4612203991214515216415),(406,626471714997582543624598995059),(407,58829979648070),(408,8560329705973458714759),(409,126458200129735),(410,1139531666031222972),(414,517963990832963606),(417,8892141388778314014750),(418,916177787583101432530488442964),(419,1139534415548489915),(422,183624683593798),(424,1657386792259289121),(426,9335137998015014084826),(433,109412398879118454434881627),(434,12175328519691929477130),(436,111230030909170938604486760),(438,119860459298954),(439,128656552321162),(448,12683968544),(454,6863013053118949802130),(455,9335137998014410047640),(460,183623811153990),(461,183623811153934),(462,183623811121166),(463,183623408467982),(472,8634058098082430205982),(473,1892466),(475,2089335806503787954629580826001414),(478,117269494288334069109948482),(479,126999700627539),(480,1085480221950484616),(482,9335079445721628819601),(483,824246153184944262),(494,12765561280206010277919),(495,111829881547431942942285874),(496,12470404365078758055954),(497,2312442312143882537840047045541906),(498,15033630753),(501,120410953375858),(502,1053965467771551777),(503,968370137823649937),(504,981902380739747955),(506,963886882650996851),(507,1103511663695790195),(509,4132561623150680743970),(517,1085491219214647472),(518,8855491099951259574315),(519,104580385368306145383096346),(520,1139539910891774067),(526,1540279456911474758),(527,1540279456911474710),(528,1540279456911376406),(529,1540278906820018198),(530,1053965468711075873),(532,100615985488010),(533,1288046537603203079),(542,8892357587952868188354),(544,9335137994166656229570),(551,8264852962146884255774),(552,2515301075337719083077889469988896),(555,916151799441246122774821748752),(559,1558296054712647754),(560,68723436552224),(561,1558296054712582170),(562,1558295504352788506),(563,544759813427198308464242081834),(578,247617025508246573941046968386),(579,307039356319764441765379637314),(580,8412728727937257513105),(581,8892357587952800907417),(584,103371201042077302919839766),(586,1139543211574403187),(591,1139543211977056371),(596,563013731606028348),(597,193520556802121),(598,28723388447),(600,409860003831472145),(601,851282596436500615),(603,12618090908207934595091),(604,100954603745421208274419759),(608,9335137994166656262338),(609,134702188298408),(610,1139534415481421978),(611,1585320401323032608),(612,1585320401054597152),(613,563003285909766176),(615,9298240006267967332527),(622,194620672491619),(623,194621209395299),(624,129208120270962),(626,1859767),(627,15705333875),(636,12214747222),(642,1008926173902356513),(643,139103322202307),(646,8670987639222432776239),(648,1085494515534741673),(653,113652309221987349571502152),(655,623994626214584608231733461167),(657,76171219020333934464827560),(659,202317723697169),(664,13577839589317411602449),(676,13577857559735456055400),(677,12322934004626560901137),(680,13429734148749316948012),(681,307042076882487431396084695084),(682,13429788193594314162220),(684,76473450479740095230066868),(686,8412566580757278351528),(687,1657456616482668648),(689,4612203991214985011282),(690,7583899681),(691,72846193360475807177383966),(692,12282224787),(693,76171182131347190468673708),(696,2535588436701749242423976902541344),(697,846820508149319997314792931350),(702,8892389113699881328817),(708,950359589014364275),(713,70730646931578211273465906),(715,1035907085977788447),(716,16443400306),(717,33853797224871843596722210),(718,15235440754),(719,15235178610),(720,14161436786),(721,5132046385739881909824718265483458),(725,1393953121746632990587090987503092396695109638),(726,7707625168553300273467448931876898),(728,139104664330354),(733,1666400589322141746),(734,4132561623149539893282),(735,86871620321313),(736,1499250),(740,126458199982195),(749,517249969260297448407461202620828797698114),(755,76473450416684750496833712),(760,1085468127255675049),(762,432),(763,14351864145614343323654),(764,14698143886),(765,14499438098204019736582),(766,14647012050793696149510),(767,213311967035426),(768,14942159955973048975366),(769,15089733908562725388294),(770,224856839127074),(771,3481969),(772,3514655),(773,3547451),(774,8634085085595334041626),(778,1080992568865276009),(779,59380809293866),(780,3186967),(783,8633913992795529773222),(784,13208386732862775025751),(785,436897544447148049),(786,13356005721448724906026),(788,963869287847886934),(789,3547423),(792,3350817),(793,216060746104866),(794,4132561623149539852322),(796,14499591248083033849922),(798,8854941604723439501356),(799,3186983),(801,109415904228889360551731242),(802,3186987),(803,163425616307353245215308726278),(804,3350827),(805,2213825487468602064910),(806,3481903),(807,1085492869622939801),(808,3547439),(809,33853612518726032263757840),(810,68727195058258),(811,3186995),(813,3350835),(814,1657386792527913021),(815,1053941280395296874),(816,76473450479738993033724019),(817,15436898419),(818,563013181917323351),(819,8633792379110902775914),(823,8855491084563197567006),(825,3547457),(826,8633923006042299809964),(827,2028448957264014187361744988487686),(828,2990435),(829,14647165200672710262850),(830,3285347),(831,14942313105852063088706),(832,15052993570294320398402),(834,12619077197077225750535),(835,3318091),(837,3318099),(839,1558295504352436235),(840,50032745693198),(841,3514703),(844,3187027),(846,80273610948709),(847,108207716328594867174817850),(848,3449175),(849,3514711),(850,68915708536074926610923634),(851,2028466291749516060052333485178886),(852,3514715),(853,500916249433730844048614312445708524388418),(854,1630361895557636173),(855,711649014735487006),(857,53332488618016),(858,1085496714558021798),(859,3514721),(860,986403780672577675),(862,1035908187906162790),(863,107212987293711),(864,1080944184179867760),(867,14698143894),(868,3449191),(869,76473192009122789901680778),(872,1053922586415644778),(874,409868250168680467),(875,3416427),(876,3481963),(881,125903880405126),(883,139102919286962),(884,17594266632214),(886,3383667),(887,3416435),(888,3449203),(892,15705358563),(895,14942313108601580388418),(896,111229477380744087111344231),(897,3357699279667662995487),(899,1080983763846643793),(900,32989308600346),(901,7158178972145177116786),(902,123708548259985),(903,563012082741289048),(904,94018915745931),(905,68727195009084),(906,420),(907,424),(908,58639839069354975732777094),(909,15053052125886106181698),(912,1103499570611110003),(913,15906463915),(920,132506251821072),(924,134704738500723),(928,83572682735750),(941,1139540462862499955),(944,563013732679909480),(954,1139540462795399282),(960,76171182131347189529133243),(961,71031291804385585078034547),(963,100065357152390),(965,837749804301860922),(967,1026919683100868776),(968,15101198429),(969,25840670990362),(970,14315123807345938333762),(972,981864992377716826),(974,1008886590141939808),(976,1139543212648112304),(977,58830046847058),(979,70730241085215083955568755),(981,129207382007947),(983,4026925088),(984,70730278001254219290083443),(985,563003285842821152),(987,1135006073687965820),(989,2312442312143882537840047045541915),(990,1657393389933232205),(991,8117553798412569755763),(992,8855419042361449373723),(993,1040428282691068039),(994,1026941125121343642),(995,8670987648570161209459),(996,16617195862012337758510131421869432850),(997,6899902032168378056819),(998,9298244509318174343337),(999,1053963273782313164),(1000,8670983144970533838963),(1001,1139540462862540915),(1015,7158178970498392875142),(1017,1008923976758140986),(1025,6899902034917157068915),(1029,579414578187675272741955616882),(1035,8633918497494601515146),(1041,58639839069350577686233202),(1042,1139543209493766259),(1049,1085463728806281351),(1052,124807120380038),(1060,1135039055345377392),(1067,9297969755651815940211),(1070,1139540460714754163),(1075,76473413581726354863652979),(1076,76472970819353232557678707),(1078,626470203729600521703305379955),(1081,626470505739608931382236455027),(1084,8080637777418975797363),(1086,842273747041992818),(1088,626468390340871114055342456947),(1089,13429788191944845393964),(1090,1080959577744703520),(1091,1103481976277581939),(1092,196819561537603),(1093,196819561537571),(1094,1441220604195110944),(1095,1053962721878720659),(1096,626468692683033505400716730483),(1097,1035951067181686880),(1098,7158178969948368552070),(1099,10551947470165694996502),(1100,157232243359761),(1101,3449209),(1102,8264979067335235330075),(1105,1693417239149863000),(1106,183632469254214),(1107,50583642456090),(1108,1053962170175938590),(1109,15200626076826246447136),(1110,53332220182560),(1111,3481959),(1112,517972787932479526),(1113,70730646661362233630933022),(1114,9334894774494520754291),(1115,62129386676241),(1116,1035914782559707169),(1117,1058448728514674830),(1118,8080637785666051260531),(1119,428),(1120,596756016009261034817843495081),(1121,15839617219),(1122,10551947470165694996494),(1123,17594266599438),(1124,11142315338119512449038),(1125,123155906691105),(1126,62128380313648),(1127,53332488683552),(1128,139102986346610),(1129,416),(1130,3288653839),(1131,1139543212648366288),(1132,131956428898385),(1133,1139543212648317130),(1135,139100771729562),(1136,4575296993366718644258),(1137,113652751979875015265550420),(1139,963850593868234838),(1140,32438948806682),(1141,3481935),(1142,132506252411081),(1143,2951812344557387202574),(1144,85221144477754),(1145,68723436568618),(1146,3416379),(1147,1134987379708313724),(1148,837756952268292154),(1150,1666451723256750181),(1151,63779392733266),(1152,9335137998015349260457),(1153,14765744323),(1154,16980418780),(1155,63779258556504),(1156,9335079443522806939842),(1157,123159665098841),(1158,3416445),(1159,581890458266250536891381235826),(1160,12215247007),(1162,68727262249020),(1163,842260551895662682),(1164,4132561623150680703010),(1165,96217938968715),(1167,9335137998013403193519),(1168,12323478983612450865166),(1169,3383631),(1170,1103484175300837491),(1171,3416411),(1172,335),(1174,1612350795918393382),(1175,68727195140188),(1176,8633787858466026315806),(1177,64986072248360947698982986),(1178,8634112177563386011744),(1179,842269899086766219),(1180,32989308665882),(1181,481918149437308975),(1182,125909115543766),(1185,563012079788089376),(1186,118207299010694),(1187,87421510361227),(1188,48384350666774),(1189,32342455320769489149247494),(1190,14429839519),(1191,11142315338119445266446),(1192,15034146912),(1193,1134993975368638494),(1194,1035907085978312785),(1195,76473450412170705508991157),(1196,1761394),(1197,100616455241779),(1198,1666400589322010674),(1199,8633913992245169733770),(1200,129207784136843),(1201,129207784038539),(1202,1139543212648317098),(1203,1139544862318485724),(1204,517973337956999210),(1205,8486484121854327742506),(1206,990912328639144083),(1207,139104060407989),(1208,842269349196808334),(1209,1008926169338945623),(1210,8633913992245169840270),(1211,1058442130840871051),(1212,303),(1213,436899196801646618),(1214,1085497268072161425),(1215,76473450479738993235148974),(1216,14429708435),(1217,16980386000),(1218,14698438810),(1219,1085497267132694729),(1220,8043618145048864440362),(1221,1612416766616289350),(1222,12987192454206232166432),(1223,131951059410991),(1225,8412728729038447247554),(1226,1085497268005109960),(1227,1053942375611326506),(1228,100953940049995807582715918),(1229,1504255606821888014),(1230,563003285842886688),(1231,13208386732862775025702),(1232,1914056233065988110),(1233,62126433886240),(1234,846779546028318867),(1235,1053962723422060682),(1236,123709421101208),(1238,15101296841),(1239,1080987068085764128),(1240,1139544861244612796),(1241,103371644061172647422779414),(1242,8634062613231090950282),(1243,10671538191),(1244,106394770266968808303108128),(1245,62128917250080),(1247,563003285842837578),(1248,409860003831472150),(1249,108207716328610264363876382),(1251,96768432914478),(1252,56630755123222),(1253,8412728726838417309849),(1254,139100771664031),(1255,1139540460647653546),(1257,1585329197751697440),(1258,716157013214765195),(1259,916141521358084541188770512926),(1260,1657386792527921249),(1261,193520556646432),(1262,827016490278295077665666449422),(1264,1053962721878532243),(1265,1504246260704862239),(1266,1585320401255899168),(1267,8412701688746569187496),(1268,1585329197751664672),(1270,15101263953),(1271,8782530966338077492384473463119886),(1272,1026919682631098536),(1273,1657439569421631592),(1274,15100256345),(1275,7383589410300383433029353218596896),(1276,8117553800061971415155),(1277,1612350795918622790),(1278,87420772081710),(1279,1058448728514699406),(1280,10671472663),(1281,1058442131310518414),(1282,1013427577862815896),(1284,517970588104065111),(1286,139103321907373),(1288,8892357587952868163778),(1289,76171219020333936411238600),(1290,12322934004627232448586),(1293,9335151511563212128465),(1295,1842040973782655010),(1297,1288055334031802390),(1298,8154397733217776050312),(1301,100066161713167),(1302,1026944424931295426),(1303,7158129430352400441490),(1304,129207784521837),(1305,409860003831472142),(1306,120402764980251),(1308,1139536064882999490),(1309,277331515939597768003812868140),(1310,68726725247035),(1311,6494042138998576652423),(1312,508963388580306958),(1313,1080987619922960528),(1314,8670951602178875580575),(1316,10670497807),(1317,309519165665512367493443182626),(1320,981863890114265169),(1322,1139543212648267957),(1324,56826413126651923451830359),(1325,1058449279075737739),(1326,8670987639222433071242),(1327,579424854020289055635369484460),(1328,1080950781652107297),(1329,7383693401798483610300883088785451),(1330,1504242962169978911),(1332,1711436585595797564),(1334,8634112174271494750222),(1335,76473450479740094625972418),(1337,13355960682703672369243),(1338,8117553796212002873523),(1339,19949416075656205592248326),(1340,100067639132328),(1344,12618090910408166268998),(1345,100615985512595),(1346,125359426855066),(1347,9335137994166656237762),(1349,517964540790104090),(1350,139103322202320),(1351,100615985504398),(1352,5829828728713110102049),(1353,6973711533054597242971),(1354,15827824379233628250182),(1356,1058448728716075162),(1357,824254950418817166),(1358,1558304301117038618),(1359,7626495531045867648397989466619938),(1360,13577366650331427610672),(1362,1747451634289860642),(1364,13429788193594314203180),(1365,1819509228327788578),(1366,986403780672577695),(1367,1053921485226065969),(1368,102816485294234),(1370,1666400589322141778),(1372,120409141239978),(1373,1049465718582927530),(1374,12765664862997775466522),(1375,1085463728873414798),(1376,1058449279075868826),(1377,93469629595694),(1378,14315231909132372639788),(1379,120960977551507),(1380,139102919475354),(1381,1085463728604979342),(1382,12550660238),(1383,1630361895557619754),(1384,1058470171877130378),(1386,1040428282691272873),(1387,103366643761299),(1388,1414190210337841178),(1390,76472970792326687394119834),(1394,106665245892767),(1395,1085497268004839597),(1397,1008885487811043375),(1398,16980386008),(1400,7158124910807975280774),(1401,255045873673460613462607675402),(1402,1058448727910498350),(1403,129204025663563),(1404,63779392602162),(1405,1558366974286454810),(1406,8892357563211104788655),(1407,96217939001489),(1408,9335137999114123043026),(1409,11806479189566281744401),(1410,107212048482320),(1411,139102919409823),(1413,12323438472114914017294),(1415,111834936455214295537082418),(1417,916146359274931756155043266610),(1418,129207784546474),(1419,86871082655759),(1420,1504258906229702670),(1421,199027308847139),(1422,25840670990358),(1424,12550660246),(1426,67707520536664406315245599),(1427,1504264404458881038),(1428,9335137998015349252265),(1430,8412526042313250930856),(1431,96217938968711),(1432,96217938993287),(1433,120407194804371),(1434,711653962940539014),(1435,596756014607177867081553363110),(1436,7158183480145401471146),(1437,1035914781552861214),(1438,810742502202261534),(1440,111230030553349177599197214),(1441,9298244509318241452204),(1442,100615985512601),(1443,986399381686542483),(1444,8670996655217579475082),(1445,7969898747490334834823),(1446,6862977020473640075402),(1447,1139543212312354989),(1448,1139539913509036205),(1450,139102919286954),(1451,596756016009297068013580206256),(1452,1139543212648366256),(1454,12765628834200420835359),(1455,788217355763310608),(1456,247615514129579596624601300998),(1457,1053968768856645731),(1458,9335151511563211866284),(1459,62129386946608),(1460,8670987648018593210506),(1461,1932092074401251350),(1462,792729753027223687),(1463,6457072074813548388382),(1464,788223404620783751),(1468,168229171781655),(1470,1585320401323089952),(1471,1139544862318485692),(1474,8892357580805304238225),(1475,120960977617083),(1477,13355929156955920621615),(1478,9298140884736309698590),(1479,9335079445720152088721),(1480,76171219020333935337275560),(1481,123159664853081),(1482,104580717454776701725368346),(1484,1135035763588563019),(1485,824239005419749462),(1487,96768768655499),(1489,963857188186169374),(1490,824245599737683998),(1491,12322888959833321889823),(1492,8892344068353730928655),(1494,842273747377578131),(1497,131953609941073),(1498,343),(1501,109415830275258438956933162),(1502,563012079787966481),(1504,87421443252359),(1505,1062978719844090060),(1506,68727195009083),(1510,13208386729564038815782),(1511,72846193360510446223368386),(1512,130305752514731),(1513,224308023345251),(1514,117277610869219154427379729),(1515,1135033558256771143),(1516,72846488521905530851418279),(1517,11745353867),(1518,131953677172822),(1519,123157584019542),(1520,130872086713497819736834095),(1521,8707921672960638042284),(1522,215507366371334),(1524,58639654547857848767987850),(1525,96217938968721),(1526,465522895143708307142464802077541291606022),(1527,100615917846558),(1531,123155906756641),(1533,842273747042099354),(1534,12618090917005437362198),(1535,8486326528306989719699),(1536,139104395952301),(1538,1139540463198101692),(1539,8412728729038313152706),(1540,124806650757288),(1541,8412557571359201657000),(1542,1026919682631073959),(1545,8634089657373004750986),(1546,12483747926),(1549,9298167939323516395550),(1550,1058466323049701515),(1551,100065222057999),(1552,76472675635408810423017624),(1553,1540347077950373975),(1554,66195846811884692344004763),(1555,8080516178032161185927),(1557,3689556004516642701318),(1558,86871284777103),(1559,1080950781651591198),(1560,66195846802871445708161179),(1561,1612345298024849446),(1562,1139513522210095258),(1563,1080950779504091151),(1565,1008926170479853643),(1566,1540287703315832914),(1567,1053944579600277547),(1568,1008905284121591904),(1569,1558304301049856026),(1570,810742502202146832),(1571,1035926881885814886),(1572,981891933634019483),(1573,12618608874393092939858),(1574,1008893184392421391),(1575,14698143879),(1576,11806997171144266997792),(1577,13577884628616850800688),(1578,7158160953350030549130),(1579,1010265462141132823407404531744),(1580,6641625099887354978334),(1581,1026944424797028539),(1582,121504424419388),(1583,122408351372412926619615298),(1584,1013396787845799966),(1585,4169428079254102736910),(1587,626470506366937860168910078097),(1588,1504261105521393678),(1592,10552357344461029892122),(1593,819734299166367770),(1594,113652235435006656753975369),(1595,846779546430816403),(1598,481918149437284378),(1600,10671562899),(1601,747746615026334872448526532642),(1604,10671497355),(1605,117570471193471488694116358),(1606,981863889644036127),(1607,1026944423118971025),(1608,981886985562218523),(1610,202317723664401),(1611,1657386792527724591),(1612,11806735941475158581280),(1615,1139543212648267893),(1616,886435798775263908915116384346),(1617,8412728728487013326993),(1618,129205704024239),(1619,76473450479738995181224081),(1621,1630361895557537869),(1622,8634112156672665083962),(1623,53332153073696),(1624,122406174417886809864421391),(1626,1139543212648169648),(1628,132506252443793),(1629,15100223569),(1631,1085491214918361119),(1632,72846488521905530851418254),(1634,12987070839973862924320),(1636,25233760344),(1637,1139531664017686696),(1638,916151799441309173169604935710),(1639,981871589849776161),(1641,72544035688044840194793505),(1644,508960089575907360),(1645,4612122918174885117984),(1646,99516071198856),(1647,1139531664151756953),(1648,1765458334472880134),(1655,13355924648408021164079),(1657,1080962878159519856),(1659,9298244509318241558704),(1660,9298212975316300472413),(1666,708177872841491411418101317646),(1667,8670956114573656211590),(1669,981883686357368922),(1670,1080990361923018823),(1674,131956764057681),(1678,76473450479738993033724076),(1679,9298212957725321977899),(1680,1058470170803527819),(1683,1080950778497736734),(1684,111230030877649032968880176),(1685,120407194738827),(1686,100615985438855),(1693,8855450582957910327440),(1702,7158178974346951868550),(1703,1135030265761988697),(1704,9298212923639857995875),(1707,1080987070233444441),(1710,12322934004627232448526),(1712,6457076578413041164321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577041 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c0508d610f39 0x34606989ae8163 0x244208cc40507e1 0xd74368412d8b8a) (w 0x4b400d4271957a 0x137433c8550825b 0x2f0c15e88608513 0x210427b831b09e6)) (q (w 0xc962468904857f 0x29644ae82b30ff5 0x123c42083d91516 0x1c4c38a82d30de2) (w 0x6dc0d987b710ae 0x29e21a0c4750372 0x6e40d981b70b82 0x1f8a1a0c3410697))) (q (q (w 0xd9e418834f8b8e 0x10dc10b43418682 0x241c48686070862 0x311c31488d30e2e) (w 0x17042e285c710ae 0x204c3cf84e90fc6 0x6e40db81b30f6e 0x1efc1ab839886e3)) (q (w 0x1c5c15f832711d6 0x6e42e085c5188e 0xd0418e81b70366 0x13dc27a857f0742) (w 0x1f8c20a837110ca 0xc764a6801a857f 0xd9a15fc2bf06cd 0x241423a87a307b2)))) (q (q (q (w 0x218415f83251082 0x13dc18d84f31786 0xafe1a582bf064a 0x213a18dc54312d1) (w 0xe8414d82bf1a2a 0x213c65783668537 0x46a14dc29b057e 0x2f0437180e101e6)) (q (w 0x64c3a98c451912 0x6cc0dc893d044e 0xa6c15f884f036e 0x123c5c341b3869e) (w 0x6e621685d2836f 0x240a113c27911e5 0x141c5c7429b891e 0x2a443ce42bf8366))) (q (q (w 0xd065b588be864b 0x242218fc1b3063d 0x6cc4e5434b8366 0x4e0d98012869f) (w 0x29ba004c1b30011 0x6cc21e43678366 0xdfe0d98a1086e3 0x1e3a1c1c1b31471)) (q (w 0x6cc56e43858366 0xe260d98b48870f 0x302a1c5c1b31659 0x6cc5ec43e98366) (w 0xfce0d9886887e3 0x328a200c1b318cd 0x6cc64744058366 0x106e0d989f08827))))) (q (q (q (q (w 0xa0a213c1b30f89 0x6cc35242838366 0x10fe0d98992887b 0x28b2224c1b3180d) (w 0x6cc5c2444b8366 0x3e0d9800e889b 0x2a1a1e2c1b30789 0x6cc4f344538366)) (q (w 0x12760d9855c88f3 0x2a12252c1b30c9d 0x6cc5c744a78366 0x12d60d98bce895f) (w 0x297a271c1b31181 0x6cc60644e98366 0x13d60d98b3689e7 0x2242196c1b30659))) (q (q (w 0x6cc2d144f78366 0x14660d98c5a89fb 0x156229ec1b315f9 0x6cc10d45518366) (w 0x15660d98cc08437 0x39a245c1b30915 0x6cc0af40e78366 0x11060d9844082bf)) (q (w 0x2d5a244c1b30911 0x6cc2b3455b8366 0x13060d984c08abb 0x2ca066c1b30199) (w 0x6cc03840b38366 0x5a60d9816880e3 0xc64189844b06fd 0xbfc32a41b3861e)))) (q (q (q (w 0x24a41cf437f85fa 0x15fe2e087d68acf 0xbf417c8bb50839 0x162e2e387d68b0b) (w 0x10d42c58585100d 0x1616407858b100e 0x207c20e8441100d 0x209c44489fb0b96)) (q (w 0x1c541bf86a30d92 0xbdc17c88bf11fe 0x15fc2c282fd05fe 0xbde3eb85c51032) (w 0xd1c26984a5079d 0xbe625189ad095e 0x5ea17ec5e30999 0x31da17fc0890252))) (q (q (w 0x11342c1434785be 0x110644c873286ff 0x135a2bfc0971001 0x95c3024585891e) (w 0xe6c49182b88b17 0x25c4558800e8573 0x17ba2c6c1ff13fe 0x540c145a388d2)) (q (w 0x16ce6178b408b5f 0x16de10c825b11c1 0x16e6083866918a1 0x8fc0cc87e113dd) (w 0x1c5c32685f50126 0x128418f45d985ee 0xfe43ef870d080a 0x1c6c1d5855f080b)))))) (q (q (q (q (q (w 0x1f9430282050a2a 0x66410887d90fc2 0x1934303823f047a 0x1d1412d85b90e2e) (w 0x101433f44a185ee 0x6a41d283ab0752 0x314c3f2821d040a 0x181c3ec87850fc2)) (q (w 0xbdc3a2825b0e2e 0x16e425080850e4a 0x24404585f6880b 0x10143f444a185ee) (w 0x145e28b8c74880b 0x19da1aac35514a9 0x117c2328049069a 0x10dc21882fb0d22))) (q (q (w 0x1e92024c2f707b2 0x67e0cc819f1866 0x12f41de833b065d 0x116c4cd433b85ee) (w 0x63e45f8693031e 0x278a1aac3550aa1 0x17043f4445f9252 0x25241ca88ac897b)) (q (w 0x157e2e387e88aa3 0x21da2dcc9791191 0x4ec25345e589b6 0x1c605980708277) (w 0x1fa4059c5c502c5 0x4ee003813b10aa 0xe64307c4591879 0x343445f86930d46)))) (q (q (q (w 0x32043ac439990e2 0x104c25887368c23 0x18443bd80150eb2 0x12c6400813b108e) (w 0x1c406f811902c9 0x20439b875901c2 0x1eb400a841501ea 0xa2c04b801b10c6)) (q (w 0x12f409d84b10272 0x2f7417b86110ef6 0x298400a841280e3 0x1fa430880710eb2) (w 0xd745318ace80e3 0x3d617b894a81bf 0x17f208cc2f70dfd 0xbdc001416585ee))) (q (q (w 0x12c617b86008007 0x1aaa25ec2f70c05 0xbdc24345fd85ee 0x180617b867a890f) (w 0x19fa185c2f70615 0xbdc3ca460385ee 0x18a617b86808c4f 0x17da31bc2f70c71)) (q (w 0xbdc2fd45f785ee 0x16b617b85ac8bf7 0x191a242c2f70909 0xbdc579463985ee) (w 0x191e17b8a3a8c77 0x317a327c2f7153d 0xbdc658465985ee 0x19e617b8c8a8cef))))) (q (q (q (q (w 0x176a2a9c2f70aa5 0xbdc22845db85ee 0x1fe17b807e88a3 0x292a33dc2f713dd) (w 0xbdc025467f85ee 0x1a0617b871a8097 0x202341c2f718ad 0xbdc10b408185ee)) (q (w 0x16ae17b85aa842f 0x29da2b8c2f70ae1 0xbdc1de46a585ee 0x13617b804c877b) (w 0xfca17bc5070981 0x141c27e43f38a0e 0xbd415a823c8983 0x19cc328817b056b))) (q (q (w 0x13f645f85f50c12 0x1c92355ccbf1195 0x21fa366c7af04c6 0xfac23746d39376) (w 0x1b8e2fb862687d7 0x1bae3bf819110b1 0x2b3c29682150c71 0x257c00d46f786ba)) (q (w 0x964042823c8dfb 0x63e0c788988dff 0x20ea386c67b0be9 0x231a38dc3ad195e) (w 0xb6c2ff45518aa2 0x15cc3b647378f5e 0x1d0e04d8aca8ae7 0x1d4e00284e516d1)))) (q (q (q (w 0x1d8e15684a31995 0x275c3fe854b0afd 0x17d43158d0511e6 0x1bc422b88bf0d26) (w 0x33742df454b8e2a 0xab413c854b0aff 0xac03b80090ec6 0x171c03e80a10136)) (q (w 0x141c481f703c2 0x1d4c01681cd0b8a 0x1d8e0d8838c8a97 0x1c01681cd0a96) (w 0x89c156454b8ea6 0x18ac68284a50e8e 0x1d8c004857f0bea 0x7840fb854b06aa))) (q (q (w 0x1c00286630712 0xac03b81cd0016 0x1d4c2e280a10136 0xfd2050c5c1005a) (w 0x123c0b642279486 0xe340da829900ea 0x1f1c00284b3055a 0x171c2e280a10cc6)) (q (w 0x26c2e0802d039a 0x256c15d416d800e 0x73427a82ac8577 0x123453a886c8967) (w 0x198c2e384cf044e 0x12cc13b85c5055a 0x5b40ff85c10496 0x1c016809b0142))))))) (q (q (q (q (q (q (w 0x23cc3ae40a1839a 0xa5c24489b10e8e 0xab42e08279124a 0x9dc12981e10016) (w 0x94400388bb071a 0x26a20b6c1cd0142 0xc4c19980350072 0x2d341c682770ad6)) (q (w 0x17141288007000a 0x28445d85c709ca 0x1cf2113c16d039a 0x34a41ec874707ba) (w 0x41c45f86e50d52 0x332c2f584750a82 0xa5c03e8227095e 0xab42e385c1124a))) (q (q (w 0x2fac0d882550016 0x145a6838d04ee 0x5b42e28251000e 0x5b60e680a11176) (w 0x28141a983490069 0x198c2be822789aa 0x17042e382510b8a 0x12940e680a102da)) (q (w 0x265214bc16d0016 0x13344fc8535130e 0xd424580448627 0x2c18983c30666) (w 0x17143a181b104a6 0x1c1c682970b8e 0x17040e680a11176 0xa645a5403582da)))) (q (q (q (w 0x734005834f055a 0xd425a843f044e 0x17042e382970fa2 0x2c003838d02da) (w 0xd60e680a11176 0x1d32022c42d1365 0x1c24090812b094e 0x1cf43a3875d05ae)) (q (w 0x3fc084825303c2 0x73405088bb006a 0x3c1748c2082db 0x2b45768a9b135a) (w 0xacc23342278b7e 0x1ba42d28bd10e9a 0x1cf42f685ef1382 0x128c3d782d30e8e))) (q (q (w 0x145a6822703c2 0x3a408480ff02da 0x94c1288255006a 0x17040e680a11176) (w 0x21542098758806b 0x1dec4108a610322 0x5b62fb85fe8143 0x1d9a113c1910ef5)) (q (w 0x5e447b42538322 0x82e52e820a82f3 0x1f6214bc5c300f9 0xace0d182998b8a) (w 0x25a2189c4751515 0x28045fe4247848e 0x282465d845e8667 0x6da1a4c3270f32))))) (q (q (q (q (w 0xd245cd434f860a 0xeea1a4c6af069e 0x96c1a7c6370d2a 0xe7437f823d06e6) (w 0x193421884370d22 0x1c5c1938a090d26 0x25143cc88e7117e 0x1a7425d8349155a)) (q (w 0x1e721a4c303060a 0x1e1c1a48353808e 0x6c0d383030416 0x7840d182b30d7a) (w 0xf6450083408693 0x25143cc88e7064e 0xd2403b86bf155a 0xc0c18281a70416))) (q (q (w 0xacc35e801b0346 0xd262e087868417 0x10bc17d420b8416 0xf6415087030866) (w 0x1a8c30483271412 0x3c607888bf0d52 0x128c5768cdf1841 0xb5c40881bb1052)) (q (w 0x17ec30d80f11536 0x1c2413d87d905a6 0x312409589c111d2 0x20740ff81f70f16) (w 0x78438b86d903a6 0x68c186869d032e 0x1e6415986bd0416 0x17043ec40f182de)))) (q (q (q (w 0x20c39480f10346 0x1dc04780890346 0x171c19988e681e3 0x1e1c45f86a300ee) (w 0x1af4078876b0692 0x3c60d187990566 0x68c3c38a8f0e91 0x2bec0a8419780ee)) (q (w 0x7d411282230da2 0x88e3cc820b03ee 0xb4c41484a300ad 0x15e3c5870905ae) (w 0x170465281d30da1 0x88c0dd80e300ae 0x1b643c38a9b0e92 0x60c45f87170d52))) (q (q (w 0x1e6415986bd03c2 0x5cc39481a30416 0x3c40cb86af0106 0x261202bc0770346) (w 0x15c157845511e2 0x12640bc40e38346 0x15c4c289030242 0x38c3c581e10346)) (q (w 0x68c09b898480af 0x3c624c890281c7 0x5ea0bcc12102f5 0x18244c281211522) (w 0x1e743578057117e 0x38e0d180e30536 0x239a0cbc3270acd 0x1af41ae81971266)))))) (q (q (q (q (q (w 0x329436880570566 0x38c3cc820b0346 0x1abc54888c48377 0x2ec0ec81d48447) (w 0x95447382510b8e 0x15dc58c872916be 0xf2c2a083ab0a4e 0x69c46d88c30d82)) (q (w 0x1af41878303061a 0x28c451e41d58976 0x88c0ea88f708f6 0x1b641a481d3103a) (w 0x1c5c30486930dca 0x6ec3c588bf020e 0x1af418181a703c2 0x38c3cc80570566))) (q (q (w 0xd020eac1a30416 0x239c193819708ba 0x1dac0c280e9128a 0xb5c38481210256) (w 0x251447342238d7a 0x20a44c183a11632 0x1af445f86930446 0x75440881bb0f16)) (q (w 0xacc02b80e30f32 0x5402bc1e10346 0xba41c1895681c7 0xe6c1ba86b28377) (w 0x75645f86930746 0x1aca111c273043d 0x17dc1de422585ba 0xace2fd8ce08537)))) (q (q (q (w 0xb7642985b90fed 0x64e399819310a1 0x1fda17dc8b910a1 0x92400d425384a6) (w 0x169c16b85dc8493 0xd263028628861b 0x6a179c2f3015d 0x9bc00d405b80b6)) (q (w 0x2604644878686eb 0x1c32085c5c70216 0x3cc333438384b6 0x4c4368439d830a) (w 0xfb45e0839d0266 0xd92098c4250eae 0x274a0b2c1650d12 0x10ec21c83ab0bfa))) (q (q (w 0x13c02881a4873b 0xf2e134801a8787 0x262a0fac1f50035 0x13841aa43ed89b2) (w 0x10ce2c6801a885f 0x2d8425e8bd304c9 0x119e2cd85d2887f 0x136256804d1529)) (q (w 0x122e4e4855110a1 0x1db43bb8a090edd 0xa7c34c8626895b 0x23ac1a68481074e) (w 0x1c5c46788ad0d42 0x2cec4a4429f8e2a 0x1440cb448b8916 0x30f402c808902f6))))) (q (q (q (q (w 0x1a84475834d074e 0x233c45680ed0c56 0x27242fa87150e2e 0x227441e43a7864e) (w 0x6a416a8bd48967 0x3b425ac4b10bee 0x1aec339862b02fa 0x188c2648123024e)) (q (w 0x1f8460f8725075a 0x4e41a344e18f0a 0x1fe43c483a6868f 0x218c1d344f58fe6) (w 0x67c01b843510e2 0x14fa29ac7150d92 0x14fe00a830300ae 0x13d603e84f50ecd))) (q (q (w 0x3f22a5ca0914a1 0x26ec43840fd84d2 0x1b240cf83a684d3 0x10d403e45678e2a) (w 0x1eb402688468ad7 0x15f61da88ac8aef 0x19ea2bfcaa50e6d 0x16362fa801b131e)) (q (w 0x1dfc3bc83d90ac5 0x158e3b689310ede 0x166e3f383210fb9 0x10b40b8831309ad) (w 0x22fc3518a810682 0x664120431387b2 0x242c06844d78336 0x114621a84508b73)))) (q (q (q (w 0x1eba2fdc3ab0579 0x242c270461b84aa 0xa7a270c07d0faa 0x103411f429f8fc2) (w 0xe4c231440d8482 0x6c413a43938d66 0x86c5bf840107ee 0x302213ac557104a)) (q (w 0xa5a1fbcc0112de 0x2ca41fb84751516 0xa5a1fbc55706aa 0x249c64883f7172a) (w 0x1fb2200c5c511a6 0x18240bd839308f6 0x100464887df117e 0x1f742e288d3124e))) (q (q (w 0x2b6414444018b8a 0xfdc375830d0cca 0x2d74232842506b2 0x141412983d90256) (w 0x13ec20080bd00aa 0x243449388f50ada 0x1a42144c16f11a6 0x26241ae80f5004e)) (q (w 0x160c65a85410ffe 0x10e431443f78ff2 0x11ec4ce8cdb143e 0x9541d083f71a0a) (w 0x27944ed867b044a 0x231425981250ff2 0x18240b7879300ce 0x135c45f86b70d26)))))))) (q (q (q (q (q (q (q (w 0x1944144801b0126 0x327c37541258bea 0x1b1426e866511fe 0x3b423a8425097a) (w 0x10c1ee8b5d0d1e 0x15412983d90542 0x249c27d8125017a 0x1a8c304816f11a6)) (q (w 0x6c04984d7117e 0x10e2fa86510512 0x49601285f71549 0x12c41b2802714c9) (w 0x253c112c1a90d0e 0x49c0918257024a 0x7543c98067056a 0x20fc41e85050fea))) (q (q (w 0x6c04984d70086 0x1a4c33986510512 0x5bc45f85f50c12 0x1b542fb40438766) (w 0x1f843f3862706ba 0x49645f860905fe 0x27941c9847713b6 0x5ec0478b1b0d6e)) (q (w 0x1f52144c8bf0c12 0x171407243938b8a 0x12bc3a240438086 0x2034252874c87bb) (w 0x230c1b3845287ef 0x4421b3c557093e 0x47c08d803901ae 0x5bc1fb85048223)))) (q (q (q (w 0x47e25787268237 0x1fa2200c26d043d 0x32bc14b40438086 0x171402182978756) (w 0x55a021c5c50fbe 0x22aa021c0430b8a 0x2821dcc2630772 0x1714069445382de)) (q (w 0x10e1d980430c47 0x15d627684ef0ae9 0x89231bc1eb1905 0x22fc34981270246) (w 0x17d432884d7118e 0x8960ea879304ae 0xe8e1d18483098d 0xc7c0af8407070d))) (q (q (w 0x57e24a821b0f42 0x18d2112c86b0449 0x169c38985dd0906 0xad412b822505ae) (w 0x17d4328867309ae 0x1772112c1070e0a 0xb5c2d387131232 0xad4112825710b2)) (q (w 0x1944339809309ae 0x89608387050bea 0x17621a2c4dd0689 0x11843f6438784aa) (w 0x17142e184e0898f 0x896112879289c3 0x13862e284e10fbd 0x2d6453c850b16a1))))) (q (q (q (q (w 0x1e4c00d826f1652 0x2954203846f0242 0x25f41a5831f12ce 0x142e07884950aae) (w 0x10d4361869b0689 0x120407b86590616 0x1adc53483a313b6 0x19c4376890d1136)) (q (w 0x1f84334866b0cda 0x86448a40f78b4e 0x169c07b888d0ca6 0x1f843c287ed05ae) (w 0x894292845509f6 0xe4c285852508aa 0x15b42e284e10152 0x3de2e287df0086))) (q (q (w 0x9842a985d113b1 0x10ec21c88cd0dca 0xeac4dd86b3020e 0x3dc29285c50fd2) (w 0xeac66c42258baa 0x1e1410b87ec8617 0x1b9438285cf0fc2 0x26ec083843b0872)) (q (w 0x89407b85c50fd2 0x3dc2e287de81ef 0x70c027824081ef 0x3de07b83b2844b) (w 0x332426b86790bfd 0x3b412b86fb0ca2 0x1e4c27e81070bea 0xd1621a80930aa2)))) (q (q (q (w 0x1d6a1c9c0930705 0x55c07b44e18aae 0x3de31183b30b8a 0x13f2285c039045d) (w 0xeac35945518126 0x1f7a332c7f71002 0x1f408386b116fa 0x199e2e284750b86)) (q (w 0x64424c8bc510b1 0x5bc23a866704a6 0x1e1432942538086 0x1fb42d382d90fc2) (w 0x87c08883cc8ca7 0x1ebc3a28a7904aa 0x101c0dd85ed05a6 0x1ec418a84090806))) (q (q (w 0x3c424a8c010f9e 0x32bc1d686528223 0x131c0838705068a 0x4443f387d50fbe) (w 0x15b42e285c300fa 0x94c07b804302de 0x3de62683828087 0x44627684ef13b1)) (q (w 0x17143ef82970fd1 0x86432340438086 0x188c021421f8902 0x18a421c86828087) (w 0x146a129c3a313b6 0x169436781bb066e 0x20942f6863314f2 0x33242b682d305aa)))))) (q (q (q (q (q (w 0x10c1d942978f0a 0x1e6c0b780f68087 0x8ec3d640f7909a 0x156400d423b8332) (w 0x2a9219bc0771752 0x5ec15a84d70cf2 0xcb450d8a8c856b 0xbde246850705ee)) (q (w 0x200440282ef049d 0x55c021432d8ffe 0x93c3f640438b8a 0x10e02183b282af) (w 0x2af21a2c60d1079 0x1b6a1e6c83d1876 0x37c36a80190bee 0x27941ae82ff008e))) (q (q (w 0x1fdc3ff87d5195a 0x41c35887f50f12 0x25ca28dc8bf0c12 0x18240b7848b112e) (w 0x8b414d448b917e 0x2a041ec80870672 0x1bc445f86a31466 0x8b645688cf0e2a)) (q (w 0x8b43cb83a71085 0x332c156422d8036 0x82411681cd0be2 0x11d46008047000a) (w 0x1bc447e856b119e 0x3ac07680e90e2a 0x198c1aa807d0916 0xf34429422d8086)))) (q (q (q (w 0x171c03e822d0966 0x198c1aa88bf0d52 0x3244144422d8086 0x146c11687dd0fbe) (w 0x22fc46986a90dae 0x1754021866306aa 0xeb415c422d8ada 0x171c39387f30106)) (q (w 0x1f5402381cf0e86 0x48438442898fee 0x17bc20382d31592 0xa2424c84e112ce) (w 0x259429b81e106ae 0x10c33185570cc2 0x171c27a4289845a 0x1fdc14dc7d50ffa))) (q (q (w 0x1402342b982de 0x1e4c090847106de 0x13a4169861a8673 0xc5420381bb0bda) (w 0x1f3c60085c70f62 0x6fc15a43cd8932 0x21344288c4d129e 0xf3400d833910a6)) (q (w 0x19a40b780f10932 0x194445f8609020e 0x125414482b90bea 0x12a078c043045a) (w 0xb4c2a08969056e 0x9ec2d285ed0bd2 0x1f3c1e885950b1e 0x1e143f38b630932))))) (q (q (q (q (w 0xae407887e50fc2 0x125414487150de2 0x154a025c043045a 0xeac23b88cd0432) (w 0x19944f489d913b6 0x1b9435888010fee 0x1ff43fa8515020e 0x12c2ea80431002)) (q (w 0x26ec2bb40f18a4a 0x1bc403e88fd086a 0xe743f4422d8e2a 0x171c3f287e101a2) (w 0x1ac402585d5045a 0xa2602181070dca 0xf6461e83270091 0x254403e42b781d6))) (q (q (w 0x28cc4e0808f056e 0x20f43cd884d10a2 0x1aa435186930512 0x1494144c043117e) (w 0x14d403e40f181e2 0xce6021855f0573 0x17f215cc5c70571 0x26ec4e989db0872)) (q (w 0x1f941cec1110756 0x175419c82b9079b 0x1b94358804b0a4a 0x65a19cc043020e) (w 0xf441ab834102ee 0x48424c8ac908e2 0xe944414177864e 0x2d9c05782d50db6)))) (q (q (q (w 0x22446a82bb0bee 0x1ba40bd80e901da 0x12dc49681bd02ee 0x17542e3807d064e) (w 0x214428a879b0a4a 0x18243fb81070dca 0x1c5436488bf0d46 0x3c43ef85f50c16)) (q (w 0x10c19c804b10aa 0x12c2e3822c81e3 0xaee02587e8845b 0x984281832b1855) (w 0x233428a84db0332 0xeac4dd87e5133e 0x1f5414482bb0222 0x41c372822d080a))) (q (q (w 0x10c02587150d92 0x17dc1eb86268333 0x2d7419186ad0daa 0x1aa41a28c3b03de) (w 0x1e6c429883d117e 0x27ec4cf8029109a 0x214c3fb885110aa 0x1b240cc89350966)) (q (w 0x3c446986d70e2a 0x1f20ccc0430096 0x21c42e38d570ace 0x16a424341ef90c6) (w 0xed41348cc91146 0x2df4657843506f2 0x17540f785c700fa 0x10c08386fb0d62))))))) (q (q (q (q (q (q (w 0x7be0cc84550096 0x27ec13080291855 0x2d8c4cf83ab16ce 0x145444587e70fc2) (w 0x1fa43f287150d92 0x12c07881ef080a 0x1e9431b41ef8086 0x932116c86f10b6)) (q (w 0x6c2bc853304aa 0x1b9407b8395072e 0x5ec0de8077020e 0x8344fd899f1126) (w 0x214c3fb885110aa 0x1b5c0cc81ef126a 0x234c30486c90de2 0x12c07888bf0e2a))) (q (q (w 0x5bc14d404b8086 0x16f42ee40f18086 0x1d0c38d873a81ef 0x66602381cf0b8e) (w 0x66400d80930569 0x194445f860910d6 0x19a42fa80470032 0x87c2ee41ef820e)) (q (w 0xe8c16b84610bbe 0x14944ed81ef0b4e 0x41c38286b10ada 0x17743c285bc83df) (w 0x1fb42d383a305ae 0x15b407881ef098e 0x12c08387050d62 0x1772078c0430a4a)))) (q (q (q (w 0xb5c23085df07f6 0x1fdc3cd88590b4e 0x12c083870501e2 0x176a078c56d0a4a) (w 0x1ecc4ce84390876 0x7be083870508f6 0x10e4106c43b042d 0x41c48386e50e0a)) (q (w 0x200440287fd0b4e 0xe7210fc7f90f12 0x21fc08386b10dca 0xae2126c52510ea) (w 0x832144c0f10086 0x1fa448387e10f0a 0x1f9437287050902 0x169c16b81070996))) (q (q (w 0x10c10f824d0512 0x3052106c0f10096 0x1bec10fc3ff0c9e 0x1d8408387130fbe) (w 0x169c483851505ae 0x1e6c428885510b2 0x10c078820d0fee 0x196c12940f18096)) (q (w 0x1bc42c880cb04fa 0x22fc47f87150d6e 0x1fe44028cad0b4e 0x1b6c12b8554841b) (w 0x1e4c049867909fa 0x347c5c581a506ee 0x11c00c81990036 0x21ec26d87b50ada))))) (q (q (q (q (w 0x1fb446986d710ea 0x10c02580f1041a 0x1c1424180f68333 0xb5c08384610996) (w 0x2b9c30f40f78f52 0x6740b6424d839e 0x31f449d81270246 0x86407b824d0036)) (q (w 0x9542ee854109de 0x6408384610e0a 0x48e16b856d008e 0x1f843c285170691) (w 0x120416c8b630fca 0x1bec38286c90906 0x41c38a84cb01ee 0x169c09185a705ae))) (q (q (w 0x3c4106856d0332 0x353a07bc0430096 0x21fc3f689bb0b8e 0x21dc3d485708247) (w 0x18f426d8516824f 0x864093824f10e2 0x132c2ee84830902 0x48c16b84610b4e)) (q (w 0x1c5437d87050d92 0x10c10680f7020e 0xd2207bc0f10096 0x145c16c86ad07fa) (w 0x1c1436486d70e26 0x234c16b88ff0df6 0x21642d381070e2a 0x1fdc3cd884d10a2)))) (q (q (q (w 0x3c407b893510a6 0x14ba025c0430096 0x1d52078c1e70432 0xd9c02540f7894a) (w 0x20a4252875c8247 0x48e0258123024f 0x6663a387f10949 0x125424684c10f9d)) (q (w 0x79e0cc804a833b 0x2722106c81b01ed 0x140c0e085d1004a 0x190426d83271162) (w 0x1cfc12e863300fa 0x1c5436487570ea2 0x1d2126c231041a 0xc3c28381510792))) (q (q (w 0x129425189830022 0x10c0b78b4f049a 0x1d42a8801a80eb 0xb54169804b05da) (w 0x156c18a895682a3 0x542126c5610946 0x1ca20a8c1e70246 0xfc403a824d04be)) (q (w 0x2d3c274861f05d2 0x32e407282550086 0x1cc203ac04b0946 0x32e403a801b04b2) (w 0x12c0a887af0946 0x1d602581270246 0x2bc2bc821d00d9 0x1b94036c51505da)))))) (q (q (q (q (q (w 0x1e243fc8123820e 0x10c3fe80751002 0x98c08f41518a4a 0x47e3f887af0e8e) (w 0x1c9c2a380811855 0x1d1c17684af015e 0x1fe43f881070dca 0x1a7c014811f0f12)) (q (w 0x5443ff8cad133e 0x12c3fe8801023e 0x10c38a86c900ea 0x1cfc0368754823f) (w 0x2bb20a8c7590ea2 0x93640d821d89ee 0x13dc2a0865d1041 0x9342518aed0bde))) (q (q (w 0x546169852502a2 0x1f4c269854113e5 0x1d5428a84a315da 0x97e08386e50eb2) (w 0x110c4068a0900f9 0x13441f9842d09ee 0x1d412f824d0946 0x241a126c04b0086)) (q (w 0x15142f981190b4a 0x1f40d484a30a82 0x1d4439f8755015e 0x2be3ab875904ba) (w 0x210c257812b0881 0x15e443b412b9036 0xe64545425f8c2a 0x15e2144c7c1108e)))) (q (q (q (w 0x1f409582890a2a 0x13441d0842d0886 0x2bc251898305ee 0x182408386e505da) (w 0x2be16a82d3117e 0x18cc4fd802917c9 0x136c4cf80f104b6 0x1d643a8873f0eaa)) (q (w 0xda43e940f18eae 0x111c03e82890a2a 0xe84095842d0886 0xaa44c182f709a2) (w 0x2bc3d780f10946 0x1d4025811f049a 0x22fc30481070dca 0x234c36b87150d92))) (q (q (w 0x48c43a40af8086 0x149443f87b510d6 0x1d74209873a81e3 0x12c07887af04c6) (w 0x2bc43f88290086 0x1e4c0e040f180ea 0x18cc2ff86410cf2 0xb5401487b510d6)) (q (w 0x136c4fd899f100a 0x1c54364887510f6 0x984615411f90fe 0xa408f87af1346) (w 0x21ec26d899f13f6 0x21ac3da887f01e2 0x1c5436480af10ea 0x222a014c0750086))))) (q (q (q (q (w 0x8342c086350a26 0x9542a0821906fa 0xb5c23087130bba 0x1c1436485a703ce) (w 0xa402181070e2a 0x1d6292804b0ada 0x1f428b815d0c51 0x1d5412e84db0c0a)) (q (w 0x41c37d87570e7e 0x6e2057c7150d92 0x3c62c384cd0a26 0xcdc58c844300f9) (w 0xe84072820d09a2 0xdf410c80af01e2 0x11d42ee854109de 0x1bec382869304aa))) (q (q (w 0x41c45f84610e26 0x1d40cc82d70b4e 0xa40b780430096 0x2be08c8c1480eb) (w 0x1f542a6854f0352 0x200448385150ec2 0x169c3fc87890ffa 0x6a405785d281e3)) (q (w 0x13bc43887a50ade 0x1eb431a40af8432 0x228c445821e823f 0x394057811f0a2a) (w 0xdf438a86c90df6 0x1c142ee82190e26 0x11842d382d7020e 0x145c1fe863c815f)))) (q (q (q (w 0x150c43884db11fe 0x17741be8219015e 0x1c4c37d87050d92 0x169c083871508c2) (w 0x1d402580f105ae 0x1b7a014c0290086 0xcfc55484390c06 0x12e35988cf1956)) (q (w 0x6a03ac4770c01 0x170464840af84a2 0x17043ea411f8052 0x11d411541238052) (w 0x256403e843516fa 0x1ac409085c10fca 0x4ae45f86a3020e 0x1f7a07bc0f710a1))) (q (q (w 0x10c09585c105d6 0x1f9a08fc11f0052 0x2fb2095c7dd1886 0x1f7c485897b13b6) (w 0x1f6425783270112 0x31cc3f287e10f0a 0x256403e87dd0e8a 0x7c35181070d62)) (q (w 0x1ba445f860902f6 0x57602180290b82 0x170203cc0790969 0x47c0ae41998052) (w 0x5740cc87ec82bb 0xd541f688d682bb 0x276c1fe86e28353 0xde45be8c4b0112))))))))) (q (q (q (q (q (q (q (q (w 0x1f7c4858caf16fa 0x1e1403c8725057e 0x1f43a280eb0fc2 0x7c35186b112b2) (w 0x1f5445f860902f6 0x47c37481070cd2 0x10c014815d0332 0x6a00fc1990fda)) (q (w 0x2aac39b40798136 0x21e04386770bee 0xe7c1b9805102c9 0x576076809b9632) (w 0x59627884ef0bb9 0x1c2437480c304fd 0x1c140b2811f1272 0x48c16b8461020e))) (q (q (w 0x30f200fc029003e 0xfac1e8807d086a 0x122014c4991592 0xc9c1508bfd01da) (w 0x1a8c34986091412 0xbec08fc8bf0d52 0x21343cd816f0086 0x7c05e80550322)) (q (w 0x48e00f816f0a0a 0x165c40d84130ea9 0x10c00f81230333 0x10dc21882168373) (w 0x12bc42585a7120e 0xfdc667874d108e 0x67c0dc811f101a 0x41c38286e500aa)))) (q (q (q (w 0x1c5437888fd0d92 0x7c0b78123017a 0xd740cb41238086 0x2ec42980770373) (w 0xc9c38a86c90352 0x16c44b384248177 0x2ec1d0844d057a 0x23446208273007e)) (q (w 0x2f402a806b1802 0x232c2d78bf70a0a 0x118c57b85e080d7 0x272421b86a68177) (w 0x65c0ba808f0112 0x6a605e805508ca 0x30f41a084370f91 0x11fc23e81a908b2))) (q (q (w 0x1aa430486a30542 0x2f402a8327117e 0x70405d83448383 0x1bac16b870903c2) (w 0x1e6c0b7850500d6 0x1aa40838705109a 0x238a035c191117e 0x118c1e983590232)) (q (w 0x1aa408386fb114e 0x19f437a86c3117e 0x6a408c860e8177 0x1a4c36180bb069a) (w 0xc9c45f86a90d46 0x6a205dc0bd00aa 0xc9c54e835d069a 0x16b208cc0bd00aa))))) (q (q (q (q (w 0x2ec16b81c10aca 0x14544fd811909be 0x154193806b10aa 0x1e6c0b78505017a) (w 0x41c3828191109a 0x1b2445f86a90d26 0x84496406b8e2a 0x10dc20b817f0d4e)) (q (w 0x175c17940218832 0x48c03541a99146 0x5bc3fb804305f6 0x1ae00f81910966) (w 0x1ac00f80430331 0x65c22e842283cf 0x1540b88173064e 0x2f445f86a303ce))) (q (q (w 0x10fc58c420d803e 0x27241af817501da 0x1aa4349819f0232 0xf6c38a86c9117e) (w 0x33240cfc0bd00aa 0x11d421688a708c6 0x1aac1e48cb909aa 0x1aa408386fb02de)) (q (w 0x12bc4024217917e 0x8663f887270e8e 0x128c26983a106a1 0x2ec26f421f8a2a) (w 0x22fc35486930232 0x21ac38a86c91116 0x145410f8bd713f6 0x5bc05e80550142)))) (q (q (q (w 0x1c5436481070dca 0x83410b84528177 0x7c091806b03ce 0x840cf41198086) (w 0x2f402a87bd06be 0x222c30481070dca 0x229c38a86c90a2a 0x2ec45f86a908c6)) (q (w 0x1ac0f3820d042e 0x464021801f0246 0x83410b80bb0382 0x1454445812300d6) (w 0x1c5436481e70232 0x592010c043003e 0x46401084ef0cba 0x41c38286e50176))) (q (q (w 0x1ac0f3820d042e 0x86021801f0246 0x19fc24283ff0351 0x1bec37285650f7a) (w 0x212c05dc515020e 0x333c3a68847095e 0x20343cb883f07ee 0x5bc0c880210fea)) (q (w 0x860f3806b003e 0x1ae05e817700a9 0x10dc2188373069d 0x2ec4e48b19032e) (w 0x22fc34980bd00aa 0x5c40b9806b0dd6 0x5bc17d8455031a 0x1ae0c8884d0f36)))))) (q (q (q (q (q (w 0xf441378b010ab1 0x288c21180770036 0x466351860902fe 0x8bc09f80390649) (w 0x1efc2388ac708d6 0x3a40ba819706ae 0x2fdc45f80d30232 0x12643fb806b1196)) (q (w 0xbec0c883270042 0x2f402a816f0086 0x56410d4119803e 0xf4405a87cf1592) (w 0x1540bf842300ee 0xf043518609017a 0x11c40a98116816b 0x65c1d08357164a))) (q (q (w 0x2d407481751632 0x2344620803f04e6 0x22fc3498c010232 0x1fdc03588cb17ee) (w 0x64419380210932 0x1540b7804305f6 0xd4201fc01f017a 0x108c0448059074a)) (q (w 0x2f402a817f0856 0x1a8c30481070dca 0xc9205ac565117e 0x1efc563846b0a16) (w 0x3a40ba819706ae 0x2fdc49a87ab016a 0x1264426879b1196 0x1b244fd85150322)))) (q (q (q (w 0x5bc17d83270e2a 0x34a05ac0bd00aa 0x215405a81178b82 0x10c3fb806b007e) (w 0x1bac010801f0322 0x16201fc01f02de 0x10ac2118089086e 0x166193817f1392)) (q (w 0xd5c294853b0849 0x150402c8175032e 0x169c38985dd06fa 0x1c1405e80550cc6) (w 0x22fc3518609020e 0x1660f0816f05f6 0x22406584bd0229 0x18240bf842b0846))) (q (q (w 0x14ac13240b58d46 0x1a3434b83650776 0x65c1b98053097a 0x5d407680eb1632) (w 0xc9c05d8059016a 0x1a4c0c680bd00aa 0xbec38a86c9117e 0x644426879b02de)) (q (w 0xfc16b87091272 0x11540c887f700d6 0xfe021801f0042 0x10e021801f0332) (w 0xf442c288a508d5 0x123c2108423085a 0x11ac2168c2280a7 0x65c1d083570b0a))))) (q (q (q (q (w 0xc9c02981751632 0x1a8c34980bd00aa 0xfc021848f117e 0x19ea00fc021003e) (w 0x2992010c65109ae 0x1a4c04d403f8656 0x280c54d800e8087 0x3474110821a801f)) (q (w 0x1c1a029c97f12ca 0xf3a02cc4c900d2 0x15f2034c4d3135a 0x144593406b8876) (w 0x14fa044c08902f6 0x26e183800b0022 0x22f205ac48f08d9 0x2ee006814906d6))) (q (q (w 0x1aca08acd27195d 0x1b4a08ccd271836 0xcea02cc43500b2 0x1ecc3ee40238046) (w 0x4fe693844e8247 0x2f5c42583af065d 0x112a0a9c87f0e76 0x5661b8844911da)) (q (w 0x6a0b2c1c50035 0x7fc00d417383ee 0x5fe0e6801a82ef 0x6a0c8c1d10035) (w 0x92c00d4199838e 0x6a6136801a833f 0x6a0e0c231040d 0x27c00d41c583fa)))) (q (q (q (w 0x27604e801a813f 0x6a053c231014d 0x9ac00d41c78392 0x736133801a8393) (w 0x6a0e8c2430035 0x25dc00d41e792ea 0x7f6118870083ef 0x6a0ffcabb0035)) (q (w 0x200c00d420795e2 0x85e11886ca841b 0x6a110cad50035 0x2d3c00d422b9662) (w 0x90e59c801a845f 0x6a125cb710035 0x2da400d424d945e 0x9861c5801a84a3))) (q (q (w 0x6a132cb9f0035 0x2afc00d426797d2 0x9b61188bfe84d7 0x6a137cbeb0035) (w 0x30c400d427f934a 0xa6e1188be28513 0x6a15ac2310cc1 0x8c402942b98be2)) (q (w 0x806100801a80a7 0x6a141c2830035 0x1fbc00d42bb975a 0xba621e801a85b3) (w 0x202a175c231102d 0x1f0c00d42ed8462 0xc5657f801a85e7 0x6a191ca450035))))))) (q (q (q (q (q (q (w 0x2a6400d43259582 0x36e11880da865f 0x19d219bc49d0035 0x244400d43398462) (w 0x25e04b801a8677 0x6a180c3010035 0x247c00d433f8a3e 0xd16118888e8683)) (q (w 0x6a1a4c3ef0035 0x144400d434d9066 0xd46613801a869f 0x6a1accc250035) (w 0x8c4442435f926e 0xd9e5b7801a86cb 0x6a1b4c53d0035 0x2db400d436b947e))) (q (q (w 0xdce62c801a86e3 0x6a039c0730035 0x2f6c00d437d921e 0xe56267801a8717) (w 0x6a05cc0b90035 0x1ad400d4397994a 0x73e0e7801a8733 0x6a1d1c8950035)) (q (w 0x208c00d40fd81fa 0xed648d801a874b 0x1632058c0b10035 0x8c410543bb8462) (w 0xf063a1801a8417 0x6a1e7cb2f0035 0x3c00d4035806a 0x6e200801a801f)))) (q (q (q (w 0x38a118c23104e9 0x152071c00b0022 0x2f040d64055817a 0x81a13acb331a56) (w 0x12941c743eb8162 0x16420accaed02b2 0x129a1c7c4f109d6 0x320435e43ed826e)) (q (w 0x320447b43ef8456 0x21ba1f8c38b0456 0x1ac44298877073a 0x21c21cec1070dca) (w 0x2ef439943f78bca 0x290439a43fb90ea 0x3204031440190de 0x8ea058c09d0162))) (q (q (w 0x3841fa419b8336 0x126456481670812 0xebc294839a81c3 0x59e37f8527010a) (w 0x87e1c5821f07dd 0x8ee05e82a91a75 0x128c4c1833500d1 0xcd62518cb88553)) (q (w 0x1d721cdc38b07dd 0xdd420543ef87e2 0x2abc23043f18792 0x95c48c43f590f6) (w 0xb5c446830d0e26 0x198c15a830d90b2 0x101e3cd85250ada 0xbf216ecaeb05b9))))) (q (q (q (q (w 0xdec4fb42fd8e72 0x16442e6831116ce 0xac436286e109ba 0x19443788c830c0a) (w 0x1c5416a86690dca 0x96c4d181070bea 0x1d1c47c8b448563 0x250c47b431181a6)) (q (w 0x1026644856906f7 0x30521bdc37b0d81 0x7c3b28771022a 0xffe1ff8486822b) (w 0xee439283490e89 0x4543f485b9020e 0x171c01b807c8693 0x27f437e40378692))) (q (q (w 0x17140b1800502fe 0x23645e087588817 0x73c0fb86c1195e 0x1f420580370c22) (w 0xde08a83490b8e 0x9ba091c1230fd9 0x1cbc3a7834981f6 0x1f7c2e2840b8a62)) (q (w 0x45442a81070dca 0x2ecc66c4037806e 0x171c20bc7e9006e 0x236469680b28843) (w 0x105c210807d195e 0x1b41584417822a 0x1f7c3a780fb17c2 0x250c12d879b109a)))) (q (q (q (w 0x268c08386e50bea 0xdc20b87f710aa 0x181c2054037822a 0xac63ef81158e2e) (w 0xdc20b85c10fbd 0x2b1a205c0e5006f 0x5cc1ab853702d6 0x95446a819f032e)) (q (w 0x1b43d7416b837a 0x1f440b5817388c2 0x1abc2e3807d1386 0xdc29280350402) (w 0x1dec3b9875f0cc6 0x1d9c3bb81070dca 0x102c38b88af003e 0x1de43108c1482d7))) (q (q (w 0x7c3bd877702d6 0x5ae2058717115e 0x124257827b1999 0x12b401283270e7a) (w 0x171c2b9807d1386 0x1d7c01b816b0ede 0x1bbc493876b0ee6 0x1c5c45788eb11a6)) (q (w 0x1c7c20588bf0d46 0x41c3728515192a 0x7c3bd87670eee 0x20141f9874682d7) (w 0x5a2100c03701e2 0x5a60b580370136 0xfd438b88af0c41 0x8040b482f707f6)))))) (q (q (q (q (q (w 0x102c2e3807d006e 0x4140a4874082d3 0x9bc18a83490212 0x5260b5840b02d2) (w 0x1c9a0b4c5c70815 0x5ca06cc7fd01b2 0x22bc28a888b0c0e 0x2fc00b41738e2e)) (q (w 0x940de804903ee 0xc9c5fe8a09125a 0xd40b982630e5a 0x1aa435188eb0a4a) (w 0x22bc28a888b117e 0x18842a440178e2e 0x22bc3038515002e 0x1d5200bc26f0e2e))) (q (q (w 0x9bc06c80170736 0x1d5200bc7170c0e 0x3ec024c491064e 0x1f447e801701d2) (w 0x1c5435186f102d2 0x102c01b8149117e 0xd4360401782d6 0x1b020a4c6110176)) (q (w 0x184413280af13fa 0x5a413b838c82d3 0x1d620b4c61104de 0x22c40de816901f6) (w 0x1f4686814910ee 0x5ac20580370b8e 0x6820a4c01710e2 0x3a40b4817f076a)))) (q (q (q (w 0x211c2e3807d17fa 0x21c445f86a30292 0x5ac00b88210c22 0xc3c06640178816) (w 0x26b42698b450632 0x336247813700d2 0x1d120a4cbfd0f31 0x3920b4cc730912)) (q (w 0x5e00b80370b82 0xf3a0b5cc610e79 0x318438f41738212 0x145445b873d0343) (w 0xdc00f87770ef6 0x12bc3a041bd802e 0x34b43c5837b0403 0x102c0de81451a56))) (q (q (w 0x6f40668037002e 0x292066c0370816 0x17e4627847100c2 0x862131c48f026e) (w 0x1022078c03701e2 0x34b42b48c890402 0x2a400b840b01e2 0x1f2054c1bd006e)) (q (w 0x1b042e380950666 0x2a43088871108e 0x34b406688bf0d46 0x102c2e0840b037a) (w 0xfec0a9806c8153 0x8b2036c7170c0e 0x260c0a8806903fa 0x181c2ba806d0946))))) (q (q (q (q (w 0x1c5c326819b131e 0x1f44d182d51286 0xdc00b840b0b8e 0x170438b860701b2) (w 0xb4c154406d8816 0x2004230836510fe 0xdc054898f00da 0x812036c0cd002e)) (q (w 0x250c41489830742 0x1fc4410881b04b6 0x5e01b801700da 0xde00f85c50ec9) (w 0x5e00b85c50815 0x1b639381670ffd 0x922019c0330e3d 0x73c1b5800f0412))) (q (q (w 0x1c002836706e6 0x34c07f803919ba 0x232c693816319a6 0x5c069877117ee) (w 0x7c0b5400f803e 0x1b942d9400f801e 0x1ddc28a8107001e 0x2c5c019400f803e)) (q (w 0x3c31180168067 0x6bc1368184801f 0xc5c14d8c550416 0x1b9410985410a72) (w 0x21440698663020e 0x34b40b182b10b82 0x2a600b80d3001e 0x1dc058825b18c5)))) (q (q (q (w 0x18c0c988d9151e 0x33600b80d300aa 0x96c5f080fb07c9 0xc4409882b10bea) (w 0x33469680a902c6 0x2a600b800f01a6 0x9bc13382ab03ed 0xbdc02240cd813a)) (q (w 0x79a022c055078a 0xc5404e80cd0556 0x5c069800f04de 0x15041d08c96813b) (w 0x12bc05687d309a6 0x9d456840cd878a 0x1dc02e823d03c2 0xdb2078cb45151e))) (q (q (w 0xc5c28681ad028a 0x5c06980bd1352 0x181c32680cd01e2 0x34c69686630e2e) (w 0x3c054825b002e 0x5c06985c1013a 0x97c5f08746819b 0x11426980e90742)) (q (w 0x181c2fa84af015a 0x5c45f86a30e2e 0x7a405f816c808b 0x8f436881bf03c6) (w 0x1dc02e886f081a 0x3ec5a28a8f17c2 0x2b60cd801701a6 0x31f416b813311ed)))))))) (q (q (q (q (q (q (w 0x41403b81870242 0x2b43ab8be11192 0x19342ba8045065a 0x34b438b85f50c0e) (w 0x2a412d801701a6 0x1704066809d001e 0x8ea022c01701a6 0xe2c0d6409d843a)) (q (w 0x114054809d0ad2 0x5c069800f02e6 0x27600b80d30b82 0x1c5c303821f0475) (w 0x1dc1278400815b 0x1d5a066c055151e 0xfbc16b80cd049e 0x1c5c30380d9015a))) (q (q (w 0x2742e0801701a6 0x2a400b800f01a6 0x11a4034409d808a 0x784568850d162a) (w 0x2a3c03b805d047a 0x263c00b80d3168a 0x1c7428a88b680d3 0x1c5c32680690eaa)) (q (w 0x2a404e80450cc6 0x1a600b8117001e 0x2a3c5f080770801 0xb5c12740ad81f6) (w 0x2b43ab823b0eba 0x181c32688eb00da 0x34c02a87170bea 0x1a42e0898f002e)))) (q (q (q (w 0x3c0548045013a 0x34c2e2801701a6 0x33741c6400f802e 0x174360802f0056) (w 0x1d6407d8b45151e 0x34c00f877b0c22 0x1daa007c00f002e 0x2072022c00f003e)) (q (w 0x1b1c2fa8be10712 0x38c07d834904b6 0x3c00888210fe2 0x1d0400b80d3008a) (w 0x3c00580150022 0x29042e2881a80d3 0x2c143a48a8f00ee 0x2d2036c00b00aa))) (q (q (w 0x1a4036409d826e 0x5c0698821008a 0x73c1e0400f801e 0x1165d288ac802f) (w 0x72c004806f0742 0x33740038295001e 0x263b2803901fe 0xb5c53486591555)) (q (w 0x24023403988c2 0x3c25287710eca 0x7c3b285c1003e 0x1cf400f87650b8a) (w 0x2e942274009803e 0xeb400f87650ee2 0x1c7c00784a50ee2 0x7c39e801f0012))))) (q (q (q (q (w 0x1a6252873c8013 0x1dc200bc017008d 0x232a036c0170aba 0x1d94007806d094a) (w 0x16fa036c009003e 0x1be0078bf707e2 0x1d9403785c500d9 0x1c22036c009003e)) (q (w 0x8f40cb82f100a2 0x187400181e90116 0x194461e80c501de 0x22fc2fa89c90d46) (w 0x11c21a801900aa 0x1d7c3b387650ee2 0x1ddc036800900aa 0x1cf400784a5003e))) (q (q (w 0x1b1a001c037003e 0x15a41a9400981f6 0xcec07d83b50456 0x1b61d68cae806f) (w 0x5cc023406f8e6a 0xc01b833b0e9e 0xd5c58387dc806f 0x1f9c61f853303a6)) (q (w 0xe43f682b516c6 0x1ac438286d913b6 0x1f7c3f281070e2e 0x3c3ea87850fc2) (w 0x34b4023408b8cc6 0x1fdc3cd830c8153 0x1c14334800f0ada 0x2404540ad820e)))) (q (q (q (w 0xab2004c003006e 0x42413c818b005e 0xf4425c804712ba 0x11d4238846f06ae) (w 0x2a4004898d026e 0x1a4c35b86f1015a 0x149402988bf0e2a 0xdc0458663001e)) (q (w 0xff430140098006 0x177c2c785171556 0x21642d3846105ae 0x14cc1ab835b160e) (w 0x214449a885303d6 0x1bec3fb884d0f36 0x1b6445781070e0a 0xbe38a86f10e2e))) (q (q (w 0x1bfc11f801d1159 0x760428259075a 0x4dc029c5c70f4d 0xbc0238005000e) (w 0xc01b808b0012 0xbe054808a8013 0x101c49a8cef10a5 0x19a400787f7107a)) (q (w 0x1c5c36c81070e0a 0x2b62a589548153 0x2a40178435195e 0x22c00485c700fa) (w 0xa004c003006e 0x119a017c009025a 0xb4c2e182f51216 0xd2c2f485ef0b4a)))))) (q (q (q (q (w 0x13ec2b6855712fa 0xe43f686fb0012 0x19a445f86b713b6 0x1f7c01781070e0a) (w 0x3c3ea87850fc2 0x22e3018aaa806f 0x1ec414b83f905ea 0xe841bc84750446)) (q (w 0x1f44858caf16fa 0x125437d800909f6 0x1adc4ed80390fda 0x41c3828669117e) (w 0x1e143f087df005e 0x170c01b800f0faa 0xde00485c50012 0x22b435989db07fd))) (q (q (w 0xeb435881d508c2 0x1c94083808504b2 0x17143ea87e10fbe 0xbc0048455006e) (w 0x2af406080ee806f 0xef419483910c32 0x32bc5be8a81067a 0x1a8c3f0807d1216)) (q (w 0x1ac44ed88bf0d52 0x2482054c7df020e 0x2141d682d30462 0x2a408587251932) (w 0x23ac4ed80390fda 0x1c5c33486b10e0a 0x1f843ef87dd020e 0xc0b787d50f0a)))) (q (q (q (w 0xdc017800f0012 0xf1a004c0090b8a 0xc696800f094a 0x3c1e484d500f6) (w 0xfb4001402f8012 0xc1f68008806f 0x5cc1c587408073 0xc00784a50ad2)) (q (w 0x1ee00480e50012 0x19a40938b030e39 0x29244d94085820e 0x2bb41d0842d14da) (w 0x1d1c04281591306 0x1a8c017800f094a 0x3942e3807d117e 0xe403d80030012))) (w 0x2600480e50b8a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,13020643486),(4,106665111085088),(7,1966266),(9,98967590600851),(11,8892366572057344614446),(13,1085494517749325870),(14,91283934860093892891770897),(15,1523743),(16,130869909538296972857040910),(17,3724370105957341653705348326808294437081923656),(20,846827459509802391811822248033),(24,9335115480016474161266),(25,391232577913118867024146456606),(26,1058469619772219438),(27,123709756555450),(29,824251650810216583),(31,12322888952684684238855),(33,583942155996585598118379497838247522975750),(34,6752219953050503348254),(35,126456119214177),(36,103371644061192990199832598),(37,492749472607353340171003205864823172988960),(38,2332724721747608004249684594130975),(41,70730240945603495507083379),(42,704545),(43,94018043199622),(44,106394770366084280834777120),(45,1085460978416574510),(49,123155504037921),(50,121510666264731),(51,1288055334098952214),(52,1085491218274828318),(53,62128917127200),(54,53332152680465),(55,8633724803123038052384),(56,131956496031856),(57,1085496718316118062),(58,119989577382466984753070152),(60,79724190687278),(62,14362820694),(63,264948488252807802602666590225),(64,3689560502618242146321),(67,2535548802670448782249523002073094),(68,100955857984391784306040843),(69,30226244885683269959802914),(75,1080966727187955758),(77,1925315),(78,1013430326776119455),(79,87420772114478),(80,131951999451169),(82,648596970684858415),(83,711647365468045359),(85,104580717184511244448808986),(86,569518309841624184261337342033),(87,96768164479022),(88,1008893737302343713),(89,131953677353057),(92,8671010148971480932398),(93,8670956120620299018355),(94,1761313),(104,131956429209688),(105,1490977),(109,76473192009125537338515503),(111,901329760961728956335557140556),(112,76472638728403264770089075),(114,1843382),(115,76473413581746696768422033),(122,3948053617577990176774),(123,1085493967053439072),(126,8892366574258851520558),(128,7932973744041330139274),(129,8080637785668265795699),(131,413),(133,14429708433),(134,824246153117778006),(136,202317723639905),(137,96768432128015),(138,69521499593432349992026158),(139,933921),(140,623994323614131752908215287838),(141,1085487363003785247),(143,34760417793609769295298591),(145,9298140897930449125408),(146,38883610500587131282834009228111503366),(149,12766200861178796326938),(150,15503450158),(151,68312389427989571186147442),(152,128657893703713),(157,131956093378672),(159,72543814029844845705822238),(164,6937123870436884031633703570169878),(171,9297978731511298220092),(173,132506252230838),(174,3724368744993824620562818228358145883599159310),(175,626470506329990310133056618611),(177,1080990366688133217),(178,100616656707630),(179,111233499189736339107340305),(180,68010157901025561276571674),(185,100615985356846),(187,129205167022126),(188,1288114707726852110),(189,1288047087694594062),(190,1288047087694561294),(191,100616522227758),(192,716157013214765191),(193,1008913529519095841),(199,10551974509355578040334),(200,127004801294382),(201,1035951069262037025),(203,56630687907854),(204,92919940833326),(205,166042362306595),(206,76473450475234845865468019),(207,96768433111086),(208,1013396787844857872),(209,873792345753075846),(210,58830449360938),(211,124804368777350),(212,132503030800430),(213,873791246241448070),(214,76171182131329593450250374),(217,16175079629),(219,123709756686523),(220,481941791085092878),(221,1139543210299244725),(224,1053936882281431087),(225,161635054706694),(226,102815813951534),(227,127004935774254),(228,97318121644078),(230,97318390079534),(231,100616521916462),(232,97318256042030),(233,13355960682153648021546),(234,53331481591822),(235,139102986346675),(238,1139543212648169641),(247,309520072802662002024380063776),(248,10994520702001000833034),(249,10994736881380184383498),(250,102815948431406),(252,282280555275775397087943393303),(253,1085496717980688557),(255,1049465718582886446),(259,7157994304219489812526),(262,6899902023371278147630),(267,76473192009122788559372335),(269,1139543212648005808),(272,1040428282355720238),(274,747804643539458836346993467398),(275,1080950779504500769),(279,1139543212312338478),(289,7158183480145401430062),(290,9335137998562622144688),(291,307043890308155357140560953378),(293,765704855117422638),(294,7158129427602614665262),(295,563013182924087356),(296,8670987648018592907310),(297,15054128499942016950304),(302,1761432),(304,810744701494034478),(305,1013430323353092143),(308,8855473039376483287072),(309,1085460978416599086),(311,87421241925678),(312,7018293122932747845498288541982746),(318,168229171781650),(319,846779545893888046),(321,8892317015968769466414),(323,102816485367922),(324,66195846802871445372493870),(326,102816619585650),(327,8855504637149830373548),(328,102816350888050),(329,819754100241612915),(332,1892547),(334,842273747041992855),(335,3691708067332390294966706461261856),(336,104584702257691367991140371),(345,3172993115710965235718),(347,3858494481121347203474229389441787535135268870),(348,1085468126920122414),(349,842273746303737902),(350,481941791085092944),(351,1139534415480955025),(356,12282019937),(364,7158178970497050525742),(366,70730425426549530570383374),(372,6936818037214422122542),(373,8633918497493259206703),(374,579414578187585191953046585391),(377,1040428280677720110),(380,1139534413803511961),(381,1035951070201561121),(382,76473598062698233685508211),(383,1288079523354763275),(384,8892371099301103083566),(389,62128916914208),(393,557135886064202096774431907871),(394,87421510361134),(397,4612203994514123972650),(398,14429708334),(399,116561924391106),(400,4612203991214515216415),(401,8670951602178875449390),(402,1058449279075696686),(407,1058448728715903022),(408,8560329705973458714759),(410,139104395993233),(411,851283145722757166),(412,8633923006042299793455),(413,12215115822),(415,623994626214584608231733461038),(416,9335137998013403193390),(417,8892141388778314014750),(418,1053962721878499375),(419,12550840467),(422,1085460428459401262),(423,1085494515199189038),(424,8080516178031087247406),(425,8486511180838037700742),(426,1139543212648317146),(428,66195846811884692343840814),(431,842269897073451054),(433,109412398879118454434881627),(434,1080943079433035808),(436,1085466478256726062),(438,119860459298954),(439,128656552321162),(440,792726452881645614),(442,132503030603822),(446,581890458266155952502844833838),(447,8892393609601316421777),(448,12683968544),(449,34155843964615892427595790),(450,98968060395688),(451,819752442114867231),(453,10671448110),(455,203417369485362),(457,4169414546461900931103),(458,9298240006267967332398),(459,129205704024110),(460,1085496714423746606),(462,72544183289055314472419360),(463,183623408467982),(465,7158178967747667476526),(466,58639839069339031471800366),(467,2332732150294759442171190384525343),(472,8634058098082430205982),(473,1892466),(474,87421241876526),(475,2089335806503787954629580826001414),(476,1855545175393435665),(477,594254743876049161220111196174),(478,14315123814493904920648),(479,126999700627539),(480,1085458779393286190),(481,58830448975883),(485,132503030833198),(486,7464798313451421424918608594346016),(494,1139534413803470993),(495,111829881547431942942285874),(496,12470404365078758055954),(497,2312442312143882537840047045541906),(498,15033630753),(500,842273747646120104),(501,554655776368823889530309689377),(504,1085491218274721838),(507,8855491124144945102947),(514,1080990366620311584),(519,104580385368306145383096346),(520,1139539910891774067),(521,123708078497937),(525,98967590625448),(526,1540279456911474758),(527,1540279456911474710),(531,120410080870554),(532,100615985488010),(535,9335137998015349604466),(537,1058448727105191982),(550,1085484072456175761),(552,307043588298061411508531421216),(555,916151799441246122774821748752),(559,43985163116575),(562,1558295504352788506),(572,986391135013650600),(586,1139543211574403187),(591,1139543211977056371),(592,1751926095852224527),(594,132506252230809),(595,15101288602),(596,563013731606028348),(597,193520556802121),(598,69521278372114504304230430),(599,1139534413803233425),(600,1823976541990764550),(606,1841990940500246534),(609,134702188298408),(610,1139534415481421978),(619,166029410197518),(625,72846082621489861283414185),(626,1859767),(627,15705333875),(633,98967590600871),(636,12214747222),(642,1008926173902356513),(646,8670987639222432776239),(652,123709756555451),(657,76171219020333934464827560),(685,72846082657523057020125360),(686,8892344040315849678878),(689,623992510004023387682637668382),(690,7583899681),(692,12282224787),(698,202317723639856),(703,14315236406130769149984),(708,950359589014364275),(709,1842027226464641058),(713,70730646931578211273465906),(715,1035907085977788447),(716,16443400306),(717,70730204047595803461214239),(718,15235440754),(719,15235178610),(720,14161436786),(721,9335115471219240435867),(725,170160293181962034983775755310433935966214),(731,4575283464424082759714),(732,131956429471926),(733,1666400589322141746),(735,86871620321313),(736,1499250),(740,126458199982195),(748,819681523614875679),(755,76473450416684750496833712),(762,432),(763,1751918947952836614),(765,4169446102449846444119),(768,1787984033285242952),(770,224856839127074),(772,3514655),(779,59380809293866),(781,11878760480),(784,13208386732862775025751),(785,1892385),(786,13356005721448724906026),(788,1837523629186318408),(789,3547423),(792,3350817),(794,4132561623149539852322),(796,17531121683048928624328710),(797,31133529415584817518624778),(799,3186983),(801,109415904228889360551731242),(802,3186987),(804,3350827),(805,2213825487468602064910),(806,3481903),(808,3547439),(810,68727195058258),(811,3186995),(815,1053941280395296874),(817,15436898419),(823,8855491084563197567006),(825,3547457),(829,1072086298937728802744458010638),(832,1837530777085706321),(834,12619077197077225750535),(837,3318099),(840,50032745693198),(841,3514703),(849,3514711),(850,2140052014824209596422),(852,3514715),(853,1085454381278830623),(855,711649014735487006),(859,3514721),(860,986403780672577675),(862,1035908187906162790),(863,107212987293711),(864,1080944184179867760),(868,3449191),(870,819734304602423328),(874,409868250168680467),(875,3416427),(876,3481963),(883,139102919286962),(884,17594266632214),(885,1135030262003892257),(888,3449203),(891,7342497225312351914061631659786246),(892,15705358563),(901,7158178972145177116786),(903,563012082741289048),(904,94018915745931),(906,420),(907,424),(908,58639839069354975732777094),(912,1103499570611110003),(913,15906463915),(928,83572682735750),(954,1139540462795399282),(960,76171182131347189529133243),(961,71031291804385585078034547),(968,15101198429),(969,25840670990362),(972,981864992377716826),(974,1008886590141939808),(977,58830046847058),(979,70730241085215083955568755),(983,4026925088),(987,1135006073687965820),(989,2312442312143882537840047045541915),(997,6899902032168378056819),(998,9298244509318174343337),(999,1053963273782313164),(1001,1139540462862540915),(1042,1139543209493766259),(1052,124807120380038),(1060,1135039055345377392),(1070,1139540460714754163),(1075,76473413581726354863652979),(1081,626470505739608931382236455027),(1084,8080637777418975797363),(1086,842273747041992818),(1088,626468390340871114055342456947),(1091,1103481976277581939),(1108,1053962170175938590),(1111,3481959),(1112,517972787932479526),(1113,70730646661362233630933022),(1114,9334894774494520754291),(1115,62129386676241),(1116,1035914782559707169),(1118,8080637785666051260531),(1119,428),(1121,15839617219),(1123,17594266599438),(1124,11142315338119512449038),(1125,123155906691105),(1127,53332488683552),(1129,416),(1132,131956428898385),(1133,1139543212648317130),(1135,139100771729562),(1139,963850593868234838),(1141,3481935),(1143,2951812344557387202574),(1147,1134987379708313724),(1150,1666451723256750181),(1151,63779392733266),(1152,9335137998015349260457),(1157,123159665098841),(1163,842260551895662682),(1175,68727195140188),(1176,8633787858466026315806),(1178,8634112177563386011744),(1186,118207299010694),(1187,87421510361227),(1193,1134993975368638494),(1196,1761394),(1198,1666400589322010674),(1200,129207784136843),(1201,129207784038539),(1202,1139543212648317098),(1204,517973337956999210),(1205,8486484121854327742506),(1206,990912328639144083),(1213,436899196801646618),(1223,131951059410991),(1227,1053942375611326506),(1228,100953940049995807582715918),(1229,1504255606821888014),(1230,563003285842886688),(1232,1914056233065988110),(1233,62126433886240),(1235,1053962723422060682),(1240,1139544861244612796),(1242,8634062613231090950282),(1243,10671538191),(1244,106394770266968808303108128),(1245,62128917250080),(1247,563003285842837578),(1251,96768432914478),(1252,56630755123222),(1254,139100771664031),(1255,1139540460647653546),(1257,1585329197751697440),(1258,716157013214765195),(1261,193520556646432),(1262,827016490278295077665666449422),(1264,1053962721878532243),(1265,1504246260704862239),(1266,1585320401255899168),(1270,15101263953),(1274,15100256345),(1278,87420772081710),(1284,517970588104065111),(1286,139103321907373),(1289,76171219020333936411238600),(1290,12322934004627232448586),(1298,8154397733217776050312),(1301,100066161713167),(1306,120402764980251),(1325,1058449279075737739),(1330,1504242962169978911),(1334,8634112174271494750222),(1337,13355960682703672369243),(1340,100067639132328),(1345,100615985512595),(1351,100615985504398),(1353,6973711533054597242971),(1360,13577366650331427610672),(1362,1747451634289860642),(1364,13429788193594314203180),(1365,1819509228327788578),(1366,986403780672577695),(1368,102816485294234),(1370,1666400589322141778),(1372,120409141239978),(1374,12765664862997775466522),(1377,93469629595694),(1378,14315231909132372639788),(1382,12550660238),(1384,1058470171877130378),(1387,103366643761299),(1394,106665245892767),(1402,1058448727910498350),(1404,63779392602162),(1410,107212048482320),(1413,12323438472114914017294),(1415,111834936455214295537082418),(1417,916146359274931756155043266610),(1419,86871082655759),(1420,1504258906229702670),(1421,199027308847139),(1422,25840670990358),(1424,12550660246),(1434,711653962940539014),(1437,1035914781552861214),(1438,810742502202261534),(1440,111230030553349177599197214),(1441,9298244509318241452204),(1442,100615985512601),(1443,986399381686542483),(1450,139102919286954),(1457,1053968768856645731),(1458,9335151511563211866284),(1468,168229171781655),(1470,1585320401323089952),(1475,120960977617083),(1478,9298140884736309698590),(1480,76171219020333935337275560),(1481,123159664853081),(1482,104580717454776701725368346),(1484,1135035763588563019),(1489,963857188186169374),(1490,824245599737683998),(1491,12322888959833321889823),(1497,131953609941073),(1498,343),(1501,109415830275258438956933162),(1504,87421443252359),(1510,13208386729564038815782),(1519,123157584019542),(1527,100615917846558),(1531,123155906756641),(1533,842273747042099354),(1534,12618090917005437362198),(1538,1139540463198101692),(1540,124806650757288),(1545,8634089657373004750986),(1550,1058466323049701515),(1558,86871284777103),(1562,1139513522210095258),(1563,1080950779504091151),(1565,1008926170479853643),(1566,1540287703315832914),(1571,1035926881885814886),(1573,12618608874393092939858),(1582,121504424419388),(1584,1013396787845799966),(1585,4169428079254102736910),(1588,1504261105521393678),(1592,10552357344461029892122),(1593,819734299166367770),(1598,481918149437284378),(1600,10671562899),(1606,981863889644036127),(1612,11806735941475158581280),(1616,886435798775263908915116384346),(1619,76473450479738995181224081),(1634,12987070839973862924320),(1644,508960089575907360),(1657,1080962878159519856),(1659,9298244509318241558704),(1660,9298212975316300472413),(1667,8670956114573656211590),(1669,981883686357368922),(1670,1080990361923018823),(1680,1058470170803527819),(1683,1080950778497736734),(1702,7158178974346951868550),(1704,9298212923639857995875),(1707,1080987070233444441),(1710,12322934004627232448526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577041 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2c1f584a50e81 0x34c0b9800f0ad2 0xf92017c0090006 0x1ee09b8039968a) (w 0x143416e84350159 0x64c58c819706ae 0x4cc03b83530132 0x1ec02a8b45151e)) (q (w 0x22fc34980d30ad2 0x188c004407b8cc6 0xbc00183e500f6 0xbc463e407b8012) (w 0x14343a387571192 0x1dc02e812106da 0x1240748189030a 0x22fc2fa86a30ca2))) (q (q (w 0x129400180550cc6 0x1ec01b800f0366 0x34c2e2802f0012 0xcec00140098012) (w 0x4dc5da8028805f 0x1c92014c0090006 0x41c30987e1003a 0xe7a00ec5f50ca2)) (q (w 0xef41ed84590942 0x242c1938b7d083a 0x276c00e810b00fa 0x22fc35888eb0d46) (w 0x1e143ee81070e2e 0xa7a00ec7df0fc2 0x1f448587ed064e 0x7422a89590052)))) (q (q (q (w 0x1f7c01780090006 0x1702001c7e501ca 0x241d980030012 0xb22001c009022e) (w 0xc40887d90016 0xc0c182809c8013 0xc00f876b0012 0x20a44fa892e803b)) (q (w 0x17041aa85411412 0x206c00483071186 0x7440685c700fa 0x26001800f0fb2) (w 0x65c03b84290311 0x2034004881d06ba 0x1dac2e3807d003a 0x206c3ec8011003e))) (q (q (w 0xe00182990006 0x5e43574009855e 0xe52007c0030f96 0xc0bb866316aa) (w 0xc0bb8b54803b 0x5dc0a082d0803f 0x167c1ca40298006 0xc00e8029003e)) (q (w 0x7e4438b64803b 0x1b9c24c81d710cd 0x7d400e800305ce 0x2d5400140298006) (w 0xc6c3f240298052 0x212447f402f8fda 0x269c1e8802f07ee 0x71400187e70282))))) (q (q (q (q (w 0x2ae2017c00303c2 0x1f9c017815705a6 0x188417d402f8006 0xa401787e8806f) (w 0x16244d34029803a 0xc55882d1041a 0x17618d877e805f 0xa03dc2810005)) (q (w 0xa1c001407d850a 0x2761708002810b 0xa054c2df0005 0x5dc00140ad8406) (w 0x3363858002816b 0xa06cc14f0005 0x50400140e3829a 0x3c60a5800281df))) (q (q (w 0xa082c1470005 0xb0c0014117858e 0x4ce09e8002824f 0xa09ac1350005) (w 0x4e400141378286 0x4f616580028273 0xa0a0c2cf0005 0xb9c0014143859a)) (q (w 0x51e1688002828b 0x9f20a5c00903e5 0x240f8414d8012 0x5461468002829f) (w 0xa0a9c1f50005 0xa440014159838a 0x5b6145800282d7 0xa0b7c2c10005)))) (q (q (q (w 0xb8c001417785ca 0x64e162800282f3 0xa0d7c9170005 0x2a4c00141b3959a) (w 0x7164b68002837b 0xa0e5cad70005 0x1ae400141d78f02 0x79e106800283c7)) (q (w 0x18e20f4c2170005 0x90c00141eb8012 0x7ce128800283e3 0x2de20fac4110005) (w 0x2bd400141f78012 0x8065c3800283fb 0xa101c3e90005 0x2d1c0014205983a))) (q (q (w 0x82e61a80028413 0xa106c27f0005 0x21e400142138512 0x40e0818002842f) (w 0xa10cc7190005 0x20e4001421d8576 0x88e16c8002843f 0xa115cae50005)) (q (w 0x2403f422d85d2 0x8c6175800280ff 0xa11dc2ed0005 0x348400142438646) (w 0x94643e80028493 0xa12fc3250005 0x27840014265865e 0x9b614e800284cf)))))) (q (q (q (q (q (w 0xa13ac4790005 0x273c00140db81b6 0x9ee19b800284ef 0xa13ec9cd0005) (w 0x25c001427f8672 0xa0619f8002812f 0xa142c3410005 0x2fec0014287868a)) (q (w 0xa2e3c180028513 0xa146ca5b0005 0x1b9c0014291955a 0xa5e1a88002852b) (w 0xa14dc3590005 0x7ec001429d8f96 0x4be097800283f7 0xa154c8b50005))) (q (q (w 0x146400142ab86be 0xac61be8002855f 0xa15ac0090d49 0x2e400142bb872a) (w 0xb0655880028173 0xa161c3970005 0x3f400142c58746 0xb1e1d2800281fb)) (q (w 0xa0dbc1b70005 0x353400142cb9642 0xb3e17c8002859b 0xa168c3470005) (w 0x2437b42d58866 0xe46f80028013 0x83e10782110f5d 0x30c0628b630b29)))) (q (q (q (w 0x7ae10781ea85af 0x1b643f686250fcd 0x7241b8420f8e2e 0xa44ac85b885b3) (w 0x1c0ac80528053 0x2e4c09f42dd82c6 0xab407480ff0dd2 0xb7409081170b8e)) (q (w 0x3fe2e0816302fe 0x214c428862117bd 0x170438b88af027f 0xa404b801d01fe) (w 0x5ec46c804481ff 0x17d4315807700f2 0x5fc02981211586 0x4fc0b18005000e))) (q (q (w 0x170404b8717115e 0x11600e802901fe 0x1bac169824f0b81 0x3bc04b82950286) (w 0x3fc310815081ff 0x1c5c4578131012e 0xa402282fb00aa 0x10d4625401d803a)) (q (w 0x179c23840298fb6 0x125420d836f0352 0x1160ac80b5013a 0x14842138a13063d) (w 0x2a420d81a90502 0x56405a89a707ce 0x3fe07e8143008a 0x4fe5b18ab50fd9))))) (q (q (q (q (w 0x22fc35180ff0051 0x743ef89a707a2 0x47207fc0b502b2 0x1d14080803d088a) (w 0x3fa01ec87302b2 0x2ed401440ff81de 0x4bc080c3d10fbe 0x2d437c80ff12b2)) (q (w 0x26d416240ff81de 0x2d407f811702b2 0xa4c0b7803c823b 0x45c0ac80070f4e) (w 0x354443a403d816a 0x1bc42ca803d0b4e 0x269c1e8871515f2 0x56405a801d023a))) (q (q (w 0xf607f811704f2 0xf44d389590201 0x2d40ac80ff022e 0xb4c30d829a807b) (w 0x113207fc13d028e 0x67c0ec8a250926 0x3741b48013038a 0x97c14e82c1185a)) (q (w 0x3f407f80ef05aa 0x51a06ec03d003a 0x1674124410181de 0x6641588d07040a) (w 0xda41c2819f049a 0x374080808502d6 0x37601e801d01fa 0x37401e80ef005d)))) (q (q (q (w 0x1842d081e2805f 0x67c4e381990356 0x2140b58369070a 0x3f401e802f01fe) (w 0x9d2017c0d3003a 0x1e9a01ec0b50572 0x564022836f0412 0xa240cf4061892a)) (q (w 0xf411785c700c2 0x148c0b282ac810b 0x1e9c0b6826701bb 0xf40a981590b8e) (w 0x16ec42c40fd810a 0x67c0e78279126a 0x1bc404280fd028e 0x50a07ec03d0e2a))) (q (q (w 0xf2c0d482030702 0x3f62e080fd04aa 0x2141e886550dd5 0xa0c1ba84db134e) (w 0x4c45fb88cb05f6 0x7401e85c101fa 0xb4c09e401d805e 0x76077801c805f)) (q (w 0xb14042c07d10cd 0x7cc0a2814302a6 0x3fe00e81e70cc6 0x54c07f8007003d) (w 0x198c0f981450286 0x50207fc01d03ce 0x3fe07f8101828a 0x1fb208ec1570fd1))))))) (q (q (q (q (q (q (w 0x1f9c4b587e90a86 0x3fc15d81e1025f 0x5020abc01d0cc6 0x5ae3f3811d05a6) (w 0x3fc0ab86630576 0x274c0de87dc81ff 0x1c920abc1070d62 0xb1c11683b905b2)) (q (w 0x743f4810702ae 0x17ec11340ff81fe 0x15409882fb0a0a 0x1f7c05a801d01fe) (w 0x55e0ab87e88333 0x48a0ccc1990201 0x16427c41239766 0x28438782fa837b))) (q (q (w 0x3fc02a84350dd6 0x1f92050c7df0332 0x17541ce80ff9776 0x1b640f080b5025e) (w 0x7ca097c01d0e2e 0x7c09e419992c2 0x4bc15481570396 0x7405086630332)) (q (w 0xf32091c01d0246 0x41c37286b10a4a 0x1ac40de85d50fd2 0x4be091801d020e) (w 0x114421c897b03f1 0x1f9406887dd0256 0x22fc35485d50dd2 0x1ac08386e50222)))) (q (q (q (w 0x4bc09187e90eca 0x6f400e80a10242 0x7409181070d62 0x34665088468143) (w 0x48e33183d90332 0x2863ef80d30141 0x4ae0cc81e703e5 0x167c018806504c9)) (q (w 0x25942ab82850cc6 0x198c0954031816a 0x26742e781ee80cb 0x1fb43f087dd0257) (w 0x28401885250ada 0xac2018c7df003a 0x9ac0f98079043e 0x19401888cb00b6))) (q (q (w 0xc6050801d016a 0x3fc0f0814503e1 0x7438b86d90fce 0x20c0c7405b8062) (w 0x16c1ba87dd0e4a 0x742fa862b0142 0x1b7403a804a80b7 0x279429680df042a)) (q (w 0x24c40e989db06ba 0x1dcc3bb87790ede 0x1c5c35886d900b6 0x2842b6801d020e) (w 0x492025c5d50062 0x276c1ae89e50d0a 0x1f6c3c287e71216 0x1a8c34981070d62))))) (q (q (q (q (w 0xa43ee83d3117e 0x25643ed88bf0d46 0xc400e804b0eca 0x844324814e8053) (w 0x3fc17f82530952 0x1f843f387ed0b4e 0x1ac42fa862b0fba 0x1d9438b86d9020e)) (q (w 0x12e018801d0052 0x1b544df843507c5 0xd744f289db133a 0x1f843f387dd0fda) (w 0x1eea02dc1070d62 0x233c5be84ab13ca 0x1dbc5c683b10156 0x1aa4025805b0ee6))) (q (q (w 0xa408388bf0d62 0x34c3ef8031003a 0x6644b182d48053 0x170400e866303e6) (w 0x171c65040318052 0x12e04b8717115e 0x74c04486d503d5 0x1a4c2fa862b06ba)) (q (w 0x25c38b86d9117e 0x8a02dc1630032 0xd744e983ab086a 0x1ac4035805b04d2) (w 0x25c08888bf0d26 0x8e02581070dca 0x8c3bb862117dd 0x1c5c45785d5073a)))) (q (q (q (w 0x33e44e9404b812e 0x1ac402581190046 0x4c2011c097020e 0x25c0118055006e) (w 0x20d2011c717115e 0x1b4415403780de 0x10d4026404b8e5a 0xef41eb87a2809b)) (q (w 0x1b5425e85f70c52 0x2c6c4f282ff13b6 0x23f401b804b06ba 0x41c35885f50c56) (w 0x1c5437887170db2 0x12c5d184ac8097 0x11c00b80190b8e 0x7401180171196))) (q (q (w 0x1a4200bc0310052 0xbfc004808f0656 0x30ec08f80550daa 0x1e6c41e8853126a) (w 0x5c3b88851109a 0x17d438b862b0db2 0xa42e0801d0062 0x4c0bb820c8013)) (q (w 0x7619d8008802f 0x3f404b81630229 0x74004829701e2 0x4244fe818a8047) (w 0xd4a018c0470053 0xc4082813702e6 0x140c2e588fe8063 0x136c45783d91412)))))) (q (q (q (q (q (w 0x20f442987170b82 0x12e4168851064e 0xc7401180310486 0xf92011c01d0012) (w 0x7401180b1151e 0x52435e40098012 0x8e6098470803b 0x1b32018c16f10cd)) (q (w 0x1743bc405b87ba 0xc6c422405d8eee 0x2ba032c8431096 0x1ae5a1852303b6) (w 0x1dba032c065108d 0x1b63bb877903a6 0x1cf2037c0e50011 0x19bc30b4075895e))) (q (q (w 0x1e63bc877f0ede 0x1dea044c05b0fd1 0x4743f3405d80ba 0x2860a2813c811f) (w 0x21d2055c0bd0b91 0x12942df40b18642 0x1dc05740df87e2 0x51407385be815f)) (q (w 0xb6420d40e7859e 0x1dda07ec153058a 0x2c443740ff8ac6 0x502058c06517fa) (w 0x3c40cc411183c2 0x33cc1b187b6822b 0x4666858c470cbe 0x944166866312c5)))) (q (q (q (w 0x2401a82d504ca 0x1d0208ec0b500de 0x81c0d680a3057e 0x2401a80e301b2) (w 0x170201ac11d00de 0x1bc01a81990cc6 0x13940cc4035823a 0x1bc08e8035007a)) (q (w 0xf6057817c806b 0x1662057c5c700dd 0x8c39185e90fa6 0x269c004848d08e2) (w 0xabc004402382b2 0x1ec018815081b3 0xab4074803c8063 0x22fc30487af04aa))) (q (q (w 0x1bc0188002807b 0x9ea018c153006a 0xb4c01e816503a2 0x2e6408f85aa823b) (w 0x3b453684650752 0x2c41ec817502e2 0x22fc35486a300aa 0x19438b86d91636)) (q (w 0x2c638a86f111fa 0x17040f08097023a 0x1540bf803c823b 0x47405f82a1058a) (w 0x1824032814305a6 0x78445f86a90d46 0x1caa05fc06f0b82 0xebc536411d88ae))))) (q (q (q (q (w 0xa8405841258106 0x1a8c304806500aa 0x3fa032c8bf0d52 0xc405785c1017e) (w 0x2c601a806f01b2 0x80c16682d90239 0x1bc409280b104f2 0x2bc2e080ff0e2a)) (q (w 0xd40a981590062 0xc606c806f012e 0x73410140b18202 0x5fc16640bf8392) (w 0x47405f82ab033e 0x3fc0a38279024a 0x1c5437880b10b8e 0xd406c803104a2))) (q (q (w 0x51a018c06f012e 0xf2058ca0d0406 0x50c20d82d302ca 0xbf205fc1530416) (w 0x126c0ef85ed0af6 0x914271834d0056 0x5bc10182cd054e 0x1b405f807b06d2)) (q (w 0x1b6406f849f0046 0x2401885c10e2e 0x54c0f0803500de 0x744156402382b2) (w 0x1e9c06b816d01ba 0x1bc2e080af134e 0x148a015c15902a6 0x2fe0a9816503a2)))) (q (q (q (w 0x35e01e82d30285 0x21bc422811f1069 0x160c2a0896b0f52 0x171c03b8a6d0742) (w 0x1ec1b4838f00d6 0x1b405f80d704f2 0x7840a980230056 0x1bc438b86d901be)) (q (w 0x2401885c10e2a 0x2e42011c03500de 0xae16987af04aa 0x8c15c80b10282) (w 0x2401880df006a 0xa3c602402380de 0x64c0a9803500de 0x1ba2018c0090046))) (q (q (w 0x1ae09080e901ce 0xab40bf81d10445 0x1b64036806b0163 0x1bc08b81e10e2e) (w 0xc40048023006a 0xab2018c06f0b82 0x8a035c6e901d2 0x3a405840d781de)) (q (w 0x35c05780650dd2 0x45c0f0812100ba 0xd403780970046 0xc603785c10062) (w 0x12344d887210f9d 0x64c01a800901c6 0x178c2ad405d8046 0x91406782a30b6a)))))))) (q (q (q (q (q (q (q (w 0x5fc0e884f3058a 0x1ba407482ad02ca 0x17438b86d900da 0x7840908035093e) (w 0x37c0c9811702a6 0x2401885c70b82 0x3fa02ec06f0046 0x17405f80d700d6)) (q (w 0xc406f85c10b8e 0x1bc01a8009022e 0x219a018c0230242 0x8c050807b024e) (w 0x1bc50680350062 0x17603785c10012 0x5ea032c5c701fd 0x1ebc12a80650226))) (q (q (w 0x48401788bf0c12 0x17406b80310046 0x16fa017c06f006a 0x4640d5824b0076) (w 0x1bc0aa80a902f2 0x8c0998139006a 0xc406b802f027a 0xbe38b86d900ba)) (q (w 0x18240bd80771585 0x254c459403b917e 0x484153803a80cb 0x9e403280230062) (w 0x1bc01a805d005e 0x2af44ae8b9880d7 0x15407780d10246 0xbc13c806b017a)))) (q (q (q (w 0x1c5435488af0de2 0x8c09088bf0e2e 0x1bc2e0805d006a 0x2cf4279803c805f) (w 0x283409e82d3013a 0x4f415c802a807b 0xbc06f82b9007a 0x2403780350062)) (q (w 0x5b41b4824c8013 0xc4017800900f6 0xb12004c02300de 0x240378029043a) (w 0x2b0a015c1470047 0xb341da809f054a 0x1bc01480230056 0x9c447340238012))) (q (q (w 0x22fc3548173035e 0x4840828137022a 0x1bc2e086630046 0x432004c009063a) (w 0x760748109003a 0x8e00485c30b71 0x50c1698089011d 0x1cd2014c02304ca)) (q (w 0x3f4646873b0642 0xc03c818d0152 0x1f6c0a187a70052 0x5640f080090b86) (w 0xd84258400384ca 0xb4c02d808e8053 0xc011807104ca 0x241d980d30286))))) (q (q (q (q (w 0xd5c1074003828e 0x7a011c2090276 0x21405a816f02a6 0x7e05a816f02a6) (w 0x1f7c02c80230f4d 0x22fc35b85c30fb6 0x5640b7801f01ca 0x2400181e1016a)) (q (w 0xecc004401f81a6 0x724616401f803e 0x2400b82210047 0x7c14e82c105aa) (w 0xae287819e802f 0xb0412f80130452 0x7c00b82bb053a 0x72411040138012))) (q (q (w 0xa7400380a30026 0x7c00482d503ce 0xaa416083848027 0x7c001816b002f) (w 0x8c56140138026 0x6c40e382210526 0x7c00180090026 0x1f32001c0090766)) (q (w 0x170c3d340138352 0x7e05a81590012 0x2d400980a90835 0xc004804502a6) (w 0xc0420d402382a6 0xbe0a9820b0b86 0x1f6c018c59b0fd9 0x1d9401180358b86)))) (q (q (q (w 0x2d4273802f0286 0xcc2011c0090006 0x265c3ee402f8a3a 0x18426185eb0a82) (w 0xc00485c30602 0x2d4273815303c2 0x1c7a01ec02302de 0x1de43b78b8d00fe)) (q (w 0x56c018875f0ee2 0x170c3ed81910782 0x106c03e801f058a 0x54c00480030026) (w 0x4e05a803d0046 0xc0416282d10835 0x37c465837505e6 0x54c2738013017a))) (q (q (w 0x4e0018009016a 0xe1200bc017028d 0xd3c13282c100e6 0x7e00980090006) (w 0x33da011c013028d 0x504160836903fe 0x24009834f002e 0xecc001801f0046)) (q (w 0x5a42dc40038012 0x48400485c30eca 0x170c00440138006 0x7c5ca87da803f) (w 0x48445f86a90026 0x34c05a80138006 0xf663987648047 0x38c16281910782)))))) (q (q (q (q (q (w 0x8c00181210012 0xb140c8802e808b 0x106c00481390376 0x54c00485c30602) (w 0xc05a84e70046 0x1f6c0188764805f 0x2d4022802f003e 0xdd417982c4803f)) (q (w 0x7c06f88cb0272 0xecc00180090046 0x3bc001401f8012 0xbe28781fc8047) (w 0x4843b2850f0075 0xc00f80230332 0x3022009c0130012 0xaa44b2855704ee))) (q (q (w 0x8c01581988063 0xae0048003003e 0xac1ba8b35005d 0x2400180230332) (w 0x31c43b2402b8026 0x9e458786f30c56 0x30243ed80a9027a 0x2e40c883990b86)) (q (w 0x66426c80310056 0xd3c00181210046 0x8e004801f0026 0xae0f8809d04c1) (w 0x84c017c3750079 0x7c00980030242 0xaa4017802a8063 0x4c1a780030242)))) (q (q (q (w 0x1d92001c009003e 0x8c0188003006a 0x241d980d30012 0x22001c0090b8a) (w 0x1d12001c003025a 0x101400140099902 0x38200fc0d30027 0x57c6534023828a)) (q (w 0x1ebc33482551932 0xb4c3318003020e 0x7e00f855710ba 0x217416985b70f5d) (w 0x25a40d2854106ee 0x8cc010402b8baa 0x9c07a402f8472 0x1bc411a88c705ae))) (q (q (w 0xbc28487e70e2a 0x22bc5b185f50fc2 0xac2ec87e50e2e 0x1e143f28b630fce) (w 0x7e00f87650006 0x6fc1bb85f71589 0x19341208969034a 0x144532402f8e2e)) (q (w 0xc63f0863b0a02 0xc4120804f0295 0x191432b814d0b22 0x840608257154a) (w 0x1e1429288c702f6 0x1a4c30485f50fc2 0x1bc438b864d117e 0x1fb42d38a2b0e2a))))) (q (q (q (q (w 0xc600187e50eca 0x32c15a4035803e 0x6fc01388b08077 0x231c0bd83c30076) (w 0x1bc42c888bf0c12 0x1f9c515803b8e2a 0x4fc3f68b630b4e 0x1bc43c287e50eca)) (q (w 0xc01a803d8e2a 0x22e407b401f803e 0x7e055801e806b 0x8f2022c9a10e2d) (w 0x86c0f082551456 0x1934018809d12ca 0x7c33180030e2e 0xb5c31d40138026))) (q (q (w 0x8fc46381ed03ca 0x1bc438b864d008a 0x1f943f08a2b0e2a 0x142200fc7e70eca) (w 0xf0c258863b004e 0x1824463817b05ae 0x1bc438b88af117e 0x8d412340318e2a)) (q (w 0x2aac0188051846e 0xf42ea801f04ae 0x1f943b28b630fce 0xc00987850fc2) (w 0x1e4c3b2401381a6 0x236c0c985a2803f 0xc61aa89650aae 0xc0098121003d)))) (q (q (q (w 0x3d42db86428027 0x2df402684750fba 0x3b425787df03aa 0x17542e187db0e8a) (w 0x1e140408725118e 0xc2fa87e10042 0x1adc0bd81210182 0x22fc46386d70c12)) (q (w 0x1f9c3b2801311a6 0x1f843c28382803f 0x7a010c7e90006 0x29e200fc0031456) (w 0xe1c480821b013a 0xc515802103ea 0x4e009801f0eca 0x176200fc0f50481))) (q (q (w 0x1f843c282530b16 0x1fb445f86b70eca 0x8407287de8043 0x1714009c0130006) (w 0x30409482b28043 0x1662e38012807b 0x1b9412d85750725 0xe9c438405b820e)) (q (w 0x218c42a88371aae 0x17d4328819b00b6 0x17601080590006 0x21c408f8d0d02b9) (w 0x30402d8863106e 0x1a4c0498b1d0f26 0x17d4328819b117e 0x84292800300b2))))))) (q (q (q (q (q (q (w 0x1dec5d289ba80b3 0xca030c0590026 0x1db459d873d18c2 0x843bb85c70a2a) (w 0xc009877b04b6 0xce02c80610ee2 0x17d4328819b00b5 0x12bc3ac40598006)) (q (w 0xee01d88fe80b7 0x21c41dd805b1092 0x30dc43b85c507ee 0x17402c88630f5a) (w 0x16601980030026 0x1dec3b88d2719b1 0x68202dc00300b2 0x1a4c372873d02ce))) (q (q (w 0x17d445f81070ca2 0x1dec019877900b6 0x7a019c00300b2 0x7e552863f0386) (w 0x2a94258863f0449 0x164202cc4d71556 0x53453282410a56 0x7c32b8027004a)) (q (w 0x52c120401f954a 0x19140008025004f 0x95c0608aa500b2 0x22fc349801e8003) (w 0x194426b87150de2 0x257200fc0930bea 0x23404380c9018e 0x1c5437886e9118e)))) (q (q (q (w 0x30c0628af8804b 0x774101814280b3 0x23bc32583a105a6 0x57c1ab81e104aa) (w 0xc46d89650062 0x22a02dc35503f6 0x3ac021405d8b52 0x1e4c45f811f01da)) (q (w 0x171c41d8327163a 0x16c43a886b0f6a 0x149400186630126 0x186101820a8087) (w 0x8401980430025 0x14e00280528087 0x1e4c09080db008e 0x3d419588b080d7))) (q (q (w 0xf0c12b802f0c76 0x214449a867b005f 0x135c035884d10a6 0x3042fa86510126) (w 0x210a035cb1d0f26 0x1742c9803d1626 0x7a413c838f0cf6 0x7544ed80050032)) (q (w 0x1bc445f86b7008e 0x24c26b8b1d0e2a 0x1e4c09085f50ca2 0x51408881d28033) (w 0x644298851107a 0x48446986d700d6 0xd5c58540198f26 0x123444088bd0806))))) (q (q (q (q (w 0x1ae24f819d098a 0x216c04083350e65 0x17d4328809309ae 0x20d4539882a80db) (w 0x3b4014884480df 0x2aa4037811f174e 0x95c55586050dc2 0x1b5c45f86930cf6)) (q (w 0x194404984d711a6 0x2c743c980c10bea 0x171c4cc88fd0006 0x36c00c806b00da) (w 0x1c5437888bf0d26 0x15b43c981210126 0x136c01740198006 0x21d4435887b0cf6))) (q (q (w 0x1e4c26b80c10032 0x19442b68093163a 0x4c02180030bea 0x19ea00cc0210066) (w 0x194426b885b0002 0x304193815c8003 0xff431a892e8053 0x5344ae83e10612)) (q (w 0x2aac552868b0cae 0x194426b867b04ae 0xbc2e3882e805f 0x1bc445f86930052) (w 0x194404984d70e2a 0x2c743c980c10bea 0x18ec32280268053 0x135c33d8257154a)))) (q (q (q (w 0xcac15a40278ca2 0x13b4275838f0a06 0x401482ff004e 0x2c743c984d70182) (w 0x22fc304856d0126 0x1bc436485f50ca2 0x629280030e2a 0x164420c84ff0ba5)) (q (w 0xbc120814d12ba 0x2a94094804f0cae 0x18240bd867b004e 0x41c37d8651117e) (w 0x1642fa87150de2 0x7c33d4025804a 0x24c26b885b10de 0x1e4c06085f50ca2))) (q (q (w 0x136c01d401f963a 0x17d432884d7004a 0x6fc15a40258b4e 0x217c1c78bcd0786) (w 0x7c01284ed09d6 0x1e4c26b80c10b4e 0x17d43288093163a 0x438a86f10d92)) (q (w 0x4c00180210032 0xd0a000c0330ada 0x57c58b827300c2 0x4c018835500b6) (w 0x198c0fd80030002 0x1cf200cc0330042 0x181412987710aba 0x1d7c12b82590e3e)))))) (q (q (q (q (q (w 0x94c3b8401f8ee6 0xb6c39e84a50c0a 0x643bf801f0f5e 0x1d7c01988bf0d6e) (w 0x6600080030ee6 0x12343b88ba5119d 0x23fc1e887cf08ea 0x17200fc7771262)) (q (w 0x1dc2012c9db03aa 0x96438f802500ea 0x22fc35b87730ebe 0x640198495003e) (w 0xc00980010042 0x11d44678770804b 0xb4c2e785ed1362 0x7c2d280250f5e))) (q (q (w 0x40108013092a 0x2fba00fc0330032 0x4c00f88a9032e 0x401087770032) (w 0x173411c8bcc803f 0x9e403d88b30056 0x1ebc169882504fe 0xcc3bf801f00a2)) (q (w 0x24c43bc80130ebe 0xc00c87150d92 0x4e00080210eee 0x32c0a686570afd) (w 0x17542d3806511fe 0x1ddc00c89310026 0x43af87730042 0x3bc01140018006)))) (q (q (q (w 0x405e82af17ee 0x171406980008027 0x125c0eb82868033 0x65c1ab8471117a) (w 0x2f417d80ef0126 0x129a00fc66300aa 0x4c00f802181de 0x7e00180190002)) (q (w 0x23f417d811f0a09 0x2f402a87150de2 0x1d5415b874c8047 0x1a8c349804901da) (w 0x1bc447e88bf0d52 0x9605e80550e2a 0x104c2cb811f13b9 0x2f438a86f111fa))) (q (q (w 0x22fc3498093004a 0x17d4328819b0046 0x64001801f00aa 0x58405b401f8002) (w 0x1c1048041014e 0x11c445e8103084e 0x117c0cb83a106ae 0xc9c05e8bf701de)) (q (w 0xc157809300aa 0x7c3558019006a 0xc4c01140258002 0x117c32883a109ae) (w 0x24c012811b0bea 0x6400f8035064e 0x7e00080550006 0xf443bf8c5d0401))))) (q (q (q (q (w 0x12b461e82ef0026 0x1a8c3b880bd086a 0x7c00c8777117e 0x2a82009c00100aa) (w 0x18c431786010d02 0x2be40fb841e8047 0x195c011843107aa 0x1b9445f86a30c5a)) (q (w 0x1dfc4a98195020e 0x15945a088b7095e 0x12ec3b9873d0a2a 0x41c372825b0026) (w 0x402a80030ef6 0x1a400f80190eee 0xa72000c01f0026 0xb405240138346))) (q (q (w 0x70200cc187030a 0x8c414e8293036a 0x8e04c8186803f 0x23dc3608cc50f39) (w 0xc2c3ef40258f32 0x2152013c0030fd2 0x3ec4ea40298166 0x214c0b3874f0e5e)) (q (w 0xb4c10c828d0616 0x268c34986510dca 0xc45f85f5020e 0x9c01480270002) (w 0x11416981108053 0x6044c7807706ca 0xc01481090316 0xd4a014c0270002)))) (q (q (q (w 0x4d4014402b8b8a 0xe406980298002 0xa60148001026a 0xbe000828b0025) (w 0x414e87110025 0x62004c0010012 0xc00287451782 0x171c004c0090002)) (q (w 0xc6541802a8027 0x266c39581970e65 0x1dc45f86930b8a 0x60445e818b06ae) (w 0x2ec01880070212 0x1e00480010026 0x22009cb451371 0x13941aa40318592))) (q (q (w 0x60445f86b70026 0x400380310212 0x1d3a003c0090052 0x240008007168a) (w 0x3ec164874e800f 0x171c3d382170316 0xc1438053050e 0x4e00380090002)) (q (w 0x17142e380470095 0x1cb41ef872a8053 0x1bc401b83ad0e66 0x1a4c4cc804b0e2a) (w 0x9e403b85c7117e 0x4240c082310316 0xc2e28029000a 0x2400380130002))))))))) (q (q (q (q (q (q (w 0x4e0798744800f 0x1e0008135000d 0xa72014c09500c5 0xa4015403180be) (w 0xb40048a83168a 0x40038185030e 0x7a003c001026a 0x68c0a340098062)) (q (w 0xba015c2cd0053 0x4e00082cb0026 0x15a401580ad04d9 0x4e00082cb0026) (w 0x97408780090315 0xae00180130002 0x340c280d50461 0x4c01580030002))) (q (q (w 0x12407482ca801b 0x1a8c3a585c504c6 0x171c3a08947117e 0xc0008007001a) (w 0x1e000800d1506 0x8c00280190005 0x22002c001000e 0x32040c280f9005e)) (q (w 0xc0008b45030e 0x68c5684005800a 0x12003c105034e 0x1a000c001026a) (w 0x42e0400581e2 0x260008958800f 0x1d12006c0010765 0x1f6a009c0010b82)))) (q (q (q (w 0x28ac12d8bb318c6 0x1f7c4ac87e90fca 0x6600680010006 0x95412c837f0e49) (w 0x155c3ba85d90006 0x1fb2011c0010006 0x1f941938023053e 0x1f6c3b287df1216)) (q (w 0x3422a80010012 0x6600085c10032 0x10ba011c007004d 0x116c0cb40278002) (w 0x28ac48588cf0f26 0x1f6c3ef87dd0fca 0x6401380030012 0x1fb2004c7650046))) (q (q (w 0x1f843ef87dd0256 0x8c2b680190a4a 0x170407280070012 0x1c06940098002) (w 0x28ac0dc40098012 0x28d43c940198fb6 0xc51588cf032e 0x1f6c00687e50fbe)) (q (w 0x8e00089591216 0x231c1ae803f0079 0x23ac3c28a2b02f6 0x1f743f384150e2e) (w 0x182400c80030fca 0x1f9c3ee87e5117e 0x8c00680090006 0x170406980070eca))))) (q (q (q (q (w 0x42e080e50002 0x4d44a3823a800f 0x251c06680288013 0x32045e08001000a) (w 0x400180090026 0x1600380131782 0x19cc64c82d30455 0x1400380030bea)) (q (w 0x600085c101a6 0xc1400040038016 0x1e0088000800b 0x2004c0150001) (w 0x1e34000400b8606 0x4640a8000801b 0x1c001800900ad 0x1407784728027))) (q (q (w 0xa6400040158016 0x4402a83828033 0x26c0004023801a 0x9613e8024804f) (w 0xcac033803d0f25 0x1a4c6ae89e300aa 0x341d588bf0c12 0x1b044088015101a)) (q (w 0x1c00080191036 0x2032014c0090006 0x2c641d081b70626 0x17040118393064e) (w 0xa445f86930fb2 0x6440d86c10d7e 0x4400280010ed6 0x240018007001a)))) (q (q (q (w 0x18842e388088047 0x1c5436487d90b82 0x1b0401182c3103a 0x2400080191036) (w 0x92011c003000e 0x8c45f86b70522 0x2400180070026 0xeda012c00b000a)) (q (w 0x1dc048818901d2 0x1a4c01280551aba 0x206c3608811117e 0x8c148880d0032) (w 0x140008011001a 0x2400180070016 0x26dc4f68b18804b 0x170400e8a09085a))) (q (q (w 0x1a8c4a287d91012 0x206c01288bf0d26 0x8c148880d0032 0x140048003000e) (w 0x272200ec00b0002 0xc540748121081e 0xebc4088b0504de 0x1a4c3548a150742)) (q (w 0x202445f835d057a 0x74161831d103a 0x206c0118291101a 0x400186c10032) (w 0x1400580070012 0x761358b048033 0x9c4ac85c7003d 0x15440487930242)))))) (q (q (q (q (w 0x7e0008009000e 0x20440c1804d0765 0x1dac00a880d003e 0x2400680110002) (w 0x20340dc881a801b 0x1afc00f8015001a 0x43b58027103a 0x171c0078958801b)) (q (w 0x202402a88bf0c12 0xc00380130012 0x20c00e400f8002 0xc000801900ee) (w 0xa6440d40118026 0x76406835d032e 0x34008800f002a 0x43b58027103a))) (q (q (w 0x435f800e801b 0x140db800c802b 0x207435f8015003a 0x3a00ac001004e) (w 0x43b580150022 0x20a40908016801f 0x17141d98321157a 0x65c1d0881b0036)) (q (w 0x84406835d18d2 0x3c45f86930d52 0x1dac00680150022 0x4c00c8027103a) (w 0x42c404400d8002 0x22fc349899b160a 0x34148880d06ba 0xc4088027103a)))) (q (q (q (w 0x3e00580050002 0x20344ce827d1051 0x204421a800d0522 0x2c00280010026) (w 0x12fc1df87a28023 0x3c0cb881b0022 0xd7445f869318d2 0x20740068291101a)) (q (w 0x40028811004e 0x1dc0d9400f8016 0x3e006800f0023 0xc00480071289) (w 0xf643c887a28007 0x20240cb881b0766 0xd7463483a10006 0x1a4c0068291101a))) (w 0x3c013881d117e 0x4400580050002 0x1a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h28 h31 h32 h39 h55 h59 h60 h61 h78 h80 h95 h96 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577041 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4061,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1065,(R u34 Z2134 34),Z3325⟩,⟨⟨Z308,Z4166,Z308,Z308⟩,Z1262,Z2341,Z3641⟩,⟨Z547,(R u98 (R u65 Z1689 65) 98),Z2610,Z3866⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1936 98),(R (R Z2907 u119 119) u128 128),Z3981⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4096,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1103 82),(R Z2195 u59 59),Z3445⟩,⟨Z343,(R u82 Z1334 82),(R u78 Z2370 78),Z3719⟩,⟨Z618,(R u39 Z1751 39),Z2692,Z3899⟩,⟨(R u82 (R u65 Z859 65) 82),Z2011,(R u123 Z2954 123),Z4003⟩⟩,⟨⟨⟨Z185,Z4126,Z185,Z185⟩,(R (R Z1155 u31 31) u55 55),Z2254,Z3500⟩,⟨(R u1 Z417 1),Z1478,Z2453,Z3771⟩,⟨(R u78 Z654 78),(R u34 Z1811 34),Z2753,(R Z3921 u12 12)⟩,⟨(R (R Z938 u20 20) u27 27),Z2053,(R u127 (R u123 Z3057 123) 127),Z4023⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4144,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1197 32),(R Z2299 u61 61),Z3595⟩,⟨(R u78 Z486 78),Z1533,Z2525,Z3817⟩,⟨(R u78 Z717 78),(R u39 Z1868 39),Z2793,Z3962⟩,⟨Z1023,Z2086,(R (R Z3201 u61 61) u64 64),(R Z4042 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4082,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1074,(R u98 Z2152 98),Z3337⟩,⟨(R u39 Z315 39),Z1271,Z2356,Z3665⟩,⟨Z555,(R u34 Z1723 34),(R (R Z2620 u55 55) u59 59),Z3875⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1943 98),Z2912,Z3985⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4102,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1113 82),(R u123 Z2212 123),Z3465⟩,⟨Z353,(R u123 Z1383 123),(R u63 Z2385 63),Z3739⟩,⟨Z633,(R u39 Z1764 39),Z2710,Z3905⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u26 26),(R u39 Z2017 39),(R u60 Z2968 60),Z4007⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4130,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1176 u95 95),Z2267,Z3525⟩,⟨(R u1 Z424 1),(R Z1494 u95 95),(R Z2460 u64 64),Z3787⟩,⟨Z659,(R u98 Z1827 98),Z2761,(R Z3927 u12 12)⟩,⟨Z950,Z2057,(R (R u123 Z3068 123) u124 124),Z4027⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u14 14),Z4148,(R (R Z272 u2 2) u14 14),(R (R Z272 u2 2) u14 14)⟩,Z1212,Z2311,Z3614⟩,⟨Z512,(R u78 Z1545 78),Z2541,Z3830⟩,⟨(R (R u78 Z721 78) u80 80),Z1887,Z2804,Z3967⟩,⟨Z1037,Z2097,(R (R Z3224 u125 125) u128 128),(R Z4046 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4086,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1081 18),(R u98 Z2160 98),Z3378⟩,⟨(R u39 Z319 39),Z1280,Z2361,Z3684⟩,⟨Z564,(R u98 Z1732 98),(R Z2643 u119 119),Z3881⟩,⟨(R u32 Z787 32),(R u39 Z1959 39),(R (R Z2934 u59 59) u61 61),Z3992⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4117,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R u60 Z2226 60),Z3475⟩,⟨Z383,Z1452,(R u63 (R u39 Z2396 39) 63),Z3758⟩,⟨(R u78 Z645 78),Z1782,(R (R Z2724 u55 55) u61 61),Z3911⟩,⟨(R u82 Z907 82),Z2025,Z2997,Z4011⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4135,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1180 u95 95) u119 119),(R Z2274 u124 124),Z3543⟩,⟨(R u65 Z441 65),(R (R Z1499 u95 95) u125 125),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3797⟩,⟨Z670,(R u98 Z1839 98),Z2776,(R Z3932 u12 12)⟩,⟨Z962,Z2064,(R u60 (R u28 Z3091 28) 60),Z4031⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4154,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1224,(R (R Z2326 u111 111) u125 125),Z3618⟩,⟨(R (R Z536 u12 12) u27 27),(R u32 Z1620 32),(R u34 (R u18 Z2561 18) 34),Z3837⟩,⟨Z725,Z1905,Z2875,Z3972⟩,⟨Z1044,Z2111,(R Z3228 u125 125),Z4052⟩⟩⟩,⟨⟨⟨⟨Z88,Z4091,Z88,Z88⟩,(R u18 Z1089 18),Z2174,Z3422⟩,⟨Z331,(R u82 Z1322 82),(R u78 Z2365 78),Z3697⟩,⟨(R Z613 u80 80),(R u98 Z1739 98),(R u60 Z2664 60),Z3885⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R u39 Z1979 39) u55 55),(R u123 Z2941 123),Z3998⟩⟩,⟨⟨⟨Z172,Z4121,Z172,Z172⟩,Z1141,(R u60 Z2235 60),Z3493⟩,⟨(R Z403 u80 80),(R (R Z1469 u31 31) u61 61),(R u63 (R u39 Z2402 39) 63),Z3763⟩,⟨(R u78 Z650 78),(R u34 Z1800 34),(R (R Z2748 u119 119) u125 125),Z3915⟩,⟨(R u82 Z914 82),Z2031,(R Z3015 u124 124),(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4140,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 Z1190 32),Z2281,Z3559⟩,⟨(R u65 Z449 65),Z1509,Z2488,Z3806⟩,⟨(R u78 Z705 78),(R u39 Z1854 39),Z2782,(R Z3936 u12 12)⟩,⟨(R u82 Z999 82),Z2076,Z3197,(R Z4037 u27 27)⟩⟩,⟨⟨⟨Z302,Z4159,Z302,Z302⟩,Z1235,Z2331,Z3633⟩,⟨Z543,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3854⟩,⟨(R Z747 u31 31),(R u34 Z1916 34),(R (R Z2884 u55 55) u64 64),Z3976⟩,⟨Z1057,Z2117,Z3318,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4062,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1069,(R u98 Z2145 98),Z3327⟩,⟨(R u39 Z309 39),Z1264,Z2343,Z3642⟩,⟨Z548,(R u98 (R u65 Z1692 65) 98),(R (R Z2615 u55 55) u59 59),Z3868⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1937 98),(R (R Z2909 u119 119) u128 128),Z3982⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4097,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1107 82),(R Z2196 u59 59),Z3460⟩,⟨(R Z348 u103 103),(R Z1337 u92 92),(R u78 Z2371 78),Z3722⟩,⟨Z630,(R u39 Z1752 39),(R Z2697 u124 124),Z3900⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z2013 39),(R Z2963 u125 125),Z4004⟩⟩,⟨⟨⟨Z186,Z4127,Z186,Z186⟩,Z1156,Z2256,Z3503⟩,⟨(R u1 Z420 1),Z1479,(R Z2456 u64 64),Z3773⟩,⟨Z656,(R u34 Z1814 34),Z2755,(R Z3922 u12 12)⟩,⟨(R (R Z941 u20 20) u27 27),Z2054,(R u127 (R u123 Z3061 123) 127),Z4024⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4145,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1202 32),(R Z2300 u61 61),Z3596⟩,⟨(R u78 Z497 78),(R u78 Z1534 78),Z2537,Z3823⟩,⟨(R (R u78 Z718 78) u80 80),Z1872,Z2794,Z3963⟩,⟨Z1025,Z2088,Z3220,(R Z4043 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4083,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1075,(R u98 Z2154 98),Z3339⟩,⟨(R u39 Z316 39),Z1273,Z2357,Z3668⟩,⟨Z556,(R u34 (R Z1729 u2 2) 34),(R u123 Z2622 123),Z3877⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1944 98),Z2920,Z3986⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4114,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1115 82),(R Z2218 u111 111),Z3467⟩,⟨Z363,(R u123 Z1387 123),(R u63 (R u39 Z2390 39) 63),Z3745⟩,⟨Z634,(R u39 Z1765 39),Z2719,Z3907⟩,⟨(R u82 Z901 82),(R u39 Z2019 39),Z2971,Z4008⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4132,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1177 u95 95) u119 119),(R Z2270 u124 124),Z3536⟩,⟨(R u1 Z426 1),(R (R Z1495 u95 95) u125 125),Z2472,Z3789⟩,⟨Z660,(R u98 Z1836 98),Z2762,(R Z3929 u12 12)⟩,⟨Z951,(R Z2058 u103 103),(R u60 Z3085 60),Z4028⟩⟩,⟨⟨⟨(R u78 Z275 78),Z4151,(R u78 Z275 78),(R u78 Z275 78)⟩,Z1214,(R (R Z2323 u111 111) u125 125),Z3615⟩,⟨Z525,(R u78 Z1546 78),(R u34 (R u18 Z2551 18) 34),Z3832⟩,⟨(R u78 Z722 78),Z1898,Z2805,Z3968⟩,⟨Z1038,Z2102,(R (R Z3225 u125 125) u128 128),(R Z4047 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4088,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1082 18),(R u98 Z2163 98),Z3392⟩,⟨(R u39 Z320 39),Z1285,(R u78 Z2362 78),Z3686⟩,⟨Z595,(R u98 Z1735 98),Z2647,Z3882⟩,⟨(R u32 Z797 32),(R u39 Z1962 39),(R (R Z2935 u59 59) u61 61),Z3995⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4118,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1130,Z2228,Z3488⟩,⟨Z392,Z1453,(R u63 Z2398 63),Z3759⟩,⟨(R u78 Z646 78),(R Z1793 u103 103),(R (R Z2726 u55 55) u61 61),Z3912⟩,⟨(R u82 Z909 82),Z2026,Z2998,Z4012⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4136,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1181 u95 95) u119 119),(R Z2275 u124 124),Z3546⟩,⟨(R u65 Z443 65),Z1500,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3799⟩,⟨(R u78 Z702 78),(R u98 Z1840 98),Z2778,(R Z3933 u12 12)⟩,⟨Z966,Z2065,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4033⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4155,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1227,(R (R Z2328 u111 111) u125 125),Z3619⟩,⟨Z539,(R u32 (R u28 Z1623 28) 32),(R u98 (R u82 Z2577 82) 98),Z3841⟩,⟨Z726,(R u34 Z1906 34),(R (R Z2880 u55 55) u64 64),Z3973⟩,⟨Z1048,Z2112,(R Z3229 u128 128),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4092,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1093 18),Z2185,Z3424⟩,⟨Z332,(R u82 Z1323 82),Z2367,Z3703⟩,⟨(R (R Z614 u80 80) u92 92),(R u98 Z1740 98),(R Z2670 u20 20),Z3886⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R u39 Z1982 39) u55 55),(R u123 Z2942 123),Z3999⟩⟩,⟨⟨⟨Z175,Z4123,Z175,Z175⟩,(R (R Z1151 u31 31) u55 55),(R u60 Z2240 60),Z3495⟩,⟨(R Z404 u80 80),(R (R Z1470 u31 31) u61 61),Z2435,Z3764⟩,⟨(R u78 Z651 78),(R u34 Z1801 34),(R Z2749 u119 119),Z3917⟩,⟨(R u82 (R Z916 u66 66) 82),Z2037,(R Z3017 u124 124),Z4018⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4141,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1191 32),Z2285,Z3561⟩,⟨(R u65 Z450 65),(R u32 Z1515 32),Z2499,Z3810⟩,⟨(R u78 Z706 78),(R u39 Z1855 39),Z2783,(R Z3937 u12 12)⟩,⟨(R u82 Z1000 82),Z2077,(R (R Z3198 u61 61) u64 64),(R Z4039 u27 27)⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4161,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1254,Z2332,Z3635⟩,⟨Z544,(R u34 (R u1 Z1666 1) 34),Z2594,Z3858⟩,⟨(R Z748 u31 31),(R u34 Z1917 34),Z2897,Z3977⟩,⟨Z1058,(R u34 Z2119 34),Z3319,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4064,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1070,(R u98 Z2148 98),Z3328⟩,⟨(R u39 Z310 39),Z1267,(R Z2351 u14 14),Z3644⟩,⟨Z550,(R u98 (R u65 Z1694 65) 98),(R (R Z2616 u55 55) u59 59),Z3873⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1938 98),(R (R Z2910 u119 119) u128 128),(R Z3983 u27 27)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4098,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1108 82),(R u123 Z2199 123),Z3462⟩,⟨(R Z349 u103 103),Z1381,(R u78 Z2374 78),Z3733⟩,⟨Z631,Z1754,Z2700,(R Z3901 u27 27)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z2014 39),Z2965,Z4005⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4128,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1158,Z2258,Z3517⟩,⟨(R u1 Z421 1),Z1481,(R Z2458 u64 64),Z3774⟩,⟨Z657,Z1824,Z2756,(R (R Z3923 u12 12) u27 27)⟩,⟨Z948,Z2055,(R u127 (R u123 Z3062 123) 127),Z4025⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4146,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1205 u20 20),(R Z2302 u61 61),Z3602⟩,⟨(R u78 Z498 78),Z1535,Z2538,Z3826⟩,⟨(R (R u78 Z719 78) u80 80),Z1877,Z2795,(R Z3964 u27 27)⟩,⟨Z1027,Z2089,Z3222,(R Z4044 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4084,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1076,(R u98 Z2157 98),Z3341⟩,⟨Z317,Z1274,Z2358,Z3670⟩,⟨Z557,(R u98 Z1730 98),(R u123 Z2629 123),Z3879⟩,⟨(R u32 Z785 32),(R u98 Z1948 98),Z2921,Z3990⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4115,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1120 82),Z2223,Z3469⟩,⟨Z377,(R (R Z1388 u92 92) u95 95),(R u63 Z2392 63),Z3749⟩,⟨Z637,Z1766,(R (R Z2721 u55 55) u61 61),Z3908⟩,⟨(R u82 Z902 82),(R u39 Z2020 39),(R u60 Z2977 60),Z4009⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4133,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1178 u119 119),(R Z2272 u124 124),Z3540⟩,⟨(R u65 Z434 65),(R (R Z1496 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3793⟩,⟨Z663,(R u98 Z1837 98),Z2767,(R Z3930 u12 12)⟩,⟨Z960,(R Z2059 u103 103),(R u60 (R u28 Z3086 28) 60),Z4029⟩⟩,⟨⟨⟨Z283,Z4152,Z283,Z283⟩,Z1215,(R Z2324 u111 111),Z3616⟩,⟨Z530,(R u32 (R u28 Z1617 28) 32),(R u34 (R u18 Z2557 18) 34),Z3833⟩,⟨(R (R u78 Z723 78) u80 80),(R Z1900 u103 103),Z2859,Z3970⟩,⟨Z1039,Z2103,(R (R Z3226 u125 125) u128 128),(R Z4049 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4089,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1083 18),Z2170,Z3397⟩,⟨Z328,Z1286,Z2363,Z3690⟩,⟨Z606,(R u98 Z1736 98),(R u60 Z2652 60),Z3883⟩,⟨(R (R Z799 u12 12) u14 14),(R u39 Z1965 39),(R (R Z2938 u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨Z139,Z4119,Z139,Z139⟩,Z1132,(R u60 Z2229 60),Z3489⟩,⟨(R Z400 u80 80),Z1455,(R u63 (R u39 Z2399 39) 63),Z3760⟩,⟨(R u78 Z647 78),(R Z1794 u103 103),Z2736,Z3913⟩,⟨(R u82 Z910 82),Z2028,Z3010,Z4015⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4137,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1182,Z2276,Z3550⟩,⟨(R u65 Z446 65),(R u32 Z1502 32),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3801⟩,⟨(R u78 Z703 78),Z1850,Z2779,(R Z3934 u12 12)⟩,⟨Z967,Z2067,Z3177,(R Z4034 u27 27)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4157,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1229 u96 96),Z2329,Z3620⟩,⟨Z541,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3847⟩,⟨Z729,(R u34 Z1910 34),(R (R Z2881 u55 55) u64 64),Z3974⟩,⟨Z1051,Z2114,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4094,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1094 18),(R Z2191 u59 59),Z3427⟩,⟨Z334,(R u82 Z1331 82),(R u78 Z2368 78),Z3704⟩,⟨(R (R Z616 u80 80) u92 92),(R u98 Z1742 98),Z2679,(R Z3895 u12 12)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R u39 Z1983 39) u55 55),(R u123 Z2952 123),Z4000⟩⟩,⟨⟨⟨Z176,Z4124,Z176,Z176⟩,(R (R Z1153 u31 31) u55 55),Z2250,Z3496⟩,⟨(R Z405 u80 80),(R (R Z1471 u31 31) u61 61),Z2446,Z3765⟩,⟨(R u78 Z652 78),(R u34 Z1802 34),(R (R Z2750 u119 119) u125 125),(R Z3919 u12 12)⟩,⟨Z917,Z2051,(R u127 (R u123 Z3055 123) 127),Z4020⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4142,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1192,Z2294,Z3591⟩,⟨(R u65 Z452 65),(R (R Z1525 u14 14) u26 26),Z2511,Z3813⟩,⟨(R u78 Z715 78),(R u39 Z1866 39),Z2787,(R Z3939 u12 12)⟩,⟨(R u82 Z1009 82),Z2080,(R (R Z3199 u61 61) u64 64),(R Z4040 u27 27)⟩⟩,⟨⟨⟨Z305,Z4162,Z305,Z305⟩,(R (R Z1256 u26 26) u27 27),Z2335,Z3637⟩,⟨Z545,(R u34 (R u1 Z1668 1) 34),Z2597,Z3860⟩,⟨(R Z749 u31 31),(R u34 Z1922 34),Z2901,Z3978⟩,⟨Z1063,(R u34 Z2122 34),Z3321,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4081,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1072,(R u98 Z2151 98),Z3335⟩,⟨Z314,Z1268,(R Z2354 u14 14),Z3654⟩,⟨Z551,(R u98 (R u65 Z1695 65) 98),(R (R Z2619 u55 55) u59 59),Z3874⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1942 98),(R Z2911 u128 128),(R Z3984 u27 27)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4101,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1109 82),Z2200,Z3464⟩,⟨(R Z352 u103 103),(R u123 Z1382 123),(R u78 Z2375 78),Z3735⟩,⟨Z632,(R u39 Z1763 39),Z2706,Z3902⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z2016 39),(R u60 Z2966 60),Z4006⟩⟩,⟨⟨⟨Z194,Z4129,Z194,Z194⟩,Z1167,Z2262,Z3524⟩,⟨(R u1 Z423 1),Z1490,(R Z2459 u64 64),Z3784⟩,⟨Z658,(R u98 Z1826 98),Z2757,(R Z3924 u12 12)⟩,⟨Z949,Z2056,(R u127 (R u123 Z3063 123) 127),Z4026⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4147,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1211,Z2309,Z3613⟩,⟨(R Z509 u66 66),(R u78 Z1536 78),Z2539,Z3829⟩,⟨(R (R u78 Z720 78) u80 80),Z1886,Z2802,Z3965⟩,⟨Z1032,Z2091,Z3223,(R Z4045 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4085,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1077 18),(R u98 Z2158 98),Z3357⟩,⟨(R u39 Z318 39),Z1277,(R u78 Z2359 78),Z3680⟩,⟨Z562,(R u98 Z1731 98),(R u123 Z2635 123),Z3880⟩,⟨Z786,Z1955,(R (R Z2933 u59 59) u61 61),Z3991⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4116,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1126,Z2224,Z3471⟩,⟨Z378,Z1447,(R u63 Z2394 63),Z3756⟩,⟨(R Z639 u14 14),Z1770,(R (R Z2722 u55 55) u61 61),Z3909⟩,⟨(R u82 Z906 82),(R u39 Z2021 39),(R Z2990 u26 26),Z4010⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4134,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1179 u95 95) u119 119),(R Z2273 u124 124),Z3542⟩,⟨(R u65 Z437 65),(R (R Z1497 u95 95) u125 125),(R (R Z2483 u80 80) u111 111),Z3794⟩,⟨Z664,(R u98 Z1838 98),Z2768,(R Z3931 u12 12)⟩,⟨Z961,(R Z2060 u103 103),(R u60 (R u28 Z3087 28) 60),Z4030⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4153,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1218,(R (R Z2325 u111 111) u125 125),Z3617⟩,⟨(R (R Z533 u12 12) u27 27),(R u32 (R u28 Z1618 28) 32),(R u34 (R u18 Z2560 18) 34),Z3835⟩,⟨Z724,(R Z1901 u103 103),Z2872,Z3971⟩,⟨Z1043,Z2109,(R (R Z3227 u125 125) u128 128),Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4090,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1087 18),Z2172,Z3399⟩,⟨Z329,(R u82 Z1319 82),(R u78 Z2364 78),Z3696⟩,⟨(R (R Z612 u80 80) u92 92),(R u98 Z1737 98),(R u60 Z2655 60),Z3884⟩,⟨Z830,(R u39 Z1971 39),(R u123 Z2940 123),Z3997⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u12 12) u20 20),Z4120,(R (R (R Z165 u2 2) u12 12) u20 20),(R (R (R Z165 u2 2) u12 12) u20 20)⟩,Z1135,(R u60 Z2231 60),Z3491⟩,⟨(R Z401 u80 80),Z1464,(R u63 Z2401 63),Z3762⟩,⟨(R u78 Z648 78),Z1799,(R (R Z2747 u119 119) u125 125),Z3914⟩,⟨(R u82 Z912 82),Z2029,(R Z3013 u124 124),Z4016⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4138,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1184 32),Z2277,Z3553⟩,⟨(R u65 Z447 65),(R u32 Z1504 32),(R (R Z2487 u80 80) u128 128),Z3803⟩,⟨(R u78 Z704 78),Z1852,Z2781,(R Z3935 u12 12)⟩,⟨(R u82 Z997 82),Z2070,Z3194,(R Z4036 u27 27)⟩⟩,⟨⟨⟨Z300,Z4158,Z300,Z300⟩,(R Z1234 u96 96),Z2330,Z3632⟩,⟨Z542,Z1659,(R u98 (R u82 Z2586 82) 98),Z3848⟩,⟨Z735,(R u34 Z1911 34),(R (R Z2883 u55 55) u64 64),Z3975⟩,⟨Z1053,Z2115,Z3317,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4095,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1095 18),(R Z2193 u59 59),Z3428⟩,⟨Z340,(R u82 Z1332 82),Z2369,Z3706⟩,⟨(R (R Z617 u80 80) u92 92),(R u98 (R Z1745 u66 66) 98),Z2680,Z3897⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R u39 Z1984 39) u55 55),(R u123 Z2953 123),Z4002⟩⟩,⟨⟨⟨Z184,Z4125,Z184,Z184⟩,(R (R Z1154 u31 31) u55 55),Z2253,Z3498⟩,⟨Z406,(R (R Z1473 u31 31) u61 61),Z2450,Z3769⟩,⟨(R u78 Z653 78),(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),(R Z3920 u12 12)⟩,⟨Z936,Z2052,(R u127 (R u123 Z3056 123) 127),Z4021⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4143,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1196 32),(R Z2297 u61 61),Z3593⟩,⟨Z455,(R u78 Z1532 78),Z2513,Z3816⟩,⟨(R u78 Z716 78),(R u39 Z1867 39),Z2788,Z3961⟩,⟨(R Z1021 u92 92),Z2083,(R (R Z3200 u61 61) u64 64),(R Z4041 u27 27)⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4164,(R u39 Z307 39),(R u39 Z307 39)⟩,(R (R Z1259 u26 26) u27 27),Z2337,Z3639⟩,⟨Z546,(R u34 (R u1 Z1669 1) 34),Z2598,Z3861⟩,⟨(R Z750 u31 31),(R u98 Z1932 98),(R (R Z2906 u119 119) u128 128),Z3980⟩,⟨Z1064,(R u34 Z2128 34),Z3323,Z4060⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
