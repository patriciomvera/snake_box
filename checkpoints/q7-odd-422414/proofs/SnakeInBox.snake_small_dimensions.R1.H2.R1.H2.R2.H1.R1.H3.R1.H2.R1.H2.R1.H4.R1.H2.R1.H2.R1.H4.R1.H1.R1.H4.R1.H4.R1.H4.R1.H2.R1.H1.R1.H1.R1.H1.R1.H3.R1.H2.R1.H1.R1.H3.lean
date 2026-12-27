import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2537832 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 14228750536) (lf 2039929) (lf 141838208024582)) (node (lf 14228553877) (lf 113813011087502) (lf 3506487) (lf 14228553877)) (node (lf 15637749927) (lf 121510733373595) (lf 3383707) (lf 15637749927)) (node (lf 133603213598867) (lf 15906726059) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 13423149193) (lf 963883583378350214) (lf 70926889492573) (lf 13423149193)) (node (lf 1261056277933637640) (lf 133605361377491) (lf 3490127) (lf 1261056277933637640)) (node (lf 129205167022219) (lf 139103053766861) (lf 126456051843126) (lf 129205167022219)) (node (lf 11437260579116744491030) (lf 1080994218401956012) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 106507) (lf 58829979623499) (lf 210015311609918) (lf 106507)) (node (lf 1279072875734843404) (lf 12617996333166656897094) (lf 3457383) (lf 1279072875734843404)) (node (lf 11142112670088899674150) (lf 56631493189671) (lf 2064508) (lf 11142112670088899674150)) (node (lf 1531963) (lf 62129722695729) (lf 1531963) (lf 1531963))) (node (node (lf 13892706439) (lf 1053962173398212746) (lf 3490077) (lf 13892706439)) (node (lf 56628003266567) (lf 14564384981) (lf 3424627) (lf 56628003266567)) (node (lf 131953275027624) (lf 136904835915945) (lf 131953275027624) (lf 131953275027624)) (node (lf 68723570860085) (lf 133605831098546) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 9799024774) (lf 56630151012359) (lf 13872528070710125068344) (lf 9799024774)) (node (lf 5838921751) (lf 925773) (lf 3473723) (lf 5838921751)) (node (lf 8560118009301034123400) (lf 120960977617050) (lf 3506559) (lf 8560118009301034123400)) (node (lf 7852171315) (lf 1941613) (lf 7852171315) (lf 7852171315))) (node (node (lf 2885902347) (lf 1646665) (lf 14020102025498824769596) (lf 2885902347)) (node (lf 3959644171) (lf 981902380739747986) (lf 3490135) (lf 3959644171)) (node (lf 7315267629) (lf 6376087639) (lf 113262180548666) (lf 7315267629)) (node (lf 100617327796375) (lf 1974503) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 13691617421) (lf 120410416455883) (lf 3162371) (lf 13691617421)) (node (lf 10403111055) (lf 119311441748167) (lf 3441003) (lf 10403111055)) (node (lf 11879702695) (lf 1612345298024710182) (lf 128656685744206) (lf 11879702695)) (node (lf 11584834533905444192282) (lf 1990771) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 401417) (lf 893005) (lf 3326245) (lf 401417)) (node (lf 127005875364007) (lf 136903762043081) (lf 3342709) (lf 127005875364007)) (node (lf 63225475784723) (lf 1080992019110232232) (lf 63225475784723) (lf 63225475784723)) (node (lf 139100906021045) (lf 13724918087124272185396) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 10134610055) (lf 113812943986823) (lf 136905641238713) (lf 10134610055)) (node (lf 118209782145171) (lf 63228026200147) (lf 3350935) (lf 118209782145171)) (node (lf 32438747488267) (lf 6241869909) (lf 119858445107246) (lf 32438747488267)) (node (lf 12685090997) (lf 68726792478765) (lf 12685090997) (lf 12685090997))) (node (node (lf 13624254603) (lf 14564270279) (lf 139104127525053) (lf 13624254603)) (node (lf 12550627467) (lf 14564368595) (lf 3440987) (lf 12550627467)) (node (lf 12685025453) (lf 1802456) (lf 1687630) (lf 12685025453)) (node (lf 100617260679318) (lf 1925327) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 3154239495) (lf 120410282221707) (lf 3416479) (lf 3154239495)) (node (lf 1482921) (lf 118761685926086) (lf 3244397) (lf 1482921)) (node (lf 11745452175) (lf 15504007335) (lf 128657491050586) (lf 11745452175)) (node (lf 102816351084699) (lf 1666395641519816754) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 12013723795) (lf 1062970472097464460) (lf 3457327) (lf 12013723795)) (node (lf 1035923583082487942) (lf 1794139) (lf 3424633) (lf 1035923583082487942)) (node (lf 11289668611578937106450) (lf 59930565173291) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 4228341815) (lf 139104664576213) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 13355901063) (lf 127008023109831) (lf 136905574121656) (lf 13355901063)) (node (lf 118209782145159) (lf 63227757748243) (lf 3293509) (lf 118209782145159)) (node (lf 102815948431499) (lf 14832853205) (lf 102266795671606) (lf 102815948431499)) (node (lf 1499191) (lf 139104396091597) (lf 1499191) (lf 1499191))) (node (node (lf 11476885643) (lf 15638012041) (lf 139104060407996) (lf 11476885643)) (node (lf 120409073868939) (lf 16443449557) (lf 3318163) (lf 120409073868939)) (node (lf 8707709976289488486540) (lf 16242229475) (lf 1917034) (lf 8707709976289488486540)) (node (lf 136901614297269) (lf 1695919) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 43433863536647) (lf 129207314768011) (lf 3547567) (lf 43433863536647)) (node (lf 30239724216359) (lf 1777753) (lf 3441009) (lf 30239724216359)) (node (lf 3288719405) (lf 66528037642343) (lf 133057014022256) (lf 3288719405)) (node (lf 846779546229620890) (lf 134706483585203) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 14161436819) (lf 12322848423038629232654) (lf 3359031) (lf 14161436819)) (node (lf 7046832169) (lf 12765570287955624935450) (lf 3375485) (lf 7046832169)) (node (lf 133603213615283) (lf 1630362445917274154) (lf 133603213615283) (lf 133603213615283)) (node (lf 178126521466952) (lf 1135043461982863540) (lf 178126521466952) (lf 178126521466952))))) (node (node (node (node (lf 1138823) (lf 1630279) (lf 70926621024313) (lf 1138823)) (node (lf 1237015) (lf 647245) (lf 3522871) (lf 1237015)) (node (lf 12416589993) (lf 120410684874907) (lf 3408255) (lf 12416589993)) (node (lf 837769598330101906) (lf 130307900137643) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 1138699) (lf 1035941177416278150) (lf 68727329366077) (lf 1138699)) (node (lf 1269787) (lf 120410953375891) (lf 3408215) (lf 1269787)) (node (lf 1053937981860438154) (lf 16980353237) (lf 131953610063926) (lf 1053937981860438154)) (node (lf 101717107957927) (lf 1135037413930401964) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 368653) (lf 58829979639883) (lf 8658067577) (lf 368653)) (node (lf 1269911) (lf 12617996333166656897046) (lf 3506535) (lf 1269911)) (node (lf 11142112670088899674126) (lf 1612345848116297798) (lf 117661569302606) (lf 11142112670088899674126)) (node (lf 11584834534455804051498) (lf 13577380161132188991536) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 13892968591) (lf 630859) (lf 3522845) (lf 13892968591)) (node (lf 100616656707719) (lf 136903762043093) (lf 3473779) (lf 100616656707719)) (node (lf 1466419) (lf 136905372803273) (lf 1466419) (lf 1466419)) (node (lf 4094124077) (lf 2007157) (lf 4094124077) (lf 4094124077)))) (node (node (node (lf 1105927) (lf 56630687883271) (lf 13872496542763149099064) (lf 1105927)) (node (lf 47832446984211) (lf 1728595) (lf 3506491) (lf 47832446984211)) (node (lf 1400875) (lf 120960977551514) (lf 3539327) (lf 1400875)) (node (lf 12416622771) (lf 68727060930667) (lf 12416622771) (lf 12416622771))) (node (node (lf 9597722763) (lf 598087) (lf 14020102025498287898684) (lf 9597722763)) (node (lf 6107389979) (lf 1089988771796639890) (lf 3539287) (lf 6107389979)) (node (lf 11879686315) (lf 6376087631) (lf 126456320278586) (lf 11879686315)) (node (lf 101167352135846) (lf 1974479) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 1171471) (lf 129206509478091) (lf 3187075) (lf 1171471)) (node (lf 10335993998) (lf 119311441748119) (lf 3457387) (lf 10335993998)) (node (lf 11879702671) (lf 15638257891) (lf 133054732320846) (lf 11879702671)) (node (lf 103916399648939) (lf 64329148424243) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 1204243) (lf 14832738507) (lf 3359023) (lf 1204243)) (node (lf 127005338427527) (lf 16711885013) (lf 3252619) (lf 127005338427527)) (node (lf 32439284424723) (lf 1117020816129196200) (lf 32439284424723) (lf 32439284424723)) (node (lf 139100906021037) (lf 139104933028083) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 11208351879) (lf 127008023060679) (lf 136905641107641) (lf 11208351879)) (node (lf 12282159239) (lf 63227623530515) (lf 3547567) (lf 12282159239)) (node (lf 58827831894059) (lf 6241869901) (lf 126455514972206) (lf 58827831894059)) (node (lf 12416622741) (lf 13429788193594314162220) (lf 12416622741) (lf 12416622741))) (node (node (lf 10403045515) (lf 15638012103) (lf 139104597410012) (lf 10403045515)) (node (lf 14698111115) (lf 14832804051) (lf 3473755) (lf 14698111115)) (node (lf 15906250925) (lf 1859683) (lf 1753174) (lf 15906250925)) (node (lf 1515577) (lf 1925295) (lf 1515577) (lf 1515577))) (node (node (lf 5301723143) (lf 129207314800843) (lf 3449251) (lf 5301723143)) (node (lf 1482925) (lf 118761685926038) (lf 3342701) (lf 1482925)) (node (lf 11745419407) (lf 15503777959) (lf 131956025983066) (lf 11745419407)) (node (lf 103366643826858) (lf 1666395641519685682) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 14161207443) (lf 1695823) (lf 3522863) (lf 14161207443)) (node (lf 1035927981128999046) (lf 51133398212635) (lf 3449251) (lf 1035927981128999046)) (node (lf 11289920813158069854226) (lf 59930564976683) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 4228341807) (lf 139104664576181) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 13356032135) (lf 118211393151111) (lf 136905573990584) (lf 13356032135)) (node (lf 963870385950048390) (lf 63228026183699) (lf 3408207) (lf 963870385950048390)) (node (lf 129205167038635) (lf 14832853197) (lf 1490998) (lf 129205167038635)) (node (lf 11437260579666835947558) (lf 139104396091565) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 13624369291) (lf 1044953874296258696) (lf 1056863) (lf 13624369291)) (node (lf 981886983751221386) (lf 14564368533) (lf 3514795) (lf 981886983751221386)) (node (lf 1433647) (lf 16242262243) (lf 1966192) (lf 1433647)) (node (lf 136901614297257) (lf 1080992568866095278) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 11745222795) (lf 981897982156300426) (lf 3383707) (lf 11745222795)) (node (lf 56628003282983) (lf 5973401685) (lf 3482023) (lf 56628003282983)) (node (lf 3288719401) (lf 62129454243881) (lf 3288719401) (lf 3288719401)) (node (lf 102816283967642) (lf 134156727894226) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 7748434236364146507923) (lf 13893198023) (lf 3408183) (lf 7748434236364146507923)) (node (lf 11879653543) (lf 12765570287405265141786) (lf 3391869) (lf 11879653543)) (node (lf 102816619585683) (lf 1630361895557480490) (lf 102816619585683) (lf 102816619585683)) (node (lf 1679561) (lf 1117027414004367540) (lf 1679561) (lf 1679561))))) (node (node (node (node (lf 1204359) (lf 56630687899719) (lf 13872528070710125199448) (lf 1204359)) (node (lf 5838659603) (lf 647241) (lf 3359035) (lf 5838659603)) (node (lf 12416524425) (lf 120960977617098) (lf 3441023) (lf 12416524425)) (node (lf 1089971177462849682) (lf 15772442795) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 1812062219) (lf 1035945575462789254) (lf 14020102025498824900700) (lf 1812062219)) (node (lf 3959644179) (lf 133605092909203) (lf 3424599) (lf 3959644179)) (node (lf 1053944578930204810) (lf 16980353229) (lf 133053121708086) (lf 1053944578930204810)) (node (lf 101717107957911) (lf 1135039063399170220) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 112711552835723) (lf 50033081278475) (lf 8658067569) (lf 112711552835723)) (node (lf 1269903) (lf 12617996333166656798742) (lf 3359083) (lf 1269903)) (node (lf 11142112670088899641358) (lf 1612345848116297766) (lf 119860592590926) (lf 11142112670088899641358)) (node (lf 11584834534455804051482) (lf 16175177961) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 927837190347636870) (lf 7315497035) (lf 3178789) (lf 927837190347636870)) (node (lf 127005875314855) (lf 14564384969) (lf 3506547) (lf 127005875314855)) (node (lf 32439284441139) (lf 136905372803241) (lf 32439284441139) (lf 32439284441139)) (node (lf 68723570860077) (lf 68727597867123) (lf 68723570860077) (lf 68723570860077)))) (node (node (node (lf 4764852231) (lf 118211393167559) (lf 13872528070709319761976) (lf 4764852231)) (node (lf 12282159251) (lf 50033618231379) (lf 3522875) (lf 12282159251)) (node (lf 58827026571307) (lf 120410617757850) (lf 1425454) (lf 58827026571307)) (node (lf 12685058227) (lf 62129722712141) (lf 12685058227) (lf 12685058227))) (node (node (lf 10403029131) (lf 7047028807) (lf 139104664527069) (lf 10403029131)) (node (lf 12550627475) (lf 1089990970819895442) (lf 3359067) (lf 12550627475)) (node (lf 12684992683) (lf 6376054863) (lf 128655343566906) (lf 12684992683)) (node (lf 101167352135830) (lf 1974447) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 3154239499) (lf 113813212455051) (lf 3293443) (lf 3154239499)) (node (lf 160532187676712) (lf 119311441649815) (lf 3506539) (lf 160532187676712)) (node (lf 96218744414351) (lf 128108608643271) (lf 119861129461846) (lf 96218744414351)) (node (lf 103916399648923) (lf 63228563054643) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 82814444134824463330082835) (lf 15906480331) (lf 3408175) (lf 82814444134824463330082835)) (node (lf 127005875298439) (lf 16711885001) (lf 3375481) (lf 127005875298439)) (node (lf 63225878470707) (lf 1925227) (lf 63225878470707) (lf 63225878470707)) (node (lf 103916332548268) (lf 136905641320661) (lf 103916332548268) (lf 103916332548268)))) (node (node (node (lf 13355835527) (lf 118210990497927) (lf 136904835801273) (lf 13355835527)) (node (lf 14429642887) (lf 63228026216531) (lf 3178821) (lf 14429642887)) (node (lf 58827026554891) (lf 8389369947) (lf 128654538260526) (lf 58827026554891)) (node (lf 16443187381) (lf 139104127639757) (lf 16443187381) (lf 16443187381))) (node (node (lf 11476787339) (lf 15638143177) (lf 139104597409980) (lf 11476787339)) (node (lf 14698373275) (lf 16443416787) (lf 3490139) (lf 14698373275)) (node (lf 12684992653) (lf 63229100089443) (lf 1785946) (lf 12684992653)) (node (lf 8120639543) (lf 1892559) (lf 8120639543) (lf 8120639543))) (node (node (lf 5301985295) (lf 120410416439435) (lf 3482023) (lf 5301985295)) (node (lf 12081004712) (lf 118761685827734) (lf 3375473) (lf 12081004712)) (node (lf 792729753094504590) (lf 1044962122311188646) (lf 131956831289446) (lf 792729753094504590)) (node (lf 103366643826842) (lf 1666395090623021106) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 12013756563) (lf 52232104534087) (lf 3162419) (lf 12013756563)) (node (lf 1035927981531652230) (lf 12765570287955625001034) (lf 3506553) (lf 1035927981531652230)) (node (lf 102816619602099) (lf 1630362445917470794) (lf 102816619602099) (lf 102816619602099)) (node (lf 4228309039) (lf 139104933028053) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 7305658333200028598407) (lf 127007486173319) (lf 136904768684216) (lf 7305658333200028598407)) (node (lf 5972877333) (lf 120410953392339) (lf 3440975) (lf 5972877333)) (node (lf 102816082649227) (lf 16980353243) (lf 113261912113206) (lf 102816082649227)) (node (lf 11437260579666835947542) (lf 132507057627309) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 13624500363) (lf 1663051) (lf 1056831) (lf 13624500363)) (node (lf 1279072873453092876) (lf 16443482325) (lf 3359079) (lf 1279072873453092876)) (node (lf 34637770743847) (lf 1892455) (lf 1982578) (lf 34637770743847)) (node (lf 101717040857256) (lf 1974385) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 13892706443) (lf 1053955576194228362) (lf 3522835) (lf 13892706443)) (node (lf 30239724199943) (lf 5973401673) (lf 3359091) (lf 30239724199943)) (node (lf 7583703087) (lf 136905372803303) (lf 7583703087) (lf 7583703087)) (node (lf 1548349) (lf 134156727894194) (lf 1548349) (lf 1548349))) (node (node (lf 172051) (lf 13893197967) (lf 3424567) (lf 172051)) (node (lf 12416524455) (lf 121510733439179) (lf 3416479) (lf 12416524455)) (node (lf 133603213631667) (lf 15906726115) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745097) (lf 1135041812513849524) (lf 1745097) (lf 1745097))))) (node (node (node (node (lf 1204363) (lf 56630687948871) (lf 13872528070710125199416) (lf 1204363)) (node (lf 5838659591) (lf 925775) (lf 3391803) (lf 5838659591)) (node (lf 15637881001) (lf 990912328639266970) (lf 3473791) (lf 15637881001)) (node (lf 1089973376486105234) (lf 1062978719843958954) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 5033287691) (lf 1035945575865442438) (lf 14020102025498824900668) (lf 5033287691)) (node (lf 6107127827) (lf 133605361344659) (lf 3473751) (lf 6107127827)) (node (lf 1053944579064422538) (lf 1135028616763703500) (lf 1523770) (lf 1053944579064422538)) (node (lf 101717107859607) (lf 1974507) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 13691363466) (lf 58829174300683) (lf 8658034801) (lf 13691363466)) (node (lf 1237135) (lf 12617996332616565440534) (lf 3391851) (lf 1237135)) (node (lf 11142112669538808283150) (lf 1612345848116068390) (lf 126457662455886) (lf 11142112669538808283150)) (node (lf 11584834534455803985946) (lf 132506990739632) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 122893) (lf 761933) (lf 3309861) (lf 122893)) (node (lf 100617059360903) (lf 16711885015) (lf 3539315) (lf 100617059360903)) (node (lf 63225610018867) (lf 136904835670185) (lf 63225610018867) (lf 63225610018867)) (node (lf 8389107771) (lf 68727329415221) (lf 8389107771) (lf 8389107771)))) (node (node (node (lf 9597689991) (lf 127007486189767) (lf 136905641238745) (lf 9597689991)) (node (lf 14429642899) (lf 63227757764691) (lf 3162431) (lf 14429642899)) (node (lf 58827831877675) (lf 1810525) (lf 117659421818926) (lf 58827831877675)) (node (lf 16443154611) (lf 62129722712109) (lf 16443154611) (lf 16443154611))) (node (node (lf 11476770955) (lf 860233) (lf 139104664395965) (lf 11476770955)) (node (lf 14698111123) (lf 7852499029) (lf 3391835) (lf 14698111123)) (node (lf 15906218155) (lf 1810649) (lf 131953878499386) (lf 15906218155)) (node (lf 101167352037526) (lf 1925351) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 5301723147) (lf 129207314784459) (lf 3350935) (lf 5301723147)) (node (lf 1417385) (lf 118211661586583) (lf 3178861) (lf 1417385)) (node (lf 11745452199) (lf 15638257863) (lf 126458467762266) (lf 11745452199)) (node (lf 103916399583387) (lf 1666395641519816786) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 10403111059) (lf 15906611405) (lf 3440943) (lf 10403111059)) (node (lf 819750800968704134) (lf 1117012018962530504) (lf 3408249) (lf 819750800968704134)) (node (lf 63225610002451) (lf 59930565173323) (lf 63225610002451) (lf 63225610002451)) (node (lf 138551150149804) (lf 136905641320629) (lf 138551150149804) (lf 138551150149804)))) (node (node (node (lf 11208417415) (lf 127007083520135) (lf 136905574121688) (lf 11208417415)) (node (lf 14429905047) (lf 50033618214931) (lf 3227973) (lf 14429905047)) (node (lf 102816082665643) (lf 8389369941) (lf 133052584837166) (lf 102816082665643)) (node (lf 16443220149) (lf 139104127639725) (lf 16443220149) (lf 16443220149))) (node (node (lf 13624270987) (lf 14564270217) (lf 139104597278908) (lf 13624270987)) (node (lf 120409073868947) (lf 14832836821) (lf 3539291) (lf 120409073868947)) (node (lf 15906349229) (lf 15705358563) (lf 1884262) (lf 15906349229)) (node (lf 8120639541) (lf 1892527) (lf 8120639541) (lf 8120639541))) (node (node (lf 43433863536651) (lf 129206509461643) (lf 3514795) (lf 43433863536651)) (node (lf 1368103) (lf 118211594469526) (lf 3408241) (lf 1368103)) (node (lf 1450033) (lf 1908841) (lf 133056342933606) (lf 1450033)) (node (lf 103366643761306) (lf 134706483716307) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 14161240211) (lf 43435743043599) (lf 3326259) (lf 14161240211)) (node (lf 1384489) (lf 12765570287955625000986) (lf 3187075) (lf 1384489)) (node (lf 133602945179827) (lf 1630362445917470762) (lf 133602945179827) (lf 133602945179827)) (node (lf 1432179320012849198) (lf 139104933028021) (lf 1432179320012849198) (lf 1432179320012849198)))) (node (node (node (lf 11275411590) (lf 127008023044231) (lf 2072701) (lf 11275411590)) (node (lf 1261056275651919880) (lf 120410819158163) (lf 3457359) (lf 1261056275651919880)) (node (lf 129205167055019) (lf 139103053766869) (lf 119858981978166) (lf 129205167055019)) (node (lf 11437260579666835849238) (lf 139104127393965) (lf 11437260579666835849238) (lf 11437260579666835849238))) (node (node (lf 7453250302387237781643) (lf 50033081294923) (lf 778303) (lf 7453250302387237781643)) (node (lf 1279072875734843412) (lf 1761367) (lf 3424615) (lf 1279072875734843412)) (node (lf 34637770711055) (lf 57731273482279) (lf 2031736) (lf 34637770711055)) (node (lf 136351858458792) (lf 70926084186217) (lf 136351858458792) (lf 136351858458792))) (node (node (lf 11745222791) (lf 1053962173263995018) (lf 3522841) (lf 11745222791)) (node (lf 56628540203047) (lf 8120901719) (lf 3391859) (lf 56628540203047)) (node (lf 131953275027628) (lf 136904835915977) (lf 131953275027628) (lf 131953275027628)) (node (lf 4094124085) (lf 134156727763122) (lf 4094124085) (lf 4094124085))) (node (node (lf 434197) (lf 13893165199) (lf 3473719) (lf 434197)) (node (lf 11342766217) (lf 121510733439131) (lf 3359103) (lf 11342766217)) (node (lf 133602945163411) (lf 15906726091) (lf 133602945163411) (lf 133602945163411)) (node (lf 1745101) (lf 1135043461982617780) (lf 1745101) (lf 1745101))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14322adc2a105a1 0x80c168455d82ba 0x158628084bc8abf 0x158e25f84f308dd) (w 0x13622b2c4f309e1 0x10122b3c4f109e6 0x13fc220456986b2 0x1404276456b88b6)) (q (w 0x13fe28084fe8adb 0x119a2b7c56109d9 0x7e406684990972 0x15c622a84c08933) (w 0x3f40d645738692 0x13fe27f84ec8aeb 0x5022b6c56d08f1 0x1424220457781be))) (q (q (w 0x15e60f9850c8a13 0x11d22bdc1130285 0x25c065447589ee 0x15fe0ca83fe8afb) (w 0x160600d821301e1 0xd6420685670785 0xb522c1c4430716 0x62c0c1458586a6)) (q (w 0x4b409784348b0f 0x14d418e85408b13 0x16361f583de8b17 0x127a2c7c45b09f1) (w 0x12ec250449f89b6 0x1646229847c8943 0x122a2c9c5010959 0x13f4243445788ae)))) (q (q (q (w 0x115e22b84b48b2b 0x11022c9c59309f1 0xc8c10045058a0a 0x11542384597864a) (w 0x166e1dc850c8b33 0x2cc004459d8a62 0x15342d0c0af0b3f 0x11e22d1c32b065a)) (q (w 0x13cc25245a58a02 0x11c426d8506894b 0x169e0a284718882 0x514239c45908e5) (w 0x129424e45a98956 0x16b619082008b57 0x14d22d7c4fd09f5 0x1dc17b80090166))) (q (q (w 0x18c06545b18516 0x16d624a81f88b67 0x113e066844f08d1 0x76a234c3eb0835) (w 0x2d406545b7806a 0x16ee02e80088b73 0x14c22dec05b0195 0x7d428645bb8b76)) (q (w 0x2c405680088b7f 0x16562ca847a8b83 0x12ba2e1c3eb07b9 0x171625184af89fa) (w 0x110c29f45c785ee 0x172e2cb83308b93 0x14fa2e6c3eb082d 0x15c425345cf888e))))) (q (q (q (q (w 0xc122e9c3470ba3 0xa542a745d584aa 0xa5429e45d78aae 0xd641a345d98a6a) (w 0x2bc19485348bb7 0x168e2d185bb0a66 0x71a2eec5010989 0x13822efc1e70226)) (q (w 0x140426e45e189e6 0x178e0c881ee8a03 0x11ea2f2c21b0039 0x13722f3c4df09fa) (w 0xf442c7c4290b1e 0x17a621d816d03ce 0x222f5c4ed0819 0x7522f6c095011e))) (q (q (w 0x13ba2f7c18b0322 0x1122277c4250b5e 0x423285f189ee 0x43408a85f3819a) (w 0x17d60ee81d4822b 0x13b226fc4fd09bd 0x179c0ce45018a02 0x51a2fbc43f07a2)) (q (w 0x112400045f98226 0x23400444498896 0x15b4206444b8126 0x13f4236456d833e) (w 0xc222fec4870bf7 0x37c0cf45ff816a 0x116622c848c8c03 0xd22246c3e50851)))) (q (q (q (w 0xd642f5460381be 0x18161ac840c8bd7 0x16b2303c3e30865 0x1684186431f863e) (w 0x182615c83fa8b5b 0x132a305c2ff03ad 0x65c219460d89b6 0x65c1fd460f8872)) (q (w 0xde2308c4390866 0x13f426346138226 0x185e15a82aa8c2b 0x138627084f30991) (w 0xdea30cc3cf06ea 0x70a270c3cf09c2 0x17ec263461b88b2 0x187606f819a8bf7))) (q (q (w 0xcc230fc2bd0871 0x18c2864621863a 0x181621d86048c47 0x79c312c38b0855) (w 0x189e21d830f0b16 0xc1418580770b3d 0x18a61d885308b3f 0x15d2315c533065a)) (q (w 0x3d4078807900e6 0x168c2dd83b5061a 0xcb4298828100c6 0x168e29983290a6a) (w 0x168c316c0610501 0x168e299832d0a62 0x168a317c2b10661 0x14cc196853104fe)))))) (q (q (q (q (q (w 0x18ce1ff83dc8c63 0x69c06882ab083a 0x3d407880730352 0xc3431883b90196) (w 0xcdc1188233063a 0xc6418d8201041e 0x14d400d85a10616 0x14cc19685310652)) (q (w 0x14fa0d3c62b0b46 0x10e42a045a3836a 0xde40ee81e70712 0x121c2638631838e) (w 0x44c0a0846d08a2 0xee42ce853b0aba 0xc0405a85270756 0x35c21f80cb0146))) (q (q (w 0xca429a832d0a62 0x8f431585390a66 0x3d2315c017034e 0x23431ac3b9076a) (w 0x18ac2d080090196 0xcb429881a704aa 0x9f429983290a6a 0x69c299832d0a62)) (q (w 0x18400b80ca834f 0x64c15d80808c57 0xb84100407b80f6 0x20616b82d3041a) (w 0x2403b827b05ad 0x25c13e80cb0076 0x8c41114193834e 0x18de16b82d30577)))) (q (q (q (w 0x2403282a301d2 0x25c2d080cb006e 0x69c298832b0a6a 0x83416a41938326) (w 0xacc198463985ca 0x204100863b8562 0x6540df40818c72 0x2ec0be81ad07ba)) (q (w 0x92c15683370c56 0x3b400280030492 0xb9410082e701c6 0x6c16a82d70562) (w 0x18f60c98017034e 0x14d431fc3030195 0x18f429846418656 0x5c00d82d70c82))) (q (q (w 0x64e0d381930026 0x18f600d80130502 0x12fc1bd82750691 0x11bc2288453098e) (w 0xcd4089814708da 0xa1c29d4275887e 0x14e4321c3a70c83 0x149c02a82750c8b)) (q (w 0x32c15080b50a7a 0x18f4298832b0a6a 0x39c16b85370a1a 0x4c00b801b01da) (w 0xe1a31ec1a701ae 0x160401a80cf074a 0x2419c8153074e 0xa8410082d50b0a))))) (q (q (q (q (w 0xacc18d832f0546 0x32c2cf830d063a 0xa8418643a58b42 0x167c19785848b03) (w 0x143413a85370c8f 0x14e4065804b01ae 0x160429e8097074a 0xcac29a863d0b42)) (q (w 0xb4a13ac1a70326 0x7ba1d2c307065e 0x5d418e80f1019e 0x76c0eb859f0c8e) (w 0xd402d82750a4e 0x32c1d282a30012 0xcac29a80970b42 0x64e31e8193034e))) (q (q (w 0x32a13ac4f3097d 0x64c29882d704fe 0x3c21d2c1a7012e 0x158c1a344f38aea) (w 0x15741ac81130282 0xec42ce853b0a72 0x170429383ab0772 0xb9c29b853f074a)) (q (w 0xb5c16982030432 0x14c431e80d7087e 0xe960d380970326 0x44c0a085fd0391) (w 0xec429d85390aba 0x3f40d681630756 0x35c21f850d01e2 0x170429380a30a62)))) (q (q (q (w 0x69c04b81930c7a 0xed40c985310772 0x3c22b1c1930a62 0x1e40d680fd076a) (w 0x158c06585bb00c6 0x18f40d38097074a 0xcc20c9c1930a62 0xc6c10043a58592)) (q (w 0x5c00d82d68ac7 0x18f615b82008aeb 0x3d2323c3350691 0xed40c986498772) (w 0x4c00d82808c97 0x16b2325c64b0c9b 0x14c419585350aea 0x16ea2d6c1a70c96))) (q (q (w 0xb522ddc53100c2 0x18d400b864b8036 0xb8429a832b0a62 0x16b40c981a7053a) (w 0xed432686488c9f 0x122324c1930a62 0xedc01f80f3019e 0xc6c2d0805b029e)) (q (w 0x40407f823a81e7 0x3cc07a80ef0426 0x2418d820105ca 0xa8c32781930b3e) (w 0x16b4324832b0a6a 0x10dc2a040ef834e 0x7141f183e503ba 0x114427684870812))))))) (q (q (q (q (q (q (w 0x66c23c847b08b6 0x28c05a852702da 0x8040da831b0616 0xb6417382e50a7e) (w 0x146c06b843f0876 0xa8429e864f0326 0x16b4324832b0a6a 0x5c00d82d5034e)) (q (w 0x14fa077c1a701de 0x3ce1f183e5082e 0x14c407fc3ad0c81 0x64c1a9827b01ea) (w 0xb5a07ac01b01de 0x3d40d382a3011e 0x11ee31a8530829f 0x64c0a785350656))) (q (q (w 0x2bc065414f8012 0xb4417e83308b5b 0x14d40d382e501ea 0x64c23d80ef0656) (w 0xa7417082d08c6b 0xcac29a82510402 0x53c31a80f5034e 0x53e0c9847b01de)) (q (w 0x5041a283710785 0x11ac25e84d906e3 0x13c423dc45b08a6 0xd642ae860509da) (w 0xb64173853f036a 0xb5429b853b0a72 0x16741dc83ab0762 0x10fc21d8273076a)))) (q (q (q (w 0x64c28d81a701ae 0x3d60a7801701ea 0x3bc0d3863f0ae9 0x14d40a780170026) (w 0x3be07a85310656 0x10fc24284c50c61 0xae411b820081eb 0x168400e8331029f)) (q (w 0x71c0ee843704f6 0x132c18084550912 0x9b41bc825d04be 0x8f4077843f0712) (w 0x64e29c803b0146 0x97c0a7801d0b41 0x14ca0d3c03b01de 0x2ec194807705ae))) (q (q (w 0x69c21946318a6a 0x14c412483010662 0xc0c16b8533065a 0x9720d3c03b0c62) (w 0x14ea31ac03b04f6 0x15a41ab8131078e 0x13b420281ed0a6e 0x65c10f82d90a7e)) (q (w 0xcc4173845b07c6 0x3d421984390b42 0x14c4130832d0a66 0x69c31a826b04f6) (w 0x8f421d85390326 0x64e293803b0146 0x93c298832b0a69 0xb9410041a78496))))) (q (q (q (q (w 0x14cc169824b85c2 0x14c412d832d0606 0x20429946358076 0x18d412985350652) (w 0xee412e4081834e 0x7b231ac0810076 0x10e40cb81550262 0x18d4135826d0866)) (q (w 0x64c08581130a1a 0x149c040853901de 0x6d40d7851a8327 0xcfc1bd463f8366) (w 0x11b4265840d028e 0x116c228845509da 0x71c07a84870912 0xeb428680550226))) (q (q (w 0x14dc31f82870a76 0xb9c10f82d90a7e 0x14cc2d0833105ae 0x14c4130832d0606) (w 0x8f4077843f0876 0x20429c803b0146 0x18c2206c26b03ce 0xec206824904f6)) (q (w 0x9ee0c985410a4e 0xe2c206c3ab0a75 0x122422a84cb06f2 0x18d42868113038e) (w 0x15040f3827b04ba 0x28c11e843f0326 0x149c04085390076 0x9ee10d82d68327)))) (q (q (q (w 0x98601d80b504c1 0x13b427880df08f5 0xd64302855d0a36 0x41429b853b035e) (w 0xed42ce83b90756 0x179429f80210c7e 0xcc42e082d905ce 0xca40fd826b0a66)) (q (w 0x9cc05a853504be 0x20429c819304c2 0xec077843f0876 0xbb410040818196) (w 0x202130c2b10327 0xea4320427d84fa 0x179606781be88f7 0x61421981af03de))) (q (q (w 0x76c0eb818d0c12 0x18c608581130a4e 0xf8c1f284330a81 0x14dc19a863109c2) (w 0x17c29c850d08f6 0x2413681a70a7e 0xbf412582e70a7a 0xa2c15083030546)) (q (w 0x8f407782d705aa 0xcac29a8081006e 0x9f4298832d0a66 0x13861358308834f) (w 0x2415182d30496 0xdc0d380150b42 0x14cc19585350102 0x20613e8531065a)))))) (q (q (q (q (q (w 0xf4a0d3c24b0661 0x5b41f284090a02 0x6bc21b851b0a82 0x34408281ed0c12) (w 0x18fc2938021019e 0xc2c2cf80b5003a 0x14f404080ef0876 0x7ec145853f05b2)) (q (w 0x204062830a84fb 0x18c608985268a03 0xb54173850104f9 0x9f616b82a1034e) (w 0xcb4298862d0b3d 0x9f6040827d0a66 0xb52280c5bb0501 0x15bc1a2462d8496))) (q (q (w 0x6d406f83590c0a 0xb9c28d83350a7e 0x6c429d853905b2 0x14dc1d583b10662) (w 0x1e4152853d076a 0x18c28685bb01de 0x20419485330502 0x9f429a832b0a62)) (q (w 0x14d4194853305ae 0x15742c1427d84fa 0xc9429f85410c7e 0x14e416c824b05ce) (w 0xeac1d882d50a76 0x14c41da85370772 0x18b22b7c27d01de 0x15bc19585350636)))) (q (q (q (w 0x82c08a456f84fa 0xddc1a4835b07ce 0x131c25f83c3084a 0x114422984d509f2) (w 0x11ac236846f08b6 0x146c19a80df028a 0x1e415381b10a7a 0x14e4186838b0aba)) (q (w 0x1ac05785370a76 0x16ec1da83ab0762 0xa041dc804b0c46 0xca429885350b16) (w 0xc3c2b78533065a 0x3bc21f843b04fa 0x6541fe406b8102 0x2213ec417083a))) (q (q (w 0x75c00a8079006a 0x2d418680cb03aa 0xf9e0ee81e70a4e 0x32c299832d0b75) (w 0x12fe17f82a1054e 0x14cc108832d0a61 0x20418682d30b42 0x22263c06b0462)) (q (w 0x5b415185270b6e 0x58c0d8851b0a66 0x13e422d84dd07a6 0x3cc2988429065a) (w 0x32c29e801504fe 0x131c14582ff097e 0x804118823307ce 0xc3c2c583190636))))) (q (q (q (q (w 0x1ac04080ef0876 0xcfc1bb43e78a6a 0x132c25fc3c30282 0x114422a84d508da) (w 0x1214243848908b6 0x10ec0f3838b038e 0x7b2242c113087e 0x10dc1ee839f031a)) (q (w 0x12142a083eb0866 0x14ec29c83370aba 0xee41d583b10a6e 0x1674177821d0a4e) (w 0xcb42cf80b50a62 0xb2410085330556 0x28c03b82310562 0xf9c1858331060a))) (q (q (w 0x20629a806b0102 0x1aa10ec3190ac5 0xb26195853104fe 0x13641a1836f0785) (w 0x116c22984bd01ea 0x157408984ed09e2 0x14e429383590c0a 0xec405185c10a76)) (q (w 0x18fc16480cb0756 0xcc416c82e70a7e 0x86c10180ef0876 0x14dc1dc850d00d6) (w 0x14cc1958531076a 0x14c207ac0810652 0x1ac040832b04fe 0x149c2ae84848593)))) (q (q (q (w 0x28c2e0853b0a72 0xb2406583ab0762 0x14dc07a85970a82 0xed431c821b0a1a) (w 0xca429885330772 0x1ae03580810656 0x57a040c2df0811 0x140207ac161019e)) (q (w 0x834168807305fa 0xc64100806b04e6 0x76a0afc31b0496 0x17dc0b0c52702c6) (w 0xb2603580830bd2 0x14dc1b7c3350a71 0x1216063806a87cf 0x5b40f3858f07a5))) (q (q (w 0xea429d44878876 0xcd41c585370913 0x7740eb81210a72 0x131e21d8429084a) (w 0x50c29b815d0911 0x14e4286833500aa 0x76c0858121023a 0x11ac26e83d302c6)) (q (w 0x149c26384f908b6 0x1902244c43f090e 0xf94079853f06c6 0x16540ce44898912) (w 0x42c0b681e70386 0x1240ea803f0a4e 0x6f406981910316 0x14fc20d83670366)))))))) (q (q (q (q (q (q (q (w 0x10fc1f183e501e6 0x12628d806b0106 0x62c0da841b0a7d 0x58c0c285f7031e) (w 0x13e421481dd03aa 0xf3c29384dd08b6 0x10ec2448049090e 0x14f428d806b0106)) (q (w 0xa2c17e82a1090a 0x804178858b061e 0x23c18d824b0632 0x14c42f680b3012e) (w 0xb22024c06b02be 0xc3401e825906de 0x3cc13e853f036a 0xbc42c5830f0a7a))) (q (q (w 0x3ce059831d0632 0x10740f780cf0379 0x63c0c183ff03ae 0x96419b83e107b6) (w 0x14dc0798581007a 0x12416882330426 0x17b4047851b0166 0xc6c100824b012e)) (q (w 0x1260358319063a 0x69a079c5ed00d5 0x3cc024830704a2 0xcc2079c0f30166) (w 0x3cc03582cb0092 0x3ce08181bc8093 0xf0c0cf85a509a9 0xd5c1f1841682bf)))) (q (q (q (w 0x135427c83c3084a 0xd5c20e41a78876 0x12f40cf83470366 0x10fc0d3845b08f2) (w 0x6d41ac815e8593 0x15741c582c90a7e 0xec406f853b0a72 0x15042ce83b90756)) (q (w 0x86410685370b2e 0x20c21f843b0406 0xcc418780970a36 0x14d4195853100d6) (w 0x13041b8415f8092 0x114c22a84d508de 0x11e423e847f08b6 0x10ec0da8359033e))) (q (q (w 0x6f2164c0df087e 0xf741b3836f8316 0x14fc1f584170836 0x14dc29d855d0592) (w 0xc9c1008539066e 0xed41dc83ab055a 0xacc13582570b3a 0xcc40af82d10502)) (q (w 0x16ec2f685310106 0x25c28d808f0656 0x57e03580490a6a 0xb34125824d0501) (w 0x16ec2f6853102be 0x12429a808f0656 0x41c1b4404980d6 0x1aa0afc4170836))))) (q (q (q (q (w 0x44c0b0424d8186 0x11e40a081a10216 0x14fc0d3845b08d6 0x37c1c5855d0592) (w 0xeac29b853b065e 0x10fc2ce83b50772 0x146c12985390106 0xcb429882550896)) (q (w 0xc3c126806b0a6a 0x12429983290b16 0xca429a824d0612 0xde20b0c0490a66) (w 0xb2429f41a78c1a 0x14dc29d82610aba 0xed41dc83ab0662 0x14e412480830b3a))) (q (q (w 0x954225851b04a6 0xbf4035832d0a62 0x14cc194853502c2 0x4414041618092) (w 0x162c126c59f0032 0x14c2129c5350a62 0xca40b08535049a 0x1ac0248533065a)) (q (w 0x131426b84be849b 0x13ec22d845108d6 0x10ec313811309f2 0xca41dc850d087e) (w 0x124299832d0a62 0x6ac08c85e284af 0x149c0be81db03aa 0xe2c2ae809b04ae)))) (q (q (q (w 0x2429b853b0a72 0x6410783ab0762 0xbfc15585bb0502 0x94c20f80ef00e6) (w 0xee418d820100d6 0xca429a824d0632 0x124299832d0a62 0x6414040ef82c2)) (q (w 0xc32126c5a10192 0x14c4035824d01de 0x14cc1948535065a 0x3c2024c1610092) (w 0x13cc0d8406b81fa 0x116c27c842a81df 0x42f8849482c3 0xecc19b424d83f2))) (q (q (w 0x65c1ff4253876e 0xa1c2a94257885e 0xb260be81b084c3 0x10e218cc17d03b5) (w 0xae4219437183ba 0x11461b384168877 0x114e217819703dd 0xf6a110c2310441)) (q (w 0xba420b4455857a 0x41c20d445b86ce 0x1384186446b882e 0x11f60be83e088f3) (w 0x121622084ff0811 0x12bc281448787ca 0x125622082f50913 0x8fe11f82450499)))))) (q (q (q (q (q (w 0x972122c2e705a5 0x12f618483050076 0x12fe0c783d907f5 0x12b2260c26f0745) (w 0xdd20b0c2f502c2 0xa3412644ad8716 0xbac0c9428d852e 0x132c26d84b28327)) (q (w 0x13161bd82f5052f 0x12ec27244c78486 0xf72265c4b5079e 0x48418c44d782fa) (w 0x136e07d80f089b3 0x13f426ec5030881 0x109621284e189f6 0x12a2278c05d0195))) (q (q (w 0x116428544a98976 0x72622081c909f7 0x142c241c4930905 0xb4a27ec441033a) (w 0xcc227fc2d10032 0x88c168450185b2 0xb9c0af450389fe 0x15be17383308ac7)) (q (w 0x6b42c1c01701e1 0x3442c1458f8356 0xcc22c1c1ab035a 0xd641a1459584de) (w 0x7e624b81f88b3f 0x105a24bc19703a9 0xfac21945e386ba 0x17c620981ac8bd3)))) (q (q (q (w 0x17de127831b0609 0xffa302c10106d1 0x188e1ed83e1031e 0x140a283c5070881) (w 0x12ec25a462785ce 0x18b605c830c896b 0x7160e284fb0881 0xbda27dc3230865)) (q (w 0x10ca244c4410912 0x86416846358b2e 0x192607181b08c7f 0x15a212bc2bd04ad) (w 0x1242d84569888e 0x622680008b63 0x332036c45d00d9 0x119c066444d88ca))) (q (q (w 0x7de24781f6819b 0x1182220c50b0881 0x124c22f445d8976 0x1186249846288bf) (w 0x7da036c49300d9 0x13ac0fc41f789ee 0x625c800083f3 0x12fa231c49108ed)) (q (w 0x7cc2ef4465856a 0x11de05185b088cf 0x126a247c26b0661 0x541114491895e) (w 0x12e600981b08927 0x125225dc4af09b9 0x1e41ee44958486 0x24c26d44bf8552))))) (q (q (q (q (w 0x3ba26dc1ad0356 0x48a275c00500e6 0x76c27bc1d5025a 0x16c600380770a17) (w 0x9e22efc2510615 0xacc22a45ab8b56 0xf7415a83e088ab 0x10dc09b83a08c9f)) (q (w 0xbe227dc4fb0ca3 0xc54055842b0b26 0x1cc154459383ce 0x195601a81228ca7) (w 0xbe232bc28b07bd 0x13dc18c46598976 0xc6c2b744f782fa 0x197624882f48cb7))) (q (q (w 0x197e17b85c50585 0xd0c17a84b50985 0x9e2330c243040e 0x18342534663893e) (w 0x81c19a82c106ea 0xcc2332c2950486 0x1944219466785d6 0xb4a334c3f50ca3)) (q (w 0x1e4275466b8516 0x28c0b181d489d7 0x19be2f084b08cdb 0xb5a265c4cb05e9) (w 0x113c2694671802a 0x184415b843a889f 0x80c14582d08877 0x1cc15644d385ea)))) (q (q (q (w 0x84c339c2d505a2 0xfce1f983dc8ceb 0x19de01b826d04b9 0xb4233cc20305a9) (w 0x7ac091467b8426 0x15fc2c1467d83b6 0x6340c2458387fe 0xaaa33fc1db03ae)) (q (w 0xb02340c30b00ee 0x1e42d84683840e 0x19d2342c2ab0b63 0x974185467583fa) (w 0xaac00380770d0f 0x5f40d54689897a 0x1a3610a82d48d17 0x61a347c3990865))) (q (q (w 0x1a460d881af0316 0x1a4e0d982d90835 0xb8e17482e30401 0x9f234ac2bd04f9) (w 0xc1234bc1fd06c6 0x1d40c246818d02 0xce234cc1d303ae 0x17841e74339875e)) (q (w 0x5ec0d8469b8a0a 0x1a7e0cb83fc8d3b 0xd84350c1bb0839 0x1a9618783308d47) (w 0xda61b480d107f9 0x932341c2950d05 0x17c41ee46a78622 0xc7e18f85e88be3))))))) (q (q (q (q (q (q (w 0xc12354c137086d 0x17a2355c26f04da 0x1aac17143218642 0x5f40ea46ad8542) (w 0xb8c35683208d5f 0x1ab61cd84348643 0x163a25fc4bf07b5 0xfd40af46b182fa)) (q (w 0x19a410043f583fa 0x8041ca86108cd3 0x7f410686728d67 0xd0e10183428d6b) (w 0xb4a35bc26b0c79 0xb4a35cc2a50122 0x6040ed46bb854a 0xa7e14f83088d7b))) (q (q (w 0x18fa35fc2b10559 0x86610c82d500e6 0x184231fc4a909c9 0xe82360c1ff0732) (w 0xa5416146c383fe 0x1b1e14a82c08d8b 0xb1a2f5c56b0bd5 0x71a364c2f50b8a)) (q (w 0xc6c340445788ae 0x1aca365c19305ce 0xfdc20d46b38b2e 0x133625084cc8d9b) (w 0x67a367c459038d 0xae41fe46d18906 0x6bc04681868da7 0x2ac17b46d58356)))) (q (q (q (w 0x1b6610d82d48daf 0xf6a36dc0390011 0xaa215cc2b90562 0x63421b46dd8562) (w 0x1b1c14a85c68dbf 0x194e15886528b8f 0x16ae10385ab0d05 0x171617d85c50581)) (q (w 0x1b860bc83ef07b9 0x1b8e0e980b10245 0x1b960eb807503a5 0x82373c0ab08cd) (w 0x1a5420b46e9820a 0x9f41b4815e8d2b 0xf3c2f3819e86d3 0x105c20e83e30366))) (q (q (w 0x1bae23981428bcf 0x7ba2d6c08f0b59 0x1bbe09886ed831a 0xb52378c1a903b5) (w 0x86c13d86f38d7e 0x1bde03880088deb 0xf841ed818f0305 0x1bee1c884268df3)) (q (w 0xf8237ec2a107c1 0x1bfe15083db031e 0xa8437f818307c1 0x1c0e2fe81c68e03) (w 0xde2382c5fd0385 0x84c10045fb8bf6 0x3f40c381ac8e0f 0x1c2634880f101a2))))) (q (q (q (q (w 0x36e07080db0be5 0xa02385c16d07a5 0x8f4140470d8606 0xf4e26f83d28e1f) (w 0x66a0a0c4730281 0x8cc16a471182da 0x10bc34f4713846a 0xb4c00a82ba8d3f)) (q (w 0x1c140a342bb85ae 0x19e616c86788e0b 0x75238ac3eb07b5 0xed419b467d8cfa) (w 0xaac159830a8e2f 0x24c37b462d8c5a 0xaaa38cc1af0356 0x7840e1471b8566))) (q (q (w 0x10e20b2c1f102ca 0xcd41bb41e1873e 0x8cc112471d8226 0x1c8611882248e3f) (w 0x10602080430be5 0x60a021c3eb09ad 0x9ac0c683870396 0x1c8e1ca8433086a)) (q (w 0x10d417e81cb070d 0x10c430547258866 0x10dc0e6830a8c17 0x1c941bf83810c16) (w 0x8d425f84190b0e 0x1e4391820105c6 0xae41f583dd07b6 0xe5c0f5843486ff)))) (q (q (q (w 0x11ac2c3818b01aa 0xf6c03c837f0836 0x14a21bfc3eb07ba 0x11c40a34381850e) (w 0x16fe2df851a88e3 0xc2a2d3c0df0b4d 0x1432127c24f0636 0xc9c198460b8c3a)) (q (w 0x1c8e05a81d68c3b 0x75a30dc61b0881 0xacc15647258162 0xa1c29842ff85fe) (w 0xf74327857e8e4f 0x1ca602f80088aff 0x1ca2395c0750361 0x2c4004472980b6))) (q (q (w 0x17040f985268e5b 0x1cbe07480ed0a1a 0x3ac0f885c10a4d 0x3ae39785bf0a36) (w 0x14c22bcc5790a4d 0x81c299472f876a 0x6440e947318a6e 0x1cd615982a88e67)) (q (w 0xc3423c806304b9 0x187e30f83fa8e6f 0x10ca39cc0350195 0x46c2d846a98d52) (w 0x17c065473b83b6 0x1cce0c587328e7b 0x1cfe08180fd02a9 0x6fa1fcc61f07f1)))))) (q (q (q (q (q (w 0xee4111461f85ce 0x8c403a81b101d2 0x2403b82d705a6 0xd4c0774741812e) (w 0xb5c03a81b10e82 0xd4e04b800900ee 0x1d0604b80eb01dd 0x164a3a1c25307b9)) (q (w 0x6543a145938486 0xab40d180fd0c3e 0xfac0df47458562 0xccc30e83dd032a) (w 0x1a9423b461d8692 0xab430e84c3096a 0x80c11181fb03fa 0x1c29b874505aa))) (q (q (w 0x3f406b83530166 0x68c3a080e90c6e 0x68c3a083b9012e 0x158c389841681d3) (w 0x18dc1ec81bf0c3e 0x1cfc1db83ad0772 0x6c4348818b0af2 0x1c019803901d2)) (q (w 0x6c2019c09706a6 0x18c15d807902a6 0x15f404b805b0012 0xe0429740338066) (w 0x15e41db803280c7 0x39c0c581b08067 0x492074c579037e 0x15e402f81550766)))) (q (q (q (w 0xc067810301fa 0x49404b80e8824b 0x104c1ed40e98066 0xa8405d412585a6) (w 0x1a440658253024a 0x3a42bc80e700be 0x25c0198003000a 0x149c0f8851a8067)) (q (w 0x6c37940338066 0x1ec16940e98aea 0xc3423c825c80f7 0xaee04a873c83e3) (w 0x2415187370b59 0x47c08e80b50576 0x80c33184b28577 0x19042ce435385ea))) (q (q (w 0x11de09d83ad0703 0x7411bc2370dd1 0x3140eb452f85aa 0x6c17382d48b5b) (w 0x6fc05880ad0012 0x3f40d1873303b6 0x11dc2df80970066 0xb2431d82ac8c3b)) (q (w 0x16fc04b80330d3a 0x19dc308463b88ee 0xc741da83af0616 0x198e0df80cf03de) (w 0xb540f5834f04f9 0x198c0dd82e701aa 0x6c40e6818b0592 0x8cc249434f8b7e))))) (q (q (q (q (w 0xb540f5827d04fe 0xb240dd82e701aa 0x124e2df81b10316 0xcc4331c26d0495) (w 0x7bc18e830b0c22 0xd3c24981bf019e 0x6c40e6818b0592 0x32c31d829d0b7e)) (q (w 0xcc04b81b1039a 0x16ea1a7c4770b7e 0x88c1d484938c82 0x8c400a800900ba) (w 0x32c1a782d305ae 0x6c4019869d039a 0xd3e23b85bf012e 0x16b6019861d0b5a))) (q (q (w 0xb2434e82ff0749 0x102217fc5bf012e 0x15041f2831509de 0x10f429a853d0a7e) (w 0xf961e38640874b 0x41c29883a50712 0x187c30484370206 0xb4c31382d9065e)) (q (w 0x86c10a821f05fe 0x2c405a80090a5e 0xb240d985ad0afa 0x6c40c580330d3a) (w 0xd3c23b85bf012e 0x54004421b8c3a 0x15d40d842ff806a 0x15f405881d10012)))) (q (q (q (w 0xd3e04b82d705fe 0xd3c056817b00f5 0x17bc06a407b812e 0x16fc0bd873b069f) (w 0x25c056869d01fa 0x11dc2df821b00f6 0x93c12543a58066 0x62c30f80cf0246)) (q (w 0xac416481b1055a 0xbfc00482d50026 0x1ec04b80cb006a 0xcc23b85bf0436) (w 0xe141ee424f874a 0x6fc06981950246 0x35408d833685ff 0xab417f81b90be2))) (q (q (w 0x3f400d82d50562 0x74400481b101da 0xe9412780b1016a 0x16fc04b821b00f6) (w 0x32a019c4770066 0x197413c407b8dee 0xea419b41d1887e 0x197a127c3a70437)) (q (w 0xfac21a42ff887e 0x9be13783a0874b 0x195a1d0c1e903a5 0xa1c2a2440987c6) (w 0x7ec0fe8326887f 0x10d4137843688ef 0x106c11a860484df 0xd641e144ef8832))))))))) (q (q (q (q (q (q (q (q (w 0x15d61b183c68a5f 0x16b61e383a906d5 0x88a2f8c24305f1 0x18161568673000a) (w 0x113230ec11306ed 0x15cc283447588ea 0x2ac32c4573866a 0x1a54198463b83e6)) (q (w 0xc6c12883068caf 0xb441198502860f 0x1b1431f83d48cb3 0x17042be463f852a) (w 0x197e2e080ca8cbb 0x194a33bc13b0b39 0xaf434f46538596 0x1236221848c8d2b))) (q (q (w 0x1b12312c4450c49 0x1ca42df469f8652 0x1a0e19586828d8b 0x131a243c443090d) (w 0xca42e244c78656 0x1b2619486c88b8b 0x1982365c2eb0d95 0xca43634661865a)) (q (w 0x1ad617486b48d8f 0x171a24ac32b0929 0xcb42d545c78652 0xcb619686648b57) (w 0xc0601d830104bd 0x19c2319c64f0c65 0xcd41a246658022 0x1ba610383468ce3)))) (q (q (q (w 0x1bde0e083ad0af1 0x3c2399c0790c6d 0x6b20c3c187000a 0x88c16a4737831a) (w 0x1cf600881ae8e77 0x7ce37b81f30701 0x106237bc35107b9 0x814146473f86ba)) (q (w 0x1c640738008840b 0x52439580ca8e83 0x32a0a5c08d0296 0x90c17d472b811a) (w 0x1d1e121837a8e8b 0x7523a4c0330359 0x5f42bf474b80de 0xe6c1fc86ac8e9b))) (q (q (w 0x1ac407d868a8d5b 0x1d3e02381388d63 0x1d460aa81a303a5 0x3523a9c2870a95) (w 0xad41fe475582ea 0x1d5e0c98330856b 0x101a1b4c2bd06d1 0x1fc020440786b2)) (q (w 0x10606080bf00fa 0x13fa03fc2a107b5 0xce41c340bf8542 0xce60be81d28183) (w 0x5f434580170359 0x38c3aa81ac8eb3 0xfe421a4017802e 0xb5c118863c87f3))))) (q (q (q (q (w 0xb7c34f423185a6 0xfe436183fa8c7b 0x4c39e43fb84de 0x5f40ba83fc8d87) (w 0x1cf626f83d087fb 0x6b2330c2950cc1 0x3943aa475b8122 0x12323aec1ad035e)) (q (w 0x10a2221c44309c2 0x12d427c82f70812 0x6ba204c5090ad6 0x1b4c20e448d8132) (w 0x2242b644e18832 0x3522b6c1b505be 0x7520dcc1b90376 0x125c26b475f83d2))) (q (q (w 0x14242508278892f 0x1d8e06382808ec3 0x14723b2c5b107bd 0x15ea3b3c54701be) (w 0x17ee0f981130bf6 0x14623b4c3eb0831 0x1d3a3b5c1f303ea 0x7cc3884127824e)) (q (w 0x5060a084408e23 0xa8423c82310611 0x8cc11a855a8e9f 0x2412a86588edb) (w 0x156c1ef834d00e2 0x1adc15e8455017e 0x1d3c2c0876d0402 0x2fe150830908f2)))) (q (q (q (w 0xce20e2c1f30389 0x5ac0d045818236 0x1c2e14a870a8d6f 0x5cc1f4846309d1) (w 0x157429d41738312 0xf7e0be83de87d3 0xe1612983850245 0xbe2231c0d30bc9)) (q (w 0x11d40b8445788ae 0x11d6306837682e3 0xaa2274c6cf0881 0xbe22f2c3e10c9e) (w 0x64a1b9c42b06e6 0xfac21b46cf8732 0x78e0f1844c8edb 0x186a203c447080d))) (q (q (w 0x60a226c1f30226 0xcec1aa461b80f2 0x44c0e1476f875e 0x6540c884348387) (w 0x1dce19a83d48ee3 0xe4a0bbc17707e5 0x18541bd444f889e 0x6aa3bac33509ba)) (q (w 0x184a3bbc18d0322 0x18bc34446138486 0x182630483308c5f 0x1c0e08987030af5) (w 0x7540ed812d03dd 0x1dee10386028ef3 0x1bb21b3c3670839 0xff23bec1d7026e)))))) (q (q (q (q (q (w 0x1a5420d43fd857a 0x1e061f584be8eff 0x14c21b8c30f06e1 0x1904298478380aa) (w 0x7160b181c48f0b 0x10722fac1630be9 0x1d543af435d86ba 0x7ac2c0475f81aa)) (q (w 0xcdc07680088f0f 0x1ba606f86e88f13 0xf6c1ee80790b0d 0xa3e147824c8f17) (w 0x81616182050589 0xf723c6c0df0ce1 0x44c382478f832e 0x1e4602a85448e0b))) (q (q (w 0xb223c9c7770da9 0x6c31b47958022 0x188a3cbc1af05ae 0x194c1ed46238572) (w 0x8823ccc3eb08d2 0x3c23cdc019059a 0x61c36a479d8036 0xe2c21241878b1e)) (q (w 0x163e00180ba884b 0x1b5600480ed0e31 0xc023cfc0b30e9d 0x25c3a4430184d6) (w 0x19de33b85be8e93 0x71a1f4c13b07d1 0x7cc0fb41c783e6 0x15ee0f9857a83ef)))) (q (q (q (w 0x125a3a5c0710e95 0x111c297449782ea 0x1c0e0f987028a5f 0x1cda27dc32309f5) (w 0x34c35647378322 0x115e0f984568d5b 0x169a3b2c1810ec9 0x7cc0e445a783ea)) (q (w 0x13a60f984e88393 0x8123b0c32b0ec1 0xcac2f842058652 0x70e0f981c28657) (w 0x18fa1f8c3f109f5 0xdc31643298652 0x17c614083ba89f7 0xaac15981ff0d0d))) (q (q (w 0x3a432e463f83e2 0x3a604b80c5016a 0x199633280150de5 0xd12343c00709f5) (w 0x15ac19a8377027a 0x14bc26a85610bba 0xcd419445618716 0x15861ac85608de7)) (q (w 0x96e06083b104b5 0xb1434f82070a9d 0x1e8e055854e8f43 0x14be29785670ad1) (w 0x19722b3c17b0011 0x6bc3a080e700b6 0x25c3a4803302f6 0x19ee33d82008ad3))))) (q (q (q (q (w 0x9c23a0c097035d 0xe242974045808a 0x15ea297c3e30872 0x5ec3ad47a580aa) (w 0x5f427982c88eb7 0x96412a83ba8f4f 0x5ec04880ee8f53 0x5ec279869c8f57)) (q (w 0x1794217830a89e7 0x76c19b803d09ae 0x1d7a26cc4d903aa 0x13623d6c1d703d6) (w 0x30429c44d982fa 0x1eb408c875e8f5f 0x136600384d88ebf 0x1a723d6c56703a9))) (q (q (w 0x5ec0ed47b18122 0x14d43a285308f67 0xa9c1f047458a72 0x81c2a547b582fe) (w 0x7f4158873a8f6f 0xa543b9473b855a 0x14f42b985388ee7 0x1edc2ab47b98a6e)) (q (w 0x18da3dbc69f058a 0x16ec2be473b8e76 0x5fc27583e08f77 0x1efe1d385388f7b) (w 0x1eb401e80070c59 0x96431647c18e46 0xd42be4259800e 0x63c36f47c383ae)))) (q (q (q (w 0x16f42d9825c831f 0x16f6398853084bb 0x14f236fc083035d 0x14e429b85270e3a) (w 0x1d403b83e08e3b 0x14c419a87468f8b 0x1f0e3e187c08f8f 0x10da147c299051d)) (q (w 0x1d343ac42998a5e 0x1bd600286f48a5f 0x18d2332c0050cc9 0x13c21cac1fb072a) (w 0xa941f0474d8166 0xec419b47c982fe 0x1f360bd867c8f97 0x18b23e7c6170ca1))) (q (q (w 0x8ea316c0070172 0x944182401f803e 0x2be057829e860b 0x1dda14fc0b30bbd) (w 0x4640f784530dee 0x5f427b831903aa 0x13de05a83af076e 0x16da182c3050979)) (q (w 0x16de32e817d0162 0xa022efc2550c59 0x8342cb465d85fa 0x57e1b4815e8fa3) (w 0x1acc12582a10bed 0x23c35d436985c2 0x156e383855a8bef 0x106c235836f07b9))))))) (q (q (q (q (q (q (w 0x1aee0a881da8d67 0x146a2b5c0490ad5 0x4416a47078b46 0x11142c947d3802a) (w 0x14e429885410716 0x164e024853b0a6a 0x15f416a87d30445 0x12425d47d5812e)) (q (w 0x2ac0f384568977 0x1f6612187d78092 0x1240f981c50811 0x14e408987d8838b) (w 0x1434298830f0a6a 0x10261d38541075a 0x11c602480df08e1 0x88a350c3650d41))) (q (q (w 0xb5423b87d50b1e 0x2ac0e24223812e 0x14ea0e2c30f03ce 0x10240e2858f888a) (w 0x105c1a683da838b 0x15040e28534869b 0x102602a85a6838b 0x1be23eac0490dad)) (q (w 0x1be62fb82d3012e 0x13743edc4af0fa9 0x14d43eec04903e6 0xcdc37c87df8516) (w 0x1f860e0830f0752 0x9823efc7df0cf5 0xcdc37c828b0fba 0x1f840e085310fbe)))) (q (q (q (w 0x7141918325061e 0xdec1a081468fbb 0x1834089824304f2 0x12cc29c8473093e) (w 0x14dc36b8055096e 0xd06024850d03e6 0xcdc1a0828b0df1 0x70418783ad0752)) (q (w 0x173e2e7853a8383 0x1f7429885350382 0xa2c2af85da8383 0x14ec28d86d701be) (w 0x12bc02485370a7e 0x7cc282827509ba 0xa2c36b455f8092 0xe9c2af809705a6))) (q (q (w 0xecc28684dd095e 0x7041d781f3061e 0xe9c2e7455f8092 0x70629a81c10abe) (w 0x1aca2afc0990d19 0x1c4c19b83dd034a 0x105c234859706be 0x7140e0868d87d6)) (q (w 0x6f41be87708daf 0xdf6389809706fe 0xfac23584170b2e 0x7140e086d708d2) (w 0xdfe17285968383 0x14e20e0c1c1038a 0x7162df8531092a 0x12522e4c5c90a81))))) (q (q (q (q (w 0x140c14583ad0af2 0xc3c294852d0752 0x5f42c1452d8b92 0xa2c1d681c509ae) (w 0xc3c1d48503066e 0x70423b852d0b92 0x7141278454838b 0x149a0e2c785065e)) (q (w 0x192c3d3452d8382 0x1e122bcc0970592 0x14d40e28583874e 0x90c02a8278838b) (w 0x192e02485310a72 0x12cc10186d7893e 0x28c06182f705aa 0xb9c35983d90ef2))) (q (q (w 0x15e402486e10516 0x149c1d6850d0a6a 0x189c19b81c1061e 0x71423b82e70752) (w 0x1ace2db800887b3 0xe9c1ecc3d90f09 0x14dc204851a8dc3 0x163c1f485310092)) (q (w 0x88e2bc82228813 0x143411184090a81 0x189c15286e10766 0x71417383d9075e) (w 0xa2c1a941c588ee 0x88e02482d305aa 0xd4e07680990591 0x5f40dc80e50355)))) (q (q (q (w 0x10262c7854087b3 0x15e615982b70a05 0xaf615982bd07bd 0x15562aa80df0a45) (w 0x11a422d837d082d 0x116e024850486fb 0x127c25a84d30c95 0x20c0cf847f0902)) (q (w 0x90c06f80550446 0x168c02485390a6e 0xdfc28685310a6a 0xc3c1d685bf0752) (w 0x14c4320851b038a 0x12424444818b06 0x1204173868c8913 0xdf42cb44d3838a))) (q (q (w 0x120426983eb05ce 0x157c36d437d838a 0x165c1bf86af0672 0x95e3e484d704ae) (w 0x7a406a81050475 0xf5c345846304de 0x84c33d83510696 0xcdc127859706fe)) (q (w 0xaf40e2832504ae 0xce212bc52d06fa 0x18a15ec6af0072 0x18e0e08257074e) (w 0xdfc35c855f0d65 0xdf403181c50b2e 0x7ac1ec80d480c7 0xd4c00482bd03d2)))))) (q (q (q (q (q (w 0x7061f583df054a 0x6e423486530359 0xf7c0e083370f0e 0x14b41f5804302fa) (w 0x18e0e2837d00c6 0x18c28185790c09 0x95e02482c08383 0xbda160c04905f1)) (q (w 0x12417a42f78092 0xb1602482c485eb 0xb0a163c049058d 0x12417d42c38092) (w 0x9e6024827885f3 0x121a0b0c04902c1 0x12427e42fb8092 0xd4e02484848697))) (q (q (w 0x13721bec0490881 0x12428443d78092 0x1106024850687b3 0x722240c0490995) (w 0x12426241c98092 0x121e024863a890b 0x1a6a262c0490ae5 0x12422144cb8092)) (q (w 0x115e02484568887 0x11321b9c04906e5 0x1243ba444d8092 0x506024814089a7) (w 0x13a226ec0490b4d 0x1242b044e98092 0x140e02485ea89fb 0x1e82212c0490849)))) (q (q (q (w 0x1243dc45058092 0x142602487448a0f 0xa32024c0490f6d 0x9e4141804f00a6) (w 0x702027c2070486 0x1b3c1e341c1843a 0xe64100428d8662 0x12a4162452d8bd2)) (q (w 0x158612783da8abf 0x9b42b9c0b50615 0x64c0de8103078e 0x105620a818b0b0e) (w 0x37c2de85d304ad 0xd5c299851b0a6e 0xb9c16c84150832 0x79c0e144158756))) (q (q (w 0x95c25584590af3 0x15042de85390a4e 0x143420a84d70a66 0xea41d583a7075a) (w 0xf7425f816300f2 0xb642b0828b049e 0x1056176852d05ce 0x17ea26bc3150fad)) (q (w 0x16a416245878486 0x163e21e808901be 0x28c05a84670a4d 0x127c32585350616) (w 0x14e425584a708b2 0x90c08984d68b47 0x1aac23e85350a4e 0x95c044828b0a36))))) (q (q (q (q (w 0x14e413685a3058a 0x17f40e144d78a62 0x149c0b181e70af6 0x163c28d86b109b6) (w 0x16f426b83c702ae 0x14dc29983370a72 0x64c3c182d90a82 0xea41d583ad0a1a)) (q (w 0x103c176852d05ce 0xcc41d384150826 0x192a0e1c53d0cce 0x1ba426184158942) (w 0x3cc1e344c3840e 0x146c2618357083a 0x105429a40f38a62 0x14e42bc8526882b))) (q (q (w 0x105424584c38a82 0xaa42f2847d02c6 0x143429a80f30f7a 0x14cc29b8531040e) (w 0x70c22a84bf07de 0x115410085950a7a 0xe9c12783a9075a 0x11dc0e1853d0756)) (q (w 0x3ce0e1832f0386 0x14f407983ab0389 0x13041e340f38386 0x7a0e2c0cf0206) (w 0x25c049801f844e 0x56c22e8040844f 0x79c23387030916 0x54007823a8083)))) (q (q (q (w 0x14e40208526801f 0x28c05a858b0083 0xc3c005800f0196 0x1e7c00f400f85e2) (w 0x89c3c1800f0012 0x14340e281bd0f6a 0xe9c12783a9075a 0x105c20e83ef0756)) (q (w 0x3cc10e82ed06c6 0x12fa007c1c30a7a 0xfac191831d049e 0x105c1b18596803f) (w 0x7e1f5801f05ce 0x3a079c6d10955 0x70e29e81c3003e 0x19920e2c77f0661))) (q (q (w 0x6540de40118022 0x1a8c1108354837b 0x26436c422186c2 0x1161ce804487df) (w 0x47405c86f102a9 0x142758636823b 0x10562b584f8873b 0x1a9a0e4c1130391)) (q (w 0x941428053014e 0x12bc13c82670a12 0x1b2425384a3093e 0xdb41218273058e) (w 0x7da012c20705e2 0x12cc2da849f0c96 0x14242e2808905ba 0x20c17880cb0146)))))))) (q (q (q (q (q (q (q (w 0x1294280825680a7 0x14c0258279093a 0xc3c13983130622 0x94103836d0486) (w 0xa0c16d805283ef 0x12c402584a504ae 0x940fb82f503a2 0x81c139836d0486)) (q (w 0x2f403381d0804b 0xb1c042809d047e 0x12dc2588461094a 0x14e16e82db05ee) (w 0xca2033c2430c89 0xec42c1409d82c6 0x74625c80ee817b 0x1a0a074c75901d1))) (q (q (w 0xbdc25884a500a6 0x14c429b85bd052a 0x14c2e341f78a66 0x8e41aa4053852a) (w 0xebc351833b0042 0x841db85be8043 0x8e616c82df0a7e 0x4140ba8021037d)) (q (w 0x146c36a81b1046e 0x7411c82ff0112 0x7dc07580530406 0x7cc29385310016) (w 0xc06280c30146 0x14cc29e8295000a 0x1a7c29a400b8a6a 0x8614583de803b)))) (q (q (q (w 0x14e0bd806f03b5 0x7de05b807303e1 0x14e211bc2950049 0x14c414a80250766) (w 0x16fc29b83b90473 0x14f42df83b70a6a 0x99e12983e0847f 0x76c08f83b903ed)) (q (w 0x2b40038267047e 0x2342df807300e2 0x14da08fc1f30a4e 0x3fc2df41f7876e) (w 0x16fc1dc8531047f 0x1abc26c81ee84cf 0x8dc31685348507 0x47c0498009057e))) (q (q (w 0x149c13380bd0a72 0x14da17fc53d03e6 0xbfe17f831388f6 0x47c00480370b76) (w 0x99c04985c10632 0x1e121aac1f30a4e 0x11761d483df876a 0xb6416f81c50a7d)) (q (w 0x117429b83350652 0x20c15f862d0a6a 0x2f429c811f0012 0x58c18c853d03ae) (w 0x24c2e081db034a 0x11860f9852704ce 0x14d419482d90389 0x2404182bf0bbe))))) (q (q (q (q (w 0xc6429e81d7023e 0x17040ed81a502c6 0x99c0f985270126 0x185c34a84bc88cf) (w 0x122e15f82d908d6 0x4fc25bc3ad0a19 0xa1c13c83490a76 0xb14253849f0ae2)) (q (w 0x8dc29a82510916 0xafc23385310b7a 0x75c08f80090106 0x14dc19a8461047a) (w 0x24c2e083190a7a 0x149c13380bd0a72 0x18bc182413f83e6 0x7bc12a8251063a))) (q (q (w 0x14fc16f83290a6a 0xafc29b8335027e 0x14e408f80090106 0xc6429e81d7017a) (w 0x17040ed817502c6 0x7cc29382670126 0xc1209fc461019e 0xca60f7831d0f9e)) (q (w 0x1e1209fc45d027d 0x4f41a444618752 0x127430a827506f6 0xcd43c182790936) (w 0x14c423085370b7a 0x14f405e8539057e 0x1bbc0aa850d0632 0xfc11e81a90ebe)))) (q (q (q (w 0x76c09f8755026a 0x149c2e0835503ae 0x99c049800903e6 0xc540b0413d823e) (w 0x14ec29a838b052a 0x8f409e83ab0bbe 0x1d542a08135007e 0x7741aa813f0ebe)) (q (w 0xc640ed81d70a7a 0x242e082bf087a 0x2f429c811f0126 0xfe0f9852704ce) (w 0x4d619b84970505 0x13e41ea85f50855 0xc5426485dd0bc2 0x149c21e838b06ee))) (q (q (w 0xf8c235413d83e6 0x1a7c1e7853f05b2 0x20c25285e10c7a 0xa5409e85410ebe) (w 0x14dc19a862d0a6a 0x4641da81350a7a 0xeac29d82bf007a 0x2f429c803f0216)) (q (w 0x24c2e0811f0012 0x4fe0f9852704ce 0xf541e7818902e1 0x82c126416183e6) (w 0x1a7c16382db05ba 0xa540b084e50952 0x90417b80a702c3 0x8c0cc8083090a)))))) (q (q (q (q (q (w 0x4f42a0875f01ee 0x12c43168535052a 0x4fc2648377071e 0x46409a853d066a) (w 0x24c2e08009007a 0xed429b82bf023e 0xeac29d803f0216 0x149c13380bd0a72)) (q (w 0xb7424c40a783e6 0x12a4036869f02d2 0x139c272807d0622 0x58421983e3079e) (w 0xdec1c6830f05e6 0xddc1c4838f014e 0x1d7c07b813f0992 0x14d414a813d0a82))) (q (q (w 0x4d429e862d066a 0xeac1da853b0a6e 0x14e40cc8083057e 0xf40858023017a) (w 0x47c004803f0232 0x149c13380930b82 0xf2417f406d83e6 0x24c004803f007a)) (q (w 0x1b4298811f04ce 0xb0c1f18020814f 0x129429f82df0102 0x13240d981b90aca) (w 0xccc1a887470d16 0x20c21e82f10bca 0x1b4298810b0a72 0x29c29e813502fa)))) (q (q (q (w 0x1704004803f0232 0x47c13380bd0126 0x860f98527057e 0x14d4185831d09ed) (w 0x29c29e81350042 0x2401f803d0232 0x99c04980bd0b82 0xafc0f98527023e)) (q (w 0x1cdc09680d48043 0xb2418c86af01ca 0x1b61d7863e807f 0x1a742dd84fb04e6) (w 0x1d742f780d501ca 0x2d4065803f057e 0x2060f985270042 0xc002806100d9))) (q (q (w 0x13ec004406d816a 0x4b40ed817b014f 0x204036811f8f82 0x2d406582bf007e) (w 0x1b601081f30a4e 0x18fa040c0b5023d 0x47e03085bb0c86 0xafc0408003000a)) (q (w 0x149c05a80210196 0x47c065408183e6 0x149c05a80030042 0x47e15f800503e6) (w 0x13ca09ac1bb0359 0x18441c1826d04ba 0x7bc18e8573015e 0x76c39b80d5026a))))) (q (q (q (q (w 0x47c3e080a702f6 0x8406582bf0102 0x1b40f98527016a 0xc640a681d08103) (w 0x1b4040817d0592 0x7cc29380b50196 0x1aec2df406d8042 0x149c05a80cb00da)) (q (w 0x7c2040c02103e6 0x1b1404080790766 0x16fc2d980cb00b6 0x149c05a802100da) (w 0x14da036c53503e6 0xb642d580818752 0x1b4143853b0662 0x29c033806c814f))) (q (q (w 0x1b411c853680cf 0x14341db8273014f 0x19e13980670f06 0x7a40e6864901a9) (w 0x13f42a0829903d6 0x10f42e083e905be 0xec429c850d0042 0xed429b81f30a4e)) (q (w 0xeac29d83b90b7e 0x742057c0670a62 0x2bc06585bb02f6 0x840f98527076a) (w 0x19c29883b90b7e 0xafc139800a80cf 0x29a005c06d05e2 0xee405340af876e)))) (q (q (q (w 0x181c2a040a7876e 0x18342f084ad079e 0x9b417c84b30962 0xc542a0411f847a) (w 0x104c0e685c7086e 0xa040d781b10406 0xcc416c811f0c9a 0x1704051806d052a)) (q (w 0xec429c80210196 0x29c2df81f30a4e 0xeac29d80670a7e 0xec429c83350eae) (w 0x19e033853f0a6e 0x14c408fc0250c89 0x14dc036829500ce 0xd43be80c080cf))) (q (q (w 0x149c2e08009006e 0x47c2dd413583e6 0x14dc03381d102f6 0xa5401081f30a4e) (w 0x117405385bf00da 0x744075803e80cf 0x149c2df82c902fa 0xcdc2f2403f83e6)) (q (w 0x32c05680eb017a 0x16fc0be82c9007e 0x1b41788021057e 0x14f407f81f30a4e) (w 0x3fe33b80a780ce 0xb242f280eb0f95 0xafc05680ff02fa 0x7cc293806d05e2))))))) (q (q (q (q (q (w 0x19c29e80a70a62 0xfc06540ff8042 0x29c29880ff0b66 0xfe01080670a7a) (w 0x4b40c880fd01a9 0xc643578067835a 0x149c053c17d0592 0x19c0ea40ff83e6)) (q (w 0x19e0f9852703b6 0x14dc31582370a61 0x46429c86d50012 0x1b40f985270236) (w 0x47e01080ff0a7a 0x47c00b87390f59 0x7cc293817b0396 0x5e01080670346))) (q (q (w 0x7bc01284310f5d 0x2406585bb006e 0x33c07280e30a6e 0x3fc29e8295007e) (w 0x149c0eb806d0042 0x16b4320411f83e6 0x32c19785bb038a 0x4dc0f5813108ee)) (q (w 0x5c0eb811f0eaa 0x19c0ba817b0346 0x1b417881f30a4e 0x5e01080ff007e) (w 0x1b429c82370625 0xe9c0af40678a7a 0x11dc1978067075e 0x149c3aa81bf03d6)))) (q (q (q (w 0x62c03682f103e6 0x10c41f2411f807e 0x33c081810703de 0x47e0c5803f023e) (w 0x4f606786430ca9 0x4f406a811b00cd 0x1ca42dd811f03ae 0x149c34e80ff0196)) (q (w 0x6bc0d8818b03e6 0x14f200bc021002e 0x16fc01085b3015e 0x54435e4067802e) (w 0x19c00b85bf0d8a 0x8406581f30a4e 0x17940758336802f 0x8415f817d0592))) (q (q (w 0x5c056806d05e2 0x8605e81f30a4e 0x12cc24f8285009d 0xc3c036832b004a) (w 0x14e400b80a3007e 0x8433b4025817a 0x13c01281f6809f 0x2a010c0210b7e)) (q (w 0x5c2e0803f061e 0x2e01081f30a4e 0x9614083b10601 0xb7c29f83ab02bd) (w 0x80c10886c70b2e 0x16ec19783b5004a 0x12c4252800b0a62 0x8429e829505ee))))) (q (q (q (w 0x5c05180ad0b82 0x149c036803f061e 0x3a40d7400b83e6 0xcc1dc85bf002f) (w 0x17042988095015a 0x2c29981f30a4e 0x25405680168043 0x14cc01985c1047e)) (q (w 0x840f985270016 0xcbc022824a802f 0x12c12187850446 0x150418a875d006e) (w 0x3fc39d80e50ebe 0x1b0c0328097035e 0x1d6c3dd82730ad2 0x14d400b857d0066))) (q (w 0x7cc293800b0a66 0x8409a85388043 0x1d2439d80e50ebe 0x19404b80ff035e) (w 0x1eec13985690d86 0x5c2be80330eb6 0x7cc293800b0a66 0x43)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222652312666118),(5,712767),(7,1135044011469316210),(8,1089990971020664967),(11,1269823),(14,12618554794363924963350),(15,1139547611231822045),(16,14631231551),(18,995409330391179406),(25,14429921343),(32,579412158048270424342788161542),(33,9335174031210079281335),(36,846824135369716858559388114966),(41,842273747041968275),(49,1094496220117393614),(53,1035929630799093894),(61,806229005225246854),(63,1099011914909573335),(64,1974374),(78,54103673620294405932638230),(83,1094477526070411414),(94,235),(95,1094502817254269082),(96,1090000867967975594),(102,222104838832168),(109,31131758528153741401669642),(119,8486326530506415587462),(121,12654745688531666255894),(122,16107577518),(127,1094475325100965951),(138,32340684347767820887670790),(142,542274261241364605049249054859),(146,75264598406562216347639958),(147,4787228084062333391904306187575434),(160,4722645732437975711782),(165,100617193644179),(167,134704738697353),(178,11585118260682304167978),(185,36272091640008663909163026),(187,1139544311555612853),(195,599232499111769452597506064552),(199,139102986346675),(201,16711885004),(211,1914089222441615402),(220,136901614297260),(222,134702591033512),(224,8486497688185728516296),(225,136905371951218),(226,1121529362619277496),(227,1414163272302936090),(228,4722848400468722704410),(232,8486326530506415587471),(240,1139531665762648237),(241,1747430194484248616),(248,8634062630277010899082),(249,516155),(252,218258695880776),(258,6936839127603273488371326264623110),(268,1040450275608486035),(269,16175153379),(270,14832853192),(272,5050891987919620723782104919621766),(273,534855082268526168386226962446),(275,574473699432965580609704755351),(280,995413729243398294),(290,136903627784342),(293,14564384972),(294,3099395317538511470598),(295,1974499),(297,1859759),(299,1540279456911474758),(300,73148683042805687247913099),(301,73148720008353628869181578),(304,131956025802831),(307,1491007),(311,9335151511563211866284),(314,3449191),(316,1504245711217672206),(317,968389382498336903),(318,9298280542513307254996),(321,4929195050789858443869563278016651),(326,9335174030110970577072),(327,34759827421229969580310534),(331,2974043),(335,120960977576075),(346,1135041812513841332),(348,133605831155925),(349,986406528444915883),(350,1094478076094898315),(352,1558296054712582170),(353,1540279456911474710),(354,1540279456911376406),(355,1540278906820018198),(356,1094477526070509718),(369,136903762043084),(378,1558296054712647754),(379,1558296054712647706),(380,1558295504352788506),(381,4612231017210124419128),(386,8634067138824709456011),(387,986403780873633931),(399,9335174031210750632136),(400,9335174031209609765079),(404,2698716878978810755363339769848559630921384075),(405,12765628834750780792858),(406,284758853980834210783664201807),(412,1094478076094898346),(416,579425458040067128680260427835),(417,1612398074985767010),(421,4722645736836559159318),(422,75264635376620353927921863),(423,842274846687953050),(425,4722911482202137542712),(430,1121528813870317752),(435,1121515067961442473),(436,76473708734152178757460168),(439,101717040849064),(440,139104059367485),(441,63145347830456800377835441619514777626),(446,28992077886),(447,139103053750487),(448,1966126),(450,124806113878154),(458,139104597401805),(462,69521167655635012883234963),(464,1139513522210095274),(466,1139547611231781052),(489,1878064824006098994),(491,27918336062),(492,28723642430),(495,1966311),(499,128658296430691),(500,16106528815),(503,972895730905047175),(504,9335147007963584700620),(505,1139544311555596466),(506,9335174029561080512725),(508,9335169527061367193780),(509,626472622208523650349258932396),(510,9298262516566905512115),(515,13872496542763753201720),(516,16913399937),(518,1695856),(522,25569525822),(530,38690238436166247341850686),(541,9335169527061367455961),(543,119860592779354),(544,28455206974),(545,4612231017210392854588),(548,213856219643910),(549,12282159242),(550,4722848401019082522671),(551,37480832969660159670714408),(552,1121530462131003561),(553,134705007009964),(554,133605831188693),(555,27808651491857247890653210),(556,3547451),(557,28186771518),(558,231),(559,3547417),(561,16644513965),(562,136355885244595),(564,1139547611231617208),(565,136905573990569),(568,38689426536200734379425806),(569,3547439),(570,1914089222441812010),(571,138553297944777),(572,120410617782426),(573,1892431),(574,1094498968359362743),(576,35063091961364546388115530),(577,3547447),(578,32342381650910976496189482),(579,4722780864068108902447),(580,4722780864068645797914),(582,968375087236694151),(583,14497194187),(584,2842959),(585,16107323535),(586,38689574245281106435366974),(591,3481935),(592,3514703),(594,3449175),(596,3514711),(599,3416411),(602,3514715),(603,1974318),(605,23287824446),(606,8634067138824709456076),(607,9003105606939157643476),(609,11585690314051038887983),(610,38689869460746876463071270),(611,32342381650910976496230442),(613,4722888963654916128830),(614,2974031),(617,38689869460746876731506730),(621,8486331036855090684078),(622,4722830383871055749134),(623,3416435),(624,9298280542513306992820),(628,576493741612023834),(629,1035943925054292115),(631,9187577558973266985127),(632,113809789468811),(637,599229175598796675348692066443),(639,118761685926023),(641,38690090848697359949873208),(642,846820508149126327687409426454),(643,73148646198809848877400102),(644,12766200861180406939674),(645,8633918497494601515146),(663,76171477315281164759916679),(682,8855473083357954695207),(685,73450766923757856256327884),(686,11677868081),(687,1932092624492609558),(688,134156728017106),(689,9187577558973267239112),(691,842273747645841542),(692,968376736504209471),(693,27717009470),(694,38690090808156165465628710),(695,16711909591),(696,3481959),(697,120960977551547),(698,1121528814205739184),(699,91277699689437103546294314),(701,11142315338119512449038),(702,118209782169742),(703,9298276039463032791218),(704,8966176069101918019757),(705,1925326),(706,1040450275608158358),(707,267427390608980068933149515790),(708,139104596893867),(709,14832074842),(710,1139547611231568050),(711,2616685881118736353298705648312334),(712,3449143),(713,9298240005717674803259),(714,15906570445),(715,16980353224),(716,3481903),(717,1695790),(718,639022),(719,13208413754460270772294),(720,14698111110),(722,3383607),(727,3416445),(728,1053958323832209555),(729,113811198787734),(731,8966085996559346000006),(732,120409073827982),(733,9799065678),(734,126458200178759),(736,12550627462),(737,1139547611231699122),(740,16913465473),(741,16980312264),(742,1139547611231748312),(743,16644964481),(744,2941271),(746,990912328639307915),(747,8929260079443331440723),(748,133055537406035),(749,13208413754460270542886),(751,8929210537655454359691),(752,3449203),(753,1121530463808970968),(754,8966135553199758000274),(755,41376927422658410936198717563786805270),(756,1139547611231781084),(758,14429642890),(760,72544183289043224811126926),(761,1918659564040838266886),(763,133605160050835),(764,91277847263391892178780174),(767,120960977617083),(768,93695551328666912121282582),(769,13208332681418425950255),(772,1117027414004433076),(773,93698170950976262201860146),(774,3481963),(775,139104060407989),(777,109411771653779054783848495),(778,3416427),(779,1103514963975757970),(780,35063092006408789468790858),(781,950361788171845811),(782,13355929156955920621615),(783,977399329055998120),(784,16980336856),(785,9298276039463033053394),(786,14020088508102268911676),(788,1925198),(790,8929210537655118815371),(792,102261762416683),(793,9298276039463032750258),(794,139104597409992),(795,8486470663288824971398),(796,118211393167510),(798,12618117945200271351830),(799,599233709255209296722970951818),(800,1966159),(803,13208386729563971436582),(805,12323478996806590316591),(806,113813010833543),(807,133605831123122),(808,9335151511563212128460),(810,1053937981860438159),(811,1135044011537268952),(812,8597218685024632193230),(813,136903896260813),(814,8154447284910385840270),(815,102814404690054),(816,2332742055024220950795652145274959),(817,130306692276427),(820,76473745650166570851860680),(821,118761685434451),(822,103366642786331),(823,3039579),(824,13208386729564038815782),(825,8929206035155875692742),(826,8929264583050610270409),(828,118207567044679),(830,76473192009122789901680778),(831,8929066404872709161106),(832,8929215044004330766538),(833,103367400792108542938767439),(834,73148646126798443791212718),(835,73148092724462484783751307),(836,599233709292125307270466224332),(837,1094477526137757862),(838,76473745663677369801179351),(839,1139544862318362829),(840,8929061901822569136274),(841,136905572950073),(843,9298280542513911234761),(844,8929070911221921120426),(846,842273746773524627),(847,12618090910408166268950),(848,1121528812863414441),(850,1769565),(852,139104597278893),(854,9335169527061702738093),(856,73450729886136926427553966),(858,9187568539678377894089),(859,93694038682141518159069203),(863,1089990971155439762),(864,9335169527061703000269),(865,101167351849095),(867,12618090910408166268998),(868,27808651550416138681237526),(869,1121529362820833482),(870,1139547609419415733),(873,1135041812513890484),(874,1040432681274458250),(875,15680786418221728710703),(878,981904030141407378),(879,101167352037399),(881,70729097265498520043225243),(882,103366643761299),(883,11585118287072999202863),(884,108202698242195238399959087),(885,15975159617400802197518),(886,138551150141612),(889,284758551601751309691830812694),(890,8929206034605582499975),(891,1099011915244781735),(893,114852675792886373519163437),(894,1094498968963571890),(895,1094498968963571893),(896,73450582456316567458594962),(897,32340979549718945017839630),(898,264937908971150434294726705166),(899,16644489273),(900,599232499111764944048062873734),(901,111829918476942290041921591),(902,8080624277618901082254),(903,113812742193227),(904,11437499272096421175334),(905,128107534688406),(906,1139547611231699154),(907,15705333967),(908,101167352037514),(909,1089992620221554834),(910,109416715953224384858914863),(911,1049465171377447046),(912,1035947225669755014),(913,120409141239978),(914,103366643761291),(915,1687665),(916,11745247375),(917,100615649910926),(918,102814740267142),(919,1892430),(920,126458199138375),(921,69521167655632812249342086),(922,995415378779332754),(923,103916131229846),(924,94018580168843),(925,599232500292500697545736077446),(926,1878064824006230066),(927,1121530463808970936),(928,118209849516198),(929,134156727500975),(931,13355924648408021327914),(932,118209782366271),(933,103366643605651),(934,120410416005259),(935,1094495120403939478),(936,465521978879489530049099808910),(937,133054732320881),(938,842273747646120104),(939,16711909580),(940,1094477526137757831),(941,968376736571383955),(942,8523238036351483216022),(943,9334894775043940892811),(944,38688983890914605919617038),(945,113813011087511),(946,9003105611335123452051),(947,8486430115490425069607),(948,1139547611231748280),(949,102266795712559),(950,1139547611231649980),(951,1089998668676251814),(953,111829881547431942942285874),(955,103916131229862),(956,1135009922515615898),(957,108202661326189092844003375),(960,76473745663672971553325268),(961,13824811023),(962,1966286),(964,8634098644228005576842),(965,9003105606937009922230),(966,108203104088588605979025455),(967,1094498966950027442),(968,981897974504611855),(969,8929075414271926919334),(970,8965959893569615552647),(971,69521167673662056447795350),(972,76473745663672971553079447),(973,119310837670039),(974,1035937327380496551),(977,1035947767908229147),(978,11142315349115366932527),(979,73450729886136376067539078),(980,8855473103705027756171),(981,69521167570066619963170950),(984,968376736504135827),(985,842273747041992851),(986,1094498968963309715),(989,968374535534559310),(990,8966153571994233585811),(991,1974378),(992,599229175598801197092744413318),(993,599229174639565999459250823302),(994,133605830647955),(995,109415387251655096578826282),(998,626468388938756412872705859722),(1000,1139532216189706439),(1001,118761685377159),(1002,1558296054712647739),(1004,37782879880570134352846890),(1005,1878051628255952955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2537832,get4 s2537832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2537832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161437680cf0f39 0xc2c197831d05aa 0x19401b80210f86 0x6bc07f82730d86) (w 0x1d243ad87bb0afa 0x5c0198569012e 0x7cc293800b0a66 0xc84234400b84ce)) (q (w 0xa5424440178f32 0xce1d584088043 0x102201fc6850bfd 0xeac2984045874e) (w 0x16f2033c243009f 0xb6412b83ab0752 0x3c1738533052a 0xbd2036c5c90812))) (q (q (w 0x1b425184af00ce 0x1142a08539062a 0x3c1738533052a 0x12da033c5c90812) (w 0x102036c4090f06 0xc242ff850d0146 0xeb4210828b010e 0x12941ba8257058a)) (q (w 0x9e424d849d0c2a 0x1b43658539047a 0xf2429b85bd066a 0xb9c29982d9001e) (w 0x8742a080450a72 0x172417680670a6a 0x10241d485310812 0x195c020c4090756)))) (q (q (q (w 0x1724204800f0792 0x19e0a2850c808b 0xc3c10e86610a69 0xcd402283570662) (w 0xe9c34b85370a72 0x14cc01985310752 0x1724204800f0792 0x70419840338082)) (q (w 0x1a5c022c3ab0752 0x10400783c90066 0x19ca007c4090b92 0xcc418e83b10d1a) (w 0xcc43e8800f0b9e 0xfd2019c00f0756 0xeac2e7800f076a 0x173a019c2e70066))) (q (q (w 0xce01980418756 0x1b61dc83ab01e9 0x107c29982950b15 0xd0c14040af801e) (w 0x50c1bb804b077e 0x138c23985710c1a 0x352074c43d09ce 0x9bc20d80eb8322)) (q (w 0xf3c1f184510b12 0xcd4242823d01d2 0x14ec29b858b0b2e 0x42c007841f0a72) (w 0xee42868331061e 0x14f207fc331015e 0x14341f480ff0f02 0xcc419183370772))))) (q (q (q (q (w 0x3c01980410756 0xa0207fc3b1076a 0xc01580310e3e 0x10b409c8127076a) (w 0xc9420d81c5083a 0x11a015c4690662 0x106c2168139005a 0x3d401581eb03ae)) (q (w 0xcc419280ff0066 0xee400780410756 0x19bc3ea402b8762 0xd9c2cb411f8e16) (w 0x3c020802b01aa 0x3c02086cd0662 0x143424186008057 0x2bc16383b90956))) (q (q (w 0x80c107853d0a6e 0x41c11d85cd0112 0x6cc020843d020a 0x165c01985330056) (w 0x9ba082c331001e 0x3541fb81910762 0xac020851b020a 0x1040dc83ab001e)) (q (w 0xa5c3ea402b8056 0x92082c5270e3a 0x41437281d70b76 0x12fc1c4853d015e) (w 0xcdc1dc850d086a 0x9cc20b835f0466 0xcc429a8323061e 0x18c2012c00f0762)))) (q (q (q (w 0xc401680e903ae 0x4e419a8047079e 0x1b42ce85370aba 0x14f41da83b9015e) (w 0x941f183eb085a 0xc9407f803304e6 0x14e401585970a76 0x3c1d583310762)) (q (w 0x12c38740258082 0x2ac089870308ae 0x149c119859d0aba 0x10bc0f584170772) (w 0xec429c802503ba 0x14ec187804104e6 0xac00785970a6a 0x3a012c3ab0662))) (q (q (w 0x173a012c0250c42 0xae01283ab05da 0x9241d581930b9d 0x63c1ee4031804a) (w 0xe7c2b9871703da 0xc7c1f5876d072a 0xc7417586810402 0xac01280330b9e)) (q (w 0xc61d58031001e 0x37c04480f30585 0x64406a81bb0a36 0x1062e7843d0366) (w 0x2241a285d10585 0x20c04e406d81be 0x1b428d81af0356 0x104277841906ae)))))) (q (q (q (q (q (w 0x173c21b8433073e 0xa5429b800f064a 0x16ec02e87cc8083 0x80c28d8281018a) (w 0x1a7c36385270112 0x139407484a90226 0xcd402083e3079e 0x15743c0853d052a)) (q (w 0xee42ce8539066e 0xb6413983b10a6e 0xac1758201001e 0xc429a80330a66) (w 0xed41d585cf004a 0x1b7a020c3ab0a76 0x146c1a2869f01ae 0x139403685710952))) (q (q (w 0x18641e783bf09c6 0x14dc29c8295066a 0x104c299853b0a6a 0x9b4135843307c6) (w 0xbac3c082010a7a 0xec428685cf066e 0xcc00783b90756 0xc4015802505b2)) (q (w 0x961da8041047a 0x14c2015c4b50655 0x9a42274031804a 0x10612782b88067) (w 0x202036c0890a35 0xb6421d8389065a 0x10429e85390062 0x12f429a82e10a66)))) (q (q (q (w 0xadc0ff82b1074e 0x106175800f004a 0xbd204ec31d0d11 0xe24257843b061e) (w 0x1a0c19682950946 0x14cc04e85350486 0xb64007824b0a6e 0x27629c80250a62)) (q (w 0x272057c3250d81 0x3c05783a70752 0x64c04ec53d0082 0x14dc19a87be818b) (w 0x3a625184df079e 0x3ec04481af0a39 0x1482079c08301aa 0x35407d8089035e))) (q (q (w 0x12404180f30d06 0x14cc012829501d2 0xcd439e84a28093 0x15142a685510a0a) (w 0x1a140e6808308f2 0x35407d8793035e 0x3a609884db02c6 0x3ce3c8858f0a3d)) (q (w 0x3cc01fc03f03d9 0x12407481570a1a 0x104c207828d0262 0x10e41d6868f07c6) (w 0xea41cc83250c1e 0x27417380c5001e 0x9416c80410a7a 0xb9c2998031040e))))) (q (q (q (q (w 0xfc2a740e9813a 0xa34098804901d2 0xeb41f1840f0826 0xe64347860f0872) (w 0x3c06283a9064a 0xb9c29e804105b2 0x14fa01fc3a7013a 0x169427680498816)) (q (w 0x10cc1f182d90c16 0x146c383843d001e 0x27601f83c90386 0x76c017803d04e1) (w 0xa2c17c80a30a16 0x12d404e816307c2 0x90c19b820106ae 0x41c34580250a62))) (q (q (w 0x1041d681ed0202 0x8d419e836b019e 0xf240e185390c1e 0xbe007803f0872) (w 0x1c1c01784f50091 0x183c16c81ed0d16 0xd5c21c843307c6 0xdac0808107019e)) (q (w 0xf240e18235067a 0x7b2017c00f007e 0x14d437e80bf039a 0x183c02082ef005e) (w 0x33c19b800f0872 0xf240e1833d06d6 0xbe0408235007e 0x28c285873903b5)))) (q (q (q (w 0x1bf4145850903da 0x67c0b1808307c2 0x11bc25785910c16 0x146c06f814508da) (w 0x1e0c29b824f0e0e 0x183c21c8131004a 0x10f41d6850d001e 0xbc1d483c702ae)) (q (w 0x1d0401f83c90386 0x4c406a810301f6 0xf1c007860f0872 0x1ac40f64041805e) (w 0x14cc2de858f0a36 0xb6401287830082 0x14341d4853702ae 0x4c406a8103075a))) (q (q (w 0x3c01f860f0872 0x163a017c02f078e 0x14c416c8081040e 0x92c299851b004a) (w 0xf240e1853e8083 0x15cc29a4049807e 0x9e4293823d0486 0x129c239849f0af6)) (q (w 0x27601285310956 0x12f429385870a69 0x27412b828b08fa 0xb641d4824f0b7a) (w 0xe2429c80250a62 0x1434020824b0a66 0xfc007802f0732 0x91c06d83468083))))))) (q (q (q (q (q (q (w 0x9e420181b700fa 0x127c2b880a1013e 0x12ac253806908be 0x56401285bd058a) (w 0x192c266861280d3 0x10dc23284bd0a6a 0x6c4164852703da 0x14e40128531001e)) (q (w 0x1c140ef80cc80fb 0x8c0b185270002 0x38c00481ad0f4e 0x35403e80d701fa) (w 0x14e400781770f7a 0x214036843d0a1a 0x5640348083010e 0x93c29b85bd02b6))) (q (q (w 0x1243c180410752 0x9429882d90a1a 0x14cc1cd83890a72 0x3c01783990496) (w 0xeb401f83c90386 0xc2000c32f074e 0x1c2a000c0010c82 0x4198402f8cde)) (q (w 0x9d406f8646807f 0x192c1d4849d0a6e 0x143401283a70f7e 0x80c04b851b075a) (w 0x429982d105a6 0x10614a828b0c82 0x1262f18659082d 0x3c29e83eb0ac1)))) (q (q (q (w 0xb04248864a80d3 0x90c28680250156 0x1b5c23f407d8a72 0x146c383806d033a) (w 0x58c03e852708fa 0x14341d3833707c2 0x81c187843d075a 0x18c29983a90a6e)) (q (w 0xbc432080010662 0x104034853d004a 0x14d2020c6410516 0x400780698c42) (w 0x1202020c04100fb 0x3dc01940858486 0x10d40f581e901aa 0xf5408683890312))) (q (q (w 0x149c1e784c706ea 0x14dc1a0850d066a 0xef420f83a9075a 0x12cc306800f0c82) (w 0x90c17a84b10bc2 0xe9c18780410a72 0x419885350c82 0xcd435280848067)) (q (w 0xea41d385370a72 0x429a803307c6 0x1f2019c0410c82 0x14d2019c03305e2) (w 0xcc4187831d0682 0x11ec00780010082 0x63208527075a 0x11f41d685b10551))))) (q (q (q (q (w 0x14cc10386c900da 0xc8c29a80630486 0x401f830f063a 0x1040128539066e) (w 0xcc29e800f0c82 0x19041d3847b0a6e 0x2c43af40018062 0x9614a82f6801f)) (q (w 0xc600280930d21 0xce1e885e108b5 0x109a01fc4a9058d 0x7ac0f04041882a) (w 0x2161e983d680fb 0x69c2204087852a 0x105c0de841c813b 0x2863068440813f))) (q (q (w 0x1061c584450081 0x2fe06983f704dd 0xd72062c1b506a5 0x272066c73f0da6) (w 0x1b8c0ea409d8486 0x34c1d3824f0f1e 0x176428440db82f2 0x3ce2cf853681d3)) (q (w 0xf6207bc37f0875 0xda207dc2070abe 0x1d3c13e40ff85ca 0x2841bd41018e26) (w 0x40e00083d68143 0x1c05b85b103e1 0x1a6401d8718816f 0x484392403b83ae)))) (q (q (q (w 0x1f4c1518008820b 0xcd4019410785a6 0x151c3b985428067 0x4362a2854b0a92) (w 0xad415582b10835 0x14f400e8532824f 0x165c03e8668803b 0x1dbc1b0835f01aa)) (q (w 0x1f6192807c826b 0x4240a78399078d 0x144c37985108213 0x4f628b850f0a2a) (w 0x14cc07d85d70585 0x116c25285e1021a 0xc1c1d580fb8016 0xbac16c80010402))) (q (q (w 0x49c058808302c6 0xe9c04b836302f6 0x5d406684e10896 0xcc2066c17d034a) (w 0x694066841b07fa 0x17fc00080fa819b 0xeac3cd876f074e 0x25c04181d708a6)) (q (w 0xeac08640fb85b2 0x1784239814300aa 0x4f4005845b06fa 0x72c09083a90f82) (w 0x185c0ab80fb0216 0x420c82d90212 0x3c06783650d42 0xeb404b80b1019a)))))) (q (q (q (q (q (w 0x20c0bd817d02c6 0x112c00181a9034a 0x116c252801c819b 0x20c16c80010016) (w 0xea00ec09702fa 0x5d4140803d038a 0x7420e871f00ba 0xc0d2817d0352)) (q (w 0xf6200ec0970896 0x157c01dc0010016 0x1e141da801c80bb 0x8742ff401d819a) (w 0x3c270812706be 0x5d40bd87a90442 0x33400181a9034a 0x18b405882590676))) (q (q (w 0x740be80970bbe 0x4c419440fb8896 0x177c12880fb023a 0x9643e084fb0c5a) (w 0x5f404b80b1003a 0x112c001817502f6 0x46409c401d819a 0x3ee07e834e819b)) (q (w 0x22084c0890589 0x17e02f81530d3a 0x6ba086c2cd0e41 0x64164411d803a) (w 0x4c3ca401b8036 0x14c096874a8243 0x4b63a58008824f 0x1cc093838508f9)))) (q (q (q (w 0x1e9a029c00700a6 0x29c3e2825306a2 0x5f400280530362 0xd44314833680a7) (w 0x17c2093c17d0362 0xb542f28303070e 0x7ac09b852f0826 0x11f40538053039e)) (q (w 0x35407681210036 0x6b407e83dd032a 0x179209ec17d0362 0x6c0be847d0e1a) (w 0x104c0df401b8242 0x16041dd801b07de 0x14c07680d5027a 0x6540d880fd014e))) (q (q (w 0x1cb40be81ad07ba 0x49c0538053009e 0x6c073872c8037 0x14c0be81b1014e) (w 0x2c404980088037 0x5f406981eb0ef2 0x1bdc07840ed80a6 0x3440cb87770e86)) (q (w 0x1cb4141800881a3 0x24c04b80d10e5e 0x6c076805302fa 0xaf4049812c81a3) (w 0x2200dc01b01a2 0x502037c0ef00de 0x24c0d880d707d2 0x14c41d583b500de))))) (q (q (q (q (w 0x7540e9810b0072 0xe6005850d0002 0x14cc29e87730a69 0x116c2f085390a6e) (w 0x18406580b500df 0x2c1da83b10002 0x34600d801d02c6 0x14e429b80330a79)) (q (w 0x4740d540338002 0x3f603080ca81db 0xfc206dc3ad01b5 0x143d5411d83fe) (w 0x49e18d829e8243 0xc12096c1f50aed 0xc2db413d8baa 0x51618a87d8827f))) (q (q (w 0x141a0a7c0070f99 0x111421241598016 0x57e05887c282b7 0x402019c00b0065) (w 0x64086410185d2 0x5862238502821b 0x11c20acc00102b1 0x2e4343417183ea)) (q (w 0x3fe17380fe8173 0x17a048c0910739 0x1f4c004405b80b6 0x79437d405f806a) (w 0x3dc331830a82f3 0xc3c3ed40f7863a 0xd320c4c3d7052a 0x6041f0419187da)))) (q (q (q (w 0x4dc2f44181854a 0x81c12b41958eda 0xc2c38d830c832f 0x1c1c0418600833b) (w 0x2c2be80cb0a36 0x69e1af85ca834b 0xa5426583e30869 0x4c409980010016)) (q (w 0x1e8c0eb852a836f 0xcd400080210146 0x4ac098800b036e 0x69c198831d061e) (w 0xee421f41a78a72 0x165c1b1855301ea 0x69e198831d034e 0x6de2ac82730ea5))) (q (q (w 0x6dc2a583b901e9 0x69c0988133074a 0x3d6198859706c6 0x8cc07a86730a65) (w 0x4cc1d283230b2e 0x3d6198831d0262 0x14a428e8295023d 0x4243411f8a8a)) (q (w 0x6de28f8519034f 0x15c40dcc0010881 0xbc17a41bd8dd2 0x6f42a785d70a56) (w 0xbe3b5811f036e 0x155c2a581bd0a49 0x14cc286876b005e 0xec43398105030e)))))))) (q (q (q (q (q (q (q (w 0xd7c11983b304b6 0x8f41f184110b2e 0xd5c07a80c1086a 0xc3c09580cf01a6) (w 0x4cc1d283250646 0xbe198831d0262 0x4cc07ac3a50a79 0x7cc0c4411f8262)) (q (w 0xc7408f80010a6a 0x75c29341878662 0x400584890146 0xc3c0958069052a) (w 0x47c0c381310662 0x52c27540698a66 0x27c11382310e76 0x165c109820d042a))) (q (q (w 0xe9401780690ce6 0xc8c0988133019e 0xbe198831d064a 0x1a6220849f04f1) (w 0x11aa04fc35f0b2d 0x12ec074411f87d6 0x44c27440e98002 0x1514043854a8257)) (q (w 0x1f43ab40878a86 0x4c635480d30c12 0x74c0b1800100dd 0xc741da812f03d6) (w 0x8c2037c00b0262 0xab403e806f012e 0x4bc0f586e50646 0xca037c131063a)))) (q (q (q (w 0xf8c139803902c6 0x7ac03784350772 0x96a01cc3b1076a 0x1f41cb811b020a) (w 0x1be098831d03d6 0xb40c9802f0199 0x3b2016c1eb00fa 0x4e401781490826)) (q (w 0x45c0eb802d008e 0x34c1fc84350776 0xe403781eb00fa 0x11e02d8750805b) (w 0x6bc07381530cbd 0x3240aa4047808e 0x74c1dd80470352 0xb4099812f03ae))) (q (q (w 0xb601c806f03d6 0x21a023c24b0ce9 0x7542c4816307c6 0x150c01080a303ae) (w 0x15142a58597008e 0xc3c0f5807d0016 0x19b4042405b863a 0x7ac00582950042)) (q (w 0x4c41f18001061e 0x4d423140878a66 0x1b5400481a3042e 0x16240e986e5001e) (w 0x7ac06780d3010e 0x4c42cb806f005a 0x16c18e82610a7a 0x40988039005a))))) (q (q (q (q (w 0xe402385968073 0x4c418e807d005a 0xbc2ba8596805b 0xb4356839b0326) (w 0xb60f5807d0262 0x241d284630eb1 0xce415e8053025e 0x5c2016c1eb005a)) (q (w 0x1ada017c11100ae 0x9a41ba40398116 0x47c075404784c6 0x106a02bc76d08d2) (w 0x10c0f6405b8f16 0x10e0bb81950eda 0xcc2037c1130259 0xbc42a0858b01fe))) (q (q (w 0xb5c13f8636810f 0xbc400881db00f2 0x1cea03cc3c90196 0x4403c800909e2) (w 0x1e606582f10792 0x19fa045c4a104f1 0x19406540c9800e 0x1e406480cd876a)) (q (w 0x32c17883c90022 0x76c1db873280f3 0x4403c85b30e52 0x1e606582f10792) (w 0x14340b880cd0a6d 0x1e4085803502a2 0xf24000851b0022 0x1e6065804b05e2)))) (q (q (q (w 0x1aa064c11b01f5 0x1d6c3d8814d019a 0x1e400880350012 0x1ae06582f10792) (w 0x1afc16b82030ec1 0x14d412183150446 0x1e629c800b0002 0x4c067847b01e1)) (q (w 0x15f43d987290b76 0x1bb420f858a819b 0xbc42b9815f03b6 0xdc0098097014e) (w 0x1d7c2a040e78afa 0x39c39d807901ca 0x242dd84f1019a 0x25c05380130f66))) (q (q (w 0x1cea03cc57d0096 0x9cc04b801108f6 0x3dc19840cd8b76 0x7ac3aa81bb063a) (w 0x33c37640eb8a82 0x40410e40f1883e 0x15cc18784430a7e 0x1f4c14e8009006e)) (q (w 0x107c078861f05a6 0x33439181dd01d6 0x1a740d881af02ea 0x14f42be800b00f2) (w 0x2203cc097014e 0x187c06087d3006e 0x1d5408d81d7026e 0xb6408340cd82ea)))))) (q (q (q (q (q (w 0x6c4078810505f6 0x6ec29f800b0366 0x3340438097035e 0x6bc0d880a70a7a) (w 0x21e2be80970d3a 0x21c00883af0e75 0x15f434e85bb04e6 0x1d72008c097014e)) (q (w 0xdc39d80c1026e 0x68c2dd800904e6 0x1ac0ed81d702f6 0x25c053853d0a6a) (w 0x21e2be80110026 0x39c08281370181 0x29c2be8035006e 0xde0438011012e))) (q (q (w 0x1d6c0bd80c903b5 0x4400980370012 0x187c36140118afa 0x5d4067800900be) (w 0xaec285865502f6 0x1e401a806b0a6a 0x15f4053853d0022 0x1cc40344011812e)) (q (w 0x15a01ac00b0002 0x90c01a4037832a 0x93202bc5350a72 0xa443a380290412) (w 0x9e4023822b0536 0x90c24a83350656 0x12d4220860d093e 0xd643c6402987b2)))) (q (q (q (w 0x1a4406881b0808f 0x28c07e405f84e6 0x24c0d881630392 0xeac1f4814101ae) (w 0x149c000800b0226 0x24139859d0a72 0x1ae04980fc80d3 0x1aa034c3b100d1)) (q (w 0x1e60348009016a 0x1654326805f05dd 0x194421981fb03fe 0xc5411e85410756) (w 0x28c01082f9061e 0x4005809300d6 0x14f42998535052a 0x132c1f182730036))) (q (q (w 0xcd403c8535052a 0xec25a83b50a6e 0x9cc005801b0a7a 0x14cc03480090002) (w 0x14010c3b10a72 0x12a4161405f8006 0x17c17383ee80d3 0x4005837c80d7)) (q (w 0x21e04c827a80f3 0x179403b8073014d 0x13fa03bc17d08fa 0x64416840a78c46) (w 0x67a060c2e30402 0xb7c08440c9836a 0x462e08010819b 0x172067c31d0615))))) (q (q (q (q (w 0xfa42bd405d85be 0x5a414983d481a3 0x133c268844903f2 0x3e41e08393089e) (w 0x8b4013800d0252 0x11cc33881470282 0x137c220857106fa 0xcd4050826507ae)) (q (w 0x19410c8120801b 0x1732013c7d30012 0x14f204fc037013e 0x80c38740e78dfa) (w 0x3c618e830881d7 0xccc1e683e10a79 0x163429e40fb8516 0xb9c34f853281ff))) (q (q (w 0x3cc29d410185b2 0x15602a876681e7 0x14f2082c2a10a79 0xf6c29e410787ba) (w 0x4461e481848213 0x14f208bc3c90559 0x4202411b87d6 0x4b61e482aa8253)) (q (w 0x10aa097c2a70a79 0x41e141318002 0x4d600084288267 0x14f209bc17d0a79) (w 0x11f429e413982fe 0x52e000834a8293 0x14f20a6c2c90a79 0x42b5411d823a)))) (q (q (q (w 0x54e000835282a3 0x116a0aac00106f9 0x41ec415f8002 0x5de22a853c82d3) (w 0x14f20bec64f0a79 0x12fc29e417f8642 0x61e1e486b4830b 0x1c220c4c7010a79)) (q (w 0x1bfc29e41918792 0x68e1e48690832b 0x1312092c1250a79 0x15fc29e41a98002) (w 0x6ce2e1853c835f 0x14f20dbc6330a79 0xfcc29e407f80fe 0x706000856c837b))) (q (q (w 0x14f20e1c3c907f5 0x1d3c29e41c58ed2 0x73e3b2853c8397 0x11320e9c00106e5) (w 0x426941d58002 0x506000814083c3 0x13a20f4c00109b9 0xf2405c41eb8002)) (q (w 0x5661e481588173 0x14f20f6c7a70a79 0xf2437a41ef8f6a 0x4fe09f853c83e3) (w 0x14f20f9c7c50a79 0x40b8406380c6 0x7d62ad853c82e3 0xc20fbc5f70a79))))))) (q (q (q (q (q (q (w 0xf2405740318792 0x7e61e4863e815f 0x14f20fdc7150a79 0x7c29e4017802e) (w 0x28600080a0803f 0x14f204ec0010139 0x6c29e40db81b6 0xce1e480328037)) (q (w 0x19fa07bc3c901ed 0xf2435f41ff8792 0x14e029853c8403 0x5e2042c0010109) (w 0xf240ce41798002 0x3a61e480e8833b 0x3120e4c0010391 0x47c29e40c58002))) (q (q (w 0x6060c0853c823f 0x4aa017c001005d 0x4014412b8002 0x306060853c8053) (w 0x14f201bc0370a79 0x29c29e405b80b6 0x10e021853c814f 0x3203bc0770a79)) (q (w 0x27c29e40018002 0x19e2ae8066801b 0x14d204fc59102bd 0x5a2104c5370f8e) (w 0xae00583150056 0xc540f381d3038d 0xf8c09a41c78156 0x6e419a8474826b)))) (q (q (q (w 0x14e40a2853083a7 0x14e43c6851a828b 0x5b40e4420d8a6e 0x846252815e841f) (w 0x2ac29a42138d3e 0x16e16c805a8157 0x15e298878300ad 0x39c0f980710395)) (q (w 0xfc0b440718312 0x5a60f38540807f 0x40a012c3150049 0x74a0c4c6250b5e) (w 0xb6409441e78716 0x26604c81f083e7 0xcc2108c2110585 0x2c01f42158cba))) (q (q (w 0x5a60b48526807f 0x97a108c2d90421 0x26a10bc281091e 0x69429b421980e6) (w 0x14341da81550906 0xdbc00b41a58016 0xc9c0d281b3023e 0x85419b811704d6)) (q (w 0xee406182b30502 0xb3c19880c7076a 0x85a00bc0730596 0x844140833105fa) (w 0x86400180610032 0x20c00580170a66 0x162a00bc3b10516 0x5a429c853b0312))))) (q (q (q (q (w 0xec418e801b0756 0xacc39a812d05e2 0x9cc0058331061e 0x6600b809700e6) (w 0x4343b182550011 0x1cc00c86dd076a 0x5e00b80970126 0x60a00cc05d0a7d)) (q (w 0x45c031405d831e 0x55402a86ea80c3 0x77c0f140558282 0x2a405281d50892) (w 0x36406e820f02da 0x30e04480c880e7 0xb8a063c0630add 0x32608d80370d1e))) (q (q (w 0x52c10983e30d25 0xf9c0504085810a 0x4aa050c36d0016 0xbc405581a706e2) (w 0x44c005809d0712 0x18c064409d8486 0x2740a285408157 0x276089836d04e6)) (q (w 0x14ca064c0f90be5 0xf8c08340d981d2 0x2c04f40dd82c6 0x3543aa83a0813f) (w 0x3be09d80ee81d3 0x52a07cc00b02a1 0x2c081410d8016 0x6cc0de81be8207)))) (q (q (q (w 0x2c06f80c2822f 0x47e00581428187 0x67a096c00b028d 0x2c0cd41438016) (w 0x51e00581a0828b 0x57a0a5c00b02a5 0x2c0dc41518016 0x55600585e682a7)) (q (w 0x7020afc00b0351 0x2c0f041838016 0x5060058140831f 0x56a0b0c00b02c1) (w 0x2c020415b8016 0x31600580c48083 0xa201cc00b0071 0x2c00040298016))) (q (q (w 0x19e00580668003 0x79a02ac00b00a9 0x2c0c4419b8016 0x67e00581d28313) (w 0x2120d0c00b0bf1 0x2c06c40858016 0x1e424181428017 0x366291850d0aaa)) (q (w 0xc32030c0610e69 0x69612a874d002e 0x6920d3c47300f1 0x60403840b38166) (w 0x58433c85da8303 0xec1e58068834b 0x6d404480c5021a 0x3160d781aa80d3)))))) (q (q (q (q (q (w 0x51a086c6310a71 0x22c01d41a98106 0xedc286408b840e 0x6d606b81588357) (w 0x50a0dbc24f036d 0x50e06f81a50106 0x69616a820105ad 0xb8c06081fd03e9)) (q (w 0x51c0b180fa8183 0x41a07dc0df0ef6 0xf8c1bb81b98666 0x43e08781790722) (w 0xf1c198835703e5 0x414043800882f3 0x4d2043c1ef0166 0x5fc0244135861e))) (q (q (w 0x302024c1050236 0x452060c1050cb6 0x180a08ac16f02ce 0x30a000c61d0002) (w 0x1c20b3c4ab0906 0x186c0fd416f8436 0x9d40a1417f8366 0x50e03c81510906)) (q (w 0x60a034c2df00d1 0x4ec032418386b2 0x48e09d812280cb 0x16c20dec13b0775) (w 0x4ec27541c18276 0x64609d819083a7 0x73a0efc13b0cf9 0x4ec0f641cf8276)))) (q (q (q (w 0x48609d812083c3 0x7420f1c13b0a15 0x4ec04841d18276 0x53e09d814e8123) (w 0x9a05bc13b016d 0x4ec03340278276 0x36609d80d880cf 0x752042c2950109)) (q (w 0x43e0f2810f02c6 0x1c4406ec0dd0289 0x120c07c84ed080e 0x37c1a2833300f2) (w 0x1c1c0a8827506b2 0x149c0cc85370a76 0x52c24180dc8277 0xf0430e40dd80f2))) (q (q (w 0x14e41f3820d00de 0x149c0cc85370a76 0x54413a807908e6 0xe0405e81030c2a) (w 0x63405f414587be 0x2f40cc81b302fe 0x6ac19b40bf828a 0x5743d2414b817e)) (q (w 0x41c031805c82bb 0x14cc2cd807103ee 0x5841f182d905be 0xcdc29b8707080e) (w 0x14ec0cc853f0356 0x2f407c84ed028a 0x14d202ec0bd0296 0xb7c2998071038e))))) (q (q (q (q (w 0xcdc29b870702c2 0x14e429d8527028a 0x3e427c853f0a82 0xec25a807908b2) (w 0x1740d580bd0332 0xb141f1805a8297 0x14cc2de804100da 0x164c2a0807102d2)) (q (w 0x149c0cc83370b36 0x51402e85390a76 0x2f401d84a90296 0x574298405b8356) (w 0x14e429f813b076a 0x2f402d85270a76 0x14e202ec07908e6 0xbb431a83890c3a))) (q (q (w 0x46c1998337001a 0x18540a28527017e 0x2f402d805d0206 0x144054824c801b) (w 0x15ec099822f0512 0x4ac098816b062e 0x13540b484c307d2 0x116423980f909f2)) (q (w 0x15041c5852700f2 0x16c29d8539001a 0x14625b800d817a 0x14d429c809d009d) (w 0x14dc06f80dc809f 0x1cc388405b866e 0x13a02ec0790906 0x14dc061853302de)))) (q (q (q (w 0x17403c84830a7e 0x14e402881990e0e 0x13e0068527017a 0x13e02783a90019) (w 0x75430e81630371 0x10dc21981dd0712 0x12602480aa80bb 0xf9c08980df0001)) (q (w 0x185413a85390a6e 0x2f4000c1510206 0x1ce0288527083e 0x62c07a83c50389) (w 0x1cc0d9817f031a 0x3405e8199066e 0x13e00683a9009e 0x40ea84230c39))) (q (q (w 0x185429c803307ce 0x144293816d0206 0x1640644001817a 0xeac298802f0dd2) (w 0x1c408785330072 0x3e427c83370332 0x18540a882750906 0x37c239806f0206)) (q (w 0x150403c845902ca 0x149c29c811302e2 0x14405e804f0a6e 0x14d2000c001001a) (w 0x150422c80010dce 0x1e402885270a72 0x341d480bd009e 0xb9c0c385ca8003))))))))) (q (q (q (q (q (q (q (w 0xbe000851a801b 0x15f407780750321 0x3ac0794033812e 0x14fc1f38113031e) (w 0xec429385390a6e 0xe62cd815104ea 0x12c1f4810d023d 0x1e423983b10072)) (q (w 0x58c0e440398b36 0x15f4027c0ef0146 0x13c0654051812e 0xe341208378809f) (w 0x2cc16f8535040a 0x64004820b0046 0x14cc0278083011a 0x14e429d852700a2))) (q (q (w 0xec4086853f0a6e 0x40c30a803b0952 0x34200cc02f0b36 0x21c05d40238096) (w 0x1404980fd0042 0x11cc01180190006 0x166c293853900f2 0xe401783b1066e)) (q (w 0x3fa00cc3b50756 0x2cc0048139025e 0x18e42b1403980d6 0xcdc0fd8185002e) (w 0xed4028c11b023a 0x8a414740398072 0x20c070804d007e 0x15ec10182250a66)))) (q (q (q (w 0xa04019804f0282 0x994239802307d2 0x2840cf8079047a 0x14e4086853700d6) (w 0x6400085270a36 0x5ca011c3b10b36 0x4ac0ea82af014a 0x15040b480410312)) (q (w 0x4293853b0a72 0xe400c84010b36 0x8c1d8802f0032 0x1c9c000c3b50756) (w 0xc7402140198a76 0xce06080c68047 0x6201cc3a90031 0xe9c00c4041896e))) (q (q (w 0x35c0d087be8087 0x149c00c80970346 0x13e31e8534809b 0x1340d182770369) (w 0x429880970122 0xc340e9819c809b 0x56406b80310b42 0x82411e804d0b7a)) (q (w 0x11cc08685390142 0x40a9860d00f2 0xea401780410086 0xcfc30e40318032) (w 0x5e416c81290712 0xc7402e833107c6 0x312021c0190062 0x55c02184c302c6))))) (q (q (q (q (w 0x14e4096811f01ae 0x149c29b8783021a 0x3e4276824f0002 0x14fc0a9860d08b2) (w 0x12dc1d3807908e6 0x10e01780310032 0x14d429c809d096d 0xe9c00085270a62)) (q (w 0xe40218019009b 0x41409287968073 0x4d40834043812e 0x8f40b184f90616) (w 0x22c0ea80f90146 0x14dc086878303d6 0xe9c29885390a82 0x14cc01181690082))) (q (q (w 0x641d4824f0086 0x40188039005e 0x600c804d0a4e 0x2d4000401982ea) (w 0xbe05880008047 0x2018c1cd0001 0x75c0004039815a 0x10e0ec80008083)) (q (w 0x2026c1db0001 0x5ec0004059826e 0x1ae08c800080bb 0x2037c1490001) (w 0x7040004071829a 0x1d62dc800080e7 0x2043c1df0001 0x1704000408b8d3a)))) (q (q (q (w 0x2760e780008123 0x2050c0b90001 0x48400040a583c2 0x2ae3bc80008153) (w 0x2056c1e30001 0x3c00040b1829e 0x2d605b8000801f 0x205bc0db0001)) (q (w 0x6c000407d80fa 0x2e607680008037 0x200ec01d0001 0x14c00040bb83fe) (w 0xb6016800080a7 0x203bc0770001 0x4400040bf827e 0x9e01380008023))) (q (q (w 0x2060c5670001 0x29c004400181d2 0x4f2053c1050302 0x41405383ff02ee) (w 0x14e203fc19500fe 0x13c29f40a78412 0x22628d8089009f 0x30e29f85bd0199)) (q (w 0x1502062c4b70701 0x14e429885350056 0x6401881c28057 0x150401285348033) (w 0x146c0368146804b 0x146c02385388063 0x452023c5370a7e 0x57c1ad81470416)))))) (q (q (q (q (q (w 0x14e410680df0336 0x47a063c5370a82 0x2b2064c1530b32 0x30606280b30182) (w 0x322066c21f0349 0x19403d40c98f06 0x34c091407b818a 0x34605680bb0222)) (q (w 0x1ee062807b0159 0x2a2069c09503e1 0x25c2788009076a 0xd429840a9818a) (w 0x11e1da8046806b 0x55202fc09900bd 0xf9c10680df06ae 0x15a04cc51b0a6e))) (q (q (w 0x1cdc02140db8752 0x10609180408087 0x25401c80230199 0x2d405081f8812b) (w 0x19603280ca8143 0x2d602a83a707d1 0x29a034c0690a7d 0x185406483e90752)) (q (w 0x42c01e80cf0206 0x31405e80090176 0xf1c1ab820c807b 0x1ac02a83a302ae) (w 0x2ec1d481270216 0x3140a8827501a2 0xc54014808080ab 0x15043c185390a6a)))) (q (q (q (w 0x2f43c280550a62 0x1ea014c03d018a 0xa605e8029000e 0xd402b823d0339) (w 0x1e1401ac3a90f06 0x31405e80290022 0x1c0468064807b 0xa60628029007a)) (q (w 0x146c29b80df02b1 0xed417382d10406 0xa400b80bd018a 0xeac02380d8807b) (w 0x13c4041803d0e0e 0xed40a8800904ea 0xf601480bd018a 0xf404d84f10011))) (q (q (w 0x1cc122403d8052 0x154023840c80ab 0x314047815104ea 0x15601e8029017a) (w 0x146c03680850a69 0x1c04381630a66 0x12a4044807301e2 0x1cc07885330076)) (q (w 0x15401e80bd018a 0xeac063853a807b 0x1e424180c5076a 0x1b428d815104ea) (w 0x2f401e80290a66 0x1a428d403d80aa 0x35c085814080ab 0x7405c83e9009a))))) (q (q (q (q (w 0x3c27881bb0756 0x3e06280b10012 0x12d401f80eb05e9 0xec14a83150106) (w 0x14cc249853509e2 0x761d580210a82 0xea429d81a700cd 0x22c02581d101ae)) (q (w 0x7402e872b011a 0x3e06080c5001e 0x13c4041804f0a65 0x30406280b10012) (w 0x2a4007803b0952 0x12e05e8029007a 0x2a402580c10039 0x7605e8029007a))) (q (q (w 0x118c0df81230085 0x22c0d681d101ca 0x1c02e872b011a 0xf4054800f003a) (w 0x1e06280bd0052 0x312007c2e70fa5 0x2ec08583af016a 0x3441d88007000a)) (q (w 0x1c0028003018a 0x32c1d38492803b 0x28406d87848053 0x3f4002800f0052) (w 0xa2007c0930196 0x1c00e8093000a 0x118c37680408053 0x69424681b101ee)))) (q (q (q (w 0x540028003004e 0xe04980cb0026 0xa400180350925 0x24c07e80cb001e) (w 0x3140038005003a 0x14da003c0910007 0x1e0c0f48533012a 0x3e1f4851b00aa)) (q (w 0xa2c00582e709fd 0xec25a80090a12 0x8c01c802f0146 0x19aa004c0030b06) (w 0x2c28485ed0496 0xc011802f0146 0x24400780af0017 0x3142c1803b096a))) (q (q (w 0x6c2007c0030012 0x2a009c02d0032 0x4c057803b096a 0x1c049800101c6) (w 0xbc007802d0246 0xc00480c50b06 0x8c05185830056 0x9429940018006)) (q (w 0x2e1d880008013 0x1b414a81010131 0x12a400685330a6a 0xed40a882750076) (w 0xc01180c50002 0xeac000400f8016 0x34010800e8027 0xc0118039005e))))))) (q (q (q (q (q (w 0x11c29d400d8002 0x4062815104ea 0x1a005c00d0016 0x8c009800b00be) (w 0x22003c0010006 0x24401d84b501a6 0x400180230146 0x59c0614001800e)) (q (w 0x38c06a40038a6e 0x6dc03e8071014a 0xcc42b7824b0596 0x1bc073817d00c2) (w 0x14c1d4824f016e 0x1e0008059018a 0x1c004c0330379 0x6a2003c0c50002))) (q (q (w 0x8c07381cb02c6 0x400480c48017 0x37c04f800a8013 0x114198853708ee) (w 0x2402483a9049e 0x2600080c505ce 0x7c3478193006d 0x3ea006c0010236)) (q (w 0x54401f848304ea 0xea429b85bd00f2 0x24299806d0f0a 0x146c06285310b06) (w 0xe00185328013 0x3e011810501e1 0x18c19882d900b5 0xea4062800f0027)))) (q (q (q (w 0x1fc009400f8002 0x14fc28d80c5001e 0xc00083a9066e 0x14fc2c187850752) (w 0x31428d80090e0e 0x1e2408b81ae8007 0x1c40d6800501c6 0x16405f80970022)) (q (w 0x1e2c18006800b 0x2dc03b80230155 0x1c3c2800d049e 0x1ba003c00100b2) (w 0x14dc19b81970516 0xec25487850752 0x160c002853305be 0x14c400180070a7e))) (q (q (w 0x37c0c140038002 0x146c29d85370a7e 0x16ec03a8050800b 0x7ec1d5809d002e) (w 0x413980c50236 0x58c0184007866e 0x2cc00580ad0a66 0x6c28d80c50046)) (q (w 0x26000800304e6 0x27408482e70db9 0x56c1ab83e3082e 0xe2c1f483150266) (w 0x3e426a83370a76 0x429c80070a82 0x22003c535018a 0x14dc00380df013e))))) (q (q (w 0x314139801b0a36 0xeac22e80bd066e 0x14ca003c0010006 0x1c1c002853b0286) (w 0xc139801b0a36 0x14dc003853f0002 0xc1d580c508ba 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h32 h40 h55 h59 h61 h79 h80 h95 h111 h112 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R (R (R Z3903 u32 32) u72 72) u96 96)
  have u12 := (R (R (R Z3925 u32 32) u76 76) u96 96)
  have u14 := (R (R (R Z3946 u32 32) u78 78) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2537832 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3071,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R (R Z2006 u104 104) u111 111),Z3578,(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨(R u82 Z1000 82),Z2311,Z3881,(R u82 Z1000 82)⟩,⟨Z1280,(R u119 Z2730 119),Z1280,Z1280⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R Z1794 u97 97),Z3191,(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R (R u12 Z590 12) u16 16),Z2102,Z3686,(R (R u12 Z590 12) u16 16)⟩,⟨Z1069,Z2363,Z4044,Z1069⟩,⟨(R Z1367 u59 59),(R Z2802 u114 114),(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z1860,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u14 (R u8 Z249 8) 14)⟩,⟨(R (R u14 Z695 14) u16 16),(R Z2191 u59 59),Z3789,(R (R u14 Z695 14) u16 16)⟩,⟨(R Z1151 u55 55),Z2610,(R (R Z4078 u32 32) u96 96),(R Z1151 u55 55)⟩,⟨Z1447,Z2872,Z1447,Z1447⟩⟩,⟨⟨(R u79 Z344 79),(R Z1904 u97 97),Z3456,(R u79 Z344 79)⟩,⟨Z936,(R u112 Z2250 112),Z3837,Z936⟩,⟨(R (R Z1233 u72 72) u96 96),Z2682,(R (R Z1233 u72 72) u96 96),(R (R Z1233 u72 72) u96 96)⟩,⟨Z1507,(R (R Z2964 u123 123) u125 125),Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1765,(R Z3094 u59 59),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u12 Z522 12),(R u40 (R u8 Z2027 8) 40),Z3594,(R u12 Z522 12)⟩,⟨Z1021,(R (R Z2325 u111 111) u125 125),Z3885,Z1021⟩,⟨(R u18 Z1297 18),Z2753,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1799,(R Z3200 u61 61),(R u1 Z211 1)⟩,⟨(R u14 Z626 14),(R Z2112 u97 97),Z3722,(R u14 Z626 14)⟩,⟨(R u18 Z1089 18),(R u63 Z2394 63),Z4053,(R u18 Z1089 18)⟩,⟨Z1381,(R u127 (R u119 Z2837 119) 127),Z1381,Z1381⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z1880,Z3317,(R (R (R Z299 u66 66) u72 72) u78 78)⟩,⟨(R u79 Z761 79),Z2198,Z3805,(R u79 Z761 79)⟩,⟨(R u119 Z1162 119),(R (R Z2620 u55 55) u59 59),Z4109,(R u119 Z1162 119)⟩,⟨(R Z1473 u61 61),Z2912,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),(R u40 (R u34 Z1917 34) 40),Z3496,(R u40 (R u8 Z372 8) 40)⟩,⟨Z961,Z2257,Z3849,Z961⟩,⟨Z1245,(R Z2696 u114 114),Z1245,Z1245⟩,⟨Z1533,(R Z2989 u50 50),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1779,Z3112,(R u65 Z125 65)⟩,⟨Z554,Z2070,Z3613,Z554⟩,⟨Z1037,(R u14 Z2336 14),Z4024,Z1037⟩,⟨(R u82 Z1325 82),Z2762,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1827 98),Z3223,(R u65 Z227 65)⟩,⟨(R u79 Z658 79),(R u98 Z2145 98),Z3737,(R u79 Z658 79)⟩,⟨(R u82 Z1113 82),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),(R (R Z4067 u32 32) u96 96),(R u82 Z1113 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u127 (R u119 Z2846 119) 127),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u8 Z306 8),Z1887,Z3331,(R u8 Z306 8)⟩,⟨(R u82 Z907 82),(R (R Z2217 u111 111) u123 123),Z3813,(R u82 Z907 82)⟩,⟨(R u119 Z1171 119),(R u119 Z2633 119),Z4128,(R u119 Z1171 119)⟩,⟨Z1490,(R (R Z2934 u59 59) u61 61),Z1490,Z1490⟩⟩,⟨⟨(R u65 Z446 65),(R Z1955 u104 104),Z3540,(R u65 Z446 65)⟩,⟨(R Z966 u81 81),Z2276,Z3860,(R Z966 u81 81)⟩,⟨(R Z1256 u17 17),Z2707,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u63 Z1566 63),Z2997,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1789,(R (R Z3119 u123 123) u128 128),(R u65 Z129 65)⟩,⟨Z558,Z2080,Z3639,Z558⟩,⟨Z1057,(R u112 Z2356 112),Z4034,Z1057⟩,⟨Z1341,Z2793,Z1341,Z1341⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1841 98),(R (R Z3227 u125 125) u128 128),(R u65 Z237 65)⟩,⟨Z664,(R u98 Z2157 98),Z3756,Z664⟩,⟨Z1126,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4074 u32 32) u96 96),Z1126⟩,⟨Z1424,(R u127 (R u119 Z2852 119) 127),Z1424,Z1424⟩⟩,⟨⟨Z319,Z1898,Z3339,Z319⟩,⟨Z922,Z2223,Z3828,Z922⟩,⟨(R u8 Z1185 8),Z2652,Z4162,(R u8 Z1185 8)⟩,⟨(R Z1498 u125 125),Z2948,(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨(R u65 Z452 65),(R Z1984 u55 55),Z3572,(R u65 Z452 65)⟩,⟨(R u18 Z983 18),(R Z2300 u61 61),Z3873,(R u18 Z983 18)⟩,⟨Z1268,(R (R Z2724 u55 55) u61 61),Z1268,Z1268⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3013 u114 114),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1746,Z3089,(R u65 Z24 65)⟩,⟨Z512,(R u40 (R u8 Z2015 8) 40),Z3579,Z512⟩,⟨(R u82 Z1007 82),Z2320,Z3882,(R u82 Z1007 82)⟩,⟨(R Z1282 u81 81),Z2736,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z194,(R Z1795 u97 97),Z3195,Z194⟩,⟨Z618,Z2103,Z3718,Z618⟩,⟨(R Z1072 u81 81),(R u112 Z2367 112),Z4046,(R Z1072 u81 81)⟩,⟨Z1369,(R Z2804 u114 114),Z1369,Z1369⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z1866,(R u63 Z3265 63),(R u14 (R u8 Z261 8) 14)⟩,⟨(R u80 (R u79 Z751 79) 80),(R Z2193 u59 59),Z3791,(R u80 (R u79 Z751 79) 80)⟩,⟨(R Z1153 u55 55),(R (R Z2615 u55 55) u59 59),Z4103,(R Z1153 u55 55)⟩,⟨(R Z1469 u61 61),(R Z2881 u55 55),(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R u79 Z346 79),(R u40 (R u34 Z1906 34) 40),Z3458,(R u79 Z346 79)⟩,⟨Z951,Z2252,Z3839,Z951⟩,⟨Z1235,Z2690,Z1235,Z1235⟩,⟨(R u14 Z1508 14),Z2965,(R u14 Z1508 14),(R u14 Z1508 14)⟩⟩⟩,⟨⟨⟨Z88,Z1766,(R Z3095 u59 59),Z88⟩,⟨Z528,Z2064,Z3595,Z528⟩,⟨Z1023,(R (R Z2326 u111 111) u125 125),Z3886,Z1023⟩,⟨(R u82 Z1316 82),Z2755,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u40 (R u34 Z1800 34) 40),(R Z3201 u61 61),(R u65 Z221 65)⟩,⟨(R u14 Z628 14),(R Z2114 u97 97),Z3724,(R u14 Z628 14)⟩,⟨(R u82 Z1103 82),(R u63 Z2396 63),Z4059,(R u82 Z1103 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u127 (R u119 Z2840 119) 127),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z300,Z1881,Z3318,Z300⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2200,Z3806,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u119 Z1165 119),(R u119 Z2621 119),Z4111,(R u119 Z1165 119)⟩,⟨Z1478,Z2922,Z1478,Z1478⟩⟩,⟨⟨Z406,(R u98 Z1936 98),Z3536,Z406⟩,⟨Z962,(R u112 Z2261 112),Z3854,Z962⟩,⟨Z1247,(R Z2697 u114 114),Z1247,Z1247⟩,⟨Z1535,Z2992,Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1780,Z3113,(R u65 Z126 65)⟩,⟨(R u79 Z555 79),Z2074,Z3620,(R u79 Z555 79)⟩,⟨Z1038,(R u14 Z2338 14),Z4028,Z1038⟩,⟨(R u82 Z1328 82),(R Z2779 u50 50),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1828 98),(R (R Z3224 u125 125) u128 128),(R u65 Z231 65)⟩,⟨(R u79 Z659 79),(R u98 Z2148 98),Z3738,(R u79 Z659 79)⟩,⟨(R u82 Z1115 82),Z2488,(R (R Z4068 u32 32) u96 96),(R u82 Z1115 82)⟩,⟨Z1394,(R u127 (R u119 Z2847 119) 127),Z1394,Z1394⟩⟩,⟨⟨(R u8 Z307 8),Z1892,Z3333,(R u8 Z307 8)⟩,⟨(R u82 Z910 82),(R (R Z2219 u111 111) u123 123),Z3817,(R u82 Z910 82)⟩,⟨(R u119 Z1174 119),(R u119 Z2639 119),Z4129,(R u119 Z1174 119)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2935 u59 59) u61 61),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z447 65),Z1958,Z3543,(R u65 Z447 65)⟩,⟨(R Z967 u81 81),Z2285,Z3861,(R Z967 u81 81)⟩,⟨(R Z1259 u17 17),Z2710,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u63 Z1568 63),Z2998,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1790,(R (R Z3120 u123 123) u128 128),(R u65 Z130 65)⟩,⟨(R Z562 u76 76),Z2083,Z3682,(R Z562 u76 76)⟩,⟨Z1058,(R u112 Z2357 112),(R (R Z4035 u32 32) u96 96),Z1058⟩,⟨(R Z1363 u59 59),Z2794,(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1850 u104 104),(R u63 Z3235 63),(R u65 Z238 65)⟩,⟨(R Z669 u78 78),(R u98 Z2158 98),Z3763,(R Z669 u78 78)⟩,⟨Z1129,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4075 u32 32) u96 96),Z1129⟩,⟨Z1429,(R u119 Z2855 119),Z1429,Z1429⟩⟩,⟨⟨(R u79 Z340 79),(R Z1900 u97 97),Z3341,(R u79 Z340 79)⟩,⟨Z924,(R u12 Z2227 12),Z3830,Z924⟩,⟨(R u8 Z1188 8),Z2654,(R u8 Z1188 8),(R u8 Z1188 8)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z455,(R u119 Z1996 119),Z3574,Z455⟩,⟨(R u82 Z997 82),(R Z2302 u61 61),Z3874,(R u82 Z997 82)⟩,⟨Z1273,(R (R Z2726 u55 55) u61 61),Z1273,Z1273⟩,⟨(R u98 Z1735 98),(R Z3015 u114 114),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1754,(R Z3092 u59 59),(R u65 Z25 65)⟩,⟨(R u12 Z516 12),(R u40 (R u8 Z2018 8) 40),Z3589,(R u12 Z516 12)⟩,⟨(R u82 Z1010 82),(R (R Z2323 u111 111) u125 125),Z3883,(R u82 Z1010 82)⟩,⟨(R Z1285 u81 81),(R u119 Z2739 119),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1796 u97 97),(R Z3198 u61 61),(R u1 Z205 1)⟩,⟨(R u14 Z624 14),Z2106,Z3719,(R u14 Z624 14)⟩,⟨(R Z1074 u81 81),(R u112 Z2369 112),Z4047,(R Z1074 u81 81)⟩,⟨Z1370,(R Z2805 u114 114),Z1370,Z1370⟩⟩,⟨⟨Z283,Z1867,(R u63 Z3266 63),Z283⟩,⟨(R u80 (R u79 Z752 79) 80),(R Z2195 u59 59),Z3801,(R u80 (R u79 Z752 79) 80)⟩,⟨(R Z1154 u55 55),(R (R Z2616 u55 55) u59 59),Z4104,(R Z1154 u55 55)⟩,⟨(R Z1470 u61 61),(R u119 Z2886 119),(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R Z349 u72 72),(R u34 Z1911 34),Z3488,(R Z349 u72 72)⟩,⟨Z952,(R u112 Z2254 112),Z3840,Z952⟩,⟨Z1236,Z2691,Z1236,Z1236⟩,⟨Z1509,Z2966,Z1509,Z1509⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1777,(R Z3096 u59 59),(R u1 Z101 1)⟩,⟨(R u79 Z550 79),Z2065,Z3596,(R u79 Z550 79)⟩,⟨Z1027,(R (R Z2328 u111 111) u125 125),(R (R Z4019 u32 32) u96 96),Z1027⟩,⟨(R u82 Z1319 82),Z2756,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u34 Z1802 34),Z3220,(R u65 Z225 65)⟩,⟨(R u79 Z656 79),(R Z2115 u97 97),Z3733,(R u79 Z656 79)⟩,⟨(R u82 Z1107 82),(R u63 Z2399 63),Z4060,(R u82 Z1107 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u127 (R u119 Z2841 119) 127),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u8 Z303 8),Z1882,Z3325,(R u8 Z303 8)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2205,Z3808,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1167,Z2623,Z4114,Z1167⟩,⟨Z1479,Z2932,Z1479,Z1479⟩⟩,⟨⟨Z429,(R u98 Z1937 98),Z3538,Z429⟩,⟨Z963,(R u112 Z2266 112),Z3858,Z963⟩,⟨Z1248,Z2700,Z1248,Z1248⟩,⟨(R (R Z1547 u78 78) u96 96),Z2994,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1781,Z3117,(R u65 Z127 65)⟩,⟨(R u79 Z556 79),Z2076,Z3632,(R u79 Z556 79)⟩,⟨Z1039,(R u14 Z2339 14),Z4029,Z1039⟩,⟨(R u82 Z1329 82),Z2787,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1839 98),(R (R Z3225 u125 125) u128 128),(R u65 Z232 65)⟩,⟨(R u79 Z660 79),(R u98 Z2151 98),Z3739,(R u79 Z660 79)⟩,⟨(R u82 Z1119 82),Z2499,(R (R Z4069 u32 32) u96 96),(R u82 Z1119 82)⟩,⟨(R u12 Z1404 12),(R u127 (R u119 Z2849 119) 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩⟩,⟨⟨(R u8 Z310 8),Z1893,Z3335,(R u8 Z310 8)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2221 u111 111) u123 123),Z3826,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1176 u95 95),(R Z2644 u123 123),Z4154,(R Z1176 u95 95)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2938 u59 59) u61 61),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z449 65),Z1969,Z3553,(R u65 Z449 65)⟩,⟨(R Z969 u81 81),(R Z2297 u61 61),Z3863,(R Z969 u81 81)⟩,⟨Z1262,(R (R Z2721 u55 55) u61 61),Z1262,Z1262⟩,⟨(R u63 Z1571 63),Z3003,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨Z139,Z1791,(R (R Z3122 u123 123) u128 128),Z139⟩,⟨(R u12 Z569 12),Z2091,Z3683,(R u12 Z569 12)⟩,⟨Z1063,(R u112 Z2358 112),Z4038,Z1063⟩,⟨(R Z1364 u59 59),Z2795,(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨(R u65 Z239 65),Z1852,(R u63 Z3236 63),(R u65 Z239 65)⟩,⟨(R (R u14 Z693 14) u16 16),(R u98 Z2160 98),Z3784,(R (R u14 Z693 14) u16 16)⟩,⟨Z1140,Z2594,(R (R Z4076 u32 32) u96 96),Z1140⟩,⟨(R (R Z1441 u76 76) u96 96),Z2859,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R u79 Z341 79),(R Z1901 u97 97),Z3410,(R u79 Z341 79)⟩,⟨Z934,(R u12 Z2232 12),Z3833,Z934⟩,⟨(R u8 Z1192 8),Z2678,(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨Z1500,(R (R Z2960 u123 123) u125 125),Z1500,Z1500⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R u119 Z2000 119),Z3575,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u82 Z998 82),Z2307,Z3875,(R u82 Z998 82)⟩,⟨Z1274,(R u119 Z2727 119),Z1274,Z1274⟩,⟨(R u98 Z1736 98),(R Z3016 u114 114),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1763,(R Z3093 u59 59),(R u65 Z28 65)⟩,⟨(R u12 Z521 12),(R u40 (R u8 Z2021 8) 40),Z3591,(R u12 Z521 12)⟩,⟨(R u82 Z1011 82),(R Z2324 u111 111),Z3884,(R u82 Z1011 82)⟩,⟨(R Z1286 u81 81),(R Z2751 u125 125),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1798 u97 97),(R Z3199 u61 61),(R u1 Z207 1)⟩,⟨(R u14 Z625 14),Z2109,Z3721,(R u14 Z625 14)⟩,⟨(R Z1075 u81 81),(R Z2380 u78 78),(R (R Z4050 u32 32) u96 96),(R Z1075 u81 81)⟩,⟨Z1375,(R u127 (R u119 Z2834 119) 127),Z1375,Z1375⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1868,(R u63 Z3269 63),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨(R u80 (R u79 Z755 79) 80),(R Z2196 u59 59),Z3803,(R u80 (R u79 Z755 79) 80)⟩,⟨(R Z1155 u55 55),(R (R Z2619 u55 55) u59 59),Z4108,(R Z1155 u55 55)⟩,⟨(R Z1471 u61 61),(R (R Z2911 u104 104) u128 128),(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R u40 (R u34 Z1916 34) 40),Z3495,(R u40 (R u8 Z357 8) 40)⟩,⟨Z960,(R u112 Z2255 112),Z3841,Z960⟩,⟨Z1239,Z2693,Z1239,Z1239⟩,⟨(R u14 Z1510 14),Z2972,(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1778,Z3111,(R u65 Z115 65)⟩,⟨(R u79 Z551 79),Z2067,Z3606,(R u79 Z551 79)⟩,⟨Z1032,Z2329,Z4023,Z1032⟩,⟨(R u82 Z1323 82),Z2757,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u40 (R u34 Z1811 34) 40),Z3222,(R u65 Z226 65)⟩,⟨(R u79 Z657 79),(R u34 Z2134 34),Z3735,(R u79 Z657 79)⟩,⟨(R u82 Z1109 82),(R u112 (R u80 Z2474 80) 112),Z4061,(R u82 Z1109 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u127 (R u119 Z2843 119) 127),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u8 Z304 8),Z1886,Z3328,(R u8 Z304 8)⟩,⟨(R u82 Z906 82),Z2211,Z3810,(R u82 Z906 82)⟩,⟨(R u119 Z1168 119),(R u119 Z2626 119),Z4127,(R u119 Z1168 119)⟩,⟨Z1481,(R (R Z2933 u59 59) u61 61),Z1481,Z1481⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1948 98),Z3539,(R u65 Z443 65)⟩,⟨(R Z964 u81 81),(R Z2273 u76 76),Z3859,(R Z964 u81 81)⟩,⟨Z1251,Z2706,Z1251,Z1251⟩,⟨(R (R Z1552 u78 78) u96 96),Z2995,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1782,(R (R Z3118 u123 123) u128 128),(R u65 Z128 65)⟩,⟨(R u79 Z557 79),Z2077,Z3635,(R u79 Z557 79)⟩,⟨Z1051,(R u14 Z2348 14),Z4031,Z1051⟩,⟨(R u82 Z1332 82),Z2788,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1840 98),(R (R Z3226 u125 125) u128 128),(R u65 Z233 65)⟩,⟨Z663,(R u98 Z2154 98),Z3741,Z663⟩,⟨(R u82 Z1120 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z4073 u32 32) u96 96),(R u82 Z1120 82)⟩,⟨(R u12 Z1410 12),(R u127 (R u119 Z2850 119) 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩⟩,⟨⟨Z316,Z1894,Z3337,Z316⟩,⟨Z917,(R (R Z2222 u111 111) u123 123),Z3827,Z917⟩,⟨Z1182,Z2647,Z4155,Z1182⟩,⟨(R (R Z1497 u95 95) u125 125),Z2946,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z450 65),Z1971,Z3561,(R u65 Z450 65)⟩,⟨Z970,(R Z2299 u61 61),Z3866,Z970⟩,⟨Z1265,(R (R Z2722 u55 55) u61 61),Z1265,Z1265⟩,⟨(R (R Z1574 u15 15) u32 32),Z3004,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z1792,Z3177,(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R (R u12 Z587 12) u16 16),Z2097,Z3684,(R (R u12 Z587 12) u16 16)⟩,⟨Z1064,Z2361,Z4040,Z1064⟩,⟨(R Z1366 u59 59),Z2799,(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩,⟨⟨Z244,Z1854,(R u63 Z3246 63),Z244⟩,⟨(R (R u14 Z694 14) u16 16),Z2170,Z3787,(R (R u14 Z694 14) u16 16)⟩,⟨Z1146,Z2598,(R (R Z4077 u32 32) u96 96),Z1146⟩,⟨(R (R Z1446 u76 76) u96 96),Z2870,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1903 u97 97),Z3439,(R u79 Z343 79)⟩,⟨Z935,(R u12 Z2233 12),Z3835,Z935⟩,⟨(R (R Z1232 u72 72) u96 96),Z2681,(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨(R u14 Z1506 14),(R (R Z2961 u123 123) u125 125),(R u14 Z1506 14),(R u14 Z1506 14)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R u119 Z2003 119),Z3577,(R u14 (R u12 Z471 12) 14)⟩,⟨(R u82 Z999 82),Z2309,Z3880,(R u82 Z999 82)⟩,⟨Z1277,(R u119 Z2729 119),Z1277,Z1277⟩,⟨(R u98 Z1739 98),(R Z3017 u114 114),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
