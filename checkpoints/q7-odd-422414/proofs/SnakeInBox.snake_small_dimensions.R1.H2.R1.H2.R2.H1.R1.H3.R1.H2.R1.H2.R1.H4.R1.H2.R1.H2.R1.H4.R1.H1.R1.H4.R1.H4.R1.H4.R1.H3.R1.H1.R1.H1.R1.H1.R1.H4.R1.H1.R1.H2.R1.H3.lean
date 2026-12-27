import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2577435 : Store4 := (node (node (node (node (node (lf 155659) (lf 16443220149) (lf 12987084341976316444752) (lf 3391851)) (node (lf 10035389090457605750792) (lf 1876173) (lf 68727060930637) (lf 15435874328)) (node (lf 1384611) (lf 114912858300559) (lf 1135041811574325428) (lf 126456320278586)) (node (lf 4094042157) (lf 14430036119) (lf 3375401) (lf 16241279077))) (node (node (lf 4764917767) (lf 33539064487963) (lf 2007269) (lf 3424627)) (node (lf 7748434236364146507923) (lf 8486466154191170060422) (lf 62129722695761) (lf 15704342556)) (node (lf 56628003266567) (lf 132505178595533) (lf 14020102025498824900700) (lf 15436636262)) (node (lf 1360113478899384334) (lf 14564376776) (lf 3473723) (lf 1360113478899384334))) (node (node (lf 5033287691) (lf 33539064438813) (lf 15503777959) (lf 3383707)) (node (lf 10330573028832560988168) (lf 1663051) (lf 1085497268139327664) (lf 1876003)) (node (lf 11342766217) (lf 133605092909203) (lf 8658067569) (lf 131955220676686)) (node (lf 132503030849709) (lf 120960977551514) (lf 3440975) (lf 132503030849709))) (node (node (lf 43431850270727) (lf 614467) (lf 1630362445917470794) (lf 1875984)) (node (lf 51131384569883) (lf 6241787981) (lf 16309182643) (lf 11677728814)) (node (lf 102816082665643) (lf 52232775721043) (lf 3482023) (lf 128657491050586)) (node (lf 133603213598867) (lf 121510666338508) (lf 3408225) (lf 133603213598867)))) (node (node (node (lf 1335431) (lf 170428060811302) (lf 106994141370980030466244642) (lf 3539307)) (node (lf 3422740499) (lf 56630687948871) (lf 139104396091627) (lf 16912449560)) (node (lf 1482921) (lf 114363102478478) (lf 16242229462) (lf 138550948364346)) (node (lf 12684992683) (lf 5973401685) (lf 3457327) (lf 131956831289446))) (node (node (lf 10134610055) (lf 1414162721943142426) (lf 56631493189671) (lf 3252619)) (node (lf 1237015) (lf 5973352521) (lf 13577380161132188991536) (lf 11678277678)) (node (lf 127005338427527) (lf 131955422757064) (lf 139104664527069) (lf 16107724912)) (node (lf 97318524477583) (lf 50033349713947) (lf 3178821) (lf 97318524477583))) (node (node (lf 11476787339) (lf 12685107373) (lf 7047274569) (lf 3506559)) (node (lf 50031738724379) (lf 120410416455883) (lf 1666395641519816786) (lf 15704809578)) (node (lf 15637815465) (lf 8929206032956583854226) (lf 8657969249) (lf 14362083414)) (node (lf 16174686381) (lf 53332555817045) (lf 3277139) (lf 16174686381))) (node (node (lf 113811198697611) (lf 1663171) (lf 130307900334283) (lf 16241278992)) (node (lf 1269903) (lf 14832738507) (lf 7852679253) (lf 128654538260526)) (node (lf 102816082649227) (lf 52232641470487) (lf 3391755) (lf 827488)) (node (lf 1482805) (lf 6510338127) (lf 3514795) (lf 1482805)))) (node (node (node (lf 1597579) (lf 1515577) (lf 1876069) (lf 3375473)) (node (lf 10403094675) (lf 118211393167559) (lf 139104127639725) (lf 12482723868)) (node (lf 1876149) (lf 53331750412361) (lf 8657903673) (lf 14362894422)) (node (lf 15906250925) (lf 5973401673) (lf 3408183) (lf 133056611369066))) (node (node (lf 13355901063) (lf 102816351084699) (lf 1612345298024710182) (lf 3449251)) (node (lf 5838659591) (lf 15638012103) (lf 132507057856721) (lf 13825064995)) (node (lf 1384489) (lf 102157552558725185994768402) (lf 139104597410012) (lf 16913031292)) (node (lf 96768768655502) (lf 12765561280206010400794) (lf 3162439) (lf 96768768655502))) (node (node (lf 13624500363) (lf 16980091061) (lf 132506789404841) (lf 1335312)) (node (lf 12550627467) (lf 120410416439435) (lf 16443662563) (lf 16241680498)) (node (lf 1400875) (lf 7852499029) (lf 3219847) (lf 128657222615126)) (node (lf 3959857203) (lf 68725718605853) (lf 3424599) (lf 3959857203))) (node (node (lf 13892968591) (lf 11953940565911115726914) (lf 129758144512202) (lf 11677319192)) (node (lf 352291) (lf 15906611405) (lf 112434676543674628493180980) (lf 12482797626)) (node (lf 6862972516324592599178) (lf 12617969311018801217558) (lf 3375385) (lf 16107044960)) (node (lf 7852236853) (lf 53332690051161) (lf 3359079) (lf 7852236853)))) (node (node (node (lf 1105927) (lf 3825541145) (lf 958565) (lf 3482023)) (node (lf 14161207443) (lf 118211393151111) (lf 8855504637150434525356) (lf 14630469660)) (node (lf 56628003282983) (lf 53331750395921) (lf 1693423835615526968) (lf 1597536)) (node (lf 26941189349391) (lf 53332287332377) (lf 3522871) (lf 138554706460786))) (node (node (lf 22541666230281) (lf 102816283967642) (lf 15638257831) (lf 3416479)) (node (lf 117657878806662) (lf 14027399305) (lf 132506990739664) (lf 14630469667)) (node (lf 7046766601) (lf 133605361361107) (lf 1139544861982818492) (lf 13825253454)) (node (lf 26941189333009) (lf 121510733373595) (lf 3162443) (lf 26941189333009))) (node (node (lf 1171471) (lf 1548465) (lf 1925227) (lf 13825064976)) (node (lf 120409073868939) (lf 8634004080183119200394) (lf 134706483716275) (lf 13087653934)) (node (lf 32438747488267) (lf 14832836821) (lf 3326211) (lf 14630518874)) (node (lf 7718002739) (lf 53332555702301) (lf 3391835) (lf 7718002739))) (node (node (lf 44533509398543) (lf 1679561) (lf 1941613) (lf 13825064984)) (node (lf 1400995) (lf 12322785372643846045710) (lf 1135041812513980628) (lf 119859250413626)) (node (lf 8633913991695749628042) (lf 14564384967) (lf 3178789) (lf 15704342629)) (node (lf 16443154611) (lf 12986944728738600517712) (lf 3506535) (lf 16443154611))))) (node (node (node (node (lf 9518817198302440800262) (lf 9002857885867424759956) (lf 1859683) (lf 3441003)) (node (lf 1204243) (lf 1876181) (lf 68727060930605) (lf 15704342552)) (node (lf 1417379) (lf 114912858267791) (lf 1990887) (lf 128655343566906)) (node (lf 7315267629) (lf 972895731106496662) (lf 3359023) (lf 16242221170))) (node (node (lf 4765048839) (lf 1414163272303001642) (lf 1892455) (lf 3473779)) (node (lf 15944596496403) (lf 1646665) (lf 62129722695729) (lf 16107044892)) (node (lf 96218610196615) (lf 132505178595529) (lf 14020102025498824900668) (lf 15704342595)) (node (lf 1360112928808026126) (lf 14564360392) (lf 3522875) (lf 1360112928808026126))) (node (node (lf 5033385995) (lf 68723570860061) (lf 1044962122311188646) (lf 3408255)) (node (lf 1269787) (lf 58829040082955) (lf 1990771) (lf 1876131)) (node (lf 15637749927) (lf 133605361344659) (lf 8658067553) (lf 133054732320846)) (node (lf 11879702697) (lf 990912328639266970) (lf 3457359) (lf 11879702697))) (node (node (lf 43433863553039) (lf 680003) (lf 1630362445917470762) (lf 15435874320)) (node (lf 51131384569877) (lf 7315529805) (lf 1099011914909499570) (lf 11677769774)) (node (lf 129204361732267) (lf 48934106587159) (lf 3514795) (lf 131956025983066)) (node (lf 837768498751226002) (lf 138553297895628) (lf 3440993) (lf 837768498751226002)))) (node (node (node (lf 1597575) (lf 170428060811286) (lf 8634112179769926238370) (lf 3244397)) (node (lf 5570224147) (lf 56630687883271) (lf 132507057873101) (lf 286748)) (node (lf 1876137) (lf 114363102445710) (lf 8658001977) (lf 13825065027)) (node (lf 11611234445) (lf 48934106603545) (lf 3506479) (lf 133056342933606))) (node (node (lf 11208351879) (lf 103916399648939) (lf 1612345848116297798) (lf 3375481)) (node (lf 1677910035) (lf 7047094345) (lf 13577380161132188794928) (lf 12482723875)) (node (lf 783718705347707014) (lf 1728595) (lf 139104664527037) (lf 16241279043)) (node (lf 96218744414351) (lf 12765570287955625001034) (lf 3227973) (lf 96218744414351))) (node (node (lf 13624270987) (lf 16980091067) (lf 7047274537) (lf 3539327)) (node (lf 50031738707979) (lf 129206509478091) (lf 1666395641519816754) (lf 16107044899)) (node (lf 12416524425) (lf 5973385299) (lf 3162371) (lf 14362124374)) (node (lf 16174686377) (lf 53332555817037) (lf 3293523) (lf 16174686377))) (node (node (lf 11745222791) (lf 1728707) (lf 130307900334251) (lf 16912449552)) (node (lf 1237135) (lf 15906480331) (lf 7852679221) (lf 131953073193006)) (node (lf 129205167055019) (lf 52232641372183) (lf 3490065) (lf 1876064)) (node (lf 7852171315) (lf 6376087639) (lf 3539297) (lf 7852171315)))) (node (node (node (lf 1335443) (lf 466997) (lf 827491) (lf 3408241)) (node (lf 14161191059) (lf 127007486189767) (lf 139104396091597) (lf 1597468)) (node (lf 1026919682631073954) (lf 62128917192783) (lf 1693423836420964440) (lf 14630469699)) (node (lf 15906349229) (lf 48934106505241) (lf 3424567) (lf 138554169589866))) (node (node (lf 13356032135) (lf 103366643826858) (lf 15638257891) (lf 3187075)) (node (lf 10256777027746147745798) (lf 13490512009) (lf 132507057856689) (lf 13825761358)) (node (lf 7046766631) (lf 102158438002440724053245970) (lf 139104597409980) (lf 117661569302606)) (node (lf 96218677297294) (lf 12765570287405265141786) (lf 3211591) (lf 96218677297294))) (node (node (lf 15944059559947) (lf 16980091053) (lf 1080992019110461608) (lf 11677319184)) (node (lf 14698111115) (lf 129206509461643) (lf 16443662547) (lf 16912769148)) (node (lf 32438747504683) (lf 14564368595) (lf 3260675) (lf 131955757547606)) (node (lf 7717953587) (lf 68725987057749) (lf 3490135) (lf 7717953587))) (node (node (lf 927837190347636870) (lf 1646787) (lf 129758144512170) (lf 12482723864)) (node (lf 417827) (lf 1695823) (lf 139104664576213) (lf 13087752250)) (node (lf 8633913991695816810658) (lf 12617996333166656798742) (lf 3424537) (lf 16241279072)) (node (lf 7852171285) (lf 53332690051153) (lf 3408231) (lf 7852171285)))) (node (node (node (lf 4764803079) (lf 12416614568) (lf 1876195) (lf 3506545)) (node (lf 12013756563) (lf 127007486173319) (lf 9298226494919463764140) (lf 786460)) (node (lf 6912548903) (lf 62128917192777) (lf 2072701) (lf 1876035)) (node (lf 26941189316623) (lf 6510288969) (lf 3359035) (lf 26941189316623))) (node (node (lf 11275411590) (lf 1548349) (lf 128108608413863) (lf 3441021)) (node (lf 48929945346057) (lf 15638143177) (lf 132506990739632) (lf 14631067738)) (node (lf 89464347826477860678582280) (lf 120410819158163) (lf 1056863) (lf 15369617486)) (node (lf 62125695688745) (lf 120410684874907) (lf 3342667) (lf 62125695688745))) (node (node (lf 25839664226315) (lf 1515697) (lf 59930565173323) (lf 14362001424)) (node (lf 981886983751221386) (lf 8634058123378647646346) (lf 134706483585203) (lf 113261375242286)) (node (lf 58827831894059) (lf 16443449557) (lf 3350935) (lf 14630559834)) (node (lf 7717937171) (lf 68725987057693) (lf 3490139) (lf 7717937171))) (node (node (lf 44533509398537) (lf 1745097) (lf 68727060930667) (lf 14362001432)) (node (lf 1466531) (lf 12322848423588720623630) (lf 1135041812513980596) (lf 12483035194)) (node (lf 1417261) (lf 14564384919) (lf 3195173) (lf 15705350250)) (node (lf 12685090997) (lf 12987084341976450695256) (lf 3539303) (lf 12685090997))))) (node (node (node (node (lf 1138823) (lf 3825623079) (lf 63229100089443) (lf 3457387)) (node (lf 5570207763) (lf 1026937276964864194) (lf 110016382146554406048989228) (lf 16107044888)) (node (lf 1482915) (lf 113813078204559) (lf 1990871) (lf 131953878499386)) (node (lf 7315365933) (lf 1777753) (lf 3408175) (lf 16913309820))) (node (node (lf 9597689991) (lf 1414163272303001626) (lf 57731273482279) (lf 3539315)) (node (lf 29139004497941) (lf 5436416071) (lf 62129454063665) (lf 16241279004)) (node (lf 127005338443943) (lf 114912791199944) (lf 14020102025498824769596) (lf 15705071722)) (node (lf 97318524510375) (lf 1794139) (lf 3350935) (lf 97318524510375))) (node (node (lf 80396297311661228071944203) (lf 68723570810909) (lf 1908841) (lf 3441023)) (node (lf 32437539397651) (lf 58829979639883) (lf 64329148555347) (lf 15436374118)) (node (lf 12416589993) (lf 8043744303020015894674) (lf 1056881) (lf 138552290541646)) (node (lf 132503030849705) (lf 120410617757850) (lf 3490127) (lf 132503030849705))) (node (node (lf 11745222795) (lf 811075) (lf 1630362445917274154) (lf 15704342544)) (node (lf 10478020865789331144716) (lf 7315628109) (lf 2007157) (lf 15369355310)) (node (lf 102815948431499) (lf 52232775720983) (lf 3547567) (lf 133055537627226)) (node (lf 1089973376486105250) (lf 6510338139) (lf 3473761) (lf 1089973376486105250)))) (node (node (node (lf 1204363) (lf 170428060712982) (lf 8929260084949279064226) (lf 3309933)) (node (lf 3422773267) (lf 98530627489893313900199942) (lf 132507057873069) (lf 1335324)) (node (lf 1482925) (lf 113813011087502) (lf 7852597337) (lf 13826023502)) (node (lf 15906218155) (lf 6510288983) (lf 3522863) (lf 138553901154406))) (node (node (lf 13355835527) (lf 103916399648923) (lf 1612345848116297766) (lf 3408249)) (node (lf 1677910023) (lf 7047028745) (lf 13577380161131920359472) (lf 12483584058)) (node (lf 1035923583082487970) (lf 63228026216531) (lf 139104664395965) (lf 16241942642)) (node (lf 96768768688294) (lf 12765570287955625000986) (lf 3293509) (lf 96768768688294))) (node (node (lf 11476885643) (lf 139100906021045) (lf 108807456308923179341512744) (lf 196624)) (node (lf 12550627475) (lf 129207314784459) (lf 1666395641519685682) (lf 16107462768)) (node (lf 15637881001) (lf 7852433491) (lf 3187075) (lf 15369683030)) (node (lf 1080961229026328744) (lf 68725987057755) (lf 3359063) (lf 1080961229026328744))) (node (node (lf 13892706439) (lf 1859779) (lf 130307900137643) (lf 229400)) (node (lf 10335993998) (lf 14832771277) (lf 68727329415221) (lf 133052584837166)) (node (lf 129204361715851) (lf 12617996333166656897094) (lf 3277079) (lf 15435874400)) (node (lf 4094107701) (lf 6376087631) (lf 3309923) (lf 4094107701)))) (node (node (node (lf 1597587) (lf 466985) (lf 860261) (lf 3441009)) (node (lf 10403111059) (lf 113812943986823) (lf 139104396091565) (lf 13825064988)) (node (lf 1368103) (lf 53331750412305) (lf 1693423836420964408) (lf 14631329882)) (node (lf 8707709976289488486540) (lf 5973401625) (lf 3473719) (lf 133057014022256))) (node (node (lf 7305658333200028598407) (lf 103366643826842) (lf 128108608643239) (lf 3375485)) (node (lf 14429642899) (lf 14564335817) (lf 132507057660081) (lf 14362001443)) (node (lf 3825606697) (lf 102158438020455122562727954) (lf 139104597278908) (lf 119860592590926)) (node (lf 1450033) (lf 121510733439179) (lf 3260743) (lf 1450033))) (node (node (lf 24740957921293) (lf 1135011022429913260) (lf 1049465172316979368) (lf 12482723856)) (node (lf 14698373275) (lf 129207314768011) (lf 16443662515) (lf 102266258800686)) (node (lf 58827026571307) (lf 14832804051) (lf 3285391) (lf 133055269191766)) (node (lf 63225878454323) (lf 53332555767837) (lf 3539287) (lf 63225878454323))) (node (node (lf 26939175854093) (lf 1679555) (lf 129758144315562) (lf 548888)) (node (lf 811043) (lf 52232104534087) (lf 139104664576181) (lf 113262180548666)) (node (lf 8633859947400709554314) (lf 12617996332616565440534) (lf 3490073) (lf 16912449632)) (node (lf 12416622771) (lf 53332555800657) (lf 3424615) (lf 12416622771)))) (node (node (node (lf 1543626759) (lf 1531963) (lf 1908965) (lf 3359091)) (node (lf 14161240211) (lf 7896134315035445444742) (lf 9298240007367613317292) (lf 1875996)) (node (lf 3154436103) (lf 53331750363153) (lf 68727329366077) (lf 1876163)) (node (lf 1360113478899417126) (lf 6510288921) (lf 3391803) (lf 1360113478899417126))) (node (node (lf 13423149193) (lf 33539064504349) (lf 15504007367) (lf 3473789)) (node (lf 48932092846089) (lf 14564270217) (lf 132506990543024) (lf 786467)) (node (lf 11879653543) (lf 133605361377491) (lf 25636634718) (lf 126457662455886)) (node (lf 62125695688721) (lf 120960977617098) (lf 3359055) (lf 62125695688721))) (node (node (lf 43431850270731) (lf 12617973936) (lf 59930565173291) (lf 14630469648)) (node (lf 33537051025429) (lf 5436448843) (lf 16309313747) (lf 117659421818926)) (node (lf 58827026554891) (lf 16443482325) (lf 3416479) (lf 15369715802)) (node (lf 102816485367955) (lf 139103053766869) (lf 3318163) (lf 102816485367955))) (node (node (lf 10035389073414974177288) (lf 1876169) (lf 62129722712141) (lf 14630469656)) (node (lf 1859747) (lf 12322848423588720590862) (lf 1103514964915290292) (lf 12483076154)) (node (lf 3288703019) (lf 14430134471) (lf 3309861) (lf 16107044965)) (node (lf 12416622741) (lf 12987084341976450695248) (lf 3211625) (lf 12416622741))))) (node (node (node (node (lf 1204359) (lf 3825623063) (lf 106993846205060452603936802) (lf 3506539)) (node (lf 1812127763) (lf 1630279) (lf 110016824868412175078228012) (lf 16241279000)) (node (lf 1417385) (lf 114363102478534) (lf 1892567) (lf 133053390143546)) (node (lf 11879686315) (lf 53332287348821) (lf 3440943) (lf 128658296356966))) (node (node (lf 10134560903) (lf 1414163272302936090) (lf 57731273252903) (lf 3309941)) (node (lf 14228299922) (lf 7047028807) (lf 13577380161132188991568) (lf 16912449564)) (node (lf 127004935774343) (lf 131955422773452) (lf 14020102025498287898684) (lf 16107044931)) (node (lf 97318524510351) (lf 52233044189211) (lf 3547567) (lf 97318524510351))) (node (node (lf 10403045515) (lf 12685107381) (lf 7584161895) (lf 3473791)) (node (lf 32437539397643) (lf 99740291179273090748661770) (lf 64329148424243) (lf 15704342563)) (node (lf 11879653513) (lf 8929188018558074372242) (lf 1056865) (lf 119861129461846)) (node (lf 16174686383) (lf 1810525) (lf 3162451) (lf 16174686383))) (node (node (lf 13892706443) (lf 1630403) (lf 1630361895557480490) (lf 16107044880)) (node (lf 1269911) (lf 14027432139) (lf 8389566579) (lf 126455514972206)) (node (lf 129205167038635) (lf 48934106488855) (lf 3383707) (lf 138553095848026)) (node (lf 1089970077883973778) (lf 6510338135) (lf 3490145) (lf 1089970077883973778)))) (node (node (node (lf 1335435) (lf 170427658059798) (lf 8929278099347788546210) (lf 3285391)) (node (lf 5570453523) (lf 98531217785703672605851654) (lf 139104127639757) (lf 11677319196)) (node (lf 1876141) (lf 1712209) (lf 7852597305) (lf 14362001475)) (node (lf 12685025453) (lf 53332287348761) (lf 3359031) (lf 131957099724906))) (node (node (lf 11208417415) (lf 103916399583387) (lf 1612345848116068390) (lf 3424633)) (node (lf 5838675991) (lf 14027399367) (lf 111225898279994892218925104) (lf 1597603)) (node (lf 1035920284480454790) (lf 63228026183699) (lf 139104127525053) (lf 16912449603)) (node (lf 96768768688270) (lf 12765570287955624935450) (lf 3342661) (lf 96768768688270))) (node (node (lf 13624369291) (lf 139100906021037) (lf 132506789404873) (lf 229392)) (node (lf 14698111123) (lf 129207314800843) (lf 1666395090623021106) (lf 16241279011)) (node (lf 8560118009301034123400) (lf 6241853525) (lf 3195139) (lf 126458199326806)) (node (lf 1466419) (lf 53332555816989) (lf 3408215) (lf 1466419))) (node (node (lf 113811198697607) (lf 630857) (lf 129207851638955) (lf 1335320)) (node (lf 319523) (lf 15906513101) (lf 8389566517) (lf 138550143057966)) (node (lf 129205167022219) (lf 12617996333166656897046) (lf 3293463) (lf 15704342624)) (node (lf 7852204085) (lf 6376054863) (lf 3342691) (lf 7852204085)))) (node (node (node (lf 873787397950750854) (lf 466969) (lf 893029) (lf 3457393)) (node (lf 12013723795) (lf 118210990497927) (lf 9298240007368016167116) (lf 14362001436)) (node (lf 3154452519) (lf 62127843434513) (lf 1693423836420833336) (lf 786499)) (node (lf 1433647) (lf 6510288981) (lf 3506487) (lf 138554572243056))) (node (node (lf 13745036271623) (lf 103366643761306) (lf 15638257863) (lf 3391869)) (node (lf 14429642887) (lf 15638077641) (lf 132506789224625) (lf 14362632278)) (node (lf 7046832169) (lf 120410953392339) (lf 139104060407996) (lf 13825212494)) (node (lf 26941189365777) (lf 121510733439131) (lf 3342663) (lf 26941189365777))) (node (node (lf 42333143965709) (lf 1548473) (lf 1080992018976014504) (lf 1597456)) (node (lf 120409073868947) (lf 8043708269824413548682) (lf 134706483716307) (lf 11677491246)) (node (lf 58827831877675) (lf 16443416787) (lf 3293443) (lf 138552827412566)) (node (lf 3959840787) (lf 68725987057741) (lf 3359067) (lf 3959840787))) (node (node (lf 26939175854089) (lf 1745091) (lf 129207784521898) (lf 1597464)) (node (lf 1368227) (lf 12322848423588720623686) (lf 139104664330421) (lf 117660227125306)) (node (lf 8633913990596238000266) (lf 14564384979) (lf 3375389) (lf 15436914790)) (node (lf 12685058227) (lf 106390194929471084095537232) (lf 3457383) (lf 12685058227)))) (node (node (node (lf 4764852231) (lf 33539064487979) (lf 1941733) (lf 3391859)) (node (lf 14161436819) (lf 8486430125394151096454) (lf 1974385) (lf 15435874332)) (node (lf 6912598055) (lf 62128917192721) (lf 68727329235005) (lf 15435874371)) (node (lf 1360113478899417102) (lf 14564376788) (lf 3440955) (lf 1360113478899417102))) (node (node (lf 1812062219) (lf 68723570860085) (lf 15504007335) (lf 3359103)) (node (lf 10330573028832560988180) (lf 8560262142083443769480) (lf 132506722107568) (lf 1335392)) (node (lf 12416524455) (lf 120410953375891) (lf 1056893) (lf 128656685744206)) (node (lf 11879702701) (lf 120960977617050) (lf 3408207) (lf 11879702701))) (node (node (lf 25839664226311) (lf 581699) (lf 59930564976683) (lf 786448)) (node (lf 51129237069845) (lf 6241755211) (lf 16309313715) (lf 119858445107246)) (node (lf 58827831861259) (lf 1761367) (lf 3449251) (lf 126458467762266)) (node (lf 133603213615283) (lf 139103053766861) (lf 3375457) (lf 133603213615283))) (node (node (lf 10035389090457605750796) (lf 1745101) (lf 62129722712109) (lf 786456)) (node (lf 10773348927599370633250) (lf 12322848423038629232654) (lf 9298262528114529304756) (lf 15369453626)) (node (lf 4094009387) (lf 14430134423) (lf 3326245) (lf 16108003440)) (node (lf 16443187381) (lf 12987084341976450662480) (lf 3359083) (lf 16443187381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6e32f81bd0dc1 0xc223cec2b50509 0x161a3cfc30d055e 0x111c3b647a18c62) (w 0x1e961ce86808f47 0xe7434247a7888e 0x25411a47a98ee2 0x1e963d2876c812b)) (q (w 0x18523d5c6310c5d 0x160a3d6c62f0c62 0x1ec631587af8c82 0x18bc3d9c6310bc5) (w 0x145c3dbc3ff0f6b 0x1eee22385128f73 0x14f23dec6490a79 0x18ac3dfc5670c7e))) (q (q (w 0x1f0e320862a8f83 0x1f162af862f0a2d 0x14f42ef86410c7d 0x166a3e3c3ff0c7f) (w 0xc7c33147c98c82 0x17742be47cb8f12 0x1f3613880ff0b5a 0x17da3e7c7c10a2d)) (q (w 0x1f4e21887d18ac2 0x14523ddc7c10f75 0x1f0c2c747d58c56 0x1f5e16783bc8f87) (w 0x1f66134826d08e1 0x18423edc2e70f39 0xae401a47dd8c82 0x18a430547df8602)))) (q (q (q (w 0x121e13884870b56 0x6ca2d5c5e90ad5 0x47c0ce460b82d6 0x1f860a882368c53) (w 0x135e1de84d708e1 0x1a8a3d7c7af0c21 0xc323f1c763079e 0xc7c1ff47e5850e)) (q (w 0xf941f387468fcf 0x1d241f587588fd3 0x56c0cf47e98fd2 0x3ec0f080168fd7) (w 0xac421d84548fdb 0x13bc11f85228877 0x1eb425444ef8a7e 0x14fc23d84470a32))) (q (q (w 0xa7c19082848fdf 0x7d40f147f1855e 0x6240c685328fe7 0x1fde24484b88feb) (w 0x5a3fcc48908e1 0x18d23fdc7110d6e 0x17a42f347fd8ace 0x170e30c85c28bcf)) (q (w 0x162c2e2c5e90b89 0x20062af85928fff 0x19042eb4803841a 0x1672403c5df100b) (w 0x1aec00b48098c72 0x1cc400b480b8e2a 0x1c6400b480d8da6 0x1ab400b480f8d7e))))) (q (q (q (q (w 0xcfc00b48118de6 0x1916322853c9027 0x20561ef82c90781 0x205e36f80710e69) (w 0x206640580670e69 0x1cda40dc5610b11 0x5a40ec80f00ce 0x1c4435b873300ce)) (q (w 0x1d2240fc81d07ce 0x207c410c3e907de 0x1cdc03886e0903f 0x204e40983c49047) (w 0xf9c39980710db9 0xe0418648259046 0x1b0e3618016904f 0x34c00b4829850a))) (q (q (w 0x9ac1de482b819e 0xf943ae482d84d2 0xf943b3482f8ed6 0x19042c748318eea) (w 0x145c3e1820c9067 0x20de2b18596906b 0x20e620f84210a61 0x173241dc6310ba1)) (q (w 0x20f631585cd8c82 0x14f42c486190c8d 0x163241fc1a10b13 0xf7c142458d8aca) (w 0x210e2e685de9083 0x18da422c3fd06e6 0x1c407648478c72 0x212e0df81129093)))) (q (q (q (w 0x44a426c071035d 0x9c2427c74d0d6e 0x108429948518b52 0x1b4c0894853883e) (w 0x156c2bf48558f0a 0x2641df455b81fe 0x212e0e1884a8aff 0x92412e81870465)) (q (w 0x2166125823490af 0x3b242dc63f07f9 0xf9c37b485d81aa 0x19436d485f8df6) (w 0x334405486180ce 0x6b2431c0d501a2 0x194076486582d6 0x5a434c0d110cf))) (q (q (w 0x972435c0d1019a 0x20242c8486d838e 0x21c6107822510df 0x177c439c6410b79) (w 0x21de31c85d890eb 0xa823d0c7a10b25 0x18c42e0487984ce 0x21ee16883bc8b83)) (q (w 0x5a43ec447085d 0x5a43fc6a90db2 0x1dba440c70d0d66 0x151c3b64883880a) (w 0x221e0b481ae910b 0x11523f8c7f1097d 0x222625e84bb056e 0x1dc2324c5e90c91)))))) (q (q (q (q (q (w 0x12fa445c5450a8e 0xca2446c2b50576 0xc2c18682b505ce 0x223e2b08616856b) (w 0x1d62448c38d0db9 0x224e34d877507a2 0x2256191844f057d 0x225e0c4819308e9)) (q (w 0x226620f82ef0939 0x226e13d827f0651 0x1dcc31784e70a2d 0x1db430a85030abe) (w 0x11ec29d87ef0956 0x227e3d184a6913b 0x159c3b986110a06 0x83441a858f09ce))) (q (q (w 0x6d40d88115015e 0x84429d8395113a 0xf9c39b807108f6 0x1eb428c489d87de) (w 0x19fa450c4a70f5b 0x22961f388a3872a 0x6c2453c29b0615 0x4ba454c44104b6)) (q (w 0x6d40d8813f0066 0x1afc108876d0fde 0x2274187830b1152 0x1cdc03888a50cfe) (w 0x12fa3f7c3ef07ce 0x2224222849b0642 0x1dcc31585030a32 0x20d42c784e70ace)))) (q (q (q (w 0x86c057820d021a 0x71c0d88115027e 0x84429d867f072a 0x1dbc3f787710ed6) (w 0xfbc39b80710eea 0x56c11347ef87ce 0x35437d869b0486 0x95c11a489d8186)) (q (w 0x1dcc0ec86fb114b 0x47c0e7876d0a06 0x3b4054820d0416 0x8442c7859b113a) (w 0x41c086821a913b 0x12ec190849b1153 0x1e8c3b8825b097e 0x111427387730a06))) (q (q (w 0x159c31585190a2e 0x14ec33f8395113a 0x1cdc1af87e90422 0x1dbc3ba876b07de) (w 0x22761f387ef0dc2 0x47c27184e51069 0x14ec281876d0816 0x22ae3b586bf0e32)) (q (w 0x73c0ec82350df5 0x844057820b04ae 0x18ac2b3858f0cfe 0x228c28b48ad87ce) (w 0x84429d84e7115a 0x167411148ad87ce 0x1bec2ae824302b6 0x8340e787ed0b22))))) (q (q (q (q (w 0x1a6c1ca80af1156 0xd0c3b6811f0cfe 0x84445687730a06 0x33c1f3876f0e32) (w 0xf12456c35f0fd2 0x22b2457c2c10656 0x2274036881f00ce 0x1cdc3ba87ef0dc2)) (q (w 0x1fbe1af83ef07ce 0x188244ec32b0705 0x22c62cf88ad8c62 0x6b4177818d0935) (w 0x1dc437084bf0976 0x11143d18115023e 0x18ac2c885150412 0x187430f85670aba))) (q (q (w 0x10143b5853b0996 0x1dd4273876f0eda 0xc3417382da9167 0x1cdc45bc30b116b) (w 0x1d640d883ed0066 0x5d406a886b01d2 0x96c35f87191152 0x1bec11a8233009a)) (q (w 0x95c45981cf03b2 0x1dcc283821104b6 0x22e63f787490a0a 0x1dc445dc1c70dc1) (w 0x145410487a3023e 0x159c2ae862b0b22 0x132c459861d0c3e 0x1dbc3b684050a76)))) (q (q (q (w 0x17fa45ec77509ce 0x12ec3b848bf8fba 0x230e23c847b1183 0x12ea462c6410c39) (w 0xbbc24d48c788f2 0x42c0a684bf0976 0x1cd414c830a9193 0x1c5406a886b102e)) (q (w 0x65c1f483e501aa 0x1c5414c88b49197 0x35443188170e6a 0x1340ba81971196) (w 0x22d607c83e907ca 0xf14465c2e905b1 0x205c03888cd877e 0x4fc09648cf832e))) (q (q (w 0x234e14c803491a3 0x2356133826b0705 0x184246bc11f0ebd 0x18e42c848d9918a) (w 0x73c11948db8c3e 0x68c104823b02a2 0x18d42c285910a4a 0x187430f85670aba)) (q (w 0x1ff430e48dd8a76 0x76412184cb0a4a 0xa6418647fd8a76 0x23863da840091bf) (w 0x9d413b83e31059 0x23961ed87fc91c7 0x239e08081050435 0xf9440c88e3002e))))))) (q (q (q (q (q (q (w 0x1b403388b907d2 0xf8c1ac838291d3 0xf141df82c9060a 0x23ae05a80cf067e) (w 0x95c0e781750465 0x1be446e84cb1152 0x139c20283db0ffa 0x1d7c3b28699023e)) (q (w 0x8444758761102e 0x16445c83e907ca 0x1414283807100ce 0x119246ec8e90026) (w 0xc7c0de84ab117e 0x126c25e875308f6 0x14ec16082c90602 0x18aa45fc7510e9a))) (q (q (w 0x145c474c2230f92 0xd0c3aa84e703b2 0x56c12188bf078a 0x22a40ba823710be) (w 0x1adc03882110a76 0x196c1f488250ea2 0x1a5c45c867b073a 0x1fa4067825704b6)) (q (w 0x1b43f788dd0ff6 0x12446548bf80ce 0x35411c83c5077e 0x73c0ec832b0dea) (w 0x232e38684cb0992 0x145c46ec39d0cf1 0x232c30e85670c56 0x1cf43a184e7080a)))) (q (q (q (w 0x1cd439f85070a0a 0x84429d88bf0e66 0x22e41f483e50fde 0x1bd406a88a4917f) (w 0x187426581cf03b2 0xe7428b862b0ace 0x1d0c27384050cf2 0x1cfc28385050e7a)) (q (w 0x84429d87330e6a 0x5a452c3e907ca 0xb44476c0b7016a 0xc2a477c3c501da) (w 0xf6c14c8401061e 0x33c0698691002e 0x76419588ef01aa 0x101428484cb0992))) (q (q (w 0x23c6261853b0846 0x11e418784bd0f95 0x1a7c1ed85210802 0x12f43a948f38a76) (w 0x100423c847b061e 0x14ec34b83db0a42 0x141c47888f291eb 0x12f43c748f191ea)) (q (w 0x100423c830f063e 0x1a8433283db0a42 0x12f43ca48f38a76 0x100423c847b061e) (w 0x141435283db0a42 0x178c47988f511e2 0x15742af861d0c6e 0x18ac316862f0ace))))) (q (q (q (q (w 0x1e52478c53b0a2e 0x196a479c7530a0a 0x115247ac6690a0a 0x12fc20e82b1086e) (w 0xc2c18f88f31192 0x107c24d4437861e 0x12fc25d832111ef 0x141c282878a91f3)) (q (w 0x1d3c28187548f17 0x111c450478b8f16 0x126a450c53b08f6 0x107422a888904f2) (w 0x1e4247cc8c911f2 0x23cc45087510a0a 0x10dc3c5842311f2 0x22a447884e711ea))) (q (q (w 0x22fc452825b0422 0x10de47187ef1172 0x8d2450c8b9073a 0x18b245fc1f503f6) (w 0x11ec28a8521108e 0x23e41f887a90f4e 0x1a1c273825b086e 0x1a0c28385051152)) (q (w 0x14ec47388a10cf6 0x1fbc45c88a50422 0x8d445a823287e3 0x73c0ec86f904ae) (w 0x18ac2b3861d0996 0x19f4454839d0a2e 0x1d7c3b2840509ce 0x1fa43b085070a0a)))) (q (q (q (w 0xf94108853b07e2 0x6c437743f19172 0x17c42168115023e 0x111c28c862b0ace) (w 0x96c1ce88f90f2e 0x84429d88a90d12 0x1e3420283e90e8a 0x1e4c28287990a0e)) (q (w 0x1b4475880c886f 0x1d143ab843700ce 0xfa43f783f11062 0x23ac00b43f19172) (w 0x1e9e033806d086f 0x1fbe076837f11dd 0x228615a83bb0705 0x1b82452c1c70975))) (q (q (w 0x22d608a811f0362 0x56c0e782390ded 0x163c0d1820902a2 0x1e8410448b98b06) (w 0x73c477c1a311cf 0x23ba478c23502a2 0x5d2479c1d902b6 0x8d411c88f98312)) (q (w 0x1cdc06a806711f7 0x1afc1af83ef0fd2 0x1b443588fa91fb 0x12447c48ff80ce) (w 0x1d6247cc2350472 0x354480c73707da 0x1afc47c871911fe 0x15e4319854a9207)))))) (q (q (q (q (q (w 0x574482c0ff0006 0x240c37d415582aa 0x65c02c877311e6 0x13a428b4907839e) (w 0xb0c13883991213 0xc059815d08ce 0x15542d4854f0ada 0x16cc2da854d0aa2)) (q (w 0xa9c010828d0b62 0x10b4218841504be 0x18042c985f5041a 0x159c2ae855f0c56) (w 0x14ec2c185850b0e 0x57620283e707d2 0x5440e780e90471 0x1ab43d3885e8587))) (q (q (w 0xf9437a86f90de6 0x68c161839987d2 0x16447981db02ba 0x1e9c3aa415d81e6) (w 0x1b443a187650e5a 0xf941f483e702ba 0x23fc381415d920e 0x1e441f481d90e7e)) (q (w 0x5743b787250d92 0x145a0aec1cf032e 0x139431582c3873a 0x22e427185670cf6) (w 0x1b400b80cf0686 0x1adc399840b00ce 0x14ec1f387510e9a 0x14143f4882100b2)))) (q (q (q (w 0x145c1b2820c8a9f 0x159c2af862b0b26 0x138c2c1858709ca 0x203c0ad83430346) (w 0x102c033806d0df6 0x1dbc3a487371206 0x238c2a786bf0ed6 0x57428288210fd2)) (q (w 0x108c02c853b039e 0x108c459415d832e 0x784036881c8aab 0x141441087371206) (w 0x1bec2aa87730b67 0x68c0cb876f02b6 0x157c2c381a1036a 0x1640ae82090b26))) (q (q (w 0x5c0f086f68aab 0x1b40ad854f00ce 0x1d4435b87110e66 0x153e1f383e90a0a) (w 0x1d4c2dac301097d 0xcac0de8445078a 0x1014267865b085a 0x1fa4399875501aa)) (q (w 0x13ac07f48b3836a 0xcc42e3854d0af2 0x98c20c834d026e 0x101426784cb085a) (w 0x240c3d387649207 0x7dc0f380150106 0x218c11c823701f6 0x1014465490380da))))) (q (q (q (q (w 0x1d143a1873509ce 0x157430f88b31206 0x16542b085f70b22 0x6840be815101e2) (w 0x153c1f383e907ca 0x157c2c381a30aaa 0x1640ae82090b26 0x1e9c3b0454f8846)) (q (w 0x1c9436487510e7e 0x22ce1f383e907ca 0x22cc0ad854f0731 0x164c2af85870346) (w 0x155402c815d0412 0xe6627384ca82bb 0x23322a7c6390c3d 0x1d6440780cf067e))) (q (q (w 0xfb4410806500d6 0x1c6441186e105e6 0x33c19f88ce8aab 0x205c36d806b1102) (w 0x1aa421b48b390c2 0x238c459807100da 0xfa4412881710c2 0x57421bc55507ca)) (q (w 0x132c46d820a82bb 0x57408f84369197 0x145c1b2820a82bb 0x159c2ae862b0b22) (w 0x10de29d861d0c3e 0xd8410587c30a2d 0x14ec21b84cd06d2 0x76447e86fa86c3)))) (q (q (q (w 0x139c0388361039e 0x1dcc41087490e6e 0x1dd43b685030a0e 0x1c447f436982ba) (w 0x1c4439986f7086f 0x23361f383e90d6e 0x1b1439084370e01 0x76446685070e7a)) (q (w 0xf9c3c583e9039e 0x1c843d3875e886f 0x233e283873d0d8a 0x12f247fc3e907ca) (w 0x11743a9819f036a 0x1004290831f08f2 0xefc1e283c70602 0x178c26584cd0656))) (q (q (w 0x157c2c1861d0c6e 0x18b431785670aba 0x16429d85170c56 0x1b43fd80cf0cb6) (w 0xf9c1f4873300ce 0x241e1ce867a9207 0xf9c1f488251206 0x23fc3a887570fd2)) (q (w 0xda421b83e70f16 0x139c3ab443782ba 0x1e32481c78b11ff 0x10dc481850709ce) (w 0x5741b483e70f16 0x159c30e84ca82bb 0x68a21bc1cf06d3 0x130c284490b82b6)))))))) (q (q (q (q (q (q (q (w 0x243e10b867e921b 0x148a488c5850345 0x243c0ae49138476 0x22ce38688b2922b) (w 0x23ae33c88eb0cf9 0x238c440866f0f4d 0x245c0338678922f 0x19e2475c8eb1032)) (q (w 0xfa41f288eb00da 0x14240ae8217122a 0x1d5a48bc4c30846 0x1d1439886d30f4e) (w 0x233c33d46d39062 0xf940ae8217122e 0x233e48a83e707d2 0x1e9a369c4e70da5))) (q (q (w 0x1b443a187650e5a 0x233c10b867b0a0a 0xf9c1f483e502ba 0x152c001415d922a) (w 0x7643c547a78a9a 0x68c11188cf823e 0xabc43c491582b6 0x1400680b8922f)) (q (w 0xe743e2863a9233 0x14ec4818525042e 0x61c0ba463b8eae 0x90c12e86f7046e) (w 0x9723e2c6b70476 0x5e40ba8249030e 0x24761ce84009237 0xc2c2ef891f861e)))) (q (q (q (w 0x2e42c780310ace 0x8e40e78097041e 0x2486054867b0a76 0x88c491c8090be5) (w 0x249620281d9085a 0x11ec3a9891f0979 0x177c31a852708f2 0x85c106491f8a76)) (q (w 0x24a60da819c924f 0x159c2af891f0b0e 0x56c493858f0b26 0x47c48d892110be) (w 0xfc40cb87c50c76 0x1a5c3ab83db0ea2 0x246405487490cf6 0x57407688210e66))) (q (q (w 0x50c09747c58d6e 0x71c25d81b1005e 0x1adc23c847b0ea6 0x6cc0df81769243) (w 0x249c08a892b8362 0x149c31a85670b1e 0x90c31d84231242 0x19ec3a8853b10be)) (q (w 0x1d243ab869707b6 0x57407689190152 0x24b63e286dd0d6e 0x10142b385ff08c5) (w 0xc7c25587550c22 0x8dc3a981df02a2 0x9640e3884b046a 0x1adc3a6853b036a))))) (q (q (q (q (w 0xb042ff8464925f 0x26431a83c50ace 0x8ec00b89318a4e 0x6bc12e802f02a2) (w 0x108c490892f0362 0x82a490c6b70a76 0x73c497c5670b1e 0x8ec28b82350c56)) (q (w 0x240c31d8217073a 0x1f1436e892d1242 0x3b405489190cb6 0x19ec3a883f10a76) (w 0x1fa434b83db11c6 0x1f163a4875702ba 0x157448f85851251 0x89c2cd859d0ace))) (q (q (w 0x184a48fc15b023e 0xc7c2558527108e 0x6d40e3875308f6 0x6240bb49218a76) (w 0x2484494c1af04ba 0x18ec32d891f0dba 0x1adc33d83db0ea2 0x90c06a80d30186)) (q (w 0x12fa31dc6970eae 0x18ec42f491f838e 0xfc43a487c501aa 0x3b231dc15d0fd2) (w 0x248602687c59232 0x50c40788c31261 0x91c0768113005e 0x624490817701aa)))) (q (q (q (w 0x6c40d7825d02a2 0x1dac35f87e90a76 0x11043d148c38ede 0xb0423281510366) (w 0x12a418783090616 0x15742ff86130956 0x149c31a86370ace 0x6d40e3877108f6)) (q (w 0x1cdc3b7853b1186 0xd1c1df44419042 0xc2c164889b07c6 0x77c4078031061a) (w 0x8d4076892103ba 0x71c42580d5046e 0x8ec121825d0df6 0x1afc34d87750ed6))) (q (q (w 0xc418548c391c6 0xd1c407889b125b 0x3b41df81dd03be 0x5dc06a8247046a) (w 0x148a490c6bf1242 0x1574101863709ca 0x29c4388613039e 0xc3c44d86fb0956)) (q (w 0x2bc06180d504b2 0xbc01980ed0616 0x1cdc3f4853b000e 0x212c0da867f1042) (w 0x71c3b8876b0d7e 0x3b2053c11507ce 0x1f122bfc0cf0afe 0x6fc490461381a6)))))) (q (q (q (q (q (w 0x6c40d981c71096 0x203c3b580ed005e 0x1f162bf86bf0c26 0x248423d80a70365) (w 0x71c42581bf0ee2 0x15fc407876f0ed6 0x1cdc3098441078e 0xf9c35f87e91042)) (q (w 0xf1c3e280d51252 0x1dd41f888c30882 0x1cdc47186bf0c26 0x1fa4410863b07ce) (w 0x28c3d340a782ba 0x16c07f80e50af2 0x68c0db81b900ea 0x85c1b04075833a))) (q (q (w 0x140c3b981d909ce 0x110627384cc81cb 0x8da072c3e701c9 0x200a3e2c0d504b2) (w 0x47c0ce8587042e 0x56c401c0e50eda 0x6d405787c50df6 0xf9c05788028f8b)) (q (w 0x1f1433f480382b6 0x68a3e2c7e907ce 0x15c42c380c100ee 0x163c2c985670abe) (w 0x2bc10b8395041a 0x394401876d116a 0x1462072c3e702b6 0x11143e1c20d0f86)))) (q (q (q (w 0x53c10b8395116a 0x140c01780270eda 0x25c08981e7101e 0x8e4124824701da) (w 0x2bc07286fb01aa 0x246c3e2825d0cbe 0x19fc30980a70dc2 0x1afc3b587750ede)) (q (w 0xfc429d863b07ce 0xc22013c7e902ba 0x5da053c30d122e 0x18e42c240e5830e) (w 0x4ea3e2c59d0c77 0xf8a09dc44b0072 0x47c36e480386aa 0x3e40d948c38f16))) (q (q (w 0x2486495891781ee 0x5dc072818904b9 0x71c15a40e587e2 0xeec1c180e5035e) (w 0x33c00b8299061a 0x1fbc07380d301aa 0x238c013815d122e 0x4b607b812c81cb)) (q (w 0x1ab420284e711c9 0x1b2436286d10d1a 0xad6406880f002e 0x4b446982b90079) (w 0x72c12a825c825b 0x4b212ac1070212 0xa641858255016e 0x34c06a80cf056a))))) (q (q (q (q (w 0x9c282850707e2 0x3960ae80e511c6 0x3e407d82390569 0x1fbc05b80b5001e) (w 0x1414283815d01da 0xc3215cc8e3004e 0xad405b82991142 0x34c06a80cf01ca)) (q (w 0x1414283815d0572 0x1d0a072c8e3004e 0x1dd215ac77307d2 0xefa15cc74507d2) (w 0x6cc36d43f181aa 0xf1408a811f00a2 0x2d41bf820d1102 0x3b42c780a9016e))) (q (q (w 0x1bd431580d50ace 0x85c1ce87fd0a2e 0x1a5433c840507b6 0x14ec1f4873f0e7a) (w 0xf123fec4e70a0e 0xdfc40788a180a2 0x8e407680b7016a 0x73c0ec86fb01aa)) (q (w 0x1ff433f8217117a 0x57407282b50572 0x39601385050a0e 0x24041f283e90e69) (w 0xc2c14c88628ffb 0x100411d830f046a 0x1be434c83db0a4a 0x178c26581cf03b2)))) (q (q (q (w 0x15742af861d0c6e 0x18ac316862f0ace 0x19f410b839d0a2e 0xf943b284e70a76) (w 0x1d7c3b284050a0a 0x141428383e50ec2 0x2396121869a917b 0x239429283a70449)) (q (w 0x159c2af86350b3e 0x764265861d0c42 0x22f444943a78a76 0x9c07288310ffa) (w 0x243c465490182ba 0x14143b980ed0152 0xc2c19082da9253 0x21ac0688299061a))) (q (q (w 0x148423d87711252 0x18742b386351202 0x1afc38c853b0996 0x101427383a70df6) (w 0x1d64283876d0ede 0x1ff445e85050ee6 0x57401380e51062 0x34414c88b69203)) (q (w 0x14440748b790d6 0xe0405b80b5061a 0x73c45b80ed0472 0x139c1d386fb1202) (w 0x1db43b98759080a 0x22f438c86bf0ede 0x57407288310ffa 0x9e01385050a0e))))))) (q (q (q (q (q (q (w 0x145a072c23b0fc1 0xa120aec385121e 0xc1c24e83a78646 0xf041be833705e2) (w 0x76411447e1878a 0x22f608f81a2916f 0x149a2b2c5650b45 0xf6c121847108f2)) (q (w 0x1d343ab8697081a 0x14ec18682990536 0x139c29245a387ce 0x1a541ed82431203) (w 0x33c00b85a30572 0xfa4013853b11c6 0x90c34c45a38986 0x139c23c85231253))) (q (q (w 0x1c54283840d08e2 0x168c3f4882f1062 0x130c1f280270a76 0xf6c12185248b47) (w 0x139c34c892b8a76 0x159c31a83e51062 0x139c49549318b36 0xb3c15c86951267)) (q (w 0x9c02685a31262 0x159c31a80f907d2 0x1fbc34b45a38b36 0x1fbc3ab49318d2a) (w 0x238c49889330e8a 0x19f2499c3e707d2 0x82c4998935842e 0xf942d180ed0152)))) (q (q (q (w 0x159c31a81d901f2 0x16742ae85910b36 0x205c45e875e8b47 0x1ac475493380b2) (w 0xb3c36d821711d7 0x1b4c266832b078a 0xf9c1f483e5004e 0xf9447586da8da7)) (q (w 0x1b440948eb87d2 0x139c1614813859e 0x1b4c40982b911d6 0x76407c80270a76) (w 0x18842cd85670c56 0x238c024859f0abe 0x16142d185071266 0xfa40a8859d0aba))) (q (q (w 0x1b436d46d387ca 0x1b4c067801700d6 0x24cc471804901f2 0x15742c285a30a0e) (w 0xf941f481510b3a 0x103416784708da7 0x5c43bb873d031a 0x1b4c0cb81a3023e)) (q (w 0x9c283893311c6 0x54407c83e907ca 0x15742c2821d0986 0x168c02480590b3a) (w 0x23ae20184708da7 0x5c4481818d0996 0x65c0d1811f059e 0x9c3f488250e66))))) (q (q (q (q (w 0x54407c83e707d2 0x15742c281d9043a 0x167c2af86210b3a 0x168e2d1804900b2) (w 0x168a161c2170585 0x90c34a45a38da6 0x9c02488130572 0x1b4e47180f907d2)) (q (w 0x22861bf88a1002d 0x1b4c07680b7016a 0x20c2369c0f911c6 0x1b4e1f286d31252) (w 0x1b4c3ab82430d2d 0x168c45b82230186 0x168e0a883e703b2 0x11c4183843d0819))) (q (q (w 0xd541f182f105da 0xb3c06a83c50782 0x1d3438887330dee 0xf9c1f480270fd2) (w 0x1bd40b580728da7 0x3405a80ed1026 0x1b4c1f48027000e 0x238c07c84c30b46)) (q (w 0x24de16186789253 0x68c2c185670c56 0x1ac27386db023e 0x204c00b82b90e7a) (w 0x14ec07680590092 0x141c0a883e9004e 0x3e426185a30da6 0x228249cc92911c6)))) (q (q (q (w 0x1b4c4948939016e 0x238c07c84c30b46 0xb3c03688de9143 0x13406786f5002e) (w 0x9c47188a101aa 0x130c2d186d307d2 0x238416148a181f2 0xc3c33e88e1873a)) (q (w 0xa6434c830b07b6 0x139c29d886300da 0x2a4076492987ca 0x163c499820d1273) (w 0xb0c31585670b06 0x47c494867d042e 0x1be4273816b0dbe 0x228441887fd0ebe))) (q (q (w 0x14ec2d186d30a0e 0x3e41f483e5004e 0x237a2d1c4c302a2 0x5c400b88a180e2) (w 0x1f8406a804d019e 0x10341678471031a 0x6c40e388989253 0xc24036881e9133)) (q (w 0xbc424e82850646 0xce426e8471031a 0x238c1e283c10686 0x10aa49dc027059e) (w 0x149c286847911d6 0x18d42f984011256 0x16742b3855d0bbe 0x89c143830f0b36)))))) (q (q (q (q (q (w 0xf6c121830d0612 0x217c3fd869700da 0x30c06a804d019e 0x1ccc3aa82cf1276) (w 0x9c29d874d0eae 0x168c3c5815107d2 0x1e0c49448eb87ce 0x238c47585050e86)) (q (w 0x108c07c83e9004e 0x23ae1f385a30f16 0x24a63f485050ec9 0x168e1f285a311d6) (w 0x1b44167840d08ed 0x10c2475c7430f06 0x17c436e892b823e 0xa1c01985670366))) (q (q (w 0x1b4293830d0c6a 0x217c34b87fb0486 0x35406780d3078e 0x137423c83c5077a) (w 0xb3c23b84750806 0x23ac28287570e66 0x1e2c211892911c6 0xfa41f280270a76)) (q (w 0x1482475c5a307ce 0x159c1e08635078e 0x132c40f861d019e 0x240c18681d900da) (w 0x103423c8423087a 0xb3c23b84750806 0x1adc3ab87330da6 0xfa4013853b0e9a)))) (q (q (q (w 0x23ac26185a307ce 0x106c20646d391c6 0x18b449b490381fa 0xfa429d86370aba) (w 0x14841ed8694927b 0x11cc23c853b127a 0xb3c15c83e909ce 0x1b4c283890308ee)) (q (w 0x9c2d184c311c6 0x1f2431a42b991d6 0xf6c29046d3844a 0x18b42ae86990c6e) (w 0x139c23c867d0586 0x1aec283840d08e6 0x1fa441788310e2a 0x168c47584c30572))) (q (q (w 0xae6013853b07ca 0x239a2d1c5610b29 0x23c437d47c9839e 0x11e411d824308e6) (w 0x9c29d85210a4a 0x1dd427387191206 0x1db408f85050ee6 0x1bea418c2b90a0e)) (q (w 0x23ae0e781d90472 0x163c0d1820902a2 0x20c431a85670b06 0x243c08f88930d36) (w 0xbcc07680591046 0x1dcc283876d0ffa 0x20c615c87e90a0a 0x23b440e82d30619))))) (q (q (q (q (w 0x1c641c080b7016a 0x11da478c2f30d7e 0x149249ec04d009e 0x224c34d82430da6) (w 0x14ec43586fb03b2 0x30c3ba86bf0e32 0xcac44983b08da7 0x175c316815d0706)) (q (w 0x18d431b85670aba 0xa6406187590a76 0x139c47888310da6 0xae428287730eea) (w 0x9c3fe82c10fd2 0x57444e83b08baf 0x159c2ae862b0bb2 0xec629d858f0b22))) (q (q (w 0x1142c286390ad1 0xc02d80530346 0x152c1d8820903b6 0x85c07f85790a9a) (w 0x19fc32f811f0262 0x5440b586e1025a 0x11e40c2824508e6 0x1a6c06d85210a4a)) (q (w 0xc2c16085d71126 0x1c5c35e853b061a 0x30c3b687590ed2 0x1b4c14c8019000e) (w 0x1c642838903127a 0x139c01388f11062 0xae428287730eea 0x1b4c03687e90ffa)))) (q (q (q (w 0x1dcc27388f11062 0x9c3f487fd0a0a 0x822022c2b90eea 0x243c29d8515084a) (w 0x1cdc41085070eda 0xf1c19583bd059e 0x188429284cd0996 0x157c31586350b22)) (q (w 0x16742cf85670aba 0x14ec0ec82250b36 0x11415c8775004e 0x166c0a88226848b) (w 0x18ac37085670366 0xe5441a8517023e 0x243c33f853b015e 0xb3c036830d0066))) (q (q (w 0x20843a4876d0e6e 0x9143b985050a06 0x91602282b9004e 0xec60c6889902e1) (w 0x11c22b4c2cf0619 0x22ea1d8c4770762 0xca421888b5023e 0x89c2ce855d0be6)) (q (w 0xb3c18682870612 0x208439b8027008a 0x1f4c31e45d78572 0x11e43708527023e) (w 0x175c0a884750366 0x13741de83c705da 0x1db41d88403081a 0xa1c01982950536))))))))) (q (q (q (q (q (q (q (q (w 0x1cdc167830d0612 0x1c64013853b1042 0x1143ba876b0d7e 0x1dca1d8c2b90df6) (w 0xec22ebc50509ce 0x175c410873700da 0x1a6c4078243048a 0x35406780d30df6)) (q (w 0x30c02282b90eea 0x11c40c687e0848b 0x141448182cf08ee 0xbc41f143b18a0e) (w 0xf0423883370bb3 0x141c2828903078a 0x9c38c8045048a 0x9ec1f1463d8572))) (q (q (w 0x5741c1802d053e 0x148431b855d0c5a 0x141c29d83c7076a 0x1afc47687750bae) (w 0x1c643b582450762 0x9c31e82cd0572 0x23ac3b9415d808a 0x236c266429f8a0a)) (q (w 0x1b8408f829f0412 0xcac19f880f00d6 0x11e4236815d077e 0x141c3b687750bae) (w 0x91448785050ee6 0x18f415c8027008a 0x1dc40d384ba82bb 0x68c22287a30dc2)))) (q (q (q (w 0x157c31585870a2a 0x14ec2c785930ace 0x2302369c15100b2 0x145422287a304b2) (w 0x68c2c185670c56 0x1bec0b582350dc2 0x1b4c10481cf03b2 0x1dd42eb80590a76)) (q (w 0x544122890f0ee6 0x240c013815d08e6 0x141c15c87190a0a 0x12f415b83248fc3) (w 0x10a426548318976 0x159c2de861d05f2 0xc5c3d185150c56 0x1bec0ec88310ee2))) (q (q (w 0x1b840b581a70cbe 0x57423987e1023e 0x243c31e82c1059a 0x1dd42eb80590a76) (w 0x141448187730eda 0x9141d887370a0e 0x9c38c876b008a 0x12c23b415d8572)) (q (w 0x240c0ae863d8092 0x1c6401385070a0a 0x10f4183415d8572 0xf8c17882ed08e2) (w 0xb3c1e2833b0782 0x1b440f8045004e 0x91415c88210e6e 0x176423847e182ba))))) (q (q (q (q (w 0xd0c19d87e11206 0xb3c40f83c50782 0x574410873700da 0x11415c8719004e) (w 0x24ec39b415d848a 0xdfc04c8821068e 0xae43b5871901da 0xf141e0835502ba)) (q (w 0xd1a2ecc045048a 0xdfc04c847709ba 0xf141e083550bb2 0x11415c8719004e) (w 0x1766122815d01da 0xb3c47688210e6d 0x57407685d905aa 0x1c6435f8045048a))) (q (q (w 0x1cca013c0270572 0xb3c022c73707ce 0x6820aec8210fd2 0xc7c08f84af0f5e) (w 0x1ac32c86db037a 0x91602c83e90a76 0x15842f288dd0801 0xc7c25382b98c2e)) (q (w 0xcfc1df83c70cb2 0x1d0422382451102 0x14ec23984790912 0x91628383e90e7a) (w 0xae61f4853b0571 0x12be20087b50a31 0xc7c33c839d042e 0x19644188741088e)))) (q (q (q (w 0x1cc1f4853b034e 0x220419f83bf078e 0x176628383e90e7a 0x179618f81bd0959) (w 0x139416147e18a76 0x96433c88998a66 0x1d042238518913b 0x19e4418839d042e)) (q (w 0x160c2b3862b113a 0x1ac36d811f0346 0x9140a8846d0bb2 0x1cf447680ed00b2) (w 0x9c29d83e90d66 0xb5428382691206 0x57428282cf059a 0x76442c86fa848b))) (q (q (w 0x122423945d9839e 0x1e6c0a88771113b 0x157c2c381a10346 0x1b8408f82090b26) (w 0xc5c44f48b5804e 0x14ec23c84890ee2 0x14cc11d8222913f 0x1b4c0b584e50df6)) (q (w 0x167444f847302a2 0x16442b3855d0c22 0x240c01382090b1e 0x57428382690a0a) (w 0x95c0a781128da7 0x14cc15882b304a2 0x14541c284e50706 0x1394265414f8a32)))))) (q (q (q (q (q (w 0xbe411d84290a66 0x166c2de861d0446 0x1e8c0a7862b0ace 0x1bec4188771062e) (w 0x11b40b581a702c6 0xb04013853b02a2 0x4543b586bf056a 0x1db402c88b50da6)) (q (w 0x141c13485051206 0x53e0ae87370cbe 0x82c28c80bb0101 0x158c2c7862f0ad6) (w 0xc5c3d185670abe 0x1dc430886150c36 0x6b4244889f036a 0x1b4c08a814f08e6))) (q (q (w 0xcfc1df83dd050a 0x176445a806b101e 0x240c013853b0cfe 0x1dac28282b5059a) (w 0x164283876d0e6e 0x1afc476890f01da 0x574167826905aa 0x22d20a7c2450cbe)) (q (w 0x1c448782458bb2 0x1dcc47880ed00b2 0x141448180270eda 0x1ff40ae850704d2) (w 0x216437c4257829e 0x1d8a159c1cf03b2 0x111c0da82f9897e 0x161c28c81a1088a)))) (q (q (q (w 0x164c2b3855f0c56 0x47c15982090b1e 0x85c02c8301102e 0x23b433e80ed073a) (w 0xf9449486bb0ebe 0x1ff417982d304ae 0x9a4013853b029e 0x22d20a7c15d0a0e)) (q (w 0x240c02c806b121e 0x203c13485070eda 0x1bec0ec804f019e 0x14143b9814f01aa) (w 0x1394298425782ba 0x18ac44f85170567 0x141c013853b0c22 0x4540a881b28853))) (q (q (w 0x163c2cd82090452 0x16f601981b08ad7 0xe1429b838304b2 0x159c3088429113e) (w 0x197c45a84298ad6 0x1db40618903004e 0xee41dd88ed0a0e 0x33c40782cf0e6e)) (q (w 0x35437d81d9009e 0x243c2828773029e 0x57413486bf04ae 0x18c21486e08c2b) (w 0x95c48786150cbe 0x1cdc37d880f03b2 0xeec1dc80d5019e 0x30c2838027059e))))) (q (q (q (q (w 0x1afc47685050ee6 0x9a40ae814f009e 0x14dc1ae83e084af 0x212c23682030853) (w 0x6c40d9825904b6 0x5442ce88b68c2b 0x70c2c881af0aba 0x185408a812f0412)) (q (w 0x1afc0618507004e 0x57428287730ed6 0x1c07487fd0596 0x13c06d80910136) (w 0x2460a7821d04ae 0x15e40cc813b01fd 0x17c001854b0a9a 0x8f445a813b80b6))) (q (q (w 0x1674114822502fe 0x47c10485910aba 0x197c04180910dc2 0x240c34d80db0cfe) (w 0x13c06182690a0a 0x1da438b86bd029e 0x95c0ae85070eda 0x6ba048c581043a)) (q (w 0x52c46940db82d6 0x97406d812d11a2 0x52e14c830b0a0e 0x5fe09e814711a5) (w 0x1dc423c87a30951 0x4b40b581c708e6 0x240c29d81b502fe 0x13c47685070a0a)))) (q (q (q (w 0x1afc43582990616 0x1ff40ae8269029e 0x92c0a5419984ae 0x23b401381990297) (w 0x95c3fe815d009e 0x1afc435861101d2 0x2420ccc269029e 0x1dcc0cc86fb03b2)) (q (w 0x1b82048c15d0a0a 0x7642b58209023e 0x182c37041998b1e 0x8ca2a5c115023e) (w 0x186e01386158496 0x11b411784290a65 0x152c10481cf0c36 0x159c2c781990df6))) (q (q (w 0x30c01380e90122 0x14143b985070eda 0x1ff4165815d029e 0x1aea048c90f04ae) (w 0x14d212bc6b3059e 0xb0c11284e50476 0x159c2ae862b0b3a 0x10a629d858f0b22)) (q (w 0xd415e81470079 0x11b429b414786f2 0x1b6c0d881b304b2 0x10a41048115023e) (w 0x35437a81d90cf2 0x1ff415a873d0772 0x5742828507004e 0x3a404883e90186))))))) (q (q (q (q (q (q (w 0xc7c2564379829e 0x71c32e8763088e 0x7642b585670c22 0x6cc0da816b0df2) (w 0x45408f86df0362 0x12b22a5c3e50a76 0x1d8c223831f0f5a 0xf9429d81b5038e)) (q (w 0x18be43782088c37 0x1be40a881d9116e 0xf9430d80db035e 0xc7c22282f88c37) (w 0x18ac2008519061e 0x10a42b383c70bbe 0x14ec0ec82090b1e 0x218a17cc39d07ca))) (q (q (w 0x30c17c86f90296 0x52e1f2865d0cfa 0xa640bf812d0615 0x90409d417f8a0e) (w 0x89411481a109d6 0x18ac2ce85870586 0x159c2ae855f0b02 0x8242c785910b26)) (q (w 0x202c37c808303b2 0x52c0da817f10c6 0x19741ce861b0dbe 0x1ae429d86990cfa) (w 0x1d7c2a5875b0e26 0x30c07483e50a0e 0x52e24485308277 0xde4167813b1251)))) (q (q (q (w 0xfa412b88ed004e 0x574027809107ca 0x19e209dc14f04d2 0x4ec49a82cf042e) (w 0x24604883e507d2 0x30c06a88b70ce5 0x1fbc03388128277 0x159c2cd813b029f)) (q (w 0x111c18f84a70c22 0x54423c84890d0a 0x1934481847708e2 0x1a0433786770cf2) (w 0x141c29d82170d0e 0x9c48783e90a0a 0x85c33d413b8122 0x4ec48783e702bb))) (q (q (w 0x5fe0ec84ce8277 0x4ec48783e51269 0x3f4136840c8277 0xc24148832884af) (w 0x1c41224379861a 0x1dcc1bc805901d2 0x12243fe813b0eda 0x141412b8471091e)) (q (w 0x24441787e90a0e 0x1ec428c4245804e 0x19f41bc839d1266 0xf943af8763088e) (w 0x544244848f048a 0xbcc12b847708e2 0x20bc3fe85070a0a 0x244013853b0fd2))))) (q (q (q (q (w 0x3e423b42458276 0x141c282814f1206 0x133a0a7c3c504d6 0x95e0ec84ab11b2) (w 0x196c3aa8753037a 0x1e6c12b454b8a76 0x152c1f387730ee2 0x217c21e8307061e)) (q (w 0x100c48184790912 0x14ec23b84750472 0xf14195826b004e 0x133a12bc2450122) (w 0x16142ae861f0bb2 0x1dcc3b8879b033e 0x1434264454b804e 0x184430f84010fc2))) (q (q (w 0x16142b3855d0bbe 0x1d4c0de819f0b06 0x152c1f3865b0eaa 0x10f4183830f0646) (w 0x100c20d8903050a 0xcac13588150a76 0xf041ee83c7078a 0x152e12280270122)) (q (w 0x1244297823502e1 0x95c0a8854b08e2 0x207c0098343013e 0xf141e0814f104a) (w 0x3a4033806d00e2 0x914048802700b2 0x123c194425785e6 0xc2415784710912)))) (q (q (q (w 0xf74420454b861a 0x142426e83bd0b03 0x99c2a5841b087a 0x13761868309055e) (w 0x33c1ee83df1051 0x53c14c83bd01a6 0x99c15784dd06fa 0x9c12b830d0612)) (q (w 0xf120a7c2450122 0x95e1be82971056 0x111c18f82b9094d 0x1cdc39e87410cb2) (w 0x1f740cc42978a76 0x1db432f86fb113e 0x35414b82b987d2 0xad409d83c50186))) (q (q (w 0x122423c83c7029e 0x141c481802708e2 0x137604882450a0a 0x152e1db837f01d9) (w 0x166e38c83e90e19 0x166c122854b09b9 0xae401344dd829e 0x240c23882b50276)) (q (w 0x1414283814f0b36 0x13741e080d50186 0x129a15cc2450122 0x159c14b861107e6) (w 0x1bd422381d90ad6 0xae439b873d0e82 0x30c06980d502e2 0x124424484dd0782)))))) (q (q (q (q (q (w 0x11dc23880f908f2 0x141c28282b51206 0x4ec04880270a76 0x4ee0a7859b048a) (w 0x79a022c8210089 0xafc11a84530212 0x1ac012832702e2 0xcdc2978017050a)) (q (w 0x123c1be8377067e 0x12420f84910912 0x11c41e283c101f2 0x4ec48180e908ee) (w 0x166c02285070a0a 0x9140488027029e 0x35c19f83c4804b 0x1fec1f3880e8123))) (q (q (w 0x1fd209dc3810062 0x14ca0a7c10d09fa 0x92c01342458932 0x47c4794297846e) (w 0xafe0fc85348573 0xaca193c63b0c3d 0xcde26482b388f2 0x79a1bbc14f02e9)) (q (w 0x23e411b83f3849a 0x1376272853488a7 0x1004161856b878e 0x186e1ce85df0c56) (w 0xdda35cc0d7077d 0x1b4e1df823707ba 0xdf4148858110f5 0x1c4e00882d1061a)))) (q (q (q (w 0xef413382910b01 0x186430247ad861a 0x119c3eec5a10f63 0x1bec409c15b116e) (w 0x804298481f8ee6 0x6440d748298a6e 0x63c0d7482b831a 0x20ac29b88418312)) (q (w 0x21be09e81ae9097 0x6cc09e802f025d 0x1b0c3d6487b835e 0xdf413380d3019e) (w 0x1eb614c838101da 0x1aee35f83e50d75 0x9642f886410c35 0xbe629d82f90862))) (q (q (w 0x45408f89210dbd 0x9c33e865d05f2 0x1d8420286f90186 0x227e1f28929004a) (w 0x45408f81b30dbd 0x13433e865d05f2 0x24d437c8405113e 0xf943b089290ebe)) (q (w 0xa1c2838025004e 0x3b435d886b0186 0x6ca17cc2670702 0x17da44fc921009a) (w 0x168e21882090b46 0x47c45ac89f0dc1 0x7642d188bb822a 0x1dcc37d8405121e))))) (q (q (q (q (w 0x21ac17c876f0eda 0xc2418787ad0d76 0x141c01280270532 0x3b414382670a0a) (w 0x95c14242f98702 0x99c35f876b04af 0x1acc39d82569183 0xf741ef88c107d2)) (q (w 0x9c17c87fd077a 0x13f212bc37d04ce 0x14dc29882f98402 0xee413f86b385d6) (w 0x9c3fe82d90e76 0x23060278505004a 0xb6c13f82e90d65 0x14140128027105e))) (q (q (w 0x10c449188b68d67 0x1ab4202811f02b6 0x1b1436889170d52 0xa6443180170d92) (w 0x941f283e91182 0x30c14385050a0e 0x95c02786b3019e 0x20be1c080ed04ce)) (q (w 0x1014019881f1169 0x1dbc3b68773101e 0x1acc067882f01aa 0x30c12b82c1009e) (w 0x94133838101da 0x14d212bc5050a0e 0x145c08984e504a2 0x227c425862b0246)))) (q (q (q (w 0x6641c286e10ace 0x10144878383103e 0x1dcc37d880f11da 0x14ec35f876f0eda) (w 0x95c2828507004a 0x20e406780d50186 0x7641124199804e 0x158436a85a1105f)) (q (w 0x5dc25a8605035e 0x11e40c9849908c2 0xd6c29a85310476 0x2405b83830fb6) (w 0x20e406a80c3004a 0x230418582c9004e 0xee41dd819907d2 0x95c160804f0d66))) (q (q (w 0x5c48b887e916b 0x13c35980cf116a 0x2240aa8074916b 0x145c106820909d6) (w 0x15dc31585850b22 0x4b42b3855d0262 0x11842ff86010caa 0x14c410b823b08f2)) (q (w 0x1f6c1ad86730a6a 0x23b400c8383070a 0x1aac37e86f1002e 0x47c40986ad0d22) (w 0x141c29d88b5032e 0x20e406780d50186 0xfa4460830b004e 0x1acc1dc83bb0332)))))))) (q (q (q (q (w 0x1d612b82c1009e 0x12d408f81af0dd1 0x64c24c820902ee 0x14d429882170852) (w 0xe0c3ed835b0d06 0x10a638188ed03b2 0x30c01280750d92 0xb24013883901aa)) (q (w 0x6641f488c10616 0x13c35983b90776 0x22d203ac2570582 0x1d43c387011026) (w 0x30c1608507004a 0x1d602786b301aa 0x1b9c302815b08c9 0x12d42d081af0ac2))) (q (q (w 0x64c24c822502ee 0x14d4298823b08f2 0x7641c187db06b6 0x1014362870111da) (w 0x3540618507004a 0xc2c16480271072 0xeec0cc83e91182 0xb0402786b30772)) (q (w 0x1e1a03ac07504ae 0x9403a86c90852 0x20e406a80c30a0e 0x230418582c9004e) (w 0xee41dd819907d2 0x95c160804f0d66 0x11943ee822680eb 0x12d40d786ed02b6)))) (q (q (q (w 0x11e40c9849902ee 0xd6c29a85310476 0x1c1c47683830fb6 0x141401287910da2) (w 0x9c41c80d50186 0xfa4460830b0592 0x1acc1dc83bb0332 0x1d412b82c1009e)) (q (w 0x11841e382b280eb 0x18ac30084010586 0x16442b3855d0bbe 0x47c187820d0b1e) (w 0x1b7c1858405073a 0x24a43af89350cfa 0x9c29d87fd0ec2 0xf9412b8507004a))) (w 0x333 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(18,1925215),(19,2064479),(34,14362984543),(58,7933014289082494337119),(72,986406529451647123),(74,846779546229465235),(83,8486466158039661658246),(109,1058448728581857422),(114,102814672461867),(150,4665486586230788721655668758659207),(157,896299348773650527),(163,65592158611273731412181127),(165,1139544862318485724),(167,9335142497765410840747),(170,17780452848007417922643620327522975750),(174,14362001465),(191,1666395090623021115),(204,539806843311336588304859086870),(290,626471413208890034530020720812),(298,1135039609732268201),(299,118210855813215),(331,102815746965599),(335,968367388708569139),(346,133054732320863),(348,34760565381055563587510286),(351,1139531664621740211),(353,1693423836420907033),(380,1103514964915290301),(403,3039535),(411,111834973357709642949214290),(432,4280162591290404831282),(436,1860050425496748082),(443,5132048863433459858923914018439306),(444,8855405543113614770318),(460,1666400589322141746),(467,72846193301957053192437954),(472,623992812604435722154515382426),(504,120960977617083),(505,76473487166040116647182482),(539,1860085060180271202),(541,1049464070858932391),(544,1666400589322010674),(553,42041744289234510272683084741239521423),(579,2515288693821595292415957181939756),(599,38689463587335212473385016),(619,74055672631994579234283722),(622,139102986403957),(631,1711436585125765173),(677,995415928602255502),(679,3416435),(682,1053920934329311278),(685,15089887040847405711394),(690,3547451),(692,1058466322848465038),(693,139100838338653),(703,120960977100942),(704,9335079443522806939842),(708,20335034462),(710,3547439),(717,13826023519),(721,3800470670434315419686),(725,3514641),(729,73450877460084015860809823),(730,8892375592454631850127),(734,896313094615187591),(736,3432783),(737,3481935),(738,3514703),(742,3383639),(747,118205889552480),(748,1139495375838380083),(754,111225898279992692725637137),(755,3514721),(773,1058448728514674830),(777,120410885701771),(778,139100771729578),(781,124528694319555207227899929),(788,1360143715536330794),(791,173176839880742),(797,3399983),(798,129207784038539),(799,23690477662),(802,28186771550),(804,3498367),(860,990912328639144083),(861,14631067743),(865,1031430977094762630),(873,2821373699829847104216535520747397119611191434),(905,76472970792329436642525323),(965,7651246166),(973,95665095704625),(974,8412692695292954902722),(975,113813011112078),(976,2548015),(977,126451421356128),(978,15435874393),(979,14351864145614343323654),(980,16107044953),(981,3449209),(982,76472638732917312979525774),(983,3023151),(984,3481963),(985,3432801),(986,3088737),(987,13909421545661928243280),(988,38689906309194081014251576),(989,4722888962555740143704),(990,28723642462),(991,27717009502),(992,25301090398),(993,4722834905613161775126),(994,2580783),(995,576514084926324816),(996,166588024553510),(997,1080990361252012113),(998,2028448957264014187371642338213922),(999,576524530286788664),(1000,3481959),(1001,1914086473058533414),(1002,1855553423006302264),(1003,1058466873409683663),(1004,15839617219),(1006,2974011),(1007,517521505822737438281596846215),(1008,111225344837134236367839249),(1009,1080983764853334109),(1010,113813010628679),(1011,106390195001530327535124497),(1012,14631485535),(1013,11142315338119512449038),(1014,8965991420966902775942),(1015,66196621656204428788842638),(1016,4888635188179928286630165284782214),(1017,837771247530295442),(1018,139104596893867),(1019,1139543212648366288),(1020,1139543212648317130),(1021,963850593868234838),(1022,14631419999),(1023,2744623),(1024,3449143),(1025,138553297887436),(1026,3383643),(1027,2892123),(1028,3416379),(1029,981864992377716826),(1030,1134987379708313724),(1031,80273610948704),(1032,837749804301860922),(1034,1139531116141191322),(1035,981863339888590894),(1036,8043438020307035308110),(1037,3481903),(1038,657604169670852686),(1039,599219198012780770626650890266),(1040,14362075215),(1041,78621524475950),(1042,963848941714653230),(1043,968387732895359118),(1044,139104060407989),(1045,130303873360014),(1046,14765744323),(1047,1414193508939948058),(1048,1085497266394464432),(1049,3383607),(1050,4722888948808690221078),(1051,3498295),(1052,16980418780),(1053,3449175),(1054,3088727),(1055,4722789847626051534862),(1056,103915594293390),(1057,2892119),(1058,2596388618048186536256528091496470),(1059,3416445),(1060,113811198787734),(1061,1139531663749259406),(1062,113811266068650),(1063,963869287847886934),(1064,14315123807345938333762),(1065,16980418748),(1066,1135006073687965820),(1067,102816686686381),(1068,139100771729562),(1069,576514084926357584),(1070,120409073827982),(1071,117660227199034),(1072,78624410157102),(1073,102814740168794),(1074,1058448728581857446),(1075,96217603424395),(1076,102816082477195),(1077,873801142919979142),(1078,132503769120943),(1079,788223404620963982),(1080,2213875028713502097430),(1081,3383631),(1082,2892111),(1083,3416411),(1084,1035945575462789254),(1085,8486290497310544814222),(1086,1612350795918393382),(1087,783706608773414958),(1088,927821796849270862),(1089,1053905541636317280),(1090,15436095590),(1091,842269899086741643),(1092,8892393619499202773160),(1093,1966209),(1094,132505715417264),(1095,3481969),(1096,963865984279191598),(1097,138553095618653),(1098,72846304000434794044899464),(1099,129206173802669),(1100,113648362159229314198675481),(1101,16107872465),(1102,1139543212648317098),(1103,8633913992245169840270),(1104,968387732895555719),(1105,6443180119),(1106,132506990739631),(1107,1040445877024571527),(1108,1515693),(1109,40380046975802691371367662067827204118),(1110,3449203),(1111,120406858686539),(1112,3039547),(1113,70730093475227646187651118),(1115,1414193508872699930),(1116,8316317822381591062311384356536334),(1117,70729023334387241154510887),(1118,1360143715469180942),(1119,102816753819802),(1121,963865985420017703),(1122,3383667),(1123,132506721845357),(1124,76171219020309195453202601),(1125,4280162592937591848982),(1126,70730056455638709672075322),(1127,387342006969819175),(1130,118761685803158),(1131,1035947767102824487),(1134,113256207949902),(1135,968387732895285383),(1136,4722888953758908809241),(1137,16913227971),(1138,68725919686715),(1139,166579770114086),(1140,1697890048827342890),(1142,968380583385424010),(1143,2066260542078180442126),(1145,34760565182895530111713294),(1146,7651115024),(1147,1135037413930401964),(1148,70729060331475776149078159),(1149,70729060331475776149078154),(1150,579412462235449547763995107415),(1151,1135024761694216278),(1152,14020102025498757660732),(1153,133056343859394),(1154,2028404384168011861222355525255174),(1155,117654254461014),(1156,13872528067409711112248),(1157,11142315338119445266446),(1158,15436791923),(1159,786489),(1160,1873523286328262670),(1161,14020376746725965987948),(1162,777517622518590291470446878734),(1163,11745386638),(1164,14362534027),(1165,8633904984496494887050),(1166,12987084341976316379161),(1167,132506722107567),(1168,8633913992245169733770),(1170,284758551638698825639736459302),(1171,170426852646934),(1172,119854418616410),(1173,1612345298024710191),(1174,936862532081139847),(1175,227052909641750),(1176,542276376086686582216397013020),(1178,14630469689),(1179,13872879355329350737998),(1180,10335928343),(1182,129207784136843)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577435,get4 s2577435 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577435 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28c09c801b02a9 0x1464233843103e6 0x17dc05f80c10586 0x15842b8862b0c02) (w 0x16442ca85670aba 0x85c08f820d0b1e 0x19e436d8405073a 0x1ac438587390e7a)) (q (w 0x1fbc49882b50e7e 0x9429d83e90332 0x2a4160850506be 0x2d400b805110f6) (w 0x141c03a80ed016e 0x1bec1f982388147 0x119c23c815b0a66 0x13942ae860108c2))) (q (q (w 0x101410588cb0b22 0x1dcc14f890f0dc2 0x21ec051876f0eda 0x94013801700a2) (w 0x2a416085050a0e 0x1d407680b7016a 0x4e631c86008147 0x249c23381998b22)) (q (w 0x21fc356811f02b6 0x245c3378239080a 0x3ec36486c50da2 0x2dc051800f01f2) (w 0x1d407680a9016a 0x141428380250582 0x3b41bf83c480eb 0x203c1f488808147)))) (q (q (q (w 0x112c0ab80fe83e7 0x146445b857909d6 0x18ac2ce854d0586 0xa342b3855d0b62) (w 0x8242d1858f0b22 0xaf410b8035022a 0xe1414286790546 0xef41c1835907be)) (q (w 0x1ac400c835f0a76 0x101439d87390e16 0xc3428383e90e7a 0x139449b401983b2) (w 0x167c112823b0a6a 0x18842b3855f0c56 0xcac2a584cf0c3a 0x1bd420281d90032))) (q (q (w 0x14ec1f4873f0e7a 0xad42838025004e 0x2dc06a80c30a0a 0x28c06980cf03e6) (w 0x95c03a830d0ffa 0x7ce27285328033 0x1184265823b08f2 0x1674300861f044a)) (q (w 0x168c2c882f50aba 0x10140ec88bb0412 0x1db448787370df6 0x30c06a80190ede) (w 0xc343fe82b50146 0x141c012802700ea 0x166a00cc2570a0a 0x95c00c8269061a))))) (q (q (q (q (w 0x16440ae82088033 0x1d6114859d0aba 0x28e1ee83390779 0xbbc1de84d30a61) (w 0x28e051828507be 0x1b7408f815b00e9 0xa6c0ec889f0e9e 0x3543fd885f0066)) (q (w 0x15fc1e080c301a6 0x28c3aa80250ea2 0xc3413382af0e9a 0x9c3f480450612) (w 0x1f7423140758032 0x1d212bc15b044e 0x1fa4013874d0b02 0xc3418482af04ce))) (q (q (w 0x95a03ac019008a 0x227c3b686e1080a 0xcc14d823b08f2 0x5c42f85350a62) (w 0x30c06980d506ae 0xef42bf83c1068e 0x1dbc05185810ee6 0x1d41f386bf0ed6)) (q (w 0xc341848267055e 0x1143f48025004e 0x101440f40758032 0x1db403a82c10986) (w 0x1dbc44f86e10186 0x1fa407680d5004a 0x7dc0f140a38032 0x13cc12bc53509c6)))) (q (q (q (w 0xeec0518773053f 0x3b4205828501aa 0x4ec019829b052a 0x1dac1648025004e) (w 0xb4435f857f002e 0x9a400c87e9008a 0xa7c14240a380ea 0xb2407687df0776)) (q (w 0x9a4168857f002e 0x1804232429f8616 0x1644298855d08f2 0x85c41a820d09ca) (w 0xa7c054867f072a 0x2484370815b023e 0xb4416080270a76 0x28c3b787e9008a))) (q (q (w 0x1afc012876b0816 0x140c3b6807504d2 0xa7e00c885f07ce 0x17c4106836b085d) (w 0x145431585670b1e 0xa1419187710f46 0x243c12b84e509e6 0x45401780ed0776)) (q (w 0xb24013853b053e 0x1fa4168857f002e 0x6402280a30616 0x1afc012876b0816) (w 0x140c3b6807504d2 0x212c24c425787ce 0xa1447d85310646 0xefc19c84e109a6)))))) (q (q (q (q (q (w 0x94013825701aa 0x1d416882c904d2 0xc2c3b586bf0fd2 0x6402283e70146) (w 0xa7e125853484af 0x3541df834706ae 0x76411142b38afe 0x119430285610b42)) (q (w 0x12d40d786e102b6 0x11e40c981770932 0x9c29a85310476 0x1d416882c90582) (w 0x1dbc3b586bf0fd2 0x114051830b004a 0xd1a15ec01910be 0x168445b42f586ae))) (q (q (w 0x56c23286050ac2 0x12d40bb81af0dc2 0xb040138479092a 0x1fa4022807505a2) (w 0x217c012876f0d7e 0x1144284435b8032 0xdae08981cb0976 0xdaa1f9c1d906c1)) (q (w 0x1dac1ad853704a6 0x13dc17a83bf0186 0x28c18582b3057a 0x1d413486bf0afe) (w 0x1dcc00c87e9008a 0xca41f3802704ae 0xb24051830b04f6 0x1fa403a83e7008a)))) (q (q (q (w 0x43427e435b8032 0x1fa403a82c90932 0x943b58019008a 0xdac17c853686d7) (w 0xaf41ad82850646 0xc2c12b87730566 0xb2413480270146 0x643f4804500ea)) (q (w 0x1b82051c3e70ed6 0x20d445581151242 0x142426a867f072a 0xed416880250a76) (w 0x3b448784e50152 0x1d405183b9008a 0x95e1f380190fd2 0x95c28183f30ee5))) (q (q (w 0x6442f83e7121e 0xc8c122425789ca 0x78c185810d03ee 0xb2401280970276) (w 0x9c3b5858105a2 0x1afc05183b901da 0x1fa403a826907ce 0x91612b8019008a)) (q (w 0xace281840b09c5 0x5dc0ad81af0dc1 0x8ec12c82530446 0x16442ae859d0ede) (w 0x217c3b981d90416 0xacc16880a9121e 0x941da8257048a 0x11435f83b901da))))) (q (q (q (q (w 0x1d413483e70ed6 0x643f480270146 0x12ac415879a857b 0xaf429984790932) (w 0xc8c2b387710c22 0x82c185858f061e 0x1dcc28481d90526 0x95c48782450566)) (q (w 0xb24012853b10be 0x9c3b58581076a 0x28c1dc80ed0152 0x1fa403a82690d7e) (w 0x9161f38019008a 0x4ec24c83230615 0x8d411b8097031a 0xb4416480250a5e))) (q (q (w 0xf9c3b58581008a 0xee4076802704d2 0x643f480750146 0x92c2994257848a) (w 0x95c1228027057b 0x25c0fc81e684af 0x95c296823509aa 0x28c1dc80ed048a)) (q (w 0x1fa401383e70d7e 0x1262051c0750032 0x24bc30d4245896a 0xc2c33d830f02ba) (w 0x8d40e780970276 0x1d2416880270a76 0x1d406a80ed0152 0x6405180450fd2)))) (q (q (q (w 0x230a12bc0270496 0x82c08a81d91242 0xc3c30d42f9924e 0x14ec09d835b8616) (w 0xb4433d8749004e 0x28c03a87e9008a 0x4ee2c785670032 0x14ec23284791131)) (q (w 0x18042c785670c56 0xd6a1b5c5910aba 0x56c36e887b0526 0x15fc2c0836b02a2) (w 0xb04013853b0276 0x1d3401287510e92 0x1adc33d825710be 0x1d413487e9008a))) (q (q (w 0x163c2b380190146 0x67403b80c08277 0x7643c5811f073a 0x1b740ad89150446) (w 0x9641298177035e 0x16742c3813b0476 0x159c2ae855f0ae2 0xbe42c785910b26)) (q (w 0x943a88749004e 0x19ec054825710be 0x1fa402282d10d6e 0x28c00c865b00ea) (w 0x64051867b042e 0x8ec23c85368277 0x18042ce822708ca 0x44c122882885f3))))))) (q (q (q (q (q (q (w 0x6bc01981230616 0x56c36e889f1096 0x1adc3a6875102a2 0xdae161867a86b7) (w 0x11e429884e50a76 0x16842b0860508ca 0x18b43a4823b044e 0x5c1ad82f90aba)) (q (w 0x9a416886b7019e 0x1fa41dc80450592 0x217c09d80ed0186 0x64051875104ae) (w 0x9c03a82c1004a 0x14d4272836a87e7 0xbe42ae862d07e6 0x33c1dc801706b6))) (q (q (w 0x217c09d80ed0186 0x1d243a886b704ae 0xb0416482d10146 0x1fa4022807504d2) (w 0x94013853b0032 0x188431886028033 0x11e4264846100eb 0xefc29b82c10656)) (q (w 0x159411140a38782 0xb0c0ec88e88277 0x27c3aa88cd02b6 0x209429d83bf0686) (w 0x943a887491042 0x1adc0368017019e 0x1c4400c804500ce 0x113c25c42578fd2)))) (q (q (q (w 0xc3c18f875305f3 0x1ebc0cf435b91c2 0xdae22381bd0fc2 0x47c31586411171) (w 0xd6c3a782c3042e 0x95c1e385810a5e 0x164013853b0476 0x943a88821104a)) (q (w 0x5c067865b0e9a 0x11403386b700da 0x1d243f487110032 0x113c207844284af) (w 0x47c3a785030526 0x159c3a988b9022a 0x85c470862b063e 0x209402c853b0586))) (q (q (w 0x33c01287511042 0x19c35b806d002e 0x64022865b0e92 0x1c443a68581078e) (w 0x1d3a1adc0270fd2 0xec24c8405112a 0xe7c084810d0146 0xcec27e8755050a)) (q (w 0x14dc29a83050686 0x95c1ad83c1077e 0x20543a680250ea2 0x1adc0368017019e) (w 0x9c388801900ce 0x110a051c0450fd2 0x23cc2278257822a 0x64c46682850932))))) (q (q (q (q (w 0x14d4298809f0676 0x209402c8025077e 0x33c40a88210032 0xd6e02287e9004e) (w 0x113c01d81410885 0x4740aa4141912a 0x160c45c819f022e 0x6f420085df0ace)) (q (w 0xe7c0a08753063e 0xd6c1e383dd0b02 0x209402c80270a76 0x1c3c3a587511042) (w 0x5c06780830d6a 0x196c3f4806700da 0x13ac2728019008a 0x1d241ce80a30f16))) (q (q (w 0x943a68503081e 0x1d3c10b86b70e22 0xa4c2c083c08283 0x9c3a78141060a) (w 0x1b400b80cf0e9a 0x6402280670d6e 0x10c20a0c7e90e22 0x187c2fa84cf119e)) (q (w 0x16142c3855d0abe 0x44a1adc1bd033e 0x125412d81cb0406 0x1d4c25c84bf0a5e) (w 0xa1c18182b106b6 0x28c272865b00b2 0x1d342c080930656 0x5041a18755080a)))) (q (q (q (w 0x23340ad80270782 0x1fa406783c5013e 0x19c35b806d002e 0x1d443a48711008a) (w 0x208400c8825004a 0x159c2ef891c8127 0x1d4c0de819f0b06 0x24c183830f0646)) (q (w 0xf1c2c088cd02b6 0x14ec1e283c1013e 0x20844128059004e 0x33c3a680250ea2) (w 0x19c35b806d002e 0x196c3a487e90e22 0x1802049c019008a 0x92c11b42038c76))) (q (q (w 0x5440ad86f704b7 0x1d444108825004e 0x1b400b80cf004a 0x6402280670d6e) (w 0x8221adc7e90e22 0xaca1f9c55f0b26 0x85c08f88bd0f92 0x16420287550686)) (q (w 0x1d4441088250fd2 0x1b400b874d004a 0x6402280670d6e 0x50405184e50e22) (w 0x161445e40a386b6 0x28c23386010aba 0x50404982c106b6 0x2094012875100b2)))))) (q (q (q (q (q (w 0x24e33d80191042 0x1c041f2886304b5 0x1c28380270eda 0x1c1444683828147) (w 0xefc0de83050b02 0x1bfc32a833f078a 0x9c14b86f90dea 0x24c05a80150032)) (q (w 0x5061f483e5036a 0x50406788630df1 0x96a0a0c00707ca 0x6840a086fb10d6) (w 0x6402c8027023e 0x28c00a8013000e 0x141422941418126 0x1bd41f486fa86b7))) (q (q (w 0x5c023806706b6 0x10a600c8025004e 0x1ab4229c0d50471 0x20622a5c0fb0d76) (w 0xbcc036881d07ca 0x1b437a454d8ffa 0x1bcc37d842907d2 0xd6a214c54b0032)) (q (w 0x9c2a6842901aa 0xd6e2a58019004a 0xb0425c847908c1 0xcfc1e283010e0a) (w 0x1be437a8445088e 0xf941f48405085a 0xa5c37d8707023e 0x180405185050032)))) (q (q (q (w 0x157c2fa85850aba 0x65c1ad81410b0e 0xf9437d40a38126 0x50606780cd0df2) (w 0x24c0ad835b0146 0x1e3a214c151032e 0x68418f81b5097e 0x157c2ef85870802)) (q (w 0xaec2c785930ace 0xe740ec83830412 0xc141e38581042e 0xefc34187030602) (w 0x33c19f8297078a 0x1b447680170cca 0x47c3b0873f00ce 0x1e1c3c883e507d2))) (q (q (w 0x1dbc39286c90ef6 0x9c29d81510852 0x141c00c8059004a 0xfca214c0930a0a) (w 0x7643418587042e 0x1e1c3c888bd023e 0x1414283801900b2 0xdac3ca43f3804a)) (q (w 0x101423c88f50972 0xaec300846708ca 0x22f42c283a30aba 0xb04214850500b2) (w 0xe0c180802707ba 0xefc17482d9060a 0x640068025002a 0x24c19f80b5078a))))) (q (q (q (q (w 0x1f2c23c84b886d7 0x177c300840108ca 0x160c2c285670aba 0x12fc3c4454b8a76) (w 0x152c0cf81b5037a 0x1ddc33185810576 0xf1c00c8059004e 0x10a4283836b070a)) (q (w 0xc141c183010582 0x541df82e905b2 0xf1400c800d004a 0xdae049833f016a) (w 0xe163b9890f0571 0x1641f9836b0eda 0x24c28285070032 0x24d415c436b8852))) (q (q (w 0x1641c283e51252 0x1d7a1c2c5050032 0x1d821f9c76d07ca 0xfcc1c2876f07ca) (w 0x24c283802506d6 0x1dcc1f2892886d7 0x16142ae859d116e 0x30c06783f3117a)) (q (w 0x141c00c805906d6 0xdae21480930a0a 0x9405182970e05 0x14da051c36b0282) (w 0x6340a7814186ba 0x5d408781890fea 0x9c00680130146 0x65c0498505004a)))) (q (q (q (w 0x23e408681e68147 0x1240bc817501aa 0x1cfa0a7c50501f2 0x1c941f4801700da) (w 0x9ac1e241798ede 0xfa439e429784d2 0x3a414b436b8eda 0xe1600c854d002e)) (q (w 0x243c10b83e90cf1 0xfcc15c836a87e7 0x5e41c2806d056a 0xd6c282850700b2) (w 0x9400c854d029e 0x47c4734179832e 0x7641f9836b117a 0x6402c8067056a))) (q (q (w 0x19ba15ac5050a0e 0x1b1436882b9042e 0xd6c15a81790d92 0x10a4051854d029e) (w 0x6402c8025032e 0x28e04985050a0e 0x16a40a7c6330b8d 0xc64138833102f3)) (q (w 0x18842008909099e 0x159c2af85df0c56 0xf9429d85ff0c06 0xc7c22384ae856b) (w 0x1b540ec82b48573 0x96423c823708c2 0xae4375888d0972 0xe0c1bb82a30576)))))))) (q (q (q (q (q (q (q (w 0xf742c08217073a 0xb041808305078e 0x10141e283bf0ce2 0x23b404180cf067e) (w 0x1b9436b86e30ca6 0x1bb4373887f0dd2 0x1b403886a90db2 0xfa4459881710c2)) (q (w 0x1414051855507ca 0x9c29d80930a0e 0x145a041c019004a 0x73c1b282b309ca) (w 0x18ac2c98209041a 0x160c2c385670abe 0xd0c42f815b117a 0x14ec284890f0b66))) (q (q (w 0x943b7876b00b2 0x1b435f8017032e 0x11403383e70e32 0x209408f84230fd2) (w 0x20c1f7801906be 0x28e31985b88127 0x133c47e81d910bd 0xb041e2832b013e)) (q (w 0x65c012876f08ce 0x5c06783ef104a 0x19c38c806d0d7e 0xd7c3f48019008a) (w 0x24c3b685030ee6 0x187c300808307ce 0x27c12586d28547 0x1dac012802711fa)))) (q (q (q (w 0x140c1f78825032e 0x1b435f8017019e 0x6402280670e32 0x24c3b6835f0fd2) (w 0x110a159c08307ce 0x14642c084450526 0x139411d83650a6a 0xd84111820b022a)) (q (w 0xacc42f81d911e6 0x159c2af862b0b26 0x9c29d85830b0e 0x1dbc1f7882500b2) (w 0x94281840f0ee6 0x1c6435f890f0ed6 0xd7c3f48019008a 0x20c1f380930eda))) (q (q (w 0xdc4153844c856b 0x17f431585d30a32 0x165c2a885670ac6 0x3fc105857b0b1e) (w 0x13ac2628395015e 0x6f42ec83610cfe 0x68c0cf8117036e 0x9c29d82a3056a)) (q (w 0x1af41f7882500b2 0x140c3b9865f0ed2 0x1afc00b80cf121e 0x114033871900da) (w 0x1db41af87e90032 0x167404183e70126 0x56c159885e804f 0xfbc41280250ede))))) (q (q (q (q (w 0x20c1f3835f0032 0x96057867e8033 0xacc42f81d90416 0x64013855d0b22) (w 0x1db42818773121e 0x20c1af83e70126 0x9e27387448033 0x116036807110fd)) (q (w 0x23ea041c2cf0789 0x832049c23901f2 0xbc07642a3822a 0xcf41e242a780da) (w 0xad631885f48567 0xe0a15cc0470611 0x1c418442bb8066 0xd6e1488306867b))) (q (q (w 0x3b21b0c2e9077d 0x52422a4365819e 0x6721b5c4b9097a 0xe5428b43718f42) (w 0xcdc230437789ce 0xe160b681b2866f 0xc321f9c7b108c9 0x19bc00b440180e2)) (q (w 0x75c48244298cee 0x804280444d83a2 0x40400b44af8a5a 0x1d1c06486968203) (w 0xdc61b8820e898b 0xc1a205c41b0815 0xd841e24501859e 0x14ee27387ce86c3)))) (q (q (q (w 0x190a2a5c63f07f5 0x14f41d5854d90ee 0x15461f28543079a 0xe601c82190181) (w 0x86628285070819 0xefc1de804f05b1 0x7e426d84fc881b 0x126e178849a89b7)) (q (w 0x8e22aac0d50469 0x157606a83c508de 0x11822afc1cb0975 0x210c1ff456188f6) (w 0x111425f456386e6 0x7e410082328acf 0xe743db85188ae3 0xf341d74577888e))) (q (q (w 0x15fe43781b28af7 0xfea15cc04f0571 0x16ea2c1c3ad100e 0xc16385590b4a) (w 0x123e24784708b1f 0x82c2c9c8370ba5 0x17443d983fa8b37 0x16a618984a68b47)) (q (w 0x174a188c31107fd 0xfea2d9c53d0c92 0x16e631b86390bc2 0x152a2ddc6430a79) (w 0xf3c34745c787b6 0x17661e6854a8ba3 0x14f431b86390c85 0x9c22f8c5210bc3)))))) (q (q (q (q (q (w 0x19c07645af8b5e 0x17f6323853c8bef 0x17a42e945ff8c32 0x8a42b2864a8ba7) (w 0x169c2cc46018a7a 0x14f4105864b0b33 0x180e05782170b4f 0xc1a302c30f060d)) (q (w 0x89230cc309005a 0x17fc30b461b8486 0x97230bc4a70bff 0x18e42dd461d8422) (w 0x188618983fc8c3f 0xa8618386190541 0x10aa2d9c5b306d9 0x20ec1b7462d888e))) (q (q (w 0x187c2ce46378bc6 0x176230fc2270b3b 0xb0423a45d987ca 0x16b4138463982a2) (w 0x60e0c184868b5b 0x176a0bcc17904e1 0x3641e242718bd2 0x16762ce8224890f)) (q (w 0x9722e0c5c10be9 0x15341d645db8476 0x15341d745f58a7a 0x9722a6c0c90a7a) (w 0x9b4481463b829a 0x102e07e840a8c83 0x13e2095c0f70255 0x9ac1a244f98842)))) (q (q (q (w 0x13f621084fc868b 0x103a27fc42109fd 0x99c14e440f81fa 0x79e07d81e6853b) (w 0x5c21a4c26b0691 0x3e40b9417181f2 0x5de07c817682e7 0xb5a0bac0f902e9)) (q (w 0x9ac1a342d784d2 0x4be07b812e868f 0x13ea21dc41d0875 0x3ec0f244fb8842) (w 0x78e07d81e283cb 0x126216dc26905b5 0x9a416c4499883e 0x115e20e845685b3))) (q (q (w 0x125a24ec41f0939 0x107422a4497883e 0x190e07d87f288ab 0xbd2022c0670089) (w 0x108426d42f584d6 0x12be1ae84ae89b7 0x13c210cc0fd0431 0x98416344f18832)) (q (w 0x121620b8484858f 0xcc219ac2630669 0x98c199433184c6 0xa3e12f828e8667) (w 0x101a146c25f0519 0x3d4204440781ea 0x191e14988948813 0x912161c5470585))))) (q (q (q (q (w 0xf942bd4245883e 0x19262a487e68af7 0x184a337c0f91235 0xa5c1d8461380ce) (w 0x163e130858e8763 0x552354c54711c1 0xdec0a3415581e2 0xdee1f38562828f)) (q (w 0x160a2b1c3e71089 0x99c3f8458387ca 0x15de2a385768d57 0xa2abc5570005) (w 0x154c00145598ab2 0x154e2bc80fe8007 0x14f207fc57d01fd 0x18c42b9453d8c96))) (q (q (w 0x15d62f485748ae7 0xa2bcc6330b61 0x17742b740038c1e 0x15f62ee85ca8adf) (w 0x16b22abc5dd0aad 0x16942ac45ad8bba 0x3de07b80168ab3 0x5a082c105002d)) (q (w 0x3e400b40fd81fa 0x3ee07d801681f3 0x5a081c103002d 0x1b4400b45a58d8a) (w 0x172e36680168b63 0x5a2eec68d002d 0x194400b45e98d92 0x260048112802f)))) (q (q (q (w 0x44a007c00f0225 0x1abc08940138026 0x101e13284068227 0x101a204c2650811) (w 0x104c20444078826 0x183e38e86c28813 0x103a318c26d0815 0x50c21d440f8836)) (q (w 0x136e1ab84da8877 0x862257c421095d 0x9b407e421984da 0x44e38e811281fb) (w 0x1692122c2ef0489 0x1cb42d845a58e42 0x172e39485ca8b63 0x17a22eec6930bb9))) (q (q (w 0x195c00b45e98e4a 0x17662a185d8802f 0x18ce1c883890b59 0x12fa325c287060d) (w 0x23dc0c8810708aa 0x186e064861a8ca3 0x195e007800901f5 0x1f32346c2f10979)) (q (w 0x112c3e642a98552 0x1340ba44498892 0x3404e80928d27 0x17fe2ff84aa8d5b) (w 0x1abe28b883d06dd 0xb6a358c2c90541 0x1ace18583070096 0x12e425f819111ed))))))) (q (q (q (q (q (q (w 0x14d40c984988d6f 0x1afe02481748d77 0x14da361c2170f9d 0x8442ed46c58496) (w 0x17fe23d85fe8bb7 0x1b26061832b077d 0x1482357c0af0d5d 0x211c1d584c908b6)) (q (w 0x1443c830a8d9b 0x11c2368c2db0096 0xd5c29a46d388f2 0x1bce0c6849c8dab) (w 0x187237ec47108ee 0x2bc1b746ff836a 0x1c7601580f68e03 0x1832357c2170d5d))) (q (q (w 0x6160c284850b5a 0xc32242c0d50781 0x186443f460d80b2 0x1f321ddc3bb0572) (w 0x21fa240c4830902 0x148a241c0d3019e 0x1aec298472d908e 0x1bf616786fc8d77)) (q (w 0x14da39cc48d0975 0x80427e47af8402 0x11c23d9c5310a6e 0x5e419947b785d2) (w 0xcce1ce867082f3 0xabc25c47c98a96 0xadc25d47cd8562 0x7bc27847db897a)))) (q (q (q (w 0x1a3a3eec5130a32 0xc54329468f87b6 0xbac16c47df87fe 0x1f9e18987c68fc3) (w 0x132c264808f0661 0x122c1668470811f 0x1ef42f387de8fd3 0x12b417281828fbf)) (q (w 0x11820c1c447094e 0x149216fc2e505be 0xccc3ef42e58b72 0x16e60fc84fc8667) (w 0xfea31bc63707f5 0x7dc0f347df87b6 0x8e43f8c2370fdf 0xf0404e83468fe7))) (q (q (w 0x1ab604f86ac8ffb 0x11dc23881670939 0x9240b382369027 0xcce19986e082cf) (w 0xf023d9c4930f65 0x6d4463481785b2 0x11dc17886f29033 0xb0419b46f388e2)) (q (w 0xcde1df83c10656 0x1e7240ec48b08e1 0xef23cec35905da 0x225c29b47fd8ffa) (w 0xb34247481f8922 0x8dc04d81e6891f 0x80427f48218466 0x209618784bc8403))))) (q (q (q (q (w 0x20d617882eb0779 0x8da41bc2ed0509 0x1254299483d81aa 0x2116124825c9087) (w 0x1ff2425c2c10c95 0x9bc147485f8592 0x21c2ac858f0b6e 0xeac1d680210086)) (q (w 0x5c2137c36f06da 0x28c163458f831a 0xd5c3eb45b790a2 0xe3c380486186ba) (w 0x217e13f885e8e03 0x74e27681d30995 0xdbc1b68021051d 0x9be196826e851f))) (q (q (w 0xb4c23b80490611 0x13b6165881c85a7 0x20763eb833f0089 0xf041ddc09d0775) (w 0x1f92435c2cf0fae 0xcac04e836d008a 0x1f9616787d70782 0xf823dac7b507f5)) (q (w 0x1f24370486f84f6 0x112c08d842c8f93 0x2256263820a90f7 0xf1244bc0d70089) (w 0xa3244cc34301ae 0x12e2011c42d0046 0xc841d3428d85d6 0xd6e191835a874f)))) (q (q (q (w 0x78a328c2eb0ca1 0xa3435b41e383ee 0x1946328836a851b 0x8e2455c4510abd) (w 0x201413748b383c2 0x9be1fd85df0b9a 0x1f92402c5ad0c4d 0x1b841ff85df0b9a)) (q (w 0x1f241e3886b061e 0x22443f2c3330db6 0x22d619d83be90d7 0x1b84377868f0f91) (w 0x1b842e886de8d1f 0xa1c2d945d18f92 0x1b7e13f87b28b67 0x1b742e8886b0dc1))) (q (q (w 0x33c02246ef8a0e 0x21ae18787c68f67 0x1ecc241829b0616 0xf1c19583bf0dc2) (w 0x174419986db0f92 0x177c32486528907 0x4aa329c6eb0f7e 0x110c25f88b7827a)) (q (w 0x1b419d8285089e 0x1b643d983bf008a 0xc1c164830b0dca 0x1f241e386e10ca6) (w 0x103c19986db0ba2 0x1b742d986ef0db2 0x1b8443584830a0e 0x120e37085071122)))))) (q (q (q (q (q (w 0x111425084b90dd5 0xc2c23c82870856 0xffc3d98461061e 0x19142ef8139056a) (w 0x1ba420287bf0b76 0xef41df87d70582 0x1b6c3e483c70dc2 0x120c37385d10666)) (q (w 0xc3c1dd44a18dda 0x4e42a783ff066e 0x10143df85bb0bbe 0x225c18643378dd2) (w 0x1b7449e837d02e2 0x1f9440f83c108ee 0x1b6c3e483c7059e 0x190434785d10666))) (q (q (w 0x128419b84a10906 0x1a3c3e483c70dc2 0x1b9c19986db0ba2 0xde219bc6ed0906) (w 0x8bc29a82f5103a 0x24f404e848902e2 0x207c1e0847708e2 0xf1c3eb82cf091e)) (q (w 0x1a3c2e883330db6 0xbd63e484830c82 0x23c28680230855 0xe6c4288579029e) (w 0xb7c1c686d70dc6 0x191409c854f056a 0xbd437484050b76 0x174419983a50dc2)))) (q (q (q (w 0xd3c37684830dce 0x1262011c7c9066e 0x1414011408f84fe 0x20541dd83bc829f) (w 0x140c01142c98592 0xb2617782c885bf 0x138c04d822d03c5 0x114185422d877e)) (q (w 0xf04168887f052a 0xce41a183bb050a 0xb2437286d9045a 0x14c429a83330db6) (w 0x1f241e386e110d6 0x8c3f286d90816 0x17440a786dd0d1e 0x1b0c338402385be))) (q (q (w 0x53c448802309ca 0xcb41b740238dc2 0x53e196836c808b 0x14d2116c7c10a31) (w 0x13d4299429589ea 0xb7e2e286068593 0x8a17ac5990419 0x14ca011c6e10a8e)) (q (w 0xf6c17243338322 0xcde06483ac85cb 0xde6017809901ed 0x149a1bec16b0471) (w 0x5bc11c43bb8486 0x12861ce854a8907 0x8e2286c0d50789 0x22da2d9c23703ee))))) (q (q (q (q (w 0x6b20d4c02b0352 0xf3c2c145d1838e 0x19c60b582368ca7 0x10e621c84b70361) (w 0x12de2bf812f0365 0xef61e0809d0779 0xefa347c1770359 0xc2a1a9c35906a6)) (q (w 0x5ac16c46c380e2 0x1b6611c8361078a 0x1b6e20584e30a11 0xc34371c2e705b5) (w 0x77c11946c38d86 0x11cc17582d68dcb 0x9ec1d046e788ee 0x20143ee439f873e))) (q (q (w 0x1ba60f082348743 0xe0601883810171 0x6b2375c143025d 0x26c11946ef824a) (w 0xd5c27e47b3846e 0x16041df435789a6 0x1f260fc81e68f83 0x1f5e08381c11111)) (q (w 0x1dd23eec58d033d 0xb9c19245618ac2 0xd9605a83648fcb 0x20da402c09701f5) (w 0x20561e283c106aa 0x1b8c185481d855e 0x207e0b487f28dc7 0x20de07c80f70365)))) (q (q (q (w 0x100613382690801 0x88a112c62f0449 0x163c238462f8f8a 0x1e84107458f88ee) (w 0xc223e2c11f117a 0x11da40ec30d103a 0x464482486b859e 0xbc41f041198242)) (q (w 0x1332090c5350a66 0x153c266487f83b2 0x225e2c6819c9123 0x211245bc1d90411) (w 0x4e42f948b98392 0x22ee12186a28be7 0x133a100c52d0401 0x4e42a78467115e))) (q (q (w 0x22be0c9849c8a5b 0x1e52317c62f0345 0x26407648bd863e 0xd541e048c1819e) (w 0xd1a243c487068e 0x47c3b648c386aa 0x23361a187fa9197 0xce614283390f81)) (q (w 0xc8c35b82b10615 0xf7436a87c08d6f 0x3b236ac29704f6 0xc3c2b348cf80b2) (w 0x74411f82228acf 0x234603688a6847f 0x14e02980551209 0x11da02ac4050995))))))))) (q (q (q (q (q (q (q (q (w 0xbf2469c47305d6 0x16240d148d98512 0x20fe08f883e8b13 0xbea246c48d08e5) (w 0x15242d448db8626 0x11cc45782368b53 0x4ec29e48af91a6 0x3c00485b08277)) (q (w 0xf1c36248e18f06 0x6fc00448e788f2 0x3dc0d648e98386 0x44c007800901f2) (w 0x6b4023871c91d7 0xcb42c1471d835e 0x23b63d9871c8b07 0x8da475c01311d5))) (q (q (w 0xd541a448ed91da 0xd7427e48f1876e 0x23da479c5370a66 0x23d625d84bf05de) (w 0x23e6032806b0209 0xf1228bc7b50a2d 0x7ec11947b5813e 0x51409f81ac91f7)) (q (w 0x240e127882091fb 0xb621a2c3550689 0x24261e2836100e2 0x6340a0c14109f9) (w 0x1ac07649158fea 0x5844208236922f 0x23ee0fa88fa9083 0x1d020a0c14109f5)))) (q (q (q (w 0x1a9a27dc315063e 0x203a48dc3cd079e 0x247637d80d1019a 0x19f2491c39d0cd9) (w 0xc7c2bb4929873a 0x1bec1e78690925f 0x24ce24484ba9263 0x5a49ac2c505ed)) (q (w 0xb6249bc06b00ca 0x245a49dc3c506c2 0x24241b24917816e 0xa5c48b80f9067e) (w 0x24260b5816901aa 0x8d249fc0e9046d 0x1cc076494183ce 0x25024a2c8051287))) (q (q (w 0xf6c3b34941917e 0x1d0a48dc91b0d32 0x168c0224027804e 0x251e17884988b47) (w 0x252629a853302d6 0x11da4a5c16b0dcd 0x140c36d494d82d6 0x224e48d8892929f)) (q (w 0x138c0b585030815 0x54374809d0f66 0x14cc4a385348817 0xd124a8c1ff128f) (w 0x138c2828345876e 0x254e09481b0876f 0xbe014802f0361 0xd74176858107c1))))) (q (q (q (q (w 0x58e0b1848c87c3 0x4d40f682e10551 0x148c29084a70302 0xc9209ac5410952) (w 0x1240bb42a984fe 0x4fc08388fd0362 0x111c254448d828a 0x255e125825c92ab)) (q (w 0x1ebe24487af0295 0xf8629983e10a6d 0x14ca4acc693117d 0xb141d7495b8912) (w 0x150423d861692bb 0x257e0ad84628c2f 0x1dd2357c3950d5d 0x17f24b0c53f0a8e))) (q (q (w 0x115a3e9c4050fa6 0xe542144457856e 0x228e1c688a292c7 0x3da483c9070e91) (w 0x241a4b2c0cf01a6 0xe3c39948a39146 0xe3c3b949078cf2 0x1240d649678d0e)) (q (w 0x50c0d849698362 0x2d441b496b8292 0x1ade13c86b692db 0x1e7a4b7c0b501d9) (w 0x221a4b8c27905b6 0x494475488780ca 0x22024b9c41b0c62 0x20124bac0f70802)))) (q (q (q (w 0x25de11a823702d2 0x25e61e383bf1125 0x103a4bdc4f70509 0x106c10c440f84da) (w 0x9160c882448433 0x8021bcc26b06f1 0x274478420186ba 0x126e20f849a91e3)) (q (w 0x240232bc0130cad 0xfac02249018a7e 0x18862a48620808b 0x5e2206c82d0819) (w 0x9842db417984c6 0x205614b88148b6f 0x1eea36ac2830da9 0x14fc29d47bb8a8a))) (q (q (w 0x1ac613c86b08a77 0xb92240c4170901 0x3bc08c42e58a86 0x46620a844881df) (w 0xb5a137c3e504dd 0x1126238847300a2 0x1c0232bc1130cad 0xfac0a743e787ce)) (q (w 0xfae1f488da829f 0x102a310c3e90c41 0x43c3eb41e183c2 0x1c06006881e8817) (w 0x60a361c0710d85 0x63424c41838a8a 0x10fc26f86408faf 0x207e4548844887f)))))) (q (q (q (q (q (w 0xb6a2dcc4d50b71 0x24e246dc04f0772 0xf1c1df497d80b2 0x2606202842c92ff) (w 0x9724c1c2cf1039 0x1c4c30949859152 0x1d1418a866a8e27 0x193c18a8694930f)) (q (w 0x262e0c681769313 0xcf40d7846d00a2 0x25a44c5498d80e2 0x9e447b498b835a) (w 0x263e144842e91ef 0x12ea4c8c5ef0811 0x11524c9c41d083e 0x25c443c48f791ee))) (q (q (w 0x265602880a690f3 0x5c24cbc04d0e39 0x5c6239847100a2 0x1cda030c0610101) (w 0x1272040c65f062e 0x20da4ccc47311a6 0x23a4007899b8026 0x23a60df81c30226)) (q (w 0x1dcc3ac80450e91 0x23fe47f8754933b 0xc2a4cfc2c508cd 0x23aa4d0c1b10876) (w 0x11c24d1c249048e 0x8d24d2c4bd0602 0x122436246938d26 0x26a624a8536934f)))) (q (q (q (w 0x210a264c32d0991 0x1ee2421c4950282 0x139c3c24825904a 0x139c47047858f06) (w 0x240078013101a 0x5ac23947858f0a 0x3c00980fc9357 0x8ca4d6c41b0012)) (q (w 0x6fc42249af82a2 0x1e5c2738794908b 0x1bc2de830c9363 0x26ce22385148b7b) (w 0x1ed606b87b50469 0x204a4dac16b11d9 0x204e136826904ea 0x14d24a8c10d12a1))) (q (q (w 0x13f226dc4db11e2 0x23e4a388f3011e 0x11ca3dcc31f0f71 0x23d24dbc9990322) (w 0xb041e248f791ee 0x25fe195897e9373 0x26ee02480510611 0x178629f85e11201)) (q (w 0xa824dec1c30ddd 0x26fe167850104ce 0x1f0a4e0c16b1379 0x1f0e10b8395015e) (w 0x8d24e1c1d90415 0x14415949c5849a 0x1c44d049c7809a 0x3c00485e89393))))) (q (q (q (q (w 0x3e24e5c77b0026 0x22024e6c0130012 0x1cec009800f0012 0x1cf608f873c939f) (w 0x10144af80750995 0xc9c0ce407583b2 0xe0418643278996 0x1cdc16287588703)) (q (w 0x257c0cc820893a3 0x6660ec8405023e 0x274e08a81510359 0x12824eac54710b5) (w 0x643b986870a8e 0x203c1e7880a8943 0x2440749d78bba 0x1f1a4ecc00f0026))) (q (q (w 0x5dc0d749db8a8e 0x4bc4eec0050056 0x2786007801693bf 0x16924ecc76b13b1) (w 0x1ddc00780130012 0x6743d088b68eef 0x1dbc3b6815b023e 0x23823d0c7730df6)) (q (w 0x1ffc17d48e18026 0x225c29e49e3833e 0x27962a085fc912f 0x83a4f3c1510339) (w 0x26724f4c08703ae 0xcb443f49eb8ba6 0x13e41d387f690ff 0x150418b85fe89f3)))) (q (q (q (w 0x27be2b985e293db 0x16ba4f8c1230361 0xc421e9c3d707a6 0x84c2ad43118736) (w 0x23fc28a43d7842a 0x12a4287852293e7 0x143e3d884628953 0xef24fac3cd07f9)) (q (w 0xf5c2d749f7859e 0x27ee1ed869693f3 0x186215cc2b90ff5 0x70442749fd859e) (w 0x111446349ff838a 0xb04187833c918f 0x2a406180ec9403 0x149c22f83ae9407))) (q (q (w 0x281608a81ac88bf 0x281e00c88a313b5 0x228c3dc4a098e92 0xc7c4fa47b98e92) (w 0xf6c42d49f58a82 0x150400c8749063e 0x1d4c32d86971417 0x228c2a54a0d838e)) (q (w 0x1ccc4c684bc941f 0x282c18783150ea6 0x1a5c2a183db10b6 0x283400c87490cb6) (w 0x7dc0fa886c931b 0x283622889329417 0x1602508c5030e9d 0xac3754a138fb6))))))) (q (q (q (q (q (q (w 0x88611085a6942b 0xafa19bc3cf066d 0x32c30042bf83ee 0x285e0ec859c8197) (w 0x2752120c2410aa5 0x5743dc4a19878e 0x9442a2853509ca 0xc7c50c865b0032)) (q (w 0x70c42780190e92 0x71c3a9865b037e 0x14d250cc98d0eae 0x24cc2464a1b83fe) (w 0x13743dc4a1d829a 0x97226eca1d0ea6 0x28223dcc2511436 0x262c0a184bf061e))) (q (q (w 0x26343ab85310296 0x139429588249413 0x640ae88a31412 0x94c42787490a8e) (w 0x20964c687570f72 0x6b428481231199 0x126416a846d0dde 0xefc1ab853105d6)) (q (w 0x213c06184c50782 0x17ac2b2882e85ab 0x228c49786490f16 0x640ae865b0cf6) (w 0x94c11d82d50e92 0x1ee437b88250ea6 0xb564c687571432 0x57432d84dd0435)))) (q (q (q (w 0x151c3dc82d504ba 0x26343ab80190e92 0x15144d942d59432 0x1d242a38a0e86af) (w 0xb5616a83c70032 0x213a262c3cf10b5 0x27a42ce44dd84a6 0x1ee629e859903ae)) (q (w 0x12f444682f10509 0x85408b8208904b 0x2336204842c911b 0x6434b88a30b8d) (w 0x26363ab87490a86 0x21ea09dc15b0275 0x75c22685591322 0x27a649987529323))) (q (q (w 0xcc42ab81590195 0x132c26784e90116 0x32e2be85bb0a9e 0x744c881b70cb5) (w 0xfc35a874b0e1e 0x13a60ae820c8663 0x89c0ce81a30662 0x111c4f44331823e)) (q (w 0x68421781b5088a 0x24ca2bec01d0042 0x7c3a981a1036a 0x10b42188445088e) (w 0x8341eb85ef0812 0x5640a989910afa 0x1d2c38787510662 0x280a00fc11f0d6a))))) (q (q (q (q (w 0x68c274833180b2 0x2412204c15b044e 0x5640a982130afa 0x88c4468209041e) (w 0x47c35a874b0e1e 0x13a40ec801e89d3 0x166415a84090ea2 0x19143dc88090b1a)) (q (w 0x7e08f85bb0a7a 0x2842204c25109b9 0x22da26ec547003e 0x13ac26544e982ba) (w 0x15f62f680ff080e 0x15f42ab80c50d2d 0x5640a984e9023a 0x20bc09d8223111a))) (q (q (w 0x166426e875503b2 0x16ec29e88090a9e 0x1ad43a5870f003e 0x263416a86dd0dee) (w 0x7e3a485470032 0x24ca26ec05b0cb5 0x111422387530396 0x213c24482c88bdb)) (q (w 0x111c2f687530812 0x1d4c0e489328813 0x102622284470812 0x83426e801d0899) (w 0x17b635a874b0e1e 0x1ee60c081530339 0x1464313839709e1 0x137409b85570a2a)))) (q (q (q (w 0x1874106801d0bda 0x87c0d1819d036a 0x1ad438781d103ae 0x151c261823b0a36) (w 0x47c3dc87ab0e92 0x116420488cc803b 0xcc40d141378986 0x4dc3a8815b0c02)) (q (w 0x82410783d70bde 0x166415a87b9003a 0x151c29e86450b1a 0x1d2400c86b50e96) (w 0x7c4c686f7023e 0x13a200ec2d50dba 0x4de2a3853d0b32 0x1bdc08f801d0eaa))) (q (q (w 0x1d2400c82d50dba 0x7409b878a803b 0x4de37b80190e92 0xb0a0e8c0c70d2d) (w 0x17bc059855b03e2 0x15f42b780cb080e 0xcc4043819f0302 0x153c35a874b0e1e)) (q (w 0x1eac29e858d0b76 0x151c0ec86010c8a 0x87c0ae8220843f 0x151c0ec860108b2) (w 0x7c416180b2843f 0x1e9c0c0856d0aa6 0xcc404387eb0006 0x1ad43a5870f1386)))))) (q (q (q (q (q (w 0x1eac29e85990b1a 0x7440ae85470c8a 0x151c300821f0ea2 0x156a043c75503b2) (w 0x101c26685ef09d6 0x153c2be80cb0116 0x5742d340b38b76 0x54c2be85570166)) (q (w 0x764043815b02b2 0x47408b8a110eaa 0x151c2dd854f026e 0x1bdc35a874b0e1e) (w 0x1d2400c82d50dba 0x12f200ec01d003e 0xd64412401f8912 0x138c04e83b6810f))) (q (q (w 0x18f4026881c8167 0x64423a40cb88ee 0x56c1114137830e 0x6060fd853282a7) (w 0x6020e8c1c51439 0x25a4347418183fe 0x16ec09c846683e3 0x1bc0d8421f880a)) (q (w 0x66c0d880228443 0x66e0da8059022a 0x24aa16ac06f12a5 0x1bc0d943318512) (w 0x19641898666876f 0xc5439a440789f6 0xfec1ff83cd0813 0x44c00789cc899b)))) (q (q (q (w 0x340ba87b289bb 0x1a4c11944e983ce 0x14663c188e089f7 0x156e028846d0fc1) (w 0x15b633583cd0cb9 0x15be1ec83d50b5d 0x15f641788b110fd 0x144e20c84150a25)) (q (w 0x6122d7c1510345 0x616290852505c6 0xb8e004801313c1 0xb1a292c1f90cad) (w 0x47c4c742c78086 0x17be0ef82348bdb 0x3c00480130bb9 0x2400985ca8c3b))) (q (q (w 0x64c47a4659801e 0x61c26e468f8976 0x47c4c046938292 0x1bde12988428d6b) (w 0x1ee612982511359 0x1f860868251128d 0x2096382815b0f1d 0x210e084810d0399)) (q (w 0x196a317c15b0c5d 0x72c4ab487f80c6 0x22c60e4825c911b 0x1962466c4891155) (w 0xa243c446598efe 0xc541ce864c91c3 0x254e1fd83fd11ba 0xb8a4c7c4dd0c29))))) (q (q (q (q (w 0xe7434442e38cc2 0x26461ce86728cc3 0x273634a83db0e89 0xffc1fd83cd130d) (w 0x1e5c1ed86a293c3 0x254c1e6866093d3 0x1a241c787569413 0x278650489e0941f)) (q (w 0xff446e83130f51 0x1a0231fc63f07f6 0x18c32e4a09871e 0xb3c2c747358e6a) (w 0x1eac1a883a08b1f 0x111c3dd831b05c2 0xd464ed854b0c8a 0x5c21d0c10d0ded))) (q (q (w 0x24a426646f78912 0x254c4f0856d0ece 0x1d0c18a8668899b 0x22c612988b08adb) (w 0x8b2199c333128d 0x24c437c4a11888e 0x24c622888f48df3 0x73250cc1070396)) (q (w 0x111c2f241cd8322 0x1e3c4d880548bcb 0x3e423b40558f2a 0x187634e861c9363) (w 0x200e1e088030789 0x9fc16686f30ff9 0x261c1ed8988859b 0x19841ed89228de7)))) (q (q (q (w 0x19b41c786969437 0x236e17488da943b 0x25421f7c3ef11b1 0xfb449a41fb83f6) (w 0xcde1f2833691b3 0x252358c2750d61 0xfa41884095812e 0xfa62a289548623)) (q (w 0x179249ac3e513e9 0x264c44445e58a8a 0x1c4e03387129113 0x13e2355c9930d55) (w 0x3cc22644f98842 0xf961f285a281e7 0x2572188c5470621 0x15042ff43ed87da))) (q (q (w 0x21e4c98086889b 0xbea166c7e90599 0x9ec15445a3862a 0x15602a87888553) (w 0xd1c1aa827f102d 0xf3c32743479276 0x195c4c745ff8cba 0x194e0648652902f)) (q (w 0x160429a86df12f5 0x17943b149518222 0x1dba3b1c75f0cba 0x153c366495588f6) (w 0x224c2f046cd90ee 0x14624aec7730eea 0xfba4bdc249048e 0x64c4cc498f862e)))))))) (q (q (q (q (q (q (q (w 0x1a7c064875e93eb 0x5ac40988ec8ebf 0x23de47b88889027 0x1dc250fca0f0ee9) (w 0x6f43314a218f36 0x69c1844a238f12 0x4d62408134944b 0x88a3f5c58d0fd5)) (q (w 0xe344ec4a2782a2 0xe343b84a29909e 0x201c1f64a2b8ea6 0x201e06483cf0c42) (w 0x6ba516c16109b9 0x3e44cc4a2f80a2 0xf961e783e49463 0x1772519c401106d))) (q (q (w 0xf1c31b4a35819a 0x18de1e283c10656 0x9e414082eb06d5 0x1bda359c6b3060e) (w 0x284a51bc89d0312 0x9ec3284a138a5e 0x11e444442838506 0x28e61d383068ca3)) (q (w 0x19724d8c82d1361 0xc0416b44098812 0x267e202899e8cbb 0x1402077c1d501dd) (w 0x28b20eac2cf102a 0x5160d881b3028a 0x28ca40ac0d30bed 0x3642434a2d80e2)))) (q (q (q (w 0x9a418340d9801a 0x33c45a448784ce 0x9fc17587fc916b 0x107420f84b88ffb) (w 0x28ee19f86b89467 0x28c251ec1c909b9 0x3b2518c0fd0206 0x45445b4a3f900a)) (q (w 0x33406885ca9483 0x29160b484b69487 0x2dc523c06d01d9 0x5ac4db80da9493) (w 0x293624484489497 0x293e2a2853f0f2d 0x162600c811f0b11 0x832176c2ed0d19))) (q (q (w 0x190a346c2150236 0x6442d4a51812e 0x25564aa877090b7 0x152a529c063002d) (w 0x295e1e38a558032 0x152a3dfc0190f7d 0x152e00c87591252 0x21ba52cc4890fb5)) (q (w 0x151c39b486f84f2 0x29762a389d894b7 0x1dba52fc1cb0392 0x8c0ad8a618a8e) (w 0x151c3ac4a638032 0x12540e484c094cb 0x1d642a3854a8983 0xfee00c83fa8a97))))) (q (q (q (q (w 0x198a533c2111171 0x58432b4a69823e 0x41c4984a6b83be 0x8dc53582349263) (w 0x29b63f6809294d7 0x3e2537c9550ee9 0x6d44f34a7182d2 0x29ce08f878893cf)) (q (w 0x19124eac01913a9 0x6431f46458032 0x251c199881e8c7f 0x1efc2ef43338496) (w 0x17d600c85f4903f 0x145a51ec1cb1479 0x641b645178032 0xffe00c83fe86db))) (q (q (w 0xeba324c0190c91 0x641d643af8032 0xeae00c83aa875b 0xfe21fec01907f9) (w 0x641fb43f98032 0xdce00c837287ef 0xdba1bac01906e9 0x641d9436f8032)) (q (w 0xbee00c82fa8767 0xbda17ec01905f9 0x6417f42f78032 0x14ee00c853a85ff) (w 0x169a2bbc0190aed 0x6430145a78032 0x1f3e00c87ce8c07 0x16ea29ec0190a79)))) (q (q (q (w 0x643de45bb8032 0x17f600c85fc8f7b 0x1802357c0190d5d 0x6401146018032) (w 0xa3e00c828e8047 0x1f1a172c01905c9 0x642a647c78032 0x185e00c86168a9b)) (q (w 0x24ba3e9c0190fa5 0x643dd492f8032 0x278e00c89e28f77 0x17822f8c0190be1) (w 0x642ce45e18032 0x27b600c89ec8b3b 0x27924edc01913b5 0x6422f49e58032))) (q (q (w 0x4ee00c813a88bf 0x1312226c0190899 0x6410f44c58032 0x225e00c8896843f) (w 0x66a41fc019107d 0x6430f419b8032 0x254e00c89528c3f 0x285a4f0c01913c1)) (q (w 0x641a84a178032 0x284600c8a1086a3 0x168a4aec01912b9 0x643ef45a38032) (w 0x133600c84cc8fbf 0x171a116c0190459 0x6436645c78032 0x1f9e00c87e68d9b)))))) (q (q (q (q (q (w 0x1ef200cc0190c6d 0x174c1b9463784e2 0x166e2cd836e94eb 0x4ba17ac2f50ba9) (w 0x6ba53bc1af0056 0x208250ac1ad142a 0x5840ca4a798492 0x21d643a83fc832b)) (q (w 0xe343de85e707ed 0x18e40cf43f78a8e 0x3442414a7b85f6 0x29f642385ba8907) (w 0x18024cbc00d132d 0xb9c32e4a7f82b6 0x2a0618787c68cbb 0xc32462c8c5099d))) (q (q (w 0x26449d46e38dc6 0x23142ef4a8381ae 0x15fc420800e918b 0x170446c4a8582d2) (w 0x17d22e0c3170c5a 0xcb41d945f5865a 0x236617482d68767 0x2600780091335)) (q (w 0x26ec16d8a2502e9 0x1a44ca400f830e 0x26560b98177000a 0x6b247dc8fb1041) (w 0x6cc011499b94ee 0x2bc17a836e9377 0x289613883ec85eb 0x3660ba805101b1)))) (q (q (q (w 0xc9e08f81d9064d 0x166a3ffc7ff0345 0x24644334a7783b2 0x2a1e0ec820e90cf) (w 0x3ba544c3c707d9 0x1c92046c08d0086 0xa1c12b40ef8fb2 0x4400a80169517)) (q (w 0x36606c8172802f 0x22d20b9c32d0759 0xf8245ac2850b02 0x1122546c4890fb2) (w 0x17f2224c47105ce 0x174c1ba4a8f911e 0x29f653e85229523 0x16ea1d6c3c70759))) (q (q (w 0x170c2fe48919122 0x10d439c884e9527 0x5ac4ff81ad0dde 0xfce1f985fc886b) (w 0x23b239cc451097d 0x27fe0b08249037e 0x213a016c02d0539 0x17f254ac2470492)) (q (w 0x1f442fe4a978f62 0x2a6e04f81e69533 0x23ea54ec31f07f9 0x228c29d4915922a) (w 0x2a861e783ae953f 0x15521dbc129076d 0x239c2554aa38496 0x1f1a473c31f153a))))) (q (q (q (q (w 0x196c18f8aa59146 0x23a553c7490a92 0x584554c94703f2 0x12fc18184429557) (w 0x15c42994aad8362 0x604479424d849a 0x1f1c2b3822c8303 0x97410887491146)) (q (w 0x2a9c3a9824b038e 0x151c3a44aaf803a 0xb2557caaf1563 0x1ce40d88443055e) (w 0x23b2016c451024a 0x742598ab3952a 0x2ad655387530e22 0xdf404e83b90d71))) (q (q (w 0xc040fb87fb05ae 0x2194476802b0c7a 0x11dc38884b501b6 0x2760b5847311a6) (w 0xb5e55381c70ea5 0x213c55a809d097d 0x5ac23982d70dde 0x2a9c3a9801d02c6)) (q (w 0x23b43778a94813b 0x58e00e871105ae 0x1c4361843b0361 0x18f63df87d48877) (w 0x111454a886d0422 0x58416b893111ea 0x14fc47f809d02c6 0x1d5c5538753003a)))) (q (q (q (w 0x2aca04ec509155e 0x10d4084871105ae 0x5ac55387530c82 0x27600e809d081e) (w 0x1c441f0855d10dd 0x12e20b1c4890e9a 0x23c40b182d78866 0xaf447981f9138a)) (q (w 0x74244824b0d8a 0x19045538753081e 0x8cc21b863482c7 0x100c23c846b0a42) (w 0x10de10b87ce886b 0x190455382d70ea5 0x10d441e889285af 0x1d5423588ff0a7e))) (q (q (w 0x740b18757081e 0x15764fd8748886b 0x1d242ae86a90cf5 0xb5c187875711fe) (w 0x29f216bc163086a 0x22ac23c88ff0a7e 0x7416b823b152a 0x1d5c3208aa70ea6)) (q (w 0x95c3a7416382c6 0xc3c552874884af 0x6d443f819e85af 0x227400f8151086b) (w 0x1b740b18aa70ea6 0x8444f9455d813a 0x244a33dca9504ba 0x19ec0a6825d11fe))))))) (q (q (q (q (q (q (w 0x12fc33dc757088a 0x10d4354c4bd08f2 0x16343df86350c56 0x1d4c00e81510a7a) (w 0x14f42c6855d154e 0xb5c399809d0dba 0x11e4259867a8e9b 0x68441f82568cf7)) (q (w 0x6d443f82ff050e 0x11cc160867b097e 0x17142ae874d08ee 0x1ef431586350b1a) (w 0x1d4c00e87bf0a7a 0x1ccc16b8163154e 0x1d1a12bc09d0dba 0x76c220832f107a))) (q (q (w 0x68408b811d02aa 0x2a540a8806303d2 0x72c21a865b109e 0x1d2c00e81b50392) (w 0x1d5455387530e1e 0x1914456853d0b1a 0x1d5c354809d0dba 0x1d4416b8aa70ea6)) (q (w 0x95c3df86350c56 0x86a197c01d0e66 0x255c47d814d12b2 0x157612583a1097e) (w 0x3541e383ed0e8d 0x15c412d829f0186 0x72c21a884f02a2 0x7419783a10aba)))) (q (q (q (w 0x1d4416b8aa70ea6 0x1ef4138853d0b1a 0x27436e873304ae 0xae63d982b884af) (w 0xc2430c86bf046e 0x7414681cb152a 0x12e40c88257013a 0xb5c5538753097e)) (q (w 0x6a4185428d88b2 0xae412d41a98886 0xa4c14d8951001e 0x92c42785090352) (w 0x6440b187110396 0x12e4249801d097e 0x11641468aa70ea6 0x8d2007c2d704ae))) (q (q (w 0xa6c3fd81dd019a 0x213c16985090352 0x23fc291823b0396 0x1fdc3df87570c6a) (w 0x58c00e800f0ea2 0x12e40c8847904ae 0xb5c5538753097e 0x111447f863c801f)) (q (w 0x114454a825d0422 0x745538753001e 0x95c244855c84af 0x2a9c3a9801d097a) (w 0x145212bc2d7013a 0x5763df862b02ba 0x57427282bd11fd 0x111400e82570966))))) (q (q (q (q (w 0x5765538753001e 0x1d543a88a990d69 0x7c4f3889c84af 0x12f44f38472851b) (w 0x18d42c6828d0cf6 0x95c3df853d0c56 0x11140ae874f023e 0x1d4c00e82d7001e)) (q (w 0x58c04e86dd154e 0x15ac3e7400f9562 0x1d24451854714aa 0x213c0e5825d0422) (w 0x2a9c3a9801d0496 0x7242818888813b 0x1d4c0078107092a 0x7841a2415d954e))) (q (q (w 0x1342448175129e 0x18544e282bd053e 0x57404e81df09ea 0x2a9c3a987110496) (w 0xfca007c01d001e 0x3c4c6401d858a 0x73c4d78588801f 0x13608f88010412)) (q (w 0x1b4204ec11f112d 0xa820aec2a105d2 0x9b4318836b08d2 0x20c20b1c2190836) (w 0xf3c52a41e188da 0xa3640485ba84af 0xae6281840f0885 0xb4e2a183db10b5)))) (q (q (q (w 0x2a8216bc3cf13a9 0x29d43de432f8192 0xd0c49d43458512 0x11a631b83ec886b) (w 0x157618c831d10a1 0x23a30cc4050f11 0x2a5c23341fb83f6 0x120c0b787f08cb7)) (q (w 0x224c31b83ae82df 0xb6c17586c512c2 0xb04061804f11b6 0x394232404f8eb2) (w 0x17f431a87b10a4e 0x25844aa88930f7e 0xbac362836b0eea 0xb6c13c82e905ce))) (q (q (w 0x1dbc28182c10ed6 0x180c33f40e5809e 0x8e44b081cf0907 0x13c072805104b6) (w 0xefa027c5050e92 0x13542698235095e 0x64c297849a81cb 0x258453783f28937)) (q (w 0x61c0c687f51112 0x1dbc281810702a2 0x13c16084d5107a 0x27e2027c04f0aaa) (w 0x1eec28a83890722 0x29bc23e853309ca 0x17f431587b108ca 0x1dc444587a30f7e)))))) (q (q (q (q (w 0x6240c3818d1112 0x1c5c0bd810702a2 0x14143a487690d7a 0xfce3b785030eda) (w 0xfa428a81f314dd 0x140c3b687710f46 0x1b840ad809c83e7 0x6d40c881f30816)) (q (w 0x1efc3158611121e 0x2763b785030eda 0x1b8408f80250419 0x14f42cc809d1336) (w 0x243c16083f3020e 0x1d24281876d0df6 0x724444409d8a0a 0x41c4b0888b092a))) (q (q (w 0xfc07941f38a06 0x225c30f828b0376 0x47c2c4813b10fa 0x2224370877102b6) (w 0x8ec0c781931336 0xfcc322809d056a 0x1c5c0bd81070df6 0x14143a482c10ed2)) (q (w 0x7cc3b785030eda 0xfc124804e807f 0x10b45028022807f 0x191432d82b502b6) (w 0x22243b8888b0f46 0x120a027c76d080a 0x94c4b0409d83b2 0x13c2838749013a)))) (w 0x64c0c482490df6 0xb043b78107031e 0xddc03f0ee6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,68915929865478614002499726),(7,1753174),(9,1026919682631073939),(11,13087326224),(12,542278793643060787966204633110),(14,4722852930459380867114),(15,1139543212648169648),(17,1425454),(18,6443163671),(19,1135040160829710414),(22,596756922740528242234702028969),(23,96768768532615),(28,10330573020586223779857),(31,1094503365935997024),(34,12618090910408166268950),(38,1042402339491470879984556826638),(39,39216891265670137509271276204354781243),(41,16616688715103144019930474951534026758),(42,916151800327122249307646722098),(48,82209907568657337390530567),(58,35063092006408789804146735),(64,113257281749073),(65,1058466323049865370),(67,8892326058356624605360),(70,156547004622504095305528774521976065941531),(71,76473487395749536770457772),(72,986406529451647123),(73,8633918497494601515146),(74,103366643605651),(78,576523980665184315),(81,3187019),(83,8486466158039661658246),(89,9003105606939358675099),(101,581900735574761486513669161099),(108,73148646149317538956542123),(109,1058448728581857422),(114,1103515514066919578),(119,15839289450),(121,247607957310045204831870730246),(123,873790146729820294),(124,873792345753075846),(125,873796743799586950),(126,124804368777350),(127,14905419600110310195234),(128,873791246241448070),(129,873793445264703622),(130,873797843311214726),(137,107214464712872),(140,259998541189180248672323338274),(144,1139544860774793404),(149,95668787273862),(150,4665486586230788721655668758659207),(151,126455112851590),(154,2329668603827925542803029412029136331589442111276283396130),(155,129206173704365),(156,3416427),(157,4722848401019082522671),(160,1103514965451964596),(162,68915671633582329186009230),(163,8006855299227750350983),(165,1139544862318485724),(167,12618090910408166268998),(169,11585037196439035723823),(170,2170465435547780508135207559380998),(174,4746653366473757432139193024839874),(177,8892366596250829185224),(179,129205167038618),(183,8929282580402528206987),(184,8707921672960638042284),(185,12765664863547799822362),(186,1053937981860438154),(187,1053944578930204810),(188,282280555275775397087943393298),(191,1666395090623021115),(192,1139543762470928569),(193,500916249433730844048614312445708524388418),(194,4237315833064222388369022851401518292576829506),(202,71333560175304735186067596),(204,34760602292582298973306927),(205,3288653839),(212,70126220951338424833982641),(221,1053953925919907936),(230,1080994214576505000),(232,9335137971074227364009),(233,1666400589322141749),(234,71032804604059206840533146),(240,72846451529349738314203307),(241,103916332540050),(242,133053390684339),(243,133052988022930),(248,8633913992795529773222),(249,16308871297),(253,76473487395749536770498732),(256,134706416558269),(257,2973999),(268,1859799),(271,4722884455657577725994),(272,932341891634348167),(274,2213875032012842385434),(278,70375724220472),(287,1414199006430928938),(288,960671695881713977011655163933),(290,130307833077937),(294,1139540460647653546),(298,1135039609732268201),(299,576514084724998173),(301,139100771664026),(311,1427404240209083502869363181046295735891935266),(312,3514715),(321,76171219020333936948150475),(326,2580608),(327,846849518089030855946956030024),(330,1139544311153000629),(331,14698438810),(334,963883583378350214),(335,139104597278907),(336,69521130771167260737863874),(337,170435509944342),(339,113810661916807),(340,14295900366),(345,1094495120404332698),(346,3449191),(348,1053969871657287846),(349,7969961829222340280455),(350,139104597409979),(351,139102986346675),(353,206715971444761),(355,12175328513094859710491),(356,1139544312226742453),(358,76171255918323485374070989),(361,68725986951197),(362,1040445325188653191),(363,53332421509149),(364,1053955576194228362),(365,1053962173263995018),(367,2974031),(369,98967590600720),(370,4612208489316382900253),(374,132505983885488),(378,3247018815224197464089),(379,1504246261309063238),(380,1085497268072218825),(381,1504246261309063182),(382,1504246261309030414),(383,1504245711217672206),(392,193520556695625),(403,287236849531992808751834193962),(407,12765583798203610259485),(408,13208332681419566997551),(409,1139544862251368635),(410,12470512453668838203410),(411,12765583798204147130397),(412,626471110534645705914879328410),(414,114363102478511),(418,4722830402015615115286),(419,599233709255209296722970951818),(420,1089990970819895442),(424,2596455472855711875676756696039490),(425,120411087610010),(427,1693417239149862968),(429,1085485721589465289),(432,120410617782426),(434,120410952851598),(436,1860050425496748082),(437,8892393619499203035336),(438,1540279456911474758),(439,1540279456911474710),(440,1844890605994411081750),(441,1540279456911376406),(442,1540278906820018198),(443,113643749973271193246433305),(444,116009685147786),(445,38689205292383034577305622),(446,1058448728716075162),(448,932356183674732686),(450,1058442130840731787),(460,1666400589322141746),(463,1777878),(464,139104463233197),(467,8892357580805304344770),(469,1558296054712647754),(470,1558366973212639258),(471,1558296054712582170),(472,76170997632377407489564826),(473,12765664862997775466522),(475,1040445325121503367),(477,114852675792881974466011165),(478,120960977551507),(489,123315045737123898500644930),(491,1842027227001487394),(496,76473265980763713637466300),(498,316947410253449497213042663446),(499,1540284404713799705),(500,1657386792527913008),(501,12322934001327489499150),(502,12765628834750780792858),(503,12322888959833724805134),(504,120960977617083),(505,8966171557254878986314),(507,53332488675408),(508,1585320401323098192),(509,1585337444088905816),(510,1585337444088905808),(511,1585337444088873040),(512,13893132463),(515,131955220553809),(516,981897974974726225),(518,8634067138824709456076),(519,16242262243),(532,80273610948632),(538,73450877604216796861325450),(539,70376529526809),(540,8892380109248801398926),(541,70730757612092685404201098),(543,15235178663),(544,1666400589322010674),(548,8707921672962785812686),(550,563012083009585200),(553,120409074057386),(554,128108541313192),(555,131957033410728),(559,63145347830456800377835441619514777626),(564,4722848418613416288282),(576,2535581007851665260734022372622370),(577,70375187341362),(578,120960977551547),(579,13960339651),(582,1053944579802652841),(583,1139539913509396685),(587,1135039063399416012),(588,1080994218401956012),(589,130307833176253),(590,1135039063399170220),(592,16241279068),(596,7708226811946787223634977770381360),(603,1035924132972314758),(608,1139543212446843053),(610,576514084724932637),(612,13651113095330339184727),(614,12987642854858214604897),(619,74055672631994579234283722),(621,9335142488417951441051),(622,1026919682631098536),(628,599233708111389552671066538156),(630,1085496717980852429),(631,1711436585125765173),(632,13724936101522781667380),(636,606663768154312136763654136002),(637,8633923006042299809964),(638,134706416484532),(639,1135041812513849524),(640,1058466322915647686),(646,120410617757883),(647,1914089222441812010),(649,206716776783960),(651,4722888953758908874808),(652,1089970077414260850),(658,1103507265045233832),(662,1032508187134746197703323435050),(669,68727194976312),(670,3539072),(677,14630486106),(678,4722780864068108902429),(679,3416435),(680,563003285842837578),(681,14315123789751604543522),(682,120409141239986),(683,14942159955973048975366),(684,15089733908562725388294),(685,130305953980587),(686,117269494288329120636485649),(687,132506990739625),(688,109417084343102678267330634),(689,316941969902780279295553617942),(690,3547451),(691,132502963167313),(692,1058466322848465038),(693,139100838338653),(694,1089984367172526161),(695,123314123386407213708361757),(696,134702725243050),(697,3449113),(698,3514649),(699,4169428084751660941337),(700,3187015),(701,12765709902292852490266),(702,35063091929836598136889370),(703,96218677321870),(704,9335079443522806939842),(705,316947410253454002462005059610),(708,576517380306714638),(710,3547439),(711,71032730817082911062605962),(713,2810167),(716,3547447),(717,3247018815224197562390),(718,576493741612089370),(721,12322861933837510909966),(722,1035908187906162790),(723,70372502683670),(724,13577312604388730871887),(725,3514641),(726,14942313105852063088706),(727,1360181098864492558),(728,1089951383434608754),(729,102816485294234),(730,8892375592454631850127),(731,262473514573395310948597170186),(732,16443408563),(733,3408000),(734,932356185352691847),(736,279806791444641315438356643857),(737,3481935),(738,3514703),(739,576529478290440221),(741,1080944184179867760),(742,3383639),(744,132502896591014),(745,3514711),(747,118205889552480),(748,68725987041368),(749,11811659833),(750,80273610948636),(752,68727195009084),(754,13577312601639481630737),(755,3514721),(756,1053922586415644778),(758,13208337187767973437487),(759,1094478076094881946),(760,576529479565672540),(761,2974055),(762,4722884447410435317786),(763,113809789468811),(766,3473536),(767,119853277749264),(768,576493191252230170),(769,70374583058457),(770,113813011087441),(773,1058448728514674830),(774,113813011087375),(775,125903880405126),(777,120410886234251),(778,139100771729578),(779,563012083009781840),(780,8855473046524315656291),(781,11585118278274758623261),(782,98967590600732),(784,1585329197751697487),(788,1360143715536330794),(790,1612350795918622790),(791,32340979549720044529565710),(792,15705358563),(793,14942313108601580388418),(796,129758143275051),(797,128105722544297),(798,70376529657912),(799,1080977168857309276),(800,16242229475),(801,102266997989522),(802,3440768),(803,8892371093803075444872),(804,1585329197751664657),(805,114363102478407),(808,1085493965846020205),(809,38689205305894383349358621),(811,1026919683100868776),(812,1080962878159519856),(813,576519582752784426),(814,981899631356141706),(816,138546787393625),(823,1053943479552794762),(824,1058449279075868826),(838,170431214854166),(839,9298244509318241558704),(841,1049464069583937707),(853,72846340956976084891861126),(854,1053958323832209555),(855,576524529816977433),(856,8486488679886492393677),(857,72846414743955678869184710),(858,13208386729564038815791),(859,9298244509316563935374),(860,990912328639144083),(861,9335151511563212128460),(865,8634058125027579388042),(866,139104060407995),(868,120960976576539),(870,8458081755156015649691427482067026),(873,129207784521837),(874,1139531116543705242),(876,542281213413427157804422217866),(877,73753109108664451861070002),(879,1139543762806735053),(881,8634058125027579117706),(882,1094478076094881962),(883,8670987648019868237962),(884,1094478076094660755),(885,128108541042822),(887,1040428282691272873),(889,1135020362305347665),(891,76473450479738993033724076),(892,119859250438202),(894,76171182131347190535807180),(895,12616933425),(896,1089973925906169995),(905,1139536064748839051),(910,7158129430352400441490),(918,15385161086953331720252),(922,981897974504611855),(924,1085494517749383337),(926,1035941169227751463),(943,1035947767908229147),(945,111230030877649032230682671),(955,1035926881885814886),(962,9298248983227028275317),(965,7651246166),(973,95665095704625),(974,1026942225639678146),(975,113813011112078),(976,599233709660911505075297714223),(977,126451421356128),(978,15435874393),(979,14351864145614343323654),(980,16107044953),(981,3449209),(982,76472638732917312979525774),(983,1139543212648267957),(984,3481963),(985,103366643761299),(986,986399381686542483),(987,1062978719844114637),(988,139103456174248),(989,63779258556504),(990,3506304),(991,3383424),(992,76472970792326687394119834),(993,576517932746850329),(994,3800254485006878162958),(995,70375254458448),(996,134706416214162),(997,1080990361252012113),(998,132506990485703),(999,70376529526840),(1000,3481959),(1001,4722884455657577693222),(1003,1080994218401956011),(1004,15839617219),(1005,132506990485680),(1006,1950085030084952078),(1007,12987084357369814777885),(1008,1139544862251368629),(1009,1080983764853334109),(1010,114912791191752),(1011,576522881220673615),(1012,1085496717980950733),(1013,15975362285431414972430),(1014,8965991420966902775942),(1015,133053592002706),(1017,1089973925570625682),(1018,139104596893867),(1019,1139543212648366288),(1020,1139543212648317130),(1021,963850593868234838),(1022,8929291605748087439565),(1023,1508731716511252494),(1024,3449143),(1025,1135027516312469658),(1026,873796744135131270),(1027,34156102444244244965580829),(1028,3416379),(1029,981864992377716826),(1030,1134987379708313724),(1031,80273610948704),(1032,837749804301860922),(1033,76171182131326297667141807),(1034,120410416005259),(1035,9335079424828491792552),(1036,132506721296433),(1037,3481903),(1038,68916852324294334302339214),(1039,2891904),(1040,1089974476467503274),(1041,78621524475950),(1042,8855491099955487432747),(1043,968387732895359118),(1044,139104060407989),(1045,130303873360014),(1046,14765744323),(1047,1414193508939948058),(1048,1085497266394464432),(1049,3383607),(1050,130306826453197),(1051,7158124910807975280774),(1052,16980418780),(1053,3449175),(1054,120409141239978),(1055,576517380373864462),(1056,842269349196808334),(1057,131953543487662),(1058,102816686661805),(1059,3416445),(1060,113811198787734),(1061,114363101438023),(1062,113811266068650),(1063,963869287847886934),(1064,14315123807345938333762),(1065,16980418748),(1066,1135006073687965820),(1067,102816686686381),(1068,139100771729562),(1070,120409073827982),(1071,8929215044004330725581),(1072,1103511116020621519),(1073,102814740168794),(1074,1058448728581857446),(1075,117659489484939),(1076,102816082477195),(1077,1058470171944542378),(1078,132503769120943),(1079,14832845001),(1080,2213875028713502097430),(1081,3383631),(1082,1508776250423607376),(1083,3416411),(1084,4746653365566915461945481910894726),(1085,196819494387753),(1086,1612350795918393382),(1088,927821796849270862),(1089,1053905541636317280),(1090,15436095590),(1091,102816149790859),(1092,1085497268004847784),(1093,1966209),(1094,1139543209426747561),(1095,3481969),(1096,576524531696025650),(1097,16913219677),(1098,11437508310083813441558),(1099,576487143736950822),(1100,1094495119531794579),(1101,16107872465),(1102,1139543212648317098),(1103,8633913992245169840270),(1104,968387732895555719),(1105,1753177),(1106,132506990739631),(1107,1040445877024571527),(1108,1515693),(1109,132506990731433),(1110,3449203),(1111,76171182131347188388020378),(1112,139104395657389),(1113,1094477525197996179),(1114,76472970792323388859236499),(1115,1396179110363332646),(1116,132503702012077),(1117,1080932637562347579),(1118,8929305058264664907793),(1119,102816753819802),(1120,120410684416142),(1121,1089992620221554834),(1122,1589833896957722674),(1123,132502963200105),(1124,76171219020309195453202601),(1125,126450280030247),(1126,1139543212648358057),(1127,10335993871),(1128,127007553347719),(1129,129207784546474),(1130,118761685803158),(1131,1035947767102824487),(1132,995415378242396298),(1133,128657693171867),(1134,113256207949902),(1135,968387732895285383),(1136,8855473044873370263623),(1137,16913227971),(1138,68725919686715),(1139,7464798320402929373157861349523473),(1140,1026919682966675598),(1141,8412526042313250930856),(1142,7158183480145401471146),(1143,2066260542078180442126),(1144,133055739748507),(1145,1139543762470928564),(1146,9298244509318241452204),(1147,76171219020333934464827560),(1148,873797845257437327),(1149,1089974476467544234),(1150,101716571013289),(1152,1711436585595797564),(1153,9335142475223274987690),(1154,2028404384168011861222355525255174),(1155,963883576465236046),(1156,986406528444915883),(1157,11142315338119445266446),(1158,15436791923),(1159,786489),(1160,1873523286328262670),(1162,76473487161536517422612653),(1163,118209245298823),(1164,14362534027),(1165,138553095626845),(1166,85221144526906),(1167,132506722107567),(1168,8633913992245169733770),(1169,6510288924),(1170,284758551638698825639736459302),(1171,170426852646934),(1172,119853277724761),(1173,1612345298024710191),(1174,936862532081139847),(1175,4169428084750050074641),(1176,9298244509318174343337),(1177,1139543212648366256),(1178,12987070839973862924305),(1179,96217066496016),(1180,10335928343),(1181,8634062630277010899082),(1182,129207784136843),(1183,103366643761295),(1184,8929070911222122234002),(1185,7600842269375960531078),(1186,62266837853094002950226054),(1187,9335151511563211866284),(1188,626471413208682846405227020459),(1189,71032730812578761746538634),(1190,1058470170803527855),(1191,73753441168072177142481074),(1192,626470808782806145974608036021),(1193,1585380327122804828),(1194,1080992561818869856),(1195,139100771778736),(1197,1139544862318485692),(1198,1135040161634844732),(1199,13355929156955920621615),(1200,2064513),(1201,657601420891725911),(1202,986394982230483078),(1203,133048558100567),(1204,96768768655499),(1205,128104850071694),(1206,64986920929199874894807174),(1207,118207835955342),(1208,8634058125027780444298),(1209,70730536080009972552138919),(1210,6457112607209724887118),(1211,58639839069350577686372486),(1212,138552559222877),(1213,1089975026223218802),(1214,10334953487),(1215,120406858768467),(1216,13208386729564038815782),(1217,71032804604059206437519502),(1218,12617908397),(1219,1135020364117319761),(1220,113256207884316),(1221,8744810635517526139046),(1223,100949475365900790123339790),(1224,102261091672122),(1225,16175112368),(1226,70730646913613845308473515),(1227,873795096478441611),(1228,9298240006267967209642),(1229,1035924683063902376),(1230,103372086783084842814472214),(1231,109412029908202684592807978),(1232,8597119600882410184846),(1233,8412566580757278351528),(1234,72846488553454369823391887),(1235,1139543212648267963),(1236,1139543211641372845),(1237,1062978719843836079),(1238,124806650757288),(1240,581900130890490747562029564038),(1241,13872528067961144795192),(1242,8670843516337842946223),(1243,9298240006267967250602),(1244,120410617364555),(1245,93469629595694),(1246,127005338452137),(1247,71032878391039350506381512),(1248,1058472918575866025),(1249,1396179110363332630),(1251,1094495120404078731),(1252,1049453076279591087),(1253,1053941280395296874),(1254,1135020362305347662),(1255,927840490828922958),(1256,981897975645864011),(1257,96768767647783),(1258,6510313552),(1259,981864992377716829),(1260,98967590600800),(1261,6510280784),(1262,70729023428980979902242951),(1263,579425458483167335003517681831),(1264,12987642848255910092891),(1265,24181431311148993462222862),(1266,28455182449),(1268,1135039055009685597),(1269,129666223359703027364331542),(1270,4612194984014454849553),(1271,2892057),(1272,792729753027199111),(1274,76171182140359338062487722),(1275,1058466873409659027),(1278,1058466322915647623),(1279,106665178685613),(1280,113811198189643),(1281,9529679895),(1283,14362091600),(1284,1035883995898519639),(1285,132503299317935),(1286,9335137998015349260457),(1287,1135024762163830873),(1288,576522881623326776),(1289,626470506071744914045481230512),(1290,1049465168827113642),(1291,576523978249035802),(1292,1135039612953878697),(1293,138544975421529),(1294,117654254460956),(1295,138552827412569),(1296,131953073061937),(1297,1080990361251618863),(1298,15827788350986566361114),(1299,1414224295265525810),(1300,963869287847886937),(1301,131955757547609),(1302,932341339932147846),(1303,914327493124669579),(1304,76171182131329593450250374),(1305,16175112400),(1306,842258351731556380),(1307,76473450479738993235148974),(1308,72846193301955953345216706),(1309,990912328974688403),(1310,1085492866602901675),(1311,7158142929604531273862),(1312,1396207701423775800),(1313,1080966725309087856),(1314,8486344543253510054022),(1315,113809789468807),(1316,118211392782471),(1317,76171182131347188388061326),(1318,76473450479738995181469900),(1319,16913399937),(1320,102266997989527),(1321,5387070839944347246607),(1322,70375254491224),(1323,121504625598552),(1324,1139543212648112304),(1325,13825482830),(1326,98967590600833),(1327,132503232192641),(1328,15704531050),(1329,1053937978973839403),(1330,14630789210),(1331,132503701921849),(1332,126446991630352),(1333,73450656103665879947215002),(1334,601709588411321238805166506118),(1335,1135039063197065312),(1336,7158178969948368552070),(1337,1080990361922691111),(1339,34759864332735813171740694),(1340,1089973926241869994),(1341,6775072594738679978593589918031886),(1343,4722848400468722704410),(1344,114907555831896),(1345,70730241049204429214081162),(1346,68915671611061580860604555),(1347,1396179110363185174),(1348,12766142253354638237722),(1349,1044962122310148135),(1350,76473450479740094089068732),(1351,3022976),(1352,1932092074401251350),(1353,2744448),(1355,2973824),(1357,133055068405939),(1358,12987084350772745043985),(1359,117656133722168),(1361,139102919286962),(1364,76473487395749536770449580),(1365,5132048865247069841195498600784043),(1366,596757225156504630374375481510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577435 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2e4b083a11115 0x276283809d0e91 0x6ec41086fb0516 0x102e01f8773021a) (w 0x111428a82110cdd 0x1ec423289550976 0x1dbc3df85fd0c56 0xa34111447d82a2)) (q (w 0x65437d81d911ca 0x1fd43ba84e708fa 0x1440c6818b0282 0x434145840b02a2) (w 0x6ec01f87730582 0x1ec414585fc8317 0x1db4202815108ce 0xfc3b982c10316))) (q (q (w 0x266c01141958ede 0x1014083865b02b6 0x62c0ca828b0eda 0xfc3b782c10ee6) (w 0x62c41086fa8317 0x6ec01f810d032a 0x29bc0e080228317 0x1dbc32d846102b6)) (q (w 0x11020cac5bb0272 0x70629d85a706c6 0x141c3a4890f03b2 0x153c0ca84050eda) (w 0x208437d82c10b76 0x6440a085330eea 0x62c0c3828b0ee6 0x4343b7803f0376)))) (q (q (q (w 0x1dd42a78398807f 0x73c14588f30b76 0x62e261810d0466 0x4e44af81c914dd) (w 0xa2c0a085bb0a66 0x61c0c586fb021a 0x1dbc261818f0322 0xa1c18687368317)) (q (w 0x1f4402c84310662 0x1d242fe883f023e 0x140c28281f30eda 0x6d401f818b0ee6) (w 0x243c0e087748317 0x7640a087490a66 0x20843b686fb0a0e 0x153c08684c3080a))) (q (q (w 0x7243b841418b76 0x1db4314845d07d2 0x206c0a087730a06 0x63c0da85fd111e) (w 0x1b840c581870322 0x7cc14541418ede 0x26140a0c1bf0282 0x4ec04682268317)) (q (w 0x4540d686e102b6 0x1e8c40487d1085a 0x10143b885bb0bfa 0x2743b68889009e) (w 0x1c5c0bd81070516 0x130c0a0876f0ed2 0x62c0c481930476 0x130c0868a78809f))))) (q (q (q (q (w 0x1b32046c04f0df6 0x139c3ac832d1126 0x79c2aa409d8eea 0x141c3a4809d0f6a) (w 0x130c47985bb0ede 0x10145378462813b 0x4e404e876d1112 0x6240c688f30b76)) (q (w 0x1bec145808d02a2 0x41c08684c3009e 0x13e0a0803f0ede 0x1b8408f879b112d) (w 0x2761b3887c811b 0x8fc07f811b0d1a 0x284440485990c66 0x14f430b82dd0fa2))) (q (q (w 0xfcc4f2890f0b76 0x54404681610df6 0x1da435e871702f6 0x1db4282874903e6) (w 0x1dcc28187a30ede 0x192c39b408d809e 0x1f4418785ed10fa 0x1b8408f85fd0c2e)) (q (w 0xfc083808d1336 0x14143a481f30282 0x140c3d1876f0eda 0x68a046c04f0ee6) (w 0xc3c02c84a708ba 0x1cdc1438307061a 0x1f442f6842d10fa 0x47c2fe888f1036)))) (q (q (q (w 0x243c31e418b8dc2 0x62c4cd87f509ca 0x41c3d1808d0eea 0x1d240f98141007e) (w 0x1dcc281876d0a0a 0x132046c76f009e 0x56c37d88b90422 0xa1c18680590346)) (q (w 0x47c2f6842f0e6e 0x73c5338208809b 0x1043d3418b8466 0x11942a980890162) (w 0x13bc10682090b12 0x62c37d890f02b6 0x1f442cc804d0896 0x191431a81391036))) (q (q (w 0x1efc2dd85fd0a7a 0x1dd44cd86e1023e 0x125423c8193031a 0x1d2404687711112) (w 0x140c28281f30eda 0x5ec083804f0ee6 0x1dbc3b486bd0e2e 0x222201fc141007e)) (q (w 0x1802020c107092a 0x85c326404d83b2 0xdcc2c989c2809f 0xaf423586148113) (w 0x140c26884df0c62 0x9942308722811b 0x56c44b40b184c2 0x52a0a0c7070f22)))))) (q (q (q (q (q (w 0xc8c1d3858110c2 0x32e16780ca82f7 0x3406b86ad1275 0x7240e5851881af) (w 0x7c0a487f68317 0x6460a889e28293 0x5ac0d7813d0c15 0x64e025865c827b)) (q (w 0x21a0cac3130aed 0x122407740878f3a 0x706441876c8377 0xdba104c38f0c99) (w 0x191441d8a5512fe 0xa2e54784ac847f 0xa3620380810ee1 0x241a198c5470a2d))) (q (q (w 0x1bea1b1ca2b0626 0xe6653183678a8e 0x13721f4c31705f9 0xdca1f9c13f117e) (w 0x102e1c78407815e 0xc8451c843d02c5 0x9e413f84ed0596 0x9fe01986e282c7)) (q (w 0x1e7c184824507c1 0x1b1417587d68597 0x7e411a82cb11b6 0x5ac4a381b111d2) (w 0xc32220c24b13fe 0xc2a225c26704d2 0x197a173c30d05ce 0xf7c42f445d8a8e)))) (q (q (q (w 0x11ae086890288cf 0x12621efc3df0dbd 0xfea23ec7d708d6 0x2540764499871a) (w 0x12b61d384be894f 0x28d2257c3c707f5 0x150c3ef44d381a2 0x13be008899689bf)) (q (w 0x1ff228bc5491539 0x14fc1bb42f185e2 0x14660068a8286ef 0x21a21ac00d0869) (w 0x28cc1b540879326 0xa8624382a086d7 0xb321f0c85307c1 0x44c00442cd891e))) (q (q (w 0x44e14081628013 0x171a0b1c47d092d 0x34454242818a86 0xb60e2802c88fb) (w 0x24520b7c00d02dd 0x5ac555448f849e 0xb2e22582ca892f 0x32a293c5451421)) (q (w 0x15243f340cb8022 0x11f6032847c8a93 0xb2a247c10d091d 0x177c25742cb90a6) (w 0x39607284e2895f 0xb6a2a9c06f13e1 0x9b427142db85d6 0x23405942eb929e))))) (q (q (q (q (w 0x2361258235053e 0x215a059c38d0661 0x85c19845779152 0x119410181a28b27) (w 0x187e064869a8b8f 0x205a14ac2510529 0x2872319c24b10a6 0x18de3e38a0f05a6)) (q (w 0x295231eca93131d 0x195a325c7c70de6 0x26dc0d7465d857e 0x12f434984b88cdf) (w 0x1126469848b0892 0x1cdc3b78a6f0039 0x2932245ca4f0eb2 0x85c49744b98892))) (q (q (w 0x124c15783248cf7 0x202349c4bb097e 0xbea040c2fb07d6 0x85c0ca42df85be) (w 0xfae144836c832b 0xf12354c2990dc5 0x25d235fc3c11186 0x1b4630580cd0066)) (q (w 0x26ea36ec8e10e81 0x1a02370c115023e 0xfae1f5836f015e 0xcb4379c507001d) (w 0x1d1e00286e28e67 0x1ce23a4c2c505f5 0x4fc12e474d8396 0x26241e784088eaf)))) (q (q (q (w 0x19b2204ca550f8e 0x9a423b479b842e 0xdba3cec16b04da 0x1e7e2e68833112a) (w 0x17c2224c7e90891 0xcc3a345438a86 0x17c603881b3096e 0x11da3a3c15b0c51)) (q (w 0x171417f47d58432 0xdf63f6837c85ff 0x1ede24487b71499 0x7640268a03041d) (w 0x17ba3ebc53d0b32 0x91c37245ef848e 0x1f7e54687f68dcb 0x1f1a3f3c38d13b5))) (q (q (w 0x7042b047f1862a 0x1d2a2b0c7710ede 0x104c3ad87810992 0x1f1c4f544c98832) (w 0x174c1b7474b8f7a 0xa6014892c8eb7 0x29123fbc3a70d65 0xeba034c00500d2)) (q (w 0xe3429347fd84e2 0x26cc283869e902f 0x139c2a287bf0c56 0x14ec33683950d2e) (w 0x27d423946978f36 0x46c04e822c9067 0x166422382150d1a 0x29da04ec5450a7a))))))) (q (q (q (q (q (q (w 0x28243b6468d865a 0x19bc372864090af 0x5ac06d81c711d2 0xde01b80608cdf) (w 0x18647a88a91089 0x207e28d881f13c1 0x1eac45185d70a29 0x207c4878645045a)) (q (w 0x11144b088870876 0x18628d83a500c2 0x1cda21dc7c30cfd 0x118a234c76f08d2) (w 0xf4a078c0f101ea 0x3d652a89db0636 0x5ac41989b71025 0xc04498828287a7))) (q (q (w 0x25ec1f18073059e 0x20f41f8850d06c2 0xf34250428384b6 0x96c3cc87730eca) (w 0x34003818b0506 0x33404b80ed019a 0x12820c5ca9b03ce 0x1a943b28773079e)) (q (w 0x62e0c58247107a 0x16242d380af0f15 0x250404b80ed00b2 0x5440e786ed0422) (w 0x1a1c11887730a8e 0x1e2a141c18b0456 0xc0644b811f0c06 0x1a1c141825d036a)))) (q (q (q (w 0x54411587730a8e 0x62e0e786ed0316 0xc7c4ab82d30f31 0x1dcc35286691086) (w 0x62c0f381f50f2a 0x145c12d89788457 0x19a40de819f02a2 0x1ef429e85e70b1a)) (q (w 0x3b43b980590a8e 0x8ac0668097013e 0x25e376818b0f2a 0x1dca0c5c31f13b5) (w 0x2a8c3cc422b8a8e 0x12841e783db0eca 0x25e35280970ee6 0x179c24c83cf0d49))) (q (q (w 0x1dcc11587650f7a 0x5e400085b68507 0xc6418e8a550696 0xf3c2a684c5066e) (w 0x9c43c086a50cd2 0x75c0bc40018f7a 0xc7453f8a550696 0xf3c26283370632)) (q (w 0x1e0435286690192 0x1d9400087bd04e2 0x25c38386ed0506 0x1312000c7730456) (w 0x417986a50ada 0x63b2822b0ee6 0x19a4343839d0fe1 0x163a0bcc7730a8e))))) (q (q (q (q (w 0x222c00c40cb8196 0xe540ea83230ee6 0x2bc03685b1019e 0x1d5430985690a02) (w 0x32c3208219087a 0x1d0c04b8783059e 0xcd20bcc00102f2 0xf9c2e487cf069a)) (q (w 0x16c3c5800312ce 0x1d1c0eb8205023a 0x1b3c1808141033e 0x20ec383815b0e56) (w 0x151c2fe881b0c8a 0x302001c7910ee6 0x2bc4ed821700f6 0x19142b9878b12ce))) (q (q (w 0x88a03dc7730a8e 0x3cc352822901c2 0x1ec2c4805f00b6 0x202400181b9036e) (w 0x1dcc25085470b76 0x56c1d287810e56 0x25c0bc87070f22 0x1a1c33480010dda)) (q (w 0xe12789a88003 0xb041e3887505f5 0x15ea02dc3c5077e 0x71c0d8405f8582) (w 0x4940e28aac80f7 0x71c030409788a2 0x3ce18982d280c3 0x2a320a0c395080d)))) (q (q (q (w 0x13dc29a417994b2 0x1f6c1f084bc836f 0x41c0a181f08373 0x7160b0846a8287) (w 0x433481c71179 0x1f1c1ce868683af 0x8ae2b682058a8e 0x1e54127c9c9097d)) (q (w 0x75c1158669063e 0x60008205061e 0x22820bcc179003d 0x268425f41d7859e) (w 0xac37585b4840b 0xae43280db129a 0x2852000c0010ee5 0x124c1b5422b8966))) (q (q (w 0x1414000428384f2 0x1a3c4c288f48603 0xb043ea4335838e 0x90c2ce433782a2) (w 0x274c111434b8a82 0x7642cc8565116e 0xdae2818000869b 0xe561e483cb10a1)) (q (w 0x76402686c91121 0x18442ef88e6874b 0x19fa1e4c1b50f7e 0x141c01643cb8a8e) (w 0x123c10d808f012e 0xf24342402d881e 0x71c32683cb0cfe 0x16f400e8678812f)))))) (q (q (q (q (q (w 0x1554066867d0852 0x236c33b89b50d06 0x22fc0fa81ff053e 0x5440c084790796) (w 0x19dc4da88fb02d2 0x76125809704ba 0x1a042028a9708c5 0x11e40a8801d005a)) (q (w 0x26d40c088fb0d06 0x41e5809704ba 0x216200ec24b0cee 0x25e074806b0fda) (w 0x8c431984f50119 0x92c42983f3027e 0x60404b81b08303 0x9744ff88ed02d2))) (q (q (w 0x1b9432b40978496 0x158a1e4c23311fa 0x275c1448547062a 0x24dc286870d0e32) (w 0x6c4281872100e2 0x258c05783c90302 0x92c12e88530cee 0x9a400a80110016)) (q (w 0x22a404b826b001e 0x25220c0c24b04ba 0x6fc31986e509ea 0x92c0c081c70386) (w 0x226c368830a8303 0x2364074812105e6 0x19c449e894d0772 0xe121e4c29f0496)))) (q (q (q (w 0x8cc3388047087e 0x182a023c24b02d6 0x11c07d812901d2 0x1ecc3ce83c90c82) (w 0x251c338816b0466 0x11e0e381810496 0x7445180af0e95 0x222c007818101aa)) (q (w 0x92c0fc8235051a 0x70c3198047038e 0x214c2258440803b 0x69c0d2801d0496) (w 0x70c31980470ae2 0x151c52a401d838e 0x20da1c2c719008f 0x3a406681b10252))) (q (q (w 0xa7c1e388a3070a 0x5a401688bf03fe 0x7412e88fb02d6 0x604284824b0302) (w 0x261200ec181038a 0x26120c0c24b030e 0x41c12586c5039a 0x222c52a8482838b)) (q (w 0x22c40e283c71146 0x8cc0e7801d001e 0x41c10d824b0302 0x20c4a24181821a) (w 0x23ec4218956838b 0x2320e6c24b1042 0x10ea1c2c4f503be 0x232c3b68771088e))))) (q (q (q (q (w 0x135428443f39116 0x11b443786c4880f 0xc2c18682e70652 0x8d427d823301d2) (w 0x101c14f42e78496 0x228c0c082e714ae 0x7401183f31116 0x13c10642e7801e)) (q (w 0xfea194c31f023e 0x16642ef83290fc6 0xdcc3e585d50b9a 0x228c173828706f6) (w 0x7401183f31116 0xb440ba42e7801e 0x35441e8019059e 0x228c0c0824b05ce))) (q (q (w 0x7401183f31116 0x27c04142e7801e 0x2054523817501f6 0x3542aa883d052e) (w 0xdee05786848653 0x2bc32685e50d01 0x222c173837b151e 0x3c00e802307e6)) (q (w 0xb9c14687c685cf 0x228c007802307e6 0x19f2173c01d1116 0xc5433c832904ae) (w 0x19343368547140e 0x2a400e88a30302 0x9400780af0496 0x1dc3e24025801e)))) (q (q (q (w 0x1dbc0e781550c52 0x18cc0e5817909f6 0x29401c8509070a 0x92c429869b0cbe) (w 0x1da43b68181003a 0x85c06080bf0e2e 0xdcc1b780850036 0x15d42e980bf0182)) (q (w 0x8342ca85971036 0x8c465867f042e 0x7400788a305ce 0xf1c1fc401b804a) (w 0x12fc26a830f053e 0x9740bc814d09f6 0x14241c286330396 0x60400e824b10a6))) (q (q (w 0x73c272808c8073 0x16643d5820b0586 0xe42f585e30a12 0x9445182e7042e) (w 0x84444640778036 0x16641c2820d0c66 0x60401c85eb0a12 0x1a0408f801b004a)) (q (w 0x228c173802300ee 0x2aa427d401b803a 0x3543da86be804b 0x1de2a383fe8073) (w 0x174c1b982870571 0x13ec0e7820b0b2e 0x295c32e4085941a 0x2963cf85de811b)))))))) (q (q (q (q (q (q (q (w 0x13943cf84af053d 0x95e2a38217086e 0x151c33683e50cf9 0xeb44d3425784ae) (w 0x73c11a84fb0186 0xcb42cc88770416 0x26743ac85d50b9e 0x92c0078257121e)) (q (w 0x44518181003a 0x11b415e4257870a 0x20f401c81f901b2 0x92c1c282570aaa) (w 0x21212bc181003a 0x114412e8211027e 0x3c12b86330396 0x6c0c0801d0496))) (q (q (w 0x2a043a640859146 0x23427d42578a8e 0x160c33e408d90a6 0x7e411a85550186) (w 0x2344d3895b078e 0x95c31983850002 0x214057867f0a8e 0x74125800f1146)) (q (w 0xfea042c01b0302 0x2672046c6490bfe 0x1f8a12bc67f015e 0x179c12b83fb011a) (w 0x228c00787bd0ba6 0x14ca161c0851116 0xe436a846d0b72 0x73416180d50aaa)))) (q (q (q (w 0x60400e824b004a 0x6e00d8503010a 0x9604d84d50f91 0xe6201cc0af0d19) (w 0x14fc3984085832e 0x73628388848303 0x1cd2161c50511f5 0x163413881a107da)) (q (w 0xa1c21885fb0bf2 0x296c08f84050706 0x484165888506b2 0x236c00084db0a0e) (w 0x197428281f9078e 0x6d40e581c90c66 0x214c30a8a611116 0x30c00d824b107a))) (q (q (w 0x258412d80e701d2 0x255a165c08502a2 0x92c00d82cb0586 0x216042815112c2) (w 0x2212161c97d041d 0x141c2318001080a 0x4e429984790a0a 0x6760da819d0b0a)) (q (w 0x25840ce811f0399 0x6760fc808514c2 0x3c0e6c0af0795 0x72c0e48a5d033a) (w 0x54c06e8228833b 0x16442ba8809017e 0xf2c451820b0b2e 0x151c37d890f0d36))))) (q (q (q (q (w 0x29844b081cf0036 0x2214283819d010a 0x2140ce8371023e 0x149206ec1b5039e) (w 0x37444541538842 0x79424784e881bb 0x233c3e2419d83ea 0x100c1438443110a)) (q (w 0x1ec42e9846306e6 0x12ec2ca859708f2 0x2bc0a6813f0416 0x8441e5821b1146) (w 0x2944321809b001e 0x65c0ce85050036 0x9740fa81cf010a 0x25844458a6101ba))) (q (q (w 0x10bc2f9846481bb 0x47c161862e833b 0x167c4008503110a 0x7941b3809b0446) (w 0x8ec0e7824b03c6 0x374530896103ee 0x9440db40dd810a 0x12542498a5d050a)) (q (w 0x63c52e41b79072 0x63e29b84bd1052 0xa5425f840f0351 0x6dc52e844f0526) (w 0x121c3a6818f092a 0x118c202800083c7 0x63c52e8479052a 0x171a0c7c1cb0392)))) (q (q (q (w 0x111423c842f1096 0xad40c784bf097a 0x68c2c285870272 0x2140f18885023e) (w 0x63e52d896114c2 0x6dc455882914b9 0xb04143819c83ef 0x63c02c83090616)) (q (w 0x111423c8885023e 0x21425f84bd0e9a 0x63e0e58a5b14c2 0x14c20cec5470e31) (w 0x8ec492800109e6 0x97444288cb06ce 0x53422884b112ae 0xbd2105c1cb088a))) (q (q (w 0xbac00788a30656 0xd9c0cc80010a0a 0x298406e824b0a56 0xb2e23c83cb12c2) (w 0xd9c27981990001 0x232c16584fb0a6a 0x41c06e8197110a 0x12ec23c83cb042e)) (q (w 0x67414285470416 0x63c19183211072 0x296c042896114c2 0x49c08042cb8396) (w 0xa1c45a87130572 0xd9c34680890eb2 0x3c00d88a3015e 0xb2c28185070002)))))) (q (q (q (q (q (w 0x2142a382170416 0x67414283cb14c2 0xc8c19089611072 0x13ea044ca5b031e) (w 0xc27d41278496 0x1d40f188848007 0x6dc00084e50646 0x20a414a853508f2)) (q (w 0x298401f8a5d04a2 0x22452d8961033a 0xac43fb40758a8e 0x1a320c7c45504f6) (w 0xf2c45180af042e 0x94452e41e3801e 0x1d41b3420b84a6 0x65c044820b0006))) (q (q (w 0x2062001c96101ba 0x1dac3d08199031e 0x6745308547042e 0x130c10e83cb14b6) (w 0x244203ac507110a 0x236c185852d00b2 0xd6c148811f080a 0x141c1d38285110a)) (q (w 0x1d41ee83df10a6 0xc0ce8a61010a 0x7642618a5b0416 0x226486807592c2) (w 0x113c149812b0885 0x214c1d3828511a2 0x78c53283dd08ce 0x130c20780750112)))) (q (q (q (w 0xc0ce8a5b032e 0x83203ac9610416 0x16342cc86290dfe 0x1b6c195836f0baa) (w 0x47c0578a5d09ea 0x221400788a303e6 0x37404285030a0a 0x25841e5820b033a)) (q (w 0xd9c2bb84fa8113 0x65c044800100ea 0x1d64b0820b01ba 0x113c14981a9097d) (w 0x2261ee8581074e 0x6a095c3a109f5 0xd54256418f8a0a 0x14a412e86db029a))) (q (q (w 0x6a60e5810b0936 0xe9c1ae83550db5 0x141428181a9097a 0x6a60e5810b033a) (w 0x47c11d892506cd 0x53444283e112ae 0x22ac25e87db088a 0x78e0e5819d0abe)) (q (w 0x3c451803914c9 0xf2c44285070112 0x13ec10883670332 0x78c23c849b04ba) (w 0x42c083819d14c2 0x6a420780010396 0x258452d800300ea 0xe0cb808501ba))))) (q (q (q (q (w 0x6e201cc4c311e5 0x2260e58075833a 0x3c16082b314c9 0xfbc17d87490186) (w 0x162c40485c5044e 0x117403181a30b0a 0x11720ccc11f061e 0x76431781a980c6)) (q (w 0x66425e41e3823e 0x22140e581e30002 0x92c1b3823b1156 0x2140018a610112) (w 0x159c1f7408992c2 0x1714282800f0bda 0x68c2c3858b056a 0x72c00180850352))) (q (q (w 0xb7c2324199823e 0x664281888483c7 0x18bc54582fc8333 0x114439c830f0352) (w 0x1ec42318405110a 0x76411185a10b86 0x72c11d824b06ce 0xa463ab82b883e7)) (q (w 0xa560e582f30d25 0x10140d1820308c5 0xa541484203823e 0x6a4101888508a2) (w 0x664000840f03e6 0x2140e5808908f2 0x2264b08a610006 0x6741f08581036d)))) (q (q (q (w 0x23ba0ccc20b10a6 0x9741b3821103b2 0xae428381150036 0xabc1058203110a) (w 0x78c1628a650332 0x29840018085061e 0xfba0f9c9610112 0x140c442811f0ffe)) (q (w 0x7cc0008505001e 0xc042830f048a 0x734543836683e7 0x110c007801b022a) (w 0x103c10188850a0e 0x161c27a88010002 0x6d40e4819f14ba 0x6740f985330372))) (q (q (w 0x29940cc82af0416 0x21418781e3058a 0x25840448a610006 0xb145328199056e) (w 0xc042830f03c6 0x6664b0808914c2 0x138c19581cd06e9 0x11142608a5d09ea)) (q (w 0x141400782890bda 0x42c3883b056a 0x221408f82030346 0xc06e80850c62) (w 0x6644b0808914c2 0x3404c8942839b 0x30c1e286bf000e 0xd9c00081d90452))))))) (q (q (q (q (q (q (w 0x141c532801b0a06 0x4e423282c1058a 0x6d40cf85851012 0x2140cb844f097e) (w 0x2584530800305e6 0xeaa0f1c1cd0332 0x3c1e381f3865a 0x6d425e8507036e)) (q (w 0x181c2c68271033e 0x67416284650c12 0x16041d081f6836f 0x21426181b714ca) (w 0x25840ce8a610006 0x73451981e30112 0x6660e6836b0332 0x14dc1e387330755))) (q (q (w 0x254453282c50002 0x298417c819d0592 0x6de10581c914ba 0x139427d832706cd) (w 0x6dc44284050a66 0x21dc53080dd032e 0x2140da819f0b0a 0x72452e82c90002)) (q (w 0xc0d4819908f2 0x6de4b080890416 0x132c0ec84fb06cd 0x278c22d853309ca) (w 0xb2400081b7061e 0x67c52e85850a9e 0x2140cb81b50392 0x66423c8a6101ba)))) (q (q (q (w 0xc044820b0352 0x66423c81b912c2 0x674044820b0352 0x1f82001c00312c2) (w 0xc445408589ea 0x2260fa825c8007 0x6042a281bb0e51 0xb040c840dd88b2)) (q (w 0x6a0c0c47108e6 0x10cc3fc41918a0e 0x6743ef828505d2 0x214c29b895b06ba) (w 0x222c466820b0912 0x29ea0ccc9610006 0x1894311858d0b86 0x6a417c830f036a))) (q (q (w 0x66422784f914b6 0xb2429b835d033a 0x214c0bc81c914ba 0x2334105895b0912) (w 0x6de44589610006 0x132c0ec819106cd 0xb24000895b09ca 0x214c0bc81c914ba)) (q (w 0x258424488cd0416 0x6de0db888b0006 0x6a40db84030301 0xbe427c830f14b6) (w 0x29741648199089e 0x256c0da81c906ba 0x82c429853702f2 0x2584244819d119a))))) (q (q (q (q (w 0x29920c0c88b0006 0x21dc06183b9075e 0x54c0b8858510b2 0x6d40e481cb0c52) (w 0x14dc0bc895b078e 0x2214244819710a6 0xb0444e81510302 0xc4b0888b0ff2)) (q (w 0x5c41258a3682e3 0x25844458003032e 0x6662a3869a82e3 0x3241138639075d) (w 0x6741e38a1314ca 0x19040c783670836 0x17ec2b281cb0476 0x111421685f904e2))) (q (q (w 0xc24487b90abe 0x5c4201811f1116 0x25840cc8181110a 0x18c2d784748353) (w 0xe9c22e8a5b0fca 0x16340d4814b09e6 0x2964222842d0bf6 0x1ee40e581490abe)) (q (w 0xc4b08489033a 0x100c442811f1116 0x6040b886410836 0x5e41648a5e8293) (w 0x5c420d86410292 0x222c4b084890302 0x71c03a40038006 0x1d600180231116)))) (q (q (q (w 0x2bc1b3868d0001 0x3c00d88a305d6 0xd5453285070796 0x5e40ce82850b02) (w 0x124c0e382111326 0x297443681ff1416 0x222c0018023092a 0x219c49d414980ea)) (q (w 0x27744b2859b0656 0xd9c4c580af03b2 0x155400788a30002 0xc8c43785070a06) (w 0x6740a4844f097e 0x8440e3899302f2 0x29741e58a0b10da 0xc0118075092a))) (q (q (w 0x21b40ff85351116 0x8c03a849514ba 0x262a0a4c88b0006 0x5c6001802313be) (w 0x71c097802f0575 0x1ea017c0030046 0x23c4043802f01d2 0x740c78859053e)) (q (w 0x282c0ff814902e2 0x5e4436819d14ba 0xc01181c71326 0xbe4458075092a) (w 0xe0c35583030551 0x216400380951536 0x21b404380e91282 0x71c25f818f003a)))))) (q (q (q (q (q (w 0xaa200ec0030046 0x7429a84fd00e2 0x63c25f8145005a 0x4240e8814d027e) (w 0x21b44c98179005e 0x8c445819d038e 0xbb4445401d8006 0x222c0388830805b)) (q (w 0x14bc01680030046 0x25ac499402d803a 0x9441298a5d1116 0xbe0018023003a) (w 0x1344000402d805a 0x3242be847100eb 0xd9c11d8a650326 0x222c244801d0496))) (q (q (w 0x135c1ef409589ca 0x2540bd83250fca 0x12240a580dd1072 0x269419240959116) (w 0x122400f86df0c82 0x2540cc40dd94b2 0x233406e8505001e 0xbc445801f14b2)) (q (w 0x94c016883911d6 0x7412880030046 0x72016c01d04b2 0x7bc482402f84b2) (w 0x840af81570116 0x2c426784cb082a 0x2604218846301e2 0x167c3e887b1115a)))) (q (q (q (w 0x20bc11288710b42 0x45423c81310476 0x2214530840503b2 0x50c25d898b024a) (w 0xbc016824b1116 0x7410580030046 0x1f4428889808117 0x188c28584ca812b)) (q (w 0x299204ac405012a 0xb041d4832b0786 0x18243128461099e 0x22c0618095069a) (w 0x298411d81d9080a 0x221408a849b08f2 0x50c25d898b024a 0xbc016824b1116))) (q (q (w 0x7410580030046 0xb6403281ae8117 0xce41e083230ab6 0x67406180c914ca) (w 0x12fc177849b1326 0x50c25d808b0002 0x8c017888b0416 0x664125802d0006)) (q (w 0x16644934095803a 0x138c195836f0baa 0x228c0578871039e 0x454295823b0796) (w 0x50c25d898b12e6 0xbc128824b0416 0x3c016801d04a6 0x222c04580010a0a))))) (q (q (q (q (w 0xd9c04a80030046 0xe4b0801d0496 0xb62cc801d8a7a 0x27c229402f841e) (w 0x22cc000408b9276 0x2c610a8480812b 0x1d2423d872d0b7d 0xc14540dd8006)) (q (w 0x4fe52988808263 0x50e53480630e79 0xe7421b856b14a9 0x14ec33581458006) (w 0x197c027864d073a 0xcc20a4c00100c6 0x85c0a28027139a 0x52439b88dd0cf2))) (q (q (w 0x77c000402784b2 0x52e27180008293 0x13fa0afc4c309f9 0x1fb400041718986) (w 0x63e261840e8303 0x79a0c9c4d90001 0x130c1a441998986 0x6a600183fa833b)) (q (w 0x20dbc0030a29 0xd0400041b98686 0x72627080008377 0x14820e5c0030955) (w 0xc29141cd8006 0x78e00183fc83bf 0x20f2c4c303c9 0x130c32041e78566)))) (q (q (q (w 0x7d600185a683df 0x1efa0fbc0030c05 0xc32242038006 0x83e00185ba8417) (w 0x17f210ac0030f79 0xc35742258006 0x94e00186008453 0x9ba145c8990001)) (q (w 0x130c3f9426f8006 0xa5626187008523 0x23c2100c4c30401 0xc3e942af8986) (w 0xace37480008563 0x1e1215bc4c31281 0x130c04742bb8986 0xb264e38000811f))) (q (q (w 0x4ea165c00308bd 0xc10f413b8006 0xb660018896843f 0x20fa16fc0030a25) (w 0xc0c242e78006 0xba60018952830b 0x285a175c4c31041 0xc1a842ed8006)) (q (w 0xbe6261895c85eb 0x194a17ec4c312a1 0x130c1d043038006 0xc8e00184cc8643) (w 0x8b202ac4c300a9 0xc1dd422d8006 0xb3626182cc864f 0x62194c0030d99))))))))) (q (q (q (q (q (q (q (q (w 0x130c17840198006 0xcc626183de85e3 0x219cc0030b11 0x130c3f7434194d6) (w 0xd2653680008687 0x3621a8c0030be9 0x130c1a340d98986 0xd5626187c8868f)) (q (w 0x2026c0030099 0xc1a24359886a 0xd6e001865a868b 0x5ba1b3c4c3092d) (w 0xc24c416f8986 0x8fe001823e86e3 0x18da0b1c4c302c5 0x130c23343738006))) (q (q (w 0xe16001864a86eb 0x21ccc0031121 0xc31e40e581ca 0xe9e26186be8743) (w 0x18fa1d4c0030811 0xc53f43ad8006 0xeee00184368773 0x11a21e1c5ef0001)) (q (w 0x130c26443cb8006 0xf9600187d687bf 0x16a1bec37d0001 0xc3f8405b8006) (w 0x3d600180f487db 0x2a4a1f7c0030951 0xc1d243f38006 0x7ee26181fa874b)))) (q (q (q (w 0x23204bc0970001 0x130c12b408d8006 0xe001848284af 0x2095c4c30255) (w 0x130c0134001810a 0x2160da8130804f 0x45437d83e50601 0x2140d781b102a2)) (q (w 0x3540eb828d0f46 0x1ac2838771122e 0x251c4158532810b 0xd2c11d84e50eea) (w 0x764176854f0996 0x1dbc180820f080a 0x1a6c0618771010a 0x1db448b80d50df6))) (q (q (w 0x132042c06b0a0e 0x71c38e830102a2 0x1c6406a86fb010a 0xf2a042c9170186) (w 0x1b0a176c54b13aa 0xe0a1a5c0050532 0x7fc14f82af010e 0x23dc04b88eb12ae)) (q (w 0x4a448b81c71326 0x2dc01989ff0246 0x224c17640338016 0x30c12e81fb010f) (w 0x1c74117830101aa 0xa34005800713fe 0x245c06a834b0066 0x941998086812f))))) (q (q (q (q (w 0x25c12c81a50466 0xd2c0618033051a 0x672019c91701aa 0xd41c1803d04f6) (w 0xa340434035800e 0x197c0e085c0807b 0x25e14682ec810f 0x1dc43b780870e6d)) (q (w 0x1842043c7590eda 0x21c3f181cb0406 0x25c1e3853708f2 0x51c01a8287007a) (w 0x70c14685070602 0x6c403d822f036a 0x30c1a580330366 0x1ac05b891701aa))) (q (q (w 0x292c01283c88067 0x9640e382330432 0x1ac019816b01b6 0x18541e94025922e) (w 0x1c7407d80fd038e 0x1e740b580cd01a2 0x27040f7837c8067 0x27fc20d89ad08fa)) (q (w 0x5ac01985b30f3a 0x28ec15483e2806b 0x3dc375894b097e 0x174423e884d0a0e) (w 0x234c1e9841f038e 0x96c2d980351356 0x940b5879d0066 0x9dc1d188d48067)))) (q (q (q (w 0x25e10185de810f 0xc0417c80f78646 0x25ac50a80711212 0x8ec4d1868f1432) (w 0x48e01981c71326 0xc920a3c1071191 0x22fc10d419d80e2 0xcc091886d028e)) (q (w 0x57c0904123838e 0x212425f82a90243 0x242426e80b5029a 0x255c02088bf056e) (w 0xc04283825b0496 0x1060e389930246 0x92c42c83670601 0x1582091c04104b6))) (q (q (w 0x1ec41d6876f13a2 0x1a44b6414d844a 0x9420080711092 0xa4414a808a834b) (w 0x5320fdc0331212 0xcc0d281fb1126 0x141c18081230082 0xf4451282148083)) (q (w 0x3e413b81208247 0x21a090c24b05d6 0x484082827301ce 0x134c0618123101a) (w 0xcc2f480d510c6 0x940688a2d1102 0x961808041019a 0x89a019c877041d)))))) (q (q (q (q (q (w 0x3241e882430596 0x1940b684b68083 0xb240d94087800a 0x24e410689c3022a) (w 0x39e1b2883701a6 0x7d2090c02d0419 0x1014287412383b2 0xe343ac414d844a)) (q (w 0x1bec37c804682db 0x1bec2a486f4834b 0x7641dc41fb8e0a 0x8ec23c81de83ff) (w 0x9ce0a8835a83bf 0x11413dc83b0415 0xa562ef8076808b 0x892154c3cd13a9))) (q (q (w 0xc0400742af8fa2 0x43410d88b08593 0x187c3ac421b820e 0xbb60e381788597) (w 0xa3a191c0250035 0x25ac004428f865a 0xea441d8256864b 0xc0a199c00f0416)) (q (w 0xddc33f4303865a 0xd9e27382288697 0xd8e4ea8363008d 0x1d9c1bbc2170a75) (w 0xe621d1c0af008a 0x114273853b040e 0x11633e8689065a 0x82a103c0af1385)))) (q (q (q (w 0x4a40d943ad915a 0x241c39b43b980d6 0x826104865e8793 0xd8e44983630915) (w 0x174c2f381a904ad 0x1ecc0d584a684af 0xb1444043d1819a 0x33443183b30bd2)) (q (w 0x852019c0330186 0x246443443b39522 0x5ac22b82b887cb 0xa6c09481c3038e) (w 0xb5616a88d1076e 0x215430e82e513b1 0x9640d881250576 0x129c451823b048e))) (q (q (w 0xb5451680cd00e2 0xee451842d587ca 0x5ac3ce860b07a2 0x30c06a803c85cb) (w 0xf41a38362807b 0x54400383e505ca 0xcc07643b78772 0x3b425380b88067)) (q (w 0x96417283b7007a 0xf9400d82d5038e 0x2e428c8332807b 0x36c09480331146) (w 0x6c16a803d0362 0x23aa019c00f07ca 0x3a43388931117e 0xf60e3899310da))))) (q (q (q (q (w 0xf44d189c11431 0x19fa01ec1c71326 0xcac1b9877506ce 0x3c14683631276) (w 0x27043778151045e 0x22c3ae40b987ca 0xae415d81ab01ba 0xc5c14e80cd1396)) (q (w 0x9f420e860f07a6 0x26b442a82e30cb2 0xb5405c88eb139e 0xf4035805907ca) (w 0xcc12c82470476 0xd40c7408b8036 0x27c49d8362806b 0x9740748235056e))) (q (q (w 0xf4c49f8151034e 0x1ac01e808b006a 0x6c16a83e50066 0x4d201ac0230067) (w 0xd5c1c483910426 0x1c6c36084110f76 0x83c42387ab088e 0xad404e8225111e)) (q (w 0x94011403d8416 0x1dfc28b82e28117 0x27542ef830f1466 0x43c08581110406) (w 0x27641c83c70ed6 0x24042a181ed0161 0x211c1fa839706ae 0x82c10787bb0f56)))) (q (q (q (w 0x215438d86c10576 0x444087810b013a 0xc3c519877f0636 0x5f41f740b18ed6) (w 0x223c28f83d708ca 0x11c07a8139108e 0x83c112803d102e 0x1d744df877b08f6)) (q (w 0x28a415085d90582 0x1ddc0588301109e 0x1c6c360841104fa 0x43c085809d10aa) (w 0x1dfc189873b0222 0xf63b5830f1466 0x141c51482810d39 0x27442a876b007a))) (q (q (w 0xf6088810f0216 0x21543b582d30d39 0x42c087803d013a 0x9ec1b7403d8222) (w 0x3c19580a91146 0x47c158409d86fe 0x28ba058c5a50bd2 0xf4224404b8096)) (q (w 0x50c3ee40b989da 0x11206dc2d9003a 0xf414240458746 0x3d601e83b081bb) (w 0x4a085c03d0b01 0xf440e4013807a 0x44601e87c0821f 0x23a209ac03d11d5))))))) (q (q (q (q (q (q (w 0xf426e4143807a 0x69e01e81d482fb 0x28f20d5c03d0681 0xf400441d5807a) (w 0x5ee01e817a8013 0x12e20f6c03d1305 0xf43ef4247807a 0x9f601e866e84f7)) (q (w 0x5e2065c03d0195 0xf41764179807a 0xf601e8324850b 0x7642838003001d) (w 0x56c16c88cb06d6 0x1dbc0da81c70046 0x8f412040038df6 0x31c062813b0f4e))) (q (q (w 0x45c08e81ff03b2 0x1af4465836b018b 0x45e01187690e2e 0x19fc08ec0af124d) (w 0x4ea11ec301001e 0x8f40ec88b70bb6 0x2004011876f022e 0xa8a08bc69b0416)) (q (w 0x13bc4b480491272 0x6ec007423d82ee 0x3a445b811d0142 0x6bc08a88f901d6) (w 0x82c400823d035a 0xfc09a8a0b03fa 0x1c64108848d0cfe 0x28600186fb022e)))) (q (q (q (w 0xd3410680af0591 0x74400890f0476 0x9740d681150416 0xc08b80a10cfe) (w 0x243c09040a18df6 0x25a40248939022a 0x45c050817709de 0xe01f80030df6)) (q (w 0xb044e881e7001d 0x83445b8081015e 0x45439b805901d2 0x8f40d6884d035e) (w 0x82c2e28801007e 0x1dc437d867f042a 0x39a01fc76f0006 0x1043ac8365010a))) (q (q (w 0x1c438c80250df6 0x113450084648083 0x6c40d981b502a2 0x3c057820d022a) (w 0x159431a81390082 0x80c10782711002 0x29bc10a820b003a 0x1c433f869b0eea)) (q (w 0x2020c76f0ee2 0xc01f81430246 0x3c00d80af0df6 0x227a040c0710cfe) (w 0x82c49c88011482 0x9437d81d903ea 0x20603880810602 0x23d415384390dd5))))) (q (q (q (q (w 0x21343ac816101aa 0x71c03d8061040a 0x2043ba80410006 0xde4076404180e2) (w 0x1d6406a80819276 0x71c03d8061110e 0x122a03dc0410006 0x6bc44381510102)) (q (w 0x1dd40da844c8103 0x54406a848a810b 0x1dbc04281af0102 0x1dd403d828d0ee2) (w 0x129c1a340818082 0x5a424580d50356 0x6cc0e1825902a2 0x10401280810362))) (q (q (w 0x27b2040c77500f6 0x204042c03f036a 0x197c3b7807b0ee2 0x1ee3ba80410e6e) (w 0x1cdc32f80850edd 0x45415c40818082 0x1db41f4820d050e 0xe842e28801088a)) (q (w 0x1dbc10a820b0c2e 0x3c05787370cbe 0x1dc41468081004a 0x1643ba80410cfe) (w 0xcc486408180f6 0x1d6449d89ff0372 0x2040018061004a 0x19403580e9101e)))) (q (q (q (w 0x10438c877500f6 0x155c02e807e80c3 0x11fc09980ff00a6 0x270c0e588b70156) (w 0x18440f48001006e 0x4c44ec85ab1002 0x6fc10a820b0406 0x1dc414681b50386)) (q (w 0xc8c37d8003007e 0x197c020873700c2 0x1c5c35e869b0cfe 0x532000c76f0ed2) (w 0x243c000403794de 0x98c132817e8003 0x1061b5803f875a 0x10602081910de1))) (q (q (w 0x10439783670ce9 0xdac13185070e1e 0xc3c222891e8083 0x98c12f83b280bb) (w 0xfcc17b40618e1e 0x184057867480cb 0xfc030c3010e1e 0x26ac115891e80f7)) (q (w 0x7bc03d86f102d6 0x1bc203dc04100c2 0x194385403f807e 0x97c4d584b50056) (w 0xfc18781ef04c2 0xae020806100f6 0x1b5c08f82af0861 0x99412f802b007f)))))) (q (q (q (q (q (w 0x2292015c0410e3e 0x10ac230844508f2 0x82c11282b50f62 0x1c8c132826104be) (w 0xfc020871f0056 0x99412f80410e3e 0x82c15a862c8057 0xac393826504be)) (q (w 0x1dd2015c0410e3e 0x21cc14a403f8036 0x1eb4186404185f6 0xafc0cc4061859e) (w 0x21042d9800880cb 0x11a03dc16b027a 0x1edc3d7407f873a 0x21642b874e8103))) (q (q (w 0xdcc1c283150411 0x39e1c680768143 0x9ca040c081048d 0x3ae15987b3080a) (w 0xd7c1bd8a2b0031 0x1f8c0d440198ee2 0x164521896e81ff 0xf1c04b8370822f)) (q (w 0x1d4c0dc80cf077e 0x78a04bc3010ee2 0xefc1e38771051a 0x27c10185df019e) (w 0x48e45d87968243 0x1e3c382813b0fc2 0x4d642480228267 0x20140e781e50266)))) (q (q (q (w 0x20c003800d002a 0x25c04f80cf0242 0x4ce11d85e08243 0x5fe3cb817505d6) (w 0x141c3a981f70d09 0x5fc12480eb0f12 0x20c3c78097001a 0x18ec221417f819e)) (q (w 0x70c09281b1060a 0x4940758788824b 0x4cc075c78f0582 0x1e5c0bf89ff0cb2) (w 0x540e78163057a 0xb0435c83c706c2 0x63c09081dd078a 0x25c04f80cf0106))) (q (q (w 0x96c2ad82bc824b 0x54408b83388267 0x4cc1e989990046 0x141c3c481ef02ce) (w 0x24ec1e28007012e 0x33c04f800d024a 0x540e241178242 0x4ce04f8007001a)) (q (w 0x27c006893b02d6 0x33c0994163819e 0x11cc4e081ee8267 0x196424e81630266) (w 0xd840ee809702ce 0x33c04f800d1276 0x48400d8121024a 0x58401a4117822e))))) (q (q (q (q (w 0x25c06781970472 0xd740af4035822e 0x1dc2090c12503ba 0xdb2099c30f03c6) (w 0x4cc18382871456 0xf141e0832b078e 0x179c2e98753019e 0x26442486ac82bf)) (q (w 0x2124100897682c7 0x25c00a8007006a 0x57c16781630d72 0x4840494035819e) (w 0xb3c0b186b9006a 0x25c067800d02be 0xa4c0998500806b 0x90c2b28a268243))) (q (q (w 0xbc43cb862508ea 0x37408584cf0d46 0x342c781210806 0xcac1e380970e0a) (w 0x37600a83b50676 0x48648580c50d45 0x3743c782251036 0x541da810f00b2)) (q (w 0x764067877d0d96 0xac01180970e0a 0xd409087048267 0x1e3c011877d0d96) (w 0x20c112881b0a0e 0xac0678059012e 0x44608881228243 0xc2c18783f70ee1)))) (q (q (q (w 0xf1c09081110526 0x1c140678015077e 0x4462838753042a 0x11e428e85390f2d) (w 0xf0427282c108ca 0x44419581330732 0x89411d85df0f62 0x209409d85070406)) (q (w 0x1c140ec80cf0f1e 0x2312088c023012e 0x141c19580dd0806 0x4444fb80830b1e) (w 0x1c140ec80cf001a 0x33c42440dd812e 0xb3c00c40998132 0xcfc3a980cf02c6))) (q (q (w 0x163c06e81ee8033 0x6404c8097001a 0x37430c84ce8223 0x1e3c107854f03b2) (w 0x6438280990656 0x242a00cc111012e 0x76435180c50586 0x894105881b1002)) (q (w 0x25c3be86cb0046 0x33c00c80830f1e 0xba04cc02b0e0a 0x1c40548921022a) (w 0x64041800d1092 0x1c140ec8099019e 0x85c342402f812e 0x80407581528133)))))))) (q (q (q (q (q (q (w 0x25c041818f024a 0x33c00c83c50d72 0x376017801513fe 0x1ae411d83c70bc1) (w 0x21643cb80970032 0xbc06780dd046a 0x80408b809281bb 0x87c0a8883d01d7)) (q (w 0x1e3c00680350f12 0xbc1e282c10d72 0x6404180dd042a 0x3aa01ac097019e) (w 0x25c06e86b9001a 0x64067802f0106 0x10141ad8151046e 0xb0401a85070f12))) (q (q (w 0x20c3c7802f078a 0x6604b80cf0032 0x1ae41ae801b02e1 0x77408b809f012e) (w 0x28ec1ae85b8805f 0x33c11a8117005e 0x1c039885c805f 0x21641f14035801a)) (q (w 0x1dc451582808107 0x1a8c04183dd0f2e 0xfc41b08035016a 0xd60cb80cf0032) (w 0x3401a86d90045 0xeca01ac0cf0032 0x1cc01986dd06f6 0xcac04b800d000e)))) (q (q (q (w 0x230400c833f0ea6 0xbc2298189006a 0x45c10083be806b 0x33c0178035013e) (w 0xcfc02d402f812e 0x1d4c02c8771051a 0x2644e1837b1272 0x1c1400c8741019e)) (q (w 0x25c017820b1002 0x1f8c3d480468033 0x47200cc0190ee2 0xac0aa402f823e) (w 0x16e0158558806b 0x16b2041c02b0305 0xac13740978056 0x14e01580528133))) (q (q (w 0x15ba04fc02b0231 0xac0c240dd8056 0x44601582f481d7 0xe5208bc02b0ab9) (w 0xac06241198056 0x3164ee81f08057 0xca090c24b0255 0xd7c12b4033804a)) (q (w 0x44168810e8247 0x41e083812e821f 0x43a092c14704a9 0x26c2069c0d300ce) (w 0x34c07e80d313ee 0x18c020410f877a 0x4ae15789808083 0x7d410a84c70eb5))))) (q (q (q (q (w 0x4ce10b80af0776 0x43e4fe82cf021d 0x19da0a3c0c30099 0x2bc33b4153842e) (w 0x204401681531386 0x54e1b586f301f2 0x14340a941558322 0x54e07c826904d6)) (q (w 0xca40e686d30e49 0xf341078269108e 0x1fec19684e7101e 0x203440580fd0a0e) (w 0x55407c815306d6 0xce409f802282a7 0x183419c41558046 0x1694133815102aa))) (q (q (w 0x3e4134802302a6 0x3e4200870c82ab 0x41c490415f82aa 0x102c33b410782ee) (w 0x8542e9828901f2 0x1fec0a985a502be 0x3e438c81638602 0x13406485dc82cf)) (q (w 0x1c940b5881102e3 0x59c11287b1133e 0x54c2d2815f02a2 0x59e07c81551016) (w 0x1343ec85290295 0xf8c12981cf020e 0x54414b882d0186 0x16413a827701fa)))) (q (q (q (w 0x9a4135850d1022 0x3e40a9815502ce 0xc041b887fa820f 0xf1c10a85e7009a) (w 0x203c14b882d0186 0x9ac0a8850d1022 0x8520a5c0f904d2 0x1fea0b3c28905fe)) (q (w 0x16941628167004a 0x17a4083815f02a6 0x202c0aa80f90f3a 0x5c40b140258296) (w 0x52c40580251022 0x9607c871902a2 0x132a083c4450459 0x164c3394153884a))) (q (q (w 0xe7411641559322 0x224c0234163809e 0x5c61bb870882cf 0x1a8a0bfc11f1445) (w 0x8320c1c6a70d2e 0x232c16c41858152 0x1bec3f5801c8313 0xe74341418f8ede)) (q (w 0x13bc02583a68357 0x1e3c3c381c706d6 0x340d58549068a 0x1d4405780d30e7e) (w 0x1743c7404b8d06 0x1e1c0ca89db045a 0x1a0c10b804b0a0e 0x12e069873f0356)))))) (q (q (q (q (w 0x71c3c7818b0cc9 0x276c2b3822c80bb 0x149c0cac78f0317 0x1a0c10b878700ba) (w 0xefa0d6c5070356 0x270c38141af819e 0x17543c9829f0b32 0x8a41f3836709ca)) (q (w 0x6c634180af042e 0x4a406a806b113d 0xcac1df81af0bd2 0x6b43a8804b0362) (w 0x294059404b86d6 0xdac02583c70352 0x1d4405782170356 0x652025c683035a))) (q (q (w 0x12c3c3805d102e 0x85c0d581ad0ea2 0xf3c350404b8d06 0x6ac0258761008e) (w 0x31c0ac82268097 0xa7c0a287030476 0x3743c9880900b6 0x83c15584e5078e)) (q (w 0xeec11680470502 0x8c3bc86c713b6 0x1a841ce82170096 0x12e34180ab015a) (w 0x189c27881eb03e9 0x27bc060405b812e 0x16c15582ad00ee 0x12c1ce8217045a)))) (w 0xf641ea87790d06 0xe741dd86a107b6 0x1a0c1ce80470d06 0xbb)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15704907872),(1,132506856144992),(4,810744151738220686),(7,1753174),(9,98967590600851),(11,13087326224),(12,16107331696),(13,16980295867),(14,432),(15,1139543212648169648),(17,1425454),(18,94018043199622),(19,927838837735284751),(20,114363102060679),(21,284758551490926707518287921181),(22,311),(23,1396172515172540441),(25,1040434330005241971),(26,264949393471234821048244518918),(27,623994323982602735583643828266),(28,1139540460714754163),(30,1049437680969285774),(31,117660294545504),(32,29319698112943136233086993),(34,1135026960583032919),(35,6510313560),(37,128649974784023),(38,63225878364186),(39,466960),(41,2028369718219765427300904573444102),(42,916151800253308249208303517746),(45,2515308503280075497729613917257750),(46,128650511728737),(47,12766061198457352970266),(48,9335110967620418527374),(50,1139531664017473651),(52,1035941726299480203),(58,16443531378),(59,193520556769360),(61,1058448728514576526),(63,6510313497),(64,9335137998015014060238),(65,61147003104703472173903114312220278856),(66,126458199326809),(67,129208052736139),(68,103366241181872),(69,14429937710),(70,1585386923185938520),(71,76473413581726354863652979),(72,986406529451647123),(73,8633918497494601515146),(74,842266599142613106),(76,19109802627395240610011181250073182242),(78,1728663),(79,31738103172507353634668578),(80,9298122896726079234127),(81,3187019),(83,8486466158039661658246),(88,579425457007256649777099096111),(92,1085496717980836020),(98,8633913992795529773191),(101,8670987648569691291822),(105,14698537099),(107,8634062628076712738963),(108,70730241085226080816947315),(109,1035941167214485546),(114,68312389427989571186147442),(115,193520556761168),(117,63140865388219903370051416335550390344),(119,15839289450),(120,199018853261347),(121,563012082338488349),(122,9298217479472999424154),(123,138553096519777),(124,873792345753075846),(125,873796743799586950),(126,124804368777350),(127,12987588811656377671768),(128,873791246241448070),(129,873793445264703622),(130,873797843311214726),(131,15637086264),(133,1139532216458084546),(135,1058466873409667279),(136,37480906774665699647037528),(137,1085496716705767618),(139,14315123814493300858897),(140,14315123814493904920648),(142,170430141087769),(144,76473450475213952392740979),(145,15828288263189655388247),(146,9298244509315154444457),(147,9335106446426121814188),(149,517972787999858726),(150,4665486586230788721655668758659207),(151,126455112851590),(152,62129386946608),(153,63227824889881),(154,113809789468718),(155,129206173704365),(156,3416427),(157,481918149437308975),(158,1058448728514699406),(159,7600716159789226647567),(160,188022327394329),(161,98967926202510),(162,139100838174745),(163,85219869155370),(164,102816485367922),(165,986382336437338246),(166,517973337956999210),(167,12618090910408166268998),(169,111829918476949987696984103),(170,837733308875636794),(174,4746653366473757432139193024839874),(175,770195809891303502),(177,57181114408976),(179,138553095626840),(182,119852807954519),(183,1058448727105167475),(184,9297996745908129579033),(185,12765664863547799822362),(186,1053937981860438154),(187,1053944578930204810),(188,1139543212648005808),(189,76473450479735146286801090),(190,98967590625448),(191,1080990357694832679),(192,7158178972145177116786),(193,138554572169244),(194,170434436202534),(196,1035880694074957866),(197,1085464273729814584),(199,8633913948806540812302),(200,16980435131),(201,134705409581170),(204,98968060182643),(205,3288653839),(206,941364485729673359),(210,119859250397242),(211,8670956116774760267930),(212,193520556802136),(219,206715971502136),(220,120410684416114),(224,1053968764360220768),(228,14161436786),(232,9335137971074227364009),(233,1666400589322141749),(234,132503232192683),(235,8670956121173276352647),(239,1711498163213279348),(240,72846451529349738314203307),(246,8670956116774357254286),(247,15436898419),(248,8633913992795529773222),(249,12765664863547799822410),(250,3758506006),(251,5838880793),(253,1080977172749549626),(255,517972784979501082),(257,413),(259,11437499287489785298969),(260,5973401616),(261,420),(263,416),(266,428),(268,1859799),(269,16980517037),(272,932341891634348167),(274,424),(278,6980042808),(287,8080367511959618904086),(290,130307833077937),(294,1139540460647653546),(295,1085481873298555055),(301,139100771664026),(312,3514715),(317,9335137998015416565948),(318,9298217485518434066574),(319,70730204160208885702017159),(320,68725987016733),(321,1139543212312625357),(322,1139543212648005807),(325,986399381619105906),(326,16107814993),(327,6937391256114866212516770131591240),(328,842266599142604915),(340,68725987041360),(344,517972787932479526),(346,3449191),(347,6936818046560271220851),(349,9297969755651815940211),(350,139104597409979),(355,12175328513094859710491),(357,119853210361883),(358,8670987648570161209459),(361,68725986951197),(363,53332421509149),(364,26391433527334),(365,1067481769178652810),(367,25233760344),(371,56628070440974),(372,193527871709276),(373,846779546363838579),(380,1135026960583098428),(382,626470505739608931382236455027),(384,1761394),(385,34760196392146838867107869),(392,193520556695625),(400,139104395567219),(401,16980074671),(403,14020088505352482938909),(407,12765583798203610259485),(408,1139543211574403187),(410,1135039612953886895),(411,129207045283883),(412,56628003291150),(414,114363102478511),(417,103915862507635),(420,579414578187675272741955616882),(421,13872514556611365888056),(424,517964540790104090),(425,120411087610010),(426,134702188085363),(427,1693417239149862968),(428,8634062628074497925234),(429,58830449360938),(432,120410617782426),(436,1860050425496748082),(437,1892466),(440,193520556802135),(442,9335038907277064642675),(446,581890458266250536891381235826),(448,932356183674732686),(450,138552290320472),(460,63779392602162),(463,1777878),(466,8117553744529989263402),(467,8080637785666051260531),(468,119860592648280),(469,1558296054712647754),(471,1558296054712582170),(476,127005338452103),(477,7785349145),(481,102816485163122),(484,117661569327182),(485,8634004020802041372698),(495,1666451723256750181),(496,9335115465721481019580),(499,1540284404713799705),(501,12618608822715979284559),(502,53332220174353),(504,120960977617083),(518,8634067138824709456076),(553,120409074057386),(554,128108541313192),(578,120960977551547),(579,13960339651),(595,846779544618819726),(623,1585335794821431325),(640,1058466322915647686),(646,120410617757883),(651,1585329197751697425),(659,62129319903288),(669,68727194976312),(673,563013732344275036),(676,62128917250127),(677,14630486106),(680,563003285842837578),(681,932341891634372743),(687,132506990739625),(688,896344759624742164809917399114),(690,3547451),(692,1058466322848465038),(698,3514649),(700,3187015),(703,96218677321870),(710,3547439),(716,3547447),(721,12322861933837510909966),(724,13577312604388730871887),(725,3514641),(729,102816485294234),(731,262473514573395310948597170186),(738,3514703),(741,1080944184179867760),(745,3514711),(747,118205889552480),(748,68725987041368),(752,68727195009084),(755,3514721),(760,8634112174271025766570),(763,113809789468811),(767,119853277749264),(770,113813011087441),(778,139100771729578),(781,11585118278274758623261),(782,98967590600732),(784,1585329197751697487),(788,1360143715536330794),(792,15705358563),(803,8892371093803075444872),(804,1585329197751664657),(808,1085493965846020205),(816,138546787393625),(829,508963389251461137),(852,70730204196259672953536647),(854,1053958323832209555),(856,8486488679886492393677),(857,72846414743955678869184710),(858,13208386729564038815791),(859,9298244509316563935374),(861,9335151511563212128460),(865,8634058125027579388042),(880,93468018663463),(881,8634058125027579117706),(883,8670987648019868237962),(885,128108541042822),(891,76473450479738993033724076),(894,76171182131347190535807180),(910,7158129430352400441490),(926,1035941169227751463),(931,11142315362309506465839),(934,132506654998697),(943,1035947767908229147),(945,111230030877649032230682671),(973,466972),(977,126451421356128),(978,15435874393),(980,16107044953),(983,1139543212648267957),(985,103366643761299),(988,139103456174248),(997,1080990361252012113),(998,132506990485703),(1000,3481959),(1002,129207046324394),(1008,1139544862251368629),(1009,1080983764853334109),(1011,6510272592),(1012,1085496717980950733),(1018,139104596893867),(1022,1932094823784333338),(1024,3449143),(1025,1135027516312469658),(1026,873796744135131270),(1027,34156102444244244965580829),(1028,3416379),(1037,3481903),(1041,78621524475950),(1043,968387732895359118),(1046,14765744323),(1047,1414193508939948058),(1050,130306826453197),(1051,7158124910807975280774),(1056,842269349196808334),(1057,131953543487662),(1062,113811266068650),(1066,1135006073687965820),(1068,139100771729562),(1070,120409073827982),(1073,102814740168794),(1076,102816082477195),(1077,1058470171944542378),(1078,132503769120943),(1079,14832845001),(1084,4746653365566915461945481910894726),(1085,196819494387753),(1097,16913219677),(1102,1139543212648317098),(1105,1753177),(1107,1040445877024571527),(1110,3449203),(1111,76171182131347188388020378),(1115,1396179110363332646),(1116,132503702012077),(1120,120410684416142),(1123,132502963200105),(1125,126450280030247),(1126,1139543212648358057),(1128,127007553347719),(1131,1035947767102824487),(1132,995415378242396298),(1133,128657693171867),(1134,113256207949902),(1135,968387732895285383),(1137,16913227971),(1146,9298244509318241452204),(1158,15436791923),(1159,786489),(1164,14362534027),(1165,138553095626845),(1166,85221144526906),(1169,6510288924),(1172,119853277724761),(1173,1612345298024710191),(1175,4169428084750050074641),(1177,1139543212648366256),(1178,12987070839973862924305),(1182,129207784136843),(1189,71032730812578761746538634),(1197,1139544862318485692),(1199,13355929156955920621615),(1207,118207835955342),(1208,8634058125027780444298),(1212,138552559222877),(1219,1135020364117319761),(1224,102261091672122),(1226,70730646913613845308473515),(1238,124806650757288),(1244,120410617364555),(1246,127005338452137),(1249,1396179110363332630),(1254,1135020362305347662),(1258,6510313552),(1259,981864992377716829),(1261,6510280784),(1268,1135039055009685597),(1279,106665178685613),(1287,1135024762163830873),(1293,138544975421529),(1295,138552827412569),(1296,131953073061937),(1297,1080990361251618863),(1307,76473450479738993235148974),(1309,990912328974688403),(1311,7158142929604531273862),(1315,113809789468807),(1316,118211392782471),(1324,1139543212648112304),(1332,126446991630352),(1336,7158178969948368552070),(1337,1080990361922691111),(1348,12766142253354638237722),(1359,117656133722168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577435 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x20ba03fc07f0d05 0x202405f80df01c6 0x270c2cb85910aea 0x1c0c1258144812f) (w 0x1fc1ed8793012e 0xe74350804b00ba 0x8a025c683042e 0x584011405d93fe)) (q (w 0x25e420802280ff 0x8a052c13d0045 0x15e408c407b80f6 0x174c0a782a5051e) (w 0x2ce10a804713b6 0x11da05fc1b50315 0x9600a8269004a 0x43a060c30f0fcd))) (q (q (w 0x16a2063c17b0216 0x1d6206ec415082e 0xe5c04140df8796 0xc4c2a486210622) (w 0xe6c075408381ba 0xf3415485d9072e 0x14da06ec2030c6a 0xc3c08740e385b6)) (q (w 0x39c085c3c701d7 0x61c0bc40e786e2 0x43e51b889d0dee 0xcac35d88350a61) (w 0x46626584cf09ca 0x1dba094c0010045 0x44012404b8096 0x39c00740258016)))) (q (q (q (w 0x1e419c40e78a0e 0x37203cc15b0e8e 0x24d43c640dd89ce 0x4f608f8a6914e6) (w 0x19ac50f86490f2d 0x12243e68500829f 0x7ea063c17b018e 0x5440a341599322)) (q (w 0x36e0da80da828f 0x288432f8063031d 0x26440d241618046 0x32c038806082f7) (w 0x39c030c1ef121a 0x5c2073c2030bbe 0x1f520b8c6731322 0x51e16780f5028e))) (q (q (w 0x179c4518281029d 0xbbc19e414f842a 0xb3c06584710dfa 0x141c0a78182830f) (w 0x39e073818703de 0x32419783370099 0x9c445189231252 0x23407f418f842a)) (q (w 0x2340c7817a811b 0x81a07fc2150bce 0x152a0c7c67d042e 0x1e920cac6610c36) (w 0x1a2c04c41a58a0e 0x39c07f40998d32 0x141c0fb800e81cf 0x1bec0ec806101ff))))) (q (q (q (q (w 0x141c4878a9e80c3 0x1843ba818703de 0x208c37040618cfe 0x3c283876d1196) (w 0x76448781f7116e 0x54400e85990df6 0xbcc33f86fb009a 0x39c37d80610596)) (q (w 0x1861ed8326809b 0x1c1432a89910c91 0x61e3fa817681cf 0x50e03881431099) (w 0x257c35a84a30e8d 0x1f840c381430046 0x163420284cb09ca 0x82c45682b5003a))) (q (q (w 0x764069820f0272 0x6943e589da8287 0x61c37088b68357 0x172c272821700da) (w 0x50c26580190d0a 0x12c28381ab080a 0x82c456801d0b32 0x179c07381d901a6)) (q (w 0x20da0a1c04d042a 0x8c06780e9114e 0x10140ad83bf0f96 0xe6426583a50656) (w 0xf1c41686bb09ca 0x228c4ed8047061e 0x39c0ec814306ea 0x22b410a85e70096)))) (q (q (q (w 0x39e069804d0416 0xb040a1c33d0045 0x324197830f03fe 0x5ec494892305ae) (w 0x234064c21504e2 0x12c10a85e701ce 0x11ec03040e7809a 0x1a2433d866a80c3)) (q (w 0x141c02a81ab00c2 0x60c0b8814f03b2 0x82c45682030c6a 0x156026804b01ce) (w 0x28840ad802b05b1 0x1af434d80010046 0x12c02a87690df6 0x20c3d2402b809a))) (q (q (w 0x237445187a90a0e 0x8542f3851b08b2 0xa344ed82030c22 0x6f408f81a0809b) (w 0x1a8c327869f00c6 0xac02640558d2a 0x60c0798660809b 0x2754030c9cd13d2)) (q (w 0xac146804d070a 0x14c0cd807c809b 0x46c09880bb09d6 0x1db43d1852706ae) (w 0x3c05580ad0a0e 0x243c0fb81f5116e 0x1bec0ec86bd0ed2 0x742cc82150b56)))))) (q (q (q (q (q (w 0x197c33f82030c56 0xa3402687710d36 0x10140d2404d8056 0x76440389290232) (w 0x248c45188dd0f52 0x82c456804b02b2 0x1344ea83c713b6 0x276c030802b051a)) (q (w 0x14e015828d13aa 0x14c00081610e6d 0x232015c02b009a 0x228c4ed80470216) (w 0xac10a85e70602 0x1a7c3cd892e809b 0x228a029c64f0cda 0xa344ed80618602))) (q (q (w 0x1982026c02b009a 0x58a041c9db05a6 0x1f2c18f864d088e 0xa02029c0530106) (w 0x14c35187970f52 0xc04451852680a7 0xdac3b8876d121e 0x1f2a026c02b009a)) (q (w 0x1844ed82df0222 0xac28d82030c56 0x1aec18086b08107 0x139418783c70fc6) (w 0xeec4ed80470e82 0x1a1433387a907da 0x14c026802b0106 0xdaa029c02b06d6)))) (q (q (q (w 0x12c0ad81890056 0x40118a210df6 0x672000c053009a 0x2964499803d0172) (w 0xa140e38251003e 0x30400f402b821e 0x8644ad800f04b2 0x86c01581ef00ea)) (q (w 0x51c0ca401f8002 0x764330892307b6 0x224a01ec01d0aca 0x6a44ed83c701d6) (w 0x228a026c2150bce 0xba201ec04d007a 0xf4029c3851436 0xf60b882150bce))) (q (q (w 0xc04451804d0709 0x57a00fc01f007a 0x32c43581d7019e 0x20e17980d301ea) (w 0x2361c280a10791 0x31c29b886f04f5 0xac07787b90866 0x116410d8489119a)) (q (w 0x10f441b80ca8143 0x33c07485690536 0x34c47181131006 0xc0c0c740ab859e) (w 0x228c04c81230b2e 0x11640b88507001e 0x246c179836b0846 0x400f80a10156))))) (q (q (q (q (w 0x177c0ec83688133 0xf1c27282e902aa 0x1ee420187af12b6 0x86c466802b135a) (w 0x264000801f06d6 0x7e00f836b007a 0x85c0c582590289 0xf600086731322)) (q (w 0xd6a04cc1c71099 0x22b4267832b1372 0x51434040a18416 0x30c11d80a1080a) (w 0x8c0ad81ff0276 0x86c06981770132 0x71c12740a183b2 0x7fc03c875e8157))) (q (q (w 0x17fc18780ab0046 0x28406481a900ee 0x742f3858d007a 0x7c000804b042a) (w 0x18a402780be80ef 0x16344ed815b00f2 0x85c02d404f803a 0xf5418e83bb015e)) (q (w 0x13c34f86630d02 0x276c31582e105be 0x8c01e8203008e 0x3c4ca88a30132) (w 0x146c10d80770602 0x16e000801f0096 0xcd409286b708a9 0x231a03bc1c700e2)))) (q (q (q (w 0x1d1c35a814d036a 0x2644140407982b6 0xc9a04cc7090d22 0x248c09283db0ca2) (w 0x1d1c02781b50cc2 0x80c31a801d0b1a 0xa043c6404f8132 0x8c027869f0f4a)) (q (w 0x16c000804b00ee 0x26441f6404f803e 0x27a02dc6550dea 0x55c09583d90426) (w 0x88c3d28923069e 0xc3c11d80f113b6 0x157c25f886d08f2 0x4bc37588b703a2))) (q (q (w 0x71c0f880c5022a 0x15942cc821b0096 0xba41078139003a 0x16c0ec82150bce) (w 0x1de027801f0002 0x4ec03c80e10d3d 0x12c03b802303fe 0x82c15a801d0b1a)) (q (w 0x76410a85e705d2 0x13c00f800100b6 0xf9c1f5867880b7 0xcac141840c80ef) (w 0xc3c180800f00ee 0x16c03089db0752 0x174c2f382e9078e 0x400f804f042a))))))) (q (q (q (q (q (q (w 0x1862f3805280b7 0x13c02d8077842a 0x16e0d288a2809f 0x191c30e82fd0d31) (w 0xe7c11d80e10166 0x141c0ff813b001e 0x1d34055803b0046 0x276c187848711a2)) (q (w 0xbcc02d82df008e 0x7c10d84230096 0xf40ec82030c56 0xee000804f06d6) (w 0x193201ec5071145 0x3c1f38679062a 0xcc420685070656 0xf1c01e83a913b6))) (q (q (w 0x174c2f3803b05d2 0x13c1b5801f042a 0x4cc336403b8002 0x7fc09d800f01c2) (w 0x2ac0ec80230a0e 0x11c4ed830f06d6 0x108c025805b0132 0x400f804f0076)) (q (w 0x24ca00fc03b00ee 0x228c4ad8259020e 0x243c0f780750432 0xae001821b0056) (w 0x14ec17c80831145 0x1bec3ba824303de 0x109c116403b8d36 0x3c4518141023a)))) (q (q (q (w 0x174c2cc803b0602 0x1db433f8215003a 0xe0158003121e 0x139c45b8153036d) (w 0xa240a0403b83b2 0x243c01d8301001e 0x1cdc3ba876d0cfe 0x742cc82150ba6)) (q (w 0x82c45682030c56 0xe01586fb0006 0x1bec1b581d901fd 0x400f867f0006) (w 0xe0b580228003 0x8a00fc06f0045 0x65c039402b80d6 0xf60cb81748077))) (q (q (w 0x8a027c1690045 0x1c4011406b8386 0x1c60cb812c80df 0x1ab2039c57f0045) (w 0x1b0c0114075832e 0x1e638e802280ef 0x210a041c94b0045 0x21a40114099832e)) (q (w 0x24e0cb8092813f 0x362050c1970691 0x2401140ab832e 0x2b60cb80d68013) (w 0x8a059c5530045 0xdf401140b98be2 0x1a603480228177 0x8a05fc27d0045))))) (q (q (q (q (w 0x65c09040c18442 0x31e0cb8126818b 0x8a064ca710045 0xee40114087810e) (w 0xce01980228197 0x2882067c3230045 0x26f401140d7832e 0x9613680248047)) (q (w 0x36620c84130995 0x1b8a070c2cf074d 0x87400040e790f2 0x1dbc01b876c81d3) (w 0x3ae0ee8000806f 0x2077c1490001 0x60400040038006 0x35606a800081e3))) (q (q (w 0x2068c0d10001 0x33400040f38462 0x3d61198000819b 0x207fc2370001) (w 0x8e40004107846a 0x1fe03f80008217 0x2027c04f0001 0x594000410f8496)) (q (w 0x44e11780008223 0x208ac8630001 0xa2c000407580ea 0x46e42e80008233) (w 0x204ac0950001 0x22bc000411d8f66 0x48e14880008243 0x2472092c25b0001)))) (q (q (q (w 0xadc00040e981d2 0x20e0418000824f 0x204bc0970001 0x1854000412b857a) (w 0x4be45c8000825b 0x204fc09f0001 0x28400040938126 0x4c617580008143)) (q (w 0x209dc3f10001 0x9340004141890a 0x2960528000828b 0x2056c0ad0001) (w 0x5bc000405d80ba 0x52651d8000828f 0x20a6c50d0001 0x394000414f894e))) (q (q (w 0x54e1e1800081cb 0x20aac8590001 0x1a400040bb8176 0x2fe05f800080d3) (w 0x200dc01b0001 0x16cc00040c5818a 0x566229800082af 0x2063c0c70001)) (q (w 0x22c00040c98192 0xce01980008117 0x2067c0cf0001 0xfc000415b8322) (w 0x2460488000807f 0x22000c07b0001 0x392004c09700e6 0x2cc06480f10372)))))) (q (q (q (q (q (w 0x1fc0a9817d00d6 0x9fc060404f809e 0x7c004406b803e 0x2540ab810b01f6) (w 0x7e49e80828013 0x1ce20c84170a85 0x203dc08b1219 0x604380bb0056)) (q (w 0x18c4069804f0011 0x2603d80d50002 0x724015814b02b1 0x2a41df811b013e) (w 0xe34023823f078e 0x3c00480d506b2 0x1ec06a80010116 0x1ec00081288013))) (q (q (w 0x2fa004c0d50012 0x14e2027c06f019e 0x26b4248813711b2 0x1ee407a80ef0326) (w 0x3f401580a5017e 0x33403c804f003e 0x1ec00180870002 0x57407140018012)) (q (w 0x1bc4b8808b0286 0xc12283e08007 0x1bc073806b12e2 0x17c0a140038116) (w 0xc3c138816d143e 0x22c3f38215008e 0xc061800f1126 0x39c01881350226)))) (q (q (q (w 0x2e403b808b00de 0x4a4004800100d2 0x33c07b40038002 0x409480090006) (w 0xd0c04481988003 0x261b580008007 0x55c091805d0025 0xdaa009c0010046)) (q (w 0x403f801f8066 0x8c00980088047 0x1fc06581028013 0x7c06680d10002) (w 0x232a000c0010012 0x23a004c8d7027a 0xf2009c039031a 0x7540cc8179001a))) (q (q (w 0x4940aa810f0642 0x11cc0ef80fe803f 0x7e43f0402382a2 0x67a015c10d018e) (w 0x164019c2251036 0x544001812c809f 0x1760d081a3036a 0xce402e81510239)) (q (w 0xd202fc10f023e 0x139c43d84cb03b6 0x82c45681d30672 0x4ba01ac2250fa2) (w 0x8447a820d0422 0x20041738035036a 0x111408f82b10416 0x8611287d10d6a))))) (q (q (q (q (w 0x236c1228309004d 0x6640328003028a 0x164062809b01e6 0xac0098130806b) (w 0x4440554013821e 0x1ae07c812280d3 0x1be000803b147d 0x3fc0a78151009d)) (q (w 0x664086803c809f 0x1c01ec0930246 0xec4b7806a80ef 0x1aa03cc1470002) (w 0x261c020407b828e 0x10650f87450cd6 0x1fe00788a30089 0x24a041c051104d))) (q (q (w 0x21e00080d3100a 0x1784020c0410ee9 0x8ec4bc814d0582 0x1bc01d81071182) (w 0x1e40ad807f028e 0x1e4486800100f6 0xac0cc815480df 0x54402980368057)) (q (w 0xac10a85e70246 0xae283806f0002 0x494001815101b5 0x612001c001018a) (w 0x14c07688cb121e 0x179c091806b0092 0x400e8599042a 0x1bc283802b0006)))) (q (q (q (w 0x2d401d80ec8007 0xe0008003001a 0x4091806900d5 0xae00d807e801b) (w 0x360378003001a 0x6c00680ad00fd 0xe000806f0006 0x49c12e80990331)) (q (w 0x35a006c10f02aa 0x34019821500c2 0x3b402c812302a2 0xc0008007016e) (w 0x5541aa812a801b 0x78440140378912 0x232c0d1403b8fd2 0x742f3858d00a6))) (q (q (w 0x141c0068037042a 0xf4076815100b2 0x1400080b70246 0x19fa006c003000e) (w 0xb0402082d30266 0x60c03f88a3074e 0xde00d828d001e 0xec0da80270065)) (q (w 0x6c03f83a708de 0x68a013c03702a2 0x9c091403780c6 0x4001800d000e) (w 0xc0028007007a 0xb5c3b140038002 0x172002c2030c22 0x1cdc32f88cb00c6)))))))) (q (q (q (q (q (q (w 0x2041468055000a 0x742c681ef019a 0xc28380d50002 0x197c4658036800b) (w 0x1b9c0a882e90e6e 0x7bc06880051126 0x742c682150bce 0xc28380d50002)) (q (w 0x235c544873c800b 0xd4062805d00ca 0x85413880c30026 0x37a006c01d0b1a) (w 0x12c006889305d2 0x141c10a85e7000a 0x35406680c30002 0xc06a802b0006))) (q (q (w 0x163402f8a228007 0x3ac00f801d0066 0x56c092815502a2 0x242002c0ed00b2) (w 0xce4511400d859e 0x4e09081510066 0x134330807301b9 0x9e449854b08b2)) (q (w 0x1db42eb80230671 0x80c31a80270eea 0x34009849f03de 0x164002850703de) (w 0x403d80b501da 0xe02002c0031492 0x57c2fb806700a2 0x68a006c12505e6)))) (q (q (q (w 0x3ac02c801f02fe 0x544006814f009e 0xc087812502aa 0x36000801d0b1a) (w 0xf8c18283530705 0x1d40a4809106c2 0x21c04980fb01da 0x4e524800101a6)) (q (w 0x48c2fb80670105 0x7e0018a4900d6 0x288c4ea84a50d69 0x6400481a101ae) (w 0x742c682150bce 0x26449820b056a 0x1acc20282871255 0x11c4ea830f034a))) (q (q (w 0x8e025820b056a 0x1dd43b681c10041 0x16400480230ed2 0x7c05a889301da) (w 0x12c283800d0026 0xc0008a49000a 0x215423c8542800b 0x3f409684730576)) (q (w 0x404082810313ae 0x34407480fb01f2 0xe2004c0d5019a 0x36087812d08da) (w 0x224c10a87fd0a95 0x1c40848199001a 0xa6446f830b0582 0x240368507016e))))) (q (q (q (q (w 0x33406180030002 0x1812004c00501aa 0xebc4ea82870582 0x45407489d70162) (w 0x9c406680d10186 0x3628380d5042a 0x24006806d0d51 0x400280d101aa)) (q (w 0x10f40f740058006 0x200c13c82cd034e 0x112004c01b059e 0x24007842300b6) (w 0x36002801b0006 0x5cc05182c70aa1 0xc6433e8117065a 0x2754507838f070e))) (q (q (w 0x22b41ef821504e2 0x16403e40138416 0x2f4053805705ba 0x10c10682c10b6e) (w 0x2bc1c9838b0756 0x1d6433f832d02e6 0xf7c009869b1196 0x9c42cc88ad0412)) (q (w 0x7410580450b56 0x116400782f3042a 0x4004800d1126 0x2600180050036) (w 0x275413881f30eb1 0xc3418782c1042a 0x38401880291126 0x24003806d148e)))) (q (q (q (w 0x14007801b0006 0x2648c85f6800f 0x24003803d0001 0xfa006c003000a) (w 0x16c023890f0696 0x62009c00f0846 0x21428b84050042 0x6c0238a0f0412)) (q (w 0x3c02582030bbe 0x70401085608033 0x4c00c803f0eda 0x25e402c80d90582) (w 0x1d407681cf029a 0x18ac00d80870126 0x4e410588ad0406 0x1c000804b041e))) (q (q (w 0x3400180050012 0x34002802a801b 0x4003800900ee 0x137a001c0050006) (w 0x1d9c34c867d071e 0x80c1a885df0eb2 0xc06180d51126 0xe002801b001e)) (q (w 0xc1b540058602 0x3f407c886a800f 0xb3c0f6811900da 0xba006c00301aa) (w 0x240064013805a 0x19fc009876c8013 0x3c00d808c801b 0x59c06a80090027)))))) (q (q (q (w 0x3c4518007001a 0x2600080050036 0x2741688a470141 0x4ec0a080d50026) (w 0x3402383c71126 0x6c00788a3000e 0xc0008009000a 0x2001c00b0003)) (q (w 0x44000400584d6 0x2600a8000800f 0x2005c2690001 0x168c00b400d804a) (w 0x1c5416282150b8a 0x1c340068725029a 0x1400080030e32 0x275c1b8400d8016))) (q (q (w 0x1c6410a85e7029a 0x2400180070002 0x32007c00b000a 0x240018007027e) (w 0x22c0078710801b 0x2752006c001001a 0x1c38c814d13ae 0x1400080090006)) (w 0xc3c24340038016 0x800d0006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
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
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h27 h31 h55 h59 h60 h61 h79 h80 h91 h95 h96 h123 h124 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577435 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1332 82),(R Z2461 u16 16),Z3803⟩,⟨(R Z378 u16 16),(R u98 Z1740 98),Z2767,(R Z3934 u76 76)⟩,⟨(R u82 Z901 82),Z1988,(R Z3017 u124 124),Z4059⟩,⟨(R u18 Z1087 18),(R u123 Z2216 123),Z3508,Z4147⟩⟩,⟨⟨(R u1 Z103 1),Z1453,(R u98 (R u82 Z2587 82) 98),Z3837⟩,⟨Z455,Z1796,Z2871,(R Z3956 u78 78)⟩,⟨Z936,Z2040,(R Z3198 u61 61),Z4092⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R (R Z2274 u76 76) u112 112) u124 124),Z3594,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z207 1),Z1508,(R u123 Z2640 123),Z3881⟩,⟨(R Z590 u16 16),Z1852,(R Z2911 u128 128),Z4002⟩,⟨(R u82 Z999 82),Z2106,(R u63 Z3266 63),Z4110⟩,⟨Z1212,(R (R Z2326 u111 111) u125 125),Z3683,Z1212⟩⟩,⟨⟨Z307,(R u34 (R u1 Z1666 1) 34),(R (R Z2721 u55 55) u61 61),(R Z3911 u72 72)⟩,⟨Z681,(R u34 Z1916 34),(R u123 Z2954 123),(R Z4025 u112 112)⟩,⟨Z1051,Z2171,Z3335,Z4128⟩,⟨Z1280,(R (R Z2377 u78 78) u112 112),Z3759,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R u27 Z1363 27) u31 31) u59 59),Z2513,Z3809⟩,⟨(R u1 Z420 1),Z1763,Z2781,(R Z3939 u76 76)⟩,⟨(R u82 Z907 82),(R (R Z2008 u111 111) u119 119),(R (R u123 (R Z3068 u91 91) 123) u124 124),Z4064⟩,⟨(R u82 Z1107 82),(R u60 Z2226 60),Z3540,Z4154⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1473 u31 31) u61 61),Z2610,Z3854⟩,⟨Z512,(R u34 Z1810 34),(R Z2881 u55 55),Z3982⟩,⟨Z962,(R (R Z2063 u72 72) u112 112),Z3220,Z4096⟩,⟨Z1161,Z2294,Z3632,Z1161⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1528 96),(R u60 Z2655 60),Z3885⟩,⟨Z628,Z1880,(R (R Z2933 u59 59) u61 61),Z4008⟩,⟨(R u82 Z1009 82),Z2115,(R u63 Z3272 63),(R Z4115 u112 112)⟩,⟨(R u96 Z1223 96),Z2330,Z3703,(R u96 Z1223 96)⟩⟩,⟨⟨Z342,(R u98 (R u65 Z1692 65) 98),Z2732,(R Z3915 u72 72)⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1936 98),(R u60 Z2968 60),Z4029⟩,⟨Z1063,Z2183,Z3363,(R Z4133 u112 112)⟩,⟨Z1288,(R u63 Z2390 63),Z3763,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1394,Z2541,Z3826⟩,⟨(R u65 Z437 65),Z1777,Z2788,(R Z3945 u78 78)⟩,⟨(R u82 Z914 82),Z2016,(R u60 Z3089 60),Z4082⟩,⟨(R u82 Z1115 82),(R u60 Z2231 60),Z3574,Z4159⟩⟩,⟨⟨(R u65 Z129 65),Z1490,(R (R Z2620 u55 55) u59 59),Z3861⟩,⟨(R u27 Z532 27),(R u98 Z1828 98),Z2897,Z3993⟩,⟨Z970,Z2086,(R (R Z3224 u125 125) u128 128),Z4102⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2301 u61 61),Z3642,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1539 96),Z2680,(R Z3899 u72 72)⟩,⟨(R u79 Z658 79),Z1893,(R u123 Z2940 123),Z4012⟩,⟨Z1023,(R u34 Z2134 34),Z3320,Z4119⟩,⟨(R u27 Z1236 27),Z2339,Z3719,(R u27 Z1236 27)⟩⟩,⟨⟨(R u79 Z346 79),(R u34 (R Z1729 u2 2) 34),(R (R Z2747 u119 119) u125 125),(R Z3922 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),Z2990,Z4051⟩,⟨Z1070,(R Z2194 u59 59),Z3432,(R Z4137 u112 112)⟩,⟨(R u18 Z1306 18),Z2436,Z3784,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨Z88,(R u60 Z1414 60),(R u34 (R u18 Z2561 18) 34),Z3830⟩,⟨(R u65 Z447 65),Z1790,Z2802,(R Z3951 u78 78)⟩,⟨Z924,Z2026,(R u60 (R Z3096 u59 59) 60),(R Z4086 u112 112)⟩,⟨Z1132,Z2236,Z3579,Z4166⟩⟩,⟨⟨Z158,(R (R Z1499 u95 95) u125 125),(R u123 Z2629 123),Z3875⟩,⟨(R (R Z562 u76 76) u91 91),(R u98 Z1838 98),(R (R Z2906 u119 119) u128 128),Z3997⟩,⟨(R u18 Z986 18),Z2096,(R Z3228 u125 125),Z4106⟩,⟨Z1188,Z2311,Z3661,Z1188⟩⟩,⟨⟨Z300,(R u96 (R u80 Z1646 80) 96),Z2700,(R Z3906 u72 72)⟩,⟨Z664,Z1901,Z2947,Z4021⟩,⟨Z1037,(R u98 Z2154 98),Z3327,(R Z4124 u112 112)⟩,⟨(R u27 Z1248 27),Z2344,Z3735,(R u27 Z1248 27)⟩⟩,⟨⟨Z363,(R u98 Z1735 98),Z2753,(R Z3928 u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1981 u55 55),(R Z3012 u124 124),Z4055⟩,⟨Z1075,(R u123 Z2204 123),Z3488,Z4143⟩,⟨(R u82 Z1323 82),(R Z2457 u16 16),Z3791,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1337,Z2488,Z3805⟩,⟨Z406,(R u98 Z1742 98),Z2768,(R Z3935 u76 76)⟩,⟨(R u82 Z902 82),Z1991,(R u127 (R u123 Z3055 123) 127),Z4060⟩,⟨(R u18 Z1089 18),(R Z2218 u111 111),Z3536,Z4148⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1469 u31 31) u61 61),Z2594,Z3839⟩,⟨Z460,Z1799,Z2872,(R Z3957 u78 78)⟩,⟨Z949,Z2043,(R Z3199 u61 61),Z4093⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R (R Z2275 u76 76) u112 112) u124 124),Z3596,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z212 1),Z1510,(R Z2643 u119 119),Z3882⟩,⟨Z618,Z1862,Z2912,Z4004⟩,⟨(R u82 Z1000 82),Z2109,(R u63 Z3267 63),Z4111⟩,⟨(R u96 Z1213 96),(R Z2327 u125 125),Z3684,(R u96 Z1213 96)⟩⟩,⟨⟨Z310,(R u34 (R u1 Z1668 1) 34),(R (R Z2722 u55 55) u61 61),(R Z3912 u72 72)⟩,⟨Z690,(R u34 Z1917 34),(R Z2963 u125 125),Z4026⟩,⟨Z1053,Z2174,Z3337,Z4129⟩,⟨(R Z1282 u91 91),(R (R Z2381 u78 78) u112 112),Z3760,(R Z1282 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R u27 Z1364 27) u31 31) u59 59),Z2537,Z3813⟩,⟨(R u1 Z421 1),Z1766,Z2782,(R Z3941 u78 78)⟩,⟨(R u82 Z909 82),(R (R Z2009 u111 111) u119 119),(R u60 Z3084 60),Z4079⟩,⟨(R u82 Z1108 82),Z2227,Z3542,Z4155⟩⟩,⟨⟨(R u65 Z126 65),Z1478,(R (R Z2615 u55 55) u59 59),Z3858⟩,⟨(R u27 Z515 27),(R u34 Z1811 34),(R Z2883 u55 55),Z3985⟩,⟨(R Z964 u91 91),Z2064,Z3221,Z4097⟩,⟨Z1167,(R Z2297 u61 61),Z3635,Z1167⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1530 96),(R u60 Z2656 60),Z3886⟩,⟨Z638,Z1881,(R (R Z2934 u59 59) u61 61),Z4009⟩,⟨(R u82 Z1010 82),(R u34 Z2119 34),Z3317,Z4116⟩,⟨(R u96 Z1226 96),Z2331,Z3704,(R u96 Z1226 96)⟩⟩,⟨⟨(R u79 Z343 79),(R u98 (R u65 Z1694 65) 98),Z2733,(R Z3917 u72 72)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1937 98),(R u60 Z2969 60),Z4030⟩,⟨Z1064,Z2188,Z3397,(R Z4134 u112 112)⟩,⟨(R u18 Z1297 18),(R u63 Z2394 63),Z3764,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u60 (R u27 Z1398 27) 60),(R u34 (R u18 Z2551 18) 34),Z3827⟩,⟨(R u65 Z441 65),Z1778,Z2793,(R Z3948 u78 78)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2019,(R u60 (R Z3092 u59 59) 60),Z4083⟩,⟨(R u82 Z1120 82),Z2232,Z3575,Z4161⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1495 u95 95) u125 125),(R u123 Z2622 123),Z3866⟩,⟨(R Z534 u15 15),(R u98 Z1829 98),Z2898,Z3994⟩,⟨(R u18 Z974 18),Z2088,(R (R Z3225 u125 125) u128 128),Z4103⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2302 u61 61),Z3644,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z249,(R u96 Z1541 96),(R Z2695 u124 124),(R Z3900 u72 72)⟩,⟨(R u79 Z659 79),Z1894,(R u123 Z2941 123),Z4016⟩,⟨Z1025,(R u98 Z2145 98),Z3323,Z4120⟩,⟨(R u27 Z1239 27),Z2341,Z3722,(R u27 Z1239 27)⟩⟩,⟨⟨(R Z349 u72 72),(R u98 Z1730 98),(R (R Z2748 u119 119) u125 125),(R Z3924 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1958,Z2997,Z4052⟩,⟨Z1071,(R Z2195 u59 59),Z3434,(R Z4138 u112 112)⟩,⟨(R u18 Z1308 18),Z2437,Z3786,(R u18 Z1308 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z1444 u76 76) u91 91) u124 124),(R u98 (R u82 Z2577 82) 98),Z3831⟩,⟨(R u65 Z449 65),Z1791,Z2804,(R (R Z3952 u78 78) u112 112)⟩,⟨(R u27 Z926 27),Z2028,Z3177,Z4088⟩,⟨Z1135,(R u60 Z2240 60),Z3589,Z1135⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z1500,Z2630,Z3876⟩,⟨Z574,(R u98 Z1839 98),(R (R Z2907 u119 119) u128 128),Z3998⟩,⟨Z995,Z2097,(R u63 Z3235 63),Z4107⟩,⟨Z1189,Z2320,Z3670,Z1189⟩⟩,⟨⟨Z303,(R u96 (R u80 Z1649 80) 96),Z2706,(R Z3907 u72 72)⟩,⟨(R Z669 u78 78),Z1903,Z2948,Z4022⟩,⟨Z1038,(R u98 Z2157 98),Z3328,Z4125⟩,⟨(R u27 Z1251 27),Z2345,Z3739,(R u27 Z1251 27)⟩⟩,⟨⟨Z372,(R u98 Z1736 98),Z2755,(R Z3929 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1982 u55 55),(R Z3013 u124 124),(R Z4056 u112 112)⟩,⟨Z1076,(R u123 Z2206 123),Z3489,Z4144⟩,⟨(R u82 Z1325 82),(R Z2458 u16 16),Z3792,(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u27 Z1343 27),Z2499,Z3806⟩,⟨(R u1 Z415 1),(R u98 (R Z1745 u66 66) 98),Z2776,(R Z3936 u76 76)⟩,⟨(R u82 Z903 82),Z1997,(R u127 (R u123 Z3056 123) 127),Z4061⟩,⟨(R u18 Z1094 18),Z2223,Z3538,Z4152⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1470 u31 31) u61 61),Z2598,Z3841⟩,⟨Z471,(R u34 Z1800 34),Z2878,(R Z3958 u78 78)⟩,⟨Z950,(R (R Z2059 u72 72) u112 112),(R Z3200 u61 61),Z4094⟩,⟨Z1156,Z2276,Z3613,Z1156⟩⟩,⟨⟨Z218,Z1519,Z2647,Z3883⟩,⟨Z624,Z1866,Z2920,Z4006⟩,⟨(R u82 Z1007 82),Z2112,(R u63 (R u60 Z3269 60) 63),Z4113⟩,⟨Z1215,(R (R Z2328 u111 111) u125 125),Z3686,Z1215⟩⟩,⟨⟨(R u79 Z340 79),(R u34 (R u1 Z1669 1) 34),(R (R Z2724 u55 55) u61 61),(R Z3913 u72 72)⟩,⟨(R Z692 u16 16),(R u34 Z1922 34),Z2965,Z4027⟩,⟨Z1057,Z2177,Z3339,Z4130⟩,⟨(R Z1283 u91 91),(R u63 Z2385 63),Z3761,(R Z1283 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R u27 Z1366 27) u31 31) u59 59),Z2538,Z3816⟩,⟨(R u1 Z423 1),Z1768,Z2783,(R Z3942 u78 78)⟩,⟨(R u82 Z910 82),(R (R Z2010 u111 111) u119 119),(R u60 Z3085 60),Z4080⟩,⟨(R u82 Z1109 82),(R u60 Z2229 60),Z3543,Z4157⟩⟩,⟨⟨(R u65 Z127 65),Z1479,(R (R Z2616 u55 55) u59 59),Z3859⟩,⟨(R u27 Z520 27),(R u34 Z1815 34),(R Z2884 u55 55),Z3986⟩,⟨(R Z965 u91 91),Z2076,Z3222,Z4098⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2299 u61 61),Z3639,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1533,Z2670,(R (R Z3895 u72 72) u76 76)⟩,⟨(R u79 Z656 79),Z1886,(R (R Z2935 u59 59) u61 61),Z4010⟩,⟨(R u82 Z1011 82),(R u34 Z2125 34),Z3318,Z4117⟩,⟨(R Z1231 u72 72),Z2332,Z3716,(R Z1231 u72 72)⟩⟩,⟨⟨(R u79 Z344 79),(R u98 (R u65 Z1695 65) 98),Z2736,(R (R Z3918 u76 76) u78 78)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1942 98),Z2972,Z4031⟩,⟨Z1065,(R Z2191 u59 59),Z3427,(R Z4135 u112 112)⟩,⟨(R u18 Z1299 18),(R u63 Z2396 63),Z3773,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u60 (R u27 Z1403 27) 60),(R u34 (R u18 Z2557 18) 34),Z3828⟩,⟨(R u65 Z443 65),Z1779,Z2794,(R Z3949 u78 78)⟩,⟨Z917,Z2020,(R u60 (R Z3093 u59 59) 60),Z4084⟩,⟨Z1126,(R u60 Z2233 60),Z3577,Z4162⟩⟩,⟨⟨Z139,(R (R Z1496 u95 95) u125 125),Z2624,Z3873⟩,⟨(R u79 Z551 79),(R u98 Z1836 98),Z2901,Z3995⟩,⟨(R u18 Z981 18),Z2089,(R (R Z3226 u125 125) u128 128),Z4104⟩,⟨Z1182,Z2307,Z3647,Z1182⟩⟩,⟨⟨Z261,(R Z1551 u78 78),(R Z2697 u124 124),(R Z3902 u72 72)⟩,⟨(R u79 Z660 79),Z1898,(R u123 Z2942 123),Z4018⟩,⟨Z1027,(R u98 Z2148 98),Z3324,Z4121⟩,⟨Z1242,Z2342,Z3724,Z1242⟩⟩,⟨⟨Z356,(R u98 Z1731 98),(R (R Z2750 u119 119) u125 125),(R Z3926 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1969,Z2998,Z4053⟩,⟨Z1072,(R Z2196 u59 59),Z3437,(R Z4140 u112 112)⟩,⟨(R u82 Z1316 82),Z2446,Z3787,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1447,(R u98 (R u82 Z2583 82) 98),Z3833⟩,⟨(R u65 Z450 65),Z1794,Z2805,(R Z3954 u78 78)⟩,⟨(R u27 Z934 27),Z2029,Z3195,Z4090⟩,⟨(R (R Z1151 u31 31) u55 55),(R u60 Z2242 60),Z3591,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z1506,(R u123 Z2634 123),Z3877⟩,⟨Z585,(R u98 Z1840 98),(R (R Z2909 u119 119) u128 128),(R Z3999 u112 112)⟩,⟨(R u82 Z997 82),Z2102,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4108⟩,⟨Z1192,(R (R Z2323 u111 111) u125 125),Z3680,Z1192⟩⟩,⟨⟨Z304,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2707,(R Z3908 u72 72)⟩,⟨Z677,(R u34 Z1906 34),(R u123 Z2952 123),Z4023⟩,⟨Z1039,(R u98 Z2160 98),Z3331,Z4126⟩,⟨Z1267,Z2361,Z3756,Z1267⟩⟩,⟨⟨(R Z375 u16 16),(R u98 Z1737 98),Z2756,(R Z3930 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1983 u55 55),(R Z3015 u124 124),Z4057⟩,⟨(R u18 Z1077 18),(R u123 Z2210 123),Z3495,Z4145⟩,⟨(R u82 Z1328 82),(R Z2459 u16 16),Z3794,(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u27 Z1344 27),Z2511,Z3808⟩,⟨(R u1 Z417 1),Z1746,Z2778,(R Z3937 u76 76)⟩,⟨(R u82 Z906 82),(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3061 123) 127),Z4062⟩,⟨(R u82 Z1103 82),Z2224,Z3539,Z4153⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1471 u31 31) u61 61),Z2604,Z3848⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R u34 Z1802 34),(R Z2880 u55 55),(R Z3960 u78 78)⟩,⟨Z953,(R (R Z2061 u72 72) u112 112),(R Z3201 u61 61),Z4095⟩,⟨Z1158,Z2280,Z3620,Z1158⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1527 96),(R u60 Z2652 60),Z3884⟩,⟨Z626,Z1875,Z2922,Z4007⟩,⟨(R u82 Z1008 82),Z2114,(R u63 (R u60 Z3270 60) 63),Z4114⟩,⟨(R u96 Z1217 96),Z2329,Z3697,(R u96 Z1217 96)⟩⟩,⟨⟨(R u79 Z341 79),(R u98 (R u65 Z1689 65) 98),(R (R Z2726 u55 55) u61 61),(R Z3914 u72 72)⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1932 98),(R u60 Z2966 60),Z4028⟩,⟨Z1058,Z2179,Z3341,Z4132⟩,⟨(R Z1285 u91 91),(R u63 Z2388 63),Z3762,(R Z1285 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R u27 Z1367 27) u31 31) u59 59),Z2539,Z3823⟩,⟨(R u1 Z426 1),Z1769,Z2787,(R Z3943 u78 78)⟩,⟨(R u82 Z912 82),Z2011,(R u60 Z3086 60),Z4081⟩,⟨(R u82 Z1113 82),Z2230,Z3572,Z4158⟩⟩,⟨⟨(R u65 Z128 65),Z1481,(R (R Z2619 u55 55) u59 59),Z3860⟩,⟨(R u27 Z522 27),(R u98 Z1826 98),Z2885,Z3992⟩,⟨(R Z967 u91 91),Z2083,Z3223,Z4101⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2300 u61 61),Z3641,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1535,Z2679,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u79 Z657 79),Z1892,(R (R Z2938 u59 59) u61 61),Z4011⟩,⟨Z1021,(R u34 Z2128 34),Z3319,Z4118⟩,⟨Z1235,Z2333,Z3718,Z1235⟩⟩,⟨⟨Z345,(R u34 Z1719 34),Z2745,(R Z3921 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),(R u60 Z2978 60),Z4033⟩,⟨Z1069,(R Z2193 u59 59),Z3428,(R Z4136 u112 112)⟩,⟨(R u18 Z1303 18),(R u63 Z2399 63),Z3774,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u60 (R u27 Z1404 27) 60),(R u34 (R u18 Z2560 18) 34),Z3829⟩,⟨(R u65 Z446 65),Z1781,Z2800,(R Z3950 u78 78)⟩,⟨(R u27 Z922 27),Z2021,(R u60 (R Z3094 u59 59) 60),(R Z4085 u112 112)⟩,⟨Z1129,(R u60 Z2235 60),Z3578,Z4164⟩⟩,⟨⟨Z146,(R (R Z1497 u95 95) u125 125),(R u123 Z2628 123),Z3874⟩,⟨(R u79 Z556 79),(R u98 Z1837 98),Z2904,Z3996⟩,⟨(R u18 Z983 18),Z2091,(R (R Z3227 u125 125) u128 128),(R Z4105 u112 112)⟩,⟨Z1185,Z2309,Z3651,Z1185⟩⟩,⟨⟨Z262,(R u96 (R u80 Z1644 80) 96),(R Z2699 u124 124),(R Z3905 u72 72)⟩,⟨Z663,Z1900,Z2946,Z4020⟩,⟨Z1032,(R u98 Z2151 98),Z3325,Z4123⟩,⟨(R u27 Z1247 27),Z2343,Z3733,(R u27 Z1247 27)⟩⟩,⟨⟨Z359,(R u98 Z1732 98),(R (R Z2752 u119 119) u125 125),(R Z3927 u76 76)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1979 u55 55),Z3010,Z4054⟩,⟨Z1074,(R u123 Z2199 123),Z3451,Z4142⟩,⟨(R u82 Z1319 82),Z2456,Z3789,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1452,(R u98 (R u82 Z2586 82) 98),Z3835⟩,⟨(R u65 Z452 65),Z1795,Z2859,(R Z3955 u78 78)⟩,⟨(R u27 Z935 27),Z2031,Z3196,Z4091⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R Z2272 u76 76) u112 112) u124 124),Z3593,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),Z1507,(R u123 Z2635 123),Z3880⟩,⟨(R Z588 u16 16),Z1850,(R (R Z2910 u119 119) u128 128),(R Z4000 u112 112)⟩,⟨(R u82 Z998 82),Z2103,(R u63 (R u60 Z3265 60) 63),Z4109⟩,⟨(R u96 Z1210 96),(R (R Z2325 u111 111) u125 125),Z3682,(R u96 Z1210 96)⟩⟩,⟨⟨Z306,(R u34 (R u1 Z1663 1) 34),Z2710,(R (R Z3909 u72 72) u112 112)⟩,⟨Z678,(R u34 Z1910 34),(R u123 Z2953 123),Z4024⟩,⟨Z1043,Z2170,Z3333,Z4127⟩,⟨Z1268,Z2363,Z3758,Z1268⟩⟩,⟨⟨(R Z377 u16 16),(R u98 Z1739 98),Z2757,(R (R Z3931 u76 76) u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1984 u55 55),Z3016,Z4058⟩,⟨(R u18 Z1081 18),(R u123 Z2212 123),Z3496,Z4146⟩,⟨(R u82 Z1329 82),(R Z2460 u16 16),Z3801,(R u82 Z1329 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
