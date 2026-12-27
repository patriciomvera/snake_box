import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2076050 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 133602945163411) (lf 1080992019110232232) (lf 1523770)) (node (lf 936845489248239752) (lf 103366643826842) (lf 13724936103172250435636) (lf 936845489248239752)) (node (lf 12550627475) (lf 14832738445) (lf 3260709) (lf 12550627475)) (node (lf 129204361732267) (lf 6241804363) (lf 3441003) (lf 129204361732267))) (node (node (lf 13355901063) (lf 12685058197) (lf 68727060930637) (lf 138553901154406)) (node (lf 7748434236364146507923) (lf 1135011022429913260) (lf 13872528070710125199448) (lf 7748434236364146507923)) (node (lf 18143888220177) (lf 7583965257) (lf 3391803) (lf 18143888220177)) (node (lf 12684992683) (lf 121510263619740) (lf 3506547) (lf 12684992683))) (node (node (lf 10403045515) (lf 101167352135846) (lf 62129722695729) (lf 10403045515)) (node (lf 10268893331) (lf 15436677319) (lf 14020102025498287898684) (lf 10268893331)) (node (lf 96218610196615) (lf 7852433491) (lf 3490127) (lf 96218610196615)) (node (lf 97318524477583) (lf 15705358563) (lf 3383707) (lf 97318524477583))) (node (node (lf 1140973575) (lf 136901614280857) (lf 1666395090623021106) (lf 1140973575)) (node (lf 972878684850667656) (lf 7181279307) (lf 3195139) (lf 972878684850667656)) (node (lf 12416524455) (lf 188022394503190) (lf 3473761) (lf 12416524455)) (node (lf 132503030833297) (lf 66528037642343) (lf 138548666662936) (lf 132503030833297)))) (node (node (node (lf 9799024774) (lf 1089973376486105234) (lf 1630362445917470794) (lf 133053390143546)) (node (lf 3422773267) (lf 68723570860085) (lf 139104664576213) (lf 3422773267)) (node (lf 85837127663781805736280076) (lf 5033746447) (lf 3162411) (lf 85837127663781805736280076)) (node (lf 102816082649227) (lf 190221015138330) (lf 3342701) (lf 102816082649227))) (node (node (lf 92919001325703) (lf 1499191) (lf 132507057873069) (lf 136355548954736)) (node (lf 99516071190675) (lf 4228309039) (lf 136905641238745) (lf 99516071190675)) (node (lf 1297054836503805968) (lf 131955422757064) (lf 3522875) (lf 1297054836503805968)) (node (lf 11879686285) (lf 8657772625) (lf 3375481) (lf 11879686285))) (node (node (lf 13624369291) (lf 1515577) (lf 132507057856689) (lf 13624369291)) (node (lf 100615582834823) (lf 14027399367) (lf 139104597278908) (lf 100615582834823)) (node (lf 100617059360903) (lf 14295916693) (lf 3473751) (lf 100617059360903)) (node (lf 96768768655502) (lf 1612345848116297798) (lf 3506559) (lf 96768768655502))) (node (node (lf 9731956875) (lf 1116994424494424216) (lf 134156727894226) (lf 9731956875)) (node (lf 1946378259) (lf 7181262859) (lf 3350935) (lf 1946378259)) (node (lf 11879653513) (lf 729161) (lf 3162467) (lf 11879653513)) (node (lf 1466419) (lf 66528037642313) (lf 126454307012636) (lf 1466419)))) (node (node (node (lf 2617434119) (lf 7852171285) (lf 130307900334251) (lf 1917034)) (node (lf 12013707411) (lf 103916399665309) (lf 139104933028021) (lf 12013707411)) (node (lf 990878240020267148) (lf 183623408467982) (lf 3309875) (lf 990878240020267148)) (node (lf 837765199746654346) (lf 1024093) (lf 3441009) (lf 837765199746654346))) (node (node (lf 900812294115631238) (lf 11437260579666835947542) (lf 139104396091597) (lf 900812294115631238)) (node (lf 954862087519248530) (lf 1745101) (lf 136905574121656) (lf 954862087519248530)) (node (lf 1482925) (lf 7718215763) (lf 3547567) (lf 1482925)) (node (lf 1433647) (lf 1585337443753263136) (lf 3506553) (lf 1433647))) (node (node (lf 86321394720907) (lf 66524279136281) (lf 1085497268139327664) (lf 86321394720907)) (node (lf 1253401) (lf 14564335817) (lf 25636634686) (lf 1253401)) (node (lf 819750800968704134) (lf 16443482325) (lf 3391835) (lf 819750800968704134)) (node (lf 62125695688745) (lf 128108608643239) (lf 1179664) (lf 62125695688745))) (node (node (lf 11745239183) (lf 11584834534455804051498) (lf 133605831098546) (lf 11745239183)) (node (lf 3959644179) (lf 7315497035) (lf 3547567) (lf 3959644179)) (node (lf 15637749897) (lf 8120901705) (lf 3408231) (lf 15637749897)) (node (lf 102816619602099) (lf 136905372803303) (lf 138548935098396) (lf 102816619602099)))) (node (node (node (lf 10134610055) (lf 16443154611) (lf 129207784521898) (lf 2064508)) (node (lf 14161207443) (lf 139100906021021) (lf 1117027414004367540) (lf 14161207443)) (node (lf 1269911) (lf 925777) (lf 3473719) (lf 1269911)) (node (lf 7315234859) (lf 8389369885) (lf 3359091) (lf 7315234859))) (node (node (lf 5033287691) (lf 101717107957911) (lf 1080994218401956012) (lf 5033287691)) (node (lf 3691192343) (lf 6912811079) (lf 2072701) (lf 3691192343)) (node (lf 56628540203047) (lf 133604958691475) (lf 3359055) (lf 56628540203047)) (node (lf 11142112670088899641358) (lf 63229100089443) (lf 3391869) (lf 11142112670088899641358))) (node (node (lf 112710479126669) (lf 136901614297269) (lf 64329148555347) (lf 112710479126669)) (node (lf 119307280507017) (lf 14564270217) (lf 1056889) (lf 119307280507017)) (node (lf 7046766631) (lf 5973368855) (lf 3318163) (lf 7046766631)) (node (lf 132503030849709) (lf 1044962122311188646) (lf 1245208) (lf 132503030849709))) (node (node (lf 97316510998665) (lf 103916399648939) (lf 66528306159669) (lf 97316510998665)) (node (lf 10537361547) (lf 14832771277) (lf 3211543) (lf 10537361547)) (node (lf 58827026554891) (lf 136354006204616) (lf 3539303) (lf 58827026554891)) (node (lf 133603213615283) (lf 136904835915945) (lf 126456051843126) (lf 133603213615283))))) (node (node (node (node (lf 1138823) (lf 133603213598867) (lf 1117020816129196200) (lf 126456320278586)) (node (lf 1204243) (lf 103366643761306) (lf 139104933028083) (lf 1204243)) (node (lf 12550627467) (lf 15906480269) (lf 3309861) (lf 12550627467)) (node (lf 102815948431499) (lf 190221686292554) (lf 3457387) (lf 102815948431499))) (node (node (lf 13356032135) (lf 16443220149) (lf 13429788193594314162220) (lf 131957099724906)) (node (lf 15944596496403) (lf 1135011022027194524) (lf 13872528070710125199416) (lf 15944596496403)) (node (lf 2214830105) (lf 7583965201) (lf 3440955) (lf 2214830105)) (node (lf 11611234445) (lf 6241853521) (lf 3539315) (lf 11611234445))) (node (node (lf 11476787339) (lf 101167352135830) (lf 13577380161132188991568) (lf 11476787339)) (node (lf 100615582834835) (lf 13423403142) (lf 139104664395965) (lf 100615582834835)) (node (lf 127005338443943) (lf 14564368595) (lf 3359063) (lf 127005338443943)) (node (lf 96218744414351) (lf 16242229475) (lf 3408255) (lf 96218744414351))) (node (node (lf 3154255887) (lf 136901614182553) (lf 134706483716275) (lf 3154255887)) (node (lf 972878684850651272) (lf 876619) (lf 3227907) (lf 972878684850651272)) (node (lf 11342766217) (lf 188021991850006) (lf 3490145) (lf 11342766217)) (node (lf 132503030800529) (lf 62129454243913) (lf 100066027552796) (lf 132503030800529)))) (node (node (node (lf 1105927) (lf 1482805) (lf 1630362445917470762) (lf 136351925076026)) (node (lf 5570256915) (lf 68723570860077) (lf 139104664576181) (lf 5570256915)) (node (lf 121506572230805) (lf 183623811153990) (lf 3457327) (lf 121506572230805)) (node (lf 129205167055019) (lf 1810525) (lf 3285391) (lf 129205167055019))) (node (node (lf 92919001391241) (lf 34638307680279) (lf 139104127639757) (lf 138554572243056)) (node (lf 99516339658901) (lf 178126521466952) (lf 136905641238713) (lf 99516339658901)) (node (lf 160532187676712) (lf 114912656949392) (lf 3277117) (lf 160532187676712)) (node (lf 15906250925) (lf 1585337443753328720) (lf 3408249) (lf 15906250925))) (node (node (lf 13624500363) (lf 31339772813337) (lf 132506789224625) (lf 13624500363)) (node (lf 12282159251) (lf 14564270279) (lf 139104060407996) (lf 12282159251)) (node (lf 127005875364007) (lf 14832836821) (lf 3490135) (lf 127005875364007)) (node (lf 96218677297294) (lf 1612345848116297766) (lf 3539327) (lf 96218677297294))) (node (node (lf 96216999387275) (lf 1531963) (lf 134156727894194) (lf 96216999387275)) (node (lf 32437539397643) (lf 15705145547) (lf 3449251) (lf 32437539397643)) (node (lf 15637815465) (lf 991321) (lf 3309923) (lf 15637815465)) (node (lf 32439284441139) (lf 66528037642281) (lf 128653330300956) (lf 32439284441139)))) (node (node (node (lf 9597689991) (lf 12416622771) (lf 129758144512202) (lf 1966192)) (node (lf 14161191059) (lf 139100906021045) (lf 136905641074869) (lf 14161191059)) (node (lf 990895282651873428) (lf 1712209) (lf 3359031) (lf 990895282651873428)) (node (lf 1053937981860438154) (lf 761885) (lf 3457393) (lf 1053937981860438154))) (node (node (lf 900812294652502150) (lf 11437260579666835849238) (lf 139104396091565) (lf 900812294652502150)) (node (lf 1237015) (lf 14228750536) (lf 136905573990584) (lf 1237015)) (node (lf 12081004712) (lf 942163) (lf 3178821) (lf 12081004712)) (node (lf 26941189349391) (lf 1585337443484827680) (lf 3187075) (lf 26941189349391))) (node (node (lf 112709673787531) (lf 66524279119897) (lf 132506990543024) (lf 112709673787531)) (node (lf 31338296188951) (lf 15638077641) (lf 8658067577) (lf 31338296188951)) (node (lf 1035923583082487942) (lf 14832803989) (lf 3440987) (lf 1035923583082487942)) (node (lf 62125695688721) (lf 128108608413863) (lf 131951059927056) (lf 62125695688721))) (node (node (lf 11745222795) (lf 11584834534455804051482) (lf 2007157) (lf 11745222795)) (node (lf 3959644171) (lf 14027432139) (lf 3383707) (lf 3959644171)) (node (lf 8560118009301034123400) (lf 8120901657) (lf 3424615) (lf 8560118009301034123400)) (node (lf 100617462112403) (lf 132506789404873) (lf 1425454) (lf 100617462112403)))) (node (node (node (lf 11208351879) (lf 12685090997) (lf 1941613) (lf 128658296356966)) (node (lf 12013756563) (lf 139100905971869) (lf 1135041812513849524) (lf 12013756563)) (node (lf 1269903) (lf 663569) (lf 3506487) (lf 1269903)) (node (lf 7315267629) (lf 139103053717661) (lf 3391859) (lf 7315267629))) (node (node (lf 2885902347) (lf 101717107859607) (lf 1135037413930401964) (lf 2885902347)) (node (lf 3691175955) (lf 843847) (lf 14020102025498824900700) (lf 3691175955)) (node (lf 56628540137479) (lf 16242082003) (lf 3408207) (lf 56628540137479)) (node (lf 11142112669538808283150) (lf 194621209362531) (lf 3416479) (lf 11142112669538808283150))) (node (node (lf 918828891648401546) (lf 101717107875993) (lf 1666395641519816786) (lf 918828891648401546)) (node (lf 828746454143238280) (lf 15638012041) (lf 1056881) (lf 828746454143238280)) (node (lf 7046832169) (lf 5973270551) (lf 3375457) (lf 7046832169)) (node (lf 97318524493969) (lf 127558852591782) (lf 126454038577176) (lf 97318524493969))) (node (node (lf 792713258540826760) (lf 103916399583387) (lf 68727329415253) (lf 792713258540826760)) (node (lf 12550643867) (lf 15906513101) (lf 3244315) (lf 12550643867)) (node (lf 10994520702001000833034) (lf 119311240331416) (lf 3309929) (lf 10994520702001000833034)) (node (lf 133602810945683) (lf 136905372803273) (lf 128655075131446) (lf 133602810945683))))) (node (node (node (node (lf 1204359) (lf 837769598330101906) (lf 1117024664621220008) (lf 128655343566906)) (node (lf 1812127763) (lf 102816283967642) (lf 136905641320661) (lf 1812127763)) (node (lf 837755303000948874) (lf 5436432455) (lf 3326245) (lf 837755303000948874)) (node (lf 129205167038635) (lf 190221686292506) (lf 3506539) (lf 129205167038635))) (node (node (lf 7305658333200028598407) (lf 16443154581) (lf 139104396091627) (lf 136355146301546)) (node (lf 10182981059645284720658) (lf 4228341815) (lf 13872528070710125068344) (lf 10182981059645284720658)) (node (lf 2214830097) (lf 132505178579089) (lf 3473723) (lf 2214830097)) (node (lf 15906218155) (lf 6241853473) (lf 3309941) (lf 15906218155))) (node (node (lf 13624270987) (lf 101167352037526) (lf 13577380161132188794928) (lf 13624270987)) (node (lf 10268893319) (lf 1646665) (lf 139104597410012) (lf 10268893319)) (node (lf 100616656707719) (lf 14832804051) (lf 3408215) (lf 100616656707719)) (node (lf 96768768688294) (lf 16242262243) (lf 3441023) (lf 96768768688294))) (node (node (lf 3154239499) (lf 833265998702641304) (lf 134706483585203) (lf 3154239499)) (node (lf 1269787) (lf 614411) (lf 3293443) (lf 1269787)) (node (lf 15637749927) (lf 1777753) (lf 3514795) (lf 15637749927)) (node (lf 797232803100295312) (lf 62129454243881) (lf 102265050841116) (lf 797232803100295312)))) (node (node (node (lf 1543626759) (lf 4094074931) (lf 1630362445917274154) (lf 138550948364346)) (node (lf 10134659219) (lf 68723570860061) (lf 134706483601589) (lf 10134659219)) (node (lf 103914386137229) (lf 183623811153934) (lf 3522863) (lf 103914386137229)) (node (lf 129204361715851) (lf 761941) (lf 3375473) (lf 129204361715851))) (node (node (lf 110511187435657) (lf 34638307581975) (lf 139104127639725) (lf 138555109113976)) (node (lf 117110136316053) (lf 1679561) (lf 136905641107641) (lf 117110136316053)) (node (lf 1417385) (lf 1728595) (lf 3326269) (lf 1417385)) (node (lf 12684992653) (lf 1585317652275527712) (lf 3424633) (lf 12684992653))) (node (node (lf 7453250302387237781643) (lf 31339772715033) (lf 132506990739664) (lf 7453250302387237781643)) (node (lf 12282159239) (lf 15638012103) (lf 1139544861982818492) (lf 12282159239)) (node (lf 127005338427527) (lf 16443449557) (lf 3539287) (lf 127005338427527)) (node (lf 1450033) (lf 1612345848116068390) (lf 85771570872336) (lf 1450033))) (node (node (lf 9731956871) (lf 33539064487979) (lf 134156727763122) (lf 9731956871)) (node (lf 1946378251) (lf 13691871370) (lf 3482023) (lf 1946378251)) (node (lf 12416524425) (lf 729113) (lf 3342691) (lf 12416524425)) (node (lf 63225878470707) (lf 13282196222757367775272) (lf 131951865233436) (lf 63225878470707)))) (node (node (node (lf 11208302727) (lf 12685058227) (lf 129758144512170) (lf 1982578)) (node (lf 10403111059) (lf 103916399599773) (lf 139104664330421) (lf 10403111059)) (node (lf 990895282651873420) (lf 663629) (lf 3408183) (lf 990895282651873420)) (node (lf 1053944578930204810) (lf 8389369885) (lf 3482023) (lf 1053944578930204810))) (node (node (lf 1138699) (lf 11437260579116744491030) (lf 132507057627309) (lf 1138699)) (node (lf 1677910035) (lf 1630279) (lf 1121530463204868280) (lf 1677910035)) (node (lf 1368103) (lf 679955) (lf 3293509) (lf 1368103)) (node (lf 11142112670088899674150) (lf 12987084339227268874272) (lf 3219847) (lf 11142112670088899674150))) (node (node (lf 95118293049483) (lf 66524279021593) (lf 132506722107568) (lf 95118293049483)) (node (lf 84122774184073) (lf 14027399305) (lf 8658067569) (lf 84122774184073)) (node (lf 1035927981128999046) (lf 16443416725) (lf 3473755) (lf 1035927981128999046)) (node (lf 11216124826914660876304) (lf 127558852821190) (lf 136349106503696) (lf 11216124826914660876304))) (node (node (lf 11745222791) (lf 11584834534455803985946) (lf 68727597867123) (lf 11745222791)) (node (lf 10404224881745549475850) (lf 14832738507) (lf 3178773) (lf 10404224881745549475850)) (node (lf 1400875) (lf 136903762026649) (lf 3457383) (lf 1400875)) (node (lf 133602945179827) (lf 132506789404841) (lf 136351119769646) (lf 133602945179827)))) (node (node (node (lf 13355835527) (lf 12416622741) (lf 68727060930667) (lf 131956831289446)) (node (lf 14161240211) (lf 139100905906333) (lf 1135043461982617780) (lf 14161240211)) (node (lf 1237135) (lf 7583965201) (lf 3522871) (lf 1237135)) (node (lf 7315365933) (lf 139103053652125) (lf 3424627) (lf 7315365933))) (node (node (lf 10403029131) (lf 100617327796375) (lf 1135039063399170220) (lf 10403029131)) (node (lf 3691175943) (lf 581639) (lf 14020102025498824900668) (lf 3691175943)) (node (lf 10846928735012546469894) (lf 14228807826) (lf 3440975) (lf 10846928735012546469894)) (node (lf 97318524510375) (lf 194621209395299) (lf 3441021) (lf 97318524510375))) (node (node (lf 918828892453707914) (lf 136901614297257) (lf 1666395641519816754) (lf 918828892453707914)) (node (lf 972861642219094152) (lf 1663051) (lf 3162371) (lf 972861642219094152)) (node (lf 7046897705) (lf 188022394601542) (lf 3408225) (lf 7046897705)) (node (lf 132503030849705) (lf 127008761233574) (lf 131951596797976) (lf 132503030849705))) (node (node (lf 936845489248256140) (lf 102816351084699) (lf 68727597867093) (lf 936845489248256140)) (node (lf 102814874558611) (lf 14027432077) (lf 3522845) (lf 102814874558611)) (node (lf 102816082665643) (lf 136354006204568) (lf 3359083) (lf 102816082665643)) (node (lf 102816619585683) (lf 136905372803241) (lf 136351656640566) (lf 102816619585683))))) (node (node (node (node (lf 1204363) (lf 1089971177462849682) (lf 1925227) (lf 131953878499386)) (node (lf 5570224147) (lf 1548349) (lf 136905641320629) (lf 5570224147)) (node (lf 85837127663781805736280084) (lf 5436432399) (lf 3326247) (lf 85837127663781805736280084)) (node (lf 129204227498123) (lf 190221686226970) (lf 3539307) (lf 129204227498123))) (node (node (lf 84122371432583) (lf 9002857885867424759956) (lf 132507057873101) (lf 138554169589866)) (node (lf 86321931657363) (lf 4228341807) (lf 13872528070709319761976) (lf 86321931657363)) (node (lf 2214797329) (lf 132505178546321) (lf 3506491) (lf 2214797329)) (node (lf 12685025453) (lf 6241787937) (lf 3252619) (lf 12685025453))) (node (node (lf 11476885643) (lf 100617260679318) (lf 13577380161131920359472) (lf 11476885643)) (node (lf 12282175639) (lf 7047028807) (lf 139104597409980) (lf 12282175639)) (node (lf 127005875314855) (lf 16443416787) (lf 3424599) (lf 127005875314855)) (node (lf 96768768688270) (lf 1892455) (lf 3473791) (lf 96768768688270))) (node (node (lf 3154239495) (lf 1116994424628740264) (lf 133605898215603) (lf 3154239495)) (node (lf 32437539397651) (lf 7181262859) (lf 3326211) (lf 32437539397651)) (node (lf 12416589993) (lf 729173) (lf 3539297) (lf 12416589993)) (node (lf 1080961228892078224) (lf 66527500755017) (lf 1277980) (lf 1080961228892078224)))) (node (node (node (lf 2617368583) (lf 7852204085) (lf 1630361895557480490) (lf 1884262)) (node (lf 10403094675) (lf 11658900734476825231388) (lf 139104933028053) (lf 10403094675)) (node (lf 846763051944411276) (lf 183623811121166) (lf 3326257) (lf 846763051944411276)) (node (lf 129205167022219) (lf 761933) (lf 3408241) (lf 129205167022219))) (node (node (lf 110512261177481) (lf 11437260579666835947558) (lf 130307900154029) (lf 110512261177481)) (node (lf 954862087250813074) (lf 1745097) (lf 136905574121688) (lf 954862087250813074)) (node (lf 1482921) (lf 696403) (lf 3350935) (lf 1482921)) (node (lf 15906349229) (lf 1585337443753328672) (lf 3449251) (lf 15906349229))) (node (node (lf 15944059559947) (lf 66524279136297) (lf 132506990739632) (lf 15944059559947)) (node (lf 819738705199775878) (lf 13490512009) (lf 1056831) (lf 819738705199775878)) (node (lf 127005875298439) (lf 14564368533) (lf 3359067) (lf 127005875298439)) (node (lf 62125695688749) (lf 1612345298024710182) (lf 102264245534736) (lf 62125695688749))) (node (node (lf 96216999387271) (lf 33539064422427) (lf 1099011914909499570) (lf 96216999387271)) (node (lf 3959660571) (lf 1679437) (lf 3514795) (lf 3959660571)) (node (lf 15637881001) (lf 8120901657) (lf 3359079) (lf 15637881001)) (node (lf 11289668611578937106450) (lf 13282196226605859799080) (lf 136349911810076) (lf 11289668611578937106450)))) (node (node (node (lf 13355786375) (lf 12148170901) (lf 129758144315562) (lf 2031736)) (node (lf 12013723795) (lf 139100906021037) (lf 1135043461982863540) (lf 12013723795)) (node (lf 990895282651824268) (lf 663625) (lf 3424567) (lf 990895282651824268)) (node (lf 1417261) (lf 8389369941) (lf 3506545) (lf 1417261))) (node (node (lf 1812062219) (lf 101717107957927) (lf 139104127393965) (lf 1812062219)) (node (lf 1677910023) (lf 598087) (lf 136904768684216) (lf 1677910023)) (node (lf 30239724216359) (lf 7718199315) (lf 3342661) (lf 30239724216359)) (node (lf 11142112670088899674126) (lf 1859683) (lf 3375485) (lf 11142112670088899674126))) (node (node (lf 95118293082253) (lf 101717107974297) (lf 1990771) (lf 95118293082253)) (node (lf 119307280507029) (lf 15638143177) (lf 1056893) (lf 119307280507029)) (node (lf 1384489) (lf 5973368903) (lf 3490139) (lf 1384489)) (node (lf 97318524526737) (lf 127558852821158) (lf 138548129792016) (lf 97318524526737))) (node (node (lf 114908697059465) (lf 11584834533905444192282) (lf 66528306159701) (lf 114908697059465)) (node (lf 10537361555) (lf 15906480331) (lf 3162391) (lf 10537361555)) (node (lf 58827831894059) (lf 136903761928345) (lf 3506535) (lf 58827831894059)) (node (lf 102816485367955) (lf 136904835915977) (lf 1490998) (lf 102816485367955)))) (node (node (node (lf 11208417415) (lf 16443187381) (lf 62129722712141) (lf 136354877866086)) (node (lf 14161436819) (lf 851282596235411612) (lf 2039929) (lf 14161436819)) (node (lf 10335993998) (lf 7583965261) (lf 3359035) (lf 10335993998)) (node (lf 11879686315) (lf 138553297895628) (lf 3473779) (lf 11879686315))) (node (node (lf 11476770955) (lf 828762948696850582) (lf 1974385) (lf 11476770955)) (node (lf 10256632912558071889926) (lf 6912794631) (lf 14020102025498824769596) (lf 10256632912558071889926)) (node (lf 100617059377319) (lf 1744981) (lf 3457359) (lf 100617059377319)) (node (lf 97318524510351) (lf 133606435250403) (lf 3359103) (lf 97318524510351))) (node (node (lf 1171471) (lf 136901614297241) (lf 1666395641519685682) (lf 1171471)) (node (lf 972878684850667668) (lf 630859) (lf 3187075) (lf 972878684850667668)) (node (lf 11879653543) (lf 188022394601494) (lf 3440993) (lf 11879653543)) (node (lf 132503030849681) (lf 1908841) (lf 136349643374616) (lf 132503030849681))) (node (node (lf 936845489248256136) (lf 103366643826858) (lf 13724936101522781667380) (lf 936845489248256136)) (node (lf 102814874558603) (lf 15906611405) (lf 3326241) (lf 102814874558603)) (node (lf 96218878664843) (lf 136354006106264) (lf 3391851) (lf 96218878664843)) (node (lf 133603213631667) (lf 136904835670185) (lf 138550679928886) (lf 133603213631667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2a0e9c1d30be5 0xb44159462f8632 0x15be2e0856e8c63 0x1642319c5af0b59) (w 0x111c31ac5ad0b5e 0x18e61df83d48c6f 0x16b431dc5af0abd 0x129431fc3b30c7b)) (q (w 0x190e1f084a08c83 0x13ce27985bf09a1 0x16fa322c5c10ab5 0x13442ad86478b82) (w 0x147a325c3b30c93 0x13b42ba451f8b82 0x90a326c3cf0aeb 0x16a2327c24702c2))) (q (q (w 0x62c13f46478c8e 0x194e0b284048ca3 0x163232ac2f30c61 0x19662df86578b82) (w 0x72a32dc4ef0b61 0x18dc321465d8316 0x3240a482448c6f 0x197e2e484d08c87)) (q (w 0x198626884f10b95 0xeca331c0b30485 0x17ca332c323024e 0x5dc0db4667854e) (w 0x19a61018008836f 0x105a335c21f0939 0x84c102466d808a 0x6840d284c68cdf)))) (q (q (q (w 0x19ce212844c8ce3 0x11b233ac14b07ad 0xa6430046778906 0x16ec2ae46798c32) (w 0xa64140467b8b72 0x19fe2b285628cfb 0x1502340c5950a7d 0x13ac28b45418aca)) (q (w 0x153e2e0854e8a2f 0x16ec29046838ab6 0x1a1e2a785b68d0b 0x3dc344c0f90011) (w 0xaac27485368d17 0x1714268468d8a0a 0x1986330851c8b8b 0x142a347c14b0389))) (q (q (w 0x1704289450b89da 0x196e32d84a48a27 0x151a277c4ef0a35 0x17042a1451b8b5e) (w 0x1432349c5a90d23 0x196c2a5450d89e2 0x1a5628d853c8cb7 0x17f234bc14b048d)) (q (w 0x1a442ad45fd86d6 0x1a6e2dd85b88d33 0x12c234ec1650265 0xcb41c2469f82d6) (w 0x1a8e29982aa8d43 0x13a609584e90a09 0x12ca282c54306c1 0x121c34e46a58906))))) (q (q (q (q (w 0x9fa34ec4b3096e 0x22353c281008e 0x40400446a98312 0x712356c1030d57) (w 0xaa42f946af8316 0x1ace0c584168d63 0x11aa1dac67b0769 0xefc20a46b58906)) (q (w 0x1ae62e085388d6f 0x1af618786bb8ab6 0x15142a8c5bb0aa1 0x18aa360c3850d7f) (w 0x12ba361c62107e2 0x136430b46c58906 0x50c1fa83da8d8f 0xf342ba85488d93))) (q (q (w 0x16bc29e46cb86c2 0x1b3e0a583da8d9b 0x1852368c14b0395 0xf841e646d38666) (w 0xd4c08580b08dab 0x85c058410b811e 0x1b660c481c68daf 0x100a36dc16508a9)) (q (w 0x1b76229844f05a6 0x90a2e4c5650b91 0x1b8606186df83fa 0x1b8e16882d708a9) (w 0xf12276c4ed0b25 0x105a2c9c049082e 0x15f2372c1a1035e 0x18d4253457d8b82)))) (q (q (q (w 0x1b9e2d7859c8c6b 0x1ba601f804300f5 0x99a2ccc5c10b31 0x792375c12d0262) (w 0x16ec28a46ed82ce 0x16a425346ef8b36 0x12fc27585bc8de3 0x86c14044eb8b5a)) (q (w 0x1a6c2d545ad8426 0x16f62d984dc8b57 0x166a379c4770949 0x5dc0dd46f58b76) (w 0x166c2dd85708def 0x2c22b8c461079e 0xb64018459b869e 0x36c06f81690df3))) (q (q (w 0x137c26e80008df7 0x137e065800889bb 0x1a6c2c746fd819a 0x1bfe0cf81948b1f) (w 0x17d630581770be9 0xf3a278c4f10a51 0x12420c45298272 0x11420c4701808e)) (q (w 0x109420a47038086 0x195e32b85388e0b 0x1322383c4730989 0x111a384c473050e) (w 0x109426246358c6a 0x1c3620d87068e17 0x1c3e1c584730991 0x13122c1c5950b05)))))) (q (q (q (q (q (w 0x71a388c4cb0446 0x71a389c1a1034e 0x7b4139471582be 0x1c660bb840c8e2f) (w 0x14542bfc5bb0afd 0x1c7620d84ca8e37 0x16762ce85af0b01 0x113238fc4f104e1)) (q (w 0xd44265472187e6 0x1c9623984a48e47 0x184a393c3df094d 0x1074260472988aa) (w 0x1cb620e84448e57 0x179a2d7c5af0ae5 0xd2c159472f851a 0x1cce38a81548e63))) (q (q (w 0x11cc23a84af0c2d 0x1cde09881e68e6b 0x1134229816b0805 0x1cee0d3829e8e73) (w 0x184239ec12d04d1 0xa04300473f882e 0x1d0e0f482848e83 0x10323a2c18d0395)) (q (w 0x16f429947478b06 0x1272299c2ab0002 0x91a261c4c30446 0xf7c25845bd83fe) (w 0x1d2e0ff82848e93 0x1312346c68d0255 0x120c262474d869a 0xbe01782b28e9f)))) (q (q (q (w 0xb0a3a8c4d70c31 0xc8c1d947538596 0x1d5e1a884688eab 0x106020801b0011) (w 0x1d66257816f0965 0x90a3adc1ff08e1 0x191c252475d83e6 0x1d7e23a864789a2)) (q (w 0x170a3b0c649075d 0x13441c187638aa2 0x1d9e26b83910ecb 0x1da616f82e50a65) (w 0x1dae16982c907b5 0x13123b6c3bf08d1 0xfc422a476f835e 0xd8434c83b28ee3))) (q (q (w 0xcd419785328ee7 0x1dde1ef84548eeb 0x243bcc17f0265 0x1df60a681430ef7) (w 0x1dfe10c822304fd 0xf841b9863f094d 0x1f4009803286e7 0xe441c340338102)) (q (w 0x1c5638a81ca8c7f 0x1e061c28683075d 0x155c22d85650b41 0x198633082308f07) (w 0xc2a3c2c069023d 0x152a3c3c3b30d76 0x171c26844ef89de 0x14fe29f85950b8f))))) (q (q (q (q (w 0x17c08f45958622 0x151c31d83ae8f13 0x18ee18c84428a8f 0x1d2a3c5c3930ec1) (w 0xef41e4478d831e 0x17242a5478f8ad6 0x170c26845c989a2 0x14162e085048f23)) (q (w 0x5143c9c25b0489 0x1e561c88760828b 0x13442dc85bb0b85 0x14de29b82aa8b73) (w 0x150c1e7822d06c1 0x156c2b285c10aee 0xedc20c422d8ac6 0x16fc32283aa8b87))) (q (q (w 0x152e2b2854a8b7f 0x172a322c18f0cd1 0x1e5e268827709e2 0x12da28ec5310a39) (w 0x7c0a9479984ba 0xec23cdc2410486 0xaec1ae479d8d06 0x196632c84d08f3f)) (q (w 0xd7a3d0c1670489 0x90a3d1c55f0a36 0x58425b47a58132 0x1ea61fc83d70f4f) (w 0x11aa3d5c14707ad 0x4ca3d6c48703ea 0x163c25d47af84c2 0x8c161458f8886)))) (q (q (q (w 0x1ece1ea87b187ae 0xf723dac55b0755 0x1e42329c3d50ca6 0x148613a85210b76) (w 0x1e3a2ddc3f1095d 0x1dd427283e30ab2 0xb9419a800d0002 0x18bc187835d06c2)) (q (w 0x17042bb85390a86 0xeac2b1855b0aca 0x1002172c3190576 0x7d423643e382ca) (w 0x1a641d54539890e 0x14d4155454386c2 0x11c410c849c8557 0x5641f7453588d2))) (q (q (w 0x13420acc3c9079e 0x1aec1d845638b7e 0xcbc3b445bf861a 0xeca34cc3350b83) (w 0x15942ab46bb8d7a 0x104c02582ec8aaf 0x1b342b94565882a 0x192632483b08ae7)) (q (w 0x1af626887630709 0x18ba366c2bb0615 0xfc422647638576 0x1ede2a883828f1f) (w 0x9023dcc2b5061d 0x1b5a3ddc243003e 0xd4426146d78122 0x1d1603987448987))))))) (q (q (q (q (q (q (w 0x19920a2c0c90289 0x136c3aa466589b6 0xdce26c83728eab 0x2272c4e50001) (w 0x138400044e789ce 0x6271800089c3 0x4aa271c5010255 0x172c268412b8a06)) (q (w 0x13f629884fc89a3 0x13da280c5b30ad1 0x16cc28444f78b66 0x13862da84e08a07) (w 0x138a000c5a70001 0x156427244e38b16 0xaae2ac82aa89cb 0x141a27fc52f09fd))) (q (q (w 0x14bc28745078a5e 0x143e297852c8a13 0x164a273c52f09cd 0x135c3ca452d808e) (w 0x14c607286a08a5f 0x14ea2acc2e30d99 0x100c22a45698aa2 0x1ce421d81ab025a)) (q (w 0x164e11c866e8b17 0x11a419e809f08d5 0x16ce17183888b4f 0x1d922dac5510f21) (w 0xbfc22945cb85c6 0x1b3602381928d43 0xa1414081a10325 0x196632c84448327)))) (q (q (q (w 0xc42288c4e50a21 0xd143ab47398d2a 0x11ac1a384708eaf 0x1d9635f8388868f) (w 0x113422a81ab0875 0x13240d784388f2b 0x1efe07d82808f7b 0x3bc2608687070d)) (q (w 0x16ea343c28d072a 0x26419e47c1890a 0x1f1623984688f87 0x11b23e3c14f0489) (w 0x1f2e0f487c9865a 0xe223e6c0050209 0x32c12147cf81ca 0xb8c34347d18402))) (q (q (w 0x196620e86588d0f 0x14f23e9c32d06bd 0xc3a3eac45b0dce 0x1da2030c061057e) (w 0x15a41c142bf866e 0xe1435f835e8ad3 0x16842ab83848faf 0x16e62dc84be8fb3)) (q (w 0x1f6e15a80b306c5 0x114a3eec5570b2d 0x106c20947df8852 0x1f8e05c835e8fc3) (w 0x1292331c1e90cc5 0xadc3b444eb89d6 0x15ea3f3c2bd0fcb 0x160c2a447e98556))))) (q (q (q (q (w 0xaec1dc835d0812 0x1da23f5c33305c6 0xa1c25f40b5816a 0x1fbe20e84428fdb) (w 0x1ef624787bd0989 0xf223f8c429089d 0x88c26547f38576 0x1e0e3c183828feb)) (q (w 0x4ca3fbc2f50825 0x19fc1d547f9834e 0x1ff618c85628ff7 0x1ffe1cd839d0565) (w 0x1e4a2c4c4e90b11 0xd2c3a64793828e 0x20060f081328e9b 0x864140480383c6))) (q (q (w 0x114c169844e900b 0x14d61df8534900f 0xaf41b0800d0621 0x202e1df84129013) (w 0x83e253820f08fd 0x128223fc14707b5 0x122c235420f841e 0xe400684e6901b)) (q (w 0x113a006c30f0616 0xcb43e24039834e 0x12fc33d83ae8f8b 0xf7416683d6901f) (w 0x1e8e3d183ae859b 0xa141418215040d 0xb4416b86729023 0x20560fc846a9027)))) (q (q (q (w 0x63c07fc0ff0505 0x20660c28282902f 0x191a210c4210885 0xfcc1e1444388e6) (w 0x206e21286730aca 0x2c240ec1ff0481 0x207e07080e3011a 0x9c2410c2970265)) (q (w 0x1fa41f6482382ea 0x209632b844487db 0x1312413c02302a1 0x209c1ea48298862) (w 0x84c104482787ae 0x53c415c247048a 0xd94259482d819a 0xaca418c249105f))) (q (q (w 0xd9c1d5483387f6 0xb2c3d94397872e 0xdd4159483587aa 0xbe4318483786ee) (w 0x86c09946318696 0x10b437284ca9073 0x20f613181329077 0x20fe24882590961)) (q (w 0x210621682970995 0x210e24882930991 0x9fc141809b040d 0x1714373845a908b) (w 0x21261ef83d4908f 0x91a3f0c2dd0fc1 0xf7c1e6484b83fa 0x213e12c84b2909b)))))) (q (q (q (q (q (w 0x214614881f10501 0x214e216829d0995 0x215614d829d0265 0x115215fc331057d) (w 0x39408f43318626 0x216605d876890af 0x1e7a42dc2bd056e 0x217e2e4885d8666)) (q (w 0x9fa427c487109d 0x209a430c1ff030a 0x6bc26448638f52 0x1f1e06487c690cb) (w 0xa02433c67f0b09 0xc643f7486983fe 0x121c0fc846c8fdf 0x21b602b807a90d7))) (q (q (w 0x2082437c433098d 0x5ac20048718436 0x21d621382b290e7 0x21de1fe83f102a5) (w 0x21e621481e108a5 0x218a3f1c36d0fc5 0xaca431c4b704be 0x5a401847bd8f7a)) (q (w 0x204c3a6837890f7 0x18f41d7487d884a 0x21fe15783a08c7b 0x1f4a440c2f50e61) (w 0x121423447d38166 0x1fb623987ec9107 0xaca044c08909b9 0x204e21288130e9a)))) (q (q (q (w 0x221615682b106f1 0xd82443c2030509 0xfc44314889856a 0xa043f6846c9117) (w 0x223615585a48fdb 0x12da044c0370111 0xd7a447c3f904c6 0xccc1ae48918666)) (q (w 0x225633482809127 0x132244bc4910965 0x18c425748998922 0x15a42ac489b898a) (w 0x122c263456985c6 0x169627285a4913b 0x10c426284a90899 0x227e0d584c68953))) (q (q (w 0x12c2450c34d0935 0x32c10448a38446 0x203a452c241048a 0x18da453c399024a) (w 0xc64223463787c2 0x133c23a84ea9153 0xc841f4844689d7 0x3bc1c24321899e)) (q (w 0x22b61df86529157 0x62c0e4814d0781 0x22c60c58284915f 0xe1a459c0470011) (w 0x13d405248b585c6 0xcbc453821109ba 0x13c0838781066a 0xebc2b384fd0212))))) (q (q (q (q (w 0x2960c78284809f 0x42614182150509 0x11a2108c3930f01 0x72227ac34d0686) (w 0x77c0e348a780de 0x22e60c58282916f 0x72245dc3bf09e9 0x71a45ec3d10896)) (q (w 0xd0c19e48bf83b2 0x230e10a84c89183 0x1b02462c3910755 0x72a360c8930666) (w 0x72237fc1c90dfe 0x50c1eb48c783be 0x232e171840e9193 0x1a0e1d786830705))) (q (q (w 0x1ce615d873910b9 0x1d96199876510b9 0x23361c486bf06b9 0x106420a82f705d9) (w 0xdf4157837e919f 0x83e446820e86fb 0x44a1bfc2030501 0x45a446c29901fa)) (q (w 0xca468c115011e 0x234e040817105b6 0xaca46ac16502a9 0xefc45d883505ae) (w 0x7e4243846a9177 0x18cc392846a91af 0x23660a181c48e4b 0x236e141809b04fd)))) (q (q (q (w 0xe0a46ec1a708a5 0x153c45a46bf8d7e 0xed439548df8ab6 0x76436e43238646) (w 0xbcc19543b5825a 0x238e04b800891c3 0x11c423482190409 0x72c02386fe91cb)) (q (w 0x23a60c4881091cf 0x113a475c14b0489 0x5940a848ed834a 0x37a477c3d507ba) (w 0xb5c1ed48f18692 0x131c17f83a091e7 0x7b422f48f58992 0x1d0e0ba874291ef))) (q (q (w 0x23e62398365095d 0x6d247dc6f508bd 0x7b411748fd8a1a 0x6c00e83dc91ff) (w 0x90406688e29203 0x16ac25e4903848a 0x16ae1f883d6897b 0x9c23bbc3130eed)) (q (w 0x7ae15281eb0512 0x21d2482c4370995 0x28c08348758dc6 0xfec22640a381d2) (w 0x13d424185a6820f 0x10b414b84c6920f 0x1d6433782130266 0x11a404f89070966)))))))) (q (q (q (q (q (q (q (w 0x1062484c48308d6 0x169a17bc41505ee 0xaec187490b89ea 0x243e18e8446921b) (w 0xaca358c6b10bed 0x59c258491185ee 0x245621484149227 0x1064141804905d9)) (q (w 0x61417b8415035e 0x19bc3ac82130266 0x242c235809f0966 0xc64186490b88d2) (w 0x18ee26d863a922f 0x18ba38fc71f09a1 0x105416e841b104a 0x209618c84db0832))) (q (q (w 0x133c1c9879d070d 0xcb43e782808f3b 0x168248cc75b03fe 0xdac3c0491b8cfe) (w 0x71c02081c4923b 0x1ee635c87b88083 0xa0a3c0c3330f01 0x5fc020491f8206)) (q (w 0xa0c46d80409243 0x1262492c17d1247 0x128a493c4c706a2 0x4ca25ec4cf097a) (w 0x324123492982fa 0xf8425e492b8292 0x1b7430984bd883a 0x11ac1a3866a925b)))) (q (q (q (w 0x24be03a80088cd7 0x180415381c50be5 0x184a498c0c70b7a 0x11d449649338dba) (w 0x183c4988615125b 0x69c0d08617050e 0x183a498c133035e 0x69c30b8287125a)) (q (w 0x19ac30a8133035e 0x92412d8931046e 0x86c20383c10972 0x24c617d843a925b) (w 0x11aa49ac44f08aa 0x11d430a81c504f2 0x24d430984bd08e6 0x59c0b781610542))) (q (q (w 0x24b435882670dd6 0xf0430784b90492 0x185c10d8287080e 0x24b603a8712897b) (w 0x69c49681550389 0x98c35881330342 0x12f610d84bd04be 0x1cc03a88db0011)) (q (w 0x180435889290396 0x14ca496c5f7054a 0xb8417382b908fa 0x245c18780610946) (w 0x16342c886b90c66 0x133c20e83e10c76 0x24d430940618636 0x242e8808300c2))))) (q (q (q (q (w 0x62402f807500e2 0x12e412481c50392 0xa9430086b1080e 0x5bc0b3812d0bee) (w 0x18630782630c2e 0x1d9215cc36501b9 0x19ac171861506d6 0x84c20383c10c1e)) (q (w 0x1e72170c2610c2e 0xb82173c2e30636 0x18449684b901ca 0x24b41098281097a) (w 0xa9430084bd00c2 0x1cc49740618bee 0x7140d286dc85c3 0x128c1f0861303b2))) (q (q (w 0xee422e85990b52 0x7a4100861508ea 0x4cc3078249099e 0x97c30b825b04ae) (w 0xa9c2f9824700c2 0x184063884b0c02 0x164606382468a67 0x7140e4817f125d)) (q (w 0x67c0e4479d83b2 0x1292425c2e10396 0x11742cc85a906d6 0x16f430a84750772) (w 0x212c2f982a70c02 0x1f62496c0c7099e 0x18542f3845f072a 0x1b4c07285bd01f6)))) (q (q (q (w 0x24b23ecc0c70b7a 0x185c299859103d2 0x95c12f825b0266 0x186307824900c2) (w 0x127c25c82370cd5 0x19aa299c4750c2a 0x185429982670426 0x101c1e084b908ea)) (q (w 0x14ce24f806102c2 0x39430a82e30ec9 0x18041b582810cd6 0x17dc13382a50426) (w 0x101c1e0860f0972 0x127c0308161097a 0x1854349885c8b23 0x133c1b5866b094a))) (q (q (w 0x1852349c49f0492 0x18f4252466b8cd6 0x164411b86928c7b 0xf0430784b90a66) (w 0xb9a299c061080e 0x75c2f385d1024a 0xa0c02080e501f6 0xa9400286011252)) (q (w 0x1ac42fb81550266 0x14cc30b825f04c2 0x18625e806102c2 0x1744092831b0b7d) (w 0xa5402f80710bce 0x24a435682830e26 0x4cc0a682a50c02 0x97c13086b10bee)))))) (q (q (q (q (q (w 0x1d0225ec161099e 0x99c15282130436 0x68414045338bee 0xa9c3008591850a) (w 0x8dc0a581330be6 0x1a4e0b0853304ae 0x140420d83bb0811 0xc5430986a3089a)) (q (w 0x11d41898319062e 0x12941d583df08fa 0x160c319855b094e 0x18fc2aa85530a9e) (w 0x185c1b5869301ca 0x133c1c882e3097a 0x140603083c70492 0x584109823704cd))) (q (q (w 0x1ab415386008d27 0x53e0a5814f0be6 0x53415286ad0c01 0x53e0a786b10bee) (w 0x133c18d82e30b7d 0x1d0633386008b7f 0xf7412382010789 0xa9c2fb85f305c2)) (q (w 0xb34161492d854a 0x24de1ee801d125f 0x140420385bd078a 0xae41d5493980c2) (w 0x1ae42f3855b014e 0xb8c2df830d024a 0x1c42e8831b0722 0x180449c86b105c2)))) (q (q (q (w 0x37215cc05f099e 0xb8412380910ea6 0x24b42fb85f3003a 0x101c15c82a5054e) (w 0xc215cc0610a02 0x24b42f982cf00e2 0xf6a49dc013054e 0x1c401882db059e)) (q (w 0x24ec30089390d62 0x101c15c816d0026 0x1ac215cc50100c2 0x31c060893985c2) (w 0x62430042b98572 0x17dc00481cb054a 0x31c06280c10d62 0xf7c1b584a69277))) (q (q (w 0x98416687b30c2e 0x67c2078133076e 0x72c0e4817502ce 0x24f61718249099e) (w 0x7fc3ec84750c29 0x91c300861703d2 0x17cc35882a704be 0x154c2c18633127a)) (q (w 0x394171863f0aaa 0x140415c893b023e 0x7a43ec406180c2 0x185423a811f048e) (w 0x17cc15386010b7a 0xae6358825f0c2e 0x15d41e583e11265 0xb741db83870aaa))))) (q (q (q (q (w 0x69c30b86e5082a 0x179c1ca860f035e 0x9fc072814f01f6 0xae409a8237050a) (w 0x95c099818504be 0x17cc153860104b6 0xae603086110d62 0x8dc00d86ad0509)) (q (w 0xe541b584ea8a03 0xa542f382870492 0x16f430a811b0506 0xae4280825f0c2e) (w 0x4cc0308611030a 0x1804358825b04ae 0x16c215cc5f3054e 0x129418d83910ff6))) (q (q (w 0x174412484cf06d6 0xc3a275c2b900e2 0x1ae4280c30d0fce 0xc6c1c883ab0ab6) (w 0x13ac23e84cf06d6 0x1744170808300be 0x183a23ec2b900e2 0x12f40aa44eb8576)) (q (w 0x179c0e282dd0732 0x236c14a81a70dca 0x4cc15281810c02 0x97c13082630bee) (w 0x1d4170847d0c2e 0x11f603086110572 0x60438982830c01 0x98c2fb8133054a)))) (q (q (q (w 0xf5a25ec25f04c2 0x11f408f45b1877e 0xa9412b85f688fb 0x59c3ecc6010266) (w 0x72c0e4818b0302 0x179c1cc83868fcf 0x242bb80f70aae 0xedc16e80490796)) (q (w 0x184c20a841707c2 0x52409981d90356 0x394030861104ae 0x53c3078161026a) (w 0x1fee15c81bd08fa 0xa9410d827f0c01 0x6f43fd85f704ce 0x1a4c30b81610572))) (q (q (w 0x62c0c087d88ff7 0x15d415d83ce8fb3 0x179c1ca83870aaa 0x105c07d83b705ba) (w 0xa940d58601082a 0x97c13085f70266 0x183c09a80e50ff6 0x1f640e3847d029e)) (q (w 0x18430887e702c2 0x53c30742b98572 0x11f408d82b88ff7 0x11f625e85328573) (w 0x1f9c30081610d5a 0x1ac42fb82e1054a 0xae406380c50182 0x11f2030c0610c22))))))) (q (q (q (q (q (q (w 0x31c0628155029e 0x11f215cc7e702c2 0x81a23ec7e702c2 0x6ac13f84c70906) (w 0x12f61308133052e 0x99c499c21b04fd 0x11f408084bd0d26 0x18642fb82a50c02)) (q (w 0x5843ec81c700c2 0x274236447d8fce 0x1242398009097b 0x15bc2d4811f0946) (w 0xf841db83c30796 0x6ac3098415082e 0x4cc30b860f03b2 0x97c0a482370296))) (q (q (w 0x71c15c847d04ae 0x1f9c09a81610fb2 0x1c1a15cc249099e 0xdac17684a505ea) (w 0xc74186853d0c66 0xed223ec2dd099e 0x11f430981d90d1e 0x185c3ec842d082e)) (q (w 0x95c12f825b0266 0x17c03086190492 0xae403885d100e6 0x59c0b081c488fb) (w 0xa5c349c1330947 0x18040c588db0436 0xb8423e85f7054a 0xae603086190572)))) (q (q (q (w 0xa5c21689271081 0x61414b827f03fe 0x97c12d86010266 0x17cc35882a704ae) (w 0xae603086190572 0x16a41e0854f1231 0xa04252814f05c6 0x12642de81ff06d6)) (q (w 0x132c263847306a2 0xae43088249099e 0xa5c12f8617018e 0x96c09980610c32) (w 0xad41ee447d84ae 0xb8c466860f0e0f 0x1f661b583330fd6 0x7fc11b8615078a))) (q (q (w 0x694141827f01ca 0x186414b847d0836 0x185c15c861100c2 0x95c12d813304be) (w 0x183c497892c88fb 0xf141b582e30e72 0x185c30882010c2a 0x1bfc02f800504be)) (q (w 0x96c099884b000e 0x17cc15c80c704ae 0x91c23e8601054e 0x1c9429e47e7818e) (w 0x133c39c83110c2a 0x210623886148e4b 0x3944668765065a 0xb8c392805f023e))))) (q (q (q (q (w 0x183c1e0836b0576 0x17cc3f382370296 0x92423e8601054e 0x185c06382b90c22) (w 0xccc48e42a784be 0x17c2df447d899e 0x7240b389288e4b 0xa5c42247e78396)) (q (w 0x58409989291097 0x2ac10349198fce 0x3ec0898281014e 0xe2c1c985e70532) (w 0x14ec19987b6840f 0x1744171831b061a 0x1ede358805f00e2 0x106c3b287fb0fb1))) (q (q (w 0x3941b584c705c6 0x98410d86170a66 0xa9c308812f043e 0xf1430a80610c32) (w 0x81c3db47d98572 0x186430a87d91232 0x1ac415c861100c2 0xa9c2fb82a50c02)) (q (w 0x4941c98724840f 0xa0433c87b78bce 0x1c435686690ba2 0x1804358807500e6) (w 0x71a3ecc5f7054a 0x24a414b8483113e 0x1f9c0b0813304ce 0x227e1a2833c8ff7)))) (q (q (q (w 0x2476264891988da 0x98410d85330202 0x1fec0978213043e 0xae430882070fb2) (w 0x17dc15286010d62 0x1860308619054e 0x22103c7230931 0x219426242a7818a)) (q (w 0x72c0c086fe8573 0x14ce0e1811e8933 0x1052391c4330769 0x21960c087fb885a) (w 0x249e0be87130505 0x125a499c2131265 0xe4c2f84207840e 0x133c10844978722))) (q (q (w 0x24f612c81329277 0x1aea49fc2b10655 0x1aee15a84cf0636 0x9a40a48213048d) (w 0x17da4a0c0610e82 0x250e30082a5854a 0x113a4a2c3930bc9 0x5840aa4947884a)) (q (w 0x25260e381c500ea 0xeba4a5c2e30615 0xa5409948df91be 0xebc433840e929b) (w 0x219e267839305c6 0x253e30c83910b7d 0xa0a4a8c06d0011 0x8b41d741838306)))))) (q (q (q (q (q (w 0x254e24184c6845b 0x1722a3c5471121 0x17603d807f05fa 0x36a3d1c4cf0f45) (w 0xa42cdc0e10b36 0x7e43284955818a 0xb9c30a82870c22 0x494072847d009e)) (q (w 0x31409985d1023e 0x17640ee81d903be 0x1d400584cf0c26 0xc8434c404f8d62) (w 0x153c2768387070a 0x47c2ad856101ca 0x176418c80c50756 0x1d4027800b099e))) (q (q (w 0x2e2f381cd0d62 0xb8c46087651081 0x1844307806101c2 0x47c072827d0bb2) (w 0x22bc00a801f029a 0x140e381c90316 0x2c30b404f80ea 0x4ca005c6b1009e)) (q (w 0xf72027c00512aa 0x1b9c230814d076e 0xaec2a9822b0c1e 0x1b041c287d7056a) (w 0x2304236422b8666 0xb9e24381f90966 0x38406d83750161 0x255449481cb002a)))) (q (q (q (w 0x394115861505ce 0x17640628061023e 0x1d400284970016 0x894494400b8d62) (w 0xa430b81cb0966 0x37c070836b002a 0xd942ec80c500c2 0x1ac430c80750016)) (q (w 0x8ae17f84388017 0xe84173c88501bd 0x132c2488495044a 0x160c206841b098e) (w 0xb8c02783870aaa 0x179c308839300c2 0x62c0be827b0bb2 0x13e08c80e502ea))) (q (q (w 0x2c436b829304fd 0x18407080db069e 0x13c0e580150bb2 0x2c03a80050232) (w 0x3142ec400b8d62 0x1ac403a800b023e 0x5a406d400b8bee 0x57c10a8132809f)) (q (w 0xa1449381c70396 0x1ac408181890506 0x47a21cc0090643 0x10e424ac1010182) (w 0xa1404886fa8873 0xafc2304651837e 0xadc15e861503d2 0xc3c4438285076e))))) (q (q (q (q (w 0x16640c588cf061a 0x16fc2ad86110d72 0x49418d83930762 0x24e408085e70ba2) (w 0x10e402f807300e2 0x16fa15fc6b1099e 0xafc2ec4439824a 0x23143ec400b8016)) (q (w 0x1ce435c86150ab6 0x183c171831b0ab2 0x184402f84cf0ba2 0x5c40e283db0316) (w 0xd943a9803102c6 0x36c06f865105b2 0x176403080c1014e 0x1c403a800b01f6))) (q (q (w 0xafe35882e10d62 0x125408f8321054d 0x2c2ec82bf01f6 0x184c09383228017) (w 0x4cc0ed81dd0ba2 0xa1c33c82910722 0xaec3b942bf84d6 0xc6c1ed81270c1e)) (q (w 0xdb40ed816b0ba2 0x224419986be8643 0x7e408986150716 0xa041908133042e) (w 0x3ec1b682e3057e 0x7240e5818b0c22 0x33c4938021003e 0x133c170811f0166)))) (q (q (q (w 0x3ec00580d10d62 0xc8e0c588ce857f 0xcb419983b71081 0x16fe1b687a310ce) (w 0x18541b683330f45 0x19440fc85be8ca3 0x133c19083930266 0x62c30885e70246)) (q (w 0x7c0e481cb02ea 0x2cc06789270042 0x34435882e1023e 0x237a067c2bf0016) (w 0x133c091836d0726 0x8b2190c0e50016 0xedc091836d0726 0x53430788cf0576))) (q (q (w 0xc84308818b0cba 0xb842f385f70012 0xafc00586b1099e 0x11b2067c0cf0206) (w 0x11cc3e4422d843e 0x48c1c985be857f 0x2cc00585e70c22 0x25c142818b02ea)) (q (w 0x1ac40678101023e 0xec433d87ec8643 0x133c18d81270ca2 0xaec1b685428b7f) (w 0x50c03f860f0626 0x17440ed81c902c6 0x4cc30c83910b7e 0xa0419082990522))))))))) (q (q (q (q (q (q (q (q (w 0x2cc04c8097124e 0x2c35884cf023e 0x253a190c0cf0202 0x18442e885bf824e) (w 0x19ee23686148ca3 0x2c142818b0ca1 0x1c402f80cf0202 0x194625c86b10642)) (q (w 0x18622dfc05f0b7d 0x33c08086510cfa 0x19f61c985e68ca3 0xa140c586110872) (w 0x174402f80cf0202 0x179c358832100e2 0x106c35944398ca2 0xc3414382dd0982))) (q (q (w 0x62c35c869b0506 0xec4308855b0aba 0x133c30c83910b7e 0x1744093831b00be) (w 0x1ee42ad44c180e2 0xe4c0b583b107b6 0x4cc2f3814311b2 0xa0c1e182970532)) (q (w 0x1c267818b119e 0xe4c44685e68b7f 0x16fc30887250716 0x80c18d81270982) (w 0x174421c81f70122 0x17c06781010016 0x2e358832100e2 0x1322067c4bd06fd)))) (q (q (q (w 0x722115c4c70456 0x229a190c901029a 0x7c0e444398282 0x12f647180198032) (w 0xe82260c2450482 0x16fe1a887ff05f2 0xf0c328c1811229 0x1ace10081f30266)) (q (w 0x12c425982d707c5 0x1afe157893e87c7 0x88c3bf80470501 0x6ac0e246fb8432) (w 0x10c0ca4725834a 0x4b425187658392 0xc2a3dcc16702c2 0x1c2a34ac35d0d2a))) (q (q (w 0x132a3e4c4250fea 0x113a2dfc4c70b7e 0xa4c26347d787e2 0xdb432547d98922) (w 0x1fd621284c68fdb 0x1322433c3270565 0x5dc20548858536 0x22be1fc83d6911b)) (q (w 0x231621383f30565 0x13363ff829d0999 0x19361dc864d0b8d 0x177a46fc06101bd) (w 0x17622efc36b06da 0xaec1e6493986da 0x15624abc56f127f 0x1f561dc83330faa))))) (q (q (q (q (w 0x9024acc2e30c4d 0x10c0e2495b8432 0x257e1b5861692bb 0x52401882db096e) (w 0x31c1b28245027e 0x1e140eb892092c3 0x2444b081330012 0x52446f80e1042e)) (q (w 0x31c1228243027e 0x1d0403083651286 0x72210bc93904d6 0xd3443a48df92ba) (w 0x21d625b89350962 0x24860b581650391 0x1b7a4aec3fd1269 0x1cc36c46df8196))) (q (q (w 0x25860fb82808db3 0x177e1b284b70bbd 0x258e1e081430265 0xe0a4b2c6ad023d) (w 0x62447149678746 0xfb24b4c2810506 0x2ac07143ed856e 0x25b6158837a92d7)) (q (w 0x1354396496f855a 0x1cae26a872a8e5b 0x1fba416c0051059 0x4bc4aa47ef89b6) (w 0x2576096895c92ab 0x1d7a1f6c2bb07d9 0x13542c744d389a6 0x1d7e26d87fc8b1f)))) (q (q (q (w 0x33a1cbc4d7072d 0x1c47440cf8406 0x23a600289548ffb 0xb9240dc2ad1035) (w 0x18c18742e589b6 0x11aa4aac2bb0636 0x20aa4b8c347093a 0x11d432d49738292)) (q (w 0xccc49d465b9126 0x18e41df87b092eb 0x133c07787808f63 0xc3e64781842e) (w 0x8c1e988d48f9b 0xf4e18d85d68047 0x6522e6c31b0b99 0x25de0e288df034a))) (q (q (w 0x1f221dc2ad0875 0x71c0d28195007e 0xc6c2e8497980e2 0xc4c229897912f7) (w 0x1fa4bcc26b0e82 0x24840a5840305b6 0xc6c2e880710392 0x9ac3a08313054a)) (q (w 0x25fe065875c92fb 0x71c0a4818d0011 0x4ca4c0c2e10392 0x25fc481813f0fbe) (w 0x10a449e47df800e 0x25f41fe84530fbe 0x1d044bc89810662 0xcc6152826b0626)))))) (q (q (q (q (q (w 0xf5c30782bb0cb5 0x113c30b86190822 0x18540b7825d128e 0x92410982010266) (w 0x71448182470302 0x9ac3a08217099e 0x196e15280cb000e 0x21741e7856d0779)) (q (w 0x1ae4348856f001a 0x133c1d585430ab6 0x251c25586dc801b 0xe4430c84250e16) (w 0x85c15d800d0716 0x4fc09a84070662 0x1d04152814b0c1e 0xbcc176400d84d6))) (q (q (w 0x3435982428a87 0x1d0432d814b027e 0xa94065808304d6 0x20e1718738801b) (w 0xf2c2bb85410ab1 0x113c307861107be 0x72409a86110772 0x12ac235465b8c1e)) (q (w 0x8040308269089e 0x196c30a46b38fa2 0xf0409881a50d66 0x71c0a5813f032a) (w 0x9ac3a083310392 0x196e00682a5000e 0x4d41ef8977089d 0x18441dc83cf0792)))) (q (q (q (w 0xc3c29e85af001a 0x196c15d833100be 0x11c2359c26b0e82 0xcb435986150402) (w 0xc3c29e851b06ba 0x85c30783c10576 0x17c0068331054a 0xf1416646b38cb6)) (q (w 0x24b412382c30402 0x1d0432d86b30296 0xa94065800504d6 0x1a042ac400d801a) (w 0x47c05983610a92 0x184419882170576 0x11c0a5860f1302 0x71c0e481490012))) (q (q (w 0x1d0400682e1054a 0x25b4195400d84d6 0x82400281528663 0x100e21d840282a7) (w 0xf8a172c2f105c9 0x121c3bc443b8296 0x4fc0a4843b0012 0x1f4417081c9038e)) (q (w 0x1ace04e84708cb7 0x5fc1e08009023e 0x96409981c70302 0x8dc0a4814b04ba) (w 0x9ac3a0865b0476 0x199239cc2a5001a 0xc3c35c87798ab6 0x1c42e882bb063a))))) (q (q (q (q (w 0x52c307873900be 0x1842ec8613042e 0x3413587410cb6 0x804123465b854a) (w 0x1f7e17087398196 0x1d0432d892d8392 0x1dea32dc2a504d6 0x21723bdc1f50402)) (q (w 0xaec187853d0a36 0x91c0a5860f127b 0xb84065805f042e 0x1c42e8831d054a) (w 0x18424b6c26b0e82 0x49c0c08671129e 0x18412e85d90266 0x174402f81c5114a))) (q (q (w 0x18544b681f300e2 0xb8400686130cb6 0x253e152826b0e82 0xa944a782370875) (w 0x18544b6826b0e82 0x253e00686130cb6 0x184249ec2171279 0x24f430747d58faa)) (q (w 0xc7402f814b12ef 0x185415280710ba2 0x25e613587410c26 0x6041e283d712ed) (w 0x229412e84ab0266 0x174418e805f038a 0x25b415281f300e2 0x34309865b0c2a)))) (q (q (q (w 0x253c135874105c2 0x253e32d800d12f2 0x4ca4b6c1810265 0xe440c08619107e) (w 0xf341d5861107be 0x1a542ba855b05c6 0xc6419985490d22 0x4fc30782bb1126)) (q (w 0x7240e381350296 0x184c3a08615129e 0xa9410b826b099e 0x1e0232dc65b001a) (w 0x10ec12247818726 0x25de4598040929f 0x7240e381491165 0x16a2459c09b05c2))) (q (q (w 0x183c1f084a712ae 0x90c09a814f0492 0x185c10b84cf048e 0x196c00686131166) (w 0x22ce152826b0e82 0x1024abc1230bcd 0x32c4bb4041808e 0x1d0415288b3019a)) (q (w 0xaec36548b384d6 0x4d40a5860f07c2 0x2cc06582e10392 0x9ac3a082a5042e) (w 0x196c00686130c2e 0x22ce459811f12ef 0xaec1e68573061d 0x4d40a5860f07c2))))))) (q (q (q (q (q (q (w 0x15ce1358741054a 0x49c0b786bb0d9d 0x24f42ec82690c1e 0x91c30a80610426) (w 0x85c2b9892d0982 0x17c32d8617054a 0x1c42e8831d00e6 0x9ac3a089771166)) (q (w 0x1012006c00d0c26 0x1b3a2b9c3d7059a 0x4ca32dc3df056a 0x11c08f46bb92fe) (w 0x169a459c073038e 0x12c0c847578eae 0x2ba025c4150826 0xfc4258492d86aa))) (q (q (w 0x8fe0f9823e927b 0x240c4bbc1490011 0x9ac066894092f3 0xccc4664941854a) (w 0x25fe10c824292fb 0x10ec12049818962 0x10f221dc1f5090e 0x18da4c1c41505ee)) (q (w 0x340e68217099e 0x133c31a46378632 0xc6400681cd042e 0x240a484988c6b) (w 0x199c17082a504d6 0x165c33f8664930b 0x174403085d9042e 0x964099866703ae)))) (q (q (q (w 0x165e0068167054a 0x131c20a84730fa9 0xc644a986150786 0x1b4430781ab034e) (w 0x964099819f05c2 0xa94006866702ce 0x105c024811e8ccb 0x199430c872d0c22)) (q (w 0x26140d58319039a 0x4cc333819f05c2 0x340b382a504b2 0x8ec0e540498b2e) (w 0x67c33382e10092 0x59c15282590266 0x24bc1ee4049801a 0x49c3c085e68b2f))) (q (q (w 0x26c0488615021e 0x1842ec82470402 0x75c2e881a9034e 0x32c0b382590266) (w 0xa9400686670092 0xb74171873e8093 0x133c15d81270f0e 0x52c3078319042e)) (q (w 0x75c0d585d10092 0x176412c8133033e 0xa9403081670c2e 0x253a024c667001a) (w 0x1cb405986190906 0x146c2c6861506c2 0x1a5429e86b90666 0xa9410b82bb0ab2))))) (q (q (q (q (w 0x10fc333800d039a 0x11120d4c2e30632 0x13b43b1889305ca 0x156c2b086b90d22) (w 0x73410b84cf0756 0xb9615d8319001a 0x10ec241869f0265 0x6f40c689028877)) (q (w 0x209421d83c289db 0xe442f3861910a6 0x734172838b0726 0x184427682bb087e) (w 0x3433383c70352 0x222436741a9854a 0x1dec2c0816b0a36 0x165c1db83c5081e))) (q (q (w 0x52c006821705c6 0x5d43088667054a 0x33403987450da2 0x23ac12089030166) (w 0xa940d4860f0296 0x12602486170cce 0x16342b782bb0da9 0x183c09a83e1088e)) (q (w 0xa9426788eb048a 0xc64333800d039a 0x52c30741a98092 0x18d410983e1048e) (w 0x924030816704d2 0x199c00682a50352 0x179a0d4c049093e 0xad43b98123021e)))) (q (q (q (w 0x11c01f860f0d9e 0x8740e583df07c2 0x9a411d86350436 0x85c267824902ce) (w 0x127c0598319001a 0xb8406385d90092 0x32c06680090cce 0x15ca172c2a50352)) (q (w 0x1de221dc77b078a 0x1b3c15a83610d22 0x10ec0ed816b0ba2 0x2cc21f800d042e) (w 0xb9412080c70bb2 0xb84024849f0396 0x32c06680090e8a 0xb9633382a50352))) (q (q (w 0x111c15d85050b19 0x133c172860f07c2 0xc6400681cd042e 0xb960d480490166) (w 0x11641db846f0c29 0x15bc1af83cb065a 0x11cc223858d0d22 0x8f4307863707c2)) (q (w 0x133c17281350296 0x199c00681cd042e 0x6a405980490632 0x250426f4049854a) (w 0x240c1098259048e 0x7740ec8133054a 0x3433380490c26 0x1dac16186ce8353)))))) (q (q (q (q (q (w 0x1c82172c14b0896 0x15242c1840b0836 0x85c15a82c306c2 0x232a205c0490c26) (w 0xf7c25385a90afa 0x85c267840b0d9e 0xedc0ba87450c22 0x96430b82490b2e)) (q (w 0x84c12382e50166 0x72c0ee81d90266 0x52c0d4800300e6 0x3433380490c26) (w 0xf140fa8241054a 0x6a400187450b2e 0x184c0ec81dd0266 0x199c00682a50296))) (q (q (w 0xc0c3ca42e58092 0xc4c2ac4303889a 0x203420c86110606 0x1a042ba83cf076e) (w 0x1341b083df0a92 0x4d40de80b30d96 0x7d400482410486 0x76409982170fa2)) (q (w 0x199c15d800d03ba 0xb9430780490c26 0x1bf411f4303854a 0x10640de818d0012) (w 0x340ee81d90266 0x1243098667054a 0x8fe17283030786 0x4d40e581751195)))) (q (q (q (w 0x15242ba8583079e 0xaec333821706c2 0x102e172860f0772 0x102c20cc0b3023d) (w 0xc0c30a823f0c22 0x1564189858a847f 0x203419e82af0562 0x152430a868108de)) (q (w 0x2cc06583610816 0x85c30883c1023e 0x84c172860f0576 0xa9411f8259043e) (w 0x184c0ee81d90266 0xc0e00686670092 0x47c37e823b0e89 0xa94333823f0606))) (q (q (w 0x1a0418d830a8477 0x85c15d83610a92 0x12430981df0ba2 0x47c059800d0cce) (w 0x8ec172860f05ba 0x18443e486188477 0x1b04171838b072a 0x764099821712fa)) (q (w 0x199c024861303ba 0x8b43e8423f801a 0x179c15d823f0c2a 0x240f9809d01ee) (w 0x4cc172860f054a 0x12430981dd03b2 0x8ec072800d0cce 0x11b4196893a845b))))) (q (q (q (q (w 0x4cc15281f5042e 0x12430981dd03b2 0x1764090800d0cce 0x7d41218061043e) (w 0x4cc0ef85d1054a 0x12430981dd03b2 0x4862f3800d0cce 0x48430a82bb047d)) (q (w 0x183c11680f90bce 0x48611d80e505ca 0x12fc298847308dd 0x203430c828d072a) (w 0x154434d83cf076e 0x4d411e86150aea 0x179c11f85490a8a 0x3e415d83610396))) (q (q (w 0x48405986fd008e 0x85c267823b01ca 0x4cc172860f054a 0x12430981dd03b2) (w 0x91a090c00d0cce 0xb840e080cb03e6 0x76409982a50242 0x199c024861303ba)) (q (w 0x5240d4400d801a 0x199c152800d0006 0x12604a8280801b 0x113a04ac6cd0501) (w 0x10cc26541218822 0x85e0f881328353 0x8b627084f9017d 0x7fc40e801f0485)))) (q (q (q (w 0x81e10384c68477 0x8fe16982d1096d 0xa364c181ab0829 0x902152c4031269) (w 0x51c10b42e58296 0x165a181c243048a 0xafc25f4395828e 0x24cc34942bf870a)) (q (w 0x102e14982808807 0x10ee12d813f0489 0xee4446859d08b9 0x120c258443f83da) (w 0x182404186028897 0x1c6c11740838c0a 0xaa41dc8139111a 0xd043f4445983da))) (q (q (w 0xb1c0ad83ef05e2 0xf3c207846108ba 0x5dc22c81b50796 0x160c2ba850b0772) (w 0x8bc28a86f50a32 0xaa6154813903da 0x237a163c3f1104d 0x712178c00902aa)) (q (w 0x192a1f7c13502ea 0x3447f445989b2 0x138647e84d088df 0x13b600684d50b8d) (w 0x203227cc0750395 0x6143fd450583f2 0x1d4424886c68a2b 0x1bec02480088a33)))))))) (q (q (q (q (q (q (q (w 0x904121801f0446 0xe7a024c219043e 0x166089810f00b2 0x20ba298c33311ed) (w 0x1dc018453d88e6 0xb8c30d407785aa 0x1586187830d0576 0x11b22b7c0070409)) (q (w 0x1b7c4bc457d83fe 0x1c445b45818db2 0x1676098873c8b17 0x47a304c14b0e49) (w 0x248a31ac075018a 0xc7c21046378316 0xf5416487b2863f 0x199616482c28843))) (q (q (w 0x199e1eb89210ae5 0x7ae20a817503d5 0xf2a349c0fd0011 0x6340e3469f8272) (w 0x13ca366c7030d97 0xc6432546d5801a 0x1b7e0a188ae8db3 0x76409946fb877e)) (q (w 0x47a390c1dd0e37 0xcf2396c0c101ee 0xafa39ec471068e 0x236215fc69b0aa2) (w 0xb5422a469b8eca 0x5437c42d585b6 0x86c11080df01b6 0x1d8e00d88d48e7f)))) (q (q (q (w 0x12023b9c3931155 0x20dc25b43418682 0x1206131843107fa 0x132238bc00d0e2d) (w 0x251c3dc47798906 0xe4c324478182de 0x4dc1174787801a 0xdc41d54137849e)) (q (w 0x340bb871e849f 0x8d402f841886e3 0xd04230471f8372 0xefc484434188ba) (w 0x1f5604f82048f2b 0xa3c07580e709c9 0x39e09584e30a56 0x165a075c42508a5))) (q (q (w 0x6ac20b44e3877e 0x10d4419452b833e 0x219a21ac45308aa 0x1fee21a87e9864a) (w 0x25e2412c02700fd 0x237c25e482f81f2 0x12f60a588eb0482 0x1c4396882f023d)) (q (w 0x17c42b482f818e 0x214e10d84c69067 0x214a3c0c1dd0f01 0xd143e14853843e) (w 0x7d4245846d0486 0x130646f84c08f87 0x16fa433c3b908c1 0x30c0044889900e))))) (q (q (q (q (w 0x112c16b8872915f 0x5bc3d548738d4a 0xefc0fa880c8f57 0x108e2c4842291ef) (w 0xfce1f9832708a9 0x97c1fb8377096d 0x23f61ef844a8b13 0x229238cc2e30e31)) (q (w 0x21d422748ff827e 0x248e297861890eb 0x117a497c1a70545 0x62407f49418666) (w 0x25f615a83da81ff 0xa0414281a10545 0xd7c196857c930b 0x90c4c280b30092))) (q (q (w 0x694141498783fe 0x105a4c5c1af1313 0xaec294442f885e 0x263604e88c08a53) (w 0x119623284671215 0x263e0d781a70fad 0xc229ec53d08bd 0xc642e9499185b6)) (q (w 0x5d42e145d38636 0xf6a2e1c3cf05ba 0xb5c1bd499387f2 0x265625984b10696) (w 0x16e24cbc3910a8d 0x75c0e345b98722 0x2dc3f2499982fa 0xe0c074847b1337)))) (q (q (q (w 0x25d42a3889308be 0x1a442f386150666 0xebc2ad85990a9e 0x4fc0e4447b8ec2) (w 0x1e840e4499d83b6 0x265c30a499f827e 0x18e631c8614932f 0x98425949a18c22)) (q (w 0x1d6409949a38922 0x269e15a8892934b 0x96c4d4c2570265 0xe2c31e49ab8486) (w 0x18f626384cb08e6 0x12ca04ac09504fd 0x78c22749ad906e 0xa5c40c49af87fa))) (q (q (w 0x262614b89889033 0xf044d8c42b106d 0x112c1ba83f90b4e 0x7e409982630eb2) (w 0x222421a49b38906 0xa0c437819f091e 0x26ba444c2971312 0x1c3c3b049af8902)) (q (w 0xc64309470f8c8e 0x26de03185d0936b 0x4cc0ff8989040d 0xd5405849898502) (w 0xe442eb49b9811e 0x26f61aa86d69377 0x912402c2911009 0x1b6e12d81e30db6)))))) (q (q (q (q (q (w 0x4ca4d5c2171355 0xbfc24088371346 0x120626484c710de 0x6a24dfc1770f2d) (w 0xc9441b41a9853a 0x1a361c6868c864b 0x105c075880711c1 0xe3415549c1884a)) (q (w 0xfc425b49c3871e 0x8ec3538008938b 0x200407546a783fe 0x4cc0c288449003) (w 0x223c4d189c78f2a 0xddc3d888a09393 0x272e1f8893d096e 0x60a4e6c23b0011))) (q (q (w 0x61420a49cf852e 0xd3c36b49d19316 0x4ca36bc0e101b6 0x1e3420583c1028e) (w 0x273c0ff881d0e7a 0xa0c0d1810e8817 0xa540c149d3852a 0xa0440b86688307)) (q (w 0x27561498820902f 0x1b5a4ebc2190265 0x3243dd8245002a 0x1eee0f087f08daf) (w 0x20dc15983fb096d 0x27661fe84b68fe3 0x3824edc0ab01b5 0x162416d879b047a)))) (q (q (q (w 0x12dc259848f0566 0x241211ec25f106e 0x1ea16dc29d073a 0x17d4312490580a2) (w 0x277612b879a8beb 0x1cf24efc12f03e2 0xe524f0c2430186 0xedc38349e3877e)) (q (w 0x5bc0b083d68e0f 0x222e41a888a93cb 0x600084fb01e9 0xc1c2e083690755) (w 0xe441c2863f066a 0x6045800081eb 0x3ec08f80c5102d 0xefc48086448117))) (q (q (w 0x10444d9827e860f 0x13ee4a98909085a 0x19163ec89b11345 0x205e1b289a707b5) (w 0xe84014834b01b9 0x10b417f810b0266 0x2423184c70992 0x46407d8103119e)) (q (w 0x9fc14188db03f2 0x132420887568217 0x268c4d249b1898e 0x254c216842b106e) (w 0x1b5c00449a58906 0x26ce37080fb0206 0x19c08f80e501e9 0x19fc28681b900be))))) (q (q (q (q (w 0x3d632f84d10aae 0x6e620e83190b1d 0xe2c1d284430991 0x93e18b824e8887) (w 0x12ca2c7c26313b1 0x24fa4ecc261090e 0x1ddc2ac493f8272 0xd5406f49e7927e)) (q (w 0x97c41b87f10966 0x13843a1871e8fe3 0x1c7e268851d0a1a 0x12c23a1c2910265) (w 0x120c13189e987f2 0x27b607c878493d7 0xfac1f4838f0d19 0xccc23043eb8ebe))) (q (q (w 0x9b4117468d83da 0x27be268851d09c2 0x272e4e583f11301 0x27c63c785890b7d) (w 0x4424f9c3910c4d 0x12a0d6c2a1035a 0x19ba4fac4150342 0x19be234846b013e)) (q (w 0x1f5623487d508d5 0x201c1a887ff0741 0x1ea4fbc4c70996 0x14e06c883700a6) (w 0x169a06cc4871279 0x12cc258837507a2 0x27ee07984e493f3 0x27f620982f50995)))) (q (q (q (w 0x222a4ffc9f50aca 0xa1c411488b87e2 0x8fc32a85bf082e 0x195644d848f096e) (w 0x4ca411c9f513f9 0x51c41f89f5931e 0x97c12283f113e2 0x1ffc36b49f1818e)) (q (w 0x1b5e225874f10ee 0x1c7c0ba8103119d 0x1f3c38f487789c2 0xedc43b471f8eea) (w 0x171c2ba81390a52 0x9fc23184c68f9f 0x103c20481750836 0x19ca43bc3b7078a))) (q (q (w 0x61409982f307ea 0x1094382880b0aca 0x15c2405c3bf0a0a 0x184a2b8c2bb0772) (w 0x15d40e6862f13ce 0x197c2e384e10a82 0x15c2270c13905c6 0x1f524f3c33303da)) (q (w 0x120c35a8481042a 0x184c4f386150d8e 0x5dc270875109b6 0x1ad62fb81390c02) (w 0xc5c03381b30e3d 0x5e42ac8311062a 0x197c27085410aae 0x2172270c13905c6))))))) (q (q (q (q (q (w 0x15042a585590752 0xea61dc85290aee 0x275415882631359 0x185424184810b4e) (w 0x1b1c26d86130752 0xf0435a84e10ea2 0x18442fb860f09d6 0x31442b83888753)) (q (w 0x17c03288ef0eea 0x107c15a82bd056e 0x107e171862f122e 0x4dc23c819d01cd) (w 0x14c43b3838906e2 0x197c2ab833303da 0x171437384d10a3a 0xd8415a88ee81cf))) (q (q (w 0x27ea09bc0b3018a 0x18fc147437181e2 0x9dc106819d0726 0x143c1b88521070e) (w 0x39c1dd856b0ada 0x222c30b836b1012 0x103c1db841f0c26 0x155c27885830e32)) (q (w 0x13442e385410a96 0xb8c2fb86b10cbe 0x39e2f98177078e 0x98413189f50901) (w 0xfc41e2844b0906 0x83626d86131116 0x18ea147c7510d8e 0x18bc20f82b51092)))) (q (q (q (w 0x17cc445861306e3 0x27ac09943bb85c6 0xf143ec8877052e 0x107e1db84090836) (w 0x118c4c7883d0961 0x21ac142828307e2 0x107419680e50c26 0x107c30c87670c7e)) (q (w 0xf14207840902ea 0xb8c35883bb076e 0x240408f43bb8c22 0xe2415a80e511de) (w 0x38220fc3331126 0xfd41eb883502c6 0xb8c1b8448193ca 0x11a427a88f086e3))) (q (q (w 0x128412484730b4e 0x120441383df094e 0x107c30a83710c26 0x150417185f3026e) (w 0x163432f85570a96 0xdac35884f30b52 0xeac18a877486e3 0x21da270c24f0b96)) (q (w 0xe4c30c85e70532 0x103c0bc84e10722 0xdac4048371076e 0x160c30083bb0c2e) (w 0x152c2ab867f0b1a 0x13cc2e380e70a82 0xb8c1d4828f0cbe 0x39e35885f30c22))))) (q (q (q (q (w 0xa3e42f88f90a61 0x13a40ae815b13dd 0x11cc2dc828b0512 0x2424485856d0c32) (w 0x101c1478615077a 0xedc2e286e70272 0x15d449f83df0a52 0xc420aec5f70b8e)) (q (w 0x15b4273876900ca 0xef41978335017a 0xf9c42e835d06c2 0x24fc0ae861706d6) (w 0x15042a585750a52 0x101c2fb865f0b8e 0x1dd20aec4eb0c1e 0x1940338315062e))) (q (q (w 0xa26188830b0706 0x47c4d181cd00a5 0x11c09981b50086 0x105c37281750322) (w 0x17444d7828905ba 0x14342a0855712aa 0x1d3c2bc85770716 0xedc1e18529134a)) (q (w 0x136c309842513fe 0x18040ae87510d8e 0x4e427580e70d62 0x14e2f985f70c1e) (w 0x1da409cc9670615 0xd9c05e80bb02bb 0xccc42f836306d2 0x197c2ab854b0a82)))) (q (q (q (w 0x67422081d4836b 0x14241c885b90976 0x242c2b6861908e6 0x6d430a83bd1212) (w 0x14a449f83b702b6 0x15042db857512aa 0x1f3c32f84f30b8e 0x13920adc4070bee)) (q (w 0x17042b5831100ca 0xcd405e83bd07ce 0xd741b08529127e 0x171c2a0854b0aea) (w 0x185c1b5885f0cbe 0x183c20385f702b6 0x12a42c7415b89d6 0x61417982f50266))) (q (q (w 0x109438284130aca 0x25544d785d0833b 0x15dc14b85410266 0xedc1e1852909f6) (w 0x136c3228613033a 0x14c0ad87510d8e 0x17dc35885f30c1e 0xf7c431405381ce)) (q (w 0x106c215863b106e 0x7ac095415b93fe 0xaac20d819b03a2 0xf7c18f863b088e) (w 0x1d7c1b2836910c6 0x56c30c8391072e 0x17cc44586130632 0x56e30085f70d62)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3062420740409147867142),(5,12550848575),(6,516155),(12,96768768532615),(17,128106460790951),(23,954875282531164297),(25,62871522110316104501043340),(28,1085497268139172013),(32,792729752087707787),(36,134702725259445),(37,8707921672960638042284),(39,6789199049178161004692),(41,126456052433049),(44,76170148901971942800785553),(46,53199082445646305766228104),(48,12416393279),(59,941344690694856838),(65,73148646198841735922532366),(68,1751928294405693446),(69,73450914358082910672855182),(74,8633923006042299809964),(81,85837127663781805736271891),(82,1058448728715903115),(90,3099390813939353968646),(103,1099011912359174291),(108,9187573055923462537397),(115,128655075688601),(117,1139543212648169648),(122,45339441165015505200078886),(127,846779546028187787),(131,1121528814205796553),(132,102816485294234),(133,76473524266694397218078873),(144,8892389116999019921579),(149,222104838832168),(155,846820810676030924982519521368),(156,12766651150216322433094),(162,100616656593031),(167,127004801458239),(169,599232499111751435999570624679),(172,891425031574052344718489616454),(173,4103816286279509075850028140002117380388102272),(174,7018540693711419509474020462575622),(193,842268248611438731),(201,8633918497494601515146),(206,626472924403062543462883033241),(212,1139543211641249949),(214,623988277693617491513252724884),(219,91277847263391892245962766),(220,4612208498113751351388),(233,95665095319569),(259,9335169527061367193780),(262,76473745623143320732770433),(263,62476312257366017395436919340032163912),(264,4722762844718978277402),(267,842273747646120104),(277,9335151511563211866284),(278,1992356458997280227334),(285,1094477526137757831),(286,626472923037769266239175450777),(287,136903225057464),(295,1585337445699518537),(326,9298240006267967250602),(338,5111781311226231937892171847663784),(339,84122774159498),(340,2434173912501107104681488659439663),(341,222656742391880),(348,139104597278893),(351,1032515441575166157706788044826),(355,75264524642109965081100456),(358,127008761258150),(362,132504641470601),(365,139101979648157),(368,11745247375),(370,1040432681274720431),(371,9150508399648887193748),(376,69519950035413760782516358),(379,129207784546474),(385,8523238036351483216022),(387,73450914551737696126328975),(399,13577380167729594302541),(400,1040455770549117063),(401,1058470169796796554),(402,9187564035528591614097),(408,977396031527518352),(416,921139219441970303187357696050),(419,133605831123122),(441,36574175471417936736157721),(446,16644776088),(447,1094478076094660755),(458,1040455771018829958),(459,193522435792976),(474,9150670557827942441133),(489,138548129792081),(497,9187577558973266985127),(501,36574175480429534440226860),(502,4427691501835755511848),(503,96768767647783),(505,1085494517279621265),(513,842274846889312426),(517,626471109021855054335778635915),(524,10335928343),(527,57496047973778669548427110505360588874),(528,127558852821201),(529,37480832969660159670714408),(535,1058458625931321514),(538,9187564032779745624237),(540,792729753027223687),(541,824254950418882710),(543,287236849716500806075570118703),(545,626454484114835776226176991265),(549,1139547611231748280),(556,544983938792669216),(562,9187573052623585460403),(567,11437499272096421175334),(573,4908729400066199609307111901888537),(574,4464630030376622096410),(575,1044962120432017577),(576,8892371099298083053718),(586,102814606057614),(587,16912711773),(588,6862977020473640075402),(593,101716571013289),(606,1040432681274704047),(608,828762948562706598),(609,136355885326525),(614,9335151509361906786461),(616,28992077886),(617,4612231017210124419128),(622,213856219643910),(623,100615448510598),(624,7139725129709399107533661397925894),(625,1094503917570801798),(628,224853617901608),(629,1884231),(630,233104854622267),(631,2810167),(632,3547451),(633,27717009470),(634,133605831155925),(635,3186967),(636,96218677297287),(638,3547421),(639,3350817),(640,1504248460398968846),(641,3186987),(642,1139544311555645621),(643,3350823),(645,3481903),(646,3547439),(648,168776242905094),(649,3383607),(650,1139539913509134509),(651,3449143),(652,16443154561),(653,3449175),(654,3547447),(655,3383611),(656,4722645739035850784794),(661,129206173704365),(662,1090000867430719627),(663,68725382823968),(664,1666395641519497271),(665,788223954242453654),(666,76171477315286115515269330),(667,224306009833544),(668,1121529911972389045),(670,111834825621627465345155122),(671,22482518078),(672,3514703),(673,14027415690),(675,4722884447410233540630),(677,3514711),(679,3383643),(680,3416411),(683,3514715),(684,183625623330896),(688,1504330933837889550),(689,576511335744536638),(690,129758144512204),(692,481941791152160848),(695,837769598330101899),(696,4243233078743677681702),(697,9150666051479267508390),(698,3481959),(702,1099011913835569335),(703,3416427),(704,842274297670402223),(705,3481963),(708,1121523314298642585),(709,132502896590993),(711,1121528812863299737),(712,102816283992218),(713,837771247530205330),(714,576501438931779598),(715,127008760971398),(716,3383667),(717,55617229232785142051913864),(718,136351858401432),(722,205060126621702),(723,134156727894228),(725,1121528813870399654),(726,102816753819802),(727,3449191),(728,1094503917638443174),(729,190222692925466),(730,23287824446),(733,1121530463808970968),(734,1094477526070509718),(735,1139540462124204220),(737,108207531289135952628637734),(738,28186771518),(739,28455206974),(740,23019388990),(741,576519582350196798),(742,85771571306524),(745,16107307089),(751,127555698098265),(762,9150639005139001606187),(766,136351656386614),(772,1067480117562171565),(791,183626025746502),(792,14832836817),(793,3449209),(794,96217603448967),(795,1058449279075877039),(796,1058473471284658290),(797,202317723697256),(798,626468993438311981213718872096),(799,190223900819482),(800,38690090862199911957856288),(801,828762948495417479),(802,9335174026809415475353),(803,4722911482202137542712),(804,576511335207518240),(805,576509136184262688),(806,38689869460746876463071270),(807,100617260703894),(808,1085496717980590253),(809,9150666051479267770566),(810,427436694738969778115239857848346793697330),(811,3023183),(812,38690238422652148112670768),(813,1040432130981437511),(814,1058448728514674830),(815,28723642430),(816,4722645736836559159318),(817,101167351095319),(818,14027382918),(819,74962256293718159898493070),(820,1094477525801844870),(821,9298276030114432434290),(822,1062978716085379211),(823,9003105606937009922230),(824,139104596893867),(825,1139543212648366288),(826,1044962122311065775),(827,1139547611231568050),(828,103914385932346),(829,134154512908402),(830,1278045),(831,3514721),(832,3481935),(833,4722780862419378454560),(834,3416379),(835,4722929492203875557405),(836,86322065850502),(837,10537361542),(838,1666395090622832695),(839,1040432131049119914),(840,3383639),(841,842259452384067718),(842,396361852554657862),(843,1040432131183337622),(844,45634766307334),(845,579425760714622238660811366566),(846,9187573042176412975271),(847,13208337187768711438383),(848,1085489020191482032),(849,213310893555784),(850,1139547611231617208),(851,8965964399369474465938),(852,842269349062525062),(853,102814740201606),(854,12550627462),(855,1058448728581857446),(856,12215238719),(857,1094498966211616915),(859,1094504467595583658),(860,3383631),(861,828762948294213779),(862,576511335341735962),(863,14295900304),(864,517964540588638234),(865,9298280537558256320614),(866,1139547611231748312),(867,2031745),(868,1085494517078286505),(869,1058442681200525451),(870,1058470169058599051),(871,1044962120432017583),(872,1040432130981970062),(873,1982547),(874,27717009467),(875,344407132474580822651773583682937652830361),(876,576522880616480800),(877,72845455301567721759752337),(878,9150670557827942449320),(879,1121523315976298665),(880,842274297670213779),(881,132505715417264),(882,129206173802669),(883,3449203),(884,792727552393306248),(885,136351858475181),(886,833263249520951440),(887,3039543),(888,15200693644016407478328),(889,113643749955256794804297784),(890,3416435),(891,91277847263391892178780174),(892,977373487780929670),(893,9187573052624927580329),(894,12282159242),(895,8633913992245169733770),(896,129207784136843),(897,129207784038539),(898,1139543212648317098),(899,127004733890631),(900,139102985822269),(901,1139544862318485724),(902,139102985822317),(903,626454484114835773477397921824),(904,139104060407989),(905,103915594293390),(906,96218677321870),(907,11585073225236054728730),(908,1630362445917151279),(909,1085466478122492072),(910,139102986403949),(912,132503232192687),(913,9335169526511208620205),(914,130303873360038),(915,13873000952519625211960),(916,127557308907632),(917,14020088508102268911676),(918,86321931640974),(919,85770296074299),(920,121510599164104),(921,69519950030907412308934790),(922,1044953869195321459),(923,1080963428250878096),(924,133602945056915),(925,851282596235452572),(926,133605830836370),(927,57128423454842468250599568),(928,12483674175),(929,851283145454321821),(930,129204361674891),(931,1914089222441615402),(932,136905573728361),(933,1094477526070542490),(934,139104060383445),(935,1139547611231781084),(936,2064513),(937,14564253830),(938,1585329197147226129),(939,134156727894237),(940,136905573990569),(941,1094498968359362743),(942,828762948898046099),(943,62128581705790),(944,576511335744389152),(945,1049465169229701263),(946,70729023428980979902275750),(947,68724980269118),(948,378343605217148934),(949,127007620407462),(950,1099011915513651410),(951,1139544860908822701),(952,1121528813870252208),(953,190221015015453),(954,373840555345526790),(955,132502963167313),(956,1139547611231649980),(957,73448995856160252103032966),(958,8523206506205483950226),(959,134702725243050),(960,9335137971074227364009),(961,4280162592940008030282),(962,84672462856331),(963,576504736728219677),(964,10335993871),(965,576509134976057373),(966,8966176068551893532811),(967,1121528814205984976),(968,27918336062),(969,1040432130579177622),(970,9335174031210683621558),(971,4722645738485490991130),(972,1121523865061089449),(973,8486331036855090659496),(974,1085463729074913426),(975,188023401283666),(976,824256049930616982),(977,3394597271413970960406),(978,950360688727310483),(979,1121523865060974759),(980,1121523315976634537),(981,1040455771153162409),(982,1121529913046130869),(983,1121498023584923801),(984,1094503917638443208),(985,127558852821192),(986,1855553421395558480),(987,702640164132347921),(988,1053944579802652841),(989,1085496718383227025),(990,76473745650166570851860680),(991,103366643826845),(992,9187573055923462799573),(993,9335146997514868547765),(994,133605830336595),(995,1040432681274515591),(996,1139543212648267957),(997,134156726722611),(998,102265051635847),(1000,133603012305043),(1001,188030649557080),(1002,9003105606937009897652),(1003,1121528814205984944),(1005,188029844250706),(1006,3023195),(1007,1094475326510383247),(1008,129207783759947),(1009,188021991727129),(1010,378343605150040070),(1011,6899915548466227757198),(1012,132505379938449),(1013,517973337956999256),(1014,576504736929546265),(1015,1657393389933256808),(1016,9187564028380021203094),(1017,196819561537634),(1018,1139544862318485692),(1019,1062978719844114637),(1020,103915929870504),(1021,9187564032777598115985),(1022,8929066404873044705419),(1023,139103053611165),(1024,76473450479729097026371729),(1025,132503232192657),(1026,1103484725190959258),(1027,132506990485680),(1028,1540414696908734471),(1029,9335147008513407770811),(1030,1139544311555596466),(1031,38690238436154701194428448),(1032,8929066404872709161106),(1033,1139543212648243404),(1034,1099011914909311157),(1035,12618617908539040252019),(1036,1139539910891774106),(1037,9335142504913780211913),(1038,1094477526137757862),(1039,65289816507438526236926088),(1040,1139514622124392616),(1041,76473266012298257213374638),(1042,7674638252319962153095),(1043,8560329705972183711912),(1044,1139544862318362829),(1045,8929061901822569136274),(1046,1089998115900416135),(1047,6789226074074728571025),(1048,136905572950073),(1049,10066550799),(1050,127558852821209),(1051,136903761952921),(1052,103916265373864),(1053,1139539913106604205),(1055,1139547610493149365),(1056,124258908258418),(1057,1139547609687875765),(1058,8929070911221921120426),(1059,4722888963654916128830),(1061,76473487157030168680571050),(1062,1612416766616059942),(1063,1121529912375042229),(1064,842273747780214938),(1065,139104060121269),(1066,139100905865373),(1068,3099390813941367234566),(1069,378343605150343191),(1070,188024206712920),(1071,576523981134954558),(1072,8966176069101918019757),(1073,75264192600716640590872729),(1074,1139539913509036205),(1075,13651108587333000773682),(1076,1094478076094898330),(1077,1121529911972421813),(1078,6494033123002691993736),(1079,1139544862318100653),(1080,1139514622124433576),(1081,76473745663680668939780273),(1082,76171514199765411257778348),(1084,1085496716772614289),(1085,900817241917956230),(1086,1139547061341741273),(1087,121509726724252),(1088,121510599155912),(1089,1121529913046376658),(1090,1139544860908757149),(1091,1094477525197996179),(1092,9335174030107950293146),(1093,9187564043226314031257),(1094,13355929156955920621615),(1095,1121523315305160857),(1096,188024206589974),(1097,188024206590022),(1098,8965964399367460831366),(1099,1139547609419415733),(1100,1139547609687883957),(1101,9335174031760506552529),(1102,1139544312226742453),(1103,14832787602),(1104,1135041812513890484),(1105,1121523863249158325),(1106,8929061902373466046630),(1107,792729752825897095),(1108,1657395039200673840),(1109,1558296054108479517),(1110,74962367014719950362837190),(1111,824242854582894726),(1112,1058448728716075162),(1113,96768768524427),(1114,190222693007386),(1115,1085463728873414798),(1116,1058449279075868826),(1117,1094503917571219660),(1118,72846377854976078946623630),(1119,1085463729074946190),(1120,14564352146),(1121,1139544860908757171),(1122,8892398125847945208020),(1123,1085463728604979342),(1124,1044962122311000233),(1125,199018786078762),(1126,396361852151971866),(1127,129207784259722),(1128,990895282651816076),(1129,8597119583838369095820),(1130,1049465169229701254),(1131,1121529913046163637),(1132,1040428282691272873),(1133,103366643761299),(1134,1085497266528559277),(1135,96768768655499),(1136,114912589840528),(1137,98416425255046),(1138,8966135548799832473746),(1139,8633913992245169840270),(1140,828755250638954631),(1141,1040432681274695830),(1142,1085495065357689003),(1145,1040450824424702118),(1146,1139544860371943580),(1147,9335147005214604058805),(1149,1878064824006098994),(1150,1139547611231354985),(1151,73146875104243433854066857),(1152,127008760782983),(1153,101167352037514),(1154,6493961058811382947976),(1155,1139547611231699161),(1157,9187577560622870315190),(1158,183625354706958),(1159,13577380161131920097297),(1160,1058470171474722986),(1161,1121530463204548777),(1162,1085496717980573866),(1164,1099011914573693074),(1165,3039585),(1166,9335151513209392218258),(1167,103366643761291),(1168,128104850071694),(1169,138544371187744),(1170,846779546095444141),(1171,842269349196808334),(1172,842272098110234792),(1173,824256600088977543),(1174,1103480874954039442),(1175,1135011022027235484),(1176,1135037413930442924),(1177,102816753819818),(1178,9298244509318241452204),(1179,127008760971407),(1180,1245273),(1181,3246996286779089461274),(1182,1121530463808970936),(1184,203417436708914),(1185,12483739711),(1186,102265051127866),(1187,1139543212648366256),(1188,8486335539904828006570),(1189,183625623142470),(1190,851283145991192733),(1191,75264635363083714307678358),(1192,80274080784522),(1193,1139547611231781052),(1194,183625354436625),(1195,10469253145),(1196,138554169589835),(1197,1103483076057931942),(1198,9298280541963685331113),(1199,2031705),(1200,846779546430816403),(1201,8634098642579275219111),(1202,102814404690054),(1204,6936818041062713122950),(1205,7969822201690302128264),(1206,1058444880224018600),(1207,14564303000),(1208,9298276039463032750258),(1209,73146875099735434166681735),(1210,4243147488357169471514),(1211,824254950284607626),(1212,828762948495360138),(1213,1179729),(1214,127558852329543),(1215,1103483076057931926),(1216,9187523484988258820246),(1217,9298240006267967209642),(1218,9298001285247925452954),(1219,6937208079677814569283746054488152),(1220,626472620216036571570293244058),(1221,130304678666394),(1222,14564352155),(1223,1121528813870096557),(1224,1049431081818857606),(1225,1121523314097201318),(1226,1121530462466408600),(1227,8928800661153108983830),(1228,842269349196734606),(1229,3099390813389598154770),(1230,824254950418817166),(1231,824254950418858126),(1232,1044962120431452266),(1233,1139547609419391129),(1235,188029843955800),(1236,833266547921584281),(1237,6899906536868456636566),(1240,9335151513212546416811),(1241,842274297670230169),(1242,1966161),(1243,9664061455),(1244,1103480875222524053),(1245,138548129538064),(1246,134702188167317),(1247,38689574110155523280461850),(1248,9335137998011658223760),(1249,27179851848),(1250,1121528813870317752),(1251,5132066194896351881536618664198312),(1252,5132066194896352007637958321946777),(1253,5111783787106236708140339627761814),(1254,8965959894120512241802),(1255,1139513521673027723),(1256,1058470169796780186),(1257,842268248611438740),(1258,139100906021032),(1259,134702188298408),(1260,1121529912375025817),(1261,6789217056979600720008),(1262,69519986951421556008747161),(1263,8486344547654174097561),(1264,8966135534505979953305),(1265,8966176092741149466758),(1266,127008761127081),(1268,1121530463137497257),(1270,86321730297995),(1272,76473745654671270728884377),(1273,138554169442397),(1274,9187564043223831052456),(1275,9335137998563293233328),(1276,75264635376620351780085913),(1279,9335115480016876945582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076050,get4 s2076050 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076050 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xedc1df868d0c29 0x4a427f8536836b 0xe341c783e903a6 0x18ec22c84450726) (w 0x109430983190ebe 0x13cc2c689ff0836 0x185445d80de8253 0x23141248475015a)) (q (w 0x4cc25384a1084e 0x209c43c83df0096 0xc4c18d84810ba2 0xe443af83ab0c26) (w 0xdac09b81290c32 0x1b9c0da815b0c2e 0x19fc278858d0b52 0x134427985c50a96))) (q (q (w 0x1ac406886010cbe 0xe3442d404b8bee 0x1d7c4498891083e 0x1ea4410415b826e) (w 0x18540ad83651392 0x17dc35886450f2a 0x4ca0dac88b0c26 0x105427481850416)) (q (w 0x14dc20d819b03a2 0xf7c18f863b088e 0xd941b488630f52 0x18641c883970ebe) (w 0x222c3098319036a 0x155c2a5804b0be6 0x13cc2c6865f0cfe 0x226c339419b8d62)))) (q (q (q (w 0x179a0dac3f1084a 0xe2c1c984c90cf2 0x223c4ea41d18972 0x7443af83651392) (w 0x74e13581b50c26 0x1f5c3c783250dd9 0x12ca0eac93d0b76 0x1d7c1b2888f0f5e)) (q (w 0x1b9420881d50c26 0xb740728281050a 0x18641c88767070a 0x211c0f4847303a6) (w 0xefc30a833308c2 0x155c373819b076e 0x12c358865f0b8a 0x104c16e841e8337))) (q (q (w 0x74e40584250c2a 0x22c08583070501 0xe4c2f380fb0532 0x184c0ad875f0c2a) (w 0x12c2fb813703a6 0x14c0cd861706d6 0x197c2ab854b01ce 0x7441c1408b8d62)) (q (w 0x2ec23984770ed2 0x224442382bd056e 0xefc30a83331126 0x9ac2fb808b076e) (w 0x66c30b836b0096 0x155c2a580e700a6 0x1852045c6b10cbe 0x12842398475102a))))) (q (q (q (q (w 0x1204413813307be 0x211a085c36b026e 0xefc30a833308ea 0x174443c810b076e) (w 0xeac30983130636 0x22c30c83910ebe 0x13cc2a5867f0b52 0xdac02586b10cbe)) (q (w 0x39c029819b0c2e 0x14ac3b588e08097 0x11bc09981350f76 0x7b432a824904c6) (w 0x10943c787d707e2 0x4cc14b89c68117 0x163c0af88168217 0x152c04586010216))) (q (q (w 0x168c2d0851d09e2 0xedc239851908b6 0x10940da87d70666 0x184c30a888b07e2) (w 0x1d4436384db0f2a 0x1ac407380530096 0x7842e8404b8bee 0x14e189831b08a6)) (q (w 0x18ea045c51513fd 0x20d443140e78fc2 0x4de28a81328217 0x15c20adc2ad1159) (w 0x91419981e9026a 0x97c0cdc0c70486 0x26fc30041b58096 0x7a40ff80e50e82)))) (q (q (q (w 0x17c06389e1023e 0x1d042ca41d38be6 0xaec4f081ff05c6 0x6d430a81d303ab) (w 0x1844307804b04be 0x18442f41b58782 0x23320f5c19b06d6 0xb8c07286470f8a)) (q (w 0xdac1248061023e 0x17c0e980c70576 0xaec171859483a7 0xf040f5861503a6) (w 0x18440da86170096 0x1840ea42898c1e 0x7ac30a81d30512 0x183c02581b50c2e))) (q (q (w 0x12da0dac3c10c22 0x171c1b28575109a 0xaec122885f026a 0x183c025825f018e) (w 0xdac42f41d38c2a 0x74c30b86150c1e 0xf3447e861883a7 0x171c0d9857501ea)) (q (w 0x4d407286010f2e 0x91408f81e903fe 0x17c06382bb0486 0x170c18840f584be) (w 0x142c34085750376 0xaec12281350b8e 0x17cc07a825f018e 0x21c11640f58096)))))) (q (q (q (q (q (w 0xdac2e4836106ba 0x34403280670576 0x2772032c6170452 0x21e436d813303ea) (w 0xc4c18c80b30c26 0x255448683610ba2 0x171c2e286810a36 0xdac30782bb0be6)) (q (w 0x74c07a80650c2e 0x17cc025860f036a 0x241e1870280cb 0x90c122801b03fe) (w 0x26cc37080c7023e 0x6d4032874100c2 0x66c30a40658096 0x12c363825f0c1e))) (q (q (w 0xdd42d3406780ca 0x1d4403386a50906 0x19402586c704be 0x672033c3c10c22) (w 0x21e212882313be 0xab404386d70785 0x97c06382450fe2 0x184c3a88067084a)) (q (w 0x12c03286c709b6 0x18ec386845e80cb 0x172c2c686e70716 0x22033c4f30b8a) (w 0x53c18186e1139e 0x90c0f480670e82 0x165c19983df018e 0x12c12f87c70216)))) (q (q (q (w 0x19444586130c2a 0x27e2033c611078a 0x31c12280670906 0x19e025825f00ca) (w 0xf7c1c187dd0fdd 0x222c309810b0666 0xb8c0328615078a 0x6e2043c3910c22)) (q (w 0x222c085861307be 0x9144fc847308c6 0xe4412f80c70486 0x12c0338619010e) (w 0x1d42033c61100ca 0x19e0328067041a 0x21e4ff808b042d 0x19fc1d582db0cf9))) (q (q (w 0x20fc2d083650266 0xedc1e88461096e 0x27c43098319010e 0x90c0f4823d0856) (w 0x97c0638245028e 0x22e12f89ca810f 0x13cc3b3858d01cd 0x53c4e8821681cf)) (q (w 0x42c1ef80e70e82 0x31c12281470486 0x260445040e784be 0x39c1e884b70962) (w 0x21c30c808b0c26 0x19419980c7048a 0x1854033804b04be 0x61c2428910810f))))) (q (q (q (q (w 0x165c004813313f2 0xefc4f187d10f5a 0x97c3e38589010e 0x21e033804b00ca) (w 0x136c309842513e1 0x19403380870ea2 0x1f6c12240678096 0x10c43c7408787ba)) (q (w 0x2fc27b86a28117 0xe2440482b7010a 0xe341c788911126 0x172c28d85510d02) (w 0xb8c2e287910b8e 0x27544c440bf8666 0x2fc3a0814f03e2 0x8a406880c70486))) (q (q (w 0xdac36380650096 0xe542cb80670c2e 0x1f1c3088615078a 0x6ea05fc04b00ca) (w 0x5dc28687971066 0x4d43a0860109a2 0x90c12281e903fe 0x17cc363804b018e)) (q (w 0x184405f80e780ce 0xf7c4d383d4817f 0x17142d4851b094e 0x3d630a83c509e6) (w 0x11ac1ef823707ad 0x191c2d48473094e 0x21ba085c24909e6 0x110a01cc4330072)))) (q (q (q (w 0x1d7c22c838b0ede 0xf7c01c86130632 0x191c2d48473094e 0x95c099803989e6) (w 0x2fc124806104b6 0x185c363804b06d6 0x10cc02940bf80ce 0x1d9a029c3190c26)) (q (w 0x186407382e30da6 0x1382073c611017e 0xe44404840f02f2 0x13cc2ad836b05c6) (w 0x1e442bf85c50a36 0xedc0a7c5c70d02 0x39c12480f50216 0x1b1c032804b06d6))) (q (q (w 0x18642f980670c2e 0x174205fc611017e 0x1e1408f81830f6e 0x31c00486ad0606) (w 0x1d0403086e10f8e 0x1844032804b017e 0x4a428a8302817f 0x117c1db84750c32)) (q (w 0x1b9c12181e908c2 0xe430c40e78b8a 0x96c12b84d30266 0xccc06380e70492) (w 0x1b1c032804b01a2 0x185c1b58615017e 0x145409440e780ce 0xdac1df88f70266))))))) (q (q (q (q (q (q (w 0x184c0c3891481eb 0x7d43af80090266 0x18644f083910fa2 0xdac36380d101ea) (w 0x1f1c1ca80670c2e 0x2fc07383bf0096 0x12c1b5810b00ca 0xefc03386170d8e)) (q (w 0x19e05f806501ce 0x114021898b082d 0x31c08f80090606 0x1844d986e10f8e) (w 0x198c23040438e82 0xccc28d86e71122 0x2fc0218066808b 0x4ca021c04b00ca))) (q (q (w 0x1960b5804b833e 0x11aa00fc01f01b9 0x912033c2150446 0x1f0c26440bf818e) (w 0xee444640e78916 0x4c4245822a81eb 0x4a64ca84c88217 0xca20bcc29b0922)) (q (w 0xb6425b4183847e 0x15c019808111a6 0x206c19381e48067 0xe743ff848b13ee) (w 0x4c421287c9098e 0x66e07d85ac830f 0x67624189950ef1 0x51c1fc844b1149)))) (q (q (q (w 0xc4c18c87288367 0x6e61c985cc836b 0x192a0ddc0fb1311 0x17641b6813300a6) (w 0x185a0e9c1b10086 0xdb40e982590e1e 0x9240d880430bb2 0x7fc48e41d390aa)) (q (w 0x1e2c2f341d58906 0x17641b681d303cb 0x2ba0e9c1b10086 0x45c46881eb891e) (w 0xe2c2b141f18992 0x14c02b81f183e2 0x179c1b6813304d2 0x74c09385d10246))) (q (q (w 0x8360d880430bb2 0x184c38c81870c21 0xe2c2e3875f0b06 0x214c30084c90836) (w 0xdb4106819b043e 0x17640e981230bce 0x179c42a81b10086 0x10c2ec81d30246)) (q (w 0x1fb42ec41878362 0x1324059897e83a7 0x1d8428d838b1122 0x4cc07386150b8a) (w 0x17641b681d300a6 0xeac15b89c283a7 0x156c2a583610256 0x197c069825504a6))))) (q (q (q (q (w 0xdb430b803909e6 0x7c40998053032e 0xdb4099805300ae 0x49c2e881230bce) (w 0xf5201cc5d903a6 0xedc15a80d30e4e 0x152c02288931122 0x197c2d4860f0b8a)) (q (w 0x1854279861710be 0x179c01c80e702f2 0x17641b681d30246 0x179c3c386008073) (w 0x39e029829d052e 0x39c099829b03c9 0x48c42a85e681cf 0xdb40c3803901ce))) (q (q (w 0xe60d880430bb2 0x192c27984430f69 0x1f4c2be40e786da 0xefc30a412b8b7a) (w 0xfac3d5847902f3 0x11141f081cf0c1e 0x1c6430889470c26 0x129c1c584c50836)) (q (w 0x16a42c184730756 0x171c323855b0b1a 0x48c2f3867909e6 0x185c0da80e70c96) (w 0x92412e816702de 0x10c2ec836d0972 0x1fa073c0390362 0x5940b88245023a)))) (q (q (q (w 0x184c2e881e3036a 0x61e18983190636 0x1c6415a89a109d5 0x152c2c183611122) (w 0x24b20e7c65f0b8e 0x3ec140811303fa 0x674449861483a7 0x34c252861707da)) (q (w 0x184c31d83df039e 0x160c38c8611084a 0x180432f85c70a96 0x132c239841b03a6) (w 0x16340ab812f0992 0xe341c7838b0b52 0xecc09185e70756 0x61c1b684f30ab6))) (q (q (w 0x10c2ec803901ce 0xf8430741578362 0x1c2c1228613028e 0x1c640e786110166) (w 0x129423984c50836 0x6762e38583094e 0xd8415a847f09d5 0x197c2a5819d01a6)) (q (w 0x240c08e890481a7 0x5ac0b28171048a 0x185442f860e833b 0x34c30b844b0366) (w 0x55c14c8679033a 0x49c1c585e70ba2 0x16a41d983ab0246 0x39c0c384f30ab6)))))) (q (q (q (q (q (w 0xdb425c8039025e 0xe60d880430bb2 0x26c4069c9750c29 0x24cc04a85e701ca) (w 0x85c10f819b0b5a 0x17641b6859d04d2 0x11cc4a040958e82 0x7a40ff86710c2a)) (q (w 0x179a073c2810506 0x40407d81d501a6 0x156c2cc80e701ca 0x96409980530766) (w 0x10c2ec836d012a 0x7ac4e940958e82 0xa0c09981fd0ce2 0x3ec0cd81bb0502))) (q (q (w 0x176404a81230bce 0x1d0443887410086 0xe0c05b80b4812b 0x185419985470de6) (w 0x1ffc14082c503fe 0xe0a05ac36d01f6 0x224c07480d39336 0x185423e83330a8e)) (q (w 0xe8419f83450afa 0x18cc17f80b50bce 0x13240e886910a9e 0xecc239855b0abe) (w 0x341b6863d0c82 0x1ba44a8811e816b 0xa04141823903fa 0x49c2f385d101f6)))) (q (q (q (w 0x10c2ec80b50246 0x185c0b682490e82 0x59c0b781b504ba 0x2cc3d140b5812a) (w 0x3a62be85bd065a 0x151c37980d31125 0x28c07486150666 0x13f4348854f0c66)) (q (w 0x11cc2b3855b0abe 0x48c1c986410766 0x2d414382990bce 0x5840b78617036a) (w 0x92404a825d02ce 0x1d0402185d906da 0x39c48d83b2812b 0x3ec428813300a6))) (q (q (w 0x1d0402185d906da 0x28e3e886a680a7 0x39405980e70605 0x21744ba85470c1e) (w 0xebc2ad86910b32 0xdb402985e70726 0x28c30a80430bb2 0xca029c741012a)) (q (w 0x67c16d88890306 0x214414181330376 0x49c2f385d101f6 0x10c2ec80530246) (w 0x1d044ea80950e82 0x183c0a380868067 0x1a44022885d076e 0x116199855b0abe))))) (q (q (q (q (w 0xe2c0e881d30bcd 0x1141d983ab0246 0x17641b680a30c2a 0x102a029c187025e) (w 0x1f4411d89cd0d5a 0x48c1d980450c2a 0x61c02982990bce 0x343a080950066)) (q (w 0x10c2ec836d0072 0xdb42f040338362 0x14e1b685da8073 0x21e42788c10a71) (w 0xccc44983050ecd 0xefc0a78610812b 0x21c39e8617076e 0x18540fa86bb0f36))) (q (q (w 0x13cc2ad83ab012a 0xdb42e2851b0722 0x6c43a080430bb2 0x21e01981330c32) (w 0xcb43b3830506b9 0x7d4043821f08da 0x156c1d580950c2a 0x4cc2e284f30a36)) (q (w 0xdb430c83910e82 0x6c402180330bb2 0xc4c46981b4810f 0x156c30983ab03c2) (w 0x174402b84f30ebe 0x14bc09181270bce 0x1d041c8836d010e 0x10c01985d90c32)))) (q (q (q (w 0x3ec42840578362 0x3942d68986810f 0x2562be832d1276 0x2dc0f780ed0a21) (w 0x265c23d8975010a 0x156c34880950c2a 0x179c091852f075e 0x4cc1058049010e)) (q (w 0x18641c8826b0452 0x12602185d906da 0x43c08a8353015d 0xa0c14081a303fa) (w 0x25609880fb052a 0x22d414388610c21 0x7fc4c280e5057e 0x153c2ae81310c32))) (q (q (w 0x3944c240a38ab6 0x185423d897503d2 0xe441d7852f0146 0x4c42ec836d0c32) (w 0x15c02480950bce 0x48c01981b10086 0x15c02480950bce 0x6c402180330bb2)) (q (w 0x15e0b781b48093 0x17441d581e3030e 0x1d7c093855b0c26 0xe441b6852f09e6) (w 0xcc2ec86190e82 0x25602481b10086 0x51c356878d0781 0x207411d873d139a)))))))) (q (q (q (q (q (q (q (w 0x15a051c1ff0fa2 0x185202bc18702ce 0x1852022c0450146 0x129423987350256) (w 0x5840b7861706fa 0x18cc022824904ba 0xeac2ad855f0d22 0x2541c8836d00ae)) (q (w 0xcc30c85d90092 0xdea019c1b10086 0x112c35284f507fe 0x12627986f0808b) (w 0x1d7202bc48307c5 0x54c45240958186 0x29c06d40a38f36 0x51c0b583d6816b))) (q (q (w 0xf4c1cc85cc816f 0x34e1b685dc8187 0x26e203bc01300ed 0x3413940e7844a) (w 0x3b6006827481d3 0x9c2095c00d04ed 0x340db4147801a 0x54e097873e829f)) (q (w 0x1e5a0abc4d9049d 0x342904183801a 0x66e09682f0830f 0x1fea0cec4d50cb1) (w 0xc6c18641b383c2 0x6960d28132836b 0x17c20dbc0ef0421 0x6bc4c141bb81de)))) (q (q (q (w 0x74609f86ae839f 0x1b720e9c14b0ae5 0xb5401841d5854a 0x3a43e588aa83c7) (w 0x23fa074c51f0a9e 0x155c45a41e5825e 0x7be3b281c483d7 0x237a0f8c36b0c15)) (q (w 0x49c2e8420d827e 0x7f414242118bb2 0x16cc308422d8316 0x37c37c80da846f) (w 0x8f619988668477 0x1e92106c1dd0419 0x864461409f813e 0x180407a8614849f))) (q (q (w 0x1aca07ac6110c1e 0xee446542538136 0xaca12ac6150c22 0x4942e842718686) (w 0xfc441a42738bce 0xf5c0af895c84eb 0x159213bc2c707e2 0x22d43134289884a)) (q (w 0xa3e17a82ea8517 0x186420e84d50d0d 0xa9630985e70c22 0x103445a826f0e55) (w 0x13cc2c185570b6e 0x135400684ed0cbe 0x16ea137c2e3083a 0xbe435042bf890e))))) (q (q (q (q (w 0x1e62162c2f50a56 0x25c2c942d587fa 0xbae3af8612812f 0xcb429385570ee5) (w 0xbd6212880685e3 0x184a181c2ad10fd 0x26d41d5430789b6 0x3bc074431f860e)) (q (w 0xc960fc892881d3 0xa02193c0ff1129 0x229a192c283064a 0xc64311432f829a) (w 0xd4e0a18992867f 0x3fe07f8693064d 0xc4418782e3067d 0xcfe0b38872864f))) (q (q (w 0x17ca1b8c3fd0899 0x18e02f8063038e 0x5521bec54b06c1 0x59c0f2401b8036) (w 0x9644ad893c83cb 0xe5e18c83b2872b 0x1dc21d0c43311b9 0x3721d4c78f0356)) (q (w 0xdac2b143bb8dc6 0x1cc45f43cd89b2 0x29608180a487c3 0x442020c0070081) (w 0x1c521f1c05101f2 0x6640bd43e78316 0x8dc12a87eb0076 0x160c199800d0c22)))) (q (q (q (w 0x21742a285510a92 0x20bc005417b8c2a 0x17642f3804300c2 0x1a542b4836d0726) (w 0xb8c15d800d0c02 0x7fc019817a8333 0x140c14c82810016 0x1a8c30c85e701ca)) (q (w 0xe341c88393119a 0x3430084cf0746 0xc5417184070576 0x2a0bdc199062e) (w 0x10c03081df0b02 0x146c1ae836d0bb2 0x184c0bd83830aa6 0xaec00686010632))) (q (q (w 0x25ec0bdc19905c6 0x5d43bc82548333 0x14ec14186170afe 0x156414c80fb06d6) (w 0xc6c30c85e70d2a 0x3430083910726 0xe2c15d840705c6 0xfa40bd85d087d3)) (q (w 0x5ec0cc856882f7 0x66601985f282f7 0x18421f4c3b90c1d 0x1804199817b0646) (w 0x32c005417b801a 0x184a1f5c00d0c02 0x4ca1f6c5d103be 0xffe0c489270e2a)))))) (q (q (q (q (q (w 0x101e006800b0c01 0x249c38a82170509 0x47401985f30312 0x180406686ad099e) (w 0xfac0668009001a 0x52c1ee40cd880e 0x5ec001896487d7 0x34300860f0786)) (q (w 0x2592203c457019a 0x133c0cc440b829a 0x9f40e541998d62 0x101c205800b048e) (w 0x180408082e1019a 0x5ea205c199001a 0x183c1e1840700e6 0x52c005417b88ae))) (q (q (w 0x1d400686010b2e 0xf14116800a880f 0x3430082e1080e 0x664205817b08ae) (w 0x5ee066840b023e 0x2c2de814912c9 0x664066800d0c02 0x2a116c17b0c2a)) (q (w 0x40444381c30b7a 0x34300822d05c2 0x5ec30a8199019a 0x86c0b08132819b) (w 0x1d2c43482430342 0x1af20bdc1ff0b7a 0x95c12141998666 0xc1c49e86c6845b)))) (q (q (q (w 0x4cc0ec80a2880f 0x1e3c22683fd0956 0x53a051c49108a6 0x4cc0ec85f3136e) (w 0x18c440382d5039a 0xc1c05187e90b7e 0x131c24784910996 0x53e30086c70ea2)) (q (w 0x4cc13281d90085 0x16fc403823f02ce 0x108a205c4c70922 0x92e2ec824b049a) (w 0x17cc02182a901ea 0xb140cb81d90c22 0xff4159813305de 0x1e3c22681070c1e))) (q (q (w 0x127c2fb840b08a6 0xc1c26d86150972 0x131c24784910996 0x3d630086c70ea2) (w 0xf540bb82550c1d 0xb2430083c50c22 0x4cc0ec85f305a6 0x1244265863105aa)) (q (w 0x3d405185bf100e 0xc1c3a886c7098e 0xb741998782849b 0x934382852b076e) (w 0x201c16a8133033e 0x3d405185bf0c62 0x124423983070c2a 0x132c1c586c7098e))))) (q (q (q (q (w 0x26dc18640f58ea2 0x76429585f305ba 0xb540a781330c22 0x18c42868541100e) (w 0x161418987e90b7e 0xc1c07a80a30b0e 0x123c24884cb12a6 0x28e3638751098e)) (q (w 0x1454295852d05d9 0x201c16a81331032 0x254c2df82f90c62 0x3d626384910996) (w 0x1e3c1b883c3026d 0x131c248895301ea 0x11740f585a081eb 0x222413f80e503d2))) (q (q (w 0xff41dc8133033e 0x114c3c7844d0c1e 0x124423989530c2a 0x1844265838b098e) (w 0x1d4418380a301ea 0x3ec18140f58d8e 0x18c416a81331112 0xc1c05180f50b7e)) (q (w 0x1d4426384910996 0x92c21f40a38d8e 0x10c30886010552 0x76416288450be6) (w 0x4cc1778197033e 0x41c30783fd0566 0x102c229878f089a 0x124424780a30bee)))) (q (q (q (w 0x131c265861508e6 0x12e4363849f12a6 0x28e18384db0ea2 0x4ec19b82e90b49) (w 0xf2c3b983870682 0x148c2ba85570dce 0x1c5c1dc85250a4e 0xf04033861503da)) (q (w 0x12e4363849f0c22 0x3bc105860f050e 0x3d63a8829b0bce 0x5d423682f101d9) (w 0x3d420984170786 0x179c1c5888101de 0xa6c10a87110966 0xff409982230436))) (q (q (w 0x113408383a107be 0xc1c3a886c70f1e 0x12ca076c0a3050e 0x88c10d87110c62) (w 0x12dc11f837a81eb 0x7740b3848f0086 0x1b1c1fe844f1136 0x2432083c3070ea2)) (q (w 0xee422e859f0d02 0x27040f680630c22 0x120c3f486150ba2 0x1d443638473091e) (w 0x71209bc313060e 0x99402188bf0ec6 0x4dc26286310966 0x68409680f50452))))))) (q (q (q (q (q (q (w 0xa5c30081a7089e 0x1b1c183898f0c1e 0x156a09bc7510146 0x1b041d6861501d2) (w 0x48c07782bb06da 0x18c4259825f0bb2 0xc4c14384c50716 0x263c30782970c02)) (q (w 0xa742f386c7060e 0x4dc2fb87510146 0x15dc2a0890c81d3 0x18c30883b90796) (w 0x22942e889c1026a 0x120c25587e90c2a 0x4dc2fb80e9091e 0x263c227860f07be))) (q (q (w 0xc1c0d081a7052e 0x1d4405180f50626 0x41c09940638d8e 0x1d4436380f500c6) (w 0x31c4ca40638146 0x180407685f70486 0x88c10d82150e22 0xe841fe81330526)) (q (w 0xc1c0518063089a 0x1152031c7510d8e 0x1852051c3fd1226 0x102444883b7101a) (w 0x15542a985830a36 0xcb4199867a81d3 0x2e417180e90706 0x13242fb838b06da)))) (q (q (q (w 0x86c10982590bb2 0x184420d86c704c2 0x1d440318307084a 0x1fac30a40e98a32) (w 0x183c1e082b309ea 0x12c4203836507f6 0x1b1c28c80e90966 0x109430884310836)) (q (w 0x3a63a88063060e 0x3b615a83d509d5 0xad411884ef06c1 0xf0423683db03d2) (w 0x2e415984f50686 0x9743ac85f70dc6 0x120c124816702c2 0x109421884cf0896))) (q (q (w 0x10cc074813307fa 0x1b1c18380630ea2 0xc4c4a540f586da 0x1d4418384250c22) (w 0x224c2a4868100c6 0x41e1b680f50c2a 0x57c22d83d707d1 0x41c051845508e6)) (q (w 0x184444985450dea 0x10cc074813307fa 0x10941e2836d0d8e 0xccc3a88063060e) (w 0xf1407680f50c2a 0x4cc1fe842501ea 0x18c3a8843301d2 0x163a076c6c7060e))))) (q (q (q (q (w 0x3b42ec40f5906e 0x10c4074813301ea 0x1d4403183070866 0xccc1c440638d8e) (w 0x3b610d84c881d3 0x22fa07ac9bd01bd 0x1eba083c1d911da 0x24cc422413784c6)) (q (w 0x53e48386148277 0x65e2ec80b90bed 0x15920d0c4250b7d 0x24920f5c41305e6) (w 0x24cc259420b83b2 0x97409f84c08453 0x24dc49083d68497 0x152c1b1424d8ae6))) (q (q (w 0xaa647d879084ab 0x856111821508d9 0x171a162c06f1049 0xa543a142d38e8e) (w 0xba61fa845485ab 0xb0a177c21b1145 0x10c1bd401d803a 0x82e4c7820a85e3)) (q (w 0x672179c5830b8d 0x27419e419d8632 0x19c1408471068e 0x6ac31b42f983f2) (w 0x6c0e24307835e 0x20dc352401b838e 0xd0603184f2866f 0xd1e09884910455)))) (q (q (q (w 0x721b1c071023d 0xba40e483d90592 0x246200ec3f50286 0xb4a1b8c0cf03f2) (w 0x62c1e042d385c6 0xe4432443a184fe 0x8de3698236875b 0x19221dcc53f0ab1)) (q (w 0x72a1ccc4d70732 0xdf432f43cb8e66 0x233a1ecc2bb06fb 0x240436843e9877e) (w 0x72c03581e6880f 0xbcc207406b91be 0x102e031879085e7 0x23620c1c1ed0305))) (q (q (w 0x5ac339440d83ba 0xb64398440f81d6 0x1efa16cc0db01be 0x63c48f44138532) (w 0xdce18c8372831f 0x197a20ec8910c29 0x107220fc063019a 0x17142a586e70a7a)) (q (w 0x18540668333083e 0x2cc0ff81e900c6 0x18c01942398472 0x10760c584148067) (w 0x992116c1f50459 0x12143e0893d06ea 0x108e09681310366 0x362218c31d061d)))))) (q (q (q (q (q (w 0x1b8c1bd40d984b2 0x10fe49e89c5069a 0x1106099813f03dd 0x9121fec3fd10e9) (w 0x77400e42398472 0x110e098884a803b 0x1152166c14d0599 0x8e4120444583be)) (q (w 0x116624184688473 0xf8204ac2570129 0x136c1cb43e182fe 0xc1e183841c872f) (w 0x203a207c40f1001 0x40c1ff441d89ae 0x10a433688be87ff 0x62c0e3445b8302))) (q (q (w 0x117e26d86d888bb 0x24c21ffc07307fd 0x108e3eb87710846 0x254a235c3f90781) (w 0x275415984c905fe 0xbfe24183f907ee 0x17b2238c9d50991 0x14fc2b0447588be)) (q (w 0x192c061876088f3 0x11ee37a89408187 0xe204bc09708d9 0xe61d983b10722) (w 0xec6328801d0265 0x21941f4856f12e1 0x4cc0e98181060e 0x105a0e9c3bf0762)))) (q (q (q (w 0x116c0ec84530a86 0x15921f4c4290302 0xa340e3445b887a 0x194226447d8e06) (w 0xbdc21381eb08a6 0x6b60d6811280cb 0x236207fc29901fd 0x6a0f5c8c902d6)) (q (w 0x233a17bc1330302 0x57c3d0442788fa 0x196032828888fb 0x185c2ec83730c25) (w 0x117c31443738c1e 0x1de40d7874e88ff 0x10261718408835f 0x207221cc1db0871))) (q (q (w 0x74609f81d102ce 0x1136229816b0899 0x4b41e089630d35 0x5400981c88903) (w 0x123e24588848027 0x124624387ad1215 0x9606280750049 0x11b2250c02701b9)) (q (w 0x4cc245824f04e2 0x1ae0c6806a849f 0x9c603183d90c1d 0x1be037802710d9) (w 0x102a236c0630b95 0xb8c18644a58aa2 0x42c4d8827e861b 0x372253c29303f2))))) (q (q (q (q (w 0x1d62254c0e1043a 0x16d411b44ab8906 0x1c24298423780c6 0x12ee37a86850e2e) (w 0x3b2260c4ab0265 0x6e432540ed843e 0x10ec4d541b98ec2 0x1f5c17d8770898b)) (q (w 0x1a94255883885f7 0xefc12944cf8ef2 0x135633784b289a3 0x192a26cc9570bb1) (w 0x18c29f44db86d6 0x6bc26744e1819a 0x10943fb8288899f 0x1f5c0af82c68513))) (q (q (w 0xcdc4ca42c78b56 0x5c44c843378906 0x139605380dc884b 0x7a1e6c3910799) (w 0x88408a401f804e 0x2be0038051015e 0x139e18d81270c95 0x1e4206ec34301b9)) (q (w 0x5bc10b447b88f6 0xd7a122c245048e 0x144b944e98a96 0x17443aa861289db) (w 0x3761a480dc89df 0x1cf404e809902f5 0x1cda04cc1ff0eb6 0x10a420b4349825e)))) (q (q (q (w 0x24040a686668853 0x32606484ec89ef 0xe0a0e7c1cf0829 0x61c8863f0002) (w 0x165a04bc0970969 0x10561ee80218042 0x1d406287cd023d 0x7044be830e896b)) (q (w 0x195c487430f80be 0xeb626b83ac89f7 0x62c0e7828d0c6d 0xa360a684f8839f) (w 0x135e15d836b06c1 0x62c499877f0961 0xc6618c839889f3 0x6821ccc18b0efd))) (q (q (w 0x5940f741a185ea 0x97c12142f5825a 0x61e031818689fb 0x4821c0c3810615) (w 0x48600e840d07ea 0xfd61d483f10841 0x23aa090c1dd0241 0x1c40e4440d818e)) (q (w 0x3ae0d080ea89ff 0x68614880fb1171 0xb9413f81a70805 0xb82201c14b038a) (w 0x7f60a5865d03fa 0x100a281c7010011 0xc3a0fec18b03fa 0xb84368430f87be))))))))) (q (q (q (q (q (q (q (q (w 0x1bf2065c6970196 0x32e34b80cb031a 0x184c201c53f0861 0xb0c2e882c908a2) (w 0x1b3c02f8071056a 0x5bc25184110392 0x84c13487ab08fa 0x20b43a288e31206)) (q (w 0x52c0668063093e 0xb2606881fd0196 0x1634340830f088d 0x73418e86d50b8e) (w 0x75c309830f8ba2 0x60424c81c50e42 0x7cc452825d0266 0x52c0668063000e))) (q (q (w 0x185c0fe80cb0c02 0x1ac4bc431d8592 0x4bc0988259072a 0xb2430b831d0412) (w 0x1ae0fe80cb0296 0x184c36881d7061d 0x7cc390804b0266 0x32c30080cd00c6)) (q (w 0x7962f981fd03ca 0x52c0f280c71055 0x17cc0fe806b0bb2 0x84c12d896c83cb) (w 0x17640f284bd038a 0x17cc065814b00d6 0xc840b7877a80d7 0x7960a584bd038a)))) (q (q (q (w 0x12c09981ab0d6d 0xefc0fa81e502d6 0x1ac065814b0b62 0x52c2cb406b8be6) (w 0x1ac1e289010be6 0x1bfc00185968197 0x1ac1e2814b0196 0x2dc00c40cb8be6)) (q (w 0x9f410b824512d2 0x52c065817d04f2 0x17cc03583c50cea 0x6401086968033) (w 0x52c03583c507d6 0x1cc36840198be6 0x101c26f85f30032 0x17cc00c806b078a))) (q (q (w 0x174427d84308043 0x4cc39081d70c26 0x8447586970426 0x7140f5805f039a) (w 0xf7c15a80190da2 0x18c1e2867507d6 0x6603585f30296 0x62010c65b06c1)) (q (w 0x17cc0a580cb8fbe 0x334031840283cb 0x79c0b586cf056a 0x1b440cf85d10c26) (w 0x17cc0a581e50392 0xedc17182f283e7 0x33403180030b2e 0x1b4403581750c22))))) (q (q (q (q (w 0x1bf42f9814b03ca 0x77409981f50d2e 0x1b440e4819f03e6 0x642f9814b03ca) (w 0x1bfc37e85bc83cb 0x59c4d441f380be 0xbcc184836083fb 0x165c32f83b70a96)) (q (w 0x2cc06385d906de 0x5d430880cd00c6 0x52c00c81f30006 0x17cc0f2805f0da2) (w 0x11f43bd420980d6 0x72436880190d2e 0x79a10bc5f30296 0x25a06cc13301b2))) (q (q (w 0xb9423184670ea6 0x2dc0b5816706a6 0x85c104861701b2 0x1ac0f980030312) (w 0x724368819f0032 0x17cc0a581e500be 0x1242a58020812f 0x176430b836f0cbe)) (q (w 0x2cc12481fd04b2 0x4cc0fa869705ca 0x33403181d703b6 0x6604b80190be6) (w 0x640a580cb0391 0x3bc2f340198be6 0x6601980188043 0x252a04bc2f508a9)))) (q (q (q (w 0xa6438e40b78a7e 0x3660a582388197 0xe120c4c7690705 0x1a8a0f2c3a506b2) (w 0xeaa0f9c38d071e 0xd3c05741fd8702 0xeaa057c0f907c6 0xf12104c38f062a)) (q (w 0x85e13b893d08c6 0x13a2103c457040d 0x19dc30a4239865a 0x9de3ea8614848b) (w 0xf6213cc9710c29 0x221c30a42c980c6 0xea415f813285cb 0xac42248564857f))) (q (q (w 0x16c4232833d09ee 0xc840a6873d11ca 0x71a184c3bf000a 0x1c0c32985650892) (w 0x2415782b1031a 0x74c10c81fb0b4e 0x138c0118143077e 0x7ee0c084268047)) (q (w 0x56e1df815b08b5 0x249419b804304c9 0x11c426381ab086e 0x85a157c13313aa) (w 0x198430786130492 0x17dc0cb83d90ebe 0x17641b686190722 0x7fc00581e90086)))))) (q (q (q (q (q (w 0x2664099421780c6 0x49c00485d10872 0xc3e2ec83ff05c2 0x9cc18ec1d70265) (w 0x9f407d81c70e2a 0x221b7c0c5023e 0xc3c170836f07fe 0x85e0fc82170406)) (q (w 0x5c43a983db08f1 0x257406d80df0ba6 0x1c40e1800b014e 0x4cc0df813700be) (w 0x3040bd8591130a 0x140808887092a 0x3ec474430f80c6 0x72c3f3811f0096))) (q (q (w 0x240a680c50392 0xc3c39e82e10782 0x9ca187c21707fe 0x125406780710522) (w 0x121c43589d91182 0x257409940cf861e 0x184c14081df0522 0x1d7c07d80711332)) (q (w 0x18642f385d10722 0xdb40918127019a 0x33e10b80cf0bb2 0x64c40480350001) (w 0x3ec28d85410aae 0x179c17185c50cbe 0xdb409180cd0c32 0x10c13586110bb2)))) (q (q (q (w 0x610b80cf00c6 0x184c13883b7058d 0x9bc0cb841b05e6 0xcc169839105c6) (w 0x18041b681770c32 0x10c30885d90e82 0xd603180010be6 0x22d418b80f30ee9)) (q (w 0x155c1d582091012 0x197c2ad851b0a82 0x172c17184f30b8a 0xdb400686190722) (w 0x18c30885d90c02 0x1dec0e340cf8002 0x13f421d813303ae 0x190c0638071045a))) (q (q (w 0x48e067803504be 0x1f441708689023d 0x190c0918273018e 0x48e067803504be) (w 0x2dc2ad83570755 0xe4418d84f30ece 0x184430c85d105c6 0x4ca093c0cd00c6)) (q (w 0x5de24384850366 0x1354196836506bd 0x171428d817708d2 0x18c211895d0782) (w 0xe44137861282ef 0x184430c860102ee 0x67430941779286 0x49c4a181cd03be))))) (q (q (q (q (w 0x64e0008123006a 0x98424387491151 0x67603181330c56 0x188c3af836513b1) (w 0x6740c989f30266 0x76c0eb84f30b1a 0x49c4a181cd03be 0x48c0008035019e)) (q (w 0x49c0bb80cf80c6 0xeaa0bbc1230002 0xc4c345849703ca 0x68c03d807d0026) (w 0x47c0728041032a 0x156c2ab81770166 0x33c0e384f30cbe 0x48c093894300e2))) (q (q (w 0xd60318001006a 0x1802020c1db0639 0x18c32f40cf854a 0x14d4246876c8247) (w 0x39420c8660824f 0x18c006818303da 0x64e1df849082ef 0x18520cec1f50c29)) (q (w 0x121c30a41b383f2 0x7962458614839b 0x126a0fac4690c29 0x19a430a41f988ae) (w 0x9ae22b83c4842f 0xeca137c4630c29 0x18c1d7427180c6 0xb1e2418614854b)))) (q (q (q (w 0x1852187c4890c29 0x115c19d431d8672 0xcee03183aa8673 0x18521b7c063097d) (w 0x121430a41ff83fe 0x80e10186148703 0x1852100c2010c29 0x115c1e143858d3a)) (q (w 0xe560318660871f 0x191a1d5c5390c29 0x18c2e243af80c6 0xefe03185c68767) (w 0x20b21e1c7d10c29 0x169c30a43c588ae 0xfae427861487b3 0x1852201c4f50c29))) (q (q (w 0x18c32544079216 0x108e46b86148833 0x83a218c4570ff9 0x18c326420f80c6) (w 0xdfe1bf8614886f 0x192221cc7b10c29 0x112c30a444780c6 0x114643586148897)) (q (w 0x20a22ac8e50c29 0x141430a408388ae 0x119e22b88a088c7 0x1852234c6a50c29) (w 0x1e5430a44798e7a 0x121637d86148907 0x1852243c9cd0c29 0x42c30a406780ce))))))) (q (q (q (q (q (q (w 0x12263b686148217 0x18520dbc063036d 0x15c30a4045808a 0x126031804880af) (w 0x1852245c0630d05 0xc9430a425384a6 0x123603186bc864b 0x1852232c4650c29)) (q (w 0x18c0cc433f867e 0x12463a586148333 0x185209dc4570275 0x1b1430a445988b2) (w 0xbe617c86148937 0xbca0c1c0630305 0xdc430a42f380c6 0xb4e03182d286e3))) (q (q (w 0xee210ac2150c29 0x18c1be43b980c6 0xe6031803886fb 0x185224fc7570c29) (w 0x5ec30a42ff85fe 0x12f622b881082f7 0xaa2061c0630185 0x115c22142a980c6)) (q (w 0x12fe44186148887 0x18520d7c1af0c29 0x18c0dc44a7894e 0x8de22b82368373) (w 0x185207fc0ff0c29 0x123c30a44c18982 0x74e0e98614891f 0x1852255c4ab0c29)))) (q (q (q (w 0x74430a424f849e 0xcde19b861483a3 0x1852268c4d10c29 0x18c23d44d59176) (w 0x137e22b84ec88f7 0x1852064c4570191 0x18c2734457899e 0x26604c8614899f)) (q (w 0x136a273c7390c29 0x138c30a44db80c6 0x2de03180b689c7 0x8220fec06303f9) (w 0x227430a406380c6 0xafe15f86148413 0x1852274c9d90c29 0xc2430a422d845a))) (q (q (w 0x8e01186148613 0x18520adc15b0c29 0x430a42af855e 0xd601a86148003) (w 0x1852093c1270c29 0x6c403541938326 0x13b60c089d680d7 0x8d611a85170765)) (q (w 0x6d64ac81b50bad 0x13be1a0855b09dd 0xc039818d0795 0x13d60f6823489e7) (w 0x13ee0c6826b0b2d 0x1416102896308f1 0x662284c2d30bf5 0x5f422140ef81de))))) (q (q (q (q (w 0x146c1d9450d8266 0x76c27f450f9122 0x29c00444ff8286 0x14663be819a8a23) (w 0x127a28ec1e90cf5 0x1cb4004451f82f2 0x73e0bc81ce8a43 0x111c26d83930bdd)) (q (w 0x4b40be801a8a47 0x148e06685228a4b 0x23ca24dc3f70935 0x4942e742cb8596) (w 0xb8436541258bca 0x546004812f02a2 0x2102293c0e701bd 0x8944de80b10126))) (q (q (w 0x11cc28e40b186aa 0x1f402880088a3b 0x1802162c1df058a 0xe4430c45298a62) (w 0x37c08c80588a57 0x2ac44b84930446 0x1bc28c44938966 0x4cc02081c70392)) (q (w 0x1c4490872d0926 0x37a249c043096e 0x16fc06081f90162 0xf4419482b10efa) (w 0x12cc25b8043138a 0x31c07a84fc8163 0x7e6293811e81eb 0xd5406a8225103d)))) (q (q (q (w 0x2354058807c81ab 0x71c0e481a3034a 0x248409980410e26 0xb406280f5096e) (w 0x1c40fc80d501c6 0x14a2016c4b30086 0x3341d985f70dce 0x88c14084b308e6)) (q (w 0x46401681cd0432 0x1c425980f503f2 0x125c175402d8086 0xfe409940b1819a) (w 0x265425882b901ab 0x181c092831881eb 0x3ba092c60d0bca 0xdac26940ef8726))) (q (q (w 0x9840d1c00d0c2e 0x1ac13541f98492 0x10c1e2814b0b2e 0x105c16e876680d7) (w 0x604199800d0e4a 0x11bc377868c8447 0xedc11181350bee 0x4cc0c083e9084e)) (q (w 0xccc006846d0c22 0x7e403581a304c6 0x6220d1c0430492 0xd9c2a880f1017a) (w 0x102c0cc839506d2 0x7b4199800d0ebe 0x224c3f283828313 0x154407880bd08ee)))))) (q (q (q (q (q (w 0x6641ca82a90a36 0xccc00683b30816 0x984316836b03da 0x18ac1f481210266) (w 0x11b431382490312 0x68a0fcc333001a 0x1ac2ff81a38722 0x72c0ba817680d7)) (q (w 0x3dc08d8009029a 0x87408b8113007a 0x125c1c582490436 0x72a01ec04303f2) (w 0x24dc0e489e50096 0x8bc3468135076e 0xf41d985170dce 0x92403581ed0346))) (q (q (w 0x18042ec8043001a 0x1dc41358420807b 0x1422035c3f101d6 0x10b4154853104da) (w 0x132426584730836 0x341d986e7050e 0x6242fb41138666 0x44e30981130716)) (q (w 0x71449b818104d5 0x44c09941178392 0x98c130824904be 0x17dc0c486128227) (w 0x69c26581778716 0x51a0c4c1330356 0x17dc0f6846f07de 0xecc20585170d0a)))) (q (q (q (w 0x3412481130312 0x98c130825f0086 0x1c6c4fa806a8227 0x10c13082630226) (w 0x1ae01e86010bb2 0xdf428b846f0bf9 0x12a4059800d0766 0x20d409a82b5059e)) (q (w 0x9ac1eb83d50f66 0x87c42987f50892 0x76409982570436 0x44e0b380430492) (w 0x92412b817701d9 0x18240d38206828f 0x44c0a382670266 0x4ca089c04302ce))) (q (q (w 0x45e12d814b022e 0x23643dc8411040d 0x51e08b826713ca 0x474004875309c9) (w 0x72446f83db00ea 0xa7c0b0816f02da 0x45c02186eb04ce 0x93208bc043028e)) (q (w 0xce20a3c1c50822 0x10143d9416d868a 0x3dc0e383030822 0x54406080a10236) (w 0x10c1158147029a 0x184207bc131025e 0x3dc075833308da 0x214c10e838b02da))))) (q (q (q (q (w 0x86c076821f0426 0x34089811704ae 0xf4300806b0bb2 0x23640c5826a801b) (w 0x8da01ec16713ca 0x16b449980e50316 0x1b42035c0610086 0x4ea07bc69704fa)) (q (w 0x44e49481c7125e 0x46408d80f70a1a 0x1ac021803d01f6 0x9cc2e9844681ef) (w 0x44c15180710416 0xa0c03089d5092e 0x10c035803d04ce 0x10c01e894d01ee))) (q (q (w 0x18607b828300d6 0xa0c03087f90d1d 0x3dc0358043007a 0x10c01e806b1252) (w 0x6142a18428807b 0xfd44c7826b031e 0xf42ec40618752 0x3341a0400d801a)) (q (w 0x1ae152855b007b 0xf4c36184450c55 0x13fc2e940f78626 0x12dc41b808b0266) (w 0x210c06a83130086 0x156c1cb827101ee 0x1ac1c58391007a 0x18aa045c043078e)))) (q (q (q (w 0x33406ac45f0a5e 0x22c0be80610886 0x4ca045c043081a 0x9ac27c80f78242) (w 0x1844e283f104ea 0xb6249802c80c3 0x7a433e84130c31 0x11cc1d684470552)) (q (w 0xb406685d30666 0x103404583650966 0xf9a030c04300c2 0x1b7c3a9826b00ea) (w 0x22e021888f06a6 0x44e090826b0039 0x10c208bc3210011 0x2b41bc41038206))) (q (q (w 0xf7400b80db01c2 0x9ac062814d059a 0x14cc08441218086 0x165c00481010182) (w 0x103403081030242 0x1e72090c26b0086 0x4ee0028133029a 0x164425e809101b5)) (q (w 0x22fc0f1811b023a 0x4cc0be81d90b16 0x44c20681210276 0x53432e41218086) (w 0x42408d81010012 0x4841f4818b0266 0x10c20681030226 0x53432e826a8243)))))))) (q (q (q (q (q (q (w 0x79a0a3c07509ee 0x71403881a7009e 0x13e021818b0cba 0x4cc37282e705d9) (w 0xa14048804f0286 0x40406088db0212 0x13e021818b0012 0x185c2e9800b09b5)) (q (w 0x30408f804300e2 0x4840a380090202 0x10c206810300c2 0x40c24a80088017) (w 0xb5446d40618086 0x1c40e182e104e6 0x10c0a1814d00c2 0xd9447a80b080c3))) (q (q (w 0x3ec13d80e7015a 0x47c02580db01c2 0x7240e5808b002e 0x9341ee84150b2e) (w 0x10341358061126e 0x253200bc00b0086 0x9cc1a488b90116 0x1d4038811b009e)) (q (w 0x62c005865d038a 0x10c2068103002e 0x13e44ea846680c3 0x13c46d84b1096e) (w 0x50c1e8814d0012 0x5c0c5832300c2 0x5e021840d0206 0x4cc2c581a104e5)))) (q (q (q (w 0xa0a027c3e90316 0x9cc07d8109129a 0xa9c08f40618b16 0xa4411381f705c2) (w 0x10c07d88050156 0x77c24a81168117 0x4cc045827300e2 0x13c135806102fa)) (q (w 0x40c00580170226 0x342ec8043081a 0x47c05982348017 0x13e0a68008802f) (w 0x10344a180ef0bcd 0x344005800d0086 0x36c165887a80c3 0x70417080a701be))) (q (q (w 0x22e0218075023a 0x4d40a6868b002d 0x7b4030808b0396 0x34021840d1286) (w 0x10342fb80d10016 0x1804068800d0086 0x2200bc0d10016 0x2c300406189f6)) (q (w 0xa4025408b81a2 0xa606f80e10156 0x168c449870708c1 0x7b409584f10a9a) (w 0x2b619983650bee 0x23c082802900c1 0x39402380ad01be 0x2c006840d023e))))) (q (q (q (q (w 0x6fc0de817501a2 0x31403040298086 0x6f404580290182 0x17da00bc043002e) (w 0x2c059894309ea 0x4d4068800d081a 0x10c06080c500c2 0x1d9c4d1860c8053)) (q (w 0x143c171836503e2 0x243be818d0c0a 0x30406280610052 0x10c20689430166) (w 0x3440058333001a 0x38400984248053 0x103401684b7002e 0x4e068800d0086))) (q (q (w 0x382030c02912be 0x5340e48017004e 0x344006804300ea 0x23c34581048117) (w 0x1c408f80df008e 0x9cc0dc408f8086 0x22cc00480a7015b 0x250c00b806101be)) (q (w 0x2c0068043081a 0x23c014808b01a2 0x344006800b0116 0x60c30040618052) (w 0xf6a045c17501ca 0x1c40e180db084a 0x23e021872d014e 0x22c1b189430159)))) (q (q (q (w 0x103403083650bee 0xa4068800b001a 0x23c00440ad8086 0xd8c00b80ad1166) (w 0xa400587530116 0x10c20680610bee 0x12d2030c0d1001a 0x5c020802713b6)) (q (w 0x18403a814d0392 0x2c00680430052 0x1cb4344402981a2 0x125c25d85e280c3) (w 0x6641c589450726 0x23e4a1808b8816 0x47c07280610115 0x8430040619286))) (q (q (w 0xd94287408b811e 0xe2c2528382811f 0x24026811105ba 0xccc047896b00f2) (w 0x22c0558043038e 0x18405980c10232 0x250c0e380170082 0x344005800d081a)) (q (w 0x1860218029051a 0x47411d80730a21 0x11d203cc04300e2 0xaca045c943036e) (w 0x1b8c047c37905f6 0xd941a786010116 0xdac04540ad8666 0x4cc135883b024a)))))) (q (q (q (q (w 0x185c17683d50152 0xab418182cf0012 0x38421281e30062 0x1e413980ad0026) (w 0x47400b88d90476 0xa34030807300e2 0x10344a183330052 0x344021800d0016)) (q (w 0xa6c3ff88988017 0x4e0cb8394801b 0x17dc2ec83330fc5 0x5e005841f0a96) (w 0x5a014c1e1087d 0x1cbc30c40178032 0x18612a81228063 0xf02018c0310c01))) (q (q (w 0xcb4122407985fe 0xe542a581e906be 0xd82045c0b90246 0xe1c34c8305017a) (w 0x152c1d38317091a 0x4ca054c1230aae 0x62c231851503d6 0x722056c179039e)) (q (w 0x100c1ec40d183ba 0x11e4232802281cf 0x43a077c17908aa 0x2582023c047007e) (w 0x11cc41841038522 0x41615483950a1e 0xc92068c14301a1 0xc7415941098e86)))) (q (q (q (w 0x85425983fb1182 0x4460e6821b05de 0xcb41af854b083d 0x85c2fb80a10172) (w 0x1842050c1ad02f6 0x105c09a850b0dee 0x18040c88173077e 0x43433d837f095a)) (q (w 0xe7c05080930122 0x1364096812f087a 0x20416b83650bb2 0xbb408d811d00be) (w 0x1fc03680690012 0x844168896f005e 0xbe17886e3019a 0x92412e808b0bed))) (q (q (w 0x1764066802f0896 0x17cc17882d706ca 0x183c12489e8805f 0x65c2fb82c9072a) (w 0xd3433d81e90066 0x3341b2802f0686 0xfcc21c402f8be6 0x19fc307831f07f2)) (q (w 0xd420f82c90722 0xcc0cb861906da 0x130406685d90422 0x17cc017812d025e) (w 0x5f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9298280538112240009249),(5,15503401075),(6,1139547608345649309),(9,6715299424062256111666),(11,1892467),(12,1892535),(13,8486322025807343861928),(14,1085494518957334697),(15,7969745625102869995655),(16,10469466139),(17,5030619483952530601935874364063858),(18,7305698874393506152583),(20,75264524642086874732757137),(22,9187451427394153554065),(23,75262126308643865984122913),(24,138550948626493),(25,1499183),(26,1135044010999431201),(28,1585405617500717088),(30,413),(32,98967926202513),(33,1425561),(34,76473745587088684855001202),(35,846770748727132299),(36,544992735422562360),(37,98967926169768),(39,1040427732398391434),(41,126454038577241),(43,76473745650164369412382834),(44,76170148901971942800785553),(46,53199082445646305766228104),(48,45084674867222),(49,23623041101),(50,1139543212648317108),(51,124257498996850),(53,6174736416),(55,53199193202678539496857735),(59,114910240563337),(60,626472924144799119783128162418),(65,70730646787462471629619214),(67,102816619602077),(68,1751928294405693446),(69,626472919716927429426687696921),(71,8892371094353166794928),(74,100617461899411),(75,72846414644858892733243561),(76,124257364795506),(79,116010826260627),(81,1121530463808782505),(82,129205167079563),(84,3246991782631249813530),(86,8855495628299160641650),(87,8117544759873206624395),(88,138554572505176),(90,6789108968389319221384),(91,58829241368638),(95,101167352037529),(97,9297861653862227099680),(100,6863013050369298194547),(101,1139531664554434669),(102,63),(103,1135039063197696156),(104,1085494515534733454),(105,131951596798041),(106,1135039053398786080),(108,9187518983037966016687),(110,959382729375531144),(115,134155586969714),(116,190223229730842),(117,1139543212648005808),(118,139102986379445),(119,4766943206738778628127311084437618),(122,76473745668179317677785240),(123,8892389116446109982892),(127,9334894770645156020338),(129,842272646657949843),(130,75259875391476877318570006),(131,1085495065290580110),(132,56523739202121217682391154),(133,9335133493863080435826),(136,9187564028380424085618),(145,3506238),(147,76171477279255118063509618),(148,9335174031757284933784),(155,136901614207129),(156,12766651150216322433094),(157,8892371074009718390919),(162,100616656593031),(167,1139547610090774642),(169,6973684503214254375056),(171,193522167414857),(172,891425031574052344718489616454),(173,623996742056143393857889206386),(174,7018540693711419509474020462575622),(188,129208120270962),(189,842273745968218226),(195,32989308600346),(201,1121525515335147634),(203,12215058455),(205,69519950035413761118060678),(206,100617462112370),(210,130304208887976),(212,1139543211641249949),(214,76170444040882567483965588),(215,1139547609687761010),(217,102816485367922),(218,12323560076996602986510),(220,702640712613085216),(221,1134992876326314011),(230,136905640812658),(232,8670811988390866919538),(233,74962071826252134035554418),(234,623996742093032377854448730280),(241,8892123369431062618246),(242,139104664068210),(247,8633913992795529773222),(249,26039001160),(250,134155586912370),(253,9298240006267967234221),(254,12988012078551148396614),(255,102816619585650),(256,100617327632498),(257,102816350888050),(260,1139540460714762354),(261,9187564043223696793773),(262,1085468127255666827),(263,7626493056676983223126425174900808),(264,10201727009),(266,115461405974642),(276,9187577545776241746090),(277,9335151511563211866284),(278,824258247879999602),(284,235859404849174),(285,55616786497414924738887814),(286,1666395091227172914),(287,136903225057464),(290,1139547609016713330),(293,1121496924341788841),(294,9150666051479267565734),(295,626464158805286995980201558130),(297,124255217016946),(311,134705409581170),(312,193519952724000),(313,10470162465),(315,9003029023752843591794),(316,9298276030114096889970),(324,1139543212648317149),(325,12766281934764289785882),(326,127005338452103),(327,15705284811),(338,193520221224992),(341,222656742391880),(343,626472924513526810933300887666),(351,75264524642104469267742834),(354,596749969535240828280741437582),(355,139104933027954),(356,56630754918422),(357,127008157278374),(361,59380809056298),(364,8154379716068944035988),(365,139101979648157),(368,11745247375),(370,842266599142613106),(372,1085494517749383337),(373,131947570069566),(376,119311240331438),(377,481939041164967978),(378,8634125667475641458857),(379,71032878224387470448255144),(380,124257364779122),(381,1121528813870227632),(385,14832705692),(387,1058470169796796589),(388,71032915135891115821031538),(390,183625623142414),(391,139104664330354),(401,1058470169796796554),(402,6936818041063652671602),(403,1504334232641126414),(407,1040428282691068039),(408,977396031527518352),(411,9335174019113974956146),(413,193520221225040),(415,76473745650164368942637170),(416,3383358),(419,9335174029561348718773),(420,131953543487632),(433,96217603424401),(439,1711436585662906428),(440,9003006506854553919602),(441,9150666050924544720928),(448,136905641074802),(450,9187451427393482580082),(455,15436898419),(458,279253966913945622),(460,1103511113872875695),(464,8486524694388450672815),(468,1121528813870252205),(469,1121511768218574962),(470,68724845953056),(471,544999332492329016),(472,8892389116449197031599),(473,3440702),(474,9150670557827942441133),(476,58830784954430),(477,72845197015616696140071048),(479,3473470),(481,101167351881842),(485,8486322025257252274310),(486,68727597563966),(492,134155586928754),(496,132502896615563),(497,990878239617589387),(499,1058448728514699406),(500,132506923163821),(501,1121515066753458290),(502,97318524026896),(510,76171514199739022441808041),(511,102816418226315),(513,124259378307186),(515,9187577556224219463794),(516,199018853261410),(517,3407934),(518,1040432681274695833),(519,9335137998013805789329),(521,139100771729565),(524,48383880839200),(526,4612208486567603830816),(527,428),(529,1121520564580032626),(530,128102769434758),(531,9298240006267967234218),(535,1058458625931321514),(536,6899902034917157068915),(538,9187564032779745624237),(539,4243233078742872473638),(541,824254950418882710),(544,70729023460508926341406892),(549,1139547610493157490),(550,132506990543017),(552,1121511768487010418),(554,8338874179505261527154),(555,1139547609688113266),(556,1139547610090717298),(557,9298240006267967471788),(558,1058448728581857422),(559,62128313057312),(564,1139547609419415666),(565,1121524965713928361),(566,58830046773310),(568,1139544860908806312),(573,63779392438322),(574,100617193595030),(575,9150665990447110275104),(576,70730536107033769406750889),(577,9335174026812368273522),(578,9187537021625127215218),(579,6899911046513921441906),(580,1099007517198532722),(581,414379549733240864),(583,1139531664151781490),(584,842273747041992818),(586,102814606057614),(587,16912711773),(588,6862977020473640075402),(589,9335174024612338540658),(591,134155587002482),(592,7969682573058819367047),(593,101716571013289),(595,9335151511560057692274),(597,1139547609419292786),(602,837765748428578951),(607,1121520566325100658),(609,136355885326525),(610,6899906538517992513686),(614,9335151509361906786461),(615,48382672576529),(616,1058472916428152946),(618,1058472920589369458),(619,188024609366038),(620,10470228001),(622,213856219643910),(623,6863013050369096867955),(624,335),(625,1058472917166243954),(627,100616455217266),(628,1121515066619011186),(629,1884231),(630,9039963040448148496552),(631,1080943081312206880),(633,1058472368484507787),(638,1121496924475826326),(639,127005338443921),(640,1504248460398968846),(641,1058470167649075334),(642,4746544415961871449222586161053810),(643,3350823),(649,3383607),(651,3449143),(652,3691844259477939956743600436560006),(654,115456573587507),(655,1099007517198622834),(656,707149263667282054),(657,136349911482400),(658,8486344547104082747565),(661,2064477),(663,68725382823968),(667,224306009833544),(672,3514703),(677,3514711),(680,3416411),(683,3514715),(703,3416427),(709,132502896590993),(717,55617229232785142051913864),(727,3449191),(733,1121530463808970968),(745,16107307089),(751,127555698098265),(762,9150639005139001606187),(791,183626025746502),(794,96217603448967),(796,1058473471284658290),(801,828762948495417479),(807,100617260703894),(808,1085496717980590253),(818,14027382918),(821,9298276030114432434290),(824,139104596893867),(829,134154512908402),(830,1278045),(832,3481935),(837,10537361542),(839,1040432131049119914),(840,3383639),(847,13208337187768711438383),(852,842269349062525062),(853,102814740201606),(855,1058448728581857446),(856,12215238719),(860,3383631),(863,14295900304),(868,1085494517078286505),(870,1058470169058599051),(878,9150670557827942449320),(881,132505715417264),(890,3416435),(894,12282159242),(895,8633913992245169733770),(896,129207784136843),(904,139104060407989),(905,103915594293390),(906,96218677321870),(912,132503232192687),(913,9335169526511208620205),(914,130303873360038),(918,86321931640974),(925,851282596235452572),(934,139104060383445),(943,62128581705790),(947,68724980269118),(954,373840555345526790),(955,132502963167313),(958,8523206506205483950226),(960,9335137971074227364009),(962,84672462856331),(964,10335993871),(969,1040432130579177622),(974,1085463729074913426),(975,188023401283666),(979,1121523865060974759),(990,76473745650166570851860680),(996,1139543212648267957),(1012,132505379938449),(1017,196819561537634),(1018,1139544862318485692),(1023,139103053611165),(1025,132503232192657),(1028,1540414696908734471),(1033,1139543212648243404),(1044,1139544862318362829),(1051,136903761952921),(1056,124258908258418),(1068,3099390813941367234566),(1074,1139539913509036205),(1086,1139547061341741273),(1088,121510599155912),(1096,188024206589974),(1097,188024206590022),(1100,1139547609687883957),(1103,14832787602),(1111,824242854582894726),(1112,1058448728716075162),(1114,190222693007386),(1115,1085463728873414798),(1118,72846377854976078946623630),(1119,1085463729074946190),(1120,14564352146),(1123,1085463728604979342),(1127,129207784259722),(1139,8633913992245169840270),(1153,101167352037514),(1158,183625354706958),(1168,128104850071694),(1169,138544371187744),(1171,842269349196808334),(1173,824256600088977543),(1178,9298244509318241452204),(1180,1245273),(1182,1121530463808970936),(1188,8486335539904828006570),(1191,75264635363083714307678358),(1198,9298280541963685331113),(1199,2031705),(1207,14564303000),(1211,824254950284607626),(1212,828762948495360138),(1222,14564352155),(1226,1121530462466408600),(1228,842269349196734606),(1230,824254950418817166),(1231,824254950418858126),(1242,1966161),(1245,138548129538064),(1250,1121528813870317752),(1259,134702188298408),(1270,86321730297995)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076050 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x107c2a584eb06c1 0x240c2fb80b900d3 0xe7c17880af0596 0x12c4225896f0702) (w 0x59c0b584b70bbe 0x8442ec802f02be 0xe041bd402f89b2 0x58403f84b1047e)) (q (w 0x1c449081c902c6 0x1b6017821103b6 0x1c449087a70391 0xbc036821103b6) (w 0x10c17081c8805f 0x5ac07180e1011a 0x4b41c284b702e2 0x20da036c02f04c6))) (q (q (w 0x1c403f807b05fa 0xbc03680430056 0xb8408e80b480f7 0x634282407f8086) (w 0x1cb40a086a90012 0x4b409781c90e2a 0x6b4180810e8103 0x236096812f0542)) (q (w 0x112c04686af0069 0x1fc053842502c6 0x20417080750236 0x1ec13982b30496) (w 0xdd4021837704c6 0x11f203dc02f00da 0x940044093818e 0xd424284f30582)))) (q (q (q (w 0x1fc225872d0126 0x76c0b4816b04e6 0xddc021807b02be 0xbe017826300da) (w 0x12dc066836509dd 0x1b60ee81db02d6 0x1ee0218263005e 0x1d408d82e50011)) (q (w 0x24e22e807f8316 0xac038808100b9 0x474070402b825a 0xe1425b81c902e2) (w 0x13ba02ec263025a 0x334279802b07fa 0x1214131802f025a 0x10c03d805d06ca))) (q (q (w 0x28609f80be80f7 0x36c26380a7053d 0x9408e842b0012 0x248416088370126) (w 0xddc0b8816b02ca 0x1ec25582c70896 0x4b4097848509e6 0x9613180430142)) (q (w 0xf640b5807905e9 0x12ac163844b06ea 0xbc06a407984c6 0x1741b2895d019a) (w 0x1b4021802500f2 0x960218263005e 0x116022846b0895 0xcac27f86b10831))))) (q (q (q (q (w 0xd2c3de80a30626 0xd9401782cb06f6 0x97416384ab12de 0xf04012804502c2) (w 0x17da022c4ab029e 0x97425186b10026 0x1d3420880250492 0x9140f4814f008a)) (q (w 0x17da009c4ab0686 0xecc2d7860f0d3e 0x17cc01980cd07be 0x4c2258057038a) (w 0x53c1db874d0822 0x11440984d5067e 0x4e255802512de 0x8c419681e90489))) (q (q (w 0x15e348851306be 0x15c2ad89b504e1 0x97406681970bee 0xdec16b844b0492) (w 0x25bc02288130026 0x9401784ab06ca 0x121c05283c08027 0x1161e1809903fe)) (q (w 0x15e06689391245 0x4e01780250026 0xf0416b8881085d 0x112c2348671066e) (w 0x9616381af093e 0x19ec076809d113d 0xbe0f2819d0486 0x7ca02ec2890f91)))) (q (q (q (w 0xe2418681050112 0xaf41ad85f90c3e 0x2dc1dc85510d02 0xb8c1d1840b077e) (w 0xccc1b4836b08da 0x11cc23d406d819a 0x180c09b81ed0966 0x13cc46783230302)) (q (w 0xe3c2ed861b0c3e 0x57203cc0cd002e 0x2ec05e85510d02 0xaec030840b077e) (w 0xda41b5836500f2 0x1b4199836706da 0x1e62fb80cd002e 0xf9400888590279))) (q (q (w 0xef41e483cf02b2 0xaac283856b0af6 0xb7c17182bb0a6e 0x15442d786810272) (w 0x102c1d983bf00c2 0xaec1b3836906d6 0x4603c81b1019a 0x72c2e9805f0a01)) (q (w 0xbdc02581d903ae 0x12bc25b821f0266 0xf241e783df026a 0x18615d83c7076e) (w 0x101c42084ed119d 0x4c1e384f300c2 0x1ee189843480c3 0x1bfc02f890d064e)))))) (q (q (q (q (q (w 0x12c22a800502aa 0x12fc15d817d02fe 0x7d442089d70432 0x189a002c3c70782) (w 0x75c2e980b7075a 0x275c002801b0e42 0x21040fa80350432 0x4c03083c108b2)) (q (w 0xecc2d782bb078e 0x185c06683bf0d02 0xd94008832d066a 0x1603c836706d6) (w 0x4609381e50911 0x1dd4124800f0465 0x174c0698037005a 0xc541d182bf070e))) (q (q (w 0x18bc18583110626 0xd64009836906ca 0x145c205855106ae 0x1832007c0cd0766) (w 0x4cc49384dd01e2 0x13a402f803703e6 0x39422b8039061a 0xe2c1d283a3057a)) (q (w 0x11b43b381390712 0x4c1b4836505c6 0xd042ad840b0aa2 0xb8c007802d819a) (w 0x257c30885f709c2 0x76421a400f80f2 0x2dc31783130c3a 0xb41968357097e)))) (q (q (q (w 0x13a427082e30266 0x3c2ed861b0782 0x4c002836d06ca 0x3e066807912be) (w 0x64c1d881fb0265 0xb6009848302f2 0x144af800f0c1e 0x694229400580f2)) (q (w 0x24e2007c1d9117e 0x452002c0050086 0x3e4389804d051e 0x10c0bf805500e6) (w 0x13606684188073 0x15619187010861 0xec04180cb05a5 0x17a426e803701e6))) (q (q (w 0x1d9c1c981f30c42 0x3a4199846d0716 0xb8c2a088090aae 0x48c2a58893056e) (w 0x4e201bc0cd0c36 0xccc042803706b6 0x48c2ab80e90a82 0xde066861b05c6)) (q (w 0xe8c06387890619 0xdc448806d00a6 0x152c2ab80e901ca 0xccc091846d0a82) (w 0xde066861b05c6 0xe5201dc05d00c9 0x52c2734053819a 0x186066852e80bb))))) (q (q (q (q (w 0x1d7a032c0cd075d 0x3341d9406d819a 0x20e066840a80f3 0x10da042c0cd08d9) (w 0x3340244089819a 0x24e066845e8093 0xbaa04ec0cd1245 0x33416440a1819a)) (q (w 0x2be06682f28147 0x30a05ac0cd05a5 0x3340dc40bb819a 0x30e066847e817f) (w 0x133a065c0cd0799 0x33405b40d3819a 0x22e066808a816f 0x1aa054c0cd0151))) (q (q (w 0x147402940cd8716 0x4bc240405380ca 0xb600b802c80cb 0x230206ac1e5094d) (w 0xfac1d58259013e 0x38e0028092813f 0x137c123819d0265 0xc0a48499133e)) (q (w 0x3960bc866a8007 0x3041b1800b09a1 0x29c1dd82b28017 0x50400440e98182) (w 0x1c540e4872d031a 0x69c14140f183ba 0xa5c39d40f9833e 0x19c426684c70d1e)))) (q (q (q (w 0x7ea082c14b0e4a 0xba4099410d90ca 0x87c109867a8227 0x72c0b3804a822b) (w 0x14ac19d404b8392 0x4861b18042822f 0xcf2091c89f0429 0x1ddc02440dd81ba)) (q (w 0xe641144049809a 0x13ac44941258316 0x5c093c41f0a96 0xbc134412b9272) (w 0x106c2fa80b4805f 0x103c22684410c4a 0x123c0d481331006 0xe4c18985d50bde))) (q (q (w 0x134069862d0716 0x30e061806100d6 0x834391848f0265 0x25e4309838b0cfa) (w 0x642f9809300d6 0x4de12483c30066 0x24c06983ed0091 0xcc00c85f306e6)) (q (w 0x24e409580c3026e 0xba024c939013a 0x1bf4022817b0c9e 0x2640ff80a502f2) (w 0xbc00c83c0805f 0x24e4024809d0132 0xc345402f8256 0x24e405180b3023e))))))) (q (q (q (q (q (q (w 0x1c400c860f09b2 0xe10880330be6 0xc4cc80870265 0xcc2f98071133a) (w 0xbc001c4d90422 0xce0bc803a805f 0x94420f823900a5 0x11614a83248077)) (q (w 0xec30b40498212 0x17dc05c812b1272 0xcc2017c5d9005e 0xea401489c5047e) (w 0x26340924029805e 0x114421183c11162 0xe2c245403b8366 0x14e08a80ed065a))) (q (q (w 0x26541fb896f049d 0x24e4029844b08d2 0x14e01781cd0262 0xe4c171848f0bd5) (w 0x24e403580530716 0x15c095802f0326 0x14e095802f0026 0x15e01782c701e9)) (q (w 0x15c03080e30c55 0x24e400c82650052 0x4ac00980530266 0x3340d74053805e) (w 0x27402bc02f1272 0x4c04f81331272 0x442043c12b005e 0x26d444c81cd1052)))) (q (q (q (w 0x24e4035804d0716 0x2e40514093805e 0x18603086210bfe 0x14c04389390126) (w 0x15c03040938256 0x4cc02980871272 0x4ac01780130126 0x22c124899480a7)) (q (w 0x7340c98035091e 0x17dc26c802f1272 0x15e02980170032 0xbc163829d0251) (w 0x18641c8806c80c3 0x99401480610c26 0x136400c80570266 0xbc49c80170026))) (q (q (w 0xc029401980a6 0xc0cb80688007 0xe2ec80191272 0x40a00cc42b0e21) (w 0x97c06c402981fa 0x15406384c4805f 0x79a029c0030086 0x10ec36687010f0a)) (q (w 0x2540048003018e 0xc063843b0266 0x5c1c7810d0192 0x65202ac0030086) (w 0x77404b403f807e 0x1860ec852480af 0x2541708503023d 0x15406486510266))))) (q (q (q (q (w 0x31c21d8017071e 0x14a02ac0030086 0xc0218055060e 0x8f2029c017071e) (w 0x22409a824703d2 0x5c01b8003018e 0x5c01b82bb0c22 0xde04186f500a6)) (q (w 0xdc00b8005024d 0x95c0ce8240802f 0xde00b80030296 0xc13081cd1279) (w 0x8344574053802e 0x156001843b028a 0xa6c0f2851f0215 0x126a034c017091e))) (q (q (w 0x6bc16d87ff106e 0x4ca036c0170006 0xdc02a805d0f3a 0xfa043c0170296) (w 0x22dc0ef807d0f92 0x2fc189838b00e2 0xc021852300d6 0x5c019403f8262)) (q (w 0x21c002803e8067 0x1aa03ec0030086 0x1403e8089892e 0x1f60018043010e) (w 0x106c1db80670411 0x184417180b5015e 0x61a045c0170066 0x5d404580310042)))) (q (q (q (w 0x9cc3008071116e 0x86001804300fa 0x1c4020800f0225 0x148c05f831309fe) (w 0x3da03ec0030086 0x1403e408b87d2 0xc0218021010e 0x304129836280fb)) (q (w 0x3c083877d117a 0x1c445b8133118e 0x8403e827309fe 0x3e00b80030086) (w 0x26ec038872d0589 0xe2c189848f0636 0xc00b806b009a 0x2c11d4021800a))) (q (q (w 0x18e401180ef01ca 0xd741af82b50166 0x441848033065a 0x4bc04380170006) (w 0x106c1db84088017 0xa6c104849f0023 0x8e00b81e5091e 0xc6c3ba80f30b9d)) (q (w 0x32c0ab88090067 0xb8c04288b500c6 0x184430c86170a56 0xf44261849e80fb) (w 0x65449a83e3008e 0x1c445b81df118e 0x2c308802300fa 0x15042a585570afe)))))) (q (q (q (q (q (w 0xf420f80830ab6 0x10c0438005002e 0x3c00180ab0262 0x774032801c8017) (w 0x29c038823a803b 0xf8400480c10e5a 0x7409982670276 0x21c007800b0116)) (q (w 0x1322005c0030086 0x5c03381e5093e 0x116c15682c2801f 0x5e4184800f02b6) (w 0x7601b8131002e 0x18443888011001d 0x14050838b092e 0x239a008c0830afe))) (q (q (w 0x1cb409089ed009e 0x43a011c00300e2 0x241968051042a 0x2cc062811906be) (w 0x5c038872d0046 0x1f2011c0030156 0x152c2a0803d0ab6 0x8c027c41f0aae)) (q (w 0x107c2a5801100d2 0x10c01b8005003a 0x12a008c00b0006 0x52c206805d05c2) (w 0x138a00ec0170006 0x5c0e983090286 0x12e33e80a08047 0x2c008801d000a)))) (q (q (q (w 0x22028c0030086 0x1cb4197805d8072 0x13fc03880410266 0x4ca032c0030086) (w 0xf6c0a1814d00ba 0xe34396820f07be 0x18c15a82b700be 0x2dc186833b0972)) (q (w 0x14308804f0c2e 0x150401e85a90ab6 0x14403285d3083e 0xc021801d0046) (w 0x2e0058011002e 0x5c00180c70459 0x1401f80888023 0x554463401d8022))) (q (q (w 0x10c13984b500e2 0x8e008812f0006 0x1fd200ec00b003a 0x8201fc1e50536) (w 0xcc05440218022 0x32c0ab879f017a 0x186429584d700c6 0x107c2a5855b0c1e)) (q (w 0x100c3f44033807a 0xb1420880c50942 0x77c39686dd0012 0xc00b8071116e) (w 0xce0198616809f 0xc02180210bee 0x8600880050016 0x74055803f009e))))) (q (q (q (q (w 0x2c2798017025e 0xfe00880030086 0x7540ef80210039 0x4c401f83c1001e) (w 0x2c0018043025e 0xac13980ba803b 0x77400284f301d6 0xfa4099829f00aa)) (q (w 0x2c0018043002e 0x8044bb4021803a 0x1c8c1da82790e4a 0x5c02a813307c2) (w 0x1fa41398522807f 0xc3c09980570626 0x10c01f82770e46 0x2c01083c10006))) (q (q (w 0xa2a027c01d002e 0xc41b786010376 0x9dc239804f092e 0x107c2db8557007e) (w 0x5c01083c1007a 0x7400580030086 0x58c43e81ee8043 0x2405380db01be)) (q (w 0x20403a8073023a 0x4cc02a81dd0f02 0xc02180170e46 0x43c046805a809f) (w 0x46c0388009014e 0x3c4150807500e6 0x14600183e90266 0x26c04883510359)))) (q (q (q (w 0x9dc13c849d040a 0x13c02883c1007e 0x10c00b801d0042 0x12c00ec00b0006) (w 0xb62010c011000a 0xf2c19e80c5022a 0x6c1a480710e5a 0xe741cd810b0822)) (q (w 0x123c14d800f098e 0x44097801703ca 0x36a01fc0030156 0x31401380dd022a) (w 0x11a013c0170006 0xf2c00483e30246 0xcc038872d004e 0xfc2fb80ab013a))) (q (q (w 0xc02180170042 0x44002801d0016 0x744af804a8023 0x9e020802a8043) (w 0xae32183c30011 0xce3cf82bb03f9 0x9e00b80270005 0x156c2e980330c1d)) (q (w 0x107c2a58541007a 0x4cc037819a8067 0x1c4020872d0102 0x148201fc0050066) (w 0x1c402089ed00de 0x10ec099895f0066 0x740058043018e 0xfc00180210022)))))))) (q (q (q (q (q (q (w 0x740058043002e 0x2e00180210022 0x8541a38059019d 0x1c3c2833d01ae) (w 0xd2403886ff11ce 0x12c407383d103de 0x9840c9805306ea 0x5c09884e9039a)) (q (w 0x1e00580030086 0x10742ad86b90369 0x9cc24b8031054a 0x1afc2dd80e908e6) (w 0x17c0388433106e 0x14004807705f6 0xea40ec8107089e 0x21c04583e10276))) (q (q (w 0x4cc001804307e2 0x5c0058013000e 0x7600280a08023 0xe2c0368303020a) (w 0xc02182c7035e 0x2c00980070266 0x1032010c011002e 0x14058403184be)) (q (w 0xc0218031007f 0x11e01080110016 0x11c03285d30099 0x5c0038021006a) (w 0x10c018802d000a 0x1e008800b0006 0x10041c5802300d5 0x112c1e0800d0032)))) (q (q (q (w 0x3c0028377106e 0xc04f84e904c2 0x5c00580070026 0x7640eb8032801b) (w 0x9412f8949000a 0xb1c00681330ce2 0x2c00980030086 0x183a006c007002e)) (q (w 0xedc03c85af0fe6 0x98425880e707be 0x2c2748007039a 0xaa007c003002e) (w 0x4600b800304be 0x9dc026838100f5 0xf0401a8011000a 0x10c1f083e903b2))) (q (q (w 0x4cc00680070006 0x5c0058013001e 0x9bc21380ce8033 0x4427e894f02fe) (w 0xc021825f018e 0x2c009800f0266 0x740068019002e 0x3600c800d092e)) (q (w 0x9bc08680390021 0x97c06384fd129e 0x3c09980030086 0x6400b800b0026) (w 0x14640e34011801a 0x10403781c90e5a 0x44002803300e2 0x3c0998019001a))))) (q (q (q (q (w 0x2c00980030086 0x11c2003c007002e 0x5c14981e506e2 0xcbc24a86a88017) (w 0x9cc038858b03be 0x3600380030086 0x1c097800b0111 0xc0218087000a)) (q (w 0xd3c047400d801a 0x47407080db0dc6 0x7642c588bf03c6 0x99c099813b02fa) (w 0xc0218087000e 0xba403a8664801f 0x3c06881dd0d92 0xc021800d001f))) (q (q (w 0xdc005803e801b 0x1c0018043025e 0x404172400b801a 0x4cc0be828d0012) (w 0x1e4a008c3ff002e 0x148a00cc003018e 0x4427f82730ba6 0xc021800d0016)) (q (w 0x4bc024400b800e 0x3c021400d802e 0x9bc115400f8006 0x7600b84130532) (w 0x7401e855b022d 0x174c1268005015a 0x4b427f81430032 0x3ec006800f0022)))) (q (q (q (w 0xc02180170016 0xb1c157400b800e 0x1aa006c0170026 0x14c06a84970002) (w 0x1c017802d002e 0x2c2000c0030086 0x4099800d0416 0xbc00b8013000a)) (q (w 0xc00380430016 0xa446084e88003 0x3e00b800308a2 0x4cc14a80fb0649) (w 0x2c0098001001e 0x1c0018043002e 0x2640e883c08003 0x230400f400b802e))) (q (q (w 0x19ec00481530442 0x46c08c81cb04fe 0x22c40c583990202 0xbe40d983c1014a) (w 0x1242007c0170006 0xc0ff892b0d56 0x542cd4011802e 0x46c08c83cb0396)) (q (w 0x99c00d80f90202 0xc099817d0022 0xf9a00ac00f07fe 0x6600b83c100fe) (w 0x140138273017d 0x3c00a83ff0016 0xc02180070002 0x34030803e800b)))))) (q (q (w 0x4cc0be83ff0022 0x5c00280130076 0x400380030086 0x6cc14883a0800b) (w 0x9e2005c01705f2 0x4ca006c20301fe 0xa007c017008a 0x3400440118c6a)) (w 0x3c00980190022 0x1400580fb07fe 0xc02180170002 0xe))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h39 h55 h59 h61 h79 h80 h95 h96 h111 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u43 := (R (R (R Z4068 u32 32) u96 96) u107 107)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u48 := (R (R (R Z4070 u32 32) u96 96) u112 112)
  have good : Claims4 f s2076050 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1277,(R Z2696 u114 114),(R (R Z4050 u32 32) u96 96)⟩,⟨(R Z405 u80 80),(R (R Z1496 u95 95) u125 125),(R Z2991 u50 50),(R Z405 u80 80)⟩,⟨(R u79 Z656 79),(R u98 Z1949 98),Z3493,(R u79 Z656 79)⟩,⟨Z1053,(R u45 Z2281 45),Z3805,Z1053⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1331 82),Z2767,Z4157⟩,⟨Z455,(R Z1548 u96 96),(R Z3092 u59 59),Z455⟩,⟨Z788,(R u48 Z2028 48),Z3591,Z788⟩,⟨(R u82 Z1107 82),(R (R Z2377 u109 109) u112 112),Z3840,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1389 u95 95) u123 123),Z2872,(R u65 Z231 65)⟩,⟨(R u79 Z539 79),(R (R (R Z1793 u97 97) u103 103) u107 107),(R Z3201 u61 61),(R u79 Z539 79)⟩,⟨Z949,(R u34 Z2125 34),Z3686,Z949⟩,⟨Z1161,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3881,Z1161⟩⟩,⟨⟨(R u39 Z307 39),Z1436,(R (R Z2938 u59 59) u61 61),(R u39 Z307 39)⟩,⟨(R Z616 u80 80),(R u39 Z1855 39),Z3319,(R Z616 u80 80)⟩,⟨(R u82 Z998 82),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3761,(R u82 Z998 82)⟩,⟨Z1224,Z2652,Z3939,Z1224⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1286 u81 81),(R (R Z2721 u55 55) u61 61),Z4062⟩,⟨(R u1 Z423 1),Z1507,Z2997,(R u1 Z423 1)⟩,⟨Z695,(R u39 Z1971 39),Z3517,Z695⟩,⟨Z1063,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3817,Z1063⟩⟩,⟨⟨Z175,Z1341,Z2783,Z4163⟩,⟨Z488,(R u63 Z1571 63),Z3111,Z488⟩,⟨(R (R Z798 u15 15) u32 32),(R (R Z2058 u103 103) u112 112),Z3596,(R (R Z798 u15 15) u32 32)⟩,⟨(R u82 Z1114 82),(R u48 Z2452 48),Z3858,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1394,Z2898,(R u65 Z238 65)⟩,⟨Z546,(R u98 Z1826 98),(R (R Z3226 u125 125) u128 128),Z546⟩,⟨Z960,(R u98 Z2152 98),Z3721,Z960⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2615 u55 55) u59 59),Z3885,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z328 79),(R Z1446 u96 96),(R (R Z2959 u123 123) u125 125),(R u79 Z328 79)⟩,⟨(R u45 Z625 45),(R u45 Z1872 45),Z3328,(R u45 Z625 45)⟩,⟨(R u82 Z1008 82),(R u48 (R u43 Z2228 43) 48),Z3765,(R u82 Z1008 82)⟩,⟨Z1235,Z2664,Z3955,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1308 18),Z2733,(R (R Z4074 u32 32) u96 96)⟩,⟨(R u65 Z440 65),Z1532,Z3004,(R u65 Z440 65)⟩,⟨(R Z719 u80 80),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3560,(R Z719 u80 80)⟩,⟨(R Z1070 u81 81),(R u48 (R u45 Z2332 45) 48),Z3828,(R Z1070 u81 81)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1364 u59 59),Z2793,(R Z190 u66 66)⟩,⟨(R Z510 u66 66),(R u98 Z1739 98),(R (R Z3119 u123 123) u128 128),(R Z510 u66 66)⟩,⟨(R u82 Z910 82),(R u45 Z2070 45),Z3620,(R u82 Z910 82)⟩,⟨Z1129,(R u48 (R Z2459 u47 47) 48),Z3863,Z1129⟩⟩,⟨⟨Z275,Z1404,(R Z2908 u119 119),Z275⟩,⟨Z565,(R u98 Z1836 98),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),Z565⟩,⟨(R Z964 u81 81),(R u98 Z2160 98),Z3735,(R Z964 u81 81)⟩,⟨Z1189,Z2624,(R (R Z3903 u32 32) u96 96),Z1189⟩⟩,⟨⟨(R u79 Z334 79),(R Z1469 u61 61),(R (R Z2964 u123 123) u125 125),(R u79 Z334 79)⟩,⟨(R u45 Z637 45),(R u34 Z1911 34),Z3339,(R u45 Z637 45)⟩,⟨(R u82 Z1012 82),(R u48 Z2240 48),Z3786,(R u82 Z1012 82)⟩,⟨Z1262,Z2678,Z3960,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1323 82),(R (R Z2752 u119 119) u125 125),(R (R Z4078 u32 32) u96 96)⟩,⟨(R u65 Z447 65),Z1536,(R Z3015 u114 114),(R u65 Z447 65)⟩,⟨(R u111 (R u79 Z763 79) 111),(R u48 (R u39 Z2019 39) 48),Z3577,(R u111 (R u79 Z763 79) 111)⟩,⟨(R u18 Z1083 18),(R u48 Z2345 48),Z3833,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1370,(R Z2802 u114 114),(R u1 Z207 1)⟩,⟨(R u43 Z522 43),(R u39 Z1752 39),Z3177,(R u43 Z522 43)⟩,⟨Z935,Z2100,Z3680,Z935⟩,⟨(R Z1154 u55 55),Z2499,Z3874,(R Z1154 u55 55)⟩⟩,⟨⟨Z288,Z1424,Z2920,Z288⟩,⟨Z600,(R u98 Z1840 98),(R u63 (R u48 Z3270 48) 63),Z600⟩,⟨(R u18 Z974 18),(R u43 Z2174 43),Z3756,(R u18 Z974 18)⟩,⟨Z1212,(R Z2643 u119 119),(R (R Z3925 u32 32) u96 96),Z1212⟩⟩,⟨⟨Z391,Z1478,Z2969,Z391⟩,⟨(R u79 Z646 79),(R u98 Z1942 98),Z3424,(R u79 Z646 79)⟩,⟨Z1039,(R (R Z2270 u107 107) u112 112),Z3792,Z1039⟩,⟨Z1268,Z2682,Z4044,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1280,(R Z2697 u114 114),Z4059⟩,⟨Z406,(R (R Z1497 u95 95) u125 125),Z2992,Z406⟩,⟨(R u79 Z658 79),(R u98 Z1950 98),Z3495,(R u79 Z658 79)⟩,⟨Z1057,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3806,Z1057⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1332 82),(R Z2779 u50 50),Z4158⟩,⟨Z460,(R Z1552 u96 96),(R Z3093 u59 59),Z460⟩,⟨(R u48 Z790 48),(R u48 Z2031 48),Z3593,(R u48 Z790 48)⟩,⟨(R u82 Z1108 82),(R u48 Z2446 48),Z3841,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1390 u95 95) u123 123),(R Z2880 u55 55),(R u65 Z232 65)⟩,⟨Z541,(R (R (R Z1794 u97 97) u103 103) u107 107),Z3222,Z541⟩,⟨Z950,(R u98 Z2145 98),Z3716,Z950⟩,⟨Z1167,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3882,Z1167⟩⟩,⟨⟨(R u39 Z310 39),Z1440,Z2947,(R u39 Z310 39)⟩,⟨(R Z617 u80 80),(R u45 (R u39 Z1866 39) 45),Z3321,(R Z617 u80 80)⟩,⟨(R u82 Z999 82),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3762,(R u82 Z999 82)⟩,⟨Z1227,Z2653,Z3944,Z1227⟩⟩⟩,⟨⟨⟨Z88,Z1288,(R (R Z2722 u55 55) u61 61),Z4063⟩,⟨(R u1 Z424 1),Z1509,Z2998,(R u1 Z424 1)⟩,⟨Z704,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3540,Z704⟩,⟨Z1064,Z2329,Z3823,Z1064⟩⟩,⟨⟨Z184,Z1353,Z2787,Z4164⟩,⟨Z497,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3112,Z497⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2059 u103 103) u112 112),Z3602,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1115 82),(R u48 (R Z2456 u47 47) 48),Z3859,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1397,Z2904,(R u65 Z239 65)⟩,⟨(R u79 Z550 79),(R u98 Z1827 98),(R (R Z3227 u125 125) u128 128),(R u79 Z550 79)⟩,⟨Z961,(R u98 Z2154 98),Z3722,Z961⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2616 u55 55) u59 59),Z3886,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z329,Z1447,(R (R Z2960 u123 123) u125 125),Z329⟩,⟨Z626,(R (R (R Z1899 u97 97) u103 103) u109 109),Z3333,Z626⟩,⟨(R u82 Z1009 82),(R u48 (R u43 Z2229 43) 48),Z3773,(R u82 Z1009 82)⟩,⟨Z1236,Z2665,Z3956,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1316 82),(R (R Z2747 u119 119) u125 125),(R (R Z4075 u32 32) u96 96)⟩,⟨(R u65 Z441 65),Z1533,Z3007,(R u65 Z441 65)⟩,⟨(R Z720 u80 80),Z2011,Z3572,(R Z720 u80 80)⟩,⟨(R Z1072 u81 81),(R u48 (R u45 Z2333 45) 48),Z3829,(R Z1072 u81 81)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1366 u59 59),Z2794,(R Z191 u66 66)⟩,⟨Z512,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3120 u123 123) u128 128),Z512⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u45 (R u43 Z2076 43) 45),Z3632,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1132,(R u48 (R Z2460 u47 47) 48),Z3866,Z1132⟩⟩,⟨⟨Z277,Z1410,(R (R Z2909 u119 119) u128 128),Z277⟩,⟨Z571,(R u98 Z1837 98),(R u63 Z3265 63),Z571⟩,⟨(R Z966 u81 81),(R u98 Z2161 98),Z3737,(R Z966 u81 81)⟩,⟨Z1192,Z2630,Z3914,Z1192⟩⟩,⟨⟨(R u79 Z340 79),(R Z1470 u61 61),Z2965,(R u79 Z340 79)⟩,⟨(R u45 Z638 45),(R u98 Z1932 98),Z3341,(R u45 Z638 45)⟩,⟨Z1021,(R u48 Z2242 48),Z3787,Z1021⟩,⟨Z1264,Z2679,(R (R Z4019 u32 32) u96 96),Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1325 82),Z2753,Z4153⟩,⟨(R u65 Z449 65),Z1545,(R Z3016 u114 114),(R u65 Z449 65)⟩,⟨(R u111 (R u79 Z765 79) 111),(R u48 (R u39 Z2020 39) 48),Z3578,(R u111 (R u79 Z765 79) 111)⟩,⟨(R u18 Z1089 18),Z2374,Z3835,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1375,(R Z2804 u114 114),(R u1 Z211 1)⟩,⟨(R u43 Z528 43),(R u43 (R u39 Z1763 39) 43),(R Z3198 u61 61),(R u43 Z528 43)⟩,⟨Z937,(R (R (R Z2111 u97 97) u107 107) u109 109),Z3682,Z937⟩,⟨(R Z1155 u55 55),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3875,(R Z1155 u55 55)⟩⟩,⟨⟨(R Z296 u66 66),Z1428,(R (R Z2933 u59 59) u61 61),(R Z296 u66 66)⟩,⟨(R Z612 u80 80),(R u98 Z1841 98),(R u63 (R u48 Z3272 48) 63),(R Z612 u80 80)⟩,⟨(R u18 Z983 18),(R u43 Z2179 43),Z3758,(R u18 Z983 18)⟩,⟨Z1214,(R (R Z2645 u119 119) u123 123),Z3934,Z1214⟩⟩,⟨⟨(R Z400 u80 80),Z1481,Z2971,(R Z400 u80 80)⟩,⟨(R u79 Z647 79),(R u98 Z1943 98),Z3445,(R u79 Z647 79)⟩,⟨(R Z1044 u17 17),(R (R Z2271 u107 107) u112 112),Z3799,(R Z1044 u17 17)⟩,⟨Z1271,Z2690,Z4045,Z1271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1282 u81 81),(R Z2699 u114 114),Z4060⟩,⟨(R u1 Z417 1),(R (R Z1499 u95 95) u125 125),Z2994,(R u1 Z417 1)⟩,⟨(R Z669 u109 109),(R u39 Z1959 39),Z3496,(R Z669 u109 109)⟩,⟨Z1058,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3808,Z1058⟩⟩,⟨⟨Z139,(R u82 Z1334 82),Z2781,Z4160⟩,⟨(R Z483 u2 2),(R u63 Z1566 63),(R Z3094 u59 59),(R Z483 u2 2)⟩,⟨(R u48 Z792 48),Z2053,Z3594,(R u48 Z792 48)⟩,⟨(R u82 Z1109 82),(R u48 Z2448 48),Z3848,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1392 u95 95) u123 123),(R Z2883 u55 55),(R u65 Z233 65)⟩,⟨(R u79 Z543 79),Z1799,(R (R Z3224 u125 125) u128 128),(R u79 Z543 79)⟩,⟨Z951,(R u98 Z2148 98),Z3718,Z951⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3883,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u39 Z316 39),(R Z1441 u96 96),Z2948,(R u39 Z316 39)⟩,⟨Z618,(R u45 (R u39 Z1867 39) 45),Z3325,Z618⟩,⟨(R u82 Z1000 82),Z2223,Z3763,(R u82 Z1000 82)⟩,⟨(R Z1229 u96 96),Z2654,Z3945,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1293 18),(R (R Z2724 u55 55) u61 61),Z4064⟩,⟨(R u65 Z434 65),Z1510,Z3001,(R u65 Z434 65)⟩,⟨Z714,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3543,Z714⟩,⟨Z1065,(R u48 (R u45 Z2330 45) 48),Z3826,Z1065⟩⟩,⟨⟨Z185,Z1358,Z2788,Z4167⟩,⟨Z501,(R u98 Z1735 98),Z3113,Z501⟩,⟨(R u82 Z906 82),Z2064,Z3604,(R u82 Z906 82)⟩,⟨(R u82 Z1119 82),(R u48 (R Z2457 u47 47) 48),Z3860,(R u82 Z1119 82)⟩⟩,⟨⟨Z244,Z1402,(R (R Z2906 u119 119) u128 128),Z244⟩,⟨(R u79 Z555 79),(R u98 Z1828 98),(R Z3229 u128 128),(R u79 Z555 79)⟩,⟨Z962,(R u98 Z2157 98),Z3724,Z962⟩,⟨Z1182,(R (R Z2619 u55 55) u59 59),Z3896,Z1182⟩⟩,⟨⟨(R u79 Z331 79),Z1452,(R (R Z2961 u123 123) u125 125),(R u79 Z331 79)⟩,⟨(R u45 Z627 45),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3335,(R u45 Z627 45)⟩,⟨(R u82 Z1010 82),(R u48 (R u43 Z2230 43) 48),Z3774,(R u82 Z1010 82)⟩,⟨Z1248,(R Z2671 u50 50),Z3957,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1319 82),(R (R Z2748 u119 119) u125 125),(R (R Z4076 u32 32) u96 96)⟩,⟨(R u65 Z443 65),Z1534,Z3010,(R u65 Z443 65)⟩,⟨(R Z721 u80 80),(R u48 (R u39 Z2013 39) 48),Z3574,(R Z721 u80 80)⟩,⟨(R Z1074 u81 81),(R u45 Z2339 45),Z3830,(R Z1074 u81 81)⟩⟩,⟨⟨Z194,(R Z1367 u59 59),Z2795,Z194⟩,⟨(R u43 Z516 43),Z1746,(R Z3121 u123 123),(R u43 Z516 43)⟩,⟨Z917,(R u45 (R u43 Z2077 43) 45),Z3639,Z917⟩,⟨(R Z1151 u55 55),(R u48 Z2461 48),Z3868,(R Z1151 u55 55)⟩⟩,⟨⟨Z281,Z1414,(R (R Z2910 u119 119) u128 128),Z281⟩,⟨Z593,(R u98 Z1838 98),(R u63 Z3266 63),Z593⟩,⟨(R Z967 u81 81),(R u98 Z2163 98),Z3738,(R Z967 u81 81)⟩,⟨(R Z1208 u32 32),(R (R Z2641 u119 119) u123 123),Z3916,(R Z1208 u32 32)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1471 u61 61),Z2966,(R u79 Z343 79)⟩,⟨(R Z639 u15 15),(R u98 Z1936 98),Z3412,(R Z639 u15 15)⟩,⟨Z1023,Z2265,Z3789,Z1023⟩,⟨Z1265,Z2680,Z4032,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1328 82),Z2755,Z4154⟩,⟨(R u65 Z450 65),Z1546,(R Z3017 u114 114),(R u65 Z450 65)⟩,⟨(R u111 (R u79 Z768 79) 111),(R u39 Z2021 39),Z3579,(R u111 (R u79 Z768 79) 111)⟩,⟨(R u18 Z1094 18),Z2375,Z3837,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1381,(R Z2805 u114 114),(R u65 Z225 65)⟩,⟨(R u43 Z532 43),(R u43 (R u39 Z1764 39) 43),(R Z3199 u61 61),(R u43 Z532 43)⟩,⟨(R Z938 u17 17),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3683,(R Z938 u17 17)⟩,⟨Z1156,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3876,Z1156⟩⟩,⟨⟨(R Z298 u66 66),Z1429,(R (R Z2934 u59 59) u61 61),(R Z298 u66 66)⟩,⟨(R Z613 u80 80),Z1852,Z3317,(R Z613 u80 80)⟩,⟨(R u18 Z985 18),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3759,(R u18 Z985 18)⟩,⟨Z1215,(R (R Z2646 u119 119) u123 123),Z3936,Z1215⟩⟩,⟨⟨(R Z403 u80 80),Z1490,Z2977,(R Z403 u80 80)⟩,⟨Z650,(R u98 Z1944 98),Z3458,Z650⟩,⟨Z1051,(R (R Z2272 u107 107) u112 112),Z3801,Z1051⟩,⟨Z1273,Z2691,Z4048,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1285 u81 81),Z2700,Z4061⟩,⟨(R u1 Z421 1),Z1500,Z2995,(R u1 Z421 1)⟩,⟨Z694,(R u39 Z1962 39),Z3506,Z694⟩,⟨Z1059,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3809,Z1059⟩⟩,⟨⟨Z172,Z1337,Z2782,Z4161⟩,⟨Z486,(R u63 Z1568 63),(R Z3096 u59 59),Z486⟩,⟨(R u48 Z795 48),Z2056,Z3595,(R u48 Z795 48)⟩,⟨(R u82 Z1113 82),(R u48 Z2450 48),Z3854,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1393 u95 95) u123 123),(R Z2884 u55 55),(R u65 Z237 65)⟩,⟨(R u79 Z544 79),(R u34 Z1802 34),(R (R Z3225 u125 125) u128 128),(R u79 Z544 79)⟩,⟨Z952,(R u98 Z2151 98),Z3719,Z952⟩,⟨(R (R Z1179 u95 95) u119 119),Z2594,Z3884,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u39 Z319 39),(R Z1442 u96 96),Z2958,(R u39 Z319 39)⟩,⟨Z624,(R u39 Z1868 39),Z3327,Z624⟩,⟨(R u82 Z1007 82),(R u48 (R u43 Z2224 43) 48),Z3764,(R u82 Z1007 82)⟩,⟨(R Z1234 u96 96),Z2655,(R (R Z3946 u32 32) u96 96),(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1303 18),(R (R Z2726 u55 55) u61 61),(R (R Z4073 u32 32) u96 96)⟩,⟨(R u65 Z437 65),(R Z1526 u32 32),Z3003,(R u65 Z437 65)⟩,⟨(R Z718 u80 80),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3551,(R Z718 u80 80)⟩,⟨Z1069,(R u48 (R u45 Z2331 45) 48),Z3827,Z1069⟩⟩,⟨⟨Z186,(R Z1363 u59 59),Z2789,Z186⟩,⟨(R Z509 u66 66),(R u98 Z1736 98),(R (R Z3118 u123 123) u128 128),(R Z509 u66 66)⟩,⟨(R u82 Z907 82),(R u45 (R u43 Z2065 43) 45),Z3613,(R u82 Z907 82)⟩,⟨(R u82 Z1120 82),(R u48 (R Z2458 u47 47) 48),Z3861,(R u82 Z1120 82)⟩⟩,⟨⟨Z249,Z1403,(R (R Z2907 u119 119) u128 128),Z249⟩,⟨(R Z562 u107 107),(R u98 Z1829 98),(R u63 Z3236 63),(R Z562 u107 107)⟩,⟨Z963,(R u98 Z2158 98),Z3733,Z963⟩,⟨Z1186,(R (R Z2620 u55 55) u59 59),Z3902,Z1186⟩⟩,⟨⟨Z332,Z1455,(R Z2962 u123 123),Z332⟩,⟨(R u45 Z628 45),Z1905,Z3337,(R u45 Z628 45)⟩,⟨(R u82 Z1011 82),(R u43 Z2233 43),Z3784,(R u82 Z1011 82)⟩,⟨(R Z1256 u17 17),(R Z2673 u50 50),Z3959,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1322 82),(R (R Z2750 u119 119) u125 125),(R (R Z4077 u32 32) u96 96)⟩,⟨(R u65 Z446 65),Z1535,(R Z3013 u114 114),(R u65 Z446 65)⟩,⟨(R Z723 u80 80),(R u48 (R u39 Z2016 39) 48),Z3575,(R Z723 u80 80)⟩,⟨Z1076,(R u48 Z2341 48),Z3831,Z1076⟩⟩,⟨⟨(R u1 Z205 1),Z1369,Z2799,(R u1 Z205 1)⟩,⟨(R u43 Z521 43),(R u43 (R u39 Z1751 39) 43),(R (R Z3122 u123 123) u128 128),(R u43 Z521 43)⟩,⟨Z922,(R u45 Z2083 45),Z3641,Z922⟩,⟨(R Z1153 u55 55),Z2488,Z3873,(R Z1153 u55 55)⟩⟩,⟨⟨Z287,Z1423,Z2912,Z287⟩,⟨Z595,(R u98 Z1839 98),(R u63 (R u48 Z3267 48) 63),Z595⟩,⟨Z970,(R u43 Z2172 43),Z3739,Z970⟩,⟨Z1211,(R (R Z2642 u119 119) u123 123),Z3917,Z1211⟩⟩,⟨⟨Z386,(R Z1473 u61 61),Z2968,Z386⟩,⟨(R u79 Z645 79),(R u98 Z1937 98),Z3422,(R u79 Z645 79)⟩,⟨Z1038,Z2269,Z3791,Z1038⟩,⟨Z1267,Z2681,(R (R Z4035 u32 32) u96 96),Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1329 82),Z2756,Z4156⟩,⟨(R u65 Z452 65),(R Z1547 u96 96),Z3071,(R u65 Z452 65)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u48 Z2025 48),Z3589,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u82 Z1103 82),(R (R Z2376 u109 109) u112 112),Z3839,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1388 u95 95),Z2859,(R u65 Z226 65)⟩,⟨(R Z533 u15 15),(R u39 Z1765 39),(R Z3200 u61 61),(R Z533 u15 15)⟩,⟨Z948,Z2117,Z3684,Z948⟩,⟨Z1158,Z2525,Z3880,Z1158⟩⟩,⟨⟨Z300,Z1430,(R (R Z2935 u59 59) u61 61),Z300⟩,⟨(R Z614 u80 80),(R u45 (R u39 Z1854 39) 45),Z3318,(R Z614 u80 80)⟩,⟨(R u82 Z997 82),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3760,(R u82 Z997 82)⟩,⟨Z1218,Z2647,Z3938,Z1218⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z1495 u95 95) u125 125),(R Z2990 u50 50),(R Z404 u80 80)⟩,⟨Z652,(R u98 Z1948 98),Z3475,Z652⟩,⟨Z1052,(R (R Z2274 u107 107) u112 112),Z3803,Z1052⟩,⟨Z1274,Z2693,Z4049,Z1274⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
