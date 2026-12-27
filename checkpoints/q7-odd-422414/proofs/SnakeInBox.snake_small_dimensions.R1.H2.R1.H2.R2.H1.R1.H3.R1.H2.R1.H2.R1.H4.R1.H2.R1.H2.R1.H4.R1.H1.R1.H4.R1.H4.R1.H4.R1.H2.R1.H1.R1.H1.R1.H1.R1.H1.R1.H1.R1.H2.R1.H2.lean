import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2573787 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 131953878499386) (lf 141838208024582) (lf 141838208024582)) (lf 26941189316623) (lf 63227757748243) (lf 2039929)) (node (lf 43433863536647) (lf 133603213598867) (lf 16711885013) (lf 3162411)) (node (lf 84628054252200188107210772) (lf 9150449853405433594024) (lf 1612345848116297798) (lf 3539303)) (node (lf 30239724199943) (lf 1035945575462789254) (lf 132507057627309) (lf 85772107743256))) (node (node (node (lf 10134610055) (lf 128656685744206) (lf 10134610055) (lf 10134610055)) (lf 26941189333009) (lf 5973385299) (lf 2072701)) (node (lf 792721505079378060) (lf 1098979476296319124) (lf 121510733373595) (lf 3506487)) (node (lf 50031738707979) (lf 102816283967642) (lf 66528037642313) (lf 3457393)) (node (lf 7046766631) (lf 50033081278475) (lf 1695919) (lf 105563585773596))) (node (node (node (lf 900803498022609030) (lf 136354072559706) (lf 900803498022609030) (lf 900803498022609030)) (lf 132503030849681) (lf 48934106488855) (lf 8658067521)) (node (lf 14161240211) (lf 1515577) (lf 139103053766869) (lf 3195205)) (node (lf 85837127663781805736280076) (lf 35738222010401) (lf 1925227) (lf 3473785)) (node (lf 58827831877675) (lf 630859) (lf 1666395641519816754) (lf 1785946))) (node (node (node (lf 13624369291) (lf 138555109113976) (lf 13624369291) (lf 13624369291)) (lf 63225878454323) (lf 118211594469526) (lf 3383707)) (node (lf 100615582834835) (lf 106115288719541) (lf 1802400) (lf 3490135)) (node (lf 12953329821) (lf 56630151028807) (lf 1941613) (lf 3539327)) (node (lf 1053937981860438154) (lf 5302181903) (lf 68727597867093) (lf 102266795671606)))) (node (node (node (node (lf 9799024774) (lf 113262583201856) (lf 9799024774) (lf 9799024774)) (lf 1360113478899384334) (lf 133605092925651) (lf 13872528070710125068344)) (node (lf 113809185431687) (lf 1089973376486105234) (lf 14564270233) (lf 3408175)) (node (lf 119307817394327) (lf 33539064487979) (lf 15638257891) (lf 3359083)) (node (lf 10847144907794660253702) (lf 7047028807) (lf 1080994218401956012) (lf 105563317338136))) (node (node (node (lf 13355901063) (lf 138552290541646) (lf 13355901063) (lf 13355901063)) (lf 62125695688721) (lf 14564368595) (lf 14020102025498824900668)) (node (lf 5570224147) (lf 1396146674501828630) (lf 120960977617050) (lf 3440955)) (node (lf 102814874558603) (lf 68723839311931) (lf 136905372803303) (lf 3391859)) (node (lf 11879653543) (lf 120410416455883) (lf 62129722695729) (lf 126454307012636))) (node (node (node (lf 2885804043) (lf 133056342933606) (lf 2885804043) (lf 2885804043)) (lf 106114751733905) (lf 12617996333166656897046) (lf 3162371)) (node (lf 46731190542357) (lf 35737953558569) (lf 14832803997) (lf 3162439)) (node (lf 8117288054694580748428) (lf 11806492703664302850080) (lf 1630362445917470794) (lf 3375485)) (node (lf 58827831861259) (lf 761933) (lf 134706483716275) (lf 1982578))) (node (node (lf 24740957921293) (lf 63225610002451) (lf 66526426882073) (lf 3490073)) (node (lf 118209782161559) (lf 136902151184567) (lf 63229100089443) (lf 3440987)) (node (lf 12953329809) (lf 56630687883271) (lf 68726792478797) (lf 95667175669776)) (node (lf 4094042157) (lf 13893198023) (lf 139104933028083) (lf 126456051843126)))) (node (node (node (node (lf 4764852231) (lf 128655746220096) (lf 4764852231) (lf 4764852231)) (lf 11879702695) (lf 120410953375891) (lf 136905641107641)) (node (lf 927820697673220230) (lf 3557187605) (lf 1794139) (lf 3162419)) (node (lf 7969822190145161576584) (lf 1414163272302936090) (lf 15504007335) (lf 3539307)) (node (lf 127005875314855) (lf 15638143177) (lf 1974503) (lf 126454038577176))) (node (node (node (lf 22541666230281) (lf 131955757547606) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446929) (lf 14832836821) (lf 139104597410012)) (node (lf 10134659219) (lf 101717107957911) (lf 1810525) (lf 3350935)) (node (lf 120409073868939) (lf 68723839311925) (lf 136905372803241) (lf 3539315)) (node (lf 12416589993) (lf 129207314800843) (lf 16175177905) (lf 136349911810076))) (node (node (node (lf 9597722763) (lf 133056611369066) (lf 9597722763) (lf 9597722763)) (lf 7084346957107568115856) (lf 119311441748167) (lf 3293443)) (node (lf 954862087519248530) (lf 66524279136281) (lf 139103053652125) (lf 3457359)) (node (lf 1318945) (lf 12953452704) (lf 15906726115) (lf 3473789)) (node (lf 102816082665643) (lf 15906480331) (lf 134156727894194) (lf 105564793733166))) (node (node (lf 95118293082253) (lf 11289920815357093109778) (lf 136903762043093) (lf 3178789)) (node (lf 963853893275631750) (lf 106115288703129) (lf 133606435250403) (lf 3318163)) (node (lf 1417385) (lf 127008023060679) (lf 13429788191944845393964) (lf 113259361976336)) (node (lf 15906218155) (lf 7583948817) (lf 139104664576181) (lf 136351656640566)))) (node (node (node (node (lf 79187223900077411688054791) (lf 138551351017536) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1450033) (lf 981902380739747986) (lf 136905573990584)) (node (lf 97317584773257) (lf 93091568025198314593337364) (lf 12765570287955624935450) (lf 3359031)) (node (lf 50029725442067) (lf 12550815914) (lf 62129454243913) (lf 3285391)) (node (lf 819750800968704134) (lf 1663051) (lf 1925327) (lf 138548666662936))) (node (node (node (lf 110510650499207) (lf 126458467762266) (lf 110510650499207) (lf 110510650499207)) (lf 106114751783081) (lf 16443416725) (lf 1056863)) (node (lf 10403111059) (lf 101167352135846) (lf 14832853205) (lf 3473729)) (node (lf 981886983818403978) (lf 68723570810909) (lf 1117024664621465768) (lf 3375481)) (node (lf 8560118009301034123400) (lf 981897982156300426) (lf 1990771) (lf 1523770))) (node (node (node (lf 10403045515) (lf 136355548954736) (lf 10403045515) (lf 10403045515)) (lf 8855301943827497287824) (lf 118761685926086) (lf 3449251)) (node (lf 47830433718279) (lf 35737953443865) (lf 6376054863) (lf 3359063)) (node (lf 35736342700049) (lf 1745097) (lf 130307900137643) (lf 3408255)) (node (lf 129204227498123) (lf 15906480269) (lf 68727597867123) (lf 131953073193006))) (node (node (lf 25839664226315) (lf 133603213615283) (lf 14564384921) (lf 3309861)) (node (lf 1253401) (lf 136902151184553) (lf 1892455) (lf 3359079)) (node (lf 1368103) (lf 118211393151111) (lf 139104127639725) (lf 131951059927056)) (node (lf 1062946280693907596) (lf 1728595) (lf 1135043461982863540) (lf 117660227125306))))) (node (node (node (node (node (lf 1138823) (lf 133053390143546) (lf 1138823) (lf 1138823)) (lf 25841409253391) (lf 63228026183699) (lf 66528306077753)) (node (lf 96216999387275) (lf 837769598330101906) (lf 14564368537) (lf 3244331)) (node (lf 84628054252200188107210760) (lf 9150418326558640242840) (lf 1612345848116297766) (lf 3211625)) (node (lf 56628540203047) (lf 1646665) (lf 139104127393965) (lf 1245208))) (node (node (node (lf 11208351879) (lf 131955220676686) (lf 11208351879) (lf 11208351879)) (lf 62125695688745) (lf 6241820755) (lf 68727329366109)) (node (lf 792721505079378056) (lf 1499191) (lf 120410684874907) (lf 3522871)) (node (lf 10404224881745549475850) (lf 35738222026805) (lf 66528037642281) (lf 3482023)) (node (lf 3825606697) (lf 58829174300683) (lf 1080992568866095278) (lf 113260167282716))) (node (node (node (lf 900812294652502150) (lf 138553095848026) (lf 900812294652502150) (lf 900812294652502150)) (lf 106114751766673) (lf 52232641470535) (lf 8658034801)) (node (lf 14161436819) (lf 35737953558581) (lf 139103053766861) (lf 3227973)) (node (lf 85837127663781805736230924) (lf 11806492703664571351088) (lf 59930565173291) (lf 3539321)) (node (lf 32438747488267) (lf 6241755211) (lf 1666395641519685682) (lf 1884262))) (node (node (lf 13624500363) (lf 63225475784723) (lf 1777753) (lf 3522823)) (node (lf 118207768879251) (lf 136901614297269) (lf 1769632) (lf 3539287)) (node (lf 106113677861009) (lf 56630687899719) (lf 68727060930667) (lf 83572547584016)) (node (lf 1417261) (lf 52232104534087) (lf 68727597867061) (lf 105565330604086)))) (node (node (node (node (lf 1105927) (lf 117660629778496) (lf 1105927) (lf 1105927)) (lf 1360112928808026126) (lf 118211795902611) (lf 13872528070709319761976)) (node (lf 113811198697611) (lf 1482805) (lf 16711884953) (lf 3440943)) (node (lf 119309428007063) (lf 33539064422427) (lf 128108608643271) (lf 3391851)) (node (lf 10847144912192706764806) (lf 860233) (lf 1135037413930401964) (lf 113259898847256))) (node (node (node (lf 13356032135) (lf 119861129461846) (lf 13356032135) (lf 13356032135)) (lf 62126769446957) (lf 14832804051) (lf 14020102025498824769596)) (node (lf 3422773267) (lf 1396146674501730326) (lf 120960977551514) (lf 3473723)) (node (lf 120407060603019) (lf 33539064504349) (lf 136904835915977) (lf 3424627)) (node (lf 12416524455) (lf 113813212455051) (lf 7584161841) (lf 128653330300956))) (node (node (node (lf 5033287691) (lf 136354877866086) (lf 5033287691) (lf 5033287691)) (lf 132504104607913) (lf 12617969311018801217558) (lf 3187075)) (node (lf 99516339658901) (lf 35737953558553) (lf 16980353229) (lf 3211591)) (node (lf 990879889489084564) (lf 106115288670369) (lf 1630362445917470762) (lf 3391869)) (node (lf 10994520702001000833034) (lf 893005) (lf 134706483585203) (lf 2031736))) (node (node (lf 42333143965709) (lf 63225878437907) (lf 66526426865689) (lf 3522841)) (node (lf 118209782145171) (lf 101717107875993) (lf 194620672491619) (lf 3473755)) (node (lf 864779649611399312) (lf 12027664488512367419398) (lf 68726792478765) (lf 100065222246416)) (node (lf 7315267629) (lf 13893197967) (lf 136905641320661) (lf 128655075131446)))) (node (node (node (node (lf 2617434119) (lf 131954281152576) (lf 2617434119) (lf 2617434119)) (lf 11745452199) (lf 133605092909203) (lf 136904835801273)) (node (lf 927837190347636870) (lf 7852171315) (lf 51133398278171) (lf 3277107)) (node (lf 7969822190145161560200) (lf 1414162721943142426) (lf 1044962122311188646) (lf 3178861)) (node (lf 100617059360903) (lf 14564270217) (lf 1974479) (lf 128653061865496))) (node (node (node (lf 40133852274697) (lf 133055269191766) (lf 40133852274697) (lf 40133852274697)) (lf 106114751783085) (lf 16443449557) (lf 16980541676)) (node (lf 10403094675) (lf 101717107859607) (lf 68725718605853) (lf 3375425)) (node (lf 837755303000948874) (lf 35738221912093) (lf 132506789159081) (lf 3277173)) (node (lf 15637815465) (lf 120410416439435) (lf 16175145137) (lf 138548935098396))) (node (node (node (lf 10403029131) (lf 136355146301546) (lf 10403029131) (lf 10403029131)) (lf 8855301943827497320616) (lf 119311441748119) (lf 3326211)) (node (lf 1237015) (lf 35737953542169) (lf 9298154428528259072156) (lf 3490127)) (node (lf 18143888220177) (lf 106115221553312) (lf 15906726091) (lf 3539325)) (node (lf 96218878664843) (lf 13758980237) (lf 134156727763122) (lf 113261375242286))) (node (node (lf 112710479126669) (lf 102816619602099) (lf 119311441764505) (lf 3195173)) (node (lf 963870386017198226) (lf 136902151184565) (lf 15705358563) (lf 3514795)) (node (lf 1482921) (lf 118210990497927) (lf 13429788193594314162220) (lf 117657408552976)) (node (lf 11879686285) (lf 7583932433) (lf 139104933028053) (lf 138550679928886)))) (node (node (node (node (lf 9597689991) (lf 117661569302606) (lf 9597689991) (lf 9597689991)) (lf 35737416622125) (lf 1089988771796639890) (lf 1121530463204868280)) (node (lf 6493974569610265067656) (lf 12416622771) (lf 12765570287405265141786) (lf 3408183)) (node (lf 32437539397643) (lf 12550815898) (lf 62129454243881) (lf 3375473)) (node (lf 1035923583082487942) (lf 50033081294923) (lf 1925295) (lf 1277980))) (node (node (node (lf 110512261111943) (lf 128657491050586) (lf 110512261111943) (lf 110512261111943)) (lf 97318524493969) (lf 1761367) (lf 25636634718)) (node (lf 12013723795) (lf 101167352135830) (lf 14832853197) (lf 3522881)) (node (lf 981886983751221386) (lf 68723570745373) (lf 1080992019110232232) (lf 3408249)) (node (lf 1400875) (lf 1053955576194228362) (lf 64329148424243) (lf 1572928))) (node (node (node (lf 11476787339) (lf 138554572243056) (lf 11476787339) (lf 11476787339)) (lf 1466419) (lf 118761685926038) (lf 3482023)) (node (lf 47832447000599) (lf 66524816023593) (lf 14832836769) (lf 3408215)) (node (lf 88521223381137) (lf 1745101) (lf 15772442795) (lf 3441023)) (node (lf 102816082649227) (lf 1062970472097464460) (lf 66528306159701) (lf 133052584837166))) (node (node (lf 25839664226311) (lf 102816619585683) (lf 136903762043081) (lf 3326245)) (node (lf 48930482233367) (lf 136902151184537) (lf 57731273482311) (lf 3408231)) (node (lf 30239724216359) (lf 127008023044231) (lf 130307900154029) (lf 133050571571216)) (node (lf 1433647) (lf 63228026200147) (lf 1117027414004367540) (lf 119859250413626))))) (node (node (node (node (node (lf 1204359) (lf 136351925076026) (lf 1204359) (lf 1204359)) (lf 1360113478899417126) (lf 12470512453668838203410) (lf 13872528070710125199448)) (node (lf 113809185431691) (lf 1089973376620331187) (lf 136903762026649) (lf 3309867)) (node (lf 88520954929289) (lf 9150449853405299277976) (lf 1612345848116068390) (lf 3309929)) (node (lf 56628003266567) (lf 598087) (lf 1135039063399416012) (lf 100065759117336))) (node (node (node (lf 13355835527) (lf 133054732320846) (lf 13355835527) (lf 13355835527)) (lf 35737416622097) (lf 7852433491) (lf 68727329366077)) (node (lf 792721505079361672) (lf 31339772796967) (lf 120960977617098) (lf 3359035)) (node (lf 102814874558611) (lf 35738222026797) (lf 13282196222757367775272) (lf 3539313)) (node (lf 7046832169) (lf 58829979607051) (lf 1974385) (lf 117658213859356))) (node (node (node (lf 1138699) (lf 128658296356966) (lf 1138699) (lf 1138699)) (lf 132504104607917) (lf 47834326425623) (lf 8658034753)) (node (lf 15944596496403) (lf 31339772813337) (lf 139103053766813) (lf 3293509)) (node (lf 88521223397517) (lf 11806492703664571351072) (lf 59930564976683) (lf 3187075)) (node (lf 58827831894059) (lf 7315497035) (lf 1666395090623021106) (lf 1917034))) (node (node (lf 7453250302387237781643) (lf 32439284424723) (lf 66526426882133) (lf 3375385)) (node (lf 100615582834823) (lf 106115288719529) (lf 14765719712) (lf 3359067)) (node (lf 10805780625) (lf 56630687948871) (lf 62129722712141) (lf 85771570872336)) (node (lf 3288703019) (lf 43435743043599) (lf 13724918087124272185396) (lf 113261912113206)))) (node (node (node (node (lf 1543626759) (lf 119859653066816) (lf 1543626759) (lf 1543626759)) (lf 97318524510375) (lf 133605361361107) (lf 136905641238745)) (node (lf 113811198697607) (lf 3825639475) (lf 136903761928345) (lf 3457327)) (node (lf 119309428072601) (lf 1414163272303001642) (lf 15638257831) (lf 3441003)) (node (lf 100617059377319) (lf 14564270279) (lf 1135039063399170220) (lf 117657945423896))) (node (node (node (lf 7305658333200028598407) (lf 126458199326806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695672337) (lf 16443416787) (lf 14020102025498287898684)) (node (lf 5570256915) (lf 1396146124410372118) (lf 990912328639266970) (lf 3506491)) (node (lf 120409073885339) (lf 68723570860085) (lf 136904835915945) (lf 3473779)) (node (lf 11342766217) (lf 129207314784459) (lf 13577380161132188991536) (lf 131951865233436))) (node (node (node (lf 2885902347) (lf 138553901154406) (lf 2885902347) (lf 2885902347)) (lf 132503030800529) (lf 12617996333166656798742) (lf 3227907)) (node (lf 954848893111279762) (lf 66524816023607) (lf 14832738461) (lf 3244363)) (node (lf 990879889489084556) (lf 12953518256) (lf 1630362445917274154) (lf 3416479)) (node (lf 10994736874783114616842) (lf 7315628109) (lf 133605898215603) (lf 2064508))) (node (node (lf 95117487743115) (lf 11289668611578937106450) (lf 66526426767385) (lf 3244315)) (node (lf 118209782145159) (lf 136901614297257) (lf 194621209362531) (lf 3490139)) (node (lf 368681) (lf 118211393167559) (lf 68727060930637) (lf 102264245534736)) (node (lf 7315365933) (lf 113813011087502) (lf 136905641320629) (lf 131953610063926)))) (node (node (node (node (lf 4764917767) (lf 133053792796736) (lf 4764917767) (lf 4764917767)) (lf 11745452175) (lf 133605361344659) (lf 136905574121688)) (node (lf 1187857) (lf 4094107701) (lf 12765570287955625001034) (lf 3309875)) (node (lf 1269787) (lf 102816351084699) (lf 1908841) (lf 3244397)) (node (lf 127005875364007) (lf 15638012041) (lf 1974447) (lf 131951596797976))) (node (node (node (lf 84122371432583) (lf 136353804124246) (lf 84122371432583) (lf 84122371432583)) (lf 97318524526737) (lf 16443482325) (lf 16980541660)) (node (lf 12013707411) (lf 100617327796375) (lf 68725718556701) (lf 3408193)) (node (lf 981870491076804746) (lf 68723839311917) (lf 136904835670185) (lf 3342709)) (node (lf 12416524425) (lf 129207314768011) (lf 132507057856689) (lf 1425454))) (node (node (node (lf 11476770955) (lf 138554169589866) (lf 11476770955) (lf 11476770955)) (lf 8855234388183685070992) (lf 119311441649815) (lf 3350935)) (node (lf 30238247673875) (lf 66524816023605) (lf 6376087639) (lf 3244369)) (node (lf 35736342732825) (lf 178126521466952) (lf 15906726059) (lf 3359103)) (node (lf 102815948431499) (lf 15906611405) (lf 133605831098546) (lf 126455514972206))) (node (node (lf 918828892453707914) (lf 133602945179827) (lf 14564384969) (lf 3227941)) (node (lf 963870386017198214) (lf 136901614280857) (lf 16242229475) (lf 3162467)) (node (lf 1482925) (lf 127007083520135) (lf 139104396091627) (lf 126453501706256)) (node (lf 15906250925) (lf 7583899665) (lf 139104933028021) (lf 105565599039546)))) (node (node (node (node (lf 10134560903) (lf 119860592590926) (lf 10134560903) (lf 10134560903)) (lf 26941189365777) (lf 1089990970819895442) (lf 136904768684216)) (node (lf 720655664502898824) (lf 16443154611) (lf 121510733439179) (lf 3424567)) (node (lf 50031738724379) (lf 12550750362) (lf 66527500755017) (lf 3408241)) (node (lf 3288670247) (lf 58829174317131) (lf 1892559) (lf 100066027552796))) (node (node (node (lf 110511187435657) (lf 131956025983066) (lf 110511187435657) (lf 110511187435657)) (lf 106114751783057) (lf 52232775721043) (lf 8658067577)) (node (lf 14161207443) (lf 101167352037526) (lf 16980353243) (lf 3547567)) (node (lf 1286173) (lf 1581121) (lf 1117020816129196200) (lf 3424633)) (node (lf 32438747504683) (lf 1053962173263995018) (lf 63228563054643) (lf 1687630))) (node (node (node (lf 13624270987) (lf 136355683172466) (lf 13624270987) (lf 13624270987)) (lf 32439284441139) (lf 972895731106496662) (lf 3514795)) (node (lf 47832446984211) (lf 66524816023577) (lf 1802456) (lf 3424599)) (node (lf 10805813401) (lf 14228750536) (lf 15772246187) (lf 3473791)) (node (lf 129205167055019) (lf 1695823) (lf 66528306159669) (lf 136351119769646))) (node (node (lf 43433863553039) (lf 133603213631667) (lf 119311441666201) (lf 3162407)) (node (lf 48932092911641) (lf 136901614182553) (lf 57731273482279) (lf 3424615)) (node (lf 56628003282983) (lf 963883583378350214) (lf 139104396091597) (lf 136349106503696)) (node (lf 26941189349415) (lf 63227623530515) (lf 1135041812513849524) (lf 126456320278586))))) (node (node (node (node (node (lf 1204363) (lf 138550948364346) (lf 1204363) (lf 1204363)) (lf 1360113478899417102) (lf 120410953392339) (lf 13872528070710125199416)) (node (lf 96216999387271) (lf 1089971177462849682) (lf 16711885001) (lf 3359023)) (node (lf 101715631349911) (lf 1531963) (lf 1612345298024710182) (lf 3342697)) (node (lf 56628540137479) (lf 5973286983) (lf 1135039063399415980) (lf 102264782405656))) (node (node (node (lf 11208417415) (lf 136353267253326) (lf 11208417415) (lf 11208417415)) (lf 62126769446959) (lf 7852499029) (lf 14020102025498824900700)) (node (lf 3422740499) (lf 1396146674501828646) (lf 990912328639266970) (lf 3391803)) (node (lf 120407060603027) (lf 35738222026781) (lf 13282196226605859799080) (lf 3359091)) (node (lf 7046897705) (lf 12175256455500821782538) (lf 7584194665) (lf 119857237147676))) (node (node (node (lf 1812062219) (lf 131956831289446) (lf 1812062219) (lf 1812062219)) (lf 132503030833297) (lf 12617996333166656897094) (lf 8657969217)) (node (lf 29139004497941) (lf 66524279136309) (lf 16980353237) (lf 3342661)) (node (lf 121506840682651) (lf 11806492703664571285536) (lf 58830516477995) (lf 3219847)) (node (lf 58827026554891) (lf 5167996941) (lf 134706483716307) (lf 1966192))) (node (node (lf 15944059559947) (lf 63225878470707) (lf 66526426882121) (lf 3408153)) (node (lf 118207768879239) (lf 106115288719513) (lf 1859683) (lf 3391835)) (node (lf 12953329817) (lf 56630151012359) (lf 62129722712109) (lf 1179664)) (node (lf 4094009387) (lf 12322848423038629232654) (lf 13724936103172250435636) (lf 119858981978166)))) (node (node (node (node (lf 2617368583) (lf 126456722931776) (lf 2617368583) (lf 2617368583)) (lf 11879702699) (lf 133605361377491) (lf 136905641238713)) (node (lf 783705509597364358) (lf 4094074931) (lf 9150562459341049888920) (lf 3522863)) (node (lf 6789122479188201341064) (lf 1414163272303001626) (lf 15504007367) (lf 3457387)) (node (lf 100616656707719) (lf 15638012103) (lf 1974507) (lf 119856968712216))) (node (node (node (lf 13745036271623) (lf 128657222615126) (lf 13745036271623) (lf 13745036271623)) (lf 62126769446953) (lf 14295916693) (lf 139104664527069)) (node (lf 5570453523) (lf 101717107957927) (lf 120410617757850) (lf 3522875)) (node (lf 120409073868947) (lf 68723570860061) (lf 136905372803273) (lf 3506547)) (node (lf 15637749927) (lf 120410282221707) (lf 16175177961) (lf 133051376877596))) (node (node (node (lf 5033517067) (lf 131957099724906) (lf 5033517067) (lf 5033517067)) (lf 132504104607889) (lf 12617996332616565440534) (lf 3285391)) (node (lf 954862087250813074) (lf 31339772715033) (lf 16980353181) (lf 3342667)) (node (lf 990878240020267148) (lf 12953518240) (lf 1630361895557480490) (lf 3441021)) (node (lf 10994736881380184383498) (lf 14832738507) (lf 134156727894226) (lf 100067235512366))) (node (node (lf 112711552835723) (lf 11289920813158069854226) (lf 14564384981) (lf 3522845)) (node (lf 819738705199775878) (lf 136901614297241) (lf 194621209395299) (lf 3539291)) (node (lf 160532187676712) (lf 113812943986823) (lf 68727060930605) (lf 105562780467216)) (node (lf 11879686315) (lf 5302231057) (lf 139104664576213) (lf 133053121708086)))) (node (node (node (node (lf 4765048839) (lf 136352327729216) (lf 4765048839) (lf 4765048839)) (lf 792729753094504590) (lf 1089990970954121427) (lf 136905574121656)) (node (lf 1140973577) (lf 7852204085) (lf 12765570287955625000986) (lf 3391797)) (node (lf 32437539397651) (lf 102816283967642) (lf 66528037642343) (lf 3342701)) (node (lf 127005875298439) (lf 1044953874296258696) (lf 1925351) (lf 136349643374616))) (node (node (node (lf 92918464454791) (lf 138552827412566) (lf 92918464454791) (lf 92918464454791)) (lf 132503030849709) (lf 14832803989) (lf 16980476124)) (node (lf 14161191059) (lf 828762948696850582) (lf 68725718491165) (lf 3440961)) (node (lf 981886983818403986) (lf 68723839311901) (lf 1117024664621465800) (lf 3252619)) (node (lf 15637881001) (lf 1053962173398221003) (lf 132506990739632) (lf 1490998))) (node (node (node (lf 13624254603) (lf 133057014022256) (lf 13624254603) (lf 13624254603)) (lf 8855301943827497320592) (lf 118211661586583) (lf 3416479)) (node (lf 47830433718291) (lf 66524279119897) (lf 6376087631) (lf 3162451)) (node (lf 35736342732817) (lf 1679561) (lf 130307900334251) (lf 3383707)) (node (lf 129205167038635) (lf 14832738445) (lf 2007157) (lf 128654538260526))) (node (node (lf 1171471) (lf 102816485367955) (lf 16711885015) (lf 3260709)) (node (lf 963870385950048390) (lf 106115288604825) (lf 16242262243) (lf 3342691)) (node (lf 12081004712) (lf 127008023109831) (lf 139104127639757) (lf 128652524994576)) (node (lf 15906218125) (lf 1513252360850833424) (lf 139104664330421) (lf 113262180548666)))) (node (node (node (node (lf 11208302727) (lf 126457662455886) (lf 11208302727) (lf 11208302727)) (lf 35737416622121) (lf 1089990970954113170) (lf 1121530463204868280)) (node (lf 792713258540826760) (lf 16443187381) (lf 121510733439131) (lf 3473719)) (node (lf 50031738707987) (lf 102816283967642) (lf 66527500754985) (lf 3441009)) (node (lf 3825541159) (lf 58829979639883) (lf 1892527) (lf 102265050841116))) (node (node (node (lf 756688309946753158) (lf 133055537627226) (lf 756688309946753158) (lf 756688309946753158)) (lf 132504104607919) (lf 52232775721031) (lf 8658067569)) (node (lf 12013756563) (lf 100617260679318) (lf 14832853149) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 35738222010417) (lf 1117024664621220008) (lf 3449251)) (node (lf 58827026571307) (lf 1679437) (lf 1666395641519816786) (lf 1753174))) (node (node (node (lf 11476885643) (lf 138554706460786) (lf 11476885643) (lf 11476885643)) (lf 63225610018867) (lf 118761685827734) (lf 3547567)) (node (lf 47832446984199) (lf 66524279021593) (lf 14765719712) (lf 3473751)) (node (lf 10805813393) (lf 1630279) (lf 1062978719843958954) (lf 3506559)) (node (lf 129205167022219) (lf 5302214727) (lf 68727329415221) (lf 138550143057966))) (node (node (lf 43433863536651) (lf 133602945163411) (lf 136903762043033) (lf 3326247)) (node (lf 84628054144109948558278664) (lf 7084382990303170461848) (lf 56631493189671) (lf 3457383)) (node (lf 56628540153895) (lf 1035941177416278150) (lf 139104396091565) (lf 138548129792016)) (node (lf 26941189349391) (lf 63228026216531) (lf 1135043461982617780) (lf 128655343566906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f42431c40f08b1 0x1dba3e8c2290462 0x1da63e88769044e 0x1a2a37cc7570df1) (w 0x1d5c35947d18e7e 0x219e02d808e90cb 0x1cf235dc65f0d75 0x21ae35b88698e7e)) (q (w 0x1cf639e873f0e3d 0x1a1a23ec47d06b9 0x21be39c886d8eae 0x18ea438c5170c09) (w 0x1ce2439c6610eaa 0x1d5c3aa48758eae 0x21e637c873890ef 0x21ee28b88710a02))) (q (q (w 0x19e2352c7570d49 0xd540b786c50de2 0x21fe32d86fe90fb 0x21dc39c48818a0e) (w 0x21c4441c63b10ef 0x221e4328686910b 0x129243ac8750d31 0x1d5c38d48898762)) (q (w 0x1c52446c7551117 0x15c62b886750e6e 0x1c6a447c1830409 0x9f418c489190da) (w 0x225611383489127 0x1eb244bc75f0c75 0x39c22f4899864e 0x14412c81f881cf)))) (q (q (q (w 0x5dc02d808b010a 0x22760e282069137 0x2244fc7b50f72 0x1d1434848a18502) (w 0x5bc13786710d23 0x229616682a69147 0x17fa453c3290685 0xcb431448a9853e)) (q (w 0x16b2455c63d0bc6 0x10a456c2230a46 0x1cf42d648af803e 0x158c28b88b18c16) (w 0xa0a45ac63d1167 0x7c431948b78536 0x22ee35286b29173 0x1cdc36148bd861a))) (q (q (w 0x230623f861c917f 0x5da461c5e90ba5 0x122427148c585e2 0x232624584e2918f) (w 0x1b42465c6610e91 0x92c1a946d18e46 0x1b4e37986d2919b 0x1ad2467c6590d39)) (q (w 0x1f02468c74b0e9a 0x4ac00448d389aa 0x4a40044127824e 0x1d5c37248d5824a) (w 0x1ab632e86ac91af 0x1bb246cc74d0d4d 0x49c3fd46ad8d5a 0x235c3a4412791aa))))) (q (q (q (q (w 0x237632a86c691b7 0x13823adc75b0c75 0x1224241835d0996 0x131c1ae48df89c6) (w 0xbdc46248e18996 0x238e1d484aa918b 0x11cc23e48e58986 0x11f613387b688e7)) (q (w 0x1a32473c4bd09c1 0x1ae410488e98cb6 0x1984343820891d7 0x4e400381368d0f) (w 0x1ef426c87be826f 0x23b63ab86988273 0x1aca477c86b0c11 0x1a82478c2ab11da))) (q (q (w 0x1cfc36e465d8cba 0x1ce43ab86d891e7 0x1a34391875c8db3 0x23d6104868d8c76) (w 0x824347c65f0d1d 0x23e6119835091ef 0x1d2a47dc4c306b9 0x6bc0bb48fd8e9a)) (q (w 0x240617782ba91ff 0x1a4a481c23302ed 0x193e33b82710c9e 0x19560b786550cf5) (w 0x240a33dc5e90c31 0x7bc18c46938472 0x17b447f4903869a 0xc6247fc6190c3a)))) (q (q (q (w 0x241e18d890580be 0x116a484c1db0011 0x15c40b7490b8822 0x24362f485d08ae3) (w 0x1b9a487c8eb068d 0x244e36d89118e9a 0x2456320863d102d 0x245e3dd86450f95)) (q (w 0x14bc48cc8e109b9 0x191441a491b8c3a 0x247e2f48614923b 0x24863218647102d) (w 0xd42491c8e109c1 0x21fc36f49258d26 0x1f4434e49278a0a 0x24a61e784e08fa3))) (q (q (w 0xd3a495c24506a1 0x24be173892d82ce 0x196436e844d0f7d 0x234c3df46dd8d16) (w 0x24c61d984a491a7 0x24ce42483ff1071 0x24d619483270f65 0x18ec1a388650ea9)) (q (w 0x1ea2432c3370eab 0x141249bc7fd064e 0x13a43e249398a2e 0x1d7a49ec7c91277) (w 0x9cc18c475f8de6 0x250632d8720927f 0x1ce44a1c7570e11 0xcbc0e28310928b)))))) (q (q (q (q (q (w 0x5c40ba8302928f 0x252e11283489293 0x18e411288eb0691 0x224644885ac91d7) (w 0x1aa44a6c73f0e55 0x16b444587088d53 0x1d5e3ab87268e13 0xc060b881750601)) (q (w 0x942445c65f0e61 0xde401642518362 0x18ac4688344929f 0x1f9c0c1883892a3) (w 0x25560c188ea92a7 0x1ca44abc74d0d35 0x232e465872692b3 0x1ce4305495b8c56))) (q (q (w 0x257e14d831a92bb 0x181c31388fd0e75 0x258e0f7817692c3 0x259610587d1054d) (w 0x19224b3c7d10415 0x433889698e8a 0x6fc0e3896b82de 0x25be2ec87ca92db)) (q (w 0x1ce24b8c74d0e51 0x71410549738eae 0x1ca43a686fa92eb 0x214c16688108df7) (w 0x25be4b787cc8e53 0xd1a4bbc3990a91 0xca44bcc207110e 0x24bdc639044a)))) (q (q (q (w 0xaa2324c64b0c92 0x1ce412d86610d32 0x25f647e871c8c97 0x182a4bfc5d90b85) (w 0x1a2243ac2ab10ea 0x1a9e35389818e9a 0x260e16582cd0f2d 0xd3245dc8bb0621)) (q (w 0x7143ee49858496 0xb443c14987900a 0x262e13383129313 0x18aa32fc65f0d5d) (w 0x60c28346af8bb2 0x263e3528748931b 0x170a4c8c65b0d3d 0xb341a4495992b2))) (q (q (w 0x257628b895c9327 0x1ae24cac5170c15 0x1c861a487210cb6 0x1eea4cbc5d70c69) (w 0x21bc3054999859a 0x130626088fa9337 0x17ea47dc891040d 0x127c18e499d8866)) (q (w 0x268609784a8933f 0x1bfa4d1c7230e1d 0x99c18749919322 0x269e0e2854c934b) (w 0x1a6c4d4c74d0e15 0x26b62eb86329357 0xd324d7c42d0835 0x13a42a749b185ca))))) (q (q (q (q (w 0x26d62b086369367 0x1cae395873f0e19 0x1c2a4dbc65f0619 0x60c15349819302) (w 0x26ee21a86369373 0x182236bc7450dad 0x145428049bd8bae 0xe4e1c980a4937f)) (q (w 0x27063ec82250ef1 0x27024e1c1fb044e 0x18e44ca49c18ed2 0x27162b1862c932b) (w 0x205a4e3c42909b9 0x11bc1ae49c985a2 0x272e230845b06da 0x273623a836d08bd))) (q (q (w 0x10a44e7c42b09b9 0x153c1f1850693a3 0x195c32c870b0dfa 0x71410586890d16) (w 0x103c257465789d2 0x1bf639f86fc8e17 0x137239fc8910411 0xd72448c35d0976)) (q (w 0x12e426e49d38976 0x12ec25249d588de 0x276619787a093af 0xfb24edc43106b9) (w 0x17124eec0230056 0x116a445c6a31116 0xfc43b749df8172 0x150c2d649e19026)))) (q (q (q (w 0xd724f1c2050a06 0x279e23789e588ea 0xd724f4c37908c1 0x25cc30449eb890e) (w 0x1b9e4ab86e693db 0x13724abc1710609 0x25cc2e149ef93ce 0x16fa4f8c5d90c12)) (q (w 0x1c9e27486610e4e 0x17f24f9c42b06b9 0x27d630a861d053e 0x1d0a4fbc4b913a5) (w 0x11a430448f791ee 0x95a4fdc5d913f3 0x204212bc25902e2 0x170a12cc80f09d2))) (q (q (w 0x18e4133832f12b6 0x27f622984dc92b7 0x18524ffc8ed0e35 0x189c500c5150bae) (w 0x18e438d87490b5a 0x1a2c37f89e29407 0x198432c865b0e36 0xaac34c869d0d3e)) (q (w 0x60c31c82d10a2e 0x196e14d82fe8cb3 0x185430c81b70a75 0x1a764d1854c8d33) (w 0x265237fc4fd0b59 0x66a47bc18311ee 0xafc4f1c2bb0356 0x19843a4862c940b))))))) (q (q (q (q (q (q (w 0x44b486be8cc3 0xcc01786bf86aa 0x40408180c9018a 0x166c279496982a6) (w 0x9944b54a078b3e 0x281c2e8425d84ba 0x282e4c7830c9413 0xd441a781b10605)) (q (w 0x283e27385d0941b 0xef2508c27d057d 0xc82494c5991252 0xb941a74a1384fa) (w 0x1dc411287d2942b 0x18523e9c9c10b26 0xe341be4a178a6a 0x2866207845a86fb))) (q (q (w 0x173a073c47301cd 0x10342548473886a 0x287625e86349437 0x287e29a847b0c29) (w 0x288630a81b70c31 0x22327c64f02dd 0x12a2511c0eb01da 0x1752512c4af079e)) (q (w 0x5a42704a2784fa 0x18ec43b86089453 0x1d62515c5d910ef 0x18ec24a8a2d9222) (w 0x125c37382a8945f 0x1afa373c3ff04ce 0x116a1cdc39b0742 0x1841dd4a3188ee)))) (q (q (q (w 0xd12519c4a9094a 0x17ea51ac641066e 0xd1251bc29d0b96 0x162a477c64511de) (w 0x1984372458b87aa 0x158c2a44661892a 0xd5445f86d48dcb 0x120c1ae43f787ee)) (q (w 0x12044f544838912 0x1c3c39186ea8dab 0x1c3e1cf854f092a 0x10a391c29d0631) (w 0x10e05280a10036 0x1742052c22f0b59 0x148c05248bf84fa 0x27ae12d85d2814b))) (q (q (w 0x27aa32ec65d0dc1 0xb0415449eb8bae 0x28ee0ef8a129473 0x18ea51ec1a90335) (w 0x1d2c3a68a3f8eb2 0x18ec3af86e09483 0x290e52086268ebf 0xbae0c782eb0579)) (q (w 0x1d2e3a5874d0eb1 0xd4a363c6c706a9 0x237a3acc0a3036a 0x1bcc3704a4582ce) (w 0x18ec3a5862c8dc3 0x291e0b284e28e97 0xc4c524c65f0ec1 0x1af43514a4b8c76))))) (q (q (q (q (w 0x18ec15487610d47 0x293e06d82d1149b 0x116a3a5c32f0e95 0xc3a528c4590052) (w 0x6dc1a94a53865e 0x295e01b809e94ab 0x138252cc8e10c69 0x118c26e4a5b82a2)) (q (w 0x29441bf845894bb 0x2986231845894bf 0x1372531c4770d31 0x9c0cd4a6588ee) (w 0x29a615c82bb14cf 0x299a3aec75d0c75 0x299e15c82bb02e6 0xd74535c3d509b9))) (q (q (w 0x29be441860a94db 0x223431d4a7185a2 0x29ce28b8500911b 0xaea53ac2e50571) (w 0x1b0c1aa4a77817a 0x29e64be86268d87 0x18c253dc5290c29 0xd7c22e4a7d8bd2)) (q (w 0x275e1d689d694ff 0xaea540c1af0a75 0x175c3154a8381ca 0x2a1e2d38500950b) (w 0x173a362c6c506a9 0xa742ff4a8989ce 0x19fa545c5cf0baa 0x297a33fc35511ba)))) (q (q (q (w 0x1bcc37648dd88ee 0x2a3609884ae8ddb 0x297a524ca490c75 0x29241874a8f88de) (w 0x17bc26386309493 0x2a4e12281769523 0x125a54ac46309c5 0x138a516c63b145a)) (q (w 0x18c254bc4e10862 0xddc22c4a9991c2 0x2a7616583489537 0x2a7e15d80270571) (w 0x22ba550c2e90c31 0xcf44e048af835a 0x21c632188709383 0xbaa3e9c33d0fa5))) (q (q (w 0x190c45642eb81ca 0x21ee321887a915b 0x2192551c4c909b9 0x194400048658c82) (w 0x194e32980008ca3 0x62000c64d0001 0x19c40b740198cc6 0x198e339816e8c9b)) (q (w 0x5ba338c67502dd 0x19e40b746738cee 0xa6634b829882df 0x18ea1aac6c106a9) (w 0x1d3414c463b8ec2 0x19a637986688533 0x19ba335c6bd0cd5 0x1af400c466f8d7a)))))) (q (q (q (q (q (w 0x19d63a286f48033 0x19f233bc7450d91 0x1d1434046798e8a 0x198e3a386628cfb) (w 0x21aac74706a9 0x1cdc33840018e6e 0x1a0639b86c28ce3 0x1942339c7190ce5)) (q (w 0x1bc436246518de2 0x194e35886528d2f 0x229a358c42d146d 0x135437346bd8c82) (w 0x119c23286968d83 0x1b161e784dc8d87 0x22da364c11d14a5 0x13cc2e746e78562))) (q (q (w 0x1bce19f86068de3 0x138237ac4cd09c1 0xc9c1a247198962 0x1d164888a3e8e6f) (w 0x2a623a3c39f145d 0x30c2e8474d8afa 0x147c43e47618832 0x17c0f048a78a3a)) (q (w 0x1405e8a04945f 0x294e060831a946f 0x5da54cc8730d65 0x1b642244aa58496) (w 0x91455246d98c12 0x11ce2158472954f 0x2aa62e8842d0ba9 0x47431688db0931)))) (q (q (q (w 0x29ea555c32f0966 0xfe45444aad8bd6 0x2abe05e84189513 0x1382558c6530ded) (w 0x2ad62668ab382be 0xd224bec97d0c51 0x21ac3054ab79532 0x174a55dc3491573)) (q (w 0x96c5074abd87f2 0x2afe0d482b8941f 0x2992560c27d0635 0xdec2304ac38976) (w 0x2b1e47e862a958b 0xd12564ca410c55 0x236c24b4acb8d76 0x1b6606d86d891b7))) (q (q (w 0x2b3621a84310d31 0x19862b1839f0cc1 0x2b3e17982f902ed 0x18aa568ca990689) (w 0x1b441f348db91b6 0x1b242dd849695a7 0x34c22f4ad58c56 0x1b6616886d895af)) (q (w 0x16fa382c6970e09 0x268c36f4ad992e2 0xd9427484470a92 0x1b9236fc3ff073e) (w 0x17642748871128a 0x2b6e05c8008928b 0x21f256ec45b14a2 0x28d22b6c56f0ada))))) (q (q (q (q (w 0x18d22b7c6190582 0x175c30c4adf8be6 0x47456a4ae18582 0x30c51b4ad58966) (w 0x45412d831a946f 0x2b964a686e895c7 0xf9a573c02508c1 0xe7c24a4ae980ee)) (q (w 0x2bb632a871695d7 0x189a574c35f15d1 0x158c3134aef91fa 0x116405e841c95e3) (w 0xefc34b4af388be 0x2bde127835095eb 0xeea57cc5f10ba1 0x6a40bb4afb87a2))) (q (q (w 0x2bfe124817695fb 0x2b12580c24f06a5 0xd7c22f4b0381da 0xf341e18548960b) (w 0xf3632a87068787 0x2a2a583c37108b1 0x17645784b0988e6 0x4c41da84aa95e3)) (q (w 0x4c41da84ac9617 0x17fc4548a66895b 0x2c361bd845e94cf 0xaa2587c37306b9) (w 0x4a418e4b1184b6 0xd2258ac1df1627 0x38c0044b178d66 0x12ac060841a9633)))) (q (q (q (w 0x12ec1d689d71637 0x5842704b1d86b6 0x8bc16d86bc963f 0x2c8e19487549643) (w 0x111a592c3f91515 0x30c5294b2786ca 0xc6c0f78a2e9653 0xb6c11783429657)) (q (w 0x18ac2f185e10ada 0x11d42714b2d8c5a 0xd641b88af2965f 0x2cce1fc85c29663) (w 0x12aa59ac57d0c6d 0x106c00380c10776 0x9f415c4b379466 0x44c05880d09673))) (q (q (w 0x1a0c0e640b18222 0xdcc22f40d18ce2 0x736174834c8223 0xafc15e829b0511) (w 0x11ec238835c8d07 0x2c360768b0c88e3 0x1216246848506b9 0x27d2246c43513e9)) (q (w 0x186259dc3590a5e 0x2c6c2524b3d8bfa 0x2cfe17d861c9637 0xd1a5a0c3290689) (w 0xacc0cc4b438652 0x117c28980270356 0x17d417186168333 0x2d162bc86368567)))))))) (q (q (q (q (q (q (q (w 0xa1a5a3c5f50c69 0x2d2618c831d017e 0x72a5a5c59709e9 0x16fa0e5c64d0cfa) (w 0xafa5a6c75b129a 0xb8c30c4b4f84f6 0x2d4e176861c96a3 0x17d40bb4b558a5a)) (q (w 0x2d6625884dc96af 0x17f25adc3cf14c9 0x2c9a5aec53b02e6 0x1d7e3af8b2787fe) (w 0xc625a8c5ed16a1 0x17525afc27d03ae 0x91c2db4b61882a 0x12925b2c58116c7))) (q (q (w 0x29f25b3c3d507a2 0x2d9c2384b698986 0x9e42e94b6b881e 0x2dac5b44b6d8bda) (w 0x1c404d4b6988e2 0x2dae2bf86328137 0x29f61ae857d14f9 0x29a23b0c7610b9d)) (q (w 0x19d43264b6f84fa 0xcbc56a4b7189de 0x22242148b1a95ab 0x2dd60d9853a96e7) (w 0x1a625bbc3a91635 0x225bcc3590be6 0x66a5bdc089010a 0x18ca5bec5310a52)))) (q (q (q (w 0x2b7c1ae4b7f8af2 0x2e061ad8b7695bf 0x2e0e2ef825f0b81 0xd745c2c5770c6d) (w 0xd641b68af2970f 0x49e09384a89713 0x19521aac3550d95 0x140a365c22b045e)) (q (w 0x228a0bfc51f02fe 0x8642d648a3851a 0x2e2e30b834d0a2a 0x276a5c6c2e9069d) (w 0x3ac22d4b8f879e 0x17ac2e74b918826 0x2e5614083209727 0x17124f9c3cf13e5))) (q (q (w 0xb044de4b9784b6 0x7260e4854e937b 0x5da5ccc4290839 0xd6c2c44b9b8afe) (w 0x2e7e1ff8448973b 0x23ba5d0c3ff088d 0x104c22c48ef8bb2 0x228418d4ba386da)) (q (w 0x2576439895c974b 0x2c6a356c6ad0621 0x2e9e36a84770976 0xae25c3c8e1170d) (w 0x17d430c4ba984b6 0x138424388e09757 0x18bc30a4bad89c6 0x2ec62f88634975f))))) (q (q (q (q (w 0x1b6a5d9c5f10c65 0x197c1884ad995b2 0x2ede35182aa976b 0x1872360c0db0d81) (w 0x7d43194bb985f2 0x2ef610c834c9777 0x185c5dfc4330bf9 0x2f0e19d887c9783)) (q (w 0x2f162f185e10ad9 0x157a5e3c11d092d 0xde422f4bc98b92 0x193433e81ce9797) (w 0x2f3e0ed831c979b 0x1daa5e8c47908bd 0x1fc25e9c7e507e2 0x7741904bd585ba))) (q (q (w 0x2f6602f800897af 0x18b25edc3370fe5 0xcc41a24bdd865e 0x87c3264bdf85aa) (w 0x22ec5a14be18436 0x13241ae48bb8652 0x2f9626e8be3899a 0xd125f3c3cb0ae5)) (q (w 0x5ba169c32305a6 0x18da5f4c21b043e 0x2f6c3ce4beb898e 0xc725edc4cd0996) (w 0x10a42e74bed825a 0xec45b94bef8866 0x274e21889d297e3 0x2fce25580c10949)))) (q (q (q (w 0xc62557c429155d 0xbdc1a94bf584f2 0xbc41a74bf78492 0x2fee140831a97f3) (w 0x2aea5fecab50905 0x141255dc2270a2e 0x18da43cc60b10f2 0x17b42e84bff83ea)) (q (w 0x9422f4c0184f2 0x2a2654486e49807 0x301618e80bf0631 0x1ed2603c11d128d) (w 0x164c3e34c098b42 0x30362ce87c29817 0x1e6a607c5990f89 0x263c4e24c11865e))) (q (q (w 0xfb2609c32f128e 0x1e6a60ac3790112 0x17543e44c17866e 0x123624686149833) (w 0x2d764fa8b5d0d31 0x186a37dc6fb0b7d 0xa741434c1b8bae 0x19c633886cc983b)) (q (w 0x264615589910a0d 0x25ce43889730b7d 0x16b428181fd0a95 0x18e44a0887f1346) (w 0x30863478206983f 0xd22611cc1f0ea1 0x2e6422f48f191e2 0x173c14e82829733)))))) (q (q (q (q (q (w 0xe341bf4c258baa 0x30a6230845b184f 0x103c2ea4c2b8822 0x173c14e85d4985b) (w 0x79c4b54c2f881e 0x30bc14185d49863 0xb2c4784c33881e 0xc9c0ab834691e3)) (q (w 0x27a4214845e986b 0x1a9c1864c3786f2 0x26042a646a7840e 0xd7261cc2071303) (w 0xa2415d4c3b86e2 0x1a0c0cd81730356 0x6140be896a987b 0x310627485be987f))) (q (q (w 0x16b2621c2670b85 0x186428a85d712fa 0x19f4326497d8c3a 0xd561aa836a8cfb) (w 0x812622c9710b85 0x99c1534c478d1e 0x2a761138a9c9893 0xd32625c8870409)) (q (w 0xe3c22f4c4d848a 0x7dc0324c4f8722 0x2b843154c5183e2 0x116c0128c2695c3) (w 0xf542af4c2788c2 0x1a0a629c3ad0956 0x2c1262acc3d0046 0x7144bd4b0588c6)))) (q (q (q (w 0x315e1128b4292f7 0x1f64427897b10b5 0x12aa4bdc8010ef2 0x3166546841b0856) (w 0x162262dc46910e1 0xd343198c5d83ea 0xc340bc8ba898bf 0x2ea6347865f040a)) (q (w 0xaaa630c42b0835 0x160c31b4c6391da 0x319e274883a98cb 0x18a2634c1f902ed) (w 0xe341c04c6b8ac6 0xd24435899498db 0x21ae31c82dd08d2 0x1a6033806912d5))) (q (q (w 0x46608c80c5027d 0x22fa637c4e90b81 0x15dc3194c718bd2 0x15544cf863498e7) (w 0x1d8430b88b70c66 0x31cc1ae84710722 0x17a42e885cf0186 0x2dfc0bb499f97de)) (q (w 0x267c30c8a210536 0x1db24cfc5e90ba2 0x89c47d4c7587e2 0x1f43b348fb8c8e) (w 0x1d8263cc7bd18ef 0x11dc09c4c7b88ee 0x31fe11387ba98fb 0x1d84640c4bb0955))))) (q (q (q (q (w 0x2fbc1c8835d08ee 0x3216346820a9907 0xa0c18a855d1905 0x30c1c8853b02e6) (w 0x23d2641c5d10b9e 0x314c63d48f58306 0x314e5f7839106ba 0x2a72643cbef18f5)) (q (w 0x60c4784a9d8c8e 0x1e0c06d8647044e 0x1edc3df87bb0f86 0x1ed424588f18f8e) (w 0x166c2e78c87081e 0x322e24f84e09913 0x6cc309834d1911 0x321a644c3910a76))) (q (q (w 0x314c64481511916 0x3202629c5cf1906 0xbe44784c81875a 0x5442af857b02ee) (w 0xeb464084e1062a 0x166c3da86d513a6 0x22dc14d84870916 0x17440618c530c2e)) (q (w 0x1ed2478c5cf081e 0x23c463d49b99372 0x23c62c7859717de 0x216a629c5ad0f8d) (w 0x51c2694c7b8c8e 0xc74641c4dd09c6 0xd641ab899f116e 0x163c2cb8699081e)))) (q (q (q (w 0xa6c0bb88b703ae 0x173c0618a210c32 0x1e6a643c8f10ba2 0x32263e687bb146a) (w 0x1d8418e849f09b9 0x165c34c8359190e 0xa6c0bb81d70b1e 0x23c430c8a21116e)) (q (w 0x23c62e885cf0186 0xca44dbc9b70c75 0x1a163288684990f 0x1072645c3f10f79) (w 0x17ea646c49f0856 0x18dc647c633086a 0x324e1f887669923 0xafa64ac1d102ed))) (q (q (w 0x22a264bc19301ca 0x202a64cc5d11552 0x2d1264dc80f06ca 0x1062647c579191e) (w 0x26ec2fd4c9d8856 0x327e45c81f11377 0x7841ea85950b11 0x328645c86350c66)) (q (w 0x85a651c29b0631 0x17e2652c1b10356 0xe7c55545f99376 0x299448f84d29377) (w 0x32a6627853c994f 0x13b2655c59f1851 0x248a276c6550dee 0x279c27146f788ea))))))) (q (q (q (q (q (q (w 0xeea657c6f5195b 0x1baa1ddc4af144a 0x2b4e24a835f15a6 0xd72658c193057d) (w 0x183c2db440b8816 0x257c143831a9967 0x1dfc2ec877a996b 0x32e62d88632996f)) (q (w 0x32ee2c7859109e5 0x1e2a65ec5e90c65 0xf542c44cbf87e2 0x18d431981dd1983) (w 0x331614f8ca31987 0x2af2663cca3069d 0xfc44274abd8bae 0xfc43d64cc98eee))) (q (q (w 0xd6426947658eca 0x33362708ccb86ae 0x1efa667c2f906a5 0x158c3e24cd188d2) (w 0x18cc660863499a7 0xd3a66ac29f1983 0x29440774cc5998a 0x21c10b4cd788b6)) (q (w 0x336e0f8817699b3 0x185c30c83911501 0xd64540861c99bb 0x10ce66e85fd0866) (w 0x16b266fc15109c5 0x338e1138ce18a2e 0x3396123824d02ed 0x138a673c5c909e9)))) (q (q (q (w 0x118409c4ce982d2 0x19de33b864c99d7 0x4ca676c52f0b6d 0x164429e4cef80c2) (w 0x17d4319453d8b6e 0x33ce29788e099e3 0x187431781b10b6d 0x14c44708487142e)) (q (w 0x33d617c834c942f 0x1ef459b86df0f81 0x118c2c885930f86 0x11c43df87c50f92) (w 0x2cd436a4cf78afa 0x33e650b84dd142e 0x185267dca1709b9 0x17d452c4cfd8bea))) (q (q (w 0x5dc67eccfd0a5e 0x1d3436a4cfb99f6 0x1d3667d852f0c1a 0x18cc67fc57d0da9) (w 0x285c0bb4d018bea 0x18c250bccfb1a02 0x158467b4cff99fe 0x164c63e858f0b6e)) (q (w 0x31f42d8863698fb 0x33ec67f85e90be6 0x1f023a6ca170e9a 0x24f43e14a17873e) (w 0x33de1cf849898fb 0xdfa37dc6fb0a01 0x33ee20e8af3000a 0x184c0db83910a7d))))) (q (q (q (q (w 0x33fe0e2854a8a7f 0x1eea36cc4690db1 0x12c431b4d0182ce 0x3416295835c9a07) (w 0xc6019803110f9 0x138a019c16709c1 0xba415c4d0782ce 0x164c2ce853a9a13)) (q (w 0x13a4440875c9a17 0x201423487869103 0x1e0c23487ca9a1b 0x3446174861c9a1f) (w 0xa22689c2e506a5 0x345614e85cb0186 0xae268bc3f90ba9 0x322c3e34d19853a))) (q (q (w 0x11641c7835c9a37 0x13744ea849f0976 0x3476075800893ab 0x347e22c838f14bd) (w 0xa22690c2330699 0x348e15e82b90176 0x1efa692c2110571 0x120c2714d2781d2)) (q (w 0x34ae17d892c9a53 0x34b622c838f0c39 0x138257fc24315fd 0x13346944d2f897e) (w 0x34ce06581129a63 0x2aba69ac47513a5 0x3046464aaf88a6 0x58e0b18bf6991b)))) (q (q (q (w 0x1aba5a1c6411685 0x18fc4e246af8c7a 0x2e7e26a8b9e938b 0x2c9a5fbc0ed1961) (w 0x18f45ef4b2789ae 0x323e0ba8c8e97bf 0x34b2658c64319c5 0x135c3af4ce388f6)) (q (w 0x304e31f8c128ebf 0x2212662c1751989 0x18f451548858c86 0x1c3e26b870e9457) (w 0x2e9a4a8c64112a1 0x18fc4be4ba78902 0x3cc00280f492fb 0x3d626a8ba081e7))) (q (q (w 0x32aa26ac47b1711 0x190c5784ba18b42 0x22ee32088ba95e3 0x1d1a62bc64118ad) (w 0x1904591474789ae 0x321e3208c869647 0x2aea36fc4d90dbd 0x11dc6534abb8c8e)) (q (w 0x32ae1938754994f 0xd32696c1f10b11 0x12841de4d379292 0x17fc2e84d3980c2) (w 0x845734d3b9552 0x34f60c9868295cf 0x34fe00180050265 0x201c6a0c33712a1)))))) (q (q (q (q (q (w 0x351627485029a87 0x5da6a3c2e10699 0x352e1728d4985c2 0x14126a6c6d51541) (w 0x140cd4d4f86ca 0xd944264d518512 0xdfc22f4d539052 0x355e01082bc9aab)) (q (w 0x33726accb270f7d 0x5a46494195832a 0x346e68d87669ab7 0x35763ba83f1103d) (w 0x209c6afc3f10ef9 0x358e0b487669ac3 0x21826b2cb8f09c1 0x1d826b3c84d0a2e))) (q (q (w 0x356c3de4d6988e6 0x35b62ed86c69ad7 0x16b2292c3cd0a49 0xcbc3574a7994f2) (w 0x212428b885c9adf 0x211428b88529ae3 0x35d617086929ae7 0x35de41985d9106d)) (q (w 0x116a6bcc39f0a9d 0xabc18c4d7b885a 0x35fe12281cc9afb 0xc6a6c0c0b90635) (w 0x5d449f8a2f945e 0x2e40cd82b69b07 0x12f431b4d85800a 0x18da6c4c5751b0f)))) (q (q (q (w 0x92c4d84d8b8aea 0x363e07482ba9b1b 0x3262693cd270f05 0x6442794d9184fa) (w 0x9f459c8d939a76 0x15fc2fc8b6a9b2b 0x365e28a85b68bf3 0xd3a6ccc4cd13cd)) (q (w 0x16342af4d9b82d2 0x15b26cec3b51902 0xcec0b743f587ea 0x35f66be82169b3f) (w 0x17f26d0c27302ed 0x176442b4da3885a 0x12cc4204da590b6 0x8341a64da78f62))) (q (q (w 0x79c0e54da9927e 0x36b636a84dc9b57 0x322c3b34daf8752 0x1fbc2ec87f09b63) (w 0x36d611c834c9b67 0x18409a4db785f2 0x29ca6dccc05063a 0x10d45ae4dbb89d2)) (q (w 0x335a6dfca651b7b 0x145c3034dc18b96 0x371606085d49b87 0x4fc06280c700d1) (w 0x103c2e740698282 0x37262078a509b8f 0x2a326e5c12d0955 0x2d2c2af4dcd876a))))) (q (q (q (q (w 0x36826e7c3991697 0x5da6e8c2430492 0x9c15d4dd385ca 0xaea6eac27d1672) (w 0x375e013818f1b42 0x226ecc0870011 0x376e01080b900b2 0x33526eec29f0ba1)) (q (w 0x12cc3cd4cd582ea 0x1ac464686349bbf 0x11841c689da9bc3 0x224c647438d88b6) (w 0x2fdc68e49db83ae 0x378e24f84189a3b 0x33046488b9d0bf5 0x12862508db8973b))) (q (q (w 0x355a63ecc7d0b81 0xdbc1f64d578046 0x11dc24580f086df 0x9f413985fc9bcb) (w 0x37a607487829bcf 0x37ae5ce81f51921 0x12ba6f6c2290ecd 0x3ac15d4def8732)) (q (w 0xaf40c88da09be3 0x29043574df38576 0x2af431546af8c7a 0x21cc3768749092e) (w 0x145c2814abd912e 0x2f046884df5927a 0x1ef26fcc5311bef 0x165c3e24dfb86ca)))) (q (q (q (w 0x185c5df861c9bfb 0x145c61186289bff 0x308e2b1863f0bb2 0x380617b816706a5) (w 0xb4423480db10e9 0x380e13382a890eb 0x381617182ed02ed 0x1b4e44b86d307cd)) (q (w 0x1f92703c1d11809 0x185a704c81f0306 0x22722dac6330b6a 0xd324c0c1c51302) (w 0x1cac2e045b58b6a 0x1cae13384e919fe 0x9144c28b570b69 0x17a430b45b5869a))) (q (q (w 0x382e274883896af 0x16d417c82f31735 0x33fc4d582a69737 0x26ae13384e90306) (w 0x149c1e284250e09 0x17142e08389034a 0x81428185070a9e 0x23a427481c51356)) (q (w 0x25c434f89a310fe 0x60c13382a70d36 0x1c1656785b48d37 0x9142da8cb30c65) (w 0x1faa2dacb9b0e0a 0x1e6a382c7e1038a 0x135c3de4b9b823a 0x8143e88c489967))))))))) (q (q (q (q (q (q (q (q (w 0x1f463e187c90306 0x18ea706c1c50f89 0x60c4254c47988e 0xe342544e0f8fe2) (w 0x1afa708c40f144a 0xe444314e138792 0xecc68f4e15871e 0x174c28580bb0012)) (q (w 0x10d42398dc910c6 0x1c2c70a835d171e 0x103c2548a251c22 0x386631f875c9c2f) (w 0x82410280491861 0x89c3908cb09863 0x140c2eb8a0e8e43 0x233c37e8607114a))) (q (q (w 0x9e457c4a0f90d2 0x387611383469c37 0xab270fcdd70579 0xf642c64e2184ca) (w 0xbd417180ee8b1b 0x310a711c0070006 0x1446344c4387fe 0x1da44094e2580b6)) (q (w 0x60c42249c39386 0x389e104889d0fd6 0x2162714c1b104a5 0x33fa715c6470c8a) (w 0xb3455b4e2d8ac6 0x38be11e8350956f 0x5da718c1d51125 0x174a17ec2f505fa)))) (q (q (q (w 0x2ec22d4e3384fa 0x281c2ad81e09c6b 0x38e612183509c6f 0x12624abc17512ad) (w 0x7d405046ad8d5a 0x220c3034e3b83ee 0x38f636587349107 0x106271fc049039d)) (q (w 0x8ec0bb4e41946e 0x38f42f2423b846a 0x38fc1044297852e 0x16e469145e5840a) (w 0x17642f184ec9c7b 0x14960d385249c7f 0x814103800f0315 0x62600981888317))) (q (q (w 0x22721c18d02ed 0x180c3144e45824a 0x19e40c54e478b5a 0x60c2814e498c9a) (w 0x39364d1854a9c97 0x1862727c5290c2d 0x393470c4e518916 0x2ed431d4e538ac6)) (q (w 0x395624584e4976b 0x395e09c83b111a5 0x10625fecbfd09c5 0x126272cc5d51552) (w 0x236a72dc62d0a8a 0x2c7a46dc3f90bae 0x12ec5bb4e5d897e 0xfc440d4b7786b6))))) (q (q (q (q (w 0x17b417986189cbf 0x340e2b08d029cc3 0x1372441c5171105 0x5742704e638906) (w 0x10942f34e65899e 0x19e633c864c8bcf 0x1396245815d09c9 0x234a599c5d71665)) (q (w 0x17a431a4e67897a 0x39ae1338a489cd3 0x18d2178c2f11259 0x2c8a736c34d053e) (w 0xe242934e6f844e 0x16b2738c5030a0e 0x12ec36a4e738ac6 0x39de27184e11ceb))) (q (q (w 0x12ec2414e7982d2 0x39f6179834e9cf7 0x7144db4e7f82ee 0x28e60698a38936f) (w 0x1334740c6d509c5 0x179c2e24e8389c2 0x1cd427585e78b82 0x13ae32686550cea)) (q (w 0x812278c4f1133d 0x30c1414e85837a 0xd4417b8a929d0f 0x3a260b3834f05e2) (w 0x144a745c1691759 0xc32746c59709ee 0x2ac4514e8f838a 0x394a451c311061a)))) (q (q (q (w 0xa742194e5389d2 0xa7c3194e9199ba 0x3a5627485c49d27 0xc261848be70a95) (w 0x2dd25f3c0e10011 0x2dd633d8b570722 0x17d429d83910c31 0x17d46604e978566)) (q (w 0x2be274dc1751d33 0x2bb42b94e9d84ea 0x3a7e113875495db 0x195413587350bcd) (w 0x3a640bb4ea1987e 0x28fc4d4854e9d33 0x1c1c7384ea389d2 0x12fc5594ea58caa))) (q (q (w 0x3aa625f84dc9d4f 0x2712500ca010c51 0x1bcc6704b5996b2 0x269a379c6450a2e) (w 0x267426e49a7873e 0x36b2756ca1d1d57 0x1b5426f4eaf96ee 0x3ace26786369d63)) (q (w 0x5da75ac16509c1 0x17643d94eb79c72 0xffc4bf47af8f5e 0x264e11289929d73) (w 0x1f22589c1db1625 0x1a541384ebb8ba6 0x1540a742718d2e 0xd944c64ebd863a)))))) (q (q (q (q (q (w 0x2b1e2eb8ac69d7f 0x3b062e585cd11e1 0xc72761c5350c39 0x379a762c34d03de) (w 0x1acc4a54ec7886a 0x2f543c2494b90e6 0x27243c447859306 0x36c3c147899306)) (q (w 0x17d417a86189307 0x2f562f487609393 0x3b262f48a2102ed 0x3012483c9070011) (w 0x3b2e143800703c2 0xc62766c3651101 0x1f44bc4a2f945e 0x156457d4979844a))) (q (q (w 0x3684517455980c6 0x202403e876e95f7 0x1f0c76687c48edf 0xcdc42d4ecd8f92) (w 0x16409a4ecf8f5a 0xc7460281349da3 0x1f2c1668ad09da7 0x17a43e44ad18f6e)) (q (w 0x3b5e12d8a489dab 0x3b6640e811d0f45 0xd240bc82c10579 0x14a430e4edb8412) (w 0x3b7e6ea80089dbb 0x4d2770cda114d1 0x3b3a771c003000a 0xc6a772c345112a)))) (q (q (q (w 0xa740bb4ee79b42 0x1ec419b88609dd3 0xc002813a9dd7 0x1ce03981488277) (w 0x23020a4c98710a5 0x89c55b49878a62 0x259c1564eed8c8a 0x3a7e3238e9e92cf)) (q (w 0x48a777cde70c31 0x2f9a091c0010cda 0x60c3e1466d81ca 0x17b430c4be7854e) (w 0x353a17ac2f51de3 0x26fc30e4d4f8306 0x20842b18822937f 0x3bd626286369de7))) (q (q (w 0x173c2e880c3116d 0x47c09086509def 0x48603b83ec823f 0xc4a77cc5ed0c2d) (w 0x3512354c5c50d52 0x2a945ce4efb8306 0x99c4b785c0954b 0x3bfe55383509dfb)) (q (w 0x1f1a780c1751981 0x171c22e4ded9bda 0x3c0e44f87c488bb 0x3c1640081c5109d) (w 0x5da5fccbf902ed 0x5d412a4f078486 0xfc43bf4f0982e6 0x90c1248d489e17))))) (q (q (q (q (w 0x1f1a786c351069e 0xb944664f0f9ab6 0x20a4779862c9e23 0x19ec1c88d0a9e27) (w 0x2e45604f1596ae 0x9f46ea82bb01e2 0x17e60ba85f89e2f 0x30a278cc0211421)) (q (w 0x3c6e15e84610056 0x14ea5f7cbef1515 0xba4550861708f6 0x5cc6c98a749e3b) (w 0x3c7e28884f29b27 0xaec50882e91b22 0x163c78e4f2184fa 0xe642534f1d8b2e))) (q (q (w 0x216c5158856894f 0x201c0e288549e47 0x52472988589e4b 0x218442e884b10a6) (w 0x1a0c0158c3c9ca7 0x35fc7704f27946e 0x9cc6c14f2985d2 0x3c8e79188589b07)) (q (w 0x14ec1ac83911679 0xba453482731bee 0xb940b98df8967b 0xdde1bb845e9bf3) (w 0x15fc795c2450b6d 0x3cbe2eb8b6a9e5b 0x3cc60a3849f1dc5 0x173a5ddcbbb1981)))) (q (q (q (w 0x3cce2f4867b155e 0x29a479ac1a90699 0x10b45194f378572 0x18d431b85fb0b06) (w 0xa2614e82889e73 0x17ea78eca691e3a 0x18d26bdc99d1af6 0xb9476f4f3b933a)) (q (w 0x3a745138177146e 0x17c2d18b5f0ab6 0x3b7e449827d0636 0x18dc1a88f310011) (w 0x35ec1c686349e63 0xaf40d48da09af7 0x5da79ec34d0576 0x227a79fca6904ea))) (q (q (w 0x3d060fd8ded18f2 0x3cfa7a1c59d0f79 0x3cfe0fd8c4d130a 0x3cc27a2cdf91e51) (w 0xc6c0f781f10182 0x9f47188893144e 0x3cc60fa82549c63 0x7327a3c5291a21)) (q (w 0x10cc6914f499e12 0x3d2e015819a8867 0x35465348d511a45 0x215c4278da518dd) (w 0x21142ec8c6a9e9b 0x31ae423884d1092 0x3b827a7c5631485 0xecc0044ee1989a))))))) (q (q (q (q (q (q (w 0x3d4e7a48df69ea3 0x1e8a2c3ce3b0b0d 0x38ee3d387ab134e 0x3d5615f85111931) (w 0x3d5e3be807d104d 0x163269cc3cf1a71 0x7ec4e141f783ee 0x270e2da85f88b1b)) (q (w 0x24b27acc0bb1b01 0x9cc18d4f5b85ee 0x225632388949ebb 0x37e2670c64319c1) (w 0x131c31a4df98b6a 0x361605f8d849ebf 0x1c820adc15b17f9 0xba46fb47218c8e))) (q (q (w 0x1286250831c97fb 0x308a6cac1731b29 0x135c3694c2389d2 0x136626c8ecc8da7) (w 0x2cb2034c15300d1 0x135c67b4b2d8c8e 0x33de2f78f5e89af 0x36a24c9c6451325)) (q (w 0x191455b4da985c2 0x21647a68846956f 0x2b9c0128b989bef 0x32440fa8aa495cf) (w 0x338441e4b999b06 0x3d367848d469d9b 0x344a7afc1ef03c1 0xb841a74d138492)))) (q (q (q (w 0x178416f83f49ec3 0x181430585ad0bc6 0x140410c8d9685bf 0xfd603e8365113a) (w 0x18a425b84b51785 0x1e6c2b18af105ae 0x14843e287830f9a 0x21dc30281a70f8e)) (q (w 0x21cc39c874912de 0x22142cb87c29787 0x1f245e1896f0f8e 0x11a43c14bc38f96) (w 0x1f2c5e187bf1b2f 0x1ef40bc84d89787 0x170412d85930572 0x1d6c4a687c3127a))) (q (q (w 0x163c43b82c10b22 0x365c3e48bc312de 0x5840b387cb0f7e 0x338460687bc89b3) (w 0x1f1c6f6856307e2 0x37ec3e14bc38ece 0x16446fdc5931b2f 0x16646cb4bc39786)) (q (w 0x2f0e5e187c50b2e 0xaec2e984b91151 0x4543e0825b0952 0x251c603832f061a) (w 0x1f1479087b9038a 0x145c16f48a98f9a 0x163c3e187c71bda 0x34c1fc88a90b2e))))) (q (q (q (q (w 0x1ce45e1844d088e 0x21cc370865f0e36 0x1d9c3e688970c76 0x1e6c3e5878308d2) (w 0x11a43cc48a98f7e 0x58445484d89787 0xd32454c16702d2 0x26f65cc8a1d137a)) (q (w 0x71452585bd0a9d 0x4541cc89bd0f72 0xfe425e84a9094a 0x7ec5cf84490f82) (w 0x1b8443987390f96 0x1f143ae89a3112e 0x28743e049bd8f92 0x17142e083ff0bae))) (q (q (w 0x152c0dd831904b6 0x301e6b587c69733 0x1f0c2c88f218b3a 0x32442b08b99127a) (w 0x1f143e481fb1b06 0x164c1fa87bc9ec7 0x35b21fac7671bda 0xffc07a8b4d06c6)) (q (w 0x1e432986cf074e 0xf141fa820700fa 0x24f47518cff0ac2 0x1efc3c184690ece) (w 0x18ec34788970dc2 0x1f243ae89a310fe 0x3d0203cc7c5038a 0x1f0c6b6c5910b3a)))) (q (q (q (w 0x5a47b187b900f2 0x1d744d1863b0d1e 0x35c3e2875b129a 0x1f2c23489bd01b2) (w 0x1efc0b387831152 0x35e2cc87bc80f3 0x1e42c787c707e2 0x308203cc1690ece)) (q (w 0x37b42ce874318f2 0xb0465d84f313f2 0x7842eb89031c62 0xc6c0dd805f1942) (w 0x3660fd827d1126 0x2a4431884bd0ec1 0x338444285610bae 0x5da318cded0f8e))) (q (q (w 0xb0417288771e5e 0x1f0c74e86311e7e 0x21cc38d846909e6 0x5a40b3878300f2) (w 0x35b445487bf0f96 0x1f1406c863b0d1e 0x1e0c0b487cb0f7e 0x1e6454807902ce)) (q (w 0x163c06cc599180d 0x26c203cc0790c63 0xc7466d81f1154a 0x12f475648a99922) (w 0x3c7c15f49b19b06 0x12f409a80b91c62 0x17c0f081f10c6e 0x26f613e88930636)))))) (q (q (q (q (q (w 0x12a4252827f19dd 0x32fc3ca4a918baa 0x158c6074aa58ec6 0x37b41f885ad0f7a) (w 0x1f1c6b6c7cd0ece 0x3d4c28a875d1282 0x5a417481fb1e8a 0x15841fa4ead80f2)) (q (w 0x24f40e28cff1752 0x3d2421943f58f8a 0xcbc1fa858f0867 0x1e6c474887f1346) (w 0x18ec3e687b90f86 0xba40fd8ead0eba 0xfd603c816902c2 0x37b43e385151ce5))) (q (q (w 0x1f3417481fb1ea6 0x1d744a087c50b22 0xfd403c81690b2e 0x15846c343f58f7e) (w 0x25341ff8b990f82 0x1d743ad8b4d1346 0x1f1449e8bbb0bae 0x16646b54b998f92)) (q (w 0x1f1c1a68b991ce7 0x8242cc8c789733 0x1d740e288e90f8a 0x348c3dc8179188e) (w 0x1efc3e18ded1732 0x2e660fd81691e9a 0x12f45bb8c5d0c6d 0x16d41748b989d5b)))) (q (q (q (w 0x3c825ccc3f500f2 0xfd403c8b990b6a 0x2e661748f1687eb 0x37b44c2c98514d1) (w 0xcbc1868ba904b6 0x1e6c3e287b9038a 0x7ec31d865f0f9a 0x5a40b0863105d2)) (q (w 0x1e449783f51732 0x2ea42c88dec8c63 0x1f143dc81c5065e 0x165c31d87cd0f36) (w 0x5a40b082e90c62 0x1e449783f51732 0x19ec26d8e688c63 0x1e417483f50c62))) (q (q (w 0xfd672f877280f3 0x18c62b1888d19c1 0x1dce4958f6102ed 0x96c18b488d9e22) (w 0x2a5c2474b99822a 0x16641dc4a9789c6 0x28ac6b34e5f9696 0x377c3574f1194de)) (q (w 0x28aa6efc7c10f92 0x28a278bc7cd152a 0xb0478b4f1f8962 0x1f2403c87cb069e) (w 0x3ad425d8d289e2f 0x5cc0d98bfc9e5f 0x1e45c68f1697fb 0x2e7c1b288389e2f))))) (q (q (q (q (w 0x1e41a74f3f889a 0x336c6d083189e8b 0x3d266488deb0af2 0x17ec0bb8c8f1775) (w 0xb941a884e1098e 0x1e478b8f611e8a 0x2e3403c8f611dfe 0x1e450a4f1780f2)) (q (w 0x224c0f78d4a942b 0x62c1e0867e9a97 0x62e2b181c50a9a 0x148c29083f310f9) (w 0xb7c1f9c5e30bc2 0x2004686876d13f2 0x1fe43c38805100e 0xb7e43987390e36))) (q (q (w 0x145c29085e10315 0x29bc43b8d670a46 0x1d744748a3f1352 0x38b26b3ca950cff) (w 0x218442585630dfe 0x1c6c0e28c471ace 0x1bfe51f89a910e6 0x1e4c422846912b9)) (q (w 0x338237fc6ff10a6 0x20d4416882f0ac6 0x21cc38d86ff106e 0x22b445584ec8dff) (w 0x1f34276c5631c5a 0x26a443987490e36 0x3d5a455c4f9147e 0x23a444e88ab0b3a)))) (q (q (q (w 0xfcc53748ab8eba 0x1ddc3c9846913f2 0x22ac4298855105e 0x21cc39c82a30dfe) (w 0x357216fc2df0f8e 0x1d8a1f9ca6f0a2e 0x11a41fa46ff997e 0xfce6b086ff07e6)) (q (w 0x178c2f083ef10f9 0x11a453788770a3e 0x1e543bc88471046 0xfcc42c885b1062) (w 0x165c2cc8a970706 0x35240f1824305be 0xb9c6a582190b72 0x1e41a8834f0582))) (q (q (w 0x28543b98f17142a 0x47460942df80f2 0x138c1c9804287df 0x5bc25b86968087) (w 0x11a43c9439397ba 0x21dc3e543f3905e 0x175c16084e308c6 0xb7c1a783511776)) (q (w 0x47441c43f580f2 0x316c3c546ff8f52 0x1d8e4118827103e 0x2a923b9cd5f10b1) (w 0x1d8e3b1877313f2 0x20d44188dc31059 0x175c43987390ec6 0x3c1c0fd825516fe)))))))) (q (q (q (q (q (q (q (w 0xd3c1a882c105ce 0x165c2cc80791ec2 0x3bfc50a82df07ea 0x1ed203cc0791ec2) (w 0x1cf443842df8b3e 0x9ec00443f599c2 0x1d8e27489728e7b 0x76c09a80b9056d)) (q (w 0x1dce18c831b041a 0x20d65378f111ae1 0x22ae41684690f21 0x22b63e685d90f91) (w 0x25ce426832f18d5 0x1ed24fccbc3106d 0xcbc3c04a158b36 0x1fe254bcd0d08d2))) (q (q (w 0x1e9654b87a5065e 0x1e43fcc5950f69 0x2a9603c87b4952f 0x1e43da8d75069d) (w 0x20d47914bc389b2 0x13645e18350906b 0x34ec6d48b3889b3 0x1ed45038d911787)) (q (w 0x1a4c3da4c5b84fa 0x1a4c13a8d24997f 0x1e426c87b50696 0x118c3d28b589a1b) (w 0x1f2c4ae83f313f2 0x21cc3a487c30f8e 0xd3416082e702c2 0x1e462d87b50b36)))) (q (q (q (w 0x1ed42cf84d91a1a 0x8641a843f380f2 0x168441344d9916a 0x27e654a895c8f4b) (w 0x316e1a78d7506a1 0xfce1f980790f6a 0x36442ca8d9314d1 0x34362c784f304fa)) (q (w 0x35b21f9ca9707e5 0x18c43e24a978e36 0x1f2c3e387c30f9a 0x20d2692c2190c63) (w 0xa546d54d4b952a 0x18a4303819f009e 0x21a428185490a96 0x1c7c37c894311fa))) (q (q (w 0x17642d6871b0e3a 0x1f5c28b856309d2 0x1f743ef87d50fb6 0x5a46f6471d8fb2) (w 0x145c54b46318c62 0x1f1c3e187cb10e6 0xd3c54bc1690e3f 0x1f0c28b8d6c9abb)) (q (w 0x1c7a6b3c7c70f96 0x1c7e6ae834b1e1a 0x1ed438f8a9706a1 0x13cc6c18d3a8e3f) (w 0x9cc7214d5d84fa 0x364e69082bb057a 0x37d63e38df50f85 0x9cc783c2b902f2))))) (q (q (q (q (w 0xd343ad86fd0d26 0x242788c71f0f96 0xc6402c82b11806 0x5a40e885a1063a) (w 0xfcc34983511afa 0x5dc0e8883508c6 0x3c4416082e105ca 0xd7c56b40918e3e)) (q (w 0x24604887ca95af 0x2446c8827d1785 0x24638f859b09e6 0x34941a986310f69) (w 0x348c0d48d508c63 0x1ff44b987a88353 0x1c7c6698ce08e3f 0x21cc3a4871b02c2))) (q (q (w 0x2f0e2ed835492e7 0x25c46fb89730f99 0x24410c825b147e 0xd3c3ad86fd1e0e) (w 0x1df41f887a492e7 0x18c411e897310b2 0xb046a54631869a 0x394a4b9c6310696)) (q (w 0x18c404889731aea 0x300e0b084e292e7 0x5845ac832f0f5d 0x1764428880309c6) (w 0x181c41a84630e92 0x217a3d7c8730e72 0x145c30387af12de 0xb0404888730e72)))) (q (q (q (w 0x300c38f47af8c62 0x1c7e23188730e92 0x1eb42b484b71485 0x11ac1308c03114e) (w 0x1e546fb88010c0e 0x215c42d8da5109e 0x5dc0f1871f0f5e 0x20d439c897108c6)) (q (w 0xb040488873147e 0x18c417282e705c2 0x109c2ef887c8ad3 0xcbc5ee86290786) (w 0x1ebe0b083508e3f 0x146c28c871f0f62 0x1d240f184e90ac6 0x1c7e70c89a310e6))) (q (q (w 0x1c7c28083df0f49 0x13a443f89a30a92 0x394c0bb8e190ac6 0x2164425880510a6) (w 0x25cc2b4885d10c2 0x24431882e105ca 0x158c5de8ce08ad3 0x21cc38d87cd0f8a)) (q (w 0x175c6e346318f86 0x12cc31488390e3f 0x1f1a3d2c32f17ba 0x5b40c546318c62) (w 0x19fc276846d08d6 0x21343fe88450f22 0x1c6c3a489a913f2 0x18ec4398a3f0d1e)))))) (q (q (q (q (q (w 0x24415186930f6a 0xb8416085690b72 0x18c41a5821905ce 0x178425a862682db) (w 0x13b604887b8896b 0x118c5ac81611821 0x25743a4846309c6 0x18c416084ed10e6)) (q (w 0x1ea2276c7cd0f8a 0x21cc3a487a50f5e 0x21343fe88450ac6 0x24427983f309da) (w 0x5b63e3816d0ad2 0x2f74314871f1b4d 0xd3a276c7b1065e 0x13f4623463182c2))) (q (q (w 0x16b43da81491c5a 0x5841a882190466 0x18c417082e502ee 0x25044d1874909da) (w 0x20141f98e1910e6 0x218442c88530ac6 0x13cc2b4816d1096 0x3c240d4416d8122)) (q (w 0x359a27ec34d09db 0x38644a0856982d2 0x1ed41a787c70c63 0x3c2a33fc16d0b36) (w 0x19fc3e6471f82d2 0x1e4625886ae8cff 0x1e9616089f90ff9 0x17842f18bc50725)))) (q (q (q (w 0x29bc43b85230a42 0x78c54a88730e92 0xe4e4fc87a902ee 0x103c4eb89e714bd) (w 0x18c41c987a48f5f 0x19fc17282e10582 0x2440b6859b0f6a 0x1c7c4fc40918f8e)) (q (w 0x24442d884d1052 0x5b433f82c10b32 0x3a457e82bc8123 0x2440b08cae82db) (w 0x5da048c7cb07e6 0x16746b543939d8a 0x1292318c7c70122 0x12cc1f7467f881e))) (q (q (w 0x1ee43e2879b0f82 0x1c7e6ef87cc87df 0x346a3d2c631069d 0x3adc04888038b3a) (w 0x1e9417282e10c62 0x1e6c197871e8123 0x1f1a318c7cd0f72 0x2c1c1ae47a587de)) (q (w 0xa3c098871e906b 0x1140ea8c3f062e 0x3ac1af80091102 0x78c22d845914a2) (w 0xb9443b817708c6 0xfe44c282c105c2 0x17042df825b015e 0x1f143e4896f127a))))) (q (q (q (q (w 0x1ed451f89710f86 0x58404883f30b1e 0x129a18bc091111a 0x153c253c11507f2) (w 0x13a40e28947169a 0x28fc4d4863b0cbe 0x1f14318832f0f22 0x17643dc87c30f36)) (q (w 0x1f340b087c90f6a 0x223418b80910b1e 0x35ba18bc7cb0122 0x164418b46318966) (w 0x2e6c5da43178122 0x1f143e0832f038a 0x1c7e3dc879b0f9a 0x1e462078b091521))) (q (q (w 0xfcc2c784f30e3e 0xc5c0488d0d0f6a 0x1644048888d02c2 0x24604885950122) (w 0xc641588de11af5 0x5c41a6858319b6 0x22a45ce8c911bd6 0x3b3442043179b06)) (q (w 0x36418b43f39072 0x374a38fc091154a 0xb947a4485d9a8e 0x1c7c1a88f61069e) (w 0x38c40f0471f8122 0x17c2cc84f312e7 0x9f44498edf0636 0x3b8238fc0910e3e)))) (q (q (q (w 0x36342fc817705c2 0xc6c02f8972930b 0x163c13e889309e6 0x1c7e048871f130a) (w 0x25ce6f5820f127d 0x2cdc4c2cb670c6d 0x5843b98ead097a 0x17dc15b80b9135e)) (q (w 0x2eec6d0831b1b52 0xd2c11982391bd6 0x3ce215bc0910e3e 0x16840b08135097a) (w 0x336c7038d7d00b2 0xb9464881771152 0x24415b834d1a8e 0x378461342b78e3e))) (q (q (w 0x336c18c8d7d0562 0x351c1728c911152 0x166c2d08973069a 0x22a67b08dea8ee7) (w 0x166c3b982b706a2 0x5da15bc0910e3e 0x2be410981d114ea 0x166c13e889309e6)) (q (w 0x24438f8595056e 0xd2c0b484ec856f 0xadc04888a909db 0x17ec26384dc8e3f) (w 0x2e244704773933a 0x1dcc50e863509b6 0x1e40488d470b46 0x1c7c1a8871f0f6a))))))) (q (q (q (q (q (q (w 0x13b442e834c8e3f 0x24415b871f191e 0x3d846e9834e89db 0x1c7c64784ed10bb) (w 0x27f425244ed8122 0xdb447086368e3f 0x118c67084590ac2 0x1f2c3e188851282)) (q (w 0x175c2d1875d0f8e 0x1e41a682191776 0x2a42442c7b50122 0x2afc53448a9897a) (w 0x25cc2e5888492e7 0x244276834d1776 0xac44e688e0910b 0x1f0a4fcc5d10c6a))) (q (q (w 0x220e3e387cb1106 0x220a454c40f1151 0xf6a441c5d70582 0x241f4858300de) (w 0x27a423089cb11c2 0x9fc2e58177139a 0x220c4fc406f8562 0x1e427985a3110a)) (q (w 0x36404884ed0f6a 0xfa637b84e281b3 0x24406c87b500f2 0x1e6c0a9876681b3) (w 0x133c27044ed8f06 0x18dc2b083f48def 0x343c3df48838bae 0x27f611c8352910b)))) (q (q (q (w 0x36c253acb9b0f81 0x316c06c81690b42 0xa6206cc7c701b2 0x98419582d7018e) (w 0x153c1e28aed0bba 0x87411081c519fe 0x1f143c18767127a 0x31e4781879b0f92)) (q (w 0x1ed42d286210b26 0x163c0b4816702c2 0x1ee43e187cb1352 0x87631d8a3f0d1e) (w 0x269c08e8d0309ad 0x1ef43dc879b0f82 0x28fc37689a90f8a 0x22a42c98161112e))) (q (q (w 0x163c2798161043a 0x1ed406c809100f2 0x165406c888d056e 0x288c230407981b2) (w 0x12a4252850f00c2 0x36620784bd1152 0x3ada10ecf2100f1 0x200c03c42219a26)) (q (w 0x164410e8f610442 0x6746d5407980f2 0x140c2a5804f051e 0x13a44a286290b82) (w 0x145c38e87d70ac6 0x1ce43ab89430df2 0x1f54438873b11fa 0x1f643ee87db0bb2))))) (q (q (q (q (w 0x8861af8a72843b 0x368415c820d0631 0xa6613f8df0841b 0x2aea15bc0eb1215) (w 0x6b40cd42d785ba 0xcae63f8204835b 0x28ec2798f5d1a75 0x278c508471d84fa)) (q (w 0x77c18e47d584fa 0x30c34147d78262 0x166440847db857e 0x9ec4f18b4e9217) (w 0xc740ea8ee693c7 0x2a4639e831a9477 0x1e0a552cc4b068d 0x225255fcabb05ba))) (q (q (w 0x6b404f4afd8d76 0x13fc1f341ad947a 0x9fc5b04b078416 0x2d3e1b288249613) (w 0x1d7c5acc5930f79 0xd642148d5496c3 0xffc74a4c27883a 0x11345a788489897)) (q (w 0x309c6144b4f973e 0x1ef43a387c4984f 0x9fc51b85d498b7 0x32be2c78810991f) (w 0x3436031800718b1 0xc72689cbcf1521 0x2152686ca911a1a 0x213442f8f251366)))) (q (q (q (w 0x29de0618a769367 0x22692ca371879 0x326c404471d8e3a 0x35562ca8a049a97) (w 0x37126b7c5951879 0x135c3de4d75817e 0x163c3e24d7b8f8a 0x36a62748d789b4f)) (q (w 0x345a6d5c261187d 0x11dc5864d1784b6 0x374e2ce81389b8b 0x12fc7574dc59b8a) (w 0x22ec0e28c0e9bbf 0x8946ef8e690f9a 0x1d9c0a88e5d0f76 0x1ed425f84e102be))) (q (q (w 0x303e08a87b91a7e 0x175415f84a313b9 0x377e6e2859909e6 0x303e09c85a1181d) (w 0x128c010802907d9 0x13cc13e8a271bbe 0x371460781390b32 0x23f45008c1e9bbf)) (q (w 0x158c1a386b50d72 0x28061138639066e 0x28026f5ce6709b9 0x1e6c3e287c7127a) (w 0x13a45004df18f86 0x2cf45fe834c9403 0x5446f887bb05d2 0x1b546f587cd09c6)))))) (q (q (q (q (q (w 0x1ed42c98ddf16ee 0x4b409c85a10b32 0x2992607cdc5181e 0x3b423b845b093e) (w 0x37164698c0f981e 0x4ec5088c8d14c9 0x11dc22d845f0056 0x303e6078dc501da)) (q (w 0xafc352825b1d1d 0x2a941a381790d66 0x1b52552c1c50c72 0x36bc2554dc58752) (w 0xa441e381429b5f 0x3a3c2a6826f074e 0x197c4a186950d9a 0x1d2432880010cde))) (q (q (w 0x271408b811b0ea6 0xcbc60981c50ac6 0x5443cd87b90f8e 0x12fc3e686d509c6) (w 0x36bc25884bd0976 0xf74248800b0b72 0x39e421940018272 0x3aa46f8411b85d2)) (q (w 0x5440a1c11b0f76 0x1b546f584e30f9a 0x164c3e2800116ee 0x1ed460782a30b32) (w 0x1c22000c1390b42 0x9be31c8e2d0ac6 0x609c859d0001 0x5443e681430f69)))) (q (q (q (w 0x1eea0a1c6d509c6 0xd746f88535167a 0x137425c84bf091a 0x138c6f581510f9a) (w 0x1ed45608b770daa 0x16742d085990b26 0x660780010272 0x117c20383731121)) (q (w 0x4076847708b6 0x1f02148c8d30003 0x117c1bc83c79966 0x414880ed08ee) (w 0x57443587828003 0x12fc11384e102a2 0x21ac07287828523 0x94a219c227154a))) (q (q (w 0xbac051809d03e6 0x5543b38783006a 0x1f14219815102ae 0x1f2c3cd83270b32) (w 0x1ee43dd87b50002 0x1f0c09c85930f8e 0x1f2c3e182910f7e 0x4e42c987c70002)) (q (w 0xa463dd87b50f7e 0xa42137c26f0f99 0x2ea2148c1390b3a 0xcbc45a87250582) (w 0x1f2c31c87cd1ace 0x37b40e287c30f8e 0x10ce441863485d7 0x37b423482eb1cce))))) (q (q (q (q (w 0x1f2c0b381690f06 0x1f0c2c987c70002 0x16642ce87c50f6a 0x12741b746958272) (w 0x138425e89d31516 0x1e6c50d869509c6 0x167427980011a7e 0x1ee409c82910b32)) (q (w 0x1a561488e5d0f7e 0x137425484290835 0xcbc61146cd9cce 0x34fc3cd86cd0f9a) (w 0x4e42cc87c5000a 0x9ba366c7c90f72 0x58451486f71bda 0x145c27486cd097e))) (q (q (w 0x1ee43e387c30f92 0x16643e280010f96 0xa443da85930272 0x4e42ce86950272) (w 0x118c26d84d884df 0xd741cb87c70f86 0x12ac25e84bb0f9a 0x13cc72e8d3f1436)) (q (w 0x167429c87c507d6 0x43e582e50b32 0x355c16080250036 0x8c01086830b26) (w 0x6e09c800504de 0x15843cd8ef50f99 0x1a9c47d83270652 0x9428b8c0c804b)))) (q (q (q (w 0x1f1c2cc87c5038a 0x6c3dd858d0f72 0x8415f825b0b26 0x9bc03b80230112) (w 0x43e581390f6a 0x1bda00dc1390b42 0x10fc37d402582c2 0x1d04302826f887a)) (q (w 0x1f344b78563183e 0x18e43e4893d1362 0x1f0c28b87b50f8a 0x1f1c3e581390b3a) (w 0x357472e89bc8523 0x4e42ce85a10002 0x96c79b43eb8036 0x1cb43038c6f0582))) (q (q (w 0x145c2748c1f0e82 0x20b441988310ac6 0x26c414887cd1aee 0x16842ce87b507d6) (w 0x1f1400087cb0c72 0xa4609c801b0b26 0xdbc26e810d091d 0x2aa424f84a309c2)) (q (w 0x375413e8a271582 0x43600d81390002 0x5444358e630f05 0x13843e387c30f76) (w 0x2ddc00087cb1cce 0x4e42c987c7044e 0xdbe14887bb0f6a 0x25bc2b1826f07e9)))))))))) (q (q (q (q (q (q (w 0x1f2449e836f0f9a 0x1f1c3e182270a2e 0x164c3e280010f96 0x1ed414887bb0272) (w 0x13cc08682918f7e 0xdbe6c88dd4821b 0x4e42ce85a10219 0x845088290821b)) (q (w 0x434046801b0046 0x25bc137401b8272 0x4e42ce801a811b 0x17fa00dc1390b32) (w 0x11d44f389d3130a 0x37246178dc708de 0x43600d8001081e 0x279c1d48c5507d9))) (q (q (w 0x117c279810d000a 0x168400d80ed06f2 0x117c2038b0e8523 0x1f1a1f5c9e714a2) (w 0x118c52d8407957e 0x28a468d443d88f2 0x137421e87bb087f 0x1ed43e180010f96)) (q (w 0xa441f584bb1a7a 0x43400d80ed000a 0xc5c0b5429189e6 0x2fda18bc5a1182a) (w 0x4b418b85a31bc2 0xf4423c84e10956 0xfac31b8b6714d6 0x6c0768001097a)))) (q (q (q (w 0xc5e14884f3021a 0x1ed43e68ded1165 0x10f631c87c70f8a 0x81c42f85430b89) (w 0x145c31c88b51162 0x1ce43ab87430d1e 0x32dc6374695932a 0x1d5c34a82290ef6)) (q (w 0x215234ac9950e72 0x1d5c34a885112fe 0x37da34ac9950e72 0x1a9e31c8da513da) (w 0x87631c821d0fbd 0x1a5442489f11099 0x8743e586390d4e 0x355c15f82c104b6))) (q (q (w 0x30541f689dd00ee 0x43400089e70752 0xc5c148830709e6 0x117c23189e907f2) (w 0x168400d80ed06f2 0x1f144b78c6e8523 0x1ce43ab86958f92 0x96c16086a7132a)) (q (w 0x168c0c98bf7057a 0x43e580ed08c6 0xfac25d84dd0f86 0x6c07683170522) (w 0xfb20c9c4f3021a 0x25c434a42918946 0x82415d868904b6 0xf442db82190696))))) (q (q (q (q (w 0x58463c8d3f0956 0x2cd427087c31452 0x64c2c983eb0976 0x40c78ca902f2) (w 0x3b4279810d0d06 0x214218bc01b000a 0x18243dc85d9038a 0x250c43482051366)) (q (w 0xd2435986b710da 0xe641e885b70432 0x195c3b844a38c72 0x23ac3bd87770eda) (w 0x12ac69f815f18f2 0x137423187c30946 0xb7425d84e102a2 0x2cd43e583170f76))) (q (q (w 0x12ec26e84790f06 0x5e40c9859307d6 0x434341818f1952 0x4076800509e6) (w 0x5da18bc7b50036 0xd2c172853d0b02 0x313470f44a386ae 0x128e0768d830946)) (q (w 0x1f343cd833711dd 0xf44255812d0f92 0xc140db81b10b6e 0x2cd415f82bd04e6) (w 0x1e0c3dd82dd0976 0x4b40a746958f96 0x33c2db816b03e6 0x375c139858116ca)))) (q (q (q (w 0xd6c07680050576 0xc140f08ca28d4f 0x63c65486a712ae 0xc18b84a30d2a) (w 0x118c279810d0002 0x13840a884dd08f2 0x6c07683eb0976 0x4360c985950326)) (q (w 0x144c2c8853f0579 0x2c341bd840f09ee 0x3b408681971606 0x275c1f5410d8036) (w 0x58437a4193881e 0xb744cd8208862f 0x118c18b87bb0b1a 0x117c28b8c790f06))) (q (q (w 0x1f2c3da817917a2 0x3c9c55a87c30f8e 0x275c69f85990d06 0x1431c83eb1902) (w 0x3b408681930002 0x15ec5a5437b8036 0xb9418a81770947 0x14fe15e82bf05c2)) (q (w 0xaec6eb83150945 0x75c251457b81da 0x63c6a4857a8947 0xeb42518c810a7e) (w 0x43400d80ed0326 0x29ac23188b08a7f 0xc541608b4b0ac2 0x1a5631c82bf057a)))))) (q (q (w 0x6ec305886f0409 0x117c1608ca308c6 0x63c015857b02ee 0x1eec113869502f2) (w 0x1ed428b84a30a7e 0xeb43e187c70f96 0x18e41bd83eb1902 0x3b408681930002)) (w 0x163c086859b0036 0x6e0868597021a 0x10d91a6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136901479686239),(12,130868802688602808906743815),(13,120408805269599),(18,16980123805),(24,25390246351217788077613065),(25,14765531289),(33,6494010606654292369548),(52,5760432126539666074735619711574022),(55,42041805158754705633121178341258715304),(57,66498483964537087903039633),(60,1116998822741934174),(70,5111781273140161196063621714223191),(72,9298276011972355948638),(77,53199119357155448965939336),(82,111225898316026438285271081),(88,534854176828936409132123234440),(104,32038452888361113923944458),(107,1925198),(108,626471110645326176403510976668),(115,968386083359498375),(121,117659959230615),(122,12618090910408166268998),(134,117660026200159),(136,972895730502123655),(140,703177750965524787600633831443),(141,41875732786451682312195084406203277486),(143,1824007880823758854),(144,113813011087375),(145,2139948428184489377798),(147,66499000698551131796357178),(155,119859250954395),(156,14362984543),(157,119859250946183),(161,2810232856466327000767151280483157210647871583),(164,9150639005139001606187),(173,10537345169),(177,106114214731921),(182,64986552030363142990430361),(183,222104838832168),(191,13208413748962376736809),(196,10847144907794660253719),(197,33069842127296617624832827650898904947243646050344),(202,75264635363083714307678375),(204,574474002033400409435051335854),(212,599232499111769452597506089134),(214,69519654846959690364059782),(228,13355924648406880313355),(229,17531343052985563827470346),(230,136902151168176),(251,138554573168781),(262,56524071293059089365827752),(270,343045836833112709596349580845558423568430),(272,13208765039629923311714),(285,98967926202513),(296,7084382987553988771984),(299,1080969475564880016),(300,8634112159971199967296),(302,17833685210871661313736710),(311,287236849568908836341021352023),(312,282275719203508000156018958354),(324,1103514962096447634),(328,8080624277618901082254),(331,297140974715081595626671513649),(332,1094492919300546707),(345,1139547610493149365),(347,986407080079843475),(361,96718788228419618550841369),(363,299615645461891771488432029721),(367,1892398),(373,2810231495004349367675151897262414924309979165),(376,12953493657),(378,1121529912375025817),(382,136901614207129),(384,1116998273120780461),(388,60487216347533177735584826015986638892),(395,13758898333),(405,11142698173774585741350),(426,25995004526041467670028294),(439,76171477315281164759916679),(443,1040450275608486038),(446,977398780709625990),(454,995413729243398294),(457,7121285486749355933850),(461,27506161805062804009533446),(477,8634062630277010899082),(481,1630361895557636173),(483,14631419999),(486,198465338834984),(500,16980304032),(503,70730204065627245072228399),(505,911198831170329092483483123760),(506,36574286196933771584536624),(507,378345254753468432),(515,594257162502703872842423197728),(517,968389932053233811),(537,76472675203015411734609968),(542,41875550224938258369290160175516942392),(543,131956160970945),(558,74055672591451736891768982),(568,136903762043084),(569,133605831188693),(574,100063276130355),(577,14564294809),(578,136903761952921),(582,9298280542513307295960),(592,995407130629849244),(595,990912320115400731),(598,8670960626972128403595),(602,114852675792889122365546525),(608,139103053766856),(618,9187568539678377894089),(619,12765628834750780792858),(620,3914901232100740197498375316897848),(626,136903962894489),(629,61479310120983581885907971940762877992),(630,85772108693537),(632,9335174031210683621558),(638,4908937404822917133951513866387600),(658,36271648864101102483046444),(670,9150670557825929183400),(684,130305953980587),(692,7464550730885870836867555021291567),(694,37783101318056363772248104),(695,792356889777898340815177252893),(696,37480722275684918531293224),(707,76171182140358783877128334),(709,1135037413930541228),(710,1080969473349263407),(730,139104932995265),(754,747805852612901954708832616486),(755,921139219441970303187357696050),(764,1139547061408899245),(792,114852565094406981922807837),(797,28992077918),(804,213856219643910),(805,1697955469567909910),(806,213308745809960),(807,34456525915544702910005266),(808,222652312666118),(809,224851335921670),(810,224853617901608),(811,2332742054721694262400277683683342),(812,20106865613482366968483541731550371862),(813,7084382990303103352984),(814,2810167),(815,3547451),(816,21270183513565901537836806884918157372),(817,216057524879400),(820,3514649),(821,3547417),(822,100615582834826),(823,3547421),(824,181972664418344),(825,220455571390504),(826,3187043),(827,179773641162792),(828,162181455118376),(829,1139547611231617208),(830,164380478373928),(831,1094495670428688586),(832,218258695880776),(833,8929061901822569136274),(834,164378196393990),(835,1860013037537509390),(838,20335034462),(839,3547439),(840,3186995),(841,106114953126063),(843,222656742391880),(844,9187577558973267247304),(845,2434173912501107104681488659439663),(846,1914089222441615402),(849,3547447),(850,3383611),(852,34760233245086644238106650),(854,232760536037143348928926007322),(855,4612231017210527318076),(856,136355885244595),(861,3547457),(862,11806479192865622130736),(863,3099395317538511470598),(864,2332704912893443004169322554933273),(865,1824024375511933004),(866,14497194187),(867,224306009833544),(868,11585118278274758623261),(869,1842034374364004401),(872,3481935),(873,4722776353871411855374),(874,16711885004),(875,3187027),(876,316949224343168704206558650393),(878,11179690730671198224406),(879,284758853980834210783664201807),(880,3514711),(882,13356005721448725102666),(883,837771247530205330),(886,3514715),(888,1099011915446534354),(889,7627097171416228316220263823319101),(891,16979853469),(892,3383655),(894,3449191),(895,8486484144393913065499),(898,8633913996085943459883),(901,1094495120404332698),(903,32342381650910976496230442),(908,1310813),(910,5111781311830436381587432015020166),(911,990912328974811287),(912,299615645646426766220542205984),(913,134702725243050),(915,15237533085669964701778),(916,9150639008432972570679),(917,287236849716500806075570118703),(923,96718788228419618752167965),(926,842273747645841542),(927,316946806196426584322304425998),(930,23287824478),(931,4722848418613416312911),(933,38690238400127003955519517),(934,139104932995244),(938,4722789856972772868128),(939,3383667),(940,7121235938905775284366),(941,28186771550),(942,28455207006),(943,38689869442725882091987023),(944,9003105606939157643476),(945,299616552599090953313529299026),(946,1080949682140209180),(948,864786795631353905),(951,7600923328665922953231),(953,1139547061610234036),(962,1116992773347090489),(964,1116998270905163831),(968,5111781311830288951767624748294300),(978,72544183234991230370684975),(983,73450914547251691101208776),(1000,599232494425719926745372942378),(1001,783705505234690097),(1002,73450729886136376067539078),(1003,129207314636939),(1005,8929174493463661822102),(1020,1974318),(1025,16108019856),(1050,8523368657785053659340),(1070,106115154411680),(1073,1094495120471548102),(1074,4612109392529710120989),(1075,783720353071489158),(1076,3449209),(1078,3383599),(1080,13872496542763753201752),(1081,27717009502),(1082,38690090808156164995727385),(1083,4722911482202540408888),(1084,316949223900487379383126261798),(1085,36574286196931022469922886),(1086,3099395317540793450536),(1087,3481959),(1088,38689869460746878073749542),(1090,136353804386393),(1091,2629935),(1092,1058466873409683663),(1093,1400682712608161842),(1094,132504104657056),(1095,11142297321521979711530),(1097,133603213631658),(1098,11806425149669892284448),(1099,28723642462),(1100,8855139778499468304443),(1101,594282553118156631684418756747),(1102,11142315338119512449038),(1103,11142671185715952746510),(1104,1094477525801844870),(1105,6368958884011645846577117779017768),(1106,11437526296992653131814),(1107,36573880323514957748928556),(1108,626471110460858735666415460508),(1109,8486466127797655748697),(1110,138554706436213),(1111,109962371203209),(1112,316949224232551299505336025136),(1114,309521583996834513706558095408),(1115,837771247731761298),(1116,139104596893867),(1117,37781330205425513064038426),(1118,1445688469694595114),(1119,1099011914909311159),(1120,1121523864993988761),(1121,1139547611231568050),(1122,106115288629401),(1123,13490192537),(1124,16711418009),(1125,3121523),(1126,1085473625417785504),(1127,3449143),(1128,3121473),(1129,14631485535),(1130,102814874558598),(1131,3383643),(1132,3416379),(1133,4969712802281476021418593589100570),(1134,9187514494833246453960),(1135,16979853465),(1136,16980353224),(1137,990912328437964954),(1138,1139531116141191322),(1139,16980336800),(1140,3481903),(1142,3383607),(1144,9187577560622870315190),(1145,3449175),(1146,38689426680315922522431502),(1147,20106865603576428544311360690059599886),(1148,106114617548960),(1150,3416445),(1151,9187573042176412975271),(1152,1121496924475826326),(1153,869297544769192109),(1154,102816283844747),(1155,102816283771014),(1156,842269349062525062),(1157,113812339245120),(1158,1139547611231699122),(1159,316932297315451575566598406158),(1160,3416411),(1161,2842967),(1162,136352327803005),(1163,16644571265),(1164,16980312264),(1165,1139547611097399480),(1166,1117010363989803073),(1167,1139547611231748312),(1168,136352327802993),(1169,16980181152),(1170,106114953109664),(1171,1544791853705510950),(1172,981898531844653194),(1173,132504104575136),(1174,12953518233),(1175,12953510041),(1176,990912328639307915),(1177,8929260079443331440723),(1178,1134992872366907451),(1179,8486340029205837258813),(1180,13208413754460270542886),(1181,128650578813027),(1182,133056611278947),(1183,102816619602090),(1184,3481969),(1185,3383659),(1186,309521584070648513799190675530),(1187,94905289007684416478355482),(1188,1116994424628682904),(1189,38689094508318756245340177),(1190,3449203),(1191,64987400504012844940984455),(1192,37783211921949166198521888),(1193,8486484158686758821927),(1194,2089323417430697127716597451071502),(1195,1116998273120706712),(1196,1400683263504826418),(1197,2535588437305695620888026249879581),(1198,38690090848697360352739384),(1199,102816753819802),(1200,316950433453554850310979813432),(1201,98967926169768),(1202,16926990841658739207225358),(1203,16624574905800796888285198),(1204,5679292589441038684265956960772106),(1205,1918659564040838266886),(1206,32340684347767820887670790),(1207,138555109056627),(1208,3416435),(1209,8486331036855090684078),(1210,11142315338119445266446),(1211,1630414672786972770),(1212,316936528740341710701602275345),(1213,343044507442723932189960079153936923361294),(1214,616559428347343398083389521968),(1215,13651153631026661179442),(1216,32644945066125572801159182),(1217,83568722632727),(1218,1139531666702352589),(1219,9187564034427402395801),(1220,83571004350519),(1221,11585073224686030372890),(1222,13208332681418425950255),(1223,3121467),(1224,31133455732197912253612054),(1225,96718529974000387191210001),(1226,113643491664804369251631160),(1227,16980344949),(1228,105561236906039),(1230,1117027414004408500),(1231,9335174031210683580598),(1232,990912328639144083),(1233,3481963),(1234,11585073225236054728730),(1235,109411771653779054783848495),(1236,3416427),(1237,284758853980834193189330411567),(1238,16980476021),(1239,1103514963975757970),(1242,16980344941),(1243,38689574254271261716135983),(1244,11437765008663691845682),(1245,2596457946922180315549132560752669),(1247,108208048306936699987705926),(1248,1080959577744744497),(1249,1139543762806513837),(1250,14020088508102268911676),(1251,14765695187),(1252,1139547609419391129),(1253,968389382498779286),(1254,118211393167510),(1255,14497259731),(1256,1745107),(1257,121510733488328),(1258,1049459124197843099),(1259,129207314825421),(1260,7084252354570109820987),(1261,9335169523209788121261),(1262,113813010833543),(1263,972895731106144403),(1264,1080969473349509184),(1265,69520134534379144305860742),(1266,119311441756364),(1267,14564384972),(1268,968389382498336903),(1269,133604756594739),(1271,14765711564),(1273,121510196502728),(1274,9298280542513307254996),(1275,14832853192),(1276,626471413319534463028634788023),(1277,930969599781064652067789275161),(1278,869295894897696928),(1279,3023159),(1280,2776736801953602463004151181454071649683111965),(1281,8356969316130658788217708012601392),(1282,8486326530506415587462),(1283,1859759),(1284,134156727500975),(1285,1715904447336824874),(1286,9150454355355659141272),(1287,69955552220664109067963232467118645286),(1288,1094477526070509718),(1289,1094477526070542490),(1290,1925166),(1291,119853948723275),(1292,1094495120471548054),(1293,1094498968963555482),(1294,16980541659),(1295,1121530462063894697),(1296,136905573990569),(1297,118209782145162),(1298,120410617782426),(1299,1094498968359362743),(1300,14765531281),(1301,4612231017210527285304),(1302,4722789871818260496410),(1303,1053945129088696492),(1304,136903627784342),(1305,8634067138824709456076),(1306,11806479192865420607517),(1307,1035943925054292115),(1308,1396217599444312114),(1309,842273746907775115),(1310,1035925232752582790),(1311,27918336094),(1312,25569525854),(1313,4722929496601989464156),(1314,16980123801),(1315,14496768145),(1316,4722789854223926706202),(1317,4722789853673566847002),(1318,4722789852024635015190),(1319,38690090763120168722120729),(1320,118761685926023),(1321,116011027546259),(1322,1049444827861950624),(1323,6494015102006911402119),(1324,16980541640),(1325,1802273),(1326,1802329),(1327,8486475169637500305608),(1328,118211594469465),(1329,9187577558973267239112),(1330,16711909591),(1331,623996742240588306150480822446),(1332,8486331036855090659496),(1333,15906570445),(1334,130306625142984),(1335,4722911475605470642232),(1336,38690090808160015501156377),(1337,13208413754460270772294),(1338,119857236893723),(1339,116010826260627),(1340,316950433269073898775002185776),(1341,1121530463808970968),(1342,76473745663681218024734920),(1343,972895731106103367),(1344,1080992019110232231),(1345,828762948696744071),(1346,14020628948305098539068),(1347,13208377723464228552774),(1348,896342341883292443312474710090),(1349,9298276039463033012434),(1350,986403780672577675),(1351,8486470664938361307336),(1352,842273745968119942),(1353,1085473625149415592),(1354,1310809),(1355,5111781310923742043885961525051439),(1356,21542994014),(1357,1040450275608510671),(1358,96718234826095207838384153),(1359,101167352135815),(1360,1121530462130938039),(1361,14497259677),(1363,132504104632497),(1364,133605831123122),(1365,316950432973840415854866948125),(1366,9187573055923462799573),(1367,119861331779735),(1368,195164521971718),(1369,14765236369),(1370,13758603409),(1371,4464535439940503601184),(1372,11843386222601269084216),(1373,299615645461891771489036132384),(1374,4929066279031579845472555744329754),(1376,133603213631642),(1377,136903896260813),(1378,1040449725516660871),(1379,15385688009759605358652),(1380,4722929496601049923644),(1381,15975456864322930016288),(1382,9187559539076595622088),(1383,136902151184556),(1384,74960116007462272821067808),(1385,492728548786953075409384194062),(1386,63145348290971402350547985950191345693),(1387,118761684787223),(1388,1544798451580813394),(1389,85222285721734),(1390,972895731106144394),(1391,1139547609688015048),(1392,940909693458729988909940834361),(1393,12549775387),(1394,3039579),(1395,73148055835457595490033799),(1396,12323321336185217474634),(1397,104576031423286146071412815),(1398,37480832969660159670714408),(1399,15385161086953331720284),(1400,114852565094406983399596124),(1401,8929206035155875692742),(1402,222664862629960),(1403,132504104468625),(1404,1139544311555596466),(1405,8633918500243380732072),(1406,15975389310328250949664),(1407,106114953126033),(1408,1085473625417711761),(1410,118207567044679),(1411,55501394366766112973369486450928992270),(1412,1094498968963309715),(1413,1058466873409495179),(1415,968390481809039495),(1416,1396214294534086678),(1417,102816082534539),(1418,129205166907531),(1419,15200693613226860347424),(1420,968358042658750598),(1421,8929215044004330766538),(1422,1090000317138518221),(1423,14765531293),(1424,96718677800186443045756969),(1425,4612109392530448449568),(1426,9298276039463033012307),(1427,103367400792108542938767439),(1428,14161502355),(1429,8633918497494803005611),(1430,7708107968796173888456230609363004),(1431,14430052512),(1432,8929264583050610270409),(1433,1666466566462398514),(1434,139104395952333),(1435,599233709292125307270466224332),(1436,1094477526137757862),(1437,9298280542513911234761),(1438,41875732786451682312077987517155360936),(1439,1121523865061171353),(1440,96718788498638895130804256),(1441,11806479192865622065184),(1442,139103993299117),(1443,139104932823221),(1444,1089973926376145066),(1445,1090000867967975594),(1446,4722888963654916227154),(1447,6937183316948720518830955654995990),(1448,1121529912375042229),(1449,1121523865061089449),(1450,1121523315305275561),(1451,1139547611231748280),(1452,1974350),(1453,136903627743435),(1454,623997044361407791259610415304),(1455,1094503914618151085),(1456,72842503516234865525325911),(1457,1085497268139040913),(1459,130306826453197),(1460,9335174031209609765079),(1461,139104597450925),(1462,1121529911972421813),(1463,73450729886136926427529384),(1464,4206335084795594637352),(1465,599234011523580212577161568458),(1466,76473745663680668939780273),(1467,1089991520709894349),(1468,9335174029561080512725),(1469,113809252556943),(1470,9187564044322335940742),(1471,139104597401773),(1472,8929215044004330725581),(1473,13651153627726985224245),(1474,139103993299149),(1475,139103993233608),(1476,8929206035155875651785),(1477,911199133549191296853885198444),(1478,136902151168160),(1479,121510599155912),(1480,1094493471136735379),(1481,1121529913046376658),(1482,1094477525197996179),(1483,1666430276136091730),(1484,102815746121755),(1485,85768014356507),(1486,76473708765688922161709228),(1487,12618090910408166268950),(1488,968389380350853254),(1489,8966090515553747280019),(1490,1094477524124123270),(1491,1121529362820833482),(1493,1139547609419415733),(1494,16980582560),(1495,9335174027911947329752),(1496,139104530170037),(1497,139104530301109),(1498,4722789854223926640666),(1499,1950089428668301334),(1500,1121523865061171369),(1501,1139544862251368625),(1502,12953518129),(1503,1135041812513890484),(1504,76171514204269013099806900),(1505,2454461274770835405505767825530886),(1506,37783396502006285545832488),(1507,104575551798932480008347677),(1508,74055672631994578025996458),(1509,972895730904776839),(1510,32038674276311596202786826),(1511,102816082509963),(1512,118210788794518),(1513,927841588461051958),(1514,76473745663672971553325268),(1515,1058448728716075162),(1516,94018647244934),(1517,8154384218563153469494),(1518,114852675792881974466011165),(1519,11806479223652350337056),(1520,1747432393037717551),(1521,14832697501),(1522,14497153181),(1523,11438017184404234190895),(1524,1819489987075645487),(1525,16980476117),(1526,120409073991837),(1527,9298276039463033053394),(1528,73148683047312037668110543),(1529,120960977551507),(1530,133603213615274),(1531,968374537145409671),(1532,869289297358094489),(1533,133603213394067),(1534,76171514204247570341306537),(1535,139102986313901),(1536,1121529913046163637),(1537,14497095837),(1538,12550750355),(1539,131955221340321),(1540,1695790),(1541,1695856),(1544,85770296074299),(1546,968387732895309959),(1547,85770296107069),(1548,124258908258418),(1549,1121523865061097589),(1550,1103514961828012178),(1551,8620303888645783627377463232553007),(1552,1950085030084952078),(1554,8966135548799832473746),(1555,599232500292500697545736077446),(1556,8486470663288824971398),(1557,69521315270132641979064454),(1558,1094498968963571890),(1559,1094498968963571893),(1560,6125438744705404038538038238920710),(1561,73450582456316567458594962),(1562,96718788228419618215272465),(1563,968391031765778567),(1564,32644945066119525420056590),(1565,1040449725651321031),(1566,599232499111764944048062873734),(1567,31131758528153741401669642),(1568,13651113095330943262802),(1569,111829918476942290041921591),(1570,1878064824006098994),(1571,4722789847626051567654),(1572,11437499272096421175334),(1573,111829881547431942942285874),(1574,132504104665261),(1575,128107534688406),(1576,8744666513181148037259),(1577,13577884572536791695408),(1579,96718677547955175890878481),(1580,599229175598864247485581377675),(1581,8634004038394227417170),(1582,1080994218401956017),(1583,76473561182725832682512568),(1584,1089992620221554834),(1585,1860017436120891414),(1586,139102986543277),(1587,8634058074443668545626),(1588,8707673947492268179596),(1589,63143441566239147381290725659529494588),(1590,1035947225669755014),(1591,13651113095330943262770),(1592,9335174031210079281335),(1593,139104597401805),(1594,837748703112060986),(1595,79170139185167),(1596,113259361722383),(1597,1135039056150757441),(1598,111834567592453638510764082),(1599,105560699969583),(1600,129207314784410),(1601,9298140916629865332891),(1602,4722789847075960176654),(1603,4612109392530448465962),(1604,11807051219843796107296),(1605,13825351697),(1606,133055739748507),(1607,8966153571994233585811),(1608,1139547061408858292),(1609,9664602191),(1610,842272098110234792),(1611,824256600088977543),(1612,9298276039463032791218),(1613,8486466149785069477952),(1614,995415378779332754),(1615,9335169527057608974507),(1616,1139544861848199306),(1617,102816753819818),(1618,833262149740863630),(1619,616567590367932118753854718108),(1621,38689094508320405579890717),(1622,14430077088),(1623,132504036917312),(1624,111225640025577860217970735),(1626,8929066406522781909138),(1628,139104597450929),(1629,1974499),(1630,139104933011692),(1631,106114953125934),(1632,1139544862251368620),(1633,76473561182699992212930731),(1634,76473413397078220452782240),(1635,869297544567799968),(1636,1080992563093913679),(1637,1135028616763613340),(1638,1135026966354985116),(1639,1121502421899878560),(1640,117655865073689),(1641,128651249983597),(1642,1139542662825058485),(1643,7969961829223346929810),(1644,6494042137350181625991),(1645,130304208887976),(1646,9187577558973266985127),(1647,1769505),(1648,13577348635934797389872),(1649,1121514518809747640),(1650,132503232192657),(1651,134705611301043),(1652,14497095825),(1653,945869184734249055),(1654,1121528814205739184),(1655,914332989407846546),(1656,139104932954293),(1657,1139547611097538781),(1658,136902151110825),(1659,16980533461),(1660,139104932995241),(1661,4908912642396202648349303235002568),(1662,1139547611097399477),(1663,13355929156955920621615),(1664,10805780544),(1665,16979435613),(1666,1121524415823773900),(1667,14497095833),(1668,1121502422369714342),(1669,128106997809320),(1670,73148092724462486729998470),(1671,136349643120727),(1672,1121523865061171383),(1673,842273747377537158),(1674,134704335896755),(1675,133605830058035),(1676,1103483076057931942),(1677,16107815056),(1678,7932924208295196156042),(1679,8597218685024632193230),(1680,106115221545133),(1681,8929061902373466046630),(1682,599232500034115663481835536518),(1683,100615448084504),(1684,13691519129),(1685,16711688345),(1686,1080994218401956011),(1687,14698152093),(1688,121506773573785),(1689,65288783476248604570755208),(1690,121510733488343),(1691,9150454355355390812312),(1692,128657693171867),(1693,9298276039463032750258),(1694,73146875099735434166681735),(1695,102265051635847),(1696,37783211921949165929889821),(1697,5111627768877078370796643796910109),(1698,13208386729564038815782),(1699,106115154485424),(1701,8486466157489234174016),(1702,1121530461325631671),(1703,108202698242195238399959087),(1704,599232499111769452597506064552),(1705,9298194954321929101383),(1706,8892366572059559641222),(1707,101167351849095),(1708,103371053301484930229534799),(1709,106113677533263),(1710,623996742166819354150025224366),(1711,1116971880479072335),(1712,1117005966950203505),(1713,12953329680),(1714,119310636351648),(1716,9003105606939359002838),(1717,113262650990705),(1718,911200040095761348067016376367),(1719,599235825281095878511418294406),(1720,9150675058121249792105),(1721,9150639029324163661929),(1722,133605830647955),(1724,13355924648408021327914),(1725,12766200854575686836250),(1726,56524108186546687029100686),(1727,1121528811319910573),(1728,102816283811987),(1729,1053945129424298158),(1730,69520023853914703256576147),(1731,16980476123),(1732,139104396075227),(1733,139104396075228),(1734,132504104657065),(1735,968375087236792473),(1737,7121285486749557317782),(1738,623996742166819330510323900585),(1739,126457662332999),(1740,121510599254173),(1741,12953518225),(1742,5111761502371808746430327438917771),(1743,14905532195049333653533),(1744,842273747646120104),(1745,1135041812513841332),(1747,1974378),(1748,109412029908202684592807978),(1749,2332732137901572505995236178280458),(1750,16711909580),(1751,1121517268192845978),(1752,13825605745),(1753,9150675031733708955702),(1754,106115221545129),(1755,136902151102633),(1756,981896331747737756),(1757,108203325485551235583762502),(1758,5111783788315420822729688700616904),(1759,5111783788315420822729688365064392),(1760,606664069463339737252917084306),(1761,113643749955257346237980728),(1762,1121516718302814411),(1763,1099011914909573335),(1764,1094495120471548039),(1765,990912328102273181),(1766,1058466323049701515),(1767,1090000867967713355),(1768,7121285486199533084817),(1769,15503900767),(1770,1094477526137757831),(1771,6899911046515666509959),(1772,788210208870621322),(1773,10403111055),(1774,1094498966681591986),(1776,9335169527059689398427),(1777,8154424767462272884882),(1778,1121515614361501830),(1779,9298262511619103187123),(1780,118209782145048),(1782,131951059410991),(1783,120410617364555),(1784,2776772210429828576466265971039400035331989536),(1785,8523238036351483216022),(1786,108207790160633555424583718),(1788,9187568552321285021865),(1789,132506586898503),(1790,1892458),(1791,9298280542513306992820),(1792,106114684625049),(1793,11437499272096421175318),(1794,136901614297260),(1795,102816082665619),(1796,8486430115490425069607),(1797,8486484121854260568154),(1798,128646820257835),(1799,9150620988537844391975),(1800,1094495120403939478),(1801,3431472739662302363654),(1802,1094502817254269129),(1803,1094502817254269082),(1804,233104854622302),(1805,1139544311555645621),(1806,96718788444595699669393440),(1808,11437247068317056942099),(1809,1121498024188764299),(1810,8707673947492133757067),(1811,747786514375139103323181146126),(1812,8855301948225745174700),(1813,136355549028417),(1815,106114617442449),(1817,1099011913835569335),(1818,972895731106341011),(1819,124806113878154),(1820,106114483224721),(1821,7342811698354348181614135569932316),(1822,6863017558368784269427),(1823,37783396502000237560561704),(1824,69521278372144197561409710),(1825,824257699600760999),(1826,842259452384067718),(1827,63145794043468081231188187460934246448),(1828,6125540256393235927987932551790632),(1829,13208337187768711438383),(1830,1914089222441812010),(1831,1121530463808970936),(1832,136905573728409),(1834,136903962919065),(1835,129206979223647),(1836,8966135553199758000274),(1837,517286689427102108695301729244003095109658),(1838,14698422429),(1839,73148720008353628869181578),(1840,1121529912375124149),(1841,14765621401),(1842,16979828889),(1843,139103053725791),(1844,139104933011676),(1845,38689869402176441069002778),(1846,1139531664957284528),(1847,37783101250491923128770592),(1848,891425031574052344718489354278),(1849,129205569593457),(1850,136904030511321),(1851,16711901344),(1852,136903896080529),(1853,121510733488281),(1854,136902151151776),(1855,1121502421631434912),(1856,16711778464),(1857,16711418013),(1858,11142099159290017587238),(1859,950361788171845811),(1860,16174817433),(1861,139104932602001),(1862,1089998668676251814),(1863,11585037196439035723823),(1864,623997044361407791257462661287),(1865,139104060121269),(1867,626472924366146514227314466984),(1868,9335174029561348587688),(1869,1139547611030438069),(1870,1139544311555612853),(1871,4169387534761486311456),(1872,33798608172834084745915700856586253414964740284426),(1873,38689869460746878073782314),(1874,7261399777570449922909246547361830),(1875,14698127505),(1877,1117027414004433076),(1880,136903963279520),(1881,16980476061),(1882,14765203601),(1883,869293695404605585),(1884,111830250545370408986271794),(1885,134154512908402),(1886,8117409651884519751819),(1887,108202661326189092844003375),(1888,9187573052623585460403),(1889,1121515067961442473),(1891,9298262516566905512115),(1892,9335174031209408135340),(1893,599233708074473546525510582444),(1895,9298239962829606625341),(1896,981870491076804751),(1897,981887534513750154),(1898,139104933027954),(1899,6604510890821396422682),(1900,8043708243427744768027),(1901,53175245572228331539964286925090848782),(1902,1121528813870317752),(1903,5132051341127000919071551087108270),(1905,119857237680263),(1906,6490995067489639504846907622416416),(1908,134702188298408),(1909,9298275991627162460221),(1910,36574175430877293685628960),(1911,623997043402050974995499638963),(1912,1121529912375050421),(1913,8855491110951476633678),(1914,139104060399773),(1915,9003105606937009922230),(1916,1121529913448792245),(1917,108203104088588605979025455),(1918,111834936590322284357967927),(1919,132504104632480),(1920,1139544862251368629),(1921,11142887365099632590862),(1922,8855491099955487432747),(1924,1080963428250927248),(1926,106115154313361),(1927,131954348662863),(1929,7707939643711617773674649356976188),(1930,9335174031208804188328),(1932,8965959893569615552647),(1933,69521167673662056447795350),(1934,2776772209598979912317127548839037655338778770),(1935,12953198685),(1938,9298212957725321977899),(1940,616566985831122729758635704488),(1941,1085497268139204781),(1942,1139543212446720173),(1943,120407261913233),(1944,8855504605810728960144),(1945,76473745663672971553079447),(1946,106115221495975),(1947,8486371569801828384942),(1948,5132063721132004319698894051508397),(1949,9335169527060293689524),(1950,7121285486749557293206),(1951,6937153602757642903437406078885910),(1952,91282754745903670759350319),(1953,1892430),(1955,9187564043225643098295),(1957,1035937327380496551),(1958,8855306450726129352848),(1959,38690238436166247341867100),(1960,986402131471908998),(1962,623996742166805818611863011478),(1964,12550594707),(1965,12953395353),(1967,1053939631262097546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573787,get4 s2573787 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573787 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x294422f8409161d 0x24a460a419393ce 0xb044fc843d02d2 0xc15f82bd0d62) (w 0x1f0c00087cb09e6 0x117c23189e90036 0xdee08680ed06f2 0x27cc31b87a50f99)) (q (w 0xdec4ee831707a2 0xd5c3da89e90036 0x64e08680ed0326 0x253c0448cc10879) (w 0xb044ab8305036a 0xafc15e82750d62 0x2f444f480010f96 0x3b41bc845f08c6))) (q (q (w 0x5442034317821a 0x1eec18b89dd1252 0x1f2c00187b50326 0x2f4400d87c30002) (w 0x3b41bc845f08c6 0xc120c9c5a1021a 0x63c2708ee302c2 0x284457c831b11c2)) (q (w 0x64c6ea827d06de 0x2f444e684f30002 0x144f4841d06f2 0x3b400d83c7186e) (w 0x145734001821a 0x64e2cc83c6821b 0xf1a000c0010036 0x400d83178b26)))) (q (q (q (w 0xdee2ce83c68003 0x1382000c0010036 0x6e24489d30212 0x71419388bd1869) (w 0x16343b387b90f36 0x5740b381650f76 0x6c27143ad8c72 0x2ce415c825b075a)) (q (w 0x138a1d6c00101e2 0x34ea085c10b020e 0x6c30e84dd097a 0x66c15a8173035e) (w 0x323c078810b075a 0x1f142d087b50002 0x350c3cf401b89e6 0xfb463684dc8217))) (q (q (w 0x66e1d984ab00b2 0x7141978a0b17b9 0x1f1c3dc879b0ac6 0x12c425e84bf0f9a) (w 0x281412d80090336 0x18e43da87d5191e 0x13cc3e285a10002 0x4e42cc81390036)) (q (w 0x6be671835c8037 0x12f425d84b91516 0x41588f51094a 0xeb620785d51612) (w 0x272c00484bb1261 0x103c5848001075a 0x12f430e8a8a875b 0x28942548a1b13ce))))) (q (q (q (q (w 0x1e421f5c40f1c2e 0x22a425d84b9035e 0xfac030812b094a 0xeb461482b10012) (w 0x458485d5144e 0x24d44a841af881e 0x1eec0a8810b8216 0x338c6888b2f0582)) (q (w 0xeb42cd8a66875b 0x4ac6e685d30bae 0x1f3470a84b10e16 0x129425e84b906ba) (w 0x45c88009076a 0x6bc27989d713ce 0x35b21d6c01b081e 0xc3a1f5c7c70c72))) (q (q (w 0x5a43dc87bb126a 0x1c2c08a8b2f07d6 0x145c20784a5097a 0x1c6c50a87c30f8e) (w 0x29cc38086f90cbe 0x1724158861b0f96 0xd7c27383ad04b6 0x3854385812b1b9a)) (q (w 0x12e41ae87c70f86 0x2e4400483b5094a 0x279c22d88630002 0x103c0d784f313ae) (w 0xb94634401b8036 0x15c0318f370696 0x38a40da809e875b 0x6b415c8957060a)))) (q (q (q (w 0x17402b83ad02d6 0xd2c1728e2480bb 0xfb4042816b1e6e 0x1374267862f00ba) (w 0x3a44868e9d09c6 0x234c0758009078e 0x2a0202ec0010036 0x5846888d091996)) (q (w 0xeb629a8b52835b 0x57c12b81f902ee 0x15c4f9858509a6 0x226a02bcb5b00c6) (w 0x13345f28585075a 0x15c1f6808502d6 0x29945a884e3035a 0x2abc22b805d14ce))) (q (q (w 0x3a42e885d51552 0x234c0758009078e 0x15e27980010036 0xfd40bb82190371) (w 0xf6c02085610b06 0xfb42eb8051010a 0x2abc29b83ab0b9e 0x118c23a845513ce)) (q (w 0x317a020cf3309ba 0xfda028c3c70b32 0x1c84235805d8796 0x5ac16e80951576) (w 0x5442e580510f76 0xe0c1b684e308b2 0x132c3c188e113ce 0x3ccc3e58041099e)))))) (q (q (q (q (q (w 0x1ed474e82b50562 0x16642d084f300ae 0xf1c1ee87c301d2 0x1f1c00080eb0012) (w 0x2a2a020c01b11a6 0x14623b846f155e 0x13ca0d6c3ef0f99 0x5841f741b98326)) (q (w 0x334c39043ad8f6a 0x1f2c1d687bb05ba 0x9f415885cb0c32 0x138c3da805702a2) (w 0x1e0c3e387c30b42 0x10402887cd01d2 0x6c46983c70b32 0xfae0d687b480af))) (q (q (w 0x11641b68be50b42 0x1442cc8057144e 0x234c02087c7078e 0x10600d81b90036) (w 0x139c1af887b0f95 0x118423184770bae 0x104c5c885d30baa 0xb041a7405184fe)) (q (w 0x1f1c1d6843d00af 0xb7421e43ef8f9a 0x172c52c83ef0f76 0x168404287d5140a) (w 0x11443e5878307da 0xeac231847708f2 0x244e6840906ba 0x1043e187c700a2)))) (q (q (q (w 0x146000801b11a6 0x42d087d507d5 0x14448c87c717ca 0x6c4698041139a) (w 0x2aec17287ba80a3 0xaf43da82c100de 0x9d42ff80011742 0x1be449c817908de)) (q (w 0x175c23188710e72 0x11dc3e5846106be 0x2384270815108b6 0x9d423b846f0bfe) (w 0x1442ea85cf08b6 0x1f0c3e389cd0b32 0x6e400d88d30082 0x104c2ea40418036))) (q (q (w 0x1041e3405184fe 0xbac3cd401b8036 0x25143e340418f72 0x20ca037c7c30f92) (w 0x1bc3e641b9928a 0x12bc2548399097a 0x3c43e580b9017a 0x2ddc23184830daa)) (q (w 0x10213ac8d30272 0x12fc0b48d0d19a2 0x12a425e80e10f06 0x138c00480b9017a) (w 0x6c3e2827511a6 0x4e42d087b50002 0x158c39040418f96 0xfae3dd82dd05d7))))) (q (q (q (q (w 0x1f1c3e187cb0082 0x12f43e680e10f06 0x2405c80bd0952 0x9d446984e302a2) (w 0x106000801b0f8a 0x2ddc0208d0d0285 0x12a425e801b0272 0x400480b9017a)) (q (w 0x4e42d087b511a6 0x1bc28b808c8083 0x1f2c3df87c9127a 0x12f41cc87cd0286) (w 0x278c05f84a9095e 0x2ddc0008a05146e 0x1f0c469801b0272 0x1c9a046c7c50f8e))) (q (q (w 0x21c443d87390886 0x1f2449e896f04de 0x232070c7cb0a2e 0xc6a046c1390b42) (w 0x104046426f84f6 0x4e42cc80010012 0x24c44d786348083 0x1c46981391cce)) (q (w 0x1c0988c58811b 0x38607087c484eb 0x3821f7c5a11879 0x2ddc04687bf0286) (w 0x168413a87c70f86 0x10400d88d30766 0x10609c85990272 0x272a046c0010011)))) (q (q (q (w 0x10445f98c290752 0x425e808d01d6 0x1dcc31a41438082 0x6c51485a11e9a) (w 0xf1c07589cd11c2 0x54439044078082 0x1e0c491856105ba 0x28dc22d84790c6e)) (q (w 0x23843e185a10f6a 0x1f2c1e380eb139a 0x273420589ca8887 0x101c22187ba8817) (w 0x238453280410f8e 0xf1c00480eb139a 0x50e02080010286 0x18141af83f914c1))) (q (q (w 0x1d5c4348a731882 0x18e43a4874f0df2 0x102a203c51709d2 0x34d45f944438752) (w 0x104415b8c290886 0x104000808d01d6 0x278c1d683ea811b 0x5443e180010f6a)) (q (w 0x137423c87830b42 0x1f341e380eb09c2 0x6b215bc7c70082 0x1f1c2d087b513c6) (w 0x102c3e282b7099a 0x1040758001078e 0x23400080090286 0x1f2c23b8b5c835b))))))) (q (q (q (q (q (q (w 0x2734205835b035a 0x2341e3800901d6 0x10400d80010286 0x50c04681928287) (w 0x12ac09883ee811b 0x41d981438e3e 0x279a0d6c4bd000e 0xade25e8453130a)) (q (w 0x18dc2c481751e71 0xadc26e43eb897a 0x5aa1f7c041097a 0x22bc0bb809f1a8e) (w 0x34943ed818d0422 0x4ac25e84e10002 0x12ac23c813100b2 0xebc2c183d914d6))) (q (q (w 0x12f41f5863706ae 0x6b400083ef1852 0x2994020801b011a 0x50a0d6c041097a) (w 0x1c020801b0002 0xe5a0a1c08d0766 0xd32108c539007e 0xb9418e81a98352)) (q (w 0x2140b5821102e6 0xfb4646808b00b6 0x279c271836d08b2 0x23400d800106ba) (w 0x2bc21ecc04101d2 0x2cf408d43eb880e 0xfb4045808502d6 0x27d4271836d0a6a)))) (q (q (q (w 0x6c1ec847706ba 0x12ec04683b3035a 0x3a40a184bf0972 0x27341ae411b8082) (w 0x50c25d84b90236 0xebc252411b8082 0xf6622989e70287 0x23402083ef89ba)) (q (w 0x1f2c2ec8762880f 0x1374205c46308ee 0x42038c2907f2 0x6b43e687c70082) (w 0x1f0c3e2801b0f92 0x17641f544078236 0x189c4658c4087d7 0x74c03244438c72))) (q (q (w 0x388c041817700da 0x175c6a6861902d6 0x127407485a30886 0x14d427183f9191a) (w 0x158c2468d1f189e 0x12ec1ae89e7097e 0xfac3e584b9011a 0x6c3e484070962)) (q (w 0x1f1c0d687cd0f8a 0x19608d80410f86 0x17c5a5857713dd 0xed400d84bd0956) (w 0x1b6020808d00ca 0x12942cd83ef1a49 0x6c1da80011616 0x46e020808d00ca))))) (q (q (q (q (w 0x1eec160816909f9 0x25044348cb10c0e 0x18e431387510e9e 0x6a20d6c5170036) (w 0x8440b5817305ca 0x42e16e810a8353 0x12bc0b484570351 0x2d2c085805f0f76)) (q (w 0x138c0a881ad0ac2 0x12fc25887c70f86 0x12e425d835d13ce 0x30f407487830f6a) (w 0x46c2cd80070fae 0x1f2c2ec8001076a 0x1b43e6801b0f92 0x6a6020808d00ca))) (q (q (w 0x29e20d6c2e91e39 0x94c04f41d38c72 0x76602a805b03b2 0x354439282c115f9) (w 0x36742b081750b5a 0x5ac11381d91696 0x138c0a881ad0f76 0x145429a839513aa)) (q (w 0x30f407481a9091a 0xd742cd87b50fae 0x12ec25c84bf13ce 0xed43e3806d0236) (w 0x13d4000863900ca 0x23400380410036 0x28a47a68f3a80cb 0x13840a882d70f76)))) (q (q (q (w 0x6c23184790f06 0x16843da87c70f86 0x1943e58041078e 0x11d45c4406d89ba) (w 0x46c470806c8237 0x6c0208065078e 0x16402d831c80db 0xaf451e834c80b7)) (q (w 0xfb422a843d0582 0x1eec51483ad00b6 0x13843da815105ae 0x279c3c183ab0b42) (w 0x104000846308f2 0x1f1c1e387c3011a 0x19403687cd0f96 0x12c41f5408d89ba))) (q (q (w 0x1f2c036808d0f9a 0x1f243e387c30082 0x36fa036c7c50036 0x1b423b8a631232) (w 0x19402083c70236 0x1941e385990036 0x5d44ce8a1c8037 0x1045f885888083)) (q (w 0x1965bb84bd0c6e 0x1b61ad83d11635 0x4e4046c5930035 0x6b60758c2a8353) (w 0x7661d781310955 0x13741ec89e7187a 0x165400081ad0012 0xf1c00d8cbb035e)))))) (q (q (q (q (q (w 0x36aa129c1a9011a 0x3a3c67f81eb022e 0x197c4a1889f00d2 0x1d4c3a4868f0cde) (w 0x195c315818502fa 0x1e6c3dc8767065e 0x1eec0b48c790f7a 0x35bc07487830216)) (q (w 0x6b400480450c72 0x13a42ca87b50002 0x5442c787c50f86 0x6bc3e487cd0bb2) (w 0x6a41e3801b1976 0x5b40b54069811a 0x36342db824d04a2 0xc6c13981770a66))) (q (q (w 0x4c418e81d50b16 0x138c59d87cb00d2 0x12e425f89e706ba 0x94c25884bd0976) (w 0x163c2ca8cbb035e 0xf1c0d680090036 0x6e000808d0352 0x23609c80698b3a)) (q (w 0x2fc14c80d91ea9 0x18400480eb025e 0x420784a9094a 0x268206cc08d0036) (w 0x42e0ec80090822 0x36208bc069087d 0x1f240c5840f024e 0x28743e685d90bc2)))) (q (q (q (w 0x182c2eb85230a42 0x21b44a188690c12 0xb741a486b30d6e 0x1e0c08b87bb044e) (w 0x1384231847902a2 0x4151863909ba 0x1f1c248808d09f2 0x1f142cf87b50f96)) (q (w 0x2252000c01b0b2e 0x1aec60387bb05ba 0x1f243c18af10ea6 0xdc422f886301d2) (w 0x6c0a884db06ba 0x12c43e287c7011a 0x12f43e684b90976 0x50c51940d980d2))) (q (q (w 0x138c06c87b4822f 0x279c00d859f0b2e 0x1f2c000808d0976 0x14ac431848c8003) (w 0x12ec25c835d06e2 0x423b8a65097a 0x1a41e3808d0036 0x42c8801a8003)) (q (w 0x28cc1da84a48003 0x1a600087b68037 0x23628a81790a25 0x1ed454e8c070f75) (w 0x18243a186bb0b3e 0x118c31c87cd0bb2 0x11e43c182d102a2 0x1f1c03487cb0272))))) (q (q (q (q (w 0x49e0b487ba81b3 0x23a43598f41153a 0x7144c586ab0d4a 0x1f1c0a88069060e) (w 0x5b66f083188287 0x50c3dc81d903c2 0x12ac08a859f0f6a 0x10431b83d116ce)) (q (w 0x1f243e2859101b2 0x11e43c189e709c2 0x165c09c8a6509ba 0x16544b687b481b3) (w 0x42c1cc800b0a9e 0x9a41fc87b9094a 0x31bc620825f04ce 0x1be44a1875702fe))) (q (q (w 0x1f342ec86090e72 0x279c2318639166a 0x137423c878305a2 0x1a409c8a650f96) (w 0x1f0c3e487c509d2 0xf7c21183548217 0xfac2058945070a 0x5c4f383bf0876)) (q (w 0x1ce437c850314e6 0x1e0c1688463132a 0x145c034813908f2 0x50e3e487c509d2) (w 0x31041f183851785 0x33ac2b083f90a92 0x50c3e682b70c6e 0x29cc281835f002e)))) (q (q (q (w 0x1ce437c89430eae 0x42c3e38517132a 0x10ec3e487c509d2 0xb444f383bf08c6) (w 0x1f2c26e84790f06 0x1f0c034813914ca 0x15a43dd401781b2 0x25042cd87b51576)) (q (w 0x163c3e389950e82 0x3643e18017170e 0x11d40a8878305a2 0x1384231847908de) (w 0x1f2c034863909ba 0x2b6a00bc13914ca 0x116c4eb84a90036 0x1e0a00dc13914a2))) (q (q (w 0x1a416882cd1a02 0x42e06982a881b3 0x31aa0a1c3a913cd 0x52447e894119c2) (w 0x2d0c45d86b50d72 0x25520c2c3070652 0x21343bf87df0f12 0x25ec2b081850fe6)) (q (w 0x5143dd83db1382 0xc1c0998ab502c2 0x54408a80010c72 0x8a41fa414589c2) (w 0x1fa45bd876b0ac6 0x37d20c2c7eb1b66 0x176443887390df2 0x1f0c0c187c90f86)))))))) (q (q (q (q (q (q (q (w 0x167400087c7030a 0x51410e87cb0f9a 0x168403b805913ce 0x1294255845107da) (w 0x11e4231814317e6 0x5c2c98a650b3a 0x1f6439587ec828b 0x616423884f10ae)) (q (w 0x175c0c284330f85 0x5843dd8a1d1382 0x41838133156a 0x6140b687b8830b) (w 0x168402c81e10f96 0x1294255845107da 0x50c4f3856117e6 0x514020863709c2))) (q (q (w 0x164c2318a650b3a 0x10600b8599002e 0x12a422d80b919ad 0x10426e41458002) (w 0x1f0c07081b88083 0x118c2c987c70b3a 0x1f345bb86d50f96 0xe6400b80410f8a)) (q (w 0x164c03740e1894a 0x10a458d83990b3a 0x1b543e5846301c2 0x1f143e6801716ee) (w 0x395c5b9406f8082 0x164c03240e1802e 0x2ddc36a80e100de 0x5e26e80170082)))) (q (q (q (w 0x1eea020c3b304e9 0xc5a032c7b51be2 0x307c604406f802e 0x17641e388710e82) (w 0x13a43e385170ac6 0x167452e87c90f86 0x1f143e583c700de 0x5c3e68193002e)) (q (w 0x1be00b88d314ca 0x1be428181831811 0x1f1c4ca85170e72 0x16743e184e90b26) (w 0x1374270846301b2 0x1f1403483c70f92 0x234c53280170f96 0x11d45c340e1802e))) (q (q (w 0x61626e816d88de 0x5c469806f01c2 0x240698ac4802f 0x174c12d80bf0552) (w 0x1a8c43486090bae 0x118c31c87110e1a 0x1a423c878305a2 0x3862c887c680df)) (q (w 0x1841cc806f0dca 0x5c20784a9094a 0x51458c845a80df 0x139c279806f1b92) (w 0x1f34519835b1516 0x129403087c50f96 0x1be00b840f0952 0x1bc0a2c14309b9))))) (q (q (q (q (w 0x1be00b840f094a 0x1c84093418b9ba6 0x1f1c06c81511bda 0x158c45a8c090353) (w 0x62c3e185930f8e 0x1f1409c84e101b2 0x118c03787cd0f96 0x2614519406f89ba)) (q (w 0x51400b840f00de 0x51600b840f094a 0x5140c5c5930271 0x37b403b88f6835f) (w 0x1eec1af816907da 0x145c0c18abb10f2 0x16742d087c30f6a 0x54403481390c72))) (q (q (w 0x1efa0dcc7c701b2 0x60c15581d99306 0x16742d087c30f6a 0x175c30487430d46) (w 0x6e41d484830c6a 0x1a409c8639035e 0x138406c84dd08c6 0x1be0a287cb00de)) (q (w 0x299409c80030335 0x25c07f414580de 0x25b437180c50cd6 0x260c16282cf0896) (w 0x8243df879b0f06 0xc62062c069040a 0x185c2e5890303c2 0x1a2c37e85050a2a)))) (q (q (q (w 0x5440b08133018a 0x1a43da818307f2 0xb043e280090016 0x172c0dd8318818b) (w 0x145427d86170a96 0x21b44d4871b0b5a 0xfb403b82090d12 0x1d9c6f680c506be)) (q (w 0x1eec0b081690266 0x4e431c82c10596 0x1e0c03487b50306 0x3163e287c70ac6) (w 0x1d9c6f680970411 0x40c44a87bb02d2 0x23b447486690d66 0x314155869f0d42))) (q (q (w 0x1ed40c187c702a2 0x25e03481d90f06 0x51404b8e690f99 0x164c2ce85a10f86) (w 0x37142458bf3094a 0x138426e8daf08c6 0x1bc00b8a650272 0x275c4f3801a80df)) (q (w 0x1bc00b840f1112 0x5c2cc8138802f 0x6e1bd801780de 0x37b467085430409) (w 0xb5c28187bb02d2 0x25042d087b50306 0x1ce43a0868f0df2 0x1f0c4ca85170e86)))))) (q (q (q (q (q (w 0x5442c987c70036 0x118c3e283c709c2 0x1f2c23c878305a2 0x5c03488d314ca) (w 0x5c1e3859909ba 0x158c22187c2802f 0x1f1c1fc85d70a56 0x2cec67186190c3a)) (q (w 0x12c427180d90f96 0xb043e687c9002e 0xaac04686068037 0x1d4c3a786a310d2) (w 0x1f1c22f8af101a6 0x12c431c859106e2 0x17643e28069002e 0x60c3da406f8f9a))) (q (q (w 0xd7c4c88595011b 0x1a41c6845901a6 0x1f0c00b84bb13ce 0x3160b48c78812f) (w 0xd240c182090f76 0x16dc2ca82190f6a 0x1a3c39c86070a2a 0x1cc43ab85610d76)) (q (w 0x25c1fc8c410886 0x12c431c83eb0f8e 0x279c271815100d2 0x12f43e685d90976) (w 0x1f143e184e9002e 0x12e41ae84bd00de 0x1be00b84bb13ce 0x1ee4133888b1c05)))) (q (q (q (w 0x110c2eb8619196a 0x104424f80d309d2 0x313c2b187c307f2 0x27d43e3852b1a3e) (w 0x403787cb1676 0x1f3403487c90962 0xd743e2801b09ee 0x12f425d89e70972)) (q (w 0x2564156401b802e 0x1ed43dc818304ce 0x1f0c069859b0636 0x17f42958c4f053a) (w 0x18741fc849f0bae 0x3643e58ce30c32 0x1a43e484bd09c6 0x12e425d835d13ce))) (q (q (w 0x1be160801b002e 0x60c1558ad71271 0x1a8c37c859b0f6a 0x145c30387430e72) (w 0x165c3e1858f0f8e 0x12ec4f380690c72 0x1f342ec806f0036 0x25e3e48017097a)) (q (w 0x60c10580c50655 0x8a450140c580d2 0x157c0b485610ece 0x31444a81bb0f76) (w 0x1a7c47688e90d66 0x166c3da81830556 0x1f0c27a849d01a6 0x1f1c2958d1f189e))))) (q (q (q (q (w 0x25c3e58b3b13ea 0x1a425884e302a2 0xd744f384bd0f9a 0x6c00b84b90976) (w 0xfac3f5401b80de 0x1fb43f987ef0fd2 0x3bc0b387bb059a 0x104424e83ed0042)) (q (w 0xd741b689cd08b2 0x279c271859d0b32 0x12f425880010b26 0x6c00b84b90976) (w 0x1fac50087ce80df 0x1fbc3f8879d0fd2 0x25e00087ed0fe6 0x1f7419b8e0f121d))) (q (q (w 0x431c88610f62 0x1eac4ad87fe818b 0x1f340e9856310a2 0x18642eb831d12f6) (w 0x1f4c28a8097018a 0x41443387bb072e 0x84077816502ce 0x16742d083ed00ee)) (q (w 0xfe4208849d093e 0xdb44e6859908b2 0x12c4000859306ba 0x6c1ee84bf097a) (w 0x12e44f284e302a2 0x1bc04bc0170976 0x34d400b406f8582 0x21b41908f02818b)))) (q (q (q (w 0xd240b986b3050e 0xe5c3e986010a72 0x41443387bb012e 0x3bc0b28167020e) (w 0x16841f680770042 0x1164208849d093e 0x16641ae836d139a 0x431c85930b3a)) (q (w 0x1bc1ee84b90976 0x6c06284e302a2 0x41c66b401b802e 0x30b454580bb19c6) (w 0x2cbc4f3838d0002 0x12e425d835d097a 0x32ec037c017081e 0x27ac30340978036))) (q (q (w 0x1be435187390552 0x36428b8a730e02 0x1ed2062c0690c72 0x26440c180ff940e) (w 0x3143e58ce30582 0x1bc27380970f8e 0x1a41c680d3165e 0x218c1b887c306be)) (q (w 0x12e425d835d13ce 0x6e00d840f002e 0x23f431385631815 0xb443e286090e76) (w 0x118c24187830b32 0x1f3403484b10c72 0x5c25d8139097a 0x12fc3cd406f8036))))))) (q (q (q (q (q (q (w 0x6c0c54097802e 0x41606c84e2818b 0x1f1439d856315dd 0x1f0c28b85990c0e) (w 0x1f3409c84b10c72 0x1f1c00b84bd115a 0x314082859d0036 0x4e425e88ad00de)) (q (w 0x1920a2c01b002e 0x74c10c85a1069a 0x12fc25886190bae 0x138c0a8852b0a2a) (w 0x27d42cc87c50ac6 0x1b5459d87c70272 0x12ec1ae81450f96 0x12f400d87cd0972))) (q (q (w 0x318c5014065802e 0x5a40b38ded03b2 0x1ed46f881830f76 0x158c03282c10b42) (w 0x5443e185990f8a 0x27d427187c70a56 0x5143e586d51676 0x1f3403484bf0962)) (q (w 0x12ec1ae8139097a 0x19600d80170972 0xb4408284830f05 0x41603480170976) (w 0x13cc4ca864b0ba1 0x164c3e3859d0f86 0x1bc0ec85990bae 0x4e403484630906)))) (q (q (q (w 0x41403280170976 0x374a037c01b0f96 0x6a467041058036 0x24e437c871b09c6) (w 0xd7c2d087b50306 0x1f1c3e1813900d2 0x60c39f41458036 0x1dc27187b50352)) (q (w 0x12740a283ed0b42 0x1f0c27985171516 0x18e43e28563020a 0x12f43e680690972) (w 0x1f2c0328139002e 0x6c06287c700de 0x1be00d81390b32 0x7642d0808d0555))) (q (q (w 0x1a8c51a87bb167e 0x175c31387530d76 0x18e430e86150582 0x12f43e680690962) (w 0x1f0c2718151012e 0x12ec03786d50b3a 0x23600d8139002e 0x49a04bc6871405)) (q (w 0x138c062cded044e 0x1bc2c987c70daa 0x16843da80170976 0xfb2082c01b0272) (w 0x1dc2e78127893a 0x4140e980970bae 0xe3c2d087b50306 0x158c279808d0a2a))))) (q (q (q (q (w 0x12c43e285930f8e 0x1f0c25e87cd00d2 0x19403786d50b3a 0x5c25c84bb06ba) (w 0x4e42cc801b0272 0x19618b801b8036 0x1f1c2ce83eb0f85 0x1f2c25887c500ca)) (q (w 0x46c47087cd0f92 0x6c00b88d3078e 0x1bc00d819280df 0x2361b688e080df) (w 0xa9a04bc63912c1 0x37b412d85ad13fe 0x1eec2eb81690ba2 0x54406c82eb012e))) (q (q (w 0x1bc00b84b10c72 0x1a40c187cb0a2e 0x31fa037c7c70ac6 0x1e0c16888b109b2) (w 0x1bc271846308f2 0x1a446986390ac6 0x6c3e587c70a2e 0x1e0c6f6865880df)) (q (w 0x22543dd8a4502d2 0x36415588ed0d66 0x273427180d302a2 0x1bc3e688e108ea) (w 0x1f0c27987b50306 0x1943e3859d0b42 0x1f2c03483c7002e 0x166400d87c511a6)))) (q (q (q (w 0x1a62032c01b078e 0x314104406f9b7a 0x25e3e380690306 0xc6c18c8b2917b1) (w 0x34c12d83ad08b6 0x225415582a70f76 0x141428a861d0582 0x1dc1f6835f06f2)) (q (w 0x1a3c35186f9012e 0x1d4c3a483cf0d76 0x10d40c1862706ba 0x1f0c3da85630bae) (w 0x16742d087c70d32 0x12c431c87c50b26 0x138c0a88069078e 0x1f3403288d308ee))) (q (q (w 0x166400d801711c2 0x332a034c01b078e 0x25e0ae81070cf6 0x3161f685990779) (w 0x25c07780030042 0xdb45c48ba3139a 0x4271806906ae 0x19423b83c7002e)) (q (w 0x1fb2000c01b11a6 0x1034519401797a6 0x11a43c5401b86b6 0x28c0f9807480cb) (w 0xcdc4e24069813a 0x41661d886281b3 0x40408180c70061 0x288432d85d08063)))))) (q (q (q (q (q (w 0x102446e40c78c32 0x23c2080c477155a 0x443941038b96 0x4e63c487e28237) (w 0x516321863d10b5 0x2b420c5c3cf076d 0x18fc4dd41938002 0x1f143cd87c70ac6)) (q (w 0x66e00087c10f7a 0x21620d4cc790f69 0x1f1a0d7c63d0c7e 0x316c3e041b99926) (w 0x31d20f9c3f903a7 0x444b421d82be 0x9360008b228453 0x1d12128ca991681))) (q (q (w 0x2ed2129c4d70002 0x3b640e2863d065e 0x208441488270f46 0xcbc35642758002) (w 0x1e7214cc001023a 0x43d8878114e2 0xa661cf8298856f 0x20f43d385630e95)) (q (w 0x271216bc001035e 0x1d242a684d70616 0x225c43989a30dda 0x42b1863f1c32) (w 0x3b5c55e42eb873e 0x251c3cd430b8002 0x125c377865f0f8a 0x2e6c2c88a5f07f2)))) (q (q (q (w 0x16543da84b11996 0x163c3e687c10002 0x19044bc8766862f 0x1f143dd81c50652) (w 0x5840af87bd0f9a 0x165427187b502a2 0x1d1a18bc3170b1e 0x92c667432b87f2)) (q (w 0x16440f98a5e86ab 0x40c18c8486f3 0xde6258837886f7 0x13cc0e984731649) (w 0x2a9c5678ef0872b 0x14c45a943ad848a 0x20241948f12876f 0x1eb417587aa878f))) (q (q (w 0x1f1c17587c487b3 0x12c451f88fd078e 0xf6e0008660878f 0xf7e197811d0615) (w 0xc2a1f1c3170f8d 0x1e84185c3291736 0xc5c0d784b107be 0x2f8c1c1856c87d7)) (q (w 0x178c2f087bb1642 0x1aec258862d0c56 0x451f88fd0c76 0xfbe19487ba8707) (w 0x6bc1f183eb0706 0x1e6a1c1c7cb062e 0xc5c0d784b107be 0xfd6209828287d7))))) (q (q (q (q (w 0x1f041c18c0307d5 0x133468286148707 0xc5c1e343eb8992 0x2a121e3c5970002) (w 0x332c3d086990652 0x54474144078962 0x1eec1608b410813 0x1aec31585d70c32)) (q (w 0x451f88fd0c76 0x12c41ef840707de 0xf1c0008a3f11fa 0x6621e3c383062e) (w 0xdc42e3861d0b3e 0xfac5f188350a56 0x175405d86e68333 0x1a621f5c45b19c6))) (q (q (w 0x332c5cd88dd11b6 0x204a1f7c0010962 0xf1c203c63f0c82 0x165c0cd43c7862e) (w 0x66e1e38c03062e 0x102e30a850b0b9d 0xfd2208ccd30f8d 0x18642e785d105e6)) (q (w 0x58474143f59542 0x66c60883ee8867 0xf1c60183170706 0x66c31f83e28337) (w 0xc5e20584588337 0x138a0cdc19b0f81 0x66c3e6438382be 0x5160a288608337)))) (q (q (q (w 0xc2c48a83df0f41 0x942185c477122a 0x20343d382dd02aa 0x12c418588410f1e) (w 0x66c23b891508f2 0x9460cd8d990002 0x16440d783df07b1 0x20ec2c882d68617)) (q (w 0x12c42cb82750616 0x66c2cf87b508ee 0x1e8c31e83de84eb 0x38ea16bc81d104e) (w 0x229c3da87ab0ad6 0x178c2f085950b1e 0xb4428b86090f5a 0x1e7415b89a90e72))) (q (q (w 0x21cc3d887a90f02 0x403c83df147e 0x1ec414c8852856f 0x18f42ca858f0292) (w 0xb5c18382b7035e 0x163c2b5883a8293 0x147c28e883d10fa 0x182c4ae85e30bc2)) (q (w 0x1ce41688bdd0c56 0x28fc43987e711fa 0x20e431e832f00f2 0x524420878f0f4e) (w 0x36644f38275077e 0x12c423b847904a2 0x526000819b08c6 0x1ed20cdcaeb0f89))))))))) (q (q (q (q (q (q (q (q (w 0xbdc4fe42519d3e 0xa661cf86e484eb 0x1f3215bc32b1515 0x2641cb41498292) (w 0x2e6c26b87c48133 0x1f040008a3f1222 0x52426784b10f7a 0x2024322882685af)) (q (w 0x2104322880c8617 0x248471588128657 0xb5e48b82d6878f 0x409c8a4d0fc5) (w 0x309405d85d487b3 0x40cd43e388b6 0xd1416e8d268337 0x1e6c3e5832715a2))) (q (q (w 0x125c1fc845b0f76 0x28fc31d89110d76 0x12c40008b9b0876 0xfbe0a484cf122e) (w 0x163c2cd82511079 0x52426787a7064e 0xb5c1f7880d0002 0x446076811084a3)) (q (w 0xd0a128ccdf04a1 0xac406342d7844e 0x13cc5d680970ba2 0x19ec470852b189e) (w 0x9441f7c5e90c2a 0x191c565443d8292 0x1eec3e386ef064e 0x45cd84970f36)))) (q (q (q (w 0x14bc5d681510f82 0x17a430a84b111c2 0x133c1fc867b0582 0x185421e85971a3e) (w 0x9460a482510bd2 0x197c3e281c50625 0x2e6c24b843d8dde 0x96c1fc87c10002)) (q (w 0x164427985d10b9e 0x10fe25885950f6a 0x116c2e980e30505 0x110e470814881c7) (w 0x208a225c1c50e1d 0x213a230c8270c86 0x20f2235c8530c86 0x3ba237c8410c86))) (q (q (w 0x29442e980e30176 0x2e6c51640e388b6 0x1f2a251c7c10002 0x38c1fc84a30c86) (w 0x38e78083070f8e 0x173c26cc83509e5 0x84227ac35906ae 0xb94628816915d2)) (q (w 0x18cc660835105ce 0xe7c37586d118be 0x41ab84b10336 0x139c22587b485cf) (w 0xb9a27dc5d11412 0x7145dd87b50b3e 0x13ec12d80090626 0x2e6c0cd86ef0cbe))))) (q (q (q (q (w 0x11ac27a83f908de 0x1e45c8811108c2 0x10fc221813701c6 0x9440c581490962) (w 0x522071c001060e 0x1f0a071c0e3099e 0x7141cf844b160e 0x1a3c36887c50f7a)) (q (w 0x2e6c24b86ef0dd6 0xfe43e0800118f2 0x5a427983e3026f 0x1ed425884e30b22) (w 0x62e18382510b2a 0x9142db81371a3d 0x3634271816902ee 0x16543da818b0b22))) (q (q (w 0x17c431782510962 0xf8a09bc14901c6 0x190c3e3418b89b2 0xfe4251819b8f96) (w 0x62e1ab83070316 0x110c0c5819b00f1 0x17bc12884b1026e 0x133c000814901c6)) (q (w 0x301c27140e38292 0x38e12880e30b1e 0x357a09bca730f85 0x2e6c187418b8c86) (w 0xd74215845885cf 0x13cc1ea852b0a16 0xbcc0bb8b7f197a 0x19ec30a8a2107ea)))) (q (q (q (w 0xc1c12880e30bd2 0x11d447040e38292 0xfd644c881284a3 0x38a21fc7850691) (w 0x35ea071c14904a2 0x92466741499736 0x11ae00087548887 0x245443086451031)) (q (w 0x22fc13e8a6688df 0x332c23783788947 0x13cc0f98a8a86f3 0x12c41bc84310b22) (w 0x139c14c437988de 0x2f6c7768eea89b3 0x1e6a27ac0011d9e 0x1f3227dc78302aa))) (q (q (w 0x13ec3dd44fd982e 0x1f1c52080d889f7 0x142e00087cd0f8a 0x1d1c4d485d71511) (w 0x147e1cf8a3f1e9e 0x1ecc3d187ab0f5a 0x423787bb0a16 0x1ee21bcc3790962)) (q (w 0x11e4271450b81c6 0x14fe2158a8e8a6f 0x13d627a87850689 0xc822a1c46f0f76) (w 0x81c0dd855f0b9a 0x150c0b28c790b1a 0x1aec3478497022a 0x12c451f863b1222)))))) (q (q (q (q (q (w 0xf3c1fc815108de 0x28b22a1c00107aa 0x128c2ad8a13022a 0x1ed423784b10a86) (w 0x41fc84d30b36 0x142c2c784db14be 0x332c1bc85970a7e 0x203c09c895c8a87)) (q (w 0x1aec27a88171026 0x13d6000846f0c76 0x28122a1c54309c5 0x174c5098aaf1dc6) (w 0x9f42518a670ab6 0x150c231847909ea 0x142c2cd87b50b1e 0xde42cb853f09a6))) (q (q (w 0x11e42a143799996 0xde63e0837909f6 0x128e1fc84d90b9d 0x1f2a26cc0010a3d) (w 0x1f340e984f58c7a 0x14f452a85b68a3f 0x13d627a87cc8a7b 0x14fc54583f90a3d)) (q (w 0x332c25885911976 0x5160d781448a3f 0x1f143e384d90f79 0x147c25881450f9a) (w 0x178413841af8f82 0xaac28e8293014e 0x60c53789b910ee 0x1e5442387ed05a2)))) (q (q (q (w 0x18ec351846310b2 0x367c31642718002 0x178c2f08bc50d2e 0x21dc3d485210a46) (w 0x21cc3a4895d14de 0x9c425880570002 0x15e231859b0b72 0x9c60008145152d)) (q (w 0x11e43e580570f99 0xefc071827109c6 0x244269859b0f6a 0x163c29f8001028a) (w 0x6bc2cb83791996 0x16440f988dc80af 0x24666580570962 0x6be3e686410f75))) (q (q (w 0x7ce42186411019 0x3ca2048c1af0121 0x1f12138cd110a62 0x424a87bd073e) (w 0x5dc0dd81f886f3 0x16dc0c185310416 0x1a3c1d687c30f6e 0x13cc60083790dde)) (q (w 0x31e43dc82710f82 0x2442ca81690f6a 0xf541eb88dd07f2 0x40426984e30b22) (w 0x11dc66580e30962 0xe7c664409180ae 0xd1c35988d7092a 0x1ad2080c001066e))))) (q (q (q (q (w 0xfe41a38317158e 0x1d944f08101066e 0x1f34203858d0f7a 0x1e5416587ec8203) (w 0x9c619b8e1d146a 0x18ac1fc85d7062d 0x1ad446b88fd06f2 0x1e6c19b82710d66)) (q (w 0x9c63e684070f76 0x4d418bc05f1125 0x9c413e8b910636 0x1ed43dc810102ca) (w 0x24407184b10b3e 0x40602b847702a2 0x3643da88d11c39 0x20f40f9859f066e))) (q (q (w 0x210c3d3880d1076 0x54404884b10202 0x42038a3e8203 0xc6c482813483e7) (w 0x1a642e587b904e3 0x40446e841308ee 0x24402b8ccb01c6 0xde631f87c68203)) (q (w 0x2442718c070201 0x163c048c05708ee 0x1dd40c1876a8203 0x13660008ac8875b) (w 0x1ee40ef81350635 0x1a642e585c70abe 0x27cc26983d50202 0x165c46e853f0826)))) (q (q (q (w 0x332c02b84770122 0x9e464a405781c6 0x40671a8cd68123 0x1a3228ecb131749) (w 0x24418d451f8002 0xfe453f4091863a 0x117c1fc8ad28a47 0x28422a1c00108b6)) (q (w 0x39122a6c19701da 0x17e4498ac100be 0x12c42c8846f0729 0x2fec6e0831a872b) (w 0x320c30a815d1582 0x11dc5f1852f09c6 0x15c1ca850b099a 0xe562c884f308e6))) (q (q (w 0x16442798473056d 0x1ffc40388050c7a 0xade07184b10fee 0x326414d85370605) (w 0x5841a8834f0496 0x164427985699aba 0x15c1ca8595056e 0x15ee23b8c02856f)) (q (w 0xade1ca8057056e 0x164427985950ad1 0xe5407182b70ff6 0x15c1ca857b00ae) (w 0x189c0528e3e856f 0x25044d187490532 0x125419a86eb11ae 0x42b1839f07b6))))))) (q (q (q (q (q (q (w 0x13346cc8834814b 0x201405283f90992 0x1ffc40387f51002 0x11bc27c84b10fee) (w 0x81c443843e814b 0x31e412d81bb07b2 0x57c18d831d0b1a 0x138c0a8814702ba)) (q (w 0x34c2cf87b508de 0x36645f1837108be 0xe542a6805e872b 0x2c4c722851c872b) (w 0x38c1ca80a487b3 0x662052c2b700ae 0x66626484cd08ee 0x1f343e282990f8d))) (q (q (w 0x15c0cc80a4872b 0x366427140a58f82 0x15c05281610333 0x51425881d2814b) (w 0x13cc2398a8b07f2 0x313a1edc2b7014a 0x186430a88b70562 0x1d2431385d70ba2)) (q (w 0xfe4209849511ae 0x12c423b8be307d6 0xe7c2b1863f0002 0x1fdc3ff88071002) (w 0x42c62743eb89e6 0x186430a825b0582 0x1d6c2eb88cf0ba2 0x42e00087e51486)))) (q (q (q (w 0x23542d181db1425 0x42c08880510012 0x13cc4148ef3080e 0x125c48881f28217) (w 0x31c2e5831b022a 0xdcc52880e707f2 0x12c400084f307b2 0x31e23b8be3099a)) (q (w 0x116c671825b1471 0x1d6c1fc88cf0baa 0x31c42a87f30e8e 0x11dc5f184f30962) (w 0x2f8c08585a30002 0xf6c07183eb08ee 0x12c402b82b7014a 0x101c63d8818818f))) (q (q (w 0x7ce088805e8217 0x2f8c0f9810b018d 0x38c1ed83eb08ee 0x31e02b82b7014a) (w 0x5841a886930b45 0xadc1f58c01018e 0x13cc1ed80e300ae 0x320c04840c7814a)) (q (w 0x2f8c7a785d7143e 0x11cc25884cd08ee 0xadc41e863f1076 0x1fec05284f31086) (w 0x15c1ed80e3018e 0xadc05285a30002 0x292063c59b014b 0x56c00b410b8b1e))))) (q (q (q (q (w 0x21cc3598eed087e 0x1f1c66f8001044e 0x283a0f9c7cb028a 0x36640f942b7859a) (w 0xe84055812283e7 0x34c24a8497055a 0xd9c22c845f07f2 0x1f8c0c1893906be)) (q (w 0x2024409880f102e 0x244446786fd03e6 0x4f42588a3f0eb6 0x1ed40008d99028a) (w 0x31c085859701c6 0x36646018057014a 0x235438e40ab80ae 0x36645f18b910222))) (q (q (w 0x29402b80ab0b2e 0x233c5f340ab8a16 0x42e000875b018f 0x38ca091cc79040d) (w 0x335a09ec42b086a 0x2fec18d855b0206 0x11dc0a3815d063a 0x294055850b1d06)) (q (w 0x874741410380ae 0x2943fb858f1002 0x17c07180ab00ae 0x11dc5f181030222) (w 0x1fb202bc0ab00ae 0x1f0202fc8470306 0x43ad405780ae 0x74c68b810a814b)))) (q (q (q (w 0x16543da84b109e6 0x16443dd87cb059a 0x74a055c7b7122e 0x94441a83f9078e) (w 0x2ac26384cb0962 0x34c58840e380ae 0x18ec1c685d50d46 0x4258874707f2)) (q (w 0x1eec27982cd0f8a 0x2ada081c3c70f96 0x4042ea410b8002 0x132c08187c083e7) (w 0x15c07187bd0156 0x145c15b40ab8f6e 0x225435b87c30306 0xf1c3e387cb059a))) (q (q (w 0x165c2c7859b0f6a 0x2ae3db87bb0156 0x38e3cd81570ecd 0x2ac0a8825109c5) (w 0x3b8c00440ab80ae 0x172c18c831b03b6 0x2eec69b41038826 0x238402b421d9982)) (q (w 0xdce771831a856f 0x341c10e80ef0b96 0x164441a845f0826 0xd5c4f3835906e2) (w 0x115c1cf85428743 0xd340da83970f8a 0x2dac2d785b102ee 0x7cc2798e1b0c66)))))) (q (q (q (q (q (w 0x9c42e587c109e6 0x31e40f984130f7a 0x165427187b502ce 0x13cc1ab89e719d2) (w 0x40c0f943c78742 0x59c4924103843a 0x386c1e385a30206 0xd5c4f383a109e6)) (q (w 0x2ac28584b1056e 0x1724319410380ae 0xade2ad85510632 0x28321d0c0011459) (w 0x386c2c787bd1e1e 0x36e42af43c7856e 0xd4412a8f3103ae 0x33a41e381671eb6))) (q (q (w 0xadc2c7859b04a2 0x15c28580ab0206 0x1f12055c057099e 0x11dc1f74103942e) (w 0xade0d88b7484ab 0x95602b82550155 0x3bc2ab8ee3063d 0x3b045d68097197a)) (q (w 0x185468f8c4f0826 0x17a4285847711c2 0x2ac12a899f0b2e 0x3bc627425580ae) (w 0xc7460288e11dc6 0x288417982fb19b6 0xf54238867b0c2a 0x17a428582550c66)))) (q (q (q (w 0x15c26780570156 0x224c0888bd88157 0x14447082511582 0x3a44ab8cc080a3) (w 0x144422f85c71672 0x23841288371106a 0x132c02884f31976 0x142c055813d00ae)) (q (w 0x95618b8ac08223 0x15c028855b1125 0x446055850b0222 0x13cc2878a2308b9) (w 0xc64650805104a2 0x142c055825504fa 0x165c76f405180ae 0x9f418c81dd0b1e))) (q (q (w 0x15c088850b00a2 0x95400440518156 0x17a471984130a9a 0x19ec55782ba8223) (w 0x4442798b5f1c0a 0x17a4638827d1c66 0x15c05580510a16 0x297c29f8cfa80a3)) (q (w 0x263c364405780a2 0x347415f40ab8c62 0x94600084468223 0x125a18bc0010931) (w 0x424a43718002 0xf66000844c878f 0x11221edc001089d 0x424d43eb8002))))) (q (q (q (q (w 0xf9e00083e687df 0x2192203c0010db9 0x4515443f8002 0x11260008a4c888f) (w 0x21da226c001149d 0x431d444f8002 0x11be0008a3e88bb 0x1b6224ac0010eb9)) (q (w 0x452544978002 0x126e0008ad48933 0x321a285c0011555 0x45e3450f8002) (w 0x14fe00088808a3b 0x32aa2a6c0011699 0x452145518002 0x157e00086ae8ab7))) (q (q (w 0x38622b4c0011491 0x472d45838002 0x16be00089b68b0b 0x3a8a2e3c0011cdd) (w 0x462345c98002 0x178600088f48b9b 0x3bb22f7c0011769 0x474f45fd8002)) (q (w 0x186e0008e6a8c0b 0x3d3a313c00112b9 0x479f46318002 0x18ee0008a6e8c73) (w 0x252a03cc00100f1 0x45a7464b8002 0x195e4fb80568003 0x2f0432cc5311771)))) (q (q (q (w 0x16d40b9853105f2 0x198637083d88cb7 0x1eda335ccbb0b9d 0x190440541d983b2) (w 0x16042db4687906e 0x1eda346c34b159e 0xfac37186a30552 0x1b54346868703b2)) (q (w 0x118c160861309c2 0x1a3623b825b0916 0x1a563f986410fc5 0x1a5e4268641101d) (w 0x352a352c92704a1 0x60c3528d530c82 0xd3434386950d2e 0x1a3430b85150b66))) (q (q (w 0x1a1e2c9847708c6 0xba430b85b30399 0x16543da8687035e 0xfe465d85d10b22) (w 0x19ae2438a7d0cd6 0x21fc1f385471d7d 0x2a9c1a646878da2 0x16062c08f2a8d1b)) (q (w 0x29f40d785ed0d19 0x19ae3358611090e 0x1a563b085ed02ed 0x6a2335c66b09b9) (w 0x120426e41a9848e 0x3a3a335c7c90cd6 0x20443d087f5065e 0x162c2db46979032)))))))) (q (q (q (q (w 0x1d822c5c1710362 0x17a426384bd1976 0x11dc67986148d4b 0x7ca352c5e90d4a) (w 0x15ec653840f1976 0x344459f835906ae 0x1a1c34f41f38a5e 0x1edc0c182a912ce)) (q (w 0x1ef43df8d970f8a 0x175412d87c318f2 0x2edc371457b83b2 0x365c3db83db0306) (w 0xfe43df86878f86 0x32ec2c881d90af6 0x16543da85930b1e 0xb046888b3f19d2))) (q (q (w 0x6bc0f9852f0c3a 0x7ce3e4866b0d4a 0xd322bdc1611255 0x15ec26985810c1e) (w 0x1443b08695048a 0x164c65d847313ee 0x1a940d7865903e6 0xd3a0f9c7c90cd6)) (q (w 0x6bc65d87610c22 0x11dc24087c90d4a 0x39d433581f309b6 0x27da0f9c66b03e6) (w 0x16e42da8e751676 0x365c203457b83e6 0x1efc0ec87b91c4e 0x2efc14e87231e6e)))) (q (q (q (w 0x78410c834b0c2e 0x118c2da85810b6e 0xd32203c7b518f2 0x138420386130b66) (w 0x2cdc1e883af1452 0x137424084771636 0x16442ca8d2b0af6 0x7cc2dc85930b1e)) (q (w 0x1f041ff8686875f 0xda432944078f7e 0xe1c7a386c70f86 0x34c1f583db08c6) (w 0x96c3db82e90576 0x2694033806b0192 0x50408c813f061e 0x1ba4337865f11e6))) (q (w 0x12cc197851d0dde 0x1e0c3dc83ff1736 0x1f043b3879b0f9a 0x59c0b081510b6a) (w 0x19e1d781f302d2 0x6b8f7e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,846824135369716858559388114966),(11,1080977172481572918),(12,130868802688602808906743815),(13,8966171583096624423118),(18,16980123805),(24,381130874163315303672878127829024814317585),(25,14765531289),(32,8929210537655454359691),(33,6494010606654292369548),(40,1094496220117393614),(43,69521389070625237620080840),(45,12550529163),(46,490938544106831888),(47,8855473083357954695207),(50,7600743172038122463310),(51,75264524470951187598811223),(52,61661120461090940959932552),(53,75264524565530629742272641),(54,8929291605748087439565),(55,623997044361407791259945992392),(57,66498483964537087903039633),(60,136352395354240),(70,1139532216189706439),(72,1094477525533655194),(75,5050921696969553917388897048010903),(76,70125667436420723291463825),(77,53199119357155448965939336),(82,3440768),(85,37783396492986988307562525),(88,534854176828936409132123234440),(98,8043712773423704948874),(99,15533194368767754649647),(104,32038452888361113923944458),(107,1925198),(108,114852565058373786924490781),(112,1892464),(113,85771571175457),(115,968386083359498375),(121,117659959230615),(122,12618090910408166268998),(127,1859630),(128,7969961829223347151000),(129,128657490829387),(130,73450766923757856256327884),(133,544971292731113504),(134,8929206034601757237383),(136,7932924208295196278922),(139,8634067138824709456011),(141,3383424),(143,1824007880823758854),(144,113813011087375),(145,11142761241211866308650),(147,8154447284910385840270),(155,13208904651218371756102),(156,9150449851754151936057),(157,119859250946183),(158,1094496219781619895),(161,986407629835854027),(162,138555110064257),(164,104580717400719211002290235),(173,10537345169),(177,106114214731921),(182,139103993274583),(183,222104838832168),(191,13208413748962376736809),(194,139103993299159),(196,10847144907794660253719),(197,1116971881083052111),(201,9150404786065225777184),(202,75264635363083714307678375),(204,121510464585885),(205,16644964481),(212,8892258482369699618831),(214,69521315270132644193656966),(215,16913006721),(220,16107307087),(228,13355924648406880313355),(229,17531343052985563827470346),(230,136902151168176),(233,8634058124473125273682),(236,117659959230487),(249,136905371951218),(251,138554573168781),(262,56524071293059089365827752),(264,41210936217154975942936805364668170374),(270,626472622282310626644432699544),(272,13208765039629923311714),(276,3506304),(285,98967926202513),(294,562985691509030944),(296,1540279456911474758),(297,4722848418613416288282),(298,133603213631627),(299,1080969475564880016),(300,8634112159971199967296),(302,17833685210871661313736710),(311,102816619380883),(312,981887535050621074),(314,869290946692645017),(324,1103514962096447634),(328,8080624277618901082254),(331,297140974715081595626671513649),(332,109412398870107956041179215),(345,1139547610493149365),(347,76473745663680668939722921),(361,96718788228419618550841369),(363,96718788444595699669467183),(367,1892398),(371,11585257889863274291250),(373,37783101309053563839307835),(376,12953493657),(378,1121529912375025817),(382,136901614207129),(384,1116998273120780461),(388,60487216347533177735584826015986638892),(389,1117005970171502670),(395,1558296054712582170),(405,1117012567241269338),(426,1121528811319795872),(439,76171477315281164759916679),(440,1558296054712647706),(441,981887535050621063),(443,1040450275608486038),(444,16107184253),(445,4722830383870988599310),(446,977398780709625990),(449,14496800913),(454,995413729243398294),(457,7121285486749355933850),(458,109417084915129649931706447),(461,27506161805062804009533446),(464,576511335945879578),(470,8486322008206566809616),(471,1121528813064822913),(475,1121528812863414441),(477,8634062630277010899082),(481,1630361895557636173),(483,1558296054712647754),(486,198465338834984),(492,1540279456911376406),(493,1540278906820018198),(495,73446966471072129072193565),(497,73450582442805770187129014),(499,1504245711217672206),(500,16980304032),(501,1540279456911474710),(503,1558295504352788506),(505,911198831170329092483483123760),(506,8855301932278463569979),(507,378345254753468432),(515,4665494015382144850967110854500374),(516,16711393313),(517,75264635376620353927921863),(520,131957099831405),(537,16711688349),(542,12803094261906182365210),(543,562985690770702365),(545,1121502421430042769),(547,563016481593032760),(548,576491542320398358),(549,264948790484262719457119920175),(550,4722911466257004249113),(551,576527280542253112),(558,3539072),(560,1117024662808698958),(565,576496490458251296),(567,3408000),(568,136903762043084),(569,133605831188693),(574,100063276130355),(577,14564294809),(578,136903761952921),(582,9298280542513307295960),(586,3473536),(587,38690090862199362336251929),(588,576493191252230170),(589,7708172398800220013494626989596701),(592,995407130629849244),(593,7342836464707931695615793362001999),(595,990912320115400731),(598,8670960626972128403595),(602,114852675792889122365546525),(608,139103053766856),(618,9187568539678377894089),(619,12765628834750780792858),(620,576529479565541436),(626,136903962894489),(629,61479310120983581885907971940762877992),(630,85772108693537),(632,9335174031210683621558),(634,16913465473),(637,105563586494497),(638,138548934615101),(645,38690238400125353480118301),(647,562985691509047338),(654,12765561280206010277917),(655,2482304),(657,972895727079022663),(658,36271648864101102483046444),(667,14429716633),(670,74962293209710013011329184),(671,4722884455657577693222),(673,534855082268526168386226962446),(678,576524531696156754),(680,4722659249284238802973),(684,130305953980587),(685,576529479565672540),(687,563016481593065532),(692,576493741612089370),(694,37783101318056363772248104),(695,792356889777898340815177252893),(696,37480722275684918531293224),(705,28455182449),(706,63145347830456800377835441619514777626),(707,76171182140358783877128334),(709,76171219020335036996460713),(710,1080969473349263407),(727,4722848401019082522671),(730,139104932995265),(739,4612194960923368480800),(740,4722884455657577725994),(742,576487143736950822),(752,4722830383871055749134),(754,747805852612901954708832616486),(755,921139219441970303187357696050),(759,576493741612023834),(764,1139547061408899245),(766,4464621008333423632416),(770,508942496047685664),(781,4722884429816101527578),(787,4722911480553876947000),(792,4722929496602325114972),(796,846820508149126327687409426454),(797,576527279736946744),(804,213856219643910),(805,4722659247634904252433),(806,213308745809960),(807,34456525915544702910005266),(808,222652312666118),(809,224851335921670),(810,224853617901608),(811,8486497688185728516296),(813,1121529364297031849),(814,2810167),(815,3547451),(816,1932092624492609558),(817,216057524879400),(820,3514649),(822,100615582834826),(824,181972664418344),(825,220455571390504),(826,3187043),(827,179773641162792),(828,162181455118376),(829,1139547611231617208),(830,164380478373928),(831,1094495670428688586),(832,218258695880776),(833,8929061901822569136274),(834,164378196393990),(835,569514684465991780937687752726),(838,132504104665268),(839,3547439),(840,3186995),(841,106114953126063),(843,6369300608055669179713394143805487),(844,9187577558973267247304),(845,2434173912501107104681488659439663),(846,1914089222441615402),(849,3547447),(850,1139547611231822045),(852,34760233245086644238106650),(861,3547457),(862,11806479192865622130736),(863,3099395317538511470598),(864,2332704912893443004169322554933273),(865,1824024375511933004),(866,14497194187),(867,224306009833544),(869,1842034374364004401),(872,3481935),(873,4722776353871411855374),(874,16711885004),(875,3187027),(879,284758853980834210783664201807),(880,3514711),(882,13356005721448725102666),(886,3514715),(888,1099011915446534354),(889,7627097171416228316220263823319101),(891,16979853469),(894,3449191),(895,8486484144393913065499),(898,8633913996085943459883),(901,1094495120404332698),(908,1310813),(913,134702725243050),(916,9150639008432972570679),(923,96718788228419618752167965),(926,842273747645841542),(931,4722848418613416312911),(934,139104932995244),(940,7121235938905775284366),(943,38689869442725882091987023),(944,9003105606939157643476),(948,864786795631353905),(951,7600923328665922953231),(962,1116992773347090489),(978,72544183234991230370684975),(983,73450914547251691101208776),(1000,599232494425719926745372942378),(1001,783705505234690097),(1002,73450729886136376067539078),(1005,8929174493463661822102),(1020,1974318),(1025,16108019856),(1070,106115154411680),(1076,3449209),(1080,13872496542763753201752),(1082,38690090808156164995727385),(1086,3099395317540793450536),(1087,3481959),(1090,136353804386393),(1094,132504104657056),(1095,11142297321521979711530),(1097,133603213631658),(1098,11806425149669892284448),(1102,11142315338119512449038),(1103,11142671185715952746510),(1104,1094477525801844870),(1105,6368958884011645846577117779017768),(1106,11437526296992653131814),(1109,8486466127797655748697),(1111,109962371203209),(1116,139104596893867),(1119,1099011914909311159),(1120,1121523864993988761),(1121,1139547611231568050),(1122,106115288629401),(1123,13490192537),(1124,16711418009),(1126,1085473625417785504),(1127,3449143),(1130,102814874558598),(1132,3416379),(1135,16979853465),(1136,16980353224),(1137,990912328437964954),(1138,1139531116141191322),(1139,16980336800),(1140,3481903),(1142,3383607),(1144,9187577560622870315190),(1145,3449175),(1148,106114617548960),(1150,3416445),(1151,9187573042176412975271),(1152,1121496924475826326),(1153,869297544769192109),(1155,102816283771014),(1156,842269349062525062),(1157,113812339245120),(1158,1139547611231699122),(1160,3416411),(1161,2842967),(1163,16644571265),(1164,16980312264),(1165,1139547611097399480),(1166,1117010363989803073),(1167,1139547611231748312),(1173,132504104575136),(1174,12953518233),(1175,12953510041),(1176,990912328639307915),(1177,8929260079443331440723),(1178,1134992872366907451),(1179,8486340029205837258813),(1180,13208413754460270542886),(1181,128650578813027),(1182,133056611278947),(1183,102816619602090),(1184,3481969),(1188,1116994424628682904),(1190,3449203),(1193,8486484158686758821927),(1195,1116998273120706712),(1199,102816753819802),(1201,98967926169768),(1202,16926990841658739207225358),(1204,5679292589441038684265956960772106),(1205,1918659564040838266886),(1206,32340684347767820887670790),(1207,138555109056627),(1208,3416435),(1209,8486331036855090684078),(1210,11142315338119445266446),(1211,1630414672786972770),(1214,616559428347343398083389521968),(1215,13651153631026661179442),(1216,32644945066125572801159182),(1219,9187564034427402395801),(1220,83571004350519),(1221,11585073224686030372890),(1222,13208332681418425950255),(1223,3121467),(1225,96718529974000387191210001),(1227,16980344949),(1228,105561236906039),(1230,1117027414004408500),(1231,9335174031210683580598),(1233,3481963),(1234,11585073225236054728730),(1235,109411771653779054783848495),(1236,3416427),(1237,284758853980834193189330411567),(1238,16980476021),(1239,1103514963975757970),(1242,16980344941),(1244,11437765008663691845682),(1247,108208048306936699987705926),(1248,1080959577744744497),(1249,1139543762806513837),(1250,14020088508102268911676),(1251,14765695187),(1252,1139547609419391129),(1254,118211393167510),(1255,14497259731),(1256,1745107),(1259,129207314825421),(1260,7084252354570109820987),(1261,9335169523209788121261),(1262,113813010833543),(1263,972895731106144403),(1265,69520134534379144305860742),(1267,14564384972),(1271,14765711564),(1273,121510196502728),(1274,9298280542513307254996),(1275,14832853192),(1277,930969599781064652067789275161),(1282,8486326530506415587462),(1283,1859759),(1286,9150454355355659141272),(1288,1094477526070509718),(1290,1925166),(1292,1094495120471548054),(1294,16980541659),(1296,136905573990569),(1298,120410617782426),(1299,1094498968359362743),(1300,14765531281),(1303,1053945129088696492),(1304,136903627784342),(1305,8634067138824709456076),(1306,11806479192865420607517),(1309,842273746907775115),(1310,1035925232752582790),(1314,16980123801),(1315,14496768145),(1320,118761685926023),(1321,116011027546259),(1323,6494015102006911402119),(1325,1802273),(1326,1802329),(1329,9187577558973267239112),(1330,16711909591),(1332,8486331036855090659496),(1333,15906570445),(1334,130306625142984),(1337,13208413754460270772294),(1338,119857236893723),(1339,116010826260627),(1341,1121530463808970968),(1344,1080992019110232231),(1345,828762948696744071),(1347,13208377723464228552774),(1349,9298276039463033012434),(1350,986403780672577675),(1352,842273745968119942),(1353,1085473625149415592),(1354,1310809),(1357,1040450275608510671),(1358,96718234826095207838384153),(1359,101167352135815),(1360,1121530462130938039),(1361,14497259677),(1363,132504104632497),(1364,133605831123122),(1367,119861331779735),(1368,195164521971718),(1369,14765236369),(1370,13758603409),(1372,11843386222601269084216),(1373,299615645461891771489036132384),(1376,133603213631642),(1377,136903896260813),(1382,9187559539076595622088),(1383,136902151184556),(1388,1544798451580813394),(1389,85222285721734),(1390,972895731106144394),(1391,1139547609688015048),(1392,940909693458729988909940834361),(1393,12549775387),(1394,3039579),(1398,37480832969660159670714408),(1400,114852565094406983399596124),(1401,8929206035155875692742),(1402,222664862629960),(1403,132504104468625),(1405,8633918500243380732072),(1407,106114953126033),(1408,1085473625417711761),(1410,118207567044679),(1417,102816082534539),(1418,129205166907531),(1419,15200693613226860347424),(1422,1090000317138518221),(1423,14765531293),(1424,96718677800186443045756969),(1427,103367400792108542938767439),(1428,14161502355),(1429,8633918497494803005611),(1430,7708107968796173888456230609363004),(1431,14430052512),(1432,8929264583050610270409),(1433,1666466566462398514),(1434,139104395952333),(1435,599233709292125307270466224332),(1436,1094477526137757862),(1437,9298280542513911234761),(1438,41875732786451682312077987517155360936),(1440,96718788498638895130804256),(1441,11806479192865622065184),(1442,139103993299117),(1443,139104932823221),(1444,1089973926376145066),(1445,1090000867967975594),(1448,1121529912375042229),(1449,1121523865061089449),(1450,1121523315305275561),(1451,1139547611231748280),(1452,1974350),(1455,1094503914618151085),(1456,72842503516234865525325911),(1457,1085497268139040913),(1459,130306826453197),(1460,9335174031209609765079),(1462,1121529911972421813),(1463,73450729886136926427529384),(1464,4206335084795594637352),(1467,1089991520709894349),(1468,9335174029561080512725),(1469,113809252556943),(1470,9187564044322335940742),(1471,139104597401773),(1472,8929215044004330725581),(1473,13651153627726985224245),(1474,139103993299149),(1477,911199133549191296853885198444),(1478,136902151168160),(1479,121510599155912),(1481,1121529913046376658),(1482,1094477525197996179),(1483,1666430276136091730),(1484,102815746121755),(1485,85768014356507),(1486,76473708765688922161709228),(1487,12618090910408166268950),(1489,8966090515553747280019),(1491,1121529362820833482),(1493,1139547609419415733),(1494,16980582560),(1495,9335174027911947329752),(1496,139104530170037),(1497,139104530301109),(1501,1139544862251368625),(1502,12953518129),(1503,1135041812513890484),(1508,74055672631994578025996458),(1509,972895730904776839),(1510,32038674276311596202786826),(1511,102816082509963),(1514,76473745663672971553325268),(1515,1058448728716075162),(1518,114852675792881974466011165),(1519,11806479223652350337056),(1520,1747432393037717551),(1521,14832697501),(1524,1819489987075645487),(1525,16980476117),(1526,120409073991837),(1527,9298276039463033053394),(1529,120960977551507),(1530,133603213615274),(1531,968374537145409671),(1532,869289297358094489),(1533,133603213394067),(1534,76171514204247570341306537),(1535,139102986313901),(1536,1121529913046163637),(1538,12550750355),(1539,131955221340321),(1540,1695790),(1548,124258908258418),(1549,1121523865061097589),(1550,1103514961828012178),(1552,1950085030084952078),(1555,599232500292500697545736077446),(1556,8486470663288824971398),(1558,1094498968963571890),(1559,1094498968963571893),(1560,6125438744705404038538038238920710),(1561,73450582456316567458594962),(1564,32644945066119525420056590),(1566,599232499111764944048062873734),(1567,31131758528153741401669642),(1569,111829918476942290041921591),(1570,1878064824006098994),(1572,11437499272096421175334),(1573,111829881547431942942285874),(1574,132504104665261),(1575,128107534688406),(1577,13577884572536791695408),(1579,96718677547955175890878481),(1582,1080994218401956017),(1584,1089992620221554834),(1586,139102986543277),(1587,8634058074443668545626),(1590,1035947225669755014),(1591,13651113095330943262770),(1593,139104597401805),(1595,79170139185167),(1596,113259361722383),(1598,111834567592453638510764082),(1600,129207314784410),(1604,11807051219843796107296),(1605,13825351697),(1607,8966153571994233585811),(1608,1139547061408858292),(1609,9664602191),(1611,824256600088977543),(1612,9298276039463032791218),(1613,8486466149785069477952),(1614,995415378779332754),(1615,9335169527057608974507),(1616,1139544861848199306),(1617,102816753819818),(1618,833262149740863630),(1622,14430077088),(1623,132504036917312),(1624,111225640025577860217970735),(1626,8929066406522781909138),(1628,139104597450929),(1629,1974499),(1630,139104933011692),(1631,106114953125934),(1632,1139544862251368620),(1633,76473561182699992212930731),(1634,76473413397078220452782240),(1635,869297544567799968),(1637,1135028616763613340),(1638,1135026966354985116),(1642,1139542662825058485),(1643,7969961829223346929810),(1644,6494042137350181625991),(1645,130304208887976),(1646,9187577558973266985127),(1647,1769505),(1648,13577348635934797389872),(1649,1121514518809747640),(1650,132503232192657),(1651,134705611301043),(1652,14497095825),(1654,1121528814205739184),(1655,914332989407846546),(1656,139104932954293),(1658,136902151110825),(1659,16980533461),(1660,139104932995241),(1661,4908912642396202648349303235002568),(1662,1139547611097399477),(1663,13355929156955920621615),(1665,16979435613),(1666,1121524415823773900),(1667,14497095833),(1668,1121502422369714342),(1669,128106997809320),(1671,136349643120727),(1673,842273747377537158),(1674,134704335896755),(1676,1103483076057931942),(1677,16107815056),(1679,8597218685024632193230),(1680,106115221545133),(1681,8929061902373466046630),(1684,13691519129),(1685,16711688345),(1686,1080994218401956011),(1687,14698152093),(1688,121506773573785),(1689,65288783476248604570755208),(1690,121510733488343),(1691,9150454355355390812312),(1692,128657693171867),(1693,9298276039463032750258),(1694,73146875099735434166681735),(1695,102265051635847),(1696,37783211921949165929889821),(1698,13208386729564038815782),(1699,106115154485424),(1701,8486466157489234174016),(1702,1121530461325631671),(1703,108202698242195238399959087),(1704,599232499111769452597506064552),(1706,8892366572059559641222),(1707,101167351849095),(1708,103371053301484930229534799),(1709,106113677533263),(1712,1117005966950203505),(1713,12953329680),(1714,119310636351648),(1716,9003105606939359002838),(1717,113262650990705),(1720,9150675058121249792105),(1721,9150639029324163661929),(1722,133605830647955),(1724,13355924648408021327914),(1725,12766200854575686836250),(1726,56524108186546687029100686),(1727,1121528811319910573),(1728,102816283811987),(1729,1053945129424298158),(1730,69520023853914703256576147),(1731,16980476123),(1732,139104396075227),(1733,139104396075228),(1734,132504104657065),(1735,968375087236792473),(1737,7121285486749557317782),(1738,623996742166819330510323900585),(1739,126457662332999),(1741,12953518225),(1744,842273747646120104),(1745,1135041812513841332),(1747,1974378),(1748,109412029908202684592807978),(1750,16711909580),(1752,13825605745),(1754,106115221545129),(1755,136902151102633),(1756,981896331747737756),(1757,108203325485551235583762502),(1761,113643749955257346237980728),(1762,1121516718302814411),(1763,1099011914909573335),(1765,990912328102273181),(1766,1058466323049701515),(1767,1090000867967713355),(1768,7121285486199533084817),(1770,1094477526137757831),(1771,6899911046515666509959),(1772,788210208870621322),(1773,10403111055),(1774,1094498966681591986),(1777,8154424767462272884882),(1778,1121515614361501830),(1779,9298262511619103187123),(1780,118209782145048),(1782,131951059410991),(1783,120410617364555),(1785,8523238036351483216022),(1788,9187568552321285021865),(1789,132506586898503),(1790,1892458),(1791,9298280542513306992820),(1792,106114684625049),(1793,11437499272096421175318),(1795,102816082665619),(1796,8486430115490425069607),(1797,8486484121854260568154),(1798,128646820257835),(1800,1094495120403939478),(1801,3431472739662302363654),(1802,1094502817254269129),(1806,96718788444595699669393440),(1808,11437247068317056942099),(1815,106114617442449),(1817,1099011913835569335),(1819,124806113878154),(1820,106114483224721),(1822,6863017558368784269427),(1823,37783396502000237560561704),(1824,69521278372144197561409710),(1825,824257699600760999),(1827,63145794043468081231188187460934246448),(1828,6125540256393235927987932551790632),(1829,13208337187768711438383),(1830,1914089222441812010),(1831,1121530463808970936),(1832,136905573728409),(1834,136903962919065),(1836,8966135553199758000274),(1838,14698422429),(1839,73148720008353628869181578),(1840,1121529912375124149),(1841,14765621401),(1842,16979828889),(1844,139104933011676),(1846,1139531664957284528),(1848,891425031574052344718489354278),(1849,129205569593457),(1851,16711901344),(1852,136903896080529),(1853,121510733488281),(1854,136902151151776),(1855,1121502421631434912),(1856,16711778464),(1857,16711418013),(1858,11142099159290017587238),(1859,950361788171845811),(1860,16174817433),(1861,139104932602001),(1862,1089998668676251814),(1864,623997044361407791257462661287),(1865,139104060121269),(1867,626472924366146514227314466984),(1868,9335174029561348587688),(1869,1139547611030438069),(1870,1139544311555612853),(1872,33798608172834084745915700856586253414964740284426),(1874,7261399777570449922909246547361830),(1875,14698127505),(1877,1117027414004433076),(1880,136903963279520),(1881,16980476061),(1882,14765203601),(1883,869293695404605585),(1884,111830250545370408986271794),(1885,134154512908402),(1886,8117409651884519751819),(1887,108202661326189092844003375),(1889,1121515067961442473),(1891,9298262516566905512115),(1892,9335174031209408135340),(1893,599233708074473546525510582444),(1895,9298239962829606625341),(1896,981870491076804751),(1897,981887534513750154),(1898,139104933027954),(1901,53175245572228331539964286925090848782),(1902,1121528813870317752),(1905,119857237680263),(1906,6490995067489639504846907622416416),(1908,134702188298408),(1911,623997043402050974995499638963),(1914,139104060399773),(1915,9003105606937009922230),(1916,1121529913448792245),(1917,108203104088588605979025455),(1918,111834936590322284357967927),(1919,132504104632480),(1920,1139544862251368629),(1921,11142887365099632590862),(1922,8855491099955487432747),(1924,1080963428250927248),(1926,106115154313361),(1927,131954348662863),(1930,9335174031208804188328),(1932,8965959893569615552647),(1933,69521167673662056447795350),(1935,12953198685),(1938,9298212957725321977899),(1942,1139543212446720173),(1943,120407261913233),(1944,8855504605810728960144),(1946,106115221495975),(1947,8486371569801828384942),(1950,7121285486749557293206),(1953,1892430),(1957,1035937327380496551),(1958,8855306450726129352848),(1964,12550594707),(1967,1053939631262097546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573787 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32626e859300ad 0x16d459d861d0a52 0x10ac532411988ee 0x368c53d80c8827f) (w 0x116c59d811905e6 0xebc2da806b08ee 0x1072035c1f30b72 0xebc05e841f027e)) (q (w 0x1ae03581f30b72 0x116459d859106fd 0x7cc2dc85b514a2 0x1efa064c0670f7e) (w 0x1ac03380c908ee 0x15c53240678b26 0x2cec1d785910b26 0x11dc2da81f30b72))) (q (q (w 0x375c7ac80f080af 0x37e46d082bb1a12 0x1c8a035c2e91afe 0x16cc30b858f03c2) (w 0x16e432d8177069a 0x1c0338c4d03e6 0x5841b98067120e 0x185a064c067075e)) (q (w 0x3240bb829d0b66 0x16e432d8c4d069a 0x164c20340c983e6 0xb040ec81f30b22) (w 0x1ac1d787b50192 0x7cc2dc806700ae 0x1f3202bc59502ce 0xbcc5a4406786f2)))) (q (q (q (w 0x2b3c1a640c9869a 0x4fe0bc8e708233 0x32606481d10231 0x43208cc63f0f99) (w 0x11dc271410d8042 0xb8c68c86188283 0x2d541be851286e7 0x3b45e543798a5a)) (q (w 0xe1e14e8cdc86fb 0x393a1d7cc4f0a75 0x3c2203c2e31a32 0x1afa289c003000e) (w 0x812056c423015a 0x3b6a211ce49033e 0x1d22294c6bb0d1e 0x34c4270457b8236))) (q (q (w 0x1aec3a48b2c8b03 0x1904194845d0236 0x184e08d86b28b67 0x54437b46598686) (w 0x19ae0e284988cb7 0x2d2a337c3371c39 0x123c53546958942 0xde60c883788d3f)) (q (w 0x1a9e1f685991a71 0x1f1a356c3ff0741 0x1f2a357c7bb0c8e 0x13a442946b18e9a) (w 0xee61e783b88d73 0x1372364c2090f69 0x1b362c985910cae 0x95e2d0859304ad))))) (q (q (q (q (w 0x147236ccca31691 0x204236ecc4315ca 0x202a371c8530c8a 0x164c35746e7923a) (w 0x1bbe37684d68dd3 0x203c32286d51095 0x1be624089168deb 0x2cda09cc7850271)) (q (w 0x12c41e346fb897a 0x1b6c2b089110c6e 0xe7c59386df07fe 0x1bd437386fb0656) (w 0xc2c23181af13ce 0x2cd2195c6e30dd2 0x164419546db8996 0x1be40d786db0b1e))) (q (q (w 0x6bc36d86d50f92 0x16e40f989168657 0x942195c6af0656 0x142427946db95b2) (w 0x202432388228dbf 0x57c26f46e38dd2 0x2b9462146e7899e 0x1be668f86148deb)) (q (w 0x12f426e470994f6 0x17cc67d84168e1f 0x16dc2ca81a8882f 0x1ac4470857f0a5e) (w 0x180435786e9035e 0x6a619584dd122e 0x6ba388cbaf0b6d 0x1c7619584dd097a)))) (q (q (q (w 0x6bc48b8cf90d5d 0x13a41ff844a8e3f 0x2d243e187bf0f72 0x187408382ef0a86) (w 0x7bc11b816b0f6a 0x164425884cf048e 0x14bc27184dd0e22 0x7cc2dc81a90656)) (q (w 0x1abc0d78175122e 0xcac48c41a9873e 0x1abc6d381a9035e 0x1abc48b81af0e9a) (w 0x1abc67e89168353 0x1fea11bc1af0656 0xbbc3f38b490d36 0x246c3da816b0582))) (q (q (w 0x20ec2ca8ce503de 0x23842c7852f0e22 0x16e430085a5099e 0x164441c84e303e6) (w 0x245c38f823702ee 0x6a40d7832b0d5e 0x6a619584dd0e3a 0x1b8a11bc32b09b9)) (q (w 0x2d22225c1a90b2a 0x1a6c0bb87f703de 0x185416081b10bea 0x1f9422587b51236) (w 0x1c4440486470c8a 0x163c41088e10a5e 0xc2c0f985b9046e 0x207c0d786e30656)))))) (q (q (q (q (q (w 0x5aa225c6e90352 0x18740bb82ef048e 0x133c22583b70566 0x238429784e30e22) (w 0x1b8c374830b046e 0x16440d7832b0352 0x2c5a0d4c1a90dc6 0x22743e241af8236)) (q (w 0x91e0ba874c846f 0x12ba159c3ff07b5 0x184c1a2430b8766 0x17044a680a48657) (w 0x150e0d787ba8897 0xf6470803d0161 0xf7a058c1b30a71 0x18fc41443df8966))) (q (q (w 0x184e37083da8a73 0x8a2322c57b0c51 0x89c0d7469b8352 0x20bc35688508d5f) (w 0x311423746e389ae 0x36d2388c3ff0dd3 0x8341a6471d85ca 0x11aa106cd210e3a)) (q (w 0x1a7424a471d8352 0x1ce26680728d3b 0x3be238fc2c10655 0xbcc1a6472185e6) (w 0x1c9e4d184948e4b 0x19162b1863f0c89 0xa1a395c1d90891 0x1224523472d8186)))) (q (q (q (w 0x3ad439dc8e10e63 0x1abe32386ae8e7f 0x1b623a0cc9f0db1 0x1d0e0f781f5197a) (w 0x193a3a2c0a70c9d 0xf472a464f851e 0x5944e486190be6 0x1d2e57182ac807b)) (q (w 0x1bca3a7cdb702ed 0x18ca379c5d70ac2 0x3a4c64847518e46 0x16060ae85808ea7) (w 0x39c23aac11b0e71 0xb442274757854a 0x393c5df8edc8eb7 0x24ac1aa8e7e8ebb))) (q (q (w 0x1a761cf869c86ab 0xc6c2ea8d751bc5 0x127c06084188ec7 0x163c51747658856) (w 0xfba3b5c27902ea 0x1f143e483ff073e 0xe9a3b8c7bd0f82 0x6c44b147738782)) (q (w 0x17ba3bac351069e 0xe5a3bbc11d064e 0x1c723bdc8e109b6 0x1c7619e8157064e) (w 0x19861b286610451 0x6a22adc5d90ab5 0x33bc2544781869e 0x2f245bf4785894a))))) (q (q (q (q (w 0xcec32647898af2 0x11dc32b43398672 0x8640d7433b94ca 0x1e4666a8b9c8f17) (w 0x76c65280590641 0x1bf423189be8643 0xd9427480a50cc2 0x1e860d4846e8f3b)) (q (w 0x150a393c7270a9d 0x12246b245438352 0x147c10447a789c6 0x13f423547cf82f2) (w 0x1f342a2855a89fb 0x1efc1ff83c70f96 0x244410387c10f92 0x1f1422e846f0d1e))) (q (q (w 0x1eda2a2c4b10352 0x227c16681791672 0x1aec34783430412 0x1e6c3e2833708ba) (w 0x1ed40d487bb0f96 0x16642a2848b0f9a 0x56c797821911be 0x3ad4271848b08f2)) (q (w 0x15162d087b500ee 0x19622adc4f30ec1 0x1eec3e6879b066e 0x86446f85450582) (w 0x31b22a2c1a902b6 0x2741f6859d006a 0x11e424183d70a8a 0x2763d384e31d6a)))) (q (q (q (w 0x92412182f102ed 0x89c102409d813a 0x151631f82288907 0x1012106c2e10419) (w 0x10161ec83db0842 0x1c0978b290775 0x3d7c0e682868843 0x3b4232cc31d0636)) (q (w 0x394407847a7817e 0x299407847d788ee 0x1f765df87d68fb3 0x14ec1ac83911ddd) (w 0x1f7e139827d1bfe 0x31f2225c4e90895 0x1f123f8c7a112e2 0x1f243df87c30f3a))) (q (q (w 0x1634091479d8352 0x207e1de83ec8247 0x167c3cec79d0f79 0x1f22419c5a1105b) (w 0x18642eb88358fe2 0x1a4e349834c906f 0x258c31b81b30ef5 0x196618e86590aaa)) (q (w 0xf440fa85530b11 0xd322a9c637094a 0x200c3ef48518562 0x394076806b17fa) (w 0xac46e8827d0e7a 0x26bc2a9480390a2 0x9ec4018a1d097a 0x394076827d00d6))))))) (q (q (q (q (q (q (w 0xe4a035c8510e7a 0x1ac09a865917fa 0x1a4c4288b8d02c2 0x74139827b04fa) (w 0x1ae158873d0052 0x2f8c55a815f1d61 0x1f3420885ac8727 0x3a0c27d45538f8e)) (q (w 0xd94159465982a2 0x89c41987b48d27 0x125420889410b5a 0x34c3e387bb0f9a) (w 0x1cf403581a901da 0xac413e8dff0a2a 0x132c1de480384e6 0xf4431b4833897a))) (q (q (w 0xfb441984dd0daa 0x319456f48338b46 0x14b4295817711c2 0x132c632452d9d1a) (w 0x20cc2d0879c90a3 0x9cc13e88030a5a 0x3b46ab82b501a6 0x1cf403582b10052)) (q (w 0xee40eb8b4a9007 0x13740bb84bd0c5e 0x18745bc835d0a6a 0x2e121dcc6d50c32) (w 0x2d2a1dcc3b90996 0x346a0fbc1f707a6 0x1f1a0fbc1f7013e 0x1eec27e8833844e)))) (q (q (q (w 0x6ec091839309f6 0x6a422e868f03ee 0x1f7c29a81b30f6a 0x165c2cc83b91bfe) (w 0x7403588030b36 0x9f439e8d5701ca 0x1372091c2730562 0x14d409186d500de)) (q (w 0x16641dc8dff0fbe 0x9cc13e88030b2e 0x238459a41238562 0x7de48d84870daa) (w 0x7dc3ae85930f39 0x3b403581230b1e 0x34c139827d0e7a 0x2bd40b7406b8562))) (q (q (w 0x5f422c847106c2 0xdfc21285df07f2 0x1404281879d0f7a 0x24f42c985c10b8a) (w 0x12544b8887f0b1e 0x16540d487b50f42 0x1f0c0bb81e3189a 0x1f3428a852f0a62)) (q (w 0x9cc12d8dff0eba 0xac4035800301a6 0x1fc2091c27d0f92 0x18cc03085d71696) (w 0x15fc0ea8a3b0b22 0x48c2da874d02e2 0x1ac13e825b0f92 0x11c424280f080c3))))) (q (q (q (q (w 0x7de63787aa8247 0x344a1bfc6391039 0xe4e03580030262 0x347a1dcc42d0839) (w 0x186430e83b90b3e 0xac413e839308ee 0x9ec035800301e2 0x10b649783938f6a)) (q (w 0xac4069827d1059 0x1ed42cd839301d2 0x77c34a4393885a 0x12160ea81f8885b) (w 0x13f64098ecf068d 0x1a5642d82271031 0x1864763892f0fb1 0x9cc03580030fba))) (q (q (w 0x1d76158827d04f6 0x77c2568db91695 0x89c4be85610822 0x1eec3cd87cd066e) (w 0x368c03083930f8e 0xc3ee86191d8e 0x9f413d827300d6 0x3af2256c75d0562)) (q (w 0x3b1c25684390252 0x9f43ee86191bce 0xc158827304f6 0x574067443980d6) (w 0xc7402a814f029a 0x24bc3ce40558252 0x13dc53280f106f2 0x34c13e81df19b6)))) (q (q (q (w 0x10e431b82b10006 0x4a613d827300d6 0x145408d871b18a5 0x24bc30e858d0352) (w 0x29b201ec48b007a 0xf4078847719c6 0x4a418e81310772 0x18dc2f9856100aa)) (q (w 0x9cc13d827d0c6a 0xe4c158806b0006 0x168a01ec43900c2 0x1874317852b085a) (w 0x133c47084870c32 0x1ac13e8439007a 0xe4c0fd82b100c2 0x1563eb8618807b))) (q (q (w 0x2eb2030c6050f8d 0x12f426a412982a2 0x24bc26e80f111c2 0x9ec13e875d1bca) (w 0x53601e806b0006 0x14d41c786a71475 0x166412d883686f3 0x9f4158814d0b3a)) (q (w 0x11541c0414d807a 0x48c1ab83ab07da 0xf4001859d029a 0x1ac02d827b00d6) (w 0x46c38d8552807b 0xbb42988dfe80b7 0xaf46f98e9080d7 0x9f40bb82ed00d6)))))) (q (q (q (q (q (w 0x5da035c03d04e6 0x83472141239b1a 0x8367ac8008829b 0x5dc49f8d8303be) (w 0x10bc20d427b829a 0x1aec44a87c68563 0xe2e1c585248727 0x18721d5c15f1d05)) (q (w 0xf6220dc2ef0916 0x355c353442f81b6 0x2cf451e8f4b0c6e 0xd340b8859d063a) (w 0x16843de443985d2 0xba42ce8f36895b 0x2e3227bc2b500f2 0x149603c80951ac6))) (q (q (w 0x25f22f9c5e91775 0x1e6c3c2832f09b6 0x1d763e387a50822 0x34fc471479d8f72) (w 0x1546a684db155e 0xba43ce8d151542 0x1f340b080bb00f2 0x3c2469185990be6)) (q (w 0x342417481cd0432 0x1ed427b852500f2 0x81202ac079171a 0x73410c851f1c1a) (w 0x15415e81790f6a 0x3c3202ac07905d2 0x1543dc420582d2 0x15625687bd0b32)))) (q (q (q (w 0xd3227bc2e51e69 0x13dc6918b570366 0x200228fc2e502e6 0x35c3e6863f0eba) (w 0x6cc3da86171a2a 0x5840e68db70432 0x13dc15e8d090176 0x13de172851f00aa)) (q (w 0xd3a28fc5391045 0x1540cd82e509ee 0x14960cd805489ef 0x3d342ce8f151aa1) (w 0x13dc10287bd05d2 0x348474c45398a4a 0x13dc29c859b05d2 0x1f1c31f87cd0a4a))) (q (q (w 0x1f1202ac59300aa 0x10f418b44f79302 0x1543de43179736 0x1e431e882680ab) (w 0xf40a682b8887b 0x5361748d211b26 0x53403c85a108c1 0x12f409a414d80aa)) (q (w 0x18dc5608c8f08c3 0x7560ea81f10ea6 0xaf2292c19b00f1 0xba46848539807a) (w 0x7bc21c87bc8c2f 0xf479e834d03ea 0x149430b82e9029a 0x1664517443980aa))))) (q (q (q (q (w 0x53421c89030f7a 0x53602a852505d2 0xaec47f8d811bc9 0x53413e8dd51206) (w 0x15429282e90c2e 0x16446478de4829b 0xaec6eb85951976 0x185c47f85b500d6)) (q (w 0xba402a814d1afe 0x10e46fc827a8873 0x35fc0358dd70576 0x15417485b50c2e) (w 0x361409a406b829a 0x36342168da10636 0x31346c48d8b0aea 0x584035807909ea))) (q (q (w 0x9ee0a6859100aa 0x313413d8d8d15f5 0xd3213dc14d00aa 0x9ee0a6827b047e) (w 0xb840a689c302ed 0x20a213dc27b05ca 0x53413d8593087a 0x9ee0a6888d00d6)) (q (w 0xc6479b81d5145d 0x32ec6c18d3b004a 0x9f42c785910b2a 0x1540a6806b04f6) (w 0x1d8c24f805080ab 0x289c2bf86371582 0x2842035c27d1552 0x3c62015c02b0052)))) (q (q (q (w 0x14443ea40238046 0xafc5608d75140e 0x53613e80051eb2 0xafc28880d709e5) (w 0xa4472c41d584fa 0x8c015827d144e 0x18dc2688ee284f7 0x18441828d3b01ce)) (q (w 0x168c13d837d081e 0x5dc4498b5f19b6 0x2b040a6802b032e 0xa7c51382bf0356) (w 0x39e13e82bb0ba2 0x1540738f430fa9 0x39e25681d516b2 0xac01182911dc5))) (q (q (w 0x18da011c4f3144e 0x34ec2aa8aa90ec6 0x5c41768a2f1c6e 0x224c12a827d02e6) (w 0xc1471b8ddc8057 0x4b472c41ab92ae 0x9f42ce802309e6 0x2d7c3de80ed029a)) (q (w 0xac0d582e302ee 0x375407280ed095a 0x2b0412a8893041a 0x8e02a827d01ce) (w 0x196422e83930f75 0xb0417785930352 0x1543de859d14d2 0x2032015c1710f6a)))))))) (q (q (q (q (q (q (q (w 0x203c40588151896 0x312c3e240e79022 0x203c22588148357 0x2e020eac1a91022) (w 0x5d45a4427b8986 0xb8625e89ee8523 0xb9669682910b11 0x213a182c5390571)) (q (w 0xc121c9c2270b6e 0x3c221cc18f05da 0x3c1221ec415081e 0x424473444b844e) (w 0x1eea084c4bd09ba 0x17a42e744d181c6 0x15e02b81a88a4b 0x6a229cc5950ed5))) (q (q (w 0x16446aa4205840a 0x130e2618b348c2f 0x2d020d6c0050359 0x191c70e46418c82) (w 0x1ce0af80728ea7 0x12d2106c2550419 0xf5403644b58c7a 0x1d7600289e280db)) (q (w 0x19ba08bc931022d 0x18f44fd46478c8e 0x2760b2809c8cdf 0x18c22c5c1b70b15) (w 0x122c04b46318c7e 0x13f60d484fc812f 0xe4a216cb150859 0x183420b43938432)))) (q (q (q (w 0xc60a98030882f 0x54e19e81a9068d 0x3a5a19ec6430c4d 0x5d43a0462785c6) (w 0x105e2f484168c87 0xf6a34ac6950f69 0x145c43a474186be 0x26643db47638306)) (q (w 0x1e766748c768ed7 0x12f451989c70df5 0xb8402a83dd0986 0x13cc03547a58986) (w 0x1541ee85f913b6 0x1eae27a807880d7 0x1f5e03c84bd09e9 0x62c3e347d989c2))) (q (q (w 0x1f7659a8a328317 0x123c1c88f2d0245 0x3a7400d840f09ba 0x163c27987a50fba) (w 0x1f640b3819b0b22 0xf7403c87d70f56 0x2cd44f3401b80aa 0x1406186168723)) (q (w 0x2abc21483910832 0x137403c84f50036 0x118c4f38d588187 0x35e438684dd11e6) (w 0x13d459a87c9127a 0x35e21c8c1c50a82 0x268c10583e709fe 0xc4c35588e90da2))))) (q (q (q (q (w 0x7141c885d504b6 0x4742ca87b500fa 0x1f041cf87c300f2 0x150427980550036) (w 0x8fc6a343918b22 0x36346d08177145e 0x15041c887b900d6 0x369c2c8807909ea)) (q (w 0x5843cd8d630186 0xe7c27b87b88187 0x15842ba87c51b06 0xe463da87c100aa) (w 0xe44319829d12e5 0x1e427a801b0b22 0x1f4553834b0432 0x358c02a823f0f6a))) (q (q (w 0x323c12d8e588723 0x17e43dc831700a2 0x14cc3da817700d6 0x5841ee85b70b2a) (w 0x13cc6a388e10962 0x163c3e2839f0b22 0xe4402a801b0f82 0x6e061807909ea)) (q (w 0x351c00d857f0245 0x3c3c03c84f50722 0x365c49c401b80aa 0x1efc3e587c70f86) (w 0x201431e880680d7 0x217400d892a8187 0x3ae43e5401b8036 0x8140c541238f82)))) (q (q (q (w 0x6e02a801b00f2 0x6c5c68d5b00a9 0x62e0c687b480f3 0x1f1a0c6cb8d0035) (w 0x18fc3d6407980f2 0x19843df42058f66 0x13643e643178f86 0x10a6286861c8723)) (q (w 0x6c174859112e5 0x5a458044f780f2 0x1e411f84f689ff 0x118c23b831689ef) (w 0x34c15a840706e6 0x5dc00d805700aa 0x1e40c6824b048a 0x1f3c15e431789ee))) (q (q (w 0x8fc3da8c79062e 0x13fc02a83dd0432 0x63400d805705d2 0x6e00d81cd00f2) (w 0x102a02acd9704a1 0x6c3db418d8bd6 0x10e40bb41cd8f76 0x104c14085d485d3)) (q (w 0xdce4da89a6862f 0x1f2a203c76b0f95 0x1d54205c7c31b86 0x143635d8ee489ef) (w 0x1d9a299c2cd0c81 0x1eec118c7c70462 0x1e7c19b88068aeb 0xd9412845d5926a)))))) (q (q (q (q (q (w 0x18f63d386a68c2f 0x12ba046c08d08b1 0x1412355c4ab18c2 0x1dc2d583ed06be) (w 0x1c361bd888f0306 0x12a23aac3f907d5 0x29441da845b15b6 0x11aa1dac67f081e)) (q (w 0x794068479f9382 0x346187830d009a 0x7963c182dd0f95 0xb9a3d2c2c11b1e) (w 0x1f52173c79b064e 0x2ad42c447ab9baa 0x13ec26786370b2a 0x1cfc0a8859b1c5e))) (q (q (w 0x15ec06c47ad82e2 0x1f1c3e284b10f36 0x16542cd8eb502b6 0x1eec0d487ad0f9a) (w 0x1caa0adc15104ea 0x1edc03982cb195a 0xc6c548825b016a 0x1eec0d480070f06)) (q (w 0x54471784fb024a 0x11a43304073800a 0x1f0205ac7bf03b2 0x7c05141258d3a) (w 0x1ef200fc08702a2 0x6ec6978411024a 0x7c10b85950b42 0x240438e8309ea)))) (q (q (q (w 0x2c4c3e2815100e6 0xcf43e5401f8f9a 0x113c23186e680e7 0x3a0c2eb87cb05ba) (w 0x6a43dd84cf0c6a 0x1e0c0a8801f1c5e 0x3a0c03987c2803f 0xb2c22480fb0b3e)) (q (w 0x1e0c12d82730f6e 0x1eec0d482410f8e 0x54400f823b047a 0x1cc107831880e7) (w 0x13ea00fc59b003e 0x7e0a8801f1c5e 0x1f14258857b1389 0x16542cd8eb50f8e))) (q (q (w 0x6a439f87cd066e 0x7c717879b0f76 0x56c00f407382a2 0xaa4245840681f7) (w 0x233c699810f01a6 0x1edc00480a5006a 0x96c13982770536 0x49606581a902a2)) (q (w 0x1f043e2869d0959 0xc6418d81bb025a 0x38bc0d48411024a 0x2c4c2cd87cd02a2) (w 0x4962ca801f00e6 0x381c2ca8dd90b0d 0x5dc0e8807103f2 0x54458981250476))))) (q (q (q (q (w 0x1c603980fb0b36 0x118c0728407089d 0xa84089810f0bae 0x235401a87cb0352) (w 0x32c14e829f0636 0x3304717859b1d36 0x32e2ca859b02ea 0x2404380350135)) (q (w 0x32c11d81771c0e 0x3ec03980711626 0x1e0a00fc151003e 0x2ad46564071816a) (w 0x26e26787cc80e7 0x13d205ac23108d5 0x23f43d040cb83e6 0x1f3425887c701b2))) (q (q (w 0x1eec5f1879b11c2 0x3ee00d8dfd0b22 0x43e3dd83370abd 0x128c0e941138036) (w 0x175c4d4859d0f7a 0x1f1c31f863108de 0x12c46fe85970b22 0x23843e689f70f82)) (q (w 0x1ef40dd869c824b 0x1eec5c5859d0db2 0x244424d80d90f72 0x25bc38d87490cbe) (w 0x46c22e846f0bae 0x12c43e284110c62 0x2f8c3cd89f70f82 0x18fc07d81250f92)))) (q (q (q (w 0x3ee47087cd0f8e 0x4960a888c909f5 0x3ea055c2670155 0x24b43c140fb8b2e) (w 0x1edc160840705a2 0xffc24b415b8f96 0x3ee2c880fa83f3 0x1ed42f0859318f1)) (q (w 0x195a11dc219047e 0x3ec26d823d8b26 0xd44127823a8483 0x1efc07d87c30482) (w 0x13d44b7878303f2 0x1edc3e487cb11c2 0x35020fcc9f70f82 0x8ee3cd87bb09f6))) (q (q (w 0x8ec0fc84f70f8d 0x2f8c258878305a2 0x13d43e580fb0f9a 0x1edc3e488e112de) (w 0x1eec160892c83f3 0x157c39c83370c0e 0x8ee3e485170236 0x8ec3e38e89021d)) (q (w 0x1e6c3e684b103f2 0x1f2c07d87c317c6 0x1f24470896f09ea 0x1f3425887cb0226) (w 0x1f245f1879b11c2 0x12c42eb84d8821f 0x1e6c3dd83370352 0x44e47087cd17c6))))))) (q (q (q (q (q (q (w 0x1efa0fcc2ef1ca1 0x1f04231847716c2 0x1f2407d87c313ee 0x1c7c30c423b821e) (w 0x44c0fc84fb0476 0x1eec19b81a9021e 0x1f345f1879b0036 0x166c3e241f991c2)) (q (w 0x1d2430289c50f6a 0x1bc245811b09f6 0x1eec19b81f90f8e 0x1f34258801b0352) (w 0x3ec5f1879b11c2 0x6ec6e741f9821e 0xffc113888f078e 0x298c2cd87bf0f6a))) (q (q (w 0x18b43e285d70ac2 0x1a3c19b80d90c56 0x1d243e485450dda 0x1f1c31f845d0236) (w 0x118c02a40d98f86 0x7643a586ac8483 0x195a13ac7b70f7e 0x60c13a84770b32)) (q (w 0x34ac351859b0f6a 0x7e43db80d90f76 0x126c3dc84b1021e 0x1d243e485450dda) (w 0x197c4fb87c10236 0x1f343e3863f08ba 0x1e6c07d87c311c2 0x2e6462540d997c6)))) (q (q (q (w 0x6ec53187bf0d5a 0x24f4318854b0bae 0x1ee406c87c50822 0x197c4d489710936) (w 0x117423786ed0e92 0x1f1c31f85450236 0x1f344fb87c10962 0x1f245f1879b11c2)) (q (w 0x36608780fb0f86 0x1efc1ff859303a5 0x27dc258823d0f82 0x36411d80fb0f92) (w 0xd520fcc0d90b1e 0x36408781f900ae 0x6a411d84e283f3 0x15ba11ec1f901b2))) (q (q (w 0x8f40a8845d0d76 0x6a43dd81130476 0x1f3408780d903f2 0x3665f1879b11c2) (w 0x1ee46a78b6f0f6d 0x1ed424a83df10fe 0x1b342ca87bd0f7e 0x187428a85310b26)) (q (w 0x1e6c3e689f70f82 0x238406587c317c6 0x36407d84db0b72 0x5dc12287ba821f) (w 0x183c2f68d410b6e 0x1d82089c2c10bae 0x43c2c581130d9a 0x13cc239835d07aa))))) (q (q (q (q (w 0x12c40a884db0b1e 0x1e6c47087cd13ee 0x43e06c80fb17c6 0x27dc1ad858f0ab5) (w 0x3ec087814101b2 0x1eea089c10f1d02 0x17b426c83371dfe 0x12c408781130bae)) (q (w 0x32c5f1879b0f9a 0x43e06c85b911c2 0x164c0288cbb1ad1 0x1ee2089c0d913ee) (w 0x17fc29c81f987be 0x32c0878113086a 0x23843e689f70f82 0x3642dc8be30f36))) (q (q (w 0x146c33a83388197 0x1efc75f8d4f09de 0x1edc2dc87bd00a2 0x166419b87bb0036) (w 0x18ac3e2859b0f6a 0x27dc25885d70c62 0x3ec3e18be30f36 0x125443f811b0e92)) (q (w 0x23843e687c70c7e 0x23c2087c0d90196 0x24e428387cb09ce 0x3902089c2a30306) (w 0x1edc0fc8e33027a 0x27dc3e081fb0226 0x3ec3e18be30f36 0x1f1c31f849510fe)))) (q (q (q (w 0x43c06588e10f9a 0x6ec386411381b2 0xe843da8115063a 0x27cc3db80510b42) (w 0x173c45f876107f2 0x1f0c25884f308e6 0x21fc22e868f01f6 0xf7c3dc810f092a)) (q (w 0x2f8c3cd89f70f82 0x23843e687c70c7e 0x44a065c0d90196 0x1443da87bf1b2e) (w 0x27dc06585990b36 0x8c2065c0d901f6 0x315c5a187b50b2a 0x57c0b087670f76))) (q (q (w 0x1acc0a884b30f36 0x1c43e540fb8236 0x34a4276410f8336 0x3412089c4cb099e) (w 0x2ffc09ec4cb098e 0xffc4d6854c83f3 0x71423e86a88477 0x1ed414887b91736)) (q (w 0x8ec0d480790466 0x1e61ff81ef03ea 0x1e411dc4e90f85 0x23842978bff099e) (w 0x7d465e8bff03f2 0x2ffc25e87c10f8a 0x7e665e87c880f3 0x1efa03cc07903ea)))))) (q (q (q (q (q (w 0x23841c7807915e6 0x12f40fa8cbd098e 0xffc36e407997fe 0x20743fb87a30fca) (w 0x8243ce81a8847b 0x1c0443f868f092a 0xf1a13ac1831a9e 0x20e449987fd0dea)) (q (w 0x8f611e87b704ea 0x212441282750fdd 0x35443df87b5047a 0x397c2cc8af3085a) (w 0x2384295838f0b36 0x18cc1cc85d70c1e 0x86428a80791696 0x12c40f7817102ea))) (q (q (w 0x32f426584c7099e 0x1e65ff84bd03ea 0x150a11ec91307b5 0xb0427181510696) (w 0x1e610c80790c3a 0xdb413ac0511921 0xc04074845f11c2 0x9de25e817512ae)) (q (w 0x7d413b834b09c5 0x9d213bc07917fe 0x74108427582ea 0xdb44e680b1072e) (w 0x5c447082750b3a 0x59c12184bd03ea 0x1e413b8245069e 0x17ec319421197fe)))) (q (q (q (w 0x7d45ff84c700f2 0x26412b427582ea 0x164c1b6859d0162 0x238413a8051195a) (w 0x2ffc25e84cb0422 0x1b441f3409980f2 0xd946dd40b1892a 0x95e2f48a208423)) (q (w 0x9d611486ed0ee1 0x20e4420836514e5 0xc060e285ee84ef 0xce64b889971885) (w 0x1f043e48d970565 0x9dc705883a8567 0x1eea13bc82b107e 0x209205ac1a9016a))) (q (q (w 0xd5640d881d0e22 0xe7c24a89a30a91 0xe5e0d4880d1022 0x1f1c3e58d97026d) (w 0x10d60cd875a826f 0x211a23ec8511b59 0x215c41e884f1896 0x11f475544979062)) (q (w 0xfca23ec63502ea 0x18546b887bf0d5a 0x3b8c3d386a718da 0x125c11385ad0a2a) (w 0x12544a6894101ce 0x12c400d81a9014a 0x16843da81150c5e 0x7c418e831904b6))))) (q (q (q (q (w 0x133c25e859d0ac2 0x115431e43f388fa 0x21441f9838d011a 0xc7418c84c7083a) (w 0x133c25e81f1180a 0xde440f438d88fa 0x1dc30e8d0b071e 0x54444a85290582)) (q (w 0x12f400d81a909c6 0x16843da82270d76 0x96c4a681d5092e 0x234015845d014a) (w 0xf740b8875d0772 0x6a423e84bd0bae 0x18cc2d086d50036 0x16740ba838d1922))) (q (q (w 0xf4015408d90a2 0xe3464885a1011a 0xae2cc83dd02ea 0x15e40eb842d1cbd) (w 0xf623e84bd10a2 0x14c36a80790909 0x74418e813510a2 0x5d464885a31c0e)) (q (w 0xf423e84bd099e 0x1b8c13b408d8056 0x1e8405289110dfa 0x35f415a8f1b032a) (w 0x6a42d187c7042e 0x16408a83190962 0x301420e8ed3063a 0x18bc0fa81f1098e)))) (q (q (q (w 0x12f401e802b011a 0x1ef400d847d099e 0x279c598408d8056 0x96c2eb8354826b) (w 0x45418e831b1172 0x238409a881b0d5a 0x12c4428881d104a 0x2b8c3744195897a)) (q (w 0x12c40fac3ff0d5a 0x11f42eb801b0352 0x94c41742178f7e 0x454356801b0352) (w 0x12c410b88b9063a 0xac01e808d032a 0x1f2423e801b0352 0xdd42968c90832b))) (q (q (w 0x9bc00481f1032e 0x5c40ba831d1476 0x65e23e88e1011a 0x1bb40cb81150ee1) (w 0x12f40ca882b0d36 0x6c23e802b007a 0xf409a88e0807b 0x11f425e8851011a)) (q (w 0x1e467688e0807b 0xf42fc857f0daa 0x118201ec85108fa 0x5340f88637099e) (w 0xf444982551582 0x2360b388c6807b 0x4d61b481870a0d 0xffc5cf89130a39))))))))) (q (q (q (q (q (q (q (q (w 0x1e5c39f877c832b 0x2cea0abc15502ae 0x3a1432641978b72 0x85e16182c917c2) (w 0x70e0e1807f06f5 0x1522129c0dd1c41 0x140a137c3c10796 0x186213bc1a7033e)) (q (w 0x13a43fe42b59dee 0x71444743558ffe 0x6a464d80b086eb 0xde64508bd68163) (w 0x2c21c6c73113ed 0x2c64068811073e 0x35e402683670d7d 0x9bc1c2840307f6))) (q (q (w 0x1d1c27484d707ce 0x12544d186d1073e 0x33d2137c2290dda 0xade5fa8177056e) (w 0xfb21c2c01b0f75 0x5e46a285a712ee 0x7b433883a68773 0xccc3d443a7878a)) (q (w 0xe9c2a584e90846 0x81c2e6804b033e 0x12544d1845d0d1e 0x1b3c3b9419f852a) (w 0x96c2e284010ca6 0x6ec2a381c70632 0x6bc2378971033e 0x67e07187c908d6)))) (q (q (q (w 0x25b418c8401172d 0x13a42e482770376 0x11bc4b8849510fe 0x6bc14a87c30667) (w 0x67c3df87c908d6 0x124409687bf01c6 0x108c19987c8833f 0x6ec0f081e30f7e)) (q (w 0x6bc2358295063a 0x117434787b50546 0x52a199c01b0352 0x52e25f84a90562) (w 0xe64199815109a2 0x6a4151819f0d56 0x16843da859d0016 0xf74011801b070a))) (q (q (w 0xf741c285a10fa6 0x52a005c5990f8a 0xf740118151025a 0x2ddc01a8068833f) (w 0x6c0a8819f09f6 0x2c1ee80230112 0x1ed4160850c80d3 0x16842c982bd08ba)) (q (w 0xd401c88af003a 0x152200ec01b0352 0x268c43f84e9150e 0x1f0c3e287c9092a) (w 0xe61cc801b0352 0xb20cfc9dd0579 0x21fc01c835f0772 0x13a40cf84951346))))) (q (q (q (q (w 0x6a43e187c50f92 0xf74011859d0036 0x7404487c70582 0x6a422e86bb1dca) (w 0x25bc3f8401d8036 0xc1415c825b0f92 0x8c00d859d004e 0x3b94160801d07ba)) (q (w 0x6a422e86bb0f6a 0x52a00ec5a10036 0x164c00e812d02be 0x2c1ee80230b32) (w 0x67a005c069070a 0x2a00ec3ed0052 0x1622005c0050006 0x12f401e86370b26))) (q (q (w 0x8c005827b0b32 0x48c3e6400b87ba 0xe64b7840a804f 0x102401c811314b5) (w 0x5443e487c709a2 0x163408d81af0e72 0x8c1c2801b0352 0x3024160859d07ba)) (q (w 0x74010819e80d3 0x1f0c0d587c0803b 0x25c4091c7bf0227 0x167400d81a908de) (w 0xf7401187c90016 0x52c12d8a9e8297 0x1a62c9859900d2 0xfda0a5c3dd0045)))) (q (q (q (w 0x21c41b183cb0bb6 0x32c207ac0f51962 0x1e54233846500ba 0xcf43e3405d8f1a) (w 0x3d20d5c46905ba 0x6ac3c7879500ba 0x1efc3e487c30f96 0x46c370871b0e72)) (q (w 0xe1400d81a90d36 0xf743da8069012a 0x2e2c9800b0296 0xd40b2809d0145) (w 0x2c01ac0690112 0x3a42005c5a10b3a 0x375c6ea85930056 0x2c21c8a69060a))) (q (q (w 0x17600d86588057 0x6c0d48833035d 0xb042c9838500d3 0xd402e87b50056) (w 0x2e2d0859d0016 0x1ed2015c24d0f99 0x176160803580d2 0xfaa034c2270055)) (q (w 0xbbc54140898dc2 0x5741e784d2812b 0x2e4c0cf84e309ba 0x339c68a82890a4a) (w 0xbbc728848b012a 0x2562ce800501ca 0x1e7c3e683290f71 0x134c29783ab0352)))))) (q (q (q (q (q (w 0x13740a883cf06ba 0xe4207ac61d09c6 0x1ee43e087cd01f6 0xf4c270814f0baa) (w 0x3d424386d5171e 0x4ec00d81a90b42 0x25406785d7070a 0x17b42f4801d000a)) (q (w 0x164c01a40cf8bd6 0x184427181510b42 0x33e1c280cf0582 0x33c2ce85990de1) (w 0x1a6207ac0050832 0x3d41ac84810b26 0x34f2067c0cf0b3a 0x189c01540f5800a))) (q (q (w 0x1f1c691822702e6 0xe142c980350582 0x3542015c7b50b3a 0x63c1608a69070e) (w 0xe142c9802b006a 0x1ee406785a10b3a 0xae04a801b0cb2 0xac01ac47706f9)) (q (w 0x54479784fa8057 0x36b204ac1a9068e 0x2542ea84bd11ca 0x7204acea71a7e) (w 0x13740d782c11b8a 0x2c01581a914b6 0x33e00d8035070a 0x12fc2ea80e3068d)))) (q (q (q (w 0x1aec04a80cf097a 0x6a4015838508ba 0x25601a800b0036 0x175c2d0862b0d29) (w 0x54419582c10c32 0x6a408d874909c6 0x175425880950036 0xac25f8385097a)) (q (w 0x12ec36a80350016 0x25601a800b0056 0x371400e85a100b9 0x25427084dd02a2) (w 0xd4005802b070a 0x2ae444a401d8b26 0x2b02015c2dd08d2 0x9f45138e590182))) (q (q (w 0x1767a5845e806b 0x1ed204ac47919bd 0x9542ea4087810e 0x38e5f78a50819f) (w 0x3ee1a185a90c51 0x18d209dca5304e1 0x52e36a85e90996 0x11c41ae818d08b1)) (q (w 0x1ce0af8072829f 0x372a0c6ce7d0ee9 0xb640d7419f898a 0xf2c2b841ab843e) (w 0xa262ac863684ab 0x10ba158c2d10555 0x77439142b988d2 0x74401e829085b3))))) (q (q (q (q (w 0xd1e0b38d288667 0x17121b1c6250b81 0x1924340826307fa 0x15cc57687130e2a) (w 0x440f581a50b52 0x82c2e683890096 0x21fc22e868f1a8a 0xf142378971092a)) (q (w 0x8720f5c4e90e4e 0x36545b742638036 0x39a409e891e870f 0xe4626784de827b) (w 0xe9e1948ae10c81 0xc7214cc4e90531 0x3bc7718e6119b6 0x32f412b8ba3139a))) (q (q (w 0xee625e801b00a2 0x3b2415a8b7f09e5 0x398400d813d0bd2 0xf162b089a68783) (w 0x135c37589a30c66 0xf3e4cf87c88797 0x99c62481fd0619 0xf9e61687c887a7)) (q (w 0xfce2c483570d3d 0x6c3e1810f0f79 0xd3466085e9118a 0x167c2ca85a10b36) (w 0x39a43b28524821f 0xfdc0b3894887ef 0x281c08781d1063a 0x43e1a8834d0036)))) (q (q (q (w 0x5dc5fa85f11985 0x43c11f82390466 0x8fc2cd8cc0821f 0x361c0cd82748467) (w 0x1efc087816707e6 0x17dc16c823f198a 0xa7418d81150bea 0x168411c81770466)) (q (w 0x7742ca87908467 0x8cc1a680c90db2 0xa42064c10f0036 0x6c08780c903a2) (w 0xd7c11e83708193 0x454771803f0ef6 0x1d02087c4bd0962 0xfc397877b0dc2))) (q (q (w 0x32d412d80050b86 0x1f041ff810f0636 0x5840b484bd03b2 0x32441a6860f05f6) (w 0x1dd40f785d70c6e 0x1f2414888b903e2 0x5c40ba801b0f7e 0x7bc2f48d36807f)) (q (w 0x1eda087c01b1172 0x7be3c187cb086a 0x17a43c187cb08d2 0x13ca119c7bf0bae) (w 0x8cc10e8525027a 0x33dc20c801b09b6 0x87601f810f180a 0xd3c1a887431419))))))) (q (q (q (q (q (q (w 0x34da119c1750036 0x6c31b8e691e62 0x5a410e823982e2 0x876064803f0466) (w 0x51c10e84a10f11 0x8cc0b48239097a 0x324087831d0632 0x21441a3403f807e)) (q (w 0x16d44a48c4c821f 0xfe00d810f007e 0x13c44cf8557056d 0x6c2f48cbd1982) (w 0x1872087c5b5007e 0x33d40d981b109b6 0x2d243ba803f02ee 0x17d410ec10f0036))) (q (q (w 0xd3c0b48f308473 0x8740b9829b069a 0x16d411c86330192 0x10dc05980cc843b) (w 0x33617982a08167 0x6c40d984db0c3d 0x2cc066817719ea 0xc6c18c818d028e)) (q (w 0x2ce01f8239043a 0x18dc0648555145d 0x2d1c087801b1692 0x36b2066c03f0166) (w 0x307400381e10aee 0x18dc5a38b49019a 0x6c08780b30c6a 0x1f0a059c03f0192)))) (q (q (q (w 0x1f1c3e5819b0ec6 0x1efc3da87830f6e 0x33600d80b30192 0x1a843708dfb07b1) (w 0x56c23481830556 0x1e0c3db86b10f86 0x3243df87b503b2 0x33400d80b3007e)) (q (w 0x1e5406d87ec8193 0x43e2c880c8819b 0xffc3c784691081 0x7ba0a3c3d907b6) (w 0xfc66085d7110a 0x165c00d810f0166 0xc543a840b38192 0x163c2d88177145e))) (q (q (w 0x231449640c98496 0x238201fc03f0166 0x11dc5a48e690772 0xfc0128d2b1d36) (w 0x7143dc40b38036 0x11e404c410f8f8a 0x9e40d881770466 0xc641a783510db2)) (q (w 0x6a400d810f007e 0x331c0bb410f8376 0x13841ea853d0496 0x11d40a2892b13ce) (w 0x43c0dd81a908ee 0x63666381a882b7 0x5dc125858b06a5 0x6a40a2892b031a))))) (q (q (q (q (w 0x63655381a8828b 0x43c0d4835300ce 0x135c48886668363 0x1dfc08a851f12d2) (w 0x36c3d983bf0b3a 0x164436a8e39063a 0x5dc3cc88431d06 0x12c4231801b0fe6)) (q (w 0x6a417c82c10916 0x7bc31f80e083df 0x5143df87c5038e 0x6c40dd810f02b6) (w 0xaac476866481c3 0x33402f820512d2 0x6c3f687950ef2 0xefc266818d0352))) (q (q (w 0x1efc23187c5038e 0x43c0ad81450916 0x2bfc0d882c10376 0x121c218835d0352) (w 0x4640dd810f028a 0x121c4fb810f01c2 0xd440dd810f028a 0x6a40a28e7d0352)) (q (w 0x138c270810f0376 0x1b8454a8b9e80bf 0x6438040cd8d42 0x1ec017813506d2) (w 0x9a427f896d0eda 0xab416082c5059e 0x6a406d80cd0556 0x1e0200cc183038a)))) (q (q (q (w 0x6a400c878705f6 0x30c0f98e770ff6 0x1efa00cc1c50ffa 0x16441aa80190282) (w 0x30c31f880103e6 0x43c02f87051e4a 0x1f140e281a90036 0x19c05981a88033)) (q (w 0x7143dc819b0376 0x3241a6402f8f8a 0x14426e405f989a 0x16dc2be89e705c2) (w 0x1b6418181b70b26 0x59c00d834b1946 0x17c0d4803f00ae 0x15c3dc84f5063a))) (q (q (w 0x71400c802f0352 0x660fd81bb0f8a 0x92c1228ee91971 0xa6c553402f8352) (w 0x15c27a405f8352 0xbc02f834f00f7 0x17e033802f8352 0xa141798d9b1e11)) (q (w 0x66c0d4801b0be6 0x30e02f802f03f6 0x34ac23b872d0201 0x2eec14e819b0be6) (w 0x6a400d80c3007e 0x3b2a017c05f005e 0x6a400d82850c86 0x3d64518405f8536)))))) (q (q (q (q (q (w 0xa1c396805f007e 0xa6c0d4801b050a 0x336c05983c080bf 0xbe47348cbd09b6) (w 0x30e0d4819b0167 0x3263e1818312c9 0x16442c98c790f6e 0xa6c0b4805f0186)) (q (w 0x6c1a8834d0582 0x96c00c81fb0352 0x15c033405f805e 0x6a4017835109ea) (w 0x12f4254402f80be 0x30e64c87c880bf 0x3360d4807b06a1 0x92c0bb8e7d0351))) (q (q (w 0x6a4066807b048a 0x270c517407b89ea 0x3860b38302819b 0x6a400d8351069a) (w 0x4660d485b5021f 0x6a45d98a931766 0xb042c88686826b 0xd1c05b82a103b2)) (q (w 0x1efc2e983f90832 0x2ec450e84c700a2 0xbc00d81770be2 0x4d42be857f0352) (w 0x2de03d8b5907ba 0x6a208cc11900f5 0x1f1209ac07b1cda 0x2d6403d8b9b0796)))) (q (q (q (w 0x1e3c16889aa8283 0x1f9c41d88411072 0x1ec2da801b0282 0x1ee20a0c5610352) (w 0xd1c0a08145945e 0x12f4267862f0b22 0x7ec0d481350962 0x1ec2be857f005e)) (q (w 0x46605b87c90232 0x26a43e289a70f81 0x6463c82070d12 0x8642b08b5907ba) (w 0x4d60d48119049e 0x13744f385f70df5 0x30e20a0c4bd143a 0x1fec3b6839f00fa))) (q (q (w 0x5dc0a081350ffe 0x46410c824f145e 0x6a42b0857f0afa 0x1ec017801903f6) (w 0x46605b8b5907ba 0xbc0fd89c30289 0x4d605b807b0352 0x5060d4816915ed)) (q (w 0x24440a2c1490f81 0x86463c82070d12 0x12f42fd8e93069a 0x2fac31980250962) (w 0xf742da80190c6e 0x6a403d814116b2 0x1ee05b8119026a 0x30b42db83c50f81))))) (q (q (q (q (w 0x233c3e482ab03b2 0x1a2434582671352 0x60c63c820b0192 0x1f0c16081b702d2) (w 0x32ec700834d06a2 0x1f1451787b90b22 0x1ec0b8824b0f6e 0x6a400d8b5907ba)) (q (w 0x1ee017801903f6 0xd3403d82f90335 0x4ec4ef40b78352 0x32601f831b04e2) (w 0x22e44a48d870c22 0x6c18c8a2f03e2 0x137208cc1a9004a 0x287414f810f0c22))) (q (q (w 0x43e0d4834d097a 0x1a243e488d91315 0x47474d82070166 0x1edc0cd8ded0f36) (w 0x46408787b90f82 0x6c012816702d2 0x1ec017801903f6 0x2dc0d48351069a)) (q (w 0x2de59583188167 0x12ac31b83d118b9 0x4545cd87c1097a 0x99c2f987c8821f) (w 0x43c18987b70336 0x1ee40d480250036 0x81c34488d900f6 0x2cc05b80190432)))) (q (q (q (w 0x19a059c1fb005e 0x2ce05980b780f6 0xfe427385bd1831 0x243436f8b56821f) (w 0x4ee03d819a826b 0xd7c1ff893d0db5 0xf4413d83ed0f82 0x1efc31b87c30b12)) (q (w 0x175c231847709b6 0x330430e859d0f92 0x2dc0d98c79026a 0xbc1a7834d02d2) (w 0xbe4059807700f6 0x19a05bc13b0352 0x3a640334135975a 0x2de05b813b00f6))) (q (q (w 0x1edc6f687d10f71 0x6c1a682c10232 0x2434695801903f6 0x5a463c859d09e6) (w 0x19c01781a9026a 0x6603d80b30276 0x3cc403c84db0c6d 0x19c09a81690032)) (q (w 0x7ec0d480b702e2 0x3c0200cc13b00f6 0x163c09a402f8be2 0x301c0d440798032) (w 0x1e402b80190b32 0x1e614d834c80af 0x1ee0288e1513ed 0x15c00c858f0335)))))))) (q (q (q (q (q (q (q (w 0x15e1fc80888033 0x1f22059c4b10671 0x643fc40b79186 0x6460441198336) (w 0x4642da87c71916 0x643da88f91ac6 0x36dc74c41358352 0x643da81190b6a)) (q (w 0x1ed208cc1350352 0x11c45d541358e9e 0x1ed42cd81188277 0x34ec3e441198032) (w 0x5262e887c88283 0x1ed42ca811900cd 0xad43e440198032 0x1d1c311854c80cf))) (q (q (w 0xe7c24a89a30a92 0x2e543e441198032 0x1eec118854282b7 0x3ad20cdc407031b) (w 0x122426881a98196 0x391a0d8c4fb19be 0xd0c16a82db0ada 0x6ce36386cb0032)) (q (w 0x1eec3e686bd0f71 0x7be00c82d6836f 0x5663b381590f05 0x3420f8cd73109d) (w 0x3460d182670586 0x7ce1d6807d1c11 0x33c401f85770275 0x39f209dc2f31d36)))) (q (q (q (w 0x1f22102cc7902d2 0x9e43e4421d881e 0x8ce2e787c88463 0xd2211cc8a10f91) (w 0x16e4143423d8032 0x9162dc841c847f 0x182a125c0190c11 0x6430342718032)) (q (w 0x9e620687c884eb 0x1f2213dc5b9083d 0x104c3e44285882a 0xa6e2e587c8850f) (w 0x18a2150c0190b59 0x9f43e442b58032 0xa0614087c884fb 0xd1213fc27f0f91))) (q (q (w 0x1c2c3e442b78032 0xb3e2dc899c858b 0x1f2216bc5b913e9 0x2a2c3e442d9944e) (w 0xbce00c844885c3 0x113217cca110f91 0x33dc3e442fb8032 0xc4e2dc8af28607)) (q (w 0x113a08dc0190235 0x6422e43398032 0x29600c80a48687 0x8a21a2c01908dd) (w 0x6424a42298032 0xd2e00c84988693 0x1f221aec4730f91 0x6424d43719552))))) (q (q (q (q (w 0xeb600c850a873f 0x1f221dccb690f91 0x2d443e443bf8ec2 0xf2e5b787c8878b) (w 0x1d7a1e8c5b91639 0x16e45d343d58032 0xfde2dc84d487e7 0x1f22169c01905a5)) (q (w 0x16e461e43fb9866 0x100e61787c887fb 0x1f22206c5b90d05 0x16e4246440f9802) (w 0x105600c853e8827 0x153220ecbfb0f91 0x24343e4441f8032 0x10be00c8550885b))) (q (q (w 0x17e2218cdc70f91 0x37543e444358b72 0x112645f87c8886f 0x1f22226c8930f91) (w 0x16e4648444f9672 0x11762dc8b9c88ab 0x1f22230cb570f91 0x642b4446f96da)) (q (w 0x11f670887c888e7 0x2d2a242c0190da5 0x642c2448d8b72 0x125e00c85ae892b) (w 0x1f22235c01908d5 0x19ec3e444999cd2 0x128e74e87c88937 0x3a42256c4f10f91)))) (q (q (q (w 0x642e644c78b72 0x64e00c8192899b 0x2d2226ac0190bc1 0x6430d44d78b72) (w 0x137e3d787c889b3 0x18ea278c5b91385 0x645ee44f58032 0x13fe00c864a89ef)) (q (w 0x1f22000c5b90001 0x16e4036450b8faa 0x4362dc810c80db 0x309a286c5b90fb5) (w 0xdbc3e4451d8b72 0x1062dc804086df 0x1f2204bc0970f91 0x1443e4451f9aea))) (q (q (w 0xdee00c837a80a3 0x1f221f1c3e30f91 0x2443e4452d8cfe 0x14c65af87c88123) (w 0xe82082c1050f91 0x640e943a18032 0x1f2400c83de83a7 0x1be2dc806e87bf)) (q (w 0x6ba29ec0190d59 0x6429441af8032 0x14fe5ea87c88a53 0x1f22292c5250f91) (w 0x1a943e44543923e 0x15362dc8c1c8a8f 0x19822a8c0190e6d 0x1c843e445558032)))))) (q (q (q (q (q (w 0x157e00c87268ab7 0x1a722b4cac10f91 0x14e43e4456d8032 0x15be2dc87708a73) (w 0x1f22172c5b905c9 0x16e407340238046 0x7562dc81d481cf 0x16a106c20d0f91)) (q (w 0x642a9405b8032 0x15c62dc88348aa7 0x1ba20a6c14d0f91 0x10f43e445738032) (w 0xa462dc8290887b 0x1f222bbc5b90d55 0xed43e4457b9d92 0x161600c8776876b))) (q (q (w 0x1c2195c0190655 0x6433540718032 0x102e00c840a8b0f 0x1f222c5c0190eb5) (w 0x16e406c425784ae 0xc5e18b87c881b3 0x1f22159c5b90565 0x640fa45a78f56)) (q (w 0x70e00c81c283eb 0x1f222d6c0190f15 0x640d540cf819e 0xae00c802a8357) (w 0x9ba180c0190601 0x53c3e4426f8032 0x3d62dc80f4829f 0x3ea01cc0190071)))) (q (q (q (w 0xde43e440fb8032 0x16be50c87c886f3 0x1f222dec5b90e59 0xd43e440e381c6) (w 0x52e0a587c8806b 0x7aa199c5b90665 0xe1c3e441eb8032 0x170e00c8e46870f)) (q (w 0xe9a09ec13d0f91 0xf043e440198032 0x3362dc80cc874f 0x1f22017c02f0f91) (w 0xbd43e4407b80f6 0xf063b486c885eb 0x20021c6c38d1d69 0x233c05243f587ea))) (q (q (w 0x17264e882448b73 0x107620e89090639 0x172e25986ef0451 0xcaa2e6c5d904e9) (w 0x125418845cf8596 0xc4608e84b3065e 0x12561a484e91c99 0x1ff22e8c98f0569)) (q (w 0x33fa2e9c7ff082a 0x176e3e187c51276 0xa822f0c5171a89 0x5cc31342a18716) (w 0x1ff477d87e082e7 0x99c0ea438b8ffe 0x3bec3f141d58fc6 0x17ae39985e68bd3))))) (q (q (q (q (w 0x17a640785e91021 0xce22c3c2670b0d 0x2922f6cebb0bae 0x17c65cf85ef91e6) (w 0x8ca2f9c25b1d75 0xca419545f587f2 0x1ad447e82b48bef 0x17e625f8050856b)) (q (w 0x361a2fdc87f0691 0x55c3d846078afe 0x118c19c4157902e 0x24ac267815709c6) (w 0x15fc31b86330bae 0x544495840702a2 0x14bc5b141578546 0x4a609481568c13))) (q (q (w 0x1efa0abc57f1d65 0x209c02885151a9e 0x203a305c59316c6 0x384626460f9c96) (w 0x24ac2da817102ea 0xc9c26c40e18546 0x1c1c3ab85e682e3 0xb2433986550e66)) (q (w 0x87c752461b8586 0x16543da81830c3f 0x1bf40f185a5035e 0x170412f861b014a) (w 0x18842d286330bae 0x1bf4094857f03c6 0x2082311c0a5129a 0x105c68f46278b26)))) (q (q (q (w 0x13341c9852f0c1a 0xa440fa81bb0f7e 0x1ed40c1862707ba 0x18cc2ca84b10bae) (w 0x13a41aa883b0c6e 0x18042bf82a30c46 0x135a0fac6070b1e 0xe4e4088d790376)) (q (w 0x13a41c985931011 0x7d440687f51022 0x268c0ba82a30b1e 0x1f0c30380e10692) (w 0x5c440741f5886a 0x186a0b8c6ff0f52 0xb3408e858f18ce 0x16941938551134a))) (q (q (w 0x1aec09481e30c42 0x253437e83430cbe 0x3840fa8171014a 0x7521c9c60702ae) (w 0xe4c2c786330bae 0x7d4070857f0546 0x175c2c781f68727 0x5c41c9857f0c66)) (q (w 0x7d413380a5129a 0x164430380e102ae 0x5c62a3849882af 0x212c30584ff0ef9) (w 0x7d605286fd102e 0x16b4404876f0161 0x16b465740b18a82 0x16dc2c980990162))))))) (q (w 0x9d4231851516c6 0x29443481f50672 0x1ed42eb81290c0e 0x18dc31985910b2a) (w 0x3840ab857f03f2 0x7e407082a3080e 0x4cc57f02ae 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,846820507706404471567714803734),(5,963884132261617799),(11,1080977172481572918),(12,7708108006276379231926934898696224),(13,1581239),(14,136903090692231),(15,102816082436129),(17,102816619053134),(18,16980123805),(19,111834936590378910347878450),(21,299615645498780756036223762457),(23,1139542662825025650),(24,46524764912514075155380629188968103953),(25,14765531289),(26,8338910223695779127410),(28,113648325319807451179917368),(30,139100771770541),(31,139102583791803),(32,8080637788417044865139),(33,6494010606654292369548),(40,995415378846400626),(42,12618608887587232473170),(43,1932160244524965910),(45,1135039063197024304),(46,69521204589650608743833750),(47,139102919475354),(48,1080899648723738656),(50,7600743172038122463310),(51,75264635300050911911919730),(52,9297667955645594591264),(53,108208011521560239842902054),(54,1067473522573025395),(55,623997044287575774020696080499),(56,7896026202250874249295),(57,14429692049),(60,106115020251312),(61,1049460223642288242),(67,79724190687278),(68,1932092624492707862),(70,13490462873),(72,842269348861263986),(74,14429659169),(75,616560940759338813345087283314),(76,139104395567159),(77,14832345212),(78,113811332997265),(82,420),(85,37783396492986988307603485),(86,28110587807869520008265734),(89,1032518461565267796313330114615),(90,1080969473349353504),(91,1139547609016713330),(97,9298276030114432434290),(98,8043712773423704948874),(99,15533194368767754649647),(100,76472601843925067599593628),(101,1810632),(102,626470506292979724547169566835),(103,76169078846690581281251389),(104,52174531574125303540517569615538561070),(107,1925198),(108,14832697459),(113,76171477238713925323776114),(115,7505070978810781986962331767668786),(121,117659959230615),(122,6863013050369096867955),(125,7708107968795989421022639869624376),(127,1859630),(128,7969961829223347151000),(129,128657490829387),(130,69823546729544850863652978),(132,139102919008407),(133,544971292731113504),(134,981902925864427635),(135,97863179329587),(136,7932924208295196278922),(137,111834272426527463511351346),(139,1053963273782313099),(140,37783175096033157212422223),(141,413),(143,1824007880823758854),(144,113813011087375),(145,111834272426527470155358258),(146,136902083837985),(147,8154447284910385840270),(154,1121502422168338478),(155,108208011521560239305146455),(156,1116998272919207993),(157,9335174029558597247157),(158,1139547610426310770),(159,891425033308082321392344514600),(160,9298276030114096889970),(161,986407629835854027),(162,104580717454789898616406075),(163,846825948315481241548315213846),(164,134155586650226),(165,139104932798578),(166,102816619323506),(167,75264155635162102235725938),(169,1441187618913386528),(172,83572547919905),(173,842266599142613106),(177,106114214731921),(182,139103993274583),(183,222104838832168),(184,139104932995186),(185,9335174029561080242357),(191,13208413748962376736809),(194,139103993299159),(196,10847144907794660253719),(197,100616656707630),(198,1080969473349320736),(201,1116992767508578336),(202,284754017687192385712879280150),(203,9298280541962477576307),(204,121510464585885),(205,9150666030035837780000),(207,1139531115805499549),(212,13423026321),(213,292759817054060569),(214,8486488680436113793171),(215,35737886392352),(216,12886179873),(217,4237642536536581450522740695042061408007585844),(219,11807051219845809373232),(220,16107307087),(225,3800385095994014294027),(228,13355924648406880313355),(229,17531343052985563827470346),(230,524342),(233,1053962173397303378),(234,579425458704555253046377447483),(236,117659959230487),(242,136349642924089),(245,2515303550009019421672902249234470),(247,11806425149670160793647),(248,9150666053128802877545),(249,69520835506133846053937167),(252,139104932954226),(258,9187406396345614196751),(262,842273745766760562),(264,886401642377635721902182555727),(267,960732746783178471124440047654),(270,120410953375858),(272,13208765039629923311714),(276,428),(280,102816485367922),(281,134155586912370),(283,11142887295272188502030),(284,842271545871089778),(285,126451555590243),(286,1441187618644951072),(287,819754100241612915),(288,12618608893642465271890),(290,981901281160478835),(291,139104932995253),(293,1693419988130136120),(294,562985691509030944),(296,1540279456911474758),(297,11437373171306787553299),(298,4575283480916958478376),(299,1139547609419292786),(300,8634112159971199967296),(302,17833685210871661313736710),(305,76473708774696121416556696),(311,34760565381073707878440974),(312,1693419987324829752),(314,1693419988130267192),(315,1612345298024603689),(316,120410819158130),(317,981902380672106611),(318,102816619585650),(319,100617327632498),(320,102816350888050),(322,120410684416114),(323,118211661160562),(324,1139531665829879979),(328,842273197487636595),(331,297140974715081595626671513649),(332,896306371617738378730550288463),(333,134704335839346),(336,7464223873909382567510261274902572),(344,11437526291493953937430),(345,103371644061222677013782550),(346,1445724207648178236),(347,1441187618913452064),(348,12618117929805699014681),(354,986406529451376754),(359,1117027412326383731),(361,11806208973589042167833),(363,9298280537014675341427),(364,1017928977057505394),(367,1892398),(368,9298276030116244635762),(370,72544293987523164351414387),(371,11585257889863609835570),(372,9187320822455069933703),(373,37783101309053563839307835),(376,12953493657),(377,30790016974870),(378,1121515066619011186),(380,842273746773524594),(381,544983387359035417),(382,136901614207129),(384,481918149437284378),(385,16980287602),(386,1121499123901980838),(388,60487216347533177735584826015986638892),(389,986403781007851659),(392,940939013525403961419945697309),(393,8043753311868605218931),(395,1017931725836279922),(400,6899915547366716153995),(405,35738154893344),(409,1139513521807401075),(412,66528238829624),(413,1121522765482541256),(414,544997684231733304),(417,432),(418,416),(419,13691789465),(420,424),(421,32438948806682),(426,8634112156672665083962),(430,124259646742642),(433,111830250518345513156714546),(439,76171477238698530349047922),(440,124259109585010),(441,896345061117755271947678605359),(442,91277847448039477437923375),(443,1040450275608486038),(444,71031291772857637833588850),(445,463901001343385614),(446,972895730905047175),(447,6937153602761000305435512970862614),(449,14496800913),(450,1499200),(451,5111781309110353287455068074131570),(453,7261682063565781206096727329161263),(454,14698094737),(456,139102717739165),(458,109417084915129649931706447),(459,70730204092622452745166912),(461,27506161805062804009533446),(463,940939013525403965817992208413),(464,50583642456090),(467,9335174016364457705586),(469,16711393425),(470,4612172457219889520669),(471,8855486620552029077654),(474,8670960626972531286130),(475,1121528812863414441),(476,9335174018015335997554),(477,8634062630277010899082),(479,9003029041347177382002),(480,91280983714334314741415950),(481,1630361895557636173),(482,1121515066753458290),(483,1558296054712647754),(485,69520134538887693346340978),(486,198465338834984),(487,9335174026812032729202),(488,1058466323318284403),(489,6369444173129812637842476311650351),(490,4243215057748501389391),(492,1540279456911376406),(493,1540278906820018198),(495,563012631691485213),(497,68312278770055771986509938),(499,1017933926738837618),(500,16980304032),(501,1540279456911474710),(503,1558295504352788506),(505,1121516718302773363),(506,8855301948774091194429),(507,9187460451637516640371),(509,68312389450507019835555954),(510,569508639874179046496250413171),(513,1017933926738862194),(514,846853145309220564801958363154),(515,136352328237113),(516,16711393313),(517,13873068562588793446456),(518,6863013045421294633075),(519,1121520564580032626),(520,131957099831405),(521,9298280537015010918515),(522,517972787932479526),(525,136904768413849),(526,842269347921576050),(527,63779392733266),(528,1053962723153895571),(529,6125540257300004097690147737665578),(532,1121523315305283751),(534,1139547610090455154),(535,292766414593589277),(536,1099002568590942322),(537,16711688349),(538,1139547061341233267),(539,842274297670066290),(540,1121499123834757255),(542,8080624247379177029746),(543,562985690770702365),(545,1121502421430042769),(547,563016481593032760),(548,1099002566443196530),(549,72544183090809514660061227),(550,102816619511922),(551,842274297670320242),(554,1139547061005746291),(558,76473708756678420748140659),(560,1139547610493157490),(565,35738154827808),(567,1121511768487010418),(568,136903762043084),(569,32989308665882),(574,986406526230118514),(577,11142342363015744405542),(578,409871001766641678),(582,1062978718233084019),(586,517973337956999210),(587,481918149437308975),(588,139104932823154),(589,1139547609419415666),(592,995407130629849244),(593,1139534962821079154),(595,990912320115400731),(598,9335174026812368273522),(602,14020088512500382474269),(608,139103053766856),(609,139104395944141),(611,623997044287575753677247668339),(614,26391433527334),(616,105563586428961),(618,463901001410535438),(619,842273197957398643),(620,517946946456313882),(623,71032878391039900127920242),(626,136903962894489),(629,61479310120983581885907971940762877992),(630,85772108693537),(632,1139543209829310579),(634,66527433523256),(635,14020088505352482938909),(637,105563586494497),(638,792357796324581029851909455904),(639,292764765259038737),(645,69520134534379144305754226),(646,7785363769252576936051),(647,562985691509047338),(649,117657945956491),(654,569518312461471699435135221875),(655,124255217016946),(657,972895727079022663),(658,1139547610090717298),(660,1072111387911702669827462397966),(662,990912328974811250),(664,1058448729051603058),(665,96718677800160054364004384),(667,14429716633),(668,132503701987442),(670,517964540790104090),(671,76473745587107379573063794),(673,1139547610493419634),(674,28723617905),(678,1103481976277581939),(680,11806208973589243494429),(681,13577938677313427013680),(682,463919145969901590),(684,130305953980587),(685,1121523863517569138),(687,58830449360938),(692,102816619380850),(694,486447589735653418),(695,104580717454789895864901658),(696,8634112159971267207218),(697,63779392602162),(698,131954281414705),(699,8080637785666051260531),(701,9335174016363585175666),(704,1286297),(705,28455182449),(706,409863304178384925),(707,4243233054552609906714),(709,544999332492271641),(710,1080969473349263407),(723,69520134538887693346193522),(727,986407080079573106),(729,37783396483980339681173563),(730,139104932995265),(732,311),(734,950359589014364275),(737,7708226811039945284971416212938800),(739,4612194960923368480800),(740,119860928594035),(741,4612167953620597448730),(742,13872514559911175979064),(743,292766964819165209),(744,1418702609883955260),(745,70730646787462470421659686),(746,1135009371148263485),(749,109416420787241579843117103),(752,108203325485551235583762470),(754,747805852612901954708832616486),(755,921139219441970303187357696050),(756,7261682063566002567025611843829807),(757,990463861641951598581708652594),(758,7748434218219788238904),(759,343),(760,517963990832963606),(761,134154512384051),(762,134155586125907),(763,562985691509096480),(764,995413728974577778),(765,359),(766,4464621008333423632416),(770,508942496047685664),(772,9187564045973415370897),(775,886434588446978270551398080559),(777,1932092074401251350),(779,12618036865563303231567),(783,487304290122605574295806762269036482232358),(792,563013732679901276),(796,846820508149126327687409426454),(800,11806479192865622130720),(802,563013732679901244),(803,96718677764131256539545629),(804,213856219643910),(806,213308745809960),(807,34456636623030742931537938),(808,222652312666118),(810,224853617901608),(812,136902083805217),(813,16979828769),(814,2810167),(815,3547451),(817,216057524879400),(820,3514649),(822,100615582834826),(823,113643639274792352479641625),(825,220455571390504),(827,179773641162792),(828,162181455118376),(830,164380478373928),(834,164378196393990),(838,132504104665268),(839,3547439),(840,3186995),(841,103367400792108542871592982),(843,6369300608055669179713394143805487),(849,3547447),(855,508942495779250208),(856,139104395559032),(860,9150638968851158327395),(861,3547457),(862,11806479192865622130736),(864,2332704912893443004169322554933273),(865,1824024375511933004),(866,14497194187),(867,224306009833544),(869,1842034374364004401),(874,16711885004),(875,3187027),(880,3514711),(882,13356005721448725102666),(883,139102717714577),(886,3514715),(889,7627097208897392872371151748735037),(891,16979853469),(892,75264635318065312367788238),(894,3449191),(900,75264635367604908268863694),(903,16980336856),(908,1310813),(910,292766414593564689),(914,136902151151792),(916,9150639008432972570679),(920,13490135185),(925,139103053226129),(926,842273747645841542),(927,16979796113),(930,34456525915544702910005271),(934,139104932995244),(936,1139540460647653546),(937,11806425149670160719904),(938,1540347076943732758),(940,7121235938905775284366),(946,121510397894811),(949,105565331071033),(954,106114953076896),(962,8117553796211801292946),(976,3408064),(978,9150553435097082110009),(1020,1974318),(1064,16980222125),(1076,3449209),(1080,13872496542763753201752),(1086,3099395317540793450536),(1087,3481959),(1095,11142297321521979711530),(1098,11806425149669892284448),(1105,6368958884011645846577117779017768),(1106,11437526296992653131814),(1109,8486466127797655748697),(1120,1121523864993988761),(1126,1085473625417785504),(1127,3449143),(1132,3416379),(1139,16980336800),(1140,3481903),(1145,3449175),(1150,3416445),(1152,1121496924475826326),(1153,869297544769192109),(1156,842269349062525062),(1157,113812339245120),(1160,3416411),(1179,8486340029205837258813),(1180,13208413754460270542886),(1181,128650578813027),(1184,3481969),(1190,3449203),(1193,8486484158686758821927),(1199,102816753819802),(1205,1918659564040838266886),(1206,32340684347767820887670790),(1207,138555109056627),(1208,3416435),(1210,11142315338119445266446),(1215,13651153631026661179442),(1219,9187564034427402395801),(1220,83571004350519),(1222,13208332681418425950255),(1225,96718529974000387191210001),(1227,16980344949),(1233,3481963),(1236,3416427),(1244,11437765008663691845682),(1250,14020088508102268911676),(1254,118211393167510),(1255,14497259731),(1259,129207314825421),(1260,7084252354570109820987),(1267,14564384972),(1275,14832853192),(1282,8486326530506415587462),(1286,9150454355355659141272),(1290,1925166),(1294,16980541659),(1298,120410617782426),(1300,14765531281),(1303,1053945129088696492),(1304,136903627784342),(1305,8634067138824709456076),(1306,11806479192865420607517),(1314,16980123801),(1315,14496768145),(1320,118761685926023),(1323,6494015102006911402119),(1326,1802329),(1329,9187577558973267239112),(1330,16711909591),(1332,8486331036855090659496),(1333,15906570445),(1337,13208413754460270772294),(1338,119857236893723),(1339,116010826260627),(1344,1080992019110232231),(1350,986403780672577675),(1354,1310809),(1357,1040450275608510671),(1358,96718234826095207838384153),(1361,14497259677),(1368,195164521971718),(1369,14765236369),(1370,13758603409),(1373,299615645461891771489036132384),(1377,136903896260813),(1382,9187559539076595622088),(1390,972895731106144394),(1398,37480832969660159670714408),(1400,114852565094406983399596124),(1410,118207567044679),(1423,14765531293),(1424,96718677800186443045756969),(1431,14430052512),(1433,1666466566462398514),(1441,11806479192865622065184),(1442,139103993299117),(1449,1121523865061089449),(1452,1974350),(1459,130306826453197),(1464,4206335084795594637352),(1468,9335174029561080512725),(1469,113809252556943),(1470,9187564044322335940742),(1473,13651153627726985224245),(1485,85768014356507),(1494,16980582560),(1502,12953518129),(1510,32038674276311596202786826),(1511,102816082509963),(1519,11806479223652350337056),(1520,1747432393037717551),(1524,1819489987075645487),(1526,120409073991837),(1529,120960977551507),(1531,968374537145409671),(1532,869289297358094489),(1538,12550750355),(1539,131955221340321),(1540,1695790),(1548,124258908258418),(1549,1121523865061097589),(1552,1950085030084952078),(1556,8486470663288824971398),(1560,6125438744705404038538038238920710),(1567,31131758528153741401669642),(1569,111829918476942290041921591),(1572,11437499272096421175334),(1573,111829881547431942942285874),(1590,1035947225669755014),(1593,139104597401805),(1595,79170139185167),(1596,113259361722383),(1600,129207314784410),(1604,11807051219843796107296),(1605,13825351697),(1609,9664602191),(1611,824256600088977543),(1614,995415378779332754),(1616,1139544861848199306),(1622,14430077088),(1629,1974499),(1631,106114953125934),(1632,1139544862251368620),(1637,1135028616763613340),(1638,1135026966354985116),(1643,7969961829223346929810),(1644,6494042137350181625991),(1646,9187577558973266985127),(1647,1769505),(1648,13577348635934797389872),(1649,1121514518809747640),(1652,14497095825),(1656,139104932954293),(1663,13355929156955920621615),(1665,16979435613),(1667,14497095833),(1671,136349643120727),(1674,134704335896755),(1677,16107815056),(1679,8597218685024632193230),(1685,16711688345),(1687,14698152093),(1690,121510733488343),(1698,13208386729564038815782),(1701,8486466157489234174016),(1703,108202698242195238399959087),(1709,106113677533263),(1712,1117005966950203505),(1713,12953329680),(1717,113262650990705),(1725,12766200854575686836250),(1731,16980476123),(1739,126457662332999),(1744,842273747646120104),(1748,109412029908202684592807978),(1752,13825605745),(1762,1121516718302814411),(1766,1058466323049701515),(1771,6899911046515666509959),(1773,10403111055),(1778,1121515614361501830),(1780,118209782145048),(1782,131951059410991),(1783,120410617364555),(1790,1892458),(1792,106114684625049),(1793,11437499272096421175318),(1801,3431472739662302363654),(1822,6863017558368784269427),(1823,37783396502000237560561704),(1838,14698422429),(1841,14765621401),(1842,16979828889),(1848,891425031574052344718489354278),(1849,129205569593457),(1851,16711901344),(1852,136903896080529),(1853,121510733488281),(1854,136902151151776),(1856,16711778464),(1857,16711418013),(1859,950361788171845811),(1861,139104932602001),(1868,9335174029561348587688),(1869,1139547611030438069),(1872,33798608172834084745915700856586253414964740284426),(1874,7261399777570449922909246547361830),(1882,14765203601),(1883,869293695404605585),(1885,134154512908402),(1887,108202661326189092844003375),(1889,1121515067961442473),(1898,139104933027954),(1914,139104060399773),(1917,108203104088588605979025455),(1918,111834936590322284357967927),(1920,1139544862251368629),(1921,11142887365099632590862),(1933,69521167673662056447795350),(1935,12953198685),(1953,1892430),(1967,1053939631262097546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573787 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c61548189054d 0x13ea070c59900a1 0x3f40ca4129899e 0x1ee408e80db0d82) (w 0x1e6c65687bf007e 0x12f426587830f82 0x1edc26784b102a2 0x134207ec1290036)) (q (w 0x47607e84cb068e 0x3f608e873b01f9 0xf9c28f80bb08f9 0x175c2f9411d87f6) (w 0x55e30882ce8253 0x8a20c4c2cd056d 0x276440c41958c26 0x23f41a241f58baa))) (q (q (w 0x158c24a41f7938a 0xb3e12d81488553 0x2dea076c0ed01e9 0xd1c27640f5817a) (w 0x191c0e6439389a2 0x1f343e387c309aa 0x3d41c98ded0f36 0x1dc25d84bd097e)) (q (w 0x1e6a07ac4ab0f6a 0x7468741cd8b02 0x138a1c9c0090cda 0xfac1c9851302ba) (w 0x29438e88f30f36 0xfe406987b5044a 0x1efc00d87bb017a 0x9ea1fdc7670f72)))) (q (q (q (w 0x9ee1ee80230082 0xfac23185a107f5 0xfe43df80a511e6 0x291c05e827b01a6) (w 0x29447983eb08c6 0x34c1fc87bf0cda 0xe4c2f783ea84f7 0xfe4069827b0a26)) (q (w 0x26a13dc7bf017a 0x1acc3a48a750032 0x138c0a8811b0742 0x1f041fc8a650962) (w 0x1f342678a748137 0x1f0425885b30742 0x1f1c19e846d09ba 0x1ee404d87cb03ca))) (q (q (w 0xfe41ee8023087a 0x37a4074801b0f76 0xdf42c9859d0f86 0x3d204dc27b08a6) (w 0x1acc2d083ed1bb6 0x26c189811b0766 0x2422b859d0b26 0x2f413d845306fa)) (q (w 0x26e13d8453139e 0x1fd2042c08507d9 0x137207ac8010d5e 0xea47314127824e) (w 0xa407983ed093a 0x26c05e80f70042 0x7d42ea87f484f7 0x841ad80c483eb))))) (q (q (q (q (w 0xa413d80030832 0xa604d80bd01ee 0x1352062c6310f99 0x22c5bd87b51bda) (w 0x1b141de408b80ee 0x23a07bc12707da 0x3dc01080ef148e 0x114c04d80bd0b42)) (q (w 0x862cc802908ae 0x1f1c3dd84070d5d 0x5440b2819a811f 0x3bc68384e30b26) (w 0x2f404d80210006 0x16a07bc02908a6 0x26c00180ef0212 0x842cc8593017a))) (q (q (w 0x91404b80ca80b7 0x163430e851500b6 0x164c0b281070856 0x341c3da84e309ba) (w 0x26c010800301de 0x3dc0148453017a 0x91402840218b42 0x16e17b88cc8053)) (q (w 0x13341a181f31841 0x2f606d82b0812f 0xcac2358427052d 0x2da077c64503ee) (w 0x1b8412d83eb07f2 0x3de06d822905e6 0x41e3dd857502a5 0x5d41718dd70609)))) (q (q (q (w 0x5962288c6c824f 0x7ce54d802106ed 0xca432080d11685 0x7de0f38bcc81a3) (w 0xba213dc05114c9 0x14424c4127824e 0x8d611a8cd8852f 0xac628085230b89)) (q (w 0x4ce2558bf30265 0xf620acc1590f75 0xb8e05288f31b2e 0x279a174c2cb0bed) (w 0xbde10e83b513ae 0x19220aac1550aa1 0x384a03fc08100fe 0x12141e383ef008e))) (q (q (w 0xffc23384650736 0x204c1fa832a8103 0xadc0d188a286ef 0x54e35d865f02a6) (w 0x4a205ec1830179 0x4a417941a387f2 0xa7c0ab41298672 0xa7e2da8e9a82af)) (q (w 0x2832014c0291939 0x7d4302437d8036 0x96c68a86350d2e 0x23642ce8599140a) (w 0x8c00187c7068a 0x6c424f809b07ba 0x16843da801b0256 0x894126409b8b26)))))) (q (q (q (q (q (w 0xe4e3b387b90f9a 0x1ed21cdc4bf0361 0x1862c985a100c2 0x12fc067801b0736) (w 0xecc25584bd070a 0x7d423987b8819f 0x1e1408a801b097a 0xf7401180070256)) (q (w 0x16742798c1904b6 0x26e067809b0b32 0x18600d81f500c1 0x1fd400d83011215) (w 0x7d42d087b500c2 0x282030c1150036 0x54426884fb013a 0x6c02c805300c2))) (q (q (w 0x12bc01083fc80a7 0x26c1d980070006 0x1684029859d00b3 0x1674095805880a7) (w 0x27da029c0530b42 0x2a340108059939a 0x10409883b30956 0x12aa020c09b00a6)) (q (w 0x1041d98131097a 0x1c00183fc80a7 0x84029809b0b3a 0x10425e83b3094a) (w 0x191c3cd40418b42 0x1aec27e87bb0f9a 0x12f425f84d10686 0xecc2c9858d0956)))) (q (q (q (w 0x214a029c5a10f6a 0x1fac40887ff0a66 0x7640ca406190aa 0xd1c3df835f0137) (w 0x8425d805907da 0xecc25784ab07f2 0x1f2a029c0530082 0x1f140b2806f15e2)) (q (w 0x167404287cd0f8e 0xecc00184b10982 0x164c08d87490616 0xecc255859900a6) (w 0x2141b6857680b3 0x14c1d9800700b2 0xfe4398809a80b3 0xe041af80410f7e))) (q (q (w 0x2142ce82c50006 0xecc0298059095e 0xcc25d834680a7 0x1edc04587c280b3) (w 0x167402080070b26 0x34202405380a6 0x193412e86d706d2 0x7a437082230f7e)) (q (w 0x133408e828f04ca 0xd2c180822906f6 0x1f1c0e281830b0e 0x1edc3e287c30f72) (w 0x16642c984f30922 0x16843da8041008a 0x16740298131022a 0x11610e84a88083))))) (q (q (q (q (w 0x24e2029c3170239 0x81a037c33d160a 0x351203ec22500fa 0x83415d40858bf6) (w 0x222045c27d086e 0x162c17982290b76 0xcf2044c2d101b6 0xb6c326409b9a1e)) (q (w 0x2f7c23581af066a 0x1efa04ec11b0d66 0x175c2fa40a18566 0x722067c8710c2e) (w 0x13418740db8746 0x95c1d7404d861a 0xd04186412b8a86 0xd0c467865f1c06))) (q (q (w 0x30620b2c267014a 0x7ac24a41c98462 0x81e07481e483d3 0x502106c8c10f05) (w 0xb4427a41419976 0x976168833c8447 0x28a2055c0ab0f35 0xa3e67484750196)) (q (w 0xa3c27681510331 0x54429b815109c2 0xace1fc8c188333 0x60c03780d30555) (w 0x13ec03981588577 0xbce01c87c6858b 0x912180ca7509b1 0x8422c40c18182)))) (q (q (q (w 0xb12185c9cd06da 0x1f1a04ac0950332 0x7143fc41998b1e 0x3ee07d8274858b) (w 0x11c40a783590209 0x3c0088414829f 0x460e887b4801f 0x12642a1852b0981)) (q (w 0xab412d810e83a3 0x108a087c1831d7e 0x15c0944275864a 0xf543e040578452) (w 0xd2e3df87c30f7a 0x1b921b6c5f106fd 0x2f8404e437f87ca 0x1f141ff8118813b))) (q (q (w 0x1efc49d87c10f9a 0x46c35980d08233 0x3ba068c34511b2 0xca40c940ef8652) (w 0xace12d82b28703 0x1f32058c6790161 0x86c0a943818702 0xe1655884ee82a7)) (q (w 0xe6e105844b0411 0x9320aac2dd02a9 0x1bda0a9c34302a6 0x8bc058415f82be) (w 0x2c60c483250646 0x12e425d8d350209 0x50e0a1852c820b 0x50a0c4c2cd0f95))))))) (q (q (q (q (q (q (w 0x1ba082c1f3020a 0x143453b81790582 0x1be0768c290a3a 0xdaa076c26b187d) (w 0x17f405841438cee 0x1fa4133810b059a 0x233c08d86b3108e 0x15ac2a540b1814a)) (q (w 0xc242f341c18382 0xc9432a87170e6a 0x7ce052894d0646 0x7cc0d2819d0109) (w 0x676274832b035e 0xcfc67081ed04a9 0x9c20f6c2d505b6 0x1adc434825594ba))) (q (q (w 0xada138c517056e 0x18d215ac561056a 0xcf216dc6370de6 0x16bc78d84630582) (w 0x12f417b4309843a 0x212c349884086d7 0xb542f180fa8743 0xb24117823c81f7)) (q (w 0x7461dc81d0845f 0xc3a0cbc47b032d 0x96c2eb81150ba2 0x8f660c82330952) (w 0x87476a83b90e11 0x3b541dc86f885ab 0x34442a430f843a 0xea6287884c8747)))) (q (q (q (w 0x53a1d7c9970b81 0x209a0a7c21d1586 0xcb424b406580ca 0xaa40f4426184c2) (w 0xcb41b4896c865b 0x174c28d826904be 0x1ff40c1838b055a 0x1bf446787ff0fc2)) (q (w 0x13a41b1432d814a 0x26321b1c7c30bb6 0x176c274818303d6 0x26a405286fd0f86) (w 0x125c1b181c5068a 0x26a4052894d04ce 0x43c0ca41eb868a 0x70c129838501be))) (q (q (w 0x15040c183651d7e 0x29437e83430d46 0x2f432e82b88387 0x1c402d8bf88573) (w 0x6c3de87cb0f86 0x3a1c292405b8b6a 0x37bc2af4363885a 0x2944a685c507f2)) (q (w 0x7ae0f587f8870b 0x138c3c184630445 0x88e3e18517148a 0x1f1c73987cb0f8e) (w 0x380c06982b08767 0xd0c351893b04ce 0xac6052894d0dfa 0xf8c14382830291))))) (q (q (q (q (w 0x175c3df82b1005e 0xcf420584631a1e 0x88c0b3878305a2 0xecc279811b0e72) (w 0x1f1c3e187cb0a2e 0x222017c01b0f72 0x104099422388d2 0x31e426a42838762)) (q (w 0xa0c6b542879bda 0x1f1c25e88e702c2 0xac61438a148507 0xc2c1d8c0cb09b9) (w 0x2cc29e430b88ee 0x2cc0a583a68167 0xc2c15840b38f7e 0x2eb40b08a750166))) (q (q (w 0x3a2c1a282830f82 0xeba0a5c7b90f86 0xa7c1b1893b04ce 0xa0e3dc801b097a) (w 0x10cc1858a750165 0xa0c3e087b9068a 0x13cc052894d0f86 0x3a2c3b38c8b0296)) (q (w 0xd1a059c02f0f8e 0xb441fc878313ae 0x1f2c13382f312fe 0x46c39c87b90f9a) (w 0x137a0a5c0a5129a 0xe340dc4283965e 0x1f0c3e5801b00e2 0x88422c429f8f7a)))) (q (q (q (w 0x87414184e709b6 0x166414f811d05ee 0x21fc3e5801b0296 0x1f1c3e187cd0b06) (w 0x1efc29b87828297 0xbcc0b08c4305a2 0x1f343dc80ab12de 0x253408d87390f96)) (q (w 0x1cc14340ab814a 0x166c1ef87b50f36 0x1efc6a78a148443 0x2ac2cc87bd0442) (w 0x145c43f814b0f82 0x1f0c3e687cb0b06 0x2cc055c7b90f8e 0x1f0c49d8efc8297))) (q (q (w 0x2944a682838f72 0x8b41688030853f 0x1d9c3c181d91a1e 0x12c425b8a290066) (w 0x39743cd84f7096a 0x1f343e5841119c2 0x19a43dc87c70f86 0x46c3a4871b0452)) (q (w 0x6c14f811d0f7e 0x39ec019403189e6 0x1e0c231825c845b 0x1e6c0b0858109c6) (w 0x1f2c3e287c10622 0x1ee43e387c30f9a 0xd0c32f82290dda 0xc6018811b0e92)))))) (q (q (q (q (q (w 0x32c147848900e1 0xfc427084e30ece 0x1f0c3e587bd1ab6 0xc212ec01b0f8e) (w 0xf7a018c0b30296 0xac20a5c7c10602 0x1e6a14fc7c31cf2 0x1f043e6839f0866)) (q (w 0x70c3da42b1853e 0xac4110859b0f7e 0x16643de829f0f82 0x1f342a286ed0f72) (w 0x46c3a483430cbe 0x52a110c7c70f86 0x3a020a5c79b065e 0x90c021429f87a2))) (q (q (w 0x134c2ad83d702ee 0x110c6668acd0a76 0x10e6958e831452 0x10cc3cd871909ed) (w 0x1712121c7cd0822 0x99c26c86e5094e 0x26a4052894d1276 0x4ca158c7c5068a)) (q (w 0xfe412080411b8a 0x47411e80670f7e 0x191425885d70562 0xc4419784f70f82) (w 0x104412181610f36 0x1f1c3e187cd0f8a 0x1b84279801b0f72 0xd0c32f82290dda)))) (q (q (q (w 0xc4110811b0e92 0xfa402d40318166 0x1f140f587b880b7 0xfbc15989b880cf) (w 0x1f040818a750b2a 0x1c41688067023a 0x16c0b381610f06 0x1bb435185930f7a)) (q (w 0x1f0c3e582290686 0x13cc00d80990f72 0xc202dc0310b1e 0x47403840678b1e) (w 0x2c7a059c01b00b2 0x1e6c2c0807100a2 0x1ef405987c10622 0x1d244a682830b26))) (q (q (w 0x46c05286ed0cbe 0x1f2c3e282290686 0x6c3dc87c30f9a 0x16c018806709e6) (w 0x39dc66680ca80b7 0xc32033ce8309c2 0x197c3e28267058a 0x1ee43cd832f0686)) (q (w 0x43c3da40b38f9a 0x7642ca8d97032a 0x1ef4059811d0f7e 0x1e6c18887c10b26) (w 0x1a8c32f87490dfa 0x2940b381610dda 0x19c11483430236 0x1ee43e187cd0f8a))))) (q (q (q (q (w 0x163c27985b50036 0xc6018805b0167 0x1efc0ec87550251 0x1e0c1688447020a) (w 0x138c3e68463045a 0x6c11486e111ce 0x37b463c8f0280b7 0x68c2c541058f6a)) (q (w 0x118c17d808907d6 0x33a43df81d90f06 0xfc43b3828f071a 0x1f2c3e3805b0f7a) (w 0x16e00d82290dc2 0x5143da84b106e5 0xd144d480250b3e 0x16c3e0859d0f7a))) (q (q (w 0x1ee43e282290dda 0x1f3438c82ea8113 0x1f042ce87bd0112 0x1f143e387b900b6) (w 0x16742cf810480b7 0x16c0b483430d1e 0x2260ee87b480b7 0x1ed2082c1fb03c1)) (q (w 0x8543da411d83b6 0x24e0fd80928253 0x168a041c0830f69 0x84c3da413383f6) (w 0x68e10787b482c3 0x1ed20edc1fb0795 0x325c3da41dd979e 0x7ae5fb87b483c3)))) (q (q (q (w 0x29a2107c1fb16f9 0x7ec285421383f6 0x24604887b4842b 0x28ba088c1110f69) (w 0xc843da422183f6 0x8f60fd8f5e845b 0x169a00fc01f0f69 0x7ec02e424183f6)) (q (w 0x90e1bc87b480bb 0x332141c3330f69 0x7ec1c340cd83f6 0x7ee0fd83c08563) (w 0x1ed2159c9090f69 0x8d43da42c5883a 0x1be03787b4846b 0x35a175c0950f7d))) (q (q (w 0x167401840d78386 0x2ae2c780aa8387 0xbe2cb858f005d 0xbe01785970155) (w 0x1ef42da8e8b0371 0x324a055c02f0386 0xc463e382f79cf2 0x1ee41888e830295)) (q (w 0x2ac3e681c30f7a 0x1ef43e38d5b005e 0x16c017c58f0386 0xc601885910062) (w 0xc474581c31a35 0xeb4741879a80b7 0x1f1c17b87c10206 0x1f1c6ad87cd0822)))))))) (q (q (q (q (q (q (q (w 0xbc0e187b90f7a 0x2ca017c03100b6 0x1edc018802f0b22 0x1b9c3cd402f8036) (w 0xcf40c6832708c6 0xc63dd87c70656 0xa8c20387c30b1e 0xbc3dd87b90702)) (q (w 0x57c649405b8546 0x1f1c13883270f36 0xe440d840ab897a 0xf240d940b382a2) (w 0x1acc39c85b301f6 0x1194233894111fa 0xcf42c187a10236 0x52e3dd83290f86))) (q (q (w 0x7640d9c5810361 0xa8c1a186a30556 0x285402d80950306 0xbc15187c3080e) (w 0x2ccc68f405b8f96 0x1420e1c61d0c32 0x30c2138c499061e 0x60c156825301be)) (q (w 0x223c02481f685ef 0x13aa0fbc7fd09aa 0x7dc133832505ee 0x181411786af052a) (w 0x1a3c08d86b3044e 0x2944a683430d46 0x73c053868485ef 0xaac024800d03ce)))) (q (q (q (w 0x13544478c49054e 0x5ec27540498306 0x99c1928c490646 0x89c0f780490ffa) (w 0x89c02481ee814f 0x1e0c26784e48093 0x2ad427d41cf8f36 0x2cc24586d502b2)) (q (w 0x11dc2cc81c28167 0x1abc17b82c10f7e 0x253431086010a82 0x1eec3e3805b014a) (w 0x285401787b904ce 0x8bc16181f68387 0x200407a82270c0a 0x46c359802f0fea))) (q (q (w 0x19220f7c3430d1e 0x135412982ad001a 0x6f4275864d0306 0xb24161804d061a) (w 0xbac11380a70682 0x2cc0e1400d84ce 0x183a059c05b005e 0x2eb40a883770d5e)) (q (w 0x150c16084cf0a2a 0x139c36a849b0932 0x2cc76a83cf18e6 0xbc50a80a50dfa) (w 0x306a059c05b0546 0xfe428285730a2a 0x34c22f845b06be 0x1bf41a186a3055a))))) (q (q (q (q (w 0xbc3dd41bd814a 0x70c06887cc8387 0x3463dc80b30a82 0x70c034c0690f8d) (w 0x150406881ef0166 0x1efc23f81bc81a3 0xbdc3cc8183037b 0x171c54e82c1109a)) (q (w 0x46c35986010d5e 0x54414f41ef84ce 0x3a0c18041f7812a 0x1ee40fb87cd0652) (w 0x5440e1805b0166 0x37c026864880b7 0x13610b82ad04a6 0x1eea02dc05b01a1))) (q (q (w 0x28543dc80d180d2 0x1ee2059c0b3005e 0xbac02d87c301ae 0x6c202dca150166) (w 0x163c02d40b39d06 0x35e0cb833a80b7 0x16a0cbc5810f05 0x57c3cd405b8b2e)) (q (w 0x197c1e986bc83ef 0x85e19486bb0d46 0x94e06f81810559 0x1a8c2eb82cf054d) (w 0x65214fc3430672 0x2c4425419586be 0xc0602d87c4859f 0x253425e83af0476)))) (q (q (q (w 0xc363dc8267014a 0xba63e682e90f05 0x16041c681f50169 0xc340e182e9005e) (w 0xca408340b58f72 0xfdc53141078f9a 0x170462585d70f7e 0x1f040af82e685d3)) (q (w 0xb9e151802f0336 0xb9c186c2e90f81 0x70c3e1830109d2 0x2944a683430cbe) (w 0xb9e3dc8267016a 0x75417485d9102d 0x2064406881104b2 0xba6052894d101e))) (q (q (w 0x13a42e0830d12dd 0xe8c052894d0f86 0xa8c05a826705d2 0x1ee402d82e7005e) (w 0xba623b86f885cf 0x5fc2ee836110f9 0x1094174881714e6 0x175c2b3856507f2)) (q (w 0x7541cb80e70b8a 0x204c404881104b2 0x99c37e82a3101e 0xc2073c0a5129a) (w 0xa8c01787cb080e 0x253413381228063 0xc41674123814a 0xba409140318546)))))) (q (q (q (q (q (w 0x17041fc85d70062 0x99c3e2823b0b8a 0xb9c07380a5129a 0xbc02d80b50f72) (w 0x203414c88108063 0x203c40c88131012 0x175c174896e81cf 0x48c2e285c107f2)) (q (w 0x99c052894d0476 0x2d417380e70746 0xc401783451352 0x44a018c7b900b6) (w 0x239c17587b904ce 0x16c052894d02a2 0x61c4b540b58062 0x105428084010342))) (q (q (w 0x70406d85c50bbe 0x204412c81d51a96 0xa8c40788191012 0x99c1a289a90dfa) (w 0x2b2073c0a5129a 0x27141ce81870a32 0x1b9420a850109b2 0x1f346cb80db0652)) (q (w 0x1d2427485c50f7a 0xd144d486fd0236 0x2944a6826705d6 0x39c3e287c30f8e) (w 0x1ee4604809505d6 0xbc02d8031016a 0x19cc13485ea8063 0x79c00780ad92da)))) (q (q (q (w 0x1d4c161839b0906 0x3d40c185170a36 0xe2c3ff87f51002 0xa8c01787fd06aa) (w 0xd0c347811b0d66 0x16c052894d0dfa 0x16a467f40b58062 0x204412c85e906ea)) (q (w 0x39e151880f1026 0xbdc0c182c10379 0x213c42280a70f26 0x99c351811b0d66) (w 0xc405a80e7129a 0x29437e83451352 0xbc02d83430d1e 0x17f454e88530c02))) (q (q (w 0x39c08d86b3109e 0xd144d48031016a 0xd0c34780a50dfa 0x3122053c02f00b6) (w 0x125c0c18375067e 0x3bd44a940f584ce 0x5bc0c08561023e 0x1abc11784830542)) (q (w 0x211c0588937044e 0x125c191832501ea 0x39c05381c50b0e 0xa8c01780b504ce) (w 0x1a3c08d871b0d66 0x29437e83430d46 0xc402d83451352 0x39c3fa40a78c42))))) (q (q (q (q (w 0x1bf41a1868f005e 0x16c1a289a9014a 0xa4c20f40b18062 0x120c222896d0b8a) (w 0x263428d80df01ba 0x1ffc400832d0306 0xa8c3fe83550716 0x253437e83430d1e)) (q (w 0x2c4018805b014a 0x341668048816b 0x46c359884f108a 0xd0c32f86a30d1e) (w 0xc402d80a5129a 0xbac05a86210162 0x3d43e1400d814e 0x29c17580b5001a))) (q (q (w 0xc41a186a30d1e 0xfb43fb400d8162 0xd7c1cc83e500ee 0x60c4c686e50736) (w 0xd543ff8801100e 0x1bf41a1868f0ffa 0x16c1a289a9014a 0x12600680b10062)) (q (w 0xbc42781ef00c1 0x16c08d86b30546 0x12400680b10062 0x71407a83a880c3) (w 0x134175407784ce 0x18410b83290306 0x99c03b8855108a 0xc4058800d0092)))) (q (q (q (w 0xd0c34786a30cbe 0x23a006c2df00b6 0xc9c0e74031805e 0x46c3598605153a) (w 0xa8c01887b90f8e 0x1ee2024c00d0386 0x70c024804d80d2 0xcd41504049801a)) (q (w 0x5ec4b540618ac6 0x120c191832501ba 0x161c24b804702ca 0x1a3c3e28237038a) (w 0xd0c351826704a6 0x1f1c11382eb00b6 0x12400681c30f72 0xa8c74d8362801b))) (q (q (w 0xa82023c00d00b6 0x46c16183350e36 0x17f411386af0c0a 0x57c193879a8093) (w 0x1ee4017819b0326 0x13ca03bc2a30386 0x16c03b804705be 0x23e2fb87cc80ef)) (q (w 0x1ee40e180770312 0x1f1c07787c4814f 0x29c30080b18f9a 0x343dc81c300ee) (w 0xa8c018407780b6 0x3dc3c1403180ee 0x122c23087bf0582 0x4f4284846308ee))))))) (q (q (q (q (q (q (w 0x16c006804709e6 0x1ee401780d10062 0x1bdc0d8400d80ee 0xbc00681510063) (w 0x1b1c29084f4808f 0x109c71f83c30d86 0x8ac32286cb02de 0xca407d89c509f2)) (q (w 0x1f340a581b71642 0x1f2c3dd87c70f8a 0x26a43dc82a3080e 0x1acc01787a111fa) (w 0x34175811b0e72 0xbc0d8840900b6 0x1fe4006c047001a 0x1de0fb8766808f))) (q (q (w 0x1da053c9930aa2 0x1f043de858500fa 0x29c0a888e70b26 0x46c1a186b30d1e) (w 0x101c3e587c5038a 0xbc02d82a30f72 0x1de02381c3001a 0x994152807f12e9)) (q (w 0x1a3c235849717c2 0x149a03ec2c30686 0x86c447407f879a 0xb5414b40a7837e) (w 0x3404c874c816b 0x264358407780ee 0xcc410f87448133 0xadc0d782a70556)))) (q (q (q (w 0xd0c351811b0d66 0x1de03b87cc81a3 0x164c3e2807d0f79 0x1904194800d008e) (w 0x16c08d86b300ee 0x65a02dc1c30f72 0x1a8c3e587c3017a 0x6c402382eb0686)) (q (w 0x6c4741802f00b6 0x11e02d8151005e 0x3602385910019 0x154a023c0210255) (w 0x145c26885750cb6 0x343db405b8f8e 0x794732879a80ef 0x89c3578069085e))) (q (q (w 0xbc3e387b90f76 0x154a06fcc0900fb 0x1f0c11385170062 0x5443e387cb0f76) (w 0x166406f811b0e36 0xc62c9802f1812 0x1abc347832304e9 0x37e11383430c0a)) (q (w 0x37a018c59d0061 0x3bd43cd40e789f2 0x1ee42ed83270ac2 0xbc3d086051352) (w 0x70c3e38c090b32 0x13660481c3009a 0x5f44b883a51d41 0x1e842af8295064a))))) (q (q (q (q (w 0x7140d7846b099a 0x24ec3e087c5044e 0x70c3dc87c70f86 0xc4300802f0c42) (w 0x1360268c090b32 0x1262030c29500c1 0xa1405b40ef993a 0x74020800904fe)) (q (w 0x844e68a62803b 0xc0c2798525077e 0x742ce80219daa 0x39c0268068803b) (w 0x1f1c01787bb001a 0x30242cc87c5038a 0x74034404d8f72 0xbc3dc87bb009a))) (q (q (w 0x30242cc80770062 0x1360bc8e3c803b 0xbc00e84090249 0x54a00ec5930062) (w 0x6b420640318652 0x84404287bf02f2 0x145c3de8a150f8a 0x21fc3e387c30f96)) (q (w 0x1a600e80770692 0x20439f826b004d 0xd2c00983651a1e 0x1bc05087bf00d6) (w 0x25c448880690f82 0x1b841a4887f0f42 0xfc43b380770452 0x1ee43e187bd0f96)))) (q (q (q (w 0x4e01787c7003a 0xbcc19584bd05b5 0x8443df8de905ba 0x1eec3e58a150f8a) (w 0x1ce438d87c70f7a 0x21fc01787c30236 0x4c00e80770692 0x554039879a804f)) (q (w 0x34c01380a11bd2 0x1b841f887670026 0x1f1c08d82290d66 0x1f2c3dc87bb0f7a) (w 0x4e03b802f003a 0x640e80650001 0xd941d088ab0c71 0x1f32000c1470002))) (q (q (w 0x299425884bd0032 0x1d241a186bb08ee 0x4c0e187b90236 0x285420a87c48033) (w 0x117c286835f02f2 0x4c03b84771462 0x1f341cf87c0804f 0xb5a032c7b90f36)) (q (w 0x19455185c91a3e 0x1ee2032c01d08ee 0x299425884cf028a 0x9c0758065142a) (w 0x8a43a4865f0dda 0x7403b811b0686 0x663e180190026 0x7d2013c01d0f79)))))) (q (q (q (q (q (w 0xb0405f832b00be 0x103415e850d057e 0x15443cd4065805e 0x1554231861d0582) (w 0x5e428a806501a6 0x9c1b284150a02 0x21fc1d587c509d2 0x28541a186bb0692)) (q (w 0xb04026402780ee 0x6346cb841502e6 0x1aec01787c5020e 0x9c026c01d0686) (w 0x643df81c30f72 0x1f0c0098077142a 0x2e6c50a856e804f 0x1bb43df87c10756))) (q (q (w 0x4c00e80190452 0x28540264027804e 0xbc3dc80270f76 0x4c00c87bf00ee) (w 0x2ac04740138f86 0x1f2c18480e903ca 0xe3468740198f7a 0x1efc09b84e7019e)) (q (w 0x1b841f887670032 0x46c114887f0e72 0x1ee43dd87bd0692 0x7403b802f0f96) (w 0x12f424c40198026 0x18043dc80b1004f 0x4c00c8a150386 0x1e0a00cc7c70f86)))) (q (q (q (w 0x1cc75a879b02aa 0x1ee400e80510f76 0x1361a186bb005e 0x1963e581e50135) (w 0x194034c7310351 0x1d9c02687bf00d7 0x1eec3de87c707e2 0x4c00e802f0f96)) (q (w 0x7413d404d8032 0x14fa037c0190026 0x2c43dc40738606 0x1bc03981c30c02) (w 0x640268a1509e6 0x1d9a009c7c30026 0xfc40f2801980d2 0x1f4009404d8d5e))) (q (q (w 0x1e6c1d581b880df 0x1ef43e38605064e 0x7403781c30f72 0x1be16f80138026) (w 0x13e406f81c51bf9 0xbc00687b90f76 0x4e3e3801300de 0xbaa037c14f04f5)) (q (w 0xbc3e187bb00d6 0x743de81b90026 0x6da039c59700d7 0x1eec27d81e502be) (w 0xbc009811b0d66 0x104419485c280ef 0x1dc39f87cd036e 0x23f435982df044e))))) (q (q (q (q (w 0xd241a2811b1282 0x1eec3dc87cb00e6 0x1ef4649806b005e 0x2ca035c7c7003a) (w 0x1ac0a88073805e 0x1ae2c880138026 0x1ee455984cf011d 0x16040f2802f0f76)) (q (w 0x4a03bc02f0f76 0x79427f407d8ff2 0x1d9c3dd807d0b02 0x6203bc02f00ee) (w 0x1eec193846b044a 0xcac0f2802f0f72 0x1eec03b879b064e 0x66017807d0f72))) (q (q (w 0x1de00c802f0365 0xce42eb8cbb077d 0x2acc25f84c90696 0x56427d81e51a1e) (w 0x1eec3e5801300ee 0xbc00c809505d6 0x660098591003a 0x11fc4c3805d0579)) (q (w 0x14bc209405d85de 0x299419d85f9099e 0x1de23b8013003a 0xe7424b828d15d9) (w 0x67413b854f03e6 0x1f1449d85db038a 0x18843a6858f03c6 0x1ee430080130b4a)))) (q (q (q (w 0x26a43e187bd0f76 0xd2443f802f0f42 0x37a402e4081803a 0x20406b405d8f06) (w 0xad2042c01d0026 0x185430482c10bae 0x5dc194816b0c3a 0x1f3419d807700f6)) (q (w 0x2d426e83c500ce 0x3e423b83b7010a 0x4c00e807d00ba 0x1edc01787bb0f72) (w 0x3b202ec019001a 0x98424b841501b6 0x86c2c787c51276 0x2043e68329049a))) (q (q (w 0x26a43dd87b90026 0x365c03e802f0f42 0x1f0c00e87bd0032 0x141a03bc05d0f7e) (w 0x7140fe82d316e2 0xc43c1821b043e 0xe4c3e68069049a 0x21fc03e807702e2)) (q (w 0x365c08d83490d66 0x1eec3e1805d0f7e 0x74006802f0f72 0x3603580190026) (w 0x340a880730031 0x8a4370836c801b 0x6607785248027 0x330200ec3070019))))))))) (q (q (q (q (q (q (q (q (w 0xaa4430402f8a9a 0x1ca42e640319096 0x1fac429885503e2 0x216202ec11b0e72) (w 0x4ec09a40318062 0x34148806b801a 0x1de18e800c80e7 0x213203dc2a90f99)) (q (w 0x9cc006407d89d2 0x216118800c8103 0x32047c1d70019 0x224006409b83be) (w 0x28611c800c8113 0x32055c1310019 0x4b400640b1825e 0x2d618a800c8167))) (q (q (w 0x3205bc3190019 0xc6c00640cf863e 0x36e00e826c81af 0x3206fc27d0019) (w 0x47400640118022 0x3a6140800c81cf 0x32075c9030019 0xb6400640ed92be)) (q (w 0x3de17c800c81eb 0x3207cc1db0019 0x301400640fb82b6 0x44e207800c820f) (w 0x3208ec1dd0019 0x3684006411f97da 0x4966e6800c8247 0x72a095c4490019)))) (q (q (q (w 0x1134006412d803a 0x4c6227800c825f 0x3209ac01d0bc9 0x1284006413788de) (w 0x51610a800c8277 0x320a3c36f0019 0x135c00640918122 0x53e3a8800c8297)) (q (w 0x320a9c2210019 0x108400641558ad2 0x59629c800c82b7 0x320b7c22d0019) (w 0x8c006417b85ca 0x5f621c800c8047 0x320c0c3050019 0x7c00641878522))) (q (q (w 0xf601e800c803f 0x320c4c3170019 0x90c00641938482 0xd601a800c832f) (w 0x32005c00b0019 0xa0c006403f807e 0x336066800c833b 0x320d0c5310019)) (q (w 0xac400641a9886e 0x326064800c835b 0x320dbc2b30019 0x1cf400641bd858a) (w 0x49e093800c8383 0x320cfc19f0019 0x22c006414d829a 0x360e4800c8117))))) (q (q (q (q (w 0x3420e1c01d0c9d 0x1314144401d803a 0xa1460c40d1833e 0x33020cfc1b70142) (w 0x38c00441c59daa 0x45a029c21d00a6 0x87402985ff06ba 0x602029c4030862)) (q (w 0x602071c2ed0316 0x1ae44254117898e 0x1f0c6d487c08393 0x1eea0e5c7c50f7a) (w 0x2da0e7c7b70216 0x302017c107005e 0x6da060c45b16f2 0x47a0eac011024e))) (q (q (w 0x440e240d181a2 0x1dac179411f8ff2 0x12f414484aa838b 0xe144bf807c83af) (w 0x17401880d704b6 0x1fe412e80a5129a 0x2241dd83f903ae 0x47460480770376)) (q (w 0x12e413c84a88063 0x13cc092819680bb 0x17c69a8a5105c2 0x11602e821d008a) (w 0x97202ec0e7033d 0x1f63fc805f9812 0xb2092c0310379 0x3cc0ec81b5032a)))) (q (q (q (w 0xb63df8e01069a 0x1d401d809f0335 0x137425f84bb13ee 0x8a4370805508c6) (w 0xc1dd83f90f7e 0x68c0b08091005a 0x11400887f90252 0x49400183bb07f2)) (q (w 0x1dc0188c09142a 0x1f0c03d87c48007 0x3b41a6402d8f8e 0xee03c823e8063) (w 0x30241a489a30395 0xc022ca150376 0x144038407980ee 0x1ef419582db0e7e))) (q (q (w 0x66c3b587c70f76 0x1ce438d87c30f96 0x302402f80030236 0x73c3e5405f80f2) (w 0x1f04208856c80f3 0x1ee3e287cd0f7a 0x6ec001805f1812 0x1cfc3b340038112)) (q (w 0x1dc3fc800280bf 0x1e0c2c581c88007 0x118c3db84790b7e 0x1b45b38a6b07f2) (w 0x330431b85d702f6 0xb4052894d097a 0x22400881bb0ff2 0x30241a489a30396)))))) (q (q (q (q (q (w 0x1f2a036c1bb0112 0xba044c25d038a 0x28540368091833a 0x302408d87390112) (w 0x1dac205406d8ff2 0x28742eb87c70f96 0x3222044c11b0e72 0x97404487cb0ed6)) (q (w 0x2cc60483430d76 0x2d9c51940898006 0x2263fc8088813f 0xb042038cbf0699) (w 0x3411985d70816 0x1f0408183ef07f2 0x1b43fc87c70f7a 0x1ce411486ed09e6))) (q (q (w 0xc08a80890236 0x562001cc09142a 0x7c02d400d82be 0x46c38d87c30f96) (w 0xc50a807d0ff2 0x7e2da806a8007 0x4400f87f90059 0x7e50a80030376)) (q (w 0x16e3e181190f79 0x1ef43e0893b0729 0xd244d18c090f86 0xc73c8d1a80d7) (w 0x1aa036c7f91812 0x7c0368a1500e6 0x16ba00fc7f90006 0x1ae06981d908ee)))) (q (q (q (w 0x302465f8c0706a1 0x7c07f81130ff2 0x1543df401f8006 0xb202ac46308ee) (w 0x6ec02a84dd097a 0x30241dd807707f2 0xc50a82290dc2 0x29aa036c7f9023a)) (q (w 0x1ce0bd855907e6 0x6ec0398d870059 0x1ce0018c09142a 0x1ce0398a150121) (w 0xb0c115804f0259 0x8bc51a843f0dca 0x1f1c3e6879b1276 0x1edc3e2802d0f76))) (q (q (w 0x26a435d80730f86 0x7c50a87a10686 0x13e3fc806d0166 0x72a036ca6b02f5) (w 0x28543d089a90376 0x1dc604804f003e 0x104c1c7831280e7 0x11dc19d8a6506b2)) (q (w 0x2b7202dc05b00fb 0x8fc671817702de 0x2e419d8cf1048a 0x11dc060806d16f2) (w 0x15bc3df406d833a 0xc604806d0113 0x7c50a87a11222 0x1b60398115009e))))) (q (q (q (q (w 0x1b4604807d0111 0x1e844888073022a 0x13c00f8003142a 0x1d452b404f8ff2) (w 0x39c02e81a302ee 0x17603b80ff0022 0x17404180870141 0x3b0c0bb405d81ae)) (q (w 0x5ac03b801105fa 0x12fc25d89f700ba 0x44c00f84dd09c6 0x7e001804f01fe) (w 0x28941fc85ef00a9 0xc604801f0daa 0x1f1406287c6803f 0x12c424f82330bae))) (q (q (w 0x3fc50a87f909ba 0x7c001804f004e 0x1efc03582e2803f 0x7c23184770916) (w 0x7e001804f1812 0xc0c24c80fb0051 0x2854604811f0a4a 0x6ec03b402781fe)) (q (w 0x1fe4013807b00ab 0x13c50a801f1812 0xa424c40278006 0x324a02ec5250606) (w 0x1f342e5879b0756 0x1f143de87c10f8e 0x9c08a851f00ba 0x302450a80ff003e)))) (q (q (q (w 0x7e001804f0ff2 0x27dc27d8a2909d9 0x34bc66f84870916 0x337c00f402782a2) (w 0x7646048012809f 0x13c01384630916 0x7c04a82eb0006 0x196465f83528027)) (q (w 0x120424583bf0c22 0x3fc089802719be 0x7c0a880950026 0x78424740038006) (w 0x20422e80de8027 0x4450a800301ae 0x6ec50a802c803f 0xc0aa801f009f))) (q (q (w 0x5cc016401f80ee 0x440ea8177029a 0xc0718a150376 0x1fe400f807700bb) (w 0xd6c0098a6a803f 0x6dc2c481eb06ae 0x285400180b11b0e 0x4600f80b50022)) (q (w 0x5840884013808a 0xc0088013006a 0x2d40738a1509e6 0x4e0278011803e) (w 0x4c0a3851f0011 0x285427980030022 0x463fc801f01ce 0x20422e4013816e))))))) (q (q (q (q (q (q (w 0x285400880b7008b 0x102a027c003007a 0x46c39c81310582 0x1ac0c5817680d7) (w 0x37c0a484a30bae 0x1f1c279803d009e 0x15c2027ca150006 0x4c12d806b92de)) (q (w 0x13c50a80030036 0x1fe40088003025e 0x2dc009c05d0023 0x70411a818c809f) (w 0x4c00d80ab004e 0x45c15782c1003e 0x37c0718123007a 0x16c02780030022))) (q (q (w 0x37c0918c09007a 0x440718a15009e 0xe16f87f90006 0x1f043cd84b31af5) (w 0x37b404b40118f9a 0x32840ab834c8027 0x116c6148599047a 0x16f405d8005000e)) (q (w 0xc06b803f047e 0x9e0b48758803f 0x33a464089e70aed 0x7643708000809f) (w 0x13c08682290f7e 0x2401b81690146 0x58c124855d0136 0xc0dd85990026)))) (q (q (q (w 0x9a000c08f02ee 0x92400080050126 0x23c2cc81770026 0xb40dd80030136) (w 0x110a000c01f0376 0x1664009800582d2 0x6ec001808f02ee 0x6ec00f802d0002)) (q (w 0x31c05240018296 0x89c44787c28027 0xd2447487b70f8e 0x33a00fc0030f76) (w 0x43dd402784b6 0xb633e81348003 0x154447403783ce 0x89c3e187b7009f))) (q (q (w 0xc1a488e90002 0xb0c15340018f8e 0x1c082405b84be 0x35c278823f0b1e) (w 0x163c000400780ee 0x12542b0845480bb 0xa9c0dd802680db 0x1f143b5818300da)) (q (w 0x233c3e187b70f96 0x4003805d014a 0x2643db40078006 0x1e00080070c02) (w 0x9e12f82c7054d 0x3c2b5804b12d5 0x12e1bd84950abe 0x12c4b6836716b1))))) (q (q (q (q (w 0x26342e0802704d2 0x1f3449d818302fe 0x1f0c4b787cb0f8a 0x2534467834910fe) (w 0x1edc025c003014a 0x1ce003800100ba 0xdec0d281bf00fd 0xf843de407589aa)) (q (w 0xe245c180750b26 0x1f3449d8efb131a 0x21fc4a687c30f8a 0xc02e8349014a) (w 0x1cc30080070b4a 0x19ba000c7b70002 0x111c0f440078582 0xaac06e844112da))) (q (q (w 0x21fc013817f0ed6 0xda405288cf0692 0x223a013c183082a 0x3b40dd87c3177a) (w 0xd24474800100ee 0xdc241405d8006 0x89c30288950592 0x1f1c3dd8183006f)) (q (w 0x4145805d0f86 0xd24474811b0d66 0x1763db85410006 0x5d40a9829d1e01) (w 0x1c9410c804e80e7 0xab405485c4809f 0x1354007896d04d2 0x13c3dd82270906)))) (q (q (q (w 0x3bec2f0851b0f96 0x1f1c3e2893b0306 0x21fc474828b0f86 0x2944a688cf0692) (w 0x4001805d0f6e 0x1760c184cc809f 0x17203ec58f009d 0x93c392405580aa)) (q (w 0xb04165820c80ff 0x1fc3df87bb035e 0x14542c98c791b2e 0x13543e28efb082a) (w 0x60c1a4887f0002 0x1f402580030f86 0x86c752407f809e 0x1c9449d87bb043e))) (q (q (w 0x12c300807f0432 0x13c2d280010516 0x60c03e834910fe 0x25b2025c0030f86) (w 0xaac0f48269002a 0x1ac42038415114a 0x91c3dd821f0f8a 0x188402a82190062)) (q (w 0x5d43e181830096 0x233c02780010516 0x1edc001807d014a 0x12e076834e8063) (w 0x1edc00180550f85 0x1560a8804a809f 0x60c05380270c3d 0x1f0c3e2893b0f76)))))) (q (q (q (q (q (w 0xd24474887f00aa 0xa2c001804f0b1e 0xc43db82eb0002 0x133c07e40278b4a) (w 0x6ec025801e809f 0xc40a8800100ee 0x16641024001804e 0x7e392821909aa)) (q (w 0xe416882f10f05 0x1edc3e3801f0f96 0x163c08d87390f86 0x110c75b401f8006) (w 0x1f2c4c48038804f 0x5dc6f6800502c6 0x1f0c0dd808f00ba 0x52c08d87390f8e))) (q (q (w 0xc2c7801f0f6e 0x7e08783da800b 0x89c11783350059 0x1f1c0c1805b0ea6) (w 0x15043e187cd0f76 0x23a408d86b3000a 0x163c05288cf0692 0x2da002c7b70006)) (q (w 0x82c10c81bb0076 0x6ec083402d8412 0xb60c1837b005a 0xb42cc828f18f1) (w 0xc3e1834911d2 0x662002c005007e 0x23a4467805b006e 0x46c1a480a50d66)))) (q (q (q (w 0xfc402f402d8a82 0xb43dd40318f06 0xc3e18183000a 0x9a44b640058f6e) (w 0x1d42ec817f0b82 0x2944a68b8306f6 0x3bec0c184150712 0x1352016c34910fe)) (q (w 0x1f1477d87c70b56 0x1f0c002834910fe 0xe6409080398006 0x268c2c987c70dca) (w 0xd7c3e6893b0692 0x60c00287c5082a 0xb2025c0030f86 0x10541b385a507c2))) (q (q (w 0xe2016c0030306 0x1ef401687c706fe 0x24ec1a489a30096 0x143e284150f9a) (w 0xb600187c30306 0x8fc01d85b1029d 0xe606680bf016a 0x2b201dc1e90829)) (q (w 0x7fc08581af034e 0x1bf477d894d001e 0x16c01d81bf014a 0x12e1a186a30306) (w 0xaac13480150ca1 0x2fa403a82cd114a 0x16c0258209044e 0x71c1a186a30d1e))))) (q (q (q (q (w 0x1bf477d83890076 0x560c18415014a 0x1eec01c8187005d 0x60c01d81bb002a) (w 0x18843e187c51276 0x140018001005a 0x2a7401840018f6e 0x1dd2002c6b30006)) (q (w 0x1eec039814b1ab6 0x1f1c001811b000a 0x2002c0011e86 0x165c3db80050b22) (w 0x165c00040058002 0xd3c0038782802b 0x362003c16900d2 0x9a016c033011a))) (q (q (w 0xa3c3b340279cfa 0xbe3de87c707e2 0x1f041ff8f1f03a5 0x1efc73c87bd0372) (w 0xc63de81b9005e 0x1f2c01780070f7d 0x1243dd81b90062 0x427c87c70822)) (q (w 0x54001811b0e72 0x16443de80050f9a 0x1edc000859d0002 0xbb40c881808003) (w 0x26c0558076800b 0x60429a8a80800f 0x1c3a00ac2ed16a6 0x4ec246402f82da)))) (q (q (q (w 0xc60478579168a 0x240e080b101ad 0x1c0688031024e 0x1e0c0348db0800f) (w 0xbc28b87bf0056 0x165c3e180070f96 0x400d87bb0f8e 0x11dc1a540078006)) (q (w 0x5cc0bb801508c6 0x181438d81ed0f96 0xf4003811b0d5e 0x1eec2a080030c42) (w 0x1f0c3e380010036 0x31e40fd40078b2e 0xc0c083ab02f2 0x57454a402b8036))) (q (q (w 0x1f2c4b781e510e2 0x1a3c39c82c10056 0xd0c08d86af0f36 0x89c00387cd087e) (w 0x165c3e187bb0f8e 0x1e00180010036 0x182015c04502a5 0x46c35786050e36)) (q (w 0xc601e8e98805f 0x14018802f0f99 0x1c3e28601000b 0x1f1c00d87bb044e) (w 0x13400084f90006 0x400d87bb0f7a 0x1c09980030f8e 0xbe2c880078006)))))))) (q (q (q (q (q (q (w 0x198c0c08703027d 0xcd419882c104ee 0x1bf4300846b035e 0x163c0034031814a) (w 0x7fc100803a8067 0xee01e874c8073 0xeec2578063019d 0x1f04249826e808b)) (q (w 0x1f143de8115008a 0xb04109404987f2 0x243cd817d146a 0x56c02280ab0166) (w 0x42022c01b0f76 0xfe402480450756 0x1bb42b8841f04b6 0x1d9c1a186bb0452))) (q (q (w 0xec3e68031044a 0x163c01787c31276 0x1eec00180070b4a 0xcaa008c0010036) (w 0x60424a82c10c4a 0x1c0c738817903fa 0x1bf430085df0cc6 0xc410f821b014a)) (q (w 0x7fc02281ca8093 0x107c008825b07f2 0x1f3401880490ae2 0xd1435d89a90076) (w 0x163c3e2893b0686 0x6c3dd80070b4a 0xbc3e180030002 0xfe425e8a328023)))) (q (q (q (w 0xc63e1893b083e 0x130c01885d71439 0xc60038033005e 0x40c1378d030a91) (w 0x24ec3e280310f82 0x1ef401983451352 0x3512018c02f0f86 0x15c403686030406)) (q (w 0x10d40a9825b0102 0x1f340188039035e 0x400d87bb000e 0x1bf43e280110f96) (w 0x1f0c0018033014a 0x1a4404e4007805e 0x1ac20f80af01b6 0x1c31085d917be))) (q (q (w 0xcc1a1893b0d76 0xbc3e180110f96 0x6c15180030f76 0x462cc80078002) (w 0x1a017ccdd0301 0x70406b40318b3a 0xf401540338082 0xe623183828057)) (q (w 0x10401980b10011 0x6fc00781428013 0x141c24182090a32 0xaf2007c2270a06) (w 0x3c0bc8181040e 0xb0400d87bb0876 0xac4b7400f84ee 0xffc2df85d7005e))))) (q (q (q (q (w 0x1efc00580090f82 0x18141608295001e 0x1eec1ee87c70d5e 0xd0c347893b0036) (w 0x1f0c052894d0dfa 0xc00887c50062 0x1c2c98001000e 0x1e17781808003)) (q (w 0x1f342eb804f0c69 0x46c39c84470496 0x16043e581e51a1e 0x5443dd81b11d06) (w 0x19a004c00105d6 0x5440048095007e 0xb4004400b8002 0x3c1118782801f))) (q (q (w 0x6c3db800b0f96 0x600082eb0012 0x512004c365003d 0x534138812701e2) (w 0x400185970342 0x155c3b280ce8017 0xbfc3198085026e 0x3b5424d82570932)) (q (w 0x31cc36a400f879e 0x2c2568271001e 0x1f2a005c0011daa 0x343c3e387c31576) (w 0x6c2007c1390f76 0x145c12a400d801a 0x1adc43487c30f96 0x7940068003112a)))) (q (q (q (w 0xdac3e380e10f76 0x2c000858f0b2e 0x1f2c0f28aba8023 0x1f1c3e187bf1a1e) (w 0x165c00680110f76 0x2e001800b0b1e 0x463c182cb0f6d 0x7e0d7821b0039)) (q (w 0x1edc3e187cd0306 0x1eec001800b0002 0x2e3dd80110b2e 0x1a84370803907b1) (w 0x1f0c0c183650556 0x1ef40ec8e830272 0xbac0d887b702b2 0x165c0058151012a))) (q (q (w 0x1abc001400b8006 0x3792008c58f0f8e 0x64c0d48015029a 0x4416081e501f2) (w 0x163c2cb80030f76 0x1f1a005c0010016 0x3a0c3dd87c300ca 0x2c0a882eb0362)) (q (w 0x742005c5970b1e 0x35415540118002 0x1f0c00981830386 0x1a8c3e3821b0b22) (w 0x6ac35781af0b9e 0xb2c00180010686 0x17b2009c7b70f06 0x8a412d86e10eaa)))))) (q (q (q (w 0x3a0c3e58d0f05f6 0x25417581b103b2 0x1edc165801302a2 0x4e00087830f76) (w 0x5da00ac2c10115 0x214407b8145031e 0x29944f384530282 0xf9c1b8802909ba)) (q (w 0x164465d816501ea 0x406f8003029a 0xae3d286ae8053 0x4014806f0265) (w 0x1f1c3dd802b0006 0x37c00180950052 0xae00580130002 0x12016c00102a9))) (q (w 0x1f1c099822709f2 0x1630087c50006 0x1374370846304a1 0xd411483f9093e) (w 0x164465d8d9701ea 0xb40008659000a 0x1efc3dd800b0026 0x58056))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,46),(2,136903023657112),(3,136901479940249),(4,7261949482789720653150694150627350),(5,129206442262680),(6,139101107060769),(7,5030631862444790244975052815982624),(8,1139547610426335447),(9,12886392984),(10,12281856057),(11,1080977172481572918),(12,76473745587107379572523122),(13,1581239),(14,2535583470432526721493883951562784),(15,309519466605533047057358831648),(16,626472924366164553916940410994),(17,12281856078),(18,16980123805),(19,136902150979729),(20,132505581240503),(21,118211325984920),(26,1017933376915955826),(27,53175245398903425531660500433637785632),(31,16980295873),(33,5111783786803820727254096341508210),(35,5132066196407472388682942389018738),(40,995415378846400626),(41,623996741834741925980799418482),(43,36574212297355938035589142),(44,14698422425),(52,1253521),(56,7896026202250874249295),(57,1139542662825025583),(60,1116998272918356000),(61,9298240005717674803242),(79,8744810654212109779150),(82,420),(89,14698127515),(94,93696215596118192817561625),(97,9298276030114432434290),(100,9335034404776009154716),(101,1810632),(111,12282388594),(116,12013690994),(117,106115221569709),(119,76473745551076383328977010),(123,100616455241842),(128,7969961829223347151000),(132,139102919008407),(141,413),(149,134155586691186),(151,12282314866),(153,1080992568866095151),(156,1116998272919207993),(158,1139547610426310770),(160,9298276038360434098290),(169,128654807236655),(170,12282183794),(178,16174719090),(184,139104932995186),(194,139103993299159),(196,124259243548786),(214,623996741834759921135707373615),(215,35737886392352),(216,12886179873),(217,12886155297),(220,16107307087),(230,1253404),(236,117659959230487),(242,136349642924089),(252,139104932954226),(263,9187564044321865908271),(270,120410953375858),(276,428),(305,76473708774696121416556696),(317,1121516168412774514),(323,8855364976075572961327),(327,14429986961),(331,9335174017465445892210),(333,134704335839346),(335,68308773433751125872795686),(348,36573806464473370882072601),(349,7261870225915882372859095769604143),(373,704545),(378,1121515066619011186),(389,16711868623),(412,66528238829624),(417,432),(420,424),(437,1139539913039601778),(446,1116998822540869784),(472,1769672),(501,1540279456911474710),(515,136352328237113),(525,136904768413849),(532,1121523315305283751),(534,1139547610090455154),(536,1099002568590942322),(565,35738154827808),(588,139104932823154),(658,1139547610090717298),(660,1072111387911702669827462397966),(667,14429716633),(701,9335174016363585175666),(704,1286297),(709,544999332492271641),(732,311),(743,292766964819165209),(812,136902083805217),(838,132504104665268),(855,508942495779250208),(880,3514711),(891,16979853469),(894,3449191),(927,16979796113),(1127,3449143),(1140,3481903),(1145,3449175),(1152,1121496924475826326),(1267,14564384972),(1294,16980541659),(1326,1802329),(1595,79170139185167),(1637,1135028616763613340),(1643,7969961829223346929810),(1671,136349643120727),(1712,1117005966950203505),(1713,12953329680),(1731,16980476123),(1739,126457662332999),(1852,136903896080529),(1885,134154512908402),(1898,139104933027954)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573787 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xfac069851101ed 0x3aec09583f909e6 0xce411485d70dc2 0x143e581e51a1e) (w 0x37c01587bb0f7e 0x16000800b0026 0x1aba005c00102e1 0x60c00e40138596)) (q (w 0x413d401d866a 0xb62cc80048057 0x82017c59d0009 0x13cc0028ed50862) (w 0x86000802d005e 0x8409c86af0f75 0xf7401180030f8e 0x12010c001000a))) (q (q (w 0x8601080318b26 0x14940748a1d01dd 0xb42798ed5085a 0x3c0108001005e) (w 0x843df8003005e 0x400283dd0046 0x1f1a006c00d0062 0x1eec3c187b70026)) (q (w 0x400283dd0046 0x173a007c5910006 0x1f0c3e682cb003a 0x1edc00080030f06) (w 0xf74011800f0f76 0x360068001000a 0x1f0c007c5b90179 0x19643e587830b3a)))) (q (q (q (w 0xc00682eb0f6e 0x400283dd0046 0xdac0288184800b 0x360008005007e) (w 0x424c801100a1 0x87425e809e8023 0x402009c03f1b0e 0xfc00d80c90536)) (q (w 0x35842c58016803b 0x175c0b4801d08c6 0x1cc3e3826306fa 0x1e0c00185910022) (w 0x4c00d803f004a 0x279a008c001000a 0x18d4099801d0afa 0x4c02886370022))) (q (q (w 0xc01f800d004a 0xa1a006c0050002 0x1edc00187c3051e 0x165c002801b0b1e) (w 0x2600480028023 0x1d9c6b18e790085 0x343de87c707e2 0x14000858f0b2e)) (q (w 0x1f0c15c87ca8027 0x165c00187831b2e 0x1edc00980110f7e 0x9a008c0050036) (w 0x16443de81b902d2 0x18443464013800a 0x6c10e843119ae 0x4cc015818902ca))))) (q (q (q (q (w 0x13cc0018001000a 0x1efc0ec8008802f 0x233c47986fd002e 0x1ef43db87c3014a) (w 0x44002801b0026 0x76423480568013 0xb440dc828f0f7e 0x1e0c3de87b70f96)) (q (w 0x1400d80010b22 0x14452e40138012 0x1c41688053053e 0x1edc3e187cb0306) (w 0x4c27987830f7a 0xc00680110012 0x26002801b0002 0x3ac0a9400d8b3a))) (q (q (w 0xab4155825b0582 0xc2c0ec40118006 0x233c3e181830022 0x342cc8003014a) (w 0x1edc002801b0012 0x1f1a008c0050036 0x1bf43df85930576 0x29400782d1119e)) (q (w 0xc3c187c30f96 0x1edc00680110012 0x7e2002c0050036 0x417a857b0af2) (w 0xcdc0e64009800a 0x142458008801b 0x1cfc3b3822500f2 0x2600187bb000a)))) (q (q (q (w 0x18743e3852f0761 0x101c161848b006e 0x7c35988e90582 0x243e6811b0692) (w 0x1edc2cb87c30306 0x1400080030f76 0x540d740098a82 0x1eec3e3800f844e)) (q (w 0x400180090b1e 0x6c42c080048013 0x11c14b40098012 0x1494074801908fe) (w 0x460028001085a 0x14000848b0279 0x5600084988027 0x2c00a84bd0021))) (q (q (w 0x89403c801309e6 0xc39f87bb0ece 0x11aa005c009000a 0x1a43b38225001a) (w 0xc00587bb0f9a 0x2e00281b3000a 0x39410784290265 0x240417780070836)) (q (w 0x37c00280030916 0x1e000802307ba 0xa006c0b302a9 0x1ea007c001001e) (w 0x1bdc09781bb001a 0x1f1c00781510362 0x401183dd0b22 0x363dd80090016)))))) (q (q (w 0x50411281090a51 0x1d9c63b803502ca 0x3c3e380690052 0xd0c06f83dd000a) (w 0x3e00180010046 0x6c437b80c30359 0x34279800f02a2 0x2c06f80070f76)) (q (w 0x600080030012 0xe00080590009 0x13842c08ccb0195 0x59c29b803f0006) (w 0x1000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h31 h40 h55 h59 h61 h79 h94 h95 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2573787 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4061,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1135,Z2080,Z3071⟩,⟨Z319,Z1280,(R u112 Z2261 112),Z3517⟩,⟨Z588,Z1442,(R (R Z2615 u55 55) u59 59),Z3792⟩,⟨Z934,(R Z1796 u97 97),Z2795,Z3918⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4109,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1188,(R u34 Z2119 34),Z3177⟩,⟨(R Z403 u104 104),(R Z1337 u94 94),Z2311,Z3578⟩,⟨Z638,(R (R Z1499 u95 95) u125 125),Z2664,Z3829⟩,⟨(R u18 Z974 18),Z1867,(R u127 (R u119 Z2852 119) 127),Z3946⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4131,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1218,Z2179,(R u63 Z3268 63)⟩,⟨(R u65 Z450 65),Z1394,Z2361,Z3633⟩,⟨Z695,Z1618,Z2700,Z3862⟩,⟨Z1032,(R u40 (R u34 Z1906 34) 40),(R (R Z2934 u59 59) u61 61),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4167,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1242,(R (R Z2222 u111 111) u123 123),Z3341⟩,⟨Z541,Z1421,(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3722⟩,⟨(R u112 Z819 112),Z1752,Z2753,Z3886⟩,⟨(R Z1072 u81 81),(R u40 Z1965 40),Z2977,Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4067,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1154 u31 31) u55 55),Z2093,(R Z3094 u59 59)⟩,⟨Z333,(R Z1286 u81 81),(R u112 Z2267 112),Z3538⟩,⟨Z598,Z1452,(R u119 Z2621 119),Z3801⟩,⟨(R Z940 u17 17),(R u34 Z1802 34),(R Z2802 u114 114),Z3925⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4113,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1192,(R u98 Z2145 98),(R Z3199 u61 61)⟩,⟨(R u1 Z421 1),(R (R Z1364 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3593⟩,⟨Z652,Z1504,Z2678,Z3835⟩,⟨(R u82 Z997 82),Z1880,Z2872,Z3955⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4155,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1225,(R Z2193 u59 59),Z3317⟩,⟨Z472,Z1399,(R u112 Z2368 112),Z3642⟩,⟨Z719,(R Z1631 u31 31),(R (R Z2721 u55 55) u61 61),Z3873⟩,⟨Z1043,(R u40 (R u34 Z1916 34) 40),Z2947,(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z261,Z1251,Z2233,Z3437⟩,⟨Z548,Z1427,Z2499,Z3737⟩,⟨(R u112 Z823 112),Z1766,Z2761,Z3900⟩,⟨(R u18 Z1087 18),(R u119 Z1996 119),Z2992,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4074,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u119 Z1162 119),Z2103,Z3113⟩,⟨(R Z348 u79 79),(R u18 Z1296 18),Z2276,Z3553⟩,⟨Z616,(R (R Z1471 u31 31) u61 61),(R u119 Z2633 119),Z3809⟩,⟨Z952,(R u98 Z1839 98),(R u127 (R u119 Z2837 119) 127),Z3934⟩⟩,⟨⟨⟨Z158,Z4120,Z158,Z158⟩,Z1202,(R u98 Z2154 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z434 65),Z1370,Z2329,Z3613⟩,⟨Z664,Z1513,Z2691,Z3841⟩,⟨(R u82 Z1007 82),Z1892,(R u119 Z2889 119),Z3959⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4159,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1229,Z2198,Z3325⟩,⟨(R Z510 u66 66),Z1404,Z2375,Z3684⟩,⟨Z777,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u119 Z2727 119),Z3877⟩,⟨Z1051,(R u98 Z1937 98),(R (R Z2960 u123 123) u125 125),Z4019⟩⟩,⟨⟨Z287,(R Z1260 u17 17),Z2252,Z3488⟩,⟨(R Z560 u79 79),Z1432,Z2525,Z3756⟩,⟨(R u82 Z906 82),Z1780,(R Z2778 u50 50),Z3906⟩,⟨(R u82 Z1109 82),(R u40 Z2021 40),Z2998,Z4048⟩⟩⟩,⟨⟨⟨⟨Z113,Z4078,Z113,Z113⟩,Z1182,(R Z2112 u97 97),(R (R Z3120 u123 123) u128 128)⟩,⟨Z396,Z1311,(R Z2300 u61 61),Z3572⟩,⟨Z625,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2653,Z3823⟩,⟨(R Z964 u81 81),Z1852,(R u127 (R u119 Z2846 119) 127),Z3939⟩⟩,⟨⟨⟨Z174,Z4127,Z174,Z174⟩,Z1213,(R u98 Z2163 98),(R u63 Z3235 63)⟩,⟨(R u65 Z443 65),(R (R Z1389 u95 95) u123 123),(R u112 Z2356 112),Z3617⟩,⟨(R Z668 u79 79),Z1519,(R Z2695 u114 114),Z3858⟩,⟨Z1021,(R Z1900 u97 97),Z2912,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4163,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1233,(R (R Z2217 u111 111) u123 123),Z3333⟩,⟨Z521,Z1411,(R u63 Z2399 63),Z3716⟩,⟨Z794,(R u98 Z1736 98),Z2736,Z3882⟩,⟨Z1059,(R u98 Z1950 98),Z2966,Z4030⟩⟩,⟨⟨Z303,Z1268,(R u112 Z2256 112),Z3495⟩,⟨Z565,Z1438,Z2594,Z3784⟩,⟨Z917,Z1790,Z2788,Z3914⟩,⟨(R Z1126 u94 94),Z2064,(R Z3013 u114 114),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1141,Z2083,Z3086⟩,⟨Z329,(R Z1282 u81 81),(R u112 Z2262 112),Z3521⟩,⟨Z590,Z1444,(R (R Z2616 u55 55) u59 59),Z3794⟩,⟨Z935,Z1799,Z2799,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4110,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1189,(R u34 Z2122 34),Z3194⟩,⟨(R Z404 u104 104),Z1341,Z2320,Z3579⟩,⟨(R Z639 u15 15),Z1501,Z2665,Z3830⟩,⟨(R u18 Z981 18),Z1868,(R u119 Z2855 119),Z3949⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4132,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1222,Z2181,(R u63 Z3269 63)⟩,⟨(R u65 Z452 65),Z1395,Z2363,Z3635⟩,⟨Z697,(R Z1628 u31 31),Z2707,Z3864⟩,⟨Z1037,(R u34 Z1910 34),(R (R Z2935 u59 59) u61 61),(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z239 65),Z1245,Z2223,Z3349⟩,⟨Z542,Z1424,(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3724⟩,⟨Z820,Z1754,Z2755,Z3895⟩,⟨Z1076,Z1969,Z2978,Z4035⟩⟩⟩,⟨⟨⟨⟨Z88,Z4068,Z88,Z88⟩,(R (R Z1155 u31 31) u55 55),Z2094,(R Z3096 u59 59)⟩,⟨Z342,Z1288,(R u112 Z2268 112),Z3539⟩,⟨Z601,Z1455,Z2623,Z3803⟩,⟨(R Z941 u17 17),(R u40 (R u34 Z1811 34) 40),(R Z2804 u114 114),Z3928⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4114,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1197,(R u98 Z2148 98),(R Z3200 u61 61)⟩,⟨(R u1 Z423 1),(R (R Z1366 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3594⟩,⟨Z653,Z1506,Z2681,Z3837⟩,⟨(R u82 Z998 82),Z1882,(R u40 Z2878 40),Z3956⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4156,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1226,(R Z2194 u59 59),Z3318⟩,⟨Z497,Z1400,(R u112 Z2369 112),Z3644⟩,⟨(R Z720 u94 94),Z1649,(R (R Z2722 u55 55) u61 61),Z3874⟩,⟨(R Z1044 u17 17),(R u40 (R u34 Z1917 34) 40),Z2948,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z262,Z1254,Z2239,Z3439⟩,⟨Z554,Z1428,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3738⟩,⟨(R Z824 u79 79),(R Z1768 u33 33),Z2762,Z3901⟩,⟨(R u18 Z1089 18),(R u119 Z2000 119),Z2994,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4075,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u119 Z1168 119),Z2106,Z3117⟩,⟨(R Z352 u79 79),(R u18 Z1297 18),Z2283,Z3559⟩,⟨Z617,(R (R Z1473 u31 31) u61 61),(R Z2644 u123 123),Z3810⟩,⟨Z960,(R u98 Z1840 98),(R u127 (R u119 Z2840 119) 127),Z3935⟩⟩,⟨⟨⟨Z159,Z4121,Z159,Z159⟩,Z1210,(R u98 Z2157 98),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z437 65),Z1375,Z2339,Z3614⟩,⟨(R Z665 u79 79),Z1514,Z2692,Z3847⟩,⟨(R u82 Z1009 82),Z1893,(R u119 Z2892 119),Z3960⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4160,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1230,Z2200,Z3327⟩,⟨Z512,Z1406,Z2380,Z3686⟩,⟨Z788,(R (R Z1657 u95 95) u128 128),(R u119 Z2729 119),Z3879⟩,⟨Z1052,(R u98 Z1938 98),(R (R Z2961 u123 123) u125 125),Z4022⟩⟩,⟨⟨Z288,Z1262,Z2253,Z3489⟩,⟨(R Z561 u79 79),Z1433,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3763⟩,⟨(R u82 Z907 82),Z1781,(R Z2779 u50 50),Z3907⟩,⟨(R u82 Z1114 82),(R u40 Z2027 40),Z3003,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4103,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1184,(R Z2114 u97 97),(R Z3121 u123 123)⟩,⟨Z400,(R u82 Z1316 82),(R Z2302 u61 61),Z3574⟩,⟨Z626,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2654,Z3826⟩,⟨(R Z966 u81 81),Z1854,(R u127 (R u119 Z2847 119) 127),(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨⟨Z177,Z4128,Z177,Z177⟩,Z1214,Z2170,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z446 65),(R (R Z1390 u95 95) u123 123),(R u112 Z2357 112),Z3619⟩,⟨(R Z670 u79 79),Z1520,(R Z2696 u114 114),Z3859⟩,⟨Z1023,(R Z1901 u97 97),Z2922,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4164,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1235,(R (R Z2219 u111 111) u123 123),Z3335⟩,⟨Z522,Z1412,(R u112 Z2474 112),Z3718⟩,⟨Z814,(R u98 Z1739 98),(R u119 Z2739 119),Z3883⟩,⟨Z1063,(R Z1955 u104 104),Z2968,Z4031⟩⟩,⟨⟨Z306,Z1273,Z2257,Z3496⟩,⟨Z572,Z1439,Z2597,Z3786⟩,⟨Z922,Z1792,Z2789,Z3915⟩,⟨Z1129,Z2070,(R Z3015 u114 114),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1151 u31 31) u55 55),(R Z2089 u33 33),(R Z3092 u59 59)⟩,⟨Z330,(R Z1283 u81 81),Z2265,Z3524⟩,⟨Z596,Z1446,(R (R Z2619 u55 55) u59 59),Z3799⟩,⟨Z936,(R u40 (R u34 Z1800 34) 40),(R Z2800 u114 114),Z3923⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4111,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1190,(R u34 Z2125 34),Z3195⟩,⟨(R Z405 u104 104),Z1343,(R (R Z2323 u111 111) u125 125),Z3589⟩,⟨Z650,Z1502,(R Z2671 u50 50),Z3832⟩,⟨(R u18 Z983 18),Z1872,Z2859,Z3950⟩⟩,⟨⟨⟨Z194,Z4153,Z194,Z194⟩,Z1223,Z2185,(R u63 Z3271 63)⟩,⟨Z460,Z1397,Z2365,Z3639⟩,⟨Z699,(R Z1629 u31 31),Z2710,Z3866⟩,⟨Z1038,(R u34 Z1911 34),(R (R Z2938 u59 59) u61 61),(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨Z244,Z1247,Z2226,Z3432⟩,⟨Z546,Z1425,(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3733⟩,⟨(R u112 Z821 112),Z1763,Z2756,Z3896⟩,⟨(R u18 Z1077 18),Z1971,(R Z2989 u50 50),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4069,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1156,Z2096,Z3111⟩,⟨Z345,(R u18 Z1290 18),Z2269,Z3540⟩,⟨Z610,(R (R Z1469 u31 31) u61 61),(R u119 Z2627 119),Z3805⟩,⟨Z948,(R u98 Z1827 98),(R Z2805 u114 114),Z3929⟩⟩,⟨⟨⟨Z139,Z4118,Z139,Z139⟩,Z1198,(R u98 Z2151 98),(R Z3201 u61 61)⟩,⟨(R u1 Z424 1),(R (R Z1367 u31 31) u59 59),(R Z2327 u125 125),Z3595⟩,⟨Z654,Z1507,Z2682,Z3839⟩,⟨(R u82 Z999 82),Z1886,(R Z2881 u55 55),Z3957⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4157,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1227,(R Z2195 u59 59),Z3321⟩,⟨(R Z507 u66 66),Z1401,(R u112 Z2370 112),Z3665⟩,⟨(R Z721 u94 94),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2724 u55 55) u61 61),Z3875⟩,⟨(R Z1046 u17 17),(R u34 Z1922 34),Z2958,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z276,(R Z1256 u17 17),Z2243,Z3445⟩,⟨Z558,Z1429,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3739⟩,⟨(R u18 Z890 18),Z1777,Z2767,Z3902⟩,⟨(R u18 Z1094 18),(R (R Z2006 u104 104) u111 111),Z2995,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4076,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u119 Z1171 119),Z2109,(R (R Z3118 u123 123) u128 128)⟩,⟨Z353,(R u18 Z1299 18),(R Z2297 u61 61),Z3560⟩,⟨Z618,Z1490,Z2647,Z3813⟩,⟨Z961,(R u98 Z1841 98),(R u127 (R u119 Z2841 119) 127),Z3936⟩⟩,⟨⟨⟨Z172,Z4122,Z172,Z172⟩,Z1211,(R u98 Z2160 98),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z440 65),Z1381,Z2348,Z3615⟩,⟨(R Z666 u79 79),Z1515,Z2693,Z3849⟩,⟨(R u82 Z1010 82),Z1898,Z2898,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4161,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1231,Z2205,Z3328⟩,⟨Z515,Z1407,(R u63 Z2394 63),Z3691⟩,⟨Z789,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u119 Z2730 119),Z3880⟩,⟨Z1057,(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),Z4028⟩⟩,⟨⟨(R Z298 u66 66),Z1265,(R u112 Z2254 112),Z3491⟩,⟨(R Z563 u79 79),Z1436,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3765⟩,⟨(R u82 Z910 82),Z1782,Z2781,Z3912⟩,⟨(R u82 Z1115 82),(R u40 Z2030 40),Z3004,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4104,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1185,(R Z2115 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z401 u104 104),(R u82 Z1323 82),Z2307,Z3575⟩,⟨Z628,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2655,Z3827⟩,⟨(R u18 Z971 18),Z1855,(R u127 (R u119 Z2849 119) 127),Z3944⟩⟩,⟨⟨⟨Z185,Z4129,Z185,Z185⟩,Z1216,Z2171,(R u63 Z3265 63)⟩,⟨(R u65 Z447 65),(R (R Z1392 u95 95) u123 123),(R u112 Z2358 112),Z3620⟩,⟨Z671,Z1606,(R Z2697 u114 114),Z3860⟩,⟨Z1025,(R Z1903 u97 97),Z2932,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4165,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1236,(R Z2220 u123 123),Z3337⟩,⟨Z528,Z1413,(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3719⟩,⟨(R u112 Z816 112),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u119 Z2742 119),Z3884⟩,⟨Z1064,Z1958,Z2969,Z4032⟩⟩,⟨⟨Z310,Z1274,Z2258,Z3498⟩,⟨Z584,Z1440,Z2598,Z3787⟩,⟨Z924,(R Z1794 u97 97),Z2793,Z3916⟩,⟨Z1130,Z2074,(R Z3016 u114 114),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4064,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1153 u31 31) u55 55),Z2091,(R Z3093 u59 59)⟩,⟨Z332,(R Z1285 u81 81),(R u112 Z2266 112),Z3536⟩,⟨Z597,Z1447,(R (R Z2620 u55 55) u59 59),Z3800⟩,⟨Z937,(R u34 Z1801 34),(R Z2801 u114 114),Z3924⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4112,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1191,(R u34 Z2134 34),(R Z3198 u61 61)⟩,⟨(R u1 Z420 1),(R (R Z1363 u31 31) u59 59),(R Z2324 u111 111),Z3591⟩,⟨Z651,Z1503,(R Z2673 u50 50),Z3833⟩,⟨(R u18 Z985 18),(R Z1874 u33 33),(R u40 Z2871 40),Z3951⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4154,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1224,(R Z2191 u59 59),(R u63 Z3273 63)⟩,⟨Z471,Z1398,(R u112 Z2367 112),Z3641⟩,⟨Z701,(R Z1630 u31 31),Z2719,Z3868⟩,⟨Z1039,(R u34 Z1912 34),Z2946,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z249,Z1248,Z2231,Z3433⟩,⟨Z547,Z1426,Z2488,Z3735⟩,⟨(R u112 Z822 112),Z1765,Z2757,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u18 Z1081 18),(R Z1984 u55 55),(R Z2991 u50 50),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4073,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u119 Z1159 119),Z2102,Z3112⟩,⟨(R Z347 u79 79),(R u18 Z1293 18),Z2273,Z3543⟩,⟨Z612,(R (R Z1470 u31 31) u61 61),(R u119 Z2632 119),Z3806⟩,⟨Z951,(R u98 Z1828 98),(R u127 (R u119 Z2834 119) 127),Z3930⟩⟩,⟨⟨⟨Z146,Z4119,Z146,Z146⟩,Z1200,(R u98 Z2152 98),Z3220⟩,⟨(R u1 Z426 1),Z1369,(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨Z663,Z1510,Z2690,Z3840⟩,⟨(R u82 Z1000 82),Z1887,(R u119 Z2886 119),Z3958⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4158,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1228,(R Z2196 u59 59),Z3324⟩,⟨(R Z509 u66 66),Z1402,(R u112 Z2371 112),Z3670⟩,⟨(R Z722 u94 94),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2726 u55 55) u61 61),Z3876⟩,⟨(R Z1048 u17 17),(R u98 Z1936 98),(R (R Z2959 u123 123) u125 125),Z4017⟩⟩,⟨⟨Z283,(R Z1259 u17 17),(R u112 Z2250 112),Z3458⟩,⟨(R Z559 u79 79),Z1430,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3741⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1779,Z2768,Z3903⟩,⟨(R u82 Z1103 82),(R u40 Z2015 40),Z2997,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4077,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1176 u95 95),(R Z2111 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u40 Z360 40),(R u18 Z1303 18),(R Z2299 u61 61),Z3564⟩,⟨Z624,(R (R Z1494 u94 94) u95 95),Z2652,Z3817⟩,⟨Z963,(R Z1850 u104 104),(R u127 (R u119 Z2843 119) 127),Z3938⟩⟩,⟨⟨⟨Z173,Z4123,Z173,Z173⟩,Z1212,(R u98 Z2161 98),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z441 65),(R Z1388 u95 95),Z2349,Z3616⟩,⟨(R Z667 u79 79),Z1516,(R Z2694 u114 114),Z3854⟩,⟨(R u82 Z1011 82),(R Z1899 u97 97),(R (R Z2911 u104 104) u128 128),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4162,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1232,Z2211,Z3331⟩,⟨Z516,Z1410,(R u63 Z2396 63),Z3697⟩,⟨Z791,(R u98 Z1735 98),Z2733,Z3881⟩,⟨Z1058,(R u98 Z1949 98),Z2965,Z4029⟩⟩,⟨⟨Z300,Z1267,(R u112 Z2255 112),Z3493⟩,⟨(R Z564 u79 79),Z1437,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3774⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1789,Z2787,Z3913⟩,⟨(R u82 Z1121 82),(R (R u40 Z2033 40) u48 48),Z3010,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4108,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1187,(R Z2116 u97 97),(R Z3123 u128 128)⟩,⟨(R Z402 u104 104),(R u82 Z1329 82),Z2309,Z3577⟩,⟨Z637,(R (R Z1498 u94 94) u125 125),Z2656,Z3828⟩,⟨(R u18 Z972 18),Z1866,(R u127 (R u119 Z2850 119) 127),Z3945⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4130,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1217,Z2175,(R u63 Z3266 63)⟩,⟨(R u65 Z449 65),(R (R Z1393 u95 95) u123 123),(R u112 Z2359 112),Z3632⟩,⟨Z694,Z1617,(R Z2699 u114 114),Z3861⟩,⟨Z1027,Z1905,(R (R Z2933 u59 59) u61 61),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4166,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1239,(R (R Z2221 u111 111) u123 123),Z3339⟩,⟨Z532,Z1414,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3721⟩,⟨(R u112 Z818 112),Z1746,(R Z2751 u125 125),Z3885⟩,⟨Z1069,(R u40 Z1959 40),Z2972,Z4033⟩⟩,⟨⟨Z316,Z1277,Z2259,Z3506⟩,⟨Z587,Z1441,Z2610,Z3789⟩,⟨Z926,(R Z1795 u97 97),Z2794,Z3917⟩,⟨Z1132,Z2076,(R Z3017 u114 114),Z4060⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
