import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2501563 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 8560262142083443769480) (lf 3506487) (lf 141838208024582)) (node (lf 120409073868939) (lf 14832804051) (lf 3539325) (lf 120409073868939)) (node (lf 1053944578930204810) (lf 123709890896033) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 170428060811302) (lf 203417436438578) (lf 170428060811302) (lf 170428060811302))) (node (node (lf 11476787339) (lf 14027432139) (lf 3408215) (lf 11476787339)) (node (lf 4362346513) (lf 1794139) (lf 128653330300956) (lf 4362346513)) (node (lf 97318524510351) (lf 16175145161) (lf 97318524510351) (lf 97318524510351)) (node (lf 1414162721943142426) (lf 2072701) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 113811198713999) (lf 113813011087502) (lf 3424615) (lf 113811198713999)) (node (lf 3154452519) (lf 68725987057693) (lf 123158187999296) (lf 3154452519)) (node (lf 106114751783085) (lf 13429788193594314162220) (lf 106114751783085) (lf 106114751783085)) (node (lf 95507501207548606221221916) (lf 8658067553) (lf 95507501207548606221221916) (lf 95507501207548606221221916))) (node (node (lf 14161436819) (lf 132506252353737) (lf 3506545) (lf 14161436819)) (node (lf 15637881001) (lf 139103053717661) (lf 15637881001) (lf 15637881001)) (node (lf 3557187603) (lf 13577380161132188991536) (lf 3557187603) (lf 3557187603)) (node (lf 1745101) (lf 3490077) (lf 1745101) (lf 1745101)))) (node (node (node (lf 9799024774) (lf 120410416455883) (lf 3244349) (lf 9799024774)) (node (lf 51131384569883) (lf 14832803989) (lf 3441023) (lf 51131384569883)) (node (lf 3288702989) (lf 123709823778976) (lf 3288702989) (lf 3288702989)) (node (lf 1515577) (lf 1675407238955171892) (lf 1515577) (lf 1515577))) (node (node (lf 13624500363) (lf 15906513101) (lf 3539287) (lf 13624500363)) (node (lf 106113677893777) (lf 12765570287405265141786) (lf 1572928) (lf 106113677893777)) (node (lf 96768768655502) (lf 59930564976683) (lf 96768768655502) (lf 96768768655502)) (node (lf 12550815898) (lf 14020102025498824900700) (lf 12550815898) (lf 12550815898))) (node (node (lf 44533509398543) (lf 62127843434513) (lf 3359083) (lf 44533509398543)) (node (lf 11678318759) (lf 139103322218715) (lf 119860592590926) (lf 11678318759)) (node (lf 106114751783057) (lf 139104127639757) (lf 106114751783057) (lf 106114751783057)) (node (lf 11806492703664571351072) (lf 8657838145) (lf 11806492703664571351072) (lf 11806492703664571351072))) (node (node (lf 1237138) (lf 8855378520966094717072) (lf 3424627) (lf 1237138)) (node (lf 58827026554891) (lf 6510338139) (lf 58827026554891) (lf 58827026554891)) (node (lf 12483723443) (lf 132507057856689) (lf 12483723443) (lf 12483723443)) (node (lf 581639) (lf 3260709) (lf 581639) (lf 581639)))) (node (node (node (lf 13355835527) (lf 129206509461643) (lf 3547567) (lf 13355835527)) (node (lf 121506840682651) (lf 188022797303890) (lf 1179664) (lf 121506840682651)) (node (lf 15906250925) (lf 196819561496646) (lf 15906250925) (lf 15906250925)) (node (lf 532537) (lf 2007273) (lf 532537) (lf 532537))) (node (node (lf 918828891648401546) (lf 12322848423588720623686) (lf 3490139) (lf 918828891648401546)) (node (lf 105563922071696) (lf 120960977617050) (lf 1917034) (lf 105563922071696)) (node (lf 35737416622121) (lf 1630361895557480490) (lf 35737416622121) (lf 35737416622121)) (node (lf 35738222026781) (lf 139104664527069) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 97317584773263) (lf 123709085573321) (lf 3539307) (lf 97317584773263)) (node (lf 7046832169) (lf 139103053766861) (lf 123159932829786) (lf 7046832169)) (node (lf 132503030833297) (lf 132507057627309) (lf 132503030833297) (lf 132503030833297)) (node (lf 106115221553312) (lf 3350935) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 1269787) (lf 679955) (lf 3277173) (lf 1269787)) (node (lf 129204361732267) (lf 6376087631) (lf 129204361732267) (lf 129204361732267)) (node (lf 3825639445) (lf 132506990739632) (lf 3825639445) (lf 3825639445)) (node (lf 7047028807) (lf 3408175) (lf 7047028807) (lf 7047028807)))) (node (node (node (lf 2885804043) (lf 1053962173263995018) (lf 3342661) (lf 2885804043)) (node (lf 2214830097) (lf 6510288969) (lf 131951059927056) (lf 2214830097)) (node (lf 1360113478899417126) (lf 1908841) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 1531963) (lf 1908921) (lf 1531963) (lf 1531963))) (node (node (lf 43433863536651) (lf 114363102478534) (lf 3490145) (lf 43433863536651)) (node (lf 1482921) (lf 1810525) (lf 123157785346106) (lf 1482921)) (node (lf 62126769446957) (lf 129758144315562) (lf 62126769446957) (lf 62126769446957)) (node (lf 68723570860061) (lf 16980476124) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 10403094675) (lf 132505178595473) (lf 3285391) (lf 10403094675)) (node (lf 15637749927) (lf 123709890928797) (lf 128657893703776) (lf 15637749927)) (node (lf 132504104607889) (lf 1135039063399170220) (lf 132504104607889) (lf 132504104607889)) (node (lf 106115221553312) (lf 3547567) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 102814874558611) (lf 7852433491) (lf 3187075) (lf 102814874558611)) (node (lf 129204361715851) (lf 106390194929471084095537184) (lf 129204361715851) (lf 129204361715851)) (node (lf 12416622741) (lf 7852417075) (lf 12416622741) (lf 12416622741)) (node (lf 15638012103) (lf 3522863) (lf 15638012103) (lf 15638012103))))) (node (node (node (node (lf 1138823) (lf 1663051) (lf 3522871) (lf 1138823)) (node (lf 837755303000948874) (lf 16443416787) (lf 3359103) (lf 837755303000948874)) (node (lf 1417261) (lf 123709622460577) (lf 1417261) (lf 1417261)) (node (lf 20804206642) (lf 203416228479026) (lf 20804206642) (lf 20804206642))) (node (node (lf 13624270987) (lf 14832738507) (lf 3424599) (lf 13624270987)) (node (lf 6509830161) (lf 12765570287955625001034) (lf 131951865233436) (lf 6509830161)) (node (lf 792729753094504590) (lf 16175145129) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 102816351084699) (lf 68727329366109) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 113811198697611) (lf 1712209) (lf 3457383) (lf 113811198697611)) (node (lf 3154436103) (lf 68725718491165) (lf 128655746220096) (lf 3154436103)) (node (lf 132503030849709) (lf 139104396091627) (lf 132503030849709) (lf 132503030849709)) (node (lf 1581121) (lf 8658067521) (lf 1581121) (lf 1581121))) (node (node (lf 3557007381) (lf 123709085524113) (lf 3539313) (lf 3557007381)) (node (lf 1400875) (lf 139103053652125) (lf 1400875) (lf 1400875)) (node (lf 483379) (lf 13577312604388730732592) (lf 483379) (lf 483379)) (node (lf 14228750536) (lf 3522845) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 2617368583) (lf 129206509478091) (lf 3375425) (lf 2617368583)) (node (lf 85837127537679366701088780) (lf 9003002018649834406036) (lf 3473791) (lf 85837127537679366701088780)) (node (lf 7315267629) (lf 123709555343520) (lf 7315267629) (lf 7315267629)) (node (lf 4362543157) (lf 16980549845) (lf 4362543157) (lf 4362543157))) (node (node (lf 15944059559947) (lf 15906611405) (lf 3359067) (lf 15944059559947)) (node (lf 123705863938193) (lf 121510733373595) (lf 1687630) (lf 123705863938193)) (node (lf 96218677297294) (lf 1630362445917470794) (lf 96218677297294) (lf 96218677297294)) (node (lf 12550750362) (lf 14020102025498824900668) (lf 12550750362) (lf 12550750362))) (node (node (lf 82209907429036952849072136) (lf 62128917192721) (lf 3391851) (lf 82209907429036952849072136)) (node (lf 11275657350) (lf 123709890977949) (lf 123159127523406) (lf 11275657350)) (node (lf 132504104607919) (lf 139104127639725) (lf 132504104607919) (lf 132504104607919)) (node (lf 11806492703664571285536) (lf 3162371) (lf 11806492703664571285536) (lf 11806492703664571285536))) (node (node (lf 1237126) (lf 1728595) (lf 3473779) (lf 1237126)) (node (lf 10994520702001000833034) (lf 794719) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12081062034) (lf 132507057660081) (lf 12081062034) (lf 12081062034)) (node (lf 113812943986823) (lf 3309861) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 13356032135) (lf 129207314768011) (lf 3227973) (lf 13356032135)) (node (lf 121506840682637) (lf 188022797303878) (lf 113259361976336) (lf 121506840682637)) (node (lf 1062946280693907596) (lf 196819561496614) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 466985) (lf 2007257) (lf 466985) (lf 466985))) (node (node (lf 1171471) (lf 12322848423588720623630) (lf 3539291) (lf 1171471)) (node (lf 123156108116112) (lf 120960977551514) (lf 1966192) (lf 123156108116112)) (node (lf 35737416622097) (lf 130307900137643) (lf 35737416622097) (lf 35737416622097)) (node (lf 68723839311931) (lf 139104597410012) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 97317584773257) (lf 132505178595529) (lf 3178861) (lf 97317584773257)) (node (lf 7046897705) (lf 121510733389981) (lf 128657491050586) (lf 7046897705)) (node (lf 106114751733905) (lf 139104127393965) (lf 106114751733905) (lf 106114751733905)) (node (lf 12953518256) (lf 3449251) (lf 12953518256) (lf 12953518256))) (node (node (lf 32437539397651) (lf 120410819158163) (lf 3309941) (lf 32437539397651)) (node (lf 129205167038635) (lf 778319) (lf 129205167038635) (lf 129205167038635)) (node (lf 93091568025198314593337364) (lf 132506990543024) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973352521) (lf 3440943) (lf 5973352521) (lf 5973352521)))) (node (node (node (lf 5033287691) (lf 6241755211) (lf 3457359) (lf 5033287691)) (node (lf 4362346525) (lf 794713) (lf 138548129792016) (lf 4362346525)) (node (lf 1360113478899417102) (lf 7584161865) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 1414163272303001642) (lf 1777849) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 43433863536647) (lf 936862535504150670) (lf 3514795) (lf 43433863536647)) (node (lf 1482925) (lf 68725987057755) (lf 131953878499386) (lf 1482925)) (node (lf 62125695672337) (lf 15772237994) (lf 62125695672337) (lf 62125695672337)) (node (lf 68723839311917) (lf 1056863) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 12013707411) (lf 132506252353741) (lf 3375473) (lf 12013707411)) (node (lf 12416589993) (lf 139103322218701) (lf 131956428636256) (lf 12416589993)) (node (lf 8855234388183685070992) (lf 1974385) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 178126521466952) (lf 3383707) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 102814874558603) (lf 6241853525) (lf 3375485) (lf 102814874558603)) (node (lf 129205167022219) (lf 106390194929471084095471648) (lf 129205167022219) (lf 129205167022219)) (node (lf 16443187381) (lf 6644457523) (lf 16443187381) (lf 16443187381)) (node (lf 14564335817) (lf 3522869) (lf 14564335817) (lf 14564335817))))) (node (node (node (node (lf 1204359) (lf 58829979639883) (lf 3391803) (lf 1204359)) (node (lf 981870491076804746) (lf 14832836821) (lf 3383707) (lf 981870491076804746)) (node (lf 3288703019) (lf 123709823844560) (lf 3288703019) (lf 3288703019)) (node (lf 20804206630) (lf 2007157) (lf 20804206630) (lf 20804206630))) (node (node (lf 11476885643) (lf 15906480331) (lf 3473751) (lf 11476885643)) (node (lf 6510092321) (lf 12765570287955625000986) (lf 1425454) (lf 6510092321)) (node (lf 96768768688294) (lf 131957033337000) (lf 96768768688294) (lf 96768768688294)) (node (lf 102816283967642) (lf 68727329366077) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 113811198697607) (lf 62128917192783) (lf 3309929) (lf 113811198697607)) (node (lf 385063) (lf 123709890978005) (lf 131954281152576) (lf 385063)) (node (lf 106114751783081) (lf 132507057873101) (lf 106114751783081) (lf 106114751783081)) (node (lf 35738221944865) (lf 8657969249) (lf 35738221944865) (lf 35738221944865))) (node (node (lf 98966516703378) (lf 132505178546321) (lf 3359091) (lf 98966516703378)) (node (lf 58827026571307) (lf 8265136760400524181660) (lf 58827026571307) (lf 58827026571307)) (node (lf 417811) (lf 13577380161132188794928) (lf 417811) (lf 417811)) (node (lf 1630279) (lf 3178789) (lf 1630279) (lf 1630279)))) (node (node (node (lf 4764852231) (lf 129207314800843) (lf 3473729) (lf 4764852231)) (node (lf 85837127663781805736280084) (lf 5973368903) (lf 3506559) (lf 85837127663781805736280084)) (node (lf 11879686315) (lf 876643) (lf 11879686315) (lf 11879686315)) (node (lf 466997) (lf 16980549813) (lf 466997) (lf 466997))) (node (node (lf 24740957921293) (lf 1695823) (lf 3391835) (lf 24740957921293)) (node (lf 123708011454621) (lf 120410684874907) (lf 1785946) (lf 123708011454621)) (node (lf 1450033) (lf 1630362445917470762) (lf 1450033) (lf 1450033)) (node (lf 102816283967642) (lf 14020102025498824769596) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 82209907429036952849055752) (lf 123709085573325) (lf 3441003) (lf 82209907429036952849055752)) (node (lf 7046766631) (lf 139103053766869) (lf 131955220676686) (lf 7046766631)) (node (lf 132503030849681) (lf 139104396091597) (lf 132503030849681) (lf 132503030849681)) (node (lf 11806492703664302850080) (lf 3187075) (lf 11806492703664302850080) (lf 11806492703664302850080))) (node (node (lf 5973155861) (lf 5704933395) (lf 3506547) (lf 5973155861)) (node (lf 10994736881380184383498) (lf 6510338127) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1482805) (lf 132506789224625) (lf 1482805) (lf 1482805)) (node (lf 13826064583) (lf 3326245) (lf 13826064583) (lf 13826064583)))) (node (node (node (lf 7305658333200028598407) (lf 981897982156300426) (lf 3260741) (lf 7305658333200028598407)) (node (lf 990878240020267148) (lf 188022797254726) (lf 123154966773776) (lf 990878240020267148)) (node (lf 1433647) (lf 196819561267238) (lf 1433647) (lf 1433647)) (node (lf 12953526453) (lf 2007225) (lf 12953526453) (lf 12953526453))) (node (node (lf 43431850270727) (lf 12322848423588720590862) (lf 3318163) (lf 43431850270727)) (node (lf 160532187676712) (lf 990912328639266970) (lf 2064508) (lf 160532187676712)) (node (lf 62126769446959) (lf 15839617226) (lf 62126769446959) (lf 62126769446959)) (node (lf 33539064504349) (lf 16980541676) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 114910844690577) (lf 132506252353743) (lf 3244397) (lf 114910844690577)) (node (lf 11879653543) (lf 139103053766813) (lf 131956025983066) (lf 11879653543)) (node (lf 132504104607913) (lf 1080994218401956012) (lf 132504104607913) (lf 132504104607913)) (node (lf 12953518240) (lf 3482023) (lf 12953518240) (lf 12953518240))) (node (node (lf 32437539397643) (lf 14228807826) (lf 3252619) (lf 32437539397643)) (node (lf 102816082649227) (lf 1843297) (lf 102816082649227) (lf 102816082649227)) (node (lf 12416622771) (lf 132506722107568) (lf 12416622771) (lf 12416622771)) (node (lf 14027399367) (lf 3457327) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 5033517067) (lf 7315497035) (lf 3490127) (lf 5033517067)) (node (lf 53328528777233) (lf 15101272277) (lf 1277980) (lf 53328528777233)) (node (lf 1360113478899384334) (lf 7584161833) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 1414163272303001626) (lf 16443580633) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 96216999387275) (lf 114363102478478) (lf 3539297) (lf 96216999387275)) (node (lf 12081004712) (lf 53332555816989) (lf 113262583201856) (lf 12081004712)) (node (lf 62126769446953) (lf 1941613) (lf 62126769446953) (lf 62126769446953)) (node (lf 68723839311901) (lf 25636634718) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 12013756563) (lf 123709085556881) (lf 3457393) (lf 12013756563)) (node (lf 11879653513) (lf 123709890863261) (lf 138553498501216) (lf 11879653513)) (node (lf 1466419) (lf 62129722695729) (lf 1466419) (lf 1466419)) (node (lf 1679561) (lf 3522833) (lf 1679561) (lf 1679561))) (node (node (lf 120409073885339) (lf 5973385237) (lf 3391869) (lf 120409073885339)) (node (lf 837765199746654346) (lf 106390194929471083827036192) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1098979476296319124) (lf 203417436569682) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15638077641) (lf 3408183) (lf 15638077641) (lf 15638077641))))) (node (node (node (node (lf 1204363) (lf 58829979607051) (lf 3522875) (lf 1204363)) (node (lf 1286173) (lf 16443482325) (lf 3408255) (lf 1286173)) (node (lf 4094009387) (lf 123709823844512) (lf 4094009387) (lf 4094009387)) (node (lf 20804157478) (lf 8389566517) (lf 20804157478) (lf 20804157478))) (node (node (lf 13624369291) (lf 14832771277) (lf 3490135) (lf 13624369291)) (node (lf 53330676293649) (lf 12765570287955624935450) (lf 1523770) (lf 53330676293649)) (node (lf 96768768688270) (lf 1925227) (lf 96768768688270) (lf 96768768688270)) (node (lf 12550815914) (lf 68726792364093) (lf 12550815914) (lf 12550815914))) (node (node (lf 783705509597364358) (lf 53331750412305) (lf 3342697) (lf 783705509597364358)) (node (lf 96218610196615) (lf 123709890977997) (lf 138551351017536) (lf 96218610196615)) (node (lf 132503030849705) (lf 132507057873069) (lf 132503030849705) (lf 132503030849705)) (node (lf 35737953509409) (lf 8657969217) (lf 35737953509409) (lf 35737953509409))) (node (node (lf 116558702747794) (lf 132506252353681) (lf 3391859) (lf 116558702747794)) (node (lf 58827831894059) (lf 9298154428528259072156) (lf 58827831894059) (lf 58827831894059)) (node (lf 102816485367955) (lf 132507057856721) (lf 102816485367955) (lf 102816485367955)) (node (lf 647239) (lf 3227941) (lf 647239) (lf 647239)))) (node (node (node (lf 11208351879) (lf 120410416439435) (lf 3522881) (lf 11208351879)) (node (lf 85837127663781805736280076) (lf 1540282755513466950) (lf 3539327) (lf 85837127663781805736280076)) (node (lf 15906218155) (lf 7047241767) (lf 15906218155) (lf 15906218155)) (node (lf 4362543145) (lf 16443416757) (lf 4362543145) (lf 4362543145))) (node (node (lf 918820095555379338) (lf 43435743043599) (lf 3440987) (lf 918820095555379338)) (node (lf 123708011454609) (lf 120960977617098) (lf 1835104) (lf 123708011454609)) (node (lf 35737416622125) (lf 1630362445917274154) (lf 35737416622125) (lf 35737416622125)) (node (lf 102816283967642) (lf 14020102025498287898684) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 88520417992845) (lf 132505178595533) (lf 3457387) (lf 88520417992845)) (node (lf 3825606697) (lf 121510733455517) (lf 138552290541646) (lf 3825606697)) (node (lf 132504104607917) (lf 139104396091565) (lf 132504104607917) (lf 132504104607917)) (node (lf 106115288670369) (lf 3293443) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 5973155849) (lf 745555) (lf 3539315) (lf 5973155849)) (node (lf 102816082665643) (lf 778331) (lf 102816082665643) (lf 102816082665643)) (node (lf 7852171315) (lf 132506990739664) (lf 7852171315) (lf 7852171315)) (node (lf 13423403142) (lf 3162411) (lf 13423403142) (lf 13423403142)))) (node (node (node (lf 1140924423) (lf 1053955576194228362) (lf 3293509) (lf 1140924423)) (node (lf 1318945) (lf 1777753) (lf 128652524994576) (lf 1318945)) (node (lf 26941189349391) (lf 196819158614054) (lf 26941189349391) (lf 26941189349391)) (node (lf 12953526441) (lf 1908953) (lf 12953526441) (lf 12953526441))) (node (node (lf 43433863553039) (lf 114912858300559) (lf 3375457) (lf 43433863553039)) (node (lf 1417385) (lf 120410617757850) (lf 105565599039546) (lf 1417385)) (node (lf 62125695688721) (lf 15839617194) (lf 62125695688721) (lf 62125695688721)) (node (lf 33539064438813) (lf 16980541660) (lf 33539064438813) (lf 33539064438813))) (node (node (lf 10109185075051814354963) (lf 123709085573265) (lf 3342701) (lf 10109185075051814354963)) (node (lf 12416524455) (lf 139103322218709) (lf 138553095848026) (lf 12416524455)) (node (lf 132503030800529) (lf 1135037413930401964) (lf 132503030800529) (lf 132503030800529)) (node (lf 12953452704) (lf 3514795) (lf 12953452704) (lf 12953452704))) (node (node (lf 50031738724379) (lf 1744981) (lf 3449251) (lf 50031738724379)) (node (lf 129205167055019) (lf 106389051217826615441096736) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443154611) (lf 1085497268139327664) (lf 16443154611) (lf 16443154611)) (node (lf 14564270279) (lf 3506479) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 10403045515) (lf 5436448781) (lf 3359063) (lf 10403045515)) (node (lf 53330676293661) (lf 15101272265) (lf 123155772080156) (lf 53330676293661)) (node (lf 1360112928808026126) (lf 1621357445551554600) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1414163272302936090) (lf 134155989614776) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 96216999387271) (lf 114363102445710) (lf 3359079) (lf 96216999387271)) (node (lf 1368103) (lf 68725718605853) (lf 119859653066816) (lf 1368103)) (node (lf 62126769446929) (lf 68727060930667) (lf 62126769446929) (lf 62126769446929)) (node (lf 68723570810909) (lf 8658067569) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 14161240211) (lf 132505178579089) (lf 3482023) (lf 14161240211)) (node (lf 15637815465) (lf 139103322218653) (lf 138554169589866) (lf 15637815465)) (node (lf 434227) (lf 13577380161132188991568) (lf 434227) (lf 434227)) (node (lf 1745097) (lf 3522835) (lf 1745097) (lf 1745097))) (node (node (lf 120409073868947) (lf 14564368595) (lf 3416479) (lf 120409073868947)) (node (lf 1053937981860438154) (lf 123709890961569) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 3825623079) (lf 203417436569650) (lf 3825623079) (lf 3825623079)) (node (lf 15638143177) (lf 3424567) (lf 15638143177) (lf 15638143177))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8f2270c1fb03c5 0xc42271c24103ea 0x121421f44e583ca 0x139e23b83f2887f) (w 0x103a274c4850815 0x120c1de440f87b2 0x121424144eb87b6 0xbf4276c3bd086e)) (q (w 0x12cc125849089df 0x110e1ea844289e3 0x83415744f3862e 0x13de11084e089eb) (w 0x46227cc48508b5 0x38c0d544fb818a 0x13fe09a81cc89fb 0x129a280c48d0779))) (q (q (w 0xce2281c4a501ee 0xed2282c1270046 0xd0c1b74507821e 0xc2413f84f68a13) (w 0x142e15982b1060e 0x11ea286c2550615 0x10ec21c43db87b6 0x106e22f841a8a1f)) (q (w 0x12a2288c2610615 0x1072289c4af0792 0x145e1fb85158876 0x12b21e9c3d307fd) (w 0x1214215451985de 0x9440f1442b886e 0xc2c16d82d70a37 0xb1c28d451d860e)))) (q (q (q (w 0x122624483bc8a37 0x147e16d82d703c5 0x78a290c3d507e9 0xbcc2554523849a) (w 0x108e23b84228a4b 0x122a20fc485083d 0xfd61de83f508be 0xf641fc4527823a)) (q (w 0x75a294c11d07f3 0xb440f1452b8282 0x14be20f84368a5b 0xfb223ec47f08f9) (w 0x10641e8c0b507a2 0x12ba0b8c1db02e2 0x3dc19c43ed85d6 0x14c60a581d28833))) (q (q (w 0x10b2299c2610a3d 0x14de210853588fe 0x14e625a85330965 0x12b229dc2350955) (w 0x139c1ff453d84de 0x139e0a781d687ff 0xfdc1eb841d0a75 0x8e411181e287af)) (q (w 0x120a1fbc24d0612 0x10761de81cb09d2 0xc342584483837a 0x14ee18684d889d3) (w 0xdd2246c43b0919 0x117229fc1fb03fe 0x1214224454187aa 0x6ac02e816a8a87))))) (q (q (q (q (w 0x11dc2344545834e 0x904110821888d3 0x13e42244547847e 0x121624284648893) (w 0xdd41b8822906ad 0x85a070c0e109f3 0x152615882b70446 0x152e195854308f5)) (q (w 0x69a2a6c47f07f9 0x11922a7c0e302ba 0xdfc1d683db87b6 0x11961dd81630372) (w 0xf2a2a8c1750351 0x2d400083e508f2 0x3a607280e90aa7 0x47a233c47f08cd))) (q (q (w 0xf2c000455581ce 0x7d40f743cb879a 0x74a1e6c241047a 0x4ac252455782aa) (w 0x78a2acc0bf018a 0x31408f455b84a6 0xf661ec84068abb 0xcea203c0c5062d)) (q (w 0x9022afc025004e 0x8c19d4561841a 0xd0c19b45638042 0xf561ea840c8acb) (w 0x1172206c0130251 0xe141db43d587aa 0x15a61a183b28acf 0xeda296c2cd0a59)))) (q (q (q (w 0xae42b3456b82ee 0x15be03f82b08adb 0x49a227c45f089d 0x58c0ce40d581aa) (w 0x112e23f844a8ae3 0x8fa2b9c28304e9 0xf640cd457584a6 0x146e162851a8aef)) (q (w 0xc122bcc3070616 0xcfc1d7457b84aa 0x15fe19f83648afb 0x78a220c4770881) (w 0xa140f14477858e 0x160e14f81e28b03 0x10b22c2c1f703c5 0xb1423b442d8a9a))) (q (q (w 0xeec2a583ae88ef 0x148e12885228a97 0x78a2a6c2550471 0x89c183458784c2) (w 0x7ec18345898616 0x37c0ad458b8612 0x163e12582fc8b1b 0x8e2230c43b08c1)) (q (w 0xb241db4591841a 0x2bc12e83088b27 0x165e27682f88b2b 0xa8c2ccc535090d) (w 0x10b40c1459b877a 0x10b61378163054a 0xac41578027042d 0xf0c0de81c88b3b)))))) (q (q (q (q (q (w 0x168611583568b3f 0xbf22d1c33f0655 0xef22d2c2930a5e 0x117e22f848b8916) (w 0x161a2c1c29d0b05 0x4442d0458784b6 0x69a2d0c37506de 0x35409545a782ee)) (q (w 0x9c00f823c81ab 0x10e623084388b53 0x11fc230c4870779 0xef4246842688ff) (w 0x12361608596890f 0x165a2d5c10f01f9 0x43c19d45ad8576 0x2942d245af86b2))) (q (q (w 0x109e21d84268b4b 0xef40d083d9091d 0x100e20884028343 0x16c61de8183091e) (w 0x8e22d9c0a50b2d 0x672008c23d0022 0x117c22e45b58372 0x117e12a801088bb)) (q (w 0x16de11c801103dd 0x8a611582290609 0x76a2dcc29b0b65 0x11fc20244138826) (w 0x148c10585b6880b 0x105c0ed420b83c6 0xc5c066831e882f 0x13b417d40cd8622)))) (q (q (q (w 0x10c621d843088ff 0x852276c081056d 0x16ee19b83350052 0xeca0cec4050339) (w 0x53c05e440585ae 0xef42cc82a48b7b 0x16fe0f382308b33 0x16b22c7c3c50b1d)) (q (w 0x7741fb45ad85d2 0x120e1e1848287ef 0x22d2c29b0b49 0xf7c02b4001879e) (w 0xf3e1f280b480af 0x2d21efc3e70169 0xfac05a43e587d2 0x5ce1fd8172816b))) (q (q (w 0xef20edc41503b5 0x10ec1f043bd891e 0xf7620883dc87c3 0x15a1f1c41107c5) (w 0x10440b940578822 0xf9e23c83ee82e7 0x104a1efc47507bd 0x11641f243e988ea)) (q (w 0x76e22c81da87cb 0x105a000c4350001 0xf042d643eb886a 0xfee177842c87df) (w 0x16d2208c2050b7d 0x6c40e4441380ee 0x105e29a8460882b 0xdca216c2050b35))))) (q (q (q (q (w 0x9407f44358456 0x116622e83648877 0x60a22ec2090b6d 0x8c10c44758806) (w 0xd5a23cc23f0472 0x123e1b783750222 0xb7412e80ab0611 0x116619f84588b37)) (q (w 0x2f22d6c12d03ad 0xdca2dac195032e 0x11f409683af067a 0xc0f7823e88fb) (w 0x16dc0f7c2190046 0x104c1bc82a48b7f 0xcf419a4379875a 0xa0e14183b6875b))) (q (q (w 0xcd2209c10f06b1 0x3c00445af8b5e 0x170e1a185ba8b83 0xa3c195844f0849) (w 0x9bc10281e7061a 0x16a400880088b8b 0xe2c1db45a9855a 0x172603882b08b8f)) (q (w 0x16ba2e5c38b0765 0x1dc1bc45af841a 0x5740d44379857e 0xb8c0f145cd80e2) (w 0xf4422b42e185c2 0x55c0a880bc85c7 0xdcc0fe837088af 0x17460ac83748b9f)))) (q (q (q (w 0x7622e9c225042d 0xf4422345d582b2 0x7ec0ff85088baf 0x3ec03d81aa83ff) (w 0x176620581cc80f7 0x176e159805f04e9 0xa3a2eec5870611 0x43421d45df83ce)) (q (w 0x85c15945e18352 0xb4c16781e28bc7 0xcec115841285a7 0x9ac1574413866a) (w 0x179e19081e28bcb 0x1386142822709c1 0xaba1a2c34506dd 0x6cc0e545db8bb6))) (q (q (w 0x17a61c683b68367 0x3ae1e783e701d5 0x17ae244846906f9 0xc521d6c2030759) (w 0xe3405e43158632 0x177e13785de8bdb 0x177a1a2c5870689 0x11a42444487890e)) (q (w 0x17be12183728bbf 0x78a1bbc15106ed 0x6e41bc45f1844e 0x104c0f085da86f3) (w 0x7dc2db45af8b5e 0x9fc27a45f38472 0x17de10485da8beb 0xdf41c1816f0711))))))) (q (q (q (q (q (q (w 0x17e62e381e282df 0x78a2fbc1e10bed 0x16ba2e5c52d0b96 0x10e41b245af841a) (w 0xb4e16982b28873 0x17ee1c3815f06fd 0x84419d80210479 0x17d614285f48bfb)) (q (w 0x13d4159805f0b51 0x77c17244f5841a 0x17fe101823c8b53 0xdba2c0c2230b01) (w 0x93c2ad4601844a 0x94c190848e849f 0x1804247455b83c6 0x11b6213846c891f))) (q (q (w 0xa52301c26f0521 0x1532302c2a30a6e 0x176a2a6c20303ca 0x11e2303c583058e) (w 0x7fe0ee81f703fe 0x147a304c5b503a5 0x182e1858309053e 0x612306c3670765)) (q (w 0xd3c2da41858806 0xdbc1ce83b28c1f 0x18413a439d869a 0x184612685828767) (w 0xed2000c00108e5 0x4b40e944738222 0x92c21c858e8c27 0x163e03b82a48873)))) (q (q (q (w 0x5c230ac0f50355 0x33c084821f04fa 0x6ba046c08f011a 0x6e41d7408f81ee) (w 0x4261ea857e819f 0x5c60978131079d 0x6be16e82d903c5 0x49210fc07d0355)) (q (w 0x534093427d8296 0x185e07b81aa87ab 0x186606a80cb0255 0xaba30dc0130255) (w 0x160a02fc2b300be 0x17ba1a2c29d068a 0x9fc15845ef867a 0x10ac151427f850a))) (q (q (w 0x89410a42f985f2 0xc22215c33b066e 0x88c2c2461d84ae 0x32a2c2c23d047e) (w 0x1740d340d981b2 0x52c1b9461f8356 0x27604e849c8c43 0x1272311c52d0561)) (q (w 0x5dc0b54625837a 0xd9619e83648c4f 0x17c2032c17900c9 0x7d415b82b30502) (w 0x4fc08481b282f3 0x56c06d81d48213 0xcec2d583348367 0xffe1ff818683eb))))) (q (q (q (q (w 0x16ae062855d8aba 0x8f22f8c1e5062d 0xcea0bcc24102f2 0xc341be4629841a) (w 0x18ae0b1838086fb 0xe021f3c3e7079d 0xfe408c438188ce 0x9d414082b28c5b)) (q (w 0xa0413a44ed89da 0x15d60f585748c5f 0x77c16682830c45 0x188e308860a8507) (w 0xc1c318c6110611 0xc34269463387da 0xac01685528c6b 0xb6186837e8057))) (q (q (w 0xcea2a9c32106dd 0x124231bc337044a 0x8d231cc4ab006e 0xfd408f423583ce) (w 0x149e062852687eb 0xcda31dc1bd093d 0xefc1af463d868e 0xc2c04882e68c7f)) (q (w 0x15dc1de4641860a 0xcf415c83b88aef 0x49400f85c08c87 0x6ac30f85c1824e) (w 0x191e03082b68c8b 0x192606d80d70249 0x69a325c0ef0355 0x92c266464d82ea)))) (q (q (q (w 0x161c1ba464f848e 0x194e1a183708ca3 0x3dc32ac22b06a9 0x5ec32683b7076a) (w 0x10ae07b842a82f7 0xb9a32bc0f70675 0xb9e2c581dd03be 0x12c232cc19703b1)) (q (w 0x19541db465b867e 0x5ec0ea4655876a 0xfc01e800882f7 0x97413181e2807b) (w 0x51c0a180bc84bb 0x147c29682e48cbb 0x197e14382e1044e 0x402330c24505f5))) (q (q (w 0x2dc32481290042 0xee2010c0db01ae 0xed206bc3b50cbe 0x11a41c14101871a) (w 0x12a40ae83c90912 0x13a40e9817d04de 0xb9414483750732 0x21c17a83ed0542)) (q (w 0x21c28f84ae810f 0x14b417084ad093a 0x8ac1c683750642 0x21e08083430bd2) (w 0xf24052829b09dd 0xfb425781950952 0xd9c2708539073e 0x16e2150c35b0486)))))) (q (q (q (q (q (w 0xfb40ca84a90792 0xf242d942e585ea 0x12aa2d9c2f507da 0xb5425681ff0b8a) (w 0x12a40ea85d10166 0xa5c14281e30b66 0xae41c682e5073e 0x3fa0ffc2f507da)) (q (w 0x19340588025029a 0xe7c0ca85510a22 0x12bc28f829f05be 0xa84043836903fe) (w 0x8ac19e83430962 0xe841c685e90202 0xec406d839e810f 0xb96191836f06ea))) (q (q (w 0xe8428f8539053e 0x16cc25445b986b6 0xa5c270837502aa 0x16e425782b90646) (w 0x10f431c85288b8b 0xf241c582fb049e 0x12a41cf80a7018a 0x55406d8491094a)) (q (w 0xc8c09684570cba 0xa6c2d9443d8486 0xec41cf81970952 0x1714172843d06e2) (w 0xae42dc83ed095e 0xa3406642e58646 0xfac238844502de 0x86c13d829903b6)))) (q (q (q (w 0xcac05282fb09de 0x110c2278467086e 0xf24245846109d6 0x90c1ad83a10952) (w 0x13a41ba8371067a 0xbac19186530962 0x5be0cb81d2819b 0x33425785c70b0d)) (q (w 0x336191837502de 0x17c20edc5870609 0x78c24582010886 0x14241b784e9069a) (w 0x12ac0f385a48437 0xf2410d8243049e 0xe2c0ed83ed095e 0x1294254839f018a))) (q (q (w 0x19740aa80db01ba 0x3361728323019a 0xb940668393076d 0x13a42ef837e819b) (w 0x33606680bc8437 0x197407e4087810e 0xcdc19a86530052 0x2e40b1821b0686)) (q (w 0x21c25383850646 0x12a40aa816e81fb 0xbd41f680fd0792 0x58c1e485b081fb) (w 0xe7c0c481970952 0x21c19184a701fa 0x47207ec2f507da 0x79c062813307ae))))) (q (q (q (q (w 0x149425284910c72 0xdd4010824304ce 0x12a40ed838b0ad2 0x12ac191819701b6) (w 0x76a010c5b90af6 0x16e4010839f0716 0x21c19180fd095e 0xe0c2c9853c8043)) (q (w 0xa840ff8467095e 0x60c25884e907fa 0x58c19e8343069a 0xe7c0c483b5076e) (w 0x3f61c684a70742 0xe0c27483430769 0x9bc2c7842f08d2 0x14b417084ad093a))) (q (q (w 0x86e17583b70572 0x12bc28f860d0609 0x3f419081630436 0x129c01080bd071a) (w 0x21e1cb8021810e 0xd340ff8583095d 0x142425883b5067a 0x2f207ec4e1071a)) (q (w 0x21c01080fd05ca 0x842f480cc8043 0x21e10282a68043 0xac2066c26503c5) (w 0x39c19640fd80fa 0x86e15d84ac83ff 0x8f213dc5170239 0x10411e428d841a)))) (q (q (q (w 0xc34279848a8533 0xb9613786048543 0xbae0ef81e104d1 0x14121e4c14103a5) (w 0x5542de43d781f2 0x954133863887fb 0x180c2368382885f 0xc8c27c443d84de)) (q (w 0x124405384ae888b 0x11b6165850a814f 0x15fa279c0a70951 0x94c2a94505877e) (w 0x142e1df857c84a7 0x104228bc2ef0c05 0xf14330441185e2 0xfde0f083f68a53))) (q (q (w 0x422243c2f1090d 0xa142c24109878e 0x5ee05d817a8a7b 0x1172222c0b70889) (w 0xf1421c445d83ba 0x15a617786048873 0x1aa2bec29d0c0d 0x14a2034c069000a)) (q (w 0x138429e406b85da 0x10b6178842c85db 0xd52172c2ef05c9 0xaac10c4529821e) (w 0xae4158457f804e 0x169618683128b0b 0x12422d9c01301b1 0x9242dcc4af015e)))))))) (q (q (q (q (q (q (q (w 0xac02645bd848a 0xd601a804a809b 0x12e24a82490995 0x171602280430011) (w 0xd6619b863706b1 0x171e00182110799 0xcc2268c51709a1 0x3dc32245d1840a)) (q (w 0x10ee21d81a88bbf 0x5ca301c2c90771 0x41c075406380c6 0x181618c839e82e7) (w 0x1036022840d0481 0x181e0cb814503a5 0x187c0d580270109 0x192618185f28c1b))) (q (q (w 0x191e03f86470351 0x4aa329c07d0565 0xaac306403f807e 0x197e09b84908cbb) (w 0x1612330c203056d 0x9541ba458584d6 0x199603f85c08cc7 0x60a333c1e70955)) (q (w 0x3bc30f466982c6 0x74c0a780208cd7 0xe541da860f0cdb 0x1dc24e460f8cda) (w 0xcf4101832e8cdb 0x18b631683bc865f 0x742337c25906e9 0x4d40e541d18312)))) (q (q (q (w 0x134621384d08ce3 0x75a315c26f0c55 0x31c09446738292 0x6600c80ec818f) (w 0x472076c2130675 0xcb200cc1190032 0xaec17d4213889e 0x19d610680108577)) (q (w 0xc2a33bc20d08bd 0xca4153467984ae 0x93422e4329875e 0xefc12582ba8cf7) (w 0x36600780d88577 0xe2233ec5230609 0xc84328427984f2 0x177414e83068713))) (q (q (w 0x6760b1819c8bbb 0x11fa0dbc1b7079d 0x7c418f43cf857a 0x78a328c313062e) (w 0x8ae1b9853f0456 0x75229fc1590cdd 0x19fe05e866f832a 0x14422bbc0e70aed)) (q (w 0x160c18546818b06 0xb6416e85230d07 0xc2c16e85828d0b 0xe2c12742dd8612) (w 0xdfc13c83828d0f 0x1a2629683b684f3 0xee2345c34306e5 0x2bc30e468d85be))))) (q (q (q (q (w 0x8ae142822a8d1f 0xcec2b1802502f1 0x4340888338804b 0xdd41a885e6850b) (w 0x97c066435186e6 0x66a12fc351019b 0xc341c1435181ce 0xdcc2e780d68bcf)) (q (w 0xb8e17183408d23 0xcc2349c1350839 0x1a5618684610896 0x1a5e1e884470ca1) (w 0x147a34cc583060d 0x161c16e469b84c6 0x3bc27c469d85b2 0x1a8602281288d3f))) (q (q (w 0xfa351c1e7080d 0x114095403f81ee 0x124c12284988257 0x55c1ba44938c9e) (w 0x18f20abc2590646 0xd0c24b463d81e6 0x79c150464f8932 0x10ec0d346a5818a)) (q (w 0xa419985d28877 0x86e10d84b48053 0x9ee062827b0469 0x174e00180050109) (w 0xee2349c3c70d25 0xcc11d46a785aa 0xad613582b48477 0x1692354c10d0179)))) (q (q (q (w 0x197c25946ab818a 0x2e405d815a8cbf 0x27604e84908d5b 0x1242357c24509dd) (w 0x8340fa46b18146 0x158e2b185c68d67 0x3f40d482830765 0x1952141c07d05aa)) (q (w 0x4440ad43b388e6 0x11ce125850482b7 0x8d22bfc2230afd 0xf1c27f423585e6) (w 0xaee17482ba89ff 0x1a92174c1df0711 0x19740d542f385e6 0x21e17880868713))) (q (q (w 0x1162177c2ef0879 0x54412f42f1877e 0xa040f085e282a3 0x2f212fc54904ea) (w 0x106c11a4275821e 0x1c40ae81a48503 0x10f60f38292834b 0xc2211ac2490469)) (q (w 0x52c0eb44598592 0x12422f1c4a50b8f 0x66a04cc49d0132 0x19b4256465d81c6) (w 0x29605284a88d4b 0x1272076c0f901d9 0x179a04fc4a9013e 0x1fc00440f984de)))))) (q (q (q (q (q (w 0x85611b82148bcf 0x1ad625880870955 0x160a1eac04107a9 0x8340bc42098412) (w 0x1a3c176867882f3 0xfb429180108cf3 0x1c04084ec8d1f 0xea41ed837c8103)) (q (w 0x11241af437d8776 0x176a1edc3bb0656 0x1292112c1e1044a 0x13b619b844981ee) (w 0xfb4292867b0b05 0xf6a35bc3ed060a 0x2021edc33f061a 0x6e42b84081841e))) (q (q (w 0x2b4228849d07b2 0x42427484a90b46 0x12c404b83ed094e 0x102416181c08213) (w 0x4ec05a83df07d6 0xeac1d4815f027e 0x116c23d802d0a0a 0xc6c226854308d2)) (q (w 0xc341ed85a3063a 0xa2a05ac33f0776 0xc641c2839f00ca 0x1f42b783db016a) (w 0x1c410181090332 0x12cc12182b1055e 0x1244291827704aa 0x1adc30884b504ae)))) (q (q (q (w 0x12c41f685250c66 0xd7c0c4860480cb 0x11ac20185410306 0x129c0b1838308de) (w 0x129205ac33f0776 0x426096865f081a 0x1214196854f0705 0xcfc282845b0a86)) (q (w 0x16d4192839e8277 0x8dc156864b018e 0x4fc08484a50952 0x2409d812d0cbe) (w 0x15cc18680b50102 0x12c4032826b04e6 0x95425982510486 0x12d412b84910a46))) (q (q (w 0xfb429286b70c22 0xfb435b82550b5e 0x94412685f90a4a 0x14641f685250d6e) (w 0xfb4165849c80cb 0x48402340b580ca 0x17f419d8051018f 0xba4106828d0d1e)) (q (w 0x78c28d82c90ab6 0xb1c2c18579058a 0x4261f6852500ca 0x80c0bf85f10471) (w 0x150c24285a306fe 0xeec1d4847b087e 0xd8209dc33f061a 0x6f422d84a90c26))))) (q (q (q (q (w 0x80c2d1854b0a86 0xe7c18c81f90472 0xeec0c4813b070a 0xada09dc33f061a) (w 0x168c10180110bce 0x11ec13580810a86 0x11941d4837d094e 0x2d428d82b90776)) (q (w 0x16bc258833f061a 0x12d408484b30a4a 0x4603283ed0592 0x129c04086470011) (w 0x2d415c83bb019e 0x14942d784b1067e 0xb2425a81090966 0x1292040c06507da))) (q (q (w 0x31407181cf024a 0xc5c19684a9017e 0x103c21f85430b3e 0x15e404b848108f6) (w 0x12c409d833f061a 0x2d408484b30b5e 0x149416484b50a36 0x7e41cf81e50572)) (q (w 0xb1c2c182c503c6 0x441c283ed00ca 0x11440ae84748023 0x80c15585a30352) (w 0x440678081094e 0xcfc18683bb03d6 0x12cc2d784b10276 0x78c05a85830212)))) (q (q (q (w 0x12d428d82c5058e 0xae429283ed0592 0x5740c1401180ca 0x6e420184a70352) (w 0xaac2d1854b08a2 0x4ec00882390406 0x16bc258830d067e 0xae42c181090966)) (q (w 0x149428d82c9096a 0x19416282c703c6 0x129a008c0b507da 0x31c19d406581ce) (w 0x183419d40818bfa 0x460088518816b 0x85a063c0f50c31 0x4427540f58442))) (q (q (w 0x133c04384d68213 0x10b4258408789be 0x140209dc4ad0956 0x1ac425741838022) (w 0x7ae00884168383 0x141210bc0110b2d 0x55432c42378b5a 0x4406283f482ab)) (q (w 0x9361a380bc8473 0x9461ba83730646 0x88c14282270869 0x95e131830a844f) (w 0xb72139c65b0965 0x4423f4277815a 0xa2e0a28658850b 0x127a157c2050b45))))))) (q (q (q (q (q (q (w 0x27e04f84c10136 0x173a052c0a5095d 0x7742d442c38686 0x12ac12284b28597) (w 0x95e0578256862f 0x12d204dc09b0939 0x26c254431b8c4a 0x12c415784b28137)) (q (w 0x4b43224325896a 0xd86008848886bf 0x16621afc35f0399 0x44147437d8022) (w 0xbf600882fc851f 0xa92153c011054d 0x4415142a58022 0xbee00882fa8547))) (q (q (w 0xa4a17bc01105ed 0x4414a42938022 0xa460088290852b 0x8ca154c0110551) (w 0x4411842338022 0xea600884828463 0xef21d5c0110b61 0x4423043bb8022)) (q (w 0xf6e008848a877b 0xde20d0c0110341 0x4421c43798022 0xfae00884ee87bf) (w 0xa821f6c0110b1d 0x442f542a18022 0xca6008832887eb 0xbc2204c0110aed)))) (q (q (q (w 0x4420e42f18022 0xf3e00883ce881b 0x18b220bc0110d29 0x44293441d8022) (w 0x9ee008827a886b 0x67221cc0110d25 0x4421e419d8022 0x10fe008848c887b)) (q (w 0xbe2226c0110d5d 0xe5c30040118022 0xa4a17cc2550b06 0x8242f94451884e) (w 0xf0c254420984aa 0x61421443c3896a 0x11863338295018a 0xff2232c4770bb9))) (q (q (w 0x1a8a0edc1db071e 0x11040c3829506f6 0x4741f983d30846 0x18e425581e7018a) (w 0xa3422f808087e7 0xc042d083f3041a 0x2bc307839f03b6 0x14c425281d3025a)) (q (w 0x11dc182408183aa 0x204190836d03b7 0xa7c232408183a6 0xdbc112858288bf) (w 0xe5c22f830305fe 0x9ac23040818102 0x6242da83470b3a 0xc0412d866306e2))))) (q (q (q (q (w 0x8961cc81cf06ea 0xc0e093800f0195 0x894252427d84fa 0x73c1b8827504fa) (w 0x2041cc8195032e 0x17742888476844b 0x206040839b044a 0x43c0e9839906e1)) (q (w 0x8962da8530821f 0x32c0078127021e 0x14c2007c60f088a 0x49408780bd032a) (w 0x3e3078445001e 0x32e12d83670b75 0x49a087c345073d 0xdc406cc12501b2))) (q (q (w 0x3c112834701e2 0x10cc1ec8570801f 0x19b415f81b907da 0x127425a84a704de) (w 0x204056860f095a 0x12b427482ee844b 0x9bc102856884fb 0xae425686670962)) (q (w 0xa5c1cf836d060a 0xf3419d84ab04fa 0x5dc04285d3003e 0x187c0d5860d02ba) (w 0x20405681a70a8a 0x15720bbc22503a6 0xafc06282a50b9a 0x12d4256849d04de)))) (q (q (q (w 0x9f608d83f10a6a 0x15ec15c82e50959 0x8f40f2820305f2 0xcc31c842f047e) (w 0x4b40bb80e304fa 0x183c05780ad03a6 0x5de25282250102 0xe642a2827506e1)) (q (w 0x5dc0cb8195039e 0x52c0074177844a 0xefc259400f82ee 0x6542a24177896a) (w 0x3bc30441cf83a6 0x3dc05a41cf839e 0x8962f68654816b 0xeea115c22b0615))) (q (q (w 0x39c0d04275881e 0x856110821484fb 0x7de0fd81f70b21 0xaa20fdc26f06f9) (w 0x51c25242ef84de 0x12a41e384b2828f 0xd1e326854485f3 0x16fa092c3030249)) (q (w 0xdcc1ba834d0642 0x2c418443038d16 0xd360fc84788163 0xd9e289825b0b05) (w 0xe721bec5830a25 0xd9c1e1837d05b6 0x61a1b3c2f90a26 0xe2c202437d82c6)))))) (q (q (q (q (q (w 0xe6e1a785528733 0xf0c18080210a3e 0xd3c1cc439d85f2 0x98412d802103c6) (w 0xd9c1e1839d060a 0x14e4183425b85f2 0xf0c1d0825b0616 0x144c17c835b06ce)) (q (w 0x9861a783b884b7 0xa9217cc1090bb1 0xda41da436784de 0x82181c3030722) (w 0xc0c1b78391869e 0xdbe13782948607 0x11741c882530b95 0x9d40e442538606))) (q (q (w 0x13cc121828484eb 0x12bc12d825504b2 0x82181c25304aa 0x1a1c1db43918176) (w 0x94e12983030572 0x130206bc34301ad 0x16ea04ec09d014e 0xee2053c3350442)) (q (w 0xd82113c34f044e 0x12aa181c37f08d2 0xefc267425384a6 0xe7621382948733) (w 0xef21e1c25b0305 0x106c1ed43818702 0x101612c837287e3 0x117e07b814b0c89)))) (q (q (q (w 0x118607781410c89 0xf6a232c19503a5 0x64417c446b889e 0x44608885de88df) (w 0xc4e189844307b5 0xbea23ac4030775 0x11d40c0424b8496 0xedc1c5852288eb)) (q (w 0xaf41534479860a 0x11fe2e68186854f 0x11ca240c6070179 0x169c1da4473827e) (w 0x5fe0bf86508907 0x121627381550cfd 0x191223ac19108e9 0x81415444898d3e))) (q (q (w 0x12ac25684b104de 0x7760ee834c8553 0x7be2db822303dd 0x1aa21a6c3f10821) (w 0xfc60eb81d501b6 0xa6c17e852f0a2d 0xf0416082848823 0xa9e03b82a68917)) (q (w 0xc0428f82ff0401 0x114622881828403 0x96a20cc3430831 0x10c4177448d83aa) (w 0x135e09682f8899f 0xcc226fc25b0779 0x58c0d0446b88d6 0x13ae09a81188343))))) (q (q (q (q (w 0x46e1fc865f0235 0x92277c3bf0305 0x37c2844025841a 0x83427145018d16) (w 0x9740d981d68a13 0x8520d9c2d70602 0xc3418140238046 0x12cc1e284ae842b)) (q (w 0x85c2c2829084bb 0x1412148c3610846 0x2ac34c42d7826a 0x1472181c1af0b36) (w 0xb425045058c46 0x10f621e84c8805b 0x1302250c21b095d 0x12c26d44c18c76))) (q (q (w 0x128414244c98926 0x144e07b83368a23 0xa4a28cc3c10969 0x794172451b8536) (w 0x4e009854685cb 0x6ac2b580910711 0x88411f451d834e 0xe6426645258482)) (q (w 0x149e020823e8733 0x85612d82150985 0x1512168c2d10bed 0x14a41aa85398176) (w 0x77c1c586888a83 0x94e307825283bf 0x19c2007c00f04b5 0x16d412d43c7878e)))) (q (q (q (w 0x206040825a8a87 0x772125c3c50495 0x44428941dd83fa 0x7f61e0843e8223) (w 0x72e0e1825b0395 0x32a1e0c3c50899 0x52c25240cb84aa 0x113614d83ea887f)) (q (w 0xc4a289c0af0ba9 0xa6c17e43138a76 0x151e078812485fb 0x124228cc519095d) (w 0x12ba09fc4b3027e 0x18bc15b45118a22 0x7ac151454b8566 0x28e05183ea83d7))) (q (q (w 0xa3a2a7c1e70999 0x7cc046428f8cce 0x7ce03e846c811b 0x11b60ae81910755) (w 0xc0a2aec1d70149 0x25c16ec2dd04c6 0x11b2181c0970aba 0xc0c0a484a904b6)) (q (w 0x9cc34684b488db 0x13a4196455d867a 0x157425883bd0896 0x29423681a701c6) (w 0xc0c0a6814904b6 0xfc05f84748607 0x2412d84a902ba 0x1ec0a48079034e))))))))) (q (q (q (q (q (q (q (q (w 0xc0c28185df0c2e 0x26a01fc199022a 0xfe04b803f0ce6 0x129c33681b90339) (w 0x1ee10481da80f3 0xfea09fc13f0819 0x17cc25541db8cda 0xa5c2708581090e)) (q (w 0x7ea181c477095a 0x2d425280c508fe 0xde425382b90806 0x42423d84ef0862) (w 0xeec1ec8477095a 0x147c25a84b3077e 0x3e205ac1af093a 0xcb407181fb034a))) (q (q (w 0x2d4258827309d2 0x112c2338379094e 0xef4218847b07b2 0xefc27781090776) (w 0x11dc25682b90966 0x6bc24e851f096a 0xa8c2a6813a816b 0x109c256826f052a)) (q (w 0xae41de81830a6a 0x8e20d2c0b508ee 0x16dc25280e30c72 0x7aa1fdc6570676) (w 0x9bc15c83fb0406 0xa1c08741eb895a 0x144c0f585870196 0x69423b863d0b6a)))) (q (q (q (w 0x11dc2568079016a 0x6bc24e851f096a 0x1e4007848480f3 0xeb41514079816a) (w 0x4ec23d8535075e 0x14341378109077a 0xc0c23b84ad0572 0x12a40de80b504b6)) (q (w 0x12d40d7849d00f2 0x11f41d440cb8a3e 0x25c18081bd077a 0x1e412d84a90196) (w 0x147c25a82b9016a 0x9ea03cc1af093a 0xa5205ac037026e 0x32e13783ed0a6e))) (q (q (w 0x18aa087c33f0c7d 0xdba09bc4670ace 0x12a209dc4ad0cce 0xe0209fc25b027e) (w 0x69613781fb0b9a 0x9bc28b853707d9 0xa7414f820a835f 0x17d40fb81e283d7)) (q (w 0x28e12380a283ef 0xc1a105c31909c9 0x12c2123c6850c22 0x134207cc4ad01f2) (w 0x1242143c18307d6 0x10c06340a18142 0x4441ac40438006 0x5e00b8034818f))))) (q (q (q (q (w 0x160a01ac0f7018d 0xfc2063c3070b2a 0x1a0423b41118cde 0x1aca14ec5dd058e) (w 0xb543294025804a 0x8ae11583088547 0x122c13a83e10119 0x236160818303fa)) (q (w 0x195c2a2851d02f5 0x91424540f781ee 0x7f629e830a82f7 0x14e206bc2c301ad) (w 0x2dc092424581de 0x8fa13ac3550a52 0x1a2a094c1290b66 0x4a41ba40d781ae))) (q (q (w 0x70c12d846e8253 0xb0e1b480d88387 0xcb2180c3a506fd 0xe0a181c33f09fa) (w 0xf2c1f4816104da 0xd04171845308aa 0x3408580d106ba 0x47c20e81f10036)) (q (w 0x110c1dd83f90b4a 0x8741de846707b6 0xc1a085c30d08d6 0x47e04b809b05be) (w 0x19520b0c30d055d 0x2f41c6814b01ee 0x3de12281cf028a 0x4340e983950a0d)))) (q (q (q (w 0x9740d2410d8a72 0xae405982d5095a 0x80417284ac828b 0xcd410181450592) (w 0xec41c282b90c1e 0x5bc0a980dd01be 0x15141f8810d017a 0x1c0b540dd871a)) (q (w 0x151406e843b01fe 0x37608680f7071a 0x191c12e84c9050d 0x11c14b82ff05da) (w 0x140a9839f012e 0x37c1f8833301f6 0x15140b5816f01b6 0x19541da80f7017a))) (q (q (w 0x516307810d01ba 0xb2c0f680150011 0x3ec0d1854b047a 0xcea00ac0690666) (w 0x14c06480150a3a 0x2bc054805500a2 0x59c0e981d502b6 0x3dc0a280b902ea)) (q (w 0x43406e8655076a 0x16403340158c1e 0x6540be40538512 0xe7c17f80b280b3) (w 0x5bc06d80df02a6 0x2440298059017a 0x540d481a70222 0xf7a00ac10d01ba)))))) (q (q (q (q (q (w 0x14e24884b30536 0x18e408d84290275 0x14c257839308f2 0x38c1dc833d076e) (w 0x17a42a283f1012e 0xccc2ed860f094a 0xe2c1dc80f70876 0x54c0968545076e)) (q (w 0x542f480bd02de 0x18e42d54053821a 0x2cc25285830cfa 0x3fc1a48031012a) (w 0x189c0d1800700b6 0x38c0a9805302ba 0x2f42a283f102de 0xedc1dc85e90716))) (q (q (w 0x5608680f7002a 0x12c2018c05d0c4d 0xd1c0ea405380ca 0x14e071825b00a6) (w 0x126202cc6310731 0x96a02dc49b077e 0x129c0bb805d802a 0x3c032c4b101ce)) (q (w 0x194307851900a6 0xffc27d405384b6 0x4b40ae8065818a 0x8fc31c406780a6) (w 0x540b440698066 0x19c12d81d302ea 0x146400781768123 0x244033825b03ae)))) (q (q (q (w 0x96c00781d680cf 0x16d40ea40918a32 0x3c0a7825b012b 0x24612d80910a32) (w 0x1ad205cc25b0c1e 0x69a064c4ad0cda 0xf1425c40db8bc2 0xf1424f40dd8976)) (q (w 0x58c03240df8946 0x132c1e284cc80cb 0x14c03284a681ef 0x45403380db025a) (w 0x14c32f806480cf 0x19c0eb80af0172 0x96c00a84a704b6 0x31a029c0b904ba))) (q (q (w 0x196057860b0d36 0x14e05c805302ed 0xd242c181b3060d 0x182c28280a70696) (w 0x5dc029811504b6 0xbac27b857c80cf 0x11640328505060e 0x1092053c25b0592)) (q (w 0x16c14980370502 0x31c14b824303ce 0x96c183830900b2 0xe6405a84b280b3) (w 0x1a0c02d82430a46 0xb1c162829f04ae 0x19c053805908ee 0x654126405984b6))))) (q (q (q (q (w 0x14342c4848d0b76 0x16e12d808102aa 0x16402d83970689 0x9ec255405980a6) (w 0x74c182812d0486 0x5dc1db83950726 0x96c0578639001e 0xe7c2c681d280b7)) (q (w 0x16ec1a583b10b6a 0x16c16d82c905fe 0x3c0bb8053022a 0x16e02c825b015e) (w 0x61c25684cf0801 0x7d410186a5018a 0x58c02d8563004a 0x129c02980ad022a))) (q (q (w 0x96c007817700ba 0xae409b400f80b2 0x183c007851880a7 0x3c12e405984b6) (w 0xd4c13a400f80b2 0xe541da86550766 0x96c307800f094a 0x96c00784a50792)) (q (w 0x183c303822480b3 0x16412d800f094a 0x3c24084a480b3 0x15c015405b84b6) (w 0xf8c03681e90116 0x64c21981af0196 0x76c15285b9093a 0x25c12d81630d4a)))) (q (q (q (w 0x75425684a704de 0xbd4056801504b6 0xedc15c825b03aa 0x96c307825c8057) (w 0x16c0b6838d0056 0x1bc026402b8a86 0xa54149819304e2 0x100c20f80170cd2)) (q (w 0xd8c231845b07ba 0x146a026c4db092a 0x15e14d82f70a5e 0xf1424a404d809a) (w 0x25c02b405b8c9e 0x18a4090856080af 0xa3202ec1e50a9e 0x124c033c6290242))) (q (q (w 0xf1402e80570486 0x96c00784a50292 0x90c033804a80af 0x83409084e28097) (w 0x9c4000405d8c52 0xc3c00d838304f2 0x5c0c382350462 0xf74201841b08ce)) (q (w 0xa4c21484250842 0x13418c839f052e 0x12c02e80f703ce 0x58c02d805709b6) (w 0x14b406f801501ba 0xedc19e82b905aa 0x5b41c68593076a 0x52409683270742))))))) (q (q (q (q (q (q (w 0x12940e981d5012e 0x1643078543001e 0x181c05e802b04b6 0x600784a504b6) (w 0x24c0278223005d 0x44c1eb83390772 0x504078834b024e 0x129402c80010a56)) (q (w 0x5dc000c25b001e 0xeec000c0010122 0xfd200bc403001f 0x113c195842d0746) (w 0x6e000820507b6 0x13e2015c03f0381 0x40c1402f89ce 0xed418b8364807f))) (q (q (w 0x12cc032838d095e 0x116c0bd84b50002 0x2bc25780970212 0x2a424e84ab0966) (w 0x4b40ac866f0002 0x40e6404b8c72 0x13e00082fa809b 0x85a02bc0010391)) (q (w 0x41d540598002 0x176000810880b7 0xef2033c00106c1 0x41ed406d8002) (w 0x206000837880df 0xfd2045c0010541 0x414240918002 0x29e00083288127)))) (q (q (q (w 0x103205ac0010811 0x41e740b98002 0x36e00084168197 0x10d206ec0010839) (w 0x417940df8002 0x3de000819c81e3 0x42067c001019d 0x411c40118002)) (q (w 0x3fe000835e81f7 0xbe2084c00103f5 0x40d0410d8002 0x46e00084148227) (w 0x11aa093c0010821 0x41a641378002 0x53e0008290828b 0xbf20adc00108a1))) (q (q (w 0x422641678002 0x5d6000831282d3 0x14420bbc00104f9 0x426b417b8002) (w 0x28e00080a282fb 0x42a046c0010119 0x2dc07040018002 0x42e02e847a81c3)) (q (w 0xafc0dc80a7033d 0x90c02740a780ee 0x1bc1868212809f 0x12c427481fe8307) (w 0x6560b182148327 0x5da0cec47104f1 0x1dc084417782c6 0x145c2118066833f))))) (q (q (q (q (w 0x2b412382768343 0x6961d180928347 0x6be04982430aa5 0x50c252803701bd) (w 0x12543488037825a 0x94c0d7839b019a 0xae4164852d059a 0x9941bb40cd869e)) (q (w 0x6bc04e80cc835f 0xb241a7852d0642 0xd3c1dc860f05aa 0x1774299860a813b) (w 0x183c04f40cd812e 0x6be19081ae8367 0xd3c0d782e104c1 0x33430781b309e6))) (q (q (w 0x6be1a7868c819b 0x6ce130839b05c1 0x90c15c8093095d 0x9840d780cd0366) (w 0x111c0bf8278835f 0x63c1f283d108e2 0x5f4348417f8316 0x40c1d0835b02fe)) (q (w 0x11a422080cd069e 0x3bc092417d80ce 0x8b412941b3816e 0x73611385c30393) (w 0x1a440a88037092d 0xed41c58253069e 0x7341a7817d061a 0x38c2a24037813a)))) (q (q (q (w 0xc3412984c30ba2 0xdc25f84b70986 0x1bc22780bb039a 0x5fa01bc09d0c1e) (w 0x1dc07185650c6a 0x6c408d85710336 0x33408183a106b6 0x3c1ec840f02c6)) (q (w 0xdc03384690882 0xe140ca40bb813a 0x44c0718565076a 0xd3c05d84bf00ee) (w 0x1de01b809d0c1e 0xed41c281cd0059 0x19c2348077069e 0x2740d7803702c6))) (q (q (w 0xde0a580d6805b 0xd9a03bc39d007d 0x42c285409d857e 0x33610182308177) (w 0x24206bc33f0305 0xe940cd410384d6 0x46e062837c8217 0x19c1e98151894e)) (q (w 0x5fe06280dc82fb 0x2d41e581b5036d 0x5dc0b1807500e6 0x49a039c0c10186) (w 0x68c257807589e2 0x118404a40c1895a 0x5c0c040b38166 0xf40ae8123017e)))))) (q (q (q (q (q (w 0x16d4077866b034e 0x5e0a481d30312 0x5ec258807d0c2d 0x12cc27884b505e2) (w 0x74c2988015025a 0x12bc23080b30b6a 0x5e25380170056 0xfa015c56d0121)) (q (w 0x17c041403d899e 0x15ac0b5405f8566 0x24605b85468107 0xf2a050c0a10951) (w 0xfda01cc03b0072 0x1a742ee403b83ca 0x2de07085568167 0x1e10780070a95))) (q (q (w 0x12bc24e848b0969 0x83c00183cc8187 0x129a001c007003e 0xc22003c4b102ee) (w 0x40c1401f83fa 0x6f404680b881c3 0x2e635280f6811b 0x1292091c3d50949)) (q (w 0x53425241278082 0x1e00384a4829b 0x5ae01382ad0431 0x2e005800d0115) (w 0x61a006c0ef0949 0x3be06286a306f6 0x129207fc0ff0949 0x199c0ad41898c2e)))) (q (q (q (w 0x6860d0843c832b 0x1292048c1410121 0x50c0d941af8cae 0x12c4137801a8287) (w 0x6e27484ad096a 0x30a0d8c4f10125 0x187405041b3862e 0x93c11f41b5812e)) (q (w 0x63c09e804c836f 0x4f62b3837e809b 0x2bc183825708ed 0x15e423b8630837b) (w 0x7640a481c0839b 0x10433c4149812e 0x31c14f84768383 0x162c13441bd837a))) (q (q (w 0x74402d41cf8612 0x1a9c19782b280b7 0x186c30c41d185aa 0x10409441d98482) (w 0x52c331412984b2 0x7dc12b81f9008e 0x164427a82c708ee 0x9540018677051a)) (q (w 0x79e29884a483b7 0x7b62bc867b03ed 0xa5c11085e5051d 0x73e1838309039e) (w 0x129c339811b0949 0x16a08dc00f0806 0x19d4023814b02c6 0xae4049824309e2))))) (q (q (q (q (w 0x129c00181790566 0x38c19d4047841a 0x1c410684a70226 0x13c2023c04700b7) (w 0x24c19e82430c42 0xac410182b90656 0x11a41c1826b056e 0x13a4036844b00ce)) (q (w 0x44e2538163094a 0x155408c80490125 0x74424e80730112 0xfe408980e706a2) (w 0x1b4225800f07b2 0x129c0b180710922 0xcf412186208093 0x168c19580930966))) (q (q (w 0xadc15882030572 0xe0c135806d0896 0x12d40338469061a 0x58c25884af094a) (w 0xc341804073894e 0x1cc1a880898326 0xf640b18049096a 0x112c0338469001e)) (q (w 0x12c425784a700da 0x46c257804700e2 0x7540a085b48093 0x5dc039c4a503ae) (w 0x12bc02384b10092 0x13c2023c11b094e 0x12b424e80cb006e 0x129401b80c08093)))) (q (q (q (w 0x12ca01bc4a50092 0xdc25a82bb0b8e 0x12b401f850f094a 0x11c257817d0922) (w 0x420340378236 0x11040c9830d018a 0x39c036844b00ce 0x11e25383a10003)) (q (w 0xd4402380890969 0x3c1ec816300e6 0x1b4225806708d2 0xde01b84b1094e) (w 0x124425982bb0969 0xa6c1e04047895a 0x12625784ab0966 0xfc21386670a35))) (q (q (w 0x24a01bc037095e 0x2039c3170942 0x11a40b180b50112 0x6036844b00ce) (w 0x16e106805b0565 0x142424880410049 0x16c15c852d0496 0x96257803f0a1e)) (q (w 0x94106841300b5 0x2a403a40258966 0x127415e819e8083 0x12bc01b84a70082) (w 0x1a012c025095a 0x90c27880710a4e 0x146c0b3814f03ca 0xfc28784270536)))))))) (q (q (q (q (q (q (q (w 0xa62020c025095e 0xa9c00382430406 0x2a424e86a50196 0x12b401f8431094e) (w 0x12bc02084ad00ea 0x33a003c037004a 0x1c02440258582 0xb60168020800f)) (q (w 0x17bc0124041800e 0x564054849d0186 0x9602e847b096a 0x12b415c805b0955) (w 0xa6c1f780590146 0x1040128491096a 0x9601b8007094e 0x494071810b0305))) (q (q (w 0x12941bf814b088a 0xf6400084e902c6 0x12d40338469001e 0x10400384b1094e) (w 0x198409b4001804a 0x19c234838304d6 0x52c05b8124800f 0x9607180e7094a)) (q (w 0x73a000c001095d 0xde16480650a0a 0x106106800300bd 0x17a024c65f07e5) (w 0x12940768667019a 0x10425585bd0092 0x1941648037015a 0x12cc01f84270a2a)))) (q (q (q (w 0x166282813a806f 0x14e35280530211 0xdc2568059015a 0x129c01f806d084e) (w 0x13a40b1813c806f 0x14a02cc4a70592 0x12b4253806d0346 0xdc033846900b2)) (q (w 0x12ac124814480a7 0x124402c84ad00a6 0x11a425984b100ca 0x2e201bc03700ce) (w 0x68c24e81b903da 0x1294048809480a7 0x16e0de80598092 0x20424e82dd00b1))) (q (q (w 0x14c02d84ad096a 0x12d42778431094e 0x17423d800f07b2 0x104c02040538966) (w 0x2e2020c0ad041a 0xd6202cc49d0372 0x129404881630cba 0x6e402c80410092)) (q (w 0x14c05680af093a 0x129c25a800f07b2 0xae42c581cc8083 0x127405380cf095a) (w 0x92411b40538346 0x16e25584b30922 0x31c0de82b90191 0x12c4029805b05ba))))) (q (q (q (q (w 0xad2029c4b504e6 0x168c1c180710406 0x11a4274816301ee 0x12c4036844b00ce) (w 0x6e406784ad0572 0x14c056849d014e 0x12cc25a84b104e6 0xf6401f8431094e)) (q (w 0x17423d845b001e 0xb9c03c40418082 0x14e05985dd053a 0x12d425381db00b1) (w 0x17e3078053015a 0xba407b80790b91 0x9ac07784a50296 0x100c220866700ee))) (q (q (w 0x12ac007806700b2 0x2b424e81b900be 0x183c25384b500a6 0xc1419085a080b3) (w 0x17e12a820900f6 0x12c40b180250335 0x12740dc800f07b2 0x14c05684b5094e)) (q (w 0x1292012c0590c1e 0x4842524045808a 0x19606a84a480b3 0x1292036c6190949) (w 0x170425240758c2a 0x1e621584a480ef 0x129203dc5c50949 0x4ac25240818cca)))) (q (q (q (w 0x24608a86ac8113 0x1292049c52b0949 0x364252409581da 0x23e04784a48147) (w 0x1292053c45f0949 0x122425240ad824a 0x2d620c84a4815f 0x1292021c0430949)) (q (w 0x1a842524035806a 0x2e612284a4816f 0x1292060c2c30949 0x5c25240c78286) (w 0x32609484a4802f 0x1292065c1d90949 0x70425240cd8292 0x35614584a4819f))) (q (q (w 0x25c04985b50199 0x4007840302a2 0x402080370003 0x3a000c001004a) (w 0x42544025830a 0x100c33484a68003 0x60008191001e 0x160c050859b0135)) (q (w 0x2ac16e4037823e 0x25c34281b48083 0x53406440938136 0x12fc0b084c28157) (w 0x32626384c5097a 0x3a41f281650339 0xb4429685f8819b 0x39e2eb831e81b3)))))) (q (q (q (q (q (w 0xcf41d3804f06e5 0x111405680e30306 0x102c02b810d025a 0x13e0c8805d086e) (w 0x8f40f28315091d 0x156a02bc24f036e 0x26a056c24f08ba 0x53411540b38166)) (q (w 0x95400f40ed84ce 0x3de247823c803f 0x682050c0ed0141 0x2076c03f084e) (w 0x187c004410b8332 0x2560008449012a 0x6ac1558083034d 0xcec01a8095000a))) (q (q (w 0x20a002c0010892 0x8340d740838556 0x20c0d540958002 0x20e000861f0002) (w 0x12d2089c6270ca9 0x87c000411581ae 0x5600a80008233 0x5a08dc1ab0001)) (q (w 0xae40d840178216 0x80c27185db024e 0x77c07184b101b6 0x5c141809f01b2) (w 0x3662578001000a 0x12c408ac1150965 0x3640718005023f 0x3ce079800081b3)))) (q (q (q (w 0x2090c4490001 0x1f4000407f80fe 0x4960d3800080fb 0x2094c1ad0001) (w 0x34000412b8352 0x4de2a88000801b 0x209dc61f0001 0x1e4000407580ea)) (q (w 0x3f607e800080f3 0x5ca075c10b01d5 0x42c00c413d8216 0x20604080008033) (w 0x2085c3890001 0xd1c00040ff81fe 0x50e2a280008283 0x20a2c1890001))) (q (q (w 0x120c000408f811e 0x29e05380008293 0x20a5c4ed0001 0x2d400040af815e) (w 0x53e2a08000816b 0x20a8c63d0001 0x7cc00041618a72 0x10e021800082c7)) (q (w 0x201ac0350001 0xc0c00040b98172 0x31e063800082cf 0x12c2000c2a30001) (w 0x190c0c14173800a 0x17421b84ab00d6 0x12bc0b980d901c6 0x38c0b981150966))))) (q (q (q (q (w 0x80c00084b481b3 0x12c404f80db01ae 0x1407180d90966 0x19405e4001802e) (w 0x53c080814280cb 0x17a40a140d785a2 0x12ac257806b0572 0x46404f80d70966)) (q (w 0x32a035c05d086e 0x12442d181270406 0x12d42588473061a 0x116c25984a9095e) (w 0x1ac037844f00ba 0x32e00280170002 0x46c03e81b3095d 0x5c000806b0196))) (q (q (w 0xc340b340cb800a 0x12c404f84b500fa 0x403580cb0966 0x14037844f002e) (w 0x1600b80a48003 0x78a035c08d0951 0x114127857508ba 0x136429d8006808b)) (q (w 0x103c0e584a8800f 0x25c2f180a4811b 0xe7c14b81948197 0x1fc0a081250c4e) (w 0x25419b80c1028a 0x5d2060c0010242 0x5a400340d782d2 0xdcc121812b02ba)))) (q (q (q (w 0x56a06cc11b01c6 0x4ac0ae80070536 0xe7c1b6823f03ca 0x1643548137071e) (w 0x9fc1ab80d9028e 0x38c0e480ad03c2 0x406080c70236 0xc6405f80d6800f)) (q (w 0xdcc1b880b70486 0x12d4035849c80b3 0x1ac26084dc80d7 0x4b421f800f011a) (w 0x7840ef835700b2 0x3040638009008a 0x1f403880030002 0x82001c00700fe))) (q (q (w 0x5c2794007818e 0xe00080ab0006 0x97c2a480610255 0x304001800980ea) (w 0x12bc010806a808b 0x114038807d002e 0x22000c001018e 0x400b809f00fa)) (q (w 0x4a2000c0c10006 0x157c03c400382ba 0x4ec0898124802f 0x12b202cc161008b) (w 0x80c0a28071007a 0x4aa01ec1210676 0x11a4030c0f902ba 0x422035c03d00ce))))))) (q (q (q (q (q (q (w 0x12b4274826f0056 0xf601e806b00e2 0x1ae00b807500f1 0x17fa01ec0010079) (w 0x13a4121832b024e 0x5ec2588273008e 0x113c02e8437096a 0xf4000803500de)) (q (w 0x14000803d00e6 0x5401a4005895e 0x1940118500807b 0xd0c05a8149017a) (w 0xa6c00840238242 0x80c256821b04de 0x31c01181210676 0x462578001000a))) (q (q (w 0x44053812309e5 0x40358121000a 0x462da81e68003 0x12a4258804f0969) (w 0x12bc06380070022 0x140658001000a 0x3dc105823e8003 0x3d41824005861a)) (q (w 0x28c33140238566 0x13e071811e808f 0x10c03680130111 0x10e05c80448027) (w 0x21401882df076d 0x164a022c13b024a 0x2c2018c1250062 0xcec0a582ab06d6)))) (q (q (q (w 0x2040a6843f00fa 0x33c04c40658242 0x1ce04b80a080db 0x3433780d50179) (w 0x54008811e80f3 0x514071800d801a 0x6c25540818236 0x12b427483248037)) (q (w 0x48400640898956 0x19401e400d81c6 0x15640c3409f8002 0x34092807b02ba) (w 0x204007840300fe 0x12c402d84b480f7 0x116c00a8001037a 0x20404f807b00ba))) (q (q (w 0x6fc1c3806280b7 0x74075815f031a 0xbc42d180d1020a 0x16f424e84e9021e) (w 0x12ac08f84b50966 0x113c03d805b0962 0x3c02e806f08b6 0x20404f807d002a)) (q (w 0x18e063801080b7 0x10fc023405b80b6 0x5e000803d002e 0x12b425a809d0939) (w 0x5403880010346 0x16c040803f0862 0x54037844f0112 0x204006805b002e))))) (q (q (q (q (w 0x20c01a400d80c6 0x5e090808f0676 0xf60ef82c90cf9 0x12a4071819101fd) (w 0x19ec2c1803d023e 0x5c007840f001a 0xa5c14740478002 0x8c164811e80b7)) (q (w 0x46c13580e300b6 0xfc21380470a92 0x5e03a8001002e 0x254011c1c900bd) (w 0x51400440478002 0x13a004c017008e 0x25433d8583007a 0xc6c25440178002))) (q (q (w 0x5c03b812d011a 0x19ec0078583007a 0x1fc03e800d0002 0xc401a40178012) (w 0x15f411440318242 0x47a014c14f0052 0xc407180290c06 0x5e0008009002e)) (q (w 0x400480310085 0x740754017802e 0xea42d1818b0272 0x1274274804d0b3e) (w 0x47c25484b3096a 0x112c20780170962 0x401884df001e 0x5e004807d001a)))) (q (q (q (w 0xc440968319015d 0x199c22184e90752 0x8425484b5093a 0x31c032802300de) (w 0x4004807d002e 0x1140a24009801a 0xcec03580350422 0x18200bc0010242)) (q (w 0x3400b84df08ce 0xac152401d8012 0x14d425684e904de 0x24006801709be) (w 0x4fa011c01d00e2 0x57c0938207027a 0x3e400982ef009a 0x12c425684a90966))) (q (q (w 0x119c29a811f01c6 0x1c4007840f09be 0x7403880230552 0x3400b84df0a6a) (w 0x1e003800d8012 0x4e0f781dd0b41 0x15ec3248397091d 0x2412a80130bba)) (q (w 0x4e0068001000e 0x19042bd82d90215 0xcec31b81eb028a 0x412a80130242) (w 0x36003800d0012 0x1c006806b0035 0x38c08d40078012 0x11dc13180988013)))))) (q (q (q (q (q (w 0x25c0b1830b060e 0x26c2ca8098801b 0x3414f858308ee 0x1b2006c09702c6) (w 0x1c04b80930346 0x1e408d40138002 0xbc40e280ba802f 0x12cc06484b1096a)) (q (w 0x6e037844f006e 0x21c26a823709a5 0x5400b80710212 0xae418582430036) (w 0xfc2188097060e 0x1ca00bc05d08b6 0x1ac00b80c70022 0x4003800d0026))) (q (q (w 0x3b401d815a8023 0x4400682970b06 0x600380970002 0x74a003c65f02fd) (w 0x2f4003819702a6 0x38c000800781e6 0x46c0718015023e 0xf4c0628180801b)) (q (w 0x34254401180ce 0x4e1f38018801b 0x2427d4017820e 0x1bc290800d026a) (w 0x12aa006c4b30002 0x62c0c040198476 0xb4006401b82be 0x198c314817a803b)))) (q (q (q (w 0x90c10182330956 0x4b407182510676 0x2f419180df01f6 0xff40e9402382a2) (w 0x4cc00480dc8053 0x12a40cb80288057 0xa60ab84910056 0x5ec094833305a5)) (q (w 0x90c21782650186 0x18e422b825106e2 0x8c0c3815d0052 0xfc033851507a6) (w 0x54405e80c50646 0x8e006801d0002 0x3ec06880e501cd 0x40c158402981be))) (q (q (w 0x30c19582cf034a 0x10bc101817b095e 0x15c00282410486 0x4037844f0886) (w 0xcc27484b50962 0x17ec0148667000b 0x1aac20381e503e2 0x12c425a84e9018a)) (q (w 0x1bc033844308d2 0x741ad80010046 0x554052401d801a 0x54405e802100a6) (w 0xff40174023812e 0x964279402b802a 0xa4019801f047e 0x79401584a90036))))) (q (q (q (q (w 0x22c18c81f10956 0x8c25886ab01e2 0x1bc033844307a6 0x400e8097018a) (w 0x13ea006c00d06b6 0x46c09b80e30c26 0x1bc290800d003b 0x5c275401f8002)) (q (w 0x4d421c84ff031e 0x12cc25480c5002f 0x102c006816d003e 0x4037852100ba) (w 0x5940c34023864e 0x2c016c0e90057 0x12a409a84eb01be 0x314355831d003a))) (q (q (w 0x14840b684b30962 0x19c1e9806f0886 0x7600680010046 0x40c880030021) (w 0x964199823c8007 0xac01c4011880a 0x3ec01980110956 0x5c4248800301c6)) (q (w 0x5b40e1812d0266 0xf4c062801d001a 0x7c254800100ce 0x7e0ac84648007) (w 0x18e400f81c30951 0x12c404581e5000a 0x4062800d01be 0x1a5a002c01d0006)))) (q (q (q (w 0x13a42548131025e 0x5b4002812d08ca 0x110c00e835b001a 0x4062800300de) (w 0x16004817e8007 0x7400683910005 0x2609b81d48007 0x92002c0050001)) (q (w 0x2425480c5038e 0xc04b800d0002 0x5740c34003800a 0x3140bf80e3024a) (w 0x16000806707a6 0x16002812d08c9 0xff40a8816f0179 0x4ec0424005800a))) (q (q (w 0x38c025828d0bfa 0x37c02880550152 0x1194096809102fe 0x400280030cde) (w 0x50c07180068013 0x1600080050012 0x18a410182ef0959 0x1e00180710676)) (q (w 0x4cc01980110921 0x38c0bf80fb025a 0xa52003c001000e 0x1c255866701de) (w 0x109c218844307a6 0x12a41e1806f00ce 0x3c0050002 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,46),(1,154),(2,1925313),(3,1974507),(5,7180771335),(7,432),(9,747747822181267056001584267302),(10,2072769),(11,6491118823108328311968626328780832),(12,936859786455662607),(13,170428664815654),(16,16980517036),(20,33853871025358937518366734),(22,767555165041283538258344853510),(32,15100780689),(36,131955220938799),(38,1441214007527940128),(44,139104328958122),(46,413),(51,420),(52,936857583808274447),(55,424),(69,7181221926),(73,123708951232545),(77,12886179873),(82,15033958433),(89,1085491218140626977),(97,1135030261869314080),(102,61479310088792000937258660280739889158),(111,3221610510),(112,4575274454475914690598),(126,120960977617053),(134,35737886392352),(136,12953411744),(143,138554573144106),(161,1474730),(168,16175161517),(181,1053958324973297819),(225,4362469408),(363,111225787599529898595065903),(483,11806425149670160719904),(489,3449143),(508,3547439),(513,3547447),(544,3449191),(545,3481959),(551,3481963),(564,3449203),(628,1917027),(656,3481903),(658,113813212414094),(671,1085495067438227601),(703,128657693171867),(721,13356005721448725102666),(765,203418040549429),(775,16980517057),(819,1687623),(823,12953493664),(853,196819762872367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2501563,get4 s2501563 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2501563 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x4d402681bb0025 0x12cc062801b078e 0x1419384b50952 0x1bc290805d0816) (w 0x4003806707a6 0x82003c015000b 0x6c00b84b302a2 0x19c205852107a6)) (q (w 0x12a4193805d00de 0x1400080c5000e 0x11a42fd8028800b 0x31404581f100ce) (w 0x1e03784430d56 0x3f4061400986b6 0x9c2bf816b0432 0x1494006c24304aa))) (q (q (w 0x2401980690482 0xc6425a84e90a7e 0x79403784430d56 0x2606284b10116) (w 0x31404581e90059 0x13a42fd811f07a6 0xc740338469096a 0x110c25886ab0966)) (q (w 0x24000800500de 0x199c00080050006 0x31400284b10116 0x3411f40098002) (w 0x70a006c2410a4a 0x12ac1178331022e 0xd6c0038033001a 0x1bc25a84e9089e)))) (q (q (q (w 0x314258808b03ca 0x90c00c40078952 0xb5c06f8203045e 0x1c25981350b46) (w 0x22c0f280090952 0x12c427484b5018a 0x113c02e845b0006 0xe000800500de)) (q (w 0x332003c0e10115 0x2c08b810d01a6 0x19c22086ab08d2 0x31400d800701ca) (w 0xa2004c00f0806 0x6c004811d026a 0x7c4007840307f2 0x22c03384410d56))) (q (q (w 0x183c02c4009818a 0x1c07180090952 0xe8425884e9018a 0xe00280010006) (w 0x1040244005814a 0xc00280010136 0x2cc00280030126 0x60018097000a)) (q (w 0x25c33781110285 0x10006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h15 h31 h55 h59 h61 h76 h79 h94 h95 h97 h123 h124 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have u27 := (R (R (R Z3964 u15 15) u79 79) u91 91)
  have u43 := (R (R (R Z3970 u15 15) u79 79) u107 107)
  have u51 := (R (R (R Z3975 u15 15) u79 79) u115 115)
  have u57 := (R (R (R Z3978 u15 15) u79 79) u121 121)
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2501563 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1850,Z3578,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z664,(R u98 Z2148 98),Z3879,Z664⟩,⟨(R Z1074 u81 81),Z2476,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u57 Z2935 57) u59 59) u61 61),(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1932 98),Z3718,(R u65 Z232 65)⟩,⟨(R u12 Z794 12),Z2276,Z3956,(R u12 Z794 12)⟩,⟨Z1158,(R u124 Z2690 124),Z1158,Z1158⟩,⟨(R (R Z1473 u31 31) u61 61),Z3177,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z336,(R (R Z2010 u111 111) u119 119),Z3787,Z336⟩,⟨(R u27 Z922 27),Z2345,Z4070,(R u27 Z922 27)⟩,⟨Z1210,(R Z2779 u50 50),Z1210,Z1210⟩,⟨Z1521,(R u63 Z3267 63),Z1521,Z1521⟩⟩,⟨⟨(R u65 Z452 65),Z2054,Z3831,(R u65 Z452 65)⟩,⟨(R u82 Z1011 82),Z2374,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u57 Z1245 57),(R Z2881 u55 55),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u98 Z1739 98),Z3456,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1880,Z3601,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z681,(R u98 Z2161 98),Z3883,Z681⟩,⟨(R u18 Z1088 18),(R (R Z2485 u111 111) u128 128),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z1394,(R (R Z2991 u50 50) u60 60),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1943 98),Z3724,(R u65 Z239 65)⟩,⟨Z817,(R Z2302 u61 61),(R (R Z3966 u15 15) u79 79),Z817⟩,⟨(R (R Z1180 u95 95) u119 119),Z2710,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z3198 u61 61),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩⟩,⟨⟨Z363,Z2021,Z3801,Z363⟩,⟨(R (R (R Z965 u81 81) u91 91) u115 115),Z2358,Z4104,(R (R (R Z965 u81 81) u91 91) u115 115)⟩,⟨Z1216,Z2787,Z1216,Z1216⟩,⟨(R Z1629 u31 31),(R u63 Z3274 63),(R Z1629 u31 31),(R Z1629 u31 31)⟩⟩,⟨⟨(R (R (R (R Z561 u76 76) u79 79) u91 91) u107 107),Z2060,Z3837,(R (R (R (R Z561 u76 76) u79 79) u91 91) u107 107)⟩,⟨Z1039,(R u63 Z2385 63),Z1039,Z1039⟩,⟨(R (R (R Z1283 u81 81) u91 91) u121 121),Z2898,(R (R (R Z1283 u81 81) u91 91) u121 121),(R (R (R Z1283 u81 81) u91 91) u121 121)⟩,⟨(R u51 (R u43 Z1766 43) 51),Z3493,(R u51 (R u43 Z1766 43) 51),(R u51 (R u43 Z1766 43) 51)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1894,Z3620,(R u65 Z127 65)⟩,⟨Z701,(R (R u43 (R Z2193 u11 11) 43) u59 59),(R (R Z3897 u15 15) u79 79),Z701⟩,⟨(R u82 Z1115 82),(R (R (R u51 Z2615 51) u55 55) u59 59),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u27 (R u12 Z1400 12) 27),(R u124 (R u123 Z3099 123) 124),(R u27 (R u12 Z1400 12) 27),(R u27 (R u12 Z1400 12) 27)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1979 u55 55),Z3739,(R Z296 u66 66)⟩,⟨(R (R Z824 u76 76) u79 79),(R (R Z2325 u111 111) u125 125),(R (R Z3976 u15 15) u79 79),(R (R Z824 u76 76) u79 79)⟩,⟨Z1187,(R (R Z2726 u55 55) u61 61),Z1187,Z1187⟩,⟨Z1503,Z3220,Z1503,Z1503⟩⟩,⟨⟨Z387,Z2042,Z3809,Z387⟩,⟨(R u18 Z983 18),Z2363,Z4124,(R u18 Z983 18)⟩,⟨Z1224,Z2795,Z1224,Z1224⟩,⟨(R (R Z1653 u94 94) u95 95),Z3328,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩⟩,⟨⟨Z618,(R u57 (R u43 Z2080 43) 57),Z3847,Z618⟩,⟨Z1053,(R u63 Z2396 63),Z1053,Z1053⟩,⟨(R u18 Z1302 18),(R (R Z2907 u119 119) u128 128),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u34 Z1802 34),Z3538,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z1903 u97 97),Z3641,(R u1 Z206 1)⟩,⟨(R u12 Z788 12),(R u43 Z2228 43),Z3914,(R u12 Z788 12)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2647,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1447,(R u124 (R u123 Z3106 123) 124),Z1447,Z1447⟩⟩,⟨⟨Z316,(R (R Z2005 u111 111) u119 119),Z3762,Z316⟩,⟨(R u82 Z907 82),Z2329,Z4056,(R u82 Z907 82)⟩,⟨Z1197,(R (R Z2750 u119 119) u125 125),Z1197,Z1197⟩,⟨Z1510,(R (R (R Z3227 u94 94) u125 125) u128 128),Z1510,Z1510⟩⟩,⟨⟨(R u65 Z437 65),Z2047,Z3823,(R u65 Z437 65)⟩,⟨(R u82 Z1000 82),Z2368,Z4136,(R u82 Z1000 82)⟩,⟨Z1228,(R Z2805 u114 114),Z1228,Z1228⟩,⟨(R (R Z1657 u95 95) u128 128),Z3339,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨Z650,(R u34 Z2125 34),Z3866,Z650⟩,⟨Z1065,Z2458,Z1065,Z1065⟩,⟨(R u82 Z1328 82),(R u57 Z2922 57),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u98 Z1828 98),Z3543,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1852,Z3579,(R u65 Z24 65)⟩,⟨(R Z665 u79 79),(R u98 Z2151 98),Z3880,(R Z665 u79 79)⟩,⟨Z1076,Z2479,Z1076,Z1076⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u31 31) u59 59),(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R (R u27 (R Z1364 u11 11) 27) u31 31) u59 59),(R (R (R u27 (R Z1364 u11 11) 27) u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1936 98),Z3719,(R u65 Z233 65)⟩,⟨(R u12 Z795 12),(R Z2297 u61 61),Z3957,(R u12 Z795 12)⟩,⟨(R Z1176 u95 95),(R u124 Z2691 124),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1490,Z3194,Z1490,Z1490⟩⟩,⟨⟨Z342,Z2011,Z3789,Z342⟩,⟨(R u27 Z934 27),Z2349,Z4074,(R u27 Z934 27)⟩,⟨Z1212,Z2781,Z1212,Z1212⟩,⟨Z1606,(R u63 Z3268 63),Z1606,Z1606⟩⟩,⟨⟨(R u12 Z471 12),Z2055,Z3832,(R u12 Z471 12)⟩,⟨Z1023,Z2375,Z1023,Z1023⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z2882 u55 55),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3458,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1881,Z3614,(R u1 Z100 1)⟩,⟨Z693,Z2166,Z3884,Z693⟩,⟨(R u18 Z1089 18),(R (R Z2486 u111 111) u128 128),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u27 Z1395 27),(R u124 Z3003 124),(R u27 Z1395 27),(R u27 Z1395 27)⟩⟩,⟨⟨Z249,(R u98 Z1948 98),Z3733,Z249⟩,⟨Z818,Z2311,(R (R Z3969 u15 15) u79 79),Z818⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2721 u55 55) u61 61),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z3199 u61 61),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩⟩,⟨⟨Z378,Z2031,Z3803,Z378⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),Z2359,Z4105,(R (R (R Z967 u81 81) u91 91) u115 115)⟩,⟨Z1217,Z2788,Z1217,Z1217⟩,⟨(R Z1630 u31 31),Z3317,(R Z1630 u31 31),(R Z1630 u31 31)⟩⟩,⟨⟨(R (R (R (R Z563 u76 76) u79 79) u91 91) u107 107),Z2064,Z3839,(R (R (R (R Z563 u76 76) u79 79) u91 91) u107 107)⟩,⟨(R Z1044 u17 17),(R u63 (R u43 Z2388 43) 63),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R (R (R Z1285 u81 81) u91 91) u121 121),Z2901,(R (R (R Z1285 u81 81) u91 91) u121 121),(R (R (R Z1285 u81 81) u91 91) u121 121)⟩,⟨Z1779,Z3495,Z1779,Z1779⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1898,Z3635,(R u65 Z130 65)⟩,⟨Z712,(R (R u43 (R Z2195 u11 11) 43) u59 59),Z3906,Z712⟩,⟨(R Z1126 u94 94),(R (R (R u51 Z2616 51) u55 55) u59 59),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u27 (R u12 Z1402 12) 27),(R u124 (R u123 Z3100 123) 124),(R u27 (R u12 Z1402 12) 27),(R u27 (R u12 Z1402 12) 27)⟩⟩,⟨⟨Z300,(R Z1982 u55 55),Z3741,Z300⟩,⟨(R (R Z825 u76 76) u79 79),(R (R Z2326 u111 111) u125 125),(R (R Z3977 u15 15) u79 79),(R (R Z825 u76 76) u79 79)⟩,⟨Z1190,Z2736,Z1190,Z1190⟩,⟨Z1504,(R (R Z3224 u125 125) u128 128),Z1504,Z1504⟩⟩,⟨⟨Z396,Z2043,Z3810,Z396⟩,⟨(R u18 Z985 18),Z2364,Z4128,(R u18 Z985 18)⟩,⟨Z1225,Z2799,Z1225,Z1225⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z3333,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩⟩,⟨⟨Z624,Z2097,Z3848,Z624⟩,⟨Z1058,(R u63 (R u43 Z2399 43) 63),Z1058,Z1058⟩,⟨Z1311,(R (R Z2909 u119 119) u128 128),Z1311,Z1311⟩,⟨(R u34 Z1810 34),Z3539,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u34 Z1910 34),Z3684,(R u1 Z207 1)⟩,⟨(R u12 Z789 12),(R u43 (R u12 Z2230 12) 43),Z3917,(R u12 Z789 12)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u51 Z2653 51),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1469 u31 31) u61 61),(R u124 (R u123 Z3107 123) 124),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z319,(R Z2006 u111 111),Z3763,Z319⟩,⟨(R u82 Z910 82),Z2332,Z4061,(R u82 Z910 82)⟩,⟨Z1198,(R (R (R Z2752 u113 113) u119 119) u125 125),Z1198,Z1198⟩,⟨Z1515,(R u63 Z3235 63),Z1515,Z1515⟩⟩,⟨⟨(R u65 Z440 65),Z2051,Z3826,(R u65 Z440 65)⟩,⟨(R u82 Z1007 82),Z2369,Z4137,(R u82 Z1007 82)⟩,⟨Z1231,Z2859,Z1231,Z1231⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3341,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z652,(R u34 Z2128 34),Z3873,Z652⟩,⟨Z1069,Z2459,Z1069,Z1069⟩,⟨(R u82 Z1329 82),(R u57 Z2932 57),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1836 98),Z3570,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1866,Z3591,(R u65 Z25 65)⟩,⟨(R Z666 u79 79),(R u98 Z2154 98),Z3881,(R Z666 u79 79)⟩,⟨(R u18 Z1077 18),(R (R Z2482 u111 111) u128 128),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R (R (R u27 (R Z1366 u11 11) 27) u31 31) u59 59),Z2965,(R (R (R u27 (R Z1366 u11 11) 27) u31 31) u59 59),(R (R (R u27 (R Z1366 u11 11) 27) u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1937 98),Z3721,(R u65 Z237 65)⟩,⟨(R u12 Z796 12),(R Z2299 u61 61),(R (R Z3963 u15 15) u79 79),(R u12 Z796 12)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2696 u114 114) u115 115),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1494 u94 94) u95 95),Z3195,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩⟩,⟨⟨Z345,Z2019,Z3799,Z345⟩,⟨(R u51 (R u27 Z935 27) 51),Z2356,Z4075,(R u51 (R u27 Z935 27) 51)⟩,⟨Z1213,Z2782,Z1213,Z1213⟩,⟨Z1620,(R u63 Z3272 63),Z1620,Z1620⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z2056,Z3833,(R (R Z506 u66 66) u76 76)⟩,⟨Z1027,Z2377,Z1027,Z1027⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z2883 u55 55),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z1746,Z3488,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1892,Z3617,(R u1 Z101 1)⟩,⟨Z694,(R u43 Z2172 43),Z3885,Z694⟩,⟨(R u82 Z1103 82),(R u57 (R u51 Z2499 51) 57),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u27 (R u12 Z1397 12) 27),(R u124 Z3004 124),(R u27 (R u12 Z1397 12) 27),(R u27 (R u12 Z1397 12) 27)⟩⟩,⟨⟨Z261,Z1958,Z3735,Z261⟩,⟨Z819,Z2320,(R (R Z3971 u15 15) u79 79),Z819⟩,⟨Z1182,(R (R Z2722 u55 55) u61 61),Z1182,Z1182⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z3200 u61 61),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨Z379,Z2039,Z3805,Z379⟩,⟨(R u18 Z974 18),Z2361,Z4110,(R u18 Z974 18)⟩,⟨Z1218,Z2793,Z1218,Z1218⟩,⟨(R Z1631 u31 31),Z3318,(R Z1631 u31 31),(R Z1631 u31 31)⟩⟩,⟨⟨(R u12 Z581 12),(R u57 Z2074 57),Z3840,(R u12 Z581 12)⟩,⟨(R Z1048 u17 17),(R u63 Z2390 63),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1288,Z2904,Z1288,Z1288⟩,⟨(R (R (R Z1793 u97 97) u107 107) u115 115),Z3496,(R (R (R Z1793 u97 97) u107 107) u115 115),(R (R (R Z1793 u97 97) u107 107) u115 115)⟩⟩⟩,⟨⟨⟨Z139,(R Z1900 u97 97),Z3637,Z139⟩,⟨(R Z722 u94 94),(R (R u43 (R Z2196 u11 11) 43) u59 59),Z3909,(R Z722 u94 94)⟩,⟨Z1129,(R (R (R u51 Z2619 51) u55 55) u59 59),Z1129,Z1129⟩,⟨(R u124 Z1433 124),(R u124 (R u123 Z3101 123) 124),(R u124 Z1433 124),(R u124 Z1433 124)⟩⟩,⟨⟨Z307,(R Z1983 u55 55),Z3756,Z307⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2327 u125 125),(R (R Z3980 u15 15) u79 79),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1191,(R (R (R Z2747 u113 113) u119 119) u125 125),Z1191,Z1191⟩,⟨Z1506,(R (R (R Z3225 u94 94) u125 125) u128 128),Z1506,Z1506⟩⟩,⟨⟨Z399,Z2045,Z3813,Z399⟩,⟨(R u82 Z997 82),Z2365,Z4129,(R u82 Z997 82)⟩,⟨Z1226,(R Z2802 u114 114),Z1226,Z1226⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z3335,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩⟩,⟨⟨Z626,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3854,Z626⟩,⟨Z1063,Z2435,Z1063,Z1063⟩,⟨(R u82 Z1316 82),(R (R Z2910 u119 119) u128 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1826 98),Z3540,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u34 Z1911 34),Z3686,(R u1 Z213 1)⟩,⟨Z792,(R u124 Z2261 124),(R (R Z3940 u15 15) u79 79),Z792⟩,⟨(R (R Z1154 u31 31) u55 55),(R u51 Z2654 51),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1470 u31 31) u61 61),(R u124 Z3111 124),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z329,(R (R Z2008 u111 111) u119 119),Z3764,Z329⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2333,Z4067,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1200,Z2753,Z1200,Z1200⟩,⟨Z1516,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z1516,Z1516⟩⟩,⟨⟨(R u65 Z449 65),Z2052,Z3829,(R u65 Z449 65)⟩,⟨(R u82 Z1008 82),Z2370,Z4140,(R u82 Z1008 82)⟩,⟨Z1235,Z2872,Z1235,Z1235⟩,⟨(R u98 Z1735 98),Z3399,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z654,(R u34 Z2132 34),Z3874,Z654⟩,⟨(R Z1070 u81 81),Z2460,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z1337 u94 94),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u98 Z1837 98),Z3574,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1872,Z3596,(R u65 Z28 65)⟩,⟨Z671,(R u98 Z2160 98),Z3882,Z671⟩,⟨(R u18 Z1081 18),(R (R Z2484 u111 111) u128 128),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59),(R u57 Z2972 57),(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59),(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1942 98),Z3722,(R u65 Z238 65)⟩,⟨Z797,(R Z2300 u61 61),(R (R Z3965 u15 15) u79 79),Z797⟩,⟨(R (R Z1179 u95 95) u119 119),Z2700,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z3197,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R Z347 u79 79),Z2020,Z3800,(R Z347 u79 79)⟩,⟨Z949,Z2357,Z4078,Z949⟩,⟨Z1215,Z2783,Z1215,Z1215⟩,⟨Z1623,(R u63 Z3273 63),Z1623,Z1623⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z2057,Z3835,(R (R Z507 u66 66) u76 76)⟩,⟨Z1038,Z2380,Z1038,Z1038⟩,⟨Z1267,Z2897,Z1267,Z1267⟩,⟨(R u51 (R u43 Z1763 43) 51),Z3491,(R u51 (R u43 Z1763 43) 51),(R u51 (R u43 Z1763 43) 51)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1893,Z3619,(R u65 Z126 65)⟩,⟨Z695,(R (R u43 Z2191 43) u59 59),Z3886,Z695⟩,⟨(R u82 Z1109 82),(R u51 Z2598 51),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u27 Z1399 27),(R u124 Z3007 124),(R u27 Z1399 27),(R u27 Z1399 27)⟩⟩,⟨⟨(R Z295 u66 66),Z1971,Z3737,(R Z295 u66 66)⟩,⟨Z823,(R (R Z2323 u111 111) u125 125),(R (R Z3972 u15 15) u79 79),Z823⟩,⟨Z1184,(R (R Z2724 u55 55) u61 61),Z1184,Z1184⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z3201 u61 61),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z381,Z2040,Z3806,Z381⟩,⟨(R u18 Z981 18),Z2362,Z4113,(R u18 Z981 18)⟩,⟨Z1223,Z2794,Z1223,Z1223⟩,⟨Z1649,Z3325,Z1649,Z1649⟩⟩,⟨⟨(R u12 Z585 12),(R u57 (R u43 Z2076 43) 57),Z3841,(R u12 Z585 12)⟩,⟨Z1051,(R u63 (R u43 Z2394 43) 63),Z1051,Z1051⟩,⟨(R u18 Z1297 18),(R (R Z2906 u119 119) u128 128),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R (R Z1796 u97 97) u107 107) u115 115),Z3517,(R (R (R Z1796 u97 97) u107 107) u115 115),(R (R (R Z1796 u97 97) u107 107) u115 115)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z1901 u97 97),Z3639,(R u12 Z146 12)⟩,⟨Z777,Z2223,Z3913,Z777⟩,⟨Z1132,(R (R (R u51 Z2620 51) u55 55) u59 59),Z1132,Z1132⟩,⟨(R u124 Z1438 124),(R u124 (R u123 Z3105 123) 124),(R u124 Z1438 124),(R u124 Z1438 124)⟩⟩,⟨⟨Z310,Z1988,Z3758,Z310⟩,⟨(R u82 Z906 82),(R (R Z2328 u111 111) u125 125),Z4050,(R u82 Z906 82)⟩,⟨Z1192,(R (R (R Z2748 u113 113) u119 119) u125 125),Z1192,Z1192⟩,⟨Z1508,(R (R (R Z3226 u94 94) u125 125) u128 128),Z1508,Z1508⟩⟩,⟨⟨(R Z429 u11 11),Z2046,Z3817,(R Z429 u11 11)⟩,⟨(R u82 Z998 82),Z2367,Z4132,(R u82 Z998 82)⟩,⟨Z1227,(R Z2804 u114 114),Z1227,Z1227⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z3337,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩⟩,⟨⟨Z628,Z2117,Z3861,Z628⟩,⟨Z1064,Z2457,Z1064,Z1064⟩,⟨(R u82 Z1323 82),(R Z2911 u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1827 98),Z3542,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u34 Z1918 34),Z3716,(R u65 Z231 65)⟩,⟨Z793,(R u124 Z2266 124),Z3952,Z793⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2673 u50 50) u60 60),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R u124 Z3123 124) u128 128),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z332,(R (R Z2009 u111 111) u119 119),Z3784,Z332⟩,⟨Z917,Z2339,Z4069,Z917⟩,⟨Z1202,Z2755,Z1202,Z1202⟩,⟨Z1519,(R u63 Z3266 63),Z1519,Z1519⟩⟩,⟨⟨(R u65 Z450 65),Z2053,Z3830,(R u65 Z450 65)⟩,⟨(R u82 Z1009 82),Z2371,Z4161,(R u82 Z1009 82)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2880 u55 55),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u98 Z1736 98),Z3410,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z663,(R u98 Z2145 98),Z3875,Z663⟩,⟨(R Z1072 u81 81),Z2474,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u27 Z1343 27),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R u98 Z1839 98),Z3575,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
