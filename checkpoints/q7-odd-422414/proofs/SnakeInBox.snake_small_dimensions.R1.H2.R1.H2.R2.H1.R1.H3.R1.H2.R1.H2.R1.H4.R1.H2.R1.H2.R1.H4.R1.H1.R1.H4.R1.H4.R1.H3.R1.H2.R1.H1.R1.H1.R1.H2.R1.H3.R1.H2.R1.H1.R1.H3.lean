import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s1779136 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 127558852821158) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 18144022437905) (lf 68727262117948) (lf 18144022437905) (lf 18144022437905)) (node (lf 102266796662930) (lf 105565330604086) (lf 102266796662930) (lf 102266796662930)) (lf 1745101)) (node (node (lf 10403029131) (lf 129758144512170) (lf 10403029131) (lf 10403029131)) (node (lf 106113677861009) (lf 9664315408) (lf 106113677861009) (lf 106113677861009)) (node (lf 136902151184567) (lf 126456722931776) (lf 136902151184567) (lf 136902151184567)) (lf 62128917192783)) (node (node (lf 114909770817679) (lf 132506722107568) (lf 114909770817679) (lf 114909770817679)) (node (lf 1515697) (lf 10469621788) (lf 1515697) (lf 1515697)) (node (lf 1548349) (lf 16241279062) (lf 1548349) (lf 1548349)) (lf 48384350666774)) (node (node (lf 100065759912082) (lf 138554908754132) (lf 100065759912082) (lf 100065759912082)) (node (lf 96768768655502) (lf 16912449566) (lf 96768768655502) (lf 96768768655502)) (lf 385055) (lf 16980353229))) (node (node (node (lf 1204363) (lf 1908841) (lf 1204363) (lf 1204363)) (node (lf 53328528793617) (lf 139104597409980) (lf 53328528793617) (lf 53328528793617)) (node (lf 101717107957911) (lf 12214599734) (lf 101717107957911) (lf 101717107957911)) (lf 109964519030918)) (node (node (lf 11476885643) (lf 68727060930667) (lf 11476885643) (lf 11476885643)) (node (lf 11745419399) (lf 138548129792016) (lf 11745419399) (lf 11745419399)) (node (lf 12953526425) (lf 138551351017536) (lf 12953526425) (lf 12953526425)) (lf 132505178546321)) (node (node (lf 14161207443) (lf 134706483585203) (lf 14161207443) (lf 14161207443)) (node (lf 102816082649227) (lf 12214255646) (lf 102816082649227) (lf 102816082649227)) (node (lf 139100906021021) (lf 136355548954736) (lf 139100906021021) (lf 139100906021021)) (lf 66526426882073)) (node (node (lf 102814874558611) (lf 66528238960696) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953460911) (lf 105564793733166) (lf 12953460911) (lf 12953460911)) (lf 106115288670369) (lf 53332488618016))) (node (node (node (lf 11208302727) (lf 16712016103) (lf 11208302727) (lf 11208302727)) (node (lf 53330676293661) (lf 3350935) (lf 53330676293661) (lf 53330676293661)) (node (lf 101167352135830) (lf 136351656640566) (lf 101167352135830) (lf 101167352135830)) (lf 15772246155)) (node (node (lf 1171471) (lf 138554371817676) (lf 1171471) (lf 1171471)) (node (lf 15503515783) (lf 105563317338136) (lf 15503515783) (lf 15503515783)) (node (lf 1531963) (lf 15705071722) (lf 1531963) (lf 1531963)) (lf 14295916691)) (node (node (lf 47832447000599) (lf 1099011914909499570) (lf 47832447000599) (lf 47832447000599)) (node (lf 102266259726474) (lf 639006) (lf 102266259726474) (lf 102266259726474)) (lf 532535) (lf 119311240331416)) (node (node (lf 12550643867) (lf 136905574121688) (lf 12550643867) (lf 12550643867)) (node (lf 132504104607919) (lf 11677646894) (lf 132504104607919) (lf 132504104607919)) (lf 106115221553312) (lf 133606435250403))) (node (node (node (lf 11208417415) (lf 130307900334283) (lf 11208417415) (lf 11208417415)) (node (lf 53330676293649) (lf 9663922192) (lf 53330676293649) (lf 53330676293649)) (node (lf 66524279136281) (lf 13087801408) (lf 66524279136281) (lf 66524279136281)) (lf 15906611405)) (node (node (lf 783705509597364358) (lf 62129655578672) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1450151) (lf 10469228572) (lf 1450151) (lf 1450151)) (node (lf 103366643826858) (lf 16643981390) (lf 103366643826858) (lf 103366643826858)) (lf 14832836821)) (node (node (lf 100615582834835) (lf 136905641320661) (lf 100615582834835) (lf 100615582834835)) (node (lf 97318524510351) (lf 15704342558) (lf 97318524510351) (lf 97318524510351)) (lf 483375) (lf 1810525)) (node (node (lf 121508719763613) (lf 2072701) (lf 121508719763613) (lf 121508719763613)) (node (lf 102816619585683) (lf 133052584837166) (lf 102816619585683) (lf 102816619585683)) (lf 1859779) (lf 1892455)))) (node (node (node (node (lf 1138823) (lf 1044962122311188646) (lf 1138823) (lf 1138823)) (node (lf 35736342749209) (lf 68726725247036) (lf 35736342749209) (lf 35736342749209)) (node (lf 133053122240658) (lf 13087719478) (lf 133053122240658) (lf 133053122240658)) (lf 116561924391106)) (node (node (lf 10403045515) (lf 129758144315562) (lf 10403045515) (lf 10403045515)) (node (lf 88521156264080) (lf 9664462864) (lf 88521156264080) (lf 88521156264080)) (node (lf 12416639129) (lf 128655746220096) (lf 12416639129) (lf 12416639129)) (lf 53331750412305)) (node (node (lf 6493974569610265067656) (lf 1990771) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1908913) (lf 10469687324) (lf 1908913) (lf 1908913)) (node (lf 68723839311901) (lf 16643981398) (lf 68723839311901) (lf 68723839311901)) (lf 1777753)) (node (node (lf 100065759912070) (lf 138555110105300) (lf 100065759912070) (lf 100065759912070)) (node (lf 96218677297294) (lf 11677319203) (lf 96218677297294) (lf 96218677297294)) (lf 1581121) (lf 16980353181))) (node (node (node (lf 1597579) (lf 66528037642343) (lf 1597579) (lf 1597579)) (node (lf 53330676293663) (lf 139104597278908) (lf 53330676293663) (lf 53330676293663)) (node (lf 100617327796375) (lf 126456051843126) (lf 100617327796375) (lf 100617327796375)) (lf 14564270279)) (node (node (lf 13624500363) (lf 132507057873101) (lf 13624500363) (lf 13624500363)) (node (lf 15503581351) (lf 10200793112) (lf 15503581351) (lf 15503581351)) (node (lf 16711688377) (lf 1597526) (lf 16711688377) (lf 16711688377)) (lf 1728595)) (node (node (lf 12013756563) (lf 134156727894226) (lf 12013756563) (lf 12013756563)) (node (lf 129205167055019) (lf 12482723870) (lf 129205167055019) (lf 129205167055019)) (node (lf 138551150198940) (lf 138555109113976) (lf 138551150198940) (lf 138551150198940)) (lf 66526963769369)) (node (node (lf 10537361555) (lf 66528238829624) (lf 10537361555) (lf 10537361555)) (node (lf 11879702673) (lf 11677491246) (lf 11879702673) (lf 11879702673)) (lf 106115490054320) (lf 53332220182560))) (node (node (node (lf 10134610055) (lf 16712081641) (lf 10134610055) (lf 10134610055)) (node (lf 35736342700049) (lf 3342675) (lf 35736342700049) (lf 35736342700049)) (node (lf 101167352037526) (lf 138550679928886) (lf 101167352037526) (lf 101167352037526)) (lf 1053954476615417994)) (node (node (lf 43433863553039) (lf 138554573168844) (lf 43433863553039) (lf 43433863553039)) (node (lf 100617059360903) (lf 10201251864) (lf 100617059360903) (lf 100617059360903)) (node (lf 103916399648939) (lf 16241942642) (lf 103916399648939) (lf 103916399648939)) (lf 1089987672217763986)) (node (node (lf 47830836371475) (lf 133605831098546) (lf 47830836371475) (lf 47830836371475)) (node (lf 128654538793098) (lf 704542) (lf 128654538793098) (lf 128654538793098)) (lf 532527) (lf 1810587)) (node (node (lf 12550627475) (lf 136905574121656) (lf 12550627475) (lf 12550627475)) (node (lf 12953460881) (lf 11677728814) (lf 12953460881) (lf 12953460881)) (lf 1630403) (lf 128658297348290))) (node (node (node (lf 13355901063) (lf 130307900334251) (lf 13355901063) (lf 13355901063)) (node (lf 88521223381137) (lf 95667175669776) (lf 88521223381137) (lf 88521223381137)) (node (lf 66524816023577) (lf 12885540928) (lf 66524816023577) (lf 66524816023577)) (lf 15906480269)) (node (node (lf 79174434898054) (lf 62129655382064) (lf 79174434898054) (lf 79174434898054)) (node (lf 1515687) (lf 95667980976156) (lf 1515687) (lf 1515687)) (node (lf 103366643826842) (lf 16912449614) (lf 103366643826842) (lf 103366643826842)) (lf 16443449557)) (node (node (lf 100615582834823) (lf 139104664576213) (lf 100615582834823) (lf 100615582834823)) (node (lf 792729753094504590) (lf 16107044894) (lf 792729753094504590) (lf 792729753094504590)) (lf 483359) (lf 68725987057693)) (node (node (lf 1318945) (lf 68727329235005) (lf 1318945) (lf 1318945)) (node (lf 133603213631667) (lf 136351119769646) (lf 133603213631667) (lf 133603213631667)) (lf 1679555) (lf 57181517660230)))) (node (node (node (node (lf 1204359) (lf 127558852591782) (lf 1204359) (lf 1204359)) (node (lf 53328528793625) (lf 139104664527069) (lf 53328528793625) (lf 53328528793625)) (node (lf 133053390676114) (lf 12214452278) (lf 133053390676114) (lf 133053390676114)) (lf 1630279)) (node (node (lf 11476787339) (lf 129207784521898) (lf 11476787339) (lf 11476787339)) (node (lf 1368103) (lf 131951059927056) (lf 1368103) (lf 1368103)) (node (lf 16711622839) (lf 131954281152576) (lf 16711622839) (lf 16711622839)) (lf 62127843434513)) (node (node (lf 10403111059) (lf 63779392733234) (lf 10403111059) (lf 10403111059)) (node (lf 1908921) (lf 136349911810076) (lf 1908921) (lf 1908921)) (node (lf 106115557187741) (lf 16912449622) (lf 106115557187741) (lf 106115557187741)) (lf 66526963769431)) (node (node (lf 119307817394327) (lf 2039929) (lf 119307817394327) (lf 119307817394327)) (node (lf 1450033) (lf 100067235512366) (lf 1450033) (lf 1450033)) (lf 106115557171361) (lf 53332488683600))) (node (node (node (lf 1597587) (lf 16175145191) (lf 1597587) (lf 1597587)) (node (lf 53328528777241) (lf 139104060407996) (lf 53328528777241) (lf 53328528777241)) (node (lf 828762948696850582) (lf 128655075131446) (lf 828762948696850582) (lf 828762948696850582)) (lf 14564335817)) (node (node (lf 7453250302387237781643) (lf 139104127639757) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282290311) (lf 95667712540696) (lf 12282290311) (lf 12282290311)) (node (lf 136902151184537) (lf 1597536) (lf 136902151184537) (lf 136902151184537)) (lf 12470512450370236071954)) (node (node (lf 1237015) (lf 134156727894194) (lf 1237015) (lf 1237015)) (node (lf 129204361715851) (lf 12885426206) (lf 129204361715851) (lf 129204361715851)) (lf 138551351550108) (lf 136903762026649)) (node (node (lf 102814874558603) (lf 66527433523256) (lf 102814874558603) (lf 102814874558603)) (node (lf 16174686383) (lf 13087653934) (lf 16174686383) (lf 16174686383)) (lf 106115490054304) (lf 1859683))) (node (node (node (lf 11208351879) (lf 16712016073) (lf 11208351879) (lf 11208351879)) (node (lf 53328528744465) (lf 83572547584016) (lf 53328528744465) (lf 53328528744465)) (node (lf 100617260679318) (lf 105565599039546) (lf 100617260679318) (lf 100617260679318)) (lf 15906480331)) (node (node (lf 96216999387275) (lf 1974385) (lf 96216999387275) (lf 96216999387275)) (node (lf 127005875364007) (lf 10201333784) (lf 127005875364007) (lf 127005875364007)) (node (lf 103916399648923) (lf 704590) (lf 103916399648923) (lf 103916399648923)) (lf 1744981)) (node (node (lf 47830836371463) (lf 2007157) (lf 47830836371463) (lf 47830836371463)) (node (lf 128655344099466) (lf 786462) (lf 128655344099466) (lf 128655344099466)) (lf 532511) (lf 1663131)) (node (node (lf 12550627467) (lf 136905573990584) (lf 12550627467) (lf 12550627467)) (node (lf 16174817457) (lf 126455514972206) (lf 16174817457) (lf 16174817457)) (lf 1663171) (lf 133056343859394))) (node (node (node (lf 13356032135) (lf 130307900137643) (lf 13356032135) (lf 13356032135)) (node (lf 106113677893785) (lf 100065222246416) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953526455) (lf 12885606464) (lf 12953526455) (lf 12953526455)) (lf 43985767284750)) (node (node (lf 95667176464522) (lf 62129386946608) (lf 95667176464522) (lf 95667176464522)) (node (lf 1368201) (lf 100066027552796) (lf 1368201) (lf 1368201)) (node (lf 103366643761306) (lf 786518) (lf 103366643761306) (lf 103366643761306)) (lf 16443482325)) (node (node (lf 819738705199775878) (lf 139104933028053) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 96768768688294) (lf 16241279006) (lf 96768768688294) (lf 96768768688294)) (lf 450607) (lf 16980353237)) (node (node (lf 18144022470681) (lf 68726792364093) (lf 18144022470681) (lf 18144022470681)) (node (lf 133602945163411) (lf 138550143057966) (lf 133602945163411) (lf 133602945163411)) (lf 1745091) (lf 56631426072614)))) (node (node (node (node (lf 1597575) (lf 127008761233574) (lf 1597575) (lf 1597575)) (node (lf 35736342749201) (lf 139104664527037) (lf 35736342749201) (lf 35736342749201)) (node (lf 101717107957927) (lf 12214517814) (lf 101717107957927) (lf 101717107957927)) (lf 56630687948871)) (node (node (lf 13624270987) (lf 1941613) (lf 13624270987) (lf 13624270987)) (node (lf 12282355879) (lf 136349106503696) (lf 12282355879) (lf 12282355879)) (node (lf 136901614297241) (lf 136352327729216) (lf 136901614297241) (lf 136901614297241)) (lf 62128917192721)) (node (node (lf 12013723795) (lf 134706483716275) (lf 12013723795) (lf 12013723795)) (node (lf 1400875) (lf 11677319198) (lf 1400875) (lf 1400875)) (node (lf 139101174472891) (lf 16643981408) (lf 139101174472891) (lf 139101174472891)) (lf 53332287348761)) (node (node (lf 7969822190145161576584) (lf 66528238960728) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 62126769446929) (lf 102266258800686) (lf 62126769446929) (lf 62126769446929)) (lf 106115557105825) (lf 53332488683552))) (node (node (node (lf 106662426919046) (lf 136904835915977) (lf 106662426919046) (lf 106662426919046)) (node (lf 53328528777233) (lf 3326211) (lf 53328528777233) (lf 53328528777233)) (node (lf 101167352135846) (lf 131953610063926) (lf 101167352135846) (lf 101167352135846)) (lf 15638143177)) (node (node (lf 86321394720907) (lf 131957302051020) (lf 86321394720907) (lf 86321394720907)) (node (lf 15503646887) (lf 100065759117336) (lf 15503646887) (lf 15503646887)) (node (lf 16711622809) (lf 15436636262) (lf 16711622809) (lf 16711622809)) (lf 16309199059)) (node (node (lf 47830836387863) (lf 134156727763122) (lf 47830836387863) (lf 47830836387863)) (node (lf 129205167022219) (lf 1597470) (lf 129205167022219) (lf 129205167022219)) (lf 532539) (lf 136903761928345)) (node (node (lf 10537361547) (lf 136905641238745) (lf 10537361547) (lf 10537361547)) (node (lf 106114751783057) (lf 11677581358) (lf 106114751783057) (lf 106114751783057)) (lf 106115489988768) (lf 63229100089443))) (node (node (node (lf 13355835527) (lf 59380809351210) (lf 13355835527) (lf 13355835527)) (node (lf 53330676293657) (lf 85771570872336) (lf 53330676293657) (lf 53330676293657)) (node (lf 1515577) (lf 13087752250) (lf 1515577) (lf 1515577)) (lf 15906513101)) (node (node (lf 96216999387271) (lf 62129655578704) (lf 96216999387271) (lf 96216999387271)) (node (lf 127005875298439) (lf 136349643374616) (lf 127005875298439) (lf 127005875298439)) (node (lf 102816351084699) (lf 16107044942) (lf 102816351084699) (lf 102816351084699)) (lf 16443416787)) (node (node (lf 47832447049751) (lf 68727597867123) (lf 47832447049751) (lf 47832447049751)) (node (lf 1433647) (lf 15435874334) (lf 1433647) (lf 1433647)) (lf 483383) (lf 120960373571738)) (node (node (lf 121506840682651) (lf 136904768684216) (lf 121506840682651) (lf 121506840682651)) (node (lf 1466419) (lf 131953073193006) (lf 1466419) (lf 1466419)) (lf 1728707) (lf 133056612294850))) (node (node (node (lf 1138699) (lf 129758144512202) (lf 1138699) (lf 1138699)) (node (lf 106113677893777) (lf 105562780467216) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115288719513) (lf 12885688384) (lf 106115288719513) (lf 106115288719513)) (lf 1712209)) (node (node (lf 95667176464518) (lf 132506990739632) (lf 95667176464518) (lf 95667176464518)) (node (lf 1908903) (lf 105563585773596) (lf 1908903) (lf 1908903)) (node (lf 102816283967642) (lf 16107044950) (lf 102816283967642) (lf 102816283967642)) (lf 48384350765126)) (node (node (lf 83573018345606) (lf 136355885498580) (lf 83573018345606) (lf 83573018345606)) (node (lf 96768768688270) (lf 16643981342) (lf 96768768688270) (lf 96768768688270)) (lf 450591) (lf 14832803997)) (node (node (lf 53328528793629) (lf 68727262249020) (lf 53328528793629) (lf 53328528793629)) (node (lf 133603213598867) (lf 102266795671606) (lf 133603213598867) (lf 133603213598867)) (lf 1679561) (lf 127558852821190)))))
set_option maxRecDepth 65536 in
private def p1779136 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99a1a6c0250071 0x5e410f434f8416 0x32c071435182ea 0x16c059811286a7) (w 0xd5e07d813886ab 0xd6616380cb0595 0xd6e0d3809503d5 0xc06180815f0599)) (q (w 0x21e04580870545 0x3a1aec1c503d5 0x9c111435f81fe 0x2d4100436181be) (w 0xd96195800e86c7 0x3a1b3c1570595 0x3a035c06b00de 0xcb4007406f8632))) (q (q (w 0xc5e18b800e865b 0x53e0a7815b0599 0x60a1b4c303001d 0x71418841e183c2) (w 0xb921b5c309060e 0x544164436d81d2 0xdbe05f827682a3 0x4e21b8c1470275)) (q (w 0xcb21b9c13b0052 0x88a1bac2f30192 0x3c40b543778196 0x2ac106820486f3) (w 0xb1c0ad82e686f7 0x5840ac82ca86fb 0x674168415986fa 0xdfe05a820486fb)))) (q (q (q (w 0xb1a1c0c0b501c5 0xba20a9c2cd02a6 0x54e0a9815502c2 0xba60b98179040d) (w 0xb621c1c2ed001d 0x9021c2c2dd03de 0x3e40884387817e 0x63c120438980b2)) (q (w 0x71417d418d831a 0x724135418f85e2 0xe3603880a28717 0x90411f81970461) (w 0xe3e10582368463 0xb7a1c8c0f90275 0x2940fe439384ae 0x7f61c982e0814b))) (q (q (w 0xa0a1c9c1a70475 0x46413542838452 0x7760ee81e08233 0x5aa0d9c1b70365) (w 0x95413541e1823a 0x9c40628274872b 0xe5e061827684e3 0x4fa1ccc229046d)) (q (w 0x69411d439b81f6 0xe7e0c58188873b 0x79a1d0c1a703d5 0x7640f343a3838e) (w 0x926124825e874b 0x5b21d3c0f5047d 0x68c0f543a9813a 0x9b60e5826c8757))))) (q (q (q (q (w 0x71c0e043ad8416 0x68411b43af809e 0x7c40c882248763 0x94c06781008767) (w 0xece00481f10766 0xab21dac1410279 0x61c0e081cd00a2 0x96413881c305e2)) (q (w 0x7021dbc2f505ca 0x61c0c7805780ae 0xedc17882f3058e 0xb941d982f505de) (w 0xec610583b08767 0xe6a1dbc057058d 0x834100439b819e 0x96c11980af0773))) (q (q (w 0xeee0c081f10496 0x5c21dec1cb03cd 0x6e40eb43bf81e6 0xe940eb41b984e2) (w 0xaea1d2c2f3031e 0x75c16381df00fe 0xb1a0efc3a505e6 0xbcc15683a5875e)) (q (w 0x61c12c8271039a 0x6fa1e0c3bb05ea 0xa3c1488293035a 0xbac02a80530002) (w 0x7c16381c105c6 0x63c17882ef030e 0xbd40da824305e6 0xbc417783c10776)))) (q (q (q (w 0x61c0e040018766 0x93c02581b8803f 0xbb4000800f04b2 0x1560ed81e680a7) (w 0x1ac15d82c700fe 0xbf417982ed031e 0x77c025824f04b6 0x14c1768001001e)) (q (w 0x3f40ab82e480a7 0x94c1af82e7001e 0x402982ed0432 0x7fc05f82068003) (w 0x61c1d282f280a7 0x73415682f105de 0x1ae17a825904e2 0x3f605681230225))) (q (q (w 0x3f20d6c1450751 0xebc15680fd80b6 0xbc40c382e5058e 0x61c0c783b705de) (w 0x1ac17982ef05e2 0xb92035c2f50002 0x2c41dc41b582be 0x7c4125825b0466)) (q (w 0x6000806b0302 0x7a2035c20b03f5 0x33c1af40b1833e 0x40400480d08373) (w 0x73609481708203 0x34208cc1c90231 0x82411b40d1826e 0x13e02781c083bf)))))) (q (q (q (q (q (w 0x29609280a5021d 0x94c112802901a1 0xb9407d815881a3 0x91c13881c300ae) (w 0x9da0fdc2f1058e 0x71c156812f03be 0xb9402b81c3025f 0xec417d81fb014a)) (q (w 0x61c0d080d103da 0xbc417982ef058e 0x6640ca822703ae 0x60c11582f505ee) (w 0x40202bc2ed0002 0x80400e80af0372 0x894131821103fe 0x15c0f8824b04a6))) (q (q (w 0x40c18195045a 0x4bc0c7400185da 0x6840c381bf0386 0x40d5822705de) (w 0x7617882f705ea 0x15e0a9814702b1 0xbca052c1af0305 0x304089401d803a)) (q (w 0x29611580a481a3 0x7600082ed003a 0x9da080c1a103c9 0x7c410882010176) (w 0x6140ef81fe825f 0x7c40d58227037e 0x6be0d08001003a 0xbbc0d781c3025d)))) (q (q (q (w 0xbdc00e82f105e6 0xbc40c781be825f 0x14c0c280010356 0xbcc00e81f1025e) (w 0x600082ed014a 0xbba00ec15f058d 0x69c14d40538202 0x406131824a814b)) (q (w 0xb1a097c1c904cd 0x51409d41ab836a 0xb940908152835f 0x64087401d803a) (w 0x48413a41b58222 0x6fe0bc81f48373 0x64a0c4c1730311 0x5dc0d9419382ea))) (q (q (w 0x5ce0b9839e8367 0x9220f2c17903e5 0x5e400741f1836e 0x7d6167800e83e7) (w 0x3a0fdc32f001d 0xcc400741ff8666 0x9340db8252840f 0x86608f82ac836f)) (q (w 0x9fa11bc015001d 0x95c17e42438452 0x92612a8274848f 0x91212cc09103cd) (w 0x6440eb41ed83da 0x51c09e425b80ea 0xa3e036813c84cf 0x43a10fc233043d))))) (q (q (q (q (w 0x76c0f4429181f6 0xb8e0d081e88527 0x9d2175c12102d5 0x4b40b842f58386) (w 0x4b60968276865f 0x4e409e804b0205 0x45607c81148663 0x844199c12504ed)) (q (w 0x8ae1158182873f 0x7a21d2c25504e5 0xa021d4c1a7011e 0x3fc09f43af84ae) (w 0x6060c0822e81ff 0x5aa1d8c3a10535 0x3d40958273050e 0xa4a1d3c213074e))) (q (q (w 0x5140ac43b3834e 0xee602a82ba876f 0x9821ddc07b076e 0xf0e13983c18376) (w 0xec21e2c1db0501 0xee41d8c07b013e 0xbdc0b683b980f6 0x23c1d043c78386)) (q (w 0xbcc0e180f30536 0xbbe0d082ee8793 0xf261db83c90575 0xf1c1e483bb02e1) (w 0xeee0e182f305ee 0xb9c0ab811d05c9 0x3040b74157828a 0xaec0ed805285cf)))) (q (q (q (w 0xee4173405382ae 0xbf417b83bb00a6 0xb92029c1c305e6 0x55e0af80850432) (w 0x8660ed83b70575 0x1fc14d81a703d1 0x5640a282bb01e6 0x5b410c8171058e)) (q (w 0x1ec0f3407f85ee 0x1ec17781e88537 0x926124828085cb 0xbcc03f82e505ed) (w 0x72c1dc428185fa 0x5ac061827705f6 0xaec04e83b7055a 0xbdc03f828103b6))) (q (q (w 0x14e02982f305fa 0x1fe163815703cd 0x1fe03f821905cd 0x7603f801d031d) (w 0x7203fc11f0355 0xbf417980530536 0x76c1d882ba82af 0x14c00e82f702ae)) (q (w 0xbea00ec2fd05e6 0xab400e81cb0256 0x76179805300fe 0x14e00c8049001d) (w 0x7aa03fc1c703d5 0x72c18841578396 0x866038813c831f 0x732140c03701c1))))))) (q (q (q (q (q (q (w 0x2ac06e41cd81e6 0x4f402581388157 0xa6e023800e8097 0xb9613b82090471) (w 0x912115c18d0455 0x65411242e783de 0x69411e41958442 0x5840ae82c8847b)) (q (w 0xb34044829e82bb 0x8cc11042ef863e 0x57c1844195832a 0xd9e1b382c88763) (w 0x54011804b03e9 0xee609e80df01ba 0x37c06e8023046d 0x57c0ad82fe846f))) (q (q (w 0x6aa1b3c36705ff 0x12c11b415d82ba 0x5540a841ab827a 0x6f412f41518602) (w 0xb84180c28d0512 0xb740fe82688777 0x98a134c2df01f6 0x5420dbc24d036e)) (q (w 0x93609481238246 0x76c131c1a303d1 0xc840c3831c878f 0x30405d80dc8643) (w 0x68c0d383368793 0xf360d2819c8797 0xef2081c1030275 0xcc0ce43cf83b6)))) (q (q (q (w 0x8ba019c187034a 0xdb40b841998332 0x5420cec2af049a 0xaac074824d02e2) (w 0x6721b6c15102ba 0x35c0a8836d02be 0x57c0fa419d82ba 0x32c112436986d2)) (q (w 0xec61d882d486db 0xc3e187815f05b5 0xef21e8c16f02a1 0xc4c0ed819d00fa) (w 0x5140af82bd028e 0x5c203ec15107a2 0x1f418443bd8256 0x5441de815f0622))) (q (q (w 0xa240cc828a80fb 0x37406582308333 0x574074807c8513 0x3a40ae407d82a2) (w 0x2a414043d182a2 0xa0616780c9001e 0x37c01b8035001d 0x2aa140c2cf0502)) (q (w 0xa0c16b82d906b2 0xb5406b81db075a 0xb8408b81410262 0x314144830f05be) (w 0x51c15c83bd0176 0xf440b78171028a 0x5740ce815100fa 0x840a6813c833b))))) (q (q (q (q (w 0x36c05e8043005e 0x36a010c0eb006a 0xbe07580a9006e 0x3ac0fa81710041) (w 0x640704021805e 0x43c14d802f8026 0x2fc13940438226 0x9840dd836e817b)) (q (w 0x3b40a94359817a 0x8621dec163075b 0x51c0b543d18292 0xf560e282d287a7) (w 0x9121ebc12b07a5 0x94416e43d9870a 0x71413b82de84a3 0x72415743db8386))) (q (q (w 0x4c41b343dd8622 0xf86090827687bf 0xf8e0e281c90569 0xf8c15b81c7068d) (w 0xcf40e582b2856f 0xd1e08e81708567 0xacc1a143e381d2 0x79412942b3856e)) (q (w 0x9601280dc84a7 0x44c08780470209 0xade1ea82de820b 0x27414c83b30571) (w 0xb4a1d9c07b0142 0x47c0b880c307b6 0x336066836087ab 0x8aa012c02501c1)))) (q (q (q (w 0x9dc11882730376 0x30c05f80e08457 0xf6e109823086c3 0xace0e182770565) (w 0x21c14c809905a9 0x2660bc81f6810f 0xbfa029c17700a5 0x21c177407d80fa)) (q (w 0x73605081cc810f 0xf601e8003007d 0xfe030800500c5 0xaa2030c36b03d5) (w 0xb02031c33b0346 0x10a0fbc2970346 0x53a14bc1f5001a 0x44a154c3df023a))) (q (q (w 0x9414b82c18026 0xf7c0ac82a901c2 0xf7c053813102b6 0xb520adc13102b2) (w 0xeac14f4297878a 0x4c609881588553 0x43c009804703e9 0xb52177c0e10226)) (q (w 0xdfc16b42ff8342 0x4c219dc185030e 0x4c60a7815b01d2 0x4320a7c1910445) (w 0xde405380dd0266 0x4c416580f1023a 0x2841e782aa821b 0x1ec00283b10076)))))) (q (q (q (q (q (w 0x51415c82e1021a 0x84c16f802501c2 0xb2c1bc83d30512 0xec20adc0f10262) (w 0xa0414c82d1078e 0x43403d815b0513 0x51415c83d305c2 0x3c409882cb06f2)) (q (w 0x67c14983b082b7 0xae40ad80bf0482 0xde41e9814505c2 0x1ec09882cb01e2) (w 0x32c1dc415b821a 0xb7c104826c8773 0xaac08b812b0462 0xb2c0b283b9049a))) (q (q (w 0x9b61d880f10262 0x28c03b83950515 0x4c416581170502 0xaac1d882df0396) (w 0x78c14543b9849a 0xa04051826b04aa 0x1409582df0396 0x59412682ab022e)) (q (w 0xb2c13683b101e2 0x10401d426b8262 0x31405d824101c2 0x28a1e3c13d0192) (w 0x3841dc804100d2 0xb2c06280bb0482 0x4ac1e3824d0262 0xb2c136816501e2)))) (q (q (q (w 0x434135c26b0262 0xd1c0ce410d82b6 0x474135415b81e2 0x9ae09882cb02b6) (w 0xf4c170807b0511 0x9ac1bc81450572 0x3c409882cb02b6 0x9540fe825084db)) (q (w 0xf6c10681e5078a 0x4fc06583b10462 0x9b402280470092 0xb840a0815b021a) (w 0x51415c80f107a6 0x4c4165826b06f2 0x374099810e8093 0xde4024810d814e))) (q (q (w 0x3c409882cb04d6 0x56e053810e8093 0x11c07881e102ca 0x9460b2813a841b) (w 0x4fc06583db00c1 0x67c01f824d07a6 0x1ec023804501e2 0x57c106830906ce)) (q (w 0xdac02a403f8092 0x9341e983130426 0x152030c30901e2 0xf4c1898213031e) (w 0xabc128818f81e2 0xc2401f824100c2 0x3c4024815f057a 0xd9c03d8047008a))))) (q (q (q (q (w 0x8341b381af041a 0x1f201fc047008a 0x1860788171023a 0xc5c03ec0a70049) (w 0xfc078802f0262 0xde4086804900c2 0xc4a086c0f1023a 0xc2415e81a30526)) (q (w 0x27418283d3053a 0x1740d7c24d0142 0xbc01f810d06ce 0x18403d815f01e2) (w 0x6bc1b3402f8092 0x1240af806100f6 0x514051403f81e2 0x1241b3803f00c2))) (q (q (w 0x67c0ab830880bb 0x4ac06283110482 0x38401b805d06f2 0x18403d80f10152) (w 0x1240af803f055e 0x6a40ee828a80bb 0xde2086c2410462 0x3c40a28069078e)) (q (w 0x3241b4804900c2 0x63a034c05d06ce 0x18403d8309018a 0xaf401f82af06ce) (w 0x75a0abc04902be 0xa140c180730362 0x34051810d0352 0x8c411f8241032e)))) (q (q (q (w 0x65c0a3819306ce 0x55c11f82410462 0xda401f806101e2 0x12402e83670192) (w 0x8c09e406980d2 0x12c1b4410d86ce 0x1741b38145021a 0x8c2086c0f101be)) (q (w 0xd9c0118267017e 0x3c403480df01ba 0x1040ab8240831f 0x37c086818f0076) (w 0x12403080f100d2 0x1041c3405d80ba 0x37c06e804900c2 0x3c41b3805d0196))) (q (q (w 0x174065810d0146 0xfc024806106ce 0xfc08980a7007f 0xbe01f811d005e) (w 0x84c01fc3c307c1 0x3ec07a83d70093 0xbc0ac815d0242 0x1940c681d080bb)) (q (w 0x5c41f082730376 0x44410980f50242 0xbc0ae812100ba 0x186022813a80bb) (w 0xb52034c0f503c1 0xaac16f82b9079e 0x6a4000816105c2 0x572000c07b0146)))))))) (q (q (q (q (q (q (q (w 0x3c607a802f068e 0xa440db80af03c9 0x58417e410d81f6 0x71416a415785c2) (w 0xb740fe8296831b 0x50402e81610572 0xf4c0ab816b076e 0x63e017815901ea)) (q (w 0xbe412b83c505e5 0x1740c782fb0576 0x55c0b583b70282 0xbc07a815907a6) (w 0xe2403a800e82af 0x90410d8001027e 0x2b405f8179047e 0x3ec148810d036e))) (q (q (w 0xf4c02e815d02ae 0x3d40b583b702b2 0x572000c02f01e2 0x6000802f023a) (w 0x37200fc1c9003d 0x5ac099802f814e 0x57c15e405d81d2 0xe4c14c41578572)) (q (w 0xec404f8001061e 0x63e1b3819d02a2 0xabc1ad81c7060d 0x27c000830f053a) (w 0x5440ab83b1013a 0x7a20c9c367033a 0x57c14c81a700f6 0x55c1d8809f0326)))) (q (q (q (w 0x41878367033a 0x4ac16f419782a2 0x3940b582d30232 0x65c13d827d031e) (w 0x2740c9815f0556 0xd9c0ce815102ae 0x76c1d841198282 0x5aa08cc1190327)) (q (w 0x67e095819781d2 0x6a6182815f05a1 0xb7c1698051003d 0x6aa00fc2ab0592) (w 0x1ec17140518196 0x41878367033a 0x4661d8811902a2 0x6be16c815f0619))) (q (q (w 0x3fa08cc1190351 0x2a40df836900e6 0x59c06e80cd0156 0x32c1108151033a) (w 0x4f2039c15d06ce 0x32c1bb807303aa 0x5741138229035e 0x544000830f06ce)) (q (w 0x5d40bd821e80e7 0x6841d840a982f2 0x3360a88001061e 0x72c0e182e50621) (w 0x57c14e82af0742 0x1ec04e818f0762 0x3940398001061e 0x6740ae816901de))))) (q (q (q (q (w 0x862077c15106ce 0x3fe0a88367028a 0x5440008283061d 0xb8a0bdc1af0232) (w 0x55c1d8818f83b6 0x67403d81a901fe 0x544000830f06ce 0x3fc065817a81ff)) (q (w 0xc420bdc15d06ce 0x7ac0e181cb04e2 0xabc0d3827f04aa 0x55c04f809d053a) (w 0x67403d817b03b6 0x4640a88001061e 0x1ce1d8836700e6 0xd9c0ce83b30761))) (q (q (w 0x57c0a88001061e 0x4ac0b5417b80e6 0xec41d081cb05be 0x51404f80ef0532) (w 0x4187819d00f6 0x1cc0af836702a2 0x55c0c98282813f 0x544000830f013e)) (q (w 0x3fc06581af0232 0xaaa04fc15d06ce 0x1cc0af809f02f6 0x3cc19782b680e7) (w 0x2441df82cc813f 0xecc04f40ef80f6 0xb340a18282813f 0xa6407781e7013e)))) (q (q (q (w 0x6fa04fc24d0752 0x9e407d8195015e 0x4c416580cf00e6 0x19a077c23505b2) (w 0x2cc00881530766 0x70c08580ef03ea 0x1cc155824d0712 0x96a008c1310596)) (q (w 0x9d413081b3037a 0x71416f81310596 0x44c02d81f505a6 0x70c13c80fb0022) (w 0xb2c12680730712 0xaac04f82d90262 0x1d409f401185aa 0x44402d81f5019e))) (q (q (w 0x93403983890022 0xb54155809f05b2 0xa62008c1310596 0xb3403d808f077e) (w 0x440f380678122 0x46155824d05aa 0x23e00082590599 0xb4c0e2824905bd)) (q (w 0x23c048c1c3049a 0x4166814305aa 0xe241aa81f4811f 0x4404782da813f) (w 0xb8c16840118556 0x3be12182d8811f 0x32403683b50121 0xaac16a81310596)))))) (q (q (q (q (q (w 0xf52036c0110572 0x1cc0368153013a 0x4415c82ab05aa 0x4c40d682ca80db) (w 0x21c1d04091849a 0x21e16d82d50532 0x8606480090041 0x21c07fc0ed005d)) (q (w 0x4c416581530192 0x26c010408780e6 0x1b40488153010e 0x93409882cb04f2) (w 0x8600882b90556 0x4c4165809f00e5 0x8601082ab049a 0xae401081ad02a5))) (q (q (w 0xb2c155824d0022 0xe8c16940118262 0x5b408e80728043 0x1ec04682b9028a) (w 0x840a981310596 0xeb2008c2d50022 0x8f414c40218002 0xb6c072839c80db)) (q (w 0xb44113815301da 0x8a41c28216810f 0xb42048c2e105b2 0xb4c0e481c10676) (w 0x9341558115009a 0x54c09882cb02a2 0xb5208cc0c505be 0xa6404982d10756)))) (q (q (q (w 0xb7c08c81c90502 0xaac0a882cd024a 0x54c09882cb049a 0x54c0a880a705a6) (w 0x1aa049c11d0182 0x7c0d4406b830e 0x6a200fc093049a 0x614018837d019a)) (q (w 0x7c16b820501c2 0x67409580c502d2 0xb2c049815102ba 0x97a00fc0bb0262) (w 0x24e0cc83010302 0x1cc17080e907a5 0x4c4165815102ba 0x2c0fa40cd803e))) (q (q (w 0x74c09e400b800e 0x28a08cc1310596 0x8b41ec414381e6 0x5a607b82dd02af) (w 0x9dc0b482150305 0x4e40668357003e 0x97412a804b0016 0xb2c08c828d0516)) (q (w 0x8ba0b4c2d70262 0x6ac1de81d5044a 0x2c09e82cd02a6 0x5ee09882cb0096) (w 0x5ec0b6814305d5 0xa34066817f039e 0x60a0a1c01f0232 0x3dc16e814302ae))))) (q (q (q (q (w 0x954025800b0272 0x464146828b04ba 0x3341ab81bf05ae 0x50e0b481310596) (w 0x50a00ac0150581 0x50e09882cb07a2 0x1ec07983a10531 0x40b682eb05b6)) (q (w 0x62c16a837f02a6 0x60c10782770386 0x6220abc0cd003e 0x2bc08982030036) (w 0x5fc11680990422 0xa3412e814302ae 0x12c00581190516 0xb2c066801f06ae))) (q (q (w 0x5cc102404b8262 0xe04108839f0026 0x12c02b80a70226 0x37208cc01f019a) (w 0x15c05381438186 0xf620abc0cd0096 0x4c4165802706ee 0xd4c1ec416985ba)) (q (w 0xa4416e81f502d2 0x43c07b8113008e 0x4c41658057014e 0xa1c12a811905ae) (w 0x33400f815704e6 0x5407141198096 0x29c08c801f019a 0x12e066804b00ae)))) (q (q (q (w 0x4c416582910785 0x46602580cd003e 0x76c15c8145051d 0x4c416582d50022) (w 0x12c170815782a6 0x3ec130416983ea 0x464053816882e7 0x5cc0da4119819a)) (q (w 0xb2c08c82730376 0x12c066801f0262 0xb540ed80108233 0x30c0b581450572) (w 0x4c4165801f02a6 0x4406180da8023 0x33400f8015017a 0x464137804b05c2))) (q (q (w 0x5a607680dc8023 0xb840ab81430231 0x4600881f50096 0x4600880bf0231) (w 0x7c008839701b9 0x3ba08cc0cd014e 0xbac0df8141032a 0xe7c05f80c30522)) (q (w 0xb8400f81310596 0x95400082db0096 0x4640a983e10372 0x7d2008c011019a) (w 0x7c1ac404b80ea 0x50e022813e8233 0x4407c81578222 0x33400f81310596))))))) (q (q (q (q (q (q (w 0x3e400f81568023 0x55e09882cb019a 0x12a0bdc2270471 0x33408781110032) (w 0xb2c09f8157003e 0xd414c417f8262 0x39e07280e701b6 0x1b20c0c03500d9)) (q (w 0xb440c080db01d6 0xb3406680a701ce 0x82c09882cb04ce 0x1b600882df05ae) (w 0xb4c168838500d5 0x1b40fa801506a6 0x55c00882df05ae 0x29c00f81310596))) (q (q (w 0x6141e6406b819a 0x3ac168837f0532 0xe0405580310186 0x5a416d80cd00d6) (w 0x4d406680fb014e 0xc609882cb02fe 0x1ae0a680e901b9 0x89c114822305b1)) (q (w 0xd414c81a50476 0x9e16880e7004e 0xb34013801503e9 0xb8400f806b028a) (w 0x3340b482db0062 0x9e0ab81310596 0xd4c16b82e705b1 0x7f407b80270702)))) (q (q (q (w 0x5fc07d82dd0062 0x4409882cb019a 0x652013c0cd014e 0x7f40a9800103da) (w 0xb6c077801105ba 0x15c00082e103fa 0x3ec16e802702a6 0x4c4165817f01ee)) (q (w 0x9e0a08011019a 0x504000824305b5 0x3b40d5403184ae 0x9c00581310596) (w 0x15e0ab800102a6 0x4416f820b05b6 0xd5c1ec82dc80d7 0x4c416580cd004e))) (q (q (w 0xc02036c17f01ee 0x7c1e980e502f6 0x33401383570022 0x15c16d81310596) (w 0x5aa035c2cd00d6 0x1ac0ca40ab803e 0xd5c0fc81bf00da 0x4c416580cd004e)) (q (w 0x21c14c405780ae 0x2c110823701d6 0x4c4165813d02ae 0x58c1ec8153004e) (w 0x6fc0bf80f700ae 0x9c1ab82dd03f2 0x2e09882cb019a 0x80c1558209025d))))) (q (q (q (q (w 0x44c00d805b05a6 0x4416f801f016e 0x2e066800b05ae 0x15e11382290775) (w 0x55c09e800b0095 0x7b401381310596 0xd5c16e813901ee 0x4c416580cd004e)) (q (w 0x9540e9828a8017 0xb7400581fd027a 0x44066802706ae 0x7d2005c1310596) (w 0x43c0888019008a 0x4c41658029026e 0x4600580cd003e 0x7d200cc01506c1))) (q (q (w 0x33400f80190722 0x4c416581530192 0x33200cc0110016 0x4409882cb0722) (w 0x1161d28244804f 0x24c134404b803e 0x12c16f820b0236 0x38407b802105b6)) (q (w 0x7d40598015021e 0xd8c16b8385004e 0x7c04f82ab0032 0xb7406482cd019a) (w 0xb2c0a980cb0132 0x56a00cc00b0262 0x6409980cd003e 0x2c09882cb02a6)))) (q (q (q (w 0x2d402982528033 0x6407d82910222 0xb2c0a980c90196 0x2c066801f0262) (w 0xae414b82e08033 0x5040a2814704aa 0x444029813b049e 0x4c416582910022)) (q (w 0x8600c80cd003e 0x4c416581470231 0xb2c008813b0032 0x4ea013c0210262) (w 0x4609882cb0022 0xb5c169818d069d 0x440a381fd015e 0x4c4165802705be))) (q (q (w 0x6400082db019a 0x7c087802105ba 0x3a41774011819a 0x7d40568019003e) (w 0xb2c066801101f2 0x2ac00c40218262 0x4c416580110266 0xcc16840278016)) (q (w 0x84163800105b6 0xb4c00c80f30532 0x44c00d820505ae 0x3e40fa80ad003e) (w 0x4c416580cd0022 0xb6a008c0270186 0x6e00c800105fe 0xb72010c13302d5)))))) (q (q (q (q (q (w 0x51c170810d0062 0x64066801f0276 0x4406782d90052 0x99400581310596) (w 0xa604882d6804f 0x4c416580fb004d 0xf4c0144031819a 0x33400f80b9015e)) (q (w 0x6400082db018e 0x4c41658011019e 0xb6a014c0310016 0x6c00c8001071e) (w 0x77c100403385a2 0x15c014803305ae 0x6400082db0266 0xb4400d826505b2))) (q (q (w 0x4406780310132 0x9c00581310596 0x44c032805e8037 0x5b406180b907c2) (w 0x95405e402785d6 0x43c15c82e1052e 0x5040998145028e 0x2400d82df004e)) (q (w 0x2c00c80110006 0x4c4165801f019a 0x19c09482aa8017 0x460a282b9011a) (w 0x51c17081db0161 0xb5400881450572 0x6e0e281e68033 0x90410982df05a6)))) (q (q (q (w 0x51c17081db0032 0x4407a81450572 0x44047401985aa 0x51c17082d503b6) (w 0x6416d81450572 0x9cc1e082768023 0x20404282a28033 0xa60cd8232803f)) (q (w 0x2a018c1550015 0x5f4080403382c2 0x79a025c17902ee 0x94021405385ea) (w 0x15e05381048087 0x8fa033c0a701c1 0x98c19c406b8456 0x10a036c1e7038a))) (q (q (w 0x1ba003c0070166 0x54c018800700fa 0x3b419b407d8712 0x54c1d081eb0346) (w 0xc4193407d80fa 0x1ec0a8807d038a 0x1f4018829e80fb 0x53409d407d8246)) (q (w 0xafc0e280548103 0x1ec0188329064e 0xc7a02ac07d0136 0x15602a807d8062) (w 0x9cc03280bf0225 0x236093808784ea 0x444087806506dd 0x1ae109806a811f))))) (q (q (q (q (w 0x23a048c2130649 0xe64048408f824e 0x824037825b0646 0x6cc0d1827701fa) (w 0xca4046831b0782 0x23c07d81270712 0xc414f815100aa 0xd407580de811b)) (q (w 0xe241aa806f0192 0x5440468153024e 0xd603e80550062 0xa9a02ac13301b9) (w 0x1b603681e7038a 0x23616281f706b9 0x76c1a5806306b9 0x1aa031c06d011a))) (q (q (w 0x684152406b81ea 0xc4a036c3cb0542 0x1ce03980cd02be 0x1560cf80e900a9) (w 0x56a046c1c50691 0xcc000801d00ba 0xd601a8073023e 0x47c019805d05e5)) (q (w 0x6e00d832680bb 0x1de03c80770275 0x1de03b81d30101 0x14a03cc1bd02e5) (w 0x1e40ec807b024e 0x6a029c03502a2 0x76403d80530062 0x6e01a8077006a)))) (q (q (q (w 0x1e4031811f010d 0xd404e80a100f6 0x18a029c01b00e6 0x444087806506de) (w 0x284039811f00a6 0x6e03d801b013a 0x1741d8405380fa 0x3f4019837480bb)) (q (w 0x4ec0b283b10712 0x14c0e9805d027e 0x19a00dc0350036 0x344070403581d6) (w 0x8740694053814e 0xa340f881d70056 0x524038828b0276 0x3a015c3d103c6))) (q (q (w 0x24a02ec1750322 0x3a031c13d019e 0x18a033c373036a 0x16c013406380ea) (w 0x47c013c389028e 0xb0c0c7833480ef 0x44a03cc33f068a 0x400e407d8172)) (q (w 0x9341e980818066 0x23e019801c810f 0x9340b6814701e2 0x1dc03e409182b2) (w 0x7403380fb0126 0x59c019800105da 0x5641c480870122 0x60a9824d02ba))))))))) (q (q (q (q (q (q (w 0xd02033c32b00d5 0x1d41a1839b075e 0xcf41b2806703b6 0x5c400d82c3068a) (w 0x6b41c480fd01ea 0x19e0a38141023e 0x33c0a780290059 0x19c054800f00ea)) (q (w 0x47c1c4805d028e 0x23419f402981fa 0xb6036823b03d6 0x89c01680630659) (w 0x1e419e402d8602 0x194096802d0036 0x30c05c82910226 0x5ac03d80e501ea))) (q (q (w 0xe240d6802902da 0x3f40e6803d02b2 0x54c000815d023e 0x22c04282b08003) (w 0x22c04b82aa8037 0x22404a82aa8053 0xa640428294805b 0x474024402d805a)) (q (w 0x12603e83d2807b 0xf2023c04700c1 0x48401f403d874e 0x1760bb824a807f) (w 0xb3201fc0c3007d 0x382014c01b0052 0x91c17c40618182 0xad400f82d480c7)))) (q (q (q (w 0xf24089401f805a 0x30c012402d814e 0x172032c0a70666 0x57c185405d82f2) (w 0x57c157406785ae 0x184087406b8556 0xeaa030c15302a2 0xd84014829f0566)) (q (w 0x42414d8355006a 0xc7c0a8831900c2 0xc5407180c90636 0x54c02981530262) (w 0xdc154403582a2 0xc5418c80c9001e 0x71c016831b0262 0x45412682b10052))) (q (q (w 0x54c09883150226 0xd418e831f02a2 0xde07c8142805b 0x14e0c2837f0641) (w 0x70c0e28065064d 0x1bc06180530382 0x4c418a80dd006e 0xc7418f815102a6)) (q (w 0xd4009804d0636 0x14c0e04037805a 0x16415881c7018a 0x32406c800f0086) (w 0xb40268013006e 0x4c418a8319006a 0xc7418f815102a6 0x5440a980a70636))))) (q (q (q (q (w 0x4740cb402d8062 0xc1c0af82d28063 0x3a408e8042806b 0x3a40164037814e) (w 0x6c18f404d81c2 0x14e0af800a8037 0x4600881610039 0xd3401c802304cd)) (q (w 0x5aa011c3d701e6 0x424011803f0022 0x15407d8013007a 0x4e01680118216) (w 0x8e07c800100bd 0x81c0f780c30089 0x7ec011836d01c2 0x42c08480f705d2))) (q (q (w 0x5d407d81ff03e6 0x3e00980f9001e 0x3c00a810b0099 0x20c00d40138212) (w 0xefc01482b505aa 0x1fa00ac07b003e 0xf4c17b80f3014a 0xbc40a9803d003a)) (q (w 0x3ec01982f3055a 0x3c02d80150026 0x8406d400f8212 0x84c00c401381d2) (w 0x541d3802c802b 0x17a00ac10901f6 0x66007800301f2 0x4400980270039)))) (q (q (q (w 0x6408480150216 0xc0114011805a 0xe00880d7001e 0x3e00181250225) (w 0x3ec007810706b1 0xc01580a2801f 0x5b40b5804901e6 0x51c018811d0002)) (q (w 0xcc018801c8003 0xf12001c0690002 0xbcc15d82fb00c6 0x407d803305fa) (w 0x4cc07f81450282 0x23c074802e8023 0x400181330022 0xe0a000c001001e))) (q (q (w 0x4441b980470066 0x202001c001036a 0x43c0538003028e 0x352000c11d0002) (w 0x9406e804306a2 0xe07480a7023a 0x174021400f8002 0x3a4053811d00ae)) (q (w 0x3c0188011850e 0x12c021400f8002 0x3a4053811d00ae 0x17a007c001001e) (w 0x1c089800d013a 0xc01b80110296 0x48401880e9014e 0xe00083e3001e)))))) (q (q (q (w 0x6001800102b1 0xe00280090075 0x16016800106cd 0x31412080410719) (w 0x1e0a3816b02de 0x45c1c580530621 0x144003819904aa 0x51c0b5812b006a)) (q (w 0x1e000806b0002 0x5ac08b83950331 0x61c0334009828e 0xc44004837b009e) (w 0x1ac095815f07ba 0x40a3816b006a 0xd7c00b81a90016 0x324028800706e2))) (q (q (w 0x38400081470356 0x4a40a3816b0176 0xb3a003c14702d6 0x4003830302be) (w 0x1c4081400781d2 0x38402080a30006 0x24c06280bb0482 0xf5c19881290196)) (w 0x4074816b02de 0x572001c007028e 0x1cc01680030002 0x168001000a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1779136 : (runProg 5 (evenMask 217) (s1779136,get4 s1779136 0) p1779136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h59 h64 h84 h86 h90 h95 h109 h111 h123 h125 h128 h143
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u190 := (R Z3878 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have good : Claims4 f s1779136 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z2642 u119 119) u123 123),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z782,(R (R (R Z3200 u61 61) u64 64) u190 190),Z782,Z782⟩,⟨(R (R Z1282 u81 81) u90 90),Z4035,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u98 Z1739 98)⟩,⟨⟨(R u65 Z225 65),(R (R Z2748 u119 119) u125 125),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z820,(R Z3906 u103 103),Z820,Z820⟩,⟨Z1427,Z4073,Z1427,Z1427⟩,Z2019⟩,⟨⟨Z388,(R (R Z2910 u119 119) u128 128),Z388,Z388⟩,⟨(R u84 (R u82 Z1007 82) 84),(R Z3949 u103 103),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1500,(R Z4121 u107 107),Z1500,Z1500⟩,(R (R (R Z2195 u47 47) u59 59) u171 171)⟩,⟨⟨(R (R Z561 u79 79) u107 107),(R (R Z3016 u90 90) u114 114),(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z3980 u79 79),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,(R u63 (R u31 Z1573 31) 63),(R u109 Z2363 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z786,(R (R Z3225 u125 125) u128 128),Z786,Z786⟩,⟨Z1370,(R Z4041 u112 112),Z1370,Z1370⟩,(R (R Z1794 u103 103) u107 107)⟩,⟨⟨(R u65 Z237 65),Z2755,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 Z949 84),Z3917,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u84 Z1437 84),Z4078,(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2056⟩,⟨⟨(R u65 Z447 65),Z2948,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1063,(R Z3964 u79 79),Z1063,Z1063⟩,⟨Z1536,Z4163,Z1536,Z1536⟩,Z2233⟩,⟨⟨Z650,(R (R (R Z3093 u59 59) u64 64) u188 188),Z650,Z650⟩,⟨(R u84 Z1213 84),Z4019,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z1649,(R (R (R Z2459 u47 47) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u84 Z2682 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z793,Z3613,Z793,Z793⟩,⟨(R (R Z1390 u95 95) u123 123),Z4048,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u109 Z1898 109)⟩,⟨⟨Z300,(R (R Z2804 u86 86) u114 114),Z300,Z300⟩,⟨(R u84 Z953 84),Z3925,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1447,Z4094,Z1447,Z1447⟩,(R u109 Z2097 109)⟩,⟨⟨Z522,(R Z2963 u125 125),Z522,Z522⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z3969 u79 79) u103 103),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,(R u63 (R u31 Z1560 31) 63),(R (R Z2271 u107 107) u112 112)⟩,⟨⟨(R u109 Z654 109),(R (R Z3118 u123 123) u128 128),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1217,(R Z4023 u107 107),Z1217,Z1217⟩,(R (R Z1657 u95 95) u128 128),Z2525⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2732,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z797,(R Z3897 u79 79),Z797,Z797⟩,⟨Z1404,Z4066,Z1404,Z1404⟩,(R u98 Z1948 98)⟩,⟨⟨(R Z347 u79 79),(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u84 (R u82 Z997 82) 84),(R Z3940 u79 79),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z4112 u103 103),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u98 Z2154 98)⟩,⟨⟨Z541,Z2994,Z541,Z541⟩,⟨Z1158,(R Z3976 u79 79),Z1158,Z1158⟩,(R u63 (R u31 Z1568 31) 63),Z2329⟩,⟨⟨Z713,Z3177,Z713,Z713⟩,⟨Z1273,Z4031,Z1273,Z1273⟩,(R u98 (R u65 Z1695 65) 98),Z2594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2644 u123 123),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z783,(R (R (R Z3201 u61 61) u64 64) u190 190),Z783,Z783⟩,⟨(R (R Z1285 u81 81) u90 90),Z4037,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩,⟨⟨(R u65 Z231 65),(R (R Z2750 u119 119) u125 125),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z825 u79 79) u112 112),(R Z3909 u112 112),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨(R u84 Z1428 84),Z4074,(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2020⟩,⟨⟨Z400,Z2912,Z400,Z400⟩,⟨(R u84 (R u82 Z1009 82) 84),(R Z3950 u107 107),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1516,(R Z4122 u107 107),Z1516,Z1516⟩,Z2223⟩,⟨⟨(R (R Z563 u79 79) u107 107),(R (R Z3017 u90 90) u114 114),(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3981,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,Z1606,(R u109 Z2365 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2652,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z787,(R (R Z3226 u125 125) u128 128),Z787,Z787⟩,⟨Z1381,Z4044,Z1381,Z1381⟩,(R u98 Z1827 98)⟩,⟨⟨(R u65 Z239 65),Z2782,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z950 84),(R Z3919 u79 79),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u84 Z1438 84),(R Z4082 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2064⟩,⟨⟨(R u65 Z449 65),(R (R Z2959 u123 123) u125 125),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1064,(R Z3965 u79 79),Z1064,Z1064⟩,⟨(R (R Z1551 u86 86) u90 90),Z4167,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,Z2242⟩,⟨⟨(R u109 Z651 109),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R u84 Z1214 84),Z4020,(R u84 Z1214 84),(R u84 Z1214 84)⟩,(R (R Z1654 u95 95) u128 128),(R (R (R Z2460 u47 47) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u84 Z2691 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z794,Z3706,Z794,Z794⟩,⟨(R (R Z1392 u95 95) u123 123),Z4049,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R Z1901 u103 103)⟩,⟨⟨Z310,(R (R Z2805 u86 86) u114 114),Z310,Z310⟩,⟨Z960,(R Z3929 u107 107),Z960,Z960⟩,⟨Z1478,Z4098,Z1478,Z1478⟩,(R Z2114 u107 107)⟩,⟨⟨Z525,(R (R Z2964 u123 123) u125 125),Z525,Z525⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z3970 u79 79) u107 107),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,(R u63 (R u31 Z1562 31) 63),(R u111 (R u109 Z2306 109) 111)⟩,⟨⟨(R u109 Z663 109),(R (R Z3119 u123 123) u128 128),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u84 Z1225 84),(R Z4025 u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u98 (R u65 Z1689 65) 98),(R (R Z2537 u81 81) u114 114)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2733,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z814,Z3900,Z814,Z814⟩,⟨Z1413,(R Z4067 u103 103),Z1413,Z1413⟩,(R u98 Z1950 98)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R (R Z2883 u55 55) u64 64) u184 184),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u84 (R u82 Z998 82) 84),Z3943,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z4113 u103 103),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u98 Z2157 98)⟩,⟨⟨Z546,Z2997,Z546,Z546⟩,⟨(R Z1176 u95 95),(R Z3977 u79 79),(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R u63 (R u31 Z1569 31) 63),Z2345⟩,⟨⟨Z777,Z3196,Z777,Z777⟩,⟨Z1274,Z4032,Z1274,Z1274⟩,(R u98 Z1731 98),(R (R (R Z2615 u55 55) u59 59) u179 179)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2645 u119 119) u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z784,Z3220,Z784,Z784⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z4038 u103 103),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,Z1746⟩,⟨⟨(R u65 Z232 65),(R (R Z2752 u119 119) u125 125),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z917,Z3914,Z917,Z917⟩,⟨(R u84 Z1429 84),Z4075,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2021⟩,⟨⟨(R u65 Z443 65),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z3959,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1529,(R Z4123 u107 107),Z1529,Z1529⟩,Z2229⟩,⟨⟨Z598,Z3071,Z598,Z598⟩,⟨Z1182,Z4017,Z1182,Z1182⟩,Z1644,(R (R (R Z2456 u47 47) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z2680 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z790,(R (R Z3227 u125 125) u128 128),Z790,Z790⟩,⟨(R Z1388 u95 95),Z4045,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u98 Z1836 98)⟩,⟨⟨Z244,Z2787,Z244,Z244⟩,⟨(R u84 Z951 84),Z3922,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1439,(R Z4086 u112 112),Z1439,Z1439⟩,(R Z2089 u45 45)⟩,⟨⟨Z512,(R (R Z2960 u123 123) u125 125),Z512,Z512⟩,⟨Z1065,(R Z3966 u79 79),Z1065,Z1065⟩,(R (R Z1552 u86 86) u90 90),Z2265⟩,⟨⟨Z652,(R (R (R Z3096 u59 59) u64 64) u188 188),Z652,Z652⟩,⟨(R u84 Z1215 84),Z4021,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R Z1655 u95 95) u128 128),Z2488⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u84 Z2693 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z795,Z3895,Z795,Z795⟩,⟨(R (R Z1393 u95 95) u123 123),Z4050,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R u98 Z1937 98)⟩,⟨⟨Z329,Z2859,Z329,Z329⟩,⟨Z961,(R Z3931 u112 112),Z961,Z961⟩,⟨Z1479,(R (R Z4103 u103 103) u107 107),Z1479,Z1479⟩,Z2117⟩,⟨⟨Z530,Z2965,Z530,Z530⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z3972 u79 79) u112 112),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,(R u63 (R u31 Z1563 31) 63),(R u111 (R u109 Z2317 109) 111)⟩,⟨⟨(R u109 Z664 109),(R (R Z3120 u123 123) u128 128),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u84 Z1226 84),Z4028,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u98 (R u65 Z1692 65) 98),(R (R Z2538 u81 81) u114 114)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2736,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z815,Z3901,Z815,Z815⟩,⟨(R u84 Z1425 84),(R Z4068 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R (R Z1983 u47 47) u55 55) u167 167)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R (R Z2884 u55 55) u64 64) u184 184),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u84 (R u82 Z999 82) 84),Z3944,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z4115 u107 107) u112 112),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u98 Z2160 98)⟩,⟨⟨(R Z559 u79 79),Z3003,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z3978 u79 79),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,(R u63 (R u31 Z1571 31) 63),(R u109 Z2361 109)⟩,⟨⟨Z778,Z3197,Z778,Z778⟩,⟨Z1277,Z4033,Z1277,Z1277⟩,(R u98 Z1732 98),(R (R (R Z2620 u55 55) u59 59) u179 179)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2646 u119 119) u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z785,Z3221,Z785,Z785⟩,⟨Z1369,(R Z4039 u107 107),Z1369,Z1369⟩,Z1763⟩,⟨⟨(R u65 Z233 65),Z2753,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z948 84),Z3916,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1430,Z4077,Z1430,Z1430⟩,Z2031⟩,⟨⟨(R u65 Z446 65),Z2947,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1023,(R Z3963 u79 79),Z1023,Z1023⟩,⟨Z1530,(R Z4139 u112 112),Z1530,Z1530⟩,Z2230⟩,⟨⟨Z616,(R (R (R Z3092 u59 59) u64 64) u188 188),Z616,Z616⟩,⟨Z1202,Z4018,Z1202,Z1202⟩,Z1646,(R (R (R Z2458 u47 47) u64 64) u176 176)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z2681,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z792,Z3327,Z792,Z792⟩,⟨(R (R Z1389 u95 95) u123 123),Z4046,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u98 Z1839 98)⟩,⟨⟨Z275,(R (R Z2802 u86 86) u114 114),Z275,Z275⟩,⟨(R u84 Z952 84),Z3923,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u84 Z1440 84),Z4092,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u109 Z2096 109)⟩,⟨⟨Z519,(R (R Z2961 u123 123) u125 125),Z519,Z519⟩,⟨Z1069,(R Z3968 u79 79),Z1069,Z1069⟩,(R u63 (R u31 Z1557 31) 63),Z2269⟩,⟨⟨(R u109 Z653 109),Z3111,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1216,(R Z4022 u103 103),Z1216,Z1216⟩,(R (R Z1656 u95 95) u128 128),Z2499⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z2722 u55 55) u61 61) u181 181),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z796,Z3896,Z796,Z796⟩,⟨Z1394,Z4052,Z1394,Z1394⟩,(R u98 Z1943 98)⟩,⟨⟨Z332,(R (R (R Z2880 u55 55) u64 64) u184 184),Z332,Z332⟩,⟨Z963,Z3938,Z963,Z963⟩,⟨Z1490,(R Z4110 u103 103),Z1490,Z1490⟩,(R u98 Z2151 98)⟩,⟨⟨Z531,Z2966,Z531,Z531⟩,⟨Z1129,(R Z3975 u79 79),Z1129,Z1129⟩,(R u63 (R u31 Z1566 31) 63),(R (R u109 Z2327 109) u125 125)⟩,⟨⟨Z701,(R (R Z3122 u123 123) u128 128),Z701,Z701⟩,⟨Z1235,Z4030,Z1235,Z1235⟩,(R u98 (R u65 Z1694 65) 98),(R (R Z2539 u81 81) u114 114)⟩⟩,⟨⟨⟨Z194,(R (R Z2747 u119 119) u125 125),Z194,Z194⟩,⟨Z817,Z3903,Z817,Z817⟩,⟨Z1426,(R Z4070 u112 112),Z1426,Z1426⟩,Z2011⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z2907 u119 119) u128 128),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z3946,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z4120 u107 107),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R (R (R Z2191 u47 47) u59 59) u171 171)⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R (R Z3015 u90 90) u114 114),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z3979 u79 79),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,(R u63 (R u31 Z1572 31) 63),(R u109 Z2362 109)⟩,⟨⟨Z781,(R (R (R Z3199 u61 61) u64 64) u190 190),Z781,Z781⟩,⟨Z1280,Z4034,Z1280,Z1280⟩,(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1779136 ok1779136)
