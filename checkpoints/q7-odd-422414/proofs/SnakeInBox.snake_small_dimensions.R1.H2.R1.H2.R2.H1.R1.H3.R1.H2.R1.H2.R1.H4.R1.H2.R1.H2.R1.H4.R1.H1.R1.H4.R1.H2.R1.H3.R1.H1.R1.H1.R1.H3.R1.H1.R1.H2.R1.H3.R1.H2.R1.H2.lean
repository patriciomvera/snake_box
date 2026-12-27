import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2457739 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 101717040857256) (lf 132507057873069) (lf 100066161770526)) (node (lf 14429905047) (lf 118211393167559) (lf 25636356158) (lf 1876035)) (node (lf 1876137) (lf 12396716465226540220432) (lf 3473729) (lf 1876137)) (node (lf 7583703081) (lf 1585318752055590944) (lf 3449251) (lf 7583703081))) (node (node (lf 2885804043) (lf 103366643826842) (lf 16175177905) (lf 13825064995)) (node (lf 50031738740763) (lf 58829979639883) (lf 3547567) (lf 1753189)) (node (lf 15503581351) (lf 14832804051) (lf 3408207) (lf 15503581351)) (node (lf 63225878437907) (lf 1908965) (lf 9663963152) (lf 63225878437907))) (node (node (lf 96217938927759) (lf 103916399665309) (lf 134156727894226) (lf 1876142)) (node (lf 17044242358287) (lf 6241755211) (lf 3309861) (lf 15705350250)) (node (lf 10994520700901422022666) (lf 12765570287405265141786) (lf 3490145) (lf 10994520700901422022666)) (node (lf 7852204085) (lf 7584161895) (lf 10604445726) (lf 7852204085))) (node (node (lf 5570453523) (lf 1441185969645944864) (lf 206715971502136) (lf 133053121708086)) (node (lf 2214846481) (lf 43435743043599) (lf 3326259) (lf 138554706460786)) (node (lf 11611234445) (lf 139103053766869) (lf 3309933) (lf 11611234445)) (node (lf 100617327796375) (lf 129758144512202) (lf 11678220316) (lf 100617327796375)))) (node (node (node (lf 1630345) (lf 1531963) (lf 9298240007368016167116) (lf 14362591262)) (node (lf 828750302635278472) (lf 14430052551) (lf 3187075) (lf 16241279043)) (node (lf 125356406571176) (lf 114912858284177) (lf 3178821) (lf 125356406571176)) (node (lf 132503030849709) (lf 106994141352965631956762658) (lf 3391869) (lf 132503030849709))) (node (node (lf 5033517067) (lf 4094124085) (lf 1085497268139327664) (lf 15435874339)) (node (lf 120409073885339) (lf 99739700883462732043010058) (lf 3211543) (lf 16107880560)) (node (lf 3825606697) (lf 14430126278) (lf 3260753) (lf 3825606697)) (node (lf 102816619602099) (lf 57731273482311) (lf 9664225296) (lf 102816619602099))) (node (node (lf 13892837519) (lf 139100906021021) (lf 2007157) (lf 16241770610)) (node (lf 86441664369572064459407374) (lf 5436448781) (lf 3309863) (lf 16242221170)) (node (lf 129205167055019) (lf 120960977617050) (lf 3309923) (lf 129205167055019)) (node (lf 16443154611) (lf 132506789404873) (lf 1245251) (lf 16443154611))) (node (node (lf 1237015) (lf 680003) (lf 68726792364093) (lf 14362820666)) (node (lf 88521357631641) (lf 12322848423038629232654) (lf 3506487) (lf 88521357631641)) (node (lf 97318524510375) (lf 139103053766813) (lf 3457393) (lf 97318524510375)) (node (lf 101167352037526) (lf 68727060930667) (lf 113260167282716) (lf 101167352037526)))) (node (node (node (lf 1368215) (lf 11584834534455804051498) (lf 62129722695761) (lf 126454441230366)) (node (lf 32437673631771) (lf 15503909063) (lf 3285391) (lf 13825253454)) (node (lf 1324114368224616482) (lf 1522266157645053970) (lf 3293509) (lf 1324114368224616482)) (node (lf 1080961228892078224) (lf 133056343867619) (lf 3408255) (lf 1080961228892078224))) (node (node (lf 1171471) (lf 68723570860085) (lf 1666395641519816786) (lf 16912449571)) (node (lf 119859250954395) (lf 129206509478091) (lf 3408159) (lf 15369715802)) (node (lf 15637749927) (lf 118211594469526) (lf 3342675) (lf 15637749927)) (node (lf 102266796671155) (lf 1612345848116068390) (lf 9664503824) (lf 102266796671155))) (node (node (lf 114910844690577) (lf 516127) (lf 13724936101522781798452) (lf 113261912113206)) (node (lf 87971601793174) (lf 15906480331) (lf 3244331) (lf 131956831289446)) (node (lf 4094009387) (lf 6241869901) (lf 3457383) (lf 4094009387)) (node (lf 16443220149) (lf 59930565173323) (lf 1876120) (lf 16443220149))) (node (node (lf 100615985504407) (lf 1745097) (lf 1711436585126035516) (lf 126456320278586)) (node (lf 88521156264080) (lf 113813011087502) (lf 3440955) (lf 88521156264080)) (node (lf 792729753094504590) (lf 778319) (lf 3391859) (lf 792729753094504590)) (node (lf 3825655849) (lf 68726792478765) (lf 15369207836) (lf 3825655849)))) (node (node (node (lf 10268844169) (lf 103916399648939) (lf 1657386792527921232) (lf 138549069316126)) (node (lf 32437673615379) (lf 15638012041) (lf 3416479) (lf 131955220676686)) (node (lf 12282306727) (lf 133605361377491) (lf 3293511) (lf 12282306727)) (node (lf 63225878454323) (lf 860261) (lf 3539327) (lf 63225878454323))) (node (node (lf 1216014781417381898) (lf 4094009373) (lf 134706483716307) (lf 13825851470)) (node (lf 85837127663781805736280076) (lf 128656686547147) (lf 3178789) (lf 138553095848026)) (node (lf 15637749897) (lf 51133398212635) (lf 3490139) (lf 15637749897)) (node (lf 4094074931) (lf 127558852821158) (lf 131951059927056) (lf 4094074931))) (node (node (lf 3422740499) (lf 4094042145) (lf 1135041811574325428) (lf 15369420854)) (node (lf 1318945) (lf 15906611405) (lf 3244337) (lf 133056611369066)) (node (lf 7315267629) (lf 8389369933) (lf 3391851) (lf 7315267629)) (node (lf 11437260579666835947558) (lf 1630362445917274154) (lf 16241590386) (lf 11437260579666835947558))) (node (node (lf 118209782161559) (lf 125358554317000) (lf 16980484285) (lf 138550948364346)) (node (lf 811043) (lf 5436465169) (lf 3350935) (lf 811043)) (node (lf 1450033) (lf 6375989279) (lf 3342709) (lf 1450033)) (node (lf 466985) (lf 110016824868412175078228012) (lf 133051376877596) (lf 466985))))) (node (node (node (node (lf 1171593) (lf 101717040857240) (lf 139104127639757) (lf 102265185058846)) (node (lf 6789122479188201341064) (lf 127007486189767) (lf 2072817) (lf 15435874371)) (node (lf 1482925) (lf 132505178595533) (lf 3506497) (lf 1482925)) (node (lf 7583703057) (lf 1859683) (lf 3187075) (lf 7583703057))) (node (node (lf 5033287691) (lf 103366643761306) (lf 16175145169) (lf 1753123)) (node (lf 85232590957988797898440714) (lf 50033081278475) (lf 3383707) (lf 1876182)) (node (lf 15503646887) (lf 16443416787) (lf 3440975) (lf 15503646887)) (node (lf 92484965266054652776169490) (lf 1941733) (lf 11678122000) (lf 92484965266054652776169490))) (node (node (lf 113810124972175) (lf 139100906021045) (lf 134156727894194) (lf 15436464230)) (node (lf 86441664369572614550798358) (lf 7315497035) (lf 3326245) (lf 16107044965)) (node (lf 10994736873683535806474) (lf 121510733439131) (lf 3514795) (lf 10994736873683535806474)) (node (lf 7852236853) (lf 7047274537) (lf 1425560) (lf 7852236853))) (node (node (lf 99516339658901) (lf 1441185969377509408) (lf 2072701) (lf 138550679928886)) (node (lf 270367) (lf 12322848423588720623686) (lf 3359031) (lf 270367)) (node (lf 15906218155) (lf 121510733455517) (lf 3342701) (lf 15906218155)) (node (lf 828762948696850582) (lf 129758144512170) (lf 100066027552796) (lf 828762948696850582)))) (node (node (node (lf 1237135) (lf 33539064487979) (lf 8855504637150434525356) (lf 119857371365406)) (node (lf 1269787) (lf 127008023109831) (lf 3195139) (lf 16912449603)) (node (lf 1368103) (lf 132505178595473) (lf 3195205) (lf 1368103)) (node (lf 97318524493969) (lf 106994141370980030466244642) (lf 3416479) (lf 97318524493969))) (node (node (lf 95118293082253) (lf 4094124077) (lf 1990771) (lf 15704342563)) (node (lf 120409073901723) (lf 99740291179273090748661770) (lf 3244315) (lf 16242098290)) (node (lf 7046832169) (lf 14430126230) (lf 3162451) (lf 7046832169)) (node (lf 133602945179827) (lf 57731273482279) (lf 113259361976336) (lf 133602945179827))) (node (node (lf 13892968591) (lf 1135011022027194524) (lf 8389566579) (lf 16912859260)) (node (lf 88521357615255) (lf 7315628109) (lf 3326247) (lf 16912449637)) (node (lf 102266259734699) (lf 120960977551514) (lf 3342691) (lf 102266259734699)) (node (lf 12685090997) (lf 132506789404841) (lf 13825671246) (lf 12685090997))) (node (node (lf 30238650327059) (lf 811075) (lf 1711436585663037532) (lf 119859250413626)) (node (lf 88521357631633) (lf 114363102478534) (lf 3522871) (lf 88521357631633)) (node (lf 97318524510351) (lf 139103053717661) (lf 3482023) (lf 97318524510351)) (node (lf 100617260679318) (lf 62129722712141) (lf 14362574876) (lf 100617260679318)))) (node (node (node (lf 1630359) (lf 11584834534455804051482) (lf 62129722695729) (lf 128653464518686)) (node (lf 50029859676187) (lf 14027399367) (lf 3293443) (lf 15369617486)) (node (lf 100617059377319) (lf 1522279351784587282) (lf 3342661) (lf 100617059377319)) (node (lf 1466419) (lf 133056612303075) (lf 3441023) (lf 1466419))) (node (node (lf 17043571204107) (lf 68723570860077) (lf 1666395641519816754) (lf 12215238710)) (node (lf 119859250970779) (lf 129207314784459) (lf 3440927) (lf 126458467762266)) (node (lf 12416589993) (lf 1794139) (lf 3359067) (lf 12416589993)) (node (lf 133053122248883) (lf 1612345298024710182) (lf 15369109520) (lf 133053122248883))) (node (node (lf 6493974569610265067656) (lf 4228341791) (lf 139104664576213) (lf 14362787894)) (node (lf 87971601793166) (lf 14832771277) (lf 3309867) (lf 133056342933606)) (node (lf 7315234859) (lf 8389369947) (lf 3506535) (lf 7315234859)) (node (lf 1499191) (lf 59930565173291) (lf 15436284006) (lf 1499191))) (node (node (lf 118208171548823) (lf 1745101) (lf 16980549869) (lf 128655343566906)) (node (lf 319523) (lf 1712209) (lf 3473723) (lf 319523)) (node (lf 96768768688270) (lf 778271) (lf 3424627) (lf 96768768688270)) (node (lf 466999) (lf 68727060930637) (lf 126454307012636) (lf 466999)))) (node (node (node (lf 13490135177) (lf 103916399583387) (lf 1657386792527921200) (lf 1425443)) (node (lf 50029859659795) (lf 1663051) (lf 3449251) (lf 133054732320846)) (node (lf 127005875314855) (lf 119861130461395) (lf 3162443) (lf 127005875314855)) (node (lf 32439284424723) (lf 893029) (lf 10201726992) (lf 32439284424723))) (node (node (lf 10671497359) (lf 8389107757) (lf 134706483716275) (lf 1753262)) (node (lf 8117414157133615939732) (lf 128657491853515) (lf 3195173) (lf 15435874405)) (node (lf 1400875) (lf 12765570287955625001034) (lf 3244381) (lf 1400875)) (node (lf 7852171315) (lf 127558852591782) (lf 133050571571216) (lf 7852171315))) (node (node (lf 5570224147) (lf 3825606689) (lf 958569) (lf 126456051843126)) (node (lf 2214846493) (lf 1695823) (lf 3162419) (lf 138554169589866)) (node (lf 7315365933) (lf 6241755165) (lf 3457387) (lf 7315365933)) (node (lf 11437260579666835947542) (lf 1630361895557480490) (lf 16912679036) (lf 11437260579666835947542))) (node (node (lf 12282224791) (lf 1630279) (lf 16980353213) (lf 13825065027)) (node (lf 10773348927599370633250) (lf 7583965261) (lf 3375425) (lf 10773348927599370633250)) (node (lf 3288702993) (lf 761937) (lf 3252619) (lf 3288702993)) (node (lf 101717107974297) (lf 110016824881924623227781164) (lf 138548935098396) (lf 101717107974297))))) (node (node (node (node (lf 1237129) (lf 101717040758936) (lf 139104127639725) (lf 10603749406)) (node (lf 720660063086346376) (lf 13893181639) (lf 2064624) (lf 15704342595)) (node (lf 1876141) (lf 114912858316945) (lf 3522881) (lf 1876141)) (node (lf 11216124826914660876304) (lf 63229100089443) (lf 3219847) (lf 11216124826914660876304))) (node (node (lf 2885902347) (lf 102816283967642) (lf 16175145137) (lf 14630469667)) (node (lf 102815008792731) (lf 58829174300683) (lf 3211535) (lf 15436791910)) (node (lf 1384489) (lf 14295916693) (lf 3457359) (lf 1384489)) (node (lf 92487031301390908245950482) (lf 2007269) (lf 100065222246416) (lf 92487031301390908245950482))) (node (node (lf 113811198713999) (lf 103916399599773) (lf 134156727763122) (lf 15704899690)) (node (lf 86441664369572614550798350) (lf 6241787981) (lf 3162407) (lf 16108003440)) (node (lf 102816082665643) (lf 120410684874907) (lf 3539297) (lf 102816082665643)) (node (lf 12416622771) (lf 7584161833) (lf 12215058486) (lf 12416622771))) (node (node (lf 117108525703317) (lf 581699) (lf 68727329366077) (lf 12482797626)) (node (lf 270365) (lf 12322848423588720623630) (lf 3408183) (lf 270365)) (node (lf 12685025453) (lf 139103053766861) (lf 3285391) (lf 12685025453)) (node (lf 101167352135846) (lf 129207784521898) (lf 102265050841116) (lf 101167352135846)))) (node (node (node (lf 1368207) (lf 33539064487963) (lf 9298240007367613317292) (lf 10604027934)) (node (lf 17044376608787) (lf 14430101703) (lf 3227907) (lf 14362984526)) (node (lf 56628540153895) (lf 1728595) (lf 3227973) (lf 56628540153895)) (node (lf 132503030849705) (lf 133606435250403) (lf 3359103) (lf 132503030849705))) (node (node (lf 112710479126669) (lf 4094124061) (lf 64329148555315) (lf 16107044899)) (node (lf 102265185861787) (lf 99740291233316286277107722) (lf 3490077) (lf 16913186940)) (node (lf 11879653543) (lf 118211594469526) (lf 3277139) (lf 11879653543)) (node (lf 133603213615283) (lf 1612345848116297798) (lf 14362476560) (lf 133603213615283))) (node (node (lf 113811198828687) (lf 516155) (lf 7852679221) (lf 102266795671606)) (node (lf 88521357615247) (lf 14027432139) (lf 3162411) (lf 16913309820)) (node (lf 128655344107691) (lf 120410617757850) (lf 3359079) (lf 128655344107691)) (node (lf 12416622741) (lf 1080992018976014504) (lf 1753240) (lf 12416622741))) (node (node (lf 152835740327954) (lf 178127595208770) (lf 1711436585663037500) (lf 12483076154)) (node (lf 88521357598865) (lf 114363102478478) (lf 3359035) (lf 88521357598865)) (node (lf 792729753094504590) (lf 139103053652125) (lf 3539313) (lf 792729753094504590)) (node (lf 1515577) (lf 62129722712109) (lf 119857237147676) (lf 1515577)))) (node (node (node (lf 1630375) (lf 11584834534455803985946) (lf 62129722499121) (lf 131951999451166)) (node (lf 50029725442067) (lf 15638012103) (lf 3326211) (lf 126457662455886)) (node (lf 11745435815) (lf 120410953392339) (lf 3162439) (lf 11745435815)) (node (lf 32439284441139) (lf 1876069) (lf 3473791) (lf 32439284441139))) (node (node (lf 43432789811215) (lf 4094074909) (lf 1666395641519685682) (lf 12483674170)) (node (lf 1286173) (lf 129207314800843) (lf 3490079) (lf 128657491050586)) (node (lf 15637815465) (lf 51133398278219) (lf 3391835) (lf 15637815465)) (node (lf 133053390684339) (lf 127008828350631) (lf 126453501706256) (lf 133053390684339))) (node (node (lf 7674638256168252850316) (lf 4228309023) (lf 139104664576181) (lf 119858981978166)) (node (lf 87971601760398) (lf 15906513101) (lf 3326251) (lf 138553901154406)) (node (lf 4094042157) (lf 6241869853) (lf 3211625) (lf 4094042157)) (node (lf 31339772796951) (lf 1630362445917470794) (lf 15704719466) (lf 31339772796951))) (node (node (lf 12282175639) (lf 1876173) (lf 16980549853) (lf 131953878499386)) (node (lf 352291) (lf 5436465229) (lf 3522875) (lf 352291)) (node (lf 96768768655502) (lf 6376087631) (lf 3473779) (lf 96768768655502)) (node (lf 3825655849) (lf 68727060930605) (lf 128653330300956) (lf 3825655849)))) (node (node (node (lf 110511187435657) (lf 102816351084699) (lf 1657386792527724592) (lf 12214255651)) (node (lf 32437673615371) (lf 50033081294923) (lf 3482023) (lf 138552290541646)) (node (lf 12282355879) (lf 133055269994707) (lf 3195211) (lf 12282355879)) (node (lf 63225878470707) (lf 958565) (lf 85771570872336) (lf 63225878470707))) (node (node (lf 11745239183) (lf 8389107741) (lf 134706483585203) (lf 14631157850)) (node (lf 1302559) (lf 1679437) (lf 3227941) (lf 15436914790)) (node (lf 58827831877675) (lf 12765570287955625000986) (lf 3318163) (lf 58827831877675)) (node (lf 4094107701) (lf 127008761233574) (lf 138548129792016) (lf 4094107701))) (node (node (lf 3422773267) (lf 1441185969646010416) (lf 958521) (lf 128655075131446)) (node (lf 2214846493) (lf 44535523139655) (lf 3277107) (lf 133057014022256)) (node (lf 11879686315) (lf 8389369885) (lf 3178861) (lf 11879686315)) (node (lf 11437260579666835849238) (lf 130307900137643) (lf 86871887822876) (lf 11437260579666835849238))) (node (node (lf 14429708439) (lf 179225630400578) (lf 1139544861982818492) (lf 1753155)) (node (lf 1417385) (lf 5436448785) (lf 3408193) (lf 1417385)) (node (lf 7583703085) (lf 761889) (lf 3375481) (lf 7583703085)) (node (lf 101717107875993) (lf 139104396091627) (lf 10603487262) (lf 101717107875993))))) (node (node (node (node (lf 1368201) (lf 101716906541208) (lf 130307900154029) (lf 113260301500446)) (node (lf 828746454143238280) (lf 127008023060679) (lf 3162371) (lf 16107044931)) (node (lf 1876149) (lf 132505178595529) (lf 3547567) (lf 1876149)) (node (lf 97318524526737) (lf 106993846205060452603936802) (lf 3375485) (lf 97318524526737))) (node (node (lf 5033385995) (lf 1548349) (lf 16174948529) (lf 1876003)) (node (lf 120407194837147) (lf 58829979607051) (lf 3244303) (lf 15705227370)) (node (lf 3288670247) (lf 118211661586583) (lf 3490127) (lf 3288670247)) (node (lf 92487031319405306755432466) (lf 1892455) (lf 102264245534736) (lf 92487031319405306755432466))) (node (node (lf 11745353871) (lf 139100906021037) (lf 133605831098546) (lf 16107552880)) (node (lf 86441664369572614550765582) (lf 7315529805) (lf 3211559) (lf 16241279077)) (node (lf 129204361732267) (lf 120960977617098) (lf 3162467) (lf 129204361732267)) (node (lf 12685058227) (lf 13282160193960349040680) (lf 12483493946) (lf 12685058227))) (node (node (lf 116560313417877) (lf 614467) (lf 68727329235005) (lf 113262180548666)) (node (lf 270353) (lf 12322848423588720590862) (lf 3424567) (lf 270353)) (node (lf 15906250925) (lf 121510733389981) (lf 3375473) (lf 15906250925)) (node (lf 101167352135830) (lf 1941613) (lf 10469531676) (lf 101167352135830)))) (node (node (node (lf 1630351) (lf 32439015923739) (lf 1974385) (lf 15369224222)) (node (lf 17044376608779) (lf 15503843527) (lf 3260675) (lf 119860592590926)) (node (lf 1324087979945549858) (lf 63228026183699) (lf 3260741) (lf 1324087979945549858)) (node (lf 132503030849681) (lf 128658297356515) (lf 3383707) (lf 132503030849681))) (node (node (lf 112161730035853) (lf 8389107771) (lf 63228563054643) (lf 16241279011)) (node (lf 119857371906203) (lf 120410416455883) (lf 3359007) (lf 14630559834)) (node (lf 12416524455) (lf 14430027926) (lf 3293523) (lf 12416524455)) (node (lf 133603213631667) (lf 1612345848116297766) (lf 119856431841296) (lf 133603213631667))) (node (node (lf 1187857) (lf 516151) (lf 8389566517) (lf 12214362166)) (node (lf 720663361889681550) (lf 14832738507) (lf 3195179) (lf 128658296356966)) (node (lf 3288703019) (lf 1810525) (lf 3424615) (lf 3288703019)) (node (lf 16443187381) (lf 1925227) (lf 14630977626) (lf 16443187381))) (node (node (lf 10671562903) (lf 1679561) (lf 1711436585662906428) (lf 15369453626)) (node (lf 88521223381137) (lf 114363102445710) (lf 3391803) (lf 88521223381137)) (node (lf 96768768688294) (lf 778331) (lf 3359091) (lf 96768768688294)) (node (lf 3825655861) (lf 68726792478797) (lf 10469810204) (lf 3825655861)))) (node (node (node (lf 891803995751956616) (lf 11584834533905444192282) (lf 62129454063665) (lf 133051511095326)) (node (lf 50031738724379) (lf 15638077641) (lf 3350935) (lf 128656685744206)) (node (lf 127005338443943) (lf 133605092925651) (lf 3211591) (lf 127005338443943)) (node (lf 63225610018867) (lf 827491) (lf 3506559) (lf 63225610018867))) (node (node (lf 43432789794827) (lf 8389107765) (lf 1666395090623021106) (lf 1425475)) (node (lf 85837127663781805736280084) (lf 119860593524939) (lf 3522847) (lf 131956025983066)) (node (lf 15637881001) (lf 51133398278171) (lf 3473755) (lf 15637881001)) (node (lf 3825639475) (lf 127558852821190) (lf 128652524994576) (lf 3825639475))) (node (node (lf 7674638256168252850312) (lf 4094107697) (lf 1103514964915290292) (lf 12214640694)) (node (lf 87421510402190) (lf 14027432077) (lf 3211569) (lf 131957099724906)) (node (lf 3288702989) (lf 68725718605853) (lf 3359083) (lf 3288702989)) (node (lf 31339772698647) (lf 1630362445917470762) (lf 16107372656) (lf 31339772698647))) (node (node (lf 14429659287) (lf 1876181) (lf 16980549821) (lf 133053390143546)) (node (lf 417827) (lf 7583965263) (lf 3277117) (lf 417827)) (node (lf 96218677297294) (lf 6376087583) (lf 3539315) (lf 96218677297294)) (node (lf 466997) (lf 110016382146554406048989228) (lf 131951865233436) (lf 466997)))) (node (node (node (lf 1812062219) (lf 103366643826858) (lf 1657386792259289136) (lf 12482723875)) (node (lf 50029859659787) (lf 58829174317131) (lf 3514795) (lf 14631485530)) (node (lf 127005875364007) (lf 133055538430163) (lf 3244363) (lf 127005875364007)) (node (lf 63225610002451) (lf 1876195) (lf 86871082516496) (lf 63225610002451))) (node (node (lf 13892722831) (lf 95509714816837451367415836) (lf 133605898215603) (lf 1425509)) (node (lf 18144022454287) (lf 5436448843) (lf 3260709) (lf 15704342629)) (node (lf 58827831861259) (lf 12765570287955624935450) (lf 3375457) (lf 58827831861259)) (node (lf 3825639445) (lf 1908841) (lf 10470227996) (lf 3825639445))) (node (node (lf 5570256915) (lf 1441185969646010400) (lf 860217) (lf 131953610063926)) (node (lf 2214846481) (lf 44535523139599) (lf 3309875) (lf 138554572243056)) (node (lf 12684992683) (lf 12839492372788972978204) (lf 3244397) (lf 12684992683)) (node (lf 11437260579116744491030) (lf 129207851638955) (lf 10469269532) (lf 11437260579116744491030))) (node (node (lf 118209782210711) (lf 179227241013314) (lf 778303) (lf 14630469699)) (node (lf 1482921) (lf 7583965201) (lf 3440961) (lf 1482921)) (node (lf 3288670225) (lf 663585) (lf 3424633) (lf 3288670225)) (node (lf 833265998702641304) (lf 132507057873101) (lf 11678236702) (lf 833265998702641304))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfe2371c3190651 0x60c2d146e58736 0x1ba61b882e28dcf 0x3e41d746eb85ee) (w 0x1dc19746ed81e6 0xac413c82810ddf 0x12be2c784ae8de3 0x30a379c58f09f5)) (q (w 0x141237ac2510142 0x1bde13185058942 0x12d4131849f0a05 0x1bee04582208df3) (w 0x13fc2bfc5810afd 0x60c131846109ff 0x166c071825103e6 0xc241e085c10b8a))) (q (q (w 0x1f41de82ef0ba6 0x175c00880810016 0xf8415886f104f2 0xa34194832f0872) (w 0x11cc2418449074a 0x60c13146f188a6 0x1bfe1c683b68dfb 0xbbc380c00b065d)) (q (w 0x1c1612786328e07 0x127c2cbc5970901 0x1c260638707896a 0x1c2e251858d0901) (w 0x163c2c6470d8afa 0x13b2387c4810a7e 0x14f426044ed8b1e 0x9b4388c0fb0a22)))) (q (q (q (w 0x1c5624e85508e27 0x1c5e0d881490c75 0xedc14b800d05dd 0xc6a141c283077a) (w 0x1bc41f082b508a6 0x3a4304471988e6 0x8b405080890bd6 0x1184108821703da)) (q (w 0x128c24c857d09de 0x934240858d0b22 0x1c5c0d780750cd2 0xa0c35283c10036) (w 0x173438c84470326 0x4ec34f827906de 0xf841f182b50562 0x11542298449074a))) (q (q (w 0x120c23986f10d52 0x173403a81e68037 0xa0e1e0846103da 0xf7c239c00b05e1) (w 0x19a412684808933 0x42c0f58499043e 0x16341d683af04f6 0xa0c2be84a30a9a)) (q (w 0xd1a141c3c10706 0x1c342304499856a 0x194a386c24f03e6 0x1a7c1b7870d0506) (w 0x10ec35283c10932 0x1aa400d838d0872 0x11d424184490de2 0x1e42ea401b88ee))))) (q (q (q (q (w 0x9ec00682f08507 0xf040f5810b0762 0x79a21dc54d0506 0x15f4141846103da) (w 0xa0e1e0843b0946 0xbac08d82970799 0x1b3c14583bd076e 0x1b5c22483a50506)) (q (w 0x4c41e642838906 0xedc17582970877 0x1bc6241828b077a 0x1124141870d0cb9) (w 0x1a9c37886cf0782 0xdbc24186d7074a 0x1e432e42838036 0x11840f9832b0baa))) (q (q (w 0x1424136470d8782 0xe2c2a384890e2f 0x15f4251854d075a 0xa0413c82bd0e1a) (w 0xa0c21e832904f6 0x18ac229842b0892 0x1b3c1e086bf0d0a 0x1b5c1d286a70de2)) (q (w 0xd1a141c4830036 0x11d414186b50632 0xca2141c01b0d4e 0x114e00d86a7051a) (w 0x159a23ac2cd0e05 0x1c362c686f18b1e 0xc6414684750575 0x6c353828308a6)))) (q (q (q (w 0x114e14583288507 0x1a9c141838f0872 0x9e200dc3a50036 0x12da141c3050612) (w 0x15ec2af44398942 0x3ec1fc84bd08eb 0xfe423a850c896f 0x5240bb43f984da)) (q (w 0x1c6608e81e888eb 0x22c111471b80ea 0x1c7e0d7821e8e3b 0x17b2390c22d0bed) (w 0x79a391c25f045a 0x42c0f5472580d2 0x93c32647278766 0xdbc34f4729849a))) (q (q (w 0x1cb605080c48e57 0x46c1dd813703c9 0xdbc1b9860a8e5f 0x1cce12686348e63) (w 0x98c39ac45f083d 0xeea39bc4fb0ace 0x160c26d47398242 0x3ec0d284b909b7)) (q (w 0x1cee03f80d6834b 0x97239ec1f303b1 0x73c22c473f845e 0x1d0e149832e8e83) (w 0x1bea2a6c6f10a99 0x13b427d46fb844e 0x8bc12f82110e8b 0x47c1dc474781c6)))))) (q (q (q (q (q (w 0x1d2e12482208e93 0x982251c4a30b0d 0x150c2a0474d849a 0x14962b585248a83) (w 0x139a293c5430a4d 0x162c27e449b8936 0x163c29944e78b12 0x1d3e2c584ee8a67)) (q (w 0xd2a2c9c5930901 0x18223a8c365055e 0x138a3a9c68d06f2 0x1d5627d84e38b1e) (w 0x1652259c49b0965 0x7cc32947578ad6 0x1d6e08f81ea8eb3 0x16221b2c36504f1))) (q (q (w 0x127c25a475d8b16 0x69c24884dc893f 0x1a8c0844491897e 0x1d7e3668108896b) (w 0x125e07d84970985 0x6fe13681bf0e21 0x110a261c24f0c01 0x5ba388c39f074a)) (q (w 0x13406b47618292 0x1d962c585348ec7 0xf2e08b83cb0775 0xeea291c5810a45) (w 0x47c0bb4767823e 0x8bc11685fa8ed3 0x984379858c8ed7 0x8b433b458d8902)))) (q (q (q (w 0x9442ff46f38bf2 0x1dbe1e083b08edb 0x184a3b8c3730c11 0xdcc30b8773870a) (w 0x1dde1b9860e8eeb 0x1de61cf83a50881 0x10323bdc49d0ad1 0xbba3bec3a305aa)) (q (w 0x3fc101477f851e 0x16042b94203840a 0x15ce16682ba840b 0x15ba2abc6f10aad) (w 0xa34177458f8b1e 0x1cc07480d08de3 0xd3416782b88f03 0x139c12f42cf8692))) (q (q (w 0x12c2ff44e788de 0x1e0e1b983710c0e 0x13923c2c58f0acd 0x15ba3c3c5710b16) (w 0xa3417844a38946 0x7140e582208adf 0x1e2e3a282128f13 0x12e43c6c583090d)) (q (w 0x11823c7c0fb0002 0x89c1104791877e 0x15c62c585708f27 0x23cac44b0c31) (w 0xbba243c489090e 0x112c21a44898026 0x1e660ae814c8f2f 0x18ca3cdc7450429))))) (q (q (q (q (w 0xdc434d479d83e6 0x1e861b886508f3f 0x1e8e1b783710d1d 0x85a3d2c30704f1) (w 0x13d23d3c47f033a 0xe7c1c844a18942 0x13d615a82f08723 0xdc439582b50d19)) (q (w 0x1ea60f982628e57 0x14023d5c3fd07c5 0xdcc303449d893a 0x1cc415a850186e2) (w 0x1ebe09d81768f5b 0x5ca3d8c01502e9 0x12742b447b38292 0x15a61b985c0893b))) (q (q (w 0x10da3dac3730c01 0xd841b247b7833a 0x1a321b2c34706c3 0xdcc2ff47b986e2) (w 0x1ef61b986128f77 0x13cc2adc56b0ab5 0x5ca279c7a707b6 0x5ca0afc15f02ca)) (q (w 0x674109456b825a 0x15662c585588f7f 0x8423e0c30705dd 0x160c29547c38942) (w 0x146a3e2c5090a57 0x9b415485090b06 0x146e225869c8553 0x11c237ec47f0df9)))) (q (q (q (w 0xfa420e47c787d2 0x16062c0854e8f93 0x443e5c0150661 0x1f3e02682ec8f9b) (w 0xcba3e8c28105d5 0x40c0c847d3802a 0x13ce1c284f28fab 0x81a3ebc28d0661)) (q (w 0x3c06b47d981fa 0x107c2a683b08fb7 0x1f762ad83d88a9b 0x14223efc04d05e1) (w 0x142613680010f1a 0x66e0ca819b0f1d 0x7aa3c6c3830885 0x6bc11247e1835e))) (q (q (w 0xe3e1cf838e8fc7 0xcaa3f2c3710c71 0x1e2c3a647e78632 0xad4175478b845a) (w 0x124624880fa8fd3 0xe423f5c1af088d 0x162c25843b5876a 0x1fbe3b285908fdb)) (q (w 0xd4c3f8c4810676 0xa8c28447f386de 0xa4c1dd429d853a 0xae41a342a3852e) (w 0x76c25980c68feb 0x1fe611e825e8fef 0x10f60e4843d08ad 0x83e1ed820f086d))))))) (q (q (q (q (q (q (w 0x14d222bc3e907a9 0x24c19f45358fda 0x24406147ed8542 0xc5415b47fb84a6) (w 0xd4c19f47fd84f2 0x15ae2b581768fff 0x352400c40307c1 0x1bc021880381da)) (q (w 0x20160d784428087 0x18d2403c07b01ad 0xbdc20c48098442 0x203617c85a29017) (w 0x1202383c7070de9 0x9242f0480f8b22 0x4640fe81e89023 0x16242c585908233))) (q (q (w 0x164623585898902 0x11b2289c51304d9 0x541dc48138b0e 0x1d5c2a84815876e) (w 0x191c1e083ad0902 0x1d5e03c85c28aa3 0x190a2cac5950901 0x8bc31a45518aa2)) (q (w 0x85c2508598902f 0x141c27548198902 0x12040ed859909d7 0xca4009832a8a0f) (w 0xbb400782ea9037 0x207e40d863a903b 0x20863eb828d08e5 0x208e00a801303d1)))) (q (q (q (w 0x79a412c3c10831 0x100c24248278022 0x9e418b863a8807 0x207c32084031053) (w 0x100c1ff88288807 0x12021ffc81f0c82 0xec06a44038e1a 0x1c361e083ac8077)) (q (w 0xee2414c13303d1 0x1434136482b8236 0x20b614783bc8a1b 0x10ee1db843b0779) (w 0x13be277858b101d 0x744110458b842a 0x20c607385a2905f 0x20ce3b680ab0e65))) (q (q (w 0xfe2288c51104d9 0x1f401d483582b2 0x39c2ff85a3106f 0x192a41cc0d901c6) (w 0x204431a483b8906 0x9b2408c0a10126 0x150c29c47c58f8a 0x34400580d28a73)) (q (w 0xbcc40e40d3814a 0x20fe15b83e0907b 0x1e72277c4ef0425 0x13fc12f47578eae) (w 0x1bac291854e89ff 0x12043f7833c8a47 0x1fbe01a80c48a9f 0x11623a0c3a50e81))))) (q (q (q (q (w 0xe8c2054459874a 0xf361d083cc8817 0x1022206c3a30819 0xe9421e44098746) (w 0x50e07a8142887b 0x11421e3c399078d 0x99413f4451873a 0xab613382ac84ff)) (q (w 0x69a155c2670555 0x3dc0d141a781ee 0x43e079810e8347 0xfda1fdc39b07f5) (w 0x9a418843f78736 0xc4e13483128623 0x4420a0c0f50281 0x99413e411181e6))) (q (q (w 0xe2607c838884fb 0xe2a1c3c0f9070d 0xddc37a438b81f2 0x46603a81188deb) (w 0x1cfa3ffc36f0ffd 0x93c39e473f849a 0x69607b81a49083 0x1fda3a3c2510e8d)) (q (w 0x99c14e47f784aa 0x124e2498000853b 0x224ac4950001 0x1234000448b8916) (w 0x62478000891b 0x3ea247c4b901f5 0x12f407d44b98976 0x12f625f80fa8977)))) (q (q (q (w 0x9b207dc4c101f5 0x143c13644bf8a16 0x12062cc848084db 0x151a256c5430959) (w 0x160c28a44c18b06 0x13162c184c48a17 0x133a266c5830999 0x161428e44cf8b0a)) (q (w 0x122e2c2848a8a1f 0x12fa25cc5850971 0x15ec24644bf8b0a 0x12ee2bd84ba891b) (w 0x14a2286c57b0a19 0x159400045158aca 0x12f62b284bc8003 0x1462136c56504d9))) (q (q (w 0x14f429745198a7a 0x124e29e84928a3b 0x132a288c53d0a21 0x13e426a44cb89f2) (w 0x138627c84e089ab 0xe2224ac4f90929 0x9ac1c3438984d6 0xe2e135838a870f)) (q (w 0xe1a1c4c3970711 0xe5c1c54387872e 0xe4e1cf83928717 0x97a21ec3230879) (w 0xf0c38944f9845a 0x14be38584fa8a53 0x111a29ec49309bd 0x1652191c4430646)))))) (q (q (q (q (q (w 0x191432384570ab6 0x151e11d84968a87 0x1e322b2c52f04c5 0x2a431a457b8326) (w 0x1fe412f85e1045e 0x22c18683488b07 0x165c24f80c28b0b 0x18d613d82e28b33)) (q (w 0x154a3c6c50504bd 0x14bc12f45538a72 0x211606185fe9087 0xc3419a86350651) (w 0x18d60b1840c866b 0xcba423c3e107ca 0x64c392484980d2 0xfdc28885608e4b))) (q (q (w 0xf1a426c15b1097 0x17fa1e3c4b90aaa 0x1a403885558b32 0x160c0f6879d03ce) (w 0x160e045870b09f6 0x20723cec3151035 0x1f406a484f868a 0x214e03d80d490a3)) (q (w 0xfce1fa83f30e25 0x211a1fac4030831 0xc341954403856a 0x98c24e841e908f) (w 0x22c0c98220893b 0xf540a983fa90ab 0x2166320810890af 0x1fc242dc7c50625)))) (q (q (q (w 0x9fc37547f18542 0x217e039832a90bb 0xdae1b5836d04f1 0xe0442f80bf0bfd) (w 0x1504186833f05ca 0x165c3f887650a4e 0xcea05fc2a1101e 0xe3418683e10536)) (q (w 0xea420c436d903e 0x159c1ea885d0dd6 0x165c38585590a4e 0xffc32282a1101e) (w 0x125c2b143a987ce 0xb8c28b827e8ac7 0x11aa42ec37b097e 0x20e431d486187d2))) (q (q (w 0x219617b88638702 0x7dc21a81b904bd 0x5f40c080fb089a 0xdf419a85110e6e) (w 0xbdc43283510c76 0x165c2a085270e16 0x164c10284810a0a 0xcd631f86370c36)) (q (w 0x170c07786e70e6d 0x3641c083550bc2 0x219609380fa8dcf 0xfda433c31f0651) (w 0x21a6235846f02b6 0x21321fbc55f07ed 0xe04235846f05ea 0x120c32588390896))))) (q (q (q (q (w 0x1d7432386370c7e 0xeda435c63b101e 0x12521e4c2870792 0x18dc42f85ff013e) (w 0x2fc17a85130c36 0x1fc419f830d061e 0x18ec2e1886b0542 0x14e419a86370c7e)) (q (w 0x20ea435c5970a82 0xcd4323886b06a6 0x1c3c41c8380866b 0x21ae31d864705ee) (w 0x17fc04d852d0625 0xbd442f833f04da 0x203c05f830d0eca 0x18dc31f82a10fe2))) (q (q (w 0x21b61c683c8817f 0xffa189c05f0625 0xc4c19d43ff90da 0x9fc17143138ffe) (w 0xe2c16e83ac8fff 0x144429685490626 0xe0422d82f504da 0x1d943ae854108d6)) (q (w 0x164c40785970b02 0x18fc1f383ff0c86 0x2fc32286490c6e 0x5e413143ff8b86) (w 0xeb41df845f0852 0x190c179886f85ba 0x1d942a0836d0702 0x165c3f985050b02)))) (q (q (q (w 0xc342408593101e 0xa44377436d903e 0x15241c5836c90e3 0xc5c13c82bd0a22) (w 0x18dc31f8641103e 0x170c05f86450c92 0x21bc189436d87fe 0xbcc17a826d0a5a)) (q (w 0x16043b285410702 0x164c40785970a0a 0x20fc32183830902 0xffc1b6826f10da) (w 0x18dc31f80bf0c8a 0x170c324833305b6 0x21ac241864b1072 0x191205fc3350c76))) (q (q (w 0x217414382a10dfe 0x10641df83c10c86 0x165c2ca85270ef6 0x12fc28b837b0752) (w 0xf9c1a886370c7e 0x16c42f855484df 0x33a189c30d066e 0x17fc07480cf80e6)) (q (w 0xc4c1a0808b0136 0xb940188021092a 0x1d942ac852707b2 0x1914150880f0b2e) (w 0xf9c137864707fa 0x17841a9864b0c36 0x144c1bd837d06aa 0x170c1a886370c7e)))))))) (q (q (q (q (q (q (q (w 0x19141c683e084df 0x190c42e829b0542 0xcde1a886370c7e 0x18dc31f831310b5) (w 0x26c06785fe8627 0xd04045801f092a 0xa8417280310626 0x106420f81590dca)) (q (w 0x1dec37383370782 0x1c2c3b285270a82 0x186c40785970b2a 0x144c1bd837d06a6) (w 0x18fc286855f0b86 0x192413783510c6e 0x9be2418646819f 0x18ec1a9864b019e))) (q (q (w 0xcba05fc0bf066a 0xa1c1dd40cf80f2 0x6ac22a84428627 0xb1416082e2866b) (w 0xdb616882b8866f 0xd7e286853b06bd 0x10cc21880610621 0xb8c01182ac8753)) (q (w 0xa1c37742ad85ce 0x21c432143fd84f2 0x9ec37743ff8b86 0xffc1c282ad08ab) (w 0x18fc286851f06f6 0xea41ac85c30c6e 0x164c2cb82050a4e 0xd6422587170a56)))) (q (q (q (w 0xab21ffc6370c7e 0x143428b851f04fe 0xcda156c37b097e 0x18fc1e782ad08aa) (w 0x2112156c5c30c6e 0xcba22ac06900e6 0x22c22a850d8522 0x18fc42e829b0696)) (q (w 0x170c1be834f0c6e 0x165c29384810872 0x6640a0451f8c86 0x53c21a84cf01f6) (w 0xf1428b85190042 0x1ffc1ec830d08b6 0x1fd420c841d05ca 0x147c15e82cb0582))) (q (q (w 0x120c32382ad0c8a 0xdec16d861b0c7e 0x203c2ac8593040a 0x16543bd85970a4e) (w 0xd3c31d83ff0c96 0x20d20ccc0bf0c7a 0xf0420c841f0596 0x18fc1e7826f055b)) (q (w 0xf52137c64b0c6e 0x21921e2c2cb0582 0x191c20c841f07da 0x113422d83af0906) (w 0x144438b852b0752 0x9bc3228385078a 0x8142ac877b0332 0x164c40785950b02))))) (q (q (q (q (w 0x18dc31f83ff0c96 0xdec05f863b0c36 0xffe18c881a8333 0x18ec1ff81990c91) (w 0xea20ccc0bf0c7a 0x14ac1c388690946 0x144438b85490ac2 0x128c15e83fc8947)) (q (w 0x19041e7881b062a 0x170c31e86370c7e 0xff61d3844b081e 0x64c2c18221102d) (w 0x170c40d830d086a 0x89c2c982050896 0xea41e887ff06fe 0x12fc38b85170a56))) (q (q (w 0x149c235846f07de 0x203c2cb82050eba 0xe9c1fe86450b26 0x112c31e86370c7e) (w 0xa24377437f8c92 0x190440d87fd0513 0xb6c1f082b30b86 0xff6225846b07ce)) (q (w 0xfbc251c7c50751 0x11ac1fe8645070a 0x164c40782050eba 0x112c1bf86430722) (w 0x18f431b863f0c92 0x18f431d819907fe 0x218a05fc83b017e 0xbdc0cc85970a82)))) (q (q (q (w 0x218205fc0bf0c8e 0xa541dc41998896 0x11ec110437f877a 0x11ee054822087fb) (w 0x89411181c70365 0x147e2c4846e899f 0x1d32295c22f08d9 0x11ba29dc22f0a5e)) (q (w 0xa1c433455588ba 0x1a4423455f84e2 0xae615c834a8ac3 0x9e22c1c1af03c9) (w 0x18d21b1c36706c6 0xb661f083e505b2 0xd9e25d84d10285 0xe02268c07d0a19))) (q (q (w 0x68421a46358e1e 0x7a40e281b48343 0x101c0a546e583d6 0x1432203c3e107ca) (w 0xc741a346e78102 0x1bfe117825e868f 0x2002387c22f0e99 0x6cc10f47c58566)) (q (w 0x123c26681408367 0x164c1028430899b 0x205e1df83b69003 0x882169c2d304f1) (w 0xac029481f835e 0x20d618d84408057 0xe2e1c584c1091d 0x100c16c8273068d)))))) (q (q (q (q (q (w 0xd1e14583b685b3 0x52a154c0290551 0x49c389414b82c6 0x61425c84d69077) (w 0x1c0e146870289af 0x14fc1c0884585e6 0x18d241cc8390e16 0xad416c484785e6)) (q (w 0x21761b1834a85b3 0x170a430c43d08f9 0xd2a431c32f00ee 0x213e15a8499109e) (w 0x9f2432c44b08dd 0x125a433c4bf0a2e 0xeba434c17d0302 0x35a435c3c3021a))) (q (q (w 0x20e431d486d8092 0x1e9241cc0bf0c72 0xc1c3e847a58606 0x1bde37b85448fa3) (w 0x68a021c0430bfd 0x284404486f89ba 0xf5a404c08b1022 0x203c2a185590552)) (q (w 0x2fc31b863f070a 0xaa6322864707d2 0x100a2a1c28b10c5 0x2c2868391080e) (w 0xd2c054828d05e2 0x441de4403856a 0x190c1458407865e 0xd3c20183930552)))) (q (q (q (w 0x18f41ae85e106b2 0x18e441c864b06a6 0xaa631d8649017e 0xc1c13c83150c75) (w 0x190442784990606 0x20e41a9863d069e 0x128a181c0bf0c72 0xe1440785710896)) (q (w 0x18fc31d85430c86 0x20e41a983590c6e 0x191432580bf0c72 0x192c32482a90606) (w 0xc0e09f83da8553 0xd4c31e83ff0551 0xaa631d88390c96 0xab2201c03f0de1))) (q (q (w 0x191c385856706f6 0xf3c2a186430906 0x20e423186370c7e 0x154224cc0bf0c72) (w 0x18fc4338643070a 0x2fc41c83510c6e 0x126432285430906 0xaa405f86390c76)) (q (w 0xbba24cc63d0c92 0x2c286403f807e 0x18e414582b505e2 0x4419744a3817e) (w 0x128c1c984068a87 0x2fc31c84990516 0xb5413c44078c76 0x1d0c21c84548947))))) (q (q (q (q (w 0xd2c13c856d0116 0x213c15a87c504de 0x18e4231834f0c82 0x9ec431426f817e) (w 0x9bc32283850aa2 0x120c31d879d0b86 0x190c15484990c92 0x20e41bd84070722)) (q (w 0x141c0c9880884df 0x1e42ff86330b32 0x170c03480730eae 0x2fc31c828b065e) (w 0x101e31d82a90c7a 0x97c22ac1c308c1 0x5f40c0849703ee 0x1c2c2bf84fb0e6e))) (q (q (w 0xd441bd85130b26 0x191c20386430782 0x18dc31f863d0906 0xaa615488390c36) (w 0x18ec15483ff04dd 0x38c02185c284df 0x20c405f863904de 0xa04371404384de)) (q (w 0x9be03880d4817f 0x19a154c13b07ad 0xe3421d4067864a 0x5d4090838e880f) (w 0x1f4329443b8292 0x194a2a8c0d70933 0xa3419746418a1a 0x198a322c6530c87)))) (q (q (q (w 0x178a371c5e306ba 0xd4c1aa86630492 0x55c16481be8de3 0x2de05c80b70252) (w 0x89205cc0470c65 0x19c04341578292 0x5740c880ff0266 0x54004817702ea)) (q (w 0x18cc05c881b065e 0x2e406a848301e2 0x1c3c3264067809e 0xc3419e86550156) (w 0x1414299832b0116 0xd741c085450a7e 0x178c05c80d501b2 0x5d2033c0670cc6))) (q (q (w 0x19c0bc86330fa6 0x3a42e240678172 0x19e05c80d500ce 0x1712043c01102e9) (w 0x2e424c80d501da 0xd1417841918b4a 0x1e820dfc7d7051a 0x191432842c98c8a)) (q (w 0x19c0c8454585f2 0xb240c885450ca6 0x126406a40678196 0x2e42a880b900ce) (w 0x2e602e81a480cf 0x64604c809d0929 0xb260fb823704bd 0x71e11181c70449))))))) (q (q (q (q (q (q (w 0x88a24cc44b0861 0xf40ba45458152 0x19160c781728aa3 0x5da3abc1490445) (w 0x5d23ccc1750f32 0x19c30047c5831e 0xf8c16882b69013 0x196408442b787ca)) (q (w 0x20c612885969023 0x5ba41cc00f065d 0x1e0c178484f822e 0xf843a184a28f07) (w 0xa343c144a38fd2 0x9e23c1c5010ee2 0x1ddc3b887310f3a 0x100c28083050612))) (q (q (w 0x1dc2182c7710a02 0x1dc2184c501051a 0x14043b8828d0652 0x10c43c284188f3b) (w 0x1dc2218c7950782 0x1ddc3d285010e06 0x1cc43ce83150a02 0xbfc21847858ee2)) (q (w 0x18641f483050b3e 0x1dd43c286150f7a 0x1dc439883190c2e 0x9e2218c79d061a) (w 0x1fa416a877d0fa2 0xf841f281630612 0x1ddc18c83150722 0x1eb439885010ee2)))) (q (q (q (w 0x1dc421887ad1042 0xd9216ac3a70a02 0x128a218c3290502 0xc541c8830908e6) (w 0x1ddc3d684310632 0xc2639885010ee2 0xf041ed8557083d 0x5dc0ba813b02f2)) (q (w 0xc1c3a186150022 0x1ef402582ef05e6 0xb5418483190eea 0x9e4140829b074e) (w 0x1e0c1578777062a 0x1eec3b887310a02 0x42c13d854c860f 0x1ed403c81e90662))) (q (q (w 0x1bf40f681f30ad2 0x60c20f856d0a0a 0x185417f83c101ce 0xc142cf87710906) (w 0x184216ac30705aa 0x1dc428082d508a6 0x9e4008837e860b 0x1e0c3d682af0726)) (q (w 0xc1418c8315065e 0x184414587310eee 0xdcc3b8850105aa 0x8b43cd874c85ab) (w 0x5d40bb81790276 0x1e2a182c0d908fe 0xc1e06c847f02f2 0x1e9c278849b0e79))))) (q (q (q (q (w 0x67418381730276 0x10c603e82d48613 0xd341a5832105a5 0x1cac3cc42938526) (w 0x1f400980110fbe 0x3f40a642d385aa 0x11040e481b08947 0x15cc17744f1888e)) (q (w 0xfc61f8846c8a03 0x11c3dc885105a9 0xc64223454d85aa 0x11040e484468aaf) (w 0x6c422341c98632 0x1e7a0e4c3190392 0x42c3e683190612 0x22c2a6847f060a))) (q (q (w 0x29c2f480ab0cce 0x11c346807d01ae 0xc261b882d50f46 0x199c2f4811d0609) (w 0x22c05580a7019a 0x15343d1837105aa 0x1cea066c3090f42 0xc243d080cd008e)) (q (w 0x3361b8868d05aa 0x1732184c11f03d1 0x35c2a6c07d00de 0x15a606682d5009a) (w 0x6c422384f30d55 0x194c09d814d0206 0x111c35544f38d4e 0x5cc1838193033a)))) (q (q (q (w 0xad41a2838f09e6 0x194c3ef86a50536 0xc1408e80150242 0x29c04586690bd6) (w 0x15a405582d301aa 0xc1616a80cd009a 0xa343eb83450fbd 0x15a405582d3060a)) (q (w 0xb4e16a80cd009a 0x1a7c182c07d0c85 0xb541b780cd05a6 0xf82169c63d019b) (w 0x18e20a5c3e50296 0xb52183c371019a 0xa2c1de44f38092 0xc1e27983068ad3))) (q (q (w 0xbb2279c0cd0c75 0x2142149c2f10526 0x15b616a84f3060e 0x32c0df836f05a5) (w 0x219a0dfc56d05aa 0x15c421a42d384ca 0x15ce0ce81d88adb 0x6fc16a843101ad)) (q (w 0xb56145832e837f 0x1f9214ac295065d 0xef2066c0cd037e 0x11820dfc00d001e) (w 0x64c3cb44318896 0x13cc18380cc8dfb 0xc1e0dc8712819b 0x7a2279c0130779)))))) (q (q (q (q (q (w 0xa143e0472b80f6 0x1cc610e81ea850b 0xe14219473d82ee 0xf8c16883e48e87) (w 0x181c04885e885a3 0x2442fb474d8cce 0xf8a3b8c6750c2a 0xbdc17244018802)) (q (w 0x8bc3e184808eeb 0x50424984d28eef 0x1e0e36481088efb 0x1e16037804701a9) (w 0x1e2e0b9800d02dd 0x183c084879b828a 0x130e12884c28f3b 0x7f40fd879d0ed9))) (q (q (w 0x1e76261824d0c06 0x1e7e00783310c11 0xd0e1a18321063d 0x10f41a1847d0909) (w 0x1d40d781770f3e 0x59c0c4821f023a 0x934301879d02ba 0x4221a1c76d0986)) (q (w 0xd0c111479f8c1e 0x1e743cf815d02ca 0x180c26181fd03f6 0x5140844343849a) (w 0x47403a81ea8f3b 0x110c19187408f43 0xd0e12883428e83 0x35a3d1c04702e9)))) (q (q (q (w 0x72c10f47a7808e 0x4cc097816e8f5b 0xee076803a8f6b 0x1e620d9c2470365) (w 0xf8a3dcc177028e 0x88a202c147080a 0xd0a0afc14502be 0xcbc31d47bb8f4e)) (q (w 0xd0c06b87bb001e 0x93c03383428f77 0xd0c03787ba8f7b 0x1eb60e287ac8f77) (w 0x1f06099812f02d9 0x1f0e17c82ff0d31 0x1f361a983550bf5 0x1ef43e8c11d02ed))) (q (q (w 0xe023ebc343008e 0x14cc29f803b101a 0x18ea23fc47f067a 0x1f7e1a1830d10be) (w 0x11fc31d86430c71 0x17841aa80e50fbe 0x20cc399863d014a 0x1c43dd808b0fae)) (q (w 0x1f4223fc3430f7a 0x51431d47d1808e 0x7ec0fe847f096a 0x4743d147d78f7a) (w 0x12d40ae87d70e66 0xd0c3de81fb03fa 0x542a147d788fe 0x1c410e81eb0fbf))))) (q (q (q (q (w 0x217c18c80b08fcb 0x1e843c281b501d2 0x1f5c3f2873303f6 0xd0c3dd87bd08fe) (w 0x4740e281ea8687 0x11fe1a18733040e 0x4cc09787a30e65 0x4bc03f847e825f)) (q (w 0xe262a58388825f 0x1ca2171c2a105c5 0x11c428412f825e 0x1e8e08e873c88ff) (w 0x7aa3d3c07d0f4d 0xd0c10187bb823a 0x4bc3d3821d0196 0x1eb40ff40cb88fe))) (q (q (w 0x4bc06580470f82 0x32e06587d10686 0x81a097c83901ad 0x1fc09741ff8686) (w 0x32c1a185c2825f 0x80e03e87da8197 0x1f342f6835d0d71 0x11fe1c2865a840f)) (q (w 0x14c02b82d7005d 0xade0a482b6805f 0x178a3d3c24f1021 0x4840ba47bd849e) (w 0x15423e6c1bf0f83 0x2c04347d1822a 0x10060a38400810f 0x4a40de82c50e25)))) (q (q (q (w 0x11b4235841902aa 0xbdc1c047d78836 0x151612485448fb7 0x20ea3f2c50b091d) (w 0xa8430547e9857e 0x2086150833e901b 0xfd2419c0a90691 0xd4c30543f587d2)) (q (w 0x20ee14886089073 0x17fa42fc4db091d 0x20ec1c683bd0242 0x20ee15a82ec8bff) (w 0x5a14bc2970799 0x218e023807b023a 0x5b20dac1b503c9 0x5d2433c13b0062))) (q (q (w 0x194a439c1350262 0x39c2cf4875849e 0xbdc328487781c6 0x1bc01d48798cbe) (w 0x21f604087ba90f7 0x1fba3f6c3750fd9 0xddc396437986f2 0x1fbe1b988308e5b)) (q (w 0x1df2418c26910b5 0xe6c1f9477d81ea 0x14ee126853a87e7 0x14a23bbc24d0eed) (w 0x94c39645298732 0x1cb61b8877484a7 0x1fc21b8c3710fb5 0x58c205477586ea))))))))) (q (q (q (q (q (q (q (q (w 0x1234253803882c7 0xc8c22c84428fb7 0x1fc608e86e488b3 0xeba42dc15b0e25) (w 0x4740ba487f870a 0x220e00581e89103 0x22161dc837f0799 0xbba443c3c10da9)) (q (w 0x1c40684889808a 0x223608e872a9117 0xb461f182d10819 0x1b3a206c3c10da5) (w 0x1ec0f1488f8782 0x112c3564891823a 0xf6a44ac6ab1127 0x5243c548978542))) (q (q (w 0x226e03c81e69133 0x1b323a0c1af0e81 0x1b3608486c90896 0x42244ec39f0211) (w 0x112c36e489f8352 0x12f427b48a18dbe 0x13de1e08460897b 0x1252220c3190881)) (q (w 0xd2a046c08f011a 0x91444f408f8152 0x160a451c2250446 0x144a413c1af104e) (w 0x12c0bb48a590d2 0x22a61a185c0914f 0x5da441c00d1105 0xf9c20d48ab8016)))) (q (q (q (w 0x22be03c85c0915b 0xb46168816707c5 0x130c454871b0b81 0xa6c1a6471b8eda) (w 0x79608f81e4869b 0x79c0f4811b113d 0x16262c4886483cf 0x17fe30b85ff0c25)) (q (w 0x22723b6c19d03b5 0x79a454c7ad0f6a 0xee41de81370026 0x20bc40241e78236) (w 0x22c63998042905f 0x1aca459c0910bd9 0x28445948b5870a 0x42c09d816e9167))) (q (q (w 0x15ce1268572916f 0x22e604b80a10bb9 0xf6245dc6bd0211 0x93427748bd8536) (w 0xebc224857a89df 0x126c2c084611082 0x5e4456457b8afe 0x22b60a4878b07c6)) (q (w 0xb4245fc27b002d 0x50a168c3e30842 0x9341088213004a 0x2306128871a8843) (w 0x1f622b2c1f30ac9 0x4540ba47d98206 0x119422e88429187 0x38c43d8608918b))))) (q (q (q (q (w 0x22544028668918f 0x97c230822f0892 0x12042c985050afe 0x232624186ad019a) (w 0x7ec446860901c6 0x112422188949197 0x15fc42084610326 0x120c240859309d6)) (q (w 0x232c32948cd819a 0x49c0fc8109119a 0x100435181250786 0x1c402680d48803) (w 0x112c227838a9197 0x233e44c86688717 0x234624186ad045e 0x11bc23881590715))) (q (q (w 0x11740ac846c8717 0x1444164825f01f6 0x1d741c5835906fa 0x1004240880f0a0a) (w 0x33431186a10cfa 0x5e431d88d10d5a 0x17341c186a70906 0xd0c446437d8d52)) (q (w 0xdf446088750717 0x14ea1bec63b0b9a 0x5242d6866901ce 0x1822200c2d1031e) (w 0x7b43ac80e3111a 0x1204282825d04c2 0xe0c20080cd11a2 0x120c35680cd0d4e)))) (q (q (q (w 0x151a1bec37d0d52 0x231c2d64401846e 0x984238c0e70b9a 0xdf61be863a8a8f) (w 0x223408987ad03fd 0x18ec0a482d102de 0x93446088750cd2 0x1aa4241837d03ff)) (q (w 0x12121bec6a70706 0x234e20788c788c6 0xb443c548d586fa 0x8bc33482d18292) (w 0x232c30448d788c6 0x36407185cd0d1a 0x97413082f70eb2 0x12043bd8505083e))) (q (q (w 0xdf41e088cb8b2a 0x56c1fc48d9819a 0x1dec20f841b05f6 0x334350867d0b2a) (w 0x38c3c2860882b7 0xbec42d48db81b2 0x173242dc41f0836 0x56c46c48db91b6)) (q (w 0x18ec1be83c111aa 0x120446d878c82b7 0xab41c048d9819a 0x150446ec51305f6) (w 0x3342ca85970ef6 0x7dc12d886911aa 0x188c350867d11b2 0x96e1be815b0c76)))))) (q (q (q (q (q (w 0x118446e81c3092d 0x164c3bd85410afe 0x235c06685950b2e 0x19f412d825904ae) (w 0x1a9c1c186230d42 0x18ec0c0817d0782 0x22320adc37d02b6 0x11e410f889f0266)) (q (w 0x52444c83e302ce 0x7fc43a88c10c76 0x1a9c0ad824d0cd2 0x19a20adc3830d46) (w 0x1ec41774167904e 0x96e207848483ff 0x5cc176813b1179 0x7e442d437d808a))) (q (q (w 0x236c4658263037a 0x141431186a10cfa 0x16543bd83c10902 0x15e23d8c0cd0c76) (w 0x70c22888bd90d2 0x235612f84611197 0x1dec20c83eb0a21 0xdf434648d78b2a)) (q (w 0x235c179841505ee 0x236c46a81f701f6 0x5f40c0863b0b5a 0x15fc3d881790306) (w 0x12042c9855b0a0a 0x188c350867d0b2a 0x118c1e0815b070a 0x17aa3d8c25b019a)))) (q (q (q (w 0x38c072860901a6 0x19a413180d381b2 0x8bc2a348d98e7e 0x1d640b384830d5a) (w 0x120c35688d903da 0x18d43f488cc8a8f 0x2314233865307b2 0x1a8433e84611192)) (q (w 0x15fc2ca855b0c46 0x97c0aa82c90b26 0x120c35684810a0a 0x211c2144467819a) (w 0x1fa606683e708d2 0x18d4423c3590a51 0xbe440e868c918b 0xf6414d88c505e6))) (q (q (w 0x12ec26c81850fd2 0x4ec23383bf0786 0xb2412f81550f16 0x188c350867d11b6) (w 0x14140bc85950ab6 0x120c35680cd0902 0x34c12f41858d52 0x151c0c2863a88cf)) (q (w 0x1aa406684810a0a 0x56c1c286ab0f62 0x2e410a41858706 0x2e61e981590eee) (w 0x11b21e9c11d02dd 0x120425080b908ba 0x7e40f9880f0eba 0x1d640b381f704ae))))) (q (q (q (q (w 0x14142a3818503da 0x120c06686ad0902 0x1aac35087b10d52 0xc6a05cc15b070a) (w 0x11620b3c2210156 0xc8c0b3847703a2 0x21d440281af0fd6 0x2e412686691182)) (q (w 0xe0c0ad83850d56 0x56e1ac85128173 0x59e34682f306f9 0x14420c2c741104d) (w 0x33429741d186b2 0x1366468863a86fb 0x13ce08f84f30611 0x1ec61de800f02e9))) (q (q (w 0x442402c0cd0e15 0x484416481d824e 0x2214251816e905b 0x221407e81e68947) (w 0x21c18440fd823e 0xdc40b3838083cf 0x1d2421281e682cf 0x18ec05c86a50706)) (q (w 0x231c46c81ed0eb2 0xe0c3e648c586fa 0x5e431d80b90d4a 0x4dc0f348c5918a) (w 0x1d2408f8885026a 0x2e43528383118f 0xdf413148c98906 0x236c4648759119b)))) (q (q (q (w 0x2102468c8c50d5a 0x97c27d84e30222 0x6044348229032a 0xe1c2a584cb11a2) (w 0x1aa405c86230d42 0x1d6432988db0906 0x65646286ad1192 0x42c43485730711)) (q (w 0x5e412f84a30452 0x1c2c2b2849b09f6 0x1d640ca83cf0b26 0x1a8446d88c90ca6) (w 0x2e435283830c46 0x1ab424186a9019a 0x65631d8669118a 0x210408581bf08e9))) (q (q (w 0x13ec10f84e30326 0x1d641f1826308f2 0x1a8c07e81490ca6 0x120c05c86a50706) (w 0x18ec46286ad01a6 0x18ea1c4c6a7032a 0x1a9c1c481791132 0x234431d4389832a)) (q (w 0x132e26281108947 0x70c216848f1082 0x6040be88d508c2 0xb041838840885b) (w 0xee40b383d90216 0x156c21683bf0826 0x19f4240859509d6 0x34c06686230d42))))))) (q (q (q (q (q (q (w 0x194c0c0817d0712 0x1e2c09d857d0a7e 0x1d6440284fb08ce 0xe0c05c86a501fa) (w 0x5e40c185ad0d46 0x1aa4251863b032a 0x65646286ad0906 0xc1e1dc88731109)) (q (w 0x1a8c43a80fd0c75 0x19a405c86a50706 0x3f62078195049a 0x1d2408f84250f61) (w 0x3f435488750c76 0xe0c05c86a5032a 0xf5c01484cc8173 0x20c2014c3e908ae))) (q (q (w 0xf7c17640fd80be 0xbfc2d680450ed2 0x11441d419585e6 0x10b642f81a28713) (w 0x65617b81950d19 0x6f40fc845f10b5 0x19f4238826104c6 0x159c27d86230d42)) (q (w 0x209c3ac41bd900a 0x43c1d7446783da 0x1043a944a38782 0x8a4265848e899b) (w 0x13ac12f85730997 0x1a323a9c4810a0a 0x64c19b84430036 0x9ec08588410a26)))) (q (q (q (w 0x21a41db83b90c6a 0x235411483bf082e 0x13ac292857f04be 0x12042ca85930a0a) (w 0x1d4c35584630cfa 0x103c46386530eb2 0x33431d88db074e 0x6f40be818104b6)) (q (w 0xfe21dbc6a10c46 0x202c1b883f98596 0x42c0ba80450d1a 0x14fc2b38715075e) (w 0x1a8433e870b0b2a 0x16b40be81790172 0x236c06684630306 0xf040de863b04b6))) (q (q (w 0xebe1db825b8d4a 0x1a3428982c10e59 0x5d431a8031008a 0x8a408f819510d2) (w 0x19f43a9825f0ca6 0x5f40bc86230d42 0x236c0c185ad0302 0x14141d381bd0c76)) (q (w 0x1aac2ca85250902 0x79c3ac4195871a 0x5e40ca83b783da 0x9f20cac1bd0c76) (w 0x65412d475385ee 0x233c35380cd075e 0x1a9c0de863b02f2 0x14643a988d6832b))))) (q (q (q (q (w 0x1c5438684a30992 0x1a8433e80cd0b2a 0x74c0ca81810172 0x18ec46386a50782) (w 0x133212dc40f037a 0xbec46b43af808a 0x128e43480fb0a26 0xa411b844f08d9)) (q (w 0x1654407855b0eba 0x5e43e6402987d2 0x128a227c1bd0c76 0x15fc46a8461089a) (w 0x19f424085930a0a 0x6040be86230d42 0xf0412d8759032a 0x236c066844f0d4a))) (q (q (w 0x96e0de863b11a6 0x3ec0b383c50a21 0x97c46a82290826 0x2e431186a10cfa) (w 0x16b40c0817d02f2 0x96c1c9842b0306 0x6f431d88db079e 0x16542ad84810a0a)) (q (w 0x165c2a085930afe 0xedc0ca88d3019a 0xe3c0de863b02f2 0x59e0ca83cf04b6) (w 0xa41d7843b02e5 0x5e405c86230d42 0x16b431d818102fa 0x65412d81bd0306)))) (q (q (q (w 0x1e2a014c1670cd2 0x1a8446a84130552 0x10ac0bc80b90c46 0x236c1e7825b0726) (w 0x120428281bd0c76 0x164c2bf85950ab6 0xa601480cd032a 0x7b43ac811f0b05)) (q (w 0xe3c0b386690052 0xf3c31d825b0726 0x156c1eb4029832a 0x656238853a82cf) (w 0x7e411d80610859 0x236413082c90866 0x203c2b284fb0ae2 0x96e0258798837b))) (q (q (w 0x120c35680cd0329 0x65633480290d52 0x1aa4066852f0a8d 0x6f440042a98052) (w 0x2e431186a10e16 0x34c10486ad019a 0xaa444a86ab032a 0x65601486a90906)) (q (w 0x22020dec04b1101 0x7b43ac82a99106 0x33438584fb04be 0x19a4117819502f2) (w 0x1aa446d84830d5a 0x97a1d7c63b0052 0x33438584fb08ce 0x1a9a1dbc3af01a6)))))) (q (q (q (q (q (w 0xedc0ca817909b2 0x1fa2216c0290d52 0x1c2c2be84650f22 0x1e2c31d443b819a) (w 0x156c21d83d70276 0xedc12b842d0b2a 0x120c35680cd0172 0xebc069819502f2)) (q (w 0x17aa1dbc0290d52 0xd74186869f1066 0x20042c4834f06a6 0x22541d780cd0172) (w 0x120c35683b70d56 0x3ea05cc0290d52 0x16440e884610256 0x95c385843b0afa))) (q (q (w 0x225405c82370476 0x5e41d780d3076e 0x188c350867d032a 0x1aa424186ad019a) (w 0x6341e940298052 0x21d403d87ba8173 0x34e014863b1182 0x8740cac047100d)) (q (w 0x21d4069863b1182 0xebe014824d0cd2 0x1f621dbc7b51119 0xedc44f888d0686) (w 0x230431d80d3075e 0x93433486a310ea 0x27424340298052 0xebe25d83f681a7)))) (q (q (q (w 0xede1b980e31085 0xc6a1e9c1790e7d 0x5d2191c4470646 0x4ec0b843f78062) (w 0x34e04c80d282e3 0x1c2a216c2fb1149 0x13142474447849a 0x119e12687be889f)) (q (w 0xc42238c06b090d 0x13ec12e44a38a3a 0xe1c22684328977 0x20aa266c54901f6) (w 0x114423044d9826e 0xfee2b183fa88a3 0x14662fc844b0bf5 0x178a297c7050085))) (q (q (w 0x14f40d3454783e6 0x123425580a28ac7 0x12ae02581748147 0xc408581750085) (w 0x1742b145ad82f2 0x12c3e0456381ee 0x1a960bf82628c47 0x6e411fc4bd047d)) (q (w 0x1c160f7848e897b 0x16e2385c0370145 0x1cfe3e185ab05ee 0x5ca28fc3530a3d) (w 0x7cc2e24753830e 0x62c08981748eb3 0x1de63bc86c88f23 0xdb23d8c1f30b49))))) (q (q (q (q (w 0x20e430c436d87ba 0x1eee357835e87bb 0x97a1adc35b0a25 0x46c0da47bf846a) (w 0x18040f988428237 0x11bc163884c836b 0xafc19f446b88d6 0xd4440786350eca)) (q (w 0x1f0e200815a8f83 0x20a3ecc0a10c99 0x12a4036406380c6 0x7ec0d5889a80db) (w 0x12a60ce84ee8107 0x1fa607280e70b39 0x201e34b83e90d31 0x2042415c1f30ca1))) (q (q (w 0x1a1c389481183e6 0x1ad2419c62d0d86 0x202a41cc6db06a6 0x1fb240bc27b102e) (w 0xa9c1a047ed86aa 0x57408442a7813e 0x19cc3f685e482bb 0x20ee24186d68fdb)) (q (w 0x13de33884f70ce9 0x210e33c82530c31 0x170206ec0dd0ff5 0x1b14084484d81c6) (w 0x172c17c859a90b7 0x16cc084485f8702 0x217c1a985da90e7 0x172c17b85d690eb)))) (q (q (q (w 0x3842e048958702 0xad40a5489b8b36 0x229600587e08297 0x173a3e5c7cb03d1) (w 0x210c35c487590ea 0x19e405086b89087 0xa5e14b82ee918b 0x46a464c0111109)) (q (w 0x22843a1411b81fe 0x662467c6dd0dae 0xbfc2fb419986ba 0x93410948d18b3a) (w 0x85612682148427 0x84210bc24d042d 0xdd41714211849a 0x3761b980dc85c7))) (q (q (w 0x20ba153c377054d 0xe6c42543738352 0xebe1cd83ae86ef 0x1eea1fcc39b07f1) (w 0xe6c1fd47bb8cfe 0x2066126881887f7 0x66a2b2c24f0ac9 0x9342c5419b81ee)) (q (w 0x6d638d81b48b17 0x20823b6c24d0ed9 0x9441db437586ea 0xdbe1b7851e876f) (w 0xae228fc8cf0da1 0xb3c18e832104e6 0xae603f87d284e7 0x221218ec1130ec1)))))))) (q (q (q (q (q (q (q (w 0x44374321823e 0x1d86065888c8003 0x1b6a410c27b1091 0xfcc3eb482f870a) (w 0xb5409888c88faf 0x84a098c3470ad2 0x10440143478122 0x21260d783229007)) (q (w 0x1142425c32b0051 0x38c2ee486f917a 0x38c30345dd81ca 0x22f61b48348910b) (w 0x20c2464c0e30c21 0x3a444548d380b6 0x3dc07c84369117 0x235e241867891ab))) (q (q (w 0x135a352c1f90d49 0x39c2cd48d983f2 0x184c1ba860691b7 0x237e1c2889691bb) (w 0x1cba307c0e30c1d 0x47412d48e1835e 0x5dc099879c84b7 0x136408d48e382ea)) (q (w 0xdfe2a1837e8237 0x197a26cc0731005 0x5cc021454383e6 0x1ae2401c0cd02f2) (w 0x239636d869d06ea 0x1c020dac0cd0369 0x7cc12f4701801e 0x181c3ba861291cf)))) (q (q (q (w 0xd42de48e98c16 0x23b611781b491d7 0x1bfa477c0e70b6d 0x38c30546ff849a) (w 0x23ce071861291e3 0x23d630580db0bd9 0x171c073887b0b4d 0x23e6074878491ef)) (q (w 0x1552020c04110a1 0x33440783b70eba 0x7d408681dc8aab 0x1a3c17b86b690a3) (w 0x33410488b091f7 0x181c17b86149163 0x23fe0fb848e91fb 0x14ba480c0e50bed))) (q (q (w 0x7b40f3452f819a 0x1d84460490382f2 0x1e760d6879c920b 0x882483c0870a19) (w 0x15423cec2230f3a 0x242e0c789098242 0x23de07188f70c05 0x1ce2486c0a50f01)) (q (w 0x201c1eb490f8522 0xef2403c69d0d2e 0x10a488c2910242 0x5e43c54043819a) (w 0x15ee0f9857a9227 0x1802489c91304c5 0x3342a7491581c6 0x203640686128a9f))))) (q (q (q (q (w 0x31a061c0cd0185 0x33406240c7819a 0x32606680c8818b 0xcf219fc0cd067d) (w 0x33419d433d819a 0xe0606683808677 0xb921a0c0cd0681 0x33417342e5819a)) (q (w 0xba606682e885cf 0x1fda384c0cd0e11 0x3343fd47f7819a 0x141e06685068ff7) (w 0x164a240c0cd0901 0x3344074593819a 0x165e0668596901f 0x1ffa2cac0cd0b29))) (q (q (w 0x33440c47ff819a 0x166606685989033 0x111a19bc0cd066d 0x33429d4447819a) (w 0x1dde06687768a77 0x20021fac0cd07e9 0x33431a4801819a 0x164606685908c6b)) (q (w 0x13ba2c4c0cd0b11 0x3342b244ef819a 0x1636066858c8acb 0x1f022d6c0cd0b59) (w 0x3342c547c1819a 0x217e066885e8b17 0x12a244ac0cd1129 0x33443a44a9819a)))) (q (q (q (w 0x336066870690eb 0x165a0f0c1e11155 0x5d402147078a72 0x245e01a80c69157) (w 0x190a173c82105cd 0xd441c048218102 0xd3c3e3491985ea 0x246e04880c48f8f)) (q (w 0x1422451c0a91145 0x3ac068405f80be 0x21ec2dd40d1814a 0x38c30b85d901ce) (w 0xbae175869a8a13 0x32448ec49f0b2d 0x247e01e86488193 0x12ea490c22f0b15))) (q (q (w 0x7ec3c144bb900a 0x97c09384008f07 0xae4395492384c6 0x140628082f08573) (w 0xef2395c2270f8d 0x14d41a043bd823e 0x1f1e02680428a6b 0x10a492c19d0ce9)) (q (w 0x11d40214927831e 0x28429a82529253 0x24ae10285928a6b 0x1652496c1491225) (w 0x1dec39a492f8ef6 0x1d4a39ac595119a 0x15b44074147828e 0x1d4e3c684808adb)))))) (q (q (q (q (q (w 0x16523bdc92d0085 0x1be4062478d8fba 0x1f762ad85948df3 0x204e1f488051025) (w 0x1242498c2ff0701 0x48445344918372 0xf1e09583c69267 0x1e3249ac5270b2d)) (q (w 0x234062478d8542 0x24de1a98634811b 0x1e3a49cc2a10681 0x31410a8021027a) (w 0x203c3a78597093e 0xd7431a478f849a 0x164622585909277 0x97c0bd817f11fd))) (q (q (w 0x36c27c48ff84c2 0x216a06dc0bd1182 0x72c0b787b502ca 0x23043b086a88397) (w 0x12bc38e83788f6b 0x72c0bc826309f6 0x1a640f687b502de 0x11c30a80df0096)) (q (w 0x474471803d0b72 0x72e36287190352 0x10cc0e182c307f5 0x97c1eb83db08c6) (w 0x156c0bd88cf070a 0x233436882050a0a 0x4942c984810b2a 0x1b5c1c9889f037e)))) (q (q (q (w 0x72c09d8149028a 0x11c2dc861501be 0x1b1431688e3007a 0x6a40c987b50dba) (w 0x4743f0871903da 0x175a0e5c11d03d6 0x203a0e5c1cb00ea 0x1f741ed471d9182)) (q (w 0x1f7646088cc8f6b 0x230433588f50e45 0x1adc05086748e47 0x55e0ab804290b7) (w 0x2062467c2cb075d 0x1d5437f48f5833a 0xf5434247558eda 0x21a249ec26704d6))) (q (q (w 0xb54355493f8452 0x250e11480fa9283 0x123a4a0c0691281 0x30423882130452) (w 0x141c0698704928b 0x12840cd89450b32 0x82c12f419b8902 0x82e093812903b2)) (q (w 0x50a382c2550e35 0x120c36e414389a6 0x22ae0bc88aa928b 0x251e1d283a308f9) (w 0x5bc4a4c1890211 0x191a0d4c1a90172 0x5241f141cb8396 0x94e48e82528c8f))))) (q (q (q (q (w 0x32605e87050191 0x18cc03d86430c75 0x18ce12786390e36 0x18e612780670e35) (w 0x1c1631c807b0e35 0x7ac09981c50211 0x223408e81750f72 0x1ee6126866f009a)) (q (w 0x229c1a1821d1121 0x1ee405280f1023a 0x18e4382876301aa 0x3c6319871b009a) (w 0x1cc40a682b50161 0x1343b1811d02ee 0x3ac0c380510f9e 0x220403d804d01aa))) (q (q (w 0x18cc38d804d01e2 0x1e8c33340518c72 0x1443198639049a 0x1c6c023871b01ae) (w 0x1c6c31c807b0c66 0x14405e88c080a3 0xbc416682ee80a3 0xb36028804281e3)) (q (w 0x18ce2cc872509dd 0x6bc028887d0085 0x108c3bf46398d1a 0xa3c3f083bb0016) (w 0x4c3f044238246 0x4740214705802a 0x1f8400589288e4b 0x108c0c2838f0e4a)))) (q (q (q (w 0x108e02884830c72 0x1cbc1dd82a30799 0xd1423b881e8547 0xe3c3f584430e82) (w 0x18e641381af0576 0x89405782490909 0x13d419183df0e3e 0x3c417882a30c72)) (q (w 0x20403d800b05de 0x3c638281af0022 0x3c40d7872503d5 0xa8e00688a481e3) (w 0x1c943f080750b95 0x3c6211805101e2 0x1e2a211c7150b29 0x40c0d946398436))) (q (q (w 0x652081c1630816 0x12c02140ab8156 0x656124847a82c7 0x13e20d9c24d1235) (w 0x934066440b849a 0xd9e07a8366819b 0x7821e3c399078d 0x40c20441e1843a)) (q (w 0x102638d88e88207 0x23202fc26900bd 0x3cc491408d84aa 0x946128855484ab) (w 0x227223dc04b1185 0xa5a121c2470486 0x1ce431181350096 0x7cc300428f851e))))))) (q (q (q (q (q (q (w 0xfde0bc83f6852f 0xfc227cc06b034d 0x23ac30c42338466 0x1a3c050866687e3) (w 0x28449c45558c0e 0x1c9609688288e37 0x130e26183dd0c69 0x38607082f90c69)) (q (w 0x1932397c1830e69 0x15042cb473183e6 0x7cc37f4763912a 0x18540c1859e8f73) (w 0xc7409985828b3f 0x8f433c431d8226 0x2ea3b5c76b0bca 0x6344a440b38166))) (q (q (w 0x8bc0ce86e08177 0x19d210ac215042e 0x53c1b3421785ee 0x84c10880250f9f) (w 0x1fae03f88ae8427 0x1e7a40fc3ff0051 0xaa414c1870316 0x1972015c03d0032)) (q (w 0x32c46047a98f52 0x1c1e38383749103 0x212448c2a105c9 0x17920e6c089039a) (w 0x22cc33580931172 0x227611685e8912b 0x1952452c0df0b49 0xb6c16647d98fb2)))) (q (q (q (w 0x22be16983ac859b 0x93444088270bc9 0xafc16383d49103 0x22ce18b832a857f) (w 0xdfe1c6828706fd 0x19c245cc0e50b7d 0x1972474c673070a 0x54280447f88fe)) (q (w 0x136026817711d7 0x246e2dc80df0c29 0xd02452c8a50c01 0x96c021491d8142) (w 0x227a491c2db00a2 0xe840f481eb026e 0x227c0fd81e2826f 0x1440b1492982ba))) (q (q (w 0x2c244416385b6 0x1bbe14686ee8913 0xb32031c1fb00c5 0x1f4c0f441bd837a) (w 0x6240b741fb80f2 0xb323e9c11d028a 0x21ec45c4949808a 0x17a23f4c5dd0fd2)) (q (w 0xbcc17b88d10806 0xc438444038bee 0x252e3b587529173 0xdba07fc0ff0fa9) (w 0xa23eac75308ba 0x10941dc494d9036 0x4840df8175129f 0x164c12a857a92a3))))) (q (q (q (q (w 0x17cc15e85290a26 0xa24459850d04f2 0x17bc2f885bf00ee 0x151c1be85e70bbe) (w 0x8ec0c285e30f7a 0xa43f482370ed6 0x1ef212ac4830bf6 0x1fa412a87d51102)) (q (w 0xa440d83190bda 0x22c212ac4830bf6 0x1d40f485e5023a 0x7b42df8547104e) (w 0x14c0b0802e8fab 0x5e40c188030b3a 0xdf412f825d01b2 0x17dc3ea800d000e))) (q (q (w 0xf42f0400784aa 0x97445581830b3a 0x9542fb800706fa 0x2ac42440078faa) (w 0x1ef444085e50bc2 0x238a006c24d1182 0x61441382a3066a 0x4642df402f823a)) (q (w 0x17c40ba817702ba 0x60c24e40ab823a 0x7b42ce88d10233 0x1fa40558883007a) (w 0xf04017876b066a 0x17dc2f888c70be6 0x1e006800704aa 0x167446883c10231)))) (q (q (q (w 0x17dc0df803d0be6 0x100c2f5402f8fd2 0xf043f48547093a 0x15ec2c940ab8bee) (w 0xf0405588ab0216 0x151c01785e30bee 0x2ae12a800d000e 0x17cc08cc121060d)) (q (w 0x3412a802f0156 0x462003c0070a8e 0x1c021402f837e 0x4e41e64007801a) (w 0x14197400d8532 0x7a42a340058012 0x142f5400983da 0x2ae3808028800b))) (q (q (w 0x127419780151155 0xa420187e900ee 0x2ac1e0840f0b7e 0x16fc43880288157) (w 0x46405585f28233 0x46608e85e08157 0x16fc2a380750012 0x1c1443140ab8156)) (q (w 0x17943de88c10bc2 0x2ac0028139849a 0x243f0894a8157 0x1fa400281390906) (w 0x46608c80ab0bee 0x46608c80750b7d 0xc642f682070a9d 0x22c4a6830d0052)))))) (q (q (q (q (q (w 0x2ac2fb81390906 0x1e4c4a54161800a 0x1409c84830ea6 0x2ac2fb81190a8e) (w 0x212a002c1610fd2 0x160038005087e 0x16fc003c0770051 0x24143de4005800a)) (q (w 0x17840ba8179093a 0x1dc1e082f70012 0xd0c0fd40ab8bd2 0x211c2c841198f7a) (w 0x5e42be843b08c2 0x2334402823b046e 0x146400481190ea6 0x2ac2fb84830bf6))) (q (q (w 0x143400a828d0be6 0xa403b832f0e02 0x17e42f385df0b7e 0x117c3eb4005800a) (w 0x12004c1f703f2 0x1cf406b40058fd2 0x1ec055c047023a 0x4e644688c08233)) (q (w 0x1e3a0b0c0750fe1 0x1640ea86570c9e 0x16640bf81b701ea 0x14ec3a9858b09de) (w 0x16da0c2c22f049a 0x1ec46041bf8306 0x1c940e2815c840f 0x1e8a12ac88d03d6)))) (q (q (q (w 0x35c4608207008e 0x19c10388c1008e 0x95206bc24f1182 0x35c2e3416982d2) (w 0xe2c3944207849a 0x35e46080d7040e 0x14bc460888304dd 0x18ea103c0d70686)) (q (w 0xa7212ac30d0f96 0x95419e833b012a 0xbe41c0853f0a66 0x81c06c80ed0b46) (w 0x2304028834300e2 0xd5c30d863f0a5e 0x35c2e180d70bc2 0x14bc097863a80e3))) (q (q (w 0x35c3998071014a 0x225c31540719182 0x30a04ac0f501f2 0x1c7a06bc24d01a6) (w 0x3e41eb40ed8492 0x46433040f981ea 0x19dc460824f0c92 0xda40474119849a)) (q (w 0x166402d8340811f 0x4be2cb85390136 0x24ec3a984ad016d 0x1cba103c35d0b2e) (w 0x192212ac2ff0232 0x5e4484425d851e 0xbdc12a85bb0e6a 0x142408c825d0d36))))) (q (q (q (q (w 0x159212ec6dd0c92 0x18bc1e081f310de 0x464402857d0d8e 0x18bc12b886e84df) (w 0xb1c25b42998d8e 0x98c20d841f03f2 0x18bc11582290532 0x19da163c1190d8e)) (q (w 0x19241e082c7115a 0x13ec2b3857d079e 0x118c2848119100a 0x9741c886d30dba) (w 0xc1e47c8648858f 0x11d219ac4690b19 0x176219dc0110016 0x7cc330833d80ea))) (q (q (w 0x4640438179119a 0x19821a1c5090c92 0x5e40f681f303ce 0x192408c853b0ea6) (w 0xdf633b86e1045e 0x1a403780c70c2d 0xdc29e406f8232 0x76434d81b9034e)) (q (w 0x31403585ad1282 0x10e4344862f0b32 0xe2e08c848109d6 0x1b82201c2f71275) (w 0x10fe490841b8906 0x233225bc40d083d 0x9bc14c81a503f2 0x185c0618059081a)))) (q (q (q (w 0x15fc24f85d9060e 0x165c11582290de6 0x1b1c2c585931032 0x1b4c49082090232) (w 0x1e0a0d2c43f0dba 0x7143ad426f83fa 0x3ac41b86aa887f 0xdc09784948a33)) (q (w 0x165429282a11122 0x1dbc369452f8a26 0x164c2c086ab0516 0x18d41a8852f0d36) (w 0x1a2436381190a12 0x42c280827b0c5e 0x14bc34d833302ea 0x17e428c86170db2))) (q (q (w 0x142431a835106aa 0x18bc34486c70232 0x14bc34d80450c92 0x1b1c344862f0db2) (w 0x146430b83510c92 0x46431a83550bf2 0x9740d2428b8a12 0x1ecc09d86770142)) (q (w 0x1924284804502e6 0x284163858a834b 0x192409d81490cee 0x31419c872c858f) (w 0x1a6c16381730062 0x146430b828b034a 0x127c2ca85250c92 0xd4c370840f0b2e)))))))))) (w 0x46431a83550bf2 0x1a58a12 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425616602537183590800834570),(2,1277980),(3,1253527),(4,7708226811039760817526281473564706),(6,16108036233),(13,1139545412208287850),(20,214),(21,53199193202680189032800401),(23,131956899332271),(29,87421443293329),(31,114363102445713),(32,968370137890807953),(33,1425470),(38,8634058125026035843231),(40,639039),(47,3689722655294705852426),(49,55315034689386229911437448),(51,12215115830),(54,215507903111186),(55,86447125015711425180729358),(56,8389353535),(65,1094492919233421465),(67,11812593815),(70,8296213649545309759541139105619982),(71,1139531115805499549),(74,1630431714076123171),(81,222849156487367541195838472202),(85,842273747377578134),(89,544759510679549847462653173908),(91,3166841946425881851614106844371096164492353562),(92,1085468127255675049),(93,1085492866602901679),(95,1094495120404373705),(97,10551816850933027127318),(98,10551816850933027127310),(99,10551816850933027094542),(100,247715023680618510),(101,118209916428351),(102,409860003831472150),(103,118210789040281),(104,842260552030011537),(105,14351864159359312584731),(107,963203791195364248659031220246),(109,1441184320109928477),(110,1288061931101593622),(112,414374600588386321),(118,9335146978823103660189),(120,133603213631566),(124,199018853261347),(125,14905419600110310195234),(126,513465338672283675),(127,131953543487632),(129,73148867591322213893497014),(135,161631833489447),(136,161635054714919),(140,16241279039),(141,8929264587446643253417),(151,3357640721874572009491),(152,1080990919330291919),(155,8597025012095827361942),(156,101167352111167),(160,1342104577746755594),(161,1819512526527094794),(163,1058442131310518414),(165,8670987648569691291822),(171,1058448728715903038),(173,1837537374155546690),(174,1026919682966642856),(175,842269349196808334),(176,1089973376687399065),(177,1695887),(179,1914089222441812010),(180,68915524023598193443070102),(184,792729752825872427),(194,450647957179610338971116322833),(200,15089733922307694649371),(202,1139531114798792861),(204,14020088509202183315485),(205,1115127104774112050517557689388554705292091402),(208,13651113095329265180691),(209,11289668611578937106450),(210,73146505993683636547444816),(211,11289920815357093109778),(212,596756014607177867081553363110),(217,10551803340134145040398),(218,819741997626818590),(222,13893034160),(223,1053921485226065969),(227,102816485294234),(228,8966135553749580988598),(229,131953946189936),(230,815239503753166984),(232,1824026575273435202),(240,6899906540717217112215),(242,1040432681274720431),(243,1040432681274704047),(253,118209849516185),(255,936862533759131790),(257,118210855952538),(258,3449203),(259,20771215838526501430868587001634070554),(261,6491138614733418638985928229855264),(263,7505387856700126030729720984199195),(264,1414163272303001642),(265,6368939089060312379133258705018920),(266,94909975088665088936460314),(267,1080966170586767418),(281,14020088509751536082989),(287,2515266397298923014271456770277404),(289,1139535512979595432),(296,68725651243039),(297,3357586677029776121870),(298,1089933789570007057),(301,1053956124741918895),(302,133057014980722),(310,220458792878146),(311,8929057398223344443506),(313,8929278094399113904282),(318,21878128711),(319,21878325319),(321,1026937277300465809),(322,132505044328590),(324,14430052505),(327,131956899176623),(329,8412701699742960402574),(330,128107534688406),(331,100066161795102),(332,7626785211432948978123464444903473),(334,3689758685743743778834),(337,133603213631631),(339,12765628834200420605963),(340,101167352119471),(341,12175328513094859710474),(342,7464233777429623068103407508783170),(347,8670987648019868377263),(348,118209849516191),(351,1630361895557537869),(356,1441220604396478496),(358,1695918),(359,1053962723422486682),(360,1135036313881764015),(361,54980816502855),(362,127008023109782),(364,623994928667413969166757707983),(369,12322906976431257542726),(370,1504246261309063182),(371,12323393359143632035854),(372,1504245711217672206),(373,8929160991461878939726),(385,13355924648406880313355),(386,14430101663),(387,1089958531535413362),(388,1040432681274695830),(392,185823505571858),(393,1044962121573015718),(398,8966176068551893704873),(400,8855477611151603654824),(401,1094498968896454834),(410,4612176961918223122464),(411,1504253408134668358),(413,129205167054999),(414,133053189120114),(415,1558296054712582170),(416,1558295504352788506),(417,16241582194),(419,11584825526706189361181),(422,120410617364555),(429,1837523629790216221),(431,37480390175752494795735068),(432,1139536064883155144),(433,1026942225773822109),(434,9335079442422691348680),(435,32040223802813787805122570),(437,1139536064882999453),(438,130305953980587),(439,563013731203137596),(440,1585329197416046624),(441,8966135536155247419546),(442,12765628834750780792858),(443,4132561623149540032556),(444,86441110967250403264249873),(446,9298249011265513865248),(447,1094503917571203273),(448,193520221159456),(451,194620672491619),(452,8670956117324985655441),(453,329431714950192463110950629619639754416154),(455,15705358563),(456,16242229475),(457,16242262243),(468,13652112894998512156762),(471,277331515939561726010775109666),(474,133056142303399),(475,4026990623),(478,1040455772025577647),(482,1630361895557636173),(483,33853797224860848480419874),(484,1085494518957662409),(485,1085494517078286505),(486,131957033337000),(489,1441249195926708280),(494,1135026963468754974),(504,9297870661063897899023),(505,37783101318046466825322530),(506,4612194984016132833342),(507,96218407903247),(508,4575283480919710122028),(509,307042983687456028022492430370),(510,1139532214310420634),(511,16309248215),(512,15089999657227509891106),(513,4612194968620151078941),(514,1139539913509036205),(515,73451099037217024275710150),(516,70730204155700334916419614),(517,1441184320109936669),(518,1089997561312190569),(525,133057081213042),(528,94911671576630870917136428),(529,2940990),(534,34155844117755873286561826),(536,1693422187086413880),(540,3547423),(541,596740296283793281060790796320),(542,16443400371),(543,8523229028602338467990),(544,1099011914909573335),(547,3383355),(551,10884029392041627942946),(552,113652751979875015265288244),(553,127008023134415),(554,1693410638590050357),(555,13356005721448725102666),(556,1135040711928217778),(563,11585073225236054728730),(565,7707625169460437423101979533123650),(568,117570471175457090184601610),(569,113813011087511),(570,1058448728514674830),(573,113811266068649),(575,8634112154473641828406),(576,3539006),(579,1751936541212688394),(580,13960339607),(581,1769950939722170378),(582,1787965338231652362),(583,14315123789751604543522),(584,2312442301262406305528384630046738),(585,1823994135250616330),(586,1842008533760098314),(587,15089887040847405711394),(588,1666400589322141778),(589,3449143),(590,34155991687202664580775968),(591,3514655),(592,3547451),(593,222657145102354),(596,517946946456313882),(597,113811266068646),(598,3514653),(599,3383583),(601,2547999),(602,117659825176744),(603,111230104664568153537904688),(604,14499591230488700059682),(605,34088887451696),(606,2515266397298923009767857142906908),(607,216060746367042),(608,3187043),(609,76170370235879774339989534),(610,3186983),(613,252569993410476455371309637666),(614,67133518563449852033142546417290903586),(615,1089973926376063130),(616,15503909023),(618,3350827),(619,277328793864097631546246447120),(620,968370137823649937),(621,3186995),(624,3350835),(625,3383607),(627,37783211921947516931080224),(629,3547447),(630,3383611),(631,32989308665882),(632,1094498968359354550),(633,1040455771086053551),(634,1058466322848465038),(635,113647882516860699668856888),(636,757653760568581784290281644055),(639,1697891148406128672),(640,1053962173465280654),(642,3547457),(643,279253966913945622),(644,16241279009),(645,3187015),(646,15503909014),(647,3219787),(648,222657816133698),(649,224307083575362),(650,3285329),(653,1135020363647705166),(654,3318099),(655,916151800327122249307646722098),(657,1616854393935183942),(658,3481935),(659,3514703),(660,31738103136473059057565730),(661,1711436585663037499),(666,27506087995559712257204238),(668,3514715),(669,68723436552224),(672,3514721),(673,131953610063929),(674,1139531114798727325),(675,100066027577372),(678,1302679),(679,414381199000584218),(680,96768768655505),(681,2941275),(682,8043708259925788049435),(683,1094498968963571890),(684,3416427),(685,3481963),(687,1089998118048161993),(688,14429085719),(689,34456821090472030252523530),(690,3691380768),(692,1040455773166624934),(693,96218677321870),(694,522480784197009458),(695,118211393175694),(696,3416435),(697,11437499272096421175334),(703,3449209),(704,3449191),(705,1094477526137757862),(706,120960976576539),(708,563013181514432572),(709,32989308600346),(710,34088887386144),(711,3383667),(712,563013182588420158),(713,3440702),(714,3473470),(715,3506238),(716,279240771163602966),(719,1080950781651591198),(726,34088149114895),(750,10604478497),(767,1040418382992457758),(775,15369224225),(785,127007485984943),(793,455617245100933824002987909146),(794,50582904094752),(796,851283145722814619),(800,127005808050230),(801,14430101654),(802,1085463728873414798),(803,1062978719843836079),(850,1441185968370745361),(870,9298248983227028275317),(881,1135007172125237302),(882,1089973376687325334),(883,15503909047),(884,1504246261309063238),(885,1504264403250921542),(886,196819561537571),(887,14430101657),(888,6973711533054328791094),(890,10551947470165694996502),(891,1589804757080735776),(892,18740416455553384058142734),(893,102816283074587),(894,1666430276807319634),(895,1441220604195176480),(896,1761423),(897,14430109903),(898,133604018970807),(899,3948017612972643303450),(900,279240771163570190),(901,14955417426364607916704153666395979791),(902,1612350795918622790),(903,1441220604195110944),(904,16309330098),(905,30225949692731098881392674),(906,3481959),(907,213311967297602),(908,101167352111254),(909,104576031409769848825667615),(910,3408030),(911,1094478076094898346),(912,1080949679992578107),(913,96722109187342873920225336),(915,108205613165563492789141574),(917,14020520895449146466411),(918,1504264403250921486),(919,508950742518988817),(920,102266795671609),(922,508950742519119904),(923,15200626067479189651488),(924,127558852591791),(925,968374535870169230),(927,131955220938833),(928,9298253512116429856951),(929,13651113095330943262770),(930,2629947),(931,4611951761595084128287),(932,1044962122311065775),(933,1139513522008596634),(934,7600896314770914394139),(935,3416379),(936,1139531116141191322),(937,34088887451680),(938,37783174879837282938126358),(939,1058449279075868826),(940,12215058489),(941,1040432131183337622),(942,3416445),(943,1135006073687965820),(944,968374536943951935),(945,8855364980472881332256),(946,3416411),(947,1044962120432017583),(948,1040432130981970062),(949,138550948626493),(950,11437499272096421175318),(952,8855274911783164182555),(953,8633787858466026315806),(954,3948017612972844769342),(955,68723436568618),(956,15369650290),(957,11806974655895043506208),(958,2435231450700189941770),(959,127007553347726),(960,968361341596418201),(962,96218006151321),(963,3039543),(964,102816753819802),(965,11812593834),(966,3984978655114472964138),(968,824254950418817166),(970,1134993975368638494),(971,1666400589322010674),(972,1053944579131490446),(973,102816149790893),(974,73450656103665879947215002),(975,810742502202261534),(976,100617260753049),(978,1085492868750647503),(979,819754099772031039),(980,96722699465110240505495584),(981,1139543212648317098),(982,102816753819818),(983,96218408665131),(984,100065222270992),(986,481939041164967978),(987,13651108582383788974135),(988,1441220604195168288),(989,8043338913624489558044),(991,11806195461140892614685),(992,409869901449396250),(993,37782621630642956943032354),(994,1085463728604979342),(995,113810124955710),(996,13577366650333239574576),(998,127008761053359),(999,32040223802816536584192010),(1000,96768768680081),(1001,1085470326815842477),(1004,8043618185727237677083),(1005,23576488605835282576695306),(1006,86865177083936),(1007,1761447),(1008,1094477526070509718),(1009,1094477526070542490),(1010,12064621012759039246370),(1011,133605361377430),(1013,118209782145054),(1014,856725236208822013031818412063),(1015,3506207),(1016,1089973376687399062),(1017,562999986703908926),(1018,8634067138824709456076),(1019,16926990841650492131688462),(1020,11806479191216153165853),(1021,10551803340134145040406),(1022,68916704768358342830153928),(1023,12323893270796965634122),(1024,522480785270915134),(1026,3383358),(1027,896344759624742151614636867626),(1028,12214255646),(1029,1657386792527921231),(1030,8634058098081557733406),(1031,3407934),(1032,819754099772031033),(1033,4612208498113751007292),(1034,15571149026),(1035,111229698818183583326920775),(1036,32438948806682),(1038,161635054788647),(1039,1990875),(1040,14430101687),(1041,13356171447),(1042,1657386792527913040),(1043,133603213639863),(1044,6641625099887354978334),(1045,113261912113209),(1046,127008761307311),(1047,9298212923639857995875),(1048,513465338672283666),(1049,8854941600323782148136),(1050,9003105606939157643476),(1051,118208238706833),(1052,1135035763588415581),(1053,139103925305450),(1054,13893189713),(1055,8707921672962785788108),(1056,170427993702438),(1057,708177872841491411418101317646),(1058,14430101585),(1060,8966135553199758074039),(1062,10604445729),(1063,1040428282691272873),(1064,11437445230550092947478),(1065,100616052662414),(1066,103366642786331),(1067,7383693401798483610300883088785451),(1068,98967724851368),(1069,8855419042361449373723),(1070,8412701696994047139994),(1071,12987435652987310800928),(1072,9335115471769533120691),(1074,1711436585595797564),(1075,792729752825061391),(1076,15089945614031377539106),(1077,1612345298024587305),(1078,113810125045910),(1080,15503909017),(1081,810742502202146832),(1082,106394770266998495654314016),(1083,10604380193),(1084,1080977172481056822),(1085,10671562897),(1086,118209782366383),(1087,13208386729564038815782),(1089,12349530255),(1090,113260301500449),(1091,1135033558256984169),(1092,936862535235526801),(1093,824246153520562329),(1094,101167352111263),(1095,1053968764226060393),(1097,138552827355251),(1098,8043618172539943247899),(1099,13355924648408021327914),(1100,129205167063215),(1101,86871620321313),(1102,927827290380279867),(1103,8412557571359201657000),(1104,1135040163111411824),(1105,68916852234211894783967389),(1106,819742003264143393),(1107,113811198918822),(1108,8375664084311025746090),(1109,91268995072049),(1111,108202698242202386500796492),(1113,133605092925590),(1114,8486484121854260568154),(1115,96768767647783),(1116,644048833722179606),(1117,1035926881885814886),(1118,1139531116342124698),(1119,747680011046158407),(1120,1294399),(1121,96768768680078),(1122,9298140900131283918875),(1123,1080990919330029743),(1124,126454441230369),(1125,307044495029364646621689028642),(1126,34088618950688),(1127,277331515939638287204440408098),(1129,513465338672283671),(1130,203417369329699),(1131,132503634411578),(1132,277328794048578585831271579664),(1133,10201727009),(1134,856725236946700783730016108570),(1135,109412029908202684592807978),(1136,8966158060200966676649),(1138,856730678146176996341057290266),(1139,1441185969646002208),(1140,8634112156672665083962),(1141,1053962173465026702),(1142,6715326480294837747742),(1143,128652524994593),(1144,119857371365409),(1145,128653464518689),(1146,517946396431958042),(1147,12482723873),(1148,96217939026073),(1149,1080983771161509969),(1150,1080977170870444062),(1151,960738188240652334562134982673),(1152,131951865233441),(1153,1040432130981044273),(1155,127008022855855),(1156,127005405601937),(1157,132506654728337),(1158,968376734893449369),(1159,127558852731055),(1160,127008761372847),(1161,11806704430571552440352),(1162,100066161770529),(1163,86441110967250403264217105),(1164,1585317101915709472),(1165,1080950781652107297),(1166,12765556771658043711519),(1167,133050638917746),(1169,128656753508535),(1170,8855274888140710928435),(1171,132503030603838),(1172,37886791143605540932545076570524688534),(1173,3039294),(1174,96722736381154319212675104),(1175,3022910),(1176,1585329197415661585),(1177,127007485976746),(1178,2744382),(1179,562999986569592864),(1180,12765628834200420999194),(1181,562993938047434781),(1182,199027308986435),(1183,123616834470149993273892898),(1185,122105197404644304371384354),(1186,139104462192752),(1187,139103590645948),(1188,13892722831),(1190,210),(1191,1085494518957351078),(1192,132506655146159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457739,get4 s2457739 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457739 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6942dd850904a9 0xb84037832e834b 0x14241e883ad04f6 0x9ec1a1832e80df) (w 0x1034405806f0dd6 0x159c2c985810da6 0x127c2ca8525100a 0x4642ec86ab0b2e)) (q (w 0x1aac36c8649120e 0x3ec0fb87be80df 0x6041f5851106be 0x12dc206841902fa) (w 0x1aac037869b0262 0x13ec36386890c5e 0x46431a88050ace 0xe4c0d2840f0a12))) (q (q (w 0x1d4a037c4630db2 0x21a420088130382 0x4ac344863502b6 0x20142b387c907ea) (w 0x142436c806f0dc2 0x1be31786c70232 0x226407d82310ced 0x4ac209846d02aa)) (q (w 0x69632486c70c5e 0x159c28483350839 0x7063708119100a 0x161c0e0845b0349) (w 0x1a240e8806f100a 0x1b1c28481190c6a 0x226433b41a58dc2 0x14243a981b70842)))) (q (q (q (w 0xf3c08c880f0e9e 0x11a40ac88690c92 0x134c0d28419083e 0x1a2431781d102b6) (w 0x18d440285670d8e 0x1b8403785090232 0xab412e86d2834b 0x20142b386c70d12)) (q (w 0x118c1e7840f0232 0x46431a806f034a 0x1bfc33b406f8a12 0x14243248119125a) (w 0x7cc1548660834b 0x6de32481a503da 0x6da0d2c1f30349 0x106c08c880509f6))) (q (q (w 0x25120dbc06f0dba 0x1f34324406f80de 0x8c60f987528383 0x1e40f442558802) (w 0x1d4c33081ed0226 0x18bc092840104aa 0x142432481190d8e 0x1e6c44f41138d56)) (q (w 0x49603c87f10f42 0x43437f84f903b1 0xb2412a81f310a2 0x126c28486c70c5e) (w 0x46440284fb0b26 0x1b4c08981250cc2 0xc1c26f86170382 0x1aac2ec81d102b6))))) (q (q (q (q (w 0x1bc370893b0bf2 0x1b1c34481b70726 0x46431a86490d92 0x7b40fd406f8a12) (w 0x5e42b288cd0cc2 0x4642ec86ab00de 0x1c64330406f8a12 0x23340f686490aca)) (q (w 0x44e1a185090232 0x208c3cd826f0bb1 0x44c0bc8649065e 0x1fc2092c6ab0686) (w 0x4960928649067a 0x105c22a84170531 0x7cc12f84830dba 0x15fc28481250cc2))) (q (q (w 0x46440284fb0b26 0x496231811300de 0xbcc13d82dd05d5 0x70c38941b78536) (w 0x15fc12f846102aa 0x70640284fb0b26 0xbfc34d88890b75 0x7ee179864905ee)) (q (w 0x1a940bd82fd0e25 0x97640284fb0592 0xec442a838b0da5 0x34426b86170256) (w 0x19dc113815500d2 0x1bfc12f81dd0bf2 0x19840f988410ff2 0x247c0ba810b023a)))) (q (q (q (w 0x5e42c985810936 0x13ec1648649081e 0x1b8412e85bb100a 0x14240378113024a) (w 0x18bc34486c70232 0x314010877c84df 0x1ac232885507b2 0x185c230884103ba)) (q (w 0x135c068812b024e 0x19dc11381550686 0x1fe437f825f0bf2 0x18bc0d281f30db2) (w 0x126c2bf86c70d12 0x127c2ca855b0b26 0x13ec28482c90b2e 0x3462dd8119100a))) (q (q (w 0x344330811d0aa1 0x9742dd826f036e 0x1b1c344862f081e 0x1bc28486490232) (w 0x494370811302f2 0x1b64168837c81a3 0x4ec1d883d90da6 0x5cc14d810b076a)) (q (w 0x9ec02282ed02ea 0x105c0fd869b0b76 0x1b7417b82ff082a 0x44c0bc812501a2) (w 0x164c2c085090c92 0xbcc08c85950ab6 0x12c178406f80de 0xeea068c2b5051a)))))) (q (q (q (q (q (w 0x22a2089c135025a 0x834283411982ca 0x87a092c5990ea6 0x47c0b781e50232) (w 0x4b641187668233 0x4ec1a5872b0445 0xfa422b83d70536 0x5ce2258812826b)) (q (w 0x2aa0d2c93505c5 0xb9c48b40ab80fe 0x22dc10841b7806a 0x67427584a10ae6) (w 0x7ee1a8871683bb 0x236c42680410b85 0x1ba020c5cd01b2 0x16142b6426f8aae))) (q (q (w 0x1942145c19d11ea 0x1ed214cc5a5006a 0x1f72163c2a10efa 0xb9e14b82dd8b3e) (w 0xeba175c92f083d 0x223c36b430782b2 0xce62258800866b 0xcf633a870d0ce1)) (q (w 0x4a40ce81ef0425 0x84e18c806e83df 0x1ba0d5c1ab00dd 0x110c03741ad835a) (w 0xd0e222806e8633 0xe4a1bec38d00dd 0x10ac18f438b8856 0x6e00d806e863f)))) (q (q (q (w 0x1ba18bc31700dd 0x10ac1c841af835e 0xe463f0806e871b 0x1ba1c9c42b0abd) (w 0x101c03743b1906a 0x2fe05f806e876b 0x1ba16cc42b05b1 0x10ac37241c98392)) (q (w 0xfae3a0806e87a3 0x1ba1fac45900dd 0x110403743ff87fe 0x103621588a0880f) (w 0x1b3220dc82700dd 0x1c7c037441f8856 0x11062c1806e8843 0x1ba221c4f100dd))) (q (q (w 0x1f9c037437386e6 0xc8e191806e888b 0x147a041c08300dd 0x10ac08d44558856) (w 0x115e3ce806e8237 0x9ca22cc7e300dd 0x10ac08142738856 0x3c6078806e8207)) (q (w 0x1ba232c42b099d 0x1c4403742a38546 0x12de382806e88d3 0x852267c8e100dd) (w 0x207c03742158856 0xc7618e806e89a7 0x1ba076c0ed00dd 0x10ac3f8437f86fe))))) (q (q (q (q (w 0x586215816089e3 0x1ba215c8b300dd 0x1c8433a406f9092 0x90c23b831889f3) (w 0x1426186894c88ef 0x5d428cc1790ac9 0x35406c80670fbe 0x2ae055804700fa)) (q (w 0xd5e03883570e0d 0x8c228fc213059d 0x1d644664231849e 0x16541c281668a5f) (w 0x14434a869702cf 0x1e3445a83d68a67 0x18f229ec5950ab6 0x1546325804300e2))) (q (q (w 0x24522abc3c110fd 0x19c452455f90f6 0x7fa2afc5c50abe 0x1182022c0450616) (w 0x7620ffc1f309fe 0x94c30041d98222 0x772185c64d0caa 0x201424084fb07a6)) (q (w 0x59a0eec22f049a 0xf0c23043d387d2 0x4143b084b489ff 0x21644608101020e) (w 0x41408381010f4e 0x10a2c1c7530af7 0x101c25a45858af6 0x4040838105080f)))) (q (q (q (w 0x17422cec39f074a 0xc3425a832b00ea 0x22ec36083851002 0x107c2c287490c8e) (w 0x15ec1d183a1073e 0x41c08281010b3a 0xf1c21d81668b3f 0x233409d823b02f2)) (q (w 0x183c489825f0592 0x13ec25a84610156 0x189c2c988050afe 0x15ec08281070202) (w 0x191c360859d081e 0x167420f83a3073e 0x40408388110ebe 0x15ec02181050b3e))) (q (q (w 0x16cc07388cc8877 0x15fe2bd8179031e 0x15ec2d980e70c69 0x21ec307459d85e6) (w 0xbcc2ce89370082 0x15ec1d0857f0852 0x1d7c21d86b106a6 0xe8c08381050202)) (q (w 0x41c08081d31022 0x14244004429820a 0x404082857b083e 0x1d2445d8385020e) (w 0x191c36084290cb2 0x4041d183a1073e 0x15ec0218107020a 0x18d415d883c8853))))))) (q (q (q (q (q (q (w 0x1b0430787750d26 0xc342c286470156 0xd4c21487790762 0xe941cf843b0d62) (w 0x15ec1d1827704ea 0x41c08281010ebe 0x11c307870e8577 0x4ec0b7817702f2)) (q (w 0x15ec402877709f6 0x41c08281010ebe 0x6c408e82bb0cde 0xaec08384690326) (w 0x64c3d086588853 0x16241a787770516 0x15ec2e8836f0d62 0x96c32c443b845e))) (q (q (w 0x10cc186819d0fea 0xf8c36083851002 0x814358843b0276 0x16242c9836f069e) (w 0x9d41cf8429083e 0x19bc117857b0746 0x414080875f0576 0x96e2bd8043020e)) (q (w 0xf8e08381b108d1 0x1d2432c881103ba 0xe7c12d86bd0b0a 0x1d7c15d866f0742) (w 0x120c08381050202 0x1c0441f879883bb 0xe941d8811d1042 0xe7c1d1827704ea)))) (q (q (q (w 0x41c2c2840707c6 0x4141d28101073e 0x9d604084f084b7 0x159413bc42d0c69) (w 0x89c114847d069e 0xe8c1ca83a50b06 0x1b142bd86810c4e 0x404083881103ba)) (q (w 0x21ca15dc10503a6 0x39c307804109b2 0xe5608281070202 0xe5415d82750cb1) (w 0x10c12d866f0d46 0x96e0ee84850af6 0x183c2e8890d0be1 0x1a4a072c25b01ca))) (q (q (w 0x15041b88381108a 0x404055879f0fde 0x1b1412d8105020e 0x204212dc0e503ba) (w 0x1d4c0bc81ed0552 0xd3c4a3822704c2 0x41c08080e504b6 0x15ec40284fb020a)) (q (w 0x15ec02181dd090a 0x4040838105096a 0x406410802881cb 0xc9c082c283007d) (w 0x41e0728029062e 0x229a00dc01b0631 0x6c400d41dd87be 0x77425583cf01fe))))) (q (q (q (q (w 0x39418b87030f4a 0x19ac06b87168037 0xd6433f86250d5e 0x166424f88c506a6) (w 0x6c26186350b2e 0x226c03482db00a2 0xbcc1788011020e 0xa438183270016)) (q (w 0x40400382cd0676 0x3343b686008037 0x1a419d85c70eb2 0x14424084eb0086) (w 0x40400385cf05b6 0x1c426401b8036 0x2c27a40078036 0x1e0148327000e))) (q (q (w 0x6e014832708e5 0x7c0dd805d0001 0x16644008437041e 0x157c32e847f0e12) (w 0x164c102861d0c9e 0xf6a000c80f0ab2 0xd6c49840d78f5e 0x16dc36b80a3092a)) (q (w 0x67c0ce80d70d0a 0x200421b839d01ee 0x164c10288050a7e 0x174a051c80f0ab2) (w 0x28c2ea80d7870a 0x226c3848599003e 0xe2c2b4806900ee 0x10c00082db00a2)))) (q (q (q (w 0x1a416d80510016 0x15a414d8333061a 0x1c1c5801b0022 0x601482130202) (w 0xc5400087a50911 0xc9c08280e50052 0x60728029062a 0x67409d84650c05)) (q (w 0x8142ac843707b6 0x18442c9880f0ee6 0x15a400086010c26 0x6c14d83450022) (w 0xb6c02882130716 0x1c0148101061a 0xc9c00585008003 0x600380290002))) (q (q (w 0x2003c0310a01 0x224c23040018a9a 0x6e07282788023 0x1ff200fc0e506c1) (w 0x39408440a381ca 0x41e0728362820b 0xdaa084c0e50769 0x394149419f81ca)) (q (w 0x6ee07283648363 0x21720eec0e5113d 0x39422b420f81ca 0x98607288a284b7) (w 0xa0a0aec0e502b9 0x3940d4427981ca 0x2ee07280ba8353 0x24a20b4c0e502d1)))))) (q (q (q (q (q (w 0x75c46640e581ca 0x114c00082d48507 0xa4e241868a8003 0x12c31184270efd) (w 0x24b437f86648577 0xbc611788e6859b 0xc5e134826b0f6d 0xc6613482671239)) (q (w 0xce6134826b0671 0x99c3f983ff0cfd 0x19f4241868b04d2 0x120c127868b0672) (w 0xc5e49583168673 0x84c15a80bf0375 0x164c2c0870c817f 0x1a1c0ddc26b04ca))) (q (q (w 0x1a0c16d80510672 0xc5e126831680a3 0x1a1c341824d0375 0x24f20ddc6650672) (w 0x42c018841108ea 0xeb41d982e90dd2 0x16542c085250ab6 0x9ac13382650b26)) (q (w 0xce434386830c6e 0x93c0dd80510cf6 0x1bac499867a80a3 0x93612785968377) (w 0x24ca1a2c1491265 0xd1434287b50276 0x144127826b04ce 0x24ac21b43458c6e)))) (q (q (q (w 0xd1418b866486c3 0x93429386ea862f 0xce434383170cf6 0x18da18bc26704ca) (w 0x14418b837d105a 0xc5c375867a862f 0xce4343826704ca 0x6ea18bc24d0a4e)) (q (w 0xc5c34287b50276 0x994028824d0a4e 0xce4343826b04ce 0x1112028c24f0c6e) (w 0xffc33e41bb80fe 0xc5e0c68174849b 0x1a2c038c0710fe5 0x19fc13482670906))) (q (q (w 0x22a41f54339849a 0x144040864e868b 0x48c1c843638cfa 0x48e028864f06c6) (w 0x48c34185230e19 0x1a1c135826704ca 0x14432780f10672 0x48e1be88c681e3)) (q (w 0x9a413380e30a69 0x3c4332824d0cfe 0xd94024860486cb 0x1c32024c67b0062) (w 0x22c34183410aa6 0x99403f873b05aa 0x193c134826b04ce 0x19fc19c868700a2))))) (q (q (q (q (w 0x12433e867b049a 0x1a0c04082d48093 0xc6429b87150e1a 0x19ec33e80490c0a) (w 0x144327826b04ca 0xce4343824d0cfe 0x1a1a024c0f10cca 0x14dc29283390dd6)) (q (w 0x1994126867f0632 0x99c132804901e2 0x22c39d867c85ab 0x1bac29087650682) (w 0x19fc134826704ca 0xce43438049049a 0x14432782d50c0a 0x19f43c085c885ab))) (q (q (w 0x22c04b86050bce 0x14843b283410632 0x12416a803105d2 0x93433f80f10cca) (w 0x126134826704ca 0x193c31b87610cf9 0x9ac1b0409780a2 0x64c078c04904d2)) (q (w 0x1d6c31b424d812e 0x99421183b285ab 0xb5434142e984d6 0x9340f5810b05d2) (w 0x193c04b867d00fe 0x8b41a3409780a2 0x64c2c08726849b 0x1a0c1b180f10b26)))) (q (q (q (w 0x25c460826b04ca 0xd2216ac0510c9e 0x22e2051c2b30146 0x4ec3ad876900d2) (w 0x99c07887b50326 0x181407188c104d6 0xb54028864f012e 0x245c2d440f18c6e)) (q (w 0xc240f38069031e 0x25c30280e31182 0xace16a80510c9e 0xacc0f682cd0525) (w 0x99c13286eb0d0e 0x25c30280e31182 0x25e07886850c6e 0x19f404b80010cf5))) (q (q (w 0x15d428284390a4a 0x9ac0c984370aee 0x12616a804904d2 0x10e413183f7018d) (w 0x21f433e40978a0a 0x18dc028864f0092 0xdc04f80c48093 0x31e08b831680a3)) (q (w 0x91420d83450085 0x294460842101da 0x60c06f88cc814b 0x3b6186832c81bf) (w 0x3c61d6843704f6 0xd2a08bc2f50701 0x1bdc49840ad815a 0x96413b40e781ce)))))))) (q (q (q (q (q (q (q (w 0x8fc1aa82458092 0x154212cc17d0302 0xcc410981090906 0xdf4148891106fe) (w 0x197c17886748213 0xae446042138dbe 0xa209cc1390c76 0x19c09c88c10196)) (q (w 0x6a065c8c1049e 0x32c0214139857a 0x93e06589268087 0x30a0fdc04903f5) (w 0x99606581db0966 0xc4a133c0cb0ef5 0x32c0ab4269852a 0x32c27c875282af))) (q (q (w 0x9de1ef816e84d7 0x1b5a149c0cb101d 0x32c3e34295870a 0xa8442b88968567) (w 0x98e06582628573 0x312061c0cb0185 0x32c0ed40c58196 0x97e065825e83b7)) (q (w 0x77a15ec0cb0e6d 0x32c38441df8196 0xb5606587f8859b 0x2012174c0cb0a0d) (w 0x32c24042f18196 0xc5e06585928627 0x165218cc0cb0b2d 0x32c3ba432d8196)))) (q (q (q (w 0xce6024848c8663 0x12521a2c0490925 0x12415643478092 0xd56024835e855b) (w 0x1442136c04904d9 0x12438b435f8092 0xd8e024851286c3 0x121a1b2c049097d)) (q (w 0x124245436b8092 0xe56065859886ff 0x139a1bcc0cb06f1 0x32c164439f8196) (w 0x64602481908593 0x14a21d0c0490ef9 0x32c40043a38092 0xeb60658634874b))) (q (q (w 0x7421bbc04906ed 0x32c2c441d18092 0x56e024815a8763 0x11c21d9c0cb0b19) (w 0x12406943b58092 0xf6e02483f881a7 0xd6a1b7c0cb06dd 0x124235435b8092)) (q (w 0xf8e06585ac87bf 0x158a1f5c0cb0f81 0x12438543f78092 0x101e065849c87f3) (w 0x153a208c0cb1225 0x32c428441b8196 0x108e0658916883f 0x66a213c0cb1199))))) (q (q (q (q (w 0x2320cdc0cb0092 0x32c2c8408d8092 0x10ee06587348853 0x23fa229c0cb0d49) (w 0x32c10544578196 0x11a606587b48417 0x24ea235c0cb0f19 0x1243ed44718196)) (q (w 0x1206065863288e7 0x1d8a243c0cb0ad9 0x32c3a944898196 0x1236065872e8917) (w 0x2da216c0490859 0x32c12940b78092 0x124e06587a884a7 0x22070c0cb01c1))) (q (q (w 0x1241f940098092 0x124065820687e7 0x125606588aa840f 0x100a097c0cb025d) (w 0x1240e044038196 0x32c17541c18196 0x124065825c85d7 0x12406582c684bb)) (q (w 0x12602487c2858f 0xa2a092c0cb0249 0x32c0d2428b8196 0x6de06581b6834b) (w 0x9520b9c0cb02e5 0x32c29742558196 0x7fe06581fe893b 0xf4a259c0cb11cd)))) (q (q (q (w 0x32c18543d38196 0x12d606589368617 0x14f20b3c0cb02cd 0x32c25d44bf8196) (w 0x76606581d88977 0x25a141c0cb0505 0x32c02840978196 0x37e06580de80a3)) (q (w 0x39a261c0cb0df1 0x32c12240e78196 0x9660658258848b 0x10a065c0cb0425) (w 0x29422c42138156 0x139e11d83a2814b 0x5432f84950ac9 0x13d61978701096e))) (q (q (w 0x175c071890d0c29 0x11d402145079202 0x13d628384f488eb 0x30c288c6fb0915) (w 0xba424f81930a0e 0x13d403485430632 0x10c05586150cbe 0x2f444a40ab8396)) (q (w 0x97c0c187b08187 0x97e18985050766 0x19ca27ac35d073d 0x141e36d865d0f72) (w 0xe82289c03d0085 0xa8444b83d502a6 0x14863cc804282a7 0x10a0a4c1490085)))))) (q (q (q (q (q (w 0x11c0214523823a 0x14963c28042808f 0x123a294c1770085 0xecc213823b03f2) (w 0x14be17884fb0592 0xc0a01ec03d0f89 0xd9426342a5854a 0x23e42eb410f821e)) (q (w 0x8a424783b50c2a 0x18b4361867509f2 0x13bc0ea83948607 0x4fc105819a83ab) (w 0x23d412984fb09d6 0x1b0c2b284470626 0x122a1b2c6d70c5a 0x216c35b83650456))) (q (q (w 0xdac24743658cea 0x14d6071861889f3 0xeca235c3e908d5 0xc4a103c23d040e) (w 0x249432f423d89d6 0x14f61d584328a6f 0x12ca21fc43f0611 0x7ea2a6c4670e8a)) (q (w 0x127c028854f876a 0x15461a986310d96 0x2da1e3c3c708c1 0xeb41db83b3095a) (w 0x144406240b78fde 0x127c14183e303ae 0xb041d641d78632 0xc6429382f505ca)))) (q (q (q (w 0x5e40f380428507 0x26c1b581fa83cf 0xdfc03642c180a2 0xf8e02886f500db) (w 0x127c02883b506c1 0x49c26b44ad8632 0x159442082290456 0x61c43b45118966)) (q (w 0x1dc00c81cc8aa7 0x73c0e28342839b 0x73e1478042838b 0x10a0b6c16d0085) (w 0x1cc01d428f8aa6 0x1ce0b780428077 0x14e02b82d700a5 0x1f402380d901a9))) (q (q (w 0x1f402380d482df 0xd0e0b7887685af 0x5bc1a180191099 0x5dc099815c8687) (w 0x5de021815d82ea 0x4122a9c7d10085 0x7340448133051e 0x1c04144801b00a6)) (q (w 0xd0c03b808500ca 0x36443b85dd109a 0x62c021405382de 0x1de225852a80cb) (w 0x20da042c49706c5 0x21ec47740eb81d6 0x106a099c8f30baa 0x50a0b7c3950ac2))))) (q (q (q (q (w 0x24642564143868a 0xbc429f80cd0317 0xb042568394839b 0xc641d6849f06a2) (w 0x1afc315869705ee 0xeb2147c6d70266 0x120c36d434385ee 0x6360c680428837)) (q (w 0x1b6c1ed84191075 0xbc42b3845b0896 0xeac1c3437b86f6 0xd4411f83a90ae6) (w 0x14741af854b06b6 0x10d21d5c0fb092e 0xeac0cb81db0ac2 0xdec230812b0092))) (q (q (w 0xbc42be86bf0c56 0xc4c27582930ae2 0x106a1bdc1550d4e 0x118420b86d707be) (w 0x112c20d44178d7e 0x105c22682450dae 0x124c245837b075a 0x13ec0e986bf0c56)) (q (w 0xdee17885870afa 0x96012802708d1 0x10a0afc15f0085 0x51402141898312) (w 0x96e12d8042828b 0x10a20bc7d30085 0x47c021441b8eae 0xbe01780428927)))) (q (q (q (w 0x10a208c4110085 0xc7402141e583ca 0x14760f681e6863b 0x7ba295c88d0085) (w 0x27406441ef84ae 0x444263837f006e 0x6743b681df03ea 0xc82064c31309d6)) (q (w 0x7bc37f41118236 0x1d3c17884fb0a76 0xef4021411b8526 0x7d60ae830883df) (w 0x186212bc44f03b1 0x10fc0fa430991da 0xb7c19f41f5823e 0xc40fa4321875a))) (q (q (w 0x127c1ca80c500d2 0x1e41e841f58632 0x28433485c7067f 0x1bfa1bfc1f5023e) (w 0x120c35c853b1206 0xc4c282837f0cd6 0x19b4256864c86ff 0x10fe18c85411232)) (q (w 0x15741cb82b90d7d 0x113e0ce85108573 0x109c1e3c23b078d 0x1cc4259844b0592) (w 0x2843ec88c50c3e 0xbc42be83130a0a 0xd4c2a88662898f 0x127c06283950642))))))) (q (q (q (q (q (q (w 0x120c26383218632 0x1c743b2840f074e 0x6da263c37f017a 0x674288869f05f2) (w 0x1894357866b0caa 0x127c207837f098e 0x13ac28283190a4e 0x14c014437f8626)) (q (w 0xdfe021837f098f 0xdaa2aec37d12a1 0x19741b082a1025e 0xc6424f80510cae) (w 0x7341da82b88ac3 0x2542a089190ac2 0xc6424f839500a2 0x158e1bf855c8573))) (q (q (w 0x19b433988310661 0x26c462891906a6 0x7d419043318142 0x1d941bf85630662) (w 0xc642a080bd0e3a 0xcc626380430906 0x12cc0f681e70ca9 0x14ec1178505076e)) (q (w 0x19ac24186b90626 0x2f419888f103cf 0xdfe32b87ce8663 0x15322b1c12704ad) (w 0x4240144569845e 0x7d4021456d80d2 0xcc405e85550aeb 0x49c09f819a8af7)))) (q (q (q (w 0x159447a85730456 0x194441582530a9a 0x188433385550d2e 0xc4c27580bd0d22) (w 0x28400086688aff 0x15ee2bd804303ea 0x1a72000c0010051 0x160e33386510f72)) (q (w 0x15ec18985050002 0x172a2bdc3310906 0x8ac4a1433f867e 0xdac1a2845708a6) (w 0x79e2bd81e686d7 0x11222bc0bd1109 0x115c022c043031e 0x79c05e88770662))) (q (q (w 0x10c16081f483cf 0xbdc18c83ad093e 0x19b430f86670cea 0x2840fa43318cd6) (w 0x2041e844578086 0x47c1e8457b823e 0x10c01480790b0b 0x79c19884570b9e)) (q (w 0x12d40cb825880f3 0x159421f848b05d2 0x1934398867505ee 0xcc6336861f0cce) (w 0x2ca22bc3b5091d 0x3bc195831f064a 0x18b436181cc8167 0xa7218fc1e70cbe))))) (q (q (q (q (w 0x202c1cc845b0342 0x69437588d507b6 0xcbc195827b061a 0x15c4034802902fa) (w 0xeb421d85270ace 0xc64178871d019a 0x2f4231831f05ee 0xc6429c83208343)) (q (w 0x153a0d0c0a10342 0x60c26180e70066 0xe4c0cf80b30b56 0x2274014869d00d2) (w 0x15a413285cb044e 0x1944415819d0a9a 0x68434c86910c42 0x1e419880a1017a))) (q (q (w 0x89c05940e783ce 0xa42d7834f00d2 0x173c174848b0e46 0x7cc2828183075a) (w 0xc4c2b282f7033a 0x1a3c33586b70caa 0x79c05e807901ce 0x60c17f82bc80f3)) (q (w 0x38c00080788167 0x39e0e6865e80f3 0x18b433a86990aea 0x79c42d86b70d86) (w 0x68649f8362833f 0xa2091c1230085 0x6e412c41a58dce 0x10fc2b2848b05d2)))) (q (q (q (w 0x12d4326861f0cda 0xbfe398829d85ee 0xc342b0871b051d 0xa4084832b012a) (w 0x33403480a107d6 0x1c742ac83190a72 0x67c0d280bd05fe 0x11ca084c1e700f2)) (q (w 0x20c429c8697054e 0xc6406f856d00d6 0x1a4412980cd07d6 0x194441586670c42) (w 0x69405e81090aaa 0xcda03cc079033e 0x8b419787bb04f6 0x149c0148069045e))) (q (q (w 0xc641d681250916 0x23ec06fc1f30cd6 0x69403c868f0caa 0x10a03cc00103ce) (w 0xe0c1914109918e 0x1e60718078833f 0x7b40ba84250259 0x1a416680970062)) (q (w 0x10c189811f0b0a 0xbd41ac8380825b 0x1dac1ae83b0834b 0xea20f3c6790bca) (w 0xb2446742f5870e 0x1d7427d846d08de 0x12217fc4b1095e 0x15941db80e102fe)))))) (q (q (q (q (q (w 0x1cc4326861f0cda 0x169c24186670cf2 0x1594331431f825a 0x149c0db43218a76) (w 0x6de18983190872 0x1324266878703b1 0xc96034850c8647 0x7cc3fb832b8052)) (q (w 0x1902198c663033a 0x5fc17f842300d2 0xf3c30e85a502f6 0xc7c117812d081e) (w 0x744191417f8896 0xe6409580f5029e 0x7cc0ff8747073e 0x8bc225817f033a))) (q (q (w 0x120c19083a70662 0x4ae1e7812d063e 0x7cc2b480c10ea9 0x2f4095829907e2) (w 0x306096831f0906 0x1a44328811b0d39 0xc7c09683cf0182 0x8dc1e340c18906)) (q (w 0x187c178848b0afa 0x159433c844b0e62 0xe9c32684830237 0xbd2095c12d081e) (w 0x74413685490a5a 0x1d742a08865034a 0x13ec27e85030b1e 0x161a0bfc44b0cae)))) (q (q (q (w 0x135c0ac846d088e 0xb2438786ff0252 0x198c117844b02fe 0xccc1d386570c3a) (w 0x28c107417f879e 0x130c43382148147 0x9a408380a30116 0x42c03480290bf6)) (q (w 0x13b4420876d049a 0x67413184fb09c6 0x8f42b940a383e6 0x8ac11484d7024e) (w 0x18c40f9804f081e 0xd14191420f8d96 0x21041088127029e 0x12cc27d84e309da))) (q (q (w 0xe9c04e8099041e 0x18c40f9819d079e 0xdc0a1420f8d96 0x127c3a780c5042a) (w 0x49c2b984e909ca 0x8ac114806b09ae 0x28c107854d04ca 0x103c1e786310d96)) (q (w 0x674021818f009e 0xd1c0ad40a383e6 0x27404c80f50732 0x15a43a381ff073e) (w 0x7cc051822f0896 0x4ac241817f033a 0x103c09680c1009e 0xd6402f404f80f2))))) (q (q (q (q (w 0x163c1cf809d0f2e 0x13ec0ce822f0ad2 0x1944415851b0d3a 0x13c34886210b06) (w 0x13e096812b0906 0x17e334857b0085 0x76c191805b0945 0x116c1d581b9086a)) (q (w 0x5f40c083db1016 0x122c2b384eb0ae2 0xc4c38e83ad0aca 0xbdc30f866d05e2) (w 0x118c02f87310c9a 0x1e419983a7017a 0x13c33a8667079e 0x56c164886880bf))) (q (q (w 0xbc41d6843b09f6 0x19d417b805f0cf2 0x13c336861f0cce 0x28e0b0804280bf) (w 0x30602786e70d51 0x44408f82770695 0x10c1a7808b02f2 0xbdc1d685750876)) (q (w 0x30602780790182 0x13ec271832b0ed9 0x2074420412b84c6 0xe1c21b857709d6) (w 0x6441a2854b0992 0x2643b888bd061a 0xf3c05e808b013a 0xcac132412d8c5a)))) (q (q (q (w 0x197c2a1812b025a 0x4ae1d380790a6e 0x145c145861d0971 0xcdc01b827f06ce) (w 0x36c11483550506 0xe6422f845b0916 0x5f40c083db1016 0xd3c27d85670a4e)) (q (w 0xeb422383190876 0xe9c060812b05ee 0x13c03c83cf0666 0xa2060c46300be) (w 0x1db208fc11f067e 0x10da095c4e3064a 0x76427285710a12 0x123c26084c5070e))) (q (q (w 0x12cc0be81810452 0xa409584fb04c6 0x47c328882b033a 0x1a6434886210086) (w 0x13c1e783a70182 0x24331405f80be 0x7cc22e86570c3a 0x17c02784848183)) (q (w 0x17e0888042809f 0x8ac114818104ad 0x47e2ae80428223 0x13c091412b809e) (w 0x72401441238256 0x13c1be80790246 0x48e15d8042809f 0x13a095c4f10085))))))))) (q (q (q (q (q (q (q (q (w 0x13e02781cf0246 0x13a064c0990191 0xf24334404f81c6 0x4b61c581e7003e) (w 0x1dac1d9851d0915 0xd0c33a41438906 0xa1c0f741618cce 0x15d41b8877082ff)) (q (w 0x227405b418f817a 0x1a4431085e90e9a 0x2f4223853f031e 0x50e1a7814302c2) (w 0x24423383b10cc5 0xc4c24584a10a8e 0x7e00f876b031f 0xe2c09680290792))) (q (q (w 0x50c03c834f009e 0x17a406485e2825b 0xc3406e839511aa 0x127c197832900d2) (w 0x32618b82050632 0xa40648287003d 0xe9c0a1812d02c2 0xa200fc34f00f2)) (q (w 0x376027838b0792 0x4b61c5817f0051 0x14fc2c183710195 0x37409682f109f6) (w 0x1e400f8369020e 0x7e071834f009e 0x22c1a4832707a1 0xe2c0fa83bd023a)))) (q (q (q (w 0x13c03c801f0086 0x10c0f684f28197 0x32c40a83bf0022 0xe2c24182f10afa) (w 0x12cc37140cb809e 0x13ec3b581e7031e 0x46c32640dd85e2 0x46e17c81b6820f)) (q (w 0x198c31886cb089d 0x195c30e88d8825b 0x1ee437f82c90466 0x13ec08d812d0896) (w 0xc5c24d82f10b0e 0x160c28381070642 0x13ec20783a70906 0xa402780cb05e2))) (q (q (w 0x13c1c5805e8197 0x8d4434405f8196 0x2444021410786b6 0x158a08dc38b0cd2) (w 0x12cc2b9822b0452 0x197c2a185370aca 0xbc427d862d0d86 0x2b20a1c3170936)) (q (w 0x32413d86eb0536 0xc6429383a7017a 0xb2c40b8336815b 0xe641cd880a8193) (w 0x2b405a835482ff 0x14fc1b8833308c6 0x2b6178856702fe 0x30405a86ff06a9))))) (q (q (q (q (w 0x3240bf80ad01ba 0x1e419983710052 0x159c29f84fb0716 0xc6429382f10b0e) (w 0x2b61d3804f0286 0xedc131819d0221 0x1a44310882b0ca2 0x126c17884fb015a)) (q (w 0x46c1d38143062e 0x7c02780cb00be 0x17e0ac8376803f 0xd8a00fc0e3003d) (w 0xdc1da40ad834a 0xd541b081b30ff6 0x7e000801e8183 0x36a064c90b0085))) (q (q (w 0x13ec048822d03aa 0x134c03c409185e2 0x6441ca401f803e 0x12cc0b9866280f3) (w 0x19ac3f686668197 0x37625f853281b7 0x732088c1790765 0x227407a85ed0bde)) (q (w 0x36c23388f50122 0x128418c85390186 0x53c25e40c38626 0x12cc46f886b05d2) (w 0x19c4474843f0aca 0x187c33386730e62 0x13ec0e9866b0cda 0x156418b858105e2)))) (q (q (q (w 0x2d400f80bd0e3a 0x28415c40b58186 0x38414180c08187 0x18943578511006a) (w 0xbc427d81d30186 0xc5c24d8319093e 0x15fc3474035833a 0x74c05a80350183)) (q (w 0xd605e871d0ab2 0x125c1af835b022d 0x10a061c23501f6 0x36e47a803102e2) (w 0xf6a070c0a104a6 0x202c17b843b02b2 0x159c33a866702c2 0x113412c40f585e2))) (q (q (w 0x1cc42b284b309ee 0xa441081178c9a 0xbc427d857d01ea 0x19d4338866b0782) (w 0x118c00f866d0c3e 0xab207ac3cf0906 0x197c08dc37105ee 0x9d432d86510cae)) (q (w 0x120c23180430052 0x7c17885670a7e 0x34c0bf848e8287 0x53e05e855510b6) (w 0x53c062886711e9 0x8ac08580f3024e 0x12cc42081790452 0x50c0ce80430aca)))))) (q (q (q (q (q (w 0xbc42b384fb0906 0xc5c24d8319093e 0x206421788ae8287 0x14e401180210682) (w 0x53e18b85810632 0x4bc252850f0555 0x2cc0a784730072 0x197c1e0825307d6)) (q (w 0x195c30e86550fb2 0x53e00f82f10cb6 0x28406986af091d 0x5c406d80c482e3) (w 0x8ac08580f3024e 0x12cc42081790452 0x4040a7819d0aca 0xc6424f82f109f6))) (q (q (w 0x50c16d83170936 0x36e07a83cf0906 0x58407ac5670559 0x199c17b866d05e2) (w 0x120c1e784630cea 0xe220a7c01f0ce2 0x2cc20c85a705e6 0xf841f382f10ace)) (q (w 0xf040a7814b056a 0x36c1c686750ce2 0x10a0a7c01f0906 0x274181418f84ea) (w 0x1444115810d06f2 0x10c25981250ae6 0x63c32f85430a6e 0x18b436186d10052)))) (q (q (q (w 0x127c22384fb0d32 0x7c18b849b0632 0x6ce13a80288323 0x21040be81810995) (w 0x196c0ce85650966 0x13ec0dbc6bb0c52 0x76618b849b088e 0xab208dc17f0235)) (q (w 0x12cc1148245085a 0x46c34886510aca 0x6cc0ec83c10dda 0xf3c23181910086) (w 0x159c29f84fb0906 0x53c18b8581088e 0x15bc014414f803e 0x52a025c2b50096))) (q (q (w 0x52a0c8c38d0366 0x36c1c6814f0096 0x63c014404b803e 0x118c05a864c81b7) (w 0xd432f40b58096 0xd6025848308c6 0xd8c08783b500f1 0x60415283c506c2)) (q (w 0x155c21d838501e6 0x5fc17b837103b2 0x30405a8143006a 0xbc42b3853f01b6) (w 0x1c742ac83170b02 0xd600f804b017a 0x1e601a804b1245 0x187c33a81170cd5))))) (q (q (q (q (w 0xbc42be84fb0cda 0x150c1b2865e816b 0x1c3413d80068183 0x2f432d847f0616) (w 0x1e406083170b02 0x120c00f804b006a 0x31409f8472800f 0x1ac1bd817111ea)) (q (w 0x5f40c0822901e6 0x7cc259884103b6 0x2cc003819d0aca 0xb6c03c80b50182) (w 0xbc427d8463006a 0xc5c24d8319093e 0x1e00f84830096 0x21ac0be80c306a9))) (q (q (w 0x19341e285650966 0x19c4474866702c2 0x19b430f86730cea 0x1604178853f09f6) (w 0x8ac1814035862e 0x494245886b054a 0x1b5c2a1865f070a 0xc5c2c086990da2)) (q (w 0x10c05e871d0ab2 0x6040874079803e 0xbdc1b882eb078a 0x194432b847f0aae) (w 0x1564178853f0cba 0x2d618b85810782 0x1a41bd838501e1 0x7cc0ed80c18052)))) (q (q (q (w 0x7641e080b5033a 0x118c06d803500f2 0xc5c10285810936 0x12c05e871d0ab2) (w 0x1c199801f0906 0x70c3f2827c800f 0x159425984f702fa 0x1934398833d10d6)) (q (w 0x187c33a867111d2 0xbc42be84fb0cda 0xa201ac3170b02 0x6dc36840798c86) (w 0xc5c24d82f109f6 0x1e60348078816b 0x30e2a1865f024a 0xbcc1d683c505a5))) (q (q (w 0x1c3413d803f05b6 0x197432b85a508fe 0x2cc05e871d0ab2 0xc5c2c080b505e2) (w 0x304092403f803e 0xf0401f819d03e6 0x248c01a80b50186 0x8142c0800705b6)) (q (w 0x7c241804b062e 0x1cc427f8254800f 0x112c056818f0c9a 0x19e433886670052) (w 0x15f429f866d0c3e 0xd600f800705e2 0x1ab201fc30708d9 0x11b2025c04304ea))))))) (q (q (q (q (q (q (w 0x694117853b00be 0x103c1e7804b0896 0x17e17885870a7e 0x11b40fc8359060d) (w 0x1bfc29d82c908de 0x188434e851b045e 0x13ec20783cf00be 0xde202fc2f10b0e)) (q (w 0x49c26b848f01a6 0x12cc42082290456 0x198c3658631033a 0x18740fc83068183) (w 0x8bc37f82c908da 0x30422587b9034a 0xd402f85830642 0x161c29f84fb081e))) (q (q (w 0x126c18c849f05e2 0xd61e78007062e 0x161c1a983df0969 0xf0c024405f85e2) (w 0xf9c25984610852 0x6441f0864d0e62 0x112c02f866b056a 0x19b430f86790ce2)) (q (w 0x15f427d83cf071a 0x82c22b40c185e2 0x854114822b0042 0x208419086630966) (w 0x18c442180cd0052 0x2f435c88c50d96 0xc6424f82f109f6 0xc4c25083170936)))) (q (q (q (w 0x56431283ae8187 0x11b41b781f906b2 0x14ec37f82c904a2 0x13ec061844b045e) (w 0x123a066c2f10b0e 0x114c0bd822901a6 0x198c09684b3042a 0x4ec03b86cb0c62)) (q (w 0xf841f2832107ce 0x30406682b50322 0x161c27d83cf071a 0x128418b849b05e2) (w 0x103c003801f0626 0x242304035806a 0xbc42b3857d0b0e 0x19e433883c10896))) (q (q (w 0x1de336861f0cea 0x30c16c80d10295 0x14fc2b3811b0d3a 0xe3436a86df05e2) (w 0x22060c077079e 0x150c0f986570c3a 0xbc424585670b0e 0x30406d844b045e)) (q (w 0xd4003801f00ee 0xfbc12e83008013 0x2b42978429075a 0x138426d851503a2) (w 0xeb201ac4dd09be 0x8ec02483a3057e 0x7cc259886b08c2 0x10cc03080350346))))) (q (q (q (q (w 0x160410285590592 0x103c28285410afa 0xe9417883170e3a 0x1dc189844b0632) (w 0x19cc33c867111d2 0xc4201ac66d0c3e 0x1ac24b80e10a62 0x10dc114822b0216)) (q (w 0x15cc435817905d2 0xc840ce81f30966 0x1604102804b0cc6 0xe1418b850509d6) (w 0x1b2c31886db0626 0x1c00480350daa 0xfa024c0bd003e 0x161c1ac81f703f2))) (q (q (w 0xbc429d82510916 0x10a01fc62b045e 0x122c0bc81ed0552 0x186117853b0097) (w 0x8cc32b861d0109 0xd640f981f703f2 0x944245803f0b0e 0x184225822f05e2)) (q (w 0x2401a840f0092 0xfe05e801f000e 0x12635680cf0bb5 0x10dc008806901d9) (w 0x198c0ce81f305d2 0x221c386827b0092 0x1b5436d86df070a 0x8142c082f10afa)))) (q (q (q (w 0x18ac1f94011862e 0x5cc41940498dae 0x11b41ac81590092 0x4a422582c904a2) (w 0x44117853b0dfe 0xfc17884fb0b0e 0x1c00f80bd006a 0x5641eb40078012)) (q (w 0xd1c0564009827a 0xfe1608370806b 0x12cc27b81c304b1 0x208432687310aca) (w 0x216c334803f0cce 0x187c33688c50906 0x15f429f84fb0cd6 0x7c18c849f05e2))) (q (q (w 0x1260868840807f 0x554114820d02e2 0x28431285650966 0xc5c24d82f109f6) (w 0x10ac144813880c3 0x173c014807506c2 0x1f64357862501a6 0xfc05086b300c2)) (q (w 0x1c2698007003e 0x6445f82e2807f 0xbdc2e3811b023a 0xde402185a70ce2) (w 0xbc42b3853f0cce 0xc41ca80690a4e 0x19d418c849f018a 0xa4410866b11ae)))))) (q (q (q (q (q (w 0x122c46584f680c3 0x18432687310aca 0xbc42be88d70cea 0x187c336803f000e) (w 0x15e42284061803e 0x6ac0ae4077892e 0x20408e887d03d2 0x197449c8650810b)) (q (w 0xcc1b540c18caa 0x10c01880848067 0x1c6408e815c810b 0x3360f684808187) (w 0x47406181ab03d5 0xc41ca80690086 0x30e18c849f018a 0x1ada068c03f000e))) (q (q (w 0x34e31686c301ce 0x18a432d81cd0d65 0x14fc069811b02fe 0x109a070c2f10ace) (w 0x18841f5848b0342 0x1a64347882b0d22 0xbdc06f40e181c2 0xc6429c80d30e36)) (q (w 0x604153819a81a7 0x1a6434786910c42 0x1594259815501a6 0x13ec221830d0182) (w 0x127c062853905e2 0x3841e7838f0632 0x120c003801f01a2 0x412068c03f00c2)))) (q (q (q (w 0x34e02181470f22 0xe5406880690c85 0x94a068c029007e 0x1c03086b9010a) (w 0x1a72042c02901a2 0x1ae431886cb039a 0xb400e801a81bf 0x37c13c805500ae)) (q (w 0x176c2de842b01de 0x5e401485fb0066 0x198c190809100d6 0xc427d8069010a) (w 0x1ae412982f1072a 0x1c06886cb0c62 0x1c2698061007e 0xb629f8034803b))) (q (q (w 0x19ac178809f0136 0xb2019c66d0c3e 0x26431286af05e2 0xcc016c0a1013a) (w 0xcc41085548067 0x3342454033817a 0x7401980c2806b 0x116c0e04033800e)) (q (w 0xa7402f81a5083e 0xc5c24d853f087e 0x187c33681f30aca 0x13ec3ec87b90cd6) (w 0x1ee433883cf05e2 0xfe17884fb0fb2 0x155433588450969 0x2f43ec87b9007e))))) (q (q (q (q (w 0x19aa01fc2f109f6 0xdfa02ac61f087e 0x1bfc3dc858b03f2 0xdc02a822f0642) (w 0xbc427d82c9079e 0x127c01f80c5072a 0x118c00f80330632 0xbcc25a4055803a)) (q (w 0x10ac00d82b105da 0x1a419782810cd6 0x164010806c80af 0x1ee4277858b0c3a) (w 0x1542c18057045e 0xfc1ca80c50062 0xbc418c84fb093e 0x74231801f0066))) (q (q (w 0x5e40de403f800e 0xfc01440558a76 0x15e38c8042807f 0x2f401680550aa9) (w 0xcc334822f006a 0x12440ed402d803a 0x1242474033883e 0x26c01983b507ee)) (q (w 0xd4c0b74035813e 0x12cc11d80350093 0x19ac32687310592 0x126c336861f0ce2) (w 0x7c17884fb062e 0xd6003802d003a 0x195202ac7b90fb1 0x164010847307c6)))) (q (q (q (w 0x162c06281d501ee 0x1540c2839509de 0x127c01a822f0dfe 0xbc427d85070632) (w 0xb401f801d08c6 0x1741fc401d8052 0x72016c2e9059a 0xeb2003c00709a6)) (q (w 0xab200ec2f101ea 0x38c0034035858a 0xfe3228042800f 0x199a02ac18104c5) (w 0x7c402a4059842e 0x176484804280ab 0xb41ca406182f2 0x1acc02486d4805b))) (q (q (w 0xdc4498803880db 0xce41a384a702b6 0x8c01083d88073 0xfa402486af0072) (w 0xa4c2ac82f10a7e 0xe618c849f018a 0x159c17d80350759 0x9c396403585e2)) (q (w 0xeb2013c037018a 0x136439f4037869e 0xeb2042c489075a 0x1522048c8fd07ba) (w 0x1e54219838706be 0x69418b82050c1a 0x26618c85410c32 0xe141e08351115d)))))))) (q (q (q (q (q (q (w 0x1a54348868f0d32 0x1d0a04dc3170b02 0x1ffa04ec6950a36 0x203404fc1fb0a16) (w 0x183418c85270c16 0xa41ff860a8143 0x18341d6801d06a6 0x2f61e785ff0c22)) (q (w 0x7401488710c21 0xf3c47e86150c1a 0xd34234401d88c6 0xc5c1028437061a) (w 0x176c1ae885e8187 0x14f423040cd8b7e 0x3460ce844b0ae6 0x6743b6806901e1))) (q (q (w 0x160418984eb0ee6 0x10a06fc317040a 0x45402140e18242 0x39e39c804281c7) (w 0x10a076c1750085 0x61c02140ef82d6 0x43e2b5804281eb 0x10a08ac3cb0085)) (q (w 0x1e2c0214117909e 0x48615b8042823b 0x10a092c7a10085 0x21c021412990fa) (w 0x4b64618042810f 0x10a09cc8a90085 0x2e4021413d914e 0x4fe48380428173)))) (q (q (q (w 0x10a0a1c90f0085 0x101402141478c8e 0x53e0f080428297 0x10a0acc6390085) (w 0x11ec021415b8352 0x2ee05d804282bb 0x10a015c02b0085 0x13402141619052)) (q (w 0x5a60b48042809b 0x10a0b5c2d10085 0x12ac021416f92a2 0x5ce19d804282e3) (w 0x10a08cc1190085 0x31c0214097812e 0xf601e8042818f 0x3ea021c0850085))) (q (q (w 0xd41af817d0386 0x98c02a84610966 0x111c27d857d098e 0xf0430685fd0c06) (w 0x74c14b84630c2a 0x120c1e780070c22 0x8bc263848a806b 0x180c14b80350c32)) (q (w 0x175a01ac00703a6 0x5e404380d501d2 0x169a042c4fb04c6 0x2cc2e380d58076) (w 0xbc426380fb8052 0x21413541758cea 0x5f41148076810b 0x1594245857d0302))))) (q (q (q (q (w 0x10203bc1f305e2 0x1252020c0d90a4a 0x1f41978047002a 0x1203ec5650052) (w 0x1f401a417b845a 0x11c178808480fb 0xd4020807c810b 0x1f611383b2806b)) (q (w 0x14920c0c0d90a49 0x42c294418581d2 0xe741cb8432830f 0x5600a80ec831f) (w 0x3520c8c0010069 0x19d42e38669091a 0x13c301805980b2 0x26400e85c081ab))) (q (q (w 0x13c1d383cf0c0e 0x354268819d006a 0xb5a00ec0350322 0x74014409981d2) (w 0x49c0798256803b 0x109c2b9822b0452 0x63c18984eb0916 0x7cc0ce8317040a)) (q (w 0x76263801c81ab 0x13c01488710b81 0x6142e3404f806a 0x1dac27a85e481d3) (w 0x120c33c844b01d2 0x35400e81d30e62 0x49e0278035074e 0x49c0c080c911b5)))) (q (q (q (w 0x76027801d006a 0xd41be811f005d 0xf0406f401d803a 0x180c14b86150052) (w 0x740e980070c22 0x12a2027c175006b 0x32604580a702f6 0x42c0ef806910da)) (q (w 0x7418984eb0a42 0x21b206fc2b3033a 0x140447a808b0026 0xacc06f804d0276) (w 0x46c367404d803a 0x159c29f86d70d2e 0x3241a440df85e2 0x47e02180288193))) (q (q (w 0x81421b830d0191 0x47a064c19d062e 0x2d41c280c9069e 0x13423181d301be) (w 0x32600e8035009e 0x16c0be822909f1 0x1db4213848b01e6 0x63c18984eb0ae6)) (q (w 0x15418b8205033a 0xa9422e82f109f6 0x81421984370136 0xa4c2ac819d062e) (w 0x16e0e980b5070a 0x21ac22680091065 0x47c1e2805b0aca 0x10cc14985590b02)))))) (q (q (q (q (q (w 0x8140e980b5070a 0x32406f819d062e 0xd400e8463009a 0x34405a4009809e) (w 0x15f40e981f30022 0x81418984eb05e2 0x13c004801d062e 0x1b42004c0350082)) (q (w 0x1f423e4011852a 0xdd4172834f082a 0x112416380250042 0x149c21b8433061e) (w 0xc5c10283190a72 0xf541f683e711be 0x9614985590542 0x180c014813100b1))) (q (q (w 0x2400e838b003e 0x7c1d380d4803f 0x180a004c4c70012 0x19d4178800701f6) (w 0xf0403b401f91ee 0x18442fe860d006b 0x16c42d080348083 0xd62b281830b6a)) (q (w 0xd401d80eb0b7d 0xbc427d81f30816 0x118c00380410052 0x20ca01ac009003e) (w 0x1adc1a885b908a6 0x724182804301d6 0x9ac30a838f0012 0x15940aa81d30a86)))) (q (q (q (w 0xbc427d84b30452 0xd400f8007003a 0x28201ac4c70052 0x181c47e824509a6) (w 0x18340008229084e 0x740da82970bfa 0xd41d38007003e 0x166a000c00903a6)) (q (w 0x14014809901d6 0x7cc2b2840b0306 0x97a004c2f109f6 0x7a00ec17900ba) (w 0x212000c0010012 0x1c30a81d30a86 0x120c24284c70002 0x12cc074876a8003))) (q (q (w 0x180c00082f109f6 0x1c1844009800e 0x7e004800103a6 0x12cc3b581850bb5) (w 0x7c00082f109f6 0x2417884fb0f72 0x36c3004001898e 0x4aa004c0070002)) (q (w 0x4004806700f6 0x40808600803f 0x5a409e4035800e 0x19c03d8523037a) (w 0x214a01ac001006a 0x1c4044041808e 0x1c30040438002 0xbdc05e404d8002))))) (q (q (w 0xd400386070c2a 0xb8c305404f8012 0x1fac067844504f6 0xbdc18c85270b82) (w 0x181c30a86130052 0xd40278009009a 0xec2e24009800e 0x194c17880b30b4a)) (q (w 0xee00480010cbe 0x6ac0bb404d81b6 0x1ec023852b03d6 0x13401d80090a46) (w 0x13 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1523767),(2,1277980),(3,1523743),(4,16107651104),(6,16108036233),(8,8855491124144945102947),(10,13356105870),(13,14228750536),(14,8523215479312428179488),(15,1523827),(18,344384865268606368705109751018457781387296),(19,100955857984381888701390859),(20,214),(21,6494033124652764831889),(22,14955417406556963600005026047397691414),(23,16108019938),(25,3456770691647401372614748945244259633208672274),(26,1695930),(27,14831714336),(28,36225823912722908569275444806073663506),(30,16174596241),(31,132502560841870),(32,12282232991),(33,1523894),(34,16174932113),(36,7932662951678455308314),(37,100609340874784),(40,10551947481160811274251),(41,1761313),(42,1441214006856851488),(43,12349530262),(47,37783212012043701418942496),(48,15503335473),(49,55315034689386229911437448),(50,11879653521),(54,623991301078208245861194129434),(55,8338910223695779127410),(56,68725584314442),(57,11812552870),(60,1695767),(62,12683968544),(65,968374537346556018),(67,1441943),(70,1012721392360838498943123038222),(71,1139531115805499549),(72,76171182054774997659156510),(74,1630431714076123171),(75,15975627996159088517142),(78,916151799884247203722090364978),(79,826974777540801896216974188618),(81,102266863558771),(82,842273747042017394),(85,1080982120619196528),(86,15054128499942016802848),(89,226506978885649),(91,247615815364689620277586534426),(92,132503433461929),(93,16174710961),(95,9335110967620418527346),(96,856725237389638863758578597914),(97,66194370739048437453832234),(98,1288047087694594062),(99,132506654679182),(101,792357794184411916490458497056),(102,106394770212927812335173664),(105,1058446529826791566),(107,1035911484897321059),(110,579425459663894030720105799722),(111,72544183289045418867769376),(112,1892519),(113,1384615),(114,3793263735438554786575352534868118),(115,15571148998),(117,118208171581585),(118,11812520078),(119,11879669903),(120,7505377983404543734616880419979314),(122,11879686289),(124,199018853261347),(126,513465338672283675),(127,131953543487632),(128,1695927),(129,72544293987523164351414387),(130,12081004712),(131,34155844171796319834488861),(132,131956899332279),(135,11409891470),(136,11878760480),(137,127006882013353),(138,132506654916777),(139,127005405561001),(140,8523418181985845526698),(141,911230258961467465012020371488),(142,1441962),(144,1058470171877425339),(145,16175128783),(146,12282380441),(148,14429905074),(150,11812544654),(151,409868250168680467),(153,15704342561),(154,7708211984171665776226566818062434),(155,8597025012095827361942),(156,1022419932166848682),(158,13892927654),(159,15503909040),(160,1342104577746755594),(161,15571149015),(162,12550774955),(163,129758144512187),(164,15772115115),(165,139103993348269),(167,842273747645980823),(169,896300930824261719805153918986),(171,129205167079578),(172,103916399624347),(173,8892172917275649982630),(174,13892976809),(175,102815948292238),(176,810745250310135838),(177,1695887),(179,517973337956999210),(181,138554237534395),(182,96768433111182),(183,16175128802),(184,13892976806),(185,15772115095),(187,101716906524814),(191,202317723639887),(194,10671595673),(195,11409670183),(196,16174686381),(197,7139655795999222294797545462030359),(198,16174686377),(199,203417369485362),(202,1139531114798792861),(204,14020088509202183315485),(207,981902378457251939),(211,11289920815357093109778),(214,102816485367922),(215,102816619585650),(216,986402131404865678),(218,819741997626818590),(221,986406528176349298),(223,1053921485226065969),(226,115461137539186),(227,102816485294234),(229,131953946189936),(231,16108019919),(235,56523849355593576647745559),(238,842273747646120104),(242,127005942538418),(247,127008761233591),(257,118210855952538),(258,3449203),(259,4612136397083970347034),(265,14429937823),(280,4026982432),(287,2515266397298923014271456770277404),(289,1139535512979595432),(295,16174686353),(296,68725651243039),(298,123617277192004462493057056),(301,846779545558401138),(304,8080516178031825715357),(305,175925618933792),(307,1441281085924638752),(311,1017933926738837618),(313,8634062632476034154611),(322,132505044328590),(327,72544183180904050014478367),(337,102816619290738),(350,1855545174252716064),(351,1630361895557537869),(356,175930249486368),(359,1053962723422486682),(362,1441220603993653277),(366,8855148803290304872478),(371,8855256897383848738846),(373,62129386946608),(376,413),(393,432),(395,420),(396,428),(398,1058448729051570290),(406,424),(410,1080992568865276009),(419,224852409729034),(426,4575242941376036962332),(427,4612167953620597448730),(429,224307083714589),(432,26039058508),(433,27381235788),(438,130305953980587),(439,68727262109756),(440,1585329197416046624),(441,8338770595064497520754),(453,15705333875),(454,15436898419),(455,15705358563),(456,842273746773524594),(458,17594266632214),(464,261232970529128458),(466,63779392733266),(470,6174670880),(473,4026925088),(474,14351814606019314769930),(486,131957033337000),(489,4612203994514123972650),(494,1135026963468754974),(501,50032946708506),(506,1135031362992357490),(509,307042983687456028022492430370),(510,1139532214310420634),(512,15089999657227509891106),(513,563012081130143773),(515,4169432579003828797472),(516,70730204155700334916419614),(518,1135039055345377392),(520,175933269409824),(523,132503702003885),(525,129205234262170),(528,846779546565165170),(531,3758489632),(536,1693422187086413880),(540,3547423),(542,16443400371),(544,842274297670320242),(553,175924612169745),(554,916151800253308249208303517746),(556,842273747041992818),(562,842273197286178931),(564,58830449360938),(565,4612194984015260409898),(568,68724845707293),(569,2877845207782699163658),(570,129205166981262),(571,9334903784442890092658),(575,8634112154473641828406),(579,63779392602162),(581,4026990624),(585,15503646887),(586,11141234737),(588,1666400589322141778),(590,100065759068192),(591,3514655),(598,2028466289331406071809560172290071),(601,175925887426592),(602,68725584298016),(603,109413957820530),(605,4026990640),(607,69521277926230652866912298),(611,33),(615,8523287577596651708530),(617,1794162),(618,3350827),(624,3350835),(627,37782806143125187870490658),(629,3547447),(640,1053962173465280654),(642,3547457),(646,15503909014),(649,1187983),(652,11878719520),(655,8634062633025789968498),(657,1499303),(659,3514703),(660,11409866894),(666,138549069316129),(668,3514715),(673,131953610063929),(674,1139531114798727325),(680,8701777669857249412808072690393111),(681,11812544657),(683,13208386732862775025702),(685,3481963),(687,12214255649),(690,3691380768),(750,10604478497),(801,14430101654),(886,196819561537571),(887,14430101657),(888,6973711533054328791094),(894,1666430276807319634),(896,1761423),(902,1612350795918622790),(906,3481959),(927,131955220938833),(933,1139513522008596634),(936,1139531116141191322),(949,138550948626493),(953,8633787858466026315806),(964,102816753819802),(981,1139543212648317098),(982,102816753819818),(984,100065222270992),(1007,1761447),(1027,896344759624742151614636867626),(1029,1657386792527921231),(1042,1657386792527913040),(1045,113261912113209),(1047,9298212923639857995875),(1048,513465338672283666),(1052,1135035763588415581),(1056,170427993702438),(1062,10604445729),(1072,9335115471769533120691),(1076,15089945614031377539106),(1077,1612345298024587305),(1082,106394770266998495654314016),(1083,10604380193),(1084,1080977172481056822),(1089,12349530255),(1090,113260301500449),(1093,824246153520562329),(1099,13355924648408021327914),(1101,86871620321313),(1118,1139531116342124698),(1124,126454441230369),(1129,513465338672283671),(1130,203417369329699),(1134,856725236946700783730016108570),(1135,109412029908202684592807978),(1138,856730678146176996341057290266),(1141,1053962173465026702),(1144,119857371365409),(1150,1080977170870444062),(1164,1585317101915709472),(1165,1080950781652107297),(1188,13892722831),(1191,1085494518957351078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457739 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xac069814d02d9 0x18c28981610a46 0x42af80750032 0x21342ee887701b2) (w 0x10200cc0070012 0x64000855f01b2 0x1d402b40098012 0xae291803c8033)) (q (w 0x28c041870102ed 0x180429180290032 0x1c2e080070002 0x662418008800f) (w 0xd601a853f10e9 0x1c00080410abd 0x6ec2e6400181b2 0x10c053888b003e))) (q (q (w 0x12c1d9401f800e 0x7c00c876b0086 0xbc40c280348033 0x64004848301d6) (w 0x2c41014009800e 0x64004807f065e 0x401480070086 0x202a003c2090003)) (q (w 0x99c2a1882b08be 0x417884fb0ace 0xf9c2a282b50bba 0xe340a3816b07ca) (w 0xa2004c0010292 0x46c4154019817e 0x177413385430032 0x5241e784630a8a)))) (q (q (q (w 0xbc42b3853f09f6 0x17741d940198002 0x89c0ac80a902f2 0x40a4821f044a) (w 0x196c0f98266803f 0x5242a280190bba 0x417884fb0012 0x2ac3544009890a)) (q (w 0x19439f40198002 0x7c2b381dd083a 0x40bc81cb05e2 0x52c1f38073056a) (w 0x51c291816b07ca 0x40048149071a 0x6bc23b8484803f 0x2400f8421063a))) (q (q (w 0xfea004c0010292 0x8e423482c3046a 0x4443581670966 0x18b436885f70dae) (w 0x1c5417884fb0cbe 0x40c23e401f865a 0xda445e8751087a 0x40548249032a)) (q (w 0x21c0bc849c806b 0xee01486430dde 0xdc4170808d06b5 0x12cc08383708083) (w 0x2182021c6950aca 0x6541b488bd06da 0x40548249011e 0x64c1fe834a808f))))) (q (q (q (q (w 0x423480c30536 0x11fc1c280428097 0xc3446a804b072e 0xbc429f84fb059e) (w 0xe52025c317040a 0x4328860703ae 0xbac3808494809b 0x155c085804d05ee)) (q (w 0xa419687150782 0x18a435d8042809b 0x22c10e804d0cb6 0xbc429f84fb0096) (w 0x402380050276 0xec06f8047003e 0x7e09d800908c6 0x7c2ee8035008d))) (q (q (w 0x25240c3401f8012 0x196c32e85a50aae 0x10442a181f30166 0xcb438a82f109f6) (w 0x187443440358bba 0x7cc0fb82bd06b6 0xdc40bf82f705e2 0x1420885431056)) (q (w 0x7c2a285dd006a 0xbc42b3853f09f6 0x10c200fc0010012 0x197436d833503e6) (w 0x10201dc2f10afa 0xe6c33186190c62 0xf4c40384690e1a 0xbc429f838502ce)))) (q (q (q (w 0x156c38a83130872 0x100c34a4041865a 0x232020c0410daa 0x2b4238846905be) (w 0x1a6430a86df0022 0x10432f862d0d86 0xc4c21c82f10a7e 0x7e00f84848083)) (q (w 0x2021c4650001 0x9040004047835a 0x1360a480008097 0x2027c0a90001) (w 0x87c0004057843a 0x16e111800080b3 0x202ec2210001 0x89400040638492))) (q (q (w 0x1de00381a680cf 0x203dc0070281 0x514000407f835e 0x21610c80008107) (w 0x2046c2470001 0xe44000408f8436 0x26e37880008133 0x2050c0070741)) (q (w 0x11d400040a38242 0x2a60af8000814f 0x2055c7890001 0x77400040b18f5a) (w 0x2f62208000816b 0x205fc3730001 0x1c11f40c38272 0x33e12d80008193)))))) (q (q (q (q (q (w 0x2068c4590001 0x55c00040d38836 0x36e130800081ab 0x2074c1cb0001) (w 0x99c00040eb828e 0x3ee0a7800081e7 0x2081c2430001 0x56c000410782b2)) (q (w 0x47e15180008217 0x2090c4b70001 0x4dc0004127899e 0x39607280008257) (w 0x2037c06f0001 0x5cc0004131882e 0x4d609a8000826f 0x208cc1190001))) (q (q (w 0x84c0004139838e 0x29605280008283 0x20a2c00702a5 0x1c01640018e96) (w 0xce0038032805b 0x412003c0070049 0x9609c80a9021e 0x1b6c2fa84030d2d)) (q (w 0x8601080a08153 0x147a050c26f0051 0x154a087c26f00ae 0x43c014414780ca) (w 0x7e00f84d28293 0x178a0a5c2270965 0x187432b8663040e 0x10dc0fe80d6829b)))) (q (q (q (w 0xc340f48193016a 0x9cc16781290102 0xc5c10285230106 0x7ac03a85cc81af) (w 0x37c06b80570252 0x37a0a7c52308c6 0x35c094830d0dfa 0xc5c1028273059e)) (q (w 0x2a40cc86ac81af 0x15c0278129000a 0xbc42c3814f01ae 0x4942e6400581d2) (w 0x1403f810f0153 0x7c0048101071e 0x7a40f6848a800b 0x16c13982270102))) (q (q (w 0x144c06282dc81af 0x14a418984390062 0x7b44418528821f 0x148c06b808b021e) (w 0x1fc13780a881af 0xe3c002810101ae 0x162638009003e 0xbbc1a482f3006d)) (q (w 0x572004c28d062a 0x24014401f831a 0xa140d882af0036 0x6e002800982c6) (w 0xde23f84990cc5 0xdc17884fb0295 0xc3418b82050906 0x1402e801b059e))))) (q (q (q (q (w 0x120c002401b809a 0x1c0400a832e806f 0x2a60148015810e 0xdc0a680d78a32) (w 0x28400d808b009e 0x2200dc04d071e 0x26002801b00ae 0x120c225882f0da9)) (q (w 0xc5c2438205086e 0x1400482cf061a 0x6c02b8193009a 0x33c00f81488013) (w 0x6c02b80850012 0x26002804d071e 0x53200dc1030f55 0x13c08e84830a32))) (q (q (w 0x2400280430116 0x89c0888106803f 0x472050c05900ce 0x7c05080470176) (w 0xfa004c0050012 0x2200fc8770a26 0x148c0f14009898e 0x6c12580b1026e)) (q (w 0x4740c480b500b2 0x6e02680b901b6 0x3b201fc1010011 0x6c13985230e02) (w 0x1fc05f83f48143 0x1f402e40b18906 0x5e40c4818d016a 0x6c1c780b10142)))) (q (q (q (w 0x14d422583a480fb 0xe141678483061a 0x2c403e81331192 0x1400d838f007e) (w 0x21c0f5401b8012 0x6c08e80570a46 0x1d4072403f8012 0x1d6178853f019a)) (q (w 0x44403a822700b1 0x93c0c680b5006e 0x13c2ee803f0312 0x1400d85230202) (w 0x11e407540058012 0x5c2004c38d01a6 0x2400dc16311d6 0xa340144037800a))) (q (q (w 0xdc077803f8a02 0xd201bc0050012 0x2401b805b00c6 0x20ac17b82bc8013) (w 0x2a40bc82630a86 0x2418982f10a0a 0x232446f88f0806b 0x4ec01a8133110a)) (q (w 0x24051832d0ab6 0x260218005071a 0x32c01ac4b30cbd 0x260048484806f) (w 0x65c23082bf09cd 0x115400886df096a 0x1adc32f840d0a86 0xbc42be862d0da2))))))) (q (q (q (q (q (q (w 0xc5c102832d0ab6 0xc4c282803b006e 0xd5446f86d48023 0xdc425f82cb07d2) (w 0x14fc22a818f013a 0x814196855b05e2 0x1540644059862e 0x3dc1f483ed0cc6)) (q (w 0xdc00880590372 0xe6c18985050082 0x2da008c03b01ba 0x19542f1809b0126) (w 0x12cc0da861d0cae 0xc4c282822700c6 0x1340b1803e806f 0x38c082403b800a))) (q (q (w 0x4e402d813d011a 0x62c04b403b8076 0x16942d785b10b56 0x51c17387b10b42) (w 0x38c178853f0626 0xbc401b80cf0166 0xec00480050032 0x1a42004c485098e)) (q (w 0x12d4331403b82fe 0x6a01fc8790caa 0xe5200dc56502f2 0x1bbc014404180f2) (w 0x2404580410b82 0x237c3284041898e 0x11f202ac65b0caa 0x11841d68449069e)))) (q (q (q (w 0xbc42be8413082a 0x237c34c405987ce 0x162031c6d10d6e 0x18c02cc56503e6) (w 0x118c06f80dd00aa 0x4ec026808f0022 0x14196855b0012 0x1f7c29440118082)) (q (w 0x10e406280290062 0x159430040638626 0x4740bc806300eb 0x4600480110116) (w 0x20ac0f9811b0cb5 0xc4c28283cf01e6 0x6417885670a7e 0x44020848508c6))) (q (q (w 0x11cc14f836080c7 0x3e41ec8023076a 0xcb42ad805900d6 0x82011c2f10166) (w 0x1594035802302fa 0x3041f588d28043 0xe5406280210caa 0xc6429c83130872)) (q (w 0x8617885670076 0x184447e80591049 0x37c01b80210c02 0x64178856708c6) (w 0x22c03180110082 0x2392010c0050012 0xe435c869d0aa2 0xc6429c83c10dda))))) (q (q (q (q (w 0xe54035832d0e2a 0x8c14786b48047 0x24401f802900da 0x4403180190042) (w 0x104004808b000a 0x4bc0a24009898e 0x3ca008c385004e 0x6618981f30a0a)) (q (w 0x117420840218cc6 0x1954189805f0a0a 0x103c01080190cae 0x24241804d079e) (w 0x24026801f000a 0x7e24180088033 0x6e00280190035 0xd8c28284530801))) (q (q (w 0x12d417e831304a2 0x195433185a506a6 0x6c30e86570c02 0x1400f8009008a) (w 0x26004804510ee 0xe14056886b0801 0x1acc35a86b90966 0x195434786250d5e)) (q (w 0xbc429f83130a0a 0x1ea00dc32d0e2a 0x2b41b7815109aa 0x198c225805500a2) (w 0x35c32b865d0ca2 0x14fc18984390036 0x6e196855b05e2 0x1dcc056886b04a9)))) (q (q (q (w 0x183430886190c0e 0x14fc00d86010bfa 0x7c196871505e2 0x6e00c8009000a) (w 0x1ac08680771081 0xb54016840109c2 0x7cc25980ad0592 0x189435786b30d72)) (q (w 0xc4c27585050d1e 0xca010c2f10a7e 0xa8448c812f095a 0x1b2c36a86db0d3a) (w 0x14fc18984eb0c62 0x4b4067402385e2 0xa4024808b0e02 0x5e40aa82270046))) (q (q (w 0x14140f985650966 0x1c2010c0210626 0xa8448c812f1062 0x197432a86510cc6) (w 0xbc429f80210cae 0x237448c80fc8043 0x182c1ee86070812 0x14e400d80210c1a)) (q (w 0x7c17883190a7e 0x131c00c8009000a 0x28c00cc1010013 0x2ba00dc005071a) (w 0x13400d80d1014a 0x3c200dc009000a 0xf0404081290326 0x1c54359869f070a)))))) (q (q (q (q (q (w 0x3a418b8205065a 0x86040832e803f 0x8434682a10021 0x10e41c2870d04f6) (w 0x1c5418c85270626 0x46074832d0ab6 0xa841b882f7013d 0x149c29f80110d2a)) (q (w 0x159c074803b0632 0x4a2008c01f05e2 0x1dcc00386090326 0x7c00886110c0e) (w 0x1e074846301be 0x4434b883906e1 0xbc429f80070122 0xd8a003c4c701d2))) (q (q (w 0x2464028812f068e 0x1a7c34682a1012a 0xc4c21c86a10d4e 0xcb42ad82f10a7e) (w 0x540c680b48023 0x182200ac1310252 0xac43b80150022 0x6c0048005000e)) (q (w 0x4a403740078032 0x6c1c7800700fe 0xa2002c009000a 0x1600280078282) (w 0x1772004c1650239 0x51c0824011809e 0x3d405a40158106 0x73c002401980ca)))) (q (q (q (w 0xe2c01780048037 0x16ba010c0d5003f 0x16f40df85ab08d6 0xd400e83b28047) (w 0x17411383130a0a 0x4d4011401d800a 0x60c00a85bd0b6e 0x89c09d81f30976)) (q (w 0x156c17885870abe 0xfd41c180d5065a 0x1742ee804b0002 0x400a891a8003) (w 0x17400e85dd0096 0x6033801b0042 0x21a00ec04d003d 0xa428682910226))) (q (q (w 0x14042801d019e 0x86021801f8002 0x16a011c0e100e5 0x44a004c01f0012) (w 0x4140128117001e 0x8400080470012 0xd5a000c01f000a 0x194432a85e30126)) (q (w 0x26300865d0cc6 0x400fc38b02dd 0x86021804d000a 0x9600081230009) (w 0x9e063800f0229 0x134012851f0051 0x9c082402b8042 0x261188008805b))))) (q (q (q (q (w 0xac004804b0059 0x14241805d044e 0x94041804d0002 0x21401380ce8013) (w 0x12c00a4025800a 0x17400485dd10ee 0x260008021004a 0x2409c80bb0045)) (q (w 0x1d2000c0050002 0x7a004c2e700c2 0x56002801d009a 0x1a40628031002d) (w 0x2418c8395093e 0x3840a18291001a 0xa400280010116 0x50c212813e8013))) (q (q (w 0x3601480050012 0x23c4442819f112d 0xcb42ad80530266 0x4402b813b0036) (w 0x13400a800d0002 0x401e88768003 0x6002800d01c2 0x3c006c42501cd)) (q (w 0x5608e80e10a52 0x3fc08982010111 0x2c00780031136 0x47407085290a26) (w 0x4002800901b2 0xc00a80048007 0x30c44140018002 0x134039805b02ca)))) (q (q (q (w 0x124c084838b014e 0x101a001c0050002 0x21dc39f83bb077e 0x3ec0f4800f03da) (w 0x5e400c813d0006 0x13405380730232 0x42407484930716 0x5da001c0050002)) (q (w 0x124c05e80ab023e 0xc6c00884268013 0xeec0e283cd04e2 0x4840bb8495024e) (w 0x7b40948009023e 0x124c001807f017a 0x4aa001c0050002 0xe2c1dc81ef0026))) (q (q (w 0x4249804d0106 0x30c4a74009800a 0x1cc085818903ca 0x400184930012) (w 0x340434009800a 0xc00480990242 0x1c00280010926 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h23 h32 h44 h48 h55 h59 h60 h61 h67 h95 h96 h97 h112 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u42 := (R u60 (R u48 (R u44 Z2235 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2240 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457739 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z1442 u96 96) u124 124),Z2783,Z3964⟩,⟨(R u67 Z558 67),Z1777,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4088⟩,⟨(R u82 Z909 82),(R Z2034 u36 36),Z3617,(R u82 Z909 82)⟩,⟨(R u32 Z1200 32),(R (R u48 Z2459 48) u64 64),Z3861,(R u32 Z1200 32)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1496 u95 95) u125 125),(R u128 Z2900 128),Z3993⟩,⟨Z634,Z1866,Z3339,(R Z4116 u43 43)⟩,⟨(R u67 Z962 67),(R u98 Z2148 98),Z3682,(R u67 Z962 67)⟩,⟨Z1254,(R u98 (R u82 Z2583 82) 98),Z3898,Z1254⟩⟩,⟨⟨Z334,Z1532,(R (R Z2959 u123 123) u125 125),(R Z4027 u23 23)⟩,⟨Z735,(R u34 Z1910 34),Z3495,Z4144⟩,⟨(R Z1044 u23 23),(R Z2302 u61 61),Z3762,(R Z1044 u23 23)⟩,⟨(R u18 Z1303 18),(R u60 Z2652 60),(R Z3919 u12 12),(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z426 1),(R (R u32 Z1630 32) u64 64),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4047⟩,⟨(R u48 Z786 48),Z1971,Z3561,Z4166⟩,⟨(R u82 Z1108 82),Z2361,Z3816,(R u82 Z1108 82)⟩,⟨Z1381,(R (R Z2747 u119 119) u125 125),(R Z3943 u23 23),Z1381⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1447,Z2800,(R Z3970 u43 43)⟩,⟨(R Z616 u108 108),(R u67 Z1781 67),Z3318,Z4097⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2044,Z3632,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1212,Z2512,Z3874,Z1212⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1501 32),(R Z2908 u119 119),Z4005⟩,⟨Z654,Z1874,Z3424,(R Z4120 u43 43)⟩,⟨(R u18 Z981 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3692,(R u18 Z981 18)⟩,⟨Z1262,Z2597,Z3904,Z1262⟩⟩,⟨⟨(R u67 Z344 67),Z1536,Z2965,(R Z4031 u23 23)⟩,⟨Z750,(R u34 Z1918 34),Z3505,Z4148⟩,⟨Z1064,(R (R Z2325 u111 111) u125 125),Z3773,Z1064⟩,⟨(R u82 Z1323 82),Z2679,(R Z3926 u12 12),(R u82 Z1323 82)⟩⟩,⟨⟨Z512,(R u34 (R u1 Z1668 1) 34),Z3197,(R Z4054 u43 43)⟩,⟨Z804,(R Z1984 u55 55),Z3578,Z804⟩,⟨Z1156,Z2365,Z3829,Z1156⟩,⟨(R (R Z1392 u95 95) u123 123),Z2755,Z3949,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z1469 u61 61),Z2871,Z3975⟩,⟨Z621,(R u67 Z1792 67),Z3324,Z4106⟩,⟨(R (R Z940 u3 3) u23 23),(R (R Z2086 u42 42) u43 43),Z3639,(R (R Z940 u3 3) u23 23)⟩,⟨(R Z1234 u96 96),(R (R Z2538 u81 81) u97 97),Z3882,(R Z1234 u96 96)⟩⟩,⟨⟨Z300,Z1507,(R (R Z2933 u59 59) u61 61),Z4015⟩,⟨(R (R Z669 u69 69) u73 73),Z1881,Z3462,Z4126⟩,⟨(R u82 Z1000 82),(R (R Z2222 u111 111) u123 123),Z3706,(R u82 Z1000 82)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2619 u55 55) u59 59),Z3910,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z399,(R u63 (R u32 Z1563 32) 63),(R Z2990 u42 42),Z4038⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1937 98),Z3521,Z4154⟩,⟨(R u18 Z1081 18),(R u48 Z2331 48),Z3789,(R u18 Z1081 18)⟩,⟨(R u82 Z1332 82),Z2706,(R Z3933 u12 12),(R u82 Z1332 82)⟩⟩,⟨⟨Z544,(R u98 Z1736 98),(R (R Z3201 u61 61) u64 64),Z4059⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z2010 u111 111) u119 119),Z3593,(R (R Z829 u96 96) u112 112)⟩,⟨(R Z1178 u119 119),(R u63 (R u48 Z2390 48) 63),Z3835,(R Z1178 u119 119)⟩,⟨(R u32 Z1399 32),Z2762,Z3954,(R u32 Z1399 32)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1478,(R (R Z2880 u55 55) u64 64),Z3980⟩,⟨Z630,(R u98 Z1841 98),Z3331,Z4110⟩,⟨(R u67 Z951 67),Z2102,Z3649,(R u67 Z951 67)⟩,⟨Z1242,(R u34 (R u18 Z2557 18) 34),Z3886,Z1242⟩⟩,⟨⟨(R (R Z323 u3 3) u23 23),(R u32 Z1514 32),Z2946,(R Z4022 u23 23)⟩,⟨Z695,(R (R Z1901 u69 69) u97 97),Z3488,Z4132⟩,⟨(R u82 Z1012 82),Z2285,Z3739,(R u82 Z1012 82)⟩,⟨(R u18 Z1293 18),(R (R Z2642 u119 119) u123 123),Z3914,(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z420 1),(R u32 Z1620 32),(R Z3017 u124 124),Z4043⟩,⟨Z777,(R u98 Z1948 98),Z3547,Z4159⟩,⟨(R u18 Z1089 18),(R u48 Z2343 48),Z3803,(R u18 Z1089 18)⟩,⟨(R Z1363 u59 59),(R (R Z2724 u55 55) u61 61),(R Z3937 u12 12),(R Z1363 u59 59)⟩⟩,⟨⟨Z548,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 Z3218 128),Z4064⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2020 48),Z3613,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1182,(R u63 Z2402 63),Z3849,Z1182⟩,⟨(R u60 (R u32 Z1412 32) 60),Z2778,Z3958,(R u60 (R u32 Z1412 32) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R Z1443 u96 96) u124 124),Z2787,Z3965⟩,⟨Z612,Z1778,(R u128 (R u127 Z3292 127) 128),Z4091⟩,⟨(R u82 Z910 82),Z2040,Z3618,(R u82 Z910 82)⟩,⟨(R u32 Z1202 32),Z2488,Z3866,(R u32 Z1202 32)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1497 u95 95) u125 125),(R u128 Z2902 128),(R Z3995 u43 43)⟩,⟨Z643,Z1867,Z3341,(R Z4117 u43 43)⟩,⟨(R u67 Z963 67),(R u98 Z2151 98),Z3683,(R u67 Z963 67)⟩,⟨Z1256,(R u98 (R u82 Z2586 82) 98),(R Z3900 u23 23),Z1256⟩⟩,⟨⟨Z335,Z1533,(R (R Z2960 u123 123) u125 125),(R Z4028 u23 23)⟩,⟨Z747,(R u34 Z1911 34),Z3496,Z4145⟩,⟨(R Z1046 u23 23),Z2309,Z3763,(R Z1046 u23 23)⟩,⟨(R u18 Z1306 18),(R u60 Z2656 60),(R (R Z3922 u12 12) u23 23),(R u18 Z1306 18)⟩⟩,⟨⟨Z497,(R (R u32 Z1631 32) u64 64),Z3177,Z4049⟩,⟨(R u48 (R u32 Z787 32) 48),(R Z1979 u55 55),Z3572,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u82 Z1109 82),Z2362,Z3817,(R u82 Z1109 82)⟩,⟨(R Z1388 u95 95),(R (R Z2748 u119 119) u125 125),Z3944,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1452,Z2802,Z3971⟩,⟨Z618,Z1789,Z3319,Z4101⟩,⟨Z917,Z2047,Z3633,Z917⟩,⟨Z1214,Z2513,Z3875,Z1214⟩⟩,⟨⟨Z287,(R u32 Z1502 32),Z2912,Z4007⟩,⟨Z660,Z1875,Z3445,(R Z4121 u43 43)⟩,⟨(R u18 Z983 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3697,(R u18 Z983 18)⟩,⟨Z1265,Z2598,Z3906,Z1265⟩⟩,⟨⟨(R u67 Z345 67),(R Z1552 u96 96),(R u60 Z2966 60),(R Z4033 u23 23)⟩,⟨Z751,(R u34 Z1922 34),Z3506,Z4151⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2326 u111 111) u125 125),Z3774,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1325 82),Z2680,(R Z3928 u12 12),(R u82 Z1325 82)⟩⟩,⟨⟨Z524,(R u34 (R u1 Z1669 1) 34),(R (R Z3198 u61 61) u64 64),Z4055⟩,⟨Z805,(R (R Z2005 u111 111) u119 119),Z3579,Z805⟩,⟨Z1158,Z2374,Z3830,Z1158⟩,⟨(R (R Z1393 u95 95) u123 123),Z2756,(R Z3950 u43 43),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R Z1470 u61 61),Z2872,Z3976⟩,⟨Z622,(R u98 Z1826 98),Z3325,Z4107⟩,⟨Z948,(R (R Z2088 u42 42) u43 43),Z3641,Z948⟩,⟨Z1235,(R (R Z2539 u81 81) u97 97),Z3883,Z1235⟩⟩,⟨⟨Z302,Z1509,(R (R Z2934 u59 59) u61 61),(R Z4017 u23 23)⟩,⟨(R (R Z670 u69 69) u73 73),Z1886,Z3463,Z4127⟩,⟨(R u82 Z1007 82),Z2276,Z3733,(R u82 Z1007 82)⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2620 u55 55) u59 59),Z3911,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z400,(R u63 Z1569 63),Z2997,(R Z4039 u43 43)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1942 98),Z3524,Z4155⟩,⟨(R u18 Z1083 18),(R u48 Z2332 48),Z3791,(R u18 Z1083 18)⟩,⟨Z1341,Z2707,(R Z3934 u12 12),Z1341⟩⟩,⟨⟨Z545,(R u98 Z1739 98),(R u128 Z3214 128),Z4060⟩,⟨(R u18 (R u1 Z833 1) 18),Z2011,Z3594,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 (R u48 Z2392 48) 63),Z3837,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z2767,Z3955,(R u60 (R u32 Z1401 32) 60)⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z1481,(R (R Z2881 u55 55) u64 64),(R Z3981 u23 23)⟩,⟨Z631,Z1852,Z3333,Z4111⟩,⟨Z952,(R (R Z2112 u73 73) u97 97),Z3661,Z952⟩,⟨Z1247,(R u34 (R u18 Z2560 18) 34),(R Z3895 u12 12),Z1247⟩⟩,⟨⟨(R u67 Z331 67),(R u32 Z1515 32),Z2947,(R (R Z4023 u23 23) u43 43)⟩,⟨Z720,(R (R Z1903 u69 69) u97 97),Z3489,Z4141⟩,⟨Z1023,(R Z2297 u61 61),Z3745,Z1023⟩,⟨(R u18 Z1297 18),(R (R Z2645 u119 119) u123 123),Z3915,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z421 1),(R u32 Z1623 32),(R u60 (R u44 Z3085 44) 60),Z4044⟩,⟨(R u32 Z780 32),Z1958,Z3553,Z4161⟩,⟨(R u18 Z1094 18),(R u48 Z2344 48),Z3806,(R u18 Z1094 18)⟩,⟨(R Z1364 u59 59),(R (R Z2726 u55 55) u61 61),(R Z3939 u12 12),(R Z1364 u59 59)⟩⟩,⟨⟨(R u67 Z555 67),Z1746,(R u128 Z3219 128),Z4079⟩,⟨(R u18 (R Z900 u2 2) 18),(R u48 Z2025 48),Z3614,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1196 32),(R u48 (R u44 Z2446 44) 48),Z3854,(R u32 Z1196 32)⟩,⟨Z1423,Z2779,Z3960,Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R Z1445 u96 96) u124 124),Z2788,Z3967⟩,⟨(R Z613 u108 108),(R u67 Z1779 67),(R u128 (R (R (R Z3316 u96 96) u112 112) u124 124) 128),Z4093⟩,⟨(R u82 Z912 82),Z2041,Z3619,(R u82 Z912 82)⟩,⟨(R Z1205 u23 23),Z2499,Z3868,(R Z1205 u23 23)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1499 u95 95) u125 125),(R u128 Z2903 128),Z3997⟩,⟨Z647,Z1868,Z3384,(R Z4118 u43 43)⟩,⟨Z970,(R u98 Z2152 98),Z3684,Z970⟩,⟨Z1259,(R u98 (R u82 Z2587 82) 98),Z3901,Z1259⟩⟩,⟨⟨Z336,Z1534,(R (R Z2961 u123 123) u125 125),(R Z4029 u23 23)⟩,⟨Z748,(R u34 Z1916 34),Z3498,Z4146⟩,⟨Z1051,Z2320,Z3764,Z1051⟩,⟨(R u82 Z1316 82),(R u60 Z2665 60),(R Z3923 u12 12),(R u82 Z1316 82)⟩⟩,⟨⟨Z498,(R u34 (R u1 Z1663 1) 34),Z3195,Z4051⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z1982 u55 55),Z3574,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u82 Z1113 82),Z2363,Z3823,(R u82 Z1113 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2752 u119 119) u125 125),Z3945,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1453,Z2805,Z3973⟩,⟨Z619,(R u67 Z1790 67),Z3321,(R Z4103 u43 43)⟩,⟨Z926,Z2064,Z3635,Z926⟩,⟨Z1215,Z2525,Z3880,Z1215⟩⟩,⟨⟨Z288,(R u32 Z1503 32),Z2921,Z4009⟩,⟨(R (R Z665 u69 69) u73 73),Z1877,Z3456,(R Z4123 u43 43)⟩,⟨(R u82 Z997 82),(R (R Z2220 u108 108) u123 123),Z3703,(R u82 Z997 82)⟩,⟨Z1268,(R (R Z2615 u55 55) u59 59),(R Z3907 u43 43),Z1268⟩⟩,⟨⟨Z346,(R u63 (R u32 Z1557 32) 63),(R u60 Z2969 60),Z4034⟩,⟨Z752,(R u98 Z1932 98),Z3517,Z4152⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2328 u111 111) u125 125),Z3784,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1328 82),(R Z2699 u124 124),(R (R Z3929 u12 12) u43 43),(R u82 Z1328 82)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u12 12) u43 43),(R (R (R u34 (R Z1729 u2 2) 34) u36 36) u42 42),(R (R Z3199 u61 61) u64 64),Z4057⟩,⟨Z808,(R (R Z2008 u111 111) u119 119),Z3589,Z808⟩,⟨(R Z1176 u95 95),Z2375,Z3832,(R Z1176 u95 95)⟩,⟨Z1394,Z2757,Z3951,Z1394⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R Z1471 u61 61),Z2875,Z3977⟩,⟨Z625,(R u98 Z1828 98),Z3327,Z4108⟩,⟨(R u67 Z949 67),Z2091,Z3642,(R u67 Z949 67)⟩,⟨Z1236,Z2541,Z3884,Z1236⟩⟩,⟨⟨Z309,(R u32 Z1512 32),(R (R Z2935 u59 59) u61 61),(R Z4018 u23 23)⟩,⟨Z671,Z1892,Z3465,Z4128⟩,⟨(R u82 Z1009 82),Z2281,Z3735,(R u82 Z1009 82)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2636,Z3912,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z403,(R u63 Z1572 63),Z2998,Z4040⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1943 98),Z3525,Z4157⟩,⟨(R u18 Z1087 18),(R u48 Z2333 48),Z3794,(R u18 Z1087 18)⟩,⟨Z1344,(R (R Z2721 u55 55) u61 61),(R Z3935 u12 12),Z1344⟩⟩,⟨⟨(R u67 Z546 67),(R u98 Z1740 98),(R u128 Z3215 128),Z4061⟩,⟨(R u18 (R u1 Z836 1) 18),(R u48 Z2013 48),Z3596,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2396 63),Z3839,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u60 Z1403 60),Z2768,Z3956,(R u60 Z1403 60)⟩⟩⟩,⟨⟨⟨Z185,Z1490,(R (R Z2883 u55 55) u64 64),Z3983⟩,⟨Z632,Z1854,Z3335,Z4113⟩,⟨(R u67 Z960 67),(R (R Z2114 u73 73) u97 97),Z3663,(R u67 Z960 67)⟩,⟨Z1248,(R u34 (R u18 Z2561 18) 34),Z3896,Z1248⟩⟩,⟨⟨(R u67 Z332 67),(R u32 Z1516 32),Z2948,(R Z4024 u23 23)⟩,⟨Z724,Z1905,Z3491,Z4142⟩,⟨Z1032,(R Z2299 u61 61),Z3756,Z1032⟩,⟨(R u18 Z1299 18),(R (R Z2646 u119 119) u123 123),Z3917,(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z423 1),(R (R u32 Z1628 32) u64 64),(R u60 (R u44 Z3087 44) 60),Z4045⟩,⟨(R u48 Z781 48),Z1959,Z3559,Z4162⟩,⟨(R u82 Z1103 82),(R u48 Z2345 48),Z3810,(R u82 Z1103 82)⟩,⟨(R Z1366 u59 59),Z2736,Z3940,(R Z1366 u59 59)⟩⟩,⟨⟨(R u67 Z556 67),(R (R (R Z1768 u3 3) u36 36) u43 43),(R Z3228 u125 125),(R Z4081 u43 43)⟩,⟨(R u82 Z906 82),(R u48 Z2026 48),Z3615,(R u82 Z906 82)⟩,⟨(R u32 Z1197 32),(R u48 (R u44 Z2448 44) 48),Z3858,(R u32 Z1197 32)⟩,⟨Z1428,Z2781,Z3961,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z1446 u96 96) u124 124),Z2789,Z3969⟩,⟨(R Z615 u108 108),Z1780,Z3317,Z4095⟩,⟨(R u82 Z914 82),Z2043,Z3620,(R u82 Z914 82)⟩,⟨Z1211,Z2511,Z3873,Z1211⟩⟩,⟨⟨(R u1 Z212 1),Z1500,(R u128 Z2905 128),Z4002⟩,⟨Z648,Z1872,Z3385,(R Z4119 u43 43)⟩,⟨(R u18 Z971 18),Z2211,Z3686,(R u18 Z971 18)⟩,⟨Z1260,Z2594,Z3902,Z1260⟩⟩,⟨⟨(R u67 Z343 67),Z1535,(R (R Z2964 u123 123) u125 125),(R Z4030 u23 23)⟩,⟨Z749,(R u34 Z1917 34),Z3500,Z4147⟩,⟨Z1053,(R (R Z2323 u111 111) u125 125),Z3765,Z1053⟩,⟨(R u82 Z1319 82),(R Z2670 u36 36),(R Z3924 u12 12),(R u82 Z1319 82)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u34 (R u1 Z1666 1) 34),Z3196,Z4053⟩,⟨(R u48 (R u32 Z797 32) 48),(R Z1983 u55 55),Z3575,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u82 Z1115 82),Z2364,Z3826,(R u82 Z1115 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2753,Z3947,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1464,Z2859,Z3974⟩,⟨Z620,(R u67 Z1791 67),Z3323,Z4104⟩,⟨(R (R Z938 u3 3) u23 23),Z2083,Z3637,(R (R Z938 u3 3) u23 23)⟩,⟨Z1218,(R (R Z2537 u81 81) u97 97),Z3881,Z1218⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u32 Z1504 32),Z2932,Z4011⟩,⟨(R (R Z666 u69 69) u73 73),Z1880,Z3460,Z4125⟩,⟨(R u82 Z998 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3704,(R u82 Z998 82)⟩,⟨Z1274,(R (R Z2616 u55 55) u59 59),Z3908,Z1274⟩⟩,⟨⟨Z353,(R u63 (R u32 Z1560 32) 63),(R u60 Z2978 60),Z4036⟩,⟨(R Z772 u111 111),(R u98 Z1936 98),Z3519,Z4153⟩,⟨(R u18 Z1077 18),Z2329,Z3787,(R u18 Z1077 18)⟩,⟨(R u82 Z1329 82),Z2700,(R Z3930 u12 12),(R u82 Z1329 82)⟩⟩,⟨⟨(R u67 Z543 67),(R u98 Z1735 98),(R (R Z3200 u61 61) u64 64),Z4058⟩,⟨Z814,(R (R Z2009 u111 111) u119 119),Z3591,Z814⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 (R u48 Z2385 48) 63),Z3833,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 Z1395 32),Z2761,Z3953,(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R Z1473 u61 61),Z2878,Z3978⟩,⟨Z628,(R u98 Z1837 98),Z3328,Z4109⟩,⟨Z950,Z2093,Z3644,Z950⟩,⟨Z1239,(R u34 (R u18 Z2551 18) 34),Z3885,Z1239⟩⟩,⟨⟨Z315,(R u32 Z1513 32),(R (R Z2938 u59 59) u61 61),(R Z4020 u23 23)⟩,⟨Z694,(R (R Z1900 u69 69) u97 97),Z3467,Z4129⟩,⟨(R u82 Z1011 82),Z2283,Z3738,(R u82 Z1011 82)⟩,⟨(R u18 Z1290 18),(R (R Z2641 u119 119) u123 123),Z3913,(R u18 Z1290 18)⟩⟩,⟨⟨Z404,(R u32 Z1617 32),(R Z3015 u124 124),Z4042⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1944 98),Z3546,Z4158⟩,⟨(R u18 Z1088 18),Z2339,Z3801,(R u18 Z1088 18)⟩,⟨Z1349,(R (R Z2722 u55 55) u61 61),(R Z3936 u12 12),Z1349⟩⟩,⟨⟨(R u67 Z547 67),(R u98 Z1742 98),(R u128 Z3216 128),Z4062⟩,⟨(R u18 (R u1 Z838 1) 18),(R u48 Z2019 48),Z3602,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2398 63),Z3841,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z2776,Z3957,(R u60 (R u32 Z1407 32) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z1495 u95 95) u125 125),(R (R Z2884 u55 55) u64 64),Z3985⟩,⟨Z633,Z1855,Z3337,(R Z4114 u43 43)⟩,⟨Z961,(R (R Z2115 u73 73) u97 97),Z3665,Z961⟩,⟨Z1251,(R u98 (R u82 Z2577 82) 98),Z3897,Z1251⟩⟩,⟨⟨(R u67 Z333 67),Z1525,Z2958,(R Z4026 u23 23)⟩,⟨Z726,(R u34 Z1906 34),Z3493,Z4143⟩,⟨Z1043,(R Z2300 u61 61),Z3758,Z1043⟩,⟨(R u18 Z1302 18),Z2647,(R Z3918 u12 12),(R u18 Z1302 18)⟩⟩,⟨⟨(R u1 Z424 1),(R (R u32 Z1629 32) u64 64),(R u60 (R u44 Z3091 44) 60),Z4046⟩,⟨(R u32 Z785 32),Z1962,Z3560,Z4164⟩,⟨(R u82 Z1107 82),(R Z2354 u42 42),Z3813,(R u82 Z1107 82)⟩,⟨(R Z1367 u59 59),Z2745,Z3941,(R Z1367 u59 59)⟩⟩,⟨⟨Z557,(R (R (R Z1770 u3 3) u36 36) u43 43),(R u63 Z3246 63),Z4083⟩,⟨(R u82 Z907 82),(R u48 Z2031 48),Z3616,(R u82 Z907 82)⟩,⟨(R u32 Z1199 32),(R u48 (R u44 Z2453 44) 48),Z3860,(R u32 Z1199 32)⟩,⟨(R Z1441 u96 96),Z2782,(R Z3963 u23 23),(R Z1441 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
