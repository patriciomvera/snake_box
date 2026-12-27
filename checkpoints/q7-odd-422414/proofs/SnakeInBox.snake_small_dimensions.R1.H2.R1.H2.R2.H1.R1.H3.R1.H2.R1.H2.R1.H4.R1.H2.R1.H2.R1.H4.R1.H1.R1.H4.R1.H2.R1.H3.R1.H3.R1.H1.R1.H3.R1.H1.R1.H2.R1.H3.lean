import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 16912449571) (lf 155659) (lf 155659)) (lf 1368103) (lf 8781587041621250719886) (lf 134706483716275)) (node (node (lf 25840603750407) (lf 13825163342) (lf 25840603750407) (lf 25840603750407)) (lf 1071953480082866318) (lf 1540279456911474758) (lf 3293443)) (node (lf 47830836387863) (lf 100617327796375) (lf 139103322218653) (lf 3539297)) (node (lf 121506572230805) (lf 127007486189767) (lf 128108608430249) (lf 123155503644696))) (node (node (node (lf 11208302727) (lf 138550143057966) (lf 11208302727) (lf 11208302727)) (lf 3825606697) (lf 123709085573325) (lf 139104933028021)) (node (node (lf 113811198697611) (lf 15033172058) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849681) (lf 1777753) (lf 3326245)) (node (lf 100615582834823) (lf 136901614297241) (lf 6510321745) (lf 3441009)) (node (lf 122606218076311) (lf 14564270279) (lf 15235375275) (lf 117658213859356))) (node (node (node (lf 110512261177481) (lf 113262180548666) (lf 110512261177481) (lf 110512261177481)) (lf 102815948431499) (lf 8855446076609906966728) (lf 136905574121688)) (node (node (lf 114908697043081) (lf 16242221170) (lf 114908697043081) (lf 114908697043081)) (lf 102816619585683) (lf 136903762043081) (lf 3522871)) (node (lf 3825410071) (lf 102816283967642) (lf 860261) (lf 3187075)) (node (lf 4362330129) (lf 13893197963) (lf 139104396091597) (lf 10603749406))) (node (node (node (lf 13624500363) (lf 827456) (lf 13624500363) (lf 13624500363)) (lf 12685025453) (lf 1744981) (lf 139104664527069)) (node (lf 12013723795) (lf 12685090997) (lf 6107586635) (lf 3457359)) (node (lf 50029859659787) (lf 811075) (lf 1071984270166999238) (lf 126453501706256)) (node (lf 1368227) (lf 8707854109071898132620) (lf 1657386792527921232) (lf 12483584058)))) (node (node (node (node (lf 1138823) (lf 11677466670) (lf 1138823) (lf 1138823)) (lf 96218610196615) (lf 1712209) (lf 134156727894194)) (node (node (lf 81605370651179753903570950) (lf 131955220676686) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 35737416622125) (lf 122610110882003) (lf 3482023)) (node (lf 47832446984211) (lf 100617260679318) (lf 1008927826794610844) (lf 3342691)) (node (lf 103914386137229) (lf 127007083520135) (lf 136904835670185) (lf 133051108442136))) (node (node (node (lf 13355835527) (lf 113261912113206) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 132505178595529) (lf 9150688575524852891828)) (node (node (lf 113811198828687) (lf 16107044954) (lf 113811198828687) (lf 113811198828687)) (lf 1080961229026328744) (lf 53332287348761) (lf 3440943)) (node (lf 118208171532435) (lf 1116994424628740264) (lf 123710025212113) (lf 3539313)) (node (lf 999886538786652302) (lf 15638077641) (lf 129757540335786) (lf 15369207836))) (node (node (node (lf 2885804043) (lf 12483076154) (lf 2885804043) (lf 2885804043)) (lf 12550791339) (lf 8855446076609772716176) (lf 1024115)) (node (node (lf 7674638247921714299016) (lf 131956831289446) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 6863008549520194945170) (lf 123709622493337) (lf 3473729)) (node (lf 119309428007063) (lf 103916399599773) (lf 1908965) (lf 85771570872336)) (node (lf 4362313753) (lf 7315529805) (lf 9298240007367613317292) (lf 123155906297886))) (node (node (node (lf 95118293049483) (lf 16241279040) (lf 95118293049483) (lf 95118293049483)) (lf 15906349229) (lf 14832804051) (lf 139104597410012)) (node (lf 14161436819) (lf 16443220149) (lf 53332555817045) (lf 3342675)) (node (lf 102815008792731) (lf 1745097) (lf 1071984270166769830) (lf 138548129792016)) (node (lf 827437) (lf 1504246261309030414) (lf 132507192074449) (lf 1335363)))) (node (node (node (node (lf 1335435) (lf 11677679662) (lf 1335435) (lf 1335435)) (lf 127004935774343) (lf 62127843434569) (lf 112434676543674628493180980)) (node (node (lf 87420906365063) (lf 14362034262) (lf 87420906365063) (lf 87420906365063)) (lf 35737416622097) (lf 122609976631447) (lf 3211543)) (node (lf 47832446984199) (lf 66524816023607) (lf 15101321431) (lf 3506535)) (node (lf 846763051944411276) (lf 127008023044231) (lf 9150666052578913616040) (lf 10469269532))) (node (node (node (lf 7305658333200028598407) (lf 15369420854) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416524425) (lf 132505178595473) (lf 1693419988130267224)) (node (node (lf 7600842271574514024582) (lf 15033213024) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1466419) (lf 66526963769417) (lf 3162419)) (node (lf 118209782210711) (lf 103916399648939) (lf 123709958095056) (lf 3342709)) (node (lf 999886538786652302) (lf 15638012041) (lf 68727060930605) (lf 136349911810076))) (node (node (node (lf 10403029131) (lf 133053390143546) (lf 10403029131) (lf 10403029131)) (lf 3288703019) (lf 63228026216531) (lf 942139)) (node (node (lf 3422740499) (lf 136355548954736) (lf 3422740499) (lf 3422740499)) (lf 3825639475) (lf 136904298930329) (lf 3178821)) (node (lf 972861642219094152) (lf 139100905906333) (lf 1612345848116297798) (lf 100065222246416)) (node (lf 6510092317) (lf 15906480331) (lf 16175194287) (lf 131951999451166))) (node (node (node (lf 918828891648401546) (lf 14362001475) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360113478899417126) (lf 16443449557) (lf 1139544861982818492)) (node (lf 99516339626131) (lf 31339772698647) (lf 68725718605853) (lf 3490135)) (node (lf 102815008776331) (lf 1876181) (lf 62129454243913) (lf 95667712540696)) (node (lf 1482915) (lf 114912858300559) (lf 132506789224625) (lf 1335386)))) (node (node (node (node (lf 1543626759) (lf 126455514972206) (lf 1543626759) (lf 1543626759)) (lf 127005875298439) (lf 62128917192781) (lf 139104664576213)) (node (node (lf 113810124972175) (lf 131955757547606) (lf 113810124972175) (lf 113810124972175)) (lf 97318524526737) (lf 999917878962176150) (lf 3522847)) (node (lf 118207768879251) (lf 101717107974297) (lf 14967038111) (lf 3309933)) (node (lf 8117414155484147122316) (lf 1035945575462789254) (lf 15906660555) (lf 102265050841116))) (node (node (node (lf 92919001325703) (lf 136351656640566) (lf 92919001325703) (lf 92919001325703)) (lf 10994520700901422022666) (lf 132506252353737) (lf 136905641238745)) (node (node (lf 97316511015053) (lf 133055940280416) (lf 97316511015053) (lf 97316511015053)) (lf 133602945179827) (lf 119311441764505) (lf 3359031)) (node (lf 7896026202252887867526) (lf 103366643826858) (lf 13060808269526108487714) (lf 3449251)) (node (lf 6509813789) (lf 50033081278475) (lf 16175177901) (lf 95668115193886))) (node (node (node (lf 11476787339) (lf 13825065024) (lf 11476787339) (lf 11476787339)) (lf 11879686315) (lf 118211795902611) (lf 8389566557)) (node (node (lf 10403094675) (lf 138555109113976) (lf 10403094675) (lf 10403094675)) (lf 12416622771) (lf 9150562459341049888920) (lf 3244363)) (node (lf 972878684850651272) (lf 1441187618913452080) (lf 128108608643271) (lf 113259361976336)) (node (lf 6510092305) (lf 14027432077) (lf 16040911055) (lf 11677319203))) (node (node (node (lf 43432789811215) (lf 15435874371) (lf 43432789811215) (lf 43432789811215)) (lf 97318524510375) (lf 16443416725) (lf 3187075)) (node (lf 954862087250813074) (lf 1396146124410372118) (lf 139103322218709) (lf 3440993)) (node (lf 837755303000948874) (lf 56630687899719) (lf 132506789404873) (lf 10201096216)) (node (lf 1482925) (lf 122609439694991) (lf 1085498367650955440) (lf 15436374118))))) (node (node (node (node (node (lf 548875) (lf 16912769148) (lf 548875) (lf 548875)) (lf 30239724216359) (lf 8781650092566125297806) (lf 134706483585203)) (node (node (lf 43432789794823) (lf 123159127523406) (lf 43432789794823) (lf 43432789794823)) (lf 1071953480082833550) (lf 1540279456911474710) (lf 3326211)) (node (lf 47832447000599) (lf 101167352135846) (lf 139103053717661) (lf 3162467)) (node (lf 103914386186381) (lf 113812943986823) (lf 136905372803273) (lf 15369175064))) (node (node (node (lf 13355786375) (lf 102266795671606) (lf 13355786375) (lf 13355786375)) (lf 11879653543) (lf 132505178595533) (lf 136905641074869)) (node (node (lf 96217938911367) (lf 827482) (lf 96217938911367) (lf 96217938911367)) (lf 132503030833297) (lf 53332287348821) (lf 3162411)) (node (lf 118207768879239) (lf 136901614280857) (lf 6510288977) (lf 3457393)) (node (lf 122606218076303) (lf 15638012103) (lf 130857723248842) (lf 10469720092))) (node (node (node (lf 110512261243017) (lf 117660227125306) (lf 110512261243017) (lf 110512261243017)) (lf 12550774955) (lf 8265082710607389065360) (lf 136905574121656)) (node (node (lf 114910844559501) (lf 16644874360) (lf 114910844559501) (lf 114910844559501)) (lf 133603213631667) (lf 119311441666201) (lf 3350935)) (node (lf 5972893719) (lf 1548349) (lf 893029) (lf 3219847)) (node (lf 6509813777) (lf 113263389532298) (lf 139104396091565) (lf 113260301500446))) (node (node (node (lf 7453250302387237781643) (lf 1876032) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879686285) (lf 6241820755) (lf 139104664527037)) (node (lf 14161207443) (lf 12416622741) (lf 6107586587) (lf 3490127)) (node (lf 50031738740763) (lf 696397) (lf 1071984270166999206) (lf 131951059927056)) (node (lf 1400995) (lf 1695823) (lf 1657386792527921200) (lf 524323)))) (node (node (node (node (lf 1204359) (lf 11677491246) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 53331750412365) (lf 134156727763122)) (node (node (lf 87420906365067) (lf 133054732320846) (lf 87420906365067) (lf 87420906365067)) (lf 62125695688749) (lf 119311441748167) (lf 3514795)) (node (lf 30238650327047) (lf 1515577) (lf 1135030266232471708) (lf 3359079)) (node (lf 121506572181645) (lf 127008023109831) (lf 9150666052579048063144) (lf 136349643374616))) (node (node (node (lf 11208417415) (lf 117659958689846) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 114912858284177) (lf 9298262528114529304756)) (node (node (lf 7600770206283894702214) (lf 16241279066) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1080961229026328720) (lf 66526426882121) (lf 3457327)) (node (lf 118209782145171) (lf 1116994424494424216) (lf 123710025179345) (lf 3178869)) (node (lf 122056462254230) (lf 14027399305) (lf 130857051963562) (lf 126454307012636))) (node (node (node (lf 5033287691) (lf 15369453626) (lf 5033287691) (lf 5033287691)) (lf 11745452171) (lf 1728595) (lf 1024091)) (node (node (lf 936845489248256140) (lf 136354877866086) (lf 936845489248256140) (lf 936845489248256140)) (lf 8929043885775664726162) (lf 136903762026649) (lf 3506497)) (node (lf 101715094446217) (lf 139100906021037) (lf 1941733) (lf 86871082516496)) (node (lf 6509797401) (lf 7315628109) (lf 1974511) (lf 10604027934))) (node (node (node (lf 95118293082253) (lf 16643981376) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 16443416787) (lf 139104597409980)) (node (lf 7748434236364146507923) (lf 16443154581) (lf 53332555817037) (lf 3359063)) (node (lf 102814874558611) (lf 1876169) (lf 1071983720075411622) (lf 85772107743256)) (node (lf 10773348927599370633250) (lf 1504245711217672206) (lf 132507057856721) (lf 13825761358)))) (node (node (node (node (lf 1335443) (lf 123156980039726) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 62128917192783) (lf 139104933028083)) (node (node (lf 96216999387271) (lf 123159664394326) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446959) (lf 118211661586583) (lf 3440927)) (node (lf 84023517438318590189256710) (lf 66524279136297) (lf 15101321423) (lf 3539303)) (node (lf 990878240020267148) (lf 1035945575865450695) (lf 16040960227) (lf 10940022812))) (node (node (node (lf 84122371432583) (lf 126456051843126) (lf 84122371432583) (lf 84122371432583)) (lf 15637881001) (lf 132506252353741) (lf 1693419988130267192)) (node (node (lf 1187857) (lf 15369764960) (lf 1187857) (lf 1187857)) (lf 32439284424723) (lf 66526963769369) (lf 3195187)) (node (lf 118209782145159) (lf 103916399648923) (lf 123709958062288) (lf 3252619)) (node (lf 2080612377) (lf 8560262142083443769480) (lf 13429788191944442740780) (lf 138548935098396))) (node (node (node (lf 11476770955) (lf 136351925076026) (lf 11476770955) (lf 11476770955)) (lf 4094009387) (lf 50033618214931) (lf 745531)) (node (node (lf 5570224147) (lf 138554572243056) (lf 5570224147) (lf 5570224147)) (lf 4094074931) (lf 136903761928345) (lf 3227973)) (node (lf 972878684850667668) (lf 851282596235411612) (lf 1612345848116297766) (lf 102264245534736)) (node (lf 4362280977) (lf 13758980237) (lf 1958119) (lf 133051511095326))) (node (node (node (lf 918828892453707914) (lf 737347) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360113478899417102) (lf 14564368533) (lf 1958111)) (node (lf 99516339658901) (lf 1396146674501828646) (lf 68725987057749) (lf 3539287)) (node (lf 711654513434574986) (lf 125358554317000) (lf 66527500755017) (lf 100065759117336)) (node (lf 1417385) (lf 122609573945487) (lf 1085498367919587536) (lf 15033172003)))) (node (node (node (node (lf 2617434119) (lf 131953073193006) (lf 2617434119) (lf 2617434119)) (lf 6715398561535624495238) (lf 62128917192777) (lf 139104664576181)) (node (node (lf 113811198713999) (lf 133055269191766) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849709) (lf 972895731106496662) (lf 3178789)) (node (lf 87421443301511) (lf 136901614297269) (lf 14966972575) (lf 3342701)) (node (lf 990895282651824268) (lf 1035945575865442438) (lf 15906660523) (lf 10469507100))) (node (node (node (lf 110511187370119) (lf 138550679928886) (lf 110511187370119) (lf 110511187370119)) (lf 102816082665643) (lf 123709085524113) (lf 136905641238713)) (node (node (lf 114908697059469) (lf 136354475212896) (lf 114908697059469) (lf 114908697059469)) (lf 102816485367955) (lf 123709622509769) (lf 3424567)) (node (lf 7896026205551489900678) (lf 103366643826842) (lf 16309346531) (lf 3473785)) (node (lf 2080579601) (lf 12175256454401242972170) (lf 16980484301) (lf 100066161770526))) (node (node (node (lf 13624270987) (lf 14362001472) (lf 13624270987) (lf 13624270987)) (lf 12684992683) (lf 133604958691475) (lf 8389501021)) (node (lf 12013707411) (lf 12685058227) (lf 9150593986187708924056) (lf 3342667)) (node (lf 1269787) (lf 581699) (lf 128108608643239) (lf 117657408552976)) (node (lf 352291) (lf 15906611405) (lf 16040911023) (lf 11678277678))) (node (node (node (lf 43433863553039) (lf 16107044931) (lf 43433863553039) (lf 43433863553039)) (lf 131403384971431) (lf 9003002018649834406036) (lf 3195139)) (node (lf 954862087519248530) (lf 101717107957927) (lf 123709890928797) (lf 3473761)) (node (lf 837756402512576650) (lf 56630687948871) (lf 132506789404841) (lf 113259898847256)) (node (lf 1876141) (lf 122609439662223) (lf 1085497268139327664) (lf 16107462768))))) (node (node (node (node (node (lf 548883) (lf 100067235512366) (lf 548883) (lf 548883)) (lf 56628540203047) (lf 8781650092566125265038) (lf 133605898215603)) (node (node (lf 43433863536647) (lf 15369617486) (lf 43433863536647) (lf 43433863536647)) (lf 1071952929991475342) (lf 1540279456911376406) (lf 3350935)) (node (lf 30238650327059) (lf 101167352135830) (lf 139103053652125) (lf 3260771)) (node (lf 121506572230797) (lf 127008023060679) (lf 136905372803241) (lf 126454038577176))) (node (node (node (lf 10134610055) (lf 12214337590) (lf 10134610055) (lf 10134610055)) (lf 12416524455) (lf 114912858316945) (lf 139104664330421)) (node (node (lf 113810124955783) (lf 1876058) (lf 113810124955783) (lf 113810124955783)) (lf 132503030800529) (lf 66526426882133) (lf 3326251)) (node (lf 118209782161559) (lf 136901614182553) (lf 1585320401323098192) (lf 3482023)) (node (lf 122606218043535) (lf 13490512009) (lf 130857723248810) (lf 123155772080156))) (node (node (node (lf 900812294115631238) (lf 12482986042) (lf 900812294115631238) (lf 900812294115631238)) (lf 11611234443) (lf 8855378520966094717072) (lf 136905573990584)) (node (node (lf 792713258540826760) (lf 16912449637) (lf 792713258540826760) (lf 792713258540826760)) (lf 133602945163411) (lf 136903762043033) (lf 3375425)) (node (lf 119307280507029) (lf 103916399665309) (lf 958565) (lf 3383707)) (node (lf 6510092319) (lf 1679437) (lf 132507057627309) (lf 117658348077086))) (node (node (node (lf 86321394720907) (lf 15435874368) (lf 86321394720907) (lf 86321394720907)) (lf 15906250925) (lf 7852433491) (lf 139104664395965)) (node (lf 12013756563) (lf 16443187381) (lf 6107521051) (lf 3539279)) (node (lf 87421711769747) (lf 11953940565911115726914) (lf 8781695141208057757862) (lf 133050571571216)) (node (lf 1466531) (lf 1504246261309063238) (lf 1657386792527724592) (lf 1335360)))) (node (node (node (node (lf 1335431) (lf 113261375242286) (lf 1335431) (lf 1335431)) (lf 100616656707719) (lf 62127843434573) (lf 133605831098546)) (node (node (lf 96216999387275) (lf 136353267253326) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622121) (lf 119311441748119) (lf 3547567)) (node (lf 47830836371463) (lf 66524279136309) (lf 1135030266232406172) (lf 3424615)) (node (lf 121508719730837) (lf 118211393151111) (lf 8855486620552901755048) (lf 138548666662936))) (node (node (node (lf 13355901063) (lf 12214550582) (lf 13355901063) (lf 13355901063)) (lf 11879653513) (lf 132506252353743) (lf 9298276040562678857908)) (node (node (lf 7600842263877932630150) (lf 16643981402) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1080961229026295952) (lf 66526426882073) (lf 3506479)) (node (lf 100615985488007) (lf 1531963) (lf 1013431976714764496) (lf 3277173)) (node (lf 122056462254222) (lf 15638143177) (lf 1941613) (lf 131951865233436))) (node (node (node (lf 5033517067) (lf 126456320278586) (lf 5033517067) (lf 5033517067)) (lf 12550758539) (lf 50033618231379) (lf 1024059)) (node (node (lf 936845489248256136) (lf 138553901154406) (lf 936845489248256136) (lf 936845489248256136)) (lf 8929061900174174208146) (lf 136904298930377) (lf 3522881)) (node (lf 119309428007049) (lf 139100906021021) (lf 2007269) (lf 10939924496)) (node (lf 4362313745) (lf 14027432139) (lf 16175194343) (lf 15369224222))) (node (node (node (lf 112710479126669) (lf 16912449600) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488486540) (lf 14295916693) (lf 139104597278908)) (node (lf 86321931657363) (lf 9002857885867424759956) (lf 68725987057755) (lf 3424599)) (node (lf 102814874558603) (lf 1745101) (lf 1908841) (lf 86871619387416)) (node (lf 1384611) (lf 114912858300615) (lf 132507057856689) (lf 14362632278)))) (node (node (node (node (lf 89070240874630) (lf 11677769774) (lf 89070240874630) (lf 89070240874630)) (lf 127005875364007) (lf 53331750412305) (lf 136905641320661)) (node (node (lf 113809185431687) (lf 15369683030) (lf 113809185431687) (lf 113809185431687)) (lf 62125695688721) (lf 999917878962176198) (lf 3473695)) (node (lf 87421443301523) (lf 66524279136281) (lf 15101321375) (lf 3178861)) (node (lf 990895282651873428) (lf 963883583378350214) (lf 16040960203) (lf 95667980976156))) (node (node (node (lf 92918464454791) (lf 131953610063926) (lf 92918464454791) (lf 92918464454791)) (lf 15637749897) (lf 123709085556881) (lf 1693419988130136120)) (node (node (lf 5435957263) (lf 126458870415456) (lf 5435957263) (lf 5435957263)) (lf 92487031319405306755432466) (lf 123709622509781) (lf 3277107)) (node (lf 7895918115861830975622) (lf 103916399583387) (lf 123709823844560) (lf 3375481)) (node (lf 2080612369) (lf 1663051) (lf 16980517101) (lf 10603487262))) (node (node (node (lf 13624254603) (lf 138550948364346) (lf 13624254603) (lf 13624254603)) (lf 7315234859) (lf 102158438020455122562727954) (lf 2072701)) (node (node (lf 3422773267) (lf 136355683172466) (lf 3422773267) (lf 3422773267)) (lf 7852204085) (lf 9150593986187843240136) (lf 3293509)) (node (lf 7969822186296669536392) (lf 1135011022429913260) (lf 1612345848116068390) (lf 9664200720)) (node (lf 6509764625) (lf 14832771277) (lf 1958095) (lf 136350046027806))) (node (node (node (lf 1171471) (lf 15033172035) (lf 1171471) (lf 1171471)) (lf 1360113478899384334) (lf 16443482325) (lf 1949918)) (node (lf 117108525703317) (lf 1396146674501828630) (lf 68725987057741) (lf 3318163)) (node (lf 837756402579759250) (lf 1630279) (lf 66528037642281) (lf 102264782405656)) (node (lf 1482921) (lf 122609439695047) (lf 1085498367919587504) (lf 15033720928)))) (node (node (node (node (lf 9597689991) (lf 133052584837166) (lf 9597689991) (lf 9597689991)) (lf 8486285992611741450374) (lf 62128917192721) (lf 134706483601589)) (node (node (lf 96217938911371) (lf 136353804124246) (lf 96217938911371) (lf 96217938911371)) (lf 97318524493969) (lf 999917878962077846) (lf 3260709)) (node (lf 100615985504407) (lf 101717107875993) (lf 1008928926440472734) (lf 3285391)) (node (lf 1302559) (lf 1646665) (lf 15906463915) (lf 10469531676))) (node (node (node (lf 92919001391241) (lf 12482773050) (lf 92919001391241) (lf 92919001391241)) (lf 96218878664843) (lf 132505178546321) (lf 136905641107641)) (node (node (lf 114908697059465) (lf 138553498501216) (lf 114908697059465) (lf 114908697059465)) (lf 133603213615283) (lf 136904298930391) (lf 3473719)) (node (lf 7896026205551422750854) (lf 103366643761306) (lf 1089997568963535010) (lf 3506553)) (node (lf 4362330137) (lf 13893214411) (lf 16980484269) (lf 102265185058846))) (node (node (node (lf 11476885643) (lf 737344) (lf 11476885643) (lf 11476885643)) (lf 11611234445) (lf 133605092909203) (lf 8389500989)) (node (lf 14161191059) (lf 12148170901) (lf 6241869907) (lf 3359055)) (node (lf 50029859676187) (lf 614467) (lf 128108608413863) (lf 9664413712)) (node (lf 417827) (lf 14832738445) (lf 16040714415) (lf 12215148598))) (node (node (node (lf 25840603750411) (lf 16643981379) (lf 25840603750411) (lf 25840603750411)) (lf 792729753094504590) (lf 1761367) (lf 3227907)) (node (lf 1237015) (lf 101717107957911) (lf 139103322218701) (lf 3490145)) (node (lf 86322065875085) (lf 56630687883271) (lf 136904835915977) (lf 117657945423896)) (node (lf 1876149) (lf 8781650092566125297862) (lf 1990771) (lf 16241680498))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 102266258800686) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100617059377319) (lf 8781650092016033906830) (lf 134156727894226)) (node (node (lf 43433863667727) (lf 126457662455886) (lf 43433863667727) (lf 43433863667727)) (lf 1450033) (lf 1540278906820018198) (lf 3449251)) (node (lf 47830836371475) (lf 101167352037526) (lf 1135030266232471756) (lf 3309923)) (node (lf 121508719730843) (lf 118210990497927) (lf 132506789159081) (lf 131951596797976))) (node (node (node (lf 11208351879) (lf 12214362166) (lf 11208351879) (lf 11208351879)) (lf 11342766217) (lf 123709085573321) (lf 9298276040563618513076)) (node (node (lf 113811198697607) (lf 15435874394) (lf 113811198697607) (lf 113811198697607)) (lf 797232803100295312) (lf 66526963769431) (lf 3359023)) (node (lf 100615985488019) (lf 833265998702641304) (lf 123710025212121) (lf 3506545)) (node (lf 87421510402190) (lf 14564335817) (lf 130857723052202) (lf 10469810204))) (node (node (node (lf 900812294652502150) (lf 123157785346106) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816082649227) (lf 8855446076609906933904) (lf 136904768684216)) (node (node (lf 936828446616682632) (lf 16913309820) (lf 936828446616682632) (lf 936828446616682632)) (lf 133603213598867) (lf 136904298930389) (lf 3440961)) (node (lf 101715094462601) (lf 139100906021045) (lf 1876195) (lf 83572547584016)) (node (lf 1946361873) (lf 7315497035) (lf 139104127393965) (lf 10603937822))) (node (node (node (lf 95117487743115) (lf 16107044928) (lf 95117487743115) (lf 95117487743115)) (lf 12684992653) (lf 14564368595) (lf 139104127525053)) (node (lf 14161240211) (lf 12685058197) (lf 1810525) (lf 3244369)) (node (lf 87421711769739) (lf 1679561) (lf 1044962122311188646) (lf 136349106503696)) (node (lf 1859747) (lf 1504246261309063182) (lf 1657386792259289136) (lf 548899)))) (node (node (node (node (lf 1204363) (lf 117659421818926) (lf 1204363) (lf 1204363)) (lf 127005875314855) (lf 53331750412361) (lf 2007157)) (node (node (lf 113809185431691) (lf 138552290541646) (lf 113809185431691) (lf 113809185431691)) (lf 62125695688745) (lf 122609976631495) (lf 3211535)) (node (lf 47832447049751) (lf 35737953558553) (lf 1135028616360984732) (lf 3457383)) (node (lf 121508719730829) (lf 127007486173319) (lf 9150634525732254580904) (lf 86871887822876))) (node (node (node (lf 13356032135) (lf 123157516910646) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 123709085573265) (lf 2039929)) (node (node (lf 7600842271574581174410) (lf 16912449626) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1080961228892078224) (lf 66526963769429) (lf 3522863)) (node (lf 118208171532423) (lf 4094124083) (lf 123709958095064) (lf 3309941)) (node (lf 122056462221454) (lf 14564270217) (lf 68727060930637) (lf 133051376877596))) (node (node (node (lf 9597722763) (lf 131953878499386) (lf 9597722763) (lf 9597722763)) (lf 6862972516324592599178) (lf 47834460741651) (lf 942171)) (node (node (lf 936845489248239752) (lf 133057014022256) (lf 936845489248239752) (lf 936845489248239752)) (lf 1482805) (lf 123709622395033) (lf 3547567)) (node (lf 828746454143238280) (lf 139100905971869) (lf 1892455) (lf 95667175669776)) (node (lf 6509797393) (lf 14832738507) (lf 16175194319) (lf 126454441230366))) (node (node (node (lf 112711552966797) (lf 13825065027) (lf 112711552966797) (lf 112711552966797)) (lf 1433647) (lf 14832836821) (lf 139104060407996)) (node (lf 99516071190675) (lf 1499191) (lf 53332555816989) (lf 3473751)) (node (lf 102815008776339) (lf 1876173) (lf 66528037642343) (lf 10939990040)) (node (lf 1417379) (lf 122609573945547) (lf 132507057660081) (lf 737315)))) (node (node (node (node (lf 1105927) (lf 15369355310) (lf 1105927) (lf 1105927)) (lf 127005338427527) (lf 62127843434513) (lf 136905641320629)) (node (node (lf 96217938927759) (lf 126458199326806) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446929) (lf 8191327264458147414166) (lf 3490079)) (node (lf 100615582834835) (lf 66524816023577) (lf 14967038159) (lf 3244397)) (node (lf 990895282651873420) (lf 1035941177416278150) (lf 16040960171) (lf 100066027552796))) (node (node (node (lf 110510650499207) (lf 133053121708086) (lf 110510650499207) (lf 110510650499207)) (lf 1400875) (lf 132505178579089) (lf 1693419987324829752)) (node (node (lf 79724190736521) (lf 131956428636256) (lf 79724190736521) (lf 79724190736521)) (lf 102816619602099) (lf 136903762043093) (lf 3309875)) (node (lf 7896026205551489900690) (lf 102816351084699) (lf 1859683) (lf 3424633)) (node (lf 4362330141) (lf 50033081294923) (lf 16175177933) (lf 10940039198))) (node (node (node (lf 10403045515) (lf 548928) (lf 10403045515) (lf 10403045515)) (lf 7315267629) (lf 133605092925651) (lf 8389566573)) (node (node (lf 10134659219) (lf 138554706460786) (lf 10134659219) (lf 10134659219)) (lf 7852236853) (lf 8265118743802991411352) (lf 3162443)) (node (lf 972878684850667656) (lf 1135011022027194524) (lf 1612345298024710182) (lf 9664225296)) (node (lf 6510092313) (lf 15906513101) (lf 1958063) (lf 138549069316126))) (node (node (node (lf 25840603766799) (lf 827459) (lf 25840603766799) (lf 25840603766799)) (lf 1360112928808026126) (lf 14832803989) (lf 3162371)) (node (lf 117110136316053) (lf 1396146674501730326) (lf 68725987057693) (lf 3375457)) (node (lf 837756402579759242) (lf 47834058006599) (lf 136905372803303) (lf 10201071640)) (node (lf 1876137) (lf 113813078204559) (lf 1085498367919390896) (lf 1876131)))) (node (node (node (node (lf 10134560903) (lf 136351119769646) (lf 10134560903) (lf 10134560903)) (lf 8486322021408760414342) (lf 101553310987325458780586000) (lf 139104933028053)) (node (node (lf 113810124955787) (lf 138552827412566) (lf 113810124955787) (lf 113810124955787)) (lf 132503030849705) (lf 999917328870719638) (lf 3309861)) (node (lf 118208171548823) (lf 136901614297257) (lf 1843297) (lf 3375473)) (node (lf 1288046537603203086) (lf 14027399367) (lf 16040878251) (lf 113260167282716))) (node (node (node (lf 110511187435657) (lf 12482797626) (lf 110511187435657) (lf 110511187435657)) (lf 11745468587) (lf 132506252353681) (lf 136904835801273)) (node (node (lf 97316510998665) (lf 16108003440) (lf 97316510998665) (lf 97316510998665)) (lf 133602810945683) (lf 123709622509721) (lf 3506487)) (node (lf 1253401) (lf 846779546229620890) (lf 827491) (lf 3539321)) (node (lf 6509813785) (lf 13758980235) (lf 15906480301) (lf 10603724830))) (node (node (node (lf 13624369291) (lf 15033172032) (lf 13624369291) (lf 13624369291)) (lf 15906218155) (lf 117661972979858) (lf 68727329366077)) (node (lf 10403111059) (lf 16443154611) (lf 6241869899) (lf 3440975)) (node (lf 50029859659795) (lf 680003) (lf 131407143526567) (lf 123154966773776)) (node (lf 811043) (lf 15906480269) (lf 1974385) (lf 12482723875))) (node (node (node (lf 43433863536651) (lf 16912449603) (lf 43433863536651) (lf 43433863536651)) (lf 1071953480082866342) (lf 47834326425623) (lf 3285391)) (node (lf 30238650343447) (lf 101717107859607) (lf 123709890863261) (lf 3514795)) (node (lf 103914386186389) (lf 118211393167559) (lf 136904835915945) (lf 10201284632)) (node (lf 1026919682631073954) (lf 8191291231262545068174) (lf 134706483716307) (lf 16644333688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20222a1c5430b65 0x1d5246dc295052e 0x237646d874f0526 0xdca46fc41307c9) (w 0xe7c20148e1874e 0x23742f348e3880e 0x239e3a2870a91cb 0x1ce435448e98d8a)) (q (w 0x22ea476c70d11d7 0xcea477c8b50ade 0x109420148f181be 0x1b3634686cc91e7) (w 0x1b1c47ac7390e6d 0x1cdc39c872091ef 0x158247dc5e711f3 0x130c1b948fd8a76))) (q (q (w 0x1a9e3a286a691ff 0x240639b87390df1 0x214a481c56f0c61 0x1ef2482c8ad0ca6) (w 0x24263e389078ca6 0x1cd2485c7450e69 0x240c2a8890d91ce 0x194c427490f8ade)) (q (w 0x2132489c8a91223 0x1c3a48ac8a70ca6 0x89418249178d12 0x1ae248dc3091233) (w 0x8a42c8490b9216 0x247e1e688e0923b 0xdca490c7450e3d 0x1a62491c4250856)))) (q (q (q (w 0x1ccc38b46998d1a 0x1c5e1b285b30da6 0x9c2492c2490509 0x23ec4814927840a) (w 0x23ee2b78297083a 0x1c7a494c2c30609 0x13bc3d6492b8d4e 0x5bc19d492d9152)) (q (w 0x194c423492f858e 0x1ee412487bc9263 0x24d632988a09267 0x24de2ab82010611) (w 0x6ba49cc6531079 0x48c24e493b8236 0x23962b788e4927b 0x24fe0e281c10ebd))) (q (q (w 0x25060f282c70029 0x6c2358c7410d61 0xc4417949438262 0x251e172862c928b) (w 0xa3e14785750bc5 0x12722bac021008d 0x1c2a4a4c39f074e 0x25362f0894b9242)) (q (w 0x18dc4a7c8f90bc5 0xa0402d85a692a3 0x8fc14d85b912a7 0x255e16c82c892ab) (w 0x256612d825f0cd5 0x1b4a4adc5b50be5 0x1314323495d8e66 0x2586309860a92bf))))) (q (q (q (q (w 0x20f24b1c4cf0a65 0x14ca4b2c86d069a 0x47c0d74967885a 0x25ae08f81aa92d3) (w 0x524b6c0a90359 0x25c604e896f8fda 0x1bf24b9c31d029d 0x25de36589758dfe)) (q (w 0x14ca4bcc7250dc1 0x1bfc371497b8872 0x1aea4bfc6ad12fb 0x5b400a49818d0e) (w 0x192c42a498382d6 0x22f24c3c845130b 0x524c4c847069a 0x5ac0b687f18fe2))) (q (q (w 0x200c00a498b908a 0x1f963f28014931b 0x523fac7f50029 0x5940b387e18fc2) (w 0x13e42138372931f 0x2646297853309fa 0xdcc27e84210a61 0x144c4c884cf0992)) (q (w 0x13f427c83729327 0x23fe25c88fe932b 0x265e45289931101 0x9d4355c6890d55) (w 0xd4c33549998d92 0x7ec0fe854b0a9a 0x267618582f69337 0x5d60bb800f02e9)))) (q (q (q (w 0x520bbc42106e5 0x1ae23fbc3730fee 0x267e36286b98e8a 0x19a24d0c68b0d7d) (w 0x1bb24d1c54b0a9a 0x269634986ed8e72 0x1cd44d3c7450dd5 0x179c34687289353)) (q (w 0x26b606f813c9357 0x524d7c6a904e9 0x1a3435749b18fba 0x26ce37686de8d1b) (w 0x1bda4dac2150611 0x1a2c34b49b7934e 0x26e611481fe8d17 0x20bc42f83111175))) (q (q (w 0x5c404f81ac9377 0xad433f86b4937b 0x1fb40ff467f8d3a 0x1b441b2469d912a) (w 0x152c2a6866a8d6b 0x231c40181fe8fdb 0x7ac34286a09007 0x5bc08a81aa8d0b)) (q (w 0x26fe30986448d43 0x191c2a686171371 0x18224dcc1e10c8a 0x270e2a389c18a9a) (w 0x271619d805d0671 0x6b44e3c0590681 0x1a8400a49c982e2 0x1f923eec8230fba)))))) (q (q (q (q (q (w 0x79418449cb813e 0x5bc3f849cd83c2 0x92413f49cf82e2 0x272e4e5885893a3) (w 0x19d24e9c2490b4d 0x184c30449d58bba 0x276629d85a493af 0x1b724edc5130ce9)) (q (w 0x1c342aa49dd8e8a 0x2786309864093bf 0xdcc4ca84330a61 0x278e431886d10ce) (w 0x17da343c68713bd 0x15ec2b449df8b82 0x245c37749e58416 0x1aee47586ba93cf))) (q (q (w 0xb9c23b818d01f5 0x27a639c86de91d7 0x15524f5c2150509 0x1f6c00a49ed8ade) (w 0x27364e6801493df 0x36423b818101f5 0x1fae3f5801493e3 0x181a4f9c2dd01f5)) (q (w 0xa024fac5470a9a 0x116424c49f7848e 0x78410e49f98972 0x17d41d4858e93f7) (w 0x153432149fd8bee 0xb0418249ff8a92 0xeb42fc4a01822e 0x1a243914a03874e)))) (q (q (q (w 0x281e02f85a6940b 0x282640784a7103d 0x1e9445e84f11141 0x96c13485a689e3) (w 0x152c1eb85c89417 0xda41b68448941b 0x24ae49585e2941f 0x28460f981f90651)) (q (w 0x229a509c22b054d 0xce250ac82d040a 0x286611b8a178562 0xcea50dc2330765) (w 0x9da50ec2d905c2 0x1d0433b4a1f8d76 0x288e2b686329443 0x21043de80990ea5))) (q (q (w 0x273c048875c944b 0x28a62598634944f 0x112515c47301f5 0x19dc0034a2d875e) (w 0xe7c1cc46778cf2 0x4b409380148cf3 0x28c60168404945f 0x242e17b890b0c6d)) (q (w 0x19e620386790805 0x28ce18783110f15 0x28d640283111011 0x18d251bc42906e5) (w 0xc545144a39862a 0x28ee10285569453 0x14f60f385470a79 0x1af251ec0a5035d))))) (q (q (q (q (w 0x17c2d54a3f8d12 0x16b42d24a4180ba 0xea42214a43846e 0x16aa522c5f50bee) (w 0x1692523c05900b6 0x248436e4a498b6a 0x1b22525c5e71243 0x183c33446898d12)) (q (w 0x1a263448722949b 0x1efa527c5b50cd1 0x24ac1394a518622 0x294e23886289257) (w 0x19a2526c5ad1499 0xa0252ac66f05d2 0xa0252bc25b04c2 0x28fc3874a598446))) (q (q (w 0x28fe2bc85f28e1f 0x19ba52dc20505e5 0x183c31a4a5d88ea 0x1b5e3a086d694bf) (w 0x1d8a530c42d0a59 0xa4c531c81b0522 0x23745314a6584de 0x299e4d3871e94c7)) (q (w 0x1582534c31510d5 0xac0d84a6b8702 0x12641d0839694db 0xdfc24e4a6f893e) (w 0x1ce43864a718976 0x29d6237837294e7 0x272e42c80a51395 0x17cc2fb822f0b1d)))) (q (q (q (w 0x12d425d837294ef 0x29ee130835294f3 0xdca53ec38d093d 0xe841b94a7f899a) (w 0x2a0e0f9832a9503 0x2a162d485d30a79 0x18aa543c46906e5 0x2a26320864705ca)) (q (w 0xaae15681f30555 0xab62aa870f05ed 0x1632387c2d9064d 0x2a2e32086450466) (w 0x1aba0bbc42702ed 0x8944fd44279356 0xc244d5c3050d5f 0x49c0d580e5151b))) (q (q (w 0x1dbe3b78014951f 0x1b42548c7210bcd 0x28861b280071442 0x2a4e33282e90c59) (w 0x2a5624c84690a5d 0xdca0f6c1ed0029 0x15345444a978872 0x22c0d64a898c82)) (q (w 0x2a6e29b86089533 0x14ba54ec2c30611 0x136454fc53307aa 0x14ba550c36706da) (w 0xd02551c531123e 0xe9c2974aa58586 0x11c43344aa78a62 0x2aae10288969553))))))) (q (q (q (q (q (q (w 0x1060fb804106e5 0x1432556c3a10729 0x2042285c50b06da 0x5c4286c8070ca6) (w 0x2ac637f8726955f 0xb84121822503fd 0xcec1a083050612 0x23fc49e4ab38586)) (q (w 0x2ad623a8606927b 0x190255bc5150d41 0x191255cc5890982 0x208255dc6410466) (w 0x19fc0f54abd8cda 0x27662e989d88cff 0x288255fc2c30c19 0x181a560c3b70772))) (q (q (w 0x9a40ff4ac38a76 0x191455d866905c2 0x2b1e2bb85f8958b 0x107c1b2895d0dcd) (w 0x1b9e3398aa2883f 0x2576229844d1441 0x288626784c906e5 0x2a5a53fc4c714fd)) (q (w 0xba419c4a978866 0x740234aa385be 0xa12564c0cf0196 0x2b2e2ee8a5994b2) (w 0x1d3a558cab10df9 0x1822566c80903b2 0x106c2f04acf8586 0x192c4084ad18ae2)))) (q (q (q (w 0x17e433185c895a7 0xb240f98223067a 0x2b5616f86730436 0x191c56bc5bd0c59) (w 0x2b5410782fb03fe 0x158c303860d05be 0xda41d1839f08be 0x19cc2d28395155a)) (q (w 0x16e42c84aad8a76 0x187430a81ff15ab 0x7fc3228ad495b3 0x182423382b905f6) (w 0x8a41b98ad90c0e 0x2b6e329880695ab 0x1f6c22f84911566 0x7fa559c811102e))) (q (q (w 0x181c30682df15ae 0x2b541b4857d1566 0x15842b582290436 0x14ec33988170fb6) (w 0x2b5632588209567 0x181c1b98ad78c32 0x2acc556848f070a 0xf041df805f1022)) (q (w 0x205c3ed85ab0b4a 0xefe007853b0ce6 0x1834126861d0591 0x1f6c29d83bf0c0e) (w 0xac43054aad801e 0x18c03381fe9567 0x1834305859b0c3a 0x1ee40e2880880cf))))) (q (q (q (q (w 0x69a56fc81315bb 0x26843784ae18116 0xac424289a185ea 0x2b8403380fd146a) (w 0x205c3ed808b007a 0x2b3428c880f100a 0x304122806280cf 0x3dc29a81ff017a)) (q (w 0x132401e815308ee 0x67c2718486817b 0x1b8439286950dde 0xb9416c860a81ef) (w 0x6fc40946e18652 0x183c5594ae38a22 0x1afc31a8ab385ea 0x1bc43a286ff0e6a))) (q (q (w 0xdec25684850dd6 0x1ee407f8ae3101e 0x1dc418a8aad1032 0x17bc2204ae3900a) (w 0x1d3a572c0c5018e 0x6dc3ca4ae78386 0x54407a8ae99012 0x2bb60e8880895d7)) (q (w 0x2b9657280650f2a 0x28a2577c2b105e9 0x1bfc39a86bf1566 0x121437586f10e8a) (w 0x204c1bd84ad0206 0xc5428c8515101e 0x2ab440c877115c6 0x146456f4a29900a)))) (q (q (q (w 0x1b8405e4ab38a22 0x70440440bd807a 0x205c3ed80bd0e9e 0x16d441040bd8f72) (w 0x2baa56fc64b0dc3 0x147409e84c9017a 0x28a4317800f0f72 0x28a205ec80d1566)) (q (w 0x2034407837b00ce 0x204c5048aad1032 0x18bc55980bd0a2a 0x204c0458ae480cf) (w 0x204c0338acd0a2a 0x19e1b680bd0a2a 0x2a2c16c85b903fd 0xbd205ec6451576))) (q (q (w 0x15442b686430616 0x1bc437f86bf0e22 0xac44028a29890a 0x132c081877095c7) (w 0x12dc407837b15c6 0x182c29b80bd0942 0x205c3ed86150c0e 0x206a571c819100a)) (q (w 0x19c40f46e18dc2 0x19e556880d15c6 0x204c572c51b15b9 0x19e0338aeb8a26) (w 0x132c3b881031451 0x182c15880bd0942 0x206440b87db0c2a 0x67428e4a29900a)))))) (q (q (q (q (q (w 0x2abc3dc4af18a3e 0x15bc3704aaf95e2 0x1b8638885510c96 0x102429a84f915a9) (w 0x12ac2298ac107ca 0x121424380830942 0x1a5c37186f1033e 0x1ee408786e10dfe)) (q (w 0x2abc40985151022 0x203c1bd8a29103e 0x20543ec880b1566 0x14dc0ad880508c2) (w 0x19cc033805d0b56 0x2ab440c8aeb101a 0x20e1268aa480cf 0x1e5234bc57b0ac5))) (q (q (w 0x14e42a84a298372 0x20c2864aad8e0e 0xb0c2864aaf80ce 0x282c1ab4af18c16) (w 0x182c19c861d0c32 0x2b6c33989830586 0x2abc02e87db1022 0x2b5c303406780ce)) (q (w 0x1664557c8111307 0xd02033c06715e7 0x14344a0860d0b36 0x2bd656988208a1b) (w 0x3943058af78c32 0x1f6c03380150a1a 0x20841a6879480cf 0x2af4286c4ed09de)))) (q (q (q (w 0x6fc3dc4abd89da 0x75c4044af98a36 0x20345788ae295f7 0x132c409877115f2) (w 0x185430580bd14fe 0x2f61b688170fb6 0x2b8e106831d060d 0x2b7255ec4e71579)) (q (w 0x282c0ff4af18a32 0x182c10683390c3a 0x2afc1618a9d0b36 0x5040a9877095f3) (w 0x28bc57c8ada8283 0x205c3ed88110a3a 0x201428f80090ce6 0x33415281fe945f))) (q (q (w 0x1d3c2dc80910066 0x104c20a87711036 0x121429281030812 0x1b8437f86f10dfa) (w 0xaf41bd88170fb6 0x53a55ecad7157a 0x1d3c3b88af98066 0x12140ec81d701fa)) (q (w 0x1b8437f86f11012 0x2af4164895705ba 0x2b5c303860b0a6e 0x2c3ed88110a3a) (w 0x147c406880f06f6 0x207c5048a2f05de 0xb0c56b860a945f 0x260a55ec81115b6))))) (q (q (q (q (w 0x1ca4c1c6e10a6e 0x31c29a826b09f6 0x1d403c874f0066 0x2b041f283eb0812) (w 0x12ac25684530ee2 0x1bc424284870942 0x43c4c186ff0dc6 0x20443dc8abd100a)) (q (w 0xdec51788130a2a 0x2bac4068ab3101e 0x1f6440580bd103e 0x24230836d102a) (w 0x2bcc40c8067002e 0x17241088696817b 0xbc2b1469783fe 0x1a5c0f98ad90ac2))) (q (q (w 0x14ec303861d0c32 0x19cc03380bd06da 0x19d2033c8170fb6 0x51c06240bd8baa) (w 0x15444868636828f 0x1b8e40c881b0ade 0x2a2a4a6c94d0aa1 0x17ac3204983902e)) (q (w 0x15bc209894c945f 0x2b6637f86f0957b 0x1782575c24d1281 0x206c2b7890311f2) (w 0x1b3c3604af39032 0x125401684988d83 0x100c01483fc8d9f 0x2bfe2c9867495fb)))) (q (q (q (w 0x208403386190c0e 0x104c579406795a6 0x2ac42924af39036 0x12842974ab18bc2) (w 0x2c0e36082f89603 0x1252557c53b155d 0x1ee2582c6cf072e 0xe62583c74f0132)) (q (w 0x1ee2584c3fd15fa 0x5404f808f15ce 0x27e3ed840315fa 0x1002573c4130bc9) (w 0xe6633985170732 0xdcc57ec5bb15a9 0x19e40b80671617 0x14b2586c4bd1515))) (q (q (w 0xac4fd4b0f897a 0x2c4e18183051623 0xc0c18281f51621 0x19e03388109623) (w 0x119c58ac46b1515 0x19c40b8afd06e6 0x17845338480962f 0x50258cc41306f6)) (q (w 0x18dc241830b01fa 0x1c8c392873b0dde 0x2c2420481418bc2 0x282458c880d0baa) (w 0x115c2368467101e 0x207c2b78afd06e6 0x16b440b881b162e 0x204c40c80670896)))))))) (q (q (q (q (q (q (q (w 0x119c4c14afd95be 0x18424c1c06708d6 0x14e448786e305aa 0x1014383872f06ea) (w 0x1d3c36a80950dea 0x106c20e841906ca 0x20543ec880b0812 0x192c0a0881b1032)) (q (w 0x2c6440683c1002a 0x260c40f8a090ade 0x16b42fe87db1036 0x116c23085950896) (w 0x115c407846708da 0x19c40b83d106e6 0x204c57e8adf1032 0x16562ea8b088283))) (q (q (w 0x14b20a0c1411021 0x2bd2371c3db07ae 0x29fc58a49838b76 0x5044c18adf86e6) (w 0x14b257ec81700ce 0x29fc2358469145e 0x205c57e85b706e6 0x1b42517c14100ce)) (q (w 0x1b461b287030e82 0xdcc23384690a59 0x19c0a08983102e 0x192c4c8882095fb) (w 0x12ac3684b15902e 0x253424083b70a72 0x2c54406837b07ca 0x1c943a286ef0dba)))) (q (q (q (w 0x10242f087230e3e 0x119c408880f15fa 0x260c1b9846108ae 0x1f64405881b0ade) (w 0x16b42fe8817102a 0x207c0a080670896 0x2bd20a0c819145e 0x5060a08a2f8b6a)) (q (w 0x205c22b898306e5 0x1bd43974afd80ce 0xb541b286110daa 0x178431886370832) (w 0x15bc38f873515a2 0xb0c48c81fe95a3 0x194c4038347153a 0x120c07e810f100a))) (q (q (w 0x19b456887450dd6 0x1ee432588210b7a 0x15bc58c880d0a36 0x2044545881f1412) (w 0x1184233846b08d2 0x2bf4407898306e6 0x205c40a87db1016 0x19c22585ad0bfa)) (q (w 0x246640d81411032 0x14d2568c56f0aa1 0x10443684afd8812 0x1b842f08539081a) (w 0x1bc43a286ff0e3e 0x20543ec880b0dd6 0x1782370c56f0b5a 0x8ac18346f195fa))))) (q (q (q (q (w 0x1b7457e83e4962b 0x2b04378871f0e8a 0x121c255810d020e 0x207c2b786e10902) (w 0x2b7c230846708d2 0x1f64405898306e6 0x16b42fe8817102a 0x204440d80670896)) (q (w 0x20341bd85150f72 0x204c288880f0a26 0x28bc40c81411232 0x4360718304820f) (w 0x158c0a0c2250c8d 0x83c2b146e18afe 0x182248cc57f0de3 0x19b24c1c6170572))) (q (q (w 0xdcc2338469158a 0xe52562c5bb0c26 0x2bd256fc3c30012 0x2b1457a4afd8c26) (w 0x2b163ed881700ce 0xb22369c6d306c9 0x2c2a58bc20f15d6 0xf041ca4b1b902e)) (q (w 0x15842b1802f002a 0x7cc12f85910b56 0xe3c10d4b1d8ba6 0x7fc2b085630572) (w 0xe3c58b4b1f8b22 0x174c29d85610ac6 0x1bdc2924b1783ea 0x1bac04f87450812)))) (q (q (q (w 0x8a42b583750902 0x205c3ed8b1f162e 0x27e29d85d30b56 0x2c862b1802f0729) (w 0x2ac42b68b238ac2 0x15aa592c80d0826 0x2ca61088b27871e 0x27c595c3c1002a)) (q (w 0x112c2d68b25163e 0x2824407881b0ba6 0x115c58e846b0c12 0x2b140338b1b08b6) (w 0x1f6c40b81070a76 0x2c960298192813f 0x15ac1c7801500ba 0x14ec2d58b170452))) (q (q (w 0x14ec58f8b2b0ba6 0x1bbc2404b178ba6 0x15ac39183750e4a 0x15b42c882290bc2) (w 0x2c5c40684131646 0x2c7404f84ef0f2a 0x11a44078a090c12 0x116c22b846d08d6)) (q (w 0x16b440b87db1636 0x174c29d80670896 0x27e562881b020e 0x1c8e2b0891d0ad5) (w 0xe3c2d58aeb15b5 0xfd62e9853b07ea 0x2c8c209856d0bc1 0x11ac30483f5101a)))))) (q (q (q (q (q (w 0x1bac3a2871f1636 0x123c4078a090902 0x19c22585ad013e 0x2b1439183751036) (w 0x205c083853b0ba6 0x115c585409f9022 0x19d21fac067102e 0x247608387258ba6)) (q (w 0x16ac33683310591 0x11a41e186970c12 0xc1c22f836d08d6 0x2c01681f503e6) (w 0x164411482330012 0x24742898b23072a 0x1c8c03387db07ea 0x41c29d85d3158a))) (q (q (w 0x204404f8813102e 0x27e2bb864080cf 0x1e52033ca2f00cd 0x184c33485050396) (w 0x19c3258821020f 0x13143b8881706e6 0x19a21fac5d5160a 0x282c1a9491d8c26)) (q (w 0x20441fa8674945f 0x204c57e8b0c87eb 0xc121fac81707ea 0x14145144ac58c7a) (w 0x192c410891d15fb 0x146440987b91022 0xdcc03383f50a22 0xef458443f5902e)))) (q (q (q (w 0x2c261b985d502ee 0x1bac46f84e10901 0x149437b87450dba 0x204c406837b0826) (w 0x13f425085951022 0x2a2c27383cf07aa 0x2b4c4108613123a 0xfd4407881706e6)) (q (w 0x2c2e40c80671036 0x1a042b886f51559 0x114c00c800712ba 0xfa424084850772) (w 0x1c4436e86eb11be 0x1bf437b86ff0e8a 0x15c6209837b0a4a 0x182a556c2290b19))) (q (q (w 0x1dc258bc6170572 0x149258dc4850202 0xe624dbc485136e 0x93c406800900b2) (w 0x204440983310ae2 0x13f450584a10b4e 0x2a2c27383cf07aa 0x184c48e866b0c16)) (q (w 0x2c2c3398ad31042 0x1f6440583f5101e 0x19c2fe88150fb6 0x205c1b983c51032) (w 0x1b541b243f59036 0x183c29b860686cb 0x183416f862c8dab 0x137c46f4b0b8c0e))))) (q (q (q (q (w 0x1bdc36f8525163b 0x1c2c38687450e72 0x95c548470b8826 0x1cdc2d987391523) (w 0x1d043188af30e2a 0x14e430387030c1e 0x20543ec880b0a6e 0x104c40c856f0bfa)) (q (w 0x1c2c2a845b39036 0x1c5640d88190ade 0x127c39bc11f15b9 0x136c2d9871506ea) (w 0x2f44068b050942 0x205c1b983c51026 0x1ce656983f5103e 0x1e5456ec1c91011))) (q (q (w 0x194c4038b1f869a 0x2f458284bf0ee2 0x19c39c89950cde 0x1ce65698821102e) (w 0xef42ca84251599 0xdec2d98714884b 0x282421285b3901a 0x204440f83c51032)) (q (w 0x1b9c2d24425901e 0x14dc30683310b52 0x201c5808817121e 0x19bc1bd860f0ca6) (w 0x2c244ca880d0cd2 0x1ce440784251026 0x19c56988211022 0x207c40b83731032)))) (q (q (q (w 0x1c5a212c81b07ea 0xd3451446e784ae 0x2b6c57e87178cde 0x20842d9851b0f72) (w 0xf1440c8a090c96 0x16ce559880f103e 0x201c39cc34d15d1 0x20844ca866f0ca6)) (q (w 0x204c28a87b90c96 0xdcc1fa84250b66 0xfd64088067102e 0x2c1a212c4370bed) (w 0x1dc22d9c1c503b2 0x128425984990232 0x17cc2c281fe9567 0xf3c1ea82db1416))) (q (q (w 0x184c48e860b0cd6 0x172c33a4afd8b96 0x1f6c57e8ad4960f 0xfd440b837300ce) (w 0x114c2268ac095fb 0xf9424085730036 0x1b7437585510aae 0x1bdc37f87450e22)) (q (w 0xdec29289b70dfa 0x10dc56688128037 0x19c57e8a77152e 0xfd42e5881706e6) (w 0xd2c56d43f59022 0x11bc16d8abb03fe 0x192c410891d0cd6 0x182c03388170fb6))))))) (q (q (q (q (q (q (w 0xbd22b9c3f50c2a 0x15cc40846dd821e 0x1bae56b83f48ae7 0x204237ec5cb14ed) (w 0x19a457a46eb8dd6 0x1bac1fa806708de 0x204c50487148dff 0x192c410866909f2)) (q (w 0x172c3038537103e 0x1754406880f06f6 0x175458288111032 0x1bac2b983f500ce) (w 0x3d423d46eb8dfe 0x1bae37586748dff 0xf0a3a2c4b51609 0x2b6e2d285a300c2))) (q (q (w 0x2bf640c8ad11035 0x19a2386c9e90e19 0x2c2630c89e989f2 0x27a640889e915a9) (w 0x181c29b87151021 0x208238ac81906f6 0x6c27384ed0cd2 0x2cae40a87d91016)) (q (w 0x1c5453b84091022 0x20344f488131412 0x19cc40f8819102e 0x1c563038537101e) (w 0x208433485031451 0x1ee440989e98c96 0x1c5428d85131022 0x19c1fa85730dd6)))) (q (q (q (w 0x1ee22b9c3f515ee 0x204c4088ad713d2 0x1bac2b985110a32 0x179a1fac06707ea) (w 0x11bc29945738812 0x139c29246eb8a62 0x27a627e8ad48e2b 0x2bd4514c9950cd1)) (q (w 0x2bde1bd88de95af 0x2cb6198825b049d 0x2b52530c51314c1 0xe2c24a4ad58cde) (w 0x2abe55783f4965f 0x18340308b2d15a9 0x20441e787db13b2 0x168c40b8aaf06e6))) (q (q (w 0xfd42e980670a76 0x2abe2bb85f287eb 0x19cc0d58057035d 0x102421a88e495ab) (w 0xc24112821c9663 0x26a4240421d860a 0x28d458086371667 0x15bc00580e3043a)) (q (w 0x11ac301881f08be 0x20844ca8a29123a 0x1f6c407837b15a6 0xfd42258067102e) (w 0x172c40d86731032 0x204210ec5d5101a 0x87422b837313d2 0x14ba3edc81707ea))))) (q (q (q (q (w 0x2c7c33749e98ce6 0x192c3298821100e 0x1f6c4f484bf0ee2 0x8760338811043a) (w 0x1f6e182802b0605 0x15d24f4c05f0785 0x36c4f94575844e 0xb360f282cc93e7)) (q (w 0x18a210dc1e10435 0x153431546298a9a 0xb2e0f282ca8c57 0x87a127c1e3049d) (w 0x1534313421f83c2 0xb260f282c88c4f 0x18b24a3c54d128d 0x15242c5462d8a9a))) (q (q (w 0x16362a4858c8b17 0x17222c8c5490b21 0x15242c745c98a96 0x255e0f289568b1f) (w 0x2a4a51ac54d14a5 0x14445874a5388ea 0x2b4e0f28b2c9527 0xeea308c5450c21)) (q (w 0x76c11c43bb86ba 0x8e60ee82b483b7 0x14e215ac35f08a9 0x4644fc41df83be) (w 0x14e628b8a7c88ab 0x2a624fcc51114e1 0x4845714a718a2a 0x25562e8895494fb)))) (q (q (q (w 0x2b024c8c5131321 0xd7c4ae4ac186ba 0x1a5e006869692bb 0x1a00dc4a70035) (w 0x1a0c00346818d02 0x19ee33d80068d07 0x7aa003c67d000d 0x1a7c0f5467d8d36)) (q (w 0x1a6e3a0870283d7 0x1aca34fc7410d45 0x1d0c33d46a38e86 0x1e39980068cf7) (w 0x1c12359c7330da5 0x1bd434046d38e3a 0xd9637a83648d03 0x1a0a352c6c30d49))) (q (q (w 0x78400a46838d86 0x7c60f8801483c3 0x520f3c1e70029 0x79400a41e383c6) (w 0x7be0f7801483cb 0x52361c7e90029 0x1fe400a46f58f6e 0x1c163fe80148e07)) (q (w 0x5238ec7fb0029 0x1ffc00a47338f26 0x563a680148e83 0x7fa006c00d03fd) (w 0x4c0ff40118022 0x14fc1b081de8027 0x7fe2a68a5283bf 0x1a5a29fc05d140d)))))) (q (q (q (q (q (w 0x11ac56b46978a96 0xfd4033881706e6 0x87610e86748e87 0x1d3625584a506c9) (w 0xcea3c9cb331205 0x192c40388210e72 0x14543dc88110ca6 0xdb422f80e901ce)) (q (w 0x87428883f50e86 0x117a39cc725043b 0x1d0e07481e50722 0xb94337825b0025) (w 0x86c182863b128e 0xe54304856b0452 0x117c00580e301d2 0x2c8c1e1836d079e))) (q (q (w 0x18439c85110a26 0x14ec4ec85d30b46 0x205c03383f5043a 0x1ce617e8956843b) (w 0xe5a3dbc02113f5 0x9c18447e98052 0x4400681e48ff3 0x1ff61ed85f68ff7)) (q (w 0x1ffe00580e31519 0x2392503c25b06ad 0x1a0435b48e58e3e 0x18d44d484828d6f) (w 0x2b5e2e08a7694a7 0x183255ac4691569 0x19d2571c60908d6 0x5a419d4b018b9a)))) (q (q (q (w 0x2c7e1ba8722961f 0x79a596c615013d 0x117a599c12d024e 0x3a422f4b3581c6) (w 0x13fc21a8530966f 0x4c00689ee9673 0xac454d4b3b8022 0xb1409383049537)) (q (w 0x2cfe2ad8302967b 0x2cb25a0c39113dd 0x40c5294b2d898e 0x2074327881094a7) (w 0xf925a2c21d1687 0x19b25a3c5e11242 0x97c2e44b49869a 0x20625a6c5ab1697))) (q (q (w 0x9c0f04b4f8e46 0x294e18a8a5296a3 0x6ba5a9c5b515b5 0xdec5a74b558122) (w 0x6ba5a7c81706ea 0x144c05e4b5781fa 0x1ffe07487fe96b3 0x18a25adc2e90cdd)) (q (w 0x5140c94b5d85d2 0x28145984b5f8356 0x65c06c80f896c3 0xa424f4b638336) (w 0x19a45ae866e893f 0x2d961e785a296bb 0x206453b84091655 0x205c29b853b0bfe))))) (q (q (q (q (w 0x172c1fa8067103e 0x2cee40b8b3a9657 0xf545274b6784c2 0x172c29d85ff14ee) (w 0x139c286866e96d3 0x14ec2e98b4e96d7 0x112c240837b1032 0x2d043914b6d87ea)) (q (w 0x276429d85d3049a 0xfd422e8067102e 0x15ec30d8b3a9683 0x90c53b85f3149e) (w 0x168c2d283cd079e 0x172c033881715b6 0x2dc64ba852496df 0x2dce28c811f0931))) (q (q (w 0x2dd6281850506e5 0x1fa624e87e9035d 0x1bfe30c84570dfd 0x1582554c46f1551) (w 0xd9c56d4b77870a 0xe8c1cf85f296f3 0x17dc1d485f496f7 0x2dfe08f849c96fb)) (q (w 0x2c2a47ec5d311f9 0x14ec2d14b818a76 0x237a5c2c5d31707 0x2b6c1da8367163e) (w 0xf8c2e9853b0b46 0x18dc16a8610963f 0x186422b8606970f 0x2e1e5c386309713)))) (q (q (q (w 0x1a0a5c5c61b0c11 0xfa41f2804b0032 0x121406982b50dd2 0x12c1dd40d38902) (w 0x31a15ac3e907ca 0x172c4ad46e987a6 0x179c1e586e692b7 0x12521e5c56f0bc2)) (q (w 0xeb424a46e7870a 0x2e361fa838511fa 0x18225c7cafb0ee1 0x15b447e4b918c1e) (w 0x12042f083751727 0x1bdc37d89a7140a 0x15ac1d18562972b 0x182c332833a972f))) (q (q (w 0x186c2c38b668ccb 0x293c4ad866f16fa 0x1024209881b0b6a 0x18b44a38b1096cf) (w 0x2e66174862c9623 0x14dc5cdc01b1031 0x2dac5b38adb0e4a 0x202c40a85cb0b6a)) (q (w 0xd9c40883e30fb2 0x14944808b86973b 0x192c32784dd089a 0x19c42868524889b) (w 0x1bb430785ad0df2 0x113424087931632 0x15440ef869b0e56 0x20641bd856f0e16))))))))) (q (q (q (q (q (q (q (q (w 0x2e7440d84130e4a 0x2074329880707ea 0x204432588210c9e 0x14365958b6e889b) (w 0x203c40f83e3173a 0x207432988071412 0x204432588210c9e 0x1a6e26f85248ce3)) (q (w 0x1bb44bc86f907ca 0x2062385c4810dde 0x104c385872506f6 0x113422586711036) (w 0x2044504880f103e 0x14dc29d8b9a889b 0x202c40a8adb16d6 0x19cc40883e30fb2))) (q (q (w 0x27bc57583be8ce3 0xaf41638b3b0422 0x19cc29d860d172e 0x1b544a643bf87ea) (w 0x2064579837b0ade 0x16d42de881b077e 0xd9c5b386710b5a 0x2dba1dfc67307ea)) (q (w 0x16d452785ff16f2 0x3a45c580128ce3 0xda456d845f0b7a 0x23f45a7858106ce) (w 0xdd41bd88190a76 0x19c440d84130e16 0x113433983bf0896 0x203c40f83e3102e)))) (q (q (q (w 0x207432988071412 0x204432588210c9e 0x2c7c3308606877f 0xedc57b444d8a76) (w 0x277422688190ae2 0x206c20985250dee 0x202c40a8817160e 0x2074504880f0fb2)) (q (w 0x204432588210c9e 0x2b6a226c3bf09ce 0x15c629d8b83079e 0x174c2b885ad1729) (w 0x1494385837b1032 0x112c583881b0826 0x282440783e3089a 0x139c408864f103a))) (q (q (w 0x1804335444d877e 0x5a4395c33b0dab 0xda42848adb069a 0x16d4286890186ce) (w 0x1436408851f07c6 0x166c40c83890ac1 0xcec2b6856f15d6 0x199c0b48ab1067a)) (q (w 0xda448085090b5a 0x1bdc4d38b6d06ce 0x143440d84130a4a 0x139c22686730a3a) (w 0x201c40e8821077e 0x2044329864f0c96 0x207c1f1880f1412 0xe4424e43bf8a3e))))) (q (q (q (q (w 0x143616d82ca889b 0x28261a08901867a 0x2e1a579cb7b0929 0x1c6c398854306c6) (w 0x95c11082d50d0a 0x23d42f389030c6e 0x2ac437d86f9140a 0x256a12bc56f0a4a)) (q (w 0x2bba16ac3a7075a 0xb54579471b8d82 0xbd2398c5cb0b6a 0xac41618805062a) (w 0x1f6440a825695df 0x2bce40d88190826 0x1c8439788f5170d 0x13ac27483cb06ca))) (q (q (w 0x1b421e5c56f04ae 0x2af45a381df076e 0x1c5a274c4130ade 0x2dcc3dc84e90b5a) (w 0x12cc24a877106ea 0x104c1e584a1095e 0xe7439888191036 0x202c40a83f5171a)) (q (w 0x207441088110fb2 0x19c62e5867089d7 0x1f6440a8b6b04ad 0x208432988070c9e) (w 0x1ee2368c4130c96 0x2a4238bc11f0e2e 0x150e57e854314e6 0x1c5c24e837509d2)))) (q (q (q (w 0x1dc4383871903be 0x12c425784b306ca 0xf142b786d10942 0x2d0403383731032) (w 0x115c4058815102e 0x13ac338881b0826 0x192c410881f077e 0x194c403864f103a)) (q (w 0x1822368c3e31022 0x2cec38bc61b057a 0x23f456d85810b7a 0xd9c29d85d3070a) (w 0x1941a681969523 0x70c3ca874f02da 0x2084329880715da 0x27bc08f87b90c96))) (q (q (w 0x117440b849d127a 0x1284408864f103a 0xd0255ec4b30ee2 0x17fc30185a900be) (w 0x27bc2d68669049a 0x2af41ba838709d2 0x2a4440c83cb095e 0x104c3688367073a)) (q (w 0x13ac22e86711036 0xf8c3ec880b102a 0x194c40383bf103e 0x192c410864f103a) (w 0xf2e1df8af11022 0x2dbc22b8b6906e5 0x13ae2da881707ea 0xd34338c5ff0cd5)))))) (q (q (q (q (q (w 0xda4398850915b6 0x172c2da84eb06ce 0x127439b877089d7 0x206412b84a10966) (w 0x207c3ec88151682 0x1b4640d84e7103a 0x93439bc16d0679 0x117449e89ef157b)) (q (w 0x128425984950ee2 0x142440c834d04ae 0x1b441b383691522 0x207c3ec8815102e) (w 0x2084275881b09ce 0x150a12bc51f103a 0xd94383871903be 0x12c425783c509d2))) (q (q (w 0x206457983730ade 0x205c1fa8b4108ae 0x192c40f880b102a 0x193c40e8653100e) (w 0x2af2274c81b0826 0x11745594543869a 0x1424579854313de 0xd9c1b48a91070e)) (q (w 0x104c12b837509d2 0x207c1f184eb1036 0x208432988070a3e 0x2044327881d0c96) (w 0x2bc41e584e7077e 0x19c456d4257877e 0xf2e0728304877f 0x2c6a274ca970a61)))) (q (q (q (w 0x117a275c4a1099e 0x2062338c3c3001e 0x1e41f4837b11fa 0x10ec1d4839f0e9e) (w 0x90c19e46d18812 0x13a425a852e8e33 0xb544bd47d98a22 0x20861618302902b)) (q (w 0x1d3e3a781cd1011 0x2a9c28087950876 0x2b743b84a91843a 0x1e545488533099e) (w 0x2d0c10e8aa70a02 0x2a4657a82571026 0xb5429a850115d1 0x2d0c10e8af50872))) (q (q (w 0x204c54885150f72 0x1b4410e4ab384ae 0x277447288188da3 0x10ec1cf86d111fa) (w 0x1b4610e84090752 0x154448185371721 0x1b0448b873515de 0x13ac37986ef134e)) (q (w 0x40440c856f06f6 0xe841d6877111fa 0x13ae10e84a1099e 0x117a368c6d10a69) (w 0x19843038609058e 0x3ea472c5710a76 0x2b760ab815901ae 0x2b74574c1c90ee1))))) (q (q (q (q (w 0xec40fa82331012 0x2bbe3ca83690b16 0x117c0a889f30cc9 0x24005802d02e6) (w 0xda401f83b30736 0x20243a78ae90ccb 0x239457787950a52 0x14041f183690ce6)) (q (w 0x194c40384eb0da2 0x204440f85150f72 0x14444078ab31036 0x2bd45a1821d1522) (w 0x2cea12bc2571026 0x2e4c2f344eb8696 0x16ac1ed8b4a8da3 0x1b5c35a474f8b46))) (q (q (w 0xe1c24e46d7856a 0x1584017821a903f 0x16dc2d148e58ac6 0x2ace2c183729523) (w 0x2ba626084b706e5 0x2dda577c57d0ac1 0x128c2924af18afa 0xe8459144a389e6)) (q (w 0x132c1b944f38ac2 0xf544704af389a6 0x2a1c58248e188de 0x2c662db85f295fb) (w 0x2c6e2de8a0b0cdd 0x86a58fc5bb06e5 0x159c015822505fe 0xd2c3374567893a)))) (q (q (q (w 0xd1c3364b2b8b7a 0xb2a5a3c6211683 0x2d2e19c833d01ca 0xc22341c6830db5) (w 0x157424d4b4f8582 0x191c322830708d6 0x19125b3c321024a 0xadc19d4b698636)) (q (w 0xd443374b6b868a 0xc7c3234b6d8b7a 0x17d4115864696df 0x2dde2da85cb0b0a) (w 0xa9a5bdc03d02ad 0xda45a24b8d84b2 0xf341e78a929723 0x201608188049727))) (q (q (w 0x16f45a285891675 0x2e5654b895a968b 0x1024209895b1035 0x2c6654b8b189737) (w 0xe84279848b07e9 0x2e7647e853b0ba6 0x2da2562cac50c11 0x1b844724b698c2e)) (q (w 0x19c2b8891c973f 0x19b2033c5d30afa 0xb0c19d4ba184d2 0x185c15e860a9747) (w 0x16ec0838770974b 0x204c40b8ae9098a 0x41e5a18af504ae 0x1bbc29b89170aa1))))))) (q (q (q (q (q (q (w 0xdec07484810c12 0x2064225846708be 0x15b41d6806707ea 0x203c30984a107c6) (w 0x1dc41618804974f 0x112c1fa860b09a6 0x1c2c40384dd136e 0x20641bd84a10ca6)) (q (w 0xf8c5d38b9d1736 0x2bd412b86131026 0x2044083880f1686 0x2cec1918b8e820f) (w 0x113c34183ba87eb 0x1204025801906c6 0x269c46f83e901a6 0x14944db86f713ba))) (q (q (w 0x1ac06240198826 0x19ac1a6850886c7 0xfd2227c613123a 0xd9c1b4844f0b7a) (w 0x194c40380671516 0x2aec40988171022 0x177c30986410c8a 0x2bd45a1810707c6)) (q (w 0x170c335406784ae 0x13ae17084ea87eb 0x194c40385b50cd6 0x184c3228abb1022) (w 0x95c57a8b43020e 0x1822033c0671036 0x2c4a083c607166e 0x2bfc30446838586)))) (q (q (q (w 0x13ac3358b4505b2 0x2aec3228653100e 0x133430986411022 0x19c12b8b43043a) (w 0xb6419c470b95ea 0x13ac3358b450b36 0x20440838653100e 0x2aec3228b910a22)) (q (w 0x133457a86130c82 0x95c5a18067043a 0x2640d640678e16 0x13ae117858c84af) (w 0xdca385c5b706e5 0x97c1274805877a 0x205e3118644900f 0x20661b4861f1515))) (q (q (w 0x206e2dc82a30bed 0x2d7257ac3a90c81 0x100a57fc3730b76 0x17541e085ab00b2) (w 0xb5455484d4966f 0xef45484b3b8b6a 0xea43914a918baa 0x2d161b485089687)) (q (w 0xff25aec3cf14e9 0x4ac24c4b8f8746 0x18543034b9188ba 0x23ce1de88f29737) (w 0x1262211c423146d 0xef42ca4a3788ba 0x2aa41b9459586ce 0x17e25cec5b505aa))))) (q (q (q (q (w 0x13525d3c6430456 0x1125d4c36706da 0xb6c1644bab8042 0x29ae2bc8a6a975b) (w 0x25025d7c2c70681 0xf3c5434bb1957a 0xd961b2872e950f 0x1cbe2b083ad0e45)) (q (w 0x2ece2bf83250c8d 0x2bbe2ec838115dd 0x18ca5dac3d706e5 0x23fc5bf4bb785ae) (w 0x204c572867496ff 0x24ea572c067101a 0x5940b389ef0b66 0x7143b887b904ae))) (q (q (w 0x2bb43ca880903ae 0x204c5728673159a 0xcea2d9c067101a 0x49c0d547719282) (w 0x24ee08182f68f2b 0x20324f7c99515fd 0x17542d9806713b6 0x1912033c067101a)) (q (w 0x11d41b945b38c42 0x14c42668994959b 0x186c3354ae58a66 0x2bfe36082f695db) (w 0x170433486390be5 0x2eee08e81ae9773 0x2ef61d6822f0b21 0x1c8a5dfc3d300e1)))) (q (q (q (w 0x38c0f04bc18a76 0x4bc0d84bc38056 0x20ec325882c978b 0x208c329882c978f) (w 0x2f2e126833c9793 0x12725e6c1651361 0x192c41d4bcf897e 0x20e618b883897a3)) (q (w 0x78a5e9c2490681 0xac0f14bd580ba 0x2f6629d85aa97af 0x20925e6c1671799) (w 0xd025edc797039a 0x193c41b4bdd849a 0xa24146867c97bf 0x13fc27d83728513))) (q (q (w 0x277e21b89de851b 0xcf45f0c2db0681 0x4c00889b097c7 0xd1419e4be59062) (w 0x2f960068be497cf 0x181a5f4c1d71049 0xa0a5f5c47108ce 0x92419e4bed8126)) (q (w 0x274c2f7828097df 0x14ec5f545ef8492 0x2fce14d828097e3 0xa125fac46708bd) (w 0x19b2565cacb043e 0x7644124bf785b6 0x2fee105856297f3 0x2ff628a81690359)))))) (q (q (q (q (q (w 0xf0a59ac4671669 0x2ffe2d585a507a2 0x2f921b2c365170d 0x10bc2984b879062) (w 0x3006163833a97cb 0xd34601c16b0329 0x3c60788c02980b 0x300e31b890d0aa9)) (q (w 0x3640cd4c078ade 0xec45644c09832e 0x87a564c0cf046a 0x14ec5a64c0b8452) (w 0xeb41b94b4d9706 0x14ec2e98bf109e6 0xaf430b86089707 0x303e105827e981b))) (q (q (w 0x304619e80e50671 0x1c2609c2610bed 0x30560c9819504ce 0x10341f283c70bc1) (w 0x239c38f871112fa 0xe3404a83fe878f 0x306616f82ca982f 0x15ac2b682011215)) (q (w 0x940f24c1b8ac2 0xa6c4fe4c1d81c2 0x109c13a4c1f83e6 0x308607081e4884f) (w 0x183430382df0591 0x309610a83069847 0x309e0f181e10509 0x30a609781290fe1)))) (q (q (q (w 0x15842b582290435 0x30ae0eb877e8437 0x1272616c56f1159 0x14e61c6853908ce) (w 0xa4445b84310ebd 0xe442b54c2f8526 0x30ce1ed85c89863 0x201e2d588070b45)) (q (w 0x1dba61ac1290355 0x15aa61bc77d0252 0x16343214c398716 0x30f61ed85089877) (w 0x230a61fc66d0cd6 0x1a341384c4193fe 0xe8c24e4c43846e 0x1ae41794c45875a))) (q (q (w 0x172c4034c478d8a 0x312e13485c89893 0x313601380290ad5 0x25ba627c3850939) (w 0x4e2628c12d024e 0x22d209cc009001e 0x182c45c4c53840a 0x315e2bb856298ab)) (q (w 0x2e7c11284710c85 0x1fc262cc56311ca 0x19ba62dc1150236 0x280c3854c5d8b8e) (w 0x317e2ae89fa8e17 0x17ca630c613159d 0x41a631c5cf0b06 0xcc41644c6595d2))))) (q (q (q (q (w 0x19ac1e782db0b52 0x3194633c5bb0cd2 0x184c304860701d2 0x12fc1934c6597d6) (w 0x31041648107089e 0x31940fe81f70a96 0x3a4633862f17d6 0x310630986090c0e)) (q (w 0x1fec2de834b0cd5 0x19044ab82d90a92 0x3a462086451576 0x310630986090c0e) (w 0xf462d283d10b55 0x19d4632c489020d 0x24ae149892a98cf 0x31a603d80870e95))) (q (q (w 0x31a43e180770eb1 0x181c5f58c6680ef 0x1d4066807698cf 0x31b6325886c98d7) (w 0x192c4504c6f90ba 0x179c2098c71917a 0xa4c13986a70e3e 0x192c4404c7398de)) (q (w 0x31ce6398c75911e 0xdec1f44c77897a 0x15b463b810698f3 0x163411a822f18d6) (w 0x1d62635cbeb075a 0x31de2f3841d0826 0x1d7c63dc4170bcd 0x31ac0334c7d9106)))) (q (q (q (w 0x234c32588a898d7 0x2cd2635cc6b11a7 0x31ac30381ab025e 0x2bac63386730baa) (w 0x310411b8249066e 0xeb42c681f50592 0x319e304860701d2 0xf7c635c19306ad)) (q (w 0x192c42e4c7f87b6 0x314e629882e9903 0x16a41e783d318d5 0x41c26280f918fe) (w 0xb240f98c41067a 0x1824074858d03ea 0x181c5f583ad06e6 0x43c2414c6b8a92))) (q (q (w 0x320e32588cc98ff 0x9d41028c85914e 0x2f1c643c7290d1a 0x31de63b8c7c9913) (w 0x31dc3b181d9116d 0x2446378a631912 0x1b40674c7d80ea 0x79463e80af02e6)) (q (w 0x321c63b40af80ae 0x298c49f87d10f76 0x3340d78c6f00ee 0x41c25e848d015e) (w 0x181c0748beb1882 0x1d52057c0670c12 0x217c3df8c778386 0x8d42b680ae98fb)))))))) (q (q (q (q (q (q (q (w 0x8bc63585d50ce6 0x319c1e885d70b1a 0x15245f583ad06e6 0x296e52d8066815f) (w 0x1f1c0d58a27035d 0x319e3bf81d5037e 0x1f5c635c1690355 0x13bc3c687b3037e)) (q (w 0x104c2928c6709da 0x192c4474c6791a6 0x31c46338c74990f 0x128452d86bf12ea) (w 0x20bc5f4877294b7 0x1e140eb886498cf 0x319e6338a5b116a 0x122433a80bd0bae))) (q (q (w 0x41c25e84c5091a 0x2bc321830b12ae 0x181c07482b11882 0x1c92057cbeb0c12) (w 0x32265f5860718ca 0x322e5f58c650c0d 0x1314158830b18cd 0xc3c52d4c67897a)) (q (w 0x20d4464878710ce 0x2ab4018807518e6 0xd463386430ada 0x303457582430ff6) (w 0x182407482b11882 0x123426286750bae 0xdbc22386070916 0xf5c1e685a9046e)))) (q (q (q (w 0x2fac08384bd0882 0x2bc1d38c8b017a 0x7d461d40359912 0x19a223c2c912ae) (w 0x19d42eb8447006a 0x322405783a71916 0xd6304860701d2 0x2fac01a8c65160d)) (q (w 0x16e42d240358c0e 0x66c0b940af8b96 0xcf402f83c30a36 0x169413582690b56) (w 0xf441b9846d156a 0x2aec16c87fb0486 0x1824074864512ae 0x181c01a86410a92))) (q (q (w 0x24fc63e44478cea 0x192c3e34a5b819e 0x319652d8c3b8fae 0x19d419e851713d1) (w 0x9a42238369020e 0x90c1e885ab0b4a 0x191416c87fb12ae 0xd432085491576)) (q (w 0x111e304860701d2 0x31940b8812f03c9 0x255c134833d0a66 0x2a4c08f8c6498cf) (w 0x9b41a4850f064e 0xda41b38c4118ce 0x2a2c62283a90762 0x255c12180af0ba6))))) (q (q (q (q (w 0x2aec32282d90ff6 0x1524304860701d2 0x111c33980350c82 0x16a44f4833c98cb) (w 0x27a6121826504c2 0x9ac2d480550785 0xd9c2ea89e918ca 0x2bc22385d31516)) (q (w 0xb643fd89570486 0x181c0748abb0c8a 0xd432085490c12 0x319620983e693d3) (w 0x41a633c1d10f1d 0x174c545836913d2 0x1fec12180af088e 0x19044ab82d90a92))) (q (q (w 0x3a401a86451576 0xcf201ac6090c0e 0x111e1e885a51896 0x2bdc343c6870dbd) (w 0x21c3df49e986f6 0x343824c4b90b2 0x1f82639c8c10022 0x32264258011001a)) (q (w 0x322e08d80a3035d 0xa0413e85db043d 0x78c0f0827e991b 0x2d42647c011001a) (w 0x2d46140827f00ae 0x28f2644c0131911 0x5c419e4a3d8a36 0x324e6088b509923)))) (q (q (q (w 0xcf2647c013191d 0x325611d8c939926 0x1f3400680110de9 0x18a264bc7cd0026) (w 0x1f9264cc66b08ea 0x218c00680110026 0x174414d8b509937 0x84c0908308993b)) (q (w 0x18245718946993f 0x328e05187e49943 0x6c2652c5d104fd 0x328a653c11502de) (w 0x28c0f14ca3813a 0x32942e88283047a 0x129c42f423d8536 0x32a628c851510b6))) (q (q (w 0x6bc51e80a913f5 0x5bc0b887e49957 0xb6417d8328995b 0x2e5c1ca4caf844a) (w 0x32ce29d856a9963 0x32d6432837b10b5 0xce265bc53b0ac5 0x89413f4cb985c2)) (q (w 0x32645954cbb8456 0x154a64cc34b0b7a 0x3cc1654cbd91ce 0x32fe0ca833b01da) (w 0x182c660c46908bd 0x18a2661c5190cda 0xec0a84a5d94ba 0x2e865d08668998b)))))) (q (q (q (q (q (w 0x307e2e185d1183d 0x8fc663c5bd0b49 0x295c19e4cc98bae 0xb6465c4ccb8476) (w 0x8ac112827c9973 0x189e52e8626999b 0x107620a841d1111 0x13b627684ef0f65)) (q (w 0x211c0b8816f0fe9 0x333e28a81ae94bb 0x17d2668ca970bf1 0x59461a4cd38b6a) (w 0x335e22e8a6e99ab 0x30d628c816f1869 0x28c04b809d0029 0x2b0656083e699b3))) (q (q (w 0x2ffa66dc2130611 0x2444e64cdd8bae 0x22ba66fc1310116 0x13b627687a309ee) (w 0x5c40d680590679 0x14bc54f850e89ef 0x6b460e833a99c3 0x338e309866a983b)) (q (w 0x1ca672c37b1051 0x339e06280cd07b2 0x53a27bc4f71839 0xe4515c1571456) (w 0xedc4ae4c1d8236 0xd1c19c4ce98772 0x5bc08a81a699d7 0x33761248cdc99db)))) (q (q (q (w 0x16aa492c5d71249 0x12a44db4cef8492 0xd9c1b4850e936f 0x13b627684f099e3) (w 0x117a278c2491949 0x85c1414cf38a22 0x8245f64cf5989a 0x24c04686f497db)) (q (w 0x824049827c99ef 0x311c1ac4cf9853a 0x10d421d8372988f 0xea42f5844099f7) (w 0xac1414cfd87ae 0x34063398cff804a 0x340e18383031842 0x2dd41ea89950a11))) (q (q (w 0x8fc0574d0588ea 0x19141d68aac9a0f 0xdb42214d098c86 0x2a8c02e833a9a17) (w 0x1bd2686c2df05d2 0x30ea687c08f012a 0x178a688c7cd132a 0x34561498d138ade)) (q (w 0x345e15182a5192d 0x54268cc6010a79 0x26cc1f24d1b807e 0x193c3e349b38902) (w 0x14445e74d1d8fa6 0x16d45ad8a4e979f 0x28fe2e68a3e96b7 0x34163358d050cdd))))) (q (q (q (q (w 0x347e2bb85cd0be9 0x10e43e481d90f7d 0x2df2690c43d0e96 0x194c3e34d238b96) (w 0x34141a589089a4b 0x34863e685c31a42 0x17dc2fd85cd0b1d 0x18841a3866a9a4f)) (q (w 0x256a695c5b51a53 0x16143e68b7711c2 0x34be54b852c9a5b 0x319a698c5cb0be9) (w 0x16d43378d33869a 0x2b9269ac7bf1a5a 0x29fc2198bb90ce6 0x34b43e68d350f92))) (q (q (w 0x34bc3398cd09773 0x325c5dc8b769a5b 0x16d43354bb99a56 0x2ee65dc89089a5f) (w 0x19b269ac43d06e5 0x2ba45fa4d37869e 0x8cc1d685909a73 0x19343de4d3b8c7e)) (q (w 0xeb41d088fc9a7b 0x2e142dd8c3a9a7f 0x15fc2b14d41877a 0x16ac57589069a87) (w 0x116c3e386f50782 0x351629d8ae30ba6 0x82c164800f1891 0x325c2bd8563041e)))) (q (q (q (w 0x16ac5a6825f15d6 0x312629d85d3170a 0x23926a3c64b0fad 0x7cc11f8d498b22) (w 0x186461d4d4b8ba6 0x35041b98d450c0e 0x14ec3e6838f0702 0x1d0c3378b0a9a83)) (q (w 0xcc42b883c306da 0x14ec2e987cd1212 0x3516030859d1a82 0x35361ca800b08bd) (w 0x353e1c8845d0de9 0x2b8c6a78b791a99 0x16740308d450c1a 0x2de66a0853b0ba6))) (q (q (w 0xfac4bfc97f04e9 0x1540648c6911ba 0x1ee41e183b5148e 0x1f4464b82230416) (w 0x2c2c16f85b50b7a 0x80433886070c1a 0xe7c1c283a5172e 0x1f0c1ba87cd06d2)) (q (w 0x2de41e885a51a82 0x351a338c53b0ba6 0xf0c00483951712 0xf4433883730f8e) (w 0x14ec2e987cd16f2 0x187462446719a82 0x2b8c22b8b890c0e 0x1efa5bcc53b06da))))))) (q (q (q (q (q (q (w 0x1b8c3c787c903a2 0x182417482eb0332 0x7d42c888e50572 0x24ac3df46e387b6) (w 0x8bc11a80c918d2 0xb2410785630ada 0x1b8c3168c970c12 0x1f44585848f0916)) (q (w 0xdcc2db83d70b76 0x14c1ca87b916f2 0x291c125805d049a 0x1f0c3e68009001e) (w 0x2e1412f85ad1a82 0x174c33885ab046e 0x2c7c58546e38a76 0x1f341c88d4f16f2))) (q (q (w 0x2de63388b850a76 0xdcc6a685bb1615 0xaf469e4c498a76 0x2e1412f87d70d2e) (w 0x2b8c1b685d30b56 0x10341b24d3d8a76 0x281439a85e10822 0x12b424086ef134e)) (q (w 0x112c23681550eda 0x1f442c886070466 0x34f432a85b50c32 0xb4624846117e2) (w 0x2c8c1ca856d0046 0x1f343718b790f8a 0x174c2fe87cb0f82 0x35043e183750a76)))) (q (q (q (w 0x19c45c285ad0faa 0x1dc14380c8881b 0x1f42208c27704e2 0x31a41f484170bf2) (w 0x1f5a064c0c90e96 0xae4304861b0c9a 0x3241118c9711ca 0x1ef420886ad12fa)) (q (w 0x92c12680530f72 0x97c3e18375148e 0x19c42d58237170a 0x35041d283a3073e) (w 0x174c2068b970402 0x12b452940c98a76 0x3740aa876d0823 0xb1c306844b1786))) (q (q (w 0x83c10587bb100e 0x97c30d8c97044a 0x14ec2e985ab170a 0xc143dd46e38c1e) (w 0x5543b684ad14a6 0x112c0748bc301ba 0x183c3718b0b128e 0x1f1406486f5020e)) (q (w 0xe141c483a5172e 0x19c420683690742 0x14ec2e987cd0faa 0x16f44ac89d88193) (w 0x182415c8919192e 0x14ec2e986131882 0xdca064c0c91876 0x2d321c4c5b70af2))))) (q (q (q (q (w 0x186c1c4859106ce 0xae43048ae30c2e 0x9145c2821b192e 0x1f3400480610496) (w 0x14ec2e9856b0452 0x1bd2206c0c911fa 0x182412780e9042e 0x19c630b8c0d0c0e)) (q (w 0xaf437a8217049d 0x1b8e303860901d2 0x8e4358828904e1 0x1b0417b82f301a2) (w 0xc44319873f0d1a 0xcb43e587b50f7e 0x15b42fe87b9049e 0xb3c11b820111fa))) (q (q (w 0xc143dd87d50c1e 0x1f3430e8b0b1786 0x1b8c16f82e50c36 0x15ac20681f90ce2) (w 0xa2629d85d30192 0xa24137864d1265 0x7e4371861b0fae 0x1034064853b0ad6)) (q (w 0x90c48442898ba6 0x15ac1148289192e 0x32447e853b0ba6 0xb3e69085f68513) (w 0x186c30482bd1211 0x15ac11485bd192e 0xa242d280c911fa 0x32661d85d30a76)))) (q (q (q (w 0x1002144c57d06e5 0x17e21ffc3ff0ce6 0x12b43c044018b9e 0x12a445d440d894e) (w 0x1df2338c40d0f16 0x2b32259c8930966 0x14cc54f852f0752 0x3a416646b18a2a)) (q (w 0x1112371c2df0c06 0x22723dcc36906da 0x2c12259c6710966 0x9fa338c4950746) (w 0x38416647cb80b2 0x14b248cc3070606 0x175c33a49338812 0x2a7e1d5804494a7))) (q (q (w 0xa0a4a9c24b12a5 0xf7c03847cb8f96 0x6540cd866f00a2 0xd9c510897a959b) (w 0x312606487d296f3 0x191c32184710e15 0x8bc11482828e17 0x5c40b789cc9a43)) (q (w 0x27da4a1c1311286 0xaec19d4d3d813a 0xcf41238c209a83 0x176c33a4d458676) (w 0x149432d85e49a8f 0x353e4ee86f70e3e 0x1b6a32dc65b0a49 0x1341dd81db0d4a)))))) (q (q (q (w 0x1a34139864b0c9a 0x16bc2d8865b0e02 0x7a40ed45af8bca 0x1b6436d86b30d4a) (w 0x149402684f50776 0x9cc325864d0946 0x1ca4393868d12ea 0xfa41ae83770b5e)) (q (w 0x1362098d4f07ce 0x24fc3a581d90f91 0xdde1248aa283d3 0x14ca1ddc5bb0cdd) (w 0x7c02244a394f2 0x16be079815889eb 0x16c608a811b1361 0x163c1d683b102b1))) (q (q (w 0xd9c1b684d68b1f 0x12362468b348cb7 0x2ab2352c055177d 0x175c4e946b38a92) (w 0x1c062e68aae8db7 0x31f249fc13118a1 0x26468749d383d2 0x16c608e85b0955b)) (w 0x25a2557c517165d 0x17344f24b2f8a32 0x95e28d825693cb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,155187536629009941001522088499809878556706),(13,1349335297463611990350640413746811213680492578),(26,1121530463943147702),(32,954875282531164297),(38,2535581004225035443403865492676622),(51,1425454),(59,927828394320977935),(65,1094477526070411403),(79,1121530463808970968),(87,132506319167658),(94,1818831),(100,133606166216734),(105,3813882065134267505692918882532686877061300258),(120,8117414171978633552019),(123,101250895091998261088796686),(131,1099011914909532372),(134,950360688727310483),(156,963870386017198219),(160,1121523865060974759),(163,55919313100224310939861132),(186,102265185861787),(187,1026944424327389391),(237,1342104577746755594),(239,23757471843),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(244,123155906691137),(245,14905419600110310195234),(246,92918531571846),(247,95117554827398),(248,99515601338502),(255,136355885326525),(269,71939609680754869359984774),(270,1094498417932353582),(271,1035927981128999046),(284,11289920815357093109778),(286,8892118868581690892434),(295,837765199746654346),(299,113810125045905),(324,9187528014429429596364),(326,1026944424931295389),(327,13577348635934796931113),(341,131953275027600),(342,31435871654542306642804758),(346,100957481194278136622710854),(356,837769598330101906),(357,1089971177462849682),(358,1089973376486105234),(359,626470506440747325873173282846),(362,139104395927753),(433,6494033123002691993736),(434,511805285337479959051515661745160391819330),(443,134702725243055),(452,8892398124748299337940),(460,569519823360496332880223518854),(477,139102986543292),(479,626471110903657152431429091516),(483,13245271208861257801798),(485,828762947153215635),(488,130857051988138),(506,1139544862318100653),(511,936862535504150670),(512,1085495067505451184),(518,1008889887535603799),(520,4464634531228745654297),(526,1080977166776803345),(527,2028478670243140771177216585777168),(529,1085492868750647503),(530,8892402629995448893585),(531,34155991687194967395319822),(547,76171182144857987270131866),(550,8523395679932774531207),(551,626472924476854022259514900667),(554,999917329071677587),(582,14564352151),(591,8191322758105713991815),(593,8412728729587934691532),(601,1117015867252736089),(628,8892357587953002447060),(629,1080992019110232241),(630,138553498763357),(632,1085470326346080422),(633,71939646596776410427867342),(634,900812294585450633),(635,8191201148271995338903),(645,138553499295900),(646,1089975025887764626),(668,8191322759758806696071),(670,16242229475),(671,130857722667147),(673,139100771557515),(691,4706091024657837519533771406647470),(696,8966189606292032299214),(697,1657439569421598768),(698,109962371203209),(709,1117024664621465768),(710,1080992019110232232),(711,74961998034774438123348116),(712,1117024664621220008),(714,8486502190685374505165),(727,7969822201690302128264),(728,716156463526002742),(729,1139547609419415733),(740,1135039063399170220),(759,72846562223323878868246670),(776,13724936101522781667380),(787,9150688575525389566132),(788,1117027414004367540),(789,1135041812513849524),(790,1135043461982617780),(813,1008925627905581208),(818,1551067342738328314117547611689461739965684061153705271441),(824,70428415494743934782554318),(827,14351864145614343323654),(828,589328980125787104889837568134),(829,14499438098204019736582),(830,14315123789751604543522),(831,2312442300355490579888528234397714),(832,14942159955973048975366),(833,73450729886136926427529384),(834,15089887040847405711394),(835,1508763056686546982),(836,3023169),(837,3514655),(838,3547439),(843,5111756551216299013700069774164103),(844,3547423),(845,12986944727089064575051),(846,963869287847886934),(847,3186987),(848,999901932285010067),(849,3219763),(850,111611974123661),(851,3383599),(853,3481903),(855,1035929630799093894),(856,9039954060190284447903),(857,1080992019110232231),(858,14315123807345938333762),(859,11326598117525976858630),(860,3383607),(861,2548015),(864,3547447),(865,80273610948675),(870,3547457),(871,999917878962176135),(872,111230141562606080072745008),(873,3285347),(874,9335147005764091478195),(875,55497297287835200326191574136708972610),(877,129755929600175),(878,11437373169657520209951),(880,9187550532427432263849),(881,134704335896755),(883,8523395679932775022793),(884,7674768884196946591880),(885,123709958037712),(886,3449175),(888,8781695141208057634985),(890,711649014735487006),(894,74962293209726508034818248),(895,626471110239484295984830455961),(896,1121528814205984976),(897,1035908187906162790),(898,1089951383434608754),(901,616566986126468818063624437936),(902,2941263),(903,833265998635532440),(906,1585388571379564624),(907,1139544311555645621),(908,103366643785882),(909,1950157048700657686),(910,1080944184179867760),(913,614090803816416130059610947782),(914,1892574),(917,76473524271219437389439130),(919,614090803816416130059611087046),(920,9335137990867450216649),(921,702641815480746012),(923,846779545692643467),(924,837771247530205330),(928,1116972981198831736),(929,8523350641186648252554),(930,569520428339951009103682846920),(934,122408203798455938494070850),(935,9298240007917235052746),(951,684627416971264024),(952,8965964399367460831366),(969,299616552525258930575983132742),(970,999899733261762707),(987,1035923583082487945),(988,1080981022584717456),(997,1071953480082833547),(1004,1085492869623152855),(1005,101167352135815),(1006,549700389434255049740580765750),(1008,837749804301860922),(1010,80273610948672),(1012,569519521424225365398325026966),(1013,927821796849270862),(1014,16980418748),(1016,80273610948698),(1018,1008886590141939808),(1019,7822338331537795268742),(1020,824256598411174023),(1021,8412526043962317013138),(1022,8892402621749313249456),(1023,1035943925054292115),(1025,1135006073687965820),(1026,1026937277166215368),(1027,8781668103664690380938),(1034,1139543211977195721),(1035,1121515068766748853),(1036,76473745650164372365574357),(1037,1085498366040055953),(1039,8191327264457543041159),(1040,1094477526137757862),(1052,9150404751430072582169),(1129,16913399920),(1133,95665095319569),(1134,95667176218673),(1135,12322934001327489499206),(1136,125359158403281),(1137,8781650092016033931406),(1138,71939646596776408078729384),(1139,3383655),(1140,2941249),(1141,121508719665298),(1142,2941231),(1143,9150621011627119288416),(1144,846779546229465235),(1145,8781650092016234799246),(1146,3449209),(1147,3088705),(1148,3088753),(1149,299616552525258935523852427281),(1150,133606233923782),(1151,1026940026482163865),(1152,73146911988722182323912850),(1153,13872496542763753201752),(1154,16644522104),(1155,102265185329182),(1156,12483543070),(1157,36573843362457421347078166),(1158,3088743),(1159,36574286196931022469922886),(1160,131953878499419),(1161,16107651184),(1162,15436562534),(1163,3481959),(1164,8929061902373466046630),(1165,100617260703894),(1166,1139547611231781084),(1167,1026940026280878283),(1168,3023183),(1169,1026937277300465809),(1170,102816082608270),(1171,11142297321521979711530),(1172,1094477526137757846),(1173,34156139369243293977493518),(1174,1080949679992873053),(1175,1094478076094701715),(1176,123157785346139),(1177,1013431976714764369),(1178,15033172027),(1179,108205613165563492789141574),(1180,12482994240),(1181,11437373169657520111641),(1182,68916963040788673358667911),(1183,824246153117778006),(1184,1094477525801844870),(1185,67103315930837360607084678),(1186,11437526296992653131814),(1187,1135043461982617785),(1188,999917328803635350),(1189,3023207),(1190,34156139369264188121284678),(1191,1697919189174255664),(1192,36574175493949131160223792),(1193,1071986465498849419),(1194,132502896615563),(1195,837771247731761298),(1196,139104596893867),(1197,139104396050640),(1198,2028466291749516060052333485178886),(1199,1121523864993988761),(1200,1139547611231568050),(1201,1013431975909335193),(1202,851266649557827642),(1203,1085491220154351823),(1204,999917325447798926),(1205,999917325447807129),(1206,999912928475078810),(1207,963850593868234838),(1208,64683988425961073888247894),(1209,6752269523437428572296),(1210,3514721),(1211,2892097),(1212,3481935),(1213,1085491220154351817),(1214,3514703),(1215,1508732266602610702),(1216,3449143),(1217,1121529913046130869),(1218,138550948094010),(1219,16912957498),(1220,8264992611671437213754),(1221,707150362641645626),(1222,1134987379708313724),(1223,6862904954082770862138),(1224,1139536065151566031),(1225,1139536065151492249),(1226,1139536065151606984),(1227,1139534411051253838),(1228,1445681871819423758),(1229,139103590367388),(1230,1396217593001721878),(1231,2629943),(1232,1544765462205054998),(1233,16980418780),(1234,2810143),(1235,3383639),(1236,3088727),(1237,69519986937908557633470598),(1238,7896026205551691227270),(1239,1891538234929102862),(1240,819735405792378934),(1241,26599578134329822517215302),(1242,1040432131183337622),(1243,29319845718421472788291606),(1244,9187573042176412975271),(1245,1117015865104793657),(1246,999912929280385163),(1247,1139547611231617208),(1248,133606032556210),(1249,16309330098),(1250,103366643826827),(1251,842270997189091467),(1252,999901933560127627),(1253,716152614697943104),(1254,824241204979908742),(1255,842260551895662682),(1256,1071959527463968934),(1257,15033680016),(1258,14899863727),(1259,1139547611231699122),(1260,133606502359210),(1261,15973753039),(1262,3383631),(1263,9335137999662871871633),(1264,1139547611231748312),(1265,68010268662564698605879360),(1266,1085494517078286505),(1267,2941271),(1268,279805884750272098667825020966),(1269,8781690611216728539278),(1270,13208413754460270542886),(1271,76473708765682324488224968),(1272,121508115734677),(1273,116560246309013),(1274,16309330130),(1275,8781492448984833310859),(1276,1013428127551529110),(1277,1035923583082487942),(1278,614091106047893552814687125672),(1279,16711983288),(1280,842274297670213779),(1281,1085498366644265136),(1282,3481969),(1283,1135011022027186332),(1284,8929066404872709161106),(1285,130855441244333),(1286,1135039063399211180),(1287,1080987070167130256),(1288,136351858475181),(1289,833263249520951440),(1290,1035927975893524519),(1291,103366643761203),(1292,103366642786347),(1293,65289669010057027776749704),(1294,102816753819802),(1295,1400645325454360590),(1296,1026944424662892697),(1297,1693481561117065272),(1298,6862832853051513225232),(1299,6899798441129872670736),(1300,9335151509363786260680),(1301,55617229232785142051913864),(1302,977373487780929670),(1303,8781560010126807957660),(1304,71939277558301695017074823),(1305,1116976274834137143),(1306,1117027414004408500),(1307,8966117537701803770003),(1308,13872496542762075086873),(1309,13208332681418425950255),(1310,113810125013127),(1311,1085497268072218825),(1312,130857051578507),(1313,130857051201579),(1314,596759038729692485308101558416),(1315,130857051480203),(1316,1139543212849643690),(1317,1508768004556062768),(1318,139102985822317),(1319,139104597450972),(1320,711635265403674654),(1321,1818799),(1322,139104060407989),(1323,1071960626908471438),(1324,1071952929991499918),(1325,67707520536674302189174815),(1326,8264857502583775559738),(1327,1693488158186602552),(1328,1085491220020134095),(1329,1080959577744744497),(1330,1080943079768596527),(1331,3023191),(1332,1116927895785627673),(1333,8892402627248079364297),(1334,8191106557286322126983),(1335,69521425950599287017750662),(1336,1013397337668722827),(1337,3449191),(1338,1026942225639637192),(1339,614091106047893552814687387848),(1340,1026944424662982860),(1341,851282596235452572),(1342,100616656593031),(1343,1121521666642092236),(1344,1026940026280837319),(1345,1116994424494465176),(1346,1090002517302526122),(1347,1026942225236975816),(1348,9298280542513307254996),(1349,75264635363109006095352008),(1350,8486326530506415587462),(1351,69521425806464304578453638),(1352,132506319446221),(1353,1121520017039089872),(1354,8302034751048260427926),(1355,1085492869623087313),(1356,999886538786611339),(1357,134156726853683),(1358,1094477526070509718),(1359,941344690761965702),(1360,9150598492536249622680),(1361,134702725243050),(1362,1094477526070542490),(1363,123709958095049),(1364,139104060383445),(1365,8486466091509342396455),(1366,932325396946477086),(1367,1040450275608510671),(1368,34156139369260889183813712),(1369,9187564044325960188108),(1370,133605831188693),(1371,1013412731167121555),(1372,1121530462063894697),(1373,136905573990569),(1374,103366643654795),(1375,1094498968359362743),(1376,454633859402228370675813027716574434410502),(1377,134156727935186),(1378,75264598406563314047271062),(1379,9187564047074940551344),(1380,8597119583838369095820),(1381,589328979572240649896141635718),(1382,76472675504789025985822864),(1383,1099011914909311159),(1384,13208413754460270772294),(1385,851278747542053002),(1386,131402311057547),(1387,5132063720829920483788770644697288),(1388,3514711),(1389,1071986468854546636),(1390,65289816507438526236926088),(1391,7896134317234737184967),(1392,716157013214765195),(1393,133605831123122),(1394,9335174022963675250896),(1395,13577312604388260962352),(1396,1121521666105204940),(1397,1094477525802115206),(1398,1139544312226742453),(1399,1121523315976560841),(1400,9187550532427432255689),(1401,1121521666105114777),(1402,1121530462131069129),(1403,100949475365906288218857546),(1404,6789090952341408063623),(1405,95664021553177),(1406,4665518776601335753301451452547272),(1407,1950089428668301334),(1408,16175128798),(1409,1950088878576943126),(1410,69521425955105635693084872),(1411,1974494),(1412,1139544312227045589),(1413,76171477315282266889027794),(1414,616567892894588977933727752392),(1415,846779546229530781),(1416,623996742240588306150480822446),(1417,8486331036855090659496),(1418,824256049930616982),(1419,1121529911972389045),(1420,72846562326920966499369165),(1421,1139541562374045869),(1422,100949475338882491699814470),(1423,1139541013155184840),(1424,589329584920792352575284904135),(1425,71939646596776410226475208),(1426,8117337594290481823883),(1427,8781690634858375987335),(1428,8781690634858376011911),(1429,139102986395821),(1430,9187573055923462873301),(1431,118208171548814),(1432,911191878703055561616668893287),(1433,1022417731398590602),(1435,1017935575536754827),(1436,1013431975707648145),(1437,9335169526510806311126),(1438,1094475876803010707),(1439,8597223194669492920498),(1440,1139544860908806325),(1441,5030631864864154737936527861096646),(1442,1008927826257715356),(1443,1139547609687875765),(1444,1139544860908806301),(1445,8929070911221921120426),(1446,76171292834336228805017802),(1447,842273746773524627),(1448,8781442908838840983698),(1449,9335137999664281403596),(1450,999886538518175879),(1451,122056462155799),(1452,1843407),(1453,139104395952309),(1454,1026942225639629000),(1455,549711876369390733312516104332),(1456,1052317043181588912955169054823),(1457,66498742345067553988214924),(1458,1071986468854669517),(1459,75264155639668451246006425),(1460,1121529912375042229),(1461,842273747780214938),(1462,139102986281117),(1463,1121523865061089449),(1464,1932097572630626384),(1465,972895731106177177),(1466,1139536064882999453),(1467,1139547611097399465),(1468,8892357587953002291353),(1469,7969822195092963901585),(1470,1085498367919333552),(1471,68916963040788673358717081),(1472,76171477315283916290687186),(1473,73450766964290802591318220),(1474,133606502359242),(1475,819754099772031030),(1476,1139544311555875029),(1477,1139544311555596466),(1478,797232803033186448),(1479,71939683449722264924799177),(1480,8966117537701804040339),(1481,1121520016703463627),(1482,9335137996365880893652),(1483,1071983720075436198),(1484,1135043461982617789),(1485,1121529913046376658),(1486,1139543212178481356),(1487,616566079210716153310124359854),(1488,139104597278893),(1489,1094478076094898330),(1490,1121529911972421813),(1491,75264635367617004037603497),(1492,1117015867454570701),(1493,900812295659192457),(1494,851282596369686674),(1495,1094477525197996179),(1496,8965964399369138708614),(1497,1121523315305160857),(1498,1067478470241165512),(1499,13872496536163193389109),(1500,9335174030106943537182),(1501,999899733261754510),(1502,1117024664621359281),(1504,614091710584599344173123436742),(1505,116009685147786),(1506,8191322730068435910791),(1507,16912924726),(1508,12483739702),(1509,103366643630219),(1510,6715331001493094449206),(1511,1013428126947156118),(1512,138550679658550),(1513,102816284008602),(1514,94018647244934),(1515,770207355635908746),(1516,1094505566838538410),(1517,100066027552785),(1518,102816283836555),(1519,133053121519670),(1520,851283146058317978),(1521,102816485294234),(1522,1013431976714690705),(1523,842272647530389658),(1524,100062068129817),(1525,133605831155925),(1526,8781442908838773792903),(1527,103366643802266),(1528,133606166700245),(1529,8892402596458196713614),(1530,119311374639250),(1531,1139544860908757171),(1532,100062068129809),(1533,8781695141208057569449),(1534,1013412731167154318),(1535,1071980969953935498),(1536,1094478076094660755),(1537,36573843430029008950460454),(1538,9335043396029929128083),(1539,36574175471422335722389542),(1540,990895282651816076),(1541,1049465169229701254),(1542,1121529913046163637),(1543,8781690607368437842089),(1544,103366643761299),(1545,8892402629995650326701),(1546,66498447057536491931697290),(1547,67103316025426149807104135),(1548,1103514961828012178),(1549,4827785482278861670450123736801302),(1550,455616342354618254502495666311),(1551,76473708761179824573505709),(1552,98416425255046),(1553,8966135548799832473746),(1554,1040432681274695830),(1555,8781438389294415822982),(1556,968361341193633882),(1557,83569394008129),(1558,1116954837042126938),(1559,67707557569739948162424879),(1560,8781690634858912858247),(1561,1135039063399309484),(1562,118210050646163),(1563,48060409819999336426815512),(1564,8781690634858913194150),(1565,16912728094),(1566,1067476271821914268),(1567,9335151502765642449052),(1568,1139547611231699126),(1569,1950152650117210150),(1570,1049460773398061206),(1571,19647258430258388293517350),(1572,127004197142558),(1573,927828388952268815),(1574,1071983720074961031),(1575,8523395679932774949014),(1577,8486511180284925698087),(1578,9003020029747459407968),(1579,9187564047074940698790),(1580,616566079210716153309923033262),(1581,716156463526002778),(1582,1139531665762648237),(1583,8597079050343285055622),(1584,9335174031210079281335),(1585,9187564045973885411529),(1586,12322934001327489499150),(1587,711654509541597214),(1588,711647911263723535),(1589,999901932285042838),(1590,16912179264),(1591,2064448),(1592,16913268832),(1593,8929034874177625145458),(1594,16913121358),(1595,79171347283999),(1596,12322888959833724805134),(1597,13577312602188029493265),(1599,12617969311018801094687),(1600,1024064),(1601,138553900974171),(1602,16913317990),(1603,138552290271310),(1604,8412553066109837049914),(1605,999895335215243399),(1606,55012618834602977764950150),(1607,71939498793112749145948328),(1608,846779545692659851),(1609,8781496958631842013354),(1610,8781496958631842013357),(1611,810742502202261534),(1612,9335169527058078793901),(1613,98967590600768),(1614,8892118868581959295122),(1615,824256600088977543),(1616,9298276039463032791218),(1617,788217355763310656),(1618,1085464278964977830),(1619,8191196629278802469006),(1620,1004390136198930496),(1621,69521425914547397637431446),(1622,842260551895662656),(1623,136351858450599),(1624,589329282504815960586850713734),(1625,1094505566838505638),(1626,1035945567341568064),(1627,1094505566905884838),(1628,102816753819818),(1629,1071958427885191337),(1630,1860043827621675046),(1631,599229476871020902566990135449),(1632,121510397894802),(1633,626471413319520937384399331474),(1634,7969898747490334834823),(1635,1139541562776461482),(1636,139103388950701),(1637,8781492448434943377550),(1638,833262149740863630),(1639,123705729663118),(1640,72846562326920966499369136),(1641,1139543212849692848),(1642,999917325447831699),(1643,601708380518645410685210747014),(1644,788217355763310608),(1645,824256600088952967),(1646,1017926778034184330),(1647,7932924197847889485967),(1648,9298172445126060310684),(1649,1139547611231781052),(1650,7600878270131204579382),(1651,53199082445646305766228104),(1652,2028466291749516073564784185065478),(1653,1139513522210095274),(1654,842260551761551502),(1655,1071980969685639343),(1656,138553297805468),(1657,1013432525933666450),(1658,8781690634856295686279),(1659,6457072074813548388382),(1660,788223404620783751),(1661,1026944424327389329),(1662,1067481219825541326),(1663,1071953480082710663),(1664,1004399485672153223),(1665,67404403669590202182320266),(1666,9335115476167445512380),(1667,132506319184045),(1668,75264635363109006095089831),(1669,8265100726655300206736),(1670,134702725243019),(1672,1013431425616298014),(1673,13577348635934797389872),(1674,111225640025577860217970735),(1675,8892141388778314014750),(1676,134705611301043),(1677,7969898747490334834833),(1678,16241639454),(1679,1121528814205984944),(1680,1071984816164249742),(1681,132506990485680),(1682,10603683870),(1683,74962293209714411527602344),(1684,1139547610761617589),(1685,1139547611097161909),(1686,596757225045819669482001039536),(1687,139104597450940),(1688,132506990739632),(1689,76471531802145155757645854),(1690,8892357580805304320145),(1691,1139544860908757149),(1692,9187505488733570433170),(1693,131957033476281),(1694,8781492448984833450123),(1695,133606166700233),(1696,846779546430816403),(1697,9187550532427431878822),(1698,6936818041062713122950),(1699,15503966383),(1700,5030631864864080928426838770172072),(1701,614090803558139179633424572587),(1702,7896161342680993431751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x305a078c34501e1 0x4c3fd4b358a2e 0x10a62148c628ff7 0x303a29cc5170a71) (w 0x46c5aa4bbf8bb6 0x305e0fd8c1e981f 0x30e260fc5cb19a5 0x4cc66d4c398bb2)) (q (w 0x1bfe25c86fe98a3 0xe22631c1f91931 0x175c4a943898a96 0x2c2e4fa8b0a92a7) (w 0x17ba40cc3711031 0x177456545ef8b96 0x2dfe28c8b7e9597 0x1ac252dc19d14b5))) (q (q (w 0x146c65546b18a92 0x32664ff8d0898fb 0x2d9a60ec1f51839 0x172c58c44b7896e) (w 0x19963328cf09633 0x4de09b800b0275 0x2d3209dc5030dfd 0x2c60e46ff8ba6)) (q (w 0x250e28c8942969b 0x2f022b8c5d30ae1 0x1ec1f44b678ba6 0x32225e0c37b082a) (w 0x18b43044c1d9096 0x9424f4c8995c6 0x27ae2ed89ea893f 0x2c8647e853b1641)))) (q (q (q (w 0x1576017855d1815 0x32ae44784150ed1 0x77a669c37b0aa9 0xf341e14cdb8e12) (w 0x343e2a58ada9a13 0x35462a38d4f86de 0xb36166800b13f5 0x354e2a4854b0be9)) (q (w 0x3556447837b1199 0xc226abc1650f29 0x1e6a6acc127058a 0x2e5c2c84d5b8396) (w 0x15bc46c4d5d8ac6 0xf2c3ca4d5f919a 0x2ad408343cb824e 0x358e08e81aa9ac3))) (q (q (w 0x16942d18061049d 0x359e2af86089acb 0x190a6b4c37912b9 0x105c4414d6b85d2) (w 0x25c0d74d6d8ebe 0x16941e885c89adf 0x35ce0098c269ae3 0x3400880130e81)) (q (w 0x32c42b54d759186 0x241e086789963 0x35de1248c928cf3 0x1ca167c5c3059d) (w 0x4941824d7987be 0x35f62cd85f49af7 0x32826bfc5110ce9 0x170c3374d818586))))) (q (q (q (q (w 0x361612f83389b07 0x20826c3c4ff14f1 0x79a6c4c6830446 0x151c00680110026) (w 0x363615b87fa9b17 0x446c7c01303c1 0x11b423582ec9b23 0xcf402f817285db)) (q (w 0x2a8c3224d939822 0x16341d48b8e9b2b 0x9242eb8c92971f 0x366610b853c9b2f) (w 0xa02619cc330b4d 0x36762e88d9b8542 0x36326cfc0930509 0x2a142d34da1853a))) (q (q (w 0x368e1618338950b 0xb0c410802b0609 0x8346c683049b4b 0x4fc1954da78056) (w 0x36ae17286089b53 0xc1a6d6c6270cd5 0x191a6d7c027004a 0xffa6d8c3a9074e)) (q (w 0xadc3154db38706 0x37c1824db58586 0x36e62eb85aa9b6f 0x36ee49285d7148d) (w 0x36f66b882650b49 0xc126dfc2950e95 0x8541814dc18256 0xc1c1078d8c9b87)))) (q (q (q (w 0x83c6584dc5860a 0x37261bd87c29b8f 0x19d2069c37b01a5 0x19246244dcb8a2e) (w 0x12b4081890a9b9b 0x32ec6c54dcf862a 0xc7c6c54dd19972 0xd1c19d4dd38636)) (q (w 0x2e7c62c8a809bab 0x4bc61b4a818aee 0x4b43b74b9f88fa 0x26641ac4c37824e) (w 0x44009876e9333 0x31663c1800d0f06 0x375e18e8207060d 0x78a6ecc23b1821))) (q (q (w 0x1faa6edc013001a 0x22140098011001a 0x221c10288289bbb 0x190c33185f49bbf) (w 0x378e47682749bc3 0x190a476c8ed0aa5 0x172c5244de58c26 0x43c07f877c9bcf)) (q (w 0xab610282ac9bd3 0x44009800d0fe9 0x73c0e587469bd7 0x65402880709bdb) (w 0x4044154def8336 0x37aa6f4cde90ee6 0x4c6394deb9166 0x1006218840098e7)))))) (q (q (q (q (q (w 0xdec6f8c08707d5 0x37d608782f69be7 0x25142a9860f1535 0x23d44c08a730c66) (w 0x22e432788a09537 0x331e1218cc69bef 0x9c26fcc2431b45 0x369c1834dfb846e)) (q (w 0xace15982f89bfb 0x22e26ffc3df0b91 0x782700c8bd0c36 0xac1748d0d11e2) (w 0xb7c1728303060a 0x193c3258e009c07 0x1ac43234e019142 0x1902358c4d10c8a))) (q (q (w 0x219a702c54d0a92 0xaa2532ca6511ba 0x13fc5104e078456 0x382625f88950f42) (w 0x2b4c705c00f0591 0x265430d866f0662 0x2b4e2a68b0b0c1a 0x32c063822d0551)) (q (w 0x1e140de87ce9c1b 0x3846161860a9c1f 0x214a6cdc0971b35 0x2a0a709c6530492) (w 0x194c4484a8383f2 0x9ac13280ca9c2b 0x227c32588909c2f 0x18dc47b83589c33)))) (q (q (q (w 0x6b40b3896e91ef 0x13de27b81aa9c37 0x253c3194e1d82d2 0xa6414e869c929f) (w 0x32246868bc29c3f 0xb0c55f89291042 0xc1a494cd81159e 0x2c9a710c2190242)) (q (w 0x25c5fe4b27842e 0x38960b58d409c47 0x357270ace151085 0x1a12713c5631a42) (w 0xa2c342c313061a 0x38ae0b482569c53 0x178a716c16b12dd 0xdca32fc6330cbe))) (q (q (w 0x25c0d64e2f972e 0x38ce12582809c63 0xa024fbc08d13ed 0x31346584e358142) (w 0x38e60b38a989c6f 0x350a71dc4d10c89 0x350e2eb853b0416 0x17da1c4c3890bed)) (q (w 0x169a71ec5d10846 0x14ca71fc5b7077a 0x33ea720c513085e 0x14cc721c52f09f6) (w 0x391e59c8a211c8b 0x6dc449875b0f42 0x1df444a81c50382 0xa5c63d4e49837a))))) (q (q (q (q (w 0x4540b281a69c97 0x1834571845e9c9b 0x39461cf83949c9f 0x19da729c0970eb5) (w 0x10845104e558216 0x395e2bd8c1e8843 0x170c3378b7d16e9 0x288e3078a229cb3)) (q (w 0x396e1d883ab0bf1 0x54c0a780211459 0x17da516c2e105ce 0x9c6054e5d952e) (w 0x397e2dd8af29817 0x17042c28af30c8d 0x33ec29a4e61864a 0x25c2731c4d10c3e))) (q (q (w 0x25c60d581ad022a 0x386e7268c8b1c35 0x25c404e816512dd 0x33ea4b8cc8b1c36) (w 0x386e29785310992 0x307a732c6130cd9 0x2a445404e678466 0xdca540c53b11fa)) (q (w 0x39a62fb8a0307b6 0x39560cf81051ca9 0x14924b3c51312cd 0x29fc2994e6b8962) (w 0x39b627d84ff02ee 0x14c429984ff14fd 0x39c629d8c409cdf 0x12bc369872d0c21)))) (q (q (q (w 0x154c319863703be 0x20403e86808c23 0x1b4e07482c88d03 0x1842396c6190cd9) (w 0x1ae448b8735176e 0x17da308c2f30d7a 0x39ce2da8bb78b96 0x38ba73ac43f0a61)) (q (w 0x38be2e9853b0c32 0x39a273bcde90f89 0x26542974e6988de 0x39ee65083049cf3) (w 0x169a73ec53b1961 0x2aca73fc25904ca 0x17162fb85f90b8a 0x1714559c4371a69))) (q (q (w 0xa94151869c9a6b 0x1f2c67f8c209d03 0x309610a8c250606 0x399a741c2e10cd5) (w 0xb947414e67853e 0x340e3e58d029d07 0x3a162fb8b7d1a09 0x26fc6f283ad09d5)) (q (w 0x39941d68b7489d7 0x1422743c9bf1bca 0x8cc3784e8996ea 0x3a2e15c8b8a8de3) (w 0x10f451f4e8d8a76 0x38be2dd8e2e947f 0x15e62bc843d0bf1 0xc842be84d30c8d))))))) (q (q (q (q (q (q (w 0xb6c17083029d1f 0x3a4e2c383729d23 0x16ba74aca7f0a5d 0x1c2c2fa4e978632) (w 0x3a6618887968e17 0x3a6e46c864b1159 0x3a7632586491155 0x3a74457864f11ad)) (q (w 0x3a7618282c311af 0x55235bc6b70471 0x91c39b4e9f8042 0x1da4325875c8e6f) (w 0x440f083089d43 0x3a8e6c68013001a 0xd02752c09b0a39 0xcf2503c33b140e))) (q (q (w 0x2352753c26904be 0xd7c24348d58c92 0x35435b4ea986b6 0x16fc2d340d583ba) (w 0x16fe1bd8a3a83bb 0x1f4a35bc0e717e9 0x9246cf4eab8c92 0x180c30280349b3f)) (q (w 0x3abe57986449d5b 0x3ac613482611a3d 0xa12759c24303b9 0xec40224eb5814e) (w 0x1d6420987629d6f 0x3434008441d883a 0x235646a88d89a1b 0x135a75cc64b0efd)))) (q (q (q (w 0x1914321846f075a 0x3af62c483729d77 0x161475fc2a50bf1 0xa02761c4311d83) (w 0x3b1e11d8ec58532 0x20e651988390ee5 0x28ce5198a690eed 0x11f46f481030ed9)) (q (w 0x1dfc325878c94d3 0x3b2e12180ae9d93 0x3b363c686490f11 0x3b3e14e82070505) (w 0x376a540c5771501 0xc8c3224ddb8022 0x3840aa4ed18c42 0x26fc30f82cb13e6))) (q (q (w 0x3b4401e83251576 0x3b5632788689da7 0x1fea76bc613020d 0x338a769ced11da6) (w 0x3b4a61ece65187a 0x193c3d74ed39c0a 0x3b6e32787d29db3 0x362a76ec64f1171)) (q (w 0x184c4eb8edf9576 0x4c00881729dc3 0x201640285a29dc7 0x1c12772c64f119d) (w 0x2012773c64f157a 0xd1c6f54805963e 0x192c44f4b1f8696 0x3bae34485e29dd3))))) (q (q (q (q (w 0x169a76aced510b9 0xc647514eed8782 0xd2c6c24eef863a 0x19cc1268eec9b0b) (w 0xd1c701866a9ddb 0x3bbe77783049de3 0x19cc2c282a50be9 0x31ce4608c729de7)) (q (w 0x19cc6c58ddb0b49 0x1c661a587189deb 0xaf43fd8e5f1575 0x22a277bc54b0c26) (w 0x222a77cc8cf0c9e 0x3bf64408efb8c9e 0x2aea77fc64f10b9 0x151c6c583cf15e6))) (q (q (w 0x184c3398c410b4e 0xd2c6c14f01923a 0x39867308ef29b07 0x3bce3b383110ea1) (w 0xc0a573c29315cd 0x4846fe4f0383c2 0x14726fec32113fe 0x14244d14f0588fa)) (q (w 0x3ea783c36f06e2 0x27ca06cc0d908f2 0x15c0b94f0988f2 0x17dc21b85089e17) (w 0x376c77183409e1b 0x360c23a8f0c9e1f 0xa8c33983f50b86 0x9dc35d89449b07)))) (q (q (q (w 0x3d474f89fa8d77 0xc1c11484c5096e 0x12de190895f024a 0x3bbc74fc34b1bf1) (w 0x3c460928f0d8586 0x2282789cd8d1ddd 0x193445749319262 0x3c5e4c38f158ca6)) (q (w 0x211278cc43112b5 0x239c2df4f1b8c96 0x3c7e329875c9e3b 0x31e22aacde30aa9) (w 0x2ee24bfc20512fe 0xa1c14987d1059e 0x14dc2df42cf8ce6 0x20f4329885c9e43))) (q (q (w 0x3c964ff8e869e47 0x18c2793ce730f59 0x17d22a0c5450a82 0x1fec77045458446) (w 0x393c4e281e69e53 0x20b2795c2c31b4a 0x3ba2796c891021e 0xa8c77a4f2f869a)) (q (w 0x1fea798c5b51ce6 0x132c61e4f338b7a 0xf6475e4c3d937e 0x8bc30a80cd018a) (w 0x221a75ec6470c8a 0x79c7274f35840a 0x3ce61618da51e6f 0x3cee7738abd0fe1)))))) (q (q (q (q (q (w 0x38b279ec2410679 0x1ac0cb4e2d82da 0xb0c1608f3a9e7f 0x2400581729e77) (w 0x53c23989f29e83 0x193c3824f4382ae 0x36346ea4f458fe2 0x1fec7874dd58022)) (q (w 0xcf412e81909e1f 0xd2479e4f478692 0x2ec65d8833a9e7b 0x3d0a7a4c2df0ff5) (w 0x4843ed83070042 0x212c32988a49e97 0x1fc432987e09e9b 0x3d4603681929e9f))) (q (q (w 0x191a79fc3511e7d 0x2bcc0ac4f538b0a 0x4c0c9803d00da 0x1140ac4f5581da) (w 0x3d6601f80ce9eaf 0x53a7adc0f50325 0x141462e4f5d81e6 0xd3c0ca4c5d86a2)) (q (w 0x847ae4f5f81e6 0x48453e8307001a 0x3c0e0f28f029ec3 0x3127b1c227060d) (w 0x241cb4f6580ca 0x37121cbc3c30936 0x360a6e2cf13063a 0x2dea6c1c6731cb2)))) (q (q (q (w 0x16d47424b7b863a 0x36b27b3cd531cb3 0x16d47784f698b6a 0xb0c7774f699ed2) (w 0x8462f849a9ed7 0xc1c0ab86e30452 0xc844af8d7b0c8a 0x16f41a88ce28937)) (q (w 0x494262849a8dc7 0xc6415c8d7a8937 0x2df41528f3092bf 0x19bc30d8b75087a) (w 0x277a62fc5b50cd6 0x161c20049df8ce6 0x19cc40d4f31854a 0x183c33588bc9037))) (q (q (w 0x344c319865f0b5a 0xd0c31788b511de 0x5b40b587f48c5f 0xadc18c8b129edb) (w 0x16f46f542b783ea 0x3a1c6718323064a 0x38046f54f6f9166 0x206c739866b054a)) (q (w 0x22da7b8c4310b6a 0xa1c61782931ce6 0x32bc0158156985f 0x14ec1c7872f0ad6) (w 0x1ae450287350c5e 0x250417a80330d7a 0x22ec45986730562 0x10ac6d94caf916e))))) (q (q (q (q (w 0x166c2d0866f16ea 0x5ac7b68e4f012a 0x10ae459833b0672 0x267e17a899f06b1) (w 0x20bc4dd810f195e 0x3dc421582c30562 0x22e46178abd1ede 0x192c32788bd1312)) (q (w 0x10ae19688931142 0x147250fca1f05f1 0x6dc0f487a50856 0x10ae0e28067033a) (w 0x371a313ce010c4d 0x24c2617c6730a76 0x9b2215c1c50856 0x32be03582430b72))) (q (q (w 0x3b4458f8d831bd5 0x35ea6c1c8b31cc2 0xc8425b86451b6a 0xf0c2d344b7898a) (w 0x19cc62e82430b7a 0x166c19c4db38a2e 0x380438b82bd0cd6 0x23d438f862e9b6b)) (q (w 0x9d44cc86a90d4e 0x158a317c54f040a 0x38063398233044a 0x30c27b8cf6d1761) (w 0x30c6339853b0422 0x22dc2da82a51d09 0x3dc461888b50c5e 0x26ec6d98db51bd6)))) (q (q (q (w 0x262455e8f6f1176 0x19cc0db81e90f4a 0x220c04388b3033a 0x22f442380670a2e) (w 0x228432788b90c96 0x18be0e2882f0856 0x8cc16388eb02b1 0x2c7c3058a4f007a)) (q (w 0xdcc68284570c32 0x277c7398b7d11fe 0x22dc3af85b5183e 0x19cc14382930522) (w 0x3c443174db59166 0x193c45e88b91b6a 0x22cc03388470c96 0x194c0e2842b1142))) (q (q (w 0x19ba215c1c51142 0x146c3e3462f8ae2 0x69a742c8811b6b 0x3c460b48abd18b6) (w 0x3c447b7c1d10f45 0xf40a74f7180ea 0x1614192870a9ee7 0x3c440488bb09eeb)) (q (w 0x3dde3ae8f6f02d2 0x147442288d703b2 0xf0a7bcc42b1b6a 0x46c5754f7b82e2) (w 0x69c08d898c9efb 0x3dfe6768169157a 0x3dfc7c0c1d10f65 0x1d432587d710aa)))))))) (q (q (q (q (q (q (q (w 0x2ec27c1cf790856 0x3e160b481a70236 0x19cc29d8c4d15d5 0x3e263258f789f0f) (w 0x3e1c655897f1199 0x2ec419d833d0122 0x235c7c081691efe 0x227c41d851b111e)) (q (w 0x10ac0338f890fae 0x19cc71b4cab9f06 0x3de465589849eff 0x2bcc67e8640930b) (w 0x330c77b85c71c2e 0x33b43f6861319c6 0x2ffe3398bfe9957 0x33f62158f710f8d))) (q (q (w 0x16f42cd8ef70671 0x3b4270bcce31882 0x2d327b8cd291cbe 0x273c5a6cddb064a) (w 0xb2c19c833b0486 0x2b2788cced1e22 0x2c06d83251ee6 0x1c64165824d1bb6)) (q (w 0x68c0d2833b067a 0x1fb470b8f711e22 0x3dce2cd866a9e23 0x18d42b6860f0ac6) (w 0x81447a88a70c6e 0x9cc35d86a90402 0xcec19e82b1046e 0xc440e887a302d2)))) (q (q (q (w 0x224478888ad094e 0x36d44168cfd0f8e 0x33f621580670ce6 0x307a6dace171db5) (w 0x15b42b787d11a2e 0xac415e8c470c22 0x1f3c2fe83110caa 0x297c33546118192)) (q (w 0x1aa42cd88f514bf 0x8dc0b582711c9e 0x81430883390676 0x1f1425380c90f9e) (w 0x7a43c78edb0622 0x311e6da87d503a2 0x7446dac1d90e91 0x3a9c0b48cab1e23))) (q (q (w 0x146c6768cc31dee 0x3bda655cce30c26 0x32ac0d1833b1d4e 0x132c2844cab99c6) (w 0x34a47688b4707b6 0x3bde19e8b4b02d2 0x5a47b88b4d03c5 0xb2a5a6c243049a)) (q (w 0x1fb45a6833b1ee2 0x2dd41dd4b4d99da 0x1eba7bcc4d315e6 0x3de67bc8f8383a2) (w 0xc947bc80db02a5 0x193c7b88ddb0596 0x2d340d181a50676 0x32ac77b87ed0486))))) (q (q (q (q (w 0x10ac0338cfd188e 0xe42378150969b 0xf6c4f8800d0a12 0x1804335866d0b7a) (w 0x5a40b88bff03ce 0xcf460882bd0342 0x3de628d87ed0672 0xe42848ba902a1)) (q (w 0x166c0f38ddb0cde 0x393c30d861901b2 0x1fb40d083371986 0x3667bc8243049a) (w 0x36419d8f7d034d 0x2d347bc8ced1f0a 0x10ac0338cfd188e 0x3e1c79a86ba9987))) (q (q (w 0xac403a8237111a 0x1d9c5e088ca9e6b 0x22743a080911f0e 0x166c6b04f7d849a) (w 0x225a7c4c66b0cda 0x180431a8f7f094e 0x8041028f890c1e 0x3cd47be83110d76)) (q (w 0x1ab415888f512fa 0x9cc19d8c010d52 0x8dc66180750346 0x33f4623851b1ef2) (w 0x1aee5a6842b00ce 0xf6c237803b06e5 0x19b40a9814f03ce 0x2a8c65c8bff0cd6)))) (q (q (q (w 0x2d2c0d0817105ba 0x1fb419c833d1822 0x193c7c1403b8a36 0x46c0f84cc382d2) (w 0x330c19d81a70596 0x330e01d824d19da 0x33b66d682df0cd5 0x193c4458ae7119d)) (q (w 0x16d413986a70e3e 0x68c19d8ced0b5a 0xec11b8cc300ea 0x311c28d8b4d0d76) (w 0xee67e842b00ce 0x1eec67e8cab17bd 0x36235dc42b0076 0x2f0206cc16902de))) (q (q (w 0x1d4441986ad12fa 0x1d40488c4d04e6 0x30040d386011362 0x9342d880d90676) (w 0x19cc7bc82371f12 0x2f7c28d88291056 0x33f401d87bb0d76 0x3b7a01dc42b00ce)) (q (w 0x16f42dd8af31da2 0x1aee3098ce31882 0x16b42da8ae7109d 0x2f7e3278850969b) (w 0x311e422884b0d76 0x1c7c39a8b4d14bd 0x330e1bd8ad094bf 0x2ffc5ec8537109a)))))) (q (q (q (q (q (w 0x16ec127884f0786 0x210433985bd0b6a 0x314115832899db 0x186c4f88185029e) (w 0xcc676866b0cde 0x68c0b281670fc2 0x33f6429851b0342 0x104c4ba8715032d)) (q (w 0x33b4427872700ca 0x129c42085b5169a 0x21347908ada99db 0x33b433785710a0a) (w 0x297c473867319fa 0x21044298311094e 0x1d4c5ef88230a36 0x311c0e881d90f32))) (q (q (w 0xec70a87bd108a 0xee2158067130a 0x2ffa4c2cf2b11ad 0x26125efcf4b03ce) (w 0x3bba4c2c3211402 0x37e41618e7b0a8e 0x261461d811d11ae 0x48408b86f4930b)) (q (w 0x37e4161824d1dde 0x1fb468e8c479b46 0xcdc5ef4ced930a 0x280428d816902e2) (w 0x3d125efc11d060a 0xcf438c824d1bfa 0xc846558a0117be 0x32ae2158ced130a)))) (q (q (q (w 0x3d1267ecdf91ed5 0x29f41608bdf1796 0x318c7898eef063a 0x33b408e8cab19fa) (w 0x261621589850fda 0x21445e5cf251879 0x30f62698b5c97bf 0x2114190864f17bd)) (q (w 0x2db44f8814e97bf 0x59c3f08f610042 0x32ae08e83071096 0x32ac676c1d10f31) (w 0x1c7c5a685a69957 0x1f84353805900b6 0x69c03a8daf04ea 0x2cf415c82011956))) (q (q (w 0x4743398305060e 0x24da3f0c51b1082 0x213429b860106f6 0x19bc62e857115b6) (w 0x7442de87990cd6 0xc6452f8c1d11ce 0x21443f0830b063a 0x2f7c42984a70c9e)) (q (w 0x2104422811d0ce6 0x38543de89870a36 0x10ac033803b130a 0x1f8628c8c3a8077) (w 0x1f1c3e686bb1db5 0x103c73549378a32 0x261650c8944881f 0x1ae635386b904e2))))) (q (q (q (q (w 0x44c11c86a30d21 0x251417b80d105a6 0x1bd435480171302 0xcec11b816b04e2) (w 0x1e3c3088abd0672 0x1b141ac81d103d2 0x3243e782050d72 0x1f54188864f0fa6)) (q (w 0x4fc3dd87e1126e 0x14643e387bd08fa 0x54c7848d7a81a3 0x131419084b70c8a) (w 0x311c76d4113824a 0x1ef43e687c701a2 0x10ac033803b0a32 0xc8c57988168077))) (q (q (w 0x160c64b85b706e6 0x1004761881b0bee 0x3463e686730862 0x19120f4c3251ea5) (w 0x109211cc3230c2e 0x1472200c6730b6e 0x34a068c42b01a2 0x18d2212c9dd134e)) (q (w 0x1bdc39a85250cb2 0x10f41b98461084a 0x300c2b685f90812 0x1f3c25bc37b040a) (w 0x192c3248dcd1d0a 0x3443ea8311094e 0x1f043da86730fae 0x10043dd87c50f9a)))) (q (q (q (w 0xa4c3e882910e96 0x346143842b00ce 0x39cc2da843d1a09 0x1f343e8874b01a2) (w 0xec1488293050e 0x334a068c42b00ce 0x129c31b4611840a 0x13841f246918622)) (q (w 0x2b642fc84810812 0x1af435f856d12f2 0x8141bd89451806 0x169a351c3110ce6) (w 0x90c2dc833d1ef6 0x117a35cc51b0ce6 0x2e9419d80e705da 0xce2176c323057a))) (q (q (w 0x2bcc0f48ddb0ff6 0x354c3ae84010d72 0x3dd440148178ce6 0x10043398d530d72) (w 0x234c40b864b0ed2 0xa4c14388d705da 0xa4c46942ed8522 0x16e415e87fa8d73)) (q (w 0x14ec2bd8adb15c6 0x15e41b986731642 0x15e620086731aa6 0x17d42cd816f1c9d) (w 0xac42b683390676 0x355410286a31806 0xc442538579119a 0x20ec3b4888f11b2))))))) (q (q (q (q (q (q (w 0x235c7bb864b113e 0xa1c33982ed0d72 0x146c033803b0522 0x385c77c42ed81a2) (w 0x16146948dda902f 0x90c40b8c1f0b6a 0x205e3f68e171dee 0x1c7408d8091034d)) (q (w 0x3de406c8c01049a 0x298c454864f119e 0x3661438293102e 0x39cc2da83a91a09) (w 0x1fb406c8817983e 0xec143806705da 0x205c42a40d181a2 0x212c42788450c96))) (q (q (w 0xec149828701a2 0x311c75540d180ce 0x3663de87cd0fae 0x354c08e8cfd11ad) (w 0x1ae44c38673050e 0x10ac033803b01b2 0x311c7b440d981a2 0x1ef43e687d1059e)) (q (w 0x33f477242ed8526 0xa4c45f884f1152 0x3641768f67023a 0x10ac033867301a2) (w 0x1f82068c03b050e 0x1f443e68287102e 0xec06885190526 0x30ea01dc42b00ce)))) (q (q (q (w 0x3465840d18856 0x229c4dc8bb30a76 0x239c1ac86110616 0x179c394871f0d9a) (w 0x366452851b0ce6 0x376c176cd8b17fd 0x191c32083251a1a 0x229428d80d90ada)) (q (w 0x247c126806281b3 0x1d40d38e0d18b6 0x132c579804d00da 0x7643ae80d90942) (w 0x1e8c0b48349068a 0x20b4452841303a2 0x19c1a1864b1d0a 0x55a026c8d711a6))) (q (q (w 0xf41928ebd034a 0x23847aa81ec80c7 0x314067808b0122 0x2bcc036803d064a) (w 0x514470819281b3 0x25fc03a81a7018e 0x3641178b21119a 0x18c2698af300da)) (q (w 0xd241a28803007a 0x223c463867302d2 0x1da47c080638a36 0x20ec447841303b2) (w 0x19c46988d7009a 0x19c35c8e190a36 0x5161a48f6e809b 0x146c6ed801105d9))))) (q (q (q (q (w 0xa940ec875c85db 0xbb419285850e16 0x3dba385c8a50ce6 0x192c0a2870b068a) (w 0x1ca61a48f808e17 0x3b0240dc1d90ed1 0xd1403188030812 0x206c7c0889f0ce6)) (q (w 0x235c385883b0e52 0x3640f4406380ce 0x354c0b483451006 0x22c0a340d98ce6) (w 0xf0c322817115c2 0x99c69a8a0b0c2a 0x354c2008af30a36 0xba432241478ce6))) (q (q (w 0x51c176870b8646 0x1d742008af303d2 0x22fe3398d530c96 0x2bcc06c870b06ad) (w 0x22fc3b48401028e 0xa1c1488d5311ae 0x19c339804d00c6 0x18e74c87b0809b)) (q (w 0x36641683111159 0x51e7c0864b1edd 0x281431a865715cd 0xd6436386c911ea) (w 0x224445680d9094e 0x322232bc64b1d0a 0x357c29d8d710662 0x236418884a711ee)))) (q (q (q (w 0xd1432b889f1076 0x234c46b81470692 0x195e1a186730d72 0x7642048ebf0eb9) (w 0x18d417686590a4a 0x1e8c47a8975068a 0x74436386cb0ada 0x364253835911ee)) (q (w 0x224445288ad028a 0x5161a186730c96 0x355429284dd0901 0xa942fc85790812) (w 0xd144d389751006 0x3e0436286cb0ada 0xc44253835911ee 0x22bc39488d91036))) (q (q (w 0x235c0a2889f1076 0x51628d83430ce6 0x100425384b7114d 0x22b406c875d0af2) (w 0x20b444887ef10e6 0x235c32586491d0a 0x19cc1438d530522 0xd040b484ec896f)) (q (w 0x2b8c29b859b0036 0x17e4204843d06e6 0x300c158856d0bea 0x23346aa82050d46) (w 0x129c46b85790802 0x223c46c87690622 0x2004462887f115e 0x354c25b889f1076)))))) (q (q (q (q (q (w 0x195c0a282870522 0x10ac0338673009a 0x261c068851b0076 0x34628d8c66809b) (w 0x3b820a2c1d10f3d 0x7443a487af1da6 0x1bda21ec64f03b2 0x149429b87ab1e3a)) (q (w 0x1ebc2098c411ce2 0x10f425081d10f5a 0x19a225bc64f028a 0x1ebc21e86131cbe) (w 0x193c25b84e709de 0x7443cb443d9e0e 0x13b60e887a0896f 0x3447b784b7087a))) (q (q (w 0x10f61a683470696 0x129c1ac89770a49 0x1eb43d880630826 0x2b9a25bc14503a2) (w 0x23d45028635149a 0x129c1ac86c70d92 0x13bc3d8879f00c6 0x13b425b84e7125a)) (q (w 0xd0c068843d1ede 0xd347b740d1869a 0xc946f28ed8887b 0xd341a382ed0b0a) (w 0x3c1c21e81d10696 0x12de1a6834b1772 0x307c17682a51b69 0x18c25388f70ada)))) (q (q (q (w 0xd1c1a181d10f62 0x3c1c276834b069a 0x19c06884b718ce 0x1eb2068c34d0856) (w 0x378225bc29303a2 0x15e63398585064a 0xa1c6a982cf05da 0x4c39942cf8ce6)) (q (w 0x6a32bc011001a 0x102456d87ab0a6e 0x19cc79385b51cae 0x19663ce87910f4e) (w 0x26cc72b837b0f55 0x196429084dd09be 0x1d2425389df0cae 0x354c14882930f62))) (q (q (w 0x7440a28673050e 0x319c28d834b087a 0xb3c2768347069a 0xd341a580d1096e) (w 0x3462158067068e 0x15b42df894b0bcd 0x39c46f28537109a 0x208c32788511882)) (q (w 0xb3e2098325108a 0x214429d8b4d1ac9 0x15bc502864f109a 0x129c1ac88f70d92) (w 0x307416788530622 0xd0c3398351069e 0x213c67688451046 0xd4467642cf9082))))) (q (q (q (q (w 0xbb41a78cec887b 0x12de21e884b1cc2 0x19a4276c4090e29 0x18d42da895b0c1e) (w 0x1b2c2b688f512ea 0x129c1ac88f70d8e 0x1d4c25b88530622 0x208c1a182cf03b2)) (q (w 0x10f460e42cf8a36 0x212c2bc8af31da2 0x102400d884c887b 0x35947398e570a6e) (w 0x20fc3ef86730b6a 0x213200dc8451092 0x137c72b89b306f6 0x307400d852109ba))) (q (q (w 0x129c6768351069e 0x1d4c4ef843d10a6 0xa1c1498291109e 0x146c4208845059e) (w 0x19c0688e150f7a 0x6e026803b0856 0x10ac28c8d330fc1 0x10ac00d85190f7a)) (q (w 0x192c452401b8076 0xd241a28f131006 0x3a72026c147023a 0x30ec08e804d063a) (w 0x13600d803b0856 0xc7418382271e85 0x4747838ea31dde 0xd1c1a6834b1a66)))) (q (q (q (w 0x6c01d842b009a 0xd441a78c1c809b 0x5fc57081ec81a3 0xf4182814f01b6) (w 0x33b4068831d14fa 0x215408e81d90ea6 0x10ac02687bd1e36 0x2b8200dc01b0076)) (q (w 0x23e4573403b82ce 0x19bc30785ad0c6a 0x10ac692404d8cda 0x3c5400d41478036) (w 0x229435d88aa859f 0xb3c00d86530ca2 0x281436888a6887b 0x6437d837506f6))) (q (q (w 0x22ac43987ef0a4a 0x139c02644b78826 0x22a2026c4a7096e 0x1e8c3ae804d18be) (w 0x3a1433981d103b2 0x22a2026c8ab114a 0x148614382931cb2 0x229445680d9009a)) (q (w 0xb3c21e86530ca2 0x385421580670ce6 0x120221ec01b065a 0x1c7c4d3842508c6) (w 0x104c2b780190bce 0x22aa00cc37b094e 0xc8432986511796 0x19bc1078f32884b))))))))) (q (q (q (q (q (q (q (q (w 0x12dc00c84e7114e 0x129c45288730fde 0x1eda231c8ab0572 0x19bc0ab8571044e) (w 0x118c45485b51676 0x1341858307060a 0x148445588ad1d0a 0x10943298651114a)) (q (w 0xb3c0a3851b023a 0x10ac0338673087a 0x13600d832d1c2a 0x10961aa82670325) (w 0x27fc33185bb1d5d 0x169c61e891c887b 0xc2c11b843d137e 0x1b34346835904e2))) (q (q (w 0x229c10285bf0e26 0x22ac6208e710a6e 0x1944742882d114a 0xd0c03386730ca6) (w 0x2d7450587fa88c7 0x26fc48e822909a6 0xb6c455843d1bca 0xc144ff86530ca2)) (q (w 0x118c08e8321060e 0x96c6b244638ce6 0x3dba25bc6730b4a 0x100448e83730a06) (w 0x1d7445585b516fa 0x194c32888a51152 0xa4414982870ce6 0x19c1968e1508c6)))) (q (q (q (w 0x1824074895688c7 0x1b4c30445218c0e 0x140c1a945798c0e 0x27f452781f503e6) (w 0x2df41b9853b0c32 0x22ac2da8401096e 0x194445288a90eba 0xa1c14982910ca6)) (q (w 0x118c033832d0ce6 0x6c02682cf028e 0x23a42df46598856 0x3a1406c882d06b2) (w 0x18044758a4e81b3 0x47459e830502a6 0x27f413082ec8d47 0x364351831d0632))) (q (q (w 0x12dc29b853b114e 0xd0c33985b51676 0x29f461740d9914a 0xd3c3fd85790d47) (w 0x9a433187a30c12 0x229c29d84b703a2 0x22ac06c88a90032 0x1fbc43988a5115a)) (q (w 0x196432986511d0a 0xb3c0a3851b08c6 0x10ac0338e15009a 0x3a2200cc01b065a) (w 0x19ac3378b7d08ea 0x1464692404d8ce6 0x6600d842b0032 0x24d200dc56d183d))))) (q (q (q (q (w 0x189c33540d98032 0x277c5798d82828f 0xa4c14888b70ebe 0x3c02167c8b3050e) (w 0x16fc21e87131886 0x22d429b8325040a 0x39c401a8b1f0696 0x37dc3098f711c2e)) (q (w 0x146444988b3059e 0xb3e417851b1106 0xb3c231c64b1179 0x36442388131142) (w 0xb3e00c842b0f92 0x55c1bd80fd0559 0x8cc72b803d116a 0x307c026856d163e))) (q (q (w 0x224c4598b3b0b6a 0x22dc3af84630802 0x228414382930522 0x1b5419c404d9106) (w 0xd9c1e68a768c4f 0x19663398adb0b46 0x9c41a182371ef1 0x1ae6366868d06b2)) (q (w 0x22dc32cc5b50cb1 0x16fc308853711de 0x192c45e86b90e26 0x22cc45a8df7040a) (w 0x13444988831142 0x51a026c5190a36 0x15ec4ad41478c5e 0x2b6c1218ddb079a)))) (q (q (q (w 0x19cc2da8a49170a 0x2b72317c53b0e2e 0xdb45d482351c02 0x2b6c5958ddb069a) (w 0x19cc2b889d9028e 0x51e29d87171166 0x3804658811b02ad 0x2e0c6f58229046a)) (q (w 0x19cc0a385bb0b7a 0x1c5c28d85191166 0x198c5d841478a76 0x297456d810715ba) (w 0x844112836706d2 0x23942798b21044e 0x14ec38b81470ac6 0x1464339864f1172))) (q (q (w 0x20bc02688a10a36 0x26ec2318813108e 0x10ac3e488a1059e 0x55a026c01901b2) (w 0xb3e18e81479ec6 0x118c4598f0d1db9 0x33f235cc11d1142 0x132364cc630696)) (q (w 0x1f2406c88470d72 0x86a00cc42b0032 0x3f408d848506ea 0x89c0ab404d8ce6) (w 0x10ae2b184f301b3 0x1d5235cc0191e45 0x24741ea83dd019e 0x2bcc5e08235045e)))))) (q (q (q (q (q (w 0x2aec4be8de5087a 0x16fc6c58711064a 0x184c70b85370696 0x21b44348f711882) (w 0x2094431864b0c9e 0x146c42c851910b6 0x1fc4ae443d90ba 0x103c29283eb0816)) (q (w 0x121426e84e10222 0x102e56c89750902 0x184426f8b710e21 0x814209856f13d2) (w 0x1c444be840a881f 0x219c32c85370b7e 0x32a4325886d081e 0x2184431843d10d6))) (q (q (w 0x217442d88250fc6 0x146c42c8cb510ca 0x202442f86b90a32 0x25943cd440f8032) (w 0x21b47388868887b 0x137e42e864b0c9e 0x3e147bc8f870675 0x13bc3cd8169069a)) (q (w 0x2cac108800c89df 0xdd4273821b0ad6 0x25f44ba840b0a4a 0x19cc215440b8ce6) (w 0x38a42f3442b9c02 0x10ac47246b98c6e 0x15c4334442b8ce6 0x2ac431885ad0c1e)))) (q (q (q (w 0x269c026842b0ada 0x146c28c85250dee 0x102c39e84ef0a76 0x18bc38b88670826) (w 0x193c43688690a76 0x137c4358ca90c96 0x1f8c43088631e46 0x216c412880910be)) (q (w 0x217428d88590a32 0x331a026c40f0032 0x1064433440b8ce6 0x1f4066895d054a) (w 0x14940cf840900ea 0xde41be84dd09c6 0x2b644ba848518fe 0x43c3f188610d16))) (q (q (w 0x393c073833a86fb 0xbe4158840f8c1a 0xf41a6837d0d7e 0x129c0dc89d30f36) (w 0x102c38b886b1936 0x11f4102885f1882 0x20f441287bf021e 0x217432788690ca6)) (q (w 0x10ae0dc879a86fb 0x195470b84df92ca 0x166431344ef907a 0x1d41ff46278b42) (w 0x138c292819f0812 0x121463f837509ba 0x43c3458ad912ea 0x15bc78c88668c5f))))) (q (q (q (q (w 0x18bc38885530ada 0x274c3cd834d0c4e 0x13bc43584a70372 0x20f4434837d0a6e) (w 0x3c1442e86530c9e 0x219410287bf10be 0x1a6c632437d904a 0x13be209897d12ea)) (q (w 0x1c9c2a986b919b5 0x814277873d0e22 0x13be2b784130c9e 0xee42728e550d69) (w 0x1a2c4be8c65076e 0x9dc52185e0876f 0x12c41db86ad0e4e 0x104c2b784ef095e))) (q (q (w 0x3104435865910ce 0x1f8c43088630ce6 0x2094432820510ae 0x2174327886910b2) (w 0x2aec1a58c9a8773 0x13147b886130d76 0xd3439545e190c6 0x67c0dc815b0f36)) (q (w 0x25f434d83e68c4f 0x378c2a943e792ea 0x256c739856d050e 0x154c143801a8c5f) (w 0xf9c356871104ea 0x13bc433862f0812 0x6e10287e310c2 0x1024082810b1581)))) (q (q (q (w 0x219c2da862f0c4e 0x2184345897d076e 0x20f410288570fc6 0x14dc32788690ca6) (w 0x15bc60f8866820b 0x9d42a982870ada 0x12c408286ad0e22 0x1784435801b095e)) (q (w 0x20f443483b90a6e 0x312c42e86530c9e 0xdf442d851710b2 0x219410287bf10be) (w 0x25f463c401b904a 0x13400d8c6e820b 0xbe200dc0191012 0x2bac1e8410b8562))) (q (q (w 0xe1424783730c1a 0x1c5c64d8c310436 0x147441e8b890816 0x14ec43186730ca6) (w 0xdf677f886910ba 0x31ba1dbc36716cd 0x6c00c804d06fa 0xee63398b2886fb)) (q (w 0xee45d8816b0fc9 0x6e43cd8965157a 0x14ec20587171936 0x194c434886d107a) (w 0xdf442e864f0c96 0x6402687bf10be 0x6477f401b8036 0x24e2026c01910d2))))))) (q (q (q (q (q (q (w 0x47442e83050586 0x44a1bec3211e0a 0x216c262849b137e 0x6c00c832106fa) (w 0xb0c3648eee8227 0x192c329886d107a 0x218c08e837d90ba 0x134089847d0a3a)) (q (w 0xdf21dcc0190036 0x44c1dc885b024a 0x6400d8863009a 0x120c6b484848227) (w 0xc7474f8c9a86fb 0x280426f8f2a8773 0x2174329883d0c96 0x20f415b83b907cf))) (q (q (w 0x3b54325865310da 0x145c28d885d0f7e 0x6400d885f0226 0xee616281e4856f) (w 0xf9a23ec16d0fc9 0xf9e28d87bf0a2e 0xc7464d840b1271 0x14ec42e8e8d07ce)) (q (w 0x44c42e804d18da 0x6442f801b056e 0x6e12c8dda8033 0xac0a8404d845e) (w 0xade6df87d08227 0x18221f3c7fb1c9d 0x376a247c2db05d2 0x362c3398bff1a9e)))) (q (q (q (w 0x35c430083408937 0x1f6c08b81e0895f 0x5ca258c3050606 0x19b226fc33b138a) (w 0x75c43344ef9d76 0x194c42845e18f0e 0x6fc3bb46278c9e 0x22aa318c1c50c5f)) (q (w 0x196631388450ca2 0x1a6e0e281d70ed9 0x1dfc35cc6530ee9 0x1dfc32787888d77) (w 0x6431887be8d93 0xf9a365c51f04de 0x1fc21f3c0131b16 0x1b460098011001a))) (q (q (w 0x1b4e0df81b90ed5 0x1b4c3b681cb0f1d 0x1b4645286d08da7 0x1d222d9c31b0b65) (w 0x1b566f6876b03aa 0x2c3a37dc0db01f1 0x193c41e88690586 0x21740e5879b0ca6)) (q (w 0x1e6c32989648e17 0x217432a870b0396 0x147c13780190eee 0x97c5c246cb8d96) (w 0x12a444f470b97b2 0x1ec3ae47158f1a 0xa5413a47299102 0x1ca6454875d0e52))))) (q (q (q (q (w 0x2daa365c6cb18dd 0x11dc07c472b82d2 0x275a3c8c191032e 0x16d46b247a78ff6) (w 0x14ec49447b78b96 0x1f860128a9c8fbf 0x79a400c36d09b5 0x158240dc12b0266)) (q (w 0xe2c24e48498a92 0x214612685aa8717 0x2156008800d1b1d 0x22fe42086531101) (w 0x184c64c48c58826 0x23de38f85e691d3 0xb3658982cd1231 0x158a48cc0ed029d))) (q (q (w 0x195a494c20f045e 0x93478146578f52 0x24de0968b54925b 0x337c4abc131035d) (w 0x55c0a3804492bb 0x25de32987a2828f 0x31406583ab008d 0x261e1358d78808f)) (q (w 0x29924ebc26b1bfd 0x47c5cf49df84de 0x286608e8c3693ff 0x2f62521c3451c49) (w 0xbbc5344a498ba6 0x297e0b68f3c949b 0x342385c5d30e15 0x14544b140d1869a)))) (q (q (q (w 0x298e2e88d9a92c7 0x23ca532c5151ce9 0x175471f48f38baa 0x2ac62ee8eb494d3) (w 0x2c82560c36f1631 0x3844784ae78ba6 0x19e62ea867891e3 0x309258cc5d71ba1)) (q (w 0x7d45164b1f8bb6 0x2c863398d02945b 0x32ba594ca5f1b65 0x14644ae4b4d8546) (w 0x27f66a989fc92bb 0x189a5b5c54d1c5d 0x144c73646279dce 0x17160fd85c496e3))) (q (q (w 0x2a025cfc1fb1a69 0x15041b24a818baa 0x1506569860686cb 0x2de2569c5151add) (w 0x175c6cf4b7986d6 0x2d361a48b4c9773 0x2e7a5e0cd531cd1 0xda46854b9f8546)) (q (w 0x4b409381e29797 0x2f7e68988a897b3 0x273260ec25f1bb5 0x6bc02b83cb1b5e) (w 0x1f3a1e5c1310356 0x3c7c3a94c259b92 0x30c671c87f4985f 0x1bae29986eb09b1)))))) (q (q (q (q (q (w 0x28f2550caa1088a 0x13242744c37825a 0x38c3064c3d8a5e 0x311e75488709887) (w 0x41a62fc2691ae1 0x240a632c54d06e2 0x274247ccd1311f2 0x3572633c2070bae)) (q (w 0x211a64cc2150bb6 0x112421c843094e 0x175c2d240459cb6 0x22f4253889e9953) (w 0x32be11f82809957 0x5e60d58ad502f1 0x334e3c481b30f5d 0x10d467d8a791529))) (q (q (w 0x1b9e3738372952b 0x2f7e4538bdf1159 0x22da66dc9950cdd 0x337e4688899094e) (w 0x370247cc5ad11f1 0x8ec6ed4d038582 0x34360468e329a17 0x3496318869b0f7d)) (q (w 0x1e520eac1d50ea9 0x76466c4d2982de 0x75c3b74cd99946 0x33640d68171195a) (w 0x34a66928d291a4a 0x34ce41e81d70ee9 0x34d616189ab1539 0x1f926a7c1710105)))) (q (q (q (w 0x49c6a78a1903ae 0x3c5c6928d291a6a 0x4ac546412791ae 0x1abc5a74a198582) (w 0x2732357c1171402 0x5b43cd4d29824a 0x1efc3f281b90106 0x1e3c0b680829ad3)) (q (w 0x35a40e881c50dea 0x79c6c08f029ad3 0x1abc08e8d689af3 0x235c33a85d71a6a) (w 0x2d3a093cf17024e 0xd2c6ea46af9356 0x333441049ab867a 0xd2c02b8ee3040e))) (q (q (w 0x91c6d18341068e 0xd3427b4b4f8586 0x72c692879b195a 0x9046ea44f78eee) (w 0x3cec19d42419356 0x6e43cd89ab869a 0x11f2666cd630f7e 0x1efc0dc879b02d6)) (q (w 0x13dc666847d995a 0xd3470e44f7824e 0x75c692876b199b 0x35a627b812703a2) (w 0x49c6b189ab0f1d 0x13dc0e281d11ad2 0x5c40b6878e824f 0x5bc0b487329357))))) (q (q (q (q (w 0x1e3c0b586f49ad3 0x71409389ab1ad2 0x100a093c4f703a2 0x13de04783c10baa) (w 0x24246b18a990e8d 0x3c8c0ec81c503ae 0x7560ea87769b07 0x3c8a6c1c1271b05)) (q (w 0x1e547a74d8f824e 0x360c6c781c51212 0x10ac3df4795824e 0x59c08e876a8857) (w 0x360e4848057035e 0x360c4848a8f1e9d 0x3c8c0e881c503ae 0x1dba093c1270f2a))) (q (q (w 0x78c1a047959a52 0x7c46d44d2983ca 0x1e563ca8f0303da 0x49a694cd291e9d) (w 0x7143c7412794a6 0x1f0a215c42b03a2 0x1f3a6c1c859038a 0x1bd26c7c865038a)) (q (w 0x11f40b58d9b838a 0x366c3f24d9f8856 0x3c8c0e289089b37 0x36ce01f80c69b53) (w 0x1d026dac5d71a19 0x1aba6dfc16f02e2 0x28643ca46af8582 0x28662e886748f2b)))) (q (q (q (w 0x1eda56bcad706e5 0x4326e0cde704b6 0xb7c5fb410d81d2 0x35e60418d7897ef) (w 0x18326e4ccb510b1 0xf0a6e6c0e501ce 0x75c3a343f187e2 0x71464d4dd183b2)) (q (w 0x5c40e88d689bab 0x5b46cf4d6988fa 0x10c427b4d9f8856 0x37b655a85069bc3) (w 0x3c443cd81cf0ea9 0x1f340e288629bef 0x19bc30788f89bfb 0x36046d248f98cda))) (q (q (w 0x37fe0de877a9b03 0xa0c142822b1a15 0x3806017849c9a17 0x385e1b385bb1451) (w 0x38662ee80a9184d 0x3896162845d0c19 0xcaa714c46d02a1 0x7947818309023a)) (q (w 0x38be0f881ed03c2 0x38ce2a4854b0be5 0x271a397c8490e5d 0x21264a182c302e2) (w 0x1d3a4a1ca4d1ced 0x1d3e55a8b0b150e 0x2d524e3c1cd0e8d 0x74c3a44a4d825e)))))))) (q (q (q (q (q (q (q (w 0x4a451b4b0b8392 0x271e4e3876a946f 0x125a5aac11b1479 0x98c0394497870e) (w 0x39560e980149c7f 0x1d4c4208e4b109d 0x5bc0b8871c8ea7 0x264653c89909c97)) (q (w 0x333a565c2471595 0x1a241ac4e598236 0x396e0b88a708d13 0x266272fc24d03c5) (w 0xb8c07d4e618686 0x271a07dc15102ae 0x7243cc49c79616 0x28cc41247758eea))) (q (q (w 0xa4012849c9cd3 0x7040db87489cd7 0x360e6c188828e93 0x1e02736c1c510b9) (w 0x7643ac4e75837a 0x217273bc88310b2 0x1f1a73dc75d03b2 0x7243d14e859cda)) (q (w 0x1e8a74cc77f1d13 0x1efa74ec7c7036e 0x3aae3cd87770366 0x2172757c1bd0ed5) (w 0x2ad42874c2b9856 0x143e2b8853b07b6 0x141a687c5471a1d 0x27a75ac36706d2)))) (q (q (q (w 0x74c3af4ebd8c2e 0x22826e8cdd10f02 0xf6c6f64ebf9d0a 0x1b426f6c5710a76) (w 0x1ff2760c2a50546 0xf6c37e47fd87aa 0x39fc3fe4ec387aa 0x16145b74ed3879e)) (q (w 0x1b9e4fa86e69db3 0x14444fac43b0a65 0x7f42a38c889db7 0x381414486409dbb) (w 0x39ba144c4fb09fe 0x2bd628c8b0d15ea 0x1fa239cc0e10e71 0x35ea3f4c5190262))) (q (q (w 0x38145454b0d8642 0x159c2ed8af09517 0x6dc75745678c8e 0x258c1cf8b7e95e3) (w 0x1f0c0e0875892c7 0xe1c49e4d7b90b2 0x7dc2a488e49d5f 0x6dc3e445498a8e)) (q (w 0x10ae215885f0f4a 0x54276fc2a10505 0x348a770c0ed0232 0x2e242844d238b6a) (w 0x3b8e2b8853b07b6 0x2d1256bc5cb15ad 0xb243044b4586ce 0x2dd40fe85470a9a))))) (q (q (q (q (w 0x381c06741fd8fd2 0x1fa60ab818b1422 0x255e4ab8e6b024d 0x1f42772ca5300cd) (w 0x207a773c7c30826 0x7343ae481f8266 0x14cc3d18cfb1ddf 0x217445084f90a02)) (q (w 0x3bde78a8653114a 0x3bdc3298f6f10b9 0x5646e881d49df3 0x362c115822d054a) (w 0xefc1a7818d06a2 0x343c1b987311a46 0x147c2da85cb15b6 0x7f20c6c5030a0a))) (q (q (w 0x152c6fe8571146e 0xa4c1ac41fd96ea 0x25243f48150946f 0x47c01f8a5312ae) (w 0x194c6158e7b1d0a 0x3be40c681fd0e4a 0x7f678a832d1dee 0x36a40fe85111269)) (q (w 0x7f619681fd0a32 0xc9c33a85931d05 0x2b923f4c1311882 0x38144ca89498752) (w 0x28ba4abc6130c82 0x2a2c54382e10b96 0xcb44ab8b45187e 0x26fc3928e050c26)))) (q (q (q (w 0x75442f495788d2 0x2dfc3f441d59ba2 0x31043718d8a8fd3 0x24d469283230642) (w 0x2dd41d18c450fd2 0x19c44ab85010a0a 0x2aec70289bf0e4a 0x3c540fe86130c82)) (q (w 0x124439c89608ce3 0xf3c54383968e73 0x338c7418ef51416 0x2d147718a8b0b6a) (w 0x184c55d8e05137e 0x24d21cbc5110ce6 0x1b8c7948ed11a4a 0x144428c8739072e))) (q (q (w 0x26fc7028abb0ce2 0x3c5419681fd0c26 0x1274015821a83fb 0x174c29d8385172e) (w 0xefc3988372872f 0xefe2da85cb1a1e 0x2162338c4bb1329 0x266c3384145828a)) (q (w 0x21747b788a08e63 0x3c5419687310ca6 0x23fc615473183fa 0x141432988a51142) (w 0x7f478a87310a02 0x1cc628c842a83fb 0x2c4239cc4130bc1 0x1d1a3f4cacf0586)))))) (q (q (q (q (q (w 0x7240e6876f1cb6 0x26ac5388b0a92af 0x6744ab876b0e66 0x1db40e4878e92af) (w 0x6bc04889c69337 0x30d42888957025e 0x3aac578899a92af 0x3b0c53c8afc9337)) (q (w 0x26ae2e58d510a22 0x1d1628884690e89 0x28be54e8e011a69 0x31b2543c51119c1) (w 0x2a1e54384bf12ae 0x2bc63d981b710d9 0x3c5c543864b1a22 0x142c678850f0e8a))) (q (q (w 0x47c51381aa8a1f 0x7343e3877f165e 0x217428881b70392 0x7f428788450f46) (w 0xa5447b450b8a16 0x1ca43ae86a7082e 0x2732287c8a91102 0x2c1a394c1311092)) (q (w 0x8143a847458a22 0x8ec3fd48498ec2 0x1cdc3b848f7857a 0xcf447b833a8ee3) (w 0x5ac0f18b5091ef 0x5ac0f149cd82da 0x2a1e6d18ba300ba 0x2b1257ec51912d5)))) (q (q (q (w 0x5a457e4ac5891a 0x2c2e41c899895fb 0x159a5a8c16b03cd 0x17fc146857d070a) (w 0x12f414486e71c0a 0xa2628884fb09fe 0x25040b581e30671 0x1b9e39b87710acf)) (q (w 0x159a3b8c16d16a1 0x297c008456782da 0xb0c5628abe96a3 0x2dfe0b48bc4958b) (w 0x1b6a5e2c5d71afd 0x1f5a622c3db079e 0x21b445e8ce1838a 0x1464700c64b19e3))) (q (q (w 0x141c234846f160a 0x2f1475a8ded188a 0x361c1cb4eab9e2e 0x174c29d85490e9e) (w 0x7043e745498a22 0x2a6e1888a9a8e9f 0xd0c0438e1d0fad 0x1b1c354835904ea)) (q (w 0xa4c10283111536 0x233441d88d91abe 0x192c469888f10da 0x15242888f1700ce) (w 0x15262858eab0e8a 0x2e4440f87711af1 0x3b743f48d87051a 0x13ec2a482c30fbe))))) (q (q (q (q (w 0x3aac78b850b0a22 0x11a42378b048a93 0x39ac5bf8ce08fbf 0x21b434d88bc99c3) (w 0x14646bcc0190c96 0xd142cf8c889dbb 0x2dfa77ac33b0682 0x18142d48aeb1cd6)) (q (w 0x19d426d8b051dea 0x3804575c16915fa 0x1f7c28383db079e 0x37b475a8f170a16) (w 0x15247558edd0a92 0x2dfe03b82728a93 0x3aae1b783710a0d 0x136c106895f1b15))) (q (q (w 0x1e5440d8a2f153a 0x136e75985a7049a 0x3bd42cf81871b45 0x1fa41ed83cf09b6) (w 0x3ad428587df0a0e 0x384226dc2c31bda 0x274a3cac46908ea 0x34d454e80271c1a)) (q (w 0x14647618eb30922 0x3aac75a84db0ce6 0x141c1e783dd07aa 0x37b43ca8b111c22) (w 0x180c1a044918586 0xe7c0568495049a 0x39bc76d81ab004a 0x14440b48bfd15ea)))) (q (q (q (w 0x12f4702828d0512 0x33ec0e08ea08513 0x192c43687d71cde 0x13ec288897b0512) (w 0x142c25e8e05051a 0x136e2a48f17178a 0x180e552808303c5 0x1ff42d382871bf5)) (q (w 0x23b41e783db0b96 0x192c466883b040a 0x17cc2d1856d0a6e 0xf3c1ed83d50b96) (w 0x1fa62838c4500ce 0x233658285ff1515 0x16a41268ce11319 0x131458288cd08ba))) (q (q (w 0x21b445e81d70f1a 0x152428587e90c96 0x141c78b83cf07b6 0x136c75a8ded0fbe) (w 0x362c64e8f468fd3 0x2e943058abb058e 0x11a423b8475156a 0x924622850715d2)) (q (w 0x3c5c2858d791d56 0x152426d87e90a32 0x2ba423a8a8a91db 0x11d67558eb50a0e) (w 0x23b423a8c451db9 0x136c6f685491e2e 0x172c76944758fd2 0x168c6e98d888fd3))))))) (q (q (q (q (q (w 0xf6c2e587fd0fd2 0x16a23fecc45079e 0x23345c881331cbe 0x61c55248cd945e) (w 0x2334562859f1b46 0xf6c75a850b0cea 0x141c3fe8c45079e 0x136c6f684750f2a)) (q (w 0x340c49641878a92 0x169c7598dd31b4a 0xf3c0c386730b46 0x3c5c3ca850707b6) (w 0x61e23a84db0a92 0x11d6452897b0519 0x22a42b789f50a1d 0x2044453820508ea))) (q (q (w 0x361c1468bc5072e 0x20b4452850b0a22 0x2bac7424475830e 0x1f7c28383db079e) (w 0x3ad40fe88450a16 0x136e0c388a11bda 0x228426d85191d09 0x11d60c388ad08ea)) (q (w 0x33ec26dc1c10eb9 0xa243e38e6f114a 0x12f41468bc512f6 0x2294285851109f6) (w 0x217423a81fd108a 0x2bf47424289830e 0x211442e81d70efe 0x7f428582891142)))) (q (q (q (w 0x20c3f84289830e 0xa345c8881f1316 0x211445285111b0e 0x12445868c2a88eb) (w 0x141c62288a10586 0xa243ca850b08ea 0x61e0c381fd108a 0x2a6c39089f50ea5)) (q (w 0x8143a2884f0ade 0x2f140338397109a 0x20f4288882310a6 0x11d64a486408513) (w 0x265428882890c26 0x7f40c3884b0ce2 0x124667688468513 0x142e0fe883d0512))) (q (q (w 0x1c820c6c18d030d 0x15bc14985e71536 0x63442784130a1f 0x21045298067040a) (w 0x1c94426883d10a6 0x7143de418d83fa 0x34ca3a2c83d0a93 0x212c411818d11fe)) (q (w 0x211c28581870a0a 0x15220c6c1fd0512 0x211c41e818d0a32 0xe5a0c6c1fd0512) (w 0x124441e43979a7e 0x26fc1918d328923 0x1b8c5748ab91b16 0x212c248850516ea))))) (q (q (w 0x6346208613108e 0x6360c381fd0512 0x152c6a3839706e5 0x15c45c4851109fa) (w 0xa260c3853b1dc6 0xd2c5ca85871b15 0xefc56d8d0f068e 0x14442da85cb1356)) (q (w 0x142e0c384f909fa 0x2a6c39085730a65 0x19c42b782931bbe 0x22344148889110e) (w 0x1d4e288888510b2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,123160269013145),(13,1026919682966642856),(26,1121530463943147702),(29,716158662482206859),(32,954875282531164297),(34,72846562074686396581355654),(35,53198934853679317580349574),(38,1049464069583937707),(49,9150404801458388541468),(51,1425454),(59,927828394320977935),(65,1094477526070411403),(79,1121530463808970968),(87,132506319167658),(94,1818831),(100,133606166216734),(104,1139514620849135674),(105,3813882065134531181969828853543102339344777250),(106,282270278373146871828672757766),(108,7969822195093903450262),(120,990894734506696851),(123,101250895091998261088796686),(125,65289816381322892860866696),(130,15827770333838539612174),(131,1099011914909532372),(133,1396214294466838550),(134,116010826260627),(137,7969745625102869921927),(147,1035949972367917153),(155,963870386419859607),(156,963870386017198219),(157,9335146994218279608473),(160,1121523865060974759),(162,113260167438414),(163,534850550051491072194787803270),(186,102265185861787),(187,1026944424327389391),(188,72241508914099772565143698),(195,1135040711592960206),(198,8966113033551816900790),(234,15033630864),(237,1342104577746755594),(238,1071969424813433002),(239,23757471843),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(244,1121528812863299737),(245,14905419600110310195234),(246,92918531571846),(247,95117554827398),(248,99515601338502),(254,1094496219915993147),(255,136355885326525),(269,71939609680754869359984774),(270,1094498417932353582),(271,1035927981128999046),(284,1121529912375025817),(286,8892118868581690892434),(288,76472970648196653763477643),(295,837765199746654346),(299,113810125045905),(324,73450766932764505151029404),(326,1026944424931295389),(327,13577348635934796931113),(341,131953275027600),(342,31435871654542306642878486),(345,11437247068317056942099),(346,100957481194278136622710854),(347,8855148803289835233310),(356,837769598330101906),(357,1089971177462849682),(358,599232499111769452597506064552),(359,972878136168620182),(362,139104395927753),(374,8412719699296049758367),(433,6494033123002691993736),(434,62476231120297846563851675032787419202),(443,134702725243055),(446,465523393786755840861655188370248951742470),(452,72846562331426214521733296),(453,8523395679932774998166),(459,73450766937268104442855598),(460,569519823360496332880223518854),(475,74962367014717751138296006),(476,1094475326778589318),(477,139102986543292),(479,5132051341428937266612872309997756),(483,13245271208861257801798),(485,999917327125766303),(488,130857051988138),(499,8966144558197707735208),(504,941364485930737802),(506,1139544862318100653),(511,936862535504150670),(512,1085490119501545617),(517,1139534965505482925),(518,1008889887535603799),(519,8966135550998989988018),(520,4464634531228745654297),(526,1080977169931051089),(527,2028478670243140771177216585777168),(528,8412728726838752960665),(529,1085492868750647503),(530,623988277693617491513252724884),(531,34155991687194967395319822),(532,1121528814205788361),(533,15033680028),(542,851248503589388316),(547,76171182144857987270131866),(550,8523395679932774531207),(551,626472924476854022259514900667),(554,999917329071677587),(561,138553498271835),(570,626472924513711482160342040777),(574,842258351462817856),(582,14564352151),(583,133605830926517),(584,123157785837626),(587,67103352950441143818174599),(589,8228175697365288943754),(591,999917328870269063),(593,8412728729587934691532),(599,5111773884190569833873038038614170),(600,828762948696744074),(601,1117015867252736089),(603,8707881138914925691054),(621,79170877530143),(623,6936818042712249041042),(628,8892357587953002447060),(629,76473745663680668939780273),(630,1585388578895831128),(631,626472924513693461712236642456),(632,1085470326346080422),(633,71939646596776410427867342),(634,900812294585450633),(635,999913480378261643),(645,5030639293410974107439260086419643),(646,1089975025887764626),(647,4928925149332817768761874012561446),(656,9003105606937009922230),(668,968391031765778567),(670,16242229475),(671,130857722667147),(672,337600488073151205944757994323604841808043),(673,139100771557515),(674,8892402629997260775591),(676,837756398619598906),(682,31435871654537908059422734),(686,128106460790951),(691,8965964399367662297222),(696,1094504467327066318),(697,1657439569421598768),(698,109962371203209),(700,9003105606937009897652),(709,1117024664621465768),(710,1080992019110232232),(711,74961998034774438123348116),(712,1117024664621220008),(714,8486502190685374505165),(727,7969822201690302128264),(728,716156463526002742),(729,1139547609419407541),(735,108202661326189092844003375),(738,75264524673627467636146349),(740,1135039063399170220),(752,131951596798049),(759,8892272006913349509262),(769,8965959893568810270854),(776,108202698242195238399959087),(787,8929070894726830407771),(788,1117027414004367540),(789,1135041812513849524),(790,1135043461982617780),(791,83569393795103),(792,10201341983),(811,810742502202245148),(812,1982650),(813,1008925627905581208),(815,7627097172625338603273428251639856),(818,181855382048789458900420213348846143520069503899869329),(824,9335079445721964552407),(827,14351864145614343323654),(828,8486502190685306863755),(829,14499438098204019736582),(830,14315123789751604543522),(831,2312442300355490579888528234397714),(832,122406174417886809864421391),(833,73450729886136926427529384),(834,123617129618052973334986786),(835,1508763056686546982),(836,1661864000654606384),(837,3514655),(838,3547439),(840,113643491624268673533354039),(843,5111756551216299013700069774164103),(844,3547423),(845,86871619936321),(846,963869287847886934),(847,3186987),(848,999901932285010067),(849,601708682786989298892510929049),(850,111611974123661),(851,3383599),(853,3481903),(855,69520134534379144305860742),(856,1121520014622711961),(857,1080992019110232231),(858,14315123807345938333762),(859,119311374639259),(860,102264782675992),(861,12483493912),(864,3547447),(865,80273610948675),(868,16241590296),(869,1004403328727646255),(870,3547457),(871,999917878962176135),(872,98967590600794),(873,86871888822369),(874,85772108693601),(875,55497297287835200326191574136708972610),(877,129755929600175),(878,11437373169657520209951),(880,9187550532427432263849),(881,1139547611231264925),(883,8965964399368870273158),(884,7674768884196946591880),(885,74961702850856957110714520),(886,3449175),(888,8781690634856899731625),(890,711649014735487006),(893,954862089062776981),(894,74962293209726508034818248),(895,9298253519815964197066),(896,1121528814205984976),(897,1035908187906162790),(898,1089951383434608754),(901,133606166577325),(902,2941263),(903,833265998635532440),(906,9298122867041077305433),(907,1139544311555645621),(908,139100771688602),(909,1950157048700657686),(910,1080944184179867760),(913,614090803816416130059610947782),(914,1892574),(916,73450176483814163774324870),(917,842273747780231325),(918,1139544311153205436),(919,74962256325246109492125894),(920,123160269349020),(921,702641815480746012),(923,846779546028187787),(924,1080947479962853455),(928,1116972981198831736),(929,8523350641186648252554),(930,102265185378362),(932,85771571175455),(934,122408203798455938494070850),(935,1035914782559445009),(937,2821381868102278118152148372512993946989346863),(951,684627416971264024),(952,1022419930287661190),(954,837755302798958650),(968,56826155056903920744022156),(969,299616552525258930575983132742),(970,1094496219781619895),(979,626472924476817994559859818664),(987,9335137993064527020204),(988,1080981022584717456),(997,1071953480082833547),(1004,1085492869623152855),(1005,101167352135815),(1006,549700389434255049740580765750),(1007,69521425977623634031263944),(1008,8965959893569615552647),(1010,80273610948672),(1012,132505983885485),(1013,927821796849270862),(1014,16980418748),(1016,80273610948698),(1018,1008886590141939808),(1019,7822338331537795268742),(1020,824256598411174023),(1021,1026919683100868776),(1023,1035943925054292115),(1024,9150593986187239162008),(1025,1135006073687965820),(1026,76473339767749355129921736),(1027,8781668103664690380938),(1034,1139543211977195721),(1035,1139543212178243760),(1036,9335174029561080512725),(1037,1022435325195247754),(1039,8191327264457543311495),(1040,1094477526137757862),(1052,1116992773347090489),(1057,8265105217604838694970),(1060,8486322008206566809616),(1064,1071980969685639307),(1066,1026919682631073959),(1119,13825949774),(1122,927843785403801681),(1129,16913399920),(1130,138555110080632),(1131,2064626),(1133,95665095319569),(1134,95667176218673),(1135,12322934001327489499206),(1136,125359158403281),(1137,8781650092016033931406),(1138,71939646596776408078729384),(1139,3383655),(1140,76473745663680668939780263),(1141,121508719665298),(1143,9150621011627119288416),(1144,103366643605651),(1145,999912930488230030),(1146,3449209),(1147,73450656103665879947215002),(1148,626464157735001993102588837936),(1149,299616552525258935523852427281),(1150,133606233923782),(1151,1026940026482163865),(1152,73146911988722182323912850),(1153,13872496542763753201752),(1154,16644522104),(1155,102265185329182),(1156,12483543070),(1157,36573843362457421347078166),(1158,3088743),(1159,36574286196931022469922886),(1160,131953878499419),(1161,16107651184),(1162,15436562534),(1163,3481959),(1164,6789108968389319221384),(1165,100617260703894),(1166,1139547611231781084),(1167,1026940026280878283),(1168,3023183),(1169,1026937277300465809),(1170,102816082608270),(1171,11142297321521979711530),(1172,8781690634856765464745),(1173,34156139369243293977493518),(1175,1094478076094701715),(1176,15033909344),(1177,1013431976714764369),(1178,15033172027),(1179,999899733261688967),(1180,12482994240),(1181,11437373169657520111641),(1182,68916963040788673358667911),(1183,824246153117778006),(1184,1094477525801844870),(1185,7896026205551489114135),(1186,11437526296992653131814),(1187,1135043461982617785),(1189,3023207),(1190,34156139369264188121284678),(1191,36574286196933771651383344),(1192,36574175493949131160223792),(1193,129754184671371),(1194,132502896615563),(1195,68010010295535138147336257),(1196,139104596893867),(1197,139104396050640),(1198,968374535870103697),(1200,1139547611231568050),(1201,68917073721253115817353369),(1202,851266649557827642),(1203,132506252411087),(1204,999917325447798926),(1205,999917325447807129),(1206,999912928475078810),(1207,963850593868234838),(1208,67103278983292823385874518),(1209,6752269523437428572296),(1210,3514721),(1211,10469466140),(1212,3481935),(1213,1085491220154351817),(1214,3514703),(1215,255041945181199821217651351566),(1216,3449143),(1217,1121529913046130869),(1218,767579650770084912868771586086),(1219,130302598029450),(1220,8264992611671437213754),(1221,707150362641645626),(1222,1134987379708313724),(1223,6862904954082770862138),(1224,9335079445721561817292),(1225,1139536065151492249),(1226,1139536065151606984),(1227,1139534411051253838),(1228,19647258430254539801411598),(1229,10604478616),(1230,1396217593001721878),(1231,19647258430258388293517334),(1232,1544765462205054998),(1233,16980418780),(1234,2810143),(1235,3383639),(1236,3088727),(1238,7896026205551691227270),(1239,1891538234929102862),(1240,819735405792378934),(1241,26599578134329822517215302),(1242,1040432131183337622),(1243,29319845718421472788291606),(1244,9187573042176412975271),(1245,1117015865104793657),(1246,999912929280385163),(1247,1139547611231617208),(1248,133606032556210),(1249,16309330098),(1250,103366643826827),(1251,85772108693569),(1252,999901933560127627),(1253,716152614697943104),(1254,71937986142083755489321094),(1255,842260551895662682),(1256,1071959527463968934),(1257,15033680016),(1258,14899863727),(1259,138554573168781),(1260,133606502359210),(1261,15973753039),(1262,3383631),(1263,131951059410991),(1264,1139547611231748312),(1265,68010268662564698605879360),(1266,1085494517078286505),(1267,2941271),(1268,279805884750272098667825020966),(1269,1040432130981970062),(1270,13208413754460270542886),(1271,76473708765682324488224968),(1272,121508115734677),(1273,116560246309013),(1274,1013431976446206097),(1275,8781492448984833335435),(1276,1013428127551529110),(1277,1035923583082487942),(1278,74962293218737005958398120),(1279,968361341193633816),(1280,842274297670213779),(1281,1085498366644265136),(1282,3481969),(1283,9298001285247925452954),(1284,8929066404872709161106),(1285,130855441244333),(1286,1135039063399211180),(1287,1080987070167130256),(1288,136351858475181),(1289,833263249520951440),(1290,1035927975893524519),(1291,103366643761203),(1292,16175055023),(1293,65289669010057027776749704),(1294,102816753819802),(1295,16624574905800796888285198),(1296,1026944424662892697),(1297,1693488165703065656),(1298,6862832853051513225232),(1299,6899798441129872670736),(1300,9335151509363786260680),(1301,55617229232785142051913864),(1302,6973684503214254375056),(1303,4929195053208780138374133886337174),(1304,71939277558301695017074823),(1305,136349642858551),(1306,1117027414004408500),(1307,11806425149670160793647),(1308,13872496542762075086873),(1309,13208332681418425950255),(1310,113810125013127),(1311,1085497268072161425),(1312,130857051578507),(1313,102816485187731),(1314,596759038729692485308101558416),(1315,130857051480203),(1316,133606166577322),(1317,1508768004556062768),(1318,999917325447733383),(1319,139104597450972),(1320,711635265403674654),(1321,1818799),(1322,139104060407989),(1323,1071960626908471438),(1324,1071952929991499918),(1325,8265078190510791786527),(1326,8264857502583775559738),(1327,102815948316811),(1328,1085491220020134095),(1329,1085463728873529489),(1330,1085491220019667089),(1331,3023191),(1332,132505044361386),(1333,8892402627248079364297),(1334,8191106557286322126983),(1335,69521425950599287017750662),(1336,1013397337668722827),(1337,3449191),(1338,1026942225639637192),(1339,614091106047893552814687387848),(1340,1026944424662982860),(1341,851282596235452572),(1342,100616656593031),(1343,1121521666642092236),(1344,616567590700032066022272319662),(1345,136351858401432),(1346,133056746307754),(1347,8965964399369407144070),(1348,9298280542513307254996),(1349,9187577558973267247304),(1350,8486326530506415587462),(1351,69521425806464304578453638),(1352,132506319446221),(1353,1121520017039089872),(1354,68917073752784361059696785),(1355,1085492869623087313),(1356,999886538786611339),(1357,1042418959786412277015595376678),(1358,1094477526070509718),(1359,941344690761965702),(1360,5030631860934739919246071394664592),(1361,134702725243050),(1362,1094477526070542490),(1363,123709958095049),(1364,139104060383445),(1365,8486466091509342396455),(1366,932325396946477086),(1367,1040450275608510671),(1368,932341341542989959),(1369,1085492868750647441),(1370,133605831188693),(1371,1013412731167121555),(1372,1121530462063894697),(1373,136905573990569),(1374,103366643654795),(1375,1094498968359362743),(1376,1085495068646342861),(1377,134156727935186),(1379,9187564047074940551344),(1380,8597119583838369095820),(1381,569514986882342018429739950214),(1382,76472675504789025985822864),(1383,1099011914909311159),(1384,13208413754460270772294),(1385,1013406134097330321),(1386,131402311057547),(1387,626472622171585122908642083016),(1388,3514711),(1389,1071986468854546636),(1390,65289816507438526236926088),(1391,7896134317234737184967),(1392,716157013214765195),(1393,133605831123122),(1394,9335174022963675250896),(1395,8966162581944348033224),(1396,1121521666105204940),(1398,1139544312226742453),(1399,1121523315976560841),(1400,138548935098399),(1401,1121521666105114777),(1403,100949475365906288218857546),(1404,6789090952341408063623),(1405,95664021553177),(1406,968376734893449369),(1407,1950089428668301334),(1408,16175128798),(1409,1950088878576943126),(1411,1974494),(1412,1139544312227045589),(1413,5030488237821493635886841556418574),(1415,846779546229530781),(1416,623996742240588306150480822446),(1417,8486331036855090659496),(1418,824256049930616982),(1419,1121529911972389045),(1420,8375664084311025746090),(1421,1139541562374045869),(1422,100949475338882491699814470),(1423,1040432681274704047),(1424,8228076619823022727334),(1425,71939646596776410226475208),(1426,8117337594290481823883),(1427,8781690634858376061063),(1428,9335056922223987499165),(1429,139102986395821),(1430,9187573055923462873301),(1431,118208171548814),(1432,911191878703055561616668893287),(1433,1022417731398590602),(1434,7933036814230610911367),(1435,1017935575536754827),(1436,1013431975707648145),(1437,9335169526510806311126),(1438,1094475876803010707),(1439,8597223194669492920498),(1440,1139544860908806325),(1441,5030631864864154737936527861096646),(1442,123160135016604),(1443,1139547609687875765),(1444,1139544860908806301),(1445,8929070911221921120426),(1446,1085470326144606353),(1447,5132051337498636936644635561001099),(1448,8412557569709195894923),(1449,9335137999664281403596),(1450,113810125037703),(1451,122056462155799),(1452,1843407),(1453,139104395952309),(1454,1026942225639629000),(1455,549711876369390733312516104332),(1456,1052317043181588912955169054823),(1457,66498742345067553988214924),(1458,1071986468854669517),(1459,74962367014717751138255046),(1460,1121529912375042229),(1461,9335156016812308357286),(1462,139102986281117),(1463,1121523865061089449),(1464,9187505493132288057501),(1465,972895731106177177),(1466,1139536064882999453),(1467,1139547611097399465),(1468,1085491220154228889),(1469,7969817691493336531089),(1470,1085498367919333552),(1471,91281500151110780208930858),(1472,76171477315283916290687186),(1473,73450766964290802591318220),(1474,133606502359242),(1475,819754099772031030),(1476,1139544311555875029),(1477,1139544311555596466),(1478,797232803033186448),(1479,594283158540468290710104785064),(1480,8966117537701804040339),(1481,1121520016703463627),(1482,9335137996365880893652),(1483,1071983720075436198),(1484,1135043461982617789),(1485,1121529913046376658),(1486,1139543212178481356),(1487,9187564047073665196177),(1488,139104597278893),(1489,1094478076094898330),(1490,1121529911972421813),(1491,75264635367617004037603497),(1492,1117015867454570701),(1493,900812295659192457),(1494,851282596369686674),(1495,1094477525197996179),(1496,8965964399367662289030),(1497,1121523315305160857),(1498,1067478470241165512),(1499,132506990543024),(1500,842269348726972551),(1501,999899733261754510),(1502,1117024664621359281),(1503,1040428282691272873),(1504,8892402621749917253808),(1505,116009685147786),(1506,15101255855),(1507,16912924726),(1508,12483739702),(1509,1008923428546789520),(1510,6715331001493094449206),(1511,1013428126947156118),(1512,138550679658550),(1513,102816284008602),(1514,94018647244934),(1515,770207355635908746),(1516,824252750724522122),(1517,100066027552785),(1518,102816283836555),(1519,111230326070596805665177648),(1520,851283146058317978),(1521,102816485294234),(1522,1013431976714690705),(1523,842272647530389658),(1524,100062068129817),(1525,133605831155925),(1526,8781442908838773792903),(1527,103366643802266),(1528,133606166700245),(1529,8892402596458196713614),(1530,119311374639250),(1531,139102986346675),(1532,100062068129809),(1533,8781695141208057569449),(1534,1013412731167154318),(1535,1017936125158047882),(1536,1094478076094660755),(1537,36573843430029008950460454),(1538,9335043396029929128083),(1539,36574175471422335722389542),(1540,990895282651816076),(1541,1049465169229701263),(1542,1121529913046163637),(1543,999886538719502471),(1544,103366643761299),(1545,8892402629995650326701),(1546,66498447057536491931697290),(1547,9335169526511208620205),(1548,1103514961828012178),(1549,4827785482278861670450123736801302),(1550,1067478468093370536),(1551,139104396050608),(1552,98416425255046),(1553,8966135548799832473746),(1554,8486430102296889712670),(1555,8781438389294415822982),(1556,968361341193633882),(1557,10201342042),(1558,1116954837042126938),(1559,12483428368),(1560,554664238849610735929219137632),(1561,76171182144855239497711786),(1562,118210050646163),(1563,113811735699591),(1564,1040455773166624934),(1565,16912728094),(1566,8892357587953002447001),(1567,9335151502765642449052),(1568,1139547611231699126),(1569,1094498966211584147),(1570,121509793718447),(1571,188030850195478),(1572,127004197142558),(1573,927828388952268815),(1574,1071983720074961031),(1575,8523395679932774949014),(1576,968374537145409671),(1577,8486511180284925698087),(1578,9003020029747459407968),(1579,9187564047074940698790),(1580,810742502202212376),(1581,716156463526002778),(1582,139101979648157),(1583,76171182144864037201485994),(1584,9335174031210079281335),(1585,1139547061408456877),(1586,133606032556246),(1587,842273747444818089),(1588,711647911263723535),(1589,999901932285042838),(1590,16912179264),(1591,2064448),(1592,16913268832),(1593,1089970077414260850),(1594,16913121358),(1595,79171347283999),(1596,12322888959833724805134),(1597,13577312602188029493265),(1598,8486434611399444652182),(1599,12617969311018801094687),(1600,1024064),(1601,138553900974171),(1602,16913317990),(1603,138552290271310),(1604,9298276039463032750258),(1605,999895335215243399),(1606,55012618834602977764950150),(1607,71939498793112749145948328),(1608,846779545692659851),(1609,8781496958631842013354),(1610,8781496958631842013357),(1611,810742502202261534),(1612,74962256293718160435437736),(1613,98967590600768),(1615,824256600088977543),(1616,9298276039463032791218),(1617,788217355763310656),(1618,1085464278964977830),(1619,8191196629278802469006),(1620,129757540114602),(1621,9298167937122211668057),(1622,842260551895662656),(1623,1071953480082890894),(1624,71939609680763667063554182),(1625,1094505566838505638),(1626,1035945567341568064),(1627,1094505566905884838),(1628,102816753819818),(1629,1071958427885191337),(1630,1860043827621675046),(1631,599229476871020902566990135449),(1632,121510397894802),(1633,108203325476538538166771791),(1634,7969898747490334834823),(1635,1139541562776576173),(1636,139103388950701),(1637,8781492448434943377550),(1638,1139532764066078877),(1639,123705729663118),(1640,72846562326920966499369136),(1641,1089956881932107807),(1642,999917325447831699),(1643,601708380518645410685210747014),(1644,788217355763310689),(1645,9335115476168519254204),(1646,1017926778034184330),(1647,9150666047630171045977),(1649,1139547611231781052),(1650,7600878270131204579382),(1651,53199082445646305766228104),(1652,2028466291749516073564784185065478),(1653,1139513522210095274),(1655,1071980969685639343),(1656,138553498779772),(1657,1013432525933666450),(1658,8781690634856295686279),(1659,6457072074813548388382),(1660,788223404620783751),(1661,1026944424327389329),(1662,73450656103665880483963030),(1663,1071953480082710663),(1664,1004399485672153223),(1666,9335115476167445512380),(1667,132506319184045),(1668,114912791191690),(1669,589328374371474593181169139854),(1670,1071953480082661515),(1671,130857253322956),(1672,1013431425616298014),(1673,13577348635934797389872),(1674,111225640025577860217970735),(1675,8892141388778314014750),(1676,134705611301043),(1677,7969898747490334834833),(1678,16241639454),(1679,1121528814205984944),(1680,1071984816164249742),(1681,139104395796656),(1682,10604445793),(1683,74962293209714411527602344),(1684,84672194363526),(1685,1139547611097161909),(1686,596757225045819669482001039536),(1687,139104597450940),(1688,132506990739632),(1689,102264782725178),(1690,73450729886136376067539078),(1691,1139544860908757149),(1692,9187505488733570433170),(1693,131957033476281),(1694,8781492448984833450123),(1695,133606166700233),(1696,846779546430816403),(1697,1121529913381609641),(1698,6936818041062713122950),(1699,15503966383),(1700,5030631864864080928426838770172072),(1701,614090803558139179633424572587),(1702,7896161342680993431751),(1703,1094477526070452363),(1704,15973785806),(1705,132507124932784),(1706,9298194954321929101383),(1707,999899733261787283),(1708,1094475325906346131),(1709,85768417050649),(1710,74962256325246109491724454),(1711,9298276032309361516649),(1712,1099011914909589718),(1713,999899733261762713),(1714,8781713152855103619244),(1715,9003105614086855344295),(1716,842260551895662689),(1717,1121523863249158325),(1718,8265069165717538734161),(1719,999895335215218833),(1720,9298240007917234651306),(1721,4827778040735130712100415426609286),(1722,1116991675178483832),(1723,1071960077957988527),(1725,113260302041166),(1726,8892402627797902033067),(1727,15973753047),(1728,76171477315281164759916679),(1729,123159128031310),(1730,1139541010403442861),(1733,124806650757288),(1734,8412557571359201657000),(1735,126454441230433),(1736,8412526040113757872262),(1737,7490224873471770607772),(1738,9187451429043555442858),(1739,103366643810479),(1740,1089995916138832007),(1741,711649014735487073),(1742,1085463728873414798),(1743,842260002139848801),(1744,564557181948514961897437888657),(1745,1094478076094898346),(1746,1094477526137757831),(1747,68915671629080378624761991),(1748,12483543137),(1749,1094498966681591986),(1750,9335169527061367193780),(1751,101167351849095),(1752,136903225057464),(1753,7674750842310646415500),(1754,96768768483467),(1755,828762948696760467),(1756,124258371362986),(1757,1017916331868340363),(1758,9298240007917234692266),(1759,9150427321111833264248),(1760,9335137993064728445102),(1761,1040432681274720431),(1762,69823878640316193571020950),(1763,589329282504815960585776996486),(1764,1035945575864393792),(1765,15973671119),(1766,133605830647955),(1767,4464580488031405129753),(1768,123155504037953),(1769,1121521114201645228),(1770,810742502201761823),(1771,824254950418882710),(1772,846779546028318867),(1773,1026919682631098536),(1774,927840490828922958),(1775,8486430115490425069607),(1776,1085489569879695499),(1777,1616818657659502606),(1778,1139547611231748280),(1779,139104396001450),(1780,963870386016215063),(1781,1008905284121591904),(1783,66498447197157976588845200),(1784,12322780866295170981919),(1785,100949106358957323512569887),(1786,11437373169657520111647),(1787,10470162529),(1788,1094478076094898349),(1790,15369224289),(1791,927825091357057055),(1792,138553498779739),(1793,134702725259445),(1794,16711983320),(1795,1080965627274182828),(1796,8302030247994227081244),(1797,837769598330101899),(1798,72543223806133316550246540),(1799,1035914785915191361),(1800,1099011913835569335),(1801,1116988926331912283),(1802,14362820694),(1803,1139544861445988557),(1804,7637740263871517638790),(1805,8412728729588269785233),(1806,999902483919921309),(1807,7896017208799139078230),(1808,1040432681274515591),(1809,8301877102517555536017),(1810,1094498968694874259),(1811,614090803816416128956676489358),(1812,7969952822571901829256),(1813,932347937874485393),(1814,7896048723000072126550),(1815,9150409306712719835270),(1816,999895335215251601),(1817,132507124932816),(1818,8781582520977380950155),(1819,71939609680763667063554191),(1820,999886538987937931),(1821,1121530462734844057),(1822,72846488521921475850404015),(1823,918831641232777354),(1824,123709555335313),(1825,68917073752784910815568017),(1826,8412728729588001382545),(1827,8412728729584041926801),(1828,999916770792316959),(1829,8855279415932480438384),(1830,716158662683549838),(1831,1094498968627724434),(1832,963885233048445062),(1833,7895994680903249608720),(1834,5387097863744825860121),(1835,1139543212379472041),(1836,1013397337601589383),(1837,1013412731167056011),(1838,72846562344935365008851120),(1839,102815814008966),(1840,57124143305748781312819214),(1841,626472924550604970307626410129),(1842,1139547611231649980),(1843,1139543209292456105),(1844,1116992773347082297),(1845,999917878961627271),(1846,6510297119),(1847,9187505493132355174557),(1848,1139547611231740086),(1849,139104395854000),(1850,1008889885857685535),(1851,123159127916622),(1852,9335079445722031653064),(1853,9664471130),(1854,73451025232216983602512006),(1855,130855441146029),(1856,8892294512816187121750),(1857,139104060121269),(1858,10603995226),(1859,76473745663674069051441309),(1860,85767947296793),(1861,1139544311555612853),(1862,1139544311891157173),(1863,1121523314298642585),(1864,103916131229862),(1865,8892380107599735521449),(1866,9187505493132355272908),(1867,7969817698090674757768),(1868,85772108251201),(1869,16913465464),(1870,86871888314433),(1871,1139544308938367149),(1872,16912613392),(1873,68915671624575129729958038),(1874,67708074110142646372671631),(1875,130304678666394),(1876,188022327369750),(1878,1121529912039489715),(1879,68916963040788673559994503),(1880,1121528813870096557),(1883,1049431081818857606),(1884,10201571352),(1885,75264635291046463315312792),(1886,9187573055923462799541),(1887,15033679962),(1888,1085466478122246234),(1889,74962293182703810289180872),(1890,8781438404139701903502),(1891,8781492448434943303822),(1892,16912678936),(1893,132506319282349),(1894,138554706690072),(1895,8781474434036165386382),(1896,1139547609419391129),(1898,1982528),(1899,9335174031210079502548),(1900,1121528812863414441),(1903,8892402596457726746766),(1904,7969961800084342595720),(1905,626471110645348697702129057948),(1906,1818670),(1907,8855364983771751915550),(1908,138552827142230),(1909,1445717610041507888),(1910,1062972121499000971),(1911,79170877530141),(1912,1139540460647669941),(1913,9150404794861318774800),(1917,133054732132430),(1918,16242032718),(1921,828762946549137542),(1923,139103590678684),(1925,711654513434574991),(1927,68915671611059932532818076),(1929,68915671624570731414888598),(1931,2064570),(1937,1523776),(1942,963870381855465495),(1943,7896057746692135149654),(1944,1085481323140030609),(1947,8966081488009433268358),(1948,73450139590326567721648266),(1951,9335043388333347782801),(1952,86871888846983),(1955,842268248611438740),(1956,1103507265045233832),(1958,1876154),(1959,102264380407942),(1960,8117490716677812420753),(1963,534850550051423518200243028102),(1964,7674750854955567030412),(1965,8117526745474831425676),(1966,6789217056979600720008),(1967,9335043392731394293913),(1970,6493961058811382947976),(1974,8264983604474263158880),(1977,1139544861378576555),(1983,69823805015486530030190735),(1988,9335151513211137130667)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109a3fec56f1535 0x1d544ef841700f6 0x25ac3c1481190ce 0x6dc0e483330f9a) (w 0x15343d487ed0c12 0x258c4ab48298a8e 0x1e3c0e6874a908b 0x33ec3a488450f1f)) (q (w 0x20a44ca86710a66 0x61c27c84fd0a22 0x209410288109053 0x19c42b7853319f6) (w 0x218c432886b10ce 0x13e403387531052 0x144452982890a16 0x2a6a285c187031a))) (q (q (w 0x5144414753840a 0x1eb40e888b6828b 0x303c52e81aa9053 0x7343c0875f023e) (w 0x211628c87a50392 0x1d421382050f2d 0x1eac3b589690ade 0x7440eb84130f62)) (q (w 0x5144148293108a 0x14645298b0700ce 0x142c14481fd0856 0x303c23e81aa9053) (w 0x14643bb8755023e 0x217c21581cb039e 0x142c0c688290f36 0x22ec0e287d48397)))) (q (q (q (w 0x20bc0e287ba839f 0x21c3fe89ae88fb 0x22dc3e482050526 0x814287450b916a) (w 0x7146c78ee70fa2 0x294c03383970a16 0x360c0e7847d077e 0x14143f68b751c3a)) (q (w 0x14040c6834d0a06 0x1f921cbc1870396 0x3abc01f8ee1157a 0x38744e98d250986) (w 0xe5c431885f16ea 0x14040c6834d0a0a 0x1f221cbc1870396 0x274a1dfc69b1cea))) (q (q (w 0xce415e87fb053a 0x142e1a682491926 0x2ca42858019077d 0x1fb428c86730a02) (w 0x72c0c6834d072e 0xa7463b43bf830e 0x324c19c82bd0ff6 0x64692450b8492)) (q (w 0x217c3df8b290a16 0x19cc28c87ed077e 0x72c1a68501072e 0x168a0e5c187031a) (w 0x2e2428483cf07b6 0x1c5c2cd8e82872f 0x13ae11584ea877f 0x2652285cd8b0f4d))))) (q (q (q (q (w 0x151c30984bd08ea 0x11d60c381cb1882 0x33c36a8dd110bd 0xf741ea82350a1f) (w 0x3794118850e8dab 0xf5458384eb0daa 0x2aec262850907ba 0x30fc1a3834b1b16)) (q (w 0x11d41448b450fbe 0x61c3098c41031a 0x12244b043d58396 0x169c78783311576) (w 0x199c1a3834b079e 0x19cc3098c3f0a12 0xfd223ac5190a22 0x2aec5458f0f0696))) (q (q (w 0x11d4234846f174a 0xf542888519168a 0x6341448c410a8e 0xa260c381cb0c26) (w 0x16f42cd8cb91b15 0x184c7438ab91882 0x113c1a687ed16ea 0xa2428285030a02)) (q (w 0x6360c3818d0396 0x2e8c6d1881f17a9 0x15340ff89950ce2 0x368a0e5ce25159e) (w 0x1dd202ecba300ba 0x1ef2144c84b12c6 0x13f44ca8289036e 0x1e6441e884b030e)))) (q (q (q (w 0x744423428983fa 0x7f43cc883d0512 0x49c7578d328513 0x14045ba88470e4a) (w 0x6340c382890a0a 0x211a144c1fd1096 0xa2428885190a92 0x266a0fec1fd107a)) (q (w 0x207c5178729024a 0x151c4ca86711722 0x61c0e5872514a6 0x6ba0e5c18d03fa) (w 0x4c454e8d35004e 0x3b8c2848c450856 0x7f40c387950396 0x3144e941cb831a))) (q (q (w 0x2a747038021004e 0x5a40c281331b4a 0xd345298ba3150e 0x3a7c58381cb0a02) (w 0x72e0c3818d03fa 0x206c54e820d1a69 0x169c778824d1e1e 0x14241ed83cf188a)) (q (w 0x1e5478383971dc6 0x19cc0c3818d1d3e 0xcaa144c5190a22 0x2a7467e820d077e) (w 0x2a1c6d181331b4a 0xa24282834d1a1e 0x61c0fe81cb0ce6 0x123418241cb831a)))))) (q (q (q (q (q (w 0x384474f8dd3137e 0x7f43098c610586 0x61e0c3818d0396 0xc120c6c7490f1d) (w 0x72e7518d8d1972 0x72c1038cbb060d 0x9414241cb8ce6 0x7f6160830103ca)) (q (w 0x1c4a144cd0b00cd 0x145433a43979606 0x37a44a187ba877f 0x113e2a38a9687ab) (w 0x17da23ac205143d 0x182a244c5b91cfe 0x185423486450e1e 0x143e4d2848689d7))) (q (q (w 0x87a2a4caff0de5 0x17ac56d4671804e 0x302c14045eb8866 0x364c6dc46d5994a) (w 0x1940c9470f8492 0x1d2617283268e53 0xfa23c7cbc10a65 0x17445f94795810e)) (q (w 0x1f7e2e68ac68f4f 0x27a3fec5c31825 0x9943ef461f8c3e 0x1ffc537481f8e02) (w 0x145c1c547ff8016 0x6ac0b287048717 0x7643b2803b181e 0x75c3c481d10f5e)))) (q (q (q (w 0x36ca01dc1c50fa6 0x20a62818b751566 0x45408d8e390e09 0x1e243d787650076) (w 0x75c0e881d90fa6 0x31a01dc869038a 0x30c0cd4705830a 0x3560b080d4908b)) (q (w 0x58629789f102a1 0x1d92466c17117b9 0x1ebc26781cd13ea 0x22e44608501132a) (w 0x23b646b88690076 0xec45c88c11c36 0x1f4c1ec8b5e925b 0x1d940e687af0382))) (q (q (w 0x14bc4608a21125a 0x21a401d88b911da 0x23b401d88b90a62 0x23b40b4865891db) (w 0x7040e687d30f5e 0x23b6434892d0eca 0x7243d7850111ad 0x22e443488ed0f12)) (q (w 0xd3432c492d8076 0x33ec23888d70cda 0x1ebc722892d0a62 0x1e240e981c90eca) (w 0xec45c886911da 0x643c4403b9182 0x288429a48ed83ae 0xfc61e683f0925b))))) (q (q (q (q (w 0x2b6c6398e570a79 0x341421883470696 0x16d47398d23086e 0xa4c3b288cf0b96) (w 0x235c46082870522 0x7f418348cf8cb2 0x175c12482070606 0x31cc6c68cea83fb)) (q (w 0x14fc1e149439182 0x2cac38c86db188a 0x27aa29fc6730b7a 0x14fc36d853d07f2) (w 0x252612485bd0816 0x1d9443481c10fa5 0x7f414e8925013a 0x250c63382071976))) (q (q (w 0x235c33982491292 0x23b436541fd8cb2 0x147e0fe881d0a3e 0x31cc6028a7d0c4d) (w 0x19b467d8e0301ea 0x1d941a68501125a 0x6f40e087af0f12 0x14543e98869036e)) (q (w 0x16f42dd851f1172 0x147e46086591156 0x14f2313c8ed1171 0x265456d8cd31d1e) (w 0x36b433784fd0a02 0x1f4c28986731182 0xd3428f8ef10a2a 0x1f4c0db87af0cb2)))) (q (q (q (w 0x7f60fe86270a2a 0xd0228fc7f91519 0x2b423b2c2c101be 0x296400847f9922e) (w 0x217a434c2471996 0x16e422346cb8d96 0xc6418248ab9952 0x2b6c27e866e91db)) (q (w 0x1c3a4a1c5130ce6 0x144c28a8cdd0e6e 0x159e2b38bb08e1f 0x336a287c50f033d) (w 0x17aa4a4c5b51a46 0x347c2fa85f70a7a 0x31524afc5130ce6 0xa22228c44b08a2))) (q (q (w 0xa263398075010e 0x258e3398585174d 0x10cc560857b15ad 0x2e524b4c36706da) (w 0x57421e496b9d26 0xb84336415d82c6 0x10f6310864502c7 0x26961308267019d)) (q (w 0x35ca4d5c3cf0785 0x1e9a4d7c011001a 0x39a24f5c9af047e 0x27d473c48399072) (w 0x25ee4bd8e7893e3 0x187c380854d152d 0x170c5cf8e77013e 0x2ddc2e6861f1bba))))))) (q (q (q (q (q (q (w 0x1fda50fc09f0c42 0x4400685c115de 0x207c3808d8b0026 0x15343108a1f0846) (w 0x27e04f861f16ee 0x38cc6c58ddb1bcd 0x108e2e7895b0b0a 0x379a120c1710481)) (q (w 0x17dc12c8ce30a7a 0x173c2da84230ffa 0x187e32c8d2b0847 0x13ac5ba8995187d) (w 0xb8418d861f1cca 0x108c3108ed10c8a 0x38cc4ad85830b0a 0x274a211c09f0b9e))) (q (q (w 0x108e2118431085a 0x13ae2e7851b0ce9 0xf3456d44238846 0xd2c45f461f8b46) (w 0x16cc6ee83f50c43 0xa6c64a43f59db2 0x90c6f347018ba2 0x14f444586511082)) (q (w 0x16cc6ee83f50c26 0x96c33743f59db2 0x16ce2e18de70fd2 0xfd604f842307e9) (w 0x362a328cc411df9 0x18866718e830c42 0x194429e8b77137e 0x27c21183f50b6a)))) (q (q (q (w 0x310416188be813f 0x3bf41fac6130c12 0x1c7c6ef8cbc8847 0x16b42de85e31ba6) (w 0xa4c3108537110e 0x8cc2b6853d10b2 0x188611986208ca3 0x16f42cd8b19117d)) (q (w 0x2784328880d0c42 0x2224211853d137e 0x14ec1fa409f813e 0x108e65c864487eb) (w 0x27e04f83f51df9 0x2c821fac51513e1 0x6dc3cf4621840e 0x1fa642c8651869a))) (q (q (w 0x193c44586190cda 0x22042948c75117e 0x1fde28985150f86 0x2cac30c8b4107cd) (w 0x192c327888f1116 0x15823fec88106e2 0x35ea2b0cb23073e 0x221428a87f719f6)) (q (w 0x14546bd47f78a26 0x1ff445f49f18a26 0x9243288c928ffb 0x223c42c8293101a) (w 0x220433988bf0c96 0xa1c28985150f86 0x203608b8dc48ca3 0xfc0a6828d0a69))))) (q (q (q (q (w 0x41a0a6c06b019e 0x144c2b884f90cc2 0x250a50fc53b0a22 0x16ec1e8860d0662) (w 0x2e0c5f8872f1a9a 0x14ec50f85351a7e 0x192c327888f1116 0x22142888673117e)) (q (w 0x144c44387f71102 0x1c6402f89aa8e5f 0x221e3398e7f1656 0x1e7c33281b30ef5) (w 0x22142938501132a 0x145428987c30a22 0x14d425088f89287 0x8cc56e877a91f3))) (q (q (w 0x162c11a81b303ea 0x140427c89430f3e 0x222c3f488f90a4e 0x22fc325864f111e) (w 0x2224328872f0a9e 0x223428a87c31102 0x38422c5c7f70a26 0x5ac7274651928e)) (q (w 0x162e2c589f08e5f 0x421ddc34d0775 0x36ec52b848f0416 0x29245ff870f00b6) (w 0x92428986730a76 0x3dfc69085628e1f 0x3b123f4c6731aba 0x385c53f47f7847e)))) (q (q (q (w 0x223c30989e11117 0x144c44088850c96 0x144c4408efb0b16 0x184c44589be9287) (w 0x2204442864b111e 0x144c77e858b0a26 0x220404f8c86910b 0x162c442863f0a26)) (q (w 0x36dc79c458b9286 0x11fc1f5463f8586 0x182a23fc97d033e 0x366216dc2e905b6) (w 0x337470f8bb9057a 0xce455e8c931c5a 0x385412485d717de 0x27345d7853c910b))) (q (q (w 0x343467c81e119ba 0x387c34e8bbf04fe 0x92444283450692 0x1f12442c5d71c2a) (w 0x222e0db81cd1ca6 0x224c28a8f2f1c39 0x7340ec87c50f42 0x223e70a885b0382)) (q (w 0x192c6e9834b113d 0x227441588211b46 0x292444b856f040a 0x250e1008a850b52) (w 0x251e21885cf0bed 0x27367248e1d0f89 0x27c604980330199 0x27c44b78e2d1a81)))))) (q (q (q (q (q (w 0x2462517c2a10e6e 0x25bc6ed803d0466 0x324c51787011a8a 0x17442fc88950e6e) (w 0x1cde15089f11c5a 0x367469e8ab703c5 0x6dc44588930f8a 0x216c39b87a103a2)) (q (w 0x1cde15089f10ba2 0x367428a83350359 0x6dc44588930f8a 0x8a4278488b83a2) (w 0x222c3d083450d3a 0x17dc39b826910b6 0x1cde2e882a10bf2 0x39341418bd7034d))) (q (q (w 0x5a453180971a7a 0x7440e287a10f8a 0x1cdc21f889310b6 0x1cde15085d11c2a) (w 0x224c3d08e230f89 0x216c0eb81c9037a 0x1cde70a87370efa 0x145453285cb0f1d)) (q (w 0x6f444987c5087e 0x391a445c85b03ae 0x1a844b749f18a2a 0x27c400c8c0f1c72) (w 0x6144964a2f912a 0x38b40198401019e 0x17e4119869d143a 0x19cc00c843f029a)))) (q (q (q (w 0x225451787c51c92 0x1df442d8e150e6e 0x2b544b74ab99116 0x14cc60781491782) (w 0x10fc28a8a65156e 0x7440db88930f8a 0x216c70a8ab90f42 0x25ba0a4c88b0efa)) (q (w 0x145455b8c0f1cb6 0x7440db88930f8a 0x1a72532c85b1c2a 0x32c01e805917ce) (w 0x24b255cc065019e 0x3341ef803f051a 0x3a9c55c4abd8196 0x144c5178e2d0162))) (q (q (w 0x2b0644a8019157a 0x33c0ab83df1441 0x2af45608033004a 0x19cc00c843f0bee) (w 0x1e8451787c51c92 0x222c3be814914ca 0x216c70a8737112a 0x66c29381508293)) (q (w 0x2e601980b9004a 0x24b42d781851439 0x31c445c06d1442 0x3cc1a280330172) (w 0x64405f888a8173 0x1df407980b91c5a 0x225428a87c5037a 0x524740834510b6))))) (q (q (q (q (w 0x216c4e6843f1c2a 0x38540a48e81068a 0x1df451787c48173 0x2e444981d7038a) (w 0x2e642d8e150e6e 0x2fe0e48a650ef9 0x2e642d80b90f42 0x226a05fc0bf10b5)) (q (w 0x81432488971706 0xd0c1a68b0b113e 0x23c4415880f112a 0x24fc53f829312de) (w 0x391440780750122 0x29c412b8c6b1672 0x145471189f117fa 0x385405c8899112a))) (q (q (w 0x52605f87a110b6 0x95e2938f511441 0x2fc3d088850161 0x1cde27f8f508c93) (w 0xa342948e1f1eb1 0x22540c88193068a 0xfc6a28150910b 0x56249fc28d031e)) (q (w 0x387c0608283044a 0x24fc078892d0d3a 0x38547a38673110a 0x144c44a82570c92) (w 0x25bc07687371c92 0x5243e281bd0efa 0x24fe05f87a110b6 0x26642b48aab1055)))) (q (q (q (w 0xc2c1198225063a 0x10ec060839502b2 0x654496869d0686 0x3b439b889501e2) (w 0xfc478815081e3 0x19cc078828d031e 0x95c70a8f470a26 0x6f43be896f01da)) (q (w 0xa4c44a80bf0f42 0x24fc40780871132 0x5243e28e490b16 0x3832078c0b910b6) (w 0x24fc07881930a52 0x25bc0768f470c92 0x2e405f87a11c2a 0x6f43be8e490a26))) (q (q (w 0x3c642d81490f8a 0xfc55c8e0702b1 0x64c442828d0a52 0x1df405c889504ae) (w 0x1e8452f8065037a 0x1f147248e15017e 0xcf2324c85b0292 0x8b406380591e5e)) (q (w 0x3cc67d869d1572 0x19452f864901ea 0x1e8470a889501e2 0x22440de877d017e) (w 0x3c642d81490f8a 0x224470a8f2f032d 0x381a324c0bf0f42 0x23ac0ab833d04b2)))))))) (q (q (q (q (q (q (q (w 0x24c01286491c12 0x385405c80c7019e 0x33ec07880330016 0x1f140de877d01ea) (w 0x2fc3d0885b0292 0x62c4964649912a 0x3d467d864900da 0x1df405f87a1112a)) (q (w 0x216c0a487c5037a 0x6541028e608c93 0x15a41498529112e 0x8ac119880f019a) (w 0x1a7468582891056 0xac01680250242 0x5640a8830b143a 0xcc3248f4704ae))) (q (q (w 0x19cc2c5877d01e2 0x5243e28e49037a 0x385405c8899112a 0x3c605f87a110b6) (w 0x9d42d682371285 0x1aac2f385e504e6 0x21c0cf8695140a 0xd140cd41498526)) (q (w 0x19c67f8d0b0186 0x3f401580250292 0x14ac684815902a2 0x56c44c88950812) (w 0x162c339889102da 0xcc72485130172 0x5a43e281bd0efa 0x1e840788e2d10b6)))) (q (q (q (w 0x53a0a4ce15017e 0x24c01283491c0e 0x1b406380cf0336 0x2e444a8149125a) (w 0x1f140de877d0066 0x3c4716885b02d2 0x52670a80bf0f42 0x6140a88025018d)) (q (w 0x39240a48e090a52 0x1f140de877d0066 0x3c4716885b02d2 0x52670a80bf0f42) (w 0x15a444b88f91dd1 0xa1c268889d177a 0x33c29a8029004e 0x6040bf8cfb018e))) (q (q (w 0xcc0a480f502fa 0x39240de86730efa 0x38b40b487c51122 0x2e444c889501e2) (w 0x2fc3d0885b1c2a 0x35141a288688173 0x69c726811b12de 0x5a44b880970ce6)) (q (w 0x7143be87c5145e 0x1e8405c889303ae 0x225470a885b017e 0x2de41468c3c8173) (w 0x1d6c4478890817f 0x4844b940b98172 0xb9419440398072 0x940a840f18c7a))))) (q (q (q (q (w 0x9467d80cc8293 0x8bc07a80ed027a 0xc94323815902ae 0x17342fc417f807a) (w 0x10dc06741858af6 0x1744058425780da 0x10de07681928513 0x35aa2b4c02d0765)) (q (w 0x7e4154464985c2 0x145470e42a983ea 0x1cde01483948d3b 0x191a3adc01909ad) (w 0x117a3a4c6410e92 0x123c207477d81ce 0x9946cb480f857a 0x19c413f482b84d2))) (q (q (w 0x2bcc4df46718502 0x223e28a8018910b 0x386c4ca84cf13e9 0xb4e169867e912b) (w 0x19aa44bc2171561 0x1cda44cc3471546 0x6141418565073e 0x15962e8857b0416)) (q (w 0x1cde04c851b0809 0x258a44ec5b51d05 0x1df2475cabb11c2 0x92419c477d88d2) (w 0xd241a28c8e927f 0x1f1c796819e9287 0xa1452c821e92c7 0x25c629d8bfe92df)))) (q (q (q (w 0x25ce45b81c510cd 0x1d8c43381c10fa1 0x273674e885c9333 0x27c642983111079) (w 0x1e624fac3bd1441 0x29963d18a2f8ca6 0x235a4fac9f51c81 0x27d44c98595170a)) (q (w 0x28841ed84bf085e 0x16562898e1b1c82 0x27d643581b70f61 0x2402318c63110bd) (w 0x27f2480c8cd049a 0x2efa555c1f30b86 0x92c6dc4ab9853e 0xf343744ac18782))) (q (q (w 0x2b1623681988dd3 0x2b1e739822f12b5 0x2b5e50282930bcd 0x2bae639864f0da1) (w 0x2492577c5010a61 0x9242eb82810446 0x14540db8d1c95eb 0x235c01d85010f5e)) (q (w 0x2a8c5a54aff9daa 0x6dc3d74b038cda 0x8dc582cb03069a 0x196434a86ab04e6) (w 0x21c46b81fd15fe 0x145468e85131dfa 0x233e76a88cf0076 0x56c3d7834d197d)))))) (q (q (q (q (q (w 0x6f40cf8789036e 0x20dc0878aff0cb2 0x226c46b8ed503fa 0x144c77e80870a22) (w 0x233c01d85151a3a 0x20741248b048f13 0x2bfc76a81fd0f12 0x196401d85151a3a)) (q (w 0x5a419e41fd91ae 0x189c76a4789869a 0x1eba01dc03b03fa 0x7140e887d30f12) (w 0x22e401d82491daa 0xee46b865903fa 0x7440fec7890f45 0x368458146279d0a))) (q (q (w 0x14043ae8d770672 0x347474e81c1069a 0x22844c985150a7e 0x193c45288d70c4e) (w 0x196412485d70076 0x7340fe87c68a7f 0x273c71841fd8382 0x22544504627981e)) (q (w 0x7f43ae86271d0a 0x193c45288d70a7e 0x3b5432c82490076 0xd1c1a58aea8a7f) (w 0x1d72313c8d70cb2 0x1e2474447af83a6 0x193c46b81bd0f8e 0x1b2432c82490076)))) (q (q (q (w 0x3c2a29fced50a7e 0x265c45047d381ca 0x6f41f186c91d0a 0x14fc46b8d1d0162) (w 0x207601d864f1daa 0x14544478c2b1141 0x39440e88378356 0x38401d864f0a7e)) (q (w 0xb2c072c00b001e 0x26ac337489b85b2 0x16f40f78a85014a 0x189c57582410486) (w 0xec32788a511ae 0x196444d82c105b2 0x193c04887ae8483 0x20da3d7ced50076))) (q (q (w 0x196429f87af139e 0xc74364803b0c9e 0x90644d82fd0482 0x3b5417ec1bd0d91) (w 0x2baa120c2411a3a 0x904190831d18c6 0x235c32c82d91136 0x15c6d787f08483)) (q (w 0x226e1a68e9c8f5f 0x193c46b87af067a 0x19641608ed50076 0x36bc0f147af8482) (w 0x1ebc45cc2c1049a 0x1d723d7c6590482 0x19643f8808b03fa 0x3b5401d864f11ae))))) (q (q (q (q (w 0xb0445c87af1b5e 0x1b22160c2410cb2 0x29d23d7c1bd029e 0x22e60a78153075e) (w 0x6f43648241114a 0xec32782dd1a3a 0x16ec1658bf71daa 0xb042868c190cd6)) (q (w 0x6444e648cf91ae 0x943f88057009e 0x143401d864f119e 0x233e16082cb05ba) (w 0x233c005800f1039 0x233e0708836903b 0x143419e81fd144d 0x235c32c881d01ca))) (q (q (w 0xec32782c11daa 0x78c012883683fb 0x93401d864f0a7e 0x233c32c81fd066e) (w 0x14fc32c81fd066e 0x1eba19bc03b0c9e 0x78c16e8025003a 0xcdc68e80e50596)) (q (w 0x90416081fd049a 0x222a072ced50cb2 0x14040cd80bb016e 0x1b243ae88a101e6) (w 0x27340de81c11d0a 0x229446b8659068e 0x347476a803b0c9e 0x9423c8150816f)))) (q (q (q (w 0x1fc401e8a210c52 0x271436885bb1cc6 0x1404595866f0cda 0xd34364875d1142) (w 0x27340de81c11d0a 0x193c45288d70cb2 0x34740728ed50076 0x16c1f840b7816e)) (q (w 0x9064c988a083fb 0x2c40de8e850d92 0x347405b800b001e 0xec32788a511ae) (w 0x20da05bced50a7e 0x133c4f742c182de 0x5a43d142dd8992 0x2443ae8837039a))) (q (q (w 0x193c62d82c10fe2 0x233476a853f0076 0x39632c80b701ca 0x22843d185151999) (w 0x2c3a160cc2b0392 0xb043644337869a 0x3b5405b80e507e3 0xec32788d70cb2)) (q (w 0x19641f88ed4816f 0x39646b803b0c9e 0x39462d888f035d 0xec32780b70a7e) (w 0x316c44781b087e3 0x196446683f08a1b 0x6c408e890087e3 0x394447850d194e))))))) (q (q (q (q (q (q (w 0xec32783f10666 0x39632c80b70a7e 0x6ba0d8c24d1921 0x2dc07281b118b6) (w 0x193c29f888f0cb2 0xc6436840e58076 0xb0476a43f1863a 0x394364865911ae)) (q (w 0xab2072c03b0c9e 0x34bc15442c18ade 0x30445a58c190a1b 0x1434165481d8672) (w 0x1ebc68e42cb9832 0x6c1168ed501ca 0xb2c47882bb01b6 0x207401d864f114a))) (q (q (w 0xaee32c88d70a7e 0x273474285011141 0x16d4286c66f0597 0x39401d864f11ae) (w 0x193c072850c8f5f 0x235a286c8d70076 0x39401d864f0596 0x248c23c8844906f)) (q (w 0x100c2898ebe9117 0x258a445c8a51116 0x22843458e470a22 0x6f474286ad0d92) (w 0x222c77e808704e6 0x2dc29f8067114a 0x193c76a80e51a3a 0x19b40ad82870076)))) (q (q (q (w 0x165c41b8e9d11ae 0x1ebc155850d0b3a 0x3b5407282bb0676 0x207411b803b0c9e) (w 0xaae32c88d70a7e 0x381c509889d1d81 0x90c01d864f0556 0x196446b853f103a)) (q (w 0x39446b86591136 0xaae01d864f1daa 0x8140438de30b7d 0x229474282408577) (w 0xec3278ebe8483 0x5fc4e6450d81ca 0x14442058ed10da2 0x196428684d1112a))) (q (q (w 0x235c2a7853d114a 0x347476a81c10eba 0xbf401d864f01ca 0x5fe76a80e51a3a) (w 0x25242d68d151151 0xb2c1a688a10cde 0x1af450289cd1d0a 0x229446b865905ee)) (q (w 0x19c10282ab01ca 0x20b476a83110a7e 0x2252205c03b0c9e 0x3a143ae88a10a22) (w 0x1b242cbc8a50382 0x22b42058f2d01fe 0x39468e88d702fe 0xec327882d1daa))))) (q (q (q (q (w 0x193c0728e8482ff 0x2d0c2b0440b8076 0x90455e859b1cc6 0x19bc581866d0b2e) (w 0xb2c1a686c90eba 0x19644e681bd0382 0x347405b88a511ae 0x174c1558ed501ca)) (q (w 0x22840bf88a70bbe 0x102e01d864f0816 0x348c72b86271a09 0x102c45485b51ce6) (w 0x229446b817f114e 0x5fe155803b0c9e 0x14f430f83ed0b45 0x348c68286271cae))) (q (q (w 0x235c2e585b51ce6 0xaac01d864f114a 0x1754402440b82fe 0x9042cb83928f5f) (w 0x6f4364817f11ae 0x193c76a80e51a3a 0x3343ae48058076 0x20141cf83a50382)) (q (w 0x347405b803b0c9e 0x5fc1558ed501ca 0x15842b6892a82ff 0x2af404382370b36) (w 0x9044cb8b030b5a 0x1d74450866f0b2e 0x3a14165834d0d92 0x19644e681bd0382)))) (q (q (q (w 0x14fc03388a511ae 0x3b540728d1d016e 0x193c20588a90556 0x2de0bf85d30076) (w 0xec32784d11d7d 0x398c3ae417f81ca 0x143445281c10596 0x2dc190817f0c8a)) (q (w 0x193c0728d1d1daa 0x36b20bfc8d70076 0x3b540728ef11136 0x193c05b865902fe) (w 0x90646b85b50076 0x27742d583b51be5 0x3454495871f046e 0x21c56d88910b5a))) (q (q (w 0x19cc2c585130a22 0xaae454856f0a5e 0x35fc5ac8e210729 0xaac45385d30e46) (w 0x19c4ca89ef06da 0x3b540728d1d0a7e 0x196463183f1115a 0x5fc16e8241016e)) (q (w 0x235c01d864f114a 0xc0431389c4874b 0x38845cb8dc70fe2 0x280433988a51b8a) (w 0xec32780b707e2 0xb2c155440b8cb2 0x144c288840b114e 0x318c45680e51a3a)))))) (q (q (q (q (q (w 0x19c76a82410cb2 0x22940bf82dd0a7e 0xd9c46b803b0c9e 0x225426d4241874a) (w 0x39468e88a50482 0x3b5401d864f11ae 0xec32780e51d7e 0x1fc42a189cc8483)) (q (w 0x90429e880d1c42 0x235c0bf8c6307e2 0x39401d864f114a 0x347417e8659016e) (w 0x2f0201dced501ca 0x175c67740b791c2 0x5fe161803a81cb 0x187a120c9df16fd))) (q (q (w 0x18c2155c673141a 0x34943c087c9037a 0x1614765800c8597 0xa3459c8e9485bb) (w 0xe962e68c5685fb 0x10ac4e9816d0e51 0x102e6fe88b287e3 0x107620e8d6d116d)) (q (w 0x143600c85170269 0x21943e781c10ec1 0x93452084468a7f 0x92465444478ce6) (w 0x19cc6e581868a87 0x189e15c88ec8b2f 0x376a318c41707d1 0x191a32cc225143a)))) (q (q (q (w 0x1212364c32109a2 0x1fc6254875d8206 0x146c4b680df035d 0xb454e48058152) (w 0x9c3f0480d805e 0x20766ff87c28fc3 0x96c32c8d8b1381 0xb8411282c3154a)) (q (w 0x368c47881e28cb3 0x38c2cf8abe905b 0x19645d148378eca 0x196616183050612) (w 0x37342eb855f1a69 0x2c41b83090cb2 0x3a7c63a48378586 0x2f42cf8cb91b16))) (q (q (w 0xc2418282250cea 0x1274727488b8586 0x20dc1a58d810c7a 0xb942a6800d101a) (w 0xc2418282250c12 0x19d40068df90586 0xb942a68309044a 0x18f616183050c12)) (q (w 0x1764406c34b18e9 0x78469a8d9100ba 0x89433a88370c7a 0x1824172854d0612) (w 0x18f616183051116 0x17746d1880d1b21 0xb9431e827b0426 0x89444586090a9a))))) (q (q (q (q (w 0x19d41618309060a 0x18f62ea880c84f7 0x3a442eb8d6713f5 0x78a174c1f505d2) (w 0x3cda406caa51a9e 0x4b4098880d02e2 0x19d413d88370586 0x20dc1618f36901b)) (q (w 0x1d6444a88829117 0x21643e181c1024e 0xd5c7278547017a 0x20dc09a888b02da) (w 0xba4406827b0c7a 0x266a445c2c30cea 0x222c092880d02da 0x6f43b7489b84f6))) (q (q (w 0x49444d87e50dea 0x9ec33a88371116 0x19d441b8603101a 0x208418e8dfe8c07) (w 0x21646ee87c3041e 0xb0c17486030bb2 0xba640686750c7a 0x17542ecc81d10b1)) (q (w 0x19d440682e90242 0x167c20742e984f6 0x36aa207cda30586 0x103a301c32b0b3e) (w 0xba402e882d0266 0x334213dc67504f6 0x129c48142e99d26 0x18f62e885f8881f)))) (q (q (q (w 0xc0a3b7c2a10bf1 0x161431e47c382fe 0x83418f87c28b0b 0x203602e882c8c7b) (w 0x27b240ec54b1839 0x6d43aa482d86f6 0x6360c6879b0f7e 0x6d643681c51179)) (q (w 0x32da445c6130c0d 0x165c6b0489b8ba6 0xf2e28c83ca913b 0x2fea459c515154d) (w 0x151c63248cf8bb6 0x23b61b78e1691af 0x3aba357c00b0d5d 0x172c244490186ce))) (q (q (w 0x20ae41585428913 0x143205bcd53016d 0x38cc53b450d8a26 0x1fb63f68d049293) (w 0x5e24b1c00b151d 0xd9c76141798ce6 0x1b562e886d492db 0x25a20fbc1f712d5)) (q (w 0x1444251496986de 0x25ae2888a948947 0x17aa4cbc5cb13d5 0x5c443445e98bd2) (w 0x159614f85648bd7 0x532434c5d71155 0x61c332414d83f6 0x9242eb82808ccb))))))))) (q (q (q (q (q (q (q (q (w 0x270628a8aee9157 0x1432480c36b1201 0xdbc4b6450d8a36 0x25b62e58b5286df) (w 0x1ffa216c42d0bd1 0x2742f5412b8256 0x17ae12488688bd3 0x19d23ffc0d70279)) (q (w 0x15bc6e748698b3e 0xd2c1a38d8a939f 0x284e52887ba93d7 0x372a513c9eb0cd9) (w 0x2ed42014a518bba 0x32bc033440391c6 0x19a2471c075010e 0x15342a588c1030e))) (q (q (w 0x126c6a8801094eb 0x1a1c63c449b8ce6 0x17c684468786f6 0x27ec29e82dc94ef) (w 0x7e478b87c30d06 0xb7675881f303f6 0xb7413482611a61 0x24742e580b685bb)) (q (w 0xb741a582cd137e 0x3ac413081f303f2 0x247c2d342cd84d2 0x17442fb825b03f6) (w 0xee216ec26904c2 0x119c5e5860b011a 0x286429583f305ba 0x17442fa86390bee)))) (q (q (q (w 0x3294109826904c2 0x984166825b0f4e 0x2cf455980aa85bb 0x84c32286151e06) (w 0x191430a8e3d12a6 0x1e9c65281fb05ba 0xb342e885f704b6 0x32a216ec26104d2)) (q (w 0x9a416682dd0a7a 0x3c5a166ceb104b6 0x110a16ec3691452 0x7ec0f982dd008e) (w 0x18ec5db836d06d2 0x342400481fd0bea 0x99c2e585a7176e 0x9a413082cd0642))) (q (q (w 0x14f476542cd84b6 0x342402f82cd154a 0x3ac412d85cb0b4e 0xb361348261176e) (w 0x169c16683ef160d 0x9845db825b0b96 0x34cc42342cd84d2 0xee62ee8e3485bb)) (q (w 0x1fea1f7ca4715e9 0xfbc66e444397ee 0x14f66c788b487df 0x341c24d857b119d) (w 0x25c47058c888d07 0x326411f882b1992 0x247e29d86830936 0x17dc542cd090b4d))))) (q (q (q (q (w 0x16e411f89550536 0x2a3e2238cdc92ab 0xa0254ac5c915b5 0x17ca55eca471b7a) (w 0x16dc30f85f7009a 0x290419e404d87a2 0x66a575c67317fe 0x2bfe0bd817500a2)) (q (w 0x158a212c4250329 0x2efa2a2c57b0a8a 0x19ba581c8cf045e 0xcaa582c34b1b0a) (w 0xcae4da83050032 0xb2a4b8c23f12e1 0x146428889b58032 0x2c3611f86709617))) (q (q (w 0x3c5a587c6730936 0x2a3e5858517151e 0x19cc1ef83d30b45 0x646928c709643) (w 0x2ca6520817a9647 0x2af63398abd17fd 0x2c8e28c85111645 0xb1e22e82c70c19)) (q (w 0x126c59183ef1e2d 0x35440268adb0b72 0x2a3e3398a8f0a2e 0x5ea58ac2231629) (w 0x3c0554b2380ae 0x25cc3e84b418016 0x73e0e7886a92e7 0x208a509ca130fa9)))) (q (q (q (w 0x6e43cc482393e2 0x1b4e28c86d293e3 0x144449885191b51 0x136026896c9687) (w 0x2d0c28883ef0031 0x1cc25a5c6730a2e 0x2d2c16547318a22 0x1fd25a5c5110a32)) (q (w 0x2cac3fd4b539b36 0x2cac582849a9657 0x2a3c53a8b431696 0x29d62cb85170bfa) (w 0x3254547c29913a5 0x14646c585110ce6 0x146428889b514ea 0x169c1e983c2960b))) (q (q (w 0x10aa028c26b00a2 0x144428c8b050692 0x2c3a582ca751b16 0x9a448e4b2b8a76) (w 0x19bc78b4b4b9cca 0x64595826504c2 0x362c2cb85110a2e 0x3c5a595cb0514ea)) (q (w 0x2db43694b5f960a 0x2d7c53a8d8b0b2e 0x2c1428889311656 0x14ec4a98b128da7) (w 0x206c2de866f04c2 0x2a0c5d08601060a 0x206e78b85971696 0x2ac075814b1349)))))) (q (q (q (q (q (w 0x295c4a981fd03c2 0xc14628830904c2 0x18042ff81750cde 0x2e8458d8b6d0b7a) (w 0x206c00c812516be 0x19cc6c58b050da6 0x165c28885190a2e 0x19cc5f6414b94ea)) (q (w 0x36a44984175853a 0x9fc1248b428bff 0x1b4e0a5829d0ce6 0xb2c21581191231) (w 0x5d40f685190a22 0x36d43698225044e 0x20820a5c14b053a 0x1b4e1038c670456))) (q (q (w 0x144428c814b13a5 0x8bc2f9414b9616 0x236240dc6730bee 0x3aa4a9c6170c36) (w 0x2f4450a4a758232 0x26d2541cc85040a 0x3c5c1a283390492 0x1cc428c814b0a22)) (q (w 0x2c2e30d8d36960b 0x2c2c78b82bd1609 0x52e2cb814b0e62 0x16aa2cbcaff0329) (w 0x168a398c5a3103a 0x12ec2964aff9356 0x43c3e74b059292 0x40c4db48339066)))) (q (q (q (w 0x10e0218adc936f 0x19242c68e8d1ce1 0x175c0334b0b83ea 0x1e8c0e88f229657) (w 0x2dd432988a11687 0x2dd42488f4d132a 0x362a5afcf4d132a 0x222e445896105b2)) (q (w 0x15444b0c9e7090d 0x22fc70a837b0206 0x164c2cc8b8f030e 0x31045e486bb0a6e) (w 0x15b4583831b0646 0x112c5af857d122a 0x142c01d85bd1116 0x27844df888b9576))) (q (q (w 0x184c5a285bd14fe 0x2d7c1b583670076 0x1ce639c852496ef 0x2dde01d8b7719c5) (w 0x134c76883250a15 0x222c4f04b7f86d6 0x184c5af836b1d0e 0xec6718b770b7a)) (q (w 0x245c2df8ee49117 0x40c1bd84850dde 0x374c1fe8bc9117e 0x41c29b85930b32) (w 0xe9c1d084c11c2a 0x2dfc35d888b0942 0x3a1c39285bd122a 0xec3098ce316ee))))) (q (q (q (q (w 0xff65af836b06d2 0x63c79180cf1ba1 0xec285822b06a6 0x14220c7c6671d06) (w 0x13341d7818f06a2 0xda41b384d3074e 0x13061fe8b5f06d6 0x1e9442f81cd0ebd)) (q (w 0x2b945a2488b9bee 0x2aec1d4850b06a2 0x184c74184c113c2 0x199c5af836b0076) (w 0xeb44df43fd87fa 0x2d7c1fe8de50983 0x104c42c43fd8076 0x29fc323466790ce))) (q (q (w 0xff61fe8f1696bf 0x3c5c309853b1139 0x2dfa5bbc03b07fa 0xd9c5a288850dc6) (w 0x16f45058ce2968b 0x2d145ba89f096ff 0x211c48481bf0d76 0x21044f8cb590a36)) (q (w 0x38545bb884d06f6 0xff478b884b0296 0x27c41fe4b778076 0x27c601d8f171096) (w 0x163405b82a11115 0x13443ad8de516ea 0x3b44191846f09a6 0x14ec425814b0ce6)))) (q (q (q (w 0xff478b8613113a 0x213a05bc1f50076 0x2f2469789b70826 0x211c75d8dd305c2) (w 0x22740a58e1509ce 0xec1fe8f170c26 0x2dc35d89f1117e 0x1454280899a93e3)) (q (w 0xff478b80b713e2 0x146c46289b693e3 0x6fc6e989091792 0x385427386bb1d76) (w 0xec1fe889d0296 0x2dd41a98c3e89cf 0x213c42384e709a6 0x2aec475846f0a4e))) (q (q (w 0x19cc5bf89f10a16 0xff478b86131096 0x2422273cb770076 0x19c43cc888f036e) (w 0xc84068883d14f6 0x2dc57988851576 0x16841e7884b0ce6 0x22742cc8ce30a76)) (q (w 0x3c5c27383fd0c26 0x6cc3cc40b78076 0x3c5c28a85011212 0x6ce1fe80b70d76) (w 0x142419382cd1031 0x14ec55d83e701a2 0x20663098ebb05c2 0xebc28486e3031d))))))) (q (q (q (q (q (q (w 0x20642378b5d11c2 0x338c05b81b31d76 0x227427383cf0b32 0x52c4258f170c26) (w 0x30aa05bc03b07fa 0x194c4508b75168a 0xff444e8547016e 0x22845a1803b0c26)) (q (w 0x27320c7c0b70ca6 0x63c0d9c5150a02 0x2de1fe80b70ca6 0x63e29d86e10e61) (w 0x161205bc0b71e2d 0x260c01a43af853e 0x25f457b43fd8c2e 0x46c051803089cf))) (q (q (w 0x166601981508b0b 0x2c2a40cc3fd0e61 0x10f432483ad0b6a 0x154a425ce65123a) (w 0x24d416e4397872e 0x231679186bb03ae 0x16ec55d8a7f15e6 0x268c01d8613123a)) (q (w 0x2c2a475cf17016e 0x142c17086490982 0x39944d185b511d6 0x2dc78b8b4b123a) (w 0x4c7a740b78076 0x1bba260c011001a 0x25fc46446498ff2 0x339441947f99112)))) (q (q (q (w 0x3094241848118fe 0x2dc48248338902 0x1c843a98bc89113 0x153c1378d151626) (w 0xd623a9c8890ade 0x19c418882871dd6 0x22242b7854f1792 0xa1c1dc88be9193)) (q (w 0x1c7c2438d1306f6 0x154c38888e715b2 0xc0c7a780fd0402 0x23243ed810d060a) (w 0x14dc2cd875300ce 0x2fdc3368b8b0686 0x52c70a83e70c36 0x16f42d6854b0cea))) (q (q (w 0x3c8c444856f0896 0x13042218b8b0b26 0x2e2a1dcc54b0b7a 0xee448a853b17ee) (w 0xee62a585bd0982 0x244c1dc8bf70c15 0x16f42a584c10c36 0x252c56843b98b6a)) (q (w 0xc5c3ea454b9a26 0xa7c31043178eda 0x1d4e6d28d348c43 0x5dc15b8077084d) (w 0x1f443e6840919f6 0xa6414e8c96856f 0x23ae1a6899a9193 0x65419d84790df5))))) (q (q (q (q (w 0x39bc21d82fc88f3 0x1bee15e803a85fb 0x2416049803306c5 0x2ce42518a791c85) (w 0x24b427d82e88947 0x95e01e843f04ae 0x38ea174c4d11c81 0x292c63c49358642)) (q (w 0x1dc4bf494b8ade 0x6dc4314983852a 0xab24dbc7cd0f52 0x1d624f8c37b021e) (w 0x292e3a8876112fe 0xa5603d829512fd 0x99457bcce30075 0x14542974b0b84c2))) (q (q (w 0x10e02183e69673 0x5425a1c1070075 0x29925a2c15705c6 0x6dc49c4b778a02) (w 0x6cc28a890716ee 0x24e63308ada920f 0x2dde2a88537020e 0x21946e48b7f8ada)) (q (w 0x14543398a1f0cca 0x13f427c85010a26 0x265428885270a52 0x2dda5c1c03b10c6) (w 0x19943d5856d06f6 0x6dc3cf8995143e 0x144c339803b11ae 0x13f427c85010a22)))) (q (q (q (w 0x2e0c28a85270a52 0x1e825bbc8e7120e 0x14445c18b77036e 0x1e8648388e70a02) (w 0x19946128b7f0f9d 0x13e42808673143e 0x1f14293852909fa 0x14542898d110a22)) (q (w 0x241c3d0803b11ce 0x2b746d18a108ccb 0x269412e8ce30f43 0x13c039898703f2) (w 0x1e823e2c0cd019e 0x7e4585826104b2 0x3c3c11580428f43 0xaf447884de8087))) (q (q (w 0x1e840218b45068e 0x13e4280803b0f8a 0x1f34293852909fa 0x242428a8d110a22) (w 0x9742d340438a2a 0x13c4d58073130e 0x13f428085130ce6 0xcf43e98338809f)) (q (w 0x3c14c80b080e7 0x2d1407d86570016 0x6c0398a6489bf 0x26b419d8a2e8caf) (w 0x9432b831905b2 0x1e6c1ac834309be 0xcee11582870616 0x38c26fc60b0075)))))) (q (q (q (q (q (w 0xb641728025027a 0x149c2888b450632 0x16c4d546578a2a 0x195c0db8c9b1cfe) (w 0x13c067822b0676 0x140428885130ce6 0x1454293852909f2 0x10c33286c50366)) (q (w 0xc6409e404386d6 0x24007801101f6 0x33411582631c7e 0x144428a8043018e) (w 0x14a427e84f90a02 0x137a008c36b0a4e 0xbac4f980ef08be 0x1444008815915ba))) (q (q (w 0x4629384f90a02 0x265446b864f1181 0x460d985110022 0x4428085150319) (w 0x10e43189948023 0x6dc28087a91329 0x63401f8d110086 0x368c01d40438a02)) (q (w 0x4428a8042809f 0x221c028826c8023 0x19cc2de87190486 0x2652021c34b0a26) (w 0x184c55d40518afa 0xcee28a899a8367 0xea008c5010022 0x1a2c23f436b8bfa)))) (q (q (q (w 0xfac3868ad088ff 0xed429b891506f6 0x238c58d85a513b2 0x222412d826104d2) (w 0x295417083b889f3 0x244c27c835303ea 0x229c66188ac8773 0x4433983b889f3)) (q (w 0x162c01d85111c2a 0x193e67d892c8773 0x7046174657831a 0x186432786659e46) (w 0xcec2dd80111346 0x441dc866d0cde 0xee62da833b8076 0x29545848a7b1cb9))) (q (q (w 0xec19d83b90cde 0x242400889a30ce6 0x2a5c40d433b8a2a 0x359410587e88773) (w 0x6ca362c6730a76 0x1c3600889a314fe 0x1aea38cc5151211 0x1c6638c8f23037a)) (q (w 0x1e6e19d801116d9 0x4448e85bb0e19 0x16d458481f68e1b 0x54401e801283ef) (w 0x3c06f826b00e2 0x3d42cb81950336 0x9ae3148a3506da 0x66c566806d0c9d))))) (q (q (q (q (w 0xcec38c80111346 0x14ec3518c228c53 0x3b467985110a26 0x186419d8719159a) (w 0x16aa351c0110cda 0x65c352807100a6 0x14dc4a640539652 0x244c029856f082e)) (q (w 0x30bc2da85bb06f6 0x1a8c45f8889122a 0x144c3398acd01da 0x1e6c1f385ad1c2a) (w 0x19bc336826b0a22 0x268c28a833b0e32 0x302459140538022 0xf5c1ef80c7032e))) (q (q (w 0xf9c029803d0c9e 0x19b413586190f36 0x144400889a30cde 0x14e19d87190a2a) (w 0x242448a82bb1791 0x3594058853714fa 0x16c143829d00ce 0x1b141f080cf018e)) (q (w 0x16ec03684350b16 0x44289867312d2 0xcec28a85111c2a 0x2452135c719007a) (w 0x244a15dc9dd18f2 0x3c8c44489151a2a 0x10242d682bb0e3e 0x268c327892d1612)))) (q (q (q (w 0x1c642888e150022 0xb0215dc58b010e 0x1f543e887cf184a 0x19c0fb82bb0f76) (w 0x8cc09e8cff15ce 0x38c185831d0456 0x54423d815901fa 0x28841b4861901ea)) (q (w 0x19cc01e826b0c9e 0x1c6400889a30a26 0x144470a833b06a2 0x1994484426b8a2a) (w 0x268c1f3826b0a2a 0x14c1a885110022 0x7043a840538676 0x136c42e426b904a))) (q (q (w 0x14e029803a8577 0x3cc33686250c51 0x1c6400881f9069e 0x2dc029433b8676) (w 0x6cc28540538676 0x376c06883388677 0xcb44d18f0f0886 0xcee19d803a81a3)) (q (w 0x2d1c068870d0075 0xf7e02980110a2a 0x3421f0c64f0f0d 0x14c01d834703ee) (w 0xee2221c5150022 0x268c221836d0b82 0x44029834701a2 0x3dfc37443b98a2a)))))))) (q (q (q (q (q (q (w 0x2b9c5c2853b0452 0x63401e844386ce 0x15042d2447b9336 0x243c2258537157e) (w 0x1f4461287cf0f26 0x136e1b683670faa 0x11fe27084e308fd 0xdec48187930e7a)) (q (w 0x6dc4fa87ad0f56 0x87423d84db010e 0xd9c2c585130ce6 0x14544e685110172) (w 0x33c1e986da843b 0x14d4250821d053a 0x266c0c6803d19f6 0xd3401d83df1346))) (q (q (w 0x1454029834701a2 0x19a4307836d0772 0xcc4306421d8022 0x243c22585370b4a) (w 0x110c65a88650f26 0xf467d85350942 0x144c339899b031a 0x1454288885b06da)) (q (w 0xdd45b38dc88663 0x312c57a806687a7 0xcc4433444380ea 0x19a4307821d10d6) (w 0xd3401d83df1346 0x14c008834701a2 0x16ec1dc858b0a2a 0x20841138158843b)))) (q (q (q (w 0x3d042368135063a 0x12340718aa519e6 0x2b3c48d8e110b36 0xcc628885150586) (w 0x25040ab8bc30c15 0x27dc0ba8cbb04fe 0x11ee01e86730492 0x12363e881b70f59)) (q (w 0x18e03181b71425 0x19a26dc6890bc9 0x136c143829308f6 0x24b4204848d00c6) (w 0xcc44cd818d1442 0xf7c4d185ad0cc6 0x3441a683430076 0x14540298011068e))) (q (q (w 0x266a031c21d0772 0x18c58483318cae 0x441a6803b1346 0x18e10e851500a6) (w 0xdd46e4858111f9 0x444d1833088f7 0x136e029834d0a2a 0x3f408782cf1049)) (q (w 0xfa43728699033e 0x266c264892d0812 0x136c1b483d30886 0x216c3df885d02ba) (w 0xee42c5821d00c6 0x19541a3834d01a2 0x268c28885130a2a 0xec1ef80530022))))) (q (q (q (q (w 0x368c2cd8abe80c7 0x10444968776843b 0xfac1f48ce90812 0x874412810f01ee) (w 0x216c005801719e6 0x217428a87bf0a22 0x144c42c87e310c2 0xcc210ec373073a)) (q (w 0xdcc23d821d0ace 0x183c33785bb0886 0x19b430d80d10c32 0x144c28a805300c6) (w 0x144400889a30076 0xcc2068c3df10d6 0xf843b1421d8a2a 0x20cc23f8bde8663))) (q (q (w 0x102429a84a109e6 0x1a9c376871f0bca 0x9cc2b686a90d5a 0x6f419882931256) (w 0x144c33980870382 0x144405c858b0a2a 0x23e42b782b68663 0x1eec3e78293040a)) (q (w 0xcc43ea80c90fa2 0x8dc12480670b36 0x145406885b50b76 0x19bc2d6866d0c32) (w 0x14c1ef803b00c6 0x2e8a064c0111346 0x87406482c30e5e 0x18644d185110b36)))) (q (q (q (w 0x16ec029803b0cda 0x32600880630cde 0x34619c860115d5 0x19b402985130192) (w 0x10c01d801100c6 0x12b43b6401180a6 0xb940b140438faa 0x1d9c44a88ba80a7)) (q (w 0x7240e681d10f16 0x7643b340639186 0x52c66b40c99176 0x42415941638016) (w 0x347c1eb87de843b 0x3814170850a8567 0xade73289bf0366 0x1262198c53b1b99))) (q (q (w 0xd1e0a584570972 0x1dda1cec5030e59 0xee63b5878103a2 0x21b21efc1c90f49) (w 0x8dc4ef85371bce 0x9dc13a85bf0c96 0x1b9436f868d14e6 0x2b1c15343e1840a)) (q (w 0x10242448c6d1ce6 0x18c41f483b510ce 0x2cc13783e107d6 0x174c65942a786f6) (w 0xa9e153875487c3 0x21ac69c85bb1239 0x81420b84270ade 0x2c1c412886713be)))))) (q (q (q (w 0x3c8c32587e110da 0xf84432886300ea 0x217400589cb004e 0x2443aa80a300ce) (w 0x9424e80a5030e 0x29628c849f0052 0x3c8a208c5150d95 0xa9c221c825153a)) (q (w 0x217403380a510b6 0x1d405180911396 0xf8443280250016 0x31b2052c0270052) (w 0x29c28e82a78022 0x64317447b90ba 0x192c436801110be 0x217405287bf08f6))) (q (w 0x1a7c00081da88f7 0x884128867d0cfe 0xbe417b827505a2 0x1a4c34a89810d56) (w 0x1833e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1271278598901032512801123259302139736556224526),(3,14647012050793696149510),(6,1026919682631073927),(8,16980386015),(9,1026919682631073939),(10,657604719695413264),(12,123160269013145),(13,1026919682966642856),(26,1121530463943147702),(28,824251650810216583),(29,242),(32,954875282531164297),(33,9150296712869919252510),(34,72846562074686396581355654),(35,53198934853679317580349574),(38,76473450493250894112080052),(39,103366643867818),(40,76473745618639724729868509),(41,139102986379445),(46,1094478076094898315),(49,9335169516058465280029),(51,1425454),(57,6936818038314202529935),(59,927828394320977935),(65,1094477526070411403),(79,1139547609419595854),(82,1094462130223112256),(87,132506319167658),(91,2039994),(92,1753174),(94,1818831),(95,8892357587953001930905),(100,1117015862554853441),(104,74055672573431839012118698),(105,3813882065134531181969828853543102339344777250),(106,2312420019852856447709170228224006),(108,7969822195093903450262),(114,124258371461295),(120,1103501218134016168),(123,101250895091998261088796686),(125,65289816381322892860866696),(130,15827770333838539612174),(131,1099011914909532372),(133,1396214294466838550),(134,116010826260627),(137,7969745625102869921927),(147,1035949972367917153),(149,69521425950597086451187859),(155,963870386419859607),(156,963870386017198219),(157,9335146994218279608473),(160,1121523865060974759),(162,123159128014926),(163,534850550051491072194787803270),(164,7969682571958972121223),(165,16309280983),(166,557135888647129120346935074961),(174,6973427756248078737435),(176,557140121031213908621675118728),(177,8966153565948462940307),(186,1004398935513636999),(187,1026944424327389391),(188,8818381424185501204626),(191,12550856883),(194,1085494517749383337),(195,133605495595214),(198,10604478608),(199,75264598460614208371900596),(216,103366643671179),(217,1139547611231617193),(218,138553498501151),(229,564568062428483459448483168406),(231,136354475524216),(234,15033630864),(237,1342104577746755594),(238,1071969424813433002),(239,23757471843),(240,91819019944070),(241,94018043199622),(242,98416089710726),(243,124804368777350),(244,1121528812863299737),(245,14905419600110310195234),(246,92918531571846),(247,95117554827398),(248,99515601338502),(251,9335147008512736460969),(254,14027415695),(255,136355885326525),(269,71939609680754869359984774),(270,11437373171306787553299),(271,1035927981128999046),(284,1121529912375025817),(286,8892118868581690892434),(288,91282754745888277596069930),(295,837765199746654346),(299,4888650042855825958775625486639249),(309,100065222246431),(317,1094496767792570446),(324,72846599103277035196334214),(326,1026944424931295389),(327,13577348635934796931113),(330,279805581928444819058503049233),(339,123710024147008),(340,131953543487662),(341,76171182090813143950934188),(342,31435871654542306642878486),(345,1121528813870227632),(346,100957481194278136622710854),(347,9335174031209676865708),(349,9664413727),(352,299615645461810701747874029590),(355,1094498968694907027),(356,837769598330101906),(357,15033680024),(358,9187564033328226427053),(359,972878136168620182),(361,2312442301262406305528384630046738),(362,139104395927753),(365,133604757184693),(366,123157785804858),(372,1121520016166166673),(374,8412719699296049758367),(382,9187505493132354756753),(395,9150296712868308394014),(405,5030609577711838081359729759944854),(408,133606166192275),(411,1139513522008613021),(413,9335174022963070927020),(419,1094492921246458006),(433,6494033123002691993736),(434,62476231120297846563851675032787419202),(437,115),(439,1117025214175879373),(443,134702725243055),(446,465523393786755840861655188370248951742470),(452,72846562331426214521733296),(453,1040450275608486038),(459,31435871780642546117820438),(460,569519823360496332880223518854),(462,1139544310683238557),(466,1121528813870399654),(471,1121528812326477993),(475,74962367014717751138296006),(476,123155772538904),(477,1139531665762640029),(479,15973752991),(483,13245271208861257801798),(485,118209849516191),(488,130857051988138),(489,5030639293108668816011464708513856),(490,963870386419859479),(495,1008892084880941081),(496,133606166544550),(499,8966144558197707735208),(503,8781668105863780753577),(504,8265132239754842243211),(506,9335079445721628532881),(510,136905506963637),(511,936862535504150670),(512,1085490119501545617),(513,589331095967368390921541992590),(517,15369765022),(518,1008889887535603799),(519,113643491678320666228826199),(520,1004403332888395823),(526,1080987069696835665),(527,2028478670243140771177216585777168),(528,8412728726838752960665),(529,9187577545776241746090),(530,76170444040882567483965588),(531,34155991687194967395319822),(532,1121528814205788361),(533,15033680028),(534,1085495618469372113),(539,8117274542246364078220),(542,1139547609688113333),(545,1094465978982989878),(547,9298240001319963680907),(550,8523395679932774531207),(551,1085492319867273425),(552,73752739939530917873901651),(554,999917329071677587),(561,138553498271835),(570,31131869222130632009891854),(572,606657117106733183116873253016),(573,8966122040197087551552),(574,1008906382692851766),(582,1080950782457413697),(583,133605830926517),(584,123157785837626),(587,67103352950441143818174599),(589,1004415978682286248),(593,8412728729587934273681),(599,5111773884190569833873038038614170),(600,828762948696744074),(601,1117015867252736089),(603,8707881138914925691054),(608,1026922981702860968),(623,16376283314),(627,129661463581753731118129226),(628,8892357587953002447060),(629,16174932127),(630,1585388578895831128),(631,626472924513693461712236642456),(632,1085470326346080422),(634,900812294585450633),(635,999913480378261643),(636,886440030015159618383001608271),(646,8228180197664971964550),(647,26297162157915291007500302),(655,8486326530506415587471),(656,9003105606937009922230),(668,968391031765778567),(670,126458870874214),(671,126454441574502),(673,129757540212911),(674,8892402629997194133673),(676,1544765462204956694),(677,36574175493948582075613232),(682,31435871654537908059422734),(686,128106460790951),(688,71939646596776410226499790),(690,72846304045474638944657577),(691,1094478076094685318),(692,70125667467947568205463687),(696,1094504467327066318),(697,1657439569421598768),(698,109962371203209),(700,9003105606937009897652),(706,59848285179034902077702279),(709,131956496654414),(710,1080992019110232232),(711,74961998034774438123348116),(712,1117024664621220008),(714,1026944423991386257),(715,66497856892332722047058066),(716,7969682573058819367047),(727,7969822201690302128264),(728,716156463526002742),(729,1139543212044165293),(735,108202661326189092844003375),(738,75264524673627467636146349),(740,1135039063399170220),(748,113260302106702),(752,131951596798049),(756,71939498824640145560690827),(757,9298176929481482412186),(759,8892272006913349509262),(767,15033909406),(769,614091710547467136104570093720),(776,108202698242195238399959087),(783,1071986468854571214),(784,8892335047412259610793),(787,1094475326912929942),(789,1135041812513849524),(790,1135043461982617780),(792,12322933991431280402446),(798,1121499123834757255),(799,73450139590326567721721994),(804,12655011432248984223814),(808,623996742166720263963106812087),(812,1094477526070411414),(813,1008925627905581208),(815,7627097172625338603273428251639856),(819,1080977166776803392),(824,71939572589096243238879400),(827,14351864145614343323654),(828,8486502190685306863755),(829,14499438098204019736582),(830,14315123789751604543522),(831,2312442300355490579888528234397714),(832,122406174417886809864421391),(833,72846304045479586747023535),(834,123617129618052973334986786),(835,31435871731116696058249230),(837,3514655),(838,3547439),(840,113643491624268673533354039),(843,5111756551216299013700069774164103),(844,3547423),(845,86871619936321),(846,1013413282802032797),(847,3186987),(848,999901932285010067),(851,3383599),(855,8486344547653704138899),(856,1121520014622711961),(857,1080992019110232231),(858,14315123807345938333762),(859,119311374639259),(860,102264782675992),(861,12483493912),(864,3547447),(865,80273610948675),(868,1121523865665069209),(870,3547457),(871,999917878962176135),(872,98967590600794),(873,1094477526070583465),(874,72846377850447738093035690),(875,55497297287835200326191574136708972610),(877,129755929600175),(878,11437373169657520209951),(880,9187550532427432263849),(881,1139547611231264925),(883,8965964399368870273158),(884,923349533773119624),(885,74961702850856957110714520),(886,3449175),(888,8781690634856899731625),(890,711649014735487006),(893,12550840499),(894,74962293209726508034818248),(895,9298253519815964197066),(896,1085470876840091821),(897,1035908187906162790),(898,66800826086393288456257672),(901,133606166577325),(903,73450766964295201241653423),(906,9298122867041077305433),(907,1139544311555645621),(909,1950157048700657686),(910,1080944184179867760),(913,614090803816416130059610947782),(914,1892574),(916,8117274542246028517515),(917,842273747780231325),(920,1071980969685581992),(921,702641815480746012),(923,8781587041620981964945),(924,106394327247843223807918159),(928,1116972981198831736),(929,8523350641186648252554),(930,102265185378362),(932,9187523502580377649304),(934,122408203798455938494070850),(935,1035914782559445009),(937,73450729886136926427529366),(941,67708074123674889355853998),(942,12617969311017995788313),(946,842273747041968275),(951,8892402627796626956433),(952,1022419930287661190),(954,837755302798958650),(958,121510397894811),(964,1139513521471742109),(967,72846562295392470304424112),(968,56826155056903920744022156),(970,12322785372643577421855),(979,1085463729074946190),(983,9335079446271116304584),(987,9335137993064527020204),(988,1080981022584717456),(993,102816686727334),(997,1071953480082833547),(1004,1085492869623152855),(1005,101167352135815),(1006,549700389434255049740580765750),(1008,1094477526070321287),(1010,80273610948672),(1012,5030631862748276263157399928823974),(1013,927821796849270862),(1014,1139540462124204220),(1016,12618009843414642122777),(1018,1008886590141939808),(1019,1071952930192629902),(1020,39881505337821465389931389586980069390),(1021,1026919683100868776),(1022,8117531279864274157646),(1023,7896026205551422775430),(1024,9150593986187239162008),(1025,1135006073687965820),(1026,113811198828691),(1027,8781668103664690380938),(1030,8965964399369407094918),(1031,1094498968627798197),(1032,72540862307588775084417062),(1034,1139543211977195721),(1035,1139543212178243760),(1036,9187573054273859698856),(1038,130304208887976),(1039,1121528813870252205),(1041,1116994974383554617),(1044,5132046385739734056614862401945740),(1045,124257364730029),(1046,108203325476538537428508710),(1051,1094506113641406611),(1052,136351656902713),(1057,8265105217604838694970),(1058,66498631664601462463430801),(1060,8486322008206566809616),(1061,1139547611231649973),(1064,1071980969685639307),(1066,1026919682631073959),(1076,15235530923),(1090,76473745663674070125183129),(1091,9335056917276185206957),(1092,1523832),(1093,15033663632),(1095,122607224742041),(1098,9335079445722031136913),(1099,1040445325121503367),(1100,1139540460647653546),(1101,133606233923750),(1102,1099011914909606109),(1109,102816149790862),(1113,123709823721631),(1116,68916926097749931902288020),(1119,13825949774),(1122,15033909400),(1124,6641625099887354978334),(1126,102816283877515),(1127,1044962122311000233),(1129,16913399920),(1130,138555110080632),(1133,95665095319569),(1134,95667176218673),(1135,12322934001327489499206),(1136,125359158403281),(1138,71939646596776408078729384),(1139,3383655),(1140,76473745663680668939780263),(1141,1139514622124212376),(1142,139104597319885),(1143,9150621011627119288416),(1145,999912930488230030),(1146,3449209),(1147,73450656103665879947215002),(1149,299616552525258935523852427281),(1150,133606233923782),(1151,1026940026482163865),(1152,999917328266371207),(1154,53199193202678539496857735),(1156,12483543070),(1157,36573843362457421347078166),(1158,3088743),(1160,131953878499419),(1161,16107651184),(1162,15436562534),(1163,3481959),(1164,6789108968389319221384),(1165,100617260703894),(1166,1139547611231781084),(1167,614091710252490383104824172712),(1168,3023183),(1169,1026937277300465809),(1170,102816082608270),(1171,11142297321521979711530),(1172,8781690634856765464745),(1175,1094478076094701715),(1176,15033909344),(1177,1013431976714764369),(1178,1121530462734835865),(1179,999899733261688967),(1180,76473598067202383941320908),(1181,11437373169657520111641),(1182,68916963040788673358667911),(1183,103366643826863),(1184,1094477525801844870),(1185,589328374445270574476238848157),(1186,11437526296992653131814),(1187,1085497266461343889),(1188,74962293218737005958660296),(1189,299615645461887276137289482254),(1191,36574286196933771651383344),(1192,36574175493949131160223792),(1193,1103515511516266616),(1194,1085498365905854637),(1195,68010010295535138147336257),(1196,139104596893867),(1197,139104396050640),(1198,968374535870103697),(1199,75264561580639609218130096),(1200,1616840100485316630),(1201,8486502173640662179987),(1202,851266649557827642),(1203,132506252411087),(1204,9335169526510873321641),(1205,8412728725739240865937),(1206,1139543212044173516),(1207,71939572589095693147291782),(1208,73450766941766754522996874),(1209,131956429013104),(1210,3514721),(1211,10469466140),(1212,3481935),(1213,9335137994166656286936),(1214,3514703),(1215,255041945181199821217651351566),(1216,3449143),(1217,280418925516716834490079512580680231280657),(1218,767579650770084912868771586086),(1220,8264992611671437213754),(1221,707150362641645626),(1222,1134987379708313724),(1223,6862904954082770862138),(1224,9335079445721561817292),(1225,1139536065151492249),(1226,1139536065151606984),(1227,8892357563210836279438),(1228,131951999713392),(1229,10604478616),(1230,1396217593001721878),(1231,19647258430258388293517334),(1232,1544765462205054998),(1233,16980418780),(1234,936852637952909448),(1235,3383639),(1236,3088727),(1237,121509860958346),(1239,71939498793112199188775054),(1240,819735405792378934),(1241,26599578134329822517215302),(1242,123160269013150),(1243,15369224348),(1244,9187573042176412975271),(1245,1117015865104793657),(1246,999912929280385163),(1247,1139547611231617208),(1248,1139534414742806685),(1249,16309330098),(1250,103366643826827),(1251,85772108693569),(1252,999901933560127627),(1253,716152614697943104),(1254,10604478554),(1255,36574175471421784959795225),(1256,1071959527463968934),(1257,15033680016),(1258,14899863727),(1259,138554573168781),(1260,133606502359210),(1261,15973753039),(1263,131951059410991),(1264,1139547611231748312),(1265,68010268662564698605879360),(1266,1085494517078286505),(1267,2941271),(1268,279805884750272098667825020966),(1269,1139535512979595432),(1270,13208413754460270542886),(1271,76473708765682324488224968),(1272,257522661221303457866307723295),(1274,136349911810079),(1275,8781492448984833335435),(1276,1013428127551529110),(1277,1035923583082487942),(1278,74962293218737005958398120),(1279,968361341193633816),(1280,842274297670213779),(1281,1085498366644265136),(1282,3481969),(1283,9298001285247925452954),(1284,8929066404872709161106),(1285,130855441244333),(1286,1135039063399211180),(1287,1080987070167130256),(1288,136351858475181),(1289,1116992773749678110),(1290,1035927975893524519),(1291,103366643761203),(1292,16175055023),(1293,65289669010057027776749704),(1294,102816753819802),(1296,1026944424662892697),(1297,1693488165703065656),(1298,6862832853051513225232),(1299,9335151504415446753448),(1300,9335151509363786260680),(1301,55617229232785142051913864),(1302,6973684503214254375056),(1304,71939277558301695017074823),(1305,136349642858551),(1307,11806425149670160793647),(1308,13872496542762075086873),(1309,13208332681418425950255),(1310,113810125013127),(1311,1085497268072161425),(1312,130857051578507),(1313,102816485187731),(1314,596759038729692485308101558416),(1315,130857051480203),(1316,133606166577322),(1317,38219483505848382429570116017480400910),(1318,999917325447733383),(1319,139104597450972),(1320,14430101679),(1321,1818799),(1323,1071960626908471438),(1324,1071952929991499918),(1325,8265078190510791786527),(1326,8264857502583775559738),(1327,102815948316811),(1328,1085491220020134095),(1329,1085463728873529489),(1331,3023191),(1332,132505044361386),(1333,8892402627248079364297),(1334,8191106557286322126983),(1335,69521425950599287017750662),(1336,1013397337668722827),(1337,3449191),(1338,64987511238522682488291475),(1339,114912791191707),(1340,1026944424662982860),(1342,100616656593031),(1343,1121521666642092236),(1344,616567590700032066022272319662),(1345,1135033562148757543),(1346,8781713143510596927626),(1347,8965964399369407144070),(1348,9298280542513307254996),(1349,9187577558973267247304),(1350,8486326530506415587462),(1351,1008903635055517854),(1352,132506319446221),(1353,1121520017039089872),(1354,76171182144857988545478828),(1355,1085492869623087313),(1356,999886538786611339),(1357,1042418959786412277015595376678),(1358,1094477526070509718),(1359,941344690761965702),(1360,5030631860934739919246071394664592),(1361,134702725243050),(1362,1094477526070542490),(1363,123709958095049),(1364,139104060383445),(1365,76473708761184222754242733),(1366,932325396946477086),(1367,1040450275608510671),(1368,932341341542989959),(1369,1085492868750647441),(1370,133605831188693),(1371,1013412731167121555),(1372,1085494515534741673),(1373,136905573990569),(1374,76171182090813143749353642),(1375,1094498968359362743),(1376,124258706907275),(1377,134156727935186),(1378,66498779342142890883367052),(1379,139104395853993),(1380,8597119583838369095820),(1381,569514986882342018429739950214),(1383,1099011914909311159),(1384,13208413754460270772294),(1385,1013406134097330321),(1386,131402311057547),(1387,15680241426590985625647),(1388,3514711),(1389,1071986468854546636),(1391,7896134317234737184967),(1392,716157013214765195),(1393,133605831123122),(1394,9335174022963675250896),(1395,8966162581944348033224),(1396,1121521666105204940),(1398,1139544312226742453),(1399,1139534415682732189),(1400,138548935098399),(1401,1121521666105114777),(1402,102816082632846),(1403,139104932954300),(1404,6789090952341408063623),(1405,95664021553177),(1406,968376734893449369),(1407,8781713152857452691594),(1408,16175128798),(1409,1040455770481967273),(1410,41210956519377665922304170012649906384),(1411,1974494),(1412,1139544312227045589),(1414,71939572589096243238903976),(1415,569519823286596754498462802088),(1416,623996742240588306150480822446),(1417,8486331036855090659496),(1418,100617193595030),(1419,1121529911972389045),(1420,8375664084311025746090),(1422,100949475338882491699814470),(1423,1040432681274704047),(1424,124259780894861),(1425,837756402512576655),(1426,8117337594290481823883),(1427,8781690634858376061063),(1428,8781668094866718154898),(1429,1957934),(1430,9187573055923462873301),(1431,118208171548814),(1432,911191878703055561616668893287),(1433,1022417731398590602),(1434,7933036814230610911367),(1435,1017935575536754827),(1436,123709823844511),(1437,9335169526510806311126),(1438,1094475876803010707),(1439,8597223194669492920498),(1440,927828394523099279),(1441,134155586945236),(1442,972877035583225992),(1444,1139544860908806301),(1445,1139547611231649965),(1446,1085470326144606353),(1447,5132051337498636936644635561001099),(1448,8412557569709195894923),(1449,1008893187748610182),(1450,113810125037703),(1451,122056462155799),(1452,1843407),(1453,139104395952309),(1454,1026942225639629000),(1455,9187523509180333392056),(1456,1052317043181588912955169054823),(1457,66498742345067553988214924),(1458,1071986468854669517),(1459,74962367014717751138255046),(1460,1121529912375042229),(1461,9335156016812308357286),(1463,1121523865061089449),(1464,9187505493132288057501),(1465,972895731106177177),(1466,1139536064882999453),(1468,1085491220154228889),(1469,7969817691493336531089),(1470,1085498367919333552),(1472,76171477315283916290687186),(1474,133606502359242),(1475,819754099772031030),(1476,1139544311555875029),(1477,1139544311555596466),(1478,797232803033186448),(1481,1121520016703463627),(1483,1071983720075436198),(1484,1135043461982617789),(1485,1121529913046376658),(1486,1139543212178481356),(1488,139104597278893),(1489,1094478076094898330),(1490,1121529911972421813),(1492,1117015867454570701),(1493,900812295659192457),(1494,851282596369686674),(1495,1094477525197996179),(1497,1121523315305160857),(1500,842269348726972551),(1501,999899733261754510),(1503,1040428282691272873),(1506,15101255855),(1507,16912924726),(1508,12483739702),(1510,6715331001493094449206),(1511,1013428126947156118),(1512,138550679658550),(1513,102816284008602),(1516,824252750724522122),(1517,100066027552785),(1520,851283146058317978),(1521,102816485294234),(1522,1013431976714690705),(1524,100062068129817),(1525,133605831155925),(1528,133606166700245),(1530,119311374639250),(1532,100062068129809),(1534,1013412731167154318),(1535,1017936125158047882),(1536,1094478076094660755),(1537,36573843430029008950460454),(1539,36574175471422335722389542),(1540,990895282651816076),(1542,1121529913046163637),(1543,999886538719502471),(1546,66498447057536491931697290),(1547,9335169526511208620205),(1549,4827785482278861670450123736801302),(1551,139104396050608),(1552,98416425255046),(1553,8966135548799832473746),(1555,8781438389294415822982),(1556,968361341193633882),(1557,10201342042),(1558,1116954837042126938),(1559,12483428368),(1560,554664238849610735929219137632),(1561,76171182144855239497711786),(1562,118210050646163),(1563,113811735699591),(1564,1040455773166624934),(1565,16912728094),(1568,1139547611231699126),(1569,1094498966211584147),(1570,121509793718447),(1571,188030850195478),(1572,127004197142558),(1574,1071983720074961031),(1575,8523395679932774949014),(1577,8486511180284925698087),(1580,810742502202212376),(1582,139101979648157),(1583,76171182144864037201485994),(1584,9335174031210079281335),(1588,711647911263723535),(1589,999901932285042838),(1590,16912179264),(1591,2064448),(1592,16913268832),(1594,16913121358),(1596,12322888959833724805134),(1597,13577312602188029493265),(1598,8486434611399444652182),(1599,12617969311018801094687),(1600,1024064),(1601,138553900974171),(1602,16913317990),(1603,138552290271310),(1604,9298276039463032750258),(1605,999895335215243399),(1606,55012618834602977764950150),(1610,8781496958631842013357),(1613,98967590600768),(1615,824256600088977543),(1616,9298276039463032791218),(1617,788217355763310656),(1621,9298167937122211668057),(1622,842260551895662656),(1624,71939609680763667063554182),(1632,121510397894802),(1634,7969898747490334834823),(1635,1139541562776576173),(1636,139103388950701),(1638,1139532764066078877),(1639,123705729663118),(1640,72846562326920966499369136),(1642,999917325447831699),(1644,788217355763310689),(1647,9150666047630171045977),(1651,53199082445646305766228104),(1656,138553498779772),(1657,1013432525933666450),(1658,8781690634856295686279),(1659,6457072074813548388382),(1660,788223404620783751),(1661,1026944424327389329),(1663,1071953480082710663),(1664,1004399485672153223),(1668,114912791191690),(1673,13577348635934797389872),(1674,111225640025577860217970735),(1675,8892141388778314014750),(1676,134705611301043),(1677,7969898747490334834833),(1679,1121528814205984944),(1680,1071984816164249742),(1681,139104395796656),(1683,74962293209714411527602344),(1684,84672194363526),(1686,596757225045819669482001039536),(1687,139104597450940),(1690,73450729886136376067539078),(1693,131957033476281),(1695,133606166700233),(1697,1121529913381609641),(1698,6936818041062713122950),(1699,15503966383),(1700,5030631864864080928426838770172072),(1701,614090803558139179633424572587),(1702,7896161342680993431751),(1704,15973785806),(1706,9298194954321929101383),(1707,999899733261787283),(1708,1094475325906346131),(1709,85768417050649),(1710,74962256325246109491724454),(1711,9298276032309361516649),(1713,999899733261762713),(1714,8781713152855103619244),(1716,842260551895662689),(1719,999895335215218833),(1720,9298240007917234651306),(1722,1116991675178483832),(1725,113260302041166),(1726,8892402627797902033067),(1727,15973753047),(1729,123159128031310),(1733,124806650757288),(1738,9187451429043555442858),(1739,103366643810479),(1741,711649014735487073),(1743,842260002139848801),(1745,1094478076094898346),(1746,1094477526137757831),(1747,68915671629080378624761991),(1748,12483543137),(1752,136903225057464),(1758,9298240007917234692266),(1759,9150427321111833264248),(1760,9335137993064728445102),(1761,1040432681274720431),(1764,1035945575864393792),(1766,133605830647955),(1767,4464580488031405129753),(1768,123155504037953),(1769,1121521114201645228),(1770,810742502201761823),(1771,824254950418882710),(1772,846779546028318867),(1773,1026919682631098536),(1774,927840490828922958),(1776,1085489569879695499),(1778,1139547611231748280),(1779,139104396001450),(1781,1008905284121591904),(1783,66498447197157976588845200),(1784,12322780866295170981919),(1786,11437373169657520111647),(1788,1094478076094898349),(1792,138553498779739),(1794,16711983320),(1795,1080965627274182828),(1799,1035914785915191361),(1800,1099011913835569335),(1801,1116988926331912283),(1802,14362820694),(1804,7637740263871517638790),(1808,1040432681274515591),(1810,1094498968694874259),(1811,614090803816416128956676489358),(1812,7969952822571901829256),(1813,932347937874485393),(1815,9150409306712719835270),(1819,71939609680763667063554191),(1820,999886538987937931),(1821,1121530462734844057),(1826,8412728729588001382545),(1827,8412728729584041926801),(1829,8855279415932480438384),(1830,716158662683549838),(1831,1094498968627724434),(1832,963885233048445062),(1834,5387097863744825860121),(1836,1013397337601589383),(1839,102815814008966),(1843,1139543209292456105),(1845,999917878961627271),(1846,6510297119),(1847,9187505493132355174557),(1848,1139547611231740086),(1849,139104395854000),(1851,123159127916622),(1853,9664471130),(1854,73451025232216983602512006),(1855,130855441146029),(1857,139104060121269),(1858,10603995226),(1861,1139544311555612853),(1862,1139544311891157173),(1867,7969817698090674757768),(1868,85772108251201),(1869,16913465464),(1871,1139544308938367149),(1872,16912613392),(1874,67708074110142646372671631),(1876,188022327369750),(1878,1121529912039489715),(1883,1049431081818857606),(1884,10201571352),(1885,75264635291046463315312792),(1886,9187573055923462799541),(1887,15033679962),(1888,1085466478122246234),(1891,8781492448434943303822),(1892,16912678936),(1893,132506319282349),(1894,138554706690072),(1895,8781474434036165386382),(1899,9335174031210079502548),(1903,8892402596457726746766),(1904,7969961800084342595720),(1910,1062972121499000971),(1911,79170877530141),(1912,1139540460647669941),(1913,9150404794861318774800),(1927,68915671611059932532818076),(1929,68915671624570731414888598),(1931,2064570),(1937,1523776),(1944,1085481323140030609),(1948,73450139590326567721648266),(1951,9335043388333347782801),(1956,1103507265045233832),(1958,1876154),(1959,102264380407942),(1963,534850550051423518200243028102),(1965,8117526745474831425676),(1966,6789217056979600720008),(1967,9335043392731394293913),(1970,6493961058811382947976),(1974,8264983604474263158880),(1977,1139544861378576555),(1988,9335151513211137130667)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbdc0cf82d101a9 0x1aa435689810d16 0x356102827708ea 0x8dc0ad815d0679) (w 0x81406a800102bb 0x192c3f08825021e 0x17f403a8f230ca6 0x5c3f1885710c2)) (q (w 0x216c42e80a50f7e 0x9c01483e110ca 0x1394287400180ce 0x11ec52980008443) (w 0x67a128cbc50003 0x192c34580d502ba 0xbdc35f8f230ca6 0x215c1028a3301fe))) (q (q (w 0x19c221877710ba 0x5c2fe807504a2 0x2f3c05287bf10ca 0x52c012849d097a) (w 0x9c01483e10002 0x23fc1dd8c6c802f 0x2174431842b0596 0x5c0a58025093a)) (q (w 0x40c380a50052 0x2544e940019e46 0x605280170002 0x19d200bc94117a5) (w 0x2d2c15b40298296 0x16d45b2896c814b 0x52c01d40d58b96 0x26fc53f8eba81ff)))) (q (q (q (w 0x3ada0aec613110a 0x105c4c14251846a 0x1d544338865104a 0x1f3c4bf87ba856f) (w 0x1eea168c1c1082e 0x34fc1b9426b84d6 0xcc08942f997e2 0xeee61b82ca8227)) (q (w 0x542221c27b0075 0xf8c221446788ce 0x11ee61b89d288eb 0xea23fc2bb0f8d) (w 0x144c23d448987c2 0x641dd447588ea 0x127e1f1827b0a26 0x12e63c581bd0fa9))) (q (q (w 0x2ee224fc49f0075 0x11d623a849f0426 0xea24fcda50075 0x11d405b44db959e) (w 0x13960128a3089c7 0x24f449186e91669 0xcc04a838d0a2e 0x14e428b89370816)) (q (w 0xc647ae438d8242 0x544237884489e7 0x984063892301ea 0x1352285c36300d6) (w 0x2dec01880f50706 0x142c006820d0072 0x30dc215840b09e6 0x11ec04a8033071a))))) (q (q (q (q (w 0x119a01cc12109c6 0xe41dd438388da 0x38c32c403996b2 0x2afc727838d81ce) (w 0x295c4d743bb8586 0x1abc48d80e705b6 0x16843b283411b46 0xe41e083f903ce)) (q (w 0xeec29d89c30ce6 0xb0c1f1827b0296 0x924505833888cf 0xb94357891b1e1e) (w 0x19cc31f80df02d6 0xeec29d82c31386 0xb2a06fc00f0296 0x384406f8659022e))) (q (q (w 0x9ec23385130a36 0x34d206fc38d07c6 0x17bc2e441cb8396 0x117c1b4836d0732) (w 0x1b4c5a78d8b05b6 0x5b402b81cb0a1a 0x3bb4126808304d2 0x119c06f81e7138a)) (q (w 0x52c4e183bb0a76 0xf8c13d82c30a36 0x3dca041c03b0072 0x4c745861b05c2) (w 0x8fc1848305040e 0x20c78b82c51386 0x2d64195867481bf 0x20c05b8039151a)))) (q (q (q (w 0x93c0f981f90baa 0xec04182c501be 0x4a06fc03903c6 0x146c6d441cb9236) (w 0xe45ac8931024e 0x9ee29d82078106 0x169474585bd0395 0x270c2ea8f1704f6)) (q (w 0x20c06f8f4f058a 0x26d206fc03b0072 0x1aea0e5c51b0a26 0x120411a84ad02aa) (w 0x83c37889a71136 0x19e438f844b08da 0x2fac2f286071c2a 0x10241ba86191712))) (q (q (w 0x72c59b84070806 0x16b42da89130526 0x291c2d1873100ce 0x3c8c4448e8b1582) (w 0xec0418f171e9a 0x37e06f83c10baa 0x5560938b591261 0xec06f853b0072)) (q (w 0x144c2ff40df8106 0x20c06f851b0397 0x146c04181ca81bf 0x178c53384868397) (w 0x19c30382930896 0xdd45b5856d1c2a 0xf8444d8c39163e 0x130410786f11252)))))) (q (q (q (q (q (w 0x37c07e853b1d1a 0x175401d8f4d1e46 0x16d448985bd0b5a 0xe40aa80831e2e) (w 0x310a0aac1cb0106 0x2e141e08f4f1842 0xec0aa82070a76 0xe606f80830072)) (q (w 0x20e00480a11595 0x1444702896b0a65 0x55632589cc81bf 0x6de3f281b70e65) (w 0x389a0e5c0111129 0x3572103cc4d042e 0x164213dc5630466 0x1392195c3b1046a))) (q (q (w 0x28740a9438d8862 0xe6607380dd140e 0xe6407580ef140d 0xe6662f85a481df) (w 0x14ba1d8c82b1ae1 0x182a201c5310842 0x6a2210cbad03fe 0x2f82233c1670116)) (q (w 0x91e6a285e9048e 0xe9642a8d8b0749 0x335223dc2b91c9d 0x248463d44c18a32) (w 0x1e046e788ba89c7 0xd346d1450b905e 0x9242eb83b08a1b 0x99c56485fa8763)))) (q (q (q (w 0x1e3c298426784d2 0xdec25384848a1f 0xac01289248a2f 0x150618a82f68a73) (w 0xc122b1c4ad0eb9 0x15ec6be45a58642 0xa7c33985651572 0x16ae1308b188acb)) (q (w 0x33ea2e0c5ed0da9 0x16ac19c45ef8c2a 0x176c10a827f1b86 0x138e27186308b57) (w 0x1dea312c5d31cf9 0x2cc4298462996b2 0x1dcc1028a9b0e42 0x18be3bb878b0ade))) (q (q (w 0x18dc39d8b610a61 0x7043a346318ade 0x14c41e58cfb0eda 0x19c31786310616) (w 0x29e4250851114a6 0x12f43c584b50f06 0x1ddc31483e3030e 0x27bc76643cb8f0a)) (q (w 0x12d425d83cb0f06 0x16dc58243cb897a 0x1e1c2e58a9706de 0x29e425e85110796) (w 0xea1e5c4b50f06 0x174c6bf44bb8ae2 0x260408543cb8796 0x42e13a86a90682))))) (q (q (q (q (w 0x27822b8ca491411 0x14ba028c0a500a2 0x2d640c346298a02 0xf2c297462f8076) (w 0x1f0a1e5c5110c5e 0x2aa426c462f842a 0x231226cc5b505aa 0x2bfa318c1a702d2)) (q (w 0xaf423c8d190cc2 0xd343c48f8907c2 0x19cc764803b066e 0x684004851b0a32) (w 0x231434d802d0056 0x24431887810772 0x1e0434d8dd10772 0x250409c8ae0857b))) (q (q (w 0x159a09cc341154a 0x2314764803b069a 0x3b2215ec2bd0772 0x1e0434d88c5199a) (w 0x1cda15ec2bd0772 0xee6491837306fe 0x1dda1f0cc410075 0x15bc2854567857a)) (q (w 0x22ec62988b5116e 0x1aa4376837c8a17 0x1d8c03d87f88c63 0x3d2203dc3e3106a) (w 0x183401d464f8a9a 0x19964a9803a8caf 0x19e62fb8b7d0fd9 0x36f2344c0110ce9)))) (q (q (q (w 0x14ec2c6468b8a76 0x1a560c3891c8d27 0xea14ac4170529 0x12e4435469b975e) (w 0x21ac0e087668973 0x1a960e0886a8d47 0x1f54142808d0d45 0x1a8e4618be30bd2)) (q (w 0x2f8c2f481c10fa9 0x88c4fb87671186 0x1a8c5528009043e 0x35d2351c5d710d6) (w 0x7041a4876719f2 0xcf45f1886b13ea 0x19cc53646ab8faa 0x28c1308a5704fa))) (q (q (w 0x296433981ac84fb 0x1aac051827d1aea 0x2f8c19e86a31282 0x35d213ec03b0682) (w 0x1a8e5f1833d0696 0x2352355c9f50fa9 0x17ac124827d0a76 0x9245f186a31aea)) (q (w 0x1a8e44d803a8bd7 0x9f45df820b045e 0x1f5213ec2490bd6 0x36fa2f5c7670d4a) (w 0x5ac35546a58146 0x15c2f580930e82 0xea2f5c27d0d4a 0x3af41d2416382c6))))))) (q (q (q (q (q (q (w 0x55457843a5903e 0x6344cd89b70396 0x72c61d41558856 0x10ac0c6899b136e) (w 0x8cc0ac415582aa 0x1002119c32b0b22 0x4461d44018542 0xdb42f68ada8d4b)) (q (w 0x226c756845f040e 0x33d410b8e4f1846 0x14ec0a586730016 0x2b6c2f68c8c840f) (w 0xdb41258a470e46 0xafc08381f106d2 0x19cc6a8891f05be 0x18942ae820b0a76))) (q (q (w 0x8fc55e455d8296 0x35441db8a948d57 0x3c5a1dbc53b0ce6 0x15ec1f346af8022) (w 0x14ec0a5880f1d96 0x1b2e11181848d8b 0x32540ae8019064d 0x289c33582650b8e)) (q (w 0x151c3398d8b13d6 0x23220a5c0110296 0x171e14c829d1baa 0x2a2a372cea50031) (w 0x3814339818f0bde 0x3d6a0c7c43b087e 0xf0c02a8cfb00be 0x188c71d405f886a)))) (q (q (q (w 0xa644d745ef8646 0x1ff2311c673053a 0x3212378c5110a26 0x2192386ca830d0e) (w 0x1bc238cc7610382 0x15b449a80b90e1a 0x17d468f80770c2a 0x25542dc806712be)) (q (w 0x4428886730936 0x17bc29484090a2a 0x14ac28987b903d2 0x17d630a803a8bdf) (w 0x1ee42f785f10c82 0x2a5a2f7c52b0a26 0x39fa378c52b1c0a 0x98c130819714ee))) (q (q (w 0x8e40aa832507ce 0x14543398a890c8e 0x14a428880110a26 0x98e2f7852b1c0a) (w 0x8bc3398e7f055d 0x144c1d48445079a 0x98e13185ef0de2 0x15aa157c601167d)) (q (w 0x33cc157860d0602 0x38841ca8147022e 0x14ac28885130ce6 0x180430f41478752) (w 0x18ac0a386b30606 0x24d42f780110ce6 0xea422283d70642 0x3d5a0a3c5130d92))))) (q (q (q (q (w 0x7d416f82eb0fb6 0xabc54b8146855f 0x1b2449a83210752 0x51e2f7852b1c0a) (w 0x33fc03380770e19 0x5640ab80ed027a 0x19cc2c68155046a 0x102428a80110a26)) (q (w 0x162c2b68db104c6 0x2e429586470de2 0xabe2f78511028e 0x11141e683d71709) (w 0x144c6d885ef0de2 0x13d40ac456b855e 0x15ac31582eb02a6 0x38ec6d882af1766))) (q (q (w 0xabe2f7852b0022 0x144431d853b020d 0x13d429d856089eb 0x17bc28986730076) (w 0x1ea27ac2af0a22 0x277c15b8a4b05a2 0x2c3c03dc06700ee 0x2e428a85130b16)) (q (w 0x38142048a970a22 0xc8c19284f50a56 0x17bc1318147055e 0x55402f818e828f) (w 0x14540a3803b0472 0x14ac70285290a26 0x2a2c345804680bf 0x2403086151576)))) (q (q (q (w 0x34240fe805506e6 0x10fc21d8435031e 0x381400885130ce6 0x5ea023c05f0a56) (w 0x30241368197048a 0x9740348a84828f 0xb340aa8df9028e 0x1ee42f885b9064e)) (q (w 0x14a428a85130ce6 0xf9c320804700be 0x14ac70285111576 0x41c54b869280d3) (w 0x190455d83a900d2 0x1a62958e050a22 0x34428a834902a9 0x1abc068c5130486))) (q (q (w 0x1c400780f8820f 0x51e5b183d91bde 0x34b4492807b0b15 0x14a420485131682) (w 0x226c28a822b0a56 0x1ee28880b9044a 0x393c2d3844f1419 0x342460a8333066a)) (q (w 0x144400885130ce6 0x34b4257418f8a52 0x44339824d02da 0x63a0fec52b0a52) (w 0x7f45b7807b01f2 0x14a402f814706aa 0x8ac28a81550022 0x11c083851107ce)))))) (q (q (q (q (q (w 0x381403486150c76 0x414356407b8a56 0x19c12080770a7e 0x162c2d386db046e) (w 0x342403d843307ae 0x2e40a3835503fa 0x89411581551136 0x185431d810707ce)) (q (w 0x1444289867300d2 0x14a420485150022 0x11c02f852b1c0a 0x1a61a48b62808f) (w 0x79a023c0470075 0x2ec06080e70062 0x6542ad855900ca 0x554304860b0336))) (q (q (w 0x2a2c01d85290a2a 0xb8417182d9087e 0x17c288831b026e 0xb9432083a90a2a) (w 0x552018c52b008e 0x144c22283d90336 0x145417082e30a52 0x11c17286410752)) (q (w 0x55203bc0310a56 0xc403b84331bde 0x11c0fc82e305c2 0x1bc2018c5290a2a) (w 0xc429586450bea 0x1bc0358444808f 0x1bc0348f1680df 0x44288851307ce)))) (q (q (q (w 0x36c402f8e050a52 0x191430a8617008e 0xec0aa852b0062 0x236c27140698a2a) (w 0x3a8436d837b00f2 0xf3461d88d3190a 0x36c42898515088a 0x28342bf858b0ada)) (q (w 0x2e4008804703e6 0x14ac018864700d2 0x381467d40478a22 0xc4322803b0c2a) (w 0x11c1aa406f8a56 0x1a40f9806f028e 0xec30b861502aa 0x145402f80310c8a))) (q (q (w 0xc629585290022 0x11e3a581bd0e8d 0x11c0e981c10ed9 0x14ec2168ae6808f) (w 0x5445d5830880bf 0x447504069859e 0x1de0878bd080df 0x1ee1bd8c7901ee)) (q (w 0x10e401d805f1909 0x2e4037807900f6 0x144c00884090a22 0x30607b83e880bf) (w 0xec642870b076d 0x342207cc0110a26 0x321407c853b088e 0x144c06083750076))))) (q (q (q (q (w 0x1bc03c807b0d5e 0x102428880b90062 0x2e403b805f0022 0x30ec15d80110a22) (w 0x321a02fc5150022 0x17c28988810022 0x1dc45928aa480bf 0x1a4090811703ce)) (q (w 0x14a421c8a9701ea 0xb0c28a81550a56 0x144435783bb0a8e 0x33cc708406980be) (w 0x19645d181171732 0x33cc328406f8022 0x1bc0b5816d0c7e 0x14540aa80690f72))) (q (q (w 0xc428880110a26 0x1a601d805f0d5e 0x44034804718dd 0x145435240698a2a) (w 0x2ffc52f8f1680df 0x187c155825f02aa 0x4428985150ce6 0x224203bc069087e)) (q (w 0x3554568407b89f2 0x1ec325889f11b2 0x22ac033407b990a 0x179c3ca8075050e) (w 0x227c6af8d5518f2 0xf1c25586d68183 0x1fbc1bd80d30ade 0x224445688a310e6)))) (q (q (q (w 0x2b6438f80c10c96 0x1ec38888e712fa 0x234c2fe853b190a 0x118429b803b1e2e) (w 0x1bc03b854719f6 0xc4034843f0b16 0x4428885130812 0x2e0430e8ac28063)) (q (w 0x1be18e862080d3 0xff203bc9d90075 0x183c69740c18a76 0x3e615c803a81a7) (w 0xea082c2bf0075 0x186c01d41078c2e 0x63e304803a828f 0xea0cac6070075))) (q (q (w 0x250401d41fd8a76 0x916300803a8483 0xea12ec6050075 0x186401d42638c26) (w 0xaae22b803a84db 0xea157c45b0075 0xb1401d42b788ba 0xaee497803a8573)) (q (w 0xea15fc9b90075 0x2a7401d42c3923a 0xb3658b803a858b 0xea167cb090075) (w 0x2cb401d42d19702 0xc8e5c4803a85c7 0xea199c8fd0075 0x2cf401d413b8276)))))))) (q (q (q (q (q (q (q (w 0xea655a803a866b 0xea1f4cae30075 0x2da401d442d970a 0x10e65b3803a8867) (w 0xea21dcbeb0075 0xd401d444798c2 0x113e37f803a806b 0xea22bcc0d0075)) (q (w 0x328401d445b9802 0x1186644803a88bb 0xea257cae70075 0x379401d44e39716) (w 0x13e65d2803a89eb 0xea294cc230075 0x1c5c01d452b9bf2 0x14fe4df803a8a77))) (q (q (w 0xea2acce8b0075 0x39c401d455b9c9e 0x1636540803a8ad7 0xea2dcca490075) (w 0x2dac01d45ef9a86 0x17f679c803a8be3 0xea290c5210075 0x123c01d45798af2)) (q (w 0x18067c4803a891f 0xea302cac30075 0x34d401d460791d2 0x182e712803a8c13) (w 0xea306cdcd0075 0x1b9c01d4187830e 0x17602e803a8c27 0xea30aca870075)))) (q (q (q (w 0x1b8c01d461791ee 0x186e74f803a8c33 0xea30eca9b0075 0x2a9401d46219d5a) (w 0xf9e1f3803a8c57 0xea31fced70075 0x1c3c01d4641901e 0xb6e16d803a8ca3)) (q (w 0xea345c89d0075 0x196401d46038c06 0x1a4e406803a8cb3 0xea352c8370075) (w 0x2e6c01d46ad8fc2 0x1b265a5803a8d67 0xea36bc9710075 0xff401d41f783ee))) (q (q (w 0x1b8e425803a87fb 0xea373c91f0075 0xb1c01d41b38366 0x1bc63a9803a858f) (w 0xea1e9c3d30075 0x206401d46d38da6 0xa6014803a8dff 0xea1cec39d0075)) (q (w 0x57401d450d8a1a 0x11ee23d803a82bb 0xea198c3310075 0x108401d42f985f2) (w 0x6000803a8843 0xea052c0a50075 0xd1c01d4017802e 0xeee1dd803a868f))))) (q (q (q (q (w 0xea385cd590075 0x14401d46258c4a 0x4e609c803a80a3 0xea386caed0075) (w 0xe9401d46958d2a 0x8e611c803a874b 0xea313c6270075 0x157401d4207840e)) (q (w 0xede1db803a8abb 0xea362c6c50075 0x34401d414b8296 0x1a6034803a81a3) (w 0x1d5201dc0c10075 0xc4444440c19de6 0x17c29a470f9792 0x193c181405f8a5e))) (q (q (w 0x1c5e0fc81f505ca 0x19d2391c1651115 0x25ba396c5d70a32 0x175c004809d0496) (w 0x34e1a180d28e5f 0x1cde604817b032d 0x37ac39ec1d70579 0x293461847419936)) (q (w 0x1d2e0e488248e8f 0x1d423a9c3671001 0x1d2c3cb475d8396 0x2fa441785010e97) (w 0x1d7441747658ee6 0x209441881d1039a 0x20ba3b3c7650ebb 0x1d9c3cb850117f2)))) (q (q (q (w 0x1db603285b08ed7 0x2f220d4c1a9018e 0x1db40d34783999a 0x2f22382c705018e) (w 0x69c2d8811b048e 0x91e04b86731062 0x91c0c081a11a35 0x6404b870511c2)) (q (w 0x2dd401f85010f06 0x11f441241819062 0x1dac3a88181048f 0x1d943b387970a02) (w 0x20c40e582468303 0x2f3421b89b0848f 0x6b405d808b0122 0x2ec6078bcc8177))) (q (q (w 0x19b411580f08177 0x60c2d88599029e 0x6a40328bcd02fa 0x2ee05d80cd018e) (w 0x2442d88bcd0355 0x2e1a05dc0bb0116 0xf45e68f3f1ebe 0x3d942d840f18066)) (q (w 0x25c7af81a70c46 0x188c1b18b8682fb 0x14c7ae41a79062 0x2f340d08175034e) (w 0x2ec00c809702fa 0x72c0c0824701e2 0x1d743cb40539062 0x1d2c3b9405380a6)))))) (q (q (q (q (q (w 0x443c140bb80a6 0x20940eb80f1905e 0x2ee05d80530ee6 0x2ec3dd81bd1049) (w 0x9ac029c0530ee6 0x20940ec80f08177 0x2f6c02987510176 0x14e5e380530ea2)) (q (w 0x2ee1b684771171 0x2f1a078c2e10651 0xf5c337417d8022 0x441a68aef0303) (w 0x6a61d888e4834f 0x1512123c1fd0761 0x96c6f3426b8b9a 0x6c6f342e18cde))) (q (q (w 0x51c2a685cd0cf2 0xb8413181ff04d6 0x15340a3826b0ff6 0x18c3d841ff8cae) (w 0x1dc555406390d6 0x19cc2e1826104b6 0x19cc151867884b7 0x1e24462426b8b86)) (q (w 0x291414d801b0032 0x222c4e98c5d0a36 0x19cc008825b04d6 0x170c0fd81f303f2) (w 0x326064886a84b7 0x3c8c49881d9185d 0x7e400d878904d7 0x7ec40b81fb03e6)))) (q (q (q (w 0x205a170c88b13a6 0xb8617082a303f6 0x349c2fd83ad0a65 0x205427e837286c7) (w 0x19bc335826d05c2 0xb8612d85c303f6 0x7cc1678a9706c5 0x349a167c5c303f6)) (q (w 0x7cc13389a5007e 0x2ec462426784c2 0x11a421084df01c2 0x99c559826d0cd2) (w 0x98419482cf1116 0x96c170834b06a2 0x7ec0f981f905de 0x73400a40bb8b86))) (q (q (w 0x2ec1a580b681c3 0x2ee05d85c315ee 0x1e6442381b90f79 0x7ee20c85248373) (w 0x96e2da834f0e19 0x99e00c86e51dbd 0xa8c2c78e830025 0x28fc4a385f30852)) (q (w 0x2dd42e78f310b6a 0x140c4e9840b1566 0x33a136c2cb01da 0x17e2167c2a300d6) (w 0xa942c380cd0512 0x9b412d82cf0026 0xb2c5ba8ab3007e 0x3c00589d30816))))) (q (q (q (q (w 0x34ba009c42b0a06 0xb540ac826d85ca 0xa9464d834f01e6 0xfc16781c51a46) (w 0xa2621589d30596 0x1940a881230fe9 0x3db459142e18316 0x3cc5a281910246)) (q (w 0x20a41528deb069e 0xfc16782e114b6 0x274c55982890596 0x140c282801306e6) (w 0x17b42b442e18856 0x2d142d78e83027a 0x4c1528deb1d2e 0xd8e215803f059e))) (q (q (w 0x1940a880250fe9 0xd8c52d80cd0316 0xa24165803f05c2 0x4c1b989d31566) (w 0xb5421585030a0a 0x10ac282850306e6 0x141416a83728513 0x2c216ac42b0a06)) (q (w 0x1945568cf70292 0x2c606780cd0316 0x345c1a7826d0b5d 0x2acc01f82d50162) (w 0xdcc00989d30596 0x10ac28185050512 0x2f40c340138816 0x17541dc40b181fe)))) (q (q (q (w 0x38e452687e48293 0xf7a136c5190982 0x356c42f428983ae 0x159a16ac5670512) (w 0x1f92170c5150032 0x9bc14988dd181e 0xd8e656862a869f 0x1f9402c805b0b71)) (q (w 0x188443543b18002 0x15bc07e834114de 0x216c408810b0a32 0xec44328295040a) (w 0x1d544ef8363104a 0x1f94656808b00b2 0x272c40483e30002 0xd8e03a85df1946))) (q (q (w 0x12ba1d8c0dd0cad 0x33643fa43b986d2 0x8f21efc09d0146 0x102e005800d042e) (w 0x543fa81d90fc9 0x28c10b82848843 0x135415983728853 0x10de2ed8b268567)) (q (w 0x2d0a23bc51518d5 0xdc61b8854d0a8e 0x192c46380b11345 0x301a058c371114a) (w 0x2b4a1b8c20506f6 0x2c40e5447d81fa 0x274c0478b528397 0x13564d48636811f))))))) (q (q (q (q (q (q (w 0x10bc29a45038906 0x149665588d8885f 0xffc2038513141d 0x2fd4660805e880f) (w 0x3c5a02fc03901c6 0x2ac429c859d0cd2 0x17c22484e50032 0xac09b85d5080e)) (q (w 0xe409e8025005a 0x11ac1b683691982 0x274a02fc0e308be 0x2fd4660805f14c2) (w 0x99c1c6405f81c6 0x1efa133c02b0b9e 0x14e4377806715ae 0x129c2b789090906))) (q (q (w 0x192c3eb80a50faa 0x1f3c3e887c90f8e 0xb4015848901fa 0x1b044ce8158871b) (w 0x81425384830de6 0x2e40e2882510d6 0x101c0e28864880f 0x4dc07e853900ce)) (q (w 0x25942cb4407803e 0x194c20381b9038a 0x10bc22f846d0896 0xb4015848900be) (w 0x29432a8039027a 0xe340718bf51982 0x10bc13384e50812 0x4f405c813700be)))) (q (q (q (w 0x2fd4660844b0072 0x39b445041b981c6 0x24c45a48154880f 0xe3423584070372) (w 0x99c272840908be 0x330409b805f085e 0x38c09e80b917ea 0x5620dcc44b0072)) (q (w 0x236429285030616 0x3f4203864b1abe 0x6e454588d30172 0x13942048489071a) (w 0xb401580b90896 0x11ac2368369003e 0x3304217826708be 0x4f409b805f17ea))) (q (q (w 0x5620dcc03901c6 0x64c0aa42678a42 0x99c2d083ff0186 0x3404558853902f6) (w 0x10bc2ea81b90032 0x117c236846b00be 0x7c0128bf51982 0x4dc004802b005a)) (q (w 0x17e01c80e3027a 0xce2061c64b1319 0x175401440e393d6 0x7043f2405f80be) (w 0x4f628d80bc826f 0x146c4de405f80be 0x124c24380b88327 0x6e622580fd06ea))))) (q (q (q (q (w 0x2c41b9426795b2 0xe36058899286e7 0x23fa1ffc0b11329 0x2c40bb44078162) (w 0x10be0588a7882ef 0x29fa224c0b1152d 0x2c4510446b8162 0xb4605882d0890f)) (q (w 0x28a2006c0b10019 0x2c457444938162 0x140e0588b9c89cb 0x13a2290c0b10fb1) (w 0x2c447044e98162 0x15160588ae48a73 0x10e22a3c0b115e5 0x2c43fd44398162))) (q (q (w 0x15a60588cfa8a9b 0x33422c3c0b116b9 0x2c46d3458f8162 0x1636058858c8b2f) (w 0x39ba2ccc0b116e1 0x2c472345a18162 0x170e0588f128b63 0x376a2e7c0b11e1d)) (q (w 0x2c417645f98162 0x17ee058861685db 0x264230bc0b116a1 0x2c414647058162) (w 0x1bf605886fc851b 0x2aca386c0b1132d 0x2c41f3474b8162 0xfd605883f487cf)))) (q (q (q (w 0x25ea2f4c0b10bd1 0x2c44a147518162 0x2fe05880be8ebb 0x1652328c0b10ca1) (w 0x2c400d45958162 0x1d9605889228037 0x21523b3c0b10f5d 0x2c419d476b8162)) (q (w 0x95e05882568677 0xbf23b6c0b116bd 0x2c41e942fd8162 0x128e05884a287a7) (w 0x572026c0b10099 0x2c417c415d8162 0x100e058840285f3 0x1b12028c0b100a1))) (q (q (w 0x2c431146c58162 0x1a605880688c47 0xe923b9c0b1102d 0x2c472243a58162) (w 0x52605881488f07 0xaca205c0b10815 0x40c2a040b18162 0xc6c2cb87c28567)) (q (w 0x43c623454183f2 0x17c1c5478f90e2 0x194c439438b955e 0x1e560e288568f27) (w 0x14723aec75d1b2d 0x1e5443a479781fe 0x1e6632588728f2b 0x1e54008879b90fe)))))) (q (q (q (q (q (w 0x1e4e3c9883e8f2b 0x1e6a3cac7951a8d 0x193441f47a19ce6 0x7f454882f88f4b) (w 0x21fc05d87b68f53 0xcb43ca81fd0c9a 0xe2e3d4838a8f5f 0x192c43f853b0099)) (q (w 0xe2c2e681fd10e6 0xdca1c5c7af107e 0xac410083e9172e 0x21f418886dd1bea) (w 0x7f42c688571522 0x1b044bc8df110de 0x43c62386f30dde 0x1e54405838b10e2))) (q (q (w 0x1734177835d06b6 0xe2c09e87c08717 0x158436586a2827b 0x2c0432086c505da) (w 0xe2c3e085cd027a 0x21fa09ec1fd1d96 0xa409e438b8c96 0x1e4a09ec7930b9a)) (q (w 0x70442b4561924a 0x8042b0809b0eae 0x311c37986c11bea 0x21c427587c1021e) (w 0x15b43b7875689d7 0xf942a880790812 0x1bbc4bc891707d6 0xd741ad810f188e)))) (q (q (q (w 0x4f443c887106c2 0x20fc326887e80f3 0x10242b6892512b6 0x15862a8820100ea) (w 0x245c17b83eb07ca 0x1bcc37786c112f2 0xd841ae835b188e 0x155a2c6c13d10f2)) (q (w 0x245c1f583e50ac2 0xd741ad86ef12f2 0xebc386456186c2 0x21d4253887d0472) (w 0x1e6a1d7c4a1199e 0x29cc2a8856d12b6 0xebc03a83eb0dbe 0x1584240836106ba))) (q (q (w 0x1e921d7c35b06be 0x120660f887f09e2 0x1e7443a8515017d 0x215c3ab81cd03b2) (w 0x8042b684810542 0x1b7c53985570aa2 0x1de41d7840907ca 0x1f042c680fd0206)) (q (w 0x21c4275886f00f2 0x21e41b0835d06b6 0x286203cc5cb027a 0x1e603c83af81fe) (w 0x1e72240c653107d 0x7443ab87c11c56 0x259c43a81d9038a 0x21fc42b8a690a06))))) (q (q (q (q (w 0x13ae3c988730c96 0xf942048ac701c5 0xd746f384eb10de 0x1e4c158871112fa) (w 0x21fc38986c105e6 0x8142ab88730c96 0x1e4405835b06c2 0x1d5a071c13d10f2)) (q (w 0x215c4378291128e 0xa1c739840907ca 0x16d4071823704e2 0x25f4439864b10fe) (w 0x155c38987110d1a 0xd6c03c880b040a 0x4f443c836106ba 0x215c148875680f3))) (q (q (w 0x1e6c14385b5128e 0x155c389868d124e 0x21e41b0835b040a 0x151c32340e3827a) (w 0x13ae1248a690523 0x160c1b985f50c89 0x1de42a384eb09e3 0x215c188830f10fa)) (q (w 0x202c12484eb94d2 0x38e03c830b01c6 0xc3c43e82910ef1 0x17cc2db88570622) (w 0xa4603c830b0b96 0x1de471d841510e9 0xc3c55183e510fa 0x1d5c6c5897d0622)))) (q (q (q (w 0xa842a1871110ae 0x17042a8829b053e 0xd741ad856d0daa 0x21e418582ef06c2) (w 0x311a150c249027a 0x29cc2ab82f1075e 0xa4420483e50dbe 0xd741ad85610542)) (q (w 0x4f443c807906c2 0xa1c20487a08523 0x1a344be892707ca 0x8142ab87130e22) (w 0x38c43782911016 0x21e41b0835d06b6 0x40c3bc40e3827a 0x3fc4478871188e))) (q (q (w 0xbc618888568543 0x2cbc4478b57188d 0x1de41878856875f 0x37c403a87c1075e) (w 0x2b644be835d07d6 0x202c10285570e22 0x4f443c835b06c2 0xbc6178887c827b)) (q (w 0x1de42a384f10c8d 0x215c188830f10fa 0x8dc4378a690616 0x4f603c813d01c6) (w 0x4f414884eb10dd 0x1e418580e3046e 0x1e603c82f1016e 0x38e1b0835b1475))))))))) (q (q (q (q (q (q (q (q (w 0x21d209eca171289 0x7040e2875705fa 0xa4642b87c102aa 0x1c4456c82a10ce9) (w 0x1e6a150c80b01c6 0xa8443c82f18ad6 0xbbc17842a185de 0x1e3c07f829085e3)) (q (w 0x21e4071871115b2 0x202c15087c105e2 0x249c1a189848543 0x1b3434686c1146e) (w 0xd6c1028ad10e26 0x1e443d829306c2 0xb5c4a742f18622 0x80c351867d0ada))) (q (q (w 0x21ec3f388770402 0x89c066420380f2 0x1d5c35188e50446 0x178c20480b50ada) (w 0x1af403a8a050bca 0xa4c177813d04ea 0x16b40fe807910f6 0x202c178887900ee)) (q (w 0xbcc14782d2827b 0x1aa435389810e3e 0x16b434f8203027a 0x8dc129807703b6) (w 0x1400187e710ee 0x1e443d8293065a 0x202c17888790622 0x89406c40038686)))) (q (q (q (w 0x50c35188e50ef2 0x18cc31a856d0942 0x3f4158818f0c1e 0x7f417782f705e6) (w 0x21d2002c98111ea 0x21fc291860f0926 0x179c31986370b5a 0x2e5c2b685e30cbe)) (q (w 0x1c7c00282010d46 0x21ec35486a711ea 0x1de206cc1fd00f2 0xac40ab82f50286) (w 0x1284302818f0372 0x1bb431986370c1e 0x4f60fe88f51302 0x102405a80cd0ead))) (q (q (w 0x8bc09e87210bce 0x357413d856d0656 0x80403a84890d46 0xc06c827104e6) (w 0xc4403c887b0526 0x21f4178887903fa 0xcac09e40039016 0x1224351827b0ada)) (q (w 0xd6436380050402 0x1e443d82930006 0xbc443c81fd0622 0x215c150880b10fa) (w 0x90c2fc400386d6 0x15fc2f185ad00ee 0x160fe84570ada 0x1e7205ac2110911))))) (q (q (q (q (w 0xebc5fe87790392 0x237c03a87c110ea 0x25f456c82751be2 0x38c38987110d1a) (w 0x175443c886f040a 0xa4c1ae835b0ba6 0x1e443d880b10ae 0x2944001c7930006)) (q (w 0x25bc0158c7c81b3 0x20fc124892515ea 0x177417788730ca6 0xa054c0030152) (w 0x26c3ab40e393aa 0x144c43a89250386 0x21f410080b701c6 0x1bbc48b8ad10aae))) (q (q (w 0x36405487c10f1e 0x21e4001836106b6 0x1f02054c07910f6 0xc3c78c4708fa) (w 0x38e5e2800281b3 0x29cc568829110f9 0x3fc43a88df0dbe 0xd741ad872d01c6)) (q (w 0x21ec43c800306c2 0x38e054886f00f2 0x21d420b80d90ead 0x25f456c88df07ca) (w 0x1e443d835d06b6 0x36607180a910de 0x28c361816f002d 0x1bb43c787c10e5e)))) (q (q (q (w 0x249403a83eb0dbe 0x21bc00182ef06ba 0x80407187930152 0xd8406c87110aae) (w 0x3572054c87906b6 0x14ec6638b030ed6 0x176c12382490ad6 0xbbc3c980d983fa)) (q (w 0xe054800300f2 0x1de443e80fd0b49 0x1bb425484a7188e 0x237c20986df1366) (w 0x209c1af835d06b6 0x21ba03cc8710006 0xa7c14140a98072 0x256c2768a4e81c7))) (q (q (w 0x21fc0088b06827b 0x246a0a1c8730c96 0x3bc46c588cd1666 0x186c33a83bb0a3a) (w 0x172c2da883f02fe 0xc41380390ca6 0x50c439864b10fe 0x50c07f8b068287)) (q (w 0x215c39e88748287 0xc7c4f5838a8373 0xd5a0e1c003104e 0x7d40f986070ee2) (w 0x70c5898303093e 0xeec2cf804f0c56 0x19cc392817f10e6 0x50c00188270bae)))))) (q (q (q (q (q (w 0x76e09882908387 0x209c339817f060a 0x21d2101c1c30006 0x12743ce84bd03a2) (w 0x1dac17f852b0692 0x1c9442b89fb005e 0xc7c0e185d70ce6 0xc41382030636)) (q (w 0x80c0ed83088407 0x209c0bf86730386 0x76e01481c38006 0x1692101c1c30ce9) (w 0x1a240dc851d023a 0x5fc1f1879910fe 0xc41381db0386 0xc41380a90406))) (q (q (w 0x4c447586928373 0xc41381250266 0x192475441258f36 0x21f41b0835b10f2) (w 0x4941dd81fd10e2 0x21ec001882701fa 0xa2092c1b90286 0x172014c2c50abe)) (q (w 0x1564361876b0696 0x1e6c10c8029058e 0xb140bf8305044a 0xa60018827024a) (w 0x237c1f2893310e9 0x1c44601897d0942 0xa443c8ad10ade 0xd741ad80ff030e)))) (q (q (q (w 0x8040dc887d06c2 0x494182830b058a 0xf8c001882702fe 0x21a2014c14310f6) (w 0x1e402788750022 0x21ec01483bb13d6 0xc14112879b0286 0x209c09282c502fe)) (q (w 0xc41380a90006 0x17e2001c8730902 0x1112014c5410c7a 0xe340d38531017e) (w 0x14040088aa70396 0x193c06882c880bb 0x1b14403407985be 0xda41b684390786))) (q (q (w 0x3fc2ad80791686 0x7f42e98b590cea 0x85c10c83330452 0x2a6004800b0912) (w 0xf3c29680790ab5 0x18e41b983cd1726 0xd42be86ff0bea 0x8a40fe85d30152)) (q (w 0x122410c800b0666 0x2a65ad876a80f3 0x86a092c0110e49 0x1e42e981fd1a8e) (w 0x15720d3c0ff0287 0x7f4294855b0c42 0xfa41c483b68373 0x126c13c81050076))))) (q (q (q (q (w 0x6e400786d717fe 0xc428980110ca2 0x174c10d81a70286 0x1224199822903fa) (w 0xec40cc414380f2 0x2c8425b82b90c1a 0xf0c4d5859d03c6 0x3fc1dd880717fe)) (q (w 0x33cc6608ac4834f 0xa342be862c8373 0x6e40ca81970752 0x15403080af0732) (w 0x290423d87310ed6 0x440aa81a7001e 0x174c07f85150a26 0x1e4199822903fa))) (q (q (w 0x1c942448143042a 0x1db42de82d080ab 0x1dc10782fb0c9e 0x174c1e88373172e) (w 0x1984296407983fa 0xe940d441438022 0x14a40a182d10dc2 0x3c2ad845f00f2)) (q (w 0xe8c1c283c31686 0x1dc1b98381073e 0x174c1e882f90b72 0x55203cc05503fa) (w 0x275c1df8b290332 0xabc310846d09b6 0x1acc2fa80510732 0xf4417c807705c6)))) (q (q (q (w 0x1e41d483e90ba6 0xf04257405183fa 0x35742c8802f03c2 0x7f42e985c903e6) (w 0x50c5308ade8287 0x16e403b82af0556 0x1542e983d105f2 0x7f403c83a906d2)) (q (w 0x3fc580419980a2 0x2bc5308697072a 0x174c1e882f900ee 0x1e41d4836900aa) (w 0x1440cc806903fa 0xc040d48528815f 0x3fc24c8d5d0b22 0x2bc2e4814303e6))) (q (q (w 0xf4417c85b900ee 0xfa41b480550ba6 0x66402881fd00f2 0xa040f98d48815f) (w 0xfdc53085c91b7a 0x2bc00782b90786 0xf4417c85b900ee 0xfa41b480550ba6)) (q (w 0x1440fe80790752 0x5dc30f4051824a 0x1e62458d4c80ef 0x2be1c083bd06e5) (w 0xb445498639095d 0x1540fe8079032a 0xc1c1644079824a 0x2c017802d0c76))))))) (q (q (q (q (q (q (w 0xe5425780d10cae 0x14b41f38b431a9a 0x174c1fe86e11526 0xb603c805503fa) (w 0x11841c882b703e1 0xb416887431a9a 0x2bc56d84bb06ce 0x1540fe85d300ee)) (q (w 0x1442168061024a 0x144c1f6852c80ef 0xdb421d83a915b6 0x7f42e9842d00ee) (w 0xa0c403407780aa 0x313401785ed0d8a 0x3fc1ca84af0012 0xda402a85d30a5a))) (q (q (w 0x4941b6844f14c2 0xea402880770b3a 0x19d2017c1fd0876 0xbe2e9802f0062) (w 0xb446a680ff0a59 0xf6c1eb8079005a 0x1dc092805506e6 0x3c127402d805e)) (q (w 0x193c472855b0776 0x163c5a1822304f2 0x2e5c1d18385089e 0x1540fe85d306ce) (w 0x1dc12f859d024a 0xb2017c02f00a2 0xb62e9802f13b6 0x38a017c51502a9)))) (q (q (q (w 0x32028c5db0416 0x30c4c540558c7a 0x1de0b6816b065a 0xe43cb88690775) (w 0x834301867480f3 0x1e4057c1330612 0x127c0bf80390f2e 0x1e612181e30052)) (q (w 0x127c0bf80ff015d 0x2e2057c2430052 0x1c4c34c819f0202 0x162c469808700f6) (w 0x2c4426f407b8022 0x1ec37e836908be 0x440188c3b1d92 0x14dc2cd859f0cea))) (q (q (w 0x1e401680af0776 0xa40bf803902b6 0x924033824303c6 0x29f418c85f88053) (w 0x78c121849f0052 0x3a840e08c6e8053 0x127c1158231018a 0x30ec03b800d0d5a)) (q (w 0x14340c183450692 0x5b40b58029009e 0x6f4436402982d2 0x90c2cb81e280ef) (w 0x15a429a4079849a 0x4bc094898c80f7 0x249457a821e815f 0x38e15b81e28187))))) (q (q (q (q (w 0xdca080c1f31619 0x19cc4e84125855e 0x7a4265874a8253 0xc44508c2b1cf6) (w 0x3141ec84408267 0x146c04b829d007a 0xc946d88e851cf6 0x4ce09980311142)) (q (w 0x6f445085150f8d 0x50e42e877f1856 0x191c29a85890519 0xc9428a815509a2) (w 0xf404b80cc82b7 0x22847428e7b053a 0x4ce0a1813302b6 0x640adc03102b5))) (q (q (w 0x1efa099c1330286 0x11c3bb87550376 0xa9c0de8c3a808f 0x3b240c1c0110a2a) (w 0x9da0cac1330022 0x120c379868d1506 0x8dc07581030896 0x4e4120833300a6)) (q (w 0x3fc05c84250cb2 0x62422d80b681d7 0xb540fa850701d6 0xe841d684a10ace) (w 0x68c0d28075019e 0x334048808b03da 0x7541d3865b0082 0x65416580ff0eb6)))) (q (q (q (w 0x2dc1a6845a81d7 0x7b40d182d501d6 0x10406680910116 0x3fc3ad83a70cb6) (w 0x3ae0ca81d50596 0x159c0758afb1025 0x2d2405b40eb832a 0x2d24436413988c6)) (q (w 0x4e40eb80b70c96 0x4cc075846f08e2 0x3ae0ca856705aa 0x22f409cc1d710d9) (w 0xcec0ccc64b0313 0x4cc0f981f501d6 0x662075c1950ace 0x3ac115822f09ea))) (q (q (w 0x3ae09981950ace 0x190c6d885f509ad 0xa0c1138225019a 0x75414e80971a42) (w 0x65607f86730596 0x2d8c2ba812906a9 0xa74235806d019e 0x149c26384cd008e)) (q (w 0x1454008803102aa 0x3ac0f981f5032a 0xecc2f7839a832b 0xa340ba80410b12) (w 0x55429a804709fe 0x3fc28a80310a26 0xa0a020cabb0bea 0xa7404b8d210282)))))) (q (q (q (q (q (w 0x65402082cb03aa 0x2aa020c67301d6 0x34041ef86e5011e 0x19cc00c87cb0506) (w 0x5640ab80d702b6 0xafc3238235045e 0x10419281f301fe 0x26c3b280cc811f)) (q (w 0x1e5c4e9829d007a 0xf642a3409b8032 0xf404b80cd018a 0x132c26880190136) (w 0x2462055c041011e 0x35e00c83df034a 0x3934104824b184d 0x19cc075c28314b2))) (q (q (w 0x10941ee81908283 0x56e0f981f506aa 0x94411384f50252 0x28c0d180d701da) (w 0x222c1b9814107be 0x26c26983250156 0x23c26584d10032 0x47458a40ab8082)) (q (w 0xe4c2c281ec832b 0x39340ca85ef0e5e 0xa74116888b01ae 0x26c28d80ab0446) (w 0x132c26984d10032 0x3fc0208325011e 0x23e0d180168083 0x28c0d1869b03c1)))) (q (q (q (w 0x26e45581290492 0xf404b814119cd 0x10ec31f40ab83e6 0x24ec41d40d781fe) (w 0x4a63258ec91506 0x3fc0bf88cd0bf9 0xf441b94195866a 0x126c2fa857d0486)) (q (w 0x19cc020803511ca 0x28c047403583fa 0x1de03b87d6811f 0x4e609c88bd0a2a) (w 0xf9c57a83f907dd 0x190433980e51056 0x138411040e581fe 0x3de04380f707d6))) (q (q (w 0x69e3d981c910d9 0x74c057808b1d41 0x5a443681ab035a 0x69e0d380771e2e) (w 0xd0c143835910d9 0x175c124833904fe 0x4a410082b100ce 0x1b3436082b305ea)) (q (w 0x35542b181030de6 0x3c5c09c81a7113e 0xc5409f82ef115e 0x3a8417e8e2b11b2) (w 0x21b40e481d30f66 0x62409c8f17005a 0x288c0c7412980ee 0xac410081fd0d46))))) (q (q (q (q (w 0x260447a82f505ee 0xdcc17c8c4e8313 0x113407141a781fe 0x53a071c0ff0932) (w 0x153446782351a76 0x36c0ff8d4b1aca 0x182c32b8605020a 0x1d4c1b382b7058e)) (q (w 0x174c1e8806101c6 0x16ec21683bd0d2a 0x7f419181a7005a 0x15ec2d980a881b7) (w 0xe4419984390912 0xf3c34a80db03c6 0xf442168061077a 0xc8c0d383670b76))) (q (q (w 0x53a030c5d303fa 0x1d4c0c7845d05d6 0x90c2fc84570df6 0x84401080611e2e) (w 0x113417c83d10912 0xe4401685d303fa 0xaac24c40a981fe 0x36e07f82f9034e)) (q (w 0x18478b82c71cbd 0x174c05480db07a2 0x161c0ee406183fa 0x14fc4ac815d075a) (w 0x19cc13186c909ea 0x35606a8b5a8153 0x21b202ac54100a9 0xa644438ea103b2)))) (q (q (q (w 0x365206dc64b0a36 0x92406d83e71632 0x104072872f0136 0x2c640ab40db8a32) (w 0x249444381a10042 0x1cbc04d827d0186 0x23643c58e1301ca 0x222432580db0bd6)) (q (w 0x12a4253851b0942 0x26e2a785190172 0x1a603481470c09 0xee2061c64b0cc9) (w 0x30c0c78b430aba 0x81c658820b0dce 0x146c33981fd01ca 0x232c28c80b9094e))) (q (q (w 0x26c28c80b9094e 0x1a0c35582ec8187 0x146c2b581fd0076 0x2bdc64140db8082) (w 0xbb4587826104ca 0x10406d87850472 0x1284254809b0186 0x26e28c80b90a36)) (q (w 0x9841328af708c5 0x146c02082ed161e 0x2582061c51501b6 0x40c16c855108a2) (w 0x1e0429b86450ada 0x8e41fe81070e92 0x146405c8515105e 0x22d41bd80c30082)))))))) (q (q (q (q (q (q (w 0x146405c851501b6 0x1c1c1e2874c8187 0x19cc29b81df15b6 0x138c63840e38006) (w 0x32c01e864f0c46 0xdb459086e91686 0x146c2d1861f15b6 0x25c3fb85190a2a)) (q (w 0x19a429240cb8ce6 0x24c4325860f188a 0x2b4447387350c66 0x41645a88bb11de) (w 0x1464082840119bd 0x1b6c498415d8a2a 0x22d41bd815d0786 0x38c06581fd0e5e))) (q (q (w 0x22ec05c88b10a36 0x32e28c85150966 0xdec143854b19bd 0x166c45a828114c6) (w 0x1464339853703fa 0x16b404b85151176 0x576072893081c7 0x2e428a80cb01c6)) (q (w 0x14540ae40cb8a32 0x1454124893081c7 0x4144a48cde82bb 0x19cc68483c306ce) (w 0x41628d85150a32 0x19cc082815d0b4d 0x41628a88b506f6 0x16d466f82970a95)))) (q (q (q (w 0x4142d6864b0a4a 0x7f439788b506f6 0x32c3af80e30a6e 0x128406188bb1376) (w 0x2e428a809b10be 0x1d2204dc36b0a32 0xdec156856d0082 0x40c42f830f116a)) (q (w 0x2e428a882f0f02 0x1444440c38a32 0x15dc45b86bd140a 0xa2419b8128800b) (w 0xbd415888890c96 0x15dc45b8293000a 0x40c06180410e92 0x20bc42f8781061e))) (q (q (w 0x2e420680670942 0x145404d888f0966 0x12a417040058a32 0x146405c809b000a) (w 0x27c28d8c86800b 0x129c28d888d0a36 0x146c25080051106 0x1628c80b90a2a)) (q (w 0x36c08082991cf5 0x1b4428a88a10ce6 0x1dfc00c82390266 0x228425384a9115a) (w 0x145428c80b9000a 0xd241f340058942 0x26e07f8615068a 0x13da026c0d50099))))) (q (q (q (q (w 0x7243c3409f8eca 0x8c40a940c38f5a 0x32e07684bf1dc2 0xa3206ac6a11225) (w 0x5c48840e3899e 0x3e454800f0016 0x2c082ce4b1225 0x57610a870a8267)) (q (w 0x3544478133001d 0x35610282b2801f 0x5da071c0e30805 0x4ce299852f09f6) (w 0x4ca0d3c6a50ce9 0x144c5f240e381c6 0x6e615b8a748353 0x1ad2003c003000d))) (q (q (w 0xc33b41bb8006 0x76e001867a8387 0x1a020eec00306c9 0xc20f41e18006) (w 0x7a6014862a8007 0x2a9a0ffc0ff0c81 0x4440a42038022 0x83600885448413)) (q (w 0x128a107c0110ea1 0x146452642178a22 0x87e6b48d9e8433 0x402110c1871981) (w 0x3fc30041018bae 0x8a62e889548447 0x6ea116c2690e01 0x1ec3b441bb8386)))) (q (q (q (w 0x21b457881c1051a 0x1f5c03b878d097e 0x1f5c0da836d06ce 0x6d62888cf080f7) (w 0x2bc40e287831179 0x1e3420387d710da 0x1de03d81b500ee 0x1da403dc1c110d9)) (q (w 0x2fd203bc7d700ee 0x10cc166831b021a 0x1f0c5008078821b 0x90c401407983d2) (w 0x7a403c8319063a 0x6740de81550f1a 0x27244c6407990da 0x5fc19a849f032a))) (q (q (w 0x22f20cac0790fae 0x281c3c68bfd03ae 0x28745ec8059023a 0x21b40bf83410cb2) (w 0x6560ca80790fae 0x1ab40968ccf1179 0x5bc3d9898d03a2 0x1f5c0ca816902e2)) (q (w 0x1e678b886d00f2 0x1c5c1b48cf309bd 0x381c115801b0dfa 0x334023412d8062) (w 0x90c2cd8055025a 0x5fc1dd802f03d2 0xac01281210f86 0xc428a800b003e)))))) (q (q (q (q (q (w 0xb413786af0a22 0x1964014802e8057 0x2492014c02b0d5e 0xa403382130d5a) (w 0x16c43c340298d5e 0x26640e281bd116e 0xae43387d1091a 0x3aa096c1fd0a51)) (q (w 0xcf2075c29f0ba2 0x1aaa0cac25904c2 0x241400641b59992 0x274c6cd85c702ea) (w 0x2d120e1c0190856 0xdca109c1230066 0xb6426f423181ea 0x3fc3a3423585ca))) (q (q (w 0x2a643fa42378982 0x3fc1968c3514ba 0x71c3d642478432 0x48c57c41c78ec6) (w 0x3ec71484988497 0x48c66240fb81fe 0x12fc0b0424f8986 0x2bf4135416181fe)) (q (w 0x584048c0911116 0x3fc09781ab003a 0x2d1425f809082c3 0x7600e812f02c2) (w 0x21943b081d91169 0x3341ec80c48123 0x4bc00e81ae818b 0xd8c0e3401d81fe)))) (q (q (q (w 0x5a41e5852112ae 0x6bc0d581d5030e 0x2c07f8219147a 0x3c8a066c01d025e) (w 0x334097cc2f03a6 0x86400e81d50796 0x8ac130800c803b 0x286a066c0cf032e)) (q (w 0x1ac1b9800d070e 0x39ac063406b80da 0x71e07f803302c3 0x274c29a89010519) (w 0x71e00e80ff038e 0x14d4146803702c1 0x3fc0e382cb008e 0x14cc1654037803a))) (q (q (w 0x93a0b0c01d01fe 0x62e29a828d0316 0x55c0a880f500d5 0x62c4e980330426) (w 0x7401b81610246 0x48c01980fa806f 0x2c01b899b031a 0x3c40cd4037803a)) (q (w 0x3407984f30496 0x131409182cf054a 0x101c0368033019e 0xdc25f89d30856) (w 0x5ec066406b803a 0x2c00486ad060e 0x24c06782a9004e 0x274c215806d018e))))) (q (q (w 0x9d430e86a8804f 0x1d42b782050002 0x3363a288468003 0x14c00080610a79) (w 0x61c035802b004e 0x13140e7812301fe 0x24c03380cf050e 0x1b401980c7012a)) (w 0x12fc4e9842b080e 0xc01d006e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,118211459883143),(1,247617025176164644919093821456),(2,122607761612889),(3,1787947744971800582),(6,98967590600839),(7,1080951332012187760),(8,16980386015),(9,1139543211910078622),(10,657604719695413264),(11,842269347921608838),(12,123160269013145),(13,98967926169768),(14,14429708423),(20,123710024900743),(22,1892577),(23,15101321372),(24,15101321425),(26,616563963258377822948853973166),(28,1695927),(29,16711999669),(32,16711934121),(33,9150296712869919252510),(34,72846562074686396581355654),(35,10604445840),(38,1139543212849643726),(39,103366643867818),(40,1085494515534733454),(41,1490998),(42,1121499123834781831),(46,1139534413333504153),(47,14161666199),(48,15503909014),(49,1139547060066025592),(51,1425454),(52,136354945712309),(55,8892335046861966876825),(57,6936818038314202529935),(59,138552894799996),(60,16912932988),(61,138546786852881),(65,8486434621845811880075),(71,8228090126222717214858),(72,126458870759526),(77,8228090130621367820422),(79,999915679401517195),(82,139104932823256),(84,9335174020214157672621),(85,552174456714464267845508407434),(87,9298127374490807648380),(88,596756922666754781139208569008),(90,127006881947783),(91,2039994),(92,1753174),(93,139104395567159),(94,1818831),(95,1085491220153868441),(96,1116992772810154000),(97,1080949682677350465),(98,923334690366144648),(100,136354475409528),(101,68010010214469245141696659),(102,123157785854010),(104,1103505618730705069),(105,139104395108413),(106,93696215596118192817561625),(107,1139547610090823897),(108,1080990916712775855),(109,9187519002829041033375),(111,9187491977385200500881),(112,5387097863744825860125),(113,1013431975841865881),(114,124259780747439),(117,72844237753402964856479886),(119,5111702066741042041633832797651091),(123,27506272485524495810158614),(124,12282405043),(125,65289927061787335118176392),(127,1827031),(128,1035927981665935533),(130,1080951332146298992),(131,16712114357),(133,3793231542041892811781556156940302),(134,136903560454325),(137,7969745625102869995655),(146,116012168577171),(147,1035949972367917153),(148,138546787049497),(149,69521425950597086451187859),(150,1040446975127240850),(151,12483428377),(153,1013431976446255261),(155,657601420891250705),(156,138553431392281),(157,1139528917520195737),(158,106394807277599480206860376),(160,552174456714464267845776908430),(161,14966521946),(162,123159128014926),(163,16980549813),(164,7933054828629254725777),(165,5132066197616287559342931588841640),(166,557135888647129120346935074961),(170,1294492),(173,76169890638554308883464340),(174,1040432130981879955),(177,1035946125620854931),(186,1004398935513636999),(187,123709286916303),(188,8818381424185501204626),(190,123710024892470),(191,12550856883),(192,1139531666031222972),(193,123710024146969),(194,1085494517749383337),(195,14832820430),(196,15533198908101577072662),(198,10604478608),(199,16376414386),(201,113812004135051),(202,102816216883354),(204,138553498230809),(211,122058341539987),(212,123709823770769),(216,103366643671179),(217,139104932790441),(218,8855455091505742864557),(219,702641815480746015),(220,7932901677101443350675),(221,247613398103517339262421909510),(225,554664541855833398130299191393),(229,139103321661585),(231,136354475524216),(234,15033630864),(237,1769933346462318598),(238,7626493056676983223126425174900808),(239,23757471843),(240,14942074387581001416719),(241,94018043199622),(242,98416089710726),(243,124804368777350),(244,102816619511965),(245,14905419600110310195234),(246,92918531571846),(247,95117554827398),(248,99515601338502),(251,1139543211977048233),(253,12987016787981905887309),(254,1892579),(255,124259780747445),(257,139103322210505),(259,69823694258445499334254727),(260,139104395993289),(262,139104932864208),(263,139104395993304),(265,7969961813278482112647),(267,123709487816849),(268,118208171483271),(269,71939609680754869359984774),(270,11437373171306787553299),(271,102814740168801),(272,121510196527250),(273,1139544861110141099),(276,132504977006765),(278,1085497814874972333),(280,918844285683703957),(281,74962256302719863272710292),(282,14094377141),(283,8265109706363475468384),(284,136903694655641),(286,8892118868581690892434),(288,102816350814342),(290,16443531443),(291,8265109721756772474976),(299,596759038323647922560258220177),(301,139104395632797),(302,15235440819),(305,16980582645),(307,235859405758615),(309,15033909392),(310,968361341596344384),(317,74962256325246109491863718),(324,123155771826201),(326,123709890822301),(330,34155954825249060334985233),(341,14430150867),(342,31435871654542306642878486),(346,100957481194278136622710854),(349,103366643671187),(350,123155503390744),(352,299615645461810701747874029590),(353,139104932954332),(354,102816619479190),(356,837769598330101906),(357,15033680024),(362,15033663640),(365,14094409909),(366,123157785804858),(372,1121520016166166673),(374,1004401684494221471),(380,15503925452),(382,1121520017172832401),(395,9150296712868308394014),(405,136355549880457),(408,15503417491),(409,15571148998),(411,1139513522008613021),(413,1139547609419382956),(419,118211795427478),(423,549693437889399811539510632495),(433,6899798436182070534208),(437,115),(439,1117025214175879373),(440,2454451367623817491130020786528303),(441,14228750536),(443,134702725243055),(446,465523393786755840861655188370248951742470),(449,959382729375531144),(454,139103322103961),(459,31435871780642546117820438),(462,139102516641949),(475,623996742056125375061870297260),(477,124259176767671),(483,13245271208861257801798),(485,123709487775768),(489,74962256217145972793860160),(490,963870386419859479),(495,1008902534469927055),(496,139104932872374),(499,117659825176744),(500,15168348338),(504,8265132239754842243211),(506,1139534415279677585),(511,139103322218696),(515,119311441690777),(517,72846303838287613058605191),(519,113643491678320666228826199),(520,1004403332888395823),(526,1080987069696835665),(528,1008886590544625798),(529,9187577545776241746090),(531,34155991687194967395319822),(532,8781690606818346393735),(533,15033680028),(535,123709622509772),(539,1040455772629491847),(542,1139547609688113333),(545,122058341539918),(547,1139547610090528951),(548,132506252378321),(554,999917329071677587),(560,1135043460707287218),(561,138553498271835),(563,8191070527389523124363),(565,136904298930380),(570,113812004331655),(571,1013412731167154326),(572,606657117106733183116873253016),(573,1017931175812309138),(575,10604380250),(579,123709622419609),(583,15168151733),(584,123157785837626),(587,67103352950441143818174599),(599,1044962121505947848),(600,828762948696744074),(601,1117015867252736089),(604,136350046290040),(618,1544801199621603384),(620,9335169526510336524440),(623,16376283314),(625,139103388999858),(626,136903762043084),(627,129661463581753731118129226),(628,1085491220154384596),(631,626472924513693461712236642456),(636,136903292051637),(645,5030631862445970836595770831593519),(647,8892402623949276053680),(651,103367622153040725921095702),(655,8486326530506415587471),(656,132506252443863),(668,14832836817),(669,139103389049013),(670,126458870874214),(671,139104932790456),(675,136903761952921),(676,1544765462204956694),(678,98968060395688),(682,31435871654537908059422734),(685,124259176693906),(689,12618117929805699014681),(690,72846304031963840062546089),(691,15033630744),(692,123709286916241),(696,69822919409623810784313490),(697,1657439569421598768),(700,1099002566376079540),(709,131956496654414),(714,123708950913169),(716,1121520017106133149),(720,1121520017173250205),(722,1121496924475826326),(725,69823841746828046554751146),(727,7969822201690302128264),(728,1013431972486389905),(735,108202661326189092844003375),(737,6899906536868456636566),(738,75264524673627467636146349),(743,6899893026069574566044),(748,113260302106702),(752,131951596798049),(756,8781492451183856705675),(760,1139545411805831334),(765,846779546028277914),(767,15033909406),(772,8486344547653704138886),(776,108202698242195238399959087),(777,846779546028187782),(779,842272097640358027),(780,139104932438173),(781,139100771770541),(785,8228058602125911007374),(786,1040449175492542598),(787,100617461899414),(788,1139534415682797725),(789,102816619511962),(791,1040434330609311919),(792,412439344547089440561368749610893110755334),(812,102816619380886),(813,1008925627905581208),(819,1080977166776803392),(824,71939572589096243238879400),(828,9335137999664952344752),(831,2312442300355490579888528234397714),(834,123617129618052973334986786),(835,31435871731116696058249230),(837,134155587018973),(838,3547439),(840,113643491624268673533354039),(844,3547423),(845,102815746965651),(846,1013413282802032797),(848,999901932285010067),(849,15571148966),(854,102816619290759),(855,15101321402),(856,1121520014622711961),(859,119311374639259),(860,102264782675992),(861,12483493912),(864,3547447),(868,139104932823213),(870,3547457),(871,999917878962176135),(873,102816619552937),(877,129755929600175),(881,139104932823221),(883,74961924216285041326940328),(884,923349533773119624),(885,74961702850856957110714520),(886,3449175),(888,8486344548204064129174),(890,711649014735487006),(893,12550840499),(896,1085470876840091821),(897,1035908187906162790),(898,1139534415212961996),(903,102266795728953),(906,9298122867041077305433),(908,126453501706271),(909,1950157048700657686),(910,1080944184179867760),(913,1008893738108477584),(914,1892574),(916,8117274542246028517515),(917,842273747780231325),(918,14429839519),(919,1035927981598695563),(921,702641815480746012),(923,66497856892332722046992522),(924,106394327247843223807918159),(926,123155503652929),(928,1008905284121591960),(935,1035914782559445009),(942,8781492448984833523869),(946,116562259992721),(947,1139534964767449288),(949,98967590600871),(952,1022419930287661190),(953,139104395690160),(954,837755302798958650),(958,121510397894811),(961,1013431976445845649),(964,1139513521471742109),(968,56826155056903920744022156),(971,123160269275294),(979,1085463729074946190),(987,9335137993064527020204),(993,102816686727334),(1006,549700389434255049740580765750),(1010,80273610948672),(1012,5030631862748276263157399928823974),(1013,927821796849270862),(1016,12618009843414642122777),(1018,1008886590141939808),(1023,7896026205551422775430),(1026,113811198828691),(1032,72540862307588775084417062),(1038,130304208887976),(1041,1116994974383554617),(1046,108203325476538537428508710),(1052,136351656902713),(1057,8265105217604838694970),(1060,8486322008206566809616),(1064,1071980969685639307),(1092,1523832),(1093,15033663632),(1099,1040445325121503367),(1100,1139540460647653546),(1113,123709823721631),(1119,13825949774),(1122,15033909400),(1126,102816283877515),(1129,16913399920),(1138,71939646596776408078729384),(1139,3383655),(1141,1139514622124212376),(1142,139104597319885),(1143,9150621011627119288416),(1145,999912930488230030),(1146,3449209),(1149,299616552525258935523852427281),(1152,999917328266371207),(1156,12483543070),(1157,36573843362457421347078166),(1158,3088743),(1161,16107651184),(1162,15436562534),(1171,11142297321521979711530),(1176,15033909344),(1179,999899733261688967),(1180,76473598067202383941320908),(1183,103366643826863),(1186,11437526296992653131814),(1188,74962293218737005958660296),(1189,299615645461887276137289482254),(1192,36574175493949131160223792),(1195,68010010295535138147336257),(1197,139104396050640),(1198,968374535870103697),(1201,8486502173640662179987),(1204,9335169526510873321641),(1207,71939572589095693147291782),(1209,131956429013104),(1210,3514721),(1211,10469466140),(1214,3514703),(1215,255041945181199821217651351566),(1220,8264992611671437213754),(1223,6862904954082770862138),(1229,10604478616),(1231,19647258430258388293517334),(1232,1544765462205054998),(1235,3383639),(1236,3088727),(1237,121509860958346),(1248,1139534414742806685),(1251,85772108693569),(1255,36574175471421784959795225),(1257,15033680016),(1263,131951059410991),(1265,68010268662564698605879360),(1266,1085494517078286505),(1267,2941271),(1268,279805884750272098667825020966),(1269,1139535512979595432),(1270,13208413754460270542886),(1272,257522661221303457866307723295),(1276,1013428127551529110),(1278,74962293218737005958398120),(1279,968361341193633816),(1281,1085498366644265136),(1282,3481969),(1285,130855441244333),(1288,136351858475181),(1289,1116992773749678110),(1290,1035927975893524519),(1292,16175055023),(1294,102816753819802),(1298,6862832853051513225232),(1301,55617229232785142051913864),(1302,6973684503214254375056),(1307,11806425149670160793647),(1308,13872496542762075086873),(1313,102816485187731),(1317,38219483505848382429570116017480400910),(1321,1818799),(1323,1071960626908471438),(1326,8264857502583775559738),(1329,1085463728873529489),(1333,8892402627248079364297),(1336,1013397337668722827),(1342,100616656593031),(1345,1135033562148757543),(1351,1008903635055517854),(1352,132506319446221),(1354,76171182144857988545478828),(1359,941344690761965702),(1360,5030631860934739919246071394664592),(1363,123709958095049),(1364,139104060383445),(1371,1013412731167121555),(1373,136905573990569),(1376,124258706907275),(1384,13208413754460270772294),(1386,131402311057547),(1388,3514711),(1402,102816082632846),(1403,139104932954300),(1406,968376734893449369),(1411,1974494),(1422,100949475338882491699814470),(1429,1957934),(1431,118208171548814),(1433,1022417731398590602),(1436,123709823844511),(1437,9335169526510806311126),(1441,134155586945236),(1442,972877035583225992),(1446,1085470326144606353),(1449,1008893187748610182),(1450,113810125037703),(1453,139104395952309),(1465,972895731106177177),(1468,1085491220154228889),(1478,797232803033186448),(1483,1071983720075436198),(1488,139104597278893),(1492,1117015867454570701),(1501,999899733261754510),(1507,16912924726),(1508,12483739702),(1513,102816284008602),(1516,824252750724522122),(1530,119311374639250),(1537,36573843430029008950460454),(1543,999886538719502471),(1547,9335169526511208620205),(1549,4827785482278861670450123736801302),(1551,139104396050608),(1555,8781438389294415822982),(1556,968361341193633882),(1558,1116954837042126938),(1559,12483428368),(1561,76171182144855239497711786),(1562,118210050646163),(1565,16912728094),(1572,127004197142558),(1577,8486511180284925698087),(1580,810742502202212376),(1588,711647911263723535),(1590,16912179264),(1591,2064448),(1592,16913268832),(1594,16913121358),(1599,12617969311018801094687),(1600,1024064),(1602,16913317990),(1605,999895335215243399),(1613,98967590600768),(1615,824256600088977543),(1622,842260551895662656),(1632,121510397894802),(1635,1139541562776576173),(1638,1139532764066078877),(1639,123705729663118),(1673,13577348635934797389872),(1674,111225640025577860217970735),(1684,84672194363526),(1687,139104597450940),(1707,999899733261787283),(1710,74962256325246109491724454),(1713,999899733261762713),(1714,8781713152855103619244),(1719,999895335215218833),(1725,113260302041166),(1729,123159128031310),(1733,124806650757288),(1760,9335137993064728445102),(1764,1035945575864393792),(1769,1121521114201645228),(1771,824254950418882710),(1772,846779546028318867),(1774,927840490828922958),(1776,1085489569879695499),(1779,139104396001450),(1781,1008905284121591904),(1792,138553498779739),(1799,1035914785915191361),(1802,14362820694),(1804,7637740263871517638790),(1813,932347937874485393),(1815,9150409306712719835270),(1819,71939609680763667063554191),(1820,999886538987937931),(1821,1121530462734844057),(1832,963885233048445062),(1834,5387097863744825860121),(1836,1013397337601589383),(1843,1139543209292456105),(1845,999917878961627271),(1851,123159127916622),(1855,130855441146029),(1868,85772108251201),(1869,16913465464),(1872,16912613392),(1884,10201571352),(1885,75264635291046463315312792),(1887,15033679962),(1888,1085466478122246234),(1891,8781492448434943303822),(1892,16912678936),(1895,8781474434036165386382),(1904,7969961800084342595720),(1911,79170877530141),(1931,2064570),(1937,1523776),(1959,102264380407942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x9e4cd8217008d 0x600e80010596 0x63425f828d0a5d 0x7407f804713a6) (w 0x1272015c0010756 0xcc1658569096a 0x3fc011801f0056 0x1b3a00fc001003a)) (q (w 0x11c2b484b50556 0x8e000801d01fe 0xa0c142822b0035 0xa3411084968057) (w 0x3fc07a81770a5e 0x48c0a880010016 0x3ec00f8023097e 0x2c0118123097e))) (q (q (w 0xce439b400b803e 0x1b3c00485a904ba 0x6c1eb83d90dd2 0x55c115800d04c2) (w 0x24041b980c50426 0x48c0a880f51cd6 0x421582cb003e 0x7400589d301fe)) (q (w 0x54407a8765030e 0x10ac165801f0246 0x400e800b13a6 0x7400585fe8013) (w 0x1dc3258ebe801b 0x10ac006834d0037 0x6a006c01d0016 0x14e400683d70cde)))) (q (q (q (w 0xb2c0048001080e 0x14ba000c01d0016 0x7c41944009830e 0x11640a9803d12ba) (w 0x15a45b9846d0706 0x47c25f80df0002 0x2e07f84bf0a66 0x46477080cb153d)) (q (w 0x52006c4bf0002 0x125200dc6f5026e 0x3fc4fc837f00be 0x7e08c8162803b) (w 0x14c42978435085d 0x1c140c3402381fe 0x3c5c097802309fa 0x522011c8c50796))) (q (q (w 0xce07f809911e6 0x3d3c23389770921 0x7441358033003e 0xd1c0308f231262) (w 0x8c08f800101fe 0xe340c38b38803f 0x8c00f84bf1e2e 0x5543148f16803f)) (q (w 0x8c25f801f01fe 0x65a00fc01f0bfe 0x5b404f8065030e 0x6e2011c01f01fe) (w 0x2d4c120816b01da 0x10ac165801f0002 0x8c1a68e008067 0x10ac01989d31d7e))))) (q (q (q (q (w 0x37846194023803e 0x61c1a485d50782 0x3d409d83f10322 0xb2c07f824d0046) (w 0xcc032801f02da 0xa32011c9d30856 0x14d40a880ef007e 0x15a407380e901ba)) (q (w 0x7c08c84550932 0xce25f80ff0396 0xcc37a8783036d 0x8c25f800101fe) (w 0x6c00685328067 0x3fc25f8033031a 0x8c01380230002 0x8c09f8026801b))) (q (q (w 0x14d407a85688037 0x740c340278e52 0x7c0b68027051a 0x55401184bf001a) (w 0x36011801b0796 0xf2c07f84bf0011 0x63409980230036 0x6c1e584bf001a)) (q (w 0x2122004c02301fe 0x19c61a810b0ae2 0x3f40d680750e5a 0x7c0d5813100a6) (w 0x360e9800901fe 0xf2c006836310cd 0x277c02d8059023e 0x5c453881ad0356)))) (q (q (q (w 0x1cb40338c3501fe 0x3162006c01f0012 0x7b40f781d3165e 0x1cb400a80ad03e2) (w 0x7c0048c350fca 0x2c00440158002 0x2bc3258c288017 0x2c4ab84770f12)) (q (w 0x343f281e3002a 0x7c0048c350002 0x340c38520801b 0x38ac72a89fe801b) (w 0x340c987e508ee 0x400f8009186a 0x1ccc00580e0802b 0x64c3f2801512ae))) (q (q (w 0x2461a8001001a 0x87c0d5400b803e 0xb54445811f048e 0x7c004800101fe) (w 0x75c13640018016 0x2bf42b381d5046e 0x7c004800b0002 0x2611780c48003)) (q (w 0xf9a005c5bb0585 0x3607f82a3054a 0x1c5407f82630965 0x316200ac0ff0f02) (w 0x6e55d843d1742 0x7618d881d009d 0x52c50e877d09f1 0x3fc4f5866b003a)))))) (q (q (q (q (q (w 0x6c35c801d8d16 0x1c5400a86451576 0x128407f84b30f02 0x7200aceb90efe) (w 0x2e200dc53f04c6 0x5600a84a901fe 0x6c052401f9262 0x10400f84630037)) (q (w 0x5425984a11142 0xddc211401581fe 0x192c09c401f8492 0x9e0c181428047) (w 0x540088ec9002a 0x19641268bd8802b 0x1b9a019c1e902d2 0x146c07f815d08f6))) (q (q (w 0x146c07f856503fa 0x146c07f81fd0fd2 0x1cac6c54037842a 0x3b3c46283bb1d8e) (w 0x19cc2088067012e 0xb2c16a81d501fe 0x12bc1b48b42807b 0x16628d80ff03fa)) (q (w 0xb2c16a80331189 0x16e2b789128067 0x2454030c1fd1835 0x19cc3f8851706ea) (w 0x132032c3150206 0x19cc030406b83fa 0xac44d087f080c3 0x1840ff846106ea)))) (q (q (q (w 0x1b618a810303fa 0x21aa03bc3490bf5 0x16c48a409383ae 0x183c2b68059027a) (w 0x1bdc39a8a390c6e 0x146c45f8065134e 0x16618a89091e2e 0x178442e8b1d0e71)) (q (w 0x13437c86df06ea 0x7f40c4806d00c2 0x146c02c81d70ce6 0x24c08183150596) (w 0x5401980b900a6 0x1bca026c0ff037e 0xb543f883370e36 0x16e0eb81031b92))) (q (q (w 0x14c094864b0285 0x13442c40618066 0xb2c28d806100b6 0x54049831500b2) (w 0x3fc01980b900a6 0x24e200ac1d7037e 0x1e44122847907ba 0x1e2415d86fb0446)) (q (w 0x262419b81690a36 0x22f442f82890596 0x19cc49886530c96 0x5601380151142) (w 0x4476440278ace 0x5600a80270067 0x7a013c0ff0219 0x1bec27c8bd30d6e))))) (q (q (q (q (w 0x7405b401f81fe 0x98c3648ebb009b 0x2a202cc01501fe 0x10413186c9009a) (w 0x13623180ff002a 0x2dc371801d1d75 0x7600a810701fe 0x13ba02dc0150082)) (q (w 0x5407f826306a2 0x1960eb8c6c80c3 0x1d0419380610331 0x1d040eb804c80c3) (w 0x1040a18027007a 0x740114027802a 0x18400a80410286 0x5416a8041004e))) (q (q (w 0x760a181830286 0x2dc01d80db0069 0x16c62c40238a36 0x104325878d00b2) (w 0xcc00e80150efe 0x19cc5354015803a 0x282c1fc8a56803b 0xce190862e804f)) (q (w 0xa041f9822d0bed 0xc0a01ac29b0476 0x5410a831901f2 0xf603780148077) (w 0x10dc00e812503e1 0x7f40348ac11522 0x1441fd89e4803b 0x16614c8100809b)))) (q (q (q (w 0xf40ae823d07cd 0xf607f82150076 0x17fc28d867300d5 0x1a2c336405b9e2e) (w 0xe52030c48f028e 0x1841db8a9506ce 0x3fc33981fd040e 0x5400c803b03f2)) (q (w 0x16e02d85ff0a36 0x1b9c103820b0c49 0x6402d803701fe 0xde2ff851b002a) (w 0x16e00a811d0c4d 0xdbc284846905b5 0x3c5c0a38b5b1a5e 0x96c78b4069806e))) (q (q (w 0xa7c33c406980d2 0x305c2da82ed06a6 0x5400c86731e2e 0x1b603480370bfe) (w 0x7b40768b3b02a5 0x504051809d034a 0x305c1f3829f1cce 0x542ff801901fe)) (q (w 0x6440ad807080df 0x68c04b81ed01da 0x3ac1aa80a3013a 0x5428d822905da) (w 0x64034806d00de 0x1a601b85ff002a 0xdec31b890d15a1 0x2454489870f0ade))))))) (q (q (q (q (q (q (w 0x1b67918889117e 0x1b429b80611e2d 0x3fc01b851b1c2a 0x17fc02d800500d2) (w 0xed4273871080b7 0xdec29b85a715a2 0x244c0da823f0b7a 0x19cc44488bf122a)) (q (w 0x3fc70a80150032 0x1a401b85ff0a36 0x375c176893100c3 0x17fc00a8019023a) (w 0x188c055406f80b6 0x23ec3978c2f012e 0x222448a891307ce 0x5400c80611e46))) (q (q (w 0x1b429b85790c1e 0x146c01b8069000a 0x1bc07f8e150bfe 0x2dc78b893100b6) (w 0x45c05081e2800b 0x1f0c162802b0b56 0xec1dd817f08ea 0x5407f8673042a)) (q (w 0x6400e87968057 0xd42e7401d802a 0x64339804d003a 0x3643cb8005002a) (w 0x6400287970056 0x7f40ff401d802a 0xd243804035800a 0x1e5c026803507ce)))) (q (q (q (w 0x3fc00a8019000a 0x225c309401d803a 0xac00e80d8806f 0x1400a80190f2e) (w 0x280c23980b0803b 0x1140d28157029e 0x8ec14d8a630f4e 0x19cc19483e70816)) (q (w 0x6401e800501fe 0x28c728402b802a 0x14414f89e5030a 0x6407f80350056) (w 0xae00e851b002a 0x10a40f7816f0d35 0x17a407f83e70476 0x7f43f4403b8ce6))) (q (q (w 0xac01a803b0416 0x1400a801901fe 0x35a00ec01d0a36 0x10400d82630296) (w 0xcc01181548037 0x540028019003a 0x290c5fa82388047 0xae00a80ff09f2)) (q (w 0xd2411d80370f2d 0xac1f380150032 0x10407f80050046 0x17ec0b48033803a) (w 0x8c01583e70692 0x6407f801d0082 0x20a00ec005002a 0x39c02f81730b86))))) (q (q (q (q (w 0x1bec1bb8bd309be 0x8e00a81f503f2 0x8ec3398027009d 0x9846ec8172804f) (w 0x9c0418671032a 0x3fc33983e70476 0x198c26f40358046 0x90436d835701ce)) (q (w 0xfe403981ed002e 0x8c1248af5014e 0xd4369808303e6 0x1400a80190f2e) (w 0x2fd40894023803a 0x137c0f38a2d05ce 0x68c0d082850672 0x2f4c124837702de))) (q (q (w 0x19cc0ff86fb119a 0x79a01bc01501fe 0x5fc64f862b02de 0xee00a80ff0776) (w 0x25bc14280211455 0x6540b781a30342 0x8ec01d83290ce2 0x17a400a80ff07ce)) (q (w 0x2bd2010c673006e 0x1162f4803d811e 0x8c01b80210ce6 0x5400c8005003a) (w 0x6401a8796809b 0x222a01ac005002a 0x17a401d86710532 0x7c1f3823b006a)))) (q (q (q (w 0x3fc339804d0082 0x7400280150032 0x1bec1a2893e803f 0xd246ec81c2806b) (w 0xd407f83e70c2e 0x5400c8005003e 0x5e3b88016809b 0x20c0728af5014e)) (q (w 0x1e5c026804f8da6 0x64002801d003e 0x1dc1f3404d802a 0x17a401e805181fe) (w 0x7c01a804d02d2 0x1400a80190ce6 0x9c5478670803f 0x1e5c3398deb0476))) (q (q (w 0x5400c8005006a 0x1e5c0198023009e 0x7c00280150032 0xec00d84628047) (w 0x22840108deb0476 0x7401b85e9003e 0x8c00a8019000a 0xdc022401b8ce6)) (q (w 0x8c00a8019000a 0x5a4028401d8ce6 0x8c01b801d0036 0x1600280150032) (w 0xb400240198d5e 0x26c18e84b08037 0xa40bf81e9049a 0x252200ec005002a)))))) (q (q (q (q (q (w 0x121c01886730b6e 0x7e00a8005099e 0x11fc750864b00f5 0x8600285150022) (w 0x2bd40ba808d002d 0x394010805907ce 0xbc01a801d01fe 0x5e00d8019000a)) (q (w 0x11fc38c837b01ed 0x740be810f0a2a 0x2e4002802f0032 0x95c1f3402181fe) (w 0x5407f8673001a 0x330411a4023800a 0xfc0118a430b5e 0x7c5a68535051a))) (q (q (w 0x14018801501fe 0x155407b8c2c803f 0x3214469837b0526 0x4400f8c6f1506) (w 0x3fc05c810f010e 0xbc00c801d02fa 0x5c0338021000a 0x7c6bd40178036)) (q (w 0x145400d80170b16 0x64002802f0a26 0x5340108066802f 0x34473f8e3b0eba) (w 0x26ac07f83e70ce6 0x6401580410c2e 0x134429a8513005e 0x140188015002e)))) (q (q (q (w 0x342e2401b8036 0x13ec00d858b1af6 0x104015853507ce 0x3fc339801709a2) (w 0x144c28a8031002a 0x30ec00c8005005e 0x1600285150022 0x294a006c5cd00d5)) (q (w 0x332008c067000a 0x56329819d005a 0x67400a802d1d7d 0x2e5c1188232802b) (w 0x5e17c81fd0d46 0x11a00cc5630eed 0x6e00280e30352 0x7da00ec005017d))) (q (q (w 0x80c375401f92d2 0x14040e582170ad2 0x145834021800a 0x256c1d189488047) (w 0x6742ff40278b6a 0x30bc2d886ba8053 0x6740aa8029000a 0xa679181bd0382)) (q (w 0xae00584e50149 0x379c3db82590ee5 0x8443b5402f9b82 0xce5d482f88063) (w 0x142988aa70889 0xde26a8562806b 0xee04481db0d1d 0xf6402872f1c31))))) (q (q (q (q (w 0xfe37986c101a9 0x19d2020c0050a65 0x142024045800a 0x13e00281ae809b) (w 0x6b2028c0050355 0x143504059800a 0x17e00289e280b7 0x1c92030c0050fb9)) (q (w 0x142744069800a 0x1b600280bc80d7 0x303a037c0051915 0x145bc4071800a) (w 0x1de0028d5680e7 0x2a8203dc0050b41 0x1471c4083800a 0x2260028936810f))) (q (q (w 0x258a046c005024d 0x146b1408f800a 0x2560028a188127 0x110a04dc0050255) (w 0x146b7409d800a 0x28600282fc813f 0x143a051c0051775 0x1466640a7800a)) (q (w 0x18e00280628153 0xd3a055c0050f05 0x140d340af800a 0x2c6164818e800b) (w 0x2b205ec07500b1 0x25c03340ad84de 0x2fe13788e4812f 0x86a062cc2700cd)))) (q (q (q (w 0x1bc03340c784de 0x32e1378d6480df 0x23a066c26f0c11 0x9bc017408f84de) (w 0x25604a8066805f 0x147a067c26f1719 0x9bc04d40d184de 0x27e04f80668137)) (q (w 0x19a06ac26f0de1 0xf7c03340d78e5e 0xf601e806681b3 0x1aea033c0010171) (w 0x14206dc913139e 0xa448440dd822a 0xb74037803c81bf 0x132070c0df05de))) (q (q (w 0x1cec1ba8a050ae6 0x1a4451280e39806 0x403381d91086 0x15bc07082050526) (w 0x213c429883d1046 0xa41778847109a 0x2312014c5d507c6 0x37c177803d00de)) (q (w 0x2640718636807b 0x285448a826b0ade 0xc442ea82ef0526 0x19c25386531226) (w 0xa406f803d1262 0xda014c8891e46 0xde44987810966 0x9aa01ec0d90189)))))))) (q (q (q (q (q (q (q (w 0x1bc01e8115013e 0x1c8a01ec1d7057a 0x1fd408a8051013e 0x23bc1bd803700de) (w 0xf445a88b71106 0x40338f230622 0x37c17780d70052 0x1b6201bc8891656)) (q (w 0x25f415a821d000e 0x1c4c38883c70d82 0x27b4329804b010a 0x15bc10289e90d0e) (w 0x219c33388591b92 0x20f43f1886510be 0x28dc1978944800f 0xdec36686c11082))) (q (q (w 0x8143488c030e7e 0x244c25383110ade 0x40338007122a 0x6ea01ec029006e) (w 0x1fc1e384a50956 0x184460181090222 0xa4c1bd82ad0aaa 0x22dc629888311de)) (q (w 0xf43f988b1116a 0x403380070622 0x222401b802905de 0x372014c095000f) (w 0x9c026403782ca 0x9ac2e584310132 0x3772013c00701be 0x51473b825b054a)))) (q (q (q (w 0xd640698634807b 0x1c4c47386cd0e6a 0x2ec143803d0b7e 0x300a01ec31100ce) (w 0x307c2b688bf06f6 0x129c48a8205007a 0xbc29b80670622 0x1c01480271262)) (q (w 0x1e78b88891e46 0x62013c0371115 0x12b426a40199b92 0x36a014c37b0ac6) (w 0xfd201bc205071a 0xa546018c2f0942 0xdc45f856f06f6 0x244c7918311040a))) (q (q (w 0x37c0088067122a 0x11244a44037800e 0x16d4104820f1552 0x3c5c00380370b96) (w 0x8e419d40079112 0x61c01540378c32 0x151c282800a8057 0x166400d400b806e)) (q (w 0x1e05b80068037 0xde3d981cd0ed1 0x31a01eceef0f45 0x3f408d848506ea) (w 0x1a8c11380be8097 0x1360fe85d30656 0x2844037c2250ed5 0x12a03fc157168a))))) (q (q (q (q (w 0x80403f80fd0a92 0x26a4025408585de 0x9ec2b681570d22 0x129c2b380850d46) (w 0x19c0fe85d303ae 0x12e18882ef009a 0x4b406382670d7d 0x3f408a811b05ee)) (q (w 0x31242e9820100fe 0x7f4017804d002a 0xbbc003836b0022 0x4542f880b0810b) (w 0x7d40f981570196 0x174c0428d5d04f6 0xbc02680151892 0x1c1b5801103fa))) (q (q (w 0x12c498408585de 0x7f401780151892 0x1c00080330022 0x4b2025cf2306d6) (w 0x56408a80f508be 0x159c042830b02ae 0x12c45d806303ae 0x5462480331e46)) (q (w 0x7f4017804d0002 0xbbc003836b0022 0x2dc78b8007005a 0x36401381d4800f) (w 0x14044594015812e 0x9e00089c70106 0x14044e081810069 0x1cc264805e805f)))) (q (q (q (w 0xd632a85df041e 0xe601c80071791 0x24c2025c98f0ee9 0x14c06f8089011a) (w 0x2bc4a5405f800e 0x28c0b38075002a 0x24420e80770126 0x39dc44581d50192)) (q (w 0x1c02980670072 0x3a6200ac0df00be 0x21c051804b0ca6 0x23c717808b14e2) (w 0x3c8c00380530112 0x12e06f80150022 0xf9a01ec64b0079 0x7940178a7d06a2))) (q (q (w 0x189c068817915aa 0x114013811d0146 0x23c79180010072 0x12c78b800700a6) (w 0x5606f80150022 0xbe03b80871c5d 0x28c02b83311c5d 0x22401782d50126)) (q (w 0x1c02980df002a 0xb41358015005a 0x1e05b8913002a 0x15a200ac0c310cd) (w 0xbe1fa820d098e 0xcb4003c023000d 0x12e37d80068073 0x1a02bc345000d)))))) (q (q (q (q (q (w 0x934003405f8486 0x20e120800680ef 0x1a042c171000d 0x5bc003408782d2) (w 0x23619c80068113 0x1a049c33f000d 0xd040034095869a 0x27e0bf8006812f)) (q (w 0x18202dc05b000d 0x2adc00340618072 0x2c61628006815f 0x297205bc447000d) (w 0x32b400340bf8072 0x31661a80068187 0x1a064c4f9000d 0x33400340cb8a76))) (q (q (w 0x34e34e8006819b 0x1a06bc851000d 0x226400340d9919a 0x3763c4800681b7) (w 0x1a06fc1b1000d 0x27ac003409d813a 0x38e663800681c3 0x19fa072c659000d)) (q (w 0x1ab400340398072 0x3a6475800681cf 0x1a06ac0d5000d 0x186c00340eb8776) (w 0x2a6054800681db 0x1a077c21f000d 0x11dc00340f18326 0x3d61b1800681e7)))) (q (q (q (w 0x1a02ec05d000d 0x7a4003405580aa 0x16002800681f3 0x21aa003c0ef017d) (w 0x36c6c540198032 0x35a05fcde70b6a 0x2aa06bc5d50782 0xba40c640ab8942)) (q (w 0x16200dc01b1336 0x3d4433408b8116 0x75402d842081b7 0x14402c80250132) (w 0xa54433402581e2 0x209442c88650eaa 0x15409a80cc8133 0x1a407680050056))) (q (q (w 0x1df404940058022 0x19ac02580c90b36 0x6cc05280e1064e 0x12e1f082630a7e) (w 0xb2c02ac8ed08d5 0x98c002802b0096 0x3a41ce8020800b 0x141658155008e)) (q (w 0x219401f8018800b 0x2ac24240198eee 0xdec17b86bf15b2 0x12e400c8e0f040a) (w 0x17641ea80a11072 0x19c0aa8053008e 0x4403482cb0002 0x8464080788043))))) (q (q (q (q (w 0x6f4764403f800a 0x19743668a368127 0x15bc31b89510e7e 0x1f4418b80430526) (w 0x12e401f8e0f0126 0x19c0aa80470142 0x1e403482cb0046 0x1600880050042)) (q (w 0x2172010c02b18dd 0x1416a80a900ca 0x31ba01fc77710be 0x8405c8099005e) (w 0x14008802300d2 0x30c02c4021807e 0x31410c802f81b6 0x2194102856f1022))) (q (q (w 0x10e4338011005a 0x10c05c802d0031 0x209442c80050022 0x8c010886b007e) (w 0x374c59980d48033 0x4407680b700d2 0x86637809f01b2 0x2c44ae82011021)) (q (w 0x216400881310136 0x219c01688650ade 0x86010886b0046 0x3ac59980d1009d) (w 0x4406c802d0042 0x1400c803f013e 0xb0c06e85088033 0x164c2cf865b1552)))) (q (q (q (w 0x8602283e10096 0x84638873d0031 0x142a010c0050002 0x405c80690e7a) (w 0x8c00880190042 0x98c02a804a8043 0x3a8405087a2807f 0x4a40e481d30c96)) (q (w 0x64000803f1d92 0xac5e340438042 0xac01f8bc68057 0x33a015c0210086) (w 0x2ec05f89fd07ea 0x442da801f09b2 0xdec160401f8b96 0x72408187ab0f3e))) (q (q (w 0xdc43c2403f80ce 0x18c250803f0ef6 0x9c05483f5002a 0x440338019000a) (w 0x22b42b78028802b 0x234c642864b1102 0x5476480670252 0x3b0200ac8390042)) (q (w 0x3a6405380d300ae 0x4a4750864b087e 0x14010801903a6 0x172c00f8ec9002a) (w 0x14000802d002a 0x56029802b0042 0x79c59980e7009d 0x364034808f01d6))))))) (q (q (q (q (q (q (w 0x54000809f0022 0x31a002c06d000a 0x1d9c1c08b970062 0x7f427183e901c6) (w 0x17541f1809d0022 0x15341c780b4802b 0x32c06b80e30106 0x562ea81fd002a)) (q (w 0xcec07085bd15ed 0xf8400282390366 0x219c2b788108033 0x142688018803f) (w 0x2e00580048033 0xdd41e985810665 0x360c64d8ebf01ee 0x5400680e30196))) (q (q (w 0x400881fd0ba6 0x19c08781550016 0x1a640af819e801b 0x154c1cb87130072) (w 0xc4c342870903be 0x119463f4021861a 0x23d4376840f03ba 0x9d420d84190d52)) (q (w 0xdac010828b084e 0x44102856f1216 0x31fa010c10f094e 0x77c229855313ce) (w 0x1a140f5870903c2 0x242c186831306d6 0x9e0878011040a 0x31fc1be84dd03f5)))) (q (q (q (w 0x1c7c39389a712ea 0x18c44934029821e 0x344c2f382550792 0x1f4013828b0052) (w 0x43c2b780210102 0x19ba010c011094e 0x3afa009c5b50026 0x217c006853d0042)) (q (w 0x195403387e310c2 0x4c4b9800b039e 0x5a006c155012a 0x143518e370012) (w 0x562004c5d303fa 0x844112807f0ffe 0x38c0658deb0012 0x174c00a8033009a))) (q (q (w 0x4002801103fa 0x254009800b13a6 0xf24001400982aa 0x12945028d150bce) (w 0x242c4f883790d7a 0x314c47782ad05ee 0xa4c45880090a7a 0x43c00681c50622)) (q (w 0x19c02989d30166 0x4c4b9800b039e 0xe0088155012a 0x9d449380490075) (w 0x444084837b0d1a 0x1a444858c030e7e 0xa4c25382050ade 0x31243e487cf1426))))) (q (q (q (q (w 0x25cc00187b50f7e 0x25400581cf0026 0x2cc1b581550022 0xe033805313a6) (w 0xc638400998de 0xc61d8009038a 0x45c09081e28007 0x189c0374009800a)) (q (w 0x17c00480b1060a 0x1404f80f900ee 0x292c4bf874e8013 0x31a44ef80990812) (w 0xb4050807b1af6 0x14c03380110036 0x140048003003a 0xb4642400b82aa))) (q (q (w 0x24001800500ba 0xc44160400d82aa 0x43c1bd8e9b11a6 0x31bc0068c7500ce) (w 0x7402e800b0022 0x240298003000a 0x1654750400b82aa 0x704005800500ba)) (q (w 0x24001805d18de 0x17461d800502aa 0x140aa80090006 0x2602e80048007) (w 0x1c4082808b0e39 0x2d54003400b801e 0x104c4bf400d804a 0x1c0c3f5806100ea)))) (q (q (q (w 0x1c4008808b00b2 0x3e05c800500b6 0x21404181e70ab5 0x22c00787f48027) (w 0x2164102801e801f 0x56412886510d6 0x3a005c00b0009 0xa4c003800500e2)) (q (w 0x44038800b005e 0x16c006800100d2 0x2f2003c003000a 0x39dc20e897f010e) (w 0x1c04889df1116 0x440338053001a 0x8c0348003000a 0x4401a8014800f))) (q (q (w 0x141c680190396 0xa54446400b800e 0x4a006c8cb11a2 0x2bc66780590236) (w 0x36c72c400f800a 0x1aa00ac0af005e 0x1cc10783ff0992 0x2340438356802f)) (q (w 0x78c0f781f1012e 0x6e5aa80f10106 0x267a00fc02d000d 0x1441a182b101fa) (w 0x2b400980df01b2 0x20b43b040218022 0x8e3b188490eb2 0x1eb43d582950f3d)))))) (q (q (q (w 0x333a012c067039a 0xb0413a80fd00ea 0x8c1bd87130d1a 0x1d8c42487590ec2) (w 0x72c03389df004a 0x7c0058311000a 0x2403180530022 0x5c00180070032)) (q (w 0x34a2004c005000e 0x2bc038801314e2 0x92005c001000a 0x84525811b01e6) (w 0x1ac4020830b0812 0x14057801109a2 0x3c03a805300ce 0xf401b40138002))) (q (q (w 0x304188800c802f 0x5c079811b0042 0x4057800f0026 0x1400a805300ce) (w 0x2400589df003e 0x60088003000e 0x24005801718dd 0x1c0008005003a)) (q (w 0xe3400d40018006 0x1400380af0002 0x39c05140018006 0x169404280891c5e) (w 0x404f811d01ca 0x50006 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h59 h61 h95 h96 h97 h109 h117 h123 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4015,(R u1 Z12 1),(R u1 Z12 1)⟩,Z917,Z2007,Z2947⟩,⟨⟨Z317,(R Z4104 u109 109),Z317,Z317⟩,(R Z1179 u95 95),(R (R Z2191 u47 47) u59 59),Z3325⟩,⟨Z519,Z1381,Z2371,Z3764⟩,⟨Z704,Z1778,Z2683,Z3931⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4033,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z981 18),Z2039,Z3004⟩,⟨⟨Z342,(R Z4124 u109 109),Z342,Z342⟩,Z1218,Z2223,Z3496⟩,⟨Z546,Z1430,(R u16 Z2450 16),Z3828⟩,⟨Z763,(R u98 Z1827 98),(R u117 Z2745 117),Z3950⟩⟩,⟨⟨⟨Z186,Z4053,Z186,Z186⟩,Z1057,Z2058,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z392,Z4148,Z392,Z392⟩,Z1273,Z2257,Z3579⟩,⟨(R u16 Z571 16),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨(R u16 Z785 16),(R u117 Z1894 117),Z2793,Z3967⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4071 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1113 82),Z2117,Z3220⟩,⟨(R u65 Z446 65),(R u82 Z1325 82),(R u61 Z2293 61),Z3684⟩,⟨Z633,(R u34 (R u1 Z1669 1) 34),(R Z2641 u123 123),Z3912⟩,⟨(R u82 (R u65 Z859 65) 82),Z1955,(R (R Z2880 u55 55) u64 64),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4019 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,Z949,Z2011,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z322,Z4110,Z322,Z322⟩,Z1184,Z2197,Z3335⟩,⟨Z528,(R (R Z1393 u95 95) u123 123),(R Z2377 u109 109),Z3774⟩,⟨Z714,Z1782,Z2693,Z3937⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4038,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),Z2043,Z3015⟩,⟨⟨Z346,(R Z4129 u109 109),Z346,Z346⟩,(R Z1230 u96 96),Z2230,Z3539⟩,⟨Z551,(R Z1442 u96 96),Z2463,Z3832⟩,⟨(R Z772 u80 80),(R u98 Z1837 98),(R (R u117 Z2751 117) u125 125),Z3954⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4057,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u117 Z1064 117),Z2063,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z402,Z4154,Z402,Z402⟩,Z1282,Z2262,Z3617⟩,⟨Z601,Z1534,(R u98 (R u82 Z2583 82) 98),Z3896⟩,⟨(R u16 Z789 16),(R u34 Z1917 34),Z2805,Z3972⟩⟩,⟨⟨⟨Z281,(R Z4076 u96 96),Z281,Z281⟩,(R u82 Z1120 82),(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z452 65),(R u82 Z1332 82),Z2330,Z3706⟩,⟨Z647,(R u98 Z1736 98),(R Z2645 u123 123),Z3917⟩,⟨(R u18 Z896 18),(R (R Z1983 u47 47) u55 55),Z2891,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4024 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,Z953,Z2017,Z2990⟩,⟨⟨Z331,(R Z4114 u109 109),Z331,Z331⟩,Z1190,Z2209,Z3424⟩,⟨Z532,Z1401,(R u127 Z2414 127),Z3791⟩,⟨(R Z718 u80 80),Z1792,Z2699,Z3941⟩⟩,⟨⟨⟨Z139,Z4043,Z139,Z139⟩,(R u82 Z1010 82),Z2047,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z352,Z4133,Z352,Z352⟩,Z1235,Z2240,Z3553⟩,⟨Z557,Z1478,(R (R Z2485 u80 80) u128 128),Z3849⟩,⟨(R Z776 u95 95),(R u98 Z1841 98),Z2768,Z3959⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4062,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1077 18),Z2076,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R u1 Z420 1),Z4163,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1290 18),Z2268,Z3632⟩,⟨(R Z613 u80 80),Z1546,(R (R Z2615 u55 55) u59 59),Z3901⟩,⟨(R u16 Z793 16),(R u98 Z1937 98),(R u127 Z2841 127),Z3977⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4081,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),(R Z3228 u125 125)⟩,⟨Z491,Z1349,Z2339,Z3722⟩,⟨Z658,(R u98 Z1742 98),Z2653,Z3922⟩,⟨(R u82 Z903 82),Z1988,Z2904,(R Z3998 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4028,(R u1 Z99 1),(R u1 Z99 1)⟩,Z963,Z2025,Z2997⟩,⟨⟨Z335,Z4120,Z335,Z335⟩,Z1211,(R Z2219 u123 123),Z3467⟩,⟨Z542,Z1423,(R u127 Z2427 127),Z3816⟩,⟨Z722,(R Z1796 u97 97),(R u117 Z2732 117),Z3945⟩⟩,⟨⟨⟨Z175,Z4048,Z175,Z175⟩,(R Z1048 u53 53),Z2054,Z3111⟩,⟨⟨Z382,Z4138,Z382,Z382⟩,Z1265,Z2253,Z3572⟩,⟨Z562,(R (R Z1495 u95 95) u125 125),(R Z2513 u53 53),Z3861⟩,⟨(R u16 Z781 16),Z1867,(R u117 Z2783 117),Z3963⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4067 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1103 82),Z2094,(R u61 Z3183 61)⟩,⟨⟨(R u65 Z437 65),Z4167,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1316 82),Z2273,Z3665⟩,⟨(R Z617 u80 80),(R (R Z1628 u31 31) u64 64),Z2623,Z3906⟩,⟨(R u16 Z797 16),(R u98 Z1944 98),(R u127 Z2849 127),Z3981⟩⟩,⟨⟨⟨Z309,Z4091,Z309,Z309⟩,Z1156,(R u98 Z2163 98),Z3318⟩,⟨(R Z509 u66 66),(R (R Z1367 u31 31) u59 59),Z2367,Z3760⟩,⟨(R Z669 u109 109),Z1754,Z2679,Z3926⟩,⟨(R u82 Z910 82),Z1999,(R Z2910 u128 128),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4016,(R u1 Z14 1),(R u1 Z14 1)⟩,Z922,Z2008,Z2948⟩,⟨⟨Z318,Z4105,Z318,Z318⟩,(R Z1180 u95 95),(R (R Z2193 u47 47) u59 59),Z3327⟩,⟨Z522,(R (R Z1389 u95 95) u123 123),Z2374,Z3765⟩,⟨Z705,Z1779,Z2690,Z3933⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z997 82),Z2040,Z3007⟩,⟨⟨Z343,(R Z4125 u109 109),Z343,Z343⟩,Z1224,Z2224,Z3517⟩,⟨Z547,Z1436,(R u16 Z2453 16),Z3829⟩,⟨Z765,(R u98 Z1828 98),(R (R u117 Z2747 117) u125 125),(R Z3951 u109 109)⟩⟩,⟨⟨⟨Z187,Z4054,Z187,Z187⟩,(R u117 Z1058 117),Z2059,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z395,Z4150,Z395,Z395⟩,Z1274,Z2258,Z3613⟩,⟨(R u16 Z572 16),Z1500,(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨(R u16 Z786 16),(R (R Z1900 u97 97) u109 109),Z2794,Z3969⟩⟩,⟨⟨⟨Z244,(R Z4072 u96 96),Z244,Z244⟩,(R u82 Z1114 82),(R u34 Z2122 34),Z3221⟩,⟨(R u65 Z447 65),(R u82 Z1328 82),(R u61 Z2295 61),Z3686⟩,⟨Z634,(R u34 Z1723 34),(R Z2642 u123 123),Z3914⟩,⟨(R u82 (R u65 Z862 65) 82),Z1958,(R (R Z2881 u55 55) u64 64),(R Z3987 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4020,(R u65 Z25 65),(R u65 Z25 65)⟩,Z950,Z2013,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z328,Z4111,Z328,Z328⟩,Z1186,Z2198,Z3337⟩,⟨Z529,Z1394,(R Z2378 u109 109),Z3784⟩,⟨Z715,Z1789,Z2695,Z3938⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4039,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),Z2044,Z3016⟩,⟨⟨Z348,(R Z4130 u109 109),Z348,Z348⟩,(R Z1232 u96 96),Z2231,Z3540⟩,⟨Z554,(R Z1446 u96 96),Z2466,Z3842⟩,⟨(R (R Z773 u80 80) u95 95),(R u98 Z1838 98),(R (R u117 Z2752 117) u125 125),Z3955⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4058,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u117 Z1065 117),Z2064,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨(R Z403 u80 80),Z4156,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1285,Z2265,Z3618⟩,⟨Z605,Z1535,(R u98 (R u82 Z2586 82) 98),Z3897⟩,⟨(R u16 Z790 16),(R u34 Z1922 34),(R u127 (R u117 Z2834 117) 127),Z3973⟩⟩,⟨⟨⟨Z287,(R Z4077 u96 96),Z287,Z287⟩,(R u82 Z1121 82),(R u98 Z2151 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z455,(R u82 Z1334 82),Z2331,Z3716⟩,⟨Z650,(R u98 Z1737 98),(R Z2646 u123 123),Z3918⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1984 u47 47) u55 55),Z2897,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4025,(R u65 Z31 65),(R u65 Z31 65)⟩,Z960,Z2019,Z2992⟩,⟨⟨Z332,Z4115,Z332,Z332⟩,Z1191,Z2211,Z3463⟩,⟨Z534,Z1403,(R u127 Z2416 127),Z3792⟩,⟨(R Z719 u80 80),(R Z1793 u97 97),(R u117 Z2727 117),Z3942⟩⟩,⟨⟨⟨Z172,Z4044,Z172,Z172⟩,(R u82 Z1011 82),Z2051,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z353,Z4134,Z353,Z353⟩,Z1247,Z2242,Z3555⟩,⟨Z558,Z1479,(R (R Z2486 u80 80) u128 128),Z3854⟩,⟨(R u16 Z778 16),Z1850,(R Z2778 u53 53),Z3960⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4063,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1081 18),Z2077,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨(R u1 Z421 1),Z4164,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1293 18),Z2269,Z3635⟩,⟨(R Z614 u80 80),(R Z1547 u96 96),(R (R Z2616 u55 55) u59 59),Z3902⟩,⟨(R u16 Z794 16),(R u98 Z1938 98),(R u127 (R u117 Z2843 117) 127),Z3978⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4083 u109 109),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2158 98),(R u127 Z3260 127)⟩,⟨Z497,(R (R Z1363 u31 31) u59 59),Z2341,Z3724⟩,⟨(R Z666 u109 109),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2655,Z3923⟩,⟨(R u82 Z906 82),Z1993,(R Z2906 u128 128),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4030,(R u1 Z102 1),(R u1 Z102 1)⟩,Z964,Z2028,Z2998⟩,⟨⟨Z336,Z4121,Z336,Z336⟩,Z1212,(R Z2220 u123 123),Z3488⟩,⟨Z543,Z1424,(R u127 Z2428 127),Z3817⟩,⟨(R Z723 u80 80),(R Z1798 u97 97),(R u117 Z2733 117),(R Z3946 u96 96)⟩⟩,⟨⟨⟨Z176,Z4049,Z176,Z176⟩,Z1051,Z2055,Z3112⟩,⟨⟨Z383,Z4139,Z383,Z383⟩,Z1267,Z2254,Z3575⟩,⟨Z563,(R (R Z1496 u95 95) u125 125),(R u117 Z2525 117),Z3862⟩,⟨(R u16 Z782 16),(R Z1877 u53 53),(R u117 Z2787 117),Z3964⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4068 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1107 82),Z2100,(R u61 Z3185 61)⟩,⟨(R u65 Z440 65),(R u82 Z1319 82),Z2275,Z3670⟩,⟨Z618,(R u34 (R u1 Z1663 1) 34),Z2624,Z3907⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),(R u127 Z2850 127),Z3982⟩⟩,⟨⟨⟨Z310,Z4095,Z310,Z310⟩,Z1168,Z2166,Z3319⟩,⟨(R Z510 u66 66),Z1369,Z2368,Z3761⟩,⟨(R Z670 u109 109),Z1763,Z2680,Z3928⟩,⟨(R u82 Z912 82),Z2002,(R Z2911 u128 128),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4017,(R u1 Z16 1),(R u1 Z16 1)⟩,Z935,Z2009,Z2958⟩,⟨⟨Z319,Z4107,Z319,Z319⟩,(R Z1181 u95 95),(R (R Z2195 u47 47) u59 59),Z3328⟩,⟨Z524,(R (R Z1390 u95 95) u123 123),Z2375,Z3771⟩,⟨Z706,Z1780,Z2691,Z3934⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4035 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z998 82),Z2041,Z3010⟩,⟨⟨Z344,(R Z4126 u109 109),Z344,Z344⟩,Z1227,Z2226,Z3525⟩,⟨Z548,Z1440,(R (R Z2456 u47 47) u64 64),Z3830⟩,⟨Z768,(R u98 Z1829 98),(R (R u117 Z2748 117) u125 125),Z3952⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4055 u109 109),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u117 Z1059 117),Z2060,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z400 u80 80),Z4151,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1277,Z2259,Z3614⟩,⟨Z595,Z1532,(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨(R u16 Z787 16),Z1905,Z2795,Z3970⟩⟩,⟨⟨⟨Z275,(R Z4073 u96 96),Z275,Z275⟩,(R u82 Z1115 82),(R u34 Z2125 34),Z3222⟩,⟨(R u65 Z449 65),(R u82 Z1329 82),(R u61 Z2296 61),Z3688⟩,⟨Z645,(R u34 (R Z1729 u2 2) 34),Z2643,Z3915⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1979 u47 47) u55 55),(R (R Z2883 u55 55) u64 64),(R Z3988 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4022,(R u65 Z26 65),(R u65 Z26 65)⟩,Z951,Z2014,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z329,Z4112,Z329,Z329⟩,Z1187,Z2200,Z3339⟩,⟨Z530,Z1398,(R Z2379 u109 109),Z3787⟩,⟨Z716,Z1790,Z2696,Z3939⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4040 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1008 82),Z2045,Z3017⟩,⟨⟨Z349,(R Z4131 u109 109),Z349,Z349⟩,(R Z1233 u96 96),Z2233,Z3542⟩,⟨Z555,Z1447,(R Z2482 u128 128),Z3847⟩,⟨(R (R Z774 u80 80) u95 95),(R u98 Z1839 98),Z2753,Z3957⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4059,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u117 Z1069 117),Z2065,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R Z404 u80 80),Z4157,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1286,Z2266,Z3619⟩,⟨Z611,Z1536,(R u98 (R u82 Z2587 82) 98),Z3899⟩,⟨(R u16 Z791 16),(R u98 Z1932 98),(R u127 Z2837 127),Z3974⟩⟩,⟨⟨⟨Z288,(R Z4078 u96 96),Z288,Z288⟩,Z1126,(R u98 Z2152 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z486,Z1337,Z2332,Z3719⟩,⟨Z652,(R u98 Z1739 98),Z2647,Z3919⟩,⟨(R u82 Z901 82),Z1985,Z2898,Z3996⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4026,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z961,Z2020,Z2994⟩,⟨⟨Z333,Z4117,Z333,Z333⟩,Z1192,(R Z2217 u123 123),Z3464⟩,⟨Z539,Z1404,(R u127 Z2418 127),Z3810⟩,⟨(R Z720 u80 80),(R Z1794 u97 97),(R u117 Z2729 117),Z3943⟩⟩,⟨⟨⟨Z173,Z4046,Z173,Z173⟩,(R u82 Z1012 82),Z2052,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u16 Z362 16),Z4135,(R u16 Z362 16),(R u16 Z362 16)⟩,Z1260,Z2250,Z3559⟩,⟨Z560,Z1481,(R (R Z2487 u80 80) u128 128),Z3858⟩,⟨(R u16 Z779 16),Z1852,(R u117 Z2781 117),Z3961⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4064,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1083 18),Z2089,Z3177⟩,⟨⟨(R u1 Z423 1),Z4165,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1303 18),Z2270,Z3639⟩,⟨Z615,(R Z1548 u96 96),(R (R Z2619 u55 55) u59 59),(R Z3903 u96 96)⟩,⟨(R u16 Z795 16),(R u98 Z1942 98),(R u127 (R u117 Z2846 117) 127),Z3979⟩⟩,⟨⟨⟨Z300,Z4085,Z300,Z300⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2160 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z498,(R (R Z1364 u31 31) u59 59),Z2343,Z3756⟩,⟨(R Z667 u109 109),Z1746,Z2665,Z3924⟩,⟨(R u82 Z907 82),Z1995,(R Z2907 u128 128),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4031,(R u65 Z115 65),(R u65 Z115 65)⟩,Z966,Z2031,Z3001⟩,⟨⟨Z340,Z4122,Z340,Z340⟩,Z1214,(R Z2221 u123 123),Z3493⟩,⟨Z544,Z1428,(R Z2430 u109 109),Z3823⟩,⟨Z724,Z1799,(R u117 Z2736 117),Z3947⟩⟩,⟨⟨⟨Z184,(R Z4050 u96 96),Z184,Z184⟩,Z1052,Z2056,Z3113⟩,⟨⟨Z386,Z4140,Z386,Z386⟩,Z1268,Z2255,Z3577⟩,⟨Z564,(R (R Z1497 u95 95) u125 125),(R Z2538 u97 97),Z3863⟩,⟨(R u16 Z783 16),(R u117 Z1881 117),(R u117 Z2788 117),Z3965⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4069 u96 96) u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1108 82),Z2106,(R u61 Z3186 61)⟩,⟨(R u65 Z441 65),(R u82 Z1322 82),(R u61 Z2282 61),Z3680⟩,⟨Z622,(R u34 (R u1 Z1666 1) 34),Z2630,(R Z3908 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1949 98),(R u127 Z2852 127),Z3984⟩⟩,⟨⟨⟨Z314,Z4099,Z314,Z314⟩,(R Z1176 u95 95),Z2170,Z3321⟩,⟨Z512,Z1370,Z2369,Z3762⟩,⟨Z702,Z1766,Z2681,Z3929⟩,⟨(R u82 Z914 82),Z2005,Z2912,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4018,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z948,Z2010,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z320,Z4108,Z320,Z320⟩,Z1182,(R (R Z2196 u47 47) u59 59),Z3333⟩,⟨Z525,(R (R Z1392 u95 95) u123 123),(R Z2376 u109 109),Z3773⟩,⟨Z707,Z1781,Z2692,Z3936⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z999 82),Z2042,Z3013⟩,⟨⟨Z345,(R Z4127 u109 109),Z345,Z345⟩,(R Z1229 u96 96),Z2229,Z3536⟩,⟨Z550,(R Z1441 u96 96),Z2462,Z3831⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1836 98),(R (R u117 Z2750 117) u125 125),Z3953⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4056,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1063,Z2062,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z401 u80 80),Z4152,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1280,Z2261,Z3616⟩,⟨Z599,Z1533,(R u98 (R u82 Z2577 82) 98),Z3895⟩,⟨(R u16 Z788 16),(R u34 Z1911 34),Z2799,(R Z3971 u109 109)⟩⟩,⟨⟨⟨Z276,(R Z4075 u96 96),Z276,Z276⟩,(R u82 Z1119 82),(R u98 Z2145 98),Z3223⟩,⟨(R u65 Z450 65),(R u82 Z1331 82),Z2329,Z3691⟩,⟨Z646,(R u98 Z1735 98),(R Z2644 u123 123),Z3916⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1982 u47 47) u55 55),(R (R Z2884 u55 55) u64 64),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4023,(R u65 Z28 65),(R u65 Z28 65)⟩,Z952,Z2016,Z2965⟩,⟨⟨Z330,Z4113,Z330,Z330⟩,Z1189,Z2207,Z3384⟩,⟨Z531,Z1400,(R Z2380 u109 109),Z3789⟩,⟨Z717,Z1791,Z2697,Z3940⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4041,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),Z2046,Z3071⟩,⟨⟨Z350,(R Z4132 u109 109),Z350,Z350⟩,(R Z1234 u96 96),Z2235,Z3543⟩,⟨Z556,(R u61 Z1454 61),(R (R Z2484 u80 80) u128 128),Z3848⟩,⟨(R (R Z775 u80 80) u95 95),(R u98 Z1840 98),Z2767,Z3958⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4061,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1070,Z2068,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨(R Z405 u80 80),Z4162,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1288,Z2267,Z3620⟩,⟨(R Z612 u80 80),Z1545,Z2594,Z3900⟩,⟨(R u16 Z792 16),(R u98 Z1936 98),(R u127 Z2840 127),Z3975⟩⟩,⟨⟨⟨Z293,Z4079,Z293,Z293⟩,Z1129,(R u98 Z2154 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z488,Z1341,Z2333,Z3721⟩,⟨Z656,(R u98 Z1740 98),Z2652,Z3921⟩,⟨(R u82 Z902 82),Z1986,Z2901,(R Z3997 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4027,Z88,Z88⟩,Z962,Z2021,Z2995⟩,⟨⟨Z334,Z4118,Z334,Z334⟩,Z1202,Z2218,Z3465⟩,⟨Z541,Z1413,(R u127 Z2425 127),Z3813⟩,⟨(R Z721 u80 80),(R Z1795 u97 97),(R u117 Z2730 117),Z3944⟩⟩,⟨⟨⟨Z174,Z4047,Z174,Z174⟩,Z1023,Z2053,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z380,Z4137,Z380,Z380⟩,Z1262,Z2252,Z3560⟩,⟨Z561,Z1490,Z2488,Z3860⟩,⟨(R u16 Z780 16),Z1854,(R u117 Z2782 117),Z3962⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4065 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1089 18),Z2093,(R u61 Z3182 61)⟩,⟨⟨(R u65 Z434 65),Z4166,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1306 18),Z2271,Z3661⟩,⟨(R Z616 u80 80),(R Z1552 u96 96),(R (R Z2620 u55 55) u59 59),Z3904⟩,⟨(R u16 Z796 16),(R u98 Z1943 98),(R u127 (R u117 Z2847 117) 127),Z3980⟩⟩,⟨⟨⟨Z308,Z4087,Z308,Z308⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2161 98),Z3317⟩,⟨Z501,(R (R Z1366 u31 31) u59 59),Z2345,Z3758⟩,⟨(R Z668 u109 109),Z1751,Z2678,(R Z3925 u96 96)⟩,⟨(R u82 Z909 82),Z1997,(R Z2909 u128 128),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,Z967,Z2033,Z3003⟩,⟨⟨Z341,Z4123,Z341,Z341⟩,Z1215,(R Z2222 u123 123),Z3495⟩,⟨Z545,Z1429,Z2435,Z3826⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1826 98),(R u117 Z2739 117),Z3949⟩⟩,⟨⟨⟨Z185,Z4051,Z185,Z185⟩,(R u117 Z1053 117),Z2057,Z3117⟩,⟨⟨Z391,Z4146,Z391,Z391⟩,Z1271,Z2256,Z3578⟩,⟨Z565,(R Z1498 u125 125),(R u34 (R u18 Z2551 18) 34),Z3864⟩,⟨(R u16 Z784 16),(R u117 Z1888 117),(R u117 Z2789 117),(R Z3966 u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4070 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1109 82),(R (R Z2112 u97 97) u109 109),Z3195⟩,⟨(R u65 Z443 65),(R u82 Z1323 82),(R u61 Z2284 61),Z3683⟩,⟨Z631,(R u34 (R u1 Z1668 1) 34),Z2633,Z3909⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1950 98),Z2859,Z3985⟩⟩,⟨⟨⟨Z316,Z4101,Z316,Z316⟩,(R Z1177 u95 95),Z2185,Z3324⟩,⟨Z518,Z1375,Z2370,Z3763⟩,⟨Z703,Z1777,Z2682,(R Z3930 u109 109)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2006,Z2946,Z4014⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
