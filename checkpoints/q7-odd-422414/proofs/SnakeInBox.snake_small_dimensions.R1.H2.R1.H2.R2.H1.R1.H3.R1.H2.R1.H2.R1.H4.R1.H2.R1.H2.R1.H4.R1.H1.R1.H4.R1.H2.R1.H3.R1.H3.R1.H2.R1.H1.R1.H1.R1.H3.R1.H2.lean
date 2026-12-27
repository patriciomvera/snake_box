import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2080810 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15033172032) (lf 155655) (lf 155655)) (lf 129204361732267) (lf 7852466261) (lf 3547567)) (node (node (lf 1171471) (lf 16913309820) (lf 1171471) (lf 1171471)) (lf 133602945163411) (lf 1810525) (lf 3211601)) (node (lf 47832447000599) (lf 103916399665309) (lf 6912794663) (lf 131951059927056)) (node (lf 1288046537603203086) (lf 5436448781) (lf 133605898215603) (lf 13825064995))) (node (node (node (lf 11208302727) (lf 16643981379) (lf 11208302727) (lf 11208302727)) (lf 11611234445) (lf 5839151175) (lf 3473695)) (node (lf 113811198713999) (lf 1482901) (lf 139103053766813) (lf 3514795)) (node (lf 1261056275853262868) (lf 680003) (lf 1630362445917274154) (lf 131951596797976)) (node (lf 1400995) (lf 1504246261309063182) (lf 9298276040563618513076) (lf 16912769148))) (node (node (node (lf 110512261177481) (lf 14362132566) (lf 110512261177481) (lf 110512261177481)) (lf 96768768688270) (lf 66526963769369) (lf 3522863)) (node (lf 7674638256168252850316) (lf 16711590041) (lf 1794255) (lf 3309941)) (node (lf 50031738724379) (lf 1646665) (lf 132507057873101) (lf 15369207836)) (node (lf 1876149) (lf 132505178595529) (lf 8121131097) (lf 12214337590))) (node (node (node (lf 11476787339) (lf 15033221216) (lf 11476787339) (lf 11476787339)) (lf 132503030849681) (lf 8265118743802991411352) (lf 3547567)) (node (lf 14161207443) (lf 846779546229620890) (lf 1859683) (lf 9663922192)) (node (lf 1286173) (lf 50033081294923) (lf 1657386792527724592) (lf 14630469662)) (node (lf 11879653543) (lf 50033618231379) (lf 139104127525053) (lf 113262180548666)))) (node (node (node (node (lf 1335431) (lf 15704342592) (lf 1335431) (lf 1335431)) (lf 102816082649227) (lf 14832804051) (lf 3457297)) (node (node (lf 43432789811215) (lf 16643981414) (lf 43432789811215) (lf 43432789811215)) (lf 8929061900174174208146) (lf 53332555816989) (lf 3277145)) (node (lf 47832447049751) (lf 139100906021021) (lf 108807751456828358694338600) (lf 85772107743256)) (node (lf 1288046537603203086) (lf 14832738507) (lf 1099011914909499570) (lf 14630469667))) (node (node (node (lf 13355835527) (lf 13825253454) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 14564384919) (lf 3195173)) (node (lf 927837190414786698) (lf 1499191) (lf 123709890863261) (lf 3391851)) (node (lf 10268893321) (lf 1876169) (lf 129758144512202) (lf 10469228572)) (node (lf 434211) (lf 114912858300559) (lf 991347) (lf 113261375242286))) (node (node (node (lf 1138699) (lf 136353804124246) (lf 1138699) (lf 1138699)) (lf 35737416622125) (lf 136904298930391) (lf 3359035)) (node (lf 1543675923) (lf 136351657132184) (lf 53332555800657) (lf 3342711)) (node (lf 50029859659787) (lf 7047159881) (lf 130307900154029) (lf 133051376877596)) (node (lf 56628540203047) (lf 123709085556881) (lf 16712114393) (lf 119858981978166))) (node (node (node (lf 13624500363) (lf 136354475212896) (lf 13624500363) (lf 13624500363)) (lf 1080961229026328744) (lf 1558296054712647754) (lf 3260741)) (node (lf 7748434236364146507923) (lf 102816283967642) (lf 827491) (lf 100065222246416)) (node (lf 103914654638235) (lf 99739700883462732043010058) (lf 132506990739664) (lf 15704342558)) (node (lf 1450153) (lf 63228026183699) (lf 139104060407996) (lf 12483076154)))) (node (node (node (node (lf 89070240874630) (lf 16912449600) (lf 89070240874630) (lf 89070240874630)) (lf 6862972516324592599178) (lf 16443449557) (lf 3424537)) (node (node (lf 43433863536651) (lf 136355146301546) (lf 43433863536651) (lf 43433863536651)) (lf 4094074901) (lf 53332555767837) (lf 3490139)) (node (lf 100615582834823) (lf 1135011022429913260) (lf 136904835670185) (lf 102264782405656)) (node (lf 123705863905425) (lf 15906513101) (lf 139104933028083) (lf 835619))) (node (node (node (lf 1122313) (lf 131955220676686) (lf 1122313) (lf 1122313)) (lf 8707709976289488486540) (lf 1777753) (lf 3326245)) (node (lf 10035389090457605750792) (lf 12282290327) (lf 9298167940976811344076) (lf 3309933)) (node (lf 14563942553) (lf 125358554317000) (lf 129207784521898) (lf 102265050841116)) (node (lf 1384611) (lf 53331750412361) (lf 942183) (lf 15369355310))) (node (node (node (lf 2885902347) (lf 15369715802) (lf 2885902347) (lf 2885902347)) (lf 62125695688721) (lf 136903762043033) (lf 3277117)) (node (lf 5570256915) (lf 33539064422427) (lf 193520556769360) (lf 3375485)) (node (lf 102814874558611) (lf 13490512009) (lf 139104127393965) (lf 1335326)) (node (lf 96218610196615) (lf 132505178546321) (lf 1711436585663037532) (lf 12214648886))) (node (node (node (lf 95117487743115) (lf 15705350250) (lf 95117487743115) (lf 95117487743115)) (lf 92487031301390908245950482) (lf 14832853203) (lf 3342663)) (node (lf 810733705035423890) (lf 68723839311931) (lf 1876195) (lf 113259361976336)) (node (lf 121508719763613) (lf 129207314800843) (lf 1085497268139327664) (lf 16912449566)) (node (lf 1908905) (lf 133605361377491) (lf 3195139) (lf 131953878499386)))) (node (node (node (node (lf 4764852231) (lf 835651) (lf 4764852231) (lf 4764852231)) (lf 4094042157) (lf 9003002018649834406036) (lf 3490077)) (node (node (lf 43433863667727) (lf 138554572243056) (lf 43433863667727) (lf 43433863667727)) (lf 12685058227) (lf 105181121517887267174711324) (lf 3375457)) (node (lf 819738705199775878) (lf 175926223011888) (lf 1925227) (lf 119856968712216)) (node (lf 319523) (lf 15906480269) (lf 139104664576181) (lf 16241680498))) (node (node (node (lf 110511187370119) (lf 119861129461846) (lf 110511187370119) (lf 110511187370119)) (lf 1360113478899384334) (lf 66526963769429) (lf 3359023)) (node (lf 114909770817677) (lf 16711606453) (lf 1843419) (lf 3457393)) (node (lf 17044376608779) (lf 98531217821732469624815622) (lf 110016382146554406048989228) (lf 117658213859356)) (node (lf 1482921) (lf 62128917192777) (lf 843831) (lf 133052584837166))) (node (node (node (lf 10403029131) (lf 133055537627226) (lf 10403029131) (lf 10403029131)) (lf 97318524526737) (lf 136904298930377) (lf 3408193)) (node (lf 12013707411) (lf 1414162721943142426) (lf 15101272273) (lf 3539325)) (node (lf 981870491076804746) (lf 15638143177) (lf 9298240007367613317292) (lf 524318)) (node (lf 783718705347707014) (lf 8855378520966094717072) (lf 14020088509751603462204) (lf 136351656640566))) (node (node (node (lf 112710479126669) (lf 16242221170) (lf 112710479126669) (lf 112710479126669)) (lf 133603213615283) (lf 121510733439131) (lf 3408207)) (node (lf 17044108140563) (lf 68723839311925) (lf 7047274595) (lf 9664503824)) (node (lf 8117414157133615939724) (lf 6241755211) (lf 63228563054643) (lf 12482723875)) (node (lf 58827831894059) (lf 1744981) (lf 3326211) (lf 548928))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 827456) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102815948431499) (lf 5973385237) (lf 3383707)) (node (node (lf 17043571204107) (lf 15704342630) (lf 17043571204107) (lf 17043571204107)) (lf 133603213598867) (lf 53332555817045) (lf 3162451)) (node (lf 30238650327059) (lf 139100906021045) (lf 1908841) (lf 133050571571216)) (node (lf 157232243359766) (lf 7315628109) (lf 134156727894226) (lf 13825761358))) (node (node (node (lf 13355786375) (lf 117661569302606) (lf 13355786375) (lf 13355786375)) (lf 15906218155) (lf 5839151127) (lf 3490079)) (node (lf 113811198697611) (lf 2007221) (lf 139103322218709) (lf 3539297)) (node (lf 1261056275853246472) (lf 11953940565911115726914) (lf 1630361895557480490) (lf 133051108442136)) (node (lf 1466531) (lf 1504246261309030414) (lf 9150688575524852891828) (lf 100067235512366))) (node (node (node (lf 110512261243017) (lf 128657222615126) (lf 110512261243017) (lf 110512261243017)) (lf 96768768655502) (lf 103972048106303450790821912) (lf 3162419)) (node (lf 7674638256168252850312) (lf 16711491737) (lf 1761487) (lf 3342709)) (node (lf 32437673615379) (lf 5973286983) (lf 132507057873069) (lf 10469818396)) (node (lf 1026919682631073954) (lf 132506252353743) (lf 8121032793) (lf 12214362166))) (node (node (node (lf 13624270987) (lf 128657893703776) (lf 13624270987) (lf 13624270987)) (lf 132503030833297) (lf 9150593986187708924056) (lf 3178821)) (node (lf 12013756563) (lf 103366643826858) (lf 128658163130530) (lf 9663963152)) (node (lf 51131384569883) (lf 58829174317131) (lf 1657386792259289136) (lf 15033171998)) (node (lf 1384615) (lf 63228026200147) (lf 139104597410012) (lf 117660227125306)))) (node (node (node (node (lf 1204363) (lf 16107044928) (lf 1204363) (lf 1204363)) (lf 129205167055019) (lf 16443416787) (lf 3490065)) (node (node (lf 43433863553039) (lf 16912449638) (lf 43433863553039) (lf 43433863553039)) (lf 1482805) (lf 68725718605909) (lf 3359067)) (node (lf 84023517546404981246148614) (lf 139100905971869) (lf 136905372803273) (lf 10200793112)) (node (lf 88521223381137) (lf 15906480331) (lf 133605831098546) (lf 14631067738))) (node (node (node (lf 11208417415) (lf 15369617486) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 14430134471) (lf 3227941)) (node (lf 927837190414786694) (lf 3691307031) (lf 139103322218653) (lf 3457387)) (node (lf 10805780629) (lf 1745101) (lf 129758144512170) (lf 10469269532)) (node (lf 368681) (lf 13893197967) (lf 991335) (lf 117659421818926))) (node (node (node (lf 1006739467) (lf 138552827412566) (lf 1006739467) (lf 1006739467)) (lf 35737416622121) (lf 123709622509721) (lf 3391803)) (node (lf 1812111379) (lf 136351657033880) (lf 1585320401323098192) (lf 3449251)) (node (lf 50031738740763) (lf 5973286921) (lf 139104396091597) (lf 136349911810076)) (node (lf 56628003266567) (lf 132505178579089) (lf 16712016089) (lf 123157516910646))) (node (node (node (lf 7453250302387237781643) (lf 138553498501216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1080961228892078224) (lf 1558296054712647706) (lf 3293509)) (node (lf 29138736029715) (lf 1548349) (lf 860261) (lf 102264245534736)) (node (lf 121506840682651) (lf 99740291233316286277107722) (lf 132506990739632) (lf 16107044894)) (node (lf 11879653513) (lf 102158438002440724053245970) (lf 1139544861982818492) (lf 15369453626)))) (node (node (node (node (lf 1105927) (lf 13825065027) (lf 1105927) (lf 1105927)) (lf 8633859947400709554314) (lf 16443482325) (lf 3522841)) (node (node (lf 25840603750407) (lf 138554169589866) (lf 25840603750407) (lf 25840603750407)) (lf 7852236853) (lf 68725987057741) (lf 3539291)) (node (lf 118209782161559) (lf 1135011022027194524) (lf 1117024664621449384) (lf 10201071640)) (node (lf 123156108116120) (lf 14027432077) (lf 136905641320661) (lf 1335398))) (node (node (node (lf 9740205152083120300038) (lf 133054732320846) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1433647) (lf 66526963769431) (lf 3162407)) (node (lf 97316511015053) (lf 100617327796375) (lf 8265136760400524181660) (lf 3342701)) (node (lf 7969714099905612644488) (lf 1630279) (lf 1941613) (lf 10469507100)) (node (lf 1417379) (lf 62128917192783) (lf 942167) (lf 11677777966))) (node (node (node (lf 5033385995) (lf 14630568026) (lf 5033385995) (lf 5033385995)) (lf 62126769446957) (lf 136904298930389) (lf 3326269)) (node (lf 5570453523) (lf 1414163272303001642) (lf 15101305049) (lf 3391869)) (node (lf 102814874558603) (lf 14564335817) (lf 9298240007368016167116) (lf 11677319198)) (node (lf 100616656707719) (lf 132506252353681) (lf 1711436585663037500) (lf 128655075131446))) (node (node (node (lf 95118293049483) (lf 16107044965) (lf 95118293049483) (lf 95118293049483)) (lf 102816619602099) (lf 14832853195) (lf 3162443)) (node (lf 954862087250813074) (lf 68723570860085) (lf 1908965) (lf 117657408552976)) (node (lf 6936696433977169445004) (lf 981897982156300426) (lf 1990771) (lf 11678277678)) (node (lf 15637749897) (lf 133605092909203) (lf 3227907) (lf 133053390143546)))) (node (node (node (node (lf 2617434119) (lf 15704342595) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 1761367) (lf 3359007)) (node (node (lf 96216999387275) (lf 136355683172466) (lf 96216999387275) (lf 96216999387275)) (lf 12148170901) (lf 139103322218715) (lf 3408225)) (node (lf 963853893275631750) (lf 21475369008) (lf 59930564976683) (lf 123155503644696)) (node (lf 352291) (lf 8707854109071898132620) (lf 139104933028053) (lf 16643981347))) (node (node (node (lf 110512261111943) (lf 123159664394326) (lf 110512261111943) (lf 110512261111943)) (lf 1360112928808026126) (lf 53332287332377) (lf 3408175)) (node (lf 6493974569610265067656) (lf 12282306713) (lf 1843415) (lf 3482023)) (node (lf 32437673631771) (lf 118210990497927) (lf 110016824868412175078228012) (lf 119857237147676)) (node (lf 1876137) (lf 62128917192721) (lf 712759) (lf 136351119769646))) (node (node (node (lf 11476770955) (lf 136354072559706) (lf 11476770955) (lf 11476770955)) (lf 132503030849709) (lf 123709622395033) (lf 3473729)) (node (lf 14161191059) (lf 103916399648939) (lf 15101272225) (lf 3383707)) (node (lf 981886983818403986) (lf 15638012041) (lf 1974385) (lf 548894)) (node (lf 819747502366670982) (lf 8855446076609906966672) (lf 139104664527069) (lf 138550679928886))) (node (node (node (lf 112711552966797) (lf 16643981413) (lf 112711552966797) (lf 112711552966797)) (lf 133602810945683) (lf 14698569931) (lf 3457359)) (node (lf 17044108140551) (lf 68723839311917) (lf 7047274567) (lf 15369109520)) (node (lf 8117414155484147122316) (lf 7315497035) (lf 134706483716307) (lf 12483584058)) (node (lf 90068884478223274941366282) (lf 5973385299) (lf 3350935) (lf 13825065024))))) (node (node (node (node (node (lf 1138823) (lf 1876032) (lf 1138823) (lf 1138823)) (lf 129205167038635) (lf 7852433429) (lf 3178761)) (node (node (lf 43431850270727) (lf 16107044966) (lf 43431850270727) (lf 43431850270727)) (lf 6863008549520194945170) (lf 53332555817037) (lf 3178841)) (node (lf 30238650327047) (lf 103916399599773) (lf 66528037642343) (lf 136349106503696)) (node (lf 157232243359758) (lf 6241755149) (lf 134156727894194) (lf 14362001443))) (node (node (node (lf 10134610055) (lf 119860592590926) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 5839052823) (lf 3522847)) (node (lf 113811198697607) (lf 16443220149) (lf 123709890928797) (lf 3211625)) (node (lf 88520954929289) (lf 1679561) (lf 130307900334251) (lf 136349643374616)) (node (lf 1859747) (lf 1504245711217672206) (lf 9298262528114529304756) (lf 102266258800686))) (node (node (node (lf 756688309946753158) (lf 131955757547606) (lf 756688309946753158) (lf 756688309946753158)) (lf 96218677297294) (lf 136903762043093) (lf 3309875)) (node (lf 7674638256168252833928) (lf 100067639099544) (lf 123159933796558) (lf 3252619)) (node (lf 50029859659795) (lf 4899528713) (lf 139104127639757) (lf 128653330300956)) (node (lf 1368103) (lf 132505178595473) (lf 136905641238745) (lf 113261912113206))) (node (node (node (lf 11476885643) (lf 131956428636256) (lf 11476885643) (lf 11476885643)) (lf 132503030800529) (lf 1794139) (lf 3195205)) (node (lf 14161240211) (lf 103366643826842) (lf 133056209641634) (lf 10939924496)) (node (lf 10478164998020038606868) (lf 58829979639883) (lf 132507057856721) (lf 1875998)) (node (lf 11342766217) (lf 63228026216531) (lf 139104597409980) (lf 119859250413626)))) (node (node (node (node (lf 1335435) (lf 16241279040) (lf 1335435) (lf 1335435)) (lf 129204361715851) (lf 14295916693) (lf 3424531)) (node (node (lf 25840603750411) (lf 131957099724906) (lf 25840603750411) (lf 25840603750411)) (lf 4094074931) (lf 68725718605853) (lf 3391835)) (node (lf 100615582834835) (lf 139100905906333) (lf 136905372803241) (lf 10939990040)) (node (lf 123705863938201) (lf 13758980237) (lf 2007157) (lf 15033720928))) (node (node (node (lf 13356032135) (lf 13825261646) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 14430134423) (lf 3260709)) (node (lf 927837190347636870) (lf 12282388647) (lf 139103053717661) (lf 3506539)) (node (lf 10268876937) (lf 1876173) (lf 129758144315562) (lf 95667980976156)) (node (lf 434221) (lf 1712209) (lf 991319) (lf 119858445107246))) (node (node (node (lf 1812062219) (lf 123159932829786) (lf 1812062219) (lf 1812062219)) (lf 35737416622097) (lf 136903762043081) (lf 3506491)) (node (lf 1812127763) (lf 136351522816152) (lf 193520556802136) (lf 3187075)) (node (lf 85231410240267290920763402) (lf 14027399367) (lf 139104396091565) (lf 138548935098396)) (node (lf 88859811120682653817520134) (lf 132506252353737) (lf 136905574121688) (lf 12214640694))) (node (node (node (lf 1155085) (lf 835685) (lf 1155085) (lf 1155085)) (lf 1466419) (lf 1558296054712582170) (lf 3342661)) (node (lf 86321931657363) (lf 35738222026805) (lf 893029) (lf 9664200720)) (node (lf 121506572230805) (lf 129207314784459) (lf 132506990543024) (lf 16241279006)) (node (lf 15637815465) (lf 133605092925651) (lf 3162371) (lf 12483084346)))) (node (node (node (node (lf 4764803079) (lf 14362001475) (lf 4764803079) (lf 4764803079)) (lf 8633913990596238000266) (lf 14832803989) (lf 3244315)) (node (node (lf 43432789794823) (lf 133057014022256) (lf 43432789794823) (lf 43432789794823)) (lf 7852171285) (lf 53332555702301) (lf 3244381)) (node (lf 118209782145171) (lf 175926223011888) (lf 1080992018976014504) (lf 113259898847256)) (node (lf 123156108116112) (lf 15906611405) (lf 136905641320629) (lf 16107044899))) (node (node (node (lf 9740205152083657170950) (lf 136353267253326) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 26941189349391) (lf 53332287348761) (lf 3211559)) (node (lf 114909770817679) (lf 100617260679318) (lf 9298167940976811344028) (lf 3285391)) (node (lf 1269787) (lf 56630151028807) (lf 68727060930667) (lf 10469531676)) (node (lf 1482915) (lf 53331750412305) (lf 942135) (lf 128654538260526))) (node (node (node (lf 5033517067) (lf 128657491050586) (lf 5033517067) (lf 5033517067)) (lf 62126769446953) (lf 123709622493337) (lf 3350935)) (node (lf 82814444134824463330082835) (lf 1414163272303001626) (lf 15101305041) (lf 3416479)) (node (lf 120409073885339) (lf 15638077641) (lf 8855504637150434525356) (lf 12214255646)) (node (lf 100617059360903) (lf 8855446076609906966728) (lf 1711436585662906428) (lf 131953610063926))) (node (node (node (lf 112711552835723) (lf 16108003440) (lf 112711552835723) (lf 112711552835723)) (lf 133602945179827) (lf 14832853147) (lf 3342667)) (node (lf 954862087519248530) (lf 68723570860061) (lf 1941733) (lf 119856431841296)) (node (lf 8117288054694580748428) (lf 1053962173398212746) (lf 7852679251) (lf 12214255651)) (node (lf 1400875) (lf 133605361344659) (lf 3260675) (lf 136351925076026)))) (node (node (node (node (lf 4764917767) (lf 16107044931) (lf 4764917767) (lf 4764917767)) (lf 11879686315) (lf 5973401683) (lf 3408159)) (node (node (lf 113809185431691) (lf 138554706460786) (lf 113809185431691) (lf 113809185431691)) (lf 16443154611) (lf 139103053766869) (lf 3473761)) (node (lf 963870385950048390) (lf 581699) (lf 1630362445917470794) (lf 15369175064)) (node (lf 417827) (lf 44535523139599) (lf 139104933028021) (lf 16644333688))) (node (node (node (lf 92919001391241) (lf 14362124374) (lf 92919001391241) (lf 92919001391241)) (lf 792729753094504590) (lf 66526963769417) (lf 3457327)) (node (lf 7674566190327676371080) (lf 16711606441) (lf 1843407) (lf 3506545)) (node (lf 50029859676187) (lf 113263121064070) (lf 110016824881924623227781164) (lf 123155772080156)) (node (lf 1482925) (lf 101553901283135817486237712) (lf 13798705061769037660214) (lf 138550143057966))) (node (node (node (lf 13624254603) (lf 138553095848026) (lf 13624254603) (lf 13624254603)) (lf 97318524493969) (lf 136904298930329) (lf 3506497)) (node (lf 10403111059) (lf 103916399648923) (lf 15101206689) (lf 83572547584016)) (node (lf 981886983818403978) (lf 8560262142083443769480) (lf 1657386792527921232) (lf 13825064990)) (node (lf 1384489) (lf 8855446076609906933904) (lf 139104664527037) (lf 12482773050))) (node (node (node (lf 918828891648401546) (lf 16644874360) (lf 918828891648401546) (lf 918828891648401546)) (lf 102816619585683) (lf 14698569883) (lf 3490127)) (node (lf 30238650343447) (lf 68723839311901) (lf 7047274535) (lf 9664512016)) (node (lf 8117414157133615890572) (lf 6241787981) (lf 134706483716275) (lf 524323)) (node (lf 102816082665643) (lf 7852433491) (lf 3482023) (lf 14362001472))))) (node (node (node (node (node (lf 1204359) (lf 835648) (lf 1204359) (lf 1204359)) (lf 129204227498123) (lf 14564368595) (lf 3326217)) (node (node (lf 25840603766799) (lf 16241279078) (lf 25840603766799) (lf 25840603766799)) (lf 8929043885775664726162) (lf 68725987057755) (lf 3211609)) (node (lf 47830836371463) (lf 139100906021037) (lf 62129454243913) (lf 138548129792016)) (node (lf 157232243326990) (lf 14027432139) (lf 134156727763122) (lf 14362632278))) (node (node (node (lf 11208351879) (lf 123159127523406) (lf 11208351879) (lf 11208351879)) (lf 11879686285) (lf 14564384979) (lf 3178789)) (node (lf 927820697673220230) (lf 16443154581) (lf 139103322218701) (lf 3359083)) (node (lf 10805780631) (lf 1745097) (lf 130307900137643) (lf 138548666662936)) (node (lf 368675) (lf 14027448523) (lf 9298276040562678857908) (lf 11677466670))) (node (node (node (lf 900812294652502150) (lf 133055269191766) (lf 900812294652502150) (lf 900812294652502150)) (lf 1450033) (lf 119311441764505) (lf 3326259)) (node (lf 1204243) (lf 136351657132200) (lf 1843297) (lf 3277175)) (node (lf 32437673615371) (lf 5973352521) (lf 139104127639725) (lf 131951865233436)) (node (lf 56628003282983) (lf 132506252353741) (lf 16712114409) (lf 117659958689846))) (node (node (node (lf 13624369291) (lf 133055940280416) (lf 13624369291) (lf 13624369291)) (lf 797232803100295312) (lf 51133398212635) (lf 3227973)) (node (lf 14161436819) (lf 103366643761306) (lf 1089999767986790562) (lf 95667175669776)) (node (lf 10478164998020038606860) (lf 50033081278475) (lf 132506789224625) (lf 835614)) (node (lf 15637749927) (lf 50033618214931) (lf 139104597278908) (lf 123157785346106)))) (node (node (node (node (lf 1335443) (lf 16643981376) (lf 1335443) (lf 1335443)) (lf 129205167022219) (lf 14832836821) (lf 3277079)) (node (node (lf 43432789794827) (lf 133056611369066) (lf 43432789794827) (lf 43432789794827)) (lf 7852171315) (lf 68725987057749) (lf 3473755)) (node (lf 118207768879251) (lf 851282596235411612) (lf 132506789159081) (lf 100065759117336)) (node (lf 123705863938193) (lf 14832771277) (lf 112434528969722038816768052) (lf 1876131))) (node (node (node (lf 7305658333200028598407) (lf 128656685744206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 972895731106496662) (lf 3309861)) (node (lf 10035389090457605750796) (lf 12282388631) (lf 139103053652125) (lf 3244397)) (node (lf 10805780617) (lf 1876181) (lf 1062978719843958954) (lf 100066027552796)) (node (lf 10773348927599370633250) (lf 53331750412365) (lf 991287) (lf 123156980039726))) (node (node (node (lf 5033287691) (lf 14630559834) (lf 5033287691) (lf 5033287691)) (lf 62126769446959) (lf 119311441666201) (lf 3522875)) (node (lf 3422740499) (lf 1531963) (lf 193520556802128) (lf 3219847)) (node (lf 85232590957988797898440714) (lf 15638012103) (lf 132507057627309) (lf 286750)) (node (lf 100617059377319) (lf 123709085524113) (lf 2072701) (lf 15369420854))) (node (node (node (lf 86321394720907) (lf 1876070) (lf 86321394720907) (lf 86321394720907)) (lf 63225475784723) (lf 1558295504352788506) (lf 3162439)) (node (lf 99516339658901) (lf 35738222026781) (lf 958565) (lf 9664225296)) (node (lf 121508719730843) (lf 129206375243915) (lf 132506722107568) (lf 16643981342)) (node (lf 1384585) (lf 133605361361107) (lf 3187075) (lf 128655343566906)))) (node (node (node (node (lf 1543626759) (lf 14630469699) (lf 1543626759) (lf 1543626759)) (lf 1417261) (lf 16443416725) (lf 3391773)) (node (node (lf 43433863536647) (lf 136355548954736) (lf 43433863536647) (lf 43433863536647)) (lf 1482931) (lf 68725987057693) (lf 3318163)) (node (lf 118209782145159) (lf 21475369020) (lf 1117020815994978472) (lf 117657945423896)) (node (lf 123156108083344) (lf 14832738445) (lf 139104664576213) (lf 16241279011))) (node (node (node (lf 110510650499207) (lf 138552290541646) (lf 110510650499207) (lf 110510650499207)) (lf 1360113478899417102) (lf 66526426882073) (lf 3309867)) (node (lf 114910844559503) (lf 12282405017) (lf 9298167940976811278492) (lf 3375473)) (node (lf 17044376608787) (lf 56630687948871) (lf 68726792478797) (lf 113260167282716)) (node (lf 1417385) (lf 62127843434513) (lf 843863) (lf 131953073193006))) (node (node (node (lf 9597722763) (lf 131956025983066) (lf 9597722763) (lf 9597722763)) (lf 62126769446929) (lf 136903762026649) (lf 3375425)) (node (lf 10403094675) (lf 1414163272302936090) (lf 15101304993) (lf 3506557)) (node (lf 120409073868939) (lf 14027399305) (lf 9298226494919463764140) (lf 12482723870)) (node (lf 819750800968704162) (lf 8265082710607389065360) (lf 1711436585126035516) (lf 133053121708086))) (node (node (node (lf 95118293082253) (lf 16241279077) (lf 95118293082253) (lf 95118293082253)) (lf 102816485367955) (lf 121510733439179) (lf 3359055)) (node (lf 1237015) (lf 35738221977629) (lf 2007269) (lf 123154966773776)) (node (lf 8117414157133615939732) (lf 1679437) (lf 7718199347) (lf 12215148598)) (node (lf 32438747504683) (lf 981902380739747986) (lf 3293443) (lf 138550948364346)))) (node (node (node (node (lf 9597689991) (lf 16241279043) (lf 9597689991) (lf 9597689991)) (lf 12684992683) (lf 5973401623) (lf 3440927)) (node (node (lf 96216999387271) (lf 138555109113976) (lf 96216999387271) (lf 96216999387271)) (lf 1548469) (lf 139103053766861) (lf 3490145)) (node (lf 1253401) (lf 614467) (lf 1630362445917470762) (lf 10201382936)) (node (lf 1368227) (lf 1504246261309063238) (lf 139104664330421) (lf 16912449571))) (node (node (node (lf 110511187435657) (lf 15369683030) (lf 110511187435657) (lf 110511187435657)) (lf 96768768688294) (lf 53332287234073) (lf 3506479)) (node (lf 7674638247921714299016) (lf 16711606425) (lf 1794263) (lf 3539313)) (node (lf 50029725442067) (lf 117661570228358) (lf 139104396091627) (lf 10469810204)) (node (lf 1876141) (lf 132505178595533) (lf 2039929) (lf 102266795671606))) (node (node (node (lf 10403045515) (lf 15369764960) (lf 10403045515) (lf 10403045515)) (lf 132503030849705) (lf 136903761928345) (lf 3522881)) (node (lf 12013723795) (lf 103916399583387) (lf 1013430876934635680) (lf 85771570872336)) (node (lf 981886983751221386) (lf 1663051) (lf 1657386792527921200) (lf 14362001438)) (node (lf 3288670247) (lf 1728595) (lf 139104664395965) (lf 12482797626))) (node (node (node (lf 918828892453707914) (lf 16912449637) (lf 918828892453707914) (lf 918828892453707914)) (lf 133603213631667) (lf 990912328639266970) (lf 3539279)) (node (lf 47830836387863) (lf 95509714816837451367415836) (lf 6913024071) (lf 128652524994576)) (node (lf 17044242358287) (lf 7315529805) (lf 134706483585203) (lf 1335360)) (node (lf 96218878664843) (lf 6241853525) (lf 3514795) (lf 14630469696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x228612882570f4d 0x2284373824f0dd9 0x228e1d9839e9143 0x229644b85ab1109) (w 0x2122453c3530661 0x16e43ec48a98b6e 0x22b636d861a9157 0x22c60c188af8cae)) (q (w 0x195a459c4410e3d 0x110439048b58db6 0x60a45bc89710ca 0x16ac38f48b98296) (w 0x21842d588689177 0x22fe300865e917b 0x22cc43048c18636 0x17fc32e48b39112))) (q (q (w 0xb92461c6230636 0x113c19848c5826a 0x231e36d8638889f 0x61c464c8ad0d31) (w 0x22ae2d588aa9197 0x2224466c5af0fa1 0x16ac46648ab9156 0x233e36d8648919b)) (q (w 0x1a5c31748d18d32 0x234e19181af0cd6 0x218246ac1e30569 0x22d431c48d78b56) (w 0x236e2d5888291b3 0xcc246ec6db0d6d 0x180431248df8736 0x199c36286ae8c4b)))) (q (q (q (w 0x182a29dc3230a76 0x82c122460b8d42 0x4d40fa82e691c3 0x186c31c8185046e) (w 0x15ec29448e38c06 0x1ade46386b691cb 0x1882473c24f0635 0x1fd2474c63d0d76)) (q (w 0x21a2475c7ed0b56 0x71415a48ed8b5a 0x23c62db87ec91df 0x201a479c5ad101d) (w 0x16b442048f58b56 0x22a444448f78b56 0x52c0c248a991ee 0x16b42dd87d891f3))) (q (q (w 0x21242d787c691f7 0x7e411b48fb91f6 0x23fe32b831a91fb 0x24060d182830021) (w 0x190a481c5ab10a5 0x6bc13886270d9a 0x241615185a68c87 0xcc2483c021008d)) (q (w 0x24261a6833d077e 0x242e12080630a59 0x2436100825b0a86 0x2312487c8e90309) (w 0x188418b818505d6 0x18f430185fd0cae 0x3f40c349118c72 0x245614b82849227))))) (q (q (q (q (w 0x245e10f82230bc9 0xb4c48cc8cf0cad 0x2476178891b862e 0x8e248fc53f0ad1) (w 0x61c31085fd0c7a 0x248e2c885869243 0x61a492c53f0a51 0x1f72493c319115e)) (q (w 0x1a6a494c8110612 0x133c495c6d30daa 0x24be3c38010925b 0x212a498c6030da1) (w 0x1a7a499c7db0b76 0x24de32e89358d42 0x1aec33d4939899e 0x180c31c82388cf7))) (q (q (w 0x24ee18c86398cae 0x1a6430186770745 0x19f249fc4cf127b 0x250e31f89418d42) (w 0x25163b785af0ea9 0x133a498c9310c35 0x6060c089479192 0x252636986d50cb1)) (q (w 0x252e2ff869f099d 0x1a7c2ff865d0631 0x253e36d868a929b 0x17fc32649518d32) (w 0x192e36a864a92a7 0x254c34849558c3a 0x1e2e3c5801092a7 0x1f224abc94f0da1)))) (q (q (q (w 0x424acc8390b76 0x1dfc008495b8f42 0x1e363c680108eff 0xcc23bdc77b0021) (w 0x113a4aec4a70946 0x17f431e444f888e 0x574005815a92bf 0x5763c7801082b7)) (q (w 0x178a3c7c26d05a9 0x186a4b0c4f509ee 0x180435f461b91ba 0x1f1232fc65f0ac6) (w 0x1d7a46ec8350b5e 0x1ddc00849638b76 0x190630086408eef 0x1b4a24fc49f0661))) (q (q (w 0x17fc31149658daa 0x23b6476883a8c47 0x1e1e41f87870385 0x17924b3c6630645) (w 0x70a4b4c4f509ee 0x1fd23d0c8810f42 0x1dba4b5c7e30b5a 0x18c24b6c75f0b5a)) (q (w 0x9122fdc1af0bf6 0xab4008863180be 0x7f417382e301c6 0x25c627b858492df) (w 0x194171497389e2 0x231c34c497585ca 0x67c0d182b492ef 0x25ee105823e92f3)))))) (q (q (q (q (q (w 0x20324bec20b0a59 0x203a4bfc80f0b52 0x21a24c0c7c10b5e 0x20324c1c7cb0b5e) (w 0x16442c249858b66 0x19de36d8676930f 0x1b5434649898d32 0x26362c885cc9317)) (q (w 0x18824c7c3a30eb9 0x264e1d189918cf6 0x188433e8187131d 0x18f431f85fd0bfe) (w 0x21f42d6883e8bff 0xbc4177874c8c7b 0x1fb417787428cfb 0x26564618186931f))) (q (q (w 0x18c6104863105cd 0x424cbc7730021 0x5b407a497992f2 0x420b6c0d7082a) (w 0xa6c07a47838f06 0x1cf409e884c8537 0x13c427b85829333 0x2426484856e9337)) (q (w 0x145a0ecc19f03b1 0x26762b6856b06aa 0x267e2db85b1108d 0x1fb43b3813b0e85) (w 0xd4c1ac856e9343 0x268e2fe86b886b3 0x139e033852d09cd 0x1cf4435848d1099)))) (q (q (q (w 0x87c116852c934b 0x13d41c88558934f 0x26ae36d86a69353 0xbd44d6c1f905ad) (w 0xb2c0dc82c8935f 0xb2e126831a8593 0x26c60db81bd058d 0xc5a4d9c1e303ad)) (q (w 0x72442949b59292 0x13d42ab49b78f92 0xa5c14f82e49373 0x26f632b83169377) (w 0x26fe18b891905a9 0x189c4e0c6cd0bd9 0x15b24e1c1af0006 0x236418c49c5848e))) (q (q (w 0x93417889c7846e 0x17bc2f680029393 0x180c35385208bdb 0x1a9e10e82148bdf) (w 0x75a4e5c91905ad 0xf0419841d7833e 0x1806300864e939b 0x1fea327c5330bad)) (q (w 0x13c427249cf85e2 0x233c36844e5834a 0x194033853093a3 0x275617e880093a7) (w 0x275e03080630a61 0x196a4ecc53f0a55 0x104c25945fd8bfa 0x17f62fe86b893b7))))) (q (q (q (q (w 0x14fc2f146b98636 0x127624e849e93bb 0x90224fc6bb0d55 0x14824efc21f044a) (w 0x1b5435449e183f2 0x1ade35b82368d53 0x1a0a4f1c4130bd1 0x19ca341c6630d9a)) (q (w 0xda433186738d9a 0x15bc40543698646 0x1edc126870093cb 0x175a4f3c233049e) (w 0x14d42b049e98a6a 0x27b60f181d893d7 0x145a4f7c40f0661 0x27c62b4856d03da))) (q (q (w 0xcc24f9c225061d 0x14cc4e2445988b2 0x27d60db82cc938b 0x16924fbc4090661) (w 0x17322d2c5cd0546 0xb124fcc5030b1a 0x7c428a49fb852e 0x27b415a49fd8b9a)) (q (w 0x1c36386801093ff 0x180e30186d10bad 0xc8c00189c10cc5 0x177c15285a68cc7) (w 0x6c60d880108bbf 0xad21e6c3cd0661 0x9fc17449c184fe 0x280e0e488409403)))) (q (q (q (w 0xcc2271c4f109c5 0x1332502c1bb0082 0xcac25b494d929a 0xeec26844b5896a) (w 0x1af635086bc896f 0x1732503c4130b05 0x1732504c511089a 0xe5c05f4a0b83e2)) (q (w 0x45c0084a0d871e 0x23242664a0f822a 0x60a509c1831423 0x9fc2c54a1581fe) (w 0x286636a861c942f 0x198a50dc9550309 0x26f250ec36106ce 0x255416b4a1f85fa))) (q (q (w 0x288e11685e29443 0x168a512c2fd062d 0x155a513c29d0afe 0x180c3454557872a) (w 0x14d428e460388d2 0x8c1a880468a3b 0x28a617887da86a3 0x22e450cca190d19)) (q (w 0x198a515c14b08da 0xcc21f0c3e707c2 0x11621f3c45b08aa 0xf1c1e6445388a6) (w 0xd9409e846c879b 0x15a4114855688ab 0x1aec34744598ade 0x148c234845b8d56))))))) (q (q (q (q (q (q (w 0x153c198455786ca 0xb8a1acc3590ad6 0x1342355c29d054a 0x28be0c28a2d9192) (w 0x60a518c089076a 0x7c0234a338276 0x11b251ac0c50182 0x25442664a37890e)) (q (w 0x1a7a51dc46b1473 0x9fc2c2469f8d7a 0x28f6222842e8d7b 0x27f414b85430385) (w 0x16e43d14a3f9416 0x28b40c14a418f66 0x111451f8586945b 0xecc2ae4a3f8b26))) (q (q (w 0x29161078a009487 0x291e3dd85ab0f65 0x1eaa524c3b109a1 0x16ac3dd4a4b8b6e) (w 0x293e34d84cc949b 0x283c528c33d085d 0x16dc3d94a538986 0x1dcc51f8a4a94ab)) (q (w 0xc8a51fc7b30f62 0x28fc526466d8cda 0x25242eb4a3f8f66 0x133a52bc2f1062e) (w 0x15942e64a59875a 0x297617887a694b7 0xe7a480c20f1201 0x23240c14a5f875a)))) (q (q (q (w 0x1a8c45f8a2494c3 0x1eaa532c4cd14c7 0x1a7c2654a5594aa 0xb8c3d24a678aba) (w 0x29ae1d9856094d3 0x2932536c4c31495 0x290413a81c3057a 0xcc43d985490ee6)) (q (w 0x133a537c7b1147e 0x29b43d48a718766 0x174436986d50d36 0x121c53785870b1a) (w 0x15043d987b70a66 0x28fc19885450f7a 0x12ec52546d38f62 0x1ecc36987af147f))) (q (q (w 0x1eb425f8a4a8da7 0x1b4e3d986d314df 0x29a2539c951099d 0x292a534c2eb05e2) (w 0x29d62a0833107da 0x29de2ca82bd0385 0x109c19889fd0a92 0x1eac3dd87a307da)) (q (w 0x1dcc2db85ab0b72 0x29d43d986d30f62 0x1b4e3d986d30f62 0x1eee2ca82750b09) (w 0x1e92333c6670645 0x16442f14a758296 0x29ee2e4858694f3 0x1e9453ec14b05b1))))) (q (q (q (q (w 0x10bc53d826d1202 0x1eb43a984c3067a 0x10ba480c1f5097e 0x9fc4e08a7b005a) (w 0x52c52e82d694ff 0x1d4c4808a7f0f4a 0x16e43d184bf0f5a 0x133a480c1f50f66)) (q (w 0x240432486db0d32 0x1eb425d87af090e 0x81c53b4649897e 0x19242148a0f13fa) (w 0x1b4c3d887730a5a 0x1ebc26187a90766 0x16e43d187b70976 0xa0453d44298f66))) (q (q (w 0x10ba480ca530022 0x132c45184310666 0x1b6c36a86990cf2 0x52c236868b0d1a) (w 0x283c4808a7f0f4a 0x121c214835f06de 0x12fc3d687530ee6 0x1ebc26187a90766)) (q (w 0x16e43d187b70976 0x234416944298f66 0x14b43d284cb03ea 0xbac136827f0862) (w 0x161c4fe84810712 0x1ef42c88a790bca 0x1ec42dc87a30852 0x1ea41d987b30da6)))) (q (q (q (w 0x1edc25d87af0986 0x1ecc52587b10662 0x165413a85868853 0x1b6e0a5846c8d1b) (w 0x169a335c66b0645 0x24062c1858b053a 0x10a63d984291499 0x70a529c3cb0ad9)) (q (w 0xa644d385690a1a 0x161c2f28389071e 0x1eca52ec59114f2 0x26242674a6d94da) (w 0x29de1da80890742 0x98c29686e706be 0x15b428681c3043a 0x29ee3d887730ad2))) (q (q (w 0x283c0c0820f14e9 0x1b9c324808901ee 0xeb41c383cb0a5a 0x16e43d1868d14f6) (w 0x10a452e87bd090e 0x1dcc3d886d30662 0x1d4c3d98a6d0f52 0x10a614b85868303)) (q (w 0x1ecc3d781811495 0x1ecc52687b3147e 0x1a0e34183228303 0x6063d9818114dd) (w 0x1a42507c93d09a1 0x141b946918d42 0x28f4324833d0a5a 0xeb42dc87a3055e)))))) (q (q (q (q (q (w 0xcac369848714f6 0x1ebc3d889fd08ca 0x111414b87530976 0x1ea40c085930b0e) (w 0x28f2324c7b30986 0x28ac00280f7067a 0x269c3d2835f06e6 0x29e42f28481060e)) (q (w 0x130c232832b0da6 0x161c14b81c30ea6 0x6042c984451416 0x1ef20c0c7b10ee6) (w 0x1ecc52581810c92 0xc5c45a868a8303 0x1ecc0c08a6e8c93 0x1a2e46882d48303))) (q (q (w 0x14ac294806906e5 0x22d625185e28ee7 0x178c3de4a3d8b2e 0x293252ec481090e) (w 0xb4a0c0c7b30302 0x25742f14a4d84da 0xb6c10f821094df 0x29ee044818494eb)) (q (w 0x2244c9c9930309 0x23be07b88ee94ff 0x241a540c06706e5 0x36414d41e583ca) (w 0x138e0d284e28537 0x168a144c1a30511 0x68c14345a389ee 0x8460d08210850f)))) (q (q (q (w 0x84a10ac1a10429 0x67c0ed42138342 0x168627b85a083b7 0x2412142c1a30509) (w 0x13dc2d3490589ee 0x155627a85548b4f 0x1452289c4f30a25 0x13d42ac451589e6)) (q (w 0x154e27a85528ab3 0x245228bc4f30a2d 0x67c4d949078346 0x1a9e0d086a6922b) (w 0x177a4d9c4f7144d 0x68c53a45df8826 0x7ee0cd81fa944f 0xdaa19cc31d0671))) (q (q (w 0x13ac284436b863e 0x1426277858e89d7 0x14f2138c19d04e1 0x13b429c453d89da) (w 0xfae19083ea8a73 0x190a0e6c1990399 0x694273458f833a 0x190e18f8a1c89cf)) (q (w 0x25ba1f0c32107c1 0x17dc001496f8366 0x17e62fc80028bef 0xa2f8c5f10005) (w 0x17d400145f38be6 0x35630680d48007 0x6ba2fac627035d 0x18ac0d7460d8c52))))) (q (q (q (q (w 0x18a631681ae8c4f 0xc8a0d7c62f035d 0x19a4191462b8cca 0x18b636385bc8647) (w 0x185a2dec6c90b79 0x1b2c30846178daa 0x35636580d48c23 0x1862304c6bb0c11)) (q (w 0x198430946198d42 0x18be366866e8c27 0x17c2319c6cd0c65 0x1b3c30645f18d9e) (w 0x18ae367862a8c1b 0x189a2f9c6c50be5 0x1b1433346278d8a 0xe35a80028cc3))) (q (q (w 0xc8a314c6b50c51 0x1a5c2fb43238d6a 0x199634b866a8bef 0x191a303c6550c0d) (w 0x195432946478caa 0x17e632a85f88ca7 0x420cfc19f0021 0x69400841b5836a)) (q (w 0x6860d08010834b 0x420d1c1a30021 0x1d4400841b38366 0x199e3c980108cab) (w 0x42334c7990021 0x1b94008466b8f3a 0x2600481c28023 0x70a006c00d0385)))) (q (q (q (w 0x102c4d9400f801e 0x177e27b85de8387 0x19e2273c06509cd 0x145c2b7466f9316) (w 0x27c44dc8229036e 0x19e615789068a2f 0x68a34bc4e30b05 0xc5a350c00d0012)) (q (w 0x50439646b585de 0x1b161ca856c8d77 0x27fa363c0650425 0xc4a364c00701c2) (w 0x87c10946cb843e 0x394366c2e905ca 0xb4429046cf8016 0x11b428d85d88dab))) (q (q (w 0x192c4c5896505ae 0x1b9650c81848bb3 0x162a3a8c409140d 0x612205c5850816) (w 0x1e661d287939322 0x26e23ceca3f0f65 0x26ce2b4856f0452 0x1552503ca1908dd)) (q (w 0x17ea50ec5e7045a 0x41c1f042fb85f6 0x175c4ab846c820f 0xf8617a848d0282) (w 0xfda51fc48d08a9 0x169c2c34a7581ce 0x2a16270858a9507 0x265a50dca1b05ad)))))))) (q (q (q (q (q (q (q (w 0x2a1e006800f0012 0x9b4544c3df0b0d 0x1aae0fa86aa9517 0xedc3c9c7930741) (w 0xf7c5424a8d8112 0x45c4cb4a8584da 0xfa43214997822a 0x2a4645f8316951f)) (q (w 0x180a498c9310ba1 0x11aa301c53506ca 0x14cc2b64a939432 0x1ee42d887b2952b) (w 0x2a664578316952f 0x150c2b64a9b8306 0x2a7e2998528953b 0x67a550c2230ab1))) (q (q (w 0x14fc3b94aa3804e 0x14e433286b0954b 0x157210dc21b0d63 0x4d40c14aa78a6a) (w 0x166c50e85e29553 0x2aae2cd85e2943b 0x11aa32fc65f0635 0x1b22556c13d091a)) (q (w 0xa942f446c981ce 0x5e406b80f2854b 0x1ec45434aaf82fa 0xfae34183ea950f) (w 0x132a341c36508d1 0x12bc1984ab1926a 0x25942e84ab3895a 0x2ade29a85d0956b)))) (q (q (q (w 0x15a229cc6af0a71 0x15aa357c34f069a 0x160a55cc56d06aa 0x161255dc59707da) (w 0x2afe13a8abd8b32 0x1ec419883ef0301 0x198434a84989583 0xe7c027836a8933)) (q (w 0x24ac266404f8746 0xc5c49b84cc8cc3 0x24ae54886a28d2b 0x204561c35f0741) (w 0x14fc47289dc958b 0x2b1e4a3818291cb 0x2b263b9857b0bc9 0xb9a367c0e70d9d))) (q (q (w 0x13943b94acb840a 0x2a4c0c14acd8a7e 0x14c41ca8aa09527 0x19cc4b34aa18a52) (w 0xa5c144404f809e 0x9943734673856a 0x2b462858330959f 0x2b4e22684450661)) (q (w 0x115e22f84570661 0x117e207838f114d 0x229e2a389a70bd1 0xc5a56ac5450661) (w 0xbc418c4ad785e2 0x151c18385e895b3 0x167418185e695b7 0xb9c071828695bb))))) (q (q (q (q (w 0x1692570c2e315bf 0x2a7a2d2c32706aa 0x27e42ae4a9f86be 0x259434e89a30ba2) (w 0x9cc17249f98d36 0xc342f44ae38602 0x166c2e64ae58a8e 0x2ba61028a8695cf)) (q (w 0x14fc28681e90ad5 0x2bb610e826695d7 0x247a288c511150d 0x26ac28e491f879a) (w 0x252e1d6894a95df 0x2bc6185830d150d 0x2a3a2a8c5510bd1 0xbc44a643e387c6))) (q (q (w 0x1cb457885e6951f 0x1cb2578c4810912 0x1cb6240848915ca 0x1eac22684270301) (w 0x2a5c52387b30b6e 0x1a34103851095e7 0x144621689970302 0x2bd60c0834f085d)) (q (w 0x52c15c8ae90f49 0xf7c2bd846b1416 0x14463a9851115ea 0x265a574c3ad0ad9) (w 0x52c57a87a5148a 0x11a423683df026a 0x265e1d9875314e6 0x14a42968a730a21)))) (q (q (q (w 0xecc4cb851186be 0x15b413186e6932f 0x11a2373c3ad076a 0x1b9c2888af594e6) (w 0x142c543818107be 0xae44cb87b70a1a 0x265e4fc84ce8a23 0x1b4c28587b70766)) (q (w 0x1ef424385110a66 0x2bcc3d985b90f46 0x1ecc5258a47152e 0x26d64da85d48da7) (w 0x292e13f820505c5 0x26d417582f10f4a 0x290415e87a7150e 0x1b4c2e6858d0b2a))) (q (q (w 0x2bcc54b8a47090e 0x12fc52a46d38f7a 0x1ebc3698a418f5a 0x1e9435d8a3a8da7) (w 0x29741ef8307095e 0x6045438a790bca 0x113415c82bd0a8a 0x16e43d587a315a6)) (q (w 0x1ec421887b30b6e 0x1cb428841818b22 0x173415c8a870a8e 0x16443d781811416) (w 0x16dc2dc87ab0f46 0x2a5c3698a410f66 0x14d45334181948e 0x109c2c145118766)))))) (q (q (q (q (q (w 0x171454b86bb89c6 0x1a62369ca55148e 0x144426584f915de 0x2a3c3d344f98766) (w 0x10c43d88359048e 0x13fc168852286b3 0x25941cf846d0baa 0x1a6c33b894f1356)) (q (w 0x121c1b284cb0d32 0xed4567856e8997 0xd6454384cb075a 0x285c2c187a50b1a) (w 0x111454b84270d1a 0x13e43db85b90f46 0x10c42438a470f66 0xbc4324435986ca))) (q (q (w 0x132e3d384690f4a 0xd6227cc2630ae1 0x295436987b509c6 0xd663d781810f7a) (w 0x291c288c5910d75 0x6041ac8a55152e 0xf7c13f84ca86b3 0x121c54b85830b0a)) (q (w 0xecc29a89968997 0x28da369c4870c93 0x1e943a9814b14e6 0x2bd2396c487142e) (w 0x121c373872d07be 0x153c3d985b90f46 0x2a1c26585930662 0x138c2dc87a30572)))) (q (q (q (w 0x1edc286850b0f66 0x291c54b87b10da6 0x297a265c7b506ca 0x155c2b8867b09fe) (w 0x7d4111821d0d1e 0x9fc1ef8a6908d2 0x26d417887a5142e 0x1e8c15e8a870f4e)) (q (w 0x1edc3d985b909c6 0x17342c685950da6 0x1ed41b28a47152e 0x132e3de84cb090e) (w 0x157417585330bc9 0x1a7445f89a3062e 0xecc3d384cf0d46 0x2a5c2c885cd0a06))) (q (q (w 0xbac5484557948e 0x1e9c2f286d38d26 0xcc41ef854b08d2 0x142c2718abb0b06) (w 0xd943d885570f6e 0x132c2c885cd0f6a 0x2bc452a8a47152e 0xd6426585911416)) (q (w 0x6043d78a47152e 0xd662e286968303 0x2902265c0fd0305 0x9fc17241818302) (w 0x1a5e1d98aa68aaf 0x1b9e2ca82790b0d 0x29e42f283090965 0x15342f2472d8b22))))) (q (q (q (q (w 0xcc42a58a788ea7 0x160c53a85848f47 0x6063ce81808f4b 0x27f23cec2230421) (w 0x15b23d3c3270b36 0xcc23d7c54304c6 0x2aac19847b1943a 0x1a7c2b047b3893a)) (q (w 0x1ef619384b28f6f 0x265e12982550bf5 0x142250ec1350309 0x27ba360c6650d82) (w 0x100436049ef8712 0x164c2c142938526 0x1742523c3ed1483 0x2702149c5d70526))) (q (q (w 0xefc4e64a5593da 0x297627187a4939b 0x15ba52fc8c10d45 0xa0c1744a6783d2) (w 0x9ee13d858694d3 0x1ea24fbc38913ed 0x16120c0c18114da 0x1a7c26847a984da)) (q (w 0xcac2aa4a6d8aba 0x2a1e34f856294eb 0x28fa4a9c95305ad 0x8a42f24a3f8dca) (w 0xeec3db84b69523 0x1ede06e811a896f 0x138a54bc14108d5 0x121c5474aa78416)))) (q (q (q (w 0x2aae0fa8236951f 0x1f42532c49714c9 0x1a8c2674acf8b62 0x121c49c8ad895df) (w 0x2bce0fa824095e3 0x1f5a57ac5b70fa1 0x110434a4af78b66 0x236646c823695f3)) (q (w 0x17e2469c43911a5 0xc5a57dc143028e 0x92c2fa4afd85f2 0x272c56c45f58492) (w 0x5242fb4aff85e2 0x12941984b01828a 0xdfc29e44a98952 0x2c0e17683168a7b))) (q (q (w 0x2c16124824b035d 0x1f3c007800d0eed 0x2c260aa82e6960f 0x160a583c009160d) (w 0x90a208c411080e 0x82c1734b0b813e 0x2c3e12d8240961b 0x179a203c40707ed)) (q (w 0x1a9c1224b118532 0xd7c1d246a78486 0x14ac1c583729627 0x26241d04b158a62) (w 0x2c1e3e78b06962f 0x35e0bc80d702f9 0x16120f3c1e703b5 0xb8a58cc2790b2a))))))) (q (q (q (q (q (q (w 0x15b258dc2e701c6 0x8ac03e4b1d844a 0x61258fc17502ee 0xbac18c4b21827a) (w 0x26bc4e889e89647 0x65c58f49af85ea 0x6dc12d899c93a3 0x27ac0fc86b6964b)) (q (w 0x2c9e1c383d68d6f 0x2ca611282990625 0x162c2c1829d0509 0x6840cf82449657) (w 0x2cbe111856a965b 0x14a2598c2ef0631 0x19ca3cec5310f3a 0x71c4e149ed93da))) (q (q (w 0xe5425941c78396 0x2cce2f385e51387 0x156259ac4310b99 0x9c3394b37845a) (w 0xbac4e34b3993da 0x2cf61268ad89677 0x1e9259fc52d10a9 0x1af245ac591116a)) (q (w 0x142c2b44b418b22 0x14bc16d82849687 0x178c2f283890532 0xb6c29742998a8a) (w 0x11de2f185e508ee 0x14c416d84710bcd 0x2b4c3d2890708f6 0x16142c180e70532)))) (q (q (q (w 0xb12297c4110b22 0x11dc3d2872d0896 0x7040dd84f5050a 0x39c14c84110a5e) (w 0xa662c885850b06 0x1a842a383070bc9 0x1734483829709e6 0x160c07382991416)) (q (w 0x14c214cc5910b0a 0x1e921c5c52b0716 0x16dc403444b884e 0x2212297c7fd08ef) (w 0x1b825a2c8450b6e 0x1bc25a3c08b0132 0x2d1e5a3875d010e 0x2d2640385b90f81))) (q (q (w 0x2d2e3e285b91059 0x2d363e585b910c1 0x158a5a7c3370745 0x16e44424b51876e) (w 0xecc5364b538faa 0x2c5e58b84d094db 0x16dc3b34b558766 0x16e44374b578ebe)) (q (w 0x16e43e34b598f9e 0x16ec3e84b5b8b6e 0xfc45adcb5b1082 0x10442c1844b0b06) (w 0x1d7409d87368897 0x125c2664b5d8fc2 0x2d8607e899496bf 0x1ae25b1c5430a55))))) (q (q (q (q (w 0x2d8c4fe46b9849e 0xa5c3508907040a 0x112c2e684f31416 0x2d962c2858301ce) (w 0x2d9e2c1847b0f49 0x1d545b4c5b90ecd 0xb9c2618a8096d7 0x2d941938b6707e2)) (q (w 0xe2c298852b045a 0xa5c3508907040a 0x112c2e684f31416 0x112e2c2858301ce) (w 0x2a0644585b90fb5 0x20b25b2c3b30741 0x208a5b3c8230b6e 0x93c3fd4b6d96ca))) (q (q (w 0x2dbe2ae855f0766 0xe2c2958b3705cd 0x1fec04c8758966f 0x34004866896e3) (w 0x243bd4b7390f2 0xe825bac7eb001a 0x67c11f4b778cde 0x2de600680090342)) (q (w 0x90411f805f1545 0x2dd60078b749547 0x2de25bdcb1b1545 0x2dec1734b79801e) (w 0x24006865496f7 0x2df63b2800f0eca 0x2dfe2f284130b45 0x24006800f0efd)))) (q (q (q (w 0x96c5514b81900a 0x161420589049707 0x15bc1c889b8970b 0x87c17249b98ad6) (w 0xcdc3fe4b8785d2 0xa7c1714b89900e 0x7a40f1823e9717 0x151c5bf8ada971b)) (q (w 0xc1c5704b7f860e 0x278e4f185a2971f 0x2e4612282010d4d 0xb9a592c54d1649) (w 0x2b0a5c9c1fd13be 0xa5c5c54b958cee 0x16864f185a09717 0x278e1da83bb1061))) (q (q (w 0x2e5e24384890e99 0x2e663a584410e11 0x2e6e42d84410e31 0x1cc25cec3cd0add) (w 0xe825cfc7e70912 0x14fc2b54ba18cee 0x2e961b2839e9747 0xad25d3c3650741)) (q (w 0x125c42e4ba983aa 0x17925cbcb970e76 0x25943274bab8b22 0x2eb61ca85548c9f) (w 0x2c525d7c1e30485 0x82c2984bb18416 0x2a262c68a889767 0x1da24d2cb971349)))))) (q (q (q (q (q (w 0x2eb42f34b978a6a 0x7445854bad8bca 0xf241e7833083a3 0x257424e84b28793) (w 0x2c2e2098ab3071e 0x2d8a5dac5430a59 0xc941ee4bb78402 0xcac1eb43db87b6)) (q (w 0x88c114823e87bb 0x2eee15f87549773 0x2ef63af896d0b76 0x2efe12180610429) (w 0x7a40f181b7171a 0x98c1328b7c9783 0x2f1601f81329787 0xd2584c3091611))) (q (q (w 0x13441d1834b002a 0x277200ac3b50162 0x17a201ac53f054a 0x133a152c5e51616) (w 0x2776244834b9256 0x2c72585c5b10ecd 0x16d43aa4b1d8a9a 0x282c2c882bd0eda)) (q (w 0x2df415e8b6a978f 0xae42dc87549793 0x2f1e5e38b7d0ece 0x1d942a58ad312c5) (w 0xa7c2f282b90eaa 0x1d965e38bc90b3a 0x16744b1c29f0bcd 0x2f261b2846c978f)))) (q (q (q (w 0x179a5e5c3d10661 0x13416b4bcd8616 0x7e446388cf046e 0x147e0fc851e979f) (w 0x8e25e8c4870ec1 0x91c05f4bd39286 0x2f5e24085e897ab 0x17525ecc06702bd)) (q (w 0xc342f5492d925a 0x10dc38d45eb9566 0x10d443444378866 0x1c5a21bc4370e4a) (w 0xa225edc83b0882 0xa2614e857f01ce 0xf66193832b07b1 0x10de21b8bdb1091))) (q (q (w 0x162a5edc3651125 0x18411f4bdd89c6 0x242e106890a97bf 0x1f25efcbdf0485) (w 0x5f42f480590732 0x16ac3b34be182ee 0x2f9628689b897c7 0xcbc27984610b99)) (q (w 0x1342230c32909ee 0x3c3504be78766 0x2c960df8b248d43 0x2ea25dac2011769) (w 0x13c42734ba9822e 0x2dfe0de8b7e89cf 0xfaa480c99b1201 0xcbc3d343218642))))) (q (q (q (q (w 0x1b0627786c087d7 0x2f922f5c1bf0bd5 0x6640e347a7836e 0x2a400280aa838f) (w 0x2ae1928acc8153 0x2dd2566c2230aa9 0x169c2c24b758fd6 0x23c43f14be58816)) (q (w 0x2fae17e89b497d3 0x13325f6c53f0fa9 0xed43834bef926a 0x88c10a4bf1906e) (w 0xf825f9c23f17be 0xe1c1b94bf586ca 0x2fe627a877297ef 0x2ff62788bfb865a))) (q (q (w 0x2ffe27984f50ad5 0x14ac29480690421 0x300e0ea819e9803 0x301637b83b7104d) (w 0x301e295838b0ab1 0x19aa604c00f1659 0x19ae004800d001e 0xd942914c0b90fa)) (q (w 0x303e06e8158981b 0x11a608c201047d 0xe6403f4c1386b6 0x37606e82e4982b) (w 0xb8c367820302b1 0x9fc5c246cf85ca 0x116e22d8522970b 0x1b3e13f86cf0b0d)))) (q (q (q (w 0x1d4a60bc54d0bd1 0xb8a60cc54d0b42 0x7f45bd4c1b8446 0x8f415682e2983b) (w 0x3400781a4847b 0x1a8260fc4f10012 0x3c0cf4c2184e6 0x18a631486509847)) (q (w 0x2c6c173806702b1 0x30961058b7a8ca3 0x17e21f8c3f10b05 0x17e209bc139026e) (w 0x9841204c2781f6 0xb9c1828c209853 0x9fc1714c2b85d2 0xb860a882e0985b))) (q (q (w 0x17924cbc9970cd9 0xc1c5be4c2f8b42 0x11e41fb4c31853e 0x30bc53a85a29867) (w 0x17c4ef45a3975a 0x2f7a53ac2e305d2 0x8a46174c35844a 0x8a429545a38b46)) (q (w 0x9443704c2f980e 0x11ac54485d4986f 0x2e2c5c68c1e9513 0xae415e8c1e9873) (w 0x34007870c9877 0x1c7638e80090e3a 0x179a212c425030d 0x13ec5a84a239446))))))))) (q (q (q (q (q (q (q (q (w 0x52c3108a7f1346 0x30f604483b711f2 0x68261fc1fd1635 0x78c620c00f0012) (w 0x2092621c2b5053e 0x1e0a622c4bf0986 0x20ac007800d0012 0x311e09d873a9057)) (q (w 0x2132624c18511f2 0x311a625c82706ca 0xd945154c478296 0x6cc0ed8bde989b) (w 0x31462dc8886989f 0x314e08480fd0e2d 0x3400780090f19 0x5dc02c807c98ab))) (q (q (w 0x52c3944c5782fa 0x4f43984c598282 0x1d5c07f87e298b7 0x3fc3e34c5d8e22) (w 0x1f12629cc530e1e 0x23e262fc7d3174e 0x42630c23711d2 0x217c62a4011801a)) (q (w 0x25de4bb823698ab 0x3400780090ccd 0x2dca632c86f18c7 0x250c1d04b73801e) (w 0x21c6304943846e 0x2644654c6783f2 0x31a604c83a49197 0xc6255ec2791579)))) (q (q (q (w 0x1440fd4c6b849e 0x15620fdc2d305aa 0x2644904c6d8732 0x31be50c8aac9243) (w 0x31c612680871329 0x9c428486470d85 0x13cc2e64509851e 0x2284405464789ee)) (q (w 0x7ac13446c393ce 0x8fa134c0c1017a 0xb0c41548a1855a 0x9fc2c34c738582) (w 0x27d60de89f498eb 0x20e24a9c95308d9 0x8a40604c778b5a 0x21c0c24c79845e))) (q (q (w 0xbe417d4c7b8296 0x31f633b8b6485f7 0x1e1a63fc1f50a41 0x19b2640c25904ba) (w 0x1b02641c493091e 0x16343d44c858802 0x10f621e8a488f53 0xee42ae834909a1)) (q (w 0x157621c86648773 0x124c24783b306d1 0x82453a4369890e 0x27ac1dc83689493) (w 0x25944d1893513d2 0xc6432c865b0cba 0x16e442043698a6a 0x27ae0a8892e8773))))) (q (q (q (q (w 0x9021c1c3830a75 0x121c267453b841a 0x321e2fc8c8294eb 0x19c62fc86710671) (w 0x2a7e5218a9f16c9 0x1d7a644c4970e71 0x612645c8390296 0x10f43584c8d8132)) (q (w 0x19744b289350ba6 0x170434a4c8f8cb2 0xee43e34c91936a 0x32560a385ec9927) (w 0x1ce229cc6270a71 0x271418c46278276 0xf4c2b649c58bae 0x97c12d8786992f))) (q (q (w 0x2d4612b8b509933 0x326e2c5840b07ed 0x11b264ec1e103b5 0xc8264fc5d70a36) (w 0x1ac41494ca1868e 0xfec1a386c09947 0x25944c58a88994b 0xb5c0408af29513)) (q (w 0x1a645384af3830a 0xd1c20286c0994f 0x133c0b285d506fe 0x32a624b84cd0bae) (w 0x32ae312860115e5 0x17b253ac3bb14e9 0xd1c3314cad820a 0x101406480170cc7)))) (q (q (q (w 0x133c2ea83810096 0x5940c28183099a 0x188c49a86d102ce 0xb5432688cf0c32) (w 0x5e17a813b092e 0x12e0a58487158d 0x1016185830d0f0d 0x32be45688cf15e5)) (q (w 0x15342f48ab91565 0x133c2998bd69963 0x19744d189350ac2 0x164447d4bd78cb6) (w 0x10e43364cb38bce 0x32de50c8454996b 0x79a65ccab90939 0x11c42c341e7804e))) (q (q (w 0x8fc01381da9977 0x32fe4568184997b 0xb52660c489152d 0x142c5ce4cc38276) (w 0x331e10f830e998b 0x15b2664c5910bcd 0x2644e34a5994b2 0x32560a18c949997)) (q (w 0xc52656c1031959 0x166c4e643158cae 0x1ab65f786ac999b 0x2db61af837116d9) (w 0xc9c19587510f61 0xa1607382848f63 0x1d7a5f7c53f0ad9 0x21c49d4ccf98a6)))))) (q (q (q (q (q (w 0x23a411b4cd1849a 0x121c0a58a8899a7 0x61c04a8afa99ab 0x16a44234cd78306) (w 0x211c2d4884899b3 0x52c3c78cd499b7 0x259464f82d699bb 0x195c32c88cf129e)) (q (w 0x19644678cdc993f 0xdec6524cdf8cae 0x133c2ea85d715fa 0x1b6436d846b099a) (w 0x91c65586930d46 0x121c0a58cdf15b2 0xbc440a84c11072 0x22a42df87e31096))) (q (q (w 0x1b6a1bdc83b0ae6 0x140c59a4ca586ca 0x174c52184d10b1a 0x19744b289a3126a) (w 0x2cd61d986590cb6 0x1bcc670c2610ad9 0x21141d683b50a66 0x259453884cf0bae)) (q (w 0x338e32e89350cb2 0x90429683ad1589 0x96c2a182010ada 0xae415e8786958b) (w 0x97c15c878699cb 0x1e1c14586c099cf 0x15bc299850d0ba6 0x20541d683b10ada)))) (q (q (q (w 0x2b146724ce98b7e 0x33ae32b8677158b 0x13e28384fb009d 0x904296808116d9) (w 0x141c1008ce48a0f 0x13c191862c8a0f 0x141c12385630692 0xecc59a84d10a66)) (q (w 0x205428c8ceb108a 0x15cc2df82a9107a 0x268c32b867708ca 0x124c32e89350cb6) (w 0x339a027cce3091e 0x62c38b434984b6 0x335c57d817901f6 0x320c3798077045a))) (q (q (w 0xec41da8ce90ada 0x1e1441e8815075a 0x1ce424784930902 0x2bea283c135092e) (w 0x10fc6418cd701f6 0x18b415f87168c5b 0xd24579850709a2 0x15cc3c2883d102a)) (q (w 0x195c46788ad1926 0x197449a865912ca 0x2cd21a4c7e319c6 0x210c1a488450a6a) (w 0x212c1788317009e 0x20ec64988a90fc6 0x1a32027c37b1046 0x142c198878707de))))) (q (q (q (q (w 0x15bc2a185410a1a 0x110a1a4c83f0ada 0x1312283c62b0d0e 0x13e3af837b009e) (w 0xdee10e82290a59 0x14d45e783690a41 0xc6432b89ab03f2 0xc5a1b4c2f1049e)) (q (w 0xbc4260883919be 0x20ec3af87e31096 0xff406985088c5b 0x259416a846b0baa) (w 0x23e430e864b1316 0x2b421fec4870296 0x1a1e2b6856f0a9e 0x1a1c568c3cb1795))) (q (q (w 0x61c477823a95e7 0x195c13688ad118e 0x23be1788317123a 0x16f41bd85011625) (w 0x8e400d8afb19ca 0x231c33b8843030a 0x249c32b81f9115a 0x20541238319138e)) (q (w 0x18b441180990f0a 0x15cc3af804f0f56 0x212c17888a90b7e 0x16f63f18c930552) (w 0x195c0fa8b950a59 0x339418b88ef0a86 0x22a43f1884b05e2 0xd241d680991926)))) (q (q (q (w 0x208c04c83fd1072 0x1d7c02787ab0c5a 0xbc445485bf0ae6 0x324c154883b1096) (w 0x23ba1a4c5bd0fc6 0x2641a4884303f2 0x13c3d5862d1046 0x1f8c649884b0ebe)) (q (w 0x14cc5b6852c8693 0x2cd40fa88430cee 0xc644e386b70cae 0xd24422824f0766) (w 0x208c04c83fd1072 0x1d7c02787ab0c5a 0x212c178883b0552 0x324c45485bf0fc6))) (q (q (w 0x14cc52c404f8ae6 0xb4e0fc82d28693 0x1b040d6828f0d62 0x175c2ea837f0802) (w 0x19641a388cf12ca 0xc645788a8f0cae 0x175a0d6c48705e2 0x19744b289350692)) (q (w 0x98c3c3428f8cb2 0xebc642434784ca 0x133457e85d50762 0x16c44204349899e) (w 0x13e02783fd908e 0x2d8a2dec0f71171 0x13c3fe462d89ca 0xa8c14f85e4809f))))))) (q (q (q (q (q (q (w 0x1ade55c82a48d63 0xeec5eb48ef8ada 0x296615d8786923b 0xdca547c10d125d) (w 0x11cc1c4890b0756 0x2eac53c822513be 0x13942a382010a5a 0x33942a382010a56)) (q (w 0x2eac4cf4b139926 0x2db61148225166b 0x16444c389171141 0x324c6728b6d133e) (w 0x22a4589884109c6 0x2fba450c04f0f56 0x133c67283ad044a 0x120418c865d126a))) (q (q (w 0x324c5d58a7905d6 0x2db6420899f0a7e 0xbac41c89dd0e71 0x143415287b3080a) (w 0x2ae437983ad0796 0x91c1268bef1746 0x277641f853f16da 0x267c4678a4d130d)) (q (w 0x3392526c3190cae 0xbac4cf85910ea6 0x261c136891a96db 0x1f8c0fc899f0fc6) (w 0x277442184e316da 0x246e41d8c931082 0x10c41b883eb0965 0x120453884cd1046)))) (q (q (q (w 0x151c4d38a790712 0x211c15e8ce5080a 0x211464988410b62 0xbac18c865d126a) (w 0x246c422824f1076 0x13c45087fd1152 0x10166728c9287d7 0x210420285471669)) (q (w 0xfae02788a907d6 0x101642084e31499 0x210c0fc824f05d6 0x12843d249dd8fc6) (w 0x267c2c887b11992 0x138c20282ef0e72 0x2114127883f1082 0xfac4ee884303f2))) (q (q (w 0x2284454891b108a 0xfae02787fd0fc6 0x322a202c1f10ad5 0x33ac56c48a18972) (w 0x2b1248dcc930fc6 0x246c1238cab0cfe 0x22843fe884b05e2 0x22a425e88230fc6)) (q (w 0x246e1f58c930ebe 0xae43798c81195d 0xbc456c8c3d0cae 0x14b24eecc930fc6) (w 0x32bc4de4a4d9586 0x2b0e3f182f1048e 0x211456189dd1081 0x208c3af88391236))))) (q (q (q (q (w 0xfac25e84b91142 0x22a43fe87e31096 0x277604c88f89237 0x2b0e04c8a9911f1) (w 0x12f43af88391046 0x212c17883eb0972 0x246c3d587fd0fc6 0x2b162468a889237)) (q (w 0x174c64c85351089 0xb5406785090572 0x32bc4b2848b1172 0x196464f88ad119e) (w 0x16fc17882a90cae 0xc5c3f1814b1926 0x210c3f182f10ae6 0x26450d448b87fa))) (q (q (w 0x208c24587ab03f2 0x12f4450875f1072 0x212c17883eb0972 0x210c45487fd0fc6) (w 0x138c45a448b9236 0x210e1b289e08a13 0x28f4284850b123d 0xff441f859114de)) (q (w 0xff425c8508916b 0x22a41f5848b1626 0x14262a68ce487fb 0x122c649854719c9) (w 0x1e9248dc3fd1152 0x267c2c8883f0f62 0x142448d884109c6 0x12e42458c9307fa)))) (q (q (q (w 0x22d21fec8a907d6 0x239c42247b18972 0x195c3fe87b1116b 0x208c04c8185115a) (w 0xfac450875f097a 0x1eac24588a90fc6 0x142445a47b187fa 0x61445686570f62)) (q (w 0x22a41fe87ab0132 0x12f4450875f1046 0xfac3fe8c930fc6 0x16cc44d43eb8916) (w 0x121c42d43fd8b5a 0x297c266448b913e 0x1eae2d6885a8a13 0x1c123d8c5ad1069))) (q (q (w 0x67c15a48a18b5a 0x30840078009001a 0x246e110817a916b 0x1b2e17286cb05d1) (w 0x53e2f98615029d 0x23a60c388e90475 0xb9a4f0c5f71609 0x28f61168a1b8446)) (q (w 0x2222589c41b1151 0x22bc0c24b358b62 0x2c1c28687d496db 0x246e48d82e6972b) (w 0x28ec266842314c1 0x107420f8a9294c3 0x10941d1441d94c2 0x1a8c34c86250cee)))))) (q (q (q (q (q (w 0x2a4e2dd8af494c3 0x221a314c62905fd 0x9fc57ac5b70b66 0x2f3e24385d49797) (w 0x2a4a640c087124d 0x14b2589cb13057e 0x16ec57b45498a92 0x2645c9818095ef)) (q (w 0x2540a74b938102 0x16042254c85811e 0x8142a445818afe 0x322e05282448a93) (w 0x1c02640c24d1901 0x1c064f186f10766 0xb924f1c13d1425 0x2a4a509c17102d6))) (q (q (w 0xed44124bcb9796 0x326626684d1090e 0x327e28682650add 0x7f4655c2590481) (w 0x335e3c4814e995f 0x106c62981010e15 0x338e04c81868203 0x73c1214ce781fe)) (q (w 0x7a41214ce984ba 0x346204ceb839e 0x2b7466482869883 0x33b6184815102d6) (w 0x84c0bd854500f9 0xa1c111800b01da 0x1e92677ccc90bd2 0xb0c3504cf18b22)))) (q (q (q (w 0x270c5d54cf38582 0x191c67949c39992 0x261c5058c1e99e7 0x340ac4cf58b22) (w 0x19442964cf7801e 0x33e626082050a8e 0x33ee183830318a9 0x1f1a1dcc4c30771)) (q (w 0x130c58983b9057e 0x98c13286a08773 0x33fe45f82ca99fb 0x340644b853f1121) (w 0x22681cb011609 0xadc45a4d058576 0xc1c60d4d078576 0x33e61838cf89837))) (q (q (w 0x342618182a30bc9 0x21e24f1c48913c5 0x9fc66c4d0b9336 0x244455582e299b3) (w 0x21c66c8c9105d6 0x2aae4258487049a 0x1ce4686c2fd1921 0x23ec55586f30316)) (q (w 0x21243fe884b090e 0x130c1dc88fa9557 0x306c1518d049a1f 0x17a42f38151125e) (w 0x9fc50982e512ea 0x65418485a9108e 0x1d7c5558849107e 0x2c4c41d84c11072))))) (q (q (q (q (w 0x343c26181810772 0xc640368bd49a0b 0x185c32b82eb02ce 0x22b41d68975013a) (w 0x60c563892f0c3a 0x3dc0928111021a 0x62c39c813d0912 0x130c3af84c11072)) (q (w 0x436488823a80db 0x8742598a0d0102 0x17a4616859703ea 0x33e4367812f038a) (w 0x341c4e083071836 0x16a4423827f00da 0x2aac6878d050316 0x1ff441c875f1092))) (q (q (w 0xee4589883f1076 0x1b626184c10302 0x2b74092ccef05c9 0x2c24250830902aa) (w 0x11d417343b9832a 0x1b3e18382231446 0x24be0de822315bd 0x2aae17189750425)) (q (w 0x2b7e2c88cbb14f1 0x2f5628682650ad5 0x14aa5b9c87916e5 0x2b2a65dcc1f1882) (w 0xc1c50d4acb860e 0x25de4bb84ce9437 0x33be126808b138d 0x8742cd86b70d0d)))) (q (q (q (w 0xc1c50d82e70ea6 0x34161838c168d6f 0x84a23ac6b708ea 0x286c23f80690a4e) (w 0x179c17285e90386 0x2c24250830902aa 0xecc5eb88e680d3 0x143c2b741c3849e)) (q (w 0x149e1278a6a88ff 0xcb419784b312c1 0x29ae2d488669437 0x29c2584c5b110c1) (w 0x20ca34fc5270d3e 0x29c2687c7c50b6a 0x28da543c3b3150e 0x15f42984d1186ca))) (q (q (w 0xb8c58d8651050e 0x1c1c24386f48ca3 0x345625f8c929a27 0x15b268bc24f150d) (w 0x6143ac4347868e 0x1a8c45f86250636 0x2d1c38086c3099e 0xfe43434d198302)) (q (w 0xec41d782fb0cda 0x1b8c37c8707075a 0x133c123824b0dde 0x1a6418d82cb062e) (w 0xb2a371c1bf0cae 0x1b84377c3b51272 0x1b8e37188ad030a 0x1bb40c283b5128d)))))))) (q (q (q (q (q (q (q (w 0x4d468c86e30eb2 0x25da371c181168e 0x1be60c087010d86 0x2ae42b6838f07ad) (w 0x874110817b0df2 0x1b8c51e82e703ea 0x1b8e0c08b47060a 0xc8a49ccbd10ee1)) (q (w 0xb2c34483791006 0x19ec32b84430742 0x22b418e834307fe 0x61453f8a310c42) (w 0x4d448d4977876a 0x1204689893912ee 0xc142df8b4b0dc6 0x5ea48dc181168e))) (q (q (w 0xb9c37182210902 0x246c25f81551046 0xaac11c46e3860a 0x31c448dc657118e) (w 0x1f2c37b824d0596 0x2d1c37187631002 0x604589806d023e 0xd1a371c1950256)) (q (w 0x4d41d68845147a 0x24d40c284cf14e2 0x289432b865d115a 0x1d7c39c84970132) (w 0x6f43fe88231096 0x59414a8ca8868f 0x185c4b289350ae6 0x26d432c865d1a1e)))) (q (q (q (w 0x1cdc09e82fd144a 0x20dc3ae87fb1026 0x133a14ac5bf188a 0x253c49a8a37073a) (w 0x1ca451286570cba 0x2dc404c87710ec2 0x1d1c17e8898873b 0x2fc02f815892ef)) (q (w 0x15b4111822f1636 0xbac12383ad12ee 0xc5c473831b099e 0x2daa5e8c6570d32) (w 0x4d45e888ad030a 0xd841d88ca297a3 0x133c53884cd07f6 0x16d422a8aad146e))) (q (q (w 0x22b44c589650d32 0x1ccc3e081850c3a 0x1fe440887590ffe 0x4d41ce8bd11006) (w 0x133a51bc2170b7e 0x100449a84430762 0x17b44da865d0d0a 0x4fc17e8a65144a)) (q (w 0x1d3c3ad87610e52 0x25c048839d0ee2 0x91c57440919726 0x239c18d84cf12ee) (w 0x25e32b8699062e 0x4fe3a3813d10ad 0x29c41cec93711cd 0x68c101806a8d0b))))) (q (q (q (q (w 0xccc217802f01ce 0x2d41d083a306be 0x15b40eb83ad0172 0x2d651e81b704c6) (w 0x2d43b5813f0309 0x25c45686770d0a 0x1b2c51e85bf0122 0xd1c25f8295146e)) (q (w 0x202a048c1bd0302 0x19ec34c80b514e2 0x1ccc5908621115a 0x2443ac87ff16e2) (w 0x269414a8a370d96 0x6f40c08347097e 0x2645b68a248123 0x209c39e84bf1332))) (q (q (w 0x20ec43587631002 0x4bc371818b0122 0x1b408f8131024e 0x1bf2048c1811626) (w 0x2d637480978b72 0x2e63508c4105d1 0x3104171816905d1 0x191c16082c30d42)) (q (w 0x24403684c508a2 0x123c1a18506824f 0xe8c26784d106f2 0x33fc33f86a30742) (w 0x208c42586f3076a 0x12fc40a883d0ffa 0x16fc589811f024e 0x2d340c0806d168e)))) (q (q (q (w 0x1a843654127832a 0x191c16082c319ee 0x62c68a84c508a2 0x2c4c0368091024e) (w 0xb9c3128a1c8123 0x1be426781f50d46 0x16bc38241278e02 0x4c20b4c3b50263)) (q (w 0x5a426786a319fe 0xbdc1d788d282d3 0x1dbc6868728852b 0x24445543478ee2) (w 0x1b41dc84c48123 0x1bbc04b43b98122 0x1b8e67f86a2812f 0x60237cc6ef0dd1))) (q (q (w 0x25e0c086f9012e 0x1adc4048aeb1701 0x6141d0813506ca 0x1a8c34c86250cee) (w 0x1bb409383b5099e 0x191c04b87590ffe 0x21da04bc181168e 0x110c34483230b6a)) (q (w 0xc7c1bc83ff0686 0x1a8c1d083a309a2 0x49e1da8cff0cfe 0x496184812505cd) (w 0x234e17182c31881 0x17a40928ced1836 0xc245a580970902 0x12fc1608647032a)))))) (q (q (q (q (q (w 0x24403683b908a2 0x26040b486f8812f 0x1262092c8dd0302 0x16bc6804169909e) (w 0xffc1a1816906ca 0x1344293831f06f2 0x1a8c35f83a10746 0x173c1da8cff0cfe)) (q (w 0x12042f481310a66 0x317c2938bec8263 0xee6299867f0d7e 0x1ba43e483b519fe) (w 0x260424085e90262 0xc2403488dd024a 0x6040ca8b4702c2 0x2d34048806d012e))) (q (q (w 0x4964718656812f 0xb0416184750f0d 0x280c11c4131907e 0xbac18c8657118e) (w 0x4c4422824f0386 0x1f1c262875f0132 0x27f2098c7fd1046 0x286c4e183270ea6)) (q (w 0x31cc1838591097e 0xffe228818b1a1e 0x151c10286510bc9 0xb0467988d288eb) (w 0x122465b449988a2 0x215c4468099030a 0x19463a3876b027e 0x1be62b683cb0965)))) (q (q (q (w 0x1d4c2a682630b36 0x32dc59047c79a0a 0x2024471c48911a7 0x1ccc3ac8b710ffe) (w 0x11d43e386510386 0xb0425f8a1b0932 0x310467b82e888eb 0xc1c67982c31387)) (q (w 0x286c16083ff08ea 0x62c09884bf08a2 0x1f1c47388648263 0x22b432b885f0932) (w 0x1d8c25f8999030a 0xffc1618cfa87ff 0x200441387630132 0x4c60c581311076))) (q (q (w 0x15341318cb91a09 0x496092831a87ff 0x133409b83af1969 0x24d40c2843d099e) (w 0x4de32b865d115a 0x19b223accb90bd1 0x2c82248c4950922 0x126639784959186)) (q (w 0x10f426782950999 0x1a64124824b062e 0x122445681250cae 0x1e544398897030a) (w 0x1d1c40e813f10ae 0x104c37c42958132 0x1be63a9854d1a0a 0x17a42f283cb13b5))))) (q (q (q (q (w 0x1d2a3e3c53f17de 0x98c37c4a038b5e 0x8dc3558c0a8df3 0x1f1c2f2824704ca) (w 0x257c22a88911a02 0x2c8430e86211316 0x1be404c885b0912 0x12fc0c08a030b5e)) (q (w 0x9942cc8b068d57 0x1f4c29f87c70bca 0x18743eb898b08aa 0x1f642448b210b52) (w 0x1be435587c90e5e 0x12fc04c81c3052a 0xa564c089450302 0x119c299851b167d))) (q (q (w 0x2d942938a7106be 0x19dc4d18935030a 0x196c32e81f5115a 0x93c18c89c70cae) (w 0x2a64590451b8132 0x2643a5885b0d57 0x1f24355872e8fb3 0x251404c87d90b5e)) (q (w 0x12fc14a82eb1302 0x23ec46e89830302 0x24404b818b0262 0x246589806d0302) (w 0x24204bc481099d 0x22c0924131857e 0x182400a4295849a 0xc643c3865b03ba)))) (q (q (q (w 0xa541758301060a 0x10f42678c830c0e 0x1d7c67f867f0d46 0xed441e8815023e) (w 0x934411808b1076 0x5637987fd032a 0x212c0ca80690989 0x1b40988849002a)) (q (w 0x324200acb130302 0x212442582fd092e 0x776175812480d3 0x6c11c42958132) (w 0x249c32b8137118e 0x4de04c82950632 0x181e29f8cd91555 0x2114123883f08ea))) (q (q (w 0x296223ac181049e 0xffc23a86ab8606 0x205409b824f108a 0x1ce43c2883f107a) (w 0x11d60c0875f0316 0x4e400d85f90921 0x61411c843d019a 0x197445688c7126a)) (q (w 0xa5418c89270cae 0x181c2f447d98132 0x21141ff86ab1092 0x11d424087d9049e) (w 0x1ce4262875f00d2 0x208c42480150316 0x20fc3c2883b0ffa 0x2440368815107a))))))) (q (q (q (q (q (q (w 0x560988b130302 0x93424381dd1921 0x1bc4622875d106e 0x2bba034cb47106a) (w 0x216c1da8cff090e 0x2fc20eec89f0e0a 0x197449a84cf1922 0x2d1c092831b05d6)) (q (w 0x11d60e2823a87ff 0x30b44e0891103ea 0x16a4381460784fe 0x324417586070d57) (w 0x44c1ff824d0e0e 0x335a1ffc181168e 0x1540c280cd08ce 0x195c00e89c7115a))) (q (q (w 0x49418d899505d6 0x19fc1d183a1063a 0x344c1da824d19fe 0x2d1c25f82cf07fe) (w 0x1a40ee8be30302 0x58445e8181097e 0x1d74126812480ab 0x1a60c08b470de2)) (q (w 0xd0c1bc84830a0d 0xe8c1d084cf09a2 0xed467f867f0d46 0x21ec434870510b6) (w 0x44c30341dd9042 0x49412686aa86f3 0xc240c08b4706f2 0xc2403481dd17c6)))) (q (q (q (w 0x4c4048811f00aa 0x545a38195097e 0x156589818100da 0x155a034c8f5101d) (w 0x16a40c2880d026a 0x341a0eec6a30c4a 0x15403443ff9836 0x343441b40558262)) (q (w 0x269441388350e6e 0x15d41a44507897e 0x195c34c8aad0baa 0x1874456898b12ca) (w 0x216c3a582fd1642 0x26944108869113e 0x195c09a8cbe8693 0xbac15b83170d96))) (q (q (w 0x1d22303c27f06f2 0x324417e86ab8b52 0x1e142d4889c8f0b 0x2641a4860714d6) (w 0x1d8a303c4bf134a 0x26942838607068e 0x28344ed4347897e 0x17a42f28081043a)) (q (w 0x4bc1838379185a 0x20cc13f83ff1a0e 0x60441a875d0b52 0x12fc0c58a1b0226) (w 0x98c1328c0a87ff 0x225c680856d1a12 0x11542678a71075a 0x1874456898b0d32))))) (q (q (q (q (w 0x216c3a584891642 0x141e0c0809910d2 0xde4303c3071a0d 0x16a442c47858226) (w 0x4dc12387c6907b 0x207c43b8895111e 0x16a422a8a710f2e 0x1874456898b0d32)) (q (w 0x181c04c86ab1642 0x341a09bca1b107a 0x1f6412788571a0a 0x213c3c488170e76) (w 0x2643c281370902 0x181e25f81131436 0x4dc30384890d55 0x286c04c87850226))) (q (q (w 0x141c3c28a6b097e 0x60425f8a1b0132 0x70c37c8650826f 0x44c68383071496) (w 0x1db2283c4bf1436 0x1d8c3b785070b52 0x1b41a383ff026e 0x24400a81310302)) (q (w 0x2a7209bc0550316 0x20241d6880b048e 0x11542678a710472 0x257c34c8d07038a) (w 0x188445689c11316 0x2c84244880d0c3a 0x1d645b887ff0b52 0x20043fd880f0e66)))) (q (q (q (w 0x1540c58137100a 0x4c400a84bf0226 0x5603680910302 0xfaa02ac14b0839) (w 0x2d3a036c0151526 0x2fa2048c1c917a6 0x16dc4454131802a 0xffe2db86fc826f)) (q (w 0x214a036c2bf00d9 0x2984268441d8b6e 0xed44618187083e 0x141e1868c16883f) (w 0x181e41281410e6d 0x99a328c5b710c1 0x195c165426783da 0x1c144618c7a8d57))) (q (q (w 0x228237cc7ab0b5a 0x1be637c87c7849a 0x12243ecc5ad0e95 0x1be40c587ab00aa) (w 0x541f581810262 0x1b447684c100da 0xed437184d08263 0x107c41a46e38dd6)) (q (w 0x1f1c5a385ad0e0a 0x604036813107d6 0xbbc3ec441f802a 0x1eae04c87b08df3) (w 0x1d2c09d8a990309 0x62c37c87ab0b5a 0xfac0c0896b083e 0x23b4098806d002a)))))) (q (q (q (q (q (w 0x1b44b6413180da 0x11dc1f5406d8262 0x2dd2036c01500da 0x33241608a0b061a) (w 0x121c09387f70b22 0x1f9408f86ef0902 0xafc3df41318b7e 0x12fc20d84510262)) (q (w 0x133a098c4c30fc2 0x1be6243841f94be 0x170c47285630fe1 0xd94240842f0fde) (w 0x133c3f9833306be 0x1afc2d483a30742 0x33fc218867f0d46 0x44c37c87f70dc6))) (q (q (w 0x4c43fa85af0f7e 0x1f94375824d076a 0x130c5a384bf0fc2 0x22b43554131832a) (w 0x311437888f90b5f 0x146a355c4c3168e 0x146e42e885705e2 0xbc464082ab19a1)) (q (w 0x2772371c7c910ba 0x1b8e37185af8b5e 0x282c37cc6a119e9 0x49c6648591061a) (w 0x191c2df86ef0902 0x19ec1dc8a4c824f 0x188431287d303ea 0x1f244ee8c6718c2)))) (q (q (q (w 0xed437182c1024e 0x1aac05a811f049a 0x130c5a384bf0836 0x49e0c082bf08a2) (w 0x13421dcc43902d1 0x124c49a8c8f0b82 0x19740fb81f9091e 0x2cf44e4855b1922)) (q (w 0xed442e851b05e2 0xee20fbc817109e 0x10f426784d1070a 0x182434c80af815e) (w 0x205c1da8621115a 0x182c49a80ae870b 0x8da057c817076a 0x197431f831905a2))) (q (q (w 0x173c1c28185015e 0x16bc126885b03ee 0x192c1788cdc815f 0x1c142d586fc83ef) (w 0x49c35580af070b 0x130c5a384bf0262 0x6540b080150302 0x16bc37b40af80da)) (q (w 0x2bc3f38827109a 0x12fc26180150302 0x16e43f640af80da 0x2fbc123831a824f) (w 0xeb43f88a1f0fee 0x11542678a710fde 0x22b44c586570d32 0x2645cf8b210c3a))))) (q (q (q (q (w 0x4c63f087e50e62 0x193418c823505ad 0xe0433141958cba 0x133c26684030192) (w 0x24d40b281671172 0x12240ca86190c46 0x3114303873705de 0x23440987811052)) (q (w 0x12fc26180930132 0xe042bb8ca0811b 0x133c26683fb01a6 0x1224660816705aa) (w 0x3114303873705de 0x12fc261841b1052 0x195c35a873a8127 0x12fc0468c49115a))) (q (q (w 0x1cbc2dc87428193 0xafc45686570d6a 0x12fc0c0808d1892 0x192c30b809281a7) (w 0x22b434c861d1316 0x24e25f808d1892 0x1b6c26683610ab9 0x120c3324165887a)) (q (w 0x59621e8165090a 0x1d2c0b28b031609 0x1ad439a873f0e56 0x34c06480930636) (w 0x22b44c586570d32 0x4c40468c490c3a 0x12fc26180150302 0x236057818b00da)))) (q (q (w 0x1cf44ee82ef1531 0x2343f38827109a 0x540c080af0316 0x23603684bf0986) (w 0x1dba049cb691775 0x24e04980af97c6 0x23d4221408d811a 0x120c064c3230d12)) (q (w 0x200c51884cf0686 0xd841da8a7f0ff2 0x47c37683b50742 0x1fec3ac88010836) (w 0x34e25f87ff0986 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,564555065922452710034360025104),(10,1008909132546449561),(11,2535548817783202240660741470543901),(26,1139543212648267957),(37,37782510941179011878084630),(39,1135030265762496598),(42,3579082731498989117471),(52,2031680),(54,1008923975953424537),(70,1008901984848388161),(72,255041945181199821217651351566),(73,1253406),(75,193528878342224),(84,113261375783055),(85,76473487400253688167121097),(87,2031646),(90,12214992912),(92,8412557569709464420506),(100,2028461339687164357115726162034712),(105,7140235192139409310753906078466062),(106,127242468005662085500534803),(107,8117414157133615882380),(110,846779546229465235),(128,819738700904062999),(131,16617195862012035563948715911994859530),(134,463043374289993495667569582094),(146,56826412896931505796014094),(147,12482723895),(155,16912449623),(159,8855419025868774957083),(167,1825580289944514897476308764278790),(173,119859250954395),(174,125903880405126),(178,551315927461748181688784228849421621092383),(180,4421872330836653025046226767724572),(182,121508115734677),(192,1425454),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(214,1393959929388056814236432653625227009948254255),(215,14905419600110310195234),(216,92918531571846),(217,95117554827398),(218,99515601338502),(225,76471494575357099600519215),(227,2089335797133173826439968242941962),(230,10847144912192706764806),(232,792729753027223687),(235,100067236446375),(236,95668787273862),(237,100066833784966),(238,874042494148906870473922699278),(242,109962371203209),(243,128105319817359),(251,1032515439619671655611617468447),(253,777516413555760094553181634604),(264,837765199746654346),(265,1053937981860438154),(266,1053944578930204810),(269,2271899778577775247328590166507581),(286,56826413428426639160983694),(307,1049436031634735248),(308,594274089419844137426158207116),(312,11289920813158069854226),(317,1099011913835520147),(322,950361788171845811),(323,1089971177462849682),(324,134704335896755),(327,97025189147419779678306364),(329,517249969341432039186687935647780430217282),(330,56520196945315074132008991),(332,9335174031210683580598),(333,116560246309013),(338,9335115476167445512380),(356,16644489368),(357,175926222905361),(361,11585037196439035723823),(368,6936818042713054355603),(381,123617277192009961460531234),(394,226503757889584),(400,282280555275775397087943393298),(412,12027736550504451858438),(419,343045836467967431264588127473955812941871),(420,41875712459469585423679048149715116046),(421,436899746759057468),(424,109412682498185),(428,9187573052075306328274),(436,2535581007247792759327058047754287),(437,12175328519691929477130),(444,40379661555553583554161672848996032526),(445,129206173704365),(449,2515288693821595332952751874785324),(450,16644177936),(453,129207784546474),(462,194071386136623),(484,1026944424327389329),(486,1085492869623087313),(492,1080981022584717456),(493,1080987069898670224),(494,8265100726655300206736),(496,4612172457219889520669),(497,2332724719933924086383570313297926),(499,1026944424662892697),(501,14362820694),(504,1099011914909573335),(510,16644980823),(511,9664389136),(514,132506990280873),(515,981904030141407378),(517,133605831123122),(520,133605831155925),(526,14630469719),(527,436899746759057456),(530,1288077326948753422),(532,134156727763125),(539,1117015867252736089),(542,1585333595798102089),(549,9187577560622870315190),(551,1026940026482163865),(553,1121521666642092236),(554,104576031414278396255133725),(555,1121521666105114777),(556,76171219020335037466517712),(557,1562807901146923050),(559,125359158403281),(560,1121522216330772632),(570,1360178899841269774),(571,712768),(575,1085481872895901865),(581,9298276025712023183453),(584,123314123386407213708361757),(586,3357600181781277155342),(588,450657325764443575682047664142),(590,1139536064883155144),(591,3481963),(596,1026944424931295389),(602,1135030266232520860),(603,4169450602750334599185),(613,1288059732078313497),(625,1917155),(626,1982691),(627,1090000867430719627),(629,13282196222757367775272),(636,8892393620597372199057),(643,1139543211641249949),(644,436899747295928368),(648,9335174031210616398039),(649,136355549880488),(650,131957033337000),(651,623996742093032376757084848328),(654,13356005721448725102666),(655,13355929156955920621615),(659,111225344855148633803726895),(663,1753152),(668,2271899778577775211286597128749090),(669,1058442681200525451),(670,13429788193594314203180),(676,1058458625931436205),(680,1139531665762648237),(681,1135039063399416012),(682,1080994218401956012),(683,1094478076094898330),(684,1135039063399170220),(704,9187573052623585460403),(711,282280554095039643588122443794),(720,9150688575525389566132),(721,626472622208523650349258932401),(722,76171514204266814009647305),(723,1135043461982617780),(734,1288112512663248927),(748,8458074324795364698291946002014234),(751,136355885326525),(757,9335151509361906786461),(758,14351864145614343323654),(759,1860046026913169450),(760,14499438098204019736582),(761,14647012050793696149510),(762,117269494144196338226946082),(763,14942159955973048975366),(764,15089733908562725388294),(765,15089887040847405711394),(766,3023169),(767,11179654694176389513230),(768,3547451),(769,309519165923766794971811274812),(772,3481873),(774,14499591230488700059682),(776,3449113),(777,3547417),(781,3023135),(785,3514655),(786,3547423),(787,7895909072372517560347),(788,2515266397298923014271456770277404),(789,14499591248083033849922),(790,1090003616746807466),(791,3187015),(792,846779546028261515),(793,3186983),(796,1445681871819423758),(798,16644874454),(800,3547439),(801,2028466290842674116885172300431366),(803,16711983320),(804,616559426170573550890861166671),(805,3416379),(807,1878131345130750012),(808,15033172055),(809,3350845),(810,80273610948638),(815,508963937866752048),(816,209463475404888),(818,14942313105852063088706),(819,80273610948710),(820,1089951383434608754),(821,9150611980242568675448),(822,15052993570294320398402),(823,2842959),(824,2069018727022511956627962493747206),(825,8929061901822569136274),(827,3383631),(828,102266595106962),(829,3481935),(830,1134992872366907451),(833,12765628834750780817487),(834,4169401060405050613807),(835,75264524628591471362441389),(837,1589803657770450970),(838,1121529911972389045),(840,3514715),(842,436899747295928380),(843,111225787599529900205940815),(847,34156139337732942140547119),(848,1026919683100868776),(851,8633913992245169733770),(852,3416427),(854,199567870754904),(855,132506990485703),(856,16980476085),(858,175926223003677),(859,76473745654666869729501338),(860,202867479158831),(861,1099011915446427863),(862,1099011914909311159),(864,297140974714950986839901093940),(865,1080959577744613423),(866,1085489020191482032),(867,1053937981860438171),(868,116010759078035),(869,9298001285247925452954),(870,8633918497494601515146),(871,9335151509912937783469),(873,23288324161),(874,109411771653769707727052827),(877,12765561280205473407007),(882,190767348006926),(883,1121529911972421813),(892,626472924476817989062301679784),(896,1080977169931051089),(902,684627416971264024),(910,810742502202212376),(918,5132066197314388150353245138157755),(936,133605831188693),(937,1139544862318100653),(946,1139547611097038878),(953,8707921672962785788108),(955,819735405792378934),(957,837749804301860922),(959,80273610948672),(961,927821796849270862),(962,344406135249283452218082390439957245452302),(963,963869287847886934),(965,981864992377716826),(966,1008886590141939808),(967,1414228693312036890),(969,2951834876848101343246),(972,2914918868503522131982),(974,8670987639222433071242),(976,1135006073687965820),(977,626472924476876542457211945160),(978,9003105606939157643476),(979,9298280541963685331113),(980,133605830336563),(983,1085496716772614289),(985,76473745632148873740386504),(987,963855542610223238),(989,1121529913046130869),(990,8265136760399987286172),(1004,136349911539740),(1045,927840490828922958),(1054,133055537684570),(1057,109411771653779054783848495),(1105,12322934001327489499206),(1106,16644964464),(1107,1139539913106604205),(1108,2031830),(1109,2031798),(1110,3383583),(1111,2629919),(1112,176473696845846),(1113,1117015863091576921),(1114,68915671624575129729958038),(1115,9150666047626010296409),(1116,1288079525166702614),(1117,10201538584),(1118,16644833376),(1119,3547457),(1120,29058670640),(1121,19260776496),(1122,103366643826715),(1123,3383599),(1124,2892063),(1125,1589814102325452822),(1126,1491065),(1127,3383611),(1128,2892091),(1129,32342160285471891861512206),(1130,100617260703894),(1131,15033376864),(1132,1445681871819456526),(1133,15704465514),(1134,136353267761230),(1135,584376615431939793531317059724),(1136,1058448728514674830),(1137,32342344752912628957028366),(1139,175929444278319),(1140,1734183115005848895502),(1141,16644522042),(1143,9335137998564903846064),(1144,12482961466),(1145,16643711040),(1147,1753209),(1148,1288079525166702606),(1149,16644751542),(1150,11142315338119512449038),(1151,27649384496),(1152,9298276039463033012434),(1153,14630723674),(1154,138555110105300),(1155,102266796662930),(1156,72846340947968885637120134),(1157,1062978716488294539),(1158,1085496714558021771),(1159,166578092195854),(1161,1288059732078305294),(1162,12215238823),(1163,139104596893867),(1164,2629947),(1165,11843057419692470886414),(1166,97025631923314147165863953),(1167,76473450479742294387597524),(1168,2914801762269296582678),(1169,1139547611231568050),(1170,1139543212648317130),(1171,2398346971950243561486),(1172,851266649557827642),(1173,23689961532),(1174,4612208489316651499580),(1175,73148756690155549895319725),(1176,1292601820317581404),(1177,138552827887740),(1178,3514721),(1179,2892097),(1180,1135026959375114270),(1181,2398346971951317434382),(1182,1589814654229069838),(1183,3579082725451138383886),(1184,3514703),(1185,24181431311148993462222862),(1186,16644489246),(1187,157786428899408),(1188,3121473),(1189,235859270705244),(1190,3579082729848245289008),(1191,3383643),(1192,2892123),(1193,27808651491857247890653210),(1194,2580767),(1195,3121499),(1196,119861130215514),(1197,1134987379708313724),(1198,1139536065151606984),(1199,3481903),(1200,16980418780),(1201,139104597278901),(1202,3416445),(1203,14315123807345938333762),(1204,16980418748),(1205,136353804664890),(1206,16644751390),(1207,6936818045462169100422),(1208,133606032556210),(1209,16309330098),(1210,103366643826827),(1211,9298239962829606625341),(1212,824241204979908742),(1213,1058448728581857446),(1214,1062978718233223343),(1215,16644980800),(1218,16241057856),(1219,1139547611231699122),(1220,2892111),(1221,3416411),(1222,1139547611231748312),(1223,837755299443515453),(1224,2744607),(1225,2951834874649078087694),(1226,292760366138703886),(1227,18777373889419200718953653516160606242),(1228,8265123215508995563547),(1229,16309330130),(1230,9150670557827808231592),(1231,16242098279),(1232,102265051201563),(1233,3481969),(1234,1135030266030686301),(1235,129206173802669),(1236,1135039063399211180),(1237,3383659),(1238,11585037196439035699226),(1239,309519165923766777377276010522),(1240,16644489389),(1241,9298244509318241714380),(1242,563013731270271036),(1243,981884780365078567),(1244,9298244509318241452204),(1245,12550840474),(1246,27649384508),(1247,292766965087748122),(1248,1094477526070509718),(1249,564566551271195432012400099484),(1250,940931152814725640233459130428),(1251,2398346971951317467150),(1253,1445688469694529562),(1254,1085492868750647503),(1255,927810247950049339),(1256,4543804506496269513908288044007562),(1257,129207784136843),(1258,1008875042450677789),(1259,129207784038539),(1260,1139543212648317098),(1262,10551947481162623344671),(1263,103915594293390),(1264,16616688747293212372292601787174699014),(1265,3579078226246335963158),(1266,1044949474571321408),(1267,1080943079768596527),(1268,14020088508102268911676),(1269,64684431138816591129526358),(1270,73146875099734884410867846),(1271,1026942225639629000),(1272,9150670557827808493768),(1273,851282596235452572),(1274,16644415640),(1275,1026942225236975816),(1276,874060931337305936670510252112),(1277,100067571990680),(1278,9187577558973133029576),(1279,824256600021844102),(1280,1094477526070542490),(1282,954875282531164297),(1283,1292583126337929242),(1284,1121530462063894697),(1285,136905573990569),(1287,3579064711052628901902),(1288,157786428899416),(1289,995398333932773533),(1290,1288077324264357913),(1291,1094498968359362743),(1292,2842911),(1293,1139536614840287388),(1294,157240564899854),(1296,1292566082363932698),(1297,139104597278893),(1298,175930249584669),(1299,851278747542053002),(1300,9297978704020017471542),(1301,3394610777814538117142),(1302,3579064711049407315990),(1303,3579064711049407315982),(1304,3579064710499651502097),(1305,1288061931101593622),(1306,515043509127709532471063355532),(1308,190771777732696),(1309,3579082731499056414746),(1310,130304678666394),(1311,309517351944682982885281710094),(1312,1121529913046376658),(1313,13577312604388730871887),(1314,8966176068551893532811),(1315,1121529913046393045),(1316,842270998598623371),(1317,8966176069101918019757),(1319,228704928890968),(1320,65289927305010855409795206),(1321,1085497266327126161),(1322,8965959893570152480902),(1323,563009333223759931),(1325,9187577559523492823249),(1326,9003105611337204154580),(1329,194072191442973),(1330,563003285641371677),(1331,132506722107561),(1332,1094477525197996179),(1334,4169450606599229603919),(1335,9335151509363786260680),(1336,1585329197751697487),(1337,190771777732688),(1338,12987070839973862924305),(1339,3579082724901046706193),(1340,1139547611231781084),(1341,1288072926217846801),(1342,11584965138294637936671),(1343,2951834874649078087697),(1344,16912924796),(1345,76171477315273469722001586),(1346,133597307232307),(1347,4169432588352093806640),(1348,1032515441575152628765896966170),(1349,134156726722611),(1350,4169319985712931749905),(1351,64684283546847403920375894),(1352,1139544858761240749),(1353,1491031),(1354,132505111232621),(1355,12765561280206010277917),(1356,19260776508),(1357,292766963208503318),(1359,7464753749122787689680940827271182),(1360,9298240006267967611082),(1361,792729753094414482),(1362,76473450479738995181469900),(1363,124807120543915),(1364,157240564899862),(1366,12765709898993713274909),(1367,544757697290793403921059741836),(1368,1932097572630626384),(1369,1139536064882999453),(1370,1878069771875745884),(1371,14020088509751939129436),(1372,132506990485680),(1373,1139544311555875029),(1374,1139544311555645621),(1375,1139544311555612853),(1376,73450914497703847856029742),(1377,27505977274563424921444383),(1378,1032515441575152628214060523546),(1379,3579082725447916797974),(1380,5132051339918259620950751416254652),(1381,1139539910891774106),(1382,1080994218401956011),(1383,12214755382),(1384,1085492868750647441),(1385,1121521666105204940),(1386,9335119983616638746824),(1387,175930249584699),(1388,1441220604597854256),(1389,1139539913106481325),(1390,1139547609687875765),(1391,9335174031210750632114),(1392,8929070911221921120426),(1393,842273747780214938),(1394,1139539913106366621),(1395,1139547610493419733),(1398,797232803033186448),(1400,37782510941179012280967216),(1401,75264524628591469214933137),(1402,1982551),(1403,16241836119),(1404,4464548965583463874585),(1405,123615100291544634567647238),(1406,175930249584693),(1407,4611978784841981575194),(1408,122407096840658888262115334),(1409,175926223003701),(1410,122105197422654854925770786),(1411,819754099772031030),(1412,15033327712),(1413,942110),(1414,1058449279075868826),(1415,1085463729074946190),(1416,1139544860908757171),(1418,8670987648019868237962),(1419,3579064711052628934670),(1420,1121529913046163637),(1421,103366643761299),(1422,1139543210836074669),(1423,544755278406032920444406988938),(1424,1288079523287638030),(1425,175934544551984),(1426,1139547061341249709),(1427,8265082710607321956496),(1428,1135011021960126620),(1429,8966135548799832473746),(1430,788210208669253766),(1431,1085495065357689003),(1432,1441187618846277661),(1433,76473561110659443088392348),(1434,16643981427),(1435,76171182131347188388020378),(1436,73146875099734884410867855),(1437,6973162020229423120398),(1440,9335174031210079281335),(1441,1121528814205796553),(1442,16107880560),(1443,113259361722383),(1444,1491008),(1445,13825917006),(1446,15033876576),(1447,12322888959833724805134),(1448,13577312602188029632529),(1449,16107618416),(1450,4169401058206027431950),(1451,1753118),(1452,1876150),(1453,1753270),(1454,927843788289327131),(1455,1585335794821431325),(1456,2398324453952106733582),(1457,1085496717980573866),(1458,12322934001327489499150),(1459,14362984526),(1461,1490974),(1463,111228775972070390909116463),(1464,113253993013263),(1465,1089970077414260850),(1466,837768498281513018),(1467,1562793056464879630),(1468,8412526042313250930856),(1469,846779546095444138),(1470,98967590600734),(1471,9335169527061300076717),(1472,98967590600768),(1473,8892118868581959295122),(1474,9298276039463032807607),(1475,102816283992218),(1476,117653046353984),(1477,12550840490),(1478,11745444009),(1479,76473487157030168680571050),(1480,6862977020473640075402),(1482,75264229273503114548084790),(1483,1053911039865626654),(1484,9150287705671201398812),(1485,9150566928848098377817),(1486,8892375604000980631728),(1487,8264979100320718872634),(1488,1860030631871332366),(1489,1139543212648366256),(1490,12322906976431257542726),(1491,12322906976431257542670),(1492,968374537145409671),(1493,1139547611231781052),(1494,9335151511563211866284),(1495,96768768680078),(1496,71032730812578761746538634),(1497,1058470170803527855),(1498,1085496716369977517),(1499,1085496717980590253),(1500,130303873360038),(1502,14362550302),(1503,70729023428980979902275750),(1504,128655344132265),(1505,1085466478122246174),(1506,65289410570967669760229521),(1507,139104932823221),(1508,12765628834750780792858),(1509,12550824023),(1510,1139544860908757149),(1511,14020088509750865256508),(1514,1121528814205477009),(1515,97025631923314147166126128),(1516,981896331680506002),(1517,9298212923638247186507),(1518,133606367969458),(1519,96768768655499),(1520,626464157735231702525732356240),(1522,9298276039463032750258),(1523,1585329197751664719),(1524,14362820666),(1525,563013731270271005),(1527,1139543212648169648),(1528,9298086833846011830353),(1529,8744810635517526139046),(1530,37782916841612276182507549),(1531,981899631557959818),(1532,8671001163217602461900),(1533,1058471821681836238),(1534,129207985979598),(1535,16175112368),(1536,8707921672960638042284),(1537,824254950284607626),(1538,8265069165717538734161),(1539,9298240006267967209642),(1540,564555066033151200969620537478),(1541,1116991675178483832),(1542,13355924648408021327914),(1543,981870491076845706),(1544,1058442681200779430),(1545,1049431082355728518),(1546,1067447680156934282),(1548,76473708765689468830515373),(1549,1139541010403442861),(1550,846779546095444141),(1551,124806650757288),(1552,8412557571359201657000),(1553,68915413320611904489603206),(1554,1058449279075877039),(1555,1012654900665982928595003260938),(1556,1085463728873414798),(1557,68915671624569631903293594),(1558,1094478076094898346),(1559,9298240006267967250602),(1560,1139514622124294174),(1561,8154424767462272884882),(1562,851276548451647627),(1563,648580472037040158),(1564,1022419931495760042),(1565,136904432869548),(1566,279805582076014257052965920785),(1567,846779546028318867),(1568,1026919682631098536),(1569,564557786411420262863350186122),(1570,14429143118),(1571,981870484633411611),(1572,10552519480646496935950),(1573,8265123242997524987979),(1574,32342160285471893740576790),(1575,55012618834604627032424582),(1576,16241279031),(1577,963870386016215063),(1578,1008905284121591904),(1579,544755279439118145865691332752),(1580,85768014356507),(1581,6862891406993494630427),(1582,963872585039691799),(1585,1026919682631073894),(1586,98967590600806),(1587,32342123247851515010080785),(1588,12322780866295170981919),(1589,1441214007528095791),(1590,1135039063398908045),(1591,10588994098295986184221),(1592,292759816382890001),(1593,1121509568456892494),(1594,1099011913835569335),(1595,119861129715802),(1596,8744693534779314937998),(1598,15237519564973598654478),(1599,1630397080600928330),(1600,2398346971400487747601),(1601,123315045737123898500644930),(1602,14955417426364607916704153666395979791),(1603,20771215915288153484462596383238602758),(1604,7895909093815544946774),(1605,932341341542989959),(1606,1288072927291629594),(1608,4612231007314788229180),(1609,14362787926),(1610,117570471193471488694116358),(1611,1085497267669303441),(1612,106393515834313753963986961),(1613,8966135553199758000274),(1614,100067437764742),(1615,1121528812326428817),(1618,104576031414278396255363103),(1619,1855545175393927247),(1621,788225053955334286),(1622,117570471175457090184601610),(1623,842269349196734606),(1624,76473450448192904250106013),(1625,9335146996967126040758),(1629,8707921674059747000488),(1630,6715407572583371309199),(1631,227051231723534),(1632,12765583798204147130397),(1633,11584825526706189361181),(1634,75264524628598618456662192),(1635,851282596235403420),(1636,1139547611231649980),(1637,23878683284360877517914143),(1638,76473745672688417816322255),(1639,963870386016665623),(1641,1292559484488859662),(1642,8458366497383650357368226083987487),(1645,136355683942486),(1646,8458542304514273450104985848602655),(1647,794830952076878642830650073119),(1648,1085497266528444561),(1649,1288072927291629590),(1650,1121513967241756758),(1651,10551929466763308425241),(1652,824254950418817166),(1653,100617059377294),(1655,2914878330610391531537),(1656,76473745663672971553325268),(1660,9335110961021469434012),(1661,9335061411529963667552),(1662,8892357563211104788625),(1665,136128068075627420567365118791552516448262),(1666,1139543211641364653),(1667,8412557571358731739286),(1668,139104060137653),(1669,15369650290),(1670,4612231007314788229149),(1672,104576695564622343550132250),(1673,9298140877039728304144),(1675,34155991763780352464134191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080810,get4 s2080810 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080810 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13341d883fb0191 0x12243fc8803099e 0x122466086db06c2 0x1a64069818b0e66) (w 0x1884456898b0cf6 0x1ffc47c814b0c3a 0x1f743ac87fb16e2 0x130c25f808d1002)) (q (w 0x540c0806d0836 0x2bd44204015823e 0xffc379406d933e 0x3261848124811b) (w 0x17442ea837f0435 0xb8c60d8c4081a7 0x47c49786a0823f 0x47e66485e912d2))) (q (q (w 0x2d6a092c20305cd 0x54c4f54131857e 0x6561fe8cda82cf 0x56210dc07702f1) (w 0x197211ac005000e 0x239c4bb43239296 0x4c44544343862e 0x28f4102852a86ff)) (q (w 0xee63ec87388703 0x5ca1fec6a11385 0x100e18282e70442 0x47a092c3050249) (w 0x3c008411f95ba 0xc1c05c40118012 0x1c0af40b98606 0x115c5e24443800a)))) (q (q (q (w 0x3b406b84af1566 0x115e03b830d037e 0x15a210dc30d0435 0x152133c56d04ce) (w 0x130c5a54055890e 0x124e15f837f091f 0x26418d891b1329 0xec432183a48a37)) (q (w 0x14040e581450802 0x61411c85d5099e 0x19dc4b289350fa2 0x196432e88ad118e) (w 0xa5418c894d0cae 0x1f343ba87c9090e 0x72e0c080990a36 0x126214acacf0fad))) (q (q (w 0x146c3e487db0192 0x12fc0e58099097e 0x16e442940c98302 0x126625f81cb8f92) (w 0x20644f0455d86fe 0x1a0c29c45af90da 0xec4336829307f6 0x1a6426684cf075e)) (q (w 0x1874456898b12ca 0x5246564539890e 0x17d429c8187030a 0x21cc3ca881d05f6) (w 0x92c124824f0132 0x2064149460785f2 0xec42b6853310da 0x133426783ad075e))))) (q (q (q (q (w 0x187445689650d32 0x5243c885ae8c17 0x61c0c28103020a 0x16e42da86070c16) (w 0xbe404c8487048e 0x1f3456785388207 0x2e52082c7c30eea 0xeb43e9856f040a)) (q (w 0x25041d283a306ca 0x740fa823b0c7e 0x2c0417382c10036 0x4140c38185026a) (w 0x1f0c3ea82fb160a 0xbe408187cd0eea 0x924127824705d6 0x1a82081c0990496))) (q (q (w 0xb9c174813f060a 0x7d41478a0b0582 0x195c2c688c70476 0xaac09a8317136a) (w 0x191c54c8187030a 0x41612782470132 0x4143ea828f062d 0x114425f84870206)) (q (w 0x318a081c24f048e 0x15bc51e850d0582 0x1e82082c6470ada 0x2e605c874d060a) (w 0xd944418bef1115 0x262c267846d075a 0xa3e45686990c3a 0x14e6445850d023d)))) (q (q (q (w 0x47c1d0854317b5 0xb0416183ad18c6 0x191c29c856f0ad6 0x4d4082411f88a2) (w 0x1204267828f075a 0x11442dc8885023e 0x22b434c86210cf6 0x282c3a98b068a73)) (q (w 0x16bc2c882948b5f 0x1f6c14ac7d50582 0x25a29cc4510a72 0x2214082811f075a) (w 0x8ec31f8941126a 0x11440c085b90556 0x318a04bc2e703ea 0xa1c2d884570586))) (q (q (w 0xb042d785910fae 0x1f6c3ea86e90e5e 0x3dc09a82e5012e 0x14e40c381851642) (w 0x60404c84510c8e 0x2c8409a80b8812f 0xc5c32b88ad030a 0x25c17582c10586)) (q (w 0x1144323855d0206 0x93412782470132 0x541bf84930192 0x1419e40158302) (w 0x5204bc373085e 0x2e64558015857e 0xde4064cb351135 0x40e26188350132)))))) (q (q (q (q (q (w 0x341c18283070691 0x12fc089887d0206 0x2e426188350132 0x5600a818106fe) (w 0x130c05cc5ab1059 0x41646680148207 0x221a08fc4871921 0xde4143c5a90b56)) (q (w 0x60404c82eb0557 0x12fc1bc883c8693 0x341c182834686f3 0xde42d488590f0a) (w 0x44c04c85bf0986 0x540c08103020a 0xde61bf84bf10a2 0x8ea22bc3051a0d))) (q (q (w 0xaaa0ccc19b0332 0x115a0cdc1810132 0x44c26183471102 0xc1c50d8d068557) (w 0x47c0cd82ab0612 0xd2408985bf097e 0x540c08103020a 0x126200ac37906fe)) (q (w 0x41625f885b057e 0x222a08fc2ef0dbd 0x66e2dc87ed05e2 0x66e0cd8a290f7d) (w 0x3324240828f1109 0x52c4ee88870b9e 0x16d4123824f0fda 0xbac0c0851b0b72)))) (q (q (q (w 0x70c14a428f8336 0x123c228819b051e 0x6041bf8015020a 0x1fb20cdc8ab05d6) (w 0x70e0c085b91586 0x66c0e18ac30f7d 0xdfc00a8105091e 0xc345d5419b8302)) (q (w 0xadc33541c38a8e 0x227c658887d0576 0xbac17782f10e96 0x93c44b831710fa) (w 0x22b44618657048e 0xafc3fa883513ba 0x130c0c081050336 0x240a082c01506fe))) (q (q (w 0x16ac3f6419b897e 0x262c0b28b04851f 0x277445686990c3a 0xc7418f879882cb) (w 0xa540cc8164852b 0x230c4af85ab10da 0x40c04c89dd0c42 0x66c147814b05da)) (q (w 0x6041bf8015020a 0xa3c561810282cb 0x4140c0819b02ca 0x2d3400ac37f002a) (w 0x40c15f88bc8207 0x312c4314015802a 0x1d7426087608207 0x17cc30a814c820b))))) (q (q (q (q (w 0x292c68340d181a2 0x11b41f1846a829b 0x5600a809282cb 0x222a049c54114a5) (w 0x14d44184199890e 0x15c60a419b905e 0xa3e2b680c50186 0xaae186830b16e9)) (q (w 0x215218ec27f00d9 0x5d218fc893090e 0x30020bac3110456 0x241a1a3c52b043e) (w 0xd262c1858501ce 0xde62c182850b09 0x5321bfcbab00d9 0x14aa1f1cb7f060e))) (q (q (w 0x24a43994457845a 0x15b413186ec8927 0x2d2229cc3ad076a 0x12fc3ff455d802a) (w 0x16ac40745af8ffa 0x181e2d8880c8be7 0xafc2ae460b900e 0x185623985e88abb)) (q (w 0x54403855d0be5 0x15760fc8a7c802b 0x14e22f9c4890e65 0x185e1d9880b0a9a) (w 0x1b6a30cc48908a9 0x174222dc1f908b6 0x874620464d92ae 0x2b3a335c1ed0cc7)))) (q (q (q (w 0x31443eb45b58b6a 0x30642d146838b6a 0xd9409e8a8c8b47 0x1a840078c9a8d13) (w 0x1d8404c8c488d57 0x2c82371c7e5104a 0x1daa377c489128e 0x189411c8185186e)) (q (w 0x1a8464d46f38c82 0x1f8447e882e8e6b 0x1fdc47c87708e9b 0xff425f87868eeb) (w 0x1f8404c87568f03 0x1e562d888828f0b 0x1bc23d5c4bf10a5 0x15b23d8c83104a2))) (q (q (w 0x2fec620464f8c9e 0xba23e1cc1f162a 0x1f8a3e3cc070afa 0x25d40ac46278c4e) (w 0x16e438f47cd85ca 0xc2c5c0470f8e1e 0x164453c85e7045a 0x1f8e261852e8fb3)) (q (w 0x1cd60078c1f0e69 0x3c00680090f15 0x16b407f8724903b 0x189e3138c8c907b) (w 0x212638a84411069 0x1b7240ec8511039 0x21241da87050882 0x202236ec4cd099e))))))) (q (q (q (q (q (q (w 0x23e41b287dd1596 0x1ff409a84bf0ffe 0x19dc67381850742 0x1c1635186990c4a) (w 0x182a44dc5b1100d 0x1c1426784810fb2 0x1c4c5c082cd0c2e 0x182e2638233002a)) (q (w 0x203407b89c10fb9 0x18942d4818711f2 0xecc4f247d98d46 0x12fc3fe48a1875a) (w 0x18943ff8ce7119b 0x228426886a30fb2 0x78c0f8880f0882 0x5438982bd03d2))) (q (q (w 0x1f723ecc4c70466 0x77431288e591f2 0x110426687ff0d46 0x179c40784810942) (w 0x182c14f82a30572 0x2dc438987fb0fb2 0x8cc00a87e30eb2 0x23943ff41dd898e)) (q (w 0x1ff409a84bf15c6 0x25fa305cce7030a 0x12042f3859d0b32 0x10d446648e5899a) (w 0x1c14466c4d10ffe 0x5438986170dde 0x16ba30bc4c70466 0x26b2382cce71642)))) (q (q (q (w 0xd43ee88090276 0x120417583031016 0x134426688e50766 0x22b434c861d0c96) (w 0x2dc40ee87330e0a 0x131c11980150e26 0xd63f187590ff6 0x239622082b9101d)) (q (w 0x8cc00a8713006a 0x7cc1474035898e 0x202c37682651142 0xa3e1d683b3076a) (w 0x2e0414786ef1199 0x1c144568699006a 0x77439981930c2e 0x1d643fd871316e2))) (q (q (w 0x131c11980150fc6 0x4637d8010806b 0x7763938441113d 0x1c92147cc451045) (w 0x106c2d6896d19ce 0x10dc25f8b9a8c2f 0x189c3af4705898e 0xa3e14786e3097e)) (q (w 0x269425f8c891095 0x130c41c4627898e 0x1a8c312828f0982 0x185a147c627099a) (w 0x285230bc6a30c4a 0x28ca371c71516ba 0x1c643f2873b01fe 0x185c08286e30982))))) (q (q (q (q (w 0x1c1414786a30c4a 0x4162638233002a 0xa3e44987af1131 0x1344266848717e1) (w 0x1b7424381dc8c2f 0x1c9c21a884a8dc7 0x185e37186169143 0x1b8e42483b3116d)) (q (w 0x212626384cd099e 0x212a20ec41d1071 0x10d438f48b7826e 0x23b663b885a919b) (w 0x23d625f8477009d 0x13342d684870b5d 0x2dc430588ad0d32 0x11043ac88110ff6))) (q (q (w 0x8cc00a80350e26 0x15402745af898e 0x16bc26084c30ffe 0x1f7440882b9101e) (w 0x13e26380350eb2 0x203434d8cd50209 0x203c22085a9099a 0x125c00b826d0572)) (q (w 0x2044027873305ea 0x200c3fc877d0e26 0x5401a87590fba 0x23d2027c4c70466) (w 0x130c3fe4055898e 0x18944ee8a150ff6 0x52c24384cd0d46 0x1c4c40880550ffe)))) (q (q (q (w 0x8cc00a87590fba 0x1ebc3764055898e 0x20241d683b51016 0x1a645e484cf14e2) (w 0x277430e88ad1316 0x1ffc3fd814b090e 0x10d43fe84bf0986 0x20443ee871300aa)) (q (w 0x131c11980150eb2 0x1540278b8080ab 0x554571404f806a 0x121c24b87ff0e66) (w 0x10d45088ce680ab 0x12fc26087fd0ff6 0x8cc00a87590e26 0x2aa45714105898e))) (q (q (w 0x278c35187330c4a 0x16be21a80ff099a 0x182e3058b210e65 0x22b434c88e50999) (w 0x130c3fd8b710c16 0x4143ff85af0ffa 0x1d64389881100aa 0x131c1198015006a)) (q (w 0x1ff45e582e480ab 0x1ccc25f830502aa 0x204424384970ffe 0xb9409a8a148b5f) (w 0x1ccc13f8625060a 0x13344f189850d46 0x182e3ff843501fe 0x8ec2d881df0399)))))) (q (q (q (q (q (w 0x9fc0fa880d046e 0xc1417282e70c6a 0x1ccc09a81490be2 0x2c840c280cd01f6) (w 0x1a8c3208625030e 0x1fe43be82a9099a 0x5438985af0ffe 0x17c601a8233098e)) (q (w 0x614472ca191791 0x28f4404813511eb 0x202c37685390f5e 0x133c53883ad076a) (w 0x19b41d783a08a73 0x3ec0a485f90c86 0x19dc0c38185019a 0x14e435186990c4a))) (q (q (w 0x2dc42f8843b087e 0x182c3fe84c30ff6 0x2e042d781050ffe 0x54389875900aa) (w 0x1fe43be84c70466 0xd602780351006 0x5cc0bc841501e5 0x1fec5b887d8809f)) (q (w 0x1d6423b87fd0986 0x1a844c34035806a 0x21745cd8c9880ab 0x41636e86171a26) (w 0x21720b9c77510b9 0x12c229cc7f70296 0x45c0d245af871e 0xed438145f1822a)))) (q (q (q (w 0x5c3a5460b9066 0x20843cd887b113e 0x7e444940178fea 0xa1c06446178fee) (w 0xa1e2d888848193 0x1dd641685b11065 0x1df634c83b51741 0x308a3cac795111d)) (q (w 0x20923ecc00d0012 0x60c04c87850296 0x2a445d64907830e 0x246e5cf87e49223) (w 0x1cc4494c13d0fc9 0x28cc45c873a925f 0x243e48782369297 0x215a4a6c5ab10dd))) (q (q (w 0x16dc39c496d93d2 0x10d439c49758e86 0x16ac42d47098e12 0x210c39b497790a6) (w 0x11a3a2c73b0e8a 0x30605d80c106ae 0x30520f9c1f31825 0x8bc6364357845e)) (q (w 0x1b0e11986c29087 0x492080c2a90201 0xc24155412582a6 0x37606f80dc8557) (w 0x16924bfcbff1339 0x6f460c45a58652 0x260e10f8c429303 0xe0a4c2c3271989))))) (q (q (q (q (w 0x6fc35b438389da 0x5a640b81688d6f 0x1a1a484cbff1211 0x6fc5794687837e) (w 0xf8e0df83e2933b 0x16924cfc1b7189d 0x98c4ce435386a6 0xf7619383dc8b4b)) (q (w 0xd724cec2231881 0x14d443149ad8666 0x272624d87a49387 0x301a4d7c141135d) (w 0x27244b049db845a 0x25ea4e4c4f7065e 0x9f40d1497b839e 0x27962d5888a93c3))) (q (q (w 0x21a24f5cb990e79 0x8041204017802e 0xb545458a969407 0x23e2506c8cf129e) (w 0xbd46614a118102 0x1d8424689ae943f 0x1dac3ab87690e52 0x16f631285bc891b)) (q (w 0x1cc437580871641 0x40e649af8fca 0x674306858f0c6a 0x13a4276851e8003) (w 0x86414681df0002 0x23f42ae82d70476 0x192c354895f03f2 0x60a5861d0c42)))) (q (q (q (w 0x8fa0cec26d0ab9 0x10cc62a41df977e 0x2f2210cc7871816 0x5042448a7112a2) (w 0x10ce0a58a8c851b 0x2772274c9af0ead 0x3102000c0990002 0x73c5ef44ed83fa)) (q (w 0x14ee04d853a8a3f 0x64a2aec1a1180d 0x1be06180bf00de 0x163e2438661179d) (w 0xba417281f51675 0x18d613f8c9a8c1b 0x1342330c113151d 0x1ae42b1439d873a))) (q (q (w 0x161a2e1c24f0b86 0x17cc3ff46b987da 0x26be0c980c08be7 0x30a2337c66f1749) (w 0xbc46484a298136 0x147a526c487146f 0x73c11f451f84be 0x1b244f64a5384be)) (q (w 0xa7614e8b108d93 0x16ac4038a371115 0x28141ae49ed91d6 0x65c62b4a058a1e) (w 0x27b40cc8852946f 0x3942c54a598b56 0xea41b94a5f81c6 0x1da45e4875c8753)))))))) (q (q (q (q (q (q (q (w 0x29ae3a884b094c3 0x1404296835f0f31 0x26411b823903ea 0x2a3e32e831694fb) (w 0x13b2548c29b0265 0x13b6121824503d2 0x162a2cbc5970d71 0x2a7614086b987e6)) (q (w 0x191a08fc11f0dd5 0x47c18b4aa98892 0x26cc2798516823f 0x13cc27a85688a2f) (w 0x2aae1a7833c9367 0x18e6473824f0c71 0x17ba2afc24f0abd 0x40466745ef83ea))) (q (q (w 0x2ad629a8ab48203 0x15760d281b30ab9 0x15bc1ae81eb0089 0x7ae113807e808b) (w 0x2b0e50589fb0b09 0x2b3e20484130b11 0x2ba609982a101e9 0x2172337c66f1791)) (q (w 0x2bae44988371792 0x2152577c1270f7d 0x7e44a1496d92da 0x11ac4b6494386ca) (w 0x2bce4b2898b15d6 0x20ba588c099106d 0x7e4456885513ba 0x2bfe18c8aff0cae)))) (q (q (q (w 0x1fec408853517e9 0x202c39987ff1012 0x2cd657986589627 0x20d259dc14b08d5) (w 0x286459d40b98172 0x142c4754b3d9172 0x12a425283cd08b2 0xf742d744a58fd6)) (q (w 0x209463386f087bb 0x220a254c75d105e 0x19ba2d7c7d30b72 0x255c4f4466f8296) (w 0x312c3b182f10db6 0x2004432884d10c6 0xd9462c8952967f 0x27a429a86d496bb))) (q (q (w 0x2f241b28ad71016 0x26ac4a786a3117e 0x133434d89650d32 0x1ffc178896c8dab) (w 0xecc55886d692db 0x20224b6c85712da 0x1a8c45f86d515ae 0x1daa4b6c96d099a)) (q (w 0x2242558c857194a 0xbc467748db91b6 0x21543ff86f503f2 0x2d760fc8b5c96d3) (w 0x254c677814b0dc1 0x2db60fc836505e2 0x1d6447c8a190db5 0x2bfa50cc36516da))))) (q (q (q (q (w 0x1bfc0a582f1049a 0x2d1c50c87691012 0x3f445846ff96d2 0x13c45fc48b1862e) (w 0x2bfe2dc87c89433 0x6b2544c78f1511 0xc9c2584b69949a 0x7e46774b6d864a)) (q (w 0x2a142344b718dea 0xd940fc82d30a46 0x148e4d5894f119e 0x148c431881b16d1) (w 0x19644b285d509de 0xbc42b98ad90cae 0x22c3be84ce89df 0x934254408b876a))) (q (q (w 0x12a637f87fb0de2 0x253c0fb81030db5 0x2b6432b865916d6 0x91c0e58b490207) (w 0x1d4425883950ada 0x148e1ee848109c6 0x2df462a81f70cb1 0x7b412d82b915b2)) (q (w 0xe542b689f1048e 0x2db427187510962 0x6041ee89b308b2 0x12a629184810952) (w 0x1bb40a588e514f5 0x12a43fd87591012 0x25944e244a98902 0x133c351869b117e)))) (q (q (q (w 0x1ffc37a82f1076a 0x12a4291cc45109a 0x12a625d848107ba 0xe542b682470205) (w 0x138c3a884b1071e 0x29343b741038902 0x13bc41546ff8ec6 0x98413182b90302)) (q (w 0x15b44f8824704ca 0x12c4196838f072a 0x120408184e30ea2 0x12a425d8b6d0ab6) (w 0x13be0fc8cca8207 0x15b412382610302 0x1d44258838f072a 0x1d8442a882509c6))) (q (q (w 0x12a425d82f10206 0x17442e082928207 0xec4130856d0a66 0x13340c083ad075e) (w 0x1a6436889dd099e 0x2f24349894f0c4a 0x20043ac88090296 0x200c3ff87fb0ff2)) (q (w 0x12ec2b984810206 0xa040d041038952 0x193c34d44a9813e 0xed457884cf048e) (w 0xbc43b1875d0dc2 0x18043c785868b83 0x12c436c84090826 0x120429983950bae)))))) (q (q (q (q (q (w 0x19644678a888c9f 0x91c56c877d8cae 0x17040a5864f0ada 0x1706178848107ba) (w 0x161c5058bb50d41 0x12c41b984090826 0xae413080930a76 0x14342a18b7c8f1f)) (q (w 0x2b5a401c56f0ada 0x2396351881b917e 0x200c1d689c5899e 0x1bfc5b582b91786) (w 0x1bfe2e084810ec6 0x60432b88ad13b9 0x200e123826115b2 0x29362b581f112fd))) (q (q (w 0x6b2542c0b91006 0x60441388291026 0x156c12382611006 0xb5448c8ad6835b) (w 0x1024209858704da 0x6b42b6838f0962 0x52c3278a850b7e 0x40c2b985c10dfe)) (q (w 0x29ea0d6c2f10976 0x6022e0c3b5128e 0x203c3e0878f006a 0x170437685ab0b72) (w 0x20043fd88050902 0x52c25d8103100e 0x148a0d6c1ad0eb2 0x6b425d848107ba)))) (q (q (q (w 0x994131881c87bb 0x193e1c786c48a47 0x30ec56b83230f5d 0x148c32784b10ea2) (w 0xf742dc87c90572 0x214c1788c9110b6 0x12040d6884d0ffe 0x602081c4bb0206)) (q (w 0xe544f841ad8132 0x193a1eec38f0647 0x2942291c38906f6 0x29aa362c00701be) (w 0x604130864f09c6 0x2bac349862513ba 0x21740a585c10e0e 0x120443588370ee2))) (q (q (w 0x200e15e87a08dff 0x1a6426783ad051e 0x1e3c0c089dd115a 0x16e444f87db0572) (w 0x1bfc28c888b0b56 0x156c24085c10e0e 0x20dc44084bb10d6 0x40c42e87710296)) (q (w 0xb543d485d48207 0x16ac52c88608dff 0x1a6c538478f859e 0x225c407876f03ee) (w 0x12ec3c78869106a 0x1e3e4bb81030902 0x133c190c3b10641 0x19744a7893508d2))))) (q (q (q (q (w 0x1b542008ad70cae 0x175c2ea853706ca 0xfec1d783208a6f 0x253c49a8469099e) (w 0x1b5429b86d10dae 0x33c16a432186ca 0x187445c83210c02 0x2ac40a581f70d26)) (q (w 0x33e2b988730ed6 0xc860a5877d062d 0x19e21fdc8090ed2 0x19345e4453781be) (w 0xbc419045d78a6a 0x12043fd875d0643 0xfec32480ce8c9b 0x1d8a067c41b167e))) (q (q (w 0xb5c0a5876b14e2 0x180449a852d03ea 0x1b6436b83950712 0x163420985d50962) (w 0x1e3c25d864d019e 0x27f2067c4810206 0x1e3c06783fb8c8e 0x33e08184bb16da)) (q (w 0x175436b893514e1 0x20041fd84810b1a 0x2db43c780cf1016 0x33e08184bb0c9a) (w 0x12c419a83770d81 0x1d4433785d70802 0x1204271880912da 0xecc40387f90ae6)))) (q (q (q (w 0x1d640a588011016 0xdde4a78ca6866b 0x100624083df1676 0x83419e85f1085d) (w 0x14a40c0857d1752 0xe2420080350a5a 0x2db420984b1072a 0xfec40081031016)) (q (w 0x201c2dc87c1066a 0x33c17882f30eb2 0x40c25d8b6d0c9a 0x3372067c78f0b7e) (w 0xcd630e82f38c96 0x1384300819d0b09 0xd945e4845b0d26 0x2e5c3b5419d8296))) (q (q (w 0x1c044fc8a748803 0x209c418819b0de2 0xfec2c6892c88b7 0x12ec5b6884d0766) (w 0x1e3c24087ff05e2 0x40c0678857104a 0x138653986da819f 0x192644585ab113d)) (q (w 0x2942326c2571879 0x15f40c083df1752 0x2a844ee8b3b07f6 0x18944a7889f0fb6) (w 0x16ac2dc80f71126 0xd7c1b286a30d32 0x52c27084cf158e 0x2db443587710766))))))) (q (q (q (q (q (q (w 0x2174240888b0976 0x33c41b81031132 0x40e4a6887c819f 0x293a337c96d167d) (w 0x21a43b781f783ee 0x270c4324679901e 0x7de0fb875c8d83 0x19e446b82cf13d9)) (q (w 0x20940fb87fa8cf3 0x239426641f7904e 0x215a36ac4810862 0x25da3bec8250766) (w 0x134c21884810cf2 0xd642b44679819e 0x19be33781f686b3 0x19ba28ec3650a39))) (q (q (w 0x103c258839506b2 0x10c4213899b08be 0x33c26986790902 0x2004190876286b3) (w 0x80461d4321909a 0x27743e0866f8302 0x1d6440386250b72 0x133436a86a30ffe)) (q (w 0x10c424081f70642 0xd6429685290cf2 0x2db4213899b13de 0x103c26984b1072a) (w 0x27743b141f7819e 0x11243244321909a 0x1b6a1acc1f7019e 0x7dc32446799472)))) (q (q (q (w 0x2bac0a587708dab 0x133434c894f10ba 0x32ea3c7c4810862 0x2040c08ceb0402) (w 0x1a343b8817313ba 0x16e43ed84270a5a 0x1a8c312878f1116 0xb3c24086d5099a)) (q (w 0x21ac42e88370862 0x7dc4408b6d13de 0x103c1ac84b1072a 0x16ac3a540cf819e) (w 0x2a3c0fbc98f05de 0x2f243488359859e 0x1b5617789528d23 0x26f21cec5c30739))) (q (q (w 0x1a4405c45c385de 0x120462c806911b6 0x1a8c2de842e8d23 0x52c51d84cd07be) (w 0x340048b2c8b7b 0x33ac45289b3164a 0x277447c81810102 0x1a4c1d683b30c4a)) (q (w 0x52c1b28bc909c2 0x2bc46d8abf153a 0x2e445e84e31156 0x1e3e25d80cf0902) (w 0x43e076810f0265 0x25da3d4c4bb1179 0xb3c0fb47f98f1e 0x21a629f8ab883ef))))) (q (q (q (q (w 0x1daa3dec3250f79 0x1a2a439c75d0766 0x165c26782eb04da 0x27c425983ad054a) (w 0x1ef4240853f07ba 0x24d41ac4597898e 0x16ac442835994e2 0x1a2c1ac88968d17)) (q (w 0x2e40578c470b2e 0x33c2408a1b00d2 0x8340c04359898e 0xd7c4af852d14fa) (w 0x22e451588b30c42 0x22ac07b81130be2 0x1b4c59d45978296 0x165c21783df1592))) (q (q (w 0x1abc3b982470b7a 0x131e263853f10d2 0x17941008599183d 0x307a2cbc7730a5a) (w 0x176c2c1858704ea 0x33ac2cbc5970a8e 0xbac0c0808107be 0x2a3c4ee88f91676)) (q (w 0x24d41af8625129e 0x29c427086a30d32 0x2bc26388a50766 0x120405c88ab00d2) (w 0x12bc50c84ad0662 0x33c3fc87a906b2 0x301432f44c792ee 0x248a2dec80110ca)))) (q (q (q (w 0x193a345c42d0a6e 0x2ccc14b86a1044a 0xfec55d85850966 0x282c32387bd09c6) (w 0x1d8a357c4bb0b22 0x218c4268827033a 0x22340ce876a8da7 0x17f45b7419d9062)) (q (w 0x67442b45fd91ce 0x60436980350bfa 0x1794488823f0a66 0xa5c350830d122e) (w 0x138c2c28349055a 0x12043578ab30a16 0x140c5058647059e 0x33c26385910b9a))) (q (q (w 0x27dc04b419d8976 0x1ac465d89a70712 0x1ef41fd853f1756 0x12ec2c88a0b0c8e) (w 0x2045018c54812f 0x23e415c82470302 0x18943e5831b11ce 0x2cec34985b9117e)) (q (w 0x200443088650ec6 0xddc5a54349909a 0xdde5a98b6b1676 0x290c17585331591) (w 0x1a7445f89a3062e 0x1ffc42b8a710d46 0x282c1a48377104a 0xf7c2c885cd0a06)))))) (q (q (q (q (q (w 0x10bc0e186f90572 0x12bc559850b069e 0x12ec345819d012e 0x164432385cd1416) (w 0x33c1678481098e 0xd2607e88e8833b 0xb521bbc5db0b0d 0xd6445e44c798b2)) (q (w 0x25dc0ce84d30d22 0x33ac175859686b3 0xd7c0408a8f0302 0x22ac33c88f913ba) (w 0x1e3c03480b9015e 0x133435189350c4a 0x134c2188481117a 0x109c0678359095e))) (q (q (w 0x11aa1acc977033a 0x180462c84c71516 0x165e34c894f0d46 0x33c0ce851106b1) (w 0x17f60a08a0c8a23 0x20040a08a0d1379 0xbac2c884490e7a 0x1a442cb84cc8d23)) (q (w 0x165e17585910862 0xbac21886950ffd 0x103c5998597109a 0x112424080cf0b22) (w 0x2aca2cbc19d06b2 0x14442cb84af1432 0x33c0ce8359089a 0x13a20cec8eb019f)))) (q (q (q (w 0x1fdc398875718de 0x4fc51f43598fca 0x174209fc88d0ed6 0x12ec25a444d8336) (w 0x1f9c1b2808a896b 0x1f843f781810dd6 0x9e40fe86a08117 0x5c450982e709d3)) (q (w 0x214068417182d6 0xe842348bc9009a 0x133c34c8677129e 0x1b84042c365076a) (w 0x3463b4875b0e9e 0x13a617384e905c9 0x1446131826516e9 0x6822cbc1171381))) (q (q (w 0x30b42ab806502a2 0xe3c5b683228d23 0x1d4425d84b1065a 0x29dc042432389c6) (w 0x1f9c32782610dd6 0x1f7c1b284a50962 0x12043bc87e10fde 0x1d4425a8161019e)) (q (w 0x29c596408589c6 0x984004800f001a 0xcb4327825f04b6 0x21458c84bb0962) (w 0x21619184e30ea2 0x1efc3dd85110c9d 0x12ec258808b024e 0x138c3a880cf0902))))) (q (q (q (q (w 0x100a045c0850646 0x33f435080f3032e 0x23d409a860d0506 0x2d2c2d78b6b0132) (w 0x11642868b49048e 0x2c6424080150ada 0x12c41ca838f065a 0x12d4191808b0976)) (q (w 0x2140c084e30ea2 0x1af42e38458810b 0x12c4196838f010a 0x1d44191808b0976) (w 0x8742b8408589c6 0x207418285c705c6 0x1f2413f86bd057a 0x12c41c783950b72))) (q (q (w 0x214c4bb8b190976 0x138c3a880850fca 0x692042c4b5019e 0x10b44e0408b82a2) (w 0x22e0a9808a824f 0x1d8a191c4010d3d 0x2d1c312818501a2 0x5ac23580bd0d26)) (q (w 0x3460b08481026a 0x320b0c6c110d5 0x10c425b416b824a 0x20c4378845b0f62) (w 0x66e41388370336 0x138c4758b851155 0x13fc28e4401819e 0x1a6433b89ab1146)))) (q (q (q (w 0x1fbc1b2848114e2 0x1f9c3fb87f10fc2 0x68222cc7ed0976 0x17bc173445b8412) (w 0x175c2e881350da2 0x1a82252c53506ca 0x14842c581f5171a 0x1b4430189ab07be)) (q (w 0x12942e882eb060a 0x2c641b28b530a6a 0xfec2c685af09c6 0x163c4da8800896f) (w 0x2d4c2c684a505d6 0x10c421385af0b06 0xcb45b68a81096e 0x138c3a884b11696))) (q (q (w 0x100406784590976 0x12de24084b5010a 0x200227fcab50d35 0x22fc49a8a7118d6) (w 0x174417586d90dae 0x2b0a252c535094a 0x12942c68583084e 0x5454085af16a6)) (q (w 0x12045a584b70302 0x12ec067840108b2 0xba2252c08509c6 0x2ea4348816f08b6) (w 0x3440cd416f84fe 0x8401386cd017a 0x10b452a89c1000a 0xf7c0b781811426))))))))) (q (q (q (q (q (q (q (q (w 0x129413f8a9d142e 0x21420084590902 0xe5c1c780cf096a 0x138c3a884bb0962) (w 0x2bfc54e816e81a3 0x3443f28853096a 0x21320b7c4e3019e 0x12043ff84bb0d3e)) (q (w 0x1eb442e8535104a 0x34442a885702de 0xe244be4085810a 0x31d445540d1872a) (w 0x34425884090826 0x5be0ce80850976 0x1f143ea8a710f95 0x10065a382368337))) (q (q (w 0x1166196832f0961 0x116e204841318e9 0x243c35188490ec5 0x4d43618b470de6) (w 0x714013855704d2 0x83c52a89c11306 0x1524296842d03ea 0x54509818107ba)) (q (w 0x11645b684b50902 0xe241cb8395071e 0x116c4828c750962 0x12ec455827f010a) (w 0x2bba0b7c19d02de 0x31c405a4397819e 0x12965388b4c87bb 0x100a25bc135121d)))) (q (q (q (w 0xa0c0b88c1f1706 0x1d4437385871416 0x2b4c20484150826 0x116410580d10962) (w 0x1b9c50582c482e3 0x231220ac4090826 0x307c487830104f2 0x15a45b5850d0132)) (q (w 0x152412381f5071e 0xe2432785290a5a 0x2d2c20a84b1072a 0x14b45ea8c40871f) (w 0x15241ca86e704ce 0x27bc569845f084e 0x5c400a8181071e 0x2bbc22c8b6d096a))) (q (q (w 0x33c042816f0976 0x2b4c20983fa82e3 0x99e22c8b6d0962 0x2d245a986851699) (w 0x99c06881811696 0x33c2408aef02e2 0x5c625d808502de 0x1e142b683ad127d)) (q (w 0x2e441b9818106f6 0xccc19e8029000a 0x161c15682af085e 0x148c25884090826) (w 0xae415e8b750a86 0x1f9c3f08b6d0902 0x143460f438f819e 0x148c2b4868d0a52))))) (q (q (q (q (w 0x2b4c22f8427072a 0x2db40b7838f13de 0x12ec0b88459010a 0x93c3c28236871f) (w 0x29c435186410cde 0xe24294852d03ea 0xe3c3f88267072a 0x12043f087dd0fce)) (q (w 0x5c4042816f019e 0x152461d42678976 0x12c41ca83890a52 0x12ec0b7826708b6) (w 0x238a042c171010a 0x5be3f087570f0a 0x5c639988d31011 0x12cc1c483950a51))) (q (q (w 0x149435842679576 0x103c20a438f957a 0x15660f80548827 0xc1c3c086bb1415) (w 0x106c2098b330606 0x104e25d8a1b0b22 0x7f45d5822916f5 0x5450583fd060e)) (q (w 0x286c20984510582 0x22ac2c883970976 0x109c4914413810a 0x14b43c082db1416) (w 0x178418183070712 0x164420d8b330966 0xc1c3a944158976 0x1b9c50583fb07fa)))) (q (q (q (w 0x1ef420a8409081e 0x104c14c84f10976 0x2144558591072e 0x2b0c5bd80148827) (w 0x142c4888acd09c6 0xc244b48ad30b9a 0x2e2c60f44158b22 0x105414c85470a4a)) (q (w 0x164425784ab1412 0x1cb418489691566 0x104c25784ad0956 0xe5e04283971156) (w 0x104e1b28b7708d1 0x1962ab80651859 0x1af42ef855702b2 0xe5c0ce84e3153a))) (q (q (w 0x116600a89f4882b 0x30b40328ba90426 0x105425583090d22 0xe5c042819d04fe) (w 0x12b61838a4a882b 0x17c44e081d314a9 0x14b4684820f0f02 0x12cc1ca838901a2)) (q (w 0x116c20d8a1b04ce 0x12ec0428397095a 0x74c1c782cc81a3 0x30b408b89c1029a) (w 0x12bc1848a190d22 0x21420a819d01a2 0x26742b640d1872e 0x1fc41308c290572)))))) (q (q (q (q (q (w 0x33a42678a71075a 0x6044a780810d32 0x1fac0b7845511c6 0xd943ab8a770dd6) (w 0x204209414d8fc2 0x10bc05f83b307be 0x2eac11782290fe2 0x142c1a7835b06aa)) (q (w 0x1734155868b0df2 0x2acc5698a090572 0x1bac0a68731095e 0x12ec3f3875714ee) (w 0xe5c24087ef06ca 0x1fac04280d10b22 0x53606787e10fca 0x2acc50482b916e9))) (q (q (w 0x5be3f585910386 0x242c22f85f1012d 0x3441cb826117de 0x21429f84bb04ce) (w 0xeb43d78c3a812f 0x25c0c087850dde 0x99c39887e50fd6 0x3440b784bb0fce)) (q (w 0x33c3ab8085072e 0x269c346830e812f 0x103c4f784271666 0x1704375809707f6) (w 0x1f9c3de8757027a 0x5340b787310976 0x12043f587e50fc2 0x3442c88397019e)))) (q (q (q (w 0x12b461d4097810a 0x34404b8b4109c6 0x1dba042c085072e 0x2e2c45a4017802e) (w 0x18c2067cb8d012f 0x18940c140d1986a 0x5be2768180829b 0x1e8a0cec2410301)) (q (w 0x4043aa426792c2 0x13c41e6410198a6 0x1e942ca86aa869f 0x16540f48734871f) (w 0x2d0c28582290b9a 0x3c21cac647130a 0x3c620c858901b2 0x161a1cbc5931415))) (q (q (w 0x103e2c9840913f6 0x104e014801f06b9 0xd3c4ae84530729 0x129c24d87a509e2) (w 0x25721cac5910946 0x112432385cd0a16 0x1d5a1cac591072a 0x1d743b0876916ba)) (q (w 0x1fbc4698730882b 0x90220cc7e50fc2 0x316a0f3c23f03ce 0x61a224c1831172) (w 0xaa434144558112 0x117e127880c88b7 0x122424dc4bf10b1 0x12be2438858895b))))) (q (q (q (q (w 0x12c621d843f0cd9 0x2b5a25ac2a30589 0x144647c84ed915e 0x64a28ec4bb00d9) (w 0x20ca291c0bf00ee 0x2641d145358986 0x4d40fa8c2a8a93 0x61411b87490fe6)) (q (w 0x22b44638b2111f2 0x162622d87d710f2 0x163e1d78485099d 0x216404c858911fd) (w 0xaf426184bf1066 0x116c3eb880d0192 0x162657a88470eda 0x19a22efc4c30d89))) (q (q (w 0x130c03645e1822a 0x180e4c88b648bdf 0x1782306c36511f2 0x153447745e1822e) (w 0x14a4447464f84b6 0xecc270835f06ca 0x20cc42c876d0902 0x219c26184bf0bd2)) (q (w 0x225427287f30a3a 0xae45b9806d0c9e 0x21e422d87d7057a 0x2164306876c8cdf) (w 0x20426184bf1066 0x26742a38241111e 0x1fcc28e88670cde 0x2dcc036864f112a)))) (q (q (q (w 0x116c3eb82bd0572 0x2474381466f90f2 0x19bc12382590636 0x2254406851d10ce) (w 0xaf415c8b730c9e 0x193e43c845b0fae 0x216462c8bc9111d 0x12fc58a84ad1066)) (q (w 0x1fcc272806d0986 0x2dcc1868749043e 0x195c4a782bd0572 0x1f5c32782eb062e) (w 0x203428e886708b6 0x193e5eb831a895b 0x95c11e809f0e05 0x20cc1d9864f048e))) (q (q (w 0x2e0c33488951916 0xb8c1738c3f055a 0x2dcc25681fd060e 0x116c3eb82bd0572) (w 0x12b6406851d10ce 0x2dcc002830712dd 0x116c3eb82bd0572 0x193c1238aa28cdf)) (q (w 0x219c5c188950766 0x7fc005880d0a3a 0xaf415c8b73095a 0x193e419845b0fae) (w 0x65c377804f0e91 0x20404d80570c16 0xafc15c851d10ce 0x1db4005845b0fae))))))) (q (q (q (q (q (q (w 0x22543058bd68d17 0x91c12d82590636 0x1f5c15e82b916e6 0x203428e886708b6) (w 0x1a2c24d806c8d1b 0xae45b981ff0482 0x1a3422d87d7057a 0x193e2f784ad0c9e)) (q (w 0x1db409dc13b0309 0x195c45689df0102 0xbac18683170e92 0x12b433787f30c9e) (w 0x1f5c15e82b916e6 0x2252256c80d08b6 0x1c0a1ddc3bb161e 0x147443383bb1956))) (q (q (w 0xaf415c8b7303fe 0x126a1ddc45b0fae 0x219c267864f890e 0x12b444e806d0a3a) (w 0xbac11e43bb8776 0x2b5c18b82470fe6 0xeec35188bf0636 0x7fc256889d101a)) (q (w 0x1f5c15e82b916e6 0xbac02743bb88b6 0x203451283170e92 0x3ec21f8c868cdf) (w 0x115426884cf01f2 0x195c32e88ad126a 0x20cc305876d0cde 0x17c02b8703032e)))) (q (q (q (w 0x1241dd809b0146 0x1e5c40f88770016 0x1f5c15f87230572 0x227428e886708b6) (w 0x3e42fc40a3895a 0x14c21f8c830777 0x13442678185030e 0x20cc305876d0742)) (q (w 0x21dc00980a5013e 0x14744338797103e 0x195c33b88ad0102 0x211a337c65d126a) (w 0x29c0c380ff0986 0x1f5c15f87230eda 0x195c456808108b6 0x320c02985f88d17))) (q (q (w 0xa4a346c4cf0742 0xecc1d78895152a 0x10fc34683ad0992 0x16fc3cb881f10ee) (w 0x116c3eb82bf0e46 0x12b444e851d10ce 0x16fe32784cc8527 0x6140c380fb0526)) (q (w 0x96403688330eda 0xaf415c8b730142 0x22b4040851d10ce 0x19644b286570cee) (w 0x19a4063865d126a 0x1c8c256889d0cde 0x28c22d87d7057e 0xafc391866f0d16))))) (q (q (q (q (w 0x12b444e845b0fae 0x9f417040a18146 0x19a4013823e818f 0x1fcc17581fd018e) (w 0x2b5c18b82470e92 0x2dcc050831b144a 0x116c3eb82bd0572 0x28c256889d101a)) (q (w 0xae44ef8b728143 0x28422d87d7057a 0x12fc2578a708147 0x1b428e88671066) (w 0x29d42608858818f 0x31c12082590e06 0x219c15e82b916e6 0x1f5c256889d0a3a))) (q (q (w 0x197449a80a108b6 0x91c11e87f2818f 0x2254063831b15ae 0xaf415c8b73161e) (w 0x2274406845b0fae 0x28605180a1095a 0x1b43b6814b0935 0x2b5c32b88cf05ae)) (q (w 0x7d40fe87f305e2 0x2dcc256889d0142 0x116c3eb82bd0572 0x26543b640a1901a) (w 0x322051c80d01ee 0x334c0c340a18142 0x1ee4381876d010e 0x31e12381f50142)))) (q (q (q (w 0x1f5c5b982b90191 0x17fa11ec21d08b6 0x24841d982370a02 0x147443388330132) (w 0x130c3b680a10f72 0x7d407b888700da 0x8f41328895048e 0x20ca063c0f7018e)) (q (w 0xae44ce423d8746 0x9f622d87d710f2 0x15b41d683c50479 0x32428082bd04fa) (w 0x117c3818895110e 0x257c33d8237049a 0x1f5c0c388e90c42 0x2843dc880d08b6))) (q (q (w 0x31e06381f501ee 0x1ee404c85ef1065 0x31c11ec76d0142 0x2c08d40c78eda) (w 0x16243dc427d800a 0xb9c3f942938142 0x4841488b0485c3 0x1b4241849a895b)) (q (w 0x61c4568699099a 0x219c3b680f7047a 0x12b418b44af8a3a 0x20343cb88770146) (w 0x44c39180a10f72 0x184422d87d700da 0x61c45686570c3e 0x28e3b680f7047a)))))) (q (q (q (q (q (w 0x28c33283b10a69 0x1344266837d095e 0x1474433881f10ee 0x61c456869900da) (w 0x28e3b680f7047a 0x2742b781f300dd 0x219c1d683af1066 0x121424d406f8a3a)) (q (w 0x1474433806f099e 0x22b434c81170bc2 0x91c07b823d030e 0x44c149845f112a) (w 0x1db422d87d700da 0x8c2037c0a10f72 0x22745b9854d00e2 0x12c42fd82fb0516))) (q (q (w 0xaf418b82eb00de 0x117c1258249112a 0x3240518293048e 0x8f40c388ad0cae) (w 0x1b42f081130e46 0x1f5c3cb881f10ee 0x203428e886708b6 0x31c07b80a10f72)) (q (w 0x934149406f8eda 0x1ee40378703101a 0x13944ec406f8142 0xc6c406409d911e) (w 0x134435188bf0147 0xca063c51d10ce 0xc5c1488123068a 0x18142fa860f0216)))) (q (q (q (w 0x7402985ed0006 0xe840c280cd084a 0x20cc04c8ce30a92 0x31c126824b0bde) (w 0x22fc31286130cee 0x21dc26886a30d32 0x219c22d8797103e 0x2843dc880d0a3a)) (q (w 0x120c35685208007 0x1acc33683650a7a 0xebc1d885f9029e 0x84c35b8980803b) (w 0x8ec00d801d0092 0x2fbc173888f03ea 0xbe417b87f3113a 0x1e5c40f887705da))) (q (q (w 0xeb42ad851d10ce 0x92412380990006 0x3343208135101a 0x2843dc862519c6) (w 0x26241d2401d85d6 0x7346418501099a 0x4e4029823b0c52 0x26464a85f700a2)) (q (w 0x189467180cd0c82 0xb82019c6330bf6 0x6c11d81f505a2 0x7458285f50066) (w 0x207c43b831705d6 0xec404c845b0f2e 0x92c28e88670006 0x190409a880d0492))))) (q (q (q (q (w 0x2843dc862519c6 0xae45b9401d9066 0x10bc20685a48067 0x8c01480be8093) (w 0x1dc0bd8049067a 0x1d2415c85cb16e6 0x143418b82eb02c6 0x203422d87d70a16)) (q (w 0x1b4240813500de 0x324123856f048e 0xeb400e86a3099a 0x147443380030c16) (w 0x14742df8866803b 0x1534019402380da 0x15bc286856d0093 0x24d40648023113a))) (q (q (w 0x116c3eb801d0cba 0x761238003075a 0x143422d80490fad 0x320c17d83168047) (w 0x21dc011889d0093 0x14744338797103e 0x1ee4125856d101a 0x219c266880d0142)) (q (w 0x2dca029c2470a3a 0x12444e854d057a 0x32402985710572 0x22b432b8699099a) (w 0x91c125801d030a 0x1f5c3cb881f10ee 0x2641d6880d08b6 0x20cc1d880a10f72)))) (q (q (q (w 0x7628e88670006 0x33400d80510bf1 0x338c0c28239046e 0x12604c88ad118e) (w 0x22740a788fd0139 0x6c0fa80510906 0x19b42488c83019a 0x338c0c28239046e)) (q (w 0x195c45688c70092 0x1e5c40f88770146 0xec405087b90132 0x219c0018833075e) (w 0x74284801d0a3a 0x17bc406851d10ce 0x148c06140038eda 0x6c02f8a3c8037))) (q (q (w 0x39c5b986c90cd2 0x7cc4ff82b9085e 0x1bc22d87d7067a 0x28428e80150192) (w 0x4d447a888e803b 0xad46108a3d0f5e 0x1bc43c80271672 0x121c3b688330132)) (q (w 0x12fc42c8023113a 0x74003851d10ce 0x1c0c2b6856f0a16 0x203405087b9049a) (w 0x116c3eb82bd048e 0x2bd442385ef0192 0x30aa024c0030862 0x64c47a8673026a)))))))) (q (q (q (q (q (q (w 0x6c63c888f03ca 0x1f5c43c87af0446 0x20cc04c806f08b6 0x543b687b90bde) (w 0x12fc42c80a10a3a 0x1240198af5108e 0x2274243801d000e 0x15bc42c80230a16)) (q (w 0x93438184bf0ada 0x203428e8867048e 0x2bd442380a10f72 0x1f5c06482bd0bde) (w 0xa4c001843108b6 0x17ac3778748803b 0xae43d98b7310b2 0x219c43c859b14b6))) (q (q (w 0x1f5c15e83ad0a3a 0x3e4321402388b6 0x19dc67183a101f6 0x133c35186990c4a) (w 0x1c8c42c843f090e 0x8c44e8015097e 0xf2c56883f90192 0xa4c126870307a2)) (q (w 0x20cc04c801d075a 0x10c457a88470bde 0x21dc43c876d0006 0x203428e88670f2e) (w 0x60a001c0a10f72 0x7607c81210196 0x22543dc845f0525 0x283a001c0a10006)))) (q (q (q (w 0xf9c26f40238766 0xe1c1d440338322 0x14622084cc8093 0x151c1bd82250c29) (w 0x3441568a4880a7 0xd601a880080df 0x276040809902dd 0x2860a5813d0925)) (q (w 0x28e112822b0189 0x3022063c38906e5 0x2c3a065c00d0012 0x2c3a066c0cb0402) (w 0x2b82085c25b165e 0x143453341219716 0x52c50388f88247 0x53e2d88c648273))) (q (q (w 0x48c2ce816396e6 0x26342b485cd0a9a 0x261c2d88b7282df 0x64660f86a118ca) (w 0x5bc28689b30a9a 0x14344d98190839b 0x2eac2f7419182de 0x6460e68191163a)) (q (w 0x1a0a0e6c49d0bcd 0x84e0c881e58572 0x103c559895d1665 0xae40e682131992) (w 0x6442ce82c1053e 0x26cc0b7850b0a1a 0x1a64506860682df 0xc1c05084cf0fba))))) (q (q (q (q (w 0x201c3ff87331002 0xbac2e787591702 0x17f42d888668143 0x2134430873d0fce) (w 0x197449a84cf19f6 0xbac05083170cae 0x191c4e687b30b36 0xf0c1df83c1075a)) (q (w 0x17742e640a182de 0xd2c62a41918aca 0xeb4050830d1702 0x5bc1e1819105d6) (w 0x1f9c35a873c8143 0x159457341919002 0xf044b482a5139a 0x26342b28baa839b))) (q (q (w 0x5bc05081cc8427 0xaf44c686828143 0x1f92050c0a10a1a 0x7920e6c94b0892) (w 0x5bc050829f0426 0x79627b8ccc8143 0x1f2c38d89991161 0x16e458342139002)) (q (w 0x296c2f1423798ca 0x5bc050848103ca 0x14a41c387728143 0x79612d8c1c82df) (w 0x31a11ec24f0cbd 0xdec56d8acb00ce 0x7b60f685128517 0xb8a148c1511935)))) (q (q (q (w 0x80465542938612 0x12f425d8b66854b 0xb86183855085a3 0x312176c4230305) (w 0x80422b4037806e 0xbe62d98b7285ef 0x133217dc13d0995 0xd9453b4345890e)) (q (w 0xdf648d84188697 0x1dac3b0828d0ed1 0x1ca43ae87570ec6 0xe1e25a85cc851b) (w 0x93c473809911b1 0xe9665e82408713 0x8741148bab0241 0xea6244846c8243))) (q (q (w 0x2e2c4dd853f0d8d 0x297c61943bf8d62 0xfda1e0c2e50b16 0xf0e204847901ca) (w 0x198a1e5caf71925 0x10d426843e783d2 0xea60a083a887ef 0x2f7c122809b04d5)) (q (w 0x12343b843f98412 0x1cec36d87308813 0x52c3f8440d8e52 0x275439e440f90ae) (w 0x6dc2a6897e884b 0x64417789ca88af 0x64639e82cf1002 0x287a17dcc6f05f5)))))) (q (q (q (q (w 0x16c4001445f92aa 0x123602b807e88f3 0x23820a6c0fd0299 0x786105824103c2) (w 0x122088c1110cc1 0x29b43b1404980c6 0x8fc12d86a08923 0x1002249c27314a6)) (q (w 0x26a40b744018d86 0x4fe09f88568937 0x127618c8949179d 0x22643838a8d106d) (w 0xb8625382e0895b 0x3202249c2090925 0x222c3a186fd05fa 0x5842af44af900e))) (q (q (w 0x1d0a25ac80110ca 0x1e54429876711c6 0x23d442b44cb88f2 0x8c226fc76b111a) (w 0x12443b545098406 0x1d8c68b87588923 0x1d8c49c876b0eba 0x14d649c87628a47)) (q (w 0x14f6671899118d1 0x1fec412824f0939 0x12764188837104e 0x15463808c0510c9) (w 0x1d643b885350645 0xc8e3b5875d0ec6 0x156e0ab81531349 0x201c3b38c810df9)))) (q (q (w 0x83c4e98b368abf 0x15c613f85ee8acb 0x1c600280710181 0x1b443084bf0995) (w 0x15b41e984790eea 0x5ac67e8a3d134e 0x9fc13982bd0d42 0x15c405480630102)) (w 0x1626030805f05ce 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663563120083932143647),(1,1982578),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(10,15033811097),(11,76171477229690779526430770),(13,554660008236503444125805297800),(14,10552798666438119464979),(17,4169401058206027399182),(25,68917073743773313178738833),(26,123157583757359),(27,62871559003799853403832455),(34,4888635183947949998675866315522182),(36,119860794843279),(37,37782510941179011878084630),(39,465519862336850895076083253388),(40,1585333595798208537),(41,1139539913039290541),(42,76473745663674068514472104),(50,1094478076094898315),(52,2031680),(54,1982678),(55,842273747377692811),(56,435807186068978857755702050955),(66,1094496220117393614),(69,1022419930287661190),(70,14362476560),(72,255041945181199821217651351566),(73,1085496716571312273),(75,68915671624570731549229206),(78,68915671611056628024205327),(80,1139547611097399503),(81,7674696810111240904840),(84,113261375783055),(85,76473487400253688167121097),(87,2031646),(90,12214992912),(92,16644685902),(96,435805674616520401644369838214),(99,995415378242396298),(100,2031858),(101,8412526041763293757582),(102,72846451628415734097707150),(103,68915671624572380950904982),(104,842269349196906635),(105,517249969260297448407461202620828797698114),(106,127242468005662085500534803),(107,8117414157133615882380),(110,103366643605651),(120,40546383056589018126502645403584004248),(128,117659959230487),(129,2031845),(130,871585959134110393705593700449),(131,16617195862012035563948715911994859530),(133,1085495065290580110),(134,463043374289993495667569582094),(135,65289927079803932852248712),(136,824242854582894678),(143,11806753962476375121936),(144,76473745415953549154984109),(145,136905372598441),(146,102815948316811),(147,8966086009753754329254),(152,16711860377),(155,16912449623),(156,3357676757270472679438),(157,1288061931101593614),(159,4868357726706999575875811874676750),(166,1950088877301776409),(167,98967590600819),(173,119859250954395),(174,125903880405126),(176,9298240005718076661856),(177,133052987965608),(178,57491443542417847953778846112267059206),(179,7896048723000072126550),(180,539779337260333621221463228444),(181,8412557569709195894923),(182,121508115734677),(183,8707921672962785812686),(184,579403089887133719754256408590),(185,10552672637127211581454),(186,5111711970866114490478215791067284),(192,1425454),(200,8264843959344266821658),(202,16644980950),(204,1134963187700703323),(205,106394327572162326402138166),(206,96768432914478),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(214,95662813470735),(215,14905419600110310195234),(216,92918531571846),(217,95117554827398),(218,99515601338502),(225,9335174031210683146397),(227,2089335797133173826439968242941962),(229,14631223386),(230,10552519497145680912406),(232,792729753027223687),(235,100067236446375),(236,95668787273862),(237,100066833784966),(238,9298275989428407902297),(239,8633913992795529773222),(240,1058448728514699406),(242,1085470876840091821),(243,1049438780548047018),(245,918831641232777354),(246,136355549880497),(249,128103306305670),(251,1116978473857425467),(253,777516413555760094553181634604),(264,837765199746654346),(265,554663030772336848386302378015),(266,1053944578930204810),(268,74961665921321318558793817),(269,76472675437228434505547921),(282,119857237680263),(283,100067639132328),(286,508963937866752047),(307,76473745663681218024734920),(308,594274089419844137426158207116),(312,11289920813158069854226),(317,1099011913835520147),(318,117657945956491),(322,950361788171845811),(323,16107069552),(324,134704335896755),(325,76473229042237919804661933),(326,594281949282553230761127018526),(327,76170001260458759630487658),(328,601707171445247329423250923675),(329,1139513522008703133),(330,355821206282387470),(332,9335174031210683580598),(333,116560246309013),(334,139102986346675),(338,1058442131310518414),(341,1139514620849135674),(356,16644489368),(357,175926222905361),(360,1843278),(361,11585037196439035723823),(368,1139534414541709485),(374,1288077327754059802),(377,1032515439619671655611281924127),(379,1058470169931014317),(380,1089970077414260823),(381,37782289539703984942719001),(394,226503757889584),(398,117660295028915),(399,9298212975316300472413),(400,86446461225628508497600559),(401,623994323983093688972834365470),(410,710651029405472784137509625887),(412,12027736550504451858438),(417,11807051246232075247663),(418,1585335794821455960),(419,8707921672960839467182),(420,16624464202816157001129998),(421,32342344757422828875407377),(423,1085492319867273425),(424,109412682498185),(425,1135044011537080521),(427,130302598029450),(428,623987673119892091971343695919),(436,2535581007247792759327058047754287),(437,12175328519691929477130),(443,9335147006313444819122),(444,9003105606937009897652),(445,129206173704365),(446,4746638510286148794877766455779342),(447,1139547610761838780),(448,1058470169796780186),(449,307042076882487431396084695084),(450,16644177936),(451,9187523502580377649304),(452,4169319980766203297823),(453,129207784546474),(455,5050921699085469258634026959601832),(458,9335174031211086225629),(459,1121529912375287977),(462,4464621025927287545903),(466,819751900950118568),(468,12765583798203610259485),(476,136353804419100),(477,1012654900665982928595003195398),(479,9335137971623714734252),(480,601707171555927807610074914994),(481,121510397894811),(484,1026944424327389329),(485,16242098358),(486,1085492869623087313),(492,1080981022584717456),(493,1080987069898670224),(494,6715263396913900412950),(496,4612172457219889520669),(497,626472621950030514498521211030),(499,125356406612139),(501,14362820694),(504,1099011914909573335),(507,1585320400987488281),(508,72542449047385821920149643),(509,1121530463741739208),(510,68916815340722098231640220),(511,9664389136),(512,11142914397690499817514),(513,6899861494274374975636),(514,132506990280873),(515,981904030141407378),(516,623994323983066649779528654878),(517,133605831123122),(518,104580127014836859749089308),(519,8855419042361449373723),(520,133605831155925),(521,8560262142083443318919),(522,4746623651378161906564458701250590),(524,4746623651378161906564458566901774),(526,14631485530),(527,436899746759057456),(530,1008892086827352125),(532,134156727763125),(537,34155512067359745776017425),(539,1117015867252736089),(542,1585333595798102089),(545,119859250946183),(548,10552375365460568563734),(549,9187577560622870315190),(550,940906974040069923420387377230),(551,1026940026482163865),(553,1121521666642092236),(554,1288072926217814033),(555,1139547061341257901),(556,136354475655341),(557,1982519),(559,10588994080701652656157),(560,1121522216330772632),(570,1360178899841269774),(571,712768),(572,1982567),(575,1085481872895901865),(581,9298276025712023183453),(582,918828892453724301),(583,14429896782),(584,72543813804668712628379678),(585,596756014607177867081553330315),(586,3357600181781277155342),(588,14429896794),(589,623994324019996184319710838956),(590,5111761499046967536007330199470127),(591,3481963),(594,12987516734271197511759),(596,601694174053664785226502627466),(598,623994322949715681189004828698),(599,76168082668447059975331862),(600,123314123386405014953541657),(602,911200040096166724809433808943),(603,5718706861473416863758),(611,11585257889863274291250),(613,73148646144782048323821582),(623,594281949060714857636766629902),(624,29319845736435871566487583),(625,1917155),(626,1982691),(627,1090000867430719627),(628,73450656103665879947215002),(629,13282196222757367775272),(630,157788307726395),(631,264943047090355745753311600671),(636,8892393620597372199057),(639,13023964329771623342172),(643,1139543211641249949),(644,71333560175304735051579531),(648,4612095881731566198798),(649,136355549880488),(650,131957033337000),(651,76171477306278364961145032),(653,2914878327861679611935),(654,1982689),(655,1085468127255666827),(657,623994323614131779296964239390),(659,111225344855148633803726895),(663,1753152),(666,1135030266030170142),(667,12483715223),(668,9298140900131283918875),(669,1058442681200550027),(670,2914918868504595914774),(676,12322785372643577421855),(680,1080987069696835665),(681,1135039063399416012),(682,1080994218401956012),(683,1094478076094898330),(684,1135039063399170220),(685,9298167922280885215325),(686,9298240006262598221958),(687,648574425461284886),(690,9298240006267967332491),(696,113812004331699),(704,9187573052623585460403),(708,5050916747323873113429947056251019),(711,1585320401255915597),(715,8966085996559346221191),(720,9150688575525389566132),(721,626472622208496603462190375085),(722,1121528812594897041),(723,1135043461982617780),(727,15704965226),(730,1491059),(734,72543814246043467417124912),(736,3579082724898160984081),(737,226503757881373),(747,309520072839559989372977274906),(748,8458074324795364698291946002014234),(751,7969961829224555110547),(758,14351864145614343323654),(759,1982671),(760,1022435325195247754),(761,981870487184056384),(762,117269494144196338226946082),(763,14942159955973048975366),(764,15089733908562725388294),(765,15089887040847405711394),(768,3547451),(769,10588940058398791647246),(772,3481873),(774,279806791223248854758038167566),(777,3547417),(779,9298212957725321977899),(780,104576031436796394391986205),(781,3023135),(785,3514655),(786,3547423),(787,1134992874514653270),(789,14499591248083033849922),(790,1090003616746807466),(791,3187015),(792,846779546028261515),(794,73450582451812418142527634),(796,508942495175196686),(798,16644874454),(800,3547439),(803,16711983320),(804,16913465468),(805,3416379),(806,279805582076014260352239001617),(808,15033172055),(809,3350845),(810,80273610948638),(815,508963937866752048),(817,1026919682966642856),(818,14942313105852063088706),(819,80273610948710),(821,1049464069583937707),(824,2069018727022511956627962493747206),(827,3383631),(828,29319845736440269612998687),(829,3481935),(830,1134992872366907451),(834,4169401060405050613807),(835,9187564032779745624237),(836,34156102417216046910119953),(838,263428181326936634102202956220396484785079512440356870),(840,8965964399369407144070),(843,111225787599529900205940815),(847,34156139337732942140547119),(848,1026919683100868776),(851,8633913992245169733770),(852,3416427),(856,16980476085),(858,175926223003677),(860,1094498968694833299),(862,1099011914909311159),(864,8855491120847081283680),(865,131951059410991),(869,9298001285247925452954),(871,9335151509912937783469),(874,227808473021317092718367973402),(878,106394622638973023098249308),(881,614090803299794664214959431761),(882,190767348006926),(883,1121529911972421813),(887,3579078221848289452046),(895,7708093149182888012823166202634266),(896,1080977169931051089),(898,1116976276981891161),(900,7895909108658951888924),(902,684627416971264024),(903,12215058456),(910,810742502202212376),(922,73450656238788712510881960),(930,7342811698354348181614135569932316),(934,747786513489713412628992614414),(936,133605831188693),(937,1139544862318100653),(946,1139547611097038878),(953,8707921672962785788108),(954,16242032718),(955,819735405792378934),(957,837749804301860922),(958,8855419053355559501905),(959,80273610948672),(960,68915671611059932532801622),(961,927821796849270862),(962,927843781712404495),(963,963869287847886934),(965,981864992377716826),(966,1008886590141939808),(969,2951834876848101343246),(970,16242262122),(972,2914918868503522131982),(974,8670987639222433071242),(976,1135006073687965820),(978,9003105606939157643476),(979,9298280541963685331113),(980,16644759648),(981,14429241434),(983,1085496716772614289),(987,963855542610223238),(993,71032435610616092207415434),(995,5111773884190569820362239156502682),(998,8043627195683594010770),(1004,1026919682631073959),(1009,1695808),(1025,9298280510074224214140),(1037,238052656554043),(1038,981883686357368922),(1045,927840490828922958),(1054,1116976276310319127),(1057,138554573168781),(1060,106394622792125097779667036),(1081,1080977166776803358),(1101,942144),(1104,9298122867041077305433),(1106,16644964464),(1107,1139539913106604205),(1108,2031830),(1109,2031798),(1110,3383583),(1112,2398346975798534291481),(1113,1117015863091576921),(1115,16913186940),(1117,10201538584),(1118,16644833376),(1119,3547457),(1120,29058670640),(1121,19260776496),(1123,3383599),(1124,2892063),(1125,1589814102325452822),(1126,684603224963620951),(1127,3383611),(1128,2892091),(1130,100617260703894),(1133,16644915306),(1134,136353267761230),(1135,584376615431939793531317059724),(1136,1058448728514674830),(1139,175929444278319),(1141,16644522042),(1142,136354073329754),(1144,12482961466),(1145,16643711040),(1146,32342160285471891861487630),(1147,1753209),(1148,1288079525166702606),(1149,16644751542),(1150,11142315338119512449038),(1151,27649384496),(1152,9298276039463033012434),(1153,14630723674),(1154,138555110105300),(1155,86446239810705904330072086),(1156,8892375595203142484102),(1157,1062978716488294539),(1158,1085496714558021771),(1159,1771099123350428139534),(1161,1288059732078305294),(1162,12215238823),(1163,139104596893867),(1167,76473450479742294387597524),(1169,1139547611231568050),(1170,1139543212648317130),(1171,2398346971950243561486),(1172,8043618117555973234715),(1173,23689961532),(1175,8043618171433854951451),(1176,1292601820317581404),(1177,138552827887740),(1178,3514721),(1179,2892097),(1181,2398346971951317434382),(1182,1589814654229069838),(1184,3514703),(1185,264946674421302480245042307086),(1186,16644489246),(1191,3383643),(1192,2892123),(1195,3121499),(1196,119861130215514),(1197,1134987379708313724),(1198,1139536065151606984),(1199,3481903),(1200,16980418780),(1201,139104597278901),(1202,3416445),(1203,14315123807345938333762),(1204,16980418748),(1205,136353804664890),(1207,6936818045462169100422),(1208,133606032556210),(1209,16309330098),(1210,14362574876),(1211,16644784218),(1212,824241204979908742),(1213,8670811988390934077609),(1214,1062978718233223343),(1215,1117025214578163880),(1219,1139547611231699122),(1220,2892111),(1221,3416411),(1222,1139547611231748312),(1225,2951834874649078087694),(1226,292760366138703886),(1227,18777373889419200718953653516160606242),(1228,8265123215508995563547),(1229,16309330130),(1230,1067478468093370536),(1231,6715407572583572455558),(1232,102265051201563),(1233,3481969),(1234,1135030266030686301),(1235,129206173802669),(1236,1135039063399211180),(1237,3383659),(1238,8560262142083443261511),(1239,4543695556892443121413238981492870),(1240,16644489389),(1241,16175112400),(1243,981884780365078567),(1244,9298244509318241452204),(1245,12550840474),(1246,27649384508),(1247,292766965087748122),(1248,1094477526070509718),(1250,4612122918174146961467),(1251,2398346971951317467150),(1252,9335147001915733975254),(1255,927810247950049339),(1256,4543804506496269513908288044007562),(1257,129207784136843),(1259,129207784038539),(1261,76171182140359338062487722),(1262,10551947481162623344671),(1263,103915594293390),(1264,842273747645841542),(1265,3579078226246335963158),(1266,16912449657),(1267,1080943079768596527),(1268,14020088508102268911676),(1269,9150593952648576835612),(1273,851282596235452572),(1279,824256600021844102),(1280,1094477526070542490),(1281,1058442681200779406),(1282,4888595568657767060404891605606545),(1284,1121530462063894697),(1285,136905573990569),(1288,1288108114616737823),(1290,1288077324264357913),(1291,1094498968359362743),(1294,157240564899854),(1296,1292566082363932698),(1297,139104597278893),(1298,175930249584669),(1299,851278747542053002),(1300,1085463728873414795),(1302,3579064711049407315990),(1303,3579064711049407315982),(1304,3579064710499651502097),(1305,1288061931101593622),(1306,515043509127709532471063355532),(1307,4543804506497413293108400376414352),(1310,130304678666394),(1312,1121529913046376658),(1313,13577312604388730871887),(1314,8966176068551893532811),(1315,1121529913046393045),(1316,842270998598623371),(1317,8966176069101918019757),(1318,136355617013936),(1320,65289927305010855409795206),(1321,1085468127255675049),(1322,8965959893570152480902),(1323,563009333223759931),(1326,9003105611337204154580),(1327,133605830647955),(1328,104580717400684026562592794),(1329,194072191442973),(1330,563003285641371677),(1332,1094477525197996179),(1334,4169450606599229603919),(1335,9335151509363786260680),(1336,1585329197751697487),(1338,12987070839973862924305),(1339,3579082724901046706193),(1340,1139547611231781084),(1341,1288072926217846801),(1343,2951834874649078087697),(1344,16912924796),(1345,76171477315273469722001586),(1347,4169432588352093806640),(1351,28723126332),(1352,534854176644378894203255701640),(1353,1491031),(1355,12765561280206010277917),(1356,19260776508),(1357,292766963208503318),(1358,1094498968694874259),(1359,7464753749122787689680940827271182),(1362,76473450479738995181469900),(1363,124807120543915),(1364,136904567431383),(1365,128106930692230),(1366,12765709898993713274909),(1367,544757697290793403921059741836),(1369,1139536064882999453),(1371,14020088509751939129436),(1372,132506990485680),(1373,1139544311555875029),(1376,73450914497703847856029742),(1378,1032515441575152628214060523546),(1381,1139539910891774106),(1382,1080994218401956011),(1383,1094498969097773234),(1384,1085492868750647441),(1385,1121521666105204940),(1386,9335119983616638746824),(1387,175930249584699),(1388,1441220604597854256),(1389,1139539913106481325),(1390,1139547609687875765),(1391,9335174031210750632114),(1393,842273747780214938),(1394,1139539913106366621),(1396,534854175943384603354314457224),(1397,856730678146176996341057290266),(1398,797232803033186448),(1399,12483739706),(1400,37782510941179012280967216),(1401,69291121041790809157195973726378098714),(1402,1982551),(1404,4464548965583463874585),(1405,123615100291544634567647238),(1406,175930249584693),(1408,122407096840658888262115334),(1409,175926223003701),(1410,122105197422654854925770786),(1412,15033327712),(1413,942110),(1414,1058449279075868826),(1415,1085463729074946190),(1416,9298086822845727629327),(1417,623994323983066660774645071931),(1418,8670987648019868237962),(1419,3579064711052628934670),(1420,1121529913046163637),(1421,103366643761299),(1422,1139543210836074669),(1423,544755278406032920444406988938),(1424,1288079523287638030),(1425,175934544551984),(1427,8265082710607321956496),(1428,1135011021960126620),(1429,8966135548799832473746),(1432,1441187618846277661),(1434,53340385092371818682350289003013963802),(1437,12765561280206010277919),(1438,3394610782212584628246),(1442,16107880560),(1443,113259361722383),(1444,1491008),(1445,13825917006),(1446,15033876576),(1447,12322888959833724805134),(1448,13577312602188029632529),(1449,16107618416),(1450,4169401058206027431950),(1451,1753118),(1452,1876150),(1453,1753270),(1455,1585335794821431325),(1456,2398324453952106733582),(1457,1085496717980573866),(1458,12322934001327489499150),(1461,1490974),(1464,4421921852669464786384378587996207),(1466,837768498281513018),(1467,1562793056464879630),(1468,8412526042313250930856),(1469,846779546095444138),(1470,98967590600734),(1472,98967590600768),(1474,9298276039463032807607),(1475,102816283992218),(1476,117653046353984),(1478,11745444009),(1479,76473487157030168680571050),(1480,6862977020473640075402),(1482,75264229273503114548084790),(1486,8892375604000980631728),(1489,1139543212648366256),(1490,12322906976431257542726),(1491,12322906976431257542670),(1492,968374537145409671),(1493,1139547611231781052),(1495,96768768680078),(1496,71032730812578761746538634),(1497,1058470170803527855),(1498,1085496716369977517),(1499,1085496717980590253),(1500,130303873360038),(1502,14362550302),(1504,128655344132265),(1507,139104932823221),(1508,12765628834750780792858),(1510,1139544860908757149),(1516,981896331680506002),(1518,133606367969458),(1519,96768768655499),(1520,626464157735231702525732356240),(1522,9298276039463032750258),(1523,1585329197751664719),(1524,14362820666),(1525,563013731270271005),(1528,9298086833846011830353),(1529,8744810635517526139046),(1531,981899631557959818),(1534,129207985979598),(1535,16175112368),(1536,8707921672960638042284),(1537,824254950284607626),(1539,9298240006267967209642),(1541,1116991675178483832),(1542,13355924648408021327914),(1543,981870491076845706),(1544,1058442681200779430),(1549,1139541010403442861),(1550,846779546095444141),(1551,124806650757288),(1554,1058449279075877039),(1555,1012654900665982928595003260938),(1557,68915671624569631903293594),(1558,1094478076094898346),(1559,9298240006267967250602),(1560,1139514622124294174),(1564,1022419931495760042),(1565,136904432869548),(1566,279805582076014257052965920785),(1567,846779546028318867),(1568,1026919682631098536),(1571,981870484633411611),(1572,10552519480646496935950),(1574,32342160285471893740576790),(1578,1008905284121591904),(1579,544755279439118145865691332752),(1580,85768014356507),(1582,963872585039691799),(1586,98967590600806),(1588,12322780866295170981919),(1589,1441214007528095791),(1592,292759816382890001),(1593,1121509568456892494),(1594,1099011913835569335),(1598,15237519564973598654478),(1599,1630397080600928330),(1601,123315045737123898500644930),(1602,14955417426364607916704153666395979791),(1609,14362787926),(1611,1085497267669303441),(1613,8966135553199758000274),(1614,100067437764742),(1615,1121528812326428817),(1623,842269349196734606),(1625,9335146996967126040758),(1631,227051231723534),(1633,11584825526706189361181),(1635,851282596235403420),(1636,1139547611231649980),(1647,794830952076878642830650073119),(1648,1085497266528444561),(1650,1121513967241756758),(1651,10551929466763308425241),(1652,824254950418817166),(1653,100617059377294),(1656,76473745663672971553325268),(1660,9335110961021469434012),(1665,136128068075627420567365118791552516448262),(1666,1139543211641364653),(1669,15369650290),(1670,4612231007314788229149),(1672,104576695564622343550132250),(1673,9298140877039728304144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080810 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16245ff80b71365 0x58a05bc5710152 0x23d44294163837e 0x11e43ba87950ece) (w 0x55e0ab81350ab6 0x139c4e9855b8a3a 0x8941148b4705ce 0x1422273c20304c6)) (q (w 0x153c03a806b05ba 0x64c03883d7164e 0x2dc1a984e70a3a 0x58c0b586a10406) (w 0xaf415f85710302 0x55a035c27304fe 0x8bc05f851d168e 0x15bc2b681f3147a))) (q (q (w 0x13945b182bf000a 0x156c17340758406 0x1d41318225168e 0x80c03584e516c6) (w 0x60405b81630d42 0x9fc13982bd0ae2 0x26cc26c83d680d7 0x1d6194832d0c8e)) (q (w 0x2de23c84cb10c1 0x28a403a82ad0925 0x1ae2b8806b0412 0x33c0dd82ad07f1) (w 0x1be157820900de 0xaf4350847910dd 0xd203ac27304fe 0x12d2067c7fd0976)))) (q (q (q (w 0x140ec41578766 0x1ac0378075036e 0x12fc04e80b680df 0x1b43ba87670976) (w 0x27609281bf08f2 0x1bc04e84e50ac9 0x9fc2b8806b00ea 0xafc230406b84e6)) (q (w 0x12fc261808480df 0x160c23887a480eb 0x13ec011409d8ea2 0x1eac47b40b794da) (w 0x15b438041258b56 0xecc44c4163875a 0x17540f9c4cf106e 0xd4e243834a84e7))) (q (q (w 0x1d1c3b58099027d 0x2ab209fc8311132 0x253c456813d05da 0xbb62db86570ece) (w 0x16dc1768a25100d 0x155c271829085db 0x106c4ba83051496 0xbb42328af504fe)) (q (w 0xfe612c81808523 0x2d6a230c3b70745 0xe3a148c41b0522 0x102c27b8905057a) (w 0x22a21c7c27f0d7a 0x173c1c7841b1876 0x31021c7c41b15ea 0x2a4a238c1e31376))))) (q (q (q (q (w 0x1fb42328291071e 0x13b450a42918b6e 0xafc38f438f8296 0x106c5ad88a9071e) (w 0x16dc3b385b7100e 0x2de40e781de871f 0x10741c7888a83bf 0x117c519438f8b6e)) (q (w 0x103417a885c88bf 0x192c4c582d508da 0xb566238c490c3a 0x87c2388c1f12e1) (w 0xa7c0f1827f1402 0x1ca4562877088f3 0x196445681850ec2 0x2b1430e44938cae))) (q (q (w 0x1ccc3ff8811030a 0x124e24983170eb2 0x132e61680dd0341 0x9fc15a84790aad) (w 0x139e0de8b8e88f3 0x15ba284cacd0aaa 0x13d44ce454f8a1a 0x156e04c810c8aaf)) (q (w 0x160a2b8c8e70301 0x8145b145898b22 0x27603a809c8b37 0x2722265c0650995) (w 0x14c145459d89e2 0x1c60db807080a7 0xefa073c0e70bbd 0x894090428b837a)))) (q (q (q (w 0xefe28485528243 0xf02284c3271409 0xf4428443c1959e 0xc1c1818c1e8a13) (w 0x16fe30181868aa7 0x198a2eac5530bcd 0x2ec0be825d01de 0xd8c0b440bb8316)) (q (w 0x30320b4c43d0872 0x6021b1c46f0af2 0x10e604080991406 0x13d443c80850bc5) (w 0x2245be408589ee 0x2ddc23640118022 0x1f0c5fe800c887b 0x177e62389288af3))) (q (q (w 0x1d0c445845f0ecd 0x1d0c24b85c088bf 0x222c4d087670dfa 0xcde19b853c892f) (w 0x1f741a288d105a5 0x20443ff88011012 0xfac1c788f085a7 0xdae1d7836a8a7b)) (q (w 0x218a2f0c5b70abd 0x185c0fc86ff063e 0x1874325896505ae 0x2dc43ff431f830a) (w 0xc7a2f5c855104a 0x9344a145fd8296 0x1da43ac875d0dc2 0x9365a385eb0bfa)))))) (q (q (q (q (q (w 0x1f843ab8c5d066d 0x1c7a19bc3eb0fda 0x16dc3b3882d19ce 0xd44de85fd915a) (w 0x8fc25c83eb1582 0x31d42c382ad097e 0xdc45b184e507de 0xcac19382bf05d6)) (q (w 0x15ac2e3821f0a5a 0x1c4a1b8c22d044a 0x3fc62e872715ae 0x1d622f0c3eb0bc2) (w 0x17843b8875715ae 0x17842fe86568bc3 0xfac19383d314de 0x64c0e1838e8bc3))) (q (q (w 0x17841eb83370182 0xc9c0df81b707d6 0x161a0e1c56d0656 0x70c1f6842f0a6e) (w 0x15ac2e585c706be 0x2fdc002833d0092 0x18b4193852d0ada 0xdc415f822b05d6)) (q (w 0x70e10f822d044a 0x70c50084e50b35 0x87c2968bf700ce 0xdc411682250ada) (w 0x15b410f852d074e 0x2c3c0c0822d044a 0x14b42b683710092 0x70e116821f044a)))) (q (q (q (w 0x45608b81150365 0x312219bc4190ead 0xcdc33e84151532 0x33c25d84c3134a) (w 0xc7a1b8c4bf0836 0x19f420a8c4709c6 0x12fc25d89a5066e 0x130c0c0841b019e)) (q (w 0x106c54780ce863f 0x17a42998744874f 0x1aa41d382eb05de 0xdf4624861d0c46) (w 0x12ec03a84bf0986 0x1b521d3c41b019e 0x31640fc83650912 0x1d8c3b487290eae))) (q (q (w 0xc7a1ebc75d0ec2 0x106c06783d7074e 0x130c25f84bb0302 0x1cdc4f58be6863f) (w 0xbbc66487470e7a 0x1d42618a8f05d6 0x17cc0b843a78976 0xf5e3ff88010ff6)) (q (w 0x166e57584e30dfd 0xf5c1d389a50cfa 0x192c4c589650d32 0x312430e88ad0c46) (w 0x130c146837d188e 0x166a1bec4bf0976 0x1874325898b12ca 0xcdc33e8c471892))))) (q (q (q (q (w 0x1b8219bc9a507ae 0xed4299818119c2 0x10f41f08415075a 0x1d5c62c836505ea) (w 0x1d8c3b487710e52 0x269419b875d0ec2 0x1d8c028876e85eb 0x29e42a6876480a3)) (q (w 0x253c34c8051066f 0xd9416783a9051a 0x1ca4244875d0ed2 0x1daa1d3c7610ec6) (w 0x1d8c5388051066e 0xbac18b875880a3 0x1a8c45f8cc9066f 0x25140fa8a008753))) (q (q (w 0x1d9a1f0c521026a 0x1dbc3ae84910a0a 0xcdc2f444158ed6 0xd941f08756866f) (w 0x14fc3b483a714c2 0x110419b8533082a 0x253c4d583a90ede 0x1443518699117e)) (q (w 0x1d8c39484890eba 0x34343ac40518ec2 0x1d8a19bc4890ede 0x1ca43ac84bb14ca) (w 0xfb42c980f0874f 0x2df43d785a509c6 0xeb41da82bd0dc2 0x298c53884cf0ed6)))) (q (q (q (w 0x1d641d384310572 0x1dc419b84890eba 0x1ca4261807500a2 0x12fc3b084bb0ec6) (w 0x782028cb6b0e16 0xa7435040f193ae 0x3c60788bb083c3 0xa762b585251719)) (q (w 0x15b419bcbf70a59 0x150c100890d04b6 0xea6372846a874f 0xf861788cdf15b1) (w 0xcd6178833511f1 0x2ec2179c9cf05e5 0x15643b944158aca 0x148661782408923))) (q (q (w 0x19ac2b4453f93ae 0xe2c2a0816f0ada 0x5c2d584ae8b37 0x3dc02880470036) (w 0x5ec21780150302 0x274c2b2833d0482 0x88c58a800513ae 0x210c0db8229045a)) (q (w 0x9b403a855907aa 0x105c25d8abb148e 0x12fc3b983ed0b06 0xc9c205832b0986) (w 0x117c47543d58822 0x5c21780f70b56 0x1400bc17b067a 0x14c458a805d17b2))))))) (q (q (q (q (q (q (w 0x117e25f84bb0986 0x144e9805b002d 0x12ec261845f0422 0x295c3ab40178466) (w 0x10ba119c7710a6a 0x684157845f8052 0x294c0e7851f0486 0xc4400b818104be)) (q (w 0x291c55d807504fe 0xfb42c1841704da 0x1044193840b01ce 0x1dcc1ea85430af2) (w 0x5e25f84c30656 0xf5638c80fd0f91 0x5e52380171155 0x8243188c9d16f5))) (q (q (w 0x21241d68516882f 0x291c45544af899e 0x121c1b286788a2f 0x16ac09288b31116) (w 0x12bc2ec869a8bc3 0x227c243814b05e2 0x236c47585e110b6 0x12be05780690172)) (q (w 0xa401680050d4d 0x54089842f067a 0x145c13f88bd095e 0xcac19384bb0986) (w 0x16342058a470822 0x12fc00b83ed0b06 0x14e457540179576 0x1640be43ed8ee2)))) (q (q (q (w 0xc7a205c15f02b6 0x104602881810132 0x104401a8beb0e6d 0x20dc25d84c30302) (w 0x5d40bb44af8822 0x160c2e2842e82eb 0x1dc182817a8a2f 0x176665781808b8b)) (q (w 0x121c23589570899 0x17a2226c825106e 0xb8a2f0c3071836 0x1a3c182849f18fe) (w 0xd942eb846f134a 0x21ac43286c110c6 0x1bd224fc84d104e 0x1bac376870715e2))) (q (q (w 0x1dc457887588be7 0x1f822fec7610eae 0x17fe3ae88250296 0xb561ac8b4705a9) (w 0x5f402f80bf032d 0xf843f0460382f6 0x2be2302c825104e 0x122457c4607890e)) (q (w 0x209c41a87370e2a 0x6042088035104a 0x12ec25f84c3002a 0x311c5108c488823) (w 0x1cc409e85d68c17 0x1f943fb87ef0fe2 0x19f44df45d78fc2 0xa342eb8c471626))))) (q (q (q (q (w 0x268c54f460f934a 0x29c434c869d0cee 0x1e442187728c23 0x61c23383d48c2b) (w 0x290c35f8625030a 0x18a61af85290a66 0x1e4c1ea84870a71 0x2d341d986290b7e)) (q (w 0x2d4a314c53516a6 0x123c3148b4d0c22 0xe92308c4bb097e 0x1842314c5790402) (w 0x18b626184bf082a 0x215c3f883351015 0x171c22546319132 0xe641c685288c67))) (q (q (w 0xf9e1f38c2e8c87 0x2ff41f38baf0c51 0x130c25f80810c97 0x12fc5fe83e68c9f) (w 0x13ec3e843e78986 0x2d4c31280231226 0x13443518b6b0e1e 0x19861d98b528047)) (q (w 0x39e1f980e70b15 0x125c26784fb1279 0x57c04f817b134a 0x190c073855d01e6) (w 0x2d343308491064a 0xb0c3168311091e 0x301c10685c90c96 0x193c1f38629036e)))) (q (q (q (w 0x1d425f84c3082a 0xf9e22584bb002e 0x2d4c34283890a69 0x12ec2478b4d1692) (w 0x6dc60381f5097e 0x29c2225c3e70302 0x125e2478b651312 0x14424b80991695)) (q (w 0x3cc0bd8b53134a 0x12fc26180070886 0x12ec00a801700ea 0x8c308462d8302) (w 0x2d1c3808431091e 0x11c2ae80bf01ce 0xd7c192862d015a 0x2d343ce816f0ee6))) (q (q (w 0x87c10382210446 0x12ec00a8205043a 0x12fc26185790302 0xe2c56983868047) (w 0xf9c00a844b0046 0x130c25f8bfd0c66 0x3102011c8ab0976 0x2c544828205057a)) (q (w 0x11e5fe85650d7a 0x243c4b285d10a71 0x2d1c20086c30c76 0x2694028819304d2) (w 0x14cc4e989d702f6 0x300410883110c86 0x60403a849b0922 0x11c25d801501e6)))))) (q (q (q (q (q (w 0x130c00b8023153a 0x1032056c1f5097e 0x18ec487898b0bbe 0x28d45a384010d86) (w 0x26940288193064a 0x5ec0b7877306be 0x884111879d02be 0x6dc10e821f040e)) (q (w 0x60403a81f5015a 0x11c25d801501e6 0x12fc00b8023153a 0x1a7c2ff40ad8986) (w 0x12b205fc999081e 0x2d1c05f81851262 0x269402881930182 0x174299822d02f6))) (q (q (w 0x144e989d706be 0x14c42958c2f036e 0x11c0568c07162a 0x540c080f3006a) (w 0x5c03a84bf0986 0x11e0118a9d0976 0x1a642e881f310d5 0x2b630e88ad12ca)) (q (w 0x2fe624892f0309 0x177c23682bd12ed 0x8041af8579081a 0x262c299852b0a52) (w 0x105425d861d015a 0x1482060c4bf0986 0x20467585790402 0x8c02880c1017e)))) (q (q (q (w 0x130c25f8047082a 0x7ce4e9815e8183 0x12ec25f89a50181 0xbde17b83108183) (w 0x5d40cb861502f5 0x12ec07980c107cf 0x2a740f9801700ea 0x130c25f841505ee)) (q (w 0x2c52060c023008e 0x15e4100844b8a7e 0x11c06084ad8576 0x8e25f84c30046) (w 0x5420a84ad06f1 0x2fc46486dc808f 0x282c040809f117a 0x8342bc81a119d6))) (q (q (w 0x2694028844b0402 0xde40f982f707ce 0x3cc2138075082a 0x130c25f84bb008e) (w 0x16342c183f3002e 0x9fc45540c18046 0x100220ac21103e7 0x212413486a30c82)) (q (w 0x22f41f389a50326 0x15944e989d70622 0x7d45058643082a 0x301c24d85790922) (w 0x11c07984270b0a 0x5c26184bf0976 0x3040c0858307e6 0x9a603a80230b1a))))) (q (q (q (q (w 0x1c44568b47017d 0xd0c02881930cae 0x30bc01a822d07ce 0x275c10383790a56) (w 0x11c079856513a6 0x5c26184bf0976 0x3040c0858307e6 0x9a403a80230b1a)) (q (w 0x64c51a82d48687 0xd7c19289a500a2 0x1e740b7877302f6 0x88c10e82210886) (w 0x2c5451381b3040a 0x60413481b70686 0xfcc02380f30182 0x16142c1826d07be))) (q (q (w 0x12fc26180230b1a 0x8e00b80750976 0x11e35e82bd0b4d 0x269402888cb099d) (w 0x10b42c58a2718ae 0xeb4017848f01ee 0xd7448a80a9032e 0xec19d8b4d0a12)) (q (w 0x1c079833115a6 0x60425d801500ea 0x5c58a8211008e 0x1dcc2a185790a1a) (w 0x130c0118bfd0b36 0x2641a440c1897e 0x1e0c32a870d0392 0x162a0b7c7770cce)))) (q (q (q (w 0x11d20e4c3f30506 0x2d1c351802f0c82 0x2d3428481050152 0xec19d8427085a) (w 0x5bc06083311202 0x8440fa80470392 0x150c2bc8017162a 0x130c5fe859b0ee6)) (q (w 0x60425d8015097e 0x19f4305403b8046 0x2d1c1ac8051008f 0x14241888a371692) (w 0x2cac1ef84270856 0x1dcc2a1857900ea 0x8c2cd83310302 0x2c07984c317fa))) (q (q (w 0x7d425d8015002e 0x30625f803b041e 0x14245a3804706b1 0x130c1ef84270856) (w 0xaf44804047897e 0xc440bd8051008e 0x83c02d80c1006a 0x274c0c0807503ea)) (q (w 0x12ec00a800b01e6 0x15e400b803b0662 0x2ff42cd87730a86 0x11e01184bf0986) (w 0x109c215850905a9 0x2f94480826d07be 0x5ec4d28051057a 0x60403a8a450622)))))))) (q (q (q (q (q (q (q (w 0x5400580f313a6 0x15e400b83310976 0x2ff42cd87730a86 0xd7c01184bf0986) (w 0xec023853100ba 0x144623879280b7 0xba4247817506b2 0xeb41648581032e)) (q (w 0x10ac2848b47008a 0x60403a83df084e 0x5400580f313a6 0x5c198850f0976) (w 0x166c3b985430af2 0x8c25f84c317fa 0x16c023853106be 0x2422022c03b000a))) (q (q (w 0x2404569842f03d2 0x143c02d8119008a 0xec002800b0662 0x15e400b84bb002a) (w 0x2ff42cd87730a86 0xee25f84c30046 0x133c022c8c9017d 0x110c02789a500a2)) (q (w 0x1f40cb8081000e 0x2d341068243014e 0x2e340f183ad15a2 0x169c161854f05ee) (w 0x97c00b84bb06f2 0x150c2bc803b01e2 0x8c5fe859b0ee6 0x142023c4c3097e)))) (q (q (q (w 0x22f451b8105008a 0x68415d809f01e6 0x12ec00b8075057a 0xbdc28f8a53153a) (w 0x73c121808101e2 0x15e401d825f008e 0x2ff42cd87730a86 0x8e01184bf0986)) (q (w 0x6dc0f481f11371 0x23ac46388fc8077 0x93c473865711b6 0x26405c40458c62) (w 0xd41918045008f 0x2e140ef8181117a 0x1160dd81b7057a 0x20bc41b83691061))) (q (q (w 0x1e144098829104e 0x18c4432404f8132 0x1760938a1680b7 0x30621682af0b15) (w 0x130c01d81e90089 0xee01184bb097e 0x15242e983b30d81 0x196430b867712ca)) (q (w 0x127463583890cae 0x180c02782eb00b6 0xcf4039834d0646 0x1fb2022c3330366) (w 0x13f442988830002 0x16c11e849d0c72 0x5ec02783ad05d6 0x65c03d83230036))))) (q (q (q (q (w 0xcec01481750662 0x15cc01a80450886 0x12fc01180750986 0x5c07984bb0552) (w 0x601d8351153a 0x2f7c12180290365 0x183c21780010302 0x1a842c685c9057e)) (q (w 0x130c4cd85831202 0x8c00b84bb097e 0x9b402e803b153a 0x27441be4001856a) (w 0x6cc0af8081013e 0x12ec25f8bdf0486 0x55c3a6401b80ea 0x93c11e88c71346))) (q (q (w 0xc5c02d86570cb6 0x1dc0bd82eb0646 0xbc04080a9063e 0x1d425f84c30886) (w 0xbe25d8181006a 0x185c25a83b30c09 0x8f446089c70d7e 0x13c02d82eb049e)) (q (w 0x11603983230c06 0x1141be804f0811 0x60401a802f0366 0xd5407986a10036) (w 0x191c281835b064a 0x130c2e683fb057e 0x8c00b8075097e 0x109c01d8a9d0976)))) (q (q (q (w 0x17400082890856 0xd7446f401b856a 0x7c1ed81bf005f 0x68c04f82150442) (w 0x90c11f8bf306ea 0xb34289801517be 0x4213842b0036 0x1d425d84bf0986)) (q (w 0xec54e8023002e 0x52000c2b500ba 0x6e166897f17e6 0x87c110817b05e9) (w 0x90c11f815f0102 0x5d41b8404597be 0x12ec2618197168e 0x32fc3ab40f180ea))) (q (q (w 0xbac18b824d0cae 0xc7c0ba81350816 0x1a1c0cb8b47075a 0x1140c080350b4a) (w 0x1a8400d82bf01e6 0x12fc261800117fe 0x12ec011801700ea 0xad402e803b153a)) (q (w 0x2d1c0be831e8003 0x8941318181032e 0x12ec261825b044e 0xf845c0401b80ea) (w 0x2dd440e8c5516fa 0x3cc00d40458f42 0x6e25d825b002a 0xc7c4568a1d02f5)))))) (q (q (q (q (q (w 0xc8c18d804f0cae 0x12fc2618181006a 0xdf208cc4bb00ea 0x964040819702fa) (w 0x12ec0798119048a 0x894113824700ea 0x57a08cc01b043a 0x230c1eb405f80be)) (q (w 0x5ea093c5fd017e 0x49c0abc1790256 0x22f4040870100be 0x5415f824504b2) (w 0x89410e801b0232 0x41238045044e 0x5c03a84bb0986 0xec54e84bf0046))) (q (q (w 0x57c58f400180ba 0x1dc039807b032e 0x60608000808b 0x12fc26182f506f9) (w 0x7fc122405d8976 0x10b42c540c18d4e 0x19f459a41198566 0x91c5898c470636)) (q (w 0x7fc58782410bae 0x163425781d5033e 0x162c2c287d907be 0xec54e84c312e6) (w 0x12ec25f89a50002 0x8c02e808100a2 0x169a02ec001055a 0x68600b8127857e)))) (q (q (q (w 0x6840d1c2ad0b09 0x4e202ec00100ba 0x1fdc449813986ca 0x68641b877110ba) (w 0x5c09381a30001 0x5d402f89de824f 0x7fc0af41a382fa 0x7fe4ef824102f6)) (q (w 0x19543bf83350ef5 0x26c3c6895b0f16 0x9640ff409b8102 0x109c4cd41ff808a) (w 0x26c0ff42118c8e 0x1140ea81a3032e 0x16c127893a8347 0xbac0ffc323009e))) (q (q (w 0x110c07885a502f6 0x68c0c081d9006a 0x130c10887d9008a 0x12ec0118075097e) (w 0x17400081c50076 0x2a7400b812701e6 0x8b44bf81fe81e3 0x110c0bd82eb044a)) (q (w 0x68c0c081d9006a 0x181a022c1c5008a 0x20745c08c0b05e2 0x1143d0871d16ea) (w 0x49c07980f1117a 0x1d425d84c300ba 0x2a7425f8023002e 0x1132022c0010076))))) (q (q (q (q (w 0xd4191849f0ab6 0x88c10e81810ad6 0x67c61681d503ea 0x9fc0e2816b060a) (w 0x29240ec405d8fb2 0x171c02e8159046a 0x169c1ef81350fb2 0x285c23c858d09ee)) (q (w 0x46402286bd04fe 0x130c54e803b0002 0x8c00b84bb097e 0xee32f8b528003) (w 0x20442438a870ff5 0x1c0401d880b0ffe 0x2b4c1ae85030b7a 0x130c25d83db097e))) (q (q (w 0x7b4213835c8077 0xe6c198803b1202 0x91c113822907b6 0x130c60e8caf03ca) (w 0x277c0df80750976 0x9641ed802e808b 0x1760df82270452 0x19f42678af30d35)) (q (w 0x175c6238b130322 0xf6c05d89a5051a 0x88c110802f075a 0x6dc02e83a503ea) (w 0x6dc1c389df037e 0x1d425d84c30216 0x1a5c1f640bb897e 0x1a6434e894f1346)))) (q (q (q (w 0x133c5a98b4b0b5e 0x109c2e380ba81e3 0x16340038b2b07be 0xdd402283790b4e) (w 0x8401684c3000a 0x9c00b84bf0046 0x6dc00081d703b6 0x2d41a581ca8043)) (q (w 0x9e5a58b6b0b5e 0x684016c4870395 0x14d46898b4b0112 0x3040c04027804e) (w 0x2ee0408b47008b 0x9e5a685a5004d 0x3c4016c02d1501 0x12fc2618b4d004e))) (q (q (w 0xde42d380230976 0x9e28180170002 0x1c06f8aab0a2d 0x9c1ef858b1656) (w 0x41bc85a70986 0x31ac1694027802e 0x89410f83a50302 0x6dc03d817b05d6)) (q (w 0x269455b83ec81bf 0x65c0ba40df81be 0x2d4c2d280bb05ea 0x22fc4a7896501be) (w 0x16bc35186990d36 0x2b4c2288b4d09a2 0x1d425d84c30862 0x840df84bf0046))))))) (q (q (q (q (q (q (w 0x5c1bc85a70b1a 0x297c2c580d904da 0x2caa06fc0011656 0x104c21580a70016) (w 0x4bc0c583db06ba 0x17a078c4bb0986 0x18c1ba405f94be 0xf6c04f809a8217)) (q (w 0xc9403d80e70736 0x1d425d84bf0986 0x267c04f83da80f7 0x2cac215805d06ba) (w 0x3c40ba812d01da 0x6fc03a807b0662 0x42c02f8bb908a2 0x8425d80150182))) (q (q (w 0x171c26184bf0046 0x5c00083790b4e 0x311c33e849280bb 0x183c20c83d704da) (w 0x130c02e89a5051a 0x41bc858d097e 0x12ec00a80c10102 0x58202ec0230042)) (q (w 0x2b44b2869904e6 0x11203dc61d115a 0x1ec05f8081009e 0xa342eb8b130cfa) (w 0x2ec17a4045934a 0x12fc26180450b4a 0x163401080230976 0x5c00083790b4e)))) (q (q (q (w 0x1c00580a6808b 0x65c0ba80f3009f 0x5ec06c858a80f7 0x8fc04d821f07e6) (w 0x12ec12c8077013e 0x26e25f805f00ea 0x26c03d825b00b9 0x8406084bf00be)) (q (w 0x1d400b80450046 0x55a02ec4c30976 0x17411f821f0442 0x30402f809b00f6) (w 0x1d425d84bf0986 0x11400b80210046 0x3cc06c86b880bb 0xe1c0b1802680f7))) (q (q (w 0x102c2138225045a 0x2d340ba8a5f1656 0x1d425f84c3032e 0x41bc85a7036e) (w 0x17400a807b008a 0x113204dc0170976 0x2d345a980270766 0x2cac1ef8427070e)) (q (w 0x8c261813514be 0x542c681b7097e 0x169c2d284bb00ba 0x26c000801706f2) (w 0xe1c21380de815b 0x2d4c24e83b3004e 0x2b40bd82eb169a 0x1ec04d85a500ee))))) (q (q (q (q (w 0x11402e80150302 0x130c1bc858d0b4e 0x5c03a84bb097e 0x64a013c1b70002) (w 0x1d425d81970b8a 0x11600b807b004e 0xe6c38080370661 0x1cba01bc3ad0ada)) (q (w 0x61448989b7027a 0x26432086250476 0x133c3878b4b0d46 0x5bc5a68375006e) (w 0x7d410e82210406 0x6dc27482e70302 0xf5a01bc9a5037e 0x1a8c04c88bf062e))) (q (q (w 0x17610984cf1696 0x15b409f83b31695 0xe940c0805d075a 0xbac59482db0426) (w 0x100c4d28051006e 0x130c5c38a3d008a 0x12fc01180750976 0x9c0e481b70002)) (q (w 0x72a01bc01700f6 0x123c3c985af06ca 0x7f41224045897e 0x1760408b470302) (w 0x1da429a83650879 0x12ec24780450ec2 0x2642ec4045897e 0x2d202ec08100ba)))) (q (q (q (w 0xecc5a988ab0b4a 0x2d2c25d8b4d076a 0x1745a540778986 0x4d45b58077008a) (w 0x8c00b84c3006e 0xde01380210002 0xcc4017803b03d9 0xa41ed839b089e)) (q (w 0x96412d80a7003e 0xe941228247044e 0x2ee406881fd06ea 0x840138037002a) (w 0x12ec26181b7037e 0x12fc011801700ea 0xb0c11b401f8002 0x8600f80011156))) (q (q (w 0x27c33385b90eed 0x9e12e824317be 0x26e2014c2650f4d 0x125c5a98b9504ca) (w 0x1f6c04c8365090e 0x22ac25f87550f92 0xbe2d784c31696 0xd942df802916a5)) (q (w 0x1d9c429809901fa 0x2d2c2d7802f0b72 0x9c0c088ab0e1e 0x7c01082370392) (w 0x130c25f80230002 0x214c1a9888a8043 0x1f241a987da804f 0x2d45b580270b72)))))) (q (q (q (q (q (w 0x842d780279696 0x425f80230986 0x8600084bb169a 0x401081e3046d) (w 0x13fc5384021803e 0x2d2c2d781cb090e 0x12fc2618b531502 0x9a014c4bb169a)) (q (w 0x16bc11b87a704ca 0x130c25f84bb169a 0xde42c685a70052 0x8c000801f0042) (w 0x16444554001802e 0x86000801f86f2 0x153400d8a7912fd 0x400b8075036e))) (q (q (w 0x52c4bb401b953a 0x2bc09c85ea8047 0x2d1c47580b911b6 0xf7c213842b0a12) (w 0x16142c183310d42 0x152c0c082eb0bba 0x21400d81df149a 0x130c25f80170ae6)) (q (w 0x2b4423f40278002 0x28dc18f40298662 0x5403a84c3168e 0x9c16680290976) (w 0x60403d8a4d0a96 0x21400b81df002a 0x12fc26185730002 0x9e010801b0976)))) (q (q (q (w 0x3416681110569 0x7a4017c7d90d42 0x4042841b004e 0x6c26184bf0ae6) (w 0x282435040278042 0x9c4c3859104ce 0x5c03a80210036 0x12fc2b98001010a)) (q (w 0x93c277401b8986 0x23ac05c88db015e 0x602010c035114a 0x5ea013c0211782) (w 0x7dc0fc8099096e 0x2e446d80af049e 0xd417588a511d6 0x1a40fb88ea806f))) (q (q (w 0x77c12e819717c2 0x15541cc80370302 0x1d401382eb0bd2 0x130c2b98001010a) (w 0x6dc25d801b097e 0xaf400b82bb00f6 0x29e411686a0804f 0x2fa01bc9871992)) (q (w 0x90404083d71532 0x89410f8411051a 0x12fc26182eb061a 0x5a45f3403b8976) (w 0x215c42d8b6514e2 0x4ec4268855104a 0x188c4a0893511f2 0x18343fd4045951e))))) (q (q (q (q (w 0x202c40088090ffe 0x20405788eb008a 0x9040108180808b 0x5ec1be4021808a) (w 0x17a4117801700f6 0xdc017801b0076 0x4042802700ea 0x20420d84c30ae6)) (q (w 0x55a022c4bf00be 0x7dc1eb405d80ea 0x2bc475804500ba 0x8a4010808100be) (w 0xec2f48557045e 0x9c01b841b005e 0x173c00d8573010a 0x12fc25d80750002))) (q (q (w 0x90422c40218986 0x8a42ab84bb0042 0xbc00d803b0bd2 0x2140138075006e) (w 0x130c25f85730002 0x6e000801f0836 0x33aa00fc59b1549 0x189450840218102)) (q (w 0x13440c086a319d6 0x16ac1d988b3073a 0x23ac05c80af024a 0x9e45e88a500d2) (w 0x20404c8ceb0301 0x186c293402f816e 0x163c4cb403b93ba 0x195c34c85611606)))) (q (q (q (w 0xecc31088ad1346 0x11401088f8808b 0xbc21d803b0302 0x225c39283310682) (w 0x208443d885b101e 0x1dbc41a87f51112 0xaec45e80270f36 0x1dcc29985470af2)) (q (w 0x12ec26184bf003e 0x15fc22f8cea803f 0xaec5d4811708c6 0x87c1b785790362) (w 0x17a42f18529068e 0x7c192838b0a8a 0x1d425d88ab153a 0x15cc042801b002e))) (q (q (w 0x5e26184bf0002 0x5c14c82bd006d 0x404280750036 0x5e26184bf0ae6) (w 0x162401b84271415 0x404280750b22 0x6e26184bf0ae6 0x78c4e0401f9156)) (q (w 0x7e00b842d003e 0x6c00b8a171155 0x8d420b401f803e 0x54166402182b2) (w 0x31041498780804f 0x8a41d2402f8d42 0xc1c0fe827f0bd2 0x7c013802f0bc2))))))))) (q (q (q (q (q (q (q (q (w 0x404280170036 0x12fc26185730836 0x5f2000c0750976 0xfec22880f3032e) (w 0x19c1b983250656 0x89c271837b0042 0x130c60e81e504b2 0xa0c60f84bb097e)) (q (w 0x1d4000857d04fe 0xdca00bc1f305ce 0x8bc02c852d071a 0x5413f82c48037) (w 0x138a00bc0170976 0x460f8017040a 0x7e2718000802f 0x18a4010c0150589))) (q (q (w 0x5c1828b29003e 0x130c2be827f0baa 0x307c03a84bb097e 0x172421740178002) (w 0xcac2c3833d0b4e 0xdcc60783f3064a 0x269c11a8067034a 0x130c10282e3060a)) (q (w 0x2e1c03a85e1097e 0x138c0008c1f002e 0x111c54140178002 0x8b453c4027884e) (w 0x18143fd402f9992 0x1f8201bc75d106e 0x16c3b5403b85e6 0x2bbc21980b480b3)))) (q (q (q (w 0x17602c8b6b0396 0x17e37b87010be5 0x17402f808916d5 0xdec2f4835f006e) (w 0x91c12c8229044a 0x5400f8629074e 0x1d425d84bf0986 0x7e00b8001183e)) (q (w 0x170202ec62909c5 0x52c54080b5090e 0x123c5b58aef0396 0x12ec00b84bf169a) (w 0x1ee5b0871a80ef 0x1fec38a82f11161 0x26e3e285ff0fc2 0x1dc60f825900b9))) (q (q (w 0x17600084c3097e 0x72c57783351691 0x2d34540809b0132 0x130c02e818116d6) (w 0x12ec00f8017097e 0x1d401788aa803f 0x7e00f8001183e 0x19e202ec02f1179)) (q (w 0x2b941af87430912 0x11042d584e3114e 0x1de25d807500ba 0x19e427084570dc5) (w 0x1d2c2f48489044a 0x229c572854706be 0x174017807709c6 0x23ac26184bb00ea))))) (q (q (q (q (w 0x12fc4bb8075005e 0xbc0578075005e 0x22ec392405d80ea 0x17603a802f00ba) (w 0xcd41f082470871 0x1c4c38c87110e4e 0x1c1a03bc71b0e2a 0x264044818104b2)) (q (w 0x2fc41d9828e813f 0xf8404f8793075a 0x1bda04fc2470296 0xc8453d818104b2) (w 0x21ac56c8657115a 0x27e123814b013e 0xe9c12c8a7700bd 0x20044088181090e))) (q (q (w 0xdec1af809f019e 0x18c204fc519048e 0x60424383a714e2 0x2b606788011022) (w 0x10fc21d83830089 0x22b434c8be714e2 0x19945828238808b 0xe8c21f843b0a02)) (q (w 0x15b40c083ad09a2 0x11402d83a70a86 0xcd43cf887f1116 0xa5428c82170b1e) (w 0x188433d895f0296 0x22b432b8b030d32 0x21aa022c43911f2 0x1a6405680450a22)))) (q (q (q (w 0x27c21c88f9115a 0x17427180770836 0x11626184bf0976 0xbc402dc659062d) (w 0x209c41b87fb0076 0x130c25d805d008a 0x1fc43d786ea8077 0x133c53883ad076a)) (q (w 0x61468188c0808b 0x1894483809901f6 0x13ec12a8562815b 0x5fc58083a3035e) (w 0x96437540b781f6 0x61c22a80bb8872 0x170405d81848183 0x1fc41d980c1016e))) (q (q (w 0x2bf40568181074e 0x22fc31286771346 0x11435186990d3a 0x1fdc3ee87ed090e) (w 0x1f843bc87df0fd2 0x1dc10b803b0fce 0x12fc25d805d09c6 0xfe437a403b8986)) (q (w 0x29ec04c80458872 0x20942718a99030a 0x2b617884bf0986 0x18dc322827103f5) (w 0x3ec2f685f70bea 0x85c1238439030e 0x71c49d40b78a32 0x18dc322827103f6)))))) (q (q (q (q (q (w 0x2ee0c380fb0bee 0x11604c80890089 0x195c46780b70175 0xbc428c821715ae) (w 0x15241b58c68816f 0x1a3205dc93b0a02 0x1df45f380c1887e 0x213c40b878910ae)) (q (w 0x30426840cf904a 0x2ec123856d075a 0x33c1d385430302 0x195c32e8677126a) (w 0x2bec33a80b71606 0x13b4022818701f6 0xbc40568143028e 0x21743f287ff10a6))) (q (q (w 0x1e2440b884f104a 0xaa42b9803b109a 0x17427180770a32 0xee26184bf0976) (w 0x1d5c3ac89c50ee1 0xed43d786e0808b 0x14d402283ad10e6 0x138c01d875d0ec6)) (q (w 0x12fc02e84bb0986 0x9c1938a508077 0xa042c382bf0b4e 0xec08984c307e6) (w 0x460f8017003e 0x188c47c8976804f 0x20425f82bf151e 0x5427182010482)))) (q (q (q (w 0x460f801f0076 0x215a022c0170976 0x195c044884d18fa 0xc6402f835f013e) (w 0x91c1bd8259006e 0x138c1d3841b008a 0x5c00f803b002a 0x12fc0008c1f0976)) (q (w 0x203c01bc2f10986 0xafc3b7889f0fea 0x7c60f80170076 0xdc47540458002) (w 0x5c01d82bf00d2 0xde000801f183e 0x1b8202ec2590a75 0x17f43ac876b04ae))) (q (q (w 0x17c01b89e480bf 0x5427183a70e02 0x12ec00b801f0076 0x130c25f8001183e) (w 0x300c11f4045808a 0x22f4022825900ba 0x138c15f82010502 0x307c01d84bb002a)) (q (w 0x17e00b8001003e 0x1143b1803710d5 0x2ea401381a500ba 0x138c25d801500be) (w 0x307c00b801f0076 0x4ac05140278002 0x67c05380e9025a 0x8944ef890b0092))))) (q (q (q (q (w 0x56c2f48ba9056a 0x2b942a3857d0af6 0x138c0138a23114e 0x7c01d80150226) (w 0x12fc2618c1f002e 0x5e00080750976 0x17c415a84a9047d 0x97400081cf19d2)) (q (w 0x9740e8401f802e 0x149453c88aa804f 0x400f8075047e 0x78c00b825d0a76) (w 0x12945a54037802e 0x309405f88ad0d32 0x29a201dc9a50626 0x1f02022c20b0116))) (q (q (w 0x1c3c19a804b01fa 0x19845778a810396 0x113a024c4bf091e 0x62c06b810f00f2) (w 0xc445a68049007a 0x12fc261803b008a 0x6dc27880750976 0x401381b1003e)) (q (w 0xdc00b825d0a76 0x9c0408bae804f 0x7c5a9801704ba 0x9e00b825d0a76) (w 0x15b42b7852503cd 0xee2228396806f 0x9c04980291156 0x14ec000801f09e2)))) (q (q (q (w 0x7c5b5801704ba 0x7e00b825d0a76 0x29e401d8a0915a9 0x427880750b22) (w 0xa64558027802e 0x4d445f8b231619 0xcd42e086a315de 0x95c044848714ea)) (q (w 0x72c5a980b5169a 0xa45a48a811696 0x2dac25d84bf0986 0x7a44bd403d803e) (w 0x219432687e6808b 0x209c40088610dee 0x22ca024c763109a 0x30f4518888b004e))) (q (q (w 0x2e2025c14b0976 0x2bc40258837004e 0x30ea025c2570986 0x12c057405d836e) (w 0x229425f8977070a 0x23ac26184bb0aa2 0x114024805d00d2 0x12fc261803d0576)) (q (w 0x12ec00f8001002e 0x294c2928404803f 0x5c00f88ab04be 0x143414e403d8002) (w 0xf400b825f0002 0x74c2cb401f803e 0xc442928a010116 0x7c45d1856b0626))))))) (q (q (q (q (q (q (w 0xf600b81b70002 0x126382833503b9 0x2640248023145d 0x22f411980b911d6) (w 0x15ac2998525185a 0x1342011c0351746 0x22b404c86990092 0x12e48380b911d6)) (q (w 0x22ac01e81f10045 0x400b84bf0986 0x12ec00f80150302 0x5a011c01703d2) (w 0x3dc1ee403d83d2 0x282c1a6857b085e 0x2b442a08ad30662 0x2d2401e856f0ad6))) (q (q (w 0x60400084f116d6 0x5c01d850d003e 0x5c01182bd0046 0x7a40f8856e8047) (w 0x8e00b8023075a 0xee5a4824f16a5 0xf63ed8b610e4d 0x66a02ec07b0f95)) (q (w 0x1f2424388c10d46 0xec01e805d0a36 0x130c2478b6b1692 0x123a01dc4bb097e) (w 0xa401d8b6b0132 0x12ec00f80150302 0x13f444440298046 0x26432f8639073a)))) (q (q (q (w 0x2e445283b3049e 0x22f425d80350986 0x60425d80290046 0x9c0578027003e) (w 0x141415e876e804f 0x130c3b385230ed6 0x201dc4bb097e 0xf600b81b71876)) (q (w 0x12c05c83b31149 0x14b2025c035117a 0x12c522820f00ce 0x161c2d3832b0ab2) (w 0x130c07b842d0be2 0x9c01d81b7097e 0x7c0c084bb002a 0x8c014803d002e))) (q (q (w 0xa400b88d50002 0xe7424584ce8097 0x93c1d988c10d46 0x22f405c809900b2) (w 0xec01e804b04fe 0x8c0148035004e 0x12fc261801f0302 0x427180170976)) (q (w 0x403a8bc68003 0x415c8b4c802f 0x22aa00fc4bb0f52 0xb0445540238b2a) (w 0xfcc13d40278002 0x5fc23540298002 0x253c0e680bf07aa 0xc5c3e68657115a))))) (q (q (q (q (w 0x1442c383df053e 0x42ca8029004e 0x12fc4558017134a 0xee00082970976) (w 0x19f439882fd0fed 0xf413c87cc807b 0x5c25f803b05d6 0x445585950052)) (q (w 0xbec1ef84288053 0x1ffc38987331022 0x5c01485950f82 0x12fc01380511156) (w 0x16645e640178002 0xa614b8000804f 0x60201dc40b02ed 0xf61d48099154e))) (q (q (w 0x1a4c3e2814d0e29 0x2c640e5846b007a 0xb8c01686e707be 0x22ac16082e5026a) (w 0x9c0148b6b0602 0x400f801700ea 0xda016c4c3097e 0x2cec577403784c2)) (q (w 0x2d401b8b52807b 0x2bbc4ee818109c6 0x133c53883ad076a 0x1a4c4a786250d32) (w 0x31cc04d4037807a 0xf7c01b883711ba 0x2dac0de85850b0e 0x5c03a80270052)))) (q (q (q (w 0x130c25f8001003e 0x72c0008023005a 0x121c5404023897e 0x9c00f80230932) (w 0x5e03a8001002e 0xd405780470219 0x1a440fa81d50302 0x6f40dc84c3012e)) (q (w 0x71415c84bb0382 0x9d4216829f056a 0x5ca011c001002e 0x1a8c45f862515ae) (w 0x2122013c049099a 0x91c130831b126e 0x6045d481b50a76 0xadc47580270132))) (q (q (w 0x2e42c284e307e6 0x9d4151829f0bce 0x5c00082b900ea 0x9e26184bf003e) (w 0x122c2d581991205 0xa8c14f85e7004e 0x5c00082b900ea 0xae403484bf003e)) (q (w 0x8c013c001002e 0x8c01d80af032e 0xfcc15b84bb097e 0x5c14f82a10572) (w 0x24aa011c0750002 0x23ac08280690cfa 0x8c02887cd004e 0xae4151829f0bce)))))) (q (q (q (q (q (w 0x1d425f84c307e6 0x415b8275003e 0xa8c2c3401f802e 0x400b8275003e) (w 0x151c4d38baa8003 0x3940718922802f 0x13441d88c82803f 0xbbc2634023899a)) (q (w 0x12ec5ab40278e52 0x9445a380908053 0x33c461d8b5a805b 0x1f4a01ac4a30a8e) (w 0x1f5439786e90d12 0x12ec1bf403788b6 0x26b201dc2250452 0x2c423085030062))) (q (q (w 0x268c304867b16a2 0x1072018c257076e 0x123201ec4b90976 0x325c06180c50a9a) (w 0x1261508132808f 0x1db40fa83770a59 0x298416b826d06be 0x9c23683df07ca)) (q (w 0x1d6454b814105de 0x233c24087290eae 0x41c0c44027929e 0x31641b383610682) (w 0x1cc4206895d1676 0x1cfc39587410e6e 0x12ac24084b9097a 0x12ec1f5894f115a)))) (q (q (q (w 0x12ac25d89748097 0x89c0f4800e80a3 0x2f4061804915d2 0x2c840c1808101ee) (w 0x1674028800f827a 0x128c25584bb15ea 0xf426984d709aa 0x3c39c4059915a)) (q (w 0x12ac25d8059107e 0x134c26b84d50946 0x3e01488ad007a 0x89410e8c2d1361) (w 0x7a41fe403b8076 0x17606e87cc80b3 0x1ed202fc4bb1779 0x137c20c88e7183a))) (q (q (w 0x23ca03ac6b511ea 0x1ff42d9880d1756 0x1d245d583b880ef 0x1dc03a87390b66) (w 0x3164173873080eb 0x14b403a8135027a 0x11c051822105a2 0x2cc063807f06ae)) (q (w 0x12e425d84bd00ae 0x135425384ab0902 0x2a42023c08109ae 0xadc47d40578a6e) (w 0x1da03ac4bb0582 0xc6c5c08229044a 0x31412381e900ea 0x135c26a84bb008e))))) (q (q (q (q (w 0x17c0078657007a 0x2ba415b811c801f 0x7ac002800b001a 0x2f406181e9044e) (w 0x128c25584bb001e 0x134c26b84d5094e 0x161c57a400f8652 0x21e42d9883e808f)) (q (w 0x12ec007895d0b3a 0x6fc4d9826a801f 0x22404640758376 0xf412384bb092a) (w 0x29fa03dc2d1001e 0x1bb440583b71712 0x4f425d82d100f6 0x1a203dc03d001e))) (q (q (w 0x2240b880ab072a 0x12e425e86ed0ff6 0x1a64ae84ab0902 0x12407b88c30305) (w 0x60412f825b0196 0x1ec0348495168e 0x134c26b84bd027a 0x3c03a8247007a)) (q (w 0x3dc024407b89aa 0x12c22a803b00b2 0x135c25c88ad15ea 0x12ec39c803d09a6) (w 0x1b7c04484d500ea 0x12ac25e8737001e 0x12ac03d873311fe 0x195c598403b848e)))) (q (q (q (w 0x1d643948757004e 0x2df409082c68097 0x1740f48297055e 0x2c6a02cc1e91862) (w 0x1640248ae90cc6 0x1d7c02581e91862 0x12f412380750076 0x128c25584b90976)) (q (w 0xf426984d709aa 0x5b4172403b801e 0x12e09980490536 0xde01b8923058d) (w 0xdc15f8bdd0b41 0x245c100856d05a2 0x9040f187d90446 0x36c01e84d50486))) (q (q (w 0x128c15084ab01ea 0x14b40b8403792d2 0x1b0c200831b03ea 0x1354240856d05a2) (w 0x16625e8b470956 0x195c02c85db008d 0x2fc31088ad12be 0x12ac25c84bd168e)) (q (w 0xda02cc4bb07d6 0x1640c08241198e 0x3d406d800b018e 0x12ac25c84bd0542) (w 0x1efa01bc03d0946 0x16ec39787c10d6a 0x31c408f40598562 0x2cf4210846080bb)))))))) (q (q (q (w 0x1fec03487dd1016 0x2d1c02e88050dda 0x195c02c82430302 0x112431088ad0cf6) (w 0x15c01b813301ee 0x120425d84bd07d6 0xf426984d70946 0x17c01d84ab001e)) (q (w 0x19ec5c48548806f 0x2c844058621076e 0x1ccc37687fb00d2 0x2d1c25584bb100a) (w 0xff202bc4bd0302 0x15bc2a6828b03e2 0xb2c4f386fb0ada 0x1cba02cc1810636))) (q (w 0x42409a8af508f2 0x61c0c2873901ee 0x16432b88ad1642 0x12f40c08b4700ae) (w 0x12ac26a84b90976 0xaf 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1990871),(1,1982578),(4,1026919682631073927),(6,1026919682631073931),(7,9335065932719495192712),(8,6641602578039987363855),(10,15033811097),(11,9335174031210683383981),(13,71032435610612243782393997),(14,10552798666438119464979),(15,1139547611231117459),(16,1008906384170139816),(17,1010265462141132823407404638274),(19,8377261630768770717531242681262110),(20,1843230),(22,34230541838250091496258899264907108369),(23,1139547611231649965),(24,8620558934520489934484879507070990),(25,68917073743773313178738833),(26,5132066197314425093384837353128150),(27,76472860120856247097475208),(29,76472860120851299295150216),(30,1843290),(34,1058448729051619497),(35,134154512908375),(36,7969808679346279465096),(37,36724304908976092820105312054889595016),(39,113259563843727),(40,139103322218524),(41,9335110960471713652909),(42,76473745663674068514472104),(43,5132006769541602447103390049329183),(45,27917819964),(47,15100747806),(50,1094478076094898315),(53,9298280512273448853643),(54,1982678),(55,1121522216330772663),(56,53199119357152700186869899),(59,1139540462459650112),(66,9335083945472898482290),(69,1022419930287661190),(78,134156727894237),(80,1139547611097399503),(84,113261375783055),(95,10552519497145680912398),(99,995415378242396298),(100,2031858),(101,8412526041763293757582),(102,72846451628415734097707150),(105,517249969260297448407461202620828797698114),(106,127242468005662085500534803),(107,8117414157133615882380),(128,117659959230487),(129,2031845),(134,463043374289993495667569582094),(138,968374536809668746),(145,136905372598441),(152,16711860377),(155,16912449623),(167,98967590600819),(174,125903880405126),(178,57491443542417847953778846112267059206),(179,7896048723000072126550),(181,8412557569709195894923),(192,1425454),(202,16644980950),(206,96768432914478),(207,91819019944070),(214,95662813470735),(217,95117554827398),(218,99515601338502),(225,75264524660117217234837677),(230,10552519497145680912406),(240,9335079442970366541992),(268,74961665921321318558793817),(269,76472675437228434505547921),(282,119857237680263),(318,117657945956491),(322,950361788171845811),(323,16107069552),(328,68725584355386),(338,1058442131310518414),(341,1139514620849135674),(357,175926222905361),(360,1843278),(368,1139534414541709485),(374,68725584355357),(380,1089970077414260823),(394,226503757889584),(398,117660295028915),(411,71335294308877396354613386),(412,12027736550504451858438),(418,1585335794821455960),(423,1085492319867273425),(433,60154584807748857885839356254906302490),(448,1058470169796780186),(449,307042076882487431396084695084),(455,1135026967226802235),(467,8892389109301029232813),(476,136353804419100),(477,1012654900665982928595003195398),(479,73148867591322213893497014),(480,73450582465323217091780786),(481,121510397894811),(484,1026944424327389329),(485,16242098358),(486,1085492869623087313),(492,1080981022584717456),(497,626472621950030514498521211030),(501,14362820694),(504,1099011914909573335),(507,1585320400987488281),(509,1121530463741739208),(510,68916815340722098231640220),(511,9664389136),(512,11142914397690499817514),(515,981904030141407378),(519,8855419042361449373723),(524,4746623651378161906564458566901774),(526,14631485530),(527,436899746759057456),(530,1008892086827352125),(539,1117015867252736089),(540,8670762443290964123663),(553,1121521666642092236),(554,1288072926217814033),(568,8412557565311350792346),(571,712768),(572,1094477526070411414),(585,623995230086955389908492173326),(600,123314123386405014953541657),(613,8965964399369407094918),(625,1917155),(626,1982691),(627,9335142475223409205418),(629,13282196222757367775272),(636,8892393620597372199057),(643,1139543211641249949),(650,131957033337000),(654,1982689),(663,1753152),(670,138553096585402),(681,1139535512979595432),(683,130304208887976),(687,648574425461284886),(696,175933538312257),(711,1585320401255915597),(718,1139544311757283542),(721,626472622208496603462190375085),(730,1491059),(737,226503757881373),(752,1139531664554606765),(758,14351864145614343323654),(759,1982671),(760,1022435325195247754),(764,15089733908562725388294),(765,15089887040847405711394),(767,981897980947316763),(768,3547451),(777,3547417),(780,104576031436796394391986205),(781,3023135),(786,3547423),(787,1134992874514653270),(789,14499591248083033849922),(791,3187015),(794,73450582451812418142527634),(798,16644874454),(803,16711983320),(804,16913465468),(808,15033172055),(809,3350845),(810,80273610948638),(817,1026919682966642856),(824,2069018727022511956627962493747206),(827,3383631),(829,3481935),(835,9187564032779745624237),(840,8965964399369407144070),(856,16980476085),(858,175926223003677),(862,1099011914909311159),(865,131951059410991),(869,9298001285247925452954),(871,9335151509912937783469),(883,1121529911972421813),(887,3579078221848289452046),(900,7895909108658951888924),(922,73450656238788712510881960),(937,1139544862318100653),(953,8707921672962785788108),(954,16242032718),(959,80273610948672),(963,963869287847886934),(972,2914918868503522131982),(976,1135006073687965820),(978,9003105606939157643476),(987,963855542610223238),(995,5111773884190569820362239156502682),(998,8043627195683594010770),(1004,1026919682631073959),(1009,1695808),(1025,9298280510074224214140),(1037,238052656554043),(1038,981883686357368922),(1045,927840490828922958),(1054,1116976276310319127),(1101,942144),(1104,9298122867041077305433),(1108,2031830),(1110,3383583),(1115,16913186940),(1119,3547457),(1120,29058670640),(1123,3383599),(1126,684603224963620951),(1130,100617260703894),(1136,1058448728514674830),(1139,175929444278319),(1142,136354073329754),(1145,16643711040),(1148,1288079525166702606),(1149,16644751542),(1151,27649384496),(1157,1062978716488294539),(1158,1085496714558021771),(1163,139104596893867),(1167,76473450479742294387597524),(1169,1139547611231568050),(1170,1139543212648317130),(1171,2398346971950243561486),(1175,8043618171433854951451),(1177,138552827887740),(1178,3514721),(1184,3514703),(1191,3383643),(1192,2892123),(1196,119861130215514),(1198,1139536065151606984),(1200,16980418780),(1201,139104597278901),(1202,3416445),(1203,14315123807345938333762),(1204,16980418748),(1205,136353804664890),(1207,6936818045462169100422),(1209,16309330098),(1210,14362574876),(1212,824241204979908742),(1214,1062978718233223343),(1215,1117025214578163880),(1221,3416411),(1222,1139547611231748312),(1225,2951834874649078087694),(1226,292760366138703886),(1234,1135030266030686301),(1235,129206173802669),(1236,1135039063399211180),(1237,3383659),(1239,4543695556892443121413238981492870),(1241,16175112400),(1245,12550840474),(1248,1094477526070509718),(1261,76171182140359338062487722),(1263,103915594293390),(1264,842273747645841542),(1265,3579078226246335963158),(1268,14020088508102268911676),(1273,851282596235452572),(1279,824256600021844102),(1280,1094477526070542490),(1285,136905573990569),(1290,1288077324264357913),(1291,1094498968359362743),(1302,3579064711049407315990),(1303,3579064711049407315982),(1304,3579064710499651502097),(1310,130304678666394),(1312,1121529913046376658),(1313,13577312604388730871887),(1317,8966176069101918019757),(1322,8965959893570152480902),(1326,9003105611337204154580),(1330,563003285641371677),(1332,1094477525197996179),(1340,1139547611231781084),(1341,1288072926217846801),(1357,292766963208503318),(1364,136904567431383),(1367,544757697290793403921059741836),(1369,1139536064882999453),(1372,132506990485680),(1378,1032515441575152628214060523546),(1381,1139539910891774106),(1387,175930249584699),(1388,1441220604597854256),(1389,1139539913106481325),(1390,1139547609687875765),(1391,9335174031210750632114),(1393,842273747780214938),(1396,534854175943384603354314457224),(1398,797232803033186448),(1400,37782510941179012280967216),(1402,1982551),(1409,175926223003701),(1412,15033327712),(1413,942110),(1415,1085463729074946190),(1416,9298086822845727629327),(1419,3579064711052628934670),(1421,103366643761299),(1422,1139543210836074669),(1423,544755278406032920444406988938),(1424,1288079523287638030),(1442,16107880560),(1443,113259361722383),(1447,12322888959833724805134),(1450,4169401058206027431950),(1451,1753118),(1452,1876150),(1453,1753270),(1455,1585335794821431325),(1472,98967590600768),(1474,9298276039463032807607),(1475,102816283992218),(1476,117653046353984),(1480,6862977020473640075402),(1486,8892375604000980631728),(1490,12322906976431257542726),(1491,12322906976431257542670),(1493,1139547611231781052),(1497,1058470170803527855),(1498,1085496716369977517),(1499,1085496717980590253),(1502,14362550302),(1508,12765628834750780792858),(1520,626464157735231702525732356240),(1523,1585329197751664719),(1524,14362820666),(1525,563013731270271005),(1531,981899631557959818),(1535,16175112368),(1536,8707921672960638042284),(1539,9298240006267967209642),(1543,981870491076845706),(1544,1058442681200779430),(1550,846779546095444141),(1551,124806650757288),(1555,1012654900665982928595003260938),(1557,68915671624569631903293594),(1558,1094478076094898346),(1564,1022419931495760042),(1567,846779546028318867),(1568,1026919682631098536),(1571,981870484633411611),(1574,32342160285471893740576790),(1579,544755279439118145865691332752),(1580,85768014356507),(1586,98967590600806),(1594,1099011913835569335),(1602,14955417426364607916704153666395979791),(1609,14362787926),(1613,8966135553199758000274),(1615,1121528812326428817),(1625,9335146996967126040758),(1633,11584825526706189361181),(1636,1139547611231649980),(1650,1121513967241756758),(1651,10551929466763308425241),(1652,824254950418817166),(1653,100617059377294),(1656,76473745663672971553325268),(1660,9335110961021469434012),(1666,1139543211641364653),(1669,15369650290),(1672,104576695564622343550132250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2080810 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3dc02480111055 0x14409e8b210306 0x90c0f184bd115a 0x134c02b824103fa) (w 0xec02f803709ae 0x11c2008c03d001e 0x1264b4804b181e 0xbac14f83171701)) (q (w 0x82400886570092 0x90c12081e303fa 0xec02f803700ae 0x134c26b84a30972) (w 0x46255800f007a 0xafc15d863d0019 0x26545de400d856e 0x8a4112824700ee))) (q (q (w 0x184158800d047e 0x3dc012811d014e 0x204054804f15d2 0x12ec25e800f0022) (w 0x134c26b84a30956 0x1d5c01385c2801b 0x11aa007c7290eb2 0x22b44a781cd0846)) (q (w 0x12ec1f584810972 0xee2008c4ab18b2 0x12ec00886570d6a 0x247c3f840118956) (w 0x22431084190062 0x191c163402594f6 0x316439840278382 0x263447d4031827a)))) (q (q (q (w 0x7bc013895d06b6 0xfac57a84bb09a6 0x2572013c00d0976 0xfac25d8af50b3a) (w 0x4447940378976 0x12ac25d83eb001e 0x943754011897a 0xc400887e10fba)) (q (w 0xca41ad803f001e 0x12f401382bf006e 0x128c25584810972 0x3401e84d309aa) (w 0x20fa007c4bb07d6 0x7040df859d05f2 0x464ae81bb0976 0x960da81b307f9))) (q (q (w 0x30fc58d8aed00ad 0xfc01e83fd060e 0xca40218039004a 0x12ac006800f0022) (w 0xf0c02340278972 0x9dc64982e50546 0x940138303056e 0x3c25584b90976)) (q (w 0x4401c80430652 0xa5c3e64025801a 0x168c02b40278606 0xafc4b78c2d07c6) (w 0xc1c01c803f007a 0x12ac02184b907fa 0x4a400780110652 0x26341634031801a))))) (q (q (q (q (w 0xff4101803109ce 0x12e4012800b004e 0xca400784d30956 0x34008835b0086) (w 0x24ba006c4bb177a 0x2bd41f5400f988e 0x6c11840118976 0x151c565820500a6)) (q (w 0x6e18384b9097a 0xf04678827f11f5 0x12e4251851d060e 0x1cd400d84e30976) (w 0x12ec28e859d0972 0x25ac62688908037 0xfac2d688ed107a 0x942718cf0804b))) (q (q (w 0x34251848105a2 0xa400d84bb0a3a 0xc545c440258972 0x2fc3cc86c3115a) (w 0x242c03884390302 0xd7c063806305a2 0xbac4d389f3163a 0xa400d800f001a)) (q (w 0x167439a85470956 0x135c26a84b90976 0x36012851d097a 0x151c0068bab1151) (w 0x14742ce8735004a 0x282a006c4b90976 0x12ec454401b8b22 0x134c28e801b004b)))) (q (q (q (w 0xae40ca400d801a 0x9e00684bb0796 0x12ec006859914b9 0x1ac2018c4a30972) (w 0x12ec01888a9006a 0x36013800d0972 0x22a2013c5b70e3d 0x3414f830f005e)) (q (w 0x672018c0110976 0xca01ac0810132 0x332401240338792 0xc6008800d0062) (w 0x344b084530035 0x179c1538176806f 0x33a410d881d0616 0x60437a8081031e))) (q (q (w 0x1f246738455030e 0x12f409a85ff0296 0x12ec1f5800d0972 0xfac07f8a150062) (w 0x22a2014c0290976 0xbac18b40399992 0xa445686570072 0x341f5801108ee)) (q (w 0xfac2db871f0976 0x151401b40298976 0xa201cc00d14f2 0xa625d83eb0b76) (w 0xa601484bb17d1 0x5f45f080790065 0xa40c6800d12c2 0xcac52e40338062)))))) (q (q (q (q (q (w 0x179c2cf80328077 0x340de830b01de 0x2bd2019c0310052 0x9425d83eb1992) (w 0x6c02a403d801a 0xf41868011007f 0xa4019802508ba 0x4600689610062)) (q (w 0x78462082ab05c5 0x96167896107fa 0x2b744b0803f0a39 0xea014c00d0022) (w 0x324c57a80370072 0x12e425d85c9057a 0x12e456e80250052 0xd72012c011001a))) (q (q (w 0xf3c02080bd09b6 0x12ec01288a88053 0xc607b8a9a804b 0xa432b88c70801) (w 0xa625e81f1062e 0xb8425d8cb3077d 0xc1c2f48adb1a0a 0xc740088025001a)) (q (w 0x3400880250bc2 0x884616400d8976 0xa8c4b140118456 0x191c14f8054804b) (w 0x6e0178cc90036 0x1341f283e90ce1 0xe7c5e484690032 0xd9433b894f174e)))) (q (q (q (w 0x1f041db802c8033 0xb6376880b100e 0x1b2019c96103c1 0x130400384e30c6a) (w 0x28041828c0e806f 0x8140368a4b1382 0xaf400282b90012 0x1f641828a4a8073)) (q (w 0x1423c82b902b2 0x1b401582bd000e 0xdc454806f0072 0x22015c4c1097a) (w 0x140158b9100de 0x90c0f480a503aa 0xde15c80a503aa 0x28543904039802a))) (q (q (w 0x14f201dc76b081e 0x172c2b4403d8056 0x2401e80a10a9a 0x13044d982b9057a) (w 0xb2c1ff403d8986 0xf41e286a3117e 0x60401583eb0a5e 0xfe25e84c3006e)) (q (w 0xfc2688435004d 0xfac01e83ad0ca2 0x12f426180390056 0xfac01c88cc807b) (w 0x107201cc4bd0986 0xbc44583450982 0xe449a84cd0902 0x239c2db865d18ca))))) (q (q (q (q (w 0xf40158b4507d6 0x130c2f782bd0572 0x12f426180368057 0x130c2db883a806f) (w 0x60425e802b10c2 0x11e2015c7e3006e 0x285c64d80e501c2 0x276c295403984fe)) (q (w 0xfe0008002807b 0x30b2020c8cd10c1 0xeec25840438612 0x1262c983c8808f) (w 0x1c5a025c5b10e3d 0x12144b34027804e 0x25045a7404d8906 0x14e491800280a3))) (q (q (w 0x324c02bc4e30071 0x445b82ed07d6 0x12e420e800d0972 0x16600089750002) (w 0x1d7c3b082ed0ee1 0x3425c80010e52 0x9fc4dd86ca80bb 0x1860008b5a80bf)) (q (w 0x12e409a805f001d 0x3e030805d001a 0xbac4ef80810925 0x341058c2d1872) (w 0xe413f800f00b2 0x3e00080610972 0x3c15f87b714a9 0x22a429e805f046a)))) (q (q (q (w 0x3425c800100c2 0x8a460e80208003 0x3460f85530bca 0x191c02483fa801f) (w 0x32a010c3cf07a6 0x4c2024c25d04b2 0x191c1e640598976 0x1364010405d89b2)) (q (w 0x5e4103815e8043 0xcda02fc0d70462 0x292c02f822100e6 0x150c16281c30002) (w 0x135425e83d90ace 0x1734010805909ba 0x12e425d8a0b0e6a 0x145202fc4d90c8e))) (q (q (w 0x282c1aa805f079a 0x17e26c86470b9a 0x2fdc033807302f1 0x884117852c80c3) (w 0x12f40008061155e 0x18626e84d50972 0x1413e89ff16b5 0xf45fb890b0afa)) (q (w 0x8944d3822d043e 0x3425d84b900c2 0x164c02c805d097a 0x1f400580f2800b) (w 0xf6557839318ae 0x6040fa80290059 0x1f44708a6905a2 0x54419f8b9d0662))))))) (q (q (q (q (q (q (w 0x12f4003800b009e 0x324c0f1800103d2 0xd3c4d440078976 0xb7416f8c9b0a5a) (w 0x12e425e8bf7163e 0x137426a84bb001a 0x54c5ce87c68017 0x2a014c00d041e)) (q (w 0xbac15e800701e6 0x16401e83110052 0x1374000800d09aa 0x12e425d873503d2) (w 0x164c2e38021000a 0x1e26c864700be 0x2d1c2af80510c7d 0x25f40fa81810802))) (q (q (w 0xf1c1c882d10a5a 0xc440148bf7000e 0x324c080803d05d6 0x1cd40f482bd0002) (w 0x17c2c985c7000a 0x3425d84b9097a 0x191c26e84d5075a 0x16010805909b2)) (q (w 0x12ec39a82bd16b5 0x1e25c84d90c8e 0x12ec25c80570589 0x1c0db800500b2) (w 0x3425c853c800b 0x147425d8005000f 0x1415c8b5a800b 0x1625d88a90976)))) (q (q (q (w 0xa005c25b1821 0x164400140218b0e 0xb61f780028053 0xa01ec3f50005) (w 0x164c001404f84fe 0x15e140800280a3 0xa02cc57309c9 0x1e94001405d9382)) (q (w 0x1865c2800280bf 0xa031c3f10005 0x30b400140678d7a 0x1c663a800280d3) (w 0xa039c6e70005 0x15cc036407595be 0x1de2b980c880db 0xa03cc5730ee9))) (q (q (w 0x1a44001406580ca 0x1f6500800280f7 0xa03fc7350005 0x2740014089931a) (w 0x2465628002811b 0xa049c4790005 0x25cc00140978996 0x27652080028137)) (q (w 0xa017c02f0005 0x5c001401f803e 0x15602a8002802f 0xa008c0110005) (w 0x6c00140438086 0xe601c80028037 0x22a2000c0010005 0xd8a001c077007e))))) (q (q (q (q (w 0x2c843b3409f86ca 0x3429e40a18e86 0x142c1e884f88147 0x2945598506814b) (w 0x20fa052c54d037e 0x319408185b71552 0x2a62dd8786814f 0x6fc0dd81c1014d)) (q (w 0x18c05487ce814f 0x6ec27881c100ce 0x6ec0a781bf09ee 0x53a054c1c1037e) (w 0x2ae0e081bf0376 0x13c4055806716b1 0xa1468540ad89ee 0x18a057c1c10136))) (q (q (w 0x191c10c886f0b62 0x214449a84d10862 0x91c56c8af10cba 0x13c42b48bff075a) (w 0x2e0427a84f309ee 0x6ec3d080a710be 0x2b43f581c1037e 0x17c2618084815b)) (q (w 0x178c4b4830f0942 0x13c40e082cf0156 0x13d419781bf09ee 0x2a4259405f815a) (w 0x1fac4b4830912c2 0x29c197832d00be 0x109c037405f815a 0x40c68584f30112)))) (q (q (q (w 0x1be05580a7015e 0x6fc27a84f11801 0x20fc0318772810b 0x40c0ae85b7006e) (w 0x301c02b820d18ca 0x21405580af0136 0x13dc0dd84f10382 0x17c27a832d037e)) (q (w 0x206c36c403780de 0x18c428848713d2 0x13c463285b7107e 0x21d4053885f09ee) (w 0x1bc3d082f100be 0x6fc0e081bb1702 0x2ac01b88710fd6 0x13c40558066806f))) (q (q (w 0xde5ac803709ee 0xdc004405f8662 0x18e01b8c2a8013 0x332033c03702d5) (w 0xdc03f406f806e 0x21601b866280ff 0x12202ac03700a9 0xb404e4037806e)) (q (w 0x20542db8818805b 0x16c440c4049807e 0x26e1778cc28113 0xfa024c0890091) (w 0x612044c52f1136 0x309a04ec08f0292 0x22053c04901f2 0xfc26240a9857a)))))) (q (q (q (q (q (w 0x1742f888a88157 0x2a4004806103a6 0x1dfc01889788013 0x54c0a881350caa) (w 0xbac18083050012 0x260a980690086 0x48a018c03f0839 0xe45ad4005800a)) (q (w 0xfc00684e30a7a 0xe3c14881368087 0xc601f8031001a 0x3dc175824f124d) (w 0x235404b88450132 0x13c05480050302 0x324c3af87fd008a 0x6e401883eb1046))) (q (q (w 0x12f401f8043036e 0xc615c80a8800b 0x1ec180830500fd 0x1044204043807e) (w 0x2ed41d58b0e8083 0x82022c201074e 0x16402b805f00a2 0x7540cf897f1572)) (q (w 0x96c022836d08f6 0x24345da8bb70016 0x16d2005c543036e 0x88c0198077057a) (w 0xc2417385e905ca 0x214c24084871116 0x163c00c86988043 0x12c421f8021075e)))) (q (q (q (w 0x124429886d0f22 0xeb42b688848033 0x17e400c8b1716aa 0x5400983650e3e) (w 0xe040fe89e11106 0x19c0428a3d170e 0x1643c88c6500c6 0x124571886110a6)) (q (w 0x4c0fe81ac8027 0x2b8c15e8c6500c6 0x5240a287ed0e86 0x1d9c429814b027a) (w 0x1dc2da84bf0976 0xfa009c13500da 0x1ac4f04015850e 0x60c04e80a68033))) (q (q (w 0xce02485f88043 0x18aa022c04912cd 0x1242f640518092 0x17e024838280af) (w 0x3212030c04901a5 0x12425840638092 0x8e024802280cf 0x11a026c0490099)) (q (w 0x2403e40478092 0x1260b383ea8013 0x212a035c4bf116d 0xac588403f807e) (w 0x3dc45689ff030a 0x192418b8a9b0cae 0x4d40c08811009e 0x13c0de83050d96))))) (q (q (q (q (w 0xa7c401407b85d6 0x22da03dc07b0c92 0xaf43d08065022a 0x19603d86490572) (w 0xac25e8043135d 0x21c41b87070982 0x71408680810132 0x214008806500ba)) (q (w 0xae415f82bd0f42 0x1ec03481f50c92 0x46408804f0302 0x4d454d80ff007d) (w 0x7f4171807d05d6 0xafc15e87a10e4e 0x204402786490572 0x1a008c7710022))) (q (q (w 0x1b401c40078976 0xc4454403f89c6 0x1b40008009040a 0x1c25d84b9007e) (w 0x20c04783bc8013 0x13402880570d02 0x2aa01fc483090a 0x12ec26184bf1616)) (q (w 0x12fc03c80aa80bb 0x15a032c4bb0986 0x946324079828a 0x1dc3a18507193e) (w 0x12fc26180ab0b62 0x2ac2d8888b0976 0x1bf425d84bf0986 0xd142408489002a)))) (q (q (q (w 0x130c05585b1099a 0x592012c4bb097e 0x60c04a80f9007e 0x16c43c88013030a) (w 0x2540b2403f8762 0x253c01f4077830a 0x9435186990c4a 0x12fc26180ab075a)) (q (w 0x96032805d0976 0x2ac2d8801300c9 0xfe25d84bf0986 0x222a03dc5b10df9) (w 0x1bc05288831a22 0x1ec00182b918ca 0x20404c818119d6 0x19402e803f145e))) (q (q (w 0x12fc26180ab0b62 0x134434c894f0976 0x2ecc04d87ec807f 0x220c0c0857706be) (w 0x186404c846b08da 0x4c3a180a10912 0x5401f85b100b2 0x1a643128601129e)) (q (w 0x2ac01284d10d46 0x19402e84bf0986 0xb6200ac4bb0112 0x1fb444181f5013e) (w 0x277c60e82a5006a 0x6040408c65006e 0x60467582b90132 0x4c51780810132)))))))) (q (q (q (q (q (q (w 0x253c4d580030dfa 0xecc35186990c02 0x19402e801517ce 0x12fc26180ab0b62) (w 0x4c51840158976 0x16c4032805d002a 0x12ec25f84c30156 0x194c0d482fe802b)) (q (w 0x121c2428067008e 0x18bc022402581f6 0xe8c1d0833906c2 0x9426786990cee) (w 0x3ec18d831704a6 0x189404e88f9030e 0x1bbc21f843b117e 0x17c52140258766))) (q (q (w 0x23fc12a825309d6 0x119c3528185115a 0x163c2678051090e 0x1a8c35f83a1174e) (w 0x10fc21d80250cfe 0x17c2b040258766 0x230433f86bf174a 0x158c30d8182806b)) (q (w 0x29c01984eb028a 0xce401a81a70356 0x19c028862f0d4a 0x10ec2438485009a) (w 0x25404783b3087e 0xce1d9841f004a 0xd6267895102c9 0x9bc07580d50c3d)))) (q (q (q (w 0x15c2fd818307d2 0x12140268067008e 0x94c3c88013006a 0x23c04a803304aa) (w 0x16a42d883b3004a 0x24944414025887e 0xce02c88851116 0x11bc5d2803586be)) (q (w 0x1874310898b0cf6 0x11c02b818307d2 0x1342428487011e 0x1e201bc993087e) (w 0x18bc19c80370292 0xd201bc43f009a 0x188433d83a1174e 0xdc04a80fb030e))) (q (q (w 0x19404480250b62 0x12fc26180ab00ba 0x54243841b0976 0x130c05585b10f22) (w 0x1da01ac4bb097e 0x18944a787910026 0xd426786a30d32 0x2ac2d8806500ba)) (q (w 0x10fc25d84bf0986 0x1840194035802a 0x2f24236857506be 0x18744c5896508d6) (w 0x942d880130042 0x130c055805d0112 0x132420d84bb097e 0xebc033843f0876))))) (q (q (q (q (w 0x1e4400a8065006a 0x12fc26180ab0b62 0x130c05585b50976 0x16c442984bb097e) (w 0x12ec25f84c30156 0x130c05585b110da 0x12a009c4bb097e 0x12fc26180ab057e)) (q (w 0x16d400180130976 0x12ec26184bf0156 0x130c58480aa8027 0x4e00984bb097e) (w 0x1c5c00ac5b70081 0x155c03440218026 0xf0c03940258572 0x1794012800f1376))) (q (q (w 0x3e04680130aa6 0x33e200bc01709c5 0x4c1f58acb0092 0xce009806c804b) (w 0xbc007c029001d 0xfac15e82b90f0e 0x16a01ac0131926 0x10c38482fd0122)) (q (w 0x4d43fe84c50056 0xaf415c8787170e 0x22841f58c93009e 0x4c41c8437006a) (w 0x2faa01bc021086a 0x1c438486270b1a 0x228401b847d02aa 0x1ff43c38b87006a)))) (q (q (q (w 0xfac15c804f057a 0x4c21b84351926 0x20ea010c0330042 0x560098021002a) (w 0x2a6a007c00f0035 0x2e1c09a8155084a 0x1ac3b1804f1002 0x2402180008037)) (q (w 0x4c64983eb0043 0x1c00a40358972 0x1fc0458b86800f 0xae402780390002) (w 0x12e400280130012 0x4c14889328003 0x12e40028035001a 0x4c4ac8001059e))) (q (q (w 0xc00380010972 0x8a000c033002a 0x195c34c8b030bf6 0x249c45682490496) (w 0xbc407f809919ce 0x1e5328738800b 0x20ec00c8b870092 0xc00084bd0056)) (q (w 0x4c42583eb1926 0xac02187388013 0xd441d84c513c6 0xc0008839057a) (w 0x3600983eb1926 0x1b3c04980310235 0x14c03a847d007a 0xfac02780030052)))))) (q (q (q (q (q (w 0xa00ac0131926 0x660098c9319ca 0x645c38155000d 0x12e441d80150022) (w 0xfac0278001001a 0x138a006c0131926 0x13140158009004a 0x339415e80350072)) (q (w 0x4c649800307d6 0x55400380108013 0xd441d8009002a 0x3407b8093057a) (w 0x4c64983eb0ffa 0x1e01980030002 0xea004c2b90005 0x2043a982410ae2))) (q (q (w 0xc6c0c382eb048e 0x245c45f8625062e 0x1a8c2668860801b 0xa40178481001a) (w 0x1fc29e80030002 0x3fc00980890012 0xcc15e80070b6e 0x3600980a30006)) (q (w 0x3c029801f080d 0x1334426400f8026 0x3c00889a50522 0x4d450a88ad0d32) (w 0xac03f8043170e 0x1c00084c50012 0x13c1678003057a 0x840198013001a)))) (q (q (q (w 0xcc00182bd001a 0xc15c80548013 0x3e15e8002801b 0xbc23980170119) (w 0xc014800f001a 0xc15c8c64801b 0x1f843bc80628023 0x184c56b8187003a)) (q (w 0x28b435188bf0c4a 0x5653280ff07ee 0x541d6802d0d0d 0xcc005825b09c6) (w 0x140c0800308ca 0x130441687910fda 0x12e4430800710da 0xecc00a40058002))) (q (q (w 0x21844168005168a 0x4009800f0022 0x12e404484c108ca 0x1c2db800d00d6) (w 0x42002c0090066 0x2e2db8003057a 0x22b434c8b5f12e9 0x2e1c09a8155142a)) (q (w 0x14027800b0036 0x2425c800d00d6 0x3fc01980010026 0x2d5c0098b5b000e) (w 0x4c01340018026 0xafc00140018002 0x98b5b0002 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h16 h59 h79 h92 h95 h96 h97 h111 h115 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2080810 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4070 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1053,(R u34 Z2131 34),Z3339⟩,⟨⟨Z300,Z4152,Z300,Z300⟩,Z1277,Z2329,Z3690⟩,⟨Z522,Z1532,(R u59 Z2614 59),Z3914⟩,⟨(R (R Z746 u16 16) u47 47),(R u34 Z1918 34),Z2958,Z3993⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4099,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1108 82),(R u59 Z2184 59),Z3464⟩,⟨Z336,(R u92 (R u82 Z1328 82) 92),Z2365,Z3763⟩,⟨(R (R Z588 u16 16) u28 28),(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),Z3936⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1982 u47 47) u55 55),Z3013,Z4016⟩⟩,⟨⟨⟨Z186,(R Z4118 u115 115),Z186,Z186⟩,(R (R Z1179 u95 95) u119 119),Z2242,Z3543⟩,⟨Z403,(R u92 Z1436 92),(R u127 (R u111 Z2422 111) 127),Z3848⟩,⟨Z628,Z1799,Z2782,Z3954⟩,⟨(R u82 Z914 82),Z2043,(R u59 Z3074 59),(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4135 u115 115),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1218,Z2271,Z3620⟩,⟨(R u65 Z447 65),(R Z1494 u95 95),Z2488,(R Z3897 u79 79)⟩,⟨Z671,Z1854,(R (R Z2883 u55 55) u64 64),(R Z3971 u79 79)⟩,⟨(R u82 Z997 82),Z2065,Z3223,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4074 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1063,(R u98 Z2148 98),Z3395⟩,⟨⟨Z309,(R Z4156 u115 115),Z309,Z309⟩,Z1286,Z2333,Z3729⟩,⟨Z531,Z1536,Z2671,Z3918⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1936 98),(R Z2962 u123 123),Z3997⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4106,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1115 82),(R u111 Z2203 111),Z3489⟩,⟨(R Z350 u79 79),Z1341,Z2370,Z3803⟩,⟨(R u92 Z599 92),(R u98 Z1737 98),(R (R Z2747 u119 119) u125 125),(R Z3940 u79 79)⟩,⟨(R u18 Z887 18),Z1988,(R u63 (R u59 Z3019 59) 63),Z4022⟩⟩,⟨⟨⟨Z194,Z4122,Z194,Z194⟩,Z1184,Z2255,Z3589⟩,⟨(R u1 Z408 1),(R (R u92 Z1443 92) u96 96),Z2446,Z3857⟩,⟨Z633,(R u34 Z1813 34),Z2789,Z3958⟩,⟨Z935,Z2052,(R u92 Z3113 92),Z4040⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4139,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1230 u96 96),(R (R Z2297 u47 47) u61 61),Z3637⟩,⟨Z455,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3901⟩,⟨Z700,Z1874,(R (R Z2906 u119 119) u128 128),(R Z3976 u79 79)⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2083,(R (R Z3227 u125 125) u128 128),Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4078 u96 96),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1070,(R u98 Z2157 98),Z3434⟩,⟨⟨Z316,Z4160,Z316,Z316⟩,(R u18 Z1305 18),Z2342,Z3739⟩,⟨Z546,(R Z1548 u96 96),Z2693,Z3924⟩,⟨Z821,(R u98 Z1943 98),Z2992,(R Z4005 u115 115)⟩⟩,⟨⟨⟨Z141,Z4110,Z141,Z141⟩,Z1126,Z2223,Z3496⟩,⟨(R Z378 u16 16),(R u92 Z1375 92),Z2376,Z3816⟩,⟨(R u92 Z610 92),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2752 u119 119) u125 125),Z3945⟩,⟨(R u82 Z901 82),Z2016,(R u63 (R u59 Z3029 59) 63),Z4027⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4126,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1192,Z2259,Z3602⟩,⟨(R u1 Z424 1),Z1455,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3873⟩,⟨Z650,(R u98 Z1829 98),Z2799,(R Z3962 u79 79)⟩,⟨Z949,Z2056,(R (R Z3198 u61 61) u64 64),(R Z4044 u115 115)⟩⟩,⟨⟨⟨Z276,Z4144,Z276,Z276⟩,Z1259,(R u111 Z2303 111),Z3651⟩,⟨(R Z506 u66 66),Z1504,(R u98 (R u82 Z2577 82) 98),Z3906⟩,⟨Z713,Z1892,(R Z2911 u128 128),(R Z3980 u79 79)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2102,Z3319,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4091 u115 115),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1087 18),Z2166,Z3456⟩,⟨⟨Z320,Z4164,Z320,Z320⟩,(R u82 Z1319 82),Z2354,Z3758⟩,⟨(R Z559 u79 79),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2700,Z3930⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1950 98),Z2998,Z4012⟩⟩,⟨⟨⟨Z176,Z4114,Z176,Z176⟩,(R (R Z1154 u31 31) u55 55),Z2235,Z3536⟩,⟨Z394,(R u92 Z1424 92),(R u127 (R u111 Z2411 111) 127),Z3829⟩,⟨Z620,Z1770,Z2776,Z3950⟩,⟨(R u82 Z907 82),Z2028,(R u63 (R u59 Z3036 59) 63),Z4031⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4130,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1211,Z2266,Z3615⟩,⟨(R u65 Z440 65),(R (R Z1473 u31 31) u61 61),(R u111 Z2466 111),Z3879⟩,⟨(R Z666 u79 79),(R u98 Z1839 98),Z2805,(R (R Z3966 u79 79) u96 96)⟩,⟨(R Z966 u115 115),Z2060,(R Z3202 u61 61),Z4048⟩⟩,⟨⟨⟨Z288,Z4148,Z288,Z288⟩,Z1268,Z2309,Z3682⟩,⟨Z513,Z1513,(R u59 Z2596 59),Z3910⟩,⟨Z721,(R u34 Z1910 34),Z2932,Z3985⟩,⟨Z1038,Z2117,Z3327,(R Z4065 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4071 u96 96),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1057,(R u34 Z2132 34),Z3341⟩,⟨⟨Z302,(R Z4153 u115 115),Z302,Z302⟩,Z1280,Z2330,Z3697⟩,⟨Z524,Z1533,Z2647,Z3915⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125),Z3994⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4103,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1109 82),(R u59 Z2186 59),Z3465⟩,⟨Z342,(R u92 (R u82 Z1329 82) 92),Z2367,Z3764⟩,⟨(R (R Z591 u16 16) u28 28),(R u34 (R Z1729 u2 2) 34),(R (R Z2726 u55 55) u61 61),Z3937⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1983 u47 47) u55 55),Z3015,Z4017⟩⟩,⟨⟨⟨Z187,Z4119,Z187,Z187⟩,(R (R Z1180 u95 95) u119 119),Z2247,Z3553⟩,⟨Z404,(R u92 Z1440 92),(R u127 (R u111 Z2425 111) 127),Z3849⟩,⟨Z630,(R u34 Z1801 34),Z2783,(R Z3955 u115 115)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2045,(R u59 Z3079 59),Z4036⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4136,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1224,Z2275,Z3632⟩,⟨(R u65 Z449 65),(R (R Z1495 u95 95) u125 125),(R (R Z2537 u97 97) u115 115),Z3898⟩,⟨Z681,Z1855,(R (R Z2884 u55 55) u64 64),(R Z3972 u79 79)⟩,⟨(R u92 (R u82 Z998 82) 92),Z2070,(R (R Z3224 u125 125) u128 128),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4075 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1064,(R u98 Z2151 98),Z3397⟩,⟨⟨Z310,(R Z4157 u115 115),Z310,Z310⟩,Z1288,Z2335,Z3733⟩,⟨Z536,Z1545,Z2690,(R Z3919 u79 79)⟩,⟨Z814,(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125),Z3998⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4107,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1119 82),(R u111 Z2207 111),Z3491⟩,⟨(R Z351 u79 79),(R u59 Z1361 59),Z2371,Z3806⟩,⟨(R u92 Z603 92),(R u98 Z1739 98),(R (R Z2748 u119 119) u125 125),Z3941⟩,⟨(R u18 Z890 18),(R u111 Z1999 111),(R u63 (R u59 Z3023 59) 63),Z4023⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4123,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1187,Z2256,Z3591⟩,⟨(R u1 Z411 1),(R (R u92 Z1445 92) u96 96),(R (R Z2456 u47 47) u64 64),Z3861⟩,⟨Z634,(R u34 Z1814 34),Z2793,Z3959⟩,⟨Z936,Z2053,(R u92 Z3117 92),Z4041⟩⟩,⟨⟨⟨Z244,Z4140,Z244,Z244⟩,(R Z1234 u96 96),(R (R Z2299 u47 47) u61 61),Z3639⟩,⟨Z462,Z1500,(R u34 (R u18 Z2557 18) 34),Z3902⟩,⟨Z701,Z1877,(R (R Z2907 u119 119) u128 128),(R Z3977 u79 79)⟩,⟨(R u82 Z1008 82),Z2088,(R Z3229 u128 128),Z4058⟩⟩⟩,⟨⟨⟨⟨Z88,Z4079,Z88,Z88⟩,Z1072,(R u98 Z2160 98),Z3439⟩,⟨⟨Z317,Z4161,Z317,Z317⟩,(R u18 Z1306 18),Z2343,Z3741⟩,⟨Z548,(R Z1552 u96 96),(R Z2695 u115 115),(R Z3925 u96 96)⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1944 98),Z2994,(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4111,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1129,Z2229,Z3498⟩,⟨Z382,Z1381,Z2377,Z3817⟩,⟨Z613,Z1746,Z2753,(R Z3946 u96 96)⟩,⟨(R u82 Z902 82),Z2019,(R u63 (R u59 Z3030 59) 63),(R Z4028 u115 115)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4127 u115 115),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1197,Z2261,Z3604⟩,⟨(R u1 Z426 1),(R (R Z1469 u31 31) u61 61),(R u111 Z2462 111),Z3874⟩,⟨Z652,(R u98 Z1836 98),Z2800,(R Z3963 u79 79)⟩,⟨Z951,Z2057,(R (R Z3199 u61 61) u64 64),Z4045⟩⟩,⟨⟨⟨Z281,Z4145,Z281,Z281⟩,Z1262,(R u111 Z2304 111),Z3661⟩,⟨(R Z509 u66 66),Z1507,(R u98 (R u82 Z2583 82) 98),Z3907⟩,⟨Z718,(R Z1900 u97 97),Z2912,Z3982⟩,⟨(R u82 Z1012 82),Z2106,Z3321,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4093,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1094 18),Z2170,Z3460⟩,⟨⟨Z329,Z4165,Z329,Z329⟩,(R u82 Z1322 82),Z2358,Z3759⟩,⟨(R Z560 u79 79),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),Z2710,Z3931⟩,⟨(R u18 (R u1 Z836 1) 18),Z1955,Z3003,Z4013⟩⟩,⟨⟨⟨Z177,Z4115,Z177,Z177⟩,(R (R Z1155 u31 31) u55 55),Z2236,Z3538⟩,⟨Z400,(R u92 Z1428 92),(R u127 (R u111 Z2414 111) 127),Z3830⟩,⟨Z621,Z1781,Z2778,Z3951⟩,⟨(R u82 Z909 82),Z2031,(R u63 (R u59 Z3037 59) 63),Z4032⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4131,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1212,Z2267,Z3617⟩,⟨(R u65 Z441 65),Z1478,(R u111 Z2468 111),Z3881⟩,⟨(R Z667 u79 79),(R u98 Z1841 98),Z2859,(R Z3967 u79 79)⟩,⟨(R Z967 u115 115),Z2061,Z3220,Z4049⟩⟩,⟨⟨⟨Z293,Z4149,Z293,Z293⟩,Z1271,(R u111 Z2313 111),Z3684⟩,⟨Z517,Z1515,(R u59 Z2602 59),Z3911⟩,⟨Z722,(R u34 Z1911 34),Z2946,Z3986⟩,⟨Z1046,(R u34 Z2119 34),Z3328,(R Z4067 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4072 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1058,(R u34 Z2137 34),Z3351⟩,⟨⟨Z307,(R Z4154 u115 115),Z307,Z307⟩,Z1282,Z2331,Z3725⟩,⟨Z529,Z1534,Z2652,Z3916⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 Z1923 34),(R (R Z2960 u123 123) u125 125),Z3995⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4104,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1113 82),(R u59 Z2190 59),Z3467⟩,⟨Z345,(R u82 Z1332 82),Z2368,Z3794⟩,⟨Z596,(R u98 Z1735 98),Z2733,Z3938⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1984 u47 47) u55 55),Z3016,Z4018⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4120,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1181 u95 95) u119 119),Z2252,Z3560⟩,⟨Z405,(R (R u92 Z1441 92) u96 96),(R u111 (R Z2430 u79 79) 111),Z3854⟩,⟨Z631,(R u34 Z1803 34),Z2787,Z3956⟩,⟨Z917,Z2047,Z3111,Z4038⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4137,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1227,Z2276,Z3633⟩,⟨(R u65 Z450 65),(R (R Z1496 u95 95) u125 125),(R (R Z2538 u97 97) u115 115),Z3899⟩,⟨(R Z694 u16 16),Z1866,Z2897,(R Z3974 u79 79)⟩,⟨(R u82 Z999 82),Z2076,(R (R Z3225 u125 125) u128 128),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4076 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1065,(R u98 Z2152 98),Z3405⟩,⟨⟨Z314,Z4158,Z314,Z314⟩,(R u18 Z1293 18),Z2339,Z3735⟩,⟨Z541,Z1546,Z2691,Z3921⟩,⟨Z816,(R u98 Z1938 98),Z2965,Z4000⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4108 u115 115),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1120 82),(R u111 Z2209 111),Z3493⟩,⟨(R Z352 u79 79),(R u92 Z1369 92),Z2374,Z3808⟩,⟨(R u92 Z605 92),(R u98 Z1740 98),(R (R Z2750 u119 119) u125 125),Z3943⟩,⟨(R u18 Z894 18),Z2011,(R u63 (R u59 Z3024 59) 63),Z4024⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4124,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1190,Z2257,Z3595⟩,⟨(R u1 Z417 1),(R (R u92 Z1446 92) u96 96),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3866⟩,⟨Z639,(R u98 Z1826 98),Z2794,Z3960⟩,⟨Z941,Z2054,(R (R Z3118 u123 123) u128 128),Z4042⟩⟩,⟨⟨⟨Z247,(R Z4141 u115 115),Z247,Z247⟩,Z1235,(R (R Z2300 u47 47) u61 61),Z3641⟩,⟨Z486,Z1501,(R u34 (R u18 Z2560 18) 34),(R Z3903 u96 96)⟩,⟨Z704,Z1886,(R (R Z2909 u119 119) u128 128),(R Z3978 u79 79)⟩,⟨(R u82 Z1009 82),Z2093,Z3317,(R Z4059 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4081,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1074,(R u98 Z2161 98),Z3445⟩,⟨⟨Z318,Z4162,Z318,Z318⟩,(R u18 Z1308 18),Z2344,Z3745⟩,⟨Z554,(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z2696 u115 115),Z3928⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1948 98),Z2995,Z4009⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4112,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1132,Z2230,Z3500⟩,⟨Z388,(R (R Z1393 u95 95) u123 123),Z2378,Z3823⟩,⟨Z618,Z1752,Z2755,Z3947⟩,⟨(R u82 Z903 82),Z2020,(R u63 (R u59 Z3031 59) 63),Z4029⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4128,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1200,Z2262,Z3613⟩,⟨Z429,(R (R Z1470 u31 31) u61 61),(R u111 Z2463 111),Z3875⟩,⟨Z654,(R u98 Z1837 98),Z2802,(R Z3964 u79 79)⟩,⟨Z960,Z2058,(R (R Z3200 u61 61) u64 64),Z4046⟩⟩,⟨⟨⟨Z283,Z4146,Z283,Z283⟩,Z1265,(R u111 Z2306 111),Z3670⟩,⟨(R Z510 u66 66),Z1510,(R u98 (R u82 Z2586 82) 98),Z3908⟩,⟨Z719,(R Z1904 u97 97),(R u59 Z2915 59),Z3983⟩,⟨Z1023,Z2109,Z3323,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4095,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1103 82),(R u59 Z2173 59),Z3462⟩,⟨⟨Z330,Z4166,Z330,Z330⟩,(R u82 Z1323 82),Z2361,Z3761⟩,⟨(R Z564 u79 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),Z3933⟩,⟨(R u18 (R u1 Z838 1) 18),Z1962,Z3004,Z4014⟩⟩,⟨⟨⟨Z184,Z4116,Z184,Z184⟩,(R Z1176 u95 95),Z2240,Z3540⟩,⟨Z401,(R u92 Z1429 92),(R u127 (R u111 Z2416 111) 127),Z3831⟩,⟨Z622,(R (R Z1795 u97 97) u115 115),Z2779,Z3952⟩,⟨(R u82 Z910 82),Z2034,(R u59 Z3042 59),Z4033⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4132,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1214,Z2268,Z3618⟩,⟨(R u65 Z443 65),Z1479,(R u111 Z2470 111),Z3895⟩,⟨(R Z668 u79 79),Z1850,(R (R Z2880 u55 55) u64 64),(R Z3969 u79 79)⟩,⟨Z970,Z2062,Z3221,(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4150,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1273,(R u111 Z2315 111),Z3686⟩,⟨Z518,Z1516,(R u59 Z2603 59),(R Z3912 u115 115)⟩,⟨Z723,(R u34 Z1916 34),Z2947,(R Z3987 u96 96)⟩,⟨Z1051,(R u34 Z2125 34),Z3335,(R Z4068 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4073 u96 96) u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1059,(R u98 Z2145 98),Z3359⟩,⟨⟨Z308,(R Z4155 u115 115),Z308,Z308⟩,Z1285,Z2332,Z3726⟩,⟨Z530,Z1535,Z2653,Z3917⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125),Z3996⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4105,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1114 82),(R u111 Z2197 111),Z3488⟩,⟨(R Z348 u79 79),(R u82 Z1334 82),Z2369,Z3801⟩,⟨(R u92 Z597 92),(R u98 Z1736 98),Z2736,Z3939⟩,⟨(R u18 Z886 18),(R u111 Z1986 111),Z3017,(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4121,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1182,Z2253,Z3561⟩,⟨Z406,(R (R u92 Z1442 92) u96 96),Z2435,Z3855⟩,⟨Z632,(R u34 Z1810 34),Z2788,Z3957⟩,⟨Z924,Z2051,(R u92 Z3112 92),Z4039⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4138,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1229 u96 96),Z2285,Z3635⟩,⟨(R u65 Z452 65),(R (R Z1497 u95 95) u125 125),(R Z2539 u97 97),Z3900⟩,⟨(R Z695 u16 16),Z1867,Z2904,(R (R Z3975 u79 79) u115 115)⟩,⟨(R u82 Z1000 82),Z2077,(R (R Z3226 u125 125) u128 128),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4077 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1069,(R u98 Z2154 98),Z3427⟩,⟨⟨Z315,Z4159,Z315,Z315⟩,(R u18 Z1297 18),Z2341,Z3738⟩,⟨Z542,(R Z1547 u96 96),Z2692,Z3923⟩,⟨Z818,(R u98 Z1942 98),Z2989,Z4004⟩⟩,⟨⟨⟨Z139,Z4109,Z139,Z139⟩,(R u82 Z1121 82),(R Z2220 u123 123),Z3495⟩,⟨(R Z377 u16 16),(R u92 Z1370 92),Z2375,Z3813⟩,⟨(R u92 Z608 92),(R u98 Z1742 98),(R Z2751 u125 125),Z3944⟩,⟨(R u18 (R Z900 u2 2) 18),Z2013,(R u63 (R u59 Z3025 59) 63),Z4025⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4125,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1191,Z2258,Z3596⟩,⟨(R u1 Z420 1),Z1447,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3868⟩,⟨Z643,(R u98 Z1828 98),Z2795,(R Z3961 u79 79)⟩,⟨Z948,Z2055,Z3177,Z4043⟩⟩,⟨⟨⟨Z275,(R Z4142 u115 115),Z275,Z275⟩,Z1245,(R (R Z2302 u47 47) u61 61),Z3642⟩,⟨Z497,Z1503,(R u34 (R u18 Z2561 18) 34),Z3904⟩,⟨Z707,Z1888,(R (R Z2910 u119 119) u128 128),(R Z3979 u79 79)⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2096,Z3318,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4083,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1076,(R u98 Z2163 98),Z3452⟩,⟨⟨Z319,Z4163,Z319,Z319⟩,(R u92 (R u82 Z1316 82) 92),Z2345,Z3756⟩,⟨Z558,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R Z2697 u115 115),Z3929⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1949 98),Z2997,Z4011⟩⟩,⟨⟨⟨Z174,Z4113,Z174,Z174⟩,(R (R Z1153 u31 31) u55 55),Z2233,Z3524⟩,⟨Z389,(R u92 Z1423 92),Z2379,Z3826⟩,⟨Z619,Z1763,Z2761,Z3949⟩,⟨(R u82 Z906 82),Z2021,(R u63 (R u59 Z3035 59) 63),Z4030⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4129,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1202,Z2265,Z3614⟩,⟨(R u65 Z437 65),(R (R Z1471 u31 31) u61 61),(R u111 Z2465 111),Z3878⟩,⟨Z664,(R u98 Z1838 98),Z2804,(R Z3965 u79 79)⟩,⟨(R Z965 u115 115),Z2059,(R (R Z3201 u61 61) u64 64),Z4047⟩⟩,⟨⟨⟨Z287,Z4147,Z287,Z287⟩,Z1267,Z2307,Z3680⟩,⟨Z512,Z1512,(R u98 (R u82 Z2587 82) 98),Z3909⟩,⟨Z720,Z1905,(R u59 Z2928 59),Z3984⟩,⟨Z1025,(R Z2112 u97 97),Z3325,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4097,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1107 82),(R u59 Z2180 59),Z3463⟩,⟨⟨Z332,Z4167,Z332,Z332⟩,(R u92 (R u82 Z1325 82) 92),Z2363,Z3762⟩,⟨Z565,(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),(R Z3934 u115 115)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1979 u47 47) u55 55),Z3010,Z4015⟩⟩,⟨⟨⟨Z185,Z4117,Z185,Z185⟩,(R (R Z1177 u95 95) u119 119),Z2241,Z3542⟩,⟨Z402,(R u92 Z1430 92),(R u127 (R u111 Z2420 111) 127),Z3832⟩,⟨Z625,(R (R Z1798 u97 97) u115 115),Z2781,Z3953⟩,⟨(R u82 Z912 82),Z2040,Z3071,Z4034⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4134,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1215,Z2269,Z3619⟩,⟨(R u65 Z446 65),Z1481,(R Z2487 u128 128),Z3896⟩,⟨(R Z670 u79 79),Z1852,(R (R Z2881 u55 55) u64 64),(R Z3970 u79 79)⟩,⟨(R u18 Z971 18),Z2064,Z3222,Z4051⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4151,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1274,(R Z2327 u125 125),Z3688⟩,⟨Z519,Z1525,(R u59 Z2608 59),Z3913⟩,⟨Z735,(R u34 Z1917 34),Z2948,(R Z3988 u96 96)⟩,⟨Z1052,(R u34 Z2128 34),Z3337,(R Z4069 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
