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
private def s2087722 : Store4 := (node (node (node (node (node (lf 155655) (lf 100617260679318) (lf 139104933028021) (lf 155655)) (node (lf 14161191059) (lf 981897982156300426) (lf 3490139) (lf 14161191059)) (node (lf 2080579601) (lf 14430134423) (lf 11678277678) (lf 2080579601)) (node (lf 11879686315) (lf 7047274535) (lf 123159932829786) (lf 11879686315))) (node (node (lf 7305658333200028598407) (lf 103916399648939) (lf 136905641238713) (lf 7305658333200028598407)) (node (lf 118207768879251) (lf 1504246261309030414) (lf 3219847) (lf 118207768879251)) (node (lf 1400995) (lf 136904298930329) (lf 15369355310) (lf 1400995)) (node (lf 96768768688270) (lf 130307900137643) (lf 16107044966) (lf 96768768688270))) (node (node (lf 95118293049483) (lf 139100905906333) (lf 139104597278908) (lf 95118293049483)) (node (lf 7969822186296669536392) (lf 123709085524113) (lf 9664512016) (lf 7969822186296669536392)) (node (lf 96218610196615) (lf 139103322218701) (lf 12482773050) (lf 96218610196615)) (node (lf 1466419) (lf 132507057627309) (lf 1466419) (lf 1466419))) (node (node (lf 927837190414786694) (lf 56630151028807) (lf 3522863) (lf 927837190414786694)) (node (lf 121506572230805) (lf 7852466261) (lf 1335326) (lf 121506572230805)) (node (lf 1400875) (lf 1843297) (lf 16643981376) (lf 1400875)) (node (lf 12685058227) (lf 134706483716307) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 1204363) (lf 101717107875993) (lf 9298276040562678857908) (lf 1204363)) (node (lf 12013756563) (lf 14832738507) (lf 3408225) (lf 12013756563)) (node (lf 6509813777) (lf 136903762043093) (lf 14362632278) (lf 6509813777)) (node (lf 12685025453) (lf 136905372803273) (lf 136354072559706) (lf 12685025453))) (node (node (lf 110512261177481) (lf 103366643826842) (lf 136905574121656) (lf 110512261177481)) (node (lf 118209782145171) (lf 13893197967) (lf 3506557) (lf 118209782145171)) (node (lf 1384611) (lf 1794139) (lf 138550143057966) (lf 1384611)) (node (lf 35737416622097) (lf 1062978719843958954) (lf 133056611369066) (lf 35737416622097))) (node (node (lf 918828891648401546) (lf 1135011022429847708) (lf 3547567) (lf 918828891648401546)) (node (lf 50029859676187) (lf 8265082710607389065360) (lf 10939990040) (lf 50029859676187)) (node (lf 819747502366670982) (lf 139103053652125) (lf 12483084346) (lf 819747502366670982)) (node (lf 102816485367955) (lf 9298226494919463764140) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 97316510998665) (lf 14027399367) (lf 3473723) (lf 97316510998665)) (node (lf 121508719730837) (lf 14295916693) (lf 524318) (lf 121508719730837)) (node (lf 129204361732267) (lf 15101272273) (lf 13825261646) (lf 129204361732267)) (node (lf 16443187381) (lf 134156727894194) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 9597689991) (lf 136901614182553) (lf 991287) (lf 9597689991)) (node (lf 86321931657363) (lf 15906513101) (lf 3391851) (lf 86321931657363)) (node (lf 6510092317) (lf 136903762043081) (lf 16644333688) (lf 6510092317)) (node (lf 15906349229) (lf 1117024664621449384) (lf 131956428636256) (lf 15906349229))) (node (node (lf 10403045515) (lf 68723839311931) (lf 1711436585663037500) (lf 10403045515)) (node (lf 119307280507029) (lf 132505178595533) (lf 9663922192) (lf 119307280507029)) (node (lf 1876137) (lf 121510733439179) (lf 117659958689846) (lf 1876137)) (node (lf 97318524526737) (lf 139104396091627) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 43433863667727) (lf 1679561) (lf 3522847) (lf 43433863667727)) (node (lf 120409073885339) (lf 8855446076609772716176) (lf 123155503644696) (lf 120409073885339)) (node (lf 11342766217) (lf 9298167940976811278492) (lf 14362001472) (lf 11342766217)) (node (lf 133603213631667) (lf 1657386792527724592) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 792713258540826760) (lf 14027399305) (lf 3293509) (lf 792713258540826760)) (node (lf 990895282651873428) (lf 16443482325) (lf 15033171998) (lf 990895282651873428)) (node (lf 102816082649227) (lf 133056209641634) (lf 123159664394326) (lf 102816082649227)) (node (lf 1499191) (lf 112434528969722038816768052) (lf 1499191) (lf 1499191)))) (node (node (node (lf 13355835527) (lf 1414163272303001642) (lf 843831) (lf 13355835527)) (node (lf 954862087250813074) (lf 15906480269) (lf 3482023) (lf 954862087250813074)) (node (lf 6510092305) (lf 123709622493337) (lf 113261375242286) (lf 6510092305)) (node (lf 1360113478899417102) (lf 1630362445917470762) (lf 1876070) (lf 1360113478899417102))) (node (node (lf 13624369291) (lf 103916399599773) (lf 139104664395965) (lf 13624369291)) (node (lf 119309428007049) (lf 132506252353741) (lf 9664200720) (lf 119309428007049)) (node (lf 1026919682631073954) (lf 1810525) (lf 128655075131446) (lf 1026919682631073954)) (node (lf 132503030849681) (lf 139104127639725) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 113811198713999) (lf 1876173) (lf 3359023) (lf 113811198713999)) (node (lf 981886983818403986) (lf 133605361377491) (lf 10469507100) (lf 981886983818403986)) (node (lf 15637815465) (lf 1794263) (lf 835648) (lf 15637815465)) (node (lf 8929043885775664726162) (lf 132506990739632) (lf 8929043885775664726162) (lf 8929043885775664726162))) (node (node (lf 936845489248239752) (lf 1663051) (lf 3539279) (lf 936845489248239752)) (node (lf 1288046537603203086) (lf 14564384979) (lf 16107044894) (lf 1288046537603203086)) (node (lf 6862972516324592599178) (lf 1876195) (lf 131955757547606) (lf 6862972516324592599178)) (node (lf 100617327796375) (lf 139104664576213) (lf 100617327796375) (lf 100617327796375))))) (node (node (node (node (lf 1138823) (lf 1515577) (lf 136905641074869) (lf 1138823)) (node (lf 10403111059) (lf 1053962173398212746) (lf 3539291) (lf 10403111059)) (node (lf 4362330137) (lf 118211661586583) (lf 12215148598) (lf 4362330137)) (node (lf 12684992683) (lf 6913024071) (lf 14630568026) (lf 12684992683))) (node (node (lf 84122371432583) (lf 103916399648923) (lf 136905641107641) (lf 84122371432583)) (node (lf 100615582834823) (lf 14027448523) (lf 3375485) (lf 100615582834823)) (node (lf 1466531) (lf 136903761928345) (lf 11677777966) (lf 1466531)) (node (lf 96768768655502) (lf 129758144512202) (lf 16241279078) (lf 96768768655502))) (node (node (lf 95118293082253) (lf 851282596235411612) (lf 139104060407996) (lf 95118293082253)) (node (lf 972878684850667656) (lf 132505178546321) (lf 131951059927056) (lf 972878684850667656)) (node (lf 100616656707719) (lf 123709890863261) (lf 117660227125306) (lf 100616656707719)) (node (lf 92487031301390908245950482) (lf 139104127393965) (lf 92487031301390908245950482) (lf 92487031301390908245950482))) (node (node (lf 927837190347636870) (lf 56630687948871) (lf 3162419) (lf 927837190347636870)) (node (lf 121506572230797) (lf 14564368595) (lf 11677319198) (lf 121506572230797)) (node (lf 58827831894059) (lf 1585320401323098192) (lf 16912449600) (lf 58827831894059)) (node (lf 12148170901) (lf 134706483716275) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 1335435) (lf 136901614297257) (lf 991347) (lf 1335435)) (node (lf 14161240211) (lf 15906480331) (lf 3490145) (lf 14161240211)) (node (lf 6510092319) (lf 119311441764505) (lf 15033720928) (lf 6510092319)) (node (lf 11879686285) (lf 136905372803241) (lf 15369764960) (lf 11879686285))) (node (node (lf 900812294115631238) (lf 103366643761306) (lf 136905573990584) (lf 900812294115631238)) (node (lf 118209782145159) (lf 936862535504150670) (lf 3539325) (lf 118209782145159)) (node (lf 1417379) (lf 1558296054712647754) (lf 102266795671606) (lf 1417379)) (node (lf 62126769446959) (lf 129207784521898) (lf 136355146301546) (lf 62126769446959))) (node (node (lf 1171471) (lf 1135011022027194524) (lf 3383707) (lf 1171471)) (node (lf 50031738740763) (lf 8855378520966094717072) (lf 95667712540696) (lf 50031738740763)) (node (lf 3288670247) (lf 9298167940976811344076) (lf 136351925076026) (lf 3288670247)) (node (lf 133603213615283) (lf 9298240007367613317292) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 114908697043081) (lf 15638012103) (lf 3506491) (lf 114908697043081)) (node (lf 121508719730829) (lf 14832836821) (lf 13825064990) (lf 121508719730829)) (node (lf 102815948431499) (lf 123709823844560) (lf 133054732320846) (lf 102815948431499)) (node (lf 12685058197) (lf 134156727763122) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 11208302727) (lf 833265998702641304) (lf 942183) (lf 11208302727)) (node (lf 99516339626131) (lf 14027432077) (lf 3457387) (lf 99516339626131)) (node (lf 4362280977) (lf 119311441666201) (lf 100067235512366) (lf 4362280977)) (node (lf 15906218125) (lf 1080992018976014504) (lf 133055940280416) (lf 15906218125))) (node (node (lf 11476787339) (lf 68723570860085) (lf 1711436585662906428) (lf 11476787339)) (node (lf 119307280507017) (lf 114912858316945) (lf 95667175669776) (lf 119307280507017)) (node (lf 1482925) (lf 14698569931) (lf 123157516910646) (lf 1482925)) (node (lf 132503030849709) (lf 132507057873101) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 96216999387275) (lf 1745097) (lf 3178789) (lf 96216999387275)) (node (lf 120409073868947) (lf 1728595) (lf 10201382936) (lf 120409073868947)) (node (lf 15637749927) (lf 1843419) (lf 14630469696) (lf 15637749927)) (node (lf 133602945163411) (lf 1657386792259289136) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 936828446616682632) (lf 15638143177) (lf 3359055) (lf 936828446616682632)) (node (lf 990895282651873420) (lf 14832803989) (lf 1875998) (lf 990895282651873420)) (node (lf 129205167055019) (lf 827491) (lf 15369683030) (lf 129205167055019)) (node (lf 101717107957927) (lf 139104933028083) (lf 101717107957927) (lf 101717107957927)))) (node (node (node (lf 11208417415) (lf 1414163272303001626) (lf 712759) (lf 11208417415)) (node (lf 954862087519248530) (lf 8707854109071898132620) (lf 3506545) (lf 954862087519248530)) (node (lf 319523) (lf 136903762026649) (lf 117659421818926) (lf 319523)) (node (lf 1360113478899384334) (lf 1630362445917274154) (lf 16242221170) (lf 1360113478899384334))) (node (node (lf 13624500363) (lf 139100906021037) (lf 139104127525053) (lf 13624500363)) (node (lf 828746454143238280) (lf 123709085556881) (lf 113259361976336) (lf 828746454143238280)) (node (lf 56628540203047) (lf 68725987057755) (lf 131953610063926) (lf 56628540203047)) (node (lf 132503030833297) (lf 130307900154029) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 113811198697611) (lf 1876181) (lf 3408175) (lf 113811198697611)) (node (lf 981886983818403978) (lf 133605092909203) (lf 117658213859356) (lf 981886983818403978)) (node (lf 12416524425) (lf 1794255) (lf 15704342592) (lf 12416524425)) (node (lf 8929061900174174208146) (lf 132506990543024) (lf 8929061900174174208146) (lf 8929061900174174208146))) (node (node (lf 10134659219) (lf 58829979639883) (lf 3359067) (lf 10134659219)) (node (lf 2080612377) (lf 119311441748119) (lf 16241279006) (lf 2080612377)) (node (lf 8633859947400709554314) (lf 1908965) (lf 133055269191766) (lf 8633859947400709554314)) (node (lf 101167352135846) (lf 139104664576181) (lf 101167352135846) (lf 101167352135846))))) (node (node (node (node (lf 1204359) (lf 101717107974297) (lf 139104664330421) (lf 1204359)) (node (lf 12013723795) (lf 1679437) (lf 3318163) (lf 12013723795)) (node (lf 6509813785) (lf 972895731106496662) (lf 12483584058) (lf 6509813785)) (node (lf 11611234445) (lf 1908841) (lf 128657491050586) (lf 11611234445))) (node (node (lf 92919001391241) (lf 103916399583387) (lf 136904835801273) (lf 92919001391241)) (node (lf 118207768879239) (lf 114912858300559) (lf 3391869) (lf 118207768879239)) (node (lf 1859747) (lf 8265118743802991411352) (lf 131953073193006) (lf 1859747)) (node (lf 96218677297294) (lf 129758144512170) (lf 16643981414) (lf 96218677297294))) (node (node (lf 112710479126669) (lf 1135011022429913260) (lf 3482023) (lf 112710479126669)) (node (lf 972878684850651272) (lf 132506252353681) (lf 85772107743256) (lf 972878684850651272)) (node (lf 100617059360903) (lf 139103322218653) (lf 123157785346106) (lf 100617059360903)) (node (lf 102816619602099) (lf 9298240007368016167116) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 79724190736521) (lf 113263121064070) (lf 3359035) (lf 79724190736521)) (node (lf 121508719730843) (lf 14832804051) (lf 12214255646) (lf 121508719730843)) (node (lf 102816082665643) (lf 15101305049) (lf 117661569302606) (lf 102816082665643)) (node (lf 16443154611) (lf 134706483585203) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 1335443) (lf 136901614297241) (lf 991335) (lf 1335443)) (node (lf 14161436819) (lf 13758980237) (lf 3514795) (lf 14161436819)) (node (lf 4362313753) (lf 136904298930391) (lf 1335398) (lf 4362313753)) (node (lf 15906250925) (lf 132506789159081) (lf 15033221216) (lf 15906250925))) (node (node (lf 900812294652502150) (lf 102816283967642) (lf 136904768684216) (lf 900812294652502150)) (node (lf 819738705199775878) (lf 1712209) (lf 3383707) (lf 819738705199775878)) (node (lf 1417385) (lf 1558296054712582170) (lf 12214337590) (lf 1417385)) (node (lf 62125695688721) (lf 1941613) (lf 136355548954736) (lf 62125695688721))) (node (node (lf 25840603766799) (lf 1441187618913452080) (lf 3408159) (lf 25840603766799)) (node (lf 102814874558611) (lf 8855446076609906966672) (lf 10201071640) (lf 102814874558611)) (node (lf 11879653543) (lf 8265136760400524181660) (lf 548928) (lf 11879653543)) (node (lf 133602810945683) (lf 1657386792527921232) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 114910844559501) (lf 14564335817) (lf 3522875) (lf 114910844559501)) (node (lf 846763051944411276) (lf 16443449557) (lf 14362001438) (lf 846763051944411276)) (node (lf 129205167038635) (lf 1859683) (lf 136353267253326) (lf 129205167038635)) (node (lf 16443220149) (lf 133605831098546) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 10134610055) (lf 1116994424494424216) (lf 942167) (lf 10134610055)) (node (lf 99516339658901) (lf 15906611405) (lf 3408241) (lf 99516339658901)) (node (lf 6509764625) (lf 136903762043033) (lf 102266258800686) (lf 6509764625)) (node (lf 8707709976289488486540) (lf 1117020815994978472) (lf 136354475212896) (lf 8707709976289488486540))) (node (node (lf 13624270987) (lf 103916399665309) (lf 1711436585126035516) (lf 13624270987)) (node (lf 101715094446217) (lf 132505178595529) (lf 100065222246416) (lf 101715094446217)) (node (lf 1876141) (lf 14698569883) (lf 15369420854) (lf 1876141)) (node (lf 97318524493969) (lf 132507057873069) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 113809185431691) (lf 1876169) (lf 3195173) (lf 113809185431691)) (node (lf 120409073868939) (lf 133605092925651) (lf 10469228572) (lf 120409073868939)) (node (lf 12416589993) (lf 1843415) (lf 15033172032) (lf 12416589993)) (node (lf 133603213598867) (lf 132506789224625) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 936845489248256140) (lf 15638012041) (lf 3408207) (lf 936845489248256140)) (node (lf 8117414155484147122316) (lf 16443416725) (lf 835614) (lf 8117414155484147122316)) (node (lf 129204361715851) (lf 893029) (lf 14362132566) (lf 129204361715851)) (node (lf 101717107957911) (lf 136905641320661) (lf 101717107957911) (lf 101717107957911)))) (node (node (node (lf 13355901063) (lf 1414163272302936090) (lf 2039929) (lf 13355901063)) (node (lf 1237015) (lf 1504246261309063238) (lf 3309941) (lf 1237015)) (node (lf 417827) (lf 136904298930377) (lf 119858445107246) (lf 417827)) (node (lf 1360112928808026126) (lf 1630361895557480490) (lf 16644874360) (lf 1360112928808026126))) (node (node (lf 86321394720907) (lf 139100906021021) (lf 139104597410012) (lf 86321394720907)) (node (lf 972861642219094152) (lf 132505178579089) (lf 117657408552976) (lf 972861642219094152)) (node (lf 88859811120682653817520134) (lf 68725718605853) (lf 136351656640566) (lf 88859811120682653817520134)) (node (lf 132503030800529) (lf 139104396091597) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 927820697673220230) (lf 125358554317000) (lf 3457327) (lf 927820697673220230)) (node (lf 981886983751221386) (lf 981902380739747986) (lf 123155772080156) (lf 981886983751221386)) (node (lf 15637881001) (lf 1761487) (lf 16107044928) (lf 15637881001)) (node (lf 4094074931) (lf 132506722107568) (lf 4094074931) (lf 4094074931))) (node (node (lf 10403094675) (lf 129206375243915) (lf 3391835) (lf 10403094675)) (node (lf 4362330141) (lf 14564384919) (lf 16643981342) (lf 4362330141)) (node (lf 8633913990596238000266) (lf 1941733) (lf 136353804124246) (lf 8633913990596238000266)) (node (lf 101167352135830) (lf 134706483601589) (lf 101167352135830) (lf 101167352135830))))) (node (node (node (node (lf 1335431) (lf 136901614297269) (lf 9298262528114529304756) (lf 1335431)) (node (lf 14161207443) (lf 14027432139) (lf 3375457) (lf 14161207443)) (node (lf 4362330129) (lf 1777753) (lf 1335360) (lf 4362330129)) (node (lf 15906218155) (lf 66528037642343) (lf 131956025983066) (lf 15906218155))) (node (node (lf 110511187435657) (lf 103366643826858) (lf 136905574121688) (lf 110511187435657)) (node (lf 118209782161559) (lf 14027448463) (lf 3416479) (lf 118209782161559)) (node (lf 10773348927599370633250) (lf 9150593986187708924056) (lf 136351119769646) (lf 10773348927599370633250)) (node (lf 1450033) (lf 129758144315562) (lf 16912449638) (lf 1450033))) (node (node (lf 112711552966797) (lf 1135011022429913244) (lf 3514795) (lf 112711552966797)) (node (lf 1269787) (lf 8855446076609906966728) (lf 10200793112) (lf 1269787)) (node (lf 783718705347707014) (lf 139103053717661) (lf 15369453626) (lf 783718705347707014)) (node (lf 133602945179827) (lf 8855504637150434525356) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 97316511015053) (lf 117661167575174) (lf 3391803) (lf 97316511015053)) (node (lf 121506572181645) (lf 16443416787) (lf 12482723870) (lf 121506572181645)) (node (lf 96218878664843) (lf 15101305041) (lf 123159127523406) (lf 96218878664843)) (node (lf 12685090997) (lf 134156727894226) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 89070240874630) (lf 136901614280857) (lf 991319) (lf 89070240874630)) (node (lf 7748434236364146507923) (lf 14832771277) (lf 3359083) (lf 7748434236364146507923)) (node (lf 6509797401) (lf 123709622509721) (lf 16241680498) (lf 6509797401)) (node (lf 12684992653) (lf 136904835670185) (lf 128657893703776) (lf 12684992653))) (node (node (lf 10403029131) (lf 1548349) (lf 1711436585663037532) (lf 10403029131)) (node (lf 963853893275631750) (lf 62128917192783) (lf 83572547584016) (lf 963853893275631750)) (node (lf 1482921) (lf 14832853203) (lf 113261912113206) (lf 1482921)) (node (lf 62126769446929) (lf 68727060930667) (lf 136355683172466) (lf 62126769446929))) (node (node (lf 43433863553039) (lf 11953940565911115726914) (lf 3473695) (lf 43433863553039)) (node (lf 102814874558603) (lf 8855446076609906933904) (lf 117657945423896) (lf 102814874558603)) (node (lf 12416524455) (lf 9298167940976811344028) (lf 13825065024) (lf 12416524455)) (node (lf 102816619585683) (lf 1657386792527921200) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 114910844559497) (lf 15638077641) (lf 3375425) (lf 114910844559497)) (node (lf 990878240020267148) (lf 14564368533) (lf 14630469662) (lf 990878240020267148)) (node (lf 129204227498123) (lf 128658163130530) (lf 119861129461846) (lf 129204227498123)) (node (lf 16443154581) (lf 2007157) (lf 16443154581) (lf 16443154581)))) (node (node (node (lf 11208351879) (lf 1531963) (lf 843863) (lf 11208351879)) (node (lf 117108525703317) (lf 14832738445) (lf 3457393) (lf 117108525703317)) (node (lf 6510092313) (lf 136904298930389) (lf 11677466670) (lf 6510092313)) (node (lf 1433647) (lf 1630362445917470794) (lf 138553498501216) (lf 1433647))) (node (node (lf 11476885643) (lf 139100906021045) (lf 139104664527037) (lf 11476885643)) (node (lf 119309428007061) (lf 114912858284177) (lf 102264245534736) (lf 119309428007061)) (node (lf 1876149) (lf 14698504347) (lf 12214648886) (lf 1876149)) (node (lf 132503030849705) (lf 139104127639757) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 96216999387271) (lf 1745101) (lf 3211559) (lf 96216999387271)) (node (lf 981870491076804746) (lf 133605361361107) (lf 95667980976156) (lf 981870491076804746)) (node (lf 11879653513) (lf 1843407) (lf 1876032) (lf 11879653513)) (node (lf 6863008549520194945170) (lf 132506990739664) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 936845489248256136) (lf 8560262142083443769480) (lf 3490127) (lf 936845489248256136)) (node (lf 990895282651824268) (lf 1761367) (lf 15704342558) (lf 990895282651824268)) (node (lf 129205167022219) (lf 958565) (lf 128657222615126) (lf 129205167022219)) (node (lf 101717107859607) (lf 136905641320629) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 13356032135) (lf 1414162721943142426) (lf 136905641238745) (lf 13356032135)) (node (lf 100615582834835) (lf 1504246261309063182) (lf 3187075) (lf 100615582834835)) (node (lf 1368227) (lf 123709622395033) (lf 123156980039726) (lf 1368227)) (node (lf 96768768688294) (lf 130307900334251) (lf 15704342630) (lf 96768768688294))) (node (node (lf 95117487743115) (lf 139100905971869) (lf 139104597409980) (lf 95117487743115)) (node (lf 972878684850667668) (lf 132506252353737) (lf 123154966773776) (lf 972878684850667668)) (node (lf 100617059377319) (lf 123709890928797) (lf 138550679928886) (lf 100617059377319)) (node (lf 1080961229026328744) (lf 139104396091565) (lf 1080961229026328744) (lf 1080961229026328744))) (node (node (lf 927837190414786698) (lf 1630279) (lf 3506479) (lf 927837190414786698)) (node (lf 86322065875085) (lf 1089990970954113170) (lf 10469818396) (lf 86322065875085)) (node (lf 15637749897) (lf 123159933796558) (lf 16241279040) (lf 15637749897)) (node (lf 12416622771) (lf 1990771) (lf 12416622771) (lf 12416622771))) (node (node (lf 12013707411) (lf 129206509461643) (lf 3473755) (lf 12013707411)) (node (lf 6509813789) (lf 14430134471) (lf 16912449566) (lf 6509813789)) (node (lf 4094042157) (lf 2007269) (lf 138552827412566) (lf 4094042157)) (node (lf 101167352037526) (lf 139104933028053) (lf 101167352037526) (lf 101167352037526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b60d681af0a2d 0x6b425981ab0971 0x6be157829c835b 0x16b62d6840d0b41) (w 0x15f22d8c26d04b9 0x106429e45b3882e 0x163420685948b6b 0xc4e189825c8b6f)) (q (w 0x14da2dac40d0b69 0x16d62da85a50822 0x16e624384ad08c9 0x16c22ddc14f03f9) (w 0x10342cf45bd850e 0xacc15b825c8b7f 0xa6e14d825c8567 0x69215bc44908a1))) (q (q (w 0x5140ff445182e6 0x10342a545c18146 0x105c2a4454b8a92 0x103420785748b87) (w 0x17142d985a48b8b 0x103c20d853c8b67 0x15f420885308a7b 0x58c0cc453d8a7a)) (q (w 0x171627184e70afb 0x171e0858107097d 0x172609181d5001d 0x70c229849f08c5) (w 0x7a420441c3824e 0x994158825c88a7 0xd41d3426984d2 0x77c0eb44638342)))) (q (q (q (w 0x60c0c3843e893f 0x173618a842c8b97 0x3a2e7c3f307d5 0x123424545d18a12) (w 0x112c22c819a8ba7 0x123423b445988de 0x11ea23bc45f08df 0x175e24385d5895a)) (q (w 0x119a223c44708d5 0x1766226846b894e 0x128a223c4470901 0x141c00744818baa) (w 0x142e285800e8a0f 0xc4a282c505001d 0x111422e43138616 0x36c00480d888bb))) (q (q (w 0xdf41bf843c81b3 0x140e281800e81b7 0x682230c44908c1 0x129c25245db82ce) (w 0x177e18a842a8bbb 0x4e22f0c1530271 0x10fa284c5730a12 0x13f22f1c37d06fe)) (q (w 0x6922f2c4ed081e 0xfcc21545e78062 0xdfc1fb85e08bd3 0x178608f842b085a) (w 0x89a2f5c37f07d1 0x67a2f6c229006e 0x5cc1d345ef82e6 0x17ce1f983e88be3))))) (q (q (q (q (w 0x11f2239c4ad08e5 0x3a404d45f5894e 0x8aa0f5c1eb05e6 0x26a2f3c1710bce) (w 0xdfc1f3409b83c6 0x9a41ee45f786f2 0x51e08f814684d3 0xf6c1ec826f0729)) (q (w 0x105c209857a8bf3 0xdec1bf84288af7 0x27c0e781fc8bf7 0x9b413983dc8bfb) (w 0x111622284968bff 0x125e0c18191074d 0x18061be82910795 0xb46129825705a1))) (q (q (w 0xf22301c4ad091d 0x79c114460586fa 0x123c1cd460783be 0x17762ee8494891f) (w 0x5f2247c44b091d 0x129c22d46098302 0xad412e445b88ce 0x1126224846c856b)) (q (w 0xdc6092837906e1 0x119e01b80390755 0x11b601980350755 0x11a623484990925) (w 0x182e0c181890341 0x872306c14d0341 0x1242234c39b08d2 0x6a42614491894e)))) (q (q (q (w 0x6a60cb81ab0a4a 0x51a261c3af0869 0x5641ca460f8b76 0x972308c3d707b6) (w 0x4b410a431d863a 0x1856172825c8c27 0xe4a30bc1df0425 0x1866213842b02ba)) (q (w 0x3a30dc60f0401 0x128c21a44c98992 0x7b4204444b8896 0x4a400744398872) (w 0xafe15f825c8253 0x10a230ec1d10401 0x744116461f870a 0x188e09d85748c43))) (q (q (w 0x9721b7c37906dd 0xd42014c1310052 0x126a1a7c34f04ae 0xbc41f34351891a) (w 0xe3c1888426891b 0x109c0ae842a8937 0x2a4055800e8c4b 0x18a60e883ec8c4f)) (q (w 0xf22315c1910879 0x112c23d43c9852a 0xc6412e432b8656 0xc5c18e4319863e) (w 0xafe15c82be863b 0x32613d80c90659 0xf741eb818d0791 0x124c24c847e8793)))))) (q (q (q (q (q (w 0x7940f682268897 0x124e30681a488ff 0xfa21a8c3510915 0x42c28b448b83a2) (w 0x183618483048933 0x18640ef83b50271 0x144a316c42b0c4a 0xfaa317c5230832)) (q (w 0x18b61fa83090c5a 0x146a318c1770c41 0x10342934633882e 0x18de13283048c6b) (w 0x18ca31cc35d0c4e 0x148c29085010c5a 0x126624c84e28c5b 0x18b6291862d0c69))) (q (q (w 0x172231dc2310a2d 0xd441b1463d82ee 0xc1c2164351879a 0xabc1e68363070a) (w 0x187c1a8463f8a32 0x82c2164351860e 0xd7413382aa8c3f 0x122424a863f0c83)) (q (w 0xc01984a5094e 0x10240bc842f0416 0x14a41f383ab07de 0x18fe29085010272) (w 0xd42321c35d0c65 0xabc31a86190416 0x18fc1f186430a32 0x18bc0e381d10272)))) (q (q (q (w 0xa4414583ad0a02 0xecc29185250776 0x9741db85290676 0x6b21a8c5210c5a) (w 0x10b409c815b00f2 0xe1c0d3852707ee 0xf341e88307070a 0x190c28c82af06c6)) (q (w 0x12942538489092a 0xd441f583ef085e 0xa441d685010676 0x148c29282990776) (w 0x9741db85290766 0x51a0adc5210c5a 0x7ec0fe83518036 0x7f40978350870f))) (q (q (w 0xd54319435183f6 0x148c0ad851f079b 0x14741ac863282b7 0x56e291815b07a3) (w 0xecc12e82d50c65 0x7f410581388913 0x18641dd83e507ee 0xb5418082f904ba)) (q (w 0x106428d85270a26 0x14842808417081a 0x7fa24ac52302b6 0x122424a44a582aa) (w 0x56e291815b0a42 0x10f2244c08703f9 0x108c0fe449587e6 0x87a316c3eb0a4f))))) (q (q (q (q (w 0x18f428a821f8196 0x994182862d0382 0xd6428e84e306ba 0x58429184190a26) (w 0x18b400f83048c5f 0x87231ec1d10c3a 0x18f428a80cb0c76 0xd6428e84e30c5e)) (q (w 0x58429184190a26 0x7c10681fe8c5f 0x41418284cb04ca 0x12b42438363060e) (w 0x138c1ae862f08ca 0xcec29184190a26 0xd6428e83550a3e 0x82c2f081fa88cb))) (q (q (w 0x5bc1fb83e30272 0x119417e86270c32 0x148428083a3074e 0xd7428c82af02b6) (w 0x144c29283550a3e 0x18b2265c5230832 0x189c31c800f03a6 0xc1c12f83048c5b)) (q (w 0x121c23a8363035e 0x11ec23e84ad094e 0x18f428a80cb065a 0x9e413e86270c5a) (w 0x138c280833b0996 0x146415783590a3a 0x14941aa851f06ba 0x6be29184190a26)))) (q (q (q (w 0xd8c0b085b90431 0x74418383a70a2a 0xce4144822f0382 0x125421f83eb0c32) (w 0x144c0d7852907e6 0x148c0ad85210832 0x147c1ae8519055e 0x148412e852506aa)) (q (w 0xe4a0d7c5230c66 0x71c1f5421982a6 0x32c196425f87ee 0x93e238824e84f3) (w 0xf9c1f681e50811 0x148c0d78634860f 0xcee15e83da835f 0x6ec238c1090965))) (q (q (w 0xf5c1ed838b0272 0x11c223dc5210a02 0x144c12f847b057a 0x56c12e81af0832) (w 0x147c27185230a42 0x148c31a8523079a 0xe9c0018280835f 0x7d4306846504ca)) (q (w 0x11ec15684190a26 0x1864194825702b6 0x138c1aa851f0a42 0xfac184842b03be) (w 0x148c1ae81af07ea 0x135c08885168653 0x147c0ad8495068e 0x14a20adc1af06aa))))))) (q (q (q (q (q (q (w 0x148c319815b0652 0xa020adc52307a2 0x6be1d283a30076 0x56e291815b0c69) (w 0xca60fe801b03f5 0x26a1e8c0390501 0x4941b7409b80fe 0x76e09181da86df)) (q (w 0x762203c37f080d 0x4840bc41d98246 0x5f6090817c82f3 0x5220bdc12102f5) (w 0x48c0eb4149823e 0x114e1bf845283af 0xf1a204c37f0811 0xdec1c843c786fa))) (q (q (w 0xe4e1bd83928723 0xf121e5c37d0795 0xdec1ca43c586fa 0x1196091849e872b) (w 0x10e2238c1210c11 0xddc1f8443985e2 0x46e08d813c87e3 0x49a09ec11d0385)) (q (w 0x93a093c4a108aa 0x47c00741c3890a 0x496092800e823f 0x3a090c121001d) (w 0x4ac00741238246 0x93e270800e8257 0x3a22ac50d001d 0x1444007447b8a1e)))) (q (q (q (w 0x1e0038138801f 0x4e2005c00b0271 0xdfc21c400d801a 0x10e62fa84748273) (w 0x51a23ac1f508c9 0x1c091447d8026 0xa541ed44858016 0x1236172848c890f)) (q (w 0xb9e1f482e707d9 0x3221e6c3cd0a45 0x21c16e40c9867a 0x127e04682dc867b) (w 0x10c2250c40907d5 0x9ec19544318bba 0x61c1e5432b875e 0x12b600b811e894f))) (q (q (w 0x3dc079807d0131 0x6bc14483a28967 0x135e2e983628997 0x13861a3834904b9) (w 0x138e1ed826f07b1 0xfe61fc82d507cd 0x56a280c3fb07d1 0x56e290825d05ae)) (q (w 0xd42286c03100e5 0x8aa1a8c40908a6 0x7440fd450f819e 0xeac14a84a68a23) (w 0xe2412e44a78746 0xc44184825c8a27 0xc8c18d825c8a2b 0xbac14785b08a2f))))) (q (q (q (q (w 0xee424b84428a33 0xee411d84428a3b 0x100411b84408a43 0x8ac04481d88a47) (w 0x81c21541d9844e 0x14a60f684068a4b 0x16c61dc82410885 0x110a2dcc0250185)) (q (w 0x149c1f443c38786 0x14961fb85248a4f 0x174e0e8816d044d 0xf9a24cc4990a3d) (w 0xfcc28fc36f05f2 0x18260e882288bbb 0x18361fb81cb07d5 0xd32313c04300e1))) (q (q (w 0xfcc24a843f047a 0x18be1df843e8c5b 0x18ce12e83bd0929 0x127e1f3849f07d1) (w 0xe1a1e6c3cd0931 0x61c0bc449983a2 0x18e606580f88c6b 0xfc231dc2530699)) (q (w 0xf9a0e1c1c3093a 0x18721f8c2d507ea 0xad224ec1d10c1e 0xdbc24f42b58562) (w 0x18f60ea822c8c1f 0x8a230ac2890c29 0x111c10e463f8b92 0x190e1db843c888f)))) (q (q (q (w 0x101a322c18d087d 0xdba323c42905da 0x5cc116464982e6 0xd0c19f825c8c97) (w 0x3400585028c9b 0x8d411545038a6a 0x140e00385028c9f 0x194617682e307cd)) (q (w 0x682329c0570345 0xb8c16e46558366 0x124c0a481a48caf 0x19660f084408927) (w 0x11c60d184710349 0xa0219ec2e30679 0x196e1d583a50516 0x3c2281c5350a05))) (q (q (w 0x3da049c093019a 0x52203ec0f300fa 0xfdc1f4453582a6 0x224113465d8396) (w 0x63c024465f8456 0x92a330c0ef01e2 0x48a125c18903c2 0x47c0d24663810a)) (q (w 0x18d41d146658242 0xa541a646358756 0xf3a333c441087e 0x10ac1c283ef0862) (w 0x17ec2ce4385885a 0x10c60c883ca879f 0x75a334c3f30915 0xa240f083a90442)))))) (q (q (q (q (q (w 0x19ae1db843d087e 0x10fc19882210751 0xcbc2204331887a 0x119419983ab0442) (w 0x1454139849f0852 0xf9c046866b04ba 0xcbe32883f307d2 0x127c316830f0425)) (q (w 0xdf41e781d70662 0x194419781370262 0xf9c046866b083a 0x10fa197c3f307d2) (w 0xdec24283b90476 0x1894213846503be 0xf9c046832f0856 0xeaa197c3f307d2))) (q (q (w 0x127a145c3a50516 0x105c2ac433185f2 0x12c21e7c5510753 0x12ea027c04f00a2) (w 0x13602784eb009a 0x1564027c4190a59 0x14bc20c85688977 0x14cc20c858c8a5f)) (q (w 0x19b613182a08cd7 0x14ee29d84190b41 0x155427481090971 0x168620b84f48973) (w 0x1064298466f89da 0x106c29b4671882e 0xb6420dc6710aea 0x19441f3833107ce)))) (q (q (q (w 0x14de1da83a48663 0x1214232816d0c32 0xdec312842b03be 0xf9c0468331084e) (w 0x171c25c467187d2 0xccc24f467380f2 0x106427a433387ce 0xd741e8467589ca)) (q (w 0x94c19982d90456 0xeac1d281910ce2 0x1214232816d0516 0xdec312842b03be) (w 0xf9c0468331084e 0x106429f42d987d2 0x105c2b443318b4e 0x10c411543338aca))) (q (q (w 0x11ea1d5c28b074a 0xf462cd800b000e 0x151c00580070a09 0x48408f819e8863) (w 0x12b223dc00b000e 0x12b60d0819f0062 0x12b2218c00d0861 0x3423d45058cbe)) (q (w 0x1416282822a88f7 0x13cc003800b049d 0x141a29fc4f3001a 0x155c003800b001a) (w 0x19de0d984ac8ce3 0x19e60a280a30401 0x114e1f482e708a5 0x67a33dc1e7044d))))) (q (q (q (q (w 0x76233ec155029e 0x77c33d41d98476 0x19fe15f83dc8cf7 0x80214ec27b0539) (w 0xfcc21f4681828a 0x1a1614a83c68d07 0x1102343c1730cb5 0x194a342c43f0d0a)) (q (w 0xb0412e41418282 0x6c0d142bb8576 0x7ec3318653802a 0xed41d3468983fe) (w 0x10ac13982188d17 0x864216468d8852 0x1a3420382ed04a6 0xb3412882ce85db))) (q (q (w 0xb3e12b82c8859b 0x7b423f80370451 0xcc0be468f83ca 0x6f429f46918346) (w 0x104c27a46938376 0xcb234bc4fb0d2b 0xb0c12e469984f6 0xe660b183988d37)) (q (w 0x92223bc4770335 0x76a123c2470266 0x9260f283e5011a 0x1a7612982570595) (w 0x76a34fc033033d 0x1a860ff81fb010a 0x68a231c17508c5 0xa64024469f8d3e)))) (q (q (q (w 0x3c407b8443005e 0x1a9620684f48d47 0x8a411581710cc5 0x12c408c84f08d4f) (w 0x25406245c78b8e 0xbee17d833c8d53 0x12e210cc37b0431 0x8d4049433d8b8e)) (q (w 0x121600684848127 0x1a0225cc1690d15 0x17dc18345c78156 0x70e1bb81c2860f) (w 0x1821bbc5fb0d19 0xf1a02fc05f0006 0x151c2184061830e 0x170e2e185428863))) (q (q (w 0x67c34f818702f9 0x1a2e14382808d03 0x964346c37d035d 0x51a356c3790d57) (w 0xf62357c1db000a 0x12b2358c37b06fa 0xec0bc44ad806e 0x47a359c3a50746)) (q (w 0xa2c1e546b5828a 0x3433246b7874a 0x2c006800e8d73 0xb2007c59d000e) (w 0x20c11446bb84ea 0x1af605381fc8107 0xe72229c1d108a5 0xefc221439d8896)))))))) (q (q (q (q (q (q (q (w 0x1afe0c382268897 0x492360c1650a09 0xde4003800b001a 0x1b160e284848d87) (w 0x35a363c00d023d 0x1b2632f822b0072 0x1b12365c1b90341 0x1b36116822b0472)) (q (w 0x7f2367c1d1044d 0x1b460e885110036 0x6c0a186c503f9 0x5c00a81fe8da7) (w 0x9bc136842c8dab 0x1b5e19080ae84db 0x1b660e881c5080d 0x89c11680310c15))) (q (q (w 0x1adc0c683a48db7 0x1b7e05481fc8dbb 0x1b86103820b0d85 0x10aa371c2370451) (w 0x116412646e58426 0x11663158440849b 0x18ae104813f03fd 0x48232fc1650cbd)) (q (w 0x10a2373c00d000e 0x58c23446e987e6 0x159c13d858088d3 0x34003850a8dd7) (w 0xbc02446ed8016 0x12fa377c0f701e2 0x1bb2378c101020a 0x1c22a46ed8b16)))) (q (q (q (w 0x1bce2cc800b001a 0x14021e8c00d07a1 0xa641e545018396 0x28405281208deb) (w 0x1a3c041811e814b 0x7ec0fe801b03da 0x109a347c1e503d2 0x167a37bc37f06f6)) (q (w 0xa8414f826304f6 0x6a40d6855c8df3 0x6b60aa81be8353 0x15cc26d83430631) (w 0x55c0df430f861e 0x13d20dfc07500e6 0xfaa37dc4d30206 0x4cc30946fd83a2))) (q (q (w 0xcb6223832c8c27 0x111e0c9818d00e9 0x1bfe0d881b50a11 0x8a2380c0a303fd) (w 0x5c436d41c98392 0x1c0e20c85748db7 0x682382c0cd0ba1 0x16c0d0470782ea)) (q (w 0x15bc06584ec8e13 0x1c0e38185308e17 0xf6a386c3210855 0x9c12e42b5856a) (w 0xfb417382dc8e1f 0x1c4e0a681488e23 0x176610e85d901f1 0x1c5611f82410a11))))) (q (q (q (q (w 0x1c5e22083f30a79 0x1c6613a827107b9 0x52229ac0170a69 0x19fa38dc19f002e) (w 0xfcc220471d8712 0x11a613d84688e3f 0xf6c2ff829504b9 0x75e04681d68e43)) (q (w 0xe9a390c2eb0e41 0x144a391c181031a 0xf061ed83dd0782 0xf04289c2bd0d35) (w 0x6f40dd85088783 0x1c961b885368d37 0xbb61bb81e505d9 0xdde0f481e7087d))) (q (q (w 0x1742344c69f0d11 0x9cc2704727813e 0x9ce2f486e90e3e 0x1ca62b8810b09d9) (w 0xd4c385472b8aa2 0x1cb61ab872a8e17 0xf7403c815f0729 0xecc30843958372)) (q (w 0x116c10e472f8ae6 0x15dc22dc1630afa 0xe5428d80510e5e 0xc8418c831f008a) (w 0x15942bf82310ae6 0x136c2a1870b0e5a 0xb1408184cf01fa 0x15442768107097a)))) (q (q (q (w 0x814354431f8e56 0x1c7638e85b28e5b 0x974013872d0d36 0xc7c1b5833f0686) (w 0x136c25e84cf058a 0x13b407e81070206 0x154439587030ae6 0x15dc234851a863f)) (q (w 0xc6402283b3072a 0x150c2b983210bfe 0xf6c1d683530ade 0x9721cac72b058a) (w 0xdac19f83430e3a 0x12f426782c5072a 0x3f4083810309b6 0xd5c38584ed0aca))) (q (q (w 0x15fc118831f034e 0x154439585430ae6 0xf6c0ac8714863f 0xc641de83d70886) (w 0x133c1a282c506d6 0x41c08184db097a 0x15cc18f84ed01fa 0x1a8218fc72b0aa2)) (q (w 0xaec1fa84030432 0xdac386842d0582 0x15cc2d98321041a 0x41c25e831f0e06) (w 0x1cac2768103099e 0xd439143958aa2 0x15dc2e8807900e6 0x24407380a30a12)))))) (q (q (q (q (q (w 0x314061838f075e 0x16cc106842d070a 0x15e42a1857f0462 0x9c3968367063e) (w 0x15cc1a1833f04ba 0xe541b28107097a 0x3f426d8103099e 0x1c0c2a8872b09da)) (q (w 0x142410480c4863f 0x69c03c804301ce 0x974013872d063e 0xd941b3833f0686) (w 0x136c25e84cf072a 0x13b407e81070206 0x1cac2a887030ae6 0xc7e07e84ec834f))) (q (q (w 0xe541a2838589b6 0x69e3958551034e 0x143a060c0130181 0x33c366439582e2) (w 0x2c08f82008807 0x11a6362800d000e 0x143e0c881870455 0x168a2a1c4130b49)) (q (w 0xe9a2b2c417082a 0x15fe0b683bb8776 0x6822d2c2f10db1 0x4fc0d145ff8362) (w 0x12940d146cd836a 0x2c373470b827e 0x1004107842a8dcf 0x17cc31286c28803)))) (q (q (q (w 0x2c06b471587e6 0x17b4090471d801a 0x11a2396c329044e 0x1afa234c209040a) (w 0x1a3c21f46bf8476 0x11a40fe443f846e 0x89c2f6817a88d3 0xf462cd83d08bdb)) (q (w 0x1a3e36186e70749 0xf72225c23b0895 0x47c0fd472f871a 0x1cce003800b0e63) (w 0x96412d834d01b5 0x1cde209858c8e6b 0xbd404d47398b26 0x1b9c38e822c8137))) (q (q (w 0x25c06081468e3b 0x29c0ff8153062a 0x11a2060c20d0b9a 0x11dc336473b8d8a) (w 0x105c26044778276 0x1cfe20b85828e7b 0x69a3a0c4170b19 0x121438a47438752)) (q (w 0x1d1620c85488e2b 0x15d2352c6a509f9 0x12f22bdc57b0aca 0x8bc126473d8e7a) (w 0x1d260b5822a8e8f 0x35a382c0cf0e09 0x1b8a3a5c003000a 0x1c72362c00b0d8a))))) (q (q (q (q (w 0x61407646e3890a 0x1d2238ec2390456 0x1406e47498472 0x114077474d8006) (w 0x1d461c5842c8e9f 0x1e23a9c02b0189 0x7e40614755804e 0xffc12e8275070e)) (q (w 0x17ec28b842d0856 0xd241e143ff841a 0x54c35047578482 0x1cca3acc42d0bd2) (w 0x48c3984733890a 0x1d6e0a881fe8e63 0xa04182800304c9 0x30c0a9847c8ebb))) (q (q (w 0x1d7e10681ff0b9a 0x16e22a1c5430b5d 0x10342b445af8412 0x102c20685a28b73) (w 0x1d860e884688b47 0x1d8e1dc82410d05 0x1d7e05383150ebd 0x15c608587410ae1)) (q (w 0x1d060fe809f0e21 0x1af23b2c10b0cd5 0x834060842b0db2 0x8e423440c1862a) (w 0x1d943af85b688d3 0x13ea2b8c10b0ae2 0x13b420a872d03a2 0x10562f2820d0bfa)))) (q (q (q (w 0x10522f2c5d30ec1 0x105620d85c30ae2 0x10ac05f809b0d79 0x29c18a820d0182) (w 0xffc3ab853e8183 0x30c0ff809b02a2 0x100421580bf0d7a 0x26e0538315041a)) (q (w 0x1a921ffc0c10d49 0x19d41ff809b8136 0xffe2b8841509ce 0x10aa20ac2110ea1) (w 0xcea29fc20f07ee 0x15c433a433b8766 0x90411f84308b87 0x74423484d48863))) (q (q (w 0x13f420584fb0222 0x30627980a70182 0x19ba205c1d10af5 0x26c33740c18182) (w 0x170c1ff85710182 0x11f204dc57109ce 0x63c07740c182a2 0x60c3594151848a)) (q (w 0x23423243ff874a 0xfa2232c3e707d2 0x69a0ebc3e703ae 0x26c10b85710b42) (w 0x19d43af86a48137 0x13c204dc5710136 0x30a04dc09b0ae2 0xe92234c2090eb6))))))) (q (q (q (q (q (q (w 0x26c25d447d8322 0x15c620685608977 0x26c20b875f0aa1 0x26c2ac85710976) (w 0x12ee07f84d88137 0x9e210fc163043d 0x48a1cec163073a 0x1204217457183a6)) (q (w 0x170e0c086e68b43 0x121438845fd82b2 0x7840f683e88d67 0xc0417c80be8e5b) (w 0x1b8c1ac8508817f 0x1cce00687328ea3 0x1b9a3abc4130b3d 0x1aae361865b0d56))) (q (q (w 0x1d6e35b83e30459 0x7ec194809f023d 0x414266475f83fa 0x45c26347618216) (w 0x1b0c35947658216 0x3fc26246b3801a 0x43c26a4767820a 0x1562087c767098e)) (q (w 0x1d8427447678826 0x1da61b081970136 0x4260848115098d 0x4242588105095d) (w 0x42639f856e820b 0x187208ac4850be5 0x2ac092473f802a 0x168c2a140a98152)))) (q (q (q (w 0x15a4209856a8a87 0x15ae3ab85a88ad3 0x168e00580070d8d 0x1a822d4c6450d09) (w 0x1cc2322c3870d5e 0x10342cc468582ee 0x167c20b85768d43 0x1b1e26185868d5f)) (q (w 0x1d5e26f841709b5 0x16262c1840d0b11 0x1c403a82710059 0x1aee0af86ba84e3) (w 0x6a237ac1930de9 0x33c3a441a9832e 0x10c611e84308e93 0x17e2041c0850105))) (q (q (w 0x82c3ac45f98d62 0x9a635882688eb3 0xbb21e0c1350781 0x4bc3ac42ed8bf6) (w 0x1c8635887208eb3 0xb3a1e0c1bb0781 0x61c37342cf84a6 0x98e13185828ed7)) (q (w 0x17ba3b6c1910d6d 0x73c09145ef827e 0x1c6638c802a8edf 0x4f422b80010235) (w 0xe62000c11d024e 0x52c000837306ea 0x8740ce817f03ba 0x11740b1857d043e))))) (q (q (q (q (w 0x1134227846b0922 0x171427b40018196 0x4760e0821e8237 0x1b7a093c691033d) (w 0x594373413d839e 0x5fe09f869e8297 0x13a20cec0530e0d 0x1cc20eec7610eca)) (q (w 0x1b1210fc12508a6 0x1b121b9c22b0476 0x1c9a1b9c37302d6 0x24405d4375814e) (w 0x115e25d84e88733 0x115c088810b09a9 0x153c08584ea8223 0x156408584f488af))) (q (q (w 0x141c085824e88d7 0x10e621c829c8923 0x5fa25dc0530d95 0x4fc0cf417f836e) (w 0x23424444eb836e 0x153e0f286588913 0xa61c6802904ed 0x226044808b07d9)) (q (w 0x12ba152c2a50501 0x19c2257c119022e 0xd8419e86930216 0x13cc08585568afb) (w 0x196622986d08b8b 0x68c0d281550295 0x19c60b8822c8297 0x74c348c2db07d9)))) (q (q (q (w 0x1b1630981fe8d27 0xf5a365c30d0ded 0x9921bdc37b06fa 0x584247426b84d6) (w 0x189430b83e8891f 0x5c424946178856 0x10e621c86988927 0x1612295c7450a55)) (q (w 0x16e42b645858d8e 0xf241c4854a8adb 0x151c326833f057e 0x134437884f0867f) (w 0x10642cf4105820a 0x115c2b345398a72 0x163c085855a88af 0x167e08585528a8f))) (q (q (w 0x130a21cc0cb0871 0x13c411882790902 0x16442c0858f0dd6 0x167c27744818aaa) (w 0x16462a384f689df 0x13a22cfc4190a65 0x3ee26c84cd01f6 0x1612262c1030989)) (q (w 0x12a226cc5530462 0x136415784a989ae 0x12a426144d78b0e 0x8c408584f9055e) (w 0x9e42eb83628953 0x12a42ae84e9055e 0xd8426b859104f6 0xd862df85aa84f3)))))) (q (q (q (q (q (w 0xd2a1b1c3790d19 0x12fa254c25104a6 0x12be25784d10226 0x48225fc3550679) (w 0xd2a26bc05703a6 0xf6c1f5828f05ca 0x6e40e083ef075a 0xf3410d8433086a)) (q (w 0x17540b184490946 0x9ec34c832d0906 0xcb619c85470196 0xa541ed81b90135) (w 0xdbc246834b051e 0x12fc19684f103ba 0xcb6118835508ae 0x16bc292857d07b5))) (q (q (w 0xa3c14a83c1014e 0x10641a585610a5a 0xdbc2ac848d081a 0xcb41aa855503ba) (w 0x13bc2c0432d897e 0xcb61aa832d075b 0xfac31284b90909 0xd2c14082e505e2)) (q (w 0x14940dc833b033a 0x26c2798675086b 0xcb427881dd0d4a 0x26a25cc355067a) (w 0x16542998435886a 0x1634268840d0832 0x12e408581030b16 0x12e61aa832d067a)))) (q (q (q (w 0x158420c84350a59 0x156419e81dd081a 0xcb425c85570aaa 0xa3c243432d86aa) (w 0x121e14a8610886b 0x21431b44b9851e 0xe2c30f44d9800a 0x165c085856289df)) (q (w 0xcb4279c4ff06aa 0x13fe235858c865b 0x42c27e440d881a 0x103427ec5950ac2) (w 0x13e2299c355081b 0x42c27b44f98216 0x21423a44f78ab6 0xebc2d08698810b))) (q (q (w 0xe5c1c1846a88eb 0x128c2398603053a 0x13e426183af055e 0xa7624084f704f6) (w 0x7741c1c20d0d79 0x32c33a84f1072f 0x129c0b083e3043a 0xa541448449074e)) (q (w 0xbc4219834b0956 0xd5422b829d07de 0x87619c832d0a66 0x87414ec6f70c31) (w 0xcb41aa84a90a66 0x86c0e08396843b 0xfbc21984ab0892 0x1064296829d0672))))) (q (q (q (q (w 0x13a42ac85550196 0xd542548533043a 0xa140e141c1865a 0x11d4170834b04c2) (w 0x156c13c848d0872 0x15341ef833906de 0x15542ae82af0ab2 0x1d820e1c4e90196)) (q (w 0x86e10b82490706 0x5d413280a90609 0xe8c1e683e30b8e 0xa2410d8769074e) (w 0x12a4178834b052a 0x14b40e1829d0aaa 0x8cc27485590832 0x12a422b81c10462))) (q (q (w 0x14cc20e832d06aa 0x112408e83e882eb 0x1a641ce848306da 0xeb208ec0cb04f6) (w 0x13cc0ba81c186aa 0x70e07e84c482eb 0x103210dc6a10b39 0x19aa10ec17506ca)) (q (w 0x40c278423183ba 0x7742aa823389a2 0xd9410e831504c3 0x3f4278417582ea) (w 0x446088855509ba 0x28604880a10179 0x167a10ec2510c75 0x13c408184d1041a)))) (q (q (q (w 0x173a13cc5550b1a 0x10d2142c301010a 0x199c0ef84850312 0xa741fc83e9069a) (w 0x1bdc2f4821d06de 0xabe1aa83f30c4a 0x16042b3811d09e1 0x67c1e681dd0b1e)) (q (w 0x83412085cb0b52 0x11940f981df090a 0x13841c4836f07d2 0x1bdc10b8339055e) (w 0xfcc21385e90c4a 0x4761aa81750a66 0x125c14486150eb9 0xec434183770d1e))) (q (q (w 0x1bdc2f4821d053a 0xabe1aa83f30c4a 0x1c5420081dd04f1 0xa1408e82af0ec6) (w 0x17a437b862506aa 0x5d410b853307e6 0x4741b28110823b 0xa160ee85b684f3)) (q (w 0x9e41a4831306ca 0x47417c85f702ea 0x5d408e85dd055f 0xd241b184e085c3) (w 0xabc18882e104f2 0xd4208ec175023a 0x5d62da848b03a2 0x70c263810d09a9))))))))) (q (q (q (q (q (q (q (q (w 0x4742a540fb81f6 0x70e1aa834e821b 0x48213cc3950c7d 0x1b3c3048037019a) (w 0xa3c2548486855f 0x12341aa834b04b2 0x46425b42e186de 0xd2c2a284350372)) (q (w 0x70c08e8541067e 0x199208cc36f091a 0x1c006800b00ba 0x10d40db81b30372) (w 0x19741aa834b04b2 0xb841b7848d0232 0x151408584e6801b 0x47408cc54106aa))) (q (q (w 0x19d4085804e8623 0x13e1aa866b08d6 0xf22196c2fb0a4d 0xcb427784990842) (w 0x13c0e886290916 0xd541a58259051e 0x1234170800d0622 0x334092400d86de)) (q (w 0xcb6180861c85c3 0x17240668121044d 0xb8213cc39504f2 0x1cc19e42e1819e) (w 0xd3e3a4800a867f 0x152c13c86590b69 0xdb608e81c306de 0x4e41cbc48b0b69)))) (q (q (q (w 0xdb40ba439d86de 0xdbc246854b073a 0x5c40904175823a 0x128c247822a86db) (w 0x9ec23a842f018e 0x5640cf439d875e 0x121433e842d0bc2 0xb4c1cd83ed02c2)) (q (w 0x8e4251832b0c06 0xebc1ce842f045e 0xdbc32e827b0a76 0xb4e14e83ef0a72) (w 0xcc416983150461 0xd2c29782590952 0x4641aa836f091a 0x70c0068175023a))) (q (q (w 0x26c118400d8672 0x361aa800d02eb 0xabc072836d0459 0xcfa072c1d10b8e) (w 0x127430e8013002e 0x1a4c31480e50602 0x4740e18119001a 0xd541a58297051e)) (q (w 0x360e0836f091a 0x39614a82890be1 0xb9417886fd0b69 0x341aa80e50696) (w 0x1340cc4119821a 0x96412d834a8333 0xb9417886fc8383 0x5c0df833c845b))))) (q (q (q (q (w 0x15fc180849d0c3a 0xa3c0e084a90972 0x1bf41a58289052e 0x744006822d06a2) (w 0x43408c83550b6a 0x8c608e852a8233 0x75436186770e39 0x123430683eb0c4a)) (q (w 0x145417282f305e2 0x7040b980e50696 0x183431286e484b7 0x5d2147c2e505e2) (w 0xd5429581c304b6 0x70e08e800d0232 0xd2c28a82f10539 0x5d20e0c1c10952))) (q (q (w 0x14ac0e181c101ca 0xd540068119023a 0x1b4409e8684823b 0xe8c1d3857f0dc2) (w 0x8b41a582950512 0x341aa81190622 0x1d94119400d823a 0xa2414a83a28233)) (q (w 0xdda08ec3f9069a 0xa3a09ec501073e 0x1b0c08a41c185d6 0x1d4428f8624822b) (w 0x70433382370476 0xd5439a83f305ee 0x1a0c0c685048383 0x1894371823b02ca)))) (q (q (q (w 0x70418a84010136 0xfcc11883550e6a 0x173a0e0c00d0b6a 0x1d44110862505f2) (w 0x8dc11d8289074e 0xbdc333834d0876 0x18ba0e1c35507e6 0x189414e86e30476)) (q (w 0x70c17282eb0c1a 0xcbc1bc8355043a 0x16d41f982310382 0x141404d41c1801a) (w 0x16a4030836f0c2e 0x178c28a84270712 0x1b0a0e1c3f3047a 0xcbc1dc839f0cf6))) (q (q (w 0xd14139849b0386 0x178c27083f30692 0xd1c1a2862d047a 0x8c42da81c10692) (w 0xdc36741c1801a 0x182406b80378c12 0xdbc349848b0272 0x184a09cc1c1021a)) (q (w 0x171c368817b0136 0x8f415786cf006e 0x4340e88139068a 0x174a01bc1c1001a) (w 0x50c24e41398476 0x5dc3a880a90c3a 0xa2407283a7087e 0x1cd408e834d052a)))))) (q (q (q (q (q (w 0x70409c822d05ee 0x852072c355001a 0x18742f28143027a 0xabc36780ab0da2) (w 0x3941a4823d06c6 0x7040068037021a 0x17a417d81fc806f 0x1bf41b781390dc2)) (q (w 0xc441f9866903a2 0x3600681c1006e 0xf3201bc2390221 0x36c31940e58296) (w 0x4761bc82be821b 0x4e60cf85350341 0x4f613d86f90aed 0x13ea0bdc3550af5))) (q (q (w 0x157c0bd85930216 0x70e1ae84d88383 0x2ba10ec35d0af5 0x3ba110c0030012) (w 0x2c605880b30a1a 0xdaa059c0090959 0xa1c152422d8632 0x5140e7811e8463)) (q (w 0x1552119c1ff03fa 0x34c1af42378ed2 0x12c02880e481a7 0x39628b84148097) (w 0x96e0c4818f00f1 0x1ae2139c2890501 0x195213dc00b000e 0x1bca144c27b02d2)))) (q (q (q (w 0x6ba147c3d10826 0x1b02143c3a3050e 0x4fc34442958366 0x19341b542978416) (w 0x10c03c80270172 0xa9611e82268173 0xcca169c1690bfd 0xf0a172c35706aa)) (q (w 0x190c18e42eb8476 0xa7a178c42b06ca 0x7841f5413d827a 0x5a423e41ed83da) (w 0xbce1c08574853f 0xbee02b802300ed 0xbec2e887050391 0xe620e4c1b9072a))) (q (q (w 0x1744373802502ba 0x14140e482950d4e 0x1c141ee8573072a 0x15441c281b905f6) (w 0xa640b986048393 0x940a98079033e 0x136c11a823d0a12 0x7240c88551063e)) (q (w 0x7260dc83dd07b6 0x69c0e482c50e55 0x154408184ec8393 0x7260e484cf05f7) (w 0xcec03c80e30459 0x77c38285ed0046 0x574284860703ce 0x26c16280b907ba))))) (q (q (q (q (w 0x133c0d381c90ae6 0x2e62a8838505f6 0x14220efc31f0aa1 0x1d401280330c9e) (w 0x8b2188c03d00f2 0x1dc14c80270c9a 0x143c188431f80ea 0xc7c1ab870500c6)) (q (w 0xc62195c5730136 0x5403c80c30532 0xf6c18f832b0046 0x77c26d809b058a) (w 0x15cc17d84cf0172 0x2f205cc1a70392 0x19c00a80f706ca 0x38c30340678046))) (q (q (w 0x11418c822d0d52 0x8c03380730393 0x722033c095046a 0x19c38280ed00d2) (w 0x13b408184cf012a 0x1a6c11a85510ae6 0x1ca416281a70172 0x77c26d40678aa2)) (q (w 0x19405e406780ce 0x14f2032c6a701da 0x9406282110412 0x69c03282350a12) (w 0xc62032c1df09b6 0x18a034c3650e9e 0x1744048871d00ca 0x77c26d8103099e)))) (q (q (q (w 0x18e0d3855109da 0x1d52032c3430e9d 0x8d432683670dfe 0x2e62b980ed01de) (w 0x3ac01386a70179 0x53c06240ed8c9a 0x142437f806b0346 0x2e40768093045a)) (q (w 0x1a403181a70e3a 0x24403283570ae6 0x13b408184cf0ba2 0x3b60ef84db0aa2) (w 0x82412686230a61 0x8bc03580c50406 0x24c078822d0a12 0x19604880650ae6))) (q (q (w 0x3ac01380830179 0x69c38e80650c9a 0x133c2e8809100d2 0x15cc0ef84db0206) (w 0x146c02885790356 0x154427682e501da 0xd9c0df406580ce 0x18c076806501de)) (q (w 0x1744048871d00d2 0x77c26d81a70ae6 0x40c267835700ce 0x312031c55109da) (w 0xd9c0138311035a 0x1a407780b90c9a 0x40c26780670ae6 0x77c26d8749007a))))))) (q (q (q (q (q (q (w 0x9e2a884ed034e 0x2c419081ff0a79 0xcc11580e906d6 0x55c0da81ad00e6) (w 0xaec2848311029a 0x1d240138097012a 0x19c2b98063007a 0x133c0ef84db034e)) (q (w 0x9e2a884ed0206 0xdac05b86d50e05 0xaec011803380e6 0x13b408184cf012e) (w 0x15cc0ef84db0aa2 0x6040d6403d804e 0xc3c0f580c30456 0x1e402b8015007a))) (q (q (w 0x140d3806700e6 0x25c15d80270046 0x15442768103099e 0xf62b981df09b6) (w 0xf402280e70459 0x136c2b980970576 0x13b408184cf03be 0x4ec3a3403d8aa2)) (q (w 0x6ac1b3857501e2 0x14c40aa851b00ee 0x28c284814b0096 0x80c303801b002a) (w 0x1c7403480c5017a 0x133c0138023007a 0x15cc276810305ca 0x15440d380670af2)))) (q (q (q (w 0x66a013c1df09b6 0x111422e83d305e6 0x6ac02880f9089e 0x1b411a80f6807b) (w 0xf41e686530296 0x2f404e801b002a 0x15cc1568369018a 0x19c17280c70af2)) (q (w 0x13b408184cf0046 0x136c01387050aa2 0x2ea00dc1a703be 0x15c00a8239035a) (w 0x114039807901ee 0x19c2b9801b045a 0x13b408184cf0046 0x136c01387050aa2))) (q (q (w 0x1ca00dc1a703be 0xd9c07180bd002a 0x133c011801b061e 0x1c142a884ed0206) (w 0x69c0ef84db004e 0x38415d8032802b 0x8c00a809701be 0x1c142768103099e)) (q (w 0x15440d38573004e 0x154439481df09b6 0x13b40838550802b 0xc9200ac015097a) (w 0xcd416e401b8136 0x8a41f682e70116 0x682013c1cb0e5a 0x192411340338e36))))) (q (q (q (q (w 0x12e323842c807b 0x1142031c4130381 0x1960b981a1029a 0x8c2033c0a306e9) (w 0x14643904035806a 0x67c0d9848480d3 0x6a035c1c509d6 0x102a036c2fd0dae)) (q (w 0x662039c76f0156 0xd0417540838352 0x24e0e886968123 0x18c26f80fd0ab1) (w 0x17ec0968373019e 0x13bc17e857a812f 0x7140e88097090a 0x24c0fa85fb00e6))) (q (q (w 0x1ae0b8806a812f 0x2c628a8517015d 0x73c058825700d9 0xe240fc806b0006) (w 0x17ec0e880970096 0x1b603981c503ea 0xdac06282c50e31 0x2c61c580fb0222)) (q (w 0x169c26f80c90b05 0x17d4031856b0ad2 0x190402680f9089a 0x31c018803901aa) (w 0x6ec12583d50456 0x1b6417a84030162 0x274036842b0b4a 0x14dc1c480930006)))) (q (q (q (w 0x12c1c5848502d6 0x71404b83cd06e2 0x7d42fd806b03a2 0x982035c1f900e6) (w 0xc057806d86aa 0x102a039c1cf00e6 0x137a039c073014e 0x163403184f501fe)) (q (w 0x26c130409380c6 0x2c62e2858a812f 0x1302038c0710679 0x156427a80b7820e) (w 0x5dc23383aa8173 0x37e0e8821c8193 0xfe001803f04e1 0x12a070c14703fd))) (q (q (w 0xa3a025c20b0716 0xd3c07d40e3826a 0x1cc070820d01c6 0x7440e2804b0006) (w 0xdec1b482c881c3 0x38e12a82590dee 0xd3c0bd81d10125 0x3840b884bb01c6)) (q (w 0x37c0e281d10096 0x121403185988097 0x7140e881ff0416 0x7cc17640df80e6) (w 0x24a06fc1d101be 0x37c3a4857b06aa 0x32025c1d10096 0x1b9a06fc35906ba)))))) (q (q (q (q (q (w 0x10b2070c14f0c0e 0x49a071c20d0642 0x7fa073c47b027e 0x5c39f407380e6) (w 0x38436185ea802f 0x53c0e886210306 0x7f4100860903ce 0x4cc0ec40e183a2)) (q (w 0x7ea030c061078e 0x50c105807380e6 0x3ae1be876a81d3 0x14da076c3f307cd) (w 0x4c407240ff82da 0x1a6358806881cb 0x70a01fc12d007d 0x1841e2408d811a))) (q (q (w 0xb0c129802880c3 0x35606a86708053 0x2f602283130179 0xdf42cd800d0879) (w 0x98c2b7400d86fe 0x2a093c13d0542 0xc7209dc6ab0d5a 0xfd415f413d826a)) (q (w 0x4d415c813d0856 0x4f60c8818907b6 0x8dc04d8513095d 0x6241ed813507ea) (w 0x19141e6813d0322 0x6a0abc12d0266 0x6e1f3865105f2 0x3bc01c83370d15)))) (q (q (q (w 0xe9c15185bd05de 0xfa00dc01b06de 0x146400d403f8062 0xf6c0c78183026a) (w 0x4f412381910312 0x10ac09681330c8a 0x134a00dc38902ae 0x1ce411b8063022e)) (q (w 0x4b424c809b079a 0x4b400d849902f6 0x6440c483d88037 0x1a424a401b8036) (w 0x6c11d86450bd2 0x6440c4812d0266 0x4d4289833c8037 0x6440c483db06d2))) (q (q (w 0xfac029857080c7 0xa9c03182e3059e 0xf6420f83db06d2 0x1152031c1910312) (w 0x5140314069882e 0x6c0c18655033e 0x144c02e40638312 0x45e0a2842b07ea)) (q (w 0x45c25d82bf0679 0x18c21583f5056a 0x60c32a819f026a 0x6240c8801b07b6) (w 0x1cc436f857a80c7 0x1ac0cf8145022f 0x6240c1806b0db6 0x8ca035c0630036))))) (q (q (q (q (w 0x8ec03581fd0096 0xac402e404b8036 0x15ec0468515057a 0xf6c2718655026a) (w 0x60c0cf81450322 0x76c004801b0312 0x18c025813303fa 0x26407780928097)) (q (w 0x14642bd82cf0d7a 0x2425d80b300b6 0x63c09a8133022e 0x12c0cf81f9028a) (w 0x6c32a806307b6 0x1ae0c481830322 0x18c035830d0af5 0x14a4120809280d7))) (q (q (w 0x1ac0bd842b059e 0x6240c883db00c6 0x1ac029811680d7 0x12c0cf81f9028a) (w 0x6c03181830caa 0x19541ed82a70312 0x6240c1801b0322 0x12e20b80b88037)) (q (w 0x8da031c4170df5 0x67c1a9815b0232 0xdc416b83eb03e6 0x95c129820d0a6e) (w 0x6241ec84210306 0x69a035c01b0322 0x44c263404b8096 0x12a049c4e90962)))) (q (q (q (w 0x1aec1ed8071058a 0x2141f5404b87b2 0x108402582d5060a 0x99401a83d9084a) (w 0xe9c1ed868b0006 0x8340c7872504a6 0x6440c4806b0036 0xdc407f401b8306)) (q (w 0x1a2c01c801b0c42 0x6241ed8183074e 0xe9c151806b0322 0x6440c483db0306) (w 0x12e1aa81108037 0x1ae1aa810f09e1 0x1212032c46d00c9 0x19434340858a9e))) (q (q (w 0x2ce34583a680cb 0x682077c0c90d0d 0xf5a07fc46d0dba 0xecc14383db0bfa) (w 0xb4339410f8516 0x68407a809b00d6 0x196c001846d08ce 0x4b40c68191030e)) (q (w 0x37c1e582c70dea 0xf9c17a835507f2 0xd741ac81af05aa 0x462016c25304ae) (w 0xd540cb82370136 0x44e00c830480d7 0x68c344812103ea 0x6dc275813f02fe)))))))) (q (q (q (q (q (q (q (w 0x23416a806b079a 0x4ec328825305ce 0x95c0d7802d076a 0x3ea016c35906ba) (w 0xb42da406b81e2 0x1c4c282402d87e2 0x16d2046c1710bce 0xc238411787e2)) (q (w 0xc141328019003e 0x16dc0ee809b014e 0xd541ae811703a2 0xb9c1f8865104a6) (w 0x3da00cc02d05aa 0x7e06e80d9005e 0x110a016c15101e1 0xb2017c23b0d7e))) (q (q (w 0x25a01fc105007e 0x5a4019411786aa 0x17f436e41198276 0x1b405280c2827b) (w 0x54c0af86b70d3e 0x45c09e8119025a 0xd64356841f0842 0xe8a052c2d906ba)) (q (w 0xcf209ec299051a 0x1ab436e85c3036a 0x5461ae835906aa 0x1b20abc5cd00d9) (w 0x54408c81570422 0x29408b835906ba 0x3a437340a58b6a 0x196c090835102da)))) (q (q (q (w 0x1ab406481d10916 0x914233806a8193 0x26c04c80df02f2 0x29434980c906aa) (w 0x45e1ac835d0032 0x60c0b780dd00d5 0x26c04c80df022e 0x29434980c906aa)) (q (w 0x3261ae83590032 0xe94233819100d5 0x26406486b70cb6 0x37c1ac835d0136) (w 0x29434983550032 0x45e23380dc8193 0x1aa08cc29f0489 0x45c00c80df0132))) (q (q (w 0xd6407781190d26 0x3be05280c906ba 0x4ec0b480ff0cb5 0x32407780a70c56) (w 0x2961ac835d014a 0x1aa064c1d10b69 0x3a420440ef848a 0x3fe349848b0242)) (q (w 0x5e407f835502e9 0xed409d80190cb6 0x294356810f035e 0x3ba07fc35906ba) (w 0x26423380df0c62 0x641aa809b0012 0x1ab408781af076a 0x3fc052835906ba))))) (q (q (q (q (w 0xbfc014810481df 0xd5404d802985f2 0xed409d801904ba 0xd74356810f035e) (w 0x9a208bc0a506b2 0x1454216830502aa 0x3bc0568117060e 0xc004825d071a)) (q (w 0x641aa809b01fe 0x43c0d783b50276 0xd641ae80a50d5a 0x10240728260815b) (w 0x19400c835503ae 0x6bc1da813b015a 0xd6405286ad021e 0x15c082406586ba))) (q (q (w 0xd5434481210412 0x68c0bf84eb0d26 0x2b40db8065027e 0x43c0d783b50276) (w 0x2941ac835d0d5a 0x2960a684a480cb 0xd540ff80a704c1 0x8241058284815b)) (q (w 0x1ae00f806a81cb 0x26c06f8359048a 0xc0424e40ef86aa 0x26c04c80ef0c52) (w 0x1a4c1aa8143027e 0x18a2077c019025a 0x7d405640ff865a 0x2b6077830107da)))) (q (q (q (w 0x3bc05680e503fd 0xfc09540ad86aa 0x3be3a6802c81cb 0xd541ac80df01ca) (w 0x44434980190132 0x17dc1838485041a 0x3fc056801906aa 0x12a072c1ff0402)) (q (w 0x4ac06e80570cc2 0x37c1ac869f0346 0x12c0218078821f 0x861ae802100be) (w 0x84095803f0095 0x9bc04c8485021e 0x83437b827504a2 0x6406f8427053a))) (q (q (w 0x7fc056869306aa 0x39412482ff05f2 0xa6a010c20101fe 0x44166813504ee) (w 0x48c02b817d030a 0x68c0cf86810506 0x8541c8809b0d3e 0x39417c82ff0042)) (q (w 0x37c1aa835906ba 0x2b434980650032 0x460ff820101fe 0x8542fc86810135) (w 0x841e0833c8043 0x6400886b1090a 0x3fc056835500ca 0x12a008c1ff0402)))))) (q (q (q (q (q (w 0x37c0c5818901ee 0x12142e286ec8043 0x26c04c802080bf 0x1aa010c3550366) (w 0x62406f83590132 0xc601880dc80cb 0x26c03cc1b10679 0x804008805f00ca)) (q (w 0x2b4349801906aa 0x374330401181fe 0x11e0218041008e 0x1ac0c4803f0cc5) (w 0x3fc1ac80df06aa 0x17dc24286930132 0x6418083ed015a 0x4600880ab014e))) (q (q (w 0xfe23881670349 0x461aa80110221 0x1960fc830107d9 0x3960b3821b0909) (w 0x17e0d0807900bd 0x39402f80530679 0xfa408f81f30bbe 0x26c0a280ad0d26)) (q (w 0xc1202fc01106aa 0xc542e683e504d6 0x17c204820d0706 0xd541ae809b028a) (w 0x17e00880650032 0x3dc01680310c15 0x1e6248850a805b 0x39637b82f90bed)))) (q (q (q (w 0x51a016c0470059 0x3942d1802d01de 0x4405680df06b2 0x6402f80990096) (w 0xd5402f82850d26 0x6040c28070805b 0x47c36780170026 0x4e2d1834f0472)) (q (w 0x35c3a586db028d 0x3841bf85a30026 0x194016848b03a2 0xd6434980ad0022) (w 0x224018401186aa 0x14004805c8027 0x26403f8690800b 0x46008804e802f))) (q (q (w 0xb60eb83f30b69 0x12542fc40318022 0x37c09683bf0042 0x8634980110032) (w 0x1442ec80cb0b11 0x15b41b086a502c6 0x5740ff809d0a96 0xf642fc822f02a6)) (q (w 0x1212023c3cd0886 0xfa41f3825d0052 0x11c1de809b086e 0xf7c006802101ce) (w 0xd641aa80df0032 0x1cba014c01106ba 0x1cca02fc25d0a26 0x1bbc0254065842a))))) (q (q (q (q (w 0xa4032805f01be 0x26c00b8047077a 0x3400c80df01ce 0xd641ae83df0022) (w 0xa6018802106aa 0x2940de80a70209 0x19c100404786aa 0x168c242800b00ca)) (q (w 0xbdc014804700bf 0xd641ef8011001a 0xa6018802106ba 0xfcc086849b0909) (w 0xc401080290be6 0x44006801901be 0x861ae835907be 0x116c0ee80cb0b01))) (q (q (w 0xd8435281ab00a2 0x8dc2d6854b0ada 0x39c0da81048053 0xa60968029079a) (w 0xd5404d80a70c55 0xa4117806a8063 0xf7c008800d01be 0xd54010835906ba)) (q (w 0x6401880170d26 0xa617c87588043 0x86008802101da 0x1c7c24a81910909) (w 0x90408840478be6 0x3cc088407186aa 0x3d402540138026 0x26c0a380170e9a)))) (q (q (q (w 0x3ac00c83550342 0x1c4221818d0326 0x8406f804700be 0xd641ef8011001a) (w 0x4a03fc2f706ba 0x17c03884430326 0x34010804705ee 0xd5406f801107be)) (q (w 0x1b12009c35d06b2 0x4c0d0807f0136 0x110c0c680eb06aa 0x37c023805f00e2) (w 0xf7c008800d0042 0x4e17b835d06b2 0x4c053801700d5 0x84023805f00e2))) (q (q (w 0x6406f82f70d26 0xd641ef8011001a 0x4e008802d06ba 0xee409d80310509) (w 0xd541ae8359035e 0xf94089870a802f 0xc42e380ab064e 0x60c13e813b0252)) (q (w 0x110c21e83a307fe 0x5c128828b076e 0x37c1aa85b50d26 0xd6400880130032) (w 0xa4023401786ba 0x4c00b80ed065e 0xf7c008800d01be 0x1892009c35d06b2))))))) (q (q (q (q (q (w 0xfcc076804705f2 0xf7c008800d01be 0x4a00bc35d06b2 0x16d200cc017072e) (w 0x16ec30e4021802e 0xc0400c83e50042 0x18a42da40198026 0x6600c80170026)) (q (w 0x8606b874b0119 0x3c03284110a05 0x3e04d80c9005e 0x121437382a50ea1) (w 0x110c0c680328053 0xbc11d816503a2 0x5c00c800f0052 0xbdc008800d0026))) (q (q (w 0xd541ac835d07be 0x26407b400d81be 0x95c14e8315001f 0x8401c828104a2) (w 0xa540c5836f0e46 0x1b0c1ac835d0d82 0x341f181d103aa 0x46064822b01be)) (q (w 0xeec146800f0d91 0x84c21585150612 0x754361837906b2 0xd5404d80c903a2) (w 0x37c00683e30022 0xdba007c00d06de 0x34361800f02da 0x343618355006e)))) (q (q (q (w 0x5b401b8226801f 0x34361800f06aa 0x1282007c00d06de 0x1252008c2f90616) (w 0x18da009c71f0322 0xe0c204801104a6 0xd7416d81d307d6 0x46027806d014e)) (q (w 0x67a00bc1b10339 0x12fc0d880170d6a 0x26c1b7816903a6 0x13c361806d06aa) (w 0x5c19e4019801a 0x642e38011024a 0x1b41b783550136 0x4600686c3009e))) (q (q (w 0x17404780b504b5 0x182c2318035023e 0x7f42e382010312 0xf8c1f080d90886) (w 0x116428e85b10772 0x26c053836f0022 0x1b0c007804f00da 0x37c1aa835906ba)) (q (w 0x135c0cf400f801a 0x4fc36680a90402 0x4600781b5001a 0x16d200cc1b50281) (w 0x37c0cf839f092a 0x6d40ce800d0022 0x1ba42da4021801e 0x440108153029e))))) (q (q (q (q (w 0x4600781b5033a 0x860b982e10c79 0x1f405080450625 0x84122806d004a) (w 0xde406f83550222 0x3400c8129025a 0x4400781b5033a 0xf741cf8138801f)) (q (w 0x3c25f401187b6 0x17bc0aa8510801f 0x3c04b4019827e 0x36006836f06aa) (w 0x9e407b80230179 0x26c09b80df046a 0x3e006809506aa 0x8605d82fd0189))) (q (q (w 0xfac17c83010185 0x3401081ef03c6 0x7e00f80f08043 0x72c0f181e1039a) (w 0xd6406f804b001a 0x11438780208053 0xfac07b83fd03d2 0xcf4014813703da)) (q (w 0x12c1aa8261012a 0x7a010c0df001a 0xb6c05f800f03ce 0x98404a80210602) (w 0xd541ac804b067a 0xdaa006c00d01be 0x8c313400f8996 0xd54337402180ae)))) (q (q (q (w 0xa6106870c8047 0xb634b800d0cdd 0x1d5a018c355079d 0xc407e834506aa) (w 0x15940d340318046 0xfcc312403586aa 0x11e1aa85b2806f 0x4e12180130b65)) (q (w 0xfec0f3870d0b65 0xd54018801306aa 0x8b2009c03501f6 0x1c7c023404b8576) (w 0x4e01a80310026 0xc406d831d006d 0x127c178836e809f 0xea4081802280af))) (q (q (w 0x105c2698355034e 0x13a02fc355034e 0x1960188495076e 0x3dc35180450095) (w 0x4c02f803101b6 0x12e12b860e808b 0x1ae29681070969 0x25422084050089)) (w 0x17c0188133047e 0x458026 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(2,113259563843727),(3,1026919682631073927),(5,1026919682631073931),(6,1990871),(7,584378731273543600310540959950),(8,72846451623927528102953135),(9,139103321931932),(10,1753174),(11,1058442131310518411),(12,8966176068551893704873),(13,75264524660117217234837677),(15,66498963705999737037684882),(16,53199193202678539496857735),(17,1843230),(19,1094498968627798197),(20,1121530462734835865),(22,30),(23,1139531664554606765),(24,16980386013),(25,819751900950118568),(26,16242188474),(27,1139547611231617193),(30,1022420482056929455),(31,8633913992245639692430),(34,139103321931957),(35,2031841),(37,9003105611337204154573),(38,113259361722383),(39,9335174031210012311721),(43,42041886290877463574054351408916496568),(47,15101018264),(48,73148867591322213893497014),(49,10201260097),(50,9335174031210683572393),(51,824242854582894678),(52,80273610948695),(53,100065222246431),(57,102816686727334),(60,123155101335686),(62,990895282651816076),(65,11142914397690499817514),(66,9335079442970366541992),(68,133605830647955),(72,1139534414541709485),(73,10201727006),(77,15033811097),(84,1022435325195247754),(88,1876192),(89,71335294308877396354613386),(91,79171682836511),(92,1179750),(96,11678310537),(105,8265105228604384698515),(106,986391134678147211),(109,16980418780),(112,1094477526070411414),(113,1121523865665069209),(116,1121499123834757255),(132,14631485530),(136,1835164),(138,76473745663674068514472104),(141,91282533294896190184472590),(142,1085492319867273425),(143,91819019944070),(144,94018043199622),(145,98416089710726),(146,124804368777350),(147,100953939995950404038418446),(149,95117554827398),(158,129207784546445),(163,95668787273862),(164,100066833784966),(165,68915671633582329186009230),(189,1982689),(191,1085468127255666827),(206,1058442681200550027),(211,14362820694),(212,131951059410991),(224,1982578),(268,131957033336999),(269,2031845),(271,623996742166607659126263726214),(272,117657945956491),(295,80273610948638),(303,1121529911972389045),(304,1835160),(310,136903225057464),(313,995415378242396298),(317,8412526041763293757582),(323,8707921672962785812686),(324,72846451628415734097707150),(331,1121496924341788841),(334,1121530463741739208),(343,8965964399369407144070),(345,1026937277300465809),(347,3547423),(349,1026944424327389329),(351,1085492869623087313),(360,1080987070167130256),(361,1058442131310518414),(368,1022419930287661190),(370,1843278),(371,133605831123122),(404,101167352135815),(414,1835152),(439,1917155),(449,1121514516997619865),(451,828762948696916136),(457,131957033337000),(486,1425454),(487,1753152),(511,8707921672960839467182),(515,1135041812513849524),(517,117660295028915),(525,1753270),(536,1139514620849135674),(547,1067467472507117710),(549,1139543211641364653),(552,1058448728514674830),(553,76171477315281164759933111),(560,3547439),(561,1062978716488294539),(564,972878136168620182),(566,129207784038539),(567,3514703),(571,255041945181199821217651351566),(575,134702725243050),(580,116010826260627),(585,6899902034916351762566),(587,129206173802669),(591,9003105606939157643476),(601,66498742345067553988214924),(612,684627416971264024),(638,16644833400),(639,1835110),(643,80273610948672),(648,1094477526137757862),(656,1139539913106481325),(657,1139547609687875765),(658,1121529912375042229),(670,16644751542),(671,1121529912375025817),(673,2031858),(690,1982551),(701,1982678),(729,2031830),(736,828762948495417479),(745,8966176069101918019757),(749,792729753295634571),(752,9187573042176412975271),(760,1062978718233223343),(768,1135039063399211180),(773,103915594293390),(781,824256600021844102),(782,1094477526070509718),(783,1121523865061089449),(784,1094477526070542490),(786,136905573990569),(788,1094498968359362743),(794,8670987639222433071242),(796,10551947470165627813902),(805,1058448728716075162),(806,1026944424931295389),(808,133605831155925),(809,96768768532615),(811,981904030141407378),(813,8670987648019868237962),(815,846779546028318867),(816,66498447057536491931697290),(822,12322888959833724805134),(828,824256600088977543),(831,8892375604000980631728),(837,981899631557959818),(842,942110),(846,1080981022584717456),(847,96768768655499),(855,15705227370),(857,73450656238788712510881960),(869,136904567431383),(870,824254950418817166),(871,1094478076094898346),(872,1094477526137757831),(873,68915671629080378624761991),(881,68916815340722098231640220),(883,1026919682631098536),(887,66498447197157976588845200),(889,98967590600806),(891,16711983320),(896,828762947891437703),(897,14362787926),(900,932341891634380939),(904,8966135553199758000274),(907,9335146996967126040758),(911,1139547611231649980),(923,15033327712),(925,68915671624570731414888598),(926,14362476560),(928,601707171445247327774319198361),(929,14362820672),(937,534850550051423518200243028102),(939,14362574876),(941,5111773884190569820362239156502682),(943,828762948696744074),(947,942144),(950,76171182140359338062487722)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2087722,get4 s2087722 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2087722 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xd540d3871f0ac9 0x452036c031008e 0x90401a8037806e 0x114023832100da) (w 0xc406d801300be 0x1b9c21882268027 0x85c06d86e3010a 0x36c01b817a806b)) (q (w 0xde01880130a46 0x159402780650095 0xd54211820b0e06 0xfcc02b404586a6) (w 0xc406d835306aa 0xdc18b804502f6 0xc41a98523006a 0xd61aa85b30026))) (q (q (w 0x2441aa871700c1 0x8ec22185210896 0x102c00980350062 0xc40098035005e) (w 0x834380401386aa 0xc603584e4805f 0x26c0a2802f04c1 0xd61fa857a805f)) (q (w 0xbe1ab802f04c1 0x1c44045808701c1 0x124a01bc1d10c52 0xe92022c00300b6) (w 0x340e040478eda 0x12e0e38710801b 0x11fa027c23d0d9d 0xfd415d405782e6)))) (q (q (q (w 0x6000863880bf 0x19b2030c3ed0381 0x3f43ab406588de 0x5401184170ab2) (w 0xda011c11106aa 0x1641af406b86de 0x17c14e406d8136 0x17e16082c50dee)) (q (w 0x1c60da81b104f5 0x5ec1fa80290835 0x41c2ac407f86aa 0x1bdc15f40858982) (w 0xd5420d408d86d2 0xe4a048c0e3011f 0x234048815904de 0x3e408d409180fe))) (q (q (w 0x31c23c8461056e 0x6a40798287024e 0x27412283e3009a 0x11a428881fb079a) (w 0xe4c10c812d052e 0xd541a984070046 0xda41b382ad0026 0x834014809100fe)) (q (w 0xb2c149829105ca 0x2461ab80e304de 0x7940f783290ea5 0xafc0484095825e) (w 0xa4106826f012a 0x1fc1b486f701c6 0x17c0bd407f811e 0x17a03fc36900fe))))) (q (q (q (q (w 0x5bc06e405f86d2 0x1f603e819501e6 0x1f40c280410165 0x84c00d80230ba6) (w 0xd5c34e83d5076a 0x109c02f807f06ce 0xd4c1aa86250d66 0xe4a00dc3690dee)) (q (w 0x1894137801b057e 0x6e1b486f7084e 0x1a2c01c804101e5 0x6140c983a68073) (w 0xd5c01180390966 0x106a01cc36706a6 0xf8c00182210c36 0x60c023868b08c6))) (q (q (w 0xe40c484970322 0xd5c009835506a6 0xe61fa807f011a 0x1bbc02480090131) (w 0xc2004c4b30526 0x1340d480b908ee 0x19fc22882e5079a 0x5541568357000a)) (q (w 0x161aa8703029e 0x1c441d3811d0c01 0x1a2c3308223044a 0xd54009835306ae) (w 0x19fc3ad403186ce 0x1060098177019e 0x187c00280990061 0x1fc00482450082)))) (q (q (q (w 0x554011801306ce 0xe41a983550d66 0x6c1fa842100be 0x117a002c3690dee) (w 0x20c02680b900ca 0xe9c2f88161079a 0x1415c829105ca 0x2412280410d16)) (q (w 0x55430f80230e06 0xfd421080390d66 0xd541a983570036 0x1bdc1b382ad0026) (w 0x1602f807f06d2 0x1acc0ae861f0835 0xd4c1b486f706aa 0xd4c03582128013))) (q (q (w 0x4b4002807f06aa 0x41c26640058012 0x24c20b84c10202 0x140d3805f00fe) (w 0x106a002c17b06aa 0x161aa8005040e 0x10ac1aa80350119 0x7a004c369000a)) (q (w 0xfd40e982450132 0x4b40fd85110046 0x8642bd841b025e 0xd5400983530726) (w 0x10ac216807f06ce 0x24002826d06d2 0x702002c3550b66 0x72c0e04009838e)))))) (q (q (q (q (q (w 0x6e1fb81c08027 0x70200fc3eb0381 0xf7c16f403187c6 0xe60e881c0806b) (w 0x702020c1d30381 0x18a40e040478bc2 0x13630e81c08093 0x70202fc25f0381)) (q (w 0x127c0e0406585ce 0x1f629281c080d7 0x70203fc6510381 0x1b440e0408388a6) (w 0x24636781c0811b 0x15ea049c7110381 0x1d040e0409587be 0x2661ef8542812f))) (q (q (w 0x702050c21f0381 0xabc0e040898112 0x29e31081c0814b 0x702055c6b30381) (w 0x3840e04027804e 0x6600c81c0815b 0x702027c04f0381 0xdc0e0404b8096)) (q (w 0x2ce29f81c0806f 0x26604c800d0b65 0x2e0da81b10015 0x1c2205ac3210165) (w 0x103c27e40b982ce 0x18604080608177 0x86c20b86cb0ae5 0x4d409881370de6)))) (q (q (q (w 0x15403c40818162 0xbc2d94055867a 0xbe1ae8087015e 0xbc051806900cd) (w 0x814062402f810e 0x19e040800b00de 0x674373836f0095 0x1b3403387090172)) (q (w 0xd5c110809b00b6 0xa2401f404b8102 0x8140fb814b0156 0xb440bf802b018a) (w 0x94c32b80030096 0x21c01a82dd05d2 0xd74110809b00b6 0xe040802f06ae))) (q (q (w 0xae0fc836f0125 0x26c02d80030555 0xbc1ab835d0442 0xec01581a48007) (w 0x26c02d800304fe 0xd4017822106ae 0xe1ad808706ba 0xd6c16e825304cd)) (q (w 0xc1818087003a 0x1a001c35d0836 0x20436940078102 0xae040873a803b) (w 0x9ea017c0810c99 0x20405540358102 0xfe04082b28077 0x2a025c08100e1))))) (q (q (q (q (w 0x74039400b8102 0x1aa00ec133040e 0x18407a405b80fe 0x4f41ff80410112) (w 0xa0413983a10242 0x3401b86350cb6 0x194020811e80c3 0xf3c3b3800c80cb)) (q (w 0x1a6074800680cf 0x16ca035c00d06bd 0x20c0a1804d0152 0x1e0468069000e) (w 0x24c1c181030991 0xb8412785070142 0xe406780d1019a 0x13c11a8239000e))) (q (q (w 0xba003c0cf0122 0xc84216836b071e 0xbe00282110046 0x13600a8063079d) (w 0x15402e404f801a 0x1a7c0d1865300da 0x30c03d802f0136 0x10b40af8159018a)) (q (w 0x844096800d008e 0xfc03b402f809e 0xcf40da802500b2 0xc6c190809b00d6) (w 0x16a012c04f005e 0x9429e402f801a 0x740344047801a 0x8d411c803a803b)))) (q (q (q (w 0x29a027c00d014a 0x340134007800e 0x360068096804f 0x195a008c01106dd) (w 0x1f402f82070912 0x170406080c280ab 0x834051832103fe 0x18c0d340598132)) (q (w 0x1d0a02cc05906aa 0xda02cc05906aa 0x16ca02dc36f012a 0x8c003816d003a) (w 0xd541a9805b012a 0x1a54035401d80b2 0x1661aa835d06b2 0x16e0c081890455))) (q (q (w 0xd641ae873700d5 0x42c033405d86aa 0x25402cc05d00b2 0x13602c804c80bb) (w 0x182a02ac05900a9 0xfa02fc4970552 0x18e03a836f00ca 0x19602c80bb034d)) (q (w 0xfc1c981b90021 0xc8c18d802f0852 0x154059801b041e 0x4602e8025009a) (w 0xb4c05c80630291 0xec0d180210086 0x19401280110096 0x164011833d00da))))))) (q (q (q (q (w 0x174035804d0136 0x35c01580448023 0x192c00f808b0006 0x9c009836f00ae) (w 0x174026812f0266 0x24402f836e8007 0x59402e8059006e 0x62432f80d68037)) (q (w 0x6c022803300b6 0x17402c803b02ca 0x641b740038006 0x6602e8059006e) (w 0x26c02e800300d5 0x2640128011009a 0x8d401e400380ba 0x4e02e80270026))) (q (q (w 0x16401d801b0835 0x26c00880030026 0xe02e806b009a 0x440018019008d) (w 0xe026809b00ba 0x5c09580410ebd 0x4602685c100ba 0x2c36685db0069)) (q (w 0x105c27f400b80a6 0x29a009c059034e 0x4940908049066a 0x34c056401780ba) (w 0x35433c8017013e 0x26c02e80590072 0x106c001835b009a 0x48a001c0590026)))) (q (q (q (w 0x17400480410016 0x1d7a004c003003a 0xdbc0bb804f0412 0x7401b8039000e) (w 0xd4c02e804d00b2 0x105c04240078006 0x2e02c80150022 0x111c1e78417016d)) (q (w 0xc4030800f08da 0xd5c002800b070e 0xec1908023002a 0x17405a8059004a) (w 0x834014801d06a6 0x1cf2002c04d0006 0x16400483cf020e 0xd4c002836f001a))) (q (q (w 0x264026820d0006 0x42a4400980ba 0x17408484170d5e 0x16400a800306a6) (w 0x51c02881ff013a 0x940028009079a 0x740f8835300ba 0x264026820d0006)) (q (w 0x16420d800305ca 0x4003808e8003 0x1680030046 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h59 h79 h95 h96 h97 h111 h115 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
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
  have good : Claims4 f s2087722 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1393 u95 95) u123 123),Z3004,(R u1 Z9 1)⟩,⟨(R u65 Z441 65),(R Z1900 u97 97),Z3739,(R u65 Z441 65)⟩,⟨(R u16 Z782 16),(R u111 Z2209 111),Z3982,(R u16 Z782 16)⟩,⟨(R u82 Z1103 82),(R u59 Z2603 59),Z4124,(R u82 Z1103 82)⟩⟩,⟨⟨Z139,Z1478,Z3112,Z139⟩,⟨Z542,(R (R Z1983 u47 47) u55 55),Z3868,Z542⟩,⟨(R u82 (R u65 Z862 65) 82),Z2268,Z4027,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2736,(R Z4154 u115 115),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z281,Z1546,(R (R Z3226 u125 125) u128 128),Z281⟩,⟨Z615,Z2055,(R Z3912 u115 115),Z615⟩,⟨Z949,Z2369,(R Z4050 u96 96),Z949⟩,⟨Z1235,Z2795,Z1235,Z1235⟩⟩,⟨⟨(R Z351 u79 79),Z1752,Z3543,(R Z351 u79 79)⟩,⟨Z704,(R u34 Z2131 34),(R Z3962 u79 79),Z704⟩,⟨Z1023,Z2435,(R Z4077 u96 96),Z1023⟩,⟨(R u82 Z1319 82),Z2946,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1428,Z3017,(R u65 Z28 65)⟩,⟨(R u65 Z449 65),(R u98 Z1936 98),Z3759,(R u65 Z449 65)⟩,⟨(R u16 Z786 16),Z2252,Z3996,(R u16 Z786 16)⟩,⟨(R u82 Z1113 82),Z2690,Z4131,(R u82 Z1113 82)⟩⟩,⟨⟨Z186,(R (R Z1496 u95 95) u125 125),(R (R Z3119 u123 123) u128 128),Z186⟩,⟨Z554,(R u111 Z1999 111),Z3878,Z554⟩,⟨(R u82 Z901 82),Z2276,Z4033,(R u82 Z901 82)⟩,⟨Z1190,(R Z2751 u125 125),Z4159,Z1190⟩⟩,⟨⟨(R Z296 u66 66),(R Z1550 u96 96),Z3339,(R Z296 u66 66)⟩,⟨Z622,Z2059,Z3921,Z622⟩,⟨(R Z967 u115 115),Z2375,(R Z4059 u115 115),(R Z967 u115 115)⟩,⟨Z1267,Z2804,Z1267,Z1267⟩⟩,⟨⟨Z391,(R u98 Z1826 98),Z3594,Z391⟩,⟨Z716,(R u98 Z2152 98),(R (R Z3966 u79 79) u96 96),Z716⟩,⟨Z1053,(R u111 Z2466 111),(R Z4108 u115 115),Z1053⟩,⟨(R u82 Z1329 82),(R (R Z2960 u123 123) u125 125),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1440,(R u63 (R u59 Z3025 59) 63),(R u65 Z115 65)⟩,⟨Z486,(R u98 Z1943 98),Z3803,Z486⟩,⟨(R u16 Z793 16),Z2257,Z4014,(R u16 Z793 16)⟩,⟨(R u82 Z1120 82),(R Z2695 u115 115),Z4137,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1504,(R (R Z3199 u61 61) u64 64),(R u65 Z231 65)⟩,⟨Z595,Z2040,(R Z3897 u79 79),Z595⟩,⟨(R u82 Z909 82),Z2307,Z4039,(R u82 Z909 82)⟩,⟨Z1211,Z2781,Z1211,Z1211⟩⟩,⟨⟨Z320,(R u98 Z1735 98),Z3467,Z320⟩,⟨Z654,Z2063,Z3931,Z654⟩,⟨(R u82 Z999 82),Z2379,(R Z4068 u96 96),(R u82 Z999 82)⟩,⟨Z1274,(R (R Z2883 u55 55) u64 64),Z1274,Z1274⟩⟩,⟨⟨(R Z400 u80 80),(R u98 Z1838 98),Z3639,(R Z400 u80 80)⟩,⟨(R Z720 u80 80),(R u98 Z2160 98),(R Z3972 u79 79),(R Z720 u80 80)⟩,⟨Z1063,(R (R Z2538 u97 97) u115 115),Z4115,Z1063⟩,⟨Z1341,Z2989,Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1469 u31 31) u61 61),(R u63 (R u59 Z3036 59) 63),(R u65 Z127 65)⟩,⟨(R Z509 u66 66),(R u98 Z1950 98),Z3830,(R Z509 u66 66)⟩,⟨(R u16 Z797 16),Z2262,Z4022,(R u16 Z797 16)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2722 u55 55) u61 61),(R Z4142 u115 115),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),Z1534,Z3222,(R u65 Z238 65)⟩,⟨Z611,Z2051,(R Z3903 u96 96),Z611⟩,⟨(R u82 (R Z916 u66 66) 82),Z2329,Z4045,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1218,Z2788,Z1218,Z1218⟩⟩,⟨⟨Z336,(R u98 Z1740 98),Z3536,Z336⟩,⟨(R Z667 u79 79),Z2102,(R Z3946 u96 96),(R Z667 u79 79)⟩,⟨(R u82 Z1009 82),(R u127 (R u111 Z2420 111) 127),(R (R Z4073 u96 96) u115 115),(R u82 Z1009 82)⟩,⟨Z1285,(R (R Z2907 u119 119) u128 128),Z1285,Z1285⟩⟩,⟨⟨(R Z405 u80 80),Z1852,Z3688,(R Z405 u80 80)⟩,⟨(R (R Z750 u31 31) u47 47),(R u111 Z2197 111),(R Z3977 u79 79),(R (R Z750 u31 31) u47 47)⟩,⟨Z1070,(R u98 (R u82 Z2577 82) 98),Z4120,Z1070⟩,⟨Z1381,Z2997,Z1381,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1394,Z3007,(R u65 Z24 65)⟩,⟨(R u65 Z443 65),(R Z1904 u97 97),Z3741,(R u65 Z443 65)⟩,⟨(R u16 Z783 16),Z2211,Z3984,(R u16 Z783 16)⟩,⟨(R u82 Z1107 82),(R u59 Z2608 59),(R Z4127 u115 115),(R u82 Z1107 82)⟩⟩,⟨⟨Z172,Z1479,Z3113,Z172⟩,⟨Z546,(R u111 Z1986 111),Z3873,Z546⟩,⟨(R u82 (R u65 Z864 65) 82),Z2269,(R Z4028 u115 115),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2747 u119 119) u125 125),(R Z4155 u115 115),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z287,(R Z1547 u96 96),(R (R Z3227 u125 125) u128 128),Z287⟩,⟨(R Z616 u80 80),Z2056,Z3914,(R Z616 u80 80)⟩,⟨Z951,Z2370,Z4054,Z951⟩,⟨Z1259,Z2799,Z1259,Z1259⟩⟩,⟨⟨(R Z352 u79 79),Z1763,Z3553,(R Z352 u79 79)⟩,⟨Z706,(R u98 Z2145 98),(R Z3963 u79 79),Z706⟩,⟨Z1038,(R (R Z2456 u47 47) u64 64),(R Z4078 u96 96),Z1038⟩,⟨(R u82 Z1322 82),Z2947,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1429,(R u63 (R u59 Z3019 59) 63),(R u65 Z29 65)⟩,⟨(R u65 Z450 65),(R u98 Z1937 98),Z3762,(R u65 Z450 65)⟩,⟨(R u16 Z787 16),Z2253,Z4000,(R u16 Z787 16)⟩,⟨(R u82 Z1114 82),Z2691,Z4134,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1497 u95 95) u125 125),(R (R Z3120 u123 123) u128 128),(R Z190 u66 66)⟩,⟨Z558,(R Z2007 u119 119),Z3879,Z558⟩,⟨(R u82 Z902 82),(R (R Z2297 u47 47) u61 61),Z4034,(R u82 Z902 82)⟩,⟨Z1191,(R (R Z2752 u119 119) u125 125),Z4160,Z1191⟩⟩,⟨⟨Z300,(R Z1552 u96 96),Z3341,Z300⟩,⟨Z634,Z2060,Z3922,Z634⟩,⟨(R u18 Z971 18),Z2376,Z4063,(R u18 Z971 18)⟩,⟨Z1268,Z2805,Z1268,Z1268⟩⟩,⟨⟨Z392,(R u98 Z1828 98),Z3595,Z392⟩,⟨Z717,(R u98 Z2154 98),(R Z3969 u79 79),Z717⟩,⟨Z1057,(R (R Z2487 u80 80) u128 128),Z4111,Z1057⟩,⟨(R u82 Z1331 82),(R (R Z2961 u123 123) u125 125),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1441 u96 96),(R u63 (R u59 Z3029 59) 63),(R u65 Z117 65)⟩,⟨Z491,(R u98 Z1944 98),Z3806,Z491⟩,⟨(R u16 Z794 16),Z2258,Z4017,(R u16 Z794 16)⟩,⟨(R u82 Z1121 82),(R Z2696 u115 115),Z4138,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1507,(R (R Z3200 u61 61) u64 64),(R u65 Z232 65)⟩,⟨Z600,Z2041,Z3900,Z600⟩,⟨(R u82 Z910 82),(R u111 Z2313 111),Z4041,(R u82 Z910 82)⟩,⟨Z1212,Z2782,Z1212,Z1212⟩⟩,⟨⟨Z329,(R u98 Z1736 98),Z3488,Z329⟩,⟨Z663,Z2064,(R Z3934 u115 115),Z663⟩,⟨(R u82 Z1000 82),(R u127 (R u111 Z2411 111) 127),(R Z4069 u96 96),(R u82 Z1000 82)⟩,⟨Z1277,(R (R Z2884 u55 55) u64 64),Z1277,Z1277⟩⟩,⟨⟨(R Z401 u80 80),(R u98 Z1839 98),Z3680,(R Z401 u80 80)⟩,⟨(R Z721 u80 80),(R u98 Z2161 98),(R Z3974 u79 79),(R Z721 u80 80)⟩,⟨Z1064,(R u34 (R u18 Z2551 18) 34),Z4117,Z1064⟩,⟨Z1369,Z2992,Z1369,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1470 u31 31) u61 61),(R u63 (R u59 Z3037 59) 63),(R u65 Z128 65)⟩,⟨(R Z510 u66 66),Z1955,Z3831,(R Z510 u66 66)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2265,Z4023,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2724 u55 55) u61 61),Z4148,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1535,Z3223,(R u65 Z239 65)⟩,⟨(R Z612 u80 80),Z2052,Z3906,(R Z612 u80 80)⟩,⟨Z935,Z2332,Z4046,Z935⟩,⟨Z1224,Z2789,Z1224,Z1224⟩⟩,⟨⟨Z342,(R u98 Z1742 98),Z3538,Z342⟩,⟨(R Z668 u79 79),Z2106,Z3950,(R Z668 u79 79)⟩,⟨(R u82 Z1010 82),(R u127 (R u111 Z2422 111) 127),(R Z4074 u96 96),(R u82 Z1010 82)⟩,⟨Z1286,(R (R Z2909 u119 119) u128 128),Z1286,Z1286⟩⟩,⟨⟨(R u65 Z434 65),Z1866,Z3733,(R u65 Z434 65)⟩,⟨(R u16 Z778 16),Z2200,(R Z3978 u79 79),(R u16 Z778 16)⟩,⟨Z1072,(R u98 (R u82 Z2583 82) 98),Z4121,Z1072⟩,⟨(R (R Z1389 u95 95) u123 123),Z2998,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1423,Z3010,(R u65 Z25 65)⟩,⟨(R u65 Z446 65),Z1905,Z3756,(R u65 Z446 65)⟩,⟨(R u16 Z784 16),(R Z2220 u123 123),Z3986,(R u16 Z784 16)⟩,⟨(R u82 Z1108 82),Z2647,Z4128,(R u82 Z1108 82)⟩⟩,⟨⟨Z184,Z1481,Z3117,Z184⟩,⟨Z547,Z1988,Z3874,Z547⟩,⟨(R u82 (R u65 Z866 65) 82),Z2271,Z4030,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2748 u119 119) u125 125),(R Z4156 u115 115),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z288,(R Z1548 u96 96),Z3335,Z288⟩,⟨(R Z617 u80 80),Z2057,Z3918,(R Z617 u80 80)⟩,⟨Z960,Z2371,Z4056,Z960⟩,⟨Z1262,Z2800,Z1262,Z1262⟩⟩,⟨⟨Z380,(R (R Z1795 u97 97) u115 115),Z3589,Z380⟩,⟨Z707,(R u98 Z2148 98),(R Z3964 u79 79),Z707⟩,⟨Z1051,(R u111 Z2462 111),Z4103,Z1051⟩,⟨(R u82 Z1323 82),Z2948,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1430,(R u63 (R u59 Z3023 59) 63),(R u65 Z31 65)⟩,⟨(R u65 Z452 65),(R u98 Z1938 98),Z3763,(R u65 Z452 65)⟩,⟨(R u16 Z789 16),Z2255,(R Z4006 u115 115),(R u16 Z789 16)⟩,⟨(R u82 Z1115 82),Z2692,(R Z4135 u115 115),(R u82 Z1115 82)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1499 u95 95) u125 125),(R (R Z3122 u123 123) u128 128),(R Z191 u66 66)⟩,⟨(R Z559 u79 79),Z2011,Z3881,(R Z559 u79 79)⟩,⟨(R u82 Z906 82),(R (R Z2300 u47 47) u61 61),(R Z4035 u96 96),(R u82 Z906 82)⟩,⟨Z1192,Z2753,Z4163,Z1192⟩⟩,⟨⟨Z308,(R (R Z1628 u31 31) u64 64),Z3462,Z308⟩,⟨Z650,Z2061,(R Z3925 u96 96),Z650⟩,⟨(R u82 Z997 82),Z2377,(R Z4065 u96 96),(R u82 Z997 82)⟩,⟨Z1271,(R (R Z2880 u55 55) u64 64),Z1271,Z1271⟩⟩,⟨⟨Z395,(R u98 Z1836 98),Z3596,Z395⟩,⟨(R Z718 u80 80),(R u98 Z2157 98),(R Z3970 u79 79),(R Z718 u80 80)⟩,⟨Z1058,Z2488,Z4112,Z1058⟩,⟨(R u82 Z1332 82),(R (R Z2964 u123 123) u125 125),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1446 u96 96),(R u63 (R u59 Z3030 59) 63),(R u65 Z125 65)⟩,⟨Z497,(R u98 Z1948 98),Z3827,Z497⟩,⟨(R u16 Z795 16),Z2259,Z4018,(R u16 Z795 16)⟩,⟨Z1126,(R Z2697 u115 115),Z4139,Z1126⟩⟩,⟨⟨(R u65 Z233 65),Z1532,(R (R Z3201 u61 61) u64 64),(R u65 Z233 65)⟩,⟨Z605,Z2043,Z3901,Z605⟩,⟨(R u82 Z912 82),(R u111 Z2315 111),Z4043,(R u82 Z912 82)⟩,⟨Z1214,Z2783,Z1214,Z1214⟩⟩,⟨⟨Z330,(R u98 Z1737 98),Z3489,Z330⟩,⟨Z664,Z2093,(R Z3940 u79 79),Z664⟩,⟨(R u82 Z1007 82),(R u127 (R u111 Z2414 111) 127),(R Z4070 u96 96),(R u82 Z1007 82)⟩,⟨Z1280,Z2904,Z1280,Z1280⟩⟩,⟨⟨(R Z403 u80 80),(R u98 Z1841 98),Z3682,(R Z403 u80 80)⟩,⟨Z722,(R u98 Z2163 98),(R (R Z3975 u79 79) u115 115),Z722⟩,⟨Z1065,(R u34 (R u18 Z2560 18) 34),(R Z4118 u115 115),Z1065⟩,⟨Z1370,Z2994,Z1370,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1471 u31 31) u61 61),Z3071,(R u65 Z129 65)⟩,⟨Z512,(R (R Z1979 u47 47) u55 55),Z3848,Z512⟩,⟨(R u18 (R u1 Z838 1) 18),Z2266,Z4024,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2726 u55 55) u61 61),Z4150,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z275,Z1536,(R (R Z3224 u125 125) u128 128),Z275⟩,⟨(R Z613 u80 80),Z2053,Z3907,(R Z613 u80 80)⟩,⟨Z941,Z2339,Z4048,Z941⟩,⟨Z1227,Z2793,Z1227,Z1227⟩⟩,⟨⟨(R Z348 u79 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3540,(R Z348 u79 79)⟩,⟨(R Z670 u79 79),(R Z2112 u97 97),Z3952,(R Z670 u79 79)⟩,⟨(R u82 Z1011 82),(R u127 (R u111 Z2425 111) 127),(R Z4075 u96 96),(R u82 Z1011 82)⟩,⟨(R u18 Z1293 18),(R (R Z2910 u119 119) u128 128),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z437 65),Z1888,Z3735,(R u65 Z437 65)⟩,⟨(R u16 Z780 16),(R u111 Z2203 111),(R Z3979 u79 79),(R u16 Z780 16)⟩,⟨Z1074,(R u98 (R u82 Z2586 82) 98),Z4122,Z1074⟩,⟨(R (R Z1390 u95 95) u123 123),Z3001,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1424,Z3016,(R u65 Z26 65)⟩,⟨(R u65 Z447 65),(R u98 Z1932 98),Z3758,(R u65 Z447 65)⟩,⟨(R u16 Z785 16),Z2223,(R Z3988 u96 96),(R u16 Z785 16)⟩,⟨(R u82 Z1109 82),Z2652,Z4129,(R u82 Z1109 82)⟩⟩,⟨⟨Z185,(R (R Z1495 u95 95) u125 125),(R (R Z3118 u123 123) u128 128),Z185⟩,⟨Z548,(R u111 Z1993 111),Z3875,Z548⟩,⟨(R u18 (R Z900 u2 2) 18),Z2275,Z4032,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1182,(R (R Z2750 u119 119) u125 125),(R Z4157 u115 115),Z1182⟩⟩,⟨⟨Z293,(R Z1549 u96 96),Z3337,Z293⟩,⟨Z618,Z2058,(R Z3919 u79 79),Z618⟩,⟨(R Z966 u115 115),Z2374,Z4058,(R Z966 u115 115)⟩,⟨Z1265,Z2802,Z1265,Z1265⟩⟩,⟨⟨Z382,(R (R Z1796 u97 97) u115 115),Z3591,Z382⟩,⟨Z715,(R u98 Z2151 98),(R Z3965 u79 79),Z715⟩,⟨Z1052,(R u111 Z2463 111),Z4105,Z1052⟩,⟨(R u82 Z1325 82),(R (R Z2959 u123 123) u125 125),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1436,(R u63 (R u59 Z3024 59) 63),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z455,(R u98 Z1942 98),Z3801,Z455⟩,⟨(R u16 Z790 16),Z2256,Z4012,(R u16 Z790 16)⟩,⟨(R u82 Z1119 82),Z2693,Z4136,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1500,(R (R Z3198 u61 61) u64 64),(R u65 Z225 65)⟩,⟨(R Z560 u79 79),Z2019,Z3895,(R Z560 u79 79)⟩,⟨(R u82 Z907 82),(R u111 Z2303 111),Z4038,(R u82 Z907 82)⟩,⟨Z1202,Z2755,Z4165,Z1202⟩⟩,⟨⟨Z310,(R u34 (R Z1729 u2 2) 34),Z3464,Z310⟩,⟨Z652,Z2062,Z3929,Z652⟩,⟨(R u82 Z998 82),Z2378,(R Z4067 u96 96),(R u82 Z998 82)⟩,⟨Z1273,(R (R Z2881 u55 55) u64 64),Z1273,Z1273⟩⟩,⟨⟨Z398,(R u98 Z1837 98),Z3614,Z398⟩,⟨(R Z719 u80 80),(R u98 Z2158 98),(R Z3971 u79 79),(R Z719 u80 80)⟩,⟨Z1059,(R (R Z2537 u97 97) u115 115),Z4114,Z1059⟩,⟨(R u82 Z1334 82),Z2965,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1447,(R u63 (R u59 Z3035 59) 63),(R u65 Z126 65)⟩,⟨Z498,(R u98 Z1949 98),Z3829,Z498⟩,⟨(R u16 Z796 16),Z2261,(R Z4019 u96 96),(R u16 Z796 16)⟩,⟨Z1129,(R (R Z2721 u55 55) u61 61),Z4140,Z1129⟩⟩,⟨⟨(R u65 Z237 65),Z1533,Z3221,(R u65 Z237 65)⟩,⟨Z607,Z2044,Z3902,Z607⟩,⟨(R u82 Z914 82),(R u111 Z2317 111),(R Z4044 u115 115),(R u82 Z914 82)⟩,⟨Z1215,Z2787,Z1215,Z1215⟩⟩,⟨⟨Z332,(R u98 Z1739 98),Z3500,Z332⟩,⟨(R Z666 u79 79),Z2096,Z3943,(R Z666 u79 79)⟩,⟨(R u82 Z1008 82),(R u127 (R u111 Z2416 111) 127),(R Z4072 u96 96),(R u82 Z1008 82)⟩,⟨Z1282,(R (R Z2906 u119 119) u128 128),Z1282,Z1282⟩⟩,⟨⟨(R Z404 u80 80),Z1850,Z3686,(R Z404 u80 80)⟩,⟨(R Z723 u80 80),Z2170,(R Z3976 u79 79),(R Z723 u80 80)⟩,⟨Z1069,(R u34 (R u18 Z2561 18) 34),Z4119,Z1069⟩,⟨Z1375,Z2995,Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1473 u31 31) u61 61),Z3111,(R u65 Z130 65)⟩,⟨Z541,(R (R Z1982 u47 47) u55 55),Z3866,Z541⟩,⟨(R u82 (R u65 Z859 65) 82),Z2267,Z4025,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2733,(R Z4153 u115 115),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z276,Z1545,(R (R Z3225 u125 125) u128 128),Z276⟩,⟨(R Z614 u80 80),Z2054,Z3909,(R Z614 u80 80)⟩,⟨Z948,Z2368,Z4049,Z948⟩,⟨(R Z1230 u96 96),Z2794,(R Z1230 u96 96),(R Z1230 u96 96)⟩⟩,⟨⟨(R Z350 u79 79),Z1746,Z3542,(R Z350 u79 79)⟩,⟨Z702,(R Z2116 u97 97),(R Z3955 u115 115),Z702⟩,⟨(R u82 Z1012 82),(R u111 (R Z2430 u79 79) 111),(R Z4076 u96 96),(R u82 Z1012 82)⟩,⟨(R u82 Z1316 82),Z2912,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z440 65),Z1894,Z3738,(R u65 Z440 65)⟩,⟨(R u16 Z781 16),(R u111 Z2207 111),(R Z3980 u79 79),(R u16 Z781 16)⟩,⟨(R u18 Z1087 18),(R u98 (R u82 Z2587 82) 98),Z4123,(R u18 Z1087 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3003,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
