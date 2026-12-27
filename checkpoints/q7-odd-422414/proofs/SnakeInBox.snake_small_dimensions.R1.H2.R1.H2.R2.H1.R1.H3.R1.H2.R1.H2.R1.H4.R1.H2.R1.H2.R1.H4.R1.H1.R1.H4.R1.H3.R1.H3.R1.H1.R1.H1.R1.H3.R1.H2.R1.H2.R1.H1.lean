import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (lf 548875) (lf 102816351084699) (lf 129758144512202) (lf 10201096216)) (node (lf 50031738707979) (lf 15638012041) (lf 139104664576181) (lf 128655075131446)) (node (lf 127005875314855) (lf 133605361377491) (lf 3195139) (lf 15436914790)) (node (lf 1466419) (lf 1135028616360984732) (lf 3424615) (lf 1466419))) (node (node (lf 113261375783055) (lf 103916399599773) (lf 139104127639757) (lf 113260167282716)) (node (lf 990895282651873428) (lf 5436448843) (lf 13872496543863466033208) (lf 136351925076026)) (node (lf 32438747504683) (lf 119311441649815) (lf 3408175) (lf 138554572243056)) (node (lf 7852171315) (lf 128658297356515) (lf 3359091) (lf 7852171315))) (node (node (lf 1728667) (lf 4362575929) (lf 1974385) (lf 10603749406)) (node (lf 4362330137) (lf 100949364644900102929432590) (lf 8255266875) (lf 14630469699)) (node (lf 15906218155) (lf 1117012018962530504) (lf 3350935) (lf 15906218155)) (node (lf 101717107957927) (lf 108203214782563847118798886) (lf 3391869) (lf 101717107957927))) (node (node (lf 14429708439) (lf 12027736542807803314182) (lf 134156727894226) (lf 100067235512366)) (node (lf 811043) (lf 7583965257) (lf 1007727) (lf 14631485530)) (node (lf 96218677297294) (lf 8389369947) (lf 3162451) (lf 96218677297294)) (node (lf 101717107974297) (lf 136905372803303) (lf 102264245534736) (lf 101717107974297)))) (node (node (node (lf 110511187435657) (lf 103366643761306) (lf 1941613) (lf 15369175064)) (node (lf 12550643867) (lf 58829979639883) (lf 8121147507) (lf 138550679928886)) (node (lf 126456052383911) (lf 1744981) (lf 3482023) (lf 16644874360)) (node (lf 11289668611578937106466) (lf 6376087631) (lf 3342697) (lf 11289668611578937106466))) (node (node (lf 114908697043081) (lf 139100905906333) (lf 8855504637150434525356) (lf 15369207836)) (node (lf 1302559) (lf 15906480331) (lf 136905641107641) (lf 1753152)) (node (lf 102816082665643) (lf 118761685827734) (lf 3522863) (lf 102816082665643)) (node (lf 12685058227) (lf 827491) (lf 3539315) (lf 12685058227))) (node (node (lf 14295441557) (lf 614467) (lf 1085497268139327664) (lf 10604027934)) (node (lf 1946361873) (lf 113813078204559) (lf 14020088513050675347548) (lf 15704342595)) (node (lf 15906349229) (lf 104576584825608357357961290) (lf 3178821) (lf 15906349229)) (node (lf 101167352135846) (lf 127008828350631) (lf 3506557) (lf 101167352135846))) (node (node (lf 119307280507029) (lf 127008023109831) (lf 133605831098546) (lf 14362722350)) (node (lf 1876137) (lf 114912858284177) (lf 974943) (lf 16107880560)) (node (lf 62126769446959) (lf 8389369885) (lf 3473755) (lf 62126769446959)) (node (lf 136901614297241) (lf 136904835915945) (lf 14362476560) (lf 136901614297241)))) (node (node (node (lf 112711552868493) (lf 68723839311931) (lf 68726792478797) (lf 133051108442136)) (node (lf 14698143899) (lf 129206509478091) (lf 7986896951) (lf 14362820666)) (node (lf 12416524455) (lf 14564368595) (lf 3522847) (lf 133056342933606)) (node (lf 12550840499) (lf 761937) (lf 3506539) (lf 12550840499))) (node (node (lf 936845489248239752) (lf 4362592303) (lf 7584211023) (lf 133051376877596)) (node (lf 10671571094) (lf 14027432077) (lf 8389615731) (lf 15435874368)) (node (lf 102266259734699) (lf 8120901705) (lf 3522871) (lf 102266259734699)) (node (lf 16443220149) (lf 1876195) (lf 3375481) (lf 16443220149))) (node (node (lf 30238650327047) (lf 1679561) (lf 111830139851395719213367378) (lf 131951999451166)) (node (lf 237585) (lf 113813011087502) (lf 16980549869) (lf 14362984526)) (node (lf 91277957943850287122169870) (lf 120960977617098) (lf 3211591) (lf 91277957943850287122169870)) (node (lf 1515577) (lf 127008761233574) (lf 3408255) (lf 1515577))) (node (node (lf 972878684850667668) (lf 1646665) (lf 66528306159669) (lf 102266795671606)) (node (lf 125356406571176) (lf 1080978823360118984) (lf 778303) (lf 14630559834)) (node (lf 62126769446929) (lf 121510733389981) (lf 3375457) (lf 62126769446929)) (node (lf 1531963) (lf 61030211084331) (lf 131951059927056) (lf 1531963)))) (node (node (node (lf 113810124972175) (lf 68723839311925) (lf 110016824868412175078228012) (lf 100066027552796)) (node (lf 121508719730843) (lf 128656686547147) (lf 66528440295513) (lf 126456320278586)) (node (lf 15637815465) (lf 16443449557) (lf 3326245) (lf 133056611369066)) (node (lf 133603213631667) (lf 63229100089443) (lf 3408241) (lf 133603213631667))) (node (node (lf 1269911) (lf 4228341791) (lf 7449960495) (lf 95668115193886)) (node (lf 2080612377) (lf 1695823) (lf 8255332459) (lf 16643981376)) (node (lf 7315365933) (lf 119311441764505) (lf 3440955) (lf 7315365933)) (node (lf 65424767508519) (lf 1892455) (lf 3539321) (lf 65424767508519))) (node (node (lf 100615985504407) (lf 125358554317000) (lf 134706483716307) (lf 12482723875)) (node (lf 532497) (lf 7583965263) (lf 16980353213) (lf 128656685744206)) (node (lf 96218744414351) (lf 990912328639266970) (lf 3440975) (lf 96218744414351)) (node (lf 66524279136281) (lf 62129454243881) (lf 3539327) (lf 66524279136281))) (node (node (lf 1269787) (lf 15638012103) (lf 112434676543674628493180980) (lf 14362787894)) (node (lf 30239724199943) (lf 133605092925651) (lf 2040049) (lf 131956025983066)) (node (lf 132503030849681) (lf 1135028616763703500) (lf 3309923) (lf 132503030849681)) (node (lf 94905178124558541550665754) (lf 109412288176132714901618730) (lf 95667712540696) (lf 94905178124558541550665754))))) (node (node (node (node (lf 1161964990027087878) (lf 846779546229620890) (lf 129758144512170) (lf 113259898847256)) (node (lf 10671595675) (lf 1663051) (lf 134706483601589) (lf 131953610063926)) (node (lf 127005875364007) (lf 14698602707) (lf 3293443) (lf 15705350250)) (node (lf 63225610018867) (lf 778331) (lf 3457383) (lf 63225610018867))) (node (node (lf 113261375897743) (lf 139100906021037) (lf 139104127639725) (lf 14362574876)) (node (lf 990895282651873420) (lf 7315497035) (lf 13872496543862660726840) (lf 138550948364346)) (node (lf 32438747488267) (lf 118761685926086) (lf 3440943) (lf 136355683172466)) (node (lf 7852204085) (lf 133056343867619) (lf 3391859) (lf 7852204085))) (node (node (lf 1728691) (lf 4362575921) (lf 13577312605488510992464) (lf 113260301500446)) (node (lf 253977) (lf 100949364644899552838074382) (lf 8255135803) (lf 827459)) (node (lf 12685025453) (lf 1117012018828214424) (lf 3375425) (lf 12685025453)) (node (lf 101717107957911) (lf 108203214782563847118569510) (lf 3416479) (lf 101717107957911))) (node (node (lf 14429905047) (lf 118211393167559) (lf 134156727894194) (lf 102266258800686)) (node (lf 10773348927599370633250) (lf 7583965201) (lf 1007711) (lf 1876182)) (node (lf 1450033) (lf 6241869853) (lf 3293523) (lf 1450033)) (node (lf 136901614297269) (lf 132506789404873) (lf 9664200720) (lf 136901614297269)))) (node (node (node (lf 2885902347) (lf 102816283967642) (lf 68727060930667) (lf 126454038577176)) (node (lf 14698127515) (lf 50033081278475) (lf 8121147495) (lf 12482773050)) (node (lf 7046832169) (lf 6241820755) (lf 3514795) (lf 16913309820)) (node (lf 102816619602099) (lf 6376087583) (lf 3359083) (lf 102816619602099))) (node (node (lf 936828446616682632) (lf 1135011022429913260) (lf 9298240007367613317292) (lf 126454307012636)) (node (lf 86441664369572064459407374) (lf 13758980237) (lf 16712016089) (lf 14630469696)) (node (lf 129204361732267) (lf 118211594469526) (lf 3326259) (lf 129204361732267)) (node (lf 16443154611) (lf 860261) (lf 3309941) (lf 16443154611))) (node (node (lf 99516339658901) (lf 680003) (lf 1990771) (lf 15369224222)) (node (lf 4362313753) (lf 114363102478534) (lf 14020088513050675347516) (lf 16107044931)) (node (lf 1433647) (lf 104576584825608357357961242) (lf 3227973) (lf 1433647)) (node (lf 101167352135830) (lf 127558852821190) (lf 3539325) (lf 101167352135830))) (node (node (lf 119309428007049) (lf 117661570236615) (lf 2007157) (lf 126455514972206)) (node (lf 1482925) (lf 132505178595473) (lf 974911) (lf 16242098290)) (node (lf 62125695688721) (lf 139103053766869) (lf 3490139) (lf 62125695688721)) (node (lf 136901614280857) (lf 9150634525732254580904) (lf 119856431841296) (lf 136901614280857)))) (node (node (node (lf 1171471) (lf 68723570860085) (lf 68727060930637) (lf 138548666662936)) (node (lf 120409073901723) (lf 129207314784459) (lf 7986798647) (lf 119859250413626)) (node (lf 15637749927) (lf 14832804051) (lf 3178789) (lf 136354877866086)) (node (lf 133603213615283) (lf 729169) (lf 3244397) (lf 133603213615283))) (node (node (lf 1269909) (lf 4362592287) (lf 7584210991) (lf 136349911810076)) (node (lf 10671571086) (lf 15906611405) (lf 8389615723) (lf 15704342592)) (node (lf 128654538801323) (lf 8120901657) (lf 3211577) (lf 128654538801323)) (node (lf 1499191) (lf 1908965) (lf 3424633) (lf 1499191))) (node (node (lf 10671562903) (lf 1745097) (lf 111830139851395719213367346) (lf 133051511095326)) (node (lf 532509) (lf 1712209) (lf 16980549853) (lf 119860592590926)) (node (lf 91277957943850287122137102) (lf 990912328639266970) (lf 3162443) (lf 91277957943850287122137102)) (node (lf 66524279136309) (lf 1908841) (lf 3441023) (lf 66524279136309))) (node (node (lf 7969822186296669536392) (lf 7047159881) (lf 68727597867093) (lf 12214337590)) (node (lf 1368103) (lf 1728595) (lf 14093861976347205419070) (lf 15369715802)) (node (lf 97318524526737) (lf 139103053766813) (lf 3490145) (lf 97318524526737)) (node (lf 33539064487979) (lf 109412288176133265261609034) (lf 138548129792016) (lf 33539064487979)))) (node (node (node (lf 113811198713999) (lf 68723839311917) (lf 139104396091627) (lf 102265050841116)) (node (lf 121508719730837) (lf 128657491853515) (lf 66528306077753) (lf 128655343566906)) (node (lf 15637881001) (lf 16443482325) (lf 3162411) (lf 136355146301546)) (node (lf 16308953267) (lf 106993846205060452603936802) (lf 3441009) (lf 16308953267))) (node (node (lf 1466519) (lf 4228309039) (lf 7449927759) (lf 100066161770526)) (node (lf 4362330141) (lf 44535523139655) (lf 8255332443) (lf 16912449600)) (node (lf 11879686315) (lf 136903762043081) (lf 3473723) (lf 11879686315)) (node (lf 65424633258023) (lf 65427989127239) (lf 3187075) (lf 65424633258023))) (node (node (lf 118208171548823) (lf 1630279) (lf 134706483716275) (lf 524323)) (node (lf 319523) (lf 5436465169) (lf 139104664395965) (lf 131955220676686)) (node (lf 96768768688294) (lf 120410617757850) (lf 3457359) (lf 96768768688294)) (node (lf 66524816023593) (lf 66527500755017) (lf 85771570872336) (lf 66524816023593))) (node (node (lf 50031738724379) (lf 14564335817) (lf 136905641320661) (lf 119858981978166)) (node (lf 56628540203047) (lf 14430150867) (lf 16913465584) (lf 133055537627226)) (node (lf 132503030833297) (lf 995415378645057692) (lf 3342691) (lf 132503030833297)) (node (lf 94905178124558541550600218) (lf 130307900334251) (lf 100065759117336) (lf 94905178124558541550600218))))) (node (node (node (node (lf 4764852231) (lf 103366643826858) (lf 129758144315562) (lf 14362542104)) (node (lf 102815008792731) (lf 50033081294923) (lf 9150688575524852891828) (lf 133053121708086)) (node (lf 100067236446375) (lf 16309215443) (lf 3350935) (lf 16108003440)) (node (lf 63225878454323) (lf 778319) (lf 3506535) (lf 63225878454323))) (node (node (lf 5435957263) (lf 139100906021021) (lf 130307900154029) (lf 119857237147676)) (node (lf 8117414155484147122316) (lf 14027432139) (lf 13872496542763149099064) (lf 548928)) (node (lf 58827831894059) (lf 972895731106496662) (lf 3457327) (lf 138554706460786)) (node (lf 7852236853) (lf 133056612303075) (lf 3424627) (lf 7852236853))) (node (node (lf 945853788618670228) (lf 11806208975238779568176) (lf 13577312605488510795824) (lf 14362591262)) (node (lf 253969) (lf 114912858300615) (lf 2072701) (lf 1876035)) (node (lf 15906250925) (lf 1794139) (lf 3522881) (lf 15906250925)) (node (lf 101717107859607) (lf 108203214782563297027211302) (lf 3441021) (lf 101717107859607))) (node (node (lf 118209782210711) (lf 127007486189767) (lf 134156727763122) (lf 11677466670)) (node (lf 1417385) (lf 132505178595533) (lf 1007679) (lf 15436791910)) (node (lf 35737416622125) (lf 68725718605853) (lf 3359067) (lf 35737416622125)) (node (lf 101717107875993) (lf 132506789404841) (lf 9664225296) (lf 101717107875993)))) (node (node (node (lf 95118293082253) (lf 1548349) (lf 62129722712141) (lf 128653061865496)) (node (lf 120409073885339) (lf 99740291179273090748661770) (lf 8121147447) (lf 12482797626)) (node (lf 7046897705) (lf 7852433491) (lf 3547567) (lf 128658296356966)) (node (lf 12282405043) (lf 6376071249) (lf 3391851) (lf 12282405043))) (node (node (lf 936845489248256140) (lf 4362592315) (lf 7584211051) (lf 128653330300956)) (node (lf 87421510402190) (lf 14832771277) (lf 16712016057) (lf 827456)) (node (lf 129205167038635) (lf 1777753) (lf 3359031) (lf 129205167038635)) (node (lf 12685090997) (lf 893029) (lf 3342709) (lf 12685090997))) (node (node (lf 117108525703317) (lf 811075) (lf 67627817787491) (lf 126454441230366)) (node (lf 237593) (lf 114363102478478) (lf 14020088513050675216444) (lf 16643981379)) (node (lf 25841409253391) (lf 104576584825608357357895706) (lf 3293509) (lf 25841409253391)) (node (lf 101167352037526) (lf 127558852821158) (lf 3359103) (lf 101167352037526))) (node (node (lf 828746454143238280) (lf 126457663258823) (lf 68727597867123) (lf 131953073193006)) (node (lf 1876141) (lf 132505178579089) (lf 909407) (lf 16644751480)) (node (lf 62126769446957) (lf 121510733455517) (lf 3539291) (lf 62126769446957)) (node (lf 136901614182553) (lf 9150666052578913616040) (lf 15369109520) (lf 136901614182553)))) (node (node (node (lf 43433863667727) (lf 68723570860077) (lf 68727060930605) (lf 86871887822876)) (node (lf 14698373275) (lf 129207314800843) (lf 2039929) (lf 12483076154)) (node (lf 12416589993) (lf 16443416787) (lf 3195173) (lf 138553901154406)) (node (lf 16308936883) (lf 1585318752055656528) (lf 3309933) (lf 16308936883))) (node (node (lf 1466517) (lf 4228341815) (lf 7449960551) (lf 138548935098396)) (node (lf 10671538318) (lf 14832738445) (lf 8389615707) (lf 16107044928)) (node (lf 128655344107691) (lf 66526426767385) (lf 3359035) (lf 128655344107691)) (node (lf 31339772796967) (lf 1941733) (lf 3449251) (lf 31339772796967))) (node (node (lf 12282175639) (lf 1745101) (lf 111830139851395719213236274) (lf 136350046027806)) (node (lf 204817) (lf 5436465229) (lf 16980549821) (lf 15369617486)) (node (lf 91277957943849737030778894) (lf 120960977617050) (lf 3359055) (lf 91277957943849737030778894)) (node (lf 66524816023607) (lf 66528037642343) (lf 3473791) (lf 66524816023607))) (node (node (lf 972878684850667656) (lf 14027399367) (lf 68727597867061) (lf 12214362166)) (node (lf 30239724216359) (lf 1522279351851835458) (lf 2072825) (lf 126458467762266)) (node (lf 132503030849709) (lf 139103053717661) (lf 3514795) (lf 132503030849709)) (node (lf 33539064422427) (lf 109412288176133265261609002) (lf 85772107743256) (lf 33539064422427)))) (node (node (node (lf 113811198828687) (lf 68723839311901) (lf 132507057873101) (lf 10469507100)) (node (lf 846763051944411276) (lf 128657491869899) (lf 13872496543863466164312) (lf 131953878499386)) (node (lf 15637749897) (lf 9003002018649834406036) (lf 3326251) (lf 138554169589866)) (node (lf 16308986035) (lf 106994141352965631956762658) (lf 3457393) (lf 16308986035))) (node (node (lf 1728663) (lf 4228309023) (lf 7449927727) (lf 102265185058846)) (node (lf 253981) (lf 100949364644900102929465414) (lf 8255332411) (lf 13825065027)) (node (lf 12684992683) (lf 119311441666201) (lf 3506491) (lf 12684992683)) (node (lf 93696104730989123407855654) (lf 65427854876743) (lf 3219847) (lf 93696104730989123407855654))) (node (node (lf 118209782161559) (lf 56630151028807) (lf 134706483585203) (lf 1876003)) (node (lf 352291) (lf 62127843434513) (lf 1139544861982818492) (lf 136353267253326)) (node (lf 96768768688270) (lf 1810525) (lf 3490127) (lf 96768768688270)) (node (lf 66524816023577) (lf 66527500754985) (lf 86871082516496) (lf 66524816023577))) (node (node (lf 32437673615371) (lf 15638077641) (lf 136905641320629) (lf 15369420854)) (node (lf 100617059377319) (lf 133605361361107) (lf 3162371) (lf 136354072559706)) (node (lf 132503030800529) (lf 1135028616763703452) (lf 3359079) (lf 132503030800529)) (node (lf 94905178124557991190806554) (lf 130307900137643) (lf 102264782405656) (lf 94905178124557991190806554))))) (node (node (node (node (lf 92919001391241) (lf 103366643826842) (lf 129207784521898) (lf 119856968712216)) (node (lf 120407194837147) (lf 58829979623499) (lf 9298276040562678857908) (lf 136351656640566)) (node (lf 126455515512999) (lf 16309248211) (lf 3449251) (lf 16242221170)) (node (lf 63225878470707) (lf 778271) (lf 3539303) (lf 63225878470707))) (node (node (lf 97316510998665) (lf 139100905971869) (lf 139104396091597) (lf 10469810204)) (node (lf 990895282651824268) (lf 14832738507) (lf 16712114393) (lf 13825065024)) (node (lf 90067113590792198824411146) (lf 118761685926038) (lf 3506479) (lf 138555109113976)) (node (lf 12416622771) (lf 1876069) (lf 3506547) (lf 12416622771))) (node (node (lf 10537345173) (lf 581699) (lf 13577312605488242360368) (lf 119857371365406)) (node (lf 532511) (lf 114912858267791) (lf 68727329366109) (lf 15435874371)) (node (lf 12684992653) (lf 50033349713947) (lf 3547567) (lf 12684992653)) (node (lf 828762948696850582) (lf 128108608413863) (lf 3473789) (lf 828762948696850582))) (node (node (lf 1253401) (lf 127008023060679) (lf 1099011914909499570) (lf 11677491246)) (node (lf 1482921) (lf 114912858316945) (lf 974959) (lf 15705227370)) (node (lf 35737416622121) (lf 8389369933) (lf 3391835) (lf 35737416622121)) (node (lf 136901614297257) (lf 136904835915977) (lf 113259361976336) (lf 136901614297257)))) (node (node (node (lf 112710479126669) (lf 35738222026781) (lf 62129722712109) (lf 131951596797976)) (node (lf 12550660251) (lf 120410416455883) (lf 7986896999) (lf 113262180548666)) (node (lf 11879653543) (lf 7852466261) (lf 3383707) (lf 131956831289446)) (node (lf 133602945179827) (lf 761945) (lf 3457387) (lf 133602945179827))) (node (node (lf 936845489248256136) (lf 4362592311) (lf 7584211047) (lf 131951865233436)) (node (lf 87421510402190) (lf 15906513101) (lf 136904835801273) (lf 1876032)) (node (lf 129205167055019) (lf 8120901717) (lf 3408183) (lf 129205167055019)) (node (lf 16443187381) (lf 958565) (lf 3252619) (lf 16443187381))) (node (node (lf 1237015) (lf 11953940565911115726914) (lf 64329148424243) (lf 128653464518686)) (node (lf 4362313745) (lf 114363102445710) (lf 14020088513050138345532) (lf 16912449603)) (node (lf 91277957943850287122169894) (lf 104576584825607806998102042) (lf 3342661) (lf 91277957943850287122169894)) (node (lf 100617260679318) (lf 127558852591782) (lf 3383707) (lf 100617260679318))) (node (node (lf 972861642219094152) (lf 126458200129735) (lf 66528306159701) (lf 136351119769646)) (node (lf 1876149) (lf 132505178546321) (lf 909375) (lf 16913186940)) (node (lf 62126769446953) (lf 139103053766861) (lf 3318163) (lf 62126769446953)) (node (lf 1116994424628740264) (lf 1925227) (lf 128652524994576) (lf 1116994424628740264)))) (node (node (node (lf 96217938927759) (lf 68723570860061) (lf 110016382146554406048989228) (lf 95667980976156)) (node (lf 981886983952629915) (lf 119860593524939) (lf 66528440393817) (lf 15369453626)) (node (lf 11879653513) (lf 14832836821) (lf 3309861) (lf 131957099724906)) (node (lf 12550856883) (lf 1859683) (lf 3375473) (lf 12550856883))) (node (node (lf 1728661) (lf 4228341807) (lf 7449960527) (lf 10603487262)) (node (lf 87421510402190) (lf 8707854109071898132620) (lf 8389615675) (lf 16241279040)) (node (lf 7315267629) (lf 136903762043093) (lf 3391803) (lf 7315267629)) (node (lf 65424767508531) (lf 2007269) (lf 3473785) (lf 65424767508531))) (node (node (lf 14429659287) (lf 1876173) (lf 111830139851395168316571698) (lf 138549069316126)) (node (lf 532505) (lf 5436465225) (lf 16980484317) (lf 126457662455886)) (node (lf 97318524510375) (lf 120960977551514) (lf 3408207) (lf 97318524510375)) (node (lf 66524279136297) (lf 62129454243913) (lf 3506559) (lf 66524279136297))) (node (node (lf 972878684850651272) (lf 14564270279) (lf 112434528969722038816768052) (lf 113261912113206)) (node (lf 56628540153895) (lf 120410953392339) (lf 2072817) (lf 128657491050586)) (node (lf 132503030849705) (lf 139103053652125) (lf 3195235) (lf 132503030849705)) (node (lf 94905178124558541550665770) (lf 109412288176133265261412394) (lf 86871619387416) (lf 94905178124558541550665770)))) (node (node (node (lf 113260302041231) (lf 103916399665309) (lf 132507057873069) (lf 10469531676)) (node (lf 990878240020267148) (lf 1679437) (lf 13872496543863466164280) (lf 133053390143546)) (node (lf 1400875) (lf 119311441748167) (lf 3359023) (lf 136355548954736)) (node (lf 1482805) (lf 133606435250403) (lf 3482023) (lf 1482805))) (node (node (lf 1466523) (lf 4228243487) (lf 7449731119) (lf 10603724830)) (node (lf 2080579601) (lf 100949364644900102929465358) (lf 8255266907) (lf 1753155)) (node (lf 11611234445) (lf 136903762043033) (lf 3522875) (lf 11611234445)) (node (lf 93696104730989123407757334) (lf 108203214782563847118798918) (lf 3375485) (lf 93696104730989123407757334))) (node (node (lf 12282224791) (lf 56630151012359) (lf 133605898215603) (lf 15704342563)) (node (lf 417827) (lf 7583965261) (lf 1007735) (lf 138552290541646)) (node (lf 96768768655502) (lf 6241869909) (lf 3539279) (lf 96768768655502)) (node (lf 94298575369917379513745432) (lf 108807751456828358694338600) (lf 100065222246416) (lf 94298575369917379513745432))) (node (node (lf 50031738740763) (lf 15638143177) (lf 139104664576213) (lf 126456051843126)) (node (lf 127005338443943) (lf 16309199059) (lf 3187075) (lf 138553095848026)) (node (lf 1080961229026328744) (lf 1135028616763637916) (lf 3408231) (lf 1080961229026328744)) (node (lf 103916399648939) (lf 129207851638955) (lf 10201071640) (lf 103916399648939))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1992394c3010645 0xaf2395c16b02e2 0xb64218872d870a 0x10bc21886d68e5f) (w 0x36c07083c08e63 0x1cce13d825881b7 0x1cd616882750599 0x98c39bc3050645)) (q (w 0xefa39cc29104b2 0x10cc335473b8916 0x10f4336466b8e1e 0x15f2335c66b085e) (w 0x31c328473d8b9e 0x1d06063864c8e7f 0x53c2c085b50a45 0x8bc24980fb078a))) (q (q (w 0x148e38986870cde 0x11643a1c057064d 0x98c12c82910802 0xcb426883b708fe) (w 0x1d1e06386548e8b 0x6c3a4c2e70599 0x127c28485b68e97 0x14342a2474d8b06)) (q (w 0xccc06385f68a8b 0xc9c3a280610e8e 0x964148840108b2 0x134427a83b704c6) (w 0x16ca3a2c32d08fe 0x1d1439b474f8b6a 0x9ec1a14745865a 0x100416584590646)))) (q (q (q (w 0x1d4623f84d109ea 0xf2a3a9c50d0b71 0x9fc39b4755873e 0x1d5e182832a8e6f) (w 0x9623acc0570655 0xa4439c875b867a 0xedc3ac84590802 0x147a39cc47f09a2)) (q (w 0x8bc330451f8b9e 0x5c422347598462 0x19342ee842f07aa 0x12923aec59b018e) (w 0x19342fb83d503ba 0xf54245849c8ebf 0x1d8e01d84688ec3 0x182a3b2c3050656))) (q (q (w 0x130c279476781ae 0x143c2e684f28ed3 0x8bc2d884c30ed7 0x18f41c1842f0916) (w 0x194432a863b0ebe 0x1d7e3b380c70c8e 0xcac102806100c6 0xe7c22c845b07fe)) (q (w 0x1ce43a882950eca 0x135427b84f508d6 0x1843af47518e8a 0x1d7e1a88343064e) (w 0x123428385b30941 0x1c4c33f875d03aa 0x1d743a787608ecb 0x1db62e785708ebb))))) (q (q (q (q (w 0x1cfc3b2875d0e8d 0x1d962e785cc8ebb 0x1d841df873d0b61 0x1dbe245842f07aa) (w 0x2d229ac5cf0a69 0xb4c173875d00b6 0x1dc627b84f5059a 0x31c32882e30bb9)) (q (w 0x4c43a5801d0eba 0x1dc416382b7027e 0x1d7c13484f709ea 0x9a427b84f508d6) (w 0xa4426984d1080a 0x4fe1db826304b2 0xf14163c5090b05 0x19b425080fb0b6e))) (q (q (w 0x160e249876f03aa 0x1c7c33781690a45 0x160c34145238cd6 0x23c3a085230ede) (w 0x4fc103812f0cd6 0x135427b84f508d6 0x101408f826904b6 0x9641488401072e)) (q (w 0x4fe26883b704c6 0x444078812b020d 0x183a291c1cf0396 0x1dbc3b3458381ae) (w 0x17403087470b06 0x13d4235813f0a46 0x1014134825b09ee 0xa442688401072e)))) (q (q (q (w 0x116c1db826304b2 0x964148840108b2 0xedc3a2875104c6 0x4fe240847f09a2) (w 0x1a442c1c22f0ed1 0x16de0cd819d0cf2 0x10bc2d8850f0b9a 0x412336c48b0ec2)) (q (w 0x44c078812b0336 0x19be13283d10796 0x1204235866d0dca 0x13dc37484f50dda) (w 0xa5437083830806 0x10041488259027e 0x19b61db847f09a2 0x74429487530949))) (q (q (w 0x41421981cb02aa 0xb3c09580130cd2 0x44c1e9827d01e2 0x9941e883cb01e6) (w 0x9f608f846b076e 0x13cc252c7650b61 0x1d162458761085e 0x8b4261827d0dca)) (q (w 0x10401e82070d22 0x1354235866d08d2 0x1ba427a86ed0902 0xa4412c840309ee) (w 0x1b841c183b708fe 0x134409f8401052a 0x143c2d8849e84fb 0x19b633c85cd03aa)))))) (q (q (q (q (q (w 0xf54217852309e6 0x11ac1db83b90916 0xf2c140806e8a47 0x130c29186e504ca) (w 0xf41038691045a 0x135422e80370082 0x1ba427a86ed0902 0xa4412c840309ee)) (q (w 0x1b841c183b708fe 0x134409f8401052a 0x66c33685b6806f 0x1b9424583d5085e) (w 0x181401b84690cde 0xe0c13e832d0666 0xa5414886e104b2 0x11ac1db84010806))) (q (q (w 0x13d4376848108fe 0x13dc268813f0dd2 0x9960638644806f 0x81213ec29506a1) (w 0x130c3348691025e 0x17341e084f301f6 0x127c2d8850f0afa 0xa06245822f03aa)) (q (w 0x148e02a80d70c09 0x7442dbc74d0781 0x148c0e781cb01e6 0x1b841c182810cf2) (w 0x122c1ea842f04fa 0xe7c22c845b0dca 0x1bb43748037072e 0x13dc27a846b027e)))) (q (q (q (w 0x183201bc4d509a6 0x7440e5413f81ae 0x148e08983ec8503 0xc9c306805d0d01) (w 0x127c196833303aa 0x19b624583d50ec2 0xd52337c30106a1 0xa9439946e5807e)) (q (w 0xcaa3a6c2cf0dd3 0x160c34d47518076 0x66c0ce85cd0d02 0x10bc33685b10a1e) (w 0x1d44134870d0916 0x11a437286f70706 0x13dc38b84d308d6 0xdc37384f50e36))) (q (q (w 0x19b62e785968b07 0xc142c147518b9a 0xa6a2c1c0370dce 0xe41a1835504a2) (w 0x1d4e195832300ae 0x96417380d90bdd 0xc8c3a982cb04f6 0x160c1d0845904d2)) (q (w 0x13d41db80370dce 0x96201bc47f09a6 0x73a2c1c2e705d2 0x17be0cd84690792) (w 0x100a288c50d0a21 0x16bc2c946e7823e 0x106612784190a96 0x72a2a5c0fb029d))))) (q (q (q (q (w 0x116420045938332 0x134c268829506a2 0x175e2eb84f28b5f 0x2ca3a9c20f0c5d) (w 0x81a3aec0b50072 0x8d43b4475f811e 0x66c0ce86730d16 0x143c2e6830508d2)) (q (w 0x10bc24587610b62 0xf2c2ff86b10666 0x1aa413187370e72 0xedc200829104b2) (w 0x1ad423f84d108d6 0xe0c27a86b909ee 0xdc35985af0d56 0x1ce611b86648e6f))) (q (q (w 0xb3c261801b09e6 0x96410282e90d16 0xb2a1ffc29107fe 0x57a1ffc3ff0b06) (w 0x58c395863f003a 0x178c1718447018a 0x166c1e080f307fe 0x143c283857d0b9a)) (q (w 0x1dbc2d885b304b6 0xe0c23583b70ec2 0x122c1ea842f072e 0x1aa43a185fe87ff) (w 0x1ac41ff832d0666 0x1cdc1cf845908b6 0x1ad435c85af0d56 0x13dc27a80370d66)))) (q (q (q (w 0x18fa01bc47f09aa 0x16c1ffc673047a 0x1aa42ff832700ba 0x1a4a22cc32d0666) (w 0x19c222dc4bf0982 0x1c3a26ac22d045e 0x1b822cdc42d086a 0x2441aa45af8706)) (q (w 0x1cae3a682d08dc3 0x19fe245848d0cfd 0x19fc34384930e25 0xe0c1c386468cff) (w 0x8c411686628d0f 0x1d3603280b68e6f 0xfaa3b2c1d50379 0x9121e3c279078e))) (q (q (w 0x6bc24347678422 0x9d413d83288ed3 0x15f6336857c8ee3 0x9d413682e504b1) (w 0x1dce08183cc85cb 0x199433986b107c2 0x2c21f0c6b90d6a 0x18e4334877580b6)) (q (w 0x1de602d86788eef 0x74059477b80b2 0x15ce2ba85728efb 0x15722adc59f0ab5) (w 0x149e293855d8aea 0x15923bfc2350c79 0x1e0e2b887818b9e 0x1e1634984b50d45))))))) (q (q (q (q (q (q (w 0x14da285c50b0a79 0x142c2b547878b86 0x1e263c085be8a17 0x146412785050a9d) (w 0x1e3613482ca8f17 0x1d6a2e9c5d309e5 0x1424292475b8672 0x14b62e7852c8f1f)) (q (w 0x19da3c8c18103f1 0x18fa3c9c6dd091a 0x17523cac22d0472 0x149627985250b3e) (w 0x1434294479782a6 0x1e6608181ce8a53 0x17021b7c36f04b1 0x12c4266479b8b86))) (q (q (w 0x1e7e37180f08f3b 0x3c23d0c549049d 0x123432a47a38e16 0x10c432147a58c76) (w 0x141428c47a78ca2 0xfc102450581c6 0x1ea609485198412 0x2c23d5c22f0c75)) (q (w 0x1ebe04787ad80a6 0xedc23147b18d16 0xc0c19347b38762 0x1ede11d86648f6b) (w 0x2da3dcc12f0809 0x122435b47bb803a 0x123435c47bd8d72 0xfc0e547bf8ce6)))) (q (q (q (w 0x18405847c18162 0x1f161cf84028f87 0x15523e3c0910161 0x1f2e2b887c98b9e) (w 0x1bda2b3c5c30acd 0x116e22d869b0986 0x8e631c82390cc5 0x8e411f82370c79)) (q (w 0x15662da85588473 0x5823e6c103079d 0x10ec32147cf8206 0x10dc32747d18c9a) (w 0x83c31a47d38c86 0x10fc353420f8422 0x8c431c47d58cca 0x8fc33247d78c7e))) (q (q (w 0xf0a3ebc7d70466 0xe1c32247d987aa 0x1f761c3864c8fb7 0x1f7e32983990c9d) (w 0xe1c32547e1870e 0xec41db84608fc7 0x1f9e17d83268fcb 0x10bc38b47e98672)) (q (w 0x65c0e547eb886a 0x14242ce47ed80aa 0x162e2e7858a8a13 0x4940fd459d8b62) (w 0x16d42d247ef842e 0x16862e785a08b4b 0x173e1f9858b0b7d 0x128a3f8c0830161))))) (q (q (q (q (w 0x141c2e247f38b62 0x1f1a283c5b3099a 0x16ec27e45b380c2 0x18f400c85e08b8b) (w 0xccc25047f58d1e 0x1fe601d80b08fef 0x168a3fdc46d0ca9 0x4940aa45a38b86)) (q (w 0x1ffe02f80b08ffb 0x1fec32b48018122 0x3cc0c081c68ff7 0x13fc27e80029007) (w 0x13fe13a826e89fb 0x1662402c0870165 0x13fc16645998f36 0x4ec09a44ff85a2))) (q (q (w 0x14dc2e18520900f 0x1a9c06986208a43 0x202604983548a6f 0x202e1c183850da5) (w 0x17da406c0cd0c29 0x143429f480f83b2 0xda410b84cc8a1b 0x7643fb453f89c6)) (q (w 0x204601e80b08fef 0xe8a409c0fb0789 0x84435343a38762 0x205e29a85be902b) (w 0x190a2aac66d0aa9 0xa54336c385070e 0xe1c2fb48198d0e 0x20760ea863e9037)))) (q (q (q (w 0x115a40fc3870c75 0xdac1b74821830e 0x1b421b7c35106d7 0x15c1924823870a) (w 0x3442ee48258eb6 0xe1c31c48278c2a 0x20ae04a83549053 0x163a416c3870c9d)) (q (w 0x20c629d882f8b3e 0x20ce09e814302b9 0x7e2087c10f02b9 0x20c40fd4835830e) (w 0x170c2c6483787ee 0x7ec41883f48b1b 0x20c628681f687eb 0x2c22f4c0d50bd1))) (q (q (w 0x16ec2b0483980f2 0x16ec2a945618a92 0x20ee20584ce8aa7 0x111241ec0410655) (w 0x16d42c044458816 0x41c08881ca8b6b 0x210613482d0907f 0x962421c2170c39)) (q (w 0x1dc41938845862e 0x98c1654771855a 0x212603080b4908f 0x212e1aa8039064d) (w 0x21360308091015d 0x213e1368277064d 0x962428c7c70c7d 0x10405848538626)))))) (q (q (q (q (q (w 0x215e01f80b090ab 0x81c3454859839e 0x13b427183f490b7 0xe1c42843f589e2) (w 0x18fa428c3830d56 0x2146428838700c2 0x133a42ec03906a9 0x173e27684e30b9e)) (q (w 0xf32428c8510d51 0x444083485f820a 0x20fe41f81ce90c3 0x17c0588863807e) (w 0x143c2df84ce90cb 0xc2e285488a1f 0x6c42434549849e 0x4941fa44db89b6))) (q (q (w 0x17160cc81ce87eb 0x38a433c0390169 0xec41d0478b8f16 0xdf412a837e8743) (w 0xdfe18d846086fb 0xb2a434c2fd06aa 0xa9c1aa486b852a 0x12343fb486d86b6)) (q (w 0x21be0c681ca8fef 0x129627984a50941 0x1742438c48908da 0x13cc1a488738ace) (w 0x21de1c1836110eb 0xa2e142828b0a91 0x11760d5845d0909 0x1592242c093040d)))) (q (q (q (w 0xe52287c3490a1e 0x10c416c82bf0f96 0x10b420583f28a93 0x167c2b445658966) (w 0x6c4102458f8b1e 0x9a4195459f8356 0x12d41b0834c8f97 0xde01b846490f3)) (q (w 0x169a087c10f02c1 0x21ee2b584510aea 0x2d243ec4210801 0xa3c3a4487f8032) (w 0x220e0cc84629103 0x13ca442c2d90885 0x7940e648878ba2 0x17042e185d09113))) (q (q (w 0x170e26485c189e6 0x19822a7c54f049d 0x18c19345d1847a 0x223603280b49117) (w 0xe52447c03b064d 0xefa2e6c5cd0eda 0x17622bec4430afa 0x13cc0fe876d8a1a)) (q (w 0x14c62a385309123 0x223a2a3c21703f1 0x224e23084690632 0x72a44ac26d0645) (w 0x674098489780c6 0x1d463a884f29133 0xf3244dc3d50e75 0x1664264489d8202))))) (q (q (q (q (w 0x125e24c84970886 0x148e1e5852307a1 0x72a2ccc0cd0bf1 0x1fc0fe44a98952) (w 0x227e03f834c83fb 0xc8c195805d0685 0x15362a6824e9143 0x121a451c39708c1)) (q (w 0x229623084690356 0x13ca20cc1370831 0x20c30b45cd8b9a 0x31c06987770c72) (w 0x93e2b0824e8eef 0x13ca2b0c5750ad5 0x8d4331456b8eda 0xc76026831c8aeb))) (q (q (w 0x7e23b6c2970801 0x174431c456b8ad6 0x1cbc2ac85808ba3 0x13cc439834a8ab3) (w 0x18e613483228b03 0xf1a40bc8170999 0xedc3b443c78766 0x121e1db84868ed3)) (q (w 0xfb2214c3b50851 0xed421543ed8766 0xfae1d983ea8857 0x136a22ec3b708b9) (w 0xebc23c44db8636 0x986123826088f3 0xf7a146c2490519 0xebc23b43df8756)))) (q (q (q (w 0x37e06f818888ef 0xbd20c4c3ad082d 0x37409342f58496 0xe76070839c824f) (w 0x1fa2070c0e10735 0xe0c43c439b80ae 0x1d9e1168766882f 0x1fba3b2c22f0ec9)) (q (w 0x12d443b47e9896e 0x21ce3d883fe8fdf 0x143a145c2490515 0x10bc2be450f896a) (w 0x140e28180028afb 0x38a001c5010005 0x145407145018a26 0x38e28b80e28a27))) (q (q (w 0x13ca28ac5d909e5 0x16ec28d44f38baa 0x146e2de85768a2f 0x144a001c5bd0005) (w 0x15bc2b145138b7a 0x140e2b785028ac7 0x14722a6c56f0a99 0x1504295451d8a82)) (q (w 0xe76126839c8a57 0xe72070c24d01c1 0xea4070439d8752 0xe961d883a481c3) (w 0x11721d4c113078d 0xedc26d43c7862a 0x136e246876488bb 0x15222a0c2370fd1)))))))) (q (q (q (q (q (q (q (w 0x159c2ab4549870a 0x151e03d85468adf 0xf6e1ed83dd0f15 0x82c103813d0265) (w 0x16ee0fa83f68aef 0x11a21bfc31306fd 0x2ca18ac463062a 0xb2a2dec01300f2)) (q (w 0x214103429b8536 0x17662b388868bab 0x1f0a3b2c2f31145 0xbcc23247e98106) (w 0x1e4179835490ef 0x9a4030875690f3 0x228e2df84cc8eaf 0x229e20582890a1d))) (q (q (w 0x10aa227c44f0999 0x22ae20388a98282 0x874283c5070941 0x12ec244846d06ca) (w 0x6242a68594915b 0x1d842ce85648313 0x2d22cac46d0732 0x104c3c5459d809e)) (q (w 0x1d442214413882a 0x1e2e2058442882b 0xd222a3c50d0a8d 0x28a43dc4bb10f6) (w 0xbd2019c0a70066 0xa241a4424f849e 0x21d2458c2f3115f 0x98243ac4370512)))) (q (q (q (w 0x15cc1ca4261800a 0x10c416c85cc9167 0x22d602d83268b9b 0x22de1ba837704b1) (w 0x175a45cc26d0651 0x222245dc4890976 0x1ddc2fc48898202 0xc8a2fcc66501ae)) (q (w 0x1cbc1a4825b05e6 0xca401e83228eef 0x22fe13383ca917b 0xe7417a85630af1) (w 0xafc13082bc85eb 0x158e1cf88a484c3 0x11e2460c39f0801 0x11820d1c4a30346))) (q (q (w 0x127223cc47f05f2 0x17419441a38346 0x230e045835488ff 0x212a462c25b0651) (w 0x14142c4484b8602 0x231e13383228b13 0x23261e882790799 0x1db2465c08d040d)) (q (w 0x23361cf88c1054e 0x118a467c19d0415 0x112468c4810326 0x5bc12248d3808e) (w 0x11d4239841303b6 0xc9a0edc4cf099a 0x12f43b54245860a 0xd9e1b3854e8827))))) (q (q (q (q (w 0xdb61b8836d04b1 0x100420382b31151 0x1ba618886e89153 0xcde19d833704b1) (w 0x100420384250261 0x22fe1f388be8677 0x1cce18b82ad0e65 0x21f246ac42104b1)) (q (w 0x145c093487d8526 0x169422845178a02 0xf4c1e548d78ba6 0x236e0cb81ce91b3) (w 0x118a03ac00700e9 0x1e043bb44a98952 0xab412c47778f92 0x1e2e16c878a91bb))) (q (q (w 0x237e23e819308c9 0xf2a45fc39f117d 0xc4413e48e184d2 0x238e0a0813084fb) (w 0xa363d085530519 0xca22a9c1b1040d 0x18e631c8269007a 0x9f23d0c2631179)) (q (w 0x124022427d862e 0x1e76236879c8093 0x1d0a472c2c506a1 0x94c1bd48e785e6) (w 0x5b40b7850491d3 0xf7407b83c082db 0x15342d5847681ef 0xf76153884482df)))) (q (q (q (w 0x5ba23bc6e508c9 0x222a0d2c1a5061e 0x11ec230454d860a 0x69426445ab85f2) (w 0xa443a441a5899e 0x1d2614882ca8dcb 0x1192445c4090891 0xa9c42948eb88d6)) (q (w 0x230e18388c290a7 0x23b602080390f95 0x23be1e5827f0a45 0x81a478c3d5088d) (w 0x142c0fd48f3833a 0x1ca6131872891eb 0x7ea295c52b0a9d 0x16405a48f78a1a))) (q (q (w 0x23ee03d834a91f3 0x17ea291c39f0a45 0x31c06b863b0ef2 0x31c30c863b0fe2) (w 0x23f6339877981a6 0x111247fc12f0415 0x12cc41d4445885a 0x227e261889e9077)) (q (w 0x1d2a209c48f0825 0x19f407849018522 0x241623684509207 0xc5c18c831108ed) (w 0xc143e5429b8536 0xd061a1834100ae 0xd0414dc2550535 0x11de1cb88d88683)))))) (q (q (q (q (q (w 0xe7c18c831108c1 0x43c08481608623 0xfc61f884ca821f 0x201e0af880702c1) (w 0x22aa46cc0ff0799 0x118a455c8c1073e 0x141a483c19308fa 0x1592283c4eb09ca)) (q (w 0x3fc0ad47658eca 0x242e04586149213 0xa3c3ad881b019a 0x1f8c3ed86870cda) (w 0x34430a490d870e 0xcac3b888e4921f 0x244601c835a91cb 0x1a1c12c82f711ca))) (q (q (w 0x244e3f187db0cda 0xb14191873310b9 0xbdc33688e51226 0x1a1c3ed87e304b2) (w 0xb1633682e705d2 0x1a1a173c03906a5 0xba63ed83271222 0x1fec3b7838d0af9)) (q (w 0x19541ea84e90732 0xba418b8350871b 0xba63f1868704b2 0xfd22bec3510d0d) (w 0x18f423487e1042e 0x1e43438095007e 0xfbc20583a107de 0x11ac40b43f58fba)))) (q (q (q (w 0x18f4232821703f6 0xe8c08f8095007e 0xfd441688a9080a 0xacc30a835b00f2) (w 0x20a42be835d06da 0xdbc32b82e90e96 0x1a1c3f184e309e2 0x19b416286510f1a)) (q (w 0x19b43ed88470fb6 0xd6c34342e9858a 0x58c1e9844887eb 0xb1c3f08151077e) (w 0xe8429d84690f1e 0x13c41f781250a82 0x13b63ee84e909da 0x11ac29a85bf0a7d))) (q (q (w 0xe8c08f846503f6 0x13b4416833b080a 0xd4418b82590566 0xc9c31e8615042e) (w 0xe404a803f0116 0x20a432b83f500f2 0x98c009801b06de 0xba416582cd04b6)) (q (w 0x1f8c27184f10606 0xb14336878d0d0e 0x34c42842e98fb6 0xcee343808b0c2a) (w 0x206c1aa836d1019 0xcec14782590736 0xb1418182cf04c6 0x1a1c3ed866d05d2))))) (q (q (q (q (w 0xc5c1aa433b8fc6 0xfd6147835184b2 0x41423280e7090d 0x39e1e583cf074a) (w 0x14b43fd85b10fed 0x3ec23481bf0ca6 0x9fc07387dd0742 0x13a427883f504a6)) (q (w 0x13c00d88291032 0x19540ec803b0072 0x209440d8323066e 0x18c40f87e3051e) (w 0xc0c19d82c90656 0x19b434382e90fb6 0xdcc40641d989ee 0x1f6c191890d06aa))) (q (q (w 0x1f6a164c68705d2 0xb2440d433b80c6 0x19b41318323067a 0x1a1c3ed83030fb6) (w 0xe448683268593 0x9641b582f706aa 0xa3c3ed87e30592 0xb26336868705d2)) (q (w 0x11a419b838d0ca5 0x102c01c803f064e 0x185217bc3030cae 0xdb442885cf043a) (w 0x21a43f0835506ba 0xe8412c830305ee 0x96c13482630fba 0xa3c14187db0fc6)))) (q (q (q (w 0x195c205866d0d0e 0x20b40ec86510592 0x194a17bc2e91032 0xec32a859508d2) (w 0xc8c195832d066e 0x1f8c1dc83a10606 0x1a1c14782830fb6 0xba440c882d0cda)) (q (w 0xb2432b81d90ca2 0x9fc073436b85ee 0x23bc1d2829b0682 0xcac19b833b0076) (w 0xb3c00d83030c72 0x1a1c33687db0fc6 0x39c1b587dc81cf 0xa3c0ec82c905ee))) (q (q (w 0x19b416282e91032 0x35440d40e78d0e 0x1f6c191875b03b3 0xa6e07385dd0fc6) (w 0xb2c39982e70d0d 0xc8c195829b051e 0x1a1c33687db0fc6 0xd4c04588268537)) (q (w 0x243a162c0e70d0e 0x1a1c3f182c506da 0xa6c13180e70bba 0x762162c66d0fb6) (w 0x98c14782590736 0xa6c34382c50fc6 0x39c2ee866d0fb6 0x39e34387db0606))))))) (q (q (q (q (q (q (w 0x39a0ecc4d308c9 0xc4c46e40e7870e 0xca214dc35b06ae 0x9b2162c2cf0dd2) (w 0x213c19542c984ee 0xb9e18084688597 0xba6405809101cd 0x73217bc86d06a1)) (q (w 0x129c243433b8206 0x44c08243418632 0x181a082c3cb07a2 0xdae02d835181ae) (w 0x16c45a8041015d 0x35c2f586070032 0xc8443f438781b2 0xe1e06c83870bd6))) (q (q (w 0xe1c1b5883d0161 0x21442d7880b01ce 0x14840fb436b8706 0x39c3e18822870f) (w 0x101c4718400871b 0xba6174838c879f 0x17a21c6c0d70c05 0x39c174801900c2)) (q (w 0xfd6030860485d3 0xfd2269c26907a1 0xba607382e900a6 0xba407387c706d5) (w 0xb3413a829a85d3 0x244059429b85a2 0x39e1b580e705d2 0x1152174c2690209)))) (q (q (q (w 0x14a40a7436b8b46 0x138e0c381bc87eb 0xec41d988e10e01 0x210416287ca89d3) (w 0x16342bf42c584d2 0x552276c3c507f2 0xcb44624521870e 0xc9c13382f68a5b)) (q (w 0x99c19442f78656 0x73401d81c88a77 0x14fe01e84648393 0x101a137c27904dd) (w 0x18722a0c4030552 0x31c353457d819a 0xb7422345958c86 0x1d643db86728b5f))) (q (q (w 0x8fc11d863a8b9f 0x18fc06285e28c07 0x1a1e04780b08cdb 0x1ba630380c30c8e) (w 0x30c32b80850161 0xd841b186130c6a 0x1ba616c83950dd2 0x19b220fc41f0805)) (q (w 0xafa3acc031018e 0x20c428a476f85b2 0x1ede25b82110f1f 0x1f1e35380150c7d) (w 0x18ea3edc0930415 0x2443d6477f8efe 0x15d611d85748fbb 0x13941a6856f057d))))) (q (q (q (q (w 0x17423f0c4f109de 0x1ea407845d18c06 0x8cc3d546038c96 0xc9c32243ff87fe) (w 0x23ac32947ab865a 0x1eac1b288ad0a0e 0x82c04a80410c8e 0x18540ad81c50382)) (q (w 0x88c110813d0cae 0x74430180f1041a 0x18f40f281e10fae 0xffc0f486550f2a) (w 0x1ea2283c63f0c96 0x1f5c28380f10286 0x18f41ff81e503c2 0x3c2283c64b0f2a))) (q (q (w 0x4a407846038c96 0x79428c87a98d5e 0x1a2c3eb83ff03c2 0x1eae3ca85070466) (w 0x1da23f1c6af01e1 0x1adc3fbc463062a 0x203605e861c9017 0x1a2c3f187ab0442)) (q (w 0x7840f285070466 0x1ec4283c79507fe 0x1aaa3d5c673046a 0x22d435448178512) (w 0x16842d884a1065a 0x1adc236839908a6 0x13940c0819b0086 0x1ac428381d109d6)))) (q (q (q (w 0x73c3d581e90d72 0x20663d5850700b2 0x1fda40dc0590161 0x1adc24a84c50382) (w 0x69c3fb481f88da 0x11b435b881f03de 0x4441f783a1098a 0x42240fc4951032)) (q (w 0x21ea411c8190222 0x209627884eb06c2 0xbcc19582c91169 0x1ac41cc86a9104a) (w 0x125440582890572 0x208c0e0850700b2 0xfbc1d0881f1032 0x7408342c9898a))) (q (q (w 0xb2435380b51017 0x208c088850700b2 0x1f7435542c99032 0xb2628382c9103f) (w 0x1ae4411c1e90211 0xb2640c81110592 0x34630e80d10bc5 0x20660d381ad10b5)) (q (w 0x209633981ef046a 0x4440d381c103dd 0x19cc11a8872904f 0x23c11b868a9053) (w 0x1a2a416c1030cca 0x20b43398235011e 0x20b440d87aa905b 0x1a2a164c2c90a0e)))))) (q (q (q (q (q (w 0x232413547398e72 0x1a2c34385068f57 0x8d442c86728d0f 0x14c28382c90d0e) (w 0x8dc34342c98a0e 0xd9440f46878cca 0x207e058850686cb 0x4ac41982090d15)) (q (w 0x7b433987e3046a 0xf32418c1e903d6 0x7843394833873e 0x20f634587e3046a) (w 0x57c097812b022a 0xd941a6416182c2 0x2442b0861d0d56 0xa0c1e085850106))) (q (q (w 0x100c20283d5072e 0x1f8c0ba81450d6a 0x13bc27584e503c2 0x1e416486b309e2) (w 0x20b4358811101e6 0x1a1c0ab8507103e 0x6b4102868a86cb 0xd9433981ef046a)) (q (w 0x1ae4088868702ae 0x4ac41e4157904e 0x208c0ab4365825e 0x574283881f105a) (w 0x1acc0b0811106ca 0x1aa20abc6870592 0x1ac2164c3b90596 0x19cc0e782c9105a)))) (q (q (q (w 0xfc02087b1046a 0x1a1c40f8157003a 0x20c441241578a0e 0x141c02981568593) (w 0x42441682c880a7 0x584088850700b2 0x7bc0d6820482af 0x8d434584f5104e)) (q (w 0xd9402986bb0ce6 0x1192164c1610222 0x2b424f846b0082 0xe8c1e0873d0b62) (w 0x1ad420183d5072e 0x1ae43588175028a 0x7a40e081030fc6 0x5740ab82c903c2))) (q (q (w 0x584079811106ca 0x141c0e884ef09d6 0xb741b187e0815b 0x13dc30e86ab0d6a) (w 0x4c03c80830122 0x108c20282830f5a 0x7840f287e306ca 0x7435380530d76)) (q (w 0x141c05680170bc6 0x454088815a815b 0x14640d682230fc6 0x19cc11a868b025e) (w 0x2b602986bb015a 0x516111808f0411 0x79434587e3025a 0x19942e7823703c2))))) (q (q (q (q (w 0x14c35d8507015a 0x51410080b0815b 0x7943f1850700b2 0x1d7c02986bb03c2) (w 0x14c35d82230a0e 0x5160f081e50fc6 0x16c4251885508b1 0x13ac1cc83c10e7a)) (q (w 0x11a20abc3d509de 0xe840ab86b710aa 0x73c07981030d62 0x16405686b303a2) (w 0x19940f486b90a0e 0x1aec27b86b5046e 0x141c02c885700a6 0x14e41481450d16))) (q (q (w 0x207a056c4230805 0x14c11785070ef6 0x141c0478670828b 0x514029822f045a) (w 0xb6c17186da82af 0x141c47c815682c3 0x40c16586908593 0x141c00e815700b2)) (q (w 0x1040e78053045a 0x55c02c808f007e 0x16628381450592 0x514283808f0e6d) (w 0x3c2029c05900a6 0x1f2c40540598d2e 0x55e2cc8616828b 0x8dc2fe80cd0c35)))) (q (q (q (w 0x40c029808302ae 0x223408881450596 0x194020803f039e 0x55e39b8738828b) (w 0x51603281450161 0x2c404180c90c31 0x212400b80610bbe 0x8dc33080530bf6)) (q (w 0xaf2064c235028a 0x3542fe42378512 0xb2a15ec0c900a6 0x5c42442c9860a) (w 0x15d415e85e105b7 0x3260a280c90ce2 0x3240a2c08f0f85 0xd6c43682988193))) (q (q (w 0xaf604982088533 0xd9633c823b0cd1 0xd9222cc03b040d 0x18121b2c5d1028a) (w 0x13c61ff87af028a 0x81a283c7f9040d 0x8bc48145758112 0x4bc20345998fc6)) (q (w 0x177e23588768ba3 0x185e33d822f0d55 0xa62334c08f0165 0x17a427842999022) (w 0xd943348017028a 0xd6c021820686cb 0xa0c1448647012a 0xd961b283fe812b))))))))) (q (q (q (q (q (q (q (q (w 0x1932278c12b083d 0x10cc22345e98782 0x5ec0be86028cd3 0x19e6004806e82fb) (w 0x18fa343c4c311f5 0x17da348c5f701ae 0xa241a6473781ae 0xbbe17782588e73)) (q (w 0x10523afc26d1179 0x9fc1f644158816 0x191a3bdc4af0236 0x1f2c32647c386c2) (w 0x1e9e32887a7085e 0x9fe13f82770ea9 0x13cc3f0c55b0e5d 0xe240cd877f0f4a))) (q (q (w 0x230432382830986 0x192c452842110fa 0x11a40ce863d0622 0x3fc1e747f9873e) (w 0x11f40ce86031017 0x20461cf846108d2 0xf3240fc3e90799 0x67430183e51016)) (q (w 0x230420388ab0282 0xfb442f480b873e 0x19121f6c0e50256 0x203c24f482384d2) (w 0x1dac3fc85b100e6 0xd141c484c3052e 0x11ac411864304b6 0xd1632a839f08c2)))) (q (q (q (w 0x1e9c1a282f70c8d 0x46c08e826b0ca2 0xf3446483d307ca 0x192c301813101fe) (w 0xd1631e8823073e 0xa5c27b82551149 0x9e413583ed05ee 0xd14072812b10be)) (q (w 0xec31d87a50efe 0x6540cd803f006a 0x208c1cf864b0086 0xc1c3b64279833a) (w 0x11a4182826b04a2 0x208c1cf83fd04f2 0xd16183829684f3 0xd1423084d11149))) (q (q (w 0x100c411864b04a6 0xf961cf82790a82 0xfc01d82f704d5 0x96418a882305fa) (w 0x192c13c854107ca 0x9e42a08297073e 0x202a13cc823073e 0xbe423c84610906)) (q (w 0xa5e1cf8255062a 0xc1414b88d51149 0x9e4460839f0c96 0x12dc27942798c8a) (w 0xbf61338644852f 0x13e4455427984f2 0x9e44118251068a 0x9ae411830504d6))))) (q (q (q (q (w 0x180c1f488110799 0x9e41cf88c10282 0xf3407f8898868b 0x9e41cf860307d2) (w 0x18542a3855e87cb 0xfc01a80a50e5e 0x12d40c0864304b6 0x4b4095863d0472)) (q (w 0x13e432883e5027a 0xa4c15382ab0c8e 0x9642a083450506 0x11f423d88230c96) (w 0xbf41cf846904f2 0x1912052c65704d6 0x9ae2308239860a 0x9e427a839f014a))) (q (q (w 0x10741f18258814b 0xaae23e826a84f3 0x120c24082391149 0xe7c32582ab04d6) (w 0x4160cd810484d7 0x4ac082823908d1 0xf44089826b0c06 0x4160528755073e)) (q (w 0x9e430181950629 0xf44089864b083e 0x41420180a50eaa 0x11ec2914239873e) (w 0xf9c12c426b84a6 0x180c211826b114a 0x192c021819508c2 0x2943aa83d10226)))) (q (q (q (w 0xe7c08285410806 0x108c243426b8472 0x120421542798c06 0x9641f3827901d6) (w 0x8e41358463062a 0x44c08284030a82 0xe7c052875507a2 0xa5416640a58c96)) (q (w 0x18f425b865681d7 0x44e11a88fc820b 0x216211ac3330c09 0x8d4376423980be) (w 0x9ae2cb8442846b 0x194a13cc041064d 0x13b2155c64d014a 0xbf627784eb09ca))) (q (q (w 0xd1606380d90bb9 0x10121f1c11f0809 0xd1433643e5855e 0xe2e1c5889e868b) (w 0x3da1f3c4311109 0x10c43b740f7891a 0x107e21885ae87d3 0x93a211c7e51149)) (q (w 0xebc0b7424f8496 0xa36124828c82df 0xa6223dc0a90eb1 0x12fc43a42998122) (w 0x120611687b688fb 0x10521edc3ab07b5 0xe143744415885a 0xfa61c283e88907)))))) (q (q (q (q (q (w 0x21c2276c4370f15 0xe142e645478962 0x11f61c4847c8abf 0x118a20ac4b30829) (w 0xb2a18ac315090e 0x40c05b85af803a 0x72c0e48043007e 0x8b402f86a90192)) (q (w 0x7c40ab87950226 0x44e04187fe816f 0x77a0abc0630c89 0x1f020efc5130a66) (w 0x17c05a422d80be 0x14ce09884028a27 0x144a1efc58907bd 0x5c05a4513803a))) (q (q (w 0x100c2a0842a8b13 0x173638480f08857 0xfe22eec7ab07a1 0x3240e5466d8512) (w 0xe408381c68dd3 0x71e02e81ca820f 0xfe2376c1990fed 0x11b4385458f8b1e)) (q (w 0x1d5607887090e0e 0x3c23acc3b101e1 0xf5424f476f8316 0x1e2e18084608eff) (w 0x65c46d80390405 0x1e56094815b0286 0x18f41ff81570b89 0x55c46d45c5816e)))) (q (q (q (w 0x1dbc0ab81ce8f4f 0x18f41ff81290c96 0xffa3d5c7d7016e 0x1e9e05b863d0f4e) (w 0x25605b80950c79 0x1fec1ea84f70ca1 0x74427584a10946 0x11bc29547b78caa)) (q (w 0x139422b845101be 0x190a06fc0b709d6 0x96c141809505a2 0x1cf42c583c507f2) (w 0x180c0d687b70b62 0x1e9c07980fd02b2 0x47c27784eb09ca 0x18f4097864f0252))) (q (q (w 0x2561ff87d7016e 0xffc04a87730c99 0x18f4097844b074a 0x17a204ac7d7016e) (w 0x16c407981030e7a 0xf4c08d84a30f56 0x1f5c1ff84ef09d6 0x118a0acc65503a2)) (q (w 0x40c30183a1035e 0xffc0cc85c501fa 0x18f43eb8129025e 0x56404a41af816e) (w 0x4a407e860303c6 0xffc081864d0fbe 0x1f5c05b863d025e 0x168c06f40958896))))) (q (q (q (q (w 0xbf4323857f050e 0x96c1798303078a 0xcb419a8329064e 0x78c3ef8655012a) (w 0x714301864d033e 0x190407980fd0206 0x8bc27784eb0c92 0x193c094811f0c7e)) (q (w 0x1f5c05b863d025e 0xffc22580530bee 0x18f204ac6450f4e 0xd9a06fc0b706ca) (w 0x9dc42241598a0a 0x18520cfc3270656 0x180c11082878196 0x17dc05b863d035a))) (q (q (w 0x1e52168c63f00a6 0x18f409482050382 0xbf616887d7016e 0x1bb404ac0950ca5) (w 0x18f409784c50742 0x73a19ac7d7016e 0xcd41b3c1030072 0x2dc31e8205040e)) (q (w 0x1dbc30181e30fae 0x18f432582d105fa 0x6bc04a42d1816e 0x2dc31e8205012b) (w 0x192c3ca876e835f 0x81605b863d0fae 0x88e0d682230c05 0x88c0d781c10409)))) (q (q (q (w 0x2dc31e82d10cae 0x44404a815a835f 0xd940d787d7022a 0x72a04ac0b70c7a) (w 0x2dc31e819702ae 0x1e7204ac0df012a 0x133206fc4b10b82 0x16fc088c34b0bbe)) (q (w 0x12d42eb876b0ac2 0x37e24480de82af 0x6be25a876b1145 0x7060f181e70eb1) (w 0xb0a0f1c5531105 0x20da102c8bb0aba 0x2dc26081250872 0x12f425c869a8447))) (q (q (w 0xbf605b84e285a3 0x3c211bc437046d 0x149c15f43358e02 0xfd428a445182a2) (w 0x21b40cf835487eb 0x2dc14b44a38602 0x138e05b856a852f 0xf0624f844d0781)) (q (w 0x1da2056c12d0159 0xbac224444d8632 0x139601d853e893f 0x28404e800f06f1) (w 0x13be119809489d7 0x1baa11fc23f0129 0x10e436c452b8922 0x45c0bf453f887e))))))) (q (q (q (q (q (q (w 0x1a3a08bc02d0056 0x223a0bfc0b706ca 0x23d41a645538086 0x39c3b5456b8986) (w 0x170604285068aff 0x14622e2c473049d 0x4bc201842b0292 0x177e08181c88a33)) (q (w 0x53a215c11f0855 0x14c3f64387870e 0x1bb60ce85748bd3 0x18143b4c0830f59) (w 0x34c06b86450c46 0x23fa311c6a9018e 0x40c0cb88db0072 0x1e56183882a8c8b))) (q (q (w 0x81a059c0170165 0x1f427e47a7832e 0x1eae07f881e80fb 0x1d9a3d6c8f70a29) (w 0x1e43dd47b782c6 0x1e6c2b381108f77 0x14602884fc8223 0x13f608f80f302b5)) (q (w 0x5723e0c3630d0d 0x12f441a47f78026 0x6ec0fb47f9816e 0x147c29a80b7029e) (w 0x6dc0dc83868377 0x2dc0dd85430ece 0x6f20dbc211096e 0xe520dcc1d701ea)))) (q (q (q (w 0x4943c741bb8662 0x114a0dec0b70872 0x15e407180e108e2 0xd8403f811081c3) (w 0x2dc03f8791096e 0xa241c540e3896e 0xbb617682ee8223 0x2272177c00d0059)) (q (w 0x9741df43878236 0x72607e81c88a3f 0x14d62cd87eb0e19 0x15e625984b50ded) (w 0x13322cdc4b10df5 0x1012266c361096a 0x12d42cd4425884a 0x12cc25887188b37))) (q (q (w 0x1f4c05287d08f1f 0x4b60968424814b 0x109621b842d0db5 0x5842f382d90be1) (w 0x1bfc25d872482c3 0x10f436b459b8b36 0xd840d745e7887e 0x1c0f68072835f)) (q (w 0x12ec25f871880e7 0x1d463a886688be3 0x124c21e80fb0f2d 0x1e5e3f287068f23) (w 0x195a383c70701e1 0x11f436447c38f86 0x138a3e9c24b0d82 0x12dc37f47eb8302))))) (q (q (q (q (w 0xebc1d5849c9017 0x18642468632901f 0xbbe0bd82ee8c33 0x17c437b84b90df5) (w 0x28e00680a28be3 0x28a408c00f013d 0x130c40540a38452 0x1d60f280749017)) (q (w 0x63e0f0818f038d 0x138a40fc1970ae9 0x1892411c491030e 0x12e4329482581a6) (w 0x34c06c85da904f 0x124c24882aa8bb7 0x6ee16b81ba8557 0x15e437f84bf0e39))) (q (q (w 0x1b6420586da85af 0x240c0ea85cc8af3 0x1954245864c9053 0x58c009802c9057) (w 0x8ac0a3809e905b 0x20c623688d6828f 0xe2a0fec12503f9 0x163e21c81250b1e)) (q (w 0x3c241ac7890991 0x124431d413b8276 0x130438c48378ca6 0x115a168c2d10d3e) (w 0x12e438e4347868e 0x1bf4246867a8e33 0x193c260863c907b 0x211625b869a9083)))) (q (q (q (w 0x211e26084b30d45 0x1c9e344848d0e4d 0x212632784b30cad 0x14821acc28306b1) (w 0x12f44114521824a 0x213e25e86529047 0x18ea3c2c80b0f09 0x130c32342ab8556)) (q (w 0x12dc3d1480b8c7a 0x12dc392485180b2 0x12c434f4857897a 0x1ad242bc8570d46) (w 0x1a7a42cc60f01ae 0x17fa34fc4bb0986 0x1bea42dc0c70186 0x1a7e34f8693097a))) (q (q (w 0x17f237dc0c70e6d 0x1c7a39bc6070986 0x182a38fc683091a 0x18422fdc5fb0926) (w 0x1f8a303c6070976 0x209c327460b844e 0x1ce625f8738904f 0x8222f6c5ed01e1)) (q (w 0x15e4267485d810a 0x211c42245798dbe 0x1e3c38c8724908b 0x211c422871c8e33) (w 0x95612a83428e4b 0x1c46244848b0e21 0x1c44389848f0e45 0x1c4e1d983ca8e23)))))) (q (q (q (q (q (w 0xd0a3c7c76b0fe5 0x1fce193832b04ee 0x9aa422c3d50f1d 0x1d142af876b098e) (w 0x9ae16c848b07aa 0x77a263c1990ae9 0x154437410d821a 0xb8c0b5866883bf)) (q (w 0xf543a8416b87aa 0x11c03645758916 0xb8e17184448cd3 0x1e8a3a8c40b0b85) (w 0x122c38048478962 0x21b641d86f890d3 0x82437c48b0e35 0x19405880b511da))) (q (q (w 0x1ba603286e88043 0x7ea0fcc0b703f1 0x2dc0fb41fb816e 0xbf624882fc83ef) (w 0x1f0211bc389046d 0x2dc20947c18706 0x62e0c581e28827 0xf7a0dcc48d0371)) (q (w 0x37428b41e38756 0x41e01f81068757 0x15aa0c4c3ad0311 0x13040de43df816e) (w 0x6de27381b6837b 0x7f228bc23b0f21 0x130c2c741fd897e 0x163e05b88908ad7)))) (q (q (q (w 0x1eb2228c43f08a1 0x10e42904791816e 0x8161c482048a43 0x38a070c48901c1) (w 0xe7c23040e38706 0x21c6217889a8f5b 0x6ea0dcc23b0371 0xe2439c41bb870a)) (q (w 0x7f605b81fc870b 0x14820d7c383035d 0x23c3ff43838982 0x14860a080f08713) (w 0x1ce630684c10bf9 0x17ae2f084c30bd5 0x1b6a439c18103f1 0x1b6e398870f0876))) (q (q (w 0x5760ae83fd09fd 0x1ba21fec42f1089 0x113423344ff832e 0x15340cd832b0792) (w 0x113603283050472 0x8b2233c8c704b1 0x2543a2444d889a 0x1ba632886550c9a)) (q (w 0x1bd20fec18103f9 0x18f234cc6990986 0x12f43834731909e 0x65c44b405980b2) (w 0x326064822c8e0f 0x1fca2c9c0630b25 0x66c03184650632 0x1ed218cc3050a9a))))) (q (q (q (q (w 0x216c348474580c6 0x17f2427c389108b 0xc5243ac68b01ae 0x18c41f418b8316) (w 0x11b40d74315832e 0x1fb443088da90ef 0x1cfc35a47ed80aa 0x21ee02181ce90c3)) (q (w 0x31c2ba88650c99 0x207a43ec1690726 0x2f404a481f844a 0x207c30e884f0f5e) (w 0x8cc1c48094903f 0x186a40fc4fb103e 0x21d4069881b0106 0x207c3458233012a))) (q (q (w 0x12fc3554233816e 0x23c1128506903f 0x334422861d109f 0x8943d3487f8bfe) (w 0x18fc05e861d0f4f 0x22430e48839036 0x220c047863f017a 0x17d243fc4fb10fe)) (q (w 0x34c06b8845109e 0x1852441c87f09f6 0x220c27d881b0f4e 0x220e43f80c701a6) (w 0x220c04780890c29 0x21fe43f80d3018e 0x1ed2441c8b70145 0xccc31185ff00ba)))) (q (q (q (w 0x182c0504333865a 0x1c00488b70146 0x8a404e460b8d5e 0x7840f280f1001a) (w 0x1874023860b00da 0xd1431f8055017a 0x79635787ff108a 0xa541e7460b89f6)) (q (w 0x28411380f0879f 0x1c00488b70146 0x15433480a3808e 0x21141a2864b0c2a) (w 0x122c3c781d10ffe 0x1ffc40547b587aa 0x15d41c987b4910b 0x1cc41b988c28f6b))) (q (q (w 0x1932442c7ff110a 0x1ffc30a88850f6a 0x182c0b480d3018e 0x8cc2fc866b09f6) (w 0xc9c311460b90fe 0x1c08347b5865a 0x8b442280970cd2 0x203431f40978072)) (q (w 0x2036048808b020f 0x7440b580970bc5 0x130c3b5878f0b2e 0x1043da880d0d56) (w 0x1a2c24583d50072 0x25e2fc866b0d62 0x7e2406c87d0bf1 0x14343fa81531006)))))))) (q (q (q (q (q (q (q (w 0x74412082d90a52 0x122c1fe85750a2a 0x4c06380d902d2 0x1fd4041862a8feb) (w 0xe40698079016a 0xd2c186828c8feb 0x22c323428d869a 0x48c092828d0c2a)) (q (w 0xb7c17085610f22 0x175c120839105b2 0x192437483fd0aea 0x1fd4326882b0c7a) (w 0x5a403c866b101a 0x25c06380d30bf2 0x906119887f0c16 0x904432890b1015))) (q (q (w 0x182c04b80d3018e 0x194204bc87f0466 0x34c063862f0226 0x25e04b82418d6a) (w 0xa3609781970415 0xb7e35984b90d6d 0xb8634584c30d55 0x66c18381d906a9)) (q (w 0x76634584bd0d6e 0x3cc0e883970b6d 0x73c0e5846908d6 0x31c30a430d88ca) (w 0xd52083c10701a6 0x220c3f1457586e6 0x220c30145b78d5e 0xcf42db80c70c96)))) (q (q (q (w 0x3f41e1825b0652 0x174083834501e6 0x1d0435843c3908a 0x77c1e181cc8b6f) (w 0x182e3ff884500aa 0xff41e1887b0f69 0x188c30581d103c2 0x10bc1ea85d30b6a)) (q (w 0x1ffc42280550916 0x8cc27d87ff0b6e 0x1042d743c3812e 0xf0c311805f016a) (w 0x2240834097812e 0x122c14083fc8b5f 0xe402087b50b6e 0x8cc1e18097007e))) (q (q (w 0x1a641ea830c812f 0x10404882338d3e 0xe243ff803f0072 0xb82140c4df09c2) (w 0x1e9c44280c703b2 0x31c17041d9820e 0x1040458232861b 0x7642d7803f0072)) (q (w 0x138426f8281020e 0x96204bc4fb012e 0x7661cd875b0f42 0x8da04bc0970481) (w 0x44c32a42338ade 0x1ae406980c70c66 0x10d43594097812e 0x13dc0c542418d62))))) (q (q (q (q (w 0x664105812f0742 0xa0627b86ba8317 0x127426583d31115 0x2dc277868a8713) (w 0x1aec1b4861c8787 0x193421a864e86d3 0xfc02084688997 0x206c13286a88adf)) (q (w 0x1fec46b4235846a 0x182e3ff87d684cb 0x18f43fd8211035d 0x191c329863f0cae) (w 0x1aac43b86ba8c2b 0x13ac063820d0d6e 0x19ae08383450c2a 0xc54023839b09ee))) (q (q (w 0x41c2db843d0c46 0x182c2fc87ff108a 0x218a305c711012e 0x1ba6305869980be) (w 0x2114311805d10c5 0x182e30586e90e83 0x188a186c30d1015 0x1540238045060a)) (q (w 0x1ffc42281070336 0x1a643a0460b8c16 0x15d435d460b8c16 0x20043f688448d33) (w 0xa401383888dd3 0xdb4050809f041a 0x151c0e886690012 0x16fc27b86bb08da)))) (q (q (q (w 0xccc25e84130b62 0xd14357868b0d6e 0x17e42db843d0916 0x211402380550fae) (w 0x182c3748801020e 0xa3c1a94027812e 0x1d143ad835d0596 0x84431180df0606)) (q (w 0x194c31e84f70cae 0x1ba401380c70c96 0x10f4422809700aa 0x20043eb85f90b6e) (w 0x15446940278c16 0x211401383070336 0x22c3058801020e 0x9e3058801020e))) (q (q (w 0x20c2147c37f06f1 0x90435986bb0732 0xd4e38c848b0d6e 0x194c26587df04c9) (w 0xbcc2f48353018e 0x65c3d38719008a 0x1542db848b051a 0x9960838845008e)) (q (w 0xa8c3da83db0939 0x170c109821505e6 0x11b406f84170696 0x19ac35d830906c2) (w 0x1fc35b865b0d4a 0x16c431f86ab0d16 0x122c44385670ed6 0x1122146c3c3061a)))))) (q (q (q (q (q (w 0xb3c0ec815d04de 0x57600d82eb0dca 0xa34120843b0d4e 0xd140bc86af03ca) (w 0x41c422804700aa 0x9c3ff85b704ca 0x13dc30a41d9812e 0x9940ec80c70786)) (q (w 0x9c3ff85b70916 0x5743e841e5812e 0x31c32581e50996 0xd140bc884503b2) (w 0x5763ff8097004e 0x94415683eb0891 0x340a4809f06f2 0x3f40f084eb0456))) (q (q (w 0x1140e781cb05fe 0x57427b818b0336 0x41c0bc8055008e 0x9c3ff8845068a) (w 0x176c068415d812e 0x20c05a801701a3 0x6c01741d98072 0xb2c1cd82e500d6)) (q (w 0x5e444b832b064e 0xea41da849e805f 0xcac165802f039e 0xa841ed402f82f2) (w 0x11d42398395082e 0x12943c785710ace 0xd84245876b110e 0x104017862283cb)))) (q (q (q (w 0x21141a2803f0072 0x25c013815d03b2 0x192c06386ae805f 0x20040c5826482bb) (w 0x62e04b8027005e 0x1acc00384f101e1 0x114c0e883990cd2 0x604245846d0a8e)) (q (w 0x154022818d0d32 0xc0c31141d9808e 0x174c2d281d904cb 0x76634584bd0916) (w 0x1a9c00d82eb01d5 0x1adc0ec82410876 0xb2a075c3a30666 0x844311838905d6))) (q (q (w 0x5e42ba87fb0cae 0x16c439880550916 0x18f432984130b7e 0x5741e180eb018e) (w 0x9c4228345020e 0x20042db818b012e 0x7660178265005e 0x8d619687450469)) (q (w 0x1f4414a801b0535 0x3ac06381d90996 0x8d40c583c30b6e 0x21141a2810702ba) (w 0x9c0178801012e 0xc1c0cd8044804f 0x211402a8047004e 0x22c0178801020e))))) (q (q (q (q (w 0x9e0178801020e 0xbe3c3821101c5 0x11a2071c0930e99 0x23ba075c19b060a) (w 0x40c11c418b8e26 0x108a010c02103b3 0x9961d08235860a 0x8d61d0837f0469)) (q (w 0x2252137c05b0b11 0x215445a428d860a 0x184122429b80b6 0xa8e18386e08543) (w 0x1a02172c70504b1 0x8cc1c242ff891a 0x109421887168467 0xcce43686f6860f))) (q (q (w 0x191c321847d0c9d 0x39c03f834a86a7 0x1b7424586d68697 0x4fe09f86b28713) (w 0xea633984930d61 0x11f21e1c0651171 0x31c35943db8926 0x104e06386aa87d7)) (q (w 0x1aaa119c07f0465 0x31c35d435186a2 0x104c32344238cae 0x11d61f5864e8827) (w 0xe1224fc0c70c79 0x2e431f44f18f02 0x17d205cc61d0bfe 0x7d441d40c18182)))) (q (q (q (w 0x15842df83f7070a 0xa5c2eb876b105e 0x7d6073840b016e 0xea62fd80d70751) (w 0xcce35582110665 0xb642e4c8b30b91 0x176e07386f90666 0x20ea2f4c0c70cad)) (q (w 0x31c32882d90b92 0xe522e4c0e70422 0x18fc16c838b0f06 0x39c14485c90d6a) (w 0x1c6a2e4c5db08ea 0x44432842ff85fe 0x16ec1c241118df2 0x16ee2c587810512))) (q (q (w 0x17ee43a805b0fe1 0x39c05b87eb02ad 0x944129837882af 0x1c5417983da8c17) (w 0x1aca1edc6df112a 0xd4a30ac6a7086e 0x19ae326863b0926 0x3ec249852502a9)) (q (w 0x1044127415581ce 0xacc14744118376 0x1192147c8cd073e 0xc4c18d850d10e6) (w 0xacc26783790b96 0x7c43c2835d0812 0x1a9c21d86b08637 0x11cc20884ce8a4b))))))) (q (q (q (q (q (q (w 0xd4c0d7879b0ae6 0x2dc22588870bae 0x1046073864f0c92 0xb0c00982ef0c05) (w 0xde42b482ad0ab6 0xbcc189825b0692 0x63c193832900ea 0xa2420887a500ba)) (q (w 0xdf432786550d22 0x1e142ca83450422 0x31c073835d03e2 0x221c2a687be80eb) (w 0x1acc03f83850ace 0xd7403a86a70c7e 0x13e40f88785016e 0x142c0fd407581ce))) (q (q (w 0x1d9a177c07f0696 0x97c09b873b0936 0x133c0dd828b0312 0x1e6c2b985b508e6) (w 0x174c0d787ef0a8a 0x20ac28a88870bae 0x18dc32186550c9a 0x84417786490c82)) (q (w 0x17620c4c0e7016e 0x1ae4358834b0916 0xe5c08f81890c7e 0xacc1538401080a) (w 0xbcc1898379053e 0x1d41f7828f112a 0x7c43c280b706ba 0x13e4150860b0882)))) (q (q (q (w 0x10dc1f5407581ce 0x101212fc0a50b2a 0xde418d811f054e 0xbcc189821105de) (w 0x97c14788950a4a 0xd7403a80a500fe 0xa8430581f10f0a 0x108a03ac2a10826)) (q (w 0x1d603a80a58542 0xa2e35382110af1 0x55c1c282110d65 0x39c05b88870ace) (w 0x7d614481f48937 0x19da285c6b50d66 0x119a292c48d089a 0x39c45344678fca))) (q (q (w 0x55c24d88148a9b 0x1ae424586b08937 0x109418386d88af3 0x109645a8858860f) (w 0x1c5c38d81bb03b5 0x172e26783ad0cbe 0x102c17984250ca1 0x84426785cb08fa)) (q (w 0x1fc14587d30a16 0x126c2a2879b0ae6 0x2dc28a88870bae 0x39c18381f10f0a) (w 0x1b742928388884b 0x96c11b43898b2a 0xbcc2df83230f92 0x133e16c854d1076))))) (q (q (q (q (w 0x9b2285c71f05fe 0x142c0328329089a 0x125a285c21106ba 0x194432a840b05b2) (w 0x142c2e480c70c9e 0xc1c0f887850712 0xe261ae84250c16 0x1ac422684970b91)) (q (w 0x1efc16c848b0816 0x1a9c35a86b90d66 0x1e141ae84250712 0x13b21c4c30703e2) (w 0x171c3b585090932 0x1bf437b85db0b7e 0xe2436986f90666 0x7c43c280b706ba))) (q (q (w 0xcce0738075060e 0x4421a9c34b06a5 0xa842db411183ea 0xe26073809683eb) (w 0xccc147860b0519 0xa84088864e8667 0x1fc2b3879b0516 0xd74183849b110e)) (q (w 0x1d40f88785016e 0xa2e147811181ce 0x190c108807f02ad 0x9cc28f44258d4e) (w 0x47c0fb81a102de 0xc3c2008405072e 0xacc108855f035e 0x19443208283050a)))) (q (q (q (w 0xd241bc864d0c7e 0xd7417983130696 0x12540f88785016e 0xa84212889501ce) (w 0x159c2da81110c16 0x145444385d30a1a 0x112c1ae828b0db6 0x1d40f88785016e)) (q (w 0x78a088c0e70666 0xe54276810b04e6 0xb642b88597088a 0x1ad4359840b0b76) (w 0x84c10a865b0d4e 0x2182085c0e70422 0x96c23b41a1899e 0x142411b83f309da))) (q (q (w 0x16fc2e387c90b16 0xa2441d840b05b2 0x16540d0847483c7 0xee4147810b0542) (w 0x1d40f8878506ba 0x4442738333092a 0x1b5c24986768343 0x1c34249868084e7)) (q (w 0x102c41a8384850b 0xfcc1de85b68517 0x16fc3e4858b046e 0x1cfc41d840b05b2) (w 0x7c43c284750512 0x7a40e343bd89ce 0xbbc155884503d3 0x1014200811f08be)))))) (q (q (q (q (w 0xc4c1bc82b3054e 0xd741de889505e6 0x182c0d081110666 0x1e1403a82a10b2a) (w 0x1e241c242ab83e2 0xf8c17743bd9076 0x11d444a82f310a6 0x18fc03f831b077a)) (q (w 0xd7415586af0d6a 0xa842ca860b0342 0xaae0f8878500ea 0xde412e829f02dd) (w 0xdfc119828b061e 0xd741d086b30b92 0x1a940f887850896 0x1fc35a82d90d62))) (q (q (w 0x7a442d416f8c7e 0x225442988a908be 0x1ac4249867302de 0x84410986af0c7e) (w 0x182c15085950556 0x125403a81110342 0x7f423140758666 0x15ac2b683970a1a)) (q (w 0x44603f8289070a 0x5be38784930d05 0x1d603a82a10825 0x2920d0c0e70eed) (w 0x2ec060407580ea 0x19541088410814b 0x1da42ca40c18c7e 0x126c03f80c083d3)))) (q (q (q (w 0x3cc1c185f88183 0x71c0e6833b0302 0xb4018801300d6 0x63c063864f02fa) (w 0x8441a2877900ba 0x5f624684fb016e 0xcec0bc806b08f5 0x121c2f181110bf2)) (q (w 0x19cc02e818f018a 0x12340be86b30c7e 0x1d1c35c411189f6 0x1da4060811102fb) (w 0x97a060c1f10f0a 0xd740f480c10ed2 0xde415a82ad06fa 0x182c18b8343051e))) (q (q (w 0x1da420940c180ea 0xdf41a180c10223 0x30603a83170c16 0x21620c7c38d0d4d) (w 0x176c085813f03c6 0xcfc27c8307031e 0xee414780c1092a 0xcb40f8878506ba)) (q (w 0x1da41a140c180ea 0x93c0c4410b862e 0xebc23981bb0c7e 0x55c0d7857300fe) (w 0x112c2db848b0bae 0x9fc0e7016e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950939722104838),(16,1040449723704795280),(19,1117019163706990686),(23,126039482375444899868139551),(25,120958896808076),(27,9335146991469098057834),(36,7859258829188887683222),(40,117570471175457090184601610),(41,12416393279),(44,8929061900173704495227),(57,75263602025642968384438417),(58,623995230197816031331596484667),(62,117570471193471488694116358),(74,10603716638),(75,1117024664419754078),(81,76472970513072721017053321),(82,85772108046367),(86,1139539913509134509),(89,96217939001489),(91,516155),(92,86871888822336),(96,5111768928802934167176652851748923),(100,118209782210623),(104,1278096),(109,13208400242012188368931),(111,309521584070634995852744572988),(112,4505254168279410255556399132841752717999538210),(113,8080642281021287686286),(115,95),(117,133605831139511),(123,108203325463027739284398121),(130,1135009371282956318),(131,1294492),(133,9150580475388021170333),(134,2129900615736198756450881027457048),(135,1035927981598785678),(136,119857304772698),(137,12282224797),(139,72543223806133316550246540),(147,10994520702001000833034),(150,1058458625931436205),(157,1026919682966642856),(159,6847351379023111656079034577101875314795938791421181938533344916042899498),(162,14429937823),(163,623988277693617491513252724884),(170,302090618845980721978479558670),(172,20771215905381913087085431165752246306),(174,1876126),(176,131955220938833),(181,13577348635934461386769),(182,123616834470152191827386402),(183,1080990366620901488),(190,16644292728),(191,113261912113215),(197,9150666051479267909830),(199,13825671246),(207,8412710711340798935190),(208,8377170021389375488166616009138250),(209,7627107075843421453935468731891796),(210,4237311749177439973278897065300328415385681986),(215,37783285817036593185669180),(219,309520977762821076142776508458),(220,11437526291494759424041),(221,1585333595462557769),(222,35667259705234688779370543),(224,1121521114201645228),(227,968375087236792473),(228,101167352111273),(236,127005875363999),(237,284378989985809742634159955213967892797199856072884258),(239,101167352160409),(241,38383993981581428087702954581449891900),(242,93547250088507260768052262942747489115070920411856922),(244,113260235006030),(250,1094501167785500774),(251,11585104750433446281258),(252,11585104750433446281242),(253,11585104750433446215706),(258,2454456321499705461409618837618702),(263,1134992872366907451),(273,32644945066126123295170586),(278,12349530271),(281,264946977058590268120166260767),(282,76171477315285565692420311),(283,12322906976431257542726),(284,12282282143),(287,10603716655),(288,128658296397888),(290,133605160050838),(295,4206308054953573843016),(298,1117012018358452376),(304,6775131977774495588113305951617096),(306,76171477315285565692371156),(309,20771662187726601738127465341984038974),(311,968370137823649937),(313,1035941176207663182),(316,118761685475478),(318,1058466323519676623),(319,1094503917571219657),(320,16174252096),(322,1053968768856678506),(323,711654507393826841),(325,2535603292889062650701129993281562),(326,8966153566498823192776),(327,76171292811814381706494158),(331,15643401989337689866299),(332,128657558978719),(333,118761685508249),(336,133605160050847),(337,133605428519071),(350,986391685037899935),(354,8523422700980246069390),(355,3481959),(356,1094501167718318230),(357,1035946125889749142),(360,133056611958907),(363,138554170359931),(365,118209245339793),(367,133056611442752),(368,119859250683968),(369,13577366650333239312401),(370,1080980472493310064),(371,1094498968963571890),(372,8523413693780991590574),(374,1085492868750647441),(378,513466439257718867),(379,69823878784448976383066262),(382,11437499272096421175334),(383,1117021362663121002),(387,131957100494959),(390,119859250970747),(392,1094503917571219669),(394,1035946124346056878),(396,1117026312680562840),(398,73752592536779443454320793),(410,1035926881885814886),(411,1121521666105204940),(413,1040432681274695830),(416,138554908549300),(418,1294480),(419,7504793646388258560818868507787291),(421,104576584816600607743238175),(424,14630977626),(425,3858347459866877254630719766061193854391402555),(428,990912328638873675),(434,12550848575),(435,1040432131183337627),(436,138548934844480),(437,126035018231867612016033842),(438,1026942225773822109),(439,9335079442422691348680),(446,138553297944732),(447,133605831188693),(450,12765628834750780792858),(451,1040455771153162409),(452,136355549855927),(453,12765561280205473407007),(461,14430150809),(462,194621209362531),(464,15705358563),(465,16242229475),(466,16242262243),(468,126456052252791),(469,247605539200129040543652315146),(480,511844165296938822440445304337018810466342),(481,69521204589668203077492895),(483,136355885244595),(487,8670987648569691291822),(493,2810206990685942893569147536368340804018094135),(494,1026942225639629000),(495,232760536037143348928926007322),(496,68308736531263476317208622),(498,1058460825156141226),(499,1657386792527921231),(500,1504264403250921486),(501,15704342559),(502,5030631863957386563715866889134251),(504,940872213290279998657026031659),(506,2474746158743703448004168880832550),(510,2474753588802491960462753829208120),(511,12215107647),(521,14631026778),(522,309520677302469803284835729470),(523,1558314196654440474),(524,2515288693821595292415957181939761),(527,13577312602188029493265),(529,16912728188),(532,1080994218401956012),(533,9298240006267967209515),(546,13577366650333239574576),(551,940872213290275484610427584563),(552,1906744597028558015456429025345550),(556,103366643630231),(557,128657491705979),(558,136355885326525),(563,73450766910246507417059532),(570,15704768618),(572,1139544311555875029),(574,35667259696244533498601534),(575,972895730301067417),(576,309520677191730770604596805674),(577,7140032168158544756798453321498703),(578,986391685037965471),(591,102265185116218),(593,8966144560948835467414),(594,2474753588802602672452393478111288),(596,75264598406563314047271062),(611,1094478076094898333),(613,1053968767246000158),(614,1711436585662898236),(617,1040455773166624934),(618,102266795728959),(621,11437526296992653131814),(625,302093036956018486206422990874),(626,16376553623),(628,125908511481958),(629,623987674079266906143974391953),(631,10603733055),(632,15237492540627860709402),(633,15643388478538807754814),(638,96768767647783),(639,968376736504078399),(640,14315123789751604543522),(641,1823994135250550790),(642,15089887040847405711394),(643,103366643671194),(644,3481969),(646,3547451),(647,309517654286876930768894509116),(648,3547423),(649,113811735830687),(650,15938536383718160580670),(651,36876037950893978760372238),(652,9298240006267967332527),(653,3219811),(654,3350827),(656,1067478468093370536),(657,614091710584585833374241325254),(659,2744623),(660,3547439),(661,133055269232695),(662,118207567044679),(664,3547447),(665,8707921672960638042284),(666,131957100691567),(667,13825704014),(669,1040450275608436886),(671,128656685785135),(672,129207784546474),(674,3547457),(675,309521584070634995852476137528),(676,4169378540207890579470),(677,747749032988717620942231429162),(679,15052993570294320398402),(681,14497276083),(682,3023183),(684,1616854393935183942),(685,3481935),(686,3514703),(687,36876591438804926616690750),(688,3514715),(689,623996742166823858302160109778),(690,13356005721448725102666),(691,3416411),(695,16309305499),(697,3514721),(698,1139531116342124698),(699,1053945129088696474),(700,136354877857856),(702,10469507097),(703,1860053724233056318),(704,2474746158743703583135799550918682),(705,1026937277300465809),(708,96217938968721),(709,3383659),(710,3416427),(711,302093036956018485656063131674),(713,1094492919501881527),(714,13825720398),(716,819754099772031039),(717,138554707230843),(718,10671472663),(719,134702725243050),(720,3383667),(721,3416435),(722,3449203),(725,1121529913046393045),(727,12550652059),(729,14698602655),(730,3449191),(731,15436333158),(734,10670530575),(736,103366643671197),(737,2535603293493636254492482014511166),(738,309521584144439989844023279688),(742,1116991675178483832),(743,12215238719),(744,1058470170803527855),(745,15495814525949131341886),(746,846779546229530781),(747,15790962431128484167742),(750,1040455773099507878),(751,127005942538415),(755,126457662529583),(756,138549069316161),(757,981886983012835344),(758,810742502202146832),(759,8966158066798841749654),(760,133056612221051),(764,1425454),(765,968376185137635386),(771,1089990966792642584),(773,138553297944777),(778,128656685785152),(779,119858981978175),(780,1116992773615968284),(785,214),(796,127008090284239),(802,1058472918575931567),(820,828748653367836808),(821,38884584370721752690096279793951031326),(822,896305464738879200475201789994),(823,1094495670428688586),(828,7969898747490334834833),(831,136354878374007),(835,104575551798932480008347677),(847,133055538217083),(877,131956832059503),(882,1058459725644046478),(883,129758144512043),(886,133603280773277),(893,10604445761),(899,118210050850999),(904,136355684073591),(908,138554707361915),(911,1117024661198004336),(914,138554170097787),(915,1135043457754038391),(916,8966104026902922125513),(917,8412692695292820635790),(918,12322920481182758551622),(919,1504264403250921542),(920,1089973375009251358),(921,125359158403281),(922,113813011112078),(923,981886983549706264),(924,1053944577587634200),(926,3383655),(929,118761685926041),(930,120411020517559),(931,136350046027841),(932,1058460275534569670),(933,932357836364963985),(935,3449209),(936,20771662180299868307491891451347566654),(937,8855139778499468304443),(938,76171477310752275358351477),(939,1094501717474140319),(940,124806650757288),(941,1026940026482163865),(942,1302670),(943,1035946675981107400),(944,13872496542763753201752),(945,133605831098519),(946,896342341883292443312474710090),(947,11806479192865622130736),(948,10671595673),(949,15237560108917197619262),(950,8707921672962785788108),(951,8412557571359201657000),(952,8412710711340798976150),(953,1044962122311065775),(954,118208171557017),(956,12214345782),(957,131957033476281),(958,113811198828698),(959,113643491687329515422146616),(960,3383643),(962,138553096355963),(963,3416379),(965,1099011914909573335),(966,1040449725382910154),(967,2474753588802381284501911199268920),(968,302093036956018486206422925338),(969,1117005969500332110),(970,133605428519099),(971,15369650290),(972,1040432131183337622),(973,3416445),(974,14020088512500852293692),(975,117659825176744),(977,1135006073687965820),(978,1116992773750186014),(980,6899893027719043416128),(981,1121523315976298665),(982,1099011915513651410),(983,12550660249),(984,87421442588730),(985,16309330098),(987,11806713413031996907576),(988,1062978718233223343),(989,932341340804661275),(990,136355683164224),(991,136351656632384),(992,1558295504352665629),(993,1135026963468754974),(994,1094504467595583658),(995,927828388952268815),(996,3383631),(997,1040449725517127830),(998,1044962120432017583),(999,1040432130981970062),(1002,113261375512640),(1003,11678236735),(1004,886401642488316187993707167782),(1005,986391134678106271),(1006,14698143897),(1008,1914091969341636678),(1009,98967590600768),(1010,16309330130),(1011,118761685950614),(1012,14429708445),(1015,37783285790004549457100862),(1016,10671595670),(1017,9150553451042148909206),(1019,96768768688143),(1020,11585073225236054728730),(1022,747749033136291575730863915022),(1026,120407194837134),(1027,1053944579131490446),(1028,990912328639144095),(1031,1693419988264460376),(1032,8117490716677812420753),(1033,886400735498758529246915125295),(1035,981843547941068864),(1036,833265447201144890),(1037,100615985512601),(1038,711635265403674654),(1039,119855022694464),(1040,916112505662629218849355423799),(1041,34760676020988159155691546),(1042,119857237147713),(1043,1089999763288317982),(1044,74960116241692341310070841),(1045,1117019162029252638),(1046,936828446481719311),(1047,3481963),(1049,1094503917638443174),(1051,1089971175985963038),(1052,10671538203),(1053,14020088508102268911676),(1054,1117012566570098778),(1055,1035928531555958934),(1056,1053944577990287390),(1057,702630265642000443),(1058,1294488),(1059,9297969755651815989363),(1060,1135035759562022942),(1061,1094495670428696791),(1062,120410952949902),(1063,139100771573917),(1064,9297996781647895527547),(1067,138554706968699),(1068,16107372656),(1070,846779545692659869),(1071,8560329705972183711912),(1072,16107421808),(1074,126456119541919),(1075,10671579278),(1076,126459206115447),(1077,1058466322915647686),(1079,1117021358435156071),(1080,13208413754460270772294),(1082,12483493946),(1084,120960976576539),(1085,116010759012502),(1088,986402131606118542),(1091,15348240573359454928958),(1092,1040432130579177622),(1097,1094498968695120082),(1098,8486475169637500305608),(1104,74961333870937287085834423),(1111,856691383371008017142481829967),(1112,856718282523955312747640217679),(1114,972895731106177177),(1115,1139536064882999453),(1117,129359527328805596001165374),(1118,14497276102),(1119,9187573052624927908041),(1125,986391685037965469),(1126,73450951463264434129682638),(1127,133603213525146),(1128,1139544311555645621),(1131,2474746160557867156877481502982206),(1132,1044962122311000233),(1135,1121529911972421813),(1139,118761685459027),(1140,995415378108162204),(1142,127008023109787),(1144,111225640025578959729721392),(1145,133603280773274),(1150,1490998),(1151,1058448728716075162),(1152,1058459725644292241),(1154,916113412504594915006008279122),(1155,1121529913046163637),(1156,1040428282691272873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaec33981b50789 0x6041c58395038e 0x7442b385730b6a 0x221c2eb85d30b1e) (w 0x1ac403f848b03ca 0x85432d86a50c7e 0x39c05b813f0422 0x10042028397023e)) (q (w 0x4fe0be83ef0882 0x221c35a802f0ca1 0x4fc2db848b04d6 0xbe073817d016e) (w 0x42c017843b0b6d 0xa7c196835d03d2 0xc5c1a182a70566 0x1e141a182650222))) (q (q (w 0xde4305837d03e2 0xbe0608075062e 0xea2085c8af0c9d 0x13e442c855f0226) (w 0xcfc0c7837d016e 0xbc1ae8785065a 0x21140f880750182 0xbe03a802f067e)) (q (w 0x157c30780c30ca1 0x446179847c8183 0x1aec06387690cad 0xc5c305837d0686) (w 0x184a09fc02f00ea 0x1aec09f833f01ae 0x1c32017c075005e 0x34c30c407590de)))) (q (q (q (w 0x1aaa0abc7bf027f 0xecc42f4189904a 0xba0e3c3b101d2 0x1f0431041e589ee) (w 0xa8408341e98da6 0x8563b1832683fb 0x97e3d280c70f7d 0xd4a132c2f30429)) (q (w 0x9ae0f8845b016e 0x42e073834b0215 0x99c194805d04bd 0x221c0ae8845116e) (w 0x119c179810b0ace 0xdd41bb80b706ba 0x994135410b81ce 0x116c05b88870ace))) (q (q (w 0x15e212fc0e703e2 0xe8412f882b018e 0xbc1ae85950216 0x7f415081f108b6) (w 0xa8420981e5060e 0x11c02b806e8217 0x97e26b88cc83fb 0xe7c159847906f5)) (q (w 0x9444744265919a 0xaae27b86da84d7 0x111a15ac8690e11 0xf5419783e70832) (w 0x18ac0dd82d90abe 0x18cc313861f0c5e 0x165c2b0868703d2 0x130c3b585d70ae2))))) (q (q (q (q (w 0xa7c0c480e7016e 0x19fc179831306f6 0x9ac15583c3112a 0xd7408384f704be) (w 0xbc08583ef098a 0x22dc150815c8217 0x211400481fc83d3 0x42c0f482a1068a)) (q (w 0x42e01784f5005e 0x1b543f281110e05 0x1bcc3ad83508223 0x1ad4069862e83d3) (w 0xb2a12fc5370abe 0x76407380751162 0x5841ca85710f02 0x39c02e832d0b12))) (q (q (w 0x97c0ab8537020e 0x1d619680b70986 0x1acc0b0c0d30c59 0xf7c3a986b483b3) (w 0x206c00980790a92 0x494144805d016a 0x17e40ec810701ce 0x97c0ab853700ea)) (q (w 0x79419680b706ba 0x42c18b826b0686 0x25c33f40758986 0x1d4132825f012f) (w 0xcb405b835d0986 0x39c085802f03ca 0x157c0c740758312 0x4443ad815790b2)))) (q (q (q (w 0x3741fc4111865a 0x20428d8003073a 0xe1412380050aa2 0x1e042c5872f04c2) (w 0x15241ca85710f92 0x1c7c1dc828905b2 0x130c33f82ff0f26 0x9c418c80e7060e)) (q (w 0xcb4225835d0686 0xc7c0c54003862e 0x1d6c1d887e5056a 0x2dc1ae81110006) (w 0x1d41bb81e50216 0x55a001c4c3005e 0x157c3824005865a 0xcb4002875b0daa))) (q (q (w 0xd0c13f8096800b 0xad2040c0e7062e 0x2043ad83b5119a 0xd742618003000a) (w 0xddc0f2810b016e 0xddc0f4802f00ea 0xe085802f00ea 0xa1413988b108c1)) (q (w 0xa002c0e70742 0x17da001c02f09ea 0xbe05c80a5050e 0x11f42c6846b0ec9) (w 0x1d614488870ea2 0x20631a80bb0d75 0x1a2203ac0e700e9 0x19ca04bc71d07b6)))))) (q (q (q (q (q (w 0x8fc3e386b102aa 0x18f413785e0814b 0x1a2c43a80c701b2 0x18c0e740b98006) (w 0x7fc18284648217 0x57407841119212 0x88427c845d0222 0x5e404488f3043e)) (q (w 0xdf405c8145068a 0x4460ce85768173 0x17ec31e4157810a 0x16520f2c68b018e) (w 0x2e40ab41e982ae 0x1d0c422423f86fa 0x129414f85c484bf 0x6ec12f832d0eb6))) (q (q (w 0x1dac23e857105e6 0x192431d87a503aa 0x31c32b864f0caa 0x13aa12fc0e7108a) (w 0x11cc03484cd041a 0x93c191832b0612 0xb0c03c82d504b6 0xbcc1c281bb057e)) (q (w 0x159c3cd85710ab6 0x221c3b584f308fa 0x1acc3df87c70512 0x97c35d86ad0d72) (w 0x14fc11f8345108a 0xd742e781c70bf2 0xb5c0f281e90896 0x39c1be80b90006)))) (q (q (q (w 0x131c04c857680d3 0x2e40f280690332 0x104a034c00306fa 0x13e4034869302ae) (w 0x8d41be80030172 0x66403284a880d3 0x13e403440b98786 0x216042877480d3)) (q (w 0x55e34983510826 0x11120ccc06909f5 0xb642c585970486 0x2c27885968377) (w 0x14740b68127088a 0x15941fb839d0af6 0xb6410d82190376 0x1a7414481e30816))) (q (q (w 0x1a6c34a86a30d16 0xee418386590d1e 0x1c03b400b8296 0x1d641a2884503da) (w 0x237c376809b0442 0x112c00583050542 0x674232407786ba 0x2c1828077094e)) (q (w 0x3c203bc35d0896 0x95c37682210f56 0x1dc1bf890706f2 0xc225835d0016) (w 0xdf40cc806905ae 0x21d419f81a08017 0x5a416c84450b2e 0x1a2c34e85f90512))))) (q (q (q (q (w 0x1de347869b0d46 0x44204dc35d0dda 0xd7403b809b0132 0xdf400181990016) (w 0xc0ab806905ae 0x2142ca400b86fa 0x1d442c4077831e 0x1e042b8848280eb)) (q (w 0xb5c2308005007a 0x233a002c32d0742 0x16fc2c583f7023e 0x11ac14584c900f2) (w 0x1d40b7840b000a 0xffc18382d70512 0x1d614280c0800b 0x1c8434484930abd))) (q (q (w 0xcfc03a80050e2a 0x161ff82d7065a 0x8dc22183bb0b6d 0x102c16c85090ab6) (w 0x11f41a4816f0ad2 0xfac07383ff0512 0x225404b82f30cd6 0xc1c0a283ff000a)) (q (w 0xc0f280770c16 0xb5c034800b0332 0x3aa002c35d06fa 0x1600580050742) (w 0x10543cd83d70349 0x19ec24988870abe 0x102c37886c10c2e 0x104a03ac0e705b2)))) (q (q (q (w 0xde414f80750172 0xdfc225835d0c16 0xc34986d3092a 0x1bdc37c86ff0dea) (w 0x2c1d08199000a 0x1616b8069060e 0x127c00185fb06f9 0x2252005c0030d16)) (q (w 0x233a034c313062e 0x4bc1be86ed0132 0xa9c3dc4075800a 0x1d400540778566) (w 0xfd407d85b680eb 0x1e3c1e9844902c6 0x39c2f380a503aa 0x21405287790e8e))) (q (q (w 0x19fc146832d0686 0x17a204bc0690bce 0xa341a18085810a 0x47c04b84b50d76) (w 0xab415982a7080a 0x2c1be806906f2 0x1d42e785f90c16 0x25e27d8005051e)) (q (w 0x25c002828f0629 0x29203ac00b00ea 0xa3419f81450df6 0x25e08f85f90bce) (w 0x1aec06b80850c25 0x1dc2028097096a 0xacc03a837d0016 0xa3c0348379054e))))))) (q (q (q (q (q (q (w 0x1a2a03bc60b000a 0x7042c94085893e 0xa9c200800b025a 0x1d403483790566) (w 0x1dc002828f0c16 0xc0ab837c800b 0x34c30d4005800a 0x1a6001800b8d16)) (q (w 0xe034800303c9 0x1a60018145020d 0x1a400182250dd9 0x39c2c04003800a) (w 0x12342488722800b 0x1d607380aa80d3 0xd2203bc0e70699 0x39c1a7409781ce))) (q (q (w 0x26e07382c08133 0x143a052c0e70585 0x39c2a340ab81ce 0x30607385148173) (w 0x221a093c0e70ba5 0x39c2eb412d81ce 0x5b607384f282af 0x22ea0b7c0e70b1d)) (q (w 0x39c240418f81ce 0x68607388d68333 0x170a0d2c0e708a1 0x39c06f41bb81ce) (w 0x70607384e281bf 0xa5a0f1c0e707bd 0x39c0de41e581ce 0x7a607383f4837b)))) (q (q (q (w 0x1e420f6c0e70a2d 0x39c411421981ce 0x8d607383fc8437 0x9a11fc0e70f1d) (w 0x15840ab402781ce 0x2fe05f85e281cf 0x1a4295833f0535 0x1a4063883680d3)) (q (w 0x1ada034c1b30d6e 0x1a6034861101ae 0x26a121c0630fcd 0x4540e4424f802a) (w 0x18c4041881a8393 0x35c06986530c22 0x1a434286b7018e 0x34c3f8863080d3))) (q (q (w 0x1baa12bc0c70ca6 0x194c308825700b6 0xc212bc0c701ae 0x1ada12fc06f0e66) (w 0x1444060425784ae 0x16fc0ed407580ea 0x844060857f0a8a 0x1e6c09641db816e)) (q (w 0x996092816e84c3 0x9ae13d827710d5 0x2062138c361012d 0x8842be4273816e) (w 0x9cc3f187a90406 0x14c2ff819701fa 0x1a2c1ff87d70e0e 0x14c01740fd816e))))) (q (q (q (q (w 0x1a2c07e87070112 0x1aa2017c3ff016e 0xffc05b868b0e0e 0x3f601386b880a7) (w 0xffc0e7802f0d51 0xffc05b868b032e 0x42e08586a8805f 0xffc01781c3038a)) (q (w 0x40c1e8402f80a6 0x1aa4064836480a7 0xbe05b868b005e 0xba0cbc093020d) (w 0xa943b641c389de 0x169409341c58802 0x9ce1b5812c8407 0x27a13dc29506b5))) (q (q (w 0x20bc0b64285808e 0xa2e1b18076850f 0x55a0b8c17105c5 0x64167428d8aba) (w 0xa5e21e854a851f 0x19c214dc2890131 0x1aaa14fc0b706ca 0xa2a155c6b70976)) (q (w 0x11b40dd407b80f6 0x9dc1ee41bb8962 0x4b213bc2cd059e 0x8440f1428b8386) (w 0xa1e14383f883c7 0xad631680bb0d65 0x1e1c3cd83f103ed 0x12440c3816e8577)))) (q (q (q (w 0x53e0b4814e857f 0x92412683f30d91 0x8f611e80948583 0x1cd2161c0c70d15) (w 0x12f416142cf852a 0x1da443a42c384ae 0x95c25e82c30e62 0x69608f81a48587)) (q (w 0x2ca16ac22510b9 0x12ec20942e3811e 0x22404e42ef84ae 0x1a7c3d782ee85ff) (w 0x32c4278624860f 0xc3e11285d48613 0xbbc18383090c0d 0x12ec2cd869f0556))) (q (q (w 0x5405242ab84ae 0x161c2dc83c085df 0x3c2183c4df09c2 0xa941f2417582ea) (w 0xc26118802e854b 0x103c1d5431582ae 0xc660978402862f 0x1d216ec2dd0135)) (q (w 0x1df203ac0a9047a 0x8f604a801d10ce 0x5fa18dc1b306c9 0x198a0bfc1b3047a) (w 0x6cc11d817f06ca 0x23c331417f816e 0x198211ec095016e 0x25411e80b100be)))))) (q (q (q (q (q (w 0xa7a11ec30902fe 0x144c04a417f82fe 0x1b4211ec17f047a 0x5fc11e868f09fe) (w 0x70a04ac0b7012a 0x16ba04ac0950152 0x34c16f417f811e 0xb4438c82250c5a)) (q (w 0xfaa11ec2570972 0x137214fc2570972 0x81c1e381330282 0x209c04982bd1012) (w 0x8f416885f1053e 0x10a20a0c71909ea 0x4a41e384dd0552 0x824103835506ae))) (q (q (w 0x65a104c4f509ee 0x17c40a08209011a 0x50638c823d05a2 0x17c40a0837302c1) (w 0x95c25c871905be 0x5861da85208283 0x65e34584c10d65 0x65a104c575020d)) (q (w 0xa8c4204197818e 0x65e22d8141032e 0x8f630d84c10c59 0x33439c87dd08b5) (w 0x65a14fc0bd1082 0x1c9414f823d06e6 0x894465419788b6 0x81c26c8794847b)))) (q (q (q (w 0x50411e81070126 0x12fc0ec423d832e 0x12fc23a429f8312 0x65c14f830f0826) (w 0x1f74424423d847a 0xb8c2bb42a38c1a 0x33c32b85f30126 0x7414c40938176)) (q (w 0x2122067c8050266 0x88410580cf018e 0x1aec0498635011a 0x24e11e82d7032e) (w 0x82c06783eb1091 0xb5c0cb808d0442 0x33e04984b3047a 0x18b405d80cb0545))) (q (q (w 0x24c25986b3019e 0x77a049c23d05ae 0x10fc12740bb83c2 0x33e11d82968197) (w 0xbba03dc4c300f5 0x10c416e4133887e 0x78621787d883bf 0x53a105c4bf0cd9)) (q (w 0x122c11a414f8462 0x55621e81548463 0x76a0ddc4890375 0x122c0f041db896e) (w 0x9e24a802683c3 0x53a105c4370415 0x8ec0aa414f8866 0x8d625982ba82ab))))) (q (q (q (q (w 0x81e0cb8093040d 0x23404084b30569 0xb5c2428849040e 0x2060cb823d0126) (w 0x1a32046c81f0d65 0x18ea049c6c90982 0x12fc3234197903a 0x24425142078c9e)) (q (w 0x51e0a380a08123 0x46646c81191211 0x11a211ec07f0535 0x1952127c305033a) (w 0x15c3344197832e 0xa663ad81fc852f 0x1a8a022c0570089 0x83e107861b043a))) (q (q (w 0x1c0a0bac17702e9 0x81a0bbc6f3097e 0x116c14f80c70b82 0x116c14f8225011a) (w 0x584203408d85ae 0x10e413241618802 0x3a40768058840f 0x13d442b405981de)) (q (w 0x1a2c25e86b6843b 0x99625b86ba844b 0xa6e37984c30d2d 0xa7e30984b70bf9) (w 0xa7c43a80d704c9 0x1ad416c86a684cb 0x31c3b48104853f 0x99635d8265020b)))) (q (q (q (w 0x12dc345810510e9 0x94c128838104ca 0x34c35d410589ea 0x12dc385836d0c6a) (w 0x94e27a81050f0a 0x94c34b836d0015 0x41608284f50f0a 0x3bc07480ed10a1)) (q (w 0x19bc149833684a7 0x1e14082821d0c46 0x188a129c2530e4a 0x4143c282531096) (w 0x35c39b4105843a 0x13d4082421d85c2 0x94e02382fe820b 0x1ae2132c42f0e01))) (q (q (w 0xa4e35a86b111e2 0x27a10cc1250431 0x202151c03f006a 0xd9a0c9c1410326) (w 0xe7c2b742a98336 0xbe419c8326856b 0x1dec03687f28577 0xd42e688d9023a)) (q (w 0x11a409883210356 0xc141f682150f5a 0x944291824f01d6 0x4c63e2839f0e12) (w 0x6ae133827f1179 0x1d9a10ac2f91125 0x6f40f48543036a 0x84409281b70afe)))))))) (q (q (q (q (q (q (q (w 0x99e06b857c836b 0xaf62fa80d30bfd 0x494067426784ce 0xb5e0ce88fe85a3) (w 0x62e1e584ab0315 0x9fe188827f04b1 0x34406a87690bfd 0x211206ac3450bc6)) (q (w 0xbb416d82dd8736 0xb6e35786a901aa 0xb7e422839b0d51 0x20c05880610d51) (w 0xce417c88b48107 0x85c06f86a90d6e 0xda406685ff0f62 0x1f5416f80830c3a))) (q (q (w 0x1ae435782eb05da 0xb6c27b86bb09f2 0x262041c0d5005e 0x46c3b740d580fe) (w 0x7361d981cd039e 0xcaa10bc4e50489 0x242122c3050bde 0x1a4246870900c2)) (q (w 0x4c2048c6230922 0x1eb42b184d109ee 0x6ac10a8259060a 0xe7c311848d0e12) (w 0x6cc33f849100d2 0x47c16a813e8263 0x155c2c6820b0d72 0x20f436e828907d2)))) (q (q (q (w 0x1234098871b0122 0x4fe0d9875d0026 0x4fc00e808f0221 0x1d74098849100d2) (w 0x1ec3f48632811f 0x1a841f485570ace 0x1b741448013011e 0x188c33f875d0eae)) (q (w 0x20f424681310e36 0x124403481b30122 0x1842b780b080f7 0x1a4311807b072e) (w 0x13dc38f407b8922 0x105a03dc1b300f6 0x2942ab85671072 0x184182832b04b6))) (q (q (w 0x1b74144801309ce 0x1a433f875d0eae 0x4c438d86230922 0x1c9c048883d091a) (w 0x195403dc1b300f6 0x129c3d6408f891a 0x1ee27c807a8123 0x1ec27c848d02f9)) (q (w 0x1a40fa862280f7 0xea2034c4930922 0x6cc311867f067e 0x13fc311406980d2) (w 0x158404b41118386 0x44608883648263 0x44426a80c90c45 0x107a064c02f0386))))) (q (q (q (q (w 0x18c35441118aaa 0x6ae0cd813f8f32 0x4fc357818d01e1 0x1f2c010801e83eb) (w 0x7d40b9803b0086 0x7e0e4813f0f9e 0x72400f818d0275 0xd1a00fc13f0d5e)) (q (w 0x4b40b782050b46 0x1ad404184488043 0x96c35580210862 0x1ae43de87cd05ee) (w 0x46c353839707f6 0x1f2c01f838703ce 0x4ac009887b01e2 0x57c01d81a7023e))) (q (q (w 0x1aa400f85df02b6 0x6040d58257044a 0xbc322868b027e 0x7e33281030d5e) (w 0x40c010c4d30d51 0x8fc19685528107 0x1ae404186150bba 0xf4c0a08103005e)) (q (w 0x74400f83a50ee6 0x205a041c6650bbe 0x1a9c2ee80a50e8a 0x96c00f86b30206) (w 0x156c010866500a6 0x12bc1f0842d02da 0xbc0d98083092a 0x50435981030772)))) (q (q (q (w 0x7c1d280130ee6 0x1ef2041c6650bbe 0x1dcc2ef8083095a 0x201c332801f074a) (w 0x20e332801f0206 0x7fc10084590399 0x1dcc08180830252 0x20e332801f074a)) (q (w 0x42a05fc01b017d 0x20e33281030106 0x17742ff80bf0c7d 0x40c031805500be) (w 0x17e08881de80ab 0x1f3c00f83a500a9 0x1a9a02ac6650106 0x1ad42f1805f0042))) (q (q (w 0x69c3f1817502e6 0x58c02a833b0f32 0x1f3c0ad81190026 0x14c1e9825b0106) (w 0x40c35783a50ee6 0x42a00fc01f0cca 0x1994081801f0336 0x10dc1468236803f)) (q (w 0xbf427e81f68043 0x14e0c385310a1a 0x156396839100ed 0x181202fc36103c5) (w 0x98c14740838fd2 0xaf205fc58304b2 0x95a041c6fb0106 0x21e4139410385ce)))))) (q (q (q (q (q (w 0x95a085c187057e 0xa0c0d2411188d2 0x18ca094c4010806 0x4b635c812b81a6) (w 0x113a09dc2c904ad 0x15fc0e080050b7e 0x20c2ff413f896e 0x1fc10881f882b7)) (q (w 0x5be3e2825682bf 0x95a0c6c30104ad 0x118c12b4195832a 0x69623282568337) (w 0x95a0d3c39f04ad 0xc1412b419d833a 0x70622587bc8357 0x95a0e4c44b0745))) (q (q (w 0x158c12b4037806e 0x77e23c8256839b 0x95a0f1c5ab04ad 0x1ca412b41e7917e) (w 0x7e63c5825683eb 0x95a102c44b0ea9 0x234412b42258946 0xa3e225871084e7)) (q (w 0x95a075c0eb04ad 0xc12b42bd8ade 0xa8615082568007 0xaaa164c83304ad) (w 0x112c0a042ab8896 0xb563d982568283 0xb0a16dc84b04ad 0x93c12b42c38896)))) (q (q (q (w 0x1662258058849f 0x95a15ac2b504ad 0x9fc12b4245848a 0xb7e3ab825684ff) (w 0x95a10bc21704ad 0x85412b42d785ae 0xaee15d8256842b 0x95a154c2a904ad)) (q (w 0x99412c40918122 0x1b6c0b0829105ca 0x7416242578a6a 0xbe117802e84cb) (w 0x342105c3990415 0x18405a80170fd2 0x8be21c85f8802f 0x1f8c041c0d70105))) (q (q (w 0x81e0c3820685c7 0x69212ac25104a9 0x50c11542e5807e 0x7be0d681ee8287) (w 0x17aa115c1a70a31 0x892170c2e101b2 0x40e08182bd0076 0x3042a187b700a5)) (q (w 0x14e10880b70afe 0xaf610788430d75 0x98621682611075 0x1e7a173c77d0c95) (w 0xbae07780e901da 0x70c34b84ff0f3d 0x3bc07480b70b32 0x1dcc38041c381da))))) (q (q (q (q (w 0x44e089862885df 0x211c17bc1f90f3d 0x3bc07483b70762 0xa5420042f981da) (w 0xbda17fc3b50762 0x3b407780e9076e 0x38c32543018762 0x5a40948013002a)) (q (w 0xed41d883190bf2 0x3bc07487e30386 0xbfc36a82d901da 0x33c2948306802b) (w 0x1c24414811f07aa 0xcd407d84f50806 0xbac00a867d038e 0xc642fc81690602))) (q (q (w 0x3a43f183b50762 0xbe438280ed01de 0x5402c82f6802b 0x3bc07483b70762) (w 0x141c0ae401581da 0xb5420181ff0402 0xec400a82ab0536 0xbdc0bb4015876a)) (q (w 0xedc0a080e901da 0x5607780150762 0x3a407784f7108d 0x13dc00a405981da) (w 0x12d417b86f2819f 0x5402c80cf0f46 0x3bc07483b70762 0x1743cf401581da)))) (q (q (q (w 0x7440ee81cb0c12 0x3bc07487e30172 0x57202cc1c301da 0x3a43cf80cf828a) (w 0x1e7a071c0ed01de 0x1e5a094c6d509d2 0xb9a0bbc2d50086 0x1bcc02f807900fe)) (q (w 0x58408f8283052a 0x10ec38186d50806 0x1f8c1da83b1086a 0x17e07680ef01d2) (w 0x42c0b0c0270cf9 0x1bcc06f835d0772 0x70c00a848b035e 0x3bc07487e30422))) (q (q (w 0x61c0b0410b81da 0x100c381839908a6 0x49c2d2810b023e 0xec40bb820500be) (w 0x1a5c00a81c3076a 0x3b407487a301c6 0x1c2424583b901de 0xbcc1ac405f89f2)) (q (w 0xd740d082870de6 0x81406f8399035e 0x8640c080790336 0x10f438181bd024a) (w 0x122c02f85f90a66 0x70c1da83b70762 0x38c34b8211002a 0x3b407487a30fc6))))))) (q (q (q (q (q (q (w 0x17e27c870901de 0x614197833102b1 0x5940cd805901be 0x6f40f4818102ce) (w 0x19741d383b70762 0x84400a81c30d8a 0x3b407780e90fc6 0x4c429e4059824a)) (q (w 0x1b540fb83610512 0x13a40c082f30de6 0x1e7c16a879703f2 0x8bc09280590912) (w 0x17e4299885f0e06 0x84400a83b5076e 0x1e8c3f180e30d2e 0x1c2407780ed01d2))) (q (q (w 0x1c041e680f309f2 0x1661d883b300be 0x1e1c38186e703ed 0xbf4029852f046a) (w 0x1ec0bb8205030e 0x1643b9867d1052 0x17c38083cd01e6 0xed41d983b109f2)) (q (w 0x38c34b8211002a 0x3b407487a30fc6 0x206c304405381de 0x1e406b815d0cfa) (w 0x1f8c0de8219030e 0x5407680ef01d2 0x13dc02940598bf2 0x17b404380b280a7)))) (q (q (q (w 0x34c06c815d0c52 0x3b407780e90fc6 0xb8c13785ec80bf 0x3a43f180d902ba) (w 0x1ee37180ed01de 0x3ec33e84f50711 0x541dc848f03d2 0x3bc07487e302d2)) (q (w 0x14c382843301da 0x2ce0e185f9024a 0xb640a78527046d 0xf2c36a80f304b6) (w 0x2cc38084e9079a 0x1f8c1d983b10de6 0x1c1407680ef01d2 0x1b8c2fc812500a6))) (q (q (w 0x8341b984dc8167 0x122406980590c52 0x1c0c05984f50e12 0x1ec2fc85330866) (w 0x1f8c1da83b70762 0x1c1407680ef01d2 0x2ce0bb869700a6 0x124424782ef0cf9)) (q (w 0x5743ba82e281c7 0x70c1b0813f00f2 0x1f8c05987a30422 0x3b419a842f0d2e) (w 0x14c38280ef01d2 0x57402f88648217 0x7b2098c10b0de6 0x2bc2fc801302d2))))) (q (q (q (q (w 0x57402f860900b6 0x3bc07487e301ae 0x14c382801501da 0x4c433e821b00f2) (w 0x1e8c108810b0de6 0x10bc34b87e30166 0x3bc07480ed066a 0x14ca057c0530e0a)) (q (w 0x42e1da80ed0762 0x3bc07480af0f3d 0x10ac0cc40af81da 0x1e8c34b80530fc6) (w 0x3bc07680e90166 0x10c409441318762 0x1dcc33e81870262 0x1c141d983b10216))) (q (q (w 0x3b4074869700a6 0x2be05783b901de 0x9841b0805f0de5 0x1f8c10880af0e06) (w 0x1c1400a81c30d2e 0x3a405987a300a6 0x10b402c80ef01da 0x14c38280af0e06)) (q (w 0x1f8c05987a30422 0x1a5c07680ef01d2 0xec4071405982ee 0x16408581770766) (w 0x574089867c80bf 0x17e40b481b501a6 0x139c02f870300f6 0x1a5c05987a300b2)))) (q (q (q (w 0x3b407780e90fc6 0x14c38280150386 0x1a2a00ac6e3019e 0x1caa029c2bd041e) (w 0x16600a83210672 0x1d6a02fc01504b1 0x543b8407b802a 0x2ce00a81cc815f)) (q (w 0xcda067c01501e1 0x5439940e3802a 0x3b600a836c81d3 0xb12077c015116d) (w 0x541b740f1802a 0x44e00a819e8217 0xbb2094c0150449 0x5412f4131802a))) (q (q (w 0x53e00a8276827f 0x5d20acc0150b05 0x5413f415d802a 0x59600a826482c3) (w 0xa62051c0150145 0x5405f4167802a 0x5600a8102817f 0x2412081c59d037d)) (q (w 0xa1a0bac24b049a 0x9242fc822f024a 0x2dc1f78093049a 0x1840b241258d1a) (w 0x2f605e861e82cb 0x157408f87f70149 0x9241238157050e 0x1b320bbc437049a)))))) (q (q (q (q (q (w 0x1b3a0c2c48d09f2 0x5dc0ccc4b309ee 0x1cb20bbc02f030a 0x55c2ae80a5004a) (w 0x10dc0178249048e 0x24c0c9815c804b 0x5e42f28185004a 0x40a012c3ef02ee)) (q (w 0x53427c86cd03aa 0x4cc05286410026 0x304143855d0a62 0x9341248247062a) (w 0x17e421b802f0d4a 0x66435e8185004a 0xcb431c86be804b 0x53606386408207))) (q (q (w 0x1fbc360415d8d4a 0x13dc3ed81778d9e 0x8bc143811f02ba 0xbc125824d0492) (w 0x64e0ce81850332 0x19020cdc8ed0d7d 0x1a940bf80c70efa 0x12820bfc0250326)) (q (w 0x5d42d085b10206 0x1b3436781d508da 0x66435284f909ee 0x40e0bf8025030a) (w 0x19020bfc0c70d49 0x49435f817f02ca 0x9601281850206 0x5d2081c0c30c01)))) (q (q (q (w 0x12f441041658962 0x4ca0bac24b049a 0x352099c43f051a 0x4ca06ac24b0492) (w 0x1afa099c249048e 0x6160bf8641028a 0x143408f883903f5 0x18042b6816f00b6)) (q (w 0x2ac06b80970812 0x1a94367821106c2 0x1904125824909ee 0x5436084c302fe) (w 0x1a3401286c9034e 0x199a012c6bf030a 0x18e435e843f002e 0x16c4250832d0d7e))) (q (q (w 0x59423685a10342 0x1b3436781d50962 0x13e427b86a5005e 0x5fc32080250922) (w 0x9c200bc24b049a 0x1802012c24b0492 0x190406b80870eea 0x9243f786c1018e)) (q (w 0x1b3c069861f0496 0x190413785e48157 0x199c06380d90106 0x13dc35280ab087a) (w 0x124c01786bf0d8e 0x35200bc0170d8e 0x1eec320402f8986 0x92c124802f0132))))) (q (q (q (q (w 0x93412388128107 0x2ae00b86cb0866 0x1b3a06ac14502b9 0x16f404c40d789ea) (w 0x156c2b08641014a 0x3660b681570266 0x35a059c2150165 0x1a34219823b036a)) (q (w 0x1b2c3338169030a 0x47c2a040d7802e 0x1b3c0f181b700be 0x1b2427a81e7034e) (w 0x1b34352816901ae 0x137c0348491091a 0x1a3433380170d96 0x130c06c40d7830a))) (q (q (w 0x92c12482470d82 0x156405540d98866 0x36400a81a70d8e 0x199c11d8249048e) (w 0x1b2434680170d96 0x3660c280d7024a 0x4ce0ba84bd0405 0x10cc11d80d701b2)) (q (w 0x1a3400b86cb0cce 0x8ec09940d7830a 0x5c36586670866 0x1afa06cc1850d1a) (w 0x69c17440d781ae 0x13d41e7817682bb 0x16d405586c7034e 0x92c1248105024e)))) (q (q (q (w 0x1b2c33384330476 0x36406b86bd002e 0x5960c281250d92 0x63414a82cf0215) (w 0x1b3c2f286c10032 0x5b40f2816b0986 0x2ac39e82c70b2e 0x1b3435f815d0d8e)) (q (w 0x49406c86c902ca 0x199c219823b0366 0x61434680170d96 0x1afa0b2c0d70d7a) (w 0x594034849105be 0x40a0b2c0d70d7a 0x1b3435f8639067e 0x35c35e8069091a))) (q (q (w 0x7d2034c1650c82 0x63414a810b04d6 0x79401786cf0d82 0x2ac2c282c70ac2) (w 0x1b2435f815d0d8e 0x1904034812501b2 0x1a3406b86bd02ca 0x6cc3338433030a)) (q (w 0x2f2034c0170d96 0x2ae0fa82db01da 0x2f626180e7005d 0x25434680ab0d82) (w 0xe413c40ab8572 0x1b1c21780ab05ae 0x2ae03480170d96 0xba06bc3a1049d))))))))) (q (q (q (q (q (q (q (w 0x540ab86c10ac2 0xe8406b868d0126 0x1b1c21780ab005f 0xae404a80170d96) (w 0x1b1c217802e8157 0xae404a80170d96 0x6942cf8340805f 0xb5c0ce8041006e)) (q (w 0xde1f78069025e 0x2404062c0c50bc9 0xe4195826300be 0x9ec0d5802f00d2) (w 0x2f4360827d0356 0xae404a80370d1a 0x5c36586c7085e 0x20a017c0ab005e))) (q (q (w 0x130c0ab856100c2 0x514346884d0d82 0x1a40178641003a 0x5c36586c7085e) (w 0xbe35f82b9012a 0x50415582950ba1 0xe627a8518806f 0x1b241608317050d)) (q (w 0x1b341ec81830072 0x20bc43883bf08ae 0x49c0b685b50b4a 0x92412381f1006e) (w 0x92c00086c3049a 0x1b2c21780690296 0x615c8095002e 0x72400081330d19)))) (q (q (q (w 0x10bc15c8095005e 0x600b86cb0d8e 0x92412387e102d9 0x10bc05b80010d7a) (w 0xbe00b86cb0d8e 0x414366855910e1 0x924123868d005e 0x5c36586c7049a)) (q (w 0x606a80010d7a 0x1afa017c0d30c3d 0x61434640018002 0x4640674037897a) (w 0x8ac0978273015a 0x5435f4039834e 0xe434684c30d82 0x20e0348017034e))) (q (q (w 0x20c049819d0101 0x1a3201bc001006e 0x1afa041c0b70636 0x1afa01dc03b0f96) (w 0xec08840938356 0x40ba81a70126 0x1af421686c90b4e 0x20c01b81570862)) (q (w 0x1af201dc0170d96 0x60447f84310336 0x169c000803908ae 0x10b4364824b049a) (w 0x1b2c041803702ae 0x1a401d868d002e 0x18040618640806f 0x18e4078805900c2))))) (q (q (q (q (w 0x1902000c0010d7e 0x400e801b018a 0x1cbc35e400180d2 0x1b2c12482470002) (w 0x601b855d002e 0x18e413481a70315 0x1cbc2b286bd0d92 0x942b4855b105e)) (q (w 0x92412384f50d9e 0x137c00b86cb049a 0x1afc24686cd0922 0x7600084930d8e) (w 0x38a00ac1a70029 0x179431c801b1102 0x165c39781710d7a 0x15942c8858b0aba))) (q (q (w 0x1b3c35280150d92 0x91c00e86c109ea 0x5c365824d0492 0x1afc24686cd0922) (w 0x1a400084930d8e 0x19d403287f08003 0x1a9401786bf0002 0x18e4074878c8003)) (q (w 0x1a94000814c802b 0x5e148805e8003 0xc9a00ec4bd0015 0xbec02440258356) (w 0xde41898112805f 0xe60618656806f 0xe406687e90c69 0xfc09440398dde)))) (q (q (q (w 0x14ea01dc08d0102 0x33a024c05f02c2 0x13dc1f6853301fe 0x94427b83ec80b3) (w 0x47408d806c80c3 0x1641648061019e 0x3ac0888195006a 0x9412a81ab049e)) (q (w 0x9442a0842109ea 0xd60d381df0092 0x1260d381ab0165 0x12401281ab0121) (w 0x157418a4035806a 0xc2024c43f0196 0xa8202cc2d302c6 0x2a40478491067e))) (q (q (w 0x196064815280c3 0x6fa034c0c902a1 0x32405c406d8192 0x20e064857e8103) (w 0x49a047c0c90181 0x3240ab40918192 0x256064847c8127 0x153a054c0010a05)) (q (w 0x3240c740ab8002 0x2ce06480de815b 0x1f2028c00100a1 0x3240d7407d8002) (w 0x2e60648230816f 0x1205ec0c9047d 0x40ed40058192 0x30606481ba8003)))))) (q (q (q (q (q (w 0x1ff2010c0c90041 0x122c3bf40c38192 0x18e0318244818b 0x422064c491040d) (w 0x86c33940cb81ca 0x6341aa40cd8d16 0x356020809e81a7 0x20a06bc39b00bd)) (q (w 0x78206cc2ab091e 0x29a06fc0b90a5a 0x201a071c00d0452 0x1a2a065c1350196) (w 0x30203fc6ab00fe 0x5cc1a240e586c2 0x146028807481cf 0x1d602380e3019d))) (q (q (w 0x1b2071c33d0cf1 0x13e07d80df009e 0x3e4280807d00a1 0x194091812101ea) (w 0x146047852900d2 0xea034c1ab05c9 0x1ec33c403b806a 0xdc402b804701da)) (q (w 0x22c104842280db 0x51a03ec1070606 0x11403680a10352 0x41c42280470606) (w 0x1f404584c5068a 0xa7a022c5b3020e 0x3e404d84db0502 0x38419580a904b6)))) (q (q (q (w 0xb2c0dc843f0772 0xcb419f812d101e 0x24c2ae80830b62 0x2442d2808f0a62) (w 0x14c26285f9087e 0x86c06e81210246 0x18415f81870192 0x10fc020807900b6)) (q (w 0x16403240538bf2 0x23c2ae85290136 0x70202cc43f0126 0x4402c84890256) (w 0x404035825b019e 0x8b443288a101e6 0x14c47e80bb0472 0x16c2c485f90016))) (q (q (w 0xce419f85370026 0x6445a833d00f6 0x2e13380d10082 0x4611c83c90221) (w 0x1574052828903b1 0x4447e80610126 0x4ec15a832b04b6 0x6429b843f0016)) (q (w 0x3442c485f90026 0x10401f826700b6 0x16c05a80450312 0x99c02d80b104ce) (w 0x1c0f7400b8fd2 0x25a008c07100de 0x155c2b3823d0f86 0xa12029c2370512))))) (q (q (q (q (w 0x17a02cc2ad0562 0x211408380590486 0xc7c00582750082 0x7f402080a280c3) (w 0x84244806280cb 0x1654022841305a6 0xc9c19f817d04b6 0x17413a826d00c2)) (q (w 0x73a031c00b108a 0x11d40e283c90546 0x1ec15882af00c6 0x1740308327015e) (w 0x2c0228107108a 0x13ea02ec27504da 0x211419c833f0262 0x1f0c3ce4061868a))) (q (q (w 0x168428685bf02be 0x61c23684550b52 0x844193803505e6 0x2144228057091a) (w 0x108c47e80450826 0x15c42240358016 0x10402c40638016 0xc9c27c82f100db)) (q (w 0x211401a817d00c6 0x18413a826d020e 0x14a01ac00b00ba 0x18401a847511ce) (w 0x104c042884505a6 0x96c0058595008a 0x123427a817c806b 0xafc03c805880a7)))) (q (q (q (w 0x186218886080b3 0xbc4152811f00b2 0x2140e281a709ee 0x23f4029802108ea) (w 0x104c2ca82d304b6 0x2114083827504da 0xbc202cc0450016 0x11d402c82af0836)) (q (w 0x17447e80530042 0x104c2ca82d304b6 0x9d401a800b008a 0x41c036832a806b) (w 0xd402b884500f6 0xca2029c00b108a 0x211401a805300ae 0x9e404f40358016))) (q (q (w 0x19e4014805f055a 0xa6023805703fa 0x7040668049003d 0x22240d88074803f) (w 0x1efc1b080690846 0xad423a80210466 0xb4c12d826d003e 0x16542098085068a)) (q (w 0xd431f804500fe 0x27c19f833d00ae 0xac407480a7041a 0x41c422804700f6) (w 0x27c020832b0016 0xa403d80e90562 0x41c4228057008e 0xd1409886b50862))))))) (q (q (q (q (q (q (w 0x7e0058595006a 0x7c010c00b05b9 0xd140108158803f 0x4200fc00b003e) (w 0x3bc26e831d007a 0x4204846b0846 0xe3c1988443018a 0x20c05e85970b62)) (q (w 0xe24415819707aa 0x2114026834502fa 0x31c31b8649020e 0x62db8861085e) (w 0x17e44808057006d 0x2dc23582168023 0x240406b40218166 0xd621e85f90053))) (q (q (w 0x84406380210996 0x5f42458413068a 0x3bc211835d0b6e 0x10f40084037820e) (w 0x239c00240118482 0x18fc03f8011000b 0xd141ae80ef006e 0x1142098085020e)) (q (w 0x2c2db817d0916 0xd1401a82408023 0x86c0d140358b6e 0x1374282820d0b5a) (w 0x74c0eb8409026e 0x1d8405c844308d6 0x13dc35a829307aa 0xd841af838f0846)))) (q (q (q (w 0x142cb85b10722 0x3f447e80350106 0x18fc32d86ad00fe 0x122c0228413010a) (w 0x4400585b702fa 0x1f0c1088020800b 0x32a008c4130846 0x43c00082cd002e)) (q (w 0x2e42fc83930036 0x4427b8861009e 0x31c01388fd032e 0x23c04885310b6a) (w 0x114042801f068a 0x2c2db817d0916 0xa423a4001800a 0x421e84350bf2))) (q (q (w 0x600585b7068a 0x92002c553107d 0x23f40e880fb05fa 0x15c023800500e2) (w 0x240b340058bf2 0xd14083800104a2 0x9c0be40018016 0xe5c2a040098016)) (q (w 0x96c0aa83c5023e 0x16d437287490026 0x3ec245843d0122 0xb4441680c28023) (w 0x23f407d801108ea 0x10f404785290012 0x16dc24580850bf2 0xcf419c805f001e))))) (q (q (q (q (w 0x5f4083801f068a 0x13ea004c00b0002 0x39c01980cf044e 0xb40a7800702f2) (w 0x3c004801b0056 0xd1419e833900be 0x2c0008107003e 0x2112000c00b108a)) (q (w 0x9443af40098016 0x39420481c90eda 0x16542db843b0846 0x114209817d0002) (w 0x7cc05b40118016 0x11d41cc820b08a6 0x10ec14585a30b1a 0x14ca009c17d08da))) (q (q (w 0x13ec224817902f6 0x44196849d07a6 0x11b41a281c9003e 0x5f407280130812) (w 0x10ec06c85b10846 0x104c00085950b6e 0x2c1478085008a 0x11bc28280aa8023)) (q (w 0x61c07b845308e2 0x96c12e847f11fa 0xe64206840f10e2 0x2442da83d501b6) (w 0xc92009c3ad0876 0x94402b826d00ca 0x5e1a281070eda 0xe64144801307e5)))) (q (q (q (w 0x10241f340138876 0xf540098475002e 0x165c0be84130392 0xa2c2d1858d01b2) (w 0xa3c2ca85b70876 0x400480850022 0x2c43080450016 0x11c06a82ca8027)) (q (w 0x1ec077800f00ae 0x4427b8013067a 0x40058107068a 0x15c09d40118012) (w 0x400480110027 0x17c02088108003 0x15c023839b064e 0x23c29880048013))) (q (q (w 0x72424782570e96 0x9b400481eb054e 0x19e4038805f0356 0xe6c03983270652) (w 0xcfc27c8057008e 0x41c1a280850b6e 0x60058001108a 0x124404a840508e9)) (q (w 0xb4011879911fa 0x6b40678143027a 0xbcc0208043013a 0x7f41938071000e) (w 0x11c02b8001003e 0x2c2ca80450826 0x8c0bc84fa800b 0x4603580310056)))))) (q (q (q (q (q (w 0x10dc1cb840108e9 0x16c42d0808308a6 0xcb422483d3093a 0x61c27d81790912) (w 0x542ca833b11fa 0x5e0be842308da 0x1f1c24e80510219 0x8442d8863f0cb6)) (q (w 0x58c1d681390426 0x20406080b30106 0x17e4011843f005a 0x11b42448011002e) (w 0x14196833f02fa 0xa9c00a85950006 0x214211800f0566 0x2c02280ef00be))) (q (q (w 0xe6c02b8067003e 0xbd2001c35d0002 0x1dc04c83f30616 0x24c14585610b1a) (w 0x17e415488fd091a 0xa2415b84090446 0xad423a829d086e 0x165420980790772)) (q (w 0x18420e8474800b 0x109c08b4011886e 0x1e6407280230846 0x524008821b11fa) (w 0x462ca820d0812 0x2b42ae856100a9 0x11b424e4015887e 0x13dc224842307a6)))) (q (q (q (w 0x14e4030874f02f2 0x1e6447e87f90436 0xadc14180150bf2 0x96c00284890022) (w 0x104c0be832b0b2a 0xfc476820d010a 0xcb419f80790082 0x3c004809f014e)) (q (w 0x114071805f0006 0xe6c02b801f0016 0x2c1a280470002 0x2c422800b020e) (w 0x34c1b980388003 0x21d404382c3096e 0x211410e815b04ce 0x1b9405f40038002))) (q (q (w 0x23417080130032 0x415d803b0b66 0x72001c00300b6 0xe00080030586) (w 0x21418684b700f9 0x272000c0010006 0x94a001c04b043e 0x2114000800d0442)) (q (w 0x4fa002c345020e 0x33c0038297022a 0x15c0238003013e 0x41c42280010112) (w 0xba001c005068a 0x1c02f80cf0322 0x22402b80470cf2 0xc007807b02ce))))) (w 0x21140838345000a 0x188c00081450002 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h43 h48 h67 h69 h73 h95 h96 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1490,(R (R Z2747 u119 119) u125 125),Z3926⟩,⟨Z638,(R u98 Z1841 98),Z2998,Z4045⟩,⟨Z952,Z2102,Z3319,Z4142⟩,⟨Z1235,(R Z2381 u112 112),Z3787,Z1235⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1534,Z2787,Z3949⟩,⟨(R Z720 u80 80),(R u34 Z1906 34),(R Z3094 u64 64),Z4063⟩,⟨Z1025,Z2205,Z3538,Z4164⟩,⟨(R u18 Z1297 18),(R (R Z2537 u81 81) u97 97),Z3833,(R u18 Z1297 18)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u16 Z1618 16),Z2859,Z3967⟩,⟨(R u16 Z783 16),Z1983,(R u63 Z3139 63),Z4083⟩,⟨(R u82 Z1109 82),(R Z2270 u112 112),Z3613,(R u82 Z1109 82)⟩,⟨Z1369,Z2616,Z3874,Z1369⟩⟩,⟨⟨(R u73 Z551 73),(R Z1770 u43 43),(R (R Z2959 u123 123) u125 125),Z4017⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2028 48),(R u63 Z3238 63),(R Z4114 u43 43)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u48 Z2332 48),Z3697,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1423,Z2678,Z3902,Z1423⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1497 u95 95) u125 125),Z2753,Z3933⟩,⟨(R u73 Z650 73),Z1866,(R u63 Z3019 63),Z4049⟩,⟨(R (R Z967 u67 67) u81 81),Z2117,Z3335,Z4150⟩,⟨(R Z1256 u9 9),(R u63 Z2396 63),Z3800,(R Z1256 u9 9)⟩⟩,⟨⟨Z392,Z1546,Z2802,Z3954⟩,⟨Z724,(R u98 Z1937 98),Z3113,(R (R Z4068 u43 43) u96 96)⟩,⟨Z1051,(R (R Z2221 u111 111) u123 123),Z3543,Z1051⟩,⟨(R u82 Z1319 82),(R u34 (R u18 Z2551 18) 34),Z3841,(R u82 Z1319 82)⟩⟩,⟨⟨(R u73 Z489 73),(R u34 (R u1 Z1666 1) 34),(R Z2908 u119 119),Z3973⟩,⟨(R u16 Z788 16),Z1997,(R Z3198 u64 64),Z4093⟩,⟨(R u82 Z1120 82),Z2297,Z3632,(R u82 Z1120 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2636,Z3878,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z595,Z1789,(R (R Z2964 u123 123) u125 125),(R Z4023 u43 43)⟩,⟨(R u82 Z909 82),Z2044,(R u63 Z3242 63),(R Z4120 u43 43)⟩,⟨Z1191,(R u48 Z2345 48),Z3738,Z1191⟩,⟨Z1430,Z2682,(R Z3907 u43 43),Z1430⟩⟩⟩,⟨⟨⟨Z289,Z1504,Z2761,Z3937⟩,⟨(R u73 Z657 73),Z1881,(R u63 Z3031 63),(R Z4054 u43 43)⟩,⟨(R u82 Z998 82),(R u98 Z2145 98),Z3467,Z4155⟩,⟨(R u73 Z1267 73),(R u48 (R u16 Z2450 16) 48),Z3808,(R u73 Z1267 73)⟩⟩,⟨⟨(R Z405 u80 80),(R u63 Z1562 63),(R u63 Z2814 63),Z3958⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1944 98),(R u63 Z3125 63),(R Z4073 u96 96)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u48 Z2240 48),Z3579,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1332 82),(R u98 (R u82 Z2577 82) 98),Z3858,(R u82 Z1332 82)⟩⟩,⟨⟨Z529,(R u98 Z1735 98),Z2933,Z3977⟩,⟨(R u48 (R u16 Z792 16) 48),(R (R Z2010 u111 111) u119 119),(R u128 Z3214 128),(R Z4103 u43 43)⟩,⟨Z1153,(R (R Z2323 u111 111) u125 125),Z3644,Z1153⟩,⟨Z1394,(R (R Z2646 u119 119) u123 123),Z3882,Z1394⟩⟩,⟨⟨(R Z614 u80 80),Z1799,Z2969,Z4034⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z2058 u112 112),(R u63 Z3246 63),Z4125⟩,⟨Z1202,Z2364,Z3758,Z1202⟩,⟨Z1447,Z2704,Z3914,Z1447⟩⟩⟩,⟨⟨⟨Z335,Z1513,Z2778,Z3944⟩,⟨Z707,(R (R Z1901 u69 69) u97 97),Z3079,Z4059⟩,⟨(R u82 Z1009 82),(R u98 Z2157 98),Z3496,Z4159⟩,⟨Z1274,Z2499,Z3827,Z1274⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u63 Z1569 63),(R u63 Z2821 63),Z3963⟩,⟨(R u16 Z778 16),Z1958,(R u63 Z3135 63),(R Z4077 u96 96)⟩,⟨(R u18 Z1094 18),Z2253,Z3593,(R u18 Z1094 18)⟩,⟨Z1350,Z2594,Z3864,Z1350⟩⟩,⟨⟨Z544,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2946,Z3985⟩,⟨(R u48 (R u16 Z797 16) 48),(R u48 Z2019 48),(R u128 Z3219 128),Z4109⟩,⟨Z1167,(R Z2327 u125 125),Z3683,Z1167⟩,⟨Z1404,Z2654,Z3886,Z1404⟩⟩,⟨⟨Z618,(R u98 Z1828 98),Z2990,(R Z4039 u43 43)⟩,⟨Z934,Z2093,(R u128 (R u127 Z3295 127) 128),Z4129⟩,⟨Z1218,(R Z2376 u112 112),Z3773,Z1218⟩,⟨Z1470,Z2726,Z3922,Z1470⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R Z1494 u95 95),(R (R Z2748 u119 119) u125 125),Z3928⟩,⟨(R u73 Z645 73),Z1852,Z3001,Z4046⟩,⟨Z961,(R u73 Z2103 73),Z3325,Z4144⟩,⟨Z1239,(R u63 (R u48 Z2385 48) 63),Z3789,Z1239⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1535,Z2788,(R Z3950 u43 43)⟩,⟨(R Z721 u80 80),(R u34 Z1911 34),(R Z3096 u64 64),Z4064⟩,⟨Z1037,(R (R Z2217 u111 111) u123 123),Z3539,Z4165⟩,⟨(R u18 Z1303 18),(R (R Z2538 u81 81) u97 97),Z3835,(R u18 Z1303 18)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u16 Z1620 16),(R Z2880 u64 64),Z3969⟩,⟨(R u48 (R u16 Z784 16) 48),Z1984,(R u63 Z3140 63),Z4087⟩,⟨(R u82 Z1113 82),(R Z2275 u112 112),Z3614,(R u82 Z1113 82)⟩,⟨Z1370,Z2619,Z3875,Z1370⟩⟩,⟨⟨(R u73 Z554 73),Z1777,(R (R Z2960 u123 123) u125 125),Z4018⟩,⟨(R u18 (R Z900 u2 2) 18),(R u48 Z2031 48),(R u63 Z3239 63),(R Z4117 u43 43)⟩,⟨Z1182,(R u48 Z2333 48),Z3704,Z1182⟩,⟨Z1424,Z2679,(R Z3903 u96 96),Z1424⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1499 u95 95) u125 125),Z2755,Z3934⟩,⟨(R u73 Z651 73),Z1867,(R u63 Z3023 63),(R Z4050 u96 96)⟩,⟨(R u18 Z983 18),(R u34 Z2122 34),Z3337,Z4152⟩,⟨Z1262,(R u63 Z2398 63),Z3801,Z1262⟩⟩,⟨⟨(R Z401 u80 80),(R Z1548 u96 96),Z2805,Z3955⟩,⟨Z750,(R u98 Z1938 98),(R u128 Z3114 128),(R Z4069 u96 96)⟩,⟨Z1053,(R (R Z2222 u111 111) u123 123),Z3561,Z1053⟩,⟨(R u82 Z1323 82),(R u34 (R u18 Z2557 18) 34),Z3848,(R u82 Z1323 82)⟩⟩,⟨⟨Z497,(R u34 (R u1 Z1668 1) 34),Z2912,Z3974⟩,⟨(R u16 Z789 16),(R (R Z2005 u111 111) u119 119),(R Z3199 u64 64),Z4095⟩,⟨Z1129,Z2299,Z3635,Z1129⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3879,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z611,(R (R Z1794 u67 67) u97 97),Z2965,Z4028⟩,⟨(R u82 Z910 82),Z2047,(R u63 Z3243 63),(R Z4121 u43 43)⟩,⟨Z1192,Z2361,Z3739,Z1192⟩,⟨Z1436,Z2697,Z3908,Z1436⟩⟩⟩,⟨⟨⟨Z300,Z1507,Z2767,Z3939⟩,⟨Z660,Z1886,(R u63 Z3036 63),Z4055⟩,⟨(R u82 Z1000 82),(R u98 Z2148 98),Z3488,Z4156⟩,⟨Z1268,(R u48 (R u16 Z2453 16) 48),Z3813,Z1268⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u63 Z1563 63),(R u63 Z2815 63),Z3959⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1948 98),(R u63 Z3126 63),(R Z4074 u96 96)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u48 Z2242 48),Z3582,(R (R Z1072 u69 69) u81 81)⟩,⟨Z1341,(R u98 (R u82 Z2583 82) 98),Z3860,Z1341⟩⟩,⟨⟨(R u73 Z539 73),(R u98 Z1736 98),Z2934,Z3978⟩,⟨(R u48 (R u16 Z793 16) 48),Z2011,(R u128 Z3215 128),Z4104⟩,⟨Z1154,(R Z2324 u111 111),Z3661,Z1154⟩,⟨Z1398,Z2647,Z3883,Z1398⟩⟩,⟨⟨Z615,(R u34 Z1813 34),Z2977,(R Z4035 u96 96)⟩,⟨Z917,Z2064,(R (R u63 Z3247 63) u64 64),Z4126⟩,⟨Z1211,Z2365,Z3762,Z1211⟩,⟨Z1452,Z2721,Z3917,Z1452⟩⟩⟩,⟨⟨⟨Z336,Z1515,Z2781,Z3945⟩,⟨Z716,(R (R Z1903 u69 69) u97 97),Z3086,Z4060⟩,⟨(R u82 Z1011 82),(R u98 Z2160 98),Z3517,Z4160⟩,⟨(R u73 Z1277 73),Z2511,Z3828,(R u73 Z1277 73)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u63 Z1571 63),(R u63 Z2823 63),Z3964⟩,⟨(R u16 Z780 16),Z1959,(R u63 Z3136 63),(R Z4078 u96 96)⟩,⟨(R u82 Z1103 82),Z2257,Z3594,(R u82 Z1103 82)⟩,⟨Z1356,Z2602,Z3866,Z1356⟩⟩,⟨⟨Z545,Z1746,Z2947,(R Z3987 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u48 Z2020 48),Z3222,Z4110⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2328 u111 111) u125 125),Z3684,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1412,Z2655,Z3896,Z1412⟩⟩,⟨⟨Z628,(R u98 Z1836 98),Z2994,Z4040⟩,⟨Z935,(R u73 Z2094 73),(R u128 (R (R Z3316 u96 96) u112 112) 128),Z4130⟩,⟨Z1224,(R Z2377 u112 112),Z3774,Z1224⟩,⟨Z1471,Z2733,Z3923,Z1471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z1495 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),(R Z3929 u43 43)⟩,⟨Z647,Z1854,Z3015,Z4047⟩,⟨(R (R Z964 u67 67) u81 81),(R u73 Z2106 73),Z3328,Z4146⟩,⟨Z1242,(R u63 (R u48 Z2390 48) 63),Z3791,Z1242⟩⟩,⟨⟨(R u16 Z362 16),Z1536,Z2789,Z3951⟩,⟨Z722,(R u98 Z1932 98),(R Z3097 u64 64),(R Z4065 u96 96)⟩,⟨Z1038,(R Z2218 u111 111),Z3540,Z4166⟩,⟨(R u18 Z1306 18),(R (R Z2539 u81 81) u97 97),Z3837,(R u18 Z1306 18)⟩⟩,⟨⟨(R u73 Z455 73),(R Z1628 u64 64),(R Z2883 u64 64),(R Z3970 u43 43)⟩,⟨(R u48 (R u16 Z786 16) 48),Z1985,Z3177,Z4088⟩,⟨(R u82 Z1115 82),Z2276,Z3619,(R u82 Z1115 82)⟩,⟨Z1375,Z2620,Z3876,Z1375⟩⟩,⟨⟨Z557,Z1778,(R (R Z2961 u123 123) u125 125),(R Z4019 u96 96)⟩,⟨(R u82 Z906 82),Z2040,(R u63 Z3240 63),(R Z4118 u43 43)⟩,⟨Z1184,Z2339,Z3733,Z1184⟩,⟨Z1428,Z2680,Z3904,Z1428⟩⟩⟩,⟨⟨⟨Z287,Z1500,Z2756,Z3935⟩,⟨Z654,Z1875,(R u63 Z3025 63),Z4051⟩,⟨(R u18 Z985 18),(R u34 Z2125 34),Z3339,Z4153⟩,⟨(R u73 Z1264 73),(R u48 Z2440 48),Z3803,(R u73 Z1264 73)⟩⟩,⟨⟨(R Z403 u80 80),(R u63 Z1557 63),(R u63 Z2808 63),Z3956⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1942 98),(R u128 Z3115 128),(R Z4071 u96 96)⟩,⟨Z1058,Z2223,Z3572,Z1058⟩,⟨(R u82 Z1325 82),(R u34 (R u18 Z2560 18) 34),Z3849,(R u82 Z1325 82)⟩⟩,⟨⟨Z498,(R u34 (R u1 Z1669 1) 34),Z2917,Z3975⟩,⟨(R u48 (R u16 Z790 16) 48),(R (R Z2008 u111 111) u119 119),(R Z3200 u64 64),Z4099⟩,⟨Z1141,Z2300,Z3639,Z1141⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z3880,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z1795 u67 67) u97 97),Z2966,Z4030⟩,⟨(R u82 Z912 82),Z2053,(R u63 Z3244 63),(R Z4122 u43 43)⟩,⟨Z1197,Z2362,Z3741,Z1197⟩,⟨Z1440,Z2699,Z3911,Z1440⟩⟩⟩,⟨⟨⟨Z320,Z1509,Z2768,Z3940⟩,⟨(R u73 Z663 73),Z1892,Z3071,Z4057⟩,⟨(R u82 Z1007 82),(R u98 Z2151 98),Z3489,Z4157⟩,⟨(R u73 Z1271 73),(R (R u48 Z2456 48) u64 64),Z3816,(R u73 Z1271 73)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u63 Z1566 63),(R u63 Z2817 63),Z3960⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1949 98),(R u63 Z3127 63),(R Z4075 u96 96)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2243,Z3589,(R (R Z1074 u69 69) u81 81)⟩,⟨Z1343,(R u98 (R u82 Z2586 82) 98),Z3861,Z1343⟩⟩,⟨⟨(R u73 Z541 73),(R u98 Z1739 98),Z2935,Z3979⟩,⟨(R u48 (R u16 Z795 16) 48),(R u48 Z2013 48),(R u128 Z3216 128),Z4107⟩,⟨Z1155,(R (R Z2325 u111 111) u125 125),Z3680,Z1155⟩,⟨Z1401,Z2652,Z3884,Z1401⟩⟩,⟨⟨(R Z616 u80 80),(R u98 Z1826 98),Z2978,Z4036⟩,⟨Z922,(R (R Z2088 u9 9) u43 43),(R u128 (R u127 Z3291 127) 128),Z4127⟩,⟨Z1212,Z2374,Z3763,Z1212⟩,⟨Z1455,Z2722,Z3918,Z1455⟩⟩⟩,⟨⟨⟨Z346,Z1516,Z2782,(R Z3946 u96 96)⟩,⟨(R Z718 u80 80),(R (R Z1904 u69 69) u97 97),(R Z3092 u64 64),Z4061⟩,⟨(R u82 Z1012 82),Z2166,Z3525,Z4161⟩,⟨(R u73 Z1280 73),Z2512,Z3829,(R u73 Z1280 73)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u63 Z1572 63),(R u63 Z2824 63),Z3965⟩,⟨(R u48 (R u16 Z781 16) 48),Z1979,(R u63 Z3137 63),Z4079⟩,⟨(R u82 Z1107 82),Z2258,Z3595,(R u82 Z1107 82)⟩,⟨Z1363,Z2608,Z3868,Z1363⟩⟩,⟨⟨Z548,Z1752,Z2948,Z4002⟩,⟨(R u18 (R u1 Z836 1) 18),Z2021,(R Z3228 u125 125),Z4112⟩,⟨(R (R Z1179 u95 95) u119 119),Z2329,Z3686,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1413,Z2656,Z3897,Z1413⟩⟩,⟨⟨Z632,(R u98 Z1837 98),Z2995,Z4043⟩,⟨Z948,Z2096,Z3317,Z4131⟩,⟨Z1227,(R Z2378 u112 112),Z3784,Z1227⟩,⟨Z1473,Z2736,Z3924,Z1473⟩⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R Z1496 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z3930⟩,⟨Z648,Z1860,Z3017,Z4048⟩,⟨(R (R Z966 u67 67) u81 81),(R u73 Z2109 73),Z3333,Z4148⟩,⟨Z1248,(R u63 (R u48 Z2392 48) 63),Z3792,Z1248⟩⟩,⟨⟨Z391,Z1545,Z2793,Z3953⟩,⟨(R Z723 u80 80),(R u98 Z1936 98),(R u128 Z3109 128),(R Z4067 u96 96)⟩,⟨Z1044,(R (R Z2219 u111 111) u123 123),Z3542,Z4167⟩,⟨(R u82 Z1316 82),Z2541,Z3840,(R u82 Z1316 82)⟩⟩,⟨⟨(R u73 Z486 73),(R u34 (R u1 Z1663 1) 34),(R Z2884 u64 64),Z3971⟩,⟨(R u48 (R u16 Z787 16) 48),Z1991,Z3194,Z4091⟩,⟨(R u82 Z1119 82),Z2294,Z3620,(R u82 Z1119 82)⟩,⟨(R Z1388 u95 95),Z2630,Z3877,(R Z1388 u95 95)⟩⟩,⟨⟨Z565,Z1780,(R Z2962 u123 123),Z4020⟩,⟨(R u82 Z907 82),Z2041,(R u63 Z3241 63),(R Z4119 u43 43)⟩,⟨Z1187,(R u48 Z2343 48),Z3735,Z1187⟩,⟨Z1429,Z2681,Z3906,Z1429⟩⟩⟩,⟨⟨⟨Z288,Z1503,Z2757,Z3936⟩,⟨(R u73 Z656 73),Z1880,(R u63 Z3029 63),Z4053⟩,⟨(R u82 Z997 82),(R u34 Z2131 34),Z3341,Z4154⟩,⟨Z1265,(R u48 (R u16 Z2448 16) 48),Z3806,Z1265⟩⟩,⟨⟨(R Z404 u80 80),(R u63 Z1560 63),(R u63 Z2811 63),Z3957⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1943 98),Z3117,(R Z4072 u96 96)⟩,⟨Z1064,(R u48 Z2235 48),Z3574,Z1064⟩,⟨(R u82 Z1329 82),(R u34 (R u18 Z2561 18) 34),Z3854,(R u82 Z1329 82)⟩⟩,⟨⟨Z512,(R u34 (R Z1729 u2 2) 34),Z2922,Z3976⟩,⟨(R u16 Z791 16),(R (R Z2009 u111 111) u119 119),(R Z3201 u64 64),Z4101⟩,⟨Z1151,Z2302,Z3641,Z1151⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z3881,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z1796 u67 67) u97 97),Z2968,Z4032⟩,⟨(R u82 Z914 82),Z2056,(R u63 Z3245 63),(R Z4123 u43 43)⟩,⟨Z1200,Z2363,Z3756,Z1200⟩,⟨(R Z1442 u96 96),Z2700,Z3913,(R Z1442 u96 96)⟩⟩⟩,⟨⟨⟨Z334,Z1510,Z2776,Z3943⟩,⟨(R Z668 u69 69),(R (R Z1900 u69 69) u97 97),Z3074,Z4058⟩,⟨(R u82 Z1008 82),(R u98 Z2154 98),Z3495,Z4158⟩,⟨(R u73 Z1273 73),Z2488,Z3826,(R u73 Z1273 73)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u63 Z1568 63),(R u63 Z2820 63),Z3961⟩,⟨(R (R Z776 u95 95) u111 111),Z1955,(R u63 Z3128 63),(R Z4076 u96 96)⟩,⟨(R u18 Z1089 18),Z2252,Z3591,(R u18 Z1089 18)⟩,⟨Z1345,(R u98 (R u82 Z2587 82) 98),Z3862,Z1345⟩⟩,⟨⟨(R u73 Z542 73),(R u98 Z1740 98),Z2938,Z3980⟩,⟨(R u48 (R u16 Z796 16) 48),(R u48 Z2016 48),(R u128 Z3217 128),Z4108⟩,⟨Z1156,(R (R Z2326 u111 111) u125 125),Z3682,Z1156⟩,⟨Z1403,Z2653,Z3885,Z1403⟩⟩,⟨⟨(R Z617 u80 80),(R u98 Z1827 98),Z2989,Z4038⟩,⟨Z926,Z2091,(R u128 (R u127 Z3292 127) 128),Z4128⟩,⟨Z1215,Z2375,Z3767,Z1215⟩,⟨Z1469,Z2724,Z3919,Z1469⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z1532,Z2783,Z3947⟩,⟨(R Z719 u80 80),Z1905,(R Z3093 u64 64),Z4062⟩,⟨Z1023,Z2198,Z3536,Z4163⟩,⟨Z1288,Z2525,Z3830,Z1288⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u63 Z1573 63),(R u63 Z2826 63),(R Z3966 u96 96)⟩,⟨(R u16 Z782 16),Z1982,(R u63 Z3138 63),(R Z4081 u43 43)⟩,⟨(R u82 Z1108 82),Z2259,Z3596,(R u82 Z1108 82)⟩,⟨Z1366,Z2615,Z3873,Z1366⟩⟩,⟨⟨(R u73 Z550 73),Z1765,Z2958,Z4007⟩,⟨(R u18 (R u1 Z838 1) 18),(R u48 Z2025 48),(R u63 Z3237 63),Z4113⟩,⟨(R (R Z1180 u95 95) u119 119),(R u48 Z2330 48),Z3688,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1415,Z2671,Z3901,Z1415⟩⟩,⟨⟨Z634,(R u98 Z1839 98),Z2997,Z4044⟩,⟨Z950,(R u73 Z2100 73),Z3318,Z4132⟩,⟨(R Z1230 u96 96),(R Z2379 u112 112),Z3786,(R Z1230 u96 96)⟩,⟨Z1478,Z2745,(R Z3925 u96 96),Z1478⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
