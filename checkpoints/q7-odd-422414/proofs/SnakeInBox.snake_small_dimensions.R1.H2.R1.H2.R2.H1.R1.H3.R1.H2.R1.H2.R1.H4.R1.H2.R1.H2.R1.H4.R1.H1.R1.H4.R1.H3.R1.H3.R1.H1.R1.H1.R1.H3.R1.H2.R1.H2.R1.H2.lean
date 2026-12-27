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
private def s2242575 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 3825639475) (lf 128658297356515) (lf 3506539)) (node (lf 1237015) (lf 68723570745373) (lf 7449960551) (lf 10201096216)) (node (lf 2080612377) (lf 50033081294923) (lf 8255332459) (lf 126455514972206)) (node (lf 128654538801323) (lf 14832804051) (lf 3359031) (lf 133055537627226))) (node (node (lf 5033517067) (lf 34638441930803) (lf 108203214782563847118798886) (lf 3252619)) (node (lf 101715094462601) (lf 4228243487) (lf 13577312605488510992432) (lf 102265050841116)) (node (lf 1482921) (lf 14027432139) (lf 1007727) (lf 133053121708086)) (node (lf 8707709976289488486540) (lf 8120901717) (lf 3244349) (lf 15436021862))) (node (node (lf 113811198828687) (lf 66524279136309) (lf 108807751456828358694338600) (lf 3359103)) (node (lf 102815008792731) (lf 1876173) (lf 2007157) (lf 102265185058846)) (node (lf 127005338443943) (lf 114912858300615) (lf 3449251) (lf 1753155)) (node (lf 1450033) (lf 120410617757850) (lf 3359055) (lf 1450033))) (node (node (lf 936845489248239752) (lf 32439015923739) (lf 129758144512170) (lf 14362476560)) (node (lf 990878240020267148) (lf 5436416071) (lf 66528440393833) (lf 13825064995)) (node (lf 12416589993) (lf 114912656949392) (lf 3309863) (lf 133054732320846)) (node (lf 63225610018867) (lf 778319) (lf 3490145) (lf 63225610018867)))) (node (node (node (lf 4764917767) (lf 7852204085) (lf 827491) (lf 3285391)) (node (lf 12282175639) (lf 12685107373) (lf 7449927727) (lf 10201374744)) (node (lf 253969) (lf 99739700883462732043010058) (lf 8255266875) (lf 11677925422)) (node (lf 3288703019) (lf 14564368533) (lf 3506487) (lf 15704342629))) (node (node (lf 112711552966797) (lf 93696104730989123407757334) (lf 127558852821190) (lf 3449251)) (node (lf 119309428007049) (lf 1515697) (lf 1990771) (lf 119857237147676)) (node (lf 1876149) (lf 14832771277) (lf 974943) (lf 113262180548666)) (node (lf 25841409253391) (lf 119311441666201) (lf 3547567) (lf 15704457322))) (node (node (lf 113261375897743) (lf 66524279021593) (lf 59930564976683) (lf 3473791)) (node (lf 120409073885339) (lf 56630151028807) (lf 68727597867093) (lf 119857371365406)) (node (lf 126455515512999) (lf 114363102445710) (lf 3383707) (lf 15704342595)) (node (lf 62125695672337) (lf 68725718605901) (lf 3490127) (lf 62125695672337))) (node (node (lf 1269911) (lf 94905178124557991190806554) (lf 68727060930667) (lf 126453501706256)) (node (lf 990895282651824268) (lf 7047159881) (lf 66528306077785) (lf 917539)) (node (lf 15637749897) (lf 1522279351851835458) (lf 3326251) (lf 1753189)) (node (lf 11289920815357093109794) (lf 6376071249) (lf 3342691) (lf 11289920815357093109794)))) (node (node (node (lf 110511187435657) (lf 16443154611) (lf 1876195) (lf 3457393)) (node (lf 118209782161559) (lf 12685058205) (lf 62129856946225) (lf 10201464856)) (node (lf 204817) (lf 129207314784459) (lf 68727329366109) (lf 113261912113206)) (node (lf 11879686315) (lf 119311441649815) (lf 3309881) (lf 16241279077))) (node (node (lf 25840603766799) (lf 101717107859607) (lf 1908841) (lf 3219847)) (node (lf 7969822186296669536392) (lf 680003) (lf 111830139851395719213236274) (lf 128653330300956)) (node (lf 56628003282983) (lf 14832738445) (lf 778303) (lf 15369453626)) (node (lf 91277957943849737030778894) (lf 104576584825608357357961290) (lf 3260741) (lf 1015920))) (node (node (lf 97316511015049) (lf 12416639145) (lf 109412288176133265261609002) (lf 85771570872336)) (node (lf 14698373275) (lf 118211393167559) (lf 134706416615604) (lf 128653464518686)) (node (lf 3825541159) (lf 5436465225) (lf 3178789) (lf 1015875)) (node (lf 11879702697) (lf 8389369885) (lf 3391835) (lf 11879702697))) (node (node (lf 1728667) (lf 103366643826842) (lf 110016382146554406048989228) (lf 9664659472)) (node (lf 2080563215) (lf 13490512009) (lf 13872496543863466164280) (lf 100067235512366)) (node (lf 58827831894059) (lf 133605361361107) (lf 3457327) (lf 1753200)) (node (lf 12550840499) (lf 729169) (lf 3457383) (lf 12550840499)))) (node (node (node (lf 1812062219) (lf 16443220149) (lf 1892455) (lf 3391859)) (node (lf 118209782210711) (lf 4228341807) (lf 62129722695729) (lf 86871887822876)) (node (lf 811043) (lf 128657491853515) (lf 14020088513050675347516) (lf 15369420854)) (node (lf 12685025453) (lf 118761685926038) (lf 3440955) (lf 1876092))) (node (node (lf 43433863667727) (lf 828762948696850582) (lf 66527500754985) (lf 3441021)) (node (lf 50031738724379) (lf 1679561) (lf 134156727894194) (lf 10469998620)) (node (lf 56628003266567) (lf 100949364644900102929465414) (lf 3285391) (lf 133053390143546)) (node (lf 96218744414351) (lf 120960977617098) (lf 3293511) (lf 96218744414351))) (node (node (lf 792713258540826760) (lf 833265998702641304) (lf 130307900334251) (lf 100065222246416)) (node (lf 103914386186381) (lf 117661570236615) (lf 8121147447) (lf 10604216350)) (node (lf 89464347826477860678582280) (lf 7583965257) (lf 3309861) (lf 15369617486)) (node (lf 11879653521) (lf 121510666338460) (lf 3375457) (lf 11879653521))) (node (node (lf 14295441557) (lf 68723570860085) (lf 7584211051) (lf 10200834072)) (node (lf 10671571094) (lf 15638143177) (lf 8389615731) (lf 14362722350)) (node (lf 129204361732267) (lf 16309248211) (lf 3326257) (lf 15369715802)) (node (lf 133603213631667) (lf 106993846205060452603936802) (lf 3342697) (lf 133603213631667))))) (node (node (node (node (lf 1006706695) (lf 4094074931) (lf 133056343867619) (lf 3539307)) (node (lf 30238650343447) (lf 11658617006051033448476) (lf 7449960527) (lf 113259898847256)) (node (lf 253981) (lf 58829979639883) (lf 8255332443) (lf 128654538260526)) (node (lf 128655344107691) (lf 16443416787) (lf 3408183) (lf 14630715482))) (node (node (lf 95118293082253) (lf 31339772796967) (lf 108203214782563847118569510) (lf 3375481)) (node (lf 119309428007063) (lf 12685090993) (lf 13577312605488510795824) (lf 10469531676)) (node (lf 1876137) (lf 14832738507) (lf 1007711) (lf 12214796342)) (node (lf 1433647) (lf 8120901705) (lf 3277117) (lf 15436054630))) (node (node (lf 95668115996815) (lf 66524279136297) (lf 128108407095464) (lf 3383707)) (node (lf 120407194837147) (lf 1876181) (lf 68727597867123) (lf 10603749406)) (node (lf 127005875314855) (lf 113813078204559) (lf 3482023) (lf 14630469699)) (node (lf 62125695688749) (lf 1810525) (lf 3408207) (lf 62125695688749))) (node (node (lf 1269909) (lf 94905178124558541550665770) (lf 129758144315562) (lf 119856431841296)) (node (lf 990895282651873428) (lf 7047028807) (lf 66528440393785) (lf 1753123)) (node (lf 11879653513) (lf 1728595) (lf 3326247) (lf 13825409102)) (node (lf 63225878454323) (lf 778271) (lf 3514795) (lf 63225878454323)))) (node (node (node (lf 4765048839) (lf 7852236853) (lf 860261) (lf 3375473)) (node (lf 14429659287) (lf 12685107357) (lf 7449731119) (lf 15369175064)) (node (lf 1946361873) (lf 99740291233316286277107722) (lf 8255135803) (lf 11677958190)) (node (lf 4094042157) (lf 16443482325) (lf 3522871) (lf 15705350250))) (node (node (lf 112161729937549) (lf 93696104730988573316399126) (lf 127558852821158) (lf 3473785)) (node (lf 828746454143238280) (lf 12617973936) (lf 64329148424243) (lf 10469810204)) (node (lf 125356406571176) (lf 15906513101) (lf 974911) (lf 14362820666)) (node (lf 91277957943850287122169894) (lf 119311374647496) (lf 3178821) (lf 15704490090))) (node (node (lf 1187857) (lf 11511025036863824265240) (lf 61030076801099) (lf 3506559)) (node (lf 12550660251) (lf 56630151012359) (lf 68727597867061) (lf 10604027934)) (node (lf 126456052383911) (lf 113813011087502) (lf 3211529) (lf 917571)) (node (lf 11215841098488869093392) (lf 68725718605853) (lf 3162451) (lf 11215841098488869093392))) (node (node (lf 1466519) (lf 103916399648939) (lf 68726792478765) (lf 128652524994576)) (node (lf 1302559) (lf 14027399367) (lf 66528306077753) (lf 16241279011)) (node (lf 1400875) (lf 120410953392339) (lf 3359023) (lf 1876182)) (node (lf 102816619602099) (lf 6241853521) (lf 3359079) (lf 102816619602099)))) (node (node (node (lf 110512261243017) (lf 12685090997) (lf 1908965) (lf 3482023)) (node (lf 12282224791) (lf 12684992669) (lf 62129856913489) (lf 133051108442136)) (node (lf 319523) (lf 129207314800843) (lf 68727329366077) (lf 14362787894)) (node (lf 12684992683) (lf 118211661586583) (lf 3326265) (lf 16242221170))) (node (node (lf 43433863553039) (lf 100617327796375) (lf 66528037642343) (lf 3375485)) (node (lf 972878684850667656) (lf 811075) (lf 111830139851395168316571698) (lf 10469900316)) (node (lf 56628540153895) (lf 15906480269) (lf 14093861976347205419070) (lf 126456320278586)) (node (lf 97318524510375) (lf 104576584825608357357961242) (lf 3293509) (lf 16241328242))) (node (node (lf 97316510998665) (lf 12416639129) (lf 109412288176133265261412394) (lf 86871082516496)) (node (lf 1286173) (lf 127007486189767) (lf 134705476960436) (lf 10604118046)) (node (lf 3825606697) (lf 7583965263) (lf 3195173) (lf 14362984526)) (node (lf 97318524493969) (lf 121510733455517) (lf 3473755) (lf 97318524493969))) (node (node (lf 1728691) (lf 103366643761306) (lf 130307900154029) (lf 9664692240)) (node (lf 17044242358287) (lf 14564335817) (lf 13872496543863466033208) (lf 102266258800686)) (node (lf 90068884478223274941366282) (lf 133605361377491) (lf 3506479) (lf 16242098290)) (node (lf 133603213615283) (lf 1585318752055656528) (lf 3506535) (lf 133603213615283)))) (node (node (node (lf 2885804043) (lf 16443154581) (lf 57731273482311) (lf 3424627)) (node (lf 1253401) (lf 4228341791) (lf 62129722499121) (lf 10469269532)) (node (lf 434221) (lf 1679437) (lf 14020088513050675216444) (lf 126456051843126)) (node (lf 15906250925) (lf 118761685827734) (lf 3473723) (lf 128658296356966))) (node (node (lf 96217938927759) (lf 101167352037526) (lf 66528037642313) (lf 3473789)) (node (lf 32437673615371) (lf 1745097) (lf 134156727763122) (lf 10603487262)) (node (lf 88858040197222780681601030) (lf 100949364644900102929465358) (lf 3293443) (lf 12483231802)) (node (lf 96768768688294) (lf 990912328639266970) (lf 3342663) (lf 96768768688294))) (node (node (lf 936828446616682632) (lf 1531963) (lf 130307900137643) (lf 102264245534736)) (node (lf 103914386137229) (lf 126457663258823) (lf 7986896999) (lf 11677319203)) (node (lf 12416524455) (lf 7583965201) (lf 3326245) (lf 126457662455886)) (node (lf 797232803100295312) (lf 121510666272924) (lf 3408225) (lf 797232803100295312))) (node (node (lf 12147990677) (lf 68723570860077) (lf 7584211047) (lf 95667712540696)) (node (lf 10671571086) (lf 14564270217) (lf 8389615723) (lf 119858445107246)) (node (lf 129205167038635) (lf 7852433491) (lf 3162419) (lf 126458467762266)) (node (lf 16308953267) (lf 106994141352965631956762658) (lf 3359083) (lf 16308953267))))) (node (node (node (node (lf 2617368583) (lf 7852171315) (lf 133056612303075) (lf 3244397)) (node (lf 30238650327047) (lf 11658900734476825231388) (lf 7449960495) (lf 14362542104)) (node (lf 2080579601) (lf 50033081278475) (lf 8255332411) (lf 11677859886)) (node (lf 128655344124075) (lf 14832836821) (lf 3424567) (lf 14630748250))) (node (node (lf 112710479126669) (lf 93696104730989123407855654) (lf 108203214782563297027211302) (lf 3408249)) (node (lf 101715094446217) (lf 1548473) (lf 13577312605488242360368) (lf 113260167282716)) (node (lf 1482925) (lf 15906480331) (lf 1007679) (lf 12214829110)) (node (lf 26941189349415) (lf 8120901657) (lf 3309885) (lf 15704391786))) (node (node (lf 113260302041231) (lf 66524279136281) (lf 1925227) (lf 3408255)) (node (lf 12550643867) (lf 125358554317000) (lf 66528306159701) (lf 113260301500446)) (node (lf 127005875364007) (lf 114363102478534) (lf 3514795) (lf 1876035)) (node (lf 62125695688745) (lf 8389369947) (lf 3440975) (lf 62125695688745))) (node (node (lf 1466517) (lf 94905178124558541550665754) (lf 129207784521898) (lf 9664503824)) (node (lf 990895282651873420) (lf 5973352521) (lf 66528440295513) (lf 1876003)) (node (lf 15637815465) (lf 63228026200147) (lf 3424553) (lf 13825441870)) (node (lf 63225878470707) (lf 6376087631) (lf 3162467) (lf 63225878470707)))) (node (node (node (lf 9740205143287027277830) (lf 12416622771) (lf 893029) (lf 3408241)) (node (lf 100615985504407) (lf 103916399665309) (lf 62129856946281) (lf 126454038577176)) (node (lf 237593) (lf 120410416455883) (lf 68727732084845) (lf 102266795671606)) (node (lf 7315267629) (lf 14832803989) (lf 3211577) (lf 917605))) (node (node (lf 112161730035853) (lf 101717107957927) (lf 127558852591782) (lf 3506553)) (node (lf 972861642219094152) (lf 581699) (lf 111830139851395719213367378) (lf 15369207836)) (node (lf 1368103) (lf 14027432077) (lf 909407) (lf 119859250413626)) (node (lf 91277957943850287122169870) (lf 119311240331416) (lf 3195205) (lf 16241279088))) (node (node (lf 79724190736521) (lf 12416639157) (lf 58830516477995) (lf 3539327)) (node (lf 14698143899) (lf 12027628456416746422278) (lf 134706483601589) (lf 15369224222)) (node (lf 1384489) (lf 1712209) (lf 3490079) (lf 16241279043)) (node (lf 11879702701) (lf 8389369941) (lf 3342675) (lf 11879702701))) (node (node (lf 1728663) (lf 102816351084699) (lf 68727060930637) (lf 9664593936)) (node (lf 2080595991) (lf 14564270279) (lf 66527500640313) (lf 983075)) (node (lf 32438747504683) (lf 133605092925651) (lf 3408175) (lf 15436791910)) (node (lf 12282405043) (lf 761945) (lf 3408231) (lf 12282405043)))) (node (node (node (lf 109962438246537) (lf 12416622741) (lf 1941733) (lf 3506545)) (node (lf 14429708439) (lf 851282596235411612) (lf 62129856913457) (lf 10201530392)) (node (lf 352291) (lf 119860593524939) (lf 68727329235005) (lf 119858981978166)) (node (lf 11611234445) (lf 118761685926086) (lf 3359035) (lf 1876088))) (node (node (lf 25840603750411) (lf 101167352135846) (lf 62129454243913) (lf 3391869)) (node (lf 972878684850651272) (lf 696393) (lf 133605898215603) (lf 133051376877596)) (node (lf 30239724199943) (lf 1695823) (lf 3162371) (lf 128655343566906)) (node (lf 97318524510351) (lf 104576584825608357357895706) (lf 3342661) (lf 16241361010))) (node (node (lf 114910844559501) (lf 12416622745) (lf 109412288176132714901618730) (lf 9663963152)) (node (lf 86322065875085) (lf 127008023060679) (lf 8121147507) (lf 133051511095326)) (node (lf 7046832169) (lf 5436465169) (lf 3227941) (lf 119860592590926)) (node (lf 11879702673) (lf 121510733389981) (lf 3490139) (lf 11879702673))) (node (node (lf 945853788618670228) (lf 102816283967642) (lf 130307833233612) (lf 85772107743256)) (node (lf 86441664369572064459407374) (lf 15638077641) (lf 13872496543862660726840) (lf 11677491246)) (node (lf 90068884532266470469812234) (lf 14698602707) (lf 3522863) (lf 1753208)) (node (lf 16308936883) (lf 1859683) (lf 3539303) (lf 16308936883)))) (node (node (node (lf 5033287691) (lf 9002857885867424759956) (lf 65427989127207) (lf 3506547)) (node (lf 84122774184073) (lf 4228309039) (lf 62129454063665) (lf 95667980976156)) (node (lf 10773348927599370633250) (lf 5436448843) (lf 14020088513050138345532) (lf 128655075131446)) (node (lf 15906349229) (lf 118211594469526) (lf 3506491) (lf 15435956326))) (node (node (lf 113810124972175) (lf 100617260679318) (lf 66528037642281) (lf 3506557)) (node (lf 50031738740763) (lf 1876169) (lf 1099011914909499570) (lf 95668115193886)) (node (lf 88859811120682653817520134) (lf 100949364644900102929432590) (lf 3326211) (lf 12483264570)) (node (lf 96768768688270) (lf 120960977617050) (lf 3162443) (lf 96768768688270))) (node (node (lf 936845489248256140) (lf 34638710399019) (lf 129207851638955) (lf 9664225296)) (node (lf 121508719730829) (lf 126458200129735) (lf 7986896951) (lf 12214255651)) (node (lf 11342766217) (lf 114912858316945) (lf 3162407) (lf 128656685744206)) (node (lf 1466419) (lf 121510263619740) (lf 3440993) (lf 1466419))) (node (node (lf 99516339658901) (lf 68723570860061) (lf 7584211023) (lf 100065759117336)) (node (lf 10671538318) (lf 15638012041) (lf 8389615707) (lf 11677769774)) (node (lf 129205167055019) (lf 7852499029) (lf 3277107) (lf 128657491050586)) (node (lf 16308986035) (lf 106994141370980030466244642) (lf 3391851) (lf 16308986035))))) (node (node (node (node (lf 4764852231) (lf 4094107701) (lf 1876069) (lf 3309933)) (node (lf 10671562903) (lf 12685107381) (lf 7449927759) (lf 119856968712216)) (node (lf 253977) (lf 58829979607051) (lf 8255266907) (lf 133052584837166)) (node (lf 1417261) (lf 16443449557) (lf 3473719) (lf 15436914790))) (node (node (lf 112711552868493) (lf 93696104730989123407855638) (lf 127008828350631) (lf 3424633)) (node (lf 119309428007061) (lf 1548465) (lf 13577312604388730732592) (lf 14362574876)) (node (lf 1876141) (lf 13758980237) (lf 974959) (lf 12482797626)) (node (lf 26941189316623) (lf 119311441764505) (lf 3350935) (lf 133056611369066))) (node (node (lf 113261375783055) (lf 66524279119897) (lf 59930565173323) (lf 3441023)) (node (lf 14698127515) (lf 1630279) (lf 66528306159669) (lf 14362591262)) (node (lf 100067236446375) (lf 114363102478478) (lf 3547567) (lf 15435874371)) (node (lf 62125695688721) (lf 6241869853) (lf 3457359) (lf 62125695688721))) (node (node (lf 1728661) (lf 94905178124558541550600218) (lf 1941613) (lf 15369109520)) (node (lf 8117414155484147122316) (lf 7047094345) (lf 66528440295481) (lf 15435874339)) (node (lf 15637881001) (lf 1522266157712302146) (lf 3162411) (lf 14631485530)) (node (lf 11289668611578937106466) (lf 6376087583) (lf 3309923) (lf 11289668611578937106466)))) (node (node (node (lf 92919001391241) (lf 12685058227) (lf 958565) (lf 3441009)) (node (lf 118208171548823) (lf 103916399599773) (lf 62129856946257) (lf 128653061865496)) (node (lf 237585) (lf 129206509478091) (lf 68727732019293) (lf 12214362166)) (node (lf 7315365933) (lf 119311441748167) (lf 3277113) (lf 1876080))) (node (node (lf 1171471) (lf 101717107957911) (lf 127008761233574) (lf 3187075)) (node (lf 972878684850667668) (lf 614467) (lf 111830139851395719213367346) (lf 126454307012636)) (node (lf 30239724216359) (lf 15906611405) (lf 909375) (lf 12483076154)) (node (lf 91277957943850287122137102) (lf 1794139) (lf 3227973) (lf 983152))) (node (node (lf 97316511015053) (lf 101717107974297) (lf 109412288176133265261609034) (lf 83572547584016)) (node (lf 120409073901723) (lf 12027736542807803314182) (lf 134706416615636) (lf 126454441230366)) (node (lf 3288670247) (lf 62127843434573) (lf 3522847) (lf 983107)) (node (lf 97318524526737) (lf 8389369933) (lf 3359067) (lf 97318524526737))) (node (node (lf 1466523) (lf 103366643826858) (lf 68727060930605) (lf 133050571571216)) (node (lf 2080595983) (lf 15638012103) (lf 13872496543863466164312) (lf 1015843)) (node (lf 32438747488267) (lf 14430150867) (lf 3440943) (lf 15705227370)) (node (lf 133602945179827) (lf 761937) (lf 3424615) (lf 133602945179827)))) (node (node (node (lf 109962438312073) (lf 16443187381) (lf 2007269) (lf 3359091)) (node (lf 14429905047) (lf 4228341815) (lf 62129722695761) (lf 10201563160)) (node (lf 417827) (lf 128656686547147) (lf 14020088513050675347548) (lf 12214640694)) (node (lf 15906218155) (lf 972895731106496662) (lf 3391803) (lf 1015909))) (node (node (lf 25840603750407) (lf 101167352135830) (lf 66527500755017) (lf 3416479)) (node (lf 1269787) (lf 11953940565911115726914) (lf 134156727894226) (lf 10469965852)) (node (lf 56628540203047) (lf 44535523139599) (lf 3187075) (lf 12483166266)) (node (lf 97318524477583) (lf 104576584825607806998102042) (lf 3211591) (lf 1015928))) (node (node (lf 114910844559497) (lf 12416524441) (lf 130307900334283) (lf 95667175669776)) (node (lf 103914386186389) (lf 127008023109831) (lf 8121147495) (lf 10604183582)) (node (lf 7046897705) (lf 7583965261) (lf 3260709) (lf 13825253454)) (node (lf 11879686289) (lf 121510666338508) (lf 3318163) (lf 11879686289))) (node (node (lf 10537345173) (lf 1548349) (lf 130307430383788) (lf 86871619387416)) (node (lf 87421510402190) (lf 14027399305) (lf 13872496542763149099064) (lf 113261375242286)) (node (lf 102816082665643) (lf 16309215443) (lf 3211569) (lf 1753212)) (node (lf 12550856883) (lf 63229100089443) (lf 3211625) (lf 12550856883)))) (node (node (node (lf 2885902347) (lf 1499191) (lf 108203214782563847118798918) (lf 3539315)) (node (lf 101715094462613) (lf 4228309023) (lf 13577312605488510992464) (lf 100066027552796)) (node (lf 1417385) (lf 6241787981) (lf 1007735) (lf 12214730806)) (node (lf 15906218125) (lf 1777753) (lf 3522875) (lf 133056342933606))) (node (node (lf 113811198713999) (lf 1515577) (lf 108807456308923179341512744) (lf 3539325)) (node (lf 10671595675) (lf 1745101) (lf 133605831098546) (lf 100066161770526)) (node (lf 100617059377319) (lf 100949364644899552838074382) (lf 3350935) (lf 13825065027)) (node (lf 96768768655502) (lf 120960977551514) (lf 3244363) (lf 96768768655502))) (node (node (lf 936845489248256136) (lf 33539064422427) (lf 129758144512202) (lf 113259361976336)) (node (lf 846763051944411276) (lf 1646665) (lf 7986798647) (lf 12482723875)) (node (lf 15637749927) (lf 114912858284177) (lf 3211559) (lf 13825343566)) (node (lf 32439284441139) (lf 778331) (lf 3473761) (lf 32439284441139))) (node (node (lf 117108525703317) (lf 68723570810909) (lf 7584210991) (lf 102264782405656)) (node (lf 87421510402190) (lf 1663051) (lf 8389615675) (lf 15369355310)) (node (lf 102266259734699) (lf 14564368595) (lf 3326259) (lf 14630649946)) (node (lf 1482805) (lf 133606435250403) (lf 3457387) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce23dcc3730729 0x1eee1a9847d07c2 0x1ef623d847d0eb5 0x1efe15682b3083d) (w 0x1f0608981190841 0xd1a3e1c2f30589 0x107a3e2c34b05d6 0x11fc38047c789ae)) (q (w 0x122438247c98f3a 0x17aa3e4c7c908f6 0x22c1cc47cb8c86 0x1f3e1d2868c8f9b) (w 0xe9434847d18866 0x1a413847d38f5e 0xfc1ae83468fab 0x1f3e3e787a08faf))) (q (q (w 0x10a23ecc6290c4d 0xddc1ce47db87fe 0x1f7e1d482c48fbb 0x13ba2b5c6430ad5) (w 0x14ca3f0c43309ae 0x188a3f1c5490c82 0x189c27947e58c86 0x1f643f047e78a82)) (q (w 0x1fae32185d88fd3 0x188a3f6c6430c81 0x1f8420f87ef8f96 0x1fc626b847b0866) (w 0x3f22cac6430b29 0xd6c33447f3811e 0xd6c32947f58f3a 0x150c2f847f78da6)))) (q (q (q (w 0x1fb63f686228ff3 0x1f8423d87fb8a66 0x1f942c047fd89ae 0x1ffe11284f10fcb) (w 0x110a400c3130771 0xdcc1dc480382be 0x201e03783bc900b 0xd24404c3210f85)) (q (w 0x2036321860a9017 0xd7c162480f8c82 0x7ec11b481186ba 0x8f240ac0891027) (w 0x205e0fd84bf084e 0x6aa2a7c5470a9d 0x7e411b4819826e 0x20762b5860a9037))) (q (q (w 0x3ea325c64b0a65 0x9c240fc0fd00d2 0x5f436048218196 0x135c3b648238d7a) (w 0x11e4240879c904b 0x20a61ef8766904f 0x1c4a415c8250ee9 0xd2a416c77509b2)) (q (w 0x136438d480b9016 0x137c3d0482f89ae 0x1b22417c82f0e46 0x6b2418c3df07c6) (w 0x1af4360883382e2 0x15ee317857a906b 0x146241bc21709a5 0x128241cc4cb04f2))))) (q (q (q (q (w 0xe6a41dc1c5087a 0x17aa175c2eb05e6 0xc4c358480d901a 0x10aa41ec6a90d4a) (w 0xa2c39e483f828a 0x210e04780f89083 0x2116046808f0e25 0x1c42423c04101f5)) (q (w 0x18ca424c6f10082 0x178c2f0484b8a92 0x171e30985c6909b 0x16122e4c5e30b91) (w 0xa5c36045858a82 0x214632185ce909f 0x214e39684fd0e79 0x165a42ac5450b39))) (q (q (w 0x21542ea45978c6e 0x314063872c90ab 0xadc29f85b490af 0xb5c1a248598ab6) (w 0x2176323853290b7 0x15c23efc3a70fbd 0x10437c485f8a86 0x190c2c048618ea6)) (q (w 0x1f963f282288b03 0x1c42431c1dd04c9 0x1922432c76309b2 0x14cc2b888678c26) (w 0x15d2434c1af0ae3 0x18dc31a45758a8e 0x15162a2854c90d7 0x1c2c2a6c1cd0255)))) (q (q (q (w 0x13e428d486d8f32 0x7a429c857c90df 0x74438545398aae 0x1dac095457d90da) (w 0x21c62d582b690db 0x1b5a439c7990255 0x1b1243ac6bf09b2 0x156a43bc6d308fa)) (q (w 0x9ba29fc11d0a7e 0x5dc2adc27300de 0x21ee04380f890f3 0x105c25c487d8196) (w 0x10407f487f8822 0x3e403782369103 0x221604a80f89107 0x3e2443c3ff08c1))) (q (q (w 0x190c2e04889819a 0xcf4446c5d91117 0x174631b85d0911f 0x224635e829b0de5) (w 0x224415082990d81 0x224e31485c49123 0x225636984790da1 0x1b4244bc1450859)) (q (w 0x108a44cc6c50906 0xf8c363489b8866 0x227e1f186ce913b 0x228636a83f70da1) (w 0xf8c36648a387c6 0x104420b84b6914b 0xe9c1b78398914f 0x120423d87a486df)))))) (q (q (q (q (q (w 0xa1c0f5826e9153 0x2240fb82369157 0x18462a18610915b 0x22be3d284850e09) (w 0x22bc23f84790e05 0x10541958476915f 0x22ce32185fa9163 0x5c413348b58c46)) (q (w 0x49412c48b784fa 0x18a430d48b9823e 0x22ee32186168c37 0x18ca45ec0cf01f1) (w 0x22ec30548bf9166 0x185e42586169183 0x3e2425c10d0ced 0x188c27a48c3817e))) (q (q (w 0x146c2a08638918b 0x84c13845418c4e 0x21ac3124213841a 0x231e04a88888c4f) (w 0x1544464c62f0a69 0x13ca465c11d0002 0x1ac07c48cd874a 0x234626186d6919f)) (q (w 0x3e230cc6370c31 0x235606688d38126 0x5246bc2770a31 0x234436c48d985f6) (w 0x14dc29a800091a3 0x14de3f386388a6b 0x17ee2a485fb08a1 0x1d523f3c3e10e21)))) (q (q (q (w 0x1a6246dc3df07c2 0xb1c1cb48dd821a 0x2386122867691bf 0x23322a3c5470b3d) (w 0x1b407c459f848a 0x238e09b8424919b 0x18ca201c4110805 0x150c2c348e58b2a)) (q (w 0x239e189834a8a87 0x1b12474c43309e9 0xc4c475c3e107c6 0xd6c25248ed9062) (w 0x23c61f1867691df 0x12ca479c02f0359 0x3341e048f583ca 0x23e61f0875291ef))) (q (q (w 0x23ee06883750781 0x23f63ef808b072d 0x1a6447fc10f0ca5 0x172c31785509203) (w 0xf8c35e4903823a 0x241e0888652920b 0x1b42484c0d10779 0x184c2ff490b87c6)) (q (w 0x6f2486c59b0bff 0x17c20ccc1930332 0x79413245438a86 0x17f631b85fc921f) (w 0x2436133890d08a1 0x6b2488c54704c5 0x4443304913903a 0x245e09b8224922b))))) (q (q (q (q (w 0x3e23bdc3df0ef5 0x18bc2e54919816e 0x16f248dc5ab0b97 0xadc18485ab0c5e) (w 0x16f626187648613 0x128a48ec0cd0f05 0x14a4474491f8382 0x248e234851c9243)) (q (w 0x128a492c3730781 0x18a42f7492788d2 0x5240ad82369253 0x24b616b834a9257) (w 0xe64497c3850589 0xd12498c32905d6 0x25407e493385a2 0x24de0348398926b))) (q (q (w 0x33407b4939877a 0xbb41cc493b812a 0xb1249fc2db127b 0x1c407c49418702) (w 0x1bc07c49438732 0x24324a3c23d128b 0x2436298852d0a46 0x10aa4a4c0690779)) (q (w 0x24ac11e494b828e 0x253607c806f1257 0x18cc28e494f8126 0x23242d545498a92) (w 0x232a464c2b70002 0x864269495183be 0x24360b8890c92a7 0x3f24aac1f90479)))) (q (q (q (w 0x216408e495780d2 0x256626584c910b3 0x1bda200c4110801 0xafc1ed495b87c2) (w 0x178c30a43d987b2 0x25761b9839887b7 0xef44afc38b096d 0xc4c1a2496186e2)) (q (w 0x24f649e839c92c7 0x134a29cc5390239 0x259625d8399070e 0x259e1e083230779) (w 0x12fa2cfc4d90b3d 0x109c201496983f2 0x7b60f6823692d7 0x1fb629987ed09e5))) (q (q (w 0x19124b6c4d50986 0x14cc1d8896f8ba2 0x25ce1ef83c512e3 0x232618083051191) (w 0x173a18bc3170771 0xfca2a4c3b10a92 0x11f41a9833b111a 0x11e4234844e8b9f)) (q (w 0x864137444f89f6 0x5c030488d8422 0x25de16b839c92eb 0x25e627e83c50769) (w 0x17824bdc03d01f9 0x7e425c43db87b6 0x10d41ac849e92fb 0x25fe06080fa886b))))))) (q (q (q (q (q (q (w 0x12ea4c0c08f12f5 0x1a724c1c217041a 0x42432b4985878e 0x26261a9849e930f) (w 0x19ea4c5c1030d39 0x1914299498d820e 0x18d431b8644931f 0x145c4c9c5331323)) (q (w 0x1c2c27e83c5132b 0x16d415b49978982 0x266631985188b6b 0x1af24cdc29f0de1) (w 0x25c1cc499d820e 0x19ea4d0c387133f 0x26407e49a3933a 0x14cc43385f0934b))) (q (q (w 0x1c143e484330f8e 0x26840fd84ba90cf 0x269e03583989343 0x1f244cb49a98976) (w 0x19ec04786bd053e 0x18d431b86250b3e 0x119c1ef83c50a2e 0x130438086f109be)) (q (w 0xe1c1cc870b09fa 0x1f1c3f784f4932f 0x1c0438287c90866 0x137c1ce82c70fdf) (w 0x19ec03582450e02 0x12ec378839f074e 0x26ae4cb84b707ea 0x26b630583f1093d)))) (q (q (q (w 0x265c25d89ab134d 0x1be437d89a10e12 0x19043f583f2932f 0x127c406841e8c83) (w 0x121c21983530fd7 0x14cc4c8851c9343 0x26be2a3864c9357 0x1af2134c53304d2)) (q (w 0x334063898b9316 0x1be24cbc9970782 0x12dc25f8387134e 0x162a22bc99708ae) (w 0x89c326858b8b52 0x264428c42278a66 0x9f413245a98a66 0x127c1ed83f29323))) (q (q (w 0x12fc1c389a687b7 0x115c1ff8997896e 0x26c62c5822a88af 0x258222bc4570df1) (w 0xb6c1ca49b380de 0x12fc10884d2936b 0x26e637f89b7896e 0xa7c32b803d0d79)) (q (w 0x192424f853306b6 0x17c432186130c16 0x1c2421987c70bd6 0x1c141a28347058e) (w 0x1c0437884df0f92 0xb1c1cf83949377 0x1c2421989a107b6 0x1c144dd86f706a6))))) (q (q (q (q (w 0x1c0437884df0f92 0xb7616e83449343 0x13f40fd89a10df1 0x26861fa83c507be) (w 0xa5c379888d09a5 0x1bfc37884df0a66 0x26f604b82369377 0xe641cf87e10e11)) (q (w 0x130438082dd012e 0x10cc38449bf8976 0x26fc37b8353093e 0x1894322860d1376) (w 0x130428b86350c6e 0x26e422c89a10976 0x1c14195832508ce 0xf7c27e87c90e02))) (q (q (w 0x115c162870b078a 0x7f40bf432b8dfe 0x18d63fd87e088b3 0x52231bc1490469) (w 0x1bea322c2350242 0xcbc192832b0772 0xcae37f8457058a 0xffc25f845908c9)) (q (w 0xb1419284730656 0x14ca195c6ff08ae 0x18bc2d54457901e 0x1be222cc2b70bca) (w 0x1f1a195c32b06ee 0x94411a44738866 0x16be2d782b68b57 0x10a2407c5d907e5)))) (q (q (q (w 0x10ba4d0c43105b2 0x268a401c4291006 0xe644d1c0950116 0x5ac17f84629373) (w 0x26fe086867a9377 0x145a4e0c30f05b9 0x2f41da49c38982 0xd141ae8042938b)) (q (w 0x1f1c16383951016 0x14cc32386290bde 0x135c37f86bd053e 0x259410d8074938f) (w 0x7f406580950976 0x259637f82970de6 0xe541ce808f0759 0x18a42f787c7058e))) (q (q (w 0x271c4b285330c8e 0x117c1fa870909ae 0xcac37f82c5061e 0x25c41b82368c8f) (w 0x259644881f90976 0xe541ce80910759 0x26041ad8656938f 0xe641cf83ad07e6)) (q (w 0x192429989650132 0x17c432186130bb2 0x271c16387c70bd6 0x13f41e286470de2) (w 0x1c2421984d707be 0xb14187845f07ea 0x134a2f5c32b0dfe 0x1bc0bf84bb024a)))))) (q (q (q (q (q (w 0x17ac37d896701a2 0xb14195830f08c6 0x16cc15b45eb8dfe 0x1f1c2eb82c90b67) (w 0x12dc08e83f50ab2 0x130426484cb02a6 0x18543f084f5094a 0x17842f1862d0be6)) (q (w 0x135c1ed83f308de 0xee22f0c3530866 0xf0c1e286fb0622 0x256c4da839f0bc2) (w 0x1b6c37a85eb0dee 0xb1418d87010dfa 0x1c243e487050dfe 0x13041fa84b68bc3))) (q (q (w 0x1c2c2f086f88bd7 0x17c628883f28bc3 0xe642f9c08b0cf5 0x14ca309c39f074a) (w 0x246c15b46158c82 0x17562f185d48c83 0x9a22f1c9af0a65 0x2dc13686f309fe)) (q (w 0x77423183c102d6 0x1c143e486348c8f 0x1c0426b88668c6b 0x1c0426b86348f8f) (w 0x219e14b86f28c6b 0x99248dc31508bd 0x1f2423945e38bc6 0x1bc24b2c7010e0a)))) (q (q (q (w 0x135c3f7824503f6 0x2541ce47ef8e02 0x1c244ce87ef058e 0x26a41cf87df0cf6) (w 0x1bfc25b84bb07ea 0x1fbe37c85e1057e 0x2444c0c99b0d79 0x1fc41d2867b011e)) (q (w 0xfd438087050f8e 0xe641ca84bf058e 0x1fbc2608387134e 0x1be438485e109fa) (w 0x224c2f747ef8e16 0x1c144b285ef8f76 0x259640089b49127 0x1be44da8385100d))) (q (q (w 0x12ec2f087ef0df6 0x33444886469337 0x118c1e0870b04da 0xcac3e4899b0626) (w 0x1bec380870909ae 0x2592136c4bb0fde 0x1be413683870716 0x9b62f087ef0df6)) (q (w 0xf7c37d831311ed 0x9b6136895b120a 0x1786299896f0765 0xd2a323c28b04e1) (w 0x64c0bf47ef88ba 0x26cc25f48f784d6 0xe524b2c2bf062a 0x259437c896f85ae))))) (q (q (q (q (w 0xffc22f84b7070e 0x26124b2c26d0656 0x1bc03283f301ce 0x190c2ec86f90c26) (w 0x200c16387bb0b82 0x1c141a986ff0e12 0x39e25f88f70dee 0x39a2e0c8e50a35)) (q (w 0xc3c19386fb12b6 0x259416283110646 0xffc22f82ff0dfe 0x39e195826d110e) (w 0x5a136c12d0841 0x105c267461382ba 0x134620b84d0899f 0x134a321c417106d))) (q (q (w 0x104c22144d3882e 0x11de20a84768887 0x254a23ac41508e9 0x4540b948378716) (w 0x10fe205843e82e7 0xb3a41cc4ff1071 0xabc18542cf855a 0x45608a81748617)) (q (w 0x7a20bac40b0881 0x45c0f341e9822e 0x4ee089813a83cf 0xd9a220c40d08e1) (w 0xac41b443678562 0x4f6089813c86d3 0xfea166c2ad0599 0x4641fc43fb8232)))) (q (q (q (w 0x46608c83fc87f3 0xdba1fec8611139 0xf7c4bc436f8116 0x218627f88b688e3) (w 0x20d245bc4fd12e5 0xabc46448359122 0x152627e85489193 0x23f5c47b0fd5)) (q (w 0x14f4000453b8a76 0x14f62a8811c8003 0x4722a8c5530239 0x155c08e45538aaa) (w 0x4762ac811c8aab 0xada0acc56502b1 0x16c415b45578b5a 0x15663268532856f))) (q (q (w 0x562299c6490a65 0x18bc2f241598c52 0x1576317855c8acb 0x15422b3c62f0acd) (w 0x18c42ab45518c62 0x154e31085528aaf 0x15522d6c6210b5d 0x182415b45558c12)) (q (w 0x16be2eb85b8856f 0x16ca29dc5d70a75 0x169c2b145b18bae 0x15a62d385688ac7) (w 0x15fa2bcc5a70af1 0x169c2c9457f8b4e 0x62d380008b27 0xfe21fdc2b307f5)))))))) (q (q (q (q (q (q (q (w 0xacc08c43f98566 0xfee20483fa8233 0x4621fcc40907f1 0x104420241198812) (w 0x102620b8836880b 0x20ea1fec3e107f9 0xa6443045a788fe 0x16e61f085ce8b67)) (q (w 0x170a2e7c37701cd 0x2e44c845d78ba2 0xb9617288588bcb 0x182621b843910b1) (w 0x602310c06d1255 0x1c413a82710326 0x18be22b84a28c53 0x257a318c25f08a5))) (q (q (w 0xe0c25f46498702 0x2dc07d464d8972 0xc641a24837805e 0x113c2ff85329077) (w 0x21863818705115e 0x24ae2ff83f5089d 0xbfc181885b0ded 0x256e05f888492a7)) (q (w 0x26aa4afc3630975 0x1c0c38288af08d2 0x18be234862e92cb 0x1f7616b80950fb9) (w 0x17b24b9c86b0a35 0x18cc28d45ed90d6 0x11a4181854892f3 0x179425583b28a93)))) (q (q (q (w 0x119c22f44ab8a36 0x26460cb8476930b 0x267622f899b88ca 0x10ec21e818b10b1) (w 0x127c25185191072 0x13ca4d5c60b0c66 0x16c430345418a82 0xc4c1df46078882)) (q (w 0x1f8445a844e935f 0x216245ac4c307ee 0x127a4d9c46f08da 0x11a424f49c788ae) (w 0x2676189899c9393 0x12ae1e580b90955 0x392310c0730c41 0xda24e5c0e900c6))) (q (q (w 0x16ec2e682cf056a 0xed400380190002 0x4aa15ac7bb0762 0x19041b445cd8dfe) (w 0x120c181897086d3 0x25c600382ce8c83 0xd4c23e833b0f76 0x273e096842a939b)) (q (w 0xd4c30a49d18862 0x55c21f461588fa 0xe6221fc7ed09de 0x3bc35e49d3811e) (w 0xd8c1da833b13a6 0x192c32085d10b92 0xec2320c303131e 0xffc1b1845f05fe))))) (q (q (q (q (w 0x42dd49d581ce 0xed44ebc01f000e 0x114c2dc89cd0f76 0xf6c381843b0606) (w 0x1b6c37a84670656 0x26524e6c35308fa 0xcac38384d50986 0x54c278432b88ce)) (q (w 0xfe24ecc43d094a 0x81c25784f10866 0x179c4ec811d0406 0x21bc237846d0b62) (w 0x18441d183a10a2e 0x185430d87d910d6 0x130c42e898f0a66 0x276e1a9847d09aa))) (q (q (w 0x4643e382cb1191 0x27542d887010bce 0x17441d183a10602 0xcac4c78615116e) (w 0x1c1c073836308fa 0xf1427e870513b6 0x1c0c37e86f50db6 0x232623485168657)) (q (w 0x21ac1e284c313b6 0x1c2c26a847d131e 0x1bf437a86db0e12 0x1106302844093bb) (w 0xeca302c3f5095d 0x1c124efc0b706c6 0xb5421449dd93ba 0x10c4219870107fe)))) (q (q (q (w 0x19043088703093e 0x27861a9847d0a66 0x474265824109e1 0x1084252814f0276) (w 0x1c043e384330596 0x1f6449486db0dfa 0x11f4299861110ba 0xae448d42cb8e0a)) (q (w 0xffc2af82ca93c7 0x246c2ab85b107ea 0x2784233846f08da 0x1904381832b0572) (w 0xebc19a86f50dfa 0xb2e382835308fa 0xcae1cc8073046d 0x1364378809104a6))) (q (q (w 0xe8c1cf870b0596 0x277438386f90742 0xb2e38483a50cf6 0x275c19d89710671) (w 0x114c2dc83b50f76 0x10c43ed87030606 0x27341ed82df05aa 0x11f436d86f508ce)) (q (w 0x275216fc70106a6 0x157e1d783ff13c6 0x1c0c18182b50b71 0x214445982df0abe) (w 0x1be42ec87011116 0xd4c30a83f309ae 0x1c2419a86db0dea 0x1c1416589dd0e0e)))))) (q (q (q (q (q (w 0xb2e1ff89b6856b 0x117a16fc4c90a2d 0xf14385455f87fe 0x2441cd42b5856a) (w 0x21743ec843e8b73 0xef221fc5570bee 0x62c28c45f7919a 0x47423786418946)) (q (w 0x179c1fc84af0402 0x2764277843b0b62 0x1f6430d84c312da 0x18444c7886b10ba) (w 0x144427748cd8a66 0x81c0c5828292e3 0x130c4b685191356 0x27361b384ac9357))) (q (q (w 0xc2a4eac47d0e09 0xfdc19e8339003a 0x172c1f789cd0836 0x10dc2d688710b7e) (w 0x1bd437e84c309de 0x172442e87d90c36 0x761e683cf0c96 0xdcc185c0c70779)) (q (w 0x106e1e8869d0786 0xd441a9801d087d 0xf341e786f50dfa 0x26ac251401d8986) (w 0x23342d684690b42 0x7438287e10876 0x106c38384c309de 0x1bf41e883cf079a)))) (q (q (q (w 0x1bec38486db0dea 0x1f643f186f9056a 0x18444c7886b10ba 0x7638589d50a66) (w 0xb1c20dc9a30739 0xc9c054805a887f 0x202418b83ad0472 0xffc17684270cae)) (q (w 0x12fc1ce8109070e 0x25c35e80490976 0xef449b80cd00de 0x1bc438383730772) (w 0x135c26c84d50e02 0x1c2419a86ff003a 0xad437d86f90786 0x126163839a803b))) (q (q (w 0x24e200ec3ed0039 0x14fc2fc423986e6 0x7430a87048b43 0xb2c15d80e68b5b) (w 0x138428b45bf8dfe 0x16fc3818469093e 0x177c2ed861110d6 0x74382835307e6)) (q (w 0xdcc26b87010a4e 0x1c242d684d50e0e 0x16b615a86fb0df2 0xb543ed82f90729) (w 0x16b438545cb81ce 0x11144ed870a8b5b 0x1c2436d86f50dfa 0x17e63838705003a))))) (q (q (q (q (w 0x1c2c464c4c31191 0x1c2438385f90e06 0x7423e898f10d6 0xdcc4dc401d8e0a) (w 0x1bec37c839f003a 0x257200ec5ad056a 0x135437887070122 0xe9433d801d09b2)) (q (w 0x1bec2d6839f0df2 0x12e200ec709056a 0xbbc21542b58982 0xaec26945ad885e) (w 0x233610c84d28bf3 0x24de06480cf1315 0xffc2af83231235 0x1c1c27c870a9273))) (q (q (w 0xbb420d498b803a 0x106e284870301ce 0xef420d89370de5 0x744c583730472) (w 0x13fc385441b8df2 0x26ae0fe8274926f 0x249417f843f1125 0x26dc1ee83f50192)) (q (w 0x39c2e582b90576 0x1bfc38584fb0e06 0x1bcc4c583730e12 0x1be400e841b126e) (w 0x1bec27e870a8837 0x12e200ec01d0836 0x1c41df441b83e6 0x10c41638428887f)))) (q (q (q (w 0x12ec05b88628b97 0x18c41da4893877a 0x262e11f87ec926f 0x127a314c0730c51) (w 0xd3e1a789b988da 0x1f8a4e6c3770731 0x7e411a49d58a0a 0xad61fa82b493af)) (q (w 0x276e1ea83d30589 0x117c232832f1321 0x1af44d180f89323 0x30c2fb49dd8df2) (w 0x1a7406189dc8bef 0x278e1bf880893c3 0x1f0a4f2c9a30735 0xee23e1c3850652))) (q (q (w 0x186c25649e7887e 0xbfc4c244ad90ba 0x27a61bc84be930b 0xb124f5c45907f5) (w 0xd4c4e449ed8652 0x27be22c81189393 0x27c625b80730971 0x14f24f9c1f90c6d)) (q (w 0x27de08c89f58aca 0x3ea255c27d0955 0x26444f349f9807a 0x4344f086bc93f7) (w 0xb5c21449e1820e 0xf44d180fc93fb 0x41c08886bd0cae 0xc22500c67b13ff))))))) (q (q (q (q (q (q (w 0x27f437c43098042 0x28161bf88009407 0x37a503c19702fd 0xb1c4f24a098046) (w 0x27ea505c6f9083e 0x276c1df49fb8626 0xc3c3ef8a00941b 0x7437b86ff10b6)) (q (w 0xb5c036839a941f 0x123428b496f92de 0x284626a84c309de 0x2842502c3851409) (w 0x17743f1886b0fb2 0x28461f985d90bb6 0x7437b8a0f12dd 0x284626a8a10941f))) (q (q (w 0x1c244b7839f0e16 0xd3400e86f70e0a 0x1bec3838503141e 0xe942f9839a9427) (w 0x54421145f3873e 0x17cc10382c71366 0x13c428b83a30742 0x1bf4261863510de)) (q (w 0x1c0421986db0dea 0x1f8c31986230e0a 0x13543e4885d1252 0x1c1c37d85030e16) (w 0x2842509c7091426 0xb5c38487070be6 0x284c189885b069a 0x13e4382801d0dee)))) (q (q (q (w 0x5fa2f9c7070e16 0x117c232819711f6 0x284c2f984030626 0x20022f9c01d0dee) (w 0x1be221fc313087e 0x25c4bb45f38be6 0x2856261886e9427 0x200a50bc3410771)) (q (w 0x1bfc4b78a1985f2 0x200a50dc2d713fa 0x286c37c42f585ea 0x17cc202801d0dee) (w 0x2c2db82cc9437 0xd5c26284210aae 0x1f1c31a843306b2 0x7437a86fd0e0a))) (q (q (w 0x135442e89290e02 0x268c1b1839c898b 0xec61a282ff0762 0x1f1e38284331415) (w 0xd1418687df13c9 0x268e4f0867b0dfe 0x1f8c2ec84c507e5 0x155c2db44c589aa)) (q (w 0x24a43e387008b6f 0x13141cf84d510ba 0x286c380848107ee 0x1c242f987030a02) (w 0x4cc21044c58e0e 0x189c27741338872 0x284424784930a2e 0x173a21cc4d50986))))) (q (q (q (q (w 0x39a247c3b105a2 0xc8c49745cf85a2 0xf6c1a689528be7 0x145c28e84e1126e) (w 0x214445987e310d6 0x189e23485d90bb6 0xea42e9892b1005 0x19ec4b789530762)) (q (w 0x189c1f989ff069a 0x7437b86ff05ae 0xbd450745d38e0a 0xb5c37f83ff0fb6) (w 0x26f2313c01d0dee 0x7e44ff867b04a6 0xec23e3c4d90de2 0x17642ea83f3069a))) (q (q (w 0x1bcc3e387e30c96 0x189c38188af0ba6 0x1314384870b09fa 0xec600e86f705ae) (w 0x7437b80911401 0x268c1a683f28ba7 0x1bc426c87e30bb2 0x1c0c45784fb0ba6)) (q (w 0x1bec1b985bf12ee 0x1c2426282d70762 0x1be400e86f70e16 0x62c0a981ca8763) (w 0x1c0c4b284690942 0xd642da848f0af2 0x13d41a6835b06ae 0x182c31185d507e6)))) (q (q (q (w 0x1f8c32584c90bb2 0x1bd437e84fd0c6a 0x135c3e4801d0dee 0x15e638287010866) (w 0xae415d80c707b9 0xc4c07388010782 0x130431a40e786e6 0x1c0c20084fb096e)) (q (w 0x15e437d837301ce 0x1c24385801d0dee 0xec637c83b1098a 0xed21eec8070975) (w 0x267a2bcc64b0baa 0x173c1ca45bf86ee 0x1bfc408848e8b9f 0x4244ee448f89fa))) (q (q (w 0xecc05b848f0cae 0x17542e7836306da 0x39c37d84fd0c96 0x131400e86f70df2) (w 0x39e38583b1073e 0x123e1bc80d10781 0x1c0437882d70b71 0x1bda262c4d709b2)) (q (w 0x1be41cf801d12de 0x19ec26280e68b73 0x1bdc1cf86f9074a 0x1c242dc87c9003a) (w 0x1f8c4d640e78762 0x39c38184fb08d2 0xe9433d84c50e16 0x7437b839f0df2)))))) (q (q (q (q (q (w 0x16e438084330f92 0x39e38487050762 0x216a1d8c2b91381 0xc8c4a044c58632) (w 0x114421a83088b73 0x14cc43085fd0c22 0x1bf426d83f7131e 0x22bc27c801d0dea)) (q (w 0xc26381870508d2 0x25da185c3790615 0x10a22e7c07100d2 0x135438445d39432) (w 0x127c2188a028c4f 0x1c0231ac7e30c16 0x189c31a43098612 0x1c0c20288af08d2))) (q (q (w 0xfbc1e18705087e 0x1bdc07383c50df6 0x1c2c38384f9003a 0x7437b843f0612) (w 0x1bec1e783cd0786 0x1c1c073870b078a 0x1bec1e8869d0616 0x39c1e1870b078a)) (q (w 0x39e05f80f6803b 0x1ee207bc85504cd 0x1724300430985a2 0x18d62a382668c4f) (w 0xfe4257822103cd 0x14fc29e85e90af6 0x130c29b886e83cf 0x13244d942218a56)))) (q (q (q (w 0xc9c01545378996 0x9f421e81e68057 0x13bc3f0828104fe 0x130c43788c909e6) (w 0x176445d852b0a4a 0x17743ec85db10d6 0x10f412484f483cf 0xffc401457b8a56)) (q (w 0x11f423f88488f8f 0x2fc34f48078e3e 0x1c4c04a810f01f2 0x215644783f29093) (w 0x1c7c1e882c706a6 0x2fc038869f073a 0xf438887e701f2 0x201c01788490cb2))) (q (q (w 0x4723f3c713012a 0x1f9c3924807840e 0x1f9c1cf89428fcf 0x9d23f3c713012a) (w 0x7540df484982fa 0x223e13e851c90c3 0x24ae21d843d1365 0x1c32493c479124d)) (q (w 0x13ec491493789fe 0x1f9e3f3881e9247 0x27524a0c50b1389 0xc3c3eb494389b6) (w 0x259638c812a92a7 0x19f43f381070d7d 0xae438c87df133f 0x42432c49a38e26))))) (q (q (q (q (w 0xe1c1bf83dc935b 0x25da1eec83b070a 0xeb41d5808b06ee 0xf7615f83dc9077) (w 0xdfc25b483b9076 0x42435f437f870e 0x11fc38f49c18fce 0x270432c803f0de2)) (q (w 0x11f438f49c58692 0x27144eec71113ab 0xdfe1ff837e938b 0x1c64162835d1359) (w 0x275438889c51346 0x1c8a4d6c7e70d7e 0x14bc1cf83c50872 0xdfc390852d0a42))) (q (q (w 0x1c7c392847b0e36 0x1f0c21f49ad935a 0x27543888719138a 0x27144d68714938b) (w 0x27064e08658935b 0x26b438e84790e3d 0x1c6c16b8712935b 0x19f24e2c71d0902)) (q (w 0xdfc1d549d5820e 0x1c941e2843893c3 0xb5c4f087210e46 0xe7c38f847b0e36) (w 0x268c29685210a5e 0x28141d549e1935a 0x27964d189e10e2a 0xe3c20189911001)))) (q (q (q (w 0xc4c4d689e505ae 0x1962400c9e10e2a 0x1a7c37887d7021e 0x249438d80c70912) (w 0x20041d5831305ae 0x278438a8a05058a 0x27144d689a30e32 0x504215471b935a)) (q (w 0x268e3f386be9003 0xc6238dc71b13b9 0x7cc13743198642 0x26b601f81be8643) (w 0x2716149829112c9 0x1840b482fd12e9 0x177428687e893bb 0x148c29083f307b6))) (q (q (w 0xffc4cd47e98866 0x13a428b499b8abe 0x14ac292854093c3 0x27960a081ba8a83) (w 0x25922d9c0b90b65 0x1a624ffc25504ae 0x24c450b4a01821e 0x1a41e04931873a)) (q (w 0xb141b589311407 0x229444e88eb1062 0xe543e189489417 0x23ac4988a0b0682) (w 0x227445282c506d6 0x23ac1ae835f1062 0xdae03483ba86bf 0x22741cc8a031061))))))))) (q (q (q (q (q (q (q (q (w 0x1fc41f487ea9263 0x10cc29483f711a2 0xe141dc43e98dae 0x229441882c51262) (w 0xee61dc88308fd7 0x1fc649188bf08a1 0x12fc451827d1219 0x20c4068806f0d82)) (q (w 0x11a42008445016e 0x1702451c89f088a 0x12ec13e82670982 0x5ac068806f0d82) (w 0x242c4c884630806 0x1a641e080b71146 0xee41e189db065e 0x1b643f587d7120a))) (q (q (w 0x20c445285230a62 0x23ac1af86d310b6 0x23ac44e8933113a 0x2274418837506be) (w 0xb141c283bc84cf 0x12ec09084d28773 0x10a42168405028e 0x17063f289208a47)) (q (w 0x1b523f2c0971139 0x1bc25f83e987d2 0x1fae1ba86d908d2 0xb143f5896107d1) (w 0xb5c168889f0802 0xc3444e88a5058e 0x1b6423488eb1062 0x99c476890b0da6)))) (q (q (q (w 0x22d425f86d487d3 0xe741cf806b0dae 0x10642008375072a 0x242c41882ff113a) (w 0x1b64369826711da 0xbe429147eb87d2 0x174c20283dd1076 0x25bc1ce87e500d6)) (q (w 0x22941a4803f06ea 0xf7641888eb113a 0xfa41ee87eb113d 0x99e1af826711da) (w 0x1f7c1afc11111e1 0x194c452889d072a 0xdac41843dd84ce 0xf7418683450f86))) (q (q (w 0x22744528395073a 0x24021b5c83111d6 0x99c41883bb018e 0xeec4ed8a008777) (w 0x99c3298831114a 0x23ac44e836b05a2 0xb141b7835e8777 0xeec45282d1061a)) (q (w 0x23ac44e836b1062 0x12ba133c2670ca6 0xdd4133430d83ca 0x1082133c831113a) (w 0x1ac25d435f901a 0x99e1f1826686d7 0xeee49381711225 0x1041fe88c711b5))))) (q (q (q (q (w 0x99a1eec2670346 0x27b21f1c3dd01f6 0xfa61e083bf0702 0xd221fec11f0305) (w 0x278c1cd43198632 0x3f413345238692 0x11ac28c43dd87ba 0x1f9649f839c88d7)) (q (w 0x12fa3f5c373097d 0x20361b984b70422 0x20c646d80cd04cd 0x8ea1dcc9670771) (w 0x3341f1483b828a 0xe1c26943e384ce 0x1d9c04a83dc913b 0xf7613383df07c6))) (q (q (w 0x99c04a85cf01f1 0x51a1f1c82911b6 0x227e214842f02be 0xf7413380991299) (w 0x1aa2451c3e31052 0x198c07c80bf021e 0x236c133803d012a 0x5c40d548a59052)) (q (w 0x9141d285c0916b 0x14a4298877f0f06 0x3f4040808f0d0e 0x228c38a8137114a) (w 0x99c37d83e30ef6 0xf761ef882907ba 0xf8e133888511f1 0x14a62328a0708bd)))) (q (q (q (w 0x24521f1c83107c5 0x99c1f1803d012a 0x21c04a868487c7 0xf721f1c26707c6) (w 0xf8e1f182671112 0x99c1f180cd01f5 0xb5c44f426787ba 0xab42db82cc87bb)) (q (w 0xd86194836087c7 0x6aa2dbc6190961 0x79411245c18aea 0x104c4fe87868ef7) (w 0x148c4bb48298822 0x10b2291c2d7125a 0x4dc1fc483185ae 0x228e28982629113))) (q (q (w 0x13c2024c39f0091 0xb541dc48a58986 0x23ca16ac39d0732 0x1ac11a43b982d6) (w 0x12ea475c23b11b7 0x4b40d548ed80da 0x77c13c826291e3 0xfdc25748f3852e)) (q (w 0x1184192846491f3 0xcc01c8652864b 0x1b14018865e8067 0xa7435f40318066) (w 0x3ec36340338542 0x242e48b801c920b 0xcea486c0cb01f1 0x24442ac491386a6)))))) (q (q (q (q (q (w 0x213e42786be9223 0x219a48bc0cd10f5 0xa6c3864867853a 0x43c32d4921853e) (w 0xce01989809263 0x2fc32d810f0d41 0x21c40f80f90076 0x1f9c14b887d10ce)) (q (w 0x24fe490884e9267 0x252636688790255 0x252414f887913fd 0xa944998033127e) (w 0x21e6129825504ae 0x24ce1cf83990d8d 0x4aa4a6c6cd0255 0x1934321496182ee))) (q (q (w 0x185c50a49818972 0x52c0dd49e3895e 0x3fe06580fe93db 0x3f4500c0410291) (w 0x281e1ff842a9407 0x5860b0815b0375 0x282e1aa835b0ebd 0x283e1e283c70d71)) (q (w 0x2802508c7310255 0x26fc34e4a0192ee 0x19fc08686a0937f 0x2fc4df8299142f) (w 0x28043f2814510f2 0x1bc11e89a502b6 0x19d24d2c09900e2 0x3e2500c6b7074a)))) (q (q (q (w 0x1cc24d2c099134a 0x28660958965052e 0x3e405f810b0d3d 0x24d401d80950cb2) (w 0xa6437888790cfa 0xfea085c297134a 0xce2378c53f0bd2 0x44433f43398606)) (q (w 0x1f9250dc10b10f2 0xec49a4a1d86ee 0x1c344338a1b0cb6 0x2212085c9a50216) (w 0x42e08588678196 0x283c35483d10f09 0x16f62de8760926b 0x269633984c30cdd))) (q (q (w 0x283e389829d0df1 0x16402f832d0059 0xcc4338a0e9437 0x287e087864e8067) (w 0x10aa510c1d511fd 0x234436784ef0862 0x26dc49986d51142 0x1b34295807900ce)) (q (w 0x23fa03cc3f50dae 0x21e403c80ab001e 0x1e404586c680f3 0x18e445987d908a2) (w 0x1b4423489230c66 0x96c0dd816b1046 0x9dc0d1852f0a4a 0x17ea03cc6d907a2))))) (q (q (q (q (w 0x248c25f86331142 0x5ac368840108d2 0x1b403582751092 0x14bc29286cf00d2) (w 0x23fe36986d907a2 0x1b4445084690fe1 0x9d442484bb02d6 0x194269806300ce)) (q (w 0x23fc05980ab0712 0x1e40a0815d0d9e 0x1b4c36c894d07a2 0xaac13b8289050e) (w 0x1a64019852f0a4a 0x1a6433b8a2110f2 0x40c34f40798066 0x1a1203cc079053e))) (q (q (w 0x1e603c887d10ce 0xa2c13ac8cf04e1 0xa7c33b83898182 0xaaa3f8c0790cfa) (w 0xa7c4b2487d8516 0x6d42ad48cf929a 0x1e4019828b0556 0x233a0dac7f110f2)) (q (w 0xaac0e681d103e2 0x1fc401988790516 0x31413847f180f2 0x1e414587f111ff) (w 0x1e603c81b512fe 0x257a0dac17d08c9 0x32c07d47f18982 0x219c48a807892bf)))) (q (q (q (w 0x2456019895f0076 0x1494489862708a5 0x9c2313c5310a5e 0x1b2406883c100e6) (w 0x11a431382ff0606 0x156c0b586d90da2 0x156c0be8079020e 0x189e01789150066)) (q (w 0x257e38f829f0da5 0x41c362803f120d 0x257c01980790c4e 0x41c46e4627922a) (w 0x56c4678213018a 0xaac45c8627037e 0x245403c809b0066 0x1a7c08080788c4f))) (q (q (w 0x2374313828b053e 0x245403c86270516 0x189e23486d08203 0x754329811100f1) (w 0x233e48a80330202 0x233c14f81050cb1 0x1e4019810103aa 0x1e608380788067)) (q (w 0x2522080c5fd089d 0xb92082c11f024a 0x62c0a98207063e 0x128428c8517093e) (w 0x196623f84a485cb 0x58608f818302c1 0x2b2467c4330941 0x17f422849078022))))))) (q (q (q (q (q (q (w 0x44433b4915931e 0x25fe46e867692bf 0x271a510c3030769 0xbe422149c788d2) (w 0x5c42284a2382ce 0x289e1e286c8944b 0x21dc23d89770d9d 0xbb43ed4a298da6)) (q (w 0x1b344db42f985f2 0x252a515c3ff06fe 0x28b608f81790886 0x13c2517c2d70d8d) (w 0x28ac31180b111c2 0x1b141f2850b0fc6 0xffc25b84c1145e 0xb5436440b18dae))) (q (q (w 0x5a416c8a290162 0x10ac2d6843102ce 0x1b344a6817f0282 0x2c63608a2f07fe) (w 0x5e44a582ef1459 0x21d442780b1023e 0x1bc032806b0d7e 0xffc03981f503f6)) (q (w 0xde448d40b183fa 0x12fc1bb82d90572 0x28bc1ff845b0162 0x26dc1bc83148163) (w 0xc9451786cd0576 0xb62177c3ff0162 0xdc4037806b05aa 0xbbc162864d145e)))) (q (q (q (w 0xffc36680b1064a 0xffc0588325062a 0xafc4cd40b1945e 0xffc3668377136e) (w 0x14ca058c6c70162 0xddc36342d589fe 0x26da18ac4b705df 0x1b3418a84cd05de)) (q (w 0x7ec44f431587fe 0xde417784be86f3 0x57c18a894d02f2 0x2c43ed83ff085e) (w 0x26dc15d87c685df 0xffc05886cd00e6 0x134c09284768163 0xc9405884b90c9a))) (q (q (w 0x2c61ff82ef08c2 0x1b62177c313068d 0x15e218ac6c109fe 0x2ba1bcc2990172) (w 0x1f9c49f445b90f2 0x1a122bcc29704b6 0x24c4a347c7874a 0x227e3e387748fb7)) (q (w 0x127a470c3030f55 0x1c41cc49478c16 0x185e30b85189453 0x227a2f6c5ed0841) (w 0x2641954a2b8216 0x28be1d286d6945b 0x28b444f4a318cee 0xa6c518839f1456))))) (q (q (q (q (w 0x19422d4a2b8af2 0xe7c3f3808d046e 0x116e14b8a2b10f2 0xcaa3f3c2930555) (w 0x213c363832b8122 0xa6c515887908b6 0x1f9a22dc25b073e 0xa444a647e783ae)) (q (w 0xdd4499484f8526 0x1b42499c6c70116 0x20d40d6833b1376 0x1b14018848b06aa) (w 0x224413386bd0ca6 0x26ee05886d4906b 0x57e0b2815f037d 0x104420081410255))) (q (q (w 0x28ae178801482cb 0x125c29b824309e9 0xfcc28d851d06b2 0xe3c1d54a2d89b2) (w 0xbe41bf85d3136e 0x5f444642f987fe 0x75c0ec89649467 0x20ce242883292cb)) (q (w 0x27fa03cc0791241 0xf9c4a0492184a6 0x250623e898887cf 0x10d2479c4ff11e5) (w 0x13f42f2443588f6 0xd3e23e834e8bcb 0x244a099c4d90265 0x1424512491388fa)))) (q (q (q (w 0x26de45389b69313 0x23221b4c2b106d1 0x10344d948c98a02 0x24ae205892a9367) (w 0x182229bc40d0a6d 0x11e44e346098816 0xde62858378938f 0x12aa1ddc4850775)) (q (w 0x14b421c44ab8a06 0x14b61f089128873 0x2722489c4851311 0x13e44b649898906) (w 0x18561f0861492db 0x1ae24e3c4fb138d 0x134c25c49c98206 0x10cc20f464d8c9a))) (q (q (w 0x27fe1e183bc883f 0x4ea42cc18f10b1 0x934095400b8016 0xbf402f413b84a2) (w 0x8dc03987e4944b 0x94412685cc946b 0x28de05f88d28b9b 0x28e621585ad0885)) (q (w 0x4ec0bc81fb0809 0x8f41288a390822 0x28ee0dd85790476 0x225e21882c7112d) (w 0x28ec04980970d8d 0x23aa51dc5790536 0x104420081790276 0x1b425f4a3d8376)))))) (q (q (q (q (q (w 0x28f451fc1fb047a 0x1b6251ec5791476 0x188c459845108d2 0x2284368843309ea) (w 0x149436986d70d9e 0x116c14d852f0a56 0x8bc4a248a1847e 0x24c11e422f8af2)) (q (w 0x5e44508579045e 0x28f40dd816b1476 0x8bc3ed894c845f 0x15e414d8251049a) (w 0x92a117c57911d6 0x68211ec5510b1a 0x213c01186d102f2 0x43436c869908d2))) (q (q (w 0x127c23381110ca6 0x14bc315861106a6 0x1b3c36986d70866 0x253443c8677028a) (w 0x15e4117813f049a 0x5e436841a18536 0xfc36c81bd08d2 0xa6c36981110ca6)) (q (w 0x14bc3158611093e 0x9344a688790cee 0x13d40d086c5027e 0x51436786d30866) (w 0x1b5c22d8579045e 0x172450c29b0a56 0x194c01f81bd032a 0x1b14450834d0222)))) (q (q (q (w 0x93433b894d0342 0x116c27a813f10f2 0x1b4c36b84330a56 0x15e411781450d9e) (w 0xb8422c41a18536 0xfcc49184c90232 0x147423685410442 0x213c36c869907a2)) (q (w 0x108c0d082ab04ee 0x1f2c435884d0842 0x13d431186250c5a 0x14c4297852b0a4a) (w 0x1b0c09f812d08b6 0x1b4c36b84330d96 0x15e411781450d9e 0xc9c01641a18536))) (q (q (w 0xfc0cc834700ba 0xd4c1ad86c50ca6 0x8244fa4221869a 0x129428d811902a6) (w 0x1f2c308886b0842 0x176c0f3846908de 0xfcc1ed85d90bbe 0x1b6434c83d10442)) (q (w 0x8fc1558277109e 0x1b5c36784330342 0x149435d86cb0da6 0xa6c298852f0a56) (w 0x51409f812d08b6 0x1eda0d0c579045e 0x220a0f3c7a30866 0x6842bc82218126))))) (q (q (q (q (w 0x147421d853688b3 0x13d4279857b04fa 0x1e8434686af0f46 0x14943a386e70f3a) (w 0x287a2a0c45b0a56 0x23a435b4625821a 0x1f642a087710c4a 0xfcc2ed85dd10d6)) (q (w 0x33405f803b126a 0x8c408580f901fa 0x14ac22c823f10f2 0x8bc0a2845b0a62) (w 0x207a22cc1a10af2 0xd5433685418076 0x150432f43558ebe 0x280c1aa835306b6))) (q (q (w 0x8841188145027e 0x68422c8579045e 0x8be04980fc8343 0x1bdc32b8231807a) (w 0x14c41f9835306b6 0x96c448857908b6 0xd5614c81a10e0a 0xf1434e85f70df5)) (q (w 0x21341aa83c307a2 0x14ac21984f50c5a 0x1c1412d889108b6 0x116614c81a10e12) (w 0x1bec061c0c311a5 0x17de1e883c50d3a 0x10ac25c822d0555 0x1c1c28e83ff04ee)))) (q (q (q (w 0x10ec26084c30a6e 0x13d42798431087a 0x176c2ee886b0fb2 0x116c295852506aa) (w 0x1c2437a86db0e0a 0x22442fb84590e02 0xa642bc81a104b6 0x11442bd86f086ab)) (q (w 0x17642ee88b30fb2 0x1722bdc52f0a4a 0xd4c01186f7007a 0x4441f98657069a) (w 0x21e42e6867b0af6 0x9dc12e827b0556 0x14c446489231072 0x1bf436d857908b6))) (q (q (w 0xa6438284690e12 0x97612d81a11122 0x195c2bdc03d103d 0x17361a9835b0dee) (w 0x97431e884d07e6 0x17dc382845b0a62 0x15e40d0825b1122 0x21e4110425d8532)) (q (w 0xd54381825d137e 0xa6422c825b1122 0x68438585790342 0x5fc230425d8532) (w 0x72c088824a86ab 0x8242a885770b1a 0x11bc25284ef02a6 0xa5c297852b07b6)))))))) (q (q (q (q (q (q (q (w 0x184438486fd0db6 0xfcc2ee87d90bbe 0x1c2c2fb87050b9a 0x224412e85310af2) (w 0x116c0d0829904b6 0xf6e13b82aa852f 0x21ac14b84eb0a36 0x17dc2e683f30bb6)) (q (w 0x1c2412e823f0e16 0x14940d088910e0a 0x116c14c825b0a62 0x16840ba41a18af2) (w 0x2244154822082eb 0x9760d0857904b6 0x257a14bc03b01f9 0x9740ea86530122))) (q (q (w 0xa662bc829b0342 0x7344a6824d03d9 0xa6c0d0825d03a2 0xa6c36382990af2) (w 0xa6e13e8a148533 0xc96230832508ed 0x11663cf84330f65 0x4aa22dc1d10a99)) (q (w 0x6dc07e454d8f2a 0x6842bc82a90476 0x14720dbc29904ba 0x1a122c6c51b0a6e) (w 0x26404686610222 0x75414c8579036e 0x1dda046c1a104ba 0x4aa0d0c7730986)))) (q (q (q (w 0x22aa0dbc289050e 0x8da12ec1250302 0x7e44c042998122 0x19340a184008af3) (w 0x17360fc89d70b43 0x11a41fb85ed0a31 0x176e297852b0a4a 0x1e622eec4110275)) (q (w 0x177e3ca87930986 0x104409545ed8256 0x7ae0f5812a8bef 0x18b63d884c30f59) (w 0x10cc25788c10941 0x14bc295852507ee 0x1b9e26187228db7 0x13c237bc8d10da9))) (q (q (w 0x5f42ad46fb8866 0x1c061b984b68dfb 0x24fa1dfc0c9077d 0x1b0445687038066) (w 0x1c1633b8879011a 0x1c260eb81d903d5 0x7e4137470b8556 0x1b0414588dc8f33)) (q (w 0x31446e4883811a 0x1c0c0fb870504e2 0x1c14441808d0d82 0x220e144855a8e0b) (w 0xe641ce82ed125d 0x130c21985da9123 0xc940cd84608bb7 0x23060e386529143))))) (q (q (q (q (w 0x7aa46ec36313fd 0x7ae11b823b0286 0x23a627c89931429 0xa2c34c80891095) (w 0xa1c4a68251046e 0x1fc428d484b8512 0x175431987f18766 0x24fe27e864b0fc6)) (q (w 0x1af2474c4d511d1 0x11fc4a2c6cf13ca 0x1b5c36988e908f6 0x1b5413383d1054e) (w 0x1c1442581f904d6 0x1b64145869904ee 0x9ae1448287129a 0x11ec23f88231289))) (q (q (w 0x208e15386d3112a 0x1b3a425c1d113c9 0x96c411494588f6 0x208e1448287129a) (w 0x25e627e87e312f1 0x176431186331459 0xc4c24749938fc6 0x13f436886c9137f)) (q (w 0x1b0c4c989f589f6 0x1b5426f86cb0d76 0x146a4c9c70511d2 0x18cc2c649ff8a6e) (w 0x264c1d189f50fc6 0x25340a686bb0d86 0x137c3698289050e 0x23a436a86bf0d9e)))) (q (q (q (w 0xa2c34c83d10dae 0x163638282770db2 0x18cc1d189ff1281 0x264e3f186150c16) (w 0x1fa436489331461 0x1b141a9899309fa 0x137c36b84330b1a 0x1c1435d86c30d9e)) (q (w 0xa1c4a6814d04ee 0x99c13586bf0512 0xa2c34c86d907a2 0x1b422c6c6d31046) (w 0x13ec499c6d50162 0x21d43f149f589f2 0x2c436889230c66 0x27d64fa83d10e0a))) (q (q (w 0x27d436a88e90dad 0xf4441186d30b1a 0x1a6413b870504ce 0x9ae13586d90516) (w 0x12ba2c6c17d1095 0x7aa30bc4f90c2e 0x50c215816711b6 0x234019867e9047)) (q (w 0x27d6345812a9097 0x4aa4ffc6290975 0x17dc3264a038f16 0x1e6a516c251143f) (w 0x1bca51dc489090a 0x1c3251ec01d011a 0x1a12520c08d053a 0x2343bd4a438106)))))) (q (q (q (q (q (w 0xce624183388ef7 0x1a32521ca430e25 0x4aa041c1370106 0xbfc2294a458f0e) (w 0x17062e08558948f 0xdcc4b388910779 0xb5604682d49493 0x1e622f1c08d0bc5)) (q (w 0x9345168a4b82f6 0x11bc28c4a4d854a 0x12e42f484c10a7e 0x5ca527c3f50232) (w 0x2341318265003e 0x7ec4768236803f 0x23b6199847682e7 0x103c0a882090239))) (q (q (w 0x103e1c384ce8413 0x38c06f802507ad 0xa86150870494a3 0x294e24584850eb9) (w 0x6ea52ac4691225 0x1ca252bc26f045a 0x269a52cc08d0066 0x3dc1da4a5b80e6)) (q (w 0x4b451c40f78a16 0x297e02e866094bb 0x15e412e85cd13e5 0x68c0468a0f0e56) (w 0x298613387e293e7 0x1c4a531c419104a 0x26dc2118621026e 0xb741a282bb058e)))) (q (q (q (w 0x127c4a0834d0ea6 0x106441281a30866 0x2604322864c85bb 0x1fe416e87708c43) (w 0x298c30582670a66 0x13ec222882513e6 0x112c1fa82ff0eee 0xb761fb87730832)) (q (w 0x119c223845f0edd 0x1dba223c2ff07ea 0xfd40b5844d08ca 0xec44ce444b85fe) (w 0x1dc41a683530ea6 0x90c237853c8763 0x2411487770482 0x1b8c3b48335059a))) (q (q (w 0xb341a98752859b 0x108c250865905c2 0x15ac2c289290c16 0x283c24481ab0ade) (w 0x1c4c26f81370346 0x1ffa166c7750866 0x1ddc32684cb03ba 0x70c29f81ff0482)) (q (w 0x1da421982cd038a 0x4dc0d18a0f0dc6 0xb363ba871309be 0x1882226c7fb09e1) (w 0x13fc3b9872b03f2 0x106a310c77709f2 0x13fc3b9872b1466 0x132c4fb441b89f2))))) (q (q (q (q (w 0x14740c686458986 0x7f4326418d8a36 0x106c3b9872b0ff7 0x106e3bb84f909fe) (w 0x1d9a3ffc3cd0b61 0x27de22f88258626 0x2162519c467078a 0x216625284a106ae)) (q (w 0xda2531c8ad0e55 0x2996474851b0992 0x5440ea81ab0df1 0x81c1d089b30556) (w 0x144c27887fd047e 0x22dc0b58a6504ee 0x1d9c3308461078a 0xec41ad8467088e))) (q (q (w 0x1294250835906ae 0xfd437187690e82 0x1ddc3ba84330ede 0x21ac299885f0c22) (w 0x20ac42e87d9131e 0x1dc423d82670832 0x26e61ab89b882a3 0xe841d184c313dd)) (q (w 0x1caa4f7c4f509e2 0xaac100828b04c6 0x1ff40b583a31366 0x127c233851108c2) (w 0xf343b386a70762 0x1b8c0c683c507a2 0x15642a3876f07ea 0x8fc0e0898f10d6)))) (q (q (q (w 0x18444dc89ef02a6 0x99c42e87d90a66 0x1dc4219877708f6 0x1da420c882b0eea) (w 0x16c2532c1510e82 0x19143fe83a10746 0x2994103818b023a 0x5444dc89ef02a6)) (q (w 0x14cc42e86110fb2 0x20ac37187690e82 0x1dc4219847b0832 0x5463bb82670eea) (w 0x182c00d888b0a59 0x61c3a9849f022a 0x1184192831308ce 0xb340b5844b08ca))) (q (q (w 0x15a420d86f90c42 0x17a42b283b10b5e 0x1dcc08c87670bce 0x54427c84fd09fe) (w 0x1dbc20c83f50eee 0x1dd43b8843308f6 0xc940ce855a8233 0x19820a8c17d08c2)) (q (w 0xd4c1ad87530462 0x25f40d04231894a 0x22b444f42cd8982 0x20ac27887e1047e) (w 0x112e3ba84330832 0xf443b380c30d4d 0x253c15040c3878a 0x10640a886f9141e))))))) (q (q (q (q (q (q (w 0x1dbc08c808d0e56 0x1b44b4411987ea 0x7e439545af9036 0x253e11287128c8b) (w 0xaac08e8253029e 0x12e413b818b03ba 0x130426585b11246 0x13c444f83a107d6)) (q (w 0x1b8c3b4874109ea 0x271c1ab83590eea 0x291a27ac1c104ce 0x6f41a38a4782d6) (w 0x18a425f4a65807e 0x114c0b8872b03fa 0x70453286f905ba 0x17fc3a986610942))) (q (q (w 0xd341a9835b0c22 0x11a413389c70a66 0x20ac1fa877709f6 0x1dcc24084450832) (w 0x1dd4219811907ee 0x18a60fe89e885bb 0xca16ec2dd0ee1 0x20ac4f4c4f1059a)) (q (w 0x1f64046872b0832 0x1dd421984a10c1e 0x1dc43bb84690902 0x8fc2d7803294cf) (w 0x1dd2534c08d0e56 0x27a6046872b13d2 0x29ae3a98a650cc1 0x127c4a0834d06b6)))) (q (q (q (w 0x188c31588b30c22 0x29a453381c113d2 0x1dc423486f90866 0xb74292877713e6) (w 0x111424083f70ee6 0xfd441587750232 0x6c08a41198832 0x45623888248037)) (q (w 0x16d216ec6290ecd 0x23aa240c3cf079a 0x5ac192462b828a 0x7c1318825830e) (w 0x20ee46d883a803f 0x1dca46dc17f0649 0x27a627c84fd05ba 0x6e0d5801b035d))) (q (q (w 0x1d9a2d7c5790b5d 0xf3c3ff49f3878a 0x285451985188fff 0x7bc4364a338986) (w 0x13542d7877294cf 0x28fa534c775105a 0x4643b683f5028a 0x29b62f383fa947f)) (q (w 0xc7c1be84c313d5 0x248c28c84a105ce 0x13ec23c8469124e 0x130c26586f085cf) (w 0x28e41fe81ba863f 0x28e408f882286fb 0x5ac2ad43fd828a 0x1409e46f18356))))) (q (q (q (q (w 0x9c2002c1ab035a 0x7c6062813d83e2 0x20ea4f5c7ff14d9 0x20fc0a28a3902ce) (w 0x29be035823a9077 0x6824e8c9d10355 0x20fc21884f1147e 0x1dd408c876d07ea)) (q (w 0x27bc1ab84a6907f 0x198408486c694e3 0x28e2539c03f0082 0x290a0afc42b02be) (w 0x2604363821b015e 0xbe407e84b90c9a 0x8943b9808103ba 0x514389877b0452))) (q (q (w 0x1dac539815f025a 0x160408c876d07ea 0x11fc37c84790ede 0x13fc3f1847d0ea6) (w 0xbe63b882670eee 0xaac3b9821913e1 0x21b400f81b303ca 0x14fc0c3827b064a)) (q (w 0x51438982430482 0x1da4539815f0282 0x1ddc27f87750dc6 0xfd43b686f90ede) (w 0x4641fc85e90ad2 0x11f43a982f9047e 0x16543f1847908fe 0x1ddc27f877104ce)))) (q (q (q (w 0x29c423689ee85f3 0x27864f083f29487 0x124c2468a718ffe 0xfe42f38a430876) (w 0x9ec29f449388f2 0x7740ef8773149e 0x10ac09682250ef6 0x290c2f48431087a)) (q (w 0x1db41fa86e307f2 0x18cc24985590b16 0xbe42ec860b0c46 0x1da408c87710eea) (w 0x99c3bb84ff0e82 0x29960ea8a6494eb 0x29de1ad87530cc2 0x11a4493834d06a6))) (q (q (w 0x17fc41f871314ea 0x188c319849305aa 0x13fc17c85d90c16 0x1d043b481190eea) (w 0x29e63bb82670ee2 0x118418f84671329 0x158c002816b02da 0x17a421d843d0ffe)) (q (w 0xfe45218a750bce 0x217c1fa86e30ede 0x188c319849305aa 0x13fc17c85d90c16) (w 0x1d043b481190eea 0x1be43bb82670ee2 0x27442504a7594f2 0x1be453a846902e2)))))) (q (q (w 0x124c16a885f14f2 0x1db41fa87690e82 0x1dd43b882670232 0x182c2ec877709fe) (w 0x124e17c86330c46 0x1db41fa8a7302bd 0x1d4c23f86f90232 0x129a0afc77108fa)) (w 0x14643ff84eb06b2 0x13fc13d846f0a3a 0x94f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008533760032774),(2,50184320141681686332046676450519367720),(5,10847005300604660940839),(13,50184401271321309864566001267208716326),(14,95663820357678),(15,427444171362467540858312202505137231904814),(21,111611974123661),(24,927828394320977935),(25,12550848575),(36,118207567044679),(60,12214329375),(65,69518842685763405895426071),(70,516155),(88,1094503917570736158),(97,963870936242561117),(115,87421711728782),(123,1906774311216278323433512003518490),(127,102815008735374),(128,15385147569556775780426),(130,6936818041063988248606),(133,118209916428351),(138,856725539473524329973581168666),(140,14362140771),(142,14905419600110310195234),(153,108203325463027739284398121),(157,125356742205612),(158,103366643851418),(168,129207784399023),(172,127243279689435022388150280),(175,117658885152867),(176,1053944579802652841),(178,8634098642579275219111),(185,134156727550135),(186,2434149150677748454006948261855266),(198,4237311749177460235879042199871934613751660578),(204,103915594293390),(208,133055269249141),(218,1058470170803527855),(219,125357010673832),(243,126452159619177),(244,1378164162030895155),(245,69823878640316744065187990),(246,101167352160406),(248,103366643851421),(260,14905496164052754554914),(265,102816753819802),(272,12349530271),(275,2474746158743703448008567464280086),(279,12282224782),(280,911188553197613730434839806000),(284,1094495670428696791),(286,247605237042488134778759692312),(302,1053945129424298158),(307,95),(308,2474746158743703448010216396111898),(309,103916399476766),(310,108205022599515166275854434),(314,103366643671194),(331,96217938968721),(332,968375087236792473),(333,114852565094406981989916701),(336,10603716655),(346,133602609111139),(347,14794739153262386675778),(357,8966176092744169717970),(358,8338892194453593727093),(359,1468229558448218118),(362,15643401989337689866299),(366,1094498968627798106),(367,114852565098913881226182741),(370,2329668603827992449123508991316224334333540157312899424290),(371,4237642504136567903818148333225450070595829808),(373,118211527385238),(375,1058466322915647630),(378,8597223195222067519686),(380,15237974440082177245243),(388,8966104026902922125513),(389,133605428519069),(390,916112505662633731795905372215),(394,102265185591326),(395,8634067138824709456076),(396,8634058125027915120782),(399,2535600817310809674953263623241762),(400,1094478076094881962),(402,129207784276138),(405,972895729361543321),(412,100949253964441708053258310),(423,13577366650333038239821),(426,8707921672960638042284),(431,111527760786504077349240870),(432,121510062260368),(435,185823505580115),(436,4206308054953573843016),(437,134156727763095),(439,14430150809),(444,2393596708452691265407853602922525),(446,70730683861133642712866982),(447,1094503917571219669),(452,12550660253),(472,8671005666817297006673),(476,91280208811452935371620399),(477,2535581007247054731934273276076046),(479,990912328102273181),(492,14832844956),(493,12349472829),(494,8523413693780991590574),(497,30226244894692669781499910),(499,12765561280205473407007),(500,8412701700842472407194),(508,194620672491619),(509,194621209362531),(510,8523422707026218115247),(512,15705358563),(513,16242229475),(514,16242262243),(516,16443482301),(519,16443654361),(525,1058470171608735867),(527,886401642488316187993707397190),(538,1657386792527913033),(540,2535603294400293739227754491740222),(543,129207382008015),(544,14610325769466728251436),(545,15638003880),(547,117655059849291),(549,113646923092512433528250471),(550,2474753588802602672457891438903352),(551,13356005721448725102666),(555,13614246630430757077054),(556,1089997561312190569),(557,125356406612143),(565,114852565098911132379742253),(568,1558314196654440474),(569,108203325476542386793103430),(570,15906717900),(571,15906472108),(576,15053106169082238533698),(583,133605361270971),(585,64681885226874508230983728),(595,4516418193047194419547679243104932228457955373),(597,63145348290970495287153816260730904605),(598,2474746160557867156877481502982206),(610,70730683825120790760251596),(615,16443654356),(616,16443654324),(617,16443408564),(634,284384107304524045772212072871103758807217309487661105),(657,8523422700980246069390),(660,1058470170803519662),(662,1504264403250921486),(665,15643388478538807754814),(666,1751936541212622854),(667,2535600817311215543840439949131810),(668,282280554242613596177798856738),(669,1823994135250550790),(670,14315123789751604543522),(671,15089887040847405711394),(672,11745353873),(673,2941239),(674,3514655),(675,3547451),(676,2535581007247571375893920432644156),(678,98967590600824),(679,3547423),(680,14499591230488700059682),(681,14647165183078376472610),(682,14794739135668052885538),(683,14499591248083033849922),(684,15938536383718160580670),(685,12617998506),(686,3186983),(687,1094504467595583690),(689,3350823),(690,3187043),(691,3186987),(692,3350827),(693,3383599),(696,11179276412701096263742),(698,3547439),(700,1094498966815842487),(701,13892837521),(702,98967925784622),(703,3350835),(704,3383607),(706,3449143),(709,3547447),(710,1058472918575866025),(713,3350841),(714,3383611),(715,3416379),(719,1693419988129865753),(720,73450877442072918235619495),(723,13577348635934796931113),(724,2535603293493636254492482014265404),(725,100617260703910),(726,127008761258150),(727,133605830910135),(728,14942313105852063088706),(729,94905289007702009469853725),(730,15052993570294320398402),(731,126035018231867612016033842),(732,1026942225236975816),(734,1089984367642452046),(735,133605160050871),(736,2474746158743703448004168880832550),(739,3481935),(740,3514703),(741,127008760471623),(742,73450877460089516103991465),(743,127008023109787),(744,3416411),(745,1040456873416532166),(746,3514715),(747,2842959),(749,2535600816706752625042968336105510),(750,124806986391724),(751,16242221173),(752,2474746158743703583135799550918682),(753,302093036956018486206422990874),(754,94905288935628472513347613),(757,133604756594787),(758,1089970077414260853),(759,1616854393935183942),(760,106390084339086880857063504),(761,1026942225639629000),(763,124806650757288),(764,16443318452),(765,124826092376219787239112746),(766,3416427),(767,3481963),(770,111834013685666696307564594),(771,2271899778577775247328590166507564),(772,2454431560583041301546289728946210),(776,3481969),(777,109962371203209),(778,36876591438804926616690750),(779,309520677413186298723403530290),(780,3416435),(781,3449203),(784,8486520205082205995131),(786,10201727005),(787,8633787863964255625246),(788,133605831172283),(789,127005942538415),(790,133049028092016),(791,20771662180298961502433198090561765424),(792,7342534367140935344304050072412187),(794,130870721258093759498108954),(795,8486331036855090659496),(800,63145794036039534116643755205295996973),(801,16443408569),(802,1094492369477591098),(803,102816283861146),(804,133605831188693),(805,15790962431128484167742),(806,133605830852786),(812,13577312602188096602159),(877,20106926480521241346459497879342301232),(883,819723859510845494),(888,747772610141469287224747352102),(891,133051511119902),(893,113643491687329515422146616),(894,129205234262191),(896,1099011914909573335),(897,12215107647),(898,10603716638),(900,8412557571359201697937),(901,68915708536079875420086417),(909,119309226336310),(957,93696104969681552993083430),(972,1094478076094898346),(988,1094495120471548102),(989,1504264403250921542),(990,126457662546031),(991,13208400242012188368963),(992,13208400242012188368931),(993,125359158403281),(994,113813011112078),(995,117657945710681),(996,15436464239),(997,3383655),(998,118761685926041),(999,126454038577241),(1000,8486186887577791701081),(1001,10201464921),(1002,103366643826839),(1003,932357836364963985),(1004,3449209),(1005,12282282143),(1006,1094501717474140319),(1007,1026940026482163865),(1008,13872496542763753201752),(1009,15237560108917197619262),(1010,1035946125889749142),(1011,101166680875153),(1012,309522188754919247798531194960),(1013,1094498968963571890),(1014,2474753588802602672452393478111288),(1015,8670992145571644792974),(1016,517286691759710440200607293248786412306458),(1017,118208171548814),(1018,126453501706321),(1019,86871082934302),(1020,3481959),(1021,133605830910132),(1022,302093943871829718097587798078),(1023,14942425704639981224002),(1024,1044962122311000233),(1025,1040456873416392902),(1026,1094495670428688586),(1027,122105197404643204859756578),(1028,1026940026280878283),(1029,8412692695292820635790),(1030,1094498968963571893),(1031,1855534729697886288),(1032,1026937277300465809),(1033,133603012305046),(1034,133603012305049),(1035,8966158066798841749654),(1036,747749032988717620942231429162),(1037,1094477526137757846),(1038,3023151),(1039,1302670),(1040,103366643826847),(1041,69823878815958778800079017),(1042,129207783235627),(1043,15435948139),(1044,125908511481958),(1045,15436791927),(1046,14362787959),(1047,15436529783),(1048,1044962121573064870),(1049,91277847263391892245962766),(1050,55501394696090505583584128617675096094),(1051,10670530575),(1052,14020088512500382261301),(1053,127008761110703),(1054,7490080713748104462364),(1055,113646923074493637106360376),(1056,103914385932346),(1057,118208171557017),(1058,87421443301430),(1059,113811198828698),(1060,1058448728716075162),(1061,100065759191064),(1062,3514721),(1063,851272699154243614),(1064,3383643),(1065,119859250683962),(1066,272375221794141874578946310158),(1067,86322065391674),(1068,33615797800456007536499331805656475156403974373410),(1069,1040449725382910154),(1070,15495814525949131341886),(1071,3481903),(1072,96218408689806),(1073,94907281323600021660590106),(1074,113261912449102),(1075,14429937823),(1076,2474746158743703448004168880799758),(1077,3416445),(1078,117659825176744),(1079,14020088509752073224252),(1080,14315123807345938333762),(1081,98967590600828),(1082,100066162303006),(1083,113260301770782),(1084,12416393279),(1085,10671571097),(1086,102816686669981),(1087,16309330098),(1088,932341340804694166),(1089,12550774954),(1090,14429708442),(1091,1094504467595583658),(1092,13060772240176380764199),(1093,3383631),(1094,134702725243050),(1095,114852565098906733326589981),(1096,8412710711340798935190),(1097,52177148344206597112451215731802472507),(1098,128653464559646),(1099,1040432130981437511),(1100,1053955573106466846),(1101,886401642488316187993707167782),(1102,16443449524),(1103,14362542169),(1104,129207784317098),(1105,6368986137433000385474047752159274),(1106,113643639274794003626524728),(1107,16309330130),(1108,15704383591),(1109,102816619602090),(1110,102816686727321),(1111,15704899695),(1112,15906513068),(1113,3383659),(1114,747749033136291575730931097638),(1115,37783285790004549457100862),(1116,101717040799896),(1117,3383667),(1118,120409073901718),(1119,3121515),(1120,5829819707764255350814),(1121,10671595670),(1122,15200662117169748443192),(1123,14698602655),(1124,114852565094406983399596124),(1125,247607957051759260403119505414),(1126,16443408573),(1127,111225640025578960065454128),(1128,86869271273502),(1129,12282224794),(1130,14698340511),(1131,14020376745076497219692),(1132,119308287082633),(1133,1058470169729679532),(1134,120406858768467),(1135,972895731106103367),(1136,1053910488633172043),(1137,886400735498758529246915125295),(1138,3121467),(1139,1058466322848465038),(1140,309521584070634995852744572988),(1141,12349530278),(1142,15906209933),(1143,13577312605488242098193),(1144,91280061088855168773382186),(1145,11585118260682304167978),(1146,916112505662629218849355423799),(1147,103915862737067),(1148,916112505662633731796509712434),(1149,120410953302203),(1150,8412683686993852940441),(1151,103366643826845),(1152,86871888756766),(1153,12507342870528068485154),(1154,117658080100382),(1155,7969898747490334834833),(1156,120960977617083),(1157,6287977815932801275042511207194674),(1158,12550660246),(1159,777463221151747451945881100314),(1160,2474746158743703448010766755971114),(1161,13355929156955920621615),(1162,2474746158744220159527706924924970),(1163,14698143897),(1164,10671538203),(1165,8707921672962785788108),(1166,87421577265242),(1167,13577600837514064396368),(1168,101716369547318),(1169,14020088508102268911676),(1170,1094495120404332698),(1171,13577366650333239574576),(1172,3449191),(1173,2535600816102142132265419658395682),(1174,1040449725315760270),(1175,1026942225639637192),(1176,102264245534749),(1177,1040418382992457758),(1178,14631010397),(1179,837769594638655542),(1180,73450951463264434129682638),(1181,120410952949902),(1182,118211594494102),(1183,330784038505651788419230822538409901785114),(1184,1657386792527921231),(1185,124825834121800005653610555),(1186,1035914783298019358),(1187,15200626083974951534672),(1188,56826413414915290053197854),(1189,8560329705972183711912),(1190,810742502202261534),(1191,767587508603431454773229273126),(1192,16616688732438838669006218255830958086),(1193,1058459725644292241),(1194,1094477526070509718),(1195,10671579278),(1196,20771641895409547508742027653908070434),(1197,14429708445),(1198,1094495120471548054),(1199,86871619387409),(1200,8412557569709665771688),(1201,1058466322915647686),(1202,819754100107386934),(1203,120410617782426),(1204,1094498968359362743),(1205,133056142303399),(1206,309521584070634995852476137528),(1207,127008090284239),(1208,930968692939112474409955991640),(1209,15385147574505182036028),(1210,62871522110316104501043340),(1211,1040449725517127830),(1212,2535593389368637628647693387022396),(1213,113810125013137),(1214,1099011914909311159),(1215,86871888822302),(1216,133605830893746),(1217,133604757151925),(1218,129207783759947),(1219,95667175669791),(1220,13577366650333239771215),(1221,3752547870619504658639281086726206),(1222,95667712540703),(1223,15348240573359454928958),(1224,129207784677578),(1225,766339072725140696806631657034849930572745398953684828194),(1226,2535603293493636254492482014511166),(1227,1094498968695120082),(1228,15200680133768086650940),(1229,1094503917571113162),(1230,1058470171944542412),(1231,12215058486),(1232,8523413693231168815209),(1233,12214255646),(1234,1089950282781990928),(1235,118761685926067),(1236,1099011914238451922),(1237,133603213525146),(1238,932341891634348177),(1239,1058466873409659034),(1240,130870573684138420438614038),(1241,2535581007851665260734022372622370),(1242,8486475169637500305608),(1243,133605831114962),(1244,13577366650333441097805),(1245,1058472916629209118),(1246,118209849516210),(1247,1094503916765831355),(1248,12214992950),(1249,14020628946655629901916),(1250,851280396406726710),(1251,309520677302469803284835729470),(1252,10469998623),(1253,120958896808076),(1254,133605160050838),(1255,127558852821031),(1257,972895731106177177),(1258,100065759117343),(1259,1094477526137757862),(1260,7627097171416302116710106792591401),(1261,1026942225773822109),(1262,8597119583838369095820),(1263,104579868620789547803574363),(1264,63145469517485875874361892038515589200),(1265,20771662187728113116816957907787022386),(1266,1040428282691272873),(1267,14765744330),(1268,1017931176080285819),(1269,309519467970790291087813050434),(1270,8486322025807343861928),(1271,511805451490989336290924595574588249227320),(1272,16376553698),(1273,119861129748573),(1274,810742502202212376),(1275,8707921672962517360730),(1276,113810125045905),(1277,129207784661199),(1278,1044962122311327951),(1279,9003105611335123484846),(1280,85772108242972),(1281,1053941280395296874),(1282,1058466323519676623),(1283,1094503917638443174),(1284,6936754980772325261457),(1285,13825089553),(1286,8412701696994047139994),(1287,117659959410751),(1288,837768498281513018),(1289,1040449725517127863),(1290,14020088512500852293692),(1291,102265051611194),(1292,6863008549519725232191),(1293,6494028618853308809352),(1294,1094501167718318230),(1295,1094473677444317352),(1296,856691383371008017142481805338),(1297,15638143161),(1298,8597119597583875055758),(1299,981871588574732318),(1300,118761685475478),(1301,109412682432649),(1302,8965950886371300622508),(1303,86867391528985),(1304,86871619870750),(1305,63143096725653945031336793430125600828),(1306,8486470661088325591190),(1307,12282224797),(1308,127008760987814),(1309,128658296397871),(1310,102266259095598),(1311,1094492369477558371),(1312,102266795712559),(1313,34349391984554038639954254445406990995402923638832),(1314,1035926881885814886),(1315,109415276823400480261374059),(1316,8966144560948835467414),(1317,8966176069101918019757),(1318,8966176068552027988146),(1319,284371957100153918979504478566359971143860868287365154),(1320,65894279435247594815783057),(1321,128656685785135),(1322,109412398870107956040917039),(1323,56826413437437686773571754),(1324,113261912113215),(1325,14497276083),(1326,127008760987687),(1327,7896143309036735004688),(1328,1860053724233056318),(1329,963871487609217082),(1330,7342747322146615590235144696201323),(1331,8966081490760427208872),(1332,124259176767607),(1333,492764428369583146942948619587206972555280),(1334,222109000056931),(1335,101167352144038),(1336,36998497815664545222296745761430536383175571603522),(1337,117661637140623),(1339,492764428369580655044270897539493837545550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274612182410a7d 0x11fc0af81450df1 0x57e3b881190eda 0x119c41c85a70a7d) (w 0x4b40d5816b08c2 0x217c31586f911d6 0x2744389815f05aa 0xfe42f385e9094e)) (q (w 0x1b8c3b487410ede 0x99c08c876d07ea 0x182c3ba87710eee 0x124c11f82f90c66) (w 0x129e3ff899482bf 0x9ec21e84eb023a 0xb9c41c84a106b2 0x57c23c8469124e))) (q (q (w 0xbe430586330926 0x1b8c3b4874109fe 0x1dc43bb82670232 0x4843fd415f8eea) (w 0xfd408c876d1472 0x89408d81e88927 0x1c4c249812d0036 0x1f8c27c87730b5e)) (q (w 0x1ddc133856b0b02 0xfe42f4857f0ad2 0x54437c847f0232 0xfd40af872b0ede) (w 0x11b42d841e98ee2 0x13cc27c83a1132a 0x1dd42d782cd0ee6 0x1d043b487770ffe)))) (q (q (q (w 0x77432687728aff 0x1614299822509f2 0x5ac0d5856f10be 0x252c090811f064a) (w 0x10ac096857f0e26 0x188c52184310876 0x1be423f81e90c16 0x1dbc1fc81510bce)) (q (w 0x1db41fa87690e82 0x1dc43bb82670232 0x7a60af872b0eea 0x4b453286f10df1) (w 0x10c43a986610856 0xd341a9835b04ee 0x17fc49382e70942 0x14cc30586330aea))) (q (q (w 0x11e423487e30ab2 0xfd43b4874109f6 0x1ddc13381190eda 0x57c39587750ee2) (w 0x274441281aa85cf 0x16bc2498713025a 0x15ac3f184f90ee6 0x1ddc13386e30ed2)) (q (w 0xfe42f481e90eea 0x54437c847f0232 0x57c39582e70ede 0x2742249c77107ea) (w 0x10c438984a108de 0x1b8c3b4842b11d6 0x1ddc08c876d07ea 0x15fe11f87750ee2))))) (q (q (q (q (w 0x16160d588250035 0x161442f89e90a65 0x124c305857f025a 0x17a437c856908fe) (w 0x1dbc1fc81e902a2 0xfd40af872b05ce 0x1dc43bb82670232 0x5ac00286f882bf)) (q (w 0x47c0a68325147e 0x149c3b683f51472 0x158c3b984d9105a 0x57c26a83fb0bd2) (w 0x19320f4c1190eea 0x124e09282e783f6 0x1be40d5816b064a 0xfd40f4812d028a))) (q (q (w 0x20b429381190eda 0x1dd40af84d50ee6 0x28e40b388ea83d3 0x132427b457f8856) (w 0x26e41ac85b10742 0x125c28b45858cb2 0x139427087ff07e6 0x51437c85850876)) (q (w 0x1f64426860b0afe 0x15bc2b9856b10d6 0x1da43a081e90ada 0x1ddc133876d07ea) (w 0x20b428f85270ee2 0x57c26a83fb0bce 0x12272c1190eea 0x28fc39586f902e2)))) (q (q (q (w 0x4840a681670b9a 0x1db41fa842b1472 0x1dcc26c882d0a4e 0x13541fd85e90ac6) (w 0x1dbc08c877502be 0x22ac1c184d28adf 0x1cac1c1c97d12d2 0x1be40d5816b02e2)) (q (w 0xfd42b7812d028a 0x20b429381190eda 0x1dd40af84d50ee6 0x1ffc28b456f8ede) (w 0x12841ac84e10b0b 0x15ac435860b124e 0x1dbc234856f0ada 0x1dc43bb87690e82))) (q (q (w 0xfec2f3851f0a4e 0x4643ba815f09aa 0x1d4c1f389f68adf 0x1b1c23384470ffe) (w 0x8c4250835906a6 0x139c2e8860b094a 0x1394395856d0ad6 0x179c2b78a6903d2)) (q (w 0x149c41684d507f6 0xfd43b4874102be 0x1dd43b887770232 0x13044f881a082bf) (w 0x1dd41fa81e989e2 0x254c4ce87668463 0x7240c68661078a 0x8c40a9853f0316)))))) (q (q (q (q (q (w 0xbe431186331072 0x1d4c2f481510e56 0x11f43b783f90df2 0x11e4248849508fe) (w 0x1b8c3b485210a4e 0x1dc43bb811907ea 0x1fea0e4c15f0eea 0x7140e1853f03fe)) (q (w 0x1dcc0a885e90df2 0x13e4395876f07f2 0x1da43f182f909f6 0x99c08c83f50dc6) (w 0x7240af87710eee 0x14fc0ff82e68463 0x17a437c81c50386 0x13543b983fb147e))) (q (q (w 0xfd43718769105a 0x57c3ba87710232 0x26e44f742318462 0x1d9c314872a85cf) (w 0x13e427e84ff0ee6 0x1ffc1f984e9132a 0xb9c21d8499093a 0x1da43a083f90bce)) (q (w 0x1ddc133811907ea 0x7240af87750ee2 0x8c4311860b0bb2 0x10ec26084a685cf) (w 0x77427a85e70972 0x1dec112877307f6 0x1d04395837d025a 0x4643b683f50ed2)))) (q (q (q (w 0x18cc0af81c10eea 0x162c3b88469088a 0x1ddc17384fb0ab2 0x20fc38982670392) (w 0x13c217cc2310c46 0x1dc43bb84f50342 0x40c363437d8eea 0x21b40f880ff0d4e)) (q (w 0x2042ad81770372 0xbe40a08229036e 0x4b43b5883f0e26 0x162c1be84310856) (w 0x7243bb84fb0ab2 0x188c31982e704ce 0x1db41fa815f0462 0x94c4a740ff8232))) (q (q (w 0x9dc08e82ab0406 0x265428c889f0ffe 0x1be40e1831f0fda 0x10f4215812d01fe) (w 0x162c1be84310876 0xb9c27d84690ab2 0xfd437187690e82 0x1ddc13381190eda)) (q (w 0x57c0e087750ee2 0x8c431986230392 0x13dc1d187fe81ff 0x20e413c84990a36) (w 0x7fc32681f90e56 0x7140e1831f0a7e 0x28fc2f385e90df2 0x20b426a877307f6))))) (q (q (q (q (w 0x1da43a080ff0a3e 0x1ddc08c83f50dc6 0x188c0af87750ee2 0x68207fc2310c66) (w 0x14640ee81e5149e 0x27440c5846f003e 0x156438985470482 0x54420d862b0e56)) (q (w 0xfd437187690346 0x1dc43bb82670eda 0x8c431981c90eea 0x57c07f8153047e) (w 0xfe42f485690ede 0xe8c277401f8232 0x20e40c684990ffe 0x91c3428a6309fe))) (q (q (w 0xc7c29f8713040e 0x7c37c81c313a2 0x1d041fc85e70bd2 0x1ddc08c86e30ed2) (w 0x18cc31187750ee2 0x3fc0a9823f0462 0xd3453b401f82be 0x1dc423489c71312)) (q (w 0x1ddc27d85330bfe 0x62c403418d84ce 0x13ac4ca85190ffe 0x13ba0dcc1530876) (w 0x70c18f899507d6 0x6e44e3818d0df2 0x1d0400f84fb08d2 0x99c08c86e30ed2)))) (q (q (q (w 0x7243ba87710eee 0x8c431986230c16 0x7e0af80ff02a6 0x1dbc15588f708c1) (w 0x193428c846708d2 0x70c29f81ff040e 0xfec51f85e90df2 0x20b426a84e30ee6)) (q (w 0x8fc0a9801f0a3e 0x704118863301fe 0x1ddc3b8877502be 0x4641fa86e30ed2) (w 0x21b412681ea803f 0x11840bd88230126 0x4643b683f50ed6 0xa84507808d0e56))) (q (q (w 0x22b207fc01f0df2 0x13cc44f815390f2 0x30c28b86390fb2 0xa843bb852b0a4a) (w 0x1dd416680ff08ce 0x1dbc0a88a0f0df2 0xfd400f808d0e56 0x1be411082a081ff)) (q (w 0x1cac3b78151141e 0x8fc1fa801f011a 0xcc39540ff81fe 0x54c395415f811a) (w 0x3044fc41c9811a 0xd4c08687530d4e 0x145c31d86110946 0x1a1408886610186))))))) (q (q (q (q (q (q (w 0xb3437c82a10392 0xfd43b5815f07fa 0x14bc29281190eda 0x1dd400f808d0e56) (w 0x8c63bb80ff08d2 0x1f641f9849d09dd 0x145c31e8639109a 0xa840e487c70186)) (q (w 0x57c1fe82cd0df2 0x1dac07f84690462 0x149408c876d07ea 0x23439585310a56) (w 0x1dc43ba8777003e 0x1074215876c803f 0x23fa061c12d0862 0x3244d740ff83fa))) (q (q (w 0x8c628984a08233 0x1144395816b0705 0x13ec23f801f14aa 0x2fc43d42e788d2) (w 0x14f42ae800485f3 0x1d9c08c86a6863f 0x4661e183c507a2 0xd241bec03f0cc1)) (q (w 0xc321c1c34d06b6 0x1ddc27f87730342 0x198401f82ee861b 0xd341a9835b0ea6) (w 0xfae06486a685df 0xee623183b9068d 0x117413980b70229 0xffc3b9411585fe)))) (q (q (q (w 0xff63ba882b09aa 0x109c0d7802f0691 0x109c3f7441d825a 0x21743ec81e8888f) (w 0x7a63bb872b09fe 0x1082248c03b01f5 0x2e219841f0016 0xb6224ac9531339)) (q (w 0x6fc2d6842f007e 0x1d9c18586a685b3 0x129e1e183c507a2 0x28ca271c5fb0c45) (w 0x8fc3b7875307b6 0x263c3bd847908fa 0x22ec30c858b0c66 0x7c3b9830d0c3e))) (q (q (w 0x1ddc27f877504ce 0x2f44fc86c689cb 0xbfc3b380f7016e 0x6f44cd899d02d6) (w 0x129c133803f12a6 0x13a44b940f78eee 0x11f430a898f03d2 0x1dd413380f70ea6)) (q (w 0x1ddc25384ff04b6 0x4b441d871309ca 0x282443641e985b2 0x2604106806f00ca) (w 0x9dc13e86a70556 0x13b44c940658eee 0x1d4c121847d0c2a 0x129c03280f703d2))))) (q (q (q (q (w 0x1dd413386e30e82 0x13943bb84ff0282 0xb64096883b0e26 0xd4c532875280cb) (w 0x18442ff8927069a 0x1dbc23c846905aa 0x1ddc13384ff00ca 0x7a62ff845081ef)) (q (w 0x13ec234816b1229 0x6dc3b7855b08f2 0x50407b872b02a2 0x99c00f876b05b2) (w 0xe0c3a940f78eee 0x129420f8353058e 0x11ec00f86110ff2 0x106c3b742d98866))) (q (q (w 0x14ca1c1c77709f6 0x1dd4133847b05b2 0x42440f86c68837 0x139e3a984e594e6) (w 0x13d633084eb88fa 0xe0c20d876d01ee 0xbfc3dd84e689ef 0x119c214845f058e)) (q (w 0x171c25284a30862 0x99c27b85330c22 0x1db407b866106b6 0x18ba273c3830836) (w 0x139c3b744f788f2 0x3dc330835b09ee 0x106c3b6877704ce 0x13dc3b740f78706)))) (q (q (q (w 0x19840d9835b1142 0x3dc0e881d51472 0x99c1c1841b0eda 0x111c0de40f78eee) (w 0x262a223c03f10c2 0x78c4d9862b0742 0x1d0418684e78e26 0x263c30c84af0dc6)) (q (w 0x13e43ba81a104ce 0x144e00f87730eee 0x5f42c681b70ab5 0x276421d8512836f) (w 0x18443ec84a50946 0x11f41a9853310ba 0x68413384470ea6 0xffc3b984f90eea))) (q (q (w 0x6dc395877701ee 0x29cc0df45138ed6 0x12bc21d84e68abb 0x129425189d9061a) (w 0x217430886190fb2 0x1d4c23e8533131e 0x144c330835b09ca 0x68427c81b70e56)) (q (w 0x1dac3a083ff0ee6 0x1ddc133801f0dc6 0x29aa273c0f70eea 0xd341a9835b0bfe) (w 0x13ec23484f70a66 0x99c273876f08f2 0x75427a44e78eee 0xe841e683f289eb)))))) (q (q (q (q (q (w 0x213425284a31256 0x13d4299864b0c22 0x1d041ff877309f2 0x1dd43bb82670dc6) (w 0x754330835b01ee 0x7440e6886d03fe 0x13ec27b44f589ce 0xd6c27a876f09ef)) (q (w 0x99c27381d50cc2 0x7cc43644e78eee 0xa9c0e881cd04de 0x1f2c210812d0376) (w 0x5f417784a50c16 0xb5427e872b0ece 0x11ec21982d90836 0x139c3b684010806))) (q (q (w 0x1ddc133801f01ee 0xdf43a940f78eea 0x182c493835306b6 0x6fc0b584511166) (w 0xb66234801f0376 0x7440e68a670469 0xff43b782d90552 0x13540a2883b0ee6)) (q (w 0x149c28f882d1056 0x3de3ba877701ee 0x227c35382f90d8d 0x129c30a810f0212) (w 0x186418684e50ea6 0x1c4c33084eb131e 0x99c00f883b00ca 0x6dc39584ff0eea)))) (q (q (q (w 0x1ddc3b580f70382 0x111c272866080cb 0xb660e0847d0ea6 0x8d40dd81790275) (w 0x12bc38981dd028a 0xb644c78619061a 0x1941ff87730342 0x1dac0db872b09fe)) (q (w 0x1dd43bb8267003e 0xb3a032c0f70382 0xcf400480010b76 0x1c4c1148a730ea6) (w 0x6f40968145005e 0x10ec010816b0376 0x113c228849d0372 0x171c2ff886b031a))) (q (q (w 0x14cc4c7858b0c22 0x11e427d84690ab2 0x1da43a080650ede 0x1ddc133801f0dc6) (w 0x106407b81c10eea 0x262444b833c8013 0x182c539875306a6 0x114430088b30b92)) (q (w 0x5ac017876f08d2 0x20ec0dd81bf07fa 0x149c28f882d028a 0x1ddc133801f0012) (w 0x1572004c0f70382 0x14cc3fc8421025a 0x7c3ba843304ce 0x243b6847b1056))))) (q (q (q (q (w 0x14b2010c0f70382 0x843a98941130a 0x108409681bf005e 0x14cc30885c70ff2) (w 0x704133801f0706 0x10cc23d882b01ee 0x1963ba80090eda 0x16d412085630015)) (q (w 0x1ff427883a11366 0x1d4c4a082c90a6e 0x107c210814f0042 0x18443fc87d91372) (w 0x1da43a0853310ba 0x1ddc133801f0dc6 0x11ec41580f70346 0x1dd4004876d0866))) (q (q (w 0x8606889aa8017 0x13fc3b3872b02fa 0x194201800b09fa 0x632005c0090eee) (w 0x2c3b784fb08ae 0x1db4415847b0866 0x1dd43bb82670012 0x9041d089b28013)) (q (w 0xd6429b84f109de 0x10c40a686590942 0x15fc2158a390e26 0x11fc3ba86e30e82) (w 0xd341ad8a5e8017 0xc94233819f0946 0x6bc0b5802f08c2 0x1ddc005812d0356)))) (q (q (q (w 0x14cc30885590aea 0x1be423f885d0fb2 0x13ca032c2670012 0x8d411f82530f8e) (w 0x26cc1d083f281ef 0x196425189d90876 0x4541dc414f88fe 0x145c13b834d08ce)) (q (w 0x1d0408c851b029e 0x15642ba87770dc6 0x21ac2e885330c22 0x192c426885d0fb2) (w 0x1dcc0d084af03c2 0x263c30c830d0e56 0x2437c847f04ce 0x24aa08ac01f0eea))) (q (q (w 0x1964251814f079a 0x78408a875306a6 0x18443bb86e30e82 0x213442e87d90a66) (w 0x18643b984af0c96 0x1be423f8267131e 0x7c3ba81a10012 0x146c101814e822b)) (q (w 0x239c1a68767078a 0x1ddc3718741083a 0x213443585330c22 0x6bc01784270c96) (w 0x45438980f7025a 0x18643b984af03ba 0xffc0d0801f131e 0x15d43ba885d0fb2)))))))) (q (q (q (q (q (q (q (w 0x1be423f82670ab2 0x8bc363414f8012 0xbc0a787530072 0x1c4c07b812d035e) (w 0x68425781dd022a 0x7c03283ff0ee6 0x18642ac85750eea 0x11fc42e87d9131e)) (q (w 0x19613380090df2 0x117c1a1834100bd 0x22c44768060831b 0x10ac0b4842f031a) (w 0x1eea0c6ca39023e 0x6343a98941130a 0x10ac2178431058e 0x2dc0778904831b))) (q (q (w 0x1d9c0d88471005e 0x118417f831302d6 0x15642ba877708be 0x11fc133898f0ba2) (w 0x26520dcc0090df2 0x1ddc0d089fb13e6 0x1cac41c853e845f 0x10ec4f081190902)) (q (w 0x1d040dc8467093e 0x1dd43bb86e30ed2 0x263c43585330c22 0x11fc133864b109a) (w 0x145a08cc0090df2 0xd6411784a712b2 0x1d0408c849b06ae 0x1dd43bb86e30ed2)))) (q (q (q (w 0x11fc133898f10d6 0x2437c81c3038a 0x200c17a8a248233 0x1eec01782c70852) (w 0x26820dcc76b0a5a 0x119c23b849f0572 0xbfc232845f032e 0x4643a983530372)) (q (w 0x171c308818d025a 0x198423f82670a66 0x2437c8065038e 0xe841d189b28233) (w 0x126427884ef0402 0x80c4818366831b 0x265428c83c5079a 0x68425684af031a))) (q (q (w 0x70c08c83ff0ee6 0x21ac3ec8065038a 0x1d044c7885d0c32 0x99c00f86e30ed2) (w 0x1be423f87750eee 0x13f416e40658012 0x13e43b9872b07fe 0x1963bb806509fe)) (q (w 0x1ff208cc3ff0c51 0xd6429b83e30742 0x10cc4dc86590942 0xe8c1f141b988fe) (w 0x228c21a42018742 0x12e41f1872b03ba 0x13040d084c9059a 0x6e40d282010ffa))))) (q (q (q (q (w 0x99c37187690e82 0x1ddc3ba84331372 0x1c4c098813908fe 0x8be00486f9026e) (w 0x69c22f82ff0a59 0xd4c4a0865908ce 0x1fe420f8421045e 0x14cc2a386110b8e)) (q (w 0x11fc133801f0ab2 0x1dd421980090df2 0x8be4e885b4834f 0x1fa427883a10746) (w 0x127c0e1850f0a1a 0x182c31189b90cb2 0xec409b84210f96 0x13f431087670e26))) (q (q (w 0x1b8c3b48741034e 0x1be423f8777003e 0x1dd43b684330012 0x19641a981b8834f) (w 0x17c421a41b98866 0x1ff426483e306b2 0x81c13142018402 0xe840fc89b30e56)) (q (w 0x1ff427880f7031a 0x8044a082c90a6e 0x4c438981b9034a 0x108409681370272) (w 0x1f6442689b9083e 0x192c2a386110ff2 0x1d042ac853310ba 0x99c00f86e30ed2)))) (q (q (q (w 0x2437c847f0eee 0x100a09cc7750866 0x1cac27e8767137e 0x275c389418d89fe) (w 0x13c40968137047e 0x183c3e587d90842 0x1d4c1a986590c16 0x11fc00f850d031a)) (q (w 0x1cac201876d0866 0x29344eb418d89fe 0x4b409b871303f2 0x11fc0c684a0834b) (w 0x1c4a0c6c76d0866 0xe8c2da89d10896 0x14343f484f10742 0x1da43a0849b0a1e))) (q (q (w 0x1cac3ba84330dc6 0x1d4a0dcc77709fe 0x70c0dc8941137e 0x182c31189b9031a) (w 0x1cac0d284210f96 0x4e427e84ff0ece 0x1db421981a70806 0x1dd43bb801f00ca)) (q (w 0x19600486f908fe 0xa2c49183d10d4d 0xfac3b341b984ee 0x156a100c3c507a2) (w 0x1144395816b0372 0x263c2ff886b14aa 0x7c27d84690a66 0x1be423f877704ce)))))) (q (q (q (q (q (w 0x1f5411b42c98012 0x2c0bf81470e12 0x53c0eb81d91142 0xd4c1ad87530cc2) (w 0xa9c0e087770ed6 0xb243b780650552 0x21743ec85330c22 0x99c00486f908fe)) (q (w 0x2c0b588f0859b 0x1940e087771142 0x15642ba82c90ede 0x21743ec85330c22) (w 0x99c00486f908fe 0xe404986c68017 0x3dc11b812d035e 0x1d4c257871303ba))) (q (q (w 0xffc0a78773022a 0x10f421d85370016 0x1d0416686590946 0x1dd43bb801f0dc6) (w 0x1dbc03282a90382 0x18442ac85750592 0x1f644c786190a66 0x2437c847f10ba)) (q (w 0x4e4201400b84ce 0x1dbc005876d034e 0x4643b7400b8592 0x1d9c27c87730592) (w 0x2c27f872b09fa 0xd7c0c641158eee 0x1db40d38433034a 0x13fc3b9872b022a)))) (q (q (q (w 0x1940e0800b09f2 0x1ddc00f82c90ede 0x2437c847f0eea 0x2424988da8017) (w 0x1dd426a8773105a 0x19600583fd14d2 0x5ac0b887990e55 0x30c28c81ab04ee)) (q (w 0x147c23f84a109c2 0x182c301857508d2 0x1dbc17388b30c66 0x13543b9882d00ca) (w 0x2437c87750016 0x1ffc16f40c38eee 0x127c4dc83590b62 0x29c208ac6330c16))) (q (q (w 0x18cc08a849d0876 0x20e4322864c822b 0x70c08a811d03fe 0x182c31985a70186) (w 0xb9c30088b3109a 0x99c37187690e82 0x147c00486f908fe 0x2c26a8773105a)) (q (w 0x1943b784690eea 0x1ffc2b040c38eee 0x15d431980050a2e 0x29540b886031166) (w 0x25d208cc46908fe 0x28b41698799032a 0x16ac15282530552 0x4e60fc89d7085a))))) (q (q (q (q (w 0xd142b682ff0201 0x97409c8427083a 0x1d4c33081190e56 0xd4c1ad843109c2) (w 0x249c250834d06b2 0x7c3b487410b4e 0x147c00486f908fe 0x135c26c882b105a)) (q (w 0x1dd400584d50ee6 0x1ddc032876f08d2 0x6e43cc41018186 0x2954228872b02d6) (w 0x182c30688b310d6 0x1ddc234847f003e 0x53e41c811c8233 0x22cc4268633022a))) (q (q (w 0x11a423f8a550c02 0x6544ee41158386 0xa941298a2d0f32 0x4e60fc89d70272) (w 0x27fc25386331385 0xd1417f844f1166 0x1d4c1a68139084e 0x11fc00f8989093e)) (q (w 0x1dbc08c877708d2 0x4e60fc825d0df2 0x275c4aa82a50fa9 0x22fc28b418d83f2) (w 0x1e640b584a708a2 0x6340a1886d0512 0x1cac12e813909c2 0x7040e38661022a)))) (q (q (q (w 0x30c08c85a70202 0x1dcc032876f08d2 0x147c416882b09aa 0x2437c847f0016) (w 0x1d0413387770eea 0x1dc400f86e30ed2 0x2124034881a8013 0x100a005c1f9149a)) (q (w 0x544019800b036e 0x4341c486a68017 0x19615081c90d0a 0x1dac00586f9141e) (w 0x2e004808d0e56 0xa9c14481650375 0x7e445587990c9a 0x147410082708187))) (q (q (w 0x114445986330372 0x7c0fc80c302d6 0x234395852f0a4a 0x2c3b7815f08d2) (w 0x3da061c0090ee2 0x7742ed87d9025a 0x146430b876d0c72 0x1dcc20281a11076)) (q (w 0x14ac292801f0186 0x2c3b7815f08d2 0x2e00487710eea 0x57c00580650df1) (w 0x2e004808d0e56 0x8da032c15f0011 0x9c40bb813b00d2 0x234395876b04de))))))) (q (q (q (q (q (q (w 0x1ddc00582770012 0x23439581f700ca 0x1caa061c0650012 0x2c13b808d1042) (w 0x30c37c82a10eee 0x8fc38540c38012 0x188c08884f30cc2 0x1dcc0d084af1176)) (q (w 0x1dd406181dd03f2 0x1940e48685113e 0x1cac3bb800b04ee 0x2404685250a56) (w 0x14d2004c76b003e 0x154c220400b8176 0x11a40f482d4803f 0x1562032c4ff08f2))) (q (q (w 0x2dc44040c38c6a 0x39e04380e681ef 0x40643585d10fe1 0x14d208cc7ff0239) (w 0xd6c2514139810a 0x234282890e8277 0x1f141b0834682bf 0x21412188ca82cb)) (q (w 0x6c4079822a831b 0x244c15a851881e7 0x2c29e41a189fe 0x3cc13d8135025e) (w 0x15d4134826311e6 0x13fc2ac85470b16 0x4bc4a8400b811a 0x3ce0b6816f026a)))) (q (q (q (w 0x24420d2c3a307e5 0x69e046848502e2 0x12ba0dbc1c50a6d 0x179c08e83f9098e) (w 0xdc01a853a8373 0xf1405e8100806b 0x23405e886309fe 0xc0c1f3403789fe)) (q (w 0x6440cd84628203 0x7a60b882628393 0x1ae2100c4d50ee5 0x1e6a12ec6b50986) (w 0x1df2153c8271152 0x1e0215ac4fb09fa 0x2c44a242c989f2 0x146a166c8950da6))) (q (q (w 0xb22167c3c509fa 0x13e43d342c989fa 0x11e43af42d389f6 0xd4c33642d98906) (w 0x1ed216eca0b0cbe 0xb2616487850a06 0x6f216fc3c512f1 0x115c32c42e7839e)) (q (w 0x122409b886885df 0x229c3c942f589be 0xc963c9812a861b 0xd06245847f0ebd) (w 0xd0e33983c50cc5 0x178a1afca270db1 0x13fc3c2436183ba 0xdf60a188ea86cf))))) (q (q (q (q (w 0xe0e34f84d90d6d 0x22ba1d8c1dd0531 0x38a1dcc7c907fe 0x142c1b343eb8716) (w 0xff626a876086cf 0x93e12781ef0531 0x196220dc16b0b81 0x109c200441d9256)) (q (w 0x13740f285e2883f 0x110603580aa885b 0x692100c2010ee9 0x13ec3d241a586a2) (w 0x141c3d543518f62 0x2b215ac2b50f0a 0x9c2223c385071a 0x13f43bf444b83e6))) (q (q (w 0xa344a644578f62 0x11a43af428f851e 0x135c36744938eba 0x274411344998dae) (w 0x14043d5449b83ba 0x1a8408186c0893b 0x129e08186b08943 0x136438a44c78da2)) (q (w 0x42432844e58f06 0x230436944e78206 0x13d627f873489d7 0x1cf2280c1090cb5) (w 0x1b62286c50909f6 0x5c43d2450f9392 0x13643db45138e6e 0x13ec36c451f8e4a)))) (q (q (q (w 0x139c48045258da2 0x14ae49386d889cf 0x1b0436c83bb0da5 0xcc5208a3c8777) (w 0x10b6282842c8a6b 0x4aa1b3c36710a5 0x13fc4394553882a 0x13fc3da455d9422)) (q (w 0x13e439c45618a0a 0x199a2b0c5610e7a 0x142c39c45698212 0x14143c045038a06) (w 0x19fa281c5030e5a 0x1eba2b6c6870a16 0x27d22b7c71f09b2 0x424083864f03ae))) (q (q (w 0x41c08186748aff 0x4aa2d7c97f0b5b 0x141c51045bb8f1e 0x1736333812a8a0f) (w 0x189433a81110ca1 0x1a5c1d287b68bb7 0x17ee0eb85ba8be3 0x193a306c10912bd)) (q (w 0x183e3068653020e 0x1cac35385b30edd 0x28e22d9c7670eee 0xf1430a4617845a) (w 0x1a0c08686a48c3f 0xfcc1a987708c43 0x221c2d9859d109a 0x1aca2cec9351056)))))) (q (q (q (q (q (w 0xc922d9c691021a 0x143427a46258522 0x4b445a86d089eb 0x7bc31b82350162) (w 0x13ba314c2a10346 0x21743ec8995092e 0xb4c24e87b48c5f 0x1276384863685a7)) (q (w 0x13d628684f50f55 0x12f21c9c393085d 0x12d41c9442f870e 0x12f62e9839a8727) (w 0x25dc16b8829096a 0x135c39d44b58832 0xafc1d6450d8e66 0x4842d085aa8c6b))) (q (q (w 0x16ae1268a2c8b43 0x18e626a84d70f3d 0x1eb231dc4db0f65 0x1d9231ec7b112da) (w 0x12f2322c76112da 0x1eaa25ec2d71052 0x12f2330c73d02e2 0x18ec3d044bd8832)) (q (w 0x19143b146398c72 0x10a620984288c77 0xd4c31ec63d0f5d 0x13543d746458c76) (w 0xff43b146e38f5a 0x1bc63f188c487fb 0xe641ce82ed0759 0x1c2e21986f08df3)))) (q (q (q (w 0x27aa24ec1d90939 0x271c30a80650876 0x249a395c35309fe 0xaac0e08629103a) (w 0x1462314c84f129a 0x1844319898909c2 0x9dc0f4859b0b2a 0x7642d082ab03ba)) (q (w 0x11a40b8872b0c52 0xa8420c80b10da2 0x1b6427f86cb0d86 0x1b5c36983530916) (w 0x251a2d0c7e70952 0x1ff430a87e30a22 0x14461a984d70866 0x1b5c28885a10d9d))) (q (q (w 0x1b0427f848b0da6 0x168608382a10db2 0x45230bc6171301 0x22cc30589270b4e) (w 0x94430b83f51226 0x2c436884690b42 0xd4c36586bb0d86 0x1b4c36b85110d9e)) (q (w 0x1b6436084ff0916 0xaaa2d0c1070542 0x13bc427892b123e 0xf34305862306fa) (w 0x18543f1823f048e 0x1b5446884d512da 0x1b5c28886cf0b42 0x183432986d306a6))))) (q (q (q (q (w 0x1b0c04d82a10b5e 0x1b0436c84ff0d76 0x28bc08386c50916 0xdcc50945a1820e) (w 0x25c25a82368c53 0x13242708858846f 0x145c41c8359022a 0x18cc1f985a71246)) (q (w 0x1804459884d0c16 0x11a423f84ff1226 0xfd404b84bc896b 0x1b1c314835f096a) (w 0x1b6436586bb0d86 0x2c436886d30dae 0x14fc0e18004896b 0x169c41c85e90ac6))) (q (q (w 0x15d4305863307f6 0x12d42ac87e300ca 0x2c4368846902e2 0x1aec150821f0952) (w 0x1b5c36c84ff0d96 0x1620c86d308fe 0x192c426862f07e5 0xfbc4d984a2896b)) (q (w 0xaac0e084b5079a 0xdf4277884f0876 0x924123860b0c46 0x13544b687e3047e) (w 0xa8400286d511a2 0x1b6427f86bb0d86 0x1b4c23f86d7074a 0x41c36085a10b5e)))) (q (q (q (w 0x5cc36a40058136 0x1bc426088d1047e 0x1b3c26b84330ffa 0xe94369847f000a) (w 0xa8436c84ff0dae 0x2532002c1070d82 0xaac0eb81d903e2 0x16bc306828b0ca6)) (q (w 0x5ce00281070136 0x1b54123c1f911fd 0x16bc369847f12da 0x8fc36c809b0542) (w 0x944126894d0512 0x5cc36b83a5000a 0x10042bc4005820e 0xa442d741739496))) (q (q (w 0xffc46d424993ea 0x8dc1a9868289c3 0x15ac3058685124e 0x8d40b8812d0356) (w 0xaac0f7868f0382 0x68c12489f509c2 0x11fc33f86970542 0x16bc3f380050d22)) (q (w 0x14641c985ea8357 0x17fc319868514aa 0x11a40f4859b0b2a 0x77413b84e10d1e) (w 0x76411d82350556 0x193c3f381ab0286 0x1a4427f81090b5e 0xa840d1867f0d2e))))))))) (q (q (q (q (q (q (q (q (w 0x66c0ed41ab800a 0x17041fa8a5c8337 0x68211bc17100ca 0x69c31985fd03ba) (w 0x6aa0d0c7e3131e 0xa5415541ab902a 0x78c23481b88493 0x1644125811b1072)) (q (w 0x13bc21d843d0ffe 0x12d431186330c32 0x130c4b687e3131e 0x1a4c34a847f09aa) (w 0x1a0433f86970d22 0xe4e2b086890cf2 0xa4c2fb855306a9 0xc4c01845178522))) (q (q (w 0x12d442f8343035e 0x135426182d5025a 0x19cc32d81c911d6 0x76c336866f0ce2) (w 0x7042b082a10346 0x22604481ec8a7f 0xa8400284190726 0x22820f6c1ab043e)) (q (w 0x153409684d50836 0x7b447583250bee 0x7042b0853f0fce 0x68c1be85170556) (w 0x7b608482a10356 0x11fc33680890bf5 0x145c155810903da 0x6ac1c9837d0346)))) (q (q (q (w 0x87c15080050832 0x106e20e84a283db 0x1f8c1f783cd0c16 0x4ac26a84b503fe) (w 0x1ad434d86a304ba 0x143c35986b70d5a 0xaac0e081d70206 0x7b4273837d0ac2)) (q (w 0x6e220ec2a10356 0x24ac3ff853f83c6 0x276428c843b08de 0x188c319861909de) (w 0xf343f1898f0c16 0x97447484d507de 0x1a8434d86ab0d46 0x143c35986b70d6a))) (q (q (w 0x158420e82770206 0x111415084190356 0x40c359441d83da 0x7b60f6841d08fe) (w 0x182c19e85cb0cb1 0x6bc2b9856b0b92 0x12f41fe803906a6 0xff610086e30122)) (q (w 0x19cc32d82370cd5 0x284220ec1a3115e 0x19840448a03046e 0x1704289841d0fce) (w 0x158415581c107fa 0x28e409681a3115e 0xff6084837d080a 0x21cc23484d50b51))))) (q (q (q (q (w 0xc942a685bb0bda 0x9dc14882931406 0xe4c1be856107fa 0xa8400284190356) (w 0x68c0f688af043e 0x18cc46b82aa8727 0x11a411b87e30382 0x1ad4350825d09aa)) (q (w 0x143c35986b70d62 0x7b445783930206 0x68c0d5856106fa 0x42432741ed8542) (w 0x1f9c2704393800a 0x106a1fec1a30726 0x7041f8841b88fe 0x27d40ff82910556))) (q (q (w 0x182c084864f0fce 0x1a541d084d50fc6 0xa841fe837d0d26 0x13fc340867903da) (w 0x1a4423f867f0d2e 0x221fec5ad000a 0x10761cf832b8656 0x7b41cf832b07f9)) (q (w 0x18cc3ff814e8657 0x1f8c4ca81c50386 0xe8c26a84c3046e 0x1a3c34a869308d2) (w 0x1a0433f86970d22 0x13d415086890cf2 0xdf420e81a3115e 0x140f6832b0356)))) (q (q (q (w 0xd6c0e38658829f 0x20541c941ab8866 0x76c0c888a0838f 0x236a0c8c5170556) (w 0x100c2738191023e 0x71e0d1814f038e 0x7b631b81ef13e9 0x155415b846f0869)) (q (w 0x1324265824b0b1e 0x26e431187e10de2 0x135c3f1860b0866 0xe7c2df889e856f) (w 0x1f9c0f6814d056e 0x1a0433c8689043e 0x1a4427f86950d1a 0xb942338354856f))) (q (q (w 0x130c3fe84f10742 0x1a4420186930866 0x18cc2d687e7056e 0x135c3f1860b0c46) (w 0x1a5434684ff0912 0x19e4340867f0d2e 0x1415081a30d12 0xbba15bc1c7029e)) (q (w 0x922172c4d70866 0x926090811f03b2 0x23aa15bc815056d 0x1f9c46d42ef8292) (w 0x924177432b8806 0x68c15b832b0493 0x6820e3c1c7029e 0x135c23481d907b6)))))) (q (q (q (q (q (w 0x1f9c34a869103da 0x13d415081a30726 0x1a3c34b867f1476 0x53c002868d038e) (w 0xfdc03286908343 0x16b40d0869309b6 0x1a5c347868d02e2 0x53c0e380050cfe)) (q (w 0x19b423488ce80cb 0x23e20d0c6730cd6 0x71e3d687a50c5a 0x220f6c1a305dd) (w 0x1dc05542b78532 0x57415b823305df 0x1940a781ed11d6 0x19412484e700cb))) (q (q (w 0x148a032c14f0346 0xbc01886c70122 0x13ac329835b0776 0xc636986cd0542) (w 0x93c11d81430255 0xc43f386c70122 0x1b4400286770d9a 0x1b1a018c0650162)) (q (w 0x18fc2a381e90762 0xf4413e86d31246 0x2c436880310d32 0x13fc00286770542) (w 0xc603286c10db2 0x1704364826108e1 0x12bc09682ff0626 0x20d41fa88eb0392)))) (q (q (q (w 0x68c0c8819b03b6 0xb542e3885f11a2 0x263c30c864b0baa 0x135423f82370da2) (w 0x13fc36986d50dae 0xaac0e086c10db2 0xa84018837d109e 0x2244a640b180ca)) (q (w 0x1433b80b10fce 0x1b4a044c37d00ca 0x1b5c47480b188fe 0x22434c83d104fa) (w 0x1b6415080310daa 0x19da018c0650d82 0x2260328005102a 0x2344369841d0ff9))) (q (q (w 0x13fc00286770dae 0xa8404486d50db2 0x19436080310d9e 0x20e408a831e8063) (w 0x15d430586330b4e 0x11a452a86031166 0xfd41ff868f02e2 0xa8410f84190c2e)) (q (w 0x1a5434086790d12 0x94412689f5030e 0x11fc33f869709fe 0x1401882530d22) (w 0x6bc001800c80cb 0x47409881c502b2 0x155c2d884cb0a96 0xe8c0d589b909e2))))) (q (q (q (q (w 0x182c31185750742 0x1f8c2ac885d0de2 0x19434684d70866 0x8fc150869108fe) (w 0x1a5434086790d12 0x94412689f5030e 0x94c33f869709fe 0x26ca001c0050062)) (q (w 0x23a428c87ff0a7e 0x18643f186330986 0x3627f84d5131e 0x19608e89b30b09) (w 0x9e441c84690019 0x13c4219843d00ca 0xe841d186230c66 0x1a4423f896d0fc6))) (q (q (w 0xc34984d50986 0x19e4344823f0542 0x27d40c386950d02 0x1a5c27f8251049a) (w 0x1401882530cfe 0x3623489948007 0x21f2018c2531159 0xc434a4065893a)) (q (w 0x193a044c003000a 0x1f8c30581ab00ca 0xa2c123869309f2 0x1a2c00182a10346) (w 0x1a4434684d70912 0x5ec2ad4115800a 0x8b442b82708263 0x10140068a39078a)))) (q (q (q (w 0x1a4412d81310d1e 0x1132098c69309f2 0x5cc34984f90986 0x16b414582468287) (w 0x1c243ea81ea829f 0x56614582ab0fce 0x934128813113e9 0x1a4c26184d502b2)) (q (w 0x193c34b868b029e 0x4c62d6828b0212 0x934128814313e9 0x135c2198115047e) (w 0x1a4423f81310d1a 0xa8434b85ad0516 0x2260448003000a 0x4aa08ac4f910e5))) (q (q (w 0x1fd449341318d5a 0xc01880888287 0x19c409d87ae8113 0x1401886768277) (w 0x1aca001c0890006 0x285a002c65106b6 0x18543104031811a 0x88400140898b66)) (q (w 0x64651b8002829f 0x10ba0cdc3ff0c2d 0x6ae1ce86f9084e 0x53c12981910bb5) (w 0x5260a487da8323 0xd9c044859d0c41 0x11d4018889f126a 0x12ec01e8643057e))))))) (q (q (q (q (q (q (w 0x7ec469807101fa 0x23540d181850126 0x66c0018191146e 0x6160a7825304a2) (w 0x16402e82f7002d 0x16fc0d587da802f 0x61404c81fb06ee 0x524001814f04a6)) (q (w 0x53c12880030346 0x24d401e8088830b 0x24c46980cd01fa 0x64451b80310ac2) (w 0x804129889f0006 0x2152049c185029e 0xb1c1cf863b0c8a 0x173c1ce83990682))) (q (q (w 0xbc49a814900e2 0x26407c80fd118e 0x61451b80310126 0x53c11f825304a2) (w 0x23b2049c0030346 0x44c1044099833e 0x52614681f08227 0x98a0a7c08d04c9)) (q (w 0x2342f24185811a 0x66e04688328323 0x1dea0cfc78708b5 0xf9419c41ab89ba) (w 0x76e04689428393 0x5d20f4c4ff111d 0x103430341758816 0x7b60fe89fe83d7)))) (q (q (q (w 0x7a0d3c509034d 0x45c079401f881a 0x7c614e82f481e7 0x10e2100c08d04d1) (w 0x45c4a842098a5e 0x30e04680c2822f 0x242a116c08d0955 0x22a40d0423389be)) (q (w 0x71e26b81c68343 0x6e211bc08d1125 0xf7c01b41b989aa 0x91e1ff84b6806f) (w 0x11ca124c5310a69 0x11ec467424f88f6 0x6961f081a484c3 0x822131c3e50a0d))) (q (q (w 0xf7c16f42098a42 0x1e741a881c684cb 0x32c46941c78f5e 0x4aa001c0930006) (w 0x25b40f34093832e 0xa4415541978de2 0x9a60a28a3883cf 0x1ef43ce84870ebd)) (q (w 0x11a41fb84e2851b 0x1bc40cb84588543 0xade23d85ba832f 0x1c2a0cbc1970c79) (w 0x9b411a42df88f6 0x8d630581dd0f96 0x2912136c1070d29 0x16ec2f684f10866))))) (q (q (q (q (w 0x8d413042f58c72 0xfdc21984690db6 0x1cdc39a87330986 0xa9c046873d0e72) (w 0x19640db849e846b 0x10cc3df87c109e2 0xa6e1e5829a85ef 0x1b5c36787050ff9)) (q (w 0x60c0dd431f8da6 0x7de0fb89bc8307 0x41c33d825300c9 0x42e085822080cb) (w 0x1a7408480650cad 0x42c35e86ff0206 0x1960048003003a 0x1af437f8159130d))) (q (q (w 0x26320acc01d0216 0x40c34e815904a6 0xc00e810b0d7a 0xaaa032c00900ca) (w 0x25c409415983b2 0x1940018a3c8657 0x21cc15082f480cb 0x15342dd8a03148a)) (q (w 0x295c0b58177064a 0xa9437e82d3054e 0x8fc12682a904a2 0xa1c1448a1e8543) (w 0x206c4eb813f0faa 0x5cc2d542f583f2 0x5ce0fc82f5054a 0xa820fbc1f70011)))) (q (q (q (w 0x5ce03281f702e6 0xa942ee817714ad 0x5cc41d862b0552 0x8d439d417380ca) (w 0x4ea0fbc639011a 0x4ee3db87a908d2 0x7e6083860d0c9d 0xc7a09dc13b0f5d)) (q (w 0x68211aca310dee 0x1e6a0d0c43311de 0x4ec0d087a30286 0x14cc30c8611038e) (w 0x158415381f7131e 0x6cc537413b8c72 0x7040ee813b1142 0x7e411a413b8806))) (q (q (w 0x24110813b0532 0x1940ea81730ac2 0x19a4088868c8277 0x199c30888ee8287) (w 0x4ac219847b05aa 0x15f40cf854d0b76 0x7040d181ef1422 0x6860e881d5039a)) (q (w 0x6840cf84d70a99 0x67e0e881cd03de 0x8840cf82990c1d 0x1940ea813b0012) (w 0x4aa09dc2ab02e6 0x8ec09f884f0ad2 0x183c14982910122 0x194004822109ce)))))) (q (q (q (q (q (w 0x1ff42a6419f8276 0x29142dd8a11011a 0xe7c01f81990bda 0x26f41078a5b146a) (w 0x23ac09f8561012e 0x4ec0cf80090656 0x19209dc17300ca 0x229209dc13b0c56)) (q (w 0x1f4c31186930866 0x1f8c1d287cf0be2 0x1b0209fc639032e 0x42c0ccc67f020e) (w 0xb7c0a1410b811a 0x44434841438c72 0x1f4a0a1c1430cda 0x29120cfc7cf08f6))) (q (q (w 0xfc0de8179056e 0xa9c146819f0286 0x1942b0810b027e 0xaa4126823f02e6) (w 0x2409d825104a6 0x12ec1c386f88217 0xddc2df81fb012e 0x94c004810b027f)) (q (w 0x444338410b8276 0x50e09d82530d2a 0x1a5401d81070469 0x67e3db873b09fe) (w 0x6560de8195002d 0xaa40328143033e 0x94c128824d0a9a 0x42e08581730276)))) (q (q (q (w 0x42c09fc13f0011 0x4fa085c13b04a6 0x17740bc840504a6 0x9a415481450376) (w 0x4ec12880650216 0x4ee10389b28217 0x98425283590a6d 0x10cc3df87c10ffa)) (q (w 0x217449487e30c16 0x50e1898528827f 0x2aa0a2c3990011 0x1dfa0b9c0af11b2) (w 0x7220cfc7370a16 0xb8421141a18bae 0x1bc03884be8367 0x7be32483d6838f))) (q (q (w 0xfcc238831d0c11 0x17642e884cb0992 0x1f8c4c787ed0de2 0x174a0fbc3c509ae) (w 0xdd448441f98852 0x57e05b815e83f7 0x83e3248377136d 0x19244db85b91321)) (q (w 0x33e06782748443 0x26d211ac08f052d 0xdc418b423b86ee 0x2544e6424d857e) (w 0x94e3c782c484a3 0x98a130c4d90e39 0x11f43d241a18342 0x2f41d9426985b2))))) (q (q (q (q (w 0x2f40d0427584ce 0x263c491856e8343 0x99c42885d10c66 0x98c12f89228533) (w 0x17fc2ea863308a6 0x23416a864b0fc6 0x1ea2150c26708d2 0x404369426184c2)) (q (w 0x18c413142b78efe 0x98e45988510606 0x24fa17ac08f1185 0xc5e133808d06c2) (w 0xaee15c82bb07ad 0x4dc26f85710361 0xcbc0f7431d84ce 0xa820f7c93907fe))) (q (q (w 0x99c2a442a18606 0xb64134875c863f 0x222c16381c885b3 0x248c1b18633072a) (w 0x15bc1308353063e 0x98414c81008393 0xc5a080c08d10ea 0x26a205cc27d0172)) (q (w 0x944362827506c6 0x174424989950982 0x99c04682d9131e 0xa8615082b68533) (w 0x9d41d0830106d1 0x1b4430a81a507ce 0xa843c487a50f52 0x1744426829904a2)))) (q (q (q (w 0x234254898f0c96 0x99c16c825b06ce 0x99c08588648533 0x27843768174856f) (w 0x127c49382e902aa 0x1764305863307e6 0xd4c20c846904c6 0x15bc130827904f6)) (q (w 0x99c08581c9105e 0xd9c1e18299056e 0x271a0bac2d904b6 0xd4c30a800d09d2) (w 0x42c27241c984ce 0x1dfc3c1877d0392 0xf0c16c81750eaa 0x99c12d8367011a))) (q (q (w 0x8ee15d823a82eb 0xda0bac17503de 0x189c36942998b2e 0x263c048851e856f) (w 0xb1c2e886970736 0x1b640d083e7020e 0xd4c3d5830304a2 0xd9c04683c303de)) (q (w 0x1ec423e878504b6 0x8ec13381750eca 0x12ec09c849a8123 0xd8c1ac88710b6a) (w 0xfcc26084c9060e 0x9ec25a83e704ea 0xc5c3af85d1109a 0x1c4405e898f0c96)))))))) (q (q (q (q (w 0x1d8c3ae86c510ca 0xc6c3ab873f0dc2 0xeb417a810b07ae 0xe7c1ec82bb070a) (w 0x23412d83670122 0x1e920bac2670786 0x263c30a85d10542 0x203a0d0c267011a)) (q (w 0x404234835304c6 0x5d40d0856f04c2 0xe141d682f50216 0x2441cf83d90576) (w 0x99c1e1825b06ce 0x5d630a877e8203 0x42c080875509ca 0xe7c1b3808d0786))) (q (q (w 0x99c12d82d90122 0x1a4408386d28203 0x1f944ef80f88343 0x1dfa11dc267011e) (w 0x8ec1f9875506a6 0x263c32585d1109a 0x1d7a11dc267051a 0x90c15581c1027e)) (q (w 0x9dc13d81f7047e 0x1b8439f808d062e 0x1d6c3888267017a 0x4fe41787630d8a) (w 0xcdc0fb818d01e9 0xf9c13c827b060a 0x1e7438f80bd006e 0x1ebc3c686e90e96)))) (q (q (q (w 0x165c09f86150da6 0xfcc2a2898f0ba2 0x234417864b109a 0x5d43aa403784ce) (w 0x20bc11d828d006e 0xd9c04683ad0216 0x7bc133839f04b6 0xf0c04883850576)) (q (w 0x18543d840378202 0x2341e1810b0a3e 0x1d941cf825b06ce 0xde1338091006e) (w 0x104409184131295 0x1dc04580ac8123 0x1b141a986d28203 0x5d6047890c827f))) (q (q (w 0x9cc13881f312c1 0x18cc4f08988831b 0x1804459884d0c16 0x7de133835308d2) (w 0xcf418183530f49 0x83a11dc267067e 0xc0c0fb844f07ea 0x1cd439e87370e76)) (w 0xfbc3c30e52 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1842008533760032774),(1,12281692207),(2,85771571306524),(4,214),(5,11419297435355251057101802397398068619661736689695),(6,20771662180299868307491891451347566654),(11,6494010602255776071820),(13,50184401271321309864566001267208716326),(14,95663820357678),(15,277331515939561726010775109666),(16,133605361148074),(21,111611974123661),(24,102265051611199),(25,12550848575),(26,14942159963120948469775),(27,8966113035201688485947),(36,118207567044679),(50,12282347614),(60,12214329375),(65,69518842685763405895426071),(68,510078449900901346235856388158),(70,516155),(72,127008962429102),(73,1067478468093370536),(76,1941645),(88,86868868063262),(92,4928935055573768683382034779299869),(97,302093036956018486206422925338),(103,120409141239967),(115,87421711753358),(121,247607957310063223079140941863),(123,932341340804661275),(127,133603280773277),(128,972895727549358216),(130,6936818041063988248606),(133,1499230),(137,1819518574713471015),(138,810742502201974899),(139,2028404386284037923462673126735878),(140,2535548816574497813501294384840738),(142,14905419600110310195234),(152,810742502202245148),(153,108203325463027739284398121),(156,117570471175457090184601610),(157,20771479616320841815933116225465679906),(158,103366643851418),(159,113260301525022),(161,8670987648569691291822),(162,14497235094),(164,12550840477),(167,11585104750433446281242),(168,129207784399023),(169,102816619372607),(172,103366442426513),(175,11585253399457786454071),(176,1053944579802652841),(178,995409330659524750),(185,6789158507985220305040),(186,118210050646169),(193,8633913992795529773222),(194,11585104750433446281258),(198,73450656103665879947215002),(200,11585118278274758623261),(202,53199193202684586743701646),(203,40213812128796488985140850086614908984),(204,102265185828922),(205,11142315338119512449038),(207,119859250684016),(208,10604445808),(210,1585333595462557769),(211,35667259705234688779370543),(213,11437499272096421175334),(217,886400735498763035596059910182),(218,1058470170803527855),(219,20771641895413477735140884063891873826),(220,4505254168279410255556399132841752717999538210),(227,16309305499),(228,20771662187728113006113980415195340862),(237,15237528579321289752635),(243,101167217901725),(244,14020088505352482938909),(245,277331515939597768003812868140),(246,1099011915446182062),(247,8966176092743700005070),(248,36876037950893978760372238),(251,4929204956426826032491577870082106),(252,127008761389254),(253,120960977658043),(256,302093036956018485656063131674),(260,37783396492999086425473112),(265,102816753819802),(272,8966176091094768132296),(275,2474746158743703448008567464280086),(278,7708172398800109287982643586490397),(279,20106601885204116591857456178595725346),(280,911161652162949919973512290352),(281,767575416430541658444316205106),(282,968370137823649937),(283,6369280803736156874078517545369659),(284,1094495670428696791),(285,100953939509494024250114062),(286,247605237042488134778759692312),(291,1099011915513651410),(292,12215238719),(294,8966171583096624423118),(295,13208413754460270772294),(297,116561924391024),(302,1089956879851757596),(306,37783285817036593185669180),(307,95),(308,128656685785167),(309,103916399476766),(310,10201530399),(326,15436726383),(327,6973711525362110013470),(331,96217938968721),(332,126039482375444899532595231),(333,114852565094406981922807837),(339,15705358447),(346,15705260155),(347,1053929182612791326),(349,14832845001),(356,16242131067),(357,8966176092744169717970),(358,133601266884638),(359,1711436585662898236),(361,16242262139),(362,15643401989337689866299),(364,15705161839),(366,13825605713),(367,2474753588802491960462753829208120),(370,20273181387089707052892361249954070575),(371,788225053955334286),(373,118211527385238),(375,828748653367836808),(379,34349392301697869285126405178398000854771276644399),(380,10671595673),(388,8966104026902922125513),(389,133605428519069),(390,15369650290),(394,102265185591326),(396,8634058125027915120782),(398,302090618845980721978479558670),(400,1094478076094881962),(402,1089970077414260850),(416,13825335343),(417,119856431865872),(423,13577366650333038239821),(431,119857371389982),(435,14631256187),(437,134156727763095),(439,14430150809),(444,2393596708452691265407853602922525),(447,1094503917571219669),(449,100066028085276),(452,12550660253),(476,133605897912431),(479,990912328102273181),(492,14832844956),(494,8523413693780991590574),(497,30226244894692669781499910),(500,8412701700842472407194),(501,9039863966202940571796),(508,194620672491619),(509,194621209362531),(512,15705358563),(513,16242229475),(516,16443482301),(519,16443654361),(525,500916415749506919409726149589796422803490),(527,128658095792295),(534,34760676020988159155691546),(543,129207382008015),(544,828760747995725960),(545,15638003880),(547,995412625906122888),(549,1094478076094881946),(551,13356005721448725102666),(555,14630740080),(565,114852565098911132379742253),(568,1558314196654440474),(571,15906472108),(576,15053106169082238533698),(583,133605361270971),(584,96217939001489),(586,8670987648569691201681),(588,126454441369630),(592,102265185861690),(595,128653330300959),(598,2474746160557867156877481502982206),(610,70730683825120790760251596),(611,128653464928362),(615,16443654356),(616,16443654324),(617,16443408564),(626,119858982215770),(627,10604478608),(629,711647909250457630),(634,15704998011),(635,309520677302469797786337919024),(640,102264245534751),(641,133055538217083),(646,126456320417850),(647,10604478588),(648,20771662187726601738127465341984038974),(655,12214829175),(657,8523422700980246069390),(658,128653464657950),(660,1058470170803519662),(661,111227005084638763425333278),(662,1504264403250921486),(665,15643388478538807754814),(667,2535600817311215543840439949131810),(668,282280554242613596177798856738),(669,1823994135250550790),(670,14315123789751604543522),(672,11745353873),(673,2941239),(675,3547451),(679,3547423),(680,14499591230488700059682),(682,14794739135668052885538),(683,14499591248083033849922),(684,15938536383718160580670),(685,12617998506),(686,837768498281513083),(687,1094504467595583690),(688,16241868923),(690,3187043),(691,3186987),(694,981886983549706264),(695,12214788208),(698,3547439),(701,13892837521),(703,810745250981281823),(704,3383607),(709,3547447),(710,1058472918575866025),(713,3350841),(714,3383611),(719,1693419988129865753),(727,10604478616),(728,14942313105852063088706),(729,10470228080),(730,15052993570294320398402),(731,126035018231867612016033842),(733,98967590600816),(734,1089984367642452046),(739,3481935),(740,3514703),(742,810742502202146832),(743,127008023109787),(744,3416411),(746,3514715),(749,10470228112),(751,16242221173),(752,2474746158743703583135799550918682),(753,302093036956018486206422990874),(758,1089970077414260853),(759,1616854393935183942),(761,1026942225639629000),(763,124806650757288),(764,16443318452),(766,3416427),(767,3481963),(770,111834013685666696307564594),(775,10604445840),(776,3481969),(777,109962371203209),(778,36876591438804926616690750),(781,3449203),(783,309521886412783873101641932862),(784,113260167888974),(786,8929075406574271570034),(794,119310770569368),(798,73144144652805217972633656),(800,63145794036039534116643755205295996973),(801,16443408569),(803,102816283861146),(805,15790962431128484167742),(806,133605830852786),(883,819723859510845494),(888,2474753588802381284501911199268920),(892,968390482211307670),(893,113643491687329515422146616),(894,129205234262191),(896,1099011914909573335),(897,12215107647),(898,10603716638),(909,119309226336310),(988,1094495120471548102),(989,1504264403250921542),(993,125359158403281),(996,15436464239),(998,118761685926041),(1000,8486186887577791701081),(1001,10201464921),(1003,932357836364963985),(1004,3449209),(1006,1094501717474140319),(1007,1026940026482163865),(1008,13872496542763753201752),(1009,15237560108917197619262),(1011,101166680875153),(1013,1094498968963571890),(1014,2474753588802602672452393478111288),(1017,118208171548814),(1019,86871082934302),(1020,3481959),(1022,302093943871829718097587798078),(1023,14942425704639981224002),(1024,1044962122311000233),(1026,1094495670428688586),(1028,1026940026280878283),(1029,8412692695292820635790),(1030,1094498968963571893),(1032,1026937277300465809),(1035,8966158066798841749654),(1036,747749032988717620942231429162),(1039,1302670),(1044,125908511481958),(1046,14362787959),(1047,15436529783),(1048,1044962121573064870),(1051,10670530575),(1052,14020088512500382261301),(1054,7490080713748104462364),(1056,103914385932346),(1057,118208171557017),(1058,87421443301430),(1059,113811198828698),(1060,1058448728716075162),(1061,100065759191064),(1062,3514721),(1063,851272699154243614),(1069,1040449725382910154),(1070,15495814525949131341886),(1075,14429937823),(1077,3416445),(1078,117659825176744),(1079,14020088509752073224252),(1081,98967590600828),(1083,113260301770782),(1085,10671571097),(1086,102816686669981),(1087,16309330098),(1089,12550774954),(1090,14429708442),(1091,1094504467595583658),(1092,13060772240176380764199),(1094,134702725243050),(1096,8412710711340798935190),(1098,128653464559646),(1100,1053955573106466846),(1101,886401642488316187993707167782),(1102,16443449524),(1115,37783285790004549457100862),(1116,101717040799896),(1118,120409073901718),(1121,10671595670),(1123,14698602655),(1124,114852565094406983399596124),(1126,16443408573),(1128,86869271273502),(1134,120406858768467),(1135,972895731106103367),(1136,1053910488633172043),(1137,886400735498758529246915125295),(1138,3121467),(1140,309521584070634995852744572988),(1146,916112505662629218849355423799),(1149,120410953302203),(1150,8412683686993852940441),(1155,7969898747490334834833),(1163,14698143897),(1164,10671538203),(1165,8707921672962785788108),(1166,87421577265242),(1168,101716369547318),(1169,14020088508102268911676),(1170,1094495120404332698),(1172,3449191),(1173,2535600816102142132265419658395682),(1174,1040449725315760270),(1175,1026942225639637192),(1176,102264245534749),(1177,1040418382992457758),(1178,14631010397),(1179,837769594638655542),(1181,120410952949902),(1182,118211594494102),(1184,1657386792527921231),(1188,56826413414915290053197854),(1189,8560329705972183711912),(1190,810742502202261534),(1193,1058459725644292241),(1195,10671579278),(1197,14429708445),(1198,1094495120471548054),(1201,1058466322915647686),(1202,819754100107386934),(1203,120410617782426),(1205,133056142303399),(1206,309521584070634995852476137528),(1207,127008090284239),(1208,930968692939112474409955991640),(1211,1040449725517127830),(1213,113810125013137),(1216,133605830893746),(1217,133604757151925),(1220,13577366650333239771215),(1223,15348240573359454928958),(1226,2535603293493636254492482014511166),(1227,1094498968695120082),(1228,15200680133768086650940),(1230,1058470171944542412),(1231,12215058486),(1233,12214255646),(1234,1089950282781990928),(1235,118761685926067),(1238,932341891634348177),(1240,130870573684138420438614038),(1241,2535581007851665260734022372622370),(1242,8486475169637500305608),(1243,133605831114962),(1244,13577366650333441097805),(1245,1058472916629209118),(1248,12214992950),(1250,851280396406726710),(1251,309520677302469803284835729470),(1253,120958896808076),(1255,127558852821031),(1256,123617129618052973334986786),(1257,972895731106177177),(1258,100065759117343),(1260,7627097171416302116710106792591401),(1261,1026942225773822109),(1264,63145469517485875874361892038515589200),(1265,20771662187728113116816957907787022386),(1266,1040428282691272873),(1267,14765744330),(1270,8486322025807343861928),(1272,16376553698),(1274,810742502202212376),(1277,129207784661199),(1278,1044962122311327951),(1280,85772108242972),(1282,1058466323519676623),(1283,1094503917638443174),(1286,8412701696994047139994),(1290,14020088512500852293692),(1292,6863008549519725232191),(1293,6494028618853308809352),(1294,1094501167718318230),(1297,15638143161),(1300,118761685475478),(1301,109412682432649),(1304,86871619870750),(1310,102266259095598),(1312,102266795712559),(1314,1035926881885814886),(1315,109415276823400480261374059),(1316,8966144560948835467414),(1320,65894279435247594815783057),(1321,128656685785135),(1322,109412398870107956040917039),(1324,113261912113215),(1328,1860053724233056318),(1330,7342747322146615590235144696201323),(1334,222109000056931)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7dc07fc28b01fd 0x7de1ec8037056a 0xdc0fb80ff0e59 0x95c43e41f787b2) (w 0x44417c867e841f 0x72a128c5410cb6 0x4cc2ab846f0aee 0xe8c1a7849f094a)) (q (w 0x42430589290742 0x1c0c3f1885d0c2a 0x1cbc38682510d82 0x11f40d1873d0e4e) (w 0x99c39b843306a6 0x1ccc28683f50216 0xf0c15d81ef0442 0x1ca439881f707b2))) (q (q (w 0x99c01b873b06ce 0xe041c289b48347 0xe840e1822e8443 0xd4c30a82e505ee) (w 0x8841eb831b0e6e 0x182c3118929034a 0x192c3f1885d109a 0x1434001870d1482)) (q (w 0x122c15d81ef0e66 0xd9c39d81a3147a 0x1ca439787270e7a 0x7dc01b83c30dbe) (w 0xe1ec80ff04ce 0x42a01bc2670bc1 0x16f43b140ff84ce 0x136426e87b28217)))) (q (q (q (w 0x1c8426a87228347 0x120c3d541ef8346 0x23940c841f78eca 0x239450a41918536) (w 0x99c07a414f829e 0x88613383b481eb 0xeda117c26707e5 0x99c19d425184ce)) (q (w 0x98e133833c84c3 0x25b213ac267067d 0x99c113429b84ce 0xa8613387ec844f) (w 0x2172174c2670ab1 0x99c4c742f584ce 0xc1e133864a860b 0x80218bc2670a65))) (q (q (w 0x99c116420184ce 0x76e13381da845b 0x8ca00ec2670039 0x99c1bc423384ce) (w 0xcae13389c6863f 0x1ff219bc2670959 0x99c4ca433984ce 0xcf61338a3c8677)) (q (w 0x178a19fc26711d1 0x99c16a434f84ce 0x69e13381a685ab 0x2a1a8c26709ed) (w 0x99c4f0400b84ce 0x7c613381f086ab 0x10b2061c2670185 0x99c0cb435b84ce))))) (q (q (q (q (w 0xb7e13382de832f 0x321b0c2670c79 0x99c288400d84ce 0xdc613386f086d3) (w 0x192172c26705c9 0x1754183406584ce 0xde6163826284cf 0x1c821bec03904c5)) (q (w 0x25da0d1c1a301fe 0x230c35a438186ea 0xe4e426822e870f 0xc921cac0950ee5) (w 0x187c3b043ad84aa 0xeb612b83ac8763 0x2d21d9c08b0ee5 0x1a4a1dac0e10f86))) (q (q (w 0xe5436a81070766 0xb141758772872b 0xe3405280610652 0xa4c3f380e501be) (w 0xbae3c981d70046 0x1eb41ae83b10f01 0x1ed42b082c507d2 0x2341cf82f31012)) (q (w 0x3c39c80b300c2 0x1f419281d9041e 0xeb40d1879300fe 0x3c312407f85d6) (w 0xeb403f80ab01be 0x564192407f85d6 0xeb403e80db0167 0x14c0f3832481b7)))) (q (q (q (w 0x1fc06d80ab001e 0x19bc35a82eb075a 0x3e436a81090206 0x14c055407f872a) (w 0x35606c80d50556 0xb243b080790c29 0x276c2f9834700ca 0x75402880570786)) (q (w 0xc9414882ab01d2 0x2bc0078011073e 0x1eb40d187930156 0x1f40594079875a) (w 0xeb406a807901ae 0x2b43e1806080f3 0x2a41cc87728167 0x1dc07480710166))) (q (q (w 0x75c01182930fce 0x19bc35a879300f2 0x1fc1ca81090206 0x6bc0db81ea80f3) (w 0x3cc1bd81a503d2 0x15d431983010606 0x30c1a78265109a 0x298401b831f0e42)) (q (w 0x19413e830705d2 0x1e440c387b50f66 0x122c0d186eb0e9a 0x1961e3808d0e0e) (w 0x2bc3d6839f0c29 0x2341e38065075a 0x33439c87810a06 0xf43b080cb00c6)))))) (q (q (q (q (q (w 0x1ad4087866f052e 0x1b5407e802f017e 0x68c03f80b700f2 0xe1c36a4065872a) (w 0x1943498107021a 0x1540744065872a 0x3d42a782e880ab 0x1fe03b80ac80f3)) (q (w 0x80206ac86b0609 0xde41cb40d782e2 0xbcc176896281b3 0x3ce18c834a81b7) (w 0xc5a07ac61b05e9 0xf2c05c41598c22 0x6de0bc82e68173 0xf020f3c5b70609))) (q (q (w 0x5dc44141e98626 0x7ae2ff831682ef 0x13ec2348a611331 0xbae2e4830685cf) (w 0x20620c0c18104dd 0xcc38642f38912 0x14145304301811a 0x130c19d4319811a)) (q (w 0xbb42f9431f89f2 0xc1a176c3470692 0x7ac22a432588f2 0xd7604380fc83d7) (w 0xba21bcc0ff0065 0x79410043879362 0x11ec183420189ba 0xa7e14f8704872b)))) (q (q (q (w 0x24ba1cbc0390a59 0xbee05580af05f6 0x9d21d6c0c501bd 0x14b43b243b18072) (w 0x143c48b86968767 0xd421dbc6b9021a 0x41c34643bb86a6 0x262436c43c18d9e)) (q (w 0xf2e36886c50da6 0xf5e34b84f90d25 0x1e2c1ecc17d08c1 0xb84171849e87b7) (w 0x3ac14f807885c3 0x1044ab884680f3 0xca171c705053f 0xb8c52c43df843e))) (q (q (w 0xcc37942e3843e 0x23410f829d05c6 0xb8c07f830085c7 0xf8607f870285c7) (w 0x24a075c2e301d6 0x95c1554093882a 0x13ec25342e383b2 0x33c06485250a1e)) (q (w 0x33e27a82b504e2 0x40c34789170a49 0xf9615a86b1021a 0xa2c1f284fb076d) (w 0x33e15a84f5019e 0xdf2134c33504d1 0xa7417942b58916 0xdf624583b085e7))))) (q (q (q (q (w 0xb7a1d8c47b1135 0x14140a742df89ae 0xc76244831c829f 0xc7a11dc2690475) (w 0x47c0ca426989aa 0x2e627e80b8832b 0xec218fc17d0379 0xa7418e43b189ae)) (q (w 0xb9e23c82e6863b 0xb92006c4790019 0x11f41b442e588fe 0x6560e7819486d3) (w 0xbda0e4c47d0391 0x142439341cf88fe 0x33452442f78e92 0xf9613d846a876f))) (q (q (w 0xa821f3c4771235 0x27b21f4c4d9048a 0x7f425f43f382f2 0x23843c243fd86ee) (w 0xece3b287b10766 0x13c2202c0ef04c1 0xbd43ec82a10fa2 0x1b3c37d86d68817)) (q (w 0x106604582ee881b 0x1b5a080c7df0201 0x22c03a426d84da 0x1b2427e86d880eb) (w 0x117c0498464883b 0xe8c09d82ce8127 0x121406b413b8742 0xb3e49b872481af)))) (q (q (q (w 0x109e34b84ff0cfd 0x10a635084ff0d71 0x1e1a0c8c1e50321 0xc0c130442d88f6) (w 0x91407f869e885f 0xffc0e344358cea 0xdb41d383988873 0x114e1b68996889b)) (q (w 0x212222ac17105e5 0xa1c225445983fa 0xc8614383208897 0x1a5a22dc0bd04a1) (w 0x7a2232c68709fa 0x882235c06d00d2 0xd243524405880a 0x1aa441e848e88e7))) (q (q (w 0x11d627c84fd0d6a 0x1a9a192c4fb0649 0xe8430a4477900a 0x25c41704493879a) (w 0x11f40d283a30876 0xb861bb86a6834b 0x7d426984530d4d 0x7d617084b7097e)) (q (w 0xb861a6835308e5 0xbf617e81690885 0x11ce1e189e71269 0x126e1a68a650009) (w 0x1a7424d83550655 0x9dc2ad86a102e2 0x11a435b84731246 0x29843198325109a))))))) (q (q (q (q (q (q (w 0x11e427d83170bfe 0x113c22882ff02d6 0x11a423c83170bfe 0x139a24dc3f509f6) (w 0x7040df8041007e 0x1276530860b094a 0x1274002803f05c1 0xb1c09681370d3a)) (q (w 0xbd4494824f0842 0x11ec07f869f07ea 0x10a2170c6b70866 0xffc35782e108ea) (w 0x7d4352849b0d62 0x1aa4247842885c3 0x1174010447589fa 0x10a427e86a908ea))) (q (q (w 0x274437d402183ea 0x4cc2da853708de 0x24a41d189b9093e 0xda4249860b0c46) (w 0x10cc0108a6105ea 0x1a6c35583ff0d5e 0x7d41fa86b70d46 0xd4c23e80ff0d3e)) (q (w 0xbfc23b402185c2 0x17fc1e18935089e 0x1ac427d83170392 0x1adc170847d0042) (w 0x8635c81f507ea 0x4ce04683790d41 0x25c1bb88170739 0x135c1c186a70d5e)))) (q (q (q (w 0x1acc35b81330042 0x1abc4b786a48043 0x79a04bc47b08fa 0x27644d941f586c6) (w 0x79c30586230406 0xd8c530833f04d2 0x240458399012e 0xe841d183f107da)) (q (w 0x1ae412e86b309f2 0x1354351869b1402 0xe7c35b80210d6a 0x28040a98032812f) (w 0xce04b808d0d42 0x1ac449a831308e5 0x11f423c82090d4a 0x1ae401986b70d66))) (q (q (w 0x274204bc0210d6a 0x124c240892b0c82 0x182c12083530c2a 0x188c277843b0c66) (w 0x125c134415394c2 0x13e453085d9045e 0x34409e41e789aa 0x128c00282e30262)) (q (w 0x9dc13d818b0d42 0x24ac4e88519030e 0x79c49a83cd0902 0x188c31984ef0876) (w 0x298421a82410c16 0x1acc27c80970536 0x3fc34f86b904ba 0x1ad426a80330266))))) (q (q (q (q (w 0x1a6c35586b70042 0xd453640058d46 0x860b8819b05e6 0x159401a831d07f5) (w 0x70c0e2853d023a 0x860b88a550042 0x13643ca8095076d 0xce00484dd0346)) (q (w 0x1e5422983770595 0x68c1ff800909b2 0xd610f882f09ba 0x170c2e8891908e1) (w 0xddc1ce82c704ea 0xc0c0178527012a 0x20bc40f87dd0ec6 0x1ea400484dd0346))) (q (q (w 0xcc27284d9006a 0x1b5c019c21f0a3e 0xa4c095403589b2 0x3fc12440978522) (w 0xc411a89308267 0x4cc04683e101a6 0x1a82018c00906f2 0xc4004837912b6)) (q (w 0x106a018c3e1011a 0x191a099c47f02b2 0x25ac0dd413d8192 0xba20acc15102fa) (w 0x61e03282d309aa 0x1940cdc373046d 0x80e13e833e8347 0x8d626a84c305cd)))) (q (q (q (w 0x11f4346896f0d05 0x256c342423788f6 0x12140b8800a8493 0xe429686908017) (w 0x24940f482ff0d06 0x109c18385c9018e 0x77c010425d86e6 0x2c2ba85ff03ca)) (q (w 0x2e24282e9062e 0x1a0a010c7eb00c9 0x14a40a182ff072e 0x172430d84af07ea) (w 0x19ec23f830705ea 0x15fc12c82aa8287 0x31c07141df81fe 0x134210dc21b05c3))) (q (q (w 0x86e10d82e78616 0x86e10d829105cd 0x19ec006825d0d1d 0x4f40ea83b9084e) (w 0x136410882ab101a 0x1a542698643099e 0xf0c1e984090d22 0x212c33e84c10436)) (q (w 0x256c33b869701fe 0x86e1b588908423 0x1be212ec68b06e6 0x89a173c06b06ea) (w 0x1a0c040823f08fa 0x1ec0f48891043a 0xf5434580c706ea 0x36c30a868280f7)))))) (q (q (q (q (q (w 0xb9c03d40db873e 0x1941e9867f03ca 0x1ee33e869509b2 0x9c40ee81f5134d) (w 0x36c03d82370192 0xf5c261800d0d1e 0x1a5c425825d00ca 0x19f434a84d90d22)) (q (w 0x1a2c4ed83c301fe 0x24ac1aa407b87aa 0x13c41f883ed0742 0x188c2ec84c30536) (w 0x50a06dca610c66 0x168c141825b03ca 0xcec347818f0aaa 0x1a2433c800d067e))) (q (q (w 0x3fc33e84d901a6 0xf3409941438986 0x75433d814307de 0x8fc12182ab0382) (w 0x212c340867901b6 0x19f426c86910d2e 0x4ce1eb806501fe 0x1a0c01f83131259)) (q (w 0x11f433d868f0d1a 0x50e23f847908f6 0x1a5403d830b0265 0x50c108895b0cee) (w 0x86a03dc1ff0d22 0xdcc185813387aa 0x1814215418f8d16 0x36c205861b03c2)))) (q (q (q (w 0x1941eb84c305ea 0x8fc0ad8167031e 0x77c26c81d90556 0x1a440a1807b0d2a) (w 0x212c33e86810cf2 0x256c33b869701fe 0x4cc0cd407b8422 0x2372099c27706e6)) (q (w 0xd6c19f84b1016e 0x4cc03284c303ca 0xba417a85470c36 0x1a5426c86910286) (w 0x9dc145867f084e 0x19f4345821100f6 0x1ee34b80ff1096 0x1ee03d88c70c1d))) (q (q (w 0x1ee03d88c70b5d 0x2242e4839f01b1 0x1a441a98033060e 0x1c433d86830916) (w 0x3e4017803b007a 0x219c04a856d01fa 0x19f433a85af078e 0x1ec34380ff1096)) (q (w 0x19f426c869481b3 0x237c15a40f981fe 0xd8c2e4839f0102 0xdc183861500f2) (w 0x19f401c835301f2 0x14f207cc67701fe 0x4e41a78225040e 0x7140c4816f022e))))) (q (q (q (q (w 0x1a3404181f1063a 0x1e4040808512ee 0x162c34486810cf2 0xec434a408385d2) (w 0x1a3409b834b058e 0xbfc041802f125a 0x24a41b185d50442 0x19f417a8037060e)) (q (w 0x1a1c05e80ff1096 0x212c07c868300f6 0x1ec34380bd01fe 0x1a5426c86910cee) (w 0x3644ad80ff0cfa 0x3e614c80648107 0x8c208bc0bd06b6 0x1a3420581cb0866))) (q (q (w 0x5842a88a070aee 0x19e40a6816702b6 0x1364530860b0d12 0x8fc33d80ff0cfa) (w 0x4cc4c189f48267 0x8fc45c80db00ca 0x9dc13d82790556 0xf1401b8363022e)) (q (w 0x19ec0ea86910d2e 0x96c02586810cf2 0xc144ad8677017a 0x136403d86870a16) (w 0x212c33e80d90d2a 0xf1434b404b81fe 0x1a1c285804b0106 0x424338404b80f6)))) (q (q (q (w 0x12fc03240838dae 0x4ce50e8064822f 0xcea0a1c3030809 0x91a0b0c3c908da) (w 0xe1a0c4c2cb099a 0x80426e81e50352 0x221c032418f853a 0x6a61b980648337)) (q (w 0x1920e5c1f300c9 0x12dc03241df8972 0x7d625d806483e7 0x133a108c3ff00c9) (w 0x7f4032421b8952 0x8861b6806483fb 0x100a118c37700c9 0x26dc03242378952))) (q (q (w 0x9761658064848f 0x192138c55f00c9 0x27c403242838f72 0xad624780648533) (w 0x192165c30900c9 0x260403242e786fe 0xc2625489a48607 0x192185c64d00c9)) (q (w 0x12a42ef434b8e02 0xdae25485ec869f 0x1921b6ca4900c9 0xb3403241ed83da) (w 0x65e2548196859b 0x15821b0c4a906c1 0x71c03243738952 0x7be25481ee838f)))))))) (q (q (q (q (q (q (q (w 0x192001c00300c9 0x634032424d849a 0x2e605c8064831b 0x192085c4a90215) (w 0x12a42074377940e 0xb2625482c886ff 0x192169c4a905a5 0x8e4032438390fe)) (q (w 0xe1e1fe80648473 0x1921cbc44b00c9 0x10e403243218642 0xee622c8064876f) (w 0x1921e3c45300c9 0x113403243c992ba 0x566254815887a7 0x1920c3c4a9030d))) (q (q (w 0x10b416240658312 0xa34049830f04a6 0x121400e4093854e 0x40c4d141898a5e) (w 0x1afc0ba867c84a7 0x5d634f8103021a 0x80a187c2b90c69 0x1c8c392820387a2)) (q (w 0x1a7c38d81750e1a 0x1c920bac0090602 0xa2c07243d789f2 0xea41ea8a0d064e) (w 0x5d406487190fbe 0x1c92072c00913aa 0x79c2774175878a 0x1c7c0ba87250dce)))) (q (q (q (w 0x1c8c180871b073e 0x7bc530862303de 0x39438a83010e36 0x8f2072c6bf07ae) (w 0x13bc0ab827b04f2 0x1c5c373829b067e 0x1c8c38d839f0dba 0x188c083872503de)) (q (w 0xf0c0bac1ef14c2 0x1afc1eb83010e36 0x5d20f3c0e50e1a 0x6e20bac71b0602) (w 0x46c41c81e308d2 0x16d42d885930496 0x41c38f83390876 0xf3c1e684ef02ae))) (q (q (w 0x5d439286e70536 0xe7c38786dd0e2e 0x298431986230e46 0x1c6c0f782f50c36) (w 0x1c3435f83d70602 0xec0df40e581ca 0x2208dc14103a6 0x94c34f41578fbe)) (q (w 0xafc1c682fa82eb 0x55e0ab80b483a7 0x1f44b241e38e32 0x17c01281e303df) (w 0x5d202dc17500b6 0x1c640ab805f80ee 0xa444b24157865a 0x2d43e1805503c7))))) (q (q (q (q (w 0x1640f781750e32 0x1560ba805b02ae 0x17c1da80690155 0x16e0ba871902ae) (w 0x5d403081e301bd 0x20b407c830480bf 0x1c6c392830101ca 0xb3c1de87150d7e)) (q (w 0x21f413b80dd0e1a 0x1a402f804f0556 0x5d4422841900da 0x15405580b500b6) (w 0x3a2027c17500ee 0x95c4b289c50166 0x28c0ba871904aa 0x1bc0fa4055814e))) (q (q (w 0x2484011805480b7 0x248202ac04f02ea 0x17e02781750046 0x2714051c06901bd) (w 0x17c04f817504ae 0x5d402a807f009e 0x5d403b80de809f 0x51202ac175138a)) (q (w 0x1c44e282ab0152 0x3c0ba805500d2 0x136027804d00a2 0x13c00789c502e9) (w 0x134073817480ab 0xaac02980a280bf 0x5d402a80a1013a 0xe64389407f809e)))) (q (q (q (w 0x1fc02f81e700e2 0x17e02a817501be 0xca4162838b00b5 0x1c6449081d700ba) (w 0x2bc0e983aa813b 0x37c38c8071013a 0xc8c1a3409d82ea 0xc1e982c51022)) (q (w 0x154026805f013a 0x4438c817513b6 0xbea026c07f009e 0x13401280231242) (w 0x13603f81750e32 0x1f405289650555 0x2484155405f82ea 0x134074802300a6))) (q (q (w 0x5d4027805500be 0x7740fa404d9382 0x136026899e809f 0x8ba02ac21102a1) (w 0x81429c405f869a 0x63c03c407f844a 0x6ba03cc4dd08fe 0x4e429e812f038a)) (q (w 0x6b204ec47f01e2 0x97c10382850316 0xfe408984ae813f 0x27c0c281a702da) (w 0x4d429d85e70b4a 0x8ac05d80ef026e 0x15d40f28079044e 0x186c17485470b16)))))) (q (q (q (q (q (w 0x141426e847f05ea 0x28644484ae813f 0x179c103820b0356 0x5b40b7853b013a) (w 0x3b406b835b0402 0x162c30d809f010a 0x11fc17482f50aea 0x2160f2850509ba)) (q (w 0x27e1fa84c10695 0x840e3806b06d9 0x13e260804e8043 0x286c01682b90c25) (w 0x2fc0df8195002e 0x5e0ea803b0236 0xb623c80d51245 0x4a4091812710d9))) (q (q (w 0x29605f84908147 0x117a053c34b10d9 0x2ee20a84110626 0x3561c180730619) (w 0x744a584891489 0x49c09184110252 0x73a06bc0ff0826 0x21b206ec5b513a2)) (q (w 0x13f4186877906ea 0x11e41ed40e5822a 0x35e20a841101ae 0x1de41e288c90531) (w 0x18cc3ca84170822 0x48c43980d714c2 0x29a073c129024e 0x21cc20b84111192)))) (q (q (q (w 0x1e5409481270246 0x29e06b8a610c66 0x3241df8a4704e5 0xf0c1e886ad0516) (w 0x35c18285fd014e 0x49c091887308d2 0x16d2053c0e70252 0x411783650746)) (q (w 0xd8c00c834d03e6 0xf1445b84710692 0x105c208877907ce 0x1d1437284070582) (w 0x4a4093812310e6 0x69406e4001805e 0x2ec3ac83530926 0xec416380070002))) (q (q (w 0x10cc09b81c31372 0xbfc522831d05e6 0x117c00e809102d6 0x29c3c583d908c2) (w 0x188c2ba89290ba2 0xbd418285d90c16 0x101c2088a6105d2 0x1c643a286e5082a)) (q (w 0x49c091887301fe 0x1e3c3ca80d70252 0x49c091887301ca 0x13643ca40018252) (w 0x200cc0ff0e32 0x12ba000c01906f2 0x79441483f706d6 0x186c398871901aa))))) (q (q (q (q (w 0x642ae847905ea 0x49c0008a190f1e 0x246091812901fe 0x20e421d83e50231) (w 0x101c3ca834f0392 0x18cc2ae87450dca 0x250450c83bb02aa 0x182c05180910eb2)) (q (w 0x6439884790632 0x11a407f800101aa 0x4a4093812310e6 0x90c09d40918f1e) (w 0x9a4311863309e2 0x24c0ed84330672 0xb0c15e89fd1052 0x1c643a286e50826))) (q (q (w 0x2864398878f0032 0x3541a787950aba 0x1de41e280ff0002 0xb04048878b133a) (w 0x49c09188730822 0x4a4093886d0252 0x54c14d40918246 0x1c643a286e5080e)) (q (w 0x157450c801910e6 0x1e540918129024e 0x3fc00080d5069e 0x1e3c048875908fa) (w 0x13b44d989408127 0x1c643a286e50482 0x2864439855d0926 0x27640918129024e)))) (q (q (q (w 0x11f418c860b0c46 0x406a834f0e62 0x2443ac835301fe 0x24c1d1878f0032) (w 0x273c3c340938f2a 0x162c04986fb0356 0x11f418c82e90c46 0x1e541a780910eb2)) (q (w 0x1cc450c855d01aa 0x4a43c780190002 0x104c09381230822 0x19ca000c0ff0e32) (w 0x199432a866b0016 0x202a005c65b0cba 0x660008391074e 0x1f7a048c0010589))) (q (q (w 0x447e40938002 0x29e000825c8147 0x1f0a05dc0010255 0x44ed40d58002) (w 0x376000852281af 0x2242072c0010be5 0x41b640e78002 0x3c60008a0c81db)) (q (w 0x2ca089c0010319 0x417640b38002 0x4660008810822b 0x19204bc001012d) (w 0x408040658002 0x600080208203 0x1b22010c3af06bd 0x21dc1e18021087e))))))) (q (q (q (q (q (q (w 0xe040044021912a 0x2004367411b88d6 0x1144218843307ea 0x1b6436982b70796) (w 0x17f4530860b0da2 0x1c1444c8525060a 0x4144a6855b02d6 0x44a082c26b0dfa)) (q (w 0xa3c064818b046a 0xd7c3ff8699023a 0x72421d843d07a2 0x1c1435d832b06a2) (w 0x1b4436c86c30d96 0x4140ff81210a4a 0x32609f86d30d8a 0xcf40c4817103d5))) (q (q (w 0x111417b82b3055e 0x1a8a082c727011a 0x173c3a041138206 0x48e06b82e0823b) (w 0xac4159850511e9 0x122c175837c824f 0xac4157845a8253 0xabc15681288257)) (q (w 0x4ae285812a8253 0x4ac12880f70d85 0x238a07bc2b1055e 0x1d2c23f82b3055a) (w 0x13e42618336825f 0xad209ac2b10566 0x13f43a487430626 0x84209cc4fb09f2)))) (q (q (q (w 0xb5c0fc874f026a 0x113c3a3874912de 0xc5c49485ff025e 0xa7415982af05ea) (w 0x1d4409c874b08fe 0x4ee26c874e8273 0x4e637a87410272 0x1b0c13a883704a1)) (q (w 0xc1c09485c70baa 0xab427e8129862e 0x1d0c3a882b1055e 0xf1c053413f88fe) (w 0x4bc3a487470422 0x17142e48929064a 0x1d4409a81a90f76 0xabc156813f0e9e))) (q (q (w 0x4ec3a5847f053a 0x1bd409c873f0e82 0x1d0c2858128814f 0x11fc15882af055a) (w 0x1d1c2f7812e8253 0xab409480010422 0x1d2c37a829d055e 0x4ec08287490e4e)) (q (w 0x141407a4129814e 0x4ec09480f5824e 0x1d2c37a847f053a 0x3d2094c0a70e4e) (w 0x1d2c37a847f053a 0x1d0209ac0a70e4e 0x8441ee41298252 0x1fe416a87508273))))) (q (q (q (q (w 0x1d0409c8747025e 0x4ec08281350e92 0x29c39381290e7e 0x1d2c10f86f508fe) (w 0x8e406b8112814f 0x99c09541058596 0x4143a181138a16 0x41619a80eb0e4e)) (q (w 0x4141dc80691451 0x29c3a5874708f6 0x4a62008386820b 0xc1c3a185d50255) (w 0x4a439382f70002 0x11ec08281298802 0xcd4075874b0e8e 0x1d1c23d8128820b))) (q (q (w 0x4a619a80eb0e96 0x1c40fa888d1139 0x29c0be83b903fa 0x4be084865c8257) (w 0xe74168809112a6 0x8c409480a700d2 0x1d0c502823103d2 0x3ac09587270226)) (q (w 0x1d2c3a3847b066a 0x3da082c1050252 0x142c18385d5012a 0x219c393893b0e86) (w 0x29c08286c30082 0x3ac3a5874708f6 0x6d207bc741066a 0x41616982c90626)))) (q (q (q (w 0xbd4494824f0e9d 0x29c15982ad020a 0xcd4075874b08f6 0x41407a8726820b) (w 0xcd407580f7046e 0x3ae3a5874708f6 0xab43a785ef049d 0x1d2c3a382b3055e)) (q (w 0x1d42075c0eb0e7e 0x43a040f589f2 0x154393850b0e86 0x33a000c0a70422) (w 0x3d400082f703fa 0xf7c393400181d6 0x25dc3a0408d811a 0x8c43a040cf80d6))) (q (q (w 0x3d4067811681eb 0x187407581270422 0x11f439f84790e92 0x1d2c0468001060e) (w 0x11f408e873e819f 0x15425981dd1092 0xac4159861d01d6 0x418384790e92)) (q (w 0x33c393874b011a 0x41c3614001814e 0x37400c80950d02 0x66075874112de) (w 0x10401f812f0d85 0x1cfa00cc0a70032 0xabc15680190f76 0x4ec00085c90e96)))))) (q (q (q (q (q (w 0x25bc06a885a8003 0x407f870e8033 0xdcc47d82c88003 0x1a5c04580e680ab) (w 0xdcc0fd8375020e 0xb4c16480550622 0x22f436c405589f2 0xb2427c837300aa)) (q (w 0x13e402a86d9012a 0x23442cf86be80ab 0x1354530862301fe 0x1be2046c6d70cee) (w 0xfca053c399070a 0x43435c40cf823e 0xd9c060888481bb 0x3ae08386d88183))) (q (q (w 0x1b4a060c0dd0182 0x40c36940dd8212 0x33406380f58d66 0x3de44e81f4819b) (w 0x1ac4b380e70779 0x1ce3b88073019a 0x39e12b82550b75 0x68403a807701e9)) (q (w 0x1dc41ba8073019a 0x1cc463877080e7 0x43c4bd866c80e7 0x21ec05f80870d66) (w 0xa341db82d880eb 0xb1c2e4823a819b 0x3341ce83b7060e 0x67c038877f0266)))) (q (q (q (w 0x336018875f00e6 0x4161ad827d0f61 0x7414b810f0cd9 0xcc06681050682) (w 0x21c07e802f0ee2 0x1acc0658737016e 0x3fc38f887b017e 0x802019c03100ea)) (q (w 0x256c3b8407582d6 0x3da043c0330b66 0xbbc05a806d00d6 0x2d60908077001e) (w 0x7a066c3c50f61 0x9ec12181c108aa 0xcec0ff82ab0aea 0x190c17482650542))) (q (q (w 0x1f2400e84c1113a 0x25dc3eb81f50f3a 0xc072873700de 0x1ba44e583ad01be) (w 0x15bc3d784570e3e 0xc6c49e83d301fe 0x1ec4039877f019a 0x24c084866d004a)) (q (w 0x1dc4118808b0732 0x1acc083869100ee 0xc404386d30206 0x25c07380b4803f) (w 0x19b4359801f0526 0x41c08481030d22 0x1f4a00fc0870da6 0x8c400f839f0f9a))))) (q (q (q (q (w 0xc40d6401f8ee2 0x2d601881b080e7 0x892066c0310451 0xc414d40e78062) (w 0x3f6018822681ef 0xa82082c03114c1 0xc430a41138062 0x47601882e8822f)) (q (w 0xc12093c03105e9 0xc418341298062 0x4be01883168257 0x26ca099c0010b61) (w 0xc400e41358002 0x4ee0188232803b 0xcfa00dc0310035 0xc41a8413f8062))) (q (q (w 0x5460188196828b 0xd820a9c03105bd 0xc400641558062 0x55e0188368801b) (w 0x2220b6c03106e1 0xc417240898062 0xde018803682e3 0xe520bac03104d1)) (q (w 0xc41f4418b8062 0x5860188160831b 0x36e000803101b5 0x80a0c3c031030d) (w 0xc4016418f8062 0x1fe018807e805b 0x27600080310139 0x600080310109)))) (q (q (q (w 0x232005c0310015 0x13c07e40318062 0x120c217404f8226 0x23626b86fa810b) (w 0x54207ec4990819 0xd340a2415189aa 0x19b40058652828b 0x13ac3fb852a8017)) (q (w 0x65e08486d30da2 0x67e26b84370365 0x68607680c70a1d 0x3a407088cd00b5) (w 0xca408a41a580ee 0x19cc01281a50006 0xe64048850f0212 0xf4c36c8231127a))) (q (q (w 0x69e0d080eb0d2e 0x17d40b585750169 0xfd4200842508c6 0x7409b82470912) (w 0xcbc4bb87d70f46 0x1c9428f80030646 0x19cc01280ff034a 0x244163850f0212)) (q (w 0x1b64118893d073a 0xbc075869707a6 0x272a05ac1a1034e 0x45c00083c31082) (w 0x40c02a86ef0f2e 0x6860848673004a 0xd4c0d0804904c5 0x1b6401c850f0f62))))))))) (q (q (q (q (q (q (q (w 0x154245812f0b8e 0x6f2024c7b709aa 0x1cf401780ef00ea 0x11f4163815904c6) (w 0x25c4e540758f62 0x41c34b8059001e 0x1b640848673004a 0x1c407040598a1e)) (q (w 0xe7c08b83c300ee 0x75403a839d0736 0xd4c0128049003a 0x1ec423e812f0b8e) (w 0x42433981070d2e 0x135402a850f0db2 0x2102024c0b50f6e 0x272c070827702be))) (q (q (w 0xf541d9407580ee 0x1c94012802f00ea 0x1edc0c3854701fe 0xca402c402f83ee) (w 0x424339802500ba 0x143c017850f0db2 0x42433981070d2e 0x1240fb812f0b8e)) (q (w 0x1d9436c80ff0e4a 0x2d43db84d500aa 0x128c2248072805f 0x741a9803904c2) (w 0xbc0e081d50f62 0x4bc2ba860b0b8e 0x7dc3d58187020a 0x19cc02a87650092)))) (q (q (q (w 0x1b6407f87250212 0xbe05a87b709aa 0x2ac07480510229 0xa4412a807d015e) (w 0x1260ec81d710e6 0x37c02cc0a91451 0x3c03b80970556 0xafc08c804900c2)) (q (w 0x41c34b850f004a 0xbc36c81090ce6 0x241c1b78090804b 0x1a5c049839900ce) (w 0x19ca012c02501d6 0x9636c80250212 0x2041d885430199 0x135c14183c9058e))) (q (q (w 0x136408b8690805f 0xf14232804d0d2a 0xc0a024c6970d0e 0x12341aa405d8422) (w 0x13cc27883f107da 0x1604426886b0c46 0x1ce0d585890b06 0x83402e80db0986)) (q (w 0x109c14882ab047e 0x16bc096814b0cfe 0x19e440f81bf063e 0x48407f804d09b2) (w 0x1a5434b869103fe 0x10401f860e80eb 0x38a03ac68300ea 0x8241e18021017e))))) (q (q (q (q (w 0x1242010c3a5000a 0x24636c8673002e 0x19c43b1857b0dad 0x52c02e80910042) (w 0x95423e80ff0242 0x74152820d042a 0x10432f402188fe 0xa7c32f405d8076)) (q (w 0x24423e866c8123 0x46605280b58222 0x464357801701f5 0xec086809b090e) (w 0xa7c3104017816a 0x2d400b80a50136 0x6fc01f8876802f 0x84369403b83aa))) (q (q (w 0x2ec42782ab112a 0xfc04d8141032a 0x1b4a010c1d510ee 0xec01083c108f6) (w 0x26c00b860f0b5e 0x5e0838111021a 0x21a010c0b10039 0x5c010801d08fe)) (q (w 0xbe41248017820e 0xee23e86908043 0x424336847d0cbd 0x19b2043c02110ee) (w 0xfac10d409b81ba 0x1ac032821d00d2 0x1f412a817300da 0x1ca032c60f0522)))) (q (q (q (w 0x19cc29385210612 0x66c04c80de80d3 0x4b403b8069076e 0xaac32d81bb047e) (w 0xa4c0e6817702f2 0x11e433580ff009a 0x424041847b0cd2 0x183c04d847f003a)) (q (w 0x95c2e640698042 0x1942e6406b84aa 0xc2c17e844080cb 0xd0a036c3770422) (w 0x12bc43783f513f6 0x16642ca861b0c66 0x1b418481e5030a 0x5ac32d827700ee))) (q (q (w 0x5044f2858d0556 0x1ac032812103a2 0x19a4041867300d2 0x149c29081090cd6) (w 0x21c30780ff009a 0x11fc00e847908f6 0x1b1a032c0210136 0xd7c104839f12de)) (q (w 0x1b3c36b86d90236 0x11ec0328895059a 0x8601080870136 0x11fc23e80910039) (w 0x19601084e70cda 0x74352804106b9 0x43c359847f08fa 0x8427385db00ca)))))) (q (q (q (q (q (w 0x10605b80368043 0x3aa032c3c502e9 0x134122801701ee 0xb9c126406981fe) (w 0x4ec37c80a70782 0x13c0ee89a70102 0x162c02681a903ea 0x324360404f823a)) (q (w 0xd7c4dd81a3009e 0x13041e083c30a2a 0x6340ab81170a8e 0x1b1401a8017023a) (w 0x13413682451462 0x13e08386d90da6 0xc5420e81fd0279 0x28c403485af009e))) (q (q (w 0x13e07f810704da 0x256c50089350111 0x41c01a804f021a 0x1aa2034c0ff009a) (w 0x3041b384fd0712 0x13c08688c700d2 0x176c04a897a809f 0x7a2034c04f0b5e)) (q (w 0x149420e8375018e 0x25dc018823080d7 0x1ac36981530782 0x9140838a31002e) (w 0x13c034895b04da 0x1b4a018c0ff009a 0x4b4418406d82a6 0x162c21883c1019a)))) (q (q (q (w 0x1ac08e816d00da 0xd400b80310102 0x9b412281071462 0x134027806912b6) (w 0x5bc04e401781fe 0xd6c100857504f2 0x11fc0008079023a 0xc607f804d09ba)) (q (w 0x4018827b06b5 0x607f804d08fe 0xc607f88b90fcd 0x122434781390d19) (w 0x1a32027c01d0312 0x1a440df847b0282 0xec341804f007e 0x9dc34b80f90252))) (q (q (w 0x21f4155867f0ada 0x1a634380ff03b2 0x3bc3f0837b006d 0xd4c1ab800707c6) (w 0x7c40cf83f107de 0x4dc21981710846 0x49c49481050c46 0x1312003c47f09b2)) (q (w 0x1a3c1878697028a 0x1a4407f813912de 0x119c138868e80d7 0x14b4251808505fe) (w 0x1ac341803906a6 0x182c2e480070d1a 0x1a1c34481050256 0x75400e847f0382))))) (q (q (q (q (w 0x27d414886910556 0x13434a84d900d2 0xc403d867701fe 0x119400b85af0c1e) (w 0x119201cc01700f6 0x1a0a034c01700f6 0x13e07f803b009e 0x1ae10b820d03e9)) (q (w 0x13c307804b0cfd 0x70c03f406d802e 0x1a3409b8007011a 0x5340b3815b1062) (w 0x1ec34386790d12 0x102003c23f09b2 0x1ac109804186c6 0x96c00f800704b2))) (q (q (w 0x474311858b00da 0x19dc00e804f020a 0x3fc026869509b2 0x1a5c1e280690072) (w 0x1e00b807b0d0e 0x1d40ef841f01e5 0x56c12c8217041a 0x1c0ea803f037e)) (q (w 0x5c03d80ff066a 0x38a003c0390c1e 0x7e10a806b0082 0x19c01b80b714a1) (w 0x7d201bc3630442 0xdc4d389b50bf2 0x27d40b3815b06ee 0x17540a1868f003e)))) (q (q (q (w 0x4ac1cf83f10b92 0x1a0c001803b0092 0x1a5426c8677000e 0x16bc01880ff009a) (w 0xf1403480390c1e 0x5c03d86870d2e 0x13c4d68682800f 0x27d4025815b0076)) (q (w 0xa2c14882a30cfe 0xc400b8039000e 0x53a003c60f0b5e 0x1a5c05e81e5078a) (w 0x7e13b828b0cfe 0x1a44346847b0095 0xde00b860f1062 0xdc341803b0095))) (q (q (w 0xc44fa815b02ce 0xde00b860f0b5e 0xe8404681330371 0x186c23781e10746) (w 0x36c0b080f70c46 0x11fc082812700ca 0x34347817d003a 0x1a4434b83c50986)) (q (w 0x8fc01b81990ab6 0xb2426c86790d12 0x19dc34a8007003e 0x3fc026807b0d0e) (w 0x16bc01889f5029a 0x764155860f002e 0x7c307803113ea 0x16bc33b8695000e))))))) (q (q (q (q (q (q (w 0x13400b807b0d0e 0x1d4347401f81fe 0x754025803b08f2 0x19e43448001003a) (w 0xb242d780d30c1e 0x1a1c05e801f000e 0x1a4400b867700f6 0x52400f4001802e)) (q (w 0x62d780010332 0x5c4ad80d90bb5 0x64400240018002 0x3c12b8418800f) (w 0x164059400f8002 0x2ec01189cb01be 0xaac12a808b00ee 0x3c04b800f0002))) (q (q (w 0xdfc08a8002802f 0x272c06f806f043a 0x14402980570246 0x22c20c80af0022) (w 0x405d825500fa 0x25c00b81d7001e 0x40c4a6400f801e 0xfc0db40118262)) (q (w 0x40c0078004802f 0x11fc00b801c803f 0x5e3698877112a 0xb43688933019d) (w 0x128418a827d031e 0x8e34c83d11292 0x54c364839f005d 0x1072017c4ff0172)))) (q (q (q (w 0x47421080fd013e 0x16042c587f90c46 0x9bc0ee80e70b0e 0x10cc01786c102f6) (w 0xd44dd86cf026e 0x9fc09f40318dae 0xde1e8805501b6 0x130413e81ed0d81)) (q (w 0x131c292800d005a 0x8c00e80370062 0x8fc369850f07a2 0x13401a86990d76) (w 0x75c15586d701fe 0xb8c008801f002e 0xba006c00f0002 0xb449986cf026e))) (q (q (w 0xf4401b827d09fe 0x23444f140118d76 0x118436840178dae 0x1b4c00b802d07ea) (w 0x3b200fc4dd03ca 0x13040fa806f0116 0x18cc364851b0352 0x8e13b81050172)) (q (w 0xf4400f82cd006a 0x67428783150942 0x3fc02682890326 0x1a6400682770002) (w 0x9ac14a401f801e 0x3600f800d001e 0x3c00681030009 0x90c1ac8134801b))))) (q (q (q (q (w 0x1b3c264801102e2 0x18cc499851d0a36 0x1b5c082802d031e 0x9f435d847f006a) (w 0x125400e401187a2 0x11fc43b86c907ea 0x7940c78007002e 0xf4401686d10dae)) (q (w 0x72003c27d006a 0xaac0e081d50022 0xf4400382cd0046 0x3fc02686c1006a) (w 0x4006825503fe 0x3c287800501ea 0x1e00780050206 0x1c21481030629))) (q (q (w 0x3441cb4007801e 0x1b3a008c055083a 0x6040b589bb05e6 0xa1c09281cb0642) (w 0x88c0504017803a 0x14f42f485670036 0x2324140824313a2 0x5c261813f01b6)) (q (w 0x49c31985750c36 0xf440088105023a 0x1b2c35d80350dae 0x96c0ff80ff009a) (w 0x11fc00281c10a1e 0xa1c15581d5003a 0x3412a800701ea 0x14081800f0002)))) (q (q (q (w 0x22c0b94007801e 0x1f412a800d8242 0x3e00384e70002 0x112008c2e109cd) (w 0x5740df8183087e 0x5e0b980ab03a2 0x5a00dc08b0001 0xa4c00d82a50516)) (q (w 0x1c27380010022 0x198c05e80c28023 0x5e01081090cb6 0x1fdc1af83930315) (w 0x20c400b86d30d9e 0x9dc26c804502d6 0x20c0df81bb06ce 0x5a41cf820f0556))) (q (q (w 0x2ac05781d102ba 0x407f804d02e6 0x5e00d800709ce 0x1c401480930731) (w 0xa9407180e90176 0x400d801704ae 0x44007800709ce 0x2ac0b182aa8023)) (q (w 0x28ac051401f84ae 0x7c05d80290202 0x38c074801b00e2 0x3c00384e70002) (w 0x41430581968047 0x118c1a3800b14a6 0x2e015832d0666 0x4fc1ad850106bd)))))) (q (q (q (q (q (w 0x1c403781f50042 0x136400580e1016e 0x2bc049889d0106 0x940bf804304ae) (w 0x7407f804d012e 0xa2c1b382770022 0x139c01182930036 0x2e000800f000e)) (q (w 0x3c2008c0c709cd 0x4c00880e10056 0x6c15281730156 0x1c27380010526) (w 0x139c00582e10016 0xbc41cd400b800e 0x35c1d4801b015a 0x2c00384e70002))) (q (q (w 0xf0c16e822e8023 0x8e02181648027 0x136408285d90026 0x3941b380830042) (w 0x2bc00b887d073e 0xaec00a825702c6 0x139c00080ff009a 0x6c008800b000e)) (q (w 0x7d415381508027 0x2ec03780cf06ce 0xd14011838f018a 0x8fc00880ff0032) (w 0x39406a839f04ae 0x111c1d486430106 0x2b4049833101be 0x2ac15284e70016)))) (q (q (q (w 0x1c007801b0026 0x45c085400f8002 0xb24010811302aa 0x441e1800f0006) (w 0x20c26c839f047e 0x2c05680ff009a 0x1c00d80130156 0x4c05582a90002)) (q (w 0x403b80010036 0x16a001c00709ce 0x210c26980078462 0x4001808f07a6) (w 0x86402882aa8017 0x18c00380ab001a 0x210c3f9800b04aa 0x1e0008003011e))) (q (q (w 0x1cec3db822d0009 0x151c06580bf123a 0x4740a886330baa 0x8441881050256) (w 0x210c3f98047028e 0x3fc02684dd00aa 0x95c11f8003000e 0x2e511839f0002)) (q (w 0x1408b810f00b9 0x231c17c8033126a 0x1543f9839f0016 0x1c07f804d09ba) (w 0x182002c0010006 0xbe4013893500be 0x4142fb85d9118e 0x7416d83411296))))) (q (q (q (w 0x2a40028297007a 0xe74221839f0126 0xaa4038893d0732 0x15442187f304ae) (w 0x3fc02684dd011e 0x160008003000e 0xd0408b835b0e51 0xaac005c01d04ee)) (q (w 0x5cc0eb8297007a 0x18c05d8033126a 0x23c3f988c705f2 0x137402a8843016e) (w 0xa5400f400f90ce 0x47c43382f900c6 0x274a008c843011e 0x44007839f00e2))) (q (q (w 0x3fc0268843000a 0x160008003000e 0xa5c01e800b0439 0x2bc006821b073e) (w 0x1bc1b78033126a 0x219c46382f900c6 0x1fcc047800504aa 0x40018843016e)) (q (w 0x15407f804d09ba 0x9000e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h16 h43 h48 h67 h69 h73 h95 h96 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u18 Z1290 18),(R (R Z2537 u81 81) u97 97),Z3808⟩,⟨Z512,Z1520,(R u63 Z2817 63),Z3926⟩,⟨(R u16 Z778 16),Z1854,(R u63 Z3135 63),Z4028⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z2148 98),Z3572,Z4130⟩⟩,⟨⟨(R u1 Z213 1),Z1342,Z2616,Z3854⟩,⟨Z599,(R u63 Z1573 63),(R Z2881 u64 64),Z3945⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),(R u63 Z3238 63),Z4047⟩,⟨Z1126,(R u48 Z2235 48),Z3601,(R Z4156 u124 124)⟩⟩,⟨⟨Z346,Z1398,Z2671,Z3880⟩,⟨Z647,(R u98 Z1740 98),Z2965,Z3965⟩,⟨Z950,Z1985,Z3333,(R Z4081 u43 43)⟩,⟨Z1182,(R (R Z2328 u111 111) u125 125),Z3680,Z1182⟩⟩,⟨⟨(R Z405 u80 80),Z1464,(R (R Z2748 u119 119) u125 125),(R Z3907 u43 43)⟩,⟨(R Z719 u80 80),(R u34 Z1800 34),Z3073,Z3993⟩,⟨(R u82 Z1007 82),(R (R Z2063 u112 112) u120 120),Z3505,Z4111⟩,⟨Z1239,(R u63 (R u48 Z2390 48) 63),Z3762,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1303 18),(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨(R u73 Z541 73),(R u96 Z1528 96),(R u63 Z2824 63),Z3932⟩,⟨(R u48 (R u16 Z786 16) 48),Z1874,(R u63 Z3139 63),(R Z4032 u124 124)⟩,⟨(R u18 Z1077 18),(R u98 Z2158 98),Z3578,Z4143⟩⟩,⟨⟨Z293,Z1366,(R (R Z2641 u119 119) u123 123),Z3861⟩,⟨Z611,(R u128 (R u96 Z1650 96) 128),Z2912,Z3951⟩,⟨(R u82 Z914 82),(R u98 Z1942 98),(R u63 Z3242 63),Z4053⟩,⟨Z1141,Z2258,Z3620,(R Z4160 u124 124)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1414,Z2710,Z3884⟩,⟨Z654,Z1752,Z2977,Z3971⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2009 u111 111) u119 119),Z3341,Z4093⟩,⟨Z1198,Z2337,Z3686,Z1198⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1473,Z2755,Z3912⟩,⟨(R Z723 u80 80),(R u34 Z1813 34),Z3085,(R Z4009 u120 120)⟩,⟨(R u82 Z1012 82),(R (R Z2088 u9 9) u43 43),Z3525,(R Z4116 u43 43)⟩,⟨(R Z1260 u9 9),(R u48 Z2440 48),Z3774,(R Z1260 u9 9)⟩⟩⟩,⟨⟨⟨Z185,(R u82 Z1323 82),(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨Z548,(R u96 Z1538 96),Z2863,(R Z3936 u120 120)⟩,⟨(R u48 (R u16 Z795 16) 48),Z1886,Z3194,Z4038⟩,⟨(R u82 Z1103 82),Z2205,Z3586,Z4147⟩⟩,⟨⟨Z308,Z1375,Z2647,Z3868⟩,⟨Z615,(R u34 (R u1 Z1668 1) 34),Z2935,Z3956⟩,⟨Z924,(R u98 Z1949 98),(R u63 Z3246 63),Z4058⟩,⟨Z1155,Z2297,Z3637,(R (R Z4164 u120 120) u126 126)⟩⟩,⟨⟨Z385,(R u96 Z1425 96),Z2722,Z3896⟩,⟨(R u73 Z663 73),Z1777,(R (R Z3013 u124 124) u126 126),Z3976⟩,⟨(R u18 Z972 18),(R u48 Z2016 48),Z3488,(R Z4101 u126 126)⟩,⟨(R u96 Z1213 96),(R u48 Z2345 48),Z3735,(R u96 Z1213 96)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R (R Z1496 u95 95) u125 125),Z2776,(R Z3916 u124 124)⟩,⟨(R u16 Z729 16),(R u98 Z1829 98),(R Z3093 u64 64),Z4017⟩,⟨Z1038,Z2096,Z3540,(R (R Z4120 u43 43) u120 120)⟩,⟨(R u73 Z1267 73),(R u48 (R u16 Z2453 16) 48),Z3789,(R u73 Z1267 73)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u82 Z1332 82),Z2594,Z3835⟩,⟨Z557,(R u63 Z1568 63),Z2872,Z3940⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1903 u69 69) u97 97),(R Z3199 u64 64),Z4043⟩,⟨(R u82 Z1113 82),(R (R Z2219 u111 111) u123 123),Z3593,(R Z4152 u126 126)⟩⟩,⟨⟨Z320,(R Z1391 u123 123),Z2656,Z3876⟩,⟨Z628,(R u98 Z1735 98),(R (R Z2960 u123 123) u125 125),(R Z3960 u126 126)⟩,⟨Z936,Z1979,Z3324,Z4062⟩,⟨Z1167,(R (R Z2323 u111 111) u125 125),Z3649,Z1167⟩⟩,⟨⟨(R Z400 u80 80),(R Z1444 u124 124),Z2733,Z3901⟩,⟨Z705,(R (R Z1794 u67 67) u97 97),(R u63 Z3025 63),(R Z3980 u126 126)⟩,⟨Z995,(R u48 Z2028 48),Z3495,Z4107⟩,⟨(R u96 Z1225 96),(R (R Z2378 u112 112) u126 126),Z3758,(R u96 Z1225 96)⟩⟩,⟨⟨(R u73 Z489 73),Z1507,(R u63 Z2808 63),Z3920⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1839 98),(R u63 Z3125 63),(R Z4023 u43 43)⟩,⟨Z1053,(R u73 Z2109 73),Z3551,Z4126⟩,⟨Z1274,Z2511,Z3800,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u18 Z1293 18),(R (R Z2538 u81 81) u97 97),Z3809⟩,⟨Z518,(R Z1521 u32 32),(R u63 Z2820 63),Z3928⟩,⟨(R u48 (R u16 Z781 16) 48),Z1866,(R u63 Z3136 63),Z4029⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z2151 98),Z3574,(R Z4131 u124 124)⟩⟩,⟨⟨Z287,Z1343,Z2619,Z3858⟩,⟨Z601,(R u96 Z1643 96),(R Z2883 u64 64),Z3947⟩,⟨(R u82 Z909 82),(R u98 Z1936 98),(R u63 Z3239 63),(R Z4048 u124 124)⟩,⟨Z1129,(R u48 Z2240 48),Z3602,(R Z4157 u126 126)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1403,(R (R Z2699 u120 120) u124 124),Z3881⟩,⟨Z648,(R u98 Z1742 98),Z2966,Z3967⟩,⟨Z952,Z1997,Z3335,Z4083⟩,⟨Z1186,Z2329,Z3682,Z1186⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1469,(R (R Z2750 u119 119) u125 125),Z3908⟩,⟨(R Z720 u80 80),(R u34 Z1802 34),Z3075,(R Z3995 u43 43)⟩,⟨(R u82 Z1008 82),Z2064,Z3506,(R Z4112 u124 124)⟩,⟨Z1242,(R u63 (R u48 Z2392 48) 63),Z3763,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1306 18),(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨(R u73 Z542 73),(R u96 Z1529 96),(R u63 Z2826 63),Z3933⟩,⟨(R u16 Z788 16),Z1877,(R u63 Z3140 63),(R Z4033 u126 126)⟩,⟨(R u18 Z1087 18),(R u98 Z2160 98),Z3579,Z4144⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1367,(R (R Z2642 u119 119) u123 123),Z3862⟩,⟨(R Z612 u80 80),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2922,Z3953⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1943 98),(R u63 Z3243 63),(R Z4054 u43 43)⟩,⟨Z1151,(R (R Z2270 u112 112) u124 124),Z3632,(R Z4161 u126 126)⟩⟩,⟨⟨Z353,(R Z1415 u32 32),Z2712,Z3885⟩,⟨(R u73 Z656 73),Z1765,Z2978,Z3973⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2010 u111 111) u119 119),Z3352,(R Z4095 u120 120)⟩,⟨(R Z1203 u32 32),Z2339,Z3697,(R Z1203 u32 32)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1478,Z2762,Z3913⟩,⟨Z724,(R u98 Z1826 98),Z3086,Z4011⟩,⟨Z1023,Z2091,Z3536,(R Z4117 u43 43)⟩,⟨Z1262,(R u48 Z2446 48),Z3784,Z1262⟩⟩⟩,⟨⟨⟨Z187,(R u82 Z1325 82),(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨(R u73 Z550 73),(R u96 Z1540 96),Z2865,Z3937⟩,⟨(R u18 (R u1 Z833 1) 18),Z1892,Z3195,(R Z4039 u43 43)⟩,⟨(R u82 Z1107 82),Z2211,Z3587,Z4148⟩⟩,⟨⟨Z310,Z1381,Z2652,Z3873⟩,⟨(R Z616 u80 80),(R u34 (R u1 Z1669 1) 34),Z2938,(R Z3957 u120 120)⟩,⟨Z926,(R u98 Z1950 98),(R (R u63 Z3247 63) u64 64),Z4059⟩,⟨Z1156,Z2299,Z3639,(R Z4165 u124 124)⟩⟩,⟨⟨Z391,(R u96 Z1426 96),Z2724,Z3897⟩,⟨Z671,Z1778,(R (R Z3017 u124 124) u126 126),(R Z3977 u120 120)⟩,⟨(R u18 Z981 18),(R u48 Z2019 48),Z3489,(R Z4103 u43 43)⟩,⟨Z1214,Z2362,Z3738,Z1214⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R (R Z1497 u95 95) u125 125),Z2789,(R Z3917 u126 126)⟩,⟨Z735,(R u98 Z1836 98),(R Z3094 u64 64),Z4018⟩,⟨Z1046,Z2102,Z3542,(R Z4121 u43 43)⟩,⟨Z1268,(R (R u48 Z2456 48) u64 64),Z3791,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u82 Z1334 82),Z2597,Z3837⟩,⟨Z565,(R u63 Z1569 63),Z2875,Z3941⟩,⟨(R u18 Z894 18),Z1905,(R Z3200 u64 64),Z4044⟩,⟨(R u82 Z1115 82),(R (R Z2221 u111 111) u123 123),Z3594,Z4153⟩⟩,⟨⟨Z334,(R (R Z1392 u95 95) u123 123),Z2664,Z3877⟩,⟨Z632,(R u98 Z1736 98),(R (R Z2961 u123 123) u125 125),Z3961⟩,⟨Z938,Z1982,Z3325,(R Z4063 u124 124)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2324 u111 111),Z3651,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z401 u80 80),Z1447,Z2736,Z3902⟩,⟨Z714,(R (R Z1795 u67 67) u97 97),(R u63 Z3029 63),Z3981⟩,⟨(R u82 Z998 82),(R u48 Z2031 48),Z3496,Z4108⟩,⟨(R Z1231 u120 120),(R (R Z2379 u112 112) u126 126),Z3759,(R Z1231 u120 120)⟩⟩,⟨⟨(R u73 Z491 73),Z1509,(R u63 Z2811 63),Z3922⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1840 98),(R u63 Z3126 63),Z4024⟩,⟨Z1058,(R u34 Z2125 34),Z3553,Z4127⟩,⟨(R u73 Z1277 73),Z2512,Z3801,(R u73 Z1277 73)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u18 Z1297 18),(R (R Z2539 u81 81) u97 97),Z3813⟩,⟨Z529,(R Z1526 u32 32),(R u63 Z2821 63),(R Z3929 u43 43)⟩,⟨(R u16 Z782 16),Z1867,(R u63 Z3137 63),(R Z4030 u120 120)⟩,⟨(R (R Z1075 u69 69) u81 81),(R u98 Z2154 98),Z3575,(R Z4132 u126 126)⟩⟩,⟨⟨Z288,Z1363,Z2620,Z3859⟩,⟨Z605,(R u128 (R u96 Z1645 96) 128),(R Z2884 u64 64),Z3949⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),(R u63 Z3240 63),(R Z4049 u126 126)⟩,⟨Z1130,(R u48 Z2242 48),Z3603,(R Z4158 u120 120)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1404,Z2700,Z3882⟩,⟨(R u73 Z650 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2968,Z3969⟩,⟨Z961,(R (R Z2005 u111 111) u119 119),Z3337,Z4088⟩,⟨Z1189,(R u48 Z2332 48),Z3683,Z1189⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1470,(R (R Z2752 u119 119) u125 125),Z3910⟩,⟨(R Z721 u80 80),(R u34 Z1810 34),Z3079,Z4002⟩,⟨(R u82 Z1009 82),Z2070,Z3510,(R Z4113 u126 126)⟩,⟨Z1248,(R u63 Z2396 63),Z3765,Z1248⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),(R u82 Z1316 82),(R u34 (R u18 Z2560 18) 34),Z3827⟩,⟨Z544,Z1532,Z2860,Z3934⟩,⟨(R u48 (R u16 Z790 16) 48),Z1880,Z3182,Z4034⟩,⟨(R u18 Z1089 18),(R u98 Z2161 98),Z3582,(R Z4145 u120 120)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1369,(R (R Z2645 u119 119) u123 123),Z3863⟩,⟨(R Z613 u80 80),(R u34 (R u1 Z1663 1) 34),Z2933,Z3954⟩,⟨Z917,(R u98 Z1944 98),(R u63 Z3244 63),Z4055⟩,⟨Z1153,(R (R Z2275 u112 112) u124 124),Z3633,(R Z4162 u120 120)⟩⟩,⟨⟨Z380,(R u96 Z1421 96),Z2719,Z3886⟩,⟨(R u73 Z657 73),(R Z1768 u43 43),Z3001,Z3974⟩,⟨Z970,Z2011,Z3465,Z4097⟩,⟨(R u96 Z1210 96),(R u48 Z2341 48),Z3706,(R u96 Z1210 96)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1490,Z2767,(R Z3914 u120 120)⟩,⟨(R u16 Z725 16),(R u98 Z1827 98),Z3091,(R Z4013 u124 124)⟩,⟨Z1025,Z2093,Z3538,(R Z4118 u43 43)⟩,⟨(R u73 Z1264 73),(R u48 (R u16 Z2448 16) 48),Z3786,(R u73 Z1264 73)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u82 Z1328 82),(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨(R u73 Z551 73),(R Z1551 u126 126),Z2866,(R Z3938 u124 124)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1900 u69 69) u97 97),Z3196,Z4040⟩,⟨(R u82 Z1108 82),(R (R Z2217 u111 111) u123 123),Z3589,(R Z4150 u124 124)⟩⟩,⟨⟨Z314,(R (R Z1389 u95 95) u123 123),Z2653,Z3874⟩,⟨(R Z617 u80 80),(R u34 Z1720 34),Z2958,Z3958⟩,⟨Z934,Z1958,Z3317,Z4060⟩,⟨Z1158,Z2300,Z3641,(R Z4166 u126 126)⟩⟩,⟨⟨Z395,(R u96 Z1432 96),Z2726,Z3898⟩,⟨Z702,Z1780,(R u63 Z3019 63),Z3978⟩,⟨(R u18 Z983 18),(R u48 Z2020 48),Z3491,Z4104⟩,⟨(R u96 Z1216 96),Z2364,Z3739,(R u96 Z1216 96)⟩⟩,⟨⟨(R u73 Z455 73),(R (R Z1499 u95 95) u125 125),(R (R Z2800 u120 120) u126 126),Z3918⟩,⟨Z750,(R u98 Z1837 98),(R Z3096 u64 64),Z4020⟩,⟨Z1048,(R u73 Z2103 73),Z3543,(R (R Z4122 u43 43) u124 124)⟩,⟨(R u73 Z1271 73),Z2488,Z3792,(R u73 Z1271 73)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1337,Z2603,Z3840⟩,⟨Z593,(R u63 Z1571 63),Z2878,Z3943⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1906 34),(R Z3201 u64 64),Z4045⟩,⟨(R u82 Z1120 82),(R (R Z2222 u111 111) u123 123),Z3595,(R Z4154 u120 120)⟩⟩,⟨⟨Z335,(R (R Z1393 u95 95) u123 123),Z2665,Z3878⟩,⟨Z634,(R u98 Z1737 98),(R Z2962 u123 123),Z3963⟩,⟨Z941,Z1983,Z3327,(R Z4064 u126 126)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2325 u111 111) u125 125),Z3661,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z403 u80 80),Z1449,Z2745,Z3904⟩,⟨Z717,(R (R Z1796 u67 67) u97 97),(R u63 Z3031 63),Z3983⟩,⟨(R u82 Z999 82),Z2041,Z3498,Z4109⟩,⟨Z1235,(R (R Z2381 u112 112) u126 126),Z3760,Z1235⟩⟩,⟨⟨Z497,Z1510,(R u63 Z2814 63),Z3923⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1841 98),(R u63 Z3127 63),Z4026⟩,⟨Z1064,(R u34 Z2134 34),Z3559,Z4128⟩,⟨(R u73 Z1280 73),Z2513,Z3803,(R u73 Z1280 73)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u18 Z1299 18),Z2541,Z3816⟩,⟨(R u73 Z539 73),(R u96 Z1527 96),(R u63 Z2823 63),Z3930⟩,⟨(R u48 (R u16 Z784 16) 48),Z1872,(R u63 Z3138 63),Z4031⟩,⟨Z1076,(R u98 Z2157 98),Z3577,Z4142⟩⟩,⟨⟨Z289,Z1364,Z2636,Z3860⟩,⟨Z607,(R u128 (R u96 Z1647 96) 128),(R Z2885 u64 64),(R Z3950 u43 43)⟩,⟨(R u82 Z912 82),(R u98 Z1938 98),(R u63 Z3241 63),Z4051⟩,⟨Z1135,Z2253,Z3613,Z4159⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1410,Z2706,Z3883⟩,⟨(R u73 Z651 73),Z1746,Z2969,(R Z3970 u43 43)⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2008 u111 111) u119 119),Z3339,Z4091⟩,⟨Z1192,(R u48 Z2333 48),Z3684,Z1192⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1471,Z2753,Z3911⟩,⟨Z722,(R u34 Z1811 34),Z3080,Z4005⟩,⟨(R u82 Z1011 82),(R (R Z2086 u9 9) u43 43),Z3517,(R Z4114 u43 43)⟩,⟨(R Z1256 u9 9),(R u63 Z2398 63),Z3773,(R Z1256 u9 9)⟩⟩⟩,⟨⟨⟨Z184,(R u82 Z1319 82),(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨Z545,Z1534,Z2862,Z3935⟩,⟨(R u48 (R u16 Z792 16) 48),Z1881,Z3185,Z4036⟩,⟨(R u18 Z1094 18),Z2198,Z3585,(R Z4146 u120 120)⟩⟩,⟨⟨Z300,Z1370,(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨(R Z614 u80 80),(R u34 (R u1 Z1666 1) 34),Z2934,Z3955⟩,⟨Z922,(R u98 Z1948 98),(R u63 Z3245 63),Z4057⟩,⟨Z1154,Z2276,Z3635,(R (R Z4163 u120 120) u124 124)⟩⟩,⟨⟨Z382,Z1423,Z2721,Z3895⟩,⟨Z660,(R Z1770 u43 43),(R (R Z3012 u124 124) u126 126),Z3975⟩,⟨(R u18 Z971 18),Z2014,Z3467,(R Z4099 u124 124)⟩,⟨Z1211,(R u48 Z2343 48),Z3733,Z1211⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R Z1495 u95 95) u125 125),Z2768,Z3915⟩,⟨(R u16 Z726 16),(R u98 Z1828 98),(R Z3092 u64 64),(R Z4015 u126 126)⟩,⟨Z1037,(R u73 Z2094 73),Z3539,(R Z4119 u43 43)⟩,⟨Z1265,(R u48 (R u16 Z2450 16) 48),Z3787,Z1265⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u82 Z1329 82),(R u98 (R u82 Z2587 82) 98),Z3833⟩,⟨(R u73 Z554 73),(R u63 Z1566 63),Z2871,(R Z3939 u126 126)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1901 u69 69) u97 97),(R Z3198 u64 64),Z4042⟩,⟨(R u82 Z1109 82),(R Z2218 u111 111),Z3591,(R Z4151 u126 126)⟩⟩,⟨⟨Z317,(R (R Z1390 u95 95) u123 123),Z2655,Z3875⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),(R (R Z2959 u123 123) u125 125),(R Z3959 u124 124)⟩,⟨Z935,Z1962,Z3318,(R Z4061 u120 120)⟩,⟨Z1161,Z2302,Z3644,(R (R Z4167 u124 124) u126 126)⟩⟩,⟨⟨Z398,(R u96 Z1437 96),Z2732,Z3900⟩,⟨Z703,Z1789,(R u63 Z3023 63),(R Z3979 u124 124)⟩,⟨(R u18 Z985 18),(R u48 Z2025 48),Z3493,Z4106⟩,⟨(R u96 Z1222 96),(R (R Z2376 u112 112) u126 126),Z3756,(R u96 Z1222 96)⟩⟩,⟨⟨(R u73 Z486 73),Z1500,(R (R Z2805 u120 120) u126 126),Z3919⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1838 98),(R Z3097 u64 64),Z4022⟩,⟨Z1051,(R u73 Z2106 73),Z3546,(R (R Z4123 u43 43) u126 126)⟩,⟨(R u73 Z1273 73),Z2499,Z3794,(R u73 Z1273 73)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1341,Z2615,Z3841⟩,⟨Z594,(R u63 Z1572 63),(R Z2880 u64 64),Z3944⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),(R u63 Z3237 63),(R Z4046 u120 120)⟩,⟨(R u82 Z1121 82),Z2223,Z3596,Z4155⟩⟩,⟨⟨Z336,Z1394,Z2670,Z3879⟩,⟨(R u73 Z645 73),(R u98 Z1739 98),(R (R Z2964 u123 123) u125 125),Z3964⟩,⟨Z948,Z1984,Z3328,Z4079⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2326 u111 111) u125 125),Z3665,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z404 u80 80),Z1455,(R (R Z2747 u119 119) u125 125),Z3906⟩,⟨(R Z718 u80 80),Z1799,(R u63 Z3036 63),Z3985⟩,⟨(R u82 Z1000 82),Z2044,Z3500,(R Z4110 u120 120)⟩,⟨Z1236,(R u63 (R u48 Z2385 48) 63),Z3761,Z1236⟩⟩,⟨⟨Z498,Z1519,(R u63 Z2815 63),Z3924⟩,⟨(R (R Z776 u95 95) u111 111),Z1852,(R u63 Z3128 63),Z4027⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2145 98),Z3561,(R Z4129 u120 120)⟩,⟨Z1288,Z2525,Z3806,Z1288⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
