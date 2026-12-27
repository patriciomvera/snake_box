import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 548922) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11142328842320922066958) (lf 51133398278219) (lf 3350935)) (node (lf 25840603750411) (lf 33539064422427) (lf 13208364209366475784230) (lf 3162451)) (node (lf 101715094446217) (lf 14027399367) (lf 139104396091597) (lf 3375485)) (node (lf 1482925) (lf 5436465225) (lf 139104664576181) (lf 136349911810076))) (node (node (node (lf 13355786375) (lf 16107044931) (lf 13355786375) (lf 13355786375)) (lf 1466419) (lf 1810525) (lf 3326245)) (node (lf 114910844559501) (lf 68723570860061) (lf 66528037642281) (lf 3514795)) (node (lf 120407060603019) (lf 99740291179273090748661770) (lf 7449731119) (lf 10939924496)) (node (lf 12416524455) (lf 941365585509941392) (lf 16712114409) (lf 16643981342))) (node (node (node (lf 900812294652502150) (lf 16107880560) (lf 900812294652502150) (lf 900812294652502150)) (lf 12685058227) (lf 139103053717661) (lf 3506487)) (node (lf 14161191059) (lf 581699) (lf 1117024664621220008) (lf 3441003)) (node (lf 990895282651873428) (lf 5436448843) (lf 132506990739664) (lf 10200793112)) (node (lf 128654404575394) (lf 133605092909203) (lf 68727329366077) (lf 16107044899))) (node (node (node (lf 7453250302387237781643) (lf 136354877866086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1396146124410372118) (lf 106994141370980030466244642) (lf 3178821)) (node (lf 30238650343447) (lf 118211393167559) (lf 1941613) (lf 3391859)) (node (lf 204817) (lf 44535523139655) (lf 134156727763122) (lf 138548666662936)) (node (lf 15906250925) (lf 16443416725) (lf 1007727) (lf 16107044910)))) (node (node (node (node (lf 1204363) (lf 827450) (lf 1204363) (lf 1204363)) (lf 62125695688745) (lf 104576584825608357357961242) (lf 3547567)) (node (lf 43433863667727) (lf 67623924949035) (lf 127558852821158) (lf 3391835)) (node (lf 828746454143238280) (lf 1712329) (lf 1080994218401956012) (lf 3539325)) (node (lf 56628540153895) (lf 7583965261) (lf 136905641074869) (lf 376862))) (node (node (node (lf 11208417415) (lf 119860592590926) (lf 11208417415) (lf 11208417415)) (lf 63225878470707) (lf 6241869853) (lf 3440943)) (node (lf 7674638247921714299016) (lf 16980091061) (lf 136905372803303) (lf 3359079)) (node (lf 1286173) (lf 113813212455051) (lf 62129856913489) (lf 9664225296)) (node (lf 11879653513) (lf 1728595) (lf 8389615731) (lf 442403))) (node (node (node (lf 5033385995) (lf 14630559834) (lf 5033385995) (lf 5033385995)) (lf 16443187381) (lf 1135028616360984732) (lf 3309881)) (node (lf 12013756563) (lf 630857) (lf 59930564976683) (lf 3178861)) (node (lf 2080595991) (lf 14027432139) (lf 132506722107568) (lf 10200989720)) (node (lf 4094009387) (lf 1089990970819895442) (lf 114852675792889672121417788) (lf 16644333688))) (node (node (node (lf 95118293049483) (lf 136355146301546) (lf 95118293049483) (lf 95118293049483)) (lf 66524279136281) (lf 133056612294818) (lf 3293509)) (node (lf 118207768879251) (lf 127007083520135) (lf 68726792478765) (lf 3539315)) (node (lf 417827) (lf 100949364644900102929465358) (lf 68727597867123) (lf 10469359644)) (node (lf 26941189349415) (lf 118211594469526) (lf 8658067577) (lf 475190)))) (node (node (node (node (lf 1105927) (lf 16241279034) (lf 1105927) (lf 1105927)) (lf 11879686289) (lf 121510733373595) (lf 3408159)) (node (lf 79174434898054) (lf 11585104750433446281258) (lf 1908841) (lf 3539291)) (node (lf 32437539397651) (lf 15638012041) (lf 7584211047) (lf 3441023)) (node (lf 92370185240710) (lf 132505178595533) (lf 1117027414004367540) (lf 13825064990))) (node (node (node (lf 84122371432583) (lf 131955220676686) (lf 84122371432583) (lf 84122371432583)) (lf 133052920774802) (lf 8389369933) (lf 3211569)) (node (lf 1204243) (lf 139100905971869) (lf 136904835915945) (lf 3506535)) (node (lf 103914386186389) (lf 129207314800843) (lf 111225898279995991999184976) (lf 9664503824)) (node (lf 15637749897) (lf 12470512450370236071954) (lf 8255332459) (lf 13825761358))) (node (node (node (lf 11476770955) (lf 133055537627226) (lf 11476770955) (lf 11476770955)) (lf 9002857885867424759956) (lf 6376087631) (lf 3473723)) (node (lf 86321931657363) (lf 1679561) (lf 109412288176132714901618730) (lf 3285391)) (node (lf 10551960965571011592206) (lf 14832771277) (lf 13651140117479000129618) (lf 14362542104)) (node (lf 7315365933) (lf 14832804051) (lf 139104127525053) (lf 475182))) (node (node (node (lf 112711552868493) (lf 138554572243056) (lf 112711552868493) (lf 112711552868493)) (lf 16711622837) (lf 958565) (lf 3162443)) (node (lf 1253401) (lf 127008023044231) (lf 110016824868412175078228012) (lf 3375481)) (node (lf 1466531) (lf 113813078204559) (lf 68727597867093) (lf 113260167282716)) (node (lf 25841409253391) (lf 14430052505) (lf 1056889) (lf 14630469686)))) (node (node (node (node (lf 4765048839) (lf 1753155) (lf 4765048839) (lf 4765048839)) (lf 16174686377) (lf 120960977617050) (lf 3195173)) (node (lf 97316511015053) (lf 1548349) (lf 66527500755017) (lf 3408225)) (node (lf 32437673615371) (lf 58829979639883) (lf 7449960527) (lf 83572547584016)) (node (lf 3825606697) (lf 132505178595473) (lf 1693423836756607080) (lf 15435874334))) (node (node (node (lf 110511187435657) (lf 14631485530) (lf 110511187435657) (lf 110511187435657)) (lf 7852204085) (lf 121510733455517) (lf 3359031)) (node (lf 5570453523) (lf 1548465) (lf 136904835670185) (lf 3309929)) (node (lf 121508719730837) (lf 981897982156300426) (lf 132507057856721) (lf 133050571571216)) (node (lf 32438747488267) (lf 120410819158163) (lf 8255266875) (lf 14631067738))) (node (node (node (lf 13624270987) (lf 16912449637) (lf 13624270987) (lf 13624270987)) (lf 30239992635415) (lf 1859683) (lf 3277117)) (node (lf 954862087250813074) (lf 1630279) (lf 129758144512170) (lf 3482023)) (node (lf 253977) (lf 14832738445) (lf 134706483716307) (lf 128653061865496)) (node (lf 11611234445) (lf 2007253) (lf 139104060407996) (lf 14630469678))) (node (node (lf 1171471) (lf 1116994424494424216) (lf 57731273482279) (lf 3440975)) (node (lf 10268893333) (lf 1646665) (lf 132507057873069) (lf 3506553)) (node (lf 1384611) (lf 114363102445710) (lf 139104933028083) (lf 126454307012636)) (node (lf 11142049619144025096206) (lf 136353804878024) (lf 3195139) (lf 16107044918))))) (node (node (node (node (node (lf 1138823) (lf 13825065018) (lf 1138823) (lf 1138823)) (lf 1450033) (lf 51133398278171) (lf 3449251)) (node (lf 43433863536651) (lf 67624059232299) (lf 128108608643271) (lf 3277139)) (node (lf 10268876937) (lf 1646791) (lf 139104396091565) (lf 3391869)) (node (lf 98967590600866) (lf 7583965263) (lf 134706483601589) (lf 138548935098396))) (node (node (node (lf 10134610055) (lf 16241279043) (lf 10134610055) (lf 10134610055)) (lf 32439284441139) (lf 6241869909) (lf 3375405)) (node (lf 114910844559497) (lf 11658617006051033448476) (lf 108807456308923179341512744) (lf 3162467)) (node (lf 119857237680274) (lf 99740291233316286277107722) (lf 1974385) (lf 9664053264)) (node (lf 11342766217) (lf 1080978823360118928) (lf 136905641238713) (lf 16912449566))) (node (node (node (lf 1138699) (lf 16242098290) (lf 1138699) (lf 1138699)) (lf 12148170901) (lf 139103053652125) (lf 3522871)) (node (lf 10403111059) (lf 614467) (lf 1925227) (lf 3457387)) (node (lf 990895282651873420) (lf 7315497035) (lf 132506990739632) (lf 10200834072)) (node (lf 1053936882281627786) (lf 133605361344659) (lf 114852675792889672658419804) (lf 16107462768))) (node (node (node (lf 1155085) (lf 138553901154406) (lf 1155085) (lf 1155085)) (lf 1515577) (lf 133606435250403) (lf 3195205)) (node (lf 30238650327059) (lf 127007486189767) (lf 68727060930667) (lf 3424627)) (node (lf 1335331) (lf 61028331806795) (lf 1099011914909499570) (lf 10469228572)) (node (lf 12684992653) (lf 14430134471) (lf 1007711) (lf 16241279022)))) (node (node (node (node (lf 1335435) (lf 15435874362) (lf 1335435) (lf 1335435)) (lf 62125695688721) (lf 104576584825608357357895706) (lf 3383707)) (node (lf 81605370651179753903570950) (lf 67623924949019) (lf 1044962122311188646) (lf 3440987)) (node (lf 1269787) (lf 15638077641) (lf 1135037413930401964) (lf 3359103)) (node (lf 30239724199943) (lf 7583965257) (lf 139104664330421) (lf 442398))) (node (node (node (lf 13355901063) (lf 13825253454) (lf 13355901063) (lf 13355901063)) (lf 133602810945683) (lf 68725718605853) (lf 3457327)) (node (lf 936845489248256140) (lf 12684992669) (lf 132506789404873) (lf 3408231)) (node (lf 4093878299) (lf 129207314784459) (lf 70926084186217) (lf 113259361976336)) (node (lf 15637815465) (lf 63228026200147) (lf 8389615723) (lf 1335350))) (node (node (node (lf 5033517067) (lf 126458467762266) (lf 5033517067) (lf 5033517067)) (lf 12685058197) (lf 778331) (lf 3359035)) (node (lf 14161240211) (lf 696393) (lf 109412288176133265261609034) (lf 3244397)) (node (lf 2080595983) (lf 14832738507) (lf 1085497268139327664) (lf 10201022488)) (node (lf 7315234859) (lf 1744981) (lf 139104664527069) (lf 16912449571))) (node (node (node (lf 112710479093899) (lf 138554169589866) (lf 112710479093899) (lf 112710479093899)) (lf 11511025036863824265240) (lf 827491) (lf 3342661)) (node (lf 118207768879239) (lf 127008023109831) (lf 68727060930637) (lf 3309941)) (node (lf 811043) (lf 100949364644900102929432590) (lf 66528306159701) (lf 10469425180)) (node (lf 26941189349391) (lf 16711868629) (lf 8658067569) (lf 548918)))) (node (node (node (node (lf 1543626759) (lf 16643981370) (lf 1543626759) (lf 1543626759)) (lf 16174686381) (lf 120410684874907) (lf 3490079)) (node (lf 113259362508938) (lf 11585104750433446281242) (lf 66528037642343) (lf 3244381)) (node (lf 32437539397643) (lf 1663051) (lf 7584211023) (lf 3473791)) (node (lf 126455045701766) (lf 114912858316945) (lf 1135041812513849524) (lf 1753118))) (node (node (node (lf 110510650499207) (lf 133054732320846) (lf 110510650499207) (lf 110510650499207)) (lf 1482805) (lf 8389369885) (lf 3244337)) (node (lf 1812127763) (lf 139100905906333) (lf 136905372803273) (lf 3539303)) (node (lf 103914386186381) (lf 120410416439435) (lf 111225898279995991999184944) (lf 126453501706256)) (node (lf 8560118009301034123400) (lf 120410953392339) (lf 8255332443) (lf 1753123))) (node (node (node (lf 13624254603) (lf 136354072559706) (lf 13624254603) (lf 13624254603)) (lf 31339772796967) (lf 6376087583) (lf 3506491)) (node (lf 99516339658901) (lf 1745097) (lf 130307900334283) (lf 3375473)) (node (lf 2080612377) (lf 15906513101) (lf 13651140117479000129586) (lf 119856968712216)) (node (lf 90673421238059478307651596) (lf 16443416787) (lf 139104597410012) (lf 548910))) (node (node (node (lf 112711552966797) (lf 136355683172466) (lf 112711552966797) (lf 112711552966797)) (lf 12416524441) (lf 1892455) (lf 3244363)) (node (lf 3825410071) (lf 963883583378350214) (lf 110016824881924623227781164) (lf 3408249)) (node (lf 1859747) (lf 114363102478534) (lf 68727597867061) (lf 14362574876)) (node (lf 61026049810471) (lf 16711868569) (lf 1056881) (lf 827446)))) (node (node (node (node (lf 9597689991) (lf 14630469699) (lf 9597689991) (lf 9597689991)) (lf 132503030800529) (lf 120960977551514) (lf 3227941)) (node (lf 97316511015049) (lf 68723570860085) (lf 66527500754985) (lf 3440993)) (node (lf 50031738740763) (lf 50033081278475) (lf 7449960495) (lf 85771570872336)) (node (lf 7046832169) (lf 132505178579089) (lf 13872528070710125199416) (lf 15704342558))) (node (node (node (lf 110512261177481) (lf 1753189) (lf 110512261177481) (lf 110512261177481)) (lf 7852236853) (lf 139103053766861) (lf 3408183)) (node (lf 10134659219) (lf 1515697) (lf 1117024664621465800) (lf 3342697)) (node (lf 121508719730829) (lf 1053955576194228362) (lf 132507057856689) (lf 136349106503696)) (node (lf 58827831894059) (lf 133604958691475) (lf 8255135803) (lf 1335397))) (node (node (node (lf 11476885643) (lf 128658296356966) (lf 11476885643) (lf 11476885643)) (lf 1396146674501828646) (lf 63229100089443) (lf 3309885)) (node (lf 954862087519248530) (lf 56630151028807) (lf 129758144315562) (lf 3506545)) (node (lf 253969) (lf 15906480269) (lf 134706483716275) (lf 131951596797976)) (node (lf 15906218155) (lf 1745045) (lf 1056891) (lf 827438))) (node (node (lf 25839664226315) (lf 33539064487979) (lf 13208364209916567371846) (lf 3457359)) (node (lf 101715094462601) (lf 5436416071) (lf 139104127639757) (lf 3539321)) (node (lf 1482915) (lf 113813011087502) (lf 136905641320661) (lf 128653330300956)) (node (lf 11142328842871013457958) (lf 117661972889752) (lf 3260675) (lf 16241279030))))) (node (node (node (node (node (lf 1204359) (lf 1753146) (lf 1204359) (lf 1204359)) (lf 26941189365777) (lf 51133398212635) (lf 3482023)) (node (lf 25840603750407) (lf 67624059232283) (lf 128108608413863) (lf 3293523)) (node (lf 12416393365) (lf 15638012103) (lf 132507057627309) (lf 3416479)) (node (lf 1368103) (lf 5436465169) (lf 139104933028053) (lf 286750))) (node (node (node (lf 11208351879) (lf 16912449603) (lf 11208351879) (lf 11208351879)) (lf 63225878454323) (lf 6241869901) (lf 3359023)) (node (lf 792713258540826760) (lf 11658900734476825231388) (lf 108807751456828358694338600) (lf 3309923)) (node (lf 119857237680266) (lf 120410416455883) (lf 62129856946281) (lf 9664118800)) (node (lf 15637749927) (lf 1080978823360086160) (lf 16712016057) (lf 376867))) (node (node (node (lf 2885804043) (lf 16644751480) (lf 2885804043) (lf 2885804043)) (lf 16443154611) (lf 1135028616763703500) (lf 3211577)) (node (lf 12013723795) (lf 680003) (lf 61030211084331) (lf 3506539)) (node (lf 8117414155484147122316) (lf 7315529805) (lf 1085497268139327664) (lf 10939990040)) (node (lf 1417261) (lf 981902380739747986) (lf 114852675792889672658419772) (lf 16241279011))) (node (node (node (lf 86321394720907) (lf 131957099724906) (lf 86321394720907) (lf 86321394720907)) (lf 66524279136309) (lf 128658297348258) (lf 3227973)) (node (lf 30238650327047) (lf 113812943986823) (lf 62129722712109) (lf 3473779)) (node (lf 319523) (lf 44535523139599) (lf 133605831098546) (lf 10469269532)) (node (lf 15906349229) (lf 14430134423) (lf 909407) (lf 16643981358)))) (node (node (node (node (lf 1335443) (lf 15704342586) (lf 1335443) (lf 1335443)) (lf 11215841098488869093392) (lf 104576584825607806998102042) (lf 3326223)) (node (lf 113809185431691) (lf 67623924883483) (lf 127558852591782) (lf 3473755)) (node (lf 32437673631771) (lf 1908937) (lf 1135039063399170220) (lf 3383707)) (node (lf 56628540203047) (lf 5436416017) (lf 1135043461982863572) (lf 475166))) (node (node (node (lf 13356032135) (lf 126457662455886) (lf 13356032135) (lf 13356032135)) (lf 98968060313746) (lf 8389369941) (lf 3506479)) (node (lf 936845489248256136) (lf 16980091053) (lf 132506789404841) (lf 3424615)) (node (lf 6241361947) (lf 120410282221707) (lf 62129722695761) (lf 14362476560)) (node (lf 12416524425) (lf 63228026183699) (lf 8389615707) (lf 1335354))) (node (node (node (lf 9597722763) (lf 128657491050586) (lf 9597722763) (lf 9597722763)) (lf 16443220149) (lf 778319) (lf 3391803)) (node (lf 14161436819) (lf 696397) (lf 109412288176133265261609002) (lf 3309933)) (node (lf 2080563215) (lf 15906480331) (lf 1990771) (lf 10201096216)) (node (lf 4094042157) (lf 7852433491) (lf 139104664527037) (lf 16912769148))) (node (node (node (lf 95118293082253) (lf 133057014022256) (lf 95118293082253) (lf 95118293082253)) (lf 11511308765289616048152) (lf 860261) (lf 3162439)) (node (lf 83573018345606) (lf 118211393151111) (lf 68727060930605) (lf 3342709)) (node (lf 1368227) (lf 100949364644899552838074382) (lf 66528306159669) (lf 10469457948)) (node (lf 61026184060971) (lf 14430150809) (lf 1056893) (lf 13825065014)))) (node (node (node (node (lf 4764852231) (lf 16912449594) (lf 4764852231) (lf 4764852231)) (lf 132503030833297) (lf 120960977617098) (lf 3522847)) (node (lf 113259362508934) (lf 11585104750433446215706) (lf 62129454243913) (lf 3318163)) (node (lf 50031738724379) (lf 50033081294923) (lf 7584210991) (lf 3506559)) (node (lf 1384489) (lf 132505178595529) (lf 1135043461982617780) (lf 14630469662))) (node (node (node (lf 92919001325703) (lf 136353267253326) (lf 92919001325703) (lf 92919001325703)) (lf 3825639475) (lf 105181121517887267174711324) (lf 3326257)) (node (lf 5570224147) (lf 1135011022027194524) (lf 136905372803241) (lf 3178857)) (node (lf 121506572230797) (lf 129206509461643) (lf 111225898279995991998988336) (lf 128652524994576)) (node (lf 1400875) (lf 133605092925651) (lf 8255332411) (lf 1753251))) (node (node (node (lf 10403045515) (lf 138553095848026) (lf 10403045515) (lf 10403045515)) (lf 31339772796951) (lf 761937) (lf 3522875)) (node (lf 117108525703317) (lf 1745101) (lf 130307900137643) (lf 3441009)) (node (lf 2080612369) (lf 14027432077) (lf 13651140117478999998514) (lf 10201374744)) (node (lf 11879686315) (lf 14295916693) (lf 139104597409980) (lf 13825065006))) (node (node (node (lf 918828891648401546) (lf 138554706460786) (lf 918828891648401546) (lf 918828891648401546)) (lf 16711622825) (lf 61029942616163) (lf 3342667)) (node (lf 84122774184073) (lf 1035941177416278150) (lf 139104396091627) (lf 3424633)) (node (lf 368681) (lf 936862535504150670) (lf 112434676543674628493180980) (lf 119857237147676)) (node (lf 61026049810447) (lf 16711852185) (lf 3162371) (lf 15435874358)))) (node (node (node (node (lf 10134560903) (lf 15435874371) (lf 10134560903) (lf 10134560903)) (lf 16174686353) (lf 990912328639266970) (lf 3260709)) (node (lf 114910844559503) (lf 33539064438813) (lf 57731273269289) (lf 3473761)) (node (lf 50031738707979) (lf 58829979607051) (lf 7449927759) (lf 9663922192)) (node (lf 7046897705) (lf 132505178546321) (lf 1693423836756607032) (lf 16107044894))) (node (node (node (lf 110512261243017) (lf 15436791910) (lf 110512261243017) (lf 110512261243017)) (lf 93091568025198314593337364) (lf 121510733389981) (lf 3424567)) (node (lf 10403094675) (lf 12685090993) (lf 1080992019110232232) (lf 3359083)) (node (lf 846763051944411276) (lf 1053962173263995018) (lf 132507057660081) (lf 138548129792016)) (node (lf 129204227498123) (lf 133605361377491) (lf 2072701) (lf 15436374118))) (node (node (node (lf 13624369291) (lf 131956831289446) (lf 13624369291) (lf 13624369291)) (lf 1396146674501828630) (lf 106993846205060452603936802) (lf 3350935)) (node (lf 1237015) (lf 12027628456416746422278) (lf 1062978719843958954) (lf 3539313)) (node (lf 237593) (lf 8707854109071898132620) (lf 134156727894226) (lf 133051108442136)) (node (lf 12685025453) (lf 16443482325) (lf 1056879) (lf 15435874350))) (node (node (lf 25840603766799) (lf 33539064487963) (lf 13208364209916567371814) (lf 3490127)) (node (lf 10268893321) (lf 7047028807) (lf 139104127639725) (lf 3187075)) (node (lf 1417385) (lf 1712209) (lf 136905641320629) (lf 131951865233436)) (node (lf 11142328842871013457934) (lf 136353670561944) (lf 3293443) (lf 16643981366))))) (node (node (node (node (node (lf 1335431) (lf 14630469690) (lf 1335431) (lf 1335431)) (lf 62125695688749) (lf 104576584825608357357961290) (lf 3514795)) (node (lf 43433863536647) (lf 32439015923739) (lf 127558852821190) (lf 3359067)) (node (lf 12416393353) (lf 13490512009) (lf 1135039063399415980) (lf 3441021)) (node (lf 30239724216359) (lf 62127843434513) (lf 139104933028021) (lf 1335326))) (node (node (node (lf 13355835527) (lf 14362984526) (lf 13355835527) (lf 13355835527)) (lf 32439284424723) (lf 8389369947) (lf 3408175)) (node (lf 936828446616682632) (lf 12685058205) (lf 108807751488355205353373736) (lf 3342691)) (node (lf 119857170497674) (lf 129206509478091) (lf 62129856946257) (lf 9664151568)) (node (lf 12416589993) (lf 1080978823225868432) (lf 136905574121656) (lf 1335342))) (node (node (node (lf 5033287691) (lf 16913186940) (lf 5033287691) (lf 5033287691)) (lf 12685090997) (lf 995415378645057692) (lf 3277113)) (node (lf 14161207443) (lf 811075) (lf 59930565173323) (lf 3539307)) (node (lf 990895282651824268) (lf 7315628109) (lf 132506990543024) (lf 10200924184)) (node (lf 3288703019) (lf 1089988771796639890) (lf 114852675792889672658288700) (lf 16241680498))) (node (node (node (lf 112709673787531) (lf 133056611369066) (lf 112709673787531) (lf 112709673787531)) (lf 66524279136297) (lf 133056343859362) (lf 3260741)) (node (lf 10256524826167014998022) (lf 127008023060679) (lf 68726792478797) (lf 3506547)) (node (lf 352291) (lf 100949364644900102929465414) (lf 2007157) (lf 10940022812)) (node (lf 15906218125) (lf 14430036119) (lf 1720445434587889758) (lf 16912449582)))) (node (node (node (node (lf 89070240874630) (lf 16107044922) (lf 89070240874630) (lf 89070240874630)) (lf 11216124826914660876304) (lf 121510733439131) (lf 3293463)) (node (lf 113809185431687) (lf 11584825526706189451290) (lf 127008761233574) (lf 3490139)) (node (lf 50029859676187) (lf 1646729) (lf 7584211051) (lf 3408255)) (node (lf 127004935774343) (lf 7583965201) (lf 1135043461982863540) (lf 548894))) (node (node (node (lf 7305658333200028598407) (lf 128656685744206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 133052988022946) (lf 6241820701) (lf 3522863)) (node (lf 936845489248239752) (lf 16980091037) (lf 136904835915977) (lf 3457383)) (node (lf 86322065875085) (lf 129206375243915) (lf 62129722695729) (lf 119856431841296)) (node (lf 15637881001) (lf 12470404363979179180050) (lf 8389615675) (lf 13825064995))) (node (node (node (lf 10403029131) (lf 131956025983066) (lf 10403029131) (lf 10403029131)) (lf 16443154581) (lf 778271) (lf 3440955)) (node (lf 1220629) (lf 11953940565911115726914) (lf 109412288176133265261412394) (lf 3342701)) (node (lf 17044242358287) (lf 13758980237) (lf 64329148555347) (lf 113259898847256)) (node (lf 7315267629) (lf 1745107) (lf 139104664395965) (lf 442414))) (node (node (node (lf 112710479126669) (lf 136355548954736) (lf 112710479126669) (lf 112710479126669)) (lf 12416622745) (lf 893029) (lf 3211591)) (node (lf 117657878806662) (lf 127007486173319) (lf 110016382146554406048989228) (lf 3252619)) (node (lf 1400995) (lf 114912858300615) (lf 68727329415221) (lf 10469531676)) (node (lf 61026184060967) (lf 16711868617) (lf 8658034801) (lf 1753142)))) (node (node (node (node (lf 4764917767) (lf 13825065027) (lf 4764917767) (lf 4764917767)) (lf 11879653521) (lf 990912328639266970) (lf 3178789)) (node (lf 113259295359110) (lf 11585104749883086422042) (lf 62129454243881) (lf 3375457)) (node (lf 32437673615379) (lf 58829174317131) (lf 7449960551) (lf 3539327)) (node (lf 3825541159) (lf 114912858284177) (lf 2039929) (lf 827422))) (node (node (node (lf 92919001391241) (lf 138552290541646) (lf 92919001391241) (lf 92919001391241)) (lf 4094107701) (lf 139103053766869) (lf 3424565)) (node (lf 5570256915) (lf 1548473) (lf 132506789159081) (lf 3211625)) (node (lf 103914386137229) (lf 129207314768011) (lf 111225898279995991730552880) (lf 131951059927056)) (node (lf 32438747504683) (lf 133605361361107) (lf 8255266907) (lf 14630469667))) (node (node (node (lf 11476787339) (lf 16107044965) (lf 11476787339) (lf 11476787339)) (lf 31339772698647) (lf 1585337443887579216) (lf 3244349)) (node (lf 117110136348821) (lf 14228750536) (lf 129758144512202) (lf 3457393)) (node (lf 253981) (lf 15906611405) (lf 13651140116928103333938) (lf 126454038577176)) (node (lf 12684992683) (lf 1810645) (lf 139104597278908) (lf 1753134))) (node (node (node (lf 918828892453707914) (lf 138555109113976) (lf 918828892453707914) (lf 918828892453707914)) (lf 16711622809) (lf 57731273482311) (lf 3408207)) (node (lf 101715094462613) (lf 1035945575462789254) (lf 132507057873101) (lf 3449251)) (node (lf 10773348927599370633250) (lf 114363102478478) (lf 112434676557187076642734132) (lf 10469810204)) (node (lf 61026049777679) (lf 16711753881) (lf 3187075) (lf 15704342582)))) (node (node (node (node (lf 11208302727) (lf 15704342595) (lf 11208302727) (lf 11208302727)) (lf 1080961228892078224) (lf 120410617757850) (lf 3309861)) (node (lf 97316510998665) (lf 68723570860077) (lf 66528037642313) (lf 3490145)) (node (lf 120407060603027) (lf 99739700883462732043010058) (lf 7449927727) (lf 9663963152)) (node (lf 11879653543) (lf 1080978823360118984) (lf 1693423836756508728) (lf 16241279006))) (node (node (node (lf 900812294115631238) (lf 15705227370) (lf 900812294115631238) (lf 900812294115631238)) (lf 12416622771) (lf 139103053766813) (lf 3473719)) (node (lf 12013707411) (lf 12617973936) (lf 1117020816129196200) (lf 3391851)) (node (lf 990878240020267148) (lf 1679437) (lf 132506789224625) (lf 85772107743256)) (node (lf 94569476931722) (lf 120410953375891) (lf 68727329366109) (lf 15704809578))) (node (node (node (lf 13624500363) (lf 133056342933606) (lf 13624500363) (lf 13624500363)) (lf 1396146674501730326) (lf 106994141352965631956762658) (lf 3547567)) (node (lf 30238247673875) (lf 12027736542807803314182) (lf 129207784521898) (lf 3359091)) (node (lf 237585) (lf 1695823) (lf 134156727894194) (lf 136349643374616)) (node (lf 11879686285) (lf 14832803989) (lf 1056863) (lf 15704342574))) (node (node (lf 43433863553039) (lf 67624059232307) (lf 13208364209916567142438) (lf 3539279)) (node (lf 12416393367) (lf 7047094345) (lf 130307900154029) (lf 3219847)) (node (lf 1482921) (lf 5436465229) (lf 139104664576213) (lf 133051376877596)) (node (lf 11142328842871013425166) (lf 1794139) (lf 3326211) (lf 16912449590))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9a278c46f09e1 0xe0c2898879889a 0x1444289882c90f7 0xb04163847a90fb) (w 0x5940b5847c90ff 0x220e18482d69103 0x22161bd830106ed 0x221e42e85150fb9)) (q (w 0x221c288851f0fc1 0x222603e81fc910f 0x18a2354c70d0d51 0x2236356888b8dee) (w 0xdda447c0570121 0x1bdc37a48918726 0x1bd437b86d49127 0x1bd618483fc8dab))) (q (q (w 0xb5a44ac463090d 0x1c34312489787e2 0x226624985988c4b 0x226e305870b0bcd) (w 0x1c2a44ec70d0de1 0x1aa4378489f8e1a 0x1444249889908f6 0x192e386864a9143)) (q (w 0x228e3ce838f0e39 0x1bc2452c6050d5d 0x229e2f3889f913e 0x18e2454c8990a22) (w 0xcc420a489d913a 0x22b60d284c09157 0xde4457c3491105 0xe4c1cb82d69163)))) (q (q (q (w 0x22d619482d69167 0x7ea30ac6090c29 0x189436948b7831a 0x1c5638a85e69173) (w 0x22ee2db85b9100d 0xdea45ec44b1071 0x113c3ca48b19162 0x6ec0fe48bf8896)) (q (w 0x230e3c4878d1183 0x231639682eb0e65 0x1712463c2490b29 0x23262f485730536) (w 0xc0417a839105ad 0x232e11f822c85eb 0x50a466c4f50a81 0x15e42b048cf855e))) (q (q (w 0x234e157881491a3 0x1c0246ac7b5001d 0xabc3d148d78c16 0x236e350869e91b3) (w 0x1c4c33dc6d90cf5 0x19f6350867c91bb 0x180c31e48df8c5a 0x47c090800e8c07)) (q (w 0x1a1e386868691c3 0x238e40385ad1029 0x1844472c7050c99 0x1eb447088068c23) (w 0x1ee63dc800e91c3 0x3a473c7cd001d 0x180433547ad8f5a 0xdca474c621059e))))) (q (q (q (q (w 0x1c442f348eb85d6 0x10ec192841a91db 0x225e1f6889691df 0x48a478c6050c55) (w 0x18e2091c1250012 0x88414941258e1a 0x23d606180ee91e7 0x1c4a3d5c7ab001d)) (q (w 0x179c31588f78db2 0x18ba47cc1ff0c57 0x10ec16b462f8c12 0x23f6382870291f7) (w 0x171a303c6070c25 0x1ed40c146138b52 0x23fe33082ce8f6b 0x1e423e6c7cd0305))) (q (q (w 0x1882480c79d0a26 0x18ea300c1770c02 0x15e42af462191ca 0x241602d800e9207) (w 0x1a22483c46309b1 0x12a441e49098e0a 0x17c43d0490b9082 0x243e2808546921b)) (q (w 0x18f2488c5f10ff9 0x4e406d463d9116 0x24206dc24b07be 0x92e1bc837300b2) (w 0x22ec40685bb1099 0x19e637b86789117 0x22ee3ce850f0f35 0x3a489c7a7001d)))) (q (q (q (w 0x113c3c947b18f62 0x245e2278798922b 0x113c3cf845b0f35 0x246e22787869233) (w 0x218248ec43d027d 0x6942a448618be2 0xc2c25f491f833e 0x21ba490c5470a86)) (q (w 0x1522491c5f30be2 0x1b5a492c309061a 0x146c3f046058c0a 0x143c3ef492790ca) (w 0x11a2493c9270a2a 0x136a494c05d09b6 0x1432495c1d703ca 0x1c3435e492d86a6))) (q (q (w 0xde2497c6f10d7b 0x6ec14a493185de 0x60413c49338542 0x1bdc371493582fa) (w 0x29249cc64f126f 0x1b7a49dc05100ae 0x13842a1493d8e1a 0x150c1a9850a927f)) (q (w 0x24f436949418a92 0x2516382863a9287 0x235c36f49478dc2 0x25261be837891af) (w 0x170c4a5c8fd0de5 0x18f412d494d8b36 0x254631e8200929f 0x185c4a9c6fd0be9)))))) (q (q (q (q (q (w 0x166a4aac1770002 0x15ac2ce49578922 0x256e2b487a092b3 0x1bc24aec7050dc1) (w 0x251c12e495f927a 0x8024a3c5e30aa6 0x26c08449618376 0x2596187803e92c7)) (q (w 0x24adc95b0f45 0xbda2fac5f70bea 0x239435545f78602 0x182c31c825c92cf) (w 0xde231cc6f10442 0x159c2e249698056 0x25b62b4855492d7 0xdda44ec89d0b3d))) (q (q (w 0x189a2fbc37b0bee 0x1936326896f8e0a 0x25c640981bb0fc9 0xb5a4b9c15d0ec5) (w 0x182432a4975872a 0x10cc15085c68c13 0x16724bbc5e30bbe 0x634240497984d2)) (q (w 0x119e0b9846692f7 0xa4c4bec64b0e01 0x2606198837a92ff 0x260e02b805909bd) (w 0x14da4c2c331104d 0x17942ef838f0416 0x262627a84d8930f 0x262e226844f0f21)))) (q (q (q (w 0x174a4c6c8bf0662 0x13d42e9498f8ace 0x264e22787409323 0x155a4cac44f0f15) (w 0x10dc47d49978452 0x3a4ccc41511f7 0xf642c8491b9236 0x1d8c0af871c9337)) (q (w 0x1a0437e8616933b 0x25bc370499f82ee 0x1544270898e8dc3 0x268e22787889343) (w 0x1e6a4d2c5670bad 0x188414849a7889e 0x1b0e36c86c28c43 0x9342e949a98ca2))) (q (q (w 0x8a414949ab8bb2 0x26be0dd84ce935b 0x18ec4d8c7050d7d 0xa544d484cc9367) (w 0x26d610b80a49353 0x176229ec53d0a11 0x1bdc36049b789c2 0x182414846e38dc6)) (q (w 0x26ee25585409373 0x82c4c388b903f9 0x261e0c2848a9173 0x96a35fc96f0d7d) (w 0x13842a0496f831a 0x26fe1ee85d8937b 0x1984340c6fd0d01 0x198437e86709383))))) (q (q (q (q (w 0x20da18fc2cf063e 0xcc420f46718ad2 0x271627185c89387 0x107a4e3c3cf05ad) (w 0x138c29a49c9877a 0x273637b86ac9397 0xdda4e7c2eb06f5 0xb41f449d180aa)) (q (w 0xf5c16b49d38052 0x275e1a8830913ab 0x12fa4ecc2e106e5 0x276e2a085470356) (w 0xfa24eec3d905ad 0xf5c20c49df85da 0x18f40fd49e185ae 0x278e18182d68c7b))) (q (q (w 0x1542344c9450d11 0x26a2305c60b0dbe 0x106a36fc5e50bc6 0x2684265494593ae) (w 0x1d163a2800e9343 0xb3c00089530cc1 0x88c11389548cc3 0x26a6126859492a7)) (q (w 0x5e400745cf8b9e 0x27960dd86de82f3 0x5da4f3c4910b4d 0xf642e948e991d2) (w 0x27ae304829293d3 0xb5a31ec63d04c1 0x11343ea403b8076 0x27be18182f293db)))) (q (q (q (w 0x15724f8c6a10db5 0xedc20c89f387ba 0x27de198837293eb 0x10624fcc30307d1) (w 0x16724fdc41f0696 0x15a444fc5e7113e 0x27fe484870e93fb 0x109c500c5e7080e)) (q (w 0x1982501c44b0bda 0x123218ac3150636 0x1572330c30b0602 0x7942e94a0588c6) (w 0x105402e833a940f 0xd5c2854a098832 0x283610c85429417 0x16ac28784e30995))) (q (q (w 0x841838040941f 0xc1e25485488043 0x15242a081e11415 0x150c28282d69423) (w 0xecc19c4a13924a 0x6c0204a1585ae 0xfa250bc0af0156 0x109c2054a1985d6)) (q (w 0x941254a1b8b5a 0x1744e84a1d86f2 0x17fc32e867493a3 0x135a190c0010642) (w 0x27c434f467589f6 0x12541c5853093e3 0x287e0ad8722892b 0x1222510c3830a61))))))) (q (q (q (q (q (q (w 0x5143b44a23895a 0x289e38785e6944b 0x1c3e38187050e1d 0x28ae2e18a298bce) (w 0x422335c66b059d 0x1c042e24a2d8062 0x14340c78a22945f 0x5643c44a238306)) (q (w 0x1aba519c7471463 0x124c23d85e711ee 0x28ca47bc7e1110e 0x28de3eb8a3587da) (w 0x1c3e2f3870f0b91 0x28e61168009037d 0xa5c51dc6090e2d 0xf642ae4a3d8bce))) (q (q (w 0x190e32f8642947f 0x29062f3825d0e2e 0xdca521c37d06e5 0xdea522c377004e) (w 0x291e4ef82ed0046 0x10524f5c11b13d5 0x27c422b4a4987ae 0x118c51f49f18a62)) (q (w 0x292e3218260947f 0x2892526c5671455 0x1e2406480bf02ae 0xa64391808d001e) (w 0x1c0422b85c9071e 0x179c385870d0d2e 0x221c3f085eb0f4e 0x293e38985e6944b)))) (q (q (q (w 0x28941bb4a518db2 0x1a5c22b4a25948e 0x294e2f3870b0e1a 0xe0c44387e10bd6) (w 0x1f845128a558faa 0xdcc52282f6944b 0x289651287d694af 0x23450fca1f0f11)) (q (w 0x16b45124a59801e 0x1582512c4270896 0xd342708a25149a 0x17ac1ad835306ae) (w 0x16b427b88870fc2 0x13ec3f384270896 0x2262512ca3705ae 0x16c0df4a4d914e))) (q (q (w 0x289420a87d894b7 0x28dc16b8357069a 0x137c1228a38944b 0x2894231855d0aca) (w 0x28dc16b834d09fe 0xf0452c4a258f4e 0x1e9c1bb8a4514ae 0x109c3f08a2514aa)) (q (w 0x13ec1a987e70b5a 0xed43eb4a398896 0x28e452cc2d714ab 0x294436b4a39944a) (w 0x294627b8a588daf 0x296251cca251472 0x28e65128a39069a 0x28e43ec83bd0fad))))) (q (q (q (q (w 0xf8c1b94a39944a 0x19a434a86ea94b3 0xe2411c82cf0aea 0x125429885990b3e) (w 0x124c2f986d30de2 0x2976249847a8dd7 0x15f416b84ff0305 0x13ec4e34a5f87a6)) (q (w 0xe3c0578722938f 0x1c0c382869908ae 0x112c2d684270b86 0xf0c482841a8e07) (w 0x68c0cf87030fb2 0xd6c24484df031e 0x12c41a6835706a6 0x15e452f82d70fce))) (q (q (w 0x13843d3856707a6 0x1c0e51c8463144a 0x27c424883e3090d 0x23ac3ea85130706) (w 0xb5c1e2834d06a6 0x1c0c2af80cd09c2 0x29545128a3908c6 0x28941ff844b084e)) (q (w 0x296c20d47038fc2 0xd341ab84ff09be 0x1f6423183b705ae 0x271c3f38a390e06) (w 0xb3a381c7a7144a 0xb417946658cca 0x123a382c4870912 0x2892456c487115a)))) (q (q (q (w 0x118c45687d707c6 0x289452887031472 0x271c2f687e68e07 0x1e22381ca250e06) (w 0x15e42e949058236 0x1a7c3508714938f 0x5641f98746944b 0x3a45194a398f12)) (q (w 0x1e22528c7a7001e 0xc4c26d4a5582b6 0x46c14b4a5b836a 0x102a530c7d114bf) (w 0x28e43eb4a638236 0x29961c9888e9473 0x11ec16c88b106e6 0x179c38886f70d5a))) (q (q (w 0x135c22c84db148e 0x16b438182d7064e 0x1f9424985ef0896 0x15840c085948e23) (w 0x16c00780c9037e 0x136c38887d913f6 0x1c0c3d38327148e 0xb3a388c5bd05ae)) (q (w 0x1a5416d86698cd2 0x5dc22c861f08f6 0x15c42b981990aba 0x22642cf85370ace) (w 0x1a8437c86b10db6 0x27c422b84ed0d3e 0xb6e1c184930bde 0x109c3ec832b0829)))))) (q (q (q (q (q (w 0x1f544f682db0842 0x1f6c3d287d30e22 0x1f8416b833f0fba 0xb6e51c87e5110e) (w 0x165234fc4590ab9 0x1b6e2ae8565048a 0x1f5a388c8a70b3d 0x16ec2f342db85b6)) (q (w 0x1b6438988a78fa2 0x29941bd46af8d5e 0x1abc23d82d906e6 0x291c26d84d708b2) (w 0x112c16b8703064e 0x2264210898e8d5f 0x17bc34b86f108ae 0x1c4e2dd87d08db3))) (q (q (w 0x1c2e386870b114d 0x1abc3ea83830db2 0x17bc44387030896 0x1f8451c87e50926) (w 0x1abe16d87e70fba 0x1f5a36cc32b1331 0x1f9c36c87d90d5e 0x276a16dc2d705b6)) (q (w 0xb6c16b87030722 0xdf452946af9472 0x147416d870313b6 0x109c35787dd0faa) (w 0x1f942f485ad0896 0x12d40c146af9472 0xd44120892b0a82 0x271c2b085d50696)))) (q (q (q (w 0x241414a470d8af2 0x179c38b865f0caa 0x17c414c87d10b76 0x27b42ec851d036a) (w 0xd241a887d509b6 0x1c343f289db0722 0x1c0c3d386af0fce 0x195616d82d70fba)) (q (w 0xd440df81d50a8d 0x197e4fd841500b6 0x197a357c9c1059d 0x1f6419584db0f4e) (w 0x1c0c16b82db0caa 0x56c10e872285b7 0x197e350868e8cab 0x2932386ca3b0bcd))) (q (q (w 0x1f72453c7e1110e 0x229c3ee48f791ee 0x8840da8a60914f 0xb6e51a82da9383) (w 0x27062d689c10f11 0x174a16dc2db0fad 0x17c19c49ed886e 0xa4a51ac4d909ae)) (q (w 0x221c52e470d8e1a 0x1ab251dc7dd0fc2 0x1f9a33cc87b0cf2 0x1ab621084270ba6) (w 0x27fe2f389ff0811 0x6fa526c4910a85 0x241450d4a6183ae 0x1f4432986a10d1e))))) (q (q (q (q (w 0xb6a347c44b1382 0x1a3c3f346a1947e 0x24164be85c68d1f 0xd2c3ec85d90d1d) (w 0xc4c35082d70656 0x159426b805f14c2 0x1c0c16d890708c6 0x12a42a042db8f4e)) (q (w 0x1a8646e85e68d1f 0x642232c17308c9 0x5b40c9419182da 0x11a60b984688327) (w 0x7020dfc16f037d 0x5bc0e141c182de 0x8c60b882308387 0x8b2117c171045d))) (q (q (w 0x5c4465422d82e2 0x173e1ee85ce8f4f 0x2262465c17114c1 0x11b425148998bde) (w 0x15d623885748947 0xb7a464c5af1191 0xb0c19142df8582 0x129623684a48647)) (q (w 0x15da253c46d094d 0x11bc279457788e2 0x13be23784ee89e7 0xec21d7c2c5075d) (w 0xb0416e43b1858a 0x117e0b5845e85bb 0x118222ec16b08b9 0x17c44bc446182d6)))) (q (q (q (w 0x25e62258a1a91bb 0x24ca450c5ef1141 0x16b450149338b5e 0xc8616183209383) (w 0xc52494c1731251 0x17cc4f843158586 0x280e0038a2293e3 0x22fec5fd0001)) (q (w 0x17e400045ff8bfe 0x62fd80008bf3 0x5da2fdc61702ed 0x186c0bb46178c32) (w 0x186e30e81768c33 0x74a0bbc61f02ed 0x18dc11e41d38c46 0x187633182ce847b))) (q (q (w 0x179a167c667059d 0x1bdc11e45e78e2e 0x187e37e86a2847b 0x17e2311c6fd0cd9) (w 0x1bfc30b45f98dfe 0x187637f861c8c2f 0x199230cc6ef0c31 0x1b4400046378dde)) (q (w 0x186e368861a8003 0x183a167c6d1059d 0x1a54342460f8d2a 0x17f634a85fc8cc7) (w 0x1832332c6950cd1 0x197431a460d8cba 0x17fe32e85fe8c6b 0x3a0b6c16d001d)))))))) (q (q (q (q (q (q (q (w 0x5cc007417b82f6 0x58e0b1800e82e7 0x3a0b7c16f001d 0x1eec007417182e2) (w 0x199e3c3800e8cbb 0x3a334c7bd001d 0x1f0c007466d8f8e 0x1a563b3800e8d0b)) (q (w 0x3a351c7c9001d 0x1c8400746d18f7e 0x1e0038182801f 0x60a005c00b0305) (w 0xb1c22f400d801a 0x1176163845c8307 0x60a22fc2c708c1 0x11ac22e418388d6))) (q (q (w 0x117e235845e88bb 0x24a2230c3530a79 0xb641b9453d80b6 0x19de48486768ddf) (w 0x7840be84bf0a91 0x1c0b846f78a16 0xd5c2a346fd8016 0x126424d88e88dff)) (q (w 0x1c8636b85348e2f 0x9723b3c32d0835 0x14044ed47878c86 0x1ef61e889f28f77) (w 0x1efe2af83d30ac9 0xdcc3e1c0590679 0x78428547c786f2 0x293a285c5410a92)))) (q (q (q (w 0x249c50787c98d86 0x1422494c7df0fc2 0x244a4f9c5d703ca 0xea434f4a1b85de) (w 0x287650e848c8d3f 0xf12511c459141d 0x17fc3534a3f819a 0x288a532c18314c3)) (q (w 0x23ac3ea4a238d86 0x244a533c3130632 0x29a6005800d000e 0x1c3a535c3a90ac1) (w 0x1f7c3f0892709c6 0x29b62548a108e1f 0x244a390c4e30e41 0xc52537c3e905e2))) (q (q (w 0x28a42e34315875a 0xc17b8378875b 0x76c2864a7180b2 0x29d626b84df14e7) (w 0x127c25081cd11d1 0x14c429a85c51192 0x154253bc6d30e02 0x199435c4a798ace)) (q (w 0x29ee35b84a28d73 0x106a53eca6108b9 0x24bc5074a7f8662 0x24be2b4845b1132) (w 0x24a4456845b0fb9 0xc4c1b787df08d2 0x1f8c2d484151156 0x274452289129503))))) (q (q (q (q (w 0xabc0a04a838826 0x23a2543c769150b 0x174a275c4ed09d6 0x29d24f9c58513e6) (w 0x9342c84a758662 0x50c05e80d89513 0x9c1f440d9828e 0x2a3624885409517)) (q (w 0x1a2c4498a8f8b32 0x174c54485d88d17 0x187433782de9513 0x21ec1b4849f002a) (w 0x1c54449867d0b32 0x2a461c1851311da 0x175c549c2af0ed1 0x236c22b84210852))) (q (q (w 0x1f841c185130e2a 0x132c0e584f2952b 0xabc2ec4a9789a2 0x1da421085011533) (w 0xaa45344a9b8852 0x151c25681dd153b 0x174c2ea83510a82 0x1abc1d84a9f8a02)) (q (w 0x150410d83a08d5f 0x2802550c4ad0a86 0xb7a500c5190632 0x144c1b4887b002a) (w 0x71c14a42df8706 0x175c0bb87d10532 0x1e943ed85670ada 0x1542551c4210b66)))) (q (q (q (w 0x101422e8aa30802 0x19bc35282df0632 0x128424f861d0cca 0x1f6c29885350926) (w 0xe0c21184250fa6 0x23b449b85e70c12 0x226c36987150cfa 0x29a216fc5b30a26)) (q (w 0x162c16a82b31542 0x144c1c18a528803 0x2a860ce84a294a7 0x153c551c89f0b32) (w 0x2a5c476889308b6 0x187431b86b70d96 0x26c418c8a010756 0x132a2a7c5b3144e))) (q (q (w 0x13d43ef831908b6 0x110c16b4a9789c2 0xabc2ec8aa58882 0x2a5a553c1570ed2) (w 0xc4c2034a978b66 0xb6c23183a909ae 0x2aae2d987149553 0x1f82556c3a907d1)) (q (w 0x1f92557c71314a6 0x2ac63ea87e105be 0x1ab4559c3d91511 0x10842a68ab109c2) (w 0x1bac2b38a909563 0x1f4c3ed889b152a 0xc643f085130fce 0x138438187df0b6e)))))) (q (q (q (q (q (w 0x241a375c7e30fca 0x10143ef8295036a 0x179c54886090632 0x109428987d30fb6) (w 0x229c23985bb0846 0x1f442b382990b76 0x1f8c37586ad0bb2 0x108421284231562)) (q (w 0x1f543f287e1155e 0x8742a344058fce 0xdf41c287230847 0x109655588db08ae) (w 0x28ca356c3d713d1 0x27a63eb86eb912e 0x2aa44ed4a918a02 0x2abe5538788952b))) (q (q (w 0x2ac610d821514d1 0x10143f38a91155d 0x1ab454444058fb2 0x2abe15785d69523) (w 0x115c1c0837f0a9d 0x6642cd454f8a32 0x294a55ac4a10a6e 0xd7c2024ab7884e)) (q (w 0xb7a55ccab707fe 0xb4c2a68a8909c2 0x1f9c52984211572 0x13ba16fc7e5156e) (w 0x2ade2e1861303a2 0x121a55cc6cb09dd 0x109255dc2e70956 0x26f2212c7e709ea)))) (q (q (q (w 0x16642e189bd8922 0x23b444984250ad2 0x115c1be8a2711fa 0x5da212caab11b6) (w 0x184c11b819d09d2 0x27f433285990b86 0x28042a783ab0ad2 0xe041bf84250fbe)) (q (w 0x236c44988fd08ae 0x1f6c55588ed144e 0x1f843f287a50fa6 0xfc4202442585be) (w 0x1f5c51983ff06be 0x67430e8a7a8a9f 0x101c2cc859d0756 0x1c0438386871126))) (q (q (w 0x18dc1d5840694f7 0x2adc27086cb0d16 0xe041bf8a7b0b86 0x146428e837d06c6) (w 0xb2455b43638ad2 0x180435d86cf0946 0x16740e8819d046e 0x224c2e186130b32)) (q (w 0x115c34c869b11fa 0x1f6c2a7856906c6 0x1f843f287a50fa6 0x109428c851d05be) (w 0xd8e22e85528593 0x11a43ee8abb0809 0xffc1af84f5152e 0x2a22212c7e70a9a))))) (q (q (q (q (w 0xd7c3f3840505a6 0x1f5c2a683ff084a 0x109c2108a271362 0x109616f87e10592) (w 0x174c2ec82d30801 0x1f743ef84f51512 0x1da4212851d0a32 0x108421384290fce)) (q (w 0x153416f87e10592 0x118c55d42c986be 0x100605b83b085bf 0x109618283010a81) (w 0x128e2a3830b0a85 0x101a2a7c2df0e05 0x1522200c9790802 0x29ee248868b843a))) (q (q (w 0x100422f836108f6 0x199439186830d4a 0xdf41bf8385059e 0x236c2e184570ae2) (w 0x1c544e6890911fa 0xbe428e88ed144e 0x153c38187e70fba 0x1f4c3ed84c309ea)) (q (w 0x1f9a167c4e10fc6 0xf3416b85c30a02 0x1d1a1b0c4e10796 0xd84518840187e2) (w 0x2dc1c0837f0d5e 0x23f446d840b08ae 0x280451387151212 0xb3c3ef85190632)))) (q (q (q (w 0x2a52167c7d30fb6 0x242446d845706fa 0x29a1b0ca270e2a 0x123c3918025003e) (w 0x244c22b82f1070a 0xcbc1a783490d32 0x118c55484d71212 0xb5c1b0851d0fba)) (q (w 0xb3c16d83b50782 0x1f8416487e30fca 0xc342a0401f94a6 0x236c22b837d06c3) (w 0xb7c3ee851d0e2a 0x1f8416787e3003e 0x7e3f282c914a6 0xdfc35783cd151d))) (q (q (w 0x115c05b837d0702 0x224c48488db0816 0x28044768a270e2a 0x7c3ef85190632) (w 0x1f943e987db059e 0x7e52987e10592 0x1f5a164c4630db5 0x118c26b401f803e)) (q (w 0x167c11c8574859f 0x15fc1da855c86ff 0xdfe1bf85988a9f 0x10122bac2af057d) (w 0x7c2138a310802 0x7e1af83ff0fae 0xe82200c5810abd 0xb542a085431562))))))) (q (q (q (q (q (q (w 0x16642488a8905a6 0x17642e98567049a 0x55c3c444058fca 0x23b44498aa2951f) (w 0xb6a54ac61d0d6e 0x167254bc2d7076e 0x187435b85991542 0x2a8632a87888d6f)) (q (w 0x13b429a81cd0b89 0x11742a9823502ee 0x166424f86650d4a 0x24dc2b489fd156a) (w 0x289c47e88ed1126 0xa8a551ca4f0c0a 0x171453b8237039a 0x244a151c56913fa))) (q (q (w 0x1a4c21a4a77823e 0xea42ae44358c6e 0x154405c83ae8d27 0x1bc449e80b98aa6) (w 0x23fc34085690d6e 0xef416f82da8d6f 0x1adc352845c85bf 0xcac44b46b78cca)) (q (w 0xcac26b4aa9882a 0x154416b845909ee 0x1d1c55483a90766 0x2ac6378893d1462) (w 0x244c17889d30919 0x105420c8337023e 0x1c8c1cd8544956b 0x1e240df815b03aa)))) (q (q (q (w 0xcac26d841b00b6 0x2ad41d982d709ee 0x2ac42cc8491156b 0x15a43b486b705f2) (w 0x1f4c3ed84330862 0x1f7c16f87e30842 0x1f7428987e10a32 0x264235bc7d90a3a)) (q (w 0x1ada558c4f51566 0xb7c55887e7085a 0x14643ee87e10fbe 0x1f643f2851d0a26) (w 0x1ade3eb8421003e 0x106c1df81211225 0xa9c0054ab3882a 0x121c1788ab2957b))) (q (q (w 0xd9c1898ab508d2 0xbe41c0849105fa 0x15342b48a950b32 0x23b444987d30fb6) (w 0x11cc29187150cfa 0x2ad607583e89567 0x47c48983fd05e2 0x106416882d5065a)) (q (w 0xef416f8a09082a 0x1f941af8ab30fc6 0x7c3ec87d70842 0x1da421684310d6e) (w 0x11c1914ab38866 0x11dc22d836b06ce 0x19cc34084550172 0x166424c863711fe))))) (q (q (q (q (w 0x24dc3e987db0ad2 0x1c5433e88ed1126 0x29a191c42d0862 0x2ad43a34477869e) (w 0x11541b3815905b2 0x17408f87891226 0xef420a84190626 0x19ce21987690842)) (q (w 0xe041c183231529 0x10b421887d30fb6 0xc8c3ee46818ad2 0x19cc3f187e51566) (w 0x1f5c35b87150cfa 0x14d2191c01f0fb2 0x18dc27186570546 0x1f8444c849f1546))) (q (q (w 0x15a42cc86810646 0x10c421686730fc6 0x1e943e987db0866 0x1f5c00f87d90fca) (w 0x23f447688931136 0x181438a867d144e 0x10d2151c6b7149e 0x132c2b58317151e)) (q (w 0x2aec3ee845b0aa2 0xea41d982d705f2 0x14043ef84691412 0x1f6c20284e109ea) (w 0x10843f2835f0fa6 0x23b444989370fae 0x1f9c35b8a271362 0x153400f87d90546)))) (q (q (q (w 0x14d41018574862f 0x1da421a83470647 0x1664131849f151e 0x224c3e987db113e) (w 0x1f9c527860511da 0x175c5478a92868f 0x1f9c21083470ace 0x138419143478706)) (q (w 0x2564544876904c6 0xe0c1a383cb085e 0x1f942a683170fc2 0x181447688930842) (w 0xa8c3f386b7149e 0x3ac51942a3803e 0xc8e1f4831794a2 0x17422a836705b2))) (q (q (w 0xef420a84190626 0x1c5433e82a30fc6 0x1f643eb84210d6e 0x2ac43ef42a3803e) (w 0xd1e28985190fc2 0xa641b3c21d057d 0x23f444f85c704c6 0x29ec2cc442f944e)) (q (w 0x15d64768893086b 0x1e2427086550a8d 0x10d437988fd0b86 0x1f841be83850e46) (w 0xb3405c44358ad2 0x187c365845d156e 0x5dc2fd86190cc6 0x16740e8819d046e)))))) (q (q (q (q (q (w 0x224c30985c30b32 0x1a6434d893d11fa 0x15a421a84570d2e 0xb7c3f187a50fb6) (w 0x14743ee85190fbe 0x233205cc7d90fc2 0xd1c47d84ab0612 0x1f7c16f80b90fce)) (q (w 0x1f9428e85190fba 0x29ba05cc7e10fb2 0x106419680c9062e 0x29a1a3ca09082a) (w 0x3f44fd835900aa 0x120c1f48897062e 0x28c43a383471422 0x112216fc3bd05be))) (q (q (w 0x2aa41a3c9c90242 0x28c418b8747066e 0xb6c16882d313f2 0x15742b082df08ca) (w 0x159c2b487e3077a 0x115c1be85bd085e 0x23ea16fc71511b6 0x13d4211442f87e2)) (q (w 0x10142808896886b 0x10162a68a310e8e 0x101421f8a8f0ed1 0x225a202c8ed1126) (w 0x10d42ae8465153e 0x1f8c1de85750ace 0x1f9c5188747080a 0xdf41c2872305be)))) (q (q (q (w 0x2e438a88db08ae 0x1f941af8a530fc2 0x7c3ec87d70546 0xb2416982da803f) (w 0x19943668ab68173 0xb4416983468547 0xb7e1de82db066e 0x23ea1a3c1d7037d)) (q (w 0x159c2af440585ce 0x18de0ab8a868aeb 0x195e24783050911 0x6fc002817d0321) (w 0xb3c4838337045a 0x15942ae82450b96 0x19ce23188fb0cae 0x29a42c082a90ba9))) (q (q (w 0x13d425182130432 0x28d2340c5b90fbe 0x1ade23182cf0696 0x7c3f185b50fa1) (w 0xb6c18183228d97 0x1743e885b90fbe 0x1b2c1de8419082a 0x1f9a191c7d7003e)) (q (w 0x16d43f185af0d02 0x13c4166837e8d03 0x8e430086cf0dda 0x22642cf81cf0332) (w 0x1a6c30288930a6e 0x124c22b89f10d3a 0x1a043f0838306ff 0xef433988fb0fba))))) (q (q (q (q (w 0x16e43f187e70fbe 0x1e943ed85b50b5e 0x2332339c4210bc2 0x1f42340c309061a) (w 0x7c3f283230ce6 0x1c4c3ec43238fae 0x244a00fc01f0646 0xf1a191c0eb01d2)) (q (w 0x142a1e3c41b0196 0x42c4794673861a 0x166a34ec4190ac2 0x241e246cb8a5e) (w 0x12ac28547138672 0xea42aa495985a2 0xc4c20d49f18832 0x10f421c82d69467))) (q (q (w 0x137c1ab8a7294a3 0xb40c84a6f89ae 0xea418989a0805b 0x121a4d0c4190836) (w 0x1502016c489005a 0x135a539c4f70736 0x12cc16b4a7b89ee 0xfbc1f582d6950f)) (q (w 0x6fa54ac7d71527 0x137c27f8a9f80b6 0xfd416b44ff89ae 0xd4444143f587ee) (w 0xf1e1e3841487ef 0x2a8e27e892b0bb1 0x1764554c4fb05ad 0x2a8c54f84de9563)))) (q (q (q (w 0x47c20c4a9f8836 0x2ace13b82be9547 0x176233ac32b0ce9 0x29a255ac4fd0566) (w 0xc5255fc2b10566 0x2afc2eb43158756 0x2b0621084290ed2 0x1da200fca39003d)) (q (w 0x2b0e2108429156a 0x1052562c8fb138d 0x271a563c357069a 0x2b1c5494ac98876) (w 0xd4416b4acb877a 0x2a4c5658ac8959b 0x2b2e28185d49593 0x28fe2ae8a3f0abd))) (q (q (w 0x221a377c3130ddd 0xc9c475846714f6 0x29bc16a83c6959f 0x6ac25e4a7594ea) (w 0x2b4e27b82d695a3 0x121a56ac5670b4d 0x12c18f4ad785d6 0xc7e56b87d68097)) (q (w 0x6fa56cc3cf1155 0x135c02b8adb83b6 0xddc475846709be 0x23c046891295bb) (w 0x2b8627e85d495bf 0x2b8e1ee83d31155 0x29d24f9c9f305ad 0x294420d4a758662))))))))) (q (q (q (q (q (q (q (q (w 0x23ac19386ea95cb 0x1f5c573c01f0faa 0x166429285c295d3 0x13ec5444aeb8ad2) (w 0x1f9c51b8aed85ae 0x226c47e889315d6 0x115c34b86990d36 0x16cc3f2830913ae)) (q (w 0x2ba41be87e10fc6 0x2b7251bc7d91472 0x1d1c56ec897064e 0x115c1be87d71462) (w 0x2aac46d801f0faa 0x1f6451b87e3110e 0x2b3e56786ea946f 0x115c3a3837d15b9))) (q (q (w 0x1f5455588db1462 0x1baa56ec7e3003e 0x2b3e5678ae98722 0x2b7600f87d515ba) (w 0x137c577c05706ed 0x2b743ec4af1866a 0x182a51bca370fae 0x22b41d4869708b2)) (q (w 0xc244eb8a8108ae 0x229c17588eb06fa 0x15a42d4801f0faa 0x1f5419887e50fc6) (w 0xf3c576460b803e 0x2a0618489d71156 0x119c17088fb153d 0x2a0419888eb06e6)))) (q (q (q (w 0x7c3ea860b0fce 0x2a061eb8ad88c17 0x226c47e889315d5 0x115c34b86990d36) (w 0x28e430587d6953f 0x225c37a460b946e 0xcc447583911502 0x226a56cc01f0faa)) (q (w 0x15a42e18701159e 0x138427a87e70b52 0x1f9456c846709ae 0x28dc19887e31472) (w 0x1f5c305801f0faa 0x28de1938a7a8c17 0x106c53dc0cb1505 0x642541c3311156))) (q (q (w 0x6941bc8acf804a 0x11a456b82eb091e 0x2b6600f87d50c16 0xbac4568399143d) (w 0x2b5c56c830b1472 0x7c3ea860b08d2 0x184e2b4861295b3 0x1f5a56ec36f0829)) (q (w 0xc2c4564ad995b2 0x6433782dc95d7 0xe242b5847d0c3a 0x23dc45384930716) (w 0x7c3e987db0fc2 0x6647689cd0fba 0x16420383171559 0xc5e1b983790626))))) (q (q (q (q (w 0x11ec2488aa10a91 0x145c18b8aa185b2 0x1f5422b80190fba 0x226c34b845b003e) (w 0x23b44e687150cbe 0x16c43f287dd0a2e 0x225a556c7e30fb2 0x1d1c1b98aed864a)) (q (w 0x645508af39462 0x116c00f87d508ae 0x23b44e6889b0d2e 0x16c43f287dd0a2e) (w 0x115a00cc7e3155a 0x1a5c00c8aa186fa 0x16c43ee85171136 0x663ef87d70fc6))) (q (q (w 0x6230ec61d0cdd 0x6651c860b15b2 0x111a305c2ad1539 0x62423e4a9d85a6) (w 0x252c2cc41898936 0x2a7c29385290b86 0x10fc55745278ad2 0x182c2eb45298ed2)) (q (w 0x2b7c18983769297 0xb6c1d483c11382 0xb5a54fc31705c2 0xb8c48982db0776) (w 0xb944894aad85de 0x28e651c87e495b3 0x14a257ac34b13a9 0x288c456452982ae)))) (q (q (q (w 0x299c18b83f10d1a 0x115c518837d0e8e 0x7c3ea82eb144a 0x2b9a346c5970fc2) (w 0xbac231889515d6 0xc5a511c01f0faa 0x1a5c32f845706fa 0x1a32512c89b0e2a)) (q (w 0x16b451187df124e 0x6451c87e70b2e 0x288e5508af28d1b 0x249c2d5889b0d2e) (w 0x1f641de80b90fbe 0x165c00c82eb0d1a 0x7c3ea87e71472 0x66410640b98fae))) (q (q (w 0x1c3c2718533039a 0x19ac54f86350fbe 0xe3c1c4838b0e46 0x197c22b859f06fa) (w 0x15c434b86d30de2 0x16b4453889b0e2a 0x7c3ea87d30fb6 0x1f843ee8493110e)) (q (w 0xb7c53b8448841b 0x291c20f82d105a6 0xef419882db1156 0x15742b388a685bf) (w 0xb7c3ef84650b56 0x1f5410687d9077a 0x6451c87e7003e 0x22b205cc7d70172)))))) (q (q (q (q (q (w 0x118c44a820d861a 0x16dc51242df85d6 0x18d600f87d505d6 0x1a5c44d85b90fa1) (w 0x249c31a87d91446 0x165c17582df0fbe 0x7c3ea80191472 0x1da421f8aa285bf)) (q (w 0x2b7c1e1878902ae 0x1a3606484188c6b 0xb7c3eb470f8ac2 0x1c2e385869685bf) (w 0x46c22c86930811 0xc5c16c878911ee 0x229c38a85670cbe 0x115c1be87d10b76))) (q (q (w 0x221c00f87d50e16 0xb64521837e8d27 0x119451d84c30662 0x22642b3855d08b2) (w 0x1a5c34d86a91126 0x1f842a687a50fb6 0xdda1bfc7dd110e 0x1d1c391863515da)) (q (w 0x115c518837d071e 0xef42de87e106fe 0x7c3ea86930fb2 0x1c5432f840a86ff) (w 0xdfc3eb46938236 0x6451c80b905be 0xb7e19a83768173 0x15721bfcadf1226)))) (q (q (q (w 0xdfa34dc3b50af6 0x2b7c1cb837905ca 0xddc1c98a9685cb 0xb961988adf05ca) (w 0xb6a1bfc3271121 0xdca385c32714b2 0xe444ba47a5864e 0xe54259850a9123)) (q (w 0xe544ec497585ae 0x28961db855c9447 0x13d434086ad05ad 0x244c012848e8d03) (w 0x23ac3e183789477 0x2b7c50f47c385d6 0xc8c50c83c11487 0xbac47588b10652))) (q (q (w 0xc5c3ec432385aa 0x289c1f183bd1212 0x1f7423285170db6 0xff43ef85ab0646) (w 0x6416882d50e16 0x28e42cb801f0faa 0x2e457486eb0fce 0x151218bc01f0faa)) (q (w 0xc341fc432389c2 0xc5e18b87d68dd7 0x1c2e16882e10f8d 0xde237bc34d0ded) (w 0xb5c55683bb1476 0xb6c2318a3715e2 0x28ee120822c8777 0x283237bc6f713b5))))) (q (q (q (q (w 0x153c16b4a59895a 0x276a533c50108ca 0xfa21ddc4f50776 0xde456f83c101d2) (w 0xbac53389da94ef 0x1f5c1cc83bb14ee 0x28c452a87470e46 0xeee00f87d50b2e)) (q (w 0x874533c4f50945 0xb441bc86350f8e 0xb843eb4a97872a 0xeec52a8723152e) (w 0x1f5405c8a39062e 0x12a00cc019003e 0x26c430284cd092a 0x116c5138a4f1252))) (q (q (w 0x16a400f87d30fb6 0x1f7c3f084e3124e 0x11ec248850a8097 0xde41bb82d9064a) (w 0xc5e1e18aa28173 0x28641ddc3cf0791 0xde402c89130046 0x286224ac2eb11d6)) (q (w 0x6fa3edc0cb0186 0x2b0c26b84d9066a 0x834243492989ea 0x28e63788598841b) (w 0x2a2616a85011511 0x17642c5850314d1 0x12ac55f8ac105ae 0x10a43b48421095a)))) (q (q (q (w 0x2a7e0cf8190952f 0x2332550c35305ad 0x2afc16d84b7072a 0x13d44c885d90ab2) (w 0x10a43b484211252 0x14044e389da85b7 0x153c385892985ae 0xb5419e470b88ca)) (q (w 0x1c2c52b892914e2 0x15e445387e48e17 0x29ec20a49298ace 0x1c3252bc32511de) (w 0x23bc08587d10b72 0xa640f282210a12 0x1f542e985d70abe 0xc7a538c7df003e))) (q (q (w 0x226c36985310922 0x2bca18fc92709c6 0x109c3ec87d705d6 0x29ee00f87d50032) (w 0xee616b83b91545 0xc7a53dca7b0fcd 0xb5c54087df08d2 0x29543918393072e)) (q (w 0x6421387d908aa 0x1f8c2d4801f0faa 0xc7e3f08a7b0fce 0x2b7c265811f1465) (w 0x26c42a380b909c2 0x23b45138655139a 0x12c22d85170f12 0x2a0c53d87df0fba))))))) (q (q (q (q (q (q (w 0x16a4218842d0842 0x1da452a87230fc6 0x1f9c21387d90866 0x2e600f87d50032) (w 0xb5c3ee8a810095 0xe641c98397063e 0x1f5452a87230172 0x1f64218842d003e)) (q (w 0x1f8c00c87e7084e 0xde41998a1a8097 0x225c3eb40b986ee 0xbb43eb431f8726) (w 0xddc1bc83331226 0x1da402583171486 0x1f9c21387d90866 0x7c3ea80190842))) (q (q (w 0x1d1c18f87228097 0x12c00f87d51462 0x12543eb404b94aa 0x1f5a18fc01f0faa) (w 0x1d1c06886370fb6 0x12c210878902b2 0x1f5400c84290ed2 0xc7e3ec831f003e)) (q (w 0x1f5418f839313d1 0x2afa18fca1f003e 0x50c05580a70352 0x1f9224ac9d100ca) (w 0x159c45387d707e6 0x28c43a382af0bae 0x6421487690842 0x1f8c18f85b30096)))) (q (q (q (w 0xe4c44b431f8fb2 0x1d1c3eb82eb14ee 0x18de00f87d51462 0x175c38182b30a11) (w 0xe5c16b857f0ba6 0x24a455747038726 0x108431b87d10b76 0x12c00c84290ed2)) (q (w 0xc7e3ec831f143e 0xafc13b826f1335 0x1084157821d0bae 0x643ec84290ed2) (w 0xc7c0258a310e8e 0x229e54d87d88c6f 0x1a2c1828a970e15 0x18dc16d88a70f8e))) (q (q (w 0xc7c52a87230732 0x108400f87d50fb2 0x2e216dc04b0032 0xc7e1bc82e30772) (w 0x26844f9811f15b1 0x23dc49b89b10fca 0x1f7422d88ed144e 0x249c16c85b1063e)) (q (w 0x295c1bc84950fbe 0x1f5400c84211506 0xee602582db003e 0x51c57181e70a11) (w 0x1e241578aa70a52 0x28c43a382d701aa 0x1f541dc8393072e 0x108402582db003e))))) (q (q (q (q (w 0x34454243b98032 0xee4294cadf023e 0x1d1c02580190842 0x7c3ea82db1462) (w 0x29c42dc89288773 0xb9444384650fbe 0xc5c31a87030172 0x1f541dc87e30fa2)) (q (w 0xb6c5478769003e 0x2e600c84210096 0x26c423d89bd0995 0x116c4768a27139a) (w 0xc4c16c87dd0a2e 0x1f7c1bb8379063e 0xb9600f87d51506 0x1da451885290e8d))) (q (q (w 0x1954056431f951e 0xc5c48980310f12 0xc7c24a82e50fc6 0x2a0c52b87df0b72) (w 0x1d1c05c83990fa2 0x1da400f87d51462 0x108402582db151e 0x4f200cca1f0032)) (q (w 0x16844a5401f854e 0x161c2eb404b896a 0x140c10c8a690c16 0x2e602585410a92) (w 0xb5c30583570ba9 0xf5c18684b50b42 0xb962808a9485b7 0x1f9405c82db0a82)))) (q (q (q (w 0x1f9c2f987e10be2 0x283430540b98bda 0x275c02582e50bb2 0x17cc3f085f10fca) (w 0x12e05c85ed0fce 0x175a05cc9d70ba5 0x16042ea42db8b02 0xee633e86c4863f)) (q (w 0xa5200cc04b0031 0x190c12f404b8c12 0xb5c1ab8540892b 0x174e0f085d48a53) (w 0x164e2d383d90b25 0x1302305c105028d 0x13aa31ac30d0356 0x1d231bc5730ae2))) (q (q (w 0x118c4564655869e 0x1c2e23184de8e07 0x22c2391c2a10b91 0x1f464ef82ed079e) (w 0x128624f84a109d5 0x1fa23eac50f1395 0x16ac4e247d98b5e 0x45c08c85fe8fbb)) (q (w 0x1f862dd8a628fbf 0x1eaa3f2c39b121d 0x1e2a3f3c00d0016 0x14843e748a782b2) (w 0x23de0ad8724915b 0x9454f490f8f16 0x1fe428a87ce9227 0x12344898549124f)))))) (q (q (q (q (q (w 0x1fb418483790fea 0x24a6181830d115a 0x24a44a5c51f0f9d 0xf641e7870e9253) (w 0x2862387c7c707ae 0xff41fc80e90782 0x1c3e16a870e8f8f 0x146c3e747c78f8e)) (q (w 0x1c3f347cf8fee 0x1fd64a587f48fcf 0x1fba4a5c5410952 0x1f3c4a584f71526) (w 0x58434587249297 0x12443f788970e92 0x170c38388930b32 0x15a42f085dd084e))) (q (q (w 0x138427b84f50ffe 0x1c92383c7fb0f9e 0xeac151838d043a 0x1b2430f845d0aa2) (w 0x170c22b8345156e 0x24f447e88db084e 0x166437886f30df2 0x17743f987eb0ad2)) (q (w 0x1f3c26185e50bc2 0x150424887fb0a46 0x1c1c4ed84730a8e 0xa8e494894b0ffa) (w 0xdcc1a2c8ad0fd9 0x1ffc3408a890696 0xa8e3e7894b0546 0xa8c3f889f70689)))) (q (q (q (w 0xf3c2ae42a38f9e 0x28dc1a2438d87b2 0x1fd4231838d05ae 0x249c3e789290546) (w 0xeae0ab876a8547 0xe32379c39911ed 0x1bcc49346f988c6 0xa8c45687ed0f16)) (q (w 0x1bce17587ee8547 0x1fd2383c2410bad 0x1d22151c2a30de6 0xa8c1a246f382b2) (w 0xd1627b85468547 0x29c05581a90041 0xaac15387e68043 0x50c05e81468f9f))) (q (q (w 0x6c41888a16817b 0x7842ec47f5815e 0xc3416b48ad83ba 0x1a7e34f8a0e91ef) (w 0x1d2493c35713b5 0x78e09f814103c6 0x24a606189d10f55 0x252e13782730fcd)) (q (w 0x132c45884e10d59 0x251c31f895b0d86 0x277c06e802304ba 0x1d8c08f891b05da) (w 0x178c2f2822902ba 0x9a420983330626 0x225c4c98a930f42 0x245445f898b064a))))) (q (q (q (q (w 0x26344d3845b089e 0x1e1a356c44f0f1a 0x23744ef86fb01ba 0x88406485671236) (w 0x1ab43cf85650aba 0xccc4c6847308ca 0x2a4c3d082690826 0x262c19288971326)) (q (w 0x1ab62278915117e 0xf642cf86390ac1 0x123445884690922 0x246c4e98023091e) (w 0x28643ed82eb01ba 0x264c13486ad0f32 0x104c54988970f42 0x177c4c683250666))) (q (q (w 0x113c45f898b122a 0x1e740da88b88c73 0x12441c8835309b6 0x1c744d182d708d2) (w 0xecc184848f091a 0x291c012808f077a 0xdec03c80551236 0x17943ed88eb05d6)) (q (w 0x113c45f898b122a 0x135c1848aa08d5b 0x57c3b147db93ee 0x1e7410588c29173) (w 0xb5c38e89a30722 0xdec1848079011e 0x1f6c4d385e5148a 0xecc35683bd08ce)))) (q (q (q (w 0x22fc22782ed13be 0x1e8a4a3c9151316 0x1ba43ea8551131e 0x1b762f185df0dba) (w 0x82c3ed89a71232 0x1e7448b84670c5e 0xe441a986ad128e 0xb5c20d871d1346)) (q (w 0xdf418489d7011e 0xecc3cf8a4506f6 0xbb44ef83a9077a 0x251e45f898b122a) (w 0x176430482990529 0x2b7236ec5e30dba 0x25fa4c7c3e913ae 0x25fe2b085c90442))) (q (q (w 0x22fc16b83b31491 0x18e44ca49a1922a 0x275c4e2c419137b 0x245416b83b31342) (w 0x262c1c98397117e 0x105c061891a872f 0x116c4ad88a09343 0x292416b48a18f42)) (q (w 0x105445f49cb917e 0x279615089e493a7 0xbb44ef802306e9 0x24cc4be87dc93bf) (w 0x42c2ef878d0542 0xa542b3890493d3 0x3243c685610542 0x274423381b502de)))))))) (q (q (q (q (q (q (q (w 0x27a44d38a6f09b6 0xd5c3b1841f0216 0x268c4e9842114a2 0x177c4cc87a31396) (w 0x1e7447588bf0bc6 0x24544c5839713be 0xe5c4c5891513b2 0x175c49b8a78920b)) (q (w 0x13343d182990d82 0x13840dd89e50dbe 0x4841ae878d0ec6 0x178c2f2810b081e) (w 0x2341bb46df8752 0xdd24e5c3971316 0x22fa4e9c2ed011e 0x12442a249d9883e))) (q (q (w 0x24640fe847b0406 0x19442b288f1114a 0x130c0dd893308ca 0x25da2a2c9170bca) (w 0xa542b3864b0e02 0x136c23381b50ac2 0x15144d384ff1267 0x10541eb82d706ae)) (q (w 0x47c3c687630542 0x1e8c4ec810b0192 0xb8403c89991346 0x24141b9837705b2) (w 0x23ac45f85e3077e 0x13fe48a83971316 0x274c27f89cb1235 0x13fe1cb898b122a)))) (q (q (q (w 0x1516176808f06f1 0x276c0f280770041 0x2a4c1ec86f70bae 0x26341758411023e) (w 0xde417082d707da 0xe5c2a2891b064a 0x22fc27f8333122a 0x23ec20c44119316)) (q (w 0x10645288972920b 0xc9416b83ed1326 0xefc1bc82e10822 0xccc1cb85451236) (w 0x22fc48a898b09fe 0x25de19289e08823 0x6442b0817f0b29 0x272e243848d08d2))) (q (q (w 0x25da4e9c6f111b9 0xc94061898d0ce6 0xefc208837107d2 0x24541cb85451236) (w 0x262c45f84ff0666 0x276610e892492ef 0xfa40618977120a 0x246c1df841106e2)) (q (w 0xccc1cb89150a8a 0xdc64c588bf09fe 0x18e420c843f12e5 0x264c4ca88bf09fe) (w 0x246a208c91507e2 0x10441df89778a8a 0x22fc1998397122a 0x2712208c4ff1316))))) (q (q (q (q (w 0x104416b88fb0766 0x22fc27f8325122a 0x22843cf44119316 0xefc06485651526) (w 0x1e7c1f588a093bf 0x246c16b89df13ea 0xbb4170891708ca 0xc9448a82d905d6)) (q (w 0x10444c588bf0666 0x26344d383710f3a 0x15943cf48a189fe 0x2a4c06287a1125e) (w 0x11944bb83bf07d2 0xc4c1cb891508e6 0x262c45f8333064a 0x1e7427f898d134e))) (q (q (w 0x228420887a306e2 0x1f1c18689ca925f 0x31410684690e1e 0x246c1df83e91526) (w 0x22fc4c589150a8a 0x1c3c49789168e1f 0xccc1b884111142 0xe5c27f898d064a)) (q (w 0x1bda1b8c8bf1316 0x5844c943978ce6 0x245427fc8970823 0x2682339c3710e3a) (w 0x22fc4c58915148e 0x275c02a84168def 0x1c3e199837306f6 0xdcc38789d70ded)))) (q (q (q (w 0x24541f48673064a 0x2672339c8bf1316 0xdc445f8417023e 0x19cc4c582ed1236) (w 0x294445c46f7922a 0x1c7445f86f70f8f 0x245433982e106e2 0xb843e346f79316)) (q (w 0x22fc48a898b0ce6 0x22e23e3c3710e3a 0x1bdc3e384170242 0x1bde1b8871d117e) (w 0xc9416b83ed0821 0x19cc45f86f705c2 0xdc438e898b122a 0x1bde11485528ce7))) (q (q (w 0x124c2a889430a61 0x17942ef87a112b6 0x18bc46147c78bc6 0x1244101847b0d66) (w 0x1e41ab8a110a8e 0xca44e883770836 0xb8448d82f505ae 0x11cc2f282d905da)) (q (w 0x24641d983bf134e 0x245445f8673077a 0x25d41cb447b9316 0x262c45f8373064a) (w 0x11cc4c5847b1122 0x245445f86730766 0x11ee0118946872f 0xdc438e83f30821)))))) (q (q (q (q (q (w 0x1c741c787c7122a 0x269c3d184e306e2 0x1e7c48c83970f3a 0xea448a88bf077a) (w 0xd4c57843978ce6 0xbb4170891b05ae 0x26344c584d7122a 0x24b451182d68823)) (q (w 0x76c20889f706a6 0xecc23384d709be 0x262c48a83bf077a 0x27da339c98d117e) (w 0x25fa3e3c8ab13ae 0x1e3423384e10542 0x2b8c02d84df09b6 0xd4406182d71236))) (q (q (w 0x291c2f185df131e 0x263420f810b0842 0x1f1c1708a510ec6 0x22fc4c588ab122a) (w 0x2b1c49984d69143 0x1e341eb82a105ae 0x22844e8891b0192 0x1f1c1708a510ec6)) (q (w 0x22ac523841f0216 0x1e8c1cb898d0ce6 0x22fc4c589150bc6 0xb844cc439788e6) (w 0x10443ed45e38f8e 0xefc1de83b308ce 0x262c48a898d0bc6 0x10fc45c4411917e)))) (q (q (q (w 0x246c02a841b0bc7 0x1c744c5837b08f6 0x245445f83bf06e2 0x138429a4673872e) (w 0x1e7410586dc8fb7 0x1b7c1be82f506a6 0x6ec027810b0752 0xdc438e841b0f1a)) (q (w 0xef448c879f134e 0xbb448d84730822 0xb5c1cb88fb077e 0xecc4c5867305c2) (w 0xbd64d188bf122a 0x245417a832509fd 0x22fc1b8871d1316 0x105431c841885eb))) (q (q (w 0x271420a4411917e 0x22fc2f182f5117e 0xbd61cb83710e3a 0x23ec4eb830d1439) (w 0xbac1b889950822 0x24544c582f50f32 0x2aec1064397917e 0xc942348a9305ae)) (q (w 0xbd43cc82eb131a 0x24541d983bd1316 0x1ab44a24411917e 0x262c48a841111d6) (w 0xe5c45f82f50f32 0x136c36987da872f 0x82c0ff84690c4a 0x125227fc79d15ae))))) (q (q (q (q (w 0x16644ca86fb04d2 0x1e844ad899301ba 0x104454988971432 0x121c2478491030a) (w 0xbac2ef879f08d2 0xe5c48a82f50f32 0x262c45f8325131a 0x4942b389d28823)) (q (w 0x614062825f0ac2 0xc34011848d1236 0x265416b88b104d2 0x3743d0899307ae) (w 0x26f454988970832 0xccc20883bd1432 0x1e6417588bf064a 0x104648a898b05ea))) (q (q (w 0x275c48d83bf082d 0xdec47588bf004a 0x1ab44c5891505d6 0x105e17a87990822) (w 0x1f1c23d83bf1235 0xdec20b848f08d2 0x1ab44e4898b05d6 0x22fc20882f50f32)) (q (w 0x29442244417922a 0x136c20d83b306ae 0x198424784690f8e 0x1ab44e488eb072e) (w 0xdec20b8057117e 0x1e6448a82eb0822 0x13fa1cbc98b05ea 0xd4416b8a230616)))) (q (q (q (w 0x1e4475837d0836 0x177c4e482eb06f6 0x1ab41b8871d0bca 0x105c4d18057117e) (w 0x2454175841106f6 0x6144c582f50f32 0xecc3874371872e 0x1e64175841706e2)) (q (w 0x22fc4c5891505ea 0xd241d042f5889e 0x5c6062817086e3 0x107c20d83d11599) (w 0x1574122822c872f 0xef42b244118aca 0x15741228564882f 0x7244aa4449877a))) (q (q (w 0x112411685648393 0x27ec4f04449877a 0x123c0d28190889f 0x27e4227447b890e) (w 0x13fe1f88a50892b 0x135a2efc64d0521 0x12322f1c4df15b6 0xbac2474639861a)) (q (w 0xddc18083968c9b 0x57434a467386f6 0x1ab6175847a82bb 0x175c2ea8357088d) (w 0x1b7e10587268dbb 0x1876160861d05b9 0x15521d3c351074d 0x18bc0fd470f92ba))))))) (q (q (q (q (q (w 0x1f6e114825a8f8f 0x22861e783e31161 0x11ae163846b12a9 0x117245cc2eb0919) (w 0x26c435548bf831a 0x106c1ab84dc9187 0x177c10044dd8656 0x94013848e8bbf)) (q (w 0xfa4173844e922b 0x245e2488532889f 0x255248cc30d0975 0x241248dc1b70372) (w 0xa42482c2d7076e 0xdda497c2230536 0x249456949338696 0xbde18182f69287))) (q (q (w 0x3343d388f70b4d 0x15e447bc55f0aba 0x13ec51d85d4928b 0x251c1c68944928f) (w 0x15e42af855d019a 0x23de1c688f6928b 0x251e26c834d09bd 0x2bc423d83e305e5)) (q (w 0x6040df49758006 0x25d4066822d12ef 0xb441a984f7097a 0x3344a3822d02fe) (w 0x135c19781be92eb 0x1e9c0c085a712ea 0x33447b8947045a 0x1c7247bc55f0aba)))) (q (q (q (w 0x1caa4bac07f0112 0x25fe4ba879100fa 0x624c5c06f015d 0x4343b8496f92de) (w 0x13624c6c8030f22 0xe0c1b4498f89f2 0x26562f98a209327 0x19b24d0c9b90bcd)) (q (w 0x1eb24d1c00b000e 0xda24d3c00b000e 0x344d346778cee 0x1c0058666934f) (w 0x1efc46349b9801a 0x195c17948c78abe 0x2716231848e937b 0x16424e5c4630911))) (q (q (w 0x20c22c7c58f137e 0x1e0a4dfc385071e 0x2ba4e9c4270852 0xc3425f407180e2) (w 0x278627a854293bf 0xcea4f2c6a70305 0x215219dc41f13f6 0x274e4e987750866)) (q (w 0x1ce2338c6711065 0x17524f4c73d0ad2 0xd5403b49f58af2 0x14224fdc0a5015a) (w 0x159c5354a0f86ae 0x286e271879a9423 0x283e2ea8a0f0bad 0x2a941a888fb088d))))) (q (q (q (q (w 0x48420d4a1f87ba 0x145429b4a21866e 0xe8c16883a49463 0xe9616a83a08747) (w 0x28ce046808f0ccd 0x247a521c4930a65 0x12dc24484870602 0x6840cf82be9493)) (q (w 0x175450f85d88343 0x29562548542943f 0x295e28182130945 0x140c52b82ad143d) (w 0x29ae49b855694c7 0x1d02537c4f50ba9 0x25cc3a0416182c2 0x29c618c840a92e7))) (q (q (w 0x130253bc39d05ad 0x17c4654a79861a 0x133253dc907059e 0x109c3ca4a838376) (w 0xc341818894950b 0x21ee33d887a951f 0x8b454ac0090bc5 0x1d8c14c8144952f)) (q (w 0x2a5e2318a969537 0x2a7e0be84c10059 0x6fa550c2eb0f25 0xb5436d4aa380be) (w 0x113c35b83390bb2 0x75c016830505e6 0x3240628aa302fa 0x2a842318005019a)))) (w 0x182c05f09aa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(12,770094),(15,815237854552817804),(16,7674741834561635860620),(22,127558852821160),(29,954875282531164297),(37,15975429839976319500314),(56,7674768869355418689672),(92,139104597410001),(94,990895282651816076),(108,66498742345067553988214924),(109,121508719665298),(145,14631010459),(146,3383607),(174,702641815480746009),(176,10200793105),(177,80273610948643),(182,91819019944070),(183,94018043199622),(184,98416425255046),(185,124804368777350),(187,14905419600110310195234),(188,92918531571846),(189,99515601338502),(193,194621209362531),(196,108203325463027739284398121),(200,11275657350),(201,15436406918),(208,12617851047),(223,11544125578),(224,15704883371),(225,128654404575370),(228,16616688737389691836617105506075492358),(233,124523344187269095199424524),(241,66498447057536491931697290),(262,1117024664487215302),(278,12081062034),(279,16241819827),(280,16241811602),(286,127243722429311588778786836),(293,936862535235272838),(337,909366),(356,76171477315286115515269330),(359,1094504467595583690),(365,1139544311153000629),(366,1468216364308684806),(367,1058460275534053515),(370,1139547611097571374),(378,95),(379,126458200121478),(386,41210997076767720836416920757873041438),(387,1121528813870252208),(394,2332724719933924086383570313297926),(395,1094495670428213395),(399,1139544312226742453),(400,262466865186225991416331452422),(401,1085495067505197165),(413,8634062630277010899082),(418,1085496716772876464),(419,12684976266),(432,132506990543049),(433,916182623507745332878251966514),(435,132503769120913),(440,941365585442832528),(447,1058459725644046478),(454,16309305557),(459,986403230916870298),(465,131955422773392),(466,959381633421082768),(467,1080985420631179408),(469,10469425183),(470,316950433490448339557239455804),(471,1522266157712302098),(472,1522279351851835410),(476,2974031),(477,133055538421906),(483,8929215044004330766538),(506,16711778457),(507,14832795857),(512,1139544311555596466),(514,9335092954321689174215),(520,133605831098514),(523,1094498968963571890),(529,132506990542993),(530,132506990485703),(535,1139532216458207385),(538,1139543212648169617),(548,1094498968963571858),(551,8523382168583801094294),(558,194620672491619),(559,194621209395299),(560,1067481768574460076),(562,15705358563),(563,16242229475),(564,16242262243),(565,245127845437653925773738852358),(571,7674768884196946591880),(573,127008761233542),(586,986406529988247702),(592,20771641885508748347590385332159676450),(593,132506990485680),(594,13282196222757367775272),(595,13282196226605859799080),(622,8670987648569556943002),(629,20771479616325677961960456857401491490),(631,13429734148749316948012),(632,13429788191944845393964),(633,13429788193594314162220),(639,995415928601813145),(645,9298244509318241714380),(659,2596457951153937287622087490125916),(660,8892375600151817486536),(670,1090000867430719627),(674,968388282986668167),(679,1139544311555875029),(698,133605830836341),(699,13724936103172250435636),(711,9150688575525389566132),(713,9298280542513306992820),(743,136355885326525),(745,1139544858761240749),(751,2474726336590210810608000522567694),(753,129207784521866),(755,1945625415956414558),(762,14351864145614343323654),(763,8486466158039661658246),(764,14499438098204019736582),(765,14315123789751604543522),(766,14942159955973048975366),(767,15089733908562725388294),(768,15089887040847405711394),(769,3449143),(770,3481969),(771,3514655),(772,3547451),(773,8117414170877511278732),(774,3350799),(775,3318039),(776,2580767),(777,114852675792889122835365948),(778,3547423),(779,14499591230488700059682),(780,14647165183078376472610),(781,14794739135668052885538),(782,30226244894692669781499910),(783,3187043),(784,11474424285991188971562),(785,3187015),(786,3383599),(789,1364661064025620574),(791,3547439),(794,136355549880497),(795,20771641895413477735266988153133924386),(796,127007083511974),(798,272363433217693967623370620950),(801,3547447),(805,3383611),(806,1040455773166624934),(810,914325292021031050),(811,127008761258150),(814,80273610948709),(815,3514715),(816,127007620407462),(817,3318099),(818,14942313105852063088706),(819,80273610948638),(820,1035908187906162790),(821,15052993570294320398402),(822,1089951383434608754),(824,9298248997517256466510),(825,986402131404865678),(826,1139539913509396685),(827,104878373558647647747260430),(828,1616854393935183942),(829,3481935),(830,3514703),(832,139104396075212),(834,1080944184179867760),(835,3383643),(836,2842935),(837,132506722107537),(838,990912328639078547),(839,1121528814205984976),(841,2596450519885927888721681714733087),(842,702641815480746012),(845,1121529913046393045),(846,6369280803736156874078517545369659),(847,896342341883292443312474710090),(848,1508776252101476446),(849,1116972981198831736),(852,3383655),(854,1040455773166624902),(855,282280555201983913344918634514),(859,73450951463264434129682638),(860,13318999627365622546498),(862,3383659),(863,2973999),(865,3481963),(869,930969599633468180381940777009),(872,1053922586415644778),(874,3088753),(875,1661898639432073310),(876,9335110967620082966728),(877,9298276039463033012434),(878,9335151499467107565724),(879,648580472641036335),(880,3039535),(881,3039595),(885,136355079962836),(887,114363101438023),(889,10200989727),(890,136353670635672),(891,111830139842387969061642295),(892,133606435250389),(894,810746350761476242),(895,1085489020191482032),(897,74962367014719950362837190),(898,8560329705974331457736),(899,1139544860908757171),(901,1094503917571096746),(902,316949526353262664134387187738),(903,15385134060407697850418),(904,38690127778218153752641592),(905,65894353330339971014951115),(906,1927611017446932574),(907,20106703344301110340738612848971055138),(912,2596457951153642117195610324598832),(913,940873120095352194018654511133),(930,684627416971264024),(947,990912328303329419),(963,1950089428668399638),(978,1058460275534569670),(979,12416606354),(981,80273610948662),(982,80273610948666),(984,927821796849270862),(986,117659825176744),(988,981864992377716826),(989,76473708761179823231574216),(990,133605831188693),(991,133605831123122),(993,70730683825120790760251596),(995,15975375790182915981350),(996,1634877041667850334),(998,1135006073687965820),(999,103915124400182),(1000,968387729405624455),(1002,111225898334040836727767088),(1004,8389615670),(1005,11437499272096421175334),(1006,114852675792884724251983932),(1007,123615100291544634567647238),(1008,104575551798932479471476767),(1010,1139543210634641553),(1011,98967590600758),(1018,8597119583838369095820),(1072,136354877939814),(1084,12322920481182758551622),(1085,1914091969341636678),(1086,126457662546031),(1087,1612349146718330947),(1088,1612349146718330915),(1089,14228791500),(1090,113813011112078),(1091,16108011631),(1092,91277957880799342247534609),(1093,15705260155),(1094,2941231),(1095,94017909022854),(1096,132505379938511),(1097,3449209),(1098,1094503917638443206),(1099,14430077081),(1100,1693419988130340967),(1101,1860057023036375134),(1102,1400689860977426488),(1103,38690127778221452690178104),(1104,118211661652110),(1105,131951059673118),(1106,3481959),(1107,442393),(1108,38690127778221452891578462),(1109,1058466873409683663),(1110,139102986313901),(1111,14228791499),(1112,116562125701262),(1113,116562259992721),(1114,954876934080757899),(1115,91277958128501720202207274),(1116,1044962121573064870),(1117,131957099716638),(1118,14631485535),(1119,13060772240176380764199),(1120,91277958146518317734944782),(1121,2974055),(1122,932354533937168400),(1123,9298276039463032791218),(1124,14020088512500382261301),(1125,103915862712458),(1126,1139543212648366288),(1127,1139531662541144204),(1128,1139547611231568050),(1129,103914385932346),(1130,117657543196806),(1131,3121523),(1132,103914385932318),(1133,3514721),(1134,1693419988129865753),(1135,2744623),(1136,707150362641645626),(1137,138553095839802),(1138,3416379),(1139,1134987379708313724),(1140,2028448957264014187371642338213922),(1141,1040449725382910154),(1142,1891582220427968606),(1143,1139531116141191322),(1144,3481903),(1145,11585361489697134043162),(1146,117658147283078),(1147,1121530463943221474),(1148,316949526353262657536512016398),(1149,139103053766856),(1150,3416445),(1151,14315123807345938333762),(1152,131955220668446),(1153,1139547611231699122),(1154,9335146996416699236506),(1155,1094504467595583658),(1156,3416411),(1157,1121524414682103910),(1158,16644055070),(1159,1179702),(1160,16644055094),(1161,11879637135),(1162,127008760782983),(1163,111229772163807114817273904),(1164,136355549880550),(1165,16616688732437931827063051094646210566),(1166,8080597228530393317516),(1167,132505111175335),(1168,9150670557827942449320),(1169,16644964481),(1170,16174882992),(1171,74962293182699961126068424),(1172,7674777865008324853814),(1173,129206173802669),(1174,1135039063399211180),(1175,94905289075238411425980458),(1176,1040445877024571527),(1177,995409880751382670),(1178,136351858401432),(1179,3449203),(1180,3039547),(1181,792727552393306248),(1182,3383667),(1183,132506721845357),(1184,9298244509318241452204),(1185,1085497818096500912),(1186,1139547611231772898),(1187,129207784546474),(1188,113812742193233),(1189,101716369547318),(1190,2596457951153937292122937868648504),(1191,1364621477110235174),(1192,11474370235647693996046),(1193,16616688732438838669006218255830958086),(1194,2028404384168011861222355525255174),(1195,13873000952519625441336),(1196,9298244509318174605513),(1197,1135043453391888414),(1198,3416435),(1199,3088755),(1200,91277958146518317667762190),(1201,55617118538808251510825103),(1202,92368641532038),(1203,2941243),(1204,936862532081139847),(1205,114856992344515369245704252),(1206,111830250549877308759097394),(1207,11437445248142346215474),(1208,136347495784491),(1209,10470227998),(1210,79170139185167),(1211,12148105354),(1212,1558314196654440474),(1213,108202919603130169624551471),(1214,3121467),(1215,113259361722383),(1216,1058466322848465038),(1217,129207784038539),(1218,1058466323318267982),(1219,1044962122311188519),(1220,1139543212648317098),(1221,7674768869354344947848),(1222,113260167282715),(1223,1085496717980573866),(1224,1139544862318485724),(1225,100949475397429835806097422),(1226,13577312605488510992463),(1227,111830139837875022511693879),(1228,1139531116342493384),(1229,136355885498548),(1230,10470162462),(1231,12507342870528068485154),(1232,316949526353262664134387187754),(1233,8929034874177625145458),(1234,139102986403957),(1235,98967590600762),(1236,1135043461982617789),(1237,139104060407989),(1238,94905178363249321801343002),(1239,896305464738883709021490470959),(1240,3416427),(1241,2974007),(1242,761188061149233288),(1243,139102986403949),(1244,98967590600734),(1245,1085497268072218825),(1246,69823804974949734867583110),(1247,131955220422673),(1248,563010432668418122),(1249,1058466323049865370),(1250,1094503917571063974),(1251,1139547611231781084),(1252,1094495120404332698),(1253,1094503917638443174),(1254,3449191),(1255,1040449725315760270),(1256,114363102093451),(1257,138553096110173),(1258,14832730312),(1259,1810641),(1260,16174882961),(1261,9150670557827942711496),(1262,16443343048),(1263,136355080093864),(1264,1139543212648366256),(1265,14228750535),(1266,224308023312483),(1267,136905573728361),(1268,9298248963432396005392),(1269,130870721388698148691918879),(1270,1139544861982810325),(1271,117661570228358),(1272,916142128071627733735354294322),(1273,76473745650166570851860680),(1274,1139547611231781052),(1275,1058466322915647686),(1276,118211594494102),(1277,53199082445646305766228104),(1278,316950433490470860305229135928),(1279,316949526353262681728720977946),(1280,316949526242582217286463668303),(1281,623993417178057513059625566343),(1282,1099011915513651410),(1283,1139544860908822701),(1284,8634067138824709456076),(1285,1135037413930541228),(1286,132506990739625),(1287,9335151511563211866284),(1288,133602609111123),(1289,1085495067773632685),(1290,64987548258139110620332170),(1291,62871522110316104501043340),(1292,1040449725517127830),(1293,1053911039865626654),(1294,8560329696078256980112),(1295,1139540462124204220),(1296,1058466873409249419),(1297,1085485721589465289),(1298,1099011914909573333),(1299,1873567821918486622),(1300,1715941834960519262),(1301,316950433490448339558178996316),(1302,6789090952341408063623),(1303,124524082349806706056069180),(1304,111225898279992691584794671),(1305,932325396946477086),(1306,8707921672962785788108),(1307,1085496717980852429),(1308,1855553423341944936),(1309,12685041810),(1310,316949526353262663584027328538),(1311,9003105606939157643476),(1312,316949526353262661935095496726),(1313,911162559004888583535338512432),(1314,114363102478471),(1315,968389382498762887),(1316,1085494518957547689),(1317,1950088878576943126),(1318,132506990280809),(1319,1909596618937450590),(1320,121510733349021),(1321,4722915984152900370511),(1322,1121528814205984944),(1323,139104395796653),(1324,132506990731433),(1325,129758143275051),(1326,108203325476542386793103430),(1327,94905178255162380384550943),(1328,13097485548602093813766),(1329,139104395862189),(1330,282281160218219458583758716934),(1331,1139543212648112304),(1332,98967590600750),(1333,15532708012446477598770),(1334,76171514199766513923891408),(1335,1139544862318485692),(1336,856691383371008017142481805338),(1337,1085496718383489169),(1338,623994928667413969166757707983),(1339,1085484072456257681),(1340,136355549880488),(1341,8966180598543021482163),(1342,262474119589653374185372729350),(1343,1058466873409659034),(1344,129207314849999),(1345,896305464738883709023101083695),(1346,119855156797470),(1347,1121528814004502732),(1348,9335169527061703000269),(1349,968389378673074311),(1350,132506990542953),(1351,133606435250377),(1352,1139547061408858332),(1353,16711868620),(1354,129207784521875),(1355,8966176092742424625331),(1356,139104060407965),(1357,66496602342589021909401628),(1358,995415378108162204),(1359,9150666051479267770541),(1360,127007486173214),(1361,13624508587),(1362,139103053611165),(1364,1139541013624946888),(1365,15790989451076980949083),(1368,9335110968169972957372),(1369,136901815566489),(1370,1139539913106366621),(1372,14610325769466728251436),(1373,1085494518957662409),(1374,851274898848587915),(1378,9335174031210750632136),(1380,1139547611231641815),(1381,1139544862318100653),(1383,11275657359),(1384,1080992019110232241),(1386,136904768422005),(1387,1044962122311327951),(1389,15906201738),(1392,1139544861915447469),(1393,1103511116020621519),(1394,986399382491603098),(1399,936862535503929483),(1402,14832722120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1433382f10f25 0x141e2430580be 0xf043334aa785e6 0xcac5534aad85e2) (w 0xf0c3334aa785ae 0x2a9c16882e9146a 0xc142b287bf155a 0x2a8423184d500be)) (q (w 0xf0c19b8666860b 0x2411647138e26 0xce43468666954f 0x1b6c12285cb154e) (w 0xba4389855d0aca 0x136455082d305ce 0xba62318305128e 0x324062844f05e5))) (q (q (w 0x263c260444f800a 0xbc4501870502fa 0x160c2bf844f0cce 0x2a8419b83b70aba) (w 0xba416b87bf09b2 0x113e2318305128e 0x170c2e2842b1535 0x1e24290889b0e02)) (q (w 0x159c1f085e90b5a 0xed42a7855d0f46 0xc029805d05e6 0x113c3ca833908a2) (w 0x138417482d70f7a 0x118c18284d9128e 0xba63d08aa10f22 0xed42ae8583152d)))) (q (q (q (w 0x1b6a182c4630f7e 0xc1416b84fb07c6 0xb3c550800305e6 0x1b6a1f0c46305d2) (w 0x118c55683051552 0xf843c982e9059e 0x25fc10180a885d3 0x1e72182c20103f6)) (q (w 0x25d41b583870a92 0xe1e29080a90e3a 0x1e4a1f0c5af149d 0xba6174844f85ce) (w 0x6fc0be85a10059 0xba42bd82d7128e 0x1e4a227c44f08c6 0x118c227855d155a))) (q (q (w 0x15ee2318944889f 0x113c004857d0459 0xba423188f705d2 0xe1c46f83048b87) (w 0x24b43c4819f0346 0x6d40ed80511372 0xc160c289010f22 0x251c16b82e70e25)) (q (w 0x113c0018aa109be 0x118c2e187bf0aca 0xb6417a8304870f 0x17c16789831542) (w 0x6f44dc84b10912 0x15f42bd844f070e 0x118c17485c30abe 0x12c4244819f1286))))) (q (q (q (q (w 0x17c0de82cf1372 0x157c3df857d070e 0x118c174844f0b86 0xba625582d6837b) (w 0xc23d430589ee 0x2b6c1c3c1bd08c6 0x170e1c38976889f 0x8b2346c3c10f25)) (q (w 0x16842ca4705819a 0x16f4382855f0f7e 0x6f444a84630b86 0x8b4002847a8e27) (w 0x240434685649203 0x1a360de84630b86 0x14da4baca630a8d 0x7ec31286d3071e))) (q (q (w 0x2454054871d0416 0x145418583110cce 0x1e74260868d0bde 0x1e8c2bc87a112ea) (w 0x24042af85650e26 0x26e40ea81d90f12 0x6d41c3844f0b86 0x123c0d281850922)) (q (w 0x7660de889508c6 0x6f42bd84f50419 0xe1e23181d909b2 0x157c23181bd1201) (w 0x69426082d30b2a 0x6040de8895091e 0x13641c389470a1a 0x1e4a1c3c46303b2)))) (q (q (q (w 0xe1c25782d70d36 0x7644a381bd112a 0xed43c9438788c6 0xc144dc85830aba) (w 0x123c0d28387131e 0x76426c81bd112a 0x16bc3d141a588c6 0x17c443b41bd8f1a)) (q (w 0xc6443541d98bda 0x113e3698530870f 0x26e22e1c8d70b89 0x2902346c2ab054e) (w 0x1d234dc2650446 0x51c2ec804f06b6 0x84c4dc47138282 0x9c44dc49018432))) (q (q (w 0x6943cf497584ea 0x169c1ec894292ef 0xcf444249439282 0x12d44a0433d85a2) (w 0x298e0378896931f 0x1b4c21089b70a69 0x2a5e1c1889b14a6 0x23d254dca630fdd)) (q (w 0xc3c08480a70046 0x258c1bb4aa187f2 0x225c2a2834b1252 0x275c1eb8aa113ae) (w 0xafc54d813d028e 0xddc06189629253 0xfd421e834b024e 0x51c4eb892913a2)))))) (q (q (q (q (q (w 0x24a615f8a9b027a 0x1da4b1c4fb0bb1 0xfcc3794aa980a6 0x1f9a556c78b0fde) (w 0x243c557c211042e 0x2afe04487ec956f 0x2a82560c56704a1 0x2a8606982d307e2)) (q (w 0x1fc42dd842114a5 0x1fb409e8aa114a2 0x34c3fc89291536 0x1c943a4876b043a) (w 0x275c0ad815902ae 0x1fa415c82bb1222 0x1e2c17a8ab7155a 0xf6c06983fc9253))) (q (q (w 0x2a6e54d86f287b7 0xae41ed8147121e 0x2ab4494878b156e 0x2a860ab878a87b7) (w 0xeae3c583db0755 0x51c0278a9b00e9 0xae4550876b0282 0x24a43c58ab70302)) (q (w 0x1bca1d5c3ab05a2 0xeac550876b01a6 0xb5a1d5c78b156e 0x146c46043db8b16) (w 0x175c1a989dc8de7 0x230618489d7143e 0x1952230c1e108c1 0x15fc4f6405380a6)))) (q (q (q (w 0x114e22987e08cab 0x26523eac5eb0fa9 0x3437e47e18a26 0x24a62d7892e8dfb) (w 0x1f72309c5e90c25 0xbd400c47dd8bd6 0x264e2898992925f 0x2a0a0b5c16b08d5)) (q (w 0xb14357446b8b72 0x263e0be898e8d5f 0x27f2454c5ef1151 0x17cc52949958bd2) (w 0x27b62db8a0093bb 0x1282275c46f09d5 0x11bc31b44a188da 0x1c5e23687168c6f))) (q (q (w 0x2a5a293c5e50a4d 0xc04a45e5889a 0x11344c940938126 0x11ae28d846a812b) (w 0x27724c9c5a91329 0x11444f64995889a 0x149e2ee852693bb 0x1e0a2f2c5f30bc9)) (q (w 0x16542af49ed82ae 0x8c54549fd8f7e 0x294e22d847c9403 0x70a541c3310ce5) (w 0x70e26a805f03b6 0x13020edc6a708bd 0x9aa26ac4890cae 0x21da135c6170c8a))))) (q (q (q (q (w 0x1d9a30bc8630926 0x135a322c90511f6 0x6fa3b3c4d91546 0x241c167805f03aa) (w 0x2a2e12685a6920b 0x2a5e26c89470a19 0x1c005800d0d45 0x26f64de848e9537)) (q (w 0xcd600183350bed 0x17de4218569108d 0x2b2a551c35b00ed 0x268a556c5030b1e) (w 0x3435188e70ad2 0x5ca55bc0070016 0x5ce003800b001a 0x1ff20b6c00d02d9))) (q (q (w 0xc0c4ea4ac38ad2 0x78426c4ac787d2 0x82c38e4acb952e 0x16a45148612959b) (w 0x28442e34a298bd2 0x197c3808a118812 0x2b4e2d687151136 0xeb256cc5110f31)) (q (w 0x6943cd43ad8b5a 0x12c42c94adb8f3e 0x9d42d34add84ea 0x2b9e114825c95bf) (w 0x170e2d485c30aa5 0x169c56f827102e5 0x16c02f89c895bf 0x2bae26f875895d3)))) (q (q (q (w 0x1c005800d0e89 0x281e50385d695db 0x3400580070da1 0x34003816e95e3) (w 0x2c00387b095e7 0x6343f647b1801a 0xf3430e4af7905a 0x169c2e6854295f3)) (q (w 0x2bf610c82be95f7 0x2bfe2ea853b0b4d 0x2c0628f851b10b5 0xafa581c10d0ee9) (w 0x1b8c2a94aff95fe 0x8a42da845b08d6 0x2c16254802c8dc7 0x1b862a986e103f5))) (q (q (w 0x2c14334845b031a 0x5cc10183ab0452 0x29a40dd85b10a36 0x262457887ad0426) (w 0x2c00389a302de 0x15e42c38173001a 0x84c57e8aff0ace 0x124456a4afd857e)) (q (w 0x229449b847d0aa6 0x1944327845b031a 0x6ec58282910cd2 0x29a411485b50a36) (w 0x269c14c898915e2 0x1bf448189a302de 0x34005800702e6 0x1f9c57e82a9055a))))))) (q (q (q (q (q (q (w 0x29a657e82a9055a 0xa5256ac5790b4d 0xe6c16b4aff8b72 0x2c0e08d8b02960f) (w 0x29a410c84b515f5 0x16942a14a6995fa 0x175215eca69057a 0xaec2a145a58b46)) (q (w 0xaf653482bd0b4a 0x63423589b304b5 0x26ce15b8a688b4b 0x26cc53485a30bad) (w 0x168c552815c8b47 0x1c13b8aed0966 0x9d4281800b001a 0x16920aeca6904e2))) (q (q (w 0x269c2d1c22908b6 0x574172802d0cd2 0x1c57889030cda 0x5cc00586fd001a) (w 0x138427a85030fce 0x29a413a827104c6 0xd0c1e686b882bb 0x154c17e819b094e)) (q (w 0x11f424084d10aae 0x116c0dd85a303f6 0x2294478851f0b62 0x18ec4ae863f0d86) (w 0xb960c6822904b6 0x20320aec15d0579 0x1d4215ec5b50b62 0x13c03a45a381c2)))) (q (q (q (w 0x1d8a2d2c1470282 0x1fba2d8c1150236 0x2c00745a38b46 0x1ae62f884568c7f) (w 0x2c00680070cd1 0x268e00689a28fcf 0x237e0fe88df06d1 0x6343e3c7c70bcd)) (q (w 0x29a61cc85489367 0x2bd257dc3bd0929 0xef420c89c9061a 0xf862f583e095fb) (w 0x7fc0fd80450391 0x96c13182be808b 0xa6414188ed0c06 0x2cc11382608393))) (q (q (w 0x65c11c81769613 0xf642c64b0b88e2 0xb451b82e8961b 0x2c3e0c381fe85d3) (w 0x190c2cd84790fb5 0x11e644d85e70de2 0x134c27b89e306e5 0x12a44488b050a82)) (q (w 0x23322c4c17f0b12 0x1e924f1c58d1122 0x26ec16b8a370906 0x163444889e309ea) (w 0x2c4423182e89623 0x171a174c17f0b12 0x23f414985550806 0x17842ee88e512ba))))) (q (q (q (q (w 0x162621f85d68807 0x1bcc3fb818d10b5 0x146c417485b83fe 0x138c2354b138a42) (w 0x232e55388ca962b 0x2c5e0f381e10155 0x166a58cc42d0cc9 0x10c438b45c18b82)) (q (w 0x10c4216866a9637 0x2c662188b18963b 0x13c258fc6a50305 0x28c429983890396) (w 0x9943004b218a2a 0xcdc46a4b2384ce 0x124c0c6847c91ab 0x210c2fb86f6964b))) (q (q (w 0x24c237bc8470b5e 0x1b0c2664931811e 0x16ac2878720964f 0x267e4cf83ae8e43) (w 0xa42594c19f0059 0x17d2595c5531272 0x12a42d34b2d8232 0x2ae630c8ab8965f)) (q (w 0x143c2718b2707c1 0x12c2f34b278b5e 0x20e408d89788097 0x24fa598c3130662) (w 0xc9c26d493f8922 0x136a59ac4f71667 0x20e259bc4f70656 0x42c08d83a91386)))) (q (q (q (w 0x192c49e82930aaa 0x22f408d870c8c97 0x284245ec7931072 0x1ed2508c8fd1212) (w 0x54259cc2a70556 0x17d2308c2950c22 0xacc3da4b3b81ca 0x12b44f042b18562)) (q (w 0x2cfe2b38956967b 0x13d441f85b90bcd 0xac0774b418bb2 0x2d1625188fa9687) (w 0xa1613e82851481 0x42c08d841b1071 0x2d260cd859a968f 0xb6c3da4b4b8de2))) (q (q (w 0xf342bb42b18562 0x257408589f08aef 0x16d445e8a270e1a 0x2d3608e8a3c93e3) (w 0x20fa4d6c5b51359 0x15e42eb4b4f8b72 0x22141d3837696a3 0x22162da8842874f)) (q (w 0x27d25a9c2ad0f69 0x16d441f884309fa 0xf645094b558b72 0x242c52a8b2f1286) (w 0x25aa509c83d1082 0x25ae48388f709c2 0x11f424082fd094d 0x89c584870c894f)))))) (q (q (q (q (q (w 0x29a25abc5e70c86 0x117c0c44b598922 0x17d42fe85fb0d4a 0x24941ab82d696b7) (w 0x118c4b549258a8e 0x11742b7855292d7 0x17fc2fe86a702ee 0x2b9c0c581870166)) (q (w 0x15be11485af0fb6 0x1efc2af82e913f9 0x188412d42e988c6 0x8a417488428c43) (w 0x16bc3f786210442 0x20fc28a8841108e 0x209c28f883d0a36 0x224c2cf4b5d8a42))) (q (q (w 0x88424882910c9e 0x16bc23182e90912 0x210442385ed100a 0x20f428d883f0a2a) (w 0x1f5c29088270a3e 0x224c4ab4b5f908a 0xa4422c864f0912 0x210c2fb82291656)) (q (w 0x20142d787ef16be 0x147c41e88470bda 0x2d740c288450fae 0x96a4abc7d7100a) (w 0x1c2c1108b310d12 0x270a344c84705d2 0x155441c810b0752 0x23944ae8403135a)))) (q (q (q (w 0x17dc11487db0c76 0x211c2d786891086 0x255c0da81f3108a 0x145442088050fde) (w 0x147c41e851b107e 0x100e3eb8521104e 0x14410e83990155 0x1f438585e30e5a)) (q (w 0x197c0fc8b3100f2 0xa44328865311e2 0x16bc23182e90442 0x14544208805108e) (w 0x147c41e851b107e 0x255e3eb8521104e 0x20404280e30bf9 0x23c430181f904c2))) (q (q (w 0x1174328864f0d4a 0x17dc1148b2b0522 0x1ecc40c89571086 0x201442385af0fde) (w 0x21143eb851f0a36 0x1cb44ec8a5091e3 0x1dcc598815b0836 0x46c086865f1072)) (q (w 0xa4430886530216 0x23c40fb825304ae 0xbd440288470b5e 0x146c41f85151082) (w 0x100c3eb8521104e 0x20e212bc7ef0f26 0x2cc4198869113d6 0x16bc174870b0442))))) (q (q (q (q (w 0x10c42e34611908e 0x170c49e84ef0e02 0x210c2fb86f70452 0x1a9c367845d0c22) (w 0x95c0da81b71646 0x1fbc3d9883b0806 0x17b43c988050b5e 0x20fc28a8841108e)) (q (w 0x209c28f883d0a36 0x95e42287d70a42 0xb5a0fcc94f03f1 0x7e40c286570df2) (w 0x20f42318a370fde 0x209c28a88410a3e 0x88428d883f0a42 0x2c5c02881be8807))) (q (q (w 0x8741cc80ab0a8e 0x1f40fb872d0d12 0x1fbc174840300f2 0x146c41f85151082) (w 0x1484413851f107a 0x7de40287d70f26 0x1bdc49e86f10b39 0x20ec30086a708ba)) (q (w 0x147c28d85ed0f66 0x17dc423829b053e 0x13be10e8b588807 0x1f4378872d0b36) (w 0x61c12d81f9024a 0x210c2fb82290806 0x1e4c3f7880503ee 0x145442088470bda)))) (q (q (q (w 0x21143eb8521104e 0x56c39641f784ae 0x98c15f821d03f3 0x145442081f70ca7) (w 0x1f5c3c982570532 0x194e329868883ef 0x1bdc07180e514f9 0x18ec303895d02a2)) (q (w 0x1a263d988190c82 0x394478c26712a9 0x9843ed894f81c6 0x9ec32988430d12) (w 0x7d40f981b90502 0xa7c14d81f7036a 0x20ec40c82570532 0x211c3f788050f66))) (q (q (w 0x145442082f50f26 0x147c41e851b107e 0x21143eb8521104e 0x1e9c5988a9483eb) (w 0xa6432082bf0cbe 0xba4110862104b6 0x201442385af0fde 0x148441385151082)) (q (w 0x20f428d883f08c6 0x18420fbc7d70a3e 0xafc14c82411196 0x20140fb826305d2) (w 0x146c41f85151082 0x1484413851f107a 0x2d2c20141f78fae 0x16bc3ed8621024a)))))))) (q (q (q (q (q (q (q (w 0x7bc0f688470bda 0x95e42182290bee 0x171435381cf1645 0x192c595870108ba) (w 0x95c13182bf0532 0x7dc42185f70452 0x7d410181ed03de 0x1fbc3d9883b108a)) (q (w 0x17b43c988050b5e 0x146c41f851f108e 0x7b63eb8521104e 0x7e40f7c21d14d1) (w 0x210441381ed1216 0x1f5c28a851f0a42 0x73c4aa41ed8f26 0x8042e4818b030e))) (q (q (w 0x106c03c842103fa 0x46c08c88390ce6 0x24a414a82270216 0x1ecc41d88190522) (w 0x15c458d41f58b5e 0x17142e488c908fa 0x20f42708459031a 0x6dc38584db09be)) (q (w 0x206459881f5036a 0x7de2f685af0f66 0x231c4fe824d057d 0x63441e84630abe) (w 0x7f410082210406 0x7e642385af0522 0xa1c0a880e516b5 0x99447842578446)))) (q (q (q (w 0x95c130825b01ca 0x1c54303818d16ae 0x23b44e685e70c86 0x172212bc1b70372) (w 0xc4c270836908aa 0x95c41e870b120e 0x209c04481f9036a 0x1ecc41d881903ee)) (q (w 0x19f442287d70fde 0x182431787150cbe 0x273444d87010bce 0x17b417a85af11da) (w 0x7de261854d108e 0xb6422c8a5d1081 0xddc1bd85e30732 0x1e403e872d066a))) (q (q (w 0x1fbc41e818d0402 0x1ef40a241f98fae 0x104433983c507aa 0x244c1805b00a2) (w 0x146231870b0bc6 0x9ec130894f04b5 0x20f40fc818d0372 0x20ec40c8b3100a2)) (q (w 0xa643eb87ef0f66 0xa843b9829b053e 0x1e9a0a2c805108e 0x118c4de89fd000a) (w 0x63415f883d04de 0x7f41008203030a 0x96a0fcc7d70fde 0x17ec12bc267030e))))) (q (q (q (q (w 0x54407180e50bea 0x7e40dc828104f6 0x209c04481590ea2 0xa6414f829b028a) (w 0x1ecc41d881903ee 0x181c42287d70fde 0x190c31787150cbe 0x16bc47689cd0bce)) (q (w 0x201442385ed05ea 0xafc15389fc828b 0x80c0a7825f04c6 0x11940c681fb0402) (w 0x22444ac41f7907a 0x116442087bf05ae 0xc9426784d109c6 0xa4411081f50626))) (q (q (w 0x46c41c88470b5e 0x7d641f81bb15fe 0x17ec0c181cf08d5 0x61c3ef85f50d4e) (w 0x22437982010316 0x7dc23981f5104e 0x43408c82210ee6 0x206457f8291022e)) (q (w 0x15342d787b31076 0x211c41f81bb1252 0x96c11088c683ef 0x7ec10182bf04c6) (w 0x7e641e8465031a 0x60c58a815b041d 0x180430c86a70c66 0x20ec3798201030e)))) (q (q (q (w 0x289c4d8862f0f66 0x179c30481bb1252 0xba614f85ed0b5e 0x17ec235819b0b81) (w 0x89c46385f508b2 0xafc131825b0442 0xa640dd81fb0406 0x89c51e4325853e)) (q (w 0x61c1924335822e 0x20404285f50bf6 0x7e4239833505d2 0x24a40fb8299053e) (w 0x15340a2883f0376 0x1fbc3d9883b1032 0x190c31788450fae 0x1c0437885e70c12))) (q (q (w 0x16bc51389b11136 0x201417a88470bda 0x8040a78260828b 0x62c0c3816a83ef) (w 0xa4408c829f03ee 0x18bc4948335147a 0x16bc2f386090c86 0xba621089f083f3)) (q (w 0x3940b543259452 0x11e4130826701c6 0x8a42f38643031a 0x18040c387da87ab) (w 0xf5422e86a71646 0x20ec26183250536 0x16bc2f386430f66 0x8a40fc81b70372)))))) (q (q (q (q (q (w 0x6ec41f43258f26 0x1bdc11481f9064a 0x24dc0a288430bee 0x1f5c3f7884511da) (w 0xbd43c988050b5e 0x5160f688470bda 0x2244138b310ce5 0x46c41c810b00f2)) (q (w 0x17ec1038a1283f3 0x62c0c382770bea 0x1d44101818d064b 0x7e40ac81fd0402) (w 0x1ecc41d88190232 0x66c23e43d5908e 0x17d435385fb08be 0x80404080850bfe))) (q (q (w 0x142201c18d03f6 0x542028c8051662 0x224100825984b2 0x100c41e8051104e) (w 0xa64150829f0ee6 0x130c1ea8a3d052a 0x1f5c3d9883b1032 0x197c30383350a9a)) (q (w 0x23b44e6862f0e2a 0x16bc2f386091252 0x201442387ef0bda 0x138c274820e87ab) (w 0x97c2e286310332 0x1f40a785670bf2 0x7ec100855f010a 0x100e239818d08ca)))) (q (q (q (w 0x80410183250ea1 0x209c04486f302b2 0x884201883d03ea 0x206457f82910232) (w 0x17b42d787b31076 0x7d641f88471252 0xafc12f82770b45 0x2142fa85fb0332)) (q (w 0x7ec10082030102 0x1fbc3d9883b1032 0x20412c8a3c864b 0x61c2fd85f50232) (w 0xa6414f83250316 0x26c449483d503ea 0x18bc32186090e02 0x226c51383350c0e))) (q (q (w 0x20ec40c87150bce 0x16bc3eb87ef0f66 0x7d642385ed100a 0x2ce212cc1171659) (w 0x254c15f8773032a 0xa1c0a880e502ae 0xbd43d9883b1032 0x11f429784a6864b)) (q (w 0x1a9411c845f0b8a 0x17d42fe86b50bf6 0x98412d80e50332 0x1d441018277064a) (w 0x20ec40c815903fe 0x6e40dd85970f66 0x18bc38a8607036e 0x226c38085e70c86))))) (q (q (q (q (w 0x6345ab88ed139a 0xc962d785ed05ea 0x11f4240849d05b9 0x1a94337895308be) (w 0x7e42fe85f90526 0x2d5c19280850112 0x20644b5883d031a 0x15343f787b31076)) (q (w 0x20fc0db81b9036a 0x182438a865f0376 0x273444d87010bce 0x17b417a85af11da) (w 0x17ec1018b0e864b 0x39413b85f5057e 0x5640a8875101c6 0xcd63d9883b1032))) (q (q (w 0x11422c819d08f9 0x2cc4071883d09be 0x209c130825b00a2 0x7ac042808903e2) (w 0xa0413d8773066a 0xc9414c82a10536 0x197c3178643139a 0x1c542f388ed0c0e)) (q (w 0x1fbc3d9883b1032 0x6d442385ed0b5e 0x6ec41f81b70372 0x1f5c40282f503ea) (w 0x7ae54782d680a3 0x62c0c382590bf5 0xa4449481f7053e 0x1824321862f147a)))) (q (q (q (w 0x171a0fac5af0bce 0x9642fd823905d2 0x9840ff819901ca 0x1c04321862f0fb6) (w 0x8a40fa81b71136 0x26b440c883b0f66 0x1e4c2d785e70c12 0x1a9c585836285d3)) (q (w 0x62c2b787df0bfa 0x45c0fc82e9031a 0x190c38a865f135a 0x23b449b85e70c12) (w 0x20fc0db81b90b5e 0x17b411481f50376 0x206441d87b30f26 0xdfc28684da83f3))) (q (q (w 0x98c15f821d0422 0x209c39687db1662 0x1e4044807d03e2 0xa6414d8281066a) (w 0x6e40db883f03f2 0x190c0fa81b50376 0x179c303865f0c5e 0x14442182290e2a)) (q (w 0xbd42f681ed028a 0x1fbc3d9883b1032 0x201442385af0fae 0x38c59d40518f26) (w 0x7b622f847c828b 0x6e40c5818712a5 0x6ec4d041f9836e 0x76c0c442e98a36))))))) (q (q (q (q (q (q (w 0x62611389530bfe 0x240c41f822105d1 0x124423e8459128a 0x27340c685790b4e) (w 0x76e3f7851f11da 0x1efa192c9e11081 0x128c4488a1f14f6 0x13d423189050a8e)) (q (w 0x1484420883f104e 0x1443eb85150a36 0xb5c2bf8a24866b 0x22421b1c1850cae) (w 0x13d434780b90b0a 0x14542908841104e 0x15dc2ab40b9907a 0x1bb422e837f8aa6))) (q (q (w 0x17ec300861f07ab 0x157c59f84888807 0x6e45a6447988c6 0x15ac05a83af0bfa) (w 0x289c4ae85530aae 0x2e441f449d8cc6 0x10fc4db40b98a36 0x4740248839099e)) (q (w 0x53e0a78792894f 0x13a63b9810d0f25 0x97c13182bf055e 0x7ec1008203029e) (w 0x147c2b7c2950a1b 0x124c1924577831a 0x7fc23f82030922 0xc9628f8013002e)))) (q (q (q (w 0x21040ff820313c1 0x12042488493002a 0x2c8c353845f08fa 0x6dc0c4832504be) (w 0x206441f85770372 0x63428f87b31076 0x6ec2868afe8313 0x99419289548a1b)) (q (w 0x96c13081b9036e 0x20ec40c829104ae 0x622192c18d0f66 0x143441f83250452) (w 0x23943178643139a 0x289c2f388ed16ae 0x2d4a0c4c51f031a 0xf7458843258552))) (q (q (w 0x296419285d90baa 0x210441f882709ea 0x145428d8521066a 0x235219ac0510fae) (w 0x195c41c818f0786 0xc4c16b87b5081a 0x241c385894709fa 0xea42b781b5050e)) (q (w 0x88420085650f7e 0x20fc23187150cbe 0x289c472862f0a1a 0x62441e85e70c86) (w 0x5143c9418f8be2 0x143613285fb0787 0x96c13081b9036e 0x20640c7829104ae))))) (q (q (q (q (w 0x289c47287b31076 0x63e2f885e70c86 0x210455286611375 0x11ac27084e50bb2) (w 0x17f44a986a50306 0x20fc27482af094e 0x94c0fc8479052a 0x20ec40c8221044e)) (q (w 0x61441e854d0f66 0x2102272c1870316 0x138424884e98a66 0x118c48384891312) (w 0x20fc0da81e90adf 0x61427282e90522 0x23940c4883d031e 0x23b44498a271362))) (q (q (w 0x63e2f8889b0da6 0x20643ed850d04c1 0x8a412b87b31076 0x11742b6855289cb) (w 0x1e4a286c6a502ee 0x14342fe8577822e 0x6e40db84e50316 0x26b4174829104ae)) (q (w 0x190c0c788430452 0x289c2f388e512ba 0x20640c4883d066a 0x1fbc40287b31076) (w 0x17c417a80510fae 0x19545834189908a 0x1cb427a85470946 0x80c10382051082)))) (q (q (q (w 0x8160408792831f 0x82442084f51241 0x63c1028953032a 0x8040fd80130406) (w 0x11cc3d9883b1032 0x8644f044e5831a 0x161624884931082 0x11fc22f801714c1)) (q (w 0x13d418f45c188fa 0x161442083250f6a 0x17c42cf45858926 0x210410989e08b3f) (w 0x161624884930b0a 0x97a2fbc8930b3d 0x167a272c18d09ca 0x18a427281250de2))) (q (q (w 0x210c41f88450bee 0x254c0428792824b 0x8040fd8205031e 0x99c3d9883b1032) (w 0x5443c944e5908a 0x167a308c0150b3f 0x1a9430885fd040a 0x181c23e847f08be)) (q (w 0x1394314862d139a 0x63417a87b31032 0x49412a828b044e 0x20fc42185850512) (w 0x16e42da85bb1072 0x20143eb80510bc2 0x1e4a092c7ef108a 0x227412d42558fbe)))))) (q (q (q (q (q (w 0x1fbc0c682898be2 0x16d442185850fae 0x211440285b9107e 0xa2e0c4812500a2) (w 0x1824130814f051d 0x117c23e86b30c86 0x7ec0c78b230d4e 0x20fc3d9883b0402)) (q (w 0x39a272c18d1086 0x170435281190c1e 0x11fc584801708be 0x2734147826108fa) (w 0x189c31488e50c06 0x6343d9881909ca 0xf0c130401784d2 0x117c23e86b30c86))) (q (q (w 0x6dc59185fb0d4e 0x99413380170372 0x6342c281250516 0x1fbc3d9883b1032) (w 0x178442280510fae 0x16ec41c85b9107e 0x20140c485b51086 0x118c33a81ea802f)) (q (w 0xb8c4134125907a 0x1f5c008808708f6 0x20c4c285e2810f 0x63c04389530086) (w 0x20ec40c820103f6 0x1f5c3f788050f66 0x19d411087bf05ae 0x492041c46300a2)))) (q (q (q (w 0x118c02882210f7e 0x210c2dc883f107a 0x20142dd88390b6a 0x19cc02d85e2810f) (w 0x22441383310e16 0x49623187d700f2 0x96c0a282650bf5 0x19fc30a864302a2)) (q (w 0x21044138209012a 0x1c2c4c483130662 0x63c0da81b9051a 0x20ec40c81ff0402) (w 0x20e42f082f50f66 0x16e441f84630b76 0x74a145c5b51086 0x17640a184e100c6))) (q (q (w 0x17ec157843f031e 0x42c08682590ee6 0x1ecc41d8819051e 0x99407280e31236) (w 0x180c12b825b04c2 0x189c314862511ca 0x20ec40c80870516 0x1443eb87ef0f66)) (q (w 0x20f43c98125108a 0x20e42da8843002e 0x20142dc883f0b76 0x118c33a83630312) (w 0x20e44218017107a 0x16e42dd85b5107e 0x5e02888050312 0x27d448184fd08c9))))) (q (q (q (q (w 0x96c19287b50442 0x76c131827104ea 0x179c321818d08e6 0x57442085150fde) (w 0xcc404a882680c7 0x22f426f80878626 0x9840a7883f036a 0x8a44d682e90522)) (q (w 0x190c031884308ce 0x289c2f3867d11ca 0x1fbc239818d0e2a 0x57442085f30a2a) (w 0x6262588ade80c7 0x27d20c7c2ad064a 0x11640c7846b09c2 0x1ef44f941d38af2))) (q (q (w 0x175a0edc2d305aa 0x2b5415484af11f6 0x33451f87a7045a 0x1b0c0e9855d03b6) (w 0x57411082910ca2 0x15ec41f81bb0af2 0x76e3eb880500a2 0x76c48187c903a5)) (q (w 0x17cc28a857b107e 0x18c41e815d1082 0x20143eb805105ea 0xf344cf41db802e) (w 0x11642a985570472 0x22f41ff808709be 0x9840a781ff0412 0x1ecc41d87db16ae)))) (q (q (q (w 0x257438a867d0e1a 0x20fc2f386430c5e 0xa440db81b505d2 0x14542f98a2711ca) (w 0x124456f40878452 0x175436684fd1642 0x159c05b818f0bfa 0x206422c85530aae)) (q (w 0x21042f985bd0f66 0x245a0c7c83f02ba 0x63c26c848909c2 0x21c0c2818b03d2) (w 0x20fc14881b50372 0x1c34472895d0da6 0x8a4513889b05d2 0x18c41e81db1086))) (q (q (w 0x145417a87ef100a 0x57442085f30fae 0x17f2031c051002e 0x1e4c040c0850102) (w 0x2d543da408782ee 0x63e1388275064a 0x1f8416b8a81104d 0x1aa427084fb0da6)) (q (w 0x1244186847d158a 0x20f40c6818f15aa 0x210c4a2857b08b2 0x16ec2da883f1072) (w 0x210428a80630b72 0x1fbc402801702ba 0x2c8a00bc0510fae 0x9ec2fb81fb039a))))))))) (q (q (q (q (q (q (q (q (w 0x147c23e845f0d4e 0x7ea031c9cd031a 0x18a0edc1cd036e 0x1ecc41d84c30b0a) (w 0x15d42cd40638a9a 0x83a11cc8450be2 0x18644a9863300f6 0x4c11c84930936)) (q (w 0x1ecc41d881904be 0x88c1108845031a 0x2064133808680f7 0x1ec043c7b31076) (w 0x8040fd806308ca 0x11cc111822704f6 0x6340ed8893108a 0x16140f640638a3e))) (q (q (w 0x80203dc54d0986 0x6ec0f6ca3d029e 0x2c8c353807b107e 0x76c031825b04c2) (w 0x23b43178643139a 0x20ec42285f10bce 0x63428f82f50f66 0x9c413a87b480c7)) (q (w 0x116423e849115aa 0x1c12107c94509fa 0x1424481855d0302 0x273410784650473) (w 0x21041ab85f311da 0x5742bc89f516a2 0xbd4028880500c6 0x147c23980170532)))) (q (q (q (w 0x18e3eb87ef031a 0x7b62f3862f03d9 0x17ec0f681b90785 0x83e130825704ca) (w 0x18bc32181db0fb6 0x206442285f10bce 0xa3611487b31076 0xe2c364862305b9)) (q (w 0x11fc5188b210706 0x9b2147c5f30a3e 0x186c022864701be 0x7fc009828f092e) (w 0x11611b818d0a3e 0x6ec02282030391 0x76c3ed826103da 0x18bc32189cd0da6))) (q (q (w 0x17cc2f388ed1136 0xa342cb815d1082 0x63403188430452 0x1ecc41d88190a3e) (w 0x16f43eb87ef100a 0x11600b82f500a2 0x254c41c80470819 0xea42cd819b0106)) (q (w 0x118c2af85650ace 0x197c3d9883b1032 0x88447688930e2a 0x190c12f801303f6) (w 0x18bc3eb82010fde 0x2d22031c8050bce 0x11c2ea89530ace 0x20e23584d109c2))))) (q (q (q (q (w 0x183c04088dd01cd 0x60c2af86a50ace 0x18c41f808308b2 0x7ec043825f0026) (w 0x89c13e827b0402 0x20ec40c82210446 0x289c4d882990f66 0x76c47688930c86)) (q (w 0x21142f885e70c5e 0x20f419a828d1086 0x1f5c17a8017008a 0x18e02888050fde) (w 0x76c031820f04b5 0x1fbc3d9883b1032 0x190c31780170fae 0x11441e83350bce))) (q (q (w 0x201417a88450be2 0x11ac0238a6480c7 0x7340e886f3099e 0x1bcc2b386ca8107) (w 0xd0c02385d509e6 0x60c23584d109c2 0x17ec300861f0d9e 0x11e441f808312a6)) (q (w 0x88c113827b04a6 0x1ecc41d88190442 0x61441e82990b7a 0x11e2a681870316) (w 0xb5c043c57f0bad 0x20e433a80df91f6 0x118c32b87930236 0x166c29784f28393)))) (q (q (q (w 0x17542ff85670d9e 0x134427083430092 0x1dca024c5bd08d6 0x122089c113094e) (w 0x1bcc04185ff13ca 0x206412e814f0166 0x12614c81130f66 0x1ecc40c85770105)) (q (w 0x196408882a48107 0x17ec30d85f503f7 0x1241328083041f 0x28f40e4883f0226) (w 0x16f43d9883b1032 0x289c4d8883d0532 0x224c2f386430c5e 0x20fa024c54d11da))) (q (q (w 0x6d40dd81e90ade 0x26c441e80470092 0x224c2f3862f144e 0x61444d86d311da) (w 0x2372023c1870316 0x1a9c07386010476 0x12742fe845d0232 0x7f40e6850d0c1e)) (q (w 0x20ec40c814f0166 0x18bc513895d0f66 0x28f447688930bce 0x29fa024c5f10452) (w 0x22441c8827087e 0x7f43b987930236 0x20e08581cd053a 0x454088856b075d)))))) (q (q (q (q (q (w 0x117415285530aae 0x186c33186a70cb2 0x1a6c041850d1646 0x20ec2618049050a) (w 0x289c4ae85bd0f66 0x8a451e85e70c5e 0x8ec44f40498be2 0x1bcc2fa81cd0bf6)) (q (w 0x2064573814f0166 0x190c31787b31076 0x2d1a041c5f10bce 0xc4c32b8793154a) (w 0x74414e84cf0ee6 0x44c0418265041e 0x28f4024883f08d2 0x16f43d9883b1032))) (q (q (w 0x289c4d8883d0532 0x12642182290be2 0x1554353856d0c01 0x143424e80b508ba) (w 0x17f42cf8a2712ba 0x6dc14081f10a1a 0x8a402481bb0372 0x62c0c380471086)) (q (w 0x181c4ae8063030a 0x17c419a8715144e 0x1ecc41d8819108a 0x1443eb87ef100a) (w 0x11441e801705ea 0x240c0e9883e808f 0x88411488430af6 0x74c11c40498fde)))) (q (q (q (w 0x27d45a8883f06ae 0x1f5c402857b0af2 0x1440ae80170532 0x18e022883d008e) (w 0x1e4a041c6a707a9 0x51404540b381c6 0xe0c1c786c90026 0x6740ff8a311642)) (q (w 0x20c30686010332 0x8dc0f681bb0372 0x20640ed825b04c2 0x289c4ae87b31076) (w 0x1b4c2f386430c5e 0x168a045c5f31136 0x7f410187931566 0x206412a40e7829e))) (q (q (w 0xbfc25241118f66 0x7340e885350a66 0x186c0fd816a829f 0x20c1bf8113029e) (w 0x8dc08886bb0dda 0x20ec51e80e7050a 0xa642de87ef0f66 0x25740ae88410b2e)) (q (w 0x226c36985e70c5e 0x2e451389b10092 0x2d45734083907a 0x117435385ff046e) (w 0x100c11d85530aaa 0x20c0dd81b9036e 0x210c045818b030e 0x2574321804900c6))))) (q (q (q (q (w 0x206451385e71362 0x1fbc40287b31076 0x20f400b82f50b7a 0x1f5c02280b90b2e) (w 0x11c0ae88410be6 0x2d04274404580a2 0x1894317843f0da6 0x74414e81db0ee6)) (q (w 0x17f2023c299039a 0x98410280b30026 0x1acc31786430402 0x2c8c0bb86a700f6) (w 0x11c144826504ce 0x20ec40c818d0b0a 0x210c41f87ef0f66 0xafc10b82b0808f))) (q (q (w 0x96c21f8263156a 0x55c301872d0ee6 0xa64145862902b6 0x20e42dc883f04fe) (w 0x1262da88430b76 0x1240c2865701bd 0x118c33a8793024a 0x1f5c3f78047107a)) (q (w 0x176c14c82f500a2 0x5c141827f0bc2 0x16ec41c85b9107e 0x201402285b51086) (w 0x2b5418688fa808f 0x11c422818f16a2 0x16ec2da88391086 0x201400b8299008a)))) (q (q (q (w 0x13d42a3401780a2 0x11e2d18792808b 0x1222024c3d71249 0x46c508405188d2) (w 0x19ca031c5af084e 0x1ee26f898300b6 0x16bc08d88f300c5 0x20e18c845280c7)) (q (w 0x22e0ea81e109b5 0x151c2a48505150d 0x2e61cd8a768167 0xc3456840df8166) (w 0xc3455240e795aa 0x1522088cad516a2 0x26ba089c4ab073a 0x49629085bb0632))) (q (q (w 0x150a0b5c06d028d 0x15a43c1418f9286 0x16ac2d6884c8333 0x74e2d488508393) (w 0x76e43b842710a5 0x29a20f0c2d90919 0x69456c41ed895a 0x171a0d2c8bb0f3a)) (q (w 0x74a0fdc4270b5a 0x77452a41d38b5a 0x143c418420583ca 0xc4401f420f8a32) (w 0x1cac1c187368473 0x16cc43a4253937e 0x20b20e9c1d310aa 0xfea12ac5210a3e))))))) (q (q (q (q (q (q (w 0x9762d383d7061a 0x152213dc4270759 0xe6425a827d8436 0xa0e55f878a84ff) (w 0x2cca142c00b15e5 0x1b5c518428989f6 0x147c0c688f88517 0x148428a8830851b)) (q (w 0x1cf4213872e851f 0xac61a883a0853b 0x1c3217fca850f45 0x2b6c3cc43118442) (w 0xcd62d78854864b 0xd8e238846d0b31 0x2921bfc1b50401 0x3431f43ad806e))) (q (q (w 0x1409343af800e 0xf740a043c38006 0xffe069810887ab 0x21a219ac5bb0669) (w 0x86c0f6440392e2 0x86e4a8826083db 0x1c3222fc065014d 0xdc084446b8452)) (q (w 0x11e60da89b288e3 0x10221c0c38108ad 0x21aa24bc40b062a 0x7260e488550b6e) (w 0x20c224dc1930365 0x4fa24ec82f09c6 0x3434a44a593ae 0x1a12253c00b000e)))) (q (q (q (w 0x12be0058007001a 0x21243db881b11d1 0x150c0f2894089cb 0x21ac213884c89d3) (w 0x14261be80aa89e7 0x2902299c57d0b4d 0xa5a2aac2211646 0x15ae2ed85571272)) (q (w 0xa122b6c1bb14bd 0x63452941d583aa 0x269c2dc8af08adf 0x20442dc88668aeb) (w 0xab455642bd857a 0x1db40ab878c8aef 0x21940ae88688b0b 0x55c3bd459f90d6))) (q (q (w 0x84c0b945a38f36 0xab415481728b83 0x1e6c2dc878c8bef 0x55c0ad871a8bff) (w 0x6041548a0e8c1b 0x18460c884d48c1f 0x203230ccacd0f39 0x56c393461b8b5e)) (q (w 0x16e42d588148c43 0x17cc2f688708c47 0x18c64f687a28c4b 0x18ce40781bb10c9) (w 0x1e32306c60d1339 0x1e8a31fc8030112 0x6ec2ef46418faa 0x191e36f880e8bbf))))) (q (q (q (q (w 0x1e7a235c5b508d5 0xcd4471464b8b6a 0x1e342dd8794866b 0x269c2d787cc8ca7) (w 0x16d42d788748cb3 0x20542d488108cc7 0x56c14e46638cc6 0x16cc2dd8810853b)) (q (w 0x201c2da88508ce7 0x16ec3a546898ce6 0x1c3dc468f8ea6 0x1cfa34ac00d0016) (w 0x25cc34dc15902ae 0x1ad627a8a588d53 0x12ba364c5b714e1 0x582365c211043a))) (q (q (w 0x56438c416182b6 0x26520b0c1610e3a 0x123440546cd884e 0x1b7e10882be8daf) (w 0x186a376c2a71345 0x14b42cc461b8c46 0x1bde47688931456 0x1c1615582a70d29)) (q (w 0xfea38dc6fd1205 0xfee56a838d0972 0x1d9a25cc1810aed 0x186c435457789ea) (w 0xaac36f461b8c46 0x10618780408c47 0x1b7e40a8427100d 0x2af2396c2d507f9)))) (q (q (q (w 0x264c436473f8556 0xbac106475190e2 0x20540dd886a8ee7 0x1d463a8886e8f27) (w 0x5b23d9cb4f1009 0x283a0b6c00b000e 0xab457045d38ba6 0xfa418183fc8f6b)) (q (w 0x1f2624987108f6f 0x1ed23eac2eb1161 0x13f615684fd0b1e 0x265444d85bf089d) (w 0x113e1c184931152 0x5f410c84ad1281 0x236c37b84568b1f 0xf9c4f746f78e2a))) (q (q (w 0x1cfc15f47d78056 0x209e10182be8fdf 0x124c1c7820b1461 0xa2e249828a9073) (w 0x201241dc0d10211 0x138c5154805910a 0x20fe19888ea907b 0x19a435187c90d09)) (q (w 0x21060f38aa28d47 0x1b2a0b2c1651615 0x57425c46cb842e 0x13f60c084fc8973) (w 0x290a422c17f15b9 0x17c41c048478bde 0x20e62f788388703 0x2ab2391c5af0e45)))))) (q (q (q (q (q (w 0x16e417448498302 0x11be2378ab885d3 0x15b20fcc16903f1 0x148446f456d8b6e) (w 0x53e0ba814e909b 0x9ea0b4c16912a5 0x146c2ef41758bda 0x125e2d9849684f7)) (q (w 0x18a2d9c5130bc9 0x144442340638896 0xe0622683808bbf 0x1b220fdc5ed03f5) (w 0x1784293444d88a2 0x1796580885a8a4f 0x37a364c5eb0e41 0x112c0ba40df842a))) (q (q (w 0x8562dc827a82eb 0x18a13dc451092d 0xe141b440638bda 0xe9616983a48897) (w 0xf6a228c3bb1401 0xf6e47d85d71512 0x1c9c401807f0895 0x1c862da874a892f)) (q (w 0x16e43a548478eba 0x16ec397485b8eb2 0x82c39a48698e4e 0xafa442c1bb0c66) (w 0x1b5444c489d854e 0x147441846d58bbe 0x1f2243ec87d10ba 0x82c39947c98a22)))) (q (q (q (w 0x5643af48bd90ba 0x232e1de8414918f 0x1e3246ac7bd0db5 0x16d4409464b8c96) (w 0x98c41348dd90e6 0x237e10b82be904f 0x238e3a581590f19 0x19a634285110cd1)) (q (w 0x177c29b838b0c6d 0x124c43f88811152 0x23b44e6889b0da6 0xb7e04682de8a6f) (w 0x18de3d685bb0f71 0x422342c3310bc5 0x17c57747ad92ca 0x1eee3dd82d68f73))) (q (q (w 0x15da43fc2fb08fd 0x2d12440c98903ae 0x147440148e98ba2 0x914383451d9016) (w 0x23c644883728e0f 0x23ce06480cb0ac9 0x23e63cd844d0f21 0x1c5a481c7bd0889)) (q (w 0x15c422b89790682 0x1c4434b89090ae6 0x109c44d8a27113e 0x178c17784668683) (w 0xbbe00183311302 0xde2228c00508a1 0x1e1c363471780b2 0x23ac1a587c28f0f))))) (q (q (q (q (w 0xb541db8a08920b 0x12240cf898e9217 0x285248bcb050952 0x144c432491b8612) (w 0x27743cd4925841e 0x1022494c7950f22 0x1f7249cc2f50236 0x1c04267844d0502)) (q (w 0x1c5444d86c30cbe 0xbd427185eb07c2 0x250e10b80ae9283 0x20e42780830f39) (w 0xc4617a831115a5 0x254616882d30889 0xbd40c6862b0401 0x118c1ab89028c57))) (q (q (w 0xd4437f49038d6e 0x134422c88d48dff 0x289c49489b10752 0xcd421087890376) (w 0x1e6c18c82f50f36 0x6ec00c48d58f22 0x158411082f5147a 0x1bfc22283d107ba)) (q (w 0xcd4417872b043a 0x1bfc1f684449253 0x113439a8759043a 0xcd42108a271212) (w 0x56c49482f50236 0x249a494c11b02b2 0x22c37f492786a2 0x2c4c00c49538696)))) (q (q (q (w 0x87437f495585ea 0x250618c894092af 0x83e1078925105d 0x249615081150621) (w 0x1d3a041c9410105 0x18a4a0c79102b2 0x286c3ce495991ca 0x25ae4ed887c92cb)) (q (w 0x15524b8c99510dd 0x23fc3358561028a 0x15c418e83a90716 0x114c49c84570ace) (w 0x242446d829f0dee 0x289c38a83111062 0x1e443f6811b1252 0x205c3d78835105e))) (q (q (w 0xf5c222833f1056 0xbd421083350bda 0x17b449488d4863b 0x242404188648aab) (w 0xbd42f68a27132a 0x108419a831d0aaa 0xc7601b80ae8107 0x213c0ad84230e5d)) (q (w 0x20c4148795132a 0xd5c1a883350842 0x20e4aa83d7088a 0x582211c4e30249) (w 0x5643ce455592ae 0x5643cd466b8eb6 0x1a5c35e84230eb2 0x64335838308ae)))))))) (q (q (q (q (q (q (w 0x25042aa82f50bda 0xfcc1eb84450842 0x1d4c0ac87948d7b 0x20c1f986bd0def) (w 0x87429b88308107 0x98c13382bf0406 0xa6414f872b0682 0x1ebc40b831102b6)) (q (w 0x20b43f682f50236 0x542188c8350f22 0xc6c1b28341129e 0x18c229829b053e) (w 0x208442e87f90236 0x1e7443788570f82 0x24244728311132a 0x236c22b8607144e))) (q (q (w 0x213a031c2f50e2a 0x276c0318829132a 0x18e19a81d912d6 0x1554188c9950cd5) (w 0xcd421083f31282 0xd441ab890300c6 0x10841eb8951088a 0x276c43840638106)) (q (w 0x1e8a041c903132a 0xc6428c83350d26 0xbd441b885510d6 0xcd421081d90106) (w 0x18c4a889d7106e 0x20e1eb844506ae 0x1d841a0c1590f45 0x18e031808307e6)))) (q (q (q (w 0x118c1ab854f088d 0xb4454e40838d6e 0x1e441c1879c86cb 0x15562dd89388a6f) (w 0x87437f83ed088d 0x642335c60d0d52 0x17c441a46938342 0x1af62f88a9a8d6f)) (q (w 0x18323e0c2190426 0x17c4201482d843a 0x20be2f888528807 0x215e2dd85b10525) (w 0x249a432c21d02c1 0x151a437c3650106 0x26543be48d58426 0x23e447fc1570ee2))) (q (q (w 0x16ec51389090b62 0x19ac49182f5041e 0x1a2c0b0466b8842 0xf5c1fe830d0dea) (w 0x19ac0318443112e 0xc4618889408deb 0x110c44b86f50b76 0x19ae03184210cd6)) (q (w 0x236c22b88ff0a6d 0x25ac17a89230e2a 0x111c1a8835710de 0x18c210808306ca) (w 0x20e33585bb07ae 0x110c34088970621 0x10842dd866b0106 0x55c3ca408380c6))))) (q (q (q (q (w 0x1bda188c0830eea 0x18c1888443112e 0xfcc35440838106 0x20c1f78aa50106) (w 0x159c34f406380c6 0x289c41e89dd1362 0x1c92041c2f50632 0xff2188c733031a)) (q (w 0xd444a883d714da 0xd961eb83f3088a 0x1abc22c84e70995 0x1bfc22283cb0f7a) (w 0xe0424b80b7043a 0x26c434b867b089a 0x289c44d8a4f1212 0x7242a684211382))) (q (q (w 0xc6428c80191012 0x20542f48803101a 0x18c40982f500c6 0x255c3508496816f) (w 0x146418c84450bda 0x200c40688150032 0x20da1e5c2f50392 0x1ef41e543fd8bda)) (q (w 0x2dc031836508ca 0x20a05bc063100e 0x203440a880f0bd6 0x18c10784211006) (w 0x2652041c0b70392 0x213c41481c90842 0x178a041c083016e 0x265440740b788b2)))) (q (q (q (w 0xf2e4b8883486cb 0x113642e818d0ff1 0x136c00c820308f1 0xbd41a583570dfe) (w 0x202c3f485ed06ca 0x200c40a83350a3a 0xf5c22280630842 0x225a00cc0831206)) (q (w 0x18c2c240838886 0x110c44b88e286cb 0x6600c806306ca 0x27fa031c0f70279) (w 0x69c073436585ea 0x11160b9871a834f 0x16dc18c8677080d 0x19c441a447985ea))) (q (q (w 0x20dc28c886a892f 0xa4c4be861289cf 0x54617a81508a3b 0x1022205c2f50815) (w 0xbd4203440985ea 0x115e17a8456880f 0xda2206c2f50819 0xbd41b5436985ea)) (q (w 0xdb617a836c86d7 0x2902335c2f51325 0xbd444d467185ea 0x1a7e17a889e8cef) (w 0x23b22f3c2f50bcd 0xbd451346a185ea 0x1bd617a87148d5f 0x28f237bc2f5149d)))))) (q (q (q (q (w 0xbd4555471585ea 0x1ef617a896e8e37 0x2132401c2f51151 0xbd4515480985ea) (w 0x20d617a8a28901b 0x2b4a386c2f50e19 0xbd435c483d85ea 0xf8617a83e08d73)) (q (w 0xba2426c2f5164d 0xbd436442e985ea 0x7d617a81f48d93 0xa323e3c2f50f8d) (w 0xbd4025428d85ea 0x11ae17a846a8097 0x1d423e4c2f50f91 0xbd4227475185ea))) (q (q (w 0x112e17a844a889f 0x1c42351c2f50d45 0xbd4145471185ea 0x12d413a85928517) (w 0x86a17ac15d02fe 0x84c059421b831a 0x164e27c84648167 0xdaa203c313080d)) (q (w 0xd241cf486f8112 0x226e27c8a54873f 0xa9c09989b51345 0x66c3e3489f8556) (w 0x22640dd847f04da 0xb2c1e6832105ba 0x19bc34183b1059a 0x2042fc80010c92)))) (q (q (q (w 0x98412f82270446 0x20cc4e7885f031a 0x5442058089010a 0x197c32186f1114a) (w 0x179c33b86f70c0e 0x1fec47a83650dea 0x3743e288230a2a 0x62f9810b0f3e)) (q (w 0x29431182171345 0x3d607a80f701a6 0x41538421028d 0x87410b886d1346) (w 0x63ae80f50422 0x29401b80fb0fdd 0x1a2442887e30002 0x154090805d1022))) (q (q (w 0x1d74001804300ca 0x9bc4d140018e72 0x29c4eb81468337 0x1b34419426d81ea) (w 0x123436a885e8597 0xf642c68a9109c2 0x18d411882510ace 0x268c13783f510e6)) (w 0x80c10e821710da 0x4d4037806d113e 0x9ac77f025e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,599210435071714710063686025232),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(11,214),(12,1094496220117393614),(15,815237854552817804),(16,7674741834561635860620),(22,127558852821160),(29,954875282531164297),(32,92369178402950),(34,1139543212648169648),(35,14362542103),(36,132505983910064),(37,38690127728651067040546842),(40,1089999768255258790),(41,111611974123661),(49,56826339524344657906688140),(56,7674768869355418689672),(61,8670987648569691422859),(64,122406174417886809864421391),(65,1139532216189296793),(67,1139544311153205436),(69,129206173704365),(73,13825605775),(74,1504264403250921486),(89,1121528812595183789),(91,129206173384803),(92,132505379938449),(94,990895282651816076),(108,66498742345067553988214924),(109,121508719665298),(111,1121528812594897041),(115,76473745663680668939780273),(122,4908731883503024040087447955144818),(136,9335174031207529119901),(137,1085494517279621265),(145,14631010459),(146,109411771653779054783848495),(154,22107420279352061574611056616547602298233294831644),(162,117570471175457090184601610),(167,7464818089662154145023577603678253),(168,1288046537603203086),(174,16980582641),(176,1245328),(177,80273610948643),(178,1819518574713471015),(180,2028404386284037923462673126735878),(181,8117414164280441471121),(182,98967590600871),(183,94018043199622),(184,98416425255046),(185,124806650757288),(186,563013732478443580),(187,14905419600110310195234),(188,92918531571846),(189,99515601338502),(193,194621209362531),(196,9187577554025263235241),(199,76171514199765411257778348),(200,11275657350),(201,15436406918),(204,9297861641219789971484),(205,8929057392175762055282),(208,12617851047),(210,133606769811486),(211,76473745663680668939722921),(222,16912441374),(223,11544125578),(224,15704883371),(225,15906463915),(228,138554170359931),(233,138554707230843),(234,98967926169768),(236,16913465473),(237,1135043460169924701),(240,127558852329543),(241,66498447057536491931697290),(245,1094503917571178700),(246,1085494517682217105),(247,132506722099345),(250,1427417852168333696718894947099518822244433951),(251,51513710396729226097180016930447417371),(252,247607957310063223079140941863),(253,1711436585662898236),(258,1121528813870096557),(262,1117024664487215302),(263,131957100494959),(266,32340979549720044529565710),(269,272377940512005791109817221134),(278,12081062034),(279,16241819827),(280,16241811602),(284,1049431081818857606),(286,127243722429311588778786836),(293,936862535235272838),(297,131955220938833),(298,126457662529583),(299,11437526291494759424041),(300,117570471193471488694116358),(302,9187577548526832779416),(309,247605237042488134778759692312),(310,40212960354258610989159341821954949234),(317,57491443542417847953778846112267059206),(318,1085495067505139857),(319,1121528812259319953),(321,113253321924623),(322,98967590625448),(324,1139539912234213546),(325,2596450523211174950008103673135151),(326,38690127697123120131727374),(327,131955220668463),(334,1135026962529230879),(337,909366),(344,995410430440046736),(350,16242262139),(356,76171477315286115515269330),(357,73147612708260464686932059),(359,1094504467595583690),(365,1139544311153000629),(367,1058460275534078091),(370,163354646046384696539016463816118745096239),(372,4722848401019082522671),(375,8929282597998270988423),(378,136905439977641),(379,126458200121478),(383,138553095594014),(386,8892398125847945208020),(387,1121528813870252208),(392,1035907082286850064),(394,2332724719933924086383570313297926),(395,1094495670428213395),(398,7674638261116592070796),(399,1139544312226742453),(401,1085495067505197165),(402,62679277158430),(410,16913219707),(413,8634062630277010899082),(414,8634058125027780444298),(416,16912449561),(418,1085496716772876464),(419,12684976266),(432,132506990543049),(433,206716776947813),(434,38690127728668661374402586),(435,132503769120913),(436,12322920481182758551566),(437,12322920481182758518798),(438,12322920480632667160590),(440,941365585442832528),(447,11142603596533143486478),(448,1585333595462557769),(451,9298212923638247186507),(454,16309305557),(459,986403230916870298),(463,1080978823360110792),(465,131955422773392),(466,117112015798416),(467,8855432564711244300430),(469,1450038),(470,6494015106405159256204),(471,810742502202146832),(476,2974031),(477,133055538421906),(481,14631002247),(483,8929215044004330766538),(485,9150666037728392446044),(490,9039863966202940571796),(493,626472622208528145703354466485),(496,1909594969066029115),(506,16711778457),(507,14832795857),(509,626472924476808980763803721880),(510,138552290582606),(511,6789217056979600720008),(512,1139544311555596466),(513,136355146375211),(514,9335092954321689174215),(515,12766061196807749984338),(516,12765696388745191374874),(517,12765696388745191309338),(518,12765696388194831515674),(520,133605831098514),(523,1094498968963571890),(529,896306371543924372040243961903),(530,132506990485703),(535,1139532216458207385),(538,1139543212648169617),(546,9335174031206992150696),(548,1094498968963571858),(549,12322920480632666726414),(550,1080990361922691111),(551,316950433490470859205717581903),(552,1089990971020664967),(553,12765561280205473407007),(555,193522637176912),(558,194620672491619),(559,7674552679528794251400),(560,130307833077937),(562,15705358563),(563,16242229475),(564,16242262243),(565,38689869474234035106930714),(567,277331515939561726010775109666),(568,6789163011584847675537),(571,7674768884196946591880),(572,272379150803069134022225027086),(573,127008761233542),(586,986406529988247702),(587,9298276038911934242894),(589,70126183868681498328629382),(590,8855491110951476633678),(592,2535600816102142132265419658395682),(593,132506990485680),(594,941338644119191692),(595,810742502202245148),(599,1080962878159519856),(604,139104463233197),(618,9150666051479267508390),(622,8670987648569556943002),(626,539769061058762446553242501160),(627,1135035762783256687),(628,9298244509318241558704),(629,2535581007851665260734022372622370),(631,132505043869801),(632,13429788191944845393964),(633,1135035763588415581),(638,1139547061408850093),(639,995415928601813145),(644,792713258540826705),(645,9298244509318241714380),(646,4505254168279410255556399132841752717999538210),(654,2535603294400293644624122555547674),(659,4612231017211802542172),(660,8892375600151817486536),(665,1121529913448792245),(667,131955220422686),(670,1090000867430719627),(674,968388282986668167),(679,1139544311555875029),(682,12765561280206010277919),(693,319423290368873197568212156442),(694,94904624852840169098043423),(695,886399828804411835974293053487),(698,1053941280395296891),(699,1139543212648317100),(701,1139547611231772903),(706,1278010),(708,1139544860841705629),(711,1135039612953878697),(713,1085497817761079469),(719,1053910490579599466),(721,15704752234),(722,66498447197157976588845200),(728,85768014356507),(729,9334899245104772014128),(736,1085492316847087784),(737,316950433269082905973854011442),(743,136355885326525),(745,9335151511563211866289),(751,13577348635934797389872),(753,129207784521866),(754,91282533492991351870316558),(755,237503102533742),(762,14351864145614343323654),(763,139103456174248),(765,14315123789751604543522),(766,14942159955973048975366),(767,15704481822),(768,15089887040847405711394),(769,3449143),(770,3481969),(771,3514655),(772,3547451),(773,8117414170877511278732),(774,1278096),(775,1139544862251368629),(776,9150666051479267508358),(777,14020088512500852293692),(778,3547423),(779,9298276032309361516649),(780,1080943078694838302),(781,16913350779),(782,30226244894692669781499910),(783,3187043),(784,9664151583),(785,101166680875153),(786,16913399937),(789,316949526353303193781449080846),(791,3547439),(792,16912711804),(793,1080992560945946667),(795,981864992377716859),(796,127007083511974),(798,272363433217693967623370620950),(799,113253590360079),(800,111230473072524620821037086),(801,3547447),(802,9335146996416430424203),(803,1080943079298834479),(805,16241352734),(806,1040455773166624934),(809,14630739998),(810,1139544312226996437),(811,127008761258150),(812,1135006073687965819),(814,80273610948709),(815,3514715),(816,127007620407462),(817,16913416315),(818,14942313105852063088706),(819,80273610948638),(820,8855473063568490938479),(821,563016481593212984),(822,1089951383434608754),(824,38690127728648867748921366),(825,16241352795),(826,1139539913509396685),(827,227057742069870),(828,1616854393935183942),(829,3481935),(830,3514703),(832,139104396075212),(834,1058470171944542346),(835,3383643),(836,16242131067),(837,132506722107537),(838,103915124400158),(839,119856968982552),(841,12617834630),(842,981883686357368922),(845,10470227999),(846,6369280803736156874078517545369659),(847,4722915988552423424056),(848,230906032767086),(849,41210936217133817416515543698309496888),(852,1278104),(854,1040455773166624902),(855,228707009511534),(858,1139543212648358057),(859,136353267327054),(860,193522167414864),(862,1116991675178483841),(863,2973999),(865,3481963),(868,563012083009585200),(869,98967925956720),(872,1053922586415644778),(874,4464634545524142039088),(875,1044943976342011962),(876,9335110967620082966728),(877,9298276039463033012434),(878,9335151499467107565724),(879,138553095594042),(880,20273079979993448767016145899401592870),(881,287236849716500806075570118703),(885,136355079962836),(886,8929075406574271570034),(887,114363101438023),(889,11142315338119512449038),(890,235304079278190),(891,233105056022638),(892,133606435250389),(894,98968060395688),(895,132505983885488),(897,74962367014719950362837190),(898,981888633891168346),(899,139102986346675),(901,1094503917571096746),(902,38690127728651067040612378),(903,15385134060407697850418),(904,4722915988552020721720),(905,76472675504789025985822864),(906,38690127728650516680753178),(907,936862535571259531),(909,1927611016977170523),(912,83571139043352),(913,114852675792881974466011165),(918,136353200799896),(927,103915124400267),(930,684627416971264024),(936,76171477310785256680177720),(947,129758144512172),(953,9150666051479267893455),(963,1634837454752464918),(969,1135035757279698987),(978,1058460275534569670),(979,12416606354),(981,80273610948662),(982,55616786497414924738887814),(984,927840490828922958),(985,15705227387),(986,139104597401773),(987,9150553451042148909206),(988,114363102224523),(989,76473708761179823500034248),(990,1396172513092231218),(991,133605831123122),(992,1117025210820075649),(993,70730683825120790760251596),(995,38690127728644469165473830),(996,4722915988552222040120),(998,1135006073687965820),(999,103915124400182),(1000,968387729405624455),(1002,1040449725651345550),(1003,13826056343),(1004,8389615670),(1005,11437499272096421175334),(1006,14020088508102268911676),(1007,123615100291544634567647238),(1008,1657386792527921231),(1010,1139543210634641553),(1011,1035926881885814886),(1015,828759099734990987),(1018,8597119583838369095820),(1025,549505682778234983),(1026,16242098299),(1028,24181431311148993462222862),(1030,38690238463189494574973020),(1043,12616933425),(1046,16174686364),(1047,136354072633434),(1050,4612231017211601059900),(1052,13577348635934461386769),(1053,6789108968389319221384),(1054,4929066279031579917530149782257690),(1055,8671010166568365195471),(1056,130302598029450),(1058,1135044011537260713),(1059,133051108515864),(1060,9335169527061702738093),(1062,4612194984015730008106),(1067,11585257889863274291250),(1069,128653062004760),(1072,136354877939814),(1074,16174686360),(1076,119856432111632),(1079,100949364581849157786263583),(1084,12322920481182758551622),(1085,1914091969341636678),(1086,131956832059503),(1087,108202919607636518769336358),(1088,1139543212648317117),(1089,14228791500),(1090,72544182901655031775617067),(1091,16108011631),(1092,91277957880799342247534609),(1093,15705260155),(1094,2941231),(1095,94017909022854),(1096,132505379938511),(1097,3449209),(1098,1094503917638443206),(1099,14430077081),(1100,1693419988130340967),(1101,9187564045425672847533),(1102,101167217901725),(1103,599220106552076621090846212210),(1104,118211661652110),(1105,131951059673118),(1106,3481959),(1107,442393),(1109,1058466873409683663),(1110,139102986313901),(1111,14228791499),(1112,116562125701262),(1113,116562259992721),(1114,954876934080757899),(1115,91277958128501720202207274),(1116,1044962121573064870),(1117,131957099716638),(1118,8855473062466562695215),(1119,13060772240176380764199),(1120,16980254908),(1121,2974055),(1122,932354533937168400),(1123,136349643374623),(1124,14020088512500382261301),(1125,1094495670428688586),(1126,1139543212648366288),(1127,1139531662541144204),(1128,1139547611231568050),(1129,103914385932346),(1130,132506990543021),(1131,3121523),(1132,103914385932318),(1133,3514721),(1134,136355683197048),(1135,103366442426513),(1136,707150362641645626),(1137,1245242),(1138,3416379),(1139,1134987379708313724),(1140,9335137990317962666160),(1141,1040449725382910154),(1143,1139531116141191322),(1144,1085484072322023622),(1145,133605830647955),(1147,1121530463943221474),(1148,104580717400684026562592794),(1149,139103053766856),(1150,3416445),(1152,132503232192542),(1154,70730683838633239379574991),(1155,1094504467595583658),(1157,8966171583096624423118),(1158,16644055070),(1159,1179702),(1160,16644055094),(1161,11879637135),(1162,127008760782983),(1163,9298280541963685781730),(1164,136355549880550),(1165,64987548271651009081204874),(1166,8080597228530393317516),(1167,132505111175335),(1168,9150670557827942449320),(1169,16644964481),(1170,4928942484120846334327245731487773),(1171,9150670554528803823816),(1173,129206173802669),(1174,1135039063399211180),(1175,46),(1176,1040445877024596103),(1177,995409880751382670),(1178,136351858401432),(1179,3449203),(1181,792727552393306248),(1182,3383667),(1183,132502963200105),(1185,936841640957542536),(1186,1139547611231772898),(1187,129207784546474),(1188,113812742193233),(1189,101716369547318),(1190,2596457951153937292122937868648504),(1193,1085496717645291693),(1196,126039482375444899532595231),(1197,1135043453391888414),(1198,3416435),(1199,3088755),(1200,91277958146518317667762190),(1201,1139539913106628796),(1202,1080992561818869790),(1203,2941243),(1204,936862532081139847),(1206,111830250549877308759097394),(1210,136901614207006),(1211,129208119345182),(1213,108202919603130169624551471),(1215,113259361722383),(1216,1058466322848465038),(1217,129207784038539),(1219,1044962122311188519),(1220,1139543212648317098),(1221,7674768869354344947848),(1222,113260167282715),(1223,9298280541963685331113),(1224,1139544862318485724),(1226,67077793349711),(1227,111830139837875022511693879),(1228,1139531116342493384),(1229,136355885498548),(1233,1089970077414260850),(1234,139102986403957),(1235,98967590600762),(1236,1135043461982617789),(1237,139104060407989),(1238,11585073225236054728730),(1240,3416427),(1244,98967590600734),(1245,1085497268072218825),(1249,1058466323049865370),(1250,1094503917571063974),(1251,1139547611231781084),(1252,1094495120404332698),(1253,1094503917638443174),(1254,3449191),(1256,114363102093451),(1257,138553096110173),(1258,14832730312),(1259,1810641),(1261,9150670557827942711496),(1263,136355080093864),(1265,614092315121309640780722897103),(1267,136905573728361),(1268,9298248963432396005392),(1274,1139547611231781052),(1275,1058466322915647686),(1276,118211594494102),(1277,53199082445646305766228104),(1278,9298276039463032750258),(1280,118211594018951),(1281,623993417178057513059625566343),(1282,1099011915513651410),(1283,139104597278893),(1285,1135037413930541228),(1286,132506990739625),(1287,9335151511563211866284),(1290,64987548258139110620332170),(1291,62871522110316104501043340),(1292,1040449725517127830),(1294,8560329696078256980112),(1295,1139540462124204220),(1296,1058466873409249419),(1297,1085485721589465289),(1302,6789090952341408063623),(1303,124524082349806706056069180),(1304,111225898279992691584794671),(1305,932325396946477086),(1306,8707921672962785788108),(1307,1085496717980852429),(1308,1855553423341944936),(1309,12685041810),(1314,114363102478471),(1315,968389382498762887),(1316,1085494518957547689),(1317,1950088878576943126),(1318,132506990280809),(1320,121510733349021),(1321,108203104102101054196080678),(1322,1121528814205984944),(1323,139104395796653),(1324,132506990731433),(1325,129758143275051),(1329,968360241816281229),(1331,1139543212648112304),(1333,15532708012446477598770),(1335,1139544862318485692),(1337,1085496718383489169),(1338,623994928667413969166757707983),(1340,136355549880488),(1344,129207314849999),(1345,1058466322848104590),(1349,1121523863249158325),(1350,132506990542953),(1351,133606435250377),(1353,16711868620),(1355,9298240006267967209642),(1356,139104060407965),(1357,1116991675178483832),(1359,9150666051479267770541),(1360,442397),(1362,139103053611165),(1363,12081062027),(1364,918845935957803149),(1367,98967925956662),(1368,9335110968169972957372),(1370,1139539913106366621),(1371,76171477310752275358351477),(1373,1085494518957662409),(1374,851274898848587915),(1376,6936804533563976482933),(1377,1116961434917298230),(1379,995413729243398294),(1380,1139547611231641815),(1381,9298240006267967250602),(1383,11275657359),(1386,1139547611231748280),(1387,1044962122311327951),(1389,127001244287006),(1393,1103511116020621519),(1394,986399382491603098),(1395,11437499272096421175318),(1396,1094495120404078731),(1397,8338838141910135947288),(1398,810742502202212376),(1402,14832722120),(1403,1035941169227751463),(1404,289708195400780188848757465094),(1405,1094495120403939478),(1406,1094502817254269082),(1408,128658296397871),(1409,981870484633411611),(1414,138555110105330),(1417,128656685785135),(1418,109412398870107956040917039),(1420,14942425704639981224002),(1422,15053106169082238533698),(1423,222109000056931),(1425,123617129618052973334986786),(1426,886401642303835232609103175727),(1428,1044962122311016615),(1431,1121530463808970936),(1434,1085496716705767594),(1435,1085496717511073962),(1438,9335137998015349260457),(1441,117661100073106),(1448,1139547611231649980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafc0cdc2730335 0x227c136806d026a 0x8c014801d0056 0x1d7406180010cda) (w 0x210a000c77f0e72 0x210a09ac66d01d2 0x9b63bf806f112e 0xa9c4d182170759)) (q (w 0x9b407a813d0556 0x1b0c21140f58efe 0x106c1f0886710a2 0x1f8c419828f09b6) (w 0x15c02c886d125a 0x36c33680b9011a 0x2bc25280bb01aa 0x4d202bc8750046))) (q (q (w 0x268c01b8057009a 0xafc40882a7055e 0x7a02bc19b0046 0x26410b89a301a6) (w 0x18c311401f80ae 0x3d400f806d0556 0x1d7439c877f0002 0x1e7c0ac815b02ae)) (q (w 0x4041fb80ae8003 0x188c0a1813d07be 0x7e108806d0556 0x21b41c982cb10a1) (w 0x21d433182d7072e 0xabc18488af0172 0x85c01b82bf015e 0x66c06a80d31346)))) (q (q (q (w 0xdc3764057803e 0x66c02b8109027a 0x237c4d14057803e 0x18e0cd80d3026e) (w 0xdc04f889d1345 0x66c02b80630212 0x55c39c877f003e 0x7e000879f02b6)) (q (w 0x4bc15f809f0211 0x275c05740578266 0x51c07ac10700c7 0x1b41558623020a) (w 0x11c44d1412f8422 0x4ce0cd82a70262 0x74c1bb89951065 0x10845288af5154a))) (q (q (w 0x51c01c809b0146 0x21b44d180d30212 0x4cc15f821d042e 0x1dfc097819b00ae) (w 0x40ad81570e72 0x1e7a000c79f003e 0x6000875d02b2 0x54200fc0a1028d)) (q (w 0x18542f340a18216 0x23422f412f82a2 0x4fc08180ae8267 0x66e0bf84c0826b) (w 0x27da0e9c1bb0e29 0x2222136c3090606 0x1802105c5150416 0x91c2eb42cb839a))))) (q (q (q (q (w 0x63411486e0859b 0xa5216ec5dd0bb6 0x9820e8c1d10396 0x116c16e43218452) (w 0xec616c8986875b 0x1fa21fbc31306d9 0x108e2f2880b051a 0x287a22fc34b1489)) (q (w 0xd2451a45e589ea 0x75c2ec45f989ae 0x18d6281898912a6 0x2492302c6050ded) (w 0x118c43e442b8856 0x1c3c357420f841e 0x19b61cc85468c93 0x1522225c3190895))) (q (q (w 0xe6c057466f895a 0x91c545468380de 0x14ce1388532848f 0x28ba366c6c30ded) (w 0x16ac27185eb0cee 0x17ae01281928b57 0x1b860c08587141d 0xde2376c67d0de9)) (q (w 0xf12245c48b1226 0xf161e8840f0196 0xda2207c51f116d 0x2214323470f8626) (w 0x19da39cc1ff0402 0x15a4406475d8b6a 0xc0c57a477f8b52 0x13423cfc37706f2)))) (q (q (q (w 0x174450546cd8d9a 0x292c2f347c583ca 0x1c5611487148fc7 0x224447d8ae31321) (w 0x13403b47fb872a 0x1ea026c0ad015e 0xd2423b40778662 0x11de044809480f7)) (q (w 0x202e02281ab1199 0x175a406c43f1561 0x10fc15e880d07b2 0x16d42de88d30d12) (w 0x16f4469480d8002 0x10fc2ec80010b6a 0xc3436b48118d12 0x15c01580290daa))) (q (q (w 0x1c4c0a3820311c2 0x2ad433982bf0282 0x203c2708689087e 0x42da82bd09ea) (w 0x237440885cd0ace 0xb4c2c8824f0492 0x564325402b901a 0x2012015c02b108e)) (q (w 0xae406802b07de 0x234c01585890d11 0xae00085b50b7a 0x275202bc1b51011) (w 0xdb2187c109061e 0xcc05345898112 0x164604a88368067 0x1b22024c9d70091)))))) (q (q (q (q (q (w 0x17cc3ce46738706 0x1e640ac87568dab 0xd3e1a78aa88daf 0xe7a406c32f09b5) (w 0x5741fe439f8616 0x17b43d146b78d6e 0xbec17e85309023 0xdec1a4837885f7)) (q (w 0x14c62bc85d286f7 0x63a411c5f10e75 0xedc2b044b5896a 0x16e439a43b78afe) (w 0x232c00b48338e4e 0xedc15e4843915e 0xaf2428c88b0c36 0x210e428888b1086))) (q (q (w 0x21463b685b90ef5 0x210a42fc1570bfd 0x186c42f8851087e 0x9cc15f48439116) (w 0x4040a34867842e 0x8440f38623015e 0x175c2c088670aea 0x10fc15e82af0bb2)) (q (w 0x217c428888b0c36 0x20cc0ad85fe8aeb 0x5642ff45758aea 0x20ce421857510b6) (w 0x21ba421c5790ab9 0x14842c4485b8a42 0x11e628c84788b13 0x10242fc2d1112d)))) (q (q (q (w 0x16d428e486d835a 0x18ae28f862a8a3b 0x15ba437c2d1124d 0x17bc14545178a2e) (w 0x113e2f9844e8517 0x246a215c5ad0855 0x19a4351456f8692 0x1a8e2d4896c8cd3)) (q (w 0x86a3e4c5ef0f91 0x17a43bf421b8a3e 0x16ae28785aa8bd3 0x113a145c5150515) (w 0x9bc003444f8a26 0x16e4400477f84e6 0xd5c4fa4873903e 0x16dc3ca48758bae))) (q (q (w 0x22cc2a245b78f36 0x1ab448a87d4910b 0x133c35f82009113 0x14162828546913b) (w 0x1bf216dc2a905b5 0x13c0a3489f8e0e 0x1a7a091c1270246 0x2a9c0df48a984d2)) (q (w 0x234e02a8126916f 0x17b41c3c38710a9 0x164246ec6250d6e 0xe1e41b8871070e) (w 0x140405c83010741 0x1652180c5430a92 0x7944e343a187b2 0xee41b443d996a2))))) (q (q (q (q (w 0x20ea265c4cb0773 0x1bb404a459181d2 0x20ee21388368ddb 0x502463c8c70f41) (w 0x20ec41441238246 0x74e28d81d29053 0x198a402ca931009 0x13ec549402b8056)) (q (w 0xf3c02d83c709b6 0xf1e19b84150836 0x13ec2ec834709b5 0x201421d83c70656) (w 0xd1e33182bd0d12 0xb4434083ef0f65 0xf3e3ec87fe878f 0x37c1ce827d0cb1))) (q (q (w 0x58213ec4b305a6 0xf1c168827d07ea 0x9f61a384b30a66 0xe761eb89d70a51) (w 0x2cdc0df8ae9002d 0x12457a82d70116 0xd1c19a861b07ae 0x21a213ec15d04fa)) (q (w 0x6c41ac815f015e 0x275c56a815f85ae 0x5cc0d3827507ae 0x9f4154857b128a) (w 0x23ec55287751116 0x15ec25e41a7868e 0x69a123c17f048e 0x23ec44585bb0f6a)))) (q (q (q (w 0x1ed20d3c3470af2 0xf1e44583470af2 0x39c1eb89d702bd 0x269c13a857b15aa) (w 0x91c0d3876d078e 0x23ec552888b04fa 0xf5c36e40e7868e 0x15e447d8aa501ce)) (q (w 0xfbc00b40e7868e 0x1d2a073c0e702bf 0x18c20d3c7610b5e 0x57c19a8a510b5e) (w 0x55c0de424781ce 0x91c528876d04fb 0x39e0af80e7066a 0x23da123cac7002d))) (q (q (w 0x16bc39e43c78afa 0xcac54944b38e4e 0x39c1a380171196 0x1e0a294c61b066a) (w 0x6f22bdc76d0b5e 0x15d2259c4b302b6 0x39c4e383f506a6 0xfea2bac3470a52)) (q (w 0x2b2456a84b108ca 0xf6441987070dfa 0xd1c29480e71116 0x1c1c37e82750aea) (w 0x39c1a383d91066 0x2a4c00b43d98a52 0x14a44e383d909f6 0x288a073c0e7068e))))))) (q (q (q (q (q (q (w 0xd1e17088910e2e 0x2a9416b85010bb1 0x1244270894c87b3 0xda21fdc5490a8e) (w 0x16c43b645298632 0x43e5818807021e 0xee10b803b0099 0x19ba026c1bb0095)) (q (w 0x200c3bc45758432 0xb322d8c77d0f02 0x272400c42cd8492 0x1e4458897e8c37) (w 0x29541a983068d03 0x21e22080868dbb 0x1702383c7c30031 0x9b416b45c18b1e))) (q (q (w 0xef450047179502 0x1ed624985168f67 0x9762bc83f504b9 0x7aa11cc1b10471) (w 0x109c23c41eb8df2 0x103608d840c88f3 0x181628a86051461 0x1f6639b807d0f39)) (q (w 0x117a402c57910e9 0x8c4b4445f86a2 0x1d4c2d68760900f 0x20ee2a780168b5b) (w 0x167e2f885ed0b3d 0x21a61a883570a95 0xca403387b900c1 0x136a033c08d13a2)))) (q (q (q (w 0x6bc26a47b989f2 0x199428648758912 0x115c29685e88ccb 0x222e2d486770d2e) (w 0x8dc300829f0ed9 0x1d943bb852d0b8a 0x8dc165452d833a 0x1432165c5c50a6a)) (q (w 0x138c27684a1046a 0x2c7458c852d0596 0x200c2cc819d093e 0x15a43b787650eee) (w 0x1c0437886d3085a 0x17bc35089370cee 0x14543b442358b52 0x1dcc53a4235846a))) (q (q (w 0x22ac1d4855108b2 0x1bc43b8877b127a 0x19ac2ce85130a1e 0x16f42f785230b62) (w 0x1e042b485a90a9a 0x16f421089d3046a 0x222c51c42358f02 0x17bc11a85270cee)) (q (w 0x8d63c085690b52 0x1bcc2078081163d 0x18ac0c142cb8376 0x17ec0bb861f0102) (w 0x2c5416582070412 0x173c2b040818376 0x1b7454941839476 0x148e59484888597))))) (q (q (q (q (w 0x118424684050e0d 0x1f42202c3570a76 0x19343568acf0052 0x24145478af488c3) (w 0x149e00c82eb06e6 0xfbc528452d93ae 0xa9c155800c8aa3 0x120c06283e88b53)) (q (w 0x16842d8c55d0ac2 0x1de03b86848b9f 0x17960228a670bc9 0x179a0a8c11b02a1) (w 0xef434e42bd857a 0x20d22f7c0010ace 0x15a42d5461f8542 0xb4e16983468c9b))) (q (q (w 0xd1e1ee83d10ac1 0x82342c9c50001 0x861c9837b00de 0x7d21bdc43f119d) (w 0x7d234ec51b0376 0x1d3c0308521036a 0x1a743ac83371506 0xcde3a1874d0eaa)) (q (w 0xa3c22c8a6b0d41 0xcdc16f868b1306 0x28845288309061a 0x1d842f6869d0eb2) (w 0x211c1d4822906f6 0x3b457d84950002 0xc00480650242 0x1d243aa874d0e86)))) (q (q (q (w 0xb7e3a0874b0e8e 0x1d7c22c84dd1525 0x28041d486a30aae 0x25c1df89c2866f) (w 0x142219bc3370e8a 0xc4c09e83690572 0xefc24a841f0176 0x10e445780a68177)) (q (w 0x125420f8419003a 0x15bc0198a14803b 0x155c22c85e309ba 0x2ec3a2801d0752) (w 0xcdc541874f0112 0x43a4874b0452 0x1d043a38761034e 0xb5c1f7875e803b))) (q (q (w 0x1d841d483b30d46 0xce3a587490452 0x2ee04a868b0eb5 0x294421c88af061a) (w 0xcc20f84190626 0x1bc3a087470112 0xcdc541874f003a 0x24dc37a867d05be)) (q (w 0x7d40da81a70d42 0x1d1c3aa80010452 0x17b43a1874d0e96 0x763a087490ec2) (w 0x294416c83f70829 0x4bc06e89f907d2 0x2804177874f0112 0x2dc2ab40338e8e)))))) (q (q (q (q (q (w 0x1d1401983a90826 0x24dc00e810b023e 0x8a437a86a10cfa 0x1d043a587490002) (w 0x1d842f681a705be 0x4bc143862a803b 0x1d3c06e808904c2 0x120416c898107d2)) (q (w 0x11642318757031a 0x1d2400287b30892 0x179c32183bd0e96 0x2ea019c6f7114a) (w 0xc4c3a783090112 0x272457e89c314a2 0xcc3a2811f062e 0x17b40d386f50cfa))) (q (q (w 0x1d1c00e83bd0ec2 0x20fa00ec2df0e82 0x1d6c3ab874f0732 0x7428a851f0a42) (w 0x2944465401d8e8e 0x119426881130626 0x8a4000841708b2 0x1bdc34e86c30442)) (q (w 0xce0dd851b043a 0x8a411182270101 0x1bdc34e862f0d86 0x72040c51b0bce) (w 0x112423284d31532 0x2043ad40b7862e 0x142c2f687590177 0xc343b081a7003a)))) (q (q (q (w 0x294421e843f0612 0x1d543a68743016e 0x1d043a587470e92 0x17b434e8758816f) (w 0x1d343a18761003a 0x1d2c3a387490eaa 0x17cc37642238e82 0x26243a7875b0112)) (q (w 0x159c37187590662 0x17642eb84e10386 0x8a4111843f055e 0x2dc000884708ce) (w 0x1d043a587490626 0x2de3a387570a3e 0x6ec22d856b03a5 0x119c11485e30eb2))) (q (q (w 0xea40858001108e 0x1d1c20a841b1196 0x20e1c7570e96 0x8841148227882e) (w 0x10fc00e822308ca 0x1d2c3a480b70386 0xcc05d40b785be 0x69c00e85ed0eb2)) (q (w 0x1d543a687430ec2 0x1d043a587470e92 0x42c38a8000803b 0x133c189841b1196) (w 0x1d6a019c6f70d86 0x17c42f9875f02ba 0x146c0dd80328177 0x11dc3a740338b72))))) (q (q (q (q (w 0x11642f180770626 0x1a8433e89370aa6 0x211c3a385150dea 0x1d6c0f580010452) (w 0xcc3ac896309ea 0x175c27085670176 0x7421f82af0bb2 0x1aa40b082df016e)) (q (w 0x1d243a3874b0e82 0x17b405d8760803b 0x2de4ac80008067 0x1cea05dc5f30ff1) (w 0x9420d3c7a102b6 0x17cc42741c384e2 0x5742f986328447 0x167a143c92f0806))) (q (q (w 0x17b43c942b98be6 0x17b43e64287850e 0xbbe2f6886285bf 0x145a18bc5ed0e79) (w 0x1ffa19bc40f111a 0x279c19b43b38bda 0xcc070881087ef 0x180c130801707e6)) (q (w 0xecc207818d0c52 0x9c41228b2f05de 0x80c11081d905be 0xca201c2130432) (w 0x243428080e1061e 0x84c10c889f0baa 0x91406e815d1222 0x8fc14384030486)))) (q (q (q (w 0xa1c201815d0d7a 0x18f2209c2190426 0x8ac5a144398bba 0x12340b08469061e) (w 0x175429d85010912 0x90c122823f113e 0x10e40c68861030a 0x1af420989110442)) (q (w 0x100c10c821302ba 0x90e101821d050e 0x175429d840500a1 0x6344308243113e) (w 0x9142098439030a 0x100c0ae89110d7a 0x8641018221050e 0xde44bf40518426))) (q (q (w 0x144312424380f2 0x8bc29889228807 0x14420185d3048a 0x100e11f82be80a3) (w 0x9dc26680470f0d 0x157412e845904c6 0x31406684e1158e 0x15e45a8880513ea)) (q (w 0x2ec370822f045a 0x8842ee85db1246 0x91c2eb40478572 0x91e11680cd018a) (w 0x15fc16b89f9002d 0x8b406680c5048e 0x140450f8546848f 0x100c123425d85a2)))))))) (q (q (q (q (q (q (q (w 0xa1c023805104ba 0x11c201822e808f 0x1240a0404780a2 0x9dc06480bf0d52) (w 0x11c31281d90f4e 0x156c234424780a2 0x5a201c917165e 0x104e019840587e6)) (q (w 0x100c177821b01c2 0x18941108287048e 0x11c40883b303b2 0x11fc46184ce848f) (w 0xbbc16c8313031a 0xde41bb84e10922 0xe6433681ef060e 0x22403e83fd062e))) (q (q (w 0xecc408824700f2 0x176c31282b903b2 0x11c02882870bba 0x14610c800c808f) (w 0x2a42a782f70485 0x12dc0d888410f76 0x19bc23285490a8e 0x1af4002800900a2)) (q (w 0xab40ae8a3b045e 0x1e40238241055e 0x19b40f282de80a3 0xff418b821d04fe) (w 0x764408808900fa 0x1adc1cc88228153 0x144486808900fa 0x11c12080a902ba)))) (q (q (q (w 0x2a62f8881280a3 0x1aa4306827308e1 0x28ec35e80c5017e 0x90415782ad02ba) (w 0x8141774243808e 0xa6410a82b5031a 0x2052102c3b303b2 0x163c16f42478bda)) (q (w 0x8140c682ab05de 0x90c1d98247042a 0x90414c822100a2 0x5ca028c2b9008e) (w 0x15e442184650312 0xab451d822f019a 0x14412089230c4a 0x14cc2344047808e))) (q (q (w 0xa5a028c4a9122e 0x18bc321860903ee 0x1332066c5dd0bb6 0x1acc3638a53127e) (w 0x116c1238229019a 0xa1c2ee85db0002 0xecc0c688110572 0x5c20b88dc8313)) (q (w 0x224403e83fd06d2 0x37c059831706fa 0x1efc4c7857d05be 0x76402385dd0abe) (w 0x2ce23984651022 0x80406f807d062d 0x19fc2be862f05be 0x2cc2af87bf131e))))) (q (q (q (q (w 0x76402382870bba 0x11941d9818d1022 0x1e0a059c18908e6 0xeb400040df8bda) (w 0x34c0e185670afa 0x91c0aa80df02c2 0x874109831705be 0xa1c05982030432)) (q (w 0xecc0ec82b9008e 0xb2c00b40b39022 0x14648b80510b82 0x1aa4155898f05bd) (w 0x76402882ef0166 0xa9c0a980de82ab 0x37c432815481bf 0x14417780b30066))) (q (q (w 0x76420281d91022 0x2ce2b2800080a3 0xb5c154858b0bad 0x57428185010d7a) (w 0x26ac0ee86bc81bf 0x5560ae85d90a8e 0xb6c2a484690915 0x37c35e84ab05c6)) (q (w 0x5742ba81550a06 0x133422d80008313 0x55435e84e105b6 0x17742ed82190426) (w 0x1bbc44e415582ba 0x151c24884e108fe 0x26c44e681550a92 0x63410086270c52)))) (q (q (q (w 0x17742ed818910c2 0x57448882b9050e 0x1af20aac6b700a2 0x12e450681c39356) (w 0x145c266849109c2 0x273441d800108b6 0x80431386291362 0x176c2328861031a)) (q (w 0x244415c82870bba 0x574486882300fa 0x29640e141dd80a2 0x35438941c382ba) (w 0x7de3068161055e 0x14e4102cad7002d 0x77423484b90386 0x208c03e81551122))) (q (q (w 0x1adc028815d121a 0x15fc50381f683bb 0x1f40aa889103ba 0x1440ae890d1046) (w 0x37c0e141dd8d6e 0x1b8c0c488608387 0xb6c2eb80010ace 0x13841cc89110572)) (q (w 0x1adc10e866d0152 0x77402882a902ba 0x55403c80ac8313 0x140c0c486bd0362) (w 0x8740f7866d0732 0x1adc028815d03ba 0x294c4b3829082ab 0x6262ee85db0452)))))) (q (q (q (q (q (w 0x1af20eec461002d 0x145a0fbc2ad0552 0x1f4359882309de 0x8a40c6821b019a) (w 0xd0c57c421b9222 0x154c2ab846d05fa 0x145c24084cd09a2 0x39435986c70dd2)) (q (w 0x63422d821b019a 0x176c11481dd10c2 0x1adc0ae89110bba 0xa1c2a684690152) (w 0x1440ae890d0572 0x86e46a86bc819b 0x157c20088910b96 0x2872117c15d0f7e))) (q (q (w 0x224425582e303de 0x158428083d105ae 0x224410d42438baa 0x90c2e583dd0b02) (w 0x334000822f08ca 0x57435b804703ee 0x90a066c15500a2 0x86e52c87c50b96)) (q (w 0x157c44885cb0a8d 0x86410d8465068e 0xa640c480a88437 0x12444308a1f031a) (w 0x283452c85470946 0x62610c815d1222 0x2432117c4ad0409 0x12440f7882300fa)))) (q (q (q (w 0x18bc4e682010a2e 0x116c26686c70d82 0x13841178861031a 0x244415c85dd0bb6) (w 0x86c234800102ba 0x14435b8155019a 0x40c48287008e 0x1adc0aa80cd0436)) (q (w 0x14402382870572 0x151c2518a1e80fb 0x20ba0aac219019b 0x42c00b83131392) (w 0x19f414a83690a52 0x804313862d11ca 0xdf405c882300fe 0x24440c685dd0bb6))) (q (q (w 0x151c0c480010f7e 0x21840aa82990152 0x11c1438a5908ca 0xae403e805102ba) (w 0x22448641558432 0x20bc20b80168313 0x62444e821b8632 0x11c14385dd0bb6)) (q (w 0x55427082b900fa 0x1440ae8911031a 0x20ba117c47308ca 0x57418983190836) (w 0x90c0c484ca8487 0x1b1c30482950216 0x17342af8459099a 0xa1c2ee85db0f8a))))) (q (q (q (q (w 0x138415c807d008e 0x864337837d02aa 0x57411788610152 0xee4267424380a2) (w 0x1982123c5dd0bb6 0x20bc1db82d70342 0xa1c0c482470632 0x138415c807d008e)) (q (w 0x19bc1be81550a02 0x1440ae822f10c2 0xa6412141a18432 0xec41b541a18342) (w 0x19bc1be8189042a 0x133422d8861095a 0xa44328867b0d86 0x176c14c80a90452))) (q (q (w 0x8640ae89110bba 0x384050841c842b 0x1854019890d07a6 0x10dc33f88670bae) (w 0xb64180836b074a 0x574488835f0bba 0x1afc26640a18432 0x176c0c6845b0402)) (q (w 0x284417422f8bba 0x57412383130632 0x12b4337848706fa 0x8540c4822f10c2) (w 0x13840d0800108d2 0x1f4143821902aa 0x1440ae89110572 0x287c47d80de8143)))) (q (q (q (w 0x5a0aac15d03ee 0xc240aa41a19576 0xdf41238319105e 0x57415c807d050e) (w 0x20aac0510142 0x634117889d0436 0x17742ed846510c2 0xae403e8047050e)) (q (w 0x856028815d1222 0x26c426684590341 0x152410181fd0c4e 0xa1c2ee85db0956) (w 0x68610a81550572 0x19f41b682d9091d 0x133c44e86c5030a 0x86e2ee85db0632))) (q (q (w 0x20bc47d84b90385 0xa1c2a684690436 0x1440ae82b900fa 0x70e10a81a10142) (w 0xb5c35e821304b9 0x5740fb87bf0802 0x37c1a382d6842b 0x7f4101854704ba)) (q (w 0x116426686c70c5e 0x6840e18001042a 0xa1c2ee85db02aa 0x2840fb82b9008e) (w 0x20ba06fc05102ba 0x17744dd83db0896 0xc7c10e88230572 0x5740fb82130d7a))))))) (q (q (q (q (q (q (w 0x2184546833682ab 0x19f448882b902aa 0xa1c10181fd0c5a 0x1af418f80010bba) (w 0x62406f84e10426 0x57405081f700fa 0x8a4054415580a2 0x17542b381a18aa6)) (q (w 0x5541be8809098e 0x189c4ae831f0002 0x80c10981fd0d7a 0xae414385dd0bb6) (w 0x62406f84e11222 0x57403e80a103ee 0x37c27080cd00a2 0x57405081f70312))) (q (q (w 0x203a028c07d00a2 0x17cc3be407d8be6 0x3362f984ae8143 0x1f6206fc2a90dc1) (w 0x85c06641558be6 0x159c1fb41c38422 0x14ac17282dd04c6 0x26c426884cd0586)) (q (w 0x116c19b862708da 0x165c2ee85db081e 0x86e2f9885c842b 0x434111843f0141) (w 0x33414b856d115a 0x148c31384b111ca 0x8540aa821b03fa 0x17742ed82030386)))) (q (q (q (w 0x11a436a80df050e 0x14403e80010452 0xdec0f385d882ab 0x2840858223087e) (w 0x23940a982970ada 0xcc0708ae70c76 0x98c13a8277019a 0x41148155057e)) (q (w 0x1f406f82870bb6 0xb5a03ec0510daa 0x2d4440283d102be 0xae4023807d11a2) (w 0x11c02880ba808f 0x1b540a98412808f 0x11c15780510142 0x11c0288922808f))) (q (q (w 0x1f62c0860e808f 0x11e02880470c49 0xdaa028c4630ecd 0xc4c02b40a183c2) (w 0x1b5202bc4d709b2 0x2ee202803302b2 0x2042066c36702c1 0x574202803302b2)) (q (w 0x2240a840338176 0x37e00c89c68177 0xf741ec882d0bc9 0x1ad40fb85d914de) (w 0xcc0ec892309ea 0x296c1b44151808e 0x1b94317867b03fa 0xdf410185dd0dd2))))) (q (q (q (q (w 0x278c35b81891376 0x17641ee81510956 0x179410986bd063e 0x1ad40fb8a6f09ea) (w 0xcc49181d9008e 0x24442ed81a082a7 0xc7c0008a6f0ace 0x7dc2f282130d7a)) (q (w 0x11c0ec84f50d6a 0x54e0a980331246 0x6240a9845900ad 0x26ec4f1837d0d6e) (w 0x1af418f81510956 0x29bc101821307ba 0x1ad40fb85d90bca 0x248c02381d909ea))) (q (q (w 0x84c3b340578066 0x76449184f50bca 0x11c44080470066 0x54601981d91246) (w 0x54e01985f10f01 0x45414a8a5b0815 0x176c21088e9105e 0x182410c82990152)) (q (w 0x11f4358865f0d66 0x13d42fb8a0d0922 0x24440c68923008e 0x21840a884590bba) (w 0x764157815300ae 0xdfc26d40a98066 0x208c35b837100fe 0x26442bf80b91122)))) (q (q (q (w 0x11f4359862f0152 0x202c5068a670922 0x13d42ee85f70432 0x634491804703b2) (w 0x1164019891110c2 0x2a602b815108ce 0x2a42f2831f0f81 0x13d402b815108ce)) (q (w 0x11c019892303b2 0x160c5024033925e 0x7c43f140478592 0x15e01987150452) (w 0x2054c21112fd 0x118c1e34115920e 0x11643b3896482a3 0x159c2c385530f46))) (q (q (w 0x14d424884e10b4e 0x24dc3ce85370c0a 0xcc14780e70d42 0x5c1f9874e82a7) (w 0x53c14840e181c2 0x6340f886bb0bf6 0x9843ef8259032e 0x20c4070805715ce)) (q (w 0x21440b882b0f5e 0x165c11981530112 0x1b4c141822904e2 0x1a84301863f0eba) (w 0xa3c07385e70c12 0x2a4101821d0066 0x2042c97f0002 0x8ac00040a9877a)))))) (q (q (q (q (q (w 0x53e2be800081c3 0x20a9c5810001 0x157400041558abe 0x6262b0800082bf) (w 0x20cbc5630001 0x15342c641a188c6 0x7662a684688387 0xf220f0c5590001)) (q (w 0x15fc00041e78a9a 0x7de019859c83e3 0x166a10ac0330b31 0xed4000421b8066) (w 0x8ae1e080008447 0x1722117c0330a69 0xcc2e242438066 0x9760198456848f))) (q (q (w 0x8c213fc0330b8d 0x153429e42318a9a 0xa1e2a684668507 0x214ac54d1335) (w 0xcc33842b98db6 0xb26164800085bb 0x19da16fc8950001 0xcc34f42e58066)) (q (w 0xbde01985e685df 0x1aba17ec0330d41 0xcc37a43018066 0xc6601986f6862f) (w 0x1c6a19bc6550001 0xb3c00043438066 0xd1e3818000859f 0x21afc38d0001)))) (q (q (q (w 0x112400043678df2 0xde647b800086e3 0x27a21bdc0331461 0x27f4000437f8a9a) (w 0xe963228000871b 0x2ada1d6c54d1091 0xcc2e143b18a9a 0xed62a688448767)) (q (w 0x1c321dbc4110001 0x20f400043b98066 0x2bec00043bd8066 0xba601982e88783) (w 0x7d2088c1110001 0x1c2c00041f58066 0xf2601987c6878f 0xd8a0d2c1a50001))) (q (q (w 0xcc14643638066 0x12e019804a851b 0x1d421e9c03308d5 0x153427e43d98a9a) (w 0xfde502800087b7 0x198a1fec0330cd1 0xcc38844018a9a 0x102e01987228807)) (q (w 0x192a207c54d08a1 0x23cc00044118a9a 0x6600c80008827 0x220bc0330c55) (w 0x232c000441d9216 0xd9601983648873 0x10ae00080330855 0xbd221ec54d092d))))) (q (q (q (q (w 0xcc21142f58a9a 0x112601987148847 0x2225c9cb0001 0xcc36644518a66) (w 0x116e019875c88af 0x2c32097c033025d 0xcc17d44618a9a 0xeee2a683ba85f7)) (q (w 0x1922231c54d0d11 0x111400044678066 0x11a630d8000888b 0xfea16dc2db0001) (w 0xcc0e943fb8066 0x11ae01988a883a7 0x2015c54d0055 0x21c000446d8a5a))) (q (q (w 0x11c65478000810f 0x132239c5270001 0x16c4000404d8066 0x7ae0f5800088ef) (w 0x18120c1c1830001 0x173c000448b8066 0x153401982bc892b 0x125e019869c857b)) (q (w 0x2019c0330101 0x1f40004081863e 0x146028800080fb 0x206fc0df0001) (w 0x11c000420f841e 0x60a88000808f 0xcea042c54d0109 0x138412141518152)))) (q (q (q (w 0xcee28d892e863f 0x128e3ce88a3045d 0x49e05e81270285 0xb72254c0791291) (w 0x8a40e944ab8452 0xabc0b5894a895f 0x236c1c0827a82d7 0x1cb213dc3430cbe)) (q (w 0x10cc30f434385a2 0x12de550876a8703 0x12da1d5c3ab057d 0x9dc1d544b98056) (w 0xc72263c1590e92 0x4ec15387cf155e 0x56c26387490e4a 0x275c3c584b702b2))) (q (q (w 0xabc30987fe863b 0xa6c13544cb8532 0x20d410a819d053e 0x1ea43f98ac30cd6) (w 0x5a135c7fd0546 0x134655284cf87e2 0x5643a4826b0ffe 0x108418e82e50de2)) (q (w 0x1e2c25c84b70546 0x4140b5431d8fd2 0x1c943ff816b8756 0x5640ad874904d6) (w 0x1bc43fe84b70996 0x9ae15182e50e02 0xeac13189a505dd 0x89433244cb855e))))))))) (q (q (q (q (q (q (q (q (w 0x200c326849f09da 0x138450687f90942 0xeac14c87cf048e 0x12443f587a90fe6) (w 0x10b410a8263033a 0x1ffc561866b0862 0x1ff425b826b0996 0x24dc17287010de2)) (q (w 0x1e2c25c82a305fa 0x1d220cec31d0fd2 0x13443b54225914e 0x5aa135c2251542) (w 0x5a0b5c26b055e 0x1286037826b912e 0x243c112816b096d 0xb541ef830e82d7))) (q (q (w 0x12dc25080a687bf 0x12dc09b82be8943 0x132e1aa826a8973 0x7c268c2a7155d) (w 0x2aba00fc4b713ae 0x132c052801f01a6 0x1fda00fc4b70942 0xd1c3f883a908f2)) (q (w 0x67425d843907d2 0x6cc185839f0dd6 0x1ffc01280270046 0x1fb41be807902d6) (w 0x9615f84b70f9e 0x109c08d88350779 0x1eac02c841b0fe2 0x1fa451d87fd004a)))) (q (q (q (w 0x101414c81390262 0x1fe4289878b057e 0x34445980b90fda 0x2740b587ff01aa) (w 0x1eaa012c4b7003e 0x42402a80c30046 0x12dc2658025094a 0x134409e4025803e)) (q (w 0xc02013c4b7015e 0x5ac3ff819d016e 0x1fc4202878b0546 0x4ec3f483cf0832) (w 0x9c04c82bf0532 0x5ac3d580c70186 0x4240118025096e 0xc742344027803e))) (q (q (w 0x16402a80ef027e 0x9c0048065011a 0x7c25b81090046 0x9425c80ae803f) (w 0x7c0698aaf003e 0x18c0a3401f896e 0x9bc1398aaf0f9e 0x622011c105096e)) (q (w 0x1b401140258192 0x7e00f84b71296 0x1f3c011c107057d 0x7c04d8037096e) (w 0xdc3e784b6804f 0x3ec1d54059803e 0x1e9a031c01f00b2 0xb5c1ee81890192))))) (q (q (q (q (w 0x252c10880ab06a2 0x2641ef83f88133 0x26625b813d078a 0xfb416b88b31265) (w 0x9c18e80990032 0x294402c878b098e 0x18c00f8039096e 0x1b44a5830e804f)) (q (w 0x18c25b802700de 0x40455782be804f 0xafa031c4b701a6 0x51c036809f1296) (w 0x7c02c8063004e 0x62200fc90f096e 0x7c11240278442 0x16652b88fa803f))) (q (q (w 0x140c02c82ad0bb1 0x22441b089da80b3 0x175400c846d03e2 0xab428183ad0bb2) (w 0x57402cc059002e 0x9bc139800a80c7 0x12610e80488133 0x56c007409d8c1a)) (q (w 0x133c0248160801f 0x274221844105ae 0x63432b87988093 0x209c1e4409d830a) (w 0x1e240dd809d04b6 0x76411482f70c86 0x110c16b82af02d6 0x22ec21f85b70882)))) (q (q (q (w 0x5a04ec79b0092 0x6343cc866108e6 0xcf447c40c7830a 0x4c0b48043023a) (w 0x258412d825f00f2 0x190c32f8209040e 0xbdc18b83c90c5e 0x16dc3ca878f0f2e)) (q (w 0xafc131879b0376 0x16dc0dd83c90406 0x24bc21080c70f36 0xabc0b5878d013a) (w 0x110422182d70f3a 0x4e02488bb087e 0x1e8414684a90515 0xabc15f81110406))) (q (q (w 0xdcc1d48406813b 0x97c06e8309158e 0x64170809d04c6 0xc5c321865f002e) (w 0x1e24329818d05ee 0x10844bb81a50f32 0x1e7421f879502d6 0x276220844305ae)) (q (w 0x1d040f380c1061d 0x98c06e80f313f2 0x190c0c687db04c2 0x118c16b851105ee) (w 0x24c434940c18452 0x26540b0848d0f22 0x118c18483f1061a 0x1084060879905ce)))))) (q (q (q (q (q (w 0x1e3400b879d05ae 0x124009809d0f12 0x110c21f844102d6 0xc0c31c4013855e) (w 0xc543a7409d8d26 0x2742298011110a 0x145418b83650cbe 0x1d4c17c811b125e)) (q (w 0x1d6c22082af154a 0x1240b086a9003a 0x1d0c3aa87210e96 0x15c09740118842) (w 0x564008409d8a2a 0x4414384de8023 0x11241898759036a 0x8a408d84530ada))) (q (q (w 0xc5c304865f0e96 0x1d4c3ad851505ee 0x118c024842102b2 0x1a6c497816b087e) (w 0x463548013002e 0x7fa060c1570ee9 0x5142fd81870412 0x7f2063c515029a)) (q (w 0xa0411b82a5039a 0x11740b28552823b 0x47414882e9036e 0x62c2fe86a50cb6) (w 0x4640a58117031a 0x8a404e82dd04c2 0xbdc30486430c5e 0x16d428a82fd126e)))) (q (q (q (w 0x1f6c45f8552822f 0x31c35282370476 0x11240db81b90bfa 0x38c0a481d307a6) (w 0x190c49b811701ca 0x145417b82fd0c5e 0x24bc071c2290b6a 0x1ddc3b7876d0efa)) (q (w 0x5ac2de81570eca 0x136c457803a822f 0x6d43cd84370876 0xa4417489b90f2a) (w 0xab42e882a910ae 0xee3c684110532 0x10ec38b85b31319 0xee417487950f36))) (q (q (w 0xbdc304878d10ae 0x1c5c22341198a2a 0xf5c2d987910512 0x74c224879b036a) (w 0xafc10181190256 0x182401d876304de 0x10443ce851505ee 0x45c3c68229125e)) (q (w 0x44306816b0092 0x76443a87988233 0x1f6c1ed8185031a 0x84415f826304ee) (w 0xec43381191372 0x145417b86430c12 0x1e743c68229125e 0x1240b581170822))))) (q (q (q (q (w 0xf0201dc60d0022 0xdc41138413018a 0x9e2b38026818b 0x42208cc93705f9) (w 0x23f41804035806a 0xc6208ec50f0fba 0x22d4478412b8cf6 0x22cc1ba413985a6)) (q (w 0x78c306413b811a 0x596007866682bb 0x5ae4e9810f0811 0x1cf20d2c15b0e65) (w 0x1cc438f87350066 0x201a0e6c7270e52 0xf9400b41d39122 0xf9c1f688b083c7))) (q (q (w 0xccc090841e83cf 0x8260d2879883e3 0x63413082290c41 0xbf430181a5003e) (w 0x63419041a588c6 0x6943cc878b0f1a 0x69623182fd0c06 0x129447588870306)) (q (w 0x7c4497813d027e 0x79a0c1c06b0652 0x4e409d818300aa 0xfcc44b83ed0652) (w 0x3740f183e701f2 0x4e600180ed01de 0xabc51d89a90311 0x48a09dc0190246)))) (q (q (q (w 0x2941a88217157a 0x1540358623014e 0xaac28340a78242 0x60e091835d055e) (w 0x137c0c1842104b9 0x21f4143831711b6 0x60e23182530746 0xd5c40681d90419)) (q (w 0x4bc3c641f180b6 0x24bc147897f07a6 0x60c0f881230532 0x1ac09d819d08c6) (w 0x16c090805d0216 0x225c1f683f3014e 0xc5c46d825c814f 0x1084129892f051e))) (q (q (w 0xabc19a813f0277 0x225c035813d123a 0xa9c155800b1286 0x1ac053813d094a) (w 0x3e407f80fd112e 0x3bc06e87d707ca 0x29e09c800301da 0x18bc1b58af703fd)) (q (w 0x3e618b82f70cfa 0x3f64198a210669 0x3fe22681e90415 0x288419681c100c1) (w 0xb74114878c80c3 0x48c00c8463025e 0x60e06e826301ee 0x283427484f7112d))))))) (q (q (q (q (q (q (w 0x9cc10c82bf055e 0x7c20b8208833b 0xcbc07e84db036a 0x18207ec86f09ee) (w 0x11941c681a50242 0x24c4bf80fd0dfe 0x95444b806b0d06 0xfcc0ce84ad0362)) (q (w 0x86411682bf055e 0x24bc0bf817d04e6 0xa0c090801880c3 0x1ac23d813d028e) (w 0xfcc44b83f1097e 0x34c001853b0fae 0xe74035814681fb 0x3f41f880d3112e))) (q (q (w 0x1cfc3f782130016 0x2c4c0c1801e81fb 0x16c052897f0f72 0x42c02a805d0242) (w 0x2641098069027a 0x1cfc07e80f701f6 0x4e4053892f00c2 0x37400180ef01da)) (q (w 0x17601584aa80b7 0x1a0a030c5931241 0x84c2824069843a 0xcec28f8324814f) (w 0x6ec22b40ed925e 0xb1c161892f0676 0x3be40084c310e6 0x23ac2a3834d112d)))) (q (q (q (w 0x294408f814081ef 0x68451b81ea81f7 0xb1c2da899681fb 0x3f440f4139858a) (w 0x4ac2c440fd81de 0xb0407e88170a42 0x15da07ec7d30586 0x3f42d7882500c6)) (q (w 0x3f6077881f0342 0x60e16282c30819 0xa5c0da8b350e2d 0x205c37486090452) (w 0x1f4c372867b0b12 0x60c40d82c30582 0x16d409c86e70cbe 0x676077881f01fa))) (q (q (w 0xf4452882e311e1 0x4344e1841b0ede 0x206c198819d0216 0x197c2c488170306) (w 0x4e437286e70cf6 0xb0c16080fd0b6a 0x20043e980ef103e 0x112c1b7891e81fb)) (q (w 0xf1c2568a4905e6 0x280c45b86fd08f6 0x13dc27a81a1071a 0x3f43c7410d89f2) (w 0x60e2dd818281fb 0xdf403f84350e51 0xb0c160887906da 0x23c421289da80ff))))) (q (q (q (q (w 0x1fc40b87fb0662 0x209440d84f5066e 0x4e407385af0b76 0x229433e895d0632) (w 0x63424086b10d56 0xb0440087d30a3e 0x1fe07e881d058e 0x1fe03f80ef103d)) (q (w 0x145416382c112f5 0xc6207ec07f1042 0xb0440d85bb10f6 0x3f20cec5150586) (w 0x3140d0881d0cf2 0x1f4c16182c1033a 0x207c400807f1042 0x16d408c419d81de))) (q (q (w 0x14540ce81198272 0x200403f88210fa6 0x1f4c28a81188273 0x466400807f1042) (w 0x10e209cc1391031 0xd7c444419d8662 0x9b44cc41a58342 0x209440d80a90662)) (q (w 0x229432f83e10306 0x69440e80fd0d62 0x3bc08c881f1032 0x200409c88170f1e) (w 0x1fc41087d30a2a 0x275c475407f8fd6 0x3f62d0837881df 0x8b40d0817f0059)))) (q (q (q (w 0x13c459186ce8233 0xe0c3f0837b039e 0x60e1eb87b68273 0x7aa0e0c1a10719) (w 0x1420e7c1a10cea 0x13dc2fc84f7014e 0x2a407e81a1068e 0x7ac3ea82df07d2)) (q (w 0xbc448a847106ce 0x2a7c3b340a78342 0x2a7a07ec485119a 0x4220f4c2d10c6a) (w 0x7a414281b1035e 0x38405f80fd0896 0xd0c11580b307d2 0xc9c19780df02de))) (q (q (w 0x251c27d82cf0692 0x6840e781eb05a2 0xd7c16440bf814e 0x46206fc1a10456) (w 0x184207ec22d0336 0xb4407e838d02fe 0x29c06f81a103d6 0x17c16781eb09ee)) (q (w 0x251c05380df02de 0xeda02fc1a103d6 0x29c004847b07c6 0x5f445b40df8342) (w 0x2cc22580e10322 0x37c0b7822b092a 0x7ac4a380a700be 0xfda02fc0bf0342)))))) (q (q (q (q (q (w 0x1a12023c04702a6 0xa6053802905e2 0x1e72053c15b0f39 0x17f205fc77d02ae) (w 0x1fc2fa40df80fe 0x46603f84ea81fb 0x7d20a9c07f1631 0x1fc0a2416f80fe)) (q (w 0x5a603f8168828b 0x7e20cdc07f04b1 0x1fc01941cf80fe 0x7a603f84968067) (w 0x38a063c07f018d 0x9c16e407f80fe 0x2402d402785de 0x38e28c852880b7))) (q (q (w 0x1ce20f5c37d0d91 0x1c720f8c079011a 0x1e820e6c737039a 0x1e7438e87991072) (w 0x1864451864083eb 0x7e60ad879d0f36 0x3fc1884209839a 0x2c0404681f10c32)) (q (w 0x3fe24c887e811b 0x2804473811f0c61 0x76448a41f180aa 0x2a40f883c08417) (w 0x239c018807a83e3 0x294408f873d0872 0x27e444b863102b6 0x1e8c05481f10782)))) (q (q (q (w 0xffa03dc3410ec2 0x85c10887cd0efe 0x1cf4018806f014a 0xc63d1863102b6) (w 0xfb4473885f05ae 0x920f8c3410ec2 0x3440a3813f1352 0x641a8879e804b)) (q (w 0x56c39e806f004a 0x27e416b83f30c62 0xfb43d181f10456 0x7c603d83410ec2) (w 0x1acc0da862f0401 0x1164232848109b6 0x24bc0c682b90a3e 0xd2c1ab8a1910c6))) (q (q (w 0x1bc01287ff0032 0xfcc318815b0e7a 0x27e41f482d705b2 0x1d841f687a30456) (w 0xe1a012c0790682 0x4e2095c1c90256 0x148417287c90da6 0xa44318617066a)) (q (w 0x21c4290812b0986 0x1a449788370ffe 0x21dc0ad873d011e 0x225c1f9833f0c62) (w 0x1e401288e70036 0xd043b0807b03e2 0x963d187cb10b2 0x2164014c07f1029))))) (q (q (q (q (w 0xd1203dc1570f96 0x21c209cc39b043a 0x56c39e813900f6 0x16a405e407b8f46) (w 0xc405288e7006e 0x1cf403781590ec2 0xc631887a302b6 0x1ee012807b125d)) (q (w 0x1bc05583510061 0x18c43d1815b0e7a 0x218c3da88708063 0x25c00d820b00d2) (w 0x1cf43188031125e 0xbf44e6886b02b6 0x1e8c3ff807b09ce 0x6e01288770802))) (q (q (w 0xda411784c903f9 0x21c449783830112 0x19ec00d8203043a 0xb9418c862f0da6) (w 0x1ec273886b057a 0x56c39e8401106e 0x6e01287a30ffe 0x8744388029125d)) (q (w 0xa63ff87cb10b2 0xdc47385a90045 0xa401880af011e 0x55c16a80251166) (w 0x5643b0863100de 0x8e3d1815b0e7a 0x1d8401183f30035 0x1d8200dc7a302b2)))) (q (q (q (w 0x6e00d8341112e 0x8e14f81d10485 0x961be83230485 0x17ea014c521125d) (w 0x394133803181fa 0x2324011831b016a 0x114c05d85550806 0x238c24884e10236)) (q (w 0x24bc2a485470e82 0xdf41c28719043a 0x236c304870104ba 0xbdc17286070cbe) (w 0x26543ad8029062e 0x7c3af87430eaa 0x1d843a984270b5a 0x5ec07d82fe8047))) (q (q (w 0x35c134893107f6 0x256c3d187a100ca 0x13e4182868d1372 0x44c02283070fea) (w 0x87433681ed003e 0x1e7436b839903de 0x584354879b0f22 0xcec07885e101da)) (q (w 0x24bc28f85150a42 0x29c39b404582b2 0x30c1ea81c280d3 0x5c4007804704a2) (w 0x9bc3d6805b03c6 0x3e0b082a701a6 0x1ee1378273075d 0xa5c021810b02b9)))))))) (q (q (q (q (q (q (w 0x7cc0c580df07ae 0x1f6c351850d016a 0x182449e825715ce 0x86c37d86f10c86) (w 0xe44448849101aa 0x1e8c4ad85470a86 0x1e842f281c509f2 0x9bc13b82bb1372)) (q (w 0x147c0b085e104c6 0x14843c887850f2e 0x8a419d879b125e 0x1a34076801f0f1a) (w 0x30c03a813c8087 0x16c0df8667166a 0x84c48080d30f5a 0x1e440b08043057e))) (q (q (w 0xcec3cd892f0a42 0x74c18740438d1a 0x94459a85a507ba 0x84c48081bf01a6) (w 0x9aa03ac003057e 0xaec27c85470722 0x1411880750efe 0x1e440b0868d0086)) (q (w 0x24bc19d879b0a42 0x1164102400581da 0x138415f82990766 0x9cc17a87a312b6) (w 0x8642568b3d14b2 0x1e643c68229000a 0x7c3c880ed0f36 0x147c29081610676)))) (q (q (q (w 0x23142434005925e 0x8a42b483b308b2 0x1484395851f0e66 0x10e39e8727125e) (w 0xa6402181a50219 0x63c27082bf034e 0x12b459e8a5904e6 0x7c0bf817d0432)) (q (w 0x1ccc19d873502c2 0x24bc290872b0a3e 0xaac15383ae8087 0x201c18785a480eb) (w 0x1d9c241824b0f4a 0x1692047c53f0a76 0x34c1c88395073a 0xfd4522800e812f))) (q (q (w 0x23342a084f709a6 0x34c047802d012e 0x58415f8213075e 0x257c10d400f80ea) (w 0x684114837f0aa6 0x12440ee85e108b2 0x69c2f284f90a86 0x98c13b82bb00f6)) (q (w 0x1c9c0218075001e 0x56c39a87330e56 0x145428f8069000a 0x24bc19d81610a42) (w 0x7cc4974005803e 0x14306400f8522 0x1b41598146800b 0x1144d2846a805b))))) (q (q (q (q (w 0x2364008802b0087 0x564022866b0682 0x4600f82690d52 0x17fc21c84d30189) (w 0x4c2ec80430ca6 0x56446380110d52 0xd9c20e4043803e 0x1ef43db81830dae)) (q (w 0x624013822101ba 0xbdc321801f0152 0xdf4345853680eb 0x124403a82ff0d72) (w 0x11ac20186970ace 0x11402181bd05ca 0x231c008826902c2 0xbfa021c01f02b2))) (q (q (w 0x11ac4ca856700ea 0x231c1348791008a 0x1ee0ac879d003e 0x1d417f80250d71) (w 0x1a5c38085670922 0xb94235840300f6 0x236434681bd042e 0x440218299055e)) (q (w 0x58435488c704d2 0x4600f8159008a 0x270a012c1b90061 0x1e72018c3bf023e) (w 0x100c3e4849103de 0x133429783c88087 0x6143ed8adb0376 0x2b5c45c879d08b2)))) (q (q (q (w 0x1b0c24886d703de 0xc6420180430c86 0x10e0b0801f05ee 0xac2ff80130339) (w 0x238c02181bd0ca6 0x1aa446382690f12 0x564022801f0022 0x151402080ae8023)) (q (w 0x1041f588b28083 0x9d44ba806d0422 0xe4c3d2404182c2 0xbac2478a9303b2) (w 0x5840c2818d0dae 0x1f6c07982608087 0xbdc32180758452 0xbfc18f40438086))) (q (q (w 0xa2426d829911b2 0x1e6c15f8031064e 0x6fc14689610406 0x8403380791466) (w 0x1c043cc86230726 0xc617b862f05ca 0x19e070814f0311 0x22e43cc818d0061)) (q (w 0x85c05787f50346 0x28cc11580671372 0x2a4c1c9806f0042 0x10431187890086) (w 0x58435480e711c6 0x440ac8045003e 0x19f424880a08043 0x122a018c3170916)))))) (q (q (q (q (w 0x26e422880418922 0xc2021c79d0406 0x18bc36b81ff030a 0x10c04282f7051a) (w 0x334101879d0a6e 0x7c34689b9057e 0x39c0108791008a 0x5644ba86a90f12)) (q (w 0x63403a40318022 0xed417b87990c86 0x14bc1234043803e 0x169c53985670f3a) (w 0x251c22c847d0922 0x105c4b081b50f36 0x18bc1728701051a 0x63417e89cd05ee))) (q (q (w 0x1e542b3817480cf 0xd240d884390b4e 0x1d605580a506a2 0x1e742d385670b55) (w 0x1b5c16584b115b6 0x1bc03a807900ce 0x10c54986a902c2 0xafc14c82af11b2)) (q (w 0x7c4ba8031042e 0x1e2447180e7008a 0x56400881610d52 0x3642a880188063) (w 0xfac06c404387d6 0x285c1be825d0842 0x10c22d869707de 0x5f4155806d0422)))) (q (w 0x1aa447180310302 0x114008802102c2 0xa6c0dc80c68023 0xbdc1e984490c5e) (w 0x7c28a807f013a 0x43 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1121525515335147634),(2,1179759),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,94905178345234923291820071),(8,14429650969),(9,139103053258782),(11,214),(12,995415378846400626),(13,1135025313664811132),(14,120410952892440),(15,54),(16,166076905002017269389685666050000044654618),(17,9298276025714170519576),(18,16616546738238034447419776886573776902),(19,519971693201983498319590514710),(20,909391),(21,10537099379),(22,9335043388333347733649),(25,20771662167917747351698897698812084255),(26,6789163011584847675527),(29,139103053250675),(32,8596732239630966325295),(33,5050852367792775145740444273574002),(35,9150643533480057020530),(36,16980517085),(37,4501500982933449949210),(38,36876296263860555367178266),(40,1062978720179257458),(41,111611974123661),(43,2474738731102176432111611260616719),(44,139104865886381),(45,10537328779),(46,47454581666439546666410006),(47,1058472920454709362),(48,74962293182703257513205928),(49,16980517037),(52,16107307120),(56,7674768869355418689672),(59,129207784661199),(62,1139542662825025650),(63,20605366691575290173057595742850637852),(64,1139540460714762354),(65,1139532216189296793),(67,1139527816330846322),(69,129206173704365),(70,6125881982252308332617481857671215),(73,13825605775),(74,1504264403250921486),(76,101716369547403),(84,120410953375858),(89,124258908258418),(91,126035128894303908177338399),(92,132505379938449),(93,86441553765684210439544854),(94,990895282651816076),(95,16107405424),(96,119857237147679),(98,124259512541298),(102,132503769120920),(108,66498742345067553988214924),(109,121508719665298),(113,12322906976431257542670),(115,2039931),(118,7651319838),(119,1040453024387555530),(122,8154294143277977444492),(123,72846303995931744575815833),(124,4665464277012365916449988483080206),(125,8080574727574888022163),(126,1751918947952836614),(127,108203325463027738143694886),(135,119857236664347),(136,9335174000970690699378),(138,1062978720179241074),(139,1139542657589993503),(140,309519165997517732022256468002),(142,4612235519711515476028),(145,8117549280515599794322),(146,109411771653779054783848495),(147,8117549280515599728778),(149,623994323983066660772497965070),(151,4501500966988316590094),(153,7674777866107433869448),(154,544756487922148345432622899340),(157,1080985420429394042),(162,14351814606019314769930),(168,70730241089747271422132338),(169,1824026575273435208),(170,134155586650226),(175,134155586912370),(176,1245328),(177,80273610948643),(178,80274013634694),(180,247605841542286926641138581510),(181,856730677555601916623751626783),(182,98967590600871),(183,20771418746801553740151044205434912799),(185,124806650757288),(187,14905419600110310195234),(188,92918531571846),(189,99515601338502),(196,134154512908402),(200,11275657350),(201,15436406918),(203,1099002567986659442),(204,9297861641219789971484),(205,14351832620417824284678),(208,129208120270962),(210,1058472920455176306),(211,16644178040),(222,16912441374),(223,11544125578),(224,76171477279255116050219122),(230,623994323982733348215953154064),(231,30225322453892447301099559),(234,98967926169768),(237,1135043460169924701),(240,134705409843314),(243,968387729607024782),(244,2535566149850188328264132368547871),(245,941321049181347888),(247,132506722099345),(250,111230326070596808080744478),(251,206716307144760),(252,111230473644551596780412945),(253,1711436585662898236),(260,911200040096166680830176321583),(263,1080988718964031599),(266,206716307144808),(273,118211795902578),(277,118211661160562),(278,12081062034),(279,13577312605488510795824),(280,12013682803),(282,9150287690829002579996),(284,128102769434758),(286,127243722429311588778786836),(289,14020088513050138345532),(291,14020088513050675347516),(297,131955220938833),(299,11437526291494759424041),(302,23623073872),(317,20106906185728307702653642489452511238),(318,16912441373),(319,14020088513050675216444),(323,15436898419),(325,36876702119275415650828335),(326,4501469454986541129742),(327,131955220668463),(330,136355884990579),(334,1135026962529230879),(344,995410430440046736),(358,139102986379445),(359,1062978720179503218),(365,139102986346610),(370,27716960366),(372,481918149437308975),(375,549505682778210360),(378,136905372278899),(379,28992028782),(381,13577312605488510738503),(382,28186722414),(383,138553095594014),(384,27918286958),(386,8892398125847945208020),(391,8154379716068944035988),(395,28723593326),(396,28455157870),(410,16913219707),(413,909419),(417,16644677784),(423,111611974221965),(431,15168348274),(433,25233924197),(434,4501501000527783804954),(437,12322920481182758518798),(448,4612231017211600789533),(454,9298276030114096889970),(459,986403230916870298),(464,138555110105268),(466,9335038899576925937778),(467,8855432564711244300430),(471,810742502202146832),(472,76171477031524700146016371),(477,119860928594035),(478,440744437123811430374228590618),(480,986406526230118514),(481,14631002247),(485,9150666037728392446044),(489,4243246565901516333082),(492,76171477301709337948700728),(496,1909594969066029115),(509,4888575750733743588933439448645688),(510,614090803520885369427733725240),(512,16912441459),(517,14020088505352482938909),(519,981902925864427635),(520,8255332382),(529,91282533493025986486591502),(533,4612199489264155058205),(535,1139532216458207385),(542,9298276019114752237646),(546,9335173996571838972018),(551,4612235524109964730447),(552,136904768397426),(553,12765561280205473407007),(557,227056869556283),(558,194620672491619),(559,121509928083591),(560,138555110105203),(561,14630740083),(563,4501528034771206815794),(567,277331515939561726010775109666),(571,73753072219680453824766066),(589,70126183868681498328629382),(590,8855491110951476633678),(593,111230030490280091386773534),(595,810742502202245148),(599,36876480731300742438445082),(601,16912613499),(602,76171514199739022441808041),(618,9150666051479267508390),(626,539769061058762446553242501160),(633,1135035763588415581),(639,995415928601813145),(654,309521584070553912365539541018),(667,131955220422686),(674,968388282986668167),(682,12765561280206010277919),(699,1139543212648317100),(701,138548935090204),(706,1278010),(712,7932928700348475007112),(721,15704752234),(724,103915124400275),(725,563013732679901244),(729,9334899245104772014128),(751,13577348635934797389872),(754,1139543212648005808),(756,4612231017211601191004),(757,15436406927),(759,6369221375360531353796518561153083),(764,8707921672962785812686),(765,14315123789751604543522),(767,15704481822),(768,15089887040847405711394),(771,3514655),(772,3547451),(773,8117414170877511278732),(774,1278096),(777,14020088512500852293692),(780,1080943078694838302),(782,30226244894692669781499910),(784,9664151583),(785,101166680875153),(791,3547439),(792,16912711804),(795,981864992377716859),(801,3547447),(803,1080943079298834479),(809,14630739998),(812,1135006073687965819),(814,80273610948709),(815,3514715),(821,563016481593212984),(822,1085497266461343889),(825,563012083009577008),(830,3514703),(832,954871982317756431),(833,8892253978219175354504),(835,3383643),(838,103915124400158),(839,119856968982552),(841,12617834630),(842,981883686357368922),(849,13651153631026661179442),(852,1278104),(854,1040455773166624902),(858,1139543212648358057),(865,3481963),(869,98967925956720),(872,1053922586415644778),(876,9335110967620082966728),(879,138553095594042),(889,11142315338119512449038),(894,98968060395688),(898,981888633891168346),(903,12323339332440845574158),(905,76472675504789025985822864),(927,103915124400267),(959,101716369547399),(975,121509995208846),(979,12416606354),(982,55616786497414924738887814),(984,927840490828922958),(987,9150553451042148909206),(993,70730683825120790760251596),(996,549505682576826424),(998,1135006073687965820),(1000,968387729405624455),(1002,1040449725651345550),(1010,1139543210634641553),(1011,1035926881885814886),(1025,549505682778234983),(1030,1062978718434410635),(1044,1135026966689980494),(1049,15704932475),(1050,4612231017211601059900),(1062,4612194984015730008106),(1064,128653330440220),(1069,12322785372643577421855),(1071,14430052505),(1075,103365435662481),(1076,1085495068377850032),(1078,101715027239046),(1082,9150666051479267647654),(1089,14228791500),(1090,968390482009923719),(1091,16108011631),(1095,94017909022854),(1097,3449209),(1099,14430077081),(1100,1693419988130340967),(1101,9187564045425672847533),(1104,118211661652110),(1105,131951059673118),(1106,3481959),(1113,116562259992721),(1116,1044962121573064870),(1118,8855473062466562695215),(1120,16980254908),(1124,14020088512500382261301),(1129,119857170497679),(1131,3121523),(1132,103914385932318),(1137,1245242),(1141,1040449725382910154),(1143,1139531116141191322),(1152,132503232192542),(1164,136355549880550),(1173,129206173802669),(1175,46),(1178,136351858401432),(1179,3449203),(1181,792727552393306248),(1182,3383667),(1197,1135043453391888414),(1201,1139539913106628796),(1211,129208119345182),(1215,113259361722383),(1221,7674768869354344947848),(1226,67077793349711),(1235,98967590600762),(1238,11585073225236054728730),(1244,98967590600734),(1254,3449191),(1256,114363102093451),(1257,138553096110173),(1259,1810641),(1263,136355080093864),(1277,53199082445646305766228104),(1302,6789090952341408063623),(1309,12685041810),(1315,968389382498762887),(1318,132506990280809),(1320,121510733349021),(1329,968360241816281229),(1340,136355549880488),(1355,9298240006267967209642),(1357,1116991675178483832),(1362,139103053611165),(1376,6936804533563976482933),(1381,9298240006267967250602),(1389,127001244287006),(1394,986399382491603098),(1397,8338838141910135947288),(1398,810742502202212376),(1402,14832722120),(1417,128656685785135),(1426,886401642303835232609103175727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xa1c33685f90a8d 0x843ad889b09f2 0x1d2c08d84af0eb2 0x7c0e28211125e) (w 0x4a43a987430eaa 0xa9c066403188c6 0x11617a8aed04e2 0x1fc010829f07a5)) (q (w 0xafa010c01f0a2a 0x82033c21704ea 0x1d6c497874b0236 0x118c018804500eb) (w 0x5843a987430eaa 0x1d62018c1290e82 0x1d6c25e80010066 0x44406683ef0ec2))) (q (q (w 0xa9c22880e70e96 0x1d5400f817f04e2 0x1aa401887410e86 0x64978011003a) (w 0x39c49785150601 0x11425a875a808b 0xabc3a58761016e 0x85c13a80670532)) (q (w 0x5843a9800115da 0x7435480310e82 0x21b405740018022 0xfac02188b3110a) (w 0xaac03682110c46 0x7401880010302 0x600886a902c2 0x1d5a018c9350c45)))) (q (q (q (w 0xcec28f8759034a 0x10e014874f125e 0xabc3b080b70602 0xafc3a5868f0532) (w 0xd92022c753042e 0x18740a58899079a 0x11541c18389002a 0xa2c23f828d01fe)) (q (w 0xb94378818d0926 0x5628a82fd139a 0xd0c3b081eb0f85 0x1d6c0d2875900fa) (w 0x1384167875880cf 0x25411780e30626 0x19c3a780890706 0x1b4c33e80150eae))) (q (q (w 0x1d4c3aa82e5062e 0xafc49785150406 0x2bb415380cd0eb6 0x1d0400f875f008a) (w 0x5840008031003a 0x7434780110d52 0x7434740458022 0x78457540678022)) (q (w 0x1edc09281bf0672 0x374270806f00ca 0xb342ec85d701b2 0x1d4c3a780190176) (w 0xabc49780870062 0x3743db407b8e96 0x5e403c822b025e 0x22cc0d68133015a))))) (q (q (q (q (w 0x6241d48364810b 0x924166823f0842 0x1ec442808504f2 0xc5c18c86070d86) (w 0x1d2c08d82bb0086 0x743a982af010e 0x43a086a902c2 0x1ee03380450022)) (q (w 0x21e124823f0311 0x1d5c044c4591649 0x7bc45c835f0eb6 0x21c57681af010a) (w 0xc4c1d48a470d26 0x46c22985550576 0x1aa401887410e96 0x1d84213804502c2))) (q (q (w 0x24bc00e875300f6 0xbf44e683170cbe 0x44000875f0086 0x1d3a018c067003e) (w 0x1ec00080310046 0x11415b8011003a 0x8a4213851c8047 0xabc3a587610236)) (q (w 0x39402e40318532 0x1d0c3aa802904f6 0x24ba021c11b0ebe 0x33403a40458042) (w 0xc409487430eaa 0x17600f86a90e82 0x4a43a187550089 0x46c01184630d52)))) (q (q (q (w 0x443a0801d0ea6 0xfec1cc874e808b 0x1d8421385690086 0x24bc25787590bca) (w 0x46c022875b043a 0x1aa43a0803102c2 0x118c02e8263003e 0x1d4c000875f0046)) (q (w 0x64718011003a 0x12c0db81b902d1 0x4617b86090526 0x763c182350ef9) (w 0x8e075805b02f1 0x19f4123885b0939 0xc5c2b482ff0e02 0xa3c095883505ca))) (q (q (w 0xb6449d892f101a 0xeec20783e902f2 0xe4c1a98349072e 0x294057807906fa) (w 0xfc444b806f0d06 0x76c1e54031806e 0xc61f9802b0062 0x204c12e80b70d31)) (q (w 0x1e840ed887710a6 0x1160a2812e8087 0x4bc0728011125d 0x1392008c0790236) (w 0x21340e388c905f6 0xb3c279867309c6 0x213c216844f1096 0x1c04369801110aa)))))) (q (q (q (q (q (w 0x1b7c17286f106c6 0x97417f882906d6 0xb9418b86970cfa 0x55422c820f0086) (w 0x1e401883a1066a 0xd2405c8397067e 0x2941be839306a6 0x4d41f983f1112e)) (q (w 0x4c406a80db026e 0x164411680230212 0xdc1398299055e 0x5fc0ca821710ce) (w 0x220a008c01f0002 0x40405280ad00de 0x8e15f812301aa 0xb6068802d0019))) (q (q (w 0x9bc01681050245 0x1f32016c2af057e 0xafc0a1826f00da 0xa9c15587cc8063) (w 0x154074801a8087 0x2f4011404b91a6 0x9bc3e6804b00da 0xb402182bf0062)) (q (w 0x8a016c0010022 0x50c09380bd00aa 0xafc137869500da 0x401684270e0a) (w 0x182a011c4210022 0x21d41fe402d80da 0x35408080af0172 0xac5318263028e)))) (q (q (q (w 0x5cc3bf816d018a 0xafc1378277005a 0x10840088121023e 0x502018c0010046) (w 0x415f8031020a 0x72c23740318842 0x99413384c50a4a 0xa440fb8215048e)) (q (w 0x24f430486f10e02 0xec435184670dd2 0xea41f982291536 0x11d424487e68097) (w 0xec410a85530922 0x224c49b83f31536 0x42c1e989ad0c9e 0x8a40b1804b0832))) (q (q (w 0x1c0b68431018a 0x10c32c8173134e 0xa9c155873f0b52 0x8c0188299055e) (w 0x44000801f0842 0x182400782608047 0x147438481490c86 0x8a4007c8350c26)) (q (w 0x3c54d4031803e 0x269c062822907e6 0x1a34021865902e6 0xa6415782a70556) (w 0x8c008801f0002 0x1ec429082ee801f 0x15a40f486d100ee 0x19744d3822902e6))))) (q (q (q (q (w 0x12e497800702c6 0x1f3421f82950bad 0x2a6c062802b0096 0x7c4dc809902e6) (w 0x9bc13b82630022 0x12e000800f057e 0x12c42f8a510059 0xb600782bf0002)) (q (w 0xb406883f101f5 0x49a007c001001e 0x24006806d01ea 0x41c4eb898a805b) (w 0xb40828123112e 0x4400082bf04de 0x159c0aa402d801e 0x182438089ad03f6))) (q (q (w 0x5cc2aa86910d0e 0x65a025c9a70236 0xfcc1d08a9b0062 0x5cc4d3804b0752) (w 0x1c1451d8043066a 0xa9c155868d0b52 0x3c0168299055e 0x44000801f0046)) (q (w 0x8e0758a2c801f 0x944230879f0031 0x2f409e84430192 0x28c1f9889701f6) (w 0x164401c809b013e 0x274400c402d81a6 0x1184128403193ae 0x48455280310462)))) (q (q (q (w 0x4f40a383f307e2 0x8c016817b00ca 0x1b42016c26f01a6 0x1fc01985bd1596) (w 0x4a400f80c50056 0x19740b981d5134e 0x1c006800b02c6 0x5cc1f9838c8057)) (q (w 0x16cc3d840318dfa 0x2a6c00a87e70d5a 0x46c0108031088a 0x58c01586950c6e) (w 0x2c003800d0cba 0x269c36589b902e6 0x7c0008129005a 0x84410e82030022))) (q (q (w 0x2ca00ac00f125e 0x109c010804b0752 0x19740b186950236 0x1b2c0b980070056) (w 0x28ec0218659134e 0xa9c346873f0b52 0x24bc00a8299055e 0x44007821d0422)) (q (w 0x26e2007c129003e 0x1c2008c4a702ae 0x5644b81071182 0x98c0c4856705dd) (w 0x39401240218f4e 0x9c0b782570ae6 0x16540c4822105de 0x19ac01080b107da))))))) (q (q (q (q (q (q (w 0x9dc13181c5003e 0x16f40008211057e 0x962d782f70c86 0x9e0cc822908cd) (w 0xae054816b0181 0x197c01283a9004e 0x7c2de85af062e 0x9dc3c087770eca)) (q (w 0x1db44978211057e 0x3c00088670022 0x543c1402582ae 0x4410882bf004a) (w 0x55c007800110ce 0x9e27c866c804b 0x14843be85a30ee2 0x24bc01285150a36))) (q (q (w 0x219c008821102ae 0x1e42012c00f0002 0x14843cd879d004e 0x844497833b0a2a) (w 0x1e642d787c8804f 0xa842d7811d15b6 0x18c2016c4330cd6 0x1d8c131802d002a)) (q (w 0x9c15f82770f42 0x219c00885850422 0x56012800f0002 0x18401084770a85) (w 0x31405484e10ace 0x1c043ca840b04fe 0xa841c082e50856 0x16431881bd0866)))) (q (q (q (w 0x9c2c280150f3a 0x9dc01287630f42 0x219c0088211057e 0xadc00ac00f0002) (w 0x184c46b85528043 0x11641f987a112b6 0x1e24174879b09b2 0x3a41e040258452)) (q (w 0x159c0c48a3b0192 0x1c043ca827f0152 0x9e14c82e50856 0x1614219802501da) (w 0x75c0f28631037a 0xa64000801f055a 0x960078763002a 0x23ac018c9190935))) (q (q (w 0x14dc0578545069e 0xe601b821706fa 0x2a420a832b0f35 0x10a40968795009a) (w 0xb9434b825d0842 0x17fc05486d88087 0x1f9401c80430ca6 0x3b41f983f1112e)) (q (w 0x1e242c287630532 0x3c4dc8217056a 0x40108025002a 0x1a5c096825c8087) (w 0xe428a845b07a6 0x16143b182990f3a 0x5400789b90f12 0x10c0008021004a))))) (q (q (q (q (w 0x1ad41434021803e 0xfcc01040398aee 0x8a4174879b0072 0xad42c287890086) (w 0x400f80251372 0x8600a8299001e 0x5401081170569 0x1f9444b4025801e)) (q (w 0x85c0128039856a 0x5400780010022 0x8a40f4892e804b 0x55c2c287650eee) (w 0x24aa021c5a3003e 0xc5c0a5867d0e1e 0x16143b8802907a6 0x10c2a3837d02ae))) (q (q (w 0x7c01082990cda 0x3c31881e50422 0x5401282ad0802 0x55c1f9801c8053) (w 0xab4010800f0002 0x960148015004a 0x17ac0c9800313f5 0x142014c4bb0366)) (q (w 0xfcc3c0404b89f6 0x31422c847d0926 0x63445280b70182 0x1de449783e10602) (w 0x400f8115110e 0x274a028c1570efa 0x16ac30484210bde 0x168c28782f7023a)))) (q (q (q (w 0x794318857b00a2 0x161414c82ad03ae 0x542028c1570efa 0x42c08783a511de) (w 0x12c42885a3009a 0xfc444b85150052 0xdc13983f3125e 0x14400882b5042e)) (q (w 0x40ab85850efa 0x8400a8299001e 0xfb405c4011804a 0x87400a81e50a8e) (w 0x87401c80010022 0x3c00080150022 0x1c0458982e48023 0x277c12180f70342))) (q (q (w 0x2e42a3854909c2 0x2a411189d3066a 0x561f981550312 0x1d8c3d084330bd1) (w 0x3dc18280431626 0x151c2a484e113be 0x18c41f980150172 0xa641268241125e)) (q (w 0xafc154800f02fe 0x44000826f043a 0x30200ac00107da 0x62418080a9016e) (w 0x18c40ab8585003a 0x10cc1c080268043 0x843b1878d0f42 0x8631882990002)))))) (q (q (q (q (q (w 0x24bc0108515017d 0xaa4126824107e6 0x44137800f057e 0x82012c0150002) (w 0xaa4126824107e6 0x2fc28a80010022 0x86007892f002a 0x1de2013c3a90055)) (q (w 0x11c0af80298112 0x197c4e685a3004e 0x1e0418b82fd0066 0x145400f83f3003a) (w 0x16144978015017e 0x440ab87770eca 0xae00786310002 0x9c02380290165))) (q (q (w 0xcc32f89cd0b46 0x743c0831705fa 0x161405f8515003e 0x18c40ab87770eca) (w 0x54015824507e6 0x4008800f125e 0x2041ab8896803b 0x74013c11705b6)) (q (w 0x5400080110042 0xe2c08c401d801e 0x15c4016828b04ce 0x2b6c121827f0f32) (w 0xb9408e83810e02 0xa843c285150f42 0x8cc00f83f30866 0x13543cc40218002)))) (q (q (q (w 0x13842a985df08b2 0xec2eb85d90ace 0xa63d0801f0452 0x13844bb85df0f31) (w 0xae154808100fa 0x175c0c8824f0045 0x24dc015803b0052 0x1e8417282fd0da6)) (q (w 0x8431882a907e6 0x145400e87630f1a 0x5fc0128203125e 0x2fc000801104de) (w 0x15ea00ec00f002a 0x54013402184fa 0x8400080110552 0xb6a00ac00f003a))) (q (q (w 0x542088653085e 0x44007801d0042 0x66c022400f8002 0x6dc0c3818b0bf6) (w 0x18bc0fe81ff0372 0x1c7c393801185ee 0x2b0200ac15b0e62 0x117405885530462)) (q (w 0x18042fd86a701fa 0x2b6c0c3818b039e 0x1bcc0ff81b9036e 0xbf4317893703fa) (w 0x1e143c6879905ee 0x7c14680150f2e 0x1f443d640158466 0x34c03c897f03ce))))) (q (q (q (q (w 0x76137817f125e 0x5425980490e25 0x24bc10f8005003a 0x80c069818102fe) (w 0x3c30682a7057e 0x1a00ac00104de 0x76075877f006a 0x4074805b02c9)) (q (w 0xafa010c00f0c1a 0x8e13981090352 0x34012c073112d 0xf0c01081650046) (w 0x40a08147009e 0x3600a800f0c1a 0x2c4c17286d303f1 0x152c26d8377039a))) (q (q (w 0x8e029835506b6 0x20d41e9862105fd 0x3240c48005004f 0x8c09f810b0196) (w 0xfcc44b83a1034e 0x6c0df80910352 0x24bc00f80090b52 0x8415783350532)) (q (w 0x34155801d0472 0x400a800f0c1a 0xbfc01383bc8013 0xabc14c88d90f2a) (w 0x2da011c01f0c1a 0x1c9c39e872f07a6 0x14180802302b6 0x69c035813f0216)))) (q (q (q (w 0x59451d83f3112e 0xcd414c801f0012 0x34155801d055e 0x400a800f0c1a) (w 0x2415b81088013 0x34155801d0042 0x54007860d0002 0x48408f81648013)) (q (w 0x14c572400d8c1a 0x42401e800d027e 0x7401082b70f5a 0x3c30680010556) (w 0x72011c009002a 0x5040a3800d004a 0x183400080090046 0x2004c015001e))) (q (q (w 0x24007860d09fe 0x1084129825c801b 0x136c04684228047 0x3bc03c888f0122) (w 0x1a5c3178023074e 0x21a400282e505ee 0x2bd4497833506ae 0x2a9413981a9061e)) (q (w 0x411c83f1007e 0x34004800f0c1a 0x274404840238042 0xfc457a89d7074e) (w 0x2444b8359027a 0x8c08482b70c1a 0x96000800f0042 0xbbc1ec89950879)))))))) (q (q (q (q (q (q (w 0x9400c8463000a 0x98c00684210a96 0xd5c1f88aa513ae 0x2444b8277034e) (w 0x8401181090c1a 0x29e2012c001001e 0x9dc13980250a8e 0x225c1ab89d70212)) (q (w 0x2400080210046 0x8401181090576 0xf0c09e40238002 0x74155800d03be) (w 0x8c007860d002a 0x117c44b40258002 0x64231813a804f 0x8c004800d004e))) (q (q (w 0xfea014c00f0002 0x118c2b480290562 0x9dc0d380270032 0x6c01282bf04c6) (w 0x741f882ab154a 0x34011800301d6 0x183400080090842 0xafa001c015001e)) (q (w 0x56c1d74009820a 0x3610c82131202 0x1e003800b02c9 0x2e007800505dd) (w 0x624054829d05fd 0x400180d1045a 0x16f400a800f0c1a 0x151c1be825c8033)))) (q (q (q (w 0x90c14c80088037 0x1a5c380801b09c2 0xc006800505ca 0x6400a800f0002) (w 0x165400580098ad2 0x400180d50b7a 0x542cb800f0c1a 0x3542ca80088017)) (q (w 0x12cc2cb80010006 0x3c30680150b7a 0x138452682148013 0x1bc43808009048e) (w 0xafc14c800505ca 0x16f4259800b04c6 0x260078015001a 0x18c15f8273000d))) (q (q (w 0x2e006860d055e 0x3639e815b0f45 0x3400483f3034d 0xc06880150016) (w 0x26007860d0002 0x82005c3f30001 0x8f200cc00101d6 0x22a00dc5730536)) (q (w 0x12340498423064e 0x18bc0ff8185005e 0x80c340800505ee 0x762de84b3125e) (w 0x221c129897f01f1 0x7416c82f105da 0x16f400c80d50966 0xfc42608103112e))))) (q (q (q (q (w 0x24bc101800b0012 0x34400382ab057e 0x3c30680150006 0xcbc045401d8002) (w 0x12cc17286d30412 0x1449785bd003e 0xaac15f801d02ca 0xc0688015000e)) (q (w 0x444b80090c1a 0x15c3934007801e 0x56c0a6814b0312 0x25fc45c81f51142) (w 0x99400d401d80f2 0x1c743938011039e 0x7f40b381ff05fa 0x1222008c2f70c5e))) (q (q (w 0x25dc2df855308b2 0x1e64251825d039e 0x440ad838f0f1a 0x7414681fd03fe) (w 0x24dc1b180690412 0x1a5c36986f10c5e 0x1417282f705fa 0x69c10181ab033e)) (q (w 0x6ca00dc5bd0966 0x440c2838f0082 0x1bc4317836303fe 0x1403482e505ee) (w 0x462de84b3003e 0x246410a85690381 0x22f200ec5bd0922 0x85423e856900be)))) (q (q (q (w 0x90c0a981768043 0x8424f852f1192 0x8040da8a9708b2 0x273400e81b3030a) (w 0x73437887010c5e 0xbf410387310e3e 0x1a40ad82e505ee 0x6540be8019000a)) (q (w 0x186415f82990966 0x8b400d80110c8e 0x16f406a859501a2 0x69c081801f002a) (w 0x183400180cf0016 0x4003892f001e 0x1f5401840118012 0x4403c897f0fa2))) (q (q (w 0x7c116892f0036 0x6400480d1019e 0x183406a800b0b2a 0x40c00780150b7a) (w 0x41400380030002 0x225a003c0010006 0xb94008c83312c6 0x1764270822f0da6)) (q (w 0x8b400988a30c32 0x1400a800301a2 0xabc497800900d2 0x3c003800d0c1a) (w 0x94c11740138002 0xafc399820311d6 0x4144608803069a 0xb9436984e1112e)))))) (q (w 0x17642eb85670022 0x344116800b034e 0x1a400a8003000a 0xabc009815b0012) (w 0x3c003800d0c1a 0x1c00680830002 0x5c000800f0c1a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h16 h43 h48 h59 h95 h96 h97 h108 h112 h114
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4051 u93 93),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1155 u31 31),Z2281,Z3328⟩,⟨Z314,Z1455,(R Z2620 u59 59),Z3697⟩,⟨Z605,(R u98 Z1826 98),Z2793,Z3873⟩,⟨(R u82 Z910 82),(R u48 Z2016 48),Z2998,Z3959⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4095,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1235,Z2329,Z3496⟩,⟨Z395,Z1510,Z2665,Z3763⟩,⟨Z653,Z1875,(R u63 Z2826 63),Z3899⟩,⟨(R u82 Z998 82),(R Z2059 u112 112),(R u108 Z3111 108),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4120 u43 43),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1319 82),Z2374,Z3578⟩,⟨(R u65 Z441 65),(R u34 (R u1 Z1663 1) 34),(R Z2699 u114 114),Z3805⟩,⟨(R Z720 u80 80),(R u34 Z1906 34),(R (R Z2906 u119 119) u128 128),(R Z3919 u79 79)⟩,⟨(R (R Z1071 u87 87) u93 93),Z2106,Z3195,Z4009⟩⟩,⟨⟨⟨Z244,Z4156,Z244,Z244⟩,(R (R Z1367 u31 31) u59 59),Z2513,Z3632⟩,⟨Z518,Z1777,Z2753,Z3835⟩,⟨(R u48 (R u16 Z795 16) 48),Z1959,(R (R Z2961 u123 123) u125 125),Z3939⟩,⟨(R u82 Z1115 82),(R u98 Z2163 98),(R u63 Z3238 63),(R Z4030 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4057 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1189,Z2299,Z3339⟩,⟨Z320,Z1465,(R (R Z2642 u119 119) u123 123),Z3735⟩,⟨(R Z612 u80 80),(R u108 (R u98 Z1836 98) 108),(R Z2802 u114 114),Z3879⟩,⟨Z926,(R u48 Z2025 48),Z3007,(R (R Z3963 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4104,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1248,(R u48 Z2333 48),Z3539⟩,⟨Z402,(R u96 Z1539 96),Z2678,Z3784⟩,⟨Z671,Z1882,Z2865,Z3904⟩,⟨(R u82 Z1008 82),Z2064,(R u63 Z3125 63),(R Z3983 u91 91)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4125,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1329 82),(R Z2381 u112 112),Z3586⟩,⟨(R u65 Z449 65),(R u34 Z1719 34),Z2710,Z3810⟩,⟨(R u16 Z725 16),(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128),(R Z3923 u91 91)⟩,⟨(R u18 Z1081 18),(R Z2115 u97 97),Z3201,Z4014⟩⟩,⟨⟨⟨Z281,Z4160,Z281,Z281⟩,Z1404,(R (R Z2539 u97 97) u114 114),Z3639⟩,⟨Z542,Z1782,Z2762,Z3841⟩,⟨(R u18 (R u1 Z838 1) 18),Z1982,Z2966,(R Z3943 u87 87)⟩,⟨Z1130,(R (R Z2222 u111 111) u123 123),(R u63 Z3265 63),(R (R Z4034 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4062 u93 93),Z88,Z88⟩,(R u96 Z1222 96),Z2311,Z3462⟩,⟨(R (R Z347 u79 79) u87 87),(R Z1469 u31 31),Z2647,Z3741⟩,⟨Z624,(R u98 Z1841 98),(R u63 Z2811 63),Z3883⟩,⟨(R (R Z964 u87 87) u91 91),Z2040,(R Z3015 u114 114),(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z172,Z4110,Z172,Z172⟩,(R (R Z1287 u91 91) u93 93),(R u48 Z2343 48),Z3546⟩,⟨Z406,Z1545,Z2682,Z3791⟩,⟨Z703,Z1892,Z2880,Z3910⟩,⟨(R u82 Z1012 82),(R Z2088 u43 43),(R u63 Z3135 63),Z3994⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4130,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1337,(R u63 Z2396 63),Z3594⟩,⟨Z486,(R u98 Z1735 98),Z2726,Z3823⟩,⟨(R Z750 u31 31),(R u98 Z1942 98),(R Z2933 u59 59),(R Z3929 u43 43)⟩,⟨(R u18 Z1094 18),(R u98 Z2148 98),Z3223,(R (R Z4018 u87 87) u93 93)⟩⟩,⟨⟨⟨Z289,Z4164,Z289,Z289⟩,(R u96 Z1433 96),(R u34 (R u18 Z2561 18) 34),Z3661⟩,⟨Z565,Z1792,Z2778,Z3858⟩,⟨(R u82 (R u65 Z864 65) 82),Z1997,Z2977,Z3949⟩,⟨Z1141,(R u108 Z2258 108),(R u63 (R u48 Z3270 48) 63),(R Z4040 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4081 u43 43),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1226 96),(R (R Z2325 u111 111) u125 125),Z3489⟩,⟨Z382,Z1500,Z2655,Z3759⟩,⟨Z632,Z1866,(R u63 Z2820 63),Z3895⟩,⟨(R u18 Z981 18),Z2047,(R (R Z3092 u44 44) u59 59),(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z185,(R Z4114 u43 43),Z185,Z185⟩,(R u18 Z1303 18),Z2362,Z3572⟩,⟨(R u1 Z426 1),(R u96 (R u95 Z1634 95) 96),Z2693,Z3799⟩,⟨Z716,(R Z1900 u97 97),Z2897,Z3915⟩,⟨Z1037,Z2097,(R u63 Z3139 63),Z3998⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4151,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1355,Z2488,Z3602⟩,⟨(R Z509 u66 66),Z1746,(R (R Z2748 u119 119) u125 125),Z3830⟩,⟨(R u48 (R u16 Z784 16) 48),(R u98 Z1949 98),Z2946,Z3935⟩,⟨(R u82 Z1108 82),(R u108 (R u98 Z2157 98) 108),(R (R Z3227 u125 125) u128 128),(R Z4024 u87 87)⟩⟩,⟨⟨Z300,(R Z1444 u91 91),Z2598,Z3683⟩,⟨(R u108 Z595 108),Z1799,Z2783,Z3863⟩,⟨(R u82 Z901 82),(R (R Z2009 u111 111) u119 119),Z2992,Z3955⟩,⟨(R Z1150 u31 31),(R (R u108 Z2270 108) u112 112),Z3319,(R Z4046 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4053 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1182,Z2283,Z3333⟩,⟨Z316,Z1456,Z2623,Z3703⟩,⟨(R u108 Z606 108),(R u108 (R u98 Z1827 98) 108),Z2794,Z3874⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u48 Z2019 48),Z3001,Z3960⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4097,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1236,(R u48 Z2330 48),Z3527⟩,⟨Z398,(R Z1521 u32 32),Z2670,Z3765⟩,⟨(R (R Z667 u79 79) u93 93),Z1877,Z2859,(R Z3900 u87 87)⟩,⟨(R u82 Z999 82),(R Z2061 u112 112),Z3112,(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z194,(R Z4121 u43 43),Z194,Z194⟩,(R u82 Z1322 82),Z2375,Z3579⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1666 1) 34),Z2700,Z3806⟩,⟨(R Z721 u80 80),(R u34 Z1911 34),(R (R Z2907 u119 119) u128 128),Z3920⟩,⟨(R Z1074 u93 93),Z2109,Z3198,Z4010⟩⟩,⟨⟨⟨Z247,Z4157,Z247,Z247⟩,Z1394,Z2525,Z3633⟩,⟨Z524,Z1778,Z2755,Z3837⟩,⟨Z830,Z1961,(R Z2962 u123 123),(R Z3940 u79 79)⟩,⟨(R u82 Z1119 82),(R u108 Z2198 108),(R u63 Z3239 63),(R Z4031 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4059 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1192,Z2300,Z3341⟩,⟨Z322,Z1466,(R Z2643 u119 119),Z3737⟩,⟨Z618,(R u98 Z1837 98),(R Z2804 u114 114),Z3880⟩,⟨Z934,(R u48 Z2028 48),Z3010,(R (R Z3964 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4106,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1271,Z2339,Z3540⟩,⟨(R Z403 u80 80),(R u96 Z1540 96),Z2679,Z3786⟩,⟨(R u16 Z674 16),Z1886,Z2870,Z3906⟩,⟨(R u82 Z1009 82),Z2070,(R u63 Z3126 63),(R Z3984 u91 91)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4127,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1331 82),(R u63 (R u48 Z2385 48) 63),Z3589⟩,⟨(R u65 Z450 65),(R u34 Z1720 34),Z2721,Z3813⟩,⟨(R u16 Z726 16),(R u98 Z1936 98),(R Z2911 u128 128),(R Z3924 u93 93)⟩,⟨(R u18 Z1083 18),Z2117,Z3220,Z4015⟩⟩,⟨⟨⟨Z282,Z4161,Z282,Z282⟩,(R Z1415 u32 32),(R u34 (R u18 Z2551 18) 34),Z3641⟩,⟨Z547,Z1789,Z2767,Z3848⟩,⟨(R u18 (R u1 Z840 1) 18),Z1983,Z2968,(R Z3944 u91 91)⟩,⟨Z1132,(R u108 Z2252 108),(R u63 Z3266 63),(R Z4036 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4063 u93 93),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u96 Z1223 96),Z2320,Z3465⟩,⟨(R (R Z350 u79 79) u87 87),(R Z1470 u31 31),Z2652,Z3745⟩,⟨Z626,Z1852,(R u63 Z2814 63),Z3884⟩,⟨(R (R Z969 u87 87) u91 91),Z2041,(R Z3016 u114 114),(R (R Z3970 u43 43) u79 79)⟩⟩,⟨⟨⟨Z174,Z4111,Z174,Z174⟩,Z1288,(R u48 Z2345 48),Z3547⟩,⟨(R u1 Z417 1),Z1546,Z2690,Z3792⟩,⟨Z705,Z1893,Z2881,Z3912⟩,⟨Z1021,Z2091,(R u63 Z3136 63),(R Z3995 u43 43)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4131,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1343,(R u63 Z2398 63),Z3595⟩,⟨Z497,(R u98 Z1736 98),Z2732,Z3826⟩,⟨(R u16 Z778 16),(R u98 Z1943 98),(R Z2934 u59 59),Z3930⟩,⟨Z1100,(R u98 Z2151 98),(R (R Z3224 u125 125) u128 128),(R Z4020 u87 87)⟩⟩,⟨⟨⟨Z293,Z4165,Z293,Z293⟩,(R u96 Z1437 96),Z2594,Z3665⟩,⟨(R u16 Z571 16),(R Z1794 u97 97),Z2779,Z3859⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2005 u111 111) u119 119),Z2978,(R Z3950 u43 43)⟩,⟨Z1142,(R u108 Z2259 108),(R u63 (R u48 Z3272 48) 63),(R Z4042 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4083,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1227,(R (R Z2326 u111 111) u125 125),Z3491⟩,⟨Z385,Z1507,Z2656,Z3760⟩,⟨Z634,Z1867,(R u63 Z2821 63),Z3896⟩,⟨(R u18 Z983 18),Z2053,(R Z3093 u59 59),(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z186,(R Z4116 u43 43),Z186,Z186⟩,(R u18 Z1306 18),Z2363,Z3574⟩,⟨(R u65 Z434 65),(R u96 (R u95 Z1637 95) 96),(R Z2694 u114 114),Z3800⟩,⟨Z717,(R Z1901 u97 97),Z2898,Z3916⟩,⟨Z1038,Z2100,(R u63 Z3140 63),Z4003⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4153,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1363 u31 31) u59 59),Z2499,Z3603⟩,⟨(R Z510 u66 66),Z1752,(R (R Z2750 u119 119) u125 125),Z3831⟩,⟨(R u48 (R u16 Z786 16) 48),(R u98 Z1950 98),Z2947,Z3936⟩,⟨(R u82 Z1109 82),(R u108 (R u98 Z2158 98) 108),(R u63 Z3232 63),(R Z4026 u87 87)⟩⟩,⟨⟨Z303,Z1452,(R Z2615 u59 59),Z3684⟩,⟨Z599,(R u34 Z1800 34),Z2787,Z3864⟩,⟨(R u82 Z903 82),(R (R Z2010 u111 111) u119 119),Z2994,Z3956⟩,⟨(R Z1151 u31 31),(R (R u108 Z2271 108) u112 112),Z3323,(R Z4047 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4054 u43 43) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1185,Z2285,Z3335⟩,⟨Z317,Z1457,Z2630,Z3704⟩,⟨(R u108 Z607 108),(R u98 Z1828 98),Z2795,Z3875⟩,⟨Z917,(R u48 Z2020 48),Z3003,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4101,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1242,(R u48 Z2331 48),Z3536⟩,⟨(R Z400 u80 80),(R Z1526 u32 32),Z2671,Z3773⟩,⟨(R (R Z668 u79 79) u93 93),Z1880,Z2860,(R Z3901 u91 91)⟩,⟨(R u82 Z1000 82),(R Z2062 u112 112),(R u108 Z3117 108),(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4122 u43 43),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1323 82),(R Z2376 u112 112),Z3582⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1668 1) 34),Z2704,Z3808⟩,⟨Z722,(R u34 Z1917 34),(R Z2908 u119 119),Z3921⟩,⟨Z1076,(R Z2112 u97 97),Z3199,Z4011⟩⟩,⟨⟨⟨Z275,Z4158,Z275,Z275⟩,Z1398,(R (R Z2537 u97 97) u114 114),Z3635⟩,⟨Z529,Z1779,Z2757,Z3839⟩,⟨(R u18 (R u1 Z833 1) 18),Z1962,(R (R Z2964 u123 123) u125 125),Z3941⟩,⟨(R u82 Z1120 82),(R u108 Z2200 108),(R u63 Z3244 63),(R Z4032 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4060 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1203 u32 32),Z2302,Z3390⟩,⟨Z330,Z1467,(R (R Z2645 u119 119) u123 123),Z3738⟩,⟨Z621,(R u108 (R u98 Z1839 98) 108),(R Z2805 u114 114),Z3881⟩,⟨Z935,(R u48 Z2029 48),(R Z3012 u114 114),(R (R Z3965 u79 79) u93 93)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4108,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1282 u91 91) u93 93),(R u48 Z2341 48),Z3542⟩,⟨(R Z404 u80 80),(R u96 Z1541 96),Z2680,Z3787⟩,⟨(R u16 Z675 16),Z1887,Z2871,(R Z3907 u43 43)⟩,⟨(R u82 Z1010 82),Z2083,(R u63 Z3127 63),(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4128,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1332 82),(R u63 (R u48 Z2390 48) 63),Z3591⟩,⟨(R u65 Z452 65),(R u34 Z1723 34),Z2722,Z3816⟩,⟨(R u16 Z729 16),(R u98 Z1937 98),Z2912,Z3926⟩,⟨(R u18 Z1087 18),(R u34 Z2125 34),Z3221,Z4016⟩⟩,⟨⟨⟨Z287,Z4162,Z287,Z287⟩,(R Z1420 u32 32),(R u34 (R u18 Z2557 18) 34),Z3642⟩,⟨(R (R Z559 u79 79) u91 91),Z1790,Z2768,Z3849⟩,⟨(R u82 (R u65 Z859 65) 82),Z1984,Z2969,(R Z3945 u93 93)⟩,⟨Z1133,(R u108 Z2253 108),(R u63 (R u48 Z3267 48) 63),(R Z4038 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4064 u93 93),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1224,(R (R Z2323 u111 111) u125 125),Z3467⟩,⟨(R (R Z351 u79 79) u87 87),(R Z1471 u31 31),Z2653,Z3756⟩,⟨Z628,Z1854,(R u63 Z2815 63),Z3885⟩,⟨Z970,Z2043,(R Z3017 u114 114),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z175,Z4112,Z175,Z175⟩,(R u18 Z1290 18),Z2354,Z3551⟩,⟨(R u1 Z421 1),(R Z1551 u93 93),Z2691,Z3793⟩,⟨Z706,Z1894,Z2883,Z3913⟩,⟨Z1023,Z2093,(R u63 Z3137 63),(R Z3996 u43 43)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4132,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1344,(R u48 (R u16 Z2450 16) 48),Z3596⟩,⟨Z498,(R u98 Z1739 98),Z2736,Z3828⟩,⟨(R u16 Z779 16),(R u98 Z1944 98),(R Z2935 u59 59),Z3932⟩,⟨(R u82 Z1103 82),(R u98 Z2152 98),(R (R Z3225 u125 125) u128 128),(R Z4022 u87 87)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4166,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u96 Z1438 96),Z2595,Z3670⟩,⟨Z593,(R Z1795 u97 97),Z2781,Z3860⟩,⟨(R u18 Z890 18),(R Z2006 u111 111),Z2990,Z3951⟩,⟨Z1145,(R u108 Z2265 108),Z3317,(R Z4044 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4091,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1228 96),(R Z2327 u125 125),Z3493⟩,⟨Z389,Z1508,Z2657,Z3761⟩,⟨Z638,Z1872,(R u63 Z2823 63),(R Z3897 u79 79)⟩,⟨(R u18 Z985 18),Z2056,(R (R Z3094 u44 44) u59 59),(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z187,(R Z4118 u43 43),Z187,Z187⟩,Z1311,Z2364,Z3575⟩,⟨(R u65 Z437 65),(R u96 Z1643 96),(R Z2696 u114 114),Z3801⟩,⟨(R Z718 u80 80),(R Z1903 u97 97),Z2901,Z3917⟩,⟨Z1059,Z2102,Z3177,Z4006⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4154,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1364 u31 31) u59 59),Z2511,Z3613⟩,⟨Z512,(R Z1768 u43 43),(R Z2751 u125 125),Z3832⟩,⟨(R u48 (R u16 Z790 16) 48),Z1955,(R (R Z2959 u123 123) u125 125),Z3937⟩,⟨(R u82 Z1113 82),(R u98 Z2160 98),(R u63 Z3234 63),(R Z4028 u87 87)⟩⟩,⟨⟨Z308,Z1453,(R Z2616 u59 59),Z3686⟩,⟨(R u108 Z600 108),(R u34 Z1802 34),Z2788,Z3866⟩,⟨(R u82 Z906 82),Z2011,Z2995,Z3957⟩,⟨(R Z1153 u31 31),(R (R u108 Z2275 108) u112 112),Z3325,(R Z4048 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4055 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1186,Z2297,Z3337⟩,⟨Z319,Z1464,(R (R Z2641 u119 119) u123 123),Z3733⟩,⟨(R u108 Z611 108),(R u98 Z1829 98),(R Z2801 u114 114),Z3876⟩,⟨Z922,Z2021,Z3004,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4103 u43 43),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1247,(R u48 Z2332 48),Z3538⟩,⟨(R Z401 u80 80),(R u96 Z1538 96),Z2673,Z3774⟩,⟨(R (R Z670 u79 79) u93 93),Z1881,Z2862,(R Z3902 u93 93)⟩,⟨(R u82 Z1007 82),(R Z2063 u112 112),(R (R Z3119 u123 123) u128 128),(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4123 u43 43),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1325 82),(R Z2377 u112 112),Z3585⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1669 1) 34),Z2706,Z3809⟩,⟨(R Z723 u80 80),(R u34 Z1922 34),(R (R Z2909 u119 119) u128 128),(R Z3922 u87 87)⟩,⟨(R u18 Z1077 18),(R Z2114 u97 97),Z3200,Z4012⟩⟩,⟨⟨⟨Z277,Z4159,Z277,Z277⟩,Z1403,(R (R Z2538 u97 97) u114 114),Z3637⟩,⟨(R Z534 u43 43),Z1780,Z2761,Z3840⟩,⟨(R u18 (R u1 Z836 1) 18),Z1979,Z2965,Z3942⟩,⟨(R u82 Z1121 82),(R u108 Z2205 108),(R u63 (R (R Z3247 u31 31) u59 59) 63),(R Z4033 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4061 u93 93),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1208 u32 32),Z2309,Z3428⟩,⟨Z333,(R Z1468 u31 31),(R (R Z2646 u119 119) u123 123),Z3739⟩,⟨Z622,(R u108 (R u98 Z1840 98) 108),(R u63 Z2808 63),Z3882⟩,⟨Z953,(R u48 Z2031 48),(R Z3013 u114 114),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z139,Z4109,Z139,Z139⟩,(R (R Z1283 u91 91) u93 93),(R u48 Z2342 48),Z3543⟩,⟨(R Z405 u80 80),(R u96 Z1542 96),Z2681,Z3789⟩,⟨Z702,Z1888,Z2872,Z3908⟩,⟨(R u82 Z1011 82),(R Z2086 u43 43),(R u63 Z3128 63),Z3993⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4129,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1334 82),(R u63 (R u48 Z2392 48) 63),Z3593⟩,⟨Z459,(R u34 (R Z1729 u2 2) 34),Z2724,Z3817⟩,⟨Z735,(R u98 Z1938 98),Z2920,Z3928⟩,⟨(R u18 Z1089 18),(R u108 (R u98 Z2145 98) 108),Z3222,(R (R Z4017 u87 87) u91 91)⟩⟩,⟨⟨⟨Z288,Z4163,Z288,Z288⟩,(R u96 Z1432 96),(R u34 (R u18 Z2560 18) 34),Z3644⟩,⟨(R (R Z564 u79 79) u91 91),Z1791,Z2776,Z3854⟩,⟨(R u82 (R u65 Z862 65) 82),Z1985,Z2972,Z3947⟩,⟨Z1136,(R u108 Z2257 108),(R u63 Z3269 63),(R (R Z4039 u43 43) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4079,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1225 96),(R Z2324 u111 111),Z3488⟩,⟨(R (R Z352 u79 79) u87 87),(R Z1473 u31 31),Z2654,Z3758⟩,⟨Z630,Z1855,(R u63 Z2817 63),Z3886⟩,⟨(R u18 Z972 18),Z2044,Z3071,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z184,Z4113,Z184,Z184⟩,(R u18 Z1299 18),Z2361,Z3566⟩,⟨(R u1 Z424 1),(R u96 (R u95 Z1633 95) 96),Z2692,Z3794⟩,⟨Z714,Z1898,Z2884,Z3914⟩,⟨Z1025,Z2096,(R u63 Z3138 63),Z3997⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4145,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1349,(R u48 (R Z2456 u44 44) 48),Z3601⟩,⟨Z504,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2747 u119 119) u125 125),Z3829⟩,⟨(R u48 (R u16 Z781 16) 48),(R u98 Z1948 98),(R Z2938 u59 59),Z3934⟩,⟨(R u82 Z1107 82),(R u108 (R u98 Z2154 98) 108),(R (R Z3226 u125 125) u128 128),(R (R Z4023 u43 43) u87 87)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4167,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u96 Z1439 96),Z2597,Z3682⟩,⟨Z594,(R Z1796 u97 97),Z2782,Z3861⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2008 u111 111) u119 119),Z2991,Z3953⟩,⟨Z1148,(R u108 Z2269 108),Z3318,(R Z4045 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4093,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1231 u87 87),(R (R Z2328 u111 111) u125 125),Z3495⟩,⟨Z391,Z1509,Z2664,Z3762⟩,⟨Z651,Z1874,(R u63 Z2824 63),Z3898⟩,⟨(R u82 Z997 82),(R Z2058 u112 112),(R (R Z3096 u44 44) u59 59),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4119 u43 43),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1316 82),Z2365,Z3577⟩,⟨(R u65 Z440 65),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z2697 u114 114),Z3803⟩,⟨(R Z719 u80 80),Z1905,Z2904,Z3918⟩,⟨(R (R Z1070 u87 87) u93 93),Z2103,Z3194,Z4008⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4155,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1366 u31 31) u59 59),Z2512,Z3620⟩,⟨Z515,(R Z1770 u43 43),(R (R Z2752 u119 119) u125 125),Z3833⟩,⟨(R u48 (R u16 Z792 16) 48),Z1958,(R (R Z2960 u123 123) u125 125),Z3938⟩,⟨(R u82 Z1114 82),(R u98 Z2161 98),(R u63 Z3235 63),(R Z4029 u87 87)⟩⟩,⟨⟨Z310,Z1454,(R Z2619 u59 59),Z3688⟩,⟨(R u108 Z601 108),(R u34 Z1811 34),Z2789,Z3868⟩,⟨(R u82 Z907 82),(R u48 Z2013 48),Z2997,Z3958⟩,⟨(R Z1154 u31 31),Z2276,Z3327,(R Z4049 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
