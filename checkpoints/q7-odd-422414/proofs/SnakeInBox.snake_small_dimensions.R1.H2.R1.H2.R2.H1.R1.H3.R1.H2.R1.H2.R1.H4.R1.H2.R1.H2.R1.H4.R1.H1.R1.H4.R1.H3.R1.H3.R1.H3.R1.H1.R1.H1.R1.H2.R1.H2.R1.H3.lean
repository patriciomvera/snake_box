import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2457753 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15704809578) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106113677910161) (lf 15638077641) (lf 925803)) (node (node (lf 17043571204107) (lf 14630649946) (lf 17043571204107) (lf 17043571204107)) (lf 129205167038635) (lf 119861130461395) (lf 1139548161054703836)) (node (lf 100615985504407) (lf 101717107957911) (lf 1558296054712647754) (lf 3547567)) (node (lf 1286173) (lf 68723570860061) (lf 1013431976714764496) (lf 119856431841296))) (node (node (node (lf 11208302727) (lf 136351656640566) (lf 11208302727) (lf 11208302727)) (lf 8265006124671490523280) (lf 128656552321162) (lf 8389599349)) (node (node (lf 114908697059469) (lf 16912449637) (lf 114908697059469) (lf 114908697059469)) (lf 1417357) (lf 16443482325) (lf 3416479)) (node (lf 1253401) (lf 31339772715033) (lf 53332555817037) (lf 3440987)) (node (lf 1302559) (lf 139100905971869) (lf 1941733) (lf 123155503644696))) (node (node (node (lf 900812294652502150) (lf 123158187999296) (lf 900812294652502150) (lf 900812294652502150)) (lf 1482925) (lf 8707854109071898132620) (lf 16577650871)) (node (lf 10403111059) (lf 12953395345) (lf 9076770979996205891734) (lf 3440927)) (node (lf 1269787) (lf 106115288604825) (lf 139103053766861) (lf 3309933)) (node (lf 999887088878043286) (lf 581699) (lf 136904835670185) (lf 123155772080156))) (node (node (node (lf 11476787339) (lf 15435874382) (lf 11476787339) (lf 11476787339)) (lf 7046766601) (lf 123709085556881) (lf 16980599019)) (node (lf 17044108140563) (lf 12685058227) (lf 123709622509769) (lf 3359031)) (node (lf 120407060603027) (lf 138001394393267) (lf 14967070935) (lf 3219847)) (node (lf 35736342732825) (lf 47834057990151) (lf 1126029664987136202) (lf 126454441230366)))) (node (node (node (node (lf 1204363) (lf 16644333688) (lf 1204363) (lf 1204363)) (lf 106113677893785) (lf 15638012041) (lf 876623)) (node (node (lf 43432789794823) (lf 15369764960) (lf 43432789794823) (lf 43432789794823)) (lf 129205167022219) (lf 7852433491) (lf 9335178535360133824700)) (node (lf 118209782161559) (lf 100617327796375) (lf 122610379350219) (lf 3342661)) (node (lf 103914386186389) (lf 106115557187741) (lf 1013430876934635680) (lf 9664593936))) (node (node (node (lf 13355835527) (lf 117660227125306) (lf 13355835527) (lf 13355835527)) (lf 811043) (lf 5167996941) (lf 139104933028053)) (node (node (lf 9731940489) (lf 136354877866086) (lf 9731940489) (lf 9731940489)) (lf 15906218125) (lf 1761367) (lf 3547567)) (node (lf 84628054252200188107210760) (lf 106115288719541) (lf 68725987057749) (lf 3318163)) (node (lf 1288047087694561294) (lf 9298010295745849426076) (lf 128108608643239) (lf 10201464856))) (node (node (node (lf 5033271307) (lf 12885819456) (lf 5033271307) (lf 5033271307)) (lf 1368103) (lf 5302214727) (lf 1693419988130267224)) (node (lf 14161240211) (lf 102816619602099) (lf 53332287348821) (lf 3178789)) (node (lf 50029725442059) (lf 7084382990303170461848) (lf 123709890928797) (lf 3424627)) (node (lf 1318945) (lf 11953940565911115726914) (lf 7315742795) (lf 10469900316))) (node (node (node (lf 13624500363) (lf 16912449614) (lf 13624500363) (lf 13624500363)) (lf 1515689) (lf 123159329734800) (lf 16846250171)) (node (lf 47832447000599) (lf 12416622741) (lf 119311441666201) (lf 3522871)) (node (lf 102815008776339) (lf 138001260044443) (lf 1843297) (lf 3506557)) (node (lf 53330676293661) (lf 127008023044231) (lf 1126029114627145898) (lf 12215148598)))) (node (node (node (node (lf 4764803079) (lf 105565330604086) (lf 4764803079) (lf 4764803079)) (lf 123708011454621) (lf 58829979639883) (lf 7584161873)) (node (node (lf 87420906365063) (lf 136354475212896) (lf 87420906365063) (lf 87420906365063)) (lf 3020251149) (lf 7852433429) (lf 16779231454)) (node (lf 100615985488007) (lf 9076626847213796245654) (lf 9224371956933029675210) (lf 3359055)) (node (lf 121506572181645) (lf 103916399599773) (lf 126459139874978) (lf 86871619387416))) (node (node (node (lf 84122371432583) (lf 126456320278586) (lf 84122371432583) (lf 84122371432583)) (lf 1859747) (lf 14832738507) (lf 1135043461982748852)) (node (node (lf 1543675923) (lf 138554169589866) (lf 1543675923) (lf 1543675923)) (lf 11476983951) (lf 1540278906820018198) (lf 3178773)) (node (lf 119307817394327) (lf 106115288719513) (lf 68725987057693) (lf 3473761)) (node (lf 122606352326807) (lf 1441187618913452064) (lf 1108013067185963174) (lf 10469269532))) (node (node (node (lf 2885902347) (lf 15033172035) (lf 2885902347) (lf 2885902347)) (lf 127005875314855) (lf 1712209) (lf 136905641238713)) (node (lf 10182981059645284720658) (lf 837769598330101922) (lf 53332287348761) (lf 3326245)) (node (lf 50029859659787) (lf 1531963) (lf 139103053717661) (lf 3252619)) (node (lf 53328528793629) (lf 1745101) (lf 58830516477995) (lf 100066161770526))) (node (node (node (lf 112709673787531) (lf 14362214486) (lf 112709673787531) (lf 112709673787531)) (lf 15637881001) (lf 6107603027) (lf 1711436585663037500)) (node (lf 30238650327047) (lf 16443154581) (lf 136903762026649) (lf 3506491)) (node (lf 120409073901723) (lf 1126003273486385306) (lf 1585320401054597152) (lf 85771570872336)) (node (lf 53330676293649) (lf 5973286983) (lf 68727060930605) (lf 639011)))) (node (node (node (node (lf 2617434119) (lf 123157516910646) (lf 2617434119) (lf 2617434119)) (lf 123708011454609) (lf 120410282221707) (lf 203417436569650)) (node (node (lf 10671480967) (lf 917605) (lf 10671480967) (lf 10671480967)) (lf 12684992683) (lf 14295916693) (lf 3227907)) (node (lf 6715326495144419672198) (lf 35737953558581) (lf 9224362949183415074970) (lf 3490135)) (node (lf 8117414157133615939732) (lf 139101174472885) (lf 893029) (lf 105563317338136))) (node (node (node (lf 92919001391241) (lf 138550948364346) (lf 92919001391241) (lf 92919001391241)) (lf 1482915) (lf 15906513101) (lf 16712130775)) (node (lf 5570224147) (lf 1581225) (lf 122609976533143) (lf 3391773)) (node (lf 7969822190145161576596) (lf 136901614297241) (lf 139103322218715) (lf 3162467)) (node (lf 122606218076303) (lf 12953559225) (lf 1908841) (lf 105563585773596))) (node (node (node (lf 10403029131) (lf 14630469710) (lf 10403029131) (lf 10403029131)) (lf 127005875298439) (lf 53331750412305) (lf 1121531563521933496)) (node (lf 117108525703317) (lf 1482805) (lf 66526963769369) (lf 3326247)) (node (lf 87421711769739) (lf 1414163272302936090) (lf 9298154428528259072156) (lf 3449251)) (node (lf 35736342749201) (lf 1630279) (lf 130307900137643) (lf 117658348077086))) (node (node (node (lf 112710479126669) (lf 14630559834) (lf 112710479126669) (lf 112710479126669)) (lf 12550774955) (lf 120410953392339) (lf 139104664527069)) (node (lf 87421443301523) (lf 1396146674501828630) (lf 136903761928345) (lf 3408193)) (node (lf 8043618172539944263826) (lf 35738222026797) (lf 123710025179345) (lf 102264245534736)) (node (lf 123705863954589) (lf 14564270279) (lf 130307900154029) (lf 14631067738))))) (node (node (node (node (node (lf 1138823) (lf 917539) (lf 1138823) (lf 1138823)) (lf 123705863954577) (lf 14027399305) (lf 925799)) (node (node (lf 17043571204103) (lf 136354072559706) (lf 17043571204103) (lf 17043571204103)) (lf 12550758539) (lf 117661972979858) (lf 1139548161054703804)) (node (lf 118208171548823) (lf 135802102669491) (lf 1558296054712647706) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 68723839311901) (lf 1013431976714764448) (lf 123154966773776))) (node (node (node (lf 13355786375) (lf 138550679928886) (lf 13355786375) (lf 13355786375)) (lf 1335331) (lf 1679437) (lf 8121131061)) (node (node (lf 9731956873) (lf 16913309820) (lf 9731956873) (lf 9731956873)) (lf 1941677) (lf 14832803989) (lf 3449251)) (node (lf 31338296188951) (lf 66524279136281) (lf 68725987057755) (lf 3490139)) (node (lf 10551681742394114621454) (lf 139100905906333) (lf 2007269) (lf 15369175064))) (node (node (node (lf 1138699) (lf 15369502784) (lf 1138699) (lf 1138699)) (lf 1876141) (lf 5436465227) (lf 2039929)) (node (lf 12013723795) (lf 105564660367504) (lf 9076798002144061472918) (lf 3473695)) (node (lf 32437673631771) (lf 136902151184553) (lf 121510733389981) (lf 3457393)) (node (lf 999887088878043278) (lf 614467) (lf 1049465172316979368) (lf 15369207836))) (node (node (node (lf 13624270987) (lf 15704342606) (lf 13624270987) (lf 13624270987)) (lf 1384615) (lf 123709085524113) (lf 16980599003)) (node (lf 30238247673875) (lf 12148170901) (lf 136904298930391) (lf 3408183)) (node (lf 102814874558603) (lf 103916399583387) (lf 14967070879) (lf 3375485)) (node (lf 53328528777241) (lf 98531217785703672605851654) (lf 1126029664987136170) (lf 10604118046)))) (node (node (node (node (lf 1335435) (lf 16912449571) (lf 1335435) (lf 1335435)) (lf 123705863938201) (lf 8560262142083443769480) (lf 843855)) (node (node (lf 9961593089371192508422) (lf 126458870415456) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 8633913990596238000266) (lf 6241853525) (lf 2056439)) (node (lf 100615985488019) (lf 828762948696850582) (lf 121510733439131) (lf 3342663)) (node (lf 121506572230805) (lf 139101174472891) (lf 1859683) (lf 136349106503696))) (node (node (node (lf 11208417415) (lf 119859250413626) (lf 11208417415) (lf 11208417415)) (lf 1368227) (lf 6241787981) (lf 139104933028021)) (node (node (lf 114908697043081) (lf 138553901154406) (lf 114908697043081) (lf 114908697043081)) (lf 1400999) (lf 1540279456911474758) (lf 3383707)) (node (lf 84122774184073) (lf 101717107974297) (lf 53332555767837) (lf 3375457)) (node (lf 1288046537603203086) (lf 9298023808193998979228) (lf 135805190037671) (lf 136349643374616))) (node (node (node (lf 1812062219) (lf 136352327729216) (lf 1812062219) (lf 1812062219)) (lf 10847144904496058220550) (lf 5302214671) (lf 1693419988130267192)) (node (lf 14161436819) (lf 100617462112403) (lf 48934106603545) (lf 3195173)) (node (lf 50031738724379) (lf 9150449853405433594024) (lf 139103322218701) (lf 3506547)) (node (lf 18144022470681) (lf 1679561) (lf 7181459531) (lf 136349911810076))) (node (node (node (lf 7453250302387237781643) (lf 123159664394326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1384585) (lf 123159329702032) (lf 16846119099)) (node (lf 30238650327059) (lf 16443187381) (lf 136903762043033) (lf 3359035)) (node (lf 120407194820755) (lf 846779546229620890) (lf 1585320401323098192) (lf 3539325)) (node (lf 35736342700049) (lf 117661167575174) (lf 1941613) (lf 12483584058)))) (node (node (node (node (lf 1543626759) (lf 12214452278) (lf 1543626759) (lf 1543626759)) (lf 106113677861009) (lf 50033081278475) (lf 1657386792527921232)) (node (node (lf 9731956871) (lf 138553498501216) (lf 9731956871) (lf 9731956871)) (lf 7315234859) (lf 14564368595) (lf 3162371)) (node (lf 118208171532423) (lf 1107986675685179542) (lf 8191345281055680184474) (lf 3359063)) (node (lf 121508719730837) (lf 139100906021037) (lf 128658163130530) (lf 10939990040))) (node (node (node (lf 110510650499207) (lf 128655343566906) (lf 110510650499207) (lf 110510650499207)) (lf 10773348927599370633250) (lf 15906480331) (lf 1117027413064843444)) (node (node (lf 1812111379) (lf 16643981424) (lf 1812111379) (lf 1812111379)) (lf 11409866894) (lf 122610110881991) (lf 3293461)) (node (lf 101715094462601) (lf 136902151184567) (lf 105181121531399715324264476) (lf 3490145)) (node (lf 122606352326799) (lf 175926223011872) (lf 1044962122311188646) (lf 10940022812))) (node (node (node (lf 5033385995) (lf 917571) (lf 5033385995) (lf 5033385995)) (lf 12282290311) (lf 53331750412365) (lf 136905641107641)) (node (lf 86321931657363) (lf 819754100241744018) (lf 48934106505241) (lf 3162407)) (node (lf 50031738740763) (lf 33539064487963) (lf 139103053652125) (lf 3375481)) (node (lf 18144022437905) (lf 1876173) (lf 138004616012003) (lf 102265185058846))) (node (node (node (lf 95118293049483) (lf 136353804124246) (lf 95118293049483) (lf 95118293049483)) (lf 15637749897) (lf 6107619411) (lf 1711436585662906428)) (node (lf 47830836371463) (lf 9002857885867424759956) (lf 136904298930377) (lf 3522875)) (node (lf 120409073868947) (lf 1126002723126591642) (lf 123710025212121) (lf 86871082516496)) (node (lf 88521357631641) (lf 5973352521) (lf 110016382146554406048989228) (lf 1335374)))) (node (node (node (node (lf 4764917767) (lf 15369420854) (lf 4764917767) (lf 4764917767)) (lf 7084274890716363292816) (lf 129206375243915) (lf 203417436438578)) (node (node (lf 711647915559436422) (lf 1876080) (lf 711647915559436422) (lf 711647915559436422)) (lf 11611234445) (lf 14832836821) (lf 3293443)) (node (lf 7895918115861830975622) (lf 35737953558569) (lf 9224371956382669815962) (lf 3539287)) (node (lf 8117414157133615939724) (lf 106115557073053) (lf 958565) (lf 10201186328))) (node (node (node (lf 110511187435657) (lf 12885540928) (lf 110511187435657) (lf 110511187435657)) (lf 1417385) (lf 14027432077) (lf 16712130743)) (node (lf 10134659219) (lf 1384593) (lf 9076798002144061571270) (lf 3490077)) (node (lf 7969822186296669536392) (lf 106115288703129) (lf 123709890977949) (lf 3309923)) (node (lf 122606218043535) (lf 106115557171361) (lf 108807751456828358694338600) (lf 10469621788))) (node (node (node (lf 11476770955) (lf 15033172046) (lf 11476770955) (lf 11476770955)) (lf 8486322021408760414342) (lf 62127843434513) (lf 1121531563521802424)) (node (lf 954862087250813074) (lf 4094107701) (lf 123709622509781) (lf 3244331)) (node (lf 102815008792731) (lf 1414162721943142426) (lf 15101321435) (lf 3506553)) (node (lf 53328528793617) (lf 47834058006599) (lf 138004481728715) (lf 119857371365406))) (node (node (node (lf 918828891648401546) (lf 15369715802) (lf 918828891648401546) (lf 918828891648401546)) (lf 11611234443) (lf 118211795902611) (lf 139104664527037)) (node (lf 100615582834835) (lf 1396146674501730326) (lf 8265118743802991411352) (lf 3440961)) (node (lf 8043618172539944263818) (lf 35738222026781) (lf 123710025179297) (lf 105562780467216)) (node (lf 88521357598865) (lf 15638012103) (lf 139104127393965) (lf 15033172003))))) (node (node (node (node (node (lf 1204359) (lf 1335408) (lf 1204359) (lf 1204359)) (lf 123708011454623) (lf 15638143177) (lf 925775)) (node (node (lf 43432789811215) (lf 138553095848026) (lf 43432789811215) (lf 43432789811215)) (lf 15772115115) (lf 119860996235410) (lf 1139548161054572732)) (node (lf 100615582834823) (lf 101717107859607) (lf 1558296054712582170) (lf 3227973)) (node (lf 85837127663781805736280076) (lf 106115557187765) (lf 1013431976714698912) (lf 15369109520))) (node (node (node (lf 10134610055) (lf 105565599039546) (lf 10134610055) (lf 10134610055)) (lf 319523) (lf 6241755211) (lf 8389566549)) (node (node (lf 114908697059465) (lf 128658296356966) (lf 114908697059465) (lf 114908697059465)) (lf 12684992653) (lf 16443416725) (lf 3482023)) (node (lf 48932092911641) (lf 66524816023593) (lf 53332555816989) (lf 3539291)) (node (lf 1288047087694594070) (lf 7084401006900703232156) (lf 1892455) (lf 126454038577176))) (node (node (node (lf 1006739467) (lf 126456722931776) (lf 1006739467) (lf 1006739467)) (lf 1876149) (lf 5436465223) (lf 66528306077753)) (node (lf 14161207443) (lf 1466419) (lf 9076798001593970114710) (lf 3490079)) (node (lf 50029859676187) (lf 136902151184537) (lf 139103053766813) (lf 3359091)) (node (lf 999887088878010510) (lf 811075) (lf 1117020815994978472) (lf 126454307012636))) (node (node (node (lf 11476885643) (lf 917582) (lf 11476885643) (lf 11476885643)) (lf 12416524455) (lf 123159329734856) (lf 16980598971)) (node (lf 30238650343447) (lf 16443154611) (lf 123709622509721) (lf 3424567)) (node (lf 120407060603019) (lf 102816351084699) (lf 14967038111) (lf 3391869)) (node (lf 35736342732817) (lf 127008023060679) (lf 1062978719843958954) (lf 136350046027806)))) (node (node (node (node (lf 1335443) (lf 16912769148) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 1663051) (lf 7584194665)) (node (node (lf 87420906365067) (lf 128657893703776) (lf 87420906365067) (lf 87420906365067)) (lf 1417261) (lf 7852466261) (lf 2056415)) (node (lf 118208171532435) (lf 1107986675685277862) (lf 121510733373595) (lf 3162443)) (node (lf 121506572230797) (lf 103916399665309) (lf 7181492323) (lf 138548129792016))) (node (node (node (lf 13355901063) (lf 123157785346106) (lf 13355901063) (lf 13355901063)) (lf 1400995) (lf 5436448781) (lf 136905641074869)) (node (node (lf 7674566190327676371080) (lf 15704391786) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1400975) (lf 1540279456911474710) (lf 3244303)) (node (lf 101715094462613) (lf 136901614297269) (lf 68725987057741) (lf 3408225)) (node (lf 88521357615247) (lf 1581121) (lf 127008828350631) (lf 138548666662936))) (node (node (node (lf 2885804043) (lf 138551351017536) (lf 2885804043) (lf 2885804043)) (lf 12282306727) (lf 5302181903) (lf 1693419988130136120)) (node (lf 7748434236364146507923) (lf 102816485367955) (lf 53332287348809) (lf 3227941)) (node (lf 32437673615379) (lf 9150418326558640242840) (lf 123709890863261) (lf 3539315)) (node (lf 18144022470673) (lf 1745097) (lf 7181459499) (lf 138548935098396))) (node (node (node (lf 42333143965709) (lf 15369683030) (lf 42333143965709) (lf 42333143965709)) (lf 1908905) (lf 1728595) (lf 2072701)) (node (lf 47830836371475) (lf 12685058197) (lf 136904298930389) (lf 3391803)) (node (lf 102815008776331) (lf 1126003273486450858) (lf 1585320401323098144) (lf 3383707)) (node (lf 53328528744465) (lf 126457260597382) (lf 68727060930667) (lf 12886237248)))) (node (node (node (node (lf 2617368583) (lf 117659958689846) (lf 2617368583) (lf 2617368583)) (lf 123705863905425) (lf 99740291179273090748661770) (lf 7852417075)) (node (node (lf 10671497359) (lf 15436914790) (lf 10671497359) (lf 10671497359)) (lf 7315234829) (lf 14832804051) (lf 3187075)) (node (lf 118209782210711) (lf 1107986125593821334) (lf 9224371956933029675162) (lf 3408215)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 827491) (lf 100065759117336))) (node (node (node (lf 92919001325703) (lf 12483166266) (lf 92919001325703) (lf 92919001325703)) (lf 1384611) (lf 13758980237) (lf 1135041811574325428)) (node (node (lf 5570207763) (lf 16912449648) (lf 5570207763) (lf 5570207763)) (lf 1581229) (lf 122610110881943) (lf 3490073)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 123709890978005) (lf 3514795)) (node (lf 87421577519247) (lf 175926222979104) (lf 1108013067185733798) (lf 100066027552796))) (node (node (node (lf 5033517067) (lf 16643981379) (lf 5033517067) (lf 5033517067)) (lf 15503646887) (lf 53331750412361) (lf 136904835801273)) (node (lf 99516071190675) (lf 837768498751226002) (lf 66526426882073) (lf 3211559)) (node (lf 85232590957988797898440714) (lf 1414163272303001642) (lf 9298167940976811344076) (lf 3408249)) (node (lf 35736342749209) (lf 1876181) (lf 130307900334283) (lf 105563719991326))) (node (node (node (lf 112710479093899) (lf 138552827412566) (lf 112710479093899) (lf 112710479093899)) (lf 1400875) (lf 5839151123) (lf 1711436585126035516)) (node (lf 47832447049751) (lf 1499191) (lf 123709622395033) (lf 3350935)) (node (lf 120409073868939) (lf 1548349) (lf 123710025212113) (lf 10939924496)) (node (lf 88521357631633) (lf 5436416009) (lf 139104127639757) (lf 14362632278)))) (node (node (node (node (lf 4765048839) (lf 128655075131446) (lf 4765048839) (lf 4765048839)) (lf 8264866511433774596240) (lf 129207314768011) (lf 203416228479026)) (node (node (lf 1187857) (lf 16643981413) (lf 1187857) (lf 1187857)) (lf 15906218155) (lf 16443449557) (lf 3326211)) (node (lf 7896026202252887867526) (lf 35737953558553) (lf 1810525) (lf 3359067)) (node (lf 8117414155484147122316) (lf 139101174472877) (lf 1876195) (lf 117657945423896))) (node (node (node (lf 110512261243017) (lf 117660629778496) (lf 110512261243017) (lf 110512261243017)) (lf 1482921) (lf 15906611405) (lf 16577781975)) (node (lf 10403094675) (lf 1581201) (lf 8191327264458147414166) (lf 3359007)) (node (lf 7969822190145161576584) (lf 136902151184565) (lf 139103053766869) (lf 3342691)) (node (lf 720663361889681550) (lf 12953526433) (lf 136904835915977) (lf 117658213859356))) (node (node (node (lf 13624254603) (lf 827470) (lf 13624254603) (lf 13624254603)) (lf 1384489) (lf 62128917192777) (lf 1121531562716496056)) (node (lf 954862087519248530) (lf 3825639445) (lf 136903762043093) (lf 3309867)) (node (lf 120407194837147) (lf 103916399648939) (lf 15101321431) (lf 3539321)) (node (lf 53330676293663) (lf 43435608825863) (lf 138004481728683) (lf 123155906297886))) (node (node (node (lf 918828892453707914) (lf 126458467762266) (lf 918828892453707914) (lf 918828892453707914)) (lf 15772000427) (lf 120410819158163) (lf 139104664395965)) (node (lf 118207768879251) (lf 1396146124410372118) (lf 9150562459341049888920) (lf 3506497)) (node (lf 8043618171440365453450) (lf 68723839311931) (lf 123710025113761) (lf 9664315408)) (node (lf 106113677910169) (lf 13490512009) (lf 1067481769849749676) (lf 15033720928))))) (node (node (node (node (node (lf 1335431) (lf 16643981347) (lf 1335431) (lf 1335431)) (lf 88521223381137) (lf 14564270217) (lf 876647)) (node (node (lf 43432789794827) (lf 15033213024) (lf 43432789794827) (lf 43432789794827)) (lf 15771984011) (lf 119861130453138) (lf 1139548160517701820)) (node (lf 118207768879239) (lf 135802102669463) (lf 1558295504352788506) (lf 3293509)) (node (lf 121506840682651) (lf 106115557187757) (lf 1013431976446263456) (lf 126453501706256))) (node (node (node (lf 11208351879) (lf 12482887738) (lf 11208351879) (lf 11208351879)) (lf 352291) (lf 7315497035) (lf 112434676557187076642734132)) (node (node (lf 10805715087) (lf 15435956326) (lf 10805715087) (lf 10805715087)) (lf 15906349229) (lf 9003002018649834406036) (lf 3514795)) (node (lf 84628054252200188107210772) (lf 66524816023577) (lf 68725718605853) (lf 3244381)) (node (lf 1288047087694594062) (lf 9298023808194401697964) (lf 6913024071) (lf 128653061865496))) (node (node (node (lf 2885787659) (lf 128655746220096) (lf 2885787659) (lf 2885787659)) (lf 1026919682631073954) (lf 5436465167) (lf 66528305946681)) (node (lf 12013756563) (lf 3959873587) (lf 1777753) (lf 3522847)) (node (lf 32437539397643) (lf 136901614182553) (lf 139103322218709) (lf 3391859)) (node (lf 999886538786652302) (lf 630857) (lf 1925227) (lf 128653330300956))) (node (node (node (lf 13624369291) (lf 16643981390) (lf 13624369291) (lf 13624369291)) (lf 15637749927) (lf 114912656949392) (lf 16846250203)) (node (lf 47830836387863) (lf 12685090997) (lf 136903762043081) (lf 3506487)) (node (lf 120409073885339) (lf 138001260109995) (lf 1008928926708973726) (lf 3416479)) (node (lf 53328528777233) (lf 118210990497927) (lf 1126029664986939562) (lf 138549069316126)))) (node (node (node (node (lf 89070240874630) (lf 102266795671606) (lf 89070240874630) (lf 89070240874630)) (lf 123705863938193) (lf 50033081294923) (lf 7584194641)) (node (node (lf 9731956875) (lf 15033303136) (lf 9731956875) (lf 9731956875)) (lf 4094009387) (lf 6241820693) (lf 2023647)) (node (lf 118209782145171) (lf 1107986675685277846) (lf 122610245001371) (lf 3342667)) (node (lf 121508719763613) (lf 139100906021045) (lf 106993846205060452603936802) (lf 85772107743256))) (node (node (node (lf 13356032135) (lf 15369453626) (lf 13356032135) (lf 13356032135)) (lf 1466531) (lf 14027432139) (lf 139104664330421)) (node (node (lf 1204243) (lf 136355146301546) (lf 1204243) (lf 1204243)) (lf 1368207) (lf 1540279456911376406) (lf 3522833)) (node (lf 119307280507029) (lf 106115288719529) (lf 53332555702301) (lf 3440993)) (node (lf 88521357582479) (lf 175926223011896) (lf 1108013067185963206) (lf 86871887822876))) (node (node (node (lf 5033287691) (lf 639043) (lf 5033287691) (lf 5033287691)) (lf 15503532199) (lf 12322785372643846045710) (lf 1693419987324829752)) (node (lf 1220629) (lf 102816619585683) (lf 66526963769431) (lf 3309861)) (node (lf 32437673615371) (lf 9150449853405299277976) (lf 139103322218653) (lf 3309941)) (node (lf 35736342749213) (lf 1876169) (lf 7181262891) (lf 10940039198))) (node (node (node (lf 86321394720907) (lf 126458199326806) (lf 86321394720907) (lf 86321394720907)) (lf 12416524425) (lf 5839167571) (lf 1711436585663037532)) (node (lf 47832446984211) (lf 16443220149) (lf 123709622493337) (lf 3440955)) (node (lf 120407194820747) (lf 1126003273486450842) (lf 1585320401323032608) (lf 83572547584016)) (node (lf 53330676293657) (lf 5436416071) (lf 68727060930637) (lf 1335363)))) (node (node (node (node (lf 4764852231) (lf 119858981978166) (lf 4764852231) (lf 4764852231)) (lf 123708011454617) (lf 129207314784459) (lf 203417436569682)) (node (node (lf 10671480971) (lf 15705350250) (lf 10671480971) (lf 10671480971)) (lf 1417387) (lf 16443416787) (lf 3195139)) (node (lf 118209782145159) (lf 1515577) (lf 9224371956933029609626) (lf 3424599)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 860261) (lf 102264782405656))) (node (node (node (lf 110511187370119) (lf 136351925076026) (lf 110511187370119) (lf 110511187370119)) (lf 1417379) (lf 14832771277) (lf 16712130791)) (node (node (lf 1812127763) (lf 138555109113976) (lf 1812127763) (lf 1812127763)) (lf 1417361) (lf 119311441649815) (lf 3244315)) (node (lf 7969714099905612644488) (lf 136901614297257) (lf 123709890977997) (lf 3539297)) (node (lf 122606218076311) (lf 1441187618913452064) (lf 1108012517094375590) (lf 102265050841116))) (node (node (node (lf 9597722763) (lf 14362001486) (lf 9597722763) (lf 9597722763)) (lf 15503515783) (lf 62128917192783) (lf 1121531563521933528)) (node (lf 99516339658901) (lf 837769598262853778) (lf 66526963769417) (lf 3309863)) (node (lf 87421711769747) (lf 1414163272303001626) (lf 8265136760400524181660) (lf 3424633)) (node (lf 53328528793625) (lf 125358554317000) (lf 130307900334251) (lf 10603839518))) (node (node (node (lf 95118293082253) (lf 123159932829786) (lf 95118293082253) (lf 95118293082253)) (lf 10994736873683535806474) (lf 6107586579) (lf 139105067245789)) (node (lf 47832446984199) (lf 1396146674501828646) (lf 136904298930329) (lf 3375425)) (node (lf 8043492070650799079562) (lf 35738222026805) (lf 123710025212065) (lf 100065222246416)) (node (lf 106113677910173) (lf 14027399367) (lf 139104127639725) (lf 14630469667)))) (node (node (node (node (lf 9597689991) (lf 12214730806) (lf 9597689991) (lf 9597689991)) (lf 8265006124671624741008) (lf 119860459298954) (lf 2007157)) (node (node (lf 10035389081661512712200) (lf 16644874360) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 1548461) (lf 14564368533) (lf 3350935)) (node (lf 7896026205551422750854) (lf 66524816023607) (lf 53332555817045) (lf 3391835)) (node (lf 8117414157133615890572) (lf 139101174472861) (lf 1908965) (lf 119856968712216))) (node (node (node (lf 900812294115631238) (lf 119859653066816) (lf 900812294115631238) (lf 900812294115631238)) (lf 1876137) (lf 15906480269) (lf 16577781943)) (node (lf 12013707411) (lf 12953428113) (lf 9076798002144061571222) (lf 3408159)) (node (lf 7969822190145161560200) (lf 136901614280857) (lf 121510733455517) (lf 3178857)) (node (lf 8191075032088930599054) (lf 106115490054304) (lf 136904835915945) (lf 119857237147676))) (node (node (node (lf 10403045515) (lf 1876046) (lf 10403045515) (lf 10403045515)) (lf 3825541159) (lf 62128917192721) (lf 1121530463204868280)) (node (lf 1237015) (lf 12416622771) (lf 119311441764505) (lf 3326251)) (node (lf 102814874558611) (lf 103916399648923) (lf 15101321375) (lf 3187075)) (node (lf 18143888220177) (lf 56630687948871) (lf 129207851638955) (lf 15369224222))) (node (node (node (lf 1171471) (lf 128657491050586) (lf 1171471) (lf 1171471)) (lf 102815948431499) (lf 120410953375891) (lf 139104127525053)) (node (lf 87421443301511) (lf 101717107957927) (lf 1794139) (lf 3522881)) (node (lf 8043618172539877081226) (lf 33539064438813) (lf 123709890961617) (lf 117657408552976)) (node (lf 123705863954585) (lf 14564335817) (lf 1135037413527748780) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2186301860510c1 0x1af245cc3ff07ad 0x22ee37b86bd8eda 0x1db437b48bd834a) (w 0x230645d83b2917f 0x22cc44784d90f51 0x23160a981a49187 0xed437fc6a90dfd)) (q (w 0xed435386fc918f 0x1d643ab48c98d8a 0x20b2466c6fb1197 0x13a41eb48cf82a6) (w 0x234e3ac872e91a3 0x19342b887578eae 0x235e0ee857091ab 0x6a446cc6bd0e55))) (q (q (w 0x23763b6875291b7 0x1cac375c76d0dd5 0x238646683b491bf 0xc3a46ec8dd0dc1) (w 0x10bc45c48e3862e 0x1b1e35486c691cb 0xc4a473c2850565 0x1f22474c10504a6)) (q (w 0x2312475c8810a4a 0xdec3e448ed81ea 0x117c0f6857091df 0x180430388a691e3) (w 0x23d60a981a691e7 0x23de0ee81d90f05 0x71a47cc2030389 0xc7c17b48fb822a)))) (q (q (q (w 0x23fe1be83ae91fb 0x24060eb80e50351 0xd54481c6eb0ded 0x157c10281c4920b) (w 0x210429c884c920f 0x124c4724909907e 0x145c28a85830b0a 0x1d44382490b8ab6)) (q (w 0x16c2382c3c90e4e 0x22ec0d4472784aa 0x13d42c3490d8766 0x1d943b3872c921f) (w 0x244e31e86909223 0x71248ac1030381 0x1fd400749178206 0x139408181368feb))) (q (q (w 0x24562b289149233 0x246e4068097001d 0x1cca48ec6ab0ec5 0x247e37e87338e6a) (w 0x13dc32f49218ade 0x167c2d1889f068a 0x1a8e35186e49247 0x1be2372c8d90add)) (q (w 0xecc492c7650ece 0x24a63b6871c924f 0x1a9c378492b8e56 0x1bb63b386ec925b) (w 0x24b4391492f8d7e 0x1fe63fc800e925b 0xeca498c9290ec5 0x203400749339242))))) (q (q (q (q (w 0x1fb63f6800e926b 0x3a49bc7fd001d 0xa7c1d447eb8fd6 0x1a7c38443a9877e) (w 0x1b4636883c90d3f 0x24e62a5854707ad 0x24ee1ce82a30d0d 0xeca468c4df11a1)) (q (w 0x7fc48c493d923e 0x5ec00481789233 0x5ee3b686e082f3 0xeca49fc8cd0c99) (w 0x5ec37b49418dfe 0x1b9a4a2c2fb1287 0x1b1417d89478d4e 0x16842d186809293))) (q (q (w 0x25363ac87169297 0x2546257894f8d82 0x1d4c4a9c76d0e25 0x255e35186c092ab) (w 0x2566362894705f9 0x1fa4007495b858e 0x257612a83148fd3 0xbf22a0c54107ad)) (q (w 0x133c410495f858e 0x1caa4b0c819102a 0x1d9c3b2496392a6 0x1a9e35386c492cb) (w 0x1c4a362c4eb0cb5 0xc7c4484713917e 0x91a4b3c8191082 0x25440d14969856a)))) (q (q (q (w 0x25b638183c892d7 0x25be2d085a30d05 0x2036451880d048d 0x25c63f186050fad) (w 0x21244b9c6051075 0x1a843a3861a92eb 0x17c15949778e2a 0x31c17f800f12f3)) (q (w 0x25ee13c837106da 0x70a4bec6650d21 0x3e40e0497f812e 0x25a24c1c1691303) (w 0xa5c1b649698572 0x1941b64985870e 0xa0c49b498786de 0x8ac11783149313))) (q (q (w 0x5b40b487f89317 0x25c0e3498d82e2 0x179a4c8c16d131f 0x1b8a4c9c669050a) (w 0x265617e83570dda 0x1a424cbc2c706ad 0x5ac0e049998cc6 0x1c424cec10b1337)) (q (w 0x1d9c38f47118eda 0x140a4d0c715133f 0x22244b449a388e6 0x9b412347fd8ffa) (w 0xa7c32d865d05de 0x8ac117830c934b 0x18ec49189a5134f 0x85c1df864309ee)))))) (q (q (q (q (q (w 0x64c06e49238662 0xc320c9c2ed0946 0x25440d449a585c2 0x64e05d81929353) (w 0x269c12a89a512d1 0x269612a85b492d3 0x1f5a4d3c2550565 0x21f24d5c7e10c16)) (q (w 0xdec3e649ad88e6 0x23240d449af86fa 0xa0c4bc83709363 0x262c00749798d1a) (w 0x62c06e498b8c82 0x21120c5c0bd0946 0x21ba4d9c83b0c16 0x3a4dac8570c16))) (q (q (w 0xb8c06e47f38fe6 0x137c23d84be936f 0x181c30188ac88f7 0x26e617282d48c0f) (w 0x20c43f081430f89 0xe14164836c9377 0x167c2d18658937b 0x1a963528742937f)) (q (w 0x1f04449852710ed 0xa6415385e68e87 0x168421c85fe9383 0x1d4c310864c9387) (w 0x1d263ac8748938b 0x1db43a247598dde 0x7024e3c6f70edb 0x272e08189c983e6)))) (q (q (q (w 0x273611d82410695 0x145428d84310841 0x27463108672939f 0x1be4350c6a10eca) (w 0x249433947658762 0x27563b386e293a7 0xb141b649d78e8e 0x1d1648e874493b3)) (q (w 0x9c4205491d8ce6 0xb7c173836e8817 0x1d564b2875493b7 0x27761d8890306ad) (w 0x1d7c34949df858e 0x278e26c864c93c3 0x1d1a4f2c6210fc9 0x275c17e47478ece))) (q (q (w 0x27a6203803e93cf 0x27ae454863d10e5 0x27ac31b863910dd 0x27964f287e693d7) (w 0x1a4e34a86930001 0x24da34ac6210c35 0x237432749ed82d6 0xa5c14549ef85f6)) (q (w 0xbe24f9c2b313e3 0x1aac37089f5858e 0xdf41d886ab8dee 0x8ac11682b28dc3) (w 0x1eaa4f9c9f313ef 0xd624fcc31d063e 0x5c428a49fb9206 0x1aa635486f293fb))))) (q (q (q (q (w 0x1642379c32313c5 0x1d8a4f1c2310b3a 0x19c2f449ff8dd6 0x7f43d04a0180ca) (w 0x224417a89670646 0x28161da88409407 0x18603080630bd1 0xaca503c31f0769)) (q (w 0x1a12504c24904ea 0x1f52505c61f06ea 0x18dc2c84a0d863e 0x284631f8590941f) (w 0x18ca29ec53d0a81 0x5cc28a4541893a 0x1a1c17786809427 0xa8c14f8686942b))) (q (q (w 0x98c015825a942f 0xb943194a198566 0x27cc03282b29437 0x287e24b8482943b) (w 0x1c32510c4a10d0d 0x8140e0470d8ebe 0x289631088689447 0x21640b580990fe5)) (q (w 0x1a3c0e281c100be 0x28a62dc864e944f 0x212a515c38b0d09 0xfe41f64a2d8646) (w 0xf5a517c4c5097e 0xe043dc4a318a6e 0x28d624d83d69467 0xf5a51bc2410585)))) (q (q (q (w 0x161251cc4db09c2 0xfdc1eb4a3b83f2 0x28f62c084c3085e 0x1c7a51fc4f307ad) (w 0xbac31a49d593aa 0x28c2520c6570cba 0x13543264a438a6a 0x186a523c621148b)) (q (w 0x1254242491d923a 0x196c13885c29493 0x9b432e4a4b8cae 0x293e14382b2949b) (w 0x1782528c2a31385 0x1e4c0074a538cd2 0x44f087028f27 0xe6c0ca47038792))) (q (q (w 0xe242ac407380e6 0x12542c149e18716 0x8d40074a55897e 0x295e0648484846b) (w 0x29661df82690699 0x296e32b85a31481 0x160a52ec08d0385 0x13f452fc587086e)) (q (w 0x241a530c3cb07a2 0xdc2531c1c30182 0x1b441194a65870e 0x299e14f83be8da3) (w 0x160a534c2c71025 0x1a02535c58507fe 0xfe41f54a6d893a 0x29c649e856c94df))))))) (q (q (q (q (q (q (w 0x260a539c45f0ae1 0x1a1253ac55f03fe 0x9c432d4a778a72 0xfe425f4a798cae) (w 0x250c1da4a7b898a 0x29f646c856c9287 0x29fe28d84310a29 0xc3a540c0e70349)) (q (w 0x1d9c35f4a838596 0xd5c49781a6950b 0x1612543c37d03b2 0x1642544c21908c2) (w 0x275417c45918c7a 0x275623982c70a06 0x2a2e20784130e05 0x2a3620083f70b69))) (q (q (w 0x12fa547c92f06b1 0x255c0d44a9189c6 0xe0c1d84a9385f2 0x24fe49f83b0952b) (w 0x16042c1820f08cd 0x205254bc3d1079a 0x158c2b2881708e6 0x8c1fe80409533)) (q (w 0x12bc4b185708047 0x2a7610483be9537 0x231438fca850e3d 0x1962542c1530a0a) (w 0x13bc1eb4a9f8c6e 0x13b451f4aa189ea 0xb94177836c89db 0x2a8e46c8570947f)))) (q (q (q (w 0x21422c8aa5834e 0x2aa60a181a4954f 0x2aae1eb8479083d 0x2ab63b781cd0f1d) (w 0xaca557c5230a09 0x24ac2b64ab184c6 0x1bd43874ab38a06 0x2ad600084150d3a)) (q (w 0x70a55bc1fb0389 0x7ec0de4ab982ba 0x251e4a387189577 0xdd41b84abd85f2) (w 0x255e4ab82f8957f 0x234c2b64ac1834a 0x253c0d447178e2e 0x2a8c0d248d3895a))) (q (q (w 0x25464a881a49547 0x15c2561c06f00d5 0xe7c1df4ac588aa 0x2b261c48a9c958f) (w 0x19d2384c7090791 0x1cd438c4925924a 0x1ba638086e88e33 0x2b2e25d802d097d)) (q (w 0xefa566c38106ad 0x1ba417e4acf842e 0x15bc46c81a695a3 0x2b56495856e95a7) (w 0xc4a56bc0f50349 0x3141874ad984d2 0x2b7612885b095b7 0x16bc2d8802f07d5))))) (q (q (q (q (w 0x105c29b8510805f 0x2b8613385c295bf 0x15aa571c1530a09 0xf22572c4af12c6) (w 0x1a7c36c47078e0e 0x81452f43c98792 0x1b663ab86488d3f 0x1c72391c7350e45)) (q (w 0x3d417c471d917e 0x1784034841e917f 0x23341d84ae78bc6 0x161424d858695d3) (w 0x2bb61c4836e95d7 0x2bbe0e0805f0389 0x69a578c327127d 0xac1864af3810a))) (q (q (w 0xccc32d4af5861e 0x26de05f89b695ef 0x18ca16ac22f05a9 0x168c31a46338b46) (w 0x164e11885928c6b 0xa2a169c22f05a5 0x8ac12d428b845a 0xb5e11782d684b7)) (q (w 0xb42318c5a30c61 0x16842fe42d1845e 0x170e2cf85c28bfb 0x17fa2e2c59f0b89) (w 0x8bc4dc45ff8b42 0x269631f89a49373 0x283a2a0c5a30a81 0x8b44f84a0f8462)))) (q (q (q (w 0x28461188a1093e3 0x164250dc5a31435 0x157c34f45918462 0x9de11382768d3f) (w 0x16ea20ac3c30829 0x166c31345bb8b2e 0x17ce2cc85f28c4f 0xf8a125c2250495)) (q (w 0x8a42c743c18782 0xf8e07e847a8453 0x293a23dc66314ed 0x27dc50c458f812e) (w 0x25a61dc896893ef 0x2ad250cc549152d 0xf0c5454a778786 0x25ee11b897a9517))) (q (q (w 0x234dc69b0001 0x1a5c000469d8d3a 0x634c80008d2f 0x8ca34cc6c90465) (w 0x1b3411946c98d96 0x8ce36782328d97 0x1ad235cc7670d71 0x1cd435d46b58e6a)) (q (w 0x1abe38086ae8d77 0x1b4a366c75f0e71 0x1d8434b46cf8ebe 0x1b263b086c88d2f) (w 0x1b2a000c7510001 0x1ca435946cb8ea2 0x1a6e394869a8d67 0x1b7a369c7290e0d)))))) (q (q (q (q (q (w 0x1bd434e46df8dea 0x8ae115800e8d3b 0x3a11cc239001d 0x88c00742318462) (w 0x8b6116800e8447 0x3a117c22f001d 0x1fbc0074237846e 0x1c063e7800e8deb)) (q (w 0x3a383c7ff001d 0x1ecc0074729900a 0x1ce6404800e8e6b 0x3a3a8c801001d) (w 0x1c123400f8eea 0x2e0058246800f 0x8a2006c00d048d 0x164a114c595078a))) (q (q (w 0x10e42fe42478b3a 0x164e31f8968878b 0xd5a3afc1db154d 0x52c56647618dda) (w 0x2c003822e8ecf 0x1ece0a98a808eeb 0x69a3e7c37b0761 0x255425647ef8e3e)) (q (w 0x1d8435f47ff8c9a 0x20060a28ad68ec3 0x2016088810b0461 0x66c05d82ed01b5) (w 0x1cf2404c1c1032e 0x83c2c2473d8d3a 0x193a4b4c54d08c2 0x5f2466c3b5119a)))) (q (q (q (w 0x5145404a97800a 0x238e16288e2954f 0x140a55ac10d0459 0x1c8c2814acd9262) (w 0x3a43ff4af98e96 0x2bee31b86908fff 0x19ca57ec71f0a05 0x2b361c0814b159a)) (q (w 0x19cc3b386150a05 0x1c4e38983b495ff 0x2b020d1c94f0345 0x249c3394b01858e) (w 0x79431085270706 0x2c0e14e85fe924f 0x234a3ffc3230ffd 0x2c1626a80e703a6))) (q (q (w 0x12b2583c7470c2d 0x282c3264b0981ce 0x254c37f87530762 0x18fc3484b0b8e36) (w 0x17cc3698740961b 0x1cf639e8228961f 0x274e54a852713a5 0x25aa54ac0910389)) (q (w 0x19324b5c3df010a 0x2a02588c2f90c2a 0x7fc48b4b1383a6 0x2c5e2138a76962b) (w 0x1b42566c5271599 0xefa2f7c5f10bde 0x259433845f186ea 0xc5c30f865a8da3))))) (q (q (q (q (w 0x52c57f4b198ce6 0x149c2814aff8a4e 0xbbc3194b1b828a 0x2c7e3a48720963b) (w 0x2c861c483311539 0x1a1a591c0290989 0x29c258ec681163a 0x11142b54b2583d2)) (q (w 0x253439684ab164f 0x12aa594c721133e 0x110c224856b12c6 0x2ca62398b290a02) (w 0x2cae2b28103097d 0x2cb62a8855307ad 0x29b658e849b14d9 0x2cbe19381ef0761))) (q (q (w 0x130c25d80c50909 0x2cce33486909663 0x1a4259ac3e50b69 0x2cde31e86670ac2) (w 0x1a4259cc3970015 0x2cf631e8b3b8cce 0x244633989110ad9 0x247e1d8891f0ad9)) (q (w 0x92a59fc41d0a2d 0xfec2d84b418dae 0xdec5924b438b6e 0x18f41f484c2964b) (w 0x2d1e17082d2968b 0x6925a4c37306e2 0x1bdc1da4b4b8dca 0xa240b18370969b)))) (q (q (q (w 0x145c0648482969f 0x14dc20b8adf16a3 0xc3a56fc55b07a2 0xa042ff4b53818e) (w 0x4fa529c5e914a6 0x64e1df813d0326 0x2d561c3828106e1 0x2d5e1e683f71661)) (q (w 0xf3431e83e51661 0x2d6e236861a96b3 0x3725aec4210a2d 0x2d7e09e813f0176) (w 0x2d86333856315f5 0x14fe2a1853f07ad 0x17842f4843d1605 0x1b2c36d82769607))) (q (q (w 0xc4c16f82d48d97 0x2d8e12c86db862a 0xc5c1da4b658222 0x139c26e83d696cf) (w 0x2da608b8b4489bb 0xba5b5c66715f5 0xf5a5b6c5af07f2 0x22e25b7c4f909e2)) (q (w 0x144245cc49b086e 0x27043434b5196a2 0x17d41eb4b718bee 0x2dd61a2865c96e7) (w 0xeca5bbc37d0761 0xb141884b7986fa 0x18ac19686588623 0x17dc1c9868696f7)))))))) (q (q (q (q (q (q (q (w 0x2dfe36a824a96fb 0xdb41b880c705a5 0xf342008a409703 0x2b7e3338ade9707) (w 0x43c5c2c2cf0629 0x2e261778634970f 0x19842fb83a30d0d 0x2e363308afa9717)) (q (w 0x18dc2df83370cb9 0x170c11e8634971f 0x2e4e33086909723 0x6925cac02d14dd) (w 0xe0457f4b9781ca 0x2d462498b5095ff 0x29dc38583c70781 0x6c02980b70d3a))) (q (q (w 0x12b425585010a06 0x14e316865a8037 0x2de4b6870d0829 0xdba1e0c5f70d05) (w 0x9ac01f470b8186 0x2e6e29f85169733 0x1884324860d0cdd 0xf5c2fa8b1c973b)) (q (w 0x11cc00d4b9f8cc2 0x25944658b9c8037 0x2e762b5872d0e5e 0x19223abc7570ad9) (w 0x183c308866f0eaa 0xbe23aac621173a 0x3d40d44b9d8c2a 0x2e8e19983be9743)))) (q (q (q (w 0x1cda5d2c5b90b69 0x24a400d4ba7918e 0x6e2b6872b12a6 0x195a3f7c7ef0a05) (w 0x133c2b84ba98b7a 0x28e051803e9757 0x121223ec47d0a29 0x98c2da4bad8926)) (q (w 0x1b6636c8570975f 0x19725d8c7190e95 0x18dc2df8bb3868e 0x2ede1e885fc976b) (w 0x12aa5dcc4730959 0x188449f44ab88e6 0x39c23988d2927f 0x2ef608581c09777))) (q (q (w 0x196a5cfc939173d 0x18ac3424bbf8c56 0x2f0e25083d69783 0x161c2c284f31271) (w 0x2f1e2fa8680978b 0x1c525e4c0e51525 0x3a44ea4b07960e 0x2f3616389949797)) (q (w 0x196c1df84a11711 0x15b4350872c979f 0x2f4624e86348d43 0x18ec3484bd38cb2) (w 0x2f5e08081c497ab 0x140a5ecc43500f5 0x18ec32e4bdb8296 0xac062822a97bb))))) (q (q (q (q (w 0x2f865d3857097bf 0x24f25f1c28306e1 0x1394261493d86f6 0x2f9e2398ab297cb) (w 0x20825f4c6051025 0xa141b94beb864e 0x148c4908b7897db 0x2fc63998a7297df)) (q (w 0xdca492c92516f1 0x53c34e4bf38512 0x27ec5bc4bf5829a 0x15241eb49fb86fa) (w 0x14945924bf78a9a 0x2fe60b8851a964b 0xdca5fdc1cf0765 0x1fa25fec37105c2))) (q (q (w 0x2ffe40d800d0016 0x15c4073808511b5 0x30062928ab291b7 0x204a5ffc00717fd) (w 0x2fa440f4c03810a 0x2ca62918b2897d3 0xdc2602c605103d 0x504603c669050a)) (q (w 0x1cac4a984aa9813 0x3036291856b1817 0x303e558825b0565 0x235a608c2e10d09) (w 0x126c518496392c6 0x284e3358a129463 0x26a2609c6650d0d 0xdf449f49a981ce)))) (q (q (q (w 0x56c0fc81c2982b 0x24ac2804c178abe 0x10cc20f492b8ada 0x1a2c60cc5e90bc6) (w 0x206e40d8bfe9837 0xe5c5ffc33b077d 0x307e1cb83be983b 0x8e056826b0045)) (q (w 0x30860cd80bd033d 0xdb212dc26704b5 0x1ea133c371018e 0x308e0cb8199054a) (w 0x309639589531771 0x309e19d83411035 0x16da614c145034d 0x79c3d74c2b848e))) (q (q (w 0x198c29e8514985b 0x29045c88a4a985f 0x185c4eb82fa9483 0x195c32e861f062e) (w 0x16e412489ee9723 0x14524f7c5af0b6e 0xf5c210849b0cce 0x30c617083aa8843)) (q (w 0x130a4a2c9450769 0x44c49b4c33975a 0x30de061822e986b 0x28ba4cdc10d1335) (w 0xa0c5a44c3988fe 0x146c53f84209877 0x30f612a83128843 0x30fe116822b0565)))))) (q (q (q (q (q (w 0xbda4a2c31d1289 0x7bc3cf4c41858e 0x311608981c49887 0x311e1bd81e50765) (w 0x7024f6c16f13d9 0xdcc4134c49821a 0x16d2625c2c5058e 0x4343c94c4d880a)) (q (w 0x5bc0e14c4f8f3a 0x30ce61984c498a3 0x227a629c2c70c35 0xfec2614c55937e) (w 0x5ec17b4c57880a 0x19f45c44c598dee 0x9c01485b698b7 0x12fc1f2842098bb))) (q (q (w 0x42c3fa4421898a 0x125424147f58222 0x2408e4c5f8a2e 0x317c28d4c618006) (w 0xc340888c368a37 0x3fc49b4c5f8626 0x17ee2fd868698c7 0x70a632c2e105a9)) (q (w 0x10cc2f44c6782b2 0x3d425644338bc6 0x1f540ed877a98d3 0x50c3dd4c6b9082) (w 0x1f22636c8270fae 0x31be41a87e30286 0x1a638c5310ad9 0x1dd2639c2b9056a)))) (q (q (q (w 0x1faa63ac2b9056a 0x31de417800b000e 0x31e60b8866b06e5 0x3fc63dc0990389) (w 0x31fe0b5898098fb 0x31da640c4cf1565 0x5b41b84c77801a 0x142e2858a489907)) (q (w 0x1f7c003800b0e01 0x18ca524c7df001a 0x1a1c642c6830942 0x2c00687ec990f) (w 0x1fb2644c843000e 0x1a341b74c8b8132 0x25c6454c8d838e 0x1d5e3ab864c9917))) (q (q (w 0x323e0b4816d0fd9 0x306a648cb4307d5 0x11cc5664c939422 0x325e173836c992b) (w 0x17dc3308c8516f9 0xf642db4c858726 0x32062398c809933 0x18ca64dc3931701)) (q (w 0xdc09b4a219442 0x327e0638314993b 0x3286159827d13e5 0x9f4651c5f70bc5) (w 0xa7c1b84ca58cc2 0xb7c64b4ca784f2 0x18c65108630992f 0x288622c845f10c9))))) (q (q (q (q (w 0x32a629185250f99 0x1212655c99f1345 0x2eb426183ed079a 0x220c26c879e995b) (w 0x32c612986da995f 0x32ce41685250f6d 0x3a624c1571891 0x32d604c8095012e)) (q (w 0x44c65bc099038d 0x190412983149973 0x32f63348c189977 0x45404680911315) (w 0x30ce0148c328123 0x32a43df85311109 0x219c22c878a9953 0x1c5e38b8bb8997f))) (q (q (w 0xaca660c385077d 0x17f21b4c69106d2 0x1a0c1428cc3887a 0x33161758c970d0a) (w 0x32f2663c26b0269 0x325c1df4cbd850a 0x17a2664c68d070a 0x167c0174ccb850a)) (q (w 0x333e2ce8ccd879e 0x1562668c43b0b09 0x1d0a669c3cb079a 0x254c4e247439952) (w 0x330e6618684938b 0x335e1758cd58d06 0xe143328cc5077d 0x12fc5658118998b)))) (q (q (q (w 0x118423183d699b3 0x196c2028ae099b7 0x2b8432e4cdd8cb2 0x337431a849d079a) (w 0x10740b28516893b 0x11a41e5846a99bf 0x28fc032836e88d3 0x11ae34682e505de)) (q (w 0x4da670c4570add 0x15745f24ce38076 0x18ac1c7868297cb 0x52c4ef4ce58cca) (w 0x59c335851493bf 0x33a62df85b099cf 0x107a3ffc4d50ffd 0x16f41eb4ceb87a2))) (q (q (w 0x33be199830c99db 0x33c641084d50f29 0x1712679c47317b5 0xccc5ee4cf58802) (w 0x133c26a87a099ef 0x1eac268889099f3 0x13643ce4cfb99f2 0x327c5de4cfd90d6)) (q (w 0x10045e14c9f8216 0x157c2c38a5f0b06 0xf341e884669787 0x3406239850699ff) (w 0x33ee67d8cfd10e5 0x340e3cd84d110ad 0x19c2682c2e50619 0x199c1234d078e8a))))))) (q (q (q (q (q (q (w 0x10642894d098d22 0x125c24245378a6e 0xc3406182d4892f 0x100c01f4d0b8626) (w 0xf5c20185869a1b 0x16421f807a9a1f 0x34460cc819f0d0e 0x1a2c68583610619)) (q (w 0x2ee45d8861c86c3 0x43461f4bb188e6 0x2e5e0e58b969a27 0x197268ac345159d) (w 0xfee31c84bb07f6 0x32360b482cd1919 0x12b425783df1359 0x34660b4822a9a2f))) (q (q (w 0xf542cf84fb0cad 0x1c3a68dc3cf0b46 0x7c43ee46df8dbe 0x1f2387c8f70ee6) (w 0xb0440d48f780ba 0x14ec4854d1d857e 0x348651c85869a3f 0xbca691c0d7027d)) (q (w 0x19cc06782c50c3e 0x1bb44b2818306ae 0x24ca067c3810d72 0x28c2499c37b03d2) (w 0xf4427d4a3189c2 0x16745074d258796 0x28462ce8a10941f 0xf122c8c59d0b21)))) (q (q (q (w 0x128462d43c58546 0x142e064850a98b7 0x2b825ecc05d17b1 0x18ec5bd4ae18b3e) (w 0x2d563348b5496f7 0x23ea3fac1150fe9 0xcc461348fb8aca 0x1c3e3878c6a984f)) (q (w 0x33f260ec2091839 0x159458a4c6b99f2 0x2d3e3348b4e962b 0x2ae25bec66116f9) (w 0x15944cd4ab98ac6 0x1dd600687749337 0x31fa57bc63b15ed 0x156c29b4c7f8ac6))) (q (q (w 0x32ee08b8cba8a6f 0x2dc25abc3ff16ad 0x72c5534b718cc2 0x32161208c84954f) (w 0x2d921fdc4e707f5 0xf0c05b4b65800a 0x294e3348a52816f 0x2f0a662c2411989)) (q (w 0x26fc66e4bc38b3e 0x17be2cc85ee99bb 0x30ea5b2c63f16c9 0x157451e4c3b8012) (w 0x10862b08420947b 0x22e00086ad0115 0x31da356c5ab13c5 0x94591482f905e))))) (q (q (q (q (w 0x27164e284aa9647 0x2f9a531c55f14c5 0x14525f3c5250296 0xc54b4c778a3a) (w 0x21a422c878c952f 0x1dc422c87ba99f3 0x349e217841e99fb 0x2b9a694c2e1061d)) (q (w 0x1674695c3d30b42 0x34be0ab8bbc9a5b 0x34c631d825519b9 0xc4c18680c318c9) (w 0x18ec698831298cb 0x34d60f187b89a67 0x171269bc5dd048d 0x288a69cc5b11686))) (q (q (w 0x2d4c5de4a238abe 0x25c6334b538216 0x125423385809a77 0x70269ec3cd07a2) (w 0x9446854d3f8202 0x2b1e0fb8ac69a83 0x307a6a1c2631a15 0x94c1154d4583ee)) (q (w 0x44461f4d4798be 0x116c42d4d498216 0xb54185445b8f06 0x23e604a88f89a97) (w 0x274261ec63f1879 0x10cc2ff4d4d8702 0x33cc4844d4f8bc6 0x3461f4d518a3a)))) (q (q (q (w 0xae4639800b1aa7 0x3439c4d55856a 0x355e44f80070016 0x16da6acc1110db5) (w 0x356e1238c919922 0x357643b8bb910d5 0x5da6afc4110a0d 0x24c43394d618182)) (q (w 0x17c04d49319636 0x33de5e98cf69ac7 0x228a6b2c54d1471 0x24d26b3c89f0c42) (w 0x2c00687390c42 0x8c26b3cd67000e 0x1674003800b001a 0x35ae12a8d389ad3))) (q (q (w 0x8aa6b6c2c90ee9 0x35c60058d6f801a 0x220a6b9c6211169 0x26f26bac7cb0a4e) (w 0x19c0bb4d778556 0x278a6bcc26706e2 0x117c2b74d7b84ae 0xdc41c88d6c9afb)) (q (w 0x24c1594d7f86e6 0x360e33286829b03 0x335a6c2c6690bc5 0x360a66bc68b0482) (w 0xfe451a4d878c62 0x2ee2262c4bf098a 0xe4c5244d8989aa 0x330c6c14d8b85ce)))))) (q (q (q (q (q (w 0x363664b8b809987 0x18ca661c6651985 0x330c3328d87176e 0xc4a5dbccc305d6) (w 0x1972661c027004a 0x46a6c3c40107fe 0x18d26c7c4e309ee 0x94c1594d918592)) (q (w 0x3656060830e9b27 0xb3c1b6836b0d16 0x353c15185e29b2f 0x366e1368d389b33) (w 0x18fc6cec2550619 0x31de2368c769b3f 0xc3c18982511ad9 0x1d144e84da18c7e))) (q (q (w 0x368e15c8a488e8b 0x16fc54f8bd10cb9 0x64a6d2c3430c6e 0x369e10b858304d6) (w 0x32426d4c1151879 0x341c30c4dab84aa 0x325c1348d689a0f 0xcb419b8d689b5b)) (q (w 0x19941c7836e9b5f 0x12a40898c4e9b63 0x36ce302879a989f 0x1e8c005800d0f25) (w 0x1a123c9c7a3000e 0x1c3a84db58cc6 0x1d4644b800d0016 0x1a3c19a824d0625)))) (q (q (q (w 0x36e613c82669b6f 0x36ee00680070459 0x3400580070fe5 0xb2c1864dbd90be) (w 0x37060a187be9b7f 0xdb26e1c1a711ea 0x2dbc32f4dc58cca 0x37060a98dc08cbf)) (q (w 0x360a6e2c38b1b89 0x3943ce4dc78716 0x1c49b479d81ea 0x3a6e4c00b001a) (w 0x1dba6e5c73503ce 0x209a6e6c1e703c6 0x219a6e7c8330c12 0x216a6e8c8af0c12))) (q (q (w 0x1eba6e9c88d0c12 0x21626eac14b02a6 0x5143db4dd78c12 0x1f4c07388289bb3) (w 0x39c40a4ddb8f2e 0x1e0a3cec79d0f2a 0x3a40ac1d303ae 0x13642b54ddd8016)) (q (w 0x37264448dc89bbf 0x2c00680070e0d 0xe641df4de1912a 0xbee07a82fa9bc7) (w 0x328a6f2c143172d 0x940e04ca38502 0xc740ea83b09bcf 0x10fe21f85fe9bd3))))) (q (q (q (q (w 0x2c6a6cec68f1b39 0x1e42aa4deb8e3e 0x314a6f6c199032a 0x2f0c32e4c5388e6) (w 0x7fc5e1c4f70cb6 0x29401f4def8d16 0x167c32b40a58806 0x149c4984df18b46)) (q (w 0xd1c6de49318706 0x7fc4874df3867e 0x157c10281c2921f 0x17ce3a085f29beb) (w 0x2b12294c5290da5 0x14b4294474189ae 0x96408283128a53 0x6600c824a958b))) (q (q (w 0x26026cdcd9b0b61 0x2540e1498182ae 0x37e66df8d0a9bef 0x32426fdc5230add) (w 0x56452e4c5d98ba 0x215c302887094bb 0x37fe27b865a9bfb 0x1622674c24f19d1)) (q (w 0x336a700c4c70a3a 0x15262c385830a92 0x1462701c9691542 0x1bdc1d94e058282) (w 0x3e40ab81bc9c0f 0x382e12482fc9c13 0x26526fdc45f1bf5 0x3512706c24901be)))) (q (q (q (w 0x336c2c34e0f867a 0x384e07886929c23 0x2c400983f30e05 0x19cc21680450922) (w 0x69c0d2856d0ade 0x1ccc3b181850306 0x1bc437586bb0d4e 0xe040a1853106ae)) (q (w 0x2c621c8aa0808b 0x189a1f9c52517b5 0x1b3c34c442d8912 0xbce06b82f28913) (w 0x1452248c61f16b5 0x1bdc1d746278ab6 0x1622367c3570dd6 0x13bc66d4b5b99b6))) (q (q (w 0x265a70ac5830b0a 0x311c70bc6f70dd6 0x385e70b83b29c33 0x265a70dc33b159d) (w 0x384a70ec6bf0dda 0x23744fa4e1381d6 0x387e19e83be91bb 0x13b2710c4ed0b0d)) (q (w 0x388e2c285870a9a 0x1872712c905075d 0x1f62216c619085a 0x2c45364e278f3a) (w 0x198c29c85850b06 0x38a649c85828163 0x179a715c3451bfd 0x1272716c2970546))))))))) (q (q (q (q (q (q (q (q (w 0x1a0a66eccdd05ca 0x1872717c2eb05ce 0x101432d4e318b1a 0x18ec5bd862b0b86) (w 0x18fc1388adc96f7 0x38ce01d813a95bb 0x38d617082e70619 0x2e4a71bc6671619)) (q (w 0x13b42c14e398c76 0x385610a8e149c77 0x229271ec0631c59 0xec2303c8f30c0e) (w 0x182442348f3863e 0xa7c1d54e3f9076 0x390e23986949c83 0x391645b85231105))) (q (q (w 0x186a723c45910cd 0x2144334e4988e6 0x23a634788e89c97 0x1c005822b0629) (w 0x39363478d6d001a 0x391a5f8cbf10df9 0x391e2b6856f099e 0x600086b702a9)) (q (w 0x556153829d06e1 0x146235bc8bb034d 0xc6c1da4e4f8906 0x3d44ab8ad69ca3) (w 0x32ae65586be9ca7 0x1eea2fcc5f90bcd 0xa146c04e558706 0x1ebc2b187be9b03)))) (q (q (q (w 0x133422a8a9a9caf 0x1a8c70543db87b6 0x133c2b64e0b8d82 0x15b4267878a9cb3) (w 0x18044324e479c8e 0x33f45d546018c12 0x33e45d54cfd8f96 0x391c67e8531116e)) (q (w 0x391e0a289a299fb 0x1e2272dc409007d 0x3976510877d08ae 0x2a532c29714c9) (w 0x1a34532446b88d6 0x397e30287c894cb 0x217c017860b1129 0x39862ce83cf0b3e))) (q (q (w 0x261a731c605111d 0x16fc2da49878d1a 0x126c20284fa9ccb 0x1e5224dc65b0cb2) (w 0x1e625f5c9f917d6 0x1e424fcc9f9145a 0x28b6254879d01d2 0x36ea57ac68f15e9)) (q (w 0x1d1c7244dbb8016 0x168c2d08d829ccf 0x18ac19f865a9b07 0x37c2735c68f1cd3) (w 0x2c0bb4e6d8d1e 0xf645d24e6f801a 0xcd41958e4c974b 0x2e82738c68f061e))))) (q (q (q (q (w 0x10742f34e73929e 0x39de115830c9ceb 0x252a73cc0070016 0x1a341e983d50aae) (w 0x155e3468b8087a7 0x39ee05e84a501b9 0x55273ec4a5136d 0xe0c45a41558d1a)) (q (w 0x17c0bb4e7f8f92 0x1f240a288809d03 0x1dd46dd83729d07 0x36ec73783729d0b) (w 0x14ac3844e878d1a 0x39c2295c69d0a5e 0x1d64629452f9ada 0xc7c48f4759932e))) (q (q (w 0x52c3dd491f899e 0x165c3244e7190b2 0x2b4438d45978b36 0x2b4613f83708c93) (w 0x5da744c0770335 0x178a745c003000a 0x55634681550502 0x36c60058d6d1b61)) (q (w 0x652743c7751d0d 0x1a341c883710536 0x1a341c88ad08537 0x1c0068ddc95a3) (w 0xe3c1c98e849bbb 0xb943ba4e8d8d1a 0xc002817e9d1f 0x3a4e03c81969d23)))) (q (q (q (w 0x65a744c3a31d11 0x35c09a4e9581b2 0x1a342a985fa9d2f 0x1dd473c45fb8746) (w 0x5843f94e798d1e 0x8bc73b4e9982ca 0x14bc19a8da09cef 0x387670e88009d37)) (q (w 0x196a74ec58b1931 0x9942d84d919b22 0x216274fc68f04e2 0x1fca750c7d70ac6) (w 0x1a3c62e4ea381fe 0x30663468c189d4b 0x3a9e3e88563102d 0x3aa60f481f10ee1))) (q (q (w 0x65a755cd691831 0xe346de4ead9172 0x2c7554eaf8f76 0x219a755c5631b76) (w 0x1cd2758c813063e 0x3ace0058007001a 0x3ad61d183a1105d 0x13c627880d90271)) (q (w 0x2c003800d0e51 0x3ae60f487ba9d6f 0x3aee16384730c39 0x3af6375876313a1) (w 0x3afe1d382a5032d 0x328a4a0c9410e99 0x131c09c4ca38d1a 0x3b0e23685189d83)))))) (q (q (q (q (q (w 0x6aa64cc2491931 0x1a1a762c74d0d8e 0x7443dc4ec78a12 0x3b2e14b8dba9d93) (w 0x18ca766c2a3190d 0x50c0d34ecf81b2 0xe741cc8d689da3 0x14943728c289da7)) (q (w 0x7440ed87709dab 0x9041cc8cd49daf 0x3b6e1c28bfe9db3 0x39e25ffc39917fd) (w 0x30b43b94e79801a 0x181441a4c2d9dae 0x3b7e0e88aa89dbb 0x1ca2770c381132d))) (q (q (w 0x398c42d4ee38c0a 0x1c1c30187289dcb 0x30646958dba9dcf 0x1f02695cd690d1a) (w 0x107411a4ee9839a 0xdbc4c381769dd7 0x236646c8dc29ddb 0x1a1267bc26d19ed)) (q (w 0x7bc4244eef8936 0x75c3cc4ef18f52 0x7bc3c84ef383ba 0x1c3fc4ef583ba) (w 0x1e3a77bc00d0016 0x1eba77cc1d703a2 0x3be677c879103c6 0x219a75bc89b1d6d)))) (q (q (q (w 0x3bda77dc79b09b2 0xcb45df4ef790f6 0x3bfe6dd8dc49dfb 0x3772780c3d90b69) (w 0x7b43b84f038f0a 0x21a26e6cdcd0f1e 0x136445b4f058a46 0x15846574f078f5a)) (q (w 0x2a02657c56919f6 0x21a2784c79b18da 0x1f22785c7bb0a62 0x21d2786c8b50a62) (w 0x3ada787c7ad09a2 0x8f467b4f11857e 0x368466e4cf7865e 0x76c0f6879099bb))) (q (q (w 0x1dcc0eb876e9b43 0x181475b4da19b42 0x1f2278acdbd1e27 0xdc20f1c7a903c6) (w 0x128c06d4f1782b6 0x231278cc1950336 0x1dd253ec52314fa 0x29f442c4f1b98aa)) (q (w 0x253c4624a7d904e 0x28445994f1d9772 0x3c8631f8b329e3f 0x8f44f18a111a81) (w 0x21a477d8a7c9423 0x20e40a9888494fb 0x43c08b82309e47 0x2ce61cd8b389e4b))))) (q (q (q (q (w 0x227445b80450f95 0x215641b8855100e 0x350611e863f1a81 0x35be00580071add) (w 0x18c41e0c39d0781 0x3c9e330839d0bee 0x29ba659ccb31055 0x377225bc02d096e)) (q (w 0x76c76b8785183a 0x1edc0a2882a94df 0x2a0a6e1c1a71b86 0x74442a4a8381f6) (w 0x23143df48558f96 0x9b42d84ddd9552 0x3aca76bc63f04a2 0x13444384eb38f86))) (q (q (w 0x13443de4f298f52 0x2346284f2b8f1e 0x3cb60888a9498a3 0x24604881150389) (w 0x292797c1590381 0xaa421f40a5803e 0x39ee1788e7a887f 0x313a677c63b19dd)) (q (w 0xbd45164c4f8206 0x2b460b18ad0945b 0x3ad2788c2c11e21 0x19841e04eb5872a) (w 0x243e2af890e8783 0x382266bc2e719ad 0x168c2354e0983e6 0x3c9e1208f2688d7)))) (q (q (q (w 0x314252ec1f514b9 0x8f46d24c518ac6 0x369e1a08da69b4b 0x2e0a048c5650121) (w 0x124c69e4b83879e 0x16662cc8b0e9a7b 0x1082587c2071c05 0x74402244218c7a)) (q (w 0x12764df849c808b 0x245a058c55b0161 0x81453149178aca 0x23e62af88f894c7) (w 0x2e0a393c63f0e4d 0x74476a4b8387fe 0x33de31d8cf69c07 0x178c1b685a10ee9))) (q (q (w 0xf445ae49bd937a 0x2d764e78483092a 0x22cc4388d731489 0xa746dd4ed58f52) (w 0x3bfe3ba8efe853b 0x2e4a798c14b1801 0x7b43cb4f338c7e 0xca46f14f358ef2)) (q (w 0x3cde35483569bc7 0x160279cc60b10b5 0x11ec2a0863319fe 0x39c5544f3b8a72) (w 0x3cfe52e89369e7b 0xc0e345830306d9 0x119c2c38aeb09f9 0x74c3cf44fd94c2))))))) (q (q (q (q (q (q (w 0x1dc2575c7db0f02 0x7346144f4183a6 0x2ab655687909e87 0x3d163f181cb0f91) (w 0x161a7a3c1cb1551 0x72c7a04f499542 0x8ac6774f41955a 0x3c6c003800b001a)) (q (w 0x26fc321838519ee 0x3d2e14f83330c76 0x347a6c22b1921 0x35a47a7c0070016) (w 0x3d4e29c85849ea3 0x68a79ccf391115 0x18fc30341a3828a 0x22cc30188a89eab))) (q (q (w 0x3d5e167822e9153 0x181c6b5c63f1ad5 0x26f27acc2b9048e 0x20b24dec669050a) (w 0x21927adc829099e 0x3d7643088a70c16 0x20b441584cf1761 0x23644b84f5f9052)) (q (w 0x1d0c0e48e5d0ade 0x3d86302885a91b3 0x23667af88d91dc9 0x236444888550fc9) (w 0x6bc162811b153a 0xc346618dbf01be 0xad41de8d69187a 0x17744d3807f014e)))) (q (q (q (w 0x1a4469c86670b16 0x3d7431f8f2104aa 0x1ea2053c2b91eb2 0x1e9242ac87109aa) (w 0x26f2437c86f09aa 0x25ac43248d9856a 0x1ea463787e301ce 0x218445388710f12)) (q (w 0x21bc301885492d7 0x181c46c88a912d6 0x84415c81c913c6 0x29c10c8205042e) (w 0x23661238d6a90ab 0x330c4b5c0c30235 0x269c1de8c3d061a 0x1a4412a8d6b0bba))) (q (q (w 0x81442a863f11b2 0x29e15c80a7042e 0x9543488e3506c1 0x29c1dd8f5d0c7e) (w 0x1f8c79e87c8814f 0x182c43443618f52 0x164c19483be8777 0xae46b5859d1ad2)) (q (w 0x3ba43ee4855856a 0x3d724decc2d0f06 0x29e0538ee990aa 0x34362c38d0d027d) (w 0x20d27acc6670bc5 0x1ea21b0c87106c2 0x72c3e04f459e8a 0x3d8e69e84849ebf))))) (q (q (q (q (w 0x17b4310858d1a0d 0x3d9659986068bdb 0xdfe1ad837f04ed 0x37827b3c23d1a85) (w 0xad46f04f698c06 0x3b5c6b54de18c06 0x3d7479082471ed7 0x3dbe1978d409edb)) (q (w 0x39c455483810ec1 0x25c443488270f76 0xc3406f82c50c0a 0x199c1de8da9187a) (w 0x9544898d6b048e 0x3dbc0e480a70c82 0x23d23b0cf5d1eda 0x342c06787e30d7e))) (q (q (w 0xef4293814b1b52 0x269c440807f0b26 0x35ac12385dd0cce 0x20d43e482551226) (w 0x3dbc3b0889b116a 0x3d7405386411eda 0x50c1ab40cf8392 0x29527b6c3810ec3)) (q (w 0x29562308cdb1472 0x33e7ae80cf10a9 0x3dbe45a860510d1 0x29f67b0860514f9) (w 0x3d8672e81531545 0x20d444788c31102 0x30f406f897114fa 0x72410881f70412)))) (q (q (q (w 0x199c42a83bd057a 0x244c06782471e42 0x3d7405382b91ad6 0x33e1948c1e814f) (w 0x22aa42ac5271a99 0xcbc7b343bb8776 0x1ebc0ef87729157 0x292253ecf41155a)) (q (w 0xafc3c98eb30396 0x3c243eb4aad94fa 0x21c4267888e983f 0x68c6c44d4d9166) (w 0x3c267ad88368347 0x3d066ea8dc10fb5 0x35aa7adcb930c0d 0x2e4c4be82471156))) (q (q (w 0x29e0538f5d0c7e 0xdb27b8c1db14e5 0x36ea7b9c30d0556 0x35b47b94f7584f2) (w 0x3de61168d4e9eef 0x3bd67798ef50fa9 0x32d27bdc1ed0ef5 0x2ef2645cc8b03e2)) (q (w 0x7ec4c14f7d83ea 0x2ade04a8ab69eff 0x3e0618a80cb0db5 0x19941b883931b61) (w 0x3e0c13f8db09f07 0xdbc167822c9b63 0x56c39a4f8386e2 0x3dec3cc4f8582d2)))))) (q (q (q (q (q (w 0x3b2676487d49f0f 0x133c6fe8641097d 0x1fd44c54f89898e 0x81c0ca47f582d6) (w 0x15c430888cc9317 0x7743d74611974e 0x1f5a466cec903d2 0x1452764c83b03ba)) (q (w 0x7743f04f8b8a8a 0xe547c14f8d908a 0x19842f44f8f8cca 0x4e44f481349f23) (w 0x5a40b6873893d3 0x3e560f98d3e9f27 0x28ba718c4731c61 0xc941da4cad995a))) (q (q (w 0x2f8e5f18f82864b 0x209a48ec6211239 0x2b6a418c8310c16 0xb946084adb8196) (w 0x1a861c086a09823 0x1fd6254816f0fe9 0x3e0e0f881ef0edd 0x3e2a7cbc1e90e69)) (q (w 0x79c3bd4f8b8cc6 0xd5a754cea90f72 0x1bf437883b111c6 0x1b6c01289f291c7) (w 0x14001866b0cce 0x34f42414f998d22 0x9c01286da9a7b 0x3e6e0ea879a804f)))) (q (q (q (w 0x3dd615982691ee9 0x1cd2619c0051865 0xa0c1b94f9d83ca 0x11f60b5847c9f3f) (w 0x39dc18a8101069d 0x8e411a822b045e 0x3e8e5c184669f43 0x30e6320810f1871)) (q (w 0x209a7d2c47f1425 0x3e9e3eb87bb1eda 0x138c51c843914d9 0x2b7656e8d409f53) (w 0x2e4a7d5c31713e9 0x28b47134fad8c7a 0x3ebe0f2876e9c4f 0x2e7a54ac1131529))) (q (q (w 0x3ec633384db1296 0x1e6a7d9c103156d 0x7ac3b84fb589aa 0x3ebc3c74fb783c2) (w 0x1e240f587a89f5f 0x3de611b8f789f73 0x3eee11582351a71 0x12f23b2c3830ec9)) (q (w 0x8c47bc4fbd87ce 0x2cfe0b78b3e9ef3 0x2b47dfc2a100f9 0x3f0e0f5800e9f83) (w 0x160a7e2c1ff0b05 0x5b43944fc7840a 0x4744834fc982d2 0x271c1da411d94c6))))) (q (q (q (q (w 0x298e44d83d6920f 0x3727e5c0610385 0x3f3609b813d05d2 0x1b3a7d7cfb71f5d) (w 0x7843db46cf935e 0x27e44084fcf8f2e 0x180430288ac9fa3 0xa401284c29fa7)) (q (w 0x7640e787708987 0x3f5e0a985029fab 0x1f727ecc8c50e3e 0x20566d087a1102a) (w 0x1df26d0cec910b5 0x3b2642d883b03e2 0x3f6e3ed81cf0f7d 0x1ee43cc81cb0fa9))) (q (q (w 0x3f7e0ea878e9fbb 0xed2621cc43107d 0x39445e471d8e3a 0xf342aa4de99bd2) (w 0x7ac3c145558796 0x21fa7c1cf830f42 0x1b945794dd79bae 0x3f4c4314fe188b2)) (q (w 0x37c45254fe38c02 0x29361a18a4c9497 0x22027efc1cf1fbd 0x35a222bc85908ae) (w 0x30747f2c2b50572 0x3fa623185869fcf 0x3fae23182150b0d 0x20ec3eb81d90ef9)))) (q (q (q (w 0x1f040e787dc9fdb 0x692466c8cd1082 0x3f409b49499292 0x3cdc39b4fef81a6) (w 0x3e0c7c388409fe3 0x3fa610c8fe89f0f 0x20ea7f9c2bd1029 0x23bc4244eb99d72)) (q (w 0x3fd65f583b491df 0x3f7c3c881e10f5d 0x39544344fdd9fba 0x3f7e0a28b969cab) (w 0x3fde3dd8b1b0fad 0x272a7d9c5651f65 0x3fe60ad89cb8aca 0x8c27fdc4e50b0d))) (q (q (w 0x93c7324ffd82be 0x3ff60b18ffc9ccb 0x3ffe0b1815f0fe5 0x264a568cad10015) (w 0x2122800c43d0862 0xa1c79250038c0a 0x118c1018586a00b 0x1ebc0f28772a00f)) (q (w 0x3ae675c885aa013 0x402e3e481e9111d 0x403641d89b10fad 0x219a7eacfd52011) (w 0x18244585009944a 0x27fc3b3500f90d2 0x35945ac485590aa 0x3af41ab49ff97ee)))))))) (q (q (q (q (q (q (q (w 0x112c2218ad29d7b 0x69c223856e95a7 0x1c9449486c70e56 0x8b2569cad30a0a) (w 0x190418a8cbb021e 0xc5c16289dc9977 0x277612a8c3d062a 0x39346b68c97061d)) (q (w 0x93456c4e4d8d1a 0x941594ad99c9a 0x39361678309045e 0x14a6c9c0251b25) (w 0x13dc5ba4053867a 0x2f562af8bd4a023 0x1e763ce8e270fa1 0x12c2713c3811329))) (q (q (w 0x24b45ed494f929e 0x1a3c2bd865aa027 0x21642398ff68af7 0x37627fbc85710d2) (w 0x3a126ecc1a5118a 0x2140d44e6f9cde 0x30ce0128c329d0b 0x2d5a64dc6651935)) (q (w 0x199448950158a72 0x27fe29d89fea02f 0xd2280cc2eb0691 0x22ec5bb501b84d2) (w 0x341432d48f591ea 0xb41f54d05865a 0xcdc73284f3187a 0x1adc623501d971e)))) (q (q (q (w 0x158461c46b78286 0x407e0b38d7e9873 0x46a810c2691ecd 0x1c0a811c0030012) (w 0x692247c48f0166 0x2ce07081270166 0x4da070c18d0159 0x2fca0c6c5830316)) (q (w 0x179a381c16d0cd2 0xa9c0cf4bf38872 0x65a153c5ff087e 0xfb221fc06f02b2) (w 0xfb659584bd0c7a 0x854812caa10b11 0x40a60fe81c0a04f 0x17dc716829f1d8d))) (q (q (w 0x40ae5dc883e9d8f 0xdca5c3c641170d 0xc3c816c2cf0182 0x40be347868d059e) (w 0x16da818cd930235 0x3144e750338c7e 0x291281ac66b02e6 0x25566c4862112aa)) (q (w 0x2fb2522c66915f5 0x9548194bed8cd2 0xda61b481c6a06f 0x40e6089810d0fd9) (w 0x40ee347832b061d 0x40f60b481730acd 0x253417e8c990961 0x222a64cc68f0d46))))) (q (q (q (q (w 0x1a3c1ec83df0b6a 0xb1c0a18e52a07f 0x410e4a384aea083 0x196c822c2e70d09) (w 0x411e347868d0c56 0x1a343158e2f0cb5 0x1c7c28350498d1e 0x39f673e8138a097)) (q (w 0x354a218c431083d 0x140a6a9c00b000e 0x41361b7899f0282 0x413e6298b1f17b5) (w 0x20d25d4c6371751 0x1c142995051858e 0x412c40044d389a6 0x3a44084533828a))) (q (q (w 0x141f547058f32 0x2fae5f58fd09003 0x3f461018cdb0b09 0x35466a88b1f18a5) (w 0x38a610190071c51 0x160a829c0dd026d 0x186a82ac54f03f2 0x186e162814115f2)) (q (w 0x36d257cc6391661 0x14f423e4b318a7a 0x3764415447d87ae 0x146ac4db59bba) (w 0x17842178ae69ab3 0x377631d8efc9bb3 0x3bf607281d51289 0x38a282bcc970cb5)))) (q (q (q (w 0x7546f44e298abe 0x416615d8cfe9bd3 0x204c758894305f5 0x416e1248f5d04aa) (w 0x269454688010db5 0x37c07a881304aa 0xfdc2d7480190ae 0xa4473505d805e)) (q (w 0x417e2d683f707d6 0x36f4830c3871701 0x3aba664c68d1992 0x3ffc06c81990536) (w 0x73c66d879b0f76 0x20ec82d8fed03aa 0x16d44d282571992 0x215c42f828520be))) (q (q (w 0x15f42ba855f0fae 0x1a3c2ae8cf520ba 0x279a14dcf5d1fc6 0x9244098ebb058e) (w 0x204a4f3c5b5134a 0x1c5436d87471d76 0xfac2588005005a 0x279c1ec85ad07ee)) (q (w 0x11cc14d88271002 0x1a3c67a905d0b16 0x1f5c42b855b10b2 0xa6e7ae855d0abe) (w 0x1e6c1be8fe71075 0x1b1c3548b1306b2 0x185c566874d0f76 0x54c23988692012)))))) (q (q (q (q (q (w 0x162c4138b9f04ea 0x10bc6ec89930bce 0x2a343be84670872 0xa6c82c824f19b6) (w 0x1a3c3468fe31eba 0x215c2ad885910be 0xa6e2ae855f0fae 0x3a6a1f5c27d1b75)) (q (w 0xbec40945ad81f6 0x1eea400c24904aa 0xe2c1ca883b17f6 0x3ac441d49e786ea) (w 0x2c2626a8b0897f7 0x22fc162839506d9 0x1ba4191895510d2 0x33260738d890e36))) (q (q (w 0x1df467ac2bd1075 0x1fc0d48b0503aa 0x1eec6648813134e 0x362438d86c7154e) (w 0x35fa664c47301ce 0x217c15d8d811ffe 0x330c04d4d7f850a 0x40341ba8317169e)) (q (w 0x20ec6bf8fed121a 0x1f5c347868d1642 0x279c4ec4b2180fe 0x1d1c37b8ff70c3a) (w 0x6ac35f86bd133e 0x1a3459087bb028a 0x216442b84730fae 0x1872590c28500fe)))) (q (q (q (w 0xb147f6883b120e 0xc5415b82b5062e 0x2c8406f8e9b187a 0x269c12a8ea50b16) (w 0x11cc142885f0d1e 0x20ea483c85910ae 0xc5c75887bb1592 0x1ba40d588bf028a)) (q (w 0x11cc30e874d0d8e 0x4022590c81301ea 0x1d1c37b861713ce 0x5040d586bf0d7a) (w 0x2c841628c4b06da 0x239c03f8ea50b16 0xa14664879b08e6 0x204c07a868d10ce))) (q (q (w 0x73c82d49e790ae 0x3abc1c28b219076 0x3d74127829f1b7a 0x386c59087ba969f) (w 0x2d3c1b885571ffe 0x1e6c48389e704ae 0x216434682851992 0x157c3eb88570ab6)) (q (w 0x3d747f1855d10ce 0x3f5c0e48e00920f 0x1c6439181a51772 0x279e23981530d4e) (w 0x9d42c58ea50565 0xbf41ad861d0492 0x279c37386f10e96 0x21640a98473058e))))) (q (q (q (q (w 0x157442b80f50ab6 0x366a590c55f0fae 0x2c844094b4f8d1e 0x241c4138f5d0536) (w 0x38d41348dbc9993 0x1474206868516e2 0x35fe0a98fd70a0e 0x269c19a832b07d5)) (q (w 0x6ac584807f0f36 0x1c9439086c7129a 0x40241628d9d1afe 0x1d2c30b861d0c3e) (w 0x217c347868d13ce 0x157c3eb815310ce 0x215c239858b04aa 0xfae2ad88590aba))) (q (q (w 0x1dd415b809b1941 0xb7c0028009066a 0x30f418a86db0f36 0x2d3c1f580df01ce) (w 0x241c4138cc904aa 0x1a3c14d8fe31eba 0x1f5c2ae885710be 0x1b7c13b429b8abe)) (q (w 0x1542128277882a 0xd5c7eb8507051e 0x1d2c354872306b6 0x1560a9861d0e9a) (w 0x408c1598d930135 0x36bc19c827d056e 0x91c34783151b3a 0x171c02a82c514d2)))) (q (q (q (w 0x11cc3eb858b048e 0x411c4e143eb90ae 0x2c842ba85791bb2 0x27c436d8dbb1026) (w 0xc002802d052e 0x3a942db8c910566 0x1a3c34683eb19d2 0xa6c42c885f0abe)) (q (w 0xfae2ae88270ab6 0xfc421285d1016d 0xd6c75d804d0916 0x31a42588fd70a0e) (w 0x1c8c37687470356 0x1b9c37186a70e32 0x204c07a82c705fa 0x21741f5824904aa))) (q (q (w 0x157c3eb882702a6 0x21642ae885708e6 0x2de43288610ab6 0x36f21f5c1d51501) (w 0xefc1a1833d056a 0x2a9c3dd82110712 0x157442b855b10b2 0x2dc14d855f0fae)) (q (w 0x1744808879a8ba3 0x1e6a36fc29b0d1e 0x131c27b8bb901ce 0x279e4308864920f) (w 0x16d42c582491721 0x16c22d7c68f0b5e 0xbec30b82490b16 0x1c6c38a86e90e8e))))))) (q (q (q (q (q (q (w 0x3d42d783d90962 0xce432b88130c3e 0x157c3eb868f09ee 0x157442b8473062e) (w 0x3f8a17dc55b10b2 0xf346de86351946 0xbac347802f1d3e 0x12c44008f008b5f)) (q (w 0x1d343a586e90e32 0x187c2d7858b0c2e 0x16be42b83170d1e 0x20ec5f6814107d5) (w 0x187436f8801858a 0x162c12386c70e8e 0x241c5b6871b0e2a 0x1e6c07385af0cae))) (q (q (w 0x2164347847305f6 0x1f5c2ae88570ab6 0x279c05b829b0abe 0x11cc583890685f7) (w 0x19645b6861f0b16 0x1a3c4f382fb0cba 0x157442b855b10b2 0xbee14d855f0fae)) (q (w 0x196c2b98bc709d9 0x21822d7c68f0d1a 0x16bc3158dbd0b7e 0x178a36fc85f1946) (w 0x2dc7f1868d050a 0x1a34142843293cf 0x552219c0b71fc6 0x294c2ff841f1402)))) (q (q (q (w 0x1b7c34689e70866 0x2dc17d855b1fc6 0x20020aac8650536 0x39c3638bb10ba2) (w 0x131c483879b0e36 0x1f5c347865b1bfe 0x216405b829b0abe 0x3f8c2ae88570ab6)) (q (w 0x38b2219c1550b16 0x18d46de8ad119d6 0x1c8c7fb8285147e 0x10cc30f86170e96) (w 0x2dc42f855f0d1a 0x21642ae885708e6 0x16fc2c58fe30ab6 0x55417d89e30536))) (q (q (w 0x18ac5be8dbc8867 0x16fc21985af1272 0x3f8c0aa89e30b7a 0xbec05b829b10be) (w 0x10ce1428c9682ab 0x40322e8c1cf0f75 0x1e6c03f80e703aa 0xccc19c89a71076)) (q (w 0x14ca36fc3170fae 0x1eec41d840d039e 0x155c1c883871382 0x3d7423986df1026) (w 0x1a342198dbd0502 0x157442b855b10b2 0x9c405b855f0fae 0x3f8c17d829b02aa))))) (q (q (q (q (w 0x1a342a7893a816f 0xa1451f8b8082ab 0xa6e3468a2b0716 0x1a3c34682b91eed) (w 0x9141c282fb856a 0x10ce10880ce870f 0x20063c780e71d09 0x3044483cd9d1369)) (q (w 0xca43468de30aee 0x21542bd8872936b 0xb841728829077e 0x1ef419482c50592) (w 0x26d443a89070866 0x13fc0d085670652 0xc4c5ca865c8867 0x241e2a68e929053))) (q (q (w 0xdc24dac605016d 0x148c2b649e79d96 0x294e46481a693e3 0x65a050c0a11d59) (w 0x128c06e4a6981a6 0xf341ff905281bb 0x195c80c865c87ff 0x2b4606582d28947)) (q (w 0x24e4583c4f51fd5 0xa5c6c64b219c2a 0x105c4c94b6d8cca 0x14942824b918bea) (w 0x14362868430972b 0x2f1e120862b19a9 0x357a651c1670a31 0x205c409881d08e6)))) (q (q (q (w 0x27d43238c529993 0x1c9437480f518d2 0x11cc3908749129a 0x1324266870899d3) (w 0xefc1348eca99d7 0x134461285709aff 0x2e560a58b94984b 0x31125aed03516b9)) (q (w 0x39c0d14c458132 0x38062708fb08347 0x1e2474dc2bd1091 0x223c0ed81dd1d3f) (w 0x257631f895c9d5b 0x1f3a757c68d161d 0x9547ae4f01839e 0x3ec614286069eef))) (q (q (w 0x181a7f5cd4f0c0d 0x58c3944ff78bc6 0x30f47ae4fff82be 0x9a414f8eb6a01b) (w 0x4066806901185ce 0x2f8c81ac6691fc5 0x406400182b300be 0xc525f1cf770506)) (q (w 0x31d2181c30b0606 0x406644d82c9059e 0x2bcc0a0903506e1 0x40441da86f70d7a) (w 0x1f8c0ec8865062e 0x3dd404987890132 0x226c80682c91eee 0x21245f182cf0e52)))))) (q (q (q (q (q (w 0xa147f14be3a032 0x40441814be397c6 0xc0e7bb8be30616 0x406619583351d6d) (w 0x2f8c4ae8fb10605 0x1ca47e48f9e8607 0x2f8e181810b0222 0x181a7d8c2691d6d)) (q (w 0x239c257864f174a 0x1bec03f89531196 0x13541da89b10dee 0x75445980df10e2) (w 0xb0a5d2c7a90fc6 0xa0c829c2b3011e 0x352465d8ba4a0b7 0xc1418383170566))) (q (q (w 0x2e9265dc3030602 0x943948b870216 0xc1c18b905b1976 0x8f480c8303060a) (w 0xc1e7d883291092 0xc1c19683371d6d 0x3ffc02f8d60860f 0x40446c9836b036a)) (q (w 0xc1444d866b1eea 0x9e412083030602 0x40441b641b5860e 0xc041838279036a) (w 0x17c39441b58606 0xc1618182b31b26 0x73c183c8bd0765 0xa7c6a983851092)))) (q (q (q (w 0x5043f183751136 0x1ca47ff805f0f92 0xdcc182824d04a6 0xc0c81680df17c6) (w 0x1f8c0ec890c860b 0x31d404b87891092 0xacc726807f011e 0xdd418282c90612)) (q (w 0xc0c81680df1136 0xacc02f8e4c860b 0xdb41b888bd8612 0x2192181c303060a) (w 0x181a182c8ad0c12 0x2e961868b8784aa 0xc0e18186690609 0xc1618182851ea9))) (q (q (w 0x35b45f1ced70c0d 0x9e444d8305061a 0xc0c14281b5048e 0x6d61818285170e) (w 0x1ca2181cbd317b9 0x3992087c10f022e 0xc1631d8b8f096e 0x20fa5c3c6091159)) (q (w 0x149c3e34b8f9fb6 0xe1470d48b19162 0x54c41a4bd39cde 0x3bcc4204cbb9102) (w 0x3b5e31d80a69c9b 0x19e42a2847b0439 0x1854256447b8cfe 0x1b04465894d0c9a))))) (q (q (q (q (w 0x13540728e53172e 0x3bce7a58ba28cf3 0x3db26f5cdeb1fbd 0xb1c6f28f4b925e) (w 0xe1e19483869bcb 0x27d27aac6050ef9 0x3a42578947928e 0x28127d8c4d51eeb)) (q (w 0x5ec39986f70ae2 0x11342574a058dce 0x1c2e060870a9fb7 0x1192671c20719c5) (w 0x7e453544659432 0x2b1c4ed8d7e9fbf 0x56c1ca837103ee 0xc7407289b0a05b))) (q (q (w 0x153c1058584a0bb 0x98e13188e6a0bf 0x418e3428a3f0aad 0x3a0278bc3951e2d) (w 0x7545e44e81818e 0x101c51a5065863a 0x349a51ac1350272 0x13d45cf4d2780c6)) (q (w 0xa2464144ef89de 0x3860c380e09907 0x339431585f50cbd 0x253c5d0465f867e) (w 0x18ec1814ce581ea 0xb2415a87748607 0xae4180863b137e 0xb241368302a0cf)))) (q (q (q (w 0x264c7f150698602 0x416e031905b0546 0x170c1e684051b21 0x3646164863b0606) (w 0x419c184906920b5 0x25de4bb84aca0b7 0x364c1238be31d95 0x330c18482c911ce)) (q (w 0xc0431d89bf1eae 0x2df65be8fe297c7 0x270e34689c31bb1 0x1e843ee81d51c99) (w 0x2ec443b4e4d9dea 0x13443b7486b90d6 0x25a41078e3a9deb 0x10d447b4e3b97ee))) (q (q (w 0x23de815883c886b 0x46a5f9c42f17e5 0x27f2815c4dd16de 0x3ca444749fd8ac6) (w 0x25e45998fe2a0cf 0xc2631d8be30612 0x416c4d3826d1b21 0xa0c18082c90606)) (q (w 0xc147ae430397c6 0x26fc184835f1b62 0xc0c5f183010c76 0x212473f83b28607) (w 0x2eb424b865a860b 0x397422d888e8613 0xcdc66e831288b7 0xc0c164863b0eea)))))))))) (q (q (q (q (q (q (q (w 0x26fc19c8d1a892f 0xae43ba49798c76 0xad4164838b1b06 0x35ac3018894975b) (w 0xbec15c81b50b3a 0x22542f6875097c7 0x35a478d8d6b1a9e 0x1a3c3468775101a)) (q (w 0xb240da82b9058a 0xad45f1837506ba 0xa146c245ed975a 0x18642c6889717c7) (w 0x225432687530eda 0x167c2d085b109b2 0x37246ab8d670f26 0xcc419787751ad2))) (q (q (w 0x1a3c2f6831705fe 0x2eb415a82c9058a 0xccc62a849685ff 0xad45d682ff0c86) (w 0x93473c42ff8d1e 0x31541c3c985070e 0x1a34321833319de 0xe1a2c6c2ff0d1e)) (q (w 0xbfc347830d0d1a 0x17b6155902e870f 0x74444d8dfb1e05 0x5d43ef82bd10f6) (w 0x8ac141837302da 0x27443b487330bda 0xdd41c487c30a62 0x91457a868f061a)))) (q (q (q (w 0x228c11f868d130a 0x227c2d185a11b8e 0x1a341c388891ee6 0xe1e2c682ff0d1e) (w 0x1c9c44a86031135 0xdb22c6c59d0b3e 0x1a3415a8dbb0772 0xe1c2c6832f0652)) (q (w 0x278c7fb42ff85fe 0xb941868d9d0556 0x1a34341868f1c5e 0xcbe34686830c62) (w 0x226a1c3c3b91cf1 0xe641c383b98c0a 0xae41c3885f073a 0xcbe197839d0732))) (q (q (w 0x35a41158d391dcd 0x1a3c003800d0016 0x45c23d8566870f 0xc4c0d882bd020a) (w 0xc34608832f1bc6 0x11ee34683290d1e 0x1cdc36381a912e1 0x293c03f8e5d0ade)) (q (w 0xaf40e4847b1cee 0xc4c0d880df1b7e 0x14741728ed91bc6 0xca4347830d1822) (w 0x1b940d4447b8d1a 0x1636527807f1cba 0x11ea2f6c7171101 0x168415c83871eee))))) (q (q (q (q (w 0x18144134387865e 0xe1a301c83508f7 0x1e2a197c32f0546 0x7447f08387857a) (w 0x158c3f285310286 0x355a318c88310ce 0x1da606782b9056a 0x1eac657845911b5)) (q (w 0x72410682090f16 0x21cc31887cb0ed2 0x158c2b087e510ce 0x3f8443346319106) (w 0x1e2c3f281530f57 0x1da40e4820d03ee 0xbfc41b86310a46 0x1eaa3b4c32f116e))) (q (q (w 0x1da43e5814b0a46 0x20dc19788b70c62 0x1eae3c581c905fe 0x7f44398cfb17cd) (w 0x18c43d587e50aca 0xbfc41b87690f96 0x1eae0e4832f116e 0x148c79886151221)) (q (w 0x2b4c43346158702 0x1eac10087df8fca 0x1f2c0a585230392 0xcbc45b86310ed2) (w 0x1f7a3d5c2ff106e 0x1f2c0a588b70a46 0xea23efc2ff106e 0xcc408083bf1a52)))) (q (q (q (w 0x1a3c3ef856519f6 0x18547f847df85fe 0x22dc1c087df18e2 0xbfc41b87cb0296) (w 0x18540f383868c2b 0x18c43b487cb0f56 0xcbc17f8837116e 0x40ec0808c2c870f)) (q (w 0xefc1d482bd05c2 0x3732198c1c90662 0xcc61988615857a 0x72415c80cf1bc1) (w 0xad46b48eb71ad6 0x72415c8331019e 0x18c66b58f688663 0x33c15a8d691d6e))) (q (q (w 0x3f846de40cf8572 0x1da67818a4902a6 0x1da23d5c68f1155 0x3aac3a84769857a) (w 0x15946de86091cc2 0x2034291868f0ed2 0x215a3b4c7ab105e 0x10cc3ec47ab8aca)) (q (w 0xca4084900c8867 0xefc170903a8fbf 0x21ce19481fd0202 0x21cc6ea8c810865) (w 0x10ce1c38c1d0fbe 0x1f346a287b30fcd 0x1cdc363832917ce 0x54c56947b38ada)))))) (q (q (q (q (q (w 0x21d42b287e710d2 0x1ece3d68f070f66 0xca446280df2019 0x25c42b687370d8e) (w 0x54c5698efa8fbf 0xe1c3ef84d90f22 0x1a843de44d98866 0x13642b28d4518d6)) (q (w 0x13662198329070e 0x390a3efcd9d1eb9 0x1db419487df058a 0x1364267856d0e56) (w 0xcc43b484330f66 0x10ce17f832f070e 0x1e340a9875f10d1 0x35141068f070fce))) (q (q (w 0x148c3a180cf183a 0x1da419484ff0866 0x180c17f832f0662 0x293c46c40cf85fe) (w 0x83634782551a0a 0x278c19782ab1fd5 0xc3c61e82e51a66 0xad4347868d0626)) (q (w 0x3f62198c3291dca 0x393a219c4730a46 0x179c2ff83d1087a 0xab403182470ace) (w 0x83402f832f1ad6 0x42409882391a0a 0x3b9415a868d11d2 0x36fc19881b1047a)))) (q (q (q (w 0xca47ae82550d1e 0x28943028d728263 0xe1c67d8e5d0db2 0x180a1c3c5b91dca) (w 0x15c439b86a906b6 0x1ec0ce8e5d0282 0x16f426384fb07a2 0x1a0c1c38af70936)) (q (w 0x9d44d290330bae 0x40c4661802d13e6 0xbfc346811b2046 0x9142c98ee5056a) (w 0xb8c17282c51b7e 0x6c4098821d1b3a 0x1a3c15e81c90662 0xe1e1948f5d04aa))) (q (q (w 0x17c2aa80570339 0x8e419785c5041a 0x12d408b89a51a0a 0x8741c385610972) (w 0x36fc15e82e30262 0x3d7412a8d9d0b26 0x3b9434783310362 0x4c61948245047a)) (q (w 0x4c41df85931eb9 0x39e2098c2450652 0x4c415a833312f2 0xae475b8d690c62) (w 0x39e2106c2b50262 0x33c321833318aa 0xae410685611dee 0x4c477282b50d1e))))) (q (q (q (q (w 0x4c66f88e10819f 0x83619c84f717b9 0xcbe26880e9095d 0xcc65d1838b1de5) (w 0x3b5a1c3c4ed0cb9 0x9346b6443d8d1e 0x12d6189830f056a 0x93417282b51e35)) (q (w 0x10f4189830f1a66 0x12e605383330c86 0x1366432825510c1 0x363c3eb8f6110b5) (w 0x269c6c98859035e 0x1a441238d370cce 0x72420285c32066 0x2e8c26384b70cb2))) (q (q (w 0x31d471a8d0505ca 0x10f44df82bd0572 0x33bc06180df0666 0x12e441384d9014e) (w 0x12e67a58aa8835f 0x3f6226cc2051b1d 0x37c25c455581ce 0x18ec6778313058a)) (q (w 0x38d41df45c38666 0x2dc06743298652 0xbfc4be41af835e 0x2e92318c43d035e) (w 0x26fc59982b5092e 0x10f431880a70666 0x290217fc1af05fe 0x1364184811b07f6)))) (q (q (q (w 0x18b4155866b1b2e 0x35c41c28d770c56 0x934698825304aa 0x12d41028303061a) (w 0x26fc1988923056a 0x29c126c63b0666 0x6be17f80b7035e 0x33bc17fc3030625)) (q (w 0x1f5a181c3330c76 0x23241f543099f36 0xfee1208c9a8663 0xc3221ec5c11765) (w 0x30ba17fc63b05fe 0x1b1224bc3cd08f2 0x156c59044b58c72 0x170638581c689b3))) (q (q (w 0x14f214ec5a10539 0xbac52c453d8b7a 0x1f540e6877a8c63 0x2672362cfd50f72) (w 0x5b47c247698ac6 0x1f7e31b8e648f67 0x27f2439c6651455 0x199478b48758cd6)) (q (w 0x22563348c8290f7 0x332a44dc5611f49 0x72c79e489f8cd2 0x22ae1958a829147) (w 0x30e246cc1571ef9 0x159448948db800a 0x25e62af90069247 0x337a4bec68d1d8d))))))) (q (q (w 0x7d421f49858cce 0x2676332902c887f 0x3d4a4c0c1f31301 0x157c7ef49fd8ab6) (w 0x241e1078906944b 0x3f72515c56317f1 0x18ec6824a83955a 0x2bde335901e955b)) (q (w 0x2f8a5d2c1d520b9 0xf5424b4bad8546 0xd867a2836087ab 0x3f8224bc2531f31) (w 0x1a3c56c4bb383b6 0x2fe62af8fd095b3 0x3482113c2270d95 0x6cb8aba)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,1324114368224616471),(13,144296673199045706213600313230392679481376),(17,62871485144761566481203340),(19,9076635854410903314567),(23,9076843046387410714824),(34,2535548817783202240660741470543901),(41,9187586552977241415861),(42,262472910368757936162890727455),(48,1126029114626662539),(57,58337054090517623562469515),(69,193138594659002634868287946758),(72,7932924198398517723281),(80,4624926718781908451817054773846159),(81,900812294048522374),(82,114910240563337),(83,136354341593271),(88,76473708702630280034517145),(89,708186330525489717430808944659),(91,15101321294),(103,123160269168823),(110,995394484165582994),(112,66800826086393288456257672),(135,968374535333167216),(142,557137702331033461370897154182),(152,616568496804060427642066960529),(170,9335065933821691404445),(188,981886983952629915),(189,3383607),(197,121508115734677),(198,4564091871487704361947860422541448),(201,66801121396443998319747208),(209,299608995779335860397227057166),(215,12953509966),(218,12550856816),(241,702645112270495777),(262,1121523865665069209),(273,80273610948643),(275,32040223802813787805122570),(276,194620672491619),(277,91819019944070),(278,94018043199622),(279,98416089710726),(280,124804368777350),(281,14905419600110310195234),(282,92918531571846),(283,95117554827398),(284,99515601338502),(291,1917155),(293,1324114368224616454),(294,9187491980682259292343),(301,1049465169229701254),(305,129205167005838),(307,1126003273486385299),(315,32039412254177978139107338),(325,1053944578930204810),(333,76473229064763614925643958),(334,130304208887976),(339,76171071383316655280201876),(360,102266796671155),(361,100067639189650),(362,102266662445202),(363,102266796662930),(377,73751411801025943633633433),(381,68916999835188832144654519),(383,1121499123901980838),(385,1121502422638190758),(386,11807051219843796566048),(387,2398346963154150572054),(388,711652309243273249),(392,9076626847212990808115),(402,1441218405574451232),(404,9076667379610643906720),(407,12618009843414642122777),(408,26296534905566940190949401),(432,86446092146665936259317872),(436,74357129102932821740273806),(447,6369414459848823588067810228781066),(451,75264709114055404201541816),(468,76169447916704787734986908),(476,1876047),(477,16913318012),(480,1139544861915488429),(482,15906717905),(484,10884029409635961733186),(489,9335083948771970334876),(490,9335052420825262760090),(493,3579060206902842753046),(497,9076798001594171072659),(501,10551929459065653248025),(502,4503229787095153455999669276688518),(505,12765583798204147130397),(509,1139513522277163178),(511,4239521313466557384883049461858440),(517,65289669010057027776749704),(522,12175328513094859710474),(528,5071174398127919812001342900322442),(534,112443752373287389384572978),(536,121510666264714),(537,309514329630169990502728065046),(538,111611974221965),(542,9187586552976435912857),(543,8117283551094550700171),(555,119853277724753),(557,15033565265),(562,67103352941433395009355933),(564,15034097808),(565,9039909001650465210507),(573,12483174458),(574,5132068668660478366199176139890835),(580,10884029392041627942946),(583,16617236399593237087901235419493253126),(584,203426094538802),(587,1108007568822165639),(589,616568497505045712391198146712),(590,76171514222282309883035815),(593,616568497062287809880083726488),(597,1540281106246066246),(602,1121530462063755417),(603,14564253847),(604,37781108803955435071840278),(609,9076798002144061022343),(610,609135416291474911569611686038),(617,168796671290074395025922142542957067337753),(620,9335079445721829810321),(622,1121521666105204940),(630,1121521666642092236),(631,76473708734157127096672409),(632,75263491412736369298186390),(638,614086269754220188250242482320),(645,14832787611),(646,121509659238538),(653,75566055066689030155616402),(660,122408351372412926619615298),(661,16617317571321613030285861654378921990),(663,564568062428483457798947152022),(665,225331384312115152915699851293),(667,8302021236950171861131),(670,76473745618639724729835739),(671,1026942225773822109),(672,136355885293748),(676,68917073752784907527233681),(682,227808473501008999827810541593),(683,8228094636420958159018),(701,9187577550726460014753),(710,4766777296477643433757755643781142),(711,129203757637771),(712,16577749207),(713,1040456871201710263),(715,206716307021912),(716,277331515939597768003812868140),(726,571997215149653851487989866643),(727,626472924513743009007202459832),(733,13282196222757367775272),(736,619037121962496781635378372750),(737,5050797891478911221733124108181533),(738,136355079848104),(744,702604427185627167),(758,539775710630457739322631389206),(759,2535581007851665260734022372622370),(760,106115221422141),(761,14905473674646081077292),(764,9224430495480707129514),(765,1139533315029967005),(766,130307833036972),(767,138554371571884),(768,107),(769,1523770),(771,1917158),(776,36574175444400737622622240),(778,869280500190814241),(781,6604632500108111077458),(787,9224385467731911786650),(792,614092313313290003285789638808),(793,136355885252788),(794,138554908508340),(804,1544764912113598486),(815,626472924181688104878997938329),(828,2454386980535678538050598802243609),(841,14351864145614343323654),(842,1666400589724663858),(843,14499438098204019736582),(844,14315123789751604543522),(845,14942159955973048975366),(846,15089733908562725388294),(847,1013428677173059743),(848,309521583406471141105158324253),(849,3449143),(850,3481969),(851,3514655),(852,3547451),(853,1445687919737495574),(854,16577749159),(855,3547409),(857,3318037),(858,3514649),(859,19647221428670654268448782),(860,3416349),(861,3514653),(862,3383583),(866,864778000343892001),(867,3547423),(868,14499591230488700059682),(869,8412728725739174199456),(870,3187043),(871,76168082312639050517200922),(872,1878069771875745852),(873,14942313105852063088706),(876,36574286156395326617550880),(877,9076635854412245549202),(879,616563961856321681208038318158),(880,37781330205429911982964758),(882,1292586425543950368),(884,3547447),(885,3383611),(886,3416379),(889,13872496542762679066649),(890,80273610948675),(895,3547457),(896,711649014735487006),(897,1058448728715944075),(898,7084369463005371957271),(899,1035908187906162790),(900,15052993570294320398402),(901,1126003273486229651),(902,3187019),(903,1008911880251637793),(904,3383631),(905,188570606698528),(907,29319845736440270485192726),(908,3514711),(910,190769629954080),(911,2842911),(913,3514715),(915,127558852821175),(916,80273610948720),(921,3514721),(922,702641815480746012),(924,1116972981198831736),(926,262474119589653374185372729350),(928,12987052816778052313120),(929,1135030266030686301),(930,1670904189352116284),(931,3416435),(932,3449203),(936,1053941280395296874),(938,4612231016111217016920),(939,36574286124867380446691360),(940,35062206468091818094813210),(943,3579064710499651502097),(944,11584825526706189361181),(946,37783396389389903025405981),(947,11585118278274758623261),(948,986388934446801043),(950,3383667),(954,1026919683100868776),(969,810742502202212376),(974,963870386419859479),(981,122606217510990),(985,842260551895662620),(999,11806208973589243494429),(1007,136904701427881),(1012,819735405792378934),(1013,837749804301860922),(1014,864771402066083904),(1015,27808651527870649867649038),(1017,80273610948686),(1018,8080642278820653785222),(1020,981864992377716826),(1022,123158255796320),(1023,4464634531228745654297),(1024,5801155429879026014521381324292113),(1026,1022417731398590602),(1028,4503239689706928515274841466798220),(1030,1135006073687965820),(1034,1008893188151312417),(1037,819754099772031030),(1044,616568497062278806529254023334),(1047,837768498281513018),(1048,15436562490),(1066,4612231004014038630429),(1072,1884273),(1077,554663031952667229538463662102),(1079,8486466127797655748697),(1081,1139544860908855483),(1082,990912328639144095),(1085,1139513521471742109),(1098,1058449279075737739),(1101,990912328974688403),(1103,129207784521915),(1105,10551929455767118389273),(1108,16644882552),(1109,1107986125795041427),(1112,9298212941231439978587),(1116,125359158403281),(1117,2629919),(1118,6899906540716881567895),(1119,11437373169657520209951),(1120,157784281153568),(1121,1117015863091658841),(1122,10551947470165694996502),(1123,238048629948448),(1124,157784281120800),(1125,3449209),(1126,1008911880251736097),(1127,8264979067335235330075),(1128,1026940026482163865),(1129,26599578134303431016497166),(1130,36574286124865180886564896),(1131,12986944725439260139551),(1132,8191178614880561422481),(1133,1035948325248360595),(1134,1697889498870243350),(1135,2892091),(1136,207262304370720),(1137,8681480432176133911903036615426074),(1138,1026940026280878283),(1139,129205166981262),(1140,1004403884255551623),(1141,981870488190722141),(1142,86441553801713007995387935),(1143,864776897878794299),(1144,12987016787981636935697),(1145,11806461178467179749408),(1146,309512515282083774287235506190),(1147,103371201321342811081539606),(1148,123705729663121),(1149,968374535870169230),(1150,11437526296992653131814),(1151,1441220604597854264),(1152,10551974489564368805902),(1153,2629947),(1154,1445688469694595114),(1155,8301958157414907936913),(1156,8154325639884241059904),(1157,75566276454642812110241946),(1158,2398346963154150539278),(1159,1013424278857834649),(1160,37783211944482009621430304),(1161,137454457438423),(1162,968361891486449817),(1163,968361891486441614),(1164,8302003194510626160776),(1165,9297875165764312416380),(1166,4612231004565338030130),(1167,299610809352780439751368302624),(1168,1445708812874547232),(1169,137454457381023),(1170,37782916774043986845720608),(1171,4612231004014441111569),(1172,3383643),(1173,29319845736440270149992480),(1174,2842939),(1175,2580767),(1176,37783211917454912755327005),(1177,3579082725450198769693),(1178,1134987379708313724),(1179,1008886590141939808),(1180,1139536065151606984),(1181,1139548159443738797),(1182,1589806406549372957),(1183,37783396371375504784556064),(1184,203963769520160),(1185,170978420654112),(1186,2398324448454615703574),(1187,1544767111539646486),(1188,16926990787607296603275286),(1189,139105000005852),(1190,3449175),(1191,1292580927314640918),(1192,26599578080260235488083990),(1193,3383639),(1194,37783396384898398025883670),(1195,1292563883072307222),(1196,1292563332980850710),(1197,1292565532339650582),(1198,127005875388566),(1199,1396148323769171990),(1200,9150593984536427307062),(1201,12654903332112488210463),(1202,3416445),(1203,9150593972441799458873),(1204,1013431975707648145),(1205,7896012694752607789190),(1206,14315123807345938333762),(1207,139105000005820),(1208,1294366),(1209,12885827648),(1210,1572928),(1211,4280040989702083723286),(1212,1013428676904345745),(1213,75564800543960885636735110),(1214,1139539913308070061),(1215,999887088878043275),(1216,999886538988003475),(1217,8191196629828960985235),(1218,8670969634721742692491),(1219,1004406083547447435),(1220,8264983612170240573536),(1221,56825306493165181198278796),(1222,842260551895662682),(1223,999886538786652299),(1224,999901932284985483),(1225,129758144315579),(1226,18136064257745605194104854),(1227,1414163272303042586),(1228,139104731513051),(1229,986406526632845459),(1230,9335079428127496331421),(1231,3416411),(1232,2842967),(1233,1558296054712688666),(1234,127558852591799),(1235,127005875323022),(1236,26599578080260235488075790),(1237,15436333086),(1238,1035947767908458579),(1239,1134992872366907451),(1240,2398328948755641057294),(1241,15436611648),(1242,15101321329),(1243,116560246309013),(1244,134702658117778),(1245,8486340030308973068315),(1246,1008893188419747873),(1247,136905708314808),(1248,1126029113016426669),(1249,76170997623372407459422380),(1250,37783396384898949862441016),(1251,3039553),(1252,8191070527389791625366),(1253,968361341596418201),(1254,1116998273120780461),(1255,75566497802060347382907018),(1256,1711436585998450748),(1257,309520072027714081350872203293),(1258,227808473500905415388657041430),(1259,3039543),(1260,1126003273486385203),(1261,1126002723596443802),(1262,4990044746110351333336389907644442),(1263,225324734408382979768907464733),(1264,66801195268999683409158331),(1265,1884387),(1266,1135043456143368222),(1267,75566276287991481338495130),(1268,455612715245090992391564951686),(1269,135797739929686),(1270,8265127720761850642528),(1271,4990044759108075033841701747089430),(1272,12987070831177367224352),(1273,1053944578527314058),(1274,1396148323836420118),(1275,1035927981263085710),(1276,1116998270905163831),(1277,4611978784841578840090),(1278,1139534415481405600),(1279,69823878811474423176683677),(1280,1126029114626760843),(1281,74961665682618988334882871),(1282,94002247481121952548454432),(1283,1441218405574565920),(1284,9529810983),(1285,1139548159443116093),(1286,7084261359569871495198),(1287,16712130787),(1288,1022419382344016041),(1289,8191345281055680061587),(1290,1139548160517701813),(1291,139104999932077),(1292,1013431976446304413),(1293,136355885252787),(1294,1053944578527420558),(1295,134704537428114),(1296,6510223377),(1297,1013416029702013078),(1298,1013430875927601309),(1299,9113412235774139252814),(1300,1693481561116835896),(1301,9224358440635448385695),(1302,711652309847171095),(1303,74357424408490929508499590),(1304,8412728729038447386839),(1305,7084252354570109820987),(1306,564567458592767445992035500180),(1307,105565264347280),(1308,1026944424662982860),(1309,8302034753246813479069),(1310,4990037331166419951307432337694870),(1311,1126034609567867050),(1312,623997044508936706753501495496),(1313,1026944424931451080),(1314,1121525515335483579),(1315,13872514559909296537625),(1316,810742502202261534),(1317,9187586568371545243848),(1318,1121531561642565801),(1319,129203757498507),(1320,16913375441),(1321,2398328948755641090062),(1322,4990037331166493733776825523552401),(1323,119860996235419),(1324,74960522106096258303393944),(1325,9298280544712330510548),(1326,999886538987937931),(1327,1013431976446238880),(1328,74961702850856956909060248),(1329,116561924391024),(1330,1004408832326475930),(1331,106115221528736),(1332,66496823744058005826723980),(1333,1013431976714641568),(1334,9335178537559157080281),(1335,477896845173195353846318374943),(1336,3579082729848245288992),(1337,12987016787981636993041),(1338,1013412731167121555),(1339,262466865186225991416331452422),(1340,1121531563521802409),(1341,9076798001593970139286),(1342,711654513233231905),(1343,9224371956382669840538),(1344,10551929440923711389721),(1345,6641584558144725647393),(1346,27808651491856696322809878),(1347,309504657042854804172140847118),(1348,8302034753246612430993),(1349,2028466290842674116885172300431366),(1350,1108012515953549478),(1351,1292566082363932698),(1352,75264709082526907604025494),(1353,16926990841650492131688462),(1354,8191322730618527293575),(1355,981886983818403975),(1356,1004402783132737590),(1357,29319698144468883111936022),(1358,869298094524833945),(1359,1121530463204991160),(1360,1026944424662892697),(1361,29319698112917294823981078),(1362,29319698112917294823981070),(1363,10551947485558790660121),(1364,10551803340134145040406),(1365,68916704768357243251392650),(1366,1121515066753458342),(1367,12765709902292852490266),(1368,11409891470),(1369,29319845736440270149648410),(1370,7932870154652696526982),(1371,999886538719543441),(1372,986376289995956366),(1373,5866758253904959512718),(1374,1544765462205054998),(1375,1126002722589589565),(1376,16926990841650492131721238),(1377,61057026490673648194666635),(1378,9076838516946373910663),(1379,1139516820946149533),(1380,869297544769020057),(1381,9076798002144061571207),(1382,4612208486017445355549),(1383,1013416031648415897),(1384,116010692018355),(1385,29319845736435318991872026),(1386,1562802403186180128),(1387,10551929453568162258970),(1388,68916999808164484594614422),(1389,1108001519159402643),(1390,1040455771220271273),(1391,1058469622188785869),(1392,128108541313191),(1393,12765561280205473407007),(1394,29319845722928921377816598),(1395,9224435015574619898060),(1396,1697892797673570336),(1397,8043492068451037167649),(1398,9224241334399142174874),(1399,999887088878010507),(1400,36574286084320138514137113),(1401,10551893412126692425745),(1402,1004403884255756423),(1403,68916852234211894783967389),(1404,75263823607282873619087558),(1405,137455665471710),(1406,1292583676697788442),(1407,114860719424487787185266717),(1408,17833722122367609568706582),(1409,9298285042264241316042),(1410,36573216146123571549315086),(1411,1013431975439179921),(1412,12618117929806504124441),(1413,6957492967278382196123699555794976),(1414,137454457438391),(1415,8412728729584041926801),(1416,931024605758134528723592339478),(1417,10551929440373620023313),(1418,1013428124329910414),(1419,269902967976462551764787347462),(1420,940909694565930950099722534969),(1421,12765709898993713274909),(1422,9335178537559157080276),(1423,3039579),(1424,9335079445722031136913),(1425,9076798001593969664135),(1426,3579078226248617910301),(1427,12986944727638820380743),(1428,4612122917624928198735),(1429,9076770979996205572249),(1430,1139536064882999453),(1431,11806461196059701379097),(1432,9335151504965135564988),(1433,135255702618299),(1434,9076843046386672410790),(1435,129208120205527),(1436,8412584596254762442891),(1437,135255702618331),(1438,1058472920925036759),(1439,75566534695549045161844875),(1440,1819510327235371014),(1441,1108012517094400166),(1442,8523395679932774531207),(1443,103916064104594),(1444,9224214310052061986962),(1445,29319845686869884500394006),(1446,226503757856800),(1447,1117019716349321382),(1448,619037123143232549430729793738),(1449,74357129089431368774181011),(1450,1058452027854921882),(1451,9076798003243573190857),(1452,8523395681032353800393),(1453,68917073743777711762178193),(1454,5071181823954766790344804521926794),(1455,534854176828936409132123234440),(1456,1121525515335458975),(1457,74357461139831894129655943),(1458,1040433780786192519),(1459,175934276116512),(1460,8523395679932774801543),(1461,1121525515335483611),(1462,9334899280843732598957),(1463,1121521666105114777),(1464,1139539913106604205),(1465,9335119983616638746824),(1466,9187586561773535764633),(1467,11806479192865622130720),(1468,1441220604597854240),(1469,76473745605103084304244904),(1470,139102986395821),(1471,1765467131706925062),(1472,9224218816401273946282),(1473,1135044011805515977),(1474,9076640358011872919699),(1475,15704391759),(1476,138554908508349),(1477,1139539913106366621),(1478,1139547610694869214),(1479,8043645194137707954209),(1480,1139539913039519931),(1481,139104731619550),(1482,12765583798203610259485),(1483,10551785325185745502233),(1484,109960827576454),(1485,619038936605748939422052884634),(1486,11437508292489815449622),(1487,76473708734157127096631496),(1488,10551929453568162258958),(1489,1121502422705299616),(1490,292764214429425678),(1491,194068164837408),(1492,1121530463137759433),(1493,12987052816778589241376),(1494,129207784399021),(1495,1108013067185733801),(1496,3615971714397513334806),(1497,3579082724898160984081),(1498,1121523315305160857),(1499,76473708729631534686347436),(1500,1540281106246066198),(1501,27506309415020548453507086),(1502,8191178615430451511443),(1503,9335174032858675609781),(1504,9335178538107838890165),(1505,75264709082506013191692441),(1506,76473745596118427655340192),(1507,9335178538108778414261),(1508,16926990841650492131713038),(1509,227808473500905415388657041433),(1510,2213875031462281166870),(1511,623997044508896167758241661088),(1512,138554908549300),(1513,340320254482900294582077290521904299606169),(1514,1126036811141275807),(1515,8191178615430451503246),(1516,111611974123661),(1517,12765561280206010277917),(1518,1121523865061097655),(1519,116009685147786),(1520,3579064711051689263136),(1521,129758144512187),(1522,9076811512392046551190),(1523,29319808829440772549115933),(1524,1490998),(1525,1116998272919207993),(1526,129205167079578),(1527,37782510941179012280967200),(1528,11843318655411644792849),(1529,1126029113486319786),(1530,123615100291544634567647238),(1531,1026944424931295389),(1532,8412728728488221335697),(1533,1116998272918601785),(1534,1126002723327918234),(1535,1139516820744831129),(1536,29319808829438021958082586),(1537,819684821075894287),(1538,12214460470),(1539,129205234262170),(1540,129205234262043),(1541,1589820702147141702),(1542,37782510941183411804045382),(1543,1035927981263011974),(1544,1139548159443640499),(1545,1139540462862303419),(1546,37783396371375504717447200),(1547,1013412731167154318),(1548,8670987650769452613770),(1549,9113750042584395628682),(1550,106115020071065),(1551,708157923351723369901733822496),(1552,8117414157133615882380),(1553,544755278406032920444406988938),(1554,29319808824933322819051542),(1555,869296444452053046),(1556,10551947455322220896270),(1557,1108014166697361574),(1558,711654512695975969),(1559,76472970805842434749694106),(1560,9298023808193931870364),(1561,9076798003243572650119),(1562,67707778714526292569571424),(1563,98416425255046),(1565,1126002723394896011),(1566,127005942538390),(1567,80273879416966),(1568,1396148323836420134),(1569,8043645190835213647905),(1570,999917325514956935),(1571,1441187618846122001),(1572,8191322730618527391891),(1573,9224137733459059073075),(1574,9076838535089524097190),(1575,968361341193633816),(1576,986376289995858059),(1577,13651113082135461191735),(1578,135255299653752),(1579,9076847545038497456278),(1580,1445686270402904102),(1581,16443482301),(1582,9076838540038198575247),(1583,9076626847212990881930),(1584,963870386017198219),(1585,67705712652168439335567456),(1586,9076649366861603332262),(1587,8191075032089131860107),(1588,12617969311018801094687),(1589,1008923974476701785),(1590,837756402579128347),(1591,837756402579406875),(1592,12987070831177165439005),(1593,125357279051911),(1594,1026926829993615506),(1595,9224371956378910826579),(1596,986391134678106271),(1597,999887088878010503),(1598,999887088878035079),(1599,986376289995923603),(1602,1139547060938694829),(1603,9335178537559156818100),(1604,864790096045736000),(1605,7084265876919165919265),(1606,56826413419410092379496590),(1607,7084391984856363483200),(1608,9076838540038198575238),(1609,74659840357858569117581450),(1610,4612208486017780899869),(1611,1126002723596443818),(1612,8539466439748039542110470267093014),(1614,65289410570967669760229511),(1615,74357129084918423297974419),(1616,837764649587949706),(1617,75565981279710536294424733),(1618,139103993348269),(1619,137451504246938),(1620,1135026963334570077),(1621,1292583676697829402),(1622,609136020754371208081289920646),(1624,9076635854411171774599),(1625,8265123232005697019962),(1626,87420973473808),(1627,999886538786652295),(1628,999917325447807111),(1629,981886980864598043),(1630,1058470171877269642),(1631,1116971880478941265),(1632,869297544769216672),(1633,1107986675684991111),(1634,1139516821147656352),(1635,6789163015433339715732),(1636,104580717454776699846049818),(1638,1108012517295931606),(1639,135255434240214),(1640,8302034753246612160653),(1641,1135028616763613340),(1642,9335178535359999344812),(1643,1139546511115755701),(1644,4990022473165680938130737479221394),(1645,1026944424327389329),(1648,12987016787981905813536),(1649,65289410557456870878118033),(1650,26297162157928485549760526),(1651,8191345281055680061597),(1652,104878779373510317423648799),(1653,123314123386405015691821122),(1654,9187528014429429596364),(1655,1121502422369714342),(1656,9150404799260976144438),(1657,12765561280206345822237),(1658,9731424320),(1659,1135044008248533161),(1660,1134986279256858705),(1661,1117015867252736089),(1662,871585959133831136440144814112),(1663,14295900304),(1664,1558295504688332826),(1665,963853889651286094),(1667,4612208495364367941682),(1668,135255165747419),(1669,9076635854963142459558),(1670,37389040611228483354066910387989774470),(1671,564568668182813991053554876553),(1672,5132068666241372136679530912972944),(1673,7932816107058517590150),(1674,1121520015226929305),(1675,103371644061157803948630038),(1676,6899834472126720589958),(1677,9187586560124805365912),(1678,869294795721416758),(1679,75566276454642258394980506),(1681,65288783476248604570755208),(1682,1008925627905581208),(1683,119860794843279),(1685,71032620132100024831377546),(1686,137454725931226),(1687,8191178615430451536019),(1688,1121530459983372455),(1690,7084252339176946802713),(1691,16846184619),(1692,9150693073077031731366),(1693,999887088878067851),(1694,8302034749948479815824),(1695,8191178615430451511449),(1696,1040433780853498025),(1697,9076635854963142459561),(1698,869295895300268189),(1699,9076626847212521013386),(1700,824246153117810826),(1701,56221839838157080735432850),(1702,1117015867252408409),(1703,9298285042264240914602),(1704,300841516345314461642071555153236828020765),(1705,1026919682631073934),(1706,125357279051918),(1707,1116991675178483832),(1708,9076635854412245622919),(1709,9076852053585859756166),(1710,103371422700298189270614038),(1711,12765628834200420999194),(1712,8043492070650799120522),(1713,711653962940539014),(1714,8412728729038313152669),(1715,9298276004824792498293),(1716,124806650757288),(1717,1117019716348993704),(1718,8412557571359201657000),(1719,1026919682631073959),(1721,138546586230896),(1722,9150566931049000927325),(1724,619035913590084008211354206364),(1725,15235080327),(1726,12987016787981905428497),(1727,8412584595705812050080),(1728,1058448727910523015),(1729,139103590383803),(1731,1121531561172869304),(1732,12618117932005862875158),(1733,76471531802160003930112030),(1734,9224218816401475289258),(1737,100616723685511),(1738,9076626847213796155539),(1740,1135044560823271594),(1741,1117027963022098598),(1742,1040454121818611890),(1743,127005942538418),(1744,1008911880251097121),(1745,869293695673024542),(1746,1135044010798751913),(1747,8302034751046783672473),(1748,1040449723772100767),(1749,9076838540038198714502),(1750,9224394456786942656682),(1751,1121521114201645228),(1753,10201473048),(1754,86446239720617418101612566),(1755,1004403333560213654),(1756,1126003273486409875),(1757,1026919682631098536),(1758,98967590600782),(1760,981870484633411611),(1761,86446239720617418101612558),(1762,1139516821147631786),(1764,1008905284121591904),(1765,47153494062834282639663137),(1766,702645114417979425),(1767,15704997946),(1768,16644915320),(1769,15705309280),(1770,711654509138894875),(1771,15705260122),(1772,9224435015574619898065),(1773,7896044219949998620695),(1774,1139547609419407541),(1775,12987052816778924785689),(1777,1139516820879220896),(1778,4611951761044053139481),(1779,8191075032088930541703),(1780,2398346975798534291481),(1781,37782289539703984942719001),(1782,41875225666782005104206695762565955729),(1783,9261387045016817623193),(1784,136905708314840),(1785,1121498023584800846),(1786,1013416029702013070),(1787,999887088878043281),(1788,9076635854963142344851),(1790,1753174),(1791,9187586568371209437337),(1792,626472621950201671628413935831),(1793,3579078221848289452046),(1794,9224362949183415074843),(1795,226503757889568),(1796,716158662683549838),(1797,1292624905967648790),(1798,50478224155869445255217178),(1799,1121502422235340957),(1801,117570471175457090184601610),(1802,8412728729588269785233),(1803,2398346977999168208922),(1804,19647258443769185766162449),(1805,1013416031648391321),(1806,1845914693635201922482741434359834),(1807,1121502422705283232),(1808,75264044999740253590356128),(1809,75264044999740253589995677),(1810,2398346977999235465258),(1811,309502843506551433487194472470),(1812,9335079445721628532881),(1813,9187586568371209511065),(1814,137454725709997),(1816,13651072556336153288754),(1817,65289410679054060817121425),(1818,1107989424464371878),(1819,1058472920925036727),(1820,1139547610694795447),(1821,75264044999740253053100177),(1822,1126029111069892747),(1823,15705047104),(1824,1135012671898681500),(1826,9298276025712023183453),(1827,12765561280206345592861),(1828,1666395639909113906),(1829,1116958680366063631),(1830,1008911880251703329),(1832,1441187618577784864),(1833,26296202859679909463449626),(1834,1134992873239355453),(1835,1004388484850630684),(1836,12987052816778924843040),(1837,1049431081818857606),(1838,9664471121),(1839,10469629980),(1840,16510656726),(1841,15033172047),(1843,1878064822395527218),(1844,9335174032858675585177),(1845,9335174020214291865753),(1846,136904567415000),(1847,5071166967464188801415526418202780),(1848,981870485908709403),(1849,12654858277971051143182),(1850,9224435015574149742731),(1851,9076626847211648532614),(1853,134700644655253),(1854,606655908033303576105819775126),(1855,1134992875521056829),(1856,8043586647342552670351),(1857,981870488190181403),(1858,10551893412126692392977),(1859,4624941576783459198285937898668188),(1860,76472675437228434505547921),(1861,981871590655615111),(1862,76472970810329540158881946),(1863,1103507265045233832),(1864,981886983952621703),(1865,66498483964537087903039633),(1866,66498779112442267255906444),(1867,55617266144289887205113992),(1868,986374640459890766),(1869,9731702848),(1870,1108012513067032647),(1871,7516717072),(1872,122601586933790),(1873,5866753749205552021582),(1874,8523413698179507732623),(1875,1004402778501988382),(1876,864776900026572833),(1877,71032804622058760063746207),(1878,123152818774047),(1879,9261292469422830854289),(1880,1116992768381034553),(1881,810742502202245148),(1882,1139514620849135674),(1883,98967590600816),(1884,1008911880116879393),(1885,13651032017342168522807),(1886,37783396389387154447810586),(1887,41875144472763757057525538908229812372),(1888,6789122479188201341017),(1889,9224362949182877810771),(1890,1670852505929695246),(1892,1008911879311573025),(1893,125356406562984),(1894,9335178537555935527085),(1895,9150688541435227218069),(1896,10551803340134145040398),(1897,1139535513248047272),(1898,113648325319798657569914936),(1901,869297544567718041),(1902,12482895930),(1903,10551974491763392094230),(1904,11585118260682303971354),(1905,80273610948687),(1906,1835104),(1908,136352395354272),(1909,8670956114573656211590),(1910,5071154588063832872629420101435538),(1911,42041906585667374903234593635350020248),(1912,864774698855833633),(1914,5608458770086332391440),(1915,981883686357368922),(1916,711654513232846881),(1917,1116976276981882958),(1918,292764214899236889),(1919,76472970675220451356410024),(1920,11806208973589243486237),(1921,810742502202146832),(1922,1134960438653182030),(1924,9150593984536695742522),(1925,1134992874514653262),(1926,1134992875521319005),(1927,9298122867041077305433),(1928,106114952863856),(1929,98967590600783),(1930,12081004712),(1932,465519862336850895076083253388),(1934,27506309415035391927640086),(1935,1058470721901519031),(1936,1058472920924774583),(1937,9298140900131283918875),(1938,1022435325195247754),(1939,1139547060938743981),(1940,963853890657984601),(1941,7895909108658951888924),(1942,8191178615430451437703),(1943,8191075032089131925643),(1944,29319808829438023770046493),(1945,1139539913844965559),(1946,6862873421734660751393),(1947,1950091627960090650),(1948,15436873824),(1949,626472621581253278803504300176),(1951,554664238849610735929219137632),(1952,981871590654828571),(1953,10551947454772330766350),(1954,711654513232969761),(1955,10551803339584254976022),(1956,68917073752780512433537177),(1958,74357461319992921386205318),(1959,609136323207223068872374845608),(1960,74357461329000122922926248),(1962,9664602128),(1963,842273747645841542),(1964,1062978719844098218),(1965,139104731578590),(1966,230),(1967,8264843959342521901081),(1969,8302034752147503071376),(1970,135255367073979),(1971,1107987775264055465),(1973,136354945843383),(1974,11585118260681968443421),(1975,2064508),(1976,12987016787981636984849),(1978,26599578080275080573018137),(1979,1499303),(1980,9298285042258871926918),(1981,7084198295981418356761),(1983,8191196629278802469009),(1984,9076748446053338235030),(1985,1008889889078911009),(1987,1008911879848984609),(1988,67103131445364080509722713),(1989,9335052420824926757018),(1990,8486367051903113371681),(1991,76471457997153916479946886),(1992,1139539913509257386),(1993,9150427321111833264248),(1994,8191178614880561479833),(1995,47153494035810483368894497),(1998,47153494035810481221148689),(1999,1126002723126460555),(2000,614092615507828886501460099206),(2001,9298280544710786908304),(2003,94907539740198321588387890),(2004,626473226154857061910933332177),(2005,1396217593270296598),(2006,1139539913844965591),(2007,702645114417717281),(2008,36573216092095771264344089),(2009,118208171548817),(2010,684613669787197518),(2011,702640711069343769),(2012,684626315714240545),(2013,74962477654647042466726022),(2014,67103352950441143818174599),(2015,112160656171146),(2016,515044717463179285298995609736),(2017,44131105699797613446176793),(2018,8302034753247350349977),(2019,8302034753247350628511),(2020,842260551895662704),(2021,619041052373520705319171473547),(2022,534854175943384603354314457224),(2023,6862891440529069260833),(2025,1917007),(2027,12765561280206010277919),(2028,27808651527885493341773846),(2029,12617969311018599497743),(2030,864778000343957537),(2033,234),(2034,15235293364),(2035,124807523049625),(2036,8302034751047320739985),(2038,864777999538044961),(2039,65289927079803932852248712),(2041,1008912430007517217),(2042,11807033199947460124704),(2044,968376734893449369),(2045,8302034750498034417817),(2046,1022419930287661190),(2047,842259452384034928),(2048,129207449002171),(2049,12885549120),(2050,8670992149968684671127),(2052,138555109056590),(2053,1008892085954682913),(2054,12349530262),(2055,16913350780),(2056,12685090928),(2057,11621863147636018077725),(2058,626472017118343472590240751817),(2059,1139537714217672891),(2060,833266547921461360),(2061,864792845495992472),(2062,75264709109550154568360105),(2064,135252413964457),(2066,68917073743773313178796185),(2067,68917073743773313178738833),(2068,8191223650876633850006),(2069,616563056342643159948204327046),(2073,1040455772025577638),(2074,2056379),(2075,127008761233591),(2076,7932964730244871307328),(2078,8265145765399077544083),(2079,574471886302310373981977960519),(2080,26296313544650700127199261),(2081,1400667868462891030),(2082,9335178535359059796149),(2083,9335174020214560587957),(2084,9335174027361587495093),(2085,1292583126337929242),(2086,1032517557564551106297108062290),(2087,287229897765758639914271301661),(2088,102262098026547),(2089,7084324436910139555979),(2090,9335065933273478979741),(2091,619045284351858229449672007850),(2092,14295900329),(2095,9335065933272942092441),(2096,75564985011399973263483050),(2097,626473225970367085581501382826),(2098,2398324455051618361358),(2099,1008923974476628057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457753,get4 s2457753 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457753 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ec235bc1cf0d6d 0x100c1ff4c398646 0x22f61b288bc87ff 0x197a5b6c29f16d9) (w 0x13dc277465f848a 0x29562ae8a5489df 0x11f21f6c10307d9 0xf34232447d8cc6)) (q (w 0x29066f88a4088cb 0x3cea414c63b1051 0x157c82a4c818ab6 0x28ae3358a2a9907) (w 0x2dea1eac56107a9 0x72c0d14b7b865a 0x326e2718e008347 0x11f21f6c56507d9))) (q (q (w 0x1994831447d8ac6 0x11961e88464995f 0x2772665c57f1f51 0xcec00349dd8c7e) (w 0x12c5d04cdd8682 0x3fc65b40018002 0x158c0ae89c88097 0x2c2e58584ac9393)) (q (w 0x32de1c9838f1ad1 0x1f4266fc1751f3d 0x8246bf4a0d941a 0x8442c14d05983a) (w 0x34a60a587c09a43 0x29a699c0cf014d 0x25c26b8cd330ab6 0x22ca6bbcd33040a)))) (q (q (q (w 0x363e0d78d858c0a 0x21c26c8c605035d 0x22043d487c90346 0x35dc10882171ae2) (w 0x363c69980a70aba 0x11344a841a39b22 0x15743bf84d501ce 0x1dbc3c581c9014e)) (q (w 0x8443b88145042e 0x6bc0d180850f02 0x34cc10c8d711aee 0x1dd408d8314814f) (w 0x46e0068d6f000e 0x3bfa0d1cd75116d 0x2a10cc38b1b06 0x3c623bfcd2b1a5a))) (q (q (w 0x3c4c0d74d3380ae 0x29e0538ee89ae3 0x3c9c3bfc68d0efd 0x35de30288b49aeb) (w 0x29c199863b1a85 0x378c6b88d43847a 0x2dec25b8c2a9b07 0x18ec189823d177e)) (q (w 0x34c25bdc0a70666 0x18ec6b8832905de 0x29c5d18333053e 0x170a194c0a719ee) (w 0x20d445a87e304aa 0x8140e480a70f92 0x18147ae83290422 0x17744f94329835e))))) (q (q (q (q (w 0x1e222e1cd930b6e 0x95417f45dd8c0a 0x29c19983291857 0x315417d824c99ef) (w 0x29c31d83330c86 0xe1424e424d8652 0xca417f8cf7049a 0x936053863b0666)) (q (w 0x3d7405383331855 0x2dec2bd8b8c85f7 0x9546c18d710c56 0xccc17d8d43056a) (w 0x9367ae824d014e 0x30dc661802d0b85 0x367c61e83030d22 0x29c199863b04aa))) (q (q (w 0xbee12680cf1eba 0x398c302858d0fc5 0x40ac02b84410a3a 0x174c2ed858f149e) (w 0x72425b85b7048e 0x31d45d18469155a 0x33c3488593057a 0x6bc677831301be)) (q (w 0x18ec199864318aa 0x24001824d014e 0x3d7412a8f5d05f6 0x3c3c291879e814f) (w 0x12a42b8856f09a2 0x3be47af87a0819f 0x9360a28ad2835f 0x1dd2030c06104c5)))) (q (q (q (w 0x18465e42fb9822 0xc0e53c877e80c3 0x3f72194c5ff15cd 0x67a199c1c90332) (w 0x5e60bf817900b2 0x20da0bfcebf0331 0x209a234c797064e 0x12763eb885902a6)) (q (w 0x36622c6c1531abd 0x2404d45938d1a 0x3ab43f145c3800a 0x176e50687e48ba7) (w 0x207c424831f1165 0x2b9e3468eec941b 0x36e06d821f033d 0x197210fc31f16ed))) (q (q (w 0x20e2259c7df0966 0xe0e4d787b70706 0x21620bcc1790331 0x7d479647df9e0a) (w 0x205460e89bc935f 0x195c29e904696f7 0x14f634782450c56 0x17a2492c37d1249)) (q (w 0x1fb214ec5e1053a 0xd6a2f0c16f02d6 0x11cc1638507125a 0x1874162895c9747) (w 0x39da615c58b13c6 0x1a3c19588ab11d2 0x31565c988b491d3 0xf45af4c758702)))))) (q (q (q (q (q (w 0x2dd65b78b7499df 0x1f0442081e50f05 0x13ac25f4cf79d52 0x3fc00f81c49a63) (w 0xa1c8294d438392 0x1e4419387e49abf 0x2c610b80b09ae3 0x360e71184631c75)) (q (w 0x1b2c51c846519b5 0x30c16b446592d2 0x25a66ea89d485af 0x2f6c496c92d132d) (w 0x364616388549b1f 0x37fa6cbc4730ffd 0x16226d8c63b0672 0x2a9a279c4f31b0e))) (q (q (w 0x11cc3f74dbf8e3e 0x371e305879a8fdf 0x24e26f0c3991c35 0x8fc1a08aa119de) (w 0x152c2a3854f047a 0x1e1c305877c99df 0x37c630587c49bc7 0x37c40e6860b0fc1)) (q (w 0x1eec0e687d69be3 0x378e2a78de31be2 0x1a1c6f8c6611fc5 0x33b26fdc29f0546) (w 0x37ec2a585470486 0x11cc8274ced9eba 0x216441387bb1026 0x205c82087da9c03)))) (q (q (q (w 0x38be31b8f5c9c23 0x38bc2514e3b8cba 0x2d7c3478d0e9c5f 0x314c40f4d0f8cba) (w 0x1db470086051102 0x343c18b83af0dee 0x153c28e82430482 0x37ec29c854b0a8e)) (q (w 0x3842687c35119da 0x24a432e831719e6 0xecc7ae86f70c6e 0xdec68781c903fe) (w 0x33b46fd85390a3a 0x20446a889089a1f 0x1a0c34586569aa3 0x15a46878d508caf))) (q (q (w 0x38bc32b861f0cda 0x37ec14f82a319da 0x18147004d0f8476 0x153c28e8d0f0f92) (w 0x195c30f8dfb0a72 0xd4414f82a319da 0x2a0c2aa87ae9a1f 0x1efc2398bd50f1e)) (q (w 0x153c28e823b0482 0x37ec32b86770a72 0x343c106829f0546 0x181436f455599da) (w 0x3d743638bd506c2 0x14742398bdb0e4a 0x2f7410683510a9e 0x2f5445187da86c3))))) (q (q (q (q (w 0x7843e786f70d7a 0x15541b0879f107e 0x343c1068bdd062e 0x195c33b8297056a) (w 0x14e414f82a319da 0xcc43ed43619bf6 0x7840a08bd5107e 0x20ac3cf883f06e2)) (q (w 0x195c33b8539052e 0x83414f82a31bf6 0x33b45ee8317014e 0x5141b887d28663) (w 0x276441245558282 0x1bfc3a483b51c92 0x155428187250e42 0xcc42398bd51506))) (q (q (w 0x147414b823b0482 0x195c33b861f0a9e 0x83414f82a31bf6 0x33b45ee8317014e) (w 0xdb4239861a841b 0x8343db87bf06e2 0x14e42a7851d052e 0x33b432b86770c3e)) (q (w 0x83614f82a31bf6 0x140a198c3fb0f6d 0x15560a281cf0e3a 0x3d7230dc29707f5) (w 0x15543e9855f15f6 0xad441245558a3a 0x186c32b86770aaa 0xa8c676833108e6)))) (q (q (q (w 0xa7c14b8dfb0a9e 0xc5c71d4331841a 0x20aa198cced0662 0xd84106833107f6) (w 0x37f46fd8539052e 0x24e41f28f5c841b 0x90c106855d15f2 0x8366fd85390a8e)) (q (w 0x2202198c55f1f89 0x155642c83618c0a 0x2b9a32bc68d1275 0x2d7c09f89b701aa) (w 0x1c762ad85548cef 0x1e3e09e82e9026d 0x14743d78cf30fa5 0x391c41e48a39252))) (q (q (w 0x153c28e855d0f72 0x397c3dd483d8e3a 0x391a541c54f13b3 0x18243e34af99252) (w 0x147457c8a8297ab 0xa84134800c97bb 0x2b409e878f1f9a 0x30a40d2807f01be)) (q (w 0x1c72676c145039e 0x33b43de4cf397ba 0x157441e8cf310da 0x15dc2ba85470a9e) (w 0x24a435e871d0ae6 0x2b9a41ec55f12e2 0x157c4b8486d8e16 0x33ce2f38fe299db))))))) (q (q (q (q (q (q (w 0x1edc4ed8e8d13cd 0x1a340a081451baa 0x3a041b649e784d2 0x32ac0d54d0f86e2) (w 0x3aca6a8c51d1957 0x35426fdc78f056e 0x1fc3de8dfb01be 0x37f23dec9e704d2)) (q (w 0x15743c780df1956 0x1c742b985770a3a 0xed2655c07f19da 0x18c2184d51839e) (w 0x354415b8c889bf7 0x9a44f387bd1956 0x15cc2bb854f0aba 0x20f437b871d0abe))) (q (q (w 0x1ef618b83cf19da 0x2c7e6832b023d 0xa847df80030012 0x157c3de80ad04d2) (w 0x152c2a3854f0aba 0xf3c2b985770aea 0x17a46cf89e28f7b 0x16c08f85fd0d1a)) (q (w 0x2b403e84350006 0x23c11c405b8482 0x354341805b004a 0x2d7c17682f1136e) (w 0x1a343de813f027a 0x152c2a3854f0aba 0x157c2b985770aea 0x1f6730893880b7)))) (q (q (q (w 0x16e2ae868f00b6 0x10d611f82430585 0xdd41bd86771db9 0x1bdc6a883b3062e) (w 0x17722f4cc290d7a 0x15dc2a385e9010a 0x1c742a786c50ae6 0x2dc02d855b0abe)) (q (w 0x153c4ec80b72006 0x228c37b8c468bd3 0x1ef63ea87af0fa6 0x4fc5af82ed0ced) (w 0xc045b68a488cef 0x21b2180c26905be 0x9a46c583010d1a 0x3f3476582668603))) (q (q (w 0x9a46c583010f1e 0x1f643b987bd0cee 0x157c34684350bd2 0x151c2a7855b0aba) (w 0x16c38e85730aee 0x1d443048dbc80b7 0x1eda21ac77f0603 0x24e22f4c1451baa)) (q (w 0x1f0c49c46779086 0x1adc3e447d98a9e 0x1fba41ec0850c0a 0x153c2af8dd50a3a) (w 0x3d447187768fdf 0x1414542872301be 0xdec3f7844b0d1e 0x375428e883d0ee2))))) (q (q (q (q (w 0xec2a7855f0e3a 0x2f7437b444b80b6 0x112c3dd877d188e 0x16c01d871d0a9e) (w 0x112c3de87728897 0x1c742a7855f0076 0x180c2ae8dfd00b6 0x25d42ae868f00fa)) (q (w 0x19dc0e787d880fb 0x153c362803b12e2 0x15743478e608897 0x39ba3f7c9390f7b) (w 0x36e241ec239046e 0xdc41e8e6f0726 0x1f43f783cf007a 0x156c2a7805b0896))) (q (q (w 0x2d32436c68d0abe 0x37f409c831717ba 0x21b41c780d50e16 0x156c2ae868d107a) (w 0x1c742b985770a9e 0xf3c2af844b00fa 0x16c3f78037007a 0xb7c08f8a3481ab)) (q (w 0xe3c57389b71ada 0x32147f1470b8482 0x15cc347865d107b 0x243858e6f0812) (w 0x151c2a58577006e 0xf42ad868d0aba 0x1f43f783cf0a9e 0x21b62af805b0896)))) (q (q (q (w 0x39bc1c9803712f5 0x153c01e855b0d1a 0x112c03e87ef079e 0x21b41fd805b0abe) (w 0x243858e6f04fe 0x156c2ae868d01aa 0x15dc2a585470a9e 0xf3c2af844b00fa)) (q (w 0x16c3f78037007a 0x35d202dc97519da 0x15dc6778de10ab6 0x16c2a5868f16ea) (w 0x337408f8fcc80fb 0x3f8a06ac0a7001a 0xe74766407d80fa 0x10240c9834501aa))) (q (q (w 0x15742af868d00fa 0x37842b985470a9e 0x24e42bb805b19de 0x37042f4882a80b7) (w 0x16e3de805a80fb 0x296206ac6090ea1 0x29c120839d041a 0x27844b487d284ff)) (q (w 0x29343f28a590646 0x1f6c28e868f1492 0x102605387d10f22 0x2ee43e9904d0e29) (w 0x1f9426a847312d2 0xefc18b833d05be 0x1e443e884090732 0x37f428e868d0fb6)))))) (q (q (q (q (q (w 0x29f2204c0a70f3a 0x1b1c0d2844b857a 0x1e7428e85030e4a 0x16c13f8409014e) (w 0x151c2a585770ae6 0x157c2ae855b0a9e 0x1c2e2ae8dfd08e6 0x9141cc83bf13ce)) (q (w 0x15cc02d827f0812 0x15742ad85470a96 0x9162af854f0aee 0x19e23dec1cb1fb1) (w 0x3844415836f0282 0x205c441879f0396 0xcf416f82450f7e 0x1a341cc83bf062e))) (q (q (w 0x9fc20480a71bfa 0x152c2bb857300b6 0x15742ad854f0a8e 0x384441542458abe) (w 0x296444189e10646 0x3bdc3cf8a4d0396 0x29c6fe87bf102e 0x27842f4870a86df)) (q (w 0xdbc0538a4d14b2 0x16c13f8409048a 0x151c2a585770ae6 0x157c2ae855b0a9e) (w 0x11cc3de45e98d1e 0x8643c98eb3105e 0x1024122836f0bd2 0x29c6fe879d04fe)))) (q (q (q (w 0x156c2ae855f0d1e 0x152c2a3854f0a3a 0x91602d85730aee 0x1ea213fcafd0349) (w 0x10263cd836f8c0a 0x11cc13f457781ce 0x21c43d480e70bd3 0x2a0c05b81450c0a)) (q (w 0x9147ee851d0aba 0x1c742a7805b0abe 0x3d7202dc55f12e2 0x112405b424592ba) (w 0x19e623985070962 0x1efc415837b0765 0x1afc4cf80e70cf2 0x1af437b86c1129a))) (q (q (w 0x1f42ae8dfd1502 0x1c2e2af8fdd0ab6 0x1afc4cf80e70cf1 0x37f454086c1129a) (w 0x1c2c41f871d8aba 0x157c7ee855b00fa 0xcd4508470b8812 0x1d645da881f169e)) (q (w 0x22047ae824f09de 0x156c3028eb71fc6 0x187c2ae8dfd1296 0x2dc346805b0d0a) (w 0x1d646cf881e8f7b 0x2dc30288811eba 0x156c3de8c1105d6 0x1a1430f855d1bfa))))) (q (q (q (q (w 0x23ba3dec68d00b6 0xdec41d47d18c0a 0x1ef43e887ef8f76 0x157c385855b00fa) (w 0x17dc7f1470b8c06 0x16c34686870e16 0x1342e78a768e17 0x141c21280f301da)) (q (w 0x2be46da8dc306b2 0x1fc435e86eb1252 0x216423987bb039e 0x37f43dd81cf1c0e) (w 0x157c2ad807d0aba 0x9548088c6481db 0x387440f40f38d1e 0x1f2444081cf01e6))) (q (q (w 0x37f407686051eba 0x157c2ad807d0aba 0x25d4301870b06ea 0x3ce66d902681db) (w 0x2d3a076c0ed19d9 0xae407645cf849e 0x38c458f858c8e17 0x1c1c16387bd88e6)) (q (w 0x20bc77b87511922 0x2c00680071036 0x35bc6b48dbd0efe 0x252c3478de10cae) (w 0x15746fe868d00b6 0x156c67680ed014e 0x411c77b46578e16 0x254444184c7041a)))) (q (q (q (w 0x1efc3cf81cb1872 0x1f402d83df0f7a 0x1c2c6fe855b19da 0x157c07680a70f3a) (w 0xb1c32b80b70aba 0x2e5c38f858c8e0f 0x1e944d6887d0f8a 0x324400189f28b1b)) (q (w 0x1a3c383858d1d4a 0x156c676807d1bfa 0x195c05b855d0abe 0xf7c452458d848e) (w 0x1b044a68c990962 0x21fc5cb82c708e6 0x1f42c687a70f8e 0x1e746fe855b19da))) (q (q (w 0x15742af80ed014e 0x16361238657016e 0x205c3da8dbf1991 0x15746fe858d0f2a) (w 0x33b403e80ed014e 0x163632b855f0ab6 0x33c45b890470efd 0x141c256840d098e)) (q (w 0x1afc360899f129a 0x205c3da8aa708e6 0x282c62947078f2a 0x1ef63a386ed132e) (w 0x36d23e2c68d0d7e 0x18ac3bf444b8896 0x1a1c34288830bee 0x265c4fa83750646)))))))) (q (q (q (q (q (q (q (w 0x163438387c50f3e 0x1f46fe805b0d1a 0x1a8c35f86ed0e16 0x29c3ce844b0d82) (w 0x3b467686570aba 0x20ca2c6c55f0ab6 0x1034208882f16e2 0x20dc2638533208e)) (q (w 0x72c6c48bb908e6 0x1e5c41587b7101e 0x112c360894d0b1a 0x156c6768dfd00b6) (w 0x3b4053879d0e16 0x195c05b855d0abe 0x2dc43158d6e8897 0x104441b88330b5e))) (q (q (w 0x14cc18b8323081a 0x203c0e584731292 0x252c3cb882b0f6e 0x33b403e868d00b6) (w 0x1e743858dfd0ab6 0x15742af80ed014e 0x112c1248657016e 0x1ef437182fc8823)) (q (w 0x1f4346805b058e 0x1e746fe855b19da 0x15742af80ed014e 0x104422582490cae) (w 0x1e7c4ad8f468b1b 0x33b42ad858d0f7e 0x3b405386570f3a 0x112c124855d0abe)))) (q (q (q (w 0x1c7c664444b8822 0x1e543da87071e8e 0x195c3ce84110896 0x29c676807d0e16) (w 0x37f402d855b01da 0x155203ec55f0aba 0x15746fe855b0cf2 0x1b044a686bf133e)) (q (w 0x12743028cba81db 0x3b62ad855f01da 0xe8434282f10331 0x83c15d8e891dee) (w 0x20fc0ea8e850f02 0x12740a98817014e 0x16c2ad868d0282 0x2042208c07d0abe))) (q (q (w 0xefc0bc81991b2a 0xe8434282eb05e2 0x3224053881a8897 0x112e4a582fb0896) (w 0x163649d8b8b1c7d 0x1dda2d7c2bb0ef5 0x8f42d780a71a3a 0x2c4c0e4858d0896)) (q (w 0x3b420883eb034a 0x16c2ad868f0d1a 0x1f42af855d1bfa 0x5e4060819881db) (w 0x1a1417582f1061e 0x252c3c982fb0742 0x7643b782bb056e 0x1e643cf88c50392))))) (q (q (q (q (w 0x11242584411814e 0x1b044cf894d0a0e 0x11cc208844b8d7e 0x1e6c3cf879502a6) (w 0x16c347868d01da 0x37f42ad807d0abe 0x112425540ed8aba 0x37f42bb80ec8823)) (q (w 0x3b62af89710aba 0x15de053839f14b1 0x1b8a2c6c1d51091 0x1e7c0a989f50f7a) (w 0x113461c88828b5f 0xb1c7298bc902a6 0x16362ad86050b1a 0x20ec24e81d50e39))) (q (q (w 0x1a342d7858d10b2 0x37f451689f900b6 0x157c2ad80ed0aba 0x1a122c6c55f12e2) (w 0xe7c10883bf0c62 0x1f402d868d0b1a 0x16222c6c0ed05ea 0x194c19e877f078a)) (q (w 0xefc343868504d2 0x1a340aa839f0422 0x406a0aac05b0ab6 0x252c5b943c585ea) (w 0x16c343858d0c52 0xc7441f45af8d1a 0x16bc7f145f78f3e 0xe1c2de8f5c8b5f)))) (q (q (q (w 0x1a3c1e285af0796 0x3b4346805b1296 0x1634315807d02aa 0x1ea465d8de8870f) (w 0x2dc4b886051092 0xf161ba855b0abe 0x16340aa80ed070e 0xf14342438780fa)) (q (w 0x55402d868d070e 0x180c076807d0b1a 0x4dc01c800c81db 0x2406082a900f6) (w 0x3640bc8199033e 0x556319854107a2 0x67c688807901e5 0x82c346805b1296))) (q (q (w 0x1a12079c07d01da 0x252c2ad868702aa 0x82c2af868d00b6 0x1e020aac07d01da) (w 0x352154c83f03b2 0x41645cf43878efe 0x13bc1278589151a 0x1a3c7f184351eba)) (q (w 0x1a3402d894b0ab6 0x5541d180ed0416 0x2fc0cb415580fa 0x3ca1e2c2d5018e) (w 0xe8406b86850c5e 0x3b402d868d0482 0xd1c3bf40f380fa 0x1a3c1eb84f30bfa)))))) (q (q (q (q (q (w 0x1a1c21c894b0ab6 0x3b410584f70b12 0x16c342862900fa 0x13ce07981550d1a) (w 0x16c2798b8b1fc5 0xc0c2fe44f380fa 0xc0e347867b0872 0x1dfc6ec8bb513c5)) (q (w 0x156c1818fe30d1a 0x3cc0aa84f70b12 0xe8c076820b00b6 0xdb203ec07d09e6) (w 0x3a1c17d8dbb1d6a 0x3b61a8868d1296 0x14cc03f844919c9 0x3b43e48263039e))) (q (q (w 0x2124657838f072a 0xa6c1428473103e 0x25c44388881036a 0x157c05b86051fc6) (w 0x156c03e805b0aba 0x147458b4881db 0x1f8c0e787c881e7 0x1f45be80ec82ab)) (q (w 0x2c347ae405b80b6 0x2d6203ec05b0cca 0x18fc56240ed9472 0xbee69b90328537) (w 0xa6a181c3091075 0xbac822429b8672 0x219a1d1c68d0613 0x111446b44f39b0a)))) (q (q (q (w 0x1cac360894d095e 0xdec46045338d7a 0x2ee44d08bda8a83 0x36dc297458d88e6) (w 0x16be19e8cc08a5f 0x254c0bd8b9d0959 0x18be0f087c08bfb 0x28ea1fac3f5091d)) (q (w 0x2c1c521448f97ee 0x7040ab87ec8c63 0x9ce1398e5a8ca7 0x21243c481d90fc5) (w 0x11cc6748fd68caf 0x19ee3108c528cf3 0x5742b18de71571 0x11cc0a985068e0f))) (q (q (w 0x1c2e59982468a0f 0x91a154c2a90fb5 0xfac3d4471d9e42 0x23121f5c7e31976) (w 0x32c238fcb771176 0x3c8c5404793800a 0x2bc23dec7ad0fce 0x15747fd47c598d6)) (q (w 0x206e02d8b208f8f 0x20ce5f68c31180d 0x1eea436c23d146d 0x95c6cd487d8c12) (w 0x228e082879290ff 0x2752452c6050f75 0x91c39348c1862e 0x5640ab873891c7))))) (q (q (q (q (w 0x252608190289277 0x44c62781ed001d 0x138c2c3494b821a 0x297468981c492b7) (w 0x324b4c09503ea 0xc524bdc3970736 0x1401686db06ce 0x1a2c69b82fb1922)) (q (w 0xb41b48b6485f7 0x95481b8c910052 0x2ad464843158c7e 0x16dc159802d0506) (w 0xd9e19389548507 0xda60fc855f1a5d 0x26860fc855f0385 0x37da4d6c4d11255))) (q (q (w 0x7fc69f42038406 0x27863918500936f 0x26407f8a970379 0x27e62b28c4893cf) (w 0x7140e381f7152d 0x27e2505c5650226 0x83c2324a1183ee 0x19a41428d9888cb)) (q (w 0x2e5c1918956945b 0x34141b5495781ca 0x387c6bf436b8712 0x28ee1748194946f) (w 0x290e335816715d9 0x12ba541c15d1395 0x263a542c3df099e 0x244c2d58c611402)))) (q (q (q (w 0xc0538b93181e 0x2a9e04b82870b1e 0x2ad6015802511cd 0xa1464b8a3f0cb1) (w 0x2e0255cc68f0d1a 0x24bc7684ac58cd2 0x1b413b4ae79eda 0xd642828291008e)) (q (w 0x1ae4376899f030a 0xa143348a3e808f 0xce431d830e80db 0xa4631684a684ef) (w 0x2572187c68d1781 0x40461e4a3f85be 0xe340ad8c0695db 0x2be61368bae95e3))) (q (q (w 0x3d2257ec2571b01 0xb145f64b13842e 0x29c4ba4b218282 0x2dc61208d5e96db) (w 0xe9a5b9c1d31d09 0x34cc0e143a7853e 0x600081a496eb 0x1e925bec6691225)) (q (w 0xb146cf47a59b8e 0xdf458c8b76972f 0x2e762428cd89633 0x152c5d7c0ed1eb9) (w 0x40542334bdd8aba 0x10dc31c855d1f46 0x304635189f4981f 0x30a60ac81570459))))))) (q (q (q (q (q (q (w 0x147e28f852112d9 0x1e2a290cc030eed 0x143444f47779c96 0xe2c60386651402) (w 0x16c2b3450d90e6 0x5d40b686ad1666 0xe2c603805f149e 0x1f5c552885a8d5b)) (q (w 0x398c2638aa48f17 0x4ec263878b12e2 0x3cc29c821d08b6 0x239c03f81ad003e) (w 0x1ab41178ab504ae 0x99c171850d13c6 0xa140a0818706da 0x29c4398cd5180e))) (q (q (w 0x72415e838b0cca 0xae410c8cc5077a 0x3cc0368fe281e7 0x29c30d82b90432) (w 0x61e07f83fe81e7 0x8663d480e9103d 0x8763d080e91ab9 0x223c10c88eb0bd9)) (q (w 0xef62d18e8e8717 0xb42286c0e50811 0x14e431345a385ca 0x1ab62ae895a8bdb) (w 0x1e2e0a583811b1d 0x3aea3ebc0f51bf9 0x21ce07a81531d8a 0x18dc2de83f90b69)))) (q (q (q (w 0x130434784bc92b7 0x138c5dc8dfc897b 0x13745df44c1898e 0x5bc4bf44dd8c72) (w 0x25664ac8e84949f 0x2e822e8c5d11075 0x1cac36389531fb6 0x164a599c0f50e6e)) (q (w 0x382c5d04c0384fa 0x30c607a807f1d4a 0x3a52623c4c70959 0x107c02e8cdb00ce) (w 0xadc6a94c4988c2 0x296a635c2bb18cb 0x33fc2bc805b0d1e 0xcfc7658cf2990b))) (q (q (w 0x9b42bc8e6d0d1a 0x1004233842f0872 0x21b431a4401990a 0x2e2468a4c8580b6) (w 0x16c3478dff190a 0x1dfa200c40119fe 0x32167f18b89856e 0x2ed4200855b067e)) (q (w 0x2e2264cc5791eba 0x15e47ae8bb50ab6 0x336a5c4cfe30802 0x32646ff8b890c5a) (w 0x10042bc8e6d0d1e 0xfae1f588488803 0x2e262ae868f1ea1 0x156c3468dd91fc5))))) (q (q (q (q (w 0x91c13e85f89933 0x10e42178b891932 0x18d41388a4b08ce 0x15e4736868d14b6) (w 0x33fc02d868f1706 0x1a3c08d83488bf3 0x46e134855d0abe 0xe1a14cc299146d)) (q (w 0x15e452682bf0ab6 0xe1e2fc80b70d1e 0xe1c08d82b70bf1 0x46e20085791cda) (w 0x220440f8deb0f91 0xe1e3f188b50f52 0x121c06481990c0a 0x2dc66d84a708da))) (q (q (w 0x15f42ba805b0ab6 0xcb417382e91cda 0xbac2af84010aba 0x21b2243c5790236) (w 0x46e243811b067a 0x361c17f825515c1 0x1a3c2bc811b0cba 0x3f8c5d689c2890f)) (q (w 0x155a253c05b0ab6 0xa143bf8d271382 0x156c346806d11ce 0x91c4f185bf0b52) (w 0x196c32e8487094e 0x121e34785790236 0x75435e837d1c0d 0x21243d483eb106a)))) (q (q (q (w 0x37f43028971116a 0x157c02d855d090e 0x10062ad80b70802 0xefc14f82ef1e25) (w 0x196c2be8401149a 0x2dc34785790236 0x1dcc0ea876e8237 0x7ac0ec87908803)) (q (w 0x367c50644018802 0x23d41628f5d062e 0x22d465d8835150e 0x177404281d90c0a) (w 0x46c2ad80b706c2 0x25c405b900300b6 0x21443944878abe 0x20d43c4881f0b16))) (q (q (w 0x3f8c3028dd91102 0x15746fe855b0d1a 0x121c52880b7014e 0x121e2af897100b6) (w 0xdaa253c5dd0ef9 0x195c3e48141058a 0x2e847a181ab05fa 0x2a3436386e90492)) (q (w 0x2fcc30b84670e9a 0x1ea407a858b1ae6 0xa14453881f145a 0x1a3c73084870d1a) (w 0x129c2ae8dfd160a 0x2147f1855f00b6 0x11cc3058605094e 0x1814459855d1bfa)))))) (q (q (q (q (q (w 0xa04562436b8236 0x1a3412089c10503 0xdac2ad83608af3 0x6d21b5c0b719da) (w 0x121c05b836b0c0a 0x17764708a46890f 0x156c7f18c031385 0xdf41ab45f980b6)) (q (w 0xdf41ac487382a6 0x264c13a88351976 0x3f9c15388490bce 0x1ea43e48c4901b2) (w 0x1c643918b091636 0x185c3a6874b0d52 0x22d44598d7308e6 0x18147f188711102))) (q (q (w 0x17e42c5859d19b6 0x121c23080b719da 0x1a342ba857d0236 0x46e02d855d0ab6) (w 0x6a422684471535 0xa9e07384d10a66 0x121e22c86e51d09 0x1d5a2bac08f1585)) (q (w 0x1d5a2bed0090fbe 0x38522ced0091e16 0xdac2c445f98c62 0xef4186436b8b06) (w 0x90411e868f05d6 0x35a42cf85b085d7 0x36a2cfc68f0eea 0xf442e28339136a)))) (q (q (q (w 0x26946fd841f0796 0x264014850f02ee 0x1b6c1188c07036a 0x8ec61e80a70d1e) (w 0xa8414f82b70bc6 0xa8c34685e700c6 0x36e12a827d0566 0x18742b7847310ed)) (q (w 0x1bdc37e876d0e66 0xe0c67b8743076e 0x6cc6fe845b032a 0x2fc491855f0ac6) (w 0x36c6dc85c3018e 0xadc14f82a10b16 0xa8c13e82b30bc6 0x2db412a80a70d1a))) (q (q (w 0x30f416f8317058a 0x5de477883481b7 0x3dea1dbc4f91c65 0x328400645c583de) (w 0xc4c5c28337065a 0x178e08580090c76 0x34ea318c0991415 0x371451646e583ee)) (q (w 0x5a40b6822f0462 0x2ff47f248e1850a 0x2386142866911c2 0x23d62b28b7d1eb9) (w 0x23d42b289130c0d 0x1d9618f876491eb 0x2a47ad03511e9 0x1082491c2bb056e))))) (q (q (q (q (w 0x26960b5866708fe 0x1b3a51bd0130ecd 0xc746fb8141058e 0x15947e784091f6e) (w 0x1b3e08181c911ea 0x313c0f58969001d 0x43408986cf1a76 0xb0a367c1c90aca)) (q (w 0x7244fc8237046a 0x292e04c8097012a 0x12fc0648f9d1969 0x33dc7db840909ca) (w 0x25404b80991496 0x72436781c1038a 0x8aa367c63d0aca 0x292e2b28cb9131e))) (q (q (w 0x294612385a90b1d 0x15ba543c2871ab5 0x212c3e58525127a 0x396249ec8371122) (w 0x2b0e29284cf1816 0x1022570c2170a19 0x2a5449b4b0583de 0x2eb654a8f3e970b)) (q (w 0x2e7a5f9c50b0979 0x300e1e883cb09c6 0x20225a8cb510a21 0x31261eb8c0b8876) (w 0x127c63080a11845 0x70462483d109b6 0x14ec51285851342 0x2860fc855f02ba)))) (q (q (q (w 0x127e813811b1c29 0x2d6a483c9071541 0x40924d0c0d90322 0xec5fb80790156) (w 0x2a844d081368157 0x83c2a449a180f2 0x2d6e18b89b08a93 0xe5482f84391825)) (q (w 0x5047614c1380b6 0x32ae2a583d69933 0x20943db81e91059 0x32e669488769963) (w 0x20ec325cae90c95 0x192a574cbfb10ce 0x172c216464b863e 0x1acc386874f082a))) (q (q (w 0xc7c18e80d10d62 0x12416e80b508e2 0x2f6c28287cf0852 0x1d2437b81850306) (w 0x1bbc37586bb0e46 0x52c1bd83570de2 0x6417b4049858e 0x2dec387401985f2)) (q (w 0xcec1a0800a816b 0x24dc0ed800e81a3 0x2d415a8da28307 0xfe462642dd857a) (w 0x1edc33c87ca87f3 0x16343cf44158f7e 0x131c20a81cb0f2e 0x7242318fe9178a))))))))) (q (q (q (q (q (q (q (q (w 0x2fa4286805b14fa 0x3cc6fe81af014e 0x147449c81a11fba 0x10560d081af0a72) (w 0x10b63d181cb0f85 0x10b420a8cdb0d95 0x29f40d785470a96 0x39320d7c1a10392)) (q (w 0x6bc2a784159fe6 0xc5c55e41af8342 0x419c56382c71772 0x3cc3f188351102) (w 0x2ee44788780885b 0x118e38c87331aba 0x3722238cf351059 0x118c2688cfb067a))) (q (q (w 0xc5c23889f50dce 0xad415e83bf04d2 0x3cc1cf81c9085a 0x37f40538be901d2) (w 0x153c2a284090d63 0x181477846b3835e 0x2c1477246bb9076 0x1aec420470d8a9e)) (q (w 0x1ace2a786b30e1a 0x27e452e8a950fd9 0x21042e286bb8aca 0x153c0e48e4d0812) (w 0x306c66b45c58d66 0x1c360538a59055a 0x7143a7c94b126d 0x23c62b281c91416)))) (q (q (q (w 0xe7c2c886390e19 0x1314591874e8e1b 0x153c4ce88f10e1a 0x284424285650aa6) (w 0xaf456385450aa2 0x1e122a8c1c90d66 0x1c3644487a303da 0x319c02b8a3b16e9)) (q (w 0xaf4386855102b2 0x7242b28a11158e 0xb741cf86b30a9e 0x30d202bc54f035e) (w 0x15945c241af821a 0x15940e48d3b13f2 0x17147c181ef05bb 0x1acc02b8e4d0812))) (q (q (w 0x7bc31740578a9e 0x154469a88408aa3 0x3ccc42345518812 0x20ec3058609108a) (w 0x140c5908e3e8b8b 0x2094374899f05f2 0x23dc2c6871b0e2a 0x17145f4870517d6)) (q (w 0x13b451c8dfd08e6 0x77c3bd8979098e 0x1ee43cc86771212 0x3f7428e866d1086) (w 0x14e42a5805b0ad2 0x1f0a2e2c0570aa2 0x70a317c7a303c2 0x2547e080ad00b2))))) (q (q (q (q (w 0x101c66d805b0392 0x15447ee862f1c52 0x171431789391f5e 0x15c2a885470a96) (w 0x2f2c092858c80b3 0x162203c14b01d2 0x77c3cf45c5857a 0x1de2317c7810f7e)) (q (w 0x2fa46fe80f3080e 0x24e45d781df014e 0x16428e81df0f0a 0x14e4317854b00b6) (w 0x14e45ee467780ae 0x19dc3ec80570f86 0x19f42de8a9e8d67 0xc5c19183bf0f96))) (q (q (w 0x131c30f8ba88cfb 0x36245dc8e490f96 0x1b9c37187190e8e 0xb1c7ae867d13ea) (w 0x37f407980e90f6e 0x72433b87d90d66 0x18bc02c80a717d2 0x102402b85390b8a)) (q (w 0x1e840ef87c080b3 0x1714317cdcd0f06 0x318a02bc05700b2 0x146c81481c300c6) (w 0x198c02ccc7f0ac6 0x3cc41681411972 0x16463e89ec80c7 0x372202cc6630ac6)))) (q (q (q (w 0x22341e083410676 0xdd42e6861f077e 0x265c1ad8e491d76 0x1c9439086a90e92) (w 0x16443b847317b6 0x3cc41682c700c6 0x15c28e81c91bfa 0x1663e080a717d2)) (q (w 0x331a031c33b0ff9 0xe741cc8dc90316 0x40c8148063077e 0x15c0e480590aca) (w 0x3c0c0f38eb280b3 0xe741cc82b900c7 0x26f402c81c9077e 0xad4031418b99ee))) (q (q (w 0x1640c583410676 0x16602b8cf7137a 0xad4031c2b91e29 0x15c02c8de10317) (w 0x17160b68c3a8783 0x32ac48781870469 0x19de2a381c9047e 0x322478181e51d65)) (q (w 0x5b469f85c48cfb 0x7243328a750cee 0x19f402c805b00ae 0x163c66a46b38782) (w 0x6340e043a5874a 0xe9433b870581f2 0x9941a386331be2 0x13d401e8b5f0d66)))))) (q (q (q (q (q (w 0x72433e823f1956 0x1642a3805b00ae 0x8f4161403d8782 0x8da01ec03d0782) (w 0x61a11fc2410e0a 0x8344e64187800a 0x8fc00483ff0202 0x243c2018b5f030e)) (q (w 0x9041218cab09ea 0x15c0e483c1007a 0xf602c854700b6 0x61e01e82b50d89) (w 0x292477b8679105d 0x64c1a2833b1aae 0x378c0768dfd01e6 0x16c28e83cf0806))) (q (q (w 0x724677854b0a72 0x1b140538be900ae 0x1642bf8187007a 0x25c40e6878481db) (w 0x2c4a0c3c7d91272 0x1b140c383cf01da 0x16402d854b007a 0x1814531403d80ae)) (q (w 0x152c2a3881b10be 0xf402d8057160e 0x3b673d813880b3 0x2a520c3c67f1425) (w 0x9b46a941938aca 0x2646458936841b 0xb84168423f812e 0x29e419f829c8487)))) (q (q (q (w 0x187c2c588630cb6 0x314c75d840d0b96 0x1a344cf87470a02 0x158c42c84730d1e) (w 0x4e40db8dec853b 0x35c5df862d05de 0x1a3c32d855f0ac6 0x9da1d2c09518d6)) (q (w 0x2aea1e0c1011cfa 0x2d7a076c1fb01da 0x4ae252812b05e2 0x1a3c04a89bf18d5) (w 0xaac6a78fe2879f 0x1974346825b0b52 0x2944118425b8d1e 0x18b412d8a411922))) (q (q (w 0xec1e78241177e 0x3e407f812b027e 0x197432d83c101da 0x1a3c0fd80950aca) (w 0x4ae14c8dba81db 0x1fc412dc84f0035 0x18041c5860510b2 0x3ca43028d028533)) (q (w 0x3b941e0cdfd0532 0xffe05385a5079f 0x1d0c0fe81c90aca 0x13d62af856303ee) (w 0x151e31583991ddd 0x1a3431b833d09ea 0x13d60fe855f0aca 0xf4c0d9854b9aaa))))) (q (q (q (q (w 0x15fe0fb855f0ac6 0x1eec42c8be710b5 0x19de1c586030c0a 0x158c0e480a71bfa) (w 0x157c67d80f303ee 0x15fe2bf81fd0aca 0x1c643998cfd0439 0x26b42248ac28cfb)) (q (w 0x206441087b50f2a 0x6847538a991026 0x157c3a185651bfa 0x29c14c46b38ac6) (w 0x291c44842998e86 0xa644498a030f42 0x1694359867d0eb6 0x29c6fe855f0ac6))) (q (q (w 0x8040fb81c90aca 0x355214cc57f03fa 0x1a3c14c84f51a36 0x6cc0fe855f0aca) (w 0x33ec736854a8533 0x7f42b28299098e 0xf3a14cc55f0366 0x1d0c1ff43cf8e86)) (q (w 0x18bc2b1855f0aca 0x16bc75543ff8abe 0x1ffa27ac2991b4a 0x13d4448854b8c42) (w 0x1824416888d057e 0x224c3d08473080e 0x222443b885b0f82 0x157c3a185651bfa)))) (q (q (q (w 0x29c5f483ff0ac6 0x167443344078c2a 0x29c2d283c08aff 0x158c2af87430aca) (w 0xafc27a4407880e 0x13d43c5882c89eb 0x1824446854b1122 0x1f0444987a108e6)) (q (w 0x222443b881910b6 0x29c6fe83ff080e 0x158c2af87430aca 0x101e15a843487ff) (w 0x15ba27ac2b91db6 0x224c3c68cf903ce 0x16be4cb8be88b3b 0x1aa4395859d0702))) (q (q (w 0x2f6c0a587251252 0x29c4ec859d88e6 0x22043028ea08c2b 0xaf430186150c5f) (w 0x6843a183ff09ea 0xa642b28dfd0abe 0xae421a43ff8ac6 0x307433ec2b509eb)) (q (w 0x152c70788ae8d67 0x182440e87a70ea2 0x158c6eb80a708e6 0x3742382c5651bfa) (w 0x36f42398e0f0a96 0x1c1442c879b1026 0x15940538dfd0ac6 0x36942e74705a01e))))))) (q (q (q (q (q (q (w 0x158c35982470e0a 0x22022e7c3ff056a 0x1b9c38c84631772 0x2fa420480e913ea) (w 0xaf467d83170c06 0x1dfc7078d4515e2 0x1acc15a85cf0572 0x15940538dfd07fe)) (q (w 0x10221ffc5630abe 0xad415c843517fe 0x173e1ff82990ac6 0x10b44fa84630dcd) (w 0x180c5f4867701d2 0xe8c67d8057057a 0xe641df8317067a 0x48407980a71bfa))) (q (q (w 0xd0e1a18406885b 0x101e2b18ac70aee 0xf647ba82bb08e1 0x9c42da8be90cee) (w 0xd0c1a68cfb04ca 0x3cc0538dfd062e 0x157c21684070d1e 0x4840d085630aca)) (q (w 0x99614c83ff0b9e 0x9941df839d09e9 0x157c2b181a1085a 0x173c2b283ff0532) (w 0x1cac59384aa84cb 0x9c63908929129a 0x140422184491819 0x2a2a14cc47304e2)))) (q (q (q (w 0x27d428080ef01ee 0x1bdc239817b1252 0x258440388ff113a 0xa6426784cd0992) (w 0xa621a1c55f0aca 0xd0c425834d899e 0xdf448e434384ca 0x20644208891058e)) (q (w 0x157c195833f0686 0xe76239831704ca 0x32442cf80db048d 0xcd4080825512ba) (w 0x36e2b2868f16ca 0xcd62af83431cc5 0x6cc218819b1cbd 0x167414f82a10372))) (q (q (w 0xa8c15b82b30bce 0x1a3413e855f0b1e 0x275c75d419b8ac6 0x92460283439882) (w 0x9f42c9858b0336 0x15946fe85630efe 0x36c19a83471fc6 0x15946fe8317073a)) (q (w 0x36e19580da8337 0x157c0cd85231cc5 0x66e2b183611aee 0x248219ac7450cf5) (w 0x3b243be8b771442 0xcd44338df3056e 0x204c43487df06fa 0x66c42c885b1076))))) (q (q (q (q (w 0x9942af856301b6 0x10242b28dfd062e 0x162c1a140db8c06 0x3f8c440881f194a) (w 0x15946fe85630c0a 0x37ec71682468337 0x66c12482b30b62 0xa8c34186870ca2)) (q (w 0xce476585630d1e 0x25bc1a3833f062e 0xb0a0cdc68d06ea 0x25bc0cd8d53012a) (w 0xcfc132868d06ea 0x158c21a419b868e 0xebc4e38c52866b 0x18144248881103e))) (q (q (w 0xa8c14f86830c3e 0x9942b1868d066a 0x15946fe83170336 0xdbc1a3833f0672) (w 0x2b920cdc0db0c06 0x110c22481bd01be 0x9c428185010282 0x223c4408d4d08e6)) (q (w 0x158c2af85650c0a 0x14740fd8095066b 0x321a1a1c3a310da 0x25742cf82a3053e) (w 0xd0c1a5810104aa 0x37f4132868d04d2 0x36c0cd836f0aca 0xec41a9861c8337)))) (q (q (q (w 0x1cac2e586ff0eda 0x2acc00d892b0e6e 0x6e26784731cb2 0x262c55d806f1d45) (w 0x1e3a037c0951c12 0x1bc0db80e11172 0x25442f82e705d2 0xaec596803b18ca)) (q (w 0x7247648eb9012a 0xc5c2d2851d0036 0x1fc42b1885910be 0x99441d885b109e) (w 0x7cc1e2401b8abe 0x1eec150810112ba 0x9a45928dbd0696 0x219c267801b0746))) (q (q (w 0x158c42c85651bfa 0x157c132883b10b6 0x2e2c28e829c8037 0x3b241da8fe30df2) (w 0x157c2fd82b716de 0x1be132883b10be 0x3ae43dd85250091 0x37cc19c881300de)) (q (w 0x216c41d879b0036 0x36c336819b10b2 0x157c2b28dfd0c06 0x6e18b82650ac6) (w 0x10341b889c11fc5 0x24a428185010282 0x1f7c13c83b50dee 0x21641c883931d72)))))) (q (q (q (q (q (w 0x269a024c83b10b6 0x1242ab83710372 0x157c3468dbd04f2 0x158c42c847304ca) (w 0x30043dd40498f56 0x5040ad84cf1d72 0x12419f89db10ce 0x1eac3cd847304d2)) (q (w 0x157c346885910b6 0x6c18b82650ac6 0x14741d187428093 0xb9c1208bb680df) (w 0x36e3468c97050a 0x3e4c49a834d1319 0x15942af903d1312 0x91c03780db10fe))) (q (q (w 0x37f44c3815b050a 0xb9c16f89db192e 0x1594347868d067e 0x269a037c55f0ac6) (w 0x35206dc95d06ca 0x36320cdc279050a 0x354a0cdc19b1c82 0x36c0cd83d30c36)) (q (w 0x1a340ad81b70372 0x157c13482650ac6 0xf4c74640db80de 0x9a41b885630336) (w 0x1a342af826500de 0x3334006419b81b6 0xb4c0cd83911ad2 0x1bc13485650d1e)))) (q (q (q (w 0x1a3406d837106e6 0x95414f859e8337 0x1a341b983710336 0x36e06d806f04d2) (w 0x9e46b48ccd1b75 0x1a3c134806f01b6 0x6c024836f0aca 0x1cac4a984108037)) (q (w 0x126239856d1256 0x26fc0fd83a501d9 0x331c161406f8d1e 0x239c04a81b3053e) (w 0x93c6538d6e81b7 0x2ff41b980bf01b6 0x8c481e80f904ce 0x1a346968285197a))) (q (q (w 0x36e2af85650ac6 0x3f8c13288e70132 0x3b63468aed0b8a 0x3f8c076825701b5) (w 0x1a3457685c504ca 0x3b67cb87ec81b7 0x36e00d80db0811 0x3c49b81f10fd9)) (q (w 0x11cc13885028337 0x3dc077873c84e3 0x1c643a484b11d76 0x1bc437784130892) (w 0xb1c239835b1746 0x3a842b18360853b 0x3cc43e442d38342 0x182414e42e7906a))))) (q (q (q (q (w 0x20b440c8cb90687 0xd1e3fd885110b6 0xd64163837b1021 0xfcc39286a906b6) (w 0x2764301834d8296 0xd1c13a8dfd08e6 0x2bb42b185a504ea 0xb4c132801b0abe)) (q (w 0x159409080db1bfa 0x32942c9435383e6 0x19741618fe30b52 0x112441343598d1e) (w 0x2b0c2678f311256 0x24f21b2c52508e6 0x1244134393997e 0xe4c1ac84c71e62))) (q (q (w 0x2764292847306ca 0x37f4132801b0093 0xb4c2b2812101b6 0x2ac415981f30392) (w 0x6ce2af81b306a6 0x1f0465c837b1c31 0x210441688190f06 0x9942b181f30366)) (q (w 0x6c2af8aed01b6 0x157c77241b38242 0x2ee4263835886a7 0x37c17e86e70e32) (w 0x8ac0ac81bd06b3 0x2ac4704824904ae 0x37f4132801b0566 0x6cc16985650242)))) (q (q (q (w 0xe4e43682d086cb 0x34c06684f10901 0x3362b2856301f2 0xabc1cec2311921) (w 0x15943478099012e 0x6f412483588747 0x3341d182b31562 0x6cc16985651bfa)) (q (w 0x6c06d8aed0726 0xd92066c2650242 0x122066c0cd0372 0x15946fe82b31562) (w 0xb4c09080db0036 0x9942af8cf706a6 0x1c8c1f989d88093 0x32442c58ebb0e96))) (q (q (w 0x1a3c4f38049055e 0x37f416984730ac6 0x6cc2b2812101b6 0xfe45cc404986a6) (w 0xe8c0698139026a 0x1a3c04c81bb055e 0x7c422c8a048373 0x1fb4267831f11fa)) (q (w 0x56449d800f0fe6 0xd9626784f286b3 0xbf437387191772 0x95c1ac81bd01be) (w 0x6e41598e090492 0x157c1638049019a 0x37f416982650036 0xd4c0d985650242)))))))) (q (q (q (q (q (q (w 0x6c5768be88093 0x36c30180490242 0x2a1c61f40498242 0x48406d8602819b) (w 0x35c01a8eca8373 0x187201ac139027a 0x1c6c3a684ab1d3a 0x2fa4163835b0d52)) (q (w 0x3321a9c473098e 0x4e405e817d006a 0x1941458d2d06a6 0x1a3c34681bd0282) (w 0x37f400d8aed0ac6 0xb4c2b2812101b6 0xa5c15682ab04ea 0x3e407f80cc806b))) (q (q (w 0xaac15681b9006a 0x6cc2b2868f0092 0x2ee41638648806b 0x2f52024c4c717d2) (w 0xd343dd8735050e 0x6ce13a8473068e 0x6e66e984cf1ba1 0x6e413e82f30efd)) (q (w 0xd5472483750c3e 0x1c6437687471772 0xb1c17e86e70dc6 0xd40378be904ea) (w 0x158c2d280490366 0x37c1698dfd04ca 0x6c57680db05ae 0x33412782490242)))) (q (q (q (w 0x159407c81bb01fe 0x373a0d9c55f0d1e 0x3fc0d987eb050e 0x6ce09080db01f2) (w 0xd40fd80310279 0x8b20dcc1210036 0x2aec09c8065017a 0x6e401a81fb012a)) (q (w 0x6e60d981210036 0x1fcc11186f50685 0x1ec41a141bb8fd6 0x2e8c1a683c30f76) (w 0x32cc559422388e6 0x55c1a382231962 0x11cc0a080650376 0x25455d41bb84ea))) (q (q (w 0x16940dd80350447 0x36c6fe82650ac6 0x131c0d982d30aca 0x157c57681b917d2) (w 0x279a0dcc1210036 0x31ac0fd80311d2e 0x6cc0dc8099006a 0x1a3c2b28ccf0ac6)) (q (w 0x6ce09080db0036 0x6e604c82570565 0x6ee70481590455 0x207c0bb892d07e5) (w 0x3aea13ec8350f92 0x204c75c87ef1282 0x9f4302883b104e 0x11cc7f18a010b16))))) (q (q (q (q (w 0x3b0479842978282 0x209c75c87bb017a 0x9f414b860502fa 0x2aec0a081bb1dca) (w 0x26520ddc1fb08e6 0x204c6258e710fde 0x181413e4297904e 0x52c72f42d788e6)) (q (w 0x15946fe82d71dba 0x157c34682971dca 0x12476e42978ac6 0x65c28e833485af) (w 0xb5c0378d230152 0xacc12485651bfa 0x2782037c0d703f6 0x10fc373840d0a3a))) (q (q (w 0x312c11582fd0aea 0xa5c06b806f1026 0x6ec06f80f9036e 0xacc124803518d6) (w 0x1a3c66785630d1a 0x11cc132801b15da 0x48406d8dfd05a6 0x157c0d981b90aca)) (q (w 0x27647988ee48037 0x6c04a803480df 0x3cac29283c08037 0x37f4239806f1dca) (w 0x1c4a01ac6030c5e 0x210440c821d063a 0x216a037cdfd1f0e 0x3bd43c140a99a06)))) (q (q (q (w 0x1be03787a081b7 0xed20d9c60520cd 0x3a461288f70bee 0x1cac4a987370dfe) (w 0x6cc05441bb8ae2 0x6c2b2855f0367 0xa5e2b28dfc843b 0xb4e37f8b671879)) (q (w 0x309439b80df0432 0x22043d488490ae2 0xb4c40942d7911e 0x30940dd873701be) (w 0x216c41d879b0ae2 0xa5c16b860510b2 0x3e1c2b2856308b6 0x8742af82650036))) (q (q (w 0x111425587808377 0x254c399857108b2 0x8761da86f70dfa 0xa5e57e82311979) (w 0x91c5e3887f0471 0x17141c78c8d052e 0x333c63585630d1a 0x6ec04a868f0aca)) (q (w 0x7240fa803485a7 0x157c2b285630342 0xd62a8803485af 0x2cb4546803301c1) (w 0x6e443f85d7142a 0x1a347f1823904ae 0x2543478ccf18d6 0x6ec01a815702b2)))))) (q (q (w 0x15942af82650036 0xce0d085a50ac6 0x38611885d70371 0x30641558b431659) (w 0x18ac187868301c2 0x5640ab8033178e 0xb5c0de80350742 0x1a342d281a105a6)) (q (w 0x6c132855f0ac6 0x1a3c2b28ccf18d6 0x16da019c1bb012a 0xca415580790046) (w 0x1a3c3468d991386 0x3a46084023856e 0xb1c1ad84090dde 0x1c3))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26125345419253054536899987026500122338348176130054),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,93702598165047054264844328),(13,127008559587481),(17,343043676614478387821798958033663641657486),(19,9076635854410903314567),(23,9076843046387410714824),(25,9335092955418717315222),(26,304930057413638557761321487097351866466334),(30,1139532212229767201),(34,2535548817783202240660741470543901),(35,567608602161276519391595796357003050434577),(36,65590940738811861810855958),(37,999886538786676871),(41,9187586552977241415861),(42,262472910368757936162890727455),(43,139103053217825),(44,1139534415615197217),(45,16980386015),(48,9224430507026653077673),(49,12953485484),(54,134705946517685),(55,4543799557759718319609710350434392),(57,58337054090517623562469515),(62,139103321940151),(69,193138594659002634868287946758),(72,7932924198398517723281),(80,564568668072138013715230597272),(81,900812294048522374),(82,114910240563337),(83,1581239),(84,1008923974476439630),(85,564568665895151981096003018889),(88,76473708702630280034787481),(89,708186330525489717430808944659),(90,1008905832937685025),(91,15101321294),(102,609136322690466510438441009286),(103,871585958027008451779867836448),(104,8412584594056007590027),(106,1053941280395296847),(109,8264825971336050040848),(110,995394484165582994),(112,45942391144567902132584474),(118,58034195383254618657792033),(121,139102583791803),(135,968374535333167216),(141,15101321425),(142,557137702331033461370897154182),(149,75264044855601973286994080),(152,616568496804060427642066960529),(170,711654510548230177),(187,864793393506418749),(188,4462669911486872350414054800654482),(189,3383607),(191,5111711971772808855189187672096916),(193,67705232996282978609143839),(195,626469296924555358384399278227),(197,1581236),(198,4564091871487704361947860422541448),(201,968361891486376071),(205,67706930105748257946779681),(209,9298276025714439290973),(215,8265109706363072757856),(217,123159664853081),(218,12550856816),(220,127005002817671),(221,127008559587472),(241,702645112270495777),(257,1013431972620615825),(262,1049464069583896718),(268,819738702582046743),(270,4421921849647076486408004748902432),(271,96718677800160054364004384),(273,716157013416132753),(275,32040223802813787805122570),(276,194620672491619),(277,91819019944070),(278,94018043199622),(279,98416089710726),(280,124804368777350),(281,14905419600110310195234),(282,92918531571846),(283,95117554827398),(284,99515601338502),(287,8265006123571307733025),(289,103916332564659),(290,12282380438),(291,1917155),(293,1324114368224616454),(294,29319845736435318991872029),(301,17614339990117884059277381986131656736),(305,129205167005838),(306,127008559866015),(307,1126003273486385299),(312,29319845736440270485577754),(313,128102769434758),(315,1121496924475826326),(318,3894683212607615563933250237382682),(319,27808651527870649867649046),(320,8670816494189987397805),(321,609136323133260425802380664974),(325,1053944578930204810),(328,75263749811297729922900116),(331,71032915280009050729881738),(332,37782510945688660766023759),(333,1121523313090437255),(334,144296673077338865563708195187393875427354),(339,29319661214943689786515481),(340,8043645194136902647841),(360,102266796671155),(362,102266662445202),(366,67707778714529591037001761),(371,460560846853634004508767567904),(373,1103504516534673574),(381,9261305974176143990950),(383,1121499123901980838),(384,128654941454504),(385,864778000074915873),(386,11807051219843796566048),(387,2398346963154150572054),(388,1139548159443673269),(391,9335174020214560358581),(392,9076626847212990808115),(394,8523413697629752058015),(402,1441218405574451232),(407,12618009843414642122777),(408,1013430876934234265),(409,544751652661596248284513599521),(432,14630469711),(434,136345952133207),(435,37783396384898398629863446),(436,1013410532143898771),(437,8302025743846790660240),(439,10201194520),(447,6369414459848823588067810228781066),(449,1135009371148263485),(451,623987672972327153182689853522),(453,4543799548086983461989387053228064),(462,74357461265923337578692742),(467,1135012671898730676),(468,76169447916704787734986908),(475,75263048690874751508447377),(476,1876047),(477,16913318012),(478,134702188298408),(484,10884029409635961733186),(487,5111721883152173992399604131086368),(490,1139531116678127770),(493,3579060206902842753046),(497,9076798001594171072659),(501,708167596012793995239099334743),(502,65289927305007554123473030),(506,136128400686889749762659555718424179056646),(509,1139513522277163178),(512,711652313672458273),(516,1245208),(517,65289669010057027776749704),(522,123155906756641),(528,5071174398127919812001342900322442),(536,121510666264714),(537,309514329630169990502728065046),(538,1004422575752052904),(542,9187586552976435912857),(549,86743785256629311283347478),(555,119853277724753),(557,15033565265),(562,8412728729587934273681),(564,9150422813657874776121),(565,9039909001650465210507),(573,12483174458),(574,76472970792323388858949779),(579,29319845682366284872990737),(580,10884029392041627942946),(583,68917073752780512165093533),(584,203426094538802),(587,1108007568822165639),(589,616568497505045712391198146712),(590,981886983951990811),(591,8412728728487684415633),(593,616568497062287809880083726488),(595,1179664),(597,1540281106246066246),(601,616568497062355380919139238057),(602,1121530462063755417),(603,14564253847),(604,37781108803955435071840278),(606,972895731106496662),(608,12618694466434170052630),(609,9076798002144061022343),(610,609135416291474911569611686038),(617,168796671290074395025922142542957067337753),(620,9335079445721829810321),(622,76473745596112928889045173),(630,1121521666642092236),(631,9335110972568892022937),(633,2031736),(638,614086269754220188250242482320),(643,12765556774406822780959),(645,14832787611),(646,83566574952471),(653,75566055066689030155616402),(655,117269494288334069109948482),(656,819734300642762767),(660,122408351372412926619615298),(661,16617317571321613030285861654378921990),(663,68916999808164484594475158),(665,710606902247952746125117874198),(667,8302021236950171861131),(670,76473745609628126824562869),(671,1026942225773822109),(672,1292568831142920221),(675,42041906585667374165319783145553698968),(676,8412728729588001382545),(677,4612231001816558919705),(680,1008911880117485601),(682,1785946),(698,7453250304037310570635),(699,76473708544979550105477272),(700,8670974128423618134189),(701,9187577550726460014753),(702,5111781304270628213411732624179232),(703,623996738956468814102972006432),(710,27808651554922486080708630),(711,129203757637771),(712,16577749207),(715,206716307021912),(716,277331515939597768003812868140),(721,134702658142387),(726,571997215149653851487989866643),(727,1414230342579478554),(733,13282196222757367775272),(736,619037121962496781635378372750),(737,86871284777103),(738,1126002723394936971),(744,864776895596863519),(745,123155906428961),(749,9150449851754554531870),(750,37783396366871904888553497),(752,8080538682834816122944),(753,75264044810558279626416270),(756,27808651550388648004501526),(758,9335178524913632428186),(759,2535581007851665260734022372622370),(760,106115221422141),(761,14905473674646081077292),(763,8043645190834743615543),(764,8412728729588202676369),(766,124825907809688310046449686),(767,138554371571884),(768,107),(769,1523770),(771,1917158),(776,36574175444400737622622240),(778,5111721875594247626323647175254075),(787,9224385467731911786650),(791,122610176966686),(792,8043748796172604792967),(793,136355885252788),(794,138554908508340),(805,36574286156377732552253472),(809,4503170349348655976490071806230592),(811,864777999538323489),(815,76473745627647470988599449),(828,36573400654127493898756127),(830,122610177810612),(841,14351864145614343323654),(842,1666400589724663858),(843,14499438098204019736582),(844,14315123789751604543522),(845,14942159955973048975366),(846,15089733908562725388294),(847,1013428677173059743),(848,309521583406471141105158324253),(849,3449143),(850,3481969),(851,3514655),(852,3547451),(853,1445687919737495574),(854,1121520016703488160),(855,3547409),(856,42041379166255724235683406141001547801),(858,3514649),(859,2398342459004633096206),(860,3416349),(861,64986847074673984699244608),(862,3383583),(866,864778000343892001),(867,3547423),(868,14499591230488700059682),(869,8412728725739174199456),(870,3187043),(871,623991603198879133623097155617),(872,1878069771875745852),(873,14942313105852063088706),(876,36574286156395326617550880),(877,9076635854412245549202),(879,616563961856321681208038318158),(880,37781330205429911982964758),(882,999905230819926155),(884,3547447),(885,3383611),(886,3416379),(889,13872496542762679066649),(895,3547457),(896,711649014735487006),(897,1058448728715944075),(899,986376289995956359),(900,15052993570294320398402),(901,135255165747387),(903,1008911880251637793),(904,3383631),(907,29319845736440270485192726),(908,3514711),(910,1040456323392037047),(911,309512515282083774287235506198),(913,3514715),(915,127558852821175),(916,80273610948720),(921,3514721),(922,702641815480746012),(924,1116972981198831736),(928,12987052816778052313120),(929,1135030266030686301),(931,3416435),(932,3449203),(938,4612231016111217016920),(939,36574286124867380446691360),(940,35062206468091818094813210),(943,3579064710499651502097),(944,11584825526706189361181),(946,37783396389389902958297117),(947,11585118278274758623261),(948,986388934446801043),(950,3383667),(954,1026919683100868776),(955,1116971880478400527),(959,8670974137219241312424),(967,7969808679346279465096),(969,1107987775196676231),(974,963870386419859479),(978,15436283928),(985,842260551895662620),(990,5801393134317497642352485331558432),(994,4543789635498434097596882393235481),(995,1013428127618302105),(999,11806208973589243494429),(1000,864776895664201787),(1003,117651435413527),(1007,1135026959375114318),(1012,819735405792378934),(1013,837749804301860922),(1014,864771402066083904),(1015,864776895597092923),(1017,80273610948686),(1018,8080642278820653785222),(1020,981864992377716826),(1024,5801155429879026014521381324292113),(1026,1022417731398590602),(1028,4503239689706928515274841466798220),(1030,1135006073687965820),(1034,1008893188151312417),(1037,1139536065151049873),(1044,75264192524140601371189414),(1048,15436562490),(1049,76170997470230225832083610),(1054,139104865444013),(1066,4612231004014038630429),(1072,1884273),(1077,554663031952667229538463662102),(1078,12886384784),(1079,8486466127797655748697),(1081,94905288935630121780789279),(1082,990912328639144095),(1085,1139513521471742109),(1086,10469859356),(1098,1058449279075737739),(1101,990912328974688403),(1103,129207784521915),(1105,1107987775196700807),(1106,10469908508),(1108,16644882552),(1109,1107986125795041427),(1112,9298212941231439978587),(1117,2629919),(1118,842273747645980823),(1119,11437373169657520209951),(1120,458065623187141105205698052118),(1121,1117015863091658841),(1122,10551947470165694996502),(1123,238048629948448),(1124,157784281120800),(1125,3449209),(1126,1008911880251736097),(1127,8264979067335235330075),(1128,1026940026482163865),(1129,26599578134303431016497166),(1130,36574286124865180886564896),(1131,12986944725439260139551),(1132,8191178614880561422481),(1133,1035948325248360595),(1134,1697889498870243350),(1135,2892091),(1136,8670992137874325102726),(1137,128658431598775),(1138,1026940026280878283),(1139,129205166981262),(1140,1004403334365520010),(1141,981870488190722141),(1142,86441553801713007995387935),(1143,864776897878794299),(1144,304929226585241968081910909236443270430753),(1145,11806461178467179749408),(1146,14429937823),(1148,123705729663121),(1149,968374535870169230),(1150,11437526296992653131814),(1152,10551974489564368805902),(1153,2629947),(1154,1445688469694595114),(1155,564568667998080806049184645265),(1157,75566276454642812110241946),(1158,2398346963154150539278),(1160,37783211944482009621430304),(1161,137454457438423),(1162,968361891486449817),(1163,968361891486441614),(1164,8302003194510626160776),(1165,9297875165764312416380),(1167,299610809352780439751368302624),(1168,1445708812874547232),(1169,125356406349963),(1170,4612172457769041354784),(1171,4612231004014441111569),(1172,3383643),(1175,2580767),(1176,37783211917454912755327005),(1177,3579082725450198769693),(1178,1134987379708313724),(1179,1008886590141939808),(1180,1139536065151606984),(1183,37783396371375504784556064),(1185,170978420654112),(1186,2398324448454615703574),(1187,1544767111539646486),(1188,8191322748760469225625),(1190,3449175),(1191,1292580927314640918),(1192,26599578080260235488083990),(1193,3383639),(1194,37783396384898398025883670),(1195,36572035410387666330664985),(1196,195611150781955346336275677201),(1197,1121523315372531878),(1198,127005875388566),(1199,1396148323769171990),(1201,12654903332112488210463),(1202,3416445),(1203,9150593972441799458873),(1204,8191322730068637261958),(1205,7896012694752607789190),(1206,14315123807345938333762),(1208,1294366),(1209,12885827648),(1210,1572928),(1211,4280040989702083723286),(1213,8412584596254762442899),(1214,1139539913308070061),(1215,999887088878043275),(1216,999886538988003475),(1217,8191196629828960985235),(1218,8670969634721742692491),(1221,56825306493165181198278796),(1222,842260551895662682),(1223,999886538786652299),(1224,999901932284985483),(1225,129758144315579),(1226,18136064257745605194104854),(1227,1414163272303042586),(1228,139104731513051),(1229,986406526632845459),(1231,3416411),(1232,4624946511013085029141205778276488),(1233,1558296054712688666),(1234,4766938254073144755614096316063882),(1235,127005875323022),(1236,26599578080260235488075790),(1237,15436333086),(1239,8191178614880561406087),(1240,2398328948755641057294),(1241,15436611648),(1242,15101321329),(1243,8302034732902559989913),(1244,134702658117778),(1245,8486340030308973068315),(1246,1008893188419747873),(1250,37783396384898949862441016),(1252,986375740105891990),(1253,968361341596418201),(1255,75566497802060347382907018),(1256,1711436585998450748),(1257,309520072027714081350872203293),(1258,227808473500905415388657041430),(1260,1277980),(1262,571983612040409045366091284506),(1263,225324734408382979768907464733),(1265,1884387),(1266,1135043456143368222),(1268,455612715245090992391564951686),(1269,135797739929686),(1270,8265127720761850642528),(1271,4990044759108075033841701747089430),(1272,12987070831177367224352),(1273,1053944578527314058),(1274,1396148323836420118),(1275,1035927981263085710),(1276,968361891486474387),(1277,4611978784841578840090),(1278,1139534415481405600),(1279,69823878811474423176683677),(1280,1126029114626760843),(1283,1441218405574565920),(1284,9529810983),(1285,65894390138245978464043143),(1286,1116998272918880313),(1287,16712130787),(1288,968380033428332691),(1289,8191345281055680061587),(1290,1139548160517701813),(1291,139104999932077),(1292,1013431976446304413),(1293,136355885252787),(1294,1053944578527420558),(1295,134704537428114),(1296,6510223377),(1297,1013416029702013078),(1298,1013430875927601309),(1299,9113412235774139252814),(1300,1693481561116835896),(1301,986403780672577695),(1302,138554237534395),(1303,74357424408490929508499590),(1304,8412728729038447386839),(1305,7084252354570109820987),(1306,564567458592767445992035500180),(1307,37782326473739374294351901),(1308,1026944424662982860),(1310,4990037331166419951307432337694870),(1311,1040433231030558870),(1313,986394433817034909),(1314,1121525515335483579),(1315,13872514559909296537625),(1317,7932852140254388469906),(1318,1121531561642565801),(1319,999919524538212491),(1321,2398328948755641090062),(1322,609135416402128351112214003857),(1323,119860996235419),(1324,74960522106096258303393944),(1325,9298280544712330510548),(1326,999886538987937931),(1327,1013431976446238880),(1328,74961702850856956909060248),(1330,1004408832326475930),(1331,106115221528736),(1332,66496823744058005826723980),(1333,1013431976714641568),(1334,9335178537559157080281),(1335,477896845173195353846318374943),(1336,3579082729848245288992),(1337,12987016787981636993041),(1338,1013412731167121555),(1339,262466865186225991416331452422),(1341,9076798001593970139286),(1343,9224371956382669840538),(1344,10551929440923711389721),(1345,986406526565720217),(1346,103367622153040725921095702),(1348,8302034753246612430993),(1350,1108012515953549478),(1351,1292566082363932698),(1352,75264709082526907604025494),(1353,16926990841650492131688462),(1355,981886983818403975),(1357,29319698144468883111936022),(1358,869298094524833945),(1359,1121530463204991160),(1360,1026944424662892697),(1361,29319698112917294823981078),(1362,29319698112917294823981070),(1363,626473226413097953296685138059),(1364,10551803340134145040406),(1365,68916704768357243251392650),(1366,1121515066753458342),(1367,12765709902292852490266),(1370,129205166858375),(1371,999886538719543441),(1372,9187537022178104402101),(1375,1126002722589589565),(1376,16926990841650492131721238),(1378,8670816494189987397802),(1379,1139516820946149533),(1380,869297544769020057),(1381,9076798002144061571207),(1382,4612208486017445355549),(1383,1013416031648415897),(1384,116010692018355),(1385,29319845736435318991872026),(1386,1562802403186180128),(1387,10551929453568162258970),(1388,68916999808164484594614422),(1389,1108001519159402643),(1390,1040455771220271273),(1391,1058469622188785869),(1392,8301904116411758010391),(1393,12765561280205473407007),(1395,37781108803955435071840270),(1396,614076294640027436117242904608),(1397,8043492068451037167649),(1398,1040432681274564761),(1399,999887088878010507),(1400,1058448728917270685),(1401,10551893412126692425745),(1402,1004403884255756423),(1403,68916852234211894783967389),(1404,135255433986217),(1405,137455665471710),(1406,1058472918575620231),(1407,114860719424487787185266717),(1408,17833722122367609568706582),(1409,9298285042264241316042),(1410,83569393803297),(1412,12618117929806504124441),(1413,344407298161287724538416036308078697906198),(1414,137454457438391),(1415,8412728729584041926801),(1416,931024605758134528723592339478),(1417,68917073752780512433807513),(1418,1013428124329910414),(1419,269902967976462551764787347462),(1420,63144820787425168969048615455581233184),(1421,12765709898993713274909),(1422,9335178537559157080276),(1423,3039579),(1428,4612122917624928198735),(1429,9076770979996205572249),(1430,1139536064882999453),(1431,11806461196059701379097),(1432,9335151504965135564988),(1433,106690950599804599530684447),(1434,9076843046386672410790),(1435,129208120205527),(1436,8412584596254762442891),(1437,135255702618331),(1438,1058472920925036759),(1439,75566534695549045161844875),(1440,1819510327235371014),(1441,1108012517094400166),(1442,8523395679932774531207),(1443,103916064104594),(1444,9224214310052061986962),(1445,29319845686869884500394006),(1446,226503757856800),(1447,1117019716349321382),(1448,75566055071195379569180874),(1449,74357129089431368774181011),(1450,1058452027854921882),(1451,9076798003243573190857),(1452,8523395681032353800393),(1453,6825588058842579779598),(1454,5071181823954766790344804521926794),(1456,1121525515335458975),(1457,74357461139831894129655943),(1458,1040433780786192519),(1460,8523395679932774801543),(1461,1121525515335483611),(1462,1499200),(1463,1121521666105114777),(1464,8670834505289022357643),(1465,10551893411576533925905),(1467,11806479192865622130720),(1468,1441220604597854240),(1470,1058472920925003963),(1471,1765467131706925062),(1472,9224218816401273946282),(1473,1135044011805515977),(1475,15704391759),(1476,69823878811474970180681896),(1477,1139539913106366621),(1478,1139547610694869214),(1479,8043645194137707954209),(1480,1139539913039519931),(1481,139104731619550),(1482,12765583798203610259485),(1483,127005942538291),(1485,619038936605748939422052884634),(1486,40878264105125320818365988107130699922),(1487,76473708734157127096631496),(1488,10551929453568162258958),(1490,292764214429425678),(1491,194068164837408),(1493,12987052816778589241376),(1494,4543809461581083362354806909968480),(1496,3615971714397513334806),(1497,3579082724898160984081),(1498,1121523315305160857),(1500,1540281106246066198),(1501,27506309415020548453507086),(1502,8191178615430451511443),(1503,9335174032858675609781),(1504,9335178538107838890165),(1505,75264709082506013191692441),(1507,9335178538108778414261),(1508,16926990841650492131713038),(1509,227808473500905415388657041433),(1510,2213875031462281166870),(1511,623997044508896167758241661088),(1512,138554908549300),(1513,340320254482900294582077290521904299606169),(1515,8191178615430451503246),(1516,111611974123661),(1519,116009685147786),(1520,3579064711051689263136),(1521,129758144512187),(1522,9076811512392046551190),(1524,1490998),(1525,1116998272919207993),(1526,129205167079578),(1527,37782510941179012280967200),(1528,11843318655411644792849),(1529,8154433776309922652310),(1530,123615100291544634567647238),(1531,1026944424931295389),(1532,8412728728488221335697),(1533,1116998272918601785),(1534,1126002723327918234),(1535,1139516820744831129),(1537,76473229087284363452408013),(1538,12214460470),(1539,129205234262170),(1540,129205234262043),(1541,36890539538093969435535748832676757656),(1543,9187491980133980053648),(1545,76472860116363095112392857),(1546,37783396371375504717447200),(1547,1013412731167154318),(1548,8670987650769452613770),(1549,9113750042584395628682),(1550,106115020071065),(1551,708157923351723369901733822496),(1552,8117414157133615882380),(1553,544755278406032920444406988938),(1554,29319808824933322819051542),(1555,869296444452053046),(1556,770202957992124550),(1557,1666456668978987090),(1558,711654512695975969),(1559,76472970805842434749694106),(1560,38386042755045811436402874698680238111),(1561,9076798003243572650119),(1563,98416425255046),(1564,4464503917492159569945),(1565,1126002723394896011),(1566,127005942538390),(1567,80273879416966),(1568,1396148323836420134),(1569,8043645190835213647905),(1570,999917325514956935),(1571,1540350375411466262),(1572,310374409171433972647848710285868190089368),(1573,9224137733459059073075),(1575,968361341193633816),(1576,986376289995858059),(1577,13651113082135461191735),(1578,1108014715848589424),(1579,9076847545038497456278),(1580,1445686270402904102),(1581,16443482301),(1582,9076838540038198575247),(1583,9076626847212990881930),(1584,963870386017198219),(1588,12617969311018801094687),(1589,125356406349966),(1590,837756402579128347),(1591,837756402579406875),(1592,12987070831177165439005),(1593,125357279051911),(1594,74357608875875031755218973),(1595,9224371956378910826579),(1596,986391134678106271),(1597,999887088878010503),(1598,999887088878035079),(1599,986376289995923603),(1600,76473708689116180537311376),(1601,1139534415279677597),(1602,1004422575752020113),(1604,864790096045736000),(1607,7084391984856363483200),(1608,9076838540038198575238),(1609,74659840357858569117581450),(1610,4612208486017780899869),(1611,1126002723596443818),(1612,9224362949182877229083),(1613,76473229073770815925461207),(1614,65289410570967669760229511),(1615,74357129084918423297974419),(1616,837764649587949706),(1617,75565981279710536294424733),(1619,137451504246938),(1620,1135026963334570077),(1622,609136020754371208081289920646),(1623,76472786329377454425555114),(1626,87420973473808),(1627,1139535512979595432),(1629,981886980864598043),(1630,1058470171877269642),(1633,1107986675684991111),(1635,6789163015433339715732),(1637,76473782489606574738956497),(1639,135255434240214),(1640,8302034753246612160653),(1641,1135028616763613340),(1645,1026944424327389329),(1647,1126020315916681355),(1648,12987016787981905813536),(1649,65289410557456870878118033),(1650,26297162157928485549760526),(1651,8191345281055680061597),(1653,123314123386405015691821122),(1654,15101321246),(1658,9731424320),(1659,1008911880117420065),(1661,1117015867252736089),(1663,14295900304),(1664,1558295504688332826),(1665,963853889651286094),(1666,8412584595705207955609),(1667,4612208495364367941682),(1668,135255165747419),(1669,9076635854963142459558),(1670,37389040611228483354066910387989774470),(1671,619035913036677173053786128527),(1674,1121520015226929305),(1675,103371644061157803948630038),(1676,6899834472126720589958),(1679,75566276454642258394980506),(1680,8302034753247350628509),(1682,1008925627905581208),(1685,71032620132100024831377546),(1687,8191178615430451536019),(1688,75264709069012260095205526),(1692,9150693073077031731366),(1693,999887088878067851),(1694,8302034749948479815824),(1695,8191178615430451511449),(1696,1040433780853498025),(1697,8191070525189627371553),(1699,9076626847212521013386),(1700,824246153117810826),(1701,56221839838157080735432850),(1702,1117015867252408409),(1703,9298285042264240914602),(1705,1026919682631073934),(1706,125357279051918),(1707,1116991675178483832),(1708,9076635854412245622919),(1711,8670834500341220032651),(1712,8043492070650799120522),(1713,711653962940539014),(1714,8412728729038313152669),(1715,9298276004824792498293),(1716,124806650757288),(1717,1117019716348993704),(1718,8412557571359201657000),(1719,1026919682631073959),(1720,9150296712868308394014),(1721,138546586230896),(1723,16912449615),(1724,619035913590084008211354206364),(1725,15235080327),(1726,12987016787981905428497),(1728,1058448727910523015),(1729,75264044999740250368745617),(1730,16643981391),(1731,1121531561172869304),(1732,12618117932005862875158),(1734,9224218816401475289258),(1736,4612231004014038671389),(1737,100616723685511),(1739,4464634533428104454169),(1740,1135044560823271594),(1742,1040454121818611890),(1743,127005942538418),(1744,1008911880251097121),(1745,869293695673024542),(1746,1135044010798751913),(1747,8302034751046783672473),(1748,1040449723772100767),(1749,9076838540038198714502),(1750,9224394456786942656682),(1751,1121521114201645228),(1752,1121530462734835865),(1753,10201473048),(1754,86446239720617418101612566),(1755,1004403333560213654),(1757,1026919682631098536),(1758,98967590600782),(1765,47153494062834282639663137),(1767,15704997946),(1768,16644915320),(1769,15705309280),(1771,15705260122),(1773,7896044219949998620695),(1774,1139547609419407541),(1775,12987052816778924785689),(1776,1139534413736353945),(1778,4611951761044053139481),(1780,2398346975798534291481),(1783,9261387045016817623193),(1786,1013416029702013070),(1787,999887088878043281),(1788,9076635854963142344851),(1789,121510666264719),(1790,1753174),(1791,9187586568371209437337),(1793,3579078221848289452046),(1794,9224362949183415074843),(1798,50478224155869445255217178),(1799,1121502422235340957),(1801,117570471175457090184601610),(1802,8412728729588269785233),(1803,2398346977999168208922),(1805,1013416031648391321),(1808,75264044999740253590356128),(1809,75264044999740253589995677),(1810,2398346977999235465258),(1811,309502843506551433487194472470),(1812,9335079445721628532881),(1813,9187586568371209511065),(1814,137454725709997),(1818,1107989424464371878),(1819,1058472920925036727),(1820,1139547610694795447),(1822,1126029111069892747),(1823,15705047104),(1826,9298276025712023183453),(1828,1666395639909113906),(1830,1008911880251703329),(1832,1441187618577784864),(1833,26296202859679909463449626),(1834,1134992873239355453),(1835,1004388484850630684),(1836,12987052816778924843040),(1838,9664471121),(1841,15033172047),(1843,1878064822395527218),(1844,9335174032858675585177),(1845,9335174020214291865753),(1848,981870485908709403),(1849,12654858277971051143182),(1850,9224435015574149742731),(1851,9076626847211648532614),(1855,1134992875521056829),(1857,981870488190181403),(1858,10551893412126692392977),(1861,981871590655615111),(1864,981886983952621703),(1865,66498483964537087903039633),(1868,986374640459890766),(1869,9731702848),(1871,7516717072),(1872,122601586933790),(1879,9261292469422830854289),(1880,1116992768381034553),(1881,810742502202245148),(1883,98967590600816),(1884,1008911880116879393),(1885,13651032017342168522807),(1886,37783396389387154447810586),(1892,1008911879311573025),(1893,125356406562984),(1895,9150688541435227218069),(1896,10551803340134145040398),(1897,1139535513248047272),(1898,113648325319798657569914936),(1903,10551974491763392094230),(1904,11585118260682303971354),(1905,80273610948687),(1906,1835104),(1909,8670956114573656211590),(1911,42041906585667374903234593635350020248),(1912,864774698855833633),(1915,981883686357368922),(1917,1116976276981882958),(1918,292764214899236889),(1920,11806208973589243486237),(1921,810742502202146832),(1924,9150593984536695742522),(1925,1134992874514653262),(1926,1134992875521319005),(1927,9298122867041077305433),(1928,106114952863856),(1930,12081004712),(1934,27506309415035391927640086),(1935,1058470721901519031),(1938,1022435325195247754),(1939,1139547060938743981),(1940,963853890657984601),(1942,8191178615430451437703),(1943,8191075032089131925643),(1944,29319808829438023770046493),(1945,1139539913844965559),(1947,1950091627960090650),(1948,15436873824),(1952,981871590654828571),(1954,711654513232969761),(1958,74357461319992921386205318),(1959,609136323207223068872374845608),(1962,9664602128),(1963,842273747645841542),(1964,1062978719844098218),(1965,139104731578590),(1966,230),(1969,8302034752147503071376),(1970,135255367073979),(1971,1107987775264055465),(1973,136354945843383),(1974,11585118260681968443421),(1975,2064508),(1976,12987016787981636984849),(1978,26599578080275080573018137),(1979,1499303),(1980,9298285042258871926918),(1983,8191196629278802469009),(1984,9076748446053338235030),(1987,1008911879848984609),(1988,67103131445364080509722713),(1989,9335052420824926757018),(1990,8486367051903113371681),(1991,76471457997153916479946886),(1992,1139539913509257386),(1994,8191178614880561479833),(2000,614092615507828886501460099206),(2001,9298280544710786908304),(2003,94907539740198321588387890),(2005,1396217593270296598),(2006,1139539913844965591),(2007,702645114417717281),(2009,118208171548817),(2010,684613669787197518),(2012,684626315714240545),(2013,74962477654647042466726022),(2014,67103352950441143818174599),(2017,44131105699797613446176793),(2019,8302034753247350628511),(2020,842260551895662704),(2021,619041052373520705319171473547),(2022,534854175943384603354314457224),(2025,1917007),(2028,27808651527885493341773846),(2030,864778000343957537),(2033,234),(2035,124807523049625),(2036,8302034751047320739985),(2038,864777999538044961),(2039,65289927079803932852248712),(2042,11807033199947460124704),(2044,968376734893449369),(2046,1022419930287661190),(2047,842259452384034928),(2048,129207449002171),(2049,12885549120),(2050,8670992149968684671127),(2052,138555109056590),(2053,1008892085954682913),(2054,12349530262),(2055,16913350780),(2059,1139537714217672891),(2060,833266547921461360),(2062,75264709109550154568360105),(2064,135252413964457),(2068,8191223650876633850006),(2073,1040455772025577638),(2075,127008761233591),(2076,7932964730244871307328),(2079,574471886302310373981977960519),(2081,1400667868462891030),(2084,9335174027361587495093),(2085,1292583126337929242),(2088,102262098026547),(2091,619045284351858229449672007850),(2095,9335065933272942092441),(2096,75564985011399973263483050),(2098,2398324455051618361358),(2099,1008923974476628057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457753 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17dc37787491d75 0x2fa416380e106b6 0x162c11881b904ea 0x37f400d82650ac6) (w 0x8c7f140e18aca 0x55c30180e105a7 0x6f40a0815b02b2 0x25400d856303ea)) (q (w 0xf3a070c0330376 0x169401980e10aa2 0x6c132855f0ac6 0x91c14140338aca) (w 0x2ff4155828501c3 0x16940d08c6b006a 0x9942af85630d1a 0x6ec04a868f199e))) (q (q (w 0x6c2b28033036e 0x25457880e0806b 0x18ba070c68f0376 0x131c5f482c71762) (w 0x115c2b841bd9bfa 0x21ac5d887331886 0x2fa44fa82c70dce 0x180c6fe8cfb17d6)) (q (w 0x17dc37088848507 0x102216bc83f1886 0xb1c16b8bb109a2 0xa0c8248ee517d2) (w 0x6842c585d7037a 0x157c2b186031bfa 0x2cb45e042d78aca 0x2d3c0118b430742)))) (q (q (q (w 0xacc070828b05ae 0x37c13285630d1a 0x6c0198c610362 0x15946678c6b006a) (w 0x6ec15b80950d1e 0x3860de84a28047 0x2cb460c85bd0b16 0xe843158685178e)) (q (w 0x6f63478ccf0d1a 0x1a3c2c585a901c1 0x318406f81bd05a6 0xaac3478ccf18d6) (w 0x3f8c2c58c1881c3 0x2ff430180e10506 0x68463580230556 0x9942b1855f0d1a))) (q (q (w 0xaec04a868f199e 0x6dc0d880df0376 0x6c2b2803318c2 0x39144484023806a) (w 0xcb46d78f4e8067 0x33201acccf066e 0x178c01a8d470006 0x159434782b7199e)) (q (w 0x25401182550566 0x352451f40358376 0x35ac123828718be 0xadc1598d53006a) (w 0x333c12a80950576 0x8c0dd868f0aca 0x3363328b0d006b 0x38633280350d21))))) (q (q (q (q (w 0x5a413382b10b81 0x6c41c783008363 0x6de33285c50456 0x16840b48bfd1add) (w 0x6dc1428be30456 0xd412782570b56 0x6de06686650b8a 0x1994030818717c5)) (q (w 0x1874239855480c3 0xebc0c3c6f70eda 0x6ee5158975063e 0x107c6fd83d11639) (w 0x1ccc2b68ee4837b 0xecc4ba42658dfa 0x88409d84c704ca 0x6f450985ed0a3a))) (q (q (w 0x1842c581bb0baa 0x724161826904d6 0x30dc05f80cb0382 0x99c5f68375058a) (w 0x21ec33285c502d2 0x1862798095050a 0x8bc1188c791979 0xa1447381b900c2)) (q (w 0x18dc33285c5006a 0x3f8c0db80cd17d2 0x18607080f31bfa 0x5b463081fd12fd) (w 0x182444b40cd9322 0x36f46b48d55145a 0x3de2070c2b9070a 0xa1447381b10372)))) (q (q (q (w 0x1840708fe30cd2 0x3360538035019a 0xefa031c38500c5 0x1a2c1b88d8d035a) (w 0x238412340e1814e 0x6b41578c90835b 0xab407041ad8132 0x18e0668063035a)) (q (w 0x1ecc48d89271969 0x13cc066cc8f131a 0x1a2c31b837104ce 0x5a460340e18132) (w 0x38464882470462 0x2640318061055a 0x1c2c64840e1812e 0x400a0d6c099006a))) (q (q (w 0x1454037857d043a 0x7cc0c78cfb17d6 0x30c0e081c903f2 0xdcc5a483ab15a2) (w 0x332037cdfd17fa 0x18dc279806f02d2 0xd40d6868b0c7e 0x25404c806300c2)) (q (w 0x21f2037c2ad01c2 0x33680788b10a4e 0x3462037c2af00dd 0x239c38188330372) (w 0x30fa070ce3f050a 0x5a40b683630372 0x19ac66f8b5c835b 0x25944e880cd1bae)))))) (q (q (q (q (q (w 0x374480783b30df2 0xe3417080e117da 0x70c0e481c706ea 0x1e8a066c035035a) (w 0x359c6ab8d530f8a 0x98c7f140e19912 0xeac60b81f301c2 0x6b40e181c9019a)) (q (w 0x8aa066c03506ea 0x239c44a81b10372 0x3f8c070c669050a 0x184031806f019a) (w 0x16f452d4061806a 0x6b45fe4063879a 0x239c13180e11ade 0x3f8c01a8669050a))) (q (q (w 0x1bc0308637199e 0x5ac0b787ea80c3 0xefc1ba85ae819b 0x3b843e540e1868a) (w 0x3860708821116e 0x68e3a18e2b0345 0x21dc26381e70ad9 0xaf4715865b0f02)) (q (w 0x3bdc44187bf0676 0x1c8c39981a31346 0xae434580e10de2 0xefc17783a881c3) (w 0xcec1a28d568347 0x38615c80e10346 0x20347598d911ded 0x18520d1c33b184e)))) (q (q (q (w 0x37c0248d0d0e86 0x205a0d6c2b913d2 0x163c12481ad179a 0x27a406f80c102fa) (w 0xefc1d4837505da 0x199c07081a3057a 0xae463e81410cc2 0x5644c08f4c81c3)) (q (w 0x31f434580e11fce 0x1846fe8603006a 0xe0c519884c81c3 0x296052818c8347) (w 0x31020c6c4e51655 0x339a0d6c6f702f6 0x18420d8c55b0a76 0x1e4a0dbc31f099e))) (q (q (w 0xee442f41bb822e 0x412a10ec81b037b 0x3932115c8c502a6 0x8ac41642658b0e) (w 0x774424428390ee 0x68c1c188248517 0xabe4b184ac8347 0x34ea0c1c1830e01)) (q (w 0x30746aa42b183e6 0xb5e0de805f05a7 0xe6c170c2b90015 0x1d41048195072e) (w 0x4bc16b81bd11a2 0x29c0018119023e 0x2a740de8b38825f 0xc08c813304d6))))) (q (q (q (q (w 0x1cc0684133814e 0x4641048133027e 0x6f409780a70006 0xb841048a6680e7) (w 0x46403980d7025a 0x1ce0de80a70006 0x1ca068c1bd05a5 0xc053811905ae)) (q (w 0x4660de846480e7 0xf5a096c21114bd 0x6f4472412f837a 0x4fe0de89388267) (w 0x242a169c1bd11a1 0x6f451c42d7837a 0xbce0de8a3c85c3 0x13b2180c1bd1555))) (q (q (w 0x6f45504329837a 0x360de800c866b 0x1a005c1bd0015 0x6f429f4007837a) (w 0xd1e0de8b9e8687 0x2cb21a6c1bd16dd 0x6f43ba4353837a 0xd8e0de8c2e86b3)) (q (w 0x31ca1b9c1bd0841 0x6f466d4383837a 0xe4e0de8c92871f 0x35b21cdc1bd1aa9) (w 0x6f426243a3837a 0xee60de8e14874b 0x2c3a1e0c1bd1c45 0x6f46dd43c3837a)))) (q (q (q (w 0xf360de8a54878b 0x332a1e7c1bd1735 0x6f46b243d3837a 0xfce0de8bf687af) (w 0x2b621fcc1bd1661 0x6f46a943ff837a 0x10460de8e28880f 0x127a209c1bd17f1)) (q (w 0x6f457b441f837a 0x10b60de847c8843 0x3aba21fc1bd0b59 0x6f45e94463837a) (w 0x11c60de86ca88cb 0x28d223ec1bd1d95 0x6f46b74481837a 0x128e0de8d04893f))) (q (q (w 0x1362262c1bd1a3d 0x6f427744d9837a 0x2c60de80b089db 0x360a277c1bd0a5d) (w 0x6f44bd44f1837a 0x123e0de848e89eb 0x2e22297c1bd0bf1 0x6f44ff453f837a)) (q (w 0x15f60de8c6a8aaf 0x2c4a2c9c1bd1c41 0x6f426e459d837a 0x167e0de892289bb) (w 0x300a2d0c1bd1349 0x6f462445ad837a 0x2860de80a08b5f 0x2aa2d8c1bd120d))))))) (q (q (q (q (q (q (w 0x6f44d040ab837a 0x15260de85488b6f 0x8322e0c1bd1461 0x6f4095420d837a) (w 0x49c1fa81288257 0x30746d141278856 0x405c07941bd856a 0xd0c0b0819887eb)) (q (w 0x214c302884e8b9f 0x178e2b18b3e8baf 0x30f22fbc51d0ad5 0xdec3b045f98672) (w 0x105c180851486f7 0x17ee03f89b08603 0x185644980f31081 0x87460984670b09))) (q (q (w 0x186e2a7805b14d6 0x1bdc1aa83b31049 0x18ae35f86bd0dda 0x21e0438151034d) (w 0x1a3403f8bfd0af9 0x18be334824682a3 0x23644d78a5d0fd9 0x19460da88348c93)) (q (w 0xc4c1d988bd157d 0x1af418b86f7061a 0x239c03f81a714a6 0x18fc12a8b6d050a) (w 0x18b6316812e8627 0x30fa332c479025d 0x35ec44f466d80fe 0x101a33bc8e7187e)))) (q (q (q (w 0xa141318ca717fa 0x3f7408c84008cf7 0x2a3c6da46839c9a 0x692343c3511e82) (w 0x157c3ed46b3951e 0x1e7c62181d510ee 0x74c3ea46cb907e 0x100620087990ef6)) (q (w 0xcdc12888290b69 0x1aca128c5bf0d1e 0x2e9c6be46e382a6 0x2a2417046f583e2) (w 0x13160ae84c48e07 0x20d2382c1e10f9d 0x212440f88b3043e 0x182c453470b916a))) (q (q (w 0x160a386c865006a 0x81429c89fd07a6 0x2cea1e9c6630ac2 0xcdc7b347138ac6) (w 0xd418a43378c76 0x1c9601a8f38862b 0x408239ec55b1dc9 0x1d7c3c447458d1e)) (q (w 0x35323a7c60518de 0x25c43a787518c0a 0x2db43f783b28e9f 0x3d437f8813014e) (w 0x133c5398aa30e6e 0x31b43be886710ca 0x37f44b8874f104e 0x1cf42b189bd0ac2))))) (q (q (q (q (w 0x20ea3a7c55b08b6 0x9dc05382c506f6 0x3b7c56b80df1026 0x3f8a3adc6c70d52) (w 0x14f45da8dbd12fa 0x15bc43084c71e16 0x1cdc22d88650ae2 0x209c3dd8c6d0eb6)) (q (w 0x15846fe84ff1d42 0x1cf42ad8563137a 0x25f475b475b8e9e 0x3d747e98605176a) (w 0x181478647619cd6 0x15c42b784c70ec2 0x156c2b189bd08b6 0x1d863ad874f0e7a))) (q (q (w 0x9dc3bd82c506f5 0x2b5c06f8521014e 0x1dc40a18edf1da2 0x26ea13bc7790ee6) (w 0x182c06f880f0bf2 0x2bcc7428ba11da2 0x158c4b84775810a 0x9dc3ad87750f0b)) (q (w 0x1d8439b86c70d52 0x156c4de873d0e9e 0x1dd62b185611bfa 0x26ec06f85f90f69) (w 0x2bcc7428ba10c16 0x9dc3ba8e57010a 0x1d8439b86c70d52 0x13fc39e874f0eb6)))) (q (q (q (w 0x158c4de85611bfa 0x200472b42778ab6 0x3a147688dda8bf3 0x307c2fc8971010a) (w 0x26f42b08dfd09fe 0x17e62b1855b04ee 0x398c39ec4d10ae1 0x1164731474f9bfa)) (q (w 0x1d3e35e872b0e9e 0x11642b886051e51 0x1af4395874f0f42 0x15844de82770bf2) (w 0x1cf222cc5630ab6 0x116442d879b1cba 0x158c4de85611bfa 0x1af439582770ab6))) (q (q (w 0x11144a844598bf2 0x1a8629886a08bf3 0x39c55185f91bf9 0x1de43b987710286) (w 0x1e0c3be80db0ede 0x158c4de827708b2 0x36e2b08dfd0ab6 0x1b044a68445065d)) (q (w 0x15c45998970865f 0x32f45008c3a88b3 0x278c30385f98d1a 0x1fc0a0867a8e9f) (w 0x223a3adcba115ae 0x1d8628e85391cb2 0x1dbe31e8c571669 0x36323b8c4e50661)))))) (q (q (q (q (q (w 0x29c3468ac90946 0xe4469544a38712 0xaec1b88c3b17fa 0xa1457e85611ffe) (w 0x1ca23b9c1b51226 0xa263348b490512 0x82c7f7826f0271 0xa02137c0d309ca)) (q (w 0x16a454f42818722 0x98c4738dad08d6 0x19c02f89e30af2 0x19a414487291402) (w 0x1af437b83048513 0x11ae3f183ad034e 0x13c14a869b0be5 0x19d405c8013084e))) (q (q (w 0x69458d8505030a 0x1af449486b912ca 0x175c29386f70df2 0x39fc23583050173) (w 0x171c1d68803116a 0x61644087c90fc6 0x73444784d90f11 0x1f243f18f4503a2)) (q (w 0x21240bb8de8852b 0x36e15e80da860b 0x22d445986371332 0x1f8c1828de512ae) (w 0xc1641a82c70f92 0x18dc15e82771331 0x136615e845a84ef 0x353407a85799546)))) (q (q (q (w 0x223c06d891310e2 0x198c14a82770162 0x50418287a90fc6 0x73457988648be7) (w 0x156c353852f0f12 0x1147b6888f0de2 0x226440185f3116a 0x20d416387c90fc6)) (q (w 0x5cc0b083050f52 0x17ce2eb814102d6 0x28344f585611a61 0x2b5c78088f310e2) (w 0x1bc437586a70dee 0x21240bb815506f6 0x50418287a90be6 0x5ac3f180c90182))) (q (q (w 0xb1c2d281610f92 0x58640f8173106a 0x1e24297c55b0a5d 0x25740b045f3911e) (w 0x5867ae80c70182 0x3d140e881cd0be5 0x1d5a2f9c7c90fc6 0x22cc447832303ae)) (q (w 0x147426384e70b82 0x1ae67c588b48ceb 0x1c2c48f8f8b02ed 0x1cdc37f881f1092) (w 0x3ada385c8b31cb2 0xb3453287578572 0x1dd60b08fe701b6 0x15840798a2d1fc5))))) (q (q (q (q (w 0x90c54e80da8f17 0xc8c3d487750f16 0x22cc17a8317141a 0x212476981988eeb) (w 0x93c0e482950a3a 0x11145d0856b11ae 0x16e44f785b5089a 0x193c45383d91ae6)) (q (w 0x1d4c54284af0c9a 0x5ec35387190e66 0x35343ba88bf0dce 0x2fc16281611166) (w 0x156c44788650d1e 0x21c42b187e301ea 0x7741da42958ac2 0x5ec37b855b111e))) (q (q (w 0x21c42b187e3117e 0x76c742456b8ac2 0x15ac42482bd0f12 0x219445f86e70d4e) (w 0x1f8c07a855b111e 0x15ae2b088710ac6 0x3a143bac2bd0f11 0xf24125478b81ea)) (q (w 0xf841ef846f0856 0x31a42b6857104be 0x253439582fd095e 0x1e2c36086bd0d46) (w 0x3d4162889907b6 0x156c2e943c98bae 0xf2443843db8ac6 0x16fc15b8eb68793)))) (q (q (q (w 0x182c22c88a708b6 0x223c2b18871059a 0xa542b088650ab6 0x1f2403c898a87bf) (w 0xfe422d88b5008a 0xf7c41a824308b2 0x212418e87a9069a 0x131c20283db0792)) (q (w 0x15ac18b865b0cb2 0x226440182f5052a 0x1a3c05f82c502c2 0x223c2b0887110ca) (w 0x175c2b187e30ab6 0x21c415387a8852b 0x32821e4c88f03ba 0x2412a82b70b86))) (q (q (w 0x36dc75b83db9eba 0x3d5c16588490792 0x1f8c14a881f014e 0x15842ad856310ca) (w 0xa560028009186e 0x31bc1efc9dd1eb9 0x212441a85f302ee 0xadc80c43e1814e)) (q (w 0x81c0bf85430902 0x140048c37017e 0x5847c582cb014e 0x95465043f98196) (w 0x3d72202c0091eba 0x101475b90191a82 0x30dc1f083f90b86 0xfe616580050012)))))))) (q (q (q (q (q (q (q (w 0x24ca202c5311265 0x22d433185150a3a 0x1f24447845b080a 0x1da47ca89b703f6) (w 0x584053884907f2 0x1c2a1fcc8350196 0x273c28e8f5d171a 0x24ca202c6630a2a)) (q (w 0x116c20286599e1a 0x40a40ff8849111e 0x10163e481c9106a 0x1454447851d1765) (w 0x2b9c45a86630bda 0x10143f18c6f010a 0x1e2443288350f92 0xdf448644058392))) (q (q (w 0x22d442480f5010a 0x7cc7c582090fc6 0x1e244f481c9080a 0x20d40b08009000a) (w 0x1f22104c81f10ca 0x10160e482070972 0x1da63e485f30971 0x101409a803b0b9e)) (q (w 0x2461b80bf058a 0x1c2a01dc7e3000a 0x223c28e84810426 0x29fc28a83b70be6) (w 0x198c1b18f8b043a 0x1f8c07a803b116a 0xb140b08209156e 0x140048c37017e)))) (q (q (q (w 0x90c40f88350196 0xfe416882df047a 0x17b4447403b90e2 0x1ccc3a98ddf1daa) (w 0xbe422286e702f6 0x2dac45983231872 0x3d7433385150a3a 0x21c443288351fa6)) (q (w 0x58440f82190f52 0xec43880cb058a 0x38dc7ae4209852a 0xa54109c8651fa6) (w 0x199c7f142098412 0x2461b88db06e6 0x90e0b080cb000a 0x3f8c7ae866706e5))) (q (q (w 0x32c0028009186e 0x8260b0820905a3 0x1ea21b1c7690fc5 0x6c444743b783aa) (w 0x7043f185f303ba 0x58416843f98392 0xb345aa875685a3 0x5840658009139e)) (q (w 0x2dac45944058cd6 0x207c28e87c90eca 0x173e4f18849116a 0x1bc24083c90fc5) (w 0x6c4140818f1b5a 0x301c51689e30b9e 0xfe43358a7f0cf6 0xb3450980bf1092))))) (q (q (q (q (w 0x19ac4e78865059e 0xa5410482d1080a 0x140048c370196 0x244e7828502c2) (w 0x19ac14a81610196 0x283c459406f8412 0x19fc48f8f591726 0x7a4603828506ea)) (q (w 0x3cc3e4888f1092 0x14740378f8b0bda 0x273c167881f1426 0xa540b080cb0012) (w 0xb4443882090cd6 0x2fe5f68fd280df 0x169c12485b3114d 0x187417e82730b16))) (q (q (w 0x131c3a386a30276 0x234c35f86c107b2 0x63e07a8ba119ca 0x11aa0d8cd731165) (w 0x168c10441e998de 0x2a7415c84f4852b 0xb4607e83a4859b 0x28bc25086391435)) (q (w 0x19ac2b0889b06e6 0x32c0028009186e 0x5846038fe2874b 0x21940b080be87f3) (w 0x2140a88788880b 0x18642c58c308903 0x3d747f187470cf6 0x21942408ba10d7e)))) (q (q (q (w 0x21d42e988710fc6 0xe9440f85150c4e 0x3d5c1ae861f18b6 0x101416280cb00de) (w 0x24002866b07f2 0xf6c1de406f82c2 0x21942ad83c91b6e 0x140048c370fc6)) (q (w 0x29c42482430412 0x28621aec06f052a 0xf847c5863517a2 0x21241ae803b0792) (w 0xb9414a80a70486 0x1461b80cb0412 0x1bc43281610012 0x3ec122403b8fc6))) (q (q (w 0x9546848c908413 0x90e0028f5d0c7e 0x308a055c0ab0b6d 0x14ec0cb80ab19a2) (w 0xa5600480d30416 0xb5c1bd82171091 0x1afc33185390dda 0x17cc1b18aa9116a)) (q (w 0x2f62172c7e30f92 0xa9428a851308c6 0xa540cc8197018a 0xb94069820b0a76) (w 0x65e037883502c2 0x14ec7f1866705ad 0x1e240429064852b 0xa54108820f1092)))))) (q (q (q (q (q (w 0xa5640f82c710ca 0xa5463783051eb9 0xb1c07a81970f52 0x20d40b08243103e) (w 0x65e43887e300de 0x116419784471201 0x75c42480a7103e 0x21943d483c920ce)) (q (w 0x90e44788710fc6 0xa562a28b8b1d6d 0xa9676f892f06f5 0x199c7ae8afb1a99) (w 0x111c22c42d79fc6 0x3d429981dd0352 0x111c73984ae85cb 0x3d422c832f888a))) (q (q (w 0xd0419d8eb686bb 0xd740ed8774874b 0x219416b82e51092 0x65c44788710fc6) (w 0x11142fb851485af 0xef625684af08da 0xb5c104c209103d 0x65e01d81970486)) (q (w 0x19d216bcc6f0609 0xf9425d84e70362 0x207c16b8f8b0686 0xdcc168810f0f52) (w 0x18f4333851514fe 0x65c23f8f5d1fc6 0x1f8c03781610012 0xad41d282cc832f)))) (q (q (q (w 0x1f8c43282e51092 0x156c121888f10e2 0x18a168c1970ac2 0x14a424340638d1e) (w 0x81c14687890466 0x4bc148817f1d6e 0x18c1a18519082e 0x1a3444c8803116a)) (q (w 0x223c42481dd176a 0xa520bfc5d70ab6 0x81c13942338a7a 0x5fc062813b0272) (w 0x212418d83190466 0x15ac18b82cd0cba 0x131c6a68bb5099a 0x58400280d305a2))) (q (q (w 0x90c447868f10ca 0xb1c7f18f5d0ab6 0x21c407a806f106a 0x9ce3f181970ac2) (w 0x22d442482771a99 0x17cc1b182a506ba 0xb1c07a82730f92 0x21c43f1883510ca)) (q (w 0x15842ad8243111e 0x8247ae819700de 0x15842ad82430076 0x1684438403b832e) (w 0xec00480df0432 0x3fd20cbcfe31eba 0x72437088b5171a 0xec7f18f5d0ac6))))) (q (q (q (q (w 0x65c4fa817b0dee 0x20d440f831d0242 0x1b8435c420980de 0x37dc0e08fb9018a) (w 0x1bdc38287c90412 0xc740cb89f502f6 0x1bc41a81610242 0x82640f803b0ac6)) (q (w 0x1962139c6ab0f9d 0x1f244248a0d171a 0x51c266852a84ef 0x1ccc4cb85710ade) (w 0x1bdc37e80f70dd6 0x116c13b87cf04e6 0x1f240bb8871111e 0x27242d081c903fe))) (q (q (w 0x1ea407c8c7f0446 0x2bc004881f0412 0x20d40b088991006 0x3f8c7ae856300de) (w 0x51e2eb88490076 0x82601d85630425 0x223c83383bd10e1 0x5840048a230b42)) (q (w 0x1ccc38c866710ca 0x20d40cb89f50dce 0x22cc3d4832300de 0x3d747f1814716d6) (w 0x82440f803b0ac6 0x3b5402b87608427 0x314086851510e2 0x5ec39987530426)))) (q (q (q (w 0x65c19189f50dce 0x1bc41a81610f52 0x2dac459881f0cce 0x158c7ae8fe30412) (w 0x3e481440578076 0x158c104814700ae 0x9f202bc1610076 0x7fc3e4888f0296)) (q (w 0x40a40e0835103e6 0x2204438847301f2 0x116c2b7406f80ae 0x7240f9888f11d6) (w 0x20d44c18a751efe 0x2192062c05700de 0x23ac28081478892 0x260c53a81f3111e))) (q (q (w 0x11cc03784b1106a 0x31439589531252 0x1be43880571102 0x103c34e8ceb0955) (w 0x268c28081490892 0x1cac4a9892908e6 0x223c22d88eb0ade 0x7240f981ff0f92)) (q (w 0x3dc55b88650382 0x200c057887100de 0x3e402b88811132 0x24ca037c5d7103e) (w 0x1f24447845b11d6 0x20d40e089cb03fe 0x212402b88f5156e 0x1be03780f92052))))))) (q (q (q (q (q (q (w 0x5dc0a582c51e6d 0x6d432882450e6e 0x1f24475845b0ade 0x3e540e481fb111e) (w 0x40a40378bbd136e 0x1be07c80571102 0x3e403780c70489 0x160c2768fe2818b)) (q (w 0x23ac45a888f03fe 0x15c440851d0a4e 0x3de03781570f92 0x18745c9858b1835) (w 0x1c8451b8749116a 0xa744d1847304ea 0xb1c43288811006 0x18f40c641498bae))) (q (q (w 0x1804305814910e2 0x5040048f5d1fc6 0x147e488350192 0x1bc0ab87c900ae) (w 0x219407b80c5103e 0xfb41fe84bc8293 0x4e20b0c4e51232 0x9c42638d4d068a)) (q (w 0x223c0a088810952 0x1a84459419790ca 0x131c27588b503ce 0x2adc25f8b930f12) (w 0x21c47ae8fe30c7a 0x2f407c81fd032e 0x147e488350192 0x1bc0ab87c900ae)))) (q (q (q (w 0x65e0a4888f01ee 0x1ccc5ca84430add 0x7ee4cb86f10e46 0x65c42481772016) (w 0x3dc0a4888f10ca 0x20d43e480c5103e 0x1bc0a08fc902ae 0x1be02b8881000a)) (q (w 0x1bc062c0351eb9 0x148c14c886480df 0x220477886b1116a 0x15a443887a90342) (w 0x7d46fb40f79e52 0x1db461583148293 0x309439580df0432 0x3d740a4845b0e7a))) (q (q (w 0x1c342b484730f52 0x220403780f710e2 0x308a07bc15700ae 0x152c53088b50a9e) (w 0x65e3d488710c86 0x33fc7d184371815 0x22cc1e08637171a 0x3f8c0e080bb032e)) (q (w 0x2ef440f80091eba 0x223c0ab855f03f2 0x15c440847301ee 0x157c101806f10e2) (w 0x2ee0ab80f7111e 0x23e207bc55f0405 0x9120cbc0f70182 0xe2c06f8203859e))))) (q (q (q (q (w 0x23ac0f1871705ce 0x1bc0cb888f20ce 0x15c440887108e6 0x8845de41978176) (w 0xb9c1c58169014e 0x11cc44790670e1a 0x77c02b888110e2 0x1f2403787a90f12)) (q (w 0x5dc0a583de8427 0x42c4248203106a 0x77c02b8881014e 0x1f2403787a90f12) (w 0x9ca101c0bb032e 0x311c1b54221863a 0x2f2c373851d0e32 0x3f1a111c47313ea))) (q (q (w 0x1c8c26085030a3a 0xdd44cb86f10e32 0xc5c19183bf1166 0x88442482050446) (w 0x157c3c481df0296 0x2192110c473103e 0x20d451180c3017e 0x84c10182190442)) (q (w 0x21c405d87c9032e 0x15c440806f0f52 0x162c16281868447 0x3f8c65e80bf076a) (w 0xc740ef800910ca 0x88441a82231092 0x80c40f82190f92 0x65c3c480bb0426)))) (q (q (q (w 0x220403787a910e2 0x3a4110418780ae 0x91440f420385ea 0x31c7e488350406) (w 0x65c10981870182 0x1443880bb0f92 0x1bc3d480571102 0x223c22d8be08177)) (q (w 0x22d20c3c0a71092 0x22cc1a387c910aa 0x61c54881f909b6 0xc5c04a81c9098e) (w 0x23ec5de8a7b097e 0x31c0658651187a 0x3d747f18245058a 0x43402b88810c82))) (q (q (w 0x277a063c0bb0aca 0x21243e48177063a 0x20d40e4820503f2 0xd1c6c888b4830f) (w 0x12fc54884db1166 0x7043e480c914f6 0x15c440818713f2 0x1594086806f0f52)) (q (w 0x20d47ae863d1fc6 0x31c40f80bb11ea 0x65e63a81fa830f 0x1f2447581e30282) (w 0x15c44089f90382 0x21942b2810d00de 0x20d47ae863d1fc6 0x31c40f80bb11ea)))))) (q (q (q (q (q (w 0x65a0f1c187111e 0x22043e488eb0296 0x24845bb4197906a 0x230c5f041fb8a46) (w 0xc740fd88b5171a 0x28444b4884908b6 0x223c0f181c9032e 0x18f447a8835030e)) (q (w 0x144328f5d1fc6 0x1bc3d480571102 0x31c40f80bb0aca 0x23cc45d8ba080df) (w 0x1f8c65d83de8177 0x20d41be805700de 0xc1a063c0a71092 0x32ec1be80c701be))) (q (q (w 0x212441a806f0fc6 0x31e0da8057014e 0x24002815f1f1d 0x9a4548834e830f) (w 0x29c4ae80cb0596 0x1904004810f00b6 0x3d6c004810f187a 0x31c45a805b0c82)) (q (w 0x12b426584d283c7 0x3f64115894d084a 0x11cc1f580e70d82 0x20d43f188811132) (w 0x21c2101c5d70f52 0x1bc02b820303c6 0x61c05381810ad2 0x2e1a0c3c0c7116a)))) (q (q (q (w 0x82c2c1886509da 0x22d42a7805b030e 0xf0c32b40c7818e 0x1f8c06381d50f52) (w 0x61e053884900de 0x78e2c48ce307e5 0x16c46108fff074d 0x46c45581e30ae6)) (q (w 0x87405581870d1e 0x7543d480d301f6 0x212406381c90cae 0x1bc3f18005014e) (w 0x31e3a38c528157 0x3ffc38a8d73106a 0x13dc2d88c691166 0x1bc3f18005098e))) (q (q (w 0x87406980ab103e 0x3ee02b888108e6 0x22cc33c80bf1069 0x30c06089e300c6) (w 0x14741f984311606 0x2e1c07d858903c6 0x157405b811b10e2 0x1bc3f188810012)) (q (w 0x34c055881f00ae 0xf0c10e84630416 0x2042e58a768187 0x6ac6808083010a) (w 0x200c41a8cbb1d76 0x193207dc0f51102 0x6646b98389141a 0x1d4c07d815f0c36))))) (q (q (q (q (w 0x254c363899f0e8e 0x11cc634871b0e2a 0x21c445984230a9a 0x131c27284f7066a) (w 0x1f8c02b8881015e 0x34c055881f00de 0x3ee06187890416 0x170c0c3c6690cf5)) (q (w 0x666432806f170e 0xb320f1c0c302be 0x3f644ea8657062e 0x220423980c30a3a) (w 0x20d4055881f01ea 0x1bc3f181e31976 0x82c055836b00ae 0x11c20f1c0fb0186))) (q (q (w 0x9bc01f83cb0806 0x78c43880fd1fde 0x1410580c301f6 0xb1c4c98834807f) (w 0x2143048bc9115a 0xc8c099843910ca 0x136c1eb88b30b0a 0x15740e984e305c2)) (q (w 0xdac2ab8f5c8187 0x2ac40f855d0186 0x1f8c01f87a90f12 0x5040cc40c380de) (w 0x14747ec827f106a 0x74c055881f0a1a 0x1f8c01f87a90f12 0x30c438847300de)))) (q (q (q (w 0x219207dc0571102 0xdac2638bbb010a 0x74c061887101f6 0x1ea402b88810f12) (w 0x2ac03787e3007e 0x3ee334875a8187 0x32ec099c7e31fc6 0x3a6a0ccc7e31502)) (q (w 0x1c6c363819903aa 0x1f8c28684c71772 0x2ac40f80c300de 0x15c440803f0f52) (w 0x22cc03189e28333 0xfcc218854b1606 0x16c5c38589116a 0x1524432868d0236))) (q (q (w 0x220400484730332 0x1ea4055881f00ae 0x4620ccc0c3007e 0x66443881198aba) (w 0x32ec58040c38186 0x2dcc4324199906a 0xc74464806f0fc6 0x844424820f0f12)) (q (w 0x207c28680c30392 0x1ea403787e30156 0x51c258403f807e 0x220423980ab9a02) (w 0x1b044a686bf133e 0x15c01f8e83034a 0x3f8a061c06f0fc6 0x157431c81479726))))))))) (q (q (q (q (q (q (q (q (w 0xdd456787a883c7 0x265c18b8323141a 0x3d7480b88350332 0x1afc37682f50c86) (w 0x15c01f8e83034a 0x21c42ae806f0fc6 0x78c45942038186 0x80e06188710406)) (q (w 0x83e2ae8a451fc5 0x17ac2e489931159 0x83c7b24213881a 0x19bc6b988b30c72) (w 0x2bfc28288350426 0x220410188b50a4e 0x25944cf86ed0f92 0xfc74181a50d7e))) (q (q (w 0x157403787e300ae 0x3a7a061c0c310e2 0x1f240618155039a 0x30e03787e3007e) (w 0xf3434585911605 0x241dc85870862 0x85410e84e50aba 0x37c02b8609115a)) (q (w 0x30c07a88710a1a 0x80e432806f0fc6 0x2c6c45a81e3068d 0x267c1f184bf08da) (w 0x3f8c35f8b590c7a 0x1e240e68af31eba 0x1f2444088650406 0x37c02b803f1d06)))) (q (q (q (w 0x3d443884e50aba 0x1bc3f180c30a1a 0xc5c56d8a2e8187 0x11ac05c8b7713ba) (w 0x1f8c7418803000a 0x212473f806f02aa 0x15c44088b5014e 0x1904004810f0f92)) (q (w 0x6d441a88650c12 0x30c40f803f0aba 0x1ea46d888b28173 0x24c4073861f1ae6) (w 0x2e4438847304fe 0x1f2444088b50a4e 0x55402b87e31d06 0x30c40f80a71092))) (q (q (w 0xf7a05cc06f007e 0x21240aa883502ee 0x3a0c061881f014e 0x1f8c06f8057007e) (w 0x30c40f81b500de 0x267c4a680aa83c7 0x78c0d286bf0d82 0x1f8c741888108e6)) (q (w 0x29c424815500ae 0x1bc01f80c3103e 0xb842d68fe2807f 0x2ae01f88710172) (w 0x43c25f80cb0489 0xfc43886410012 0x2e402d80c3103e 0x175c34d403f8156))))) (q (q (q (q (w 0x2e62eb86d28157 0x1c22065c5d712d9 0x175c34941e38bae 0x83e2eb86968407) (w 0x2fd2109c5d70bdd 0x175c2cc42158bae 0x88e2eb85288443 0x384a022c5d70089)) (q (w 0x175c045426f8bae 0x62eb80008117 0x49a138c5d70a3d 0x3a0c0c241278bae) (w 0x16c82f41858fc6 0x9f602d8a6a84ef 0x3f1a039c00900e5 0x199c2f1427f8abe))) (q (q (w 0xa563178dac8523 0x192214cc8f50c61 0x170464d429d814e 0x7460e8824c8597) (w 0x155a126c55f091d 0x29c08e42cd8aba 0xa9e0eb82a6823b 0x3e82140c2410501)) (q (w 0x29c52c42cf814e 0xb5e31d901c85a3 0x1e22172c63f16c5 0x212441a87c90d6e) (w 0x3d44a78ad6860b 0x9ec150806a860f 0x9ee5d3873c80d7 0x22143a181450bd1)))) (q (q (q (w 0xc7c58841458f9a 0x196c031862c86d7 0xdce31b834d067e 0x9e3478005004d) (w 0x1ea21c5c00505c9 0xb9445180df06ce 0x1430288b51166 0x15746fe805b0d1e)) (q (w 0xd845b68f5d016e 0x2bd2172c0b70ab6 0x1419c8db11372 0x1a3c3c9436185ca) (w 0x1f6c0d1868686cf 0x2ec40bc83331056 0x131c2b982c505c6 0xbac5568af50af6))) (q (q (w 0x83413a8daf1c6a 0x16d42c582b31942 0x1400180a72066 0x156c748805b0d1e) (w 0x9c2ae8dfd0abe 0xb406f836105ca 0x26aa106c3670056 0xccc0d1862b1b6a)) (q (w 0x15cc16282e302f2 0xcb4556857b15ea 0x140538e3505d6 0x156c748805b0d1e) (w 0xb961b082e50abe 0x9d41729021000d 0x1a3c00182b31942 0x83401580df004e)))))) (q (q (q (q (q (w 0x1814328402786ce 0x8361a880b70057 0x3c7c65e4027804e 0x3d72172c0270006) (w 0xe4a199c0250716 0x1400186db055a 0xab601282e504a6 0x278c0a0831312e1)) (q (w 0xa7c3628a2d06e2 0x9a4003842100fa 0xab4333886d0132 0xccc1428093014e) (w 0x32041af862680fb 0x19045168d3d0a72 0x330c18582ff13c6 0xccc436807d187a))) (q (q (w 0x9404982ad0cce 0x94c0138005014e 0x352c1348406804b 0x1f416f824480fb) (w 0x94c00280031942 0x94c01288e7201a 0x1a4417d883080fb 0x20da122c0270c76)) (q (w 0x20e412284690bba 0x9166fe82530f2e 0x146c45485df2065 0x6940a088830cce) (w 0x14ec31342ad81be 0x1ef43e6846d0cce 0x21ba16fca471612 0x177c49f860b2066)))) (q (q (q (w 0x199c28d837d0f36 0xab416f879f0f5a 0x23140d28aa90282 0x1f9a16fcdfd01be) (w 0xb7c3c887e5148e 0x345c24e42df9bfa 0xbec55689fb098e 0x125c34884070f7a)) (q (w 0x232c16f863b2042 0x1bdc37d86bd12a6 0x32840138005076a 0x91401682750006) (w 0x44408b81051bfa 0x239c159807d01be 0x2de216fc253004a 0xbec1dd837d120a))) (q (q (w 0x18ec1868691058a 0x1e92172c275004e 0xd5419382c51b3e 0x1bdc35e86eb055a) (w 0x9d41be8b790dc6 0x22da156c31701be 0x35c415687ad064e 0x91416f831705ca)) (q (w 0xb41598027000a 0x1f40888117020a 0x2db4129802511ce 0x45e30283b6804b) (w 0x29c1818b6d12e2 0x1f40828111004a 0x947998f5c804b 0x31f43944025804e))))) (q (q (q (q (w 0x272c2b281f302b2 0x3bc0718dfd0f52 0x9bc10187e3015e 0x20d40bb83770d32) (w 0x1f61d688031132 0x1461aa805106ad 0x75444783c30f51 0x1f8c0aa865703ba)) (q (w 0x10f409740af9092 0x18e473486291d6e 0x34c018872881c7 0x3be1038139027a) (w 0xd2c01c8ecf026d 0xe610380ef0612 0x35c34c825d1d6d 0x24021817904de))) (q (q (w 0x200c44c82070072 0x1ea434280e301be 0x207c07a8dfd01ca 0x15844c240398fc6) (w 0xddc1bc822681c7 0x1afc376899706b6 0x1f5a077c2c7034e 0xdf42a1890d01c6)) (q (w 0x41640f88b50bfe 0x11b424180d9031d 0x38c28c8dfd023e 0x5943d481050a8a) (w 0x179c0428305174a 0xc3338eeb10ca 0x1f8c11d88490012 0x207c16386570f12)))) (q (q (q (w 0x1fc1594003906a 0x207c0018cbb01de 0x226441a82d51b3e 0xa1c02180090b8e) (w 0x1f8c12e823d1092 0x163c15d865704d2 0x17c5a44003849e 0xc33488e7036a)) (q (w 0xe1438009049e 0x22cc506894311f9 0x3bf416287a90cbe 0x35a412485a906da) (w 0x6144738e2d196e 0x17c50087e302aa 0x17140b1817500ce 0x19a40da881f1692))) (q (q (w 0xc42482870012 0x7cc0bb83b280cf 0x25140bd87a90dee 0x25fc06f81c905fa) (w 0xb1c4248023131e 0x385a011c81f106a 0x21240bb8c6f02aa 0x15d416140e3906a)) (q (w 0x89c20e828d01df 0xd5418d83191976 0x5ec3758c41132e 0xa1c02185c71132) (w 0x41641a82c71092 0x106c10e837309e1 0x28342cf8575111e 0xebc0e4865703ba))))))) (q (q (q (q (q (q (w 0xa1c08286f70766 0x1f8c77e87a90006 0x207c01180e31092 0x35c4c5402380ce) (w 0x3c403e41058b3e 0x1e2432b89591ca2 0x10c02e8865020a 0xde41ba80e3058e)) (q (w 0x1f8c77e87a9106a 0x38b4077407d9092 0x1af457940ef850e 0x219437b87890cae) (w 0x17403e8cbb020a 0x22d433080ef083a 0x3bf41ba837d0f52 0x20d400188490046))) (q (q (w 0x19c40f80e30fc6 0xc7407281988047 0x32ec70b883480bb 0x12b463b856c80fb) (w 0x1bdc37e89530e66 0x12bc0088000820b 0x1a9c38c81290166 0x39445f86e70d6a)) (q (w 0x219c191879a8003 0x2ce04a877c8023 0x3a6a08fc1ed094d 0x33d408f81ef0c0a) (w 0x3a6a08fc1ef023e 0x344204412992e6 0x5de77187f281a3 0x3d740bb801b1301)))) (q (q (q (w 0x10240c7c0970132 0x3c0a0f6c11f01a2 0x76c60e82b50572 0x6f40f68569102a) (w 0x76e2b481ed102a 0x76c25381e713b1 0x55c00d81c083b7 0xac20f3c00f01f2)) (q (w 0x6c63e41ed8036 0x1e1c0f681e7048b 0x1c3c0e48ec90c16 0x76c08f840919ee) (w 0x31f432941e78ad2 0x1c3c0e481ed0036 0x7b43f6424f99ee 0x26cc12780ff01f2))) (q (q (w 0x1c3c67b81e703e2 0x47c2b481db0812 0x3e400d8ab683cf 0x7c604a8c3e83db) (w 0x93e80586051d71 0x9140bb801b1a75 0x72409481ed049e 0x15a408f840903ce)) (q (w 0x181414587e28037 0x15a40f3cda10253 0xa1c73a41ed8036 0x47c46a42458cce) (w 0x1ea444783231ae6 0x2352127c81f1166 0x116c30281db2012 0x5242bf42538646))))) (q (q (q (q (w 0x181442d8253023e 0x30e2129c3230c86 0x21941278835088a 0x1932090c6430242) (w 0x1814804882711ba 0x3a419186430242 0x402430281b08243 0x93e828881e8363)) (q (w 0x137212ec56512e1 0xa2e1d0830f0aa6 0xdf40a98ad31075 0xab60728ac0851b) (w 0xb56409879b058e 0x1eec145c3090515 0x14742b0868d0fbe 0x22d414588ea85bf))) (q (q (w 0x147434682df0c0a 0x15842aa85250a46 0x148c6bb87de8517 0x9b425942df8aaa) (w 0x10d2172c68f04d2 0x147414582df142e 0x3d7417285610d1a 0x141460486028517)) (q (w 0x15bc395892915c6 0xadc7168e5d081a 0xbee7f1868d053e 0x39439b86c70349) (w 0x131c5f4879b0ada 0xe8c32d84b515a6 0x301c1b68c970282 0x1a3c346806d050a)))) (q (q (q (w 0xa2c17d84351fc6 0xb942b0825d0aaa 0x9842dd43059eba 0x109c2148613013e) (w 0x29dc510873f078e 0x13c23b808b0406 0x69457185030026 0x1abc49486a5034e)) (q (w 0x1cdc39587310d8e 0x27e3f8886502a6 0x3774735831705a9 0x20ec4928869177e) (w 0x116c30784c7057a 0x219404f856f0ada 0x190c347815315a6 0x27e7ae85a50c02))) (q (q (w 0x131c5698a711075 0xdd41c2865b0282 0xa141828c9717fa 0x10d404f860300da) (w 0x1554172828b05f6 0x1a3c3468f5d1fc6 0x27e12e855d0ac2 0x3b92101c68d194d)) (q (w 0xab204fc55d013e 0x157477242618646 0xab651f8c3c8517 0xb5647e8a0906b5) (w 0x1fc3bb8521058e 0x1af40bd86eb034e 0x3074461875e85cb 0x181456988eb0f12)))))) (q (q (q (q (q (w 0x149456a8b94860b 0x9843cd8c1d0f76 0xc1443388131896 0x15540a9886d1cba) (w 0x204c0d683b48617 0x8c302883b17f6 0x2804206830b057a 0xaac6cc8c191f22)) (q (w 0x1a3c3468d390492 0x8e11e8fe31eba 0x3c41ad804d0115 0x15456086eb08ee) (w 0xed452982c70dee 0x1fc441d8bfb1026 0xb4c01c41ad82a6 0x28543d483790bea))) (q (q (w 0xe8402e807d1582 0x3a6c506851d05be 0x2b4c475881f049e 0x27415e81ad0c0a) (w 0x3f8c30083510d1a 0xb64120855502a6 0x27c14580230b16 0x15942b0855d04ba)) (q (w 0x1f618285548073 0x1aa402386dd06fd 0x20439b872d0156 0x1494701856f0106) (w 0x1e6c23b8c1d0f76 0x204c163826100aa 0x1f43f888670efa 0x162c01c886d1cba)))) (q (q (q (w 0x27c2ae85650046 0x15540a986010516 0x2d32011c25d0ac2 0xe641d8bfb05ca) (w 0x2834023c08514a5 0xe430287891092 0xe415d8c848073 0x54c04f80230cfa)) (q (w 0x8e12e85610aaa 0xc5c4d3807f14a5 0x9548108d0b08fa 0xab46af8f248073) (w 0x35ac5b680390482 0x8c053902104aa 0x3d747f1855502a6 0x27c12e85610d1e))) (q (q (w 0xb1c130402386a2 0x265c48188f28073 0x20e137827080fb 0x1a9c39980870e82) (w 0x21e291880b1142 0x2d1a04ec6fd0769 0x61c60387730b86 0x3d747f187c9017e)) (q (w 0x8c30185650d1a 0x2b4c0a081d10c0a 0x1814328828b04ba 0xdd448640bf8046) (w 0xffc03f8c0701be 0xc4c14288e70282 0x3d747f182fb04aa 0x180c34680a71076))))) (q (q (q (q (w 0x2fc12e828b0046 0x274465b8868835b 0x1be43be89650576 0x219c75888f30dea) (w 0x19f20e8c3751026 0x21940e8883b070a 0x184a0e8cfe30bf2 0x1a9417b86190c8a)) (q (w 0x1cac39886e90eda 0x15bc12485eb0e6e 0x35e472e88e71326 0x219425182bd1a1e) (w 0x9843cd85f90b16 0x1a34142836d058a 0x15940e88c070282 0xa2c01186031fc6))) (q (q (w 0x219c0d688130ac2 0x98605f825d013e 0x3ac00980430115 0x1bd45298ac1052e) (w 0x9845fd883b10da 0x2e041338141058a 0xa140e88c0706da 0x1a347ae8fe310ca)) (q (w 0x27c14580230c06 0x204c3f8856104ba 0x15842aa80bf035a 0xa141ca8cae8027) (w 0x3f8c16f88eb0ca2 0xa2c01186030c0a 0x10e009851d0ac2 0x301c65781410625)))) (q (q (q (w 0x1a347ae8fe3050a 0x10c3ef87bb072a 0x4c28e85550a4a 0x158414580230c06) (w 0xfa4819401384ba 0xad4387402384b2 0x29bc0de4043856e 0xae415e8043185a)) (q (w 0x41c018878e8087 0x157402181e6813f 0x10e009828b0aca 0x102205fc0d9025d) (w 0x4c021828b03ae 0x6b408f8790835b 0x1594009828b0086 0x10e08f84088027))) (q (q (w 0x2eb20d6c3090aed 0x30ca0dec9f90026 0x23c20e8c0130c7a 0x5740ac89370132) (w 0x7240de89f902b6 0x34ec0d7415b8086 0x724009815b0382 0xaf43c1415b8086)) (q (w 0x10240ad87c103be 0xf5c40440438086 0x1f220adc01309b6 0x3520d7c78903be) (w 0x1fcc11c82350bca 0x10bc14c8231045a 0xb84050824d0872 0x1b944fc80a709c2)))))))) (q (q (q (q (q (w 0x5da0dec2b50026 0x6f413f853b0532 0x6f600989f90dca 0x6bc45281df1ea9) (w 0x10c0e48409037a 0x6be6c888a48087 0x129a021c2bd0085 0x25c415e840903a6)) (q (w 0x13847f440438086 0x1c0c2c141d78026 0x2d647ae41e78026 0x13942c1853b07e6) (w 0x334c23342598026 0x160c02c858714be 0x10c12c801309ca 0x7347aa40598392))) (q (q (w 0x17cc4ec8971039b 0x724021825900b2 0x41c64e4059857a 0x2c0c1425d89d2) (w 0x10641e74183800e 0x3b9415e81da84c3 0x331a02cc05904df 0x9c605e800d0682)) (q (w 0x5f46e583d313d9 0xad463e8271031e 0x245c02f810311ea 0x1645ff80131292) (w 0x40c55b81c90086 0x9c6021801300b2 0xa2e54e818913d1 0x4d42748d430145)))) (q (q (q (w 0x4c1df82ed0272 0x16408181c9122e 0x28e021833b047a 0x23d415c828b0751) (w 0x4c4a48103057a 0x366406a87f28273 0x3561a0822d056a 0x354116c2b50019)) (q (w 0x245c02f868b0b22 0x4e41a080131292 0x72402c82710146 0xd0411640d58086) (w 0x72413880a30272 0x5f2116c04300b2 0x1dc449b423d91ea 0xe0475e851d0a62))) (q (q (w 0x8f40b880cd058e 0x632066c1410e6a 0x272400981191ec6 0x2c7c34a41718206) (w 0x3c440ed418d8a06 0x11b425f84c70eaa 0x5c449b8523031a 0x3fe43fc87eb058e)) (q (w 0x24d40a080cd1392 0x28c09c83450e72 0x8b40538be904e2 0x25240e4891700be) (w 0x10c02c810301aa 0x26448b40a38026 0x72402180590146 0x18e427584c28087))))) (q (q (q (w 0x4c0e240598026 0x28e08980990392 0x4bc00383e70815 0xd2a03bc07900ee) (w 0x16426182690c82 0xc404f813d015a 0x41c02181c90026 0x1642c3870e80b3)) (q (w 0x28c02181c90026 0x10c0e4801304ca 0x4c13240598146 0x33605180430392) (w 0x16241f9819104b9 0x4dc06c807681ab 0x1c3c018809f027a 0x164066810701aa))) (w 0x16605180430392 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1003653327783565184292127319654322263709417497),(1,8671010151721870647408),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,1116976275706552375),(9,1827031),(12,93702598165047054264844328),(13,1040437077709955105),(17,1040455773166428295),(18,129207717257351),(19,123710024900743),(21,12281569338),(23,9076843046387410714824),(25,9298276029017134923869),(26,15503974559),(28,36572183006858804033962009),(29,120407127646320),(30,1139532212229767201),(31,15100698736),(33,14429986849),(34,309515236545769524621889232925),(35,23878683266337681841537041),(36,65590940738811861810855958),(37,999886538786676871),(40,1414163272303001611),(41,9187586552977241415861),(42,262472910368757936162890727455),(43,14698045552),(44,7969961828122157441057),(45,16980386015),(46,539798076311401316838078144537),(48,1040449174217523359),(49,9298280536465389322441),(51,8671010151723078606960),(53,909822242820571275),(54,134705946517685),(55,10671513712),(57,869281600038428811),(62,36572404390320531703070746),(65,16617317571327355649384538369299767306),(67,583966414772609378673503750622413647503383),(69,23575307942155871548686342),(72,7932924198398517723281),(78,235299850879008),(80,68010158004608361229951128),(81,118208171401249),(82,306291020687245636265553037190270352015503),(83,1581239),(84,1008923974476439630),(85,1823976541990764550),(87,999904680996634657),(88,9335169517714377547929),(89,87420771614736),(90,1008905832937685025),(91,15101321294),(92,1824012830304206920),(93,299607786041985620508739362830),(95,918844285683703957),(97,123704924045367),(98,1826975),(99,15385107025064159043639),(101,1747451636638908488),(103,871585958027008451779867836448),(104,106113409335320),(109,1004423126380396700),(110,995394484165582994),(112,341682547146764914338730851839158357549209),(113,7084387480707047227447),(118,58034195383254618657792033),(119,619041051487941886190204174475),(121,139102583791803),(123,123705729695889),(125,86446866914381592246091807),(130,53340344482982234131238060359843840022),(135,968374535333167216),(139,684590578431959071),(140,123709487816849),(141,15101321425),(142,68009973429068588223938694),(143,6509830169),(144,5111721873479586569104888294727705),(147,25577393817150391245278141298661327990851740188678),(148,864777996383936545),(149,9187347842402962702496),(150,8302034751047589175453),(151,14228750536),(152,616568496804060427642066960529),(153,86445095896359872978411552),(159,139103322218696),(162,5111721883150033908840334230806550),(163,16980558046),(164,999886538988011665),(168,8228090123473602617359),(170,711654510548230177),(173,4564079491784342178976005706940556),(176,557138005189574077444217012358),(187,9799024774),(188,4462669911486872350414054800654482),(189,3383607),(191,466930023242927642804212502456654662469758180112745055478178803421476655833800726),(193,554651545608169674432371097633),(194,623992812235226088661085331488),(195,129205166882958),(197,1581236),(198,37783396389404198421544986),(199,87421711753359),(201,968361891486376071),(203,334876899625814360040332923649145344286752),(204,539798076311360784441431810070),(205,67706930105748257946779681),(209,1135012671697158205),(214,5132068674705033560191988818747544),(215,47152719195986648627634231),(216,16913465461),(217,123159664853081),(218,12550856816),(219,36574175444400187866800160),(220,127005002817671),(221,1108003718316875911),(222,68010010322557285868740760),(230,648580470963167261),(232,1040451375119589511),(235,1013428127148810385),(241,1837523629186318408),(243,8302025743297773043857),(244,623978000680317489216884047886),(246,127006478704673),(248,716152614832652422),(253,309514329630138468605683499040),(257,122608097271962),(260,120408805367920),(262,123710024933559),(263,1769933346462318598),(265,309519165997517732022256468002),(266,15089702383366206349318),(268,819738702582046743),(270,139103321661585),(271,96718677800160054364004384),(272,33853944816845430664527916),(273,14942425704640249831496),(275,32040223802813787805122570),(276,194620672491619),(277,27506087995559712257204246),(279,98416089710726),(280,124804368777350),(281,42041886268590915904964199135749316720),(282,92918531571846),(283,95117554827398),(284,99515601338502),(287,8265006123571307733025),(289,1008923974879608944),(290,129758144454795),(291,1917155),(293,1324114368224616454),(294,1013424278790725789),(295,102266796113971),(296,9187519002831188582569),(297,343041848743360773741841373645206515539993),(300,1013428124397052057),(301,17614339990117884059277381986131656736),(304,619037123106276001538852995211),(305,129205167005838),(307,1126003273486385299),(311,15033966625),(313,19647221536770239666298902),(315,1139534414742790297),(317,29319661219447291024506905),(318,1139534415548457120),(319,1013430876934512799),(320,1058448728984494237),(321,4543799549293695357042302686322710),(324,5050901890532244409839812489560176),(326,3894532158230787802892022227140639),(328,1058466873409265803),(330,1022419932166848682),(331,71032915280009050729881738),(332,981902929220067463),(333,1121523313090437255),(334,8191178614880561406016),(338,29318849468124207614500886),(339,3579060206902305873945),(340,8043645194136902647841),(342,127005875413142),(343,240186967199498103152007438358),(344,999886538988003467),(357,9335110970919221928151),(358,1040455223813529757),(359,74962477438437426713411718),(360,9150454358654194024600),(361,119311441690777),(362,6369444181292312450041462837887002),(363,9187519003930700210345),(366,67707778714529591037001761),(367,138553095626845),(368,123709622509772),(371,460560846853634004508767567904),(373,1103504516534673574),(377,609134509523300706304889806998),(383,1121499123901980838),(384,41543141784247355614223534716154495114),(385,864778000074915873),(387,26297162157928485549760538),(388,1139548159443673269),(392,9076626847212990808115),(394,1040455773099319455),(402,1441218405574451232),(404,136904298930380),(407,217903744039531901117022855190),(408,1013430876934234265),(410,123709622419609),(411,136901681406121),(417,121510733349021),(419,9335169523212338495688),(422,136903761952921),(425,139103053611165),(428,98968060395688),(430,391218372112324635200472743967),(433,542265495532818500785629708310),(434,136345952133207),(436,1013410532143898771),(437,931024605758134528724196319254),(439,10201194520),(441,76171514154724468523966617),(445,11584848044704326213661),(449,12953485447),(451,623987672972327153182689853522),(455,123709286916241),(461,12953485454),(462,74357461265923337578692742),(476,1013431976714248337),(477,16913318012),(480,9187491980683265704093),(481,1013431972486389905),(482,98967590625448),(487,75566055066682432951656602),(490,1139531116678127770),(497,9076798001594171072659),(502,65289927305007554123473030),(505,123709890822301),(506,1139537714217492667),(509,1139513522277163178),(512,864778000075456545),(515,98967590600846),(516,1245208),(520,1139534415279677585),(521,1013430876665798801),(522,123155906756641),(527,1013430876128878737),(528,8080516178031825715357),(534,9335038901779036364947),(537,309514329630169990502728065046),(538,1004422575752052904),(543,69823694172875456475504787),(549,86743785256629311283347478),(555,119853277724753),(557,15033565265),(562,41542938950239637353168559551859097753),(568,1013428127618662560),(573,12483174458),(574,12080996520),(580,10884029392041627942946),(584,203426094538802),(589,616568497505045712391198146712),(590,981886983951990811),(591,98967590600871),(602,1121530462063755417),(603,14564253847),(604,37781108803955435071840278),(610,9224385467178196131997),(620,15033966673),(630,1139539913442271385),(631,8228090130621636223126),(632,9187491980680044454033),(633,2031736),(638,614086269754220188250242482320),(643,12765556774406822780959),(645,14832787611),(646,83566574952471),(653,75566055066689030155616402),(656,819734300642762767),(663,123709756219537),(665,710606902247952746125117874198),(667,8302021236950171861131),(671,8523409194577598709928),(672,1292568831142920221),(675,42041906585667374165319783145553698968),(680,1008911880117485601),(682,1785946),(700,554655471849711453673615474710),(702,12080783502),(703,623996738956468814102972006432),(710,27808651554922486080708630),(711,129203757637771),(713,9187491980683266064544),(715,206716307021912),(718,8302034746649475555481),(719,12080783499),(727,36890539538093969251068308095581241496),(736,1013431426891849943),(737,86871284777103),(744,864776895596863519),(749,9150449851754554531870),(750,37783396366871904888553497),(752,8080538682834816122944),(760,106115221422141),(761,986375190282633249),(764,8670987650769452753078),(765,5276061569845184159766),(766,124825907809688310046449686),(767,138554371571884),(768,107),(769,1523770),(771,1917158),(776,36574175444400737622622240),(778,8265105218154795892800),(787,9224385467731911786650),(793,136355885252788),(794,138554908508340),(805,36574286156377732552253472),(808,12281839674),(811,864777999538323489),(818,986406530055766216),(822,80273610948623),(827,8670879544582354354314),(828,36573400654127493898756127),(833,67103315953341614378197025),(847,1013428677173059743),(848,37783396411920545747304477),(849,3449143),(850,3481969),(852,3547451),(854,1121520016703488160),(857,18136064199188913963876374),(858,3514649),(861,64986847074673984699244608),(862,3383583),(866,864778000343892001),(867,3547423),(868,14499591230488700059682),(869,8228229747156544340001),(870,3187043),(871,623991603198879133623097155617),(872,1878069771875745852),(876,36574286156395326617550880),(877,9076635854412245549202),(879,616563961856321681208038318158),(880,37781330205429911982964758),(882,999905230819926155),(884,3547447),(885,3383611),(886,3416379),(889,13872496542762679066649),(890,4169401060404111015953),(895,3547457),(896,711649014735487006),(899,986376289995956359),(903,1008911880251637793),(904,3383631),(905,135255702593695),(908,3514711),(910,1040456323392037047),(911,309512515282083774287235506198),(913,3514715),(914,123160268890208),(915,127558852821175),(916,80273610948720),(921,3514721),(922,702641815480746012),(924,1116972981198831736),(926,12986944724889504055321),(930,122608030245033),(931,3416435),(935,1035950524472975542),(936,1117015867252219983),(938,4612231016111217016920),(940,35062206468091818094813210),(947,11585118278274758623261),(950,3383667),(951,8523395679382079324310),(954,12952928272),(959,8670974137219241312424),(962,14967070750),(967,7969808679346279465096),(974,963870386419859479),(990,5801393134317497642352485331558432),(995,1013428127618302105),(1000,864776895664201787),(1007,1135026959375114318),(1012,819735405792378934),(1014,864771402066083904),(1015,864776895597092923),(1017,80273610948686),(1018,8080642278820653785222),(1026,1022417731398590602),(1030,1135006073687965820),(1048,15436562490),(1054,139104865444013),(1078,12886384784),(1081,94905288935630121780789279),(1105,1107987775196700807),(1108,16644882552),(1119,11437373169657520209951),(1120,458065623187141105205698052118),(1121,1117015863091658841),(1122,10551947470165694996502),(1123,238048629948448),(1124,157784281120800),(1125,3449209),(1126,1008911880251736097),(1127,8264979067335235330075),(1129,26599578134303431016497166),(1130,36574286124865180886564896),(1132,8191178614880561422481),(1133,1035948325248360595),(1135,2892091),(1137,128658431598775),(1139,129205166981262),(1140,1004403334365520010),(1142,86441553801713007995387935),(1143,864776897878794299),(1145,11806461178467179749408),(1146,14429937823),(1148,123705729663121),(1154,1445688469694595114),(1160,37783211944482009621430304),(1161,137454457438423),(1162,968361891486449817),(1170,4612172457769041354784),(1179,1008886590141939808),(1185,170978420654112),(1187,1544767111539646486),(1188,8191322748760469225625),(1190,3449175),(1192,26599578080260235488083990),(1194,37783396384898398025883670),(1197,1121523315372531878),(1198,127005875388566),(1199,1396148323769171990),(1202,3416445),(1203,9150593972441799458873),(1205,7896012694752607789190),(1208,1294366),(1210,1572928),(1211,4280040989702083723286),(1214,1139539913308070061),(1215,999887088878043275),(1216,999886538988003475),(1218,8670969634721742692491),(1225,129758144315579),(1226,18136064257745605194104854),(1227,1414163272303042586),(1229,986406526632845459),(1231,3416411),(1235,127005875323022),(1236,26599578080260235488075790),(1237,15436333086),(1241,15436611648),(1242,15101321329),(1250,37783396384898949862441016),(1252,986375740105891990),(1253,968361341596418201),(1256,1711436585998450748),(1257,309520072027714081350872203293),(1260,1277980),(1262,571983612040409045366091284506),(1265,1884387),(1266,1135043456143368222),(1270,8265127720761850642528),(1272,12987070831177367224352),(1273,1053944578527314058),(1274,1396148323836420118),(1275,1035927981263085710),(1276,968361891486474387),(1280,1126029114626760843),(1283,1441218405574565920),(1285,65894390138245978464043143),(1286,1116998272918880313),(1288,968380033428332691),(1292,1013431976446304413),(1294,1053944578527420558),(1295,134704537428114),(1296,6510223377),(1298,1013430875927601309),(1299,9113412235774139252814),(1300,1693481561116835896),(1302,138554237534395),(1307,37782326473739374294351901),(1313,986394433817034909),(1314,1121525515335483579),(1315,13872514559909296537625),(1317,7932852140254388469906),(1318,1121531561642565801),(1319,999919524538212491),(1321,2398328948755641090062),(1323,119860996235419),(1326,999886538987937931),(1327,1013431976446238880),(1328,74961702850856956909060248),(1332,66496823744058005826723980),(1333,1013431976714641568),(1334,9335178537559157080281),(1336,3579082729848245288992),(1344,10551929440923711389721),(1345,986406526565720217),(1350,1108012515953549478),(1353,16926990841650492131688462),(1355,981886983818403975),(1357,29319698144468883111936022),(1361,29319698112917294823981078),(1362,29319698112917294823981070),(1363,626473226413097953296685138059),(1364,10551803340134145040406),(1366,1121515066753458342),(1367,12765709902292852490266),(1370,129205166858375),(1371,999886538719543441),(1372,9187537022178104402101),(1376,16926990841650492131721238),(1378,8670816494189987397802),(1379,1139516820946149533),(1381,9076798002144061571207),(1382,4612208486017445355549),(1385,29319845736435318991872026),(1387,10551929453568162258970),(1390,1040455771220271273),(1391,1058469622188785869),(1392,8301904116411758010391),(1396,614076294640027436117242904608),(1397,8043492068451037167649),(1398,1040432681274564761),(1399,999887088878010507),(1404,135255433986217),(1405,137455665471710),(1406,1058472918575620231),(1409,9298285042264241316042),(1410,83569393803297),(1413,344407298161287724538416036308078697906198),(1414,137454457438391),(1418,1013428124329910414),(1419,269902967976462551764787347462),(1420,63144820787425168969048615455581233184),(1422,9335178537559157080276),(1428,4612122917624928198735),(1431,11806461196059701379097),(1433,106690950599804599530684447),(1435,129208120205527),(1437,135255702618331),(1438,1058472920925036759),(1440,1819510327235371014),(1442,8523395679932774531207),(1444,9224214310052061986962),(1445,29319845686869884500394006),(1446,226503757856800),(1448,75566055071195379569180874),(1449,74357129089431368774181011),(1451,9076798003243573190857),(1452,8523395681032353800393),(1453,6825588058842579779598),(1456,1121525515335458975),(1458,1040433780786192519),(1460,8523395679932774801543),(1461,1121525515335483611),(1462,1499200),(1464,8670834505289022357643),(1468,1441220604597854240),(1470,1058472920925003963),(1471,1765467131706925062),(1472,9224218816401273946282),(1473,1135044011805515977),(1478,1139547610694869214),(1479,8043645194137707954209),(1480,1139539913039519931),(1481,139104731619550),(1483,127005942538291),(1486,40878264105125320818365988107130699922),(1488,10551929453568162258958),(1491,194068164837408),(1493,12987052816778589241376),(1496,3615971714397513334806),(1498,1121523315305160857),(1500,1540281106246066198),(1501,27506309415020548453507086),(1505,75264709082506013191692441),(1509,227808473500905415388657041433),(1511,623997044508896167758241661088),(1515,8191178615430451503246),(1519,116009685147786),(1522,9076811512392046551190),(1524,1490998),(1525,1116998272919207993),(1526,129205167079578),(1527,37782510941179012280967200),(1528,11843318655411644792849),(1529,8154433776309922652310),(1533,1116998272918601785),(1534,1126002723327918234),(1538,12214460470),(1539,129205234262170),(1543,9187491980133980053648),(1546,37783396371375504717447200),(1549,9113750042584395628682),(1550,106115020071065),(1554,29319808824933322819051542),(1556,770202957992124550),(1557,1666456668978987090),(1561,9076798003243572650119),(1563,98416425255046),(1565,1126002723394896011),(1566,127005942538390),(1568,1396148323836420134),(1570,999917325514956935),(1575,968361341193633816),(1576,986376289995858059),(1577,13651113082135461191735),(1578,1108014715848589424),(1580,1445686270402904102),(1582,9076838540038198575247),(1584,963870386017198219),(1588,12617969311018801094687),(1590,837756402579128347),(1592,12987070831177165439005),(1597,999887088878010503),(1598,999887088878035079),(1599,986376289995923603),(1601,1139534415279677597),(1608,9076838540038198575238),(1610,4612208486017780899869),(1612,9224362949182877229083),(1615,74357129084918423297974419),(1617,75565981279710536294424733),(1620,1135026963334570077),(1622,609136020754371208081289920646),(1627,1139535512979595432),(1629,981886980864598043),(1630,1058470171877269642),(1648,12987016787981905813536),(1654,15101321246),(1659,1008911880117420065),(1661,1117015867252736089),(1663,14295900304),(1665,963853889651286094),(1667,4612208495364367941682),(1669,9076635854963142459558),(1671,619035913036677173053786128527),(1674,1121520015226929305),(1680,8302034753247350628509),(1682,1008925627905581208),(1687,8191178615430451536019),(1693,999887088878067851),(1694,8302034749948479815824),(1695,8191178615430451511449),(1699,9076626847212521013386),(1700,824246153117810826),(1703,9298285042264240914602),(1708,9076635854412245622919),(1711,8670834500341220032651),(1712,8043492070650799120522),(1713,711653962940539014),(1716,124806650757288),(1717,1117019716348993704),(1720,9150296712868308394014),(1723,16912449615),(1726,12987016787981905428497),(1728,1058448727910523015),(1730,16643981391),(1731,1121531561172869304),(1732,12618117932005862875158),(1736,4612231004014038671389),(1737,100616723685511),(1739,4464634533428104454169),(1742,1040454121818611890),(1743,127005942538418),(1744,1008911880251097121),(1746,1135044010798751913),(1747,8302034751046783672473),(1748,1040449723772100767),(1749,9076838540038198714502),(1752,1121530462734835865),(1753,10201473048),(1754,86446239720617418101612566),(1758,98967590600782),(1767,15704997946),(1769,15705309280),(1776,1139534413736353945),(1783,9261387045016817623193),(1786,1013416029702013070),(1787,999887088878043281),(1788,9076635854963142344851),(1790,1753174),(1791,9187586568371209437337),(1794,9224362949183415074843),(1798,50478224155869445255217178),(1799,1121502422235340957),(1803,2398346977999168208922),(1805,1013416031648391321),(1810,2398346977999235465258),(1811,309502843506551433487194472470),(1813,9187586568371209511065),(1814,137454725709997),(1818,1107989424464371878),(1819,1058472920925036727),(1820,1139547610694795447),(1822,1126029111069892747),(1828,1666395639909113906),(1830,1008911880251703329),(1833,26296202859679909463449626),(1834,1134992873239355453),(1836,12987052816778924843040),(1838,9664471121),(1841,15033172047),(1843,1878064822395527218),(1845,9335174020214291865753),(1848,981870485908709403),(1851,9076626847211648532614),(1861,981871590655615111),(1865,66498483964537087903039633),(1868,986374640459890766),(1869,9731702848),(1886,37783396389387154447810586),(1906,1835104),(1911,42041906585667374903234593635350020248),(1915,981883686357368922),(1917,1116976276981882958),(1924,9150593984536695742522),(1925,1134992874514653262),(1927,9298122867041077305433),(1930,12081004712),(1934,27506309415035391927640086),(1939,1139547060938743981),(1942,8191178615430451437703),(1943,8191075032089131925643),(1944,29319808829438023770046493),(1945,1139539913844965559),(1948,15436873824),(1963,842273747645841542),(1966,230),(1971,1107987775264055465),(1973,136354945843383),(1975,2064508),(1976,12987016787981636984849),(1978,26599578080275080573018137),(1979,1499303),(1980,9298285042258871926918),(1984,9076748446053338235030),(1987,1008911879848984609),(1988,67103131445364080509722713),(1990,8486367051903113371681),(1994,8191178614880561479833),(2003,94907539740198321588387890),(2005,1396217593270296598),(2006,1139539913844965591),(2007,702645114417717281),(2009,118208171548817),(2010,684613669787197518),(2012,684626315714240545),(2013,74962477654647042466726022),(2014,67103352950441143818174599),(2017,44131105699797613446176793),(2021,619041052373520705319171473547),(2022,534854175943384603354314457224),(2025,1917007),(2028,27808651527885493341773846),(2030,864778000343957537),(2033,234),(2035,124807523049625),(2038,864777999538044961),(2046,1022419930287661190),(2048,129207449002171),(2050,8670992149968684671127),(2052,138555109056590),(2075,127008761233591),(2076,7932964730244871307328),(2079,574471886302310373981977960519),(2081,1400667868462891030),(2091,619045284351858229449672007850),(2096,75564985011399973263483050),(2098,2398324455051618361358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457753 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c02c85871199 0x16605180430392 0x2b203bcf8d1115 0x1c3c01880790126) (w 0x72427282d3119a 0x16602c80a30086 0x3f7404fc1190801 0x10c02c8e4d019b)) (q (w 0xfcc2c140598146 0x100438786c509ca 0x28c02181c90026 0x3f7202cc0590806) (w 0x1640188e4d0232 0x332018c0a30086 0x11f202cc0a30086 0x3ef2066c2b304d2))) (q (q (w 0x160c29d83f3090a 0x4dc002801301b2 0x72402c84e5020e 0x3742c140d58062) (w 0x13943c7813701aa 0x7240098059020e 0x2ba018c031000a 0xc46d080598c0a)) (q (w 0xc602180130146 0x4a40218e631b41 0x160a051c0431b42 0x14ec0e480d589ca) (w 0x10c04f80a30026 0x14bc362409f8146 0x27c02180dd9fba 0x4c0e0409f8146)))) (q (q (q (w 0x14ec0508582820f 0x4a67d789748227 0x160c2c38535071e 0x4de02181c90026) (w 0x104c29b8faf0fd9 0x4dc26d82e10b82 0x454089899b0062 0x72408381030026)) (q (w 0x313c55b41078086 0x7940f0800f0812 0x5bc0ae85e10e6a 0xc40218013020e) (w 0x5da083c1c91336 0x7244cd803102de 0x78462781c08227 0x266c01880130e6a))) (q (q (w 0x31447d741378392 0x4de0e48137122a 0x10240ef8c510ef5 0x4dc3dc87ed122a) (w 0x7244cd80310086 0x28942d7824c826f 0x44c09b89150a76 0x724009810708f2)) (q (w 0x102462789c8820f 0x10c49b87ed03de 0x41c0e4899b0062 0x31447c34113813e) (w 0x10c0898a830392 0x24da089c09f020e 0x40c0df808d01da 0x4c089855119ee))))) (q (q (q (q (w 0x7244cd80310086 0x27b2089c09f020e 0x44c0b7815d01da 0x72404f899b020e) (w 0x2ada04fc0310086 0x3ecc67b40ed8026 0xb74083c0430aa2 0x40c58290388227)) (q (w 0x1aea076c0ed0086 0x10c0e480ed160a 0x4c52e8113020e 0x9ac02040ed820e) (w 0x7244fc4041815a 0x3cbc02180310336 0x3e1c08181c90026 0x2b608380ed0086))) (q (q (w 0xb842c18b5707e5 0x72423840ed8026 0x56403a815a820f 0x3f0c3f6407589ca) (w 0x1624272840900ea 0x10c0e4854d13f2 0x139409440758062 0x10c09441138086)) (q (w 0x4c0898586826f 0x1d408341138392 0x29458a40758226 0x102462784e51396) (w 0x3c11c823503d6 0xc402180130fda 0x4c69d81c913f2 0x582007c0750392)))) (q (q (q (w 0x17c0be80c9017a 0x4dc0818b150382 0xc40e48013001e 0x7c2007c0ad013e) (w 0x2b447c8031021a 0x1944fb4075801e 0x23e46fb89750d9e 0x2fa404680430026)) (q (w 0x24423082e10822 0x3c03a81c90012 0x1c40204065815a 0x1f1c2c384e105c2) (w 0x72404680310026 0x2b4007807500ca 0x1edc0e787d2801f 0x25c430285d08063))) (q (q (w 0x25d4032c1550083 0x3c021811900e3 0x236061872880eb 0x2467f686050cad) (w 0x1d6021800f00ea 0x10dc21d8a690909 0x3eb204fca5707a2 0x7b444740a58026)) (q (w 0x3684302860b00ee 0x10c007807500ef 0x4bc0648e92801f 0x3f406983e3097e) (w 0x18146d040758026 0x181401f8176815b 0x4c02c883a817b 0x10c03280598086)))))) (q (q (q (q (q (w 0x1941668f5c80cb 0x4c34184e50b06 0x16405180430392 0x11c2007c00f11ea) (w 0x29740f8404381da 0x7d4009819313f2 0x1894264897680b3 0x5417e406588de)) (q (w 0x3d435e817b1742 0x326399873c8147 0x1cf422284471351 0x4c6fe40d39666) (w 0x41e00981b281db 0x54c1158449060d 0x44e441886708e6 0x102208cc4d509e5))) (q (q (w 0x4de07684f309aa 0x181465d844b1501 0x156c05b847301ce 0x83409cc55b0aaa) (w 0x4f6076810719da 0x1a34142806d20ad 0x56e7f1806d8d1e 0x16fc3bf8281070d)) (q (w 0x157c02d855b1fc6 0xd2415a8d6882c3 0x58432e802f04d2 0x1d3c2aa806308e6) (w 0x56c009868f0c0a 0x156c2af89710272 0x16c09b80ed027a 0x41c05b84c7020e)))) (q (q (q (w 0x2f2c41a402f8812 0x1554830851d1976 0x2fa419e812b086a 0x21240538a4d179e) (w 0x49408c897103aa 0x16c2ad868f0d1a 0x16240098dfd0abe 0x131c08d802f0392)) (q (w 0x26d43d48107136a 0x2e439d402f820e 0x4660098566820f 0xa9c3f240c5818a) (w 0x90a092c84b10ce 0x4c193812b8c22 0x3b40628563024a 0x40fa092c0a7005e))) (q (q (w 0x1d74257864f0b72 0xc9c12a88c70e36 0x224442d8f3901ce 0x158c5b681250fba) (w 0x49601780ed018a 0x185209bc9471771 0x34c4334139876a 0x2fa209ec8210fca)) (q (w 0x3142b1813d0646 0xbc00981251bfa 0x203c069882682c3 0x1cf4093856c82e3) (w 0x53c35a8733002e 0x21743f886e71526 0x3dd44fa82c70072 0x1e740b88be901a6))))) (q (q (q (q (w 0x37f40628563027a 0x5840178013024a 0x158c095813c824f 0x4c0928dfd018a) (w 0x2095c161005e 0x15fc0c08a43058a 0x34c3f8883b01e6 0x49c1a8812b17d2)) (q (w 0x4c0928dfd005e 0x60b080c509fe 0x27d422280c90dcd 0x44b840c99eea) (w 0x2a4a000c0c50ac6 0x34e7ba82c7089a 0x232c37b8a470271 0x20b407d86c10d7a))) (q (q (w 0x374c42d832301a6 0x43ee88911032 0x37f406285630f3a 0x6009802f024a) (w 0x34e08f87250829 0x2db45f540018002 0x291c4424125864e 0x49e38d875d1772)) (q (w 0x2db2095c9551055 0x49409386ff076a 0x156c07684f300b6 0x4e6053802f0002) (w 0x1f9c3ea8d710bb9 0x2fa4053813901ce 0x3b42af805b09e6 0x4ac3de41398002)))) (q (q (q (w 0x1b1c37489f50266 0x13cc4da8323024e 0x3a42af805b0ab6 0xbc00080ed0272) (w 0x44da88b2824f 0x21340ea87e68257 0x49609289548267 0xf643b68c2b206d)) (q (w 0x291c4e287e10ea6 0x49406f812301ce 0xc0c239860b0266 0x16c01780a70d96) (w 0x156c0098dfd0abe 0x1552091c12b0002 0x48c5f481b11b2e 0x402d855b0256))) (q (q (w 0x609380131bfa 0xefc16083970a7d 0xdba091c2bf0422 0x111c2b841258002) (w 0x49e2998b330352 0x1a8c4a6836b0959 0x4943cd412b9196 0x25ac6cf40018002)) (q (w 0x68408c4125855a 0x155478e86508267 0x39c09989b5005e 0xed209cc0131bfa) (w 0x203c41286ff063a 0x39c5dc8f1d0e36 0x5864a189f4827b 0x20fc40b882b063a))))))) (q (q (q (q (q (q (w 0x37f409c80e7027a 0x4ca09cc02f0026 0xa2209ec139041a 0x16a4061886d1b02) (w 0x2fa414285f91572 0x101a061cfe3136a 0x2eec03f8263053e 0xa1406185551702)) (q (w 0x37f409c802f0d1a 0x4cc7f18013027a 0x278c2fc40c38002 0x4e409e8fe30186) (w 0xdf470286b28187 0x124c41382750bbe 0x13ec81b86051b26 0x126c7778f6f12b6))) (q (q (w 0x12dc1218fe3024a 0xcb41758e35155a 0x1a345b68255055a 0x156c0d080010d1e) (w 0x5c04541258026 0x3dd40a7814d1442 0x419418e8e5304f6 0xb1c3f8883b10b6)) (q (w 0x90c5f486030c0a 0x49409ccdfd0342 0x39c061855b005e 0x332092c0131bfa) (w 0x95468583170bf6 0x49409c868f16da 0x39c061855b005e 0x2ff2073c0131bfa)))) (q (q (q (w 0x17fc14289930a1e 0x3494120868d1fc6 0x1b7c17f412582b6 0x232407d413984aa) (w 0x20ec09c8813063a 0x3f8c302828510ae 0x68400080130486 0x3d7406180e70ab6)) (q (w 0x30c01a89708187 0xd472640c39eba 0x75467640e78186 0x30c07389b51092) (w 0x26ac0ea89b281cf 0x39c08f8f390abe 0xcf42a340c38186 0x4009868f0d1a))) (q (q (w 0x83c1908b7e81cf 0x46601a8118823f 0x28c17c811f05f9 0x1cac0a7814d0dd2) (w 0x397439e8aa30e6e 0x2fa430182c7057a 0x49442d87f1014e 0x39c4b882430c0a)) (q (w 0x16946fe8001005e 0x4c08c85630f3a 0x30c0c580c3014e 0x2143ba40e79eba) (w 0xbc05b85551776 0x33b400980c31bfa 0xbe073855b136a 0xba042c2b50a7d))))) (q (q (q (q (w 0xcf429f40d381a6 0x72c3df82bf0246 0x30c0008aeb0fb6 0x39e2af855b005e) (w 0xcf41df8397070d 0xbc0e480c3014e 0x42af805b0ab6 0x14fc15f87888233)) (q (w 0x26d467681d30232 0x46d280e708e6 0x4c0618dfd005e 0x10247ae80d300b6) (w 0x5040a885208003 0xa140d281a901f6 0x92c05586d6805f 0x34e46788768187))) (q (q (w 0x39e6b4849f18b9 0xd94009875110ad 0xb241958d9c8233 0xf6454d411f8002) (w 0x1a3c6de8af908b6 0x3c2c72a89108247 0x20f40d884211ede 0xac091823b04f2)) (q (w 0x47c076811916da 0xd400985670c06 0x24c21f81768057 0x42be859f056e) (w 0x116c0a08aa48127 0x13bc066820300fe 0x24c01580df187a 0x9543018119023e)))) (q (q (q (w 0x357c474402b8002 0x24e12a80010482 0xa8c15b82450135 0x24c6858d69019a) (w 0x1d144518c91048e 0x4009868f06a2 0x3b92049c255006a 0x4c2b380930056)) (q (w 0x4665f4802b806a 0x2fec09586fb0769 0x37f407a812710ce 0x4c1b28dfc823f) (w 0x2ccc1978baa8247 0x48c08f884b1076 0xac6fe811901ea 0x2324017411f8026))) (q (q (w 0x281a017c0131bfa 0x20b44fa817b0dee 0x21044b38dd3005e 0x46407a811f1122) (w 0xae009802b1bfa 0x342c61b8b711b9d 0x94461e8d9f05fe 0x1a3c19c82550536)) (q (w 0x2e0208cc0010026 0x1b41428f15053e 0x3f8c0008bb50d1a 0x1eec2368ca280db) (w 0x25343958c71095a 0x105c36086bd1ede 0x1a3407d8b912002 0x2fa4093834d1fc6)))))) (q (q (q (q (q (w 0x37f4000806d098e 0xd7441d40fb8026 0x3d403680fb098e 0x4646fe860317d2) (w 0x159a036c0350026 0x24e01a80130126 0x35c0bf81411c2d 0xc6c18c837d06a2)) (q (w 0x1b8418b865b143e 0x45da82331ede 0x1a3c4248dfd01ea 0x35e01a803b0026) (w 0x364716850f02fd 0x287c06b8f150c6a 0xc5c18c831b0cb6 0x1f241198f6f0dc2))) (q (q (w 0x1a34424803b054a 0x18141a880350d1e 0x37f407a8001176a 0x3f4c03682c70026) (w 0x37f426384cd103e 0x212201dc6050026 0xec40f80f5024e 0xee0098dfd0c0a)) (q (w 0x1b3410982291a0d 0xdf437080cb0636 0x196c7b784230c3e 0xb6419f8e6b06e6) (w 0xb1c2d280010d1e 0x18c05f819c8197 0x25f428784170a12 0x3c5414f82a11c5a)))) (q (q (q (w 0x171c43280cb017f 0x3d43f8885d0d1a 0x45da80131bfa 0x132426680cb9fc6) (w 0xb1c15287bb098e 0x35e0098dfd01ea 0x3665518c99055d 0x150c03280cb08ba)) (q (w 0x39ac1b98f6f082e 0xa943dd80010d1a 0x4c6fe80f5058e 0x1a3405f886501ae) (w 0x3d416382a50f76 0x45da80131bfa 0x28c10a40bf9fc6 0xb1c5bc8e170dee))) (q (q (w 0x3dbc03281e306fa 0x117403c84410bea 0x219406c845108b6 0x1fc442e868d082e) (w 0x1eec27c834301ae 0x37f407a82c7054a 0x159c05f834d0846 0x3f8c00080350026)) (q (w 0x24c01d883b1026 0xd4009856700da 0xd44b88ee50056 0xee56e8d6a8057) (w 0x3a6a032c1b71101 0x1c3c6d0860503ba 0x181444780350056 0x25c401580351b42))))) (q (q (q (q (w 0x3d44af402b806a 0x1b61048728806b 0x209c7848b291071 0x3d72049cdfd1056) (w 0x18443f1402b8056 0x2fe3ea87e50bb6 0x1622065c0f51e39 0x427b806307e6)) (q (w 0x357a031c05b0236 0xc12a89a71c7a 0x9c05b80bd050e 0xe01589b50d1a) (w 0x35e07a8113106d 0x21242ad802f0331 0xac4da881f01ea 0x82c031402f81da))) (q (q (w 0x21240178a0d030a 0x16c2ad80010006 0xe01589b50abe 0x4c34780271b55) (w 0x3d740018fe2805f 0x26d402d88b48007 0xadc3a28d5e81b3 0x2dc32b81b5017a)) (q (w 0xc4da855f04aa 0xba013c02b004e 0x3d740158027048e 0xbe0338296804f) (w 0x20d4033c37d0eb1 0x18c0d8802f1976 0xfc32b884902aa 0x26d42af805b0ab6)))) (q (q (q (w 0x9c5f481c901da 0x3f8c015800301b2 0x1a8c7d58dfe8007 0x187c31086ef1152) (w 0x54c1be8759132e 0xeec4d985f91062 0x1a3c00189e30c0e 0xac02d855b0002)) (q (w 0x3b40138be901ea 0x25c4015855b0aaa 0x36c001c02b0abe 0x1c24f8c90804f) (w 0x307415a8fe70572 0x1e00080130d1e 0x1a945528613111d 0x4ec2dc86c3098e))) (q (q (w 0x7c01485b5034e 0x95c55a85eb00fe 0x8bc17185e70cee 0x504287817508b6) (w 0x2ff415e826706da 0xae46b48295070a 0x3cc5168285056a 0x1a340998007004e)) (q (w 0xc00080130d1e 0xad40068182804f 0x9c15e82b9016a 0x20d2013c1a10006) (w 0x6c44ec88b5192a 0xbbc71589b50aaa 0x4c6fe868f1c36 0x156c001800100b6)))))))) (q (q (q (q (q (q (q (w 0xc15c8007010a 0xad42324013804e 0x415c855b0d1a 0xc01380070026) (w 0x67ae8fe30342 0x33b400087850189 0x33461e40018002 0x1e19c8aec8007)) (q (w 0x4e6708e5910cd 0xa013c5971139 0x2772001c255055a 0x170c36d402b81be) (w 0x3e047c4402f8006 0xc5c5cb403f8212 0x1afc376871f10e6 0x21c04e405b918a))) (q (q (w 0x208c163831f1582 0x18e0a98ad30a46 0x2064042c37d00f9 0x18e0a980631126) (w 0x54c1be802b00b5 0x16e0008f328057 0x219c409821f10d1 0x3bea043c83b104e)) (q (w 0xfe0008867007e 0x204a04ec0011725 0x21a41be802b00fa 0x20ec413849d10ce) (w 0x16c7f140b58342 0xc80289a6816f 0x2d40158d76818b 0x2d63018555016e)))) (q (q (q (w 0x1d4242849902f1 0x81c31e84bf16b2 0xbc431940758002 0x17d403c8689033e) (w 0x81c03a82d309be 0x2b4c28e80470f12 0x23bc33080df1bfa 0x66472987a906ea)) (q (w 0x93c02e807d1fc6 0x54c0d0881f141a 0x361403186051b0a 0x1bd40408082808f) (w 0xd4c03a877d14a6 0x131c26b80df16b2 0xdd43f78dfd10d2 0x2143088ac10f36))) (q (q (w 0xb1c01c807d036e 0x1fc4433881317f6 0x684023886510ba 0x405a860302a6) (w 0x3152023c5551dca 0x18fc0158fe30c0a 0x51c43440638002 0x18fc30180630056)) (q (w 0x33fc04f40638002 0x18f45ac84bf08ce 0x9dc276820b043a 0x23bc45a80df1bfa) (w 0x3f8c0cc8e530f52 0x93c02e807d010a 0x180c0a9881f141a 0x1814000804700c6))))) (q (q (q (q (w 0x82c06a405d9b0a 0x1e6c4348dfd0a9e 0xe40428e530fde 0x204c5fd82c700fa) (w 0x180c0a9805d10ce 0x1554000804700c6 0x1760008b0c808f 0x402381a1015d)) (q (w 0x11c0d080ac80c7 0xc5c1d7407580c6 0xb143a68d9f0dfe 0x21a402a861706fa) (w 0xec10e858b2012 0x181430083031fda 0x37f40d0847308f6 0x1d40318047001e))) (q (q (w 0xaa41e1879e80f3 0x7540d08079171e 0x1e60008075008e 0x874804806710d1) (w 0x54c30283031fda 0x3c6fe81a108f6 0x1d403c8be90aaa 0x31a023c04700c6)) (q (w 0x23b472986bf0c8e 0x11c4ba40638196 0x95431f802e808f 0x19e0008e36805f) (w 0x1d6229852d0add 0x113a033c067008d 0x88c044845507ba 0x1874114873b0156)))) (q (q (q (w 0x145428b846d081a 0x433385c70a3a 0xa4c22a822080f3 0x19cc492856f091a) (w 0xd5403a807914e2 0x1c443b689650e66 0x5040a7814d0dd6 0x385c37b86f90dfa)) (q (w 0xdf416385c716f2 0x199c18083ce80eb 0x16d203cc001130a 0x18f41f484c71452) (w 0x22fc06f8dfd168a 0x5ec465825713ea 0x261437b86fb0e52 0x68407183b50a8a))) (q (q (w 0x207c506800100ae 0x18146c28047049e 0x1e6a02dc60300b6 0xc9c6fc8e771146) (w 0xfc6fe4081862e 0x2dc201fc867099e 0xc5c0408d0b1ece 0x219412a803f0c22)) (q (w 0x1e201fc63f10ce 0x2d143b785451d32 0xdec12480df0f76 0x5ec3758c4113ea) (w 0x131c5a68001058e 0x2fec0db86111bfa 0x2194433803f1026 0x206301804700b6)))))) (q (q (q (q (q (w 0x226440f80751169 0x169402e86051006 0x20430180470cce 0x1be430686d080bb) (w 0xdf401f808715d2 0x174432900910d2 0x17677286030102 0x1b8203ac5b90db1)) (q (w 0x1744ba408181ea 0x10745ef8a8c80bb 0x145c31382f3068e 0x160431e866707aa) (w 0x2fa2041c0010596 0x27640d1814300fa 0x216023853b0a72 0x22660287d100f9))) (q (q (w 0x2fa410580390811 0x204c3f7807c813f 0x160c0a0809f0112 0x20e00082cb0106) (w 0x68c0a1807d1809 0x1b846bb408993b2 0x12fc23f8f78813f 0x14345f284e507d2)) (q (w 0x261418f809f01be 0x199c02e808917d2 0x226000863d008e 0x2594325860d0ce1) (w 0x402443486f906fa 0x2244328813010e 0x17430180850106 0x17603384f3008e)))) (q (q (q (w 0x204c5fd80f502c1 0x1746fe860300b6 0xc7c04f405b80ce 0x21a2041cbe901ea) (w 0x20c4098bfb0102 0x1746fe860300b6 0x16e4ba806709e6 0x6846d081dd1cc5)) (q (w 0x684048405d80b6 0x45c02d406780b6 0x20e29d841e8103 0x19c04180810605) (w 0x3c56f81a101ba 0x25d402e804700b6 0x22ca02dcfe3008f 0x1992009ce590026))) (q (q (w 0x40b2851504c2 0x269c03489f280bb 0x150406f8aa880cf 0x1a61be814313ba) (w 0x18fc12a8df91ced 0x20e32081ba8103 0x2160bd86eb05a9 0x3d72043c3350275)) (q (w 0x13458b405b80b6 0xd6c557866f01e2 0x1c8c3b181a5034e 0x1d2c3b686c70d52) (w 0x2ba026c5230e9a 0x45c640898002 0x1fc5ad8d0a8123 0x1c9c06f80c510da))))) (q (q (q (q (w 0x18dc0d08255005e 0xd5a04fc8e300b6 0x471c40ab8622 0x2be0008b6a815b) (w 0x7a205ac0010d21 0x195405540b78686 0x2da40d386bf0dda 0x1e4036810f0282)) (q (w 0x68405b81e900ba 0xdf42de86670c76 0x31202ec001116a 0x1762d4805d00fe) (w 0x10745008b030a2d 0x15c02e80231ef2 0x244a011c0010cce 0x23c062405d8002))) (q (q (w 0x27c04187270e52 0x187c25a406d80ae 0x34845708db480f3 0x45ac813f0b06) (w 0x10c24a8558811f 0x2b8425f858314be 0x10a04fc00101be 0x27c6da8211025a)) (q (w 0x89406140438002 0x23c02140ab84be 0x115a021c63709c6 0x12fa047c57113e2) (w 0xd1427584b50922 0x53405582fc816f 0x1e6a055c2c713ea 0x3d40728dfd016e)))) (q (q (q (w 0x441382c701be 0x10ac05c8b40816f 0x15b423783ef003a 0x234c01384af0ae2) (w 0x30e0538be88173 0x1cac01a825f0171 0x1af446586a3129a 0x3d45d08a930d82)) (q (w 0x1ccc7b840b9858e 0x53c055808b0dce 0x410c17e408b829a 0x15e200ac015002e) (w 0xd743f888650116 0x2e400a85690342 0xd9407a82c70b4a 0x15c200bcdfd0186))) (q (q (w 0x3c2459980f5065e 0x15a400b8827101e 0x1b2200bcdfd014e 0x1441ad82db051e) (w 0x92c36a820f029e 0x12bc112801d04be 0x1a8c4a68027006a 0x1b0423a86ed1196)) (q (w 0x2e844698a930d7e 0x31b200ec2c701ea 0x11b422685150a76 0x1b9c38c8c69095e) (w 0x6840a0814f0156 0x407a82c7002a 0x30747d38868802b 0x113400886ed1bc2))))))) (q (q (q (q (q (q (w 0x254456086bf0736 0x3d40d0801515ae 0x3b9400e807f058e 0x22d429d8362802b) (w 0x1ea410b80b10b06 0x426388b309aa 0x14ec25c87ba803b 0x85c058858310d2)) (q (w 0x181443384d50f36 0x131c0d08ee5003a 0x3ed4433401d8002 0xb1c00e8014804f) (w 0x180c6fe80c301ea 0x16947f18667002e 0x5459e8fe2802b 0x1d5443440158002))) (q (q (w 0x2e4c16f8ad310ca 0x13cc0658dfd0c7a 0x15540a98fe30186 0x35a00bc001002a) (w 0x1cc0d7401d899e 0x12fc56580fd0fe6 0x21a477d818d08da 0xb7c569886710ca)) (q (w 0x746fe863d1726 0x54c1638017098e 0x15547f180c30342 0x5e3018001002a) (w 0x35a00ec2e9077d 0xd60a982c700c6 0x2b0401c8d850021 0x84412c850d0812)))) (q (q (q (w 0x13942864039858e 0x12e47b74051813e 0x3eb401c89d900a2 0x54c01a8dfd0c7a) (w 0x542aa8fe3058e 0x5c77280a717d2 0x3f8a00ac6030002 0x400a86371676)) (q (w 0x28c0a780aa802f 0x1cdc3958aa30dd2 0x30743cf80cf09a2 0x3bdc022845f0f7e) (w 0x21e444088850f02 0xd607a82c70fee 0x3c3c4068c1d0289 0x3d401a80cb0866))) (q (q (w 0xfc40838228806b 0xc1c02a84250916 0x11cc06582831fb2 0xd443b80d3110e) (w 0x37f407a82bd056a 0x1e201ac2c70b8e 0x2dc3cd804d068a 0xb1c0a980eb01ca)) (q (w 0x13645a540398fe2 0x2b4c43480350072 0x2fa43008ee505be 0x54c7f18b93014e) (w 0x3e9a01ac0010aaa 0x147437688691a42 0x3f6426386bf0892 0x32c47683070456))))) (q (q (q (q (w 0x54c0d0847301ea 0x2e7201cc001058e 0x14c68a82b30b86 0x3c541ba82750492) (w 0xad44cb835b05fa 0x1b0437686a3057a 0x138c02180510d7e 0xb1c01a80391bfa)) (q (w 0x15542d281a102a6 0x36940538be9002e 0x547f186371726 0x28da00ac6030002) (w 0x173411340178a4e 0x13c12f82db051e 0x27d44cb835b0a0e 0x1ba4354899f0356))) (q (q (w 0x1c6c38a85950d8e 0x131c0248bb91762 0xb1c0078dfd01ea 0x5201ac15317d2) (w 0x29ac233403984de 0x2762021c0010b0a 0x10c29d85f3039a 0x7240d08adf057a)) (q (w 0x5401c8fe3001e 0x147433c84f2808b 0x1142aa80350b06 0x2fa40078dfd0392) (w 0x400a8039014e 0x14744608bce808b 0x15540a980350b06 0x1145b58b8d0c6e)))) (q (q (q (w 0x2fa407a81c91fc6 0x540078dfd014e 0x3d7430180010072 0xae41e28d4e802b) (w 0x340a01ccfe7183a 0x340c07f87f318fe 0x3f2a022c4ff144e 0x2bba024c0011402)) (q (w 0x544b8404d8002 0x31ec0b58176809f 0x14600081c1009a 0xae41c1800d02ed) (w 0x9241df858f0732 0xb1c4fa82fd062e 0x1163a8804480a7 0xa4402284d90ae1))) (q (q (w 0x1b9c39980130a3a 0x180c02880df00a6 0x2e4c7d68f271bfa 0x47ae8b6b009e) (w 0x31fc6d9805680a7 0x276435087ac80ab 0x1540bb870718fa 0x37f402284f30242)) (q (w 0x452740458002 0x33ec12984f280c7 0x31fc0b5805700aa 0x1d427940558002) (w 0xaf467d85b508b6 0x5dc12b8c7d005a 0x2cdc031804500aa 0x14c30181b100a2)))))) (q (q (q (q (q (w 0x3d745b580a7009e 0x146a016cee50002 0x199c004816f083a 0xc2416840098002) (w 0x1474563839f1302 0x133c798825b0f76 0x1bc30287f110ce 0x342022c00108e6)) (q (w 0x37c22d817d184a 0x26463d82bd0386 0x14e000855502ee 0x14c02485ab0b1d) (w 0x544b88555008a 0x19845c985a50b8e 0x3eb45c686031bfa 0x282a022cee50002))) (q (q (w 0x219a024c0011866 0x18144ec88691b22 0x3dba02ac06f1422 0x9244ec81411c4e) (w 0x163c372897f01be 0xb1c02a8177009a 0x18f402485550c06 0xb47ae804512e2)) (q (w 0x35da039c001002a 0x1f7c01984cf011e 0x6c462940138026 0x4c395876d0aaa) (w 0x1140398dfd0126 0x35f2009cf5d005a 0x1eec059876711be 0x43430281c510d2)))) (q (q (q (w 0xce000806f1422 0xe6c4ca833d0be1 0x25c06f82490282 0x5dc026858f12fe) (w 0x180c16f82c70066 0x544b880490aaa 0x26043dd40338002 0x21a412d8d03146e)) (q (w 0x11cc03786050fe2 0xad407040498002 0x14c0268c6112fe 0x180c16f82c70092) (w 0x2bec0198dfd0aaa 0x29c4b880130c6e 0x1142d285c7002a 0x3b940008f5d005a))) (q (q (w 0x560008c448027 0x4e06180131fc5 0x4407485fd0de5 0xc8c064402d8f36) (w 0xb430287a90432 0x15c4395872f1196 0x3eb46fe8cfb09e6 0x29c7ae8603171a)) (q (w 0x13c100845b03fa 0x230a016c0010026 0x1eb2019cefb0c0a 0x13cc46a86a10646) (w 0x1160d889d90066 0x1263dd876710d1 0x1aa40248605032d 0x32a42aa856f0e6e))))) (q (q (q (q (w 0x3d740228b6b0c6e 0x7f40168603058e 0x13c100845b03ee 0x3f8c77280010026) (w 0xb600085868027 0x1442022c0010b05 0x40e340498002 0x1ce00081c080a7)) (q (w 0x298203ac0010385 0x450c40798002 0x23e0008a5e8117 0x31f2049c00115f5) (w 0x464f409f8002 0x2ae0008b528147 0x369a058c0011a5d 0x41dc40b78002))) (q (q (w 0x31600083c08173 0x2972063c00109f9 0x479640c98002 0x3360008cac8197) (w 0x2362067c0011a7d 0x47ca40d18002 0x3560008df681a7 0x4c206bc0011489)) (q (w 0x455b40d98002 0x12e000804a81b7 0x1c7206ec00109e1 0x469d40e38002) (w 0x3ae0008aa681cb 0x2df2076c00117ad 0x42c940f18002 0x3d6000859c81e7)))) (q (q (q (w 0x2d4207dc0010561 0x41fa40fd8002 0x426000829c820f 0x65a086c0010291) (w 0x44a4410f8002 0x45e0008d3c8227 0x31ea082c0010209 0x153c0d640018002)) (q (w 0x3de208cc205158e 0x18c3338c7f013e 0x2fcc1fb846680c7 0x44c13f869f005a) (w 0xb6102810309ca 0x75c0c9850b07d9 0xb4272811303ce 0x303c13f402d840a))) (q (q (w 0x40e10284e30d5a 0x29c29d80a104fd 0x37d454b811c8143 0x14e415e80428227) (w 0x199c02e8adf040a 0x3fc01b8fcc8237 0x3de467f84670e0e 0x31fc297833501ea)) (q (w 0x4201bc667040a 0x1d44fa8099017a 0x3af43b581410dd2 0xe0427982c713a2) (w 0xaf4021851d1ede 0x2764301805101be 0x2408d80370142 0x814333805d15be))))))))) (q (q (q (q (q (q (q (w 0xf140058c1a8023 0x13b46f080b71ad2 0x9c074858c8017 0x2f428e8db30f76) (w 0x25404c8043011a 0x44c301855501d6 0x37f4005811900f2 0x198404e80a51e4e)) (q (w 0x3eea005c011040a 0x3c6fe40378462 0x4e137801280a3 0x101a02ec0f900e5) (w 0x18dc70782b501ce 0x4c061408d8572 0x2761a28dee8027 0x13c009800b1eb9))) (q (q (w 0x2447f1400b9fc6 0x3832005cf5d0016 0x1342c783810296 0xa640de817713b2) (w 0xb1c102802d00aa 0x1d2016c5551ede 0x29c0c7803901c2 0x741684039856a)) (q (w 0x19cc0a08375032a 0x10c03d851d0a06 0xad4072803900f2 0x5c391876313b2) (w 0x3924239874b0eda 0x155415e802d1bfa 0x8140088f6f0362 0x2c0278f5d0026)))) (q (q (q (w 0x467f18603058e 0x26404b80bd0f75 0x2342398113002e 0x3dbc2aa81031bfa) (w 0x27400980af057a 0x4c7ae8637016a 0x2c16380111fc6 0x29c5f4804f0c06)) (q (w 0x460ab805c8017 0x7fc031401399ee 0x76406e8778803b 0xb60e487d30062) (w 0x14ec29a838f0d89 0x2b7c19480f3008a 0xc600781c90016 0xb6005802d1049))) (q (q (w 0xe618e80e90dc1 0x1f943ee84cf017d 0x21dc0328882809b 0x3d740238970809f) (w 0x18f438940558016 0x18e4fc803680bb 0x5431e81f301f6 0xcc772406583e6)) (q (w 0x641bc84888067 0x1bfc3748325165e 0x188c39b88030f52 0x23542b886110b36) (w 0x1945f5803309e6 0x169417a805908b6 0x1f200ccee5058e 0x2947b740598296))))) (q (q (q (q (w 0x2192032c31f03f6 0x3ecc0198611021e 0x13cc18f806508b6 0x25d477285550032) (w 0x180c31e805500ba 0x86200ccf5d0016 0x15c2fe87290096 0x2eac0db88d50e56)) (q (w 0x3b94279831f099e 0x1340ae810d08b6 0x3d7402382f512ea 0x37c02940338016) (w 0x1f413980990282 0x15c47787c90e52 0x3b94279831f036e 0x25d402680090066))) (q (q (w 0x11c17a86031bfa 0x2d32019c00b1eba 0x2540868141010a 0x2eaa025c4f3063e) (w 0xc7c025845b174e 0x1341638ee509e6 0x11c3018dfd12ea 0x11e17a8f5d0016)) (q (w 0x13cc26781b705cd 0x13c23980471dca 0x2c6fe89750066 0x39403140198032) (w 0x5631e81f9002a 0x15542798d911edd 0x294301801513b2 0x647ae805500ba)))) (q (q (q (w 0x199c0fc84c4802b 0x1cc0ff879a8067 0x9cc0a080df01d2 0xc7c3f787bb00fa) (w 0x23cc13a8904808f 0x181405e88ef0372 0x2401984f3008e 0x5da025c2c71bfa)) (q (w 0x46072809f0022 0x3dbc330854f1615 0x9c3cd8c1501d2 0x251c6c4402789e6) (w 0x9c30287a90432 0x13cc2aa84730022 0x1f22013c2f503f2 0x11c30288ef00b2))) (q (q (w 0x9e01384f30aaa 0x12c013831f09e5 0x3d7402a860312ea 0x546fe80190016) (w 0xacc13a8e24802b 0x6e00d8ee48033 0x3d7400a80550016 0x4dc06f88f8804f)) (q (w 0x153c13e84c7018e 0x365c20440479906 0xcc2aa80470362 0x6e2019c4f30022) (w 0x29b407e81770bb2 0x14e413e8045085a 0x2656f80090cce 0x276400e81e10811)))))) (q (q (q (q (q (w 0x260e4800f0012 0x13b410e803d0661 0x3184060817c803b 0x3c7d788f901ee) (w 0x3dbc56689d8807b 0x11cc01e801d0362 0xc7c01980090aaa 0x9c301897509e6)) (q (w 0x3d7417a800b00aa 0x54028800f0392 0x240488f5c8013 0x199c0498008801f) (w 0x54c70b40159eba 0x25c416f828d003b 0x15547728f6f12ea 0x9e00786030016))) (q (q (w 0x3162008c1f30021 0xc7400c83b10492 0x667d980950812 0xdf400c845b17dd) (w 0x25d42aa8ee51ede 0x444ec4019858e 0x3dbc00b80390812 0x37f44ba855508e6)) (q (w 0x180c01382c70032 0x25d200cc00f0016 0x7744b840278016 0x6400d80271dca) (w 0x6600a8f5d0016 0x3dbc4b8837d0039 0x9c00786030aaa 0x2d847ae4015802a)))) (q (q (q (w 0x37f200dc0150012 0x119c01c808f09c6 0x31406e84091706 0x767b781f90022) (w 0xdf43028e711c2d 0x37f42718b188067 0x1bac23986f70ec6 0x1f242938767002e)) (q (w 0x15547b7801d0066 0x9c00d8603058e 0x3c7ae8637002a 0x36200ac0090032) (w 0x18147f680350116 0x2242aa89710082 0xbd4005802d0062 0x2400c8f5d0c6e))) (q (q (w 0x1df200dc0150392 0x3ee4204860503d6 0x27640e4801101ba 0x15547b78473002e) (w 0xb1c02886370e26 0x6400a801b0c06 0x9c7ae8009001e 0x4c7c340099fc6)) (q (w 0x3e04a81c9047e 0xa1c23e832d0101 0xea008c337134e 0x3243e04013848e) (w 0x2f0a00acf87126e 0x16c4b840178672 0x2b45f440198016 0x2fa200dc0090032))))) (q (q (q (q (w 0xadc1ac401d8012 0xb6017895d055a 0x4408288a31a05 0x6a40d2807f0282) (w 0x2cdc6fe802d01be 0x18141d986f70d7a 0x199c31d837d066e 0x180c4b8802b0aaa)) (q (w 0x8c036402d9eba 0x107407740238016 0xce414d808102ca 0x1a44ec80230486) (w 0xac2aa8667005a 0x180c4b88ee51eba 0x7419b80271ede 0x3f8c00d800b0032))) (q (q (w 0x8e302803e8037 0x95400986db00de 0x2c3208f5d022a 0x2c0118f5c805b) (w 0x3d72011c01d004e 0x3d72017c247062a 0x3ddc2c7872916ca 0xb4017802300de)) (q (w 0x8e013801b003a 0xb7c05983170de9 0x2cdc30280111b52 0x9c00d80831eba) (w 0xb6011801d015a 0x2a40598bf10765 0x2d94003801106fa 0x180c7ae86051ede)))) (q (q (q (w 0x9c00d80ad005a 0x292a003c01d0046 0x4608a88db0fea 0x3f8a013c10101b5) (w 0x440664007800e 0x20c08a86db04aa 0x1ca42c782468023 0x3d7412a8b65062a)) (q (w 0x18ec003806f0022 0x3b9400d8023003a 0x26404b822e800f 0x42001c00312ba) (w 0x44400040118c82 0x7e41b480e5059e 0x7fc134834e8003 0x20440280a3055a))) (q (q (w 0xec009858f006e 0x18fc12a800b1ab2 0x1c00c801d1eba 0x216401588688027) (w 0x25c430280ad015e 0x745b68fe30c06 0x220200dcf5d0026 0x2b405788b50056)) (q (w 0x6c41a87e31fc6 0x4c7ae801d16da 0x394008839c8037 0x9546ac81f906d2) (w 0x39c408589dc8023 0x163c00887f30fde 0x180c30280af004a 0x4c31b800b1fc6))))))) (q (q (q (q (q (q (w 0x2db412a801b000e 0xb0a011cf5d003a 0x2874033806b01ee 0x1ca416b80970b1e) (w 0x1bc0018111022a 0x6c00e82550046 0x3d74003800b0026 0x269c6148550800f)) (q (w 0x32c007802701aa 0x647ae800b0392 0x3e004800717d2 0x2546a4858f1439) (w 0x4e47c80f704aa 0x2fa400c8f5d001e 0x2d940cd400f8012 0x3e1c05880d302b2))) (q (q (w 0x2fa40e4800b19ee 0x3d7400c8009000e 0x404001401b801e 0x2db400080a31f5e) (w 0x6c31f81c904aa 0x245f480191eba 0x362000c00f000e 0x13dc6d880b90942)) (q (w 0x4ba001c0dd1fba 0xce467f8d87011e 0x1b1420080c509ee 0x18ec0e4800b0e1e) (w 0x240038be90002 0x2c03b8006801f 0x724005800f0006 0x1c5f480010c76)))) (q (q (q (w 0x17c73b40038012 0xce406780ed0156 0x7bc00a400f8c76 0x15440c080d10212) (w 0x724065800f0812 0x56419c8d46801f 0x33dc7c380b101a6 0x18ec0e4800b001e)) (q (w 0x3d72007c00917d2 0x3c0048be90026 0x4e00380010006 0x4200ac63b002d) (w 0x4001800f0c76 0x3d74003800917d2 0x3c00980150252 0x72400580010006))) (q (q (w 0x6004800717d2 0xe340004003870a 0x263348000800f 0x2005c2850001) (w 0x5cc000400f82ea 0x4e0b380008023 0x200ac16d0001 0x5a4000401782c6)) (q (w 0x6e1c480008033 0x200ec15f0001 0xe54000402386da 0x9e13c8000804b) (w 0x2015c3910001 0x32f4000402d9876 0xc64738000805f 0x2019c2950001))))) (q (q (q (q (w 0x2e0400040359ffa 0xee60380008073 0x201ecbed0001 0x35c000403f84c6) (w 0x1165c880008083 0x2023ccb70001 0xfec000404b9692 0x13e6878000809b)) (q (w 0x2028cac50001 0x28b4000405381c6 0x15e55a800080ab 0x202cc0f10001) (w 0x2ff4000405b95fa 0x17e14b800080bb 0x2031c8f50001 0x41c000406180c2))) (q (q (w 0x19e7ab800080cb 0x1f52000c1870001 0x1b1c1d9881115ae 0x280401740698dfe) (w 0x15c01a402f8012 0x25c03340359ac2 0xf6000803d0132 0x1482033c86d0755)) (q (w 0xc2035c1a715ae 0x100200fc01f0042 0xcc6b481350576 0x72400381890056) (w 0x2e0058fe2800f 0x32010c5ab0169 0x12c02e803b053e 0x26c15d800b0012)))) (q (q (q (w 0x4016804b000a 0x67f1800b0012 0x1f9c4f289d30f5d 0x163ea85db0fb6) (w 0x8e47bc80250071 0x36004801d002e 0xdd46fe80bb0fd9 0x3de4011863d00ca)) (q (w 0x1fa4380822f006e 0x2c7ae87390cda 0x400780110012 0x1f7405d8840801f) (w 0xae22d8bab1032 0x1a0458e84a5010d 0x12402185d50436 0x1cdc0158539022e))) (q (q (w 0x18f41ba8dfd00d2 0x9b457c80390b66 0x114161886d04d2 0x240a08065009a) (w 0x16c00080110026 0x13cc03f801f00ae 0x2c12b82b30052 0xe0a008c00f1eba)) (q (w 0xa614f80670006 0x1afc3a381b10c31 0xb144b88dfd00d6 0x162c02c80290046) (w 0x3c02d801100aa 0x40a08f5d0026 0xfa007c0090016 0xc2008c2bb1ac6)))))) (q (q (q (q (w 0x11c014c04f0042 0x34007802f0012 0x3d74000800b0022 0xad40018d688057) (w 0x2fa447989748007 0x13cc0d386bd0dee 0x1401082b300fe 0x240a083750006)) (q (w 0x44006800f005e 0xac7ae80010016 0x2c7ae800d0052 0x4007802f0012) (w 0x944368050800b 0x2ec4ba401180ca 0xdd400d8be912e2 0x15540d88e668037))) (q (q (w 0xb144b881a70d7e 0x37f4008801b0046 0xacc03f84f303a2 0x1402d82571d16) (w 0x5047ae8009001e 0x167f1800b0002 0x1540198003077d 0x3d7403282b9056a)) (q (w 0x1c01c40038392 0x17c01a801f10da 0x7400b800d005e 0xc0048f5d0026) (w 0x2c000800300e2 0x3daa000cfe3000a 0x1047ae800100a6 0x142000cfe31eba)))) (q (q (w 0x3f8c0318061053e 0x9c0dc82368007 0x400c80151eba 0x9040138002800b) (w 0x3d74000806300c2 0xf41238c5c8007 0x1840138005134e 0x95431f800100c6)) (q (w 0xf5d0006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h87 h88 h95 h97 h103 h120 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457753 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4008,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z811,(R u98 Z1837 98),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z302,(R Z4129 u120 120),Z302,Z302⟩,Z1058,(R (R Z2111 u97 97) u121 121),(R Z3224 u128 128)⟩,⟨Z544,Z1370,(R (R Z2297 u47 47) u61 61),Z3620⟩,⟨Z671,Z1510,(R Z2482 u128 128),Z3908⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,(R u65 Z117 65),(R u65 Z117 65)⟩,Z829,(R (R Z1901 u97 97) u103 103),(R u57 Z2966 57)⟩,⟨⟨Z383,Z4151,Z383,Z383⟩,(R u88 (R u82 Z1114 82) 88),(R u98 Z2160 98),Z3331⟩,⟨Z565,Z1402,Z2331,Z3737⟩,⟨Z724,Z1545,(R u98 (R u82 Z2586 82) 98),Z3931⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4070,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z910 82),Z1955,(R u127 Z3063 127)⟩,⟨(R u65 Z443 65),(R u88 Z1225 88),Z2220,Z3463⟩,⟨Z618,Z1437,Z2363,Z3816⟩,⟨(R Z773 u95 95),(R u34 (R u1 Z1663 1) 34),Z2693,Z3952⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4108 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z986 18),Z2052,(R u127 Z3152 127)⟩,⟨Z513,(R u82 Z1319 82),Z2254,Z3572⟩,⟨Z651,Z1480,(R u127 Z2420 127),Z3868⟩,⟨Z789,Z1764,(R Z2747 u119 119),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4014,(R u65 Z28 65),(R u65 Z28 65)⟩,Z815,(R u98 Z1841 98),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z318,Z4134,Z318,Z318⟩,Z1069,(R u34 Z2125 34),Z3228⟩,⟨Z548,Z1381,Z2304,Z3641⟩,⟨Z703,Z1529,(R Z2487 u128 128),(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4054,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z1912 34),Z3003⟩,⟨⟨(R u88 Z391 88),Z4156,(R u88 Z391 88),(R u88 Z391 88)⟩,(R u82 Z1121 82),Z2170,Z3339⟩,⟨Z590,Z1421,Z2341,Z3756⟩,⟨(R (R Z749 u31 31) u47 47),Z1551,Z2624,(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4075 u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,Z917,(R u55 Z1970 55),(R (R Z3092 u59 59) u64 64)⟩,⟨(R u65 Z450 65),Z1262,Z2224,Z3488⟩,⟨Z627,Z1441,Z2368,Z3837⟩,⟨Z777,(R u34 (R Z1729 u2 2) 34),(R u55 Z2703 55),(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4113 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u88 (R u82 Z1007 82) 88),(R (R Z2061 u103 103) u120 120),(R u127 Z3165 127)⟩,⟨Z522,(R u82 Z1328 82),Z2258,Z3579⟩,⟨Z656,Z1493,Z2435,Z3878⟩,⟨Z793,Z1792,(R Z2752 u119 119),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4035,(R u1 Z92 1),(R u1 Z92 1)⟩,Z819,Z1866,(R u55 Z2865 55)⟩,⟨⟨Z331,Z4139,Z331,Z331⟩,(R u18 Z1082 18),(R u34 Z2137 34),(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128)⟩,⟨Z555,Z1391,Z2323,Z3680⟩,⟨Z715,Z1534,(R (R Z2538 u97 97) u121 121),Z3919⟩⟩,⟨⟨⟨Z172,Z4059,Z172,Z172⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),(R Z3013 u121 121)⟩,⟨⟨(R u1 Z408 1),Z4161,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u87 Z1167 87),(R (R Z2196 u47 47) u59 59),Z3412⟩,⟨Z598,Z1426,Z2345,Z3761⟩,⟨Z757,(R (R Z1629 u31 31) u64 64),(R Z2642 u119 119),Z3941⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4085,(R u1 Z211 1),(R u1 Z211 1)⟩,Z952,Z2011,Z3112⟩,⟨(R Z483 u2 2),(R Z1283 u121 121),Z2230,Z3496⟩,⟨Z633,Z1447,Z2374,Z3854⟩,⟨Z781,(R u98 Z1739 98),Z2719,Z3964⟩⟩,⟨⟨⟨Z277,(R Z4120 u120 120),Z277,Z277⟩,(R u82 Z1011 82),(R u57 Z2070 57),(R (R Z3199 u61 61) u64 64)⟩,⟨Z529,(R u82 Z1334 82),Z2265,Z3595⟩,⟨Z660,(R Z1497 u95 95),(R (R Z2460 u47 47) u64 64),Z3896⟩,⟨Z797,(R u34 Z1801 34),Z2768,(R Z3993 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4041,(R u1 Z102 1),(R u1 Z102 1)⟩,Z823,Z1887,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨(R u87 Z343 87),(R Z4145 u120 120),(R u87 Z343 87),(R u87 Z343 87)⟩,(R u82 Z1107 82),(R u98 Z2152 98),Z3321⟩,⟨Z559,Z1395,Z2327,Z3722⟩,⟨Z720,Z1539,(R u34 (R u18 Z2560 18) 34),Z3925⟩⟩,⟨⟨⟨Z184,Z4064,Z184,Z184⟩,(R u82 Z903 82),(R u98 Z1943 98),(R u127 Z3050 127)⟩,⟨(R u1 Z421 1),(R u88 (R u87 Z1213 87) 88),Z2214,Z3452⟩,⟨Z614,Z1430,Z2358,Z3765⟩,⟨Z765,(R u88 Z1643 88),Z2647,Z3946⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4104 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,Z963,Z2020,(R Z3119 u128 128)⟩,⟨Z498,Z1288,Z2242,Z3506⟩,⟨Z646,(R (R Z1471 u31 31) u61 61),Z2380,Z3861⟩,⟨Z785,Z1746,Z2736,Z3970⟩⟩,⟨⟨⟨Z288,Z4125,Z288,Z288⟩,(R u87 Z1051 87),Z2091,Z3220⟩,⟨Z539,(R (R Z1364 u31 31) u59 59),Z2269,Z3615⟩,⟨Z667,Z1502,Z2466,Z3902⟩,⟨Z807,(R u98 Z1827 98),Z2789,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4009 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,Z812,(R u98 Z1838 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z305,Z4131,Z305,Z305⟩,(R u87 Z1063 87),(R (R Z2114 u97 97) u121 121),(R Z3225 u128 128)⟩,⟨Z545,Z1371,(R (R Z2299 u47 47) u61 61),Z3632⟩,⟨Z694,Z1516,(R Z2484 u128 128),Z3909⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4049,(R u65 Z118 65),(R u65 Z118 65)⟩,Z830,Z1905,(R u57 Z2969 57)⟩,⟨⟨(R u88 Z385 88),Z4152,(R u88 Z385 88),(R u88 Z385 88)⟩,(R u88 (R u82 Z1115 82) 88),(R u98 Z2161 98),Z3333⟩,⟨Z571,Z1404,Z2332,Z3739⟩,⟨(R Z746 u47 47),Z1546,(R u98 (R u82 Z2587 82) 98),Z3933⟩⟩,⟨⟨⟨Z194,Z4072,Z194,Z194⟩,(R u82 Z912 82),(R u55 Z1961 55),Z3071⟩,⟨(R u65 Z446 65),(R (R u88 Z1234 88) u120 120),Z2221,Z3464⟩,⟨Z621,Z1438,Z2364,Z3829⟩,⟨(R Z774 u95 95),(R u34 (R u1 Z1666 1) 34),(R Z2696 u120 120),Z3954⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4109 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u88 (R u82 Z997 82) 88),Z2055,(R u127 Z3153 127)⟩,⟨Z515,(R u82 Z1322 82),Z2255,Z3574⟩,⟨Z652,Z1481,(R u127 Z2424 127),Z3873⟩,⟨Z790,Z1769,(R Z2748 u119 119),(R Z3977 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4015,(R u65 Z29 65),(R u65 Z29 65)⟩,Z816,Z1850,(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨(R Z323 u23 23),Z4135,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1074,(R u34 Z2128 34),(R u127 Z3253 127)⟩,⟨Z550,(R Z1388 u95 95),Z2309,Z3651⟩,⟨Z704,Z1530,Z2488,Z3916⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4055,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1916 34),Z3004⟩,⟨⟨Z392,Z4157,Z392,Z392⟩,(R u88 (R u87 Z1156 87) 88),(R (R Z2191 u47 47) u59 59),Z3341⟩,⟨Z593,Z1423,Z2342,Z3758⟩,⟨(R (R Z750 u31 31) u47 47),Z1552,Z2635,Z3938⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4077,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z940 u23 23),(R u55 Z1974 55),(R (R Z3093 u59 59) u64 64)⟩,⟨(R u65 Z452 65),Z1264,Z2227,Z3489⟩,⟨Z628,Z1442,Z2369,Z3840⟩,⟨Z778,(R u98 Z1735 98),(R u55 Z2712 55),Z3959⟩⟩,⟨⟨⟨Z244,Z4115,Z244,Z244⟩,(R u88 (R u82 Z1008 82) 88),(R (R Z2062 u103 103) u120 120),(R u127 Z3166 127)⟩,⟨Z524,(R u82 Z1329 82),Z2259,Z3589⟩,⟨Z657,(R Z1494 u95 95),(R (R Z2456 u47 47) u64 64),Z3879⟩,⟨Z794,(R (R Z1794 u97 97) u103 103),Z2753,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4038 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,Z820,Z1867,(R (R Z2885 u24 24) u64 64)⟩,⟨⟨(R u87 Z332 87),Z4140,(R u87 Z332 87),(R u87 Z332 87)⟩,(R u18 Z1083 18),(R u98 Z2145 98),Z3317⟩,⟨Z556,(R Z1392 u95 95),Z2324,Z3716⟩,⟨Z716,Z1535,(R (R Z2539 u97 97) u121 121),Z3921⟩⟩,⟨⟨⟨Z174,Z4060,Z174,Z174⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),(R Z3015 u121 121)⟩,⟨⟨(R u1 Z411 1),(R Z4163 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2201,Z3418⟩,⟨Z599,Z1427,Z2355,Z3762⟩,⟨Z759,(R (R (R Z1630 u24 24) u31 31) u64 64),(R Z2643 u119 119),Z3942⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4095 u120 120),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u87 Z960 87),Z2013,Z3113⟩,⟨Z486,(R Z1285 u121 121),Z2232,Z3498⟩,⟨Z634,Z1453,Z2375,Z3858⟩,⟨Z782,(R u98 Z1740 98),Z2731,Z3965⟩⟩,⟨⟨⟨Z281,Z4122,Z281,Z281⟩,(R u82 Z1012 82),(R u57 Z2076 57),(R (R Z3200 u61 61) u64 64)⟩,⟨Z530,Z1337,Z2266,Z3596⟩,⟨Z663,(R Z1499 u95 95),Z2462,Z3897⟩,⟨Z804,(R u34 Z1810 34),Z2776,(R Z3994 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4043,(R u1 Z103 1),(R u1 Z103 1)⟩,Z824,Z1888,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨(R Z348 u103 103),(R Z4146 u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u82 Z1108 82),(R u98 Z2154 98),Z3325⟩,⟨Z560,Z1399,Z2328,Z3724⟩,⟨Z721,Z1540,(R u34 (R u18 Z2561 18) 34),(R Z3928 u103 103)⟩⟩,⟨⟨⟨Z185,(R Z4067 u103 103),Z185,Z185⟩,(R u82 Z906 82),(R u98 Z1944 98),(R u127 Z3051 127)⟩,⟨(R u65 Z434 65),(R u88 (R u87 Z1214 87) 88),Z2217,Z3456⟩,⟨Z615,Z1432,Z2359,Z3773⟩,⟨Z768,Z1644,Z2671,(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4105 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,Z967,Z2021,(R Z3120 u128 128)⟩,⟨(R Z509 u66 66),(R u18 Z1299 18),Z2250,Z3521⟩,⟨Z647,(R (R Z1473 u31 31) u61 61),(R u127 Z2411 127),Z3863⟩,⟨Z786,Z1751,Z2743,Z3971⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4126,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u87 Z1052 87),Z2094,Z3221⟩,⟨Z541,(R (R Z1366 u31 31) u59 59),Z2271,Z3616⟩,⟨Z668,Z1503,Z2468,Z3903⟩,⟨Z808,(R u98 Z1828 98),Z2799,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4010 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z813,(R u98 Z1839 98),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z309,Z4132,Z309,Z309⟩,(R u87 Z1064 87),(R (R Z2115 u97 97) u121 121),(R Z3226 u128 128)⟩,⟨Z546,Z1375,(R (R Z2300 u47 47) u61 61),Z3635⟩,⟨Z695,Z1527,(R Z2485 u128 128),Z3911⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4050,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R u1 Z833 1) 18),(R u34 Z1910 34),(R u57 Z2971 57)⟩,⟨⟨Z386,Z4153,Z386,Z386⟩,(R u82 Z1119 82),(R u98 Z2163 98),Z3335⟩,⟨Z584,Z1412,Z2333,Z3741⟩,⟨(R (R Z747 u31 31) u47 47),Z1547,Z2594,Z3934⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4073,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z914 82),(R u55 Z1964 55),Z3086⟩,⟨(R u65 Z447 65),Z1235,Z2222,Z3465⟩,⟨Z622,Z1439,Z2365,Z3833⟩,⟨(R Z775 u95 95),(R u34 (R u1 Z1669 1) 34),(R Z2699 u120 120),Z3955⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4110 u103 103) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z998 82),(R (R Z2058 u103 103) u120 120),(R u127 Z3154 127)⟩,⟨Z518,(R u82 Z1323 82),Z2256,Z3575⟩,⟨Z653,Z1490,(R u127 Z2427 127),Z3874⟩,⟨Z791,Z1780,(R Z2749 u119 119),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4016,(R u65 Z31 65),(R u65 Z31 65)⟩,Z817,Z1852,(R u55 Z2860 55)⟩,⟨⟨Z328,Z4136,Z328,Z328⟩,Z1076,(R u34 Z2131 34),(R u127 Z3255 127)⟩,⟨Z551,(R Z1389 u95 95),Z2311,Z3661⟩,⟨Z706,Z1532,(R u57 Z2499 57),Z3917⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4056,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1918 34),Z3007⟩,⟨⟨Z401,(R Z4158 u120 120),Z401,Z401⟩,(R u88 (R u87 Z1158 87) 88),(R (R Z2193 u47 47) u59 59),Z3385⟩,⟨Z594,Z1424,Z2343,Z3759⟩,⟨Z752,Z1606,Z2636,Z3939⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4078,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u87 Z948 87),(R u55 Z1977 55),(R (R Z3094 u59 59) u64 64)⟩,⟨Z455,Z1267,Z2228,Z3491⟩,⟨Z630,Z1444,Z2370,Z3841⟩,⟨Z779,(R u98 Z1736 98),(R u55 Z2713 55),Z3960⟩⟩,⟨⟨⟨Z262,Z4117,Z262,Z262⟩,(R u88 (R u82 Z1009 82) 88),Z2064,Z3177⟩,⟨Z525,(R u82 Z1331 82),Z2261,Z3591⟩,⟨Z658,(R Z1495 u95 95),(R (R Z2458 u47 47) u64 64),Z3881⟩,⟨Z795,(R (R Z1795 u97 97) u103 103),Z2755,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4039,(R u1 Z100 1),(R u1 Z100 1)⟩,Z821,Z1875,(R u57 Z2922 57)⟩,⟨⟨(R u87 Z334 87),Z4142,(R u87 Z334 87),(R u87 Z334 87)⟩,(R u18 Z1095 18),(R u98 Z2148 98),Z3318⟩,⟨Z557,(R Z1393 u95 95),Z2325,Z3718⟩,⟨Z718,Z1536,(R u34 (R u18 Z2551 18) 34),Z3923⟩⟩,⟨⟨⟨Z175,(R Z4061 u120 120),Z175,Z175⟩,(R u82 Z901 82),(R u98 Z1938 98),(R Z3016 u121 121)⟩,⟨⟨(R u1 Z415 1),(R Z4164 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u88 (R u87 Z1210 87) 88),Z2203,Z3437⟩,⟨Z612,Z1428,Z2356,Z3763⟩,⟨Z761,(R (R (R Z1631 u24 24) u31 31) u64 64),(R Z2645 u119 119),Z3944⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4099,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u87 Z961 87),Z2016,Z3117⟩,⟨Z488,(R Z1286 u121 121),Z2233,Z3500⟩,⟨Z643,(R (R Z1469 u31 31) u61 61),Z2376,Z3859⟩,⟨Z783,(R u98 Z1742 98),Z2732,Z3966⟩⟩,⟨⟨⟨Z282,Z4123,Z282,Z282⟩,Z1023,(R u57 Z2080 57),(R (R Z3201 u61 61) u64 64)⟩,⟨Z531,Z1341,Z2267,Z3613⟩,⟨Z664,Z1500,Z2463,Z3899⟩,⟨Z805,(R u34 Z1812 34),Z2787,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4045,(R u1 Z104 1),(R u1 Z104 1)⟩,Z825,Z1898,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z353,Z4149,Z353,Z353⟩,(R u82 Z1109 82),(R u98 Z2157 98),Z3327⟩,⟨Z562,Z1400,Z2329,Z3733⟩,⟨Z722,Z1541,(R u98 (R u82 Z2577 82) 98),Z3929⟩⟩,⟨⟨⟨Z187,Z4068,Z187,Z187⟩,(R u82 Z907 82),(R u98 Z1948 98),(R u127 Z3061 127)⟩,⟨(R u65 Z437 65),(R u88 (R u87 Z1216 87) 88),Z2218,Z3460⟩,⟨Z616,Z1433,Z2361,Z3774⟩,⟨(R Z771 u95 95),(R u88 Z1649 88),Z2681,Z3950⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4106 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,Z970,Z2028,(R Z3122 u128 128)⟩,⟨(R Z510 u66 66),(R u18 Z1302 18),Z2252,Z3524⟩,⟨Z648,Z1478,(R u127 Z2414 127),Z3864⟩,⟨Z787,Z1753,Z2744,Z3972⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4127,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u87 Z1053 87),Z2097,Z3222⟩,⟨Z542,(R (R Z1367 u31 31) u59 59),Z2273,Z3618⟩,⟨Z669,Z1504,Z2470,(R Z3906 u103 103)⟩,⟨Z809,(R u98 Z1829 98),(R Z2802 u120 120),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4013,(R u65 Z26 65),(R u65 Z26 65)⟩,Z814,(R u98 Z1840 98),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z315,Z4133,Z315,Z315⟩,(R u87 Z1065 87),(R (R Z2116 u97 97) u121 121),(R Z3227 u128 128)⟩,⟨Z547,Z1377,(R (R Z2302 u47 47) u61 61),Z3639⟩,⟨Z701,Z1528,(R Z2486 u128 128),Z3912⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4053 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R u1 Z836 1) 18),(R u34 Z1911 34),Z2991⟩,⟨⟨(R u88 Z387 88),(R Z4154 u120 120),(R u88 Z387 88),(R u88 Z387 88)⟩,(R u82 Z1120 82),Z2166,Z3337⟩,⟨Z588,Z1413,Z2339,Z3745⟩,⟨(R (R Z748 u31 31) u47 47),Z1548,(R u55 Z2606 55),Z3935⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4074,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 (R Z916 u66 66) 82),(R u55 Z1968 55),Z3087⟩,⟨(R u65 Z449 65),(R u57 Z1248 57),Z2223,Z3467⟩,⟨Z626,Z1440,Z2367,Z3835⟩,⟨(R Z776 u95 95),(R u34 Z1719 34),Z2700,Z3956⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4112 u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1000 82),(R (R Z2060 u103 103) u120 120),(R u127 Z3164 127)⟩,⟨Z519,(R u82 Z1325 82),Z2257,Z3578⟩,⟨Z654,Z1491,(R Z2430 u103 103),Z3875⟩,⟨Z792,Z1781,(R Z2750 u119 119),Z3980⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4034,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z818,Z1854,(R u55 Z2862 55)⟩,⟨⟨(R u87 Z329 87),(R Z4137 u120 120),(R u87 Z329 87),(R u87 Z329 87)⟩,(R u18 Z1081 18),(R u34 Z2135 34),(R u127 Z3258 127)⟩,⟨Z554,(R Z1390 u95 95),Z2317,Z3670⟩,⟨Z713,Z1533,Z2511,Z3918⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4058,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),Z3010⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,(R u88 (R u87 Z1161 87) 88),(R (R Z2195 u47 47) u59 59),Z3399⟩,⟨Z595,Z1425,Z2344,Z3760⟩,⟨Z755,(R (R (R Z1628 u24 24) u31 31) u64 64),(R Z2641 u119 119),Z3940⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4079 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u87 Z950 87),(R Z1980 u47 47),(R (R Z3096 u59 59) u64 64)⟩,⟨Z459,Z1273,Z2229,Z3495⟩,⟨Z632,Z1446,Z2371,Z3848⟩,⟨Z780,(R u98 Z1737 98),(R u55 Z2716 55),Z3962⟩⟩,⟨⟨⟨Z275,Z4118,Z275,Z275⟩,(R u82 Z1010 82),(R u57 Z2067 57),(R (R Z3198 u61 61) u64 64)⟩,⟨Z528,(R u82 Z1332 82),Z2262,Z3593⟩,⟨Z659,(R Z1496 u95 95),(R (R Z2459 u47 47) u64 64),Z3895⟩,⟨Z796,(R u34 Z1800 34),Z2767,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4040,(R u1 Z101 1),(R u1 Z101 1)⟩,Z822,Z1886,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨(R u87 Z340 87),Z4144,(R u87 Z340 87),(R u87 Z340 87)⟩,(R u88 (R u82 Z1103 82) 88),(R u98 Z2151 98),Z3319⟩,⟨Z558,Z1394,Z2326,Z3719⟩,⟨Z719,Z1538,(R u34 (R u18 Z2557 18) 34),Z3924⟩⟩,⟨⟨⟨Z176,Z4063,Z176,Z176⟩,(R u82 Z902 82),(R u98 Z1942 98),(R u127 Z3049 127)⟩,⟨⟨(R u1 Z417 1),Z4167,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u88 (R u87 Z1211 87) 88),Z2205,Z3445⟩,⟨Z613,Z1429,Z2357,Z3764⟩,⟨Z763,(R (R Z1632 u24 24) u64 64),(R Z2646 u119 119),Z3945⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4103 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u87 Z962 87),Z2019,(R Z3118 u128 128)⟩,⟨Z497,(R Z1287 u121 121),Z2240,Z3505⟩,⟨Z645,(R (R Z1470 u31 31) u61 61),Z2377,Z3860⟩,⟨Z784,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2733,(R Z3969 u103 103)⟩⟩,⟨⟨⟨Z287,Z4124,Z287,Z287⟩,(R Z1046 u23 23),(R u57 Z2083 57),Z3209⟩,⟨Z532,(R (R Z1363 u31 31) u59 59),Z2268,Z3614⟩,⟨Z666,Z1501,Z2465,Z3901⟩,⟨Z806,(R u98 Z1826 98),Z2788,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4046 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,Z828,(R (R Z1900 u97 97) u103 103),Z2965⟩,⟨⟨(R Z379 u24 24),Z4150,(R Z379 u24 24),(R Z379 u24 24)⟩,(R u88 (R u82 Z1113 82) 88),(R u98 Z2158 98),Z3328⟩,⟨Z564,Z1401,Z2330,Z3735⟩,⟨Z723,Z1542,(R u98 (R u82 Z2583 82) 98),Z3930⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4069,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z909 82),(R u98 Z1950 98),(R u127 Z3062 127)⟩,⟨(R u65 Z440 65),(R u88 Z1222 88),Z2219,Z3462⟩,⟨Z617,Z1436,Z2362,Z3793⟩,⟨Z772,(R (R Z1655 u95 95) u128 128),Z2682,Z3951⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4107 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z972 18),Z2031,(R Z3123 u128 128)⟩,⟨Z512,(R u82 Z1316 82),Z2253,Z3525⟩,⟨Z650,Z1479,(R u127 Z2418 127),Z3866⟩,⟨Z788,Z1763,Z2745,Z3974⟩⟩,⟨⟨⟨Z300,Z4128,Z300,Z300⟩,Z1057,Z2103,Z3223⟩,⟨Z543,Z1369,Z2276,Z3619⟩,⟨Z670,Z1508,Z2472,Z3907⟩,⟨Z810,(R u98 Z1836 98),(R Z2805 u120 120),Z4006⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
