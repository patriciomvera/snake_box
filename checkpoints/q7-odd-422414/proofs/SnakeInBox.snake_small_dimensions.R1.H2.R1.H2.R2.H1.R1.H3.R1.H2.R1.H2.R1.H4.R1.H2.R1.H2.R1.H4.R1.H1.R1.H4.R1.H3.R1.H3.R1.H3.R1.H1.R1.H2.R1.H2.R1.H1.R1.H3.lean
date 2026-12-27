import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2521637 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 128658296356966) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 3154436111) (lf 7852433491) (lf 3408169)) (node (lf 116560313385109) (lf 35737953558553) (lf 121510733373595) (lf 3539315)) (node (lf 103914386137229) (lf 12953526449) (lf 127008828350631) (lf 138548935098396)) (node (lf 1876137) (lf 7315529805) (lf 136905641074869) (lf 128655343566906))) (node (node (lf 110511187435657) (lf 91882494582086001678942224) (lf 1540279456911474758) (lf 3522875)) (node (lf 14429659287) (lf 136901614297257) (lf 68725987057693) (lf 3383707)) (node (lf 10738720918) (lf 1630279) (lf 130307900334283) (lf 12214255651)) (node (lf 3288670247) (lf 5436465223) (lf 2072701) (lf 13825065027))) (node (node (lf 112161730035853) (lf 12483723443) (lf 53332287348809) (lf 3342663)) (node (lf 7969822190145161576596) (lf 1548349) (lf 9298154428528259072156) (lf 85772107743256)) (node (lf 35736342732817) (lf 7047028807) (lf 130307900154029) (lf 119858445107246)) (node (lf 32438747504683) (lf 53331750412305) (lf 3195139) (lf 138552290541646))) (node (node (lf 936836693155217544) (lf 1499191) (lf 119311441666201) (lf 3408225)) (node (lf 120407194837147) (lf 106115557138589) (lf 15705342179) (lf 138548666662936)) (node (lf 123708011454623) (lf 50033081294923) (lf 7584194609) (lf 12214640694)) (node (lf 12684992683) (lf 1008921229322158224) (lf 3391773) (lf 138553095848026)))) (node (node (node (node (lf 1368215) (lf 15704391786) (lf 1368215) (lf 1368215)) (lf 11812593830) (lf 14564368595) (lf 3326259)) (node (lf 30238247673875) (lf 35737953542169) (lf 120960977551514) (lf 3375481)) (node (lf 8117288054694580748428) (lf 581699) (lf 127558852591782) (lf 105563719991326)) (node (lf 1368103) (lf 14027432139) (lf 2039929) (lf 12885450816))) (node (node (lf 1812062219) (lf 97318524493969) (lf 119311441748167) (lf 3440961)) (node (lf 118209782210711) (lf 136901614182553) (lf 123709890977949) (lf 95667175669776)) (node (lf 18144022470673) (lf 118211393167559) (lf 129758144512170) (lf 14630469667)) (node (lf 7046832169) (lf 5302214671) (lf 1711436585126035516) (lf 15435874371))) (node (node (lf 25840603750411) (lf 4094107701) (lf 66526426882073) (lf 3408215)) (node (lf 1269787) (lf 68723839311931) (lf 1585320401323098144) (lf 102264782405656)) (node (lf 53328528744465) (lf 5436416009) (lf 925803) (lf 126455514972206)) (node (lf 129205167038635) (lf 62128917192777) (lf 3350935) (lf 126458199326806))) (node (node (lf 7674638256168252833928) (lf 1396146124410372118) (lf 123709622395033) (lf 3539297)) (node (lf 119857371906203) (lf 139100905971869) (lf 958565) (lf 100066027552796)) (node (lf 123705863938193) (lf 120410416455883) (lf 62129722695729) (lf 12214730806)) (node (lf 11879686285) (lf 5839167571) (lf 3408159) (lf 15033303136)))) (node (node (node (node (lf 40133852274697) (lf 16912449648) (lf 40133852274697) (lf 40133852274697)) (lf 35737416622121) (lf 14832836821) (lf 3506487)) (node (lf 30238650327059) (lf 66524816023577) (lf 53332555817037) (lf 3539321)) (node (lf 1302559) (lf 630857) (lf 66528037642313) (lf 123155906297886)) (node (lf 11745435815) (lf 14832771277) (lf 1693419988130136120) (lf 123158187999296))) (node (node (lf 5033517067) (lf 864788446912544936) (lf 118761685926086) (lf 3178821)) (node (lf 84628054252200188107210772) (lf 1414163272303001642) (lf 121510733389981) (lf 113259361976336)) (node (lf 35736342749209) (lf 14430052551) (lf 1941613) (lf 16643981347)) (node (lf 12416524455) (lf 114363102478534) (lf 2072801) (lf 117661569302606))) (node (node (lf 1187857) (lf 12416622771) (lf 66526963769369) (lf 3359067)) (node (lf 32437673615379) (lf 68723839311925) (lf 15101272273) (lf 117657945423896)) (node (lf 88521357631633) (lf 15638012103) (lf 876647) (lf 138550143057966)) (node (lf 3288703019) (lf 114912858316945) (lf 3547567) (lf 138552827412566))) (node (node (lf 1812127763) (lf 101167352135846) (lf 9150593986187708924056) (lf 3211625)) (node (lf 85837127663781805736280084) (lf 35738222010417) (lf 2007269) (lf 117658213859356)) (node (lf 8265006124671490523280) (lf 119860593524939) (lf 203417436438578) (lf 12482797626)) (node (lf 15906218125) (lf 5839151123) (lf 3178789) (lf 15436914790)))) (node (node (node (lf 13490069641) (lf 62126769446957) (lf 14832803989) (lf 3359035)) (node (lf 10671562903) (lf 136901614297269) (lf 68725718605901) (lf 3391869)) (node (lf 88521357615255) (lf 1876169) (lf 1117020815994978472) (lf 10604118046)) (node (lf 12282355879) (lf 15906480269) (lf 16712016057) (lf 128655746220096))) (node (node (lf 95118293082253) (lf 3959873587) (lf 118211594469526) (lf 3293509)) (node (lf 119307280490633) (lf 103366643826858) (lf 123709890863261) (lf 128652524994576)) (node (lf 53330676293663) (lf 15503909063) (lf 68726792233005) (lf 105564793733166)) (node (lf 12416524425) (lf 1712209) (lf 1843393) (lf 126457662455886))) (node (node (lf 114909770817673) (lf 12416622741) (lf 123709622509769) (lf 3539291)) (node (lf 50031738740763) (lf 106115557187757) (lf 1013430876934635680) (lf 126454038577176)) (node (lf 106113677910169) (lf 14564270217) (lf 843823) (lf 113261912113206)) (node (lf 4094042157) (lf 123709085556881) (lf 3522833) (lf 126458467762266))) (node (node (lf 10182981059645553156114) (lf 1515577) (lf 1558296054712647706) (lf 3359091)) (node (lf 103914386186389) (lf 1441187618644951072) (lf 6913024039) (lf 126454307012636)) (node (lf 811043) (lf 5436448843) (lf 8121131061) (lf 123157785346106)) (node (lf 26941189316623) (lf 14631469267) (lf 3326245) (lf 1876080))))) (node (node (node (node (node (lf 1237129) (lf 15435956326) (lf 1237129) (lf 1237129)) (lf 97318524510375) (lf 6241853525) (lf 3244331)) (node (lf 116560313417877) (lf 66524816023607) (lf 120410684874907) (lf 3277173)) (node (lf 121506572181645) (lf 12953526433) (lf 127558852821190) (lf 95668115193886)) (node (lf 1482925) (lf 5436448781) (lf 139104664330421) (lf 12483166266))) (node (node (lf 1006739467) (lf 106114751783085) (lf 1540279456911474710) (lf 3350935)) (node (lf 118209782161559) (lf 136901614297241) (lf 105180088500219139439820828) (lf 83572547584016)) (node (lf 10671571094) (lf 47834058006599) (lf 130307900137643) (lf 12482723875)) (node (lf 3825541159) (lf 44535523106831) (lf 1711436585663037532) (lf 14362001475))) (node (node (lf 17043571204107) (lf 12483739827) (lf 66526963769431) (lf 3162443)) (node (lf 7969822186296669536392) (lf 35738222026805) (lf 1843297) (lf 86871619387416)) (node (lf 53328528777233) (lf 4899528713) (lf 1135037413930598604) (lf 123156980039726)) (node (lf 90068884478223274941366282) (lf 62127843434513) (lf 3227907) (lf 119861129461846))) (node (node (lf 936845489248239752) (lf 1396146674501828646) (lf 136903762043033) (lf 3440993)) (node (lf 120409073885339) (lf 106115557073053) (lf 827491) (lf 86871887822876)) (node (lf 88521223381137) (lf 58829979639883) (lf 7584161873) (lf 15369420854)) (node (lf 11611234445) (lf 1008921229187940496) (lf 3490077) (lf 15369764960)))) (node (node (node (node (lf 1630359) (lf 136355146301546) (lf 1630359) (lf 1630359)) (lf 11745444006) (lf 14832804051) (lf 3359031)) (node (lf 30238650343447) (lf 66524816023605) (lf 120410617757850) (lf 3408249)) (node (lf 8117414157133615939732) (lf 614467) (lf 127008761233574) (lf 10603749406)) (node (lf 56628540153895) (lf 14832738507) (lf 66528305946681) (lf 113262583201856))) (node (node (lf 2885804043) (lf 106114751783057) (lf 119311441748119) (lf 3506497)) (node (lf 14429905047) (lf 9150449853405433594024) (lf 139103053766869) (lf 100065222246416)) (node (lf 35736342749213) (lf 127007486189767) (lf 1062978719843958954) (lf 15435874339)) (node (lf 7046766601) (lf 5302181903) (lf 16980484285) (lf 15704342595))) (node (node (lf 43432789794827) (lf 3825639445) (lf 66526963769429) (lf 3424599)) (node (lf 32437673631771) (lf 68723570860085) (lf 1585320401323032608) (lf 105563317338136)) (node (lf 53330676293657) (lf 7047159881) (lf 925799) (lf 128654538260526)) (node (lf 129205167055019) (lf 53331750363153) (lf 3416479) (lf 128657222615126))) (node (node (lf 1543675923) (lf 101717107957927) (lf 136903761928345) (lf 3162467)) (node (lf 119859250954395) (lf 139100905906333) (lf 1876195) (lf 102265050841116)) (node (lf 123708011454621) (lf 129206509478091) (lf 7852417075) (lf 136351656640566)) (node (lf 15906250925) (lf 6107603027) (lf 3440927) (lf 136354475212896)))) (node (node (node (node (lf 1188989886728896521) (lf 138555109113976) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 35737416622097) (lf 16443449557) (lf 3522871)) (node (lf 47830836371475) (lf 94300641436780481642561560) (lf 68725987057755) (lf 3187075)) (node (lf 1288047087694594070) (lf 11953940565911115726914) (lf 108807456308923179341512744) (lf 15369224222)) (node (lf 127005338443943) (lf 15906513101) (lf 1693419987324829752) (lf 12885729344))) (node (node (lf 15944059559947) (lf 797232803100295312) (lf 972895731106496662) (lf 3195205)) (node (lf 84628054252200188107210760) (lf 1414163272303001626) (lf 139103053766813) (lf 119856431841296)) (node (lf 53328528793625) (lf 127008023109831) (lf 68727060930667) (lf 16912449571)) (node (lf 15637749927) (lf 13960339658) (lf 2072769) (lf 119860592590926))) (node (node (lf 82209907429036952849055752) (lf 12685058227) (lf 123709622509781) (lf 3391835)) (node (lf 50029859659795) (lf 68723839311917) (lf 123709622460577) (lf 119856968712216)) (node (lf 106113677910173) (lf 14564335817) (lf 876623) (lf 102266795671606)) (node (lf 4094009387) (lf 123709085573321) (lf 3383707) (lf 123159932829786))) (node (node (lf 3422740499) (lf 101167352135830) (lf 1794139) (lf 3244397)) (node (lf 85837127663781805736280076) (lf 1441187618913452080) (lf 1892455) (lf 119857237147676)) (node (lf 319523) (lf 128657491853515) (lf 203416228479026) (lf 113262180548666)) (node (lf 1433647) (lf 120410953392339) (lf 3195173) (lf 15704342629)))) (node (node (node (lf 11342651529) (lf 35737416572945) (lf 9003002018649834406036) (lf 3391803)) (node (lf 100615985504407) (lf 106115288719529) (lf 68725718605853) (lf 3416479)) (node (lf 87971601793174) (lf 1745101) (lf 1925227) (lf 136350046027806)) (node (lf 127005875364007) (lf 8707854109071898132620) (lf 16711884985) (lf 12885819456))) (node (node (lf 112710479126669) (lf 92484965266054652776169490) (lf 1777753) (lf 3342661)) (node (lf 119309428007061) (lf 103366643826842) (lf 139103053717661) (lf 9664593936)) (node (lf 18143888220177) (lf 1646665) (lf 110016382146554406048989228) (lf 11677491246)) (node (lf 15637881001) (lf 53331750412365) (lf 138555109933248) (lf 128656685744206))) (node (node (lf 114910844559497) (lf 12685058197) (lf 136904298930391) (lf 3244381)) (node (lf 50031738707987) (lf 106115557187741) (lf 1859683) (lf 128653061865496)) (node (lf 123705863954585) (lf 15638012041) (lf 647215) (lf 117659958689846)) (node (lf 7315267629) (lf 123709085524113) (lf 3178773) (lf 128657491050586))) (node (node (lf 99516339658901) (lf 35737953558581) (lf 1558296054712582170) (lf 3391859)) (node (lf 103914386186381) (lf 11806208974138999439392) (lf 6912794663) (lf 128653330300956)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 8389566549) (lf 12483076154)) (node (lf 3288719399) (lf 14631485651) (lf 3162407) (lf 16643981413))))) (node (node (node (node (node (lf 1368201) (lf 136354877866086) (lf 1368201) (lf 1368201)) (lf 96768768688294) (lf 6241820693) (lf 3326251)) (node (lf 1237015) (lf 66524279136297) (lf 120960977617098) (lf 3342709)) (node (lf 121508719730829) (lf 12953460897) (lf 127558852821158) (lf 100066161770526)) (node (lf 1876141) (lf 7315628109) (lf 1117027413064843444) (lf 136351925076026))) (node (node (lf 2885787659) (lf 97318524526737) (lf 1540279456911376406) (lf 3375425)) (node (lf 12282224791) (lf 106115288703129) (lf 123709890978005) (lf 85771570872336)) (node (lf 1318945) (lf 56630687948871) (lf 129207851638955) (lf 12885426211)) (node (lf 3825606697) (lf 5436465167) (lf 1711436585663037500) (lf 14630469699))) (node (node (lf 25840603766799) (lf 1482805) (lf 53332287348761) (lf 3342667)) (node (lf 7969822190145161576584) (lf 35738222026797) (lf 53332555800609) (lf 95667712540696)) (node (lf 53330676293661) (lf 5973352521) (lf 1135037413930598572) (lf 11677769774)) (node (lf 102816082665643) (lf 62128917192781) (lf 3293443) (lf 123159664394326))) (node (node (lf 936845490254913676) (lf 1396146674501828630) (lf 123709622493337) (lf 3490145)) (node (lf 120409073901723) (lf 139101174472877) (lf 860261) (lf 10469269532)) (node (lf 106113677893785) (lf 50033081278475) (lf 7584161841) (lf 126456051843126)) (node (lf 15906218155) (lf 1728595) (lf 3522845) (lf 126458870415456)))) (node (node (node (node (lf 1630375) (lf 138554169589866) (lf 1630375) (lf 1630375)) (lf 1450033) (lf 16443416787) (lf 3408183)) (node (lf 47830836387863) (lf 35737953443865) (lf 1810525) (lf 3424633)) (node (lf 8117414157133615939724) (lf 680003) (lf 1908841) (lf 113260301500446)) (node (lf 10847144907794660253730) (lf 15906480331) (lf 1693419988130267224) (lf 117660629778496))) (node (node (lf 2885902347) (lf 106114751766673) (lf 119311441649815) (lf 3522881)) (node (lf 1253401) (lf 9150449853405299277976) (lf 121510733455517) (lf 102264245534736)) (node (lf 53328528793629) (lf 13893181639) (lf 129758144315562) (lf 15704342563)) (node (lf 89464347826477860678582280) (lf 114912858300615) (lf 1139544861982818492) (lf 917571))) (node (node (lf 43433863667727) (lf 7852204085) (lf 66526963769417) (lf 3490135)) (node (lf 50029859676187) (lf 68723570860077) (lf 1585320401054597152) (lf 10201096216)) (node (lf 53330676293649) (lf 14027399367) (lf 925775) (lf 11677859886)) (node (lf 102266259734699) (lf 62128917192721) (lf 3449251) (lf 14362214486))) (node (node (lf 1812111379) (lf 100617327796375) (lf 9150593986187843240136) (lf 3309923)) (node (lf 119859250970779) (lf 9298010295745849426076) (lf 1908965) (lf 105563585773596)) (node (lf 106113677861009) (lf 129207314784459) (lf 203417436569682) (lf 138550679928886)) (node (lf 12684992653) (lf 6107619411) (lf 3490079) (lf 138553498501216)))) (node (node (node (lf 10268844169) (lf 62126769446959) (lf 14564368533) (lf 3211577)) (node (lf 47832446984211) (lf 106115288719541) (lf 53332555816989) (lf 3219847)) (node (lf 1288047087694594062) (lf 1679561) (lf 136904835915977) (lf 126454441230366)) (node (lf 12282306727) (lf 14027432077) (lf 16712114409) (lf 15369502784))) (node (node (lf 24740957921293) (lf 864788446778294416) (lf 118761685926038) (lf 3227973)) (node (lf 101715094462613) (lf 1414163272302936090) (lf 139103322218709) (lf 123154966773776)) (node (lf 35736342749201) (lf 14430101703) (lf 68727060930637) (lf 100067235512366)) (node (lf 12416589993) (lf 13960339654) (lf 2040033) (lf 123159127523406))) (node (node (lf 114908697043081) (lf 12148170901) (lf 136903762043093) (lf 3440987)) (node (lf 32437673615371) (lf 68723839311901) (lf 15101272225) (lf 123155503644696)) (node (lf 123705863954589) (lf 15638077641) (lf 876591) (lf 105565330604086)) (node (lf 3020251149) (lf 114912858284177) (lf 3211529) (lf 14630559834))) (node (node (lf 3422773267) (lf 101167352037526) (lf 1558296054712647754) (lf 3309933)) (node (lf 103914654638235) (lf 1441187618913452064) (lf 57731273482279) (lf 123155772080156)) (node (lf 352291) (lf 128657491869899) (lf 2007157) (lf 117660227125306)) (node (lf 26941189349415) (lf 119861130461395) (lf 3227941) (lf 15705350250)))) (node (node (node (lf 13490135177) (lf 62126769446953) (lf 1761367) (lf 3440955)) (node (lf 118208171548823) (lf 106115288719513) (lf 68725987057749) (lf 3506557)) (node (lf 87971601793174) (lf 1876173) (lf 7315742763) (lf 138549069316126)) (node (lf 15503581351) (lf 1695823) (lf 136904835801273) (lf 136352327729216))) (node (node (lf 112711552966797) (lf 102816619602099) (lf 53332287348821) (lf 3162439)) (node (lf 6789122479188201341064) (lf 103366643761306) (lf 139103053652125) (lf 136349106503696)) (node (lf 35736342732825) (lf 5436416071) (lf 139104127639757) (lf 113261375242286)) (node (lf 15637749897) (lf 53331750412361) (lf 3162371) (lf 13825343566))) (node (node (lf 114910844690577) (lf 16443154581) (lf 123709622509721) (lf 3318163)) (node (lf 50031738707979) (lf 103916399599773) (lf 106993846205060452603936802) (lf 10201464856)) (node (lf 106113677910161) (lf 8560262142083443769480) (lf 7584194665) (lf 119858981978166)) (node (lf 7315365933) (lf 1008921229322191048) (lf 3424537) (lf 14630649946))) (node (node (lf 117108525703317) (lf 66524279136309) (lf 1558295504352788506) (lf 3424627)) (node (lf 121506572230797) (lf 12953559225) (lf 128108608643271) (lf 10469900316)) (node (lf 1417385) (lf 7315497035) (lf 8389566517) (lf 15369453626)) (node (lf 3288719375) (lf 5973385299) (lf 3211559) (lf 16912449637))))) (node (node (node (node (node (lf 1630345) (lf 138553901154406) (lf 1630345) (lf 1630345)) (lf 11812593834) (lf 7852433429) (lf 3211569)) (node (lf 17044108140563) (lf 66524279136281) (lf 120960977617050) (lf 3252619)) (node (lf 6936696433977169445004) (lf 869298094524989600) (lf 1044962122311188646) (lf 102265185058846)) (node (lf 125356406571176) (lf 7315496973) (lf 1135041811574325428) (lf 138550948364346))) (node (node (lf 5033271307) (lf 106114751783081) (lf 1540278906820018198) (lf 3408193)) (node (lf 14429708439) (lf 106115288604825) (lf 123709890977997) (lf 86871082516496)) (node (lf 18144022470681) (lf 12027736546106405347394) (lf 129758144512202) (lf 13825064995)) (node (lf 3288670217) (lf 5302214727) (lf 1711436585662906428) (lf 15033172035))) (node (node (lf 43432789811215) (lf 7852171315) (lf 66526426882121) (lf 3359063)) (node (lf 7969822190145161560200) (lf 35738222026781) (lf 1585320401323098192) (lf 100065759117336)) (node (lf 35736342700049) (lf 7047094345) (lf 1135037413527748780) (lf 15369355310)) (node (lf 129204361732267) (lf 53331750395921) (lf 3326211) (lf 14362124374))) (node (node (lf 936845490254913672) (lf 1396146674501730326) (lf 136903762026649) (lf 3514795)) (node (lf 102265185861787) (lf 139101174472861) (lf 893029) (lf 95667980976156)) (node (lf 123705863938201) (lf 99740291179273090748661770) (lf 7583965233) (lf 128655075131446)) (node (lf 12685025453) (lf 50033618231379) (lf 3359007) (lf 128657893703776)))) (node (node (node (node (lf 108862792450184) (lf 16643981424) (lf 108862792450184) (lf 108862792450184)) (lf 35737416622125) (lf 14295916693) (lf 3424567)) (node (lf 47832447000599) (lf 66524816023593) (lf 53332555817045) (lf 3449251)) (node (lf 8117414157133615890572) (lf 811075) (lf 66528037642343) (lf 119857371365406)) (node (lf 100617059377319) (lf 13758980237) (lf 1693419988130267192) (lf 119859653066816))) (node (node (lf 5033385995) (lf 106114751733905) (lf 118211661586583) (lf 3547567)) (node (lf 84628054144109948558278664) (lf 1531963) (lf 139103053766861) (lf 105562780467216)) (node (lf 18144022437905) (lf 127008023060679) (lf 129207784521898) (lf 917539)) (node (lf 11879653543) (lf 114363102478534) (lf 2072825) (lf 16643981379))) (node (node (lf 9961593105863934074890) (lf 4094074901) (lf 53332287234073) (lf 3539287)) (node (lf 50031738724379) (lf 68723570860061) (lf 15101304993) (lf 113259898847256)) (node (lf 88521357631641) (lf 14564270279) (lf 925743) (lf 136351119769646)) (node (lf 128655344107691) (lf 123709085573325) (lf 3514795) (lf 136353804124246))) (node (node (lf 5570207763) (lf 828762948696850582) (lf 8265118743802991411352) (lf 3342691)) (node (lf 51129505521691) (lf 1581121) (lf 1941733) (lf 113260167282716)) (node (lf 123705863905425) (lf 129207314800843) (lf 203417436569650) (lf 105565599039546)) (node (lf 15906349229) (lf 50033618214931) (lf 3522847) (lf 15435874405)))) (node (node (node (lf 11342585993) (lf 62125695688721) (lf 16443482325) (lf 3277113)) (node (lf 47832447049751) (lf 101717107974297) (lf 68725718605909) (lf 3375485)) (node (lf 1288047087694561294) (lf 1745097) (lf 136904835915945) (lf 128653464518686)) (node (lf 127005875314855) (lf 15906611405) (lf 16712016089) (lf 126456722931776))) (node (node (lf 42333143965709) (lf 1466419) (lf 118761685827734) (lf 3260741)) (node (lf 119307817394327) (lf 1414162721943142426) (lf 123709890928797) (lf 126453501706256)) (node (lf 53328528793617) (lf 15503843527) (lf 68727060930605) (lf 102266258800686)) (node (lf 15637815465) (lf 13893189830) (lf 2040001) (lf 13825253454))) (node (node (lf 114910844559501) (lf 12685090997) (lf 119311441764505) (lf 3490139)) (node (lf 50029859659787) (lf 106115557187765) (lf 15101206689) (lf 15369175064)) (node (lf 88521357598865) (lf 15638143177) (lf 843855) (lf 12214362166)) (node (lf 7315234859) (lf 123709085573265) (lf 3244303) (lf 15369715802))) (node (node (lf 5570256915) (lf 100617260679318) (lf 12765561280206010400794) (lf 3285391)) (node (lf 86322065875085) (lf 1441187618913386528) (lf 6913024071) (lf 15369207836)) (node (lf 417827) (lf 1679437) (lf 8389599349) (lf 119859250413626)) (node (lf 3288719403) (lf 14363033811) (lf 3309861) (lf 917605)))) (node (node (node (lf 92919001391241) (lf 62126769446929) (lf 48934106587159) (lf 3506491)) (node (lf 12282175639) (lf 101717107875993) (lf 68725987057741) (lf 3539325)) (node (lf 10738720922) (lf 125358554317000) (lf 7181459531) (lf 11677319203)) (node (lf 15503646887) (lf 5436465227) (lf 1121530463204868280) (lf 138551351017536))) (node (node (lf 112161729937549) (lf 12215287987) (lf 66526426882133) (lf 3211591)) (node (lf 7969714099905612644488) (lf 102816283967642) (lf 9298167940976811344076) (lf 138548129792016)) (node (lf 53328528777241) (lf 5973286983) (lf 139104127639725) (lf 117659421818926)) (node (lf 1400875) (lf 62128917192783) (lf 3187075) (lf 136353267253326))) (node (node (lf 792721505079361672) (lf 9002857885867424759956) (lf 136903762043081) (lf 3375457)) (node (lf 102815008792731) (lf 139100906021021) (lf 15436906723) (lf 136349643374616)) (node (lf 123705863954577) (lf 1663051) (lf 7584194641) (lf 123157516910646)) (node (lf 11879686315) (lf 1008921229322190992) (lf 3522841) (lf 136354072559706))) (node (node (lf 117110136348821) (lf 35737953558569) (lf 121510733439131) (lf 3506547)) (node (lf 103914654638221) (lf 12953559217) (lf 128108608643239) (lf 136349911810076)) (node (lf 1482921) (lf 6241787981) (lf 112434676557187076642734132) (lf 126456320278586)) (node (lf 3154468879) (lf 6241820755) (lf 3309863) (lf 16913309820))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x205610b821f0e71 0x205435482150d5d 0x152c2a687b8902b 0x20661a9831e902f) (w 0x206e1db834d0765 0x2076401854f0e91 0x20742a585590e99 0x207e35085e6903b)) (q (w 0x114436c48218c4a 0x209635086249047 0x203c3f484510db9 0x20a606c8112904f) (w 0x1f7c38d87850272 0x20b61e883b29057 0xbe4316c5d10c59 0x201441187e4905f))) (q (q (w 0xbe42e7862a9047 0x1a3c34648318bda 0x1de241ac6291067 0xd4c238483781b2) (w 0x20e6230831e88e3 0x1a3441dc68f0cc5 0x20f62c884cd0d1b 0x163241fc1390999)) (q (w 0x3643bf450f8a1e 0x207c32f48418fb2 0x211635086889087 0x197c423c6a10c31) (w 0x200c1e686b69093 0x1c641e686a69097 0x164441a82f8909b 0x2116422860a909f)))) (q (q (q (w 0x1462428c36f0909 0xe2440c48538366 0xc7a42bc3b510ab 0x17ba42cc3d107aa) (w 0x72c10545ef8ba2 0x217610a82f890b7 0x217e3ee84950df9 0x218617c85670999)) (q (w 0x1bf2431c321076d 0x72c3834865858e 0x28421b48678e06 0x15242a8880290d3) (w 0x21b606c811490d7 0x9c242bc857076d 0x21be0cb85090376 0x21c609c81350d69))) (q (q (w 0xed2439c19d0a11 0x57c090487587ae 0x21e6141826290ef 0x45a43dc2c905e5) (w 0x189243ec1330116 0x2206158887f908e 0x220e09c82c905ea 0x1bcc377836f0df5)) (q (w 0x221e2048854910b 0x1982444c19b0a09 0x482445c6990d36 0x174c34b488d813a) (w 0x224614f80bc911f 0x18ac332c6670cc9 0x183a44ac4cb1127 0x183e13385cd8b9a))))) (q (q (q (q (w 0x132a2f3c88f0bcd 0x1a6c31348979086 0x226e17b88998d32 0x197c44ec6a10ca1) (w 0x22862e7861e913f 0x17a4451c69b0c35 0x22864508656914b 0x17e418985c90c75)) (q (w 0x22a61e9831e914f 0x22a2455c333075d 0x115c41c48a9894e 0x22b61e7831e9073) (w 0x1642457c6a10c15 0x22bc31248b1906a 0x184245ac2671167 0x1a3c32548b78b9e))) (q (q (w 0x109445dc5eb1173 0x22fe3508646917b 0x17342f548c18d12 0x23160cd82769187) (w 0x9a2257c4af063d 0x110c3b548c78472 0x197a464c75f0eb6 0x1a6c34c48cb917e)) (q (w 0x173e2e785ec919b 0x18942e986190565 0x191e41286468c33 0x1d7c3c882830fd5) (w 0x185434a85f2904b 0x16c43b6461582f6 0x23463188312919f 0x1c323ffc7ff030d)))) (q (q (q (w 0x1e2a469c7190a9a 0x235e3cd88d58a9a 0x17260bd85c90bf1 0x19242e5867b0ae1) (w 0x23662d888128bf3 0x14b2449c89305ed 0x228c30648db8396 0x237e11c82b291bb)) (q (w 0x1924470c69b0ca5 0x23961f6847891c7 0x239e38c85490e2d 0x82a474c19b0a11) (w 0xb1c38048eb8336 0xb1c37c48ed8592 0xb543a848ef8efe 0x156c3c548f18dce))) (q (q (w 0x23d6418811691e7 0x23de2a8854b1011 0xedc1a9838907c5 0x15543a648f9876a) (w 0x15243a548fb9012 0x1d3a47dc8fb0a9e 0x1f9a47ec73f0886 0x1f4a47fc7430aaa)) (q (w 0x240637a87ed0936 0x240e27783930a8d 0x241618b831b07c5 0x19f2483c3370769) (w 0x242630e867d8d1e 0x19e2485c38906e5 0x243e312890d8d42 0xaae0be81830555)))))) (q (q (q (q (q (w 0x1a64488c5770b4d 0x226417a45cb8b96 0x1a6c30646998b4e 0x223c33c49138cf6) (w 0x223e19a83b68cf3 0xed21aec1bb06b9 0x95c15d49158772 0x2334345491784a2)) (q (w 0x186630c82f48d17 0x17c448cc6930b79 0x1c6a48dc17b0002 0x1a6c33d491d8aee) (w 0x247648e871c8cf7 0x248fc23704dd 0xed22dec5bf0b7a 0x15dc2b845bf8016))) (q (q (w 0x99c42285929243 0x24960ef81ce9247 0x182c493c23904c9 0x1b7a2e9c6250ba6) (w 0xad2305c2810506 0xa0c39c492990fe 0x1744310492b8e6a 0x137e27584de8ba3)) (q (w 0xeda310c8470d2d 0x6fc105492d86de 0x81a498c189125f 0xa0c38449338396) (w 0x24de11c8572926b 0x1214255c4ab095d 0x7840f38206895f 0x24ee0d782069273)))) (q (q (q (w 0x1f02321c6930c85 0x1294454493d8aee 0x24fe1b7848a9153 0x141a4a0c50d0b25) (w 0x84c35d45078a1a 0x7cc10a89438e9a 0x250e40a8942928b 0x48a4a3c2870f39)) (q (w 0x120c09149498012 0x253619983b69297 0x12124a7c4a7063d 0xb3c3764951894e) (w 0x24006843892a7 0x255e208831e92ab 0x8d24acc4d70241 0x114c21b495b8306))) (q (q (w 0x221e443843692bb 0x11662298459063d 0x253a4afc3350871 0x1a6c324494f894a) (w 0x11242c8461b8c36 0xfe24b1c57712c3 0xf4c45649658816 0x448c863087a7)) (q (w 0x229c0bd46318626 0x22b62e982f8914f 0x246639a82810d89 0x1332449c8930991) (w 0x20e44344967879a 0x25ae1b783ae92d3 0x17a24b6c08d0225 0xd94318496f8d36))))) (q (q (q (q (w 0x116c21a436186c2 0x994461811692e3 0x25d616a82f492e7 0x1332458c8b105e9) (w 0x1db24bbc4251196 0x16dc2d787550592 0x25be4b7865292f3 0x25ee1f783e70c61)) (q (w 0x194c2b6851f08f9 0x17a4333869b0cfe 0x119418f497d8bda 0x210c266446988d2) (w 0x11c1e0811512ff 0x260e06581129303 0x261618f83f306e1 0x11ea4c3c3330871))) (q (q (w 0x24ec10549898926 0x11e444f84c89277 0x240c19b83ae9317 0x136c293852f03ca) (w 0x204440785770ada 0xd7c3f485b10b6a 0x11f447d854f103a 0x199c34d867f0ca6)) (q (w 0x263606485ed0bd2 0x195c2b686670cfd 0xd7c336847d09ba 0x15dc2e283b30cba) (w 0x2044407800107ae 0x1cbc3d687f70d76 0x15643f485b10b6a 0x3241f6854f0aaa)))) (q (q (q (w 0x44c02280490126 0xfb44c680c9022a 0x79448183b2931b 0x136c1af85270a5e) (w 0x19fc329856d08fa 0x25f4333869b0e96 0x17b606485ed0bd2 0x9e417c85650b1d)) (q (w 0x19fc2b8823704e6 0x1a8433386250d12 0x2fa328c6510cae 0x134426b807d000e) (w 0xecc1db86e707a6 0x11f423c835f0936 0x21404b87350ca2 0x17b44b681130d8a))) (q (q (w 0x1d343a8874f0aee 0x1d1c3a185b10b6a 0x17b606483ed131a 0xd9c2e386230c89) (w 0x14f429346518002 0x482350c36b0ca7 0xda4416474b82ae 0x263606f811e92fb)) (q (w 0x19324c7c0e1023d 0x230c13248b7916e 0x192c41d84c89323 0x108c45d81168c97) (w 0x25fe4bf81129077 0x22f604b88bd0225 0x1b124c9c3bd0999 0xb7c37349958266))))))) (q (q (q (q (q (q (w 0x124c24a875105bf 0x65414f8274932f 0x18ee31d83129333 0x2f24cdc0c10d89) (w 0x28c362499d802a 0x268644c85a8933f 0x47a326c6670c99 0x18bc30949a3824a)) (q (w 0x10c400584348c27 0xc841dc83ae934b 0x26a616782b2934f 0x210e26588430229) (w 0x26ae138800904e5 0x44a4d6c89f0995 0x22e421149af812e 0x2c13b49b18cc6))) (q (q (w 0x26d60cb85049367 0x141231ac6350625 0x142a4dbc503001a 0x214c28549b9866e) (w 0x265438148538a06 0x25461b68950932b 0xc4a4ddc0d908f5 0x16cc39c46398c72)) (q (w 0x26fe346858c937b 0x1c0c4e0c0a70241 0x1cda4e1c1250272 0xb7e06c80cd05be) (w 0x99232bc6670cad 0xdc429349c5812e 0x24ac148899e938f 0x20d417a499f8e72)))) (q (q (q (w 0x272e19984309393 0x16124e6c6210b4d 0x13c42c3458589e2 0x1466276851889e3) (w 0x150a2a3c4ef0a8d 0x13bc2a2454389de 0x161e17789428a8b 0x144a0e1c1750385)) (q (w 0xc2c1b3451389ca 0x15fe274857e86cf 0x14ea0bbc1770475 0x5cc0c6423b89ce) (w 0xc9e1848326831b 0x26620bcc17909b9 0xc2c32844dd813e 0xd8618583608a77))) (q (q (w 0x20a2328c30d12f5 0x17140004943825e 0x171e2e380008b8b 0x22e0c5c10001) (w 0x17c40bd40018b86 0x17c62f9817a8b87 0x5ea2f9c5f502f5 0x18040d6417b8bee)) (q (w 0x17d63198312835b 0x1782189c6370625 0x1a3c2ee45e18d36 0x178e33385e28bbb) (w 0x177a2ecc62f0bb1 0x18bc2f245df8c5e 0x17de349866a8bcb 0x17ea300c6930c79))))) (q (q (q (q (w 0x1a542e045fb8d26 0x17c634a85f08b83 0x22fac6950be9 0x1a1c2f940018d0e) (w 0x18be34386348be7 0x1712189c6770625 0x197431c45c58cba 0x181631186048c67)) (q (w 0x171a304c6230c11 0xc3c0bc45c78c46 0x13ac270417989c6 0x188e09b898089c3) (w 0x10fe223843f0c65 0xc841d746358842 0x18e606789a88c6f 0x25d231ec2c705e9))) (q (q (w 0xa4417c465d8522 0x19ae31682f68ccf 0x19de2c888c10845 0xed2343c0df0215) (w 0x171c337468f8666 0xbe441a85928d27 0x14340c485088d2b 0x20d6066896c8d37)) (q (w 0x10e24bdc20d0cd5 0x26c06049818672 0x11e447184228137 0xfb4224808d1333) (w 0x273e2a6873c9353 0x4741908085084d 0x33426d870310a6 0xfb423c856d0192)))) (q (q (q (w 0x272c4e749d18e8e 0x227448689d10e7e 0x23c42d38697117e 0x12342dc84cf0e72) (w 0x1d443a785770dce 0x12dc20584110e9a 0xc7c25a84a50e82 0x19da252c81d0e8e)) (q (w 0x16d425244b5811e 0x227448689d0894b 0x11e2267c697117e 0x19de2d386390ad6) (w 0x234211864705f1 0x1b1438184490522 0x59c0aa88150e72 0x191e092816902d6))) (q (q (w 0x1cf44e7c54d0e99 0x19b4190863493a3 0x18d626d817910a6 0x1c0c36280cd1351) (w 0x169a4d4c15f02de 0x15dc24d82d5099e 0x152c3a444cf8e9e 0x133e39c874d099e)) (q (w 0x1d261db8321084d 0x25c17c8625117e 0x274e39c87351256 0xb04362807d0215) (w 0x275617c82f70522 0xd7c26d85310a4d 0x233423a856d0b46 0x1894313889d121a)))))) (q (q (q (q (q (w 0x4d42f689d493af 0xb2406f87368bdb 0x24aa4eac2f713aa 0x1cdc43d82790136) (w 0x51c362807d131a 0x130c2f6870313aa 0x1aa42d887510e72 0x26e2dc84d907ae)) (q (w 0x15b42a586351039 0x275c45f890d0932 0x133c373809b0c4a 0x13644e883d7102a) (w 0x1d1c18f873b0e8a 0xfb428d874d094a 0x16c43a885770b72 0x205417b409b8e9e))) (q (q (w 0x23c424d89a913ae 0x26c09286470dce 0x16c439c87510aee 0x1d343a783ed0b72) (w 0xb5444d85a68137 0x504267c5770936 0x18d60f285468bdb 0x137c323c5270a5e)) (q (w 0x226e21889cb075a 0x9e44cf82911335 0x1a1c381498d8e72 0x21ec09a82c10e6e) (w 0x214a343c2f905e6 0x15b440e84db0666 0x26343438625121a 0x1b9c44d83e5081e)))) (q (q (q (w 0xf5c35488150bda 0x1d1c18f84d913a2 0x26c39f874d094a 0x1d442bb85b90e72) (w 0x1b122f6c74f0b62 0x1a7c0b7862d0cba 0xb5426785a7102a 0x4942bb87390936)) (q (w 0x2744347881c8cbb 0x26c39f85ed09ae 0x23c211409b91f6 0x20540a382f88bdb) (w 0x1cf431683d70d52 0x15dc2c8854d0d22 0x1c0a343c7390522 0x108c042808d0242))) (q (q (w 0x15dc2c88689117e 0x16c439c87510522 0x1b1421d874f0b72 0x114c39f83ed08ca) (w 0x226e3a3831f0136 0x226a25ac2870969 0x19d204dc09b09aa 0x144a26ac23b0c66)) (q (w 0x5e2289c5f10ce2 0x13dc2b646718d26 0x19d61b7848889ef 0x23ea349c0430ce1) (w 0x27c060489b90a2 0x15b40398692931b 0x243408981150ae2 0x9e417c8625103e))))) (q (q (q (q (w 0x1c7c39d89d3131a 0x1ce06486a90e72 0x120c4ac800b076d 0x1ce2a480728d27) (w 0x1a4c38181350a96 0x1d442bb87390906 0xf5c40a86a90b62 0xf942dc84a509b2)) (q (w 0x1b143a3831f081e 0xdbc47d49598892 0x13cc03986c4931b 0x1c0c40e8687026a) (w 0x2634244869312b2 0x205444d83e5081e 0xc7c4e883d70d52 0x16e439c874d0e8e))) (q (q (w 0x1d3c2d887510aee 0x26c3a084a509b2 0x1a1e1f989a480e7 0x1222349c4830765) (w 0x256644d8693131a 0x1cc26b89cf0e7a 0x1d1c18f86870e7e 0x1ce04d8741094a)) (q (w 0x2742343c12f12d9 0x1d0403984091136 0x12943a3831f0136 0x26e052812080e7) (w 0x16921bec37d0a75 0xdbc32344a5919a 0x126c06786768c8f 0x1ce2da80728cef)))) (q (q (q (w 0x226e066849b08f1 0x1ce440a86670d89 0x5a4092816b02ce 0x263633e865482d7) (w 0x18ca040c081021d 0x61a24bc66d092e 0x514449499b8e8e 0x8dc139892a9353)) (q (w 0x62428249d184f2 0x12f418f49d38a1a 0xfe421844bb8976 0x8ee339823a8863) (w 0x1ce225ec33910d1 0x182339c5b31386 0x2844ca4869871e 0x2ac4c04995814e))) (q (q (w 0x275e44584c893ab 0x14124ecc5ff0319 0x14221a8c50b06a2 0x26c426449419282) (w 0x26a616389a89363 0x8fa4edc339086d 0x277615f82bd04a6 0x254244bc8970225)) (q (w 0x10824a8c31b07ee 0x278645f89df87ca 0x10c24f1c4db0ad9 0xc7a197c317065e) (w 0x18d2256c4b1095a 0x12c6293852f072e 0x180e2f986030385 0x10da31ac0a713b5)))))))) (q (q (q (q (q (q (q (w 0x54408f49e5814e 0x132c44585a893cf 0x27a625082cf1117 0x9dc13a82510481) (w 0x27b6052819f13d7 0x27be22f8455063d 0x149c29785410399 0x27c605589da8a83)) (q (w 0x27ce2358467063d 0x206620883911031 0xbd24fac3f70909 0xb2417b49f78592) (w 0x194e1b6865293f3 0xae24fdc5fd0319 0x2344bb49fd847e 0x20544fc49ff8266))) (q (q (w 0x7c0624a018e72 0xc5c18d80729407 0x281e26f8526940b 0x224a504c4ff04e9) (w 0x8f44cd4a0b8592 0x2ac13a8273032e 0x1674504499b8392 0x283604581129413)) (q (w 0x12161cb838d0909 0x17a507c391063d 0xd7c31b4a118072 0x19de16786768c6f) (w 0x33c38189e70dcd 0x11d2509c0c901b2 0x22fc44e84210c6e 0x12c418d89f48c6f)))) (q (q (q (w 0xdbc1d94a158c8e 0x214420489f4942f 0xccc2814a199032 0x287620488509437) (w 0x246250fc36913e9 0x14b417c87371336 0xf441c988151402 0xccc1b5862d075e)) (q (w 0x132440e88fb0cd2 0x1d1c4f784631386 0x1d3421d89cf0e7a 0xdac18f49198e72) (w 0x1b141d9846b08ce 0x18dc32f84c90296 0xc9a235c43b0e8e 0x171c29d86410622))) (q (q (w 0x11d423c802f00e2 0x2274017c4230842 0xee4263865f117e 0x15242a588fb08d6) (w 0x1cec48c873f07da 0x10ec4e7873d0e3e 0x2072038c7390e9a 0x1d1c4f78369129a)) (q (w 0xeca188c9cf0e7a 0xc4447d836f1432 0x166c3a880710e82 0x1cf43a385af0b6e) (w 0x732038c743139e 0x17c4303431183ca 0xcd41da42218442 0x11d44ca89ac88d7))))) (q (q (q (q (w 0xf9421b83b706be 0xee43a189cb0666 0x234432183668b37 0x15cc123857e8c0f) (w 0x1a0c33681790ada 0x2142123c3130c66 0x17b220bc417081a 0xc6c50f45ed888a)) (q (w 0x1d042cd868e8c83 0x1c44e7873d103a 0x273c483873c80e3 0x190e19b83b68b37) (w 0x2643a546838e7a 0x1b1438186a91233 0x132c0a58139029a 0xd7c23a88e10cc2))) (q (q (w 0x166c1dc83ed0d06 0x20742db8739139e 0x1d0c3a080710e7e 0x1a0e1b7894c80e3) (w 0x273c39e881d11f6 0x266e1b78a14932b 0xdbc4cd864309bd 0x1c44ca89ad91f6)) (q (w 0x1c64e7873d0b5e 0x1cf24cac4ad0911 0x10824e1c9cf0d1e 0x15742d14a01864e) (w 0xba50ac5770b1a 0xca4218402f87da 0x13cc5034a19862e 0x104450e4a0786be)))) (q (q (q (w 0x23344198a14943b 0x287e26386610cc6 0x114421b80a10d89 0x159417c4a218876) (w 0x261c4cf85658b26 0x19cc23a873907ca 0x18b444e88330b66 0x19a432f86630ea2)) (q (w 0xd7c51084c7143e 0xccc4e183b9129a 0x1d3c3a189cf0e7a 0x20743a6874100e2) (w 0x19ce4e7873d0d06 0x1a0e4e786830e79 0x1222339c6731039 0x1a4e1b788510d26))) (q (q (w 0x21441f288630841 0x206c255486386de 0x1d1c50f875110c6 0x2274017874106de) (w 0xee4263865f117e 0x1cec38f851b09e6 0x166c3a689cf0e7a 0x19cc47e881d0e7e)) (q (w 0x1c6038874f0e86 0x13222cdc35710a5 0x1c447d46738d1a 0x86410e85c880e3) (w 0x168c345858c8d1b 0x15dc50f855f0ac6 0x1c7e2b582648d17 0x18da4cfc097022d)))))) (q (q (q (q (q (w 0x281c23a463787da 0x22fc28d83ed005e 0x1a6c2c949c3913a 0x20b61b5882c8d37) (w 0x19a2503c36b075d 0x1a6c133482f905e 0x1c0c0548735050e 0xccc4c380851052)) (q (w 0x287e04b88288d37 0x197c45f889d005d 0x270c32f402f8992 0x8dc2b949c38992) (w 0x289622184cc9447 0x223a513c3211229 0x124c3a08a2986de 0x273c39e874300e2))) (q (q (w 0x1cf44d6875111f6 0x1c42498741139e 0x218a515c7510e86 0x1d0c266865f117e) (w 0x1c424686930772 0x26e2431c9cf0e7a 0xcdc2844a2d833e 0x265c39b4a2f833e)) (q (w 0x104c290869b0b5a 0xd4c42b88530812 0x184c2f7848d0e8e 0x1d3c33188330cd2) (w 0x16b234dc333076e 0x1034290811305be 0x26942188853010a 0x1b1434d8a19086e)))) (q (q (q (w 0x1d1c1db836b12d2 0x19a42f785af0d1e 0x1d04038848d0666 0x273c39e8a2b0e86) (w 0x276c204847085bf 0xdac0538969130e 0x16bc16f8703076e 0x1cf419987470d1e)) (q (w 0xb7e39f8a2b139e 0xb7c26683b90d1d 0x1d0c4e7873d0e7e 0x1d3a16fc81d11f6) (w 0x1d0c19985af1442 0xb7c4e7873d103a 0x140a16fca2b0e7e 0x284c354459b8b36))) (q (q (w 0xa2c141807502ee 0x218423e857312ce 0x18b4470867b0cc6 0x280432786491172) (w 0x18242fb860102f2 0x1cec3a2863b11a2 0x274203ac3ed139e 0x108c2b98593010a)) (q (w 0x198c45f890d1066 0x214c26684db0cbe 0x1d419d83c90a22 0x12443a385b30e72) (w 0x1d34279851b091e 0xebc2d7874f06be 0xb7c1f689cf0e7a 0x1d0c0388a2b0e82))))) (q (q (q (q (w 0x18264df84cc82ef 0x280234dc5af1455 0x9ca300c8d10c02 0x214c49584db1446) (w 0x14442c982790b66 0x1a6c3a786010676 0x24344198423010a 0x133432f8663117e)) (q (w 0x1d143a381770772 0x123c2488a2b0e76 0xb7c1f6874300e2 0x1d3427989cf0e82) (w 0x16cc03a873882ef 0xf2412383b306be 0x19ec33184cd0772 0xc8421086491172))) (q (q (w 0x168439d874502ee 0x1d0c038848f0922 0x146c3a082df07da 0x13cc51589cf0e7a) (w 0x193433f40718e9a 0x23ec038881c80eb 0x1c434d88fc80e3 0x1c63a182df083a)) (q (w 0xfcc18f8369076d 0xd54199874712aa 0x138450d850b0d1e 0x1cf403883330d06) (w 0x16bc47e4177939e 0x28ac038874310c6 0x207447d81770e7e 0x5de1c9831e80e3)))) (q (q (q (w 0x1c0a123c3ed0845 0x52c09c86c51232 0x1c451585b30e72 0x5344de42df8e86) (w 0x1c451582df0d52 0xfb421040718e86 0xcee1b588fa85bf 0x21d41d9834f00e6)) (q (w 0x273c39e8a0507a6 0x22c2300c0710e8e 0x180426c46838aee 0x5a43a38a0507a6) (w 0x180603889cf0e7a 0x1cf443a832b1039 0x12e40398071139e 0x109a300c0710c02))) (q (q (w 0x1a6e1f6847511c6 0xf4c22c833b1155 0x1d1c4e7873d140a 0xdac270473780e2) (w 0x1d0e18a8853075e 0x28540bc8511092d 0x1a242b685490b1a 0x192445f867b119a)) (q (w 0xddc3a1832105be 0xdde1f684f30aee 0x1b140a38291109d 0x1cdc39f837708d2) (w 0x1cec3a2843b103a 0x273c39e8a0507a6 0x1d342dc87390e8e 0x1c42da874f0aee))))))) (q (q (q (q (q (q (w 0x28141e983b486ef 0x1d1c4e7873d00e2 0x12e4039881d0656 0x28141e9837709b2) (w 0x1aa43a389cf0e7a 0x1c42dc87390b0e 0xdde3a886010e82 0x2074224868f0e7d)) (q (w 0x28141e985770b22 0xa443a389cf0e7a 0x16e439c85b50e9e 0x1b14314883300e2) (w 0x1d441bb816702d6 0x1c42da874f0e9a 0x59c254895882cf 0x1cf40388a0507a6))) (q (q (w 0xad20b3c747139e 0x18dc39f416b9142 0x28141e9843b0e6e 0x20743a389cf0e7a) (w 0x278c258437780e2 0x130439f838b07da 0x20741bb84d90d1e 0x169c47d8697121a)) (q (w 0xf4c3a0849b0cba 0x1d1c4e7873d140a 0x1ce4478874d0dce 0x1d3c2bb81670b72) (w 0x59e3a880710b6a 0x1cc1bbc32b09bd 0xdbc25383af0962 0xf4c0b388fb0d26)))) (q (q (q (w 0x273c39e8071140a 0x8dc13840738e8e 0x1c42d8807282cf 0x13242e5866080e3) (w 0xd5c0db851880e7 0x129e1c7803e892f 0x1c12260c0cf08f1 0x1446092812b023e)) (q (w 0x1284265855f0b51 0x19d43b345878ebe 0x15243ae848d0eb2 0x15dc26785a70a9a) (w 0x19942c385b50ed6 0xbdc313862b119a 0x133e16a85110ed2 0x1d94288c36f0c85))) (q (q (w 0x161e2a6854b0eb2 0x1d642e5c54d0ed1 0x18de19a84368c03 0x15242c3c5870ecd) (w 0x132c24a875d0cbb 0x1d7c3158665079a 0x56c0ab87690d56 0x152c3b2467585ee)) (q (w 0xed4349c3370d1f 0x82439a46a98ed2 0x1da239bc20d042a 0xaf43a9473d877e) (w 0x81c39a47418582 0x282a3a1c20d042a 0x15243b447458926 0x152c3b447478ece))))) (q (q (q (q (w 0x153c3b4474d8eca 0x224a3a8c7350e9f 0x16bc4bc876d0926 0x214e04c8120909f) (w 0x4e40a587050d8e 0x14b43b34861824a 0x1d02298c5310a66 0x10da3a0c2f713f2)) (q (w 0x85c3b4486388ba 0x124c244875c842f 0x128444948f1891a 0x16c446448fd85aa) (w 0x72c3b3492b8b5e 0x25661f6898a92ab 0x1da24bcc2910ed5 0xb542508893042a))) (q (q (w 0x5440ae86e90eaa 0x1dac2d7876c932f 0x124c44a89f8937b 0x1ba4070875c937f) (w 0x27460048208939f 0x85e10682170e6a 0x4a4f1c54f0e69 0x6ac1bf85f50baa)) (q (w 0x133426483470802 0x108c2c985910166 0x22fc41985dd0cca 0xbe431286290c56) (w 0x1d843ab876b0522 0x4e3ad84450296 0x142a0d5c54d0eb1 0x1d9c1db83478a4a)))) (q (q (q (w 0x152c2a487590eca 0x1cd410587690a9a 0x175600580090e9e 0x1d622eec22b0411) (w 0xd8e1af8363076e 0xed41db83d106e5 0x126c467875e8beb 0x1cdc3aa474f892a)) (q (w 0x1cdc3b448cf8ed2 0x280616785a88e6f 0x1cd415a81bf040d 0x3242e88769042a) (w 0x1ba43a982c7041a 0x4840ae875502a2 0x26f2502c6ab0baa 0x133426584510942))) (q (q (w 0x1cf43548758937b 0x1b1c354c9bd0772 0x49443b875f02ae 0x175409081510dd2) (w 0x39450286690d56 0x10dc20488568e7b 0x1cd2502c95f066a 0x1da4505c2151266)) (q (w 0x1cda2fac20d0bea 0x5743aa85f5001a 0x57446745f58242 0x1d9c1b1847a8e6f) (w 0x81c32f81cb113a 0x8541df8735137a 0x17d43ac800d0ed2 0x1d5409280c901d6)))))) (q (q (q (q (q (w 0x8340ab86c702ba 0x1cdc0a886e90e9e 0x21dc3af873d0eba 0xd8e35585d50242) (w 0xefc23c889f1379 0x10d43b4875907ca 0x10ec222875b140a 0x55c36380c90ec6)) (q (w 0x1d3c09288770ebe 0x175409081510dd2 0x255429845f58d56 0x265c2d487350a66) (w 0x16bc3b4876d05aa 0x11ec1af86670ed6 0x1984316889d119a 0x17d426486690cbe))) (q (q (w 0x324239874f01d6 0x54437481570d8e 0x1d7c0ae875506c6 0x48409286ab10ee) (w 0x199435444738baa 0x1d4c16382f70c56 0x1b1c239875d01ca 0xd8c0a886e902ae)) (q (w 0x21dc3af815d0eaa 0x175409081250d56 0xd8e1e6876882af 0x155c3b244738996) (w 0x1d8c50289db0eb2 0x9c29a86508a63 0x26242d4847901e6 0x179444e88cd05aa)))) (q (q (q (w 0x11cc334865f0cc2 0x1d4a013c7610e42 0x9c4df86e901be 0x11043b68769043e) (w 0xd8c298875b1256 0x4640ab80c90876 0x9c0648958804f 0xf944c043638eb6)) (q (w 0x1d642ab898b0eca 0x1d8c0138363140a 0x259a013c1190192 0xa4410f8119905e) (w 0x1b1c3b5876908a2 0x1ba43b6814f0b5e 0x55c01384950926 0x19d410f8768804f))) (q (q (w 0x1d4c3748171058e 0x9c3ae80e501c2 0xbbc261815700a2 0x1ba44d48752804f) (w 0x48410b898f01ca 0xd40bd436382ae 0x2bc144828d00f2 0x442ed80530166)) (q (w 0xd941b085c50b7a 0xd7c1db87590782 0x262c23d83ef07ce 0x177c44e83630eba) (w 0x1324334865f0bb2 0x3243b087210eae 0x2c0ab8217010a 0x1b1c053875b088a))))) (q (q (q (q (w 0x4601381210132 0x1dac3b482910231 0x85c249876d0b5e 0x29c3ad844502ae) (w 0x9c09080990d8e 0x19944b340118022 0xb1c17b862b0ed2 0x263c07286e90ea6)) (q (w 0x1b1c22280110eba 0x85c05380990eb6 0x460ab80270242 0x9e2508493139d) (w 0x1ba44f485330b0d 0x1db407280e10ea6 0x1d543b483cd0b66 0x270a029c1570022))) (q (q (w 0xf8c1c9875b1192 0x1d941d9881b129a 0x1d9c2a6854b0eb2 0x14439087570a92) (w 0x11ec1af85b70986 0x227406480530eba 0x1da41e684cb0cbe 0x16cc3b6802702ae)) (q (w 0x1da2008c0110eaa 0x1bc48d40278cba 0x92c1478033006a 0xbec07980f108f2) (w 0x1a5c31685e5113a 0x1d3c16a89110d3e 0x3243b087210eae 0x16c43b685b50ed6)))) (q (q (q (w 0x1d540ab8769043e 0x1d74008875f0b72 0x24bc39a4027804e 0x1894423854f056a) (w 0x1d4c00489f90592 0x1ba40aa80df0242 0x16c43b680c9004e 0x1d540ab8769043e)) (q (w 0x46008875f0b72 0x1d7a013c9a113f1 0x5243aa80358b72 0x2643634053828e) (w 0x44092812100a6 0x8244f1401182ae 0x48c18287690012 0x1a3a029c011023e))) (q (q (w 0x77c11a81b70a12 0x14c4f1820b0412 0x44091800b0012 0x1d52028c76900a2) (w 0x2439b8053099e 0x14435581510dd2 0x1be0088123023e 0x1bc3b685af0025)) (q (w 0x21402886ab0e6e 0x240298755023e 0x48c04c86c7014e 0xed40d540138022) (w 0x1d7c26b80518ed2 0x47c091800b0026 0xdbc3ae40118022 0x34406a85c68027))))))))) (q (q (q (q (q (q (q (q (w 0xa2c16882f480a7 0x1e612685a680df 0x170a057c2d105ea 0x27e208cc20f0422) (w 0x23c20abc2c91252 0x18c2009c4930026 0x11d406b80d307fa 0x1c843ab865708f6)) (q (w 0xf2400887050ec2 0x72c4f14217878a 0x27e43a087530497 0x85e43082170c56) (w 0x1d4c126c24b0579 0x2184449884f0582 0xbbc2d084c30b76 0x18b412587408513))) (q (q (w 0x132c4df86690ea6 0x85e4308289042e 0x1d741af80130ed2 0xb04488401386de) (w 0xa2633088cd057a 0x72c39a85bd0231 0x1d5c00980af0512 0x19a431687610e42)) (q (w 0x35c0648661119a 0x262406c875301a6 0x1d7432f889d06be 0x4e008870506de) (w 0x1d5416d824d0ed1 0x36437487530026 0x1c144c480c9019a 0xdbc3ae835f0022)))) (q (q (q (w 0x1da2009c65f113a 0x1d0c17b424b8496 0x18b412582bd0582 0x16cc3aa87690cd2) (w 0x92c064847a8497 0x26ec3a980130eda 0xdbc3ae865f113a 0x4e008870506be)) (q (w 0x32410b820d1415 0x1da43aa876d1312 0x4c3b585b70b5e 0x197c44e89bb0ea6) (w 0x1d741af80110e0a 0x1494105401386de 0x171210bc19d0a16 0x11da125c0d301ae))) (q (q (w 0xc7a126c4cb113e 0x5ea144c4b9096e 0xafa107c20f0422 0x215a108c2bd04a6) (w 0x12544c5428b8ec6 0xafe06482b4851b 0xaf2168c0d90c45 0xb7401f42fb8396)) (q (w 0x1ba43a9810b0212 0x25b441a89430192 0xfb4211864f0bde 0x1d6c363812f011a) (w 0x1aac20a845308ca 0x134c1eb83d3079e 0x1d8c02888190876 0x4438285cb0eb2))))) (q (q (q (q (w 0x172c145875886c3 0x4cc23386c68517 0x131c34580130ed6 0x25ea009c43b0926) (w 0x16b410386690582 0x14842928861107e 0x16bc2d9859b0eaa 0x1d9439a80130eda)) (q (w 0xedc3b4854b0a9e 0xd843af828b0826 0x14440c83b90876 0x1c142e587590ec6) (w 0x287442b40138022 0x1462e587590ec6 0x4e02880130eb9 0x1d1a028c5770b19))) (q (q (w 0x4438240138026 0x20fa1b0c1370517 0x3410543639196 0x4c349876886cb) (w 0xf16249868a8027 0x82a1e4c51d0b49 0x1a0a1f3c209124a 0x4c30043ef8592)) (q (w 0xff60aa811e8027 0x108220ac89f08e9 0xdc2232c47d11c6 0x119e2978529071a) (w 0x1d7a239c763030d 0x18223bc7050266 0x64c10244c7800e 0x42c0f6803e899f)))) (q (q (q (w 0x22fc12341ed8212 0xa9c23944d38cbe 0x50c371451d854a 0x14c619a83b08a43) (w 0x142c28681891245 0x24a417b45038a06 0x14d645a82f88a67 0x122c244840b141d)) (q (w 0xed21a6c34d0b0f 0xed22e5c3b71216 0xccc47c45d5910e 0x176e10682068bb3) (w 0x28122f2c19b04e9 0xa0429a45f5814e 0x194611c82628a6b 0x1976163814105ed))) (q (q (w 0xcd44af8409086d 0x14bc18885268ccf 0x19d61ab85088623 0xeca347c3330a15) (w 0x14ba1a6c3b7069a 0x199c1fc469386de 0x8e42b846a992be 0x14ae26f852a8e6f)) (q (w 0x13ac2768a1b0fe1 0x25342ea89868e7b 0xccc28445d58666 0x189445782628e83) (w 0x1d3e0f785468e87 0xfda3adc00b0a15 0xfde24584890816 0x14ba41ac0a504e9)))))) (q (q (q (q (q (w 0x108a427c529071a 0x4dc3574861812e 0x1bf2443c7910e12 0x227e3c187190196) (w 0x25ca45ac4a10991 0x1d3c15e48cb812e 0x61a3a7c84f0a52 0x61a467c2270446)) (q (w 0x199433f477d8efa 0x23c623f896491c7 0x61a485c713030d 0x19e448849238f2a) (w 0x1642492c56f0cf3 0xcdc00746738ce6 0x24be12b82b89257 0x2fa4a1c5850b59))) (q (q (w 0x71c1f3401d803a 0x14fc29449558416 0x24e415e453f838e 0x94449742bd838a) (w 0xf041e687bc925f 0x124c24a87008783 0x25660cc89ea9273 0x48a4afc5b90ef1)) (q (w 0x66413b4965814e 0x1bcc25087e092f7 0x192c12349399272 0x119e0e584668c97) (w 0x14ba4c0c0090241 0x23c4bb498b8396 0x13ac27689b6932f 0x240649c89009343)))) (q (q (q (w 0x8224d4c5b30ed9 0x64410449b7833a 0xf641ed831e8323 0xf7c18a83e0937b) (w 0xd5e1ab851887bf 0x1c3a1f0c59d0376 0x145c28249c38926 0x12d622484b48a2f)) (q (w 0x14624e7c3d70765 0x66400749e386aa 0x112436a49e9814a 0x11143f54a0b8886) (w 0x1b42505ca0b0dbe 0x11f2507c7c508a2 0x283c3e74a1387da 0x11143d847cf9416))) (q (q (w 0x9041384a0b8d9e 0x91c03a8572941f 0x6cc104407587da 0x49c5064a15836e) (w 0x18163028644941b 0x21c4353814d0e21 0x8b411784728c8b 0x288603d80c690e3)) (q (w 0x11be18a831b08dd 0x221a28ec29d0a39 0x2ac4bd46458c8a 0x25ee22289fe910f) (w 0x23f2303c30b0c0d 0x117c50c48fd828a 0x42eb804e88bf 0x1fb409687008003))))) (q (q (q (q (w 0x175e0058508809f 0xd324ffc48d090d 0x7940e7434d86de 0xa540c341cf8a46) (w 0x71c27041e58536 0xc841af84648a47 0x4fc3764a198766 0x14141a885189447)) (q (w 0x13ac29181e49457 0x28c60cb8a0e8a47 0x20d2519c1cd0a51 0xf0c3da4a358332) (w 0x90413743c38d6a 0x28e61678910946f 0x28ee294884f0a8d 0x1f1251ec0a513d5))) (q (q (w 0x90251fc7d3048e 0x16e43f44a4182fe 0x29161f6856c9487 0x792523c4b908b1) (w 0x13ac0c341e589d6 0x292e11e81869493 0x9d2526c5771021 0x11241234a4f8016)) (q (w 0x24be49789fc94a3 0xec2283c3210a0d 0x7ac29443b1865a 0x6dc5154a539476) (w 0x295e0cd827094ab 0x292a4ffc3e513fd 0x65e1398275032e 0x219c38a84cf0e05)))) (q (q (q (w 0x1c64473854b0a9e 0x89c267427385fe 0x242c157827285ff 0xbfa139c2d905ae) (w 0xa8452444cf8396 0x1b5c0c342a18532 0x219e3fa81868e07 0x15662ac85551001)) (q (w 0x292e0c481bf0409 0x1b4604b808b0da1 0x1b8a01fc03f021d 0x1dd252cc0cf01b2) (w 0x296e3648707011a 0x297609781330d69 0x61a52fc7e3030d 0x25c1334a618fe2))) (q (q (w 0x29960658a0c94c7 0x48a533c21505ed 0xe642a34a69814a 0x226e4b7889a94d7) (w 0x23d2536c64d147d 0x1cda109c213008a 0x20543cd473787da 0x4c438a4815928a)) (q (w 0x9ac10249458db2 0x5ac23d426b8572 0x7c40f5806482d7 0x72c529820694df) (w 0x127c24e863a94e3 0x29ce0df8a3a893b 0x264a39fc54f0e7d 0x27c13a4993889a))))))) (q (q (q (q (q (q (w 0x63253bc19f14eb 0x6744dc4a798342 0x29ee0cd82089373 0x29ec444819b14a9) (w 0x29560c486509113 0x172253ec18910b5 0x1ec253fc28504fa 0x152c2a687c91372)) (q (w 0x2a0e2a487ca9503 0xada542c19d10b5 0x66c42d4a87837e 0x2a2e41686469513) (w 0x15ba546c4930995 0x85c1db48e391c6 0x15343d88337151f 0x1cfc54084df1506))) (q (q (w 0x129625286268e7f 0x59e0cd827902cd 0x1f323d8c1990411 0x3542de473f8e7e) (w 0x145e0c985169503 0x48a11dc5f30475 0xf3454645f38192 0x2a3601082889507)) (q (w 0x101c03583450c61 0x132c2d383830046 0x3c408a81130992 0x173c332869701e6) (w 0xacc30f88470bc6 0x8e16780cb0942 0x15fa035c4950981 0x17ec2e140f18802)))) (q (q (q (w 0xe0e3378178868b 0x237a200c0c911bd 0x2a02203c625108e 0x2442de457f81a2) (w 0x2a462fb81789503 0x5e42b780f10ae5 0x17242fb80f18d0a 0x19bc07846858b86)) (q (w 0x77c0f5852c81e3 0x26d60dd89b49527 0x9c2507c18f141d 0x2882129c25304ae) (w 0x23dc4004a95852e 0x1ba254cc86b152f 0xfb42b84a9b8506 0x18cc1c085a8953b))) (q (q (w 0x109a107c27b041e 0x1c21c0c309061a 0x6240fc8a9f8412 0x26444d741f9841a) (w 0x124c2d34aa1812e 0x2a9621d80c29547 0x1f72553c2d50ddd 0x15243de4aa98a92)) (q (w 0xefc35d4aab8aa6 0x192a1e0c3c10d62 0x8941034aad8926 0x1b1a558c1c5155f) (w 0x1b2a4bcc60b12f2 0x8224a3c60b128e 0xc9a0c7c229031e 0x153c38c4ab38c7e))))) (q (q (q (q (w 0x2ade45d899e956b 0x2ae62ad854f0f79 0x2aee35e82830d55 0x20424e1c9c30e39) (w 0xbda55ec6fd05aa 0x228c31282b503ee 0x55a0fbc5e9103e 0x7dc43681fd03fe)) (q (w 0x16320fbc2c901b2 0x1d7255fc4e909ca 0x298a3e1c7c3012e 0x2b0609c82f91166) (w 0x183e2f581fb0c1d 0x5404f819f1255 0xbd442e8abc9257 0x2b0e249881090bb))) (q (q (w 0x2f2562c03b0211 0xa7c5014ac780f6 0x2b2619c85089407 0x2b2e0a2814d0d49) (w 0x2b3614184430b25 0x14208dc0990235 0x1bfa028c7bf0886 0xa0c3df4a9b9536)) (q (w 0x1f40634acf8eb2 0x8e41f6857295a3 0x229a56ac4db15a7 0x229e39787f70f5a) (w 0x2b5e42386971221 0x2b6640684930fb5 0x36e06d80dd0b89 0x1bb230ac6150525)))) (q (q (q (w 0x77c0c34adb825a 0x2b7609686ea83bf 0x2b7e09681370d49 0x1c72570c009017d) (w 0x1484353404f809e 0x4a437a452195be 0x4e409986ca95bf 0x4e40a586c295c7)) (q (w 0x4cc09686c095cb 0x1b0c09f86e295cf 0x1fe40c34ae795ce 0x1b3c22887be95d3) (w 0x1f5e3eb818695d7 0x2bb636484510f09 0x2bbe40884a10df9 0x1f421d8c3730761))) (q (q (w 0x1b0a3e8c6e1088a 0x1a8a578c1370292 0x2bce57886a70266 0x2bd636e813f0df9) (w 0x204257bc92d11f5 0xb843eb4af98a9e 0x22ec4144afb85c6 0x2ab43ee4afd848e)) (q (w 0x2bfe2a78aad9022 0x26b2580c51109bd 0x7cc55c8aff083a 0x16cc04684450266) (w 0x1e1c06c87e0935b 0x2c0e4f183b495ff 0xccc39e859b086d 0x2c160048a2a8b37)))))) (q (q (q (q (q (w 0x166a583c0ab0e7d 0x5fc518459b89e6 0x11c44b583f89463 0x261c21b84e10812) (w 0x2c1c39f83330b36 0x2b426185b71572 0x11c60f9881d135a 0x10da4d6c1f31039)) (q (w 0x153c4074b078666 0x11c62388ab49613 0x1c62585c54b0e29 0x153c36e4b0d8a96) (w 0x2c462388a77161f 0x1ce25082cf00e5 0x26b2589c1f311f5 0xdbc1884b119622))) (q (q (w 0x2c4414e8b0e962b 0x1bdc0c3429d88e2 0xdb425889f488e3 0x11143e644b18636) (w 0xed41e04b118dba 0x11143ba4b178772 0x11143784b198d92 0x67c41a4b1b8d82)) (q (w 0x150c1c98a6e906b 0x153c57a45438a8a 0x7c60f88a6a8a8b 0x135240ac1f31029) (w 0x139c11d44d589ce 0x84e09a82128477 0x263a011c12d0045 0x1443e04a6b82a6)))) (q (q (q (w 0xa7441a89ac80a3 0x29344b043038606 0x20d636e880f0f9a 0xa7614e83030135) (w 0xc0e35984950d49 0xac2146c0cf0519 0x2344c14a6f83ae 0x2c7e0678700963b)) (q (w 0xa7614e854f1485 0x1f621c0c3810f45 0x28aa590c6f9019e 0x152c3f24a2b8336) (w 0x110c3bc4b238fd2 0x155c3de4b258eea 0x1b6240bc8171006 0x1dca593c7c90892))) (q (q (w 0x10943bb83251336 0x143c34488bf048e 0x1dfc52d84490aee 0x1b243ba87870f06) (w 0x28ea192c4df0f0a 0x201a287c2d90396 0x2ba23bac80d0aa2 0x2b7c3884a5b8a96)) (q (w 0x1322290c5210d6a 0x15443bf4adf8926 0x49c37a4b298f02 0x283e0bf8a0e9657) (w 0x1a3c2cd81b31609 0x32c15941b39436 0x89c53d459b859e 0x28e624d8a389437))))) (q (q (q (q (w 0x1c622a9c5530f71 0x152c3bf47b99616 0x24b43ec4b058f06 0x25fc4bd80d90642) (w 0x1c543f2884b011a 0x205c2a587c90db2 0x1f3422187e88f93 0x2c943c2497b901e)) (q (w 0xa7614e8070964b 0x259a596c54f0fd1 0xc143d84b2f826e 0x72c52983069663) (w 0x137c5988a990a1e 0x61a287c5b3053a 0x24cc54c4b31838a 0x143e14e850f0602))) (q (q (w 0x9c453d823d119d 0x71413548cf8336 0x233c18082fd03ca 0xa74287888909d6) (w 0x4cc57886a283cb 0x1f244cd8aac84d7 0xc943e7826b102e 0x2a6405287b9013e)) (q (w 0xa7411585b9010a 0x1cfc26f81e50b66 0x80c51d8a9884d7 0x16cc14e822304ea) (w 0x9d2135c26b09be 0x2a6452982030156 0xa742d9826b09be 0x203c2a5880484d7)))) (q (q (q (w 0xa7413587b085fb 0xc962a586d884d7 0x202a287ca5b14c1 0x16e459147c98a92) (w 0x1534526426b84d6 0x153440748cf8c12 0x20cc02888cf14b7 0x14344f183b30cc6)) (q (w 0x23a410b8b17099a 0x2c57987cf0e7e 0x16cc4f68a770156 0x8ac50d81e50b72) (w 0x222453d85e509c2 0x2a3a028c26b053a 0x1fa42a687b50016 0x179444484e100a2))) (q (q (w 0x14614e85b904d6 0x2a6410381c70a1d 0xa6c1808295053a 0x148c10241e580a2) (w 0xa740f2819b1456 0x146028829b0602 0x7965718ae50e11 0x18a102c1490d5d)) (q (w 0x2a8a031c06701fe 0x26c207fc49313ae 0x122c24483e5091a 0x81610286ca84d7) (w 0x10ec22184350e7d 0xa6e56d8708852b 0x159214ec3e50529 0x19a4331862d1066)))))))) (q (q (q (q (q (q (q (w 0x159c2b186948603 0x1b8a180c301099a 0xa6e14d81450272 0x122e3c581390e19) (w 0x1c52259c4b3090d 0x152c287c7970272 0x24ec54982348a47 0x840304565840e)) (q (w 0x13341af89a68d2b 0x22e432f847d0842 0x17a42f5881f11c2 0x15443cc48cf90da) (w 0x26c62ac807091d3 0x1cfa474c8e90f2d 0x58c06049d78886 0x154e2a988009437))) (q (q (w 0x1eea424c8490569 0x154e2a985510aae 0x29863cb85570f15 0x2ab60a6814b0d45) (w 0x1aba491c1391245 0x2b2e56586ed0286 0x2b6e38981390f29 0x202a578c5571009)) (q (w 0x2bc43df4b338aa2 0x2cd60aa812095e3 0x137a32ec9290cb9 0xdbc4968311066e) (w 0x24a62d886468623 0x1b3a59bc19907cd 0x6d45984b398262 0x2fa598c2090416)))) (q (q (q (w 0xe344fa4b3b881e 0xfcc1e9438d8636 0x26d64da8a30967b 0x15ca518c90911bd) (w 0x249a484c8df1212 0x5043514845908a 0x1d2e04e874a967f 0x1a925a0c4490d9d)) (q (w 0x1b025a1c13d028e 0x9640414b3f967e 0x149a5a2c0bf018a 0xc3c3384b478726) (w 0x2cfe5a18b3e8ce3 0x1f824a3c9470ea9 0x15344044b1f963e 0x1a925a4caab1687))) (q (q (w 0x11e25a5c1350256 0x20a44b78b4d81b2 0x1b5452e8710969f 0x122c3da4a5d95e6) (w 0x1f9c09c87988917 0x2d4609c878e95e7 0x1c3a5a9c14d0d71 0x2bcc38b4b5196a2)) (q (w 0x1c3c09586f295e7 0x1b2c093870896ab 0x4c436041278dda 0x1e640a586da96af) (w 0x140e143850296b3 0x1ad25a9cb530fcd 0x2ab655686d5028e 0x1eea5adcb510fa5))))) (q (q (q (q (w 0x2d5a5aecaab1692 0x4d43584b578256 0x25a25afc78b0e1a 0x2d643f34b618662) (w 0x1bd4095871096b3 0x1e425b1c29b0f22 0xaca102caad040a 0x21943cd4a5994b2)) (q (w 0x1b0c09e86e290cb 0x1f02093c12716ae 0xce44394aa7954e 0xce40ce850a955b) (w 0x1b8c0a086a696cb 0x176e2ed82f896cf 0x2da63f581390e35 0x2dae3af81390e09))) (q (q (w 0x1efa5a5cb4b16cd 0x188431c493d927a 0x2b5c15946219472 0xea41cf88429473) (w 0x4541d284ca873f 0x196444e85ef0cbe 0x18621cfc39f08f6 0x179413b8279046e)) (q (w 0x81c03846198336 0x293e0068a4e9087 0x1dfa56bc8bb084d 0x13023bfc6f9059e) (w 0x238423c4b679142 0xda44554b6d8bd2 0x29ee53d807096df 0x2dc617b8a67041a)))) (q (q (q (w 0x18da5b9c225136d 0x6d450746378156 0xffc03b8630941f 0x1014036863080ef) (w 0x2c4036811287ff 0x15c087406d810e 0x10161c9852c810f 0x151c0f881ef021d)) (q (w 0x42405c80688c63 0x2e626c84690076 0x25aa084c2d514cd 0x216a533c353069e) (w 0x23044b04b758332 0x11d2460ca510aee 0x10ca324c64911c2 0x8e455048f191e2))) (q (q (w 0x28c6518873692c3 0xdc24b7c96f08f9 0x8e43c143718716 0x2de6105807096ef) (w 0x1d5245dc8bb0845 0xad25bdc6cb011e 0x251a0ebc1dd03ae 0x1a6c3bb41dd92f2)) (q (w 0x2df645282b4928f 0x271e2938389138d 0x14d604581310a69 0x1e2a2edc1cb0bb5) (w 0x2342114acf959e 0x18140e14b7f8892 0xc41bd81c386ce 0xacc5a6847d03a6)))))) (q (q (q (q (q (w 0x19fc2e88657056e 0xd9e06c85730d02 0x25b2302c1c7155d 0x3345064aaf8262) (w 0x2e062ed8070819b 0x224225cc4b91589 0x81a448c01b013e 0x132a562c1c50446)) (q (w 0x125423d4b83879a 0x2e160ce820a892b 0xfd20d4c1a90a25 0x1cda289c40b08fe) (w 0x25c43089270b16 0x19f445c86590c26 0x18ea32ac3ed0caa 0x13325c3c43d0882))) (q (q (w 0x1972269c44509a6 0x33c24a465d858e 0x764127891a892b 0xbe403680b1034e) (w 0xf2c468406d8166 0x16dc02841a7878e 0xa5c14f8ae880a3 0x1b603682f483b3)) (q (w 0x2e605c8a8d00cd 0xa220b5c2c902d5 0x12e423484d9065a 0x8a41128ae900f6) (w 0x1bf41eb83b50172 0x4c409586bb0dba 0x1e6c3fc8125026a 0x1f6205cc11f0e32)))) (q (q (q (w 0x21434d824f8a96 0xcac19480bf0e7e 0x123414484a90042 0x1ec25c846909b2) (w 0xc844e7835f030e 0x1821e3c3d7076a 0xf2e1c580210082 0x1e3a48dc0070769)) (q (w 0x1042634a8d96aa 0xf5c1da89cf0716 0x19225c4c0b9078e 0x1bea324c2df07da) (w 0x11940778b8b8a92 0xdac546864907da 0x1174234873f12fa 0xf1c5c484d90876))) (q (q (w 0x273c1af811f0172 0x2e61eb83b50642 0xda4077c46909b1 0xa0c3b743c78902) (w 0xec26344818f0a 0xf5c1da84690c93 0x3f434a828892fb 0x3a6074897d09b2)) (q (w 0xf5c05c8919078e 0xe3c26340b9939e 0xf5c07440fd88d2 0xed407e89ce81d3) (w 0x246c03040fd87ae 0x1e3a1e3c38b0082 0x22b43a644c78d36 0x2144a384c7152a))))) (q (q (q (q (w 0x2fc39f8279122e 0x8419583291442 0x61c1e3828900f6 0x3a407e84d9091a) (w 0xed419089cf06be 0x8a411280b907ae 0x253a05cc22b041a 0x11a426c84a90796)) (q (w 0x2e2074c3d706d2 0x273c11280e91232 0x2e419d84688173 0x7a414480408173) (w 0x541da8061065a 0x26ec37540e987ae 0x3a219dc6e30de6 0xf5c05c84d90716))) (q (q (w 0x4ac37f40b9939e 0x3643c140e98f3a 0x2b8c3c843698fba 0x23341e482b0878f) (w 0x226c06643c99146 0xf2e452859a819b 0x249a263c23914ca 0x1a56212859b916e)) (q (w 0x27da34dc449011e 0x134a44dc9271166 0x1ddc3bc86c9011e 0x22de1d58424915b) (w 0x206a434c38910d1 0x22c47a491786de 0x6bc42d491b8502 0x255a0d7c1cb040e)))) (q (q (q (w 0x30605e80c106b2 0x267a043c05d010d 0x108a1acc09715ae 0x4cc36c45f98bf2) (w 0xf1a4a3c7150fca 0x1b5438883c78262 0x1d43e9495783ca 0x2264551497d8f8a)) (q (w 0x2bdc55c489985ee 0x2a624ddc1f30016 0x1c442d84e10a16 0x26ee005826d1376) (w 0x288642d85cb16b9 0x1b743ee83b909a5 0x20742a78ab9120e 0x28840388b2d03ca))) (q (q (w 0x27c13680850e7e 0x2944dd800b0156 0xe3c020426d80a2 0xe3e1c484048083) (w 0x1fa2136c5b504d9 0x153c03844059622 0x1e6c55e82f69377 0x29964e187109443)) (q (w 0x1fa23f1cadb0fc5 0x1c21e0c3c10786 0x72c29443c39572 0x10141df8a0a952b) (w 0x2c744528a5895b7 0x1f1437a87110fa6 0x10923e2c7790daa 0x2b8e2228a59811e))))))) (q (q (q (q (q (q (w 0xe261db83890769 0x4821e5c3cb1305 0x15ac5514af782ba 0x2334159856b969a) (w 0x3642f488a311c2 0x9d2551c49310da 0x2ce4386426d84da 0xd460ce83508e1b)) (q (w 0x9c258ec4430991 0xa7c137426d84da 0xc1a14fc09f032a 0x1aba59cc22f054e) (w 0x2d2c37687090252 0x2d261ce8b488253 0x2ce21e3c0ad078d 0x5a425c416d82da))) (q (q (w 0xe361cb838c82d3 0x2e225cc31516c1 0x4c448d40b982de 0x12c632984b09237) (w 0x6a2301c1750c05 0xa1c34d41a989ca 0x1de186807689cb 0x12e2107c2f1041d)) (q (w 0x72c3a743198632 0xa9c15281868973 0x1d3e04c81228d37 0x21cc4db81b71605) (w 0x24d438241b7866e 0x2c0e0fc8a62926b 0x19ca59cc20d0411 0x5dc1d94673850e)))) (q (q (q (w 0xfb426041779036 0x2d861f689208983 0x2cae5738b2b0da9 0x2e2636482910f09) (w 0x1c1c38e89bf0e11 0x71c1034b8d8e1e 0x2da65b4879c971f 0x1d4a49ac9350e35)) (q (w 0xa0c40744818902 0x27da5c8c7690f36 0x87c3534b938506 0x2e365c687090e32) (w 0x1e1a5cac4930f81 0xb5647686eb05aa 0x1eca5cbc0ed0215 0xb240134b95972a))) (q (q (w 0xde61bc8606804f 0x23a25ccc5490f35 0x1e625cdc3e7033a 0x16fc4a54b999732) (w 0x24fc5cc494b8766 0x2e740728b9a973b 0x6fc42484ca9737 0x1e7c1058791059e)) (q (w 0xee4006848d1152 0x24b4428881b095e 0x4945cd836f142e 0x3943b780c90f2a) (w 0x21265ce80e10dda 0x24005892d07cd 0x39442481211153 0x24b45cc4849973a))))) (q (q (q (q (w 0x24a25cdc1230016 0xf8a494c3cf09be 0xf9c02e89290c82 0xcd419b800d0412) (w 0x11fc4a5881b076e 0x2e6c07288490906 0x48407288a888ff 0xada23fc47f023e)) (q (w 0xfb411c847d1142 0x1e340df876f0907 0x24053820b10b6 0x11fc3c783b706be) (w 0x2943aa811f0192 0x11fe090800b0242 0x1e5a320c2371189 0x216a40dc79b0a96))) (q (q (w 0x7ac11a4849801a 0x28da295c93b0a56 0x80c11a817f036a 0x48402e852b038e) (w 0x16cc3cb420380a2 0xad43bf88ef100e 0x1f9426686690ba2 0x1dfe00682088a57)) (q (w 0x5fc0da80831549 0x8d40b889050a56 0x494582830509ae 0x484064805d0772) (w 0x82c0df8955000e 0x2c424877f001a 0x24141fa40839532 0x265a0b8c0e102aa)))) (q (q (q (w 0x5643f486dd080a 0x1aec32e879b02c2 0x20c2a587690dfa 0x174101873f02e2) (w 0xc8406483b9075a 0x2124582877f041a 0x48409283351532 0x3410581bf0016)) (q (w 0x152c4034083902e 0x55c0b8c81102c3 0x3d4206881b0b5a 0x3ac1fa81cf02a6) (w 0x6fc0418a170766 0x3409285130416 0x2c140058121066a 0x8340648a991092))) (q (q (w 0x47a041c8170efe 0x1ad205bc123016e 0x2b2c37a87910282 0x1e6c1df878a81eb) (w 0x13341de849c8283 0x74430143ad8992 0xef615982b1005a 0xfd636182910e35)) (q (w 0x103611282291215 0x1c6442d819d1615 0x104032451391ce 0x14ae1eb89cf1562) (w 0x284232ec00910b5 0x228446f477f802a 0x188611c86209153 0x1b3a25ac3ed0969)))))) (q (q (q (q (q (w 0xa9418349298aae 0x1e0c2a487809277 0x31412c80be9297 0x265e5b6811284b3) (w 0xb1e37782c70f15 0x28de3aa81350d55 0x2a963c781350d65 0x1bf2565c54b0df1)) (q (w 0x1e2a585c7190256 0xa8c53b470d8e1a 0x2e6e52d87be96db 0x22e421283a1107d) (w 0x20fe40f865f0bd6 0x22fc457871f0845 0x1b540a286ca8e3f 0x4f437a41458d82))) (q (q (w 0x1d7c5508710973b 0x2874533831e973f 0x299e53e876e943b 0x17bc309882904ce) (w 0x13342b1859294fb 0x77453e86690d22 0x153c038879d0eaa 0xf1c3ce84510f36)) (q (w 0x1b2c3aa808b0986 0x99c4938a6694fb 0x502533c08b0c26 0x19a426683b9142e) (w 0x114453e878f14ce 0xf1c0ee87550f3a 0x1e6a0a0c6cb0986 0x114434885930ac6)))) (q (q (q (w 0x1241a483fe94cf 0x21f408980b30162 0xdfc53385ef0bbe 0x1e243c984cd0992) (w 0x130c1e384510e4a 0x80413340b18116 0x19a42f7861310fa 0x22c0a080710162)) (q (w 0x7743aa879d0d96 0x2ce4e682b48163 0x1c20a0c54f0f35 0x4d438c43498ab6) (w 0x29d21e3c79b0d76 0x28dc38243ff8546 0xfb432a8b4c939b 0x299e1a6878e946f))) (q (q (w 0x1c2253ac5770e6d 0x5457040b18162 0x43612d810c94fb 0x3241a685490f31) (w 0x1114269897f0f1e 0x21404f86cb12ae 0x1443c881110f2a 0x2b8642d89ea84b7)) (q (w 0x206c0388799033e 0x1e6c12d854f0a92 0x1441da83b907ae 0x2d3619b881a84b7) (w 0x96e028878d04b6 0x1643cd89e91375 0x1c2404d8b4d076a 0x255a02cc05104b6))))) (q (q (q (q (w 0x96e02881250136 0x1c24f4c0d908f9 0x15543cc4b4d966e 0x1c225a6cb4d00a2) (w 0x14406480d914d2 0x197c4b3879a9743 0x1e442228a13113a 0x3ac0a781550d96)) (q (w 0x29404d8123024a 0x1e3c5d0835f0d5e 0x2e8e028876f06de 0xa7c137829703bd) (w 0xadc3658237013e 0x1e542f785d10d0e 0x284a137c1bf00a2 0x2e8c384826f0cb2))) (q (q (w 0xd7c1b7878f1742 0x82c104876f0d5e 0x9be5a680510332 0x29040ef829704e9) (w 0x173c34386cb013e 0x1e5411b82b70c3e 0x6fc104876f0d5e 0xa7e02881990416)) (q (w 0x206a32cc0510469 0xa7c32c81b514ae 0x66410581c70412 0x80a14fcb4d00a2) (w 0x2941db83b3066e 0x1c22101c1990412 0x2d340288203053e 0x2e84533420384de)))) (q (q (q (w 0x80c02887950192 0x80e5a680510ede 0x9be03880510281 0x2dd413742038406) (w 0x1443c680590406 0x80e2aa807080b3 0x1442708a2d11d1 0x154436c426f80b2)) (q (w 0x28b454c429f8db6 0x1a1e5ba84e10cb3 0x1c42708a2d0ab1 0x144440e45598d0e) (w 0xab22acc6870ab2 0x9d400a81b9047a 0x6e6028800f04ee 0x1f9213bc409017d))) (q (q (w 0x9b2156c7e70aa2 0x112403a46878b32 0x8dc3ee880f010a 0x21bc2a781970dba) (w 0x278c0be81bb09ba 0x241c0cf868709da 0x13845ba80710e7e 0xcdc5178a2d09b6)) (q (w 0xd541d8417d8ab2 0x29143e34197862a 0xc5627484e30faa 0x1afa1aac4430841) (w 0xec635986bd16c2 0xe241b98b751039 0x5f452783b70ab2 0x172c11e89b289bb)))))))))) (q (q (q (w 0x8f60cc8b751662 0x144092809b0c89 0x13b6552870e89d3 0x8240e281810469) (w 0x1440cc820b047a 0x5f42ac84dd103a 0x1aec022871882fb 0x1f3426987dc808b)) (q (w 0x8dc2a7897d0dba 0x96c3e781bb04e2 0x15641dc83d713c6 0x136c4958a2f00e2) (w 0x67c0dc8085145a 0x241c0be881d066e 0x65c28c4181903a 0x65c5178a98832f))) (q (w 0x6040cc885b031e 0x28ba0c0c17d0ab2 0x60440e819f0d0e 0x9b41508658832f) (w 0x65c0cc885b1562 0xbec17d0302 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,193138595101796551330933891082),(8,12215115830),(9,14564114486),(14,7969898751338826875028),(17,2535548817783202240660741470543901),(19,37782916774043986778521632),(23,144296673199045706213600313230392679481376),(26,106115086680118),(31,544755279439118145865691332752),(32,111611974221965),(34,711647913478316047),(39,9298167906338033598497),(40,1581239),(41,15089733922307694649371),(44,1058463574069272640),(49,7674696811760307019912),(53,12765583798204147130397),(54,239478555724302879372056982676053456799775627191435274),(55,11806479223652350337056),(56,1425454),(57,37783396411920545747304477),(58,3615971714397513334806),(59,247616118444883924500303011850),(60,14020088496554242416693),(64,544757697290793403921059741836),(65,8486452642840921235611),(67,66498631664601462463430801),(77,12282232991),(87,114859759342597481028821024),(88,614089290961820442122248790080),(89,37783211921946417352228890),(91,119307683184793),(92,8412728721339046895761),(96,564567458592767445992035500180),(102,37782289539703984942719001),(109,14942272563558670942235),(116,9150449837458353037343),(119,68917073743773313178796185),(120,1010270902270517678032560750642),(122,1008911880117420065),(126,68917073730261961588023441),(127,37783211944481459865616416),(132,96718677764131256539545629),(134,66497598520821549844570252),(140,117269494144196338226946082),(141,87971601793177),(147,864778000343957537),(148,864778000343892001),(160,12885426223),(162,8265006121922442043416),(171,37781330205425513064038426),(176,138553901154417),(179,1040432130981044275),(180,8301958157414907936913),(181,309512818472836928721450778650),(182,869298093518168209),(184,16913318012),(187,1067478470241149130),(188,194620672491619),(189,14905419600110310195234),(190,117661637238967),(198,1324114368627277863),(199,100617059377297),(200,11812593833),(211,117269494288329120636485649),(212,277330306866150144393750085666),(213,113261912399926),(214,125732122414916735919767560),(215,129205167055017),(217,1117019716349255887),(219,136354945687727),(225,262466865186225998015146319882),(231,130305752514731),(235,1414190210337841178),(236,833266547921461360),(238,1116998272919207993),(239,1026919682966642856),(242,864778000075071521),(246,66498447071048940483936400),(248,16913375373),(251,37782289463144991374442527),(252,3288653839),(257,1425515),(258,1008911879848984609),(263,284361177655804617240852458975203837999482091549876258),(264,102816485294234),(265,2398328957001978265617),(267,1058472919649796271),(272,2271877479334687806636249575604240),(285,277331515939561726010775109666),(291,1540281106246066198),(293,14942272563556993196059),(294,240188176272891670371462545434),(295,126458467852378),(297,103916131229862),(300,7969808679346279465096),(301,123157584478241),(309,542278793642921171429886263318),(311,117661637206080),(313,869298644481982494),(315,64383085141138172070232200),(324,1026944424931295389),(325,12214255646),(326,29319808829438023770046493),(330,945838393240854617),(333,864778000343506977),(334,675606471069343827),(335,128658296733720),(341,1116998273120780461),(342,128658297323616),(350,102816082665626),(351,1414215499172503594),(355,7600923335263932358715),(360,29319808829436374502596625),(362,1135009371148263485),(367,1540281106246066246),(381,1058449279075868826),(382,16644882552),(383,1040437628540108969),(384,36574175444400737622622240),(385,8043483056850581823504),(392,1058466322848366766),(393,14794739153262386675778),(394,203424282624101),(396,14430052505),(402,126454038667288),(403,1468229558850879559),(407,1040451375187288265),(413,856720400505552597449374777372),(418,10884029392041627942946),(419,8671010157771131019430),(420,1425487),(422,1058471271456170138),(424,127008761258159),(426,12618117935304398225478),(427,136355079987368),(428,26297162157928485549760526),(430,65289669010057027776749704),(432,819708462119526417),(433,12654903332112488210463),(434,13356097706),(435,2150178081740865013046400839434271),(436,981886980864598043),(440,121510666289355),(443,124808462934215),(444,262473514573408822846990909450),(446,32947139645564276338475018),(448,188030850195478),(449,224307486441571),(452,13893214406),(454,130306826485965),(455,129206643695786),(463,29319845736435318991872026),(470,8276094665860160089353458796740640),(472,916151800548384049512738865168),(478,52174349017582079009859655311515041832),(480,123159127916625),(481,1687726),(482,4612231016111217008728),(483,864777999538323489),(484,126035128903319903525101618),(485,37781108803955435071840278),(489,1026944424327389391),(495,123159329751184),(496,15638143161),(499,128655344132262),(503,37783396371375504717447200),(506,9150296712868308394014),(507,120410886193306),(510,123705729720474),(511,136901479940249),(512,1414215499172503607),(514,1008923974476628057),(515,1445688469694636058),(518,6641625099887354978334),(522,1589821252104241226),(523,1103511116020621519),(536,981903480452710598),(543,122408203798455938494070850),(556,1026944424662982860),(559,1121516168412782793),(562,27506309415048039130251290),(563,8670987648019868377263),(564,1026944424662892697),(565,14430109903),(567,1008925627905581208),(568,810742502202245148),(569,819754099772031030),(571,8264961087019103297561),(575,71032029719193326229643328),(576,9150449853955188408377),(577,27506272463000450896314394),(578,130306826453197),(581,8265069192108837552161),(586,12765583798203610259485),(587,136355079987377),(590,123315045737123898500644930),(594,1445724207648178236),(595,111611974123661),(597,1139536064883155144),(598,1026942225773822109),(599,9335079442422691348680),(600,1058470171944599757),(601,1139531116342124698),(602,4464634533428104454169),(604,9298217483319410811034),(605,1139536064882999453),(606,127008090284185),(608,12765561280206345822237),(611,4611951761044053139481),(615,8671010152272834715817),(618,277331515939597768003812868140),(623,1884387),(624,1917155),(626,4464503917492159569945),(628,123157584412705),(630,8043645194136902647841),(632,138554908508340),(635,1666395640714379335),(641,571996609764109550677863374870),(643,1040455769877454919),(647,8486367051903113371681),(648,129208120205519),(649,102816082542622),(651,1121523315976298665),(652,136355079848104),(654,869296444452053046),(656,1008893188419747873),(657,8486367051903851569185),(661,557135586489461194084192583825),(664,118211460325578),(665,19647258443765338347929626),(666,2398324453952576544793),(669,32039412254177977467813898),(671,1139539913509036205),(672,8670987640872774353070),(673,1135037413930041489),(674,702645111263453217),(675,138554371571884),(681,15705358542),(690,8670879547333079810192),(693,63145347823020697107979014712485896223),(703,14351864159359312584731),(706,136355885252788),(707,8412701700842472407194),(717,1544767111539646486),(734,1751936541212688394),(735,13960339607),(736,1769950939722170378),(737,14315123789751604543522),(738,1823994135250616330),(739,1842008533760098314),(740,15089887040847405711394),(741,128657491878086),(742,3449143),(743,3514655),(744,3547451),(745,1445687919737495574),(746,1040456872678252694),(747,127558852329623),(748,8523404687681785553040),(749,96722736381154319414001696),(750,106114617491601),(751,3547417),(752,3416349),(753,3514653),(754,1040432681274695830),(755,3121439),(758,12618009843415447429145),(759,3547423),(760,14499591230488700059682),(761,10671538203),(762,125358755668127),(763,3187043),(764,4280040989702083723286),(765,3186983),(768,13825916982),(769,262473513392659557448776220682),(770,129204361732241),(771,262473514573395310948597170186),(772,36574286156395326617550880),(773,1116976274834137143),(775,10588683330128273858582),(777,3547447),(778,2434136759790973803798492227059736),(780,4685689757393953241241532473016346),(781,2810171),(784,4612231004014038671389),(785,3579064710499651502097),(790,3547457),(791,14647165200672710262850),(792,76171071383316655280201876),(793,14942313105852063088706),(794,127008090284191),(795,118761685901495),(796,11585118278274758623261),(797,15052993570294320398402),(798,11806208973589243494429),(800,1040432130981806131),(801,15503843530),(802,1008911880251637793),(803,9298217483321558556876),(804,7674768881998930092177),(805,29319845736440270485192726),(806,3514711),(808,1396148323836420134),(809,1139539913509396685),(810,104878779373510317423648799),(811,3514715),(814,129205167054999),(818,3514721),(819,118211795869846),(821,1950094376806252576),(824,3911169165216524156938),(825,299616551934913580619228512281),(826,1040450824424702118),(827,114860719424487787185266717),(828,1670904189352116284),(829,3416435),(830,3449203),(833,37783396371375504784556064),(834,503638508511075218679651362702857299361826),(837,4612231016111217016920),(838,123616834470152191827386402),(839,1040455773166624934),(841,1058470171944542378),(842,26599578080275080573018134),(844,37783211921949166198521888),(845,1026926830329102489),(848,1139539913509298381),(852,119861197529238),(872,963853886832238615),(897,810742502202212376),(902,7600923336368410181665),(911,124825907809688310046449686),(923,13651113082135461191735),(926,125908511481958),(927,1753174),(928,1044962121573064870),(929,1445686270402904102),(930,309514329630174497402702397472),(931,15704965174),(932,12618505302596712546326),(933,118208171548817),(934,15436529718),(935,10671571097),(936,12215238710),(941,127008760971415),(954,138554170458236),(958,837768498281513018),(959,6494033124652764831889),(984,12282364079),(988,15436333086),(993,8043744286519219970071),(994,304929226564942218855117852717004932661280),(996,136355146301553),(999,1117015867252736089),(1000,9298122867041077305433),(1003,981883686357368922),(1009,1031447472856350753),(1023,1135006073687965820),(1034,105562780344367),(1035,1884366),(1036,125359158403281),(1037,15436611648),(1038,1884334),(1039,3383583),(1040,2629919),(1041,9150621011629736509529),(1042,9150593972441799458873),(1043,1117015863091658841),(1044,10551947470165694996502),(1045,5801383230797183359292692140400662),(1046,129206509478033),(1047,1589806406348177440),(1048,1292568830941724704),(1049,3449209),(1050,113648325319798657569914936),(1051,8264979067335235330075),(1052,1026940026482163865),(1053,26599578134303431016497166),(1054,36574286124865180886564896),(1055,710606902247952746125117874198),(1056,8486484160886587252763),(1057,11812552750),(1058,1697889498870243350),(1059,3383611),(1060,129205972459695),(1061,1035907085978312785),(1062,711647912471961630),(1063,129207784546474),(1064,1058466873409683663),(1065,10738720921),(1066,1026940026280878283),(1067,1026940026280861894),(1068,1026937277300465809),(1069,129205167055014),(1070,96723363430780763346690080),(1071,981870488190722141),(1072,12617969311018801094687),(1073,1013428126947156118),(1074,864776897878794299),(1075,1053941280395296874),(1076,923349534779777160),(1077,1884267),(1078,10551947470165694996494),(1080,7121262966551994310710),(1081,127558852591791),(1082,123708951281809),(1083,123705729663121),(1084,11437526296992653131814),(1085,11806479192865622130736),(1086,10551974489564368805902),(1087,2629947),(1088,1445688469694595114),(1089,309514328670813196232205615135),(1090,7490080713748104462364),(1091,118209782366383),(1092,1117019716348993711),(1093,37782916796576829731733536),(1094,118208238706841),(1095,14430101706),(1096,824251651280019604),(1097,29319845722916825407553568),(1098,1445708812874547232),(1099,29319845686869884500394006),(1100,309520072249192106574746091552),(1101,37781330205429911982964758),(1102,3383643),(1103,837756402579406875),(1104,2842939),(1105,3416379),(1106,2580767),(1107,33853022344527157685223464),(1108,1562782060006268954),(1109,1040449725382910154),(1110,4543799549295761414899856572866592),(1111,3383607),(1112,36574286084320138514333728),(1113,2629943),(1114,12987070831177165439005),(1115,12617969311018599497743),(1116,3449175),(1117,1292581477406097430),(1118,26599578080272879938953242),(1119,3383639),(1120,37783396384898398025883670),(1121,2547999),(1122,1040432131183337622),(1123,1396148323769171990),(1124,9150593984536427307062),(1125,26296202859679909463449614),(1126,3416445),(1127,281769918545903117529011477497937288970254),(1128,14315123807345938333762),(1129,13825720350),(1130,113262583488576),(1131,13825998912),(1132,136354542354552),(1133,1062978718233223343),(1134,2580791),(1135,1414163272303042586),(1136,3416411),(1137,194071587733554),(1138,1558296054712688666),(1139,15704768542),(1141,127005875364010),(1142,1134992872366907451),(1143,8486340029205837258813),(1144,8154433776309922652310),(1145,113262583087151),(1146,19647110820264355939139598),(1147,1917031),(1148,1008925627435761808),(1149,1917102),(1150,4612122915974116933661),(1151,128657894260832),(1152,1135030266030686301),(1153,138554371612844),(1154,123159598211216),(1155,15503851727),(1156,29621708116834920073412634),(1157,810742502202261534),(1158,3383667),(1159,3039553),(1160,1711436585998450748),(1161,3039543),(1162,13893156945),(1163,129207314800841),(1164,10671562897),(1165,2398324453952106733582),(1166,1135043456143368222),(1167,828762947891413043),(1168,1666400589724663858),(1169,58035080944080237218766879),(1170,37783396497494438440304690),(1171,1396148323836420118),(1172,113259899052056),(1173,1040445325658235025),(1174,129207314800838),(1175,846779546699481258),(1176,11744403495),(1177,129205167063215),(1178,9150449851754554531870),(1179,1666385743700254775),(1180,1135026963334570077),(1181,7121289988699447361689),(1182,1135043459364593742),(1183,1058466323049865370),(1184,113647550331341190040584248),(1185,76473708738656327804879028),(1186,8486213926217247629345),(1187,8486511167094544711713),(1188,11208482970),(1189,15704997946),(1190,127008023109834),(1191,1026944424931451080),(1192,1058469622188785869),(1193,7084252354570109820987),(1194,102266326851750),(1195,1008911880251703329),(1196,102266863739030),(1197,864790646137094288),(1198,1013428127954157718),(1199,106115355115578),(1200,26296313544650700127199258),(1201,13872514559909296537625),(1202,14429708442),(1203,12987016787981636993041),(1204,1026938926232289433),(1205,1058466322915647686),(1206,10551929440923711389721),(1207,1292583126337929242),(1208,1121520016703504534),(1209,16926990841650492131688462),(1210,11806479192865420607517),(1211,29319698144468883111936022),(1212,1116992773347090489),(1213,1117015867252408409),(1215,29319698112917294823981078),(1216,11208491167),(1217,10551803340134145040406),(1218,68916704768358342830153928),(1219,1040449725517127830),(1220,12765709902292852490266),(1221,1058470170803527855),(1222,3039579),(1223,120407261962397),(1224,1292563883072307222),(1225,12987052816778052313120),(1226,8412701696994047139994),(1227,27808651527870649867649046),(1228,27808651554922487624187926),(1229,9298217483321558614223),(1230,6789122479188201341073),(1231,10551929453568162258958),(1232,1892581),(1233,10671570977),(1234,14497276114),(1235,113813010128967),(1236,106115086909494),(1237,12349530290),(1238,1884207),(1239,10551929453568162258970),(1240,15705358510),(1242,1040455771220271273),(1243,15503589551),(1244,127008761307311),(1245,1425521),(1246,1026944424327389329),(1247,309514329630138468605683433504),(1248,14429716639),(1249,9298140884736309698590),(1250,11437373169657520209951),(1251,8707921672962785812686),(1252,1697892797673570336),(1253,1040450275608510671),(1254,7084369466307731963937),(1255,123708951314577),(1256,11812593815),(1257,127008760471591),(1258,127008023134391),(1259,117655865139289),(1260,1819510327638032423),(1261,127008090284182),(1262,102816552403098),(1263,1540347076943732806),(1264,1860102650487038022),(1265,136355079921832),(1266,118761685827743),(1267,87421711761553),(1268,12765556771658043711519),(1269,102266863665302),(1270,127006076756127),(1271,1121521666105204940),(1272,127008090284215),(1273,1121521666105114777),(1274,990912328907784394),(1275,11806479192865622130720),(1276,11806479192865622065184),(1277,1765467132109586471),(1278,846779546498138282),(1279,120406858768467),(1280,14020088505352482938909),(1281,65288746528717261354746001),(1282,125358755668118),(1283,1058460275534569670),(1284,75264229494205337832972438),(1285,7896134288640320413774),(1286,10551785325185745502233),(1287,837770147884556457),(1288,6494033124652764766344),(1289,1558295504688332826),(1290,15637799081),(1291,129207314809039),(1292,515045625596097268704669745178),(1293,65288783368158364753363089),(1294,8670996655769617293516),(1295,86441553801713007995387935),(1296,96723363592960381469196320),(1297,7084252339176946802713),(1298,12987052816778589241376),(1299,13892198471),(1300,129207314866383),(1301,9150625516330956480680),(1302,127008761307319),(1304,35062206468091818094813210),(1305,8707921672960638042284),(1306,101167352111263),(1307,36573400654127493898756127),(1308,37783396389387154447810586),(1309,1135036313881641130),(1310,102266863665311),(1311,103371422700298189270614038),(1313,12952928352),(1315,8412728729038313152669),(1316,124806650757288),(1317,96768767647783),(1318,138546586230896),(1319,13356171447),(1320,12618117932005862875158),(1321,1135036313881682090),(1322,1396207697665654839),(1323,1040432681274720431),(1324,12617969311017995788313),(1325,16643981391),(1326,1008893188151312417),(1327,1008905284121591904),(1328,126457663193152),(1329,11437373169657520111647),(1330,9298167939323516395550),(1332,12282224794),(1333,120409476554909),(1334,129665559276916373820473366),(1335,11585046203638290464813),(1336,1135036313881764015),(1337,1135036313881641003),(1338,111830250545357214578073655),(1339,127005942538393),(1340,1324114368828653607),(1341,127005875372078),(1342,7969745628951496261777),(1343,123617129618052973334986786),(1344,117570471175457090184601610),(1345,106390084321065885076029457),(1346,129208119943343),(1347,1414224295198343194),(1348,1058472918575931567),(1349,9298217483321558556817),(1350,8043645194137707954209),(1351,1058472919918231727),(1352,213862125977699),(1353,129206173704365),(1354,1062978719843836079),(1355,15705358442),(1356,1917158),(1357,9150404801458388541468),(1358,1666395639909113906),(1359,11812519982),(1360,26296202859679909463449626),(1361,309514329630048393312789061646),(1363,9298086840439994327101),(1364,14630608986),(1365,1687659),(1366,127558852731055),(1367,10551929459065653248025),(1369,1765467134257332295),(1370,10603585566),(1371,12654858277971051143182),(1372,1687599),(1373,9150404794861318774800),(1374,1134992875521056829),(1375,206716307021912),(1376,240186664156269352916145717279),(1377,1134968685258842203),(1378,106115422871725),(1379,55617266144289887205113992),(1380,127558852731046),(1381,126454307102748),(1382,113643491624268673533354039),(1383,9150512907648506642489),(1384,65289853400915678606860424),(1385,13651032017342168522807),(1386,13651612981694099316791),(1387,1292580927314640918),(1388,9298212975316300472413),(1389,67707742032707874103959633),(1390,6862891410292029530143),(1391,12987070831177367224352),(1392,1058446529491419286),(1393,12618009843414642122777),(1394,711652310518341665),(1395,711654513232846881),(1396,98967590600816),(1397,9150512885652569923662),(1398,9150422813660022513722),(1399,1134992875521319005),(1400,136354878570616),(1401,8634085138376321482785),(1402,702645112270495777),(1403,106113543618705),(1404,16912449583),(1405,8043649714780571410522),(1406,27506309415035391927640086),(1407,9298140900131283918875),(1408,129207851770063),(1409,93694961005834405492809743),(1410,15436562490),(1411,1040450275608486038),(1412,16643981359),(1413,711654510548230177),(1414,10604044318),(1415,10200932376),(1416,963853890657984601),(1417,1916975),(1418,8670987648569691291822),(1419,108861315620945),(1420,7896044216647773003834),(1421,7895909108658951888924),(1422,12987052816778924843040),(1423,9298140883638609731611),(1424,8486484144393913065499),(1425,15436873824),(1426,9150593984536695742522),(1427,8486466127797655748697),(1428,128658297012282),(1429,8264852999535111446559),(1430,15033172015),(1431,12987016787981636984849),(1433,136355146301543),(1434,123705729720470),(1435,128655344197807),(1436,11745411121),(1437,65289853522512868277403784),(1438,68917073739273562312286415),(1439,702645114417717281),(1440,7600743172038122463310),(1441,15704342607),(1442,65289816399338940839149704),(1443,1058470171273437386),(1444,1917007),(1445,711654512695713825),(1447,27808651527885493341773846),(1448,8043645194133748531233),(1449,8634085111984552419361),(1450,8043492070646436339745),(1451,702645109115854879),(1452,8634085138375918829601),(1453,8265123235304366096417),(1454,1917134),(1455,7600923336367873310753),(1457,1008911880251736097),(1458,127008761372847),(1459,11621863147636018077725),(1460,9150593972440189042721),(1461,8264961087019841667105),(1462,136904701304985),(1463,8523382168583667310797),(1464,96722588789153246367678496),(1465,127005338476689),(1467,102262098026547),(1468,11409866798),(1469,7084369463005371957271),(1470,1292566082363932698),(1471,12618117929806504124441),(1472,96722736381093845670412320),(1473,12987016787981905428497),(1474,15503581354),(1475,123314123386405015691821122),(1476,9150422813657874776121),(1477,128653330358300),(1478,41875103907943642026640147687741325342),(1479,129204428857517),(1480,1116998272918880313),(1481,96718677800160054364004384),(1482,9298140911124588765262),(1483,544759510679549847462653173908),(1484,15705047104),(1485,16644685944),(1486,8264843959344669401113),(1487,4543710409148386094868209466605594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521637,get4 s2521637 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521637 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191c3ff87450fad 0x292418e84450b5e 0x61c52f87030efa 0xf9c4aa873f04de) (w 0x664104820d02fa 0x224c3e2418184b6 0x149a0cbc90105aa 0x6020dcc4a703e2)) (q (w 0x664104817d141e 0x17402b81068303 0x82402882350b7e 0x95413a825302fe) (w 0x25540cc829904e2 0xf9c527892d01da 0x60414c8a350332 0xf2c361410782fa))) (q (q (w 0x1f4458d84451632 0x41c16a81970f8a 0x824106873f04de 0x9d40428a3504b6) (w 0x293c4968271046e 0x5f41f381810532 0x6641ff85af0332 0xe441c583b2820f)) (q (w 0x14a42aa87f48303 0x13ac0c284ef039a 0x26ac12a8240830b 0x1c40c289f30186) (w 0x41c006838902fa 0xa8c04f83ff000a 0xda455786dc8187 0x144427041858e32)))) (q (q (q (w 0x1aa20e2ca2d032f 0x41c4dd41f18156 0x22ea11ec1c503e2 0x1b740c283ed011a) (w 0x8f420287dd0e32 0x67c51e826f0186 0x7140f8817d0e7e 0x208441440c38b6a)) (q (w 0x2bfc4b6418593ee 0xed20e2c6e10e3a 0xcd447c800f00b6 0x82408386370156) (w 0x30c40e85b50332 0x2164434853080b7 0x1f8c00a833512d2 0x199c09280510136))) (q (q (w 0xa5c56340c3813e 0x2fc2088086820f 0x79c030885900fa 0x11b211eca110072) (w 0x280c007807d065a 0x8f40c381951122 0x26c5b187e3020e 0x49427480150186)) (q (w 0x30e04f805b00a2 0x96a083c40f04ed 0x4ac37b40c38186 0x20720cac7950e26) (w 0x2e4033423d8a12 0x494120c3d7002a 0x654094812716c6 0x1534377425380a2))))) (q (q (q (q (w 0x1bac29589ba84b7 0x25aa136c6ef146e 0x2d544a7899b06ee 0x3a42a486fb04da) (w 0x123420e81250b6a 0x2d2c2d880b907ae 0x94c3748b570dee 0x1bbc37182ef16c6)) (q (w 0x1bdc07e86ee84db 0x2d8c1eb826d09b2 0x4941778b4b16ae 0x96a07ec6ef0dc6) (w 0x2212136c6fd00b6 0x123424482718a9a 0x1bd44df84cb0de6 0x18ac33286fd0b6a))) (q (q (w 0x1bb42d7870113f2 0x44415780e70b6e 0x240419d42758a36 0x1bbc1d98a1706be) (w 0x1bd413a83b9077e 0x44415786fd0b6a 0x1c044fc8625113a 0x2e2c2db86ed0b5e)) (q (w 0x26dc56542758dfa 0x856106821500e2 0x16dc37686fd04ea 0x1bb410a86fc84eb) (w 0x2a0c13842158b6e 0x199437e85b50dea 0x16bc38089f90c56 0x1bf2138c5b70dda)))) (q (q (q (w 0x2c6c3a242778a9a 0x9dc37788850bea 0x1bdc13886a51232 0x16bc38085b50dea) (w 0x2b8a138c5b70dda 0x17d41db86f10642 0x22fc360825b0dee 0x96e38089f90c4a)) (q (w 0x3240ab81bf0ac9 0x9c412d874f1232 0x1bf42da86f50df6 0x16dc37685af0e02) (w 0x8544dd86fd0a92 0x1ba437e82750dc6 0x24640a2415784da 0x55c5b1814b01ea))) (q (q (w 0x16dc37685b50dea 0x1c454286fa82af 0x1bac37e854f0a92 0x55e37e8acb02ae) (w 0x1cfa10ac17f12b5 0x6dc37c425b934a 0x6f428c426d8dde 0x2c0c4cf41bd86b6)) (q (w 0x18b42f7861305f2 0x10ec221825a84e3 0x107c486892084b7 0x9b213ac89b0c4a) (w 0x153c373854b0a9a 0x16920abc1570dfa 0x2562136c2f30ad2 0x159c4454277813e)))))) (q (q (q (q (q (w 0xe2418f42978ac2 0x11d214cc3330e7a 0x54c07542a18cae 0xabe05381210246) (w 0x114418ec5b71015 0xcee2a4880e865b 0x22d21adc57f0225 0x125c28443778886)) (q (w 0x2f4063800b0012 0xa1c4c8438b802a 0x24b21c8c08b141a 0x40c06343bf8016) (w 0x1046143826687ff 0x75401280370385 0x238407982b508f6 0x2962012c5e11146))) (q (q (w 0x160420d40378892 0x75612888c48387 0x197c2128a270999 0x9462f5881f1172) (w 0x235a1e7c3cf140d 0xd9a02cc05100b2 0x2ac4f5441b87da 0x1ce402c8a890336)) (q (w 0x1445cc805980a2 0x11262a7881b083f 0x1b3c228c54d0db9 0xdac455832488db) (w 0xc9636786d708b2 0xa7c22d84e10365 0xc9436e429f8d9e 0x1b5c36783d3053e)))) (q (q (q (w 0x20a14fc45108a6 0x1c421b84350c6a 0x259414f80a7161e 0x1b4c11c83668107) (w 0x28a41f286c709b6 0x1b3c4d289f116ca 0x153436d86d900e2 0xc962a4854b0a9e)) (q (w 0x20c36186dd053e 0xfe44d240838d92 0x1b3c32e8a04853f 0x153c2a686db00e2) (w 0x1b7404186d70a92 0x116e58786c48107 0x152c3678a8f0db1 0x2c1f386dd0a9a))) (q (q (w 0x47c09080df0012 0x124c0b5445b88b6 0x123c24888d082d7 0xf44324838888f7) (w 0xbbc22d814489a7 0x51609286d515ca 0x8e432881f50561 0x116e49486d883eb)) (q (w 0x1c6c35e81370fd5 0x1b74047876889bb 0x259c18184c889d3 0x1b540478a3e8607) (w 0x1b44045808289d7 0xcee19d880a89df 0x1faa295cb331009 0x1bfc074812d0b72))))) (q (q (q (q (w 0x14c65c282fc81d3 0x10214ac2950991 0x2e4032820703c6 0x65409489cf07ae) (w 0x1534038878b024a 0x1e6c5b181270a9e 0x14640dd80c68083 0x22dc4cf4195837a)) (q (w 0x19a432f85ef117e 0x2142f241bb812e 0x15660a286ca83c7 0x89411489230819) (w 0x1adc09a87968453 0x1da406686fc881b 0x1c6440886dd0fba 0x7a40f38080819b))) (q (q (w 0x1a9c09886a28103 0x51c09a86c283cf 0x7244fe414783ce 0x79e20f8a608393) (w 0x7a606c82c90565 0x69411c827b0779 0xeac1d28976877b 0x11141d5c83f022e)) (q (w 0x237415b408d811a 0x158655d86ae883f 0x1fa22b2c8650f05 0xcd42e545698a9a) (w 0x18d424b8aac8aff 0x1e542ea88d68b03 0x19665b386388c93 0x2702324c0a70c91)))) (q (q (q (w 0x110c3ef4667824a 0x2aa43ed46878fa6 0x5160a581448d47 0x1e0c352c54d0ee5) (w 0x1bec09687168d4f 0xd861b0875e8d8b 0x443af812d0e09 0x302368c6e90b72)) (q (w 0xa2a060c31b0832 0x1ba436887550256 0x11a41ff84d88833 0x1b4600980c687ff) (w 0x2dac3aa822b0ea1 0x1b5e09280bd0132 0x1b9e08d8b6b0ea9 0x1b5c03d80f710e2))) (q (q (w 0x184033803b07fe 0xffe20c81250ec6 0x40407b83070dcd 0x4943688419024a) (w 0x2b444de405780ae 0x1d8c1ca805708d2 0x2b4202bc419024a 0x21c2268c9bd09a2)) (q (w 0x2645b546d185c2 0x21c36887550daf 0x1d8c06380bd1032 0x2daa368c419024a) (w 0x1ec43887551232 0x15c02f84d10da2 0x1064092876307fe 0xffe42c860080af))))))) (q (q (q (q (q (q (w 0x26405f80f70235 0x3de20c8013024a 0x1d8c09282410355 0x1d5407b8b6b0ed2) (w 0x15c20c80390a3a 0x11cc0da805e81ef 0x12dc155810f04ae 0x1b5c20c81250b6a)) (q (w 0x15c05a80f705de 0xa94438805e816b 0x26f436b411b824a 0x46c3aa80b500c2) (w 0x3dc02b81250ec6 0x26f40908b6a80af 0x1f407b876300c2 0x4c0928057017e))) (q (q (w 0xffc03440b58832 0x1f405a875510e2 0x3dc02b80bf04b2 0x106409287630026) (w 0x1540774057802a 0x8601082890076 0x15c35585b906c1 0x15400889cc80ab)) (q (w 0x4c4382405580ae 0x1b1c2dc80110eaa 0x1b1c008847700aa 0x16d40db405780aa) (w 0x153c39a86010e9a 0x244c49340698ed2 0x27242c740b58e6e 0x14e42d440ef8506)))) (q (q (q (w 0x46e0c6826281ef 0x1ed20d5c34f0ce9 0x52c5ce42638ad2 0xaac51187908557) (w 0x2b9c38842ab8ab2 0xd861f68998869f 0xffe379812d0fa5 0x152c3da88ab0fc9)) (q (w 0x95411f44198a9a 0x249a085c2bb0216 0x244c569423f811e 0x19e453a42558ca2) (w 0x11ce0e584e08577 0x11de3c1828d0df9 0x1aa00dc01b0179 0x1324275406b9152))) (q (q (w 0x17b2268c64d0cca 0xa0c17a44eb87da 0x2e1423989b88a3b 0x13840ce875a88e7) (w 0xc14090865d0242 0x24bc1834539936e 0x11cc5ae45ed80a2 0x26da239c071150a)) (q (w 0x254c3cf46758456 0x2a54038467985aa 0x1b462a587f88d8f 0x1b4636889a10fe1) (w 0x1b5e14184430601 0x1c2373c0ab12b1 0x105426546eb956a 0x20a406c896e882b))))) (q (q (q (q (w 0x1bde21586368de3 0x24b437fcb371361 0x1bdc1fd86f702fa 0x142c49684e08e07) (w 0x1bdc38183fb0e27 0x1bc43bc46f78012 0x5bc26c47038fa6 0x4e43cd416f87ae)) (q (w 0x1bde00586f68e6b 0x1c4c005892d1531 0x1dba39cc00b0012 0x7b233cc67905aa) (w 0x1f720f6c31b0816 0x20ac3ce424f849e 0xee41af84148e7b 0x105600585bf076e))) (q (q (w 0xfea1b1c3630845 0x124c20a47398e72 0x1c3c4e184148e8b 0x241423544158e22) (w 0x1ce4215842f0862 0x1d6e05087388ea3 0x2c142a586f10fb9 0x197440e4763810a)) (q (w 0x1d143f247638ec6 0xd7c3b187d9100e 0x1ce420a842f076e 0x19744dd476387ca) (w 0x1d1440887870efb 0x1c0a3a2c0850de2 0x1d14381c7e90efa 0x153c5bc4745810a)))) (q (q (q (w 0x1a3c29287450fba 0x241f284150ec6 0x1ce421783b706be 0x1d1610b8070882b) (w 0xedc2a5854f0fb2 0xc0405847638fba 0x19742d981dd0e7a 0x1cf6042854f00e2)) (q (w 0x16cc143806d0f35 0x1cbc36e880f01ae 0x1c643b487f70f5a 0x177c44e847d0e7a) (w 0x19a432f862d0bde 0x208a036c085099a 0xedc2a5854f0e8a 0xedc1af806d104e))) (q (q (w 0x1c0c388406d8ec6 0xd7c20a85af00da 0x1d6c23583b9076e 0x10bc37b83e5010a) (w 0x4cc364406d8e72 0xc9436e44158e0e 0x1d144a343258266 0xc9438c854b0a9e)) (q (w 0x1c3c09986d2864b 0x1494347881c8bbf 0x197416d80870bda 0x103c5738325082a) (w 0x11ac1db8957024a 0x1b420587510eb6 0x10ac21784310012 0x228423e43258e72)))))) (q (q (q (q (q (w 0x1de416080d911be 0x1fa4595877d172e 0xd7c19287110fa6 0x49402b875b076e) (w 0x103c37b83e500da 0x10ac21784310816 0x1ce4217892d0e72 0x243478a9880db)) (q (w 0x1b639c806d09c2 0x10bc2e58b3d0769 0xc96368806d0e72 0x1c543b284c7100d) (w 0x3340ab854b160a 0xf942d884d703da 0x20c1e9840f07ae 0x3b410b86d110b6))) (q (q (w 0xed41db892d10b6 0x1aec109879a8107 0xf5c0ee854f0e32 0x20c03885b90b6a) (w 0x2419283b50142 0x1ce421786f7010a 0xfea036c0a700da 0x1c4c1b9408386de)) (q (w 0x2a6400580090712 0x2c1db806d0106 0x10b422b885680db 0x142440b40838da2) (w 0x1cb456c802e819b 0xc7a109c7db0f56 0x1b4442b42178da2 0xc963688854863f)))) (q (q (q (w 0x12aa1b9c6d11071 0x1b441e943fb8da2 0x102e368845887a7 0x11a220ac6d11309) (w 0x1b440c3442b8da2 0x10b636889ee830f 0x12b2217c6d11031 0x1b444f944318da2)) (q (w 0x11a63688a0488b3 0x12ea255c6d10be9 0x1b442ea44ad8da2 0x131e36885868977) (w 0x26f2257c6d1095d 0x1b444ca45878da2 0x1756368894e8b97 0xa222f6c6d1148d))) (q (q (w 0x1b4405c42898da2 0x77e36881de8173 0x5da2fac6d110b1 0x1b4434d41778da2) (w 0xd36368834c8d37 0x2872120c6d10481 0x1b4406047038da2 0x8636880208183)) (q (w 0x1fa2208c08f0821 0x163a368c7e70a92 0x16240db426d84da 0x152c38a88d30e27) (w 0x1ce638c854f00e2 0x1cf64e5806d160d 0xc3c49b4751885a 0xc2c4f4475b861a))))) (q (q (q (q (w 0x17cc3854763861a 0x2a1a3b1c76308fa 0xdbc263852f0192 0xc3418587628efb) (w 0x1eb42a7873a8ec7 0xc3418483548f1b 0x1e5648b84ae86ab 0x1ea23cbc335063d)) (q (w 0x1d6a3e2c7ad0a96 0x2a143b8475b8cfe 0x1eb42a487ab0eb6 0x1eaa3adc78d0f8a) (w 0x1f143d68a850a92 0x29c1c047c78f1a 0xd9c3b1870b010a 0xc3c19b892d0f4a))) (q (q (w 0x1eac1ce81f3061a 0x1f1c3b882390a92 0x19343e2878d0f5a 0x102a3adc75b0cae) (w 0x15343d043cf879e 0x1eb23adc7ad0eb6 0x15343d647638a9e 0x23123ebc7a10f8f)) (q (w 0x1d6c3ab878d014a 0x1f8e2a587ac8fb3 0x1f663f187d90f51 0x1b3415185e50f19) (w 0xd5404284450f5e 0xc243d183810842 0xa8e3ad8757061a 0x1d6c3ab80a90975)))) (q (q (q (w 0x1dc2054c2a30fae 0x39448b8a170efa 0x48c064847d0f4a 0x155c3d587a1014a) (w 0x2a43d484df0aa2 0x19fc2e8864d0cae 0x1f6411b85730d02 0x1d5c186830f0616)) (q (w 0x24fa054c7a70eb6 0x21437b81130192 0xdb420a84868613 0x164c13c85e48617) (w 0x1d0421d850d0156 0x28221aac19b0e7a 0x1d041aa87af0156 0x1f1c3d0868f0e7a))) (q (q (w 0x243432686890546 0xc3c11b85730cfe 0x1cec0cd87a7061a 0x1d6c3ab87c50ec6) (w 0x18b459c82f8861b 0x193c44382a2861f 0xc3452b8279061e 0x1e24054870b0272)) (q (w 0x1d5c0cd87a700a2 0x1f143b1873b0eb6 0x1cf4229831e8153 0x21432042a38666) (w 0x1e840db87a8861b 0x16d43d6854d0a96 0x452054c78d0152 0x452025c04b01ae)))))))) (q (q (q (q (q (q (q (w 0x2d1c50b431f9062 0x85a1aac64706de 0x6ac1f985cb06da 0x6ae4f889d5033e) (w 0x6bc15e8211030d 0x16bc5c842bd8396 0x1ed44c387e48703 0x10563f4854d0a96)) (q (w 0x1c22320cb7d0225 0x51c36586af025e 0x51e4268b8c825f 0x2e0a320c0d90c81) (w 0x275a0a6c14d105e 0x2a645ae868b0366 0x2e4c3c1464789c2 0x20443cd8769101e))) (q (q (w 0x1b3604284ba8d1f 0x298c13386f78e7e 0x7f417c8625115e 0x205441742678402) (w 0x1fa41dc85f5099a 0x11741b98457140e 0x1cfc58383330876 0x21404580970dba)) (q (w 0x23d2385c76905de 0x99c38581170c1e 0x2e443b481f311f6 0x1be2133c9ad05de) (w 0x1fbc39587150046 0x8e05487e5100e 0x17ac45c83a115c5 0x13340dd88d28c1f)))) (q (q (q (w 0x26bc06482bc8e17 0x9944618112857b 0x133c1ab8aac8e77 0x2d2440b8ab900e2) (w 0x1ef23abc463073a 0x1d5e22b87570f2e 0x2844ed8469102d 0x118c0d947578eae)) (q (w 0xb740e4475b8e7a 0xb76115879a8393 0x2af408a85e70b51 0x179e40887191616) (w 0x3cc05783870475 0x178455e872f0bce 0x25d40d285e9119a 0x189451086fd1022))) (q (q (w 0xbbc38c8115103e 0x189451085e703b6 0x1c641778115103e 0x2a41ad81a6815f) (w 0x1f3404686dc834b 0x1b72046c7e90272 0x293440741a78262 0x8ee44f80ae83b7)) (q (w 0x226a1adc5b50fd1 0x1786140808b0262 0x21f22f3c5b11021 0x1da4385860f074a) (w 0x1014099879b00a2 0x1c643de86dd011a 0x1092307c7e90f9a 0x1d8e1d083a5156e))))) (q (q (q (q (w 0x2ba2385c0970e16 0x18f23b8c2a7054a 0xfb432c45d38ba6 0x124c44a89f68c7b) (w 0x1e362d788108f13 0x2e4033802100c9 0x23dc0c6402187ae 0x2e633d873680cf)) (q (w 0xda43cbc2390e75 0x2a421f47a18f06 0x171605485c4887f 0x18ba2e3c0a90b8d) (w 0x2a4189462f8152 0x18ce05486328627 0x18ea3d1c0a911a1 0x2a42de463b8152))) (q (q (w 0x170605485c08b7b 0xba125c0a90495 0x2a4029402f8152 0x135605484d480a7) (w 0x2a0224ec0a90939 0x2a410747a58152 0x36e05480da841f 0x23d3c0a9170d)) (q (w 0x2a41d640018152 0x2a6054847a875b 0x2caa224c0510891 0x5121a7c34f0222) (w 0x44412941458986 0x2060c1808084a7 0x12e20e4c1830391 0x1074268447b8a7e)))) (q (q (q (w 0x12e64ac8070883b 0x26ba268c4490f35 0x203229fc09715ae 0x153440847a98b66) (w 0x2b823d6c7c10f57 0x1a444b147af8332 0x16d45c48785061e 0x1cfc0cc86c90f0e)) (q (w 0xfdc1a38af0861f 0x44c06487df0612 0x12a42434347810a 0x2dfc0e2870107ca) (w 0x142c59341c592c6 0x1b3c29286830aae 0x1b8418483f70592 0x3241a381c50da6))) (q (q (w 0x21441481131306 0x258c38e41c58e7e 0x1cfc0e286c30e36 0x207c45f88330b6a) (w 0x2c17c86250c52 0x27c104820d061e 0x82c3d780a50156 0x116a0e2c19910b6)) (q (w 0x8dc3698a570612 0x211c1a382b10522 0x27e43208625103e 0x9e404281bf0592) (w 0x1b8414888128613 0x7142da83f50612 0x27c005820b061e 0x8343d780a50156)))))) (q (q (q (q (q (w 0x6660cc885b0412 0x6640e2c26f03cd 0x1ebc05581f300a2 0x71602881c48333) (w 0x714469854d034d 0x4bc43a80510e1a 0x2940f980510332 0x1ebc055809f0016)) (q (w 0x2ac23441998b62 0x7160a78852834f 0x16f438c80890dba 0x159416185c30f4a) (w 0xbbc39787f70f06 0xac401682b28113 0x79e20382f6805b 0x9be140808b0f41))) (q (q (w 0x8e43d08aa10ded 0x180a184c3690f06 0xb243c6430f8056 0xbbc1308b910f06) (w 0x101e0428468868f 0x173c4d781130e7e 0x1e0c1a388df0c3e 0x1d6c5ae434786d2)) (q (w 0x9bc36e84e11532 0x8e41b48aa10e7e 0x25c420a445b8f06 0x11f407883e502d6) (w 0x155c02583a90b8e 0x24404281150472 0xd1c3de40f18226 0x1f7439781d101e2)))) (q (q (q (w 0x147430e867d0cae 0x9845c889af0e7e 0x189417a827b05de 0x237c30f85cf108e) (w 0x3c61b4878303ce 0x8840b5c0430f49 0x9fc13d80f10b86 0x45408982f503fa)) (q (w 0x187c42385cf0c4a 0x1cbc3fb88df03ce 0xe02078c3690f06 0xb2440882ef04c2) (w 0x8863c1851b01e2 0xd1e16681d70b51 0x199421189ff0991 0xe06312862b117e))) (q (q (w 0xea635b81490db1 0x10563df82870d9d 0x674090854b128d 0x49436e820913a2) (w 0x155e2a686ba8847 0x1e2a2b2c1251301 0x15345ac847f88fe 0x82411582dd0a92)) (q (w 0x6dc1d442dd824a 0x1ac435d85b70a96 0x159416e82050292 0x155c05684c30296) (w 0x2b4261856505ba 0x251a16ec14b0292 0x29742ee819d161a 0x2b426182dd12ae))))) (q (q (q (q (w 0x16cc56142dd8266 0x1cfc58883610753 0x21405380c90fba 0x2b457b89e714d6) (w 0x2b457a80710a9e 0xb7437580710a9e 0x153c0a5879b0266 0x153c35d82dd00e2)) (q (w 0x4ce0a482dd00e2 0x1c42a788530db9 0x1b620a4c133024a 0x1b742db854b036e) (w 0x4940a481210132 0x214c23640998266 0x26609981250132 0x4dc35d854d0d61))) (q (q (w 0x1c620a4c09911a6 0x6da0a5c6bb026e 0x4dc35b82dd8b6e 0x153c038854b0292) (w 0x1c522abc0990296 0x152c038855705ba 0x2640a4814b0a9e 0x52609288528133)) (q (w 0x1534038847f0f31 0x52e3cd854f0a92 0x4cc2ac81490c89 0x156216ec4c30132) (w 0x52626181330292 0xa8223fc7350e31 0x2b4c03a867f098a 0x1cfc1f6850b09b6)))) (q (q (q (w 0x2d441af80850142 0x24b41db800f0472 0xcdc00a819d00ae 0x130c09985590186) (w 0x153c03885130e0e 0xa860a482dd08fe 0x136c11c841b0e7d 0x3c285876f0142)) (q (w 0x2d4400a819d150a 0x112402b8337125a 0x4cc2ac82a10272 0x1c41ce851b0986) (w 0x52416e847f0a9e 0x122c2a6847e801f 0x524261800f0543 0x1dbc09c8706801f))) (q (q (w 0x1c7409c879e898b 0x8a417480868a27 0x2d439f42298536 0x31c04280a104f2) (w 0x2d440c3801f017e 0x15d420984170b06 0xa6c0f2807d024a 0x61c0c78054816b)) (q (w 0x13140f28583016a 0x148a02ac6051266 0xeda05ac2090326 0xba42d681cf001a) (w 0x11fc02a80b5030e 0x24cc30282070412 0xc5c26183dd0536 0xbac08740558636))))))) (q (q (q (q (q (q (w 0x116406340b58072 0x2284472418f8552 0x21413441cf856a 0x2934099883c83cb) (w 0x203c36e87e9050e 0xe44469429b8ed2 0x38c11b8157036e 0xb5c10882b90192)) (q (w 0x133c56285391492 0x8462c48a710396 0x1a9c11c841f124d 0x23c14381bf0e26) (w 0xaa65c280c90422 0xa6c3c183a109c9 0xa6e2c480ad0f7a 0x24f43b988450b21))) (q (q (w 0xa1c2c4829b0a9a 0x844154834d011e 0x8462d980510b72 0x1a2420889d30b25) (w 0x109432788bf0c26 0x84427085030642 0x2d92108c287011e 0x846108873f09c2)) (q (w 0x27942cb85810411 0xa6e0ce8aad0672 0x76e49e854d03b5 0x1c2154cb770ed1) (w 0x13d42b742b58bca 0x3641cf878a8573 0x15343ee42e98592 0x22c39d42eb8f66)))) (q (q (q (w 0x124c3d58b94862f 0xa1c18b439185d6 0x7560ea85e4862f 0xe8643c8931056d) (w 0x147218bc239062d 0x2a21eec8df10fe 0x12c4c984138f4a 0x1ccc3fe85cf0cca)) (q (w 0x292c15b404b8926 0x105e308861f10f2 0x107e0df841f0ca1 0x13963c780d90edd) (w 0x13d60cf83390a15 0x140e11282230c89 0x966050801504b1 0x26ea291cadd0e0d))) (q (q (w 0x108a29cc3070456 0x29742a780710456 0x4cc36e81330986 0x155e0db80708847) (w 0x1c2211c6670845 0x16cc1764559965a 0x15d631081568acb 0x25340d98525040d)) (q (w 0x1ed43f284d30ea2 0x8ac3f4854d0a96 0x16e452e834f0da2 0x15643338423024a) (w 0x17a1a7c5b90846 0x31400f83730076 0x8bc00f82a70142 0xd3a211c125069e))))) (q (q (q (q (w 0x494183877f0d36 0xb8c0c344d3869e 0x134e21184d305c2 0x26722acc22d030d) (w 0x1564152807b0142 0xd3c2698423024a 0x242c0968a5e8847 0x2cec21a447188e2)) (q (w 0x18143f344d3968a 0x1fa42a7854900e2 0x5b4238812d0ab3 0x55c2dc834f0846) (w 0x181403845818846 0x1c64473854f0b07 0xd3c0b684710b02 0x24922c0c5b90846))) (q (q (w 0x1c5a2c9c71b123a 0x164c2a484db0a52 0x128411c85b70e32 0x7840f7804f0a46) (w 0x14402b82e505b2 0x16e438885810582 0x15920f0c4230dc6 0x7842c0842304e6)) (q (w 0x1f9426789ba83c3 0x1fa42a487e70a96 0x16cc1768157025a 0x108c2c081e108e2) (w 0x4b40ab41ef8b72 0x7bc2ac81e10846 0x4b437e41e18b72 0x2a2a0f7c7e90e32)))) (q (q (q (w 0x164c469870f09b6 0x1c5c38d82390aea 0x1c1c16784a10a92 0x7bc02880570e22) (w 0x16cc02785b702ae 0x1f92139c4230b72 0x153c2a580710cea 0x7bc0ab8273025a)) (q (w 0x14e2096c5b90846 0x4b40f7812505ae 0x108c1a781e1054a 0x5fc119412d8b72) (w 0xa9417083070306 0x16e40968521024a 0x20c39e41e1869e 0x1c21c40838976))) (q (q (w 0x2f4060843107f2 0x1ae2060c0a10632 0x234c2a486d1026e 0x284234875711b6) (w 0xfc0878399094e 0x1ec15281e10182 0xb840928183069e 0xfe2dc812d0a42)) (q (w 0xfc1f384df0371 0x14640878005155a 0x28418c80c1017a 0xb840f085b70b66) (w 0x5fc0c182a500f6 0x4b4290834f024a 0x6c0c3403f8b72 0x10da00dc0a10d36)))))) (q (q (q (q (q (w 0xf41b980bf000e 0x49408780a10036 0x16e40968521069e 0xb8c00d403d807e) (w 0x14841a78125007a 0x6e01f85b9025a 0x7623080a10039 0x14841a781250862)) (q (w 0xf600d85b9025a 0x1fa41ef83710831 0x23c40f684328183 0xcd40c08373097e) (w 0x5fe00e84ad0142 0xf40bf80990181 0xd3c09285210036 0x1c7200dc5b9025a))) (q (q (w 0xf63f686bf026e 0x1c4060c0991659 0xb8c09283070a06 0x4b4290803f030e) (w 0x4b4060403f8b72 0x89c0c840c18b72 0xfe01f80c100e2 0x1ed2060c12d0131)) (q (w 0x152c2a687e50e7a 0xfc05d80c10fd2 0x6e00d85b9069e 0xd3c00d81251119) (w 0x11e44c689208037 0x1abc09d86ec807f 0xc6421840c1967e 0x199c00d895716c6)))) (q (q (q (w 0xcc40508862825b 0x4b425485d5024e 0x182096c6670036 0x4bc20581378076) (w 0x136422e81270277 0x199c00d8125025a 0xec0868168825b 0x6f400380cc821b)) (q (w 0x16d4235812d000a 0x49409b8372819b 0x4b6322801516c6 0x6c33380cd12ae) (w 0x61c198835c826f 0xe601d8039042e 0x2fc062807d00c2 0x28400a813704b2))) (q (q (w 0x3344ab8b630c8a 0x336333801b024a 0x4de092801500c1 0x191426c83190511) (w 0x199c00d8125026e 0xa2400c8060826f 0x4dc4ab812f09b2 0x66333801b024a)) (q (w 0x255c26c84b7053d 0x334333801b024a 0xa24081801c80c3 0x1f401c401d89b2) (w 0x5412c80c5017e 0x184050801d0c8a 0x199c00d81250032 0x28400a84d28033))))) (q (q (q (q (w 0x49400c81270252 0x1f9200cc6670036 0x13143bc401d8a1e 0x117400d812c8073) (w 0x62030c6670032 0x49c09289570276 0x40e333801b00c2 0x216c1ba85430735)) (q (w 0x8c40c3810d01da 0x5c00280650102 0x17b401d846b0206 0x4bc2d884530816) (w 0x640308957024e 0x199c00d8125019a 0x4bc4318644800b 0xc00386670036))) (q (q (w 0x255c4ae8586802f 0x1c0018017002a 0xe00286670036 0xd22003c9db102d) (w 0x137c28489e3142a 0x2c0048b5d138e 0xfcc2078631000e 0x114c2d8870d134a)) (q (w 0x161c1ec83d70512 0x49c09785b507b6 0x14333801b024a 0x82c0da81de800f) (w 0xf4c40b40178412 0x28405f807d13b6 0x14001812508ba 0x28422e84d3000e)))) (q (q (q (w 0x1e0018125000e 0x10dc00680170691 0x2fc03e85f50916 0x140928259018a) (w 0x2843228b630006 0x6c333800712ae 0x6c40c8823c8033 0x43c12b8187036a)) (q (w 0x49405d83e1016a 0xdcc1ca842f16c6 0x118c00286450b76 0x1c33389570032) (w 0x131c1fc40618036 0x2d8c09280bd01f2 0x2f403d894312ae 0xc092842900c2))) (q (q (w 0xd4c21780a116c6 0x16ec1b98393064a 0x64231800508ae 0x6c003866712ae) (w 0x10e419c88168007 0x115c2fa80a10006 0x1c32289570032 0xe002801b0cce)) (q (w 0xeca002c5130fd9 0x10ec39e40078bea 0x2d7c2a683c68033 0x18623f87e88037) (w 0x1852007c00f0fd1 0x152c23f40658346 0x4d449a401d803a 0x5444e040818ac2))))))))) (q (q (q (q (q (q (q (q (w 0x2d6448c8b52816b 0x2ee261879915e6 0x219c117801f00bd 0x49405d82e305c2) (w 0x1f6c56c82ba80bf 0xd4c10b8409090e 0x1d9c001873f00c6 0xb6c3c082c100a2)) (q (w 0x219c11782e7101a 0x202c05d82e305c2 0x3ec01d80c7031e 0x7c02f81050202) (w 0xb841718867054e 0x1eea00fc0bb024a 0x8ac47d405f876a 0x15343dd4063860e))) (q (q (w 0x7c0928062817b 0x4943bf40638176 0x18c1528867045a 0x7e05d801f02da) (w 0xb7400f81330db5 0x18e221831c803f 0x1ae409f89190db5 0x7c37d86c50286)) (q (w 0x2ee0ac8852803f 0x482062c0630f95 0x1d6c05e40c780da 0x2f654b84e11012) (w 0x16cc56c80630c95 0x1443b38097003e 0x1f2c3ed80bb0e2e 0xb2c03240cd817a)))) (q (q (q (w 0x237c1a38269163a 0x228c46685cd0cbe 0x2a842f485eb103e 0x19611c8097135e) (w 0x185c16680f70625 0x1e2076c2930c2a 0x10f422080ed0492 0x9a458e84c90346)) (q (w 0x23342e6865f124e 0x8e42f485eb103e 0x15ec21e85f880f3 0x69400040ed87d2) (w 0x9a42658201074a 0x1a7c34e86130cca 0xb342e2817a81ef 0xc74142827d1222))) (q (q (w 0x35403c899f01ee 0xbbc056806501a2 0x8e42d9880d01da 0x2f43e580970f02) (w 0x1443b380bb0e2e 0x19639687f3003e 0x18443328b1d0639 0x8e400f8065138a)) (q (w 0x1c5c02887670f02 0x19605e87cb0176 0x1de266833d00ed 0xa404b869510c2) (w 0x19943268aa11196 0x18c11c89c50c22 0x1e0400f87f30e5a 0x2ec38b80510ece))))) (q (q (q (q (w 0x19424f80bd0f96 0x312014c5b3101a 0xee402f4063817a 0x109426683210746) (w 0x17ac40f88b90cbe 0x17f4033405f803e 0x9a40d182010b82 0x1dc21240678c22)) (q (w 0x19c326866510c2 0x17c4d780d101aa 0x1f2c04b801f00c6 0x1cb405d8717017a) (w 0x1d9c3c082390fe6 0x2034032849f00a2 0x133202fc0290b66 0x12743d38425067a))) (q (q (w 0xb2c2e44063893e 0x18c02988df059a 0x22e432f82690346 0x17ac40f88a30b9a) (w 0xa402f899f0bd2 0x8e42d9880d00ca 0x7c3f9872d0f02 0x1d9c05e87cb012e)) (q (w 0xa605d871700a2 0x202c085848d1639 0x5942db82db01c6 0x2f43e58051003e) (w 0xc7202fc0cd0052 0x197c02f86fb06ee 0x1f2c00f89af103e 0x2ec38b80510ece)))) (q (q (q (w 0x17e05e85b3101a 0x20342c486471011 0x42a032c31d0b66 0x128437d816505b6) (w 0x17c0648065091a 0x14401485b3101a 0xa419686da8053 0x152c108880080bf)) (q (w 0x16dc405805f1012 0x1443b380290db6 0x7c2d082128053 0x1ea43e588f70052) (w 0xa42bf40659686 0x17c5a187bb00ca 0x17e30982648053 0x1f4a014c02911f5))) (q (q (w 0x1bcc3c787e111fa 0x19e0d7807080cb 0x36437883a70a7d 0x1de3ef87bf07da) (w 0x1e4203cc6330cd9 0x13dc16f40ad8162 0x124c1f68577005e 0x2b7c32f890d117e)) (q (w 0xfb42498b4e8163 0x2f61118b8e8177 0x17fa062c98b00e1 0x1f4a066c18d0b8a) (w 0xbc41de40e3906e 0x176a07bc92701db 0x14c0f340f99042 0x1f2207dc2c90d1a)))))) (q (q (q (q (q (w 0x28aa080c97b0886 0x2a44cb4103936a 0x25c1f680d90ff6 0x232434384430882) (w 0x1b5c3ee41058e7e 0x3e607c82bc8217 0x184c2e880f713f1 0x25c46340f78c5a)) (q (w 0x24d41808718821b 0x2bf2093c7090e36 0x15443b34129812e 0x4be2e08ab2825b) (w 0x1e1209bc28909b1 0x28c203bc09700ee 0x5c2f2413b8592 0x4fe1a2811a802f))) (q (q (w 0x5a0a1cabf0ff5 0x21400bc19b03aa 0x204c16488de82cb 0x18620b4c79d0ed6) (w 0x28c4f5417f810a 0x6140b381e88147 0x59e41485e91146 0xbe432881a1027d)) (q (w 0xb0c025862b0c22 0xa0c1ee873b058a 0x1ccc3fe876d0472 0x3642ad839f0926) (w 0x4fe16483dc8097 0x36402587ed0ebe 0xb240bf81668097 0x6439f416781b2)))) (q (q (q (w 0x1d645c987c08033 0x5fe3c587730f7e 0x1a020c0c0a315d5 0x36446741838cd6) (w 0x22c36f418587da 0x10ec3f5897f06e6 0x8e41418b9e8117 0xed20c6c8c90886)) (q (w 0x110c094418f9432 0x7dc0b380708343 0x20a450f86f682cf 0x1dac0b4861f0b9e) (w 0x28c413416981b2 0x66c2a686bb05a2 0x1aec4bd82d08147 0x28c1a441a58a9a))) (q (q (w 0x5944bf40a3834a 0xd8a0b2c19b0302 0xfb42218367061a 0x594444873f09b6) (w 0x28c3df8ab900e2 0x2d7428d83c101b2 0x2ac00b40a384c6 0xeac0ec81e282cb)) (q (w 0x1cfc5b9897b0c1e 0xd24088854d02ca 0xd9c1868afc834b 0x59439f83ed0886) (w 0x7cc08184db1556 0x98c0d283c30f7e 0x28e35382eb0146 0xc7c226821b114d))))) (q (q (q (q (w 0x2e5a023c0470c46 0x58c21a83f9081e 0x43c12e8584834b 0x115c29e803b0b5a) (w 0x1aec0b181a506e6 0x12342478491008e 0xb0c042873f073e 0x1b741608865058a)) (q (w 0xf7422d87a11542 0x1da45c882a904de 0x153452d80d90222 0xee2798a5b0096) (w 0xc7c0a680430825 0x12b40d286b1043e 0x10ec2268085065e 0xb04163873f0f82))) (q (q (w 0x4fc180873b0d9e 0x8e418b83dd0dae 0x1c9c3df8759159e 0x44401d87bd0f6e) (w 0x98c05186a701b2 0x15342f3403b85d6 0x16c43e0404782ce 0x1a9c02381670097)) (q (w 0x4fc2f340478076 0x11c35380d90ed2 0x28e52d854d0076 0x1efc3ac813f0095) (w 0x11c35380d90146 0x16c43f0403b8076 0xee01d82ea808f 0x12e21d873d1649)))) (q (q (q (w 0xc0413c8a771711 0x1e143c187790096 0x138429288ea8147 0x1c2087c9cf0206) (w 0x153c4a581638332 0x28e01d87830146 0x155a0d2c0ab0975 0x6c640781af8a9e)) (q (w 0x1fa439f897b0309 0x25ec12888288373 0x5c0b280850e7e 0xa3c0d641bd8fd2) (w 0x5ec1a1834111c2 0xb141618a1308ca 0x14ec2e285bd0f46 0x123c24880930a66))) (q (q (w 0x7f40ff82010092 0x6e41f6802f15fa 0x80c0d2873f12f6 0x1cbc3fb81bd00e2) (w 0x3641ce84f30fd2 0x6e639e873e835b 0x6f6180843b0886 0xec0d881af0359)) (q (w 0x6bc3ee41ad8146 0x179a0d6c03b035a 0x66427041af82ce 0x6c62a780710206) (w 0x6be0d680a3035e 0x157452b82790b1d 0x20cc2b785a5046e 0x189c314890d119a))))))) (q (q (q (q (q (q (w 0xb242bb89f90c4a 0x136c35987e1043e 0x1c4081810f0b62 0x6bc3ef87dd0a9e) (w 0x28e01d80a3035a 0xec3b48b910611 0xc043bc410f8146 0x6b602587850902)) (q (w 0x17bc436816b1051 0x8e42e186850d02 0x2a8437b873a82d7 0xb14161816b04fe) (w 0x364279821f03ce 0x2a44082416b8472 0x1cfc1f6812906ce 0x4163b582390fd6))) (q (q (w 0x1cf419989150115 0x5ac35e882d020a 0x1dac0b4880b0b42 0xe7427987fb0e62) (w 0x6b406c854f0a92 0x22e01d80a3021e 0x124444e853b1425 0xbc32f80430126)) (q (w 0x2324512818515fa 0x4c1e6873d0e7e 0xa0c41285610e42 0x6b406c839d09e6) (w 0x6600c83008087 0x24e35586b50dae 0x63404b8b2f0ebd 0x20a404284bb0e7e)))) (q (q (q (w 0x1894315881f0cca 0x10c049821f05f2 0x10e0d680d90222 0x17d4374807d1435) (w 0x2bf40c7828d010a 0x20c39f88c907da 0xa0c4bc88250026 0x1e5a049c0d904f2)) (q (w 0x1cf425d8013010a 0x4a4180875e830b 0x24c0c2873f031a 0x6b406c808b0086) (w 0xec088810f0a92 0xa0c00c40438146 0x1f743e9875d0dae 0x28c01d80430fbe))) (q (q (w 0x10e277873a8033 0x22e3c285b102d1 0x24e39e8333079d 0x34c2138447025d) (w 0x26bc04b886101ae 0x22fc049873f07da 0xbe44a58625103e 0x1c8c1ce84f3043e)) (q (w 0x109c138864e825f 0xc8439f83ed012e 0x1ab41eb83b50546 0x22c3a98481025e) (w 0xec0518019021e 0x22c1418068821f 0x117411c80428117 0x1a2021c73d0026))))) (q (q (q (q (w 0x22c021873f12c2 0x28c01d810f01b2 0x226c02340438032 0x1d7414182a30f86) (w 0x6402187770fbe 0x1c200cc03b0146 0x10e55c803b84ee 0x29341648a3100ae)) (q (w 0x203c36e85b11022 0x1fa43c183690fba 0xc09881390e7e 0x153424540478032) (w 0x11c00c81110117 0x1a5c13c826c8147 0x243452b862d0d12 0x15b416482370d02))) (q (q (w 0x136c49e87c106ce 0x1c43df81030b62 0x1a942a7854d1556 0x64001873f07da) (w 0x40e17580a3008e 0x16c449e813b0f81 0x1cfc35280d90a9a 0x40c02b82eb0006)) (q (w 0x11e00c80470146 0x444322892b12ad 0xd7c32687488147 0x1954493847d0c22) (w 0x28c02b8825012e 0x2da45ad80e307da 0x4e439f81110072 0xe602380190006)))) (q (q (q (w 0xf1c051c0210db9 0x44412981b1024a 0x6401c80470262 0xf1c0518b0a8207) (w 0x8436440a3824a 0x244c1d8410f8d5a 0x1cfc04085b1124e 0x20602b82390006)) (q (w 0xed421d832b026d 0x36404083d7031e 0x25c05180fd021e 0x4441f6810300ae) (w 0x4ac09a873f024a 0xe7400c80030262 0x1b4a040c039008e 0x20454684ed0042))) (q (q (w 0x49409880470072 0x1cfa00cc1110032 0xc5c36581a10106 0x1e3c3c884490eaa) (w 0xe646a876f09ca 0x2a842f4858b0171 0x11e39f8129143e 0x8e42a487990126)) (q (w 0x235401c84490eaa 0xe63b784e50f1e 0x1e62040c01909a1 0x1f42a4822900aa) (w 0x124c1d98007000a 0x12344ab86450f22 0x271453f866e800b 0xb341b3861302f2)))))) (q (q (q (q (q (w 0x29d451885490d02 0x142d8879f0aee 0x153c509807106be 0x15c11c8655146e) (w 0xfb446a839d0102 0xe4001873f0082 0x13943b7879d0f36 0x6439287930f1e)) (q (w 0x132a002c4f30222 0x172a003c3bb093e 0x171c24e40198616 0x6ac021808c8073) (w 0x1408880c9113e 0xa4453b86dc8083 0x207c31282f904f2 0x66c4f580850226))) (q (q (w 0x106020855b00e2 0x104106855b14f5 0x2502020ca5b0a9a 0x1cfc4ed83390876) (w 0x67449389c5010a 0x18a403888af1066 0x10e17c8ab90c4a 0x184c43c8ab914f1)) (q (w 0x17fc0bc85730d02 0xf9402985c50cde 0x354068889f0966 0x1cbc28d81110192) (w 0x14240c8835680ab 0x2140ce833913b6 0x2a8439d80710e7e 0x10c10680550ab6)))) (q (q (q (w 0x1415487691722 0x1042a684f314b6 0x9dc36740418d4e 0x60439f40438522) (w 0xc0202ac7bf0886 0x1ef40cd80550086 0x2144ed40438f7e 0x96a02ac8af124e)) (q (w 0x183433d857307ca 0x17dc2fd81790236 0x86410e82c30b86 0x15431282f90a3a) (w 0x1b5c180873f0876 0x10c3ac8acf0472 0x1c9c3df8ab900e2 0x13cc02087bd0f6e))) (q (q (w 0x98c2dd86a70a36 0x10e28686088083 0xc4202ac54f0f05 0x1060028041036e) (w 0x99a040c0971135 0x10446b408d8a9e 0x3f602084d08173 0x3244bf89a71179)) (q (w 0x1cfc221809704d6 0x3f43aa80ad0106 0x1043c8879d0222 0x10600280b906de) (w 0x2b602081990785 0x218a05cc89b0f55 0x2e404284ef0672 0x3f602080690506))))) (q (q (q (q (w 0x2334077855d0b49 0x24f43e086270592 0x3f43de875902fe 0x2e6c02086a70b62) (w 0x16c402040fd815a 0x25c14180b88207 0x2043e040b980d2 0x40c05c8759159e)) (q (w 0x2e6c07e873f0d4e 0x142888041015a 0x106002851111ae 0x44424581390ad1) (w 0xf541d740818082 0x5408340ad8656 0x10c442889f500da 0x14040836f015a))) (q (q (w 0x2d8c4ab8003024a 0x1b608880410c8a 0x5453e85d7017d 0xf6c2c3807d032a) (w 0x56254842b09b2 0x6c00a84510e19 0x4ac0ab8131024a 0x10400189510222)) (q (w 0x14288806d000a 0x16002851111ae 0x563f9872d0071 0xeb200dc00516b9) (w 0x1c4c9863b0896 0x17144ec810c800f 0x79c31280d5115e 0x26e447d403985ee)))) (q (q (q (w 0x6e00d800509c2 0xc7c2e7820d082d 0x62c187404190da 0x22bc4238879056e) (w 0x1f6096876480db 0x2562040c01b1609 0x1cfc2218afd010a 0xa0c02040ad8dce)) (q (w 0x81a020c23901b2 0xbe410681f9083e 0x200c020806d0c4a 0x20740f9851b0fee) (w 0xa0c1ee82c50586 0x10611c824f01b2 0x1b645788470741 0x1a3426584910c75))) (q (q (w 0x189432f82f90ace 0x1cac225844d00da 0x1042a583010fde 0x8e414183dd0586) (w 0x36440e80ad0e9a 0x20417e8b23049e 0x87c0a640418036 0x1cfc4bd89de8103)) (q (w 0x24b444784af0642 0x21a056c36f122e 0xf8c20785330582 0x32407383fb095e) (w 0xfdc48b8177041a 0x1c0c31b8a170f62 0x14bc0df85270ca6 0x1df2043c4df06de)))))))) (q (q (q (q (q (q (w 0x245c50b864f0ba2 0x28a439f40ad815a 0x8e405686d70173 0x2c1440e80870e9a) (w 0x2c8c40b84df05fa 0x2a6400d81110082 0x15ac0f440418036 0x189c423889d119a)) (q (w 0x180a043c2c90c4a 0xac0e8806f051e 0x2cc04386990ec2 0x124c5518899027e) (w 0x7dc164857701b2 0x2b607f824e80df 0x2ce00d86e71039 0x1cfc059806f049d))) (q (q (w 0x15dc16480ad0886 0x205a037c01b05fa 0x5c403780ad86aa 0x10400d84df160a) (w 0x1be00d8b230a36 0x10600d80410eea 0x2ce00d806f0a55 0x3441a583c90029)) (q (w 0xfbc34c862701aa 0xa0c5c9813f01de 0x15dc37f807d0472 0x2ca402082c90166) (w 0x1bc156801b00de 0x16c40b840158036 0xbd2020c0150036 0x6643a6406f894a)))) (q (q (q (w 0x2a6440e82fd0506 0x36406584a280fb 0x135431781d70cb6 0x20cc2c7855d0696) (w 0x18a42738385108e 0x1a6403784030c4a 0x21ac03e83ef13ee 0xbf42bb8b050592)) (q (w 0x6c00a84c30082 0x168c015837c802b 0x1a5c08a82b71312 0x24342f785d10cae) (w 0xae24986810cfe 0x262401882850c05 0x174444e8651056e 0xb2c334865f0c26))) (q (q (w 0x124c11c8a39059a 0x5400d881a8063 0x28941dc8a16802b 0x21942a588ee8083) (w 0x4e400d8b2280df 0x844a2407d802a 0x494088840d0df2 0xf1a010c8170256)) (q (w 0x842a586dd0482 0x6c088807d102e 0x206c00a8131024a 0x247c15940158036) (w 0x860cf8ac88037 0x1f624684310475 0x2be44f8aef015d 0x17a4451859d0035))))) (q (q (q (q (w 0x2ac06489f1022a 0x44403e80af0032 0x204416485150a36 0x1340b280708033) (w 0x6627a84ff0032 0x9a40d181730199 0x6e11c892701a2 0x21404b84bb0e7d)) (q (w 0x1cf422a8298809b 0x18cc4ec407d89e6 0x13241f4833d06fe 0x20ec0a18425099a) (w 0xa44dc82028157 0xd2057c51109c2 0x16e4368403580a2 0x1802057c511015e))) (q (q (w 0x68c05540b380a2 0x173445c865f021a 0x25cc2f5881f1066 0x2ae11c8097133e) (w 0x43088665165d 0x606880d50036 0x20cc2d9893d0b19 0x26bc4bf85eb0ac6)) (q (w 0x1c2c39387bd0002 0x25c27980ab0222 0x6e0578ab91736 0x2cc00d84431735) (w 0x133200dc73f015e 0x2c940dd80970ec6 0x130c00d87730ea6 0x6e39f80af00a2)))) (q (q (q (w 0x1efa05fc5b904c5 0x6c05f40cb9682 0x184c52a401b815e 0x16441e086910bba) (w 0x21ca066c4c3107a 0x26dc19c89db092e 0x21400d8ab900e2 0x5e447140d5815e)) (q (w 0x1462003c66f000e 0xce418c8873044e 0x76c0668415136e 0x6c55c80710b66) (w 0x2bc5cd80510c02 0xb3453785a4819b 0x17a453f88a3119a 0x25fa073c11712e6))) (q (q (w 0x1c07383a500a6 0x153439787f71022 0x13cc5cd80d5019a 0x8e42d981db1556) (w 0x1e05780510c02 0x14e21d84bd15d5 0x14c2a684bd104d 0x6c26180070876)) (q (w 0x2fc05786a7015e 0x2c44d44007815e 0x1d1c464875d0a36 0x130c02887210ed6) (w 0x1f740d0880e8037 0x94400089ae80a7 0xe7405581290e52 0x110c0824001812e)))))) (q (q (q (q (w 0x15242a780010d0e 0x14439f801b00a6 0x1b72000c39d0986 0xda440783170106) (w 0x1f842bb87de8037 0x173c33d88290ade 0x62413486110c1a 0x149417f83570e82)) (q (w 0x16cc25d8085129a 0x8e400d854f00e2 0x6cc00984db09c2 0x13cc02880010e7a) (w 0xf143c34001800e 0x12c3c180138b66 0x1c00087850eee 0x1a2c3e040018986))) (q (q (w 0x16cc1c8839f0f7a 0x417580d91736 0x110c03b401b800e 0xfc1f289a480a7) (w 0xe441cf87bf0f82 0x10ec029873f0b66 0x2cc06c82390036 0x1a9c003800105d6)) (q (w 0x153c52180018002 0x8e4023401b80e2 0x252c19d80d90366 0x1f4a023c6a309c2) (w 0x100c03c40538b72 0xcfc271817906f6 0x14fc1b386f1169e 0x14c06c83ed0252)))) (q (q (q (w 0x14e11c839d012e 0xf9436a80a1130d 0x38c3f58367062e 0x6cc26d80930fa6) (w 0x13cc11c80530e7e 0x146c00d81f3073a 0x1c0008035008e 0x2fa003c00112be)) (q (w 0x23ea000c0070002 0x16dc00040078622 0x16e41d487e88003 0x1e0c40787dd146e) (w 0x14402b80070a9e 0x1c400080030e7e 0x126c32c401b8b6e 0x6c0cb89b8806b))) (q (q (w 0x11f428f8074808f 0xfb400f81010caa 0x1a8c368833b01b2 0x8e4001873f012e) (w 0x24ea029c05100ae 0x8240c9818715f6 0x2642ef822b0c0a 0x120a03ac1250fa6)) (w 0x151c0df852706be 0x8ac4168605040e 0x14402b80030e7e 0x778b66)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040437629277175839),(1,1761313),(2,9150643533478849101855),(3,120410416300206),(7,8671010169315599974433),(8,12215115830),(9,477901074679389892295711719482),(10,136352328269855),(11,127005875363990),(12,103679292538613051739979286886237274472051872540436482546269945887),(13,8523328113292034293791),(14,8486511185786644996129),(15,128649974784033),(16,127558852731063),(17,623991301299312499258460430386),(18,4649849668905177246855952763819621033412083729),(19,37782916774043986778521632),(20,128655813328993),(21,277626578289408836154760769051976008911356620353781778),(22,1414163272303001611),(23,17614339990117884059277381986131656736),(24,3936251688830839072994953282936045655409606682),(26,4612095891077415190557),(27,12618117929805699014681),(28,9318043108884027991865889510412403775380962664466),(29,102266863558702),(30,9298167906337228292129),(31,37783396389404198421544986),(32,871580820129416288927610495008),(33,70424393627088876133285920),(34,711647913478316047),(35,8523382164184613994527),(37,74961924220789191112073274),(38,1040445317067300887),(39,9298167906338033598497),(40,1581239),(41,614088989911119308004163592223),(42,12482723887),(43,12214255649),(44,1058472918306521134),(45,16711803063),(47,1950089428668399638),(48,1008911880251375649),(49,67797768039999964398932169738355474454),(50,623989487689375270816709279792),(51,129205167005742),(52,15100985398),(53,240187873709296282649447604250),(54,1022591367418737079345844994074),(55,69520319015320778973880379),(56,1425454),(57,37783396411920545747304477),(58,39050758167463378480668053914243514401),(59,39050656713317842436022481916493307930),(62,1121523315238363336),(64,4169401060404111015953),(65,127008023109785),(67,794795287732159825144460042271),(68,3772805504495305943272654243029002),(69,8265069192108837838881),(70,74961038587844394049863711),(73,1058472921126330575),(76,106112536551457),(77,12282232991),(81,557135586673847535387002806296),(84,14315123814493904920648),(86,1135036314150519003),(88,20771641868173960503573341986724528160),(90,118208171581585),(91,119307683184793),(92,129207314800726),(93,309514329630169990502728065046),(94,129205569708205),(95,13826007136),(96,7084252369418885275673),(97,123159195344929),(98,1058470170803527726),(99,116012369576095),(101,9150512885652033036366),(109,1824007880823816219),(116,1116978477548183583),(118,6368939089060496846576744915148846),(120,4422025841144512265602971390443551),(122,1008911880117420065),(123,71947000835532541952055006751979995158),(124,4766829299326549916224033975959583),(125,556722723762249358404312345969699800219679),(132,96718677764131256539545629),(133,539778430713542864487787716640),(134,11437373171306787553311),(140,117269494144196338226946082),(147,614076294640216583453972627486),(148,27506309415035393471152159),(153,6509830169),(160,12885426223),(162,83569393803297),(163,5111707020012651614580096152895518),(164,105563787370529),(165,105563854987328),(171,1277980),(176,138553901154417),(177,129207717257262),(179,571983611118188938019704406047),(181,1416180786877588071389649153561866605150634329836001419281),(182,869298093518168209),(183,8302025743848468324497),(187,130306356666570),(188,194620672491619),(189,14905419600110310195234),(190,117661637238967),(193,1670871199909281824),(195,12081004712),(203,127008828514511),(210,127008023109815),(211,14430101687),(212,277330306866150144393750085666),(219,136354945687727),(220,127008090218582),(222,571990864525631769989467275296),(225,75263749811297729922900116),(226,10671595673),(228,1058448728984494237),(231,27808651550404043046469658),(237,138555109785717),(238,1116998272919207993),(242,1396198901304148006),(243,19647258443769187041280026),(244,94905288935630121780789279),(247,1008893188419485729),(248,119861197529271),(250,777520038636113978410867761199),(252,3288653839),(257,1425515),(258,1008911879848984609),(263,34712057819312087065533747433459632737751801389090),(266,105565264421008),(267,14228750536),(272,4766906054934453950945543185498143),(287,11437373171306854801433),(291,1540281106246066198),(293,1824007879146070043),(294,240188176272891670371462545434),(295,15436824666),(298,29622040279825436851494950),(305,15034073184),(307,614080828111832955135581224991),(314,436943330768311068062866956005191537016864),(325,12214255646),(330,106393220434204796455190560),(331,37783101264017565484982304),(333,127008022847647),(334,675606471069343827),(336,8265069192108837707809),(340,102266796113971),(341,1008911880117485601),(343,981902929220288671),(346,1040432681274490926),(348,13651113089833116254247),(351,1414215499172503594),(355,7600923335263932358715),(362,1135009371148263485),(366,9664471073),(367,1540281106246066246),(372,34231515423619814515075923824446013471),(373,14631419994),(381,1058449279075868826),(382,16644882552),(384,36574175444400737622622240),(385,871575679870109442291643645984),(394,203424282624101),(403,1468229558850879559),(422,129207314800794),(424,127008761258159),(426,1135036313882026191),(428,26297162157928485549760526),(429,16711024736),(432,3394610785512998518806),(434,13356097706),(435,2150178081740865013046400839434271),(444,262473514573408822846990909450),(448,794823699591872109683300106262),(449,224307486441571),(452,13893214406),(453,614088081740830405415163560081),(454,130306826485965),(455,129206643695786),(456,1135026966690013277),(479,129207314800791),(480,123159127916625),(485,37781108803955435071840278),(494,36572404390320531703070746),(499,128655344132262),(503,37783396371375504717447200),(506,9150296712868308394014),(510,123705729720474),(511,8265123215508592926751),(512,1414215499172503607),(514,1008923974476628057),(515,14430101527),(520,11437526309087280939033),(525,2150178081741049480487137934950431),(526,8701708382996231855811773403160608),(534,136903762043084),(536,121510733349021),(543,14942407690241203429452),(556,136903761952921),(559,1121516168412782793),(563,8670987648019868377263),(566,13825671192),(567,1008925627905581208),(569,15503679534),(571,460560846853634004508767567904),(573,8670987630975357657242),(575,864777997390716961),(577,27506272463000450896314394),(578,130306826453197),(586,12765583798203610259485),(597,14430101663),(599,1139531116342493384),(600,1058470171944599757),(602,4464634533428104454169),(604,102266863534126),(606,127008090284185),(608,12765561280206345822237),(622,9150593953747551846433),(623,1884387),(624,1917155),(628,819738702582046743),(629,12618009845614806229017),(632,138554908508340),(643,1040455769877454919),(648,129208120205519),(651,1121523315976298665),(654,11806461178467179749408),(664,136351187288184),(666,2398324453952576544793),(672,8670987640872774353070),(674,702645111263453217),(675,138554371571884),(681,15705358542),(683,136354945687598),(698,5755947167477362286647),(705,129204227285038),(717,1544767111539646486),(734,213857293451274),(735,13960339607),(736,216056316706826),(737,14315123789751604543522),(741,986399382491603098),(742,3449143),(743,3514655),(744,3547451),(745,19647221536770239666298902),(748,8523404687681785553040),(750,106114617491601),(752,4611978784842451247129),(753,3514653),(760,14499591230488700059682),(761,10671538203),(763,3187043),(768,13825916982),(769,262473513392659557448776220682),(771,262473514573395310948597170186),(773,1116976274834137143),(775,8265105228602438516848),(777,3547447),(781,2810171),(784,4612231004014038671389),(790,3547457),(794,127008090284191),(796,11585118278274758623261),(798,37782326473742123073421341),(801,15503843530),(802,1008911880251637793),(804,1040449724308774976),(805,29319845736440270485192726),(808,1396148323836420134),(811,3514715),(812,37782326473739374294351901),(814,129205167054999),(818,3514721),(824,3911169165216524156938),(825,299616551934913580619228512281),(826,127006546452625),(827,114860719424487787185266717),(828,1135012671697158205),(837,4612231016111217016920),(839,792357796619728951528634843168),(841,1058470171944542378),(848,1139539913509298381),(851,13825949754),(852,119861197529238),(867,1062978719843835950),(870,127008023109655),(875,36574175444400187866800160),(883,118209983733935),(911,124825907809688310046449686),(923,13651113082135461191735),(924,10604191774),(925,16926990841650492131721238),(926,127008090284239),(927,1753174),(929,1445686270402904102),(930,1058472919649796142),(931,15704965174),(933,118208171548817),(934,15436529718),(935,10671571097),(936,1121523315238363340),(952,869296444452053104),(964,309514329630138468605683499040),(970,9335110967620082983114),(982,16913121404),(988,15436333086),(993,8043744286519219970071),(999,1117015867252736089),(1000,9298122867041077305433),(1034,105562780344367),(1035,1884366),(1037,15436611648),(1038,1884334),(1039,3383583),(1041,9150621011629736509529),(1043,1117015863091658841),(1046,129206509478033),(1049,3449209),(1050,113648325319798657569914936),(1054,36574286124865180886564896),(1056,8486484160886587252763),(1057,11812552750),(1059,3383611),(1060,129205972459695),(1061,1035907085978312785),(1063,129207784546474),(1065,10738720921),(1070,96723363430780763346690080),(1071,981870488190722141),(1074,864776897878794299),(1077,1884267),(1083,123705729663121),(1084,11437526296992653131814),(1085,11806479192865622130736),(1087,2629947),(1088,1445688469694595114),(1089,309514328670813196232205615135),(1094,118208238706841),(1099,29319845686869884500394006),(1101,37781330205429911982964758),(1102,3383643),(1105,3416379),(1106,2580767),(1110,4543799549295761414899856572866592),(1111,3383607),(1112,36574286084320138514333728),(1113,2629943),(1114,12987070831177165439005),(1116,3449175),(1119,3383639),(1120,37783396384898398025883670),(1126,3416445),(1129,13825720350),(1131,13825998912),(1132,136354542354552),(1135,1414163272303042586),(1136,3416411),(1142,1134992872366907451),(1145,113262583087151),(1149,1917102),(1151,128657894260832),(1152,1135030266030686301),(1153,138554371612844),(1155,15503851727),(1156,29621708116834920073412634),(1158,3383667),(1159,3039553),(1163,129207314800841),(1164,10671562897),(1165,2398324453952106733582),(1166,1135043456143368222),(1171,1396148323836420118),(1174,129207314800838),(1180,1135026963334570077),(1182,1135043459364593742),(1188,11208482970),(1202,14429708442),(1213,1117015867252408409),(1216,11208491167),(1223,120407261962397),(1227,27808651527870649867649046),(1229,9298217483321558614223),(1231,10551929453568162258958),(1233,10671570977),(1238,1884207),(1239,10551929453568162258970),(1243,15503589551),(1244,127008761307311),(1247,309514329630138468605683433504),(1250,11437373169657520209951),(1256,11812593815),(1262,102816552403098),(1264,1860102650487038022),(1267,87421711761553),(1270,127006076756127),(1275,11806479192865622130720),(1276,11806479192865622065184),(1277,1765467132109586471),(1280,14020088505352482938909),(1283,1058460275534569670),(1285,7896134288640320413774),(1295,86441553801713007995387935),(1298,12987052816778589241376),(1305,8707921672960638042284),(1307,36573400654127493898756127),(1309,1135036313881641130),(1318,138546586230896),(1320,12618117932005862875158),(1321,1135036313881682090),(1328,126457663193152),(1330,9298167939323516395550),(1332,12282224794),(1334,129665559276916373820473366),(1336,1135036313881764015),(1337,1135036313881641003),(1338,111830250545357214578073655),(1345,106390084321065885076029457),(1353,129206173704365),(1356,1917158),(1357,9150404801458388541468),(1358,1666395639909113906),(1359,11812519982),(1360,26296202859679909463449626),(1363,9298086840439994327101),(1370,10603585566),(1372,1687599),(1376,240186664156269352916145717279),(1382,113643491624268673533354039),(1385,13651032017342168522807),(1386,13651612981694099316791),(1389,67707742032707874103959633),(1396,98967590600816),(1397,9150512885652569923662),(1398,9150422813660022513722),(1403,106113543618705),(1404,16912449583),(1408,129207851770063),(1410,15436562490),(1412,16643981359),(1417,1916975),(1418,8670987648569691291822),(1419,108861315620945),(1421,7895909108658951888924),(1423,9298140883638609731611),(1424,8486484144393913065499),(1425,15436873824),(1430,15033172015),(1434,123705729720470),(1439,702645114417717281),(1454,1917134),(1458,127008761372847),(1462,136904701304985),(1463,8523382168583667310797),(1464,96722588789153246367678496),(1468,11409866798),(1469,7084369463005371957271),(1472,96722736381093845670412320),(1474,15503581354),(1481,96718677800160054364004384),(1485,16644685944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521637 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x126433f843f14d9 0xb7401e8a3714ea 0x4442d9807709ba 0xd9c27180d9012e) (w 0x7cc029851b07da 0x8e4001873f073a 0x5e4336805100ae 0x44403a83ed06ce)) (q (w 0xe74001873f09e6 0x14402b823903e6 0x13a01ec0530a36 0xffc07485b30aea) (w 0x14402b8111007a 0x1e0c0098778807b 0x4e3c287770096 0x106c088807507fd))) (q (q (w 0x14c01e851b09b6 0xc39f80130472 0xe74028800100ae 0x16dc023801b03e6) (w 0x6e55c80138b72 0x413186750131 0x16e400d80710026 0x80c00f88fe8003)) (q (w 0x6e01487e68027 0x2a6200fc365076d 0xd3412740298002 0x406480d9102e) (w 0x26bc05c403d8052 0x6fc15b861f0b9e 0xdbc26f82390a5e 0x144000874d102e)))) (q (q (q (w 0x1a2c14e803e808f 0x152c11c88070926 0xbf459180850b66 0xfe028874d0b6e) (w 0x9a40e985f113f5 0x228c2e688df056e 0x17a42f5828504fa 0x1cac01f81130e76)) (q (w 0x8e40f9854b0fde 0x16dc17e80510e9a 0x13e40188294807f 0xac2b8856f07ca) (w 0x146c4088a4d0926 0x2143fb872f0472 0xe740f985b30122 0xbf4401824f102e))) (q (q (w 0xae028874d0b6e 0x228c15b85b314e5 0xfc01581130bd2 0x137c1278b23017a) (w 0x11c028874d0472 0x20740008029007a 0x16cc4cd402b8002 0xa426f8003102e)) (q (w 0x1da018c02b0002 0x207412780d909be 0x40148099102e 0x459180310056) (w 0x62dc8001160a 0x1b7420884fb006d 0x19c456940298a96 0xdbc06387948057))))) (q (q (q (q (w 0xde4c083e68063 0x1ab43c38a830f05 0xefc090403d8eee 0xdc101801a807f) (w 0x153c2ab8714808f 0x42db87190a96 0xfe01f80468097 0x6e438a404b8096)) (q (w 0x1a2c2a5843b0886 0x1c6c38c871d14ca 0x438885b70b66 0x25ec017404f8096) (w 0x1cbc1ce82af0e7e 0x1f743f488110926 0xd7c0df848280a7 0x1cfc1db820b00eb))) (q (q (w 0x484157800b0012 0x93c582811f0192 0x153c0294077903a 0x1dc27981b700e2) (w 0x16dc027804b0a36 0x11e02780470b66 0x11c025c0010515 0x144025404780a2)) (q (w 0x13e02388168097 0x1c2029c00111a5 0x24655c80798536 0x14241e080431735) (w 0x214c00585dd0f9e 0x4840388091033a 0x14c2d98ab903b6 0x98c02785b7008e)))) (q (q (q (w 0x26dc38a4043808e 0x153c2a5830500e2 0x11e00087190086 0xdbc1d9891707c5) (w 0x1e14250868a809f 0xd52048c7830f0e 0x8fa04cc5b31602 0x2863ef86d3050e)) (q (w 0x208a048caed0121 0x201a055c43b0e7a 0x19a42e8824f0cee 0x1984466865f113a) (w 0x2ce2ec873c815f 0x55c0558303015e 0x227426040ab8a96 0xc0c308865f0142))) (q (q (w 0x2ac39f87cf083a 0x2860ab80911272 0x203c40886210fb9 0x2460ab80910142) (w 0x1cfc03ec45f00f9 0x1ab41e688ad0143 0x2bc26540ab960a 0x2be49c884b0df2)) (q (w 0x11143e8863d0da5 0xba05cc9391636 0x180a05ec6f30dca 0x249c134857d0346) (w 0xac401685a70a6e 0x1b4c1678a01011e 0x2f426082390fc2 0x19fc34e889d062a)))))) (q (q (q (q (q (w 0x107432f86110c3e 0x1f439f80b90606 0x152c0558239015e 0x2ae49c839d0a9e) (w 0xe1c019844f0c0d 0x3cc24a88b51402 0x178c32b86650d2e 0x18e41f5861f108e)) (q (w 0x1f741678659019e 0x1b7435d86fd1022 0x2ac3c187f70552 0x2642d989390122) (w 0x56428d839d00a2 0x10c023815302ba 0xfb40508b228067 0x240431086590fd6))) (q (q (w 0x2643e985b30fda 0xcc3bc86f50472 0xce021804702a6 0x138447d89b910d5) (w 0x14c019c0330036 0x2bac2a68826808f 0x1cc14386e080a7 0x55c0298b9b107a)) (q (w 0x16cc35385b703b6 0x5741e0815302b2 0x98c0198043008e 0x13ac3f040338066) (w 0xae42c740438dc2 0x11e11c85770ca2 0x1c2029c0eb023d 0x71c03840738456)))) (q (q (q (w 0x2660e580708123 0x732055c19d00e1 0x89403840af83e6 0x2f60f985408173) (w 0x1c2063c46700e1 0x7cc51940cd93a2 0x3560f98b14819f 0x1c2071c51700e1)) (q (w 0x26dc03840e796ca 0x3be17d807081d3 0x1c2079c47b00e1 0xd4403840fd970a) (w 0x406424807081ff 0x1c2081ca7100e1 0x14c403841058cba 0x43e4dc8070820f))) (q (q (w 0x1c207cc0f900e1 0x7cc00941118dce 0x5e00b80708027 0x1c2003c1f3000d) (w 0x7c0384037806e 0x1b60368070803f 0x1ee2038c0030e7d 0x247439b41158002)) (q (w 0x2c4968076822f 0x45401981250242 0x49401b4077902e 0x155403b81150066) (w 0x266a01bc0770036 0x1524001801b032e 0x1a2a00dc5b30e32 0x110c469801b14ca))))) (q (q (q (q (w 0x1c4438c871b0e3a 0xdc01980710002 0xfa000c5b30b6e 0x6e0008033024a) (w 0x2ae416e807301d1 0xfe01b8033017e 0x124c1b0401b8036 0x25ec40880c9010a)) (q (w 0x153c08f8af70fba 0x6c038800305ba 0xcc09285b30aae 0x2cb401b85b70002) (w 0xfc01b85b70aae 0x1ee2000c5b90096 0x5ea00dc001002a 0x3454f403381b6))) (q (q (w 0xecc1db803100ba 0x1a841b780d5009e 0x440d403189be 0x22fc014873e806f) (w 0x18944b2874f115e 0xa0c1ee82f50192 0x2c5c41384cc8053 0x484006814f02a2)) (q (w 0xbe410680cd153e 0x222006c6250cbe 0x21e449380dd0316 0xb1400688af00da) (w 0x42a5802900de 0x26b459182390506 0x32403783dc8053 0x2744468123029e)))) (q (q (q (w 0x1b5c180873f1046 0x2c8c12780291006 0xa0c00d8001160a 0x2c8c42981448053) (w 0xdc014803f824a 0x205c17e801b0062 0x12e04285f28063 0x197c257832113c1)) (q (w 0xdbc0208917125a 0xd5401440418886 0x205c018803709be 0xc601f80368053) (w 0xa617e801b0052 0xde2e9804b07b9 0xfe141870111da 0xafa025c0e10699))) (q (q (w 0xdbc1a6801f037e 0x13e2d88028803f 0xeda037c15b10a5 0x2c39f8b7900ea) (w 0x93c06480a70012 0x2c1402583fd166a 0x92004c9ad102e 0x1adc37c8b210936)) (q (w 0x11c408400b900e 0x14c0af800b0a96 0x2434419801f049e 0x189c31488af108e) (w 0x2416a851d0c4a 0x206c40b8283073a 0x146c00089ad160a 0x2e014801b009e))))))) (q (q (q (q (q (q (w 0x7e26f804f0159 0x494014800900a5 0xbf400f801b0016 0x2102005c5af0013) (w 0x7e55080c9069a 0x93c064836f0b95 0x10dc0f488df0652 0x18940428463108e)) (q (w 0x27dc44d873f0db2 0x201c00f82c90bc2 0x8e400580090046 0x1ee440b80011036) (w 0x3c40df8692803f 0x152c40882c91106 0x137c005851b003e 0x206c5918b050472))) (q (q (w 0x7e3dc88170002 0x124c011c29703cd 0xb242a5824f1082 0x8840b080011036) (w 0x205c3dc801f06aa 0x2c0008b231036 0x26fa00fcb0509be 0x124c14b80270abe)) (q (w 0x962a588070592 0x21442384010245 0xb244fb889b0c4a 0x714075874e804f) (w 0x204401382810dba 0x205c1aa824f004a 0x2c1400f8b231036 0x2e26f800b0002)))) (q (q (q (w 0x2c8c40d81390f71 0x2c018800b0002 0xaaa004c0090b6a 0x2e0928853131e) (w 0x1e3a00fc0d706f1 0x7a2012c7910176 0x92014ca1f114a 0x17a012c709012e)) (q (w 0x1b843278281011e 0x2c7c03540318086 0xc40e286790e02 0x1e7c3f687e107da) (w 0x192a018c2390002 0x7143658b7b088a 0xc43c340438dda 0x4340fc89f88063))) (q (q (w 0x173c2e68625133e 0x11e30f861d108e 0x12e140808f1135 0x13e17a88b31389) (w 0x1c6c3888443024d 0x1f4c08587de80a7 0x1ae2ab800880bf 0x24039c00511a5)) (q (w 0x2403580790002 0x1c7c3a784e880eb 0x289436b883d0cbe 0x98c5cd82830886) (w 0x14c07089e70782 0x14035826111ae 0x1bf203bc0010012 0xa0c36b8865006e))))) (q (q (q (q (w 0x14c03b82631736 0x984353873f11ae 0x4004800500d6 0x324036800c806f) (w 0x2e6c141826313ce 0xb1419181a8801b 0x147417c82df159a 0x15e431688bf1066)) (q (w 0x20f4334865f0cc6 0x1ef400683c1144a 0xa0c22186d70e5e 0x8e427982631736) (w 0x235c01b805f00a6 0x1403586a70e7e 0x3613080090002 0x2e6c22186d708ed))) (q (q (w 0x17c1f6800d04c6 0x1ac39f88d7006e 0x1ca006c0750002 0x1e400480930002) (w 0x2e4a01bc00d0012 0x16c438e8117121e 0x1c6c39f85110e1e 0x14383870911a6)) (q (w 0xdc00680010012 0x242ab86a680a7 0x15342ab878a80bf 0x5544c7406b8f36) (w 0x4740ad86ce80db 0x174c0648085011e 0xa0c16386ef07ba 0x14740df888080e7)))) (q (q (q (w 0x1cc2a6886501fa 0x1cfc2ab806d1736 0x16c43d640738472 0x1d65cd80cb07de) (w 0x1b74274859b14a1 0xbac42980750a9a 0x9840aa85571736 0x9c2d8803e80eb)) (q (w 0x9e03a802711b2 0x16c454d80351025 0xa0c3ef83ed038a 0x1ac03980270c16) (w 0x24029805f0472 0xdc39f800d0002 0x21fc179400d84c2 0x2a7c0df820d0562))) (q (q (w 0x1ce438d402796f2 0xde0008009000a 0x401fc14904c5 0x2400680370aae) (w 0x76c25a846c80a7 0x214c03682eb0b62 0x4f4236405f9736 0x17c2ab815700de)) (q (w 0xdc2ab80530296 0x1c409280090002 0x9d41f7400d801a 0x14e02a800c806f) (w 0x17e00081410019 0x2ae2035c0b31571 0x2d437e85d30d9a 0x240028ab500d6)))))) (q (q (q (q (q (w 0x14c2a782830002 0x141a035c00d00be 0x108456a8acd0312 0x22fc486883310f2) (w 0x1b63128629115e 0x17dc0bc81fb04a9 0x147417c82c30232 0x13cc28d83ed00da)) (q (w 0x2ae2036c2830472 0x204403687dd0082 0x1ac39f897b07de 0x153c39787f70fd2) (w 0x14c004800d0506 0x1060068b0900be 0x1a3a035c0931571 0x1cfc2d88811006e))) (q (q (w 0x984141854f00d6 0x8e40008009001a 0x2c2402f804100a6 0x5245964037801a) (w 0x140068ab50083 0x1601b80010012 0x184c2e881f510f5 0x352035c2c90c5a)) (q (w 0x2a742b787dd09b6 0x2044526806b0d02 0x8e42a78ab90b62 0x34141800500a6) (w 0x2c2402f803700e2 0xb40154005801a 0x189404a8681108e 0x8e44fb889b00d6)))) (q (q (q (w 0x83c265400d8592 0x189432f869705ee 0xacc0e080328057 0x12016c8470562) (w 0x186c21340338b5e 0xf9416083210562 0x90c0e1825f0e8a 0x16542cc821700fe)) (q (w 0x2ac28240378a2a 0x14c2cb803680a7 0x6fc002800904c2 0x3fc21840378472) (w 0x25c1e58157006e 0xd5435382390f5a 0xf0201bc0330012 0x22d42658adb1232))) (q (q (w 0xac4250861f0cca 0x14e000867902ae 0x714236804b11ad 0x401b88d300a6) (w 0x98c073873f037e 0xd5435382390f5a 0xa8201bc0330012 0x61c13180370016)) (q (w 0x151c067852701c6 0x1400083551476 0x39a01bc0090066 0xdc1b684b1017a) (w 0x12f423640378012 0x1e446988d70bc2 0xcc00087ad0d4e 0x24002842d0ea2))))) (q (q (q (q (w 0x2400287511572 0xdbc057852c80bf 0x1b6288800880d7 0x3b43fb854d0f6d) (w 0x9fc0ba80d10072 0x11c02782b111be 0xb2411c851b0272 0x14c0df80fc808f)) (q (w 0x2c025846d038a 0x235c11c804711a6 0x1b413187ad0d4e 0x2401984f30002) (w 0x1ac55c40478e7e 0x17c035c04700a7 0x190a02fc0330a8e 0x1ce004805f06da))) (q (q (w 0x178423684630979 0x1a9c46b807591a6 0x1400080790f5a 0x1cc03580330012) (w 0x8e4164890880d7 0x3243d686a711ae 0xe5c5b783e50912 0x1ac1c68903090a)) (q (w 0x136c01980090002 0xde02f836d006e 0x2dbc55c405380a6 0xdc029838d1206) (w 0xde02f80330012 0x22012c0250f3d 0x106c3f04053821e 0xa5c01c405f8e3a)))) (q (q (q (w 0x3ec2b9806307e2 0x9fc32786690d02 0x1f0c02780f704f6 0x1f743ea870f0e52) (w 0xb2411c82610e7e 0x1c6414b81828073 0xe4014849315aa 0x8e439f84f30a36)) (q (w 0x1f4a031c2c909b6 0x17c03187110052 0x8e439f851b004a 0x149407e406389b6) (w 0x24321800900a6 0x3c406c802280a7 0x235c469839105d2 0x417582630f5a))) (q (q (w 0x8e01986a70a36 0x55a035c42d0c69 0x12c01a846d038a 0x1ac39f83ed0097) (w 0x1eb446b82eb0472 0x1400086a70046 0x14c01980370012 0x4e40a488d280d7)) (q (w 0x14c035826311ae 0x92c44b40538002 0x7140bd8707009a 0x1b2417b867905a6) (w 0x9ec140827f0c5a 0xf34040821f0cd2 0x1ddc3568493007a 0x1dbc3c187790f0e)))))))) (q (q (q (q (q (q (q (w 0x2400087230ef6 0x40a38710807b 0x1403e8008809b 0xe407d838280d7) (w 0x1f543f087d30e52 0x5ac35f40398fba 0xa439987fd1022 0x38c0c382450072)) (q (w 0x1ac39f8063004a 0x13cc28d8001009a 0xe7400285890012 0x14c416803d0472) (w 0x192026c033006e 0x32433c8901039e 0x10ec23780b7038a 0x8540da84f10b3e))) (q (q (w 0x140454f820d046a 0xe3c29381bf09fa 0xecc1db882d0002 0xdac18d817700fa) (w 0xf4026807d0e7e 0x20b401b8033000a 0x3d2026c00900a6 0x1343228205038a)) (q (w 0x1360298001105a 0x9c17a81890e85 0x9e3a5846d0502 0xa5c2e887f701d9) (w 0x132c3c489bf0cd2 0xe4416480270782 0x192417582630f5a 0x12c3d640278472)))) (q (q (q (w 0x1cfc46b82eb07da 0x1a9c0118239004e 0xcc004851b0002 0x9e00088d68047) (w 0x9c131813911a5 0x134011803f807e 0xaa025c0370002 0x110413d827f005a)) (q (w 0x8e4017843d001a 0x1f7405084930592 0x1cbc3fb879b1022 0x459680550a9e) (w 0x1400484f30a36 0x182006c39d0066 0x104000802d8a9e 0x2ae4006c001001a))) (q (q (w 0xde01b804b0083 0x2441b78a931085 0x136035804b806e 0x941f680350085) (w 0x8e4249804d0e7e 0x1dbc3c8879f0f1e 0x12c01982610002 0xf405c8842804b)) (q (w 0x12c01b80910066 0x265c22080a8806b 0x36409480970bee 0x17c38e83ed02f2) (w 0xf611c87fd0fc2 0xa4027827b0071 0xa6164873f0472 0xf40148583028d))))) (q (q (q (q (w 0x9439f803709e6 0x1341ce80350a36 0x400480330096 0x1fb401487108073) (w 0x24279851b0072 0xd4012804b0066 0x7940914029809a 0x79c31280c9115e)) (q (w 0xb24106818913f2 0xa4018884316f2 0xd411c804d0e7e 0xcc048804b004a) (w 0x1c0064025806e 0x1e403a4007804a 0x1a9c3d68ab911ae 0x240028033000e))) (q (q (w 0x1c55c80470002 0x940208022804b 0x1b40134007800e 0x4e400588d28047) (w 0x1c000802304c6 0x24407e400b80da 0x2c00680370012 0x1c000803e8013)) (q (w 0x1600285b50012 0x138408740079532 0x2c4c003800516ba 0xe243a84005800a) (w 0x118c39e40078666 0x2e05284b88013 0x36002801b0022 0xad200dc0050e99)))) (q (q (q (w 0x6f413c83f5013e 0x1c6438d87090e22 0x400a80050e0a 0x140084023801a) (w 0x4405280168023 0x16c006c00d0046 0x16bc00640238036 0x9e2888746804b)) (q (w 0x124c14b808713f1 0x1d74012876d0592 0x1da43af8705004e 0x1400087550ea6) (w 0x44006805b0046 0x15a006c00d00b6 0x36002800d0186 0x155c54c801b02c6))) (q (q (w 0x26b4006c00d0b6a 0x362a7800c8037 0x8e00080150e32 0x36002800d0ed1) (w 0x3401189ed0035 0x8e092809a8037 0x3600d805b0019 0x6e002802300ad)) (q (w 0x34000801511a5 0x1802012c5af002b 0x2982013c00d000a 0x9c006800100b2) (w 0xe0401d8a0a8053 0x5c04281130192 0x189440f81110e7e 0xbac164854d16e2)))))) (q (q (q (q (q (w 0x205c35388d302ce 0x640104017801a 0x183a00cc00d0f7a 0xbac00b801916da) (w 0x234c131881702ce 0x9c01487ad0d4e 0x2ae4012800d002a 0x5e0068b5d001a)) (q (w 0x3401389ed102d 0x2c0084017802e 0x2ae400b85b5002a 0x8c00a400b801a) (w 0x16002800b00ae 0x14045847f06b5 0x16d4000800b001a 0x6005801b000a))) (q (q (w 0x1659f80c10d95 0x41b784df0189 0x264000400b902e 0x460728000801b) (w 0x200ac0df0001 0x31c000401785b6 0x6e07780008033 0x2010c0f30001)) (q (w 0x19c00040238d8e 0x9e5c08000804b 0x2014c9dd0001 0x40c00040318202) (w 0xd60be80008067 0x201bc1050001 0x724000403988e6 0x607c80008077)))) (q (q (q (w 0xd2005c00b1531 0x16ac011403d834e 0xfe54c84df0036 0xfc020c0331531) (w 0x3454c403f89be 0x207c20381128087 0x9c00086250e7e 0x1ee43a6881b0506)) (q (w 0x41c06480330b66 0xfc0218a9909be 0x742d980408003 0x2c8c40b800109be) (w 0x137c02040018b5e 0x137c00c40018002 0x137c01e8018803b 0x2005c0010016))) (q (q (w 0x60058553007a 0x8c00d85ab0a8d 0x440068021109e 0x2e00084df1532) (w 0xdc11a805d0241 0xc401285b3076a 0x744218a5303d6 0x2a6426f800d0046)) (q (w 0xca000c0010016 0x454c84df0b62 0x2e4d680018072 0x2006cab50001) (w 0x200cc7690a9e 0x504000401b9572 0x234000401d8b66 0x7400685af0036))))) (q (q (q (q (w 0x8657c8000803b 0x281c48d83d11029 0xccc00487510dba 0x132a004c79b0002) (w 0x10f44cb8475003e 0xd6419f835b0926 0x14443ee83ed048e 0x207c47088b90cbe)) (q (w 0x25c4cf85e90bd6 0x1e6c13380090e7e 0x428d854f0fee 0x45898021073a) (w 0x109c45f802a8013 0x10f42e1832705a6 0xbc13f827b0882 0x1fa431f84931582))) (q (q (w 0x34c2da85bd0b82 0x1cbc3fb80010092 0x7e3ee83ed012e 0x1234249816f0fd1) (w 0x1f741f6801f132e 0x116439f80970a22 0x99c41686dd000e 0x7f43cd80450a6a)) (q (w 0x428d854f0402 0x24010839d09e6 0x2c4c005801d0036 0x19cc36e40078002) (w 0x2639e80830876 0x2439f897b0161 0x16e452687e90926 0x1cbc40785110fba)))) (q (q (q (w 0x428d85b70a9e 0x6c0038021073a 0x4589800b003a 0x6a003c019001a) (w 0x44d68007034a 0x1e003801b006a 0x26003802d0001 0xe2a005c54f03dd)) (q (w 0x1dc4574830700f6 0x4cc16e86dd02da 0x153c00987e90076 0x1442db800b002e) (w 0x1c09280010012 0x1e6c09880a28013 0x1c00d80010a9e 0x26b400485b90012))) (q (q (w 0xa2003c00d0002 0xedc28584e10a4a 0x1b02004c3371292 0xa0437086dd0212) (w 0x29c354400b90ba 0xfb41af824c801b 0x241c39f83b70772 0x26b200bc4ab066e)) (q (w 0x3e2a78013001e 0x1a009c1f10069 0x12ac01a40098012 0x5a004c0070012) (w 0x4400a87dd10be 0x26b43f480090192 0x1c000854f1572 0x3e000800f0013))))))) (q (q (q (w 0x1a00bc965000d 0x660048125023e 0x1f4c1b0854f0809 0x49409080850a8a) (w 0x5448080c900e2 0x6400185b30022 0x4003800f0012 0x24003812510a6)) (q (w 0x1e72004c5b10007 0x1e7c5bd878f1182 0xa007c1dd0d96 0x2c03440198b6a) (w 0x24f455388b08017 0x156c47987bf0196 0x408f81550012 0x77400b873f0006))) (q (q (w 0x16fa00bc0070032 0x5c091811f09ae 0x1c5348003000e 0x5c3a78006802f) (w 0x762dc8002802f 0x1c00e89a3002d 0xf5c2df8876802f 0x18a44198834803b)) (q (w 0x1cfc007800b0a9e 0x1400881dd001a 0x4009801d002a 0x1c00b80110006) (w 0x16e400c80090036 0x1c001806f0006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h55 h57 h59 h61 h67 h71 h95 h97 h120 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521637 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4153,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u55 Z1148 55),(R u34 Z2125 34),Z3509⟩,⟨(R (R Z509 u66 66) u73 73),Z1400,Z2311,Z3841⟩,⟨Z714,(R u128 Z1650 128),Z2636,Z3960⟩,⟨(R u82 Z909 82),(R u34 Z1917 34),Z3007,Z4060⟩⟩,⟨⟨Z185,Z1205,(R (R Z2191 u47 47) u59 59),Z3596⟩,⟨(R u67 Z547 67),Z1429,Z2345,Z3881⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1746,Z2732,Z3983⟩,⟨(R u18 Z971 18),(R u55 Z1964 55),Z3177,Z4079⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R Z1286 u73 73) u81 81) u121 121),Z2228,Z3651⟩,⟨Z614,Z1500,Z2380,Z3918⟩,⟨Z791,(R u34 Z1802 34),Z2789,Z4024⟩,⟨Z1025,Z2020,Z3319,Z4113⟩⟩,⟨⟨(R Z401 u71 71),Z1341,Z2258,Z3759⟩,⟨Z648,Z1538,(R (R (R Z2539 u81 81) u97 97) u121 121),Z3939⟩,⟨Z813,Z1854,(R u55 Z2863 55),Z4042⟩,⟨(R u82 Z1107 82),(R Z2062 u120 120),Z3452,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z4158 u120 120),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2145 98),Z3561⟩,⟨Z515,Z1406,(R (R Z2326 u111 111) u125 125),Z3858⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),(R (R Z2645 u119 119) u123 123),Z3966⟩,⟨Z917,(R u98 Z1932 98),Z3071,Z4065⟩⟩,⟨⟨(R u1 Z205 1),Z1214,Z2198,Z3616⟩,⟨Z557,Z1440,Z2359,Z3900⟩,⟨Z779,Z1777,(R (R Z2748 u119 119) u125 125),Z3997⟩,⟨(R u18 Z983 18),(R u55 Z1974 55),(R (R Z3201 u61 61) u64 64),Z4091⟩⟩,⟨⟨Z314,(R u18 Z1299 18),Z2233,Z3718⟩,⟨Z618,Z1504,(R (R Z2458 u47 47) u64 64),Z3924⟩,⟨Z795,(R u34 Z1812 34),(R u63 (R u55 Z2808 55) 63),Z4028⟩,⟨Z1058,Z2028,Z3328,Z4118⟩⟩,⟨⟨Z405,(R (R Z1367 u31 31) u59 59),Z2267,Z3764⟩,⟨(R (R Z666 u69 69) u73 73),Z1545,(R u34 (R u18 Z2561 18) 34),Z3944⟩,⟨Z818,Z1880,Z2872,(R Z4046 u120 120)⟩,⟨(R u82 Z1114 82),(R u57 Z2067 57),Z3462,(R Z4137 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4164 u120 120),Z159,Z159⟩,Z1187,(R u98 Z2154 98),Z3578⟩,⟨Z524,Z1413,Z2331,Z3864⟩,⟨Z724,(R u34 Z1719 34),Z2664,Z3972⟩,⟨(R u67 Z949 67),(R u98 Z1942 98),(R (R Z3094 u59 59) u64 64),Z4070⟩⟩,⟨⟨(R u1 Z213 1),(R Z1230 u120 120),(R (R Z2217 u111 111) u123 123),Z3632⟩,⟨Z588,(R (R Z1469 u31 31) u61 61),Z2364,Z3906⟩,⟨Z783,(R u67 Z1781 67),Z2753,Z4013⟩,⟨(R u82 Z998 82),(R (R Z2006 u71 71) u111 111),(R u128 (R u127 Z3293 127) 128),Z4103⟩⟩,⟨⟨Z353,(R u82 Z1316 82),Z2242,Z3733⟩,⟨Z630,Z1513,(R u128 Z2478 128),Z3929⟩,⟨Z805,(R u98 Z1828 98),(R u63 (R u55 Z2817 55) 63),Z4033⟩,⟨(R u18 Z1077 18),Z2041,Z3339,Z4123⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1389 u95 95) u123 123),Z2275,Z3794⟩,⟨Z694,Z1617,(R u98 (R u82 Z2587 82) 98),Z3950⟩,⟨Z829,(R (R Z1900 u69 69) u97 97),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4051⟩,⟨(R u82 Z1121 82),(R u57 Z2080 57),Z3488,Z4142⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z1197,(R u98 Z2161 98),Z3589⟩,⟨(R u67 Z543 67),Z1424,Z2337,Z3874⟩,⟨Z751,(R u98 Z1737 98),(R Z2699 u120 120),(R Z3977 u120 120)⟩,⟨(R u67 Z960 67),(R u98 Z1950 98),(R u128 Z3115 128),Z4074⟩⟩,⟨⟨Z287,(R u57 Z1248 57),(R (R Z2222 u111 111) u123 123),Z3639⟩,⟨Z606,(R (R Z1495 u95 95) u125 125),Z2370,Z3913⟩,⟨Z787,(R u67 Z1792 67),Z2773,Z4019⟩,⟨(R u82 Z1010 82),Z2011,(R u128 (R u127 Z3300 127) 128),Z4108⟩⟩,⟨⟨Z397,(R u82 Z1328 82),Z2254,Z3741⟩,⟨Z634,Z1528,(R Z2483 u111 111),Z3934⟩,⟨Z809,(R u98 Z1840 98),(R u63 (R u55 Z2824 55) 63),Z4038⟩,⟨(R u18 Z1087 18),Z2052,Z3399,Z4127⟩⟩,⟨⟨(R Z484 u2 2),Z1394,(R (R Z2299 u47 47) u61 61),Z3833⟩,⟨Z703,(R (R Z1631 u31 31) u64 64),(R u55 Z2607 55),Z3955⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1906 34),(R u57 Z2969 57),Z4056⟩,⟨Z1135,(R (R (R Z2115 u73 73) u97 97) u121 121),Z3496,(R Z4146 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R Z4154 u120 120),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1156,(R u34 Z2128 34),Z3521⟩,⟨(R (R Z510 u66 66) u73 73),Z1401,Z2320,Z3847⟩,⟨Z715,(R u128 Z1651 128),(R (R Z2641 u119 119) u123 123),Z3963⟩,⟨(R u82 Z910 82),(R u34 Z1918 34),Z3010,(R Z4061 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z1210,(R (R Z2193 u47 47) u59 59),Z3613⟩,⟨Z548,Z1430,Z2351,Z3895⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1751,Z2736,Z3985⟩,⟨(R u18 Z972 18),Z1965,(R (R Z3198 u61 61) u64 64),Z4081⟩⟩,⟨⟨Z302,(R (R (R Z1287 u73 73) u81 81) u121 121),Z2229,Z3661⟩,⟨Z615,Z1501,Z2435,Z3919⟩,⟨Z792,(R u34 Z1803 34),(R Z2800 u120 120),Z4025⟩,⟨Z1046,Z2021,Z3321,Z4114⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1363 u31 31) u59 59),Z2259,Z3760⟩,⟨Z654,Z1540,(R u34 (R u18 Z2551 18) 34),Z3940⟩,⟨Z814,Z1866,(R u55 Z2865 55),Z4043⟩,⟨(R u82 Z1108 82),(R Z2063 u120 120),Z3456,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4160,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2148 98),Z3572⟩,⟨Z518,Z1407,(R (R Z2328 u111 111) u125 125),Z3859⟩,⟨Z720,(R u34 (R u1 Z1666 1) 34),(R (R Z2646 u119 119) u123 123),Z3967⟩,⟨Z926,(R u98 Z1936 98),Z3087,Z4067⟩⟩,⟨⟨(R u1 Z206 1),Z1216,Z2200,Z3618⟩,⟨(R u67 Z558 67),Z1442,Z2361,Z3901⟩,⟨Z780,Z1778,(R Z2749 u119 119),Z4005⟩,⟨(R u18 Z986 18),(R u55 Z1977 55),(R u128 Z3218 128),Z4093⟩⟩,⟨⟨Z315,(R u18 Z1302 18),Z2235,Z3719⟩,⟨Z621,Z1507,(R (R Z2459 u47 47) u64 64),Z3925⟩,⟨Z796,(R u34 Z1813 34),(R u63 (R u55 Z2811 55) 63),Z4029⟩,⟨Z1064,Z2029,Z3331,Z4119⟩⟩,⟨⟨(R u1 Z408 1),Z1369,Z2269,Z3765⟩,⟨(R (R Z669 u69 69) u73 73),Z1546,(R u98 (R u82 Z2577 82) 98),Z3945⟩,⟨Z819,Z1881,(R u57 Z2922 57),Z4048⟩,⟨(R u82 Z1115 82),(R u57 Z2070 57),Z3463,Z4139⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4167,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1190,(R u98 Z2157 98),Z3579⟩,⟨Z525,Z1420,Z2332,Z3866⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),Z2670,Z3974⟩,⟨Z950,(R u98 Z1943 98),(R (R Z3096 u59 59) u64 64),Z4071⟩⟩,⟨⟨Z249,(R Z1231 u120 120),(R Z2218 u111 111),Z3633⟩,⟨Z590,(R (R Z1470 u31 31) u61 61),Z2365,Z3908⟩,⟨Z784,Z1789,Z2755,Z4015⟩,⟨(R u82 Z1000 82),(R (R (R Z2008 u71 71) u111 111) u119 119),(R u128 (R u127 Z3294 127) 128),Z4104⟩⟩,⟨⟨Z379,(R u82 Z1319 82),Z2250,Z3735⟩,⟨Z631,Z1515,Z2479,Z3930⟩,⟨Z806,(R u98 Z1836 98),(R u63 (R u55 Z2820 55) 63),Z4034⟩,⟨(R u18 Z1081 18),Z2042,Z3341,Z4124⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1390 u95 95) u123 123),Z2276,Z3813⟩,⟨Z695,(R (R Z1628 u31 31) u64 64),Z2594,Z3951⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1903 u69 69) u97 97),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4053⟩,⟨Z1129,Z2091,Z3489,Z4143⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z1199,Z2166,Z3591⟩,⟨Z544,Z1425,Z2339,Z3875⟩,⟨(R (R Z771 u71 71) u95 95),(R u98 Z1739 98),Z2700,Z3979⟩,⟨Z961,Z1955,(R u128 Z3116 128),(R Z4075 u120 120)⟩⟩,⟨⟨Z288,Z1256,Z2223,Z3641⟩,⟨Z607,(R (R Z1496 u95 95) u125 125),Z2374,(R Z3914 u120 120)⟩,⟨Z788,Z1799,Z2776,Z4020⟩,⟨(R u82 Z1011 82),Z2013,(R u128 (R Z3316 u120 120) 128),Z4109⟩⟩,⟨⟨Z398,(R u82 Z1331 82),Z2255,Z3745⟩,⟨Z637,Z1529,Z2488,Z3935⟩,⟨Z810,(R u98 Z1841 98),(R u63 (R u55 Z2826 55) 63),Z4039⟩,⟨(R u18 Z1089 18),Z2055,Z3412,Z4128⟩⟩,⟨⟨Z497,Z1395,(R (R Z2300 u47 47) u61 61),Z3835⟩,⟨Z705,(R Z1632 u64 64),(R u55 Z2613 55),Z3956⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),(R u57 Z2971 57),Z4057⟩,⟨(R u55 Z1136 55),(R (R (R Z2116 u73 73) u97 97) u121 121),Z3498,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4156,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2135 34),Z3525⟩,⟨Z512,Z1403,(R (R Z2323 u111 111) u125 125),Z3849⟩,⟨Z717,(R u128 Z1652 128),(R (R Z2642 u119 119) u123 123),Z3964⟩,⟨(R u82 Z912 82),(R u34 Z1922 34),(R Z3015 u121 121),Z4063⟩⟩,⟨⟨(R u1 Z200 1),Z1211,(R (R Z2195 u47 47) u59 59),Z3614⟩,⟨(R u67 Z555 67),Z1432,Z2356,Z3896⟩,⟨Z777,Z1763,Z2745,Z3987⟩,⟨(R u18 Z981 18),(R u55 Z1968 55),(R (R Z3199 u61 61) u64 64),Z4083⟩⟩,⟨⟨Z308,Z1288,Z2230,Z3670⟩,⟨Z616,Z1502,Z2448,Z3922⟩,⟨Z793,(R u34 Z1810 34),(R Z2801 u120 120),Z4026⟩,⟨Z1051,Z2025,Z3325,Z4115⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1364 u31 31) u59 59),Z2262,Z3762⟩,⟨Z660,Z1541,(R u34 (R u18 Z2557 18) 34),Z3941⟩,⟨Z815,Z1867,(R u55 Z2866 55),Z4044⟩,⟨(R u82 Z1109 82),Z2064,Z3458,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4161,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1182,(R u98 Z2151 98),Z3574⟩,⟨Z519,Z1411,Z2329,Z3860⟩,⟨Z721,(R u34 (R u1 Z1668 1) 34),Z2647,Z3969⟩,⟨(R Z940 u3 3),(R u98 Z1937 98),(R (R Z3092 u59 59) u64 64),Z4068⟩⟩,⟨⟨(R u1 Z211 1),Z1222,Z2205,Z3619⟩,⟨Z565,Z1446,Z2362,Z3902⟩,⟨Z781,(R u67 Z1779 67),(R (R Z2750 u119 119) u125 125),Z4007⟩,⟨Z995,Z1985,(R Z3228 u125 125),(R Z4095 u120 120)⟩⟩,⟨⟨Z320,(R u18 Z1303 18),Z2240,Z3722⟩,⟨Z622,Z1509,(R (R Z2460 u47 47) u64 64),Z3926⟩,⟨Z797,(R u98 Z1826 98),(R u63 (R u55 Z2814 55) 63),(R Z4030 u120 120)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2031,Z3333,(R Z4120 u120 120)⟩⟩,⟨⟨(R u1 Z411 1),Z1381,Z2270,Z3773⟩,⟨(R (R Z670 u69 69) u73 73),Z1551,(R u98 (R u82 Z2583 82) 98),Z3946⟩,⟨Z820,Z1886,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4049⟩,⟨(R u82 Z1119 82),(R u57 Z2076 57),Z3465,Z4140⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1191,(R u98 Z2158 98),Z3582⟩,⟨Z528,Z1421,Z2333,Z3868⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1735 98),Z2681,Z3975⟩,⟨(R u67 Z951 67),(R u98 Z1944 98),(R u128 Z3108 128),Z4072⟩⟩,⟨⟨Z261,(R Z1234 u120 120),(R (R Z2219 u111 111) u123 123),Z3635⟩,⟨Z594,(R (R Z1471 u31 31) u61 61),Z2367,Z3909⟩,⟨Z785,(R u67 Z1790 67),Z2767,Z4017⟩,⟨(R u82 Z1007 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R u128 (R u127 Z3296 127) 128),Z4105⟩⟩,⟨⟨Z392,(R u82 Z1322 82),Z2252,Z3737⟩,⟨Z632,Z1516,(R u128 Z2480 128),Z3931⟩,⟨Z807,(R u98 Z1837 98),(R u63 (R u55 Z2821 55) 63),Z4035⟩,⟨(R u18 Z1082 18),Z2044,Z3352,Z4125⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1392 u95 95) u123 123),(R (R Z2297 u47 47) u61 61),Z3816⟩,⟨Z700,(R (R Z1629 u31 31) u64 64),Z2598,Z3952⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1904 u69 69) u97 97),Z2965,Z4054⟩,⟨Z1130,(R (R Z2112 u73 73) u97 97),Z3491,Z4144⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z1200,Z2170,Z3593⟩,⟨Z545,Z1426,Z2341,Z3878⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1740 98),(R u55 Z2704 55),Z3980⟩,⟨(R u67 Z962 67),Z1958,Z3117,Z4077⟩⟩,⟨⟨Z293,Z1262,Z2224,Z3642⟩,⟨Z612,(R (R Z1497 u95 95) u125 125),Z2375,Z3916⟩,⟨Z789,(R u34 Z1800 34),Z2787,Z4022⟩,⟨(R u82 Z1012 82),Z2016,Z3317,(R Z4110 u120 120)⟩⟩,⟨⟨Z399,(R u82 Z1334 82),Z2256,Z3756⟩,⟨Z638,Z1534,Z2511,(R Z3936 u120 120)⟩,⟨Z811,Z1850,(R u55 Z2860 55),Z4040⟩,⟨(R u18 Z1094 18),(R Z2058 u120 120),Z3434,(R Z4129 u120 120)⟩⟩,⟨⟨Z498,Z1398,(R (R Z2302 u47 47) u61 61),Z3837⟩,⟨Z706,(R u128 Z1645 128),Z2623,(R Z3957 u120 120)⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),(R u57 Z2972 57),Z4058⟩,⟨(R u55 Z1139 55),(R u34 Z2119 34),Z3500,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4157,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u34 Z2137 34),Z3546⟩,⟨Z513,Z1404,(R (R Z2325 u111 111) u125 125),Z3854⟩,⟨Z718,(R Z1653 u95 95),(R Z2643 u119 119),Z3965⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1924 34),(R Z3016 u121 121),Z4064⟩⟩,⟨⟨(R u1 Z201 1),Z1213,(R (R Z2196 u47 47) u59 59),Z3615⟩,⟨(R u67 Z556 67),Z1437,Z2357,Z3897⟩,⟨Z778,(R Z1769 u3 3),(R (R Z2747 u119 119) u125 125),Z3993⟩,⟨(R u18 Z982 18),(R u55 Z1970 55),(R (R Z3200 u61 61) u64 64),Z4085⟩⟩,⟨⟨Z309,(R u18 Z1297 18),Z2231,Z3716⟩,⟨Z617,Z1503,(R (R Z2456 u47 47) u64 64),Z3923⟩,⟨Z794,(R u34 Z1811 34),(R Z2805 u120 120),Z4027⟩,⟨Z1053,Z2026,Z3327,Z4116⟩⟩,⟨⟨(R Z404 u71 71),(R (R Z1366 u31 31) u59 59),Z2265,Z3763⟩,⟨(R (R Z665 u69 69) u73 73),Z1542,(R u34 (R u18 Z2560 18) 34),Z3943⟩,⟨Z816,Z1875,(R u55 Z2869 55),Z4045⟩,⟨(R u82 Z1113 82),Z2065,Z3460,Z4136⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u71 71),(R Z4163 u120 120),(R (R u67 Z139 67) u71 71),(R (R u67 Z139 67) u71 71)⟩,Z1184,(R u98 Z2152 98),Z3575⟩,⟨Z522,Z1412,Z2330,Z3861⟩,⟨Z723,(R u34 (R u1 Z1669 1) 34),Z2652,Z3971⟩,⟨Z948,(R u98 Z1938 98),(R (R Z3093 u59 59) u64 64),Z4069⟩⟩,⟨⟨(R u1 Z212 1),Z1225,Z2211,Z3620⟩,⟨Z587,Z1447,Z2363,Z3903⟩,⟨Z782,Z1780,(R (R Z2752 u119 119) u125 125),(R Z4009 u120 120)⟩,⟨(R u82 Z997 82),(R (R Z2005 u111 111) u119 119),(R u128 (R u127 Z3291 127) 128),Z4099⟩⟩,⟨⟨(R Z323 u3 3),(R u18 Z1305 18),Z2241,Z3724⟩,⟨Z628,Z1510,(R u128 Z2477 128),Z3928⟩,⟨Z804,(R u98 Z1827 98),(R u63 (R u55 Z2815 55) 63),Z4032⟩,⟨(R (R Z1074 u69 69) u81 81),Z2039,Z3337,Z4122⟩⟩,⟨⟨(R u1 Z415 1),(R Z1388 u95 95),Z2271,Z3774⟩,⟨Z675,Z1606,(R u98 (R u82 Z2586 82) 98),Z3949⟩,⟨Z821,Z1892,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4050⟩,⟨(R u82 Z1120 82),Z2077,Z3467,Z4141⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z1192,(R u98 Z2160 98),Z3585⟩,⟨Z531,Z1423,Z2335,Z3873⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1736 98),Z2682,Z3976⟩,⟨Z952,(R u98 Z1948 98),(R u128 Z3114 128),Z4073⟩⟩,⟨⟨Z262,Z1235,(R (R Z2221 u111 111) u123 123),Z3637⟩,⟨Z598,(R (R Z1473 u31 31) u61 61),Z2368,Z3912⟩,⟨Z786,(R u67 Z1791 67),Z2768,Z4018⟩,⟨(R u82 Z1009 82),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u128 (R u127 Z3297 127) 128),Z4106⟩⟩,⟨⟨Z395,(R u82 Z1325 82),Z2253,Z3739⟩,⟨Z633,Z1527,(R u128 Z2481 128),Z3933⟩,⟨Z808,(R u98 Z1839 98),(R u63 (R u55 Z2823 55) 63),Z4036⟩,⟨(R u18 Z1083 18),Z2046,Z3385,Z4126⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1393 u95 95) u123 123),(R Z2298 u47 47),Z3823⟩,⟨Z702,(R (R Z1630 u31 31) u64 64),(R u55 Z2606 55),Z3954⟩,⟨(R u18 (R u1 Z838 1) 18),Z1905,(R u57 Z2966 57),Z4055⟩,⟨(R u55 Z1133 55),(R (R (R Z2114 u73 73) u97 97) u121 121),Z3495,(R Z4145 u120 120)⟩⟩⟩,⟨⟨⟨Z184,Z1202,Z2174,Z3595⟩,⟨(R u67 Z546 67),Z1428,Z2343,Z3879⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u55 Z2712 55),Z3981⟩,⟨(R u67 Z963 67),(R u55 Z1961 55),(R Z3121 u123 123),Z4078⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R Z1285 u73 73) u81 81) u121 121),Z2226,Z3644⟩,⟨Z613,(R (R Z1499 u95 95) u125 125),Z2376,Z3917⟩,⟨Z790,(R u34 Z1801 34),Z2788,Z4023⟩,⟨Z1023,Z2019,Z3318,Z4112⟩⟩,⟨⟨(R Z400 u71 71),Z1337,Z2257,Z3758⟩,⟨Z647,Z1536,(R (R (R Z2538 u81 81) u97 97) u121 121),Z3938⟩,⟨Z812,Z1852,(R u55 Z2862 55),Z4041⟩,⟨(R u82 Z1103 82),(R Z2061 u120 120),Z3439,Z4131⟩⟩,⟨⟨Z504,Z1399,Z2309,Z3840⟩,⟨Z711,(R u128 Z1647 128),Z2624,Z3959⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),Z2991,Z4059⟩,⟨(R u55 Z1145 55),(R u34 Z2122 34),Z3505,Z4152⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
