import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12214255651) (lf 90119) (lf 90119)) (lf 1400995) (lf 14564270279) (lf 134706483585203)) (node (node (lf 112709673787531) (lf 14630469696) (lf 112709673787531) (lf 112709673787531)) (lf 4094009387) (lf 101553901283135817486237712) (lf 3547567)) (node (lf 99516339658901) (lf 6863008549520194945170) (lf 136904298930389) (lf 3162443)) (node (lf 120409073885339) (lf 12685107355) (lf 16175145161) (lf 95667175669776))) (node (node (node (lf 2617368583) (lf 16107462768) (lf 2617368583) (lf 2617368583)) (lf 96218610196615) (lf 129206509478091) (lf 139104933028021)) (node (node (lf 87420906365067) (lf 16912449603) (lf 87420906365067) (lf 87420906365067)) (lf 15906218125) (lf 132506252353681) (lf 3391773)) (node (lf 100615582834835) (lf 12685090997) (lf 14698569883) (lf 3490139)) (node (lf 10537312397) (lf 139100906021045) (lf 1062978719843958954) (lf 86871619387416))) (node (node (node (lf 40134926082057) (lf 131953073193006) (lf 40134926082057) (lf 40134926082057)) (lf 3825541129) (lf 14027432139) (lf 8121032761)) (node (node (lf 44532435656719) (lf 16912449622) (lf 44532435656719) (lf 44532435656719)) (lf 35737416622121) (lf 1744981) (lf 3211559)) (node (lf 101715631349911) (lf 12416639143) (lf 16980287645) (lf 3457387)) (node (lf 53328528793629) (lf 35738222010417) (lf 132507057873069) (lf 100066027552796))) (node (node (node (lf 1812062219) (lf 138550679928886) (lf 1812062219) (lf 1812062219)) (lf 58827831894059) (lf 114363102478478) (lf 16980549869)) (node (node (lf 1812111379) (lf 16643981413) (lf 1812111379) (lf 1812111379)) (lf 797232803100295312) (lf 5973401623) (lf 3473723)) (node (lf 50031738724379) (lf 136901614297269) (lf 16309379299) (lf 3252619)) (node (lf 123705863954589) (lf 1745097) (lf 1657386792259289136) (lf 100066161770526)))) (node (node (node (node (lf 1138823) (lf 524323) (lf 1138823) (lf 1138823)) (lf 10773348927599370633250) (lf 15638077641) (lf 134156727763122)) (node (node (lf 112711552966797) (lf 16107044928) (lf 112711552966797) (lf 112711552966797)) (lf 7315267629) (lf 123709085573321) (lf 3293453)) (node (lf 17044108140563) (lf 4094074931) (lf 123709622395033) (lf 3408207)) (node (lf 120409073868939) (lf 846779546229620890) (lf 136905372803273) (lf 9664225296))) (node (node (node (lf 9597689991) (lf 16644333688) (lf 9597689991) (lf 9597689991)) (lf 12282355879) (lf 120410416439435) (lf 991347)) (node (node (lf 113809185431687) (lf 128656685744206) (lf 113809185431687) (lf 113809185431687)) (lf 1360113478899417102) (lf 1728595) (lf 3408159)) (node (lf 711652314142883974) (lf 16443154581) (lf 16980386011) (lf 3408225)) (node (lf 17044242358287) (lf 139100905971869) (lf 1941613) (lf 10201071640))) (node (node (node (lf 92918464454791) (lf 102266795671606) (lf 92918464454791) (lf 92918464454791)) (lf 11342766217) (lf 1712333) (lf 136905641238713)) (node (node (lf 79724190736521) (lf 133055537627226) (lf 79724190736521) (lf 79724190736521)) (lf 35737416605713) (lf 5973385237) (lf 3359023)) (node (lf 101715631349897) (lf 828762948696850582) (lf 1135026967093543068) (lf 3309933)) (node (lf 35736342749201) (lf 1441187618644951072) (lf 139104396091597) (lf 113260167282716))) (node (node (node (lf 5033385995) (lf 12482953274) (lf 5033385995) (lf 5033385995)) (lf 102816082665643) (lf 53331750412365) (lf 139104597409980)) (node (node (lf 3422773267) (lf 138554169589866) (lf 3422773267) (lf 3422773267)) (lf 1466419) (lf 12617969311018801217558) (lf 3375425)) (node (lf 50029859659787) (lf 136901614280857) (lf 893029) (lf 3187075)) (node (lf 88521223381137) (lf 47834057990151) (lf 1085497268139327664) (lf 113260301500446)))) (node (node (node (node (lf 1335435) (lf 704547) (lf 1335435) (lf 1335435)) (lf 1417385) (lf 15638012041) (lf 68727597867061)) (node (node (lf 17043571204103) (lf 13825065027) (lf 17043571204103) (lf 17043571204103)) (lf 11879686315) (lf 123709085573265) (lf 3490065)) (node (lf 47832447000599) (lf 7852204085) (lf 1008925627771322520) (lf 3211601)) (node (lf 10478020867438799962132) (lf 35738222026781) (lf 59930564976683) (lf 123154966773776))) (node (node (node (lf 10134610055) (lf 11677466670) (lf 10134610055) (lf 10134610055)) (lf 1384489) (lf 981897982156300426) (lf 942135)) (node (node (lf 113810124955787) (lf 138552290541646) (lf 113810124955787) (lf 113810124955787)) (lf 11879702699) (lf 102158438002440724053245970) (lf 3522847)) (node (lf 1253401) (lf 3825655847) (lf 16980336845) (lf 3539297)) (node (lf 10805829775) (lf 1135011022429847708) (lf 68726792478765) (lf 123155503644696))) (node (node (node (lf 110511187435657) (lf 12214517814) (lf 110511187435657) (lf 110511187435657)) (lf 15637881001) (lf 1695823) (lf 136905573990584)) (node (node (lf 6493974569610265067656) (lf 128657893703776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446929) (lf 16443416787) (lf 3522863)) (node (lf 7969822186296669536392) (lf 35737953558553) (lf 193520556769360) (lf 3408241)) (node (lf 35736342732817) (lf 811075) (lf 1135039063399416012) (lf 128653330300956))) (node (node (node (lf 11476787339) (lf 128655343566906) (lf 11476787339) (lf 11476787339)) (lf 129204227498123) (lf 62128917192783) (lf 3227907)) (node (node (lf 12013723795) (lf 136355683172466) (lf 12013723795) (lf 12013723795)) (lf 92487031301390908245950482) (lf 53332287348809) (lf 3506497)) (node (lf 85232590957988797898440714) (lf 1531963) (lf 15235342503) (lf 3416479)) (node (lf 725166411895472272) (lf 113263121064070) (lf 1990771) (lf 10604027934)))) (node (node (node (node (lf 1006706695) (lf 15033720928) (lf 1006706695) (lf 1006706695)) (lf 1368103) (lf 99739700883462732043010058) (lf 136905641320629)) (node (node (lf 25840603750411) (lf 15704342595) (lf 25840603750411) (lf 25840603750411)) (lf 11879686285) (lf 132505178579089) (lf 3424537)) (node (lf 47830836371463) (lf 12416622771) (lf 190221619183642) (lf 3293529)) (node (lf 10537361557) (lf 68723839311925) (lf 1630361895557480490) (lf 133050571571216))) (node (node (node (lf 13355901063) (lf 119858445107246) (lf 13355901063) (lf 13355901063)) (lf 7046766631) (lf 7315497035) (lf 8121131113)) (node (node (lf 113811198828687) (lf 15704342614) (lf 113811198828687) (lf 113811198828687)) (lf 11745419407) (lf 133055538430163) (lf 3260709)) (node (lf 84628054252200188107194376) (lf 3691307031) (lf 15101239453) (lf 3211625)) (node (lf 1318945) (lf 1499311) (lf 110016824868412175078228012) (lf 138548666662936))) (node (node (node (lf 900812294652502150) (lf 128655075131446) (lf 900812294652502150) (lf 900812294652502150)) (lf 32438747504683) (lf 1504245711217672206) (lf 208915598835820)) (node (node (lf 7674638256168252850312) (lf 138553498501216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849705) (lf 1745045) (lf 3424567)) (node (lf 32437673631771) (lf 35737953443865) (lf 15101272273) (lf 3539313)) (node (lf 53330676293657) (lf 630857) (lf 1974385) (lf 138548935098396))) (node (node (node (lf 13624500363) (lf 138550948364346) (lf 13624500363) (lf 13624500363)) (lf 8633913991695816810658) (lf 53331750395921) (lf 3350935)) (node (lf 14161436819) (lf 133602810945683) (lf 66526963769429) (lf 3195205)) (node (lf 102814874558611) (lf 1414163272302936090) (lf 15168225446) (lf 3383707)) (node (lf 352291) (lf 7047094345) (lf 7718199347) (lf 136350046027806))))) (node (node (node (node (node (lf 155655) (lf 12215148598) (lf 155655) (lf 155655)) (lf 1466531) (lf 15638012103) (lf 133605898215603)) (node (node (lf 112710479093899) (lf 15033172032) (lf 112710479093899) (lf 112710479093899)) (lf 3020251149) (lf 123709085573325) (lf 3383707)) (node (lf 117108525703317) (lf 8929061900174174208146) (lf 123709622493337) (lf 3244363)) (node (lf 120407194820755) (lf 103916399648939) (lf 16175145129) (lf 100065222246416))) (node (node (node (lf 4764852231) (lf 16241279011) (lf 4764852231) (lf 4764852231)) (lf 11745435815) (lf 113813212455051) (lf 1117027414004367540)) (node (node (lf 113809185431691) (lf 13825130574) (lf 113809185431691) (lf 113809185431691)) (lf 8707709976289488486540) (lf 8265082710607389065360) (lf 3490077)) (node (lf 87421443301511) (lf 12416622741) (lf 120410617757850) (lf 3539291)) (node (lf 12684861589) (lf 103916399599773) (lf 129758144315562) (lf 95667712540696))) (node (node (node (lf 9740205152083120300038) (lf 133052584837166) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7046897705) (lf 1679563) (lf 8120901689)) (node (node (lf 82208726765350394861289480) (lf 123159932829786) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 35737416622097) (lf 5973385299) (lf 3309863)) (node (lf 119307817394327) (lf 12282388647) (lf 16980222109) (lf 3506539)) (node (lf 18144022437905) (lf 1441187618913452080) (lf 139104127639757) (lf 102265050841116))) (node (node (node (lf 2885804043) (lf 12482773050) (lf 2885804043) (lf 2885804043)) (lf 58827026554891) (lf 114363102445710) (lf 139104664527037)) (node (node (lf 3422724115) (lf 131957099724906) (lf 3422724115) (lf 3422724115)) (lf 1080961229026328744) (lf 5839151175) (lf 3506491)) (node (lf 32437673615379) (lf 101717107875993) (lf 133056612294818) (lf 3309943)) (node (lf 88521357598865) (lf 1745101) (lf 132507057856721) (lf 102265185058846)))) (node (node (node (node (lf 1204359) (lf 1335360) (lf 1204359) (lf 1204359)) (lf 1384611) (lf 14027399305) (lf 133605831098546)) (node (node (lf 918820095555379338) (lf 16241279040) (lf 918820095555379338) (lf 918820095555379338)) (lf 4094009357) (lf 132505178595529) (lf 3211535)) (node (lf 17044108140551) (lf 3557187605) (lf 136904298930329) (lf 3457359)) (node (lf 6862900449933387776138) (lf 1548349) (lf 136905372803241) (lf 113259361976336))) (node (node (node (lf 10134560903) (lf 16912769148) (lf 10134560903) (lf 10134560903)) (lf 11745419399) (lf 129206509461643) (lf 991319)) (node (node (lf 96217938927759) (lf 131955220676686) (lf 96217938927759) (lf 96217938927759)) (lf 1360113478899384334) (lf 50033618231379) (lf 3440927)) (node (lf 819742003801809042) (lf 9002857885867424759956) (lf 15101288605) (lf 3473761)) (node (lf 1288047087694594070) (lf 139100905906333) (lf 68727060930667) (lf 113259898847256))) (node (node (node (lf 92919001325703) (lf 12214337590) (lf 92919001325703) (lf 92919001325703)) (lf 15637749927) (lf 15906513101) (lf 136905641107641)) (node (node (lf 88520417992841) (lf 136354072559706) (lf 88520417992841) (lf 88520417992841)) (lf 62126769446957) (lf 7852433429) (lf 3408175)) (node (lf 6789122479188201341064) (lf 1515577) (lf 1135030265628426396) (lf 3342701)) (node (lf 53328528793617) (lf 581699) (lf 139104396091565) (lf 10469687324))) (node (node (node (lf 5033517067) (lf 119859250413626) (lf 5033517067) (lf 5033517067)) (lf 129204361732267) (lf 62127843434573) (lf 3162371)) (node (node (lf 5570256915) (lf 133057014022256) (lf 5570256915) (lf 5570256915)) (lf 32439284441139) (lf 1777753) (lf 3408193)) (node (lf 50031738740763) (lf 136901614182553) (lf 958565) (lf 3219847)) (node (lf 123705863938201) (lf 13893181639) (lf 132506990543024) (lf 10603905054)))) (node (node (node (node (lf 1335443) (lf 1335382) (lf 1335443) (lf 1335443)) (lf 1482921) (lf 8560262142083443769480) (lf 112434528969722038816768052)) (node (node (lf 25840603766799) (lf 704579) (lf 25840603766799) (lf 25840603766799)) (lf 12684992683) (lf 132505178595473) (lf 3522833)) (node (lf 30238650327059) (lf 4094074901) (lf 1117012018828214424) (lf 3277139)) (node (lf 10478020867438799962124) (lf 68723839311931) (lf 1630362445917470794) (lf 9664503824))) (node (node (node (lf 11208351879) (lf 11677491246) (lf 11208351879) (lf 11208351879)) (lf 3288670247) (lf 1053955576194228362) (lf 712759)) (node (node (lf 113811198697611) (lf 14630469718) (lf 113811198697611) (lf 113811198697611)) (lf 11879702695) (lf 133605361361107) (lf 3178789)) (node (lf 48929945346057) (lf 3825655831) (lf 14698520733) (lf 3309923)) (node (lf 87421577519247) (lf 1532087) (lf 68727060930637) (lf 131951596797976))) (node (node (node (lf 110512261243017) (lf 119858981978166) (lf 110512261243017) (lf 110512261243017)) (lf 15637749897) (lf 1504246261309063238) (lf 1121530463204868280)) (node (node (lf 7674566190327676371080) (lf 131956428636256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524526737) (lf 1777877) (lf 3162419)) (node (lf 7969822190145161576584) (lf 66524816023607) (lf 193520556769312) (lf 3457393)) (node (lf 53328528777233) (lf 598083) (lf 1080994218401956012) (lf 131951865233436))) (node (node (node (lf 13624270987) (lf 131953878499386) (lf 13624270987) (lf 13624270987)) (lf 129204361715851) (lf 53331750412305) (lf 3260675)) (node (node (lf 14161207443) (lf 138554706460786) (lf 14161207443) (lf 14161207443)) (lf 133602945179827) (lf 66526963769431) (lf 3522881)) (node (lf 87421711769747) (lf 33539064422427) (lf 15571108038) (lf 3473789)) (node (lf 1008894837821505688) (lf 1646665) (lf 7852679219) (lf 128653464518686)))) (node (node (node (node (lf 1543577607) (lf 15704342563) (lf 1543577607) (lf 1543577607)) (lf 30239724216359) (lf 99740291179273090748661770) (lf 139104664576181)) (node (node (lf 25840603750407) (lf 16107044931) (lf 25840603750407) (lf 25840603750407)) (lf 15906250925) (lf 132506252353737) (lf 3522841)) (node (lf 47832447049751) (lf 12685058227) (lf 190221619118106) (lf 3359067)) (node (lf 10537361549) (lf 68723839311917) (lf 130307900137643) (lf 136349106503696))) (node (node (node (lf 13356032135) (lf 123156980039726) (lf 13356032135) (lf 13356032135)) (lf 3825606697) (lf 7315529805) (lf 8121131097)) (node (node (lf 6420178585566483398790) (lf 16107044950) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 792729753094504590) (lf 119860996235410) (lf 3309861)) (node (lf 84122774184073) (lf 11437233557518980268054) (lf 16980385997) (lf 3342697)) (node (lf 18144022470681) (lf 1499295) (lf 110016824881924623227781164) (lf 86871887822876))) (node (node (node (lf 1138699) (lf 131953610063926) (lf 1138699) (lf 1138699)) (lf 58827026571307) (lf 114912858267791) (lf 1711436585663037500)) (node (node (lf 7674638256168252833928) (lf 15704342629) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849681) (lf 16443416725) (lf 3211577)) (node (lf 50029859676187) (lf 66524816023593) (lf 123709555343520) (lf 3277173)) (node (lf 53330676293649) (lf 696393) (lf 1657386792527921232) (lf 10603487262))) (node (node (node (lf 7453250302387237781643) (lf 548928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8633859947400709554314) (lf 62127843418129) (lf 3449251)) (node (lf 7748434236364146507923) (lf 133603213631667) (lf 53332287332377) (lf 3227973)) (node (lf 120407060603027) (lf 1414162721943142426) (lf 1908841) (lf 83572547584016)) (node (lf 417827) (lf 7047159881) (lf 63228563054643) (lf 138549069316126))))) (node (node (node (node (node (lf 548871) (lf 12482723875) (lf 548871) (lf 548871)) (lf 1859747) (lf 13490512009) (lf 134156727894226)) (node (node (lf 95118293082253) (lf 827456) (lf 95118293082253) (lf 95118293082253)) (lf 4094042157) (lf 132505178595533) (lf 3178761)) (node (lf 954862087519248530) (lf 1482805) (lf 136903762026649) (lf 3342667)) (node (lf 120407194820747) (lf 12550824107) (lf 16712016073) (lf 102264245534736))) (node (node (node (lf 2617434119) (lf 16241680498) (lf 2617434119) (lf 2617434119)) (lf 12282306727) (lf 129207314784459) (lf 1135041812513849524)) (node (node (lf 87420906365063) (lf 119860592590926) (lf 87420906365063) (lf 87420906365063)) (lf 1433647) (lf 8855378520966094717072) (lf 3522845)) (node (lf 100615985504407) (lf 16443187381) (lf 15101288661) (lf 3318163)) (node (lf 6936696433977169445004) (lf 139100906021037) (lf 1062978719843958954) (lf 100065759117336))) (node (node (node (lf 9740205152083657170950) (lf 136351119769646) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879653543) (lf 15906480331) (lf 66527500640313)) (node (node (lf 82209907429036952849072140) (lf 128657491050586) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62126769446959) (lf 7852433491) (lf 3244331)) (node (lf 101715094462601) (lf 12282388631) (lf 1135030266031145164) (lf 3539307)) (node (lf 35736342749209) (lf 1441187618913452064) (lf 139104127639725) (lf 10469507100))) (node (node (node (lf 5033287691) (lf 12482797626) (lf 5033287691) (lf 5033287691)) (lf 90068884478223274941366282) (lf 113813011087502) (lf 16980549821)) (node (node (lf 1812127763) (lf 133056611369066) (lf 1812127763) (lf 1812127763)) (lf 1080961229026328720) (lf 5839151127) (lf 3522875)) (node (lf 50029859659795) (lf 136901614297257) (lf 827491) (lf 3342711)) (node (lf 123705863954585) (lf 14228750536) (lf 132506990739664) (lf 10603724830)))) (node (node (node (node (lf 1335431) (lf 1335363) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 15638143177) (lf 2007157)) (node (node (lf 1171471) (lf 16643981376) (lf 1171471) (lf 1171471)) (lf 7315365933) (lf 114912858284177) (lf 3244303)) (node (lf 30238650343447) (lf 4094107701) (lf 136903761928345) (lf 3490127)) (node (lf 8043618172539877081226) (lf 35738222026805) (lf 1117024664621220008) (lf 9664380944))) (node (node (node (lf 11208302727) (lf 100067235512366) (lf 11208302727) (lf 11208302727)) (lf 12282290311) (lf 129207314768011) (lf 991287)) (node (node (lf 113810124972175) (lf 133054732320846) (lf 113810124972175) (lf 113810124972175)) (lf 1360112928808026126) (lf 63228026200147) (lf 3473695)) (node (lf 819742003801809030) (lf 1499191) (lf 16980336853) (lf 3490145)) (node (lf 1288047087694594062) (lf 1135011022429913260) (lf 62129722712141) (lf 10201251864))) (node (node (node (lf 110511187370119) (lf 12214362166) (lf 110511187370119) (lf 110511187370119)) (lf 12416589993) (lf 1941709) (lf 136905574121688)) (node (node (lf 97316511015049) (lf 138553095848026) (lf 97316511015049) (lf 97316511015049)) (lf 35737416572945) (lf 14564368595) (lf 3457327)) (node (lf 7969714099905612644488) (lf 35737953558581) (lf 1843297) (lf 3285391)) (node (lf 53330676293663) (lf 614467) (lf 132507057627309) (lf 119857237147676))) (node (node (node (lf 11476770955) (lf 123157785346106) (lf 11476770955) (lf 11476770955)) (lf 102815948431499) (lf 53331750412361) (lf 3187075)) (node (node (lf 12013707411) (lf 136355548954736) (lf 12013707411) (lf 12013707411)) (lf 32439284424723) (lf 53332287348821) (lf 3440961)) (node (lf 50031738707987) (lf 833265998702641304) (lf 15638225095) (lf 3375485)) (node (lf 123705863938193) (lf 13490512007) (lf 132506722107568) (lf 119857371365406)))) (node (node (node (node (lf 89070240874630) (lf 14630469667) (lf 89070240874630) (lf 89070240874630)) (lf 1482925) (lf 1663051) (lf 139104933028083)) (node (node (lf 43432789811215) (lf 14630469699) (lf 43432789811215) (lf 43432789811215)) (lf 15906218155) (lf 132506252353741) (lf 3277079)) (node (lf 47830836371475) (lf 7852236853) (lf 1794139) (lf 3359063)) (node (lf 10805813403) (lf 68723570860085) (lf 1630362445917470762) (lf 128652524994576))) (node (node (node (lf 13355835527) (lf 113261375242286) (lf 13355835527) (lf 13355835527)) (lf 3825541159) (lf 1053962173263995018) (lf 1684412238985347126)) (node (node (lf 113810124955783) (lf 15033172054) (lf 113810124955783) (lf 113810124955783)) (lf 11879702671) (lf 133604958691475) (lf 3195173)) (node (lf 84628054252200188107210772) (lf 3691405351) (lf 16980336797) (lf 3342691)) (node (lf 10671579287) (lf 1532079) (lf 68727060930605) (lf 133051108442136))) (node (node (node (lf 756688309946753158) (lf 123157516910646) (lf 756688309946753158) (lf 756688309946753158)) (lf 8560118009301034123400) (lf 1504246261309063182) (lf 136904768684216)) (node (node (lf 7674638247921714299016) (lf 133055940280416) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849709) (lf 16443449557) (lf 3309875)) (node (lf 7969822190145161560200) (lf 35737953542169) (lf 193520556703776) (lf 3482023)) (node (lf 53330676293661) (lf 630851) (lf 1135037413930401964) (lf 133051376877596))) (node (node (node (lf 11476885643) (lf 133053390143546) (lf 11476885643) (lf 11476885643)) (lf 129205167022219) (lf 62127843434513) (lf 3293443)) (node (node (lf 12013756563) (lf 138555109113976) (lf 12013756563) (lf 12013756563)) (lf 102816485367955) (lf 53332287348761) (lf 3547567)) (node (lf 87421711769739) (lf 1414163272303001642) (lf 15571108006) (lf 3506557)) (node (lf 1008894837821505680) (lf 4899528713) (lf 64329148424243) (lf 131951999451166)))) (node (node (node (node (lf 2617319431) (lf 15704809578) (lf 2617319431) (lf 2617319431)) (lf 30239724199943) (lf 99740291233316286277107722) (lf 134706483601589)) (node (node (lf 43433863667727) (lf 16241279043) (lf 43433863667727) (lf 43433863667727)) (lf 12684992653) (lf 123709085524113) (lf 3244315)) (node (lf 84023517546404981246148614) (lf 12148170901) (lf 1558295504352788506) (lf 3391835)) (node (lf 10805813397) (lf 68723839311901) (lf 129758144512202) (lf 138548129792016))) (node (node (node (lf 7305658333200028598407) (lf 11677769774) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288670217) (lf 5436448781) (lf 8121131065)) (node (node (lf 1187857) (lf 16241279062) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 133055135768722) (lf 3326245)) (node (lf 101715094462613) (lf 12416639155) (lf 15101173917) (lf 3359083)) (node (lf 18144022470673) (lf 1433759) (lf 139104396091627) (lf 10469269532))) (node (node (node (lf 1006739467) (lf 133053121708086) (lf 1006739467) (lf 1006739467)) (lf 58827831877675) (lf 114363102478534) (lf 208915598835772)) (node (node (lf 1204243) (lf 16107044965) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 5973401683) (lf 3359035)) (node (lf 32437539397651) (lf 66524816023577) (lf 1859683) (lf 3309941)) (node (lf 88521357631641) (lf 11953940565911115726914) (lf 1657386792527921200) (lf 10940039198))) (node (node (node (lf 9887797121271134789642) (lf 13825065024) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 8633913991695749628042) (lf 62128917192777) (lf 3482023)) (node (lf 29139004497941) (lf 133602945163411) (lf 66526963769369) (lf 3293509)) (node (lf 102814874558603) (lf 12685107379) (lf 13282196222757233557544) (lf 85771570872336)) (node (lf 811043) (lf 5973286921) (lf 134706483716307) (lf 11677319203))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483584058) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 434217) (lf 14564335817) (lf 134156727894194)) (node (node (lf 112710479126669) (lf 15704342592) (lf 112710479126669) (lf 112710479126669)) (lf 3288702989) (lf 114912858316945) (lf 3178765)) (node (lf 1237015) (lf 3825639475) (lf 136904298930377) (lf 3359055)) (node (lf 120409073868947) (lf 12550824091) (lf 16712016041) (lf 9664200720))) (node (node (node (lf 4764917767) (lf 16643981347) (lf 4764917767) (lf 4764917767)) (lf 11342766215) (lf 129207314800843) (lf 1135043461982617780)) (node (node (lf 96216999387271) (lf 123159127523406) (lf 96216999387271) (lf 96216999387271)) (lf 1360113478899417126) (lf 8855446076609772716176) (lf 3359007)) (node (lf 100615582834823) (lf 16443220149) (lf 15101288653) (lf 3375457)) (node (lf 1302559) (lf 139100906021021) (lf 129207784521898) (lf 102264782405656))) (node (node (node (lf 84122371432583) (lf 138550143057966) (lf 84122371432583) (lf 84122371432583)) (lf 12416524455) (lf 13758980237) (lf 136905641238745)) (node (node (lf 82209907429036952849072136) (lf 131956025983066) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62125695688721) (lf 7852466261) (lf 3309867)) (node (lf 119309428007061) (lf 12282290327) (lf 1008926177527169180) (lf 3244397)) (node (lf 53328528793625) (lf 1441187618913386528) (lf 130307900154029) (lf 10469531676))) (node (node (node (lf 2885902347) (lf 113262180548666) (lf 2885902347) (lf 2885902347)) (lf 90068884532266470469812234) (lf 1712209) (lf 16980484285)) (node (node (lf 3422740499) (lf 136355146301546) (lf 3422740499) (lf 3422740499)) (lf 1080961229026295952) (lf 5839052823) (lf 3350935)) (node (lf 32437673615371) (lf 136901614297241) (lf 860261) (lf 3449251)) (node (lf 123705863954577) (lf 1630279) (lf 132506990739632) (lf 10603749406)))) (node (node (node (node (lf 1204363) (lf 13825761358) (lf 1204363) (lf 1204363)) (lf 1482915) (lf 14564270217) (lf 68727597867123)) (node (node (lf 17043571204107) (lf 16912449600) (lf 17043571204107) (lf 17043571204107)) (lf 7315234829) (lf 132506252353743) (lf 3457297)) (node (lf 47830836387863) (lf 3825639445) (lf 1117015867454554312) (lf 3539279)) (node (lf 1286173) (lf 35738222026797) (lf 1925227) (lf 119856431841296))) (node (node (node (lf 13355786375) (lf 102266258800686) (lf 13355786375) (lf 13355786375)) (lf 6715398561535624495238) (lf 1053962173398221003) (lf 942167)) (node (node (lf 113811198713999) (lf 136353267253326) (lf 113811198713999) (lf 113811198713999)) (lf 97318524510375) (lf 50033618214931) (lf 3490079)) (node (lf 819742003734659206) (lf 3825655859) (lf 14698586269) (lf 3514795)) (node (lf 1288047087694561294) (lf 1135011022429913244) (lf 62129722712109) (lf 119856968712216))) (node (node (node (lf 92919001391241) (lf 113261912113206) (lf 92919001391241) (lf 92919001391241)) (lf 15637815465) (lf 1679501) (lf 136905574121656)) (node (node (lf 114908697059465) (lf 15033213024) (lf 114908697059465) (lf 114908697059465)) (lf 62126769446953) (lf 1745107) (lf 3506479)) (node (lf 7969822190145161576596) (lf 35737953558569) (lf 53332287299617) (lf 3375473)) (node (lf 35736342732825) (lf 680003) (lf 139104127393965) (lf 123155772080156))) (node (node (node (lf 10403045515) (lf 12483076154) (lf 10403045515) (lf 10403045515)) (lf 129205167038635) (lf 62127843434569) (lf 3195139)) (node (node (lf 10403111059) (lf 138554572243056) (lf 10403111059) (lf 10403111059)) (lf 63225878470707) (lf 48934106603545) (lf 3473729)) (node (lf 50031738707979) (lf 1116994424628740264) (lf 15638225063) (lf 3391869)) (node (lf 123705863905425) (lf 13893165191) (lf 1085497268139327664) (lf 123155906297886)))) (node (node (node (node (lf 1105927) (lf 15033172003) (lf 1105927) (lf 1105927)) (lf 98967590600866) (lf 58829979639883) (lf 136905641320661)) (node (node (lf 43433863553039) (lf 15033172035) (lf 43433863553039) (lf 43433863553039)) (lf 12685025453) (lf 123709085556881) (lf 3375385)) (node (lf 30238650327047) (lf 7852171285) (lf 190221619183690) (lf 3424599)) (node (lf 86322065875085) (lf 68723570860061) (lf 1630362445917274154) (lf 131951059927056))) (node (node (node (lf 11208417415) (lf 11677646894) (lf 11208417415) (lf 11208417415)) (lf 2751782921) (lf 5436448843) (lf 2039929)) (node (node (lf 113811198697607) (lf 827478) (lf 113811198697607) (lf 113811198697607)) (lf 11745452199) (lf 133605361344659) (lf 3227941)) (node (lf 84628054252200188107210760) (lf 3691405335) (lf 16980386005) (lf 3178857)) (node (lf 720663361889681550) (lf 1532063) (lf 110016382146554406048989228) (lf 136349643374616))) (node (node (node (lf 900812294115631238) (lf 12214640694) (lf 900812294115631238) (lf 900812294115631238)) (lf 1400875) (lf 1504246261309030414) (lf 2072701)) (node (node (lf 7674638256168252850316) (lf 136354475212896) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524493969) (lf 2007253) (lf 3359031)) (node (lf 1269787) (lf 66524816023605) (lf 1585320401054597152) (lf 3506545)) (node (lf 35736342700049) (lf 696387) (lf 1135039063399170220) (lf 136349911810076))) (node (node (node (lf 13624369291) (lf 136351925076026) (lf 13624369291) (lf 13624369291)) (lf 6862972516324592599178) (lf 62128917192781) (lf 3326211)) (node (lf 14161240211) (lf 133603213615283) (lf 66526426882073) (lf 3178821)) (node (lf 120407194837147) (lf 1414163272303001626) (lf 15570878630) (lf 3539325)) (node (lf 319523) (lf 5973352521) (lf 7718330419) (lf 133051511095326)))) (node (node (node (node (lf 1543626759) (lf 16107044899) (lf 1543626759) (lf 1543626759)) (lf 10846928731713944436742) (lf 120410416455883) (lf 139104933028053)) (node (node (lf 81605370651179753903570950) (lf 16643981379) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 15906349229) (lf 132505178546321) (lf 3375389)) (node (lf 87421443301523) (lf 16443154611) (lf 14698569931) (lf 3473755)) (node (lf 12684894365) (lf 103916399665309) (lf 129758144512170) (lf 85772107743256))) (node (node (node (lf 13745036271623) (lf 128654538260526) (lf 13745036271623) (lf 13745036271623)) (lf 7046832169) (lf 7315496973) (lf 8121032793)) (node (node (lf 26940249612303) (lf 16643981398) (lf 26940249612303) (lf 26940249612303)) (lf 35737416622125) (lf 133055538421906) (lf 3162407)) (node (lf 119307280507029) (lf 101717107957927) (lf 16980385949) (lf 3391851)) (node (lf 35736342749213) (lf 102266796621982) (lf 132507057873101) (lf 95667980976156))) (node (node (node (lf 1812045835) (lf 136351656640566) (lf 1812045835) (lf 1812045835)) (lf 32438747488267) (lf 936862535504150670) (lf 208915598770236)) (node (node (lf 1543675923) (lf 16241279077) (lf 1543675923) (lf 1543675923)) (lf 132503030800529) (lf 5973401671) (lf 3391803)) (node (lf 32437539397643) (lf 94300641405253634983526424) (lf 13060808269526108487714) (lf 3342709)) (node (lf 88521357631633) (lf 1679561) (lf 1657386792527724592) (lf 95668115193886))) (node (node (node (lf 86321394720907) (lf 704576) (lf 86321394720907) (lf 86321394720907)) (lf 1417261) (lf 62128917192721) (lf 3514795)) (node (lf 86321931657363) (lf 133603213598867) (lf 103972048106303450790821912) (lf 3342661)) (node (lf 120407060603019) (lf 12685107371) (lf 16712081641) (lf 86871082516496)) (node (lf 1368227) (lf 14027399367) (lf 134706483716275) (lf 11678277678))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c22dcc5690b71 0x1e1a47bc2c705a2 0x23de47b8781058a 0xf9247cc47108a5) (w 0xffc23048fb880e 0x24c15448fd88ca 0x24063bc86a691ff 0x24160d589038dd2)) (q (w 0x1de437449078792 0x242e48183c69213 0x1182486c16b0355 0x1a04379490f890e) (w 0x1bc2489c3c91223 0x245635783c90cfe 0x21b248bc2d10791 0x15842b9491982d6))) (q (q (w 0x24763bc86c89237 0x1c9a48fc1cd0aad 0x248e0d789219202 0x1c9c36ec7790db9) (w 0x1c9435d492586f2 0xf74493c2090dfa 0x242648486c89253 0x23ea495c24b0b19)) (q (w 0x24be231892d8882 0xf92498c7790e9d 0x239a499c487091a 0x1a0435849358c56) (w 0x1a4639786908d63 0xf2249bc91d0e9d 0x1d543564939858a 0xe443e9493b8d9a)))) (q (q (q (w 0x24fe31588ec927b 0x22324a0c62b11ad 0x5ac0d649438c56 0x20da4a3c1cd128b) (w 0x252e42289498c56 0x2536315863310bd 0x253445f862d10a1 0x24be4978464929f)) (q (w 0x1f8c4a8c2610551 0x7243c849538fbe 0x19142f04955839a 0x1c9c3a783c90aae) (w 0xbfc00a46458dd2 0x1da436942ff8406 0x1b4e10482f10d66 0x189a4abc3930785))) (q (q (w 0x24244ab4959864a 0x24ec0d6495b854e 0x71c08681ae92bb 0x258618c830092bf) (w 0x258e14982950cd1 0x223a4b2c6dd0dd1 0x259e44088830a52 0xaaa4b4c5bd0bc9)) (q (w 0x6bc356867d0d9a 0x25b6114857492d7 0x6ba4b7c6150c11 0x156a4b8c3c71206) (w 0x1dc439449738a12 0x142c2ad49758ede 0x25e6409801492ef 0x212a4bdc6830ed9))))) (q (q (q (q (w 0x18cc460497d8c66 0x1cbc396497f90c2 0x15544c1c6f11303 0x1c2a4c3c3c7130b) (w 0x1b24155470b8eaa 0xf1c364c6e90d06 0x1a0c38384569313 0x126c2ad498b8e4e)) (q (w 0x1c36397870c931b 0x19ec36c498f8d9e 0x1fe431687e08cf7 0x1a9e4bd86a68db3) (w 0x1baa4bdc9210aa9 0xf1a4c8c76f0ee2 0x264e396867f0de2 0x1c9c4cac7790e35))) (q (q (w 0x266633f86e2932f 0x1aa44cdc7710dbd 0x26664cc8720933b 0x214a4cfc9950ed9) (w 0x524d0c8b30c66 0x202c00a482b9056 0x206640c80149017 0xf92403c8070029)) (q (w 0x14ec29b89a38912 0x268a4d3c55b134b 0x14ec1f249a38a4e 0x26a64d385090a06) (w 0x26ae29d853707c9 0x1fdc4d6c62f0fd5 0x1b3633e86cc935f 0x1b5a4d8c48307c9)))) (q (q (q (w 0xba41bb46d78ef2 0x1c5e3b387169367 0x23d238ac7790e29 0x1d624dac8c10c56) (w 0x1bce37985e10d02 0x21fa4dbc0ef025d 0x18cc3f5497d92fa 0x200c00a49b98fc2)) (q (w 0x1b4634086d09007 0x21fc4288353117d 0x26f629883e49377 0x1aba3b7c7710edd) (w 0x1dac35a467f8cfe 0x22d2357c2090db6 0x204c10b49419282 0x26fe37b83dc9027))) (q (q (w 0x2706434862b10ed 0x270e3f5862b0ff1 0x1af24e2c50b129d 0x249a33cc2090cf2) (w 0x1942187c3dd061e 0x249e28586bd8c2a 0x222a4e3c3b71091 0x181a4e4c87f0c5e)) (q (w 0x15842cf49cb8c2a 0x273e3bc8706939b 0x1dc438e49d18e4e 0x275630a864c93a7) (w 0x115c4ebc70b0d59 0x276e2bf88ba93b3 0x2ea4ecc9d9035d 0x2776231845d00e6)))))) (q (q (q (q (q (w 0x11744efc44307c9 0x8a42bb49e18906 0xe4c1c887d893c7 0x1f541c8887493cb) (w 0x1efc1ce884693cf 0x27ae48a81ae93d3 0x52357c6af06bd 0x203c00a49ed8ffe)) (q (w 0x9ac2e385a0901f 0x92c2f645a18842 0x10342f649ef848a 0x19f43a949f1880e) (w 0x20dc279884493e7 0xa4c14f85a293eb 0x27e622585d693ef 0x118a39ec7790e79))) (q (q (w 0x9841bc477987de 0xb0c1e449fb872e 0x27fe49b85dc93fb 0x118c23284410869) (w 0x84410a836e9403 0x148c22184329407 0x281e12682e0940b 0xdda504c9910789)) (q (w 0x1da43354a0b92ca 0x82400386b3141b 0x284612d8263141f 0xf1a509c2610559) (w 0x1a50ac2a91212 0x1d42335c66d0cd6 0xe4231466d8ede 0x2866306865a942f)))) (q (q (q (w 0x1b7c50dc7710d95 0x2876267854a8dbf 0x21124b2c96506f1 0xf9250fc87704c2) (w 0x1a043724a218916 0x1b962d4865e8d03 0x169a511c6dd0ed9 0x167a512c07500ee)) (q (w 0x109c2324a278b52 0x1c403985a69453 0x28b61c8887c9457 0x1c1a517c5bd0b3d) (w 0x19f437747079262 0x1d4e1e4867d8ea6 0x1d02498c52d1379 0x9842cb47418eaa))) (q (q (w 0x28c63b8873e937b 0xaa2519c5810bc9 0x286c39f4937926e 0x286e2d485e48e7f) (w 0x268a380c7690e01 0x109c29149a38a4a 0x10142018254946b 0x21041618796946f)) (q (w 0x28ee15282c51473 0x197a51cc8f71471 0x15ec3264a3d8b56 0x29062d585de947f) (w 0xf924ffc9ff0555 0xe5c3e24a438a4e 0x291e26983e4948b 0xf92524c50707c9))))) (q (q (q (q (w 0x9844314a4b8802 0x293e26783e4949b 0x193432a83250c49 0x294e2928a4294a3) (w 0xb96173821105c9 0x1952173c60d0c99 0x26c252ac34b0af6 0x24dc2ef49b18912)) (q (w 0x1a0c3b6865e94af 0x1c50686f68d07 0xc9c31346f787ba 0x82c00a4a0d8cca) (w 0x126e24d83e48417 0x156a52cc40907c9 0xf8c2898a5b8892 0x15ec3274a5d87be))) (q (q (w 0x22cc0b087ca94bf 0x298e20083f094c3 0x155a4c9c9930aa5 0x1cbc3ab4a6588fe) (w 0x29a626b860494cf 0x109c22e4a6b8966 0x1934128865094db 0x29be049878284a3)) (q (w 0x110c2914a71905a 0x29d608781aa94e7 0x6b253bc7710d51 0x7241bb8a79933a) (w 0xffc2bb4a7b8726 0x15843024a7d8812 0x2a064ce837894ff 0xf12541c15914ea)))) (q (q (q (w 0x11342ea4a85873a 0x1a0e341871a950f 0x16ac2c9471b8a2e 0xbc20280589513) (w 0x2a2e2bf85ec805f 0x1c72546c4e10aa5 0x146c486871d94ee 0x12ac37b4a7782d6)) (q (w 0x140c1f244af895e 0x140452445038a12 0x126e24a849a9493 0x2a3e20b815b0a35) (w 0x17b42f2829b150d 0x179c2e683e4950f 0x24842ab4a9193e2 0x11cc54ac1ad1527))) (q (q (w 0x5640d54a97812a 0x35c01480589533 0x1bc230405981b6 0x265c2a9407780ee) (w 0x1b9c3824a9b8a32 0x2a76003841b0cee 0x181a396ca670e59 0x7344184a6785f6)) (q (w 0x2a4e54981aa953f 0x15d2550c4710bb5 0x20c2551c2250b06 0x2a7c3ef4aa583b2) (w 0x1bfe37f83dc953f 0x6ba553c9910cbd 0x2aae2308aa9811a 0x20c4556c393105d))))))) (q (q (q (q (q (q (w 0x2ac613a82fe955f 0x2ace180800f04ed 0x2a1255ac9210355 0x117255bc7311222) (w 0xd422e4ab988ce 0x2adc2a94abb88c2 0x2af61cb8376956f 0x2afe2ed872d0aa1)) (q (w 0x158430286171295 0xaf406b87809583 0x2fe04680bf0372 0x2b0e3c080ad0fbd) (w 0x177a562c3650ca9 0x2ac45594ac788e2 0x15cc2ba803b044a 0xc7c10b86270b0e))) (q (q (w 0x1584302860b0b4e 0xf9422285c30b8e 0x1e8a559c7ff1582 0x73454d4ac986ce) (w 0x20bc3ef883102d6 0xf92565c3b30776 0x2b3e2598acd889a 0x1952568c33d0ca1)) (q (w 0x2b4e2c38575048e 0x18641f285c7042d 0x1584569865109a2 0x2b5e319882c95ab) (w 0x169a567cacf1565 0x11142e3800f04ee 0x181a56cc3e50976 0x13342688ad5067a)))) (q (q (q (w 0x18cc41683b315b2 0x2acc3ff8acf106e 0x8942ba47ff8ac2 0xbcc3034ab38b0e) (w 0x2b244164acf8c32 0x20dc3198ac989ea 0x1bee37d83dc95ab 0x2b6630380f90975)) (q (w 0x2b6e2ed866d0cb1 0x2b762ba803b07e1 0xfbc2bc4adf8ae6 0x1ffe3ff894a95c3) (w 0x24ae2b9892b0af1 0x168a571c57f0c99 0xdea572c257082a 0x183432e4ae782d6))) (q (q (w 0x1864179860895d3 0x2bb61b3851095d7 0xf72577c16b0a35 0xc7c31346fd8dfa) (w 0x2b0a578c6050c16 0x1552561c1cd03b6 0x2bce22a89d193a2 0x2bd623981cb012a)) (q (w 0x19424c5c98b0aad 0x1cbc3904af78a0a 0x2be60c485228e43 0x58441783b70fbd) (w 0x1e42184afb82b6 0x156a57ec59f0b3a 0x288c32e4aff89a6 0x167456089de9603))))) (q (q (q (q (w 0x17924efc7ff0ac2 0x2540d64ac18afe 0x2c161a883c89607 0x8ba181c2030605) (w 0x8142b1422f83fe 0x9de10082768ac7 0x9ea13cc20104f1 0x80c180427b8402)) (q (w 0x9f6100827c8603 0x28324b0c20312c1 0x7e41324a0d89ae 0x10761e6841c84cb) (w 0x106220dc3cd0835 0x7e41334419879a 0x15f62b3857c84cf 0xbc2309c56b0c25))) (q (q (w 0x15a42dd42f183f6 0x16de2b485b68b77 0x87a258c3cf0961 0x7f42af421f83ee) (w 0x157e0fd86d283fb 0x2842369c3cd1539 0xf3c2574a1183f2 0x27861ef89e0895f)) (q (w 0x1a33ac675000d 0x19bc00346778cee 0x19c633880068cdf 0x822003c673000d) (w 0x1ad410446738d66 0x1ad635b82088d67 0x82235bc6b90411 0x1be41ee42098d76)))) (q (q (q (w 0x1ae63b1863487bb 0x1a8231ac7650c69 0x1d9c34c46a18ee2 0x1a3e3aa868e8d33) (w 0x1a4a351c72f0d45 0x1bd434d46938dea 0x1a9637a86a48d37 0x19ba35dc7690d7d)) (q (w 0x1dac359466f8ed6 0xf763b583dc8d67 0x1ad2338c7610ce1 0x1d8437d46b58ec2) (w 0x1e3a680068d7f 0x1a2235bc74d0d6d 0x1c9438c46898e4a 0x19d639286748deb))) (q (q (w 0x19da37cc7250df9 0x7fc00a46778dce 0x83e107801483ff 0x52102c2050029) (w 0x80c00a42018402 0x83610680148407 0x52373c80d0029 0x209400a46fb8fba)) (q (w 0x1c6641080148dfb 0x52392c8290029 0x3410b4015903a 0x460088216801b) (w 0x7f2009c013042d 0x2a0a0fec56507a2 0x72c54b42178376 0x1d3611683008e5f)))))) (q (q (q (q (q (w 0x277c3aac443149d 0x1d863ff85610b3a 0x2af23b1c99b06ed 0x34101476582c2) (w 0xe441e247678022 0x1dae22685ea8ed3 0x1dc61e3867d0bbd 0x1b523eec71d0359)) (q (w 0x1aa2406c2f10cea 0x133c53447638ec6 0x181c268860a903b 0x20964eb81ac9043) (w 0x2b44416482988b2 0x10d24ebc6331296 0x29a6231845d00e6 0x135c30489d7106d))) (q (q (w 0x17524ebc4d3099e 0x2a0e2f285ed0536 0xf9254bc71d0a39 0xe6c33c49d793ae) (w 0x197c4cf851a953b 0x2b8a55ec39702c2 0x15742c94ad18c2e 0x27a43418a8e960f)) (q (w 0xf1a341c6570f7e 0x3cc25d4b09954e 0x7f433b87349617 0x2c3e038827a961b) (w 0x20c2336c66d0cb5 0x20bc1db87df0d06 0x1a0e20b818f157a 0x1a0c588c53d0f7d)))) (q (q (q (w 0x20fc42085ab13ae 0x1a9c0d646838ec2 0x20c41cb81bf0cbe 0x18cc41683b3105e) (w 0x1f7c1dd8ad68d4f 0x2ab2353cafb0d4e 0x1a9c5884aad8766 0x120c2308837011a)) (q (w 0x2bee1c9890a8d4f 0x1a0c41a84430d4d 0x20fc42085ab13ae 0x8ec2af46838ec2) (w 0x29e653c83788d4f 0x252c588c57f150d 0x275c24a86570ec2 0x344f646838d06))) (q (q (w 0x18223b0c0110026 0x2c561748b138952 0x275c341853b108d 0x25441284548d07) (w 0x2c5e0ad8a74904b 0x2c2202bc24900ad 0x17942f685a9057a 0x149c41c4b098afe)) (q (w 0x2b42341c9d70d06 0x1dbc32e49d78a02 0x16ac20b871a9633 0x2c6e31788368e37) (w 0x2c7e3418b1d9086 0xf12590c71d0a31 0x114a591c1ab1206 0x175a592c5db0e0e))))) (q (q (q (q (w 0x2ca62d38b27852a 0x2bf2595c03303fd 0x1be43a44b2d8b7a 0x16ac2ed45b78b6e) (w 0x2cbe2bf8ade8e93 0x1462379c6f30791 0x110c2ce4b3182b6 0x2cd60ea89929667)) (q (w 0x17ac3df82bd1062 0x19a422485430716 0x150c1f247bf8b92 0x105428b4b378a82) (w 0x277c2b084a90b3a 0x2cee12b89cc9673 0x1d8259ecaa50aa5 0x7641e24b3f85ba))) (q (q (w 0x2d0e2d586589683 0x17925a2c5810ae5 0x179a5a3c40307fe 0x20c25a4c5eb0812) (w 0x2bc25a5c2bd0792 0x3ac5864b4d8ac2 0x145c2c980610046 0x1cf422984550a36)) (q (w 0x154439389cf132a 0x15842ce4023882e 0x164e30d860681d7 0x12cc4ef4b0d85e6) (w 0x10942ce4b4f87ca 0x111c0694b518b7e 0x2d5633c873a96a7 0x154a5a7c425169d)))) (q (q (q (w 0x7344bac65d12ea 0x20c441787df0726 0x154a5abc3b30776 0x2d6e1e28b599306) (w 0x9525aec3470aed 0xf7c2eb4b5f809e 0x3ac2d387ff052a 0xfb42bc4b618ac2)) (q (w 0x158417e89ed045a 0x15e4201857496c7 0x2cd61c88b3496cb 0x1584075844315f9) (w 0x2da64bd81aa96cf 0x2dae203840d12d1 0x12ea5b6c0ff01f5 0x176a5b7c431001e))) (q (q (w 0x16045414b718b66 0x2c840d54b7387be 0x1d7e33c875e9643 0xf925bac34b0789) (w 0x2c9a299c5330a5e 0x2c9e2ce85a7089a 0x19741a5860d0c9d 0x1ca4488876f078a)) (q (w 0x2c2423385550e62 0xec1174b098afe 0xf225bbc5750ae6 0xd045bb4b798696) (w 0x2dee2ba8ad30caa 0x17941268b3f0945 0x16fc2ce4b3f8bce 0x2dfe2c483e496fb)))))))) (q (q (q (q (q (q (q (w 0x2b7a5c0c5850ae5 0x2de25c1c5730802 0x14141f24b799222 0x43c5494b858a1a) (w 0x2e2626b8a50970f 0x23ea5c5c57f15c6 0x294247dc4d30892 0x1792528c3e10b12)) (q (w 0x9343b04b8d8b7e 0x2e462e183e4971f 0x2d2e1a58b4b1691 0x4ce0638133035d) (w 0xf1a5c9c3930789 0x15fc5c14b958726 0x2e662bf8b7a972f 0x2e6e31083610c9d))) (q (q (w 0x18925cec3610ca1 0x161c5624b9f864e 0x179c12686549743 0x2c7a5d1c5bd0b16) (w 0xe45314b1f87c2 0x2e3624d8b8c94c7 0x274c23887290aa1 0x1ffc2bf8b391082)) (q (w 0x3aa5d2c40d09d6 0xf945d28839084a 0x10344ef87ff099a 0x2ea62b08b82974f) (w 0x252c58e8451174e 0x178405f8554974f 0x1c2c4f9872908aa 0x1c7c4e984470882)))) (q (q (q (w 0x2ce4238841515fa 0x16144208b610ffe 0x145422885610afe 0x18645ce40bf8af6) (w 0x2c7405f894a888f 0x2826504865c817f 0x20c43d181d9155a 0x2dda59cc34b06ce)) (q (w 0x2ce42b08b9d95a6 0x2fc32686550c1a 0x211c5d38b1d1296 0x16145a78b60817f) (w 0x12dc3054b4f8afe 0x2eb62b08b7a9757 0x2e9c05f8839169e 0x2fe58e883b1296))) (q (q (w 0x2d3e2288ba51751 0x19342c287ff16cd 0x20ec2288515169e 0x103448d47ff8c2a) (w 0x16143264b4f8802 0x20e44988b4f174b 0x2c7405f86150ffe 0x16ac55f40bf9296)) (q (w 0x15fc42047ff88e2 0x252c55fc57b0ffe 0x17ba5d3c4eb107e 0x8a5d4c5cd05ba) (w 0x2c22011c4710b56 0x2c4c28b4baf8726 0x1c9c417899505f6 0x76458485530726))))) (q (q (q (q (w 0x193c1b388310f46 0x2dca5d8c94b163a 0x18345ab4bb3880e 0x20b420b8bb116af) (w 0x13ac01188410c66 0x20cc3fe85f1107e 0x211c41b8b1d174e 0x145a011c83b017e)) (q (w 0x273c4ca88f909c6 0x2e9e23885510e4e 0x2cfa5d8c57f1082 0x1efc2e589111696) (w 0x2e9c2a988410e62 0xd945cd876108a2 0xd9c3d1883103b2 0x105c2758bb10c9e))) (q (q (w 0x252c58e8615107e 0x8c41b8633105a 0x1e02011c83b017e 0x119c2398a831752) (w 0x2e9c26f8b24967f 0x15fc42084710b56 0x2ce2592c4170af6 0x252c32686550c1a)) (q (w 0x20dc319882d164a 0x2c9641f894b108e 0x20dc3198ac91761 0x2c9430a864d0ca2) (w 0x252c58e84170046 0x8e05f883f1076 0x1ce430983db0af9 0xa1435b86b30eb6)))) (q (q (q (w 0x197c11f831507b7 0x27cc3b785df0cb2 0x1ffc2a8872b0e52 0x1ffe2f884710b56) (w 0x1ffa564c10d0355 0x2c223ffc4eb0c6e 0x1e8c41881d9155a 0x2c96423894b06ce)) (q (w 0x21045928b570c9d 0x2c743fe883d0ffe 0x211c55f8633105a 0x2fc41f84eb106e) (w 0x24c23ffc94b1076 0x6c40f94b25881a 0x103c51c80d501b6 0x14d447d85cb0542))) (q (q (w 0xaf41c586691262 0x1cc448883c9078a 0x20c43b081d90aa6 0xd2c1b383650f46) (w 0x18545928b9b0c9e 0x20dc319882d0ffe 0x8c41c883b1296 0x1d0a0d8c4eb163a)) (q (w 0x7642ab41f39302 0x2c9622483e48fff 0x1e8c59cc3670ca1 0x2afc56d84f50c1a) (w 0x21042d584710af6 0x1ffa55fc94b0afe 0xd9c3d1883109ea 0x244455683c48fff)))))) (q (q (q (q (q (w 0x1e8c418873103b2 0x252c1a583670ffe 0x2afc23886550fff 0x252c41b8633105a) (w 0x1d82556c83f108e 0x2e8422387ff167e 0x2afc55688410caa 0x211c41b8633105a)) (q (w 0x1ffe41f894b163a 0x1934556c5851261 0x20e40d887ff0c2a 0x252c58e80bf0046) (w 0x11c43a440239076 0x186417b8608817f 0x1d262338a1a8363 0x2e3a3ffc08501a1))) (q (q (w 0x286e2f285ed0b82 0x181255fc5cb0cd1 0x16143414ad995b2 0x2cfe4a58b1d0046) (w 0x2d2e34185071759 0x27a641889e91411 0x156c1cc81b91411 0x23dc13f849d0d66)) (q (w 0x1ce45d087611062 0x20dc319857d105a 0x1dcc4f985df047e 0x20fc2d58adb0cb2) (w 0x18dc3fe883d1696 0x1864306884707e6 0x2cfc32a834b0c9a 0x252c58e86830a0e)))) (q (q (q (w 0x7b44f447618046 0x11d43c0855b0372 0x1834423876108ce 0x2cfc32a834b0c9a) (w 0x2c7401186830a0e 0x286c5b947619296 0x162432686550c32 0x2c7c3b088410936)) (q (w 0x8c58e86830a0e 0x43c4f547619296 0x1d8430a8ba48f03 0x2c7401186830a0e) (w 0x2b0c41840239296 0x27a62df83e48ec3 0xf9250dc5c91709 0xa5413b4ac38842))) (q (q (w 0x24a6119892895b7 0x1c064df87010835 0x118a58fc4f51679 0xd9c5ce47618ec2) (w 0xd2c3294b3d8caa 0x2d2e39685de967f 0x169c5abc07108c1 0xfac22e4b8f8856)) (q (w 0x2df62108b7c974f 0x2ea616582cf0cf1 0x182a183c3070abd 0x145c25489df16c6) (w 0x1054213842b1072 0x18cc416856116c2 0x8c41a883716c7 0x2ec63938995163a))))) (q (q (q (q (w 0x1d8425483eb13bd 0x2d8421388391596 0xf923b0c633105a 0x27b44ef8bb5896a) (w 0x2a7a5dbc3ef07d6 0x1d8441b4a9f8776 0x2ec42a884670aa6 0x8c41a8b1d1076)) (q (w 0x177c11f83da8ec3 0x2aba11fc3150bb6 0x18cc41683db8766 0x1ca43b7865f106e) (w 0x2abe423883f0b56 0x1d7637c875d0c25 0x20dc56bca9f15ad 0x20ec3b08aaf0aa6))) (q (q (w 0x139448647619082 0x1f7c1d9882f1596 0x2abe319882d0776 0xfac2bb83410c9d) (w 0x2abc41c89310b0a 0x1ac430a8633105a 0x2b5c01188350e62 0x2b2e2218a46955f)) (q (w 0x20dc5578ad70aa5 0x2c7441d88450ec2 0x11dc3ae47619292 0x197c32c823f062a) (w 0x20f45b1883f0b56 0x8c41a87fd1066 0x265442388410be2 0x1dbc39589f30e4e)))) (q (q (q (w 0x20dc27884ed0e52 0x18cc116882c847f 0x277c1f284b513da 0x2edc48d85790b0a) (w 0x15845b084210856 0x20f654f85548ffb 0x1f7c3bb86b11219 0xf6c1dd882f0cbe)) (q (w 0x16ac41e854f0766 0x1ac420f8aaa8a9f 0x16143ef877707ca 0x19541dd865f0c2e) (w 0x8c41a83db0ca2 0x20e454f855508ce 0x138441683670a9e 0x20dc27a87a30c66))) (q (q (w 0x20fc42385ab09d6 0x8fc41b88410ffa 0x8fe0118835108a 0x1d722a7c75f0c25) (w 0x118218ac315098e 0x185c302475f8856 0x197c18a86588ffb 0x2c7411f883a862b)) (q (w 0x2b5441d423f8ec2 0x2c7411f86150ca2 0x8fe422876109d6 0x20ec3b0863713e9) (w 0x1084487423f847e 0x11142f2476187ca 0x2a7c5848830905f 0x20dc319882d07b6))))))) (q (q (q (q (q (q (w 0xf6e423823f1076 0x2a0a41cc4851441 0x20f61f2848b0b12 0x211241fc57f1759) (w 0x2dac52343db87b6 0x211e48987309083 0xd2c5528b1f1062 0x143432782bd0f46)) (q (w 0x17b22c4c58913e2 0x1efc52347a3849a 0x20dc2c4861509d6 0x185457145898c2a) (w 0x20ec42283db0b12 0x143a11fc23f163a 0x8fa1edc3df07c6 0xc6c180423f9292))) (q (q (w 0x16264178a828a1f 0x155a3dfc41508c9 0x20ee2ed882f8e5a 0x211623286b11551) (w 0x15da487c22d15c1 0x9da4a4c22d07de 0x103449549df8856 0xdac32a49ed8ae6)) (q (w 0xfac5c049f58b0e 0x161c1b2864e9443 0x2a9639685e0953f 0x252a554c47f14ca) (w 0x2c6c42186830a0e 0x26641bc4aab847e 0x2b561a08576955f 0x161441683eb0caa)))) (q (q (q (w 0x1a0c41b894b0c66 0x20d45558b1b1086 0x29a2011c23f0046 0x2dac534423f8802) (w 0x19a2341c3df0802 0x135c1f2494b889a 0x2b5e47d864c9557 0x156c58dc5071355)) (q (w 0xf9422685e4963b 0x2d862418a48963f 0x2d2e23f8b4b14c9 0x1462552caa50aad) (w 0x15844954b6382c2 0xdc07981fe9257 0x2e06314885e96d7 0xa1c21e84c9061d))) (q (q (w 0xc3e0c981910476 0x155a5d6c1731005 0x264a5d8c45709be 0x16ac42c4bb7873a) (w 0x2eee4c28b949773 0x197a5dec5610b4d 0x5d45d64bbf872e 0x2f065538b94975b)) (q (w 0x29025e1c1d71095 0xa2432f4bc58cfa 0xf14188865c8513 0xb0433943118732) (w 0x25945ca4bc7857e 0x5a433a4bc98726 0x14e41f24bcb82ca 0xd541e24bcd8a7a))))) (q (q (q (q (w 0xb041044bcf871a 0x444014bd1857e 0xd6c33c4bd38026 0x2f4e0068bd297ab) (w 0x18125ebc1d91095 0x1f025ecc4d5099a 0x15845ec4bdb8382 0x2f7e059846497bb)) (q (w 0x212a5f0c4cd0975 0x134c5214be383b6 0x14045c68a489487 0x2c2e2668b0a97cb) (w 0x265e2a989970a2d 0x1625f3c53d0a05 0x16606d82530822 0x94e07585611651))) (q (q (w 0x2e0c594c40d07c9 0x2eaa5f4c56117ba 0x181a5f5c80305fe 0x213a5f6c2f70c32) (w 0x11fc2388783015a 0x2fc60ad81ac97df 0x14c45f9c3eb07c9 0x2fde0e987ba97eb)) (q (w 0xe5c4fd8a231479 0x2e265c4864c97f3 0x24da5fdc48b08b9 0xf1a49bca4104c2) (w 0x133c5924bfd92ca 0xc7c1804b258a46 0x283a5ffc60b0c0a 0x2f145ca4c018502)))) (q (q (q (w 0x92c1174bc585a2 0xf1a601c5730af2 0x53a602c39103a2 0x1b7c1ba4c0781fe) (w 0x169c56d859c9813 0x302e39f859695b7 0x2c92606c40d0aed 0x303e232846107fe)) (q (w 0x168a417c82f1481 0x19b42ee4c118b52 0x1954328857b0c1a 0x1834275864c8cdb) (w 0x2c161628b049827 0x166260ac909054d 0x19945cf4c17882a 0x9f6038827c973f))) (q (q (w 0xd601980350af1 0x304260cc2c31729 0x12f2608c5df04ae 0x2be657c8c1b899e) (w 0x193a60ec57f0ae9 0x2ddc5ce824709aa 0xe541ba4c1f8aea 0x110c230439585d6)) (q (w 0x308e05a87789843 0x26aa612c3eb1819 0x27c44f44c2787d6 0x1d9a615c5eb1853) (w 0xc641c2859f0b8a 0x30b6328825112c2 0xe142d3851f15b1 0x30be30a86050c0e)))))) (q (q (q (q (q (w 0x2ca64b08b290c9d 0x181407c8c2d185e 0xc02616c6150c0e 0x110c18d85a50706) (w 0x19a21c1c5c30cd2 0xc643b385c5074a 0x1696328825112c2 0xe0c2d28bd91859)) (q (w 0x1854303860501f2 0x9342f685d68707 0x1034327836d0422 0x169c5c283e5125a) (w 0x2ca41c28bed0b3e 0x181c30280f90706 0x11142d345a597b2 0x109456c4b298b3e))) (q (q (w 0x2f642d2844d0b3a 0x25c04e877e8b4b 0x1fa4049878a985b 0x11d42f04c2f985a) (w 0x20ee238883a9863 0x220c3f281cb0f0d 0x1fa40ac87c89867 0x5643e94c3590ce)) (q (w 0x167a61bc8730fea 0xb143a94c398b82 0x30ee40e83e48ea7 0x1d9c4b0826f1652) (w 0x169412886510632 0x1614303860501f2 0x11522d2c5a50c9a 0x30f6451896188e2)))) (q (q (q (w 0x1f9261fc079164d 0x1bf2620c87d013a 0x201a621c011001a 0x31160098011001a) (w 0x311e00680110df5 0x311a383c70708a9 0x20844ac4c478026 0x112c2ea49598c0e)) (q (w 0x31262f385ed0bab 0xf2625c4eb0299 0x15842bc4c4d87de 0x31462b08574989f) (w 0x188a629c4cf0975 0x17142cf462389ae 0x315e24d85ec98ab 0x7f262cc5bd0bcd))) (q (q (w 0x114a62dc6790e6a 0x105c22a4c5d882e 0x318652d854898bf 0x1cda631c6150cd1) (w 0x11342e94c658d76 0x2c4e3068b128ba7 0x319e1ef83e10a91 0x19a2634c5ab0fe5)) (q (w 0x12741f245d38ba6 0xa546234497892e 0x26ac498854698d7 0x151e26b8b370892) (w 0x761fe801d0089 0x1f82022c3e30945 0x1fac4e1863306ce 0x31b6238855487fb))))) (q (q (q (q (w 0x31be16e82df188d 0x2dca638c0510299 0x2b5a5b9c3e10936 0x151c3344c738c2a) (w 0x31d62bf85e68a8f 0x31de31083a10cd1 0xd943fb86310fc1 0x162c12886550c2a)) (q (w 0x23ec2c587a298f3 0x193c33085e498f7 0x162c63c88fb18f6 0x31ee2de866898f3) (w 0x311a63ecb9b1371 0x31e62bf8c7d18f2 0x1fb263ec6330fc1 0x105c28d4c7f882e))) (q (q (w 0x320e24f83e49903 0xbc2642c2bd1225 0x1b0c36a821f040e 0xde401080e90cea) (w 0x1b7415382a906ea 0x9841e186e9123a 0xaa40308378840f 0x1ba4643c91d0dba)) (q (w 0x81e13083c3040e 0x1652643c261190d 0x15843034c8984c2 0xf9422180ea9917) (w 0x2b6a645cc8b0c2e 0x8941118301001e 0x182c30c8ab1188e 0x1bea646c5610c0a)))) (q (q (q (w 0x31f261fc0f9187e 0x181c30c8c47044a 0x15845948c8d187e 0x3ac2e185c70fd6) (w 0x323e5ee83e50842 0x30fe3028c3f0c0d 0x30fc3238c8f0ae9 0x2df421080eb0b86)) (q (w 0xfbc2b08bdd07ca 0x2b4c6234c3f87d6 0x32462b08619191f 0x3ac2b0844b171d) (w 0x2acc6234b8f8856 0x2e3c129838305e6 0x2b8c07c86fb0856 0x158461f8c910c0e))) (q (q (w 0x10845da4b8f87de 0xa5413880eb0df6 0x2e3e1f583ef171e 0x10ac1f284b50df5) (w 0x15845c785a71652 0x15d25c7c3eb07de 0x32346238bb58b0e 0x2ca421080eb0b8e)) (q (w 0x181430b861907ca 0xfac1f78561171e 0x2c25d45c79386 0x2e3e1f2842507e2) (w 0x2dbc25b842d0df5 0x30bc15e80d496df 0x1fd261fc2ad054e 0x30b422b84750bda))))))))) (q (q (q (q (q (q (q (q (w 0x323a616c0d50efe 0x2dbc07585a7052a 0x15841ef840107da 0x270c30c86170b8e) (w 0x3ac2c38c6a991f 0xf945c78adf1652 0x185c2e38561191e 0x3232635c9c30c32)) (q (w 0x311c2c385750076 0x270c2b080eb052a 0x185c1f28b290886 0xee2b089c30c32) (w 0x1fac37d82fd18f9 0x31ac305803b07da 0xbcc63e403b8ac2 0x2e3a635c5610c0e))) (q (q (w 0xee43288adb17ba 0x181c07c8301067a 0x16925c7c5610c0a 0xfb46358b8f05f6) (w 0x181c07c87eb0df6 0x171c2b0803b0c0a 0x258c4e6403b9386 0xbcc5598c470b8a)) (q (w 0x158430a83830c0e 0x19342c283f087db 0x3c004860517c2 0xec13885a7085a) (w 0x258e2e385611386 0x16145b2833f0ca9 0x258c30b83e50802 0x2acc62382711652)))) (q (q (q (w 0x15844e1803b05e6 0x2e3e1da8b9c92c7 0x2ca41f284010b0a 0x185c30c83011562) (w 0xec00780090ac2 0x258c2d289631386 0x30fa4b1c9c30ac2 0x9141248c2d131e)) (q (w 0x1b462389f90fbe 0x1fa412b829504e6 0x2ca45b7406d8432 0xec00485c70b4e) (w 0x15844b188210c16 0x171c1f3806c93f3 0x15d403c80eb1456 0x27e41388c470b0e))) (q (q (w 0x181c30c83ed0076 0x1b62b089c312c6 0x16fc1f289f115a5 0x161c2ba824500da) (w 0x1e413880eb188e 0x181c410861913f2 0x15844e1803b12c6 0x16fc2c083e48077)) (q (w 0x16341ef825280db 0x18642e3c61b00da 0x311c17986071042 0x9cc13880eb1806) (w 0x15e4125800900f2 0x9c601d891b0ac2 0x9dc07c822b0df5 0x18645f686050c0e))))) (q (q (q (q (w 0x1bec115827692c7 0x181430380f905ee 0x27e430e85c693f3 0xa542cd8c4712c6) (w 0x246c2b085790496 0x9da2e3c2710076 0x1b6430ec2290766 0x15842bc821512c6)) (q (w 0x322a4b1c2710076 0x134430086270b0a 0xec48d89630b8e 0x1d363a686fa8b8f) (w 0x171c30349f981f2 0x195c137827113f2 0x15e41258963188e 0x171e01d891b0ac2))) (q (q (w 0x1d3400582fd1805 0x18544e1474d8af2 0x182c30385c70ff6 0x9bc138826b0e9a) (w 0x15e41258963188e 0x9c601d891b0ac2 0x181c2e3c2f30db1 0xfb42e28c470c36)) (q (w 0xec48d85790496 0xfb62b082710b3e 0x85411483b50601 0x30bc16389fe92c7) (w 0x28ac21580d50efe 0x86448d857b0e9a 0x16a42d3803b0af2 0x1f7c2b082710b3e)))) (q (q (q (w 0x1d3417d86d88e9b 0x1044313860712c6 0x92c2c683e10812 0x1fd401d891b0af2) (w 0x175c150829b042a 0x9c42cf83ed1652 0x161461d43ed8ac2 0x2ca401d891b07da)) (q (w 0x20821f6c56104e2 0x30e40368c470b8e 0x15e412583ed0afe 0x9c42cf803b1236) (w 0xbe441043ed8ac2 0x92c61c806d188e 0x167c01d891b0af2 0x171e1f6856104e2))) (q (q (w 0x1b661f086171255 0x2bc43a6c58507c9 0x181462385c50db2 0x15e412580f905f2) (w 0x2ca42cf803b1236 0x171c1f6856104e2 0x311c2e2862687db 0x85430d85d68db3)) (q (w 0x20841f285850db2 0x2ca42e383ed0c0e 0x15e412582710b3e 0xee2b0803b1236) (w 0x1182138c42708c1 0xec21f6c491015e 0x16321d7c3af042a 0x13dc3d843b18812)))))) (q (q (q (q (q (w 0x13d446b44f389e6 0x1eb2279c4f30f6e 0x2aaa27bc8b509fa 0x13f62ad8a5b0812) (w 0xc7c30080f90605 0x13cc27b88be8b8f 0x13de20b88e889e7 0x18063da84f511a9)) (q (w 0x1b661ef85031319 0x30a23efc03b0fed 0x1954624864f09aa 0xf7c21a88fc9257) (w 0x27e62c58c4892c7 0x87a4ffc1bb1591 0x1ce435d83dd000a 0x159c11c857d0e6e))) (q (q (w 0xecc1dd87e2800b 0x1dfc0ed87ee8e6f 0x11c4427473992aa 0x4040aa495590b6) (w 0x2bc604e884e9593 0x19425b7c4710aad 0x30b62808c2989ae 0x30e61c881d5130d)) (q (w 0x30ee5c283691591 0x53419081b50349 0x200a0dac1011592 0x2e7a61fc11f0246) (w 0x1ce46194b9f89ae 0x7611b801c9867 0x1d9a61fc125187d 0x6ec58b47678026)))) (q (q (q (w 0x1a0e2038682962f 0x1d724f0c3e313c1 0xf34380475d8ad6 0x2ede0ea8bb68e03) (w 0x6d24fcc21113f1 0x18741a441b583ba 0x4ac005812c83bb 0x208431386068257)) (q (w 0x24005818a825b 0x246c2b08adc8c3b 0x2b764c085528c4f 0x10c2635c4171579) (w 0x1dbc51e4c7d8882 0x1652646c7291917 0x2d942c64c8f8b56 0x1e413b4c918aea))) (q (q (w 0x9da649c59f0b3a 0x273407580790522 0x2d565aa857c992b 0x1bea64bc3270c9d) (w 0x175a64cc0b70166 0x1c9264dc59f1652 0x327600680110026 0x2afa64fc4170b31)) (q (w 0x22c1514abf8c46 0x4c102408b8ba2 0x7fa650c00d0022 0x11d44564ca38026) (w 0x105428d4ca58f32 0x32366468c6c994f 0x1952654c72d1481 0x167a203c409080e))))) (q (q (q (q (w 0x1dfa655cc9b0536 0x2c4c32e4cad858e 0xec3f94b138a32 0x3282658c7f7195f) (w 0x292a659c36106ca 0x307e2bf8b9d183e 0xf0a65ac4e7035d 0x80265bc2a91212)) (q (w 0x203a65cc013001a 0x203e0098011001a 0x25423e6c1590f99 0x2dda605c2611816) (w 0x18543274cbb8afe 0x229c20b88c2997b 0x1f360b587cc997f 0x330608d810d0f59))) (q (q (w 0x330e424826110b1 0x33160b0816b0f75 0x1e9c3f1810f10d1 0x1e940878850998f) (w 0x24ec4a24cc99982 0x4c6214ccb8552 0xaa44c784549887 0x33360498cca931f)) (q (w 0x248a667c4930bd9 0x1162491cc6d013a 0x5644ff4cd1813a 0x335617b859299a7) (w 0xf1a62ac26f18a9 0x7141e24cd7858a 0x8e42be4cd986a2 0x337604e88a699b7)))) (q (q (q (w 0x273266fc09d12d5 0x21c2a24ce18b52 0x24c4f54ce3834a 0x28841f24ce58586) (w 0x18c431988bc99cf 0x194427e865499d3 0x222227ec1e50a16 0x255a675ca3b11ee)) (q (w 0x9341714aa7954e 0x33be2d58c8899db 0x1822678cbe70f95 0x7944b942fb85f6) (w 0x25ce557851a83cb 0x81a557c62b1165 0x18a4316838d06ae 0x84410c8c9099e7))) (q (q (w 0x1e412b8277054e 0xa942b080eb139a 0x30406b878c99eb 0x6b2060c1b908ce) (w 0x333267bc16b0126 0x24c3f54cf984c2 0x2a761cc8a9c99f7 0xa9a5b8c47716e1)) (q (w 0xb1441b4c099812 0x183c3088c5a99fb 0x8ac570460f8cb6 0x18465d487348457) (w 0xa9c1548021043d 0x316e64586ea95c3 0xfec2ab4c8b878e 0x2f5267fc47d0bb6))))))) (q (q (q (q (q (q (w 0xf1c49c838f071a 0x5e44bc4bd5858a 0x30604680c09a03 0x2b82681c07f0349) (w 0x247a682c6730d76 0x26042aa4d0789d6 0x342e2b08ce89a13 0x2cea686c0a90ef1)) (q (w 0x190c56e4b3b8b52 0x282632e8a090eea 0x282431e863b16b5 0x28c21484608c77) (w 0x214468586068c7b 0x59c3354a099172 0x343e2bf864e96b7 0x19442c2853317c1))) (q (q (w 0x142c3284d118c9e 0x15841118bb49a27 0x253c30c88130447 0x33a445c826b1412) (w 0xa546244a0990a2 0x2ed645d89db18ea 0x34563c684a10bd5 0x1cf468bc76d1479)) (q (w 0x346e2d585951a33 0x253c68d82b11769 0xe4c32b86070aba 0x28242c7825710fe) (w 0xb5440942b190d2 0x22ec5da8d1b85b2 0x7f43088956976b 0xdd41ca8595065e)))) (q (q (q (w 0x1db448886810e7a 0x2ed42d5865b0eee 0xac4306894f0c32 0x195c4288811116e) (w 0x163c12b887f0726 0x33a42f888691412 0x2bbc45942b190a2 0x255a308c415084e)) (q (w 0xffc48885ed057a 0x1b432d891b0eee 0x181c410860d07ca 0x27342b085a90b7e) (w 0x30422c406d8726 0xf9c1a583c508a6 0x246c32a8911139e 0x1db4150829b1146))) (q (q (w 0x28845a785850eee 0x10541f2865b1026 0x88c30686190b52 0x2ca42cf85a71042) (w 0x21444a78d0b0b4a 0x30645c887f0726 0x2142229c4910ab5 0x1182060c0c119d2)) (q (w 0x1e32222c445056a 0x2f9c229459f85a2 0x2ed629c84969413 0x14f42818d1d8ab6) (w 0x34860e68b089a3f 0x348e6908a3d1175 0x18342398d0715c5 0x16a416d865b0f1a))))) (q (q (q (q (w 0x341e2bf8ac10bda 0x196c2d48d1b18e9 0x13ac571860d0c32 0x341e6838467123e) (w 0x196c2bd8c13123d 0x22ec2d580bf08e2 0x1dbc6914c139a0e 0x7341e2894f0dd6)) (q (w 0x6e44bb4d1b916a 0x316c66c83c50f5a 0x25de30484b31362 0xf9462b84450bc9) (w 0x2dcc2bf89d7091e 0x5ac4ca8518888b 0x2f1268bc3931a2e 0x119c248878d0392))) (q (q (w 0x12a468b88b29a4b 0x25de1c9860912ee 0x1eb40dc89c50ab5 0x1ddc4888cd9078a) (w 0x34944bb860d0cb6 0x214422288bb0b56 0x253c2c783930cae 0x6bc2858cc8888b)) (q (w 0x72404a890115c6 0x204c3c686e90c32 0xb6416a82db12ae 0x15fc4eb8c57057a) (w 0x345e62d83c492ef 0x6fc2ad8cf10f59 0xe4c68b81b9038a 0x176c2808a3e99e3)))) (q (q (q (w 0x1bbc3c689f3092e 0x16ac1c983c5178a 0x347c3e545db88ce 0x6fc3d68a3f8f1a) (w 0x176c0dc81c50392 0xf922edc94f19e2 0x21406d853d00a2 0x1e343e58813092e)) (q (w 0x6fc15e89c513ea 0x255c3d681b90392 0x1ddc4888cd9078a 0x183430b86190cb6) (w 0x25dc45d85ab0bb6 0x346c4a784451146 0x11163f5839310a2 0x234057859f12e1))) (q (q (w 0x141441d88a3125e 0x19442bd856d09d6 0x167e0e686070c9e 0x2dc40fe84191511) (w 0x2d5439a87051542 0x33fc1658ba900c2 0xf1c48681af0356 0x1ac439e89f31302)) (q (w 0x1db43b987751222 0x167c306865b0eee 0xccc69088bb0b56 0x204445b88b5039a) (w 0xd4c1a585f10726 0xd443d6834d069e 0x167e0f7855a8597 0x19b4168878d092e)))))) (q (q (q (q (q (w 0x195430b89db0b56 0x1eb4165850b0ca2 0x11141a589bb06a2 0x1fac43f839310a2) (w 0x21441588ce90182 0x28fc45a40c190d2 0x6e40e681c9037e 0x30c2158c1c50f5a)) (q (w 0x208425d42cb85a2 0xef406044458c16 0x130c1fb875c8183 0x15542a982eb086e) (w 0xddc28d85190cba 0x266c4e9876f0e4e 0x126a175c6a91202 0x274c58945db93ae))) (q (q (w 0x132c3ae47358ede 0x64432e843b07ee 0x10ee2a9865f0aaa 0x28d241dc47f0aa9) (w 0x109c2d38603032a 0x2b24015812e832b 0xbe418e8319029e 0xd341648a0e85f3)) (q (w 0xf141e38113069e 0x23c33f86e90356 0x29ec37186dd0122 0x22ca047c39306ee) (w 0x1e34047816b0a56 0x204445b88931a3e 0xb2624b855a8123 0x341c45c8d0b1955)))) (q (q (q (w 0x22e218ec6571826 0xc7445181951a46 0x1dbc42888b5129e 0x260437789f30dd6) (w 0x6e415e83c70de2 0x95c45987cb0a56 0xddc1ba816b02b2 0xaf41e386e90dba)) (q (w 0x21fc1c980c105d2 0x6560dc88690fd6 0x261a4bbcbaf10d1 0x25dc45d82d108fe) (w 0x7a445a878d129e 0x6e4434839303d6 0x86412b82ba930f 0x6bc19d8375011a))) (q (q (w 0x1ba448086d70dba 0x1eb4664835119b2 0x1e3215dc39310a2 0x10ec45a81ef011e) (w 0x1db41e28353069a 0x1b7435189810dd2 0x1f2c0ac83770dc6 0x6e40ca82bb130e)) (q (w 0x214440888b71126 0x21fc1c980c105d2 0x65643485f10fd6 0x303c2138c8b1171) (w 0x228c4bb82b51176 0x1dbc428894f063a 0x260437789f30dd6 0xdd412b81570de2))))) (q (q (q (q (w 0x1b741bb816b1166 0xe4c15e83c70dd2 0xad643480c105d2 0x1f2c15a852b1169) (w 0xddc0b581591166 0xaf41e386e90dba 0x21a41c980c105d2 0x2e1456883e4856b)) (q (w 0x95c67088b8863b 0x26041ba8c130bbe 0x1bc436e876f13e6 0xf1c37486eb0dde) (w 0xf1236bc4710726 0x261e48686e90666 0x5ac1bb82eb0dba 0x28d2175c62d0726))) (q (q (w 0x22e468585a50b8e 0x11fc36b8bc51146 0xbac459894f05a2 0x214406082e90be2) (w 0x14ca36bc89310d2 0x3c4076814d00a2 0x14ca51fc2f90602 0x1b5c3c68a3f0a1a)) (q (w 0x17c417588b3129e 0x214406082e90fd6 0x34236bc89310d2 0x29c0238b85010e) (w 0xc044bc878d05f2 0x55c07a817f011e 0x21a440888b71126 0x1fac06082e910a2)))) (q (q (q (w 0x1b5c4bb88ba811f 0x253c17588b3011e 0x30417488511126 0x21a40ca82b50be2) (w 0x1faa047c87f0fd6 0x19fc4c340918122 0x5ac1bb86e30dba 0x10ea175c7eb1166)) (q (w 0x2604374876d0622 0xddc37186dd0d46 0x23c31687cb02b2 0x30417488511126) (w 0x17c43f5887f0726 0x2ba4328408f90d2 0xf141a589bb0a16 0xddc36e86e90eda))) (q (q (w 0x22d404887cb02b2 0x3041748851011e 0x21a43f5887f0726 0x1445e6408f832a) (w 0xc0407880ed029a 0x1e343e589c505f2 0x7340e481bf116a 0x1fac43f80c1011e)) (q (w 0xad415d408f832a 0x21a404787ad038a 0x1fac43f80c105d2 0x23e1de885119d2) (w 0x37c00f83f70ded 0x197421e805d0996 0x6b40d585530aaa 0x26043b681930322)))))))) (q (q (q (q (q (q (q (w 0x1b8c36e86a30cfe 0x7e1cb815906ee 0x2461d483ab1025 0x2cda060c58318b1) (w 0x22fa06fc5cb1692 0x18544a740ed8c5a 0xad6631894e832b 0x24c215dc4f90dfd)) (q (w 0x1ba466c42f99692 0xe440ac89ff1202 0x13e602880d88877 0x12ec0798c4b1535) (w 0x182445a816b0952 0x68c29f88b300a6 0x150459b8665033e 0x14e3f580910a6a))) (q (q (w 0x1c8c35883371219 0x12a40ca8608833f 0x2144175819f0a32 0x21fc3f588b302d6) (w 0x13ac5d2894e8347 0xbae30484a91536 0x5ac17586610569 0x2cdc29f88b3116a)) (q (w 0x1fac43480530a6a 0x13ca029c08f1182 0x14642a984a912de 0x1aa448089d30e4e) (w 0x22cc45a816b121a 0x14c66485350a7e 0x23c46087eb10d2 0x132421e86f680a7)))) (q (q (q (w 0x154c089811700ba 0x6b40c981910aaa 0x240435089811532 0x56437486eb0de2) (w 0x26ec2868650856b 0xfcc15a83c50696 0x224c45a81a31262 0x1fac4288811116e)) (q (w 0xdda0d1c87f0722 0x2d8c3918681033e 0x12a40d185291166 0x21fc1c888510c12) (w 0x23040ca87eb02b2 0x21a402987cb011e 0x1f2c21d87ac832b 0x14c0ca887f0fd6))) (q (q (w 0xdda029c85110d2 0x14c45e419582b2 0x214443482e905de 0x5643b18cd280a7) (w 0x130c21b86f6833f 0x44c08b80650347 0x2bbc28c85530aaa 0x1c844c0890d128a)) (q (w 0x5ac1bb86e30cfe 0x14fc45983f3116a 0x22dc4498535166e 0x282a15ac7eb1022) (w 0x17433542eb82b2 0x2a640d68113022e 0x64c143867302b2 0xddc37186a30cfe))))) (q (q (q (q (w 0xf1c1e2834f069a 0x214440888b71126 0x1f2c175815910fe 0x1763f58851056a) (w 0x44c08b80630345 0x2bbc28c85530aaa 0x26040d581ad06f6 0x1bc448086dd132a)) (q (w 0x2bba0d1c16b0dd2 0x18c032837b1332 0x6b408981170cd6 0x13fa143c16b0356) (w 0x1c9c28c8553095a 0xa1c354890113a6 0x82437a86bd117a 0xd4c1a7850d0ce6))) (q (q (w 0x22dc449834b1376 0xfcc09888511022 0x13e2098c87f02d6 0x1e3445d81e9093e) (w 0x23433982cd059e 0x22dc44981ad050e 0xa1e15e816b1022 0x99416684170901)) (q (w 0x1b1c1048ba90e22 0x10dc37c86ff07ba 0x154c2aa806b0986 0x1c9c1bd8aef0a32) (w 0x1aa4480899b13a6 0x68c09883c9050e 0x22cc1f988b502d6 0x1f2c29a8b370a7e)))) (q (q (q (w 0x1741c78391071a 0x214440888b71126 0x1763f5887f054a 0x154c1c784c31251) (w 0xf2421b85190676 0x19ec3938cd9179e 0x24040d18b6913a6 0x243453b86a90d56)) (q (w 0x22cc1f988b502d6 0x224c29a8b370a7e 0x1ae1a88811116e 0x1ac3e58391033d) (w 0x14c02e87ad1992 0x23c460885110d2 0x26ea029c7eb10fe 0x1f2a02ec34b124e))) (q (q (w 0x23040df806b8a7e 0x14c0e688b5011e 0x14e1de87eb10fe 0x247c2d484671581) (w 0x195430684eb0cb6 0x23e45d89db1a1e 0x4c6153833506e9 0x247c30684eb15c5)) (q (w 0x17b42d484670cb6 0x67e45d89db18ea 0x19540d1c4d51521 0x276c63a8d0f1256) (w 0x27445142659176 0x276c4eb8c56850f 0x16a450c42b59176 0xefa166c9cd0b4a)))))) (q (q (q (q (q (w 0x2df460f42cf80a6 0x2b02175c5611236 0x19545c285bf0932 0x322219ac8bb13b6) (w 0x2cec32d43378b52 0x247436e876f0262 0xcee1c986e90dd6 0xd4e0568a210ec1)) (q (w 0x154412c83fb16a9 0x27cc4c082a70bc2 0x1ddc3b987750da2 0x228c23883930cba) (w 0x1eb43c6833506a6 0xd2c1a7834d0662 0x2e544ab81d903b6 0x18dc40888b70676))) (q (q (w 0x2e7219acce91a16 0xb1413289db0c96 0x183430b8335057a 0x23046748d0b0b4a) (w 0x4c219ac851106e 0x3022098c91d0dba 0x1ba44ab832f0662 0xdb219dc3930262)) (q (w 0x112c10a849f063a 0x31d44fc8c490bda 0x99445d89db0f1a 0xcec15e82c50586) (w 0x33a419a88b904c2 0x214443488b5129e 0x21fc4608053106e 0x30ac2ad431d859e)))) (q (q (q (w 0x1e340f384a115fe 0xaf416282c31176 0xcee2bd8b76866b 0xd362f589f11599) (w 0x1ccc2d881fd1911 0xbb433586750ce6 0x321c1ba839505de 0x87410d86dd0e7a)) (q (w 0xe4c4ab895b0dd2 0x161c409434f84c2 0x16942ba827f0c32 0x22f433a85610412) (w 0x87410d82ef05da 0xe541bc80610432 0x224c65b895b06ea 0xe4c4288811116e))) (q (q (w 0x1864ab86e90dba 0x95c67485610599 0x255c375876f00c2 0x1eb2030c39310a2) (w 0x86e1a5835109fa 0x2304428833500c2 0x113c02c85ee80c3 0x156c524850b089a)) (q (w 0x22ec3c681e70942 0x16615e82c50586 0x22e402c821b069d 0xb3c18e894f00c2) (w 0x204445b889310fe 0x2304029883710a2 0x98445c406190d2 0x228c3088c0e8437))))) (q (q (q (q (w 0x22cc0ab808d013a 0x276c667421d82d6 0x58c5ad42cd9176 0x2632176c67302c7) (w 0x29242ad42ef9492 0x14e418ec53d1362 0xd3e29e8a48866b 0x31d445d43538ab6)) (q (w 0xa9c2d482bd058a 0x158445c82610b2a 0x1ba41e143958aba 0x17241f243dd8262) (w 0x31d44f884cd086f 0xaf416288bb15c6 0x342c45c826107ba 0xba419789cb0c12))) (q (q (w 0x342c1c1443b8c2a 0xb345c1443d90a2 0x22ec4ed878d15c6 0xe5415e82c50586) (w 0x1b843668741054e 0x10f445c826106ea 0xe5630a88510876 0x2b8c63a8a1b0f59)) (q (w 0xb1437488bb1682 0xdd41ee86dd057a 0x10f419888b904c2 0x21a430a83950876) (w 0x184029883710a2 0xe564288ce9116a 0x253a1c1c5610705 0x1d0a1cac87f072a)))) (q (q (q (w 0x32240ec83dd95ba 0x13ac5c288b90f5a 0x2b64326855d0ac2 0x2cdc2a185350b0a) (w 0x185463185a90a82 0xe2c674843b916a 0xe544a783910f96 0x20dc428886910fe)) (q (w 0x2b6a1cac06100a6 0x109c5de8c0f00ea 0x20dc046809d1146 0x109c61e44818ac2) (w 0x26433a44ad882a 0x3e418044c38136 0x13ce2de85ea8993 0xb0c45d878d0942))) (q (q (w 0x1faa27cc2bd058a 0x134c1a644fd9992 0x1ae1c8806a869b 0x21441a8805d0f59) (w 0x86c098405d90fe 0x21441e186e9087a 0x184434806b00ba 0x253c1ca82cf00b2)) (q (w 0x33a4029883710fe 0x24ec154405390a2 0x1760b5873480b3 0x22fa030c3b900a5) (w 0x23041c981cd0c76 0x25ca098c8b510d2 0xeec3f5421b882e 0x4c60298131059f))))))) (q (q (q (q (q (q (w 0x303a1cac6291179 0x13fe2d38a2b00ea 0x150645e8629117d 0x1760b589b300b9) (w 0x15461b083651025 0x17be148829b0b45 0xe4c308c2c51915 0x168c2d48aa68c97)) (q (w 0x19ee1c98cb704ae 0x9c45e484671821 0x1ba44ca808d043a 0xb141e386ef13e6) (w 0x87621381cd0726 0xd2c15e82c504c9 0x67a351c3c5172a 0x1bac378876f1302))) (q (q (w 0x17b42e68b7e833f 0x126464145cd8bd6 0xdd22e6c5cd0d8f 0xb7440946d784c2) (w 0x25c3c686f585be 0xc1a37bc2bd142a 0xc1e1bc837501d2 0x1bc43b78981011d)) (q (w 0x67c45a408f8dd6 0xeec029419f8726 0x14c1dc88368e23 0x23045d781308e6b) (w 0x22ec43f88b510d2 0x39c23b86d28ec3 0x31b41bb809b0132 0x25144868bbb15de)))) (q (q (q (w 0x265436e890102d6 0xf1c37889810dd2 0x12b2369c393058a 0x19ea143c427050e) (w 0xd2c63688a3043a 0x22cc14386f11302 0x273c408858f0da6 0xe4c16283c70dd2)) (q (w 0x22d439a88691182 0x3e42e38d10895b 0x8641a48a350f96 0xaac083815702b2) (w 0x4c410e81af035a 0x1ba448e890100a6 0x1b4c4598393078e 0x21a445a88c10b1e))) (q (q (w 0x228a07cc2c51022 0x260425680f918da 0x1d8416283c70de2 0x21a44608393116a) (w 0x3e63f5887f0e6a 0xb744a880930f19 0x1ba40cf891d057a 0x14c1a58551078a)) (q (w 0x4c443488c10726 0x23c1e3419f9176 0x992047c393116a 0x23040cf808f057a) (w 0x1cd443488b90262 0x1fac07c88b90c96 0x21fc39a88c110d2 0x734167408f8e22))))) (q (q (q (q (w 0x21fc029808f01f3 0x103459b408f916a 0x2c32098c6bd197a 0x2b9428d419f8ac2) (w 0x1ba436e899506f2 0x29843e58391078e 0x8764988b371166 0xe52132c49f1465)) (q (w 0x12b60478053033e 0x2d2440982930a8d 0x32544e684f30182 0xa9425683950b7a) (w 0x12b60478735117e 0x228c4e689df01d5 0x26142ee84710b52 0x171e15286ef13e6))) (q (q (w 0x19ee1c88b370f95 0x2d942bd85c7078e 0x21a440982250aea 0x14c0cf8561058a) (w 0x11dc23e82ba8b8f 0x1ba4322855317aa 0xa9c367891d1302 0x32444e6821904ae)) (q (w 0x15842e382110b8a 0x21a440888b71126 0xe5445d82c5117e 0x23c43f88b5095a) (w 0xb3a15dc8bf0e6a 0x190c59a44ad8126 0xe2c04882070f96 0x14c19688111126)))) (q (q (q (w 0x190c2a945c790d2 0x24444c086458792 0x16a464487450e86 0x2c342ae85c70cd2) (w 0x14c43482130c36 0x1d2464445c78be2 0x190c39e89810aae 0xf1c10386e90de2)) (q (w 0x166421c85ba8da7 0x1b2c51884399912 0x1acc3a586c115c2 0x1574369838f0cf2) (w 0x8c42c182250aea 0x224c67985c71026 0x22d41968811116e 0x21a413088bf0cae))) (q (q (w 0x16ee2f885d900a6 0x1ba41ad86dd060d 0x171e13083c7040e 0x228c2568417131d) (w 0xb74233848b0f1a 0x14d406f8a331166 0x171c1c887cb166e 0x17c42dd827f0b96)) (q (w 0xcb440888b71126 0x21a413088bf00a6 0x157a06fc8bf072a 0x12b61ba837902ba) (w 0x12b437087410871 0x19e42ae87cb0e96 0x22dc1828b0d0752 0x195c029832d1022)))))) (q (q (q (q (w 0xc162f8886904c2 0x1d1412a891116e9 0xfc42ae8c890092 0x15d42bb85a914fa) (w 0x8942f385ed199e 0x127c2f640498b06 0x172452744398b02 0x186c18286090cd2)) (q (w 0x21a4024881305e6 0xc1621c85d900a6 0x14b44598a610435 0x12641d588a307ca) (w 0x172c2f585470926 0x21a4130867b060a 0x1e341ca821b8872 0xaf416182c1057e))) (q (q (w 0x37e45c88bf01be 0x81c2d786410bb9 0x1bbc31489f30b8e 0x1912182c2c5078e) (w 0x1b3c48e89810dd2 0x98435986c115c2 0xfac20a845e8933 0x32442ae8b370b32)) (q (w 0xa9c451808d0432 0x1cf4233847112a2 0xf243748985123a 0x98424c823106b6) (w 0x1f2c1c6838f058a 0x22fc45d83050722 0x20444348053065a 0x22e406f8893116e)))) (w 0x23c45a887f0576 0xdf8e6a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648783038509220282407),(3,14794586003383372562438),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,1053922586415644778),(14,1188999232510689289),(15,20771215915279992755492794126762762269),(17,1425454),(23,109412682498185),(26,15167774855),(29,133606434652190),(34,8265100726655300206736),(36,328062611372310816532767106327407113920544),(41,12483739734),(43,900811744359817350),(44,1292559484488859662),(46,1032536902406527517464153514015),(48,12483682390),(53,9335065858496554049595),(54,4929222291817251175242048547020856),(59,114363102093451),(69,343044507442768502263795587876567878074506),(71,138553499009110),(72,1139514620849135702),(95,111225787599529900205940815),(96,1139543212647907497),(111,1117015865373147168),(117,133606502392010),(118,16643702839),(124,824212063894642721),(149,100066162573463),(150,9298276039463032750258),(152,1139547611231355037),(153,47525417885100442990887960881211252750),(177,117570471193471488694116358),(202,11584825526706189361181),(207,1139544312159592629),(209,9039990091185789468845),(216,1121529911972421813),(218,65288672696703320975310984),(238,55617340012339222881157258),(242,1013424278857834649),(249,2974049),(254,23757471843),(255,91819019944070),(256,94018043199622),(257,98416089710726),(258,124804368777350),(259,155186539079191546771280519075977541050402),(260,14905419600110310195234),(261,92918531571846),(262,95117554827398),(263,99515601338502),(267,26296350451642499535708185),(269,23112704508899633697557266275860049428871177895968),(270,5132034008454186304082660838211616),(271,1324087979945549830),(273,1121529913650045097),(277,124258706907271),(279,819750800968704134),(287,70730204205267426326708425),(296,136905573990569),(297,9298253519816232632522),(306,132506990485649),(307,10994736881380184383498),(312,1058466322915647630),(315,837765199746654346),(316,1053944579064430763),(317,1053937981860438154),(318,1053944579064422543),(323,6774906705634300561282547889594399),(324,1711436581904457773),(344,47283362340895),(346,9187573047123677937750),(356,1013428677642551441),(357,13577312602188029632529),(358,9187410890596977344598),(359,12281626654),(370,131953275027600),(371,136904768684149),(373,616567590700050082619805057198),(374,16616688732437931716369072554770653190),(375,9187564039926302974112),(376,11289920813158069854226),(380,1139543212715368624),(381,1099011913835569335),(383,1094477525801844870),(384,837769598330101906),(385,1089973376486105234),(386,1349348909921403812259743812062564110624374816),(387,52174511276858908223245567086349860904),(391,25942769221037435847080815516898551768567796441114),(392,14020966716623857033248),(394,63140865398124028221031240494364557378),(398,9187491975185640456349),(410,1121520016166224029),(411,13356510121307851415599),(413,1017913583022178409),(422,132505715474608),(423,136904298930333),(425,1121520016233332893),(449,1139547611231772854),(458,16241336406),(471,138551150198940),(472,1117024664621293736),(493,136354476007629),(494,199567870722080),(502,1013423729169260689),(510,101715430023198),(515,136903225057464),(524,12175256455500821782538),(525,12175328513094859710474),(526,12175328519691929477130),(539,1139543212782420168),(540,132504641470609),(541,42041886288395839621794578121345163311),(542,9335174031210683220054),(546,1094498968896159890),(547,1121529912375042229),(553,1013428677307007121),(576,601709891565108842543746113551),(587,123709286916241),(589,132506252378321),(599,2028466291749516060052333485178886),(600,12470512451469814947858),(609,122406174417886809864421391),(612,950361788171845811),(633,1139543212648169648),(635,9298212923638247186507),(636,76473229073697138310258735),(638,819742003801276439),(639,8670987648569691422859),(641,123709622419609),(647,851282596369686674),(665,14698479773),(672,16644980822),(675,1139540462124204220),(679,2434178864865468816020628893401122),(680,1121498024323154006),(687,282280554095039643588122443794),(689,16242262243),(702,1621361843598065704),(708,9298244509318241714379),(713,1139544311555596466),(719,1013428677374058641),(720,8670987641972487217325),(722,9187577560622870315190),(731,2271899778577775247328590166507564),(732,13429788191944845393964),(739,90553363828316072307453067888850219163371600366288928),(742,9187564032777598115985),(745,9335151511563211866284),(746,1135037413930442924),(749,1121529914053107921),(759,129206173704365),(768,8929233021562488823895),(775,63140865400598094615720154376354201634),(776,37783101309038718351695904),(777,13724918087124272185396),(782,837756402579759239),(785,136355885498548),(787,1094503917638238408),(794,1837534626315943990),(797,4612231007312976248864),(798,986402681496150155),(805,37783101309038718284587040),(821,14351864145614343323654),(822,616559428347343398083389521968),(823,14499438098204019736582),(824,14647012050793696149510),(825,14315123789751604543522),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(830,3023169),(831,3514655),(832,3547451),(833,9335137988668561154249),(836,3318029),(839,3481873),(840,3514641),(841,3547409),(844,3449113),(845,3547417),(848,3416349),(849,53174231615148676806214198823141892128),(850,3547421),(851,2312442300053332916468614301057042),(855,2434136757675242939008448914014232),(856,3547423),(857,14499591230488700059682),(858,14647165183078376472610),(859,14794739135668052885538),(860,1819520227806462006),(861,3186983),(862,1139547611231617208),(863,14647165200672710262850),(867,132505379938449),(868,1445681871819423758),(870,3481903),(872,3547439),(875,11585037196439035723823),(876,1085491218744606873),(878,3383611),(879,2580783),(882,208923115102268),(883,80273610948675),(889,34155991687204313848217632),(890,1085466478122246230),(891,40046644645006016698928160648114552864),(892,14942313105852063088706),(893,711649014735487006),(894,1089951383434608754),(895,15052993570294320398402),(896,262473514573395310948597170186),(899,1661872248267030542),(901,3481935),(902,3514703),(906,3383639),(907,3449175),(908,1080944184179867760),(909,37783101309053013479514172),(910,2842911),(912,3514715),(914,1116972981198831736),(918,3023201),(919,3579064710499651502097),(922,12482953262),(923,12281397278),(924,1008893187613794337),(926,3383659),(927,2973999),(928,3481963),(934,136904835760332),(937,13614206068893428342816),(938,14161633480),(942,297140974714950986839901093940),(943,1058460275534053515),(946,11585118278274758623261),(947,98968060395688),(948,11806208973589243494429),(949,132505111470256),(951,3416445),(952,34156139261156903793066016),(956,114363101986951),(960,215421213946476432188386779150),(977,1085495067505270953),(991,113812742193227),(998,981870484633411611),(1006,1562766664964194318),(1007,129203220398110),(1022,1121529913046376658),(1023,53199119357155448965939336),(1025,819735405792378934),(1027,837749804301860922),(1029,80273610948672),(1030,2312358119223893354409706884513798),(1031,927840490828922958),(1033,98967590600790),(1036,1008886590141939808),(1038,16309305557),(1040,133605831123122),(1042,24181431311140196295327761),(1044,23879015370781403396653070),(1045,1134987379708313724),(1047,309519165923789311320546213920),(1052,132505379938511),(1053,1585329197751205905),(1054,76171514199766512648708300),(1055,9187573055923731234990),(1056,1139543212648243404),(1058,130873857835166102444040214),(1059,1589806406348177440),(1147,95667176218673),(1148,12322934001327489499206),(1149,1777873),(1150,113813011112078),(1151,11142049619144025038865),(1152,3383583),(1153,2629919),(1154,1445673074652561430),(1155,19647110820264355939172374),(1156,2629935),(1157,1292568831210160160),(1158,10551947470165694996502),(1159,124258706972807),(1160,3547457),(1161,1950094376537817120),(1162,1292568830941724704),(1163,11806425149669892161553),(1164,8264979067335235330075),(1165,133606435258566),(1166,3383599),(1167,12986944725439260139551),(1168,2892063),(1169,34155733428273785071722518),(1170,1589803657770385434),(1174,119311240405195),(1175,977397681265098894),(1176,16980336840),(1177,116562259992721),(1178,136355146186839),(1179,309519165923712734181814820878),(1180,11806425149669892284448),(1181,2482463),(1182,8855139778499468304443),(1183,136355548889175),(1184,16644833376),(1185,16643711040),(1186,10551947470165694996494),(1187,86441775180659589822799886),(1188,127557241856135),(1189,139104597156028),(1190,16644489303),(1191,2031798),(1192,11142315338119512449038),(1193,747772005199160331514836926478),(1194,8855364996965891448886),(1196,9298276039463032791218),(1198,1364608281359892494),(1199,10551974489564368805902),(1200,12322934001327489499150),(1201,8634058125027780444298),(1202,1445688469694529562),(1203,68176164110400),(1204,1139543212648366288),(1205,14508844000472858901004302),(1206,127558516924591),(1207,1139547611231568050),(1208,19647258394216945615552526),(1209,3357640720776872411162),(1210,4612208489316382900256),(1212,80273610948694),(1213,157786428801056),(1214,1491008),(1215,16912924796),(1216,3514721),(1217,2892097),(1218,176478126473248),(1220,19647258394225192422604814),(1221,29319698112943135964528654),(1223,24181431311148993462222862),(1224,3121473),(1225,3579064702805016444960),(1226,3383643),(1227,3579078226249758883872),(1229,3416379),(1230,2580767),(1231,3121499),(1232,14631223386),(1233,123709756678351),(1234,139103322120399),(1235,1139534415280070816),(1236,1139534414675706009),(1237,16980385992),(1238,10604142622),(1239,16241639454),(1240,123709286916303),(1242,16913465468),(1243,819742004003135622),(1244,12215107614),(1245,136351656362041),(1246,13355929156954310008879),(1247,14315123807345938333762),(1248,16644522042),(1249,16644292638),(1250,123709622239385),(1251,100066228912182),(1252,1982528),(1253,1139547611231699122),(1254,133606502391978),(1255,3383631),(1256,184174707867680),(1257,3416411),(1258,1139547611231748312),(1259,1121529914053107925),(1260,24181431293125797785813006),(1261,136904834941014),(1262,62871780463815627174445190),(1264,123708951339206),(1265,127556637876399),(1266,1134992872366907451),(1267,8929061886975671803965),(1268,1085497818096500936),(1269,19647110820264355939139598),(1270,1117024664151597254),(1271,132505111175335),(1272,132505715417264),(1273,3481969),(1274,136903694557337),(1275,129206173802669),(1276,9298280541963685331113),(1277,94905289007684416478355482),(1278,11806208971939372072977),(1279,10551785325185745502233),(1280,8634058125027579117706),(1281,136351858475181),(1282,8634062630277010899082),(1283,833263249520951440),(1284,8301967166263631487121),(1286,16645005501),(1287,2028404384168011861222355525255174),(1288,2170465435547780508135207559380998),(1289,11142315338119445266446),(1290,19647258394225192691040270),(1291,936862532081139847),(1294,1135030265561317532),(1295,9150422825756194070571),(1296,136904365957321),(1297,3121467),(1298,129207784136843),(1299,129207784259693),(1300,1058466322848465038),(1301,129207784038539),(1302,927784408285929501),(1303,1139543212648317098),(1304,3416427),(1306,1058466323049865370),(1307,7416487435123968778406),(1308,1080959577744744497),(1309,1080943079768596527),(1310,1711436585461702716),(1312,13577366650333239574576),(1313,123709756743880),(1314,702630265642000443),(1315,14564294856),(1316,136904298930380),(1317,119311240364231),(1318,837728358858350635),(1320,9298280542513911234761),(1321,15101288648),(1322,136903694032953),(1323,34156139261147557071765518),(1324,128107333427404),(1325,123709555318944),(1326,1117016416404635800),(1327,136905573728361),(1329,119310837670039),(1330,12987016787981636993041),(1331,1099011914909311159),(1332,8634058125577939419334),(1333,133605831172309),(1334,1058466322915647686),(1335,6715263390866586460175),(1336,6715398548333900587023),(1337,120410617782426),(1338,10551929440923711389721),(1340,18136064199188913963876366),(1342,14027399334),(1343,134156727967954),(1344,1292566082363932698),(1345,9298244509318241714380),(1346,11806479192865420607517),(1347,1135039612953886928),(1348,13356005721448725102666),(1349,136905372598448),(1350,1585320400987095063),(1351,12765628834200219279389),(1352,8892375597952793968813),(1353,29319698112917294823981078),(1354,29319698112917294823981070),(1355,1292583126337929242),(1356,10551803340134145040406),(1357,3579078226249758539802),(1358,123617277192009961460531234),(1359,136905573720233),(1361,132506319249577),(1362,34155991763778153507848224),(1364,34155991763778151360233489),(1365,16443343048),(1366,139104932929755),(1367,14630723674),(1368,8966176068551625236614),(1369,136904365760681),(1370,1589788262728417302),(1371,37782510927659966457446429),(1372,113813011087441),(1373,114363102478471),(1374,4612172457219889520669),(1375,76473708765689468830515373),(1376,136905372827856),(1377,1058462474557808840),(1378,1121523865061089449),(1379,13577312604388260962352),(1381,14564286664),(1382,15906537672),(1383,1121529913046130869),(1384,1121529914053034197),(1385,136904366031017),(1386,127556637892791),(1387,136905574121681),(1388,1099011914909565140),(1389,8670987639222433071242),(1391,127558517113032),(1393,136905574195416),(1395,11584965138294637936671),(1397,1121529911972389045),(1398,75263897389753368799813815),(1399,1558295503815794719),(1400,7600878243190485016591),(1401,3579028681705518268430),(1402,436892599530545169),(1403,1121530461929537689),(1404,8929210531057042079883),(1405,10588994084000791658528),(1406,8707921672962785788108),(1407,123709354016928),(1408,173181470933052),(1409,10551893412126692425745),(1410,96718234826095207838384153),(1411,1630427866926506058),(1412,75264524164657478227165216),(1413,119861331779735),(1414,1139544311555612853),(1415,1053937981860438159),(1416,1135044011470176464),(1418,134156726722611),(1419,10551947485558790660121),(1420,229256563949628),(1421,139104932864217),(1422,1139547610023592096),(1423,1085495067773894856),(1424,3357676734178849406998),(1425,19647258430245742634549270),(1426,986403230916870298),(1427,1135039063265132746),(1428,129207784546474),(1429,91819019985034),(1430,76473450479738995181469900),(1431,1121528813534691528),(1432,1558295504352436253),(1433,129758144512205),(1434,3579064702804949336093),(1435,16980181149),(1436,1121530462130856089),(1438,9187523508080217538713),(1439,1121530463204868153),(1441,1711436585663078507),(1442,132506319397062),(1443,132506990485703),(1445,34156139337730741036646417),(1446,9298276039463636992210),(1447,133606435135689),(1448,1085496717980950733),(1449,62871706699349633019265160),(1450,297137347420929252496962289698),(1451,936862535503929483),(1452,176478126538784),(1454,127556637876375),(1455,70124486732194071539032209),(1456,1121520016837714127),(1457,1558295504352665629),(1458,15168250022),(1459,1094504467595477198),(1460,3579028655864109285398),(1461,116009685147786),(1462,63475173277808086433841299),(1463,12987016787981637378080),(1465,1135039612953829577),(1467,1044959370579132584),(1468,1950160347839463456),(1469,1121523865732448430),(1470,1085496717980852429),(1472,136351656599606),(1473,127558517203150),(1474,136903761952921),(1475,240186967199489069562191888409),(1476,1135044011537268952),(1477,1135044011537342680),(1478,8892389116998885998797),(1479,9187523508080217645238),(1480,1139541013624946888),(1481,11806479192865622130720),(1482,11806479192865622065184),(1483,1121528813534781646),(1484,1121528813534773422),(1485,1139547610493149365),(1487,16443654333),(1488,136903694672041),(1489,9335174030111171870889),(1491,114363102478537),(1493,1094498968963268755),(1494,6715331001493094449206),(1495,75264524164657478227157024),(1496,871610736541905742518072639502),(1497,1135039612953764041),(1498,123709085163665),(1499,4612122915974116933661),(1500,8633895950355312517174),(1501,37782510891631169639940128),(1502,133606435012778),(1503,1711436585125765149),(1504,37782916652444048060448800),(1505,819684821210177553),(1506,309519165923712737481087778833),(1507,117269494144196338226946082),(1508,37781330205425513064038426),(1509,122407096840658888262115334),(1510,15101132957),(1511,11806208973589042167833),(1512,122105197422654854925770786),(1513,819754099772031030),(1515,819708462119526425),(1516,133605831155925),(1517,6715317457702084681759),(1518,133606435135701),(1519,932356186829086859),(1520,119861331779730),(1521,819708462119526417),(1522,9187564045425740357849),(1523,123709622034585),(1524,1094503916631605452),(1525,601707171482019217629267410998),(1526,1121529913046163637),(1527,55011991501157942717718582),(1528,10551947455322220896270),(1529,116562125750471),(1530,1139531116476752071),(1531,5829873742162616893457),(1532,37783101309035418944249882),(1533,1085481323207401670),(1534,19647258443765338347929626),(1535,8966135548799832473746),(1536,16616688737389691836617105506075492358),(1537,1017922379652120710),(1538,11806208973588706598929),(1539,65288783381671362860073107),(1541,32644945066125572801159182),(1542,119310502117542),(1543,986402131404865678),(1546,1445681871819456550),(1547,1630414672719790122),(1548,96718677547955175890878481),(1549,16242073746),(1550,136905372745894),(1552,114363102503054),(1553,114363102126215),(1554,119310904795302),(1555,139103322104007),(1556,136903694917816),(1558,136904298897592),(1559,927828394320977935),(1561,123155906691105),(1562,7600896314770914394139),(1563,8855274911783164182555),(1564,3579028674007930372125),(1565,75263159357832243644145800),(1567,716156463526002742),(1568,927828388952268815),(1569,1089970077414260850),(1570,837768498281513018),(1571,810742502202261534),(1572,9298244509318241452204),(1574,7637699726526800527495),(1575,133606434980006),(1576,133606435258534),(1577,14631461010),(1578,1139539913509134509),(1579,1085495068646342832),(1580,1139543212648366256),(1581,1445724207446843452),(1582,12322906976431257542726),(1583,12322906976431257542670),(1584,76170628652458287555674268),(1585,1139547611231781052),(1586,2957607),(1587,138553096478876),(1588,8633787863964255625246),(1589,37782916841612276182507549),(1590,1585329197751590944),(1591,8892141388778314014750),(1592,65289410570967669760229521),(1593,1139547611231748305),(1594,136905372827824),(1595,1139547610761617589),(1596,9335174030106943537182),(1597,1139544862318485692),(1598,981899631557959818),(1599,8043492043707663343646),(1600,1558304301049831450),(1602,1950155949793017888),(1603,124825538748690652589318155),(1604,13355929156955920621615),(1606,37783101309056311812915232),(1607,13356005721448725102634),(1609,8707921672960638042284),(1611,1121523863249158325),(1612,7637740263321761865758),(1613,9298240006267967209642),(1614,1116991675178483832),(1615,13355924648408021327914),(1616,124806650757288),(1617,6641602578041531351174),(1618,8929151952371149840465),(1619,190229135450138),(1620,13023964328121953026096),(1622,5829819707764255350814),(1623,133601266843678),(1624,86869069873182),(1625,1121521114201645228),(1626,10551929462364255281166),(1628,810742502403670154),(1629,9187564040474582171816),(1630,1139547611231748280),(1631,8265123242997524987979),(1632,83566574952471),(1633,8633913996085943459883),(1634,711654509138894875),(1635,837756402310529047),(1636,100065758928919),(1637,225322920576877649162462814222),(1638,225322920576877649162462814225),(1639,1085495067438088337),(1640,12322780866295170981919),(1642,1139544311555645621),(1643,11806425149670160719904),(1644,11806208974138932191257),(1645,1621361843598065703),(1646,8265069139324829949967),(1647,23878056036510077672480790),(1649,41875225666782005104206695762565955729),(1650,19647110815760756311769105),(1651,1121520566257967308),(1652,1982519),(1653,1080959577744613423),(1654,1080965627274182828),(1655,109412398870107956040917039),(1658,6125901792013389058371239960510511),(1659,86441553675605619815735313),(1660,264946673646399610962649014289),(1661,711616023278788623),(1662,783688463341330481),(1664,6899789433930282745942),(1665,56825417187140972093513867),(1666,50180385215554181418736295569766285346),(1668,235851754373152),(1670,114363102011527),(1671,136905574195384),(1673,1121530462734844057),(1674,8892393616746933305360),(1676,1634875391796404284),(1678,1013428674152865937),(1679,1013397887625928849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95c32a892d0b45 0xe2c14b86f70aa2 0x211a15dc8391146 0x151c20385550696) (w 0x2b5c15e861f0576 0x16f44b48c5908ce 0xaee029857f1736 0x19dc2b185f10c69)) (q (w 0x86401080e90aea 0x321c153837906ea 0x2854374891d0dba 0x204a24cc261078e) (w 0x31d43c685cb0092 0x224c24c82bd0586 0x18dc19688691022 0x22e4029857f1736))) (q (q (w 0x172c5a38b368093 0x158c55985731026 0xe2c1c887cb0876 0x15fc5cd82bb0092) (w 0xaee02988b510d2 0x127e35e84eb1325 0x15442e282931399 0x127e1c58053093e)) (q (w 0xb8c2c38b9f0c9d 0x22ec162849f054a 0x22d404787350576 0x14c06f855110fe) (w 0x1444027878c85c7 0x13ac2698a3714ca 0x8945d0857704aa 0x872256c8b50b0e)))) (q (q (q (w 0x12b44098b9b0b0a 0xf1c378898105c6 0xaec45d82c50716 0x21a443f808f0e6a) (w 0xb8e02980df0aa2 0x16a43318a5f0bb9 0x27cc029855105c6 0xb141c583c70dde)) (q (w 0x23c06f82bb1176 0xb3a171c87f0e6a 0x1f2c029886902b2 0xeec14387ea895b) (w 0xddc2fc8b631166 0xeac4fb87cb095a 0x265424f88bd05c6 0xf1c37486dd139e))) (q (q (w 0x22d402988690716 0x37c15d88bb058a 0xa1e047873510fe 0x204c2a984eb1741) (w 0x1442171c6690c42 0x187c5c28225184a 0x2e6c32786551026 0x16a42e185dd0af6)) (q (w 0x260423888a305c6 0x1bbc378898513e6 0x15da171c551116a 0x8945d0849f8802) (w 0x188410e88130b0a 0x16be43480530cd2 0x2e14112849f0a21 0x193c32a88130c3e))))) (q (q (q (q (w 0x2cda24fc5511736 0x170c24f85518b0a 0xf1c1c887cb0b5e 0xb8e029886905c6) (w 0x195445183eb15a9 0x264c4c284eb08e2 0x16141628053078e 0xdcc380851a893f)) (q (w 0x15dc10c82a704be 0x154c45184fb07d6 0x26544c0847108ee 0x1ba43788985123a) (w 0xd2c1b383c90f5a 0xb140298869116e 0x168a12fc58507e6 0xa9c12b8373194e))) (q (q (w 0x1c9c10c86d1132a 0x10042a985770e62 0x22cc12f865509d6 0x127c1c887cb0a6a) (w 0xb8c2e2821d0b0a 0x22d4434858f050e 0x37c15d88bb058a 0x87639a887f011e)) (q (w 0x11c43e581610831 0x178404885990b5a 0x15ec2c385f70bba 0x19c438184990d72) (w 0xdd401080e90cea 0x321c4f982a706f2 0x1bbc48e86dd0e7a 0xe2c1e38a150dd2)))) (q (q (q (w 0x18dc19688111126 0x22e413082c500a6 0x18842e9409190d2 0x16640b5841884bf) (w 0x1a3438185f7013e 0x11fc33a86710d72 0x8407485ad08e2 0xde41ba85dd0bc2)) (q (w 0x1cf464389f3054e 0x1bbc2bd891d0dba 0xf1c50a84990dd2 0x2cda074c261058a) (w 0xf241a586550802 0x864153891d0dd2 0x22ec16285750ae6 0x10ec2b185510576))) (q (q (w 0x24407483910f96 0x22ec10e88b904c2 0x1cd406f86370576 0xcb443488111126) (w 0x23c43f88b500a6 0x2461328b36811f 0xd9c2c2850d0ca9 0x14c07c808e81bf)) (q (w 0x58a047c87f116a 0xd5c17840e9804a 0x95c17486d500da 0xde41bb80e70986) (w 0xe4c0b5890d128a 0x1b636e89010be2 0x3e60ac852b0f95 0x1b44598481035a)))))) (q (q (q (q (q (w 0x21a440888931202 0xa94047887f065a 0x1b602983bb0fd6 0x10e440e89e90bd5) (w 0x306415e878d0942 0x21a403686e9172a 0x1b62b0808f10fe 0x16a432d86390bb9)) (q (w 0x24743b789f319ea 0x2e5437486eb0dde 0xe4c03688bb058a 0x1b645f887f10d2) (w 0x171c15e82c31a29 0x22dc44985a90b62 0x23c029832d1022 0x87643f88690726))) (q (q (w 0x1d043b6860f1911 0x1b8436e82c1057e 0x9841c983791792 0x22cc29987ca84cb) (w 0xeec3f5816b02b2 0x22ec5b9821d04ca 0x17c403688b9060a 0xcb440888b71126)) (q (w 0x21a41c9808f00a6 0x230439a88bf10fe 0x2512036c8bf072a 0x7b41a9421d813a) (w 0x1e3445182658922 0x5ac0d68cf7013a 0x2f9441f8b8a850f 0x184036808f0afe)))) (q (q (q (w 0x14ac25681ac8577 0x9c6138808d05c7 0x1f2c45e85f916c5 0x5ac143805d06ee) (w 0x9c64d18270850f 0x9c4451809d05c5 0x1b744ca82871166 0x2e5437486eb1202)) (q (w 0x1fac15d88bb058a 0x23041c9808f0776 0x14c036887f10d2 0x17aa138c061106e) (w 0x22ec3c684a10dca 0xaf416282c30eda 0x5ac1bc8bc90dba 0x20dc13082cf0726))) (q (q (w 0x14c43488b300c2 0x22e4460808f10fe 0x3e41bc428784e2 0xad207cc2610dba) (w 0x1ba45ca82bd058a 0x23041c9808f01f2 0x22e4036887f10d2 0xaf424c40f984e2)) (q (w 0x16a445d89db18ea 0x17cc2fb865b19de 0x1b7439e876f06ea 0x204444986e90dd6) (w 0x14c31b8393065a 0x1a8c45c886904c2 0x21a44608393117a 0x1b6138806d10fe))))) (q (q (q (q (w 0x1cd403680f9059d 0x1e32036c053050e 0xf1a07cc2c5059a 0x1054577427180d6) (w 0x1e34451849108c2 0x33dc046809d050f 0xb3c4ca8901128a 0x14c27c82710dd2)) (q (w 0x20dc43f806d011e 0x203215ac86900c2 0x26404d838d01ce 0x2514486837906f6) (w 0x18a41dd87eb02d6 0x204444989010dba 0x21a41308053065a 0x1eb40f689a881cf))) (q (q (w 0xe441ae88a30f96 0xf1c1e4809d0f1a 0x1e3215dcccb199a 0xb0415f88bb0436) (w 0xaec15e82c50586 0x9840478629117a 0x22e407386e910d2 0x22fc0308837056a)) (q (w 0x14c167887f00da 0x86e17e8baa81cf 0x23c07385291165 0x24c14340e780da) (w 0x251441b808d013a 0x21a41dd87eb0772 0x22cc4ca890100a6 0x1b40478529011e)))) (q (q (q (w 0x20dc27c8270850f 0x23c43f88690772 0x22ea138c05300da 0x1ac1e382c50092) (w 0x20dc036808f10fe 0x1ba4138886900c2 0x26f2024c0e7050e 0xac41674061882e)) (q (w 0x126029804910fe 0x1ae29c849b06a5 0x9844a886df06f1 0xb0c04b82a880db) (w 0x18ac31788f0811f 0xe7c1d18bd281cf 0xa1e31588ae84e3 0x327215ac62b0f35))) (q (q (w 0x160c66742bb8c56 0xb8e23b875c859f 0x5c6338869d02e1 0xbc60d7893b0559) (w 0x6b2182c09312d5 0x139455a43759206 0x2c821caca9b0aa6 0xe561ca84dd09c2)) (q (w 0x273c20cccb508ad 0x1cc4393843b8d62 0x138426f89d88903 0x25c2240c4810aae) (w 0x15fc42d44998126 0xa7c14b8c74893f 0x12661618498895b 0x144226fc5870c9d))))))) (q (q (q (q (q (q (w 0x194432784d3081a 0x162c16f85ec881b 0x21c1f244f98926 0x154657887e089f7) (w 0x44666481110f41 0x43c2c7c09d035d 0xbae2bf82ea8b5b 0x19422d7c0111971)) (q (w 0x16722d8c62106d2 0x170e5c885bb9586 0x171e4fe83310555 0x27f22f3c24516ed) (w 0x19fc37481af0666 0x17de15486cf123a 0x24e42fcc67d0bb9 0xb0c04b8a148c1f))) (q (q (w 0x18d61628ac68c37 0x18d631a872d18d9 0xaaa31cc2c51881 0x1916374891d0672) (w 0x198e3e9839d11dd 0x19a63e9815b118d 0x19c663689831271 0xe5233bc57f0ca9)) (q (w 0x18cc424439582d6 0x1a3631987c08cf7 0x1a76275857b1551 0x1a8e45281610f91) (w 0x171a35cc62b0fad 0x1ab448086cd0dd2 0xad43c645c78586 0x19ac1208672856b)))) (q (q (q (w 0x121c04380d28483 0x8b462646d3970a 0x1b5602381270152 0x34a36fc17d1a01) (w 0x39c2a046e588ce 0x1c9431589788a83 0xaee15d88128ddf 0x25e237bc6b90f95)) (q (w 0x1d9a380c8030c66 0xc40974711863e 0x1d262c586548e6b 0x239a3b0c2c319f1) (w 0x1a420d4763943e 0xcc41998cde8837 0x191632289ea8ee7 0xab23bac7730792))) (q (q (w 0xb3a0fcc1f903ee 0x1fc06942cf85be 0x19ee33d8048901b 0x22fe0ea81db0ef9) (w 0x1d22486c1210df5 0x1864328474986d6 0x18cc45d492786d2 0x151a495c85b1253)) (q (w 0x316427985bd0812 0x22a42d588aa925b 0xe7e1cf88129277 0x53a26fc36b09bd) (w 0x2b024abc5050206 0x144406495b8b7e 0x25de30c8d0e92d3 0x34231ac5a90c69))))) (q (q (q (q (w 0x186432749878536 0x26662ff864e931b 0x2b9a4d9c1c10f89 0x172456049bd84c2) (w 0x256e41c895a93b3 0x15fc32a8505170a 0xa442d749df86ce 0x1112505c24f13d3)) (q (w 0x1e5250cc7670026 0x286e43887f319ee 0x287e0e081cb0ef9 0x1112519ccad0fe9) (w 0x25444544a378ece 0x9844714a3f90ce 0x2fdc3bf4a4f90e6 0x2743f14a1f943e))) (q (q (w 0x16a452b4a5f90ce 0x6f43e74a5784ae 0x286e50d88c494c3 0x71e0e681c70f51) (w 0x7660e681d90f41 0x29de42d862d11d9 0x4e0098ca1146d 0x28de315810f0f6d)) (q (w 0x4ce35886930265 0x29ee5de829501d5 0x2a863d58c3514e9 0x232a143c2871145) (w 0x24fc45d4aa7955e 0x22c449d865e927f 0x6b438e8c809277 0x2aa63b389ca8e3b)))) (q (q (q (w 0x2332557c5bd1925 0x1e6255ac87902d6 0x1f5a563c8ad08e6 0x209c47088f5003e) (w 0x23a2564c877113e 0x169a56ac87904c2 0x34651427584ea 0x257415440118022)) (q (w 0x1ecc27a88ba92bb 0x1df423f87d295bb 0x1e9c27a886895c3 0x2e605c8c9890d3) (w 0x442572c2a519d5 0x10f44a74111865a 0x159e2b38b54887b 0x16da55fc215157d))) (q (q (w 0x7a450445b78ad2 0x2b9e0f48d1e9413 0x339224cc1c90931 0x70400f4ae98392) (w 0x4ce0e18132803f 0x2ada0e0c2dd0b99 0xf8402245cd83aa 0x2ade14a85ae808b)) (q (w 0x2a62577c5ab11a1 0x2bfc2894af1821e 0x6f45f845138ab6 0x1e6446487d50126) (w 0x6ec3e94aff8fee 0x8fc2894b138fea 0x24da11fca5d0ab6 0x5845fc451388ea)))))) (q (q (q (q (q (w 0x1fd457887d2926f 0x29843f74a5d8f66 0x21ca50fca1f0f22 0x1eca52ec8bb14ba) (w 0x2b2446b4a619626 0xddc58a8b629593 0x144a589c6dd132a 0x24dc3f64513858e)) (q (w 0x24de3f187f30f76 0x2c563da81bb0fa9 0x87a49bc9370fe9 0x1acc2af86c10006) (w 0x15a4644400383f6 0xc2411980030aca 0x26f41bc82ad050a 0x28c4366826112a2))) (q (q (w 0x5ac35486ad1336 0x8ce4a987f283f7 0x1fb2184caa10fd1 0x8722b2ccc50f9a) (w 0x326a2b4c09d03f6 0x7643f249538402 0x18e415641d9838e 0x7a46814639854e)) (q (w 0x496092890c9543 0x24e2486cc15078d 0x28c3af4b219222 0x1cc43208b208ebf) (w 0x19061628557154a 0x18fc32187530bc1 0x109c56d463f858a 0x1d4e4d987e48c87)))) (q (q (q (w 0x1eea4d9c1e90349 0x1d4c590c1d5039a 0x21f40e687e88ea7 0x202c0e686fa9677) (w 0x2d063b183788df7 0x4b25a4c07916ad 0x8041078203145e 0x105455c4b55840a)) (q (w 0x28bc1498aae9573 0xbe633382f88527 0x8a333c83908b9 0x32143984aaf8772) (w 0x3d407b860a96af 0x1f140e9878696b7 0x124c31e41d3917e 0x22e1d7808a8c7b))) (q (q (w 0x2be21d7c1c50f55 0xb1436448bf801e 0xb142ee46c99272 0x22fe21488be95f3) (w 0x13f25b1c2d10de5 0xb411741118222 0x15dc20989ef0566 0x2f12016c5810bda)) (q (w 0x25c289422f88ea 0x814106895289fb 0x254e1ce8a3c8a27 0x1f2c45c88bb1182) (w 0x15d412289f896e3 0x11924fcccbb0afe 0x19f41e14b75886a 0x1e0c5e288488cfb))))) (q (q (q (q (w 0x54c191810496ff 0x2fe442d4105829a 0x2e4643088590f82 0x263a217c443085d) (w 0x31aa4c7c41704c2 0x221c43e888f0b56 0x2e7644487c51102 0x2e7e0e481bf0ef9)) (q (w 0x29025d2c16b0a31 0x2cec45347078e0e 0x23440e688869677 0x2eae0e688809753) (w 0x229c43e81db0f15 0x2eae5d587ec978b 0x302a5d4cba90fe5 0x6ec3f24bd5858a))) (q (q (w 0x1e7a0ddc7c50f52 0xe5c4b94bf7838a 0x302620b8bf982c2 0x43666c810d1209) (w 0x230a482c61915c5 0x11243b54bab9756 0x30462c58ac48ed7 0x267e51e899f1901)) (q (w 0x176354899b00b9 0x304e326856d0c09 0x2fda60acc690fe9 0x2bbc4694bf7837e) (w 0x1862d5806095df 0x30664528471118d 0x186a60fc4171511 0x12742cf4c2b8722)))) (q (q (q (w 0x5841c889728b3f 0x18fe31f86409863 0x220c3e781bf0fdd 0xb6c21c46418ea6) (w 0x30d616283c28ea7 0xf0a61ec5851355 0x24f444443c3857a 0x2c4e0b08b12927b)) (q (w 0x2fdc3d081cf0f75 0x45c0b841bb8376 0x5e410241178226 0x2bbc46c417182fa) (w 0x2fde61782a895df 0x692625c1c91605 0x79c2ad4c4d827a 0xb444f5449d893a))) (q (q (w 0x1a643764c59812a 0x1eec0e8877e98d3 0x235c0e687f898d7 0x21540e687e09907) (w 0x31fe63f87f2990b 0x335a554cca11551 0x2e7c6354c879206 0x18b431888f0973f)) (q (w 0x31ac5c0885c98d7 0x2b2656487f89703 0x44666481110fc1 0x31ae56c86191431) (w 0x2bf23b5c76b07c9 0x1e32645c4950bc6 0x2540d74c9199f6 0x177c1468566992b)))))))) (q (q (q (q (q (q (q (w 0x24c0d74c998bc2 0x2486490895e9947 0x191616286451271 0x19124afc2c51115) (w 0x1dce04e82c50ee6 0xa8a653c39d0cb9 0xc941b6426984d2 0x2f9424a8b108547)) (q (w 0x32ae2bf8b8b1492 0x2b024ecc49513b1 0x187c621849b0b96 0x27645248ae31822) (w 0x21742bf8cab1736 0x240c5c949d999d2 0x15ec3794b93928a 0x32ae328864d0696))) (q (q (w 0x6f4445834b16c5 0x2e243ea86510af6 0x269c3cc853909ae 0x119c5b084911362) (w 0x2aba5b0c9d911d6 0x222c1ce8b6399ae 0x232458b89010dd2 0x1f5452187b5162a)) (q (w 0xd4c47985070a16 0x21745b08b1d0ab6 0x290e4ec88eb19d2 0x2c5667483b910b9) (w 0x2bc458bc3b310e9 0x2bfa578cce910ba 0x1ed406f81ef14a6 0x2174374890115e2)))) (q (q (q (w 0x6e458a884319d2 0x1f543fb88bd1486 0x2bfe1d989e695e3 0x2d8a58ecce910ba) (w 0x21744458b1d15e2 0x6e44ec88eb19d2 0x2bc63fb88bd1486 0x1f258ec499155d)) (q (w 0xfc06380c308f6 0x1aec344821f0002 0xaa414086730412 0xd64356868f0d9a) (w 0x2ba40d7896b061a 0x2c7458a88430126 0x1ed43cc810f05a2 0x63c0f581ed1116))) (q (q (w 0x22f452181b915e2 0x33a442e882311be 0xfe3fb89d911d6 0x326406383f508ad) (w 0xd644f9868f0e16 0x316424c86ad061a 0xb1404e810f0b5a 0x1d6421d874e8187)) (q (w 0x142c32a857b0596 0x329406187b506ce 0x33a442e88230f32 0x2744ec88eb0c6e) (w 0x30e3fb803f115a 0x1ed40878aff12e1 0x6e406181ef03da 0x22b404e8ce910ba))))) (q (q (q (q (w 0x23ac16287f7007e 0x1072165c8bd13b2 0x13bc2c884e90956 0x11ac2be86ff0bba) (w 0xfa422b845908de 0x1cec35d821f0002 0xa0433c86730e0a 0x27cc366870b0552)) (q (w 0x1ab411a830d0e2e 0x337c4b889eb0d56 0xb1404e810f0b5a 0x8d418686ae8503) (w 0xaac1e383c9051a 0x27cc36686e90bba 0xfa616286ad1202 0xca41f2853b0c49))) (q (q (w 0x163c083814f09b6 0x344c32a857b07d2 0x1ed406f83670a16 0x208c44e88df0502) (w 0x23ac31b8ce910ba 0xfc456809d13b2 0xfe16588bd0fee 0x6fc3da8ae70fa9)) (q (w 0xfe3fb803f038a 0xfc3cc81c90185 0x217455787f7117a 0x21741dd888b19d2) (w 0xdd4602403f99d2 0x28c23140c382b2 0xfe01f85408597 0xca667483b310b9)))) (q (q (q (w 0x11843bc84290df9 0x1076393855486eb 0x11fc0e5897b035d 0x10ec0498aae8877) (w 0x23ac01f88d50f32 0x33a442e83670cee 0x11ee04e8aae88df 0x13be674885d115a)) (q (w 0x121c2468c2907c9 0x7341ca448786ea 0xecc44588750afb 0x33a442e803f11aa) (w 0x21741b384871192 0x1804270846f19d2 0x13ac3fb803f01ce 0x23540e6888a88df))) (q (q (w 0x11dc64c4487807e 0x24e411c8005061a 0x210c4af896b07d2 0x27cc3748b63162a) (w 0x237c0d786ad1202 0xd9c33b88eb1046 0xfc46a888b090e 0x13ba1f4cce910ba)) (q (w 0x13ac1f4808d08de 0x13d4278862b0fee 0x180427088d509da 0x1072237c0e7007e) (w 0x7a4603441d88ee 0x10744808a990faa 0x26c04c866b137e 0x208c44e88df07d2)))))) (q (q (q (q (q (w 0x23ac1d9887501ba 0x210c44581cd0cee 0x21741b381210772 0xfa601f88d519d2) (w 0xfa43cc80930875 0x23ac23783b91086 0x13b427083670cee 0x13c4073860109ea)) (q (w 0x2354674885d0c56 0x39e3fb84eb007e 0x22f21f4c09d08ad 0x11fc063443b81ce) (w 0x11be0ac81ac88af 0x24c02cc059035d 0x13be1dd87f6890f 0x3740b283751191))) (q (q (w 0x180611a82a686eb 0x189649c8c690269 0x17c145801b0481 0x31406381ad01ca) (w 0x6e1868093035e 0x19c01282351801 0x6b415582a901ca 0xc3435886d1035e)) (q (w 0x19ac08a88bc8483 0x208c44e88df0ce6 0x21741c78b168517 0x2392344c88b19d2) (w 0x33a442e826113be 0x23c458b8b151086 0x8d41ad87b5054e 0x210c674885d06b2)))) (q (q (q (w 0x24441e486d1162a 0xdd4335435b9116 0xd6c14586731526 0x26445684930d12) (w 0x904046809b013a 0xf1c186801b0f32 0x208c44e88df0792 0x244458a88431116)) (q (w 0x155c39886930d62 0x333a00dc03f11aa 0x1e6415e85410afe 0x222c58a88430586) (w 0x4e41fa80428517 0x4741aa83c50626 0x1c3428bc70d2a 0x32d401380690cd6))) (q (q (w 0xfa422a81ad01ca 0xa2c456809d0b1e 0x273c00d82c30582 0x1c9c48886b10d36) (w 0x227446f85570e62 0xfc46a8ce91046 0x6e58a88431116 0x33a442e838d162d)) (q (w 0x87c15640279116 0x1b4404e867500ce 0x1aec358858f01ca 0xab41b98b168087) (w 0x2f445e38043004a 0x227446f83c5004e 0x274674885d1046 0x163c368888b0582))))) (q (q (q (q (w 0x22b458a88430d62 0x17ac21c8436804f 0xfc46a863b11e6 0x58c58b40439116) (w 0x1304021835f0216 0x2f1c35986f90db6 0x208c44e88df17a2 0xb0415e8ce910ba)) (q (w 0xf0458a8843057e 0x2a2c47840439116 0x163c013804306ae 0x2b1c233888b0d62) (w 0x11a42368b151086 0xfc46a801b115a 0x1cc42a94027857a 0x2d6401f88d5004e))) (q (q (w 0x154a013c03f11aa 0x6b4021c9010e4e 0x2c54421809d004e 0x9e01f88d5115a) (w 0x1cc448882410791 0x9c033c5531326 0x227446f88ad013a 0x222c01f88d51046)) (q (w 0x339a013cb151086 0x23cc2de85c90ac6 0x13541d98875172a 0x21745608d0f0cee) (w 0x222c1e4834b19d2 0x9c00d84670a82 0x2acc621410b8fee 0x16f42e58b9b0ac6)))) (q (q (q (w 0x310a08ecac10afe 0x1834687836106ca 0xecc43a83930cb6 0x4742d4829b11e6) (w 0x1dbc2a08ac11516 0x33a442e810b0dd6 0x1fdc00d84671116 0x10ec3fb80270516)) (q (w 0x160c1b18b5e8037 0x187c5714027844a 0x2b0414d8a8a8217 0x1cc45bc8d0e823b) (w 0x119c41c855709aa 0x21741dd801a8273 0x2e542dc401b99d2 0xeec073428b84c2))) (q (q (w 0x39e45e8ce910ba 0xf643a5828b162d 0xa346828c990cf2 0xf1c2ef830d0486) (w 0x244436889f30792 0x2a942ab87310e56 0x33a442e882311be 0x257c445803f11aa)) (q (w 0x2c54421801b11d6 0x90e1218566851b 0x1ad214dc6011a09 0x37c3a387b506b2) (w 0xa6c2ee8b370516 0x1b444f983c90486 0x154c398872b1222 0xe4c1c7838d11e6))))))) (q (q (q (q (q (q (w 0x237c194887513ce 0x222c674885d1046 0x23c458a884312be 0x2354146847708fa) (w 0xa2e00d88eb007e 0x257c01f899311a9 0x210c00d88eb1116 0x150200dc28b162a)) (q (w 0x6e073801b0c6e 0x24441e48241078d 0x4d407081aa81cf 0x73427740e18212) (w 0xfc46a888b0036 0x34a00dcce910ba 0xfe09d81030d8e 0x20a2084c0a31019))) (q (q (w 0xe7466b4241813a 0xa3628f8b268517 0x23fa156c2c501cd 0x39c3ac4329858e) (w 0xd6e0e187a886af 0xa7614b829d01b5 0xd7e2bf8be515c5 0x29a21b1c4430861)) (q (w 0x2cc03d4365984e 0xdce21480771692 0x17921bac1c50b59 0x126c56043c18936) (w 0x2b4c5d1856287b3 0x25121f4c58b13aa 0xf621fac16b152e 0x26144fe43d98216)))) (q (q (q (w 0x229c5e282d5106a 0xf6463a84670f16 0x203c2e5811d0382 0x18841f4810b10fa) (w 0xf6633b834b15c6 0x2b0465085c919cd 0x18841ec8839023a 0x42e571810b07d2)) (q (w 0xf664ea85e318c5 0x2bf21f4c5bd0a8d 0x43221bc59d0882 0xffc2b9410d838a) (w 0xb442ef443b95be 0x13be0df87c88983 0x27fa2a3c4e50355 0x105c38345b982b6))) (q (q (w 0x18061da80228bc7 0x6b2310c3b70fd5 0x12231dc7eb1922 0xac643f82b10c42) (w 0x2f32310ca49129d 0xedc02946798db2 0xdac4a746898776 0x2f9c2a988b48d2b)) (q (w 0x1b7c025815509d6 0x41c0d589010e4e 0xac40ab86890fd6 0x1abe34a81990092) (w 0x1e3445d89bb122d 0x22d457386790a16 0x21fc15884eb0aa6 0x52a35dc7270dd2))))) (q (q (q (q (w 0x12c34a86d98332 0x12e02486af0dbe 0x1abe45d86f501b5 0x4040cb89871025) (w 0x1436286894e8db7 0x1cc415e89bb1225 0x150c2a980db170a 0x11c15888fb0336)) (q (w 0x13ac43f88b50dbe 0x1c4c31884b08a87 0x19432c8007098a 0x6ac28d876f0226) (w 0x24044ca8729035a 0x230435d85531536 0x224c40884eb0a86 0x22cc0ab87eb0562))) (q (q (w 0x214434480170302 0x2b9c45a80490dbe 0x1b6c0a640078b52 0x6b40d5808d020e) (w 0x532032c1570562 0x36c06c81970062 0x33f445d4113808e 0x44c23385548963)) (q (w 0x1b6a262c2b1057a 0xd2c0a981550062 0x1ba439384c50792 0xac400380651202) (w 0x11c02586890fd6 0x2b9c45a80490dbe 0x1b945b4400790fe 0x241a032c1070062)))) (q (q (q (w 0x5540a6834b020e 0x11c0ab82b10332 0x2d641e444c58dbe 0x13ac43f82b10696) (w 0x119c0cd80d28a37 0xac408380311526 0x11c34481570fd6 0x2b9c45a80490dbe)) (q (w 0x131428d86d909d6 0x1b7c02386890fd6 0x21fc57388b50092 0x9a436384b08337) (w 0x4040cb881301b6 0xaf436f80470206 0x12c65c2894e84d3 0x23406884c5810e))) (q (q (w 0xac435d8901035a 0x1b7c02381570fd6 0x124344819b057a 0x41c2338b688a37) (w 0x9a428d814d0226 0x21fc003819b057a 0xe040ab87eb0562 0x1b7c023804b0d12)) (q (w 0x1e57388b50092 0x6b2025c41715e9 0xe8c1cf4113922a 0x9a60f480068337) (w 0x3b21cfc69502a9 0x4bc076c15306d6 0x13c1cf80ff10a2 0x104c27d451b83d2)))))) (q (q (q (q (q (w 0x146c01880ec89f7 0x3b602781e910a2 0x3b228dc5830bd9 0x23ec06d4543898a) (w 0x3b402781e90a86 0xb5c03388368a87 0x3b42758543057a 0x224c40888b7011a)) (q (w 0x21fc57388b50562 0x131406940678fd6 0x7a4158855708ce 0x19c0278ae7116a) (w 0x26ec36988a281db 0x24440738939013a 0x204445b80ed0e62 0x13c0f482b11126))) (q (q (w 0xaf403387eb10fe 0x26ea076c2d7106e 0x21fc15889390caa 0x119c27d80d28a87) (w 0x150c37889810aae 0x40c07f812f0072 0x20dc076815502a6 0xac416b824d049e)) (q (w 0x13c57388b503d2 0x15ec2a140ed80ce 0xb1449c85e10696 0x95227dc87f0562) (w 0xffc110803d027a 0x3fc1f2820b0812 0x13ec011839f0206 0x1cac4f987311222)))) (q (q (q (w 0x23ec43f8467123e 0x364068807f010e 0x2b9c45a81e901da 0x3b603387eb009e) (w 0x534083858f0c01 0x228c39886b111f6 0x1b1c249891f0206 0x22ec37a80d908ce)) (q (w 0x22d40f482b101da 0x21fc027821315ce 0x3b603387eb00a6 0x13ac02781e9073d) (w 0xffc01e422181da 0x1fc043820b07ca 0x4f4126824701a2 0x3fc081804f03d2))) (q (q (w 0x9540438a58807b 0x24042c7425581a2 0x24cc2a188a30dd2 0x95416b824f106e) (w 0x54c083812f006e 0xac436388bb007a 0x19c3f5804f03d2 0x3fc08180ed09d6)) (q (w 0xe4209403d8442 0x21c0a9820b07ca 0x34c126824f00fe 0x40c07f803d01b2) (w 0x19c07684eb0442 0xf6344804f03d2 0x19c2033c3b500a5 0x228c0a980ed8696))))) (q (q (q (q (w 0x1b1c49988fb1176 0x110c1f2805101a6 0x4bc136807b10fe 0x69408180ff12f2) (w 0xedc45a82b1010a 0x20dc029803d0336 0x7a45738067000e 0x154c5ab80d88443)) (q (w 0x253a127c4eb11f6 0x69422782559876 0x7a400388130202 0x884029803d0336) (w 0xcac0a280fa85af 0x1441f284d7099e 0x1fc4bc82f505ae 0x204c08081a5089e))) (q (q (w 0x14c01e819b0442 0x204a110c1e9000e 0x11c042825584aa 0x1c0d2844f0442) (w 0x14c01e819b03d2 0x22ec49188a2800f 0x214069803f1266 0x1c08181011026)) (q (w 0x1fac45a82b1020e 0x20dc029803d076e 0x11c0f48ae700ce 0x3b443f40078442) (w 0x24cc0a988bb1146 0x21406988fb0d8e 0xac408181011026 0x93c43f403f83d2)))) (q (q (q (w 0xfc0a5814d0696 0xac41108047000e 0x19c41b803d116a 0x952003c1e915ce) (w 0x69422780850192 0x14c01e819b03d2 0x11c4357403f800e 0x9bc5de406788ce)) (q (w 0x115420b88b919d2 0xac42aa8727139e 0x22ea0cdc05310a2 0xaf416280db0d8e) (w 0x19c2aa873101ce 0x29c05488371146 0x224c40888b7008e 0x6b2053c08d0562))) (q (q (w 0x1cc435881af022e 0x224c40885550336 0x14c1b888510562 0x334028876a822f) (w 0x45c23880671176 0x16c05180731146 0x21443f80a712f2 0x40c07f81011026)) (q (w 0x1c0468269007e 0x22d401e83b70fd6 0x14c0c781e915ce 0x22e43198858800f) (w 0x193c2ff8574807b 0xf6201fc24d048a 0xfc28d8c4911f6 0xdb4327403f9026))))))))) (q (q (q (q (q (q (q (q (w 0x32ec41c85ff0a0a 0xbdc01f8211023a 0x253c4ed88bb0712 0x325a01fc053076a) (w 0xce44c440678642 0x1e3464882c30932 0x12b40338813059e 0x276c45d82b10716)) (q (w 0x171c31d40678fd6 0x1ce158878d1922 0x29e0d880f7041d 0x124c03b8d0d0dea) (w 0x22ec0ab8073059a 0xed4011887f076e 0xe245a4827a822f 0x124c16e86f505ee))) (q (q (w 0x22ec03382cd05d6 0xedc4288ce9129e 0x14c1da802310fe 0x2f842b6864c8337) (w 0x3c03c8c0f08ca 0x18645f6827b161e 0x1e61da82150362 0x185c32684cd0c11)) (q (w 0x2d242d789330b0e 0xa9a110c38504da 0x244436883c90662 0x17742ae833a849f) (w 0x1d143ac82558b2a 0x22ec2d582c5049e 0xa546318c7512fe 0x253c15882110522)))) (q (q (q (w 0x8c43f885119d2 0x14c1bf8257076a 0x324416185f684d3 0x9a413d82210f1a) (w 0x253c158825700f2 0xedc3f5885119d2 0x14c1da802310fe 0x31cc4604221807a)) (q (w 0x165420a85ab08c2 0x9a62ba855d0b32 0x161c1ce8cbd1181 0xbdc00388130f96) (w 0x1eb424383890f1a 0xd2c1a883330716 0x253c15883c9078e 0xedc3f5885119d2))) (q (q (w 0x14c1da802310fe 0x16ac63b88c084db 0x161c2ee88130b52 0x32440cd82690af6) (w 0xa9c1548219011a 0x253c13686e9123a 0x88401e83b719d2 0x8c12787590e8a)) (q (w 0x2144029887f076a 0xe94631419b8562 0x9a62d485ab1182 0x1d14674894f04aa) (w 0xed4011824f0eb2 0xac4428805310fe 0x2b4441c424f8422 0x22ec033803f023a))))) (q (q (q (q (w 0x33a44a7819b049e 0x8c43f83b710a2 0x88401e8053076a 0xaf416180f88337) (w 0x2b8c2ff8b9881f3 0x22ec033803f0712 0xedc4288ce9129e 0x14c1da802310fe)) (q (w 0x17e41e4403f8442 0x204c2bd834b04d2 0xac4128864d0ca2 0x324400387ac80cf) (w 0x244407387cb160a 0x17743368759073a 0x2dec2d5857b0c92 0x19c30a85ff12fe))) (q (q (w 0xac44498811116e 0x21fc1db87eb129e 0x14c17b83b50046 0x1f2a127c85119d2) (w 0xa2c64887ad000e 0x22dc48880e7160a 0x214415888931022 0x8c43f83b70fd6)) (q (w 0x159a003c053076a 0x290432d83f90732 0x1c3ac87770bba 0x2ddc4bf82310b56) (w 0x204430686470c2a 0x21443168ce9129e 0x956029887f076a 0x1c3e5877712a5)))) (q (q (q (w 0x2b64498897f0a66 0x96c5ec8a2104aa 0x33a41c4824f0336 0x3e401e803f0442) (w 0x14c43f83b50046 0x191212ac94f10a2 0x193c230834b011a 0x290420a857b08ce)) (q (w 0x1d143ac8a890bba 0x1fac15885ab000e 0xed401180f9076e 0x253c428805310fe) (w 0x2e141b6840c84d3 0x174c2e782111492 0x17fc13488c118c6 0xbdc12782550aba))) (q (q (w 0x8c07c8ce90712 0x2144029887f076a 0x1764110803d129e 0x3845084221807e) (w 0x44404d862501fa 0xd2c1b586450f5a 0x8c42c384eb0c9e 0xe9c40980670f96)) (q (w 0x22dc1d083a50c2a 0x2144674894f1126 0x1ba448083b70fd6 0xe2c66b86ed0d32) (w 0xed401182b110fe 0x157413440fd80a6 0x16ac32d860d0c0e 0x1bac3b780fd12fe)))))) (q (q (q (q (q (w 0x8841c5837d19ae 0xac401e819b007e 0xed401180f919d2 0x253c428805310fe) (w 0xe6c1fc8566807f 0x17742ef82310732 0x2ca42d48ab70cb6 0xf943ac87770b76)) (q (w 0x22ec003860d0c2e 0x25fc5f685a51442 0x204421e856105d6 0x8c07c8ce90c5a) (w 0x2144029887f076a 0x1b7c5b840fd929e 0x1ddc52084671a1a 0x3e432b80070eb2))) (q (q (w 0x8c0ab8073007a 0x17641db887f076a 0x253c07e803f022e 0x1e029885119d2) (w 0x3dc2908be100cd 0x18542e98609042a 0x45c2ec80071182 0xf401f8381070e)) (q (w 0x33a44a780f901fa 0xed4011887f10a2 0x24842ab400780a6 0x2b4428284eb0f5a) (w 0x119c25086c7116a 0xaf41618a8b0f1a 0x1dcc45d87750562 0x8c00388a3013a)))) (q (q (q (w 0xedc1da87eb10fe 0x33a44a782b100a6 0xa8c32a400790a2 0x185c3a6403f8c9a) (w 0x19e5c286bc80a7 0x1184231841f17e5 0x14242cf40739266 0x97a07ec9ab01f3)) (q (w 0x134c2884117842a 0x8860f586788337 0x1a127c44308b9 0x2f6c3f042558c5e) (w 0x1e0c49980ad0a5e 0x97e4d1885517c6 0x1b44155821914f9 0xb1c134c5550e62))) (q (q (w 0x122412f885b10aa 0x20b43c18b250916 0x119c05980a300de 0x97e232808d08ba) (w 0x148c53e84b71655 0x135c499426d964a 0x60c07a80bb0c12 0x9b42908c03040a)) (q (w 0x1822151c45d08ca 0xf9430e84d7070e 0x2d40198a7d0a66 0x119413685210546) (w 0x1a019c45d0892 0xcc12f826d8c66 0x13b427886fe8067 0xa8e27a855684bf))))) (q (q (q (q (w 0x641428313141d 0xf240708135047a 0x27aa00cc1af026e 0x1a3c39540e18222) (w 0x2b2a09ac0c50aae 0x8f623084630802 0x32c014814900a9 0x104c2bb8463048e)) (q (w 0x16141f5855b0caa 0x73444440298a0e 0x6fc3b4405591a6 0x6600c83c48197) (w 0x8f20a4c62f1175 0xa162298491015e 0x2b2a166c9370ff5 0x1502167c4530a12))) (q (q (w 0x113428582cf01d6 0x1f5a16bc4530a06 0x18ac16ec88d037e 0x2852189c2b105eb) (w 0x1f5c1d9839d0ec6 0x142c4e2862b111a 0x27141d989b50092 0x8c28589c30626)) (q (w 0x282415e89a905ae 0xa14056808d08a6 0xa16167849108c2 0xb5e463816b10e5) (w 0xa9a0e3c1c71105 0x210408542a7858a 0x10ac13985a68657 0xcee245893084e7)))) (q (q (q (w 0x2d4a1b5c42709fd 0x1340a8437d8882 0x5460f48c70809b 0x1be21bfc0e70e61) (w 0x103c523438188d6 0x3021cfc14b029e 0x5e40d240c1857a 0x187c5258654874f)) (q (w 0x72465143d98c9e 0x104e50e8522881f 0x107e168890b1605 0x2fda1a6c8fb0699) (w 0x7140e3443d95ca 0x71e0ec87b10fde 0x19720ecc62f0035 0xb14520444f9322))) (q (q (w 0x12b6317887e88d7 0x220c4698aef15f1 0x13fe56e88d289f7 0x13ea2a1c39d0c21) (w 0x198c1e340bf817e 0x34461944fb9112 0xb1465445678372 0x292416445838aaa)) (q (w 0x2f322cfc1ed0a7a 0x2cc22cfc59f07c2 0x2654480815b0a8e 0x151c01d8c148a8f) (w 0x1ba4375876f0cbe 0x14041e045af83b2 0x2b8c2bf87ef0b52 0x18342d78b090cbe))))))) (q (q (q (q (q (q (w 0x1fe43f28ca7073a 0x1ba437585470ede 0x68c62443c18c56 0x1fd42bf8d0f0cee) (w 0x7644dc803b16c6 0x20020d1c3c7057a 0x1d6c35b881f16c6 0x15ac30686131a1e)) (q (w 0xc4432f828f0996 0x1db40c98191194e 0x68c0ad85470d3e 0x195c315862f0c66) (w 0xe741e3823b0696 0x132c2a741a3950a 0x6446538311057e 0xee434f876d0046))) (q (q (w 0x2384413815b0a8e 0x18cc0d187f910be 0xf1c11d862b0c5e 0x218a0d1ca85073a) (w 0x95c20a8a6717f2 0x14064e680eb0ac2 0x1ea40878041026d 0x2b8c1a5836709d6)) (q (w 0x221c2d588891a1e 0x1d743ad86b70a02 0xc5c2d4860d0c26 0x1974147843f0996) (w 0x22340c981910cbe 0x56c442887b1012 0x4de1d988628083 0x1a7c3b68041072e)))) (q (q (q (w 0x212c3f285470d2e 0x76431983c10346 0x220a020c62b0c5e 0x126c3c3887d0096) (w 0x218a0d1c6c71072 0x220c26682fb072a 0x68c4eb861715a2 0x16a42d588891582)) (q (w 0x29fc2678ad88347 0x28843aa428f8ac2 0x1f9425483f51882 0x139428e42fb882a) (w 0x19fc18bc7210356 0x182c174837b0dc6 0x8c431816b05f6 0x2864135c26b04de))) (q (q (w 0x95c20a8ab3159e 0x221c4e680eb0ac2 0x14540ec85a90346 0x18cc425862b111a) (w 0x95c13541a38fca 0x286453d84150fca 0x22342b08acf1566 0x1454319884b0c56)) (q (w 0x904011426b83b2 0x246c4b6887d07ce 0x5ac1f285851442 0xecc14788630c2e) (w 0x29ec20a826b1652 0x15845598acf1432 0x18ac446851503b2 0x9063f286331096))))) (q (q (q (q (w 0x1d143a186b1062d 0x7ec0d6426b8b2e 0x23f45e641fb82d6 0x9ac20a81fb011a) (w 0x5ac2b4826110fa 0x212a135c6330c5e 0x9ac41886330772 0x4dc44383951106)) (q (w 0x212c3f281a30482 0x4de02086330f8a 0x1ffc3c189fd0c01 0x29c20d1c3c9057a) (w 0x55c1da81a5010a 0x9061d181ab035e 0x3c1d380850175 0x68c01883b5025e))) (q (q (w 0x51412089010dd2 0x1f841a58141027a 0x2ee09581070746 0x34c0aa855910a9) (w 0x26dc018802b00ca 0x7a43f081a502ae 0xb4c01140658256 0x24cc42a884f1246)) (q (w 0xc406880d3092e 0x4ec33b812f10b6 0x19409f810301fe 0x41c3f0808503d2) (w 0x103c01140658256 0x20ec39886b1076a 0x19542c28bcc810b 0x19dc42d808510aa)))) (q (q (q (w 0x21520a0c107027e 0x55426e850b0aa6 0x274c393802b0a32 0x1aa44808157136e) (w 0x1f840a08241034a 0x1943c1812b020e 0x18ac42f83a30176 0x14c32a402b8c66)) (q (w 0x216c04288551a26 0xa641508b8518ea 0x21442d40538112 0x7ac0a188550cee) (w 0x1943c180530056 0x764083812b0176 0x18ac319885f0fc2 0xb0c1bf402b8746))) (q (q (w 0x119c0118a710aaa 0x21442d811d076a 0x215c400884d017a 0x343c282836c80a7) (w 0x8540e0861715a2 0x1c0c20d40658422 0x1afc28b85190b56 0x11f427684dd062a)) (q (w 0x15542a98c6d08ee 0x18bc39187310eee 0x18cc42b884d0c56 0x24cc6108544810b) (w 0xd643d281e912ae 0x213c1a5830d0412 0x248c49c8cd70986 0x59404683b50046)))))) (q (q (q (q (q (w 0x244435881ab035e 0x1e0c032885b010a 0x76432b851500a6 0x18ac42f87e104fe) (w 0xac42b8801109a 0x215409b80410f82 0x39a015c6330766 0xc4433980230582)) (q (w 0x24443b7866b076a 0x1cc439480690352 0x139454689971536 0xac08a84e10232) (w 0x1f8413f813710aa 0xecc42b8801109a 0x176c08e402b8c66 0x274504884e80a7))) (q (q (w 0x6b41da802314e2 0x1a631987e11992 0x6a41da82ad0045 0x21343f086b100d2) (w 0x14c42d88571002 0x18cc0ec862b10be 0x22618e884e80d3 0x105420b8a7b0079)) (q (w 0x6a422c40bb83b2 0x1c8c04480bb0a3a 0x7ac29c80690e1e 0x1f842738cc909ca) (w 0x1a6315863310be 0x22205dc09d0c01 0xed453881ed0a72 0xfe412140898176)))) (q (q (q (w 0x16ac23580bb8bba 0x1b1410f800104ce 0x8d435986b50d82 0x335c02c896b0732) (w 0x1ab44f982c51272 0x60d789010dd2 0x216c03480890c02 0x1f0442b802b00a6)) (q (w 0xecc3f0885f1002 0x104315863304fe 0x382015c1d9026e 0x1864687834b06d2) (w 0x2b042d4865880d3 0x154c1f28855092a 0x183430b84eb1766 0x4c1268d0f0cee))) (q (q (w 0x39c398877700d2 0x14542bf8c49057a 0x18ac42f87e10cae 0x158442b8801109a) (w 0x3322034c63303b2 0x119c1a9800103d6 0x323c235885504b6 0x39c3a28759010a)) (q (w 0x2164034885b058a 0x1f840ec855d0ac2 0x2004426862b10be 0x27d2034c63310ae) (w 0xe6c4b84089938a 0x215404481110002 0x1f8416280e7010a 0x2004426862b10be))))) (q (q (q (q (w 0x189a044c63310ae 0x27e45698b4f05d6 0x4c2c3808910b6 0xed4011806917da) (w 0x217c0ec86570a2a 0x213a034c6330c56 0x8c538809d09f2 0x4540d54089876a)) (q (w 0x34141048a111796 0x1ac41e383990736 0x2152070c9110da2 0x21640708085179a) (w 0x7642bb8c5107d6 0xb1442b8801109a 0x456319884f10b6 0x215423381ed01b1))) (q (q (w 0x3843ac808508d6 0x18cc42b8801109a 0x2b342dd4085858a 0x326c5588a211042) (w 0x924042803d0ac2 0x213c08a8245044e 0x8c538809d0136 0x161c044885b076a)) (q (w 0x217c0ec86570462 0x21604686330c56 0x12ec1f783e316e9 0x2260be817902e2) (w 0x213c04480790711 0xbdc0468023013a 0xed45f685610362 0x1a40428bd304e2)))) (q (q (q (w 0x18cc3f0885f0f82 0xecc0ec85150c56 0xae09b80410056 0x8942b7898d1941) (w 0x2c2c22340699966 0x1e61798aeb0692 0x180c3298b0b0691 0x23ec03b40858bfa)) (q (w 0x20c0a1813f034a 0x1442041c8070252 0xf940418121179a 0x15dc01c8a630802) (w 0x2a7a041c6090c2e 0x2262c380830bfe 0x2e8206cc9990691 0x161c04280d90112))) (q (q (w 0x32cc03c83ad0026 0x2f34436401380d2 0x20c200838b12ea 0x182430686470aee) (w 0xd2428a84eb1616 0x118c499878480d3 0x40468a5f0126 0x19dc2b6861710e6)) (q (w 0x8c03486550ca2 0x7641a483b9020e 0x20143f186331092 0x1a6437862b10ee) (w 0x1e631983451091 0x23452f87bf1511 0x1d643a780e70e7a 0x15ec2b682c50bba)))))))) (q (q (q (q (q (w 0x1e41dc80d90046 0x17fc68788730b56 0x1f8c319884900d2 0x21943158877100a) (w 0x1584438855d10de 0x1652034c27f03b2 0x1cf40d7801900c6 0x1c9c48886b10d36)) (q (w 0x201443485530e62 0x18e3d3886f10ca 0x8c2cf8ae90f09 0x18c436834b0772) (w 0xd9c663834b0b56 0x18cc424801300d2 0x158443885150cae 0x18ac43b855d03b2))) (q (q (w 0xac02087c30fc6 0x1a6c00c4079826e 0x1cc40b489110d62 0x21b4434855516d2) (w 0x201408e805308ce 0x20e3d3886f10ca 0x331c041807910e5 0x4dc034834b06ce)) (q (w 0x18ac43b80130fc6 0x18cc42480410f86 0x76428a86570056 0x18c2cf886c80d3) (w 0x2ba443987850b56 0xd2c1b38cc70106 0x21c42ae87e3026e 0x18ac43b80130ac2)))) (q (q (q (w 0x145432b80410f86 0x1a4114802303b2 0x18e01586331092 0x21b423184670b05) (w 0x234049878504ca 0x21dc40286330002 0x1e6011886f0c56 0x297c60f80e70e89)) (q (w 0x219440287e310ce 0x2a32041c2c510de 0x24bc436808d06fe 0x193c32a86170a16) (w 0xb140418079198e 0x18ac43b88050fc6 0x21c42ae886f10ca 0x1e601181d90ac2))) (q (q (w 0xaf43988c2f01cd 0x2a4448f86c71072 0x119c436861709d6 0x4740298d0f0cee) (w 0x8c031807910e6 0x1a4114856f0ae2 0x14540ec801304fe 0x18cc42481370cae)) (q (w 0x20143f180410f86 0x21bc432862b10ee 0x47462240138056 0x15fc5cb843b088e) (w 0xd844bb40639546 0x21a4161813880d3 0x21b43c28ad1170a 0x14c2498839090a))))) (q (q (q (q (w 0x18c0348c45023a 0x15fc551896d0046 0x177c513887080c7 0x154c39589f3105e) (w 0x13a40d48a9a80f3 0x1e423b847d095e 0xa6c04d809904ae 0x1b4407387150792)) (q (w 0x1cc439383991222 0x219440285531326 0xb142b983e710de 0x18c439896d0046) (w 0x18cc424862b10ee 0x24c000407983b2 0x142c1328cc70f0a 0x1f8c275807910da))) (q (q (w 0x18c439886f100a 0x8c0ec862b10ee 0x20e319884912da 0x21b403c8b3d10d1) (w 0x1f8c4b68083179a 0x21dc51086331092 0x142c32a40798c56 0x31b4436408386ce)) (q (w 0x39c3d387310106 0x21244338a5f0502 0x219443b88050fc6 0x3112042c2c510de) (w 0x21403c8ab304fe 0x18c439896d0046 0x21243158877159e 0x177203cc1d90c66)))) (q (q (q (w 0x1f8c1628a5f06ae 0x2164378865100a 0x196427684f105c5 0x99443685530aaa) (w 0x2d8c04983990f0a 0x244407389810ede 0x17743ac87570ea2 0x201431988490c5e)) (q (w 0x21bc432862b10ee 0xa3a044c873058a 0x29ec21083e50c2e 0x2aba04cc5ab10e2) (w 0x21cc3f180990112 0x31142c2857b00c6 0x21dc56780790b0e 0x145431988490c56))) (q (q (w 0x105453d408983b2 0x1c3c273887119a2 0x21407380010b56 0xee401182c514be) (w 0x311413f808910ce 0x2b3c03c857b0b0e 0x21bc009806310e6 0x1f8c402887710ca)) (w 0x18cc01588490f86 0x4dc020862b03b2 0x3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5829734127279257632800),(1,282280554095039643588122443815),(2,36271648783038509220282407),(3,1491030),(6,98967590600839),(8,98967590600871),(10,1053922586415644778),(12,239478555724302879372056982676053456799775627191435274),(13,1982578),(14,1188999232510689289),(15,2535548817783202240660741470543901),(17,1425454),(19,8892154899028178575505),(20,1121520016233717961),(22,8892303535410215698614),(23,109412682498185),(25,73450324147849193976152238),(26,15167774855),(29,133606434652190),(30,15704965226),(31,9187523502580377649304),(32,5829734127279257419805),(33,157786428866592),(34,1008923428546789520),(36,1523798),(37,3948040130970779901969),(38,65289410679054060817121415),(41,1121529914053107885),(42,1080987063387693087),(43,900811744359817350),(44,14508844018487257410486286),(46,86749393237969451354644511),(48,896306371543924372040243961903),(50,9187573055920174112913),(51,9335174031208602861721),(52,1121529914052763829),(53,1121528813467205789),(54,32340979549718945017839630),(57,986404880519405710),(59,114363102093451),(65,1121523865665069209),(69,343044507442768501659332678069253290721418),(71,11142189240628413808657),(72,1139543212714860689),(83,75264598230903135491145862),(92,932341339932188702),(93,61146921975065661218280809268200701986),(95,500937519657846371587328445181204653269039),(96,1139543212647850033),(97,160950038533970314825782403086),(101,11806208973589243486237),(111,136902688039065),(115,71946493676246668789299004826024402958),(116,963137300016940955029874106391),(117,133606502392010),(118,55916988558229856615522336),(124,123708548259985),(126,139103321661585),(130,534854175943384603354314457224),(132,62871780292669494613074056),(133,1139547611097399374),(134,2398346975798534291481),(136,100066162573335),(137,19647110820264355939172366),(139,9335174029561348718773),(142,136905372598445),(146,6752197464743073595422),(150,9298276039463032750258),(152,1139547611231355037),(153,1072082975572320985181528924174),(154,240186966941090537341242687500),(164,16107069552),(168,65289410557456870878118033),(177,117570471193471488694116358),(202,11584825526706189361181),(205,123159866572952),(207,1139544312159592629),(218,65288672696703320975310984),(221,86871888822305),(224,1121528812594897041),(227,123155906756641),(233,85771571437601),(236,1982551),(238,55617340012339222881157258),(242,1013424278857834649),(249,2974049),(252,166029410197518),(253,2312459641489936854962547059843086),(254,23757471843),(255,91819019944070),(256,94018043199622),(257,98416089710726),(258,124804368777350),(259,155186539079191546771280519075977541050402),(260,14905419600110310195234),(261,92918531571846),(262,95117554827398),(263,99515601338502),(267,26296350451642499535708185),(269,1094498968963309715),(270,86441553765684210439553055),(271,1324087979945549830),(272,132506251927705),(273,1121529913650045097),(277,124258706907271),(279,309519165923708233881460408337),(281,747786512751789650465547075598),(286,119310971953294),(287,614088989948012804407853056152),(289,36271648728984866989113378),(295,114363102503110),(296,136905573990569),(297,9298253519816232632522),(298,1491059),(303,123314123386405015691821122),(306,1121520016166199441),(308,517519688522753254685139009550),(310,1490999),(312,6973711533059362496566),(313,1058470171138973835),(314,1058470170803527819),(315,837765199746654346),(316,1053944579064430763),(317,1053937981860438154),(318,1053944579064422543),(322,8301967175609681649809),(323,16644685902),(324,1711436581904457773),(325,96718677764131256539545629),(326,9298240006267967594707),(329,76473450479738993235148974),(333,50180385222982426264936842372453842978),(334,7674696810111240904840),(337,12986944724889504055321),(339,11142342363015744405542),(344,704545),(346,16644177936),(349,136351522848936),(356,1013428677642551441),(357,936862535235281035),(358,5111761502069281994995005567393822),(359,8301967189903332810897),(363,8855419042361449373723),(366,1116978477548183583),(370,131953275027600),(371,136904768684149),(374,16616688732437931716369072554770653190),(375,9187564039926302974112),(376,14206428078128464511811598),(378,1116978475333591071),(380,1139543211574272176),(383,1094477525801844870),(384,837769598330101906),(385,1089973376486105234),(386,14508844000472858901004305),(387,52174511276858908223245567086349860904),(388,5801279234161443803774831741747232),(391,25942769221037435847080815516898551768567796441114),(392,14020966716623857033248),(393,136349911097375),(394,63140865398124028221031240494364557378),(404,11142342353119804121105),(405,9335174030111171772494),(410,1121520016166224029),(411,13356510121307851415599),(413,1139543211574436047),(422,16175014064),(423,136904298930333),(425,1121520016233332893),(429,684582329947250705),(431,1121530463809003745),(433,119860593516682),(434,76473192180281568256450764),(437,1058470171944542347),(441,8080610766818475344011),(442,86441406191734919298015257),(446,7564079388915934544008),(448,1002765587665289297588608630850),(449,1139547611231772854),(458,3579078225698459222047),(463,7527100332376132337812),(471,7600743148397011410975),(472,1117024664621293736),(481,1441249191900184632),(492,9335174025161289031864),(493,136354476007629),(494,199567870722080),(500,9335137998013873062076),(502,1013423729169260689),(506,27506087995559712257204238),(510,101715430023198),(515,136903225057464),(518,1121530462667735192),(521,76170591763467142023053466),(524,827030387648830269847115128846),(526,1855545175393804320),(527,279798327561780294207553093649),(535,128657491869899),(539,8707921672962785812686),(540,132504641470609),(541,127558517137614),(542,91282754745888277596069930),(546,1094498968896159890),(547,1121529912375042229),(551,176480005816380),(553,1013428677307007121),(555,673473537104535523494402834440),(565,111225787599529898595065903),(567,10551803340134145040398),(573,100610615795727),(576,29319661219454985995280398),(579,14508844018487257410486289),(587,123709286916241),(588,2398346971400487747601),(589,132506252378321),(590,1013428676904345745),(591,1121524412534620214),(598,942144),(600,119310703313049),(608,13577312604387119996945),(610,8006706669444058456205),(612,950361788171845811),(623,136905573605529),(631,7600761162795520892959),(633,1139543212648169648),(635,9298212923638247186507),(636,1121528812259319953),(637,96723363809133163582980128),(638,37783101309046414865981457),(639,1080987066072694873),(641,123709622419609),(646,119310501986457),(647,851282596369686674),(649,9298240006262598221958),(653,132505111232681),(665,14698479773),(672,2031858),(673,37783101309038717479157789),(680,7600878300365559554063),(687,282280554095039643588122443794),(689,16242262243),(690,981871590654828571),(691,67706339863979995392180257),(692,2312459641490674747247342876098591),(702,3579078225698862096415),(708,9298244509318241714379),(711,10551893420373096783894),(713,1139544311555596466),(719,136904298438801),(720,8670987641972487217325),(722,9187577560622870315190),(726,86441406191725022686732313),(728,1139547609419391129),(731,277331515939597768003812868140),(732,10551947467966604615705),(737,9335110971468507898056),(742,4612122915974116999197),(746,1135037413930442924),(753,309519165923762285324668370958),(755,8560307163784455504039),(759,129206173704365),(764,1445717610041507888),(768,1531950),(775,279807093712841069211832148000),(776,37783101309038718351695904),(781,23878683284360327426474001),(784,123709622419638),(785,136355885498548),(787,1094503917638238408),(794,71633024213220035886702624),(796,91281500151093737711550502),(798,1085487920612253835),(799,36574175444396339576037408),(800,123155906789409),(801,71032730817082911062605962),(805,37783101309038718284587040),(817,9298239962829606625341),(819,1085484072322023622),(820,8855419025868774957083),(823,14499438098204019736582),(826,14942159955973048975366),(827,136905372663992),(829,12483739706),(830,1661864000654606384),(831,3514655),(832,3547451),(833,9335137988668561154249),(838,100066027823132),(840,3514641),(841,3547409),(845,3547417),(846,70427935388440226800336913),(848,3416349),(849,8043708243427744768027),(850,3547421),(851,2312442300053332916468614301057042),(856,3547423),(860,136349911539740),(862,1139547611231617208),(867,132505379938449),(868,34154552733070276633559054),(870,3481903),(872,3547439),(874,932345738448478343),(875,11585037196439035723823),(878,3383611),(883,80273610948675),(887,136349240868998),(889,34155991687204313848217632),(891,16644276252),(892,14942313105852063088706),(893,5829828728713110102049),(896,100065357152390),(901,3481935),(902,3514703),(904,134702188298408),(907,3449175),(908,1080944184179867760),(909,37783101309053013479514172),(910,32342123337914710390685710),(912,3514715),(914,1116972981198831736),(918,3023201),(919,3579064710499651502097),(922,819742003734659215),(923,12281397278),(924,1008893187613794337),(926,3383659),(927,2973999),(928,3481963),(932,1121528812863299737),(937,132504641462417),(938,14161633480),(943,1058460275534078091),(944,264946673867810079443064709137),(945,9150639005139001606187),(946,11585118278274758623261),(947,98968060395688),(951,3416445),(952,34156139261156903793066016),(956,114363101986951),(960,215421213946476432188386779150),(977,1085495067505270953),(998,981870484633411611),(1006,1562766664964194318),(1007,129203220398110),(1022,1121529913046376658),(1025,819735405792378934),(1027,837749804301860922),(1029,80273610948672),(1036,1008886590141939808),(1038,16309305557),(1040,133605831123122),(1042,24181431311140196295327761),(1044,23879015370781403396653070),(1045,1134987379708313724),(1052,132505379938511),(1053,1585329197751205905),(1054,76171514199766512648708300),(1055,9187573055923731234990),(1058,130873857835166102444040214),(1059,1589806406348177440),(1076,837753100084912186),(1119,1089991520239968395),(1147,95667176218673),(1148,12322934001327489499206),(1149,1777873),(1150,113813011112078),(1152,3383583),(1153,2629919),(1154,1121529914053034165),(1156,2629935),(1157,1292568831210160160),(1158,19647258394225192691089440),(1159,124258706972807),(1160,3547457),(1164,8264979067335235330075),(1165,133606435258566),(1166,3383599),(1167,12986944725439260139551),(1169,34155733428273785071722518),(1170,1589803657770385434),(1171,1121529912375025817),(1172,16107044919),(1173,16107618416),(1174,1139543212648005808),(1175,977397681265098894),(1176,16980336840),(1177,116562259992721),(1178,136355146186839),(1179,4868357726708106529163214493966366),(1180,11806425149669892284448),(1181,114857251103395488465535036),(1182,1080949679992578107),(1183,16644964464),(1184,16644833376),(1185,16643711040),(1186,10551947470165694996494),(1187,86441775180659589822799886),(1188,127557241856135),(1189,139104597156028),(1190,16644489303),(1191,2031798),(1192,11142315338119512449038),(1193,14020088508102268690461),(1194,8855364996965891448886),(1195,75263491412736369298186390),(1196,9298276039463032791218),(1197,9187564045424398033101),(1198,14508844018487257410519054),(1200,12322934001327489499150),(1201,8634058125027780444298),(1202,1445688469694529562),(1203,68176164110400),(1204,515043810768819082324989821067),(1207,1139547611231568050),(1208,19647258394216945615552526),(1209,3357640720776872411162),(1213,157786428801056),(1214,1491008),(1215,16912924796),(1216,3514721),(1217,2892097),(1218,176478126473248),(1220,19647258394225192422604814),(1221,29319698112943135964528654),(1223,264946674421302480245042307086),(1225,3579064702805016444960),(1226,3383643),(1229,3416379),(1230,2580767),(1231,37783101309053013278031898),(1232,14631223386),(1233,123709756678351),(1234,139103322120399),(1235,1139534415280070816),(1237,16980385992),(1238,10604142622),(1239,16241639454),(1240,123709286916303),(1241,56825306493165181198278796),(1242,16913465468),(1244,12215107614),(1246,94904624852840169098043423),(1248,16644522042),(1249,16644292638),(1250,123709622239385),(1251,100066228912182),(1252,1982528),(1253,1139547611231699122),(1254,133606502391978),(1255,3383631),(1256,184174707867680),(1257,3416411),(1258,1139547611231748312),(1259,1121529914053107925),(1262,62871780463815627174445190),(1264,123708951339206),(1265,127556637876399),(1266,1134992872366907451),(1268,98967926169768),(1269,19647110820264355939139598),(1270,1117024664151597254),(1271,132505111175335),(1272,132505715417264),(1273,3481969),(1274,136903694557337),(1275,129206173802669),(1276,76171514199766513588027566),(1277,94905289007684416478355482),(1280,8634058125027579117706),(1281,136351858475181),(1282,8634062630277010899082),(1283,833263249520951440),(1285,128105185681579),(1286,16645005501),(1289,11142315338119445266446),(1290,19647258394225192691040270),(1291,936862532081139847),(1293,5801348568476083368658189708288032),(1295,1008893188419747873),(1296,136904365957321),(1297,3121467),(1298,129207784136843),(1300,1058466322848465038),(1301,129207784038539),(1302,927784408285929501),(1303,1139543212648317098),(1304,3416427),(1305,8855148803289835233310),(1306,1058466323049865370),(1307,1116976276310319127),(1308,1080959577744744497),(1309,1080943079768596527),(1310,1711436585461702716),(1311,747786513489713412628992614414),(1312,13577366650333239574576),(1314,702630265642000443),(1316,136904298930380),(1318,837728358858350635),(1319,8855491099955487432747),(1320,9298280542513911234761),(1321,15101288648),(1322,136903694032953),(1323,71635164107590728847581198),(1325,123709555318944),(1326,708174244883314844925967597600),(1327,7600896314764337471503),(1328,8855148809893817745441),(1330,12987016787981636993041),(1332,8634058125577939419334),(1333,133605831172309),(1334,1058466322915647686),(1335,6715263390866586460175),(1337,120410617782426),(1338,10551929440923711389721),(1339,136355549462640),(1340,18136064199188913963876366),(1341,133606435012781),(1342,14027399334),(1344,1292566082363932698),(1345,9298244509318241714380),(1346,11806479192865420607517),(1347,1135039612953886928),(1348,13356005721448725102666),(1349,136905372598448),(1350,1585320400987095063),(1351,12765628834200219279389),(1353,29319698112917294823981078),(1354,29319698112917294823981070),(1356,10551803340134145040406),(1358,123617277192009961460531234),(1359,136905573720233),(1360,56825306493165181198278795),(1361,132506319249577),(1362,34155991763778153507848224),(1363,16644784218),(1364,9335174031206992150696),(1365,16443343048),(1366,139104932929755),(1367,1499182),(1369,136904365760681),(1370,9298140900131283918875),(1371,130304208887976),(1372,113812741693515),(1373,114363102478471),(1374,4612172457219889520669),(1375,9335169527061702738093),(1376,136905372827856),(1377,1058462474557808840),(1378,1121523865061089449),(1380,5111781306086415294320222111416352),(1382,15906537672),(1383,1121529913046130869),(1384,1121529914053034197),(1385,136904366031017),(1386,9298212957725321977899),(1387,136905574121681),(1388,1099011914909565140),(1389,8670987639222433071242),(1391,127558517113032),(1392,8855139796093801996316),(1393,136905574195416),(1394,131951059410991),(1395,123705595469969),(1396,2398328957001978265617),(1398,75263897389753368799813815),(1399,9298240005718076661856),(1401,3579028681705518268430),(1403,1121530461929537689),(1405,10588994084000791658528),(1406,8707921672962785788108),(1408,173181470933052),(1411,1630427866926506058),(1412,75264524164657478227165216),(1414,1139544311555612853),(1416,1135044011470176464),(1417,124830593980743173806710813),(1420,229256563949628),(1421,139104932864217),(1423,1085495067773894856),(1424,711654509541597217),(1425,19647258430245742634549270),(1426,986403230916870298),(1427,1135039063265132746),(1428,129207784546474),(1430,76473450479738995181469900),(1431,1121528813534691528),(1433,129758144512205),(1434,3579064702804949336093),(1435,16980181149),(1436,1121530462130856089),(1437,1008919576832491553),(1439,1121530463204868153),(1440,6369290704535133481679323430084634),(1441,1711436585663078507),(1442,132506319397062),(1443,132506990485703),(1444,114363102224523),(1445,34156139337730741036646417),(1446,9298276039463636992210),(1447,133606435135689),(1448,1085496717980950733),(1450,74962367019223544285446278),(1453,133605830647955),(1454,127556637876375),(1457,11806740428032691372064),(1458,15168250022),(1459,1094504467595477198),(1461,116009685147786),(1462,63475173277808086433841299),(1463,12987016787981637378080),(1465,1135039612953829577),(1466,70730204160229230425260170),(1467,1044959370579132584),(1470,1085496717980852429),(1471,30908242657111673064529238687224348704),(1472,16644980918),(1473,127558517203150),(1474,136903761952921),(1475,240186967199489069562191888409),(1477,1135044011537342680),(1478,8892389116998885998797),(1479,9187523508080217645238),(1480,5111761502067953694259276987883546),(1481,309512515282083774287235506190),(1482,11806479192865622065184),(1483,1121528813534781646),(1485,1139547610493149365),(1486,623994323983066660774645071931),(1487,711654512695713825),(1490,1558295504352665631),(1491,114363102478537),(1492,1053965468711075873),(1493,1008926173902356513),(1494,6715331001493094449206),(1495,75264524164657478227157024),(1496,871610736541905742518072639502),(1497,1135039612953764041),(1498,123709085163665),(1499,4612122915974116933661),(1500,8633895950355312517174),(1501,37782510891631169639940128),(1502,133606435012778),(1503,1711436585125765149),(1504,37782916652444048060448800),(1505,819684821210177553),(1508,37781330205425513064038426),(1510,15101132957),(1511,11806208973589042167833),(1513,819754099772031030),(1514,279807093823562070999276314638),(1515,819708462119526425),(1518,133606435135701),(1519,932356186829086859),(1520,119861331779730),(1521,819708462119526417),(1523,123709622034585),(1524,1094503916631605452),(1525,601707171482019217629267410998),(1527,55011991501157942717718582),(1528,10551947455322220896270),(1529,116562125750471),(1530,1139531116476752071),(1533,1085481323207401670),(1534,19647258443765338347929626),(1535,8966135548799832473746),(1537,1017922379652120710),(1540,37782879876059936313393181),(1541,32644945066125572801159182),(1542,119310502117542),(1543,986402131404865678),(1544,1121528812863414441),(1545,9187577560621595115719),(1546,8855491084563197567006),(1547,1630414672719790122),(1548,8855419053355559501905),(1549,16242073746),(1550,136905372745894),(1551,109412398870107956041179215),(1553,114363102126215),(1554,119310904795302),(1557,195614173428586314130256011281),(1558,136904298897592),(1559,927828394320977935),(1560,3357640723525651480605),(1561,123155906691105),(1562,11806425149670160793647),(1563,8855274911783164182555),(1564,3579028674007930372125),(1566,139104932929761),(1567,716156463526002742),(1568,927828388952268815),(1571,810742502202261534),(1573,10551893430268634284049),(1574,465521373494125413362618785932),(1575,133606434980006),(1576,133606435258534),(1577,14631461010),(1578,1139539913509134509),(1579,1085495068646342832),(1581,1445724207446843452),(1582,12322906976431257542726),(1583,12322906976431257542670),(1584,76170628652458287555674268),(1585,1139547611231781052),(1586,2957607),(1587,138553096478876),(1589,75264598406563865749192872),(1590,1585329197751590944),(1591,8892141388778314014750),(1594,136905372827824),(1596,9335174030106943537182),(1597,1139544862318485692),(1598,981899631557959818),(1599,8634058098081557733406),(1600,1558304301049831450),(1601,9150593953745940783137),(1602,8264961087019841667105),(1603,10588940040805330313248),(1604,13355929156955920621615),(1605,596758131924656327539518218446),(1606,37783101309056311812915232),(1609,8707921672960638042284),(1610,10551893412126692392977),(1614,1116991675178483832),(1615,13355924648408021327914),(1616,124806650757288),(1621,616567892008618259864667684896),(1623,133601266843678),(1624,86869069873182),(1629,9187564040474582171816),(1630,1139547611231748280),(1631,8265123242997524987979),(1632,83566574952471),(1633,8633913996085943459883),(1634,711654509138894875),(1635,837756402310529047),(1636,100065758928919),(1639,1085495067438088337),(1640,12322780866295170981919),(1642,1139544311555645621),(1643,11806425149670160719904),(1645,1621361843598065703),(1646,8265069139324829949967),(1649,41875225666782005104206695762565955729),(1654,1080965627274182828),(1655,109412398870107956040917039),(1668,235851754373152),(1670,114363102011527),(1671,136905574195384),(1673,1121530462734844057),(1676,1634875391796404284),(1678,1013428674152865937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13544f8849b0a21 0x4e68786771516 0x1104231402b90b6 0x121c3fd406388ca) (w 0xc1203ccad50f3a 0x2163c287e3198e 0xddc5d285f50cb9 0x1aa44cd89d30ede)) (q (w 0x1fa2044c94502d6 0x2e140264099875e 0xb2c4ee404d86ce 0x1f940de87868137) (w 0x2e3206ccb9f0f8a 0x49c09240e187c6 0x46630a8604822b 0x9a014c4890051))) (q (q (w 0x7bc142402785be 0x4ae5308a5c824b 0x26a061c1bf0185 0x123c645409b8012) (w 0x136093804c826f 0x24c161890b0359 0x4fe16184868273 0x31d454580650ba9)) (q (w 0xe941d08ca080cb 0x50e2268c628283 0x51628e85fb193d 0x1eba0b2cc0b0fc5) (w 0x5ac4124169821e 0x1e4422888c3197e 0x5e630b8c1282e3 0x251a0bec7dd0a31)))) (q (q (q (w 0x179202ec39300ba 0x16fc21b85eb1416 0x15a443c41a39652 0x22c43fd88e9119a) (w 0x636512818c834b 0x21e4474841707e9 0x6a645887fb119a 0x229c468817110d9)) (q (w 0x13dc46641718fde 0x15602a87f48363 0x432118cc831119 0x33743f742418726) (w 0x1fd404e88aa8493 0x99e1b4864e84b7 0x27943e1839d10f1 0x9be60d852284d7))) (q (q (w 0x169a13fc3931781 0xba140c59d156e 0xbe06b80d503d2 0x2aaa0f4c9250aa9) (w 0x15fc070835f0052 0x134c47d8b1e81c3 0x220c0e88790850b 0x18120e9c1d30f9e)) (q (w 0x11c443e428d851a 0x292432a428f9112 0xa8613588628533 0x1692156c47110e5) (w 0xa04165c619159e 0x3dc07a896e85a7 0xb8e1fb830e81ef 0xfb2175cbb506a5))))) (q (q (q (q (w 0x288c1bc42cf859e 0x6ec54242fb8cbe 0x3172182c7e50f76 0x138c25587330702) (w 0x105c60f851703fa 0x1cf4182852b0fda 0x1db448889cf132a 0xd2c3068b430eee)) (q (w 0x275432a864d0ff6 0x1f9c1f980df0b0a 0x7f665785f10fe2 0x105c2d58abd0e6d) (w 0x2f343f687fb0f76 0x7f2182ca531356 0x7f665783050a0e 0x2e7c167c2cf0375))) (q (q (w 0x24dc02080230372 0x2f343f687fb0f76 0xecc0148a531356 0xec3f281fd0fd2) (w 0x1fd43f589b91386 0xa145628c468077 0xec034857f00a6 0x15fc1428b8a83fb)) (q (w 0x270c0fe89ae860b 0x142c22941fd9372 0xc3e0dc8b9f0376 0x53218bc3671a25) (w 0x1f0a18ec1530646 0x7620adc15b198a 0x21aa191c6e91626 0x1220adc7cd02b6)))) (q (q (q (w 0x30f44ea434583b2 0x94630a825086af 0x1f221afc62f0091 0x9844544361945a) (w 0xe06285867686ff 0x1e0a1ccc1c9083d 0x1f4a1d1c84b0392 0x177a1d3c7f5037e)) (q (w 0x11d426043af8cfa 0xfb61ae87c48783 0x154a04cc09910f9 0xf1c1e2855505c6) (w 0x240435086e90e4e 0x1a9a171c3910d52 0xf1c14180e30616 0x24440c98191078a))) (q (q (w 0xfb43cf41938d4a 0xc2e2f88a508507 0x73c0e983170ef5 0x63c3c9832d0326) (w 0xf0c63a418f8f0e 0xad40c78783065e 0x1d9432e860d0be6 0x1e5c48886810eda)) (q (w 0x267c2d48723132a 0x30240b08abd1902 0x63e3c3839d082e 0x64e63a844b1515) (w 0x220a0e9c3e312b5 0x1fbc16380930186 0x11ba197c8d30f9e 0x1f921e1c0930086)))))) (q (q (q (q (q (w 0xf0c51987fb176e 0x3a434343c3817a 0x17c03e82ab035e 0x4d454a86d10d62) (w 0x24c39885b50b66 0x1ef453282c71696 0x2b843dd87d90f8e 0x287c19783c30fa6)) (q (w 0xfdc2db407d817a 0x96444d84c708f2 0x20ec5df865d0aaa 0x5641cb89fb06f2) (w 0x1c9c354876f1336 0x3a6049846f1202 0x1c9c074883b11dd 0x3a6049846f1202))) (q (q (w 0x1fd423f8c390fc9 0x3a605e80e91466 0x7401281630d09 0xaac0d781ad08ae) (w 0x1b4435886930266 0x20ea00ec093058e 0x1f1c3de801d0e62 0x3a43e98ae10f76)) (q (w 0x2f450f832f00fa 0x220c061886c803b 0x2d6a03ec7cf0fde 0xeec4a740c38ac2) (w 0x2d94299818a81d3 0x8b41d980e9031a 0x15845128725129e 0x32a099c5410186)))) (q (q (q (w 0x2d8a09ac39112ca 0x2d440d141639306 0x63658083788317 0x294a0d1c6291119) (w 0x2ccc59640f981f2 0x91465d42598b7a 0x1032197cc1d18ea 0x185403386bd1492)) (q (w 0x167452b85a6872f 0x1e5c0e487f48787 0xe8c3f043ed9112 0x1e1c110835a8747) (w 0x724110877a86b7 0xf921adc35b038a 0x221a1facbdd169e 0x6da1fbc88103f6))) (q (q (w 0x1782207c0a50246 0x28c43a785991572 0x9844a886cb123a 0x218c01188f70126) (w 0x15ec3c383b30772 0x15e42ae8c4f110e 0x15fc44483ef045a 0x106e315888d1292)) (q (w 0x166427a81f30aad 0x10541308883038e 0x218c01184670922 0xecc1dc8d0d08ca) (w 0xfbc11685790aba 0x106c36a87a90152 0x313c44383bb0fca 0x21fc4e4822d07de))))) (q (q (q (q (w 0x5ac28e41f39016 0xb0c04980e68837 0x1edc0e287f8883f 0xc6c4a58b84886f) (w 0x2aea21fc5b1063e 0x1af447d84418886 0x2c21f830300ce 0xa7614e83ac80cf)) (q (w 0x1102181c42115b5 0x6740a9443f8892 0xf942a58411009a 0x135c5c28367024e) (w 0x10fc5c286550ca2 0x49c1d9834900ce 0x136c1f2404d86ce 0x132033c4070ca2))) (q (q (w 0xbb453a404d845a 0x207c43987f5179e 0x6763d9889b11ba 0x674176c57f1291) (w 0xf2416082bf033b 0x2c0f980171272 0x8c1d980490012 0x672208c04d0772)) (q (w 0x5e00b82bf058a 0x21cc55284670ef1 0x5c4a482ed0af6 0x1f8c1ac81af011a) (w 0x1e9c4368869198e 0x124004800b03e6 0x1341dc80230766 0x71c1ca40178822)))) (q (q (q (w 0x21cc0cec04d11a6 0xecc0d388c70092 0x25242c289ab05da 0x28e403680228823) (w 0x18c686808d016e 0x2e4a036c3ef0906 0x194404683ed0696 0x292430b84650922)) (q (w 0x1b41f2843514d2 0x231c47183ef0012 0x23bc0ce8393034e 0x7cc0d382d70822) (w 0x313c2c280090016 0x1240ec822d07de 0x231c1d988731292 0x2d4500406d85da))) (q (q (w 0xbb4004806d0fea 0x76411683ef189e 0x1eca036c3b30092 0x6763fa88d3170e) (w 0x182419e84d30ca1 0x10fc1f284b30c2e 0xd12208c9490b0a 0x11921a2c4110766)) (q (w 0x10d453484a70152 0x24026851107c6 0xd144a4858507de 0x2784524441185da) (w 0xfbc1168c4f0822 0x2e542aa88d88823 0x24443588981002e 0xb142f087590eae))))))) (q (q (q (q (q (q (w 0x2c0f989490af6 0x71c1dc80230012 0xb5c0ce4017809a 0x71c00b87f509fe) (w 0xecc02483bb0d7a 0xbb41a2804d0822 0x6761dd81c6802f 0x15ec00b834b0de5)) (q (w 0xb14026819d1292 0x8c004800b03e6 0x17fc1a440178772 0x8b43bc86510062) (w 0x10d2220c411121e 0x8b4627845f0886 0x2400b846707de 0x984663444b868a))) (q (q (w 0xaa411981af1436 0x2474225808d0152 0xd2c49c86e91202 0x5c2338c230882) (w 0x2c0f983b3058a 0xfbc1168c4f0012 0x1340ce83b90046 0x5e1a2806d068a)) (q (w 0x22a026c43f14d1 0x2dc13e82e50a72 0x120c29b843508ca 0x3402684911362) (w 0x313c2088017088e 0x25242c383ef045a 0xbb41a283b30012 0x361d9804903b2)))) (q (q (q (w 0x1fca00bc031142d 0x2d242d1404d82ca 0x6e42ad406d8856 0x142c17a408b8c82) (w 0x36424882b10116 0x1ea045c1bb0c82 0x1dc21180811692 0xc5c34640778146)) (q (w 0x6e463084d70d72 0x19045cf81bb01fa 0x2a61d9826a8103 0x2de2878a0d0c11) (w 0x6da0b2c32d04d9 0x30720cec1750142 0x19520ecc0111942 0x202a13ec58b0f46))) (q (q (w 0x20ac38c80150c96 0x1e3c0c7877c802b 0xb961798444831f 0x294a176c16510bd) (w 0x190a177c52705de 0xaf41a642f586d6 0x114c092834c868b 0x6840aa412583de)) (q (w 0x148c20a8af28343 0x55c4bd81ac8823 0x267423744118822 0x4742bf843a8847) (w 0x10fe1f58bfa886b 0x2542220c3b91061 0x2d445f4444795ca 0xb6c667444b8ac2))))) (q (q (q (q (w 0x115e627801a88a7 0x213a0a1c1430035 0xd9222cc783012a 0x98424343658a52) (w 0x11de3e1877d0fa2 0x5640de8a8108dd 0x182c00d41bd8126 0x120e2f3857488f3)) (q (w 0x6a248cb670035 0x10dc446449592de 0xd9629d8364886f 0x142c18b86170591) (w 0xdc4024862b05ba 0x6ec06c87e50372 0x12b400d897d0c82 0x6fc04082b085bb))) (q (q (w 0x6fc37b850b01f2 0x19040dd80d90076 0x47448281d88103 0x6ec2858749094f) (w 0x12ae06c86410942 0xc4e25583131385 0xb7443183b312f9 0x21f2040c3130102)) (q (w 0xb74431431389de 0x12ae5ce886285bb 0x12be3bf81c50ef5 0x12bc0eb81c90f41) (w 0x2261c9808883af 0xb2a257c9cd0035 0xbcc00d42cb8ac2 0xbde17b801a85e7)))) (q (q (q (w 0x6a260c6190035 0x181400d44c38c0e 0x132e304801a898f 0x6a26ac5610035) (w 0x17c42b142ff85fe 0x13762ff801a89b7 0x6a272c6030035 0x185400d44ef8bfa)) (q (w 0x12ce259801a89e3 0x12e225ac4b50035 0x17c425e44b98be2 0x12fe2f884be897b) (w 0x6a25bc4b70035 0xbf400d44f78c2e 0x13fe535801a85fb 0x6a280cb4d0035))) (q (q (w 0x275c00d450595a2 0x146648d801a8a2f 0x6a28ec81d0035 0x20fc00d45279042) (w 0x3ae075801a8a8b 0x6a2a3cad90035 0x94c00d454f8b4a 0x155e5f5801a84a7)) (q (w 0x6a2acc5f10c45 0x272c00d456192b2 0x4b6096801a8ac7 0x2afa2b5c6270035) (w 0x318c00d45838be2 0x164e2c9801a8b17 0x6a2caccbd0035 0x335400d459797fe)))))) (q (q (q (q (q (w 0x168e35e801a8b3b 0x6a098c1310035 0x2c3400d419f833e 0x169e567801a8b4b) (w 0x6a222c4450035 0x2ef400d43838706 0x88e111801a8b5f 0x6a2a0c5f10a81)) (q (w 0x86c00d45b194f6 0x16ce5aa801a8437 0x6a2dac5f1117d 0x17c45c045b796b6) (w 0x16fe635801a8b77 0x6a08cc1190035 0x29c00d45c793aa 0x173e628801a814f))) (q (q (w 0x6a019c0330035 0x19400d406980d2 0x14e029801a80cb 0x6a0bcc1790035) (w 0x17c413745d38ffa 0xee01d801a84df 0x6a07bc0f70035 0x94400d45d59552)) (q (w 0xa36146801a84a3 0x6a02ec05d0035 0xe5c00d42d385a6 0xc162f88304872f) (w 0x6a172c2e50035 0xfd400d40c38186 0x2de05b801a87eb 0x6a1abc3570035)))) (q (q (q (w 0x129c00d444b8896 0x206040801a894f 0x6a2edc9270035 0x24f4439401b8596) (w 0x51620b81448597 0x7a60b0839103d1 0x2c2205dc0bb0bbd 0x73c42545df873a)) (q (w 0x3f607e87828bcb 0x1f022f3cc390f81 0x2f5c42a853f0bca 0x3f442a45e58f4a) (w 0x179442581d503a2 0x14fc5f1885481fb 0x200a2f6c0fd0f82 0x17c60ce815101fe))) (q (q (w 0x193420386651899 0x34c204862b10be 0x17c461f80a100fe 0x2cdc0038051175a) (w 0x48c0cc81508be3 0x54659b85f1081e 0x6dc069807f187d 0x2cdc28681508333)) (q (w 0x1436642884a82a3 0x14fc2f6878302a2 0x6e42f280fd0f82 0x30d4191884881fb) (w 0xef4003882d076e 0x318425084d710b6 0xe741a589c50ab6 0x1e9407c886110a6))))) (q (q (q (q (w 0x3f40df87e1039e 0x21540e887830372 0x5463e0884b03aa 0x6fe1f184d9073d) (w 0x27146308c2d129d 0x3f40e787a501f2 0x21540e887830372 0x5443e0884b03aa)) (q (w 0x68628181a082a3 0x14320ccc1990a19 0x73e0dc814b187e 0x6840e781970331) (w 0x6e4069808700fe 0x23ec0aa419982a2 0x18ac42f41a18372 0x23ec2248067000e))) (q (q (w 0x200a033c1990342 0x1432052c0a1014a 0x5540a88c3f17ce 0x4ba0aac1b90296) (w 0x5540ccc00f0142 0x19c0dc814b0062 0x3fc052873482ab 0x686033815102aa)) (q (w 0x54c42589c51909 0x55407f80a50342 0x19e0a881b900ce 0x34406986c719d9) (w 0x23ec190829c82ab 0x51c1db81731366 0x51c29e8c84828f 0x19c0a880fd0372)))) (q (q (q (w 0xc845e941479096 0x14f40a84173849a 0x29447d80d28343 0x6e40a381a1190a) (w 0x54426284b11096 0x65c2078802828f 0x6e461f814d01fe 0x65e0a8807f028e)) (q (w 0x212c0cb8ae71909 0x14e40a8419782a2 0x26cc14b83ac8343 0x5d406883b7036a) (w 0x6846428c3f0142 0x51c0a880fd0372 0x5d6033813d032e 0x26cc501817301b5))) (q (q (w 0x321407782eb092e 0x5440dc8c3f1006 0x65c4258175027a 0x5ce018819900ce) (w 0xef44d9829702a9 0x125c6428123175a 0x5d40b980d101a6 0x5440dc813d1096)) (q (w 0x2ee2091c19700ce 0xe4c63e83af0bde 0x6740db884902ee 0x2f4c42d8c85076e) (w 0x119c49986c7092e 0x34406982bd049a 0x19c1a580fd10c2 0x534081831d032e)))))))) (q (q (q (q (q (q (q (w 0x5440a381b90246 0xdbc12680da81a3 0x29464282eb092e 0xc740cb806701a2) (w 0x48c0a680ff0206 0x212c0a881470372 0x53c1ed839e80cf 0x29408f80ff01a3)) (q (w 0x854425836f190a 0x34206dc1510372 0x212c64280a5023e 0x2f4c08089b30642) (w 0x3460a881b901b6 0x5440688bad0a19 0x19c064804f008e 0x16ac20b8bd481a3))) (q (q (w 0x27dc2f5885910b6 0x1c6c42c40db853e 0x12e4254885b01d6 0x6fc07d834d089a) (w 0xda418d814f073e 0xd8c42980db17a6 0x213c4d983930a66 0x47c07f882d138e)) (q (w 0x2ac05080ad175a 0x3444258c85014a 0x54407e88610372 0x234027804700a2) (w 0x19c06480cd019e 0x19c0288151179a 0x29657381508143 0xf9414b844901ad)))) (q (q (q (w 0x2dc19384f717a6 0x314c317850f0996 0x47c003807f0a66 0x32145d681b7187e) (w 0x5440dc82711096 0x19c027804700a2 0x30fa027c0a50142 0x2eb40db813b1542)) (q (w 0x19c02381510372 0x294286804f0142 0x21643178518809f 0xef441680970bc6) (w 0xb44233884f000e 0x102424483ff10a6 0x2f34295885b03ca 0xe8c0ed88550442))) (q (q (w 0x54407e88611096 0x16ba027c04f0f06 0x142c2ed40518c5e 0x286175894e80cf) (w 0x1e0a052c1510372 0x13c3d280a51786 0x2d0c20482e6814b 0x29043a88bcd0ede)) (q (w 0x2f5c42a40ab88ce 0x13e02787a5014a 0x282052c1ed1a39 0x23ec1a940a183da) (w 0x20b205bc1e1129e 0x216405582c7077a 0x2184050878301d6 0xd4c035885b0a7e))))) (q (q (q (q (w 0x17444a780b703c2 0x14fc0358a5b04a6 0x2ae0f0894f016e 0xffc0558519085d) (w 0x14ac5e683350812 0x9540f0894f06a6 0x2de0148bcc8157 0xe640b5852b10a5)) (q (w 0x32605587e10726 0x1e0c064853f10c1 0x2dc427884b0142 0xfa050c84910b6) (w 0x15fc33b8c57049a 0x9541a782210a2e 0x1a01fc94f0142 0xdc4055804f0002))) (q (q (w 0x214c29f8861007e 0xa5c17c403f8a56 0x2d12050c5cb0b16 0x18bc15840ab968e) (w 0x3263158230816f 0x3032066c62b0561 0xb142fc40cf8802 0x2ac1f240d199ae)) (q (w 0x13545a885bd0a5a 0x2b8c19281d881af 0x36e16c82d50cee 0x3f65978b970615) (w 0x4061358a45111d 0x28c081c6fb1031 0x4c43dd411f9866 0x28541c9839100f2)))) (q (q (q (w 0x1f7c65887e304c2 0x26b44e183fd0766 0x1f943bf81db0586 0x3cc04681070252) (w 0x3cc05c80230062 0x4a400689c28173 0x2ce44e1412381e6 0x3cc5f084bb09a2)) (q (w 0x119449980b88277 0x10a41dc87ef0136 0x48c09d84b3022a 0x55c5fe413d935a) (w 0x1dfc05c82c3181e 0xee401182610852 0xe443f78b211962 0x4f41f585330f76))) (q (q (w 0x1f8c3f2813b135a 0x2e609181150766 0x12cc05c80a300e5 0x26b409181150276) (w 0x2e41c0803a8173 0x48c4d689c307fa 0x28c499845e8173 0x29f425983e4822b)) (q (w 0x28a400b806309b6 0x2dd200bc0310af2 0x12fc1f1812388ae 0x81401880170976) (w 0x4ee5b580f30af2 0x30cc22f848d1649 0x22c0bf852b023e 0x4f662980090852)))))) (q (q (q (q (q (w 0x1e420a3c0f318a5 0x26c4046855500fa 0x2b9404d846508ce 0x1f63338bdf0046) (w 0x45403e88450e61 0x10245ae407d8852 0x1f42998bdf0136 0x2e409e81070966)) (q (w 0x51c21480f30766 0xecc024862f0276 0x16bc3b1813e80fb 0x12431582b5111a) (w 0x1e1c00e88628277 0x11dc03c84fb0516 0xfac5728a530a66 0xd9c2d185af1622))) (q (q (w 0x1ba427484eb0276 0x8c35589010e2e 0x116c0598071035e 0xf9c254808d0146) (w 0x10a460780490852 0x42461940798a42 0x14cc29583ff080a 0x18bc03c81b90116)) (q (w 0x2e408383b30092 0x1f407980390252 0x4265a089c080f3 0x314a09dca39078d) (w 0xaea03cc0f300f2 0x2f8425d84d11672 0x83c106820b0252 0x3cc03e803900f2)))) (q (q (q (w 0x175429684bc827f 0x83c106820b002a 0x201c3218023183a 0x73437783b30772) (w 0x53610281f31032 0x534041858514a5 0x4a403c8b6b027e 0x3cc05c807d0072)) (q (w 0x82c106820f0576 0x3cc03e803900f2 0x1f608082a080f3 0x4bc01c8037002d) (w 0x48a00bc07901e6 0xc401c80370012 0xf8c25f8079025e 0x5e07980170976))) (q (q (w 0x147c62940378776 0x2e631f885e8107 0x303c080c0f30105 0xc405887008247) (w 0xdc00b80f30246 0x6cc08084648063 0x1c02080c031002e 0xc40c281010072)) (q (w 0x51c01b801701e6 0x13c31982b0802f 0xde5be818a8063 0x20ec398841f110d) (w 0x72c46d881b1132 0x1b0c19c821e8073 0x9407282370cea 0x6bc0d680c703ee))))) (q (q (q (q (w 0x1b4435886930556 0x9616385550e62 0x17c36786910189 0xb1c131895d0652) (w 0x31668486ce80bf 0x18fc49c83310009 0x1bc43ab85e110f6 0x34241eb83d307aa)) (q (w 0xb1c01280c50556 0x96046805f000b 0x24e41d983331099 0x1664130886510f6) (w 0x28c433f86e9035e 0xf3436586cf123a 0x18cc449405f87a2 0x31e1d9884d018b))) (q (q (w 0x17e02f895110ca 0x39626a8b7d07e9 0x3ce1e783cd0835 0x225a080c4f707c9) (w 0x7240e6878905d6 0x6e443d87e70102 0x4a611384568247 0x2742097c4d505e9)) (q (w 0x1f1c47c847103aa 0xf2c2948535112e 0x18ac44f413f879a 0xf942128ada828f) (w 0x1b9c1168b650766 0x31442684d50436 0xa042d38146829b 0x2d940a68225085a)))) (q (q (q (w 0x213426a8a530a4a 0x2a220a3c893018a 0x2284054889b1a32 0x294c294852b16e6) (w 0x213443d83d1079a 0xee40a38899018a 0x802054c0c5109a 0x109c2d7821b06d6)) (q (w 0x51e062884d09aa 0x24445b183bb0245 0xf341c98a890e8a 0x314426887b07a2) (w 0x14b4039414d9136 0x17c04680930f12 0x1f9c0918833058a 0x53445083bb0772))) (q (q (w 0xecc43281471132 0x213443d8891001a 0x226c315889f018a 0x4fc450405f9126) (w 0x28c443d83d11512 0x2a444b88f90e12 0x174a091c3cb079a 0x2d941f2813f8966)) (q (w 0x109421686e7045a 0x86c55985a70502 0x17c091889909aa 0x2134449862b113e) (w 0x213202fc89b018a 0x224a091c0c50776 0x39422541478c56 0x13ac2a9414d8a8a))))))) (q (q (q (q (q (q (w 0x225c43d81cd02a3 0x16643a189810152 0x22641d9886504c2 0x20cc1e8805f029a) (w 0x48c3f383cd0772 0x51c44f80c5109a 0x304441c84a68153 0x334444880a90a0a)) (q (w 0x9842cc87430e1a 0x20cc432814d1132 0x51c44f83b90766 0xf2c02f81230fce) (w 0x31442683d1079a 0x28bc4f484f280bf 0x2a626a8aa3033e 0x854179856103b9))) (q (q (w 0x3141dc884c8247 0x5561dd87e6828f 0x16643a1872101e6 0x21941e883cd04c2) (w 0x213402f8895018e 0xbf42934173818a 0x10ac21086e707ca 0x169c5108ab30502)) (q (w 0x20cc0b9889909aa 0x18ac44f800d028e 0x2244062884d1126 0x33441dc8832828f) (w 0x2254079871f0e16 0x51c063886500be 0x31442683cd0796 0x17e062884d02aa)))) (q (q (q (w 0x17e02f862f1125 0x1ec2062c3910329 0xd2c1b381c70f02 0x13dc1d840c78fde) (w 0x170421887791362 0x1d9c14084af1652 0x11e42cb831f070a 0x2428c824b098e)) (q (w 0x8b426a80350016 0x135428e40f388ae 0x3cc0aac4bb028f 0x12d42e940f38016) (w 0x26c409b83b102e7 0x92c0ff843108c6 0x3c0aa859682eb 0xae42d78b2902ea))) (q (q (w 0x146422b83b5056e 0x55607984d51806 0x115c26a834308f1 0x13541a1852682ef) (w 0x5dc25d815508ae 0x2a9a0bbc00f02aa 0x14fc3ef815b02fa 0x12a44d383bb0372)) (q (w 0x85423c808d025a 0x9dc17e843102ea 0xf7c1d981ff15b6 0x92c26a89ed0b1a) (w 0x55411480f30a32 0x11e20bac17708ae 0x161416983430eaa 0x4b20bec24b09aa))))) (q (q (q (q (w 0xd1c1a180a90246 0x13540be8175026e 0x5dc0aa851908ae 0x149c17e81fe8247) (w 0x152405289dc825b 0x26c42a383bb0cc2 0x16bc594843107ea 0x5dc0968123095e)) (q (w 0x115c07981550452 0x171428040a589aa 0x89419f87110532 0x2ca41f28b65095e) (w 0x2e3c28040f389aa 0x12ec07985970cc2 0x10c42a3800f088a 0x12bc1f283eb0806))) (q (q (w 0x135459483f50b5e 0x3ce26a851d014a 0x135428e86610a8d 0x12441f58ac28247) (w 0x48c29b80eb025b 0x4b40524123814a 0x3ae26a851d01d6 0x9da096c147159a)) (q (w 0x2ddc22283b3001e 0x151c12282af0e22 0x2d94201825318ae 0x48c05284d507be) (w 0x3cc07582950b36 0x122052c12d028e 0x3ce44680eb8c56 0xf92091c1cd111d)))) (q (q (q (w 0x2a040d5412d884a 0x1e1c0e187e4826f 0x14420a3c1d70f52 0x5ac09b415589ee) (w 0x76c423883a82eb 0x5f609888ee82ef 0x1d7a0c5c70f1761 0x293c2cc41959266)) (q (w 0x4d41998136832f 0x55c31880c3149e 0xb2c3e988730fea 0x60c44483a7030e) (w 0x119412d413782f6 0x11bc2b88415011a 0x1d0433f83490b32 0x4d437086e30696))) (q (q (w 0x238c527855d06f2 0x3bc0ab80c30b6e 0x1f4c43987f501ea 0x22241d381870596) (w 0x4dc42d817b0306 0x24aa077c1490046 0x8a077c0ef0772 0xe4c0c689e3149e)) (q (w 0xf9447783eb0b0a 0x10cc26b860d09e2 0x148c265893f09aa 0x12dc17e821b14e6) (w 0x222443980ef001e 0x3d6494885b0292 0x278c39e81970045 0x19741f585850eda)))))) (q (q (q (q (q (w 0x148c5028533082a 0x238c306855d001e 0x23bc1c9821b09aa 0x12dc17e84cb09e2) (w 0x21cc44480ef127e 0xf1411d830681df 0x4de4888681078e 0x30dc0a480ef1255)) (q (w 0x24aa077c1a701ea 0xeec42d40f58766 0x1fd40c3c9290307 0x238a077c0f501de) (w 0x6da07ac8ab18be 0x2c8a0c6c1e3015a 0x22ec1c9835d021e 0x14fc19a88ef11da))) (q (q (w 0xb5c4398889038a 0x1fd4494885b0766 0x24fa0cbc0ef030e 0x119c07a419985d6) (w 0x231c49f8353014a 0x25462586ad0e16 0xecc16b81990f2e 0x1fd407781971156)) (q (w 0x24a442d8889030e 0x65e08788ba81eb 0x15a07ac0f50f65 0x52c1a48ae70a12) (w 0x3fc17e800b029e 0xd9c49f400b8242 0x24a442d80f50016 0xe4c0cb8b228017)))) (q (q (q (w 0x23ba02bc1870fea 0x21cc16b80570a7e 0x61c3fa80ef0766 0x22240f587b30372) (w 0x90202bc34b0016 0x23bc1da887305ae 0x330457480230a7e 0x1fd4077805710b6)) (q (w 0x22240f587b3030e 0xd2c00581ed0f2e 0x28e4049811280af 0x23b41ae83b90046) (w 0x1fd416b87970f66 0x5f207ac0ef030e 0x4e455741138726 0x21cc16b80f50226))) (q (q (w 0x6e40c387f501de 0x7b43cb888903d6 0x3d61d980570016 0x1ecc1a88ae90c01) (w 0x33040f687971112 0x2c0f580f510b6 0x29da0a5c1870fea 0x21cc16b810d0226)) (q (w 0x15c07a885b0296 0x2c0f587b31112 0x5240c387f501de 0x15e285893e8017) (w 0x24fc020835711dd 0x3bc463808100ae 0x22ec00587d3030e 0x2a3c3e940578292))))) (q (q (q (q (w 0x238c0c3800b0fea 0x3bc4638149014a 0x11ec42d40f59156 0x1c8c35885b917e2) (w 0x1fd43e988c701ea 0x2c53087b301de 0x3d602b88ab030e 0x198c089c9a506c9)) (q (w 0x2224334885b021a 0x157c062410d814a 0x9744cd835906aa 0x43c10b86a91646) (w 0x21cc16588bb0256 0x238c086832d0766 0x298444480f5014a 0x237406e80570f66))) (q (q (w 0x1fd400586690fa6 0x2e0a480ef030e 0x15e2b1856f0b29 0xecc439857d1175) (w 0x61c3fa80ef118e 0x2e444800b11a6 0x24aa02bc0570691 0x17c33a400b8016)) (q (w 0x37602f86f8818b 0xc52077c05f0cdd 0x17c10340f580be 0x7e02f801e821b) (w 0x62073c05f01cd 0x17c12f401980be 0x52602f82e28257 0x56a02fc05f083d)))) (q (q (q (w 0x69c045414b834e 0x4d42b68b3e8117 0x293c26b851d09a6 0x1e5c2d7807308ca) (w 0x1f4c1658139127e 0x1d40bf806f074e 0x2224214852302ae 0xeec3fa83b310e6)) (q (w 0x220c0498004826b 0x4e2002c7870fca 0x270c15a89c102b2 0x56e011814f8dee) (w 0x218c3e282610379 0x56c3c388870fca 0xfac299808100fa 0xecc2d78bf51622))) (q (q (w 0x20e45a4863d0776 0x8c29184b30cce 0x56e2148c0f0166 0x28c3c3847f0009) (w 0x16c4418441181e 0x56c44484290776 0x18ac014888c800b 0x16e1d9804914a6)) (q (w 0x14cc03f840501a5 0x20409e811f1266 0x16c00281b91866 0xeec00780090fca) (w 0x1621485230966 0x71c08f893312d1 0x204299852b0e72 0x16e00780090372))))))))) (q (q (q (q (q (q (q (q (w 0xdcc06a829104f1 0x45403f840500f6 0x10a40518933032a 0x3562148c0e80f7) (w 0xfac22e846704d1 0x21b413f88d8822b 0x8c1d9811515de 0x23405982531472)) (q (w 0xecc29a807b01aa 0x12cc002805b02b6 0xf7c1dd84290a46 0x1b2414187d680f7) (w 0x2144c4893d0722 0x29f42e381050432 0x117447d84090816 0x2cc0118a3907d6))) (q (q (w 0x7d41d9800f011a 0x1ec2a580d50146 0x16c0ad807907be 0x10a429184b3000a) (w 0xe446840798776 0x247430882330f2a 0x28543748a4f15aa 0x2340518a390276)) (q (w 0x11340368c0f0046 0x14cc1f283b900fa 0xecc03c8931164a 0x12cc002805b02b6) (w 0x161dd84290a46 0x2cc01cc3eb0135 0x144d88a5301aa 0xeec21485230966)))) (q (q (q (w 0x1bc21488fc800b 0x1844438405b800a 0x1b6431887310f2 0x1ba42aa8b631105) (w 0xddc37186dd1302 0x2040ab813500da 0x16bc498807d14a6 0x119c03a83b90046)) (q (w 0xf9426b84cb05d2 0x10a403784610892 0xeec1d9817f00b6 0x221a03cc0050a42) (w 0x1ee3f987950272 0x1e4571862b1591 0xf9426b84cb05d2 0x118402488fb0892))) (q (q (w 0x20402d893114a6 0x140bf806f0a42 0x1621483b30776 0x16e619835b01b1) (w 0x220c3c881390fdd 0x16d41af800480f3 0xb3c06c4005800a 0x5e2042c1b90c82)) (q (w 0x18bc04dc4b311f6 0x2dfc42d4105800e 0x4564be803d12fe 0x24cc09ac0070c66) (w 0x11842338bdf020a 0x21421480b3000a 0x2160c4817f030a 0x21441c83050135))))) (q (q (q (q (w 0x2cc23088fd17be 0x2cc47e89310852 0x14003894d0852 0x1d4214800700a2) (w 0x10a40598c0f000a 0x3c004811e80a3 0x36429580d50162 0x2606a80b10146)) (q (w 0x14452989a30071 0x9201cc0d50162 0x74424402588fe 0x9442d401d8f06) (w 0x2164226894f1582 0x18cc1f288550f06 0x8c019845b07d6 0x2406a80a300a2))) (q (q (w 0x9bc00280070072 0x10a429184cf001e 0x1406a80b11372 0x354038826f0b5e) (w 0x72004c429001e 0x1cc41c89b11262 0x8c4a786330136 0x6140c4817f00a2)) (q (w 0x1c230846511fa 0x24214800500de 0x1600280070c5e 0x2646c81230ff5) (w 0x760d88ab51051 0x219c3f183750f4d 0x31fc60a804c804b 0x234c57387b28067)))) (q (q (q (w 0xe9c1f681cd038a 0x221a01cc8890fea 0x13542cb404d949a 0x218c0e687e280a3) (w 0x1c6650828080df 0x2dbc18683fb0485 0x1ba439383c70792 0x21616f851a80eb)) (q (w 0x2a74104828912e1 0x1dbc48086e90622 0x2dda04dc1af0d52 0x11d44c740b189aa) (w 0x1be037886c8167 0x3560dd80f901b1 0x8a082c3bd0045 0xe54000411f815e))) (q (q (w 0x4e655685c68247 0x2444358869b0031 0xa8c549873102ce 0x4ee1c783c68033) (w 0x7209ec4d504b1 0x760d381a909c6 0x402091c1a70245 0x134c28241018842)) (q (w 0x1b0a0b3c1c102b7 0x246446140c5818a 0x5f45e488d882fb 0x5fe2bf845282fb) (w 0x232a0c2c3951189 0x18ac4a08877072a 0x5ec5b641878092 0x5ee25b82fd0242)))))) (q (q (q (q (q (w 0x240435887270315 0x1e0c2398c95012a 0x139c4c540958c66 0x1164239818989c2) (w 0x25208dc11b0f06 0x18cc42784590312 0x69c3208186832b 0x22604488f4832f)) (q (w 0x2442ac821305c1 0x16f42c1892d18f6 0xf1c0608c9c8123 0x2441c583a90756) (w 0x1d8c0a289bc8123 0x8c43b816b11ce 0x30404880888183 0x266c4e98a310dd2))) (q (q (w 0x27410e86a91202 0x8c443b83b90046 0x18a40d185bb1196 0x253a044c197034e) (w 0x3ac47340918772 0x4f44e080c18ad2 0x8c0b2808908a2 0x17447a413d8122)) (q (w 0x27044a080eb111a 0x244011813d013a 0x324158405d8112 0x17655381a700ba) (w 0x270404880c10045 0x1742a080a502ca 0x14fc5d98bcc8113 0x16c04084a10ab6)))) (q (q (q (w 0x150405280890372 0x176553805d034e 0xa4c1f44089850e 0xee405484d50916) (w 0x2a61278a688123 0x28da060c365030d 0x24406040c9824a 0x61a048c5410112)) (q (w 0x253c0448091091e 0xb942d880708123 0x1c626a800f0856 0xf941f585810a31) (w 0x1c42d982fd0a4e 0x1354551890f16fa 0x5d4064894080e3 0xad44da83930afa))) (q (q (w 0x24d44a182610ec2 0x270402483b90046 0x1504048808900e2 0xc4a044caa7129e) (w 0x69c04c8b3b0442 0x2504110823e8123 0x124c0dc81cd00e2 0x15040d3805b0116)) (q (w 0x250c02e80890122 0x1764a780890562 0x1c623880750bc1 0x2ec12b85a9095d) (w 0x24e41c7838d0536 0x27cc36686e916c6 0xb1419686ad1202 0x2261ca804880eb))))) (q (q (q (q (w 0x24607589c111ae 0xe4447a853f0fad 0xee43b140998726 0x2d8c37486dd06f2) (w 0x3ac0b580990183 0x244052893f1382 0x253c553854100ba 0x2b9c21b405d81e6)) (q (w 0xac43158941056a 0x7240e681a70102 0x2502048c05d0a82 0x2444a14099839a) (w 0x155202ec05d0562 0x1d3c038409188d2 0x1054387896080e3 0x32616283c301ce))) (q (q (w 0x201443781a714be 0x1fc017412588e2 0x10b4515879b0826 0x26242d982bd0586) (w 0x146421d8219045a 0x13fc1f2858116ca 0x1354551821b16a2 0xe4c04e813301ae)) (q (w 0x35c1dc88f50046 0x17402489c10c56 0x322017c94f0a82 0x238441388ed08e2) (w 0xee401180eb013a 0xbe017854109aa 0x1c6374813b00e1 0xa1c4a0802f129d)))) (q (q (q (w 0x12dc0618a34805f 0x16bc17a822b0402 0x109c002854109aa 0xbe079805d005e) (w 0x315c10c82bd1311 0x14ac2c08b6500fa 0x135404e8a530a4a 0xee4011828701ae)) (q (w 0x1fe02e802f0a82 0x149459380830a01 0x86c03f852909aa 0x150426a805d005e) (w 0x20e26a84fe80ff 0x2e9a03fc07f129d 0x1fc2138a531346 0xbe079805d005e))) (q (q (w 0x123422e407f8132 0x14ac06a409987d6 0xbc02e81a700fe 0x1fc066888c80ff) (w 0x31410f402f805e 0x5641c880c080ff 0x247415440c190ee 0x1d8c04e82c500e2)) (q (w 0x22bc43b88d711da 0x422061c023104e 0x5641c8846f133a 0x14d43eb40c590ee) (w 0xee4011809d018a 0x160429940c9915e 0x322423385a90bd2 0x4dc39887450316))))))) (q (q (q (q (q (q (w 0x28543eb82bd057e 0x8c3b1809d018a 0x32447a83930772 0x239c46b887711c2) (w 0x157402488af065a 0xbc2a081a70462 0x2ac49840c980ba 0x2a8c2d282bb0b96)) (q (w 0x4ac06e809a8157 0x26e2a984e109da 0x1cc40c5809108da 0x285415f82c1026e) (w 0xe4c0118763013a 0x238405588f50772 0x22bc1968877104e 0x1742a080490192))) (q (q (w 0xbc46b81a70462 0x2ac1dc80c28157 0x2ae01781a70462 0x124c2308741182d) (w 0x4240a7808d0dc2 0x1f5c0ac8391018a 0x8c4738877034e 0xee429a80c38ec6)) (q (w 0xee406140c98aba 0x23439f8a128187 0x105423182190b32 0x160421f848b0aee) (w 0x30c29980cd87d6 0x1d8c2ae88e710ee 0xbc02e83b90046 0x86c48787248187)))) (q (q (q (w 0x14d447a40d5800a 0x1f5c1dc80230c96 0x35406188ed0182 0x8c42a0805d0156) (w 0xbc4738877034e 0x108c4fd40ab85da 0x5641dc80230492 0x2aa061c1a70f9e)) (q (w 0x5ec08140ab81d6 0xfac245802c81af 0x2ae05580f2805b 0x3761df87531261) (w 0x1f5a075cb7314a5 0x18ac04e80c50a56 0xee40118049050e 0x3cc02e80ab005e))) (q (q (w 0x15042958080818b 0x69c02e80ab018a 0x18ac06480d4818b 0x3142a0802f0092) (w 0x17401780eb00ba 0x32602489430156 0x18ac49f80c10ded 0x2ac017852b0092)) (q (w 0x1244a180c900ba 0xbc295808a805f 0x253c055805d018a 0x1760578072805f) (w 0x6b2055c2d102ed 0x2ad439740af8292 0x30646c88b10f3a 0x2a2c33b80db140d))))) (q (q (q (q (w 0x15fc21d8435172e 0x27bc15982e0818b 0x32ea064c11d1516 0x2140ec82db1736) (w 0x10ec2bf811d1516 0x170400840d58afe 0xdc1fa8afd15a6 0x15fc00d84d50b9e)) (q (w 0x3240678284806f 0x2b5c064c57f0b8e 0x129a067c57f09e2 0xdc58840db84fa) (w 0x130413340eb819e 0x13741a483be81e7 0x3ae075802e8213 0xd2c15e89850791))) (q (q (w 0xd040ca412b8cee 0x4ac0c984a314fa 0x119c0b886770092 0xd7c01b81a701d6) (w 0x12c438412b805e 0x2e543c2886b10ce 0x1cc40c98911057a 0x2ecc060891f07ca)) (q (w 0x1140b8812b09d6 0x69c06780eb08ce 0x116017835f006e 0xb6c0ec8069077d) (w 0x69c08e8a8b010a 0x12e022802f06be 0x12c042c15b0d8d 0x116017835f008a)))) (q (q (q (w 0x39a025c61f07c9 0x219a060c6d103f2 0x306404480eb855a 0x15a403a88d08257) (w 0x229c46188d3043a 0xcb44368817119e 0x304398855480eb 0x21bc4398a5f058a)) (q (w 0x2244634133834e 0x24040c4858e8277 0x20544528071013a 0x4ec1628049072a) (w 0x8c03a812b0266 0x122038c6370772 0x19ea03ac8550c66 0x1c403a89a10112))) (q (q (w 0x116017804506be 0xbc1dc835f0299 0x3f406a80c480e3 0x1d6038802f09b6) (w 0x13c40508a9f03b1 0x13bc57140c580d2 0x119c21d88fb0822 0x31406ac57f150e)) (q (w 0x1d41dc802314be 0x219c01781a700e2 0x11ac073875880e3 0x4945574075858a) (w 0x30207ec86709aa 0x8c3988a5f058a 0x4e427583b916de 0x496433886f034e)))))) (q (q (q (q (q (w 0xee40118a5f00e9 0x3f4438812510f2 0x1c443980eb06be 0xbc0d3886f100a) (w 0x2bc3e94071808a 0x69c29a8075986e 0x58a057c8dd103e 0x3ae2998c6d00fa)) (q (w 0x207c0d3853300e9 0xee42a2407591ba 0xf94259817881fb 0x144c116845716ca) (w 0x10b41fa813901fa 0x86c2d38281084a 0x35207ec4d51566 0x3141dc8023013a))) (q (q (w 0x3b405740d581fa 0x27449885850b2a 0x2be01783b90046 0x8c04e80eb00e9) (w 0xbc06a80af0772 0x1d6022807106be 0x4dc39880910135 0xe4c50a82c1057e)) (q (w 0x207c46e88ef149e 0x6244914091813a 0x8c04e809108e2 0x2bc03a83f30772) (w 0xcb401780fd01aa 0x114038835f0092 0x3145d788b080eb 0x14d41b089928123)))) (q (q (q (w 0xee42758023058a 0x1dbc49d409b8272 0x22c41c98b630dd6 0x1d404888ab0136) (w 0xbc038835f01fa 0x10e42994071808a 0x285430d82bd0f22 0xe4c061824904c2)) (q (w 0x3141dc88d90046 0x3f446888a7034e 0x31c556859480eb 0xee40118249058a) (w 0xe4c62d8b628123 0x234c024809111b2 0x69c07e88d100ea 0xbc038835f10da))) (q (q (w 0x3740674071808a 0x24608d809480eb 0xb6c3a9856b00c9 0x24442740958afe) (w 0xefc03a80950c66 0xd7c0228071034e 0x32a03ac049005e 0x14c41cb87c10696)) (q (w 0x2dbc39889110a6a 0xf2048c13909d6 0xe4c26a803d991a 0x212442d809110c2) (w 0x2c643944095909e 0x216c1468c6d0c1a 0xf442488610726 0x216c04888610726))))) (q (q (q (q (w 0x18cc04a884f1092 0x1c4022804900ea 0x4201ec02f06be 0x13dc57b4011844e) (w 0x27c077868a808b 0x16f45a38a6c80eb 0x2e42048c33b1262 0x46204ac7c102c2)) (q (w 0x7f204dc5630992 0x27e03582ef18ce 0x8c5198c2f0465 0x30e152827a815f) (w 0x8a063c2a5077d 0xa942a240cb8b42 0x3761528ada819f 0x32ea075c2a51805))) (q (q (w 0xa9464940ed854a 0x46e111802281df 0x27e2092c2a50465 0x9cc011412b854a) (w 0x4de152832e8267 0x120a09dc2a50605 0x8ac011413d854a 0x526152814c828b)) (q (w 0x2c20a6c17f0045 0xa9408440b1854a 0x4be152812e8213 0x2ba011c05d0045) (w 0x12c328405d854a 0x2ecc016404b8b0a 0x2be27a8006805b 0x53e29f80b70101)))) (q (q (q (w 0x2c9a0adc8fb0479 0x6e419a4163884e 0x2e14025865482e3 0x161c5c18ad28097) (w 0x5de0b882dc82eb 0x4062a7810105a5 0x5cc2df80cb07c9 0x46c0a281330a26)) (q (w 0x32e26a8a2102c6 0x3c0b9813b07c9 0x3be2eb80ee8267 0xc0425d821507c6) (w 0x32c0998051088a 0x13541c181631442 0x4ee2168b2680a3 0x1614058821101dd))) (q (q (w 0x4ec06e842507ca 0x20e26a83830106 0x2ee2d5839b0175 0x335c378898118d9) (w 0xe2c31a858a81bb 0x164422a40dd81ba 0x23c1e0809708ea 0x1fd406e87e8811f)) (q (w 0x1ca04bc7e50fde 0x296c25240ef8a5e 0x114164413b880e 0x50c1cb41458a16) (w 0x158c04d83190636 0x91c02580128137 0x4dc076813d0b92 0xa12009c57f0aea)))))))) (q (q (q (q (q (q (w 0x78403540ed87be 0x8140ff8c1c826f 0x5ce01789c2827b 0xe0c0654179820a) (w 0x14b45fa892e8197 0xe54429417b8272 0x2154424804902f6 0x1a742ca417f82ca)) (q (w 0xb44055834b0b46 0x212c0bf811f0f06 0x5e41af885510b6 0x14cc3e040ab82ca) (w 0x12cc26582e9003e 0x215c40083e109ee 0x1e0c23f8114803f 0x8a08ac16510b6))) (q (q (w 0x1240918853003e 0x21240558861022a 0x5e41af80cb10aa 0x4143f0401f82ca) (w 0x7e0b2801f0047 0x2ae43c800110d5 0x13a00fcaaf003d 0x7c0b280cb955e)) (q (w 0x45601489aa803f 0x21840208a5310a5 0xbc0148049022a 0x7c01f87c10fc2) (w 0x5a200fc10502ca 0x7a08fc1af128a 0x7e0b280cb155e 0x135408d8a210201)))) (q (q (q (w 0xbc011410184aa 0x62011c1650202 0x119c1a587a50222 0x165427580ed170a) (w 0x212c228810b0192 0xd7c42b88011092 0x1240a685d9093e 0x7c0b287e1005e)) (q (w 0x4065d788608033 0x2124425801f0032 0x660b287e1005e 0x215424780c91621) (w 0x1f84017814d0032 0xd7c0118165003e 0x11bc3cf4019820a 0x32c5578018803f))) (q (q (w 0x2b4223401982ca 0x3a40b94023811a 0x2b61dd804e805f 0x143c08b40c982ca) (w 0x31e063801881d3 0x536463857d0091 0xa0421582030889 0x2acc51085a70266)) (q (w 0x641af84d5025e 0x4be01780c7001a 0x24c3c382650f89 0x5a60b8830e8267) (w 0x3d42a9417782ee 0x3d6393876d083a 0x33bc39e876d1685 0x1254265888f0c1a))))) (q (q (q (q (w 0xbf410d84b70aba 0x5e600680051016 0x12b40bc80891101 0x218c44488871106) (w 0x6409780c7005e 0x2ee18680ba8113 0x1e120bcc7771685 0x30402f808d00e6)) (q (w 0x21e430684f702f2 0xbf425b84950996 0xbc0068005100e 0x21bc4028019058a) (w 0xd2457685c682f3 0xf9403185710ada 0x125400b856312c6 0xd9c66389ea80c7))) (q (q (w 0x15c046817f8696 0x125400b84b500c6 0xbc006880705fa 0x31c044812f06be) (w 0x1cc40a885a2830f 0xbc00c80e702fe 0x39e4378805018e 0x125419e815b0b45)) (q (w 0x3c073808d18a6 0x31c044802f030e 0x122073c86d06be 0x21c40bc80e70156) (w 0xb141af812f018e 0x1252073c0190112 0x130a0a8c2fd096e 0x140a882050406)))) (q (q (q (w 0x11720a8c4f1001a 0xe5c22188fb0ada 0x125419e85a30b2a 0xd7c0a88c530232) (w 0x47a0adc02f018e 0xd9c04689391206 0x12d402b80630696 0xbf40248495002e)) (q (w 0x640a8815b001e 0x224097802f018e 0x2e520adc0e706be 0x5e64748393089e) (w 0x55c07d80ff0f71 0x41c087807d0726 0x3ee02c8a1512ba 0x24c039864b0f39))) (q (q (w 0x5e413080fb011a 0x124265860d09ee 0x1400a82fd096e 0x64162802f001a) (w 0x1ce3258ab4802b 0x24cc231807717e5 0x24e0c288d080ef 0x2f2407dc3951199)) (q (w 0x24c130817d00e6 0x39c0ad80150092 0x6409780c7058a 0x53200ac35f0112) (w 0x1c62039c873000a 0x5446980730016 0xbc063800d0112 0x15b447d80a88017)))))) (q (q (q (q (q (w 0x125419e85a30b2a 0x49200ac1510232 0xd2c04689391212 0xbf425a805700c6) (w 0x5400b8c53001e 0xb143fd89ad02a2 0x1f943fa87f30c96 0x31c017800b0fc6)) (q (w 0x1f42005c019025e 0xbc00c8a1b04ca 0x294a02bc00b025e 0x1ce01780638052) (w 0x12409781130155 0x4ca044c00b00e6 0x223c44081fb0082 0x44c00c8165110e))) (q (q (w 0x1cc0178049025e 0x2ae044800b06be 0x1d8403e82650f39 0x233456a88e917fa) (w 0x39e0178019156a 0x4bc462804100ad 0x184400580730092 0xe4c5ca86e91202)) (q (w 0x1cc097811301ce 0x2ac16280890016 0x9943e940578032 0x23bc5e480411476) (w 0x15c52782d7118e 0x12403980890156 0x64097802f0226 0x319466d40578016)))) (q (q (q (w 0x8e41fc8021043e 0x3443b88a15121a 0x44c3fd8c150726 0x1fd43f982c504c2) (w 0x2c02b87e30fca 0x4bc017863702ca 0x15e05b800b8032 0x35a039c3670261)) (q (w 0x2a2044c1c7000a 0x338c49985b70ae2 0x48407f89570692 0x6e4097810305fa) (w 0x71c03983671866 0xbc006800b0112 0x11403b40a9818e 0xd9c61980a90146))) (q (q (w 0x31c017800b038e 0x9842d582fa80ef 0x1dc1c580550147 0x240448bab02d6) (w 0x1bc5d4805700e6 0xbc0068019038e 0x31c005808b025e 0x2c017808b02e2)) (q (w 0xa9c010807480ab 0x5bc0b686d1024a 0xe2c51e80a30eee 0x2eac03980770012) (w 0x30cc05e80570112 0x3422881c70c82 0x1f6c005802f018e 0x9843f287f5058a))))) (w 0x1f8c00c812f0fe6 0x1543f2816900aa 0x5c02f0016 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5829734127279257632800),(1,282280554095039643588122443815),(2,14698537099),(3,1491030),(4,1135030262003892257),(5,131955288391838),(6,136903090692231),(8,98967590592647),(9,9335174030110567612463),(10,76473745623131778075517042),(11,14161666199),(12,13893058606),(13,136904969724018),(14,343043510197258061072239566208631807664142),(15,708148856186278416160097763342),(17,747788326915214761268322197551),(18,5801279234161443785724697627803695),(19,1085468126852882577),(20,136904298848457),(21,75262421492581690646593590),(22,9298244509316563935414),(23,2031802),(24,1490977),(25,326709956585003488761982289980815722135566),(26,15167774855),(27,9187564045424800678002),(28,131951999451169),(29,1080987616231178270),(30,67707446794700463486009375),(31,123707273224246),(32,5829734127279257419805),(33,157786428866592),(34,1121513417552896114),(36,1523798),(37,1139547608614109337),(38,1053944571681431595),(39,12214255649),(40,75264487766625771079516274),(41,1121528813467312242),(44,14508844018487257410486286),(45,1085454381278830623),(46,6125881982251422794334598297149470),(47,1072086299564918101250582765585),(48,896306371543924372040243961903),(49,136904298946767),(50,623997044324487255123463118962),(51,1121520014421336178),(52,1121528810648805490),(53,1121528813467205789),(54,623994323982922465315643580448),(55,1008908581716049953),(56,67707446794747742486003743),(57,9335173998220099657842),(60,554644895482819812788290191386),(61,579403696268572454282546380826),(62,138550948626493),(63,16321974479982468995825670),(64,86871888511009),(65,616566683784252359878925762607),(66,1121528812393341042),(71,7464753769368126177029977337618449),(72,1139543212648259791),(73,579423646274714233417154953247),(74,5111761502067953694276869509529647),(75,42041886280968200050169602117076254750),(76,113813011112081),(77,9335174021861546049650),(79,76171514199761561356320798),(80,9335174030110097776754),(82,129207717544050),(83,75262532168530987465097330),(86,10670751777),(87,100062068416537),(88,8671014649823872565295),(89,2292177231887023076820097089806350),(91,942113),(92,5030488226035647576346263380418592),(93,61147023404446352143169496717835239458),(95,500937519657846371587328445181204653269039),(96,1072086299564922611997035716622),(97,1053936882281431087),(98,9335174030110097858674),(99,113811937214622),(100,1302561),(101,3624255521),(102,596749668262791406232566882346),(103,9187564045424665706543),(106,41377109971799990235431674513931370527),(108,86871888756769),(109,1121528812863619186),(110,5132066158321991996705743103713312),(111,136902688039065),(112,1121528814138826959),(114,1085496717376872562),(116,5132066196407619827509399288963218),(117,1017922379651792943),(118,132506722181325),(119,986402128384893070),(121,1121523862712033394),(122,68457777381263691897149944318323654688),(123,1139547605325471858),(124,123709756219537),(125,623987670832230083115719327775),(126,1121525514529857650),(128,5111783787104280749720747083481120),(130,1302574),(132,4969752433894334578095672135663663),(133,1139547611097399374),(134,18943669318712983088976300106284654626),(136,100066162573335),(138,139104932864207),(139,9335174029561348718773),(141,1121525511173849134),(142,136905372598445),(143,708167594536608558545346224142),(145,4612122917624860639263),(148,1058454775425720434),(149,76171514199766513588027439),(150,1058466323184050376),(154,623994323982922532391624507424),(155,1121528813467197597),(156,1139547609621004402),(157,5050914270538170206223134920802448),(158,1121528808165425286),(159,1121520566727778418),(160,1139535512979595432),(161,1139547608681250930),(162,75263934134594138058924146),(163,86871620321313),(164,9187564045424867033135),(165,981886983817388059),(167,139103321702433),(170,75264672184532410771374194),(177,9298240006267967594703),(178,55),(179,1121528809977421938),(185,16644522142),(186,136904365949097),(187,9187491972435452084257),(189,9335174018014664310898),(193,131952066560054),(198,7637668203529170501777),(199,539789010548616072404778049552),(201,136905372573872),(205,123159866572952),(210,343043510197258061073494111458073199894560),(221,86871888822305),(227,123155906756641),(233,1121528814138679501),(236,1121528810447405224),(244,240187873635531824351873859613),(267,26296350451642499535708185),(270,86441553765684210439553055),(279,309519165923708233881460408337),(296,1139547609419292786),(298,1491059),(301,8855364983772758269967),(310,1490999),(314,1058470170803527819),(320,1058470170803470504),(322,132506722181320),(325,96718677764131256539545629),(327,1080977166776803392),(332,1121523865665241272),(356,1013428677642551441),(357,1080966175620202557),(358,5111761502069281994995005567393822),(361,9187537018878160076914),(373,1121520013012082833),(376,14206428078128464511811598),(379,102816485367922),(382,100617327632498),(383,842271545871089778),(384,837769598330101906),(388,5801279234161443803774831741747232),(395,1121530462734835865),(405,9335174030111171772494),(411,13356510121307851415599),(418,16175013937),(425,1121520016233332893),(427,1139547610023657586),(431,1523827),(432,927827290380279867),(442,86441406191734919298015257),(446,7564079388915934544008),(447,8634004010904221769771),(449,1139547610694467698),(458,3579078225698459222047),(460,34155069282443883503108113),(492,9335174025161289031864),(494,199567870722080),(507,38884340724272059293728334676052140046),(518,1121530462667735192),(524,827030387648830269847115128846),(542,91282754745888277596069930),(544,12281446446),(565,111225787599529898595065903),(567,10551803340134145040398),(576,29319661219454985995280398),(579,14508844018487257410486289),(584,1062978719307120754),(586,1139547609016713330),(588,2398346971400487747601),(589,132506252378321),(590,1013428676904345745),(597,623994323983066660776659091520),(603,120410684416114),(613,134154512908402),(618,15772442738),(621,15705333875),(622,134705409581170),(623,136905573605529),(626,124808731189362),(632,139104933027954),(635,136905641074802),(636,1121528812259319953),(638,37783101309046414865981457),(651,1121528813467639922),(659,124259109585010),(665,14698479773),(673,37783101309038717479157789),(675,1099002568523808882),(680,7600878300365559554063),(683,559615093345517799776568885302),(687,282280554095039643588122443794),(690,981871590654828571),(691,67706339863979995392180257),(708,9298244509318241714379),(709,1139547610761625714),(713,1139534962686836850),(714,1139547610493157490),(718,1139534963089514610),(719,136904298438801),(726,86441406191725022686732313),(737,9335110971468507898056),(739,1139547610493419634),(742,4612122915974116999197),(746,9335173996571838972018),(751,75264524164657478226935837),(755,450657325985872064609025179696),(768,1531950),(775,279807093712841069211832148000),(781,23878683284360327426474001),(784,123709622419638),(796,91281500151093737711550502),(799,36574175444396339576037408),(800,123155906789409),(805,37783101309038718284587040),(827,136905372663992),(832,3547451),(833,9335137988668561154249),(848,3416349),(849,8043708243427744768027),(870,3481903),(872,3547439),(875,11585037196439035723823),(910,32342123337914710390685710),(918,3023201),(926,3383659),(947,98968060395688),(1007,129203220398110),(1025,819735405792378934),(1052,132505379938511),(1054,76171514199766512648708300),(1149,1777873),(1152,3383583),(1158,19647258394225192691089440),(1166,3383599),(1167,12986944725439260139551),(1169,34155733428273785071722518),(1180,11806425149669892284448),(1191,2031798),(1193,14020088508102268690461),(1194,8855364996965891448886),(1201,8634058125027780444298),(1203,68176164110400),(1208,19647258394216945615552526),(1209,3357640720776872411162),(1214,1491008),(1215,16912924796),(1229,3416379),(1232,14631223386),(1237,16980385992),(1238,10604142622),(1244,12215107614),(1255,3383631),(1269,19647110820264355939139598),(1274,136903694557337),(1290,19647258394225192691040270),(1304,3416427),(1311,747786513489713412628992614414),(1316,136904298930380),(1319,8855491099955487432747),(1321,15101288648),(1322,136903694032953),(1327,7600896314764337471503),(1335,6715263390866586460175),(1337,120410617782426),(1340,18136064199188913963876366),(1345,9298244509318241714380),(1346,11806479192865420607517),(1347,1135039612953886928),(1348,13356005721448725102666),(1349,136905372598448),(1350,1585320400987095063),(1356,10551803340134145040406),(1367,1499182),(1369,136904365760681),(1371,130304208887976),(1376,136905372827856),(1391,127558517113032),(1393,136905574195416),(1394,131951059410991),(1396,2398328957001978265617),(1398,75263897389753368799813815),(1405,10588994084000791658528),(1411,1630427866926506058),(1421,139104932864217),(1425,19647258430245742634549270),(1426,986403230916870298),(1428,129207784546474),(1434,3579064702804949336093),(1435,16980181149),(1437,1008919576832491553),(1445,34156139337730741036646417),(1458,15168250022),(1474,136903761952921),(1492,1053965468711075873),(1493,1008926173902356513),(1495,75264524164657478227157024),(1499,4612122915974116933661),(1501,37782510891631169639940128),(1510,15101132957),(1511,11806208973589042167833),(1513,819754099772031030),(1527,55011991501157942717718582),(1534,19647258443765338347929626),(1550,136905372745894),(1554,119310904795302),(1557,195614173428586314130256011281),(1559,927828394320977935),(1560,3357640723525651480605),(1561,123155906691105),(1563,8855274911783164182555),(1568,927828388952268815),(1577,14631461010),(1578,1139539913509134509),(1591,8892141388778314014750),(1596,9335174030106943537182),(1603,10588940040805330313248),(1604,13355929156955920621615),(1615,13355924648408021327914),(1616,124806650757288),(1621,616567892008618259864667684896),(1624,86869069873182),(1633,8633913996085943459883),(1636,100065758928919),(1643,11806425149670160719904),(1670,114363102011527),(1671,136905574195384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xf6202ac08d08c1 0x136c60e85730682 0x15e2bf80910a62 0x1d622881d30655) (w 0x15c03bc6830509 0x15e2bf84510216 0x2b02044c0e5019d 0x20f441c808b889a)) (q (w 0xbf425b84cb09ee 0x34002813d018a 0x1a0c2668aec801b 0x114408580150b2a) (w 0x21aa00ac00d0afe 0x24643688790246 0x28e04880fb11b1 0x2a644183951101))) (q (q (w 0x28c0548baf1185 0x31c00680150122 0x12400c835f0112 0x2852055c00b005e) (w 0x121415e858900aa 0x1e202ac57f0326 0x2ac2498baf02d6 0x2a41c980551506)) (q (w 0x24404982610146 0x124044800d002a 0x64063835f0afe 0x1fea006c02f0016) (w 0x26b43ef8015175e 0x343f187e50fde 0x3600580c7005e 0x15fc0708057150d)))) (q (q (q (w 0x34247802f018e 0xa1406d40158016 0x542bf802900ab 0x2c006848f005e) (w 0x37c1428676801b 0x31c0e383670afe 0x5dc006802f0016 0x142005c02f001a)) (q (w 0x2c1dd802f06be 0x560748300801b 0x140bd80b51005 0x2c00a849518a6) (w 0x179a00ac165005e 0x216c0bd8bef0a6a 0x1e940578b3480af 0x1e60ef818d0f82))) (q (q (w 0x11fc0f48b370f81 0x21540db80790f06 0x3c424a407990b6 0x258c03c4017802e) (w 0xcdc2c5407990a6 0x2854365838b1462 0x5c03c808d0046 0x5400780f700ae)) (q (w 0x21841af809b0aba 0x330c42c82c50c96 0x212c424885510b6 0x34005802f02ca) (w 0x3600583bb0032 0xbc0808075005d 0x3e0b288491096 0x1574066857f0509))))) (q (q (q (q (w 0x114408582550136 0x21646618849005e 0x3c080801902ca 0x594425884910aa) (w 0x2a006c02f001a 0x343a006c00d0776 0x1fa007c67702aa 0x5740af82350042)) (q (w 0x2ff450a890d021a 0xb141c88cc310b2 0x216c01f87c100a2 0x59442588491002) (w 0xd7c017800d0032 0x15200ac00b0776 0x54247857f06be 0x2b4017800d0052))) (q (q (w 0x2152005c1650016 0x59442587e1007a 0x56557800d8016 0xa3c62084810091) (w 0x1f9400bc87d1106 0x1f7a00cc00b002a 0xd7c006801900e2 0x1c400b40198016)) (q (w 0x3600a800d0016 0x18fc3fd80970ff1 0x1fbc3f984710c96 0x1f8c3f287e90fea) (w 0x641af8015001a 0x56082800d8016 0x5e005837f10cd 0x1a8c00b836117f9)))) (q (q (q (w 0x2e200cc00b10ce 0x86005816512aa 0x212c011c3bb0019 0x54010802982ca) (w 0x2eec43040218046 0x2124427895501ba 0xb141af800b02ca 0xeec01080150052)) (q (w 0x340b28183001a 0x541dd8854802b 0x63a006c165001a 0x161414c4015845e) (w 0x3e41b6842507ca 0x29400d813f0502 0x642010c4d50236 0x266c1bb855f01c6))) (q (q (w 0x1aa41ac83550d42 0x85c54c8b2304ba 0x3e40248cc90f4a 0x564425839110ae) (w 0x1e0c424803f0f82 0x2c6c1ab402382ca 0x214c024804110c2 0xd7c01088590046)) (q (w 0xe440ac83990f06 0xfc42787e10f82 0x2c0b2884b1092 0x86557800d005e) (w 0x1f041c88c8708dd 0x212401f87e10aa2 0x8e00581651096 0x21ac438814b0e39)))))) (q (q (q (q (q (w 0xa600587e314be 0x24043f9821d1189 0x335c5fe86e904c2 0x29542f04041858a) (w 0x146374874f1272 0x1f1202ac0fd0149 0x1f943d4804d042e 0x27400f404d90c6)) (q (w 0xc24012803b0b5a 0x13466b86e91202 0x124005835700fa 0x84011835f00aa) (w 0x294a00fc00d005e 0x3e400f803b8a0e 0x136006802f0b3e 0x1e1c44384fd12cd))) (q (q (w 0x342a6886310fa 0x28fa02bc00b0a2a 0x24744e7805d0832 0x2b9402480511202) (w 0x13402b800b185e 0xbc011835f00aa 0x7c2028c021001a 0x156c2958a5301be)) (q (w 0x8c017805108ce 0x136026800d0042 0x1eac3c5810f090d 0x23a00bc00b002e) (w 0x1ab438787590d9a 0x943c288710182 0x5c0058c2f10de 0xbc01d804c80a3)))) (q (q (q (w 0x7bc0a2404d801a 0x31041fb405786ce 0x2c0b288630fca 0x1d64d5807c80bb) (w 0x240401285650081 0x6403a8cd70dd2 0x167c02b801f0a0e 0x17416280490016)) (q (w 0xbc0118055009a 0x7e010835f001a 0xa400a814b00f5 0xb1400c82cd00fa) (w 0xd5c0d2801f00ba 0xd7c02a81650016 0x84006802f0046 0x37c5e64015809a))) (q (q (w 0x14457d811e8033 0x960058c2f058a 0x6401280330fd1 0x5941ab81a5002a) (w 0x13402e82c50092 0x34017802300aa 0x8400f8c2f06be 0x2cc3f940158016)) (q (w 0x1f8c3f487ed0efe 0x7200cc00b185e 0x6400b80251356 0x30bc00a85070a16) (w 0x13402e82c5003e 0x8c1af804900aa 0xbc006800b0042 0x594557885a802b))))) (q (q (q (q (w 0x167c61b4017802a 0xe4c30d8a790f2e 0x1541ab8a4f11de 0x216c017800d06be) (w 0x22ac439888902ca 0x5400b825b0fea 0xb2c36b40198016 0xafc160859f0006)) (q (w 0x164178843d179e 0x238c4cd86cd0dd2 0x1aa43568901149e 0x18bc087837500aa) (w 0x3428580490f66 0x23740b2885b005e 0x1fd445588731112 0x2c00a801704b6))) (q (q (w 0x561af80a48007 0x294a001c0030031 0x32aa00bc03b093a 0x12ac27b8467058a) (w 0x2c1ab82c90ab6 0x2942cf810503ce 0xd7c0178003002e 0x2544294019801a)) (q (w 0x1d44d5806d0776 0x5c05280190a0e 0xbc0b2859f020a 0x661af8003001a) (w 0x1e0c04184750269 0x640058165109e 0xd7c001802f020a 0x3401783570776)))) (q (q (q (w 0x186a00ec35f0006 0x213c3c180831986 0x6400581651096 0x742838075020a) (w 0xbc1af80030a56 0x7600183bb001a 0x1e0c3e08cc31855 0x212c424803f109e)) (q (w 0xeec00fc00b02ca 0x6400e80a5020a 0x60c001800d06be 0x2dc001c00302ca) (w 0xc0648172801b 0xc5c26b82c88033 0x7617581bb0a16 0xd4c28583670275))) (q (q (w 0x2c61980d9028e 0xc02780190372 0x32c001402182ca 0x2adc248402382ca) (w 0x135400d8b291566 0x594027800b01fa 0x15dc2bd80be8037 0x1b443a786390432)) (q (w 0x2c59d87450e7a 0x1bc5d482610012 0x14cc5d540258006 0x2cec1f8802500c2) (w 0x2403786410016 0xdea014c0031752 0x17740ab87590d02 0x34c1be82bd164a))))))) (q (q (q (q (q (q (w 0x2b7c01a857b0ace 0x21c005806f0372 0xd2417480470c82 0x8b40e38367024e) (w 0x92019c165009e 0x424644864f0ada 0x71c1b3806f0aba 0x2ea42d58165009e)) (q (w 0x9600180090072 0x2b7c01986470a8d 0x49c0238153004a 0x9842d58029045a) (w 0x1141f2801b1752 0x34039800901be 0x190403783670046 0x13c0dc800b038e))) (q (q (w 0xc00c803902ca 0x6e4010801d0042 0x594001804f0032 0x212a001c0030192) (w 0x2152004c1650882 0x2c0b2803d00e2 0x172004c009001b 0x354001800b006e)) (q (w 0x3443e884b1106 0x2c0b2835f0012 0x2922004c1730006 0x145c24d80db0116) (w 0x241af81730006 0x472006c9ad0013 0x15fc63c85c711f6 0x31bc0428a8a8033)))) (q (q (q (w 0x1fec1c9861b0efe 0x1a455782610032 0x1f943f4800d1962 0x59400487e10fc6) (w 0x260b980030016 0x53c04f400d816e 0x6e40018c3300b6 0x59c01381d88037)) (q (w 0x20403581c700d2 0x6e4027801b001a 0xc0b281730012 0xbc0a481048013) (w 0x36001800906be 0xbc00185350201 0x215402788491096 0x414004401b82ca))) (q (q (w 0xc0058036803b 0x327a010c02f06be 0x171c2ae84eb07ba 0x15fc5d788610026) (w 0x7401088591986 0xd7c001801b10a6 0x13c424884b005e 0x59442a800b109e)) (q (w 0xd2c1a2810c8037 0xe4440081390b2a 0x594424884b0f82 0x15fc004835f020a) (w 0x21640808003005e 0x212c0178003001a 0x6c42a804f1092 0x86010800d82ca))))) (q (q (q (q (w 0x105c6188cc30209 0x34429802110b2 0x212c004801b0f82 0x594005884f1092) (w 0x4140a4801e801b 0x34027835f002e 0x594001802f0012 0x5c00a800c802f)) (q (w 0x746618972802b 0x58400a8859082e 0x1f041c8801710a6 0x2124427800d026e) (w 0xc00581651096 0x241dd802f0012 0xa004c3710007 0xe84001400b85ee))) (q (q (w 0x5617f8002801b 0xa00bc1810005 0xecc001401b8712 0x7e1db8002803b) (w 0xa010c3870005 0x155c0014023874a 0x9e2ce8002804b 0xa014c2750005)) (q (w 0x24000402f814e 0x260a080028003 0xa019cc550005 0xe741e340038c02) (w 0x212c01f87c110c2 0x6ec2cf8146806b 0x25fc00089a0806f 0x95c00d4001800e)))) (q (q (q (w 0xee00e82548073 0xa2006c00d022d 0x26429940298856 0xc009812a807b) (w 0xb4c2c2812c8083 0x1f02022c1750162 0x11e430803f150a 0x10a024c4f10819)) (q (w 0x1e9442a81af09ea 0x1c08886330aa2 0x10e4dc81c70006 0xec1ab853b0c41) (w 0xd2c15e802a809b 0x25fc02380350516 0x1f0448086e9009a 0x18cc2a8803f035e))) (q (q (w 0x1c088897d129e 0x26e401880430006 0x3aa015c01f003a 0x170c1f58b650022) (w 0x13542c985270066 0x4601d801d0006 0x543b383ef0251 0x4401380290066)) (q (w 0x46015803b09aa 0x91c1288c250335 0xac00e804906da 0x4408a803b001a) (w 0x5600e894f0056 0x6a013c01d12f9 0x24686800b005e 0x1e0c27c849306da)))))) (q (q (q (q (q (w 0x30c0138ae90c66 0x4c00380050142 0xd2c015801d0006 0x1dc01d84f11a1e) (w 0x44085857f0032 0xec228801d0222 0x744a7802b002a 0x2e26a81628013)) (q (w 0x46235872d123d 0x1574544873d01e9 0x119c23e8d0d004a 0x1e0c01e84150022) (w 0x16ac5db8b4b0f82 0x216443082c5015e 0x215c3d2885b10aa 0x1431b801d02ca))) (q (q (w 0x26e4001803b0016 0xac004801d12fa 0x74000802b00c6 0x162401e40138012) (w 0x17343c187c10926 0x1e9442a80af15d2 0xd2c003863312fe 0x224016857f001e)) (q (w 0x3e01d801d0006 0xc044802d14a5 0x26e200ac03b003a 0x4440138015001e) (w 0xac00e80130012 0x253c004801d0002 0xdc4a74009803a 0x7c00e8009038e)))) (q (q (q (w 0x52400580448013 0x740018383027e 0x744a7803b09aa 0x2c1c180008017) (w 0xc400e894f0076 0x14c45c2400b803a 0x3e004803b0272 0x4e4009c0ed1709)) (q (w 0x562bf80090076 0x845718a731709 0xec00484dd09ca 0x1e0c04680ee8033) (w 0x6e001849912e2 0xc04680ef14dd 0x3043ac80ba8043 0x213c00d802113d6))) (q (q (w 0x215c40086371246 0xc2a187c1058a 0x943a28b068037 0xf468680c1082a) (w 0x25543c180050042 0x13840088b4b08ce 0x16ac2a187c10036 0x216c00782c510c2)) (q (w 0x1c001885910ae 0xb7c65040058076 0x3cc020806502ce 0x3e004803b0afe) (w 0x1264243838b0071 0x1cc454680030586 0x5c007878300be 0x5443085df0f82))))) (q (q (q (w 0x200400280410032 0x1c001884b10ae 0x16005826d10aa 0x171c1a5857b0c1d) (w 0x50c2d48b850096 0x137c2ea80230b16 0xec004800d09e2 0x4001885b058a)) (q (w 0x171a006c00b1096 0x4004803b0026 0x14136800d0afe 0xc400e894f1372) (w 0x142c1ab4005803a 0x144a780090076 0x1ddc4a9885a801b 0x21845e9805f00a6))) (q (q (w 0xfc42c87830f82 0x25f4319880110ae 0x2c00180f9000e 0x27d401d8067001a) (w 0x400280090a16 0xc44dc894f001a 0x1f003a 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h59 h95 h96 h97 h107 h110 h114 h115 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3983,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),Z2948⟩,⟨⟨Z277,(R Z4069 u96 96),Z277,Z277⟩,(R u18 Z1081 18),Z2034,Z3339⟩,⟨Z497,Z1282,Z2261,Z3661⟩,⟨Z654,(R u95 Z1476 95),(R u115 Z2679 115),Z3900⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4010,(R u1 Z100 1),(R u1 Z100 1)⟩,Z949,Z1881,Z3004⟩,⟨⟨Z328,Z4101,Z328,Z328⟩,(R u82 Z1121 82),Z2057,Z3452⟩,⟨Z541,(R u82 Z1325 82),(R u110 Z2309 110),Z3739⟩,⟨(R u110 Z715 110),Z1533,(R Z2749 u119 119),Z3919⟩⟩,⟨⟨⟨Z161,Z4030,Z161,Z161⟩,(R u18 Z984 18),(R u98 Z1932 98),(R u59 Z3080 59)⟩,⟨⟨Z362,(R Z4123 u107 107),Z362,Z362⟩,Z1187,Z2117,Z3500⟩,⟨Z597,(R u95 Z1372 95),(R u110 Z2374 110),Z3806⟩,⟨Z781,Z1617,Z2783,Z3944⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4049,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1038,(R (R Z2008 u111 111) u119 119),(R u110 Z3220 110)⟩,⟨⟨(R u1 Z411 1),Z4149,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1229 u96 96),(R u59 Z2180 59),Z3594⟩,⟨Z628,Z1424,(R u115 Z2525 115),Z3854⟩,⟨Z807,(R u98 Z1736 98),(R (R Z2884 u55 55) u64 64),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3987 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1837 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z293,(R Z4075 u96 96),Z293,Z293⟩,(R u18 Z1089 18),Z2042,Z3378⟩,⟨Z513,(R u18 Z1293 18),Z2267,Z3682⟩,⟨Z664,(R Z1498 u125 125),Z2690,Z3904⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4014,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u115 Z961 115),Z1893,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z333,Z4109,Z333,Z333⟩,(R (R Z1153 u31 31) u55 55),Z2064,Z3462⟩,⟨(R Z560 u107 107),(R u82 Z1334 82),(R u110 Z2358 110),Z3759⟩,⟨Z735,Z1545,Z2753,(R Z3925 u96 96)⟩⟩,⟨⟨⟨Z173,Z4034,Z173,Z173⟩,(R u82 Z999 82),(R u110 (R u98 Z1942 98) 110),Z3112⟩,⟨⟨Z380,Z4130,Z380,Z380⟩,Z1196,(R u34 Z2132 34),Z3536⟩,⟨Z608,(R Z1391 u123 123),(R u110 Z2380 110),Z3816⟩,⟨Z785,(R (R Z1631 u31 31) u64 64),Z2793,Z3949⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4054 u107 107),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1051,Z2013,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4161,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1235,(R Z2192 u47 47),Z3614⟩,⟨Z633,Z1436,(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨Z814,Z1764,(R Z2908 u119 119),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3995 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z906 82),(R u98 Z1841 98),Z2978⟩,⟨⟨Z305,Z4079,Z305,Z305⟩,(R u82 Z1103 82),Z2046,Z3397⟩,⟨Z522,(R u18 Z1303 18),(R Z2271 u107 107),Z3690⟩,⟨(R Z694 u46 46),Z1503,Z2710,Z3909⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4019 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,Z970,(R Z1900 u97 97),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z341,Z4113,Z341,Z341⟩,(R u95 Z1157 95),Z2088,Z3467⟩,⟨Z565,(R u59 Z1350 59),(R u110 Z2363 110),Z3764⟩,⟨(R u95 Z758 95),(R Z1550 u96 96),Z2762,Z3931⟩⟩,⟨⟨⟨Z185,(R Z4039 u107 107),Z185,Z185⟩,(R u82 Z1011 82),Z1958,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z400,Z4136,Z400,Z400⟩,Z1202,(R u98 Z2151 98),Z3543⟩,⟨Z615,Z1400,(R (R (R Z2456 u46 46) u47 47) u64 64),Z3827⟩,⟨Z791,(R u34 (R u1 Z1669 1) 34),(R Z2800 u114 114),Z3956⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4060,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1059,Z2019,Z3321⟩,⟨⟨(R u65 Z446 65),Z4165,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1259,Z2228,Z3618⟩,⟨Z643,Z1447,(R u115 Z2636 115),Z3875⟩,⟨(R Z824 u96 96),(R (R Z1794 u97 97) u107 107),Z2912,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4000,(R u1 Z89 1),(R u1 Z89 1)⟩,Z917,Z1874,Z2995⟩,⟨⟨Z314,Z4093,Z314,Z314⟩,(R u82 Z1114 82),Z2053,Z3434⟩,⟨Z530,(R u82 Z1316 82),(R (R (R Z2299 u46 46) u47 47) u61 61),Z3730⟩,⟨(R u110 Z704 110),Z1513,(R (R Z2726 u55 55) u61 61),Z3915⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4024,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z974 18),(R u34 Z1911 34),(R u59 Z3073 59)⟩,⟨⟨Z346,(R Z4119 u107 107),Z346,Z346⟩,(R u95 Z1172 95),(R (R Z2111 u97 97) u107 107),Z3493⟩,⟨Z591,(R u59 Z1361 59),(R u110 Z2368 110),Z3794⟩,⟨Z777,(R u127 (R u95 Z1597 95) 127),Z2778,Z3939⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4045,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1025,(R (R Z1984 u47 47) u55 55),(R (R (R Z3198 u46 46) u61 61) u64 64)⟩,⟨⟨Z404,Z4140,Z404,Z404⟩,Z1215,(R u110 (R u98 Z2161 98) 110),Z3575⟩,⟨Z621,Z1411,(R u110 Z2472 110),Z3832⟩,⟨Z796,(R u34 Z1719 34),Z2859,Z3960⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4064,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1071,Z2026,Z3328⟩,⟨(R u65 Z452 65),Z1271,Z2235,Z3633⟩,⟨Z650,(R (R Z1471 u31 31) u61 61),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3881⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),(R u59 Z2928 59),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3984,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),Z2958⟩,⟨⟨Z282,(R Z4070 u96 96),Z282,Z282⟩,(R u18 Z1082 18),Z2039,Z3341⟩,⟨Z498,Z1286,Z2262,Z3665⟩,⟨Z657,Z1478,(R u115 Z2680 115),Z3901⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4011,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u115 Z950 115),Z1882,(R Z3015 u114 114)⟩,⟨⟨Z330,(R Z4103 u107 107),Z330,Z330⟩,Z1126,Z2059,Z3456⟩,⟨Z543,(R u82 Z1328 82),(R (R Z2328 u111 111) u125 125),Z3741⟩,⟨(R u110 Z716 110),Z1534,(R (R Z2750 u119 119) u125 125),Z3922⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4031,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z985 18),(R u110 (R u98 Z1936 98) 110),(R u59 Z3081 59)⟩,⟨⟨Z374,Z4124,Z374,Z374⟩,Z1190,(R u34 Z2119 34),Z3505⟩,⟨Z598,(R u95 Z1378 95),(R u110 Z2375 110),Z3808⟩,⟨Z782,(R (R Z1628 u31 31) u64 64),Z2787,Z3945⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4050 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1039,(R (R Z2009 u111 111) u119 119),Z3221⟩,⟨⟨(R u1 Z414 1),Z4158,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1230 u96 96),(R u59 Z2184 59),Z3595⟩,⟨Z630,Z1428,(R (R Z2539 u97 97) u114 114),Z3856⟩,⟨Z808,(R u98 Z1739 98),Z2897,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3988 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z901 82),(R u98 Z1838 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z295 u66 66),(R Z4076 u96 96),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1093 18),Z2043,Z3384⟩,⟨Z517,(R u18 Z1296 18),Z2268,Z3684⟩,⟨Z665,Z1500,Z2691,Z3906⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4016,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u115 Z962 115),Z1894,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z334,Z4110,Z334,Z334⟩,(R (R Z1154 u31 31) u55 55),Z2065,Z3463⟩,⟨(R Z561 u107 107),Z1337,(R u110 Z2359 110),Z3761⟩,⟨(R (R Z747 u31 31) u47 47),Z1546,Z2755,Z3928⟩⟩,⟨⟨⟨Z175,(R Z4035 u96 96),Z175,Z175⟩,(R u82 Z1000 82),(R u98 Z1943 98),Z3113⟩,⟨⟨Z384,Z4131,Z384,Z384⟩,Z1197,(R u34 Z2137 34),Z3538⟩,⟨Z612,Z1394,(R u110 Z2381 110),Z3817⟩,⟨Z786,(R u34 (R u1 Z1663 1) 34),Z2794,(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4055,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1053,Z2014,Z3317⟩,⟨⟨(R u1 Z424 1),Z4162,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1236,Z2223,Z3615⟩,⟨Z634,Z1440,(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨Z816,(R u115 Z1778 115),(R (R Z2909 u119 119) u128 128),(R Z3970 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3996 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z907 82),Z1850,Z2989⟩,⟨⟨Z308,(R Z4081 u107 107),Z308,Z308⟩,(R u82 Z1107 82),Z2047,Z3399⟩,⟨Z524,(R u18 Z1305 18),(R Z2273 u107 107),Z3703⟩,⟨(R Z695 u46 46),Z1504,(R (R Z2721 u55 55) u61 61),Z3910⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4020,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z971 18),(R Z1901 u97 97),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z342,(R Z4114 u107 107),Z342,Z342⟩,(R u95 Z1160 95),Z2096,Z3488⟩,⟨Z574,(R u59 Z1351 59),(R u110 Z2364 110),Z3773⟩,⟨Z761,(R u127 (R u95 Z1592 95) 127),Z2767,Z3936⟩⟩,⟨⟨⟨Z187,Z4040,Z187,Z187⟩,(R u82 Z1012 82),(R (R Z1979 u47 47) u55 55),(R Z3121 u123 123)⟩,⟨⟨Z401,Z4137,Z401,Z401⟩,Z1211,(R u110 (R u98 Z2154 98) 110),Z3553⟩,⟨Z616,Z1401,(R (R (R Z2458 u46 46) u47 47) u64 64),Z3829⟩,⟨Z792,(R u34 Z1714 34),(R Z2802 u114 114),Z3957⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4061,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1065,Z2020,Z3323⟩,⟨⟨(R u65 Z447 65),Z4166,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1265,Z2229,Z3619⟩,⟨Z645,Z1455,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3877⟩,⟨(R Z826 u96 96),Z1799,(R u59 Z2916 59),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4007,(R u1 Z90 1),(R u1 Z90 1)⟩,Z922,Z1875,Z2998⟩,⟨⟨Z317,Z4095,Z317,Z317⟩,(R u82 Z1115 82),Z2054,Z3439⟩,⟨Z531,(R u82 Z1319 82),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3733⟩,⟨(R u110 Z706 110),Z1515,Z2736,Z3916⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4025,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z981 18),(R u34 Z1917 34),(R u59 Z3074 59)⟩,⟨⟨Z347,(R Z4120 u107 107),Z347,Z347⟩,(R Z1178 u119 119),(R (R Z2112 u97 97) u107 107),Z3495⟩,⟨Z593,(R Z1362 u31 31),(R u110 Z2369 110),Z3800⟩,⟨Z778,(R u127 (R u95 Z1598 95) 127),Z2779,Z3940⟩⟩,⟨⟨⟨Z194,Z4046,Z194,Z194⟩,Z1027,Z1991,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z405,Z4143,Z405,Z405⟩,Z1218,(R u98 Z2163 98),Z3582⟩,⟨Z622,Z1412,(R (R Z2486 u111 111) u128 128),Z3847⟩,⟨Z797,(R u34 Z1720 34),(R (R Z2880 u55 55) u64 64),Z3961⟩⟩,⟨⟨⟨Z244,(R Z4065 u96 96),Z244,Z244⟩,Z1072,Z2027,Z3333⟩,⟨Z455,Z1274,Z2236,Z3635⟩,⟨Z651,(R (R Z1473 u31 31) u61 61),Z2647,Z3895⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),Z2932,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3985,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z287,(R Z4071 u96 96),Z287,Z287⟩,(R u18 Z1087 18),Z2040,Z3351⟩,⟨(R Z510 u66 66),Z1288,Z2265,Z3670⟩,⟨Z659,(R u95 Z1484 95),(R u115 Z2681 115),Z3902⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4012,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u115 Z952 115),Z1886,(R Z3016 u114 114)⟩,⟨⟨Z331,Z4104,Z331,Z331⟩,Z1129,Z2060,Z3458⟩,⟨Z544,(R u82 Z1329 82),(R u110 Z2356 110),Z3756⟩,⟨Z718,Z1535,(R Z2751 u125 125),Z3923⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4032,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z997 82),(R u98 Z1937 98),Z3091⟩,⟨⟨Z377,Z4128,Z377,Z377⟩,Z1191,(R u34 Z2125 34),Z3521⟩,⟨Z599,(R u95 Z1379 95),(R u110 Z2376 110),Z3809⟩,⟨Z783,(R (R Z1629 u31 31) u64 64),Z2788,(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4051,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1046,(R (R Z2010 u111 111) u119 119),(R u110 Z3222 110)⟩,⟨⟨(R u1 Z417 1),Z4159,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1232 u96 96),(R u59 Z2186 59),Z3596⟩,⟨Z631,Z1429,(R u34 (R u18 Z2551 18) 34),Z3857⟩,⟨Z810,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2906 u119 119) u128 128),(R Z3966 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z902 82),(R u98 Z1839 98),Z2965⟩,⟨⟨Z300,(R Z4077 u96 96),Z300,Z300⟩,(R u18 Z1094 18),Z2044,Z3385⟩,⟨Z518,(R u18 Z1299 18),Z2269,Z3686⟩,⟨Z670,Z1501,(R Z2699 u114 114),(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4017,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u115 Z963 115),Z1898,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z335,Z4111,Z335,Z335⟩,(R (R Z1155 u31 31) u55 55),Z2070,Z3464⟩,⟨(R Z563 u107 107),Z1341,(R u110 Z2361 110),Z3762⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1548 u96 96),Z2756,(R Z3929 u107 107)⟩⟩,⟨⟨⟨Z176,Z4036,Z176,Z176⟩,(R u82 Z1007 82),(R u110 (R u98 Z1948 98) 110),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z385,Z4132,Z385,Z385⟩,Z1199,(R u98 Z2145 98),Z3540⟩,⟨Z613,Z1395,Z2435,Z3823⟩,⟨Z787,(R u34 (R u1 Z1666 1) 34),Z2795,Z3951⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4056,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1057,Z2016,Z3318⟩,⟨⟨(R u65 Z440 65),Z4163,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1247,Z2224,Z3616⟩,⟨Z637,(R Z1441 u96 96),(R u115 Z2623 115),Z3873⟩,⟨Z818,(R u115 Z1782 115),(R (R Z2910 u119 119) u128 128),Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3997,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z910 82),Z1852,Z2992⟩,⟨⟨Z309,Z4083,Z309,Z309⟩,(R u82 Z1109 82),Z2051,Z3427⟩,⟨Z525,(R u18 Z1306 18),Z2276,Z3716⟩,⟨(R u110 Z701 110),Z1507,(R (R Z2722 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4022,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z972 18),(R Z1903 u97 97),(R u59 (R Z3042 u51 51) 59)⟩,⟨⟨Z344,(R Z4115 u107 107),Z344,Z344⟩,(R u95 Z1163 95),Z2100,Z3489⟩,⟨Z588,(R u59 Z1356 59),(R u110 Z2365 110),Z3774⟩,⟨(R u95 Z762 95),(R u127 (R u95 Z1594 95) 127),Z2768,Z3937⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4041,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1021,(R (R Z1982 u47 47) u55 55),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z402,Z4138,Z402,Z402⟩,Z1212,(R u98 Z2157 98),Z3560⟩,⟨Z617,Z1406,(R (R (R Z2459 u46 46) u47 47) u64 64),Z3830⟩,⟨Z793,(R u34 Z1715 34),(R Z2804 u114 114),Z3958⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4062,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1069,Z2021,Z3325⟩,⟨⟨(R u65 Z449 65),Z4167,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1267,Z2230,Z3620⟩,⟨Z646,(R (R Z1469 u31 31) u61 61),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3878⟩,⟨(R Z827 u96 96),(R u34 Z1803 34),Z2922,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4008,(R u1 Z91 1),(R u1 Z91 1)⟩,Z934,Z1877,Z3001⟩,⟨⟨Z320,Z4097,Z320,Z320⟩,(R u82 Z1119 82),Z2055,Z3445⟩,⟨Z536,(R u82 Z1322 82),(R (R Z2302 u47 47) u61 61),Z3735⟩,⟨(R u110 Z710 110),Z1516,(R (R Z2747 u119 119) u125 125),Z3917⟩⟩,⟨⟨⟨Z139,Z4026,Z139,Z139⟩,(R u18 Z982 18),(R u34 Z1918 34),(R u59 Z3075 59)⟩,⟨⟨Z353,(R Z4121 u107 107),Z353,Z353⟩,Z1182,(R (R Z2114 u97 97) u107 107),Z3496⟩,⟨Z594,(R u95 Z1368 95),(R u110 Z2370 110),Z3801⟩,⟨Z779,(R u127 (R u95 Z1599 95) 127),Z2781,Z3941⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4047,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1032,(R (R Z2005 u111 111) u119 119),(R (R (R Z3200 u46 46) u61 61) u64 64)⟩,⟨⟨Z406,Z4145,Z406,Z406⟩,Z1224,(R u59 Z2173 59),Z3589⟩,⟨Z624,Z1413,Z2488,Z3848⟩,⟨Z804,(R u34 (R Z1729 u2 2) 34),(R (R Z2881 u55 55) u64 64),Z3962⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4067 u96 96),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1075,Z2028,Z3335⟩,⟨Z471,Z1277,Z2242,Z3639⟩,⟨Z652,(R u95 Z1474 95),(R Z2671 u51 51),Z3896⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1814 34),Z2946,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3986,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z891 18),(R u98 Z1836 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z288,(R Z4074 u96 96),Z288,Z288⟩,(R u18 Z1088 18),Z2041,Z3372⟩,⟨Z512,(R u18 Z1290 18),Z2266,Z3680⟩,⟨Z663,(R u95 Z1485 95),(R u115 Z2682 115),(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4013,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u115 Z953 115),Z1892,(R Z3017 u114 114)⟩,⟨⟨Z332,Z4105,Z332,Z332⟩,(R (R Z1151 u31 31) u55 55),Z2063,Z3460⟩,⟨Z546,(R u82 Z1332 82),(R u110 Z2357 110),Z3758⟩,⟨Z724,Z1536,(R (R Z2752 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨Z172,Z4033,Z172,Z172⟩,(R u82 Z998 82),(R u98 Z1938 98),Z3111⟩,⟨⟨Z378,Z4129,Z378,Z378⟩,Z1192,(R u34 Z2131 34),Z3524⟩,⟨Z607,(R u95 Z1384 95),(R u110 Z2377 110),Z3813⟩,⟨Z784,(R (R Z1630 u31 31) u64 64),Z2789,Z3947⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4053,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1048,Z2011,(R u110 Z3223 110)⟩,⟨⟨(R u1 Z420 1),Z4160,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1233 u96 96),(R u59 Z2190 59),Z3613⟩,⟨Z632,Z1430,(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨Z812,Z1746,(R (R Z2907 u119 119) u128 128),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3994,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z903 82),(R u98 Z1840 98),Z2966⟩,⟨⟨Z302,(R Z4078 u96 96),Z302,Z302⟩,(R u18 Z1095 18),Z2045,Z3395⟩,⟨Z519,(R u18 Z1302 18),(R Z2270 u107 107),Z3688⟩,⟨Z671,Z1502,Z2700,Z3908⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4018,(R u65 Z118 65),(R u65 Z118 65)⟩,Z964,(R Z1899 u97 97),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z336,Z4112,Z336,Z336⟩,Z1156,Z2077,Z3465⟩,⟨(R Z564 u107 107),(R u59 Z1345 59),(R u110 Z2362 110),Z3763⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1549 u96 96),Z2757,Z3930⟩⟩,⟨⟨⟨Z184,Z4038,Z184,Z184⟩,(R u82 Z1009 82),(R u110 (R u98 Z1949 98) 110),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z386,Z4133,Z386,Z386⟩,Z1200,(R u110 (R u98 Z2148 98) 110),Z3542⟩,⟨Z614,Z1399,Z2453,Z3826⟩,⟨Z789,(R u34 (R u1 Z1668 1) 34),Z2799,Z3952⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4057,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1058,Z2017,Z3319⟩,⟨⟨(R u65 Z443 65),Z4164,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1248,Z2227,Z3617⟩,⟨Z638,(R Z1442 u96 96),(R u115 Z2624 115),Z3874⟩,⟨Z821,(R u115 Z1791 115),(R Z2911 u128 128),Z3972⟩⟩⟩,⟨⟨⟨⟨Z88,Z3999,Z88,Z88⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),Z1866,Z2994⟩,⟨⟨Z310,Z4085,Z310,Z310⟩,(R u82 Z1113 82),Z2052,Z3432⟩,⟨Z529,(R u18 Z1308 18),(R (R (R Z2297 u46 46) u47 47) u61 61),Z3719⟩,⟨Z702,Z1510,(R (R Z2724 u55 55) u61 61),Z3914⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4023 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z973 18),(R u34 Z1906 34),Z3071⟩,⟨⟨Z345,(R Z4116 u107 107),Z345,Z345⟩,(R u95 Z1166 95),Z2109,Z3491⟩,⟨Z590,(R u59 Z1357 59),(R u110 Z2367 110),Z3793⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1595 95) 127),Z2776,Z3938⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4042,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1023,(R (R Z1983 u47 47) u55 55),Z3177⟩,⟨⟨Z403,Z4139,Z403,Z403⟩,Z1214,(R u110 (R u98 Z2160 98) 110),Z3572⟩,⟨Z618,Z1407,(R (R Z2460 u47 47) u64 64),Z3831⟩,⟨Z794,(R u34 Z1716 34),(R Z2805 u114 114),Z3959⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4063,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1070,Z2025,Z3327⟩,⟨(R u65 Z450 65),Z1268,Z2233,Z3632⟩,⟨Z648,(R (R Z1470 u31 31) u61 61),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3879⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1810 34),(R u59 Z2927 59),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4009,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z941 u51 51),Z1880,Z3003⟩,⟨⟨Z322,Z4099,Z322,Z322⟩,(R u82 Z1120 82),Z2056,Z3451⟩,⟨Z539,(R u82 Z1323 82),(R u110 Z2307 110),Z3738⟩,⟨(R u110 Z713 110),Z1532,(R (R Z2748 u119 119) u125 125),Z3918⟩⟩,⟨⟨⟨Z146,Z4029,Z146,Z146⟩,(R u18 Z983 18),(R u34 Z1924 34),(R u59 Z3079 59)⟩,⟨⟨Z361,(R Z4122 u107 107),Z361,Z361⟩,Z1184,(R (R Z2116 u97 97) u107 107),Z3498⟩,⟨Z595,Z1369,(R u110 Z2371 110),Z3803⟩,⟨Z780,(R (R u95 Z1600 95) u96 96),Z2782,Z3943⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4048,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1037,(R Z2006 u111 111),(R (R (R Z3201 u46 46) u61 61) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4147,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1227,(R u59 Z2178 59),Z3591⟩,⟨Z626,Z1418,(R Z2512 u51 51),Z3849⟩,⟨Z805,(R u98 Z1735 98),(R (R Z2883 u55 55) u64 64),Z3963⟩⟩,⟨⟨⟨Z275,(R (R Z4068 u96 96) u107 107),Z275,Z275⟩,Z1076,Z2031,Z3337⟩,⟨Z486,Z1280,Z2247,Z3641⟩,⟨Z653,(R u95 Z1475 95),(R u115 Z2678 115),Z3897⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),Z2947,Z3982⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
