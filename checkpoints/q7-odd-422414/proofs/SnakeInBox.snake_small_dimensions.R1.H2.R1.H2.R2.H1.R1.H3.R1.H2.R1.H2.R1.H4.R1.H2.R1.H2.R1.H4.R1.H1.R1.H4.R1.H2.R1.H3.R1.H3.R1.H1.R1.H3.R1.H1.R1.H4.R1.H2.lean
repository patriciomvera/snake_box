import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 917600) (lf 155659) (lf 155659)) (lf 102816082665643) (lf 14363033811) (lf 3277117)) (node (lf 82209907429036952849055752) (lf 4094074931) (lf 12765561280206010400794) (lf 3457393)) (node (lf 7969822186296669536392) (lf 35738222026797) (lf 129758144512202) (lf 10469900316)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 3285391) (lf 113262180548666))) (node (node (node (lf 1188989886728962057) (lf 15436021862) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 11879686315) (lf 14295916693) (lf 3293511)) (node (lf 3422724115) (lf 1396146674501828646) (lf 1585320401323032608) (lf 3219847)) (node (lf 10604478619) (lf 1441187618644951072) (lf 7852679267) (lf 128653464518686)) (node (lf 417827) (lf 7315628109) (lf 3457297) (lf 827456))) (node (node (lf 42333143965709) (lf 96768768655502) (lf 119311441748167) (lf 3539287)) (node (lf 30238650343447) (lf 35737953558569) (lf 2007269) (lf 126453501706256)) (node (lf 121506572181645) (lf 56630687948871) (lf 16443662549) (lf 983075)) (node (lf 10847144907794660253730) (lf 114912858300615) (lf 3473695) (lf 983107))) (node (node (lf 9961593097067841052682) (lf 97318457409680) (lf 53332287234073) (lf 3342691)) (node (lf 118209782210711) (lf 4094124083) (lf 66528037642313) (lf 126454038577176)) (node (lf 87971601793166) (lf 5973286983) (lf 2007277) (lf 102266795671606)) (node (lf 2751782921) (lf 62127843418129) (lf 3359023) (lf 128657222615126)))) (node (node (node (node (lf 1237129) (lf 15436914790) (lf 1237129) (lf 1237129)) (lf 102266259734699) (lf 5973385299) (lf 3440961)) (node (lf 114908697043081) (lf 7852236853) (lf 53332555816989) (lf 3178869)) (node (lf 17044376608787) (lf 11658617006051033448476) (lf 1941613) (lf 95668115193886)) (node (lf 35736342700049) (lf 50033081278475) (lf 3350935) (lf 12483076154))) (node (node (node (lf 13490266249) (lf 16241279088) (lf 13490266249) (lf 13490266249)) (lf 15906250925) (lf 16443482325) (lf 3359055)) (node (lf 3422773267) (lf 101717107957927) (lf 106994141370980030466244642) (lf 83572547584016)) (node (lf 51129237069845) (lf 811075) (lf 134706483716307) (lf 11677319203)) (node (lf 434221) (lf 15906480331) (lf 3277077) (lf 917568))) (node (node (lf 112160656195725) (lf 62125695688749) (lf 118761685926038) (lf 3539291)) (node (lf 47830836371475) (lf 66524279136281) (lf 1612345848116297766) (lf 9664659472)) (node (lf 8117414155484147122316) (lf 118211393167559) (lf 1693419988130267224) (lf 11677491246)) (node (lf 127005338443943) (lf 936862535504150670) (lf 3195173) (lf 13825253454))) (node (node (lf 96217938927759) (lf 63225475784723) (lf 119311441666201) (lf 3506535)) (node (lf 31338296188951) (lf 3959840795) (lf 128108608430249) (lf 10201530392)) (node (lf 18144022470681) (lf 5436416009) (lf 1941693) (lf 117659958689846)) (node (lf 7046766601) (lf 62128917192721) (lf 3522863) (lf 786522)))) (node (node (node (node (lf 1368207) (lf 1876080) (lf 1368207) (lf 1368207)) (lf 4094009387) (lf 5973385237) (lf 3547567)) (node (lf 6493974569610265067656) (lf 12685058227) (lf 12839352759550854397980) (lf 3252619)) (node (lf 50031738724379) (lf 12685107373) (lf 15906480301) (lf 10603749406)) (node (lf 88521357631641) (lf 15705145547) (lf 3514795) (lf 12483166266))) (node (node (lf 2885787659) (lf 1360113478899417102) (lf 1761367) (lf 3539279)) (node (lf 29139004497941) (lf 828762948696850582) (lf 133056612303075) (lf 100065222246416)) (node (lf 85837127663781805736280084) (lf 1745097) (lf 134156727894226) (lf 548899)) (node (lf 1876137) (lf 14027432077) (lf 3424537) (lf 14362001475))) (node (node (lf 25839664226315) (lf 62125695688721) (lf 53332287348821) (lf 3408225)) (node (lf 10671562903) (lf 66524816023577) (lf 127558852821158) (lf 100065759117336)) (node (lf 1288047087694594062) (lf 14430052551) (lf 13872496542763149099064) (lf 11677728814)) (node (lf 12282355879) (lf 1712209) (lf 3326245) (lf 13825343566))) (node (node (lf 13892837519) (lf 102816619602099) (lf 119311240331416) (lf 3342697)) (node (lf 84628054252200188107210772) (lf 103916399583387) (lf 7315742819) (lf 102265050841116)) (node (lf 18144022437905) (lf 14564270279) (lf 134156258083004) (lf 15369420854)) (node (lf 12416589993) (lf 114912656949392) (lf 3326259) (lf 15704342618)))) (node (node (node (node (lf 1630375) (lf 1876088) (lf 1630375) (lf 1630375)) (lf 7315267629) (lf 102762974726248130400632852) (lf 3293509)) (node (lf 7674638256168252850312) (lf 12416622741) (lf 53332555800657) (lf 3473785)) (node (lf 50029859659787) (lf 35738222010417) (lf 1657386792527921200) (lf 10603986974)) (node (lf 88521290514584) (lf 5167996941) (lf 3293449) (lf 13825065024))) (node (node (lf 2885902347) (lf 97318524477583) (lf 1540279456911474758) (lf 3359063)) (node (lf 117108525703317) (lf 100617260679318) (lf 958565) (lf 113259361976336)) (node (lf 86322065875085) (lf 125358554317000) (lf 2007157) (lf 15435874339)) (node (lf 125356406571176) (lf 1504246261309063238) (lf 3391773) (lf 15435874371))) (node (node (lf 25840603750411) (lf 62126769446929) (lf 66526426882121) (lf 3514795)) (node (lf 14429659287) (lf 101717040857240) (lf 66528037642343) (lf 113259898847256)) (node (lf 88521357615247) (lf 15503843527) (lf 876635) (lf 128654538260526)) (node (lf 1035927981531660455) (lf 62128917192783) (lf 3162411) (lf 14362083414))) (node (node (lf 1187857) (lf 102266796671155) (lf 6241869851) (lf 3342701)) (node (lf 119309428072601) (lf 103366643761306) (lf 130307900334283) (lf 10469720092)) (node (lf 53328528793617) (lf 14027399305) (lf 3219847) (lf 133053121708086)) (node (lf 15637749897) (lf 63228026216531) (lf 3473719) (lf 827488))))) (node (node (node (node (node (lf 548875) (lf 16241279072) (lf 548875) (lf 548875)) (lf 129204361732267) (lf 16242082003) (lf 3350935)) (node (lf 88520417992845) (lf 7852171315) (lf 1810525) (lf 3482023)) (node (lf 7969822190145161576584) (lf 35738222026781) (lf 129758144512170) (lf 133051376877596)) (node (lf 35736342732817) (lf 1663051) (lf 3293443) (lf 117660227125306))) (node (node (node (lf 10268844169) (lf 15704391786) (lf 10268844169) (lf 10268844169)) (lf 12684992683) (lf 14832836821) (lf 3162443)) (node (lf 1812127763) (lf 1396146674501828630) (lf 1585320401054597152) (lf 3342715)) (node (lf 12483526811) (lf 581699) (lf 7852679251) (lf 10604118046)) (node (lf 811043) (lf 7315496973) (lf 3490065) (lf 1876032))) (node (node (lf 9887797121271134789642) (lf 96218677297294) (lf 119311441748119) (lf 3211609)) (node (lf 47830836387863) (lf 35737953558553) (lf 1892455) (lf 128652524994576)) (node (lf 8117288054694580748428) (lf 12027664488512367419458) (lf 16443662517) (lf 100067235512366)) (node (lf 10847144912192706764834) (lf 114912858300559) (lf 3490079) (lf 117661569302606))) (node (node (lf 10671497359) (lf 97318457376912) (lf 66526963769369) (lf 3359079)) (node (lf 14429905047) (lf 4094124075) (lf 66528037642281) (lf 128653061865496)) (node (lf 87971601760398) (lf 4899528713) (lf 2007261) (lf 12214337590)) (node (lf 3825606697) (lf 62128917192777) (lf 3440943) (lf 14362214486)))) (node (node (node (node (lf 1368201) (lf 15704342629) (lf 1368201) (lf 1368201)) (lf 128654538801323) (lf 7852433491) (lf 3473729)) (node (lf 114909770817677) (lf 7852171285) (lf 51133398229021) (lf 3277173)) (node (lf 17044376608779) (lf 103916399665309) (lf 13429720636300764741676) (lf 100066161770526)) (node (lf 53328528744465) (lf 99740291233316286277107722) (lf 3416479) (lf 15369453626))) (node (node (node (lf 92919001391241) (lf 983152) (lf 92919001391241) (lf 92919001391241)) (lf 8707709976289488486540) (lf 14832803989) (lf 3440975)) (node (lf 5570453523) (lf 101717107957911) (lf 133606435250403) (lf 85771570872336)) (node (lf 51129237020685) (lf 696397) (lf 134706483716275) (lf 12214255651)) (node (lf 10773348927599370633250) (lf 13758980237) (lf 3293461) (lf 16241279040))) (node (node (lf 112161729937549) (lf 35737416622121) (lf 118761685827734) (lf 3244381)) (node (lf 47832446984211) (lf 35737953542169) (lf 1612345848116068390) (lf 85772107743256)) (node (lf 8117414157133615890572) (lf 127007486189767) (lf 1693419988130267192) (lf 113261375242286)) (node (lf 12282306727) (lf 114363102478478) (lf 3227941) (lf 15369617486))) (node (node (lf 113810124972175) (lf 32439284424723) (lf 119311374647496) (lf 3539303)) (node (lf 48930482233367) (lf 3959775259) (lf 128108541542600) (lf 86871887822876)) (node (lf 18144022470673) (lf 7047159881) (lf 1810621) (lf 12214550582)) (node (lf 11879653543) (lf 101553310987325458780586000) (lf 3162419) (lf 827482)))) (node (node (node (node (lf 1630351) (lf 16241279077) (lf 1630351) (lf 1630351)) (lf 3020251149) (lf 7852499029) (lf 3178821)) (node (lf 7674566190327676371080) (lf 12148170901) (lf 14832803997) (lf 3375481)) (node (lf 32437673615379) (lf 12685107357) (lf 1067481769849749676) (lf 113260301500446)) (node (lf 88521357631633) (lf 1679437) (lf 3547567) (lf 133053390143546))) (node (node (lf 1812062219) (lf 1360113478899384334) (lf 48934106587207) (lf 3244369)) (node (lf 46731190542357) (lf 101167352135846) (lf 827491) (lf 102264245534736)) (node (lf 85837127663781805736280076) (lf 1876169) (lf 134156727894194) (lf 14362001443)) (node (lf 1482925) (lf 15906611405) (lf 3490073) (lf 737347))) (node (node (lf 25840603766799) (lf 62126769446957) (lf 66526426882133) (lf 3440993)) (node (lf 100615985504407) (lf 101717107974297) (lf 127558852591782) (lf 102264782405656)) (node (lf 1288047087694561294) (lf 15503794375) (lf 942187) (lf 11677769774)) (node (lf 127005875364007) (lf 62127843434573) (lf 3162407) (lf 133054732320846))) (node (node (lf 13892968591) (lf 133602945179827) (lf 6241869907) (lf 3178861)) (node (lf 84628054252200188107210760) (lf 102816351084699) (lf 7315742795) (lf 10469507100)) (node (lf 35736342749209) (lf 15638012103) (lf 3162371) (lf 126456051843126)) (node (lf 11879653513) (lf 1728595) (lf 3424565) (lf 917594)))) (node (node (node (node (lf 891803995751956616) (lf 128658296356966) (lf 891803995751956616) (lf 891803995751956616)) (lf 4094009357) (lf 14564368595) (lf 3342661)) (node (lf 7674638256168252833928) (lf 16443187381) (lf 53332287299617) (lf 3506553)) (node (lf 50031738740763) (lf 1441187618913452080) (lf 1657386792527724592) (lf 10604027934)) (node (lf 88521156264080) (lf 6241787981) (lf 3326217) (lf 14362001472))) (node (node (lf 5033517067) (lf 792729753094504590) (lf 1540279456911474710) (lf 3424599)) (node (lf 116560313417877) (lf 1515577) (lf 1876195) (lf 117657408552976)) (node (lf 103914386186389) (lf 1630279) (lf 66528306159701) (lf 15704342563)) (node (lf 1368103) (lf 1504246261309063182) (lf 3359007) (lf 15704342595))) (node (node (lf 43432789794827) (lf 97318524526737) (lf 66526426882073) (lf 3539297)) (node (lf 118209782161559) (lf 101717040758936) (lf 62129454243913) (lf 117657945423896)) (node (lf 88521357582479) (lf 15503909063) (lf 876603) (lf 11677859886)) (node (lf 1384489) (lf 53331750412305) (lf 3244331) (lf 14362124374))) (node (node (lf 44532435656719) (lf 133053122248883) (lf 6107586635) (lf 3285391)) (node (lf 6789122479188201341064) (lf 102816283967642) (lf 130307900334251) (lf 10469769244)) (node (lf 53330676293663) (lf 15638143177) (lf 3227907) (lf 12214796342)) (node (lf 8560118009301034123400) (lf 50033618214931) (lf 3506487) (lf 1876064))))) (node (node (node (node (node (lf 1161964990027153418) (lf 983136) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 129205167038635) (lf 16242098387) (lf 3375425)) (node (lf 114910844559503) (lf 4094107701) (lf 53332555817045) (lf 3506545)) (node (lf 7969822190145161560200) (lf 35738221977629) (lf 129758144315562) (lf 10469965852)) (node (lf 53328528777233) (lf 50033081294923) (lf 3318163) (lf 12482986042))) (node (node (node (lf 11342585993) (lf 133056611369066) (lf 11342585993) (lf 11342585993)) (lf 15906218155) (lf 16443449557) (lf 3244363)) (node (lf 3422740499) (lf 1396146674501730326) (lf 1859683) (lf 3416479)) (node (lf 12483543195) (lf 614467) (lf 7852679219) (lf 133051511095326)) (node (lf 368681) (lf 14027432139) (lf 3522833) (lf 15435874368))) (node (node (lf 95118293082253) (lf 1450033) (lf 118211661586583) (lf 3359067)) (node (lf 47832447000599) (lf 66524816023607) (lf 57731273252903) (lf 9664593936)) (node (lf 8117414157133615939732) (lf 12027736546106405347394) (lf 1103514964915290292) (lf 102266258800686)) (node (lf 100617059377319) (lf 113813078204559) (lf 3522847) (lf 13825163342))) (node (node (lf 11745239183) (lf 97318323159184) (lf 103972048106303450790821912) (lf 3424615)) (node (lf 963870386419859607) (lf 4094124059) (lf 108807456308923179341512744) (lf 10201464856)) (node (lf 87421510402190) (lf 5973352521) (lf 2007229) (lf 12214362166)) (node (lf 7046832169) (lf 53331750363153) (lf 3457327) (lf 133055269191766)))) (node (node (node (node (lf 1630345) (lf 15705350250) (lf 1630345) (lf 1630345)) (lf 1417261) (lf 6241853525) (lf 3506497)) (node (lf 114910844559501) (lf 93091568025198314593337364) (lf 53332555767837) (lf 3309941)) (node (lf 32437673631771) (lf 12685107381) (lf 15906726093) (lf 102265185058846)) (node (lf 53330676293657) (lf 129206509478091) (lf 3449251) (lf 126456320278586))) (node (node (node (lf 110511187435657) (lf 16241328242) (lf 110511187435657) (lf 110511187435657)) (lf 1433647) (lf 16443416725) (lf 3457359)) (node (lf 82814444134824463330082835) (lf 101717107859607) (lf 128658297356515) (lf 86871082516496)) (node (lf 51131384569877) (lf 11953940565911115726914) (lf 134706483585203) (lf 12482723875)) (node (lf 1417385) (lf 14832771277) (lf 3211543) (lf 983104))) (node (node (lf 112161730035853) (lf 35737416622097) (lf 118211594469526) (lf 3318163)) (node (lf 47832447049751) (lf 66524816023605) (lf 1612345298024710182) (lf 86871619387416)) (node (lf 1302559) (lf 13893181639) (lf 1693419988130136120) (lf 117659421818926)) (node (lf 127005875314855) (lf 114363102445710) (lf 3260709) (lf 126457662455886))) (node (node (lf 113811198713999) (lf 63225610002451) (lf 119311374647448) (lf 3211625)) (node (lf 31337759301641) (lf 103916399648939) (lf 128108407095464) (lf 95667980976156)) (node (lf 35736342749213) (lf 5973286921) (lf 16443613405) (lf 12214599734)) (node (lf 12416524455) (lf 114912858316945) (lf 3277107) (lf 1876058)))) (node (node (node (node (lf 1368215) (lf 16242221170) (lf 1368215) (lf 1368215)) (lf 7315234859) (lf 6241820693) (lf 3195205)) (node (lf 7674638247921714299016) (lf 16443154611) (lf 14832738461) (lf 3424633)) (node (lf 50029859659795) (lf 12685058205) (lf 62129454063665) (lf 117658348077086)) (node (lf 88521357598865) (lf 6241755211) (lf 3383707) (lf 12483231802))) (node (node (lf 2885804043) (lf 1360112928808026126) (lf 48934106587159) (lf 3342675)) (node (lf 10182981059645553156114) (lf 101167352135830) (lf 860261) (lf 9664200720)) (node (lf 88521223397525) (lf 1745101) (lf 134156727763122) (lf 737315)) (node (lf 1876141) (lf 14832738445) (lf 3522841) (lf 786499))) (node (node (lf 43432789811215) (lf 35737416572945) (lf 66526963769431) (lf 3473761)) (node (lf 118208171548823) (lf 101717107875993) (lf 127008761233574) (lf 10201071640)) (node (lf 1288046537603203086) (lf 127008023109831) (lf 942171) (lf 15369355310)) (node (lf 15503581351) (lf 53331750412361) (lf 3211559) (lf 13825409102))) (node (node (lf 113811198828687) (lf 133603213615283) (lf 6241869899) (lf 3244397)) (node (lf 119309428007061) (lf 103366643826858) (lf 7315742763) (lf 113260167282716)) (node (lf 53328528793625) (lf 14564335817) (lf 3187075) (lf 128655075131446)) (node (lf 15637815465) (lf 50033618231379) (lf 3359031) (lf 16241279066)))) (node (node (node (node (lf 40133852274697) (lf 15435956326) (lf 40133852274697) (lf 40133852274697)) (lf 7315365933) (lf 14832804051) (lf 3162439)) (node (lf 1543675923) (lf 16443220149) (lf 1585320401323098192) (lf 3539321)) (node (lf 85232590957988797898440714) (lf 1441187618913452064) (lf 1657386792259289136) (lf 15369224222)) (node (lf 319523) (lf 7315529805) (lf 3293453) (lf 737344))) (node (node (lf 15944059559947) (lf 96768768688294) (lf 1540279456911376406) (lf 3473751)) (node (lf 1237015) (lf 35737953558581) (lf 1908965) (lf 9664413712)) (node (lf 121506572230805) (lf 56630151028807) (lf 13724918087124272316468) (lf 917539)) (node (lf 30239724216359) (lf 1504246261309030414) (lf 3408159) (lf 917571))) (node (node (lf 43433863536651) (lf 97318524493969) (lf 66526963769429) (lf 3162467)) (node (lf 12282224791) (lf 101716906541208) (lf 62129454243881) (lf 10201284632)) (node (lf 87421577519247) (lf 1646665) (lf 745531) (lf 133052584837166)) (node (lf 3288670247) (lf 62127843434513) (lf 3309867) (lf 15369683030))) (node (node (lf 82209907429036952849072140) (lf 1482805) (lf 6107586587) (lf 3375473)) (node (lf 7969714099905612644488) (lf 1548349) (lf 130307900137643) (lf 126454307012636)) (node (lf 18143888220177) (lf 14564270217) (lf 3252619) (lf 12482773050)) (node (lf 1400875) (lf 102158438020455122562727954) (lf 3522871) (lf 15435874400))))) (node (node (node (node (node (lf 1171593) (lf 15435874405) (lf 1171593) (lf 1171593)) (lf 129205167055019) (lf 1744981) (lf 3408193)) (node (lf 97316510998665) (lf 7852204085) (lf 53332555817037) (lf 3539313)) (node (lf 1269787) (lf 35738221912093) (lf 129207784521898) (lf 10603487262)) (node (lf 53330676293661) (lf 58829174317131) (lf 3326211) (lf 12483035194))) (node (node (node (lf 11342651529) (lf 15704457322) (lf 11342651529) (lf 11342651529)) (lf 12685025453) (lf 14564368533) (lf 3342667)) (node (lf 5570224147) (lf 1396146124410372118) (lf 106993846205060452603936802) (lf 3383707)) (node (lf 1286173) (lf 680003) (lf 7718199347) (lf 10604183582)) (node (lf 434217) (lf 14832738507) (lf 3391763) (lf 15704342592))) (node (node (lf 112710479126669) (lf 35737416622125) (lf 118761685926086) (lf 3391835)) (node (lf 30238650327059) (lf 66524279136297) (lf 1612345848116297798) (lf 133050571571216)) (node (lf 8117414157133615939724) (lf 12027736550504451858498) (lf 66527500640313) (lf 11677466670)) (node (lf 11745435815) (lf 114363102478534) (lf 3178789) (lf 13825212494))) (node (node (lf 13892722831) (lf 1466419) (lf 119311441764505) (lf 3457383)) (node (lf 1253401) (lf 3959840811) (lf 108807751456828358694338600) (lf 133051108442136)) (node (lf 1318945) (lf 7047094345) (lf 1941725) (lf 113261912113206)) (node (lf 7046897705) (lf 62127843385361) (lf 3506479) (lf 14362280022)))) (node (node (node (node (lf 1237135) (lf 917605) (lf 1237135) (lf 1237135)) (lf 3288703019) (lf 7852466261) (lf 3522881)) (node (lf 114910844690577) (lf 12416622771) (lf 53332555702301) (lf 3342709)) (node (lf 50029859676187) (lf 103916399599773) (lf 15906726061) (lf 10603724830)) (node (lf 53330676293649) (lf 13826097355) (lf 3482023) (lf 128655343566906))) (node (node (lf 110512261177481) (lf 1360113478899417126) (lf 9003002018649834406036) (lf 3490127)) (node (lf 15944596496403) (lf 100617327796375) (lf 133056343867619) (lf 95667175669776)) (node (lf 85837127537679366701088780) (lf 1679561) (lf 133605898215603) (lf 524323)) (node (lf 1482921) (lf 15906513101) (lf 3375385) (lf 13825065027))) (node (node (lf 1171471) (lf 62126769446959) (lf 1777753) (lf 3375457)) (node (lf 10256777044238889312274) (lf 66524816023593) (lf 127558852821190) (lf 95667712540696)) (node (lf 1288047087694594070) (lf 127008023060679) (lf 1693419987324829752) (lf 11677679662)) (node (lf 15503532199) (lf 113813011087502) (lf 3309861) (lf 128656685744206))) (node (node (lf 11745353871) (lf 92487031319405306755432466) (lf 119311374549144) (lf 3309929)) (node (lf 31337759285257) (lf 103916399648923) (lf 1925227) (lf 100066027552796)) (node (lf 53328528793629) (lf 14027399367) (lf 16443613373) (lf 12214640694)) (node (lf 15637749927) (lf 114912858284177) (lf 3309875) (lf 15435874394)))) (node (node (node (node (lf 1630359) (lf 983141) (lf 1630359) (lf 1630359)) (lf 4094042157) (lf 7852433429) (lf 3227973)) (node (lf 7674638256168252850316) (lf 12685090997) (lf 121510263619740) (lf 3449251)) (node (lf 32437673615371) (lf 12684992669) (lf 1657386792527921232) (lf 10603937822)) (node (lf 88521223381137) (lf 7315497035) (lf 3211529) (lf 548928))) (node (node (lf 5033287691) (lf 97318524510375) (lf 47834326425623) (lf 3391829)) (node (lf 99516339658901) (lf 101167352037526) (lf 893029) (lf 9664225296)) (node (lf 121506840682651) (lf 1876173) (lf 133605831098546) (lf 786467)) (node (lf 1876149) (lf 1695823) (lf 3244315) (lf 827459))) (node (node (lf 43433863553039) (lf 62126769446953) (lf 53332287348761) (lf 3490145)) (node (lf 12282175639) (lf 101717040857256) (lf 1908841) (lf 10201096216)) (node (lf 88521357615255) (lf 14430101703) (lf 942139) (lf 126455514972206)) (node (lf 15503646887) (lf 62127843434569) (lf 3309863) (lf 14362034262))) (node (node (lf 927837191354318991) (lf 133603213631667) (lf 51133398212635) (lf 3309933)) (node (lf 119307817394313) (lf 103366643826842) (lf 7181262891) (lf 117658213859356)) (node (lf 35736342749201) (lf 15638077641) (lf 3195139) (lf 12214730806)) (node (lf 15637881001) (lf 47834460741651) (lf 3424567) (lf 983130)))) (node (node (node (node (lf 1188989886728896521) (lf 133056342933606) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 7315234829) (lf 16443416787) (lf 3211591)) (node (lf 1812111379) (lf 1499191) (lf 1585320401323098144) (lf 3187075)) (node (lf 102815008792731) (lf 1441187618913386528) (lf 1990771) (lf 126454441230366)) (node (lf 352291) (lf 5436448781) (lf 3211535) (lf 786496))) (node (node (lf 24740957921293) (lf 96768768688270) (lf 1540278906820018198) (lf 3490135)) (node (lf 17044108140563) (lf 66524279136309) (lf 1941733) (lf 9664462864)) (node (lf 121506572230797) (lf 56630687899719) (lf 13724904574675183108148) (lf 16241279011)) (node (lf 56628540203047) (lf 1504245711217672206) (lf 3440927) (lf 16241279043))) (node (node (lf 43433863667727) (lf 97318457409704) (lf 66526963769417) (lf 3309923)) (node (lf 14429708439) (lf 1531963) (lf 66527500755017) (lf 10201333784)) (node (lf 87971601793174) (lf 5436416071) (lf 1702423338423107642) (lf 11677925422)) (node (lf 3825541159) (lf 62128917192781) (lf 3326251) (lf 126458199326806))) (node (node (lf 82209907429036952849072136) (lf 3825639475) (lf 6107521051) (lf 3441009)) (node (lf 7969822190145161576596) (lf 35738222026805) (lf 129207851638955) (lf 128653330300956)) (node (lf 35736342732825) (lf 15638012041) (lf 3260675) (lf 12482797626)) (node (lf 90068884532266470469812234) (lf 133605092925651) (lf 3244349) (lf 15704342624))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1a417c4b70a15 0x1ad2418c25104b2 0x20ce41886af049e 0x145c28e82190a15) (w 0x20de1ec83b8906b 0x20d628b84b71069 0xe3441cc3750671 0xf2a41dc3cf079a)) (q (w 0xe4c1c6883507a2 0xf3c1b783ca907b 0x147412c86c8907f 0x131a420c3d107de) (w 0x21041e688438676 0x1a04333883d0672 0x210606c844a907b 0x21161c683390692))) (q (q (w 0x8c2423c8330a39 0x1a9c331484980a6 0x16ea426c6051097 0x2146302884f8d4e) (w 0x1a5c2f14853829e 0x8bc42bc66510ab 0x1d7c0df84cd10b3 0x201242dc8210ef6)) (q (w 0x1b8242ec7fd09b2 0x218626c885f88c6 0x1b92431c6a70c09 0x2196415880108c6) (w 0x1e540bd811b029d 0xf2a433c7f70e4e 0x21ae036886987da 0x199c2a5858f0d31)))) (q (q (q (w 0x20143b684c7058a 0x164c307486d8ffa 0x1ff2437c3210c1f 0x183242fc82110be) (w 0x21c62e183210b22 0x219c439c10705ed 0x18142ca85bb029e 0x5ec16182590642)) (q (w 0x1dec39386e90d92 0x21d634b869490cf 0x21e62a588778c12 0x5ec16282590642) (w 0x118c36686d10d52 0x19fa43dc86709b2 0x147443ec6950d2e 0xb1412c854b10ff))) (q (q (w 0x20143b686bf10ba 0x217c1e883ef10f6 0x3c06f84d5079a 0xce4432801501c6) (w 0x2f4280838d108a 0x111c225852d0a52 0x14e4260844f06ae 0x21ee2a085650ac2)) (q (w 0x5cc35f82590641 0x37c1e6871907de 0x46c3c34881801e 0xe3444083389107) (w 0x221e1ba8470910b 0x14041e38529088e 0x2202444c5410ac2 0x13041c6833905a2))))) (q (q (q (q (w 0x222e25584ce9103 0x223640084d710ba 0xf34447c00f0895 0x224e1bb837b1123) (w 0x19c3a888330461 0x112c41d804f00e6 0x158428181fd1102 0x1a4c2ca85e11002)) (q (w 0x154434a858d0c12 0x1b7c1688539111a 0x13042a0880510f6 0x221422648819112) (w 0x163430488810a52 0xb4444485510d2a 0x150429c84c10dbe 0x2234402880110f6))) (q (q (w 0x221606c844c9103 0x2114234c4690671 0x22142948501071a 0x21162a085610982) (w 0x1a4c44ac6a70bc1 0x1b3c26c85490462 0x13643ab48978dc2 0x178434a82310aa2)) (q (w 0x181430485950b1a 0x225c0c682d10642 0x1ba40608866912f 0x20cc44b877b0e4e) (w 0x54c4278692912f 0xb14060817b0a9a 0x20ac3bb87230dca 0x1c400882b9112e)))) (q (q (q (w 0x110c027807300ce 0x225e29c84c11076 0x226634a86970ca5 0x22762a6889b8946) (w 0x1ddc39182c502f6 0x5ec251489f9056 0x136412c851c9143 0x19fc450871f0d5a)) (q (w 0xb442a848a38ca6 0x154638f86cd09b2 0x1e32452c4d90a91 0xbdc45287ef0236) (w 0x16542dd814f020e 0x15440bd88a10c9e 0x219c451858d0d2a 0xe041e883ef113e))) (q (q (w 0x2f400480e301be 0x14e429688970896 0x133c440887b0aca 0x15041c683391126) (w 0x7f442288890982 0x20ea2a8c5610a06 0x20ee223844d001e 0x15462a084c10aa2)) (q (w 0x54c433c84f0c9d 0x1c22440c8a110f7 0x228428e806d049e 0x1634329867f1146) (w 0x222626c88a50d2a 0x1fdc44bc55d0f29 0x1c5c2ae870c913f 0x22a63538692914f)))))) (q (q (q (q (q (w 0x13042a885291075 0x21d445245518a82 0x1a9c327483b9146 0x22ae42586929147) (w 0x22b626c88a5098e 0x22be3f9855d0f21 0x1fbc458c55d0f19 0x20741f486c09167)) (q (w 0x186432685ce916b 0xc8245bc32d0356 0x199a45cc54d10ee 0x93c42d48bb8b1e) (w 0x154245ec82b0ebe 0x15743c1455186ae 0x6fc103874c917f 0x22fa460c76904f2))) (q (q (w 0x441e648c384ee 0x13542678377118b 0x218c2f048c78696 0x23262a0840090c7) (w 0x22a42fa48cb8aa2 0xb14150854b1153 0x230c13387691182 0x14dc46387df09b2)) (q (w 0xe343eb83391196 0x14e426085010a06 0x1f8c3f385430a82 0xad2460c5610aa2) (w 0x118c15d86db01ae 0x230e26c88a50a96 0x13fc465c00f079d 0x233417a88be919b)))) (q (q (q (w 0x132419d81bb0572 0x1a4c2ca8663098e 0x22fe26c84a51186 0x1d343c1820705e9) (w 0x198c26481bf0aba 0xb142a586930b2a 0x230c45f87689187 0x14ac3ef84d90fae)) (q (w 0x1f8c46084a50956 0x14e42a887e70fb2 0x118c45045518aca 0xf1c371872107a2) (w 0x22fe22280db01c2 0x132c19d8011079d 0x230626c82b90376 0x1c84027818d02a5))) (q (q (w 0x36c07083cf0dc6 0x198c46080bd088a 0xaec15a48c18b76 0x193c34988bf0a96) (w 0x22fe26c88c10b2a 0xf1c0e6837709d9 0x206c1aa84d5099e 0x208c29c84c1117e)) (q (w 0x13b245fc7ff104e 0xf1c1bb88c183de 0x230e1aa84d5099e 0x19c03983d1108d) (w 0x19fc1ab83cf078e 0xb142a586950b1a 0x14e429b88bf0eea 0x230c40d882709b2))))) (q (q (q (q (w 0x154441184c10fc2 0x3541e88888917f 0xf1c227837508e2 0x2226223844d079e) (w 0x112437180db0ee9 0x152c2278463058a 0x127a467c4d9114a 0x1174242872102f6)) (q (w 0xf2c361832d00d6 0x20d41e883e907c6 0x19742ba86130ce6 0x194c33f84c70952) (w 0x1a542ca858d0cc6 0xce41c988cf0d26 0x14b4444833b0692 0x150428f8539117e))) (q (q (w 0x1ffc40587bb0e76 0x230c40d882709b2 0x154441184c10fc2 0x20e241ac5510fe2) (w 0x22fe1e68889874a 0x230e223844d001e 0x113c1f4883b1035 0x4422586c309aa)) (q (w 0xf34007806700e2 0x1a9c33e483b874a 0xd5c41d8390919f 0x209c4118539106a) (w 0x20d62a887e10ffe 0x1b0c390818f1101 0xce423883ed01aa 0xf1c02783d106ea)))) (q (q (q (w 0x113c05e88c3079e 0x14a41aa8447089a 0x1ffc3f08835095a 0x15462a084c10aa2) (w 0x6ec0e982330eb1 0xb1426b877509a6 0x22942a685491036 0x16542c685e10d2a)) (q (w 0x964251864f0ca6 0xfbc19c4835831e 0x1b0c440c3ed1077 0xf1c02783d1106a) (w 0x230e29c84c1079e 0x173c0dc820d0355 0x186415b8585039a 0xb34270832d0eea))) (q (q (w 0x206c0f382bb058a 0x15342a483f5017a 0x1a5421c843d114a 0x194c2ca858d0c72) (w 0x1b0c0c784a30c9e 0xdbc19c839307da 0x1cec29c84c107a2 0xcec22a880b0f76)) (q (w 0x83400983ca841b 0x150c2a087f11186 0x1ffc41384551046 0xd6440d420d8aa2) (w 0x1a4c461c8a50b0b 0x22b42c248d18a72 0x184c2ba865d0952 0x14e41f183df065a))))))) (q (q (q (q (q (q (w 0x202c3dd873b0a3e 0x1a5446145858676 0x161425186530b1a 0x165431c843907ea) (w 0x1154411853911a2 0xcec2a887ff104e 0x1c8400b81628b0b 0x1fc42c2816702f6)) (q (w 0xf1610687ff078a 0x19c36183e91069 0x75c3ba4585809e 0x153440d82c509a6) (w 0x194c2c68695114a 0xddc361818f0946 0xf441d2833907de 0x14e42608585079a))) (q (q (w 0x20d61d283908b0b 0x150410683c50b09 0x1ffc41384551046 0xb1444e420d8aa2) (w 0x1b043b983c5831e 0x1ddc1e286c48b0b 0xf1622a8585115a 0x21b6400885d10d9)) (q (w 0xf1445e8207113d 0xf441f682b910da 0xf2c0fe84a50a56 0xce41c685050a02) (w 0xd3400c80170026 0x14e4260833b06b2 0x216a1e2c5610a82 0x14141e781fd00e6)))) (q (q (q (w 0xf0c1bc801a90b7 0xf0e2c985c486f3 0xbd444b486d82a2 0x225e2b287f709fe) (w 0x22f444b81fd0a05 0xce41bc83cd00e6 0x1584260885b071a 0xae441582590a82)) (q (w 0xf341c6883a86f3 0x19d241dc067079e 0x142c2e5885b8d22 0x216c30b48978356) (w 0x87442dc32d0a16 0x128428d8451090e 0x193c33e831f0946 0x19642d148bd8c0a))) (q (q (w 0x146c04086850b47 0x69410e821b0042 0xc8418f82850612 0x87c04041a584b2) (w 0x146c26e850b0042 0x163c2d08681107a 0x17fc33a81a50c16 0x185c2bc857d0b2e)) (q (w 0x121c244832d0c2a 0x128c250845708a2 0x9641f4855d0f82 0x4ba0d2c817031e) (w 0x3b4077843b08fa 0x104040802108ae 0x19d4184850b0912 0x15e42be85970bfe))))) (q (q (q (q (w 0x8740d585c90b96 0xc8418f84dd050a 0x1a04306851d0a36 0x163c2c885b90b42) (w 0x194432a86570b16 0x22f42ca8639034a 0x9641f4855d0f82 0x3be3a08817031e)) (q (w 0x8ba097c2070485 0x1d7c3bd81a5837e 0x14dc0fe820704ee 0x165425285e10a06) (w 0x1e543e088bd01de 0x63c12c83e90aba 0x7f417c40ef902e 0x17840a88231020e))) (q (q (w 0x1d7c45e85950b76 0x13c03880730e4e 0xd742ae879501de 0xe3420087f70672) (w 0x63c40b87c10862 0x22f2077c3e904b2 0x1fdc19f8231112a 0x1cc00883790ebe)) (q (w 0x2334252852b009e 0x141428083cf03fa 0x63c12c83e901de 0x20ac41088050d92) (w 0x20ec2b287c1102e 0x8342b08551078a 0x2292077c4c10a82 0x136412c83e910fe)))) (q (q (q (w 0xde613b82b48437 0x1e44372877701ae 0x157415d82d1058a 0x194c2c686950a9a) (w 0xb1415b877688a3 0x1d6c12688b90576 0xf3400780730022 0xf4422884a289bb)) (q (w 0x115429c821b09ba 0x9dc4584451831e 0xb4437080d7056a 0x163434a854d0576) (w 0x22d42c284a30ca6 0x63c22a853908a2 0x1fcc10d87ee88a3 0x20ec29c845508a2))) (q (q (w 0x86e2608541078a 0x46c0fe82f90f0d 0x5dc0a88231020e 0x1c403987190ea2) (w 0x14741e883cd009e 0x16342dd85e10cfe 0x96434986950b2a 0x8bc44a867c88a3)) (q (w 0x140c1e881fd0a3a 0x442958751079a 0xadc15a81bb03a2 0xb1436f876d01ae) (w 0x22942a5845b0576 0x1ff43f4825908a2 0x14e410d8801111a 0x86e1e285610aca)))))) (q (q (q (q (q (w 0x5ec0a8810705f1 0x8c435681fd08a3 0xf441e6804f00e2 0x137641986af0a3a) (w 0x81c281852b05e9 0x15842ae86b309ba 0x1af436286bf0aca 0x16342dd85e10cfe)) (q (w 0x152434986950b2a 0x1b14360845509b2 0x14e4077821b0d7e 0x8342a883c51076) (w 0x13b2077c4c10a82 0x133c26a81ef118e 0x13041e280ef0956 0xc82077c551041a))) (q (q (w 0x1224380420d849e 0x1a0c2e0421b8fe6 0xcec21c43c58bca 0x1e1a26ec473079a) (w 0x81c38645518aba 0x15743f945798e12 0x16162ae87e88afb 0x1df22c5c47902a1)) (q (w 0x3440b145bb8aba 0x1c3c36a80730bff 0x59c0bc818b1062 0x1ad41f484a30a3a) (w 0x194c33f834d1076 0x136445286950b1a 0xce43d485390f4a 0x1e9c2b08501071a)))) (q (q (q (w 0x1eb422a84c10a82 0x8d233ac0ef0f3e 0x13c2ca87470bc2 0x6e41e686930406) (w 0x7bc1bb81bb0a92 0xd2c26784d509ae 0x150c29c84550cea 0x140c0fe87ad0f3e)) (q (w 0x1584280838d0672 0x13042a080ef0f4e 0xfa40c584a28ceb 0x20f441d86b4907b) (w 0x229434a858d0ca6 0x133c36a87a508c6 0x1e6c1a48893108a 0x14041c683390cea))) (q (q (w 0x15042b085390982 0x1e7c3d387ad0f52 0xbd42dd467581de 0x22041e345bb89fe) (w 0x1d412045bb8b76 0x5e412288310e1e 0x1ad41f484a30a3a 0x19fc26481bb0b76)) (q (w 0x16542c686630ca6 0x22b434986950676 0x129429c84c1114a 0xd5c22345bb89b2) (w 0x16ec22784550f36 0x12ac294852b0f4a 0x1ea43d6879d0cea 0x1594077879f0f4e))))) (q (q (q (q (w 0x156c3c240ef8a82 0x46c0a845bb8ab2 0x20c645f83ce8ceb 0x73426981f70565) (w 0x20f626c88469077 0x21160bd81770d7d 0x1b6c24481910ded 0x128422a84630fae)) (q (w 0x1472423c1670946 0x19f419084a30a8e 0x134a2a3c6050c9e 0xd543f7488d83aa) (w 0x1a7c2f548938fae 0x22c607081648bd7 0x112a45cc2c50541 0x198a45ec36f06ea))) (q (q (w 0x230e28b88bf919e 0x153c463c87d0a31 0x23461e28150919b 0xc740a882fd10e5) (w 0x16542c786050b82 0x54a2f0c5e10bca 0x2222469c1750182 0x1a4430b48d58836)) (q (w 0x23660e984d091af 0xc7c46dc85102a5 0x237e189877c91bb 0x195a470c2d501f5) (w 0x239630688e38cb2 0x18ba473c6830c59 0x23a62f3862f8cb2 0x1282475c58d0bed)))) (q (q (q (w 0x1a9c32248ed90ce 0xf1a477c64f0c8b 0x119c23448f186aa 0x17962c785e488d3) (w 0xa92479c60b0466 0x1a9c2fa48f58576 0x23e643b854c91ef 0xa9447dc8f70c09)) (q (w 0xa942c885fa91fb 0x1a5c31d48ff8b86 0x10f4480c5bf0c77 0x241635386389207) (w 0x23ac2df49078d26 0x14742c986869213 0x24362f182329217 0x1f9a2c9c5930bd1))) (q (q (w 0x243e3cd8769058a 0x1dea488c1d30571 0x244e3b6876908aa 0x170a48ac9050c9d) (w 0xb1440245c38b22 0x128248bc76d0f3e 0x17b22c8c5910cae 0x16062e6826f0b02)) (q (w 0x174248cc6130659 0x14ca2c4c1ab0b12 0x246e25d85d18982 0x247611988950c9d) (w 0x8f248fc8e5063d 0x81c2824921840e 0x249603a81649247 0x18a2493c4ab0a05)))))))) (q (q (q (q (q (q (q (w 0x24ae32789298d4e 0x1a94323492d877a 0x24be1a483cc8c8f 0x1702498c6650995) (w 0x1634498493391ce 0x24c645d863c8b1b 0x54a2fbc8550bed 0x15743f848559206)) (q (w 0x18aa3c7c5bb0f1e 0x74c26949358d2e 0x24e60e98242926f 0x54a49dc4d90995) (w 0xf140a9493d90e2 0xe941f8493f8466 0x25061e683cf06ea 0x14744a1c58f0d01))) (q (q (w 0x1d3422a875e928b 0x145c43e854e928f 0x252e1ac83cc9293 0xb6616d81af05b1) (w 0xf3a16dc24d0641 0x57a4a6c3cd106a 0xb5a4a7c0d50322 0x1fba4a8c1ad0366)) (q (w 0x25563b58953837e 0x7f44abc26705e9 0x256e1ab83ce92b3 0xf321c0c1f70701) (w 0xa5c17b495d87a2 0x17dc11a495f851e 0x258e34f857292c3 0x25960d580050b8e)))) (q (q (q (w 0x15324b3c4d70a95 0x1ac359453b8a76 0x1af24b4c7810e1a 0x118c2a6496b80c6) (w 0x25be21380ba92db 0x25c61188863063d 0x15ce2ba85730009 0x15d62ca85f50545)) (q (w 0x153a2cac0170799 0x1ba2454c2a51152 0x1d1a4b9c2c3058a 0x15324bac743058a) (w 0xb244b649778592 0x25e60df84cc92db 0x58a257c4bb095d 0x163c2fc497b80e2))) (q (q (w 0x7f4284850292fb 0xc8447d88b892ff 0x260e16283209303 0x18a24c2c4d90a9d) (w 0x163c30548cf919e 0x261e00c82408b1f 0xc842c7c58f0d01 0x262e162870e9313)) (q (w 0xa8a4c6c4250a89 0x264618e898f91f6 0x264e1118227047d 0x199a4cac1eb047d) (w 0x1a7c311497d92fa 0x265e26b854e8c47 0x26663ad824d0d89 0x26624cdc22d049e))))) (q (q (q (q (w 0x241433e49999066 0x267e16487ac933b 0x19924d0c3490895 0xd541e749a38d2e) (w 0x5400c844c934b 0x26a62118338934f 0x9924d5c0710f31 0x235422549ad8366)) (q (w 0x26be1ab844c91ab 0xce24d8c1ad05b9 0x116c2a649b3883a 0x98c0d68260936b) (w 0x132c4be82a484c3 0x25f603a83ce84c7 0xa8a2f4c90b0bd1 0x19fc28e490b91d6))) (q (q (w 0x144b18612936f 0x12942994963865a 0x26ee13b82b89373 0x6ec4dec2bb0565) (w 0x270613b82fa937f 0xce2256c4bb0959 0x127a017c1b1005e 0xfa4251491f923e)) (q (w 0x271632c86849387 0x127a420c4691081 0x23ec19049c788ae 0x14c35849c98546) (w 0x6aa4e6c7431397 0xa0c29285818b02 0xeb41da8094939f 0x53c480843a876b)))) (q (q (q (w 0x274e433849e93a3 0x14da4eac0c3029d 0xdbc26949d784ee 0x12ac298436f86ee) (w 0xa8c484815293b3 0xa54296854493b7 0x23e647c831c93bb 0x10f44efc9150945)) (q (w 0xcb446b863293c3 0xfd44b143eb87d6 0xa7417a463387f6 0x219c251429d852a) (w 0xf6c46bc15110cf 0x226c2a749e380aa 0x113244dc4d908c6 0x3bc29a49e586aa))) (q (q (w 0x26564ca824293cf 0x15744f382770e89 0x143428049e98ab2 0x6540b149eb871a) (w 0x195a4f7c06b13db 0x270c41e89c5938a 0x1d1c35783e9031e 0x27ce06889ee93e3)) (q (w 0x5824fac2770a65 0x5ec384806b023e 0x15743a249f782ce 0x128c49583b893f3) (w 0x1abc0c7874693f7 0x55423e843e93fb 0x18b434185c10c7a 0x280648482a293ff)))))) (q (q (q (q (q (w 0x11f421d4a03829e 0x1a9c2e28639029e 0x171632d864f0c22 0x219c0a74a05819a) (w 0x28261ec8516940f 0x334481c903029d 0x131c26c875a9417 0x283e1ea84a2941b)) (q (w 0x284632f84a9098d 0x13e4509c5410a61 0x122418986ec89f3 0x72c16a82b6942b) (w 0x2816502849e942f 0x25404c81970099 0x186e30d832c9433 0x3a40b380ff0d9d))) (q (q (w 0x287606d86ce9437 0x136426388ab0a9d 0x17d250fc7570eb6 0x230c26345f59146) (w 0x153a461c4d91147 0xf644a44a218592 0xf64451494989b2 0x196431f48a389b2)) (q (w 0xd04451875a8c7f 0x21f428b4a238a12 0x1d5c3ad84d9114a 0x17f630885fc90fb) (w 0x289622380170891 0x289e1e58013078d 0x232e4d783571195 0xcec3a180e30899)))) (q (q (q (w 0x1d7c4a488a30592 0x119c3a587510d9e 0x252651288cb089e 0xf3c19d88c30ebd) (w 0x289c1e883f100ce 0x1d6c3ab83350a12 0x1d2c511875e9187 0x1d343a887571186)) (q (w 0x150429884a51292 0x13e428487570eb6 0x1d6c1ec887c89f3 0x145c4e2849c90fb) (w 0x25262fe82a69187 0x13e4509c4ab1425 0x1abc035870889f3 0x28a61ec851a9447))) (q (q (w 0x13e4515c50d0671 0x5415a44f98eaa 0x10e2517c2b3145b 0xf641a08517133a) (w 0xaec05e8a1a933b 0x19542a7843b0946 0x1a0434186990c7a 0x289c1e88a1b8a2e)) (q (w 0x1d344a3899d0e96 0xce41ff84210836 0x1d6c3af84d90a1a 0x13e41f985090eaa) (w 0x14fa518c7510eae 0x12a44568a1f050e 0xf3432f868d0676 0x1abc30c80670c9a))))) (q (q (q (q (w 0xf8c1f483df065a 0x1d4c394874907a2 0x1d2c50d875b0eae 0x1d7c4a384d9133a) (w 0x1424277851f0eb6 0x106c210840707e6 0xea419c83ff0e9a 0x28c43ab84f90eaa)) (q (w 0x3340a74a1b8ea2 0x197434f86129463 0x19343464613865a 0x28ce196853f0c32) (w 0x134251ac4d9098d 0x185c1964a37839a 0x28e63aa8a2a8c2f 0x28ee267801909a1))) (q (q (w 0x13b451ec359099d 0x28f62558a3c947f 0x28f40f7835909a9 0x135c51d4a3d947e) (w 0x28f62558a3c947f 0xcec341863d0871 0x7bc28b84d50d02 0xf6451d84d709da)) (q (w 0x1d344a38a3d0e96 0x14243aa8a3907fe 0x286c25584f907e6 0x230426a44f98eb6) (w 0x13e43a84681899e 0x136c3268a1089f3 0xfec00286330b06 0x18e441b84390712)))) (q (q (q (w 0x196435386690c52 0xd0424e86570c9e 0x245424e463987b2 0x18641964657887a) (w 0xce41c688ca8c33 0x11d441b48c18eaa 0x1a5c327862b093a 0xf6433186650d4e)) (q (w 0x26de10c89b69197 0x19cc34a850b0d2e 0x14e434f854910fa 0x129425485310cba) (w 0x147c3a987290e92 0xf643ab84d909de 0x232c263450b8eb6 0x19ce3ad875709b2))) (q (q (w 0x142c339833b1109 0x1d2c512844f08e2 0xce41c987511182 0x27c234ac75f0eaa) (w 0x1d5c1c68a2707da 0xd04285867290fb 0x1d5c4a3887d0e96 0x1d3c3af875b0726)) (q (w 0x1d3c34a87510e9a 0x216a285c7550672 0x63c51146958432 0x18c0b1487d82f6) (w 0x1abc508c0df1183 0x59c0bd818f0e12 0xeec49584a09437 0x288e1ed817900aa))))))) (q (q (q (q (q (q (w 0x128451cc4750775 0x1a0c2e08150947b 0x24b4251462d8c5a 0x1bb64fb86ec925b) (w 0x10ba4fbc0cd0545 0x27bc3674a418172 0xfa407480bd0d5e 0x18f424e849f087a)) (q (w 0x199c35386830c9e 0x136450f84c70cc6 0x2812074c7570eb6 0xd04339466382f6) (w 0x27a43a146678eae 0x198e3a387510cc6 0xf44168818d1135 0x27cc19d83cd0d9e))) (q (q (w 0x198c38480e900d6 0x1d444f887470e9a 0x27e2074c7570eb6 0x3a42418571142a) (w 0x1d444a386670e96 0x1d7c27c8531094a 0xe3c28040e98e9a 0x142c2a080e88cc7)) (q (w 0x199e506875681d3 0x1d1c4ba82d11439 0x1c2651280e88ce7 0x27a62a788770639) (w 0x1b3c17e82d1031a 0x113c21184690ae2 0x1d443a384d90e12 0x1d5407485410eb6)))) (q (q (q (w 0x1d7c285833509f2 0x24d433240e98eae 0x3a6074874e8a17 0x20da332c3d10a39) (w 0x135c2a447098682 0x24d63af8a3b128e 0x3a24f7c355088d 0xd6c49a49f19426)) (q (w 0x20dc31486a70d26 0x1d6c3aa86810676 0xe3429885390e96 0x1d543a889f10672) (w 0x3a425585010706 0x241c21c40e989f2 0x18a602a815089f3 0xc82353c33b0779))) (q (q (w 0x13042a249358586 0x144e25f85128a8b 0x13b2275c4bd09d5 0x13044c644ed897a) (w 0x277626089dc931b 0x139229ec4b90a79 0x12e429f44e5896a 0xd1e19183468a7f)) (q (w 0x7fa1c5c3250715 0x12d427341ff833e 0x9be0d0826e89cf 0x70a1fec32707f9) (w 0x6740e041c3833a 0xd1619183448383 0x129a1a1c3230685 0x68c25444a78346))))) (q (q (q (q (w 0x27c606b8a168953 0x18ca4e7c4b9139d 0x160c0024633864e 0x161e2c380048b07) (w 0x122bbc5770009 0x15fc002457b8af6 0x2b62d380ac800b 0x6aa2bfc5c70355)) (q (w 0x172c0d545a78b92 0x17262e681aa8b8f 0xa320d5c5cf0355 0x1854196428d8be6) (w 0x106631b8418865b 0x16e22afc6a30abd 0x1a9405645b98d4a 0x10663528418815b))) (q (q (w 0xa322d8c6970b61 0x1a0c2d0428d8d2e 0x16ce32c85b28b43 0x16d22d2c6110b49) (w 0x1a7c32e45b58c22 0x173634f861c8b97 0x17622e7c69f0ba5 0x1a842bb45d38d3e)) (q (w 0x169e35085a68aef 0x15ea196c6a10659 0x1a442e3457b8d22 0x176634886168b8f) (w 0x1722002c67b0009 0x19342cc45c98cf6 0x1676326859c8b33 0x18822d5c64d0b55)))) (q (q (q (w 0x19342c145f38c9a 0x184632686188b07 0x177a2cdc6030b35 0x180c2f845df8c06) (w 0x161e30185868be3 0x12a2253c329094d 0x12cc25344a98652 0x12a625984a8894f)) (q (w 0x2772258c4bb0961 0x6844e744b3883e 0x18560bc89e28c07 0x185e22c84530c21) (w 0x1d3a27cc4f91149 0x82a30cc7590ab2 0x187617d82f70446 0x17ba310c58f0a35))) (q (q (w 0x241c21d45ef8b06 0x43c51846378a9a 0x14cc20f85368c9b 0x19762ac87588cb3) (w 0x1a0233dc11f05ed 0x250c28d46838676 0x1a5e43b854e8d23 0x18b41dd469f8642)) (q (w 0x1a8602a83dd0c5b 0x10ea351c2671371 0x13cc28d46a587e6 0x24a402a83dd0776) (w 0x26e630589430c0a 0x11324e7c0c313a1 0x18da4eec0df06b6 0x15543a74637818a)))))) (q (q (q (q (q (w 0x233c1dc49e38eba 0x1a043ab48cf8a2e 0x18de164863693e7 0x13962d3866d09c9) (w 0x1d5419d834113e5 0xc842c7851c8cdb 0x2816009844c93e7 0x247a506c7550371)) (q (w 0xd6c3404a13830e 0x134250bc7550956 0xce250ec4d70376 0x290250fc493092a) (w 0x1d1a520c54107fe 0x12ac2804a1b9436 0xcbc34188369487 0x12ac28086630706))) (q (q (w 0xa1c29f4a45876e 0xffc2984a478a9e 0x291c2a44a498a82 0x292e06d844a948f) (w 0x161a526c5430a65 0x293e1de83b9006e 0x10f405383fd0c6a 0x192c24840a78872)) (q (w 0xdc1c544918bb2 0x24a325c3bd0772 0xe8434a4a518756 0x1a5626c85170a3a) (w 0x127a338c5890ce1 0x295618e8a5391ca 0xd3c445837b088d 0x148c4524a5781d2)))) (q (q (q (w 0x293c3134a598872 0xa542a24a4f8c96 0x29761a984d494b7 0x297252fc4d71115) (w 0xcec52f4a6183ae 0x24144a184390a2e 0x264252fc64f0caa 0x265c2694a63819a)) (q (w 0x284e1818a12932f 0x12ac29885610cc5 0x291a532c0e9065e 0x11cc1fa849d1132) (w 0x285424e4a678aaa 0x14e428486530ae2 0x10e427c899d0c76 0x12a42e5868914ce))) (q (q (w 0xd0426c88cb098e 0x1d6c1ec8a650eae 0x1d742ae8745076e 0x1d3c2ac87590aaa) (w 0xee423a849c89f3 0x18f431d88e70ca6 0xcc420048cb8872 0x15543ae84ab0cda)) (q (w 0xf6446585590eb2 0x1d7c27c83f30eb6 0x19b63a689470e9e 0x232c33683410ead) (w 0x13e41f9875b07b2 0x1d3c4a3874d0ebe 0x29142b6853089f3 0xe14384456d8956))))) (q (q (q (q (w 0x24a42b687570c72 0x1d6c1ec849d0c9e 0x1ca43a487530eaa 0x15543ae89470e9a) (w 0x120c3a785590eb2 0xe9c331456d89f2 0x297a31cc4ab1486 0xd043ab86390a12)) (q (w 0x1d6c1ec849d1196 0x1d341db856d07e6 0x1d642aa875d128e 0x13e4241874f0ab2) (w 0x15b61ad844a89f3 0x291a336c29104f5 0x19e4347882f0656 0x8640f182870b12))) (q (q (w 0x21d428e88a50a9e 0x230c32a86531286 0x53a10cc4d9093a 0x21d4523467991da) (w 0x1a54308867f0d1a 0x136410c8487090a 0x12a41c286129187 0xf6426c88a3119e)) (q (w 0x230c2278a249147 0xd743ab875b07b2 0x1d243a980e914ae 0x1d743ac874f0e52) (w 0xcf450d89fa9197 0x1d4c10c88c308ea 0x15642aa87290e92 0x268c4db421987b2)))) (q (q (q (w 0xcec4518667105e 0x19dc25480d90896 0x118c30886cf0cbe 0x864227845f08ba) (w 0xce43ab839309b2 0x1d243a98755142e 0x232c3ad83d907fe 0x15643ac875f09f2)) (q (w 0x8663a785550eba 0xcf62a182750a65 0x198c274850f141a 0xcbc255834f1116) (w 0x1b3c3aa88408ccf 0x1d5c461835108c6 0x864197835d0cce 0x1d243a9875b07b2))) (q (q (w 0x13e43af83b70e52 0x15543ae855d0e8a 0x8663a785590eb2 0x10e21aec1dd0b11) (w 0xfcc21c44f98682 0x86610c87508ccf 0x15b233bc2770565 0x37c22546cf81be)) (q (w 0x192c31189188e53 0x1d661a8844a8c47 0x594225804f0d4d 0x108c1d68838905f) (w 0x228e2ea81c09073 0x40a461c27b05e9 0x239425148cb8056 0x26764e284a0919f))))))))) (q (q (q (q (q (q (q (q (w 0x11324dbc0c1029d 0x238c2514a0d817a 0x285e13b82f6942b 0x242309c6130951) (w 0x10042984a57808a 0x299613b8a2e94bf 0x299e25485cb0afd 0x29a6035819302c1)) (q (w 0xce243ec87d0e8d 0xd5c4484a6b871a 0x21f643e83cc9123 0x127a536c9c50a35) (w 0xcb430f48999132 0x29c6198849694df 0x29ce12982570b11 0x3a253ac0cd02a5))) (q (q (w 0xe9c4d440e98692 0xddc1bd889094ef 0x1d54255888b0d02 0x278c53cc61906aa) (w 0x10e253dc2190e96 0x297c1f983310d06 0x193c48280ef0a62 0x1d3410c874b0eaa)) (q (w 0x1a02341c4ab09de 0x12ac3aa833106b2 0xf441ac887c94fb 0x1d2c341849f093a) (w 0x29ec3a7865d0432 0xde2341c9e30ea2 0x1d1415d89750ce6 0x194c43a855d0a9e)))) (q (q (q (w 0xde450d849e86f3 0x1d3c3ad875709b2 0x279c05e86a48ce7 0xaec4ba8277056a) (w 0x15642ae854f0e8a 0x193c329890510ea 0x1bb2352c2190e96 0x1bb64fc8747030e)) (q (w 0x127c24e83e90d5e 0x136410c874b0d4a 0x19cc3a6875b0eae 0x1d443af86830e9e) (w 0xf44448467393c6 0x3a607484468d07 0x19c1f7834d0799 0x1d2c53c89468e8b))) (q (q (w 0xe34434487d8432 0x1d14033833910d3 0x63c4ce47458eaa 0x1d1c3a286af107a) (w 0x1d2c07483ff0d06 0x21f43ab86190432 0x19cc227875f128e 0x3a64f187510eb6)) (q (w 0x11aa30cc86f0cb5 0x9e2339c32f066a 0x184434646838522 0x1d1e4e284a28e8b) (w 0x115425147558a2e 0x251e19d895c90fb 0x75c4aec35909a5 0x267620d840292eb))))) (q (q (q (q (w 0x27e624c845f0d29 0x286e267837b0d01 0x19f44258343098d 0x117c22a89f90952) (w 0x297a263c55909b2 0x13bc25580ef14fa 0x8643a58a7b0cba 0x210a32ec74f13c6)) (q (w 0x19c2ac83cd0952 0x1a3452386931096 0x1abc48c86110b96 0x128c4e183d107c6) (w 0x1d2c3a4875306f2 0x121c4f1851f0432 0x1d44074874f090a 0x1d6c32e875709b2))) (q (q (w 0x173426343798ebe 0x121c22f89190b96 0x19c26e44c7890a 0x1a345238693120a) (w 0xf441f186af0c22 0x1d3435284a31386 0x1d5c26c84c706f2 0x12143af875b0cba)) (q (w 0x1d243a9874f090e 0x3a43a882190e96 0x1472074c9e30a3e 0xfa44e18379938a) (w 0x137626c851c898f 0x1d2c3a886ed01d1 0x1d3c07489fd0432 0x3044ed40e98ea2)))) (q (q (q (w 0xfa453689c28433 0x1a9606981628cbb 0x1abe1bd81f509d9 0x1a02376c4210175) (w 0x75425646818956 0x5923a5c2070482 0x17fc385475381be 0x59c0bf816d0da2)) (q (w 0x1d7e26e87728eaf 0x7fa421c3570895 0xc1c01a857f0ba6 0x8cc27a8303050a) (w 0x6ec18f8321045e 0xd6444684d30e86 0x135c27184d90ee6 0x1dbc395851d0a36))) (q (q (w 0x13c425444e38eae 0xa1c2c486610a42 0x229428b84c90a9e 0x6ec0ea877309b2) (w 0x94c12b87430482 0x21d42718245049e 0x183c2c9884b1286 0x196c32786550ca6)) (q (w 0x1d5c3b7872b0946 0x93c1208742850f 0x134c3b944e3848a 0x250c28e84d709b2) (w 0x1dec48984a30caa 0x15743b544f18eda 0x15643ba47578ec2 0xb4430c84a2938b)))))) (q (q (q (q (q (w 0x1b4403185fe93c7 0x5ec0c686b10e16 0x1d8a2ffc167031e 0x17fc27849f9849a) (w 0xf6c4fc87770ec6 0x1d9c3a186b10eda 0x1bc03180110026 0x1d824fec43100e2)) (q (w 0xb443bd4a5f8aba 0x173441e834694db 0x77c2bf877b0eee 0x8c41198211050a) (w 0xd8c3b1831f0642 0x24a44a1807f077a 0x195430785930b4a 0x59c251865b0c9e))) (q (q (w 0x13c3b7872b02be 0x3c225844f045a 0xf6c00989fd0ed2 0x27e43b680710ece) (w 0x14f241ec0630d62 0x3b420c80ad0a4a 0x10c24680b305a2 0x1674308868b0042)) (q (w 0x6ac2e485730b32 0xc41cc83630afe 0xeec108828503be 0x8cc03e807f077a) (w 0x24a418f83210462 0x194430785930b4a 0x17fc251865b0c9e 0xf6c3b7872b0eca)))) (q (q (q (w 0x41c3b1804393f2 0x1ac41f9844f107a 0x4c226844b0ece 0x1db4007807100c6) (w 0x2b64fe8769009e 0x1134227833b1259 0x81c17d40b38892 0x2b4037874281db)) (q (w 0x195426c8944815b 0x113c1ad84a30ee6 0x1d7a1ccca25089a 0x6c32a81d51286) (w 0x113c22080f70946 0x1bb408040f782ce 0x88413281af03e2 0x6400682430482))) (q (q (w 0x1ddc1cc80f70896 0x3de056816302ce 0x113c49486a70895 0x1d0c02b80430a8e) (w 0x9641cc83f301ee 0x1ddc3b687630336 0x58c0b381070ef6 0x1dda021c079015a)) (q (w 0x118c4f140f784b2 0x1d8c36880f70ef6 0x59c02181910eda 0x1dd2021c0ad02c6) (w 0x15542ac8779148a 0x1dac49487770ee2 0x250c28e84d90ee6 0x197432786550a12))))) (q (q (q (q (w 0x1dec3bb876d0946 0x2b40b181671226 0x5412040f78086 0x9144fc87430733) (w 0x14f625585068833 0xe6c1968597003d 0x127c1b3840b03d2 0x153c2a680f30946)) (q (w 0x21d42d888e30876 0x1814304860d120a 0x1d943bd82d10642 0x1da422b818d0ede) (w 0x37c05e876d003f 0x7a63b180d10da2 0x1dda2cbc4890ed9 0x138e3b180ad09c6))) (q (q (w 0x20c20f4c1e9002a 0x26bc1ab844b0836 0x8fc10389c48b33 0x48c3bb824f0e86) (w 0x1dac0c982450ec6 0x1ac405681e902c6 0x1b44231877a8b3b 0x7a40b1876d032a)) (q (w 0xc822d2c6b1015a 0x127c32d860f14da 0x65436885970b4a 0x1d8c2ce81930dde) (w 0x58c0b386b10eda 0x7a63b580ad03d2 0x1d9a2cbc3e90eed 0x2b43b885990086)))) (q (q (q (w 0x7a42cb891303d2 0x47c52f404382ae 0xa1c07b87668b2f 0x1dec3bb825907d2) (w 0x165c37781e9015a 0x270a021c04302ae 0x10c3b540f78c32 0x1ddc16880f68087)) (q (w 0x115c0f484190ef6 0x34436880df0ed2 0x1d8c056804302c6 0x6243b140438eda) (w 0x3dc06886d081ef 0x7a4021816702c6 0x542784043815a 0xfa43b18259002e))) (q (q (w 0x59406f816102ce 0x3de3bb80ad0086 0x2f407b84e3003d 0x1b4406f80150ec6) (w 0x2b4021816501a2 0x15643b5401f8eda 0xb4452a40438eea 0x218c11840ad88c6)) (q (w 0x44c08b858681ef 0x45408c858283d3 0x12844778480850f 0x138e1c6886a8833) (w 0x13c617c829105f5 0x165e212841b0a61 0xbe22cec0650481 0x12ac2cb45a5840e))))))) (q (q (q (q (q (q (w 0x194620d84008bff 0x2152376c9151141 0x1d41e6475f8186 0x140c1d4838e907b) (w 0x1322435c50710ab 0x24ac1dd484d909a 0x11b4198846e91df 0x11be3a28a4688db)) (q (w 0x1a7a3a2c7710371 0x132a34fc24f09b2 0x112a455c54f1156 0x8f2495c1630026) (w 0x43c0a8492d8392 0x1a36346853e928b 0xe5c28b49c58506 0x19a431783d30772))) (q (q (w 0xf221cbc84b0cfa 0xf321e4c35700ce 0x112a4f1c35700ce 0x6ec45449f9802a) (w 0x27f626784d509ae 0xc822f4c5e90465 0x267422548fd91fa 0x14c414a8278948b)) (q (w 0x20d41e642958a6e 0x23541e6483592fa 0xd5c4d7897d11ab 0x291e04a819a92fb) (w 0x259252fc8750a95 0x74c15b4a798422 0x1d406f897c94f7 0x23f616188fc92fb)))) (q (q (q (w 0x112a53ec18d0db9 0x29fe1ab89af0836 0x1352540c1bf0465 0x9443594a8386aa) (w 0x2a1e2e9857e950b 0x29be1918a6f0685 0x24d2544c593045d 0x23544f24935849e)) (q (w 0x20c246ac355134a 0x8ba4d2c41b0882 0xdcc2254a8b90c6 0x23dc150437386f6) (w 0x4c26a4a8d8c0a 0xd3c2254a8f8022 0x2a4e17e89709523 0x13521b9c37309d5))) (q (q (w 0x37415b44eb802e 0x2a5e0df87fc952b 0x252a54cc1bb045d 0xfc4b24a9b80e2) (w 0xea4283403d807a 0x17c356403f8a06 0x14c35c4a9d80ae 0xef254eca9d0e26)) (q (w 0xf7428e4a9f8682 0x1d561ec87549543 0x128a54bca970ed9 0x10ea477c3d911de) (w 0x5e435a4aa3819a 0x24f2552c79f0e1e 0x21145524aa78182 0x276a554c1670136))))) (q (q (q (q (w 0xf641dd49db819a 0x16362c6862a9557 0x1c3a556c3410e12 0x6e2557c79900be) (w 0x1e2c0dc4ab1902a 0x34403781629567 0x8fc008823c956b 0x2ae638e81b8956f)) (q (w 0x6e255dc2010371 0x35c15c4abd8f46 0x3e40b14abf83a2 0x2b0e44c854c9583) (w 0x7b414782a905ad 0x2b161ac801a8553 0x1e6a563c4ab09a9 0x1342564c7a50682))) (q (q (w 0xa5c17a4acb8956 0x7c40f6823c959b 0x2b460ca88c0959f 0x230a569c84b0991) (w 0x10742004ad58622 0x140a56cc53515af 0x2b761018adb8a1e 0x2b7e100899305f1)) (q (w 0x8ea566c28f1599 0x1f42570c1f103da 0x27e2571c3db07d2 0xae400c80111582) (w 0x1b72560c0d305e6 0x1bc2572c7f708c6 0xeea573c7870912 0x645224ae99252)))) (q (q (q (w 0x1bc0b24aeb934e 0xae2577c0df15db 0x25bc07d4af183a2 0x25be06880270206) (w 0x21aa579c30d05e9 0x754120486b840e 0x2bde0e3859c95eb 0x9740e380650475)) (q (w 0x2bee546831a95f3 0x821ccc00f0731 0xf64250436d86da 0x2bfe26c851895fb) (w 0x14ac2574b01849e 0x1c942aa87169607 0x1c5c2ac8720960b 0x2c26122886e960f))) (q (q (w 0x2c2e1bd83711115 0x63c1f4845513f5 0x254356870f0e32 0x1c8c1c783a50756) (w 0x2ae438a8a3b03ea 0x8141ad8a8f001a 0xcec25588a704ea 0xe0c39383590e26)) (q (w 0x19641ad840093f7 0x27ee25589fb0a6e 0xe3a586c8e90465 0x12ac4fd803f06b2) (w 0x28ac2558a48807f 0x27ee01f8a430e3a 0x145c1eb83d308dd 0x18f448289430d26)))))) (q (q (q (q (q (w 0x404366845b0872 0x14c40fb83f30842 0x17fc2a0872309da 0x3400b8a2b080e) (w 0x27ec38a8a3b09ae 0x147c38d87110e3a 0xd64389833b0956 0xfc52185090e4e)) (q (w 0xf4e22d8636807f 0x82201fc353007d 0xd4e299827503aa 0xd4a1ebc32f09d9) (w 0x12ac26a81b30a86 0x8144534353807e 0x13540f783531572 0xd4e01f888b0956))) (q (q (w 0x150c2998275114d 0x13540f7850f1572 0xd4c281803f1116 0x116c368403f8956) (w 0xddc27643538ef6 0x115422d86de8c6f 0x1ba422b88048e37 0x118c36d471b8e36)) (q (w 0x118c36649fb8fb2 0x1c6c4fd87e6961f 0x1b9c22b880293f7 0x9c06c81029623) (w 0xfe01f87249627 0x7be0fa81ef0481 0x20fe1978391107d 0x189a4dbc169136d)))) (q (q (q (w 0xe2e1c581ff0bbe 0x189e0b0800f02bd 0x2114356818f0e31 0x1ddc1ec8766908b) (w 0x27341f68766962b 0x1d9a1f6c74300be 0x2dc238474380be 0xf6425149cd884e)) (q (w 0x21164228aa4962f 0x27120f0c1e106d9 0x344568436d8a4a 0x2a960718af0938b) (w 0x2aa2520c4671481 0x6bc4b74aa9829a 0x124e2498a4092df 0x20d2056c18d0159))) (q (q (w 0x894289483580ea 0x2b460078a049483 0xe3a578c3410995 0x12fc3314b19874a) (w 0x2c760c086f29637 0x2c7e2688a5d09d9 0x18ca338c67109cd 0x74454a4633867e)) (q (w 0x1afc1ee87c69643 0x207c26c882c9647 0x2c9e40c81b8964b 0x153a594c207156d) (w 0x107c2244b2b9132 0x2cb606d82b4883f 0x6e252fc53914bd 0x9c40dc4b2f8976))))) (q (q (q (q (w 0x18062e486009663 0x1da2599c12105f1 0x13642a5435386a6 0x2bc058803c966b) (w 0x161a01ec1330262 0x12ba057c10b0212 0x19412140b19272 0x2ce61c18504966f)) (q (w 0x28ba59dc27705e9 0x5c15b4a2f9662 0x28b65168676967b 0x540e58b310569) (w 0x12b41ad84d2967f 0x4400782b69683 0x2d1628485189687 0xad415b81cd1661))) (q (q (w 0x29e1a080a6968f 0xb2422d80c51151 0x2b345678b2e9693 0x7dc00b8b469697) (w 0x2d1e0e684d109aa 0xc6a5a6c30d05ed 0x20340dc4b4f91e6 0x2d4e3e581b896a3)) (q (w 0x2d563e681bf0ecd 0x13225abc8570465 0x2164264485790ae 0x43608686f890b3) (w 0x43233ac1510cea 0x26cc512410d8236 0x33406086da9367 0x98e0df826296b3)))) (q (q (q (w 0x446088811b0dd5 0x2d6436880c30ed1 0x2d6e06086e096b3 0x2d760b881750d7d) (w 0x6e25afc7fb0371 0x6fc49f48099012 0x1e3438680c100a6 0xeea5b0c6d30d66)) (q (w 0x2082474c23111d2 0x21ea5b1c77b037e 0xefa43dcafd00be 0x3341524b6580be) (w 0xadc06b86de96cf 0x26245804b6985a2 0x7ac5af4b6b849e 0xa4411f824315be))) (q (q (w 0x2bea148c2fb05f2 0x1e7c3b68917037e 0x2a825b6c79f049e 0x9643e3831d0b1e) (w 0xa4435f80730306 0xbb45b6875115f2 0x13643cf826705de 0xbf448b88051002)) (q (w 0x1bec186831116be 0xa462c287870626 0x4845b6c06f0485 0x81c0768ab703d6) (w 0x6fc426831a96df 0x12b45b78751049e 0x130c1488533094a 0x201440084d90f3e)))))))) (q (q (q (q (q (q (q (w 0x159417e89170eda 0xc341888b5f0626 0xc6a148c5850f0e 0x1d4412781bf1516) (w 0x1ffc28181fd040e 0xa4440184af0aa6 0x1e1c26182fd0ad2 0x1db4400879f0b0a)) (q (w 0x14842644291922e 0x213643a89a30a96 0x19fc117897f0a31 0x154c3ff884d0bc6) (w 0x13642618803095e 0x20043cf824f100a 0x129428187fe92ff 0x1464264850909ea))) (q (q (w 0xa842fc89431176 0x1e1c0fe82f504ce 0x245c40284d90b0a 0x20043cf824f0522) (w 0x1a8a27ac76d037e 0x22e426486a38a72 0x21d447589a30a96 0x13d411785e316df)) (q (w 0x1e7c12781bf12fe 0x1db4402880109b2 0x1a8c40144f5922e 0x21342a588b90992) (w 0x1e7c43a88eb1346 0x1db4402880109b2 0x15643f446a3922e 0x9145a2484d8ffe)))) (q (q (q (w 0x21341038ab70a06 0x200426c85850f0e 0x19fc27a8751100a 0x99c45c46a38d46) (w 0x81c33582f50bfa 0x1a8c25284ad0992 0x1e7c2c287870986 0x1db4402880109b2)) (q (w 0xa4627a87510522 0x1afc42289891541 0x1cc032806f0f8e 0x81c0978ab7048a) (w 0x26e419046a38f3e 0x1afc422871904b2 0x1cc032806f0f8e 0x1a8c42649898f3e))) (q (q (w 0x13d43a882910376 0x13642c28787122e 0x2002148c8051002 0x2d7a27ac1d10d46) (w 0xcf4532820103e2 0x262440182430482 0x13d43ff84ad0aa6 0x2da227ac1d11002)) (q (w 0x20140e884f50576 0x5cc34f44f58f3e 0x1b7c4fd82d10d47 0x2a5407180d70e32) (w 0x13d43a8879f056e 0x201440084d90522 0x262626185850f0e 0x1c6436f89fb0d45))))) (q (q (q (q (w 0x1a8e07180dd01ae 0x26ec40185550fd1 0x1d444c482bb0d46 0x200426184d909ea) (w 0x1e1c14888050f3e 0x81456d46a38b0a 0x178c52f89f49313 0x7f4102822f095a)) (q (w 0x21624dcc3111676 0x2b3452681fd094a 0x9dc53289b916be 0x13d43a8824f12fe) (w 0x16143c3880509b2 0x6ec400879f0986 0x13d614886a30396 0x12bc2a989890ffd))) (q (q (w 0xaec5328b3f1006 0x130c3fd86a309ea 0xa4614885850f0e 0xc7a27ac2051675) (w 0x5cc18e46a3849e 0x2cfc15b48598586 0x9ae13582a692ff 0x24f24dcc05f127d)) (q (w 0x1a3a52fc24d00a6 0x20cc3d44adb8be2 0x7c412f48339336 0x24c0f9825e9337) (w 0x9dc29a4097812e 0x27d427d8b3a83e7 0xb0c4c78934968b 0x26c60d989b0931f)))) (q (q (q (w 0x22da5b4c55d0fad 0x71c1204b7183b6 0x23dc05282a496e7 0xc6c57d860504de) (w 0x153c43b831a95f7 0x14841ef861290ef 0x21d44a1854b0a3a 0x117418d86090c16)) (q (w 0x2ad438a461388be 0x10025bac16702f6 0x1f942378531080e 0x14e429083e307be) (w 0x21d44a188a50a3a 0x1f6c3d886090c16 0x1f9c3f184d9094a 0xc045334b778fb2))) (q (q (w 0x2dd436d4a678aae 0x271435d4b75831a 0x5ec0c78b798e2a 0x2df608f862696f7) (w 0x1f5a309c61310ed 0x197c25488778aaa 0x1ec428e83df0c22 0x117c22e84d90fb6)) (q (w 0x2dde3058b771286 0xb4436d8b7b063e 0x1f6c3d887d90c26 0x2dee3f387e309b2) (w 0x1f9a463c8c70a95 0x2dde3ec87e316ee 0x5ec0c78b790db5 0x2ddc1908b79831a)))))) (q (q (q (q (q (w 0x27c45174b778fb2 0x1f74281820516ff 0x21de43b87e49703 0x1e0c5c0856113ea) (w 0xb4416686db14ce 0x2ddc15d82cf121e 0x129439987db16f6 0x1282533c7e10fce)) (q (w 0x197c30883df0d2a 0x117422f85210952 0x250c471854f0a96 0x1824305860d10ea) (w 0xb3417f84d9063a 0x155c25486610b12 0x1f645ba8b290f06 0x93c12982570e9a))) (q (q (w 0x1f6c3d88a67048a 0x1f8c3f087e70e66 0x126c2a745218f36 0x29cc3474a678642) (w 0x2df437b4a738a7e 0x59c0bd81870e2a 0x243a5bbc3210def 0x2dda5bdc2bb14ca)) (q (w 0x1f5a2c7c5190b1e 0x14862908b838ab2 0x8bc119803503fd 0x283e22f8a0e970b) (w 0x2e1e0eb80d7056d 0x74c58f81ad168d 0x2e260e1822e968f 0x4ba5c5cb690f05)))) (q (q (q (w 0x99c45c81bb151e 0x15a430282f511ee 0x1da448785030642 0x12943ee8b47040e) (w 0x1bdc3f385210fbe 0x15845a24b478fb2 0x2bec28187690ad2 0x15540d481fd0fca)) (q (w 0x6ec3eb8b85045e 0x1ec430984d709a2 0x1f643ef84a50fb6 0x17c42ef82df0fce) (w 0x225429084a70cc2 0x2e2c3f08b470e9a 0x76c58f45618fc6 0x177c5c285890376))) (q (q (w 0xa244b384d08be3 0x177c5c285f10376 0x163c50e822e8bbf 0x15842ef821d0422) (w 0x1f6c190860910ea 0x1f9c3ef84a50e66 0x19843ec86f705be 0x2d1c3a68521094e)) (q (w 0x22543f18b8b0fc2 0x15845bd88768ac3 0x298419c45619716 0x18443e1840713d6) (w 0xf7c1f183d9121e 0x1584302854716ee 0x12943ee87db0f62 0x1bdc3f387e30fbe))))) (q (q (q (q (w 0x197c3f087d91716 0x1d32253c521094e 0x129c122824f1652 0x2e0c5c587e30fc2) (w 0x13440f78b1e894f 0xb1c15f85888a43 0x129e253879a8ac3 0x7ba2efc11f14d1)) (q (w 0x74c26a8b1f0026 0x81c5c541ef91b2 0x1b6a2f8c5090a06 0xb440dd82b701ae) (w 0x212c19084c90576 0x1464343867d0c1e 0x1f9c26c84a70be2 0x7bc3ef87d916ea))) (q (q (w 0x2ddc29c88788c27 0x1e0c3f28b7b13ea 0x184c3f0855b0aa6 0x7bc3ef84d90fb2) (w 0x1f82309c79b0fce 0x19643f245f18be2 0xce43eb82670aaa 0x27ac0dd834b0542)) (q (w 0x1f7c3e184d1099e 0x146c26b84d907b2 0x1f743f085f10a32 0x182c4a1860511ee) (w 0x2e0c3ec8b750642 0x184c3b487e7121e 0x23244eb434b8f36 0x15543f285f193ea)))) (q (q (q (w 0x184e5b487830fae 0x1aea464ca3f0fbd 0xf441f489eb1432 0x153c28e87c313f6) (w 0x7e419d84d7106e 0x2c7c26a84d103ea 0x6ec0df804f0fbe 0x8141c1822f0462)) (q (w 0x1f64281850103fa 0x1aee49488950fce 0x14242c78b6b1191 0x182c43a89430d76) (w 0x2e2c37b8b770c12 0x1e6c3098769121e 0x1f9c3ec834b0e9a 0x2e042878b7e8b1f))) (q (q (w 0xaec16886db1716 0x1f643ee8b790642 0x832309c6050fce 0x1814309890f16f2) (w 0xd2c3a6879b0b1e 0x2e221a5c7e10fb2 0x13222c7c57f0b9e 0x184e3ef84d9037e)) (q (w 0x1e0a1a5cb830695 0x1cc09746bb8ab6 0x7d459882f49193 0x248c49b85690a1e) (w 0x2aac1de83830676 0x8f402787c307b2 0x1f740e989391192 0x19da3eec2070fb2))))))) (q (q (q (q (q (w 0x132418881bb1696 0x1f7c25784d91676 0x2da43c182070fba 0x212c49484a70fce) (w 0x22823eec74d0fc2 0xf6453748c9889e 0x1474207845f07be 0x136451a854b0a9e)) (q (w 0x250c43b84ab0fbe 0xc84304860b10ea 0x1f643f3890f16ea 0x129c3ed874d0fba) (w 0x1f84425834b0f36 0x184e25586128fbb 0xaec34f80d713f5 0x2da43c189bb0cee))) (q (q (w 0x1f7c26c84c90376 0x129c5bc88770956 0x1f9c3ec87e11096 0x1da4309887691b3) (w 0x129c3ee87e711b2 0x1f84425834b0f36 0xc8415d8a64894f 0x1da6033894a8c27)) (q (w 0x243a253cb83094d 0x184e3cd83210c26 0x2de418f8301112d 0xf7c53382cd059e) (w 0x1f7c26c851d0a32 0x1f6c2ab87e50956 0x18141a5879b0e66 0x1f6425386930cfa)))) (q (q (q (w 0x1b6a399c7e10fce 0x243c16884af170e 0x1bdc5bb86130576 0x1f643f387330f06) (w 0x129c302834b0f36 0x2dda35dc6bb0c27 0x1e6c3ec86bb16f6 0x13bc25884a70c0a)) (q (w 0x7021a5c34b0c26 0x216a253c57f0b9e 0x2ca43c145cf8742 0x93c3a6824516d2) (w 0x2e0c3f0879b0696 0x744120434b8fc6 0x45c2b9461380e6 0x1aee1c68504822f))) (q (q (w 0x100236dc2591541 0x90232cc5370cb2 0x193c57e46f7809e 0x6ec45c4733909e) (w 0x1f6e29c89668e9b 0x1f7642782e9029d 0x53c2df82e11215 0x1f763ee82a290b7)) (q (w 0x45a43bc3d91135 0x31c2b941138226 0x236622f849c822f 0x160a485c4a90999) (w 0x2d6438a490f80b2 0x275e1e2823092cf 0xcb6196864308c9 0x119611082290a09))))) (q (q (q (q (w 0x28da321c39914f5 0x103c29f4a1983ee 0xc7250ec54b0a9e 0x17bc1374a37858a) (w 0x260e12689828bdf 0x24245b34a5394a6 0x15ec2db811c9213 0x54c1e28234823b)) (q (w 0x16de1f981f2878b 0x24fa530c0730481 0x840404a6780a6 0x20642881508043) (w 0xc9e1918327087d 0x3a2537c20701d1 0x2a42f74aa18482 0x1cc57a45ef8342))) (q (q (w 0x2bee55b80e895eb 0xb045a2c2550641 0x3345008a30968f 0xc2630083089403) (w 0x3a2300c47313a1 0x81c59b4b4b95be 0x2da60398242966f 0x127a2e5c5cb1215)) (q (w 0xf64362490b88aa 0x1fda571cae30d72 0x3144c84b6b88aa 0x96c11f4b758586) (w 0x3144c74b778402 0x1d0e3a1870a96f3 0x29b64b98a6d0da1 0x267e4b9899f0da9)))) (q (q (w 0x1b325bdc7350239 0x2dfe2188b59018a 0x9025c0c05f02a5 0x1fd25c1c25d038a) (w 0x1eaa2a9c7f10aa6 0x143435d4b898aaa 0x193424489d28d77 0x15542ac882493a7)) (q (w 0x28ac5358500971b 0x154e5c685529457 0x29ae188830d16bd 0x1e72569cad30c9d) (w 0xa0c2f74b899712 0x2e3e2ac86fe971b 0x5c8c5590ffd 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741134346),(15,12215115830),(16,45199106610914672441202862087884382220),(23,954875282531164297),(30,3166841946425577600608726120165309177573613585),(31,1058472916629209118),(33,15704965174),(64,1445673074652561422),(75,62870562861605474578579596),(83,3813882065134531181969828853543102339344777250),(86,4464548965583463874585),(87,15089733908563597959195),(88,8929246549407895470222),(89,532377691032703401500782886926),(116,1425454),(118,1058448728716075162),(119,134706483552362),(123,1445681871819456526),(134,85765866643483),(136,711654509138894875),(137,14351864159359312584731),(139,117570471175457090184601610),(142,222849156487367541195838472202),(151,1058448728514674830),(210,11142297321521979711530),(213,14905419600110310195234),(224,1324114368627277863),(225,1324114369164148775),(240,1188999232510689289),(244,15089733922307694649371),(247,127008761110703),(249,1099011913835569335),(255,10994736881380184383498),(262,11806425149669892284448),(268,16926990841650492131713038),(269,85769423954013),(304,11879694480),(305,31435871654542306642878486),(309,11437247068317056942099),(311,11289920815357093109778),(323,14942272563556993196059),(326,127243722429311588778786836),(328,843872),(330,1094498968359354550),(334,134702725243050),(340,12416606375),(364,12416630936),(365,11806208971939372072977),(388,247606446115881701997610811420),(403,188022327369750),(406,2434136767347830231678982132613144),(414,133605830910133),(417,1468220762757857351),(418,1468229558850879559),(419,1468229559387750471),(421,1753174),(425,963870386016690230),(430,123616354638624696635285538),(438,222109201236019),(439,127007620407462),(441,128108541436054),(444,1589832797848731696),(448,65289669010057027776749704),(453,262470491963684848499740205066),(459,13245271208861257801798),(460,11812593815),(474,8154384215269987958920),(481,3547423),(482,14206428078128464511811598),(484,968388282987135121),(489,4464634531228745654297),(491,15638044840),(501,2028478670243140771177216585777168),(502,63173938059685388611739663),(510,12470512453668838203410),(524,240188176272891670371462545434),(527,1103500670391722134),(552,708158528884607353648211812366),(562,129206173704365),(564,1026940026482163865),(566,14564376728),(567,62476170255734852596722090179832643650),(584,247616118703174372530829410332),(585,1094492921246490777),(595,252569993078376515249381892130),(596,194621209395299),(598,15705358563),(599,16242229475),(600,16242262243),(601,16443400371),(611,34155991763778151360233489),(622,13577348635934461657136),(625,1058459725644292241),(626,2271889873848535090615370251567138),(627,13282196222757367775272),(629,127008760971415),(630,15638003880),(632,102816485294234),(634,8966176069101918019757),(636,12618036865563303231567),(645,2941263),(649,130307833036972),(656,1040455770481934478),(669,13872496542212319518776),(670,1094503917571096746),(671,1675403390463148084),(674,134706416484532),(675,1020099166546597742856454406176),(680,12483035227),(681,1982698),(687,1837531327244222522),(688,123617129618052973334986786),(694,127008090284182),(697,1751936541212688394),(698,1860017436120989718),(699,1769950939722170378),(700,8670739917045080899614),(701,1787965338231652362),(702,917563),(703,14315123789751604543522),(704,2312442300355490579888528234397714),(705,1823994135250616330),(706,786491),(707,1842008533760098314),(708,15089887040847405711394),(709,10551956494957135781902),(710,1508763056686546982),(711,411078048925814595148352666896638757109794),(712,1932097572630560800),(713,3547439),(714,114363102060686),(715,133605831155925),(716,1026938926433222798),(717,3350793),(718,96768768655505),(720,3481873),(721,3514641),(722,1058449279075868826),(723,14499591230488700059682),(725,3318037),(728,3449113),(729,3514649),(730,3547417),(731,1099011912292032595),(732,3416349),(733,1523819),(737,3514655),(738,106691061284777037918363670),(739,14647165183078376472610),(740,14794739135668052885538),(741,117581244339748101828427814),(742,3187015),(743,269902968788200383292715319340),(744,133606032556210),(745,3186987),(748,14647165200672710262850),(751,932347937874485393),(752,750248187656341085507639566350),(754,3481903),(756,34155991687194967395319822),(757,3186995),(759,34456821090472030252523530),(760,1094498968627798199),(761,3318087),(762,2892087),(763,2548015),(766,3547447),(767,1094503917571219669),(768,230284353616495751679690620950),(769,4316799350066922192914),(775,3547457),(776,14942313105852063088706),(777,113811735838895),(778,3579064710499651502097),(779,122408203798455938494070850),(780,1589806406348177440),(781,15052993570294320398402),(782,1053945129088696474),(784,1445717610041311280),(785,454634856505781752285016908601761049657410),(787,10738720922),(788,10551893412126692425745),(790,24181431311140196295327758),(791,3514703),(793,2089335804690251633263741172465674),(795,15638077608),(796,8966180598543021744334),(797,3449175),(799,3514711),(801,1040432681274704047),(802,3383643),(803,3416411),(805,827043686533867342118183862342),(806,86441553801710807428620317),(808,14564376787),(811,29319845722928921377816598),(812,133605831131314),(814,34156139337730741036646417),(817,1062978719843991756),(818,1657439569421598768),(819,1540347076943732806),(822,133053592027315),(824,2434149150677748454006948261855266),(825,14564376781),(826,10552240204141474078734),(827,1094477526137757862),(828,29319845686869884500394006),(829,846779546229530781),(832,8966176092744169619654),(833,103916332564659),(838,1819518578539003956),(840,1914091971287842864),(842,500915750973232424705161973518060919259202),(843,1445722007819452472),(847,299615645461891771489036132384),(848,34155069322960886986653713),(849,11806425149670160719904),(850,824246703410585742),(851,1504311682318065678),(855,15638143153),(861,129206509478058),(871,127008090284191),(877,13577312602188029632529),(886,12654903332112488210463),(891,96768768655375),(900,100949475365906288218857546),(909,10201276503),(916,118761685827743),(921,10588940058399664103456),(929,7600878300365559554063),(930,819754099772031030),(931,1661881594719895584),(933,8375664079363223412878),(934,11437733493362508881970),(937,118208171557006),(938,34156139369260888915304480),(939,12483739702),(940,118761685852310),(943,26599578080260235488075790),(948,127007553347729),(967,1917114),(1005,1693488165703065656),(1006,1022632166377712273343293677590),(1028,1035926881885814886),(1047,827009236169709322316370542671),(1048,8412692695292820635790),(1049,95667175694383),(1050,1053956125547159711),(1051,12322934001327489499206),(1052,125359158403281),(1053,1040440377856114857),(1054,936862535235526815),(1055,128656753631374),(1056,1026938926232289433),(1057,118761685901462),(1058,10604380193),(1059,106393368057717874364260432),(1060,11142049619144025038865),(1061,3383655),(1062,1917024),(1063,3383583),(1064,2629919),(1065,1445673074652561430),(1066,1058470171072094378),(1067,1364647868610920486),(1068,11806208974138932191257),(1069,151046518514938761147261861910),(1070,126451421356128),(1071,126454038577241),(1072,69518842983037269615321177),(1073,2629935),(1074,10201464921),(1075,1292586425275514912),(1076,1058459725644046478),(1077,1058470171071963311),(1078,1950076232918056974),(1079,1950094376537817120),(1080,1292568830941724704),(1081,103366643826715),(1082,3449209),(1083,299615645461932311582263738393),(1084,1445722008624889912),(1085,279803768724178316658479456278),(1086,12987052816778589241376),(1087,1697919188905623600),(1088,1026937277300465809),(1089,837722313356206107),(1090,118211594469529),(1091,119311240405144),(1092,1026940026280878283),(1093,1094503917638443206),(1094,127558852591791),(1095,118761685827727),(1096,118761685909711),(1097,932354531118497878),(1098,3383599),(1099,269902968788123804504984715298),(1100,1697910392007360544),(1101,299615645461932312132019552281),(1102,36574286124865180886564896),(1103,1523832),(1104,12986944725439260139551),(1105,1765467132109586471),(1106,13872496542763753201752),(1107,12483543070),(1108,36573843362457421347078166),(1109,36573843430029008950460454),(1110,36574286196931022469922886),(1111,1523824),(1112,968374535870169230),(1113,15436562534),(1114,1035907085978312785),(1115,2028448957264014187371642338213922),(1116,11437526296992653131814),(1117,3481959),(1118,118211527385238),(1119,3023207),(1120,87971601760401),(1121,8929070911221921120426),(1122,114363102445735),(1123,36574286196933771651383344),(1124,12987485162342346924063),(1125,65288783422205408773849233),(1126,36574175493949131160223792),(1127,1445708812606111776),(1128,1364608281359892494),(1129,10551974489564368805902),(1130,8523422700980246069390),(1131,29319698112917294823981070),(1132,12987052816778924785737),(1133,1445673074652528654),(1134,19647258394216945615552526),(1135,103914385440826),(1136,55314591967526261657600136),(1137,3514721),(1138,2892097),(1139,3481935),(1140,24181431311148993462222862),(1141,3449143),(1142,1292586425543950368),(1143,34155733468823776722681870),(1144,1040449725382910154),(1145,1445681871819423758),(1146,1396217593001721878),(1147,3383607),(1148,36574286084320138514333728),(1149,2629943),(1150,19647073926779507122053142),(1151,1292563883072208918),(1152,2810143),(1153,26599578080260235488083990),(1154,3383639),(1155,3088727),(1156,10588822942266880737311),(1157,12987052816778924843040),(1158,1891538234929102862),(1159,122406174417886809864421391),(1160,1040432131183337622),(1161,117659958714422),(1162,2892119),(1163,12214599737),(1164,14315123807345938333762),(1165,16309330098),(1166,1589797059895279630),(1167,29319845722916825407553568),(1168,1058448728581857446),(1169,1062978718233223343),(1170,932341340804694166),(1171,1094504467595583658),(1172,3383631),(1173,972895727750733974),(1174,1040428282691272873),(1175,968388282987126926),(1176,2941271),(1177,2744607),(1178,96718234826095207838384153),(1179,1044962120432017583),(1180,1040432130981970062),(1181,13208413754460270542886),(1182,19647110820264355939139598),(1183,14508844000472858901004302),(1184,977394931881607310),(1185,3481969),(1186,10551947455322220896270),(1187,113808983597127),(1188,1950088878576943126),(1189,127007553347726),(1190,128656753606798),(1191,968361341596418201),(1192,12416630957),(1193,1035877396009836583),(1194,1035927975893524519),(1195,103366643761203),(1196,103366642786347),(1197,118211393175694),(1198,127558852665510),(1199,102816753819802),(1200,1400645325454360590),(1201,247613398103517356855681761290),(1202,247607957051759260403119570954),(1203,7896026205551489368087),(1204,6862832853051513225232),(1205,87420771713040),(1206,13872496542762679066649),(1207,6789163015433742418073),(1208,19647258394225192691040270),(1209,83567246254135),(1210,127558852665527),(1211,13872496542762075086873),(1212,13208332681418425950255),(1213,113810192195734),(1214,1026938926433427615),(1215,8412557571909225906326),(1216,299601136617913825975664427040),(1217,96718529974000387191210001),(1218,13872496541113814548536),(1219,109413219557518),(1220,129207784399021),(1221,711635265403674654),(1222,134706416525492),(1223,279794095952431733781381193750),(1224,19647258430258388293386262),(1225,103915594293390),(1226,96218677321870),(1227,113647550331341190040584248),(1228,95667175825457),(1229,101716705263788),(1230,16242122963),(1231,10201014327),(1232,972895730905194646),(1233,3449191),(1234,8412692696942356586638),(1235,14430126247),(1236,1026942225639637192),(1237,87420771614784),(1238,99517681959056),(1239,118211594543254),(1240,12416557208),(1241,8412710711890890293448),(1242,13872496542762007986201),(1243,10551785325185745502233),(1244,23878056036510077672480790),(1245,1094477526070509718),(1246,100617260679225),(1247,100617259786279),(1248,1094477526070542490),(1249,12987016787981636993041),(1250,10671562897),(1251,12986944727638752886809),(1252,19647110851799450076315670),(1253,6715263390866586460175),(1254,977391082450165909),(1255,26599578134303431016529945),(1256,26599578134303431016529942),(1257,240187873930778806523334483997),(1258,10551929440923711389721),(1259,1292559484488859662),(1260,1099011915513651410),(1261,26296202859679909463449614),(1262,127008023134367),(1263,1544788004408262688),(1264,29319698144468883111936022),(1265,118211460325521),(1266,1040449725517127830),(1267,1094490172064940138),(1268,36573843362462369485094944),(1269,129207784562893),(1270,716156463458951310),(1271,1040450275608510671),(1272,12282306713),(1273,34155991687204313848217632),(1274,1099011914909311159),(1275,11437373169657520209951),(1276,118761685827751),(1277,14362542169),(1278,571996609764109550677930729494),(1279,101250895091998261088796686),(1280,26296202859679909463449626),(1281,16926990841650492131721238),(1282,118211594076303),(1283,29319698112917294823981078),(1284,13577312604388730871887),(1285,26599578080272879938953242),(1286,118211594469399),(1287,12987052816778052313120),(1288,118208238706833),(1289,29319845722916825340444701),(1290,1932097572362125344),(1291,1094478076094898330),(1292,1040455771153162409),(1293,1040456873416532166),(1294,113652751966364216383176756),(1295,125359158263965),(1296,13872496536165005320217),(1297,3579082724901046706193),(1298,14497276114),(1299,13960339658),(1300,13577312604388260962352),(1301,8670996659617572446408),(1302,1094477526137757874),(1303,8412557571909225906344),(1304,10551929453568162258970),(1305,289712427268365160154757873716),(1306,13208413754460270772294),(1307,11806461178467179749408),(1308,12322843926036474355726),(1309,15571149026),(1310,871610736541923756916582121486),(1311,15503999081),(1312,130307833036971),(1313,1094504467595583690),(1314,1089989321485238422),(1315,515036255019335474890482483336),(1316,133605831139541),(1317,972895730301067417),(1318,133605830860978),(1319,55497418982291613273487500945802936338),(1320,62871706699349633019265160),(1321,2454411750218014255928607238258705),(1322,29319845722916825407619104),(1323,53199119357155448965939336),(1324,7627032798534148582955071864234054),(1325,134706416484531),(1326,127008761258150),(1327,19647110815760756311769105),(1328,113811266068646),(1329,215421214094086426220741001247),(1330,133603213639863),(1331,14508844000472858901004305),(1332,932332544577454225),(1333,103916399558752),(1334,100065759207481),(1335,129205167022126),(1336,121509726724252),(1337,2373324208112046637570627813646370),(1338,10551929453568162258958),(1339,1026942225639629000),(1340,2028404386888390116774549011972106),(1341,1040432681274695830),(1342,684600475714592801),(1343,118211795869846),(1344,11142297321521979711502),(1345,1040455773166624934),(1346,6862837375892594237487),(1347,11031603344631304355874),(1348,1950085030084952102),(1349,1445681871819456550),(1350,1445686270402904102),(1351,15503999119),(1352,1040450275608436886),(1353,57124143269719434202447886),(1354,101167352037535),(1355,1035927976296177703),(1356,1360178899908419626),(1357,127007553347743),(1358,927828394320977935),(1359,12322888959833724805134),(1360,96768164479022),(1361,12617969311018801094687),(1362,118209782366383),(1363,160949132097932079029763121166),(1364,7674638245172531699743),(1365,12322934001327489499150),(1366,279805884750272098667825020966),(1367,927828388952268815),(1368,1089970077414260850),(1369,837768498281513018),(1370,96218006151321),(1371,11812593834),(1372,810742502202261534),(1373,8412557569709665771688),(1374,98967590600768),(1375,100617260753049),(1376,532370741000900062143799582873),(1377,36574286124867380446691360),(1378,8523328098446211137672),(1379,1094503917571063974),(1380,1035945567341568064),(1381,1094503917638443174),(1382,102816753819818),(1383,101716571013289),(1384,14430126223),(1385,1589827849979445286),(1386,8929066404873380405418),(1387,14832812243),(1388,1099011914573988018),(1389,3055923),(1390,129207784300717),(1391,842269349196808334),(1392,833262149740863630),(1393,113259362132049),(1394,83569394008153),(1395,837755298839748666),(1396,1860030631871332366),(1397,133055336734870),(1398,96217939001494),(1399,118209245339802),(1400,13208337187767973437478),(1401,102816485359786),(1402,127007485984943),(1403,96768768680081),(1404,96218677321873),(1405,11812552750),(1406,12987016787981905813536),(1407,13577348635934797389872),(1408,111225640025577860217970735),(1409,134705611301043),(1410,16241639454),(1411,15704768542),(1412,1950155949793017888),(1413,1094503917571219657),(1414,1508732266602610702),(1415,5829855740962542395422),(1416,1089954680358510679),(1417,7969961814928823419033),(1418,927841585306673206),(1419,12987016787981637378080),(1420,14027440331),(1421,1058471821681737932),(1422,702614872478982169),(1423,127008760987814),(1424,101167352111263),(1425,927820695659610193),(1426,1089997561312190569),(1427,98967590600824),(1428,129205167063215),(1429,36573843403009611417452576),(1430,968375087236792473),(1431,124806650757288),(1432,8412557571359201657000),(1433,846779545692651676),(1434,13872496542763753201720),(1435,1058448728514674833),(1436,129758144053323),(1437,1094478076094898346),(1438,109413756493990),(1439,8412557571909225906343),(1440,1053969871388991654),(1441,12349530255),(1442,11806208971938969419793),(1443,11806208971389213605905),(1444,4464580488031405129753),(1445,842268248410013742),(1446,102816485359770),(1447,19647258430254539801411598),(1448,1053941280395296874),(1449,927840490828922958),(1450,8486430115490425069607),(1451,1616818657659502606),(1452,963870386016215063),(1453,8486186877128538316823),(1454,79167052046361),(1455,98967590600800),(1456,38219077798237607464932362195090923552),(1457,1035927977906790439),(1458,12322780866295170981919),(1459,11437373169657520111647),(1460,113811198918822),(1461,53332354474071),(1462,96218677297311),(1463,8539496118570289373311757392994342),(1464,3427974836415235819003942357270562),(1465,96768768680078),(1466,26296534923593984359268377),(1467,842269349196734606),(1468,279800745413397015364444094489),(1469,27203266172771059454066698),(1470,102815075917981),(1471,6715326495140123959319),(1472,10551893420373096783894),(1473,824254950418817166),(1474,747805852612901954708832616486),(1475,127005942538393),(1476,1982528),(1477,14362820694),(1478,35365286378646173804355594),(1479,128653330178076),(1480,15704260699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbd25c9c5e10469 0x15543f94b958416 0x15543e94b979052 0x15643e74b998f8a) (w 0x15643d347cf8f8a 0x25c25cec79d1737 0x1b1a5cfc24d00ae 0xb143584ba18aaa)) (q (w 0xc741268ba38d92 0x1a442e04ba5863e 0x28a61278a288d23 0x2aba5d3c65b0945) (w 0xde457e4ba9849e 0x2eb61278bab87b2 0x2ebe380810f0fe5 0x239657e88e50419))) (q (q (w 0xc2251cc6311471 0x2ec6142821103be 0x162a248c7eb0921 0x208a2c5ca390786) (w 0x186a5d9c7f30ab2 0x1be25dac48f091a 0x15643dd4b8f971e 0x17dc45c4bb78f66)) (q (w 0xc142c445f7846a 0x2ed230dc31d0c36 0x2e8435e4bb98b0e 0x15462a887e89743) (w 0x132a5ddc55d0d79 0x2c3454f44cb96ae 0xb1452a4b0d837e 0x2ac3014a5588aa)))) (q (q (q (w 0x1df42ae879c96af 0x12e425a8548977b 0x2efe15d82b68a93 0x2f0611983210376) (w 0x2f0e3eb80cd0ed5 0x128247dc8fb16cd 0x11e4300437986f2 0x2d365a681b88c03)) (q (w 0x23ee0bd88fb0641 0x17162e28601093d 0x35c03381d71589 0x1140a346018046) (w 0x2a261278a88958b 0x2f163c5855d0fd9 0x2b125e3c11b0ec1 0x2dc07d4ac5862e))) (q (q (w 0x2dc18a81449793 0x2f364368a389797 0x232a27ac31109e9 0x16b406748cb85aa) (w 0xb4c1398b2c819f 0x25864b082a68b5b 0x2f3e0c3818f0d55 0x23625e8c1d70959)) (q (w 0x256445c48d987aa 0x24a448280a692b3 0x2bc60df8af0814f 0x2f4e16284550a9d) (w 0x2ae25eac3410999 0x1fda5ebc30f0616 0xb143ea4bd9858a 0xb145934bdb8ece))))) (q (q (q (q (w 0xc545594bdd8e8a 0x61c37a4315862e 0x1cd43d988b697bf 0x1ef445b4be18fd6) (w 0x1bca45bc73d101e 0x99c1534be391be 0x18cc21e4be585ea 0x5bc37946338876)) (q (w 0x2fa624486f297cf 0x1e525f5c2210371 0x2fb63c68791166a 0x2fbe24488ed1289) (w 0x2fc641385590fed 0x2fce40d85590fdd 0x1dd63b0855b0ee9 0x2fd63c0805f0e19))) (q (q (w 0x2fba542ca850f21 0x5bc4e94bf787b2 0x2fe609082f693a7 0x2fee372818d0f51) (w 0x1e4e2aa855d0f25 0x2ff60bd81750da9 0x1e4c3c285570fe9 0x5ec0c686cc8aaf)) (q (w 0x1b742ae86d28f27 0x1b742aa86e697ff 0x30c22b85c49803 0x300e40881b88b8b) (w 0x2072433c3d910cd 0x118c3ea4c058682 0x17c5fb4c078db2 0x30263f681b897ef)))) (q (q (q (w 0x1aa2605c4630f29 0x301c1ed86c908c6 0x1b4a606c49f0942 0xf644324c0b9816) (w 0x303e24f84a1180e 0x30460bc818b0d99 0x304435681750d51 0x1f1402b86bc9823)) (q (w 0x304c12882329827 0x1c0260ac7f30d7a 0x1e420c0c6e50302 0x26ea60bc8230ab6) (w 0xcd42384c19801e 0x23be02f88ee9837 0x133a31bc6370799 0xf6c57444cf897a))) (q (q (w 0xd542254ae98c9e 0x1e042ae87c4983b 0x1fdc5fb8704983f 0x11c25fbc7d51056) (w 0x3086224844d06e2 0x1e12611c3551061 0x107c2a24ae795ce 0x43c3c2441f931a)) (q (w 0xfa4128851c931b 0x7d42684c2589b2 0x8c2614c1cd184f 0xf3457148d191a2) (w 0x75c54a4c2b87a2 0x30be06e88c0985b 0x30c636480570fa9 0x2dfa419c22d1065)))))) (q (q (q (q (q (w 0xc4c18a4b7f853e 0x19c625a8670862b 0x2dea2e7c4b70b9d 0x1ecc2484b7b8f66) (w 0x297e0bb8a5e8923 0xf2237c54908dd 0x5bc5f7403d82fa 0x5f61ed83ba82df)) (q (w 0x29122a4c0e115d5 0x1aaa522cad10026 0x131a575c6bd0912 0x2eec35944c789b2) (w 0x2fbe4738a9e9777 0x1b72619c0dd12f5 0x5c638b86bd02e2 0x1b8a61ac3270f61))) (q (q (w 0x248261bc7e108b6 0x74c58f4921838a 0x1e0c22a87869873 0xf9e1f386108f07) (w 0x2cae3ca8b2b0f0d 0x1ab21f0c3e107cd 0xf9e3938719098e 0x20ac3f184551001)) (q (w 0x30ee3c18794898f 0x270a61ec4890fed 0xcec51a4c3f82f2 0x310e168869e9883) (w 0x31165fe87930e1d 0x8d2623c18b0d69 0x1b4a5d4c22f1752 0x27b2624c77d031a)))) (q (q (q (w 0x14242b84c4b80d2 0xbdc0fe8a92989b 0x86c0564a9385f6 0x2a2e545831e989f) (w 0x1b523a3c7470a39 0x2f9c3874c47988e 0x31461ff853497cf 0x1baa5f4cbe90f39)) (q (w 0x2f9e5f3818702f6 0x314e3cc817b0e25 0x31563d2817b0e3d 0x2d1262bc2930291) (w 0x2b243cc4b45859e 0x63c0c686a89593 0x1bcc0c286b48d53 0x5ec3d14c59979e))) (q (q (w 0x7c455d4c5b8e3a 0x112a62ec2410486 0x100c4d74c5f8032 0x15046284c6194fe) (w 0x318e21080fc98a3 0x23ce106824f11e5 0x27ca267c4cf1435 0x2dfc4b34a1b84b2)) (q (w 0x2dfe0df88b892cf 0x2072632c0d51895 0x1b925bfc77716fe 0x25ea633c6c50312) (w 0x2dfc3ad4c6981a2 0x1e0436d87908eb7 0x96435946db8d66 0x31b61ab872898d7))))) (q (q (q (q (w 0x3f408182990175 0x31c64cf876298df 0x1aaa447c013111d 0x22c2639c17702da) (w 0x2d7438c48b1911e 0x1f1a5aecc110dbe 0x5ec3d34c1198a6 0x5ec3ce4c538ffe)) (q (w 0x1e640c786b898eb 0x63c3ce46b98f8e 0x31d438b4c778d7a 0x31e6629872098eb) (w 0x31ee38b816d0df1 0x1bcc36a81690e1d 0x31f60b986ca82d3 0x1aca53eca7d0f39))) (q (q (w 0x1df4624818f138a 0x27f616489fc98ff 0x32063f685591019 0x216642c80c110a5) (w 0x128258dc4bb1635 0x62435f4ae995d2 0x58a354c6a90dbe 0x31d43f44c8381be)) (q (w 0xf6c4768628990b 0x22c409b892a91db 0x5b463e492b81c2 0x1a60348c8298fb) (w 0x320e3e283d90fe5 0x22c2643c3511081 0x12f451d41238246 0x61c3f444bd8976)))) (q (q (q (w 0x1c62458c79d0df2 0x2f9c3cf86fb02da 0x322616f878e97cf 0x18e2645c8ff029d) (w 0x292424b4c8d8ace 0x323e31c84ab0766 0x1fca538c32f14e1 0xc7430688e315fa)) (q (w 0x1be43b58303058a 0x15743e287f70f3a 0x161416f84830246 0x13c01183b48247) (w 0x196c12283c30cea 0x1fcc57e84d91756 0x23b40568bbb0dba 0x1fbc38b8303021a))) (q (q (w 0x1f143fb879d0df2 0x107424b81230aba 0xb7c2418c8f144a 0x14ca056c5851912) (w 0x6dc25d84c104f2 0x26a091c92b143e 0x40c0a089511336 0x2eec0c880688283)) (q (w 0x226c12c80e90dba 0xf6426c8bab11ca 0x1d5c3fb82c50fe6 0x22cc5de855d183e) (w 0xb7c2418c8d1256 0x19d605685851912 0x324638983d90e45 0x44c18e82cd0afd))))))) (q (q (q (q (q (q (w 0x112c05e867905ca 0x198c2528a350676 0x95c12985170a12 0x2eac307884b1286) (w 0x136432d864f0caa 0x1c5c3f983d915fa 0x1f143fb879d0fde 0x15743d987eb0e6a)) (q (w 0x19d464684950906 0x2b66448585015a 0x1be2089c0e30eb1 0x157428bc79d030e) (w 0x316a33ac585015a 0xc6a091ca1f0246 0x50407e4759849e 0xb4034892b117a))) (q (q (w 0x29f463b8c7501aa 0x161433a81230aba 0x1a6056816705be 0x2b63548c470f3d) (w 0x12ac1a789f914b9 0x5065ef87988247 0x36c1a7c1d1056d 0xc7415d82c50ed6)) (q (w 0x93c32d80e90c1e 0x61c1818a13093e 0x1e743f486f90fe6 0x29c4238855d0fee) (w 0x1a4211844f0906 0x1fbc585878e8ceb 0x29f436e82d11136 0x1fcc50f846907b2)))) (q (q (q (w 0x1f143fb879d0fd2 0x19d424a855d0fda 0xc82034c06905be 0x5fc375467594da) (w 0x5a60b48c7d0d9a 0x2342354cc5f1375 0x6fc358492b83fa 0x9d455d4a138d82)) (q (w 0x2f7e1cc856c9577 0x2aee17c8abb05ed 0x26ea623c1d50b39 0x1c3263ec1d701c6) (w 0x1df43c3817b18fe 0x253e08f894e98ff 0x1352644c35b1119 0x1d4a649c35b03aa))) (q (q (w 0x91455b4753823e 0xecc1d38922992b 0x10742118a24992f 0x2dbe1628b6e9933) (w 0x215a64dc17b1725 0x10a40f94857894a 0x6fc3bb441d883a 0xb0c4724429903a)) (q (w 0x183c30d4c9d831a 0x94c12b845d08be 0x2bf45d58b2b0cb6 0x120c1c9879109b2) (w 0x1dfc3c487810e5a 0x1e1c37881870f2a 0x186e0348c8f0f1a 0x1e3c30d8c99092d))))) (q (q (q (q (w 0x1e543b0877d058a 0xa24184461b80d2 0x21d418e8bed97da 0x194c12982570c1e) (w 0x136457e8bab0cb6 0x32343c68c7f0f22 0x1e243c0872d0906 0x1df416287870f1e)) (q (w 0x49c03487950ec2 0x2c2c091461b8c36 0x31fe2ac881a8247 0x182247fc8ff1701) (w 0x23943ff4c9f8b62 0x328616285591046 0x91412c8c470d85 0x2bf432d860f0642))) (q (q (w 0x3a42ac88230ffe 0x328e16284831942 0x156437f81870ffd 0x311c35e4ca39946) (w 0x183c190824504b2 0x1284472865b0e9e 0x1fcc3f483d9030e 0x2fc41628ca30df2)) (q (w 0x1d3e3e78b9d0906 0x94c12b83050afd 0x183c08b8321063a 0x19e40b7865b00b6) (w 0x208c08783d915fa 0x1cec40586ff0e42 0x2fc41628b910ab2 0x19e65db8be71736)))) (q (q (q (w 0x258a3a7c74f0085 0x127c02e80a508ba 0x8cc45c82a509be 0x225447b8b6f11c6) (w 0xc8430286090c1a 0x1e9a26fc2c5037e 0x1564623c6ff030e 0x1b8c63286c29947)) (q (w 0x2eac074889b04b2 0x13641628ca107b2 0x209c3d3881b1046 0x19e633c8b910ab2) (w 0xc1422f845d17c1 0x183c43a831d0a9e 0x196c329825304ae 0x13641628afd1756))) (q (q (w 0x1e743f787f30fd2 0x19e633c86f90fee 0x22c42ac8c471721 0x292424b83930cf2) (w 0x120c3a787cf095a 0x2dbc30446798086 0x13643b38b55041a 0x13645b7474f8f9a)) (q (w 0xf7402b85e89047 0x22c63d486b51066 0x1bae37581830d59 0x1f545ed874f0fa1) (w 0xc1422e88b68e9f 0x194c18e849f11b2 0x223c1da48d98c12 0x15321dac44b001a)))))) (q (q (q (q (q (w 0x2941da844f0c06 0x23ac5bf82a5017a 0x92c12388d910ea 0x6fc26f82451066) (w 0x1c0440e8801058a 0x20ac407873d0f7a 0x137e3a783930906 0x217430481bf16dd)) (q (w 0xb14472820d0ffa 0x27b606a89ec91b3 0x30c44f68bf70e4d 0x196c2c98233009e) (w 0x2d8c4728afd133e 0x137c12788d9100a 0x137e3a780690906 0x1dcc3bb84d91759))) (q (q (w 0x137c3bd89ed8eda 0x325419044df8e9e 0x5060a087c696ff 0x2e4638081871001) (w 0x60c36f89c50d7d 0x2eaa5d6c6fb02fe 0x120c26f4be189b2 0x2f3c4e286ca89bf)) (q (w 0x7c5d68c9d030e 0x137c5f381411722 0x125c64b80e90906 0x186c33c8c8f1932) (w 0x113c06f83b48283 0x8bc5d4849d048a 0x19ac334859311c6 0x13641ec88b10992)))) (q (q (q (w 0x1d8c3cf87a9037e 0x5043cc87a50f5a 0x140407481fd094a 0x125c1d38c970a0a) (w 0x186c24185671932 0x2eca0a0c679191e 0x1b8a1dac2c511ca 0x1b7226fc81b1136)) (q (w 0x137c2ac87ef1136 0x2fc44268bb307b2 0x321c37244df933e 0x1c8c0df88ff0182) (w 0x120c16288d9103a 0x2bf402f891c8cf3 0x20145b18727049e 0x19e44f648d99056))) (q (q (w 0x5ec583467991b2 0x5ec39348d9909a 0x5ec385499f900a 0x208c48649ed8eda) (w 0x1c640df824f00be 0x992411c7fd1002 0x88409b813f0126 0x223c5ef8abb0486)) (q (w 0xdbc1bd84e906fe 0x1f3a110c1d51912 0x3a44268bf1076a 0x120c6408a1f0442) (w 0x10c2b386390626 0x159c0a0861b0c72 0x1f3c64384de8443 0x12541108c81143e))))) (q (q (q (q (w 0x28121b7c0430282 0x1d4c17b815b0a5e 0x1d3c33c811f16fa 0xe3c50f892301d2) (w 0x8841b78b1b0cc6 0x186c18984950906 0x23620adc5670282 0x59c5be85670c72)) (q (w 0x8860a0815b0c36 0x208c1b7cc871889 0xe3c50f892301d2 0x27b411088d91636) (w 0x59c5be8c11133e 0x186c24a856702b6 0x48c5cd415b8282 0xe3c49142218f3a))) (q (q (w 0x2b4a1dac4950ace 0x198c57e84d9094a 0x3a40df85670f52 0x8843d28b9b076a) (w 0x1e7430d84950906 0x1e7c3b187ad0f32 0x5040ad87a3143e 0x59c5be836e8443)) (q (w 0x1e8c3cf8a1f0442 0x50430d849502b6 0x1b8c2ac86dc8283 0xe9c1d9850082b7) (w 0x12b2110ca49092e 0x1e3c2b189f518fa 0x6ec2ce436f8282 0x93c26486db01d2)))) (q (q (q (w 0x2eac4258943048a 0x2bf426c864f0caa 0x1e4425281870f1a 0x1bc41108787191e) (w 0x1df43c0836f0906 0x2caa110c0690f2a 0x31243c882d109b2 0x44c643844f0da6)) (q (w 0x287c3c38c8d0f1a 0x5042418221092a 0x1e543be878b06de 0x135c3aa406980d2) (w 0x88642886a28227 0xece23880e30d51 0x16b459682d50371 0x29c424b83370766))) (q (q (w 0xdbc27a841d04ee 0x1c8a19bc14100d2 0x20cc468871f07ce 0x113c0488845153a) (w 0x1aa44cd800b0022 0x29940fe80e91376 0x47c09b813f01c6 0x31f450b8b3b020e)) (q (w 0x13d419b8313076a 0x1a60a0836f00d2 0x90a09fcc730dd5 0x19aa0a0c2af001e) (w 0x259c38542af9292 0x2d843b0433796b2 0xece00c8b3c86df 0x10fa1dac1bf12c1)))))))) (q (q (q (q (q (q (q (w 0x1540a943e79202 0x125612787aa883b 0x3a224bc4850b9d 0x248425844df8c86) (w 0x26c459881f11432 0x12c60e98a7b0572 0x19f425083a10a35 0x210a2b1c3df0c9e)) (q (w 0x17c1de459d81c6 0x186e4998aaa8b5b 0x54a31cca1f0295 0xc1c2c7464393ae) (w 0x1aa64338b808cf3 0x258a36dc1df045d 0x3c220ac415013e 0x29e2375c20d193e))) (q (q (w 0x8c4051803903be 0x164c0a981510466 0x161a3a7c2850786 0x54411880a30072) (w 0x17c42788951702 0x19c60f386708147 0xc7a2c7c6db0b1d 0x1b6e30783210e9e)) (q (w 0x1d3e30785931781 0x1b9c0c789c50d8d 0x1e2e0bd8725031a 0x1eaa411c4d717a5) (w 0x2340a5478b8f16 0x219e08c85ee811b 0x155a3c5c78b1005 0xb4c55848d98626)))) (q (q (q (w 0x2f43bc89f112fe 0x240640a814f1462 0x1f4c23787691649 0xf441ec83e307be) (w 0x193c4e184a30d8e 0x1efc2df884f10ea 0x11b2486c82d0f16 0x1d52490c4311202)) (q (w 0x11343e9835b164a 0x2f449087e50b32 0x24340a8814f009e 0x113c3c58815020e) (w 0x2f405947559006 0x1f4c1ec86a900be 0x65c3ae83cb08da 0x22c041820709fa))) (q (q (w 0x5240a282f90096 0xcd4227878b0eaa 0x14244148427080e 0x200c2a985710a1e) (w 0x106c21285570626 0x12e0c9804a8107 0x1c9408f8b7d0292 0xc4c2b8850f0106)) (q (w 0x109c21285570aa6 0x19744144083866a 0x15c2045c78b0a12 0x93404580b394b6) (w 0x64c10386c70eba 0x2df417b82f91006 0x113c18987ab023e 0x15c2045c0830aa6))))) (q (q (q (q (w 0x10960d9850f0a8a 0x12e0a4804b0289 0x155a0a4c3d9119d 0x13f4059408b8116) (w 0x1202213c2f705f2 0x243432383f5090a 0x109c08381510b7a 0xe3c1e68829009e)) (q (w 0x113c3c587f50aa6 0x155c18988890706 0xce41b8808b0e4a 0x1f9433988150106) (w 0x3c4d743f59006 0xdc41c783cd0806 0x20c40a88890672 0xfa444e442787ea))) (q (q (w 0x65c3bc86c7058a 0x273414d814b165a 0x15c405985390a8a 0xcbc1d483ab08e2) (w 0x20b441488d9084e 0x113c3c588030f56 0xbda1d5c3f50106 0x200a1fac50d0166)) (q (w 0x17c36d86871452 0x2cc28483c70fa6 0x1cfc3df881305ee 0x1e2c19c837106ea) (w 0x16943ae87ab049e 0xf1e40a83f51052 0x8cc1908bb1063d 0x170442785e50c0a)))) (q (q (q (w 0x93c02f815111a2 0x21ac44684ae87eb 0x289c3e983f501d2 0xdd41b8837b1052) (w 0x1cfc40988150672 0xf1c08382df0f16 0xd6c44243718aa6 0x1404257867308e2)) (q (w 0x100c1b8832f0a1a 0x22c39283130aa6 0x1eac04183ab024e 0x319437340838aae) (w 0x22e22a84630fca 0x238c24f84890fe9 0x1b9c168820d0c1a 0x58c0c981950e06))) (q (q (w 0x28ca1b8c06b0f16 0x1384209828b07be 0x153c2a684a3093e 0x1824306887511c6) (w 0xa2e168820d0dd6 0x2f414580d10dcd 0x1e2c3df881306e2 0x34c46043718eba)) (q (w 0xb443bc86e7032a 0x196c307820d058a 0xdc43e983d90946 0xdc63ae882d0f16) (w 0xdc423189c50dcd 0xfd43924371905a 0x1cfc4098127023e 0x200a1bdc2df020e)))))) (q (q (q (q (q (w 0x11fc3fa43ab87b2 0x209428281fd11a2 0x14241c1878b09e6 0x11fc175855e878f) (w 0x28c118815109ee 0x1a1c33e85930786 0x1cfc3df83c70a36 0x3132051c3bb0f16)) (q (w 0x250c18f8a2905fa 0x128c32d86550c1e 0x9ba1e3c3d9049e 0x2ce2201c53f15b6) (w 0x93c41444278a12 0x115444887e489e7 0x2e1c37344f7889e 0x21222a2c2bb05a2))) (q (q (w 0x1254118455f84a2 0xfbc1a683cd009e 0x196c2c9855f0d8e 0xfbe0fe82070eba) (w 0xfa41e680670d8d 0x200c1f784a107a2 0x120c414834d0f16 0xada1f7c815143e)) (q (w 0x81c0e282b30282 0x2ac45988af2892b 0xa6c62e45bd902a 0x22ec51a464783e6) (w 0x16de29c85b68eab 0xf6c574475d8876 0x29942a482b6904b 0xb4c15a454981be)))) (q (q (q (w 0xf9e1f381549093 0x221608d810f17c5 0x230a1d3c3a7071d 0x3143b148c1959a) (w 0x29b463848d98daa 0xfcc08389d09243 0x252609780e89267 0x198a4b0ca6b0aa1)) (q (w 0x23f2331c501074a 0x53a4b3c0c102e6 0x27360b68059022e 0x27ca42cc17310b1) (w 0x2f6c3cc49d1849e 0x116c061843a93af 0x29ae18982f494b7 0x248a4eac17313a9))) (q (q (w 0xa1444b4a6d8a12 0x238253cc21f0642 0x542470c02701ae 0x1454251487190e2) (w 0x1814327854f0642 0x29ee2df884f10ea 0x97a215c42b0175 0x236a12fc1af0366)) (q (w 0x8045bb8b7f009e 0x83402f80f691b7 0x1a9c2694a9d849e 0x24b412181f5009e) (w 0x309c49646a78392 0xfa42504ad38392 0x2ba61038b7e95b7 0x2b6a58dc1d516d1))))) (q (q (q (q (w 0x2cdc1324b2b91c6 0x13960f284e49673 0x2ed256cc27515b1 0x26143b94b3d8b36) (w 0x148c29f4b598ef6 0x148e34784390816 0x10e419583f7149d 0x156c4948905014e)) (q (w 0xd04251864f0aba 0xb404386388657 0x21e0bd87a8805b 0xb5460143f79002) (w 0xfcc4e7443985a6 0x18e6429831c8ab7 0x1e72429c0150ced 0xb143be4a4f98f6))) (q (q (w 0x3343b14b618f2a 0x1eb40b6870496ef 0x1fcc08d879082db 0x20b4162820c970f) (w 0x1e7a3d5c7790f56 0x93c1174b9b97fa 0xf6427b87d29753 0xff23e9c3d1105a)) (q (w 0xff621e843f0812 0x128424f83d109ed 0xdd404a44098f16 0x25c2017c339005e) (w 0xc7a1bac8d105ca 0xdd417182eb0102 0x2942175c24f00be 0x90c0744375874a)))) (q (q (q (w 0x250c127851c89ef 0x5840c98ba094a3 0x164c118804f00ae 0x3a41278a290d0e) (w 0xc4c17c81fd0b4a 0x154c5cb8509023e 0x2b925cbc5571712 0x31dc32e86270322)) (q (w 0x266428486bd0fe6 0xc4c2a985a51712 0x31b43f24ba1823e 0x19740c8844f1622) (w 0x1e2c36388290c4e 0x29a44cc8ba10aaa 0x14242a985a51732 0x155c08f83131712))) (q (q (w 0x10b4025465d972e 0x12e0598571066a 0x1284027834d1855 0x22544718231181a) (w 0x6dc302860d143e 0x10b6241827b0cea 0x1c43a7865b181d 0x10b406e8165009e)) (q (w 0x64c0c88b891332 0x12c241862702ce 0x154c2d2820501d2 0xbe417b81fd0cba) (w 0x12e2ab8313023e 0x10b655885551811 0xbe423f81fd11d1 0xf6402f837b07ea))))))) (q (q (q (q (q (q (w 0x1f9463088291732 0xc4c16f81270b8a 0x155427988130e7e 0x1b6c32d45a5817a) (w 0x197602f824f15fa 0x24a40a8847f1555 0x2bf432d864f0786 0x2e6402f85551052)) (q (w 0x29a61618aa691d3 0x146c536c38314d9 0x2e5e22d8c42954f 0x17c36d86310145) (w 0x1e2c40987bf0e7e 0x8fc0f5812e8147 0x15a42814ba1840e 0x2ca42a94bad895e))) (q (q (w 0x12544614bb18aae 0xfa40b787030626 0x2b3c12e88290d8e 0x81c40187f51562) (w 0xe3a558c5570aa6 0x2cc49c833500e6 0x8a423282f5095e 0x2ac41888add15aa)) (q (w 0x155c2a982071762 0x91416288709563 0x2ca44168779020e 0x6cc18685bd05f2) (w 0x154c1038ab1035e 0x2ac6401817b0aae 0x99c4c0c2c51301 0x16f417a882d0ef2)))) (q (q (q (w 0x200c0bd81b3061a 0x81c11f82451742 0x2ac4027812f0376 0x2b525d8c5570aa6) (w 0x2ec40dc8add0162 0x2054558804f1742 0x2c62ab8553040e 0x2b54257806f1271)) (q (w 0x2e8249cc20715ba 0x2ac62ab855300de 0x154c2ab89390859 0x75459288cc9273) (w 0x1424162808b166e 0x20b43bc824504ca 0x16f459488290ae2 0x24e40d9830d053a))) (q (q (w 0x81c05887251562 0x22e40185530aae 0x12243638b2b0c19 0x1c0c3c58371041a) (w 0xbe43bc811f058a 0x3a440187f50b7a 0xc340d981af0116 0x2c62ab882d1052)) (q (w 0x260c5a28c250cf1 0x19543078943063e 0x1c0c2448adb0cb6 0xfa42a388950096) (w 0x204c39f86c7031e 0x7f41b8804b8e4a 0x9f4414882d0162 0x3a427988030fea))))) (q (q (q (q (w 0x200a058c7250116 0x1282132c08b06e2 0x250c471851b092e 0x27cc305860d09c2) (w 0xfa40d482cd041a 0x994363804b031e 0x1fd43df84ef105a 0x22c07484f31006)) (q (w 0x20a42a981fd0e4a 0x14746168b248097 0xfa413286c684fb 0xaec461827d04cb) (w 0x250c18f832105fa 0x200c32d86550c1e 0x1c9404580e909e6 0x2c4414804b0aae))) (q (q (w 0x1c9413288028163 0x47c17c42659052 0x994250427d8626 0x1c0c24481870162) (w 0x155c392804b04fa 0x20a2025c8030fea 0x155a058c5090a36 0x183c18f82fd1666)) (q (w 0x53427984a10cb6 0x22c0748489024e 0x200c025817b0fea 0x104404e896284cb) (w 0x4cc0988059073e 0x213c2dc8945029e 0x247c302860706ca 0x43c244817b063e)))) (q (q (q (w 0x27417e8b32813b 0x1cfc2ab812704ca 0x13cc3fa88130f7e 0x12c0a6808b01d2) (w 0xd5c3f2409d9006 0x12040278435079a 0x213c3228151029e 0x40a098ca270706)) (q (w 0x1f945888133832e 0x1b1c1ab8017001a 0x9960278053079a 0xc242f281df0465) (w 0x23440a882110b82 0xc8415d828504ca 0x155c16f81310c0a 0x1c0c27988130e7e))) (q (q (w 0x200c3fa817b11d2 0x1b9c00681328263 0x2f42d283cd0d8e 0x53c02780530576) (w 0x183c1e186db0642 0x41c098849f0cb6 0x204c3df873f05f2 0x23a42ab831309e6)) (q (w 0x1c0c40187f502f6 0x22c074808307a2 0x4c604e87030096 0x12bc41685451185) (w 0x2c42b88503053a 0x195430789430642 0x154c09884a10cb6 0x5ec04580e909e6)))))) (q (q (q (q (q (w 0x1c0c18988030096 0x1092058c557013a 0x65c48080fd0172 0x318437387e50046) (w 0x14c05e85a50d8e 0x2e644278151029e 0x20a4416837b0a8e 0x1fd42a9808305f2)) (q (w 0x5ec04580e909e6 0x1c0c18988030096 0x15ca098c557013a 0x5440a780c900b2) (w 0x224448689190fca 0x20a41d583e31732 0x4c41e884990106 0x1cfc23c8487090a))) (q (q (w 0x3a43fa88130f7e 0x200c025817b0116 0x20a2041c09d0e06 0x238c250809d8fa6) (w 0x2c418f891f0c1a 0x22c07484f30106 0x20e401804b02f6 0x14e43b488ad103d)) (q (w 0x12a427e833b0ae2 0x197c18983cb079a 0x23443088703009e 0x13bc23c84850912) (w 0x13cc3fa88130f7e 0x12c0bd808b01d2 0x154c2ab808303fa 0x1b1c1f183df07a2)))) (q (q (q (w 0x20a41ec8b9907d2 0x1b9a058c82d1006 0xc843d582d113e2 0x127a098c82d0c1e) (w 0x5ec32d809d0162 0x26fa04ec8030096 0xc843d5822f1662 0x27430785930262)) (q (w 0x22c07484f3102a 0x7f4401804b02f6 0x154c2ab8083040a 0x2cc44de409d9052) (w 0x183c09883210f56 0x257459240b1902a 0x2c4343851d09ae 0x151c44a822f0376))) (q (q (w 0x13cc051882d1732 0x12c0bd808b01d2 0x20c10281fd1006 0x27441485530aae) (w 0x13cc5c4404b9712 0x155c1228b2901d2 0x8c0cc40838aa6 0x21a40268097012a)) (q (w 0x1c0c08788d1009e 0x2e641b88b0507de 0xf441f483d90d8e 0x3a404188030fea) (w 0x8140fe804b1652 0x22e41485530aae 0x196c44a8a990161 0x20a404584a10a8e))))) (q (q (q (q (w 0x3a404184831006 0x8140fe804b1652 0x2e2441685530aae 0x238c3e9849e8117) (w 0x15143d540958c1a 0x102432d860f0642 0x140c41684af074e 0x200c2b388290a0a)) (q (w 0x2ca407480830906 0x22c2ab85530096 0x2542c8408b9712 0x2c6c1d340958c1a) (w 0x81c2818923095e 0x140c30084ae812f 0x8144f881b8813b 0xdc458288e9013a))) (q (q (w 0x25c074825f04c2 0xb1416887790dce 0x2e2441680950642 0x20c04585671052) (w 0x1fd440a85530aae 0x1e2c02584831006 0x1c5c13e86f88097 0x3212041c1770306)) (q (w 0x155404186bd138a 0x155c2a982070096 0x12bc435408b9712 0x81c12e806d125a) (w 0x2a9c1dd40959742 0x8e459c409787ba 0x143c2578b290d4e 0x2aac1c189230a0e)))) (q (q (q (w 0x81c1ec85471252 0x155c2a9808b1712 0x15543fb87e90fe6 0x2e6204ec04f0096) (w 0x27604e80a380e6 0x155c18683110859 0x1dac0a0834e8163 0xbd413382a91302)) (q (w 0x2e8409781bb0162 0x22c5c48207013a 0x15543fb85570aa6 0x914594408b8096) (w 0x154c2ab808b013b 0x155c04e85528117 0x18144948096813b 0x2e8204bc60b1286))) (q (q (w 0x25c2ab85530146 0x1af45d0804f013a 0x1fcc2ab8553012a 0x125204bc04b0aaa) (w 0x230c051c207159e 0x62404b831f05fa 0x15540d780950d7a 0x155c2a982070096)) (q (w 0x25604e808b1802 0x29a425784b10ed5 0x1cc582817110d6 0x8e40378b37001e) (w 0x22c60087ed009e 0x12c2aa8b29013a 0x2b7204bc5570aa6 0x4c659881d3095e))))))))) (q (q (q (q (q (q (q (q (w 0x181437c817f0641 0xa8438b88f704fa 0x4c43b582c312ce 0x99c04b812f0376) (w 0x1fb404a80b105ea 0x154c103804b0aaa 0x2740458c010aae 0x5cc10c408b9712)) (q (w 0x25e0b3815e812b 0x2ca04ec28f04f5 0x1c41d3838f066a 0x10b4102850f0a0a) (w 0x155c14785530162 0x1fbc26c89f28167 0x2e64269818907ba 0x18c03880130d7a))) (q (q (w 0x2e24127804b0aaa 0x15543fb808b01d2 0xb5460087f30096 0x12c2aa80b303ee) (w 0x2ce04e80110576 0x70c0ff82151601 0xe42c185d70bba 0x213c44a81510462)) (q (w 0x24f43028687017e 0x93c10688f30e9e 0x13bc0ed87f70fe6 0xa7c15d87350f66) (w 0x154c60082dd02e6 0x3a4025855505be 0xa3c5c4804f0116 0x2c1404e82ab0aae)))) (q (q (q (w 0x20410640bf8166 0x1fcc08387e918ea 0x2c4216820505f2 0x2cc58280bf05aa) (w 0x155c15d828f013a 0x3a402585550aa6 0x2065c4804f0116 0x30fc3f4409d9686)) (q (w 0x113c59981970d7a 0x300432d80fb0202 0x1fac2ab8a690db6 0x20402787350f66) (w 0x2c1402585550ed6 0x27413d82930cda 0x2e241278007001e 0x3002059c08b01d2))) (q (q (w 0x2fe0b3817301f6 0x26a204ac2c30129 0x3fe07d80ff06fa 0x1fcc3f48c750165) (w 0x3002059c04b0aaa 0x20c07d87d716f2 0x5743f98007148a 0xbe4149815912d6)) (q (w 0x155c059866d04f6 0x99c5c4808b01d2 0x155404e876b0102 0xe8c53c40838096) (w 0x19f403e8b470a36 0x179c44a85a30c0a 0x25c4b8823107ba 0x1fcc35e88331732))))) (q (q (q (q (w 0x13bc0318071001e 0x22c07487350fd6 0x2743b58b89009e 0x154c0fe804b0aaa) (w 0x2ce2ab808305e6 0x22543028bd90419 0x1fcc05f824f0462 0x9ec149800f000e)) (q (w 0x20c0fe80b3160a 0x1554040809d0ed6 0x13c04580e90096 0x155464240819712) (w 0x41c49540838096 0x155c04eca9305ea 0x93c5828081009e 0x20c04580e91712))) (q (q (w 0x5440838a928167 0xbf43518605109e 0x155c12780830166 0x2e24027808b01d2) (w 0x15543f98b050102 0x8840a840838096 0x2a4c04e810705fa 0x2f645c4409d849e)) (q (w 0x782059c04b0aaa 0x12842518363167a 0x238c11983bd00fe 0x183444a89290b42) (w 0x2fe1ed86050c16 0x2cc098c2b10ed5 0x1fa405f83210576 0x4407387b30fd6)))) (q (q (q (w 0x47c37c80711732 0x18c35e824d1526 0x13c04580e901a2 0x155c0418b890102) (w 0x1be2059c04b0aaa 0x2cc04b8183023e 0x155406880630d7a 0x155c0418b890096)) (q (w 0x2ce53e87e8812f 0x4c2099c3130cf5 0x181419082bb0586 0x441268231112a) (w 0xbd44b5815d03fa 0x146a098c04f05ee 0x2e641ee83bb084e 0xbc4494894300e2))) (q (q (w 0x2a4c302860b12d6 0xbf43f9824f0d46 0x25c60080b30262 0x13c5c480810106) (w 0x12c2aa85530aae 0xe2a040c08b01d2 0x1f401d83950426 0xf743f9403b8776)) (q (w 0x2eb201dc4ef0076 0x9a414640839536 0x15ec2e384130596 0x4ac0ff85db0bb2) (w 0x7401882130082 0x20c1e8807f00fa 0x168401e803b1732 0x182430589290b72)))))) (q (q (q (q (q (w 0xc7c4b886050c0e 0x154c27782df049a 0x3a439a87b30fd6 0xc4c37c82fd0116) (w 0xbc408380b103b6 0x15545c48c010166 0x173a00ec5570096 0x128c250821508c2)) (q (w 0x101c3f987e90a36 0x2e6404183d11102 0x1ecc3f6855309de 0x238c305894305e2) (w 0x2cc17e831f0c1a 0x2e2402585551802 0x146c3f940318aae 0xeec1c185050a12))) (q (q (w 0xee02585550aa6 0x1fcc01ec3d90fd1 0x24a44a180310076 0xc7c4b886050c16) (w 0xbc417e808b01d2 0x7435e8b890166 0x762ab804b0aaa 0x134a018c24f0fe5)) (q (w 0x6a020cb190782 0x941ba833b02ae 0x2e64609838f0772 0x14141c180411536) (w 0x146c28e850909ae 0x1814494801d0102 0xc7c3f9860b1286 0x154c04580e90062)))) (q (q (q (w 0xbc45c480b305fa 0x12c2aa80b1039e 0xf45cc401d8aae 0x12c2aa83d11536) (w 0x12c2aa87f3003a 0x15a42818552803b 0x155c178801d095e 0x961f487f2803b)) (q (w 0x2ed410f859b0041 0x146c28e836b0b9e 0x128c250840d0fe6 0x250c2d088e3004a) (w 0x1af418f860b0c1a 0x58c3f489c502ce 0xc400e80e701a2 0x1ecc3f5855309de))) (q (q (w 0xbf4040808b01d2 0x12c2aa83130df2 0x2c40ed85571712 0x860688164803b) (w 0xb0c29289b50fed 0x3743eb876b16ea 0x21d42aa816501be 0x1fcc127831f0c12)) (q (w 0x740108c010166 0x22c074804b0aaa 0x765c482fd0102 0x15c1ed874f174d) (w 0x143c1154025849a 0x1244f882610372 0x1fb40128b990d76 0x1fa40b38021023e))))) (q (q (q (q (w 0x3a406881631712 0x2042a989c50d7a 0x9c402585550116 0x962ab801d05ea) (w 0x304c15d80bf05b5 0x1f5c63085491732 0x1fac01287f708aa 0x47c37c80e70f66)) (q (w 0x9343f481670042 0x3a406881631712 0x155c04089c50d7a 0x9602585550116) (w 0x3422a844b0fad 0x3622781010fee 0x183c018c9830fed 0x1fcc00689c30cb6))) (q (q (w 0x1dac13d88c10526 0x1fa40b382f5004a 0x3a406881631712 0x20400e89c50d7a) (w 0x12c2aa808b0aae 0x1fbc1e8894a801b 0x8c40d284a31826 0x1814306889511c6)) (q (w 0x1af41268031004b 0x136436787ee8063 0xb1422a89f30fae 0x113c3f987f707d2) (w 0x9343f481670062 0x3a406881631712 0x340fe89c50d7a 0x12c2aa808b0102)))) (q (q (q (w 0xb541698c088063 0xc43b582b5007b 0x344006820505e6 0x20402585550042) (w 0x28ba006c5570aa6 0x1fb42ab8553040a 0x2a52010c04b0aaa 0x8601080318396)) (q (w 0x2a540eb84af0a05 0x9c40188c090a1e 0x12c2aa802105ea 0x862ab8553003a) (w 0x2cc1618a8d1269 0xd6c4ce8a0c8063 0x6fc3eb87ef0d9e 0x2cc4c78031018a))) (q (q (w 0xbd413387f31712 0x742ab808b01d2 0x843b5800d1802 0x2e6200ec04b0aaa) (w 0xf441ec80319536 0x183457288e30946 0x1fcc5c489350fd2 0x12c2aa816302ce)) (q (w 0x3004040808b01d2 0x149c1e94041801a 0x1043b540498a4a 0x10602585550042) (w 0x2e2449a88631751 0x1f40b3816280fb 0x1043f781bf0fe6 0x3004040808b01d2))))))) (q (q (q (q (q (q (w 0x7f4010876b001a 0x760258555003a 0x15544c780490fed 0x22c07487f31712) (w 0x843b5800d1802 0x7406f87d7017a 0x2ca00ec04b0aaa 0x86006804b0aaa)) (q (w 0xc43f7401d803a 0x128c34f83d107b2 0x183447187f715ca 0xaec00687f3041a) (w 0x3a400e8b890042 0x1fa402585550116 0x232006c04b0aaa 0x1a1c01d401d811e))) (q (q (w 0x17c1ec86db0c62 0x155439a87b30fd6 0x2c1404580e90096 0x1fca010cb89001a) (w 0x2e2404580e9041a 0x1814642804b0aaa 0x6fc00682a511ee 0x2e24162808b01d2)) (q (w 0xc602585550ed6 0x1a7a01dc4d90fe5 0x321422587f3089e 0xb1401880bd1786) (w 0x2c1404580e90fee 0x15543b58b89001a 0x14942a640318096 0x2e62020c9f708aa)))) (q (q (q (w 0x2041e883d9079a 0x12602585550fd2 0x85426981bb1751 0x103422f85cf09ae) (w 0x1284450851b0a3a 0x22544a188e30092 0x834302860b0c1a 0x1fa43fb8c75058a)) (q (w 0x12c2aa87b309de 0x93c2a9800d160a 0x1dac04580e91712 0x12c2aa80310fde) (w 0xc602585550fe6 0x24ec3358c8510dd 0x93c018833b058a 0x3404580e9037e))) (q (q (w 0x15543b58b890fe6 0x15543f787f70096 0xf642d6407d8096 0x21d402088931732) (w 0x181430488f71252 0x1fdc63a82c50642 0x1dac0068b050fd2 0x1fcc12780310676)) (q (w 0x3a45c4804b0aaa 0xc603e84c30116 0x2962020c6870a39 0x48203ec6410d3a) (w 0xa1417c8309024e 0x7f40ef82fd0422 0x190c49f88dd127a 0x4a44e3407f85be))))) (q (q (q (q (w 0x16404f8b7b11c6 0x24f4375814f0c1a 0x5cc1688a7b0642 0x1fba041c457049e) (w 0x2e6419d807d0c02 0xf6402486bd1802 0x1fc4508c3f0186 0x1ecc3f586db0cb6)) (q (w 0x155c0188b050e6a 0x3a45c487f3049e 0x11540068c750116 0x12c2aa87e90fee) (w 0x1af4300803080fb 0x2e64025855500a6 0x2c1404580e900be 0xf44bf4053801a))) (q (q (w 0x155c02984af1312 0x155401887ed0aa6 0xc406b80538096 0x30c041407d80fa) (w 0x155c16f807d1802 0x34582808b01d2 0x1fdc3f487f31712 0x2e6203ec04b0aaa)) (q (w 0x22841ec80491126 0x310c190860d11c6 0x1fdc58282d108c6 0x3a45c487f3049e) (w 0x343f48c750116 0x12603e804b0aaa 0x142424182ed0ae1 0x2e64514865d0042)))) (q (q (q (w 0x9c4343841f0b32 0x36c029809d0db6 0x1f43eb80491802 0x1fcc3f4824f18ea) (w 0x345828b890062 0x1cd404580e90102 0x15543f687eb0f66 0x15c2006c5570096)) (q (w 0x32010c4c1097e 0x5d4370403184ee 0x2e6a024c71f0ffa 0x311436f871902e6) (w 0x1ff42e286e08097 0x14e3f7871f0fbe 0x1fea03ec05f0e3d 0x2c8c400407f98b6))) (q (q (w 0x81c281408195c6 0x22e13988488107 0x6e2046c3670ce1 0x10f204bc1ed12be) (w 0xe941e6409d818a 0xa443fe409f879e 0x6400b89ba8163 0xbec18981208167)) (q (w 0xe4432c84ff1676 0x374007809f079e 0x30e059827701c6 0x13fc56684f5165d) (w 0x9dc15c81cb14ca 0x36c077853281b7 0x27c1e7839109de 0x9dc06182b90022)))))) (q (q (q (q (q (w 0x4460c40c38166 0x26c462e8b9481b7 0x9dc29985430aca 0x257c49981f28253) (w 0x1f5416e845b0536 0x9dc09484ad1076 0x1f0c4dd80bd0f96 0x4a636c879902e6)) (q (w 0x20ec3e68b970fa9 0x285c4af822316a6 0x213c4ea81071382 0x4bc074820d0c0a) (w 0x1f0c38981730252 0x35c07180dd0db2 0xaec05982771376 0x1e643e880db14ca))) (q (q (w 0x27d442b8ba88253 0x4ae566829b03fa 0x136409584f516a5 0x29943cc87cd0faa) (w 0x3a40e581bb0fa2 0x30c09481d703a2 0x7f4544869c8257 0x1f5459d84d90a96)) (q (w 0x12b429985390aca 0x75c07487cd0256 0x1e6409481bb03a2 0x299415d80c30fa2) (w 0x2cbc2e840c384ee 0x270411180970253 0x25e14b81ed04ee 0x1b52095c5650a65)))) (q (q (q (w 0x181418e87ad136a 0x4c62df884f10ea 0xad415c8097142d 0x16dc52d409784ee) (w 0x55e43c820c8283 0x8320aec4551149 0x17c36d4171951a 0x70e01882b28333)) (q (w 0x27ca0efc3410ccd 0x29ec0a741e18576 0x87e0e880e88427 0x88612c86910c51) (w 0x3743908173139d 0x31f4488834b186e 0x27d40f984ad07e6 0xa6c3d388270dc6))) (q (q (w 0x2e540838a2d05a6 0xc340d98553142e 0x1f8461b843a8457 0x9a6256812a84cb) (w 0x1c82138c2f10c39 0x1814427814f01ba 0x26ec0bf80bd063a 0xaec16a81ed0dc6)) (q (w 0x9ee2a989c1020e 0x9ec33b81cd04d1 0xc4c3d38b510dfe 0x8ac2a982710622) (w 0xc445a841cd85fa 0x8ac2a98677038a 0x89c5a84269839a 0x36c0e88ae10476))))) (q (q (q (q (w 0x8ac2a982f104d2 0xfcc132423b839a 0x181429c890503e6 0x5cc61b831d11f2) (w 0x2a943d388270dc6 0x37415d82d50e42 0x2f4100885316a2 0x73411d80971382)) (q (w 0x736115855305fa 0x36c0b9855b0c8d 0x3743f08c370e42 0x26ec55288270dc6) (w 0x2d440e282d50f4e 0x8ac4068201145a 0x73450b81071676 0x35c16e41c58aa6))) (q (q (w 0x8d462985e083e7 0x7f43d380c300be 0x7cc4dd81bb0576 0x3a45ca81ad1676) (w 0x154c11581cd038a 0x196456082dc8477 0x8ec39081d7095a 0x285c11581f31376)) (q (w 0x2cec0e28b95035a 0x154c5328553039a 0x7165328552835b 0x1c5c3ce8a4f0c71) (w 0x4c40a087ac839b 0x181418e86d50f36 0x53c2df884f0c76 0x1d742a641318576)))) (q (q (q (w 0x182422d890510ea 0x1c3c18e87270c0a 0x5a409886cd0e2a 0x7142a982fd0576) (w 0x38c06b80dd0626 0x154c59d89c1020e 0xf5c2894131817a 0x12b456c89370ae2)) (q (w 0x6cc2a18a4d0416 0x5062a980b3035e 0x7ce0f8812918b9 0x7ce0f9874b0cb1) (w 0x36c0e282ad0416 0x38c17881410aa6 0x35c0e289b10262 0x187411181f28283))) (q (q (w 0x38c0a08a1712be 0x714156855301b6 0x4a40dc41318262 0x50619e82dc8253) (w 0x30220f9c05f1725 0x88e59d8acd0622 0xaec07481f30185 0x88c0fe87170376)) (q (w 0x4c40e289bb03da 0x6b42ac879d0aa6 0x4a42568a4c83e7 0x26ec0f6820103a6) (w 0x8ae0e285530262 0x1e740f9817b0fd1 0x7b4111822b0e2e 0x15640e281311376)))))))) (q (q (q (q (q (q (w 0x5020f9c553035a 0x88c5e886591582 0x26ec04b81ed03e6 0x6b42ac81c50262) (w 0x1ad2098c78f0aa6 0x4fc379870f02d6 0x5066518516827f 0x4cc63a855918f1)) (q (w 0x5ae3c7884d0282 0x23b20d6c32f190d 0x12d427241c582f2 0x88e0ba85c483e7) (w 0x882017c1b1005d 0x5ec32e422187ba 0x12602480528457 0x2fa029c2eb07e9))) (q (q (w 0x118c14540bf80ae 0x996103823e8477 0x8820d6c3330359 0x61405f422182ee) (w 0x6164e68150817f 0x9a621d8b570a99 0xcc4fb8b8d0a99 0x9ee0688aec84e3)) (q (w 0xa0c20b80a10805 0xb244bb80f10546 0x17f42da845b018a 0xa2e48286930c82) (w 0x150c12081f50251 0x14d403781d509a6 0x6e2146c5531036 0x14d43a581f50a86)))) (q (q (q (w 0x75426a84d300de 0xa342ac87ed0fde 0xfcc41a87cf0682 0xa2c21e843b0676) (w 0x147c1008bf108b6 0x3142a982df02d6 0x2db2146c1310086 0x181447b82a50376)) (q (w 0x2e7417e82c3063a 0x10c062828d05ea 0xa360b5813102b6 0x1a7430789351765) (w 0xfcc29a85390a9a 0xb24145843b173a 0x154c28f8bf108b6 0xa3407482df02d6))) (q (q (w 0x56c0988043018a 0x238c5718846851b 0x2134162831d0c1a 0x57c49282fd173a) (w 0x10c218816b05ee 0xa346258bf10262 0xc8412c8bb2853b 0x122424f865b0c1e)) (q (w 0x5ac2ac86ff0d86 0x2fc40988043058a 0xcd428985708557 0x154c29a840115ae) (w 0x123c1f28b70855b 0x6e41838305091a 0x150c47c8ac3113a 0x1be435e82ad0a72))))) (q (q (q (q (w 0x1fb439a87b30fd6 0x2e7422a82c50556 0x312c14e82f1109a 0xa34099843102d6) (w 0x8045f881310086 0xa7614680d10aa6 0x26545a885591811 0xbd4188830d00de)) (q (w 0x1c43e7429d853a 0x9344c18025017e 0x1ecc3f586f90d7a 0x4cc0b584550556) (w 0x3a4098804301ce 0x2fc4146829d138a 0x960fe8b9d109a 0x6ce0d9830d1729))) (q (q (w 0x4c4b781f709a5 0x73c146813302b2 0x6e42188659095a 0xa740d985531236) (w 0x9417d82f50622 0x2fc422a83c682b3 0x1f3c2b2856b1766 0x56400d884d06b2)) (q (w 0x6e42568027039e 0x5ac2a9891b0cb2 0xa740d980e90862 0x34417a8311173a) (w 0x963c7828d004a 0x5660df84d91691 0x2cba0d9c4551585 0x18da126c311061a)))) (q (q (q (w 0x223457a81f500e6 0x186c0a9428d86b2 0xaae4c5870a853b 0xc741b5828103e5) (w 0x21d4302854b0a9a 0x213c0ce8247049e 0x23fc49e89db0b7e 0xab6066805f1702)) (q (w 0x10fc2eb83410381 0x24142c181a716ce 0x68405485ef11ee 0xbf418e89910c0a) (w 0x28c4019810705ee 0x33416f8b8114ea 0x68626283448153 0x6860d080ab087d))) (q (q (w 0x27dc18280330bdd 0x17f418e8a751462 0x9ba0d3c60f0786 0x1a3c2f58a1d0342) (w 0x6ac2c4857f0be6 0xc840ee8281060e 0x18145b389f7063a 0x3342df884f11d6)) (q (w 0x77413441a1858a 0xc8422c83070563 0x1a7430281a1063a 0x2804645884f0c82) (w 0xb14087864d034e 0x77418442b3819a 0xa061908281042e 0x28c44278605063a)))))) (q (q (q (w 0x21cc0668a011916 0xcce37f82cb8626 0x5ac2a9851f0566 0x10c162878f05be) (w 0x2c1c5f88b9d0262 0x1eec405873b004a 0x5ac19942b38ab2 0x2e74162878f05be)) (q (w 0x10c0128b0717e2 0x1564405873b0262 0xe141fd84808667 0x17b430b826f0916) (w 0x7742e481ab04d2 0xc741908305060e 0x1904324869d0c0a 0x69c5008c8b109e))) (q (w 0xacc199810f0c9a 0x156439d880b0f76 0xb7c0b585530a3e 0x2fc45ce82c50f1e) (w 0x10c0128b07019a 0x2b38262 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979736741134346),(6,242),(14,66498631664601462463430801),(15,12215115830),(16,15369732284),(18,128654807130199),(22,4624854908588223342843527471177865),(23,537330057645358923178858102924),(24,12550856883),(29,66527500755034),(30,833266547921461338),(31,1058472916629209118),(32,1945617168411000880),(33,15704965174),(36,1035945572643831910),(37,10604445729),(41,18777373877036474857614573520034168858),(52,133605495595214),(62,8486213898727913283599),(63,15369224225),(64,13825605713),(65,1062978719843836079),(67,61579160985631),(69,1094475326912929942),(70,297137347494756763937762803746),(74,2398324455051618361358),(75,1094477526070411414),(78,12617969311017995788313),(79,113813212414094),(81,1058448729051619497),(83,562165413741641321675455296180960576946210),(84,26126427129265940787575402574431980960094540267551),(86,10201727009),(87,15089733908563597959195),(88,1884256),(89,133604018970807),(95,53337301812014360908795231627752177681),(97,133603213631566),(103,14462634693044667080722),(109,133603213631631),(116,1425454),(118,1058448728716075162),(119,134706483552362),(123,1445681871819456526),(127,564567458592767445992035500180),(134,85765866643483),(136,711654509138894875),(137,70424098443154899761487904),(139,117570471175457090184601610),(142,222849156487367541195838472202),(145,1094503917571203273),(148,1094473677444317352),(149,133605830926514),(151,1058448728514674830),(152,15704973490),(153,102816283877533),(159,86871888756769),(160,128653330227233),(164,11843318655411645177888),(171,299616552525263421529146122272),(172,36574175471421784959868953),(173,15704719384),(174,113643491678320666228826199),(180,86871888822305),(181,15704932385),(182,85769960300575),(183,3579078221848289452046),(184,279794095989347741577211330592),(190,12322861933837510909966),(192,702645112270495777),(194,529526884168629542562048714466553277685786),(204,71946493708433412669367604883407241247),(208,18883618688712990746939405889533536473787065782149975063650333),(210,11142297321521979711530),(211,589388002770738417019819339684221330645021),(213,14905419600110310195234),(214,14430052505),(217,36574286124867380379582496),(224,1324114368627277863),(225,102816686727334),(226,3579082724898160984081),(230,47758325664285805351485462),(239,12618523262569463603279),(240,55916988589755603762937888),(244,15089733922307694649371),(247,127008761110703),(249,277330306866150144393750085666),(255,10994736881380184383498),(262,11806425149669892284448),(265,20106865588719031604152231754050256918),(268,16926990841650492131713038),(269,85769423954013),(271,12282290222),(272,34156139256653302219358225),(273,436899197472727065),(277,18777373921610477701906416211834716191),(285,164715609380834053906844411840907626881046),(294,124807254859944),(303,12148154542),(304,11879694480),(305,31435871654542306642878486),(306,1058448728581857422),(308,511841506800300719987525046715560516452374),(309,11437247068317056942099),(311,11289920815357093109778),(312,34348745257497599698115149610225852366472685510671),(317,96217939001497),(318,102815747006621),(320,435578046327256215135172838504428099338268),(323,14942272563556993196059),(325,849263441162063704976221536281),(326,15503843503),(328,843872),(330,1094498968359354550),(334,279803768244540444497489870862),(340,12416606375),(341,819742001720664094),(342,164715941464694302614419720960129257177119),(343,1616822506151526422),(344,4193005623708063498137805182693874499825491990),(345,128654806573143),(357,17083285366341540622992414919001468336006286794780),(364,12416630936),(365,11806208971939372072977),(373,34155069282443334821085215),(388,247606446115881701997610811420),(394,103915124400186),(403,188022327369750),(405,155185875094005305429377127046689518272544),(406,2434136767347830231678982132613144),(411,963870386419859479),(414,133605830910133),(417,1468220762757857351),(419,1468229559387750471),(421,1753174),(423,101167352111254),(425,963870386016690230),(430,123616354638624696635285538),(438,222109201236019),(439,38219077857660543034895253730585075744),(441,128108541436054),(442,7564079388915934544008),(444,34155991763780352531103776),(448,65289669010057027776749704),(459,13245271208861257801798),(460,11812593815),(467,14832746699),(473,13356171447),(474,31131869222130632009891854),(481,3547423),(482,14206428078128464511811598),(484,968388282987135121),(489,4464634531228745654297),(496,122407908650548009959440401),(499,26297162157915291007500302),(501,2028478670243140771177216585777168),(502,63173938059685388611739663),(507,7516463135),(510,846853145309220564801958363154),(522,2028471240184721324206693776793610),(524,240188176272891670371462545434),(526,10551893412126692392977),(532,1035927977369919527),(533,121508115742869),(540,833266547921461360),(552,708158528884607353648211812366),(562,129206173704365),(564,1026940026482163865),(566,14564376728),(567,7626485626920758319577906935300162),(584,3431499767861029175324),(585,1094492921246490777),(595,252569993078376515249381892130),(596,194621209395299),(598,15705358563),(601,16443400371),(606,1892581),(611,14362214489),(613,31435871654537908059422734),(615,127008761389254),(622,13577348635934461657136),(623,1040432681274703918),(625,1058459725644292241),(627,13282196222757367775272),(629,127008760971415),(630,15638003880),(632,102816485294234),(634,1094503914618151085),(635,93469629595694),(636,12618036865563303231567),(645,2941263),(656,1040455770481934478),(657,123323051700608133906350132),(669,13872496542212319518776),(670,1094503917571096746),(671,1675403390463148084),(675,1020099166546597742856454406176),(680,1523808),(681,1982698),(687,11142342353119804121105),(688,123617129618052973334986786),(689,15200626076826045120544),(694,127008090284182),(697,1751936541212688394),(698,1860017436120989718),(699,1769950939722170378),(700,8670739917045080899614),(701,1787965338231652362),(702,917563),(703,14315123789751604543522),(704,2312442300355490579888528234397714),(706,786491),(707,1842008533760098314),(708,15089887040847405711394),(709,28110882973792946496987150),(710,1508763056686546982),(711,411078048925822023393198867443441444667426),(713,3547439),(714,114363102060686),(715,133605831155925),(716,1026938926433222798),(718,118761685901495),(723,14499591230488700059682),(725,3318037),(726,12322785372643577421855),(728,3449113),(729,3514649),(730,3547417),(733,1523819),(737,3514655),(740,14794739135668052885538),(741,117581244339748101828427814),(742,3187015),(743,32947139713123221101887532),(745,3186987),(751,932347937874485393),(754,3481903),(756,34155991687194967395319822),(757,3186995),(759,34456821090472030252523530),(760,1094498968627798199),(762,2892087),(763,299601136580997818180438376462),(766,3547447),(767,1094503917571219669),(769,4316799350066922192914),(775,3547457),(776,14942313105852063088706),(777,113811735838895),(778,3579064710499651502097),(780,1589806406348177440),(782,1053945129088696474),(784,1445717610041311280),(785,454634856505781752285016908601761049657410),(787,10738720922),(788,10551893412126692425745),(790,24181431311140196295327758),(791,3514703),(793,56826586155609843855182518111602655242),(796,19647258430245742634549270),(797,3449175),(799,3514711),(801,14508844018487257410486286),(805,827043686533867342118183862342),(808,14564376787),(811,29319845722928921377816598),(812,133605831131314),(817,1062978719844016334),(818,1657439569421598768),(825,14564376781),(826,11806735945873540644896),(832,8966176092744169619654),(833,103916332564659),(838,1819518578539003956),(842,500915750973232424705161973518060919259202),(843,1445722007819452472),(847,299615645461891771489036132384),(848,34155069322960886986653713),(849,11806425149670160719904),(850,824246703410585742),(852,279803768576604364068803043350),(855,15638143153),(860,113259361976353),(861,129206509478058),(871,127008090284191),(877,71946493676246668789299004826024402958),(886,12654903332112488210463),(891,96768768655375),(900,100949475365906288218857546),(909,10201276503),(916,118761685827743),(921,10588940058399664103456),(929,7600878300365559554063),(930,819754099772031030),(931,34155991763778153507848224),(933,8375664079363223412878),(934,11437733493362508881970),(935,1072111387911702669827462397966),(937,968376734893449358),(938,15680277460337350688838),(939,12483739702),(940,11806425149670160793647),(941,767592344306962147308412084274),(943,26599578080260235488075790),(948,127007553347729),(954,128655344189494),(961,963872582959571002),(967,1917114),(969,711652310518341665),(999,15705161806),(1005,1693488165703065656),(1006,1022632166377712273343293677590),(1028,1035926881885814886),(1041,113647623771502378138214455),(1042,29319845682389374684241934),(1047,827009236169709322316370542671),(1048,8412692695292820635790),(1049,9664077871),(1050,1053956125547159711),(1051,12322934001327489499206),(1052,125359158403281),(1054,936862535235526815),(1055,128656753631374),(1056,1026938926232289433),(1057,118761685901462),(1058,10604380193),(1059,106393368057717874364260432),(1061,3383655),(1062,1917024),(1063,3383583),(1064,2629919),(1066,1058470171072094378),(1068,2398346975798534291481),(1069,151046518514938761147261861910),(1070,126451421356128),(1071,126454038577241),(1072,69518842983037269615321177),(1074,10201464921),(1075,282277834454694390589498318875),(1076,1058459725644046478),(1077,1058470171071963311),(1078,1950076232918056974),(1080,19647110820264355939172366),(1081,103366643826715),(1082,3449209),(1083,299615645461932311582263738393),(1085,279803768724178316658479456278),(1086,12987052816778589241376),(1087,1697919188905623600),(1088,1026937277300465809),(1089,837722313356206107),(1090,851230361647308827),(1091,119311240405144),(1092,1026940026280878283),(1093,1094503917638443206),(1094,127558852591791),(1095,14497276047),(1096,118761685909711),(1098,3383599),(1099,269902968788123804504984715298),(1100,1697910392007360544),(1101,299615645461932312132019552281),(1102,36574286124865180886564896),(1103,1523832),(1104,12986944725439260139551),(1105,1765467132109586471),(1106,13872496542763753201752),(1107,12483543070),(1108,36573843362457421347078166),(1109,36573843430029008950460454),(1111,1523824),(1112,5313130711024602046502),(1113,15436562534),(1114,1035907085978312785),(1115,33853022344527157685223464),(1116,11437526296992653131814),(1117,3481959),(1118,118211527385238),(1119,3023207),(1122,114363102445735),(1123,36574286196933771651383344),(1124,12987485162342346924063),(1125,65288746528717261354746001),(1127,1445708812606111776),(1128,14508844018487257410519054),(1129,10551974489564368805902),(1130,8523422700980246069390),(1131,29319698112917294823981070),(1132,819738700904136727),(1133,3793243927188003799253202512371734),(1134,19647258394216945615552526),(1135,103914385440826),(1136,824251651280019604),(1137,3514721),(1138,279803768724178326555694850080),(1139,3481935),(1141,3449143),(1143,279803768576604378913216659487),(1144,1040449725382910154),(1145,34154552733070276633559054),(1146,1396217593001721878),(1147,3383607),(1148,36574286084320138514333728),(1149,240186664156269352916145717279),(1150,19647073926779507122053142),(1151,195611453197918226425913270294),(1153,26599578080260235488083990),(1154,3383639),(1155,3088727),(1156,10588822942266880737311),(1157,12987052816778924843040),(1159,122406174417886809864421391),(1161,117659958714422),(1162,2892119),(1163,12214599737),(1164,14315123807345938333762),(1165,16309330098),(1166,1589797059895279630),(1167,29319845722916825407553568),(1168,12215058489),(1169,1062978718233223343),(1170,932341340804694166),(1171,1094504467595583658),(1172,3383631),(1174,1040428282691272873),(1175,968388282987126926),(1176,2941271),(1181,13208413754460270542886),(1182,19647110820264355939139598),(1183,14508844000472858901004302),(1184,977394931881607310),(1185,3481969),(1186,10551947455322220896270),(1187,113808983597127),(1188,1058448727910498350),(1190,128656753606798),(1191,968376734893449369),(1192,12416630957),(1193,1035877396009836583),(1194,1035927975893524519),(1195,103366643761203),(1196,767579650770084912868771586086),(1197,118211393175694),(1200,12684951648),(1202,247607957051759260403119570954),(1203,2398324453952576544793),(1204,6862832853051513225232),(1206,13872496542762679066649),(1209,83567246254135),(1210,127558852665527),(1212,13208332681418425950255),(1213,113810192195734),(1214,1026938926433427615),(1216,36572404367797585294180384),(1217,96718529974000387191210001),(1218,13872496541113814548536),(1219,109413219557518),(1220,129207784399021),(1222,837701418608730139),(1223,279794095952431733781381193750),(1224,19647258430258388293386262),(1225,103915594293390),(1226,96218677321870),(1227,113647550331341190040584248),(1228,95667175825457),(1229,101716705263788),(1231,86869472190497),(1232,972895730905194646),(1233,3449191),(1234,8412692696942356586638),(1235,14430126247),(1237,87420771614784),(1238,99517681959056),(1239,118211594543254),(1241,8412710711890890293448),(1243,10551785325185745502233),(1244,23878056036510077672480790),(1245,1094477526070509718),(1248,1094477526070542490),(1249,12987016787981636993041),(1250,10671562897),(1252,19647110851799450076315670),(1253,6715263390866586460175),(1256,34155991687204313848209440),(1257,29319808829440772280672285),(1259,113261912113209),(1260,1099011915513651410),(1261,26296202859679909463449614),(1262,127008023134367),(1263,1544788004408262688),(1264,29319698144468883111936022),(1265,118211460325521),(1266,1040449725517127830),(1267,1094490172064940138),(1268,36573843362462369485094944),(1269,129207784562893),(1270,819741997962543137),(1271,1040450275608510671),(1272,12282306713),(1273,34155991687204313848217632),(1274,1099011914909311159),(1276,118761685827751),(1277,14362542169),(1278,571996609764109550677863374870),(1279,101250895091998261088796686),(1280,26296202859679909463449626),(1281,16926990841650492131721238),(1282,118211594076303),(1283,29319698112917294823981078),(1284,13577312604388730871887),(1285,26599578080272879938953242),(1286,118211594469399),(1287,12987052816778052313120),(1288,118208238706833),(1289,8486322008206566809616),(1290,1932097572362125344),(1292,1040455771153162409),(1293,34155991687204313848086545),(1295,125359158263965),(1296,13872496536165005320217),(1297,3579082724901046706193),(1298,14497276114),(1299,13960339658),(1300,111225344855148633803726895),(1301,8670996659617572446408),(1304,10551929453568162258970),(1305,289712427268365160154757873716),(1306,13208413754460270772294),(1307,11806461178467179749408),(1308,15938405764483546472462),(1309,15571149026),(1310,871610736541923756916582121486),(1311,15503999081),(1312,130307833036971),(1313,1094504467595583690),(1315,515036255019335474890482483336),(1316,133605831139541),(1317,972895730301067417),(1318,133605830860978),(1320,15680241426590985625647),(1321,2454411750218014255928607238258705),(1322,299610809352780439751368302624),(1323,53199119357155448965939336),(1326,127008761258150),(1327,2398328957001978265617),(1328,113811266068646),(1329,215421214094086426220741001247),(1330,133603213639863),(1331,14508844000472858901004305),(1333,102816283967645),(1334,1058448728514207819),(1335,129205167022126),(1336,14832705692),(1337,2373324208112046637570627813646370),(1338,10551929453568162258958),(1339,1026942225639629000),(1341,710614156725252678529719926816),(1343,118211795869846),(1344,11142297321521979711502),(1345,1040455773166624934),(1346,837748699420827695),(1347,11031603344631304355874),(1349,19647258394225192691089440),(1351,15503999119),(1352,1040450275608436886),(1355,1035927976296177703),(1357,127007553347743),(1358,279798327561762288056119066655),(1359,12322888959833724805134),(1360,96768164479022),(1361,12617969311018801094687),(1362,118209782366383),(1364,7674638245172531699743),(1365,12322934001327489499150),(1366,279805884750272098667825020966),(1367,927828388952268815),(1369,837768498281513018),(1370,96218006151321),(1371,11812593834),(1372,810742502202261534),(1373,73450656103665879947215002),(1374,98967590600768),(1375,100617260753049),(1377,36574286124867380446691360),(1378,8117346603139205382289),(1379,1094503917571063974),(1380,1035945575864393792),(1381,1094503917638443174),(1382,102816753819818),(1384,14430126223),(1385,1040455770481967273),(1387,14832812243),(1389,12987016787981905428497),(1390,129207784300717),(1391,842269349196808334),(1394,83569394008153),(1395,102265051127866),(1396,96722736381154319414001696),(1397,702640713217318928),(1399,118209245339802),(1400,108202698242195238399959087),(1401,102816485359786),(1403,96768768680081),(1404,96218677321873),(1405,11812552750),(1406,12987016787981905813536),(1407,13577348635934797389872),(1408,111225640025577860217970735),(1409,134705611301043),(1411,15704768542),(1412,1950155949793017888),(1413,1094503917571219657),(1414,255041945181199821217651351566),(1415,5829855740962542395422),(1417,7969961814928823419033),(1418,927841585306673206),(1419,12987016787981637378080),(1421,127007485976746),(1422,702614872478982169),(1423,127008760987814),(1424,101167352111263),(1425,927820695659610193),(1427,98967590600824),(1428,129205167063215),(1430,968375087236792473),(1431,124806650757288),(1432,8412557571359201657000),(1434,13872496542763753201720),(1435,1058448728514674833),(1437,1094478076094898346),(1439,8412557571909225906343),(1440,1053969871388991654),(1443,11806208971389213605905),(1444,4464580488031405129753),(1445,842268248410013742),(1446,8412557568609952792730),(1447,19647258430254539801411598),(1450,8486430115490425069607),(1452,113647513365766309310562358),(1453,8486186877128538316823),(1454,86871620321313),(1455,98967590600800),(1456,102258474164279),(1457,1035927977906790439),(1458,12322780866295170981919),(1460,113811198918822),(1461,53332354474071),(1463,1042418959786412277015595376678),(1465,96768768680078),(1467,819702965232459799),(1468,279800745413397015364444094489),(1470,102815075917981),(1471,11806704430571753766944),(1472,10551893420373096783894),(1473,824254950418817166),(1474,747805852612901954708832616486),(1475,102262097829915),(1477,14362820694),(1479,15704752156),(1480,85769423691809),(1482,8633923006042299809964),(1486,1916992),(1487,23878683284360327426474001),(1488,1058448728514699406),(1489,819734301381173264),(1490,96720780832567248749453344),(1492,11142342363015744405542),(1493,34155991763780352463994912),(1495,85769423413275),(1497,1917040),(1499,1916995),(1500,2028481148842970340611067096481802),(1501,12483428368),(1502,1523776),(1503,100616455241785),(1505,963870381855465495),(1506,1876154),(1507,6863008500583537827867),(1508,55617266144289887205113992),(1509,8117382631936224346265),(1510,230284353321311817703318831118),(1513,113643491624268673533354039),(1514,13208332681419566997542),(1515,6973711525362110013470),(1518,6715425585332478287929),(1520,299615645461932318730632953888),(1522,93698687838172068329078806),(1523,10604478497),(1524,85768417288256),(1525,1026919682966642856),(1526,511822898926746058105587992600947309428764),(1527,15680196381248863199246),(1528,1917048),(1529,15705358438),(1530,7600896314764337471503),(1532,846779546229522588),(1533,83570400698401),(1535,12483493912),(1538,1035889492785487943),(1539,927825092632322126),(1541,837753100084912186),(1543,12987435652984156684320),(1544,113260301500449),(1545,927820694115704847),(1546,11142761241214684880934),(1547,15704998000),(1549,119310770569368),(1550,1040450275608486038),(1551,13825949774),(1552,968390482211307670),(1553,69823878775441777262977166),(1554,111225640025575111036100625),(1556,1040455771018895529),(1559,100616052662417),(1560,927820696128970767),(1561,113811735707807),(1562,188030850195478),(1564,1040455771018879144),(1565,117660227149882),(1566,65977207988253),(1568,13208765039629923311714),(1569,299615645461891771488432029721),(1572,837753100084658209),(1573,788217356233130129),(1575,47152571581492864467042329),(1576,133605092925618),(1578,1035914782559707169),(1579,66497856869826268782346380),(1580,85771571437601),(1582,68915671633582329186009230),(1583,118761685573782),(1585,65289853522512868277403784),(1586,968370137823649937),(1587,684626315714240545),(1588,113810192195737),(1589,6862837375893064073265),(1591,65289816399338940839149704),(1599,128658296324187),(1600,1917157),(1601,113256207958097),(1602,10603937825),(1604,127558852731055),(1605,16926990787607296603275286),(1608,927828391167139870),(1609,127008761372847),(1611,1058467422225785007),(1613,31074314910561873258641492229551808526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fc1a082ad0381 0x114c29f826f0156 0x9a434785ed0baa 0x7742c485c90b4e) (w 0xc1c42786050642 0x28046458a31060a 0x1fac39a80cd039a 0x69c34e8641024e)) (q (w 0x2132055c2c50f66 0x33413482ad88aa 0x1ecc0d3869d0c82 0x154c28f82df058a) (w 0x264418289648667 0x1cd406682c50666 0x2d32199c7eb0f66 0x92c35e80e911b6))) (q (q (w 0x1e3c0b581db04aa 0x3345f88b9d058a 0x4c40218025160e 0x2642125c2b30fda) (w 0x3340d483070bde 0x10cc1fe41a98216 0x23dc31a82710152 0xc8430280af109e)) (q (w 0x1a7432080cd127a 0x42416f82c5034e 0x2a412583328153 0x41c084810b0352) (w 0x5ac2a9851f0156 0x10c162878f05be 0x2c1c5f88b9d0262 0xacc3d98735004a)))) (q (q (q (w 0x2ae16586f88153 0x1e3c16f816b0152 0x2c1c5f88b9d058a 0x1cd40988043004a) (w 0x2aa054c2b30fd6 0xb143c782df02d6 0x945838bf1173a 0x1fac39a81310086)) (q (w 0xab413840ab8566 0xbf418e860511ee 0x2ac0d3869d05ee 0x2fc416282b30f66) (w 0x2c1c5ce81310086 0x5ac3c782df004a 0x2be08385530a3e 0x116418e830704d1))) (q (q (w 0x213c0d0824b0c0a 0x2bc53a893d13b6 0x1fac39a80cd020e 0x69c34e86410152) (w 0xb1415987b30156 0x2e74098804317e2 0x1e3c16f8025160e 0x2be2a9851f02d6)) (q (w 0x181422c82b10641 0x28c4183884f0342 0x2bc0e68a011916 0x49c0d386410d3a) (w 0x1ecc3f580a90156 0x2c1c06682b30e6a 0x2fc40218b9d058a 0x4c4012878f05be))))) (q (q (q (q (w 0x960b585530a3e 0xc7417e8bf90f1d 0x2a60a6812702d6 0x283c24487b31771) (w 0x1f3c02d884d093e 0x14e429984ad11aa 0x153405e80c7009e 0x21d4471814f02a2)) (q (w 0x1814304860d109e 0xd2c48d816b0152 0x1faa054c553004a 0x10c054880b0ab2) (w 0x8340e040a98262 0xc1c2d381f30baa 0x12d41b581e5060a 0x18142a5831d0642))) (q (q (w 0x322c2df884f10ea 0x91437b40ab829e 0x53c05e856c815f 0x42e012834b02d6) (w 0x169c10688a30541 0xdac0f281f30b02 0x2ac2a580c7096a 0xc7418383050642)) (q (w 0x22e4063826e8157 0x17ac2e481dd1916 0x103c29f86890d16 0xc1418380ab0972) (w 0x23ac302831d0642 0x42c2df884f10ea 0x5ac2a9851f0986 0x1e3c16f81310086)))) (q (q (q (w 0x2eca054c0a9089e 0x2fe2055c54b09b2 0x1e3c0a6812705fa 0x182443a80aa8217) (w 0x2fcc0b5810b063a 0x154c25685330a72 0x156439a40a98152 0x10a054c0a90e76)) (q (w 0x3222085c131058a 0x289c5ca87cf0226 0x29041d48511075e 0x941a5816b0a12) (w 0x1e3c17a884d1766 0x29dc41c88f08227 0x44c2b8806914e2 0x14a448d86cf089e))) (q (q (w 0x941a584ad13ba 0x113c4cb41a18aa6 0x12b408586cf039e 0x21d41ad80250696) (w 0xbf4126831d0c12 0x42c0b584ad0342 0x6863c780250696 0x69e367835b099d)) (q (w 0xc840dc824516e5 0x3a4307820100de 0x13642a581570d3a 0x2ecc17a81a717e6) (w 0x42c48d816b0aca 0x14cc29c8a4d0f1e 0x684012834b0aa6 0x42c09380a9160e)))))) (q (q (q (q (q (w 0x1e3c0998b8e8153 0x3bc02987ce8343 0x82c11285711766 0x2e3c189855301d2) (w 0x69e405873b0f1e 0x9c58981350201 0x223c0ad8c5d01b2 0x6e42278463038e)) (q (w 0x154c29c8543113a 0x56a09ac84d0f1e 0x113c231844b01b2 0x15c4256811306b6) (w 0x154c012834b0a66 0xf643e74113909a 0x213408980ef026a 0xd2c48d816b1766))) (q (q (w 0xbdc1008553004a 0x5ac0d3878f0626 0x2c1c5c785590216 0x278a089c0a90342) (w 0x44c17a41359102 0x2a45c7878f0626 0x118c1098bb28227 0x6b4426815b0182)) (q (w 0x246c0b58113143e 0x42c2a980250696 0x68458381310086 0xa8a089c0a9171e) (w 0x213c47586050502 0x21640a78c8b0b7e 0x29ec5d941a78182 0x54402785988353)))) (q (q (q (w 0x112c426844f0352 0x3642a9891b06ae 0x1cd43f581a702b6 0x2c1c3c782df0226) (w 0x42c05480430342 0x4c4012834b02d6 0x97405b8bea8353 0x7060cb80910296)) (q (w 0x4e4023846901f9 0x8c17a82f70382 0x17c35e80e9032e 0x3640a88629009e) (w 0x14e40558bf28273 0xd2c3a585331926 0x2ae3c78553004a 0x283c22e83870921))) (q (q (w 0x21340e2861502fa 0x2ac02780650d7a 0x16fc43a87f105ea 0x91432785c111ce) (w 0x4e442786050642 0x56c0d487cf00d2 0xb7c39a87eb034e 0x2e3c18981130086)) (q (w 0x1e3c05481a1160e 0x941a585531236 0x4e6085816b0262 0x4e407480531765) (w 0x1cd43f581a90f9e 0x2a40d08b070226 0x14e5f88b9d02d6 0x2a3c1aa8c2313f1))))) (q (q (q (q (w 0x21cc02940a99506 0x41c30e41138f1e 0x12b209cc78f00a6 0x14d42998441111a) (w 0x23e42a7853909ae 0x21d4012834b089e 0x2fc4085831d0c12 0x2e7417e85530272)) (q (w 0x4aa0bec16b0226 0x71c05581f51682 0x21d41868129111e 0x2fc4085831d0c12) (w 0x4e4029810705f6 0x44c5ce82fd0622 0x154c0be816b0f1e 0x1e3a029c0250696))) (q (q (w 0x2632055c13104ee 0x15c362410b821a 0xd042c68a9e8227 0x4c662487868257) (w 0x1daa09ccc550ff9 0x1e520b5c6dd0182 0x1e020bec6d305a2 0x68638987c50236)) (q (w 0x1c8a0d3c203156d 0x51c5f341a987ee 0x267c3d641c182ce 0x7361558726838b) (w 0x20aa0f9cb610ec1 0x80e3bb87a9058a 0x82e38f8b350e4d 0x1ea2109c2d11135)))) (q (q (q (w 0x1e943d686d510ee 0x2c8a112c79f0f32 0x11a2125c3bb1556 0x301c6214255808e) (w 0x1f343e886d90faa 0x1c8c02f87d084d3 0xa06164887684e3 0x2fca0a2c1250289)) (q (w 0xaae0dd81bf1506 0xab60df8c7f12a9 0x504158cb7d160d 0x24a419085ad02ce) (w 0x28a4343867d0c1e 0x93c3c785710a12 0x1c5a159c3d9173a 0x24a424485ad105e))) (q (q (w 0x5045c7860511ca 0xbf417783130636 0x112c296833b0566 0x9dc02182c50892) (w 0x2fc43c7800d00a6 0x21341ec8b9d049e 0x5ec15842b39766 0x151c0a0c1670282)) (q (w 0xacc05e82a311ee 0xb14426826707b2 0x3402982770086 0x2e741278bf10f1e) (w 0x5043c742b19766 0x14bc4f74141973a 0x5c43e782ab095a 0xb145d982670562))))))) (q (q (q (q (q (q (w 0x2fc413b8043173a 0x1e3c029884d0282 0xd5c4a642b1801a 0x1882165c0730567) (w 0x9142b883210a12 0x14b4121824105da 0x1f3c1ec8a25111e 0xb145d981bb0596)) (q (w 0x2fc413b8043173a 0x1e3c029884d0282 0xbde15880e9001a 0x8040dc888f16e5) (w 0x23dc122860516fe 0x3a417b88b91302 0x2fc416281410562 0x10c13a8267173a))) (q (q (w 0x1e3c006805304ee 0x26ca158c84d1902 0x223c448883f075a 0x3415880691902) (w 0x181405e85748563 0x12b4297820d13ca 0x2ecc5f882ab058a 0x10c13382cb01d2)) (q (w 0x21340a08b9d04ee 0xaae006878f00a6 0x94c14484d9094d 0xc8418e854f03ba) (w 0x183c43a84b9041a 0xb1432d8653113a 0x2ecc5f883d9162e 0x2e740a082ab0f9e)))) (q (q (q (w 0x3402982770086 0xac4227884d0f1e 0xab402141dd833a 0x1e3c006805304ee) (w 0x128c28a854e8557 0x17ec47b88e30d26 0x2fc445c8981058a 0x7745ce81411766)) (q (w 0x10c42682b1089e 0x1e3c006826704ee 0x142c49d41dd80a6 0x640974277877a) (w 0xac660287d0855b 0x1afa165c1c701d1 0x316437d879f0306 0x1ea41ec87988307))) (q (q (w 0x8c0ca80fc85ef 0xabe15784c8832b 0x2ffc0c685850261 0x1d5431e4333977a) (w 0x1f44586881c868b 0x1f3457f87d486ab 0x13e21b1c51b07b2 0x28d21b2cb17122a)) (q (w 0x1c9a1b8caff117e 0x2cb407086cd05a2 0x2ae21bdc2bb056a 0x5a21c2c25b04ba) (w 0x2ca458343878626 0x6bc45383850717 0xe1413a8552872b 0x321cfc0530716))))) (q (q (q (q (w 0xe1417a83a384ea 0x8b41cf85791652 0x2cda1c3c38705be 0x15e456680fb002a) (w 0xb458382df045a 0xe2c05b8bd70e3a 0x1940118a56805b 0x2f9c01683851572)) (q (w 0xb60b38387072a 0xe161a080cd04c5 0x2c321a9c35316b1 0x1eb21c3c05704a2) (w 0xe2e3d487a509ba 0x10c5f882ab1301 0xa6407e42ab84ce 0x14d400642998206))) (q (q (w 0x43c08886f0872b 0xe7e59d800c8223 0x43608681110f09 0x32088c26700a5) (w 0x2f1c3b543a58a3e 0xcec3408ac88753 0xeb65d080e88757 0x146a1e0c2f300a5)) (q (w 0x32c13543c7849e 0x154c13a805284d7 0xf9650c8b1e87af 0xfbe1ff84670891) (w 0x1b2c36f81870da9 0x5fe0bf86fa830f 0xf6c02a8bef0b81 0x644a643f5883a)))) (q (q (q (w 0xff603a824307ef 0x1eb2201c3690829 0x6fc1ee85e909b2 0x36c3b187a91066) (w 0x2b1c3d2804f177a 0x1bc07489ab0022 0x102600980630d6a 0x16042e9800103fd)) (q (w 0x9fc0f1820f0afe 0x179415382a50466 0x5542df85c111d6 0x55413f88668003) (w 0x179c47585c3054a 0x6fc11a83b50bc6 0x41c44282f883c7 0x6fc0f1800103fa))) (q (q (w 0x157406d8763019a 0x13bc28f804f177a 0x1c3c39787970f42 0x1e943cd879d0812) (w 0x3a40088013158e 0xfd406d8b768003 0x1e6435a8179177a 0xed623f83e683c7)) (q (w 0x19403981e30f3d 0x2b1c3d2879b0002 0x102438780110026 0x21ac29780ec8003) (w 0x1854083811b0efa 0x19403986b50f32 0x2b443ce84090e1e 0x4007844b089e)))))) (q (q (q (q (q (w 0x1bca08dc0130f3e 0x78e3ce810f0626 0x1e8c02582550381 0x95649082248383) (w 0x1dc3d180471082 0x2b1c000811b0812 0x9521f3c0110026 0x7041f38147032e)) (q (w 0x41c08786f303c6 0x3c225879d0e1e 0x1a408d840900ee 0x4c56380db0002) (w 0xbdc46b410f8022 0x113c204870f009e 0x43cf800f0896 0x2aa2087c10f0026))) (q (q (w 0x136433185e9048a 0x15c43d482f70a52 0x1e7c3d283130a1a 0x12c23480470f5a) (w 0x1d8c0df810f17ce 0x1c3d1804f01b6 0x3c225870f0f4a 0x440098ac715a2)) (q (w 0x46c204807701d2 0x1de5de800100d2 0x7fa087c3e90f51 0x164c11a8233041e) (w 0x464143865b0bba 0x6fc08788d70946 0x15743be80db0ec6 0x1dc03386b5108a)))) (q (q (q (w 0x113c3cf811b01d2 0x13c3ce80010896 0x3c397879709de 0x2b1c204870f0f4a) (w 0xce2000c0110026 0x210203bc5ff1616 0x12a087c065130e 0x3208dc1671866)) (q (w 0x7061db80c38186 0x30cc42241e3977a 0x2ac006420f82ce 0x956563800c8157) (w 0xf9e37481730e4d 0x16521faca650019 0x42cc4409801e 0xdd41e444118f46))) (q (q (w 0x19c1ab88411102 0x59c617807f0046 0x2f221bac0d714fe 0x108c00e43c985a6) (w 0x24c44080b901fa 0x7652b8045044e 0x6c05c834d08d5 0x6e40e588e11196)) (q (w 0x2f9c03f83c9003a 0x19c01183751866 0x7606b8167041e 0x1d1a107c26103f5) (w 0x184c074434d849e 0x250c28e834d048a 0x26ba1bac4a30caa 0x221c236841b01c6))))) (q (q (q (q (w 0x13644ba88b28793 0x15441ba841389ae 0x740f188af113e 0xf261e8844f0792) (w 0x104e44f8413115d 0xdd200ec01d0235 0x227c2a8841308aa 0x745c581e3115e)) (q (w 0xf242ce83d10237 0xdd4227859c83c7 0x22bc00e811b0aa2 0x83208dc413177a) (w 0xdd6168845b0d2e 0xf260748bbf0d3d 0x2e0c55f827317d5 0x19c1e48a6116d2))) (q (q (w 0x1a745848a608793 0xb441ba854f01d2 0x6422a83c917fe 0x278c1e688b31716) (w 0xfa45dd80670ed2 0x102408d801d0aa2 0x2ef444f88af001a 0x760e081e30826)) (q (w 0x130400689f51789 0x7600e811b8976 0x26b20f1c39901d1 0x28941a541af835e) (w 0xdd600a84ea85a3 0xe6654781d50a41 0xf260eb83e5056d 0xf9626881f7163d)))) (q (q (q (w 0x7e61bf81f909d9 0xb46227845505a1 0x59415c82f30485 0x8321bfc06f03a2) (w 0x542cc41498292 0x9e43418c568827 0x1b7c5a488048837 0xc4c59d441d8eda)) (q (w 0x94448e8ada883f 0x61408485728847 0x10f2084c2c10afe 0x225a0c2c34108aa) (w 0x3c0974425873a 0xb241524427802a 0x27622d809c8593 0x246431185cd068d))) (q (q (w 0x283c22e848f0d2a 0x250c47184a30942 0x1814305860d1252 0x251c251434787b2) (w 0x213c31d864f087a 0x121c48c442d8b7e 0x2df41994433890a 0x61c36f879302ce)) (q (w 0x1d9a22dc6d5030f 0x1f52230c6b100aa 0xef202ac6c900aa 0xe1c3e343bd8c62) (w 0x1ff43b686bf1002 0x10721c3c0810ea2 0x2a5c3fe880109b2 0x2bac24f441d900a)))))))) (q (q (q (q (q (q (q (w 0x18ec319446b9386 0x15c1aa446d8bc6 0xd561db87770d8a 0x32240ca0502c9) (w 0x2a141b7448b8a6e 0xd561aa87d086df 0x2da21e0c2070781 0x1cc40c83c10826)) (q (w 0xc545f243c1913e 0x28c409085bf11d6 0xb7c083814d019a 0x6ec0e0877b132a) (w 0x2da403983c10fce 0x89c1868bdc8383 0x23dc15287ad156e 0x9140dd831f0c0a))) (q (q (w 0x1eb417e823f0486 0x8fe00e80730ef6 0x10ac080431585f2 0x250458186750ae2) (w 0x2b7428787ad0552 0x18140068275164e 0x23c13382a711ee 0x1c9c08f897b05ea)) (q (w 0x8fc0e0894d079a 0x6ec122801d0ef6 0x2c00a8ab70472 0x2da458d83150032) (w 0x8e603989948203 0xbe459380731325 0x70211fc23909e2 0x89c593830b02da)))) (q (q (q (w 0x1eb213acab70472 0x5400580fb07ce 0xa3c14981c102ce 0x2da40a68239164e) (w 0x9d611f827505ea 0x1eb436481770381 0x8fc55b827504b6 0x2d1c2e5857e8383)) (q (w 0x183c4258305060e 0x10d432d864f123e 0x106425083f9086e 0x40440287ad0912) (w 0xf4404781670d92 0x25ec3bd84ef0706 0x1fdc0dd88210fce 0x1c144a683cf079a))) (q (q (w 0xf0400a801903a2 0x1cc08f82431636 0x2adc12281c10e4e 0x1d0440b823f020e) (w 0xc44593408f8472 0xbe4278823d038e 0xeec23f87f68203 0x154364815107ba)) (q (w 0x181457c884f1252 0x89c18f882b164e 0x23c3ea8101048a 0x13c417c872705fa) (w 0x1b2457c8b2680ab 0x1540b68177061e 0x1c9c17c84f10f5a 0x406037899280ab))))) (q (q (q (q (w 0x1bc0808995164d 0x15627882f900aa 0x32080c9a70485 0x81c02a416d9596) (w 0x1a8453682208383 0x41c41587ad02ee 0x1b2439381c10faa 0x1bc0328207011e)) (q (w 0x7dc082417797e2 0x3a20e0c1f909da 0x44c3e840ed81da 0x7de493800c8227) (w 0x32110cb0f0e4d 0x150c006423984e6 0x8fe299800c847b 0x32139c5310019))) (q (q (w 0x14ac00642758956 0xc56297800c8617 0x321ddc5290019 0x3bc00643c18a82) (w 0xf761ff800c81df 0x321f3c51f0809 0x279c00643f99376 0x1016524800c87ff)) (q (w 0x32209c88b0019 0x290c00644198926 0x10d6340800c8857 0x3221bc5970019) (w 0xcf40064295852a 0x123e32c800c867b 0x32248c53d0019 0x3144006449393b2)))) (q (q (q (w 0x1a6034800c892b 0x3224bcabb0019 0x2dbc006449989ea 0x12ae4e0800c894f) (w 0x32094c1290019 0x36c0064097812e 0x12be48d800c81b7 0x32059c0b30019)) (q (w 0x107c00643ab8756 0x48e091800c883f 0x3203bc0770019 0xfbc00640018002) (w 0x1046208800c87df 0x32258c5f10019 0x2e8c35a400d8116 0x1d5c162889e8117))) (q (q (w 0x87408483088983 0xf0c4a1831f078e 0xb0432d86550c1e 0x205c3e08741057a) (w 0x692262c24f058a 0x6ac27384d1842a 0xe841b586110cde 0x250c2f283c70a3a)) (q (w 0x93c40b87c10e82 0x52c04481048743 0x422044c1970172 0xbf40448705060e) (w 0xe8430585c1063e 0x2284250844f0906 0x101c101824f098a 0xf444408917038a)))))) (q (q (q (q (q (w 0x25cc15e82c10576 0x206440b87c10e82 0x22614f81cd058a 0x11c4220837d0035) (w 0x37c1bf41099842 0xe8609781dc86ff 0x804179833d0251 0x4a61328ab7095a)) (q (w 0xbd41268565047d 0x23c18a886a878f 0x2dfc17e82c505ea 0x196c3078207123e) (w 0xbdc1c54407893e 0x9144a184070822 0x77424f82650caa 0xdfc00f81670162))) (q (q (w 0x37c0b1844f03aa 0x644fc89a700de 0x6e4114857086ff 0xbbc1d184b30042) (w 0x120c0948237078e 0x7540e389a706fe 0x2012010c06f15de 0x841d04129987a)) (q (w 0x2dac3f4402180de 0x8a60928146838f 0x23628d808d0a31 0x3a211bc18d030d) (w 0xcbc60d42ef95d2 0x7c4f6876286ff 0x15440c78bba8743 0xb140d943c7977a)))) (q (q (q (w 0x7744268b9d0696 0x1e0c4e9870c8367 0xd2c37887850f0e 0x2941418580880f) (w 0x1272208c2a1054a 0x6340bf447187be 0x5fc58e879e82ff 0x45ce417f88b6)) (q (w 0xbcc27d823e893b 0x79c1428308898b 0x834351834d043a 0x196c30783d91452) (w 0xc2658b86551286 0x135603781d50485 0x7fa26ec02101d1 0x189c03f44e1842a))) (q (q (w 0x140c4c082f302ce 0x202412781bf1032 0x1dc425e826701d2 0x2f1408d84af0106) (w 0x6c455e84bf0976 0x320440881b5036e 0x20e483854e80ff 0x944533411b8876)) (q (w 0xcc41f884088363 0x1c3a0dac401066a 0x109c31e80e914a2 0x115426c88a70876) (w 0x1c7c39187190e4e 0x5c00a8255017a 0xfc6376843a836f 0x24fc47d80590111))))) (q (q (q (q (w 0x131c489824f037e 0xf441a5817b07e2 0x17f447a81048113 0x10ec3798641032e) (w 0x1eb40df845513a6 0x15741a580890ec6 0x41622a83f08113 0x3a404488210f4a)) (q (w 0x3941a580bd084e 0x512044c3d10012 0x101c1f8819711be 0x22444f87571876) (w 0xd2c1f980bd0aba 0x3940da84010842 0x5c00a825507a2 0x6dc3288ad7003a))) (q (q (w 0xf3c20083350722 0x10241e8800f002e 0x1e72044c3f30696 0x3963fb87e9020a) (w 0x5c00a82550161 0x6dc05e80e50112 0xf3c20083350722 0x10241e8800f002e)) (q (w 0x4d2044c3f30696 0x39603f808907ba 0x1fcc4aa81790361 0x8fa082c7170d7a) (w 0x364044414581de 0x15442ae810482f3 0x6e2082cb5d06de 0x98416c81fb1312)))) (q (q (q (w 0x6c603f8105067a 0xb640fd824d05e9 0x41427f831504c2 0x39405e80e90362) (w 0xf3c00a82550012 0x3c04f833906ee 0x5e444883dd088a 0x1fc0448443003a)) (q (w 0x41627f8b688013 0x13bc0d782790289 0x54072810514c2 0x224222800f079e) (w 0x2600e8009084e 0x2600481dd0111 0xc0c13780df07cd 0x17242d485ed016a))) (q (q (w 0x85c14484170142 0x28dc07882a303ca 0x183c2da85fd0cea 0x10ec1e9811b0c82) (w 0xfcc05e871b100a 0x1e7c16187f90e6e 0x74004876d0dbe 0x22406f834a8113)) (q (w 0xf444ef40898012 0xd2c4fd84090876 0x22072c3f3017a 0x34404480e501be) (w 0x10fc1a540898012 0xfcc05e833b088a 0x5fc2ef833281cb 0x240688089015a))))))) (q (q (q (q (q (q (w 0x22603f83388013 0x11a2082c07f1111 0x1fc420411b80fe 0x5e603f8830828b) (w 0x20e20d8c07f0371 0x1fc21a41b580fe 0x6e603f897c836f 0x166210bc07f143d)) (q (w 0x1fc4d2433580fe 0xdbe03f8b308673 0x26ca1bbc07f167d 0x1fc24b439180fe) (w 0xf4e03f8bea879f 0x220207fc07f01fd 0x1fc51543e780fe 0x4d603f813487e3))) (q (q (w 0xeaa054c07f0151 0x1fc03b43ab80fe 0x1fe03f810e80ef 0x3ca087c0c50591) (w 0xb261cd80f10806 0x30d21cdc5590f65 0x30721f9c7b1019a 0x1eca200c9ef0012)) (q (w 0x1dfa201c77f0aba 0xc8c4bc44078aba 0x255c45c44098652 0xfcc20087ae8843) (w 0x24a4192832316ca 0x212c20487b9120a 0x69417e89588813 0x183c2c985fd0eb2)))) (q (q (q (w 0xc8c0df8a350cd6 0xb143de824f0652 0x135c14488c6886b 0x6ec0de816d0afe) (w 0x6f63de87310f6e 0x17e44a18a3f0a31 0x9d43de824f0842 0x10d43dc81f70a12)) (q (w 0x14242e981bd0e92 0x7f410881f703fe 0x1ef412782df0006 0x1eec21a87b9058a) (w 0x152a001c2fd0e92 0x99c11f8539147e 0x23ac43a82750542 0x153c24d87b4837b))) (q (q (w 0x6ec0b684d70a3a 0x225443a867d037a 0x1b5a144c7bd0bc6 0x99c08182a301d6) (w 0x113c249823f01ca 0x18ec2a5854f0a72 0x59c13a887511d6 0x1ec04c86b681cb)) (q (w 0x39433f851d07a2 0xf9426b81f903ea 0x13c12a816d163e 0xa2411782310376) (w 0xb143de824f0006 0x1f0421a87b904ea 0xe0b387bb0e92 0xf9426b81f901c9))))) (q (q (q (q (w 0x6f40dd825502da 0x93c001831b0c12 0x1ee413a82c50f7a 0x1eec3a487c1086a) (w 0x1c4454d83a68007 0x7dc21582ed0ae2 0x14241e8823f0812 0x146428e8539089e)) (q (w 0x1f043de854b0a9e 0x15bc17a407b84ea 0x7f413381f7047e 0x5b40dd8ba90542) (w 0x21d44a1807b09ae 0x1824305889511ee 0x9d400183210c0a 0x1f0416284350f72))) (q (q (w 0x1eec3de8797049e 0x952001c7490736 0xc201407b839e 0x100421b80a88007) (w 0x210a072c2750153 0x3ae0018403084e 0x3ae075888f0565 0x10dc039835702f1)) (q (w 0x3ae0758003095a 0x109c0dec0730669 0x3ac2018003045f 0x147426c87c081d7) (w 0x20f442583d10cfa 0x9140dd8019099a 0x15643dd8265025e 0xc8c3d9855d0efe)))) (q (q (q (w 0x1d43de87b90652 0x28d43e0412f8006 0xfcc31e88bb0513 0xc8c075812f0e22) (w 0x3ae3de87b90652 0x20dc31589a30511 0xca419283230f6a 0x3ac3d787bd0f72)) (q (w 0x18bc41b87b481d7 0x262456981b0825f 0x100c13a8207067a 0xe0758bb70006) (w 0x1d92075c01d0f5d 0xc9a144c00301c6 0xca419187b9068a 0x2aa159c7b10f82))) (q (q (w 0x12c4159831b84ea 0xc3b280bd0512 0x75c1fc42898f7a 0xa2600187650512) (w 0x1ee451a812f0cd1 0xca419283230512 0x1d9407587bd0f82 0xe3d984070006)) (q (w 0xf0c19080af02a5 0xe3404440af8c1e 0x4be08c815081d7 0x38c225428980b6) (w 0xace22780b313f6 0xc8e4818c9113c1 0xa6c31f81df0729 0x72c26681b10cd2)))))) (q (q (q (q (q (w 0xc8c05e82b90376 0x124148834b0682 0xc425884a504ea 0x12c055820507ea) (w 0x15c2024c01d0186 0x72c0d8829b098a 0x12403480e30572 0xc400e81070566)) (q (w 0x2ac10283f505e2 0x27c416981b08093 0x2ac10283f50092 0x5cc16188fe8093) (w 0x77e102837682e7 0x6c203ec07d16a9 0x81c5d08adf09e2 0x77c07182b68523))) (q (q (w 0x3de07b832083bf 0x143427d84050111 0x38c02480968567 0x1f440b987a88093) (w 0x28920b9c7230dca 0x10a40b9800902f2 0x38c06f800f0eee 0xcc410380e9017a)) (q (w 0x5e61a881ad0246 0x5cc1e2804f0669 0x7f439180c102ea 0x5e440081ad0dca) (w 0x81c07484290eee 0x1c419a41738246 0x179c0c58a148647 0x18c11a86c50102)))) (q (q (q (w 0x66a0c5c801009e 0x76402681eb005e 0x62c08481630ea6 0x7f421481730646) (w 0xcc410380e9040a 0x113c0d686e50246 0xcbc1a881790896 0x58c0268a46805f)) (q (w 0x12406d899b0266 0xdf401781df0062 0xd440bc88bd0896 0x814103832f035a) (w 0x15c411e81b0805f 0xfe403482f103da 0x81400e81df012e 0x1b1408988248093))) (q (q (w 0x4cc4e28b910436 0x326a026c8010fa2 0x2004026872304e2 0x17dc2408270809b) (w 0x7f413384b305e6 0x58c0bd87228213 0x289416880f91586 0x11d428083bb15a2)) (q (w 0x14e4084804d0706 0x1fcc0fe85711002 0x1ea441582bb0eee 0x3a4214806905b2) (w 0x77a026c049040e 0x28dc18e87770576 0x2f9c4a2884f0c0a 0x81c074872304e2))))) (q (q (q (q (w 0x1b12084c7010f52 0x5940b38063173e 0xbc408480df02be 0x3a40fe82fd0626) (w 0x44e3d487d1040e 0x641b9804d041d 0x1ca43678195004e 0x2ec561844f10ca)) (q (w 0x14e440082070436 0x15c411e81b10782 0x37c0248203040a 0x1a43f9882b0226) (w 0x223a013c02f0566 0x1264a7875306fe 0x1ea40248b91004d 0x44c2b883c10112))) (q (q (w 0xacc03487f31056 0x11745614027805e 0x23441ea88b70632 0x2ebc0b78305060e) (w 0x7f4380821b0212 0x2241c985390fa2 0x8f40d881db0782 0x3a413882050ae2)) (q (w 0x9c391817b040e 0x1fcc41581131002 0xbc15980690f52 0x112c00980908093) (w 0x219406c802b032e 0x21b434e402b889e 0xac561854d08f2 0x3dc1228833008e)))) (q (q (q (w 0x20040bd882b03fa 0xfd4101402b8f52 0x9c4024802b0576 0x2240d880270e46) (w 0x15c429c83c1047a 0x814034882b0226 0xacc3f9820701d2 0x3bc2b84027805e)) (q (w 0x12618982170057 0x113c43280d91085 0x91c0528602809b 0xc843ad82a503ca) (w 0x194c30785fd094e 0x134561849f0cb6 0xac24188011722 0x1ddc16f882b0406))) (q (q (w 0x3a40728429103a 0x1243d4801d040e 0x20ca015c4ef0566 0x12545c88a8b026a) (w 0x12401582fd05da 0x7407284290f52 0x13bc01782b3004e 0x9e10380e903fa)) (q (w 0x2b6a015c25d01d1 0x28ca017c18f0c32 0x1260018487090a 0x27fc1df847b0769) (w 0x62416d404d80be 0x5b43ed823e8177 0x99c0dd805304ea 0x23ac43a82a3054a))))))))) (q (q (q (q (q (q (q (q (w 0x22403b8a9081ef 0xcbc1ad81b68213 0x77413a84050212 0x133c18a844c8213) (w 0x53a089c56d06b6 0x127a091c003050e 0x2f5439c413388f2 0xa420afc19d0346)) (q (w 0x29d4518804f020e 0x6c41b78af282e7 0x14c0188c1682f3 0x9c24c81788313) (w 0x62407183f90396 0x1740024189915e 0x91c1378b4f0bda 0xa9420880a50506))) (q (q (w 0x23e430288f71172 0x1f444158203146e 0xc8c0ed80e902ce 0x4840d8802102c6) (w 0xbf4189830d0622 0x9c17d82f50f52 0x6243bb880f0e7a 0x113c00881bb05be)) (q (w 0xc00a80190896 0x9c17d4005874a 0x62e1ad8254814b 0x20020caca6b0241) (w 0x66e372882b189e 0x1b144cc80bf1749 0x39c4e288011722 0x3a438082fd0336)))) (q (q (q (w 0x654010811f05ea 0x2943e88189101e 0x29601380030f52 0x23f439180bd0645) (w 0x10a43728c6712ce 0x1aec0748999028a 0x62c1178357026a 0x6243bb8005092a)) (q (w 0x232439140058f52 0xf4406f8a251002 0x4d44f18a7f07ba 0x238c30280bb0d8a) (w 0xb0c15085fb11ee 0x10a435d81450dca 0x8bc1ab80e901ca 0x2ee13387a90eee))) (q (q (w 0x1205fc2030541 0x2ecc01381890176 0x200410d849e800b 0x26044cc89c510ca) (w 0x2e4441581890eee 0x9f43ad85fb11c6 0x3a42148bb3004e 0x1ea441581890042)) (q (w 0x2ecc00280a504ce 0x170c22888008043 0x3a43ad82710bf6 0x1c8c05282670312) (w 0x2b4408040bb9056 0x1ea2080c86b062a 0x1405281010176 0x2ee0108bb3004e))))) (q (q (q (q (w 0x25142df88eb017d 0x2ec189870117ce 0x84391842904e2 0x99c0c487770fe6) (w 0x14052810101d2 0x62a002cbb3004e 0x1400ac109002a 0x21c39140059766)) (q (w 0x86c0c0849e8043 0x15f40028790804f 0x21e0df810e800b 0x153424f82830091) (w 0x213c1af88750c9e 0x282c5038a010b7e 0x5ec052c0cd1462 0x1ddc40787a90406))) (q (q (w 0xd9c02440bb9056 0x15342a7849f0506 0x16fc42788750c9e 0x1260a78a071406) (w 0x161a05fc0030af5 0xc34a41018006 0x6060018918821f 0x15da0c5c0030ae5)) (q (w 0xc0f441958006 0x6de001846e8337 0x45a0ecc003121d 0xc2e741178006) (w 0x476001811c83bf 0x29a0f2c0030bdd 0xc1f040a78006 0x81e00186da83d3)))) (q (q (q (w 0x8ea107c0030829 0xc11542178006 0x8ae00183ea8437 0xcaa117c0030659) (w 0xc0cc42358006 0x8ee00183468333 0xb22123c0030865 0x4b424f40038006)) (q (w 0x213c2d8864f01e2 0x30442c89b70b7e 0x1c8a096c17b0586 0x2e445fd817b129e) (w 0x42a12ec8010f52 0x534086410b824e 0x49e1db824a821b 0x92e18e82591745))) (q (q (w 0x9b40c0c18b0301 0x83a136c2a30a76 0x127c2518369090e 0x16cc47180f301e2) (w 0xa8c50180330bf6 0x3ce06081750432 0x127c25181190005 0x16cc2e188e3029e)) (q (w 0xdb2001c0c102ea 0x28420b80b50b56 0x286141817501e2 0x121c1b3826d03c9) (w 0x53c24f84a30232 0x16bc2da884f0cb6 0x25b42a782830142 0x3cc001869b0bf6)))))) (q (q (q (q (q (w 0xe23181750182 0x1c32050c2750529 0x1d7a05ac77d02f6 0x91a078c34108ae) (w 0x11dc1dc83610316 0x33a079c289022a 0x8c14c40cf832a 0x2e4044417581b2)) (q (w 0xa6c14783948317 0x86614680e8841f 0x1122123c1950c3d 0x3052136cc6f18c6) (w 0x253c1e3426f92aa 0x1ff2031c0630306 0x9f63d286c1031e 0x24604c83b10121))) (q (q (w 0x59c06f806302c5 0xa1e0b38a1080c7 0x18e14380630159 0x51c0f882270361) (w 0xd441c041478136 0x11c02280890362 0x8c4478092808b 0x12c031884502ce)) (q (w 0x18c025428780c6 0x3f405c80448513 0x211401181750206 0x59c143828901b2) (w 0x8c136404580c6 0x1140b4813f01b2 0x12022c06302ce 0x8cc2f184a709b2)))) (q (q (q (w 0x13c09c81bf093a 0x211403280e9048a 0x4940a3413f80c6 0x4fc1d080db056e) (w 0x71406c86af09a6 0x1a412f80130022 0x24c032809b00ce 0x46c02381670046)) (q (w 0x18c022884517ce 0x11605a87868023 0x4603180110095 0x12a023c0631089) (w 0x8e03180470046 0x90412181f107a5 0x12cc15c82d6808f 0x266c11380678ae2))) (q (q (w 0xebc048804703e2 0x112c04480690032 0xf9c0d68a25111e 0x5d408180fd0172) (w 0x2f9c011801102ce 0x18c02580d9108a 0x52c18981248127 0x2f9c0b380f50286)) (q (w 0x4408d83b1036a 0x26e031804b0126 0x2bdc10485050f1d 0x7ac00d40b5908a) (w 0xc5c0d880b5010a 0x2dc42283af0626 0x12c5f3816701f6 0xeec28081dc8037))))) (q (q (q (q (w 0x110404d801b0ae2 0x4140da80d90046 0x44233811b075e 0x6e031804b0126) (w 0x97445284d910fd 0xf442b882290a72 0xec40e2844f17ce 0x24412281b5075e)) (q (w 0x59c08d802315a2 0x6c226835b0272 0x2114025809301b2 0xe52042c01100c6) (w 0xecc07d813b0836 0x26e5f3804b02ce 0x26c14b81f10361 0x2142b28313062e))) (q (q (w 0x6c568844d0122 0x3645f3802302ce 0x46c1d88845036a 0x44031804b0126) (w 0x6e1f383ca8023 0x111a011c3dd088d 0x1b407440638012 0x24e0c98a10810b)) (q (w 0x1a2048c1f50121 0xce4226409b87ce 0x7d426940b58896 0x43c57e40b783d6) (w 0x36610080e88173 0x3a207acb8101d1 0x3dc32940fb8732 0x1a4c2fe87dc81fb)))) (q (q (q (w 0x5cc07441058d3a 0x4965bf80e8821f 0x5ca09dc2230f39 0x4fe0748ae910a2) (w 0x3d20a1c29101d1 0x220c3f440f582e6 0x52e12d81a6828f 0x3fe09e813701fd)) (q (w 0x29d209bc24b063d 0x404330413d9212 0x4245c541018952 0x15fa0b4c0bd019a) (w 0x100461d4117822e 0x9d40f74173889e 0x2fd42c5821a82eb 0xf643c7817501d2))) (q (q (w 0x5343c4872d0f0e 0x5d407441a78aba 0x69e0d38c1e82eb 0x1e143c782eb02e9) (w 0x2c5a0bac1a70f8a 0x18ac0a78afd01e6 0x5a407b85bf0ca6 0x1d840f9878707b2)) (q (w 0x15743c4872d0f2a 0x3ce60f88af02ea 0x16fc51b82e5029d 0xb140b480f70c12) (w 0x3cc3c287f70ed6 0x74079c8af02ea 0x124329813282eb 0x1e1c0b9816901ee))))))) (q (q (q (q (q (q (w 0x1e243ca876103e6 0x15741d2817501e6 0x18241728a368093 0x71c53d80f7029e) (w 0x5a43f480a91716 0xb143f9878504ea 0x1243b5878f0fee 0x1265de80f302ea)) (q (w 0x1574024814d0089 0x116024814d190a 0x5b452e818b0381 0x1b52024c07704ea) (w 0x238c43e40a9813a 0x3ce1ec860d0476 0x2822099c0f70c11 0x1cf20b4c4b5096e))) (q (q (w 0x9e20b9c19d1752 0xba0bac42f0526 0x874212402f84b2 0xb3c18c8aff0a3a) (w 0x11a0c5c4d9059a 0x1940e8834f1796 0x2eec07486d3032e 0xf64511821b0426)) (q (w 0x743c0806901c6 0x1cb43c488b3113e 0x1a404d89e2834f 0x2fb451b409b8832) (w 0x194c129860f10ea 0x1e2457e8bab0cb6 0x4d43c041ad8e5a 0x2b140d881db035a)))) (q (q (q (w 0x10640cb809b1796 0xc01786d31776 0x41c0d3876103e6 0x136439687890216) (w 0x1e1423c847f170e 0x114459889f021a 0x7455187608217 0xd943278781120a)) (q (w 0x42c5c58c3b1216 0x2e1c02288b3113e 0x1e1c3c2847908fa 0x143c18b80668217) (w 0x11c01e82d515a2 0x84c15b823917fe 0x320c0e880e3154a 0x1a417580e9028e))) (q (q (w 0x1e3c0a6801d0342 0x114459889f021a 0x112a01ec55d0fe6 0x198422784a91882) (w 0x212c43a819b0a9e 0x26443028609017a 0xf41d484c1146e 0x16ec1d287f309b2)) (q (w 0xba402288b3113e 0xf62ae873505ca 0xea45e184c11321 0x71c641823480cf) (w 0x740d08147021b 0x1cd401e8b8b00ce 0x42c2ae82e905ca 0xe94022814d1166))))) (q (q (q (q (w 0x19e327890a807b 0x86a085c8e70e11 0x1e240a68bf5179a 0x51e3c083d90e5a) (w 0x11c4f9806518d5 0xd3c0e882bb05a6 0x1b4c06b814701d2 0x743c083d90426)) (q (w 0x1e44058878d09b2 0x15c20cbc7850f2a 0x2bdc2868ab3047a 0x2e203fc14b00fe) (w 0x117422f894311c6 0x28dc4f4860b0c1a 0x1fa05cc3d909b2 0x30ec052406980d2))) (q (q (w 0xbf4034807f9716 0x91412c8bbb0172 0x51c36989f301d2 0x1e143c4828107b2) (w 0x65c3b085bb0f1e 0x1e343ca879109b2 0xa034c0b10f02 0x1e243698c0b025a)) (q (w 0x286a001c7950e5a 0x29c41c840a587d2 0x22204dc11b0136 0x1252096c3e7125e) (w 0x4b41ee83c102ea 0x138c036811b0136 0x129c304406d8f1e 0x6fc096c20d0137)))) (q (q (q (w 0x2945dd806d01d2 0xc03f806d89b2 0x1d843c287950f12 0x7cc3c880690162) (w 0xe9401e878d032e 0x113c46b4003808a 0x11a034c04f111e 0xae203fc34f03a2)) (q (w 0x1fe0e8807f0472 0x1fa0a3c1bd01d1 0x2c407183d900d2 0x307c0c482eb01d2) (w 0x4340584069803a 0x7460f80691716 0x1a62ae87351166 0x103c17f8a73115d))) (q (q (w 0xec2a78a370a96 0x16fc42788750c0a 0x1cd444f815110e2 0x280a03fc55d0fd6) (w 0xbfc1808257022e 0x320c05c89f305c2 0x13642ae87eb0e6a 0x307c02d88af0162)) (q (w 0x130403f889f0b76 0x11445980690eae 0x16e1d2803d0006 0x5ac57281050a9d) (w 0x13043ab855d00da 0x18e2036c89f09b2 0x1b4058407f90b6 0x1fc5e180691166)))))) (q (q (q (q (q (w 0x1d5c260805b115e 0x114001855d00d2 0x3a2001c03d074a 0xd24075403d80ca) (w 0x46c4d0808880b7 0xe0018bbc80cb 0xc0bd80450161 0x95c1904003977a)) (q (w 0x19cc03b40698582 0x1de0a087fe80db 0xd0a03fc1a30201 0x2e606680c7048e) (w 0xa9c152827f03c9 0x192019c033037e 0x2241a4811b00c6 0x1964f5840500c7))) (q (q (w 0x17f40a7803302a5 0x20c04e40898786 0x1840ca859e8107 0x19042fe808680c3) (w 0x3ae235802681c7 0x406227840110bd 0x1bf402b82511501 0x41637a87010d56)) (q (w 0x4363698a210f29 0x3a208bc04f02c1 0x754074407380e6 0x1be03780e88283) (w 0x3a20a9c1d301d1 0x724074407580ea 0x5ae116826082c3 0x3a20bac99501d1)))) (q (q (q (w 0x1d2c07441899246 0x65e0dc80e8832b 0x3a20cdc83501d1 0x2ad407441a1925a) (w 0x69e43580e88347 0x3a20d6c92501d1 0x20f407441b59642 0x6f611683ec8373)) (q (w 0x3a20e0cb6901d1 0xf3c07441c79872 0x74664b80e88393 0x3a20e9caf901d1) (w 0x319407441d59652 0x79613280e883b7 0x3a20f5cc4b01d1 0xb407441ef84f6))) (q (q (w 0x7c657b80e8805b 0x3a20fac2ad01d1 0xff407440a38146 0x82621380e88403) (w 0x3a2109c22d070d 0x5dc074405580aa 0x23e04780e882ef 0x3a2113c4d501d1)) (q (w 0x11c07440af815e 0x3a60a580e8808f 0x189a0a5c0110695 0xc453422982ce) (w 0x302c44c810c845b 0x1e1c04981db15ce 0x64c00580988127 0x91457383d11542))))) (q (q (q (q (w 0x238c190849f10fa 0x2f4c34e869b0c1e 0x1acc049834b0f06 0x7cc3be8787014a) (w 0x1e343ca84d9053e 0x4c2005c22d00ea 0x8b400581670346 0x7cc096877c8017)) (q (w 0x6fc3ca84d9053e 0x250c33283cc8127 0x26645586990676 0x63c3c18bd312d2) (w 0x93c04980110296 0x7cc26c800b037e 0x1e343c887950efa 0xedc001829f0f0e))) (q (q (w 0xa8c05e81628007 0x1a7437c85fd0326 0x2f4c18182e11776 0xb1426c89e9014a) (w 0x22cc3f984550aba 0xc2ae81970696 0x15441168075177a 0x59c0d183328017)) (q (w 0x129a005c22d0016 0xa7c4aa88b309b2 0x22bc162820d0c12 0x2c5de80030aba) (w 0x1ac04c854e821b 0x255445983c709b2 0x22bc162829f049e 0x15440a584550aba)))) (q (q (q (w 0xc116800b021a 0x2eea001c89f177a 0x2ffc05280d103d6 0x307c459887709b2) (w 0x8b40018bbd058a 0x20450d86be8017 0x1b7c4fd808280d7 0x2c2a840838fb2)) (q (w 0x68c0c3400b915e 0x20a04cc167031a 0x1f1c42e83410346 0xb1404c87fd1002) (w 0x59c008814b177a 0x227c11680030016 0x20e22a82348017 0x24c0d282e702e1))) (q (q (w 0x181444a824f037e 0x22bc00588b3041a 0x1892049cbbd058a 0x18bc325826b017e) (w 0x19ac33483970bfa 0x4ac49d855d006e 0x2b2426c81bf155a 0x1e7c3d482f70f32)) (q (w 0xde3be872f0f4a 0x1e043ac82e11171 0x1a741a0860f0bfa 0x13640df8bd31156) (w 0x22cc4578455058a 0x24c008814b006e 0x26627780030016 0xe5c22984590301)))))))) (q (q (q (q (q (q (w 0x2bc445580cb00ba 0x93c1a082630996 0x200454b87c710ba 0x26439b87f90ffa) (w 0x440a58037058a 0xc277829f0126 0x2832001c89f0016 0xfbc031400b8676)) (q (w 0xa940058978806f 0x2e0df88f71096 0x51202ecac90151 0x11144fe409386ae) (w 0x3540508c0b0da6 0xfc14f8109017a 0xc1d28275008a 0x9d407d40998f2a))) (q (q (w 0x2f4a054c0030143 0x18241a58875147e 0x1e443c3820d0132 0x2a414f877d03e6) (w 0x2a2a04cc00304ea 0x93c0b882e105ce 0x21d4411816c817f 0x83405f86090376)) (q (w 0x2ef416288af0aa2 0xc05480150696 0x124204cc89f0132 0x7e451d40a990aa) (w 0x7b40d840bf84ea 0x40c14c895101ab 0x40a086c29f01a2 0x116c08683e501a2)))) (q (q (q (w 0x2fc0b38275031a 0x1b4022803f0aa2 0xe9400180990022 0x14240464003977a) (w 0x1b60cf8172808b 0x1d5c001c0030f1d 0xcd200ec01d011b 0xef2038c07101be)) (q (w 0x8e402340998e9e 0x37403781b50572 0x2341168047843e 0xaec62f82b681a3) (w 0x13641a689d1089e 0x307c459889f07b2 0x2340708bbd003a 0x8d206fc0d1045a))) (q (q (w 0x1d9c58a87731226 0x7400187610e56 0x43606f8b8b074a 0xbdc3d280830f59) (w 0x743be872f0f32 0x2714040834c8107 0x9a43e6845509b2 0x13641a6412b8faa)) (q (w 0x4b63ca87830f1a 0x11544fd89c51861 0xd3426c87408263 0xd0404c8131046a) (w 0x22cc1ec824f01ba 0x20c09583d9025a 0x2e2c00e80d1074a 0x20e116810d01be))))) (q (q (q (q (w 0x8b404680e10211 0xb8c5d4408d8106 0x183c0b686a30376 0x196c26b8775112a) (w 0x1dec58b834d0a8e 0x1d843b38b151226 0x234041801d0006 0x2660688bbd049e)) (q (w 0xf2200ec01d183d 0x20c04c878f04ea 0xc04171858e81bf 0x164c351806d050a) (w 0x5f432d84b50c1e 0x1c6c0a48b17069a 0x741ec80df01a6 0x130c11680030132))) (q (q (w 0x93c0468b8b0106 0x154445780d1177a 0x8b40b38c2e803b 0xe001801d0742) (w 0xe00183c70039 0x760b38c2f0159 0x1f8a036c2df0005 0x143918203027e)) (q (w 0xa041c0030eee 0x814001408d8746 0x2b653780028133 0xa068c2f30005) (w 0xbd400140df823e 0x47e17c8002821b 0xa095c3130005 0x1b40ff412d85f6)))) (q (q (q (w 0xc601880028263 0xa06cc0d90005 0xc44001413f85da 0x58e1878002828b) (w 0xa0bec3f90005 0x65400141818312 0x6260d38002830f 0xa0c6c9490005)) (q (w 0xe7c001418f9696 0x65e0e18002832b 0xa0d3c06d1709 0x1b408e41b5867a) (w 0x70e0e48002823b 0xa0e4c1d10005 0x12ac00141d1929e 0x3b6076800283b7))) (q (q (w 0xa0eac1d50005 0xbbc00141eb875a 0x30e061800283db 0xa0f9c24d0005) (w 0x79400141f99312 0x25e04b800283cb 0xa2a0ffc06d0b01 0x36c001420580da)) (q (w 0x2ce059800281b7 0xa016c02d0005 0xfd4001421f87ae 0x7d60fa8002845b) (w 0xa051c0a30005 0x82400142358962 0x15602a80028413 0xa11cc4f10005)))))) (q (q (q (q (w 0x1264001417782ee 0x23e04780028477 0xc2211ecb7d0005 0x1b4270424180da) (w 0x91e26e80028487 0xa125c41f0005 0x43c00141438286 0x5e60bc8002821f)) (q (w 0xca001c0f50005 0x1b4044403380da 0x2260ba81b080db 0xac0f840f5831e) (w 0x2f4c057869c831f 0xd2c26c82cb019a 0x7745f981b1058a 0x2ecc0218b9d160e))) (q (q (w 0x2fc405680d9043e 0x63c0e140af815a 0x7c65f388450256 0x7c405680af1099) (w 0x51416581b0815f 0x2bc11c811f0382 0x1dc2ac8c8483e3 0x204467813680ef)) (q (w 0xc5401e800105a2 0x4de17e81430312 0x7741628a630695 0x50e0218b9d160e) (w 0x4dc041c0830f51 0xbf402a81f10286 0x4ac5f3812d04ce 0x1aa02ac0af023e)))) (q (q (q (w 0x245c42e879f03a6 0x2f9c0d880551002 0x8e408f812b028a 0x1f2202ac1f1015e) (w 0x34402940af82d2 0x4de02a80ad025b 0x50e0e0807307ed 0x51c2b880ff066d)) (q (w 0x6c40fc850f0616 0x4ac086808d0552 0x2f40c681eb0242 0x41c0a8814f009e) (w 0x4ac09040ff8d76 0x151c1c54121821a 0x6412283cd07a2 0x250c0e08afb00e6))) (q (q (w 0x6604785c1109e 0x484039c08d0111 0x294356808501d2 0x1c7c0e6870f09b2) (w 0x20c047801901fe 0x4dc0a18055026e 0x3a4039810c8033 0x2f9c422812b010a)) (w 0x6609b80190286 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15771754560),(1,708172730073229160141054795798),(2,1761392),(4,14161666199),(5,1022603459960624828984276213807),(6,100617461899414),(8,1761313),(10,15772475607),(12,8486434619095421558830),(13,954876934013198478),(14,100615985496097),(15,12215115830),(16,86868935581729),(17,118761685950662),(18,15704932439),(19,12987210473003794833496),(21,97318121644078),(22,711648458804830238),(23,4169401060404111015953),(24,1499315),(25,767557282543071790372944527375),(27,968387733029593238),(29,66527500755034),(30,9731956782),(31,1058472916629209118),(32,1945617168411000880),(33,15704965174),(34,61149295034321960945753504327458455586),(35,12282224686),(36,71032915216947112014225561),(37,10604445729),(38,27506272485524495810158614),(41,1917106),(42,1035927980457803822),(45,8670938105125499658439),(46,6937153601552074652471112371798071),(48,23575307996200166655909898),(49,968390482010407065),(50,1058470171676106905),(51,15200662105624071036960),(52,11806425149669825126432),(53,510074821684515387709254467616),(54,1072090532207275337998464704534),(55,10671480878),(56,14430101663),(58,113810124955694),(59,15704768545),(61,129208120033449),(62,569514684466311547505743290383),(63,513468638280433674),(64,13825605713),(65,8670789456644605853728),(67,93696215596118192817561625),(69,100065222270992),(70,1482931),(71,113810862964782),(72,70427492918818678030581896),(73,118211393192089),(74,2398324455051618361358),(75,12282183830),(76,15772000427),(77,97020761604570819439550502),(78,12618117929805699014681),(79,113813212414094),(80,15772475438),(81,129204898570286),(83,68623707732133950399835851584589914146),(84,1058472921193365674),(85,1917111),(86,15771983918),(87,1657437920154132577),(88,1884256),(89,1630391),(90,968387732626915470),(91,127006882013353),(92,193140409412957761349448032266),(93,3691680832047063111296943720226842),(95,15772475529),(97,1499214),(103,25993897523210070901538826),(104,12013887643),(106,101716906573991),(108,11611234350),(109,1499279),(111,10671595675),(113,103669853607938883508887577),(114,129208120172751),(116,129204227285038),(117,106391228194864679462043680),(118,129204562903086),(119,16443367530),(120,255044967754003262176997089294),(121,53337727782238280354887999100576595997),(122,810741401750978606),(123,15533198908101577072662),(125,15503999022),(126,13024441714077078052886),(128,968387729539514457),(130,747785304563758726295350272028),(132,15503909014),(133,128452537762139101943423050),(134,12617924778),(135,86446866464004036719018015),(136,1916979),(137,127008022880406),(139,87971601793039),(141,119311441690777),(142,3320567071050024763402),(143,12617859226),(145,122414291183437625738649622),(146,11806681854848652394528),(147,12323073621712031006734),(148,8053825565),(149,1548445),(150,15704875163),(151,10551947455322220773387),(152,1342130966025822218),(153,11843850093359666749462),(154,118211728760977),(156,126454441230369),(157,436896996905967641),(158,26296202859673312393682958),(159,12685041835),(160,15503515694),(162,1548461),(164,279803768576604373966018437152),(165,704545),(169,127005875298350),(171,299616552525263421529146122272),(172,36574175471421784959868953),(173,15704719384),(174,113643491678320666228826199),(175,1612415116274950179),(176,127004935774254),(177,12684992669),(181,11879448623),(182,129208187412646),(183,3579078221848289452046),(184,279794095989347741577211330592),(185,1360122824748253219),(186,93469830922286),(187,9597550638),(188,100616858058920),(190,12282282134),(191,10470228001),(192,129758144315438),(193,10470162465),(194,103367622153040725921095702),(195,1022413883913125934),(196,129207784554542),(197,61146942257474661218891827075759939618),(198,129203757498414),(199,11342585902),(202,12617965738),(203,12349530278),(204,8782530970267713599941270992846879),(205,1053956125547028526),(208,1040428282355720238),(209,87971601784878),(210,11142297321521979711530),(211,91284894117780385517895718),(212,10604118049),(213,14905419600110310195234),(214,932332544376094766),(215,12148154512),(216,12081004712),(217,8633621225828830863392),(218,1851573),(219,930967483754975380807849967688),(220,936862535235395630),(222,63173938059619417444311055),(224,113810863341614),(225,103365368561710),(226,10604183585),(227,1040455771018821678),(228,129207449002030),(230,100066161795102),(232,118208171581593),(234,15772024878),(236,14942074387581001416719),(237,12282314906),(238,1917143),(239,4021867640762111950892),(240,55916988589755603762937888),(241,11812397102),(242,129204428587054),(244,14942371661443848871953),(245,129203958825006),(246,11806974588824431476768),(247,87421510426670),(249,15235260584),(250,129205972090926),(251,129758144553130),(252,15772434605),(255,282280554021248159845097685010),(256,1053956123667980334),(257,12214730809),(258,103669853657478479409840153),(259,8782530966035846037480816169443342),(260,15771820078),(261,113647513257681569198833694),(262,11806425149669892284448),(263,14094377141),(265,69520835506133849342664751),(267,20106885910746344471045829746059583510),(268,15503843374),(269,2292159902540341516345447108853791),(271,1917109),(272,711652310518538270),(273,436899197472727065),(274,8486430098996811202592),(275,127005002817582),(276,10671570977),(277,247617025176164644919093821456),(278,1507511),(279,297135835857889432578000748568),(282,15168356535),(283,83569393803297),(284,12148097178),(285,15772082349),(286,10738720925),(287,16376414386),(288,18777373921609268776082288086555557916),(289,1342132619454013450),(291,14429708334),(293,12282314909),(298,129208120033446),(305,31435871654542306642878486),(308,569514683359232170312969084960),(311,91282385811019997544923183),(312,927828392173494287),(313,16376414418),(314,15772475619),(315,299615645461855750389538013198),(318,126453501706273),(334,279803768244540444497489870862),(341,579425458335606832731261362208),(343,31435871780642546117820438),(344,1035941171509780551),(364,12416630936),(379,113256207884352),(389,16443531443),(394,15235440819),(397,15504007351),(411,963870386419859479),(421,1753174),(422,279805884528870633537433624608),(425,931000430673260010152024014902),(426,4665464295147507733390974425366575),(430,123616354638624696635285538),(433,111229661834623443360555056),(440,36574175493948582075613232),(441,128108541436054),(442,15503999127),(444,34155991763780352531103776),(445,7932924208287813410846),(450,257522661221303457866307723295),(453,1657451112078770224),(464,12214255649),(466,115),(467,14832746699),(469,8670933598226866561088),(481,3547423),(484,127008761110678),(498,127008761127078),(503,118211795427478),(504,1058470171474780360),(511,115462613909610),(514,15168364757),(521,129208187412678),(526,8486322012607902048303),(529,279803768724034196522601160718),(532,1035927977369919527),(534,710640149700285549333606301718),(540,833266547921461360),(560,7600878292668978028559),(562,129206173704365),(565,106391228158818840012849184),(566,50346599676158378974776458692735975434),(568,12987016787981905887309),(581,15168323762),(583,15168356530),(586,14430150834),(595,127243907094936548807204902),(596,194621209395299),(598,15705358563),(611,14362214489),(616,91277921235013572783104045),(623,1040432681274703918),(635,93469629595694),(657,123323051700608133906350132),(675,1020099166546597742856454406176),(687,11142342353119804121105),(688,123617129618052973334986786),(689,15200626076826045120544),(713,3547439),(737,3514655),(754,3481903),(756,34155991687194967395319822),(762,2892087),(766,3547447),(775,3547457),(784,1445717610041311280),(790,24181431311140196295327758),(793,56826586155609843855182518111602655242),(797,3449175),(801,14508844018487257410486286),(811,29319845722928921377816598),(826,11806735945873540644896),(838,1819518578539003956),(847,299615645461891771489036132384),(849,11806425149670160719904),(850,824246703410585742),(852,279803768576604364068803043350),(855,15638143153),(860,113259361976353),(861,129206509478058),(921,10588940058399664103456),(929,7600878300365559554063),(930,819754099772031030),(931,34155991763778153507848224),(934,11437733493362508881970),(999,15705161806),(1049,9664077871),(1058,10604380193),(1059,106393368057717874364260432),(1061,3383655),(1062,1917024),(1063,3383583),(1070,126451421356128),(1071,126454038577241),(1072,69518842983037269615321177),(1076,1058459725644046478),(1080,19647110820264355939172366),(1082,3449209),(1085,279803768724178316658479456278),(1086,12987052816778589241376),(1098,3383599),(1108,36573843362457421347078166),(1109,36573843430029008950460454),(1112,5313130711024602046502),(1114,1035907085978312785),(1116,11437526296992653131814),(1118,118211527385238),(1122,114363102445735),(1128,14508844018487257410519054),(1129,10551974489564368805902),(1131,29319698112917294823981070),(1132,819738700904136727),(1134,19647258394216945615552526),(1137,3514721),(1139,3481935),(1141,3449143),(1143,279803768576604378913216659487),(1145,34154552733070276633559054),(1147,3383607),(1149,240186664156269352916145717279),(1154,3383639),(1157,12987052816778924843040),(1161,117659958714422),(1163,12214599737),(1167,29319845722916825407553568),(1168,12215058489),(1172,3383631),(1176,2941271),(1182,19647110820264355939139598),(1183,14508844000472858901004302),(1185,3481969),(1193,1035877396009836583),(1197,118211393175694),(1200,12684951648),(1203,2398324453952576544793),(1213,113810192195734),(1217,96718529974000387191210001),(1218,13872496541113814548536),(1223,279794095952431733781381193750),(1233,3449191),(1235,14430126247),(1244,23878056036510077672480790),(1250,10671562897),(1252,19647110851799450076315670),(1253,6715263390866586460175),(1259,113261912113209),(1273,34155991687204313848217632),(1277,14362542169),(1280,26296202859679909463449626),(1289,8486322008206566809616),(1298,14497276114),(1304,10551929453568162258970),(1307,11806461178467179749408),(1308,15938405764483546472462),(1310,871610736541923756916582121486),(1317,972895730301067417),(1321,2454411750218014255928607238258705),(1322,299610809352780439751368302624),(1327,2398328957001978265617),(1331,14508844000472858901004305),(1347,11031603344631304355874),(1351,15503999119),(1355,1035927976296177703),(1357,127007553347743),(1358,279798327561762288056119066655),(1361,12617969311018801094687),(1367,927828388952268815),(1374,98967590600768),(1387,14832812243),(1394,83569394008153),(1397,702640713217318928),(1405,11812552750),(1406,12987016787981905813536),(1407,13577348635934797389872),(1408,111225640025577860217970735),(1411,15704768542),(1414,255041945181199821217651351566),(1418,927841585306673206),(1431,124806650757288),(1434,13872496542763753201720),(1444,4464580488031405129753),(1450,8486430115490425069607),(1452,113647513365766309310562358),(1453,8486186877128538316823),(1454,86871620321313),(1455,98967590600800),(1457,1035927977906790439),(1468,279800745413397015364444094489),(1472,10551893420373096783894),(1479,15704752156),(1486,1916992),(1492,11142342363015744405542),(1497,1917040),(1513,113643491624268673533354039),(1520,299615645461932318730632953888),(1523,10604478497),(1524,85768417288256),(1528,1917048),(1529,15705358438),(1543,12987435652984156684320),(1544,113260301500449),(1545,927820694115704847),(1554,111225640025575111036100625),(1556,1040455771018895529),(1588,113810192195737),(1602,10603937825),(1608,927828391167139870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x269c0f983150219 0x13c1a5818d03d6 0x1ce0568151021e 0x28dc5f48afd0f31) (w 0xe3a042c2fd0256 0x14240c085710392 0x434122830b06c6 0x1814327808503aa)) (q (w 0x1cc2e0884f1286 0x2160c480ad020e 0x7cc3a2808d0219 0x13c23081eb01d2) (w 0x11d43994089815a 0x1d9c044862d02a2 0x41c0428b150ed6 0x9140ea40858312))) (q (q (w 0x73438784d913e6 0x20c042871f1922 0xdac242822e810b 0x132425084a3019a) (w 0x268c3278267054e 0x259c086856311d6 0x7cc12285bf109e 0x79403983d90376)) (q (w 0x1f543fb818d03d6 0x5dc410877b0f5a 0x20c04288170e4e 0x62425280ad020e) (w 0xd2a039c01900aa 0x77413382c51402 0x14c5ce8043160e 0x41c039808397e2)))) (q (q (q (w 0x11d4085405580aa 0x3340c286570c7a 0x11541ec8341005a 0x32140108c11108a) (w 0xe840a581c50272 0x66058801900aa 0x99c0e088f70e99 0xb14092810d0c0a)) (q (w 0xedc0f981888043 0x2b406180a3032a 0x6600c80ab0032 0xe2a016c2c503d9) (w 0x1d40fa81b907a2 0x19543078943005a 0x7c12388470cb6 0x25ec0478afb048a))) (q (q (w 0x6e41e880ad0412 0xb600c807503ea 0xb44b080210f3d 0x7c03a808f02ea) (w 0x15c2010c0ad0032 0x2cbc2878465074e 0x7cc086808d0616 0x840c4806f03d6)) (q (w 0x8600c80ad15f6 0x80400b812d0359 0xb601080190336 0xd7202ac2050139) (w 0xc8445c852302be 0x183c2fe89051096 0x193c18383050972 0x242c52a81b30cb6))))) (q (q (q (q (w 0x2e74162805304ce 0x1ce22a8bf30682 0x1cd4053864f108d 0x2bac244848d07b6) (w 0x2e3c4e281a300e6 0x1540ad81ef01be 0x2fcc5f8834108aa 0x91c1a580430f9e)) (q (w 0x64010802d074a 0x5fa010c021109a 0x840b3823d0346 0x11c00c40218032) (w 0x8e407a40198042 0xb608380828043 0x11e06c818f0361 0x1eb2039c3530eed))) (q (q (w 0x3b4029405d80ba 0xd6c05b81e280eb 0xb1407e40838226 0x2e7402180cd10fa) (w 0x2044268b0717e2 0x211400c80858696 0x70c10c80470106 0x64056813f011a)) (q (w 0x51408f404780ea 0x7740424083808e 0x6840b081c10056 0x23404181b10142) (w 0xae023801900ea 0x6c40d08013016d 0x840158be702c6 0x1d4023808d023e)))) (q (q (q (w 0x2b409680218032 0x28401680208057 0x1abc08140218032 0x6bc05b84d305ae) (w 0x3c009800716ba 0x2bec0a084f7007a 0xac00c802102ce 0xf9461484de800f)) (q (w 0x1c18d8153038e 0x5c05b40078032 0x1bc07d8165030e 0x1c00c80d90362) (w 0x3e0038019044e 0x6400780a1043d 0x2840968226801f 0x1e0038019001e))) (q (q (w 0x2ea411881a500f9 0x1a1c0c5400f849e 0x201c07987fc8027 0x6fc0638039023a) (w 0x23cc49e887116aa 0x93c0cf82c5041a 0x2a1c0d34017800e 0x2a1c12140198422)) (q (w 0x643514021842a 0x6612780691752 0x2ea400c80210c41 0x5cc397402b849e) (w 0xbdc43e402d833e 0xf62ee81308073 0x28f2023c1930479 0x5241108ae500be)))))) (q (q (q (q (q (w 0x238c058826907b2 0x834302860d1252 0x24840038015044a 0x4f2034c0050096) (w 0x1c8c13887770852 0x89420e82690292 0x1f52037c04b1242 0xf0c3498b810a9e)) (q (w 0xcec21e8641120a 0x73c0b6825509ae 0xfc0da81f90362 0xcdc4fd806f04ea) (w 0xe9400380690696 0xf22034c04b1242 0x8b2037c27506ea 0x1f611280758576))) (q (q (w 0x20e38c82210291 0x21c40fe810703b5 0x30c041805f153a 0x1d603a8007049e) (w 0x1b943f180f11039 0x1439182711002 0x1c025807d00ea 0x41c04b40758186)) (q (w 0x1c5c08151017a 0x30c003805f0186 0x1a4037807480fb 0x250c02281f680d3) (w 0x6740fe8211050a 0x26e432188dd0b82 0x93c261805f1702 0x3dc2df4045800e)))) (q (q (q (w 0x1d8c3cc87ad0006 0x1dda001c3a5007e 0x16fc127882b01ee 0x1c02f8b81127a) (w 0x1f54099820c80eb 0xc03a87d10ece 0xe1d2803f000e 0x1b543d280e300b9)) (q (w 0x1d6088898e80bb 0x20e02f81110129 0x56a042c0691739 0x1f3c02180070106) (w 0x1a45838069010a 0xaec0dd81968107 0x1c127820d0466 0x170442785e50c0a))) (q (q (w 0x30c003807d00be 0x1a40558082810b 0x4400a822480d3 0x22649081dd0107) (w 0x23e0bf80df0451 0x1eb43cf80fd0071 0x24843d6805d011e 0x1a4044834b11b2)) (q (w 0x20a01cc763000e 0x1a407082b50576 0x89202ec0390062 0xad406f82bb02fe) (w 0x8d413a80dd012e 0xe4018806900ba 0x1dea01cc0390156 0xdac43081df09a2))))) (q (q (q (q (w 0xd8c4f9885f081a 0x93c60783d90292 0x182c4a18605112a 0x176106860d11c6) (w 0x1ff4402885d094d 0x20e003876d152e 0x54041805d04d1 0x44106860909de)) (q (w 0x248401c8007000a 0x123c06880a88113 0x9d4547837502ca 0xac402a882a812b) (w 0x9a402e87770dca 0x8dc003841d074a 0x1a40038095083a 0xd2c49084ef0072))) (q (q (w 0x1760ee80558112 0x1db403ac0c500e9 0x1d43b340898dbe 0x2ecc04481490db2) (w 0x1741a5808f13f6 0x1a400380551242 0x99c5bc40558072 0x960128bb302b6)) (q (w 0x5e444a81fd1751 0x8340dd81cb0c0a 0x3841bd800502fa 0x8ec018814d000e) (w 0x13ec56b857080bb 0x5e40f9829b041e 0x5f415a81cb05ba 0x8ec02e823501ba)))) (q (q (q (w 0x154018803900d2 0x1a400e80550156 0x118c4c2401d80aa 0x1b434e89210f5a) (w 0x1d8c3d2879f0182 0x30c072870f0daa 0x7400383a5076e 0x153459a81008073)) (q (w 0x112c22780ea80ab 0x1dea02ec357026a 0x15402786e911a6 0x14e400480b50416) (w 0xfc411f848b0692 0x12541db80c301ca 0x8c4027895a80ab 0x1c08681fd09fe))) (q (q (w 0x1a4095805c80d3 0x125402a83ff0012 0x1c7a02ac4ef000a 0x2d6400582a316b6) (w 0x129418a8a25089e 0x2e13388f7000e 0xdcc462816b03f5 0xd2445e8029026a)) (q (w 0x9cc1f881b10012 0x234005840503f2 0x20c47180ef00aa 0x1834427889510ea) (w 0x93c33a86050c12 0x39400284ef0072 0x30c16c8921000e 0xf32004c01d076e))))))) (q (q (q (q (q (q (w 0x1e7a005c3cb00b6 0xa638786d50276 0x11cc4a940398696 0x10ec039849f054a) (w 0x23dc482887511c6 0xd2c30286090c1a 0x88c01d8b4880ab 0x1b94415881d0852)) (q (w 0x15410687230eee 0x27ec19b834b083a 0x6c41ac807a8077 0x16e13a81b503f2) (w 0x1c01c89210075 0x7402d83b70186 0x5643d640098012 0x1b543b187a90f4a))) (q (q (w 0xee00481dc8073 0x1ddc3b682170ef5 0xe94003876f0da2 0xcdc1a58029004a) (w 0x30c01d8009000e 0x26025801d076e 0xa600e805b1739 0x7741a58025000d)) (q (w 0x2400f805b0052 0x9600e83b70186 0x1c01c80710695 0x941db80c30012) (w 0x1c40044029803a 0x17d40134039803a 0x20744158047010e 0x15433a820d1066)))) (q (q (q (w 0x240148921018a 0x1c012841d13f6 0xedc06180390696 0x1a7c3704027803a) (w 0x27ec01386e90dca 0x30c4908025000e 0xe4014801d076e 0xedc0618009003e)) (q (w 0x8f40bf401d803a 0x2600e81670012 0x76477847f11ad 0x6200fc0570845) (w 0x1a7a00cc605057a 0xcc518402588aa 0x1c42788f7004f 0x9a014c0cd074a))) (q (q (w 0x178c2f388eb0b86 0x9e06683a5000e 0xce43d84750539 0xe60038109017a) (w 0xd2c06684550d51 0x1c55787990072 0x16c3b183a5007e 0x1e7c3d487ad0f3a)) (q (w 0x275c16280448073 0xe9401f80cd0006 0xee00a834b00b6 0x244c58a816f0481) (w 0x1db43b3876b0e86 0x1c01d872b0ede 0x16c01c83a5007e 0x3340014039802a))))) (q (q (q (q (w 0xd2c01c87770406 0xe9401f805b002a 0x112c227801c8007 0x9dc19d8033017a) (w 0x76557879905ee 0x309401b88690d69 0x212c036867d017a 0x425284c90cd6)) (q (w 0x1364004801d00ca 0x1c1d287a5037e 0x2a8c239890a8003 0x115403686410cb6) (w 0x1e74000834b019a 0x1d8c3cf87ad0f4a 0x60018007074a 0x765b189b90fa9))) (q (q (w 0x17c47b8b550549 0xb14106893d0c0a 0x18a00ec24f003a 0x21a419d811b0046) (w 0x19ac364804f099a 0x2d8c0368a67127e 0xe9400480071042 0x21a424a80628047)) (q (w 0xa941518a1304ce 0x24f4302804f11ee 0x8c162820d14be 0x2400e8065094a) (w 0x86a00ec007049e 0x17c1ec81991472 0x1d0440287f70faa 0x5a011c24f102e)))) (q (q (q (w 0x5e00387c500be 0x21c45aa84790435 0x250c057824f11e6 0xf2019c20d0c16) (w 0x5c019805903b2 0xb40078363042a 0x182c44a80831286 0xb1410686050c12)) (q (w 0x3e003824f0046 0x27c05c804f025d 0x1334264833b09b6 0x178c2f389a30b86) (w 0x1d045b187f7034a 0x284a00bc3b71042 0x8c42af804f0036 0x83430288951752))) (q (q (w 0xe340fe8017058a 0x19401b84a50d76 0x2f406383ef001e 0xc2778009003a) (w 0x3e0038001049e 0x23ec01480270031 0x1d045b18805127e 0x1c12788171042)) (q (w 0x11e44854017819a 0x238c51887fd0fde 0x1814306884f0052 0x5c162820d127a) (w 0x13bc007834b019a 0x1c000824f0006 0x2c540cc8040801f 0x1dbc395824f0ece)))))) (q (q (q (q (q (w 0x24f400988dc802f 0x22009c24f040e 0x8741b840198126 0xcec48f807f0037) (w 0xf3423c81150356 0xb341e8814f0246 0x1a7c1a6842d059e 0x21a400c834b1226)) (q (w 0x4c02789cb00b2 0x1c12784ef074a 0x13643b6876f0e56 0x45406740138ef6) (w 0x39c00388d10232 0x6f400540198012 0x1aec0fe8019009e 0x1c21883ef006e))) (q (q (w 0x2e05e872b0012 0x1a744858485036d 0xcec00d40198cb6 0x7641e6807f0356) (w 0x81c351804f00b2 0xf8c1ef80190c1e 0xd3416782cd07a2 0xd2c48980c90d3e)) (q (w 0x136400b80130016 0x1db43b587730ef6 0x93c007872b0ede 0x1c27783a50002) (w 0x136404d40018006 0x1c7c393820d037e 0x4387870b039a 0x19a000c0070006)))) (q (q (q (w 0x2ec09e84790052 0x80c40e84290696 0x20ac26387f31002 0xe9439180050eee) (w 0x60018001000e 0x1e7c3ce82f71479 0x1c02f83b7010a 0x193c2e088e70186)) (q (w 0x8b2001c07d109e 0x8b2005c0090872 0x324412784d903c2 0x1c3c38c871f0e4e) (w 0x8ec037800b0006 0x1c00080c3076e 0x1ea426c88b08003 0xeac27484128007))) (q (q (w 0x2af4642804d0676 0x16c0fc81b51822 0x334008800704ea 0x552005c0010296) (w 0x19ac0ff83c3022a 0x198425484c9055e 0x3e15f82c70ac2 0x5740db840b1545)) (q (w 0xf7c2f188750c76 0x9242f4823307c6 0x136445483a5001e 0x33422a8007037e) (w 0x13244988aa2801f 0x19840ec84a907f6 0xb1c1d285610356 0x1c0df88a9057e))))) (q (q (q (q (w 0x11cc2384011819a 0x24144718aa30c66 0x4e066867d0d0a 0x8541ce846d0349) (w 0x9240098aff0a3a 0x136400780590022 0x32140038455019a 0x1e843cf800b0272)) (q (w 0x7140a584ef0e5e 0x122005c0010352 0x240b68a8f0122 0x6d45af81cf04ea) (w 0x59c13a80bf03f2 0x3e0008be7108a 0x2c0428e839d0455 0xcfc2fc84531286))) (q (q (w 0x98c15288a9070a 0x3c09c8a9710ba 0x5ec162824f0ff2 0x211403c80cd0016) (w 0x6a40e2814b0742 0x182005c0070002 0x164c11981a5006a 0x22ac34e80cb0682)) (q (w 0x6fc26c8bd31152 0x1c7c0e6824f08aa 0x1c1c387803f0e32 0x1c0e281a90016) (w 0xe844228079074a 0x22005c0010296 0x3406a400f81ae 0x264007817d056a)))) (q (q (q (w 0x2c00480310496 0x2e74000c00117ce 0x99c06689c88017 0x14c162824f0696) (w 0x2c5f88bb303ba 0x40218001000e 0x2aa005c001160e 0x1da005c00b0002)) (q (w 0x252000c00b0002 0x2e000805b002a 0x238c43e83d11535 0x8340a4860d0f9e) (w 0x2ecc1a582c508aa 0x21340ee804317e2 0x2c0008b9d000e 0x3e0b38c688017))) (q (q (w 0x59c11e89c50305 0x2e00080090016 0x4600089c50011 0x1eb43cc81bf0005) (w 0x49a001c7630f4a 0x79c14280210712 0x9bc118836313ae 0x250c18f820d005a)) (q (w 0x12d430785931252 0x1d1c32d864f0caa 0xc040883308d6 0x245c42e806a8027) (w 0x1b24244801e802b 0x2d8c3ea87050fee 0x238c57e87cc802f 0x41430684d90912)))))))) (q (q (q (q (w 0x2254162820d13e6 0x12245f040198a8e 0x643b386ef0ee6 0x5c2a3889504de) (w 0x240e88005002a 0xc04088330002 0x1dca002c0070016 0x1d1c60984d90032)) (q (w 0x13bc00b84550026 0x84c00180811066 0x4400380050696 0x64411e40038016) (w 0xc1aa40138012 0x20cc04080050696 0x4c00580070022 0x2fa41bc40038002))) (q (q (w 0x1ea435a84d907d2 0x20cc3cf87a50f5a 0x164c0154005800e 0x14432d81e7057a) (w 0x108c250802f06f2 0x2d8c38286c90252 0x563bd88170e82 0x183c3b989830d81)) (q (w 0x21f43a3865b09b2 0x9200ac01508aa 0x22d41f486c90116 0x1a3200ac833002a) (w 0x27cc207828303d2 0x2a5c0ab869f02e2 0x245c42e86bf0ffa 0x543fc876d100a)))) (q (q (q (w 0x1c41a584ef074a 0x444198013000a 0x4001800b000e 0x1c042448a52802b) (w 0x200426386c51056 0x1c400a87f30eee 0x1c0018011000a 0xe00080130016)) (q (w 0x20cc5ce82ab00a5 0x2c00380030022 0x2c3406f81168007 0x20cc0c186b90102) (w 0xe84007801104fa 0x1c00181670296 0xe00580010012 0x292c11a823b0959))) (q (w 0x2cc0eb86a501f2 0x3416a81b101b6 0xc4069817d056a 0x480010006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h61 h67 h95 h96 h97 h109 h123 h126 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4137 u112 112) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1051,(R (R (R Z2112 u73 73) u97 97) u109 109),Z3602⟩,⟨Z379,(R u18 Z1293 18),(R Z2298 u47 47),Z3829⟩,⟨Z615,Z1502,(R (R Z2747 u119 119) u125 125),(R Z3957 u120 120)⟩,⟨Z790,Z1850,Z3324,Z4053⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z4156 u124 124),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u82 Z1103 82),(R u98 Z2152 98),Z3649⟩,⟨(R u1 Z414 1),(R (R Z1363 u31 31) u59 59),(R (R Z2459 u47 47) u64 64),Z3868⟩,⟨(R (R (R Z666 u69 69) u73 73) u109 109),(R (R Z1631 u31 31) u64 64),(R u61 Z2917 61),Z3976⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1922 34),Z3395,(R Z4071 u96 96)⟩⟩,⟨⟨Z262,(R (R Z1180 u95 95) u119 119),Z2198,Z3724⟩,⟨Z518,Z1399,(R u98 (R u82 Z2587 82) 98),Z3912⟩,⟨Z715,Z1763,(R u126 Z2997 126),(R Z4013 u124 124)⟩,⟨(R Z940 u3 3),Z1985,Z3464,(R Z4099 u124 124)⟩⟩,⟨⟨(R Z322 u3 3),(R (R Z1232 u96 96) u120 120),Z2241,Z3774⟩,⟨Z557,(R u61 Z1454 61),Z2664,Z3934⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1801 34),(R u128 (R u126 Z3214 126) 128),Z4034⟩,⟨(R u18 Z973 18),Z2027,Z3536,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4142,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R (R Z1070 u69 69) u81 81),(R u34 Z2119 34),Z3616⟩,⟨Z392,(R u18 Z1306 18),Z2333,Z3842⟩,⟨Z619,(R Z1525 u62 62),Z2753,Z3963⟩,⟨Z794,Z1867,Z3328,Z4057⟩⟩,⟨⟨⟨(R u67 Z177 67),(R Z4162 u120 120),(R u67 Z177 67),(R u67 Z177 67)⟩,(R u82 Z1115 82),(R u98 Z2160 98),Z3680⟩,⟨(R u1 Z423 1),Z1369,Z2513,Z3895⟩,⟨Z678,(R u34 (R u1 Z1669 1) 34),Z2946,Z3981⟩,⟨(R u18 Z894 18),(R u98 Z1937 98),Z3417,(R (R Z4075 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1186,(R (R Z2219 u111 111) u123 123),Z3741⟩,⟨Z525,Z1404,(R (R Z2616 u55 55) u59 59),(R Z3916 u124 124)⟩,⟨Z722,Z1777,(R (R Z3092 u59 59) u64 64),Z4020⟩,⟨Z950,(R Z2006 u111 111),Z3489,Z4106⟩⟩,⟨⟨Z334,Z1245,Z2258,Z3791⟩,⟨Z571,(R u61 Z1466 61),Z2683,(R Z3938 u124 124)⟩,⟨Z778,(R u34 Z1812 34),(R u128 (R u126 Z3218 126) 128),Z4039⟩,⟨(R u18 Z986 18),Z2031,Z3543,(R (R Z4124 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z4146 u120 120),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R u18 Z1081 18),(R u34 Z2132 34),Z3620⟩,⟨Z400,(R u82 Z1319 82),(R Z2354 u62 62),Z3854⟩,⟨Z628,(R u126 Z1535 126),(R u126 Z2799 126),Z3967⟩,⟨Z804,(R (R (R Z1903 u69 69) u97 97) u109 109),Z3337,(R Z4061 u120 120)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1153 u31 31) u55 55),Z2170,Z3688⟩,⟨Z471,(R Z1388 u95 95),(R (R Z2539 u81 81) u97 97),Z3901⟩,⟨Z694,(R u98 Z1736 98),(R (R Z2959 u123 123) u125 125),Z3989⟩,⟨(R u82 Z909 82),(R u98 Z1944 98),Z3434,Z4081⟩⟩,⟨⟨Z303,Z1192,Z2224,Z3759⟩,⟨(R u67 Z543 67),Z1413,(R (R Z2642 u119 119) u123 123),Z3923⟩,⟨(R (R Z748 u31 31) u47 47),(R u67 Z1781 67),(R Z3097 u64 64),(R Z4025 u112 112)⟩,⟨(R u67 Z960 67),Z2011,Z3496,(R Z4110 u120 120)⟩⟩,⟨⟨(R u67 Z344 67),Z1262,(R (R Z2275 u112 112) u124 124),Z3800⟩,⟨Z588,Z1481,(R u61 Z2705 61),Z3945⟩,⟨Z782,(R u98 Z1827 98),(R u126 (R Z3228 u125 125) 126),Z4043⟩,⟨(R u82 Z1007 82),(R (R Z2063 u112 112) u120 120),Z3561,(R Z4128 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R Z4150 u124 124),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u18 Z1089 18),Z2140,Z3639⟩,⟨Z404,(R u82 Z1328 82),Z2446,Z3862⟩,⟨Z633,Z1617,(R (R Z2881 u55 55) u64 64),(R Z3972 u112 112)⟩,⟨(R (R Z826 u96 96) u112 112),(R u34 Z1912 34),Z3357,(R Z4067 u96 96)⟩⟩,⟨⟨(R u1 Z211 1),Z1161,(R (R Z2191 u47 47) u59 59),Z3716⟩,⟨Z498,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3906⟩,⟨Z702,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2965,Z4005⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z1979 u47 47) u55 55),Z3452,Z4091⟩⟩,⟨⟨Z314,Z1202,Z2231,Z3763⟩,⟨(R u67 Z547 67),(R (R Z1443 u96 96) u124 124),Z2652,Z3928⟩,⟨Z752,(R u67 Z1791 67),(R u63 (R u61 Z3138 61) 63),Z4029⟩,⟨(R Z965 u81 81),Z2019,Z3517,(R Z4115 u112 112)⟩⟩,⟨⟨Z353,(R (R Z1282 u73 73) u81 81),(R u61 Z2286 61),Z3817⟩,⟨Z610,(R (R Z1497 u95 95) u125 125),Z2732,(R Z3951 u109 109)⟩,⟨Z786,(R u98 Z1838 98),Z3320,Z4047⟩,⟨(R u82 Z1012 82),Z2076,Z3577,(R Z4133 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4138 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1053,(R (R (R Z2115 u73 73) u97 97) u109 109),Z3613⟩,⟨Z381,(R u18 Z1297 18),Z2329,Z3830⟩,⟨Z616,Z1503,(R (R Z2748 u119 119) u125 125),Z3958⟩,⟨Z791,Z1852,Z3325,Z4054⟩⟩,⟨⟨⟨(R u67 Z172 67),(R Z4158 u120 120),(R u67 Z172 67),(R u67 Z172 67)⟩,(R u82 Z1107 82),(R u98 Z2154 98),Z3661⟩,⟨(R u1 Z417 1),(R (R Z1364 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3872⟩,⟨(R (R (R Z669 u69 69) u73 73) u109 109),(R u34 (R u1 Z1663 1) 34),(R u61 Z2918 61),(R Z3977 u120 120)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1924 34),Z3397,(R Z4072 u96 96)⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1181 u95 95) u119 119),Z2200,Z3726⟩,⟨Z519,Z1400,Z2594,Z3913⟩,⟨Z719,(R Z1768 u3 3),(R u126 Z2998 126),Z4017⟩,⟨(R Z941 u3 3),Z1988,Z3465,Z4103⟩⟩,⟨⟨(R u67 Z331 67),(R (R Z1233 u96 96) u120 120),Z2242,Z3784⟩,⟨(R u67 Z558 67),(R u61 Z1456 61),Z2665,Z3935⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1803 34),(R u128 (R u126 Z3215 126) 128),(R Z4035 u96 96)⟩,⟨(R u18 Z981 18),Z2028,Z3539,(R Z4120 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4143,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R (R Z1072 u69 69) u81 81),(R u34 Z2125 34),Z3617⟩,⟨Z394,(R u18 Z1308 18),Z2338,Z3847⟩,⟨Z620,Z1532,(R Z2778 u62 62),Z3964⟩,⟨Z795,Z1877,Z3331,Z4058⟩⟩,⟨⟨⟨Z184,(R (R Z4163 u120 120) u124 124),Z184,Z184⟩,Z1126,(R u98 Z2161 98),Z3683⟩,⟨(R u1 Z426 1),Z1370,Z2525,Z3896⟩,⟨Z689,(R u34 Z1723 34),Z2947,Z3983⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1938 98),Z3418,(R Z4076 u96 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1187,(R (R Z2221 u111 111) u123 123),Z3745⟩,⟨Z528,Z1406,(R (R Z2619 u55 55) u59 59),Z3918⟩,⟨Z723,Z1778,(R (R Z3093 u59 59) u64 64),Z4022⟩,⟨(R u67 Z951 67),(R (R Z2008 u111 111) u119 119),Z3491,Z4107⟩⟩,⟨⟨Z335,Z1247,(R (R Z2270 u112 112) u124 124),Z3792⟩,⟨Z572,(R u61 Z1467 61),(R (R Z2694 u120 120) u124 124),Z3940⟩,⟨Z779,(R u34 Z1813 34),(R u128 (R u126 Z3219 126) 128),(R Z4040 u109 109)⟩,⟨(R u82 Z997 82),Z2033,Z3553,(R Z4125 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4147,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R u18 Z1082 18),(R u34 Z2134 34),Z3632⟩,⟨Z401,(R u82 Z1322 82),(R u126 Z2374 126),Z3858⟩,⟨Z630,(R u126 Z1536 126),(R Z2802 u120 120),Z3969⟩,⟨Z805,Z1905,Z3339,Z4062⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1154 u31 31) u55 55),Z2172,Z3691⟩,⟨Z472,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3902⟩,⟨Z695,(R u98 Z1737 98),(R (R Z2960 u123 123) u125 125),Z3995⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z3437,(R Z4083 u109 109)⟩⟩,⟨⟨Z308,Z1197,Z2226,Z3760⟩,⟨Z544,Z1423,(R (R Z2645 u119 119) u123 123),Z3924⟩,⟨(R (R Z749 u31 31) u47 47),(R u67 Z1782 67),(R u63 (R u61 Z3135 61) 63),Z4026⟩,⟨Z961,Z2014,Z3498,Z4111⟩⟩,⟨⟨(R u67 Z345 67),Z1265,(R u61 Z2282 61),Z3810⟩,⟨Z590,Z1490,(R u61 Z2708 61),(R Z3946 u96 96)⟩,⟨Z783,(R u98 Z1828 98),Z3317,Z4044⟩,⟨(R u82 Z1008 82),Z2064,Z3566,(R (R Z4129 u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4153,(R u67 Z139 67),(R u67 Z139 67)⟩,(R u18 Z1093 18),(R u98 Z2145 98),Z3641⟩,⟨Z405,(R u82 Z1329 82),Z2453,Z3863⟩,⟨Z634,(R (R Z1628 u31 31) u64 64),(R (R Z2883 u55 55) u64 64),Z3973⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1916 34),Z3359,(R Z4068 u96 96)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1176 u95 95),(R (R Z2193 u47 47) u59 59),Z3719⟩,⟨(R (R Z510 u66 66) u73 73),Z1394,(R u98 (R u82 Z2577 82) 98),Z3907⟩,⟨Z703,Z1746,Z2968,Z4007⟩,⟨Z917,(R (R Z1982 u47 47) u55 55),Z3460,Z4093⟩⟩,⟨⟨Z315,Z1211,Z2233,Z3764⟩,⟨Z548,(R (R Z1445 u96 96) u124 124),Z2653,Z3929⟩,⟨Z755,(R u67 Z1792 67),(R u63 (R u61 Z3139 61) 63),(R Z4030 u120 120)⟩,⟨Z970,Z2020,Z3521,Z4116⟩⟩,⟨⟨Z362,(R (R Z1285 u73 73) u81 81),(R u61 Z2293 61),Z3823⟩,⟨Z612,(R (R Z1499 u95 95) u125 125),Z2733,(R Z3952 u112 112)⟩,⟨Z787,(R u98 Z1839 98),Z3321,(R Z4048 u124 124)⟩,⟨Z1021,Z2077,Z3578,(R Z4134 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z4139 u112 112) u124 124),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1058,(R (R (R Z2116 u73 73) u97 97) u109 109),Z3614⟩,⟨Z389,(R u18 Z1299 18),Z2330,Z3831⟩,⟨Z617,Z1512,(R (R Z2750 u119 119) u125 125),(R Z3959 u124 124)⟩,⟨Z792,Z1854,Z3326,(R Z4055 u109 109)⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4159,(R u67 Z173 67),(R u67 Z173 67)⟩,(R u82 Z1109 82),(R u98 Z2157 98),Z3665⟩,⟨(R u1 Z420 1),(R (R Z1366 u31 31) u59 59),Z2488,Z3875⟩,⟨(R (R (R Z670 u69 69) u73 73) u109 109),(R u34 (R u1 Z1666 1) 34),(R u61 Z2919 61),Z3978⟩,⟨(R u18 Z890 18),(R u98 Z1932 98),Z3399,(R Z4073 u96 96)⟩⟩,⟨⟨Z287,Z1182,Z2211,Z3733⟩,⟨Z522,Z1401,Z2604,(R Z3914 u120 120)⟩,⟨Z720,(R Z1769 u3 3),(R Z3015 u124 124),Z4018⟩,⟨Z948,Z1997,Z3467,(R Z4104 u109 109)⟩⟩,⟨⟨(R u67 Z332 67),(R (R Z1234 u96 96) u120 120),Z2247,Z3787⟩,⟨(R Z561 u73 73),(R u61 Z1457 61),Z2670,(R Z3936 u120 120)⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1810 34),(R u128 (R u126 Z3216 126) 128),Z4036⟩,⟨(R u18 Z983 18),Z2029,Z3540,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4144,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1076,(R u34 Z2128 34),Z3618⟩,⟨Z395,Z1311,Z2342,Z3848⟩,⟨Z621,(R u126 Z1533 126),(R u126 Z2787 126),Z3965⟩,⟨Z796,Z1881,Z3333,Z4059⟩⟩,⟨⟨⟨Z185,(R Z4165 u124 124),Z185,Z185⟩,Z1129,(R u98 Z2163 98),Z3684⟩,⟨Z429,Z1375,(R (R Z2537 u81 81) u97 97),Z3897⟩,⟨Z690,(R u34 (R Z1729 u2 2) 34),Z2948,Z3985⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z3424,(R (R Z4077 u96 96) u124 124)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1190,(R (R Z2222 u111 111) u123 123),Z3756⟩,⟨Z531,Z1407,(R (R Z2620 u55 55) u59 59),Z3919⟩,⟨Z724,(R u67 Z1779 67),(R (R Z3094 u59 59) u64 64),Z4023⟩,⟨Z952,(R (R Z2009 u111 111) u119 119),Z3493,Z4108⟩⟩,⟨⟨Z336,Z1251,(R (R Z2272 u112 112) u124 124),Z3794⟩,⟨Z573,Z1478,(R (R Z2699 u120 120) u124 124),Z3943⟩,⟨Z780,(R u34 Z1814 34),(R u126 Z3220 126),(R Z4041 u112 112)⟩,⟨(R u82 Z998 82),Z2041,Z3559,(R Z4126 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4148,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u18 Z1083 18),(R u34 Z2135 34),Z3633⟩,⟨Z402,(R u82 Z1323 82),(R u126 Z2375 126),Z3860⟩,⟨Z631,(R u126 Z1545 126),Z2878,Z3970⟩,⟨Z808,(R u34 Z1910 34),Z3341,(R Z4063 u124 124)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1155 u31 31) u55 55),Z2174,Z3706⟩,⟨(R Z484 u2 2),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),(R Z3903 u96 96)⟩,⟨Z698,(R u98 Z1739 98),(R (R Z2961 u123 123) u125 125),(R Z3997 u109 109)⟩,⟨(R u82 Z912 82),(R u98 Z1949 98),Z3439,(R Z4085 u112 112)⟩⟩,⟨⟨Z309,Z1199,Z2229,Z3761⟩,⟨Z545,Z1428,(R (R Z2646 u119 119) u123 123),(R Z3925 u96 96)⟩,⟨(R (R Z750 u31 31) u47 47),Z1789,(R u63 (R u61 Z3136 61) 63),Z4027⟩,⟨(R u67 Z962 67),Z2016,Z3500,(R Z4112 u124 124)⟩⟩,⟨⟨Z346,Z1268,(R u61 Z2284 61),Z3813⟩,⟨Z607,(R (R Z1495 u95 95) u125 125),(R u61 Z2709 61),Z3949⟩,⟨Z784,(R u98 Z1836 98),Z3318,Z4045⟩,⟨(R u82 Z1009 82),Z2065,Z3572,(R Z4130 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4154 u120 120),Z159,Z159⟩,(R u18 Z1094 18),(R u98 Z2148 98),Z3642⟩,⟨(R u1 Z408 1),(R u82 Z1332 82),(R (R Z2456 u47 47) u64 64),Z3864⟩,⟨Z643,(R (R Z1629 u31 31) u64 64),(R (R Z2884 u55 55) u64 64),Z3974⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1917 34),Z3378,(R (R Z4069 u96 96) u109 109)⟩⟩,⟨⟨Z249,(R (R Z1177 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3721⟩,⟨Z512,Z1395,(R u98 (R u82 Z2583 82) 98),(R Z3908 u109 109)⟩,⟨Z704,Z1752,(R Z2987 u62 62),(R Z4009 u120 120)⟩,⟨Z922,(R (R Z1983 u47 47) u55 55),Z3462,(R Z4095 u120 120)⟩⟩,⟨⟨Z316,Z1214,Z2235,Z3765⟩,⟨(R u67 Z555 67),(R (R Z1446 u96 96) u124 124),Z2654,(R Z3930 u109 109)⟩,⟨Z761,Z1799,(R u63 (R u61 Z3140 61) 63),Z4031⟩,⟨(R u18 Z971 18),Z2021,Z3524,Z4117⟩⟩,⟨⟨Z377,Z1288,(R u61 Z2295 61),Z3826⟩,⟨Z613,Z1500,Z2736,Z3955⟩,⟨Z788,(R u98 Z1840 98),Z3322,(R Z4050 u96 96)⟩,⟨Z1023,Z2089,Z3579,(R Z4135 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4141,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1064,Z2117,Z3615⟩,⟨Z391,(R u18 Z1303 18),Z2331,Z3832⟩,⟨Z618,Z1514,(R (R Z2752 u119 119) u125 125),Z3961⟩,⟨Z793,Z1855,Z3327,(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u67 Z175 67),(R Z4160 u124 124),(R u67 Z175 67),(R u67 Z175 67)⟩,(R u82 Z1113 82),(R u98 Z2158 98),Z3670⟩,⟨(R u1 Z421 1),(R (R Z1367 u31 31) u59 59),Z2511,Z3881⟩,⟨Z671,(R u34 (R u1 Z1668 1) 34),(R u61 Z2931 61),(R Z3979 u124 124)⟩,⟨(R u18 Z891 18),(R u98 Z1936 98),Z3403,(R Z4074 u96 96)⟩⟩,⟨⟨Z288,Z1184,(R (R Z2217 u111 111) u123 123),Z3735⟩,⟨Z524,Z1403,(R (R Z2615 u55 55) u59 59),Z3915⟩,⟨Z721,(R Z1770 u3 3),Z3091,(R Z4019 u96 96)⟩,⟨(R u67 Z949 67),(R (R Z2005 u111 111) u119 119),Z3488,(R Z4105 u112 112)⟩⟩,⟨⟨(R u67 Z333 67),Z1235,Z2253,Z3789⟩,⟨Z565,(R u61 Z1465 61),Z2671,Z3937⟩,⟨Z777,(R u34 Z1811 34),(R u128 (R u126 Z3217 126) 128),Z4038⟩,⟨(R u18 Z985 18),Z2030,Z3542,(R Z4122 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z4145 u120 120),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u18 Z1077 18),(R u34 Z2131 34),Z3619⟩,⟨Z399,(R u82 Z1316 82),Z2344,Z3849⟩,⟨Z622,Z1534,(R u126 Z2788 126),(R Z3966 u96 96)⟩,⟨Z797,(R (R (R Z1900 u69 69) u97 97) u109 109),Z3335,Z4060⟩⟩,⟨⟨Z186,(R (R Z1151 u31 31) u55 55),Z2166,Z3686⟩,⟨Z460,Z1381,(R (R Z2538 u81 81) u97 97),Z3900⟩,⟨Z693,(R u98 Z1735 98),Z2958,(R Z3987 u96 96)⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z3432,Z4079⟩⟩,⟨⟨Z300,Z1191,Z2223,Z3758⟩,⟨(R Z536 u3 3),Z1412,(R (R Z2641 u119 119) u123 123),Z3922⟩,⟨(R (R Z747 u31 31) u47 47),Z1780,(R (R Z3096 u59 59) u64 64),(R Z4024 u109 109)⟩,⟨(R u67 Z953 67),(R (R Z2010 u111 111) u119 119),Z3495,Z4109⟩⟩,⟨⟨(R u67 Z343 67),Z1260,(R (R Z2274 u112 112) u124 124),Z3799⟩,⟨Z579,Z1479,Z2700,Z3944⟩,⟨Z781,(R u98 Z1826 98),(R u126 Z3221 126),Z4042⟩,⟨(R u82 Z1000 82),Z2044,Z3560,(R Z4127 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R Z4149 u124 124),(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R u18 Z1087 18),(R u34 Z2137 34),Z3635⟩,⟨Z403,(R u82 Z1325 82),(R (R Z2377 u109 109) u112 112),Z3861⟩,⟨Z632,(R u126 Z1546 126),(R (R Z2880 u55 55) u64 64),(R Z3971 u109 109)⟩,⟨Z814,(R u34 Z1911 34),Z3352,(R Z4065 u96 96)⟩⟩,⟨⟨(R u1 Z207 1),Z1156,Z2185,Z3708⟩,⟨Z497,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3904⟩,⟨Z701,(R u98 Z1740 98),(R (R Z2964 u123 123) u125 125),(R Z3999 u112 112)⟩,⟨(R u82 Z914 82),Z1958,Z3445,Z4087⟩⟩,⟨⟨Z310,Z1200,Z2230,Z3762⟩,⟨(R u67 Z546 67),(R (R Z1442 u96 96) u124 124),Z2647,Z3926⟩,⟨Z751,(R u67 Z1790 67),(R u63 (R u61 Z3137 61) 63),Z4028⟩,⟨(R u67 Z963 67),Z2017,Z3505,(R Z4114 u109 109)⟩⟩,⟨⟨(R Z350 u69 69),Z1274,Z2285,Z3816⟩,⟨Z609,(R (R Z1496 u95 95) u125 125),(R u61 Z2720 61),Z3950⟩,⟨Z785,(R u98 Z1837 98),Z3319,(R Z4046 u120 120)⟩,⟨(R u82 Z1011 82),Z2068,Z3575,(R (R Z4131 u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4155,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u18 Z1095 18),(R u98 Z2151 98),Z3644⟩,⟨(R u1 Z411 1),Z1341,(R (R Z2458 u47 47) u64 64),Z3866⟩,⟨Z647,(R (R Z1630 u31 31) u64 64),Z2912,Z3975⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1918 34),Z3384,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨Z261,(R (R Z1179 u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3722⟩,⟨Z513,Z1398,(R u98 (R u82 Z2586 82) 98),(R Z3909 u112 112)⟩,⟨Z706,Z1754,(R Z2990 u62 62),Z4011⟩,⟨Z935,(R (R Z1984 u47 47) u55 55),Z3463,Z4097⟩⟩,⟨⟨Z320,(R (R Z1230 u96 96) u120 120),Z2240,Z3773⟩,⟨(R u67 Z556 67),Z1447,Z2655,(R Z3931 u112 112)⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1800 34),(R (R u61 Z3149 61) u62 62),(R Z4032 u124 124)⟩,⟨(R u18 Z972 18),Z2025,Z3525,Z4118⟩⟩,⟨⟨Z378,(R u18 Z1290 18),(R u61 Z2296 61),Z3828⟩,⟨Z614,Z1501,Z2745,Z3956⟩,⟨Z789,(R u98 Z1841 98),Z3323,Z4051⟩,⟨Z1048,Z2093,Z3601,(R Z4136 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
