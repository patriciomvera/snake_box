import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 1687630) (lf 141838208024582) (lf 141838208024582)) (lf 90673421238059478307651596) (lf 14027448465) (lf 139104933028053)) (node (lf 96217938911371) (lf 4094074931) (lf 14564384981) (lf 3457297)) (node (lf 10330573028832560971784) (lf 106115557187765) (lf 194621209362531) (lf 3408215)) (node (lf 12953313425) (lf 14564270279) (lf 130307900154029) (lf 3539327))) (node (node (node (lf 13356032135) (lf 136351925076026) (lf 13356032135) (lf 13356032135)) (lf 11142112670088899674126) (lf 118211795902611) (lf 136904835801273)) (node (lf 1204243) (lf 66524279119897) (lf 1794139) (lf 3227941)) (node (lf 50031738740763) (lf 9298023808193998979228) (lf 1044962122311188646) (lf 3457383)) (node (lf 1482925) (lf 120410416455883) (lf 1892559) (lf 85772107743256))) (node (node (node (lf 10403029131) (lf 136353267253326) (lf 10403029131) (lf 10403029131)) (lf 35737416572945) (lf 7852466261) (lf 139104664395965)) (node (lf 7748434236364146507923) (lf 1116998273120665752) (lf 1810525) (lf 3211569)) (node (lf 6862900449933387776138) (lf 12953559225) (lf 1117024664621465800) (lf 3482023)) (node (lf 12416524455) (lf 7315529805) (lf 16175145137) (lf 113260167282716))) (node (node (node (lf 17043571204103) (lf 136354877866086) (lf 17043571204103) (lf 17043571204103)) (lf 7084346957107568115856) (lf 12617996333166656897046) (lf 8657969217)) (node (lf 87421443301511) (lf 846779546229620890) (lf 14832738461) (lf 3522881)) (node (lf 8117414155484147122316) (lf 127008023060679) (lf 15772246187) (lf 3449251)) (node (lf 102816082665643) (lf 12322848423588720590862) (lf 1099011914909499570) (lf 128653464518686)))) (node (node (node (node (lf 9799024774) (lf 1917034) (lf 9799024774) (lf 9799024774)) (lf 12685025453) (lf 14027399313) (lf 1117027414004367540)) (node (lf 113811198828687) (lf 7852236853) (lf 16711885015) (lf 3424537)) (node (lf 1269787) (lf 139100906021045) (lf 16242262243) (lf 3539287)) (node (lf 1286297) (lf 15638077641) (lf 139104127393965) (lf 95667175669776))) (node (node (node (lf 40133852274697) (lf 119859653066816) (lf 40133852274697) (lf 40133852274697)) (lf 11745452175) (lf 120410953375891) (lf 136904768684216)) (node (lf 3422773267) (lf 66524279021593) (lf 12765570287955624935450) (lf 3162407)) (node (lf 120407194837147) (lf 4228341807) (lf 66527500754985) (lf 3391851)) (node (lf 56628003266567) (lf 120410416439435) (lf 1974385) (lf 113259898847256))) (node (node (node (lf 11476787339) (lf 128657222615126) (lf 11476787339) (lf 11476787339)) (lf 91882494582086001678942224) (lf 16443416787) (lf 139104597278908)) (node (lf 954848893111279762) (lf 33539064422427) (lf 68725718556701) (lf 3211577)) (node (lf 51129237069837) (lf 1679561) (lf 59930564976683) (lf 3391859)) (node (lf 15637815465) (lf 15906480331) (lf 1990771) (lf 128653330300956))) (node (node (node (lf 43433863553039) (lf 138554169589866) (lf 43433863553039) (lf 43433863553039)) (lf 63225878454323) (lf 119311441748119) (lf 3227907)) (node (lf 118208171532423) (lf 35738222026797) (lf 6376087631) (lf 3260741)) (node (lf 10551960982613777399830) (lf 127008023044231) (lf 62129722712141) (lf 3375485)) (node (lf 129205167055019) (lf 14027448519) (lf 66528306159701) (lf 138549069316126)))) (node (node (node (node (lf 2617434119) (lf 2064508) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 50033618231379) (lf 13872528070710125199448)) (node (lf 26939175854093) (lf 12685090997) (lf 16711885013) (lf 3359007)) (node (lf 50029859676187) (lf 139101174472885) (lf 57731273252903) (lf 3473755)) (node (lf 12953264273) (lf 1663051) (lf 1135037413930401964) (lf 113259361976336))) (node (node (node (lf 900812294115631238) (lf 136352327729216) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416622121) (lf 981902380739747986) (lf 68726792364093)) (node (lf 10403094675) (lf 136901614280857) (lf 121510733439131) (lf 3309867)) (node (lf 120409073885339) (lf 35738222010417) (lf 13282196226605859799080) (lf 3178861)) (node (lf 126455515512999) (lf 1053955576194228362) (lf 13577380161132188991568) (lf 128653061865496))) (node (node (node (lf 13624500363) (lf 126458467762266) (lf 13624500363) (lf 13624500363)) (lf 97318524493969) (lf 16443482325) (lf 1056831)) (node (lf 17044108140563) (lf 11584834533905444192282) (lf 16980353243) (lf 3522875)) (node (lf 10478020865789331144716) (lf 1630279) (lf 1630361895557480490) (lf 3539315)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 1666395090623021106) (lf 95668115193886))) (node (node (node (lf 25840603750407) (lf 136355683172466) (lf 25840603750407) (lf 25840603750407)) (lf 1378164161628233746) (lf 118761685926038) (lf 3326211)) (node (lf 963857191877664902) (lf 35738221977629) (lf 6375989279) (lf 3342667)) (node (lf 10671579287) (lf 1035945575865442438) (lf 68727060930637) (lf 3473789)) (node (lf 1053937981860438154) (lf 62127843434569) (lf 68727597867061) (lf 126455514972206)))) (node (node (node (node (lf 10134610055) (lf 119859250413626) (lf 10134610055) (lf 10134610055)) (lf 26941189349391) (lf 50033618214931) (lf 13872528070709319761976)) (node (lf 10035389090457605750796) (lf 9002857885867424759956) (lf 14564270233) (lf 3490079)) (node (lf 32437673615379) (lf 7084401006900703232156) (lf 1612345298024710182) (lf 3514795)) (node (lf 864778000343957648) (lf 50033081278475) (lf 1974447) (lf 128652524994576))) (node (node (node (lf 5033287691) (lf 126457662455886) (lf 5033287691) (lf 5033287691)) (lf 62125695688721) (lf 5973385299) (lf 14020102025498287898684)) (node (lf 14161207443) (lf 136901614182553) (lf 990912328639266970) (lf 3408175)) (node (lf 120407194820747) (lf 11806492703664705601584) (lf 136905372803273) (lf 3375473)) (node (lf 3825541159) (lf 5436448843) (lf 13577380161131920359472) (lf 86871887822876))) (node (node (node (lf 774704907479523466) (lf 138553095848026) (lf 774704907479523466) (lf 774704907479523466)) (lf 132503030833297) (lf 1761367) (lf 8658067569)) (node (lf 47830433718279) (lf 102816351084699) (lf 139103053766813) (lf 3408193)) (node (lf 12684861595) (lf 47834057990151) (lf 130307900334251) (lf 3252619)) (node (lf 58827831894059) (lf 1695823) (lf 133605898215603) (lf 113260301500446))) (node (node (lf 96216999387275) (lf 133053390684339) (lf 48934106603545) (lf 3547567)) (node (lf 48929945346057) (lf 68723839311901) (lf 1777873) (lf 3457359)) (node (lf 10671595665) (lf 7047028807) (lf 13429788193594314162220) (lf 3408255)) (node (lf 7315234859) (lf 114912858316945) (lf 136905641320661) (lf 136351119769646))))) (node (node (node (node (node (lf 1138823) (lf 1753174) (lf 1138823) (lf 1138823)) (lf 11879686315) (lf 16174948557) (lf 139104933028021)) (node (lf 113810124955787) (lf 7852171315) (lf 136903762043093) (lf 3522833)) (node (lf 12416393367) (lf 106115557187757) (lf 133606435250403) (lf 3424599)) (node (lf 1302673) (lf 15638012103) (lf 139104396091597) (lf 83572547584016))) (node (node (node (lf 7305658333200028598407) (lf 138550948364346) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11142112670088899641358) (lf 133605361361107) (lf 136905574121688)) (node (lf 1812127763) (lf 35737953443865) (lf 50033349713947) (lf 3260709)) (node (lf 50031738707987) (lf 4362592315) (lf 1908841) (lf 3211625)) (node (lf 12081004712) (lf 129207314784459) (lf 1892527) (lf 86871619387416))) (node (node (node (lf 11476770955) (lf 138552290541646) (lf 11476770955) (lf 11476770955)) (lf 62126769446953) (lf 7852499029) (lf 139104127525053)) (node (lf 15944596496403) (lf 1531963) (lf 51133398294557) (lf 3162419)) (node (lf 8043492070650799079562) (lf 12953526449) (lf 1117024664621465768) (lf 3506545)) (node (lf 15637749927) (lf 7315628109) (lf 132507057856721) (lf 117658213859356))) (node (node (node (lf 25839664226311) (lf 138553901154406) (lf 25839664226311) (lf 25839664226311)) (lf 8855234388183685070992) (lf 12617996333166656798742) (lf 3162371)) (node (lf 118208171548823) (lf 102816283967642) (lf 16980353181) (lf 3547567)) (node (lf 1302559) (lf 118210990497927) (lf 1062978719843958954) (lf 3539321)) (node (lf 102815948431499) (lf 12322848423038629232654) (lf 133605831098546) (lf 131951999451166)))) (node (node (node (node (lf 1105927) (lf 1966192) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 16174948497) (lf 1135041812513849524)) (node (lf 7600842263877932630150) (lf 12416622771) (lf 14564384921) (lf 3522841)) (node (lf 17044376608787) (lf 103916399599773) (lf 1892455) (lf 3359067)) (node (lf 12953297041) (lf 15638143177) (lf 1135039063399416012) (lf 1179664))) (node (node (node (lf 92918464454791) (lf 126456722931776) (lf 92918464454791) (lf 92918464454791)) (lf 792729753094504590) (lf 133605092909203) (lf 1121530463204868280)) (node (lf 5570256915) (lf 11511056563710483300376) (lf 12765561280206010400794) (lf 3211559)) (node (lf 102814874558611) (lf 4228341791) (lf 66528037642313) (lf 3441003)) (node (lf 1324083581899038726) (lf 129207314768011) (lf 62129722695761) (lf 117657945423896))) (node (node (node (lf 13624270987) (lf 131955757547606) (lf 13624270987) (lf 13624270987)) (lf 106114751783085) (lf 14832836821) (lf 139104060407996)) (node (lf 954862087250813074) (lf 11584834534455804051498) (lf 68725718491165) (lf 3359035)) (node (lf 51131384569883) (lf 1745097) (lf 1630362445917470794) (lf 3424627)) (node (lf 12416524425) (lf 13758980237) (lf 1666395641519816786) (lf 131951865233436))) (node (node (node (lf 25840603750411) (lf 133057014022256) (lf 25840603750411) (lf 25840603750411)) (lf 63225475784723) (lf 118211661586583) (lf 3260675)) (node (lf 711652314142883974) (lf 35738222026781) (lf 6376087583) (lf 3293509)) (node (lf 10551960982613777399822) (lf 1035945575865450695) (lf 62129722712109) (lf 3391869)) (node (lf 129205167022219) (lf 936862535504150670) (lf 66528306159669) (lf 1425454)))) (node (node (node (node (lf 4764917767) (lf 105565599039546) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488486540) (lf 63227757764691) (lf 13872528070710125199416)) (node (lf 44533509398543) (lf 16443187381) (lf 14564368537) (lf 3408159)) (node (lf 50029725442067) (lf 139101174472877) (lf 56631493189671) (lf 3490139)) (node (lf 1253521) (lf 50033081294923) (lf 1974507) (lf 117657408552976))) (node (node (node (lf 900812294652559497) (lf 138551351017536) (lf 900812294652559497) (lf 900812294652559497)) (lf 26941189333009) (lf 1089988771796639890) (lf 14020102025498824900700)) (node (lf 12013707411) (lf 106115288604825) (lf 121510733373595) (lf 3326251)) (node (lf 102815008776339) (lf 11806208975238779568176) (lf 136905372803303) (lf 3244397)) (node (lf 126455112851590) (lf 1053962173263995018) (lf 13577380161132188991536) (lf 131951596797976))) (node (node (node (lf 7453250302387237781643) (lf 128657491050586) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 106114751783057) (lf 14832803989) (lf 778303)) (node (lf 47830433718291) (lf 103916399648939) (lf 14832853149) (lf 3244349)) (node (lf 10478164998020038606868) (lf 47834058006599) (lf 15906726115) (lf 3277173)) (node (lf 1400875) (lf 14832738445) (lf 134706483716307) (lf 1294366))) (node (node (node (lf 43432789794823) (lf 138555109113976) (lf 43432789794823) (lf 43432789794823)) (lf 133603213615283) (lf 118761685827734) (lf 3350935)) (node (lf 963857191810515078) (lf 68723839311925) (lf 14832836817) (lf 3359055)) (node (lf 10671579279) (lf 1646665) (lf 68727060930605) (lf 3539325)) (node (lf 1417261) (lf 62127843434513) (lf 13724918087124272185396) (lf 128654538260526)))) (node (node (node (node (lf 13355835527) (lf 126456320278586) (lf 13355835527) (lf 13355835527)) (lf 26941189316623) (lf 63227757748243) (lf 136905641238745)) (node (lf 10035389090457605750792) (lf 1515577) (lf 16711884953) (lf 3522847)) (node (lf 50029859659795) (lf 9298023808194401697948) (lf 128108608643271) (lf 3342691)) (node (lf 160532187676712) (lf 58829174300683) (lf 1925351) (lf 131951059927056))) (node (node (node (lf 2885902347) (lf 128656685744206) (lf 2885902347) (lf 2885902347)) (lf 35737416605713) (lf 6241820755) (lf 14020088509751603462204)) (node (lf 12013756563) (lf 864792845361676440) (lf 120960977617050) (lf 3457327)) (node (lf 120409073901723) (lf 11806492703664705568816) (lf 136905372803241) (lf 3408241)) (node (lf 3825606697) (lf 6241755211) (lf 16175177937) (lf 1277980))) (node (node (node (lf 918828892453707914) (lf 128658296356966) (lf 918828892453707914) (lf 918828892453707914)) (lf 132504104607913) (lf 48934106587159) (lf 8658067521)) (node (lf 47830836371475) (lf 103366643826858) (lf 16980353237) (lf 3440961)) (node (lf 14832345243) (lf 56630151012359) (lf 130307900137643) (lf 3375481)) (node (lf 58827026554891) (lf 44535523139655) (lf 134156727894226) (lf 117658348077086))) (node (node (lf 113809185431691) (lf 133052988022930) (lf 66526426882073) (lf 3383707)) (node (lf 48932092846089) (lf 68723570810909) (lf 14765719760) (lf 3490127)) (node (lf 1302685) (lf 5973352521) (lf 139104396091627) (lf 3441023)) (node (lf 4094042157) (lf 14027448521) (lf 136905641320629) (lf 138550143057966))))) (node (node (node (node (node (lf 1204359) (lf 1785946) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 14027432081) (lf 139104664330421)) (node (lf 96217938911367) (lf 4094107701) (lf 119311441764505) (lf 3522835)) (node (lf 14563877013) (lf 106115557187741) (lf 15705358563) (lf 3473751)) (node (lf 1581215) (lf 13490512009) (lf 139104396091565) (lf 85771570872336))) (node (node (node (lf 1122313) (lf 113262583201856) (lf 1122313) (lf 1122313)) (lf 11142112669538808283150) (lf 120410819158163) (lf 136905574121656)) (node (lf 3422740499) (lf 66524816023593) (lf 12765570287955625001034) (lf 3309861)) (node (lf 50031738707979) (lf 4362592303) (lf 66528037642343) (lf 3342697)) (node (lf 1368103) (lf 120410282221707) (lf 1695919) (lf 1245208))) (node (node (node (lf 13624254603) (lf 119861129461846) (lf 13624254603) (lf 13624254603)) (lf 62125695639569) (lf 14564368595) (lf 139104597410012)) (node (lf 29139004497941) (lf 33539064487979) (lf 51133398229021) (lf 3277107)) (node (lf 1286173) (lf 106115490054320) (lf 1080992019110232232) (lf 3539313)) (node (lf 12416589993) (lf 14027432139) (lf 132507057660081) (lf 119857237147676))) (node (node (node (lf 25840603766799) (lf 131957099724906) (lf 25840603766799) (lf 25840603766799)) (lf 8855301943827363070096) (lf 12617996332616565440534) (lf 3187075)) (node (lf 118207768879239) (lf 1548349) (lf 9298154428528259072156) (lf 3178821)) (node (lf 10551816850382935736334) (lf 127008023109831) (lf 1941613) (lf 3187075)) (node (lf 129205167038635) (lf 114912858300615) (lf 2007157) (lf 133051511095326)))) (node (node (node (node (lf 1543626759) (lf 1982578) (lf 1543626759) (lf 1543626759)) (lf 12684992653) (lf 8855378520966094717072) (lf 1135043461982617780)) (node (lf 7600842271574581174410) (lf 12685058227) (lf 136903762043081) (lf 3375389)) (node (lf 17044376608779) (lf 139100906021037) (lf 57731273482311) (lf 3391835)) (node (lf 1286289) (lf 15638012041) (lf 1135039063399415980) (lf 102264245534736))) (node (node (node (lf 110510650499207) (lf 128655746220096) (lf 110510650499207) (lf 110510650499207)) (lf 1450033) (lf 133605361344659) (lf 2072701)) (node (lf 5570453523) (lf 106115288703129) (lf 12765570287405265141786) (lf 3162411)) (node (lf 102814874558603) (lf 4228243487) (lf 66528037642281) (lf 3457387)) (node (lf 96218610196615) (lf 1053962173398221003) (lf 62129722695729) (lf 119856968712216))) (node (node (node (lf 11476885643) (lf 136353804124246) (lf 11476885643) (lf 11476885643)) (lf 132503030849709) (lf 16443449557) (lf 1139544861982818492)) (node (lf 954862087519273109) (lf 11584834534455804051482) (lf 14832853205) (lf 3391803)) (node (lf 51131384569877) (lf 1745101) (lf 1630362445917470762) (lf 3473779)) (node (lf 15637881001) (lf 14832771277) (lf 1666395641519816754) (lf 136349911810076))) (node (node (node (lf 43432789794827) (lf 136355548954736) (lf 43432789794827) (lf 43432789794827)) (lf 63225878437907) (lf 118761685926086) (lf 3285391)) (node (lf 963857191877664914) (lf 68723839311931) (lf 6376054863) (lf 3342661)) (node (lf 10551960982613777367054) (lf 1035941177416278150) (lf 68726792478797) (lf 3416479)) (node (lf 837765199746654346) (lf 1712209) (lf 68727329415221) (lf 105564793733166)))) (node (node (node (node (lf 4765048839) (lf 113262180548666) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 63227623530515) (lf 13872528070710125068344)) (node (lf 10035244958226898321416) (lf 12685058197) (lf 136903762026649) (lf 3440927)) (node (lf 50029725442059) (lf 139101174472861) (lf 1612345848116297798) (lf 3539291)) (node (lf 1581209) (lf 58829174317131) (lf 1974503) (lf 119856431841296))) (node (node (node (lf 1138699) (lf 117661569302606) (lf 1138699) (lf 1138699)) (lf 35737416622097) (lf 1089990970819895442) (lf 14020102025498824900668)) (node (lf 10403111059) (lf 136902151184553) (lf 120410684874907) (lf 3391789)) (node (lf 120407194820755) (lf 96718788228421268288241712) (lf 136904835915977) (lf 3342701)) (node (lf 1384489) (lf 1053962173398212746) (lf 13577312604388730732592) (lf 136349643374616))) (node (node (node (lf 15944059559947) (lf 131956025983066) (lf 15944059559947) (lf 15944059559947)) (lf 132504104607919) (lf 16443416725) (lf 210015311609918)) (node (lf 17044108140551) (lf 103916399648923) (lf 139103053766869) (lf 3350935)) (node (lf 10478164998020038606860) (lf 56630151028807) (lf 15906726091) (lf 3309941)) (node (lf 58827026571307) (lf 15906480269) (lf 134706483716275) (lf 102265185058846))) (node (node (lf 43433863667727) (lf 133603213598867) (lf 118211594469526) (lf 3482023)) (node (lf 31337759301653) (lf 35738221912093) (lf 1810649) (lf 3408207)) (node (lf 10671546511) (lf 5436416071) (lf 13429734148749316948012) (lf 3359103)) (node (lf 3288703019) (lf 62127843418129) (lf 13724936103172250435636) (lf 131953073193006)))) (node (node (node (node (lf 11208417415) (lf 128655343566906) (lf 11208417415) (lf 11208417415)) (lf 25841409253391) (lf 120410953392339) (lf 136905641238713)) (node (lf 10035389090457605734408) (lf 35737953542169) (lf 136903761928345) (lf 3178789)) (node (lf 32437673615371) (lf 9298023808194401632412) (lf 15638257863) (lf 3359079)) (node (lf 1417385) (lf 58829979607051) (lf 1925327) (lf 136349106503696))) (node (node (node (lf 5033385995) (lf 131955220676686) (lf 5033385995) (lf 5033385995)) (lf 62126769446957) (lf 7852433491) (lf 139104664527069)) (node (lf 14161240211) (lf 1116998273120764056) (lf 120960977551514) (lf 3506479)) (node (lf 120409073868947) (lf 11806492703664571351088) (lf 132506789159081) (lf 3441009)) (node (lf 7046832169) (lf 7315497035) (lf 16175177905) (lf 102265050841116))) (node (node (node (lf 1171471) (lf 131956831289446) (lf 1171471) (lf 1171471)) (lf 132503030800529) (lf 47834326425623) (lf 8658034801)) (node (lf 10256777027746147745798) (lf 103366643826842) (lf 14832803997) (lf 3473729)) (node (lf 12684861589) (lf 118211393167559) (lf 15772442827) (lf 3408249)) (node (lf 10994520702001000833034) (lf 12322848423588720623686) (lf 134156727894194) (lf 119857371365406))) (node (node (lf 96216999387271) (lf 1482805) (lf 66526426865689) (lf 3244303)) (node (lf 10330573028832560988180) (lf 68723570745373) (lf 1859683) (lf 3539279)) (node (lf 12953313433) (lf 7047094345) (lf 139104127639757) (lf 3473791)) (node (lf 7315267629) (lf 114912858284177) (lf 139104664576213) (lf 1523770))))) (node (node (node (node (node (lf 1204363) (lf 1884262) (lf 1204363) (lf 1204363)) (lf 15906218155) (lf 16174948553) (lf 1135043461982863540)) (node (lf 113810124955783) (lf 7852204085) (lf 14564384969) (lf 3211543)) (node (lf 7969822186296669536392) (lf 139101174472891) (lf 16242229475) (lf 3490135)) (node (lf 10537345169) (lf 14564335817) (lf 132507057627309) (lf 86871082516496))) (node (node (node (lf 13745036271623) (lf 117660629778496) (lf 13745036271623) (lf 13745036271623)) (lf 11879702699) (lf 133605361377491) (lf 136905573990584)) (node (lf 5570224147) (lf 66524816023577) (lf 12765570287955625000986) (lf 3326245)) (node (lf 102815008792731) (lf 4362592287) (lf 66527500755017) (lf 3359083)) (node (lf 56628003282983) (lf 129207314800843) (lf 1080992568866095278) (lf 102264782405656))) (node (node (node (lf 10403045515) (lf 126458199326806) (lf 10403045515) (lf 10403045515)) (lf 62126769446929) (lf 14832804051) (lf 139104597409980)) (node (lf 46731190542357) (lf 33539064487963) (lf 68725718605853) (lf 3309875)) (node (lf 33537051025421) (lf 178126521466952) (lf 1925227) (lf 3359091)) (node (lf 11879653513) (lf 14832738507) (lf 1085497268139327664) (lf 126454307012636))) (node (node (node (lf 43432789811215) (lf 136355146301546) (lf 43432789811215) (lf 43432789811215)) (lf 1466419) (lf 119311441748167) (lf 3195139)) (node (lf 118208171532435) (lf 35738222026805) (lf 6376087639) (lf 3227973)) (node (lf 10551960965571011592206) (lf 118211393151111) (lf 68727060930667) (lf 3219847)) (node (lf 102816082649227) (lf 14027448523) (lf 68727597867123) (lf 136350046027806)))) (node (node (node (node (lf 4764852231) (lf 2031736) (lf 4764852231) (lf 4764852231)) (lf 15906349229) (lf 1728595) (lf 2039929)) (node (lf 7600842271574581174406) (lf 16443154611) (lf 119311441666201) (lf 3522845)) (node (lf 32437673631771) (lf 139100906021021) (lf 57731273482279) (lf 3440987)) (node (lf 1581213) (lf 8560262142083443769480) (lf 1080994218401956012) (lf 105562780467216))) (node (node (node (lf 756688309946753158) (lf 131954281152576) (lf 756688309946753158) (lf 756688309946753158)) (lf 35737416622125) (lf 1089990970954121427) (lf 68727329235005)) (node (lf 82814444134824463330082835) (lf 136902151184565) (lf 121510733439179) (lf 3244331)) (node (lf 120407060603019) (lf 1581121) (lf 13282196222757367775272) (lf 3539307)) (node (lf 95668787273862) (lf 981897982156300426) (lf 70926084153425) (lf 126454038577176))) (node (node (node (lf 13624369291) (lf 138552827412566) (lf 13624369291) (lf 13624369291)) (lf 106114751783081) (lf 14564368533) (lf 1056863)) (node (lf 1237015) (lf 11584834534455803985946) (lf 14832853197) (lf 3506491)) (node (lf 51131384569869) (lf 14228750536) (lf 1630362445917274154) (lf 3506547)) (node (lf 15637749897) (lf 15906513101) (lf 1666395641519685682) (lf 138548935098396))) (node (node (node (lf 43433863536651) (lf 138554572243056) (lf 43433863536651) (lf 43433863536651)) (lf 1378133375302656018) (lf 972895731106496662) (lf 3293443)) (node (lf 963853893275631750) (lf 68723570860061) (lf 6376054815) (lf 3244363)) (node (lf 86441664369572064459407374) (lf 1035945575462789254) (lf 68726792478765) (lf 3441021)) (node (lf 1053944579064430763) (lf 62127843434573) (lf 68727597867093) (lf 113261375242286)))) (node (node (node (node (lf 13355786375) (lf 117660227125306) (lf 13355786375) (lf 13355786375)) (lf 26941189349415) (lf 63228026216531) (lf 13872496542763149099064)) (node (lf 10035389073414974177288) (lf 16443220149) (lf 16711885001) (lf 3473695)) (node (lf 50031738724379) (lf 139100905906333) (lf 1612345848116297766) (lf 3318163)) (node (lf 1581201) (lf 58829979639883) (lf 1974479) (lf 126453501706256))) (node (node (node (lf 2885804043) (lf 119860592590926) (lf 2885804043) (lf 2885804043)) (lf 62126769446959) (lf 1089990970954113170) (lf 14020102025498824769596)) (node (lf 12013723795) (lf 136902151184537) (lf 120960977617098) (lf 3359023)) (node (lf 102815008776331) (lf 11806492703664705601592) (lf 136904835915945) (lf 3285391)) (node (lf 3288670247) (lf 1679437) (lf 13577380161132188794928) (lf 138548666662936))) (node (node (node (lf 24740957921293) (lf 136354072559706) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607917) (lf 9003002018649834406036) (lf 8658067577)) (node (lf 47830836387863) (lf 103916399583387) (lf 139103053766861) (lf 3375425)) (node (lf 10537361549) (lf 56630687948871) (lf 15906726059) (lf 3342709)) (node (lf 58827831877675) (lf 8707854109071898132620) (lf 134706483585203) (lf 105563719991326))) (node (node (lf 81605370723237347941498886) (lf 102266662445202) (lf 1777753) (lf 3514795)) (node (lf 31337759301641) (lf 68723839311917) (lf 1810641) (lf 3440975)) (node (lf 87421510402190) (lf 5973286983) (lf 13429788191944845393964) (lf 3383707)) (node (lf 4094009387) (lf 14027448525) (lf 139104933028083) (lf 133052584837166)))) (node (node (node (node (lf 13355901063) (lf 131953878499386) (lf 13355901063) (lf 13355901063)) (lf 11142112670088899674150) (lf 133605092925651) (lf 136905641107641)) (node (lf 7674638247921714299016) (lf 66524816023605) (lf 9150562459341049888920) (lf 3195173)) (node (lf 50029859659787) (lf 9298010295745849426076) (lf 15504007367) (lf 3424615)) (node (lf 1482921) (lf 12175256455500821782538) (lf 1925295) (lf 138548129792016))) (node (node (node (lf 5033517067) (lf 133054732320846) (lf 5033517067) (lf 5033517067)) (lf 62125695672337) (lf 6241853525) (lf 139104664527037)) (node (lf 14161436819) (lf 1116994424494424216) (lf 120410617757850) (lf 3522863)) (node (lf 120409073868939) (lf 106115557171377) (lf 136904835670185) (lf 3457393)) (node (lf 7046897705) (lf 6241787981) (lf 16175145169) (lf 105563585773596))) (node (node (node (lf 17043571204107) (lf 133056342933606) (lf 17043571204107) (lf 17043571204107)) (lf 132504104607889) (lf 12617996333166656897094) (lf 8658034753)) (node (lf 118207768879251) (lf 103366643761306) (lf 16980353229) (lf 3506497)) (node (lf 14832607389) (lf 113812943986823) (lf 15772442795) (lf 3424633)) (node (lf 10994736874783114616842) (lf 12322848423588720623630) (lf 134156727763122) (lf 126454441230366))) (node (node (lf 113809185431687) (lf 3825639475) (lf 66526426767385) (lf 3375377)) (node (lf 10330573028832560988168) (lf 95507501207548606221221916) (lf 63229100089443) (lf 3359063)) (node (lf 1302681) (lf 14027399367) (lf 139104127639725) (lf 3506559)) (node (lf 7315365933) (lf 16174948559) (lf 139104664576181) (lf 1572928))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fb243ac42708d9 0x1e3a43bc239048e 0x1e2643b8789046e 0x1e7243bc387069d) (w 0x1941104879848e 0x1c763bb871c90f7 0x1b5c348c7770d21 0x203c292880690fb)) (q (w 0x22063bb86d690ff 0x1b82441c87d0671 0x19dc36f46e18cf2 0x1d7a36fc6990676) (w 0x221e36d88858ec2 0x1d7e3af87610e79 0xd3a444c2470675 0xc943f5448f891e))) (q (q (w 0x223629286109117 0x1952447c0190011 0x1dd2448c67b0eea 0x1ddc36548938eee) (w 0x1c8633a87208d97 0x224c3ad48958a32 0x225e44686551127 0x12da35bc8810d6d)) (q (w 0x1ddc39c43a7874e 0xd3a44dc7751133 0x1a6a1fcc3f907fa 0x1d6439943fd8cf2) (w 0x15de0cd85770d42 0xcea44ec1d305bd 0x1dfc32a489f846e 0x195433c87808eff)))) (q (q (q (w 0x1d0434b469b8d36 0xbac3e548a18d76 0xcdc17587c49147 0x229e0728472914b) (w 0x5aa454c3230ff9 0x76411048ab8242 0x22be13a8008915b 0x9c434e87650d85)) (q (w 0xbb419a42718336 0x1b0e149860c866b 0x22c61bf838708e5 0x9da459c8a102d5) (w 0x81c32348b58516 0x1b2c36b48b7840a 0x19b4351819a9173 0x19b437483468d47))) (q (q (w 0x20cc18288228cdb 0xab615681a28dd3 0x1ba418a830f1025 0x22ee0f380088dd3) (w 0xce245ec5390c45 0x1d0437c48bf8646 0x1bee38c86fa8df3 0xc440d148c18d7a)) (q (w 0x1dac3b686d89187 0x1c2a463c339118b 0x19dc36748c98eee 0x232e3b686cc8d9f) (w 0x1b3c38948cd8d26 0x233e46487688d9f 0x1a9c1a386730dd9 0x234e1fd834e91a3))))) (q (q (q (q (w 0x1dec32a48d5899e 0x137c26d834e8ef7 0xab615982ac91af 0xace26b83a10979) (w 0x2112242c485091d 0x1aea247c4e909da 0x1b7411186bb8cea 0x236e041800891b3)) (q (w 0x20d246ec3f7069d 0x1f6a46fc7d909de 0x237e46f84f109da 0x200c470c4e71009) (w 0x2396443861491c7 0x1a54381c7610e05 0x1bfa474c46311cf 0x239c23246ff8eee))) (q (q (w 0x1afe33c86be91d7 0xd3a476c7030ded 0x1db43b548ef89ae 0x19de33b869891e3) (w 0x2234cc24b0345 0x23a40b348f3826e 0x23de372834691eb 0x19ce0cd86730d4d)) (q (w 0x189a353c3a90979 0x93c34c48f98bee 0xd1410182da8d33 0x1a7c0cd48fb8606) (w 0x23f618382dc8d3f 0x23fe16e804d05b5 0x240609b81330011 0x5da481c13b02ed)))) (q (q (q (w 0x1772482c1370102 0x236419c49078bee 0x24263bb86f291b3 0x1c04485c76d0e19) (w 0x196c32b8830921b 0x1f5c32f87e6921f 0xd3c20184fa9223 0x244e300853911ae)) (q (w 0x188a48ac6270c52 0x198441849178bee 0x1be434b49198cba 0x5b248ec3e11237) (w 0x1d8437b491f91d2 0x248e1d484b69243 0x249617682eb0f9d 0x195419c88810ee9))) (q (q (w 0x1f1a493c2f90eeb 0x21a2494c81b05d6 0x1f42495c7c905f2 0x1fb23e8c7d7064a) (w 0x1f463e88327065a 0x1b7e19386df02d9 0x5b23f6c4ff0fc1 0x24b619682231142)) (q (w 0x206c3ef810f0f8d 0x24c634d816c925f 0x1c9a499c6750e7d 0x24d63ad87278eee) (w 0x24de17781d9059d 0xaf6160819f0579 0xb060ce81a1057d 0x9ea49cc2350675)))))) (q (q (q (q (q (w 0x24ee16d82df0176 0x1d1a3a5c7610e95 0xf1c1d847478eee 0x2243bbc4bb097e) (w 0x24f60e282608113 0xcda49fc1c10361 0x10741a74941918a 0x251613382da9287)) (q (w 0x186246dc08711b5 0xa4416e49478eb6 0x8140f849498516 0x198a4a5c2dd05c6) (w 0x434e894d8eca 0x7540ed894f8336 0x254e2f4861492a3 0x8923a4c76d0e91))) (q (q (w 0x1adc19c495583b2 0x8d417689578442 0x24acc6530c9e 0x3ba331c6650cc6) (w 0x1cea332c003000e 0x179c2e7495b91e2 0x257e3b686b892bb 0x22e416746cd8d9a)) (q (w 0x1fe24b0c3371173 0x12ea4b1c82103b2 0xb9444e49658276 0x259e05a8008913b) (w 0x186233cc6790da1 0x226437946d18a4a 0x1cfc33a86dc8de7 0x192239fc33b0ceb)))) (q (q (q (w 0x191244cc5e505ca 0x21400449698af6 0x23be26a88ee92d7 0xb7a4b6c44d0c11) (w 0x4f425d496f8962 0x25ce3a0872c92e3 0x25d632582970c89 0x192c32282970c11)) (q (w 0x25e60ec854e92ef 0x9da4bdc76d0e51 0xa3c13d497d851a 0x17162e2858e92ff) (w 0x260617285650c95 0x1ca24c1c6790595 0x4ec171472992be 0x2616228864a92bf))) (q (q (w 0x13ea46ac4cd11a9 0x193c444498787fe 0xc1c32448898ca6 0x1fd411a879a9313) (w 0x263610a82371317 0x1b424c5c7891315 0x159c31c498f8c9e 0xd74240834e9323)) (q (w 0x11ca4c9c47508e2 0x12fa4cac48706ba 0x159c2db4997884e 0x266e3b0871e9333) (w 0x13ea4cec4cf069d 0x1efa4cfc481099a 0x8423a49a185de 0x112c1a749a3803a))))) (q (q (q (q (w 0x269e05a8470934b 0xd3a132c1a104c9 0x26ae24089a9890e 0xd3a4d6c36708e9) (w 0x13ec23983c506fe 0x26c624b834e935f 0xb7c4d9c28d04f5 0x141a4dbc2e3136b)) (q (w 0xd3a4dcc5630b36 0xa4c30549bb888e 0x26724dec6230c52 0x11ec30a49bf899a) (w 0x20ac27f882c9383 0x27161f2846c9387 0x188a4e3c1c50575 0xaea4e4c5230bca))) (q (q (w 0x7342a249cb8516 0x153a4e6c6230c4e 0x83c2c749cf92e6 0x274e32289d18c92) (w 0x11b246ec3fb11b9 0x13a440243e987d2 0x1da431c49d59002 0x2534372467b8cf6)) (q (w 0x9c372c3470002 0x3fc06380c30052 0x167c282402781fa 0xa5c30640c78b46) (w 0x177207fc64101fb 0x101c1a7494d818e 0x20dc273883493af 0x10241a7448f891e)))) (q (q (q (w 0x200427688028813 0x276e18182de93b3 0x1912468c8d10335 0x111425b49dd889a) (w 0x20ec276884893bf 0x1e4c276879093c3 0x212c276883c8f27 0x1e4411a87ee9097)) (q (w 0x18e23f7c98b0b2e 0x278e3278567098e 0x12fc4cb80b901dd 0x279e213847093cb) (w 0x135c4f4c3a30979 0x121624288a693d7 0x12ec453c4510bb5 0x134432449ed8846))) (q (q (w 0x188c0e6862693df 0x27ce032878a93e3 0xf1c25d49f58fd6 0xb540a049f7897e) (w 0x35c0b449f98176 0x1db434949fb89de 0x1954449861493fb 0x1de24ffc5e71127)) (q (w 0x19542528a019216 0xe4c1cc86e49407 0xe6624484708727 0xec2502c20f0c89) (w 0x281e25d84b7009e 0x282632d82f9066d 0x282e14785d70c11 0x239632f88e5066d))))))) (q (q (q (q (q (q (w 0x19ee252867b0e15 0x5a2506c5670a95 0x1c32507c1210656 0x124c1a7470d93fa) (w 0x12444d849fd8932 0x275e20189d69363 0x28461cb81110951 0x1cb639687410e21)) (q (w 0x284e1cb8551094a 0x2856147829705b5 0x285e195810f02d1 0x28661a7841d075d) (w 0x1c4c2e587190e9d 0x14b412185b29437 0x1184473816c943b 0x23a6474816891cf))) (q (q (w 0x1de250fc7790ca9 0x1dae32a876b0eda 0x1bb41a347798c66 0x28863b486348ddb) (w 0x1c1a511c5c30c45 0x19e43c047078e32 0x289e32a82d1144b 0x28a6236801f08e1)) (q (w 0x11b2515c02b013d 0x11b2516ca2906da 0x12244e64a2f88ee 0x28ce24484fa9463) (w 0x28d61e883cf09f5 0x195251bc4491399 0x149428a489b9136 0x1b9e37383469473)))) (q (q (q (w 0x28ee2d8895b0c65 0x188a51ec2d304ed 0x11243114a3f8a66 0x290e2fb86449483) (w 0x1512522c12105a1 0x133c25b4a478392 0x70c2a24a498746 0x292e2f286368387)) (q (w 0xd1a526c1210951 0xa3c30643478dd6 0x17ca375c5db0bc6 0x12245164a4f8eaa) (w 0x1064208839294a3 0x104638c87128727 0x195220cc13f097d 0x22043854713944a))) (q (q (w 0x1c662408a2c8e17 0x1c7a389c7130599 0x136c322471f9242 0x248612b81a29103) (w 0x280632a8a01094d 0xf72512c8d70c89 0x2dc0044a5386ae 0xd961b2846c94ab)) (q (w 0x5aa52bc06702d5 0xeba48ec067123a 0xcbc4c54a59809e 0x3fe22880fe9317) (w 0x283a446c65d1119 0xcbc3f74a0f89d6 0xcd619183348fdf 0x247252dc2a70ffd))))) (q (q (q (q (w 0x196c493491d89e2 0x19be3378000924f 0x2338c6710001 0x19a400046678cce) (w 0x633580008cd3 0x66a057c685015d 0x1a840cd466b8d3a 0x66e352819a8d0b)) (q (w 0x1952100c6b50401 0x1df432a469d8f02 0x8063b682008cab 0x1a02344c7610d11) (w 0x1b8c34146818e82 0x1a2e371868a8d07 0x2ba347c6e30d1d 0x1d9435440af8dc6))) (q (q (w 0x1a963b286ac8d43 0x1a7a333c7670ccd 0x1d64334469f8ece 0x1a163ac86848cd3) (w 0x2354c7590dcd 0x1c5c33740018e6e 0xd1e38b83468cdf 0x19c2356c6d50d65)) (q (w 0x112450546718daa 0x17161e785c48d67 0x24da19ac65b0669 0xf1c27d43298652) (w 0x1b561cb8a528d6b 0xcda371c90b0de9 0x1c5e15386e785d6 0x23421bdc37b11a1)))) (q (q (q (w 0x50a39bc5270a52 0x252a3a0c2dd009a 0x1b5a3acc007017a 0x1fbc19c47619122) (w 0x1d9e44d85b68ecb 0x5aa3b6c6750b6d 0x96c0d1477d8e1a 0x24de1d284bc8f03)) (q (w 0x1e02505c17f093d 0x23b41f14a5384ae 0x229e22388a694bb 0x297e2ee84490bc5) (w 0x5aa530c5850345 0x298e1f1891b9236 0x2202532c90d0959 0x233c25449d193a2))) (q (q (w 0x29a62fc8a3e94cf 0x29ae296852b11a1 0x10c2536c4c71421 0x2fc2184a6f8172) (w 0x1db63b6833894e3 0x1862539c95b0c69 0x177a53ac33b110e 0x246c1ef4a77881e)) (q (w 0x27ea48dc06707e6 0xc1c3254a798222 0x1d9e2b3876694f7 0x29f6084840f0975) (w 0x29a253fc3c5096d 0x19dc0b44a698922 0x1b8c2524a818efe 0x2a0e37083368dc7)))))) (q (q (q (q (q (w 0x18da542c8cf094d 0x10443a14a87918a 0x2a262d88743894a 0x19ee2b383970cf5) (w 0x2a2e15782b50345 0x18da546c761066d 0x1be41f14a85950a 0x1dcc370833c951f)) (q (w 0x2a4e18786489523 0x11ca54ac52d11a1 0x17942e54a97819e 0x11ec06b88e69533) (w 0x2a6e338872491cf 0x1c1254ec7490b95 0x13fc22f854b12e6 0x2a7e20b839706ae))) (q (q (w 0x13fc44689351419 0x19c47a49358bce 0x28a44b348f586ae 0xbac5464aa188e2) (w 0x15cc2b888d0951b 0x2a9644d85b09547 0x281c520c5bf1481 0x2aa614881a2954f)) (q (w 0x12f2555c60113a5 0x1912556c3910212 0x103c2384aaf8c02 0x2ace33a85b89563) (w 0x231c4f14ab58676 0xce255bc65305f2 0x2d40754ab39566 0x44426384a69573)))) (q (q (q (w 0x2af63a5870e9577 0x11d250dca1b0949 0xe5c2524abf8036 0x280e1cb8a029583) (w 0x1bf2561c0e308e1 0x19cc39a4ac58dc2 0x25dc22589dc958f 0x2b262b3863293bb)) (q (w 0x2b2e1a8840f08d9 0x11cc23680b90869 0x15d63998574959b 0x2b3e2fe841f0bb5) (w 0xf72568c5ff0bb9 0xec2569c3bf0776 0x2e40044ad58792 0xf0c1dd854a95af))) (q (q (w 0x1c9633987248777 0x2b2256cc36108d9 0x4bc4cb4adb8bce 0x4fc1d584bc95bb) (w 0x2b8614781a295bf 0xb7a571c28f04ed 0x175c16e4ae5860e 0x1a840d54ae78c92)) (q (w 0x2bae1b4847295d3 0x19aa576c363069d 0x1b5c19d4ae995d2 0x4b609682de95df) (w 0x2bc625e80bd0865 0xd3426783a31492 0x90c152833495e7 0xbb43b088be866b))))) (q (q (q (q (w 0x2bde1ab845e95eb 0x10cc3acc0bf0eb1 0x2bee1ab846295f3 0x2bf618181e505bd) (w 0x2bfe1a5837f1599 0x2c061a583611599 0x12f2581c3910979 0x1c05e8b058762)) (q (w 0x68a583ca070866 0x226419b4b09861a 0x3a400448999126 0x2c261848b089617) (w 0x1abe34286af03bd 0x1912575c0e915d5 0x2fc13d4b0d8b06 0x1234241834e961f))) (q (q (w 0x7b602681ec8907 0x125624e8495069d 0x21da24ec4511379 0x26f243bc44b079a) (w 0x12da588c34b0a72 0xae40d14af195e2 0x2c5615b86289627 0x22fa58bc2ed066d)) (q (w 0x7040d74b1985da 0x6be2398521003a 0x18a258dc26d129d 0x192258ec361035e) (w 0x158a58fc6030612 0x27ac2be864b05ae 0x18fc49d49eb8746 0xe244de4b218aae)))) (q (q (q (w 0x1a940ee4b238696 0x1d2c2e546a58cd6 0xa5c3054b258ef6 0xc5e18b864a964f) (w 0x28ca130c20304c1 0x182a594c3c5078e 0x2bda595c545033e 0x250431b4af7882e)) (q (w 0x2cb621685e29283 0x12da597c5950a09 0x290a598c3d10792 0x2cc42414b3389ae) (w 0xf341a74b35884e 0x17ec13985de966f 0x2cee39085149673 0x2cce2418b351665))) (q (q (w 0x290a59ac5850c8d 0x177259ec34f0b06 0xd12538c5db14e2 0x11141d34b3f8606) (w 0x2d0e1d08af09683 0x926124869f0d81 0x1b061a586011399 0x225a2c449069d)) (q (w 0x17d203fc07f00f6 0x2d1e2e585d10506 0xd3a5a4c57f0c8d 0xd345a14aab9556) (w 0x2d2e1c486229687 0x2abe4778aaf069d 0x2d361a7857d12ed 0x2d3e1a5835d1599)))))))) (q (q (q (q (q (q (q (w 0x18da5a0c44b1681 0xc4c4614b518bce 0x8f412186729187 0x4f409f800896a7) (w 0x293e1a38a4e96ab 0x26925abc5fb0345 0x2ac42534b59878e 0xa242208a4e9563)) (q (w 0x293e2fc85da8883 0x110631c84410c65 0xb8a5adc42b08e1 0x1c340b74b5d84ea) (w 0x26ee1e389ba96bf 0x12ea5b0c6c504dd 0x111421a4b63884a 0xd342c1897696cb))) (q (q (w 0x2da6215827696cf 0x11825b5c34d0b1d 0x105c22f4b6d882e 0x2dc629285b896df) (w 0x11b25b9c5e711c9 0xb725bac35d0856 0x24342324b77915e 0x1b3c1674b79894a)) (q (w 0x12242678af08d9f 0xd742364b7b9362 0x235c5a64b7d884e 0x2dfe3018626969b) (w 0x2a2c0d186030c49 0x1b525c0c25704b6 0x1922371c3970dc6 0x17fc3234b838bfe)))) (q (q (q (w 0x1df63be8a6c970b 0x26c25c3c679059d 0xad43144b8987ee 0x2e3610586469717) (w 0x182a5c7c3010345 0x2a8a5c8c625089a 0x45c2534aa386e6 0x2e562ea85629727)) (q (w 0x203256bc01d15ad 0x109c4064b978bb6 0x2e6e2ef880c9733 0x203a5cec5671011) (w 0x7a41714b9f854e 0x2e8e123880a9743 0x201a5d2c2f91021 0x7ac1714ba7931e))) (q (q (w 0x19d633a89989753 0xcda5d5c3971009 0x18da5d6c29f05e6 0x2ebe1798337050e) (w 0x22e617688b91631 0xd3a5d8c1e90fd5 0xcda5d9c4e109ba 0x66a5dac2e7053a)) (q (w 0x12fa5dbc22f0462 0xa341714bb98276 0x136c3254bbb85be 0x137c5d287ba977b) (w 0x11142ed4bbf89c2 0x11142184bc1889a 0x2f165e0880c9787 0x1e2a5e3c28d0c91))))) (q (q (q (q (w 0x112c4ce4bc9848e 0x12f405e84b6933b 0x247e06b891e9797 0x251a537c44514dd) (w 0x297457b4bcd8dfe 0x299457b4a5d86ae 0x9cc16d4a65882e 0x2f4613a82dc979f)) (q (w 0x29d611b852514e9 0x2cb600488af1659 0x2f4e13985fb0bb9 0xb6a5c7c303171d) (w 0x1e2a5eac2df0176 0x20025ebc80b07e6 0x13ac0b54bd98b42 0x23bc25d4bdb8222))) (q (q (w 0x127624e862297bb 0x2cae4de8b2b1399 0x11ca5efc27b05b9 0x153256bc46d15ae) (w 0x25cc2d98517042e 0x2f8632789330e42 0x12ea5f1c6bf0441 0x5da225c34f0896)) (q (w 0xc825f2c0e7026a 0x2fa61048be7851a 0x12fc25e8447166d 0x178c57185da966f) (w 0x11c41c0836c95c7 0x109c2f14beb88ea 0x176c14785e297db 0x7dc4a74bef884e)))) (q (q (q (w 0x2fbc13b85e297e3 0x79c4db4bf3884e 0x112e4fb844a97eb 0x19d612386751631) (w 0x153a5fbc2eb117d 0xd3a394c2210e52 0x69c4a74bf986c2 0x231c4c84bfb8352)) (q (w 0x13fc2e548c785f2 0x2ffe0ec880897fb 0x16ca600c2390f19 0x189c29185e514e6) (w 0x1d242e74a738c52 0x301635f821e9807 0x2cfa603c5a1100d 0x165c4054c0984ae))) (q (q (w 0xe2c1c184729817 0x303e28f8504981b 0x27c414883410575 0x19045934c118c4e) (w 0x12f41e88562964f 0x1acc3234c138746 0x305616f82dd0aae 0x256260bcc0d0a81)) (q (w 0xbb419c495983b2 0x25644374c19846a 0x207c3cd87f510ca 0x4d405c817692b3) (w 0x4a426c84bc9837 0x136622384328253 0x80260ec5890c95 0xbd40ea80570ad6)))))) (q (q (q (q (q (w 0x307e2b386348403 0x11ec19d8887131d 0x3086329864f054e 0x15602a8057129d) (w 0xf1c1468a3d0ac5 0x15e2be86450c8e 0x191c25782d30ac5 0x190c4b74a3d8c8a)) (q (w 0x192416a84bc8c87 0x28f42aa85570c86 0xe2c5388625116a 0x2fc02b834f0906) (w 0x2f042fb85dd0bb6 0x15fc186864680af 0x27c445a828b0346 0x176c05f80570c4e))) (q (q (w 0x247202bc5f70bba 0x1d43c3455587e6 0x1943c8464380d2 0x29c2321c6430fb2) (w 0x122446f496f8912 0x308e1ab83e0947b 0x29c4612c4cf0979 0x2f041c5834f0912)) (q (w 0x3b41b58022984f 0x16e2614c49b0912 0x222c3ff4c2b87e6 0xb642b08c269117) (w 0xe2c2a2819f04ee 0x309e2ee85db017e 0x24c2616c32d0fa5 0x304c4b74c2f80ea)))) (q (q (q (w 0x304e5e0838b069e 0x247a618cbc112dd 0x1f4c40387a506ae 0x30a402e88011006) (w 0x243e8849b1853 0x12c456f813b11be 0x9dc23b8c31084e 0x17742ed80bf033e)) (q (w 0x73c0e1859d0b3e 0x9dc60982d5068a 0x7242ee80bf033e 0xe2c61386210a8a) (w 0x27a44d841c38bb6 0x28f4538813b133a 0x2f042ce84970912 0x28f61d18c2493d3))) (q (q (w 0x16040d181cb1851 0x4ec0048563185a 0xe8c51e8adf05b2 0x24fc3f589b1133a) (w 0x125c2ce849b0b3e 0x22d44f4828b08ee 0x177405f81c30c4a 0x2f044b785db084e)) (q (w 0x1f6408787c08387 0x43c3e54581902a 0x70a4b7c81f0fc6 0x1faa0e1c5930b36) (w 0x56c27249e9985a 0x83c16f8c1389f6 0x13945194c25916a 0x15c61282130616))))) (q (q (q (q (w 0x109c1c4834b0692 0x7942c9859b139a 0x189c14581a3116a 0x17742ed80bf13e2) (w 0xb7a185c1c30c46 0x82c104856314b2 0x1141d74a5983ca 0x296418582110ac6)) (q (w 0x27341a4859d084e 0x22d40f285930b36 0x27c4313828b0346 0x70c2ee85db017e) (w 0x84625784fa808b 0x83c16f84b109f5 0x11453882110ac6 0x166c4e6834b0712))) (q (q (w 0xa2c0d181e50b26 0x189c4f88623116a 0x17742ed80bf0386 0x70e4c1869c808b) (w 0xc2e41280750fad 0x7741d7c66f0d61 0x8ac2d181b28d63 0x260e2d28a068367)) (q (w 0x29663e9832b0ff9 0x1ffc612c3270fa5 0x12c42238434984f 0x30c637983de9853) (w 0xbe42638a911321 0x191c22886089523 0x299c4c84c338c96 0x299e3298651072e)))) (q (q (q (w 0x309a61ac1e10345 0x6543ff4c37832a 0x25ae040896a9873 0xa4416d4c3b9116) (w 0x30fe186893a987b 0x1822620c4470861 0x16642c74985930a 0x192432381f107a2)) (q (w 0x16640f84c43916e 0x114432582070b1e 0x2022622cc43069a 0x5fc61b4c478b3e) (w 0x30f61458c3c986f 0x8aa624c5a51001 0x181a625c1c50382 0x245c2724607930a))) (q (q (w 0x22a43ff49859466 0x16945f548a9830a 0x1c6c2804c4d8b46 0xe5c1ee45018ce6) (w 0x313e1cb83de8e37 0x1e2a628c42b17d5 0x2140bb4c538306 0x2245f24c5581d2)) (q (w 0x4ec62a80090852 0x5da044c1e903ce 0x315400480e70452 0x1c425f2c8a903ce) (w 0x2a3e2528351151e 0xfcc38886f907b9 0xd441cb880b095a 0x11cc4008599081e))))))) (q (q (q (q (q (q (w 0x201424485a508e2 0x30dc32982bd1012 0x22a404481e918a6 0x6145f281710212) (w 0x312c61e82ba8113 0x30dc454808912d6 0xd045ea496b830a 0x2f964b588a90112)) (q (w 0x39c23884890579 0x2f9661b8be512d6 0x2f9462bc0bf05c5 0x22a4044896b0266) (w 0x1086210834e8113 0x222a4b5c13b05bd 0x29540bb40898112 0x2954045817697cb))) (q (q (w 0x316e29085a698b3 0x2225efc94917bd 0x16f43234089830a 0x2cbe2c98b2e98bb) (w 0x28b262fc5931015 0x191a630c46d0a3e 0xd5c4004c638bee 0x166c1ab880698cb)) (q (w 0x31a60c2888a98cf 0x1e2a635c59b100d 0x16842824c6d80d2 0x31c61e8858e98df) (w 0x31ce324864703d2 0x29da63ac5e31019 0x13fc4064a778bca 0xd241a584e498ef)))) (q (q (q (w 0x31ee13a880c98f3 0x31c63238c710c91 0x3aa63ec5991015 0x8aa63fc4711452) (w 0x320612881ad00fa 0x68a202c4050811 0xefc1bd4409840e 0x16c40fd81bb050a)) (q (w 0x19642d986350c66 0xdee29285b283f7 0x9740d143bf846e 0x117c47683dc84bb) (w 0x9fc052826e91db 0x321618383449907 0x502643c8d70c95 0xc243234c89809e))) (q (q (w 0xad46424c8b8c06 0x323e4eb84fa991b 0x12a2648c8d70c91 0x4c425d4c93872e) (w 0x2b34002836c992b 0x159c5524c97886a 0x120c5e14aa58cb2 0x326e0ec854c9933)) (q (w 0x9da64ec3ab0011 0x140c02b4c9f817e 0x328629a834e8a07 0x8b44f4889b0b65) (w 0x402651c3450b46 0x19cc14d86ed0052 0xa61168245068a 0x27c0c5804300b5))))) (q (q (q (q (w 0xc72021c349070a 0x1952080c31b0342 0x2de20c5c4ff112a 0x11ec3d2431b882e) (w 0x103244ac80f063b 0x13ec5bcc34b069a 0xd3a652c49d137a 0x12c4267846d0706)) (q (w 0x28b24cfc4fb133e 0xd12653c46d0706 0x18a2654c24b0626 0x88a655c46d0706) (w 0x79c52a45118a22 0x285252ac2dd05be 0x12244014cad83d2 0x32c603a8800995f))) (q (q (w 0x2672659cc6d1001 0x27544018cb5890e 0x171265bc3d909da 0x11a453745c58416) (w 0x2c9e2288b2694df 0x2c62614c0bd1851 0x13ac5264b198cb6 0x266632c8998949b)) (q (w 0x26425a8c65716a1 0x139c5b649918cb2 0x28462748a1096db 0x2aea36ac4e90da9) (w 0x13c452b4abb89d6 0x29b62748a6c94af 0x22aa57fc38715fd 0x13a457b48ab89d6)))) (q (q (q (w 0x2eb632b8bac95ef 0xefa5dac3231769 0x123465543bf8cba 0x22e619188b89957) (w 0x19d260cc3251831 0x167c4c146758cc2 0x225e32e88969307 0x284a4ffc65713fd)) (q (w 0x196451d4a1389d2 0x246e278891a9477 0x239a55bc659156d 0x196c4a048e789de) (w 0x29962748a649283 0x255a5d7c65b175d 0xc8c57a4957864a 0x247e277891e8647))) (q (q (w 0x23b2548c6611521 0x13b447a48ed89da 0x2bd62488b7a91eb 0x29ca53ac32514e9) (w 0xc0474a738cb2 0x14078408d811a 0x30ec613408f81da 0x3c619588aa81db)) (q (w 0x2d3a195c4e716dd 0x197456d48ab891a 0x27ae26b89ea95b7 0x306245cc65b1171) (w 0x1c5fa4b6f8cb6 0x280e2748a0296f7 0x1b8a52ec4ed14b9 0x196c19146e389da)))))) (q (q (q (q (q (w 0x2a461238a908647 0x2a7a18dc4e70635 0x198453a4a9f89da 0x2616244898494eb) (w 0x163a5fac2eb0ee9 0x2bec4004c19840e 0x2bee2d185a5100e 0x1de334867d00ed)) (q (w 0x2cfa33ec2930689 0x12cc1d94c3b8582 0x6455f4cb9809e 0x32ee17c8940957f) (w 0xd5c65ec5a3100d 0x33062d187ea997f 0x2962661c59f0fd5 0x331616188a99152))) (q (q (w 0xd12663c4ff0a2d 0x9545eb4cc98582 0xd5c431425384a6 0x2f342314ccb9086) (w 0x194c32883570a4a 0xfcc0cb8786979b 0x1a7c36482aa999b 0x111c20684fa8557)) (q (w 0x19ba364c34b069a 0x1aac0d54ccf8072 0x14be392852e99a3 0x1922065c4550195) (w 0xe5c25644558632 0x334e1cb85508e4b 0x335655d88cf0c6d 0x234266bc0b505b9)))) (q (q (q (w 0x134453d4cd98552 0x3376396855099b7 0x2cd266fc4f90b8d 0x192a303c5850c0e) (w 0x16644f44b3589a2 0x184c23f8a9499c3 0xa254ac6510c2a 0x59c04b809901f2)) (q (w 0xa632983f300ce 0x29aa04bc4e11355 0x16cc26484cb05f6 0x29ae32886330c6a) (w 0x66a671c5251855 0x92c59f4ce585fa 0x182e224860a967f 0x21ae43785e710d5))) (q (q (w 0xbfa673c1f70d49 0x331453586850da6 0x14b43a387690c6a 0x19443a689330b66) (w 0x1b4e0c787ba85ff 0x2bea535cc2705fa 0x1b4c6134afb81ae 0x33ae0148c4899d3)) (q (w 0x1a2c3e9878b0f4a 0x153c39783fd0d06 0xb7c25e81d30722 0x65c670880b13d2) (w 0x1cbe52c8c27032a 0x2a2a676c5230c55 0xf241e586c30426 0x12d41d885db069a))))) (q (q (q (q (w 0xd5c47581668427 0x103c213880301ae 0x9ec0338213096e 0x31c61e88071002) (w 0x194c1a285a30b4a 0x84e16d813d027e 0x203c2d98af519d9 0x173c3a682ff1266)) (q (w 0x203432884b7081e 0x200427f8c0685ff 0x1a2c4b98029141a 0x1d443a683fd0d06) (w 0x173427f8cbc8053 0x203417f83910052 0xd0c34c8273051e 0xb6c1338213045a))) (q (q (w 0x1e2c404832f0c5a 0xa60ca87a5032e 0x84e1d089b109f5 0xff4341868b19d5) (w 0x2a2c4078a950ec6 0x78411383450536 0x1f4c3c587a50052 0x338440589e90e5e)) (q (w 0x130417d8a6b05ca 0x53c0a684c90996 0x65c318862f0296 0x131c4028c27032a) (w 0x167c6748a591012 0x179c407402993d2 0x27a20a6c80d0297 0x94c400414f8b3e)))) (q (q (q (w 0x27a2129cc2713d2 0x93c1a242ff8b4a 0x12d60d183cb856a 0x2f5416f804f0285) (w 0x18c644a88028c5f 0xd12345c4511655 0x148c30e85b104a6 0x309c670880b0ca2)) (q (w 0x1a662eb8c7e84a7 0x68c0f082db17aa 0x24cc1298ca50bf6 0x20242b386330ee2) (w 0x18b432884890b3e 0x65c0148ce11016 0xb941e58a59032a 0x94e2f28c2713d2))) (q (q (w 0x59a361cce117ad 0x1e94401806701ae 0x311a397c6530f16 0x328c2a2474d8ace) (w 0x189c31284970a46 0x338440586530ca2 0x179461389e90796 0x16dc39d88f10c66)) (q (w 0xa43288345045a 0xb94670880b0e9a 0x309c0cb86c313d2 0xd4c22080268ec7) (w 0xf7c1f0839b072a 0x35c47886890df2 0x1a4c34a869700ce 0x1cbc3c587a51006))))))))) (q (q (q (q (q (q (q (q (w 0x17243e986530ca2 0xb6c5ea810904f6 0xabc0d181e113b6 0xa467487630536) (w 0x3384405874d032a 0x167c40483cb0c1e 0x65c36189e905ca 0x304a013cc2714b2)) (q (w 0xe240f089db133e 0x15140d183490696 0x189c31185a3055e 0x2004013848904a6) (w 0xf2c6708a590c5a 0x9e61389e905ca 0x29640d181e11275 0x1694013425393d2))) (q (q (w 0x1494309402793d2 0x200c3188afa872b 0x6543d289e90ca6 0x109c4024441984e) (w 0x202440085db1422 0x11042cf85a5018e 0x16c439c86ff1192 0x202c4f486510a4a)) (q (w 0x27a2220c80f19c2 0x110440346898b46 0x17940a687d30d12 0x202c3a6802919d2) (w 0x2004361802719c2 0x309c0cb89e90b4a 0x28ec2d1887e8883 0x169440086c30882)))) (q (q (q (w 0x27a40cb874d004e 0xa46138ce11016 0x202c3a689e8804f 0x65c361402999c2) (w 0x309c32983df0883 0x11062208c268d87 0x1ac23b1cc771011 0x153c2db800f03ea)) (q (w 0x1c9c49986c307ba 0x1dc408a81131212 0x131c4c88a670ed2 0x30b466286530ca2) (w 0xa40138ce11016 0xbfc40083970882 0x309a43fc14f1012 0x2c02a48eb831e))) (q (q (w 0x54c00480c3018a 0xb7c084813f02aa 0x1524cfca5917aa 0x5540a980c3018a) (w 0x28ee21385da818b 0x1192533c4271451 0xff4381872f14fa 0x194c1f086fd0dee)) (q (w 0x200c06b878b00ce 0x27a44018cbf0f4a 0x65443f88050882 0xbfc4008c27032e) (w 0x1f4c47587bb0982 0x43408586708def 0xe6c0ee854c8e5f 0x16c4361823f0a1a))))) (q (q (q (q (w 0x25ec49986f90b6e 0x331432886930d2e 0x1104670880b185a 0x203449a880e83bb) (w 0x109c23b84890736 0x34423a84730ce2 0x1cbc0ee8167019e 0xd541ad86ed0d5a)) (q (w 0x3384405865306a2 0x1e940a788090052 0x65c3c58067032a 0x132426582ff1002) (w 0x201437b85a3100e 0x309c47587bb10fe 0x32920eec9e90fa6 0x149451d880f0912))) (q (q (w 0x18d42d885e50a46 0x1bd448488f10e72 0x194c32881dd07c2 0x9c670880b0c5a) (w 0x1e2c03384410052 0x201c17f8801032e 0x201437b85a30a0a 0x309c47587bb10fe)) (q (w 0x7760a789e90fa6 0x200c40784890c51 0x168c40383570a4a 0x914291899f0682) (w 0x24cc1f085b70b62 0x1da43b8868f1212 0x19c0ee89910ee6 0x65c0ca878b0f4a)))) (q (q (q (w 0x202c4f486530ca2 0xa40138c2719c2 0x2004220814f1012 0x1eec43f880505fe) (w 0x31220a7c7d311d6 0x27a4670880b07e6 0x8fe61381970f16 0x194c232850d1979)) (q (w 0x2440b342ff9006 0x12fc402409182aa 0xbfc20780910222 0x27a4329880301ae) (w 0x1e2c0c787bb0fa6 0x309c0ca87a5032e 0x20141cb880082ab 0x201c3b189970b4a))) (q (q (w 0x20244f481550b46 0x153c2db85b10722 0x1bfc39389330a9a 0x1da43b883fd0d1e) (w 0x202c32889910ee6 0x74c014802719c2 0x27a40a781e91012 0x26f20aac23f14b2)) (q (w 0x109c20e814d0912 0x1da431a84bb0c5a 0x1ce42d88523004e 0x12f41c8854f0e4e) (w 0x55426388050982 0x20240e9818f0f76 0x27a452c814f03d2 0x202c328823f0052)))))) (q (q (q (q (q (w 0x18c20b3cc2719c2 0x35c23084770c46 0x148c2f281671006 0x1ce43b485b10c6a) (w 0x153c39587270e06 0x12f425d8391081e 0x55426084c7100a 0x338440586530ca2)) (q (w 0x20240e98029004e 0x1f4c4f4814f03d2 0x6543d2818f0f76 0x55611f8a59184e) (w 0x1a3c49980910b6d 0x26443b9877107fa 0x16da048c6530ca2 0x1a3c49980c5048a))) (q (q (w 0x2443b9877101aa 0x55408481dd1322 0x1eec3c587a5047e 0x1f4c0c78197032a) (w 0x309c670880b0ca2 0x7a44048029004e 0x9e4f48a59029e 0x1062014c1310979)) (q (w 0x256c4cc40918756 0x24cc4cc40c59322 0x1acc6148648829f 0x11d41c089a482ab) (w 0x148c615416788e2 0x916258843083bb 0x31c46198b6b0c11 0x18ba1aac29305ff)))) (q (q (q (w 0xe1c314439b8966 0xd7c1f544198712 0xbfc1058c3286bf 0x12ce11c87868883) (w 0x2d42317c391097d 0x18da356c6570ed6 0x1da4361c4a714ee 0x1bde3bf88910822)) (q (w 0x1f82395c3570fb1 0x155c0f8472f8b3a 0x1dae18482dc8ec7 0x1dc60268051132d) (w 0x193c17c82471565 0x2814324487f8ca6 0x267e08787c492b7 0x2e024d2c16b01e2))) (q (q (w 0x230c502c3450b82 0x76408787c894d7 0x1a4c46582cb059a 0x17dc3124a77934a) (w 0x267e090899e94fb 0x1894314863f19bd 0x2814535825b0a76 0x188c2798644940b)) (q (w 0x13cc30089d689e7 0x14e451244f38b8e 0xcfc279861d14d7 0x14e4648433f940a) (w 0x13dc2e344f38c3a 0xcfc279864b0686 0x18f4647433f940a 0x26c4279c6230c02))))) (q (q (q (q (w 0x324219fc33f0b06 0xcfc30e85390682 0xc1c16d433f940a 0x2a561838646940b) (w 0x1ff2559c5990fd5 0x4843dc4afb97fe 0x4443de4b6b822e 0x1f5406b88169703)) (q (w 0x35c40148178f4e 0x2ffe3e98bd78f4a 0x301e4048c4f1001 0x331411088a101e1) (w 0x88446083de988f 0x3016602869c9183 0x109c4fb81670975 0xe0c1c58874989f))) (q (q (w 0xdfc1c3887498ef 0x241d48ca69923 0x21d42ef851b016e 0x2d6422888a714ce) (w 0x313c4cb8c77069e 0x2d6621384bb13ee 0x1952531c4f114c5 0xf8a63bccc50cb2)) (q (w 0x1c4a651c35700ea 0x259c2384713998a 0x8dc39f83be994b 0x1cfe1398ad0877f) (w 0x2e2a568c2370671 0x1d44964cbf8a6e 0x337e3868aba925b 0xf7c1ab839710b5)))) (q (q (q (w 0x1e244174ce987c2 0x22b44044789931a 0x198432f886c99d7 0x131c32d8cd499db) (w 0xac45894cd585f2 0x27ac2cf81ec8563 0x2dc23841ed8ac6 0x19641f9876693d7)) (q (w 0x1b3e36784a89627 0x33be090806502d5 0xa1c2f98b530ead 0x179c2f88500850f) (w 0x14be0df852e8a03 0x28342a6803f0d49 0x4ae09580088be7 0x1532336c3f10cd9))) (q (q (w 0x2ab42a846a592e6 0x2ab63658727059e 0x15d2678c11d0cc5 0x1a9463b45758d0a) (w 0x2e1c34e46858ace 0x33ce0848176970f 0x10c267ac2471855 0x2a1252fc5e314be)) (q (w 0x1b0a542c40f0bca 0x189a361c8f11216 0x284267bc5fb055e 0x33ee52b8cf98e1a) (w 0x26c267ec8dd09f5 0x10f42fa4cff8b06 0x17d62fb8648887b 0xe52680c63d0c45))))))) (q (q (q (q (q (q (w 0x1a6c52b4d038cba 0x14641bc85308d37 0x4646784d058a2e 0x70a683c66b19e3) (w 0x17420e1ccc503b2 0x19ba21ec5cd087a 0x1482684c07100d6 0x882290c59b0a12)) (q (w 0x76416548a19142 0xa4c14886469a17 0x343e27f85d09a1b 0x23e453e838b148d) (w 0x291e56385788717 0x15e2563c39107d5 0x154239ac3bd0e6a 0x344627f8a1f12f6))) (q (q (w 0x13ea689c2370645 0x1d40784d1593fa 0x27264e486349a2f 0x2eda68cccc51121) (w 0xe5c4bc4d1b9a12 0x22b436682ce92f3 0x53c36e46cd83b2 0x34761048320829f)) (q (w 0x2032096c1e70259 0x8141904d1f915e 0x1a4a690c2dd05c6 0x14ec40546c38d86) (w 0x8d43c54d238346 0x349e1a883ea9a4b 0x1f02694c2410675 0x14fc3144d2b85f2)))) (q (q (q (w 0x34be1cb88089a5b 0x34c640385331015 0x2042018c38d0061 0x105c55d438d804e) (w 0x34d6139880c9a67 0x24c269bcb270c4d 0x32c43e94d3980ce 0x2e7e5cf87a49963)) (q (w 0x1dd269dc07502d9 0x17dc5384d3d846e 0x17dc4f881a29a7f 0x226e44d85b89a83) (w 0x37606e86670d0d 0x9ec00381f117a9 0xb6c47f81f08ccf 0x350e23b89f08d0f))) (q (q (w 0x255e11a806912ad 0x156e028855b15a9 0x2b5641280690f1d 0x35163e582f910dd) (w 0x351e3e5811110a9 0x2f6a6a4c6630e61 0xff45ed4d4b99f2 0x353e0908a809a9b)) (q (w 0x1f026a8c2670e25 0x2f6a6a9c837022e 0x140a14d558cee 0x18043134d578006) (w 0x258e4b188669ab3 0x1e126adcd170ff9 0x198469e4d5d85d6 0x357e13982dc9a7b))))) (q (q (q (q (w 0x358641d85671079 0x22d246cc32511b1 0x358e2ed85dd017e 0x48e09181250cdd) (w 0xb72092c6e90f7d 0x2a6c29846e9817a 0x359620986e48a63 0x2932522c1d91489)) (q (w 0x18ca66ec1d919ba 0xc4c3034d67919e 0x35366a687148c0f 0x35a61cb81111235) (w 0x20743f08cef0f31 0x1f6467787909ad7 0x21941ca886699df 0xe544104d6d90b6))) (q (q (w 0x31c26b7c81b103e 0x1f8a6b8c1a10622 0x76443244b38966 0x35345364d73903e) (w 0x67c0d082629aeb 0x3006600881e9aef 0x214a6bcc10f14ad 0x356c4024d7b9ad6)) (q (w 0x1d45ed4d5b9002 0x1e526bec7cf1086 0x18e26bfc83700d2 0x2a026c0c8431ac2) (w 0x360e6168c2f0b02 0x1baa303c1a10c0d 0x30b46bd4d859782 0x205467788369af7)))) (q (q (q (w 0x7644344cef985a 0x22444a34d879046 0x2e365c68c70928f 0x17dc47c8a6f0bb5) (w 0x2d261898b489b13 0x281a4a3c525128d 0x192c30485890892 0x82c1314d8b8c92)) (q (w 0x1ef408888188417 0x36362b289b884c7 0x307a44dc5251135 0x218c42f885b0bce) (w 0x283c3e24c1f90ba 0x159c3bc4d8f942e 0x22ce45982209b23 0x1a44204d938472))) (q (q (w 0x20c0bb4d958f3a 0x32e61e38cb89b2f 0x1e226cccc491115 0x33141664789842a) (w 0xb3e66282ce859b 0xb2a168ccc505a1 0x331445642cb998a 0x308e2768c22915b)) (q (w 0x33d238dc4e90e35 0xcfc3034cf58cc2 0x335e05b8cd68c0f 0x24b2651c4ed1945) (w 0x198444f492d89e2 0xdee32e837a913f 0x24e2366ccc50d99 0x136c4e84939864a)))))) (q (q (q (q (q (w 0x10e1bf804293a3 0x2692364c4450d91 0x331436749a5998a 0x289e6628a268d9f) (w 0xefa6cdcc6913d1 0x331467543bf8cc2 0x139e2738ce899d7 0x2e1a617c4f1185d)) (q (w 0xe6c16f4b87998a 0x2fd66628bf48737 0x29da34dc4f10d35 0xc9444f4a77998a) (w 0x13a62748c92913f 0x2742649ccc51a15 0xe1c59149d18bfa 0x29166628a449647))) (q (q (w 0x1d9a1dfc325077d 0xcb461747678cb2 0x7b62be81ec985f 0x2c12556ccc51559) (w 0x1ddc2198447069a 0x33a61a8838e960b 0x1f7a685c20303e1 0x134427d472b8e56)) (q (w 0x367e3868b929b3b 0x1cba6d0c0d7142d 0x30ac2d987d90ace 0x1cbe3f487870966) (w 0x2f6a6d1c1170f9d 0x21643e78da580ca 0x369e61687e90f3e 0x36a63bf86771349)))) (q (q (q (w 0x21046d5c3f31845 0x36563ce88611b2a 0x36b61bd875f1119 0x247a5b0c00116c1) (w 0x1edc4218ccb00ce 0x36be42787e90f3e 0x6e401f828519cd 0x152c2a686350c26)) (q (w 0x1c9c47888850a2e 0x1ce439d873d0e3a 0x159c27f85e70b66 0x1fc43fb87f30a4a) (w 0x1cee3fa87f90ff6 0x1f9c3ef85250e5d 0x3ec308472f8fc6 0x1a0c442809b0c26))) (q (q (w 0xfcc61587450e7a 0xd4454b40fb8a4a 0x30ae250839e952f 0x1f8c4b78a570f35) (w 0x29244d58a2c9b63 0x65c6d84db3884e 0x109c25b4db1830a 0xb3608782cc9b6b)) (q (w 0x2b641a74db785de 0x1ef46d2878c95b3 0x99c5224da59032 0x1e1c07d87d8948b) (w 0x1f8c3f387df0f46 0x207c07d88149b73 0x12cc6dc40fb9042 0x3ec3c64db98c86))))) (q (q (q (q (w 0x3ee6d487a71802 0x20e4497869b0f2d 0x3ee3218db901f6 0x36c234dc5651b59) (w 0x24be40f8cc5031e 0x12da600cda50fa9 0xe5c4604da589a2 0x1e1c25987dd07e6)) (q (w 0x36e632187e30fb2 0xfc14081b719cd 0x18d42e685170a9a 0x1fcc2b384ff126a) (w 0x1c9c38e85250e76 0x1d74478875b0e8e 0x1fdc2f387f1111a 0x29d201fc7f50ff2))) (q (q (w 0xfb469341b7854e 0x20546a788368e77 0x89428983e28ebb 0x20a439288248feb) (w 0xdfc1b64725905a 0xc943b089388fef 0x223620b8d0e8ec3 0x24d64098d4f0fad)) (q (w 0x226249cc2a51a51 0x2f1a44cc8910dae 0x30944094bc7851e 0x2f42f14ce7998a) (w 0x13a43ec4d0f8176 0xe8425c4d298fc2 0x106e20d8d649b77 0x17dc268895b08a9)))) (q (q (q (w 0x23c44e48be088ab 0x159c19c86d90dba 0x8dc329864f05f2 0x28d464349c989fe) (w 0x2f86647834f1656 0x12f26b2c3a11361 0x308443242138426 0x36f6433885b0f62)) (q (w 0x1ede4398c210f6d 0x2fdc27f8aad0dad 0x193c3e6887105d6 0x192c2f2869a90e3) (w 0xfc3fd469b8c92 0xbe45b9403f8c9e 0x1fe411a88708ff7 0x2084430886712c6))) (q (q (w 0xbe43de47f98f3a 0x11cc20f8aec90e3 0x2892556c9ab1452 0x365a576c3490afa) (w 0x79c1714bf78272 0x14941538ab49b7f 0x28c26e0c6530c9e 0x235c27d4dc38bf2)) (q (w 0x22246ae878c9b8b 0x10844c94d5d866e 0x103c5174421932a 0x28e45fe861106a2) (w 0x1dbc38e8747110a 0x149427f864f0ed2 0x1d1e4e284b68e3b 0x163c0d0820f1b15)))))))) (q (q (q (q (q (q (q (w 0x1344503841d12ee 0x264e017838e8edf 0x1c7456d45438a86 0x27161d284b68e3b) (w 0x2d3a38ec5e70e39 0x25b44f74a2f890e 0x13444ee81a1041e 0x2d3e09a8b6295b7)) (q (w 0x2bc25b1c1390d4d 0x1ea25fec34d0792 0x13b44204d8b9842 0x362c420484d909a) (w 0x23626c5c4ed1072 0x2dca031c1a900c6 0x2366431885f1252 0x35725b9c4491655))) (q (q (w 0x24da6aec6530c9e 0x4fc25e49378272 0x23340b243a5874a 0x1f0440a85810652) (w 0x10a44b841658fb2 0x27164e28a068b03 0x21c658c88710671 0x371e50383ab096d)) (q (w 0x12244d583cf13b9 0x372e20e88dc9b93 0x13c63e984f11001 0x55618381551409) (w 0x1dba53fca7f140d 0x259a3b7c977146a 0x11c452484bb1b8e 0x1dba4b3c8df1452)))) (q (q (q (w 0xe844d5476f93ae 0x200c27787d29b8f 0x373624088dc89df 0x23c4499837b183d) (w 0x22e436c86dd12c6 0x204416182ed1632 0xf5c4c589590aca 0x6340c781570ffe)) (q (w 0x42432782c30282 0x159c11c8dac82af 0x534403807f0f16 0x20442d0880b1012) (w 0x26ac0ab803f101e 0xfac2d2805d008e 0x2f2c25b84bd08ce 0x28cc2d084771b8e))) (q (q (w 0x201a01fc4f10b2e 0x1ffc4c5880b0d36 0x5040c6818f02b2 0x5540cc41418586) (w 0x5043fe807f0262 0x169402381f1101e 0x12dc25e846707d6 0xfc56d8dc71796)) (q (w 0x122c23b8a330b42 0x13c42ce84f10b2e 0x1fe65284ba807f 0xfe277803f09f5) (w 0x202c3d28dc1100d 0xfc1f384b68283 0x13c401f8dcb09e2 0x13ac402403f89de))))) (q (q (q (q (w 0xfe01f81558fa6 0x12dc2788dc709f5 0x1d1a0abc03f084e 0x12dc0ab8a7f1b8e) (w 0x55e277803f084e 0x1224519874714fd 0x26ac4b34159884e 0xfc21383a71492)) (q (w 0x167446f403f82ae 0xfe0aa8157007e 0x20220abc1970c85 0x204440688070e3a) (w 0x165c2d0859d1016 0x13c401f84d10982 0x20244e487ea874f 0x203440787bb100e))) (q (q (w 0x1ffc275c80b1022 0xfac00c80eb032a 0x10a425785a10b4a 0xd744ca859d08da) (w 0x134c2688597069e 0x133c26689a909e2 0xd3a1d3c3a7007e 0xe9c27889ab16fa)) (q (w 0xe9e01f84cd099e 0xe9c01f88d509e1 0x273201fc15509de 0x23e463c41558d16) (w 0x21821d3c1890206 0x296c47244ef91b2 0x1eec3d2814d05f2 0x5ec3298811101e)))) (q (q (q (w 0x13c601f81850ffe 0x217c3e387fb10c5 0x26ac5b384f08d17 0x13c234dc48b08ee) (w 0x19d2278c48b08ee 0x20243c587fd07e6 0x1c7640588111002 0x194c4358d4511c9)) (q (w 0xfc0c287ff02f6 0x263c4438d5c8e8f 0x1ffc0c1817b0e8e 0x112a3a3c03f030a) (w 0x1fee01f846902e2 0x1ff403482eb0d99 0x1eec404878b0fd6 0x60c0bd898b1002))) (q (q (w 0x1b3601f81850ffe 0x1e9412383f31b81 0x200440788070f16 0x6143ff81831016) (w 0x1b342d1886b807e 0xf2425e81090276 0x122c4d584f112ee 0x13c634d803f0902)) (q (w 0x4d423a8c0f15c5 0x109c22587fb0276 0x4d64ea803f09e2 0x36cc09d87470d15) (w 0x6143ff8653147a 0x166c4d5803f02f6 0x109c52444f188ee 0x1a2e2408b4d1356)))))) (q (q (q (q (q (w 0x1a2c407859309e1 0x4d40c287ff173e 0x4d64ea848b007e 0x4d609a8cb71001) (w 0x13ea278c1710975 0x13ea09ac9bf026a 0x13c4238468b937e 0x4d44ea44f1807e)) (q (w 0xd342118a06826b 0x1b361238c208d37 0x1fee40184ed1085 0x202a09ac13513b1) (w 0x20243dd878b1522 0x5ec09a8597100a 0xfc0bf8b9f0306 0x61401f48879022))) (q (q (w 0x221c46fc7ff11b3 0x165c09a488791ae 0x1f1c17c89e291cb 0x202c53a885110b6) (w 0x262c19d86d911e2 0x23942d085a50fd6 0x11dc09a86530c9e 0x1ffc5cf818302f6)) (q (w 0x13ec245803f030a 0x21b2472c811110e 0x1f343ce8a910b2e 0x239442b887310ce) (w 0x2e7c0c1817b026a 0x122c01f81850ffe 0xfaa472c88709f6 0xf24215846711b6)))) (q (q (q (w 0x26ac01f8a250bb6 0x236e27d85a10a0a 0x236c2f28615101d 0x262c19d86db110a) (w 0x2e7c47285970b4a 0x122c0c181850ffe 0x193c44384fb08ee 0x221e09a803f0ca6)) (q (w 0x66a46dc1850ffd 0x254c2f583470402 0x217c3f8852b0a5a 0x263c30c87c70f2e) (w 0x1b6436d88850c2a 0x194c327898b0676 0x216c0db87f28403 0x169440782010f62))) (q (q (w 0x1ffc2cb8b9f1016 0x60c0c285a1076e 0x11dc24589ab02f6 0x221c09a803f1b8a) (w 0x39c5ad420191ca 0x2430ac03f0a5b 0xd9c074846e8c33 0x1674100446f807e)) (q (w 0x39c2104201826a 0x1a2c1004421807e 0x119c0b983ea8d17 0x267401f84b7097a) (w 0x1a2c10081351b8e 0x26fc345c8e30403 0x2f0450547f189f6 0x14143f88201007e))))) (q (q (q (q (w 0x1fce09a859d0b42 0x4ec27787470ff1 0x127c5cf84450976 0x5ec0bf818309ea) (w 0x1fcc23b803f0ca6 0x16742d281850ffe 0x4d401f85970b42 0x13be34587f10402)) (q (w 0x2d04226859713a5 0x13440bf849f069a 0x80409a803f09de 0x2ab209ac68b0fe2) (w 0x8061a4803f01d2 0xb3a277c4870c32 0xbac0ec89571aa6 0x198c17880628d17))) (q (q (w 0x15ac1a388f70336 0xefc1fa811308fa 0x202c0a084ab131e 0x1fac40288090f76) (w 0x1b6c44286d71192 0x1e2c329864f0676 0xe4401a8807101e 0xfac3f781b50012)) (q (w 0x5ec0c1840f0a86 0x8040ba84c10f4a 0x28bc4ca84fb08da 0xd24243835d0842) (w 0x16842cb83d906e6 0x2e7c4ea85a50b3a 0xfc0bf81850ffe 0x312031c8e3026a)))) (q (q (q (w 0x91c6e04113848e 0x5c464e84bc8283 0x13b43e0420181d2 0xfcc40043bf8f86) (w 0x14142ae89e487eb 0x59c37583610272 0x109c533887509de 0x121c1a58349007e)) (q (w 0x1eec0a68cba8843 0x2e7c01f817b0ca6 0x204401f81850ffe 0x367427d84210982) (w 0x18c01f817f090e 0x5364ec8135826a 0x1f1a210cd8b108d 0xbe46a287c30d9a))) (q (q (w 0xfc0c287ff02f6 0x60c0bd82f90f0a 0x12ae01f81850ffe 0x218c43782470f6d) (w 0xbe44c844ef8f3e 0x60c0bf84ee8a87 0x13be01f81850ffe 0x202a366cdbd1091)) (q (w 0x12ae25587479322 0x1e9425584ef109d 0xfc0bf84c109a2 0x11dc5d3880a8957) (w 0x23c403184ab09f6 0xcec36d88850db2 0x1b34329864f173e 0x16941ec81830fde))))))) (q (q (q (q (q (q (w 0x5342cb85a10b3a 0xfc0bf81850ffe 0x2762031c80f026a 0x2fe443a41359466) (w 0x212c46389e0829b 0x262c0a683bf0ff6 0x193c2ca859b0b46 0x1ffc0c1817b0ca6)) (q (w 0x2b8a255c03f030a 0xc84282877112d6 0xaec0ce8c9d0012 0x5c431189e50bf6) (w 0x29440b38ca71956 0x5ec2138a670c2a 0x12ac01f818502fe 0x130427a84cf099a))) (q (q (w 0xa6c2f289408957 0x1ffc32986290c46 0x21fa277c03f030a 0x148c29c884b07ea) (w 0x1fec1a782f909de 0x133425583bf0f26 0x5ec26084f5099e 0xfc0c287ff0306)) (q (w 0x1ea427687aa87eb 0x27541fa81348957 0x2b243e443f580c6 0x1b6417c8d4511e2) (w 0x194c327833b1282 0xfc0c287ff02f6 0x1eec55b880a89db 0x1ffc0bd88051012)))) (q (q (q (w 0x1fbc408803f030a 0x60c2cb859d0b4a 0xfd41ec81850ffe 0x28cc47144ef807e) (w 0x27c44e585dc8c2b 0x159c53946cd8c4e 0x20243dd880b05f2 0x1ffc0bd84ed0536)) (q (w 0x1794408803f030a 0x16843f785050d9a 0x5fc26084f50b2e 0xf640c287ff0306) (w 0x18c2d2803f0b3a 0xca43fe44ed87ea 0x1b2c3b8c8090f76 0x21c2365c03f02f6))) (q (q (w 0x194c32786cb0dae 0xfc0c287ff02f6 0x42409d87ef1022 0x169427687eb0426) (w 0xfd41ec84ef0b3a 0xfc0c287ff0306 0x154c2c743f580c6 0x191c46b81a10a72)) (q (w 0x188c60886cd0576 0x13d426f88f913e2 0x17dc01f817f030a 0x13b61fa8063026a) (w 0x1684277c59d0a09 0x5fc0c284f50d9a 0xfd403185f7007e 0xa3448346cb89da))))) (q (q (q (q (w 0x84c09d8c6f08aa 0x28cc2fa88e30b3a 0x18c1fa84ed0d96 0x84e01f818502f6) (w 0x20043c58cf51015 0x202c1f9887e87eb 0x204440087bb0f16 0x60c0bd89bf1622)) (q (w 0x61424e85230ffe 0x275401f84f509a2 0x18c09a821300c6 0x55222ac597026b) (w 0x22ac6e284550b42 0x18c27a81350426 0x1694275415591c6 0x183c2ce85970b42))) (q (q (w 0x6143ff817b00c6 0xfc27a81350426 0x208a0aac15509a2 0x1ef440e881f0a86) (w 0x1eec2a1880a88ab 0x1b6447888111012 0x18c0aa861489d7 0x4d46b28af089db)) (q (w 0x55427d84911466 0x18e276821300c6 0x50209ac6531975 0x22220a0c06307da) (w 0x18c1f68247029e 0x556575803e829f 0x17d2109c17f007d 0x1932276c5f71822)))) (q (q (q (w 0x275c3008c111446 0x11442f0461580c6 0x13dc03145e1888e 0x1b2e6e680628ca7) (w 0x27543d5c3ff1015 0x5043c547b780c6 0x10043db880f100e 0x16843d2806313aa)) (q (w 0x1ede46f821313aa 0xfa23f8c5a113a9 0xfec3f889cd0892 0x1edc24488dd07fe) (w 0x2384401806313aa 0x275c20e8a7e87d3 0x202c1f4806309ee 0x109c4df8a7e8f6f))) (q (q (w 0x1fc61f480631922 0x1c721bfc37f08d9 0x1c762d4803f0306 0x1444b589b305c5) (w 0x12ec1e284290762 0x13dc38e813b097a 0x1edc1f48063007e 0x1ede1e283b08e3b)) (q (w 0xfc46d87f10e39 0x10746e4876e8e3b 0x1c742688a7f084e 0x18a38ec3e900c6) (w 0x5c425c476f91aa 0x1074238846d07ca 0xfdc01f834f1356 0xf963b7806307f6)))))) (q (q (q (q (q (w 0x2d8c365846f0011 0xfdc1a78b4f083a 0x1c743b7806307f6 0x2c8a237c03f07d2) (w 0x18c26889bf1922 0x2ca42ca840c8d97 0x294423881710972 0x1b2c0c183e500c6)) (q (w 0x12f225cc03f0912 0xd3c1e2803f02e2 0x18c59184b9083a 0x11bc1f486cb02b2) (w 0x1c7428e84728e3b 0x10744eb8b2b137a 0x5640318b230972 0x11bc24483e90d96))) (q (q (w 0x7046258c5a8973 0xe2420c86030576 0xec4028840d13a6 0x5d423584bd1652) (w 0x56428488d902e2 0x84c30a803f0306 0xf9403184b914fe 0xfa423786cb0912)) (q (w 0x5542a2862882b3 0xc640ce80090576 0x4ec6438645052e 0x2aac25e83cf126e) (w 0x10a40ac88b1135e 0x12e430a8a7f16f2 0x84c46c817b0306 0x11bc24483e50d96)))) (q (q (q (w 0x5561f48063007e 0x2762089c2f90225 0x1334469815982aa 0xa5e03183cd07d2) (w 0x5621f2c04b02ed 0x1e92237c0630f56 0x53c3c544b99382 0x23643ff8b9f1012)) (q (w 0x11bc03181590802 0x12f20a7c8110426 0x193c25c421387ce 0x200c36d8885101e) (w 0x5fc09d8b9f1aba 0x23645ee87ff02f6 0x274c46e85e50892 0x10041fd846f029e))) (q (q (w 0xa5c0ac83f707fe 0x5541f48063007e 0x1e2c33a87fc829f 0x204403183ed1012) (w 0x56420083ff1016 0x23541f4429780c6 0xa5c46d446f80c6 0x19941f24297807e)) (q (w 0x13dc25e83c50762 0xfc09d815500c6 0x84c031415587d2 0xa5c09d815508de) (w 0x2aaa0aac03f07d2 0x18c1fb83ff07f6 0x5641f484d1029e 0x53e01f817f02aa))))) (q (q (q (q (w 0x1ffc14d85e50269 0xfc0c284190c46 0x186209ac0630712 0xe8c1d589ab14ce) (w 0x27640aac14f1b6a 0x53a0acc65313aa 0x275c43582138b36 0x194c4ea84f1083a)) (q (w 0xa5e03184f913b2 0x84c080841d17c1 0x2364591817b09e2 0x2764031803f0912) (w 0x194c4ea829702b2 0x32442138a2c8203 0x504210421380c6 0x1e4c3ff82470b36))) (q (q (w 0x275c20288d91096 0x12ec255884d0846 0x275409d865302aa 0x53c0808063007e) (w 0xb8c0f580088283 0x3a44b5814f1366 0x4ec03188b10ac2 0x28f41a7814f007e)) (q (w 0x10740a7803f0276 0x4ec25e84bb0852 0x275432989d9007e 0xefa0a0c1010282) (w 0x130426989bf026a 0x1162eb8044826b 0x12f42b0855d05c6 0x84c3fd81350976)))) (q (q (q (w 0x275409d8a3d1362 0xfc08081410b36 0x2dcc5284135829e 0x12245918593139a) (w 0x53c2cd8063091e 0x27645918a1882ab 0x28f425e8adf0976 0x4d40aa813b0ca6)) (q (w 0x18c01f81010282 0x16740a74101829e 0x40601f817f0202 0x4040a784d10401) (w 0x8144dc4135807e 0x2cdc5f083cf03da 0x22c44d78b4d081a 0x60c0318b791b92))) (q (q (w 0x4040a789d509a2 0x10a409a8507007e 0x37242c9859b09e2 0x53c4ea84d100c6) (w 0x16744ec81590202 0x195c437403f829e 0x368c42c40638cba 0x4d61e383ac8203)) (q (w 0x6e00d801908e5 0x1a444298d171075 0x22fc45c86d703b2 0x35a43cf41418cb6) (w 0x200452b878a829f 0x2004033878a82ab 0x195c32c886c82b3 0x24c4033879483db)))))))))) (q (q (q (q (q (w 0x1f82100c03f1a9e 0x8163ee87d91406 0x80601f82010eb9 0x84e01f8121094d) (w 0xa5e1f98c311331 0x1c5435f8c6d1159 0x201401f8397094a 0x29413843ad9012)) (q (w 0xefe6628b1684e3 0x13a446487690e8d 0xe5c5b586ce879f 0xbbc36743e5807e) (w 0xe5c1f4c03f022e 0x13a4164899087ef 0x25cc20887690a9e 0x331463b877f1122))) (q (q (w 0x108601f85670cb2 0x29b2237c0691181 0x20743de8455119e 0x354437b44559046) (w 0x1e12247c03f198a 0xe5c0ec83e912ae 0x1c2c5b743e985da 0xfa43e487991726)) (q (w 0x7641fb43e9807e 0xfa4255c82d0f7e 0x764176895687d3 0xfa442988290f2a) (w 0x16540c18a2d081e 0x16643f588010982 0x12ac41443e998f2 0x200426083e90cb6)))) (q (q (q (w 0x1b3a1f4c5990fd6 0x4046c38397124a 0xfa443488591066 0x16643f588010982) (w 0x6140bd803f0586 0x7641f243e98b26 0x345c13386c287cb 0xf943f0807514ee)) (q (w 0xfc32d82ed16d6 0xfa426088011566 0x23344d244ab8ffe 0xfc4cf80750652) (w 0x12ae25588048973 0x35ec68b83290f71 0x129c38a83fd0cf2 0x16540cb8a2d081e))) (q (q (w 0x31e440082c316d6 0x12ac2cc87eb0982 0x1f12194c03f07d2 0xca43ee88530972) (w 0xfa440085990fd6 0x24941f28ab28653 0x369a255c4c110d2 0x20cc2cc87eb032e)) (q (w 0x13a438a83fd0956 0xca443488590202 0x164c1f484c11002 0x7643f788b88203) (w 0x1f6441d88250242 0xca63f58843106e 0x1b3c4ab81210f0d 0x7641cb82ed0cb6))))) (q (w 0x1c3452644ab807e 0xe5c25587d701e2 0xbb411a81408957 0x1f8441687990242) (w 0x255a0a0c6430956 0x1e540ec82ed0cb6 0x5060a088531052 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(13,118761685377159),(19,10604224575),(20,990912328102273181),(24,1049431081818857606),(31,95),(33,497712046973484638866670493838),(34,9187573052624592330931),(42,15717511525130361974661126),(43,1139547611231772898),(49,138554572284025),(59,23575750664013640577925126),(63,66499000725604620498452614),(68,118209916428351),(70,927837191354318991),(71,117658348617879),(72,1058466323049701515),(75,121510599254173),(87,130869245464505973024653331),(98,37783101309053563100954672),(99,1859759),(101,1103480874954039442),(110,3172948079714691530758),(118,105562915332159),(120,1288079525166702606),(125,1520415186871674067124016505588041552176571450185226895407),(126,1135043461982617789),(127,136355885326525),(128,41875611089512437483223254212375969851),(137,309519165923766788923356061713),(145,1824007880823758854),(146,7084400972808057208860),(148,1139531115805270173),(149,842259452384067718),(150,846779546028187787),(154,1053963823470985419),(160,318540521079535335844468054728839723966511),(165,136347831410803),(166,73450766923757856256327884),(167,41873602841251061682202495026989359133),(170,10552465430854100049946),(171,927847636713988111),(172,113259361591311),(178,280423578098762285639966473171157257469966),(179,995413729243398294),(197,316947410622438425180156444710),(205,222104838832168),(215,574474002033400409435051335854),(217,6494042137350315819142),(219,36574175471422335386771481),(225,38689574254271261716135983),(238,111229772163807112736407569),(246,136355549028477),(253,63145794036037720617211347521329856569),(256,4422075381112613579962085317795862),(258,4746623651377128762795542876504094),(261,8855504605810728960144),(264,986407079811612875),(265,12765561280206010277919),(287,10603864127),(290,8154424767462272884882),(292,33851841631294956146851856),(297,8929070907372690718783),(302,1085466478122467473),(304,7084346957107501006992),(305,8043618171433854951451),(306,8855301946026721869968),(312,4206091864026900660247),(323,297140974715081595626671513649),(331,2535581007247571317337777145782286),(341,2361439975203838165016),(342,106115288629401),(344,136901614207129),(345,1139531116141191322),(350,136352328261784),(352,136351858401432),(357,1414163272303001642),(358,11584825526706189361181),(359,1414163272302936090),(360,1414162721943142426),(383,626472622208523650349258932396),(389,7600923336362504347663),(395,1139540462862180509),(397,34760011924705551143452694),(398,83571004612695),(401,563001634830377008),(404,41875428490876228379818516824860508219),(405,12618090910408166268998),(410,96718677800186443045756969),(415,139104932995265),(419,222656742391880),(426,5132063722038993922395282962063532),(431,7674777890850203615367),(434,1040450275608510671),(445,13577348635934797389872),(447,972895731106586825),(453,76473745663680668939780273),(454,16912728127),(457,27506272503543844001349638),(458,113643749955257346237980728),(460,136903627784342),(461,66800641758581733673123996),(466,990912328303599755),(467,616567589962103749681261781143),(470,4746623632636343381378329779503151),(471,164378196393990),(477,1630361895557636173),(479,11806492736650255753272),(485,1121502422705234089),(487,594249001736863102085932482586),(498,3205006987011381251101328037863471),(500,5111763974020351787147338806714427),(506,13577884615420161097793),(507,309517351981630540618521722909),(508,116562259992721),(510,3547423),(514,14228791441),(516,130304208887976),(520,3514715),(524,136903225057464),(525,34759827421229969580310534),(528,309519165923766794971609907259),(542,921139219441970303187357696050),(544,626472622208523650349258932401),(549,986407629500252314),(554,343044507442723926747875334920051576225823),(567,1906744597028558015456429025345553),(577,136903762043084),(578,968386083359498375),(583,601677549331022881359477039130),(586,136903761952921),(590,9298280542513307295960),(601,8855148803289835233310),(602,9187347846801613250732),(620,1089992620221554834),(627,827014676888993628745944915982),(628,12765628834750780792858),(629,97025595264079704783290433),(630,9335174031209676865688),(631,15436898511),(633,9335174030111306219736),(640,37783396502000237560561704),(641,1139547611231772903),(648,747747521831483638900700078094),(656,1089998668676251814),(662,1094493471136538771),(663,36271648864101102483046444),(664,297139463225581012236298698758),(673,114852565058373786924490781),(682,34155069304962981151588369),(685,130305953980587),(698,33853944816841031007174696),(699,37480722275684918531293224),(704,990912328974688403),(738,130307833077937),(752,1094498969097773234),(761,492749638781132747008986451359081129410600),(762,1139547611231649980),(771,1139543762806513837),(773,1135041812513841332),(791,120410617364555),(792,136353804386393),(801,927828394320977935),(810,233105055793214),(817,213856219643910),(818,117657945956491),(819,599233708111389552671066538156),(820,218254266155014),(821,213308745809960),(822,14794797700057878093900),(823,222652312666118),(824,224851335921670),(825,224853617901608),(827,3514655),(828,3547451),(829,21270183513565901537836806884918157372),(830,1103488024195801264),(832,3481873),(833,3547409),(834,37783101309056862575353898),(835,8633923006042299809964),(836,15503441983),(837,427430878494146503401610405321917765754897),(839,3547421),(840,3383583),(844,606664069463339735602240356498),(845,8966171583096624423118),(846,237503102304318),(847,216057524879400),(848,3186983),(849,220455571390504),(850,1914089222441812010),(851,990912328437547147),(852,218258695880776),(854,37783396492988639789695036),(855,32038452888361113923944458),(856,17531121683048928624328710),(857,136355885244595),(858,118761216123083),(859,2629935),(861,3481903),(863,3547439),(864,9335174029561080512725),(868,1080981022718935184),(870,75264635376617605148704920),(871,232760536037143348928926007322),(872,113643749955255696299327544),(873,1581084),(874,100949254004974105169363023),(879,316941062212147251711515475982),(880,3547457),(881,264950301641537240492568870991),(882,3099395317538511470598),(883,96718788228421268221132829),(884,950362888019001491),(885,9298276039463033012434),(886,224306009833544),(889,3023183),(892,3481935),(893,3514703),(895,3383639),(897,3449175),(899,3514711),(901,2842945),(902,2842911),(905,4722789854223926706202),(907,792320315233275877971340795929),(908,8486470664938361307336),(909,12322906976431257542726),(911,2941263),(912,3481959),(914,7018293144695921616952871096942618),(915,3383659),(916,267427389981714203185978359822),(917,8486430102296889712670),(918,2974043),(919,61149599587417053895461375401613713438),(922,15053101672080754696236),(923,36573880323514957748928556),(925,932356183070220359),(927,1139544311555645621),(928,539798683541831705747122258066),(929,13614120515346264375370),(932,3416435),(933,3449203),(934,96215656964205),(940,1053958323832209555),(943,3088753),(944,4722789856972504424465),(945,1067448780742549642),(946,792334218729035409170509578300),(947,37783101309054662612598832),(949,1139513522210095258),(950,316946806196318507278103183408),(952,94909310753730187271462938),(954,4722789856972907184176),(955,8634062630277010899082),(956,38690238436163497690366014),(957,230906032537662),(958,20771357884727134605769876034910633998),(959,235304079048766),(960,1085473625149415596),(964,1080969473349263407),(987,1053957225595887754),(1000,105564794503231),(1014,8633787858466026315806),(1015,783705505234690097),(1018,454667422652547997477842833014256977657870),(1019,1035942827086372998),(1035,7896044219949998620695),(1082,1094495120471548102),(1083,14832836817),(1084,9150233644884560453681),(1085,91276186993368266130579473),(1086,2629919),(1088,139104597410005),(1089,10589007594799875194928),(1090,3449209),(1093,12886327359),(1094,111829881547431942942285874),(1095,83022926962826),(1096,227057741840446),(1097,38690090862203211029659704),(1098,136349643120727),(1099,36574286196931022201487422),(1100,5131994362031248947700329339142200),(1101,316949224232528776009104212016),(1102,102814672461867),(1103,1441214007528063023),(1104,10588710347877613125646),(1105,8855139778499468304443),(1106,6490910862178492698276088640921656),(1107,133605831188693),(1108,1523775),(1109,9187568539678377894089),(1110,11142315338119512449038),(1111,1094477525801844870),(1112,118211527385238),(1113,232751467506954641783671439374),(1114,102266997989522),(1115,139104596893867),(1117,842269349062525062),(1118,1121530463808848073),(1121,139101174472872),(1122,3121473),(1124,3383643),(1125,3416379),(1126,2580767),(1128,3099395317540793450536),(1130,121510733422799),(1131,16980353224),(1133,1302592),(1134,14228791503),(1139,36573216146140614382264334),(1140,232759326963731768409197854742),(1141,10604486719),(1142,26599578134329822517215302),(1143,139103053766856),(1144,3416445),(1145,842260551895761030),(1146,255042247670909128711262617617),(1148,1139547611231617208),(1149,869297544769192109),(1150,1139516821147631770),(1151,103366643826827),(1152,102815008776326),(1153,986391133402873998),(1154,842269348257251467),(1155,1139547611231699122),(1156,3383631),(1157,3416411),(1158,2842967),(1159,136352327803005),(1160,1116998271308406814),(1161,9335174032310597918936),(1162,1139547611097399480),(1163,1139547611231748312),(1164,136352327802993),(1165,34155069322977379661070353),(1166,24181431293142290460262417),(1167,26599578080276728162492430),(1168,1085473625149415592),(1169,990912328639307915),(1170,1134992872366907451),(1171,4612109392530649776157),(1172,8486340029205837258813),(1173,9298212941231439749181),(1174,2914801762269296582678),(1175,10552618580187787690063),(1176,4722789855321559056398),(1177,3481969),(1178,3894683205353027547509253814599702),(1180,96718788480624496822525969),(1181,1089974476467503274),(1182,7084382987553988771984),(1183,126456253759655),(1184,37783211921949166332772408),(1185,986406530055766216),(1186,103366643761203),(1187,316949224232528776009641082936),(1188,102816753819802),(1189,8633918497494601515146),(1190,134156727500975),(1191,1918659564040838266886),(1192,32340684347767820887670790),(1194,91277847263391892178780174),(1195,38688541105998743982129169),(1197,139104597278893),(1198,13651153631026661179442),(1199,986391134678106271),(1200,316932297389292601655242866714),(1201,9150639005139001606187),(1202,990912328639144095),(1204,1139544862318485724),(1205,986391685037899935),(1206,1117027414004408500),(1207,8855274911783164182555),(1208,990912328639144083),(1209,3481963),(1210,139104060407989),(1211,9335169527061367455956),(1212,109411771653779054783848495),(1213,3416427),(1214,103916332540050),(1215,134706416214162),(1216,139102985756733),(1217,990912328639283375),(1218,5050921700294099916831578119569564),(1219,132505916866767),(1220,1139544860908855483),(1221,1080959577744744497),(1222,1080943079768596527),(1224,14020088508102268911676),(1225,4706053881015717925517962442309766),(1226,118211393167510),(1227,1094495120404332698),(1228,13577366650333239574576),(1229,3449191),(1230,121510733488328),(1231,981870484633411611),(1232,7084252354570109820987),(1233,118211594215559),(1234,86446239585475346231975950),(1235,972895731106144403),(1237,14564384972),(1238,968389382498336903),(1240,16711885004),(1241,133053592002706),(1242,8929066403223441719442),(1243,1089973925570625682),(1245,121510196502728),(1246,9298280542513307254996),(1247,14832853192),(1249,8634112159971199967296),(1250,8634067138824709456011),(1251,864792845361750168),(1253,864792845294567576),(1254,9187577558973267247304),(1255,1914089222441615402),(1256,9335147007963584700620),(1257,9335151511563212128460),(1259,16174973137),(1261,869297544030929050),(1262,9335169527061367455961),(1263,990912329109119178),(1267,1094495120471548054),(1268,11678236735),(1269,972895731106341011),(1270,1094498968963555482),(1271,139104597270716),(1272,136905573990569),(1273,79167991570447),(1274,95667175546895),(1275,120410617782426),(1276,6973675491067398676618),(1277,10551929457416385806361),(1278,14564294809),(1279,37783396492988639521259576),(1280,38689094629935189986885658),(1281,38689574245281106435366974),(1282,1139516821147631786),(1283,8634067138824709456076),(1284,11806479192865823457309),(1286,13356005721448725102666),(1287,1288079525166702614),(1288,104576031414278396255133725),(1289,32342381650910976496230442),(1290,134702725243050),(1291,10551960980964509982742),(1293,287236849347507371761057022026),(1294,111225898316026438285271081),(1295,228707009282110),(1296,15200693646216236204092),(1298,139104597409992),(1299,4722789853673566847002),(1300,118761685926023),(1301,62870636635062723996123271),(1302,8486475169637500305608),(1304,9187577558973267239112),(1305,136903963369680),(1306,15906570445),(1307,75264487744112722557165768),(1308,13208413754460270772294),(1309,1099011914909573335),(1311,1121530463808970968),(1312,9187564034979104710865),(1313,1139547611231781084),(1314,94907281256061970101428255),(1315,37480832969660159670714408),(1316,129207314825421),(1317,14020628948305098539068),(1318,12765561280205473407007),(1319,1121529913046376658),(1320,9187514494833246453960),(1321,132504104632497),(1322,6936818041062713122950),(1323,10551893428619366842385),(1324,12483543103),(1326,284757342233196325944452268046),(1327,8966135553199758000274),(1328,1139543212782157992),(1329,23879015370797896071069710),(1330,284757342233196325944452268058),(1331,1094495120471548039),(1332,1121529914053157077),(1333,9335174031760842129641),(1334,104576695564619044209549341),(1335,119861331779735),(1336,9003105606939157643476),(1338,36574175471422335386845231),(1339,38884340828268089574263395282218901518),(1340,86441553801714655652192281),(1341,1139540462862344379),(1342,1139547611231748280),(1344,4722789855321559089174),(1345,15975456864323064266808),(1346,4969712802281476021418593589100570),(1347,11843386224801097678908),(1348,21269940112270350630573205797030461514),(1349,136902151184556),(1350,38689094508322055585726493),(1351,492728548786953075409384194062),(1353,1139544860908806301),(1354,1139544861982597307),(1355,118761684787223),(1356,1666466560019808338),(1357,198463056855046),(1358,1878064824006230098),(1359,284758853980834210783664201807),(1360,972895731106144394),(1361,60753134630620230331039784),(1362,37783101309060161110409278),(1363,41377110008942423982986738212496064716),(1364,103916265373864),(1365,76473745650166570851860680),(1367,9335174027361318961352),(1368,856719797112517883528062132250),(1369,1974318),(1370,316946806048744554688426737712),(1372,711653963477475462),(1373,12765709898993713274909),(1374,3039579),(1375,118211594018951),(1376,104576031423286146071412815),(1377,972895731106177177),(1378,2744641),(1379,936862535235256395),(1380,114852675792886373922201692),(1381,118761684885575),(1382,8929206035155875692742),(1383,1139544311555875029),(1384,96718788444595699803717679),(1385,12322848430735546228806),(1386,7600923328665922953231),(1387,972895730300936330),(1388,8523368657785053659340),(1390,8966104026352293486731),(1392,134702188298408),(1393,1094498968359354514),(1394,1139516821147566234),(1395,76473524199153047258488986),(1396,1918668573440592896006),(1397,1040450275608092807),(1398,139104597401805),(1399,15200693613227263066160),(1400,8929215044004330766538),(1401,1090000317138518221),(1402,1121529362820833482),(1403,103367400792108542938767439),(1404,73148646126798443791212718),(1405,128655343083563),(1406,1058452027854921882),(1407,1089990971021205705),(1408,8929264583050610270409),(1409,120960977158219),(1410,599233709255209296722970951818),(1411,599233709292125307270466224332),(1412,139100906021032),(1413,968361341193699466),(1414,1139544862318362829),(1415,133055068405939),(1416,9298280542513911234761),(1417,309519165923775795572653817873),(1418,1121523865061171353),(1421,284744042610167870445854998534),(1422,616564265785070719723181252782),(1423,1139547609687875765),(1424,76473598085222830704124084),(1425,1135044011537080521),(1426,38689906390261073732845630),(1427,134706416558269),(1429,623997044361407791259610415304),(1430,8966135553747701547142),(1431,1974499),(1432,130306826453197),(1433,9335174031209609765079),(1434,139104060399804),(1435,986403230916870298),(1436,1121529911972421813),(1437,1914087023150121030),(1438,76473745663681218024734920),(1439,869297544769167533),(1441,8929215044004330725581),(1442,134704336044232),(1443,921139219441970303187357958226),(1444,1139544861915488429),(1445,1121530462131069129),(1446,9335169527061300281544),(1448,14020088512500852293692),(1449,1842034374364004401),(1450,120409073868934),(1451,1121531013698519208),(1452,1094502817254269082),(1454,1094477525197996179),(1455,104877783118695159373676558),(1456,2140056527769685803014),(1458,1089990971155439762),(1459,9335169527061703000269),(1460,8966086009753687195827),(1461,711654509138894875),(1462,12618090910408166268950),(1464,111225898316026437949849648),(1466,8966090515553747280019),(1467,8965964399367460831366),(1468,1080981022584717456),(1469,1089973925906169995),(1471,1139547609419415733),(1472,6862891406993494630427),(1473,1139544311153000629),(1474,1139544312226742453),(1475,4722789854223926640666),(1476,136903761993935),(1477,1121523865061171369),(1478,9335151511563211866289),(1479,106115557187752),(1480,76171514204269013099806900),(1481,104575551798932480008347677),(1482,74055672631994578025996458),(1483,134155586912370),(1484,120410953375858),(1485,134154512908402),(1486,128651249983597),(1487,136349642924089),(1488,1058448728716075162),(1489,131945757810705),(1490,138542827675677),(1492,1058448728715903115),(1493,119853948723275),(1494,11806479223652350410805),(1495,114859759342597481028894773),(1496,129205167022126),(1497,14832697501),(1498,11806492703664504217625),(1499,1819489987075645487),(1500,986403780672577695),(1501,102816485294234),(1502,139104060350652),(1503,121509792718909),(1505,981904030141407378),(1506,124259378307186),(1507,139102986346675),(1508,79172421034033),(1510,2454451367623817491130021256298518),(1511,1094478076094881962),(1512,1094478076094660755),(1513,1121529913046163637),(1514,103366643761299),(1515,117657944973335),(1516,1892430),(1517,10551947471814895312910),(1519,8929070911222122234002),(1521,15975159617400802197518),(1522,6604650535400697315462),(1523,9298023808193931870364),(1524,9298023808193931911324),(1525,8486470663288824971398),(1526,1094498968963571890),(1527,1094498968963571893),(1528,18438037404183536125165574),(1529,8966135553749580988562),(1530,4722789856972705759261),(1531,986402128519151755),(1533,31131758528153741401669642),(1534,8929291605748087439565),(1535,117658348617751),(1536,5801308944722386652897029596332079),(1537,1878064824006098994),(1538,38689094494803559316799526),(1539,100953939941841238550511630),(1540,1085473625619234989),(1541,1695856),(1542,128107534688406),(1544,1121530462130905240),(1545,76170370389031857075880091),(1546,76473708734147778764562586),(1547,9150666052579047956630),(1548,1080994218401956011),(1549,986404327542382734),(1550,1139531665762648237),(1553,12322888959833724805134),(1554,10603733055),(1555,12886196287),(1556,133055739748507),(1557,12175837419852752576522),(1558,10603716655),(1559,576504186167091222),(1561,9335169527061367193780),(1562,842272098110234792),(1563,1253439),(1564,1253440),(1565,9150454358104169881752),(1566,102816753819818),(1567,9335142475223274987690),(1568,995415378779332754),(1569,9335151508261589835914),(1570,9335106460720444039306),(1571,27505239328232134907518990),(1572,1433678),(1573,833262149740863630),(1574,968389380350853254),(1575,1094495120403939478),(1576,73450730012249808406995078),(1577,1302544),(1578,968370137823658119),(1579,950362337122140307),(1580,510085402036187522577743298694),(1582,1139544862318100657),(1583,1925232),(1584,8375794705195242995912),(1585,1139547611231781052),(1586,113256610586695),(1587,129198455382087),(1588,11678244927),(1589,1925222),(1590,79170139185167),(1592,9335151511563211866284),(1593,626471413208682846405227020459),(1594,124258908258418),(1596,1135028616763613340),(1597,102816350888050),(1598,1433712),(1599,7969961829221736317074),(1600,788223404620783751),(1601,1378133375638200343),(1602,1139516821147680944),(1604,7490215850328657715346),(1605,1139547610761617589),(1606,9335174003719671251113),(1607,132505916866772),(1608,1094495120404390089),(1609,11585037196439035723823),(1610,990912328639144093),(1611,4908912642396202648349303235002568),(1612,9187460452737296728210),(1613,13355929156955920621615),(1615,116010960453811),(1616,1121524415823773900),(1617,100949106358957323512569887),(1619,8597218685024632193230),(1620,1139516820946280621),(1621,1121514518809747640),(1622,1103511113872875695),(1623,16711884886),(1624,113260301246479),(1625,113259361722383),(1626,121510733488343),(1628,128657693171867),(1629,37783211921949166332739613),(1630,1433702),(1631,1121523315305357481),(1632,1892398),(1633,1925166),(1634,516155),(1635,13208386729564038815782),(1636,9150454358653925695640),(1637,9298194954321929101383),(1638,7121154843320854896670),(1639,1823999081979174918),(1640,1765436345381347334),(1641,13355924648408021327914),(1642,37783211917454912755327005),(1643,103366643605651),(1644,299606879753503323454850826265),(1645,1139540462795235515),(1646,264948790484262715057731133471),(1647,10588994098295986184221),(1648,16174530623),(1649,911162559004888579685101207569),(1650,14905532195049333653533),(1651,105565599809599),(1652,8560262142083443261511),(1653,11142887295272188502030),(1654,136355549028417),(1655,5801308950768048777645504607141935),(1656,1751932692720738310),(1657,87421241901083),(1658,13577312602188029632529),(1659,1121529912375124149),(1660,86744375574962615928217629),(1661,2170445636063934506369618433753105),(1662,120960776306895),(1663,1139547611097571545),(1664,9335174027911947329752),(1665,13872496542763753201720),(1666,891425031574052344718489354278),(1667,17833574498879822037737478),(1668,1823983689688825871),(1669,1053939631262097546),(1670,139104060121269),(1671,133605830647955),(1672,316947410622438425180424880170),(1673,4612194976866689835055),(1674,120960239370393),(1675,10551947481162623344671),(1676,227057741840443),(1677,19646963250823612227272719),(1678,9298023808193999020188),(1679,842271545871089778),(1680,76169411027718040785748122),(1681,1121524412400894064),(1682,79169199677487),(1683,936862535503691847),(1684,856725236946700783730016108570),(1685,7600761188634916823101),(1686,1121515067961442473),(1687,128648968003659),(1688,136904834941030),(1689,104576695600647841765384221),(1690,102816485367922),(1691,9187568541327712297144),(1692,38689094571372448489586705),(1693,86441664446150301964296214),(1694,4169387534761620635695),(1695,76473745663672971553325268),(1696,9335174031209408135340),(1697,136905573605465),(1698,9298239962829606625341),(1699,8855419025868774957083),(1700,200662080110598),(1701,264946977058585755172072562702),(1702,12802450248807460610062),(1703,38689094625415645897154582),(1705,8043708243427744768027),(1706,15827716276895827075086),(1707,981871590655615111),(1708,1139547609419653304),(1709,10552519508142810587167),(1711,1094478076094881946),(1712,8855491110951476633678),(1713,1099011914909302969),(1714,1121516718302814411),(1715,12802616916633994494044),(1716,279806791001833873330267201553),(1717,47524647393719449444366272648704409647),(1718,7626800101776696917023053826572344),(1719,7626800101776549144912080545464376),(1720,9335151511563211907253),(1721,8855491099955487432747),(1722,309517351944682999927846182926),(1723,1080963428250927248),(1724,86441110967265246671249425),(1725,5801348568476083368658189708673071),(1726,5801393130689613225708248638021663),(1727,8043708236831480209423),(1728,7707939643711617773674649356976188),(1729,4178636939805184104236678524428310),(1730,9298276039463033053394),(1731,9298212957725321977899),(1732,76473745663672971553079447),(1734,1090000315997306989),(1735,86446239585475346231975958),(1736,316950433269073898224575283262),(1737,2292145036680108796535629861232654),(1738,6774938895399978805198602399047727),(1739,932332544376094859),(1740,12885540927),(1741,1425471),(1743,86743895959616699681431581),(1744,86441664482177448642060313),(1746,139102919475402),(1747,708177872841365309530366246959),(1748,539789009958180625717269880846),(1749,100949475365900790123339790),(1750,36574286196933771584536624),(1751,41875347351334292204376094934687219774),(1752,708174245141695362744783069246),(1753,73450914547251691101208776),(1754,1094495670428688586),(1755,11585118260681968443421),(1756,326707297885553674812312072107769131778078),(1757,8117553796213210980506),(1759,842270998598467723),(1761,75264598469620857803808968),(1762,139102718132424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x361c3cf8235188d 0x50442c87e91066 0x63c0c686430652 0xb0c26085990fd6) (w 0x40608083e90b26 0x1e2a0a0c03f0645 0xe5c367432392ae 0xfa638684e88653)) (q (w 0x12ae41282ed1b01 0x20b4210c3970841 0x10843e444b9905e 0xfc33d44218f96) (w 0xbbc08b848e89e3 0x158650188088a0f 0x1eea30ac1011015 0x7b426086198a0e))) (q (q (w 0x2a8c5d9464f8202 0x17c42f787ff066a 0x1b8426086390c6e 0x331450f88f10d3a) (w 0xbb43ff4335807e 0x185408081ed066a 0x5ec3f343358c9e 0x1f34176848f0242)) (q (w 0x130428383351062 0x193a19ac10103da 0xcd64028335031e 0x13742708ca10c45) (w 0xbb431b85e50bdf 0x23c425584b90842 0x33142608a1f0a0e 0x166c01f83350202)))) (q (q (q (w 0x27341768a4a8843 0x12ae2608c790f7e 0x189c3eb829b077d 0x18dc24785e50242) (w 0x287c478869d0dc2 0x24d21dfc03f198a 0x84c2078471019e 0x5ec1df82ed0fae)) (q (w 0x242c26085070956 0x33141618a1f11e2 0xcd40808421007e 0x1f2c6b983f6877f) (w 0x6ba210c2c310ca 0xd842e986290b46 0x17bc5d98ad90a6a 0x294454289cc835f))) (q (q (w 0xfc2608c7916d6 0x159c6b384e8891f 0x196432d882e8957 0xefe08083bf0973) (w 0x146c2ed45ef830a 0x29142ee45f18c46 0x337438a84fd0cf2 0x2024090839709d2)) (q (w 0x202a30ac8010fa6 0x1f4c40481210956 0x1fac30a85e51002 0x4042cd84c10b46) (w 0xabc5b444ab8bde 0x185631385db0bba 0x1eea327c18f18f1 0x12ac2f7848f05de))))) (q (q (q (q (w 0xefc0c78101066a 0x63c2cd8420891f 0xefc26085a30fd6 0x4042478659107a) (w 0x24bc2078d9e8843 0x130463c87cb14a2 0xfc080883d0586 0x123c32c8421031e)) (q (w 0x11b2080c335077e 0x111c22883358be2 0x20440808804877f 0x18e03188728203) (w 0x21043e086570a0d 0xfdc4334421906e 0x16642c989630f9a 0xb0c30c81ed0cae))) (q (q (w 0x122404b88050842 0x1f82080c1010982 0xe5c50643f79582 0x40608088108843) (w 0xbac15381d912c1 0x354c3e087a91076 0x114666288251082 0x33145018b930f91)) (q (w 0x14b4571448f807e 0x287c485848e8957 0x1e52247c03f198a 0x20a43e288530d16) (w 0x103c50f848f1196 0x60c2ca85050956 0x1fac2288cc50982 0x40427182c30b32)))) (q (q (q (w 0x2fd2228c17f007e 0x1f0441e8791048e 0xeb2283c03f104a 0x168c20787eb0f12) (w 0x149467a43ad95b2 0x20a442888550f2a 0x2244247873910ae 0x12ac207803f198a)) (q (w 0x60c28383ad0a0a 0x137c26084510586 0xeb608084e309b6 0x287c067890b1561) (w 0x20dc6a987d90402 0x80601f82c3198a 0x1f043d482a71519 0xfc66288251082))) (q (q (w 0x11c40678d8e88a3 0x123c274840f0fc2 0x19dc50f890b16d6 0x123e01f8cc50efe) (w 0x1eb441487170f89 0x1a74370848f10ae 0x1146228803f198a 0x1f743ca899f14ad)) (q (w 0x33143bf848f0cee 0x11440c98201007e 0x40427184c1075a 0x209432f88408403) (w 0x45c1758328875b 0x197c3e6886712c6 0x892194c03f0586 0xe5c1f185510a26)))))) (q (q (q (q (q (w 0x1afc37c897303b2 0x1a438a8711105a 0x20ac3df878f1726 0xfc3f58cc50652) (w 0x215c32f882888a3 0x114420784aa891f 0x16642ca81830a0a 0x114616184e30982)) (q (w 0x12ae48c8ced105d 0xca468b83e91059 0x24445b585990fd6 0xeb424784ab08a2) (w 0x40426084e30402 0x2b8c05b85e28403 0x2b6428283ad88e2 0xfc10983f688a3))) (q (q (w 0x33c6a787d287ef 0x227c45183368a0f 0x1b843ff8cc5173e 0x5fc01f8cc50d3a) (w 0x8042cf87eb0b26 0x14b62c984aa8a27 0x11c2289c2010a26 0x242c253840f0a0e)) (q (w 0xfc5b58cc5143e 0x80429685130982 0x141e27181008403 0x19aa100c8050402) (w 0xe9c3664513853e 0x235c29a8c0d0a0a 0x1772296c5f70c46 0x14b410045ef916a)))) (q (q (q (w 0x154c68645f18202 0x30341d380570576 0x27c431188d7074f 0x8042f888f90bee) (w 0x235c08042018202 0x35ec0ec82d08be3 0x129c38a83fd0cf2 0x186601f82c316d6)) (q (w 0x267c4d288cd05a1 0x186442987dd03b2 0x103c0c281970c86 0x14142ee85db04ce) (w 0x13042cc87eb0b2a 0x9da30cc03f0402 0x37e23885df01be 0x2024329c1d91425))) (q (q (w 0x20f233ac801100a 0x219233dc8410cba 0x2152345c8670cba 0x176a361c8570cba) (w 0x168c282894d16d2 0x37c05b80ea8d97 0x37e2388a290bbe 0x9dc2ee84fd0ce9)) (q (w 0x1fac06f840f0856 0x6146b882c30d96 0x80408084c10c32 0x61410040df8a0e) (w 0x194c3fa87de8a0f 0x33bc0b581d9072e 0x1afc1fe86f91ad6 0x2dac25387150e22))))) (q (q (q (q (w 0xfc32182c3198a 0xeb420788050c33 0x141c2ca81970a0a 0x8042cc87eb0982) (w 0x2dac50046758586 0x2014365c03f198a 0x1f9c32e87e28def 0x36c432e879c8e1b)) (q (w 0xb0c6628a57032e 0x2dac38a83fd0e1a 0x1bdc33d86c307ee 0xd241618451081e) (w 0x130433a85070be2 0x40406f85fd0402 0x171a06fc10109c6 0x4845af445184ae))) (q (q (w 0xfde01f8cc507ee 0x17c6405865d101d 0x31fc2f280b70bbd 0x2b640cb819501f6) (w 0xfc1618cc508e2 0x1d46628da881f7 0x1b2c3ee803f106e 0x217207dc0fb081e)) (q (w 0x202a33ac8610cba 0x1be41f085150b5e 0x5bc34a86971336 0xeb4067835109fa) (w 0xb0c662847108da 0xff4078416f807e 0x5bc20782130e2a 0x1b0c3868b6b0cea)))) (q (q (q (w 0x65c32180fb0cf6 0x137c26d85070b36 0x164c2cf87eb0982 0x138c080820101be) (w 0x111c23640df8202 0xf4429a851b069e 0x230c5a48c630a0a 0x27c430a82af0346)) (q (w 0x37c2fb88f90c46 0x37e08082c30402 0x37c07dc48711ad 0x228c41740df8202) (w 0x5be5cf833a8203 0x1d9441242018ffe 0x1eea109c88b0ac2 0x60c10283ad8222))) (q (q (w 0x242c37084a70426 0xfc4458a1f0d3a 0x21cc32f88328427 0x16641094507921e) (w 0x13042ca8a2d081e 0x1ffa109cc790a0e 0x1394109851b977e 0x1e340888cfa8427)) (q (w 0x20743de87d519ce 0x165451645af902a 0x13d463c8213088e 0x1bac27e84208427) (w 0x13ac19b46158e4e 0x141c3ff84eb973e 0x146e260888b0a36 0x21a43f48cf91af9))))))) (q (q (q (q (q (q (w 0x139233ac8430f9e 0x146e10985a30a36 0x202440884f11015 0x2efc28384eb1b32) (w 0xfcc54444eb8982 0x1e3c1cb85670a4a 0x20c4417882d1056 0x60c2758833104a)) (q (w 0x13ae01f85070982 0x19ee3e08a030f91 0x287c48584a70222 0x13ac01f8c27040a) (w 0x146c28286eb081e 0x130410984e50a0e 0x146e695884289d7 0x200440883cf1011))) (q (q (w 0x1ffc5df87d3075a 0x13ac272817f0982 0x120463042138426 0x31e41098447114e) (w 0xf3e06f87fc8427 0x20aa275c4470e31 0x20c4417878f19c6 0x1b8439c816f104a)) (q (w 0xfc445869d1122 0x1b0e0bf81830f12 0x1ffc5df8b9f066d 0xb8a365c7d10a0e) (w 0x8840e985630bb2 0x1b2c0c986430f12 0x1b8435f84a70212 0x130450f869d1216)))) (q (q (q (w 0x167c3e8840f0a0e 0x1b0c01f83d1078e 0x13942cf87eb0a0e 0x1b0e1f98ab48bb3) (w 0x164c27a85d91459 0x84c2cd84eb079e 0x2b42109c80518f2 0x2aec33d45d9864a)) (q (w 0xfc1028a1f1216 0x1f9c6a68aba8cf7 0x190c33d86570f9a 0x6140cb8ce10cea) (w 0x1fac27586eb081e 0x13042cc8595165e 0x1e2a365c21318f2 0x1eec40087d31ad2))) (q (q (w 0x65c4f488091016 0x18a37bc5a3030a 0x9c33d406383da 0x1bac20781851022) (w 0x18c37b850509d6 0x84c63c84c10d96 0x61410941ed900a 0x1b2e5ed87ba8cf7)) (q (w 0x1ce40cb86430e5e 0x18c34e83fd1122 0x167c4f487eb007e 0x166c10985930cf6) (w 0x189a0f6c80503da 0x1da431b85e50bde 0x196c17c84a51192 0x208c3de8813072e))))) (q (q (q (q (w 0xfc40c8815103a 0xe5c63683e28427 0xd4437c88011012 0x5c425384730e22) (w 0x1b342eb8d210212 0x16640bf81830fd6 0x14145e9840f0912 0x2a5c1f145ef807e)) (q (w 0x1c441fe86f91a76 0x1d41cb84a50e2a 0x17bc3e988011012 0x1fac528840f0912) (w 0x201401f85991116 0x2944207842b0426 0x37c24485950a0a 0x84e63c81ed0982))) (q (q (w 0x1e3c1cb806907c5 0x17be01f8825105a 0x19ee42c865b1051 0x1ef43ea8cdf1801) (w 0x1f6237bc8191046 0x1f8238bc7c11576 0x1c5c1cb87c91576 0x1f4a38cc03f094a)) (q (w 0x1c6438a83fd0d96 0x190c4028ce10cea 0x16640c281970fd6 0x1654528840f0426) (w 0x84e0f68c790982 0x205440984550fa9 0x44e1f9811288ab 0x1ef4409881f0f1a)))) (q (q (q (w 0x1b2e40a881d1046 0x1c76412851b1281 0x11be1cb83f308dd 0x1e24416882f0f1e) (w 0x11bc3c2472f807e 0x250465d8d450f92 0x14c0e9871d0e5e 0x18a42f18c590536)) (q (w 0x147428f817502e2 0xcd423684710bca 0x14e01f878915d6 0x1e6443281dd0c45) (w 0x129431b83970bca 0x1b7446488f11266 0xbe419c86d70db2 0x227427841dd807e))) (q (q (w 0x20b4480882f0e5e 0x12e43dd878903ba 0x2bac0298801081e 0x60c365888b1022) (w 0xa5a029c5a30912 0x1f243e58785072e 0x176440541dd807e 0x179419a429785f2)) (q (w 0x23c438c8637081e 0xa5c36b86d91192 0x35d214bc7bb05f2 0x1efc41687d70616) (w 0x19d425c8801052e 0x168c3f580530fa2 0x84c09a80df0982 0x12241df84e507a6)))))) (q (q (q (q (q (w 0x23142ec405383da 0xbe42a187eb026b 0x214c42a867b0b46 0x14c42c87c51052) (w 0x202a029c2130982 0x12e414bc633173a 0x23243b488110617 0x1b2c6908109094e)) (q (w 0x6ca19ac03f0306 0xc8410481b3833a 0x50c023804d05b6 0xcd422a8d211aae) (w 0x103c24489cd0bca 0x175c2fd85a714a2 0x29442158489139a 0x5a407a8cba809b))) (q (q (w 0x60c3d687dd184a 0x54c08987950326 0xff43478d210212 0x21542a182f90ee6) (w 0x20643e2882910a6 0x175c026883710b2 0x273452885e50bf6 0x31e406f84c100a6)) (q (w 0xfc10981ed0912 0x1f546b4878c809b 0x205440e87bd103e 0x1f8c6a3877c80a7) (w 0x2d720a9c03f10ca 0x4246dc8c7f03a6 0x1c642748a11081e 0xf7a19ac03f185a)))) (q (q (q (w 0xff437c8bdb199a 0xe5c19a87150e22 0xfc616864302a6 0x11b42078718866b) (w 0x247434983511216 0x1f841f9811102d6 0x30b40a983350f32 0x77219ac03f0c86)) (q (w 0xcd43e587850472 0x19d402988010c86 0x51c04c4053985a 0x1d141fe868302d6) (w 0xfcc11c85b7018a 0x1f743ca85670cb2 0x21643e2885310aa 0x30b43218053106e))) (q (q (w 0x65c24485a30fd6 0x18ca029c03f032a 0x2666b0883d0cb2 0x1c644648769052d) (w 0x1f8c0338152818b 0x31432c87cb0f36 0x1c6446487690132 0x21bc0a787e88133)) (q (w 0x26442187cf10d2 0x1794207838d100a 0x65c02989cd14a2 0x1304109804d030a) (w 0x7b42448c7901be 0xc8a029c593009b 0x20043ff87bb05f2 0x1fac0c188110972))))) (q (q (q (q (w 0x1f8c54385d88133 0x3482062ccd505f2 0x3120a3c1eb0286 0x1ef440988230972) (w 0x130404c81471032 0x2663f581d301be 0x1dcc1fe8bdb0fa5 0x201461687bb0c6e)) (q (w 0x364a062c6430cb2 0x1f3c3f4879f0222 0xb9440580c510b2 0x1bdc0f5814305ba) (w 0x6140cb8c2d0c86 0x167c0e987eb0132 0x17ec2eb85d30ac6 0xf4402989cd0bca))) (q (q (w 0x103c21589bb09ca 0x1342cd8a5109d6 0x130463c81ed0912 0x30d2026c03f01be) (w 0x27ac63f405384e6 0x3160968b768133 0x14e16f805305b9 0x51e01f83e902d5)) (q (w 0x11c4239840f151d 0x280c3cc414f807e 0x2e7c0b787610fde 0x33c23983510bde) (w 0x224436b87eb1262 0x141c44586550df2 0x6240c68643007e 0x1fac04b817b040a)))) (q (q (q (w 0x103c2cc804d1116 0x141c28288a70dd6 0xb720a9c4c10b2a 0x57c0c48bd10d32) (w 0x5ec29c8c130c46 0x13842448bb313ae 0x1342ca8505114e 0x54e4028153079e)) (q (w 0x54a0eec2571875 0x14020a9c04d031e 0x1da42108633143a 0x1c44464893312e6) (w 0xe5c27884a505ee 0x2b620f6c03f0ace 0x103c26e84e1012e 0x204c40f882103da))) (q (q (w 0x130440a881d1046 0x5ba0f6c5070a16 0x74c3ff82210d6e 0x63416f87890c86) (w 0x57c0ad817b0312 0x168c44587eb0a0e 0x4b409580c4840b 0x37c10281ec818b)) (q (w 0x6ba095c153009a 0x4b626e84e10912 0x6be2f18a29115d 0x1fa43f084210fc5) (w 0x4d609a899083db 0x2014026812d0255 0x1582095c04d031e 0x1304400817b184e)))))))) (q (q (q (q (q (q (q (w 0x229c375840f00c6 0x1340a9812b0a0a 0x3152096c04d031e 0x4b44024205824e) (w 0x23243b4830a825b 0x175c16e8109094e 0x121420786cd0bca 0x141406283631452)) (q (w 0x1384260815f007e 0x31640884891766 0xe5c5018acb07c5 0x3142d34213807e) (w 0x4ac09680df0ffa 0x1340c7804d02a6 0x37e2cf80c5900a 0xfd2095c5930189))) (q (q (w 0x201c0c3812d8a4a 0x224439c86d702de 0x18c405803f046e 0x222c3f587ff101e) (w 0x31406f812b0b36 0x18e026818f009a 0xb742af804518fd 0x56c0c482df17a2)) (q (w 0xf3c0bd848902be 0x11602680c500c6 0x28440348c530fa5 0x287c37c890b0426) (w 0x20243ff865f0caa 0x3ec402880f0f76 0x13042cc888b0fd6 0x13601f8801008a)))) (q (q (q (w 0x1f4a031c17f02dd 0x1b841fe80631a76 0x103c06784a50e2a 0x8dc1b08ad908e6) (w 0x202c1cb88d701f6 0x1fac40288090ffe 0x137c26085a31116 0x12ac400804509b6)) (q (w 0x2952031c03f009a 0x28a40d780ff026e 0x178a062c1670bb6 0x60c3e940df8132) (w 0x24cc48583f51422 0x202c2928655143e 0x1eec40488070ffe 0x20042608805101e))) (q (q (w 0xfc031804d0956 0xfd4207874281ff 0x1ffc4058525018a 0xe5c27a8183101e) (w 0x20144458c27100e 0x18c28280ff1012 0x130426f8801009a 0x13601f83cf008a)) (q (w 0x60c5cf86c30f15 0x64c0b7406382fe 0x1a4449986d707ea 0x1f4c03a8bdb0d2e) (w 0x202c292823700c6 0x203c3dd88070ffe 0x1fac40084ab100a 0x1342cd85930b3e))))) (q (q (q (q (w 0x138c026859f1116 0x355c004404d808a 0x175c50282dd03ce 0x30ea031c3070856) (w 0x3161838c71171a 0x11207fc03f1121 0x355c16e412b91ae 0x31407585d702a7)) (q (w 0x10ac0c28195060e 0xd842ca8ad908e6 0x61e1a489ab0696 0x6be18387411409) (w 0x1eec4048d4b0fa5 0x1fac3218801100a 0x84e0c281970b32 0x18e062806301bd))) (q (q (w 0x61410985a7032a 0xd244d581870a0a 0x1341e784c10256 0x175454a412b808a) (w 0x61e2af8553140a 0x1e2a109c03f1401 0xd443e9880b0aaa 0x4246ab80eb08e6)) (q (w 0x200406f842b182a 0x6540c38593060e 0x4ac07d8197030a 0x138c02283cf009a) (w 0x614031412b808a 0xf3c063859901f6 0x27a2031c045009a 0x13403180fb830a)))) (q (q (q (w 0x167c07d40638256 0x4ac0268c3700c6 0x14b2026c04509c6 0x7141c540638912) (w 0x114031804c8257 0x188c4f883a680c7 0x17dc24488d711f2 0x18e022804d00c6)) (q (w 0x235c6ab80eb1819 0x10245728bd5030a 0x188c4f882af056e 0x2a541e8848311f2) (w 0x17dc1e78063060e 0x1142718045009a 0x28b42758c96808b 0x25c580404d808a))) (q (q (w 0xfc0b440639766 0x5a601f816c812f 0x5aa0b6c03f08bd 0xfc254416b807e) (w 0x9ce01f84a6830f 0x118a14bc03f0949 0xfc232430b807e 0xcd601f84608647)) (q (w 0xf7a1c5c03f0959 0xfc1f043a7807e 0xf3e01f83dc877f 0x24c21e9c03f07c5) (w 0xfc36f43dd807e 0xf8601f892687bf 0x285a1f1c03f13fd 0xfc44943e9807e)))))) (q (q (q (q (q (w 0x115601f869c8843 0x287a22fc03f0ef5 0xfc3bf4461807e 0x119601f865488c7) (w 0x289a237c03f1435 0xfc5404485807e 0x129e01f8ad2894b 0x2e4a254c03f1a31)) (q (w 0xfc55244ab807e 0x62e01f818a895b 0x2fd225cc03f1649 0xfc44b44dd807e) (w 0x140601f8c0689d7 0x2692283c03f0ef1 0xfc356451d807e 0x154e01f87128a5b))) (q (q (w 0x2c4a2afc03f0d9d 0xfc53b4561807e 0x174e01f86848ac7 0x1d9a0e1c03f0385) (w 0xfc68945d5807e 0x18ce01f87748bdf 0x301231bc03f1a21 0xfc5c34655807e)) (q (w 0x1a1601f8d388cf7 0x22ca347c03f1a79 0xfc4a34699807e 0x1ab601f8d908d3b) (w 0x368235bc03f1b1d 0xfc6c146c3807e 0x1b3601f87608d97 0x226a367c03f0e49)))) (q (q (q (w 0xfc47446d9807e 0xfe01f88988dbb 0x1b7236fcd5508c5 0x13236ec65101ae) (w 0x14ec5c546f7937e 0x14ec15a8b910e27 0x171a38ec33f033e 0x1c964eb8c8f19fe)) (q (w 0x1cbe3ff865b1021 0x176a3a0c7070615 0x196c4134743965e 0x161c2e3465b909e) (w 0x1f4a3a3c3431516 0x1743aec3fd02d2 0x23c19a80230e12 0xf2425e813b17fe))) (q (q (w 0xaec0e281cb0b8e 0xe9400487470cb6 0x22d449f89d71362 0x11dc32886210516) (w 0x12242cb836b0936 0xc0c13b465b892e 0x1cbc1a2828d0346 0x196c312853b0b82)) (q (w 0x29c405f85950b32 0x1d0c2078b2f0bba 0x9de24b8b3d0912 0x190c328891f0fa5) (w 0x68c12d85c68bbb 0x206c4288c091662 0x216c3e38db714da 0x196e395880106ae))))) (q (q (q (q (w 0x196a228c58708a1 0x5a434988cb1216 0x1ec22c3c6510e56 0x1eb43d187a91aea) (w 0x2ffc2c385dd0f42 0x68c12d85c71662 0x36bc32182670bae 0x17722c3c4510ca2)) (q (w 0xcd22eec7a30e56 0x5ac34a870317ae 0x1d6452f84bd0212 0x171c1a283c9063e) (w 0x103c22885990ca2 0x161c2f185dd0f02 0x165c32185050bf6 0x63c0c2880308a2))) (q (q (w 0x1cbc2cc87eb032e 0x11dc2ca89d71362 0x125c59e849b0912 0x164c13b861f0c36) (w 0xc7e5ab8a7084ef 0xc8a13bc277191d 0x124427d4587881e 0x16fc31145dd84ee)) (q (w 0x12442fc85dd0cb7 0x171a13bc80d04ee 0xdc44c945dd938e 0x13445978a7086e3) (w 0x235a2fcc5f709b6 0x17e424486230a72 0x2cbc06f45f98bee 0x63c4c28185084e)))) (q (q (q (w 0x2c54203834b0692 0x8cc49640df8a72 0xbec1a3819b034e 0x18ec65184790772) (w 0x1be41ab86dd123a 0x1e2c3dd881111e2 0x5a434986971006 0x190c40087d30ca2)) (q (w 0x12fc08488070f4a 0xbbc40d423397fe 0x59441d42ef8f8e 0x332c31d82ef06ae) (w 0x1a5447887030646 0x200c3e981690d26 0x8cc20785d705b6 0x164400181f30762))) (q (q (w 0x190c1b885650812 0x164c2ca8bff0b8e 0xd041a187eb0b2e 0x134c0cb8599030a) (w 0xd2438984c10ca2 0x179458a840706e6 0x14e431486230bf6 0x9dc2fc872f01be)) (q (w 0x17e4397864f101a 0x1f5206fc80d04ee 0x1f643ee87e107ca 0x20746a587bc82cb) (w 0x214a119c819102a 0x103c167861903b2 0x99c34985e31196 0x8cc2b1899f0a3a))))))) (q (q (q (q (q (q (w 0x3024321865102ca 0x65c30e834505ca 0x13941e6818508a2 0x29c418f8257031e) (w 0x229c3f589bf008a 0x164c59785950b32 0x130438980df0b2e 0x203413b85f90e5e)) (q (w 0x267206fc27709ea 0x2c444df4165892e 0x37c2e4833f02ca 0x13ec1a68aa682cb) (w 0x9de2c98597191e 0x23c0118b550ee1 0x103c4fb81090362 0x1a544658703066a))) (q (q (w 0x1cac5ff81690d26 0x19443f585c90e3a 0x5a41e987d88363 0x1c2438283fd0df2) (w 0x6c4177c6510616 0x234321880317fe 0xcc0c2818f1b5e 0xdac5838391032e)) (q (w 0x1244244849715e2 0x1fac0b2827708ee 0x16542cc871d032a 0x172432885970b26) (w 0xe9a046c33f01be 0x5a434b88010df2 0x1d7437e41658ca2 0x1c5a0d8c6511846)))) (q (q (q (w 0x20d44218837082e 0xe5c273884884ef 0x21446118844863f 0x212218fc3a7063e) (w 0x1c6420b87c314da 0x13ea1b8c6510cea 0x23440243739a6e 0x25c5078b808773)) (q (w 0xd5c55d87c6879b 0x105c22c82771996 0x1c0c191859707cb 0xf3434986951216) (w 0xcfc32884170b2a 0x63c06f808d0fa6 0x11641dc8bff030a 0x200c1dcc195030a))) (q (q (w 0x323c2cb804c88a3 0x189c299844908f3 0x122419f8b110c52 0x1be41df880089cf) (w 0x111c2df8a328a67 0x182c51f862308f2 0x11c458884e7055e 0x23419f84510912)) (q (w 0x28ca228c0df0b92 0x10d422384490cb6 0x23453780b9086e 0x10de22880df0b92) (w 0x11b4588859506d9 0x37c2e4833f1452 0xee465783b91006 0x20021dcc597086e))))) (q (q (q (q (w 0x323a0b2c1651a5e 0x29440268a331482 0x2c4404685950b2e 0x122419f80df0b92) (w 0x242c1b88804809b 0xdc632881690d26 0x18942c981f11429 0x1c740d183450b82)) (q (w 0xee460480df0b92 0x23fc0044437800e 0x6140a983b9086e 0x54e1dc808d031e) (w 0x68c14785c10c49 0xee4604834502a6 0x2e3c06f85c90e3a 0xee406f85c90e3a))) (q (q (w 0x308c1f2885082a7 0x200448586f90a66 0x19440b486930d2e 0x5943ed43e58fa6) (w 0x5965ff83e5108a 0x13043e983711001 0xfb42e3862109f6 0x16542cb864302ca)) (q (w 0x37c0d1840903ca 0xd0c1a0893b17fe 0x1fac0a982b5055e 0x23419f8197031e) (w 0x37c2e483b9009a 0x1362cc8185032a 0x321418382af1275 0x54e32c880a811b)))) (q (q (q (w 0x2340f08a8b1909 0x5960338168811b 0x5a20f2ca9d0d25 0xff40b2437180ca) (w 0xf9654b83be8773 0x2d12031c4d300c5 0x10de31486270a72 0x5aa228cc0d0a89)) (q (w 0x22840b44479821e 0x2ac37244e780ca 0x6e45f840ab8876 0x884051803b0022) (w 0x1afc0b4816b0446 0x28fa008c28507fa 0x4419c45338c02 0x2ea2008c6e10676))) (q (q (w 0xc943474545826e 0x16460ec84848ac7 0x58c616823910f5 0x1bd4485838a8b7f) (w 0x4f405c87768b83 0x182e37983a68bf7 0x18661f5859d1971 0xfcc51c871f0e35)) (q (w 0x2f9c5f481b28c43 0x362459988f88367 0x84e20b82128c77 0x49609081110249) (w 0x1922327c4170715 0x19442aa46758522 0x1ffc330880a8aab 0x1b7632f880e8d1f)))))) (q (q (q (q (q (w 0x10ca372cd490af1 0xff40b544339836 0x290427d46f38dfa 0x165451686f7191e) (w 0x1b743ff46f58b2e 0x1c4e61e893a8dbb 0x13a238bc5970d1d 0x124436e47198822)) (q (w 0x1d0e5cf87fe8e3f 0x2d9a3a3c4d1160d 0x26c436e475d89be 0x201c27f88088ec3) (w 0x1c043a485cb0ecb 0x200457b88068ecf 0x200c38b84170ece 0xc3c4b281988ecf))) (q (q (w 0xbba187c72f15f2 0xc640bd864317fe 0x20145788391061e 0x126c10487670fd6) (w 0x2c342f2861b0e4a 0x137c4ba864b0b32 0x1d8439785950b06 0x1c7c40686dd0912)) (q (w 0xd5c12e871708ee 0x186c392820912ea 0x192c38f86dd161a 0x1cbc3b0858309be) (w 0x97638b88008413 0x1b7424488030412 0x8262c98595100e 0x1724177c0df0db9)))) (q (q (q (w 0x33ca104c68f0412 0xc3e52e8a6500ba 0xa46301829113dd 0x177218cc3b90df9) (w 0x188c30183b98c7a 0x1cbc2608329122a 0x329c27d868f0412 0x82438b8a2d15fe)) (q (w 0x164c2ca87fd0942 0x19045ef43298d1e 0x5c436e8cab0c46 0x329c073834b191e) (w 0x82438b8471145a 0x1a3c2ca872f0b92 0x16640bd832882e3 0x5c41048ac30d1e))) (q (q (w 0x105c2e4840f1006 0x329c31141718ffe 0xee22eeca3f0653 0x24544eb8c8f0c3a) (w 0x1cbc30086030412 0x2b0c38b85dd0773 0x5c417745dd8412 0x164c50341718d1e)) (q (w 0x134425b84fb078a 0x82438b872f091e 0x13ec300865a85df 0xee4311448f991e) (w 0x5fc24788d70a72 0x5c4177872f0412 0x281a0b8c68f081e 0x10ba177c5830af6))))) (q (q (q (q (w 0x170c6e2448f992e 0x82434784f30a72 0x180444044f38e5e 0x11ba32dcc8f0af7) (w 0x34c422446f872e 0x99c08485dd015e 0xb6c16f80c3086a 0x76c40c8bfb17aa)) (q (w 0x884456822305e2 0x20a46bf87ad0666 0x1b8435f846f0f8a 0x194427f85cb0ea2) (w 0x17240bd81710e2e 0x1344260868f01be 0x2be39786410bca 0xccc2e789451251))) (q (q (w 0x1c5438786e10e96 0x20ac4288397052e 0x5ec0b88651015e 0x1344260868f01be) (w 0x2be39786410bca 0x4242e78abd04e5 0x30e16d82df04ce 0xbac255870b0665)) (q (w 0x1f2442980c3103a 0x9840f980af105a 0x171c11681c5127a 0x164c0c189d702fe) (w 0x18a42cc829b0fd6 0x37c0bd81710ca2 0x179426884c10af6 0x1a3c279865b0c82)))) (q (q (q (w 0x824311872f0412 0x29aa057c68f0b2a 0x1a3c27980af1226 0x2be36e872f0412) (w 0x2aca061c6f3074d 0x2bc3e9868f00ea 0x98668085c682e3 0xc5a14bc4d10e5d)) (q (w 0x256c0d143178b0a 0x2abc2e1862b0522 0x180427d8403080e 0xa5c3478209191e) (w 0x201a148c72f0dba 0xae45ff88030362 0xbbc315841d0522 0x18042998aaf0b86))) (q (q (w 0x323c1f68403080e 0x1c5c397829709f6 0x1b74057868f0412 0xae41dc41b182e2) (w 0x1b7429d89f10c52 0x194a148c2090d1e 0x200c2d784ff082e 0x40c0a78c3f100e)) (q (w 0x9340cc87eb0c52 0x130427182590406 0x101c64782610b2a 0x82438b834b0a72) (w 0x37c2e48171015e 0x1a3c39781a10dba 0x16ba0a7c3970a8e 0x1f4c18681470242))))))))) (q (q (q (q (q (q (q (q (w 0x13ec32583170816 0x82438b865111ae 0x1cbc2c28171015e 0x53e0a785470d1e) (w 0x8240a784c10cb5 0x1a3c39785850dba 0x30fc675881c829f 0x80c3f586970d76)) (q (w 0x9842cc8bdb045a 0x164c29c87e10f92 0x136c27188d713ae 0x17240b880af0ca2) (w 0x53c0d086dd01be 0x2be39782090d1e 0x323c30089691011 0x824397814f015e))) (q (q (w 0x18aa057c68f0dba 0x170c0d186030cea 0x24520a7c4fb0cb6 0xd3a0b8c1a31a1a) (w 0x137c0b8863d117a 0xa44057814f09b6 0x1cbc104868f0dba 0x13ec1f683a6815f)) (q (w 0x51c34b84c10df2 0x20120a7c39702d6 0x2be12e81b1015e 0x5aa0b8c0ff15dd) (w 0x23bc32441b180ca 0x93646682ce8413 0x206212cc4170645 0x200212ec6b7079a)))) (q (q (q (w 0x8dc55a42918b2e 0x11ec06b8334852f 0xbbe12385b68573 0x118218bc7070645) (w 0x2a0c22a43339806 0xf364e784648773 0xd12182c30505bd 0x25cc232446f855e)) (q (w 0x196407f8a208957 0x81c61944f38ace 0x159454a45338e26 0x6843018c708a77) (w 0xc2450a86468af7 0x170e37d84628b5f 0x9121e6c3970799 0x91616e85e31a1e))) (q (q (w 0x111c25880bd0861 0x194e1fa87fe8bbb 0x105c32dc3970715 0x201440088090ceb) (w 0x1f8433a87e48d1f 0x1eea33ac7d90fba 0x63c3e9878b1af2 0x20a235bc185032e)) (q (w 0x253a36ec0af114a 0xb3c01b800d03ae 0x118c33b84a502d6 0x1bce66284611196) (w 0x203c32e86d1100d 0x1c2e2e186d48da3 0xfbe1f883ef0dd9 0x13dc46b84f5071d))))) (q (q (q (q (w 0xfc63a08462871f 0x179c283471586ae 0x1d0c5ff83de8a0f 0x8ec120851287bf) (w 0xb72289c339066e 0xc1c4c484bb0d66 0x322425d471789a2 0x2e545a444b7896e)) (q (w 0x34b40d1457f8afe 0xbec17e866a8e3f 0x28cc24486f685f7 0x58c61286e685fb) (w 0xc3e1cb830e8def 0x79c625804705c5 0x2bc61384608e4b 0x21a426387c88e5f))) (q (q (w 0x12ae25585508e83 0x1ee43e28a4d0f79 0x309c36e88188ea3 0x1d4408881868dbb) (w 0x1184370890b0dba 0x26d20c3cc2708aa 0x66a0f5c54503d6 0x182c2db454585ce)) (q (w 0x1b7603286988c17 0x20d23a8c07507a5 0x20fc41d8839111a 0x8dc4cc4761906e) (w 0x9661ab82588ecf 0x1dbe46e8b890d81 0x1dce26f830d1839 0x118c3bac3250ffd)))) (q (q (q (w 0x12446ac4779815e 0x1dee17c87848923 0x1faa06bc0d702d1 0x1654405477d98fa) (w 0x1e061f983be8eff 0x1e463e9818917ad 0x20321bec37d0a5d 0x6143e9452f96ba)) (q (w 0x31243f587750f27 0x1eae2d287ea8f47 0x1e8c1968c490fd5 0x1eb62fb8b8c8f47) (w 0x1e843e1806501ad 0x205c23c87b90f0a 0x43c36e40d782d2 0x1e860d08c3e8dbb))) (q (q (w 0x1ee626889ab191d 0x1efe60c87a10b1d 0x8261a586010411 0x281a300ccd702ed) (w 0x338440547c1881e 0x1f162fb85da8f87 0x2742026c04d015d 0x19842ec47cf869a)) (q (w 0x11e666284788bb3 0x27123e8c3d117f9 0x1c2fd47db9246 0x10be219842e8bf7) (w 0x24e2219ccc50dcd 0x2f343d146e78cbe 0x1a6619686988fcb 0x13c23f7c34b1b85)))))) (q (q (q (q (q (w 0x196409a44f18cb2 0xcb619684e6826b 0x162a273c32707c1 0x1964356458b8f7e) (w 0x1ab632e86d88cb3 0x7aa122c5e10489 0x198414b41eb800e 0x14ce1868532852f)) (q (w 0x61a008c3270021 0x197c01f4187815e 0xcbc0578338807f 0x178632e869c864f) (w 0x35b2283c6570a0d 0x58c1fb465f8d16 0xa5e192829687ef 0x61a192c1a10a65))) (q (q (w 0x220c0b5418782c6 0xc8a299c065046a 0x14dc282466186a2 0x2140d6822a8a6f) (w 0x1a7609f8dbe8d17 0x208236cc2c111f5 0x25bc32e87cd021e 0x19743cd47bf82c6)) (q (w 0x130c1a347f18f3a 0xc445c144c3898a 0x1f9c20b895c898b 0x36ac42847f38fba) (w 0x1fd6422879510aa 0x1f363e6865d0f95 0x1fe640f865d1041 0x1f522e1c5c31b55)))) (q (q (q (w 0x26241c647d58466 0x68a3fdcc2714b2 0xa9c4104817978e 0x93428e48278f4e) (w 0x98c0b54835933e 0x9d42f142638a3a 0x19dc0b5451d8856 0x17d41078a428bc7)) (q (w 0x1f8c1238786841f 0x18ca41bc7d70f0f 0x103c55d483b848e 0x1ef417c8822907b) (w 0xd5c0b647bd924a 0x12f426c84be9047 0x20fe1428ce489b3 0x11f423f82a119b1))) (q (q (w 0x11fe411880688fb 0x18a2420c3ab15b9 0xeac03f48459362 0x1fe6da84271452) (w 0x5b60b68c65100d 0x202c403837b101d 0x211e4c586328757 0x18e45d781fd0cd5)) (q (w 0xce619c83370376 0x18ca31cc22905bd 0x14441df47878f0e 0x18c436843bf8c86) (w 0x212651a858e8a23 0x1eec3c58d691011 0x2bc100484b9016 0x20ac1ca88308403))))) (q (q (q (q (w 0x3fc3ad8171105e 0x2dc44184395815e 0x2136057882f1056 0x136e26f84db1941) (w 0xc8a427cc631019 0xe5c1d34323921a 0x148c0128ce890a3 0x1be467a809b0f02)) (q (w 0x91c1f989330d02 0x26e2fb89f0804b 0x556231867702a9 0x1f5a340c1d90cf5) (w 0x1e1e61380af0f0e 0xbba429c5d91015 0x265c02242ef87e6 0x216e0028c5090b3))) (q (q (w 0x145a42fc5c91621 0x2aa2434c1bf0372 0x21ae2fa88f90136 0x206a437cd630c4d) (w 0x2afa438c81d09fe 0x22bc5d04427884e 0x83e107886a90e7 0x21ae20083ff0f11)) (q (w 0x2f3a43dc3011abd 0x4ac646487f8602 0xc2095c87f0346 0x1940084031839e) (w 0x16ac28a41cf846a 0x2945b048818a96 0x22343cc42838506 0x22343f048838f2e)))) (q (q (q (w 0x1f8a443c7df0fba 0x5c2444c79b00ca 0x73c22a48919316 0x224e03e87ea839f) (w 0x99244bc23702e1 0x36145144265833e 0x226e52489aa9133 0x1ba618386e9035d)) (q (w 0x12b63f484ad0fc5 0x20b244ec3ed1465 0x28b2450c799048e 0x168c445437f86fe) (w 0x18b40bd838c9147 0xc6e1ab831a914b 0xe343d1811318a5 0x202463e87ff0c5a))) (q (q (w 0x22943dd84c70b3e 0x18aa089c7750fd6 0x6141c640318062 0x33c2089c1130c5a) (w 0x33140b4809700c2 0x22965da8d0680c3 0x22b6153847b0fc9 0x15da196c2390659)) (q (w 0x7843d043c18782 0x16041d280088aef 0xa9c23d803e8b03 0x22ce26884bc88f7) (w 0x1aa413584150ba1 0x291c39887330cc6 0x7f40de85ad0af2 0x19541bc8039001e))))))) (q (q (q (q (q (q (w 0x115435f8cc7044a 0x11843a484650e42 0x9ae27f84ab077a 0x198c26082fb16a1) (w 0x42c007840f0976 0x5a415c8109021a 0xff438382a9012e 0x118c1f883e30ed2)) (q (w 0x20143dd80ff08aa 0x3e316838d08ee 0x2032154c743007d 0x141c3b4840f0c2a) (w 0x131c17c854309e2 0x179c27942b98ace 0x105616a864a85f7 0xdfa278c8d716cd))) (q (q (w 0x261c27d8c8f083e 0x83c26d8916883f 0x150e123814089b7 0x16940638a3b0089) (w 0x28d4590858a8af3 0x29ec4c484ed163e 0x33dc20482de8c2b 0x2dd44ca80eb1aae)) (q (w 0xc1c0228c630136 0xf940b246a989a2 0x2d2428243e580ce 0x136c2fb8d4110de) (w 0x15944bc473199ee 0x1c4417289730c8e 0x7641cb84e90abe 0x157e02b880c89d3)))) (q (q (q (w 0x31c2399cbed1019 0x23d43c5435586aa 0x200403e87d3112a 0x11c4578bff100e) (w 0x18e416d810902e6 0x168c2d288030452 0x163c1a4836a80fb 0x9140048a7b0046)) (q (w 0x91618382d91a1e 0x203c40587e5123d 0x200c3d28807112a 0x10c3e9815917fe) (w 0x22bc011835106d6 0xa6c047824511fa 0x70463885f7055a 0xd1439f81a30396))) (q (q (w 0x8ac0f38185060e 0x68c2fb81c100fa 0x167c1a282ad18e2 0x1cfc2cc85a5060e) (w 0x1f12021c5a3018e 0xb0203ec5f50bba 0x7844ed807d032a 0xc1c1a280c70086)) (q (w 0x21fc2ff8c728087 0x954127824b0346 0x31c2021c3070086 0x1f612a83070b3e) (w 0x68c03e82271429 0x16641aa407d849e 0xd14046871303d2 0x15dc021830700fa))))) (q (q (q (q (w 0x1d942e640438086 0x2154196879480fb 0xc8c139408d8fba 0x355c017838f06a2) (w 0x70626884c10212 0x1d3c1c787070cc1 0x99c00285cf005e 0x105c0e088fd17be)) (q (w 0x13443f58bff011a 0xadc0c78197030a 0x29ec61983450c3a 0x22dc10382030bca) (w 0x203430387a103a6 0x68402183071006 0x17dc664402f833a 0x23618388b70406))) (q (q (w 0x17dc3e985f10949 0x136c28241c197fe 0x13d40e080c50f8a 0x10c4021810913d2) (w 0x276c1838bd50f9e 0x33220e0c02f011a 0xc1c53d85f50416 0x65c0e081cb833a)) (q (w 0x15fa0e0c043005e 0x13440ad81c10736 0x276c16d81970396 0xbc0218307011a) (w 0xbc19f81dc805f 0x4aa017c185032a 0x31c428180570ab2 0xbc18385f718c6)))) (q (q (q (w 0x13d43144057867e 0x68c64681c9038a 0x4ae301808d805e 0xa2c64281970415) (w 0x2a54021808d033e 0x322046c33f0256 0xa62058c4530162 0x13d431540c9855e)) (q (w 0x68c64681c50392 0xb740ad80b10192 0xbc183812b011a 0x10c2ab8686811b) (w 0xc1c02b893b14f6 0x2c6017808d163e 0x2c44bf80070ec5 0x262453d8b1f1276))) (q (q (w 0x10c1838057011a 0x179429d402f805e 0x221449986110b66 0x197411c86950d2e) (w 0x202c40381690a4a 0x22544fa880f0f16 0x1fac4f48bff0fa6 0xbc0218803030a)) (q (w 0x247c1ab829080af 0x22544fa87a5100e 0x27a402b802f1006 0x6143e981850086) (w 0x16744004057832e 0xbfc1478c70811b 0x2f6402b40b18d0e 0xe4c6d288048193)))))) (q (q (q (q (q (w 0x103c1ac83530722 0xe9c1f9877e8257 0x239c34b86f90256 0x2ffc3e98165123e) (w 0x225402b818513d2 0x1e94017880f1006 0x32402187eb00d2 0x16ba017c1970f16)) (q (w 0x16f40d1868705b2 0x10e183825b0b26 0x1b72017c195005d 0x1e2c40487fd03b2) (w 0x15e45487eb0f76 0x83c0c286a911ad 0x6542bd84891276 0x326183802f031e))) (q (q (w 0x130426884e30fa9 0x56e52980ae8257 0x20420a9c1531021 0x2ba0cfc80f0cae) (w 0x35dc1a241c18192 0x54a0e2c0af055e 0x2bec2f881d30382 0x30240218c848383)) (q (w 0x26ac02284fa8087 0x275c2e385830f72 0x73438981c9959e 0x10c1a18c3d057e) (w 0xbc5728597165e 0x203c32b8811060e 0x1ff40578195009a 0x20240ec81c10087)))) (q (q (q (w 0x7220e0c21503a6 0xafc0e68597165e 0x6541a18c3d0e26 0x2bc0178307009a) (w 0x95c5708c5c8393 0x67a0e5c0af04b6 0x72e0e581cd809a 0x65c6bb41dd82a6)) (q (w 0x7a605787ad04f2 0x65c3e686dd0fe1 0x1c340578651031e 0x70410a81e90ff2) (w 0x7a60ee81cb045a 0x1224101cb0f0131 0xa3c2f887ad032a 0x2bc0f4802f171a))) (q (q (w 0x2bc0c281dd0396 0x9e419286668397 0x335c1cc41dd8516 0x9ec58781dd005e) (w 0x77614580af04f2 0x13d420480c90e61 0x32615a85f518c6 0x1c5a0f4c0af0be2)) (q (w 0x295c3fe88050212 0x1e2c32886b717b6 0x1f4c0c787bb032e 0x2faa105c0af030a) (w 0xc42c80eb15ce 0x9d416c81f100a2 0x16540c2802f0392 0x7742e480df0582))))) (q (q (q (q (w 0xb420e4c0af032a 0x232c0e487fd021e 0x1f4c400820b0d26 0x37c2cb86430f76) (w 0x65c0ee85c903d2 0xd14145818f030a 0x99c0e08215015e 0x1340a940df8396)) (q (w 0xd4456341c9833e 0x37e06f81c88397 0x77653e85370f89 0x1fc416588cd0361) (w 0x77438687f90f7e 0x70432881970682 0x9e418a82e504ce 0x25f40c280bf051a))) (q (q (w 0x68c05780df060e 0xa3405781530626 0x67c02681dd81be 0x7a626884ba833f) (w 0x2142122c793015d 0x207440c88150df2 0x26ac06b88350d2e 0x235c2fe84570926)) (q (w 0xfb40e0865113ae 0x102c20383ff0806 0x216c29e849e81af 0x13ec2cb85c7032a) (w 0x176c320863f0bfa 0xb9406b85950a0a 0x9140f480b3067e 0x2dc0c2815b0346)))) (q (q (q (w 0x25f405f83150176 0xc4c0ee830704f2 0x37c14680af033e 0x2bc2cb815681af) (w 0x2bc0ee818501ae 0x43c126847881af 0x65c05740df80ca 0x56e183868682af)) (q (w 0xafa0cfc6070d0d 0xcfc0578345032a 0x2e144908b85015e 0xfdc40241dd815e) (w 0x2ffc3e980750466 0x177c2078195030a 0x13042718045005e 0x19442ff84c513de))) (q (q (w 0xa441ec80af01ae 0x7742c281a3039a 0x29840e641dd839a 0x2bc33e86488467) (w 0x614057424d839a 0x2dac274880884ab 0x95e4028291039a 0x18f412b86870ff9)) (q (w 0x93426084d109c6 0x7342c280d7042a 0x2012119c23304aa 0x1ae44bd880912f2) (w 0x70432886430442 0x6142b2829107b2 0x2bc119825f045a 0x26ac3028746849b)))))))) (q (q (q (q (q (q (q (w 0x95e26889ef09f6 0x1e341cb80690e51 0x95c126881d1032 0x97c2e286870346) (w 0x16142c18233045a 0x85405786510aca 0xf640e680d70382 0x4aa119c1dd0522)) (q (w 0x192c3c68069030a 0x85432886070d0e 0xa441ec80af01ae 0x55c11981dd039a) (w 0x1f745b58d288257 0x1af4485867704c6 0x8b432182210d72 0x18246868345030a))) (q (q (w 0x191c0c784c109a2 0x704328864b177a 0x55c14883d9067e 0x85406b81cd033e) (w 0x19dc1054157815e 0x55c095424d8d7a 0x73446181dd0466 0x934112412b815e)) (q (w 0x55e057833f0ca2 0x10c3c580df0f75 0xc540f78197048a 0x85405782e5060e) (w 0x4ac0ce81cd0382 0x143c23b86168087 0x16ec2a6880709f6 0x19242b285e50b2a)))) (q (q (q (w 0x96c1a2829b0c96 0x37e057833f101e 0x13042688a111009 0x242c4bd888501be) (w 0x82c3dd86930d2a 0x2bc19f818f02ae 0xa440e0880900ea 0x1f4c021812b039a)) (q (w 0x1ba44d3404384aa 0x37e01788fd035e 0x1a6402b810911f9 0x2bc405878b0472) (w 0x10c06b81c1042a 0x35e188857a80af 0x8544fa814500ad 0x1e4c05781970da6))) (q (q (w 0x10e0218153015e 0x134406f80450405 0x12240e2859d0c2a 0x65c10a802f060e) (w 0x1340578185031e 0x190460840578086 0x36342da412b89ea 0x15541ed83bf0722)) (q (w 0x10c2ce88011236 0x8e436e81d3021e 0x1ff43e9878b0ca2 0x2bb44d88730828b) (w 0x51463541578bee 0x24cc35d86f902ae 0x15c3fe84790d2e 0x54c3dd87d313ea))))) (q (q (q (q (w 0x65c02182151016 0x1340578185031e 0x10c2c985f0809b 0x10e0578195009a) (w 0x10c3f585990be1 0x15e0218ab2809b 0x134157833f0191 0x212c62440c9815e)) (q (w 0x10c3f58197031e 0x2bc026833f0ca2 0x54e02187aa828b 0x3ac00d801d0455) (w 0x2c1c4c188b10852 0x162410384fb069e 0x27bc104864b0c3e 0x92c064880509a2))) (q (q (w 0x1340ca814502c6 0x2bc02187eb02a6 0xcfc06b83cb0346 0x2bc02187eb009a) (w 0x6c65481a28037 0x13419f83cb01ae 0x1e4c05780430fd6 0x12d43f5401b815e)) (q (w 0x1362418b7e803b 0x10c3f5859f0035 0x3260218cc28037 0x5aa0a2c0671b55) (w 0x1d940ac840f03ca 0x1794406841914a2 0x23e41b98cbf19fa 0x1224095849113e2)))) (q (q (q (w 0xad40ca80c91006 0x6143e9810f032e 0x68c32880570be2 0xc543dd83110626) (w 0x3122064c0af0036 0x168c37c8807028a 0x3243d289fb0d2e 0x6143c587d3021e)) (q (w 0x65402b880b032e 0x194402187eb0f76 0x1ff4057801b062a 0x724057801b060e) (w 0x10e43c886c8037 0x257a02bc5e308c5 0x2032057c777017e 0x1d402b40c990b6))) (q (q (w 0x1e43f540578036 0x207c51c881a80f3 0xbc2be804c8257 0x13615780d71916) (w 0xcea06bc5c90a11 0x6c19e41458036 0x55e2e4827a82a7 0x20320e0c5c90869)) (q (w 0x6c30841c58bee 0x73600d86128393 0x20320eec4231019 0x10ac40641e5885a) (w 0x80e2eb880c83df 0x16c2104c01b0b6d 0x6c2d9420b8036 0x91600d86348467)))))) (q (q (q (q (q (w 0x16e2125c01b066d 0x6c1ee424d8036 0x95e4cb880c84ab 0x26f212dc5c912d9) (w 0x27b4406425f8b92 0x9e6375880c84eb 0x25da13dca431019 0x1f3c40642998b92)) (q (w 0xabe2e48acc855b 0x3fa15bca691019 0x6c21040ff8036 0xb2e00d84548583) (w 0x1182188c01b08bd 0x6c23143138036 0xc8e00d8464862b 0x2032192c01b0909))) (q (q (w 0x6c252432d914e 0xcee43a880c866f 0x2bc219ecb331019 0x172459143418b92) (w 0xdae2e48afe8687 0x2bca1b9ca711019 0x17245a6438f8b92 0xe6e2e489dc8727)) (q (w 0x2bd21dfc01b0951 0x172445543db8b92 0xfde00d8bb487bb 0x2032203cbf31019) (w 0x1724595440997de 0x10665e9880c8817 0x2032210c5c916f5 0x172424e4423965a)))) (q (q (q (w 0x10b62e48b268857 0x62a21ac5c91851 0x2f44406418b8036 0x115600d84b888a7) (w 0x203222bc9071019 0x6c26e445f929a 0x118e533880c88c3 0x94a232ca3b1019)) (q (w 0x172461942538b92 0xbfe2e482fe890b 0x2032220c5c90881 0x2b8c40644919672) (w 0x127600d85528927 0x2032252cb591019 0x313c40644a99922 0x12e639f880c896b))) (q (q (w 0x18ca0e1c01b0385 0x17d440644dd8036 0x140e47c880c89d3 0x1952284c01b0c6d) (w 0x6c617450f8036 0x14ee00d867a8a6f 0x1a1229ec01b12ad 0x172449d45538036)) (q (w 0x15fe00d8d6e8aab 0x181a2c2cdb31019 0x6c36545898b92 0x16c600d86cc8b1f) (w 0x1f422d9c7ef1019 0x343c40645b58b92 0x116022880c8b6f 0x20320b7c01b02dd))))) (q (q (q (q (w 0x36d440645b98d36 0x14e029880c8b77 0x20322e2c5c91365 0x13b4406414d829a) (w 0x173e2e4871c89db 0x422ebc5c90eb9 0x6c10940118036 0x14862e485208427)) (q (w 0x1d1a2edc5c91609 0x172438945df8b92 0x5c600d81708bc7 0x2032247c5c9091d) (w 0x1f1440645f19a7e 0x17de48b880c8beb 0x20322fec63b1019 0x172421745f98bf2))) (q (q (w 0x17fe2e4897e885f 0x1bca301c01b0ded 0x6c21946058036 0xf7e00d83de8867) (w 0x1c52289c01b0a25 0x6c30546078036 0x182e00d86de8c13 0xf32255c01b0955)) (q (w 0x172433a43cd8036 0x7ae2e481ea8c23 0x1c2a309c5c91685 0x17242c546158036) (w 0xfc600d83f08b17 0x26da30bc5c90ec1 0x17245b2461d8b92 0xcce00d83328c57)))) (q (q (q (w 0x14ca2e1c01b0b85 0x293c40645338036 0x13662e484d88c67 0x20320aac01b02a9) (w 0x2164406407f80fe 0x1316262880c8c6b 0x20ea31bc01b108d 0x6c1dc46398036)) (q (w 0x18ee00d876c8773 0x1642177c01b05dd 0x6c56445918036 0x26e04d880c8c7b) (w 0x203231fc8411019 0x6c19c451d8a3a 0x73e00d81ce8673 0x1a02328c87b1019))) (q (q (w 0x6c44b46558036 0x197600d88908caf 0x2032107c20f1019 0x279c406466190e6) (w 0x19d600d88a48ccf 0x203233dc5c9161d 0x109c406467d9132 0x15de2e48576884f)) (q (w 0x9aa031c5c900c5 0x6c007426b8036 0x6e2e484f0801f 0x203220fc41f1019) (w 0x15e440644db89b6 0xd562e4835489e3 0x67a058c5c90161 0x40440f419f8b92))))))) (q (q (w 0x201408988108203 0x1d041cb851a8af3 0x1b3c139838b0772 0x15e418a8411100a) (w 0x68c3b989aa84e7 0x12243a182730972 0x103c315818502fe 0x840d68ad71346)) (w 0x42410280050006 0x4ec2cf85a5018e 0x2198aa 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(7,295391349904656758128430140495994357489686),(8,15975173128199684218894),(13,9335169526509531103347),(14,9187347846801613226030),(16,7932942221043901390983),(18,8620558934520489934484879507070990),(19,10604224575),(20,990912328102273181),(23,139102583791803),(24,75264635254997320633229446),(31,76472675203001665288912952),(33,9150666003643397316657),(34,995415378846400626),(38,9335174029558597247157),(41,6936818041063652671602),(42,15717511525130361974661126),(43,355818458577100826),(48,14352854951277132693521),(49,1040453024387145843),(59,23575750664013640577925126),(60,79724190720046),(62,13651644583309495656498),(63,8670960626972531286130),(68,118209916428351),(70,1925198),(71,117658348617879),(72,1058466323049701515),(75,1288063580369010710),(76,7969961829223145652376),(77,1139547609419292786),(85,28110587807869520008265734),(87,4746626127258277433900390650372234),(88,5132063720527541265758797054705779),(97,24181431311156688969744398),(98,626472622282310626644432740504),(99,1859759),(100,8486470661086043594866),(101,1103480874954039442),(107,15705333875),(110,3172948079714691530758),(111,626463554305434153775871017116),(118,105562915332159),(120,1288079525166702606),(125,12953436223),(126,1135043461982617789),(127,3383358),(128,8855301948774091194429),(137,8389353535),(145,1824007880823758854),(146,58035412769258448464633883),(148,1139531115805270173),(149,886437612163849164542370693178),(150,911196412063923903318952042561),(154,37783101309053562094321711),(160,68723839295536),(162,1441187619047669808),(163,264946977058585755172072538126),(165,136347831410803),(166,69823546729544850863652978),(167,534822439094622209959486767118),(169,1441187618913452080),(170,927820692236525594),(171,98968060182643),(172,113259361591311),(173,76473192036149335736828076),(178,10551893428619366809617),(179,995413729243398294),(180,1288063580368977934),(181,1288063580369010702),(182,12618608887587232473170),(183,11807033183448947212336),(184,35738289111088),(195,539799892430658709600728449055),(197,4243233078742872473638),(205,222104838832168),(207,5132046387552089907998960790126707),(215,626463553456856899838322901138),(216,10551816859179364335633),(217,5111642646223656232253288860467334),(219,36574175471422335386771481),(224,981901281160478835),(225,481918149437308975),(226,139104933027954),(228,1693419988130267224),(229,936862531476611143),(230,1693419988130267192),(231,292768063793913873),(238,120410819158130),(242,120410684416114),(244,139102919475354),(245,8670811975195317854323),(246,7342856270845887489854323978526750),(247,118211661160562),(253,63145794036037720617211347521329856569),(256,11807033205445018239024),(257,134704335839346),(258,7932942221043364503687),(260,1657386792527724592),(261,1657386792527921232),(263,1139547609688113266),(264,986407079811612875),(265,4243165518152533000218),(281,1657386792527921200),(287,10603864127),(290,1711436585663037500),(292,33851841631294956146851856),(293,1441187619047702584),(294,1657386792259289136),(297,6936786512017298972735),(298,34086941016078),(299,986406529451376754),(300,103367400792108542871592982),(301,1117027412326383731),(302,86446239720617420114878486),(303,9298280537014675341427),(304,626472924403049029917168238768),(305,86446239720617420114878478),(306,1080969475833340048),(309,20605366681673887102344423472401563686),(312,4206091864026900660247),(314,1017933926604423282),(315,7018337710537631101633530939990094),(316,9298276030116244635762),(317,1139547610761887858),(321,4316799350065512660998),(323,297140974715081595626671513649),(328,1974350),(331,4169432579004432842799),(332,9335169523761758765171),(340,5132063714481362479017583337545790),(341,2361439975203838165016),(342,1139542662825287794),(343,8043753311868605218931),(344,136901614207129),(345,1139531116141191322),(347,1121528813870293106),(348,2810231490349921575905628870197388942439333917),(350,136352328261784),(352,544999332492329016),(357,3539006),(358,11584825526706189361181),(359,1414163272302936090),(360,1414162721943142426),(375,13577312604387052888081),(381,37783396492999086156791868),(382,9187514494833112236232),(383,626472622134709627167352127603),(386,869297543829495962),(389,1540279456911376406),(391,3225274543752966592563240613109839),(392,3440702),(393,3407934),(394,3506238),(395,1932092074401251350),(396,12359674347842902867985),(397,284757342270103324890753482774),(398,83571004612695),(399,827014676889565655717609332750),(401,3473470),(402,32438948806682),(403,1441187619047702576),(404,75264635318065312367788238),(405,12618090910408166268998),(406,124259646742642),(409,522480784197009458),(410,1540279456911474710),(411,34086941048854),(412,960756330244797690802749292604),(413,986407080079966322),(414,9335174018015335997554),(415,139104932995265),(416,8117553798412569755763),(417,1135044009322422387),(419,222656742391880),(426,626472622134709627167687671923),(431,7674777890850203615367),(434,1040450275608510671),(437,981902930294153331),(440,10551816859179364302865),(441,9003029041347177382002),(445,13577348635934797389872),(446,36271648864106050285371436),(447,8486475169637500330190),(453,1558295504352788506),(454,16912728127),(455,1058466323318284403),(457,9335169523211465982067),(458,614090803521092522911132483632),(460,136903627784342),(461,9335169523761758806131),(466,990912328303599755),(467,1504246261309063182),(469,13577920662914649129008),(470,85768014127131),(471,164378196393990),(476,35738289143864),(477,1630361895557636173),(479,3383355),(480,37480722275687667310362664),(485,1121502422705234089),(486,3984978655114472964138),(487,1504246261309063238),(489,1504245711217672206),(493,1121516718302773363),(494,9187460451637516640371),(495,5030567478076697605108948458004494),(496,562985691710357533),(497,4612231017210124419128),(498,6775032974612055878588699829854225),(500,1288061931101593622),(503,1837530776011939919),(504,396364600662540310),(506,13577884615420161097793),(507,1441187618846318617),(508,116562259992721),(510,3547423),(514,14228791441),(515,8338914727845094899826),(516,1017933926738862194),(517,623997044287575771271648575603),(520,3514715),(522,9335115471767922434203),(524,1121520564580032626),(525,34759827421229969580310534),(527,8892366592403075424370),(528,842269347921617011),(529,8338914712448710787186),(531,986406525491798130),(533,9298280537015010918515),(534,134705007009907),(535,7896161342677838839923),(537,1441187618846343197),(538,121510196109427),(539,9187564034978970435768),(542,921139219441970303187357696050),(544,626472622134709627167352168563),(549,986407629500252314),(552,8855486620552029077654),(553,846779544618819698),(554,522480785270915134),(555,1139547610090455154),(559,134152365400178),(560,35738087718941),(561,986407080079450226),(562,1099002568590942322),(567,1121502422705283248),(572,1288061931101593614),(573,76472675203001115533099033),(574,4464512927989814886425),(575,12618608822715979284559),(577,136903762043084),(578,9335169523759611019379),(583,569518312498392242719450267763),(584,1121511768487010418),(585,1017928976990093426),(586,136903761952921),(590,32989308665882),(594,1049459124130234482),(595,1504253408134668358),(596,986406529921523826),(597,481939041164967978),(598,623994321178661605931961794590),(601,8855148803289835233310),(602,986406526230118514),(603,66499000698567076326113426),(604,1139534963089514610),(609,1824008982483238941),(610,1139531664957284466),(620,8080637785666051260531),(621,1139547610426310770),(622,35738289143856),(627,562985690770694173),(628,1139547609687883890),(629,4464634545523806371902),(630,9335174018565024186482),(631,15436898511),(632,1098999819543109746),(633,4612208498113751007292),(640,12323478996806590398478),(641,1139547609419415666),(643,4612231017211466842174),(644,4243233078743140909098),(647,279249568330498086),(648,113648177664781274600841272),(649,117277610963797497260507153),(653,9298086840439994327101),(654,1017931725836279922),(656,1044962120431878259),(662,4612231017210392854588),(663,842266599142613106),(664,297139463225581012236298698758),(665,19647332235244682319446033),(667,43433863667734),(669,32989308600346),(670,2914878330610391531537),(673,563012080190840849),(674,14905261979072161218600),(681,355818457503285265),(682,846779546363838579),(685,130305953980587),(687,1139547610694828146),(688,37783101309046415067316241),(689,62126769537071),(698,33853944816841031007174696),(699,1139513521807401075),(700,16913219647),(701,9335174029561348718773),(703,931005871798895159290219675704),(704,8117553798961855684742),(706,71032878391039900127920242),(707,1540347076876484630),(708,1139543209829310579),(709,8855504637148823773299),(711,62266542610603328636444694),(712,481917599077490714),(727,1139540460647653546),(728,35737886384145),(729,9187559539076192968818),(730,1067473522573025395),(731,124255217016946),(732,8634067138824910782578),(733,990912328974811250),(735,11142342353119804121105),(736,1508755908451713050),(737,34155954825249060804501518),(738,103915862507635),(743,1121528811319795827),(745,4612194984015730008106),(746,4612194984014522073136),(747,1139547061341495411),(748,1441214007528095791),(749,579422134970316159343226077299),(750,121510397894811),(751,626468390119487666072776704115),(752,4464621029226359275576),(753,846779546699382899),(759,563012080190840879),(760,76473745587107379573063794),(761,492749638781132747008986451359081129410600),(762,1139547610090717298),(763,1139547610493419634),(764,1139547611097440370),(765,8634062628076712550547),(766,76473745587105728291856498),(767,134702188085363),(768,6936818032266620067982),(769,11806208973589243486237),(770,264937304471315608136696676370),(771,3800425643785434152982),(772,34156139261164601313984526),(773,409861653031788558),(776,7018293144695921463842028973703194),(777,8117553798412234236019),(778,32342566113845914806902846),(779,7505070978810781986970028349177906),(780,8154397743114857177230),(782,842266599142604915),(784,2454451368833296762613055762251793),(791,120410617364555),(792,136353804386393),(793,1121520566325100658),(794,8154429267762761384050),(795,8855220860884947025980),(796,508942496182009873),(797,34156139261156903927382064),(798,14020088509751939129436),(799,8670956121169920614514),(801,927828394320977935),(807,12765664862997775466522),(808,869297544567668850),(809,13577884615423382650984),(810,481918149437284378),(811,508942496181977135),(812,4612208498113751253054),(813,12765628834200420999194),(814,8855220860884947025976),(815,931005871798913197877985361976),(816,71031291772857637833588850),(817,213856219643910),(818,117657945956491),(819,986407080079573106),(820,218254266155014),(821,213308745809960),(822,14794797700057878093900),(823,222652312666118),(824,224851335921670),(825,224853617901608),(826,6490532023206920968054153402327046),(827,3514655),(828,3547451),(829,116010557792371),(830,76171477238713925323776114),(833,3547409),(835,8633923006042299809964),(836,15503441983),(837,6494042137350383067271),(839,104580717454789895864901658),(840,3383583),(846,986391134678147211),(847,216057524879400),(848,3186983),(849,220455571390504),(850,1914089222441812010),(851,990912328437547147),(854,4464621029225822404656),(855,32038452888361113923944458),(856,17531121683048928624328710),(857,136355885244595),(858,118761216123083),(859,1288135601602150459),(861,3481903),(863,3547439),(864,9335174029561080512725),(865,10551929455767118389273),(868,1080981022718935184),(871,856725237389638869256136818714),(872,13873068562588591915064),(874,100949254004974105169363023),(876,9150454358104304099480),(880,3547457),(881,264950301641537240492568870991),(882,307042983687456023622700843014),(883,11806461178467313852433),(886,224306009833544),(890,1121528812863676616),(892,3481935),(893,3514703),(895,3383639),(897,3449175),(899,3514711),(908,15827788350986566361114),(909,12322906976431257542726),(911,9187451436740136829100),(912,3481959),(914,6899915547366716153995),(915,3383659),(917,8486430102296889712670),(918,2974043),(919,27918860446),(921,1017933926738837618),(922,15053101672080754696236),(923,36573880323514957748928556),(925,932356183070220359),(929,136352327991353),(932,3416435),(933,3449203),(934,96215656964205),(936,12322780866295170981919),(940,1053958323832209555),(943,3088753),(946,128658296430691),(947,111225787599529898595065903),(949,1139513522210095258),(951,9335174029561080455375),(952,94909310753730187271462938),(953,139101979762861),(954,12885418031),(955,8634062630277010899082),(956,28724166703),(957,5756032738067560767504),(958,917550),(959,1892464),(960,12322933991431280402446),(963,8855301933380122673182),(964,1080969473349263407),(968,117658348658711),(969,1581086),(977,639039),(981,1695790),(987,1053957225595887754),(990,1135009371148263485),(992,8634067138824441004115),(993,10604118079),(1005,1053963273782313099),(1014,8633787858466026315806),(1017,7505105637502890508614596360028190),(1018,6774919088359793276237139554197518),(1019,1035942827086372998),(1021,134155183833151),(1035,1139531664017686696),(1041,12618036865563303231567),(1043,9150422813657874776121),(1051,8855301933380122583070),(1054,12766097227253968789533),(1055,14905532195049669197853),(1058,136904768585912),(1060,1080994218402054316),(1061,594281946773462707135102566431),(1062,911198831170329078187952701488),(1063,1139547610761625714),(1065,1441283826516459567),(1071,9298280541962477576307),(1076,1612345298024603689),(1077,941366134459211823),(1080,8634112156672665083962),(1083,14832836817),(1084,9150233644884560453681),(1086,2629919),(1088,7343118675746135497015423893323846),(1089,7505070978808051422927532427984912),(1090,3449209),(1091,7505070978810781734718419558088734),(1092,8855148803294063091727),(1093,12886327359),(1094,111829881547431942942285874),(1095,83022926962826),(1097,79724190687278),(1101,1058466323519693010),(1102,136903963369553),(1103,1441214007528063023),(1104,8633940996796946661425),(1105,15503720511),(1108,1523775),(1110,299615645461887267889878343702),(1113,139102919409818),(1117,842269349062525062),(1128,3099395317540793450536),(1130,121510733422799),(1131,16980353224),(1133,1302592),(1134,14228791503),(1139,36573216146140614382264334),(1141,10604486719),(1142,26599578134329822517215302),(1143,139103053766856),(1144,3416445),(1145,842260551895761030),(1150,1139516821147631770),(1152,102815008776326),(1153,986391133402873998),(1154,842269348257251467),(1156,3383631),(1157,3416411),(1162,1139547611097399480),(1167,26599578080276728162492430),(1172,8486340029205837258813),(1173,9298212941231439749181),(1177,3481969),(1182,7084382987553988771984),(1184,37783211921949166332772408),(1185,986406530055766216),(1188,102816753819802),(1189,8633918497494601515146),(1192,32340684347767820887670790),(1194,91277847263391892178780174),(1198,13651153631026661179442),(1199,986391134678106271),(1201,9150639005139001606187),(1202,990912328639144095),(1205,986391685037899935),(1208,990912328639144083),(1209,3481963),(1213,3416427),(1216,139102985756733),(1220,1139544860908855483),(1222,1080943079768596527),(1224,14020088508102268911676),(1226,118211393167510),(1229,3449191),(1232,7084252354570109820987),(1237,14564384972),(1238,968389382498336903),(1240,16711885004),(1247,14832853192),(1249,8634112159971199967296),(1253,864792845294567576),(1254,9187577558973267247304),(1257,9335151511563212128460),(1259,16174973137),(1261,869297544030929050),(1263,990912329109119178),(1268,11678236735),(1271,139104597270716),(1272,136905573990569),(1273,79167991570447),(1274,95667175546895),(1275,120410617782426),(1276,6973675491067398676618),(1277,10551929457416385806361),(1278,14564294809),(1282,1139516821147631786),(1283,8634067138824709456076),(1284,11806479192865823457309),(1286,13356005721448725102666),(1290,134702725243050),(1298,139104597409992),(1300,118761685926023),(1301,62870636635062723996123271),(1302,8486475169637500305608),(1304,9187577558973267239112),(1305,136903963369680),(1306,15906570445),(1307,75264487744112722557165768),(1308,13208413754460270772294),(1315,37480832969660159670714408),(1323,10551893428619366842385),(1324,12483543103),(1329,23879015370797896071069710),(1334,104576695564619044209549341),(1335,119861331779735),(1338,36574175471422335386845231),(1340,86441553801714655652192281),(1341,1139540462862344379),(1353,1139544860908806301),(1354,1139544861982597307),(1356,1666466560019808338),(1357,198463056855046),(1359,284758853980834210783664201807),(1360,972895731106144394),(1365,76473745650166570851860680),(1369,1974318),(1372,711653963477475462),(1373,12765709898993713274909),(1378,2744641),(1379,936862535235256395),(1386,7600923328665922953231),(1394,1139516821147566234),(1396,1918668573440592896006),(1398,139104597401805),(1405,128655343083563),(1406,1058452027854921882),(1409,120960977158219),(1412,139100906021032),(1413,968361341193699466),(1414,1139544862318362829),(1421,284744042610167870445854998534),(1422,616564265785070719723181252782),(1423,1139547609687875765),(1431,1974499),(1432,130306826453197),(1434,139104060399804),(1435,986403230916870298),(1437,1914087023150121030),(1439,869297544769167533),(1443,921139219441970303187357958226),(1445,1121530462131069129),(1449,1842034374364004401),(1456,2140056527769685803014),(1462,12618090910408166268950),(1468,1080981022584717456),(1471,1139547609419415733),(1483,134155586912370),(1484,120410953375858),(1485,134154512908402),(1487,136349642924089),(1489,131945757810705),(1490,138542827675677),(1493,119853948723275),(1494,11806479223652350410805),(1496,129205167022126),(1497,14832697501),(1499,1819489987075645487),(1500,986403780672577695),(1501,102816485294234),(1505,981904030141407378),(1506,124259378307186),(1507,139102986346675),(1508,79172421034033),(1514,103366643761299),(1515,117657944973335),(1516,1892430),(1517,10551947471814895312910),(1521,15975159617400802197518),(1522,6604650535400697315462),(1524,9298023808193931911324),(1525,8486470663288824971398),(1531,986402128519151755),(1533,31131758528153741401669642),(1535,117658348617751),(1541,1695856),(1544,1121530462130905240),(1547,9150666052579047956630),(1548,1080994218401956011),(1549,986404327542382734),(1553,12322888959833724805134),(1555,12886196287),(1557,12175837419852752576522),(1563,1253439),(1564,1253440),(1568,995415378779332754),(1569,9335151508261589835914),(1570,9335106460720444039306),(1573,833262149740863630),(1574,968389380350853254),(1577,1302544),(1578,968370137823658119),(1579,950362337122140307),(1583,1925232),(1587,129198455382087),(1588,11678244927),(1592,9335151511563211866284),(1594,124258908258418),(1597,102816350888050),(1598,1433712),(1599,7969961829221736317074),(1600,788223404620783751),(1601,1378133375638200343),(1602,1139516821147680944),(1605,1139547610761617589),(1607,132505916866772),(1609,11585037196439035723823),(1610,990912328639144093),(1612,9187460452737296728210),(1613,13355929156955920621615),(1615,116010960453811),(1620,1139516820946280621),(1621,1121514518809747640),(1622,1103511113872875695),(1624,113260301246479),(1625,113259361722383),(1626,121510733488343),(1630,1433702),(1632,1892398),(1633,1925166),(1634,516155),(1635,13208386729564038815782),(1638,7121154843320854896670),(1639,1823999081979174918),(1640,1765436345381347334),(1641,13355924648408021327914),(1645,1139540462795235515),(1648,16174530623),(1665,13872496542763753201720),(1666,891425031574052344718489354278),(1668,1823983689688825871),(1669,1053939631262097546),(1674,120960239370393),(1677,19646963250823612227272719),(1678,9298023808193999020188),(1679,842271545871089778),(1680,76169411027718040785748122),(1681,1121524412400894064),(1682,79169199677487),(1683,936862535503691847),(1688,136904834941030),(1689,104576695600647841765384221),(1690,102816485367922),(1697,136905573605465),(1698,9298239962829606625341),(1707,981871590655615111),(1709,10552519508142810587167),(1714,1121516718302814411),(1720,9335151511563211907253),(1723,1080963428250927248),(1738,6774938895399978805198602399047727),(1739,932332544376094859),(1741,1425471),(1747,708177872841365309530366246959),(1750,36574286196933771584536624),(1757,8117553796213210980506),(1762,139102718132424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5c1c5872d0a9d 0x9ce3d18809100a 0xe5443688791061 0x117c2f282730582) (w 0x8ac2b281d305b2 0xcc02c81c707ae 0x26ac3a180230ee6 0x122427c848708ce)) (q (w 0x168c2cc810908ee 0x103c2cf8003076a 0x54a011c5a5008a 0x1ffc402871b158a) (w 0x8b41ca87a31012 0x192c0e885e505ca 0x1dcc51a81a30c8a 0x305c3a183ed081a))) (q (q (w 0xd441b18017057a 0x8c23984ed09f6 0x1b240e080450972 0x16640638205000a) (w 0x4ec2cf85a50b46 0x5fc0c2802118aa 0x5e04280e90306 0x201c4078dad1015)) (q (w 0x205c2f2868b045a 0x8e63a8b9705b2 0x13fc40786211015 0x2024403878b100a) (w 0xfc02140338f46 0x1784418404382e2 0xcc021882b105e 0x1641eb85650046)))) (q (q (q (w 0x13e43a189ab0ee6 0xe641a8847709ea 0x81400b84751452 0xed42d18599018e) (w 0x315409d80030b4a 0x60c0bf81850b3e 0x34742aa401781d2 0x702011c22b04ca)) (q (w 0xf5c4d540338d92 0xcc51484f509f2 0x8c0f080590b1a 0xed42cc8205000a) (w 0x842cf80030b4a 0x5c04281850306 0x1e12010cc550276 0x1e743cf87950572))) (q (q (w 0x24ac28d8d45048e 0x104436781710772 0x19f418a840f0d92 0x1c6a011c5790e86) (w 0x202440083970b82 0x148c3294033900a 0xca021c29b0c52 0x2274207847306a2)) (q (w 0x11401183990912 0x5fc0c180170042 0x3a40848205030a 0x167c2d28599018e) (w 0x74200bcc550276 0x13fc66940218056 0x114c45d82de8047 0x131c38c83148057))))) (q (q (q (q (w 0x5c47940338226 0xa5406640598266 0x304082844f02ba 0x315c62640c188e2) (w 0x7bc06040cd8452 0x3060738c7b08a6 0x39c0bb80170199 0x33600b800900b2)) (q (w 0x57c0d9864109e1 0x61400b8b9912ca 0xb7c17184210102 0x39e02c80cd03ce) (w 0x1ffc3c586391015 0x15e40d981790b32 0xb8c0738081030a 0x3340f382df05ca))) (q (q (w 0x54a00bc01700b2 0x194c12387450dc2 0x202c29281830f16 0x203c3a187ff100e) (w 0x31c0d18c4b0bfa 0x38c0c285a50b46 0x16641728bbb0842 0x5c18689050102)) (q (w 0x16406681e705be 0x1665cf8170802f 0x20619184ff0d49 0x33640483cd1001) (w 0x9a464982890665 0x331a073c2cb0cf2 0xdf411941058a4a 0x16ac59d41138412)))) (q (q (q (w 0x208c1ab88ed0e0a 0x257a0a9ca9f072e 0x111433d842f0452 0x1d940a9415d92ca) (w 0x202c2d18809100e 0x1e8c23b85990b3e 0x5740a9c805082e 0x200c017888b184e)) (q (w 0x94a0aeccc50ffa 0x5c61383070796 0x2c7c244815c82bf 0x57666287fd09ea) (w 0x10bc0bcc229015d 0x10843bb85db088a 0x122463481c78b3e 0x5742bc838d0276))) (q (q (w 0x1e8c1ec8cc50ffa 0x54c09d81c682bb 0x1e8c1ec8cc50ffa 0xbc61341539006) (w 0x54c63441c7871a 0x54e66287fd038e 0x32141168dad1979 0x179412d85650526)) (q (w 0x1f0c61387fb14f6 0x13d46cd8017071a 0x1ff40ae880f02a6 0x32f20a9c477198a) (w 0x32b40e988090102 0x29ec12d8565142a 0xd1c41f415d9312 0xbec29584cb0992)))))) (q (q (q (q (q (w 0x202463e81bf0c7a 0x1da40e4859f1022 0x52c1f180ff0eb6 0x1eec23b815d1022) (w 0x576407815309ea 0x11dc1f1848b173d 0xfa0dfc80f02a6 0x6fc408848b173e)) (q (w 0x11dc407815d0ffe 0x576244815309ea 0x27d430585811009 0x7460cb81850fa6) (w 0x4242df81d30c39 0xb2c02b880b0d7e 0x1fac2d088010b2a 0x74400287930f16))) (q (q (w 0xfc4084205832e 0x8143ff8743037e 0x1eec23b89ab0916 0x203c0ae815309ea) (w 0x6c408403f8912 0x11dc0db81bf1016 0x1224407815d0fd6 0x1e94243803f100e)) (q (w 0x2c200dc9ab0916 0xe4c3b983070bae 0x4340858b608163 0x1f4c3b281b10b9a) (w 0x1d2c40581850b26 0xc4427582a10cee 0x20440a583e3062a 0x7443c5800b0162)))) (q (q (q (w 0x1e9400d87ff032e 0x26ac24584870902 0x13d416187bb08ee 0x203c0a9815d0fd6) (w 0x2e01f88070912 0x122424587430771 0x1eec175832f02a6 0x27d200dc00b0ffa)) (q (w 0x200423c803f8b4a 0x65c0c286b70fa6 0x54c3dd83150cee 0x6c3ff800b0ffa) (w 0x6e4ef83408017 0x822058c2e509b9 0x135c1a0410b9302 0x1e2a086c34d0746))) (q (q (w 0xbbc5ec415d8326 0x202c2b282470756 0x235c3c585d70736 0x126c24c89fd0326) (w 0x6c60a980ff0e72 0x5bc12382350ef9 0x11520dfc0ff0dae 0x164c58687650bca)) (q (w 0x20220e8c4df0b2a 0x74c01c81130a12 0x155433785650afa 0x1540cd80950c96) (w 0xa7407b82e505ea 0x202c123817109ba 0x2c7c0d181b503a2 0x183c4d884df0ee6))))) (q (q (q (q (w 0x1ce433f8417037e 0x1eec195801301fe 0x2db40d887a501a6 0x20140a983150e0e) (w 0x256005880308ee 0xa8c07a805502a1 0xbac08b843307ee 0x1a3436b80950ffa)) (q (w 0x1eec195801301fe 0x2db40d887a501a6 0x20140a983150e0e 0x314c005880308ee) (w 0x1c1c5b681b117fe 0x20144018477062a 0x2ffa02ac1530016 0x1ffc04ac195030a))) (q (q (w 0xc543838b6d00aa 0x200c0a98477100a 0x27f43d240558016 0x203c1cd847b0b6a) (w 0x1344005880302a6 0x2e8c19340f580aa 0x11fc172878b0b2a 0x2ffc400864b0306)) (q (w 0x26c424d8d650b6a 0x11dc04a87ff01ea 0x1b5c02a84d10036 0x200c18a870701fe) (w 0x200c22e81530016 0x3d446d40f78016 0xe6c2da89fd17fe 0x44e005805509a2)))) (q (q (q (w 0x1e2c3ff8093064d 0x6141e783d305ca 0x2ffc400864b0306 0x26c424d8d650b6a) (w 0x1b5c37d80f70226 0xe440a980ff062a 0x2c02a84d10036 0x1ff41f487928127)) (q (w 0x3d433b87ff005e 0x2c0a987bb062a 0x1bc11240f58126 0x168c0d287eb03b6) (w 0xd4c19a85210836 0x1c1c35f835106b2 0xc5416583f1100e 0x191440486070c36))) (q (q (w 0xedc2da810d1002 0x24c07a89b11aca 0x11dc02a84d10036 0x6e005880302a6) (w 0x202c23083f716a5 0x6142ca87fd0ffe 0x1f4c40386ed12ca 0x200419b860706a6)) (q (w 0x1b5c25d86130212 0x104c20783f101fe 0x126c3d283b7066a 0x2db440289b1099e) (w 0x11dc0a983150e0e 0x1563dd800b1006 0x3412037c0850fd5 0x1c8c40387650356))))))) (q (q (q (q (q (q (w 0x19ac34f85950d42 0x8d411d829d1016 0xf8450482470482 0x60c3c581850ffe) (w 0x3fc36b87bb071e 0x21630783111336 0x198c3ff82f90671 0x131c1098115030a)) (q (w 0x34c06c8085100a 0x26c424d87a517fe 0x1da436b87bb00aa 0x200c00d881101fe) (w 0x1d0a02ac1530016 0xf8c042c17f030a 0x6c4088055101e 0x171a049c47702a6))) (q (q (w 0x16b42b2880b0806 0xbe42738245045a 0x34e4fe8c390a46 0x1eec04987d317fe) (w 0x3fc3ad81c90ed2 0x154407800b0296 0x11dc0a9801b1022 0x3de17c88da81eb)) (q (w 0x154407800f0f49 0xc5438380f516da 0x11dc0a9801b1022 0x24c3e9800b1006) (w 0x72404987d301a6 0x1da402a880f0296 0x6c40880ff0eb6 0x2e23b87bb02a6)))) (q (q (q (w 0x63c3a1400f8312 0x11dc30783e3001e 0x2002007c0270016 0x27ec0b281091b76) (w 0x2014207818d0f16 0x19dc3838b6d066a 0x2f5c27087a5062a 0x12244d8849b1006)) (q (w 0x11dc013800f101e 0x562007c7d30016 0x6343e98255007e 0x71c52c401b8016) (w 0x12245eb801b004f 0x42419b401b8fa6 0x1ffc61382a880ab 0x203c2718477031e))) (q (q (w 0x2c00788110036 0x2c0bd800b0312 0x3e3a687ea8017 0x1fa00dc59d1961) (w 0xf14503834f0902 0x24e2dd84a91732 0x34e2b383970c11 0x95207ac40f172d)) (q (w 0xfe1ec87a3007e 0x43612a859f13e9 0x1ffc3a182ed0495 0x16942d887ea8227) (w 0x63c3ff87430f16 0x5ec3e94115831a 0x1d0c172824a82a3 0x19c0a841538ffe))))) (q (q (q (q (w 0x54653a8c5e80cf 0x201c40787ff0e86 0x11dc2cf818f0fd6 0x1f4c013891e834b) (w 0x166c0d241b19006 0x200c63381b0834b 0xe8c2dd41b188ee 0x6c600581b11356)) (q (w 0x4240b583fd0595 0x2c4d58b9913ee 0x239c1a487c0836b 0x16e40da8803093e) (w 0x200440787a50362 0x23ac3e9800b09a6 0x6d60e787ea8363 0x202c0c785990ffe))) (q (q (w 0xc5437d850107e6 0x20040c6878b034a 0x1f4c40288eb022a 0x5ec0d841a582f6) (w 0x1e2c0338115034a 0x19e08a8801031a 0x17ca0d2c18d0f15 0x167c40487650ace)) (q (w 0xa743f5832705ee 0x91c2a181450546 0x1ffc3d2878b039e 0x25cc0c78189031a) (w 0x204407f83230dae 0x202c0bd88eb0fa6 0x137439c810a8363 0x1ffc1f6824701fe)))) (q (q (q (w 0x6340c784fb0f16 0x23ac40581b109c6 0xf92085c00b02f6 0x2aca0d8c4fb07da) (w 0x1ffc3c587d3039e 0x6340bd88eb031e 0x6c2085c10b037f 0x5940c48bff00c6)) (q (w 0x2c3e9818d0f16 0x1bec33b88010216 0x18e0bd88eb062a 0x18e03185a10215) (w 0x42e348890907c9 0x1e2a0d8c00d199d 0x71e405818d0a86 0x204427180b109d1))) (q (q (w 0x63c3ff8247038e 0x18c3fe817b11d6 0x2c6405818d0f16 0x23ac0c48bff04a9) (w 0x5ec3e9818d02b2 0x7462698044838f 0x74464782b7083d 0x2c403181c70912)) (q (w 0x452058c0b10b2e 0x56208ac0b10312 0x1f4c07881c7831a 0x74608a87fd02f6) (w 0x12ec0848a570349 0x23ac3e988031732 0x69603184d302f6 0x4540bd81c70fa5)))))) (q (q (q (q (q (w 0x71c3c88168838f 0x74440281a508b2 0x20040bd88eb0fa6 0x62408941a5822a) (w 0x23ac0d286910dae 0x63c3fe80b102f6 0x6245ff85528227 0x1e2c40088eb08b2)) (q (w 0x5ec3e98115031a 0x5bc1238c5e834b 0x53c34888090dae 0x24c402812101e2) (w 0x1ff4475806709f6 0x6340ac878b1002 0x1ffc0bd87d3022a 0x204403184e3031e))) (q (q (w 0x69440180b10226 0x42c36b40938312 0x23ac0e787d28163 0x1ffc0c6878b02f6) (w 0x3c62d287eb031e 0x2e641d38bff0631 0xa60148c950722 0x19c0b780b107bd)) (q (w 0x24c4758a93038a 0x1ffc123818900c6 0x5ec3e98159031e 0x202c078880107e6) (w 0x44e0c6878b037e 0x1f4c03380b102dd 0x91c0c4817b11d6 0x20041f9818f0ffe)))) (q (q (q (w 0x1e2c0df880b01e2 0x10c0a24067831a 0x122408586d70e72 0x5ec47587d300ce) (w 0xfcc0c787ff048e 0x6fc40580f11002 0x2022021c18d0f16 0x44c40880d3021a)) (q (w 0x18c4758029100a 0x63c3ff82470126 0x20041f987d302b2 0x1e2c0df880b01e2) (w 0x5ec0218bff031a 0x13dc01240298312 0xa434b8bb309ea 0x5640218bff02ca))) (q (q (w 0x6fc40580f11002 0x1e2c0c781890ffe 0x5ec47587d3031a 0xa60888056804b) (w 0x1ccc2db80b70969 0x26aa031c4070087 0x1ffa033cb9913ee 0x61407b80891282)) (q (w 0x211414d810318fe 0x13443dd881104f2 0x27dc2608067004a 0x2e6425282750976) (w 0x1ccc63d84650bca 0x27da033c50500c6 0x9e42678b31082a 0x1ccc5cc84891356))))) (q (q (q (q (w 0x2440334093978a 0x120c231814d0012 0x31ec5cc84b513ee 0x118a033c0630e66) (w 0x24e09f84230126 0x134413c40b180c6 0x2c45cc832d00ce 0x19c04984ba80cf)) (q (w 0x1dfa033cb9900c6 0x54c3254093941a 0x1b5c049881114f6 0x25c349869112f6) (w 0x33c07284890d12 0x2024282836908ea 0x19c27e8b310746 0x12ec08485bb0722))) (q (q (w 0x2e644b287d308c6 0x1412049c4631356 0x26b41b183690b0a 0x25e0338b9908ea) (w 0x25c0748025096d 0x24e5cc80050126 0xd3c1d0851f06d9 0x199c5cd8381089a)) (q (w 0x2405a80bb08ea 0x16ec25d804f0126 0x32d4027c0671732 0x2e641b284ee8127) (w 0x1e2a04bc09300ce 0x1a5c37c81930f02 0x1f4c63f8cb107d2 0x18fc09c87fd0f76)))) (q (q (q (w 0x18d405a80090122 0x202c3f585050aba 0x200459780c70a3e 0x199c1a880cf012e) (w 0x13c04984630676 0x96a027cb9900ce 0x4dc21040678c3e 0x24140be86648127)) (q (w 0x2c61458344812f 0x20ca069c4170665 0xc4a072c7bd1342 0x202078c99111e2) (w 0xfb410540f78ace 0x1ec1fc83ea8217 0x207c32b8812821b 0x45618b83148227))) (q (q (w 0xf9c1fd8055166d 0x345202ac3d90f46 0x4861f584af0742 0x7c04780cf00aa) (w 0x15605c80f30032 0x12cc09083ed0d59 0x165c0c987eb0fc6 0x1f7c1ec87a30b4a)) (q (w 0x7c04780550fce 0x168405c80f30032 0x1124081862680ab 0x15424d812111ba) (w 0x3cc00c801f011e 0xdc43cc40558172 0x17543cf41038fc2 0x4860b480651112)))))))) (q (q (q (q (q (q (q (w 0x39607287bd1025 0x9520a2c20d013d 0xfc3e9414d93ea 0x202409087d2807f) (w 0xc540ca886b0cee 0xecc4e983eb07da 0x1e8c2d2859d0fd6 0x23c067834d07b2)) (q (w 0x3cc00c801f0006 0x15421884491882 0x23c0c985970172 0x237410883ea8033) (w 0x1ad41d94055883a 0x1ab43f3408f87d6 0x5343ef87e30966 0xffc22485a1139a))) (q (q (w 0xfb41fd840111ba 0x1e8c3f58055011e 0x33c2d2888f07b2 0x6423584690172) (w 0x64c01f40198b3a 0x6400180eb019e 0x1ce442640198172 0x273404280ff0cba)) (q (w 0x11241fd83ed0b42 0xf643d187eb10d6 0x169400c8445030a 0xfe46e83ff0802) (w 0x3ce05c817f01dd 0x614042865d0ffd 0x4861ec87a30306 0x115c04d89cb0bf9)))) (q (q (q (w 0x165c1e384e50242 0xfac02a85050382 0x5d42d085a5088e 0x11ac27d818502f6) (w 0x6405c80e308d2 0x12bc0474055807e 0x802047c3eb09f6 0x1c240c286e10f12)) (q (w 0x2f0c6b283350306 0x1fac2cb808f08ee 0x7c07085a507d6 0x200c0798003010e) (w 0x33c1ec87a300aa 0xfc00c80b9081e 0xd2c51b40198b3a 0x7e05c8a6f0862))) (q (q (w 0x2f8a01fc1c10089 0xa1a02ac2cb1966 0x3c41dc84dd0886 0x1354555408789e6) (w 0x2e617582cc811f 0x32e0b081890195 0x1b6036811f02d5 0x1e5a070c4051465)) (q (w 0x5c2071c83914ae 0x2f1c0ab40f1848e 0x47e12887ea81e7 0x7f411b8231148d) (w 0x2e6444d807e8243 0x3fc36b8852829b 0x1d400841538eea 0x64c32941618596))))) (q (q (q (q (w 0x24cc40788070a4a 0xcbc32b87430646 0xddc0e441659016 0x33820bac5270a2a) (w 0xa4c0af417d830a 0x178c0f08c7106aa 0x5c1c6830702fa 0x32a44248cda834b)) (q (w 0xe34005859f034a 0x1ff407d817d002e 0x1340af41bf998a 0x6fc454857902fa) (w 0x155c2aa415f81f6 0x32146bb84850882 0x5f44f480890302 0x22a42bc815f060e))) (q (q (w 0x1c9c6694089837e 0x285412681d30e72 0x321417f8c71045a 0x6944048765167e) (w 0x1e8c403859f0a4a 0x1f0c2bc830702fa 0x203c0df8805047e 0x57c4548089002e)) (q (w 0xafa044c0890b46 0x57e0ce8ca9186e 0x5f6044802f1151 0x176c05782291835) (w 0x4ec3d183d90eee 0x22401388a9012e 0x5f42bc80fb0b3e 0xa6c4428d028113)))) (q (q (q (w 0x93c1058c850e7a 0x57c40781a30a4a 0x13a426285e50aca 0x11440387fb14f6) (w 0x8fc183804f0b46 0x6141c687c3004e 0x3ec04487a307b2 0x240c61340279152)) (q (w 0xa0a044c8a9004e 0x22341e985cb006e 0x33141cb84ff19a6 0x1d2c20b87a306ae) (w 0x1c4438786f912e6 0x25e3d183970c9e 0x309a057c55b0531 0x161a07dc0270306))) (q (q (w 0xe440448bb9019e 0x1bfc61183cf00ba 0xfcc17787391212 0xd5c2cc880b0ffe) (w 0x5c40185a3100e 0x22a40138c271116 0x5e407640898f46 0x1e8c1ec89051206)) (q (w 0x222c454859f0276 0x9ea076c027184e 0x22b42ed880f09a2 0x3b406785fb0cca) (w 0x159c4088c370f4a 0x3ec3c580890aca 0x202440585a3100e 0xf6409d859f0b32)))))) (q (q (q (q (q (w 0x5c40187ff0f46 0x22a40138c271116 0x25cc44083ce8113 0x96438286f90e42) (w 0xe5c2cc880b0eca 0xd5c402859f1012 0x200c04485a3100e 0x9c613888b002e)) (q (w 0x17d2076c7a31152 0x31c2cc8017003e 0x22a404485790b46 0x7e013888b184e) (w 0x3ee4568c370f49 0x201c076801f101e 0x1ffc2cc880b0b46 0x309c44580171006))) (q (q (w 0x202a00fc8a9004e 0x200c40787ff01f6 0x9c613888b002e 0x222c40385991152) (w 0x222c076c5a3004e 0x9c45140fb804e 0x31ec5e186c082bf 0x141422f85f50be2)) (q (w 0x7140af859f0b32 0x309c445801701f6 0x22a401380890af2 0x129c336875281f7) (w 0x1be43a48b47079e 0xc3c3828701087e 0x1d9418d835704b2 0x202c2d18397100e)))) (q (q (q (w 0x1e8c2cf85991012 0x105c00f85790c5a 0x222c00b880301f6 0x22440288a9184e) (w 0x222c076860f004e 0x30dc318401f804e 0x9c613888b002e 0x1d7c1fa40ed9152)) (q (w 0x149404281830da2 0x166440585a3100e 0x222c3ff87a307b2 0x3b4013880f184e) (w 0x3ee15685f081db 0x31c2d18807061e 0x1e8c2cf85991012 0x309c44580171006))) (q (q (w 0x9c0448579100a 0x3b400f80cf1152 0x1bf4341809c82bf 0x25c36a86e30292) (w 0x36407c83f3048e 0x60c3d287bb0f16 0x1ffc3d18c3702f6 0x7c401845b100a)) (q (w 0x201c405859f1012 0x16642d186c10be2 0x15e4063815f08ee 0x222c00b80ed0112) (w 0x7e4548027184e 0x346c28740278596 0x7c19186bb12aa 0x25e27f88648113))))) (q (q (q (q (w 0x88a04ec01f0369 0x7c11040d9803e 0x3e600f821e81db 0xc9a0a4c01f0449) (w 0x7c0b4415f803e 0x5ae00f816a82d3 0x9520bcc01f0495 0x7c4fd417d803e)) (q (w 0x67600f83e28303 0xb0207fc01f01fd 0x7c18841a5803e 0x6fe00f8312836b) (w 0xc8a0e3c01f0629 0x7c19b41c9803e 0x80600f8a5683a3 0x2eb2102c01f14f1))) (q (q (w 0x7c5ed420d803e 0x62e00f818a8423 0x13aa109c01f08a9 0x7c296421f803e) (w 0x88e00f8a628443 0x1752112c01f0ac1 0x7c26e422b803e 0x8ee00f850e8467)) (q (w 0x196211fc01f0bc1 0x7c356424b803e 0x5be00f816e84a3 0x9720a3c01f028d) (w 0x7c0b84253803e 0x53e00f814e82e3 0x1b9a12ac01f0a0d 0x7c2894259803e)))) (q (q (q (w 0x97600f860a84b7 0xf32132c01f0955 0x7c35b4273803e 0xa0e00f861484eb) (w 0xfc2061c01f0185 0x7c2e14287803e 0xa2e00f85328513 0x55214ac01f1095)) (q (w 0x7c31b4155803e 0xa8e00f83b88543 0x98a154c01f0c75 0x7c0e74263803e) (w 0xade00f8656839f 0x12b215cc01f0cb9 0x7c13542bf803e 0x15e00f805684d7))) (q (q (w 0x162160c01f05f5 0x7c02a4059803e 0x3de00f80f680ab 0x20208ac01f0229) (w 0x7c0664081803e 0x40e00f8102819b 0xa2073c01f01cd 0x7c0894029803e)) (q (w 0x21e00f80868227 0x38a036c01f00d9 0x7c07840e3803e 0x58600f816081e3) (w 0x34a0b2c01f02c9 0xa4c033401f803e 0xfe01f8c4080cf 0x67a069c3ff0edd))))))) (q (q (q (q (q (q (w 0x58c2c7419f860e 0xb2e13685908527 0x5ac0af82c901d9 0x9c33b86e10d7e) (w 0x43c29d42c98ef2 0xbd64ca89be859b 0xd7430c838708d9 0x8ca17dc43511de)) (q (w 0x2743c5430d9792 0x16943e9809d8ffe 0x2fdc00c84be861f 0x452187c3a9061e) (w 0x200c1a8811597fe 0x235417a83eb032a 0x12f4207801917ee 0xc3e18783a9097e))) (q (q (w 0xc461d489bf0979 0x1362189c7650ba1 0xc441a5810d06ba 0xc4618783a9000e) (w 0x200c20781930229 0x95c1a8801917ee 0xc4425f81dd021a 0x27208ac3a9061e)) (q (w 0x16943e9817d012a 0x454041807b00ba 0x12fc00c82f480f7 0x1ee1d486a700f6) (w 0x71c33b89f502d5 0x20e2d2807b0212 0x1ff411684610ffd 0x2ffc04f81910f76)))) (q (q (q (w 0x4340e8836f070a 0x18c24981dd07f2 0x4241d480070006 0x4e40208047025e) (w 0x4fc2ce85050106 0x15a41cf404180f6 0x19c464d82650de2 0x20244058afb0ffa)) (q (w 0x6fc4bd80db0eca 0xb9417d864a80c7 0x326c16788110aca 0x202457d87710ffa) (w 0x11c09781090eca 0x6fc4bd80270cf2 0x1fac2ce807b027e 0x3403188030b4a))) (q (q (w 0x71c0e8867702d6 0xd425083d90082 0x165c2d287eb0212 0x1f4c03d813f0b3a) (w 0xd62d0807b0272 0x1ac2020cb990975 0xe5c669854b03f2 0x8d403480ec808f)) (q (w 0x331c39081c880c7 0x20e2f280f480f7 0x114204ec0370d5d 0x20204fc5f70136) (w 0xe403b40f584d6 0xa7414081788073 0xd6c1e9407784de 0xb04408407380e6))))) (q (q (q (q (w 0x4563708026821b 0x9ea05ec0bd0381 0x54c3ff412f8afa 0x8dc00880268273) (w 0x46e08d81d08323 0xee01d803d04c9 0xf60dd81b901f1 0x74207cc1e10fd5)) (q (w 0x6e60128805075a 0xa1a0f0c1dd0c65 0x34cc3dd41f98e56 0x1eea12bc025100a) (w 0xbb4043426b804a 0x9ee0b887fe810f 0x1ff440480871015 0x5640be40878ffe))) (q (q (w 0x64c5cf8602850f 0x1e32160c1590f76 0xba42a242cf8326 0x198c337825b04b2) (w 0x96e0c98b9e84b3 0xa8a0efc3af03bd 0x202c175830d04b6 0x1d40c8425b8f76)) (q (w 0xa4c0c6864285eb 0x71c33b816302d2 0x1eec160847882d3 0x71c33b80ff0dae) (w 0x1812149c7fd004a 0x2e41f4827f014a 0x8cc3dd81bb021e 0x71c33b80e50546)))) (q (q (q (w 0x1ffa160c0270cf2 0xb3217dc5a10526 0x2fec04442cd85d6 0x70c08e811904d2) (w 0x219c3f589630caa 0x46621d88d08113 0x4760eb81fd0a99 0x7440b581b104c9)) (q (w 0x10f413682c7058a 0xba4339819b0eae 0x1d2c0e3867705ce 0x17c0b541b1836a) (w 0x35406886750cde 0x66c335824900c2 0x70e2cb87a880c3 0x6240ebc1930f09))) (q (q (w 0xb2403a80650386 0xa9c19885990fd6 0x1cd4132406585d6 0x13fc0ec86731936) (w 0x7663e487c70387 0x6343cc81c30f2d 0x1fac11a823103b2 0xba403281710b32)) (q (w 0x16a440782eb05ce 0x58c397897b0b26 0x1812032c7fd05f6 0x3458d41c384da) (w 0x11e405c81f5006e 0x19dc3dd82cd07d2 0x8cc0138679038e 0x9415182a5053e)))))) (q (q (q (q (q (w 0x19640787fd00ca 0xdec12681ff0781 0x149414f82a50662 0x61c1f7803883b3) (w 0x1e9c10580d501a2 0x159412982630982 0x27bc3248193031a 0x17a43c686730c8e)) (q (w 0x8f412185e50bd6 0x44c0b8857f01e2 0x1d6c39c82e503b2 0x14940e3867701fe) (w 0x206c4078065103e 0xb3a01cc54705f6 0xa8c1198827048e 0x15ac0e78ae881a3))) (q (q (w 0xcc40c9837b0f1a 0x1ce4413829f054a 0x2ba206ac0d101fe 0x15fc11e82430bd6) (w 0x5406a811302e2 0x207443881050256 0x206c40f80d10072 0x3fc3ad8065101e)) (q (w 0xe617d81b51336 0xa9c3d981d90f5d 0x3560c487c681a3 0x3540c481d90201) (w 0x1e5a068c54701a2 0x1f1c07880d5831a 0x2634030411390ba 0x7340c687b30a52)))) (q (q (q (w 0x138c32485e51a06 0x1d6c36b81130f76 0xb940e3867701fe 0x5c417482e705d6) (w 0x40407881d68227 0x344089812b8312 0x34607f873905d6 0x19dc166809d08f1)) (q (w 0x1594085409d838e 0x2740c687ba8217 0x91c11b823d0f06 0xa94153829f0f66) (w 0x1f2c12381d68227 0x3413681de830f 0x2e410c81f5006e 0x19dc16683e908f2))) (q (q (w 0x75e0138679038e 0x44c0eb8189030d 0x151c06882a30466 0xe417d8065101e) (w 0x1aac0e781aa81a3 0x1a7c51c80150f0a 0x1f2427f81050326 0x6d44cd81011252)) (q (w 0x62415382a50f4a 0xb9c17582a70f4a 0x54668411385d2 0x13fc34f8515002b) (w 0x149444f8243020a 0x40608089290f92 0x26343cd824100c1 0x19320c6c7b3031a))))) (q (q (q (q (w 0x11dc2f284fb0216 0x354292823f1a06 0x404271818d01e2 0x3fc3ad87390dae) (w 0x6d44cd81c70cee 0xba417382eb05ca 0x44c095811302e2 0x5451c40d585d6)) (q (w 0x41408e82370d3e 0x1ec43d987af09fe 0x2e40e181d6802b 0x9c33c8187021e) (w 0x8cc15182a5053e 0xa9c1528015004a 0x3541518233053e 0x194407803901a2))) (q (q (w 0x1cbc4bd81b51336 0x5640882fb02c6 0xe60dd829d00c1 0x1ed4030c1890581) (w 0x47404482150072 0xa8c33b86d712f6 0x71c1df84ff0e5e 0x208443382ed0282)) (q (w 0x18b417d816310c2 0xe62c985a9002a 0x1b14122856f0d45 0xa940c4826f01ca) (w 0x952032c62d104e 0x10e439b856d0776 0xa8c0ce81cd05ee 0x8342e680ad00ca)))) (q (q (q (w 0x1d6c3b4874b12f6 0x6d439782130dae 0x206c40e887101fe 0x1842ba40658bce) (w 0x9141e181fd0f4a 0x1da40dd829f054e 0x3fc0a082a30442 0xbb42f385a90c5a)) (q (w 0xbec2c9803900ca 0x9aa01cc01502c6 0x462030c14103ae 0x217427f821302ea) (w 0xf0c0fe80610ace 0x266c0dd829f048a 0xa8c110875b0ed2 0x179c07f81b50282))) (q (q (w 0xe440787fd05da 0x563ff801505f6 0x127405282690c09 0x43c135403983a2) (w 0xf244e940618ffa 0x202432d880080cb 0x1414249840f100a 0x33c20880c90b26)) (q (w 0x552044c1d1038e 0x58c0448bff0326 0x22617d801503a2 0x22202fc05f04b1) (w 0xa9413840898b2e 0xadc17382e9064a 0x16943f5815315f6 0x22400a859d1016))))))))) (q (q (q (q (q (q (q (q (w 0x74414987fd101e 0x64c3a1408980c2 0x326268814c8173 0x2ffc06d805f02b9) (w 0x5ac006804f1006 0x203c0b181c70cee 0x74407f86d70ffa 0x5600a808900c2)) (q (w 0x1ffa02fc87d0bb1 0x120c1074015802a 0x123458e4061825e 0x71419e83288113) (w 0x103c54c40d19732 0x36e51689cd01ab 0x19dc40082750ff9 0x7bc07540e5838e))) (q (q (w 0x2c0a075c47308da 0xd441b0875111de 0x2bec2e9881081e3 0x4063b288091016) (w 0x32c2085c0570119 0x167407241138b2e 0x4762df878a8233 0x2bec2df81970f15)) (q (w 0x46401386bf1016 0x165c07285a50fd6 0xa5440040e581ca 0xb42095c8050233) (w 0x19e413480e70946 0x48c16540e7804e 0xe74073819b17f6 0x1d9404085510ad6)))) (q (q (q (w 0x6a40d381bf12f6 0x327c2fa40e7900e 0x18bc132412388ae 0x6d43a585d1081e) (w 0x5061f98282825f 0x22a0a6c1ad0fd5 0x8540f8408b842a 0x5c60f387ea82c7)) (q (w 0x1faa0c3c24f0fd5 0x8542d3418d8452 0x67611387ea8337 0x1faa0d3c2151279) (w 0x8543ac40c7818e 0x6b621087ea8357 0x1faa0e1cc4d0fd5 0x24143f541cd9902))) (q (q (w 0x14e02987ea83af 0x1faa0efc2151295 0x85434341b38366 0x7be39287ea83cf) (w 0x1faa0f8c2151a15 0x85415041fd8d3a 0x82e10a82b883ff 0x1faa106c6610fd5)) (q (w 0x8540cf42138aee 0x56e10a815a833f 0x1faa113c8bb0fd5 0x5c3f5402b8056) (w 0x24e04987ea802f 0x1e4a044c2150111 0x34402240e581ca 0x3943ff406180c2))))) (q (q (q (q (w 0x23e1a5808e81a3 0x220a04bc09710b9 0x85618f87f507e6 0x218c42182890f3d) (w 0x48c146857a8453 0x15241d3423d88ae 0x18c177806907e6 0x8fe244891480c7)) (q (w 0x12ea091cbc70245 0x543e941dd83ba 0x21a401c424181ca 0x23e1a6808e8073) (w 0x7d4121827f0139 0xb34119849d0546 0x371204ec10f05d6 0x90e24483dd01a6))) (q (q (w 0xadc07f873903b1 0x5fc3a141d982a6 0x1ffc40587d3056e 0x563d580e5002a) (w 0x520e5c3ed0395 0x1afc01e40158b2e 0x9c2b182b70362 0x141411e88090eca)) (q (w 0x3943ff80150c1e 0x1eac57d880b0ffa 0x16742f785a11022 0x3943e987fd0ffe) (w 0x6c62cb87ab1016 0x34245b087550879 0x83a038c07100d6 0x28c2126cbc31882)))) (q (q (q (w 0x17d41b98019132a 0x93e0e282ad0a0a 0x39c1c881291009 0x118411d82650f76) (w 0x40457d8809046e 0x3943ff880b0eca 0x1ff42ce87ab0362 0x17bc11e881081cf)) (q (w 0x3943ff87fd1016 0x141407380150f56 0x562cb85a10b3a 0x9411b84610f75) (w 0x3943ff87fd1016 0x22629a808881cf 0xbac39084ff0071 0x1b5c04e810f0c06))) (q (q (w 0x201c1df87bb0392 0x1ffc3fe87d3004a 0x3544e9403981ca 0xd2427d834306fe) (w 0x6d43a5848901b6 0xe601c880a813b 0xbac119824718a5 0x1ffc3fe80250f76)) (q (w 0xe6405803901ca 0x3562d9804501c1 0x1ffc3fe802504b5 0x134409140db81ca) (w 0x394043881108ae 0x36c66180c70c1e 0x99c22b40e18072 0x183c043849d1022)))))) (q (q (q (q (q (w 0x1ffc01287bb05d6 0x141408b87fd01ca 0x9466188050f76 0x36c07080390ffa) (w 0x21e660803981ce 0x1eec175805f08f1 0x1ff401287d31962 0x21c00a80e50ffe)) (q (w 0x14f202fc1831016 0x1e2c3dd8afb05d6 0x1ffc3fe80251002 0x3304043c01501ca) (w 0xe601c805f0b36 0x6ec13f82010491 0x8cc24e83fd03ea 0xbac01382cd0546))) (q (q (w 0x1ff440087bb021e 0x17e01c85a9002a 0x57206dc0d10312 0x1eec175810f0516) (w 0x36c06881890ffa 0x344012805e81b7 0x34629c842a80bf 0x943dd86c30f49)) (q (w 0x36c01383fd0ffa 0x134406840db9006 0x10744eb8c8f05fa 0x3462448039002a) (w 0x1de433b80151ab5 0x2e62070c05f01ca 0x33c1cc80e101a2 0x5402f824102d2)))) (q (q (q (w 0xe200ac7d301b6 0xe200ac0150b2a 0xa7c090405f9566 0xe62c9803881a3) (w 0x21a06dc04509f5 0x5401c805f0306 0x8ca01cc2c3002b 0x17fc638405f85f2)) (q (w 0x204407b8806810f 0x134183801c81c3 0x19ec3bb401d802a 0x545dd82e3035a) (w 0x386070880a809b 0x52072cd350029 0xc2400a40e78602 0x4065d8801481ef))) (q (q (w 0x52087cd1f0029 0x4f400a4117827e 0x48e09880148243 0x52094c13b0029) (w 0xb6400a4131826e 0x4ee16a8014826f 0x52093c1270029 0xb6c00a41338266)) (q (w 0x4fe16f8014827b 0x520aec2e10029 0xb8c00a416985ba 0x3e607c80148313) (w 0x520b8c1710029 0xc0c00a41b1860e 0x7d663d80148377 0x52100c2d30029))))) (q (q (q (q (w 0xb5c00a41e383c6 0x8f648080148477 0x52120c9490029 0x6ac00a424793b6) (w 0x92657e80148357 0x52129cb1f0029 0x14bc00a425592e2 0x96e5ea801484b3)) (q (w 0x52131ca7b0029 0x6b400a42698832 0x9b65728014835b 0x52137c0390d61) (w 0x321400a427192d6 0x9fe01c8c8284eb 0x52141cc8b0029 0x2a5400a40918122))) (q (q (w 0xa2e24880148513 0x52146c76b0029 0x2c2400a4293940a 0xa761d28014852b) (w 0x520ebc1d70029 0x6bc00a40c5818a 0x14e0298014835f 0x52150cd210029)) (q (w 0x155400a41df83be 0xa9e4c48014854b 0x5215cc5af0029 0x79c00a42c1860a) (w 0x7be0f7801483cf 0x520f5c1eb0029 0x1dcc00a42c38b16 0x7f60fe8014858b)))) (q (q (q (w 0x52163c6d90029 0x187400a42c98c02 0xb3628e80148597 0x52167c6510029) (w 0x83400a42d191fa 0xb4e01c8b60841b 0x5216accdb0029 0x84c00a402f805e)) (q (w 0x67e0cf80148427 0x5216bcbbb0029 0x56c00a40df81be 0x89e113801482b7) (w 0x52015c02b0029 0x5c00a40c18182 0x24e0498014802f 0x11a00ac9030029))) (q (q (w 0xe403b40478072 0xe601c807080ef 0x1c63ff830d1015 0x29605280a70625) (w 0x89c08781e518e9 0x115c1008c70814f 0x19f400441e5838a 0x12f2021cb990086)) (q (w 0x12c4274406580ca 0xcb43ed42d98276 0x11945cc80430c1a 0x52c2e540438812) (w 0x71a16dc7651022 0x43440542dd8e0e 0x3860708808821b 0x200216fc2e5027d))))))) (q (q (q (q (q (q (w 0x8e40388050046 0x21e12d80870279 0x96e13680f90039 0x2f623886c10179) (w 0xe5c27f8073008d 0x63460d404780da 0x2acc07c81e480db 0xc6018810680e7)) (q (w 0x40411384290eed 0x636661804c820f 0xa62083c1ad020e 0xb6c26885df146a) (w 0x1c1c3a5816d08ee 0x71c0da840f084a 0x6b408082270eee 0x6343d581071006))) (q (q (w 0x2bc25e41078f56 0x10743a582db09a2 0x1ddc2ed81b5081e 0x41c00282cb0202) (w 0x772057c1ad0f56 0x2441064107899a 0x32d451482790a0a 0x41c5cc804103d2)) (q (w 0x29e0b880a68083 0xa743598ab313a5 0x5b20c6c4d103d2 0x200c0e387070c62) (w 0x1043d581dd832a 0x6ca0f2c0af081e 0x240c681e5004a 0x1414053818904b2)))) (q (q (q (w 0x796057802b1986 0x79403c81dd00e1 0x1eac020840f1566 0x964004802b05ca) (w 0x2bc6618505014e 0x240c680fd172e 0xac05382590312 0x2bc6618505020e)) (q (w 0x12f43db84fa81fb 0x201c09687fe831b 0x203c07f87391016 0x1960328644825b) (w 0x5b20f2c4d11566 0x4b43838193063a 0x7745598803038e 0xc3bb840f101e))) (q (q (w 0x1eac0208cc301fa 0x2e40bc4041815e 0x2e612e8804815f 0x74c011c0231011) (w 0x1eac0e4897301fb 0x55a096c0411986 0x1eea058c5c50162 0x9415040b98172)) (q (w 0x63c0ac80b883bb 0x1eac3e980b9832e 0x2bc18641598082 0x20b2057c0ff0dae) (w 0x20a441587d7008e 0x202c17280af104a 0x4b4165813f0142 0x25cc0e386fb0cee))))) (q (q (q (q (w 0x5640208cc30392 0x215a023cab30f56 0x159423b8273034a 0x192c32f88011452) (w 0xac14d85e50406 0x9d406287ab008a 0x74c01781b105a2 0x65408080ff0eb6)) (q (w 0x3e416781a3030e 0x4b65ff81b88143 0x2044405800f0199 0x2843d5800f900a) (w 0x4040e980470082 0x33617280708143 0x56640580af0ffd 0xa320c3c02b05ca))) (q (q (w 0x9408c41a581ca 0x4943674119900a 0x2bc63a8829081e 0x104431682e50402) (w 0x840cc4125838e 0x122c2a080cb057a 0x306451a834907aa 0x202c0928c430c96)) (q (w 0x860028505008a 0x8408c81930259 0x61c0a687ab02e2 0x68c02081010142) (w 0x8607c8047034a 0x1f4c010811f0231 0x68c3d581010082 0x8607c8047034a)))) (q (q (q (w 0x1eec40882f902bd 0x3a023c7ff004a 0x843d5810103a6 0x444135400f8082) (w 0x2acc0074021900a 0xb941368158801f 0x204453688008143 0x201401288090f76)) (q (w 0x71c20887ab0197 0x10466180a10fa6 0x3e559800f027e 0x192c161800b1469) (w 0x2acc020c0e109a2 0x404007823b03a6 0x1eac0e489730046 0x562050c1d30202))) (q (q (w 0xa4c09e82e51566 0x28409084d101e6 0x43440440f3801e 0x4361728101901e) (w 0xdc13781f70201 0x294006810d0082 0x19dc084816b03a2 0x330c0da874b038e)) (q (w 0x2acc3e9800f01e6 0xb940d88158806f 0x330c0508213010e 0x71c20880ca8083) (w 0xdc3d58cc30143 0xde55987d30082 0x355a020c0250285 0x45402340f3804a)))))) (q (q (q (q (q (w 0x16ec1e48a068203 0x10c4fc84d10c96 0x45c0918b990e66 0x4565988a068087) (w 0x5540e8819317fd 0x10c08fc1090233 0xdc3d58cc30a0a 0x102021c7d3001e)) (q (w 0x1f4a020c171059a 0x141402081238232 0x1eac6618043006e 0x70a020c00f0212) (w 0x6bc1538d570406 0x2bc3674125831e 0x4f463a82e5081e 0x70a057c1c70822))) (q (q (w 0x4ec324820301e6 0xb340228125015e 0x7440678ab31016 0x71c20880cb0212) (w 0x1eac0218041001e 0x1f4c01b8cc30a0a 0x4243d58122806f 0x72007c037001e)) (q (w 0x2acc070401d867e 0x3c0e980f9003a 0x13201bccc3003b 0xde66180370f56) (w 0x1f643ee87ed03d9 0x25cc3d580b90fbe 0x741368ab30392 0x25200eccc3006e)))) (q (q (q (w 0x1f4a01bc0cf096a 0x65c3d58037050e 0xafc286871a806f 0x1f743f181ed199a) (w 0x2843ef87e10fb2 0x71c0e486fb12e6 0x330c3d5825b006e 0x76007801d1566)) (q (w 0x1eac0cb81550fa5 0x17d200ec01d0212 0x199a01bc45705b2 0x1060678bff0912) (w 0x552021c48908c5 0x200a04ac11901aa 0x28623b848902da 0x1340e984d101c1))) (q (q (w 0x1ddc20780a1031a 0x330c0d681c70e0e 0x2be559800f0f56 0xb0c2ad83db1469) (w 0x2e459a80e08173 0x1eac66181d30476 0x228205cc00f015e 0x270c071815f09fe)) (q (w 0x28cc04e8405012e 0x71c33b8109023e 0x134404780270dc2 0x330c109808705ca) (w 0x3c00e80af0f56 0x734004408f8172 0x3dc04781a30f0e 0x484109808705ca))))) (q (q (q (q (w 0x740578cc3022e 0xd0c20540878172 0x11c4258841d1466 0x4640e88489019e) (w 0x1eac04387d30212 0x21e55980af001e 0x23e1b5848f06fd 0x3f204bca350585)) (q (w 0x74661872f12f6 0x46204ec7ab010e 0x200c44380218042 0x99c05b80bf0732) (w 0x3c04e82cb0312 0x74661872f0e92 0x28c204ec7ab010e 0xdac1bf808f0892))) (q (q (w 0xe0c157408f8912 0xbf4519834b0856 0x2a82057c489011e 0x55c65581a303de) (w 0x2d417e82830382 0x2f404780970d82 0x1842047c2130912 0x23c04bc8030232)) (q (w 0x1cbc485800f0f56 0x424043801d1986 0x2bc04b408f813a 0x274084808f0f56) (w 0x3c661872f1216 0x21e5598087003a 0x330c0e2803703c9 0x80c5a5408f818e)))) (q (q (q (w 0x6341e281fd081a 0x1eac55984bb097a 0x6cc01540979986 0x1ddc00181710096) (w 0xe243118203097e 0x25c26989bf0542 0x9a466187ab080a 0xae04780c703c2)) (q (w 0x6740d1805b1455 0x31c07c8171014e 0x2fa4016814480b7 0x16c09f81b30642) (w 0x224c087402d8542 0xb6150802d00f2 0x16e07c82b10e3d 0x66402d80cd027d))) (q (q (w 0x134c26789bf005a 0x2acc00e802b09f6 0x21c063808f04d2 0xb74050402b801e) (w 0xac4d889f7081e 0x8aa015c00f0f56 0x1f843f187e9106e 0x13ec1f6840502aa)) (q (w 0x43c0218118805b 0x42401684b118ea 0x1eac66181e1011e 0x45c063801d1566) (w 0x10e00780870056 0x1f843f1824b0fd1 0x12c45cb85e50086 0x2acc00e802d0982)))))))) (q (q (q (q (q (q (w 0x31c0f08cc30f56 0x4240078087011e 0x4640fc402d8056 0x122424d88030082) (w 0xac084802d08ee 0xae00780870f56 0xab41078259007d 0x1eac55980730bea)) (q (w 0x28c2016c0c71986 0x80c0ee403f9696 0x114519837f007e 0x1eac559801d0042) (w 0xac01680c704d2 0x763e9800f010e 0x1c1c18581b90e55 0x126c4018bff038e))) (q (q (w 0x252010c4770912 0x8400e87d30212 0x21c55987ab0056 0x1b42ed400f801e) (w 0x5c3d5804d0eee 0x1ffa00ec0930252 0x1444405402180b2 0x5fc07f875b0057)) (q (w 0x2acc0078017010a 0xfe0bf800e805b 0x11dc4f88c1100a5 0x1bc00a80cf066a) (w 0x1ddc087840f0406 0x75a020c0171006 0xa82021c0170cca 0x5ec134808f0082)))) (q (q (q (w 0x1414016801d030a 0x71c383803f0086 0x760078cc30f56 0x7244b980fd0595) (w 0xfe66187ab003a 0x622020c0cd0591 0x10e0e4897301fa 0x10c13382150c2d)) (q (w 0xfc405804100ba 0x71c37d8183030a 0x330c00e81b50e96 0x3c00b88030f56) (w 0x20a40a0878e807f 0x20ac416882f104a 0x1eec5d280708083 0x61402080fb02f6))) (q (q (w 0x740168505007e 0x200c66181830f56 0x76559800f002e 0x42401fc68f1005) (w 0x4a43d581c70822 0x3c00b8cc3003a 0x200401988108083 0x3ec40288090f76)) (q (w 0x49c3d580411566 0x5c00e81090252 0x330c282802d001e 0x5ac00681d0801f) (w 0x3a006c1c70cee 0x4ac3e9400f9982 0x1eec0888032802f 0x20244088801100a))))) (q (q (q (q (w 0x202a00ec0250fa6 0x1aec02a84b3023a 0x19c13a402d8392 0x2fac2ce81f11886) (w 0x2dc002800708e2 0xbc0d881570cf6 0xb2019c00f05a2 0x3c0e9859d032e)) (q (w 0xb601981d301c2 0x365426082210451 0xce321880b04aa 0x369c3fa82110fe5) (w 0x10443a5803304ee 0x71c0da86770df6 0x200c0cb86430f76 0x99c33d80b717d6))) (q (q (w 0x6242ce82e5000a 0x3c15282c10596 0x1f2019c02d04da 0x57413388110296) (w 0x1d2c016826d021a 0x112a019c033036a 0x10b431289f10a7e 0x350c0b6404184aa)) (q (w 0x1fd400f84170bca 0x1bec383841104ee 0x65c3218041038e 0x2dc15a8beb1006) (w 0x68c00282670cf6 0xb0416581890b3a 0x7e1368249054a 0x10640589911021)))) (q (q (q (w 0x40a018c4950061 0x59c018804117fe 0x9544fb84c1085a 0x3fc3b481c70cee) (w 0xc600282e5001e 0xe644018257110d 0x6d43a581c70822 0xad40cb80311b4e)) (q (w 0x6ac13380b3016e 0xa9416581890346 0x19dc13682c1048e 0xb4019801f038e) (w 0x5943ff401f801e 0x764403402d801e 0x151c31687ff101e 0xc6405800f003e))) (q (q (w 0xbfa019c2e50271 0xcc020c485040e 0xc600f800f0062 0x38400f859d0059) (w 0x1ffa016c03103a6 0xb7c0a94031803e 0xb400f800f0ffe 0xce0e9813e805b)) (q (w 0xc411b81610119 0x4ba021c7d3001e 0x74440281d30152 0xe4052811b027e) (w 0x183c00887651012 0x1d24013862d005a 0xa14172801f0e5e 0xc411b8563056e)))))) (q (q (q (q (w 0x202c3e98043001e 0x1ffc00d8190805b 0x32c2018c7d30037 0x8740c5805d0396) (w 0x20240c88767141a 0x20443ff876501c2 0x1ce4397897b100e 0x202c01887d301fe)) (q (w 0x7e00f800f005a 0x55c2c9800702c5 0xb613682d10b12 0x5e2018c593003d) (w 0x1214172823301a2 0x2041328565077a 0xe607f86d70c5a 0x10e10e82170021))) (q (q (w 0x17ac36280770b99 0xd5c4a8800101ba 0x5f440080a50026 0x3fc36b82190b2e) (w 0x20240ed81b50e96 0x10c28b85290a32 0x7243908765004e 0x584148404d900e)) (q (w 0x203c4048039009a 0x1f4c00788070eca 0x7c01680310ffe 0xef43724039801e) (w 0x52404082650352 0x2a6a026c1c90d76 0x85c0c58d0506b6 0xec118822f009a)))) (q (w 0x14dc03a81610146 0x1d94404829100ae 0x183c31685a9100e 0x1ffc3e981c90e42) (w 0x3c01680390b26 0x2d803e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(5,1777779),(6,2080587783),(7,46),(8,15975173128199684218894),(10,120407194779790),(11,72544183235002225621434512),(12,14161666199),(13,8670834492640946675743),(14,1135035763589234846),(15,8855473082261530951795),(16,136352327991344),(17,109416420787298211269074986),(18,157),(19,432),(20,409870999954382877),(21,113648177709826071128637496),(22,9335088428177979293811),(23,16980295873),(24,8671005641524435435635),(25,12617728043),(26,14698537099),(27,9335174021863760420978),(29,58830448975883),(30,1360118426701742121),(31,104580717454794300018548762),(32,626472622134709627167352119411),(33,15975173127649660035103),(34,995415378846400626),(35,175938773450800),(39,14698602610),(42,927820691297132586),(43,43433863667738),(44,136349642924080),(47,68723839205405),(48,76473745627646373356224626),(49,7464753769368126177029977337618449),(50,76473561182725833756467354),(61,517972787999858726),(63,8670960626972531286130),(64,517973337956999210),(65,124252666609747),(68,9187519004480523280431),(69,7600707155339020124207),(72,129207314825355),(76,7969961829223145652376),(77,1139547609419292786),(79,626472924366146531821647741042),(82,13651644583309427793939),(85,28110587807869520008265734),(87,623997044287575772371361579123),(88,869293146185547891),(94,42041886280970013881882146140840968307),(96,968361341395034226),(97,2951834876848101343246),(98,76473708774696121416556696),(100,1139539913039601778),(105,1139547610359144655),(107,15705333875),(108,1360113478899384334),(109,8043753311868336849010),(111,76472601843925066995450012),(112,9298240005718479364138),(114,12148170866),(115,12953559221),(117,65289927250941268380926066),(118,1360113478899417102),(120,55500400845644456337817044060641550367),(122,307043890308155370335036063782),(123,16980091061),(127,413),(128,16913006640),(130,108203325485551235583762470),(131,120410818691186),(133,129195770634266),(135,98415552807026),(137,132501754732559),(138,8744810654212109779150),(148,14698143899),(152,10671579275),(153,10671579283),(154,37783101309053562094321711),(155,12013887643),(158,12617924778),(159,12617859226),(163,32342160285471891861487630),(165,136347831410803),(167,65285942272292748158779406),(168,71028856478344446218797103),(171,98968060182643),(173,9335106449724656681007),(174,103366039781530),(177,1053936882281431087),(180,12617924762),(181,157232243359758),(183,1441288230401482800),(186,113652235457531251960594505),(188,175926223011896),(190,2080555022),(192,1288077324264357913),(196,11946770586),(197,517972787932479526),(200,508942495175139342),(205,1080992568866095151),(207,76473450475217250927140911),(211,7084382987553854324783),(216,16980123837),(218,420),(219,36574175471422335386771481),(221,12953559213),(223,416),(226,139104933027954),(227,428),(228,424),(231,35737282273297),(232,2080587798),(239,1053940179675463727),(241,11611234443),(243,1053945678844493871),(244,139102919475354),(245,1058433333942378611),(250,12013690994),(253,63145794036037720617211347521329856569),(255,1080943079768686639),(257,134704335839346),(258,10551947485558790660121),(260,1657386792527724592),(261,1080943079768653871),(263,1139547609688113266),(264,1288079523287638030),(271,544999334170386520),(272,563016481593065532),(273,2914918868503522131982),(274,4612194984014454849553),(281,4362567728),(286,10671579270),(287,1139547611097391288),(288,12416622746),(289,76473745605121778149613683),(290,1711436585663037500),(293,563013732679901276),(294,76473745551076383328977010),(295,626472924366164553916940410994),(296,544997684231667760),(297,139104932823221),(303,9298280537014675341427),(304,626472924403049029917168238768),(305,139104060408001),(306,58830449360938),(310,139101174317210),(312,120409141100703),(316,9298276030116244635762),(317,12885360688),(319,168229104672791),(324,139104597409985),(325,136903292002418),(330,16980091048),(331,4169432579004432842799),(334,120960977576075),(337,4362567736),(338,103366173999219),(339,139104597278913),(340,4169450593402942357552),(341,2361439975203838165016),(345,1139531116141191322),(347,62126769504303),(348,139104060088490),(354,16980222125),(355,1116998822406758552),(356,846764151456030862),(357,93468824322163),(358,124259243548786),(361,234215219377815558),(362,139104060399809),(363,12148097178),(365,111834936590387714158649426),(378,508950192964624415),(382,9187514494833112236232),(410,1540279456911474710),(431,7674777890850203615367),(437,981902930294153331),(510,3547423),(520,3514715),(531,986406525491798130),(533,9298280537015010918515),(539,9187564034978970435768),(542,921139219441970303187357696050),(555,1139547610090455154),(561,986407080079450226),(562,1099002568590942322),(567,1121502422705283248),(574,4464512927989814886425),(577,136903762043084),(602,986406526230118514),(609,1824008982483238941),(621,1139547610426310770),(628,1139547609687883890),(641,1139547609419415666),(664,297139463225581012236298698758),(667,43433863667734),(670,2914878330610391531537),(687,1139547610694828146),(689,62126769537071),(701,9335174029561348718773),(706,71032878391039900127920242),(728,35737886384145),(733,990912328974811250),(743,1121528811319795827),(748,1441214007528095791),(750,121510397894811),(762,1139547610090717298),(764,1139547611097440370),(792,136353804386393),(794,8154429267762761384050),(818,117657945956491),(819,986407080079573106),(820,218254266155014),(823,222652312666118),(827,3514655),(840,3383583),(861,3481903),(863,3547439),(880,3547457),(890,1121528812863676616),(893,3514703),(897,3449175),(912,3481959),(921,1017933926738837618),(925,932356183070220359),(929,136352327991353),(933,3449203),(936,12322780866295170981919),(946,128658296430691),(947,111225787599529898595065903),(956,28724166703),(957,5756032738067560767504),(964,1080969473349263407),(1005,1053963273782313099),(1019,1035942827086372998),(1054,12766097227253968789533),(1063,1139547610761625714),(1071,9298280541962477576307),(1083,14832836817),(1090,3449209),(1103,1441214007528063023),(1113,139102919409818),(1131,16980353224),(1157,3416411),(1185,986406530055766216),(1198,13651153631026661179442),(1209,3481963),(1213,3416427),(1229,3449191),(1237,14564384972),(1240,16711885004),(1247,14832853192),(1257,9335151511563212128460),(1273,79167991570447),(1286,13356005721448725102666),(1298,139104597409992),(1302,8486475169637500305608),(1305,136903963369680),(1308,13208413754460270772294),(1372,711653963477475462),(1373,12765709898993713274909),(1379,936862535235256395),(1386,7600923328665922953231),(1398,139104597401805),(1413,968361341193699466),(1414,1139544862318362829),(1468,1080981022584717456),(1471,1139547609419415733),(1484,120410953375858),(1493,119853948723275),(1499,1819489987075645487),(1515,117657944973335),(1522,6604650535400697315462),(1533,31131758528153741401669642),(1535,117658348617751),(1541,1695856),(1557,12175837419852752576522),(1570,9335106460720444039306),(1583,1925232),(1599,7969961829221736317074),(1607,132505916866772),(1612,9187460452737296728210),(1624,113260301246479),(1665,13872496542763753201720),(1668,1823983689688825871),(1681,1121524412400894064),(1682,79169199677487),(1683,936862535503691847),(1688,136904834941030),(1707,981871590655615111),(1720,9335151511563211907253),(1739,932332544376094859)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574520 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x88412283c30155 0xe605682d30502 0xe40d480130315 0x19dc0be816b0076) (w 0x1d2c2e68769038e 0x7243908175036a 0x44c01cc0ff0eb6 0x1d94407814b1012)) (q (w 0x201c3e982db1022 0x3c01881b50e96 0x5a2018c02d003e 0xa040bc87ff0376) (w 0x17b42e6826704fe 0x3fc36b81f317f6 0x436281b50e96 0x6f429840018352))) (q (q (w 0x1ec06c801306f2 0xbcc151404d8316 0x1ffc14d8011176e 0x68c69185cf0c52) (w 0x1340d480010cde 0x5f40b580a50076 0x2c408860f0b52 0x1aec0e38677004e)) (q (w 0x201c0da874b0392 0x164c08988090eca 0x3c01680310fa6 0x155c1444001803e) (w 0x15cc23e82aa8023 0xf421c81fb0ae2 0x14944ae8d03043e 0x2044313880f0296)))) (q (q (q (w 0x74c133828f0022 0x39c16b824102d2 0x1d6c39c827d065e 0x72435d80ff0ed2) (w 0x202c00581b50e96 0x201c3e9880b0036 0x35c2008c00f0002 0x6e0d0815b051e)) (q (w 0x39c00d803301c1 0xfb45638264803f 0x28e4128821d06a2 0x1740e48721020a) (w 0xe44693818a805b 0x1d9c506804307da 0x203c2bd881101c2 0xb9402e8cb1005a))) (q (q (w 0x1ffc2b18191046e 0x202c3b28809003e 0x25cc00888070fa6 0x3fc0e480270e72) (w 0x3b2008c001001e 0x11ba00fc1c90d76 0x9041a2403181ce 0x164c008403381ce)) (q (w 0x7540528bfa807b 0x7c06c817d03b6 0x6d43a581c90d76 0x1ffc1178bfa8087) (w 0x9f43078031009a 0xe2018c22d0b52 0xc440782db0296 0x5ac02180a50076))))) (q (q (q (q (w 0x9f4408811302fa 0x72435d81c70cee 0x1f4c40381b50e96 0x10a018c8090eca) (w 0x1f4c403827d0226 0x4c28c40399012 0x29401d866f17f6 0x71c33b817d02d6)) (q (w 0x6d43a581c90e42 0x86407a85188027 0x8bc5db80130436 0xe411680330ffe) (w 0x1d9440480310c5a 0x72439088070fa6 0x9f40078011007a 0x42408540018002))) (q (q (w 0x463e9800f0002 0x55c05885bd0571 0x4e0cf80bb026e 0x9fc142802d0879) (w 0x1b5c44f8563046e 0x302c0da874b01fe 0x202440387650ffe 0x1d5436380571002)) (q (w 0x1d2c0e880a51a12 0x4084816b036a 0x44007802707fa 0x30aa016c62d0fa6) (w 0x99404080bd077a 0x6c15281d30082 0xb401780130362 0x2024403800b0eca)))) (q (q (q (w 0x19a437780cf00ae 0x6d43a581d1014a 0x9c1fe816b00d6 0x42400787d3001a) (w 0x1462006c0110002 0x86410483910e76 0x3842b38a0d043a 0x266c07f87391016)) (q (w 0x1d940df897b036a 0x204402e8809100e 0x5ac400800d0b2e 0x9c1fe87d300ae) (w 0x3c00080110212 0x3c45d587508003 0x36007847306a2 0xba008c5950001))) (q (q (w 0x33c3ff8109001a 0x5f40c880570df6 0x2c400800f038e 0x442d0880b1012) (w 0x32c2005c7d30002 0x4007800b0b42 0x1e2a005c0010b36 0x892006c7ff039e)) (q (w 0x1ffc0cb878b0472 0x202c400800f0322 0x16542cd88111012 0x1f4c000800f1962) (w 0x600085a10016 0x2e14f82f102f1 0x26fc3ed829d1285 0x4e07b857a8023)))))) (q (q (q (q (q (w 0x6e007808b17c9 0xb240e9805d003d 0x152016c2e5027e 0xbe409a403183a6) (w 0x55c0d081628067 0x77a01cc1df0596 0x8ca01dc00f0036 0x74c138402d805a)) (q (w 0x1afc2ec80ed05ca 0x3494016403d8dc2 0x401a87ff0072 0x1241654041801e) (w 0x60c00040438072 0x1542c987888093 0x74c029c00f009b 0x7ac024801b0312))) (q (q (w 0xb43ff401b8002 0x16c43c5402d8f12 0x15e3a187ff00ab 0x14f200dc59d0035) (w 0x1ffc400878b05ca 0x3c009815702d2 0x323a02dc2cb03a6 0xdac29c81a704c2)) (q (w 0x16c37a823f0696 0x40c1800f0912 0x16456a801e80b7 0x1e242ca8022803f) (w 0x16c0df897b003e 0x74c0f180511166 0x400481830596 0x4200fc00f0036)))) (q (q (q (w 0x3c01c819b0112 0x2de4519401181ae 0x8e244842b04be 0x34c4019c4c70065) (w 0x1eec40288091022 0x2bc28580230ffe 0x1e7a008c00f0022 0x8e2d882a30ef6)) (q (w 0x100c21b87ff0536 0x165442f82fd145a 0x3c00d84890022 0x1ffa008c01f0092) (w 0x12400887430046 0x46012801f001e 0x11a00fc789008d 0x1b843ff878b046a))) (q (q (w 0x10c0bb4047804e 0x6c000801101de 0x12401d4011801e 0x6c0008011000e) (w 0x1e241218020800f 0x462d081830b2e 0x8601386e1003d 0x3c00081830b2e)) (q (w 0x3c0208011000e 0x400381830036 0x3bc6cb80088023 0x4600080070022) (w 0x3c0c185970059 0x1e0088001000e 0xb2c0e9818300a5 0x16740008007000a))))) (q (q (q (q (w 0x14001800f0072 0x5fc0004003800e 0x18c40540038006 0x1e0c28000800b) (w 0x164c00f40038006 0x2dfa008c0270dc2 0xa6c152825309ea 0x1ffc0ff820b05ca)) (q (w 0x442c9804d03a6 0x9ea008c049001e 0x12400785930f12 0x4f2008c0110e86) (w 0x1ffc0ff82e50062 0x4cc3c4801302ae 0x4400080030092 0xd8c37a401b801e))) (q (q (w 0x4074848908e6 0x104400d8009007e 0x4a409980110ef2 0xc08480010262) (w 0x8d40804009801e 0x3c3ff80090f16 0x15c00740098092 0x40bf80490012)) (q (w 0x2004002878a8013 0x1afc3bc86fb1012 0x1607f8739004e 0x2600081850011) (w 0xd7c1a740118b3a 0xa941628c450766 0x4a4098800f03ce 0xc09981570012)))) (q (q (q (w 0x7fc3ff401b8002 0x5cc069801b05ca 0x242d08183047a 0x4c0008003001e) (w 0x165c00440038022 0x1ffa001c0030023 0x1b84024878902de 0x44001800f004e)) (q (w 0x82001c001030a 0x4001800f0306 0x5fc00380090b2e 0x17740ae40018002) (w 0x191c072828b0ab2 0x26c10782950576 0xe2af81c50a06 0x3aa003caed1361))) (q (q (w 0x202a004c4fb0fee 0x1f4c400800f05ea 0x3a008c5930ffe 0x20043e980138a6e) (w 0xa4402401b97fe 0x200200fc0250f76 0x2eda009cbff0026 0x130c407816f0016)) (q (w 0x1a441ba84890dae 0x30c111814f028e 0x1eec1cb81110422 0x20240278025100a) (w 0x2004007800100ea 0x72005c0110ffe 0x2c0094011809e 0x26c4107400b8fa6))))))) (q (q (q (q (q (w 0x40e285f9161a 0x4a45cc81e88027 0x12d40488b0a803b 0x860948b990182) (w 0x40e280070005 0x403081008007 0x1c0018100800f 0x166c2c9880b046e)) (q (w 0x542001c7ff001e 0x203c00780210c62 0x1e000859b100e 0x11dc31883ed01b5) (w 0x3c29281b7052e 0x317c40787a50002 0x1d0c2cd8807000e 0xe3ff800b0006))) (q (q (w 0x40e284d100c9 0x1d143b38810800f 0x202c01e83f3000e 0x1a411a88090252) (w 0x3c40081830f16 0x4c02f8810800f 0x1eec3c58235000e 0xc3ff818302f6)) (q (w 0x12003c00b001e 0x3c00187ff0306 0x12c00a40058016 0x127c1a483b10cca) (w 0x7426888b3191e 0x560008129020e 0x5ec00a81830045 0x2c0038743000a)))) (q (q (q (w 0x1600780030ffe 0xb943c583f30551 0x289427481830aca 0x71426d849711ae) (w 0x3c40582370002 0x1c0198810800f 0x943dd880b100a 0x1ffc0cd88011012)) (q (w 0x2c002800f0006 0x4c0c180468007 0xe005800f0006 0x3c3ff818300a9) (w 0xe00580030e86 0x221401540058b3a 0x1d0c3ff889f0db6 0x168400140079016))) (q (q (w 0x714232824e8017 0x1400585050006 0xadc3ff40138002 0x202c0098743001e) (w 0x274a009c0030b2e 0x93401b82b309a2 0x71422b85f503ea 0xc00580050a0a)) (q (w 0x2c00380130002 0xa002c013001e 0x16ea002c0050b2e 0x109c1d083eb10ee) (w 0x31fc087848306ce 0x45cc82cd0e66 0x8dc0804007806a 0x1400787ff1016))))) (q (q (q (q (w 0x22001c0030b2e 0x155c4d5826d1aae 0x32402282630afa 0xc017859b031e) (w 0x134408a40058002 0x2601782d51732 0xbc06f82030131 0x16540cb80168017)) (q (w 0x40018009031e 0x2c2c189aa8027 0x98c00982a70336 0x140c78009008a) (w 0xc000800f005e 0x18d42ae82cc800b 0x118c03f8c7f1572 0x121c0008b990cce))) (q (q (w 0x2002004c0010b0a 0x3c00487d3003e 0x2f5a004c01b0b36 0x1400085370022) (w 0x1f4c400800f0012 0x27a004c5a1000b 0x17d41e880191932 0x6c4274884f000e)) (q (w 0x167428282cd0b2e 0x2e0008003005e 0xc00782c702b5 0x201c10f880e8023) (w 0x441018c7f08ee 0xb3400580c50bca 0x16742cb880b0a0a 0x140018001005e)))) (q (q (q (w 0x20f4402400b8012 0xb34003848918fe 0x943dd87d30002 0x5f40cb89f2800f) (w 0x6fc485800717fe 0x1f4c0048505001e 0xc002859d1022 0x20c12540078016)) (q (w 0x201440584c71576 0x9e2008c04f0b2e 0x103c0848805020e 0x18c419a8181040a) (w 0x2024008880317fe 0x943dd859d0a0a 0x71c381890b0cee 0x1e9440881b5037e))) (q (w 0x2400580070fa6 0xc0c28001000a 0x64c006800e8003 0x40bf87d30002) (w 0x1032a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h59 h61 h80 h91 h95 h112 h119 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z4038 u27 27) u91 91),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1100,(R u112 Z2046 112),Z3003⟩,⟨Z340,(R u18 Z1293 18),(R u112 Z2250 112),Z3395⟩,⟨(R Z591 u16 16),Z1527,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3718⟩,⟨(R u80 Z811 80),(R u98 Z1827 98),Z2789,Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4063,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1153 u55 55),Z2094,Z3117⟩,⟨Z406,Z1410,Z2276,Z3491⟩,⟨Z634,Z1552,(R Z2644 u123 123),Z3789⟩,⟨(R u82 Z910 82),Z1880,(R u127 (R u119 Z2849 119) 127),Z3918⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4112,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1199,(R u34 Z2131 34),Z3222⟩,⟨Z455,(R Z1445 u91 91),Z2329,Z3546⟩,⟨Z665,(R u80 Z1644 80),(R Z2694 u114 114),Z3830⟩,⟨(R u82 Z998 82),(R u34 Z1917 34),(R u119 Z2892 119),Z3949⟩⟩,⟨⟨⟨Z305,Z4156,Z305,Z305⟩,Z1229,(R Z2193 u59 59),(R u63 Z3273 63)⟩,⟨Z543,(R Z1498 u125 125),(R u112 Z2370 112),Z3619⟩,⟨Z722,Z1780,(R u119 Z2742 119),Z3861⟩,⟨Z1051,(R Z1983 u55 55),(R Z2962 u123 123),Z3976⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z4045 u27 27) u91 91),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1113 82),(R u112 Z2055 112),(R Z3015 u114 114)⟩,⟨Z346,(R u18 Z1306 18),(R u112 Z2255 112),Z3434⟩,⟨Z618,Z1533,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3724⟩,⟨(R u112 (R u80 Z816 80) 112),(R u98 Z1837 98),Z2799,Z3900⟩⟩,⟨⟨⟨Z159,Z4069,Z159,Z159⟩,(R u119 Z1171 119),Z2103,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u1 Z423 1),Z1414,(R Z2300 u61 61),Z3498⟩,⟨Z648,(R u63 Z1568 63),Z2656,Z3803⟩,⟨Z936,Z1893,Z2859,Z3928⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4119,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1205,(R u98 Z2151 98),(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z507 u66 66),Z1455,Z2348,Z3582⟩,⟨Z680,(R u98 Z1735 98),Z2710,Z3835⟩,⟨(R u82 Z1009 82),(R u98 Z1937 98),Z2912,Z3956⟩⟩,⟨⟨⟨Z310,Z4161,Z310,Z310⟩,Z1242,Z2200,Z3321⟩,⟨Z556,Z1502,(R u63 Z2396 63),Z3637⟩,⟨(R Z747 u16 16),Z1792,Z2756,Z3873⟩,⟨Z1064,(R u119 Z1990 119),Z2968,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4049 u27 27) u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1121 82),Z2065,(R Z3092 u59 59)⟩,⟨Z356,(R u82 Z1325 82),(R u112 Z2261 112),Z3460⟩,⟨Z622,Z1539,Z2604,Z3738⟩,⟨(R u80 Z820 80),Z1852,(R Z2804 u114 114),Z3906⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4077,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1187,(R Z2112 u97 97),Z3197⟩,⟨(R u65 Z437 65),Z1436,Z2309,Z3524⟩,⟨Z654,Z1617,(R Z2673 u50 50),Z3810⟩,⟨(R (R Z965 u81 81) u91 91),(R Z1901 u97 97),(R Z2880 u55 55),Z3935⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4127,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1214,(R u98 Z2160 98),(R u63 Z3236 63)⟩,⟨Z513,(R Z1473 u61 61),(R u112 Z2358 112),Z3596⟩,⟨(R Z692 u16 16),Z1746,(R (R Z2726 u55 55) u61 61),Z3841⟩,⟨Z1021,(R u98 Z1948 98),(R (R Z2938 u59 59) u61 61),Z3963⟩⟩,⟨⟨⟨Z317,Z4165,Z317,Z317⟩,(R (R Z1259 u17 17) u27 27),(R (R Z2219 u111 111) u123 123),Z3327⟩,⟨(R Z563 u91 91),Z1512,(R u63 Z2402 63),Z3670⟩,⟨(R u80 Z751 80),(R Z1798 u97 97),Z2767,Z3877⟩,⟨(R Z1072 u81 81),Z2017,Z2978,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4055,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1132,Z2077,(R Z3096 u59 59)⟩,⟨(R Z377 u16 16),Z1337,(R u112 Z2267 112),Z3465⟩,⟨Z630,Z1547,(R (R Z2620 u55 55) u59 59),Z3763⟩,⟨(R u80 Z824 80),Z1867,(R u127 (R u119 Z2841 119) 127),Z3913⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4108,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1192,(R u34 Z2119 34),(R Z3201 u61 61)⟩,⟨(R u65 Z447 65),Z1440,(R Z2324 u111 111),Z3538⟩,⟨Z659,(R Z1630 u16 16),Z2690,Z3826⟩,⟨(R u18 Z972 18),(R u34 Z1906 34),(R Z2884 u55 55),Z3940⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4132,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1224,Z2170,(R u63 Z3266 63)⟩,⟨Z521,Z1490,Z2365,Z3615⟩,⟨(R u80 Z700 80),Z1764,Z2733,Z3854⟩,⟨Z1038,Z1958,Z2958,Z3969⟩⟩,⟨⟨Z329,(R (R Z1283 u81 81) u91 91),Z2227,Z3339⟩,⟨Z574,Z1516,(R u112 (R u80 Z2479 80) 112),Z3684⟩,⟨(R u80 Z805 80),(R u34 Z1802 34),(R Z2779 u50 50),Z3882⟩,⟨(R u18 Z1083 18),Z2041,Z2994,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4039 u27 27) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1103 82),(R u112 Z2051 112),Z3004⟩,⟨Z341,(R u18 Z1297 18),Z2252,Z3399⟩,⟨(R u80 Z597 80),Z1528,Z2525,Z3719⟩,⟨(R u112 (R u80 Z812 80) 112),(R u98 Z1828 98),Z2793,Z3895⟩⟩,⟨⟨⟨Z139,Z4064,Z139,Z139⟩,(R Z1154 u55 55),Z2096,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z417 1),Z1411,Z2294,Z3493⟩,⟨Z637,(R u63 Z1557 63),Z2647,Z3794⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1886,(R u127 (R u119 Z2850 119) 127),Z3919⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4113,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1200,(R u34 Z2134 34),Z3223⟩,⟨Z460,Z1447,Z2336,Z3553⟩,⟨Z666,(R u80 Z1649 80),(R Z2695 u114 114),Z3831⟩,⟨(R u82 Z1000 82),(R u34 Z1922 34),Z2897,Z3950⟩⟩,⟨⟨⟨Z306,Z4157,Z306,Z306⟩,Z1231,(R Z2195 u59 59),Z3317⟩,⟨Z545,(R (R Z1499 u95 95) u125 125),(R u112 Z2371 112),Z3620⟩,⟨Z724,Z1781,(R Z2751 u125 125),Z3864⟩,⟨Z1057,(R Z1984 u55 55),(R (R Z2964 u123 123) u125 125),Z3977⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4046 u27 27) u91 91),Z88,Z88⟩,(R u82 Z1115 82),(R u112 Z2057 112),(R Z3016 u114 114)⟩,⟨Z349,(R u82 Z1316 82),(R u112 Z2256 112),Z3439⟩,⟨Z619,Z1534,Z2594,Z3733⟩,⟨(R u80 Z817 80),(R u98 Z1839 98),(R Z2800 u114 114),(R (R Z3901 u27 27) u91 91)⟩⟩,⟨⟨⟨Z173,Z4073,Z173,Z173⟩,(R Z1176 u95 95),Z2106,(R Z3123 u128 128)⟩,⟨(R u1 Z424 1),(R Z1415 u27 27),(R Z2301 u61 61),Z3500⟩,⟨Z650,(R u63 Z1569 63),Z2664,Z3805⟩,⟨(R (R Z938 u17 17) u27 27),Z1898,Z2871,Z3929⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4120,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1210,(R u98 Z2154 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z509 u66 66),(R Z1469 u61 61),Z2349,Z3589⟩,⟨Z681,(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),Z3837⟩,⟨(R u82 Z1010 82),(R u98 Z1938 98),(R (R Z2933 u59 59) u61 61),Z3957⟩⟩,⟨⟨⟨Z314,Z4162,Z314,Z314⟩,Z1245,Z2211,Z3323⟩,⟨(R Z559 u91 91),Z1503,(R u63 Z2398 63),Z3639⟩,⟨(R Z748 u16 16),(R Z1793 u97 97),Z2757,Z3874⟩,⟨Z1069,(R Z2006 u111 111),Z2969,(R (R Z4017 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4050,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1126,Z2067,(R Z3093 u59 59)⟩,⟨Z363,(R u82 Z1329 82),(R u112 Z2262 112),Z3462⟩,⟨Z625,Z1541,Z2610,Z3739⟩,⟨(R u112 (R u80 Z821 80) 112),Z1854,(R u127 (R u119 Z2834 119) 127),Z3907⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4078,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1188,(R Z2114 u97 97),(R Z3198 u61 61)⟩,⟨(R u65 Z440 65),Z1437,Z2311,Z3525⟩,⟨Z656,(R Z1627 u16 16),Z2678,Z3813⟩,⟨(R (R Z967 u81 81) u91 91),(R Z1903 u97 97),(R Z2881 u55 55),Z3936⟩⟩,⟨⟨⟨Z244,Z4128,Z244,Z244⟩,Z1216,(R u98 Z2161 98),(R u63 Z3246 63)⟩,⟨Z516,Z1478,(R u112 Z2359 112),Z3601⟩,⟨(R Z694 u16 16),Z1751,(R u119 Z2727 119),Z3847⟩,⟨Z1023,(R u98 Z1949 98),Z2946,(R (R Z3964 u27 27) u91 91)⟩⟩,⟨⟨⟨Z318,Z4167,Z318,Z318⟩,Z1268,(R (R Z2221 u111 111) u123 123),Z3328⟩,⟨(R Z564 u91 91),Z1513,(R u112 Z2472 112),Z3680⟩,⟨(R u80 Z752 80),Z1799,Z2768,Z3879⟩,⟨Z1076,Z2021,(R Z2989 u50 50),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4059,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1135,Z2080,Z3111⟩,⟨(R Z378 u16 16),Z1394,(R u112 Z2268 112),Z3467⟩,⟨Z631,Z1549,Z2623,Z3774⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1868,(R u127 (R u119 Z2843 119) 127),Z3914⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4109,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1196,(R u34 Z2122 34),(R Z3202 u61 61)⟩,⟨(R u65 Z449 65),(R Z1441 u91 91),(R (R Z2325 u111 111) u125 125),Z3540⟩,⟨Z660,(R Z1631 u16 16),Z2691,Z3827⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),(R u119 Z2888 119),(R (R Z3944 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4153,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1226,Z2174,(R u63 Z3268 63)⟩,⟨Z525,(R (R Z1495 u95 95) u125 125),(R u112 Z2367 112),Z3616⟩,⟨(R u80 Z701 80),Z1765,Z2736,Z3858⟩,⟨Z1039,Z1959,(R (R Z2959 u123 123) u125 125),Z3970⟩⟩,⟨⟨Z330,(R (R Z1285 u81 81) u91 91),Z2233,Z3341⟩,⟨Z585,Z1519,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3686⟩,⟨(R u112 (R u80 Z807 80) 112),(R u34 Z1810 34),Z2781,Z3883⟩,⟨(R u18 Z1087 18),(R u112 Z2042 112),Z2995,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4040 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1107 82),(R u112 Z2052 112),Z3010⟩,⟨Z343,(R u18 Z1299 18),Z2253,Z3410⟩,⟨(R u80 Z604 80),Z1529,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3721⟩,⟨(R u112 (R u80 Z813 80) 112),(R u98 Z1829 98),Z2794,Z3896⟩⟩,⟨⟨⟨Z141,Z4067,Z141,Z141⟩,(R Z1155 u55 55),Z2097,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u1 Z420 1),Z1412,(R Z2297 u61 61),Z3495⟩,⟨Z638,(R u63 Z1562 63),Z2652,Z3800⟩,⟨Z917,Z1887,(R u127 (R u119 Z2852 119) 127),(R (R Z3923 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4114,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1201,(R u98 Z2145 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z471,Z1452,Z2338,Z3559⟩,⟨Z671,(R (R Z1654 u95 95) u128 128),(R Z2696 u114 114),Z3832⟩,⟨(R u82 Z1007 82),(R u98 Z1932 98),Z2901,Z3951⟩⟩,⟨⟨⟨Z308,Z4158,Z308,Z308⟩,Z1234,(R Z2196 u59 59),Z3318⟩,⟨Z547,Z1500,Z2380,Z3632⟩,⟨(R Z745 u16 16),Z1789,Z2753,Z3866⟩,⟨Z1058,Z1985,Z2965,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4047 u27 27) u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1119 82),Z2060,(R Z3017 u114 114)⟩,⟨Z350,(R u82 Z1319 82),Z2257,Z3451⟩,⟨Z620,Z1535,Z2597,Z3735⟩,⟨(R u112 (R u80 Z818 80) 112),(R u98 Z1841 98),(R Z2801 u114 114),Z3902⟩⟩,⟨⟨⟨Z174,Z4074,Z174,Z174⟩,Z1182,Z2109,Z3177⟩,⟨(R u1 Z426 1),Z1432,(R Z2302 u61 61),Z3517⟩,⟨Z652,(R u63 Z1573 63),Z2665,Z3806⟩,⟨Z949,(R Z1899 u97 97),Z2872,Z3930⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4122,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1212,(R u98 Z2157 98),(R Z3229 u128 128)⟩,⟨(R Z511 u66 66),(R Z1470 u61 61),(R u112 Z2356 112),Z3591⟩,⟨Z690,(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3839⟩,⟨(R u82 Z1011 82),(R u98 Z1942 98),(R (R Z2934 u59 59) u61 61),Z3959⟩⟩,⟨⟨⟨Z315,Z4163,Z315,Z315⟩,Z1254,(R (R Z2217 u111 111) u123 123),Z3324⟩,⟨(R Z561 u91 91),Z1504,(R u63 Z2399 63),Z3641⟩,⟨(R Z749 u16 16),(R Z1795 u97 97),Z2761,Z3875⟩,⟨(R Z1070 u81 81),Z2011,Z2972,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4053,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,Z2074,(R Z3094 u59 59)⟩,⟨(R Z374 u16 16),(R u82 Z1331 82),Z2265,Z3463⟩,⟨Z627,Z1542,(R (R Z2615 u55 55) u59 59),Z3741⟩,⟨(R u112 (R u80 Z822 80) 112),Z1855,(R u127 (R u119 Z2837 119) 127),Z3908⟩⟩,⟨⟨⟨Z194,Z4103,Z194,Z194⟩,Z1190,(R Z2115 u97 97),(R Z3199 u61 61)⟩,⟨(R u65 Z443 65),Z1438,Z2320,Z3528⟩,⟨Z657,Z1628,Z2681,Z3817⟩,⟨Z970,(R Z1904 u97 97),(R Z2882 u55 55),Z3938⟩⟩,⟨⟨⟨Z249,Z4129,Z249,Z249⟩,Z1217,(R u98 Z2163 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z517,Z1479,Z2361,Z3613⟩,⟨(R Z695 u16 16),Z1752,(R u119 Z2729 119),Z3848⟩,⟨Z1027,(R u98 Z1950 98),Z2947,Z3965⟩⟩,⟨⟨Z320,Z1280,(R (R Z2222 u111 111) u123 123),Z3335⟩,⟨Z568,Z1514,(R u112 (R u80 Z2474 80) 112),Z3682⟩,⟨(R u80 Z755 80),(R u34 Z1800 34),(R Z2776 u50 50),Z3880⟩,⟨(R u18 Z1077 18),Z2027,(R Z2991 u50 50),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4060,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1141,Z2091,Z3112⟩,⟨(R Z379 u16 16),Z1406,Z2269,Z3488⟩,⟨Z632,Z1550,(R u119 Z2626 119),Z3784⟩,⟨(R u82 Z906 82),Z1872,(R u127 (R u119 Z2846 119) 127),Z3916⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4110,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1197,(R u34 Z2125 34),Z3220⟩,⟨(R u65 Z450 65),(R Z1443 u91 91),(R (R Z2326 u111 111) u125 125),Z3542⟩,⟨Z663,(R Z1632 u16 16),Z2692,Z3828⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),(R u119 Z2889 119),Z3945⟩⟩,⟨⟨⟨Z300,Z4154,Z300,Z300⟩,Z1227,Z2185,(R u63 Z3269 63)⟩,⟨(R Z536 u27 27),(R (R Z1496 u95 95) u125 125),(R u112 Z2368 112),Z3617⟩,⟨(R u80 Z709 80),Z1777,(R u119 Z2738 119),Z3859⟩,⟨(R Z1044 u17 17),(R Z1979 u55 55),(R (R Z2960 u123 123) u125 125),Z3971⟩⟩,⟨⟨Z332,Z1288,Z2239,Z3385⟩,⟨(R Z588 u16 16),Z1520,Z2488,Z3688⟩,⟨(R u80 Z809 80),(R u34 Z1811 34),Z2787,Z3884⟩,⟨(R u18 Z1089 18),Z2044,Z2997,(R (R Z4034 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4044 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1109 82),(R u112 Z2054 112),(R Z3013 u114 114)⟩,⟨Z344,(R u18 Z1303 18),(R u112 Z2254 112),Z3424⟩,⟨Z615,Z1530,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3722⟩,⟨(R u80 Z814 80),(R u98 Z1836 98),Z2795,Z3897⟩⟩,⟨⟨⟨Z146,Z4068,Z146,Z146⟩,(R u119 Z1159 119),Z2102,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u1 Z421 1),Z1413,(R Z2299 u61 61),Z3496⟩,⟨Z647,(R u63 Z1563 63),Z2655,Z3801⟩,⟨Z924,Z1892,(R u119 Z2855 119),Z3924⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4118,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1202,(R u98 Z2148 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z472,Z1453,Z2339,Z3560⟩,⟨Z679,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2700,Z3833⟩,⟨(R u82 Z1008 82),(R u98 Z1936 98),(R Z2911 u128 128),Z3955⟩⟩,⟨⟨⟨Z309,Z4160,Z309,Z309⟩,Z1235,Z2198,Z3319⟩,⟨Z551,Z1501,(R u63 Z2394 63),Z3635⟩,⟨(R Z746 u16 16),Z1790,Z2755,Z3868⟩,⟨Z1063,(R u119 Z1987 119),Z2966,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4048 u27 27) u91 91),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1120 82),Z2064,Z3071⟩,⟨Z351,(R u82 Z1323 82),Z2258,Z3458⟩,⟨Z621,Z1536,Z2598,Z3737⟩,⟨(R u112 (R u80 Z819 80) 112),Z1850,(R Z2802 u114 114),Z3903⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4075,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1184,(R Z2111 u97 97),Z3196⟩,⟨Z429,Z1433,Z2307,Z3521⟩,⟨Z653,Z1606,(R Z2671 u50 50),Z3809⟩,⟨(R (R Z964 u81 81) u91 91),(R Z1900 u97 97),Z2876,Z3934⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4123,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1213,(R u98 Z2158 98),(R u63 Z3235 63)⟩,⟨Z512,(R Z1471 u61 61),(R u112 Z2357 112),Z3595⟩,⟨Z691,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2724 u55 55) u61 61),Z3840⟩,⟨(R u82 Z1012 82),(R u98 Z1943 98),(R (R Z2935 u59 59) u61 61),Z3960⟩⟩,⟨⟨⟨Z316,Z4164,Z316,Z316⟩,(R (R Z1256 u17 17) u27 27),(R Z2218 u111 111),Z3325⟩,⟨(R Z562 u91 91),Z1510,(R u63 Z2401 63),Z3665⟩,⟨Z750,(R Z1796 u97 97),Z2762,Z3876⟩,⟨(R Z1071 u81 81),Z2014,Z2977,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4054,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1130,Z2076,(R Z3095 u59 59)⟩,⟨(R Z375 u16 16),(R u82 Z1332 82),(R u112 Z2266 112),Z3464⟩,⟨Z628,Z1546,(R (R Z2616 u55 55) u59 59),Z3756⟩,⟨(R u112 (R u80 Z823 80) 112),Z1866,(R u127 (R u119 Z2840 119) 127),Z3912⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4104,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1191,(R Z2116 u97 97),(R Z3200 u61 61)⟩,⟨(R u65 Z446 65),Z1439,(R (R Z2323 u111 111) u125 125),Z3536⟩,⟨Z658,(R Z1629 u16 16),Z2682,Z3823⟩,⟨(R u18 Z971 18),Z1905,(R Z2883 u55 55),Z3939⟩⟩,⟨⟨⟨Z261,Z4131,Z261,Z261⟩,Z1223,Z2166,(R u63 Z3265 63)⟩,⟨Z519,Z1481,Z2363,Z3614⟩,⟨(R u80 Z699 80),Z1763,(R u119 Z2730 119),Z3849⟩,⟨Z1032,Z1955,Z2948,Z3966⟩⟩,⟨⟨Z323,(R (R Z1282 u81 81) u91 91),Z2223,Z3337⟩,⟨Z573,Z1515,(R u112 (R u80 Z2476 80) 112),Z3683⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1801 34),(R Z2778 u50 50),Z3881⟩,⟨(R u18 Z1081 18),(R u112 Z2039 112),Z2992,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4061,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1151 u55 55),Z2093,Z3113⟩,⟨Z402,Z1407,Z2273,Z3489⟩,⟨Z633,Z1551,(R u119 Z2632 119),Z3787⟩,⟨(R u82 Z907 82),(R Z1874 u33 33),(R u127 (R u119 Z2847 119) 127),Z3917⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4111,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1198,(R u34 Z2128 34),Z3221⟩,⟨(R u65 Z452 65),(R Z1444 u91 91),(R (R Z2328 u111 111) u125 125),Z3543⟩,⟨Z664,Z1643,Z2693,Z3829⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),(R u119 Z2891 119),Z3946⟩⟩,⟨⟨⟨Z302,Z4155,Z302,Z302⟩,Z1228,(R Z2191 u59 59),(R u63 Z3271 63)⟩,⟨Z542,(R (R Z1497 u95 95) u125 125),(R u112 Z2369 112),Z3618⟩,⟨(R u80 Z713 80),Z1779,(R u119 Z2739 119),Z3860⟩,⟨(R Z1046 u17 17),(R Z1982 u55 55),(R (R Z2961 u123 123) u125 125),Z3975⟩⟩,⟨⟨Z333,(R u18 Z1290 18),Z2243,Z3392⟩,⟨(R Z590 u16 16),Z1521,Z2499,Z3716⟩,⟨(R u112 (R u80 Z810 80) 112),(R u98 Z1826 98),Z2788,Z3885⟩,⟨(R u18 Z1094 18),(R u112 Z2045 112),Z2998,(R (R Z4035 u27 27) u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
