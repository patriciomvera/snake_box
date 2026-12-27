import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2505256 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 548899) (lf 90119) (lf 90119)) (lf 1482915) (lf 15638012041) (lf 16175194319)) (node (node (lf 1171471) (lf 13825065027) (lf 1171471) (lf 1171471)) (lf 4094042157) (lf 132505178579089) (lf 1121530463204868280)) (node (lf 99516339626131) (lf 102816619585683) (lf 123709622509721) (lf 3195205)) (node (lf 10671579283) (lf 102816283967642) (lf 1908965) (lf 123154966773776))) (node (node (node (lf 2617434119) (lf 2064419) (lf 2617434119) (lf 2617434119)) (lf 100617059377319) (lf 6241787981) (lf 1085498367919587536)) (node (node (lf 113809185431687) (lf 123159664394326) (lf 113809185431687) (lf 113809185431687)) (lf 1360112928808026126) (lf 117661972979858) (lf 3449251)) (node (lf 100615582834835) (lf 1396146674501828646) (lf 14832787659) (lf 3473751)) (node (lf 120956816408716) (lf 1581240) (lf 1908841) (lf 113259898847256))) (node (node (node (lf 110510650499207) (lf 105565330604086) (lf 110510650499207) (lf 110510650499207)) (lf 2751782921) (lf 1504246261309063182) (lf 139104933028021)) (node (node (lf 7600842271574514024582) (lf 16108003440) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 62126769446957) (lf 1540279456911376406) (lf 3490079)) (node (lf 7895918115861830975622) (lf 35737953558581) (lf 15101304989) (lf 3211625)) (node (lf 18144022470681) (lf 56630151028807) (lf 136904835670185) (lf 113260167282716))) (node (node (node (lf 10403029131) (lf 1523813) (lf 10403029131) (lf 10403029131)) (lf 8560118009301034123400) (lf 53331750412305) (lf 1693419988130267224)) (node (lf 1812111379) (lf 132503030833297) (lf 1777753) (lf 3506479)) (node (lf 972878684850667656) (lf 101717107875993) (lf 53332555800609) (lf 3506553)) (node (lf 35736342700049) (lf 1035945575462789254) (lf 130857051963562) (lf 117658348077086)))) (node (node (node (node (lf 1335431) (lf 14362001443) (lf 1335431) (lf 1335431)) (lf 1482925) (lf 1486229663507824650) (lf 1958063)) (node (node (lf 25840603750411) (lf 15435874371) (lf 25840603750411) (lf 25840603750411)) (lf 7315234829) (lf 132506252353681) (lf 16980541660)) (node (lf 954862087519248530) (lf 1482805) (lf 136904298930389) (lf 3162439)) (node (lf 12550627475) (lf 102816283967642) (lf 1612345848116297798) (lf 131951059927056))) (node (node (node (lf 11208302727) (lf 105564793733166) (lf 11208302727) (lf 11208302727)) (lf 127005875314855) (lf 14027432139) (lf 1085497268139327664)) (node (node (lf 96217938911371) (lf 131955757547606) (lf 96217938911371) (lf 96217938911371)) (lf 8781442908838841073806) (lf 14564368595) (lf 3383707)) (node (lf 118208171548823) (lf 101717107957927) (lf 14765670602) (lf 3318163)) (node (lf 10551681742394114621454) (lf 614467) (lf 66527500754985) (lf 15369175064))) (node (node (node (lf 110511187435657) (lf 123157516910646) (lf 110511187435657) (lf 110511187435657)) (lf 7046897705) (lf 114912858300559) (lf 1135043461982748852)) (node (node (lf 79724190736521) (lf 2064613) (lf 79724190736521) (lf 79724190736521)) (lf 62126769446929) (lf 119311441748119) (lf 3227941)) (node (lf 84628054252200188107210772) (lf 66524816023607) (lf 14832738461) (lf 3342701)) (node (lf 18144022437905) (lf 98531217821732469624815622) (lf 16040960203) (lf 126454307012636))) (node (node (node (lf 11476885643) (lf 16644522104) (lf 11476885643) (lf 11476885643)) (lf 11745468587) (lf 62128917192721) (lf 136905775554793)) (node (lf 10403094675) (lf 132504104607889) (lf 53332287348761) (lf 3473719)) (node (lf 17044376608779) (lf 136902151184565) (lf 1585320401054597152) (lf 3383707)) (node (lf 1335331) (lf 7047159881) (lf 16175177933) (lf 126454441230366)))) (node (node (node (node (lf 89070240874630) (lf 1335397) (lf 89070240874630) (lf 89070240874630)) (lf 1368103) (lf 13758980235) (lf 1974385)) (node (node (lf 43432789794823) (lf 117661569302606) (lf 43432789794823) (lf 43432789794823)) (lf 11879686285) (lf 8855446076609772716176) (lf 2023663)) (node (lf 47830836387863) (lf 12416622771) (lf 123709622395033) (lf 3342667)) (node (lf 33537051025421) (lf 1423171020843745308) (lf 135805324288227) (lf 86871619387416))) (node (node (node (lf 13355835527) (lf 123156980039726) (lf 13355835527) (lf 13355835527)) (lf 127005875298439) (lf 14832771277) (lf 7852417075)) (node (node (lf 113810124955783) (lf 15369764960) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 14832836821) (lf 3490065)) (node (lf 100615985488019) (lf 135801968418983) (lf 120960373571738) (lf 3490145)) (node (lf 1288046537603203086) (lf 1679561) (lf 108807751456828358694338600) (lf 16912678936))) (node (node (node (lf 1812045835) (lf 131953610063926) (lf 1812045835) (lf 1812045835)) (lf 11342766217) (lf 1071971074416623758) (lf 16712130775)) (node (node (lf 114910844559503) (lf 136355548954736) (lf 114910844559503) (lf 114910844559503)) (lf 106114751783081) (lf 118211661586583) (lf 3162407)) (node (lf 119307280507029) (lf 66524816023593) (lf 139103322218701) (lf 3457393)) (node (lf 53328528793617) (lf 127008023060679) (lf 15906463915) (lf 10603487262))) (node (node (node (lf 86321394720907) (lf 117660629778496) (lf 86321394720907) (lf 86321394720907)) (lf 102816082649227) (lf 123709085573321) (lf 136905641238745)) (node (lf 12013723795) (lf 8855301943827497320592) (lf 66526963769417) (lf 3350935)) (node (lf 102815008792731) (lf 136902151184537) (lf 15101296856) (lf 10939924496)) (node (lf 1368227) (lf 14564270279) (lf 15906480301) (lf 11677319203)))) (node (node (node (node (lf 4764803079) (lf 16107044899) (lf 4764803079) (lf 4764803079)) (lf 56628540203047) (lf 1663115) (lf 1657386792527724592)) (node (node (lf 96216999387275) (lf 126457662455886) (lf 96216999387275) (lf 96216999387275)) (lf 26941189316623) (lf 14430150867) (lf 3227907)) (node (lf 30238650327047) (lf 16443187381) (lf 8265118743802991411352) (lf 3490127)) (node (lf 121506572230805) (lf 1441187618913386528) (lf 9076870068535266394278) (lf 100065759117336))) (node (node (node (lf 7305658333200028598407) (lf 131953073193006) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8486322021408760414342) (lf 14832738445) (lf 2007157)) (node (node (lf 7600770206283894702214) (lf 16913268832) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 62125695688745) (lf 14832803989) (lf 3244315)) (node (lf 118208171532423) (lf 9076626847213796245654) (lf 53332555702301) (lf 3424615)) (node (lf 10671571094) (lf 1876181) (lf 136904835915977) (lf 100066027552796))) (node (node (node (lf 2885902347) (lf 1523779) (lf 2885902347) (lf 2885902347)) (lf 15637815465) (lf 62127843434573) (lf 16577650871)) (node (lf 936828446616682632) (lf 132504104607919) (lf 972895731106496662) (lf 3309867)) (node (lf 828746454143238280) (lf 136901614297269) (lf 139103053652125) (lf 3252619)) (node (lf 53328528777241) (lf 127007486173319) (lf 130857723248842) (lf 12483543070))) (node (node (node (lf 112710479126669) (lf 126456722931776) (lf 112710479126669) (lf 112710479126669)) (lf 6862972516324592599178) (lf 123709085573265) (lf 1121531563521933528)) (node (lf 14161436819) (lf 3691421747) (lf 136903762043093) (lf 3506497)) (node (lf 102814874558603) (lf 9150418326558640242840) (lf 126459139874978) (lf 105562780467216)) (node (lf 368681) (lf 15638077641) (lf 139104127393965) (lf 1523747))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1335363) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417385) (lf 8560262142083443769480) (lf 16175194287)) (node (node (lf 25840603766799) (lf 14362001475) (lf 25840603766799) (lf 25840603766799)) (lf 7315267629) (lf 132506252353737) (lf 139104664527069)) (node (lf 99516339658901) (lf 819754100241744018) (lf 136903762043081) (lf 3227973)) (node (lf 102815008776331) (lf 12550815914) (lf 1941733) (lf 9664503824))) (node (node (node (lf 4764917767) (lf 2064547) (lf 4764917767) (lf 4764917767)) (lf 96218610196615) (lf 7315529805) (lf 1085498367919587504)) (node (node (lf 96217938927759) (lf 14362124374) (lf 96217938927759) (lf 96217938927759)) (lf 97318524510351) (lf 6241853525) (lf 3482023)) (node (lf 118207768879251) (lf 1396146674501828630) (lf 14832787611) (lf 3490135)) (node (lf 120956816359564) (lf 1581232) (lf 66528037642343) (lf 117657945423896))) (node (node (node (lf 92919001325703) (lf 12214362166) (lf 92919001325703) (lf 92919001325703)) (lf 3825606697) (lf 1504246261309030414) (lf 136905641074869)) (node (node (lf 1187857) (lf 16643981413) (lf 1187857) (lf 1187857)) (lf 62125695672337) (lf 1540278906820018198) (lf 3522847)) (node (lf 7896026202252887867526) (lf 66524279136309) (lf 16980353237) (lf 3309929)) (node (lf 18144022470673) (lf 56630687948871) (lf 8855486620552901755048) (lf 117658213859356))) (node (node (node (lf 10403045515) (lf 1876154) (lf 10403045515) (lf 10403045515)) (lf 1400875) (lf 62127843434513) (lf 1693419988130267192)) (node (lf 1812127763) (lf 106114751733905) (lf 53332287348821) (lf 3522863)) (node (lf 972878684850651272) (lf 136901614297257) (lf 1585320401323098192) (lf 3539321)) (node (lf 53328528744465) (lf 1646665) (lf 1941613) (lf 123155906297886)))) (node (node (node (node (lf 1204363) (lf 14362632278) (lf 1204363) (lf 1204363)) (lf 1876141) (lf 13893214411) (lf 16040911055)) (node (node (lf 43432789794827) (lf 16107044931) (lf 43432789794827) (lf 43432789794827)) (lf 11879686315) (lf 8855446076609906966728) (lf 16980476124)) (node (lf 1237015) (lf 3825639475) (lf 123709622493337) (lf 3211591)) (node (lf 12550627467) (lf 102816283967642) (lf 1612345848116297766) (lf 136349106503696))) (node (node (node (lf 13355786375) (lf 11677491246) (lf 13355786375) (lf 13355786375)) (lf 100617059360903) (lf 14832738507) (lf 958563)) (node (node (lf 113810124955787) (lf 136353804124246) (lf 113810124955787) (lf 113810124955787)) (lf 1071953480082866318) (lf 14832804051) (lf 3178761)) (node (lf 100615582834823) (lf 101717107957911) (lf 120960373571738) (lf 3375457)) (node (lf 1288047087694594070) (lf 680003) (lf 66528037642313) (lf 126454038577176))) (node (node (node (lf 110512261243017) (lf 12214640694) (lf 110512261243017) (lf 110512261243017)) (lf 7046766601) (lf 1071971074416656582) (lf 1117027413064843444)) (node (node (lf 97316511015053) (lf 131956831289446) (lf 97316511015053) (lf 97316511015053)) (lf 106114751783085) (lf 135804250415303) (lf 3260709)) (node (lf 84628054252200188107210760) (lf 66524279136297) (lf 16980353181) (lf 3285391)) (node (lf 35736342749209) (lf 118211393167559) (lf 16040960171) (lf 131951865233436))) (node (node (node (lf 13624369291) (lf 2064570) (lf 13624369291) (lf 13624369291)) (lf 102815948431499) (lf 123709085573325) (lf 136905775554777)) (node (lf 12013707411) (lf 7084346957107568115856) (lf 66526426882121) (lf 3506487)) (node (lf 1270030489893355530) (lf 136901614280857) (lf 12986944727638820388896) (lf 83572547584016)) (node (lf 319523) (lf 5973286921) (lf 16175177901) (lf 131951999451166)))) (node (node (node (node (lf 1105927) (lf 1876131) (lf 1105927) (lf 1105927)) (lf 30239724216359) (lf 1695947) (lf 62129454063665)) (node (node (lf 43433863536647) (lf 123159127523406) (lf 43433863536647) (lf 43433863536647)) (lf 15906250925) (lf 1728595) (lf 2015470)) (node (lf 47832447000599) (lf 12148170901) (lf 136904298930329) (lf 3359055)) (node (lf 51129237069837) (lf 1581121) (lf 128108608643239) (lf 10200834072))) (node (node (node (lf 11208417415) (lf 11677769774) (lf 11208417415) (lf 11208417415)) (lf 6715398561535624495238) (lf 15906513101) (lf 811091)) (node (node (lf 113811198697607) (lf 126458870415456) (lf 113811198697607) (lf 113811198697607)) (lf 35737416622125) (lf 16443449557) (lf 3522833)) (node (lf 118208171532435) (lf 828762948696850582) (lf 14094516378) (lf 3514795)) (node (lf 87421577519247) (lf 1745097) (lf 136905372803303) (lf 86871887822876))) (node (node (node (lf 1812062219) (lf 136351656640566) (lf 1812062219) (lf 1812062219)) (lf 15637749927) (lf 1071970524325265550) (lf 16712130743)) (node (node (lf 97316510998665) (lf 16913399920) (lf 97316510998665) (lf 97316510998665)) (lf 97318524493969) (lf 135804116164759) (lf 3309863)) (node (lf 101715094462601) (lf 66524816023577) (lf 123709890863261) (lf 3482023)) (node (lf 53330676293663) (lf 118210990497927) (lf 16040878251) (lf 10940039198))) (node (node (node (lf 95118293049483) (lf 123158187999296) (lf 95118293049483) (lf 95118293049483)) (lf 12550791339) (lf 132505178595529) (lf 136905641238713)) (node (lf 14161207443) (lf 8855301943827497287824) (lf 66526963769369) (lf 3375425)) (node (lf 10671595675) (lf 136901614182553) (lf 15101296848) (lf 95667175669776)) (node (lf 1400995) (lf 15638012103) (lf 139104396091597) (lf 11678277678)))) (node (node (node (node (lf 1543626759) (lf 16107462768) (lf 1543626759) (lf 1543626759)) (lf 56628003266567) (lf 5436448843) (lf 1657386792259289136)) (node (node (lf 113809185431691) (lf 131955220676686) (lf 113809185431691) (lf 113809185431691)) (lf 1360113478899417126) (lf 118211795902611) (lf 3293443)) (node (lf 47830836371463) (lf 16443154581) (lf 9150593986187843240088) (lf 3539279)) (node (lf 86321998758028) (lf 1441187618644951072) (lf 8781695141208057757862) (lf 12483493912))) (node (node (node (lf 1122313) (lf 136351119769646) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 15906480269) (lf 8121131093)) (node (node (lf 7600842263877932630150) (lf 15435874405) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 35737416622097) (lf 1761367) (lf 3359007)) (node (lf 118209782210711) (lf 1107986675685179542) (lf 15101305045) (lf 3457383)) (node (lf 10671571086) (lf 125358554317000) (lf 136904835915945) (lf 12483526684))) (node (node (node (lf 5033385995) (lf 13825949774) (lf 5033385995) (lf 5033385995)) (lf 12416524425) (lf 53331750412361) (lf 1117028512710705334)) (node (lf 7674638247921714299016) (lf 132503030849681) (lf 1108004270019068054) (lf 3359023)) (node (lf 972861642219094152) (lf 106115288719529) (lf 9298167940976408625308) (lf 3375481)) (node (lf 35736342732817) (lf 127008023044231) (lf 130857723248810) (lf 105563719991326))) (node (node (node (lf 112711552966797) (lf 131954281152576) (lf 112711552966797) (lf 112711552966797)) (lf 4094009387) (lf 132505178595473) (lf 1121531563521933496)) (node (lf 7748434236364146507923) (lf 3691405331) (lf 119311441764505) (lf 3522881)) (node (lf 10537361547) (lf 9150449853405433495704) (lf 860261) (lf 9664225296)) (node (lf 10773348927599370633250) (lf 14027399305) (lf 9298240007367613317292) (lf 1523875))))) (node (node (node (node (node (lf 1138823) (lf 13825064995) (lf 1138823) (lf 1138823)) (lf 1482921) (lf 1663051) (lf 1958119)) (node (node (lf 43432789811215) (lf 15033172035) (lf 43432789811215) (lf 43432789811215)) (lf 4094009357) (lf 123709085524113) (lf 139104597410012)) (node (lf 117108525703317) (lf 837768498751226002) (lf 119311441666201) (lf 3293509)) (node (lf 10671579275) (lf 12550815898) (lf 2007269) (lf 15369109520))) (node (node (node (lf 9597689991) (lf 100067235512366) (lf 9597689991) (lf 9597689991)) (lf 127005338443943) (lf 7315628109) (lf 1085498367919390896)) (node (node (lf 113810124972175) (lf 15369683030) (lf 113810124972175) (lf 113810124972175)) (lf 97318524477583) (lf 7852499029) (lf 3514795)) (node (lf 87421443301511) (lf 1396146674501730326) (lf 14832722075) (lf 3539287)) (node (lf 1302559) (lf 12953518256) (lf 62129454243913) (lf 123155503644696))) (node (node (node (lf 110511187370119) (lf 113261912113206) (lf 110511187370119) (lf 110511187370119)) (lf 7046832169) (lf 1504245711217672206) (lf 139104664330421)) (node (node (lf 82209907429036952849072140) (lf 16644874360) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416572945) (lf 119311441748167) (lf 3178789)) (node (lf 7896026205551422750854) (lf 35737953558569) (lf 14832803997) (lf 3342697)) (node (lf 35736342749213) (lf 47834057990151) (lf 9150634525732254580904) (lf 123155772080156))) (node (node (node (lf 11476787339) (lf 15436562534) (lf 11476787339) (lf 11476787339)) (lf 1342096881098178570) (lf 62128917192781) (lf 1693419988130136120)) (node (lf 3422773267) (lf 132504104607913) (lf 53332287348809) (lf 3359031)) (node (lf 1269787) (lf 136901614297241) (lf 1585320401323098144) (lf 3187075)) (node (lf 53330676293657) (lf 7047094345) (lf 1639370194458083372) (lf 10604027934)))) (node (node (node (node (lf 1335435) (lf 15033172003) (lf 1335435) (lf 1335435)) (lf 1876149) (lf 13893214411) (lf 16040911023)) (node (node (lf 43433863536651) (lf 16643981379) (lf 43433863536651) (lf 43433863536651)) (lf 11611234445) (lf 8265082710607389065360) (lf 139104597410012)) (node (lf 17044108140563) (lf 4094074931) (lf 136903762026649) (lf 3162443)) (node (lf 6862900449933387776138) (lf 35738221977629) (lf 1612345848116068390) (lf 16912613392))) (node (node (node (lf 10134610055) (lf 113261375242286) (lf 10134610055) (lf 10134610055)) (lf 127005875364007) (lf 15906480331) (lf 958547)) (node (node (lf 113811198697611) (lf 16913186902) (lf 113811198697611) (lf 113811198697611)) (lf 1071953480082833550) (lf 16443416787) (lf 3293449)) (node (lf 118207768879239) (lf 135802102669491) (lf 14765670554) (lf 3440993)) (node (lf 1288047087694594062) (lf 811075) (lf 66528037642281) (lf 131951596797976))) (node (node (node (lf 900812294115631238) (lf 15369420854) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879653543) (lf 936862535504150670) (lf 1135041811574325428)) (node (node (lf 114908697059469) (lf 136354877866086) (lf 114908697059469) (lf 114908697059469)) (lf 97318524526737) (lf 119311441649815) (lf 3309861)) (node (lf 84122774184073) (lf 66524279136281) (lf 139103322218709) (lf 3375473)) (node (lf 53328528793625) (lf 127007486189767) (lf 15906660555) (lf 136349911810076))) (node (node (node (lf 13624500363) (lf 12885450816) (lf 13624500363) (lf 13624500363)) (lf 12550774955) (lf 132505178595533) (lf 136905775554745)) (node (lf 14161191059) (lf 8855301943827497320616) (lf 66526426882073) (lf 3522871)) (node (lf 87421711769747) (lf 106115288604825) (lf 123709890961617) (lf 85771570872336)) (node (lf 352291) (lf 7047028745) (lf 16980484301) (lf 136350046027806)))) (node (node (node (node (lf 1543577607) (lf 15435874339) (lf 1543577607) (lf 1543577607)) (lf 56628003282983) (lf 13893197963) (lf 1657386792527921232)) (node (node (lf 43433863667727) (lf 13825253454) (lf 43433863667727) (lf 43433863667727)) (lf 15906218125) (lf 5839167571) (lf 3162371)) (node (lf 30238650327059) (lf 16443154611) (lf 136903761928345) (lf 3440975)) (node (lf 51131384569883) (lf 35738222010417) (lf 135805189808295) (lf 10939990040))) (node (node (node (lf 13355901063) (lf 15369355310) (lf 13355901063) (lf 13355901063)) (lf 8486322024707362447522) (lf 14027432077) (lf 811059)) (node (node (lf 113811198828687) (lf 131956428636256) (lf 113811198828687) (lf 113811198828687)) (lf 62125695688749) (lf 14564368533) (lf 3490073)) (node (lf 118209782145171) (lf 1107986675685277862) (lf 1810525) (lf 3539297)) (node (lf 87421510402190) (lf 1876169) (lf 132506789404873) (lf 10940022812))) (node (node (node (lf 2885804043) (lf 16912924726) (lf 2885804043) (lf 2885804043)) (lf 12416589993) (lf 1712209) (lf 16577781975)) (node (node (lf 114910844559501) (lf 16913465464) (lf 114910844559501) (lf 114910844559501)) (lf 132503030849705) (lf 135804116066455) (lf 3162411)) (node (lf 119307280490633) (lf 106115288719541) (lf 139103322218653) (lf 3506545)) (node (lf 18143888220177) (lf 127008023109831) (lf 16040681643) (lf 95668115193886))) (node (node (node (lf 112710479093899) (lf 12885729344) (lf 112710479093899) (lf 112710479093899)) (lf 11745452171) (lf 114912858284177) (lf 136905641107641)) (node (lf 12013756563) (lf 8855301943827363070096) (lf 103972048106303450790821912) (lf 3440961)) (node (lf 102814874558611) (lf 9150449853405433594024) (lf 15101264080) (lf 100065222246416)) (node (lf 1466531) (lf 13490512009) (lf 139104396091565) (lf 12214255651)))) (node (node (node (node (lf 2617368583) (lf 16643981347) (lf 2617368583) (lf 2617368583)) (lf 88859811084653856798556166) (lf 6241755211) (lf 132507057660081)) (node (node (lf 87420906365063) (lf 136353267253326) (lf 87420906365063) (lf 87420906365063)) (lf 1360113478899417102) (lf 14295916691) (lf 3326211)) (node (lf 47832447049751) (lf 1098979476296319124) (lf 9150593986187843141784) (lf 3359063)) (node (lf 990878240020267148) (lf 12953518256) (lf 9076870068535266164902) (lf 105563317338136))) (node (node (node (lf 9740205152083657170950) (lf 16912859182) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3288670247) (lf 1695823) (lf 8121131061)) (node (node (lf 7600842271574581174410) (lf 15436914790) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 62126769446959) (lf 1540279456911474758) (lf 3440927)) (node (lf 118209782145159) (lf 1107986125593821334) (lf 15101305037) (lf 3506535)) (node (lf 10671538318) (lf 1630279) (lf 136905372803273) (lf 105563585773596))) (node (node (node (lf 5033517067) (lf 14362820694) (lf 5033517067) (lf 5033517067)) (lf 15637881001) (lf 62127843434569) (lf 2039929)) (node (lf 936845489248256136) (lf 106114751766673) (lf 1108004270018969750) (lf 3440943)) (node (lf 972878684850667668) (lf 106115288719513) (lf 1843297) (lf 3424633)) (node (lf 53328528777233) (lf 963883583378350214) (lf 130857723052202) (lf 10603749406))) (node (node (node (lf 918828891648401546) (lf 136352327729216) (lf 918828891648401546) (lf 918828891648401546)) (lf 3020251149) (lf 132506252353741) (lf 1121531563521802424)) (node (lf 86321931657363) (lf 102816619602099) (lf 123709622509769) (lf 3547567)) (node (lf 12550643867) (lf 9150449853405299277976) (lf 893029) (lf 113259361976336)) (node (lf 1384611) (lf 15638143177) (lf 1974511) (lf 12885426211))))) (node (node (node (node (node (lf 1204359) (lf 13825761358) (lf 1204359) (lf 1204359)) (lf 1876137) (lf 43435877294091) (lf 1958095)) (node (node (lf 43433863553039) (lf 827459) (lf 43433863553039) (lf 43433863553039)) (lf 7315365933) (lf 132505178546321) (lf 16980541676)) (node (lf 954862087250813074) (lf 837769598262853778) (lf 136903762043033) (lf 3342661)) (node (lf 12550660251) (lf 12550750362) (lf 1892455) (lf 126453501706256))) (node (node (node (lf 10134560903) (lf 12483674158) (lf 10134560903) (lf 10134560903)) (lf 100616656707719) (lf 7315496973) (lf 1085498367650955440)) (node (node (lf 113811198713999) (lf 126458199326806) (lf 113811198713999) (lf 113811198713999)) (lf 1071953480082866342) (lf 6241820693) (lf 3547567)) (node (lf 100615985504407) (lf 1396146124410372118) (lf 14161633435) (lf 3211609)) (node (lf 17044242358287) (lf 581699) (lf 66527500755017) (lf 10201374744))) (node (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 3825541129) (lf 114912858300615) (lf 1135043461982748884)) (node (node (lf 82209907429036952849072136) (lf 2064485) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446953) (lf 135804250415315) (lf 3195173)) (node (lf 1253401) (lf 35737953558553) (lf 16980353229) (lf 3244397)) (node (lf 53328528793629) (lf 98531217785703672605851654) (lf 9150666052578913616040) (lf 15369207836))) (node (node (node (lf 13624270987) (lf 16107651184) (lf 13624270987) (lf 13624270987)) (lf 102816082665643) (lf 62128917192777) (lf 1693419987324829752)) (node (lf 10134659219) (lf 132503030800529) (lf 66526963769431) (lf 3424567)) (node (lf 17044376608787) (lf 106115288703129) (lf 1585320401323032608) (lf 3219847)) (node (lf 53330676293649) (lf 5436416009) (lf 16980517101) (lf 15369224222)))) (node (node (node (node (lf 1335443) (lf 15033720928) (lf 1335443) (lf 1335443)) (lf 1026919682631073954) (lf 1679563) (lf 16040714415)) (node (node (lf 25840603750407) (lf 2064451) (lf 25840603750407) (lf 25840603750407)) (lf 15906218155) (lf 8855378520966094717072) (lf 139104597410012)) (node (lf 30238650343447) (lf 4094107701) (lf 136904298930377) (lf 3244363)) (node (lf 1286173) (lf 35738221912093) (lf 1612345298024710182) (lf 85772107743256))) (node (node (node (lf 11208351879) (lf 117659421818926) (lf 11208351879) (lf 11208351879)) (lf 127005338427527) (lf 13758980237) (lf 958515)) (node (node (lf 96217938911367) (lf 15033213024) (lf 96217938911367) (lf 96217938911367)) (lf 1071952929991475342) (lf 14295916693) (lf 3457297)) (node (lf 118209782161559) (lf 100617327796375) (lf 14765605018) (lf 3473761)) (node (lf 1288047087694561294) (lf 11953940565911115726914) (lf 108807456308923179341512744) (lf 136349643374616))) (node (node (node (lf 1138699) (lf 126456051843126) (lf 1138699) (lf 1138699)) (lf 12416524455) (lf 1071971074416656526) (lf 16712130791)) (node (node (lf 114908697059465) (lf 16913317990) (lf 114908697059465) (lf 114908697059465)) (lf 132503030849709) (lf 135804116164807) (lf 3326245)) (node (lf 101715094462613) (lf 66524816023605) (lf 123709890928797) (lf 3441009)) (node (lf 35736342749201) (lf 113812943986823) (lf 15906660523) (lf 16912711708))) (node (node (node (lf 42333143965709) (lf 113262583201856) (lf 42333143965709) (lf 42333143965709)) (lf 11611234443) (lf 114912858316945) (lf 136905775325369)) (node (lf 10403111059) (lf 8855234388183685070992) (lf 66526963769429) (lf 3277117)) (node (lf 87421711769739) (lf 136902151184553) (lf 123709823844560) (lf 86871082516496)) (node (lf 417827) (lf 14027399367) (lf 16980484269) (lf 16912728094)))) (node (node (node (node (lf 2617319431) (lf 15436374118) (lf 2617319431) (lf 2617319431)) (lf 30239724199943) (lf 13893197963) (lf 1657386792527921200)) (node (node (lf 87420906365067) (lf 15369617486) (lf 87420906365067) (lf 87420906365067)) (lf 1433647) (lf 5839151123) (lf 3187075)) (node (lf 47830836371475) (lf 12416622741) (lf 9150593986187843240136) (lf 3457359)) (node (lf 86322065875085) (lf 1441187618913452064) (lf 9076870068535266394310) (lf 95667712540696))) (node (node (node (lf 13356032135) (lf 126455514972206) (lf 13356032135) (lf 13356032135)) (lf 8486285992611741450374) (lf 15906611405) (lf 679987)) (node (node (lf 6420178585566483398790) (lf 136354475212896) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 35737416622121) (lf 16443482325) (lf 3522841)) (node (lf 100615985488007) (lf 1107986675685277846) (lf 53332555767837) (lf 3359079)) (node (lf 87421510402190) (lf 1745101) (lf 132506789404841) (lf 95667980976156))) (node (node (node (lf 5033287691) (lf 12886425664) (lf 5033287691) (lf 5033287691)) (lf 11879653513) (lf 53331750412365) (lf 16577781943)) (node (lf 792713258540826760) (lf 106114751783057) (lf 1108004270019068102) (lf 3244331)) (node (lf 119309428007061) (lf 101717107974297) (lf 139103053717661) (lf 3539313)) (node (lf 35736342732825) (lf 118211393151111) (lf 15235375275) (lf 100066161770526))) (node (node (node (lf 95118293082253) (lf 15369502784) (lf 95118293082253) (lf 95118293082253)) (lf 12550758539) (lf 132506252353743) (lf 136904835801273)) (node (lf 14161240211) (lf 1466419) (lf 123709622509781) (lf 3473729)) (node (lf 10537361555) (lf 9150449853405433594008) (lf 123709823844560) (lf 12483428368)) (node (lf 1859747) (lf 14564335817) (lf 132507057627309) (lf 12215148598)))) (node (node (node (node (lf 4764852231) (lf 16644333688) (lf 4764852231) (lf 4764852231)) (lf 88859811120682653817520134) (lf 7315497035) (lf 132506789224625)) (node (node (lf 96216999387271) (lf 16913121358) (lf 96216999387271) (lf 96216999387271)) (lf 1360113478899384334) (lf 14430134419) (lf 3350935)) (node (lf 87421443301523) (lf 1499191) (lf 9150593986187708924056) (lf 3424599)) (node (lf 120956816408724) (lf 12953518256) (lf 9076870067985174806694) (lf 10201096216))) (node (node (node (lf 84122371432583) (lf 12483739702) (lf 84122371432583) (lf 84122371432583)) (lf 3825541159) (lf 1504246261309063238) (lf 139104933028053)) (node (node (lf 7600842271574581174406) (lf 16107044965) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 62125695688721) (lf 1540279456911474710) (lf 3473695)) (node (lf 6715326495144419672198) (lf 1515577) (lf 16980386013) (lf 3539303)) (node (lf 87421510402190) (lf 47834058006599) (lf 136905372803241) (lf 10469531676))) (node (node (node (lf 9597722763) (lf 15033909344) (lf 9597722763) (lf 9597722763)) (lf 15637749897) (lf 62128917192783) (lf 66527500640313)) (node (lf 936845489248239752) (lf 132504104607917) (lf 1108003719927611542) (lf 3457327)) (node (lf 7969822186296669536392) (lf 136902151184567) (lf 53332555800657) (lf 3449251)) (node (lf 53330676293661) (lf 1035941177416278150) (lf 129757540335786) (lf 113260301500446))) (node (node (node (lf 918828892453707914) (lf 16913006656) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315234859) (lf 123709085556881) (lf 1121531562716496056)) (node (lf 117108257235091) (lf 102816485367955) (lf 136904298930391) (lf 3178821)) (node (lf 102815008776339) (lf 102816351084699) (lf 1876195) (lf 117657408552976)) (node (lf 1417379) (lf 14564270217) (lf 16175194343) (lf 12886237248))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x235e3c082bf1061 0x20a246cc57d0bc9 0x1de246dc2bf0592 0x236e46d8773057a) (w 0xeea46ec45f087d 0xfbc22748df87ee 0x236c30d48e188a6 0x2396041829c91c7)) (q (w 0x1aea473c7690e6d 0x23ae37988e98ed2 0x1d7c36e48ed8356 0x22cc2d188b691df) (w 0x23ce27987aa91e3 0x1eb247ac7690de5 0x23de46888b509e6 0x1bea47cc46f089d))) (q (q (w 0x23ee1cd86fb8d4e 0x23ce46688f31165 0x1b041cd86a50df1 0x23fe0b2838491fb) (w 0x1bd4480c75f0eb9 0xe6c482c6631207 0x1d743af874e920f 0x242e1fb851e9213)) (q (w 0x1b6a486c5050775 0x1d7c396490f8ed2 0x15a4489c75d1223 0x15a248bc665122b) (w 0x168c330491983a6 0x2476474872a9237 0x1d74332491f835e 0x1da4395475d8d42)))) (q (q (q (w 0x232c23487869243 0x1fac234876e9247 0x249e351873a924b 0x14a247ac8f50db5) (w 0x10a446f49298826 0x1d32496c4511257 0x11d41dd492f8ed2 0x1a9c361493188de)) (q (w 0x1d1e3ac87468d87 0x1c0a499c5e50d92 0x17961d785e50e8e 0xaba358c7330d61) (w 0x86414d474784e6 0x5941318386926b 0x1b6c0d68937853a 0x1d3236dc6a90d76))) (q (q (w 0x5941c34939921e 0x24f615e839a9277 0x24fe36f87530d7d 0x6f24a0c3bd08a5) (w 0x78c2b44943824a 0x4b426e494588d2 0x24b64968452928f 0x1e02471c5a311c5)) (q (w 0x186a4a4c1d3039e 0xe6c2b4865f8cbe 0x252e379872b0e9a 0xc824a6c13b037d) (w 0xfdc26e494f8692 0x24bc39b495187de 0x254e49f81ac8e6f 0x1a8c35f88ff0359))))) (q (q (q (q (w 0x43c0d748ff8dbe 0xa3c3434955839a 0x21cc29f887e92af 0x256e2f3862092b3) (w 0x15cc4aec4a91255 0x257e297852d0ae2 0x17624b0c5070cfd 0x23ac0d749638bce)) (q (w 0xd9c10749658732 0x25a632a869292cf 0x6f24b5c1290371 0x25ac417496d8252) (w 0x4a4423496f8faa 0x6ea4b8c1b9024e 0x202c0084973816a 0x5624bbc0a912eb))) (q (q (w 0x1ccc398497986c2 0x1c5a4bec6f912f7 0xb941d247178ea6 0x2606241857492ff) (w 0x1b8438cc7330e31 0x261635086e69307 0x424c3c91d0acd 0x1fec4c4c17702f6)) (q (w 0x208c008498b82fa 0x1ffe3ff8010931b 0x42407c80f0021 0x5b40b787fb8ff6) (w 0xebc34f8706931f 0x11c41dd49918d9e 0x15d42a8854d1327 0xf5422549958ae2)))) (q (q (q (w 0x264e29e8992932f 0xeec2a8846b0ae5 0x26664ca85110a16 0x266e2a8854d0775) (w 0x267634582930745 0x14ba4b3c36d12cd 0x24324cfc5470816 0x14fc4af490d89f6)) (q (w 0x1b7e35186de9343 0xeea4d1c6f7053e 0x21dc43789a588d6 0xeec4098010934f) (w 0x26a63b486e49027 0x26b619289ab8de6 0x1baa4d7c659066d 0x1b0419289b18d4a))) (q (q (w 0x160c2c286849367 0x26de3af871e936b 0x26ee26089b98d7a 0x1d6c38ec7690e39) (w 0x1aee49786ba937b 0x1d5a4dfc9850d79 0xc9a4e0c61b0d4e 0x424d8c6c11362)) (q (w 0x1a9c37147f78fee 0xe8a4e1c29f0d4f 0xd2445549c58596 0xcf24e3c871108e) (w 0x151c1dd49c9845a 0x273638e872a9397 0x19f2352c6a50d81 0xd2445b46c18a0e)))))) (q (q (q (q (q (w 0x6ea4e7c84910e6 0x83a4e8c1830156 0x2324411883d0596 0x274c168883c93a7) (w 0x2294405820e93a7 0x275637f83ae9017 0x275e0f981f50705 0x160c4ecc5850d0d)) (q (w 0x259e4eb896713b7 0x208e4648823041d 0x275e1b3836d12ce 0x1a7e0fd869f0d9d) (w 0xca40088063055d 0x99c1c3838301ea 0x277605481ba8d9f 0x5fc4efc11f0371))) (q (q (w 0x278e0c5838693c3 0x27961cf828b0705 0xe624f3c90f0e55 0x61c0df49e992fa) (w 0x27b624f84da93d7 0xcf24f7c0ab0ffd 0xa9a4f8c1f103ea 0x27bc43749f384e6)) (q (w 0x27d613985dc93df 0xe62499c93303f5 0x6040dc49f79346 0x1c4a4fdc13113f3) (w 0x27f639587698ed2 0x120c4cd49ff8886 0x6a64df81a89403 0x1f9c3f78a010fd5)))) (q (q (q (w 0x280e39c858c9403 0x110c502c7170d7d 0x1a863508a02940f 0xe8a373c8ef0dcd) (w 0x194433f48ef85be 0x112c03380b69407 0x26ec0d74a0988a2 0x28363af87149417)) (q (w 0x283e116860d0b39 0x1632508c22d055d 0x23f40d74a138b46 0x285e3f98010942b) (w 0x27c632c89f10021 0x3a425c81990211 0x201e40380108333 0x6ba50cc5490339))) (q (q (w 0x8da50dc29f127e 0xfe42e24a1d83e2 0x19ea50fc6250c46 0xcda510c5810b0a) (w 0x189a511c1210602 0x1d42512c3f707fa 0x139c41d4a278d46 0x10cc2fd4a29905e)) (q (w 0xedc2484a2b8b06 0xf642284a2d8766 0xdec1028376945f 0xdee15d839a86ef) (w 0x1362518c9390c2d 0x12641dd4a338932 0x28de17b8382946b 0x15aa51cc3d708a5))))) (q (q (q (q (w 0x974201456b9226 0x4e409980109477 0x28fe22a8450947b 0xa82520c3110709) (w 0x1d9434a4a438dce 0x7ec00186c5148b 0x29262798664948f 0x292e46686551155)) (q (w 0x292c3278651114d 0xa7447a83989497 0x1a5c34a8002949b 0x1a5e1f783e08d2b) (w 0xc8a527c1730375 0x113a354c6a90dca 0x156a34bc4530d2e 0xd243d74a518956))) (q (q (w 0x7c411a4a53868e 0x20941a48828846b 0x295e0c3852c94ab 0x9e252cc3bd09b1) (w 0x1940be89890166 0x296e23983ba9313 0x126421b844b0bf6 0x1a44299852f099e)) (q (w 0x297e1a6866494bb 0x298644886511139 0x2922531c4130bb1 0x13cc2b58a49869a) (w 0x299608581be8ad7 0x15e2533c2190b1d 0x6f2534c1f70afe 0x1a8c3744a6b8162)))) (q (q (q (w 0x1a403585e094db 0x176a538c69114df 0x114a539c2630bc6 0xa3c52e4a758826) (w 0x1a4420985e10bb2 0x123252ec65514d2 0x1236311862507f2 0x29de03280670bc1)) (q (w 0x176a53cc5a30ccd 0x24bc3894a7b8bce 0x1bda497c61b0e27 0x18e434246a38d46) (w 0x1a8e351875094fb 0x1a223a8c6190736 0x179c3424a7f8c72 0x2a0e1a487da9503))) (q (q (w 0x2a1603480650375 0x15e2543c64f0af1 0xf2c2484a898cae 0x2a2e3488453089e) (w 0x14a44e5c5431395 0x28c6518829c951b 0x624547c49f0a65 0x28413c80111523)) (q (w 0x192a549c065014e 0x26ac1914a958966 0x43c0d48322952f 0x48c26c41a9869a) (w 0xc543444a99921a 0x29f62f18a7c9537 0x272a54ec1890a59 0x1a4422985290796))))))) (q (q (q (q (q (q (w 0x2a8618a864a953f 0x1cea551c4cf153d 0x178c342473b94da 0x29f629a8a7c94db) (w 0x1282552c4d30a65 0xd6c1cf4aa7895a 0x2aae2f1868a9553 0xa72556c5b50c41)) (q (w 0x61c1c54aaf9272 0x2ace25b868a9563 0x1c3255ac6390cc9 0x14ec4c9470d8eca) (w 0x2c405a8a169327 0x20b40578806956f 0x6e40318181156e 0x2c44a14ab9837a))) (q (q (w 0x2aee31f86889287 0x2af641c82bb0f11 0x2af255fc297057a 0xd3443e4abd91b6) (w 0x2b0e1f883de9583 0x1ce2562c4df09b6 0xf54229475f8ebe 0x182c4cb4ac78c16)) (q (w 0x21bc23889a6932f 0x2b2629e83ba934f 0x2b2e27b853b0add 0x2b36019803709bd) (w 0x27ba567c4b10775 0x6fa4f7c86f0162 0x82417a4ad18302 0x25764ae84dc95a7)))) (q (q (q (w 0x188431282590b89 0x2b5e25983ba95ab 0x2b6625983ff0775 0x2b6e27b84fd0775) (w 0xcfc1a6833b1081 0x2b7e300869295bb 0xeea570c3d709bd 0x1d6c55a4ae38a1e)) (q (w 0x2b96101837c956b 0x2b9e2ef860514d1 0x19e433f83190c99 0x2bae29d8ac895d3) (w 0xbc2576c4ed0cc9 0x982178c2f30406 0xbdc1c542f38b42 0x163439d832495df))) (q (q (w 0x19f412e85c28e77 0x10642994af18cf2 0x11c623889a495e7 0x114a4d2caaf0c31) (w 0x1b8a557c60f016a 0x93c50e46e39382 0x2bd619e83371383 0x2bde09881b901ea)) (q (w 0x1bfa3cac7950021 0x1bfe1d78003148a 0x15c2039c0730335 0x42522c4db0956) (w 0x9541bc41fd83fa 0xeea1bcc3a30742 0x161457444838906 0x25c0dd4af98cf2))))) (q (q (q (q (w 0x15d4218857095f7 0xd5411b833495fb 0x7ea11bc691040a 0xfdc2b849919322) (w 0x12cc3424aff8ae6 0x1a442e086789603 0x27a64f485649607 0x1d52582c4690ad1)) (q (w 0x103c2974b078e66 0x24344a34b098a8e 0x181c209844a928f 0x2c3627485649617) (w 0x19f2587c53f0d11 0x136a588c67904ba 0x1dd2589c4df07e2 0x2c5e4128b158106))) (q (q (w 0x2c660d589b9097d 0x14b258dc2891321 0x6aa58ec5330856 0x11fc2b94b1f8222) (w 0x15e632a85789643 0x2c8e1fc83ef0b39 0x2c9619189bf035d 0x188a593c1870709)) (q (w 0x27f42b14b2985ca 0x2cb622f84411657 0x15a2597c5b30c4d 0xeea598c4c1139a) (w 0x2b8a599c5110a16 0x11f42414ae38a12 0x120e18a838288fb 0x6b459ac91d0ad1)))) (q (q (q (w 0x2ce60428461166f 0x168c27989150ccd 0x1dac0e1878e922b 0x2cf61ea84de9677) (w 0x2cfe0358063089d 0x17625a0c33f0cc9 0x2d162068b438bda 0x10fa398cb070e61)) (q (w 0xc8a583c56913fa 0x24442b24b47937e 0x26e40d7471f8e3e 0x2cd40d54911897e) (w 0x2d2e22f86149693 0x26ee08e89bb0355 0x28725a6c45b0ad1 0x71c3db4b4f849a))) (q (q (w 0x89c1b0833a96a3 0x2d5606d877296a7 0x562383c707075d 0x2d440d54b57807e) (w 0x1e5a5a8c16502fa 0x24843724b59825e 0x44c0f28b308dcb 0x185439b85889243)) (q (w 0x1c8a5adc5a308be 0x24740d547238e66 0x246c484861496bb 0x2d7e41b88390b46) (w 0x136a376c6fd0dd9 0x112a5b0c4d7006a 0x2d7a5b1c44f0062 0x158a5afc83908be)))))) (q (q (q (q (q (w 0xe925b2c6150e62 0x1c4c30a4b6784ba 0x135a5b4c45f11ba 0x1f525b5cb6107be) (w 0xf825b6c773014a 0x18625b7c44b16c6 0x13fc2b74b7188be 0xcdc0198a1c96e7)) (q (w 0x4740d54b75866a 0x2de62d1858896ef 0x12fa5bdc2550675 0x19fa5bec72d136e) (w 0x2dfe2dd8599049e 0xeba5c0c2290b31 0xdc1ee47038e06 0x19e21eec5970b32))) (q (q (w 0xd7c19d4b838b66 0x103c29e8528970b 0x2e2612985c2970f 0x2e2e26089cd0ac5) (w 0x1792382c705075d 0x244c3304b8d8506 0x14d431c8563171f 0x2db25c8c68b0d0e)) (q (w 0x425b6c1d303ce 0x28f40de816d013a 0x1f543db877302de 0x74c0ef81e712de) (w 0x15a23f9c4bb0fe6 0x62c29949ff93fe 0x2cae59588dc947b 0x20e25c9c11d0645)))) (q (q (q (w 0x2d625cac83716f2 0x2d664148a5506a6 0x176239cca0d0e71 0x12c42ba4a0d880a) (w 0x14ec4944b978ae6 0xac42d086229733 0x29540f3839b0cce 0x117c5954b9b9052)) (q (w 0x104c29a882d0786 0x2cae299852d080a 0x135a5cec3c311b9 0x16cc3104b9f87aa) (w 0x6e403181bc9743 0x2e964de84bc9747 0x110a5d3c0850359 0xd1c1cd4ba9877a))) (q (q (w 0x21450381ac9757 0xc160fa8304940f 0x191a119c1f10465 0x161432546478b0a) (w 0x19362c2864c8c97 0x9e2181c1f50605 0x7c411c427983e6 0xc1e0fa83068473)) (q (w 0x170a324c5850c91 0x16042e345c38b02 0x17ee2c185fa8b8f 0x283a2e2c5810b89) (w 0xe4c55e4a0f8cae 0x2ade0558ab6957b 0x2a5256cc58515b1 0x7dc5434a958b0a))))) (q (q (q (q (w 0x2a260fb8a88950f 0x15e2550c5851541 0x193c5c1457983ee 0x2cf632a8b3c9707) (w 0xf222d7c57b0b5d 0xea420443c9874e 0x9960f682648813 0x87a2d8c57b0b61)) (q (w 0x7ac10e421f83d6 0xf1e1d383c6843b 0x2dfa5a9c12b16a5 0x7cc4c44b7f8c9e) (w 0x2b761a98adc9313 0x15c211bc201046d 0x7fc3674bad8a9e 0x2a4e0f98a928d9f))) (q (q (w 0xa490c4e91241 0x1a74001469b8d36 0xe34c80028d3b 0x7ea34cc6c503f5) (w 0x1b240fd46c58d8e 0x1b2636581fa8d8f 0xeba0fdc6cd03f5 0x1d4c35743af8e02)) (q (w 0x1ad639986b48d5f 0x1ada359c6fd0d65 0x1d9438446b78dfa 0x1b363b286d08d97) (w 0x1b12368c7650da9 0x1d9c1d746c58ece 0xe3ac8002875f 0x1c0a363c7590d8d)))) (q (q (q (w 0x1d2c36446d58eb2 0x1ab639486ac8d93 0x1c1234dc7290d35 0x1bc434e46fd8e52) (w 0x7c60f880108d3b 0x42100c2010021 0x7a400841f783ee 0x7ce0f9801083d3)) (q (w 0x420fac1f50021 0x200c00841ff83fe 0x1c0640880108de3 0x42381c7d30021) (w 0x206c0084705902e 0x1ca63da80108e13 0x42399c81f0021 0x2410740118ee2))) (q (q (w 0x36006820e8013 0x2a82007c00f041d 0x74459c420f895a 0x1d4e5d2891a8e97) (w 0x1d66006800903e9 0x169e2d385a91321 0x2bd22d4c9c10679 0x18623b2c00701e6)) (q (w 0x26f425f47678d46 0x102c5b747718cca 0x1f4e50281ac8f6b 0x182c3494803888a) (w 0x205e0d687d49023 0x5bc0dd805f0339 0x4dc09881f69037 0x26465138618903f)))))))) (q (q (q (q (q (q (q (w 0xe624dec5531641 0x240c3334b398ece 0x16845d2c39b1207 0x2ebe31286210562) (w 0x340078009142d 0xdb41b382df1763 0x2ece41a83a10746 0x118c3e9c7d30881)) (q (w 0x124c2964bb5810a 0x2c625dcc165176f 0xef421f4bbb8222 0x2efe3028692977b) (w 0x1dc25e0c10b0985 0xdbc5d847718226 0x10fa5e1c83506d2 0xeea5e2c6150e26))) (q (q (w 0x1a4a5e3c8350a76 0x275c1d04bc98c0e 0x2f362f185d89797 0x135a5e7c4ad0d11) (w 0xa3c2fd4bbd977a 0x2f4e2ec85e117a3 0x12fa5eac10b09b9 0x178c30a4bd78226)) (q (w 0x20f4513868517b3 0x168c1e184bd0e42 0x2f7601781f097b7 0x24423b8c34d0ee1) (w 0x2f7e27681110392 0x2f864128657106d 0x2f8e3ad8a7f0cc9 0x195c3494be58e3a)))) (q (q (q (w 0x16ba5f4c5ff17cf 0x1d723a0c6c50e82 0x2740de4beb89da 0x2fbe587883c97db) (w 0x2404191862f0cc5 0x3bc50b4bf1930a 0x15c25f9c4db16c2 0x1ac50b4bc7978e)) (q (w 0x2d84294852d01de 0x285a5fac49909b6 0x2fde2938b3f16c6 0x2fe619186310cc9) (w 0x2fba5fdc5e70d15 0x20d41dd8bc70966 0x2a640968a16978f 0x2ff608581bc97df))) (q (q (w 0x2ffe0c28181142d 0x300658f81650a59 0x2f4a601c63f0d09 0x17ac3114bd38826) (w 0xe6c351861a980b 0x1d9607c87648d47 0x672603c2f70709 0x137a604c1b902a2)) (q (w 0x20d45d84c0b8062 0x7e00f83c89763 0x16ba606c0910dfd 0x4a426d45af8492) (w 0x155c2ac83ba981f 0xac41d188289823 0x168c2b3861b0fe6 0x97c0b04c1388be))))) (q (q (q (q (w 0x2c062588b00982b 0x16b430d82430cc5 0x1fce3f98796982f 0x2b56348865515a9) (w 0x306632583150709 0xe8a60dc12f0465 0x78c414877305d2 0x7943f94c1d83ca)) (q (w 0xdb41b38bb08fe7 0xfcc1f78620983f 0x18941fc86229843 0x110400f843e9847) (w 0x130400d8444803f 0x2ecc414401b878a 0x2ece60e879703be 0x16be33085af0cc9))) (q (q (w 0x19c04e80f3142d 0x6ec296852f0372 0x30961d08828983b 0x24345f94c2783be) (w 0x14a42968419081e 0x103c2ec4bf3906a 0xba41d24c298bd2 0x10fc02b84089857)) (q (w 0x10bc06c40578886 0x20a460f8796885f 0x309e0ef81d9184e 0x2e324adc5fd12b5) (w 0x2e3630a861b084a 0x2fec41c4c2d8b46 0x20ec4158833185a 0x1d12617c83d0a6a)))) (q (q (q (w 0x25f42b247458d3e 0x16741268c1a9863 0x16d4611894709ba 0x2fec4e5854707a2) (w 0x179c2fe88350caa 0x2fbe5f784d89837 0x20d434589cb1842 0x30d6290868a9867)) (q (w 0x176420784191866 0x17f42f38c1b14d2 0x2fcc1e889ca9837 0x2fce32a883509ae) (w 0x1c1c0d6808b0d39 0x1cd408b83bf0d86 0x4c2b48b49160e 0x285c29b8539038e))) (q (q (w 0x61c0c487b70faa 0x101420c816502fa 0x20cc29a85290a5a 0x2bca619c7f11056) (w 0x30de4138af38316 0x62c61cc4190a5d 0x30f62fe86929877 0x240425e862d1235)) (q (w 0x30fe395872d0e3a 0x1c8431589271729 0x30cc24984bd0ea6 0x20e422f8c3f0ac6) (w 0x2efc41b83c3187a 0x209c514882f1076 0x31064e5868a972b 0xe82621c95b0b6a)))))) (q (q (q (q (q (w 0x20a44ce896792ce 0x10642984c459232 0x17441c34c478316 0x312e31c86869893) (w 0x310a60ccc190d0d 0x115422f88390bce 0x2ddc3ea4c43906a 0xc541c28165030e)) (q (w 0x2ca416f86871762 0x121c3b981dd1736 0x256c37d86c31202 0x308c3db87350e5a) (w 0x272c2a585630b6a 0x20d42f3868b0a6a 0xb450b4b9b904a 0x61c4f081bb0372))) (q (q (w 0x1102622cc450faa 0x14bc0408c4d880a 0x1f54627c187037e 0x1f52628c10b023a) (w 0x124c296818716a2 0x1da438e8c51097e 0x314639a872b0d86 0x1e5c2498a7f0ee1)) (q (w 0x31442b18c451866 0x47c50b4c459876 0x2cb404081bf024a 0x2cb60c38533080a) (w 0x305c19386d30439 0x18b431b83c50d36 0x12fc260816902ce 0x20ac08e81c716ee)))) (q (q (q (w 0x30dc596421d8fe2 0x278425043c5904e 0x12fa1e2c827078a 0x44c5248b2d8c5a) (w 0x8743ea83c50f2e 0x1bb438e8a271202 0x1cac397872d0d86 0x152c2b187b70e6a)) (q (w 0x20e462285350a86 0x195c4128c431736 0x28a4417883b0b0e 0x2e543488827107a) (w 0xf162928384843b 0x17645d8868b05fa 0x179c31282e705c2 0x117c23088390ee6))) (q (q (w 0x1d4a60bca6908aa 0x30cc2498bdb0c72 0x2fec41c8c3f0ac6 0x20dc1e18a291076) (w 0x87432d8c17105e 0x20f44138b950d22 0x10fc2f38a0c8ea7 0x30fc3b48a0d9072)) (q (w 0x1d4c29a85630e56 0x29a432d83c3182e 0x2e54348821d106e 0x20bc41d883d104e) (w 0xfcc2cc421d9452 0x2df42b247538b3e 0x2e560be838496fb 0x2efa5edc08b0dfd))))) (q (q (q (q (w 0x29fc5af4c178caa 0x305c41d868b0bc6 0x2d7e10e883d17f6 0x1cbc3a68c2f0acd) (w 0xef421f87170ed2 0x285c0e3812d09b2 0x101441b87b70faa 0x2fcc0be81870312)) (q (w 0x20e422f852d0a52 0x30ce41e8c3b17f6 0x30fe32a83db09b9 0x1bfa621cc490a5d) (w 0x15840d6808b0a72 0x15840e385668ac3 0x5f45a887b7022a 0x313c3ea8c4302ca))) (q (q (w 0x25ec26e8659104a 0x1d541e986c30ed2 0x18541dd87570e9a 0x20cc41a85e30bda) (w 0x117c41e87f11056 0x30ec50b801309c2 0x20dc2d1868b104e 0x126450b812d187e)) (q (w 0x13cc3cb8c33093e 0x2d7c27084f109de 0x209c61d8bfb1072 0x158610e883b107a) (w 0x2eba5afc9870355 0x13644148b591766 0x256c3b983fd05d2 0x3084611845508c2)))) (q (q (q (w 0x256a5acc5fd0bce 0xc8a619c3f707fa 0x15ac1a68c438c5e 0x196441284d90216) (w 0x1cd43768bb30d26 0x17f46108b590ac6 0x15ae41e8c330bce 0x14842ec896914d1)) (q (w 0x1edc41d85350ad6 0x1e5c2fe85e70a96 0x15844e58c331836 0x13cc10e883d106a) (w 0x20ec6198c1b0f2e 0x158441e89cb043a 0x178c5c8456b906a 0x305c41b85a30c2a))) (q (q (w 0x289c41c845f107a 0x117c5acc5630e5e 0x20d45f74b919072 0x1cbc3a68c129767) (w 0x101446e87170ed2 0xf4c50b81890a66 0x2fcc41b8bb3077a 0x2e4427084f30f2e)) (q (w 0x2e4641c883d186e 0x20e422f853516b1 0x25be0e3896e96b3 0x9dc3488947142d) (w 0x18542f185df0bb2 0x305c41b8a690b46 0x159c3978a27106a 0x2ece29a84bb12de))))))) (q (q (q (q (q (q (w 0x9dc2d18bd90bbd 0xf4450b883714d2 0x1cbc5138bb307a6 0x13cc3cb896f0ace) (w 0x127c290852316b2 0x15ac41c845f1722 0x272c2a3854b0f6e 0x14d425d8835107a)) (q (w 0x20ec10e8561104e 0x15860bc8386843b 0x3dc250456b84ee 0x103c5c3896f8a5e) (w 0x15ca5acc3b70a7a 0x124c25e4b9188fa 0x176413685fa9767 0x9b41c34bef8bc2))) (q (q (w 0x2e4427b857097e7 0x3116219868a9827 0x14fc57f8573178e 0x87610e8831107a) (w 0x14a2627c5ed0d15 0x39c0844c518ba2 0x1a4a073c16102c6 0x124c5e04c538c9e)) (q (w 0x2efa5e0c52d0372 0x17f46294c558c9e 0x15242a283ba98af 0x178421b8bd08a8b) (w 0x4e461f4bd18bb2 0x15c38689d498b3 0x31761e984dc98b7 0x256a62fcc550439)))) (q (q (q (w 0x115422f88390b7a 0x318e1af839e98c3 0x1e5a60ec1731839 0x4cc08f882f09d2) (w 0x6ec0168097142e 0xc441824c658372 0x8c4633c33d0676 0x15a2635c13718d3)) (q (w 0x26744144c6d89c2 0xe1a613cc2703be 0x2f02637c6930baa 0x20e45ce8715136e) (w 0xf0c297840517f6 0x20bc10e8c55106e 0x61c2978c6f0ca2 0x2ecc5954bc1843a))) (q (q (w 0x4cc50b4c6f8786 0x30de61b8b6109b6 0x6fc26e80811751 0x31ce13b838698e3) (w 0x127c6388139142e 0x30de4138187186e 0x1e5c0df811f0941 0x101427480810a66)) (q (w 0xf0c5ce8c6f0886 0x31be38e8769105e 0x20e46378503186d 0x20dc0c386930bfa) (w 0x31842a1882718aa 0x1da441e88351396 0x31bc1e18a0c986f 0x30dc3488651105e))))) (q (q (q (q (w 0x29a441b81870ed2 0x31842a1882718aa 0x283641e88351396 0x158c0ee8c650ee5) (w 0x1edc506872b0ace 0x14d44e5854b18c2 0x20f441381871782 0x20c410e88350faa)) (q (w 0x125c08b84c2941b 0x30de2de83ba9783 0x125422d845717b5 0x2f0425e843f088a) (w 0xeea00dc3c30036 0x165a27cc50309f2 0x4f461f4bdb8b72 0x165c1f883dc98cb))) (q (q (w 0x31be28683ba87bb 0x4445a44c718a2a 0x14c43cb8165039a 0x143627084a90a1a) (w 0x303263ac3710749 0x6c22284e30116 0x115c22d83c31782 0x2e0c25b8ae88037)) (q (w 0x237a606c5b30c9e 0x2ba246fc4b10862 0x2ef263bc3b30b7a 0x19f25dec4050a42) (w 0x25bc2944c798c9a 0x31ee2f7868a92df 0x19fc32083731761 0x1e5c5c685a10cf2)))) (q (q (q (w 0x15a425184e909ca 0x2e3641588330ace 0x1a2c63ec5ed0775 0x32061b8867e98ff) (w 0x1c8c38c801b087d 0xd6433d401b8786 0x103c5a14c838c82 0x321632086889687)) (q (w 0x1c5c3aa872f1719 0x20ac4198b9d0036 0x209200dc45f0fe2 0xd8c41487971242) (w 0x25ba5c6cbc306e6 0x20bc55d801b080a 0x321e33486888037 0x26dc5a88bb70985))) (q (q (w 0x2e7438d87150d86 0x1a0431f896f080a 0x194c412811d190e 0x20e422f8b8d0036) (w 0x317c41b83c317f6 0x31ec6428bb1105e 0x309200dc21d1062 0x117c5c6801b03a6)) (q (w 0x20bc1e18bfb1072 0x2ec44188c5f106e 0x20f44138c8518f6 0x127c181401b843a) (w 0xe1c07a8302976f 0x321e2e58c258706 0x20404280d70ee5 0x1a4c643868a9913)))))) (q (q (q (q (q (w 0xeec2e0867f06c6 0x6c3288bf5189e 0x20d463d8c851762 0x6e41e8827043a) (w 0x16842de86151071 0x9b45c68bb097eb 0x19fc32086830bbe 0x29045d84c8b8cf2)) (q (w 0x4743408b8d16a2 0x176441286830bde 0x2fd464586910ca6 0x1a743888057083e) (w 0x2f04202808b0122 0x20ac1e1843f0886 0x1b0c62f88370fe2 0x1cac38e87690e6a))) (q (q (w 0x71c2b3872f144e 0x272c630854b0f6e 0x2d4629a821d106a 0x204042807f16a9) (w 0xac40d7826d04ee 0x178c30d810b0bbe 0xfe45fa883909ba 0x16842de83f30802)) (q (w 0x25525aac21d0ca2 0x96c3cb88251912 0x1fc1b9836304aa 0x177c13682771762) (w 0x19e433f86410d06 0x20bc3288bbd16aa 0x1b0c3b48a2716a2 0x159c39a872b0e5e)))) (q (q (q (w 0x152c63087b7038e 0x6c29a89cb0a8e 0x20c441a8c5f14d2 0x87441e8827141a) (w 0x44449d8b488037 0xeec28a8797039a 0x17b42e685cf0a1a 0x117c34584e1106a)) (q (w 0x2fec2dd883907ba 0x2ec421e864f0c0a 0x20bc10e8c8518f6 0x7340888b3087bb) (w 0x14546278c6e8a1b 0x20e422f850d0f2e 0xf7441b83c317f6 0x138410e8835105e))) (q (q (w 0xf7462784f887bb 0x20da1eec21d106a 0x20bc28683c318aa 0x318428a85030f2e) (w 0x6c27083dd1396 0x20c4506883d104e 0x2ba200dc21d106a 0x1c421eec3b307f2)) (q (w 0x15c04580910d3a 0x15e1e18bc10886 0x20f4506c53f0ae1 0x13fc5ac4b518036) (w 0x20d400d8b5115c6 0x10145e6401b843a 0xcf25a8c615043b 0xd8c33f4b558602))))) (q (q (q (q (w 0x19fa5c6c64f0b76 0x17f42df862304aa 0x11c0b04bbd8bce 0xecc1db8bc6979b) (w 0x170c102864c978f 0x317e23e895a97eb 0x6aa630c4550c4d 0x178c5b24c6f821e)) (q (w 0x322e21883ba9913 0x35a646c3650cf9 0x5f40dd4c8f80ee 0x74c3db87d51923) (w 0x17d43434c9383be 0x325e05281ba992b 0x2f4c5e883b712dd 0x326e254896e9933))) (q (q (w 0x1edc3b98173192d 0x7340ec81e30faa 0x112c1f88b6e993b 0x327e254892896df) (w 0x32860408ab7102d 0x328e00d8bc91059 0xeea205c40b12dd 0x2ffc40b4ca5881a)) (q (w 0x12f4249853302ca 0x113c5b183bd0102 0xa3c13c48178896 0xecc31f8af097ff) (w 0x28404d8a16994f 0x32ae2f786869953 0x32b625b84ad1251 0x102a5ebc4e917ad)))) (q (q (q (w 0x300c1dd4caf876e 0x104c64c4c039396 0x2db65b68c929933 0xf8401a802b02bd) (w 0x324e0b28ca087c3 0x14cc658c0f90709 0x285c13c8cb38312 0xa3c2278b6300ca)) (q (w 0x32d620985e10bb2 0x159c65bc7310c31 0x2f0e5e183a09973 0x32ee4e58abb0775) (w 0x1dcc46d81e71971 0x2f0c4148cbb08ea 0x178c32888391932 0x10cc22a85e1051e))) (q (q (w 0x6c41684130bb2 0x2f0e3488835150e 0x20f265cc5450a5d 0x176465a8bc30bce) (w 0x1a4400d882d0826 0x20c46518835150e 0x32d608f8ab69787 0x105c2f08065089d)) (q (w 0x2c0428b4cbd8c0e 0x327a65fc5e71866 0xf342254c9f8962 0x12f465489409983) (w 0x31fc24980f7145a 0x20d44e589290a5e 0x324a516c4130c0e 0x104c494852f093e))))))))) (q (q (q (q (q (q (q (q (w 0x9e45488a169927 0x17841478cbd16c6 0x32f630384130bb2 0x24a429780f717ed) (w 0x25025fbc4130c0e 0x59407b84bd1942 0x181c494852f0926 0x3fc07d49418826)) (q (w 0x244e489856481ff 0x32f42ec84551911 0x20b441c85a30826 0x298a661c8370036) (w 0x330c41e8a638bce 0x20ec418801b105a 0x20d42bc86911786 0x2ec2661cca30caa))) (q (q (w 0xe841b683671956 0xb04163869e9763 0x1fcc5e588289957 0x18543aa897b0ace) (w 0x176422a85e30bde 0x20f44138413197a 0x6c41688390b46 0x20dc41a85790d22)) (q (w 0x1fce27987970caa 0x1e5c3f98c1b1079 0x20c466184e109e6 0x1fce6518bc31076) (w 0x2f5c60dc6310645 0x1cd43768113069a 0x6ba65ec72b0e3a 0xe8452a4cc3823a)))) (q (q (q (w 0x195c41d833f14ab 0xe6c5d88828998b 0x33262a58688998f 0x2f8260fcc1f0741) (w 0x2caa5f0ca491236 0x61c55b88371962 0x2f7c41287d50cae 0x209c5f0862d197a)) (q (w 0x1cb4480801b105a 0x195c52a4ab78102 0x199448d833f106e 0x20ec39689011072) (w 0x16b416186c494ab 0xf1c3338cc70e16 0x1fc44198587198a 0x1cb448086fb1072))) (q (q (w 0x28b423a877307c6 0x1c743488413102e 0x20b439a86c30e56 0x295431e86390036) (w 0x32242ec42c39076 0xb0c41b8a690b46 0x18b425e84bf0046 0x114c55b879714aa)) (q (w 0x28b423a83ef0ee6 0x1a4441d881708aa 0x1fcc514882f1946 0x104c41e88311786) (w 0x1b0c41c801b105a 0x8e395871d0e6a 0x2ec431c8b410741 0x32743cb8b6d1052))))) (q (q (q (q (w 0x20b439689010046 0x1fcc514883b0036 0x209c41e88311786 0xe8418c864a8047) (w 0x20a45fb8bb10a86 0x32745b684550f2e 0x20b401185650ac6 0x2f0c3f98a290036)) (q (w 0x8e413883d1062 0x16445cd845512b5 0x179c2ec8a691512 0x20f441384130046) (w 0x1a443f9882f1452 0x20d45e1883b1946 0x8e418801b105a 0xe82161c35f0741))) (q (q (w 0x10ac56743c786e2 0x5940c48ca08857 0xe8c16e89d68b23 0x105c22745ad8742) (w 0xf3c3038ca9142e 0x181c654847508a2 0x1c2e20688f88d8b 0x20d43628ca90776)) (q (w 0x103422546c58c0e 0x11b62368a5a8fe3 0x1fce34c80e50d29 0x179c6198b010775) (w 0xec41db8516902f 0x20ce2db8b28904f 0x185441cc7310ad1 0x23e627385689077)))) (q (q (q (w 0x2502516c3bd147d 0x1cd439586c30e3a 0x2fdc22a88310ad2 0x6c41680230a6a) (w 0x8c41ec859c9283 0x13740798b9e947f 0x15a252ac3d50caa 0x17cc3454a5b971e)) (q (w 0x16ec1b9867e956f 0x31b461f4b018c9e 0x285c474802d0e56 0x14bc22980631926) (w 0x24a42098455093e 0x8c29a883117ee 0x6c41683d50c16 0x25bc55d8a28942f))) (q (q (w 0x14d441884131282 0x20f400d882d0046 0x2f6a50bca17105e 0x24a2514c60b079a) (w 0x6c41680230a6a 0x6c303882c9653 0x114c36185909657 0x29c4267873504f2)) (q (w 0x14bc2f0882f0ad2 0x104c4a08c7b08aa 0x8c29a883117ee 0x29a441e801b105a) (w 0x2cac3498b29142e 0x30bc35d8c928b23 0x1b1432883e31516 0x1a246568aa70776)))))) (q (q (q (q (q (w 0x14bc2ec80f70bce 0x24a42098b430d26 0x6c4168535106a 0x285c5348837107a) (w 0x164425188310abe 0x10cc1dd455f8046 0x20b4303855e8b23 0x1cc430d455f8036)) (q (w 0x1b162348b050d77 0x5cc5278cb50371 0x32743cb81d10faa 0x20a44ce8c1e906f) (w 0x1e5c60e87d503a6 0x1edc00d882d193a 0x14d42af883d184e 0x1dca3cbc8310046))) (q (q (w 0x309c3db8797106e 0x14d4418801b105a 0x8e41e855f0046 0x25ba2afc1310371) (w 0x13fe57184ff0a7a 0x1a3a3b9c99b18fd 0x14fc5fb47978c96 0x20d45e38471107a)) (q (w 0x6e00d882d0046 0x2c92011c6410cf9 0x194434947b7821e 0x20d607c84a09063) (w 0x17cc34286710c41 0x20de18c83a08ce3 0x19324a0c2b1073d 0x1a4a50bc67b0966)))) (q (q (q (w 0x32dc5824a8b8ca6 0x49c0de4b2988d2 0x2d060ab81a29657 0x7c25b6c6530cfd) (w 0x13725c7c03301e6 0x9c41c34b9b87ae 0x2f0e0b687f69763 0xe2a5e3c35310a5)) (q (w 0x12a44964bdb84e6 0x2f7e57083d709ba 0xa725e1c16f1785 0x153c1dd4be191ea) (w 0xadc0fd4bf78aa6 0x61c29942b78566 0x3c00687f6983b 0x15343454c1f909a))) (q (q (w 0x30be0be8386984f 0xab260fc009183d 0xb6c1554c6d813e 0x324e13983869913) (w 0x114a64eca690bc1 0x12c45644ca1815a 0x14bc07b85289593 0x282e0888a0a9947)) (q (w 0x1592658c2db0559 0x27f42204cb58a6a 0x146c1d9851c996f 0x14764268c1e8a37) (w 0xe9260fc4790ae5 0x33161718cbd86da 0xe8a663c3670741 0x5d40cf4ccb85ba))))) (q (q (q (q (w 0xaf42d18ba4999b 0x16562ca8238974b 0x333e0d080e90345 0x135601a84d50285) (w 0x1fda668c9011235 0xa9a669c0a10136 0x3d41c14cd5844a 0xdb428e4cd7870e)) (q (w 0x1a444f94cd986ce 0x336e256864a93e7 0x116421f841f0c29 0x239c3a6873d0e32) (w 0x337e0ee87b299bb 0x33861eb80a10899 0x338e1eb80a108a1 0x2bc2672c9cb0a59))) (q (q (w 0x112a574cae917ea 0xc541814bf588e6 0x135c5c784dc99cf 0x3c401681f499d3) (w 0x1b8e371829e99d7 0x33b61dd84b10a59 0x203a4d6c9ad0735 0x3c40fa4cef8272)) (q (w 0x14bc2558c8a99e3 0x25742284c8b8a66 0x27e609989f892bb 0x291a679c49f1589) (w 0x2c746764cf584f6 0x33b6116833a963b 0x33de0f981f1055d 0x26ba4d6c3471359)))) (q (q (q (w 0x4e40de45a98b52 0x2b8425484dc99f3 0x11ec3c04ae187ae 0x33ee15e82bb116a) (w 0xe82517c60b145d 0x176267ec2ef04aa 0x6e25ffc5e117fe 0xff42ce4cff8266)) (q (w 0x1e8c09987949a03 0x34161ea859e9a07 0x114c22783ef1915 0x34260c281ba9a0f) (w 0xcda685c4130bc1 0x2874102824f060a 0x8545234d0d98ce 0xafc3bb42158436))) (q (q (w 0x291e2f185dc8437 0xa6c193826315dd 0x343e368869895df 0x2cf25d5c2bd1755) (w 0x25761ea8ac712ba 0x1372688c2df073d 0xc82689c3fd07e6 0x137a68ac6f31352)) (q (w 0xc45614d178a4e 0x177a561c4df09b6 0x3466207852f086e 0x137c26d83d11639) (w 0x60407981be963b 0x347625584a09a37 0x28f651e8d1f8a5e 0x50a690c263148d))))))) (q (q (q (q (q (q (w 0x14ca691c0050016 0x4dc6784d1f9a3e 0x3392692c33b066a 0x349e1d98543179e) (w 0x34a630583cd1a01 0x1782695c5bd0c41 0x281a696c5db085a 0x216c3bb87d908c6)) (q (w 0x28c615e8a30940f 0x34be04380950edd 0x34bc3ef80830ef9 0x34ce231861a9a63) (w 0x15a241dc45f1075 0x34d622f8cb7996e 0x21cc3ed81d10ef1 0x103c29e852e9a6f))) (q (q (w 0x34ee0b881b89a73 0x34f62fe85eb0bb5 0x110269fc11d1649 0xaf44374d4188be) (w 0x1a8635087149a87 0x1f6a6a2c3c3173a 0x16226a3c86f012a 0x1c7447384bd0c66)) (q (w 0x14d434545898786 0x243fd46338bc6 0x6f26a4c863001a 0x35360928d4b815e) (w 0xa9a6a7c18113bd 0x3400481f303e2 0xa9c0318bdc9aa3 0x3c6a44bdd8556)))) (q (q (q (w 0x354e18183849a93 0x2f726aac3030701 0x3c6a84d5799ae 0x35666ab83869aa3) (w 0x1f9c004800d0e05 0x192a6adc7e7001e 0x1a2c6aec687096e 0x3400787fe9abf)) (q (w 0x1ffa6b0c8770012 0x180c1534d63815e 0x359e24f84d89acb 0x35a608f817f037d) (w 0x35ae05480af0401 0x19926b1c0a91ac5 0x139c43849139226 0x5fc0c187fe9adb))) (q (q (w 0x35c619683829adf 0x35ce43c83c310e1 0x35d612a824f054d 0x35762f78d5d18f5) (w 0x192a6bbc9fd0ad1 0x1140ad4ab39566 0x35ee2f785da9af3 0x16726bec60904d2)) (q (w 0xc441c14d7f8c0a 0x192655986489b03 0x2ace23084691135 0x217c0c1817f101d) (w 0x36161158c669b07 0x188a6c3c7690881 0x5b467f4d898bce 0x15cc21a81a29b17))))) (q (q (q (q (w 0x5fc67f4d8d8aa6 0x28c054801099ff 0xdbc0044d8f815e 0x2744f84d9186d2) (w 0xe1a6c9c13b012e 0xc40df4d95830e 0x29046a94d978272 0x366e03283869b33)) (q (w 0xe126cec1830376 0x3552675c1bb19d6 0x213a6cfc38101e2 0x10d403f4da18786) (w 0x33aa6d1c0d701ba 0x9cc6c04ceb9b3a 0x95e12b81589b4b 0x66c0cf843900f9))) (q (q (w 0x1d1e30487469b4f 0x2e2a6d4c2730bc1 0xdbc1d24b8b89d2 0x36966d283a09b57) (w 0x36b626d8b61027d 0x31b26d7c22f0559 0x12141dd4db18446 0xcc1564db388fe)) (q (w 0xb3c6ad4db5805a 0xff45c44db785aa 0x19fa6dcc67b0cfa 0x193425983b31712) (w 0x5c01e4dbb9b72 0x1ab40fd401787d6 0x314063827d002e 0xfae22f856684fb)))) (q (q (q (w 0xaf4356c5a30c2d 0xb841738d5a9b7b 0x3706024815a9b7f 0x2ab26e1caab0c31) (w 0x17fc3114aad8bfe 0x17f46114dc58b66 0x18a42ff85c49b8f 0x190434345c58c4a)) (q (w 0x1a026e5c5e71b93 0x1884313868304aa 0x9543144dcd8b7e 0x1a44581867f0d06) (w 0x266c500850f1b9a 0x143e2df86110fce 0x2ef4500c8df12b5 0x28026e7c5bf0fce))) (q (q (w 0x270a500c5bf0fce 0x159c23687351a62 0x1a040f382190c7e 0x9543b787d50fb6) (w 0xac46df8db705ca 0x11543eb85bf0fce 0x1fa45008dcd1b12 0x373c34886530c9e)) (q (w 0x16fc29a850f0fc6 0x1f5623e856e8a1f 0x372c6ad850f17f5 0x28061b18b6c8a1f) (w 0xeea6dbc5e70d0d 0xac447d4dbf890e 0x372e0be852c91f7 0x9746e6c3fd0b8d)))))) (q (q (q (q (q (w 0x260c14f46778cee 0x1dc627687709b9f 0x189a6e8c413089d 0x30443474dd38c02) (w 0x375e1af83349bab 0x376643484ed0f35 0x376e3cc86590f45 0x377642984ed0f31)) (q (w 0x2db26efc3f90b8d 0x13b43d24de186be 0x13a445b4de389ce 0x1e8a6f1cde30f5e) (w 0x1e426f2c8a109e6 0xedc2474de789e6 0x6140f84de98766 0x37944554deb8302))) (q (q (w 0x27c44ba4de39bc6 0x135c1f983ba9bcb 0x15bc56585230a7a 0x28463068a109597) (w 0x14ae29e84110a55 0x2dae26b83f316d5 0xa9a6f6c00d03e1 0x3c41824def80ca)) (q (w 0x15ba6f8c33b066a 0x18243494df388aa 0x19646b6887c9beb 0x37bc1564d6d8ca6) (w 0x18421d807c9bdf 0x1f60cf81a30d16 0x26061d88b331301 0x37de1b783691ab5)))) (q (q (q (w 0x37e612c82530559 0x19fa637c1c118dd 0x37ee32884d707e6 0x1f8a6fec2ff0709) (w 0x25264a4876f03ce 0x37fe428845f1089 0x380616e82e30a39 0x15d2701c54112bd)) (q (w 0x40c0b14e0595b6 0x382604a88449c0f 0x381a705c45f0ad1 0x2b22706cc7106d6) (w 0x4943fb4e0f89fa 0x15fc5434e11823e 0x2a262bf8a88950f 0x2e222bcc57f0af1))) (q (q (w 0x29c6544b898b02 0x30a62fe8c289953 0x27d2641c6531905 0x193c51449f58c12) (w 0x2e862ff8ba09453 0x34da66cc35d19b1 0xdc2ca49499292 0x5e12080168b2b)) (q (w 0x3842120c5ff1065 0x181c3f84833824e 0x1d6600787588fe3 0x2fb266ac60d19a9) (w 0x17f46c44d37824a 0x34163058d049b13 0x357263bc3b518ed 0x140c6fd4e118412))))) (q (q (q (q (w 0x2b563288ad49bf7 0x31aa653c3b9194d 0x13a42864c6b800e 0x16a632c85a88a1b) (w 0x36e2693c3b91a4d 0x82c6ea4db99442 0x38361068e0c9bab 0x32623dac3b10f69)) (q (w 0x7ac10a4c998c0e 0x169e2bd85a6842b 0x2fa27fc50909fd 0x2e7a05ec0bd000a) (w 0x195468240bf8caa 0x2e7e3038bd28a13 0x313a5e9c65718d5 0x182c4ae4c4f8a8e))) (q (q (w 0x22e40e387ce92bb 0x34164318d4898d7 0x632605c02d1815 0x328a6a4c005000e) (w 0x5b46d34e138a7e 0x2992080c00b0202 0x104c6834a658102 0x38561aa839e9b4f)) (q (w 0x385e44f84610f19 0x386618280071439 0x188e2c085830c45 0x386e44f83c3119d) (w 0x180c1168221143d 0x387e0b6855e9c3b 0x171a710c1d90f79 0x23522ccc5990ea6)))) (q (q (q (w 0x15ba3a9c8cf0b46 0xecc1db84ab091e 0x389609381b89c47 0x9e2713c2291be1) (w 0x1b62ed85d900da 0x224a2d8c7450b61 0x6f23a2c78108c6 0x195c6764e298146)) (q (w 0x176c69685fa99db 0x3400787329c57 0x1a5a716c8c50012 0x136a717c005082e) (w 0x10ec03f4e31895a 0x2e163298b849c67 0x378271ac2df18c5 0x3bc1c24e37942e))) (q (q (w 0x38ee29f868a9c73 0x1a4a71ec2e51551 0x192464a4e3f8cb2 0x3c0fb4c958bea) (w 0x39062bf8009001a 0x1932721c2fd0eb1 0x1b243774e45895a 0x1bbe2d086808d93)) (q (w 0x198a574c4b715d1 0x18246ac4e478b46 0x8bc5344e4984e6 0x393630689689c97) (w 0x393e0b481670d39 0x14ba323c4b30c8d 0x27c1574e5182fa 0x2b9e57385dc9ca7)))))))) (q (q (q (q (q (q (q (w 0x395616e82e31c85 0xcda72bc0350675 0x396601982271c86 0x1a2272dccab0e0d) (w 0x2b3a72ec20f0a46 0x397e26d84df07e2 0x19f2730cd811849 0xcea731c63f0962)) (q (w 0x19fa732c02f005a 0x1932733c3f907ee 0x18242f04e6985fa 0x1d1c3048a769cd7) (w 0x39be14985da9cdb 0xafc3b74e719c56 0x39d607787029ce7 0xcd273bc135135d))) (q (q (w 0x390a73cc657045a 0x195c19b833b0452 0x39ee2df8e368453 0x1f7a73ec13d0675) (w 0x35d47204e7f8786 0x4e46814e819b02 0x3c3ca4d038976 0x1ea400487a9001a)) (q (w 0x3c00481f29d07 0x3400488069d0b 0x2112743c897001e 0x29ea744c8990432) (w 0x3c006800903e6 0x36dc2c286411c82 0x17f41cf82df12fe 0x3a3663886809d17)))) (q (q (q (w 0x341253dc5fd14f5 0xdbc0fa81f30706 0x22747ce8b06d2 0xdbc1b48e8f13b2) (w 0x32747c5e71d16 0xdbc2f38e8f13b2 0x3a747ce8b06d2 0xda42f38e8f13b2)) (q (w 0x6a4ecce8b06de 0x19cc6c44e8f8c06 0x276416f8e8b0d0e 0x43c3d149d98bce) (w 0x86439d4e91823a 0x3c004880e8e77 0x7643b54e93801a 0x4444234e9583ba))) (q (q (w 0x1e0274bce910f32 0x4274cc1c9039a 0x22c47494e9b801a 0xa744c184409d27) (w 0x214c10c88cc9d3b 0x374e23d8dd29d3f 0x3a861f58095123d 0xf0c751c0950889)) (q (w 0x3a9e08e83249d4b 0xa7c14d805519e9 0x3aae315858a9d53 0x9b46bd4ead8cc6) (w 0x3abe1e188029af7 0x6e2758c2630535 0xaf41cc4eb3805a 0xd1c0e583969d6b))))) (q (q (q (q (w 0x48c09681f29d6f 0x3aee04a88929d73 0x285275ec0951435 0x13275fc2bb0106) (w 0x19e2067c3fb019e 0x21ea760c5850b02 0xbb2761cabf11b6 0x154c59942ed84aa)) (q (w 0x3b1628088a50f86 0x3a1a763c2d70745 0x2eaa764c36b06e6 0x322254bc347152e) (w 0xf0c2214c898146 0x2b961048ae49d97 0x1f826e8c6071ba1 0x5bc4ba4ecd8106))) (q (q (w 0x9cc6174ecf8376 0x33ae67581b89da3 0x1541324ed382e2 0xb34169880a80ab) (w 0x3b5e20c85e09dab 0x15614d8055053d 0x1a7a5a6c4f11699 0x325a1a1c34b0686)) (q (w 0x5d44ba434b82e2 0x3b660ba8384992f 0x277a76dcca312e9 0x9dc4f149df82da) (w 0x87c000826493c7 0x3b7e0508a2e9dbb 0x1792770c0a30375 0x9d415545e5884a)))) (q (q (q (w 0x3b962098ca29dc7 0x3b9e059822b0559 0x202a774c16f15f5 0x1772775c2d5059e) (w 0x1772776c5e9081a 0x15d22f4c5e9081e 0x153c6d94eef88f2 0x3bc62ba854f8ae2)) (q (w 0x1f0c779c9bd1666 0x73c0e288a10efe 0x72c3d188a503a6 0x3bde1648d329deb) (w 0x6d608f816d0369 0x102a77cc6030d25 0xe82205c3b70a7a 0x46434a4efb86d2))) (q (q (w 0xb2c188880a9dfb 0x3bfe1d183a105a2 0x25ec30c86330acd 0x18ce37b86f9144e) (w 0x396a780c2910335 0x10cc5994e5b88ca 0x6ec08f89769e07 0x353476749778372)) (q (w 0x5b44ba4f05836a 0x353478289770152 0x35425a81a282db 0x12d62b885731b66) (w 0x36ca4bbc4690c31 0x3c162b885730a16 0x19fa783c45f1229 0x10dc1dd4f098b72)))))) (q (q (q (q (q (w 0xc9a512c625144a 0x2b9a785c2a1034e 0x45477e4f0d8bf6 0x3c3e36f82a09dfb) (w 0x15cc2ba855315c5 0x3c4631f846c8aa7 0x3c4e2ff8b231559 0x189278ac2b1053d)) (q (w 0x1f8278bc5e70bfa 0x12c45124f199d2e 0x15c4781868a944b 0x15c2781c53f0ae6) (w 0x24fc14e4f1b9336 0x29dc0348d069e3b 0x1c9c27a4d078bc2 0xa4c2ee43af875e))) (q (q (w 0x17dc61b44f58516 0x36fa2fbc6250c4e 0x17de2fb87278902 0x30de17382e11015) (w 0xcd46f78db519e1 0x36ea6dac22d19da 0x1a1a6dccdb9062a 0xac46304dbb8632)) (q (w 0x36fe6148c0298c3 0x19f26f7c12112e9 0x320c32085c307fa 0x9745c04c838ca6) (w 0x121c5564b818cae 0x3c7e5718570955b 0x3c8631f85c912dd 0x3c8e15d80870539)))) (q (q (q (w 0x1ee2792c349072d 0x247c2b44f278692 0x15861388560923f 0x5ae00186b902d5) (w 0x1ae60d7893f0541 0x24fe158845501b5 0x3ca61d383ab0985 0xa64795c2ad0035)) (q (w 0xa6615880810422 0x36ba796c2730035 0xb141cd4daf8166 0x2d1c5bb42c5868a) (w 0x4743544f2f823a 0xe4636483909e63 0x57a364c3c314cd 0x9cc7294f33808e))) (q (q (w 0xeec2e0867e9e6b 0x3ce610887469e6f 0xefc272845b1661 0x3cf605982ae9e77) (w 0x3cfe46a8e1711f1 0x1e22026c4010099 0x2ace559877d08be 0xc8a5aec16516b9)) (q (w 0x12dc73446e58dca 0x12c41fe85189e83 0x189a28cc67d0cf6 0x19ee23d85bf05ce) (w 0x3d0e13382cd0555 0x1f5a7a2c0790775 0x2f1c3cc4e099c12 0x2b043ce4bc794a6))))) (q (q (q (q (w 0x44c3c84ac194a6 0x34f27a3c4bb1d2e 0x2540d74d3d84da 0x3a127a5c1111e93) (w 0xdac33e4e85801a 0xdcc0af4f4d8c82 0x32942ec4f4f808e 0xe3c0fd4c7d98fa)) (q (w 0x24f41cc8351069e 0x179c3c44ca5857a 0x1e2c1a487749ea3 0x83c2e885309ea7) (w 0x5f434483850d16 0x14c6617820f8a96 0x24f24c8c9910d7d 0x3d5615e845f0c66))) (q (q (w 0x17725b8c2bd16e1 0x7c419a4f578832 0x3d6e4f187fe9eb3 0xfaa7aec1f70bc1) (w 0x2d2a7afcb710e62 0x351a7b0c3eb0e62 0x1aec1f54f63857a 0x25f449e46bb88be)) (q (w 0x1b6c3794f6587d6 0xfac21284088db7 0x1c1a7b3cb711a82 0xe5a7b4c5390a6e) (w 0x1b9c4a74f6b871a 0x14d42b346e78542 0x3db65fd88a8929f 0x373e10c8dcf1d95)))) (q (q (q (w 0x24047b7c62f0cc9 0x84419f833a9ee3 0x3dd614f839b1ee7 0x1a622d9c5b30cfd) (w 0x3a9a7bbc695048e 0x1e406c49ab9356 0x992237cc7108de 0x26ac1cd4f79809e)) (q (w 0x9ac1c349ab83a6 0x325e0bc8c969ef7 0x234a7bec0770341 0x390c1c24f7f927a) (w 0x62c0c488069f03 0x3e1602c816a9f07 0x3a6a7c3c0fd1999 0x1d6274dc009001e))) (q (q (w 0x272c5fd4f89862a 0x3e3608181589f17 0x3d627c7c103033d 0x94419d4f5983ea) (w 0x3e4e2a38ab69f23 0x117c34585e710cd 0x2f361b08bcc9f2b 0x203a76cc3011db1)) (q (w 0xc9a7cbc17902ea 0x1c406c4a439486 0x39a6734867c9f33 0x3e6e0ef81e70ed9) (w 0x56a7cec1210e05 0x31027cfc4b10972 0x362478b85e707f2 0x3e8e46f819c9f43))))))) (q (q (q (q (q (q (w 0x22723e6cf270f99 0x1ca2793c8450692 0x3e960068009001e 0x1c227d3c54b0d15) (w 0x3ea60068009001e 0x5827d5c1df0f81 0x329c79b4f919f22 0xe0c17b83269e6f)) (q (w 0x3ebe24a86fe9f5b 0x1ffa7d8c1c70f79 0xa2c7424fb382f2 0x3ede0e387ba9f6b) (w 0x21a27dcc2e31a09 0x3eee43288671c8e 0x3ef60e381d10ed9 0x1fba739ce730fd5))) (q (q (w 0x8241774fbf98d6 0x253c3454fc1840a 0x3ef466f876e9f87 0x216c04a87d899bf) (w 0x86e10d88669f7b 0x3c3e35f82191e1d 0x34127e2c4051769 0x178c4d24d5d9aba)) (q (w 0x70c3e249a584c6 0x3f2620c81fc9f8f 0x3f2e19d824d073d 0x38da7e6c2dd1045) (w 0x7343ce4fcf84b2 0x7943c84fd183a6 0xb747414fd383a6 0x3f560e881cd0ed6)))) (q (q (q (w 0x3f5e0e681c70f1d 0x3f5c3c881d90f65 0x9062f382409fb3 0x3ea265ac72b1969) (w 0x117c59a4fa99182 0x219c42d8fdb9e96 0x232a7efc79b1fbb 0x3f6c5058fe18786)) (q (w 0x13cc44e4fe3812a 0xd7c7084fe58f42 0x3f9e1ad83551ab6 0x21a27f4ce850705) (w 0x14d45fd4feb89e6 0x3fbe2d186c49fdb 0x3fa27f8c3590045 0x78c3bf4ff39c86))) (q (q (w 0x1e1474d4ff58f46 0x1e3c0f1876c9fef 0x7647d24e959d2a 0x168c43c4ff99d06) (w 0x1ec427988d49ff7 0x3fae7f5879a9ffb 0x3ffe3d88f4b0fdd 0x216a800c4e90f35)) (q (w 0x13a44565003812a 0x8147e750058f62 0x3ffc44f4fcf86b6 0x3ffe39a86c3115a) (w 0x159c7f2845f11ed 0x1e42803c55d0aca 0x1daa804c1d103c6 0x4026804876f039a))))) (q (q (q (q (w 0x3fe474181d90f8d 0x402e1aa8d049ff3 0x282c4698be91c35 0x73444f80951fb6) (w 0x34c4559891e9fb7 0x3f6e2748fdaa01b 0x7347ed8e8b1fb9 0x194c5e4835f09d2)) (q (w 0x13a40e68fe29d17 0x32561048c949fbb 0x1b62fe85e700d9 0x3f7c5f48c9514d2) (w 0x13a40e68147052e 0x38ba745c86b1d16 0x2a242098bff14ee 0xa5c5e486910cae))) (q (q (w 0xe82745ce8b0976 0x3f8e7428fdf86aa 0x17642f085830bd6 0x2b7c54486010826) (w 0x2a245e445eb9fb6 0x3f6c2f58c9915bf 0x3f8c1c145eb8976 0x276c4ec8c951c86)) (q (w 0x403e32b8bbe9fb7 0x2eec35e862d19a1 0x390c1c28165163e 0x2eee4ed8e11113a) (w 0x318c668ce5516e9 0x226c5dd865306be 0xa5c8078fdd1132 0x40344ed84e9039a)))) (q (q (q (w 0x3f6c08884e9039a 0x17825ddce8b0bd6 0x194c5448e111fc6 0x276c20986071792) (w 0x3f7632b88109d17 0x17ae2f58e8b1775 0x372c1c28d271069 0xe8241ac17d0a96)) (q (w 0x2b122f5c5eb06b6 0x2eee19d84df006e 0x9827f1d003035d 0xedc28f50038b7e) (w 0x404e22a8996a023 0x15a480ac45f11a5 0x117c44f5017913e 0x3ef414f50198ad2))) (q (q (w 0x34d604a8d34a037 0x343280ec6591159 0x13743b28c67006e 0x195c7134d0d89b6) (w 0x194c4554e27840a 0x117c48f501f8cb2 0x22a4448891f812a 0x408e72a839ea043)) (q (w 0x408c19a89e51bd9 0xe145ae901693cb 0x3c541cf4b5d8656 0x2acc2b487350d4e) (w 0x23248114ded9a62 0xcec1088ded1e2b 0xa5c78a8b74a02f 0x403408581cd16ba)))))) (q (q (q (q (q (w 0x403c43581cd0216 0x405c5ba4b5d987a 0x5945f94f15852e 0x15a439a86c3035a) (w 0x208c469809508be 0x73478a8355113e 0x2d7461e900f10d6 0xecc1fe8c7896bb)) (q (w 0x2dd417e8e370b86 0x2f245ae4c7986be 0xd6c1028e7a96bb 0x39ee80a889e9c6f) (w 0x4f468c8fc91e19 0x42c53482032042 0x4d40fe82770316 0x403c0859021027a))) (q (q (w 0x2d741ad8fcb187a 0x2f240e685eb10d6 0x361a5aec5eb203a 0x30f26c3c72b08c2) (w 0x17ac5ae84f3203e 0x3c561ea84dc9e1b 0x3c348078c791ff9 0x407c4358147052e)) (q (w 0x31e62f58b5d09e6 0x3ff41ad8fcf073d 0x2d74279901f18f2 0x16a25aec5eb028e) (w 0x3f6a63cc7590012 0x2a2464a806d1c7a 0x2d744ec8297187a 0x137c1f8851e9c7b)))) (q (q (q (w 0x2a6c1824f0d89b6 0x18c03080da9f97 0x9340f88fc90a5e 0x3f2c19a8b7504a2) (w 0x15942b4853508aa 0x40347f188e90e56 0xa5c085813d026a 0x1a9c80d4fc98cb2)) (q (w 0x14d415885650e6a 0x1d941828fcb1c2a 0xcdc19d8bbb0422 0x2eee32c82971f92) (w 0xd541af835b1ab9 0xc125ddc85d1776 0x94c50e8b75000e 0x378433e86411be2))) (q (q (w 0x13cc80f8feb06be 0x51c14b8bbb09c2 0x38f45ae85eb039a 0x196442e4253a01e) (w 0x38c43254bbb9792 0x2eec1294d5d952a 0x8446f642538bd6 0x2eee19b833b1caa)) (q (w 0xb8c72a823713c9 0x4084806813d026a 0x318c3498bbb0216 0x276c14b865306be) (w 0x40341718cd0846f 0xa5c1cf8bbb0216 0xd6c7f949e593b6 0x276c70889e506aa))))) (q (q (q (q (w 0x34d410e883a93cb 0x229c45488910b46 0x27943488659203e 0x8de8078a69046e) (w 0x3a8439985351875 0x378c085813d026a 0x93472149e58aba 0x276c1cf83370676)) (q (w 0xd541ad8c789777 0x378c70889e51776 0x407c1618fe511ee 0xa5c807823709e6) (w 0x17ac0e681470aba 0x2d7412989db1c7a 0x1dfc1718e8a846f 0x22a41cf82b10d8a))) (q (q (w 0xd541ad880a84a7 0x22a42d18e1104a6 0x1964329901f114e 0x2f22129cfdd1792) (w 0x8dc12984f3203e 0x7342f58b5d1c7a 0x1caa129c7ef046f 0x17ae22f85690b12)) (q (w 0x8dc1298fe70741 0x1e146638e9a846f 0xa4c177425383a2 0x23de3a6861a8f0b) (w 0x27965ba8e191be1 0x3b2a5aec2bf0d89 0xd741d04b7588be 0x318e11b87b09777)))) (q (q (q (w 0x334661d8d1d15e5 0x1782631cbbb18c5 0x254c14e4d1d83e6 0x37863e38fa492a7) (w 0xedc2078bd112dd 0x179c29285d89bdb 0x14945734df197f6 0xd6c7088e829c2b)) (q (w 0xe841aa835d06be 0x217211bc23718c6 0x9e21aec79b09d2 0x25c6844279950a) (w 0x3d641188d24950b 0x342609b8bec98c7 0x38666c9813b0379 0x38ca718c0ab037d))) (q (q (w 0x940674295852a 0x375e3298dd6819f 0x340a719c2971d85 0xc7c7a34d038252) (w 0x39560bc8f7a9c7b 0x32224aec65512b9 0x19444b04c898c06 0x1c2e303870a92c3)) (q (w 0x3cf2745c6071dd9 0x180433d4e9b8c1e 0x38e60788e388cf7 0x38ba080c2090201) (w 0x18247404e2f8c0e 0x36d63068db49d03 0x38da761cfd51fa1 0x2c6684e3793b2)))))))))) (q (q (q (q (q (q (w 0x287e3118a1e99a3 0x16c21eec3b507b9 0x12a471145b18af6 0x17962be85e49c47) (w 0x2c7275fc1cf1d7d 0x82c2fb4b1d8caa 0x3bb629283868bef 0x2b2a6dcca211b71)) (q (w 0x7b413e4acb8b02 0x3cf63038a7484fb 0x36d24c0c3b51301 0x182479a4db58cae) (w 0x38de3298e369e6b 0xf72668ccd110d5 0x188c51243dd87ee 0xb8617085f68c47))) (q (q (w 0x37b22fbc6531f9d 0x33444c64a259852 0xb9417e88229bdb 0x3446688839f070a) (w 0x34427a3c4610881 0x344611b886b030e 0x30f27d2c0671479 0x34444358385065a)) (q (w 0xcb611b886b030e 0xd6c688c3551045 0x7ca7e4c8ef0742 0x318a098c1370262) (w 0x7d41c54c638cae 0xb47d281311f97 0x61c0dd81b90abe 0x8dc7e7c86b1f4b)))) (q (q (q (w 0x17ec21b852e9fab 0x1940338bf315ce 0x61c4a68e6503e2 0x196419d89af0602) (w 0x61c5f949af8276 0x26bc1ad83551046 0x3f54196886b046e 0xcb61478e84846f)) (q (w 0x38444d7c7591fd1 0xe84161835b06aa 0x3fba7eac23713b6 0x21944348777057e) (w 0xd6c8054fdb90ce 0x8dc7088fe38742 0x2aa211bc2c31faa 0x34c45054aa985c6))) (q (q (w 0x3f563f787b11c36 0x3f9e4568bc9201e 0x2a244568c991fa9 0x1ec27eacfe70cae) (w 0x23547ea88ad09da 0x39fe73f87e89fab 0x37a27f3c53f0add 0x2a54325856f195a)) (q (w 0x3b2a6f4c53f161e 0x3ba44074fe98e2e 0x3fce09b8a6a9fdf 0x1fea805cdd910b9) (w 0x14ec23e500d830a 0x405e0e4876ca02b 0x1f3a59dcb3b0f21 0x2cec80dc7ef0382))))) (q (q (q (q (w 0xa2c1c3817d1faa 0xe841d1835b05de 0x1f2a177cfcf052e 0x3f327e7c7eb0382) (w 0x2aa41d083a306aa 0x24ac4b742ef85de 0x2eec177492b8ae6 0x34441d042ef90d6)) (q (w 0xbbe7e482ee9553 0x2eee59d81c1202d 0x2e462b8850b1721 0xe0a177c2c305dd) (w 0x357c2f7832d1c86 0x165c4324d1193b6 0x15c454a86888b2f 0x344411b885f0a7e))) (q (q (w 0xbbc7ef83a106b6 0x3ca444142ef8586 0x3f2629f85729e53 0x242635689091235) (w 0x16627e6c30103e9 0x3f5632b822d0c1a 0x405e42e84e710bd 0x2aa26dacdb50035)) (q (w 0x20f41d182cb05a2 0x3f1c3f142ef85de 0x176a41eccdf0f02 0xb641d14aa98c12) (w 0x22e427388ac99bf 0x3f3e7e787ac9f8f 0x15c280ec1c10f89 0x177c292840f15b6)))) (q (q (q (w 0x82c145829317e6 0xbbc53488b91046 0xe841ad8355046e 0x2fce0c381b886ab) (w 0xd5600d83550745 0x408646582bf0f0d 0x409644c84630f0d 0xd525eac3bd17a9)) (q (w 0xbbe17786591bea 0xd5627984690ed5 0xbbe80782ef10d5 0x11fc6d98adb1489) (w 0xe841ad8d1088ff 0x38447f182ef1fbe 0x7543b742ef85de 0xd6e5dd8b3b0f66))) (q (q (w 0x234445484e71169 0x2cee80b8868948b 0x216c1e1845f1661 0x344616883a49777) (w 0x39da7efc6591be9 0x7445824e778602 0x405e1338e849fc7 0x38aa771c0991dc5)) (q (w 0x4d44f64e2b83e6 0x40a61a98ba4a04f 0x1c143ff87090f2a 0x1e52816ccd12057) (w 0x1f6a817c7ff06a6 0x2872818cfd11fa6 0x40b400d4a1d84a2 0x40b6177855d1bc6)))))) (q (q (q (q (q (w 0x40c2819c1e30ef1 0xbbc8168fa59f4a 0xc040bf8384a05b 0x14d47ff8564a06b) (w 0x29a464c80f3153a 0xa6c7b182a09fff 0x1b844bd90189ec7 0x3ffc19982111ec6)) (q (w 0x62464c838b04c6 0x29a4177903511a6 0x378c816801b0602 0x40d48184fff8aba) (w 0x3ffe177902d1ffe 0x240449e8ffb0ccd 0x15a439a872d0df6 0x326473d8fa51ff7))) (q (q (w 0x3ffc19f801b11a6 0x15746f182ef10d6 0x79c6c74e7b94d2 0x7943ca4d639ac6) (w 0x6ec0c18d6f1f4b 0x40c481a90311ac6 0xc040c48bda9fff 0x37b673d8ded2033)) (q (w 0x39ee42b81e50f35 0x16a26f6cded10d5 0x40aa816c301026a 0x40b47fe801b13c6) (w 0x27c281acded05de 0x40d4818813b1746 0x19641778df5205a 0x6f25d1c86b1bda)))) (q (q (q (w 0x2d526f6c1271ac6 0x26324e0ca231382 0x4844e04b5593c6 0xe124e0cba316aa) (w 0x26345aac3010312 0x27064e0865919a2 0x9c46fa8a71070d 0x6246494a7194d2)) (q (w 0x2704538898d1747 0x29c64f08dec9383 0x319a81ac12f1bc9 0x21aa81bc33d01f2) (w 0x3b643ff49c19382 0x29c47ff4ed98ac2 0x40ee20c8a3ca073 0x13444e584750899))) (q (q (w 0x26c20a85330a5e 0x2d565aa8f5aa07b 0x3d6e20285e315cd 0x3cca81fc3010709) (w 0x9ac7c04f3386c2 0x15ac0fa426b870e 0x3eca2b5c3850602 0x1f6c0e387bd02ea)) (q (w 0xbbc5aa4f819ade 0x2d741a9876a96ab 0x3fea7d9c5a3174a 0x3ecc3d5892306a6) (w 0x1fa41a98ebe9247 0x3ece7d987ab0f0e 0x252c7fdc8e9035d 0x410615e845f012a))))) (q (q (q (w 0x17ac3d0809b1c5d 0x2e941a985a30f46 0x31cc81f902a9c5f 0x40aa821c01b05de) (w 0xbbc821818b0312 0x20c7fd502b8036 0xaf41aa876b1296 0x1ea481e435589e6)) (q (w 0x1e441aa90411fca 0x15746f1813b06ab 0x3fee0c5810b09e6 0xeea821cd9b037d) (w 0x252a4cfc3cb133e 0x117c04a84430ed2 0x1e4424c899f1fca 0x13cc3d482bd2086))) (q (w 0x378c26e83bd09b6 0x3fec0c584e10aba 0x378c6ed902d0f2a 0xc7c81584e709e6) (w 0x2d5400d89c10aba 0x1ff7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,1188999232510689289),(13,1425454),(15,827042477460455760500823244872),(17,9335174032858675609781),(38,1049431081818857606),(42,11143175519600959127590),(43,56831271399654718405759182972645556255),(54,9335137993064527020204),(57,779209057533853835),(62,9335043387783591919760),(94,927837191354318991),(95,1040450275608510671),(103,114910240563337),(115,65289816507438526236926088),(127,64383048328715367900954771),(128,815238954265763984),(152,824252750724522122),(181,19948530528354027813552134),(182,7895994680904189681750),(204,121508115734677),(212,299598114081900267279946555406),(218,716158662683549838),(244,80273610948643),(248,91819019944070),(249,94018043199622),(250,98416089710726),(251,124804368777350),(253,14905419600110310195234),(254,92918531571846),(255,95117554827398),(256,99515601338502),(263,1139547057717338269),(266,2089335797133173826439968242941962),(269,1080966174814380079),(270,130857051201611),(271,10847144912192706764806),(276,69823878640316744065187990),(281,819750800968704134),(282,1035927981531660455),(283,106115153797167),(284,1035927981128999046),(288,1139543212379611305),(297,477896845173195353846318374943),(299,6789199049178161004692),(306,163830185680906),(309,8412557571358463312011),(316,837765199746654367),(318,24846642993039092099235815724867576661325478240270),(330,130302598029450),(332,130845172359183),(347,122105197422654854925770786),(353,16711688375),(354,11806208971389213605905),(368,9187564047073665196177),(374,8855301948225745174700),(375,16644579511),(376,1080969475564880016),(377,6789194545579405934697),(385,100067639189650),(386,102266662445202),(387,102266796662930),(406,1067478468093370536),(417,123617129618052973334986786),(421,932347937874485393),(426,104090618338473698190703511412293838282004790036267449960188018710),(429,711654513233231905),(430,963872585040011353),(443,1116998273120780440),(444,1116998822675251352),(445,11806208971939372072977),(456,30225396227354094496661532),(471,2434136767347830231678982132613144),(482,121509659500722),(483,16711688345),(484,12027736550504451858438),(494,1135044011805515977),(496,569517707961641409315949715604),(501,12987016787981905813536),(516,181424519471114),(517,123709421117645),(533,1026942225639629000),(535,7674768884196946591880),(566,1085492868750647503),(567,5050884557559043442257631921684616),(568,1026944424327389391),(574,1085492869623087313),(575,74357350635025433485295761),(577,134702725243050),(582,596759038729692485308101558416),(602,8412728728485872509073),(618,9113587888804125139090),(634,130855441146029),(636,1121521666105204940),(639,1121521666642092234),(644,1040455773166624934),(646,3579060207452397232153),(647,9335174030106943537182),(652,616568497505045712391198146712),(653,1117015867454570648),(654,819754099772031030),(661,1013425378637856907),(664,139104865443997),(674,125359158263965),(679,8412728726288996737169),(681,1121521666642018461),(687,100615985512595),(688,102816082534539),(693,842273746169577606),(700,16577749207),(708,15237479035876091289679),(712,1067478470241165512),(714,1112498521582665895),(715,74357719601438151643971686),(716,614092617278964055144869986470),(723,2454431560583041301546289728946210),(724,69521167552049472674644102),(726,106115422691473),(727,931039717331005828323848421448),(728,297137347494716228791800496162),(729,9187586566722344911032),(737,1080992019110232232),(738,74962293209714411527602344),(739,1117024664621220008),(754,4021809089018348453932),(756,132507124736170),(757,279805884750272099218117746720),(763,9298280515571983720617),(765,1135039063399170220),(785,8892402621749917253808),(793,97025631585535377879203872),(803,138555110105305),(804,136355885449396),(805,136355885252788),(806,138554908508340),(815,111225640025567413313937456),(824,626472924403076050965243756749),(827,131957033476281),(829,1121528812259319953),(842,14351864145614343323654),(843,71939572733228475556675718),(844,14315123789751604543522),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(848,1508763056686546982),(849,34155991687204313848217632),(850,3514655),(851,3547439),(852,1860017436120989718),(854,13577348635934797389872),(855,3481873),(856,3514641),(857,3547409),(858,3514649),(859,3547417),(860,14206428078128464511811598),(861,34155991763780352463994912),(864,9187586568370538348697),(865,3547423),(866,34155991763778151360233489),(867,14647165183078376472610),(868,108202661326189092844003375),(869,3187015),(870,3186983),(871,71937986182620551390273670),(872,3186987),(874,14647165200672710262850),(877,97023196322556181427249166),(879,3481903),(881,34155991687194967395319822),(882,1589801458478759958),(883,299601136580997818180438376462),(886,3547447),(887,1121530462130864233),(888,80273610948675),(893,3547457),(894,14942313105852063088706),(895,2028448957264014187361744988487686),(896,80273610948709),(897,711649014735487006),(898,1035908187906162790),(899,15052993570294320398402),(900,1080944184179867760),(901,113813211979918),(902,3187019),(905,3023183),(907,3481935),(908,3514703),(910,3383639),(911,1544788004676763680),(913,3514711),(915,1085492868750647441),(916,702641815480746012),(920,3023201),(921,1116972981198831736),(923,3023207),(924,2941263),(925,31435871654542306642878486),(928,2271889873848535090615370251567138),(930,8265069165717538734161),(931,102816082608270),(933,3579064710499651502097),(936,34156139261156903524630560),(937,1135043460975173737),(940,1026919683100868776),(942,1896081971361808440),(943,3449191),(946,9076834028190153687187),(947,1445717610041311280),(948,3383631),(952,4464634531228745654297),(953,1139536065151533256),(962,8855504605810728960144),(970,684627416971264024),(971,9335169523761758765236),(986,8781686124661746294989),(987,16926990841650492131713038),(998,9150404801458388541468),(1001,24181431311140196295327758),(1002,8892357587952868196564),(1016,114363102503110),(1017,16616688715106468934918845048620662790),(1019,819735405792378934),(1021,102264380407942),(1023,864771402066083904),(1025,23879015370781403396653070),(1027,927821796849270862),(1029,963869287847886934),(1031,1008886590141939808),(1032,16510673103),(1033,7822338331537795268742),(1035,1139543212178481356),(1037,990879339733221515),(1039,1022417731398590602),(1041,138550546104488),(1043,1117015867454570701),(1048,16712057047),(1049,716156463526002742),(1050,139102583742621),(1051,16443252917),(1052,1661881594719895584),(1053,34156139369260888915304480),(1054,1008893188419747873),(1131,8264925050529462878257),(1132,200118431744044),(1133,864786795631353905),(1134,12322934001327489499206),(1135,125359158403281),(1136,1071970524325290126),(1137,911181903773496907051444265040),(1138,11142049619144025038865),(1139,3383655),(1140,3383583),(1141,2629919),(1142,1445673074652561430),(1143,16174817453),(1144,9150621011627119288416),(1145,9150621011629736509529),(1146,2629935),(1147,1855545175863590960),(1148,12987052816778589241376),(1149,1950155949793017888),(1150,1292568830941724704),(1151,11179569179656989171726),(1152,3449209),(1153,1445722007819452472),(1154,1445722008624889912),(1155,36574286156377732283760672),(1156,36574286196933771584536624),(1157,9150593986187708997784),(1158,1026940026482163865),(1159,3383599),(1160,26599578134303431016497166),(1161,36574286124867380446691360),(1162,299615645461932312132019552281),(1163,36574286124865180886564896),(1164,12986944725439260139551),(1165,13872496542763753201752),(1166,2892063),(1167,279803768576604364068803043350),(1168,29319661219450040407744537),(1169,2676402515505797222031713990586369944966258720),(1170,8855148803293056737310),(1171,3481959),(1172,14765670607),(1173,8412728728488557330644),(1174,71939498959765728715653262),(1175,1508768004556062768),(1176,1026937277300465809),(1177,32946918275615548856664098),(1178,11142297321521979711530),(1179,11142675620042320863246),(1180,3023151),(1181,12550750235),(1182,11806425149669892284448),(1183,5350195369497797992497),(1184,12953518129),(1185,113810125037703),(1186,12987016787981636935697),(1187,74357350589983389159465095),(1188,1008911880251637793),(1189,1020099166546597742856454406176),(1190,968374535870169230),(1191,1585388571379499040),(1192,1108003719860527254),(1193,14508844018487257410519054),(1194,10551974489564368805902),(1195,139104596893867),(1196,121508920557632),(1197,139104396050640),(1198,8523422700980246069390),(1199,125359426863258),(1200,1121523864993988761),(1201,1139543212849643722),(1202,19647258394216945615552526),(1203,1139516821147582617),(1204,15973802199),(1205,118208171557017),(1206,118208171548814),(1207,120960642089162),(1208,716157013415608374),(1209,113811198828698),(1210,963850593868234838),(1211,13577312604388260708369),(1212,6752269523437428572296),(1213,3514721),(1214,2892097),(1215,132504104665257),(1216,132506252288153),(1217,2744623),(1218,3449143),(1219,1292586425543950368),(1220,7637726759670443630735),(1221,10537361542),(1222,138548264124550),(1223,837756952402681990),(1224,1292595222710714416),(1225,1026944424931369167),(1226,1139536065151566031),(1227,1040449725382910154),(1228,1139536065151492249),(1229,1139536065151606984),(1230,139102986444973),(1231,76472970774313388866068634),(1232,139103523578010),(1233,1445681871819423758),(1234,71635164107590728847581198),(1235,8301989711202151415872),(1236,3383607),(1237,240186664156269352916145717279),(1238,19647073926779507122053142),(1239,1026923531458674856),(1240,1292563332980850710),(1241,1292563883072208918),(1242,16980418780),(1243,3449175),(1244,2810143),(1245,26599578080272879938953242),(1246,123708816728209),(1247,2547999),(1248,623996742056120849467177902177),(1249,1950085030084919310),(1250,12953444525),(1251,9150548936445525671993),(1252,9076838516396282732694),(1253,139103523545288),(1254,2892119),(1255,9150593972441799458873),(1256,113812004135051),(1257,1135013221050490926),(1258,14315123807345938333762),(1259,869297544836251801),(1260,139104932995265),(1261,2072805),(1262,96217939001483),(1263,87421711753363),(1264,102815008759955),(1265,1532043),(1266,609136019426052494796699058344),(1267,2892079),(1268,29319845722916825407553568),(1269,102815008735374),(1270,1108004270018576531),(1271,7084265876919165763648),(1272,7932924192900087103622),(1273,1112491924110303398),(1274,129755929600175),(1275,19647258394225192422604814),(1276,14429708435),(1277,12282224787),(1278,2892111),(1279,29319698112943135964528654),(1280,1121523865061089449),(1281,1121523865061351608),(1282,2744607),(1283,510087517066008461280727531546),(1284,589322330480304826479157575814),(1285,26599578080260235488075790),(1286,16980386008),(1287,1044962120432017583),(1288,1040432130981970062),(1289,13208413754460270542886),(1290,19647110820264355939139598),(1291,76171514222283411609288884),(1292,923324245609709708),(1293,14508844000472858901004302),(1294,1035923583015133318),(1295,74962293218737005958398120),(1296,136905708314808),(1297,9076640358562769608851),(1298,1135037963149426893),(1299,3481969),(1300,1121523315976560841),(1301,1135039063399211180),(1302,1071970520297775175),(1303,1040445877024571527),(1304,34156139369243293977493518),(1305,972895731307823254),(1306,1026938926702100680),(1307,12550750259),(1308,8781618566818641854599),(1309,65289669010057027776749704),(1310,7896116293487090090123),(1311,74357719601440901026996359),(1312,102816753819802),(1313,16624574905800796888285198),(1314,9150666047630171045977),(1315,130855441088621),(1316,13872496542762679066649),(1317,135797739929686),(1318,19647258394225192691040270),(1319,10671595662),(1320,9298167940976341516444),(1321,1116976274834137143),(1322,1040450275608486035),(1323,120960373448863),(1324,972895731106103367),(1325,36574286156395326617550880),(1326,9298271527616330195098),(1327,13872496542762075086873),(1328,1112502365711941710),(1329,1139543212849643727),(1330,87421509361679),(1331,13208332681418425950255),(1332,1884387),(1333,113810125013127),(1334,139104597278829),(1335,130857051578507),(1336,475425499119949557809109803041),(1337,130857051201579),(1338,130855776862350),(1339,130857051480203),(1340,13872496541113814548536),(1341,139104396001450),(1342,139096073543773),(1343,16980344949),(1344,139104597450972),(1345,7084261359569871495198),(1346,10671497355),(1347,16712130787),(1348,16577749175),(1349,16712057015),(1350,1139536064144818376),(1351,118211057238163),(1352,118211057508499),(1353,64987400666154528100458639),(1354,136355885293748),(1355,279794095952431733781381193750),(1356,68916704763853643288092819),(1357,139102986346675),(1358,120960373448851),(1359,626472319460447309444549263502),(1360,136355885252787),(1361,626472319460447307794946252942),(1362,1112507319017750679),(1363,134704537428114),(1364,129757540114602),(1365,16980344941),(1366,1085497268072161425),(1367,932356186829086879),(1368,102816283967647),(1369,1080977169931051089),(1370,1855617744771940408),(1371,139104395952333),(1372,87421241376814),(1373,139104932823253),(1374,1080959577744744497),(1375,1080943079768596527),(1376,1116998270905163831),(1377,74357424376962983069401231),(1378,74357424376962983069401222),(1379,1040449725315760270),(1380,1026944424931434696),(1381,74357535102466720739754139),(1382,1108003719927357575),(1383,1026942225639637192),(1384,87421241942158),(1385,8855301946026721869968),(1386,74660061754821750357098696),(1387,1103507267595632840),(1388,134704738697353),(1389,1026944424662982860),(1390,74356022203704008348475417),(1391,15235408055),(1392,9076766475296865173639),(1393,1121521666642092236),(1394,1116998273120706712),(1395,15839346858),(1396,41875732796356714152737085205759328456),(1397,125359426871496),(1398,13872496542762007986201),(1399,6288294749438710112992674367979542),(1400,616568497505117774933978185928),(1401,14094393483),(1402,74357424232830200660017286),(1403,74357424232828000630104198),(1404,9298280544712330510548),(1405,87421510361227),(1406,15101264077),(1407,15101296841),(1408,1121523315305160857),(1409,9187577558422571786409),(1410,12987016787981636993041),(1411,29319698112943136233275424),(1412,16980222106),(1413,13960339654),(1414,12986944727638752886809),(1415,16980541665),(1416,1121531563521802409),(1417,1108003719927636118),(1418,6715263390866586460175),(1419,6715398548333900587023),(1420,26599578134303431016529942),(1421,18112759891526742782501742838389424141),(1422,8523422700980447428758),(1423,10551929440923711389721),(1424,123709823754385),(1425,9076870067984033980582),(1426,16926990841650492131688462),(1427,12550815903),(1428,34156139337730741036646417),(1429,100615985504398),(1430,1540295399897227286),(1431,9187564047074940551344),(1432,29319698144468883111936022),(1433,1026944424662892697),(1434,1292586425275514912),(1435,29319698112917294823981070),(1436,34156139261156903793066016),(1437,1117015867253014617),(1438,1040449725517127830),(1439,1071971074416271499),(1440,8117544775266705023116),(1441,139104194674893),(1442,1139541562776740045),(1443,1292563883072307222),(1444,29319698112917294823981078),(1445,13577312604388730871887),(1446,12987052816778052313120),(1447,1035925232752582790),(1448,111229957072600614992216139),(1449,1107986124989735047),(1450,1116995524207099968),(1451,6789090952341408063623),(1452,15101247693),(1453,299615645646426784365235789894),(1454,34155991763778151293124625),(1455,29319845686869884500394006),(1456,1108004270019068039),(1457,1071971074416656519),(1458,34156139369260889183813712),(1459,128106058088617),(1460,34156139369260888311283782),(1461,74357535124984718876623054),(1462,1121523865061097655),(1463,71939572746743123132670154),(1464,111225344855148633803726895),(1465,1121520017039089872),(1466,100949475365906288218857486),(1467,10551929453568162258970),(1468,13208413754460270772294),(1469,9076622340315030012054),(1470,29319845722928921511723030),(1471,9187550532427432263849),(1472,8781690634856899731625),(1473,1121530463808970968),(1474,1121502422369616022),(1475,15101214925),(1476,1080992019110232231),(1477,29319845718421472788291606),(1478,1121523315305275561),(1479,116009685147786),(1480,1085492869623152793),(1481,11437373169657520209951),(1482,12550815901),(1483,15101239504),(1484,123709354033359),(1485,9076770979996004171911),(1486,100949475365906288218857546),(1487,1135039062660997324),(1488,1121528814205984976),(1489,12550791315),(1490,299615645461891771489036132384),(1491,10551893412126692425745),(1492,1504311682318065678),(1493,96718234826095207838384153),(1494,123709555384477),(1495,4888650045273050160963861810184224),(1496,102816082509963),(1497,1540347076943732806),(1498,34155069322960886986653713),(1499,968389930576674995),(1500,14764630043),(1501,4178636926202813139085402797506582),(1502,9335174032860353593513),(1503,2015463),(1504,1540278906014392339),(1505,6715331001493094449206),(1506,34156139369251542462447686),(1507,1116992773347090489),(1508,2015439),(1509,106115422847129),(1510,7969817691493336531089),(1511,139102986608851),(1512,9298240007917235052746),(1513,1040433780786192519),(1514,1108004270017929239),(1515,12618009843415447429145),(1516,1657454962584387664),(1517,102816284008602),(1518,8781442908838840983698),(1519,609138438827357851027225297031),(1520,1445681871819456526),(1521,15201256648396795215928),(1522,12655605966224877092920),(1523,15973802167),(1524,16175128759),(1525,15532703509395867631641),(1526,87421241925767),(1527,76171182144857988411244731),(1528,15532703502796717482006),(1529,12550660246),(1530,8892402614052329169094),(1531,1026944424931295389),(1532,931024605758134528723592339478),(1533,16980517084),(1534,10671472663),(1535,8781668103664690380938),(1536,86446313615642170845552665),(1537,9335174027361922941128),(1538,1085498367650693293),(1539,12550619187),(1540,66498926681891257304948876),(1541,1108003719927160967),(1542,76171514199764864455123160),(1543,9076770979996205572249),(1544,1139536064882999453),(1545,1085492869623152855),(1546,8597155617034575487126),(1547,1892567),(1548,9335169523761221689498),(1549,11437508292489815449622),(1550,115462278439071),(1551,123709823770769),(1552,1085498367919333575),(1553,1085498367919333552),(1554,102816552485034),(1555,139104060448981),(1556,16175087821),(1557,132504104665233),(1558,61146942257473754413815136910865662018),(1559,12550750365),(1560,1445708812874612768),(1561,139104395927753),(1562,139104060334283),(1563,8892294512816187121750),(1564,14765211787),(1565,14765482123),(1566,2015473),(1567,1040450275608019079),(1568,139104060473544),(1569,1396180209673625622),(1570,139102986576077),(1571,120960373448843),(1572,130305752522906),(1573,16980476021),(1574,1504313881341321230),(1575,2072781),(1576,130306893562027),(1577,16712057063),(1578,2040039),(1579,16712081639),(1580,1040450275608092807),(1581,6774572421017909044438524787998786),(1582,9076770979995601518727),(1583,9335137996365880893652),(1584,1085498367649914929),(1585,8523224525001234464906),(1586,1040450275608289415),(1587,9076635854412245549202),(1588,74357461139831894129655943),(1589,1135030261868929055),(1590,8781442908838572466311),(1591,10551785325185745502233),(1592,1121521666105114777),(1593,12550619275),(1594,136902151110809),(1595,9298280544712934490313),(1596,4665518774484313454274119615185046),(1597,16980345005),(1598,76473339767749355129921736),(1599,1139536064815988936),(1600,9187586561773535764633),(1601,626472924366146514227314466984),(1602,139104932823221),(1603,1076490615620288692),(1604,1085463728873529489),(1605,1026935627563204762),(1606,9187586568370605449369),(1607,6494033123002691993736),(1608,102815008792718),(1609,12550791322),(1610,139104865886381),(1611,7896048723000072126550),(1612,1135039062661054671),(1613,990911229396148426),(1614,130857320399018),(1615,14564368591),(1616,8781582535272575656075),(1617,14765605011),(1618,67132504457827065467285634022837059613),(1619,76473745677191467822153941),(1620,932325396946477102),(1621,123616834470152191827386402),(1622,16443416783),(1623,120960642048205),(1624,8892402596457726746766),(1625,13557522579),(1626,1855604549021794336),(1627,29319698112943136232964110),(1628,1026931779137937562),(1629,1139547610224885960),(1630,106114684625049),(1631,9335169526510806311126),(1632,8781690624962771632329),(1633,10551929453568162258958),(1634,106114214731921),(1635,12953493657),(1636,16980541597),(1637,12953428113),(1638,990894732896010387),(1639,120956816351372),(1640,16913186955),(1641,7637771781922016583734),(1642,1040428282691272873),(1643,12550750355),(1644,869296444452053046),(1645,136355885244596),(1646,13245271208861257801798),(1647,16174817455),(1648,7933036814230610911367),(1649,8781618567368733237383),(1650,1139536064144801946),(1651,134702389682322),(1652,9076770979995400331402),(1653,12550660250),(1654,1040432681274695830),(1655,67707778714526292569571424),(1656,98416425255046),(1657,74357424376960780288024710),(1658,16616688737389691836617105506075492358),(1659,8781438389294415822982),(1660,118208171458695),(1661,67707557569739948162424879),(1662,8855306447427124691088),(1663,118210050646163),(1664,74357719596929604415701158),(1665,968361341193633816),(1666,102266662387880),(1667,8781677124059494170763),(1668,100615985438855),(1669,130857052004522),(1670,609136020532996752457189408918),(1671,11031603344631304355874),(1672,106115221545129),(1673,1108013615867830422),(1674,1445686270402904102),(1675,9076766469798703095958),(1676,124258572648602),(1677,116009148244110),(1678,8781668103662005731462),(1679,117661301424274),(1680,130855440588843),(1681,963870386017198219),(1682,9076626847212990881930),(1683,16980287642),(1684,9076838535089926774950),(1685,9187564047075276095689),(1686,130857051988138),(1687,711647911263723535),(1688,927828394320977935),(1689,13577312602188029493265),(1690,279803768576604378913216659487),(1691,87421443252359),(1692,15101173914),(1693,102815008792726),(1694,132506319282349),(1695,26296202859679909463449614),(1696,12322934001327489499150),(1697,7600923311624432263215),(1698,279805884750272098667825020966),(1699,7600923336362504347663),(1700,837756402579759239),(1701,96217938968711),(1702,96217938993287),(1703,10671562899),(1704,71939498793112749145948328),(1705,842273197957267602),(1706,6899902037667010003090),(1707,8781492448984833540251),(1708,1071959527463968938),(1709,810742502202261534),(1710,9150693080772875026582),(1711,139104865845428),(1712,864790096045736000),(1713,58034896418080613427060769),(1714,1085464278964977830),(1715,972895730300797075),(1716,842260551761551502),(1717,815247750492995727),(1718,9113556364152797864000),(1719,7084391984856363483200),(1720,1112491924714348714),(1721,8486466149785069477952),(1722,1071958427885191337),(1723,1508759207389298720),(1724,7969898747490334834823),(1725,1139541562776576173),(1726,139103388950701),(1727,1108013067185733798),(1728,102816753819818),(1729,1008893738108371040),(1730,74355800919350063341387911),(1731,13023838208638473871374),(1732,139104396050608),(1733,118208171581587),(1734,123708816728212),(1735,788217355763310608),(1736,9187505475537685807239),(1737,7932924197847889485967),(1738,12550750367),(1739,968383331963191431),(1740,842274847358926994),(1741,102814673133707),(1742,12550660235),(1743,6899902037667010003095),(1744,8486321976872633163830),(1745,53199082445646305766228104),(1746,106115422920879),(1747,1071982069532541070),(1748,1071980969685639343),(1749,136902151110825),(1750,609131789255712092908820824210),(1751,8781690624410935222407),(1752,8781442908838773792903),(1753,1026944424327389329),(1754,1040432681274703918),(1755,16980541681),(1756,623997044508981743847139074215),(1757,139104060121269),(1758,111225640025577860217970735),(1759,76473745654671270527910088),(1760,7969898747490334834833),(1761,13577943169909817737264),(1762,1121528814205984944),(1763,132506990485680),(1764,139104932954293),(1765,120960373448861),(1766,1117024664621359272),(1767,255041945181199821217651351566),(1768,13960339598),(1769,1085495067438088337),(1770,9335151509361906786461),(1771,1121502422369714342),(1772,1116994972370542679),(1773,1112472676616028184),(1774,9150404799260976144438),(1775,1117024664621293736),(1776,810742502202245148),(1777,1117015867252736089),(1778,6752183951195412414550),(1779,5829855740962542395422),(1780,9335169525961117302928),(1781,91819892498566),(1782,475424289898909977107539697697),(1783,64684283546847403920375894),(1784,1139543212849643675),(1785,123709823844433),(1786,2015407),(1787,9187347845151808798750),(1788,1071984816164249742),(1789,1121514518809747640),(1790,102816485163155),(1791,8855364996965891448886),(1792,7121262966551994310710),(1793,125359426347162),(1794,1026944424528707788),(1795,7969822201690302128264),(1796,7600878300365559554063),(1797,12987016787981637378080),(1798,9187397382547679944840),(1799,1026944424931434711),(1800,16980574381),(1801,139103322062995),(1802,129757204529307),(1803,1135020365459497041),(1804,968374535870103697),(1805,1135033563759697991),(1806,614091105974070521880817033383),(1807,100615985537171),(1808,7084252339176946802713),(1809,8855450582408893153424),(1810,100615985512601),(1811,1040433780853498025),(1812,96217938968721),(1813,623994324130676623468972294278),(1814,1116991675178483832),(1815,21011472423283746390762851731124005848916422942752),(1816,932332544376094859),(1817,1080969473349263407),(1818,1121528811319910573),(1819,1121528811319910569),(1820,12550594707),(1821,16980476129),(1822,711652309847171095),(1823,15973671095),(1824,124806650757288),(1825,8412557571359201657000),(1826,138554908500148),(1827,13872496542763753201720),(1828,12550799535),(1829,124806315171975),(1830,15503909039),(1831,123615100178952994481725446),(1832,120959836577949),(1833,8781438402490166026375),(1834,102815948316811),(1835,9076694401758298161287),(1836,609135415000036175628993880199),(1837,153824247165813226898073070772647151149090),(1838,1139547059328016539),(1839,74357350617011035043365014),(1840,102816753828010),(1841,9335174032859011391672),(1842,1107986675684991111),(1843,1121531561172869304),(1844,5111783788616692920817081547940019),(1845,124258371362986),(1846,1017916331868340363),(1847,1071980968007803050),(1848,9298240007917234692266),(1849,8855148803289835233310),(1850,5829869268256850755614),(1851,968376736571383955),(1852,1040432681274720431),(1853,864793393237860385),(1854,9076766459352336089223),(1855,8486430102296889712670),(1856,8375664084311025746090),(1857,810742502202212376),(1858,1026919682631098536),(1859,927840490828922958),(1860,8486430115490425069607),(1861,132505044361386),(1862,75264635327079107953885337),(1863,16175194158),(1864,963853886832238615),(1865,1008905284121591904),(1866,702645114417979425),(1867,963870386016215063),(1868,1008885483583037465),(1869,932341341542989959),(1870,24181431311148993462222862),(1871,9150620988537844391975),(1872,279803768724178316658479456278),(1873,12322780866295170981919),(1874,100949106358957323512569887),(1875,11437373169657520111647),(1876,3367548648892260790728930442054176270729756678),(1877,1612352995009028134),(1878,113652235457524654890483750),(1879,255041945144283802426570653710),(1880,1360181098931675174),(1881,87421510344839),(1882,11806425149670160719904),(1883,11806208974138932191257),(1884,968367938397724810),(1885,8265069139324829949967),(1886,23878056036510077672480790),(1887,2398328957001978265617),(1888,136905708314840),(1889,54408192786748712834834463),(1890,8302030247994227081244),(1891,12953444497),(1892,9187406391946964574286),(1893,12322888959833724805134),(1894,7895918079570966880271),(1895,64683398121143515860746326),(1896,12550791325),(1897,12550660253),(1898,7896017208799139078230),(1899,130857051701387),(1900,58035339248040717371621440),(1901,8117531273812396523606),(1902,737901123225207328692987297831),(1903,1040445877024596103),(1904,96217939001489),(1905,1071953480082661515),(1906,14765645971),(1907,8781582524825738797191),(1908,87421711687819),(1909,8892294512816187367510),(1910,121509659500714),(1911,123709555335313),(1912,1026944424595398801),(1913,1026944420635943057),(1914,963817603619627039),(1915,13577312602188029632529),(1916,16510754991),(1917,16711688373),(1918,117570471175457090184601610),(1919,963876435143286870),(1920,797232252337733780),(1921,139103523578009),(1922,1026944424863801489),(1923,299615645461932311582263738393),(1924,9187586561223780016312),(1925,6288294709540321106910483858055195),(1926,614092616688564651548300476566),(1927,10588894999310626013198),(1928,76473745672688417816322255),(1929,9076883581533171556518),(1930,9076838534540707881110),(1931,139104395854000),(1932,7896026205551489368087),(1933,1139536065151566024),(1934,1292559484488859662),(1935,1121521666642116812),(1936,76473745672687318908764374),(1937,11142189240628413808657),(1938,11806461178467179749408),(1939,9150512902143969075257),(1940,188030850195478),(1941,1071953479478657070),(1942,12550758446),(1943,26296202859679909463449626),(1944,15237402448841687842847),(1945,65288746528713412862705809),(1946,842269348726972551),(1947,42041886295828317110631647530169335977),(1948,102816082411559),(1949,3579060206902842753046),(1950,13893157006),(1951,871585959134056316421513338912),(1952,9298262516566905512115),(1953,8781492448434943303822),(1954,8412670170694258139277),(1955,12322861933837510909966),(1956,10551893420373096783894),(1957,86441406191725022686732313),(1958,9335174032858675585177),(1959,75263602025642968384438417),(1960,1139541007517220880),(1961,9150404794861318774800),(1962,626431815611830702781243973664),(1963,130857722790027),(1964,9076626847211648532614),(1965,11409399883),(1966,8781559999678762795142),(1967,279807093454708262015361998880),(1968,34156139369260889183739936),(1969,747778050492341194612722188326),(1970,279803768724178326555694850080),(1971,4103816289604221638392339583088330153618685962),(1972,123314123386407213708361757),(1973,11806208971939774726173),(1974,1139531666366005334),(1975,1693419986250825779),(1976,1896081969482498099),(1977,1107986123713880103),(1978,53175245728218750939590761496292098062),(1979,16616688727486171559200521059907477510),(1980,163836561031211),(1981,102815948292235),(1982,990887036314665105),(1983,96723363809083132045811744),(1984,58035339121917383789772833),(1985,927844337978490958),(1986,19948862596769502709563398),(1987,990894732896051347),(1988,1103507265045233832),(1989,139104396017864),(1990,6789217056979600720008),(1991,990891434361176217),(1992,74356907728502484863492246),(1993,16980517069),(1994,9335043395476146233423),(1995,8264983604474263158880),(1996,7674552679528794251400),(1997,702640713217089569),(1998,55314186107630342338822174),(1999,995412625906122888),(2000,139104396017840),(2001,68916778546300497022845068),(2002,45944568216195854194188321),(2003,16980476061),(2004,1080962878159519856),(2005,7600761173241754034209),(2006,11437823592292419944470),(2007,16617114722467984875198678134427828230),(2008,7084252339176946802719),(2009,2564800781545168580897489120350683604126531606),(2010,1026919682966642856),(2011,837755299107708959),(2012,7121280980950504013969),(2013,113648177709826069249294392),(2014,927843788423290895),(2015,1135030262004154401),(2016,1080963428250927248),(2017,12987647368346131365920),(2018,61357154665405053803905041),(2019,1135030265761964121),(2020,16980386000),(2021,6899847980176219652230),(2022,842273747645841542),(2023,8855148809893817745441),(2024,864774697848676383),(2025,711652310518341665),(2026,74962256293718160435437736),(2027,702645111263338527),(2028,711654513232846881),(2029,5030631862444568712879145958629408),(2030,15503843511),(2031,14429905071),(2032,8855473044873370263623),(2033,12987016787981636984849),(2034,9150512885652569923662),(2035,139103322177744),(2036,15680196381248863199246),(2037,1116994972370608217),(2038,16980516957),(2039,67705712670180088998838368),(2040,9335174032858675601589),(2041,113811735699591),(2042,7895891089862395871265),(2043,810742502202146832),(2044,54408008319310178454085665),(2045,2765619113909139513026216373801426711263060000),(2046,1135043455740551257),(2047,475425499119949553959544037409),(2048,837753100084912215),(2049,75264524430413293931511944),(2050,1135024764042879065),(2051,871584749913088801011032358944),(2052,711652313672720417),(2053,1117010367815549017),(2054,837756952268390534),(2055,1892535),(2056,9150593986187239162008),(2057,1040449725315760209),(2058,1085492869623161041),(2059,8412557569709665771688),(2060,102816619552915),(2061,1134993977985212441),(2062,8264843959342521901081),(2063,135801967935574),(2064,8855473062466562695215),(2065,68915893003520612515602577),(2066,8486430094602053402705),(2067,1108004270018846867),(2068,299615645461891771488432029721),(2070,69521167570066619963170950),(2071,58034047809302028981575737),(2072,864778000075071521),(2073,7084198295981418356761),(2074,64986515001748312434982998),(2075,9076748446053338235030),(2076,475425499119949557807834734625),(2077,963873134930444427),(2078,626466576583152734452417962123),(2079,102816619380883),(2080,2454451365810096621217964653535254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2505256,get4 s2505256 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2505256 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7948188ed30f1d 0x2d541778ffb03be 0x40ae005903a9ff7 0xe1c1c2830103e5) (w 0x62c822cc732087 0x159425286fca08f 0x1bcc395891b194a 0x23a423284671202)) (q (w 0x32960d58b490d7a 0x178c04082631461 0x181c2ec86970bc2 0x27c42f588070826) (w 0x168c652810b1bca 0x7a437887030e52 0x5f40fb87050e02 0x5948238189030e))) (q (q (w 0x7a600d8b55208a 0x28f482084151121 0x42c09781270fc2 0xd847c845eb8016) (w 0x160c20c8ae68e03 0x40ac32c870104d6 0x2d5400d85eb04ee 0x7a427384e11ff6)) (q (w 0x1c060978dee8bd7 0x37922f5c5eb2085 0x17ac0c587010312 0x7a67fd81e909ce) (w 0x3fec712856b0f65 0x2d540f481d303be 0x60c0bc87b28ad7 0x28c60938f9c8bd7)))) (q (q (q (w 0x37be0bf81710e51 0x37bc3d981750e05 0x77c0e9856b0bd6 0x1c220f4cb5503d2) (w 0x41142b5c18b0312 0x38bc43241e983d2 0x4ec6f188571246 0x7a400d855d05de)) (q (w 0x40f482087a09247 0x2e941a987a90f22 0xd525aac10b1f66 0x22621aac10b09e6) (w 0x22f43f4903d2082 0x215c1aa8fb316aa 0x270417789230282 0x42c00581e90036))) (q (q (w 0x124c29a8b7c86ab 0x2eea45ec5330a5e 0x22f420a886509ce 0xd54097885d09ce) (w 0x186a1aac1e90216 0x181c22748399072 0x117c42d809b082e 0x2d743bb883908aa)) (q (w 0x3432491c5a3057a 0x1384273885d0cb2 0x215c432801b1246 0xd560f482ef06aa) (w 0x1f647128afb0ed5 0x215c0f381d303ca 0x2706819879c9247 0xd525aace2515f6))))) (q (q (q (q (w 0xd560f482ef1246 0x248e0f482ef10ad 0x2ffa5aec0fd02b1 0x29a45bec4130c0e) (w 0xaf441c845f10b6 0x2ffe00d8bbb8b46 0x217432c90270ff5 0x21945ff84e109ce)) (q (w 0x2ffe491835503d2 0x1e543818a310371 0x38be2af87d89463 0x2ffc0e981e51462) (w 0xd560f483551246 0x1ef409381d90f39 0x248e031816f037a 0x1e3a5ffcfb10fb5))) (q (q (w 0x1e4c3cf8791194a 0x32965d283530f4e 0x124c4748cb50a51 0x21743ec8b190356) (w 0x32960858ca5025e 0x28765a78a1d01b5 0x216a5a7c6910675 0x3f6c50e8b4f089e)) (q (w 0xcfc22a845f194a 0x5942d18ba51072 0x614030806b057a 0x7a442b806302f6) (w 0x21941aa82ef0036 0x4bc3cd406183d2 0x13cc42e86591a1a 0x7a403084e109ce)))) (q (q (q (w 0x217432c84da80c3 0x219250ec4e109ce 0x1e525ddc01b1776 0x1fea380c0ef0e02) (w 0x13cc3808a1d01ee 0x215c0308bbb09ce 0x18617781e906aa 0x1c060b781270f1d)) (q (w 0x2eee3ec8063037a 0x1f640b981810e51 0x77c0e981e51776 0xbbc1aa885700c2) (w 0x7a4433406183d2 0x160c135406180c2 0x182473685db0442 0x3b5a0f4ca6904e2))) (q (q (w 0x3296304835584ea 0x114a686c06114d2 0x40d43ca4e6d8c1e 0x3e46180838a9daf) (w 0x7cc1c54f9d84e6 0x51c1be4fb183ea 0x3b5c7ac81fd0402 0x1fea1bec4bb0cb2)) (q (w 0x11a45b24ed79f62 0x14d405385e30eee 0x104c65186970bb2 0x2c1a34bca690c12) (w 0x117c1e1883b043a 0x29a434b885b1077 0x217427386978c12 0x2b125b2c5a31f3a)))))) (q (q (q (q (q (w 0x4d424f85330826 0x3e744324f598cb2 0x18476b8f5916ca 0x104c7c14b659a1a) (w 0x1824139883b1cd6 0x168c0fb897509ce 0x20ee382837d0ff6 0x2b1234bc69710b9)) (q (w 0x168c34b86591792 0x3dc0c48865143a 0x34345b2883b01de 0x1eca07bc06105de) (w 0x1a5e5ff81df03a6 0x3b642b081d31461 0x3ffc53881470d2e 0x21bc0e987de8ac3))) (q (q (w 0x28762a5852c9077 0x2d9643c81d30fd1 0x1a5a518c1e51461 0x29c67ff8a7102f2) (w 0x5bc0ef81e50f1d 0x2ffe0058ded1246 0x5d4686c1d30e05 0x1ffa76cc6971f02)) (q (w 0x27743fd4d0d9a1a 0x37b47d24f598abe 0x3d645ff81810ffe 0x74c3ec4bffa072) (w 0x15847acc8571bdb 0x74c42b45618016 0x3b5c8218e2f1f4b 0x3e945dd45618ac2)))) (q (q (q (w 0x3432538c18f14e2 0x15845388bbb82ee 0x2ffc8188697028e 0x3de03082ef01ee) (w 0x1c220f4c1e910cd 0x1840f488671f3a 0x15ac433406181ee 0x3b8a030c0f700c2)) (q (w 0x40ac43440f78c12 0x18443480612086 0x1586639886883d3 0x1ccc4348f9d2059) (w 0x7a603081e90ac2 0x6242b0c18b0e65 0x18443481e900c2 0x7a6816837c80c3))) (q (q (w 0xdf67ce82731f95 0xa9a2b5cc9500d9 0x88630182d50442 0xdf2538cbb12085) (w 0x410a5ffcf9d2076 0x19648134e2fa056 0x35ce6b9886e9daf 0x3e764358c3b2085)) (q (w 0x2bce4358af32085 0x12f41de8bf51c35 0x22b4273871f0bfa 0x160c13b8cb903d2) (w 0x12ac2ec85e10ab6 0x14d457984930a42 0x21ac2ae82ef1f3a 0x29a40308c290bfa))))) (q (q (q (q (w 0x7a41aa837c83d3 0x29a4030886b0bfa 0x17f471f8e2e83d3 0x29a4030856b00c2) (w 0x4843cd44ab83d2 0x199418d835301f6 0x18e455086491202 0x14842b286870e5a)) (q (w 0x215c5fd85350a86 0xd542ec8b3b03e6 0x19642f38a7b17fe 0x7a425586030d26) (w 0x1842ae82ef14d2 0x486236844a81f7 0x3ec53781891319 0x21ac03085fd14d2))) (q (q (w 0xd5647d873483d3 0x37c2255c5250d15 0x29a40f4855b8bfa 0x1daa07dc0fb00c2) (w 0x2bec0f4c1e703ca 0x1ffa324cb55024e 0x157c0dc86491462 0x77c6f74649834a)) (q (w 0x1c0238fcf810306 0x248c0de81df03ca 0x5e476c470180c6 0x77c39448fb8d2e) (w 0x192438087ff02e6 0x104465c470193f6 0x31e2491c505121a 0xbf44918bcd1ef6)))) (q (q (q (w 0x16a6717812f0b52 0x1f9c2d4492390ee 0x2524686892303a6 0x1c0434b90310aba) (w 0xbbc07d88570b53 0x3ec38085a91bda 0x2c82145a985de 0xbbc2d488571247)) (q (w 0x1c042d489231bda 0x2eea2d4c2ef01f6 0x1a5c2d4892382f6 0x16a607d82ef0e02) (w 0x252416d86031dc5 0x3d62518c55d05de 0x1924518837d05de 0xbbc03080fb0b52))) (q (q (w 0x1ef40ee87788b53 0x74c43b46499f36 0x248c2d44a318fce 0xbbc07d87010d2e) (w 0x125e24b8fae81f7 0x16a62098c8b1615 0x1e42380cb0f173d 0x405a491c7eb2052)) (q (w 0x2bce15682af04aa 0x17c613685f115cd 0x80c19c82290609 0x16042e38677040a) (w 0xc160c28e308453 0xce630780b519ed 0x28f233bc5c11401 0x25ba51ec00b0316))))))) (q (q (q (q (q (q (w 0x1882216c3b7085a 0x33ca2c0c5810b06 0x14ba5aac659026a 0xf7a208c4110316) (w 0x2cfc2974bbb87e6 0xaf44d14b3f882a 0x7dc2844bf5927a 0x29561ea8a5519d2)) (q (w 0x185a5ffc49f1539 0x311456d4c79857a 0x2e065c08e2699d3 0x2e1e56d84c7170d) (w 0x1bba679c4151479 0x38f478c46ef867e 0x37be16f8e849bdb 0x2bc2226c5210899))) (q (q (w 0x61c6754ae995d2 0x33ae0ed876a95e3 0x1dca5f6c13917d9 0x1e826f8c4f7136a) (w 0x7843b64e2789da 0x33ac3c74e2f83ae 0x38ae0ff8e2a99d7 0x16660f881fd0b31)) (q (w 0x38aa718c3850ad5 0x61461c4e2b83ee 0x374148807e9873 0x289c77b429181b2) (w 0x3b660f080109c7b 0x2bea771c0ed020d 0x2c40df4f198306 0x3e061ec8f3c9eb3)))) (q (q (q (w 0x15fe2bf85830bb1 0x56c0b083170211 0x3ebe21985d89f3b 0x33aa7d9c0f90715) (w 0x75c3dd4ceb9c5e 0x2b044204fcb8f36 0xc401684dc9fb7 0x73c0e2876c9ff7)) (q (w 0x405e042878c9fff 0x40243d28e990fc5 0x20ee41d88929d33 0x224c43781e70ef9) (w 0x1e740e087daa013 0x72c3c750278f7a 0x40d609c8cf0a067 0x23b675b810f11d9))) (q (q (w 0x11840438d870acd 0x1e940f087809b0f 0x261c5d341e983d2 0x16fc5004eb788c2) (w 0x7340878ea0a073 0x33146638822a077 0x40ce0e29032a07b 0x15d2688c36d1a21)) (q (w 0xf4c4a35041890a 0x1f140e287e2a08b 0x6aa34bc69710e6 0x48c0ad50479366) (w 0x179c6e3504981fa 0x1f7c22f87ea9b8f 0x317609e8c5ca097 0x27060f489c110e5))))) (q (q (q (q (w 0x21ba826c4fd1335 0xb8c6d54fab9f56 0x1e5478c876a9b57 0x38ba827c1d703b6) (w 0x1e3c39485eb15f6 0x1eca2f5c1a5209e 0x33aa717c79103ae 0x17ac09c81bd013a)) (q (w 0x40cc71745eb99fe 0x71443f4e2fa04e 0x2d9c31450278f9e 0xafc47b45c58b8a) (w 0x30fa314c90f08c6 0x8bc63648f7825a 0x31b60b8896a96cf 0x2eaa819cee90f29))) (q (q (w 0x21143d081e51862 0x30c6449886f1136 0x2e9a827c2b11ab1 0xac47585051839e) (w 0x232c10c88509d63 0x279e4f383eaa0a7 0x415615e8fbd0539 0x28524d9c9b31e91)) (q (w 0x1b8a82bc0850592 0x1de47198463010e 0x43c4d9505990f6 0x1ecc0ed876ea0b7) (w 0x413e827839aa0bb 0x22d27d5cfab1125 0x1fb282fc7cb03be 0x1f5a830c8b703a6)))) (q (q (q (w 0x37ba831c84903a6 0x276c7c54def85ca 0x419e24580daa0cb 0x41a62fe85bf0c41) (w 0x41ae4378a150fbd 0xaa27ffcfff20b9 0xc9415880810422 0x1b0c376839b035e)) (q (w 0xb4157505d8df6 0x41b6180832f03ea 0x1f5a837c2191435 0x395a6f6ce971bda) (w 0x26e42614e57806e 0x41ce10c8ebca0e3 0x375c72c8e390281 0x38dc5108e43066e))) (q (q (w 0x506329835f1c6a 0x1f84423906f114d 0x375e766877e86bf 0x110a71ac085035d) (w 0xc647224bd597aa 0x36d271bcb830b66 0x3ad41cb833f0562 0x11642044db58732)) (q (w 0x114604d84509d9b 0x1862311c6230ae9 0x1cac3a68567084a 0x4f45cd442588ca) (w 0x2e6e04a844288cb 0x3502837c469018d 0x344c2e15075940a 0x18ce319839aa0ef)))))) (q (q (q (q (q (w 0x20c78ecf1d035d 0x129c07086fea0f3 0xa1400a8f76894f 0x31c0d680e300a2) (w 0xc3c04181af018a 0x8411f8cf4802b 0xa7c14e80e300b2 0x1b0c35381af035a)) (q (w 0x127c59e4051861e 0x1bfe2ff8b2e850b 0x38c01080590d39 0x3d240d6829f053a) (w 0x8604a88e9121e 0x159a597c63f1705 0xa4c37f49fd93fa 0x1d9456246ff9742))) (q (q (w 0x9242d84b3d800e 0xe6c02883988b63 0x3840d540518df6 0xa7a070c10d0292) (w 0x1a9c7ba410d9ee6 0x1c9c06c4cf58df6 0x3dd618c86889ee7 0x5360a681051ee5)) (q (w 0x3dce0ad88df01bd 0x68a7bbc0cb0335 0x6640ad507b81aa 0x10cc573507d8ae2) (w 0x3e6604d8f98a0ff 0x1e40ce815501bd 0x12d62aa84b482ab 0x2bb2840c6c3035d)))) (q (q (q (w 0xd4c35e890114fe 0x2bb62f68ae694ff 0x303c26c865507bd 0x27fe22f89fe981f) (w 0x1cbc5138a6d16e1 0x2bb2841c45f0ad2 0x2614753440d881a 0xfc45854aed8d7a)) (q (w 0xafc472508587ee 0x421e0c3852e91cb 0x7d2844c22b0e8d 0x21f2845ce9b015a) (w 0xc040f8508d81f6 0x423e19d83370456 0x1102629c60d18a5 0x4cc3ff50918e26))) (q (q (w 0xef45cd50938272 0x425628787ec9737 0x36a84bcc851015 0x194c64650998056) (w 0x10fc5028b76991b 0x14a4296840502ca 0xdcc1b58e84a137 0x2a1c7848a68a13b)) (q (w 0x427e157801a9e13 0x15ca7edcbc71fb5 0x37d400d50a19b66 0x15c2852c0952147) (w 0x410478d50a78aaa 0x42a63208b0e9e37 0x11f65d0858508f9 0x339420281650fa5))))) (q (q (q (q (w 0x59440150ab8a52 0x36fe2f38dbea15b 0x11f25dec64f1779 0x3f0a23ecb83165e) (w 0xdec37c90af92f6 0x224c80482cf105a 0x11f46e284550efa 0x3a1c2fa86ff05c2)) (q (w 0x2ef42ff8b2f10de 0x16cc19f8b830c82 0x28a440942e18c9e 0x3c00680090be6) (w 0x11b437f8ba11c82 0x2ef42c2864105c2 0x29ea170cb83165e 0x16fc2c08e411d0a))) (q (q (w 0x6b223ec60112b6 0x29a453d45f58106 0x179c312847d0516 0x272c344447d8c02) (w 0x16f423e86410dff 0xb84300858112b6 0x2a042c28f1088fb 0x276c23989ca8b03)) (q (w 0x3fc223ec47d0b02 0x9b453d45818ca6 0x16047438a6910b6 0x225c6df4813a072) (w 0xb8423e88129453 0xa6c85786e09027 0x4024139882d1d12 0x1154393885b1126)))) (q (q (q (w 0x371c6958c5f0562 0x28a413183b30b7a 0x17f42f3889714f6 0xb8423e881314d2) (w 0x1f7c76985ea85c3 0xe6c089810f1122 0x243c4c286f3064a 0x3a2415e829b0dba)) (q (w 0x216c1318273105a 0x3b2461287a1108a 0x11f642d8dc9067e 0x3c45598f4f0f41) (w 0x159c5868ce701d6 0x14944498fab070a 0x25ec34585350a7e 0x3a2415e829b0dc2))) (q (q (w 0x20d41318273105a 0x298432885db0bb2 0x280423e867f0d22 0x21bc32e8e870b82) (w 0x300c6e482e11136 0x216c3438c4f112e 0x31ec77685de88fb 0x11f642d847d04da)) (q (w 0x2c0c33e8d811d0d 0x272c29285e10d22 0x204e2f788970d06 0x339c74386770775) (w 0x204c3448c850c7e 0x225c1c3838319ae 0x26b233bc5ef189e 0x216a409c10f0396)))))))) (q (q (q (q (q (q (q (w 0x25ba33bc47d0cee 0x26b6344863f1062 0x1d341cd86ef0c2d 0x2c4419646ef8de6) (w 0xa6c74486530b02 0x14fc7d586ef121e 0xaf44d686830a96 0x17442e58273105a)) (q (w 0x11f42f1867704c6 0x226c44b886f10b6 0x19f223eca6905c2 0x1bfa33bc6411b02) (w 0x193c32086790b72 0x1bcc79888908ddf 0xcfc078893d163a 0x19fc42282f719ce))) (q (q (w 0x16e441d900f0712 0x14fc29285210fbe 0x2b9c3438d951396 0x21bc2f7826d18f6) (w 0x193c170889b112e 0x11f442d8c53105a 0x30c427488929077 0x26b63d085350a7e)) (q (w 0x26b434585cf1849 0xeea4d6c85b1122 0x26b41e88a29989e 0x19fc31f824f0b3a) (w 0x2e345bf8b011622 0x1bbc41d8e870b76 0x193c629882d0c0a 0x11f644b82e108fa)))) (q (q (q (w 0x1a8a2ddc1cb11d9 0xc43a346ef857a 0x20ee793886e905b 0x225e2768111097d) (w 0x2c7a476c2c90c31 0x104c29949ad8396 0x8fc03789329607 0x31430c830f071e)) (q (w 0x1d3449e8399053e 0x1da437d86a70d66 0x1892037c1db0e36 0x3562588c47b0c02) (w 0x2c7e2fe827305b2 0x2cbe32b864f138d 0x2e0e3f08dd70359 0x33542c98c051015))) (q (q (w 0x164e1398eeb054e 0x7544388cc70f45 0x325c6fe4b8d83b6 0x27844ba4ba192ea) (w 0x25d2602cd371dd2 0x30c64f08d371e32 0x27406c4dbf8fc2 0x5fc14a83ff12ea)) (q (w 0xe146ce88df1336 0x22b43438f1b0d12 0xe8418c8311114a 0x5c47bb417f90ba) (w 0xc5c1d1817f1922 0x22b20bfc85d0742 0x7043e188a5096a 0x1e8c1d1817f0fc2))))) (q (q (q (q (w 0x29020bfc3a106ce 0x7343e187e102e2 0x1e8c0bf88a103b2 0x5fe42e83a106ce) (w 0x5fc40582e30745 0x36fc3d1417f9996 0x21c442e81d7038a 0x38e44ba44b582fe)) (q (w 0x324457d8d3b013a 0x36fe25a87c310ba 0x21c46df8ef50fc1 0x1f0c42e817d02fe) (w 0x6d4767417f896a 0x7743e181d10fc2 0x5fc4508ff50efe 0x38946aa885c836b))) (q (q (w 0x6d44ba806300ca 0x7443f089df198e 0x79c43881dd0f86 0x5fc4508ff50efe) (w 0x12d60b8885c836b 0x6d46dfc1250372 0x3fd40e887c30fc2 0x5fc3bf88a103ba)) (q (w 0x10d45a083a0836b 0x22945998ec50ae6 0x15c25a0c18f036a 0x21c45a08dc58a82) (w 0x1dfc6df87e1039e 0x21725a0c1b502fe 0x1f8409281b9030e 0x1dfc5a087c30386)))) (q (q (q (w 0x3acc6484b4182fe 0xb0c1774c9182e2 0x1f84648885c8587 0x1e8c0ea87c30392) (w 0x2d060bf877f1682 0x1f840b88d9f0371 0x3ed40ea81c90f86 0x22941b883690f46)) (q (w 0xb0c42e817f0efe 0x32461d183a104aa 0x27844ba81831aa9 0x35526cfc85d1682) (w 0x325c1c08f0101d6 0x367c3f081c30f86 0x22941bc880b1f6a 0x21745a0817f0efe))) (q (q (w 0xe8c1d082550586 0x4040a14c919922 0x72464b87e10372 0xd9c5c687a30f86) (w 0x5fc3bf83a11922 0x406161885d1682 0x50e4c08bf71721 0x371476281511035)) (q (w 0x325c4f081b912ea 0x73c3d187c30fc2 0x217443881e103b6 0x1dfc0da8b410202) (w 0x429c456410182fe 0x21740b88c0882ff 0x2ccc7628573086a 0x5fe0c788a502fe)))))) (q (q (q (q (q (w 0x25d402f81510335 0x6ec4f081b9024a 0x381c6aa41b590ba 0xdec063833f0076) (w 0xee15d86fb0d66 0x1cd240dc535210d 0x40443885670076 0x2d066638d548077)) (q (w 0x11840da881b0076 0x2ac03280671122 0x1dfc092808112ea 0x301471281b90376) (w 0x5b4417885d13c2 0xee25a817f1142 0x5b6021812b12f1 0xe820bfc17d10b9))) (q (q (w 0x30dc06f41b586da 0xc641ba44b59152 0xb40ad481b8cea 0xfc06f80dd032e) (w 0x23f647e81ac92f3 0x3e8a5c6c8a51de5 0xa041c84c09819a 0x23a43798397061a)) (q (w 0x42c0d78b25142a 0x228c0b1815b067e 0x63c42381011012 0x1f840da88710476) (w 0x14d47284c918102 0x20bc39388a91eca 0xcfc12a80df1122 0x1c404d809900ce)))) (q (q (q (w 0x22940a281fd02c2 0x21740da88710202 0x11c64880fd020a 0x3d1204ccb8d1142) (w 0x3e1204dc0df0806 0x23a47a481ad022a 0xaf44a5890f053a 0x26c22a87271152)) (q (w 0xdcc12a825d1156 0xc4417889102c2 0x4c04f80a1005a 0x202464881050132) (w 0x211c08088a51106 0x11c5c688a1031e 0x2043f081b510e2 0x129401087068133))) (q (q (w 0x271c1cd86650de6 0x30dc0aa8c711156 0x117c22b85351152 0x15a42b2845508b6) (w 0x228c02887350ec6 0x40445288831012 0x21c41028b8d1142 0x26e270817f036a)) (q (w 0x145a0aac5fd0c4d 0x9741fe8159020a 0x55c604815488b7 0x556023845b04c2) (w 0x22a40aa83732005 0x224404d82b1057a 0x284016802f105e 0x11c5c688a5013e))))) (q (q (q (q (w 0x2040bf81b510e2 0x1e424080de82ab 0x17c30180c08903 0x12966e980df0c4e) (w 0x252e60481050e4d 0x199c08590810ec5 0x252c25285a108b6 0x120463888ab138e)) (q (w 0x11c5c68101114a 0x1384040817f036a 0x116e3f0809902aa 0x199c1cd86130ad1) (w 0x23a448086f30e56 0x9cc66a44818d7a 0x159429a8ccc894b 0x20bc15e80510e6a))) (q (q (w 0x199c2d188a7094a 0x40444188091146 0x159429a819e894b 0x271c252876112f6) (w 0x7f463880fd1156 0x404452805f00f2 0x6d44388b8d1142 0x1384040817f10ba)) (q (w 0x22a43f0809902aa 0x237c0d0445b88b6 0x11c452845b01be 0x67222dc09902fe) (w 0x14d40fe84a581fa 0x1cd444885651f32 0x34441780510136 0x116c15882d30196)))) (q (q (q (w 0x20404c84e102aa 0x40444188091146 0x21c40238b8d1142 0x2663f0817f036a) (w 0x229c76f8f8703f9 0x31c445589c7174a 0x364448807100f2 0x159422a845f0a6a)) (q (w 0x228408088a50ad2 0x6d44388047171a 0xb4c417809910ba 0x271c23788908137) (w 0x1bec028893d012a 0x2024451809b0e6a 0x11c08088a51106 0x2643f081b510e2))) (q (q (w 0x26e169882f0562 0x3f40aacd5310b9 0x95404d845b82c6 0x26e0bf8047040a) (w 0x40449e833f08b5 0x53c130445b90e2 0xfe41f782230072 0x41407e83bb03fa)) (q (w 0x22ac621891684c3 0x56c19f83730216 0x116c00d826102c6 0x8144238101114a) (w 0x246439a86ed0df6 0x9860da887108aa 0xfdc1dd8105033d 0x1c403c826111be))))))) (q (q (q (q (q (q (w 0x229404d80dd01ae 0x5fc0238b8d1142 0x67a04dc0990fc2 0x2bca130c8a511be) (w 0x42c7a4801b0c06 0x9840b1815b049e 0x41444887350d86 0x1154393847b1232)) (q (w 0x26c4548c3701ba 0x2e344508101114a 0x6d44388047040a 0x2643f0817f10ba) (w 0x14c18687f28137 0x6bc1918325003a 0x2d7c39a86c30dda 0xa040cf85350ace))) (q (q (w 0x5aa127c39b072e 0xc9400e805301ca 0x26a40d781ab0646 0x115412786f311d2) (w 0xcfc12a810b01ba 0x2024451816302b6 0x63c42381011106 0x11c11d8b8d1142)) (q (w 0x1f840bf81b510e2 0x26604d84e10132 0x3f40bf820502a9 0x217201dc03b0132) (w 0x3d9204cc17f1926 0x3dec4ba409b867e 0x217403b819b01fa 0xd5406e40e582fe)))) (q (q (q (w 0x14d427088df0aca 0x66c0388ba082ab 0xec0bf880b0206 0x202a072c0e510ba) (w 0x5fc0cd80771482 0x552127c85d0076 0x381c1d08871138e 0x1dc4058e0d049e)) (q (w 0x22940cf819b0872 0x5fc01d88a10202 0x93e072803f171a 0x24c44548ea11121) (w 0x68406c814d0a6a 0x414081880b00ee 0x404452810b049e 0xec60287e11142))) (q (q (w 0x2640bf882f10ba 0x536072803f171a 0x22a4448809b10e1 0x1c9c49882dd02c2) (w 0x36406b853511be 0x40c40580770342 0x26e08088a5020a 0x202c1b3815510e1)) (q (w 0x5640ad8077067e 0x53404d819f0336 0x40445280e5007e 0x5fc417803b1142) (w 0xe4204ccb8d0132 0xe5c1928281047a 0x383443889c70736 0x32440583a30612))))) (q (q (q (q (w 0x66c21c80770196 0x3f44c286f3033e 0x325c0a286bd11d2 0x228c085802d035e) (w 0x63c42381011012 0x217401d8c050fc2 0xe4204dc0990102 0xe5c3338281048a)) (q (w 0x1cb437d89010736 0x22ac43885650e6a 0x38341b384e1067e 0x202c0ad81590612) (w 0x14d421c80770192 0x2024451819f0336 0x2e34450818f0202 0x26e04d80990076))) (q (q (w 0x32622a845f0969 0xaf406f87271151 0x159c39a80510562 0x28441788910192) (w 0x2024451803f013e 0x20408088a51106 0x25d40328d548193 0x14d466588710192)) (q (w 0x40c40580770342 0x5fc04d810501fa 0xec60287e10132 0xee42e8b8d1142) (w 0x356204cc4b90211 0x2f8204dc2670596 0x32615e893d012a 0x2bba072c2bd1025)))) (q (q (q (w 0x22b2084c6a70dda 0x6ea0a6c5e30d16 0x556040885d030e 0x181c0bfc4131939) (w 0x1bcc487829b04c6 0x8642c38101127a 0x8f615e80951122 0x24c454684af07c1)) (q (w 0x374479e8c7111c2 0x229438586070826 0x3943d18587115a 0x21c411e89c70432) (w 0x22446eb8081108e 0x20bc0aa87e1012a 0x93e17d832682ab 0x3bf20aac3a102a9))) (q (q (w 0x1f841af81ad02d2 0x211c08088831012 0x1f0c1c786991862 0x1b843d186a50076) (w 0x27dc1a383450682 0x21c415e8bf5053e 0x40440488a310ba 0x20bc42382190b0e)) (q (w 0xa060aa83a104c3 0x2fd201ec3ed0079 0xb141c781fb0682 0x2024451887113ee) (w 0xa7c48786f30202 0x5a434d83a1057e 0x2e0c07188831012 0x86414f86e10d4a)))))) (q (q (q (q (q (w 0xafc0aa835f0232 0x161c41782810efe 0xb163f088470202 0x115423485531141) (w 0x2fd44fb89c7002a 0xb143e183a110e2 0x220c40488a30fc2 0x1a9435888a50202)) (q (w 0x1dfc15f829f0dc2 0x20bc42382190502 0x42c5f9401582aa 0xfb42518b1a858b) (w 0x18642b380c50496 0x10948378b050dc6 0x1b844bd86b108d2 0xafc14f890f0e9a))) (q (q (w 0x109c14489328497 0x1d3440488a30c32 0x91c10c829f121e 0x1b8435880c7018a) (w 0x40410c82bf053e 0x2eac1d08870848f 0x229408089990f46 0x91c2318891115a)) (q (w 0xc9c185824b1142 0x1bcc00a82c5064a 0xa7c36e890f130a 0x554140877f057e) (w 0x2024451885d0432 0x20bc42381011106 0x5560c389a0802b 0x2282123caf110b9)))) (q (q (q (w 0x40429a853f07d6 0x37b41a38a148497 0x1f8442381010f46 0xa2607c83028503) (w 0x31544e386db1279 0xaf412387e10202 0x217441783a110e2 0x3b6a162c015114e)) (q (w 0xc2e79e841307b2 0x20404a889119e6 0x91c3f0882f058a 0xb1600a88a710ba) (w 0x224420989311981 0x18142a189cb0496 0x2242186c8a50e6a 0x24f404a8b2f1022))) (q (q (w 0xb1418686fb00a2 0x220c40488a3115a 0x1f8400a88a70202 0xe8443882bd048e) (w 0x11a42b34015905e 0xd5629f88ac858b 0x1dfc29a82c51142 0x546eb80510e6a)) (q (w 0x220c12387e11146 0x40443882bd1012 0x370a1afc3a1105e 0x2d64599856f08aa) (w 0x1d5c14088a5115a 0x228c00a8dd700a2 0x202444182470fc2 0x20bc0808871057a))))) (q (q (q (q (w 0x18621f0c35f0742 0xf844508469029a 0x375c028875706be 0x21c415e80150efe) (w 0x228c12387e10742 0x20bc08088831012 0x3f8c00b906e802b 0x5364cc8890802f)) (q (w 0x31a1afc8a508c6 0x22841af861b007a 0x84c77e86ab002e 0x2fd402c8119021e) (w 0x2e0c75f88e50502 0x220c40487e11bae 0x243c47482bd108e 0x1bdc3578a270de6))) (q (q (w 0xcfc49e86f912f6 0x1dfc080882f002a 0x5c4528154802f 0x11a4319401790ba) (w 0xaf43bf80171142 0x4044178015067e 0x2540a68dec802f 0x211c10c8261064a)) (q (w 0x1bcc4d48393114a 0x20bc00a833f127a 0x91c3f080170202 0x31547828376807b) (w 0x541c988a506aa 0x5362889040818f 0x229a0aacf051336 0xf600b803d018e)))) (q (q (q (w 0x178c2098b711121 0x1bec186868b12de 0xcfc49e86f7144e 0x2284080882f002a) (w 0x31e00b83b3007a 0xe4c423823d04c1 0x8f64178015067e 0x1c442098f671121)) (q (w 0x59402c8e4f0a5e 0x28540d6829d0232 0x23a415e88831012 0x289c3798769121e) (w 0x24f437c897b0dee 0xf644ba42618202 0x2541858890861b 0x272c61d82610102))) (q (q (w 0x211c01d87c3018e 0x5419f882f114a 0xf4450823d114e 0x217400b82470fc2) (w 0x2044528da6807b 0x6ac44881650c16 0xf46f682811e92 0x91c3f0823d114e)) (q (w 0x24f437988e9002e 0xcfc4178101057a 0xa3c6af4017802a 0xf61b389d71cc2) (w 0x32cc18640c786e2 0x2f242098f3d0cb6 0x20404a889119e6 0xe8a11ec82f10ba))))))))) (q (q (q (q (q (q (q (q (w 0x40411e8f1d0562 0x547308263105e 0x37b442e801710e2 0x9b4742423d834a) (w 0x229411e836f06d2 0x5c43880151cc2 0x21c400a80c710ba 0x2902063c85d002e)) (q (w 0xe8c12a8fb5030e 0x1f8400a88a51cc2 0x5c438885d018e 0x18248274015915a) (w 0x382c450401784e6 0x31e08084e10a26 0x8f62f6840f13e9 0x91e5548f091805))) (q (q (w 0x425a130c6771849 0x1d1c155824d1dda 0x9cc5438e6b0c12 0xd542b7428190ba) (w 0x350422088a108aa 0x39ac20282810102 0x91c2f78261150e 0x2294139823d18e2)) (q (w 0x1e8c4e3833f002a 0x1da44388847068e 0x104c735424790ba 0x541398261150e) (w 0x22442068c7110ba 0x1e8c4e388a5048e 0x9cc4388847068e 0x91e456801510ba)))) (q (q (q (w 0x9cc130c2091849 0x3a1411287b48503 0x29c15682ab1e86 0x1dfc22a8c851daa) (w 0x2c142b4860f0a6a 0x31c45088910aca 0x404270851318e2 0x31e42e8015114a)) (q (w 0x8962098abb12dd 0xa0c655874911b1 0xebc1f48b4b0c36 0x894448845f0ad2) (w 0x228c29a85370a72 0xd2408088831012 0x1cac456874d0682 0x21c44238347048e))) (q (q (w 0x29c6e84225938e 0xb1444884550efe 0x228411283eb0ace 0x91c39580150202) (w 0x92c55542258f86 0x92e16484630c32 0x15bc344863f08e1 0x1dfc125889106aa)) (q (w 0x1d34452822502aa 0x91c39588ad018e 0x21c442383470f46 0x25dc4504225938e) (w 0xe641c88287214e 0x63c01d877f0592 0x1d3445680c7044a 0x1e8c12386f30e56))))) (q (q (q (q (w 0x271c1a383450682 0x211c08088091146 0x9cc51b403b90e2 0x5a063c9a90642) (w 0x21c401d81010de6 0x211c063885d002a 0xee01d885d002a 0xe0a063c22f1d35)) (q (w 0x5401d82731dfe 0x178c343403b90ba 0x118c30c88ad044b 0x3a6c35f8891144e) (w 0x18c3f08975035a 0x1dfc2418d6b02ca 0xb5c4058c9319ae 0xa9c04082b105a2))) (q (q (w 0x9cc30487470136 0x84442e80150202 0x3cd417a42478076 0x18c4ba82050412) (w 0x18446498cd7184a 0x9cc1538747048e 0x182401d821110ba 0x120c3434015802a)) (q (w 0x91e1398a7a8077 0x336a125cdbb1abd 0x9143a042838632 0x22a4123885c848b) (w 0xea147c8ad002a 0x164c13988ad0bce 0x2174301828f14d2 0x3092147c0151152)))) (q (q (q (w 0x22a42f3885d0076 0xbac6e342f5802a 0x241a185cc410e4e 0x189431082b10b42) (w 0x190445589c70616 0x21c445281011016 0x1a1c34584b70c72 0xc2e00a88a90bce)) (q (w 0x1a2c6af88df1779 0x16dc4ad82050bce 0x32b4540430d94d2 0xc2c452830c86ab) (w 0x5445485fd051e 0xbd642e82f504da 0xbd44ec824b0741 0x22b400a88a90bce))) (q (q (w 0xbd600a8f6c8497 0x1c9c4508d870efd 0xbd429a85430a7e 0x176420284131122) (w 0x229408088ad0bce 0xa3c41780151152 0xc5471842f58496 0x1a2c6e486870a4a)) (q (w 0x9b42ec82591016 0x29ec2f38f1712b6 0xa3c00a88a9115a 0x92e17a885d0496) (w 0xa3e78b8eb114f5 0x5445485fd0495 0x6bc08c8e4e802b 0x29e4427424b835a)))))) (q (q (q (q (q (w 0x18b425e42f590a6 0x117422c87068617 0xe8412a8fb4861b 0x13a42b4435f8746) (w 0x187c6fc8dde86ef 0xebe3488c550b36 0x6e21f0c53f10a9 0x2bc67c43ed9786)) (q (w 0x15a4357872e881b 0x13f46f84425818a 0x10e632b89c8884f 0x29c466b818b0e11) (w 0xe2a22cc2730456 0x18c53843318662 0x9c40028609055e 0x35c419e427188b2))) (q (q (w 0x2e14177445b8666 0x73c757445d88b2 0x59420287eb1136 0x39ac04080af0166) (w 0x232c3a382731926 0x27cc169878914d2 0x99c73782a688df 0x1964454846f1f52)) (q (w 0x33b48478b4f14d2 0xc0438482fd08b2 0x99e22e887b04e2 0x1bcc474893b174d) (w 0xcfc15382b10736 0x1fac0e780b31136 0x2bcc04f8789015e 0x230413382fd08b2)))) (q (q (q (w 0x21ec13883010e12 0x116c304827308ba 0x41b2133c27308b2 0x9c619782af00c6) (w 0x99c1c183870c12 0x285c5b6426784e6 0x4d409e870888b3 0x21a41a4885688b7)) (q (w 0x3c140a68ac888bb 0x3f44439446f9dde 0x164e32785b2896b 0x335214dc2bd0535) (w 0x205c17045b385aa 0x16de29f886a85c3 0x187e20b82751cd5 0x11cc23689cb06a9))) (q (q (w 0x19de02f807e86ab 0x2cfc0188ca303f9 0x1aae5858dd10826 0x1b6e386804f0811) (w 0x18623a0c4131a0d 0x10a42174749a122 0x1d8629a903a885f 0x152c5cb8f9510bd)) (q (w 0x1e8e43183bb08aa 0x103c5a1857912dd 0x1a223dac691076e 0x1e8c42d87c3995a) (w 0x152c43187b50776 0x1ed43e183ba8f47 0x26b23f9c54b10c6 0x2eb4245480994fe))))) (q (q (q (q (w 0x33242598f8b1017 0x152c43187b50776 0x9644ad48118fe6 0xd4c48b48139e2e) (w 0x215a417c79b1fd6 0x3ef485581d30746 0x216c4318bdd0036 0x20404a909e908f)) (q (w 0x211c158824d0e92 0x1f6420285d110be 0x2a34682856f10ce 0x178c2f3817302ee) (w 0x349c25686450966 0x216c40886890d16 0x1ed41dd87a30fe6 0x218c2a5869118f6))) (q (q (w 0x117c85287488f47 0x2a34494840510b6 0x178c15888630a96 0x1f645e785e710ce) (w 0x67a3dac54b02e6 0x152c3da8a1d095e 0x1ed62a5868b0f46 0x12cc2f3880b0add)) (q (w 0x217c5878c27195a 0x1ed62a583b70f6a 0x1fce431854b18fd 0x88e04f82230551) (w 0x34d40e689790f35 0x1d2c3bb82230036 0x217c5b087d91676 0x5cc20285d10b92)))) (q (q (q (w 0x34145d681651316 0x14b4546885b1016 0x32b431f86450966 0xedc431854b095a) (w 0x1a242f388670bde 0x152c3f987b51f4e 0x3b40af42238f46 0xdcc4b084a101e6)) (q (w 0xecc1d8804b18e2 0x5cc0cf40ed8b82 0x191641788688553 0x1d2e5a4810b02b1) (w 0x138459d812d02bd 0x1d2e022874a8f47 0x1ed6209860716c5 0x1d2c22a845f10b6))) (q (q (w 0x5944c580450f46 0x1f642ae81d3033e 0x331c42b474b8552 0x2bfc42f874b0f47) (w 0x3e9c2f388670a96 0xecc325831b0632 0x247c42d474b8446 0x354065810f1ba2)) (q (w 0x3b1c1ce883f0036 0x2382065c1cd05de 0x20406ac4130c0e 0x120422f81ad10b6) (w 0x32c42b83530c8a 0x67c03e81a302ca 0x3fac434854b18f6 0x179c433879b039a))))))) (q (q (q (q (q (q (w 0xaa43ec83190c72 0xecc7d3864b0636 0x1f63a5854b0446 0x217a065c6551e29) (w 0x88c03e82ef95fe 0x152c57f407d8a96 0x261417c83228637 0x6ac2dd86bd0722)) (q (w 0x2dfc4324481821e 0x14342e685c90786 0x165a2ddc85d12de 0x14342e685c90786) (w 0xfc4335885d12de 0x13e47fd45978a06 0x25bc470898b0ca2 0xec420986070a5e))) (q (q (w 0x127c08345cd8766 0x12040b28a1d033e 0xdbc42b86330582 0x63c328867f067e) (w 0x8ec3fc88610a96 0x16ec500883f039a 0x117c2a58c7b1a0a 0x165c3cd85e710ce)) (q (w 0x173442d845f0b82 0x341418d885f10c6 0x152c1d98c7b0c82 0x179c433822300fa) (w 0x2872083c79b1f4e 0x1f640b982a91dc6 0x152c11183b3020e 0x426a083c07d0c82)))) (q (q (q (w 0x1f641e183a11f4a 0x5cc432883f10ba 0x14b45808a011bf6 0x41c0768c7106e6) (w 0x217c2e6885b08be 0x190468285c10636 0x31ec1d8886300fa 0x179c433854b0446)) (q (w 0xd7a03eccc91f4e 0x41e1c383a11482 0x14439a422382e2 0xaa604a82bd07d6) (w 0xc6e1a3810f1429 0xe8a240c5550ae5 0x165e2a68db319fa 0x1824155824d0e8d))) (q (q (w 0x2a1c2ed45bb84e6 0xc441af45cd8d22 0xffc56746458742 0x254a3a5c15902ba) (w 0xe141c1816504c6 0x202e0ba819a8fe7 0x1dca3f9c2bd0fe5 0x1dc2285c50b0a22)) (q (w 0xa6a3b8c62f0c6e 0x2f5a408cbab11ea 0x2a5c37986370e3a 0x3b34751482f9756) (w 0x19042f68e8c908f 0xdea431c36b1b92 0x229615d80831346 0x186a460c60718f9))))) (q (q (q (q (w 0x1d8c75648d98eae 0x41c466148f58e7e 0x103c5734907823a 0x252e14a807f122f) (w 0x25d62978a510a65 0x11624bbcecb113d 0xff473444598ca6 0x194c22c85c30766)) (q (w 0xb3c3ac45c385fa 0xbf41108d6512f3 0x268e3048da89343 0x1f8c4e3c1cb0969) (w 0x408c4e4d0310f4a 0x18fc37f49d79d32 0x194c7a0851893eb 0x1284254867c942f))) (q (q (w 0x2acc30d4a379c8a 0x252c51380d71c66 0x6ac46986bf1792 0x170c10182590fde) (w 0x399408582370c0a 0x4dc51089d7004e 0x372c22c85a10d26 0x28dc296837f02ca)) (q (w 0x285c329830105fa 0xcac7e6812b027a 0x1a1211bc653187a 0x14b42978aa70b92) (w 0xe1c2ea853284b3 0x96612c8e630942 0x146628c86831c29 0x14643458f210d11)))) (q (q (q (w 0x8dc12cc25906fe 0x194c19583010d26 0x22e47e6813d0256 0x8dc12c8692846f) (w 0x4ac19583010ca6 0x6a11bcfcd027a 0xcbc11b82598e8e 0x194c1958fcd1cca)) (q (w 0x1a2c2e48528846f 0x252e195839e8a33 0x5042fb8c550b85 0x3f34095813d026e) (w 0x14620a0c94b0656 0x504587853f154e 0x8dc18086530d26 0x3c7a0a0cfcd027a))) (q (q (w 0x3f9a28ccbf7137a 0x2b8c65383bb1cce 0x41fa2fbcb591442 0x4f45ac44298852) (w 0x1f4a4a5c2371f9a 0x594202886f1a8e 0x234c2968529057a 0x38bc1808a370036)) (q (w 0x15bc22a83bb175a 0x11642e185c115d2 0x1d1c8078bc90bee 0x4ac09e8141065e) (w 0x2b8c17e81371cca 0x194c11b8a211296 0x1f6a4ebcfcd0656 0x275c50bc7eb057a)))))) (q (q (q (q (q (w 0x399419787470036 0x4dc0a086530656 0x17dc469432f9f9a 0x403c3298fcd027a) (w 0x1ec24ebc32b046e 0x1b0c3f788ad1802 0xcbc4eb861b0eae 0x2ba4717856f08aa)) (q (w 0x252c57183bb175a 0x28dc2e185a10b82 0xc0480785f708b2 0x288409e812b05fa) (w 0x5041958653046e 0x194c61e8fcd026e 0x8de719861a8283 0x502195c1832055))) (q (q (w 0xaf443f414193c6 0x350c44d432f91a6 0x3d245028ea288b3 0x17de04a87e88b87) (w 0x22d24a5ca311161 0x2aa23a2cab30e8a 0x1a1c46449d784e6 0x110a464c5850b06)) (q (w 0xf942d84a0588c6 0x13a408984c087cb 0x25cc07781bc9463 0x3bb454d4973816a) (w 0x286c3f14a378706 0x3f2246bc8b511ae 0x50419d4a5188ee 0x29e63298c3c94e3)))) (q (q (q (w 0xc0a482c9051279 0x139c48d4aa99536 0x196409e8ae09577 0x2b3e04a87f29593) (w 0x27d2577cd151279 0x139c2b249f58766 0x2c0604a805095e7 0x29c63298a710669)) (q (w 0x339258dc71d1659 0x1b02596c3b30932 0x148426c46c18ca2 0x2cfe0c3896a965f) (w 0x4ac11383610665 0xeec27c8c5c96db 0xd8c5384b7f8ca6 0x168c7554b83844e))) (q (q (w 0x8ac00d491b9236 0x12cc674892a970b 0x2e9a259c5711f92 0x482495c2c91322) (w 0x160c19641218c02 0x11462288a08865b 0x14461fc85110add 0x1de24c8c93d0035)) (q (w 0x3ffc3de87db0386 0x119632c84649413 0x40b24e3c147138d 0x183c6504b8d800e) (w 0x2d560038b54972f 0x31725b3c60d16cd 0x17f42f44ba18cb2 0x2ef63058dae8bd3))))) (q (q (q (q (w 0x10b24fac3b913e9 0xec4822442d886e 0x2f5e3278e36979f 0x229218dc1cb0635) (w 0xee459648a5839e 0x2cb64ed8c408773 0x2bda512cb431449 0x74475b4af7800e)) (q (w 0x9162bd824497c3 0x1d02138c37f04e1 0x276417047418c0e 0x3b610380ec85c3) (w 0x1142431c20d10c5 0x4a46074451800a 0x2cf632c8b3c9803 0x24aa24bc3ab092d))) (q (q (w 0x3b04574492b88c6 0x8a632b822895d3 0x42aa154c1d30551 0x197407d4c059396) (w 0xed61da8bce81f7 0x415a32ec65514a9 0xd646414a55839e 0x2cf609a8b3c979f)) (q (w 0x33a2495c1cf1255 0xff4114456d8ada 0xff62708e0a8453 0x30261b683670011) (w 0x14e0b580531985 0x6e2607c0950035 0x2f9425f4c2782e6 0x30c6273891297cb)))) (q (q (q (w 0x1f5a61bd075035d 0xacc1224a839506 0x310670587e2848b 0x310e15d808312a5) (w 0xd7a62ec93119c5 0x16442274c7d998e 0x276c4d7459191c2 0x26be80b87ee91c3)) (q (w 0x37d2149c2931c75 0x1a847654c7f8ca6 0xf0c2e146a18786 0x18c0338c8a9907) (w 0x324673d885e80cf 0x325e09e813503fd 0x32767ec901d0f49 0xdd2650ca9b0eb1))) (q (q (w 0xd4c434425d84ba 0x9345bd4cc98f36 0x3336830887c96f7 0x20fa541ca830fd9) (w 0xd24468445d88ba 0x2452671c85110f6 0x3c1c43d491586a6 0x21bc43c887d0f3a)) (q (w 0x248c3f64ce990e6 0x38cc4a949238fd2 0x2d760918b5c99f3 0x1f8a67ec90d2091) (w 0x3f948144d079d76 0x226444d87a1113a 0x1fac04a889a9a2b 0x354e1a68f069a87)))))))) (q (q (q (q (q (q (w 0x12f24bcc2d512f1 0x422c1574d598786 0x176419685e09acb 0x110c39c8a12865b) (w 0x21cc4ac90a08e73 0x61c42b4d6b90ee 0x367e7f0889a9ae3 0x31c426081130f35)) (q (w 0x23744334da989c2 0x2b8c390885f0e2e 0x28944358da9102e 0x101441f8a870d22) (w 0x54209885b0786 0x193c43286530ca2 0x81c1058d049b53 0x237c4b74207841a))) (q (q (w 0x193c3488c9f16de 0x82e1038da90ca2 0x117c49083a110ad 0x2b8c638885f0f36) (w 0x20fc512866f10ce 0xf0c43585d90bce 0x21943298651002a 0x2a1c105885b0c9e)) (q (w 0x82e34882071b52 0x125a337cc4f10d5 0x24c046841f0b4a 0x2e746ac858916e2) (w 0x37d4432801b1d96 0x1fe410584e118aa 0x1c743b4845f10c2 0x215c3978a270e56)))) (q (q (q (w 0x324470540938586 0x2174270855d0126 0xb0c3378c7109f2 0x217c40b8867040e) (w 0x81c435866f15c6 0x44c41790a28127 0x217c433879b1922 0x2b8c40b8c7110ba)) (q (w 0x21ac42b866f09f2 0x24c41f820b040e 0xf0c62a88648417 0x2764433845f1662) (w 0x1f4435441f90d6 0x44c0ec841e80fb 0x13e4638885d0f36 0x24c41f84e1040e))) (q (q (w 0x217c03e87bb0416 0x81c4358c4f15c6 0x327c8428a288127 0x81c435809310b6) (w 0x219c73d8f608127 0xfe41f98b0b10b6 0x36dc2f1885f0a6a 0x42a42d086890dfe)) (q (w 0x8c33c8dbb06d2 0x190404982071e9a 0x1e8c3cd420b90d6 0x1f43dd81d903be) (w 0x3d84585885a883f 0x16262d083f907e6 0xd742d2c637097d 0x1bb438e832310ba))))) (q (q (q (q (w 0x44c58687350e56 0x1a0419f836b0f36 0x14d42f188670b12 0x1a2437f86871b6e) (w 0x160441f8641040e 0x107c328885d0126 0x3212105c86b0416 0x21ac105885f0b6e)) (q (w 0x15bc1fc8cba8417 0x24c103886b0b6e 0x32ec435435d8cde 0x176a20fc66f040e) (w 0x17bc348866912ae 0x158c1b290008b03 0x1da410c872b107e 0x135c42e8b9d1a8a))) (q (q (w 0x2b9c29a84050a42 0x24c4ab86890cfa 0x162622f886b0bde 0x351400a8c3516d5) (w 0x10144f2883f0432 0x217c2d0886715ce 0x6c2f7885b10ca 0x29a44358d051afa)) (q (w 0x40ec09c87d88cd3 0x325c3cd81ff107e 0x2dac83b8eb9093e 0x35f400d885b10ce) (w 0x1bfe1378a6910d6 0x20404380db0eed 0xb0c69286968f47 0x864395883f0ace)))) (q (q (q (w 0x3b2c35087690422 0x14d437f885d0f46 0x9bc7da828d0d16 0x16042c486730cd2) (w 0x35f42f7845f0036 0x21945858d0510b6 0xfcc20085c114d2 0x217c20f85b907f2)) (q (w 0x81c43585a106ba 0x219c105807d0126 0xd760ef8f64851b 0x6ea20fc1131715) (w 0x1a9c1508f630102 0x10142928b9d0e36 0x215a196c691065a 0x14d403e87bb06ba))) (q (q (w 0xd76435853f10be 0x24c33f833f0746 0xcb22c0c28d10ce 0x20fc42e839f0432) (w 0x2a1c328866d10ca 0x216c2c0864f0ca6 0x81c7da826310ce 0x217c134801b12ae)) (q (w 0x34142f7868b0a7e 0x2efa196c86b0416 0xcb45be8a69150e 0x82c682826f04d2) (w 0x9be1ae868a84d3 0x35f400d885b10ce 0x9a4573841314d2 0x82c68285ef177e)))))) (q (q (q (q (q (w 0x117c20f432d90d6 0x1e6c29a853f10be 0x21741968c810d16 0x216c14688670126) (w 0x17bc1348ae70826 0x20fc435820b1a0a 0x1c5c751432d877a 0x4cc19287d90dd2)) (q (w 0x7fc24f84db0216 0x24c1de832d07a6 0x1014103866f1806 0x2b9c209885b0832) (w 0x6c10c85ef04d2 0x34144358a691afa 0x2efc432883f0416 0x160661a84d6865b))) (q (q (w 0x217c22a85b70add 0xf0c2028b9d087e 0x1b222c4c41310b6 0x1d7c19086698c6a) (w 0x162438d87150dda 0x864196858110ba 0x29a44328d7d0036 0x219c049883f177e)) (q (w 0x9a4573841310b6 0x21ac1058d050bde 0x9bc435432d867e 0xcb41618df50036) (w 0x2b9c209885b10ce 0x82c68285ef04d2 0x173433f833f10d6 0x21ac68285ef04d2)))) (q (q (q (w 0x9a6146820b0126 0x37d442d835d0035 0x9be435868b1792 0x216c22a86070d55) (w 0x6c15e8f550c66 0x1d42196c86b1bea 0x121422a87770592 0xcb6196885f0ade)) (q (w 0xcb21aec07d1f95 0x1a2c34485e30cda 0xeec19f809310ce 0x81c337886b13ea) (w 0xdcc1b7885706ba 0x1a0c137432d84d2 0xa3443380930cf2 0x21ac134836f067e))) (q (q (w 0x1694191426f865a 0x1cd439586ed0e3a 0x217408984e9161a 0x14fc42f826f0ca2) (w 0x215c1ae832d0a6a 0xcfc1b9836f0f36 0x21ac1348a01107e 0x39a137c28d0126)) (q (w 0x107c3cd804b8096 0x104c42d845f0786 0x14fc341885f0bb2 0x39e03e886b0a6a) (w 0x19bc1dd807d0095 0x18fc1058269040e 0x24c146826f0d02 0x28c4177404b90d6))))) (q (w 0xf0c4db804b0f36 0x104c2c4885b0e2a 0x21741dd80e712de 0x2a1c328863f10ca) (w 0x19fc34086910c9e 0x9a4500883f04de 0x81c4358867051a 0x12e105866f0126))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,14362787926),(11,11806758476516061282336),(13,1425454),(15,827042477460455760500823244872),(16,8377647825138995449960361045000223),(17,9335174032858675609781),(29,1139540460647653546),(30,76473708544983400074100889),(37,16712073402),(38,1049431081818857606),(40,71946493676246668789299004826024402958),(41,389297484450782980684600217586529690861574),(42,11143175519600959127590),(43,56831271399654718405759182972645556255),(48,9150666050926625734753),(51,1026935627428520075),(54,9335137993064527020204),(55,455997149047937053395895111328681188007950),(57,779209057533853835),(62,1523869),(73,16711884986),(76,995394484165582994),(77,1071962826737049773),(94,927837191354318991),(95,1040450275608510671),(99,1040445325121503367),(100,279798327561762288056119066655),(101,1040450275608486038),(103,114910240563337),(106,13893181582),(112,708186330525489717430808944659),(114,34154552728566677006180377),(118,1121512319182250137),(123,96768768483467),(125,1035928528602734689),(127,64383048328715367900954771),(128,14362001441),(131,125357279109274),(132,1072112596985051201050039861270),(134,747790139418459887994419929102),(144,8892357580805170086086),(152,824252750724522122),(160,1121499123834839191),(161,1085492869622636697),(166,123708548259985),(170,1139536065151049873),(181,19948530528354027813552134),(182,824251650810216583),(191,130857320439978),(204,121508115734677),(212,299598114081900267279946555406),(218,12953395353),(244,1008889889078911009),(248,91819019944070),(249,94018043199622),(250,98416089710726),(251,124804368777350),(253,14905419600110310195234),(254,92918531571846),(255,95117554827398),(256,99515601338502),(259,1876154),(261,16711631029),(263,1139547057717338269),(266,2089335797133173826439968242941962),(269,1080966174814380079),(270,130857051201611),(271,10847144912192706764806),(272,1085468127255675049),(273,1026926830463213725),(274,16980541549),(276,5030631863352923613366808732680338),(281,819750800968704134),(282,1035927981531660455),(283,911196411547415064856433917999),(284,1035927981128999046),(286,139101979762863),(288,1139543212379611305),(290,2271889873847502041422045460684834),(291,1139543212044017839),(293,8296213649545309759541139105619982),(295,1396146123604934675),(297,477896845173195353846318374943),(299,6789199049178161004692),(300,102815478431790),(302,9150634504838647824564),(304,102816552427690),(306,163830185680906),(307,1080966727188471920),(309,8412557571358463312011),(312,71937986173611153112129687),(316,837765199746654367),(318,24846642993039092099235815724867576661325478240270),(320,102816552444077),(321,136355885244601),(322,1040449725315334291),(324,116010692018355),(327,91283234518897568692690982),(328,62871669594184056575180936),(329,139103321858221),(330,130302598029450),(332,130845172359183),(333,11142342363015744405542),(340,18777373921610477701906416211834716191),(347,122105197422654854925770786),(353,1581239),(354,12987016787981905428497),(368,9335174030110702010446),(374,8855301948225745174700),(376,1080969475564880016),(377,6789194545579405934697),(378,931005871429744064899861381174),(385,100067639189650),(386,113810125013131),(387,102266796662930),(389,1540295399897227334),(390,123314603015258981840576578),(397,2398324453952106733582),(405,117660294832267),(407,1135039060378001455),(408,9113533846159560597658),(412,7637740263871517638790),(417,123617129618052973334986786),(421,932347937874485393),(426,1139543212178415823),(429,711654513233231905),(431,125357279051947),(443,12986944724889504055321),(444,1116998822675251352),(445,11806208971939372072977),(446,6899906538516784431238),(456,30225396227354094496661532),(471,5010327168712132879461378170339470),(474,1108003719323263111),(476,139102651064474),(482,121509659500722),(483,16711688345),(484,12027736550504451858438),(494,1135044011805515977),(496,123709890674742),(498,297137347494756763937762803746),(501,12987016787981905813536),(502,6715331001492758904886),(510,12987485171139580911648),(516,181424519471114),(517,123709421117645),(518,118209245339783),(520,120960037904523),(530,240186966941090537341242687500),(531,1139534415548588247),(532,14027432106),(533,1026942225639629000),(534,15906554061),(535,923349533773119624),(540,1040432131183337622),(550,8154411254464099434638),(552,71938761044959085263569035),(556,8855365002462174257199),(557,8855405529915917942896),(558,1116998273187889209),(562,972895730905047175),(566,1085492868750647503),(567,1026944423991386257),(568,1026944424327389391),(574,9335174016365330169934),(575,74357350635025433485295761),(576,139103322112157),(577,134702725243050),(582,596759038729692485308101558416),(587,247614305056154502556540813318),(594,8117274542246364078220),(595,16617236399593237087901235419493253126),(597,139104060268699),(601,1139545411201802460),(602,8265006119717513207839),(618,9113587888804125139090),(634,130855441146029),(636,1121521666105204940),(639,1121521666642092234),(644,1040455773166624934),(645,1139536065151574169),(646,3579060207452397232153),(647,9335174030106943537182),(648,1049462423001047193),(652,9187505493130878361745),(653,1117015867454570648),(654,819754099772031030),(661,1013425378637856907),(664,139104865443997),(674,125359158263965),(679,8412728726288996737169),(681,1121521666642018461),(685,139104396001435),(687,100615985512595),(688,9150427318912206028920),(693,9335169526510940274862),(694,9335079445721696100561),(700,16577749207),(703,15973785802),(712,71939831050698651388690574),(713,1121528813870317752),(714,1112498521582665895),(715,5132043909859803348068067978887340),(716,5030646720749273539746773452537990),(723,2454431560583041301546289728946210),(724,1026934527917342874),(726,106115422691473),(727,931039717331005828323848421448),(728,297137347494716231541116469282),(729,1085494515534741673),(731,15101305018),(733,102816082632846),(737,23879015370789649801011222),(738,74962293209714411527741616),(739,1117024664621220008),(742,136905775481002),(754,4021809089018348453932),(756,16174915754),(757,64986662602727998372716577),(760,112713499369645),(762,10551749296938616569873),(763,8486213898727913283599),(765,1135039063399170220),(783,124258706907275),(785,8892402623949208944816),(788,11179235872605787774993),(802,125357279043755),(803,138555110105305),(804,864776900026572833),(805,136355885252788),(806,138554908508340),(814,8523368657784717525126),(815,111225640025567413313937456),(820,108202661276645097285771311),(823,1679546),(824,626472924403076050965243756749),(827,918828892453724301),(829,1121528812259319953),(842,14351864145614343323654),(843,1008911880251736097),(844,14315123789751604543522),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(849,34155991687204313848217632),(850,3514655),(851,3547439),(852,1860017436120989718),(854,13577348635934797389872),(855,3481873),(856,3514641),(857,3547409),(858,3514649),(859,3547417),(860,14206428078128464511811598),(861,34155991763780352463994912),(864,1121530462063755417),(865,3547423),(866,34155991763778151360233489),(867,14647165183078376472610),(869,3187015),(870,3186983),(871,71937986182620551390273670),(872,3186987),(874,14647165200672710262850),(877,213864340357195),(879,3481903),(881,34155991687194967395319822),(882,1589801458478759958),(883,299601136580997818180438376462),(886,3547447),(887,34155991687204313848209440),(888,80273610948675),(893,3547457),(894,14942313105852063088706),(896,9003092096140745236684),(897,711649014735487006),(898,1035908187906162790),(899,15052993570294320398402),(900,1080944184179867760),(901,113813211979918),(902,3187019),(905,3023183),(907,3481935),(908,3514703),(910,3383639),(911,58035339139943329654644769),(913,3514711),(915,1085492868750647441),(916,702641815480746012),(920,3023201),(921,1116972981198831736),(923,3023207),(924,299615645461855750389538013198),(925,31435871654542306642878486),(928,125359493865611),(930,1080987069696835665),(931,102816082608270),(932,34156139261164601313984526),(933,68916926097749931902288020),(937,1135043460975173737),(940,1026919683100868776),(942,1896081971361808440),(943,3449191),(944,547203653097566359689537773593),(946,9076834028190153687187),(947,1445717610041311280),(948,3383631),(952,544983387359043609),(953,1139536065151533256),(962,8855504605810728960144),(970,684627416971264024),(971,9335169523761758765236),(986,13960339591),(987,16926990841650492131713038),(993,139102986608847),(998,9150404801458388541468),(1001,24181431311140196295327758),(1002,8892357587952868196564),(1016,114363102503110),(1017,463043376060961994285355622414),(1019,819735405792378934),(1021,102264380407942),(1023,864771402066083904),(1025,23879015370781403396653070),(1027,927821796849270862),(1028,626464155262985138445066911769),(1029,842259451914379404),(1031,1008886590141939808),(1032,279794095952418220234122723353),(1033,139104395853993),(1035,1139543212178481356),(1037,9039881982802352586920),(1039,1022417731398590602),(1041,138550546104488),(1043,1117015867454570701),(1046,896319141929336967),(1048,16712057047),(1049,716156463526002742),(1050,139102583742621),(1051,16443252917),(1052,34155991763778153507848224),(1053,9150512907648506642489),(1054,1008893188419747873),(1059,6775141882200729405055887107940362),(1073,1139547610493132953),(1099,12618117929806504124441),(1106,2398328957002448101393),(1118,61056435924611024069853206),(1120,9335079446271116304584),(1124,229),(1131,326708294157513406181957256344753058005006),(1132,1945617168411000880),(1133,864786795631353905),(1134,12322934001327489499206),(1135,125359158403281),(1136,1139513522142937256),(1137,911181903773496907051444265040),(1138,11142342353119804121105),(1139,3383655),(1140,3383583),(1141,2629919),(1142,13577312604387119996945),(1143,16174817453),(1144,9150621011627119288416),(1145,9150621011629736509529),(1146,15938531872421481742374),(1147,1040450275608043655),(1148,12987052816778589241376),(1149,58035339135439730027274273),(1150,19647110820264355939172366),(1151,11179569179656989171726),(1152,3449209),(1153,1445722007819452472),(1154,299616552525263421529146122272),(1155,26297162157928485549760526),(1156,36574286196933771584536624),(1157,9150593986187708997784),(1158,1026940026482163865),(1159,3383599),(1160,26599578134303431016497166),(1161,36574286124867380446691360),(1162,299615645461932312132623532057),(1163,15839371434),(1164,12986944725439260139551),(1165,113652235457529602693070886),(1166,2892063),(1167,279803768576604364068803043350),(1169,41210936217137444710276021427191939102),(1170,8855148803293056737310),(1171,3481959),(1172,14765670607),(1173,34156139256653302219358225),(1174,71939498959765728715653262),(1175,1508768004556062768),(1176,1026937277300465809),(1177,32946918275615548856664098),(1178,11142297321521979711530),(1179,11142675620042320863246),(1180,3023151),(1181,12550750235),(1182,11806425149669892284448),(1183,5350195369497797992497),(1184,12953518129),(1185,113810125037703),(1186,12987016787981636935697),(1187,74357350589983389159465095),(1188,1008911880251637793),(1189,1031447472856350753),(1190,968374535870169230),(1191,1585388571379499040),(1192,1108003719860527254),(1193,14508844018487257410519054),(1194,10551974489564368805902),(1196,121508920557632),(1197,139104396050640),(1198,8523422700980246069390),(1199,125359426863258),(1200,1121523864993988761),(1201,1139543212849643722),(1202,19647258394216945615552526),(1203,1139516821147582617),(1204,15973802199),(1205,118208171557017),(1206,118208171548814),(1207,120960642089162),(1208,716157013415608374),(1209,113811198828691),(1210,9298167931629888307354),(1211,100954604024632839628259342),(1212,8892357563211104788655),(1213,3514721),(1214,2892097),(1215,132504104665257),(1216,132506252288153),(1217,2744623),(1218,3449143),(1219,1292586425543950368),(1220,7637726759670443630735),(1221,10537361542),(1222,138548264124550),(1223,837756952402681990),(1224,11806699895636045004832),(1225,1026944424931369167),(1226,1139536065151566031),(1227,1040449725382910154),(1228,1139536065151492249),(1229,1139536065151606984),(1230,139102986444973),(1231,76472970774313388866068634),(1232,596756014607177867081553363110),(1233,124258371461295),(1234,71635164107590728847581198),(1235,8301989711202151415872),(1236,3383607),(1237,240186664156269352916145717279),(1238,10551929459065653248025),(1239,1134993977180282895),(1240,1292563332980850710),(1241,195611453197918226425913270294),(1242,16980418780),(1243,3449175),(1244,2810143),(1245,26599578080272879938953242),(1246,123708816728209),(1247,2547999),(1248,1008911879848984609),(1249,1950085030084919310),(1250,12953444525),(1251,1008911871862104089),(1252,1008911880251703329),(1253,139103523545288),(1254,2892119),(1255,9150593972441799458873),(1256,113812004135051),(1257,1135013221050490926),(1258,14315123807345938333762),(1259,129757540212911),(1260,139104932995265),(1261,2072805),(1262,96217939001483),(1263,87421711753363),(1264,102815008759955),(1265,1532043),(1267,11179235868758369755168),(1268,29319845722916825407553568),(1269,102815008735374),(1270,1108004270018576531),(1271,7084265876919165763648),(1272,7932924192900087103622),(1273,1112491924110303398),(1274,16980582613),(1275,19647258394225192422604814),(1276,14429708435),(1277,12282224787),(1278,1508759207657734176),(1279,34155733468823776454246414),(1280,1121523865061089449),(1281,1121523865061351608),(1282,12322933991431280402446),(1283,510087517066008461280727531546),(1284,864778000343892001),(1285,26599578080260235488075790),(1286,16980386008),(1287,1044962120432017583),(1288,1040432130981970062),(1289,13208413754460270542886),(1290,19647110820264355939139598),(1291,8855301933373747224606),(1292,923324245609709708),(1293,14508844000472858901004302),(1294,139102315061402),(1295,74962293218737005958398120),(1296,136905708314808),(1297,9076640358562769608851),(1298,130857052061901),(1299,3481969),(1301,1135039063399211180),(1302,1071970520297775175),(1303,1040445877024571527),(1305,972895731307823254),(1306,1026938926702100680),(1307,1139522318705795242),(1308,8781618566818641854599),(1309,65289669010057027776749704),(1310,117661301694603),(1311,74357719601440901026996359),(1312,102816753819802),(1313,16624574905800796888285198),(1314,9150666047630171045977),(1315,130855441088621),(1316,13872496542762679066649),(1317,135797739929686),(1318,19647258394225192691040270),(1319,10671595662),(1320,139104395993295),(1321,1116976274834137143),(1322,34155069282441684479819793),(1323,120960373448863),(1324,972895731106103367),(1325,36574286156395326617550880),(1326,9298271527616330195098),(1327,13872496542762075086873),(1328,1112502365711941710),(1329,1139543212849643727),(1330,87421509361679),(1331,13208332681418425950255),(1332,1884387),(1333,113810125013127),(1334,139104597278829),(1335,130857051578507),(1336,1121499123901980838),(1337,130857051201579),(1338,130855776862350),(1339,130857051480203),(1340,16712081591),(1341,139104396001450),(1342,139096073543773),(1343,86749762600709384632279065),(1344,139104597450972),(1345,9150449851754554531870),(1346,10671497355),(1347,16712130787),(1348,16577749175),(1349,16712057015),(1350,1139536064144818376),(1351,118211057238163),(1352,118211057508499),(1353,64987400666154528100458639),(1354,136355885293748),(1355,279794095952431733781381193750),(1356,68916704763853643288092819),(1357,139102986346675),(1358,120960373448851),(1359,626472319460447309444549263502),(1360,136355885252787),(1361,626472319460447307794946252942),(1362,1112507319017750679),(1363,134704537428114),(1364,1139531664219070610),(1365,16980344941),(1366,1085497268072161425),(1367,932356186829086879),(1368,102816283967647),(1369,1080977169931051089),(1370,1855617744771940408),(1371,139104395952333),(1372,87421241376814),(1373,113643491678320666228826199),(1374,1080959577744744497),(1375,1080943079768596527),(1376,1116998270905163831),(1377,74357424376962983069401231),(1378,74357424376962983069401222),(1379,1040449725315760270),(1380,968391031766048903),(1381,74357535102466720739754139),(1382,1108003719927357575),(1383,463043376061025054576750100511),(1384,87421241942158),(1385,8855301946026721869968),(1386,74660061754821750357098696),(1387,1103507267595632840),(1388,134704738697353),(1389,1026944424662982860),(1390,74356022203704008348475417),(1391,15235408055),(1392,9076766475296865173639),(1393,1121521666642092236),(1394,1116998273120706712),(1395,15839346858),(1396,623997044508981743849622405320),(1397,125359426871496),(1398,10588822942266880737311),(1399,279794095989347741577211330592),(1400,1532063),(1401,12987052816778924843040),(1402,74357424232830200660017286),(1403,9076834012796386795667),(1404,9298280544712330510548),(1405,87421510361227),(1406,15101264077),(1407,15101296841),(1408,71946493708433412669367604883407241247),(1409,14094557338),(1410,12987016787981636993041),(1411,29319698112943136233275424),(1412,16980222106),(1413,13960339654),(1414,12986944727638752886809),(1415,16980541665),(1416,1085497266461343889),(1417,1108003719927636118),(1418,6715263390866586460175),(1419,6715398548333900587023),(1420,26599578134303431016529942),(1421,1860050973440532502),(1422,8523422700980447428758),(1423,132504104689839),(1424,123709823754385),(1425,9076870067984033980582),(1426,16926990841650492131688462),(1427,12550815903),(1428,34156139337730741036646417),(1429,100615985504398),(1430,16980476104),(1431,8154433776310258548886),(1432,29319698144468883111936022),(1433,1026944424662892697),(1434,1292586425275514912),(1435,29319698112917294823981070),(1436,34156139261156903793066016),(1437,1117015867253014617),(1438,8486470661088258408595),(1439,118210050646169),(1440,58337570698438026057687186),(1441,139104194674893),(1442,1139541562776740045),(1443,1292563883072307222),(1444,29319698112917294823981078),(1445,13577312604388730871887),(1446,12987052816778052313120),(1447,1076461478293586070),(1448,111229957072600614992216139),(1449,1107986124989735047),(1450,1035946125621125267),(1451,6789090952341408063623),(1452,15101247693),(1453,299615645646426784365235789894),(1454,7932928700348475007112),(1455,29319845686869884500394006),(1456,1108004270019068039),(1457,1071971074416656519),(1458,8486367051903113371681),(1459,1040428282691068039),(1460,34156139369260888311283782),(1462,824256599686324359),(1464,111225344855148633803726895),(1465,1121520017039089872),(1466,100949475365906288218857486),(1467,10551929453568162258970),(1468,13208413754460270772294),(1469,1107986125526737046),(1470,1017927327722881162),(1471,75264044954698759489904775),(1472,8781690634856966840489),(1473,1121499123834757255),(1474,100616522227758),(1475,1112514467387351255),(1476,1080992019110232231),(1478,8486470650642897944723),(1479,116009685147786),(1480,1085492869623152793),(1481,11437373169657520209951),(1482,12550815901),(1483,932356186829086859),(1484,123709354033359),(1485,12323321301549594304543),(1486,100949475365906288218857546),(1487,1135039062660997324),(1488,972895730502393991),(1489,12550791315),(1490,299615645461891771489036132384),(1491,10551893412126692425745),(1492,1504311682318065678),(1493,96718234826095207838384153),(1494,123709555384477),(1495,4888650045273050160963861810184224),(1496,102816082509963),(1497,1540347076943732806),(1498,34155069322960886986653713),(1499,968389930576674995),(1500,14764630043),(1501,1049465170840576134),(1502,1040445325188653191),(1504,1540278906014392339),(1505,6715331001493094449206),(1506,34156139369251542462447686),(1507,1116992773347090489),(1508,2015439),(1509,106115422847129),(1510,7969817691493336531089),(1511,76473745650164369345388712),(1512,9298240007917235052746),(1513,1040433780786192519),(1514,827018303150502081075037265934),(1515,9298280541963484332243),(1516,1657454962584387664),(1517,102816284008602),(1518,8781442908838840983698),(1519,609138438827357851027225297031),(1520,3579082724898160984081),(1521,15201256648396795215928),(1522,626464155262989654142744985622),(1523,15973802167),(1524,16175128759),(1525,15532703509395867631641),(1526,118208171483271),(1527,76171182144857988411244731),(1528,15532703502796717482006),(1529,12550660246),(1530,34154552733070276633559054),(1531,1026944424931295389),(1532,931024605758134528723592339478),(1533,16980517084),(1534,10671472663),(1535,120960708993171),(1536,534855084482648927517646463110),(1537,9335174027361922941128),(1538,5132014193857771338392927115403278),(1539,12550619187),(1540,8412584594056007590023),(1541,1108003719927160967),(1542,76171514199764864455123160),(1543,95662813470735),(1544,1139536064882999453),(1545,1085492869623152855),(1546,8597155617034575487126),(1547,1892567),(1548,9335169523761221689498),(1549,11437508292489815449622),(1550,115462278439071),(1551,123709823770769),(1552,1085498367919333575),(1553,1085498367919333552),(1554,102816552485034),(1555,10671595670),(1556,16175087821),(1557,132504104665233),(1558,61146942257473754413815136910865662018),(1559,12550750365),(1560,36574286124867380379582496),(1561,139104395927753),(1562,139104060334283),(1563,279803768244540444497489870862),(1564,14765252747),(1565,14765482123),(1566,2015473),(1567,1040450275608019079),(1568,871577493332486215196691660830),(1569,19646778751849431403020305),(1570,139102986576077),(1571,120960373448843),(1572,130305752522906),(1573,16980476021),(1574,1504313881341321230),(1575,2072781),(1576,130306893562027),(1577,16711999663),(1578,2040039),(1579,16712081639),(1580,1040450275608092807),(1581,6774572421017909044438524787998786),(1582,71939498950758529460478087),(1583,9335137996365880893652),(1584,1085498367649914929),(1585,8523224525001234464906),(1586,1040450275608289415),(1587,9076635854412245549202),(1588,74357461139831894129655943),(1589,1135030261868929055),(1590,968376734893449369),(1591,10551785325185745502233),(1592,1121521666105114777),(1593,12550619275),(1594,136902151110809),(1595,9298280544712934490313),(1596,13577312604388730609711),(1597,16980345005),(1598,125357278978201),(1599,16711606447),(1600,9187586561773535764633),(1601,255041945144283810672975011862),(1602,139104932823221),(1603,1076490615620288692),(1604,1085463728873529489),(1605,1026935627563204762),(1606,1121530462130856089),(1607,6494033123002691993736),(1608,1008911882130751521),(1609,12550791322),(1610,139104865886381),(1611,968374536809668746),(1612,1135039062661054671),(1613,990911229396148426),(1614,8264852999535111446559),(1615,14564368591),(1616,9335079442970366541992),(1617,14765605011),(1618,15168037003),(1619,76473745677191467822153941),(1620,932325396946477102),(1621,123616834470152191827386402),(1622,16443416783),(1623,120960642048205),(1624,8892402596457726746766),(1625,13557522579),(1626,1855604549021794336),(1627,29319698112943136232964110),(1628,1026931779137937562),(1630,106114684625049),(1631,9335169526510806311126),(1632,8781690624962771632329),(1633,10551929453568162258958),(1634,106114214731921),(1635,12953493657),(1636,1116994972370346041),(1637,12953428113),(1638,9150593972440189042721),(1639,120956816351372),(1640,16913186955),(1641,7637771781922016583734),(1642,1040428282691272873),(1643,12550750355),(1644,869296444452053046),(1645,136355885244596),(1646,13245271208861257801798),(1647,16174817455),(1648,7933036814230610911367),(1649,9150666030035837517881),(1650,1139536064144801946),(1651,134702389682322),(1652,41210936217157393979016444960349552672),(1653,702645114417717281),(1654,1040432681274695830),(1655,67707778714526292569571424),(1656,98416425255046),(1657,117661637238923),(1658,8782892480194392264016174996783118),(1659,8781438389294415822982),(1660,4868253717374550177011259175813134),(1661,67707557569739948162424879),(1662,68916704736806203980669064),(1663,118210050646163),(1664,74357719596929604415701158),(1665,968361341193633816),(1666,102266662387880),(1667,8265069173412978876431),(1668,100615985438855),(1669,130857052004522),(1670,58034269170230913495998497),(1671,11031603344631304355874),(1672,106114617516185),(1673,1108013615867830422),(1674,41210936217151951820151936521968410656),(1675,9076766469798703095958),(1676,124258572648602),(1677,116009148244110),(1678,8781668103662005731462),(1679,117661301424274),(1680,130855440588843),(1681,963870386017198219),(1683,16980287642),(1684,9076838535089926774950),(1685,9187564047075276095689),(1686,130857051988138),(1687,711647911263723535),(1688,927828394320977935),(1689,13577312602188029493265),(1690,279803768576604378913216659487),(1691,87421443252359),(1692,15101173914),(1693,102815008792726),(1694,132506319282349),(1695,26296202859679909463449614),(1696,12322934001327489499150),(1697,8855364983772758269967),(1699,7600923336362504347663),(1700,837756402579759239),(1701,96217938968711),(1702,96217938993287),(1703,10671562899),(1704,71939498793112749145948328),(1705,299615645461932311582196629529),(1706,6899902037667010003090),(1707,8781492448984833540251),(1708,12618036865563303231567),(1709,810742502202261534),(1710,9150693080772875026582),(1711,139104865845428),(1712,864790096045736000),(1713,58034896418080613427060769),(1714,71938724025357503626002578),(1715,972895730300797075),(1716,842260551761551502),(1717,954868683850383424),(1718,9113556364152797864000),(1719,7084391984856363483200),(1720,105563787845696),(1721,8486466157489234174016),(1722,1071958427885191337),(1723,1508759207389298720),(1724,7969898747490334834823),(1725,1139541562776576173),(1726,139103388950701),(1727,1108013067185733798),(1728,102816753819818),(1729,1008893738108371040),(1730,74355800919350063341387911),(1731,29319845682389375690997777),(1732,139104396050608),(1733,118208171581587),(1734,123708816728212),(1735,788217355763310608),(1736,9187505475537685807239),(1737,7932924197847889485967),(1738,12550750367),(1739,968383331963191431),(1740,842274847358926994),(1741,102814673133707),(1742,12550660235),(1743,8855473096552094556231),(1744,8486321976872633163830),(1745,53199082445646305766228104),(1746,106115422920879),(1747,1071982069532541070),(1749,136902151053457),(1750,609131789255712092908820824210),(1752,8781442908838773792903),(1753,1026944424327389329),(1754,96722588789153246367678496),(1755,16980541681),(1756,623997044508981743847139074215),(1757,139104060121269),(1758,111225640025577860217970735),(1760,7969898747490334834833),(1761,13577943169909817737264),(1762,15101264029),(1763,139104395796656),(1764,139104932954293),(1765,120960373448861),(1766,1117024664621359272),(1767,255041945181199821217651351566),(1768,13960339598),(1770,9335151509361906786461),(1772,1116994972370542679),(1773,1112472676616028184),(1774,9150404799260976144438),(1776,810742502202245148),(1777,1117015867252736089),(1778,6752183951195412414550),(1779,5829855740962542395422),(1780,9335169525961117302928),(1781,91819892498566),(1782,963870386419859479),(1783,8892357570357997478059),(1785,123709823844433),(1786,2015407),(1787,9187347845151808798750),(1788,1071984816164249742),(1790,102816485163155),(1791,8855364996965891448886),(1792,7121262966551994310710),(1793,125359426347162),(1794,1026944424528707788),(1796,7600878300365559554063),(1797,12987016787981637378080),(1799,1026944424931434711),(1800,16980574381),(1801,139103322062995),(1802,129757204529307),(1803,1135020365459497041),(1804,968374535870103697),(1805,1135033563759697991),(1806,614091105974070521880817033383),(1807,100615985537171),(1808,7084252339176946802713),(1809,8855450582408893153424),(1810,100615985512601),(1811,7600743172038122463310),(1812,96217938968721),(1813,9298240007911865663622),(1814,1116991675178483832),(1815,864778000343957537),(1817,1080969473349263407),(1818,10551893412126692392977),(1820,12550594707),(1821,16980476129),(1822,15680241426590918516753),(1823,15973671095),(1824,124806650757288),(1825,8412557571359201657000),(1827,13872496542763753201720),(1828,12550799535),(1829,124806315171975),(1830,15503909039),(1831,123615100178952994481725446),(1832,120959836577949),(1833,8781438402490166026375),(1834,102815948316811),(1835,1107994922089635975),(1836,609135415000036175628993880199),(1837,153824247165813226898073070772647151149090),(1838,1139547059328016539),(1839,74357350617011035043365014),(1840,102816753828010),(1842,1107986675684991111),(1845,124258371362986),(1846,932356186829086862),(1848,9298240007917234692266),(1849,8855148803289835233310),(1850,5829869268256850755614),(1851,968376736571383955),(1852,1040432681274720431),(1854,9076766459352336089223),(1855,8486430102296889712670),(1856,8375664084311025746090),(1857,810742502202212376),(1858,1026919682631098536),(1860,8486430115490425069607),(1861,132505044361386),(1863,16175194158),(1864,963853886832238615),(1865,1008905284121591904),(1866,702645114417979425),(1867,963870386016215063),(1868,1008893188151312417),(1869,932341341542989959),(1870,24181431311148993462222862),(1871,9150620988537844391975),(1872,279803768724178316658479456278),(1873,12322780866295170981919),(1874,100949106358957323512569887),(1875,11437373169657520111647),(1876,3367548648892260790728930442054176270729756678),(1877,1612352995009028134),(1881,87421510344839),(1882,11806425149670160719904),(1884,968367938397724810),(1886,23878056036510077672480790),(1888,136905708314840),(1889,54408192786748712834834463),(1893,12322888959833724805134),(1896,12550791325),(1897,12550660253),(1899,118761685704851),(1900,44131105699797613446176793),(1902,737901123225207328692987297831),(1904,96217939001489),(1906,14765645971),(1907,8781582524825738797191),(1908,87421711687819),(1910,121509659500714),(1912,1026944424595398801),(1913,1026944420635943057),(1915,13577312602188029632529),(1916,16510754991),(1917,16711688373),(1918,117570471175457090184601610),(1920,797232252337733780),(1921,139103523578009),(1922,1026944424863801489),(1923,299615645461932311582263738393),(1925,6288294709540321106910483858055195),(1926,614092616688564651548300476566),(1927,10588894999310626013198),(1929,9076883581533171556518),(1931,139104395854000),(1933,1139536065151565969),(1934,14508844018487257410486286),(1937,11142189240628413808657),(1938,11806461178467179749408),(1939,9150512902143969075257),(1940,188030850195478),(1941,1071953479478657070),(1942,12550758446),(1943,26296202859679909463449626),(1945,65288746528713412862705809),(1946,842269348726972551),(1947,42041886295828317110631647530169335977),(1948,102816082411559),(1949,3579060206902842753046),(1950,13893157006),(1951,871585959134056316421513338912),(1955,12322861933837510909966),(1956,10551893420373096783894),(1957,86441406191725022686732313),(1958,9335174032858675585177),(1959,75263602025642968384438417),(1960,1139541007517220880),(1961,9150404794861318774800),(1963,130857722790027),(1964,932332544376094855),(1965,11409399883),(1966,8781559999678762795142),(1967,279807093454708262015361998880),(1968,34156139369260889183739936),(1969,747778050492341194612722188326),(1970,279803768724178326555694850080),(1972,123314123386407213708361757),(1973,11806208971939774726173),(1975,1693419986250825779),(1976,1896081969482498099),(1977,4624936612328326437093035213947016),(1978,139102986379445),(1980,163836561031211),(1982,990887036314665105),(1983,96723363809083132045811744),(1984,127007485706375),(1985,927844337978490958),(1988,1103507265045233832),(1990,6789217056979600720008),(1991,990891434361176217),(1992,842273747041992851),(1993,16980517069),(1995,8264983604474263158880),(1997,702640713217089569),(1998,65289816381322892860866696),(1999,995412625906122888),(2000,139104396017840),(2004,1080962878159519856),(2005,8265069192108703334433),(2006,11437823592292419944470),(2007,1071980970155548874),(2008,842257802512646278),(2009,950362337122140307),(2010,1026919682966642856),(2011,837755299107708959),(2012,7121280980950504013969),(2013,113648177709826069249294392),(2014,927843788423290895),(2015,1135030262004154401),(2016,1080963428250927248),(2017,12987647368346131365920),(2018,61357154665405053803905041),(2019,1135030265761964121),(2020,16980386000),(2021,837755302798958625),(2022,842273747645841542),(2023,8855148809893817745441),(2025,711652310518341665),(2026,74962256293718160435437736),(2027,702645111263338527),(2028,711654513232846881),(2029,1116998272919207993),(2030,15503843511),(2031,14429905071),(2035,139103322177744),(2036,15680196381248863199246),(2037,1116994972370608217),(2038,16980516957),(2039,67705712670180088998838368),(2041,113811735699591),(2043,810742502202146832),(2044,54408008319310178454085665),(2045,1108004270018519175),(2046,1135043455740551257),(2047,711654512695713825),(2050,1135024764042879065),(2051,871584749913088801011032358944),(2052,8265069192107898028065),(2053,1117010367815549017),(2054,837756952268390534),(2055,1892535),(2056,9150593986187239162008),(2057,1040449725315760209),(2058,1085492869623161041),(2060,102816619552915),(2061,1134993977985212441),(2063,135801967935574),(2064,8855473062466562695215),(2066,8486430094602053402705),(2067,1135012669682884639),(2068,299615645461891771488432029721),(2071,58034047809302028981575737),(2072,864778000075071521),(2073,48060594291948071934803992),(2074,968372336846889098),(2075,9076748446053338235030),(2076,1121528812863414441),(2077,279803768724178321057532600345),(2078,1135013220513423505),(2079,102816619380883),(2080,123709555286161),(2081,842273745968119942),(2083,16926990787607296603275286),(2085,8855364983771751915550),(2086,9335079445721964552407),(2088,10551893430268634284049),(2089,8855473083357954695207),(2090,747778050270980265729415569450),(2092,594269252609454745176567570470),(2093,195611453197918226425913270297),(2094,71949292918674636214025135938190172182),(2095,8855446047466539458593),(2097,8264961087019841667105),(2098,16980517064),(2099,39881383643391652943156538081409073288),(2100,1121528814205796521),(2101,4178651795082777512440015679045646),(2104,1292580927314640918),(2105,255039526407083772286255489046),(2107,74357793392920246273507478),(2108,14508844018487257410486289),(2109,8117508742071639507089),(2110,68010047157495888950247560),(2112,1950076232918024206),(2113,42041784819369028507202486142413168672),(2114,14564319433),(2115,120959836577951),(2116,842273747377438855),(2118,74961887183172657987985472),(2121,7932964730244871307328),(2122,9335137963375833579550),(2124,62871485216815312027091079),(2126,9187505471138766872729),(2128,1026944424864284817),(2129,2015278),(2130,135245232070671),(2131,139103322177693),(2134,46848790428935384109146126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2505256 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ed414582d500d9 0xcfc33f8a870b9a 0x159c39a86fb0736 0x217c7cd868b0a6a) (w 0x317c22a87270562 0xecc2de8d2b1846 0x17f42f388571806 0x1f4105804b13b2)) (q (w 0x21ac10380930cde 0x213c08987aa8097 0x1e02049cd59097e 0x19243e2887303b6) (w 0x21ec22f886e81cf 0x9a622f88668417 0x316a137c03f02b5 0xa3621f841d0752))) (q (q (w 0x117c44c86ad1139 0x27346ac42ef8c32 0x1cdc5bc432d9c16 0x39d426d435d8d5a) (w 0x5f4701436f96c2 0x154c242851886e7 0xe04189819a883f 0x1f9c0aa87ee8a33)) (q (w 0x160607e880a8aa7 0x26f47028adb0a9d 0x1f9c4cd87ee8a9f 0x169613185e08b13) (w 0x16f62d1892f1d95 0x17361e1811d0e75 0x18ce04382bf1b9d 0x56a324c64b0d0d)))) (q (q (q (w 0xe6a336c161062e 0xa4c1d14673838a 0x19de33b80dc8527 0x1e743d680171321) (w 0x1a861088d7e8d07 0xde2355cb9b1afd 0x7143e546c98586 0x118c47646e98fd6)) (q (w 0x1cde15e86188dff 0x1e4239dc53f18f5 0x1e2a3a8c7ed09da 0x15ba3d1c8b703ce) (w 0x12fa405c53f170e 0x20be38e89a91836 0x369a476cb331419 0x64c06249218c0e))) (q (q (w 0x1ef40d68469058a 0x1a9435887db10f6 0x77c3ce419392f6 0x1f12358c78f0f4a) (w 0x3fa435f478f83ae 0x255e71a8461010a 0x21fc4ac84270add 0x115422f899190e6)) (q (w 0x279684288c0939b 0x2b72514cf93102d 0x1964846813d0422 0x18ac7ed88e70b16) (w 0x382c52d8f070e56 0x21e422f85a30f3a 0x2bc4818462b90fa 0xeea315c8570c56))))) (q (q (q (q (w 0x215a518cc9f210a 0x21ea5b5c0811e72 0x256c43f4b6f92b6 0x271c279856908aa) (w 0x2dac1924b878aba 0x43c36186ed12aa 0x1de46518ca896d7 0x82c4a284131ba2)) (q (w 0x14d42d08b8710f6 0x15a42b2866708aa 0xa5c5b587350ec6 0x3f6c420887d09e6) (w 0x25163ce855d138e 0x18bc6e880810f6d 0x168443f895b0416 0x13cc3b18a490cce))) (q (q (w 0x1ede22a855d138e 0x7404483e7094d 0x6ac0a58149064a 0x1b0c35b86ed12aa) (w 0x15a42b284210f6e 0x13cc3fe886d10ea 0x76087855d138e 0x2404191862f1491)) (q (w 0x7439a872d0dda 0x1e7408789450036 0x767ed884110fa 0x1ffa0a4c5790bc1) (w 0x15ca1f3c123025a 0x204c175442197ee 0xd5c6b042eb9e2e 0x1ade0a68aea894f)))) (q (q (q (w 0x1ede2d085a316dd 0x251623c84771c65 0x1b744808c4b0cc1 0x1982147c28f0bce) (w 0x271e480875f1d56 0x1d3c7b18a731695 0x18ac59f89c70dba 0x21fc3db828f10f6)) (q (w 0x15e434888571322 0x21e410c865110fa 0x21bc32c88410caa 0x18ae84989ea851f) (w 0x9dc1508f630102 0x18542f185db04c6 0x21e410c85790d22 0x215c32c88410caa))) (q (q (w 0x2043158d469493 0x98c13b82a10c57 0x1d3c524887b14f6 0x21f42bc89c70dba) (w 0x195443c82190ca2 0xa3c22a86591082 0x3a723a7c87f10ae 0x176415884050c56)) (q (w 0x179c6c4826304ee 0x16842d1887b14f6 0x1a4442b887f0e9e 0x21e4328887d0af2) (w 0xa3c22a886f0caa 0x21dc0c38920851f 0x35bc2098a8e8c57 0x10f431580b113de)))))) (q (q (q (q (q (w 0x38cc0c986e08c57 0x2a4c34b82a10ef2 0x14fc13185e712b2 0x17642978e110a96) (w 0x21dc2098a5d0bc2 0x8642bc86510d22 0x1964420865510f2 0x5847ed41938102)) (q (w 0x21ea3a7c4e1067e 0x23d42d187b70e4e 0x98c15086a70e9e 0xee40168025070e) (w 0xa3c53b887f0182 0x1a4443b8193017a 0x215c10c82970af2 0x21e432c88410102))) (q (q (w 0x64e328887d0caa 0x27347b189390c29 0x21ec2f182630b46 0x149c5fd868b0bc2) (w 0x21fc27084d90a46 0x3041478031005a 0x21f42bc869110de 0x21e410c82970ca2)) (q (w 0x18c32c88410caa 0x282467c40c18326 0x1ffc13185e70142 0x5f443f85e10bb2) (w 0x15e434884130312 0x5943ed808110ae 0x306060819300c6 0x104c79e8aa310fd)))) (q (q (q (w 0x1a44685419390ee 0x30606081928e9f 0x2d2c0c9c4551321 0x64c22047b78c2a) (w 0x1edc3a687691a82 0x29ec2f1887b0b46 0x21f42bc86910bb6 0x21fc32a88790ca2)) (q (w 0x3ae461a84d88327 0xef422a8991003a 0x1b8438c84450882 0x64c13185d10542) (w 0x21bc10c84050832 0x1f6c43f828f09c2 0x195443c8d470ca2 0x64e06086591082))) (q (q (w 0x243c2d1874d0f6d 0x178c2f382a110f6 0x64c2f085d904c6 0x3044378d4710fe) (w 0x194443e85790d22 0x210432a88790432 0x13cc6b540c18cb2 0x61c59f83b90f3a)) (q (w 0x416442b828f10fe 0x194443e887b0b46 0x210432a88790432 0x64e43780c10cb2) (w 0xeec5fd8c21165d 0x176413b83b92126 0x205c53d85e7030e 0x194434888770ad6))))) (q (q (q (q (w 0x15e461480c1052e 0x215a0c9c87f0326 0x30606081930c56 0x64e3488b510881) (w 0xa3e16183c70f31 0xf1e2ec89a50bc1 0x1faa026c25f0099 0x18ae43d8789039e)) (q (w 0xf5420bc417172d 0x743ed47b78cba 0x5cc7598a4e803b 0x26963058a3e9323) (w 0xb0c3ff80a114e9 0x28423d8dd0938f 0x27be0508dd0939b 0x17bc0af8f33094d))) (q (q (w 0x28c454685d9095e 0xb0c43b83bb1932 0x111c439850d0f3a 0x1c2c4f7845508f2) (w 0xb0c0508a6910e2 0xf3c0158035139a 0x1ffc4e383bd07b2 0x35c47ac44478586)) (q (w 0x1ffc22387db026e 0x3fcc4e444478586 0x181c22344a78586 0x14361618856888f) (w 0x4222385c1371eb1 0x179c71949c78166 0x1784131829d10fe 0x21ea4e6ca690bb2)))) (q (q (q (w 0x26945f485a1046e 0x289c36f89cd0cae 0x1f6c04181ad0d7e 0x5940be81871412) (w 0x104c5b18d1f08aa 0x1ffc30389c70036 0xb0c223850d0ef2 0xaec0418050846f)) (q (w 0x14360c3870a888f 0xa6c0d581170429 0xe341c786a70d86 0x1fcc59c87570112) (w 0x1e347a888db0c32 0x1dec3bf876d0f0e 0x310c2f1801b0f06 0x17642f0826306fe))) (q (q (w 0x11540b2801b14d2 0x5f47ff860716c6 0x1c02385c4131a3e 0x3542c88491195a) (w 0xd543f583c70102 0x1c2c3b782bb0fde 0x29a451285d90b06 0x104c5b184551fba)) (q (w 0xb0c4e3801b0c0e 0x1f0a11bc50d046e 0x32642c185911396 0x354534847b0bb2) (w 0x181c2098fdd1ba2 0x12a40ad44918142 0x160e4da8ca08a1b 0x1c0028491046d))))))) (q (q (q (q (q (q (w 0x124627384bc846f 0x1c061618ff31291 0x229c46688f91165 0x1db681487a48e17) (w 0x21aa199c3570665 0x1c6c2477f846e 0x26963298bc88f07 0x251c498842f19c1)) (q (w 0x252c01f80a107ae 0x196457082c31a12 0xd5c7c6442f8256 0x56c258907a86af) (w 0x1dc06c8931020a 0xf3c28b49b5991e 0x5b45e68039020a 0xd5c4da8009044e))) (q (q (w 0x10bc7f986971296 0xb0c38080a1007e 0x3b9a0b6c12b134a 0x12bc28643578c1e) (w 0x11b4564877e879f 0x104c5b1857f06aa 0xaf441c442f8c02 0xac41ab801a88db)) (q (w 0x1cbc513861b08da 0x5b425343578ad2 0x16dc3e1847082db 0x168c5e98864894f) (w 0x2cec68f83571a92 0x21a42178867000e 0x104c1618857134a 0x5b642f816d00fa)))) (q (q (q (w 0x25442d480b11a91 0x196409e83d717be 0x115403e84a702da 0x240c49e416d8c0e) (w 0x1ed21abc35309da 0x29a44f2416d82da 0x119409e8ae11fba 0x5b60b682370cb2)) (q (w 0x21ac11b86591791 0x104c2bf416d82da 0x33ca0b6c60702da 0x3e4211bc6071c7e) (w 0x10be2f081f70312 0x11960b682372085 0x10bc232818903e5 0x5b43038413046e))) (q (q (w 0xb244e1801a846f 0x1ddc50782110e6a 0x24c41fc8b230ac6 0x484585886708aa) (w 0x197432b83cd1676 0x35484280fb0102 0x150c2db89cb10be 0x104c0f98ca30a6a)) (q (w 0x81c43488570c0e 0x12c0b682c310d6 0x181c685416d846e 0x104c56f85e0840f) (w 0x2c0a0b6c16d0c0e 0x1d0211bc0f301de 0x104c2bf816d15be 0x11fc2ba416d8c0e))))) (q (q (q (q (w 0x7143e3442f9d82 0x15c423f858910ee 0x1404504814d0aea 0x196409786971c5e) (w 0x1ca2232c2c31c5e 0x352223fc7ff038a 0x8145694137826e 0x14361c3886a894f)) (q (w 0x145e1de8081120d 0x171a2bfc2c90d45 0x35fa12fc40104be 0x25c0db440187aa) (w 0x2bc3fd458982de 0x34ca307c1bb13ba 0xd3482d465d8e26 0x304c80a8e048e03))) (q (q (w 0x18247388e488e27 0xd345a3477f84e6 0x17d23e1c10f18de 0x31f41c049038386) (w 0x252e77d835e8703 0x2e42350c3bd0d41 0x2c3a4c0c98115d6 0x12ce43585b70966)) (q (w 0x3d224d2c74116f9 0x152c72849b5821e 0x188e31185729387 0x271e599850116b1) (w 0x27361e184e70981 0x101429a89fd0881 0x14a24eec5330a5a 0x23a4202872b129e)))) (q (q (q (w 0x27740b281ad0fa6 0xbae64a82ea929f 0x1a4c73685d7075d 0xf6411780c7145e) (w 0xebe30480b3177a 0x24ca4f2ca371849 0x174434544238846 0x180e3018cb09267)) (q (w 0x27be019802d0e8d 0xcda512c2730905 0x10e2517c3650ca6 0x8b407d44398622) (w 0x42044a3f8456 0x1b2c38683c9003e 0x14e461689d518b6 0x15a42b38b4d09de))) (q (q (w 0x1be43b48a2712f6 0x622f86f30dee 0x7e0b682891605 0x104c1eb80b308a5) (w 0x28b42b442898c12 0x23a44db872b0982 0x11ac3f843c98d7a 0x1b2e1178f3488d7)) (q (w 0x1c367e4877f10d5 0x35823f8c65b0d25 0x16cc1678e791b02 0xa9c16188771342) (w 0x24ba516c60d045a 0x118c6bf84410b42 0x1b3c20287790062 0x95472184f5059a)))))) (q (q (q (q (q (w 0x1d1c040865710ee 0x359443782a70562 0x21ec11683010c1a 0x13d61618273145a) (w 0x13d467682711925 0x215c13983830c1a 0x38d227ac2c31052 0x197450246cf8392)) (q (w 0x14e02981aa8cbb 0x13f43d487730f61 0x14fc3ea482989ee 0x21de41487a90f62) (w 0x2fea497c4991809 0x15363d888770a9a 0x2fca43bc1831761 0x28163cd8d9d1a06))) (q (q (w 0x1a0a516c17d0f35 0x23d2524c8e90de6 0x115437d86a30532 0x6b43d8880b0d06) (w 0x1e6c5168e2f1492 0x1e443ce87a902ca 0x376c5608691140a 0x19443d785a30976)) (q (w 0x15343d686550f56 0x14bc624868a8533 0x1e6c14c87b10a7e 0x1a0e8538e2e8533) (w 0x24ba405c53f0f61 0x12143d090a50f52 0x1e443d484791b66 0x15bc22a86830532)))) (q (q (q (w 0x24be50288291016 0x18643ab84472145 0x1dac22a8aab0592 0x1e4c49786830ade) (w 0x1e443ce87a70f3e 0x1eb414c880b140a 0xa663d888290a9a 0xa4c1bc8da50b2d)) (q (w 0x1ea42b885750f62 0xa64161854d1052 0x1a2c6428c868527 0xa64349853f0586) (w 0xa4e3d882930ca2 0x15360428bd51c69 0x1e522cbc2930f35 0x1a0e7748bed1b16))) (q (q (w 0x40ca2c4cd230b11 0x1ec23c9cd091c3e 0x26443ca80f3143a 0x6e40f487930b12) (w 0x1ac43d28fd302e6 0x3f4c35886830726 0x7a63d2839303d2 0x3b0a2c4c54b0341)) (q (w 0xe8c344831905c6 0x1e443d8854b0742 0x7a43ce87a50d06 0x17c2c487b08d07) (w 0x27e452781730f2a 0x16263418e991322 0x2a145f689f90f29 0x1e942c48fd91d2a))))) (q (q (q (q (w 0x17d404189368b13 0x1dd404288448beb 0xb446d288e08d07 0xb0c1398e6085a3) (w 0xb0c14082d1073e 0xb4638d84428503 0x1ac6161826d04c1 0xb0c3c9c35f1849)) (q (w 0x32ca3cac64113b6 0xb0c61283030ba2 0xe823cac7950d0e 0xe0a3cac7950622) (w 0x1e564ed87951296 0x1a2c64385cb0905 0xde2241c2c30d12 0x1e9e16183a31f82))) (q (q (w 0x1af413189851f59 0x1ea610c81af0d72 0x1fc2405c65b1879 0xde46dd8d810b96) (w 0x1fc63ca82c30742 0x2c0a414c0951e39 0xc147ac81f501f2 0x2142182c187164e)) (q (w 0x2cc2497c7ad0226 0x22f249bc3c308c2 0x546ee81870826 0x21424a5c7950586) (w 0x1cac58285651fda 0x1f5c58b81af11d2 0xa043ba81e31296 0x21143cc80151bba)))) (q (q (q (w 0x6aa4c8c7950586 0x32cc0b28cd30792 0x252c3eb8413117a 0x1fc430580151bba) (w 0xb0c42289910f2a 0x1f5c11187b88793 0x276c1e481cd03b2 0x1e9a111c2c30f32)) (q (w 0x88c424828114a2 0xf263ca82c3108a 0x21241e4853f183d 0x88e16188450446) (w 0x88c08583051bd9 0x20a2111c2c3108a 0x37b43eb88491fae 0x98c0c388350a7e))) (q (q (w 0x290418c8d810d12 0xe841d183790562 0xb0c41282230f2a 0x174451b42238502) (w 0x1a1c18a83c4860b 0x1a22182c3050d16 0xf1631c882f196a 0x2fea1e4c5d10d0d)) (q (w 0x199c45b46878a7e 0x240439585a10aca 0x1af447482110b36 0x26ec5bb9047077a) (w 0xf1448947a7993a 0x1fb43f187b303b2 0x2c9c6f687a70f22 0x88c3f880150a62)))))))) (q (q (q (q (q (q (q (w 0x173c0b28311067e 0x36ec6c08a410b96 0x378c18c86890a6a 0xe843ca82c306f2) (w 0xde418c8b0e8447 0x88c3ca83a10586 0xa7a111c6b112ce 0x26141098ea70486)) (q (w 0x84e35f86df0d7a 0x90e6f6810f0525 0x165a149c5851f11 0x14fc2964379821e) (w 0x14c66118b2c878b 0x161615f81c920f1 0x194451084f91e6d 0xde61bc8e908b9f))) (q (q (w 0x8e32884f90045 0x3cf2319c4630c65 0x31c2b040b38166 0x1ac53489a28ac3) (w 0x3a6c01b80b280d7 0x335c2b0806b0e66 0x118c351406b870e 0x73c46885a1067e)) (q (w 0x13d44d08a0f19da 0x1ac44e88c5052e 0x43c36740b38fda 0x57c3ab87af0d86) (w 0x16844688dcd1a66 0x1a8e6db88d48ac3 0x16742bc822311a9 0x1a8c25385610b36)))) (q (q (q (w 0xac4035889d0c12 0x39843c589ef1c92 0x3094189820510a6 0x9cc0598ce704e6) (w 0x1fb44f78e490562 0x289435140b38f16 0x158672488c512f2 0x30944d183050efd)) (q (w 0xc162b0827314d2 0x23440e78fc51345 0xb0c4d0887d14d2 0x1fb43c580b3060a) (w 0x2bc04f8031004a 0x3d47248733054a 0x324c0318165118a 0xe0c139806b113a))) (q (q (w 0x191c18e403184e6 0x393c79d8f6880d7 0x1e72059c091034e 0x37dc1d041a783d2) (w 0xa961298d5a83d3 0xc163b781cb0ed5 0xc140f081cf0f21 0x7bc0f58a42860b)) (q (w 0x332c7dc41ef83da 0x1e4c42d80870eee 0x8a18ec2c313b6 0x8346e482230bda) (w 0x23d2106c04b06d2 0x379c3f643698dda 0x166e7a987788ac3 0x2142323c6b71e09))))) (q (q (q (q (w 0xffc01c46a39212 0x1316786851f098a 0x324a28fcffd1171 0x127c58e46b1830e) (w 0x14042b746b78302 0x1f8c49286188d9f 0x26c40d8476b8fd6 0x18641f286168f17)) (q (w 0x1e4e1028bce87cb 0x37523cac4671cb5 0x17e628e87b90bf2 0x2c1a3d3cbed1fdd) (w 0x20cc1f647b388be 0x1fc629184d887db 0x213427c854710a9 0x20be00b801a9053))) (q (q (w 0x23164208fdb1eca 0x168c19f89410d75 0x231460b884f05ea 0x14148428851108a) (w 0x24044e58547102e 0x159439a872d0df6 0x212442984e10a6a 0x1dd217ac84d209a)) (q (w 0x7743cc88410b5a 0x212417a81d903be 0x20a442a884d209a 0x289454a42f58f72) (w 0x20a617a88550d12 0x20a427c823d10a9 0x313c27c4829909a 0x2152462c855109a)))) (q (q (q (w 0x213427e84f70ee6 0xac440b86a29213 0x178c18c85ed073e 0x1a243458639152a) (w 0x214c270884d10aa 0x40a440b88508d47 0x1384426890d0f32 0x2112492c84110a6)) (q (w 0x168c41c845f1182 0xedc55b8851057a 0x77c42a89250762 0x242442486a31082) (w 0x214c60b884f14d2 0xbd4414801b118a 0xbd63dc84e1109a 0x20fa351c3b12021))) (q (q (w 0x88c41f42f585ea 0x32fa41cc2f51053 0x19c2460c55d05ea 0x214446088170bfa) (w 0x15a422a8535109a 0x32bc518467189c2 0x19c470588451183 0x14d417a84e1109a)) (q (w 0xe3c2d585e48ce3 0x16ae1cc861b0c32 0x1a7c4ff83bf1ed1 0x9cc155834f0102) (w 0xb0400d8609002e 0x16ac15882bd058e 0x28c4428884508be 0x212c4298827197e)))))) (q (q (q (q (q (w 0x138442688430fea 0x210429b855d002a 0x3b2c42742c18446 0x9cc1558cd50102) (w 0xac415e801b0c12 0x25ba1dfc45f1b86 0x214440b83b7081e 0x14744608845077e)) (q (w 0x21041608c8518f6 0x1da4513883f0446 0x1cd4395872f0df6 0xbd400a884d0ce2) (w 0x1fda160c7b90a6a 0x1dd469b8d4f150a 0x7640ee87d70f32 0xb063dc82c1038e))) (q (q (w 0xcac0c388330371 0x10921dfc2f5107e 0xb245f089e90322 0x21444228ab30d06) (w 0x6c11e88171462 0x1fd44258775088e 0x159439a884d1086 0x7d2212c4e103be)) (q (w 0x335c427818b0d96 0x186c2d183831926 0x13842b2872f144e 0xac472445ab84e6) (w 0x117c154801b0b56 0x205c638885110a6 0x213442187f51096 0x21040ef883f084a)))) (q (q (q (w 0x10963dc82c11072 0xedc207854712dd 0x130462a8da08b57 0x6942128ded0a36) (w 0x1594395871d0aba 0x77c2d58a31108a 0xb043dc88391082 0x213427082f5002a)) (q (w 0x124c2028c1c884b 0x31544278093173a 0x10943eb83bf0a36 0x1c743b4883f0aba) (w 0x205c42885650e56 0x77c2d58a31108a 0xb043dc88391082 0x213427082f5002a))) (q (q (w 0xb060b28c928127 0x14a21dfc1550ee9 0x174455844259936 0x1a2c25484a101f2) (w 0x20fc4e38ded14ae 0x212429f8425109a 0x1f5a254c2f50126 0x14b452b81650356)) (q (w 0x75c53f8be50926 0x20fc11188411fb6 0x1e64429853f002a 0x2134345842d1666) (w 0x212429f87b909c2 0x10b625482f50126 0x212421685ab15c5 0x24e17a884d0126))))) (q (q (q (q (w 0x3ecc25042f590aa 0x109c6e585d11a4e 0x1f4345817d1ca2 0x10b642a82f50aaa) (w 0x10d61dd84350341 0x2edc1588a41073d 0x88c1c285f509b2 0x111c0b2810b1082)) (q (w 0x21143ba8ba71c6a 0x1fd442584730e4e 0x1a9c1f7884d1086 0xafc2fa44738d86) (w 0x41a254c6c30d4e 0x210422a894f0a46 0x24c44228e090552 0x11cc42884a90eea))) (q (q (w 0x1ee40e385670e6a 0x212c2a1854b1396 0x1f5c22a88430fea 0x20fc42688df0a6a) (w 0xf84424410790aa 0x332c66c4107820e 0x21043ba83e18742 0x1f5c424906303a2)) (q (w 0x1fc44b844738a7e 0x213446f84bb07de 0x33c4b644a98252 0x12e47cf815d04b6) (w 0x11cc09484a90776 0x33e218884d11be 0x266c3dc81d91091 0x1ee2239c84d1822)))) (q (q (q (w 0x146e0ec84a98a96 0x7543ba80932081 0x146c42485550f72 0x2122239c79908e6) (w 0x21340ef81db077e 0x21242a88e04877f 0xf843ba80cf03ba 0x21341df88411052)) (q (w 0x20ca067c4a908e6 0x6de0db80d900e2 0x418c239c3e11081 0x1fda254c84d02aa) (w 0x25c04e8bc3094a 0x2f0a066c1bb019a 0x206a066c0cd1a6e 0x9bc0ac868904aa))) (q (q (w 0x1c45e181971066 0xf8406e80d9036e 0x2741f640cd819a 0x147204bc0cd012e) (w 0x11c5e18f7d1f1e 0x33c2548097007e 0x1ee41df8472812f 0x24c78d4097812e)) (q (w 0x21343dc81d91092 0x3802066c0970f32 0x3761d083a31eea 0x65e424842d214d) (w 0x33c06e884103ca 0x25e06680970f32 0x19d418c81570d91 0x3362b886891b1a))))))) (q (q (q (q (q (q (w 0xa3c663864b0bf1 0xec412a818f0f32 0x33442440dd876e 0x1dd406780dd03c6) (w 0x3361d183a1012e 0x2bfc2b88ad70d11 0x1e644ce8cd881bb 0x33406e884903c6)) (q (w 0x1dd4067884d0742 0x79c0cb40cd812e 0x25c3ba80cd1082 0x21240498570819b) (w 0x1dd406687b903ba 0x24e42a80cf012e 0x25e47487690a99 0x3942066cc450901))) (q (q (w 0x240433140cf881e 0x55e15d8dce81bb 0x315c5348d3d0095 0x1e8c43e4197992a) (w 0x217c0f38776836f 0x76c00841e390ae 0x1eec0ef885e84df 0x71c3e3428f90ae)) (q (w 0x37a18cc8b10fce 0xba439383bb0092 0x1fc1f0c543077f 0x10c42e243ed8016) (w 0xba44ec83b10be6 0xc641f68c9c8863 0x1a5c0cb883d0862 0xf847ec43ed8a96)))) (q (q (q (w 0x10c403f83ed0fc6 0x1a5c41e81970632 0x58a1f0c00b0a96 0x321f6cc09007e) (w 0xe74239c36706da 0x12e41f68703073b 0x12433b43ed8962 0xfb439383bb077e)) (q (w 0xc641f087e31fb2 0x65c41e843105d2 0x71c39443ed8d2e 0xb46d14481901e) (w 0x120401f83bf1f3e 0xfb464e839d00fe 0xc641748431032e 0xc661f08697107a))) (q (q (w 0xe7640781d10021 0x356a18cc54b0631 0xc5c00643bf9a22 0xc5e1d183a104aa) (w 0x1e6a1f0c3f11a01 0x14fc64e41c18382 0x1ffa1f6c54b034a 0xfc66c58ee917da)) (q (w 0x1e3a218c13319dd 0x388443944a583ca 0x14fc252c1a7094a 0x3f643f144a98a96) (w 0x76411187ba8963 0x2fb44fc87288973 0x14fc2588a850972 0x76425483ed0a96))))) (q (q (q (q (w 0x146e111885e8973 0x153629f84b90952 0x2fb454289f9101d 0x12c425c854d0aa3) (w 0xfb61f6854b0a7e 0xfb42c482230f35 0x1f121f6c4a90a7e 0x3a543c087a503aa)) (q (w 0xfb62a5853f07da 0x302c1d086510079 0x25b4161885f1b06 0x6e429181290372) (w 0xf61f6851b0252 0x12a67fb81dd1bc1 0x1dda25cc3a101cd 0x12a20eec7bb03ba))) (q (q (w 0xdb41b883671c22 0x39c41e803d0972 0x217a01ec53f07da 0x16b43dd85ad038e) (w 0x14fc34b85ad0fb2 0x1ffa254c03d07da 0xa5c15e88db1a6e 0x144629f85108973)) (q (w 0xa1c124830f0721 0x2dc449e8eb508da 0x289c39a86fb08be 0x339a124ce0b0e5e) (w 0x88c5ca868917fe 0x214441282491082 0x21142a588171da2 0x138441f8a3110aa)))) (q (q (q (w 0x213404987f51096 0x10b442482f5031e 0x5f42078cb8831f 0xec417a884d107e) (w 0x358c407418f831e 0x562054c0a9015e 0x8bc15741598086 0x7d4558422f815e)) (q (w 0x1834139822f1746 0xe7a117c01b10ee 0x1ac400d42498622 0xc466a7860e85eb) (w 0x9921c8c1812019 0x115430a442d84fe 0x146e2a08dca88db 0x1e0a2a6c97d0735))) (q (q (w 0x42c71445c5827a 0x55646481548bcb 0x34122f9c653194d 0x7fc10081fd0716) (w 0xb40558cf103e6 0x343440740ab81e6 0x1136226856e8beb 0x51401680351e79)) (q (w 0x23522fcc16d01e6 0x16143c646719f8e 0x1c0a2c2c7b111a6 0x39cc3b5439d873a) (w 0x1cbc3618a27035e 0x20f446b85670e6a 0x8cc1018a2b0a96 0x2c8c29a85e30422)))))) (q (q (q (q (q (w 0x29a400d852f0bba 0x105c031806500ce 0x20420986070e82 0x232458584551e7a) (w 0x8ce0f98f5c80cf 0xb4090893100ce 0x126479e84131616 0x5b4079810b0c0e)) (q (w 0x23242fc84d109a6 0x1264238844c80cf 0x134458544179192 0x39ac05b444d8bf2) (w 0x7dc22684790892 0x19c079802d03e6 0x11262fc84d11e7a 0x1136464849908e1))) (q (q (w 0x1344226860708a1 0x11362fc80670892 0x112422680ad082d 0x17e426484d100ce) (w 0x2b6464892080cf 0x3cf2055c0670156 0x6ce05580670366 0x6140d980350ff5)) (q (w 0x19c07980ab030e 0x232463e8b4080cf 0x133427d892c8157 0x1d450c41b39192) (w 0x5440bd88c9121a 0xb0c002813f028a 0x4fc0a983a080eb 0x11ca0a2c2c3000a)))) (q (q (q (w 0x4fc0a2816300e6 0x232403a82c3000a 0x1cc0a783a080e7 0x5ec1618005027e) (w 0x1d6464854e80e7 0x7fa09fc36d12fd 0x13e46d64145825a 0x22ca0a7c8c90ca2)) (q (w 0x54647987e91692 0x26620a9c8c90775 0x23244ca41639192 0x105e464899a8777) (w 0x257a224c8c91219 0x232452e444d9192 0x133646489ca88a3 0x2a6227dc8c9153d))) (q (q (w 0x2324238454f9192 0x17e6464894688e3 0x28d233ac8c915b5 0x232457146779192) (w 0x1dae4648b328d3f 0x32007c8c9001d 0x2324004400d9192 0x1e0e4648ad48013)) (q (w 0x300a3c7c8c91819 0x232427c47a39192 0x1f1e46488de89f3 0x1dca2a2c8c90a89) (w 0x232463847739192 0x13fe46484fe8fcf 0x257240bc8c91821 0x2324645481b9192))))) (q (q (q (q (w 0x1d664648758904b 0x3392413c8c91519 0x232458e48299192 0x20e64648db29067) (w 0x264a3eac8c90fa9 0x2324215484d9192 0x22c64648d908857 0x390a460c8c91aa1)) (q (w 0x232470e48c59192 0x236e4648e5891af 0x3c0a46fc8c91cbd 0x232477949099192) (w 0x24864648e84921b 0x482492c8c91971 0x232413541219192 0x15b6464856c84d7))) (q (q (w 0x267a2d4c8c90b51 0x2324826492d9192 0x252e4648aea928f 0x2fda4aec8c91bdd) (w 0x232484e495f9192 0x1c9e464872692cf 0x3c6a4b7c8c91ee5 0x232485049719192)) (q (w 0x25fe4648c0492f3 0x11ba0a1c8c90285 0x2324701446f9192 0xd7e464835e9323) (w 0x1d2a4c9c8c91f69 0x2324498474b9192 0xd5646483549263 0xb823a0c8c90e81)))) (q (q (q (w 0x232462e42e19192 0x266646489a0932b 0x1642285c8c90a15 0x232460445919192) (w 0x267e4648b7e9337 0xdca476c8c911d9 0x232420f43739192 0x26864648fa0883f)) (q (w 0x10821c0c8c90701 0x23244c044219192 0x269646489a49303 0x1912259c8c90965) (w 0x232451846459192 0x26ee4648a289363 0x191a389c8c90e25 0x232401146479192))) (q (q (w 0x1ade46486b68047 0x3bc221ac8c90869 0x232467e49c79192 0x11ce46484729397) (w 0x383a18bc8c9062d 0x273c5c948c99192 0x271466383be93b7 0x1f6414087ee877f)) (q (w 0xd6446d8a7093d3 0x3ca21acc2090ca6 0x88a502c883023a 0x19c065496992d2) (w 0x3c5c44740bf817e 0x283e15889a08197 0x30f250cc3490736 0x327c0904a218caa))))))))) (q (q (q (q (q (q (q (q (w 0x289620980bf07aa 0x28643df81df1109 0x1c9437d88350a7e 0x22341d583a7097a) (w 0x88c436888318aa 0x221241ac859182e 0x2a02514c4e70d0e 0x12f441a871d156a)) (q (w 0x88c43683491452 0x315444683ab074e 0x223c42c8c171106 0x28a6123888e906b) (w 0x28ae41a8a6910b2 0x1f72514ca691451 0x2b43bd81870106 0x115421f888108f6))) (q (q (w 0x11ee04083a9074e 0x220475189eb0fb9 0xe9c040847b1ba2 0x98c0bf447b8752) (w 0x11ec22282a11102 0x1cf438c85fd0752 0x1bb442c83250216 0xeb42c7873f0d4e)) (q (w 0x28ac4158219074e 0x1dea0bfc8351112 0xe7c588886d0576 0x24d444782b10bce) (w 0x8642c7873f0d4e 0x20d444483ad074e 0x28a223dc17f067e 0xb844474a29906a)))) (q (q (q (w 0x11ec514882a9457 0xac422a80ca88f7 0x1a9c38c8935087e 0x8642c7873f0e7a) (w 0x11ec4408a291056 0x22241d683a9074e 0x30ac43640cb906a 0x25b45fe8f2888f7)) (q (w 0x1e7c1a3847a945b 0x21c3ee877b145a 0xea42228ea30102 0x1cf43918719067e) (w 0xeb441582190b1e 0x11ee41a8889074e 0x22341a483a110d9 0x2204745833f1456))) (q (q (w 0x5fc23d80cb04c6 0x299a065c8591452 0x1e7a0bfc3ad074e 0x11ee3bd888502aa) (w 0x20d60e781d30396 0x2fa514c0bf1101 0x22044448c4f1362 0x1c5c4938ea302fe)) (q (w 0x281437b83a9074e 0x20d41cd86f30e3a 0x249e065888b057a 0xd244938af10fb9) (w 0x28a45024a2b911a 0x1da41d483a71d46 0x239c0bf88890e3a 0x28ae515888e9453))))) (q (q (q (q (w 0x281427c8c4f111d 0x2202514c71d1452 0x186c4428b0b08be 0x16841f9851107f2) (w 0x223c627896102a6 0x20406a888087e7 0x47448381530b86 0x27d41f988830b56)) (q (w 0x249c5d5833f0f3e 0xea41d3888f106a 0x32c44582bd0756 0x20ac514874d0de6) (w 0xa7a1f9c86d0fba 0x1cfc353810914ca 0x3154444821902fe 0xaf451583f3030e))) (q (q (w 0x20ac065888b10da 0x25c44a385728213 0x21c44284550ef6 0xe9c22288dd087e) (w 0x181444443f38752 0xfcc38a875f02fe 0x2202288c0cb1116 0x223c11185110c0e)) (q (w 0x2041eb8f3c8a23 0x98c65982a10de2 0x1a9c3a0874f0826 0x22245bc82190e7e) (w 0x25a4349888d14d2 0xeb41d382231062 0x223c28880cb1116 0x223a3a7c1091056)))) (q (q (q (w 0x5fa493c1090446 0xfcc44487150ebe 0x32c445851112d2 0x1d3c4408927111e) (w 0x42642c882b0212 0x5fe1d583a70921 0x216408484131345 0x17943ee43f394d2)) (q (w 0x12460848a051e52 0x223422a85a31789 0x178c33a88310ade 0x275c304823d0a7e) (w 0xea41d38a690efe 0x220444480cb1116 0x182441845118212 0x1c543af8b79111a))) (q (q (w 0xe9c288888511ba 0x222408483ad0752 0xfcc44080cb1116 0x77c4fe451190b2) (w 0x22143df88dd08be 0xe9c29a853f0a96 0x12443bd45e58752 0x1c64391843f08c6)) (q (w 0x32c44583a9074e 0x124628883f31102 0x3cd4169800f0de1 0xa9c64286ff0ef6) (w 0x9cc6bd85e50bc6 0x29a44eb8ca50c12 0x844447828110da 0x1d545bc858f111a)))))) (q (q (q (q (q (w 0x220442c84910e7a 0xeb41d3888907e6 0xfce08480cb1116 0xd1c04288dd08f5) (w 0x1c8482e89070e2e 0x281408e88350e4a 0xa04117886d0fba 0xeac1d483a71106)) (q (w 0x183414b80cb1116 0xfcc60b810907e6 0x42442c8273111e 0x28f466b86f08197) (w 0x31c20989b10f6e 0x9cc11e80cb1102 0xfcc0848859111e 0x221422a8fe68197))) (q (q (w 0xea41d388dd087e 0x8be23586748213 0x34245428af70de1 0x118c751877b0fba) (w 0x1d340b6861b1102 0x168c39e88e70e32 0xeb41d483a716f2 0xb0c43682bd1112)) (q (w 0x8f641580cb1086 0xecc29f8c330fa9 0xece61e888a8503 0x210c1f9c13b0371) (w 0x210a21fc1730196 0x293a235c0cb02da 0x1c8438b84450102 0xeac1d483a7097a)))) (q (q (q (w 0x11ac440843f1106 0x1e7c0938c2688f7 0x32c421847b09d2 0x10fe442843f1106) (w 0x22043d98bfb1115 0x15940b68535111e 0xe9c25e871d0e56 0x21b40ef83ab0752)) (q (w 0x11ee06588430586 0x164c3ac8a691a79 0x32c42182fd2072 0x14d461c8c628923) (w 0x1cac2c785671112 0x117c38a87690ebe 0xe9c248888b11ba 0x32c42183ad0752))) (q (q (w 0x5b402588811446 0xd94517833b0422 0x22343cf8653024e 0x11ec27084e709d2) (w 0x210c161886d03be 0x1bc3bd41df8196 0x364c55f88dd08be 0x2534415888b0102)) (q (w 0x61c18086b1187a 0xe9c0b6888110b2 0x21b440088870752 0x32c42186590586) (w 0x10fc3df81df1106 0x2c9c42c406f910a 0x5fc446406f80de 0x210c32c86531106))))) (q (q (q (q (w 0x4064378417f8196 0x170c4158ca513de 0x42c0b6888110b2 0x1f740e983a9074e) (w 0x210c161886d00de 0x77e53488850196 0x222c5ad8a8b1119 0x18244eb82470bc6)) (q (w 0x5b444083ad074e 0x223c42c80cb1086 0x33d415e888a887f 0x26dc0bf8c3d08f7) (w 0x254751871b0e2a 0x5b4440843f1056 0x1f740e983a9074e 0x210c161886d00de))) (q (q (w 0x222453488850196 0x1f1c4cb417f83be 0x24ec40141df817e 0x8b413987470102) (w 0x1f740e983a9074e 0x2214161886d00de 0x21640bf816d1102 0x11ea21fc0cb1086)) (q (w 0x2545f4871b0216 0x10fc4158ea30b86 0x5fc32b816d1102 0x221403787dd03a6) (w 0xb0c43683a9074e 0x210a037c0cb1086 0x1bc20bfc0cb201e 0x30ec2138ca7133e)))) (q (q (q (w 0x184411e85e5111a 0x2d5444082c310da 0x1bc627817f08d6 0x32c4218659111e) (w 0x210c32c83b310b2 0x1a7c2b843a98196 0x8f45ac85e5111a 0x1bc0b68881111e)) (q (w 0x30f444583a902fe 0x32c42182c310da 0x13840848880847b 0x1c6439184bd02da) (w 0xeb41d38b790e7a 0x223c1d488830756 0x222411e8653111a 0x426065884302fe))) (q (q (w 0x222c447868700dd 0x355c198406f8212 0x222c1ae82b113e6 0x22244eb82470bc6) (w 0x1a4c807888d1512 0x223c30482731516 0x32c421806f10b2 0x7c2037c3a7075a)) (q (w 0x8ac652837d0312 0x1e6c0aa885e8197 0x1f6402b89ad08be 0x21ac3fc81651bd6) (w 0x1c6439f86c319ba 0x3bdc3bb873d0e46 0xf0c2c688e70e9a 0x12c43485a30422))))))) (q (q (q (q (q (q (w 0x225c3ec405780de 0xf14770879b0926 0x12c434886b02aa 0x2cec1858aba8213) (w 0x1ddc02b810910be 0x1c8c3a6875b1dee 0xf0c2c6873d11ce 0x2d54434885d0b46)) (q (w 0x1fec025885b10ae 0xb0c108822b0196 0x15e2c38a69194a 0x426196862d14b5) (w 0x161c308806110bd 0x14fc226417f8096 0x394a11ec86b02fe 0x12843428e230ba2))) (q (q (w 0x37d42978659154e 0x1c304853f078a 0x117c2d181088617 0x1f646c78a4e8213) (w 0x4240e981e7051e 0x21a442b885f1676 0x15fa196c85d0096 0x33ac664833188c6)) (q (w 0x352471488ed0eee 0xcb4185807d026e 0x216c02b8611000e 0x29a45a182c310ae) (w 0x21a42d186090b0e 0x4de4358fdf0096 0x281c0aa88090f35 0x14fc3dd87d9038a)))) (q (q (q (w 0x5fc0b2898b0302 0xf0c09b87fb047a 0x215c4348fdf10ba 0xb0c025886b10b6) (w 0x4de2c38a69194a 0x18443a484550e19 0xac4040858714d2 0x32947c1837c82ff)) (q (w 0x3cd42538de8847b 0xb0c545817f047a 0x178c3a386110efe 0x29a44d1840513ae) (w 0x4dc13982a70b0e 0xc20bfc0570c12 0x1df45458b2909ce 0x224c448823d1e6a))) (q (q (w 0x1d1c71f82c31f56 0xac44eb85e3185e 0xc63048273054e 0xdf434b90ad0fc5) (w 0x228404f80a30786 0xc43a4845f0e8a 0x101404082b102fe 0x1d1c61782a70bc6)) (q (w 0x9cc4eb89a31c7e 0x18246528057026e 0xb0c2c38a690c22 0x22e411188728063) (w 0x15cc0a1848e80af 0x2bfc0aa8163019a 0x2e0c00440cd8aaa 0xc48128618826f))))) (q (q (q (q (w 0xac40d686bf144e 0x1d1c15385e30102 0x18240b6827313ae 0x99c433416394d2) (w 0xcec138838682ff 0xac447e833f066a 0x9cc3a382a70102 0x1824116829709ea)) (q (w 0x168471e42718cae 0xef4828859d0d7e 0x9c4503885b0eee 0x69432b84f5045a) (w 0xc2e304829702da 0xc2c0b6803110c9 0xcb40658162865b 0x58e0bf830b14d2))) (q (q (w 0x58c185c9990705 0x203a0b1c0cb04e6 0x5fc38681891a82 0xb6c068823d06fa) (w 0x1afc38b81631e6a 0xa9c0408405035a 0x32c13987471346 0x346652860902da)) (q (w 0x21940b6803102fd 0x20422a87d282c7 0x5fe46b82ad0c4a 0xf0c3bb80851005) (w 0x3f7c0bf885d05b6 0x58c4b185e7080a 0x12c42d886b10ca 0x18240b68a6901a2)))) (q (q (q (w 0x1b4476e40d1a01e 0xd3c1a886990d9a 0x3ad414f817f84f6 0x1fe415e9055127a) (w 0x2cb211ecfbd10c2 0xcb614f82111e26 0x179c19682b10a61 0x1b7c379823d10ce)) (q (w 0x3ef40d686bf11d2 0x12c42b886b10d2 0x5b4161831f034a 0x195c2c380d10036) (w 0x190c0a9423d8c0a 0x16fc69e8c291046 0x31dc33e867f14d2 0xcd643586510b26))) (q (q (w 0x2e3c33b85b50b39 0x19545b083db187e 0xf444a5851e86bb 0x127c41984d70246) (w 0x1954270818917fe 0x1af431780dc86fb 0x59480d81ad0352 0xd3429e8d39019e)) (q (w 0x1fbc43588d50a3e 0x168430288310f62 0x406c2a0857681bb 0xd345f886bd035e) (w 0x16e459188d50a3e 0x168404a80dd02a6 0x4b42ce801b0f62 0x1fbc42a810b13de)))))) (q (q (q (q (q (w 0x319461f8499171e 0x26345b083db18b2 0x227c302865510d6 0x21aa06ec4e1017e) (w 0x22e206ec0dd13c6 0x2f6c4a5801b2076 0xf4446987b10fde 0x1e3c091813319e2)) (q (w 0x20cc29a84d710aa 0x2ffc24f8ed706fa 0x374003800b0312 0x21ac32a80bf113e) (w 0x2c0c1ef40dd89c2 0x1ec21bec03509a2 0x14bc45c87ef0ec2 0x103c69c8139025a))) (q (q (w 0x126424f8153131a 0xe1c75c851e874f 0x135c29686511296 0xdf42d4889f074e) (w 0x1dfc00d88d309c2 0xdf643580dd14d2 0x1ec41a683690649 0xe1c46a87531d72)) (q (w 0x6c10c88d30ca2 0x233c4358a690efe 0x73445c43698216 0x98c2c286b92082) (w 0x1fbc3d88095070e 0x21ac4c68139025a 0x146c80d43a98216 0xef420288b90b86)))) (q (q (q (w 0x14cc3d887ef2076 0x48c099853509ae 0xda41d48bff093e 0xdf41d88b9f113e) (w 0x86446984e10216 0x21ac534877f0036 0xda642a80dd119e 0x3a8c04081bf0fdd)) (q (w 0x1cf435387190542 0x23541318a130e7e 0xef43288387080a 0x136426d8533113e) (w 0x234c46784e11606 0x374534877f0036 0x1d4c314437d90d6 0x27432882a10f1a))) (q (q (w 0x6fc26e82630102 0x234c2708d97070e 0x29a43bf801b0432 0x215406e88cf10d6) (w 0x1e3432388b88757 0xd34231845f0f62 0x1c643a688f50326 0xa84370890f0d4e)) (q (w 0xe1c46a875304c6 0x6c10c88d30ca2 0x233c4358a690efe 0x3efc4f382a08327) (w 0x249413188b90a6a 0x103c68c8d390a5e 0x64c26e83d302a6 0x13841d587ef012a))))) (q (q (q (q (w 0x8641be849911a6 0x21ac534877f0036 0xeae42a80dd119e 0xeb61eb845109b9) (w 0x127c4c683ab113e 0x864270836906fa 0x21ac534877f0036 0xda642a80dd119e)) (q (w 0x2e7c2098faf0f69 0xfc7ce437d8c0e 0x31bc48187b10f1a 0x3fec84c43ab8f9e) (w 0x1e3421d869109ba 0xafc2ef8d2d0852 0xa8414f82630562 0xedc1d586bf0dbe))) (q (q (w 0x233c10c8a6909c2 0xf4c0a943b381ba 0x1a4426d84dd0932 0x234c27083b317de) (w 0x6c1be889f012a 0x21ac06e8a690efe 0x200c2b88c6a8767 0x149c29284d9077a)) (q (w 0x59427083b3080a 0x227c04a818902fa 0x29a43bf801b06fa 0x21ac0c387ef01ba) (w 0x1d4c19f8a028767 0x1d7c2c589b30b42 0x1ec435e86352036 0x42c09681b10f16)))) (q (q (q (w 0xdf444f80950766 0x6240c3898d0fde 0x8641b4816502fa 0x21ac469877f0036) (w 0x3744678a6909c2 0xcfc19a41b190aa 0x406c38089b311aa 0x3cf43d88219113e)) (q (w 0xd4016812d0036 0x233c270810b13de 0x61c3f7817d01ba 0x2964401433590d6) (w 0x98c2f084050a4e 0x6b435f86df0542 0xda60b28219012a 0x136426d85951059))) (q (q (w 0x268c5ee852705aa 0x31aa16ac5fd04e6 0x126409043b38e26 0xf5c209812189b2) (w 0x6c1d98369113e 0x61c3f7833505aa 0x233c270886b02fa 0x29a461485fd10aa)) (q (w 0xbdc47f433581ba 0x1ec45e5887f0dce 0x10ee04a82a10e02 0x10fe0e98bcb10fd) (w 0xecc4c888b90a3e 0xe1c46a82630876 0x21ac69e84dd0ca2 0xeb444f8a691852)))))))) (q (q (q (q (q (q (w 0x233c10c84e1066a 0x253a21dc85501ba 0xecc45c878308aa 0x15144a583870ba2) (w 0x126429684db0a66 0x25421d83d302a6 0x3745348c2910d6 0x138419a83ad113e)) (q (w 0x10ee0dc87ee875b 0x26ca1d6c335075a 0x147a235c1cb068e 0xeb409688310e26) (w 0x263419a8c930036 0x6c461485fd10d6 0x21aa19ac0dd14d2 0x312461043ad9c72))) (q (q (w 0x13841d684d907be 0x2c0c00380dd0bfa 0x21ac0c4849f0a66 0x11ee649801a875b) (w 0x278c0d883ad0669 0xd8428f41b190d6 0x34e42f88009026e 0x395c0a98a41081e)) (q (w 0x2e845b084dd0932 0x21ac639898d027a 0x13840d88ed70cb2 0x30a419788fc866b) (w 0x395c0a98095067e 0x34426e84990036 0x71409e8ba116c2 0x61c3e7898d0fde)))) (q (q (q (w 0xcd40b2817d0316 0x196476b887f113e 0x29a40d882c302da 0x37643584e101ba) (w 0x21fc197810d1efd 0x1b7c3798c3d0586 0x2540d686bf11d2 0x71409e80d10036)) (q (w 0x61c3e7898d0fde 0x5940be81890316 0xb0c43f865910d6 0x2352068c16d113e) (w 0x9dc1a9838b0282 0x4f4097898d0f62 0x39dc06882c310fe 0x7ca086c86b067e))) (q (q (w 0x6c613b826d11b6 0x39dc086833b0a1a 0x21ac0688659067e 0x127c09a8832821b) (w 0x30f44694335967a 0x21fc28682630192 0x4340b6889f0586 0x15da086c65901a2)) (q (w 0x123e24c83ad9072 0x22e4280851b0a82 0x73c0e987b10f1a 0x69408684650396) (w 0x436161887f10d6 0x34408683f30fdd 0x34643580d108f6 0x3efc3d8870111a9))))) (q (q (q (q (w 0x19d422484f90432 0x18245b088cf0036 0x34442a86910c0a 0x5f4209889f081e) (w 0x10640c4898d0a4e 0x43643581870fde 0x1ec4224812d06d1 0x227c20782190e02)) (q (w 0xb5400d43f38826 0x1ec41f98449025a 0xbdc2fd87c30766 0x233c2ed88d50412) (w 0x15e43288c250706 0x103c06888550caa 0x4340b28d950fde 0x6244c6817d0f9e))) (q (q (w 0x297a086c41910d6 0xb5635e862f1202 0x235404a89b50352 0x13e400d8fbf0f62) (w 0x2d843a386750892 0x26340868acd1816 0x5940be81890a4e 0x103c068885501ba)) (q (w 0x1fbc209889f0832 0x21ac1c3886b1b2a 0x30f413085fa821b 0x21ac0868ae701a2) (w 0x31bc16a87c28353 0x5f40c387cf0fde 0x355a16ac86b02ca 0x186400d82b10c12)))) (q (q (q (w 0x1cbc59b8a27012a 0x22e47df8e0b08be 0x1ec2248c7ef02ca 0x2dcc46a82d50d9e) (w 0x26343da889f0922 0x30ec067852f210e 0x17a4214843711a6 0x178c068885501ba)) (q (w 0x21ac0868a9115ce 0x12463488148886f 0x43608684370352 0xda444f83d70241) (w 0xecc3d88449025a 0x215406e817d05aa 0x7cc139801b01a2 0x233c08682771522))) (q (q (w 0x21ac2bc8bef0caa 0x25d2090c65111aa 0x10fc3d841a98e26 0x150445c89550aca) (w 0x1b84352897b0352 0x14d444f80950542 0x374090852f08a2 0x15e45f7826d04c6)) (q (w 0x6c32a88cf0432 0x2154435810d04e6 0x4e40dc412181a2 0x4843f781870353) (w 0x21ac13b8a9103e6 0x1b92090c693021a 0xda648985650c5e 0xece1a6810f039a)))))) (q (w 0x13743d882d50751 0x12640a983d3076a 0x34442a80dd16c2 0x9dc0f982730036) (w 0x21bc10d10d6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53337727782236466855428567070469783581),(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,14362787926),(11,11806758476516061282336),(13,1425454),(14,74960485185573317100970048),(15,113811534536858),(16,8377647825138995449960361045000223),(17,9335174015815440072885),(24,927842140297240679),(29,1139540460647653546),(30,1139532212229767201),(37,2039994),(38,128102769434758),(40,71946493676246668789299004826024402958),(41,389297484450782980684600217586529355317254),(42,11143175519600959127590),(43,1008923976825307200),(48,9150666050926625734753),(51,14161666199),(53,76171477198164484301406356),(54,9335137993064527020204),(55,67),(57,7121154867514808877195),(58,123709487816849),(62,1523869),(73,12214255649),(75,8377244298097395011658538738245649),(76,995394484165582994),(77,1071962826737049773),(84,67706930236360894014677025),(85,7121285485648099352722),(86,13892796558),(89,1115169304938936697450249158450196148132208655),(94,927837191354318991),(95,127008090284239),(96,1112507318345924655),(99,1040445325121503367),(100,279798327561762288056119066655),(101,1017916332405285031),(102,139103321694361),(103,120960037904541),(104,16913195191),(106,13893181582),(110,16913195097),(112,708186330525489717430808944659),(114,34154552728566677006180377),(115,1008911880117420065),(118,1121512319182250137),(123,96768768483467),(125,1035928528602734689),(127,64383048328715367900954771),(128,14362001441),(131,8154402232967904018479),(132,299615645461932316532146823200),(134,16913195178),(144,1135037962411147466),(152,824252750724522122),(155,9187320822455069933703),(159,132504104542361),(160,1121499123834839191),(161,132506251927705),(162,7932879158553416450186),(164,1112519964274278570),(166,123708548259985),(167,616559127075475008566062153874),(168,41210733378186127722210277296003301398),(169,14228750536),(170,139103321661585),(171,2089303614924388980454844436455438),(172,6789163011584847675527),(177,1080990366889861295),(181,19948530528354027813552134),(182,1695927),(191,20106642489634080200457628971310571554),(199,14564114486),(201,5111778835043663572200751949602830),(203,16980517037),(204,121508115734677),(211,1008911879848075288),(212,118208171556999),(216,74355837817346209843830930),(217,71939093122386155447443598),(218,12953395353),(219,9150593972439249518625),(224,837753095789469725),(238,837755302262349857),(239,1040453024387555530),(241,1008911882130685985),(244,1121502421631352862),(247,247723820377620494),(248,91819019944070),(249,94018043199622),(250,98416089710726),(251,124804368777350),(253,14905419600110310195234),(254,92918531571846),(255,95117554827398),(256,99515601338502),(259,15168299178),(261,8855365002463449587776),(262,139104932602037),(263,1139547057717338269),(265,86743637538542289527496718),(266,2089335797133173826439968242941962),(269,1080966174814380079),(270,130857051201611),(271,10847144912192706764806),(272,1085468127255675049),(273,139102583791803),(274,16980541549),(276,5030631863352923613366808732680338),(279,1013429227600076998),(281,1071967771787608198),(282,1035927981531660455),(283,13892771987),(284,1035927981128999046),(286,8523233532191965437978),(288,1139543212379611305),(289,557129541675814602756499693591),(290,2271889873847502041422045460684834),(291,1139543212044017839),(292,106115020251312),(293,8296213649545309759541139105619982),(295,1396146123604934675),(297,477896845173195353846318374943),(299,6789199049178161004692),(300,102815478431790),(302,9150634504838647824564),(303,136355549880457),(304,102816552427690),(306,163830185680906),(307,1080966727188471920),(308,1080966171660525647),(309,842273746907775115),(311,44131105699797613446176797),(312,69822365989283343435554842),(316,837765199746654367),(318,24846642993039092099235815724867576661325478240270),(320,139104395993289),(321,136355885244601),(322,1040449725315334291),(324,118211392954503),(326,826974172819597133426425659462),(327,1008911882130784289),(328,62871669594184056575180936),(329,134702188298408),(330,130302598029450),(332,1013428126544494616),(333,11142342363015744405542),(338,3914950763908924189811467533164577),(340,18777373921610477701906416211834716191),(347,122105197422654854925770786),(352,12550791195),(353,1581239),(354,12987016787981905428497),(360,1945599024791339022),(362,9297857137618215952409),(368,1139547611097301070),(373,76473708761167727529672848),(374,8855301948225745174700),(375,911198830801286066893874798640),(376,1080969475564880016),(377,6789194545579405934697),(378,12550660142),(385,100067639189650),(386,711652313672458273),(387,102266796662930),(389,8892172917275381547174),(390,123314603015258981840576578),(392,837765748629913753),(395,106114416025739),(396,9335137991967364071457),(397,2398324453952106733582),(398,76472159018477359643090959),(405,117660294832267),(406,6125914172320513170370899967598606),(407,1135039060378001455),(408,34155991682700714220716049),(409,6752323580377926148246),(410,7933027793835337662611),(412,7637740263871517638790),(417,123617129618052973334986786),(421,932347937874485393),(426,139104395862223),(427,299615645498780756036223762457),(428,1121499123834855559),(429,711654513233231905),(430,596759038545189020721789091975),(431,12953485483),(436,299610809352784938402857615382),(439,609131789255712079714479849502),(441,15101026461),(443,12986944724889504055321),(444,1013393482733314071),(445,11806208971939372072977),(446,1135039062660997255),(448,869297544366342297),(456,102265252962438),(462,67705675727151245697269793),(467,343040353138776339720598099101156859371567),(468,2810220601980619718714384027873112743991435302),(469,3189349603909191558522113879457154437740748826),(470,1013430876934668433),(471,127007485976711),(473,36573585126072380108824601),(474,1108003719323263111),(476,139102651064474),(477,139103322177743),(479,869290945954390046),(482,139103322128538),(483,589327770461642793920592470030),(484,139104597139627),(487,959382729375531144),(494,1135044011805515977),(496,9076870067984570851494),(498,61146921975065661993044060364001869858),(499,7932964726946336424000),(501,12987016787981905813536),(502,139103053217825),(504,7932964730245274017856),(505,23021304884291332922489921209909389554748087336991),(510,12987485171139580911648),(512,9076843046386672459942),(516,181424519471114),(517,123709421117645),(518,118209245339783),(520,120960037904523),(523,139103322218696),(527,136904298438801),(528,123709018407069),(529,32946918298133546993516578),(530,120960843432138),(531,1139534415548588247),(532,14027432106),(533,121510599155912),(534,163834547757066),(535,75264709082523609068650641),(536,8265109706363072757856),(538,8117522270465593417882),(539,41875671934263857091654701641221398566),(540,8523229028602338467990),(541,138548801093662),(547,8782530966338704681682979587874833),(548,119311441690777),(550,15101296794),(556,8855365002462174257199),(557,8855405529915917942896),(558,1116998273187889209),(562,968374535803076641),(565,195614173281012359341489201174),(566,1657439569421631592),(567,123708950913169),(568,123709286916303),(569,869296444452053131),(573,12550619182),(574,9335174016365330169934),(575,58034195383254618657267743),(576,67705601940171652054917151),(577,1139542112129786043),(582,596759038729692485308101558416),(583,8302025743849005670545),(584,135804116091050),(587,247614305056154502556540813318),(594,1008911880117485601),(595,1080969475833340048),(596,1139532212364083233),(597,139104060268699),(600,8264852999535111446558),(601,1843386),(602,8265006119717513207839),(604,475417035532276995045563179055),(610,337600986290238424101368404097590279389319),(614,16980353224),(618,9113587888804125139090),(636,136903762043084),(637,76473671750587090317426830),(639,136904298930378),(644,1040455773166624934),(645,139103322185881),(647,9335174030106943537182),(651,60149335686491133622616095),(652,6899897528568952078476),(654,819754099772031030),(661,1013425378637856907),(674,14832697501),(678,1589806406348177440),(679,7933045819780329840787),(680,1008924524702474336),(681,1013396787845799966),(685,139104396001435),(687,100615985512595),(688,9150296712870456139806),(693,9335169526510940274862),(694,1139534415347245265),(700,16577749207),(703,34155991687204313848086545),(704,842259452249923724),(705,1139531664017686696),(706,623994320957467278895028101142),(708,1008924524231794712),(712,8781717648759559110798),(714,1112498521582665895),(715,123709487775768),(716,5030646720749273539746773452537990),(717,9150449851753615007760),(722,130857051963435),(723,2454431560583041301546289728946210),(724,113812876869786),(725,16980295885),(726,106115422691473),(727,931039717331005828323848421448),(728,297137347494716231541116469282),(729,1085494515534741673),(731,15101305018),(733,102816082632846),(734,299615645461887276137289482254),(737,23879015370789649801011222),(738,9076766460451847790727),(739,1117024664621220008),(742,257522661221303457866307723295),(743,626472924366146531271154008233),(756,16174915754),(757,64986662602727998372716577),(761,76473745650164371560243383),(762,67706930159792552986853409),(763,8486213898727913283599),(764,9076766470348458893447),(765,1135039063399170220),(769,1085463728604979342),(775,837765748629913746),(783,124258706907275),(785,1085498367181193392),(789,8855301933380123099169),(793,34155954825249060334985233),(802,12953477291),(803,15100747921),(804,1139547061006008500),(805,136355885252788),(806,138554908508340),(814,34155991682703462462791694),(815,111225640025567413313937456),(820,108202661276645097285771311),(822,972877035583225992),(823,1679546),(824,1135043460573347929),(825,11806208971939439173661),(826,123709622509772),(827,118211661627592),(829,1121528812259319953),(833,7600878292668978028559),(835,16980517089),(842,14351864145614343323654),(843,1008911880251736097),(844,14315123789751604543522),(845,14942159955973048975366),(846,15089733908562725388294),(847,136904298930380),(848,1108013067184693287),(849,1117015867454496920),(850,3514655),(851,3547439),(852,1860017436120989718),(853,6774933944245207009745702155051039),(854,13577348635934797389872),(855,3481873),(856,12550791327),(857,3547409),(858,3514649),(859,1040449722094108819),(860,14206428078128464511811598),(861,34155991763780352463994912),(864,1121530462063755417),(865,3547423),(866,34155991763778151360233489),(867,14647165183078376472610),(868,136352395329688),(869,1040434330005020807),(872,3186987),(874,14647165200672710262850),(877,213864340357195),(879,3481903),(881,34155991687194967395319822),(882,1589801458478759958),(883,299601136580997818180438376462),(884,8855148809891133005857),(886,3547447),(887,34155991687204313848209440),(893,3547457),(894,14942313105852063088706),(895,13577312604387052888081),(897,711649014735487006),(898,1035908187906162790),(899,15052993570294320398402),(900,1080944184179867760),(901,871584749544235018415329902624),(905,132506252402892),(907,3481935),(908,3514703),(910,3383639),(911,58035339139943329654644769),(913,3514711),(915,132505379938449),(916,702641815480746012),(920,3023201),(921,1116972981198831736),(923,13577312604387119996975),(924,299615645461855750389538013198),(925,16980385965),(928,15168299147),(930,1080987069696835665),(931,102816082608270),(932,34156139261164601313984526),(933,8154379716068944035988),(936,9150296712869919252510),(937,1135043460975173737),(940,98968060395688),(942,1896081971361808440),(943,3449191),(946,9076834028190153687187),(947,1445717610041311280),(948,3383631),(949,123709622419609),(950,37221467107853044957138850601087918112),(952,544983387359043609),(953,139103322144968),(959,1135039062660833455),(962,8855504605810728960144),(965,16624574865262352122691598),(969,9335174029561080242357),(970,18777373921608059924054163248659177506),(971,9335169523761758765236),(977,1139547610761756872),(979,67707778714529591104512096),(980,463020706561940834398324834318),(986,13960339591),(993,36572035410387666330664985),(995,14832836817),(998,9150404801458388541468),(1001,24181431311140196295327758),(1002,1085491220020134100),(1011,136903761952921),(1016,8154433776309922652310),(1017,463043376060961994285355622414),(1019,819735405792378934),(1021,102264380407942),(1023,864771402066083904),(1025,23879015370781403396653070),(1027,927821796849270862),(1029,1117025214175822006),(1031,1008886590141939808),(1032,279794095952418220234122723353),(1033,139104395853993),(1035,139103053611165),(1037,1040449725315334286),(1039,1022417731398590602),(1041,138550546104488),(1042,114912522731674),(1043,139102315430088),(1044,139102315413658),(1047,11806758416042317692960),(1048,16712057047),(1049,1040449725516693654),(1051,16443252917),(1052,123709286916241),(1053,9150512907648506642489),(1054,1008893188419747873),(1059,6775141882200729405055887107940362),(1062,123709890896079),(1073,1139547610493132953),(1083,102816082550923),(1099,12618117929806504124441),(1106,2398328957002448101393),(1112,1121502422503882887),(1118,61056435924611024069853206),(1120,8781460923787441963176),(1122,842273747646120104),(1124,123709890961623),(1132,1945617168411000880),(1133,74355837817346209910939783),(1135,9076793497994342793366),(1136,1139513522142937256),(1137,911181903773496907051444265040),(1138,11142342353119804121105),(1139,3383655),(1140,3383583),(1141,2629919),(1142,139103322079385),(1143,16174817453),(1144,9150621011627119288416),(1145,9150621011629736509529),(1146,15938531872421481742374),(1147,1040450275608043655),(1148,12987052816778589241376),(1149,58035339135439730027274273),(1150,19647110820264355939172366),(1151,11179569179656989171726),(1152,3449209),(1154,299616552525263421529146122272),(1155,26297162157928485549760526),(1156,16980385945),(1157,9150593986187708997784),(1158,123705595469969),(1159,3383599),(1160,26599578134303431016497166),(1162,299615645461932312132623532057),(1163,15839371434),(1164,12986944725439260139551),(1165,113652235457529602693070886),(1166,2892063),(1167,279803768576604364068803043350),(1168,98967590625448),(1169,41210936217137444710276021427191939102),(1172,14765670607),(1173,34156139256653302219358225),(1174,9335020891779043483802),(1175,8855256894083166822423),(1176,116562259992721),(1177,139102986526891),(1178,11142297321521979711530),(1179,255044967790932804960025493521),(1180,3023151),(1182,11806425149669892284448),(1183,5350195369497797992497),(1184,12953518129),(1185,113810125037703),(1186,8301976199303757439023),(1188,1008911880251637793),(1189,15101305032),(1190,968374535870169230),(1191,63472184558449734371762190),(1192,1108003719860527254),(1193,14508844018487257410519054),(1195,255044967754003262176997064721),(1196,121508920557632),(1197,139104396050640),(1198,1085473625149415595),(1199,123709890822301),(1201,1139543212849643722),(1202,19647258394216945615552526),(1203,1121498023584948377),(1204,1139541563112169659),(1205,118208171557017),(1206,118208171548814),(1207,547222695745580433061920735368),(1209,113811198828691),(1211,100954604024632839628259342),(1212,123709823811729),(1213,3514721),(1214,2892097),(1215,626461135862990148017496252430),(1216,16175079577),(1217,2744623),(1218,3449143),(1219,1292586425543950368),(1220,7637726759670443630735),(1222,138548264124550),(1223,837756952402681990),(1224,15100780698),(1225,98967926169768),(1226,8781618569567756492935),(1227,1040449725382910154),(1228,72844680538322124993282214),(1229,869296444452053127),(1230,139102986444973),(1231,9187446939189165613191),(1232,16980517040),(1233,124258371461295),(1234,124258706997422),(1235,8301989711202151415872),(1236,3383607),(1237,240186664156269352916145717279),(1239,1134993977180282895),(1240,14564319436),(1241,195611453197918226425913270294),(1242,86441110935733452277014553),(1243,3449175),(1244,2810143),(1245,16980517081),(1246,123708816728209),(1247,2547999),(1248,1008911879848984609),(1249,139101778436253),(1250,12953444525),(1251,123709554925713),(1252,1008911880251703329),(1253,7933018772341022417032),(1254,103367622153040725921095702),(1255,9150593972441799458873),(1256,113812004135051),(1257,1135013221050490926),(1258,14315123807345938333762),(1259,129757540212911),(1260,139104932995265),(1261,51512615428902368443526764086327394335),(1262,63474287563835883835883534),(1263,87421711753363),(1264,102815008759955),(1265,1532043),(1266,1139522318705803434),(1268,106114617425950),(1269,102815008735374),(1270,1108004270018576531),(1271,102816082485383),(1272,7932924192900087103622),(1274,16980582613),(1275,19647258394225192422604814),(1276,14429708435),(1277,12282224787),(1279,34155733468823776454246414),(1280,1121523865061089449),(1284,864778000343892001),(1285,26599578080260235488075790),(1286,16980386008),(1287,16980516913),(1288,1040432130981970062),(1289,13208413754460270542886),(1290,19647110820264355939139598),(1291,8855301933373747224606),(1292,96723400707105666021908512),(1293,14508844000472858901004302),(1294,139102315061402),(1295,74962293218737005958398120),(1296,16175128791),(1297,9076640358562769608851),(1298,132506655056079),(1299,3481969),(1303,1121496924475826326),(1305,972895731307823254),(1308,8781618566818641854599),(1309,65289669010057027776749704),(1311,824254950284402785),(1312,102816753819802),(1314,9150666047630171045977),(1315,130855441088621),(1317,135797739929686),(1318,19647258394225192691040270),(1321,1116976274834137143),(1322,34155069282441684479819793),(1327,13872496542762075086873),(1328,1112502365711941710),(1329,1139543212849643727),(1331,13208332681418425950255),(1332,1884387),(1333,113810125013127),(1334,139104597278829),(1335,130857051578507),(1336,1121499123901980838),(1340,16712081591),(1341,139104396001450),(1342,139096073543773),(1344,139104597450972),(1345,9150449851754554531870),(1346,10671497355),(1347,16712130787),(1349,16712057015),(1352,118211057508499),(1355,279794095952431733781381193750),(1357,139102986346675),(1358,120960373448851),(1360,136355885252787),(1362,1112507319017750679),(1363,134704537428114),(1364,1139531664219070610),(1365,16980344941),(1366,1085497268072161425),(1367,932356186829086879),(1368,102816283967647),(1369,1080977169931051089),(1372,87421241376814),(1373,113643491678320666228826199),(1374,1080959577744744497),(1376,1116998270905163831),(1377,74357424376962983069401231),(1378,74357424376962983069401222),(1379,1040449725315760270),(1381,74357535102466720739754139),(1382,1108003719927357575),(1383,463043376061025054576750100511),(1384,87421241942158),(1388,134704738697353),(1390,74356022203704008348475417),(1394,1116998273120706712),(1395,15839346858),(1396,623997044508981743849622405320),(1398,10588822942266880737311),(1399,279794095989347741577211330592),(1400,1532063),(1401,12987052816778924843040),(1402,74357424232830200660017286),(1404,9298280544712330510548),(1405,87421510361227),(1406,15101264077),(1407,15101296841),(1408,71946493708433412669367604883407241247),(1409,14094557338),(1411,29319698112943136233275424),(1412,16980222106),(1413,13960339654),(1414,12986944727638752886809),(1417,1108003719927636118),(1418,6715263390866586460175),(1420,26599578134303431016529942),(1421,1860050973440532502),(1423,132504104689839),(1424,123709823754385),(1425,9076870067984033980582),(1426,16926990841650492131688462),(1427,12550815903),(1429,100615985504398),(1434,1292586425275514912),(1435,29319698112917294823981070),(1437,1117015867253014617),(1441,139104194674893),(1442,1139541562776740045),(1444,29319698112917294823981078),(1445,13577312604388730871887),(1446,12987052816778052313120),(1447,1076461478293586070),(1449,1107986124989735047),(1451,6789090952341408063623),(1452,15101247693),(1454,7932928700348475007112),(1455,29319845686869884500394006),(1456,1108004270019068039),(1458,8486367051903113371681),(1459,1040428282691068039),(1460,34156139369260888311283782),(1462,824256599686324359),(1464,111225344855148633803726895),(1466,100949475365906288218857486),(1467,10551929453568162258970),(1469,1107986125526737046),(1472,8781690634856966840489),(1473,1121499123834757255),(1474,100616522227758),(1476,1080992019110232231),(1478,8486470650642897944723),(1481,11437373169657520209951),(1482,12550815901),(1484,123709354033359),(1486,100949475365906288218857546),(1488,972895730502393991),(1490,299615645461891771489036132384),(1492,1504311682318065678),(1493,96718234826095207838384153),(1494,123709555384477),(1495,4888650045273050160963861810184224),(1497,1540347076943732806),(1498,34155069322960886986653713),(1500,14764630043),(1501,1049465170840576134),(1504,1540278906014392339),(1506,34156139369251542462447686),(1507,1116992773347090489),(1508,2015439),(1510,7969817691493336531089),(1512,9298240007917235052746),(1513,1040433780786192519),(1514,827018303150502081075037265934),(1515,9298280541963484332243),(1516,1657454962584387664),(1517,102816284008602),(1518,8781442908838840983698),(1521,15201256648396795215928),(1522,626464155262989654142744985622),(1523,15973802167),(1524,16175128759),(1525,15532703509395867631641),(1526,118208171483271),(1528,15532703502796717482006),(1529,12550660246),(1530,34154552733070276633559054),(1532,931024605758134528723592339478),(1533,16980517084),(1535,120960708993171),(1536,534855084482648927517646463110),(1539,12550619187),(1543,95662813470735),(1546,8597155617034575487126),(1547,1892567),(1548,9335169523761221689498),(1552,1085498367919333575),(1554,102816552485034),(1555,10671595670),(1556,16175087821),(1559,12550750365),(1560,36574286124867380379582496),(1561,139104395927753),(1563,279803768244540444497489870862),(1564,14765252747),(1565,14765482123),(1566,2015473),(1567,1040450275608019079),(1568,871577493332486215196691660830),(1571,120960373448843),(1574,1504313881341321230),(1575,2072781),(1576,130306893562027),(1577,16711999663),(1578,2040039),(1584,1085498367649914929),(1587,9076635854412245549202),(1588,74357461139831894129655943),(1589,1135030261868929055),(1590,968376734893449369),(1593,12550619275),(1594,136902151110809),(1596,13577312604388730609711),(1597,16980345005),(1599,16711606447),(1600,9187586561773535764633),(1601,255041945144283810672975011862),(1602,139104932823221),(1604,1085463728873529489),(1606,1121530462130856089),(1608,1008911882130751521),(1609,12550791322),(1611,968374536809668746),(1614,8264852999535111446559),(1617,14765605011),(1618,15168037003),(1621,123616834470152191827386402),(1622,16443416783),(1625,13557522579),(1627,29319698112943136232964110),(1630,106114684625049),(1632,8781690624962771632329),(1633,10551929453568162258958),(1634,106114214731921),(1635,12953493657),(1636,1116994972370346041),(1637,12953428113),(1638,9150593972440189042721),(1639,120956816351372),(1640,16913186955),(1645,136355885244596),(1647,16174817455),(1649,9150666030035837517881),(1652,41210936217157393979016444960349552672),(1653,702645114417717281),(1654,1040432681274695830),(1656,98416425255046),(1658,8782892480194392264016174996783118),(1659,8781438389294415822982),(1661,67707557569739948162424879),(1663,118210050646163),(1665,968361341193633816),(1666,102266662387880),(1667,8265069173412978876431),(1668,100615985438855),(1671,11031603344631304355874),(1672,106114617516185),(1673,1108013615867830422),(1674,41210936217151951820151936521968410656),(1675,9076766469798703095958),(1677,116009148244110),(1678,8781668103662005731462),(1679,117661301424274),(1680,130855440588843),(1683,16980287642),(1684,9076838535089926774950),(1687,711647911263723535),(1688,927828394320977935),(1689,13577312602188029493265),(1690,279803768576604378913216659487),(1691,87421443252359),(1693,102815008792726),(1694,132506319282349),(1695,26296202859679909463449614),(1696,12322934001327489499150),(1697,8855364983772758269967),(1699,7600923336362504347663),(1700,837756402579759239),(1701,96217938968711),(1702,96217938993287),(1703,10671562899),(1705,299615645461932311582196629529),(1706,6899902037667010003090),(1707,8781492448984833540251),(1708,12618036865563303231567),(1709,810742502202261534),(1710,9150693080772875026582),(1711,139104865845428),(1712,864790096045736000),(1715,972895730300797075),(1716,842260551761551502),(1718,9113556364152797864000),(1721,8486466157489234174016),(1722,1071958427885191337),(1723,1508759207389298720),(1724,7969898747490334834823),(1725,1139541562776576173),(1726,139103388950701),(1727,1108013067185733798),(1728,102816753819818),(1729,1008893738108371040),(1731,29319845682389375690997777),(1732,139104396050608),(1733,118208171581587),(1740,842274847358926994),(1741,102814673133707),(1743,8855473096552094556231),(1749,136902151053457),(1750,609131789255712092908820824210),(1752,8781442908838773792903),(1754,96722588789153246367678496),(1755,16980541681),(1756,623997044508981743847139074215),(1758,111225640025577860217970735),(1760,7969898747490334834833),(1761,13577943169909817737264),(1762,15101264029),(1763,139104395796656),(1764,139104932954293),(1765,120960373448861),(1767,255041945181199821217651351566),(1768,13960339598),(1772,1116994972370542679),(1777,1117015867252736089),(1778,6752183951195412414550),(1780,9335169525961117302928),(1782,963870386419859479),(1785,123709823844433),(1786,2015407),(1788,1071984816164249742),(1790,102816485163155),(1791,8855364996965891448886),(1796,7600878300365559554063),(1797,12987016787981637378080),(1800,16980574381),(1801,139103322062995),(1802,129757204529307),(1803,1135020365459497041),(1804,968374535870103697),(1805,1135033563759697991),(1807,100615985537171),(1810,100615985512601),(1811,7600743172038122463310),(1812,96217938968721),(1813,9298240007911865663622),(1814,1116991675178483832),(1815,864778000343957537),(1817,1080969473349263407),(1818,10551893412126692392977),(1820,12550594707),(1821,16980476129),(1823,15973671095),(1824,124806650757288),(1827,13872496542763753201720),(1829,124806315171975),(1830,15503909039),(1831,123615100178952994481725446),(1834,102815948316811),(1835,1107994922089635975),(1838,1139547059328016539),(1842,1107986675684991111),(1845,124258371362986),(1854,9076766459352336089223),(1855,8486430102296889712670),(1856,8375664084311025746090),(1857,810742502202212376),(1860,8486430115490425069607),(1863,16175194158),(1865,1008905284121591904),(1866,702645114417979425),(1867,963870386016215063),(1868,1008893188151312417),(1869,932341341542989959),(1870,24181431311148993462222862),(1871,9150620988537844391975),(1872,279803768724178316658479456278),(1873,12322780866295170981919),(1874,100949106358957323512569887),(1876,3367548648892260790728930442054176270729756678),(1882,11806425149670160719904),(1884,968367938397724810),(1886,23878056036510077672480790),(1893,12322888959833724805134),(1896,12550791325),(1897,12550660253),(1900,44131105699797613446176793),(1904,96217939001489),(1906,14765645971),(1910,121509659500714),(1915,13577312602188029632529),(1916,16510754991),(1917,16711688373),(1918,117570471175457090184601610),(1920,797232252337733780),(1923,299615645461932311582263738393),(1925,6288294709540321106910483858055195),(1927,10588894999310626013198),(1931,139104395854000),(1934,14508844018487257410486286),(1937,11142189240628413808657),(1938,11806461178467179749408),(1939,9150512902143969075257),(1941,1071953479478657070),(1942,12550758446),(1943,26296202859679909463449626),(1946,842269348726972551),(1949,3579060206902842753046),(1950,13893157006),(1951,871585959134056316421513338912),(1955,12322861933837510909966),(1956,10551893420373096783894),(1957,86441406191725022686732313),(1958,9335174032858675585177),(1959,75263602025642968384438417),(1963,130857722790027),(1965,11409399883),(1967,279807093454708262015361998880),(1968,34156139369260889183739936),(1969,747778050492341194612722188326),(1972,123314123386407213708361757),(1973,11806208971939774726173),(1975,1693419986250825779),(1976,1896081969482498099),(1978,139102986379445),(1980,163836561031211),(1984,127007485706375),(1985,927844337978490958),(1993,16980517069),(1995,8264983604474263158880),(1998,65289816381322892860866696),(2004,1080962878159519856),(2008,842257802512646278),(2011,837755299107708959),(2013,113648177709826069249294392),(2014,927843788423290895),(2015,1135030262004154401),(2017,12987647368346131365920),(2019,1135030265761964121),(2020,16980386000),(2021,837755302798958625),(2022,842273747645841542),(2023,8855148809893817745441),(2026,74962256293718160435437736),(2028,711654513232846881),(2029,1116998272919207993),(2030,15503843511),(2031,14429905071),(2037,1116994972370608217),(2038,16980516957),(2044,54408008319310178454085665),(2045,1108004270018519175),(2050,1135024764042879065),(2051,871584749913088801011032358944),(2052,8265069192107898028065),(2053,1117010367815549017),(2055,1892535),(2057,1040449725315760209),(2061,1134993977985212441),(2063,135801967935574),(2064,8855473062466562695215),(2067,1135012669682884639),(2071,58034047809302028981575737),(2074,968372336846889098),(2075,9076748446053338235030),(2077,279803768724178321057532600345),(2078,1135013220513423505),(2079,102816619380883),(2080,123709555286161),(2081,842273745968119942),(2083,16926990787607296603275286),(2085,8855364983771751915550),(2089,8855473083357954695207),(2093,195611453197918226425913270297),(2094,71949292918674636214025135938190172182),(2095,8855446047466539458593),(2098,16980517064),(2099,39881383643391652943156538081409073288),(2100,1121528814205796521),(2101,4178651795082777512440015679045646),(2104,1292580927314640918),(2105,255039526407083772286255489046),(2107,74357793392920246273507478),(2108,14508844018487257410486289),(2110,68010047157495888950247560),(2112,1950076232918024206),(2113,42041784819369028507202486142413168672),(2115,120959836577951),(2122,9335137963375833579550),(2129,2015278),(2131,139103322177693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2505256 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14cc0e684c90875 0x22e43d882d51aa6 0x37421b86750892 0x17f446986911522) (w 0x233c10c8607113e 0x9cc00d81210c0a 0x34442a886b021a 0x2547df87a885ab)) (q (w 0xea43f7817d1596 0xf74689810b0272 0x2d8424c815315f2 0x86416a88d509f2) (w 0x181430388cf113e 0x215409086910bfa 0x7cc139801b01a2 0x43443582771522))) (q (q (w 0x247c59088b88243 0x4b42c287b12036 0x6c13180dd0216 0x9dc54881f304e6) (w 0x1fbc090810d10d6 0x3c3c46742d591a6 0x25416a8c3f0756 0x6c13180d110aa)) (q (w 0x9dc54881f304e6 0x4841db810d10d6 0x181c51c42d58fde 0x148c61e82d48753) (w 0x227c5b0816502fa 0x7cc3288ffb0752 0x43443582771522 0xb56435852f210e)))) (q (q (q (w 0x234c1d38c3f15d1 0x9cc00d80d110aa 0x3fec1d4889f0762 0x2a440f98b610a46) (w 0x1944086886b04ee 0x29a216ac12105aa 0x2d8416a8c2917ae 0x21ac13b8a9103e6)) (q (w 0xb563288121021a 0xe9e08685d31061 0x24d21d5c1e51021 0x33c3e743dd9282) (w 0x382c2b181d90a6a 0x22c41ee86e112f6 0x233c10c83ab10fe 0x227c22f88310c0a))) (q (q (w 0x30f446983a706fa 0x13fc28388b90f62 0x215406e865105aa 0x6c136826301a2) (w 0x9dc54881f304e6 0xb56090810d10d6 0x29a4614891b11a5 0xe9e3af89010b0e)) (q (w 0xe9c1d5cc17119d 0xb5446a812101ba 0x8641d541218dba 0x34442a812105ab) (w 0x21ac08682730036 0x34416a88548243 0x21ac08682730036 0x1e345f687ee85ab))))) (q (q (q (q (w 0xea444f8087012a 0x48416a82a10102 0x7cc139801b04c6 0x43443582771522) (w 0x1b9c7b886dc8243 0x64a16ac3490542 0x70c46783f30e26 0xdcc34987cf0caa)) (q (w 0x175c20780d110aa 0x227c139801b012a 0x20c446a878d0826 0x21ac08681210baa) (w 0x385c0e88d76874f 0x1e341d388b91e8e 0x6c04a840501ba 0x227c435810d04e6))) (q (q (w 0xd721d3c1210826 0x8643d888cf0892 0x1a9c36182a1136a 0x167a1aec89f012a) (w 0x84410c88cf0caa 0xba416a887e8757 0x17e4328862511aa 0xeac35c810f0f62)) (q (w 0xd7438d8445077a 0x34d44698cb708aa 0x98c068885501ba 0x175c207840504ee) (w 0x6c04a85d50ba2 0x227c435810d04e6 0x3761d381210826 0x4b401f866d0605)))) (q (q (q (w 0x1ec40be83850892 0x157406e81cd18d6 0x48420780d110d6 0x406a06ec3a7000e) (w 0xeaa16ac1a506e6 0xba635c85c3077a 0x191c3d8824305aa 0x21541d380dd1172)) (q (w 0x175c202826301a2 0x6c04a81a50baa 0x227c435810d04e6 0xba206ec1210826) (w 0xb5445c4243812a 0x90e0878243039a 0xf7c1f786210325 0x153c46f88331776))) (q (q (w 0x127c12187b11d72 0x3744c6818917fe 0x98c0688855012a 0x21ac139801b04ee) (w 0x17442eb840f080a 0x104c44f810d0baa 0x340c0dc40d18242 0x3445f987ee81bb)) (q (w 0x4cc4c6412190d6 0x3443f781210272 0x346435810d04ee 0x287a086c0810379) (w 0x1ddc16d8d891bf2 0x258c209885b010a 0x179c61e8c170af2 0x1824025808101a2)))))) (q (q (q (q (q (w 0x1f1c1f784d88243 0x127c06d868b099a 0x36c415687fb04a2 0x1f46be807f05a6) (w 0x37d42bc86090cde 0x165426c419381a2 0x1e6c1588449055a 0x12a442f8d530d76)) (q (w 0x1a2c29a85b70a42 0x216c04287770326 0x1f404085d90826 0x3f7c41f866f0c12) (w 0x168c0688df50af2 0x12c4348c1710ca 0x4343ec812110ce 0x12a47b0885e8327))) (q (q (w 0x36c41c82438a6a 0xa442d83b90a5e 0x174411c83a91a92 0x1f406882ab055a) (w 0x21a443285a30c12 0x19ca128c5e30096 0x215c22e87570df6 0x94415882d70d5a)) (q (w 0x1eec02588690fb2 0x9462f1886500fa 0x104c22984cf09f5 0x328c709824285d3) (w 0x36c415587fb0ba2 0x2143bb825105a6 0x64c2f182e910b6 0x21946be85a300fe)))) (q (q (q (w 0x37d460b866f0af2 0x21a404080d11fbe 0x219c304807d0096 0x48608687d90242) (w 0x6362978ca30319 0x29a20c9c52111bd 0x3ef420989a5158e 0x484121c0810036)) (q (w 0x2543814121821a 0x1e8c26e847d07a6 0xec3428d5d09f2 0x17542e4848317fe) (w 0x37d434981930036 0x103c090810d01a2 0x33dc60741938826 0x94604088070e06))) (q (q (w 0x13642e88527070d 0xaae06883d30d16 0x1d3430b893f0c29 0x3a242d18a1311ce) (w 0xb4e53088991136 0x2da45e28df30fc5 0x1fa43f587ed0b46 0x178c2f382d3012a)) (q (w 0x6c3458d310102 0xef401b802b0e8e 0x19dc6e584d900fe 0x101404084bb0556) (w 0x35ec3288659081e 0x9440688c1714d2 0x64c348812117fe 0x35a155c10d0826))))) (q (q (q (q (w 0x93601c8235049a 0x34c41268ad90d11 0xe0a169c0810036 0x1fc16985bb0b06) (w 0x131c3458dcb0ba2 0x2ffc12882ab0996 0x104c207810d0102 0x64c3488d7b0cb2)) (q (w 0x3440908c1714d2 0x6c1268d308557 0x34c2169c0811926 0x8e21aec0810522) (w 0xd7400d87470b76 0x1f1c1ff82d30473 0x104c086808109b2 0x148426685250cb2))) (q (q (w 0x35ec155854b00fe 0x305c53481930d22 0xb4e20780d10242 0x8e21d3c5f71d11) (w 0xb4c1e983f507de 0x1964155854b099a 0x2040688c170326 0x104c2078121021a)) (q (w 0x345404a89228327 0x33dc72589a28473 0x932155c6090e8e 0x8141818b95052a) (w 0x17643498659046a 0x4341d48d3114d2 0x64c54882ab0036 0xa401b80810242)))) (q (q (q (w 0x17e44858290846b 0x8d660b8234849b 0x315461e825f0071 0x97e32a83db0b3a) (w 0xa5626783d3104d 0xb4e0a98499104d 0x1a4c14a80390082 0x8d412f8a691686)) (q (w 0x4341d48d3101a2 0x64c54882ab0036 0xd7201cc0810242 0xb4c69889510082) (w 0xea401c8691189e 0x2a44155801b021a 0x4840c989c30102 0x181c68e403981a2))) (q (q (w 0x7dc3818095100e 0x2a44155801b0072 0x20408681210326 0x10654882328073) (w 0x7c44038747181d 0x1582090c0810e06 0x64e68a8239012a 0x1042098e390241)) (q (w 0x61c7d840418072 0xe402081330467 0x8d627983b28083 0x1f643cd853510be) (w 0x48c29683c5107e 0x127c07781350266 0x34402588690ff6 0x4d62ea838a81df))))))) (q (q (q (q (q (q (w 0x201c7c18cf11522 0x4d212fc607012a 0x3c60c48a9101e2 0x97c07882330e05) (w 0x3bc02086090036 0x301c19340418072 0x3c2a078c7e90432 0x2545af8e89180e)) (q (w 0x1cd435386ed01e2 0x341c1ae84550ace 0x14bc29a853f0952 0xe1c13185d51386) (w 0x6c70480270216 0xd479e813913de 0xe4020813d0102 0x3c60688c4f0c0a))) (q (q (w 0x148c1ae87c71b59 0x1c2e5868b026b 0x4b40138139027a 0x6c04080351e7a) (w 0x313c01c804113de 0x3c40be869101a2 0x4d60be81348467 0xfdc176867f0325)) (q (w 0xd7424580d707f2 0x1fc69880811a0e 0x135a06bce2f1a8e 0x120c06b8427091e) (w 0x5f41198261026a 0x17f43028c4f01e2 0x4f400380d10d22 0x6c698812d004e)))) (q (q (q (w 0xd479e813913de 0x3c604080390082 0x3f6c11c90470ac1 0x54410c8e091a8e) (w 0x341c70486550ca2 0x4d459180d6826b 0x9c09e810b0916 0x3f640b280f10066)) (q (w 0x20401a8f3d1a0e 0x5f409c89ef0036 0x115401c8041025a 0x1c55483828067) (w 0x3440208039027a 0x4d62f6891681af 0x35c29281490d25 0x121c01940d781e2))) (q (q (w 0x6c69880270522 0xd479e813913de 0x9b40be80810072 0x13342a3853f01ae) (w 0x1fb2019c0d10082 0x1f7c3f587911aa6 0x11542438b5f02a2 0x53c019896906ba)) (q (w 0x133425485231a0e 0x34429a853f0a8e 0x4b401380070216 0x6c698813d1c12) (w 0xd479e813913de 0x3c404080390082 0x3142013c17d02ca 0x9c345869309a6))))) (q (q (q (q (w 0x3c401c80d101ae 0x1a4c2e88aa4804f 0x9c0788039070e 0x3c44188c188067) (w 0xcc06880270772 0x1a7417d87c2804f 0x8d2019c06f1c9e 0xeb206bc06f1ed2)) (q (w 0x35c42f853f084e 0x54c3bb83e30066 0xee458480850116 0x1f643cd885b0f76) (w 0x218403e8d49107e 0x9c02588690ff2 0x4e401a812d1e7a 0xe40208013027a))) (q (q (w 0x37d2013c08101a2 0x90c30482750292 0xda2019c0270832 0x20fc1a6885f1fd6) (w 0x1e6c29a85b707da 0x4a461c894d0216 0x21a40198185021a 0x9c04080d10096)) (q (w 0x2b9a013c02713c6 0x325c32c8e571a2e 0x62c06882610bde 0x1d4182403384da) (w 0x3fa01ac9c91c5e 0x7243ed40398936 0x106182879d0ef2 0xb1206bc6e51619)))) (q (q (q (w 0x40f2078c1e70a9a 0x2c8433a40ff9996 0x5260b98990821b 0x21aa0a7ced310d5) (w 0x1fbc0e688b905aa 0x2bc4435414f829e 0x1e320a7c14f2036 0x7340e488b900ea)) (q (w 0xe420a8c7ef2036 0x4da0b9c3111a9a 0x2fa441f413786b2 0x48c28389ec8327) (w 0x8ce1608b768393 0x21443d6892f01ad 0xc8c4df81aa81af 0x9b42f78e148473))) (q (q (w 0x2e0c1ac800918f6 0x14fc57988b48487 0x1744346425f8a6a 0x30fc1148d7e8523) (w 0x30ec6f283db0462 0x234c43384cd17fe 0x219a114c6590976 0xa5622d823193c6)) (q (w 0x59420284651005 0x209c1de87eb1b96 0x137c4f584cd1052 0x226c32c8ac31626) (w 0x2acc03f80de8557 0xbb40f28cb7185e 0xffc3d688b50522 0x13f46ae8ae509c2)))))) (q (q (q (q (q (w 0x267c4a88ba1076a 0x1964202840f02a6 0x5b444d82c310f6 0x99c01388d3052a) (w 0x219c17e82311f9a 0x14bc1218e5c8523 0x12641188fcd0522 0x234c43380270556)) (q (w 0x2af2121c16d052a 0xbb403f8cf501be 0x401c1ff8ae50e6a 0x25445d083b50a06) (w 0x13342a388b520be 0x196429a853f0a96 0x99c00d82c310f6 0x8a41f08c3e8523))) (q (q (w 0xa44121860518aa 0xa5432c816d0676 0x8c47e6802711a6 0xcc1c3422990ce) (w 0x89c19487590362 0xc047e682fd0452 0xce43382310cb2 0x98c09a899f0499)) (q (w 0x23fc45282a10f12 0x27ac21387eb0dd2 0xbc148849909ba 0x5b40148acd006e) (w 0x8c401382c310f6 0x234c5ca82670036 0xcdc19f833d0422 0xa5443386590066)))) (q (q (q (w 0x7c40c48334806f 0x99c019833d006e 0x196414a88670462 0x43c235403382da) (w 0x6c60c48866806f 0x70c45a86470f11 0x1f2c3f58fcf038e 0x14cc1e48c248453)) (q (w 0x219c18082ff11a6 0x8a2118c1b101f2 0x6c45ed4229972a 0x2b2121c0f910ce) (w 0x6c40058007016e 0x90e07c8b270486 0x93605685171615 0x2944f542918926))) (q (q (w 0xa560d8903e814b 0x2943f582290521 0x127407981b11262 0x214424f88a901f2) (w 0x2c0c4338243052a 0xd1c06b40a58362 0x19ac3c48f4f0f5a 0x22d482f86931b0e)) (q (w 0x88c2a583c510f6 0x1754149864d0c96 0x14cc1368535096e 0x29444d81b1153a) (w 0x33c407582f710a2 0x8c407c80070016 0x1014454801b05fe 0x1c00590430a66))))) (q (q (q (q (w 0x35e0d8838701f2 0x2b1425b86511541 0x2c6788bff1066 0x35a075c0f9000e) (w 0x29411880eb1926 0x219c0d883850362 0x35e09184da814b 0x1a6a001c06f0005)) (q (w 0x1bc34e40eb80de 0x3e603786d481e7 0x27520d8c06f0df9 0x1bc383422980de) (w 0x90e03786948463 0x169a10ac06f0429 0x1bc727429180de 0xa560378ea88527))) (q (q (w 0x3da2155c06f1df9 0x1bc0b542c180de 0x146037805082d7 0x92a010c06f0041) (w 0x1bc154424b80de 0xb16037830c8553 0x1e52169c06f1601 0x1bc22342d580de)) (q (w 0x6037800085db 0x2ca029c06f00a5 0xb0c6b6406f80de 0xbee0d28c9c8167) (w 0x1ca182c6550801 0xbec25840738016 0xc3638f88fa85f7 0x10ba188c8c9084d)))) (q (q (q (w 0x194432443298ca2 0xcde3488c66866b 0x2dda19dc65718d1 0x1d0219ec11d20e2) (w 0x14bc0ef835994d2 0x11544c3435d882a 0x347a126c24d1986 0xd7620a800b06ba)) (q (w 0x26c40e383bb10bd 0x1a443581350f76 0x1f641ae817b0316 0x71e1ae81850316) (w 0xd740c581850fb1 0x14d45af885e86d3 0xcf424989291732 0xef40c58165023a))) (q (q (w 0x71c227845508a6 0x5b4563801506d2 0x105403485dd0b22 0xd64305835d00c6) (w 0x5b41ae818b107e 0x1a47728d1c80d3 0x71e651806903ee 0x1ec40e980ff10fd)) (q (w 0x22e40e8878d039a 0x140457e43598fde 0xd661ac81510f62 0x409c0e989c71171) (w 0x11243f780ff10fe 0xd761ac81510f62 0x7443e78dc51171 0x11241ae878d0386)))))))) (q (q (q (q (q (q (q (w 0x1fbc1ac81510f62 0x70c6e287ce86b3 0x70c5d687ce86bb 0x1dac3f786470f1a) (w 0x1fbc1ae878c86d3 0xda40a9814d0ed6 0xd740a787b086bb 0x22b4802893686bb)) (q (w 0x22b43d8811306d3 0xac46e789d28717 0x15a43388c751df6 0x22b476587690e56) (w 0xeae16188550aba 0x4941d6c8771319 0x21c6b481bd0036 0xe2c1d580878102))) (q (q (w 0xeae46782c310aa 0xeb64f08d4d0759 0x21c1d681570035 0xe2c45683ab10fe) (w 0x161c230886b119e 0x1fbc08e8956810f 0x19c2043c8ad010e 0x6c48c86091516)) (q (w 0x1c6c3b482ed0e56 0x231c3f789af1d96 0x1184061855d1042 0x2154161887f115a) (w 0x288c0fa40c3810e 0x194c1b28a2f1cca 0x1ec433889eb0656 0x1da439583770ad2)))) (q (q (q (w 0x27aa0abc55d115a 0x11840ab8ecb0102 0x30c0438855115a 0xcae085886b02af) (w 0x49c33881570095 0x30c1958369126e 0x1574456808710aa 0x30e0d88742810f)) (q (w 0x49e2b8884d0ae9 0x180a0abc34917f1 0xcec0b141b1813e 0x2fea195c007005a) (w 0xd96435833b8b6e 0x8ac185432b8656 0x59413887ee8617 0x28243bf838714d2))) (q (q (w 0x35d40048c2f0e76 0xb0c18584a7015e 0xcac13982a7013e 0x1dfa057c6090456) (w 0x33b45388a691bd2 0xa9c18584a7015e 0xb404f832b04e6 0x27e11586090586)) (q (w 0x8ac04f874710d5 0x1a2c2f38162815f 0x27c3a380af201e 0x27c3a385b70456) (w 0x24343d6409f8456 0x18ac0e981cb116a 0x2be43d87eb0dd2 0x384260801900a5))))) (q (q (q (q (w 0x1ad435287230296 0x660878b930dd6 0x71a029c2430d31 0xa92070c7b50826) (w 0x3a644778cc7027e 0x47c714414b8aba 0x1fbc0e9887e823f 0x74e22f894e8397)) (q (w 0x8ae1e184e91415 0x3d5a138c4e71669 0x1a8c4d8427384ea 0x4cc35b4275817e) (w 0xc3c1f485b0854b 0x1cac1cc839b1c16 0x43c11c430b8de6 0x10e46764239869a))) (q (q (w 0xb3416589488657 0xb2c12983be8597 0x94e68883a305ae 0xb2e096803f0cd9) (w 0x1b22166cfb70fb1 0x3441f683a11eea 0x332c77d8ff886d3 0x5c46aa43779b56)) (q (w 0x362c66589211a0a 0x36ac16183771df6 0x2e54025437786d2 0x3a5477d8d8b0606) (w 0xdde1b482c306ee 0xddc74c8ccb03d1 0x16242ae81cd06d2 0x165c3d241e98aba)))) (q (q (q (w 0xdde6c587a686d3 0x5c60f4817110bd 0x35521c5c1e910bd 0x19402f838b0a32) (w 0x5c40dc81bb0862 0x17e0f482c31b16 0x33fc6c18afb101d 0x15443c0417197da)) (q (w 0xda402f87c503aa 0x2fb41c8405f83d2 0x6e409987fa8717 0x6e2099cbed0716) (w 0x7cc0c38ab1206a 0x4cc5f68cff0717 0x7543dd4133950a 0x4cc0f483690eee))) (q (q (w 0x1f3a02fc05f0292 0xe2a099c78d03aa 0x6ec6cd81870352 0x17e02f8cff030e) (w 0x66a0c3c55501a1 0x203a0d4c071062e 0x3a4c7cb81a91bfa 0xe82171c2dd05c6)) (q (w 0x1c161817d1b32 0x1d442f807505c6 0x4102171c1e90746 0x4342b8431789fa) (w 0x43420b8150821b 0xda417182fb062e 0xd6a086c05f03d2 0x17c0868e99030e)))))) (q (q (q (q (q (w 0x15cc2b680d082a3 0x43474c81510ae2 0x14fc068405f80be 0x43602f85010ae2) (w 0x546096807303f9 0x2d5a0c3ccc500bd 0x5e40d441e9825a 0xd9c08181e90402)) (q (w 0x6a43ac8b948353 0x17c1d182dd030e 0x3c17f83808353 0x61c02f81a902ea) (w 0x1aa0d4c3a305ba 0x333c0cd855901ea 0x57406985070892 0x34e081812316ba))) (q (q (w 0x141440b830700d5 0x1c40ae81a30a0e 0x7a4069820100e6 0x341416183670206) (w 0xb740c3805f0352 0x3c240406b8746 0xb74239899b1ab6 0x1ac66283a30742)) (q (w 0x17c663810d00be 0x34e663805e80d7 0x3d640d81b3017d 0x4b44cd81590011) (w 0x48c039839c82b3 0x434035883d00be 0x5ec0bb839c830f 0x28cc0a94177907a)))) (q (q (q (w 0x11240ad80450056 0x5dc096815900f6 0x20f402f819f0346 0x1ee069810d00d6) (w 0x566282812d1af1 0xe8c1ce8f0108e5 0x56c1fa84d9093e 0x5640c381770e96)) (q (w 0x17c2a285490a0a 0x1ec086806b107a 0xb7c0a58e9280f7 0x341ce414b85ca) (w 0x52c1d141598012 0x52e086806b01a6 0x1fba0bbc3d102a5 0x5ee45c878d03a2))) (q (q (w 0x32041b881511829 0x1320a8c5070ca2 0xae0b084dd0056 0x56401580730289) (w 0x141c1b88c8102a2 0x1ec07e80d30ca2 0x434035883d00be 0x2ac0cc899c8057)) (q (w 0x3f416181b511c2 0x34c03d817b10be 0x434035805f107a 0x1e142a58796809b) (w 0x34c1d083a306da 0xac0a5807b020a 0x5ec41e804d04a6 0xae02f810d00d6))))) (q (q (q (q (w 0x7cc18183830ff5 0xdb412b404d8586 0x1ae074800f197a 0x25b403189430099) (w 0x266c1d0404d92d6 0x4a4035804d0176 0x1364b5896d00c6 0x1e1419a4073933a)) (q (w 0x15642ab83a311be 0x148c01e820311de 0x4a44b58073009a 0xf602f802b198e) (w 0x1ac44e28d111a09 0x17c0158cc7007a 0x332c03587fa807b 0x331c01e8bed0b5a))) (q (q (w 0x25ac4b680630252 0x41f2015c05f0056 0xac068403d8a02 0x39c09c8c268057) (w 0x78a02fc02b013a 0x141c7fd40638056 0x31b4031406b8ca2 0x274015803d01ce)) (q (w 0xf609c81b9004a 0xf4336850100bd 0x22ca01ec0250272 0x17e43c878703ce) (w 0xf609c803d0379 0xfb4031c3110ae1 0x27401589c101a2 0xf609c81bd007a)))) (q (q (q (w 0x584201865104b9 0x2e841da83d30596 0x4b42a2803f0a0a 0xac4e486971292) (w 0x23242ba4073807a 0x1ee2b9807380e6 0xac01e80cf0d2d 0x1a5c039844900fa)) (q (w 0xac01e807b1392 0x241e98a3a80e7 0x2ae03c807702a6 0x3fec12a865906e9) (w 0x2ac06c80df00d6 0xb2c0ad8161020a 0x2524096803f00e6 0xac03d89c90d2e))) (q (q (w 0x2d94459406b807a 0x38bc03a804080e7 0x14044af857080f7 0xac02089491412) (w 0x2ae03583fb007a 0xfc4e480751c5d 0x2ae01e802b0156 0x33e01e802b00f5)) (q (w 0xab415782551325 0x33c2808dc481a7 0x36404c857081b3 0x4b4280866d02b6) (w 0x2660558007019e 0x86415e80270dc5 0x9546d8801b0182 0x24c66683750b46))))))) (q (q (q (q (q (q (w 0x115434886590ca2 0x30fc03981610596 0x25244e480ab025a 0x1ac015803d0132) (w 0x10cc345835880e7 0x1cc1da8153019f 0x56c0828727015e 0x1a5c4e480ab025a)) (q (w 0x264015894900d6 0xed40a98549007a 0x41439380af00e6 0x2724055812d02b6) (w 0xf404c89490d2e 0x33a039c06b0056 0x1cc03584490f8e 0xac01e80991392))) (q (q (w 0x1ae0e588b8807b 0x1ce71786471411 0x15d429d88390265 0x1ffa04cc5970ae2) (w 0x23244bc852b19d6 0xf404c84f70cea 0x4a40a483c513f2 0xf41c8802b0372)) (q (w 0x2ae01e83908133 0xf439481d701b9 0x2a1467540af93f2 0x1de2057c0af12d6) (w 0x25ac2cb81d5150a 0xac05787bd0ffe 0x1082057c9f9007a 0x2bc2a08aff086a)))) (q (q (q (w 0x26604c84990156 0xdd2055c931089d 0x5740238e190402 0x300425783cf0936) (w 0xac23c84851072 0x4a42808329007a 0x6a057c5010aea 0x409c3f740cf9912)) (q (w 0x1eec0e287d881b3 0x3a616d801a81bb 0xac082c07d051d 0x37442b40998132) (w 0xac04c80dd80fa 0x40e081819a8133 0x1dc2c08e550be9 0x1a5c4e48099007a))) (q (q (w 0x37a03bc02b1292 0x4bc5e68b7b0f8e 0x40c0d08d550cb2 0x2c4a480470132) (w 0x1a5c0bc8103001a 0x1dc04c802b1392 0x25ba006c09904ee 0x3c0238b5d04aa)) (q (w 0x48c07e8103033a 0xf400685f502ea 0x252434b89c90132 0xe2006c0770056) (w 0x11c0a9800f05fe 0x5d409180fd1b82 0x1e42fa84491396 0x252403b800d00e2))))) (q (q (q (q (w 0xf401589c90d2e 0x51c03d400d8132 0x342007c02b001a 0x34007829902aa) (w 0x33443f40398056 0x3c14c80391412 0x2822007c02b001a 0xac01a80cd02aa)) (q (w 0x36068800f001a 0x6ec03283870131 0x3e04c800d0306 0x7fc0f0896d1d05) (w 0x4405d820103fa 0x3467f87ff0d62 0x4601e802b0132 0x17aa01ac0af0019))) (q (q (w 0x33fc3ff803500ea 0xf40158099001a 0x340a007c00f0022 0x1ffc69d834b1db2) (w 0x3467f800f13a2 0x4601e802b0132 0x17ac394803504dd 0x3c4e887ff0022)) (q (w 0x3467f803d0056 0xc340dc400f8132 0x1294073812902e2 0x264006803d0056) (w 0x7941f84011801e 0x31b40d389c106ee 0x264006800f0022 0x1c3c204400d8056)))) (q (q (q (w 0xb3c00d40038006 0x4604d801a801f 0x1caa015c18b04d5 0xd65868c311636) (w 0x6411c806f1649 0x21843b88235069a 0x216c41f87d90ff2 0x74439401990be)) (q (w 0xe622a8bae803b 0x2f8a01ec2330035 0x55c25f40478d52 0x1964808985136e) (w 0x1ae2037c0310035 0x268c00d4071812a 0x5e475801680eb 0x8ca03bcb811fa9))) (q (q (w 0x2943844017802e 0x7b40f582a080f3 0x2660698cec80f7 0x26e1f58af31139) (w 0x2be23082711c69 0x26205dcaed1985 0x8c204cc22d0656 0x23a471a40cd89de)) (q (w 0x77a069c6f30eee 0x2fc5fd8c330856 0x4360f885088207 0x48e27080bf1675) (w 0x2cda094c5d71421 0xf54117412d8102 0x1384096412f817e 0x3d630580bf01ea)))))) (q (q (q (q (q (w 0x4b622f830b0c35 0x185a04cc60d0131 0x3f0a099c57b0afa 0x216c42f877708c2) (w 0x419209cc86b0bce 0xc7c0c94145955a 0x1be44bd8138828f 0x21a441f886b1432)) (q (w 0x179c0a24147828e 0x51e0a3886b0293 0x195c0ca82a92145 0x219c11e807d0f76) (w 0x23e20a5c8610ff2 0x637c800112f6 0x1f43dd814b1b6a 0x217c22f886910c2))) (q (q (w 0x20a5c86710b6 0x244840400188be 0xfac15582430e6a 0x5460ca816902ce) (w 0x2d7c5a484f10581 0x101c27880cc82af 0xaac04587d3166e 0x32ac34c815102ae)) (q (w 0xe6c1c7838d058e 0x1eec000808b9e4a 0x52c41f845d00fa 0x117c43487f910c2) (w 0x51c433885b10be 0x6c0948076819b 0x4a63028081012a 0x3502096c74d0259)))) (q (q (q (w 0xf1c02884050e36 0x21840d28fbd057a 0x3320a3c45f0ff2 0x1334070414b9fba) (w 0x474032415186aa 0x2bcc396883f02af 0x14d40ef885d09ce 0x1f40c641598826)) (q (w 0x104c0d2815902b7 0x52c434885f00d2 0x3d2066c857019a 0x14142d4845502ca) (w 0x104c05f83d5132e 0x14bc0b2823c81eb 0xd94066414b8b6e 0x52e0a580cc82b3))) (q (q (w 0x11543cd876b0add 0x1c6c3928441112e 0x6c24982bd05a6 0x8f40b28df50a5a) (w 0x216c43381290b6e 0x2d6432b88610ff2 0x305c42e815910d2 0x4a60a58405019a)) (q (w 0x21ac50c814901a5 0x217442d883f023a 0x34e0948c1710d2 0x3342db806310d5) (w 0x1dc45dc823880c7 0x5546ec879b17ca 0x29543bb886b023a 0x20fc22e811d0b6e))))) (q (q (q (q (w 0x18c42e885b10ce 0x33409480d310d2 0x252c4268cc080c7 0x18c209806902b6) (w 0x215c0d280cd0c0a 0x3360d280dc80c7 0x11d4225406380c6 0x26c46840d3879a)) (q (w 0x183403b409b95e6 0x15ec2be8b4a80ef 0x4a6306801a81bb 0x206208cc119035d) (w 0x1eb20a5c1eb0536 0x6c15e8abd02aa 0x2142308cb682b3 0x6c432c87771676))) (q (q (w 0x20fc07d8a3f1bea 0x101442d886910be 0x179c2b585fd0bb2 0x3d1a0adc06314d2) (w 0x268416d8777010a 0x217c50c86f30ed2 0x15ac0ad885b10d2 0x17f42f385d9080a)) (q (w 0x298a0adc06314d2 0x56c300806314d2 0x18432c85c482b7 0x51c108833682bb) (w 0x4ac7de82bd0dc6 0x58c07d801b000e 0x1e6c2d18a69034a 0x219442d845f122a)))) (q (q (q (w 0x1174045414790ce 0x1eec0008147107e 0x21a442d845f00fa 0x56c43387f910c2) (w 0xb24078408b80c6 0x150c2c880a70eee 0x5b40c6845d0a6a 0x1a420985d900fa)) (q (w 0x219c0458607134a 0x18c0ad81a514d2 0x21c3c6408b90be 0x22e045886a810f) (w 0x108a053c76b02bd 0xe54356861b050e 0x3c62d1834f06a2 0xeea0a3c5e308d9))) (q (q (w 0x174482e415b9362 0x329441f818d06f2 0x1d8c00d86090062 0x29a46648fbb120a) (w 0x694337815b00fa 0x1a2c43288670b46 0x21ac2db86890c72 0x64435980c48063)) (q (w 0x34cc49580850eae 0x5543bb84630592 0x16dc34585e30062 0x56c42d807d0f76) (w 0x219c2d1886b0cde 0x51c2b7403190ca 0x199c31c84e10d0a 0x1bdc4808a271c8e))))))))) (q (q (q (q (q (q (q (q (w 0x2162d183970dea 0x1ddc17687571a65 0x58c0aa801b02b2 0x21422e8cc906a6) (w 0x1a1c43385a30062 0x1fe4337815b10b6 0x21942db886b10c2 0x215c045806310d2)) (q (w 0x216169871a8063 0x23e2045c13d01f5 0x11a42bf40c59bfe 0x1eac0aa8786828f) (w 0xb6c4d0415f9166 0x14d422a80e082c7 0x3863038af311f2 0x111420d805b0005))) (q (q (w 0x20405640039d96 0x6ac0b288bc80b7 0xc6066803082e3 0x142066c63f02a5) (w 0xe6a0bcc6a700f6 0x9a442d417b858e 0x5ee1a2817a8307 0x6ba048c0910231)) (q (w 0x1da439a86c317aa 0xf0407c41198e56 0x102438b870f0886 0x3e60d78c370d7e) (w 0x26820c3c04b0061 0x1b653d806d0516 0x6462f38b430919 0x8e40c9c1650899)))) (q (q (q (w 0x16dc484879b0ee2 0x305c42e886910d6 0x15c4820894a8333 0xb0c0cc883e8337) (w 0x331c46041998096 0x183468889c505ae 0x6860cc885e833b 0x136c26e849902ed)) (q (w 0x1e6c337844902ef 0x474087885d0caa 0x6743bb41a38216 0x2cec05780190f36) (w 0x6941618e4d10ba 0x19540bb401990d2 0x11840a48776815f 0x6320bbc86b0306))) (q (q (w 0x14dc20282290db6 0x159c22085350a72 0x1c5c3958b4d02ee 0x3d247de86bf11d2) (w 0x1f43dd80190036 0x6840d1886110d2 0x12c42d8199034a 0x43200cc2c3107e)) (q (w 0x80c4c4410d83ee 0x16a40ef818d0852 0x104c58589b10b8e 0xbc1828d29144a) (w 0x206c0348285021a 0x217432a80bf07aa 0x640d2810b023a 0x21ac188885e821b))))) (q (q (q (q (w 0x3d43514199817e 0x2fc0cc855d1362 0x102c0ad41998032 0x5c20cec86b10be) (w 0x104c0708171923a 0x620d0c8691676 0x6820cec199033a 0x66442e819d0aba)) (q (w 0x20fc0258019021a 0x139c0b840198586 0x2272086c41301c2 0x18c45f541719c4e) (w 0x330c4888b250d7a 0x2ba0ccc34d023a 0x1f4166419d8892 0x640d2885f0343))) (q (q (w 0x69e2a584a88347 0x7020d4c1c30f9d 0x1f443587bb1212 0x660d180190363) (w 0xb0c4ec865b1be9 0x124c29a824c8347 0x26c41e58d668367 0xa245a284cd0ff6)) (q (w 0x21ac30f8413031a 0x6363048a6900fa 0x694085811d10ba 0x6d6161883f0032) (w 0x21740c6828901dd 0x694534861f021a 0x217c0da804b10d2 0x1147ce40ef8032)))) (q (q (q (w 0x127c24c81530ff6 0x74c6278df5098e 0x1f44358027194a 0x216c6a9879b14d2) (w 0x12c434886701de 0x42c42f801910ca 0xb0c41f811d10ba 0x289c5ec85d8808b)) (q (w 0x6bc61b86bf080a 0x29a46fa865b004e 0x216c304885f0586 0x6443285a301de) (w 0x60c022804b10d2 0x116433885f01de 0x86c0a980491f39 0x1b8c224849f0932))) (q (q (w 0x216c0c1866f03a6 0x29a403e8027134a 0x21a443385a310be 0x11400d82190096) (w 0x2174085801910ca 0x20fc087879b023a 0x29a44d2418d8586 0x107402e80f8836b)) (q (w 0x247c35c8c370946 0x216c0c18fbd1d42 0x21840d2818d036a 0x6c10c886710be) (w 0x2194161883f008a 0x217c0d281a10032 0x6407781b4808b 0x6446628a1e81df)))))) (q (q (q (q (q (w 0x21ac2f3856b05b2 0x3e62fe804b14d2 0x101478b8455196d 0x258c7f582d9004e) (w 0x21ac07c856b0346 0x17f4025885f14d2 0x11400c80ef10b6 0x11642f81a50342)) (q (w 0x217428085b70ae1 0x20fc022811d06f2 0x64c0d540ef8586 0x1e6c1a68bf10d7a) (w 0x11443585b71212 0x12c43482c3107e 0x12c43485a301de 0x3be00c886510ce))) (q (q (w 0x115442d802712fd 0x15bc0ad81a30cee 0x19bc2b582811376 0x64534886b0b6e) (w 0x6602580ef008a 0x6600c81b10089 0x219442d86330eed 0x13540928338808b)) (q (w 0x6c55c8973155e 0x8dc0dc40ef887a 0x135479e40f98302 0x7dc4a18a6b0162) (w 0x3bc14b89a501f2 0x1a416184131792 0x6600c87d88163 0x308458540b18162)))) (q (q (q (w 0x3be1aa81510bce 0x3e64ec8cdf0ad5 0xfac1e180dd0519 0x37627284e308be) (w 0x6c022804d10b9 0x331c6828d11198a 0x21a47088d530f36 0x12c42d886510ce)) (q (w 0x21ac42f80b10032 0x11407c886a808b 0x82413c404594d2 0x352c1c8404d86be) (w 0x5cc3cd41518372 0x42c25f862d14be 0x291c30c415182a2 0x274220821b080a))) (q (q (w 0x6e40de83910102 0xc741c889dc813b 0x1e6c1d28cc7024a 0x18b41918a5f067e) (w 0x42c25f84930c6e 0x54400d804d013a 0x1da438e8a271202 0x1cac397872d0dda)) (q (w 0x2cec0bb8e0b0e6a 0x6442d886710d2 0x305c42e860518aa 0x217c43580b1008a) (w 0x390441b8db6809b 0x2760cb824101f2 0x2c0c284191a3d 0x13404e886a8017))))) (q (q (q (q (w 0x127c06b4045808a 0x183c2068390809b 0xb0c41f409d93f2 0x2d41744045808a) (w 0x181c534865b134a 0x35e735801a8163 0x49c097840b1361 0x4960fb859881f3)) (q (w 0x2da093c6090035 0xa9c00d40b7852e 0x56e16c801a82a3 0x6a051c0a30035) (w 0xa8c00d40b5816a 0x5de14b82f082e7 0x1d920c0c29711c5 0x33dc00d4185852e))) (q (q (w 0x64e6a6801a831b 0x2f20d0cbdd0035 0x3b4400d40bd852e 0x696740801a8347) (w 0x6a0d5cd570035 0x3cd400d41b19d36 0x6ee14b8af4836b 0x15aa0dec2971719)) (q (w 0xa5c4d241c1852e 0x716110801a8387 0x6a036c29700d9 0x3be400d40f781ee) (w 0x7565b3801a8397 0x6a0ebcee10035 0x2c7c00d41df97b6 0x78e133801a83c3)))) (q (q (q (w 0x6a0f2c9d70035 0x16cc00d41e9848e 0x31e063801a83e3 0xbaa101c9990035) (w 0xebc00d421b852e 0x8a63bf801a8443 0x6a116c9ef0035 0x1b2c00d422f9c9a)) (q (w 0x8d651f801a8467 0x6a054c0a90035 0x32c00d423793d2 0x8e6629801a8197) (w 0x6a11ec2730035 0x5c00d409f813e 0x47e08f801a802f 0x6a0aec15d0035))) (q (q (w 0xa5c0ac416382c6 0x26604c801a82b3 0x6a03bc0770035 0x27400d424198fe) (w 0x27600681008037 0x3362dc80cd0cf9 0x1e6c6a78d370ff5 0x217c0ee87bb03b2)) (q (w 0x114006800b00fa 0x1f6200cc4b30032 0x428a018c0190062 0x11653480b10386) (w 0x112058c3bd1425 0x215a022c031063e 0xe440eb41018032 0x1e6c3bb8d370387))))))) (q (q (q (q (q (q (w 0x46a9893d028e 0x168c03e87bb051e 0x217c432886710b6 0x4041a4801910c2) (w 0x11643480450062 0x51e02285fd01dd 0x1ddc3b480271e8d 0x216c50c81630de6)) (q (w 0x258c202885f10d2 0x72c32d800d0bfa 0x40418f8a690382 0x2eca022c045028e) (w 0x1cac41383bd0e3a 0x104c07080d51e7a 0x2044ee414789ce 0x139c01c88f882c7))) (q (q (w 0x116022886a8073 0x15c20e0c9df01cd 0x196a0e5d0a70952 0xc4851831f0036) (w 0x1ddc2d183308037 0x766432886710b6 0x168c49e86fb11e9 0x4041a4821910ce)) (q (w 0x114343801b10ca 0x23b47e5401b90d6 0x4040eec66f00fa 0x21a4435801b008a) (w 0x1044de8e2e8037 0x1160e585130d3e 0x71a00dc04b0035 0x72e209837d17a2)))) (q (q (q (w 0x75a121c4930a51 0x79c0c98777131e 0x217c42b8c91051e 0x2040d941d78032) (w 0x104c0568b030a5e 0x79e249833c8367 0x2d405682210721 0x6c00c80630fb2)) (q (w 0x42c29a8034816b 0x378c3cd80150a5a 0x47c1528d1b0372 0x3dc0ea818d0722) (w 0xac416487770146 0x1f43dd80010736 0x1174433885b0fb2 0x218442f886910ae))) (q (q (w 0x2d400c80630c0a 0x1f6201ac31f0036 0x18e00d801900c6 0x11a05ac22f0035) (w 0x1e6c80587710226 0x21ac2db85ab11da 0xd400c886908ba 0xd618f80b5002a)) (q (w 0x64c0ed81c30eed 0x215c03e8fcb0f76 0xd601a80630032 0x11e00a897d0071) (w 0xc7c2f38a19182e 0x215c22e886b0c0a 0x6c18f885f10d2 0x18c0eb80350032))))) (q (q (q (q (w 0x18c343803480c7 0x404c00a403590d6 0x48c07084130ad2 0x218442f800110b6) (w 0x18e37c897b10d2 0x54805811300c9 0x19bc476879b182e 0x1f437a87bb00c6)) (q (w 0x1174433893d10d6 0xd418f886910ae 0x41201ac0190036 0x2d601a80638032) (w 0x2d4082c1dd10d5 0x4e201ac101006a 0x40c37c897b0292 0x11c434801b1432))) (q (q (w 0x217c43585e71432 0x181418f886908ba 0x40401a80190036 0x11c19d8034808f) (w 0x11e031803590d6 0xd400c810510ad 0x33433f4035808e 0x6a023c64f0fce)) (q (w 0x1f6200dc03518aa 0xf9201ac019030e 0xef426e40638bc6 0x2a40e089c0816b) (w 0x107c3c640a98146 0x3363f780d9039e 0x67c25780fd0941 0x2fa07ec54b143a)))) (q (q (q (w 0x3a431141138a0e 0x282208fce8f0912 0x6c41f41238286 0x6020a4c16d0273) (w 0x378c3b6418188aa 0x38920c3c8b51166 0x64648828f131e 0x2da0c9c01b0126)) (q (w 0x71c26680d501a6 0x1a630380690826 0x2de14f86a10885 0x58a069c22f02b9) (w 0x207c1c88099206e 0x219432b807717a6 0x8d40c1800b0212 0x5244348b3b10b6))) (q (q (w 0xd409c80d310ba 0x1de42f804b10ce 0x1d5c49e865f1c15 0x1eec67a80010e6a) (w 0x216c01388610306 0x40415e886900fa 0x4ec32c814900ee 0x1de0258139006a)) (q (w 0x216a03eccf505a1 0x42443240998292 0x26442e88691676 0x157c3fd409980ee) (w 0x2645e9800b0722 0x12c03b8139006a 0x3322005c85f10ce 0x21a40ec886b1212)))))) (q (q (q (q (q (w 0x1fea005c1490016 0xd44fd8a851a12 0x12c080800b0272 0x2c80781388017) (w 0x34c432e876e8017 0x12e42de40778fbe 0x2cac0b780810152 0x17c3a28e1f1c4a)) (q (w 0x402407389c1036e 0x24c04e81490032 0x64a00cc01b0016 0x6c04980191a12) (w 0x2a00cc00b0062 0x403c00c8101020a 0x219c00d800b0126 0x3a945ce87e28017))) (q (q (w 0x2e025800a8033 0x7ca00dc5a118f1 0x33c07b813115a2 0x28c7958139170a) (w 0x2c74780e9006a 0x4c425581be8063 0x29ec11e819102e6 0xd40a485e712c6)) (q (w 0x203a01ac00b1d1e 0xd4435404b81f6 0xc6018813914d2 0x29a4005806d10d5) (w 0x2f9c09c40318062 0x12cc00580310bfe 0xc604388ce8017 0x35c01ac9e50015)))) (q (q (q (w 0x2c7968a690452 0x1384059809680bf 0x1974362874d1ae6 0x1de404082b10c36) (w 0x544437820b1292 0x8d40d881b504b2 0x21cc43c85a300c2 0xb0c0f187db10fa)) (q (w 0x2c796812700be 0x18f431d82d480db 0x289c72382ef0c2a 0x168c37a86f71202) (w 0x201444a8893105e 0x178c793889b113a 0x21e0058a6903ca 0x1da400a80271a81))) (q (q (w 0x2d2c5b4874d0786 0x9c47e40938b46 0x5940d580150562 0x1fac6718387002e) (w 0xe4c796812710a2 0x18ec16240978016 0x240412584411c8e 0x1bd401388e90ed2)) (q (w 0x5c41780150de6 0x22bc40687c5139e 0x1a5c04988490fc6 0xf200bc00b0726) (w 0x9c3ab88ab0d86 0x117c15881d30c32 0x1fb445b81ab0a4e 0x21c00b8853070e))))) (q (q (q (q (w 0x10142098097024e 0x1a5c0f285e301ae 0xe4c7968a69185e 0x20ba00bc00b00da) (w 0x22cc3e483490002 0x213c46688bb1132 0x104c34b8097002e 0x3cb453480d7185e)) (q (w 0x5e005806d0726 0xf6005806f03c5 0x22cc44c845f0e91 0x104c04082b1007a) (w 0x178c12c8151080a 0x29a40f280cb01ae 0x5c0f18f2d024e 0x29a403a40178016))) (q (q (w 0x17a01ec00b0826 0x2a00bc0170482 0xbf4005406d841e 0x21e136800a80df) (w 0x2a049c2770015 0x62c00540979e5a 0x2760c4800a8133 0x2a051c17d0015)) (q (w 0x5d400540a986fe 0x33e1c1800a8167 0x2a069c3870015 0xe1400540e78712) (w 0x406180800a81ef 0x2a082cc3b0015 0x35540054131988e 0x4ee12c800a8273)))) (q (q (q (w 0x2a0a4cc2f0015 0x360400541519482 0x58e462800a82bb 0x2a0b7c8db0015) (w 0x32cc00541739c72 0x5f60d1800a82eb 0x2a0c1c1a50015 0x3bb400541898356)) (q (w 0x6460de800a8317 0x2a0c9c4110015 0x11ec005419f984a 0x6960ef800a8347) (w 0x2a0d5caf10015 0x784005403b8076 0x6d60f2800a8363 0x2a0dbc1e90015))) (q (q (w 0x31cc00540118022 0x6f6538800a8373 0x2a0a0c1410015 0x1d400541bf8406) (w 0x70669e800a80eb 0x2a0e1c7f30015 0x98400541c7959e 0x7561b9800a839f)) (q (w 0x2a0ebc2290015 0x88c00541d9845a 0x776119800a83b7 0x2a0efc7a90015) (w 0xbd400541e18b5a 0x7964b4800a83c7 0x2a065c0cb0015 0x15c00541e99f9a)))))))) (q (q (q (q (q (q (w 0x4de09b800a80af 0x2a101c9c30015 0xac00541218242 0x80c2a589328017) (w 0x83e20282428057 0x196a110cdb90379 0x29a40db90a301a2 0x5f434b4223802e)) (q (w 0x227a0bec0170362 0x3a4018c8b90062 0x5f40db81a30312 0x2a1c4188097007a) (w 0x88c00b8e8f0d26 0x6fc53480ca82fb 0x33a065c097034a 0x32c0c4800f02c6))) (q (q (w 0x32e7478097038a 0x1cca00bc17d002e 0x374705404b8096 0x5e0f1801681bb) (w 0x5f629f89330a5d 0x1dba0d2c2490605 0x2ddc34141b782aa 0x18742b941bf835a)) (q (w 0x62406b81b50a4a 0x4ea06bc127012e 0x102014c0250052 0x17a020c11f0246) (w 0x29a400b81a301ae 0x55481788fc80bf 0xac423f82411c5a 0x1ffc0c68e2b0172)))) (q (q (q (w 0x9440ff820103fa 0x27404c81890e06 0x27c09382c30146 0xf404b805f002e) (w 0x17c06581a302ca 0xf63298220802f 0x1c1202fc6591cf9 0x5a04fc09d0132)) (q (w 0x244029401783c6 0x2464ed884880a7 0x1a5a05dc3490175 0x7dc03a407380e6) (w 0x68c209809d0132 0x1d604b8017018e 0x27404b81f5019d 0x67a063c1a30132))) (q (q (w 0x68c0c481e5094e 0x5c094809703ba 0x3cfc45c40cb818e 0x8dc0df88e90e56) (w 0x227c5da878c81af 0x177420287ef11a6 0x129c06b8b590bf6 0x8bc00a819f0412)) (q (w 0x62406381dd0196 0x68c0b280170252 0x3902063c075012e 0x32e53d85e70076) (w 0x5c09480b90319 0x29c7ed8f2e8173 0xbdc189809110aa 0x26143958f3f019e))))) (q (q (q (q (w 0x5740df86bd11d2 0x2411780150fde 0x32c05c81d90052 0x6240ad80e9001e) (w 0x4a404e80990bd2 0x31c0f881a302ca 0x2603a8017012e 0x440eb81830741)) (q (w 0x3e00b812903ca 0x68c00780a300e5 0x2522007c009012e 0x2cc0d040118082) (w 0x104008869701d2 0x4a4004800f0362 0x2604b81a3002e 0x5c004812917cd))) (q (q (w 0x260f180170472 0x3e6af85d102e9 0x34a008c6070395 0x3c181401786be) (w 0x241c420400f81ee 0x546a38d730fb6 0x21cc0aa879c8053 0x227c1a485cc8083)) (q (w 0x1fbc467887f0ea6 0x235445688d310aa 0x24d41d3407381a2 0x1d615e829b053a) (w 0x1ce534801100e5 0x3e00780170012 0x30422480b51425 0x1b743ce80150ebe)))) (q (q (q (w 0x3d8c085810f023a 0x21046a382190d72 0x243ed887910fa 0xef422f87388123) (w 0x30422484dd10e6 0x1e7400a810b02aa 0x86482d85cd1366 0x25e2d180091082)) (q (w 0x17602e80590fa5 0x1b640af842d0dfd 0x289c45d80eb0002 0x85c08a805902d6) (w 0x23f437b8e890432 0xd2449e8bf5142a 0x2415e831b03da 0x29e0aa88928003))) (q (q (w 0x152007c00f033d 0x1e7202ac27b1a1e 0x1ae4266810f01da 0x2b420980810a5e) (w 0x173a059c0091606 0x1e7405ac01512ce 0x351c35c810f023a 0x98c0438d610166)) (q (w 0x8643ed8b09001e 0x2400b884110f2 0x19440e481388167 0x43c08e879d002a) (w 0xbdc07340b99082 0x3d2435e8985064e 0x2cc103886f0172 0x1f6c43c88410432)))))) (q (q (q (q (w 0x3c00b8a690012 0x11f428a87a08167 0x330c0408095015a 0x54c19f85cf002a) (w 0x1a943798d27127a 0x24d407286e1121e 0x2415e8b090432 0x133407687aa8173)) (q (w 0x104c040852f0636 0x14a063cb03015a 0xd041c7816702d2 0x1f243528a4d12a6) (w 0xac37080950192 0x22ec06380751132 0x248411d80b9102a 0x3c00b8263010e))) (q (q (w 0x34c00480b3057a 0x2b404081c280a7 0x3aa00fc009003e 0x173c0fd80150236) (w 0xc3c0b480e3071e 0x254c78e87b9067e 0x382401580c9149a 0x147411d801f108a)) (q (w 0x2c240078263010e 0x1fd400480b3057a 0x110a00fc0531096 0x137438883bd108e) (w 0x1bcc08580590042 0xaf449e8a1511fa 0x7e00f80d28043 0x14cc3ef84050031)))) (q (w 0x3b400a8b03078a 0x54c19f87910b9e 0x1bcc693893d1756 0x356c370890f0e32) (w 0x3c1318087126a 0x1fa405982bd1612 0x66004801f0fae 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2821357361623003680415747057209636162382323726),(1,55497358127634859519078475643517779974),(4,46),(5,12282298507),(6,1761313),(7,74962256289190371350790298),(8,138554573078735),(10,14362787926),(11,12953485466),(12,42041703714510271719150106646194036768),(13,13577853039093062574127),(14,74961665822243225328615488),(16,249950944993130151922350335661642204576586796743516174),(17,9335174015815440072885),(19,1761295),(20,38219645824560844143699809809333608480),(21,16979943581),(24,76170813146919522501001248),(25,131955825238128),(26,139101845504170),(27,23878683261842329021177881),(28,58490920464581568248086918747870658592),(29,139104060088490),(30,76171514195260712118837427),(32,9334917272146524241944),(34,9335174021312192692257),(35,9335174024611533095065),(37,74961887327287846869483654),(38,1108004270018601107),(40,8782530966035846037480816169443342),(42,50180385232885341968731618868463976482),(43,123159664394304),(45,13892796431),(46,24181431171528607846744075),(47,968375087236694151),(48,9150666050926625734753),(49,61149295034321960945753504327458455586),(50,127243907022870158676254742),(51,14161666199),(52,9335092946621013475375),(53,1135030264285872161),(54,139104865312925),(55,12282405043),(56,23878019120503932116525078),(57,623996742056120854418201755695),(58,50183022305175722226365433067197554730),(59,4178567610930157226200157911375902),(60,131950657454192),(61,166029410197518),(62,334868258183166562831457287055048135933966),(66,6794854829109849898394440366817311),(67,1417387),(69,8486470648441726771297),(72,337598327469131288010440805486488222777376),(73,1400971),(75,189335712380291098141409755230407542458748747030716430),(76,1269899),(77,871584749913088770774127009824),(78,1269907),(79,126454240165990),(81,1286299),(82,16107331696),(83,9334980326942642536526),(84,12013887643),(85,8781605056019759767694),(86,13892796558),(87,1040450275608461462),(88,13208765039629923311654),(90,344407132413706349487883600291568242860118),(91,55501394720857166046902814037028233230),(93,299607786041963093164753674254),(94,927828394321764399),(95,127008090284239),(96,1112507318345924655),(97,1625854446699905096),(98,7140002453970639841746503871152160),(100,279798327561762288056119066655),(102,76171514127685825241554977),(103,1458346),(104,2064599),(105,1392794),(106,13893181582),(108,1135012669818109985),(110,7464798344880946989632405675565088),(112,12987440139541353783328),(114,34154552728566677006180377),(115,11946770586),(117,1823976541990764550),(119,139104396099791),(120,7464226349789276661827273373458466),(121,1841990940500246534),(122,69823399115025771961516063),(123,1458330),(124,15503990991),(125,1035928528602734689),(126,1139528364006260889),(127,138551418364049),(128,12282388627),(129,1139543212379791567),(130,1802379),(131,8154402232967904018479),(132,299615645461932316532146823200),(134,62566375714019892261019670),(137,1121523315238363289),(140,7160299721878294786221703661084686),(144,7600770207383070752783),(146,614092617278964055139501031558),(150,560805281397808215825753889614347641307168),(151,127008694264015),(152,14765670539),(153,202317723639856),(154,16980222122),(155,136901479989383),(159,132504104542361),(160,136901480046743),(161,132506251927705),(162,1139543212715466897),(163,76472195682249485104898080),(164,1392797),(165,11142914320168420458531),(166,123708548259985),(167,16911704089),(168,12416622746),(169,14228750536),(170,139103321661585),(171,127243907022870158676254751),(172,76473413541126329459925016),(175,9335088385292863995920),(177,100617327837352),(182,1695927),(183,9076626847213393600647),(184,9150512885652033036366),(185,1237139),(187,1080969475564634159),(188,1072086299564922611997035716622),(189,11806425149669825126432),(190,139103321809050),(191,20106642489634080200457628971310571554),(192,911187042372313055878980624431),(194,9076834028190153465903),(195,337599989490953373892478477224549462433824),(197,14832722090),(199,14564114486),(200,1035946124077326383),(201,14765629579),(203,16980517037),(204,299608089085074732766665580558),(205,15101264017),(206,1040449725114032278),(207,12215287978),(210,869294795654561938),(211,139103053266977),(212,1134992870219178001),(213,159),(217,62567593199128758634938399),(219,9335065898084877975568),(220,1261707),(221,74357424232830199049273391),(222,136901547188390),(224,16175087789),(225,53801368229771473083162638),(227,53801368292831764477640735),(231,12215230634),(233,63472774930821286742712334),(234,1843357),(237,16980295873),(239,31131869208611586052374542),(240,12953264273),(242,139104194715841),(243,63774047033422727061168154),(244,100617327558790),(247,247723820377620494),(249,94018043199622),(257,16980197533),(259,15168299178),(261,8855365002463449587776),(262,139104932602037),(263,14764630091),(265,86743637538542289527496718),(266,255045873156951779398740230154),(269,76473708761167727529426991),(270,130857051201611),(271,10847144912192706764806),(274,16980541549),(277,255044967754003262176997089294),(280,1837523629186318408),(290,2271889873847502041422045460684834),(295,1396146123604934675),(303,871586261070430856250487660576),(306,163830185680906),(314,9150625515233592598680),(318,24846642993039092099235815724867576661325478240270),(320,139104395993289),(321,136355885244601),(328,299613227610234533879222730786),(329,15089589791726120427526),(330,411077715827796721407849408258558233034758),(333,11142342363015744405542),(340,2292159902540341516345447108853791),(347,122105197422654854925770786),(353,1581239),(361,8782530970267713599941270992846879),(368,1139547611097301070),(374,1072086299564918101250582765585),(375,911198830801286066893874798640),(377,6789194545579405934697),(385,100067639189650),(392,139103322185943),(396,9335137991967364071457),(397,2398324453952106733582),(406,6125914172320513170370899967598606),(407,1135039060378001455),(409,6752323580377926148246),(417,123617129618052973334986786),(427,299615645498780756036223762457),(430,1135030814846992417),(436,118207701319704),(439,609131789255712079714479849502),(445,11806208971939372072977),(468,968387732895285383),(474,1108003719323263111),(476,139102651064474),(483,589327770461642793920592470030),(498,61146921975065661993044060364001869858),(499,7932964726946336424000),(501,12987016787981905813536),(510,12987485171139580911648),(530,120960843432138),(534,163834547757066),(548,119311441690777),(556,8855365002462174257199),(567,123708950913169),(568,123709286916303),(574,9335174016365330169934),(584,135804116091050),(587,247614305056154502556540813318),(596,1139532212364083233),(602,8265006119717513207839),(610,337600986290238424101368404097590279389319),(614,16980353224),(636,136903762043084),(645,139103322185881),(647,9335174030106943537182),(681,1013396787845799966),(685,139104396001435),(717,9150449851753615007760),(722,130857051963435),(725,16980295885),(727,931039717331005828323848421448),(761,76473745650164371560243383),(764,9076766470348458893447),(793,34155954825249060334985233),(802,12953477291),(803,15100747921),(814,34155991682703462462791694),(820,108202661276645097285771311),(822,972877035583225992),(824,1135043460573347929),(826,123709622509772),(829,1121528812259319953),(835,16980517089),(843,1008911880251736097),(844,14315123789751604543522),(847,136904298930380),(850,3514655),(851,3547439),(853,6774933944245207009745702155051039),(854,13577348635934797389872),(855,3481873),(860,14206428078128464511811598),(864,1121530462063755417),(865,3547423),(867,14647165183078376472610),(872,3186987),(879,3481903),(887,34155991687204313848209440),(893,3547457),(895,13577312604387052888081),(897,711649014735487006),(900,1080944184179867760),(901,871584749544235018415329902624),(907,3481935),(908,3514703),(920,3023201),(923,13577312604387119996975),(925,16980385965),(928,15168299147),(932,34156139261164601313984526),(936,9150296712869919252510),(937,1135043460975173737),(940,98968060395688),(942,1896081971361808440),(943,3449191),(947,1445717610041311280),(948,3383631),(952,544983387359043609),(953,139103322144968),(965,16624574865262352122691598),(969,9335174029561080242357),(977,1139547610761756872),(986,13960339591),(993,36572035410387666330664985),(998,9150404801458388541468),(1002,1085491220020134100),(1011,136903761952921),(1016,8154433776309922652310),(1019,819735405792378934),(1023,864771402066083904),(1029,1117025214175822006),(1033,139104395853993),(1041,138550546104488),(1042,114912522731674),(1043,139102315430088),(1044,139102315413658),(1048,16712057047),(1053,9150512907648506642489),(1073,1139547610493132953),(1112,1121502422503882887),(1132,1945617168411000880),(1138,11142342353119804121105),(1139,3383655),(1140,3383583),(1144,9150621011627119288416),(1145,9150621011629736509529),(1146,15938531872421481742374),(1147,1040450275608043655),(1148,12987052816778589241376),(1150,19647110820264355939172366),(1152,3449209),(1156,16980385945),(1157,9150593986187708997784),(1159,3383599),(1160,26599578134303431016497166),(1167,279803768576604364068803043350),(1168,98967590625448),(1174,9335020891779043483802),(1176,116562259992721),(1178,11142297321521979711530),(1180,3023151),(1182,11806425149669892284448),(1186,8301976199303757439023),(1189,15101305032),(1191,63472184558449734371762190),(1192,1108003719860527254),(1193,14508844018487257410519054),(1196,121508920557632),(1197,139104396050640),(1198,1085473625149415595),(1201,1139543212849643722),(1202,19647258394216945615552526),(1211,100954604024632839628259342),(1213,3514721),(1216,16175079577),(1217,2744623),(1218,3449143),(1226,8781618569567756492935),(1231,9187446939189165613191),(1232,16980517040),(1235,8301989711202151415872),(1236,3383607),(1237,240186664156269352916145717279),(1240,14564319436),(1241,195611453197918226425913270294),(1243,3449175),(1244,2810143),(1245,16980517081),(1252,1008911880251703329),(1254,103367622153040725921095702),(1255,9150593972441799458873),(1272,7932924192900087103622),(1274,16980582613),(1275,19647258394225192422604814),(1279,34155733468823776454246414),(1280,1121523865061089449),(1286,16980386008),(1287,16980516913),(1289,13208413754460270542886),(1290,19647110820264355939139598),(1291,8855301933373747224606),(1292,96723400707105666021908512),(1293,14508844000472858901004302),(1296,16175128791),(1299,3481969),(1314,9150666047630171045977),(1317,135797739929686),(1318,19647258394225192691040270),(1321,1116976274834137143),(1327,13872496542762075086873),(1331,13208332681418425950255),(1332,1884387),(1334,139104597278829),(1335,130857051578507),(1340,16712081591),(1341,139104396001450),(1342,139096073543773),(1344,139104597450972),(1345,9150449851754554531870),(1355,279794095952431733781381193750),(1357,139102986346675),(1363,134704537428114),(1364,1139531664219070610),(1365,16980344941),(1373,113643491678320666228826199),(1376,1116998270905163831),(1390,74356022203704008348475417),(1395,15839346858),(1399,279794095989347741577211330592),(1401,12987052816778924843040),(1409,14094557338),(1411,29319698112943136233275424),(1412,16980222106),(1413,13960339654),(1418,6715263390866586460175),(1420,26599578134303431016529942),(1426,16926990841650492131688462),(1435,29319698112917294823981070),(1441,139104194674893),(1442,1139541562776740045),(1446,12987052816778052313120),(1447,1076461478293586070),(1449,1107986124989735047),(1452,15101247693),(1456,1108004270019068039),(1462,824256599686324359),(1464,111225344855148633803726895),(1466,100949475365906288218857486),(1467,10551929453568162258970),(1469,1107986125526737046),(1476,1080992019110232231),(1490,299615645461891771489036132384),(1492,1504311682318065678),(1493,96718234826095207838384153),(1495,4888650045273050160963861810184224),(1498,34155069322960886986653713),(1501,1049465170840576134),(1504,1540278906014392339),(1507,1116992773347090489),(1524,16175128759),(1528,15532703502796717482006),(1530,34154552733070276633559054),(1533,16980517084),(1547,1892567),(1556,16175087821),(1563,279803768244540444497489870862),(1566,2015473),(1568,871577493332486215196691660830),(1574,1504313881341321230),(1575,2072781),(1578,2040039),(1584,1085498367649914929),(1596,13577312604388730609711),(1597,16980345005),(1601,255041945144283810672975011862),(1602,139104932823221),(1606,1121530462130856089),(1622,16443416783),(1633,10551929453568162258958),(1640,16913186955),(1645,136355885244596),(1649,9150666030035837517881),(1652,41210936217157393979016444960349552672),(1658,8782892480194392264016174996783118),(1661,67707557569739948162424879),(1671,11031603344631304355874),(1674,41210936217151951820151936521968410656),(1679,117661301424274),(1680,130855440588843),(1687,711647911263723535),(1688,927828394320977935),(1695,26296202859679909463449614),(1697,8855364983772758269967),(1699,7600923336362504347663),(1708,12618036865563303231567),(1711,139104865845428),(1712,864790096045736000),(1721,8486466157489234174016),(1727,1108013067185733798),(1743,8855473096552094556231),(1755,16980541681),(1758,111225640025577860217970735),(1761,13577943169909817737264),(1763,139104395796656),(1764,139104932954293),(1768,13960339598),(1777,1117015867252736089),(1782,963870386419859479),(1791,8855364996965891448886),(1796,7600878300365559554063),(1797,12987016787981637378080),(1800,16980574381),(1805,1135033563759697991),(1815,864778000343957537),(1817,1080969473349263407),(1821,16980476129),(1823,15973671095),(1855,8486430102296889712670),(1860,8486430115490425069607),(1867,963870386016215063),(1870,24181431311148993462222862),(1871,9150620988537844391975),(1872,279803768724178316658479456278),(1873,12322780866295170981919),(1874,100949106358957323512569887),(1882,11806425149670160719904),(1886,23878056036510077672480790),(1893,12322888959833724805134),(1915,13577312602188029632529),(1923,299615645461932311582263738393),(1934,14508844018487257410486286),(1937,11142189240628413808657),(1939,9150512902143969075257),(1949,3579060206902842753046),(1950,13893157006),(1956,10551893420373096783894),(1957,86441406191725022686732313),(1958,9335174032858675585177),(1965,11409399883),(1967,279807093454708262015361998880),(1968,34156139369260889183739936),(1973,11806208971939774726173),(1975,1693419986250825779),(1980,163836561031211),(1984,127007485706375),(1993,16980517069),(2004,1080962878159519856),(2019,1135030265761964121),(2020,16980386000),(2038,16980516957),(2045,1108004270018519175),(2055,1892535),(2063,135801967935574),(2064,8855473062466562695215),(2077,279803768724178321057532600345),(2083,16926990787607296603275286),(2085,8855364983771751915550),(2089,8855473083357954695207),(2099,39881383643391652943156538081409073288),(2100,1121528814205796521),(2101,4178651795082777512440015679045646),(2105,255039526407083772286255489046),(2107,74357793392920246273507478),(2108,14508844018487257410486289),(2113,42041784819369028507202486142413168672),(2122,9335137963375833579550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2505256 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1bcc31a88e714cd 0x7e10c893d15de 0x14e13f8d0f0859 0x254200cc01901a5) (w 0x19c68f88250ca2 0x19e58184130f6a 0x1ae43d6811d0169 0x19c44d8d43006e)) (q (w 0x24c04381f31f52 0x21443f5800f04c6 0x2c2400b887b20a6 0x34c00c8009014a) (w 0x227c08e90728033 0x215419787ef119e 0x29a406888ad0022 0xbe41a0832080cf))) (q (q (w 0x2400c80668127 0x3f44e44019802e 0x11600680450d2e 0x19e43f80cd00d5) (w 0x5c0078019008a 0x34c4ae89a0801f 0x227c33d878c802f 0x81c4bb40199046)) (q (w 0x1ae435f82630e2e 0x2ce08e82191986 0x2cc04a80830031 0xb942df862708aa) (w 0x34445688230cb6 0x29a40e08017187a 0x179c6af40b58bfa 0x21fc05d88d48173)))) (q (q (q (w 0x31e05c80d1115a 0x31e06380271015 0x371c22a82b11d39 0x98c4909069080a) (w 0x179c17089630f46 0x17f40e0800914f6 0x16fc6308a1a8197 0x22b4411811d0166)) (q (w 0x70461480cb01a2 0x33600482190bfa 0x25404182e10031 0x86405a80c7019a) (w 0x29a40e08c290012 0x2d606580b88033 0x2442a80ef1c12 0x3c2fe8a691852))) (q (q (w 0x226404a80b4818f 0x2400c88cf01de 0x662fe8a691852 0x643f7850f0171) (w 0x29a400781c1018e 0x208c09f87b08033 0x1ec200bc017029e 0x53c03580d90286)) (q (w 0x2d4022880a816b 0x70400c800d002e 0x34a007ca69001e 0x42c83b401784c6) (w 0x13e419f8679064a 0x6632082050046 0x1eac022c5a110c5 0x168430b40b998f2))))) (q (q (q (q (w 0x372432085e30d02 0x212c3fa80f110a6 0x45412740c7867e 0x36dc18a80f68197) (w 0xc6c3ab80b8819b 0x372443c85e302f2 0x232c45d8009041a 0x3dc32280d28173)) (q (w 0x98c103800081af 0x24f4379890f053a 0x233406b88790692 0x36646580090172) (w 0x20404a80ad1131 0x33406c40e98012 0xe7a06cc7e901d2 0xaf443c80e982a2))) (q (q (w 0x36415889a11196 0x227a06cc009119e 0x47475e8a1b00b6 0x16e00480d1115a) (w 0x3b60048219019a 0x3b607680cd0fdd 0x3d3426e80b110f9 0x21ec3ce80c10892)) (q (w 0x115422540b18012 0x181c20983cb078e 0x1f340ca82a8822b 0x3c9c0be802b139e) (w 0x2074468811501a6 0xcfc1a480231186 0x54c058839b0732 0x1bcc00a81ad0772)))) (q (q (q (w 0x43c08e875f0d4a 0x1b74370890f0216 0x2c2414f8a1b01ae 0x8e004821900b6) (w 0x26ac41d87e708f9 0x3943d081551126 0x76c3be889b10de 0x25404180ad002a)) (q (w 0x2c240118081004e 0x2410c8a6900b6 0xc5411286ac8047 0x1fac10680f70fda) (w 0x218c2f1801a8057 0x2eac54187911b92 0x1d3401587db17ea 0x86414f890f0de6))) (q (q (w 0x1f8a00dc7eb0012 0x178c29a853f1ebe 0x7c5418dc9190a 0x76c3ef8e7f0fb6) (w 0x20401380ad002a 0x8c3f587ef0036 0x3c06c800901da 0x5c35c401b94d2)) (q (w 0x344456811d0012 0x254056889e802f 0x268400480170102 0x98c038889e802f) (w 0x22b40698011023a 0x24b400a401181a2 0x8e0d989311616 0x40ec7b080450f39)))))) (q (q (q (q (q (w 0x14d44ac802310de 0x372464289f50bc6 0x8c4ac402b8012 0x116209852f0a86) (w 0x1740aa820b10e5 0x24404b82651582 0xac43e804510de 0xae415a86c70dae)) (q (w 0xc2443d87fd10ea 0xac40748e331612 0x4740ef402b8012 0x1eb41b586c1002a) (w 0x22d4011889b006e 0x321432089f50a7e 0x7ca011c0090432 0x181c1038741132a))) (q (q (w 0x1414024866c808b 0xdc4d987ad0216 0xee40a980451136 0x234467180bb002a) (w 0xac15e80a50046 0x38cc58480d90432 0x8e00482b101d2 0x20404a80ad08b1)) (q (w 0x5c00880e90046 0x29a400780d90432 0x4600d82b10012 0x1fbc07489a1142d) (w 0x2400d82b10022 0xe3c10a4011801e 0x3c743dc80e302d2 0x98c1018953149a)))) (q (q (q (w 0x5e42582070826 0x178c29f8b711091 0x212200dcdc9190a 0x186c2f18dff1c76) (w 0x6c42985a31b7a 0x2fd200dc851108a 0x6c00b89f7018e 0x212c18481790eae)) (q (w 0x2b4704401790a2 0x210200dc0090102 0x63c00480d7002e 0x3a4420402390aa) (w 0x6c01182b1057a 0x1f5c42a80cd10a2 0x3c5348011109e 0x5441d040118012))) (q (q (w 0x4400780b50037 0xc642aa84a88047 0x8e008802317f6 0x3c00d806700e5) (w 0x6e00480230022 0x2a6c34585d101cd 0x3c00d81a70a5e 0x204059400f8022)) (q (w 0x386c5858f3d08aa 0xc9c31b84c3077a 0x2ddc35e8985136e 0x1fbc42a811d0432) (w 0x2406888ad119e 0x46007816514d2 0x104c10383a903e5 0x6e3038a6f013a))))) (q (q (q (q (w 0xac43448283073d 0x254c01687f109b2 0x20c4013801b07ae 0x98c303816503b6) (w 0x26404e820703e6 0x27d410c870a8047 0x28405582a10036 0x38cc4a286df0e56)) (q (w 0x6b44a986bf11d2 0x181c209896302ca 0x7cc3da845504c6 0x2404c809d040e) (w 0xef40f388268037 0x9c79e80d5002a 0x26c4011801b0102 0x243038b450826))) (q (q (w 0x23ca00dc16514d2 0x18bc52f84e10336 0xae0f087ab0f86 0x118c5da8405078d) (w 0x292c01590210f0e 0x2446588990f92 0x1af448084bb14d2 0x20c43498027035a)) (q (w 0x694067404583b6 0xa7c15082b104c6 0x172c291868a8093 0x83427c819f16c2) (w 0xea02dc69103b6 0x98c30c819f0bc6 0x40843c3895308c6 0x11402d8e9f0056)))) (q (q (q (w 0x864744809f0f92 0x1b7c2ad804920a6 0x1af435f8901144e 0x76c0138c4f035a) (w 0x28c0b28a690012 0x176a015c01b013a 0x41a0838f00c6 0x24f475a82bd04c6)) (q (w 0x232c43c87c900ea 0x1afc36f8a270012 0x367a022c8e90de6 0x18dc01484c3057a) (w 0x11410c878b053e 0x6c051800903de 0x29a4008855b0056 0x1b7c35e89b7023a))) (q (q (w 0x59400a8b770d7e 0x32c14a4029801e 0x3ad415e817b0126 0x351c7448895100a) (w 0x17604a808f1a86 0x261436f86f30052 0x2ddc35e86bf11d2 0x6c0b28009002a)) (q (w 0x3c008855b0056 0xef4751402994d2 0x194427c847d09ae 0x112426c40638012) (w 0xdc82387ad0216 0x19e004887b19c6 0x25c038c5f91581 0xaf4060887d0ffe))))))) (q (q (q (q (q (q (w 0x116475183bd00ce 0x1784202852700c6 0xa7c1508e3304c6 0x1c5c03d80450432) (w 0x9c0d686bf0dbe 0x5940048b430052 0x6c04c809d0146 0x3c008855b0056)) (q (w 0x2e4466402994d2 0x1d415e80010606 0x232c44c8879038e 0xac00d809d0012) (w 0x29a400780110ab6 0x1e2c33484588003 0x240008219053e 0x442ad802b0036))) (q (q (w 0x1af43af811d14d2 0x5945bb86bf0dbe 0x1b7c379805d001e 0x1af435f88e9130a) (w 0x6c0b2800916ee 0x3c008855b0056 0x3fec833404594d2 0x564224803f076a)) (q (w 0x21ec38480370f5a 0x2422c8e330562 0x156c00c819e806f 0x665348c4f0d22) (w 0x284c04b83bd00e1 0xaf43ff801910fa 0x98c0e7807f006e 0xa7c1508e3308b2)))) (q (q (q (w 0x1d7c36f80010432 0x6b435e86bf130a 0x313c0228015004e 0xac2ad80290d22) (w 0x28c04e80990036 0x3c0b28a690012 0xcfc1d040018022 0x20c200cc5a311ea)) (q (w 0x1a9c00c87ed00b6 0x313c38180490fd6 0x9c04e80990ab6 0x440078a6903b6) (w 0x2400087e90432 0xa6c02a8eb48033 0x186200dc2bd02f6 0x11542f189351272))) (q (q (w 0x81c3da85d904c6 0x1f8a014c6070826 0x245ba8633036e 0x5432883b48057) (w 0x1e4462781530056 0x2a0c1a3871913ea 0x86414f8bf50dc2 0x1f6c15e80290fbe)) (q (w 0x14c3b3402b8012 0x6e15e829b0036 0x1c644bd874d01b9 0x412c00d86e1121e) (w 0xd043c881550fc6 0x39fc00f8345068e 0x9c698808d002a 0xaf401487df0056))))) (q (q (q (q (w 0x2642ad87030fd6 0x86400c87db013a 0x43e887e50fd2 0x440078a690012) (w 0x66534855a8003 0x2aa4248852316c1 0x76c04e80cf006a 0x212478388528037)) (q (w 0x66c19f88b10f32 0xac43ba839f03c2 0x98c043829d11ca 0x6b435f86df0036) (w 0x76c0118027108a 0x1fdc004818f02ca 0x70a00dc099013a 0x63c53480170606))) (q (q (w 0x2442882bd109e 0x21240a38852802f 0x54498847913ea 0x9c7048b151ba2) (w 0x6c42080170102 0x1f5c00c8851013a 0x240088001109e 0x1ff2000c00f14d2)) (q (w 0x2ea2007c1ed0296 0x8444ad8d7f08aa 0x42c5f883250b42 0x209a008c655015e) (w 0x15bc2568455189a 0x14fc3ea82811502 0x443f080390fc6 0x179c3ef8f931376)))) (q (q (q (w 0x1bcc3b489a90dea 0x425450c86f912f6 0x18140f287db032e 0x2ebc23787508023) (w 0xe43f184770436 0x1f6c00481030fc2 0x5e2f3860503ca 0x1f7c00881451a5d)) (q (w 0x286437c897b002e 0x179c28790951506 0x7943ed8009032e 0x3102008c0010c0a) (w 0xdba00bc4e10cea 0x134426688290262 0x2fc42d08d7f07a2 0x195400b80af0216))) (q (q (w 0x24f437c897b0dea 0x2430281e50fb6 0x6682588f8802f 0x1dbc00dcaab0dfd) (w 0x7e3ef87eb02aa 0x1e446f68771152d 0x1f8c29f801f0047 0x4d400b87e10032)) (q (w 0x289c4bd829d04c6 0x1bdc37c8211121e 0x1fb449e8bf50de6 0x443f582bd1506) (w 0x430281e50fb6 0x2da00bc7df0012 0x1bcc2d0890f0ed2 0x7e15e893d0dde)))))) (q (q (q (q (q (w 0x5e0008c55002d 0x289c14e8d210e6d 0xaf437986f7121e 0x44c2d580468053) (w 0xdec3c8833f1506 0x2843b780291756 0xf643da8f3d08aa 0x2400b841300d2)) (q (w 0x430281e50fb6 0x8a00bc0110fd6 0x25ec00c87e302aa 0x2a0c3f6893d0df2) (w 0x9c3f08d310fb6 0x443f5860503ca 0x315400b80010012 0x3e0403440118002))) (q (q (w 0x5c04080110033 0x2ba008c0010012 0xcb200bcf931376 0x6bc35f86df141e) (w 0x2432a80170216 0xec0cf40178bce 0x2684158829d04c6 0x5466186bf0dbe)) (q (w 0x42f38009002e 0x51469840178022 0x179c0008009002e 0x8e584819c802f) (w 0x138435e86390eb9 0x59447b81ad0d1e 0x151c0c98b090e12 0x1eb4052819d0bda)))) (q (q (q (w 0xd609a819c8057 0x32422f826306d2 0x42c087802b003e 0x91200fc6550012) (w 0x24045f8866507d2 0x1af415e862f05f2 0x6bc0f78a15164a 0x7e0048587003e)) (q (w 0x98c3d7810b0069 0xaf4064831b142a 0x7e004801f11a2 0x2c2409a80a9038d) (w 0x9ec02983e48057 0x49478e8965009e 0x67447b804d0216 0x1443ab802b0892))) (q (q (w 0x294c15e881d1186 0x338c1a483450682 0x18140f28587003e 0x8a00fc6550012) (w 0x41ac3d081650216 0x116441d831b11fa 0x18140f28009003e 0x7e0008011002e)) (q (w 0x199433184eb0489 0x24f431782f911a2 0x240408e8d3f142a 0x330c47486f30d7a) (w 0x22dc2f18e3a806b 0x3c7413d812d07ca 0xd241a082bd1d6a 0x1bcc01a8f2719c6))))) (q (q (q (q (w 0x7bc35f88e9144e 0x7c00a811d1986 0x430281e50b0e 0x7e00480170022) (w 0x23dc439872b07f9 0x6b4092877311d2 0x27404c83b1076e 0x1e74011819d02ca)) (q (w 0x79443d810b021e 0x1aaa011c6550c0a 0x2fc410885a10c26 0x107411840379366) (w 0x247c61b8b4d09de 0xd0c0aa88731d42 0x38cc15a80371582 0x21ec43a87fd0012))) (q (q (w 0x1af430281e510fa 0x23a439586bf0e2e 0x3f244394037835e 0x168405b845508be) (w 0x195430281e517e2 0x1afc38b86df0d7a 0x40088009035e 0x14d41f589588073)) (q (w 0x2b040ce83e7020a 0x3c7413181350072 0x6bc474872b006e 0x2400886550046) (w 0x21f400b887b10de 0x430281e5003e 0x1dc427380408047 0x1af44808d3f1ede)))) (q (q (q (w 0x82c47c40379986 0x55456080368073 0xde43e80091c66 0x15bc3bc845504f9) (w 0x19943ce84e102aa 0x34fc31782f90ee2 0x1abc35e890110ea 0x370a01dccc30d7e)) (q (w 0x2b040aa859b08c6 0xdc78e8a1b0076 0x1cac01c887312b2 0x1afc4748213144e) (w 0x8c00a811d1986 0x7c437887b10fa 0x44000860503ca 0x29a00fc009002e))) (q (q (w 0x474032817109ce 0x9c1cd80150dea 0x34c422c889d1076 0x79400f80951a8e) (w 0x5c00880010c0a 0x315400040178012 0x21ca00bc017003f 0x18140f2801d01ea)) (q (w 0x4097801f0022 0xa41cd401d802e 0x115445a89cf19f6 0x104c13a8b0b01ea) (w 0x7401383d50c0a 0x7940048103025e 0x5c00880010c0a 0x32b4536401d803e)))))))) (q (q (q (q (q (q (q (w 0x38cc4d386190047 0x284439895908aa 0x1a400c810d0f6a 0x10f466186bf144e) (w 0x18140f2887b023a 0xde04080188053 0x79443e80090052 0x430280ef0c0a)) (q (w 0x7400a801f002e 0x26c40b040298022 0xcfc529802d004a 0xd403480190b56) (w 0xa400f80170b0e 0x330c35f86df001e 0x79400e80150022 0xdc00480010c0a))) (q (q (w 0x3bc00b80010012 0x3e0008605002e 0x1a6409286d11ef1 0xd3c13d88f7009a) (w 0x259478e823f178e 0x2bc0858ebd142a 0xaf430286550056 0x5fc78e40118012)) (q (w 0x5e75e8a1512ca 0x1b6410f81f904c9 0x23f402c80eb0da6 0x6615e80c917ea) (w 0x14fc0aa801b0ee9 0x5c74b80c51092 0x1cd43ab8011002a 0x161c42882bd00a2)))) (q (q (q (w 0x210442587f5031e 0x2114429860503ca 0x3fb457940118012 0x6c34388488037) (w 0x14439a8853002a 0x4451089a10562 0x1fd43eb80091c12 0x18140f288411096)) (q (w 0x46007801f0002 0x11c408380230e6d 0x3843da884908aa 0x14439a875700d2) (w 0x1fd43eb8009057a 0x18140f288411096 0x2fc00a801f10a6 0x3c0c780010022))) (q (q (w 0x6c07788508037 0x3c00080110c0a 0x40048011006e 0x22e43388e0a801f) (w 0x98c7ad4011913e 0x118c83c84410c32 0x6643d8401b857e 0x1e340cd864709c2)) (q (w 0x1cac44f80110036 0x234c46a8a270e2e 0x47466186bf11d2 0x315400480d1002a) (w 0x3c3f78001001e 0x6e27681988023 0x18b42d784570185 0x244479d88f9092a))))) (q (q (q (q (w 0x1ec44c0867100ae 0x1cac463889f0036 0x1af447488d51202 0x305c00a811d1986) (w 0x4462a86110b0e 0x91200dc001001e 0x28545f884eb05f2 0x23541a481571a7e)) (q (w 0x47466181ef0d7a 0x161c00480d1002a 0x400d8c550c22 0x3c3f78011001e) (w 0x254007889e8023 0x3c3f780110012 0x43407c88b88023 0x22b408e8c5511aa))) (q (q (w 0x4008800f01a2 0x3c42a800f0fde 0x3e29a81048003 0x2c62008c06d0291) (w 0x125c14980f3022e 0x14e429b84670462 0x56273809b11f2 0x200dc0990371)) (q (w 0x3c3ff401da01e 0x126408c899f07d6 0x82c627894f09f2 0x21ec4378d4710e6) (w 0x2400e81910586 0x2a007c0010cb2 0x267c5dd89f11402 0x13e40a085f309ba)))) (q (q (q (w 0x9c0198c4f0386 0x3c32c80090322 0x2e0688001003a 0x1e7419f816f15b9) (w 0x12640a983b519d2 0x21cc07d808b03a6 0x1964161886f10fa 0x131406f80bc801f)) (q (w 0x7ac01083b91216 0x23f45fa80c902ca 0x17c38d833f04b6 0x89c5a98cf516f6) (w 0x644025807f027a 0x2415e80110cb2 0x2d4c68a8892803f 0x3c0e18163003e))) (q (q (w 0x9c32c8e11189e 0x240c8801b0096 0xcc00e80010016 0x2e22005c0d10002) (w 0xd8c50081bd0b82 0x7e1888a0c801f 0x3232005c0d10016 0x614553879d09c2)) (q (w 0x35cc0e9822b13fe 0x21bc6a3887310e2 0x194c161887910f6 0x31ec0c58ae68043) (w 0x482011c0870bde 0x7a400481c302e6 0x6ec03c8001026e 0x84011813703d2)))))) (q (q (q (q (q (w 0x194c00580090036 0x2dd2010c01d0002 0x22b404a82d30e36 0x227c43f832f1172) (w 0x233c41088c711a6 0x416180090042 0x422010c00b003a 0x21cc438802589ce)) (q (w 0x21e443d886f10fa 0xae0c388b68053 0x2a9c25085432105 0x2546f1802b03a6) (w 0x1a142f187488057 0xf1c66d84050a42 0xb604a845f03a6 0x1d5c751821d18f1))) (q (q (w 0x22840bc83c30e36 0xb447888b3115e 0x89c1b0812b169e 0x4040f487590056) (w 0x384404a81c700de 0x2415e801b14d2 0xbbc53e8aba8057 0x1cd43ab87630aca)) (q (w 0x1cc400a402d89ce 0x5e475a808901e2 0x4c5d2802d0df6 0x22443e0806109ce) (w 0x22544028893113a 0x2415e802b1132 0x5616180290022 0x3a946ac825f041d)))) (q (q (q (w 0xae38d87250e6a 0xb4a016c34f1ed5 0x5a4075802d056e 0x1b0c7a481ad022e) (w 0x1e4009802b0df6 0x22a452288cb0f96 0x20646a1889b11a2 0x6c0148015117e)) (q (w 0x416180090022 0x46010800b003a 0x227c33881091171 0x234c46a88ad119e) (w 0x7400580210022 0x11f40e38d608023 0x1a7c03c81e9001e 0xb0c0048b590036))) (q (q (w 0x439d81370f26 0x3e008801d0016 0xcfc5e0800311f9 0xf438d87250026) (w 0x2540e382d303d2 0x227c43f832f1c36 0x33444678821118e 0x2416188d3115a)) (q (w 0x740058001001e 0x1154212856e801f 0x567528ecb080a 0x142c0aa81810add) (w 0x1b0c3a68f4b0f3a 0x21c400a871b0ed2 0x21e44378d4710fa 0x14fc00082c30012))))) (q (q (q (q (w 0x1d5c5558c788043 0x229c45185a302f2 0xbca014c2bd1156 0x5540218ef702ee) (w 0x643d5815f067e 0x5c3ab81170222 0x205445d88cd02f2 0x2404a82bd0aba)) (q (w 0x1d3409940178026 0x5438d876902f2 0x1d641138029002e 0x2540e3806f03d2) (w 0x14fc39d82c3063e 0x236200bc009057a 0x15bc698845502f2 0xd5c3d0850b02aa))) (q (q (w 0x225444e88910b46 0x8415e80171132 0x3c005801d0012 0x4429f80010036) (w 0x5e47a58158802f 0x232c00a871b0d86 0x350c44d887b1152 0xb0c29f8017117e)) (q (w 0x2c00e80090002 0x191c3d840178022 0x25432e83570f1a 0x21fc19787531c36) (w 0x234c46a88ad113e 0x4400780170012 0x7400082c30016 0x382c27084dc8017)))) (q (q (q (w 0x33d403e8735077a 0x19640138703027a 0xb0c3ed82bd0322 0x7a404e80f6801f) (w 0x6c01181370e06 0x4401287ec8023 0x400d800f0fc2 0x1f7c00e87e90012)) (q (w 0x1fbc005904b0fd6 0x154c03b400f8016 0x1f841ab8e7f0f22 0x443f6801f0b46) (w 0x1fac15e801d0fd2 0x2400082c30fb6 0x1fbc005800f0fc6 0x29e4000400b8016))) (q (q (w 0x2fa4005400f8016 0x260c14e40118002 0x268443882b11d4a 0x29ec71f840504c6) (w 0x21bc00485fd12c6 0x21e4534887f0586 0x41618d470586 0x5e00880090016)) (q (w 0x268475282b10109 0x30f44b1901f080a 0x207446188d5119a 0x6600485fd14d2) (w 0x204c00dc16301ed 0x98c1588e9d08aa 0x29ec2ad89a1080a 0x7042fe800912c6))))))) (q (q (q (q (w 0x3d244dc89cc803b 0xd3c24a8290803f 0x26dc33286611ab2 0x2c1c38a84571202) (w 0xcca010c3c31d4a 0x115406d8921005e 0x2a459b807f16da 0x347c2f081650146)) (q (w 0xfc0958007000a 0x18b44db8d58800b 0x101475280210e2a 0x25415882b3000a) (w 0x10142d28952800b 0xe38d8ea30006 0x7c08b800505a6 0xc41e1822b0f62))) (q (q (w 0x231c06888ad1f8e 0x30a400e88cf1042 0x25453481c10bfa 0x6407d80130012) (w 0x2404a801d1172 0x5343d8400594d2 0x3c8c276894b0f1a 0x1c5c13184c1002a)) (q (w 0x1afc2f089b70dbe 0x320c7a484050d7a 0x22b41e18009012a 0xbb415d8002800f) (w 0x45c3d886470f1a 0x254003811b0222 0xf0c41088c70012 0x233c0028e3f115a)))) (q (q (q (w 0x29a404a8019003a 0x357a001c5fd0012 0x156c2f3801b040a 0x40e08003113e) (w 0x44534800f0016 0xb9c00d4003802e 0x156c00e89a11a62 0xc3ef80010fde)) (q (w 0x4453481c10012 0x6000816d0016 0x12d4001c0a301f9 0x1600681db0d2e) (w 0x21fc3c680ff0f61 0x15c0e681d1000a 0x38ba002c001001a 0x340ed890903aa))) (q (q (w 0x6a43c640078002 0x53c3d8864703aa 0x160008005000e 0x1c34b80031391) (w 0xd72001c001001a 0x4006806b16b2 0x141c980038006 0xc0ed87ee800b)) (w 0x6ac000800d000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h59 h61 h80 h94 h95 h97 h109 h111 h117 h128
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u121 := (R u57 Z2912 57)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u62 := (R u63 (R u61 (R u57 Z3125 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3137 57) 61) 63)
  have good : Claims4 f s2505256 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3989,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z903 82),(R u98 Z1841 98),(R u127 Z2840 127)⟩,⟨⟨Z300,Z4079,Z300,Z300⟩,(R u18 Z1087 18),Z2053,(R Z3123 u128 128)⟩,⟨Z491,Z1273,Z2256,Z3633⟩,⟨(R u109 Z657 109),(R (R Z1494 u94 94) u95 95),(R u98 (R u82 Z2583 82) 98),Z3909⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4015 u62 62),(R u1 Z102 1),(R u1 Z102 1)⟩,Z948,(R u34 Z1916 34),(R Z2906 u128 128)⟩,⟨⟨Z333,Z4115,Z333,Z333⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2114 u97 97) u121 121),Z3333⟩,⟨Z541,(R (R Z1363 u31 31) u59 59),(R u109 Z2307 109),Z3721⟩,⟨(R (R Z721 u80 80) u94 94),(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),Z2647,Z3928⟩⟩,⟨⟨⟨Z174,Z4035,Z174,Z174⟩,(R u18 Z973 18),(R (R Z1982 u47 47) u55 55),Z3004⟩,⟨⟨Z352,Z4146,Z352,Z352⟩,Z1197,(R (R Z2195 u47 47) u59 59),Z3465⟩,⟨Z560,Z1395,(R u109 Z2359 109),Z3794⟩,⟨Z778,Z1752,Z2693,Z3949⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4057 u29 29),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1021,Z2020,(R (R Z3092 u59 59) u64 64)⟩,⟨(R u1 Z411 1),Z1224,Z2223,Z3542⟩,⟨(R Z616 u80 80),Z1428,Z2448,Z3863⟩,⟨Z794,(R Z1796 u97 97),(R (R u117 Z2752 117) u125 125),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3995,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z910 82),(R (R Z1877 u45 45) u53 53),(R u127 (R u117 Z2847 117) 127)⟩,⟨⟨Z314,Z4091,Z314,Z314⟩,(R u18 Z1095 18),Z2057,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R Z510 u66 66),Z1288,Z2261,Z3642⟩,⟨(R u109 Z663 109),(R (R Z1498 u94 94) u125 125),(R (R Z2615 u55 55) u59 59),Z3914⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4019,(R u65 Z117 65),(R u65 Z117 65)⟩,Z952,(R u98 Z1932 98),(R Z2911 u128 128)⟩,⟨⟨Z340,Z4120,Z340,Z340⟩,Z1178,(R u98 Z2145 98),Z3341⟩,⟨Z545,Z1369,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3756⟩,⟨(R Z745 u31 31),(R u34 (R u1 Z1666 1) 34),Z2656,Z3933⟩⟩,⟨⟨⟨Z185,Z4041,Z185,Z185⟩,(R u18 Z985 18),Z1988,(R Z3013 u121 121)⟩,⟨⟨Z380,(R Z4152 u62 62),Z380,Z380⟩,Z1202,Z2200,Z3491⟩,⟨Z588,Z1401,(R u109 Z2364 109),Z3817⟩,⟨Z782,Z1770,(R u117 Z2729 117),Z3955⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4063 u29 29),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u117 Z1053 117),Z2031,Z3099⟩,⟨(R u65 Z437 65),Z1228,Z2230,Z3577⟩,⟨Z620,Z1433,(R (R Z2460 u47 47) u64 64),Z3881⟩,⟨Z830,(R u34 Z1813 34),(R u117 Z2782 117),Z3975⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4003,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z917,(R u109 Z1887 109),Z2859⟩,⟨⟨Z318,Z4103,Z318,Z318⟩,(R u82 Z1114 82),Z2063,(R u127 Z3257 127)⟩,⟨Z519,(R u82 Z1316 82),Z2267,Z3670⟩,⟨Z679,(R (R Z1525 u29 29) u62 62),Z2622,Z3919⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4025,(R u65 Z127 65),(R u65 Z127 65)⟩,Z963,(R u98 Z1942 98),(R u57 Z2922 57)⟩,⟨⟨Z344,Z4134,Z344,Z344⟩,Z1182,(R u98 Z2154 98),Z3397⟩,⟨Z550,Z1382,(R (R u109 Z2327 109) u125 125),Z3762⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1735 98),Z2671,(R Z3939 u62 62)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4046,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z999 82),(R Z2009 u111 111),(R u127 Z3050 127)⟩,⟨⟨Z389,Z4163,Z389,Z389⟩,Z1213,Z2211,Z3498⟩,⟨Z595,Z1412,Z2369,Z3829⟩,⟨Z786,Z1780,(R u117 Z2736 117),Z3961⟩⟩,⟨⟨⟨Z275,Z4068,Z275,Z275⟩,Z1063,Z2042,Z3111⟩,⟨(R u65 Z446 65),Z1232,Z2240,Z3613⟩,⟨Z647,Z1439,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3899⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1827 98),(R u117 Z2789 117),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4009,(R u1 Z92 1),(R u1 Z92 1)⟩,Z935,(R u117 (R u109 Z1898 109) 117),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z329,Z4108,Z329,Z329⟩,Z1135,(R u109 Z2091 109),Z3321⟩,⟨Z529,(R u82 Z1329 82),Z2271,Z3686⟩,⟨Z704,(R (R Z1630 u31 31) u64 64),Z2642,Z3923⟩⟩,⟨⟨⟨Z139,Z4030,Z139,Z139⟩,Z967,(R u98 Z1949 98),Z2965⟩,⟨⟨Z348,(R Z4140 u62 62),Z348,Z348⟩,Z1189,(R u98 Z2161 98),Z3445⟩,⟨Z556,Z1391,Z2344,Z3787⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1742 98),Z2681,Z3944⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4051 u29 29),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1009 82),Z2014,(R u127 Z3063 127)⟩,⟨(R Z401 u80 80),Z1217,(R Z2218 u111 111),Z3524⟩,⟨(R Z612 u80 80),Z1424,Z2375,Z3854⟩,⟨Z790,Z1791,(R (R u117 Z2747 117) u125 125),(R Z3965 u29 29)⟩⟩,⟨⟨⟨Z288,Z4073,Z288,Z288⟩,Z1070,Z2046,(R Z3118 u128 128)⟩,⟨(R u65 Z452 65),(R u57 Z1239 57),Z2252,Z3618⟩,⟨Z652,Z1444,(R (R Z2538 u97 97) u121 121),Z3903⟩,⟨(R u18 Z890 18),(R u98 Z1837 98),Z2799,(R Z3985 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3991,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z906 82),Z1850,(R u127 Z2841 127)⟩,⟨⟨Z308,Z4081,Z308,Z308⟩,(R u18 Z1089 18),Z2054,Z3220⟩,⟨Z497,(R Z1285 u121 121),Z2257,Z3635⟩,⟨Z658,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3910⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4016 u62 62),(R u1 Z103 1),(R u1 Z103 1)⟩,Z949,(R u34 Z1917 34),(R Z2907 u128 128)⟩,⟨⟨Z334,Z4116,Z334,Z334⟩,Z1158,(R u34 Z2128 34),Z3335⟩,⟨Z542,(R (R Z1364 u31 31) u59 59),(R u109 Z2309 109),Z3722⟩,⟨(R (R Z723 u80 80) u94 94),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),Z2652,Z3929⟩⟩,⟨⟨⟨Z175,Z4036,Z175,Z175⟩,(R u18 Z981 18),(R (R Z1983 u47 47) u55 55),Z3007⟩,⟨⟨Z353,Z4149,Z353,Z353⟩,Z1198,(R (R Z2196 u47 47) u59 59),Z3467⟩,⟨Z562,Z1398,(R u109 Z2361 109),Z3799⟩,⟨Z779,Z1763,Z2696,Z3950⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4058 u29 29),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1023,Z2021,(R (R Z3093 u59 59) u64 64)⟩,⟨(R u1 Z417 1),Z1225,Z2224,Z3543⟩,⟨(R Z617 u80 80),Z1429,(R (R Z2456 u47 47) u64 64),Z3864⟩,⟨Z795,Z1799,Z2753,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3996,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z912 82),(R u109 Z1880 109),(R u127 Z2849 127)⟩,⟨⟨Z315,Z4095,Z315,Z315⟩,(R u82 Z1103 82),Z2058,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z512,(R u18 Z1290 18),Z2262,Z3644⟩,⟨(R u109 Z664 109),(R (R Z1499 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3916⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4020,(R u65 Z118 65),(R u65 Z118 65)⟩,Z960,(R u98 Z1936 98),(R u61 (R u57 Z2917 57) 61)⟩,⟨⟨Z341,Z4122,Z341,Z341⟩,(R Z1179 u95 95),(R u98 Z2148 98),Z3351⟩,⟨Z546,Z1370,(R (R u109 Z2324 109) u111 111),Z3758⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2664,Z3934⟩⟩,⟨⟨⟨Z187,Z4042,Z187,Z187⟩,(R u18 Z986 18),(R Z2005 u111 111),(R Z3015 u121 121)⟩,⟨⟨Z382,Z4154,Z382,Z382⟩,Z1210,Z2204,Z3493⟩,⟨Z590,Z1403,(R u109 Z2365 109),Z3823⟩,⟨Z783,Z1777,(R u117 Z2730 117),Z3957⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4064 u29 29) u62 62),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1057,Z2039,Z3100⟩,⟨(R u65 Z440 65),Z1229,Z2231,Z3578⟩,⟨(R (R Z643 u29 29) u45 45),Z1436,(R Z2461 u64 64),Z3895⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1814 34),(R u117 Z2783 117),Z3977⟩⟩⟩,⟨⟨⟨⟨Z88,Z4004,Z88,Z88⟩,Z922,(R u117 (R u109 Z1892 109) 117),Z2878⟩,⟨⟨Z319,Z4105,Z319,Z319⟩,(R u82 Z1115 82),Z2064,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128)⟩,⟨Z522,(R u82 Z1322 82),Z2268,Z3680⟩,⟨Z680,Z1606,Z2624,Z3920⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4026,(R u65 Z128 65),(R u65 Z128 65)⟩,Z964,(R u98 Z1943 98),(R u61 (R u57 Z2929 57) 61)⟩,⟨⟨Z345,Z4135,Z345,Z345⟩,Z1184,(R u98 Z2157 98),Z3399⟩,⟨Z551,(R Z1388 u95 95),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3763⟩,⟨Z761,(R u98 Z1736 98),Z2678,Z3940⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4048,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1000 82),(R Z2010 u111 111),(R u127 Z3051 127)⟩,⟨⟨Z391,(R Z4164 u62 62),Z391,Z391⟩,Z1214,Z2212,Z3505⟩,⟨Z599,Z1413,Z2370,Z3830⟩,⟨Z787,Z1781,(R u117 Z2739 117),Z3962⟩⟩,⟨⟨⟨Z281,Z4070,Z281,Z281⟩,(R u117 Z1064 117),Z2043,Z3112⟩,⟨(R u65 Z447 65),Z1233,Z2242,Z3614⟩,⟨(R u109 Z648 109),Z1440,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3900⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),Z2793,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4010,(R u1 Z99 1),(R u1 Z99 1)⟩,Z936,(R u34 Z1906 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z330,Z4110,Z330,Z330⟩,(R (R Z1151 u31 31) u55 55),Z2094,Z3325⟩,⟨Z530,(R u82 Z1334 82),Z2272,Z3688⟩,⟨(R (R Z718 u80 80) u94 94),(R (R Z1631 u31 31) u64 64),Z2643,(R Z3924 u29 29)⟩⟩,⟨⟨⟨Z141,Z4032,Z141,Z141⟩,Z970,(R u98 Z1950 98),(R u57 Z2968 57)⟩,⟨⟨Z349,Z4141,Z349,Z349⟩,Z1190,Z2170,Z3460⟩,⟨Z557,(R Z1392 u95 95),(R u109 Z2356 109),Z3789⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2682,(R Z3945 u29 29)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4053 u29 29),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1010 82),Z2016,(R Z3068 u121 121)⟩,⟨Z402,Z1218,(R Z2219 u111 111),Z3536⟩,⟨(R Z613 u80 80),Z1425,Z2381,Z3858⟩,⟨Z791,Z1792,(R (R u117 Z2748 117) u125 125),Z3966⟩⟩,⟨⟨⟨Z293,Z4075,Z293,Z293⟩,(R u18 Z1081 18),Z2047,(R Z3119 u128 128)⟩,⟨Z455,(R u57 Z1251 57),Z2253,Z3619⟩,⟨(R u109 Z653 109),Z1445,(R u34 (R u18 Z2557 18) 34),Z3904⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1838 98),Z2805,(R Z3986 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3993,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z907 82),Z1852,(R u127 (R u117 Z2843 117) 127)⟩,⟨⟨Z309,Z4085,Z309,Z309⟩,(R u18 Z1093 18),Z2055,(R (R Z3224 u125 125) u128 128)⟩,⟨Z498,(R Z1286 u121 121),Z2258,Z3639⟩,⟨(R u109 Z659 109),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3911⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4017,(R u65 Z115 65),(R u65 Z115 65)⟩,Z950,(R u34 Z1922 34),(R Z2909 u128 128)⟩,⟨⟨Z335,Z4117,Z335,Z335⟩,Z1161,(R u34 Z2134 34),Z3337⟩,⟨Z543,(R (R Z1366 u31 31) u59 59),(R u109 Z2311 109),Z3724⟩,⟨Z724,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2653,Z3931⟩⟩,⟨⟨⟨Z176,Z4038,Z176,Z176⟩,(R u18 Z983 18),(R (R Z1984 u47 47) u55 55),Z3010⟩,⟨⟨Z377,Z4150,Z377,Z377⟩,Z1199,Z2198,Z3488⟩,⟨Z564,Z1399,(R u109 Z2362 109),Z3800⟩,⟨Z780,Z1764,Z2697,Z3952⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4059 u29 29),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1048 u29 29) u53 53),Z2025,(R (R Z3094 u59 59) u64 64)⟩,⟨(R u1 Z423 1),Z1226,Z2228,Z3572⟩,⟨Z618,Z1430,(R (R Z2458 u47 47) u64 64),Z3866⟩,⟨Z796,(R u34 Z1811 34),(R (R Z2778 u53 53) u62 62),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3999,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z914 82),(R u117 Z1881 117),(R u127 Z2850 127)⟩,⟨⟨Z316,Z4099,Z316,Z316⟩,(R u82 Z1108 82),Z2059,(R (R Z3228 u94 94) u125 125)⟩,⟨Z513,(R u18 Z1293 18),Z2265,Z3661⟩,⟨Z665,Z1512,(R (R Z2619 u55 55) u59 59),(R Z3917 u62 62)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4022,(R u65 Z125 65),(R u65 Z125 65)⟩,Z961,(R u98 Z1937 98),(R u61 (R u57 Z2918 57) 61)⟩,⟨⟨Z342,(R Z4123 u62 62),Z342,Z342⟩,(R Z1180 u95 95),(R u98 Z2151 98),Z3357⟩,⟨Z547,Z1371,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3760⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2665,Z3936⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4043,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z997 82),(R Z2006 u111 111),(R Z3016 u121 121)⟩,⟨⟨Z383,Z4156,Z383,Z383⟩,Z1211,Z2205,Z3495⟩,⟨Z593,Z1404,Z2367,Z3826⟩,⟨Z784,Z1778,(R u117 Z2732 117),Z3959⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4065,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u117 Z1058 117),Z2040,Z3101⟩,⟨(R u65 Z441 65),Z1230,Z2233,Z3579⟩,⟨Z645,Z1437,Z2472,Z3896⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1815 34),(R u117 Z2787 117),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4005,(R u1 Z90 1),(R u1 Z90 1)⟩,Z924,(R u109 Z1893 109),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z320,Z4106,Z320,Z320⟩,(R u82 Z1121 82),(R u57 Z2067 57),Z3317⟩,⟨Z524,(R u82 Z1323 82),Z2269,Z3683⟩,⟨Z681,Z1617,Z2640,Z3921⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4027,(R u65 Z129 65),(R u65 Z129 65)⟩,Z965,(R u98 Z1944 98),(R u61 (R u57 Z2930 57) 61)⟩,⟨⟨Z346,Z4137,Z346,Z346⟩,Z1186,(R u98 Z2158 98),Z3437⟩,⟨Z554,(R Z1389 u95 95),Z2329,Z3764⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1737 98),Z2679,Z3942⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4049 u62 62),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1007 82),Z2011,(R u127 Z3061 127)⟩,⟨⟨Z395,(R Z4167 u62 62),Z395,Z395⟩,Z1215,Z2216,Z3517⟩,⟨Z606,Z1421,Z2371,Z3831⟩,⟨Z788,Z1789,(R u117 Z2742 117),Z3963⟩⟩,⟨⟨⟨Z282,Z4071,Z282,Z282⟩,(R u117 Z1065 117),Z2044,Z3113⟩,⟨(R u65 Z449 65),Z1234,Z2247,Z3616⟩,⟨Z650,Z1442,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3901⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1829 98),Z2794,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4013,(R u1 Z100 1),(R u1 Z100 1)⟩,Z940,(R u34 Z1910 34),Z2901⟩,⟨⟨Z331,Z4112,Z331,Z331⟩,(R (R Z1153 u31 31) u55 55),(R u109 Z2097 109),Z3327⟩,⟨Z531,(R Z1337 u94 94),Z2274,Z3716⟩,⟨(R Z719 u80 80),(R (R (R Z1653 u80 80) u94 94) u95 95),Z2645,Z3925⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4033 u62 62),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z971 18),Z1958,(R u57 Z2969 57)⟩,⟨⟨Z350,Z4142,Z350,Z350⟩,Z1191,(R (R Z2191 u47 47) u59 59),Z3463⟩,⟨Z558,(R Z1393 u95 95),(R u109 Z2357 109),Z3791⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1746,Z2690,Z3946⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4054 u29 29),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1011 82),Z2017,Z3071⟩,⟨(R Z404 u80 80),Z1222,(R Z2221 u111 111),Z3539⟩,⟨(R Z614 u80 80),Z1426,Z2435,Z3860⟩,⟨Z792,(R Z1794 u97 97),(R (R u117 Z2750 117) u125 125),Z3967⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4077,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1082 18),Z2051,(R Z3120 u128 128)⟩,⟨Z486,Z1262,Z2254,Z3620⟩,⟨(R u109 Z654 109),Z1446,(R u34 (R u18 Z2560 18) 34),Z3906⟩,⟨(R u82 Z901 82),(R u98 Z1839 98),(R u127 (R u117 Z2834 117) 127),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3994,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z909 82),Z1856,(R u127 (R u117 Z2846 117) 127)⟩,⟨⟨Z310,Z4087,Z310,Z310⟩,(R u18 Z1094 18),Z2056,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R Z509 u66 66),(R Z1287 u121 121),Z2259,Z3641⟩,⟨(R u109 Z660 109),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2594,Z3912⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4018 u29 29),(R u65 Z116 65),(R u65 Z116 65)⟩,Z951,(R u34 Z1924 34),(R Z2910 u128 128)⟩,⟨⟨Z336,Z4118,Z336,Z336⟩,(R Z1177 u95 95),(R u34 Z2135 34),Z3339⟩,⟨Z544,(R (R Z1367 u31 31) u59 59),(R u109 Z2320 109),Z3726⟩,⟨Z735,(R u34 (R u1 Z1663 1) 34),Z2655,Z3932⟩⟩,⟨⟨⟨Z184,Z4039,Z184,Z184⟩,(R u18 Z984 18),Z1985,(R Z3012 u121 121)⟩,⟨⟨Z378,(R Z4151 u62 62),Z378,Z378⟩,Z1200,Z2199,Z3489⟩,⟨Z565,Z1400,(R u109 Z2363 109),Z3813⟩,⟨Z781,Z1769,Z2699,Z3954⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4061 u29 29),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1051,Z2028,(R (R Z3096 u59 59) u64 64)⟩,⟨(R u65 Z434 65),Z1227,Z2229,Z3575⟩,⟨Z619,Z1432,(R (R Z2459 u47 47) u64 64),Z3868⟩,⟨Z797,(R u34 Z1812 34),(R u117 Z2781 117),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R Z916 u66 66) 82),(R u117 (R u109 Z1886 109) 117),(R u127 Z2852 127)⟩,⟨⟨Z317,(R Z4101 u62 62),Z317,Z317⟩,(R u82 Z1109 82),Z2060,(R (R Z3229 u94 94) u128 128)⟩,⟨Z518,(R u18 Z1299 18),Z2266,Z3665⟩,⟨Z671,Z1514,(R (R Z2620 u55 55) u59 59),Z3918⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,Z962,(R u98 Z1938 98),(R u61 (R u57 Z2919 57) 61)⟩,⟨⟨Z343,Z4133,Z343,Z343⟩,(R Z1181 u95 95),(R u98 Z2152 98),Z3395⟩,⟨Z548,Z1381,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3761⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),Z2670,Z3938⟩⟩,⟨⟨⟨Z194,Z4044,Z194,Z194⟩,(R u82 Z998 82),(R Z2008 u111 111),(R u127 Z3049 127)⟩,⟨⟨Z386,(R Z4157 u62 62),Z386,Z386⟩,Z1212,Z2210,Z3496⟩,⟨Z594,Z1407,Z2368,Z3828⟩,⟨Z785,Z1779,(R u117 Z2733 117),(R Z3960 u62 62)⟩⟩,⟨⟨⟨Z262,Z4067,Z262,Z262⟩,(R u117 Z1059 117),Z2041,Z3107⟩,⟨(R u65 Z443 65),Z1231,Z2235,Z3602⟩,⟨Z646,Z1438,(R (R Z2482 u111 111) u128 128),Z3897⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),(R u117 Z2788 117),(R Z3980 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4006,(R u1 Z91 1),(R u1 Z91 1)⟩,Z934,(R u117 Z1894 117),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z328,Z4107,Z328,Z328⟩,Z1129,(R u57 Z2080 57),Z3318⟩,⟨Z525,(R u82 Z1328 82),Z2270,Z3684⟩,⟨Z702,(R (R Z1629 u31 31) u64 64),Z2641,Z3922⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4028,(R u65 Z130 65),(R u65 Z130 65)⟩,Z966,(R u98 Z1948 98),(R u61 (R u57 Z2931 57) 61)⟩,⟨⟨Z347,Z4139,Z347,Z347⟩,Z1187,(R u98 Z2160 98),Z3439⟩,⟨Z555,(R Z1390 u95 95),Z2342,Z3784⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1739 98),Z2680,Z3943⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4050 u29 29),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1008 82),Z2013,(R u127 Z3062 127)⟩,⟨(R Z400 u80 80),Z1216,(R Z2217 u111 111),Z3521⟩,⟨Z607,Z1423,Z2374,Z3832⟩,⟨Z789,Z1790,(R u117 Z2745 117),Z3964⟩⟩,⟨⟨⟨Z287,Z4072,Z287,Z287⟩,(R u117 Z1069 117),Z2045,Z3117⟩,⟨(R u65 Z450 65),Z1235,Z2250,Z3617⟩,⟨(R u109 Z651 109),Z1443,(R (R Z2487 u80 80) u128 128),(R Z3902 u29 29)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1836 98),Z2795,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4014,(R u1 Z101 1),(R u1 Z101 1)⟩,Z941,(R u34 Z1911 34),Z2904⟩,⟨⟨Z332,(R Z4113 u62 62),Z332,Z332⟩,(R (R Z1154 u31 31) u55 55),(R u109 Z2103 109),Z3328⟩,⟨Z539,Z1341,Z2275,Z3719⟩,⟨(R (R Z720 u80 80) u94 94),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2646,Z3926⟩⟩,⟨⟨⟨Z172,(R Z4034 u29 29),Z172,Z172⟩,(R u18 Z972 18),(R (R Z1979 u47 47) u55 55),Z3003⟩,⟨⟨Z351,Z4145,Z351,Z351⟩,Z1192,(R (R Z2193 u47 47) u59 59),Z3464⟩,⟨Z559,Z1394,(R u109 Z2358 109),Z3792⟩,⟨(R (R Z776 u95 95) u111 111),Z1751,Z2691,Z3947⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4056 u29 29),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1012 82),Z2019,Z3091⟩,⟨(R Z405 u80 80),Z1223,(R Z2222 u111 111),Z3540⟩,⟨Z615,Z1427,Z2446,Z3861⟩,⟨Z793,(R Z1795 u97 97),(R (R u117 Z2751 117) u125 125),Z3969⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4078 u62 62),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1083 18),Z2052,(R Z3122 u128 128)⟩,⟨Z489,Z1267,Z2255,Z3632⟩,⟨Z656,Z1490,(R u98 (R u82 Z2577 82) 98),Z3907⟩,⟨(R u82 Z902 82),(R u98 Z1840 98),(R u127 Z2837 127),Z3988⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
