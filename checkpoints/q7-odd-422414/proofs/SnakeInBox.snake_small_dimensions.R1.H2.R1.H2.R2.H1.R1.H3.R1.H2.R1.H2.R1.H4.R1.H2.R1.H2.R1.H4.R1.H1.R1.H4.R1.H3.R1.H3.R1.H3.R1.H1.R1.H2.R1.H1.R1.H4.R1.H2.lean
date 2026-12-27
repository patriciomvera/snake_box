import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2514915 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 10469900316) (lf 286727) (lf 286727)) (lf 3825541159) (lf 129207314784459) (lf 1657386792527724592)) (node (node (lf 114910844559503) (lf 12483231802) (lf 114910844559503) (lf 114910844559503)) (lf 97318524477583) (lf 6107619411) (lf 3408159)) (node (lf 119307280490633) (lf 101167352135830) (lf 51133398212635) (lf 3359055)) (node (lf 86441664369572614550765582) (lf 1548465) (lf 1941733) (lf 3506553))) (node (node (node (lf 109962438246537) (lf 10604183582) (lf 109962438246537) (lf 109962438246537)) (lf 1400875) (lf 7315496973) (lf 68727597867093)) (node (node (lf 5570256915) (lf 128656685744206) (lf 5570256915) (lf 5570256915)) (lf 97318524526737) (lf 6241820693) (lf 3244331)) (node (lf 32437673615379) (lf 12416639129) (lf 8389369947) (lf 3342685)) (node (lf 2214830105) (lf 125358554317000) (lf 62129454243913) (lf 83572547584016))) (node (node (node (lf 13758603405) (lf 11677491246) (lf 13758603405) (lf 13758603405)) (lf 15772016811) (lf 12322848423588720590862) (lf 1711436585663037532)) (node (node (lf 30238650343447) (lf 14630649946) (lf 30238650343447) (lf 30238650343447)) (lf 12483723443) (lf 12617996333166656798742) (lf 3473719)) (node (lf 981886983952629915) (lf 102816351084699) (lf 778327) (lf 3506535)) (node (lf 417827) (lf 117661570236615) (lf 1630362445917470762) (lf 9664659472))) (node (node (node (lf 11745239183) (lf 12214640694) (lf 11745239183) (lf 11745239183)) (lf 15906250925) (lf 7583965261) (lf 3482023)) (node (node (lf 117658348617879) (lf 15436054630) (lf 117658348617879) (lf 117658348617879)) (lf 9002857885867424759956) (lf 66526426882121) (lf 3277119)) (node (lf 121506572181645) (lf 12685107381) (lf 1585318752055656480) (lf 3482023)) (node (lf 30239724199943) (lf 14564335817) (lf 68726792478765) (lf 10201464856)))) (node (node (node (node (lf 1543626759) (lf 95668115193886) (lf 1543626759) (lf 1543626759)) (lf 7046897705) (lf 14698537163) (lf 7852417075)) (node (node (lf 114910844690577) (lf 14630469699) (lf 114910844690577) (lf 114910844690577)) (lf 96768768688270) (lf 102157552558725185994768402) (lf 3522847)) (node (lf 7969714099905612644488) (lf 31339772813337) (lf 12765570287955624935450) (lf 3539279)) (node (lf 88521357582479) (lf 1450145) (lf 1612345848116297798) (lf 3391869))) (node (node (node (lf 1400973) (lf 12482723875) (lf 1400973) (lf 1400973)) (lf 58827831894059) (lf 14832771277) (lf 16443539668)) (node (node (lf 29139004497941) (lf 119861129461846) (lf 29139004497941) (lf 29139004497941)) (lf 11879653521) (lf 14295916693) (lf 3440943)) (node (lf 10404224882845128286226) (lf 833265998702641304) (lf 68725718605853) (lf 3440993)) (node (lf 88521357631633) (lf 56630687899719) (lf 66528037642313) (lf 95667175669776))) (node (node (node (lf 918828892453732493) (lf 11677769774) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288703019) (lf 114363102478534) (lf 778303)) (node (node (lf 47832447000599) (lf 15436914790) (lf 47832447000599) (lf 47832447000599)) (lf 4094074931) (lf 119311441649815) (lf 3211577)) (node (lf 51131384569883) (lf 103366643761306) (lf 6376087631) (lf 3342697)) (node (lf 434221) (lf 5436416071) (lf 129207851638955) (lf 10200834072))) (node (node (node (lf 113811198713999) (lf 12214730806) (lf 113811198713999) (lf 113811198713999)) (lf 8707709976289488486540) (lf 114912858316945) (lf 3244303)) (node (node (lf 84628054144109948558278664) (lf 983152) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 31339772796951) (lf 8120901705) (lf 3178821)) (node (lf 8117288054694580748428) (lf 12685058205) (lf 1859683) (lf 3391859)) (node (lf 88859811084653856798556166) (lf 14564270217) (lf 110016382146554406048989228) (lf 10469269532)))) (node (node (node (node (lf 4764917767) (lf 113260301500446) (lf 4764917767) (lf 4764917767)) (lf 15637749927) (lf 1679437) (lf 203417436438578)) (node (node (lf 7674638256168252850316) (lf 917571) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695688749) (lf 14631485651) (lf 3260709)) (node (lf 7969822190145161560200) (lf 66524279136281) (lf 990912328639266970) (lf 3359063)) (node (lf 87971601793166) (lf 680003) (lf 127008828350631) (lf 3506557))) (node (node (node (lf 1663119) (lf 1876003) (lf 1663119) (lf 1663119)) (lf 102816082665643) (lf 15906480269) (lf 66527500640313)) (node (node (lf 117108525703317) (lf 128657222615126) (lf 117108525703317) (lf 117108525703317)) (lf 3691421747) (lf 16443482325) (lf 3178801)) (node (lf 120407194837147) (lf 33539064422427) (lf 6241755165) (lf 3539297)) (node (lf 10805829777) (lf 56630687883271) (lf 108807751456828358694338600) (lf 113259361976336))) (node (node (node (lf 25840603766799) (lf 11677859886) (lf 25840603766799) (lf 25840603766799)) (lf 7315267629) (lf 113813011087502) (lf 3195139)) (node (node (lf 30238650327047) (lf 1876080) (lf 30238650327047) (lf 30238650327047)) (lf 7852236853) (lf 972895731106496662) (lf 3359035)) (node (lf 85837127663781805736280076) (lf 68723570860085) (lf 6375989279) (lf 3457387)) (node (lf 1876137) (lf 7047094345) (lf 129758144315562) (lf 10201096216))) (node (node (node (lf 113811198828687) (lf 113262180548666) (lf 113811198828687) (lf 113811198828687)) (lf 26941189316623) (lf 114912791167120) (lf 3424537)) (node (lf 84122774184073) (lf 11437260579666835947558) (lf 119311441666201) (lf 3293509)) (node (lf 8117414157133615890572) (lf 4228341807) (lf 15705342179) (lf 3539315)) (node (lf 127005875314855) (lf 50033081294923) (lf 130307833233580) (lf 10469531676)))) (node (node (node (node (lf 40133852274697) (lf 15369224222) (lf 40133852274697) (lf 40133852274697)) (lf 12416524425) (lf 6241787981) (lf 8121131093)) (node (node (lf 1812111379) (lf 119860592590926) (lf 1812111379) (lf 1812111379)) (lf 62125695639569) (lf 7852433491) (lf 3211559)) (node (lf 50029859676187) (lf 11511308765289616048152) (lf 120410617757850) (lf 3359067)) (node (lf 2214846493) (lf 1679561) (lf 127558852591782) (lf 3441023))) (node (node (node (lf 909820593553129612) (lf 983075) (lf 909820593553129612) (lf 909820593553129612)) (lf 129205167038635) (lf 44535523106831) (lf 1693419987324829752)) (node (node (lf 17044108140563) (lf 14630559834) (lf 17044108140563) (lf 17044108140563)) (lf 3691405331) (lf 48934106587159) (lf 3424565)) (node (lf 12550660251) (lf 11584834534455803985946) (lf 121510733389981) (lf 3359079)) (node (lf 10805780625) (lf 118211393167559) (lf 1925227) (lf 15369109520))) (node (node (node (lf 43432789794823) (lf 12214362166) (lf 43432789794823) (lf 43432789794823)) (lf 11611234445) (lf 5436465225) (lf 3326211)) (node (node (lf 118208171548823) (lf 1876092) (lf 118208171548823) (lf 118208171548823)) (lf 12148170901) (lf 5973401685) (lf 3178813)) (node (lf 103914386186381) (lf 68723570810909) (lf 6241853473) (lf 3375473)) (node (lf 125356406571176) (lf 14027399367) (lf 68727060930667) (lf 10201374744))) (node (node (node (lf 26939175837705) (lf 15369453626) (lf 26939175837705) (lf 26939175837705)) (lf 11142112670088899674126) (lf 5839167571) (lf 3391773)) (node (lf 119307280507017) (lf 101717107957927) (lf 119311240331416) (lf 3342663)) (node (lf 18144022421519) (lf 4228243487) (lf 893029) (lf 3408249)) (node (lf 126456052383911) (lf 12175328519691929477186) (lf 62129722499121) (lf 10469810204))))) (node (node (node (node (node (lf 548871) (lf 10469965852) (lf 548871) (lf 548871)) (lf 7046766631) (lf 14698520779) (lf 1657386792259289136)) (node (node (lf 97316510998665) (lf 12483264570) (lf 97316510998665) (lf 97316510998665)) (lf 792729753094504590) (lf 50033618214931) (lf 3440927)) (node (lf 119309428007061) (lf 101167352037526) (lf 50033349713947) (lf 3408207)) (node (lf 86441664369572064459407374) (lf 1548449) (lf 2007269) (lf 3187075))) (node (node (node (lf 109962438312073) (lf 10604216350) (lf 109962438312073) (lf 109962438312073)) (lf 32438747504683) (lf 14027432139) (lf 68727597867061)) (node (node (lf 5570453523) (lf 13825343566) (lf 5570453523) (lf 5570453523)) (lf 11879702697) (lf 7852433429) (lf 3309867)) (node (lf 50029859659795) (lf 101717107875993) (lf 6241869853) (lf 3318163)) (node (lf 2214830097) (lf 1630279) (lf 62129454243881) (lf 85771570872336))) (node (node (node (lf 95118293082253) (lf 113261375242286) (lf 95118293082253) (lf 95118293082253)) (lf 15772115115) (lf 12322848423038629232654) (lf 1711436585663037500)) (node (node (lf 47830836387863) (lf 14630715482) (lf 47830836387863) (lf 47830836387863)) (lf 12483739827) (lf 12617996332616565440534) (lf 3506487)) (node (lf 1286173) (lf 846779546229620890) (lf 778319) (lf 3178857)) (node (lf 811043) (lf 126457663258823) (lf 1630362445917274154) (lf 9664692240))) (node (node (node (lf 13892722831) (lf 15369420854) (lf 13892722831) (lf 13892722831)) (lf 12684992653) (lf 7583965257) (lf 3514795)) (node (node (lf 117659959230615) (lf 15704391786) (lf 117659959230615) (lf 117659959230615)) (lf 1499191) (lf 66526426882073) (lf 3326271)) (node (lf 121508719730837) (lf 12685107373) (lf 1585318752055590944) (lf 3506545)) (node (lf 56628540203047) (lf 15638077641) (lf 68727060930637) (lf 10201530392)))) (node (node (node (node (lf 2617368583) (lf 100066161770526) (lf 2617368583) (lf 2617368583)) (lf 11879653543) (lf 15772278987) (lf 6644457523)) (node (node (lf 6493974569610265067656) (lf 1876035) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 96768768655502) (lf 120410953392339) (lf 3178789)) (node (lf 7969822190145161576596) (lf 66524279136309) (lf 12765570287405265141786) (lf 3162451)) (node (lf 87421577519247) (lf 103366442483872) (lf 1612345848116297766) (lf 3416479))) (node (node (node (lf 1663117) (lf 13825064995) (lf 1663117) (lf 1663117)) (lf 10994520702001000833058) (lf 15906513101) (lf 66528306077785)) (node (node (lf 46731190542357) (lf 14362124374) (lf 46731190542357) (lf 46731190542357)) (lf 797232803100295312) (lf 14832836821) (lf 3457327)) (node (lf 10404369013426366930962) (lf 1531963) (lf 8389369941) (lf 3473761)) (node (lf 10805829789) (lf 56630687948871) (lf 66528037642281) (lf 100065222246416))) (node (node (node (lf 1171471) (lf 15369355310) (lf 1171471) (lf 1171471)) (lf 4094009387) (lf 936862535504150670) (lf 25636356158)) (node (node (lf 30238650327059) (lf 15704342629) (lf 30238650327059) (lf 30238650327059)) (lf 7852171315) (lf 118211661586583) (lf 3277113)) (node (lf 85835946946058649289785356) (lf 102816283967642) (lf 6376087583) (lf 3359083)) (node (lf 10773348927599370633250) (lf 5973286983) (lf 129758144512202) (lf 95667712540696))) (node (node (node (lf 11745353871) (lf 12214796342) (lf 11745353871) (lf 11745353871)) (lf 1433647) (lf 114912858284177) (lf 3522833)) (node (node (lf 84628054252200188107210772) (lf 1015920) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 34638441930791) (lf 5973286937) (lf 3195205)) (node (lf 8117414157133615939732) (lf 12684992669) (lf 7181492323) (lf 3424627)) (node (lf 88859811120682653817520134) (lf 15638012041) (lf 110016824868412175078228012) (lf 95667980976156)))) (node (node (node (node (lf 4765048839) (lf 117658348077086) (lf 4765048839) (lf 4765048839)) (lf 12416589993) (lf 5436448843) (lf 203416228479026)) (node (node (lf 7674638256168252850312) (lf 983107) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688745) (lf 1744981) (lf 3309861)) (node (lf 1269787) (lf 66524279119897) (lf 120960977617050) (lf 3408215)) (node (lf 87971601760398) (lf 811075) (lf 127558852821190) (lf 3359103))) (node (node (node (lf 1400987) (lf 15435874339) (lf 1400987) (lf 1400987)) (lf 11745468587) (lf 8707854109071898132620) (lf 1693419988130267224)) (node (node (lf 116560313385109) (lf 14362214486) (lf 116560313385109) (lf 116560313385109)) (lf 3959857203) (lf 14832803989) (lf 3211569)) (node (lf 12550643867) (lf 32439015923739) (lf 8389369885) (lf 3162467)) (node (lf 88521223381137) (lf 98530627489893313900199942) (lf 128108608430249) (lf 117657408552976))) (node (node (node (lf 43432789811215) (lf 11677925422) (lf 43432789811215) (lf 43432789811215)) (lf 7315365933) (lf 1712209) (lf 3227907)) (node (node (lf 47830836371463) (lf 983141) (lf 47830836371463) (lf 47830836371463)) (lf 93091568025198314593337364) (lf 118761685827734) (lf 3391803)) (node (lf 85837127663781805736230924) (lf 33539064438813) (lf 6376104025) (lf 3244397)) (node (lf 1482925) (lf 5436416009) (lf 1062978719843958954) (lf 113259898847256))) (node (node (node (lf 927837191354318991) (lf 117660227125306) (lf 927837191354318991) (lf 927837191354318991)) (lf 34637904994319) (lf 114912656949392) (lf 3490073)) (node (lf 101715094462613) (lf 11437260579666835947542) (lf 119311374647496) (lf 3342661)) (node (lf 1302559) (lf 4228341791) (lf 1876069) (lf 3309941)) (node (lf 127005875364007) (lf 58829979639883) (lf 130307430383788) (lf 113260167282716)))) (node (node (node (node (lf 92919001391241) (lf 126454441230366) (lf 92919001391241) (lf 92919001391241)) (lf 15637881001) (lf 7315529805) (lf 8121131061)) (node (node (lf 1812127763) (lf 13825253454) (lf 1812127763) (lf 1812127763)) (lf 11215841098488869093392) (lf 6241853525) (lf 3309863)) (node (lf 32437539397651) (lf 12416639157) (lf 1810525) (lf 3391835)) (node (lf 2214846489) (lf 1745097) (lf 127008761233574) (lf 3473791))) (node (node (node (lf 10537279629) (lf 1015843) (lf 10537279629) (lf 10537279629)) (lf 15772000427) (lf 43435743043599) (lf 68727329366109)) (node (node (lf 30238247673875) (lf 15369715802) (lf 30238247673875) (lf 30238247673875)) (lf 92484965266054652776169490) (lf 48934106488855) (lf 3359031)) (node (lf 14698143899) (lf 11584834533905444192282) (lf 121510666338508) (lf 3408231)) (node (lf 725166411895472272) (lf 127007486189767) (lf 59930565173323) (lf 126453501706256))) (node (node (node (lf 43433863667727) (lf 113261912113206) (lf 43433863667727) (lf 43433863667727)) (lf 15906218155) (lf 7583965263) (lf 3350935)) (node (node (lf 118209782161559) (lf 128658296356966) (lf 118209782161559) (lf 118209782161559)) (lf 12685090997) (lf 5973401673) (lf 3244349)) (node (lf 103914654638221) (lf 68723570745373) (lf 6241787937) (lf 3408241)) (node (lf 1368103) (lf 14564270279) (lf 62129722712141) (lf 15369175064))) (node (node (node (lf 82209907429036952849072136) (lf 126456320278586) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11142112670088899641358) (lf 6107603027) (lf 3490077)) (node (lf 119309428007063) (lf 101717107957911) (lf 1794139) (lf 3162443)) (node (lf 17044242358287) (lf 11732412989545260630046) (lf 958565) (lf 3424633)) (node (lf 126456052433063) (lf 120410416455883) (lf 62129454063665) (lf 15369207836))))) (node (node (node (node (node (lf 1161964990027153414) (lf 10469998620) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 3825606697) (lf 15772262603) (lf 13577312604388730732592)) (node (node (lf 114910844559501) (lf 13825065027) (lf 114910844559501) (lf 114910844559501)) (lf 96768768688294) (lf 5839151123) (lf 3473695)) (node (lf 119309428007049) (lf 100617260679318) (lf 12765570287955625001034) (lf 3457359)) (node (lf 88521357615255) (lf 1515697) (lf 1892455) (lf 3219847))) (node (node (node (lf 1171597) (lf 11677319203) (lf 1171597) (lf 1171597)) (lf 58827026571307) (lf 14832738507) (lf 68727329169461)) (node (node (lf 1220629) (lf 13825409102) (lf 1220629) (lf 1220629)) (lf 11879702673) (lf 14564368595) (lf 3326251)) (node (lf 50031738740763) (lf 12416622745) (lf 68725718605909) (lf 3375457)) (node (lf 2214797329) (lf 47834058006599) (lf 66527500755017) (lf 86871082516496))) (node (node (node (lf 112710479126669) (lf 117659421818926) (lf 112710479126669) (lf 112710479126669)) (lf 1053944579064430763) (lf 114912858300615) (lf 1711436585662906428)) (node (node (lf 30238247673863) (lf 14630748250) (lf 30238247673863) (lf 30238247673863)) (lf 1482805) (lf 119311441748167) (lf 3522871)) (node (lf 33537319477275) (lf 103366643826858) (lf 778271) (lf 3211625)) (node (lf 335907) (lf 126458200129735) (lf 1630361895557480490) (lf 85772107743256))) (node (node (node (lf 96217938927759) (lf 126456051843126) (lf 96217938927759) (lf 96217938927759)) (lf 15906349229) (lf 5436416017) (lf 3547567)) (node (node (lf 117659959279767) (lf 15704457322) (lf 117659959279767) (lf 117659959279767)) (lf 34638441930803) (lf 8120901717) (lf 3350935)) (node (lf 121508719730829) (lf 12685107357) (lf 1585318751787155488) (lf 3539313)) (node (lf 56628003266567) (lf 14027399305) (lf 68727060930605) (lf 10201563160)))) (node (node (node (node (lf 4764852231) (lf 102265185058846) (lf 4764852231) (lf 4764852231)) (lf 12416524455) (lf 15772377291) (lf 203417436569682)) (node (node (lf 7674566190327676371080) (lf 15435874371) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 96218677297294) (lf 14363033811) (lf 3195173)) (node (lf 7969822186296669536392) (lf 31339772715033) (lf 121510733439131) (lf 3277139)) (node (lf 720663361889681550) (lf 581699) (lf 1612345848116068390) (lf 3441021))) (node (node (node (lf 1269903) (lf 14362001443) (lf 1269903) (lf 1269903)) (lf 10994736874783114616866) (lf 14027432077) (lf 66528306077753)) (node (node (lf 10182981059645553156114) (lf 15369683030) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1466419) (lf 16443449557) (lf 3506479)) (node (lf 10671595675) (lf 34638710399027) (lf 6241820701) (lf 3490145)) (node (lf 88521357598865) (lf 47834057990151) (lf 62129453998121) (lf 102264245534736))) (node (node (node (lf 17043571204103) (lf 126455514972206) (lf 17043571204103) (lf 17043571204103)) (lf 7315234859) (lf 114363102478478) (lf 3162371)) (node (node (lf 47830836371475) (lf 15705350250) (lf 47830836371475) (lf 47830836371475)) (lf 4094107701) (lf 118761685926086) (lf 3309881)) (node (lf 85837127537679366701088780) (lf 1548349) (lf 6376054863) (lf 3391851)) (node (lf 1417385) (lf 7047028807) (lf 129758144512170) (lf 100065759117336))) (node (node (node (lf 13892837519) (lf 12214829110) (lf 13892837519) (lf 13892837519)) (lf 26941189349415) (lf 114912791199944) (lf 3178773)) (node (node (lf 84628054252200188107210760) (lf 1015928) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339772698647) (lf 8120901657) (lf 3227973)) (node (lf 8117414157133615939724) (lf 851282596235411612) (lf 106993846205060452603936802) (lf 3473779)) (node (lf 100617059377319) (lf 8560262142083443769480) (lf 130307900154029) (lf 100066027552796)))) (node (node (node (node (lf 13745036271623) (lf 119857371365406) (lf 13745036271623) (lf 13745036271623)) (lf 11879653513) (lf 6241755211) (lf 2007157)) (node (node (lf 7674638256168252833928) (lf 1015875) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688721) (lf 5973385299) (lf 3326245)) (node (lf 17044376608787) (lf 66524279021593) (lf 120960977551514) (lf 3424599)) (node (lf 87421510402190) (lf 630857) (lf 127558852821158) (lf 3383707))) (node (node (node (lf 1663131) (lf 15704342563) (lf 1663131) (lf 1663131)) (lf 129204361732267) (lf 1695823) (lf 1693419988130267192)) (node (node (lf 116560313417877) (lf 14362280022) (lf 116560313417877) (lf 116560313417877)) (lf 32439284424723) (lf 1761367) (lf 3162419)) (node (lf 14698127515) (lf 11584834534455804051498) (lf 105181121517887267174711324) (lf 3309923)) (node (lf 10805813401) (lf 98531217785703672605851654) (lf 128108541542600) (lf 119856431841296))) (node (node (node (lf 43433863553039) (lf 11677958190) (lf 43433863553039) (lf 43433863553039)) (lf 11879686315) (lf 5436465229) (lf 3260675)) (node (node (lf 47832447049751) (lf 1876088) (lf 47832447049751) (lf 47832447049751)) (lf 12416622771) (lf 118211594469526) (lf 3506491)) (node (lf 103914386186389) (lf 68723570860077) (lf 6376071249) (lf 3309933)) (node (lf 1876141) (lf 7047159881) (lf 129207784521898) (lf 117657945423896))) (node (node (node (lf 1187857) (lf 119859250413626) (lf 1187857) (lf 1187857)) (lf 25841409253391) (lf 1728595) (lf 3522841)) (node (lf 119307280507029) (lf 11437260579666835849238) (lf 119311374647448) (lf 3162439)) (node (lf 18144022454295) (lf 4228309039) (lf 827491) (lf 3252619)) (node (lf 100067236446375) (lf 12175256455500821782594) (lf 62129722695761) (lf 117658213859356)))) (node (node (node (node (lf 110511187435657) (lf 128653464518686) (lf 110511187435657) (lf 110511187435657)) (lf 15637749897) (lf 5436448781) (lf 8389566549)) (node (node (lf 3422740499) (lf 15369617486) (lf 3422740499) (lf 3422740499)) (lf 11216124826914660876304) (lf 7852466261) (lf 3326247)) (node (lf 50029725442067) (lf 101717107974297) (lf 6241869909) (lf 3490139)) (node (lf 2214846481) (lf 1745101) (lf 1908841) (lf 3506559))) (node (node (node (lf 11611021453) (lf 100067235512366) (lf 11611021453) (lf 11611021453)) (lf 12550791339) (lf 12322848423588720623686) (lf 68727329366077)) (node (node (lf 47830433718291) (lf 126458467762266) (lf 47830433718291) (lf 47830433718291)) (lf 102816619602099) (lf 12617996333166656897094) (lf 3408183)) (node (lf 120409073901723) (lf 103916399648939) (lf 121510263619740) (lf 3424615)) (node (lf 319523) (lf 127008023060679) (lf 59930564976683) (lf 128652524994576))) (node (node (node (lf 9961593105863934074886) (lf 117659958689846) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12685025453) (lf 5436465169) (lf 3416479)) (node (node (lf 118209782210711) (lf 15435956326) (lf 118209782210711) (lf 118209782210711)) (lf 12416622741) (lf 8120901719) (lf 3309885)) (node (lf 121506840682637) (lf 11658617006051033448476) (lf 5973352481) (lf 3441009)) (node (lf 30239724216359) (lf 15638012103) (lf 62129722712109) (lf 126454038577176))) (node (node (node (lf 79724190736521) (lf 128655343566906) (lf 79724190736521) (lf 79724190736521)) (lf 11142112669538808283150) (lf 50033483997203) (lf 3522845)) (node (lf 119307817394325) (lf 100617327796375) (lf 51133398278219) (lf 3244363)) (node (lf 86441664369572614550798358) (lf 1548473) (lf 1876195) (lf 3449251)) (node (lf 1384489) (lf 129206509478091) (lf 1657386792527921232) (lf 126454307012636))))) (node (node (node (node (node (lf 2617319431) (lf 10603487262) (lf 2617319431) (lf 2617319431)) (lf 7046832169) (lf 129207314800843) (lf 7852548179)) (node (node (lf 114910844559497) (lf 14362001475) (lf 114910844559497) (lf 114910844559497)) (lf 792729753094504590) (lf 6107586579) (lf 3490079)) (node (lf 6789122479188201341064) (lf 1515577) (lf 12765570287955625000986) (lf 3490127)) (node (lf 88521357615247) (lf 1515681) (lf 57731273482311) (lf 3375485))) (node (node (node (lf 1269901) (lf 12214255651) (lf 1269901) (lf 1269901)) (lf 58827831877675) (lf 15906480331) (lf 112434676557187076642734132)) (node (node (lf 15944596496403) (lf 13825441870) (lf 15944596496403) (lf 15944596496403)) (lf 11879686289) (lf 14832804051) (lf 3359023)) (node (lf 50031738707987) (lf 12416524441) (lf 68725718605901) (lf 3408225)) (node (lf 88521357631641) (lf 56630151028807) (lf 66527500754985) (lf 9663963152))) (node (node (node (lf 112711552966797) (lf 119858445107246) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 114912858267791) (lf 1711436585126035516)) (node (node (lf 47830433718279) (lf 15435874405) (lf 47830433718279) (lf 47830433718279)) (lf 3825639475) (lf 119311441748119) (lf 3178809)) (node (lf 33537051025429) (lf 103366643826842) (lf 6376087639) (lf 3309929)) (node (lf 434217) (lf 1646665) (lf 130307900334251) (lf 86871619387416))) (node (node (node (lf 113810124972175) (lf 128655075131446) (lf 113810124972175) (lf 113810124972175)) (lf 15906218125) (lf 7583965201) (lf 3383707)) (node (node (lf 1253401) (lf 15704490090) (lf 1253401) (lf 1253401)) (lf 31339772796967) (lf 5973385241) (lf 3547567)) (node (lf 6936696433977169445004) (lf 103916399599773) (lf 1585317652275527712) (lf 3359091)) (node (lf 56628540137479) (lf 15638143177) (lf 68726792233005) (lf 86871887822876)))) (node (node (node (node (lf 2617434119) (lf 10603749406) (lf 2617434119) (lf 2617434119)) (lf 11342766217) (lf 1053962173398221003) (lf 203417436569650)) (node (node (lf 7674638247921714299016) (lf 15704342595) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 14631469267) (lf 3227941)) (node (lf 7969822190145161576584) (lf 66524279136297) (lf 120960977617098) (lf 3342675)) (node (lf 87971601793174) (lf 614467) (lf 1612345298024710182) (lf 3473789))) (node (node (node (lf 1400975) (lf 14630469667) (lf 1400975) (lf 1400975)) (lf 10994736881380184383522) (lf 15906611405) (lf 66528305946681)) (node (node (lf 99516339658901) (lf 126458199326806) (lf 99516339658901) (lf 99516339658901)) (lf 32439284441139) (lf 14564368533) (lf 3522863)) (node (lf 102815008792731) (lf 33539064487963) (lf 8389369933) (lf 3514795)) (node (lf 10805829785) (lf 56630151012359) (lf 108807456308923179341512744) (lf 9664225296))) (node (node (node (lf 43431850270727) (lf 128654538260526) (lf 43431850270727) (lf 43431850270727)) (lf 4094042157) (lf 114363102445710) (lf 3187075)) (node (node (lf 47832446984211) (lf 917605) (lf 47832446984211) (lf 47832446984211)) (lf 7852204085) (lf 118761685926038) (lf 3326265)) (node (lf 85837127663781805736280084) (lf 33539064504349) (lf 6376054815) (lf 3441003)) (node (lf 1482921) (lf 5973352521) (lf 1062978719843958954) (lf 102264782405656))) (node (node (node (lf 13892968591) (lf 12482797626) (lf 13892968591) (lf 13892968591)) (lf 26941189349391) (lf 114912791199888) (lf 3375385)) (node (lf 84628054252200188107194376) (lf 30239992635415) (lf 119311441764505) (lf 3260741)) (node (lf 8117414155484147122316) (lf 4228341815) (lf 15436906723) (lf 3506547)) (node (lf 127005338443943) (lf 1663051) (lf 130307833233612) (lf 102265050841116)))) (node (node (node (node (lf 22541666230281) (lf 10604027934) (lf 22541666230281) (lf 22541666230281)) (lf 15637815465) (lf 7315497035) (lf 8389599349)) (node (node (lf 1543675923) (lf 117661569302606) (lf 1543675923) (lf 1543675923)) (lf 62125695672337) (lf 6241820755) (lf 3162407)) (node (lf 32437673631771) (lf 11511025036863824265240) (lf 990912328639266970) (lf 3490135)) (node (lf 1318945) (lf 11953940565911115726914) (lf 1044962122311188646) (lf 3408255))) (node (node (node (lf 1663147) (lf 917539) (lf 1663147) (lf 1663147)) (lf 12550774955) (lf 44535523139599) (lf 1693419988130136120)) (node (node (lf 1237015) (lf 14362312790) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 48934106587207) (lf 3309875)) (node (lf 120409073885339) (lf 11584834534455804051482) (lf 121510733455517) (lf 3342691)) (node (lf 10805813393) (lf 98531217821732469624815622) (lf 128108407095464) (lf 9664503824))) (node (node (node (lf 25840603750407) (lf 102266795671606) (lf 25840603750407) (lf 25840603750407)) (lf 12684992683) (lf 62127843434573) (lf 3293443)) (node (node (lf 100615985504407) (lf 1015909) (lf 100615985504407) (lf 100615985504407)) (lf 12685058227) (lf 1777753) (lf 3522875)) (node (lf 121506572230805) (lf 68723570860061) (lf 6241853521) (lf 3285391)) (node (lf 1876149) (lf 7047028745) (lf 1941613) (lf 119856968712216))) (node (node (node (lf 44533509398543) (lf 12483076154) (lf 44533509398543) (lf 44533509398543)) (lf 11142112670088899674150) (lf 50033618231379) (lf 3244315)) (node (lf 101715094462601) (lf 11437260579116744491030) (lf 119311374549144) (lf 3211591)) (node (lf 18144022454287) (lf 4228309023) (lf 860261) (lf 3375481)) (node (lf 126455515512999) (lf 12175328513094859710530) (lf 62129722695729) (lf 119857237147676)))) (node (node (node (node (lf 110512261243017) (lf 10604118046) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123400) (lf 7315628109) (lf 8389566517)) (node (node (lf 5570224147) (lf 126457662455886) (lf 5570224147) (lf 5570224147)) (lf 11879702701) (lf 7852499029) (lf 3162411)) (node (lf 50031738724379) (lf 12416639145) (lf 6241869901) (lf 3244381)) (node (lf 18143888220177) (lf 1876173) (lf 66528037642343) (lf 3539327))) (node (node (node (lf 11611119757) (lf 102266258800686) (lf 11611119757) (lf 11611119757)) (lf 129205167055019) (lf 12322848423588720623630) (lf 68727329235005)) (node (node (lf 17044108140551) (lf 128657491050586) (lf 17044108140551) (lf 17044108140551)) (lf 12215287987) (lf 12617996333166656897046) (lf 3424567)) (node (lf 14698373275) (lf 103916399648923) (lf 778331) (lf 3457383)) (node (lf 352291) (lf 127008023109831) (lf 1630362445917470794) (lf 9664593936))) (node (node (node (lf 10671497359) (lf 119858981978166) (lf 10671497359) (lf 10671497359)) (lf 11879686285) (lf 62127843434513) (lf 3449251)) (node (node (lf 100066162573463) (lf 15436021862) (lf 100066162573463) (lf 100066162573463)) (lf 12685058197) (lf 5973401625) (lf 3244351)) (node (lf 103914386137229) (lf 11658900734476825231388) (lf 1585318752055656528) (lf 3457393)) (node (lf 56628540153895) (lf 13490512009) (lf 68726792478797) (lf 128653061865496))) (node (node (node (lf 97316511015049) (lf 12483166266) (lf 97316511015049) (lf 97316511015049)) (lf 97318524510375) (lf 5704933395) (lf 3359007)) (node (lf 101715094446217) (lf 101167352135846) (lf 51133398278171) (lf 3342667)) (node (lf 86441664369572614550798350) (lf 12685025441) (lf 1908965) (lf 3473785)) (node (lf 3288670247) (lf 13893214411) (lf 1657386792527921200) (lf 128653330300956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1622477c5430879 0x162a478c38d0726 0xe82479c1bd0386 0xf6422648f587c2) (w 0xe8c26648f788a2 0x23ee028827891f3 0x19fa47ec7950e71 0x1df4354467f8f2a)) (q (w 0x23fe27687dc8d53 0x13b43f049018b3e 0x11a4226490391d2 0x23fe47f88de920b) (w 0x1d72483c77d0ef5 0x13e2484c77b0efa 0x13c41d0490b87c2 0x1a9e3ca86a6921b))) (q (q (w 0x1dec487c77d0e51 0x244e31b85651223 0x21ea48ac59f0c65 0x1c9248bc8bd024a) (w 0x246e0c089198cfe 0x247633387930c95 0x1c9248fc7950eed 0x1e543c949218f2a)) (q (w 0x192c492c7251247 0x1dda494c565124f 0x24542c4892b91fa 0x1e54368492d8b3e) (w 0x237423387ba8da3 0x24c623387a4925f 0x198439f4933903e 0x1dda49bc58f126b)))) (q (q (q (w 0x24e632589239246 0x143a48fc91f0d75 0x8442db493b880e 0x24fe21188f4927b) (w 0x1e543ac4941889e 0xe824a2c7931287 0x18da4a3c46908d6 0x199434449499222)) (q (w 0x1bb43ba87529297 0xa322f5c3970bd6 0x78c13b4753847e 0x253e3538758929b) (w 0x1e7a4a8c79d0c95 0x1a26344864b0cca 0x254e35587610d09 0x20324aac3a3089d))) (q (q (w 0xc024abc809047e 0x6942b24959816e 0x1504454495b88ce 0x4940bf495d8a7e) (w 0x25064a0845092bf 0x1024228802d0a29 0x14fc2a2881492c3 0x2596114827892c7)) (q (w 0x22f24b3c809101a 0x1ad24b4c8a9077e 0x3740ca46b58f06 0x188c1a8864292d7) (w 0xa4c2d585fe92db 0xf641f084d292df 0x1ce64a1873892e3 0x25ce14480310ba1))))) (q (q (q (q (w 0x24fa4bac3870325 0x7cc2ca4977894a 0x1e243c5872692f3 0x25f606c819292f7) (w 0x63c06b80d910b9 0x2606038819092ff 0x1e1a4c1c06b1079 0x1cbc39649858cce)) (q (w 0x1c163b08704930f 0x1ab4383c72f0e0d 0x197c35f46ad8882 0x262e48c85629313) (w 0x1c624c6c36f1019 0x263e39287198f2a 0x1a04369c78b0da5 0x4cc09a88749323))) (q (q (w 0x265638c87869327 0x1a541cb865b0de5 0x26661df8448932f 0x24323ccc7990c95) (w 0x1b444c490d89de 0x267633086aa9337 0x21124cfc6a70f0d 0x1e5435d49a18a82)) (q (w 0x268e48f82f48d77 0xbd44d2c6630d85 0x1df438a49a78d0e 0x1c424d5c6831353) (w 0x26b63bb87118f2a 0x1d924d7c9890d05 0x1e6a3b2c6030cca 0x1aae32586ab0ec2)))) (q (q (q (w 0x199435749b184f6 0x26d611982889367 0x21aa4dbc2b705ed 0x1c924dcc85d09ba) (w 0x26f626089bb8e22 0x1a1a4dfc78b0f11 0xdbc4db46638cc6 0x1b243c2868c8d0f)) (q (w 0x1b40c849c18396 0x7624e2c1391387 0x236442a89c7853e 0x272415188549393) (w 0x272e45681d89393 0x7624e6c6e9072d 0x196c34a49cf91b2 0x1bc146465b8396))) (q (q (w 0x19743b486108d2b 0x274620485148cbb 0x159a4e9c06b0321 0x27563bd865f0e52) (w 0x275e28c84cb08a1 0x27661a380330689 0x1c924edc9270ac5 0x21ca4eec27b0d4e)) (q (w 0x1ac0ca49df8a82 0x1c0422049e18272 0x8fc2e849e38cce 0x278e4f1872493cb) (w 0xbdc19b86d30d79 0x27a64bd856693cf 0xcda4f5c387031d 0xab41a349ed856e)))))) (q (q (q (q (q (w 0x27c62a0856293df 0x1c944f9c7950e01 0x1c6e3c5871a93eb 0xee422749f78e26) (w 0x27ee382868493f3 0x2d2354c6a90d7d 0xb7e16f84b302c6 0x1afe22780310891)) (q (w 0x27f64048373107d 0x27f41bc83711019 0x27fe204850e93fb 0xa32500c1f30b31) (w 0x120445e4a0383e6 0x281e2cf858c940b 0x180a504c81b103e 0x207c2cf8a090e72))) (q (q (w 0x15144094a099036 0x151440d4a0b8a82 0x283e2b5881c941b 0xb6405a4a118a8a) (w 0x284e2a28818816b 0x208250ac53902d1 0x8f41444a099412 0x1cbc3ce4a1780de)) (q (w 0x1a2634481808f3b 0x28661b082bd0689 0x15c23afc6610ebd 0x214a50dc0350ba2) (w 0x174250ec84509ba 0x17ca50fc25704ca 0x11ca510c5810856 0x18da511c39b073a)))) (q (q (q (w 0x197c3bd8a258c2e 0x28a63ca874a944f 0x28ae1ab82290671 0x28b60e681d30651) (w 0x28be1f784750a31 0x22a518c77d0ed5 0x1d2a519c029005e 0x1e543b34a359286)) (q (w 0x17f451a85c08f2b 0x28e60d3818e946f 0x185c3224a3b81b2 0x1dc63328770947b) (w 0x28fe42f81e31179 0x1d9a520c7950eb1 0x1ddc31c4985930a 0x180451a85c29487))) (q (q (w 0x191432f878c946b 0x114c227465f8ef6 0xb5416d83468ef7 0x291e4df8778948b) (w 0x9f2524c6bb0f0d 0x1e0c32646a98d52 0x72c002868b1497 0x1eb2527c225149b)) (q (w 0x2946438880d00ce 0x2082529c4ed0c6d 0x1e2c3b44a558c2e 0x183c3ca87768ed3) (w 0x2966114827c94af 0x8252dc34d0c85 0x6bc3e94a5d87d2 0x295652a882294bf))))) (q (q (q (q (w 0x1936327864d0009 0x159a327c3d90789 0x1b4c39d4a6189da 0x199c3a585c094c7) (w 0x29964df875a8e97 0x185c3084a678c8e 0x1144327844c94d3 0x29ae253853c8c9f)) (q (w 0x214a536c2b705e5 0x216a537c8810452 0x150c4524a718a86 0x29d62a188a694e7) (w 0x29de29f85431131 0xcea53cc1e305e9 0x1b5a53dc649056e 0x101c2e546658cca))) (q (q (w 0x294e1888a528daf 0x6524eac4ed13aa 0x78c2c74a7d816e 0x15be2be856e94ff) (w 0x1902540c6d10f0d 0x19843604a838a66 0x1b0601a85d48cc3 0x101c2284a858066)) (q (w 0xbc01885d4950f 0x2a2e2a088969513 0x2a362a1895d080e 0x2a3e23382950c05) (w 0x1c02548c59f0c71 0x151440847019286 0x258c20389438a86 0x76c110828c9527)))) (q (q (q (w 0x2a5e2338602952b 0x202a54cc04b04f1 0xadc3094a9b8a8a 0xcc0178190953b) (w 0x2a2e2a18a8a953f 0x72c38587830d15 0x2a8e2a288089543 0x1d42552c5451039)) (q (w 0x97414447518ec2 0x82c144425d84ae 0x1986330873e8ec3 0x1cfe2c78a6314f5) (w 0x1f523a6c78b0e99 0x1d3a531c311035e 0xcd23b5c76b0efa 0x253c13c4a7b8cca))) (q (q (w 0x2a9e0368a70929f 0x266a554c54310e1 0x266e53b84350a7e 0x227a555c53f1179) (w 0x150c52f4aad8a86 0x1c2a52fca730622 0x1e0c37d470b8f06 0xe5c1fa86e90df7)) (q (w 0x2ac630b88a6955f 0xf0a559c5d90c8d 0xf0e26a84cf07b6 0x1cf255ac5d90c01) (w 0x834180473d8efa 0xefc2284ab783ee 0x2aee016844c9573 0x2af614480330321))))))) (q (q (q (q (q (q (w 0x113255fc4ab0741 0x1dc43094ac180e2 0x1dc617b856b0d8a 0x134a561c4250a25) (w 0xab4182497792ee 0x199c3b3860c958b 0x1d9e253848e8ccf 0x170a563c2410519)) (q (w 0x267c3234ac98ea2 0x192411485d904f2 0x2b2e0388450933f 0xc12357c7650d5d) (w 0x8c0464765956e 0x2ade02f80910552 0xe5c0028a4b0dd1 0x29c00c80150dd3))) (q (q (w 0x67c07580ed0156 0xabc15a8a4c8033 0xfc1b58166833f 0x292e02f8190856b) (w 0x72a566c3630691 0x150c4504997932e 0x2b462a18842959f 0x1592569c3db0781)) (q (w 0x1b40c94ad588ce 0x2b66397876295af 0x1eaa56dc4070891 0xa2256ec83d00a2) (w 0x24642b04adf854a 0x2b0e561851895c3 0x18da571c5910add 0x185c491c64b1246)))) (q (q (q (w 0x2b9e493856095cb 0x1414574c71b0f2d 0x14fc2908aeb8c96 0xf8c1ec859895db) (w 0x144c01a850e95df 0xbcc4d7818095e3 0x10fc4fa855e95e7 0x17642df4af588b6)) (q (w 0x2be61ef802295ef 0x26ec2b242198432 0xdcc0be4afb8982 0x11dc3744afd824a) (w 0x46428444838906 0x24642b24aff87e6 0xdcc08b817c9233 0x2c0e1df84d49603))) (q (q (w 0xa32582c5210a11 0xd455d47618ec2 0x2c1e3cb864a9577 0x2c26283898f0ac1) (w 0xfdc32c86e50dfd 0x6b40c94b0b800a 0x1cb2586c067035b 0x118c2fe472d95b2)) (q (w 0x4bc0c84ad98b42 0x642097c0670352 0x3645864b0f8262 0x15944fa843c961b) (w 0x26964d287169623 0x1582589c9af05e5 0x5f238ac715121e 0x116c2fe490f9232))))) (q (q (q (q (w 0x2c5e22c8564962b 0x1304325879d0e2d 0x2c662998ae68f3b 0x1e5a58dc52115cd) (w 0x192c3c4c7890f16 0xe5a58ec6410f2f 0x1e1c32146f38de6 0x2c861bb883c963f)) (q (w 0x1e4e3c989210abd 0x1ce62fe87390b11 0x1e7238bc72f0e2d 0x1e7a3cec0d506ee) (w 0x192c19d89218cca 0x2c960c788089647 0x1e7c362c6e70d89 0x190a593c64b05e6))) (q (q (w 0xcda3c4c64b0f12 0x1cb42af4b2986ae 0x2cb636282f69657 0x2452597c3c50891) (w 0x7dc17f4b319272 0x2cd64c785629667 0x192a59bc0d502f9 0x167c2c44945928a)) (q (w 0x1ca44d484be9673 0x1bb637683969677 0x2cf62fe8a650c81 0x24f62c9893d0b35) (w 0x2cfe11083ef0ba1 0x157a5a0c1250a11 0xe5a4ddc4c11376 0x152c32546f18de2)))) (q (q (q (w 0x17ae12885ea9687 0x192a5a2c9110c65 0x27d42b147938f26 0x2d260298b47887e) (w 0x1c724f1c9e30ac9 0x4fc28c471d8e5e 0x2486490864a9697 0x21425a6c0d505e5)) (q (w 0x20fa5a7c84d1662 0xdc2e54b5186de 0x248419b4b538b9a 0x2c86590880896ab) (w 0x14845a189250ac5 0x192c5748506924b 0x2d0e1b2834695d3 0x13325abc3ab0879))) (q (q (w 0x76c2c54b59877e 0x63c016819296b7 0x2d7e029817e96bb 0x16d22c1c5830c51) (w 0x15fc2db45b58afe 0x17ce2c085f28b6f 0x17c22f7c5810bdd 0x266c4b145f18b02)) (q (w 0x8b60df822c8c53 0xeda2d7c5770b5d 0xe3c1fc43b7871a 0xfde1c783f687f3) (w 0x8ba1fac38f07e9 0x15dc2d8422f837e 0x189e2bd86268b63 0x17a215dc1c10575)))))) (q (q (q (q (q (w 0xe4424445e98af2 0x8ae0df822a8913 0x7a20f5c1bd03d5 0xe341da41e9837a) (w 0xece1c683b2876b 0x2a6a2b6c1c30ad9 0x152c57e499b954e 0x2a9e0358ac69537)) (q (w 0x22d257ec53f1609 0x297c4a14a6394c6 0x2c161bb8b3694bf 0x259a585c38f1615) (w 0xdbc4f3496793fa 0x293e0df8a4e93cf 0x2bea579c37715e5 0x150c5884afb8a82))) (q (q (w 0x2c6e29f8b1a9623 0x26ea241c3910905 0x151448749bb8a82 0x2c2629f8b08921f) (w 0x12492c5451249 0x196400246578cae 0x194632880048cb3 0x12329c6530009)) (q (w 0x1a2c0e540058caa 0x1a2e34681ca8cab 0x72a346c68f0395 0x1a4c0e5468f8d22) (w 0xb4e35c82d28397 0xdea348c6e306f5 0x1b841bd46938dbe 0x1ae6375839686f7)))) (q (q (q (w 0x192a1cbc6ef072d 0x1e6c32546df8f3e 0x19e63c586788c97 0xb4a338c77d0ce1) (w 0x1cbc33942d38efa 0x19ee397867a8ce7 0x19d2335c6e70cd5 0x1b9c33e46758dce)) (q (w 0x1b863c187328cfb 0x1a5a371c7830de9 0x1e0c34f46978f06 0x19463c286508d3f) (w 0x1ae2345c7850d15 0x1dd432946b98f0a 0x1a363ba868c8ca7 0x12373c7750dd9))) (q (q (w 0x1d5c34740058eae 0xe5e3ab83968d1f 0x1bc232bc7230cad 0x1b9434e46eb8e46) (w 0x1a9637286a48d3b 0x1962367c6e50d9d 0x1b9434846598dca 0x15d41c9856c8d23)) (q (w 0x15c62be85708adb 0x28aa372c54f1609 0x150c57a46ed86e2 0x1bc60198a1a8ddf) (w 0x112237ac54f0f39 0x5ec22147238746 0x26a4382850b0986 0x2c1c3cc864b0e36))))) (q (q (q (q (w 0x1cce1f98b568e5f 0x265a3abc11f1651 0x169c4cb4775879e 0x251430045a58b4a) (w 0x1e0e32b86b68efb 0x1e1631b89ad097d 0x192a3c5c3fb165d 0x213c4288af70ea2)) (q (w 0x34c06686588f37 0x14223cfc1810f3b 0x14a457f49ad932a 0x28ae029843e9437) (w 0x2bd62ce81db0b31 0x1df257fc0b70319 0x11d4289477d8bb2 0x5f2582c4bf0226))) (q (q (w 0x1912594c9510cc6 0xebc2204b2f937e 0x26fc39d4b37809e 0x141c4fb84be8e77) (w 0x1e16064878496af 0x1902597cb2f160d 0x26fc282860d0b76 0x17f4380843c8b77)) (q (w 0x2d8e12d85f296c3 0x15bc5b2c5cb0baa 0x2d9e2668b59088a 0x265a5b4c0b709a5) (w 0x25b42d485ab049e 0x1e1c2fe86010c86 0xab44ac4b6b8eb2 0x1e16188878492b3)))) (q (q (q (w 0x1d1a32fc65f0c6d 0x1bac3aa4b6d8dd6 0x1d5612985e98bd2 0x14525b7c4070a29) (w 0x12c4aa4b71827a 0x15ac42649558982 0x213c2b8879b127a 0x143c49d83ef088a)) (q (w 0x122c5784b739096 0x1e262ec878896eb 0x265a5bbc61710a9 0x17f25bcc5e50bc6) (w 0x17642fe4b7b928a 0x196437c83b496fb 0x2d962038b6496ff 0x141a5c0c475099d))) (q (q (w 0x27ba5c1c1190a52 0x1bdc1db49ef8226 0x2e1e42581d8970b 0xeda575c3f315d5) (w 0x76c2ca4b89801a 0x1e4a5c6c59d1717 0x8242d74b8f88b6 0x2e4e06c84ce9723)) (q (w 0x10fc21e86f71711 0x2e5627485570d72 0x2e5e2eb86171639 0x16ac30182050c69) (w 0x18d42cf856c9733 0x72c16482cd0c1e 0x178c37587351732 0x139432086450bca)))))))) (q (q (q (q (q (q (q (w 0x241c4df875f09d2 0x2c1c3258b8f1462 0x2e6e22d86170f32 0x2e6c5cec5d90c81) (w 0x2c1c4df85210c2e 0x2104412885310aa 0x6d43e54b9f9092 0x13325d0c4ed0fd6)) (q (w 0x13325d1c3a308ea 0x15a43074ba5891e 0x2ea62b6860e974f 0x10f25cfcb9f10a1) (w 0x16625c4c43f1712 0x105421e4bab877a 0x2432c4bad8832 0x4c428a4baf8882))) (q (q (w 0x18cc5c886369763 0x2ece01885149723 0x93c3214bb58322 0x72c2f28bb78c02) (w 0x1cd42b6860f058e 0x2e6431985a90dd6 0x241c518861715ca 0x1d7c58389bf0f32)) (q (w 0x18ec3194bb98c96 0x2ee25dec5fd1777 0x209442088490b72 0xb34127835c977f) (w 0x185c572864316d6 0x213c2ec8b6b8c02 0x20944208849177e 0x1d7c58389bf123a)))) (q (q (q (w 0x1b6c2cf88510c96 0x14ac5de85a90dce 0x210442485330a5e 0x192c3af8799120e) (w 0x287442a885108b6 0x1c7c29a4bbd90a6 0x28c244471f8dce 0x15b25dfc60f0c1a)) (q (w 0x4d428a4bc18e6a 0x2f161b481d89787 0x2daa5e3c45b10a1 0x2ee437385d90db6) (w 0x2f1c42889150b52 0x14bc29586170c66 0x209442088490a66 0x1e64483891d10a6))) (q (q (w 0x192c3af8b07137e 0xfbc5e14b6b90aa 0x21044248b951773 0x2e5628d84e5096a) (w 0x213c5e3c40d1785 0x211c28d8b950ad6 0x2efc29987eb0a5e 0x1e644a88a310e0e)) (q (w 0x14bc30b89cd0e16 0x13a425a88411092 0x107c2f54b9589ca 0x17ae2cf85fd0c06) (w 0x16245dfc3a309a5 0x107c20a85be9793 0x2ef45ca88549797 0x2dae4298b6b173e))))) (q (q (q (q (w 0x15823a4c65b0e91 0x2e7e3228b9592f6 0x21242dc8b9b10a9 0x2dac42988251082) (w 0x185c5ce4b9b90a2 0x213c5dec855173b 0x2c1c4df88531736 0x14525b5c85116d6)) (q (w 0x2f3609f8b9b881a 0x10fa5e7c0b50219 0x2f4e0258bd187de 0x2f562cd83dd0b29) (w 0x15825ebc1cd03e9 0xb5c15f4b3b9676 0x5f25ecc34b0692 0x4cc1a4498b9316))) (q (q (w 0x12f25eec24317b7 0x8e41a44bdf8756 0x178c2fe4be186c6 0x2e9222bc45717c7) (w 0x2e025f2c39b077a 0x11d43084b81816e 0xfbc28a4be7855a 0x2fae2b6860c97d3)) (q (w 0x1bca5f6c5330ac5 0x14dc1d04bef8a5e 0x10bc5b145378a72 0x16c25b1c5cb0baa) (w 0x14ac2978b6d96da 0x158c2b2820707aa 0x1d7c4c385fd0c02 0x2ed25f8c64b12a2)))) (q (q (q (w 0x191a5dac1310352 0xd5c2b1897b92f6 0x12c0c84bf38a66 0xc0c16a82c097eb) (w 0x2f4c0c84305860a 0x11d42874bd38a2a 0x2fe601985d497ef 0x23d6255842911e9)) (q (w 0x2f0a5fdc48d0a1d 0xafc1a24bfd8806 0x66c0618afa97ff 0x195434f822a9803) (w 0x1e64518860c9807 0x301e2ce8592980b 0x1422604c01b021d 0x2f7a605c561131e))) (q (q (w 0x44c0c74bdf8902 0x303e21483a0981b 0x22a608c45b16f9 0xfbc3914c138086) (w 0x19c0d481908e47 0x12f43918504982b 0x2fea391c7110e32 0x305e5b28b63073a)) (q (w 0x2dc0ba81131649 0x1c5c38e84bf0a0e 0xefc2c94b25832e 0x306e03381909833) (w 0x2b9a60ec4a51275 0x2fea592c951164a 0x120459243fb87f6 0x1be41ca83b4964b)))))) (q (q (q (q (q (w 0x4404d86591616 0x12fc25e85050a0e 0xe8c2b5858897f7 0x30860318450983f) (w 0x308e4e686fb07ed 0x183430982cb0c4d 0x3096031844c8c4f 0x158a1fdc39d07f5)) (q (w 0x113a613c4670346 0x30a61df89990062 0x30ae2338c250f51 0x180260bc407182d) (w 0x14dc28a4c2d8e5a 0x187c158860e985f 0x30ce20589989863 0x12fc25e80110769))) (q (q (w 0x2fee2408bfa986b 0x102c2ea802f0899 0x1c942b48666986f 0x2dcc2af893d08ea) (w 0x266422983e111ea 0x212c26b8b4f077e 0x214c30b8b6b1086 0x2d3e2558c1c8ccf)) (q (w 0x2dce5b58c291085 0xefc5d280631445 0x307426b8792983b 0x2dcc2298b6b1086) (w 0x2dcc2058ab896e7 0x210a5b9cb6b1086 0x15bc5b58c1d986e 0x175c20585ca9873)))) (q (q (q (w 0x1d6461c84530bfa 0x21342b7859f123a 0x210c429885116e6 0x2f5c2f94b7396d6) (w 0x10a423985d115de 0x2584031802f01b6 0x1e4c26984ed0f96 0x2ae41df88530cce)) (q (w 0x2dcc203899908a6 0x199e42a8b6b1086 0x175412d8a21186d 0x101c333856f0b96) (w 0x199e5b5884316e6 0x2dac4218c2b0f25 0x101c55d851492c3 0x101c4b0885096e7))) (q (q (w 0x2dac4218b25108e 0x114c3c94961908a 0x199e3338a1d12c2 0x24f23c9c4091331) (w 0x1e1c5de496187ce 0x2c964278851123a 0x214a488c9110ac1 0x1bda333c667164a)) (q (w 0x77c2c54b258d72 0x3540c045a78b4e 0x1c8e2408722977b 0x2afa5ebc00d0769) (w 0x1c742844c2b884a 0x102c2264c3992a2 0xff61fe89049877 0x13ce1cc839d09e5))))) (q (q (q (q (w 0x1144482c0350321 0x30fe0d587ea987b 0x1592620cabb0321 0x2aba621c5fd0e5a) (w 0x192c3cd875f15b2 0x2dac42088490ad6 0x1e6e42788510bb2 0x26a42608bd70d11)) (q (w 0x2734371879d0f32 0x14ac2ab84630de6 0x13742b2479d8a5e 0x2f5e2038bc2955f) (w 0x30a41f18bfd0741 0x1e6c4268c1916ea 0x146c4258bd70ae2 0x14cc3f5852f0a56))) (q (q (w 0x199c42a8521108e 0x15925bacb6b1086 0x209442088490f3a 0x24743928b6b0cce) (w 0x21145eb879b143a 0x2dac421885116ea 0x211c297852b0a36 0x199c29987eb0a42)) (q (w 0x11d44ff479d90aa 0x2b5426e8bf097fb 0x176448e872508ce 0x210442488510f36) (w 0x2bfc25f4bf1909e 0x1ea438b80670352 0x2dac4218bf112a2 0x2dd442288470262)))) (q (q (q (w 0x1454203851308ea 0x210c423851b0262 0x1fac3ce880916d6 0x1484295852f0a66) (w 0x2dd450e88550cce 0x1e76252848e8353 0x15924b0c9610b25 0x540744aff968a)) (q (w 0x2dd63968602968b 0x12f25f8c46715aa 0x16742c983a317fa 0x247438b87590bfa) (w 0x214442285d912a2 0x6a42ad85590f26 0x211c28d8b73109e 0x2dac42186670a42))) (q (q (w 0x1e6e3cd884c97fb 0x146c5b9857117fa 0x1484423852f0a56 0x2ff65b588430cce) (w 0x11144228bf70979 0x16742c98c190746 0x247438b87590bfa 0x213c2b885d912a2)) (q (w 0x156428d885117ae 0x6a429987eb0ab6 0x210c3338521108e 0x1e6c42a8bfd16d6) (w 0x146c5b5884317ae 0x1484423852f0a56 0x199c42a85330fd6 0x111624084be8353))))))) (q (q (q (q (q (q (w 0x1e12333c4810979 0xbfa3cdc6170902 0x3045794b6b855a 0x2fde332833897af) (w 0x25ee299897b0ac1 0x2b525fecb2b0c05 0x2e7a616c467185a 0x68c5cf4c458a66)) (q (w 0xb9415d4b9f8a66 0x15b4306860f08fe 0x196c32a87370d6a 0x185c32f42e596f2) (w 0x17e62fc855e88ff 0x11fa32fc0670325 0x289c394447f8a66 0x144c5f383468d6b))) (q (q (w 0x18845bc4a27826e 0x16a41724be78c46 0xd6c1ac83570b56 0x190431b8633122a) (w 0x1e5430b8645173a 0x241c39389bf0e4a 0xb1c5d442e58e52 0x17644e68b790dc2)) (q (w 0x190c295852f0b52 0x191431b8633122a 0x26fc39287950c2e 0x311e39489070e4e) (w 0x31262d583150c71 0x312e23185a90c05 0x2b9a626c11f0a0d 0x249c56a4c4f8a36)))) (q (q (q (w 0x10244eb819498a3 0x150442f885d0276 0x275e4cd8a710a7e 0x175c2ec85d110cd) (w 0x146c289885e98a7 0x12fc2af847509fa 0x27cc3888987087e 0x314c30087590ec6)) (q (w 0x21b44dc8869052a 0x13f62a684b508ba 0x1b4018802f10b6 0x25fc0c780b71306) (w 0x69e0d3804b005a 0x180421f83ef18a5 0x21a262ac75f0e0a 0x69c3f64c57852a))) (q (q (w 0x185c5cf41a78f9a 0x2dc1c1818e973f 0xb43d584fd0692 0x260c02f8031005e) (w 0x120458444fd8096 0x215c1b8898298b3 0x256c0d344fd89fa 0x24745c787250a66)) (q (w 0x21a425a89b910da 0x217a0d3c4fd0a82 0x1c1428d852117a6 0x21b4016864b171e) (w 0x116c2a084b51372 0x1eac0d884fd10d2 0x1b442d41a7834e 0xb340e541a7834e))))) (q (q (q (q (w 0x21ac27687cc89fb 0x1f3262dc1af17a7 0x3643e64c5d92fe 0x13b462d8c5c98bf) (w 0x65c62e4c5b90d6 0x1cac62d8c2d12b6 0x21b44348c5318aa 0x1eac42d8c5708ba)) (q (w 0x1b4018802f005a 0x266c0d3804b00be 0x266e0d187ec834f 0x260a62ac23f0695) (w 0x13b443541a7834e 0x1fb4098885e9307 0x317617289f098b7 0x215c1b88adf1079))) (q (q (w 0xd5c629864698c3 0x314e434879710da 0x21ac4dc84ed18bd 0x275c2918c5298bf) (w 0x217c09687ed006a 0xcc63088570276 0x314e3d581a70272 0x191a630c52110d9)) (q (w 0x148462d4c6386ae 0x16ac5bc4c5b8a66 0xcc1444c658b52 0x69c1478c57107a) (w 0x11ec6324c6798a6 0x16a45f3864506b2 0x209c42c86010c06 0x319c30185ab10c2)))) (q (q (q (w 0x26fc395875f10d6 0x4ec42f85070e4e 0x158c39287190226 0x316c629886908ce) (w 0x4b43f64c5b90da 0x4ec42f4c5b98b6 0x266a62dcc5b0a7e 0x266e6298c5b025a)) (q (w 0x1fb2629c357173d 0x1eac43681ab173e 0x65462f886b0362 0x2e7e0d3899b0322) (w 0x219c41e8c571569 0x315e1a48243047a 0x315c42b8357173d 0x159c395875f0706))) (q (q (w 0x6c43d5886908ce 0x21b40d587ed0a66 0x6440cb819518be 0x69e4eb81a71336) (w 0x21aa4cdc4ed15cd 0x48432c49d78c2e 0x315e1678644973f 0x2b7a62dc34d1479)) (q (w 0x48c32b4c5f847e 0xd2416b834a98cf 0x31ae43181d898d3 0x2c22636c1370691) (w 0x15a46034c6f8a46 0x31c62b785d4980f 0x1142639c6170c65 0x7e41464c7580de)))))) (q (q (q (q (q (w 0x31e61208c778ec2 0x67463dc1a71015 0x31fe0f7859498fb 0x1412640c9070c65) (w 0x10fa641c561131e 0xe6c27b4c8593ea 0x66c40544f589ea 0x24410a8af889ef)) (q (w 0xda46354c87811a 0x24ac2c64c8986d6 0x18ac320492b8c72 0x32360f782849917) (w 0x323e1b1836118d5 0x311a62fc06918bd 0xab41a2834d1732 0x21642b486170c1e))) (q (q (w 0x1c943ca8861104e 0x261c3b18729120e 0x216c515880a9923 0x2bf442f8407027a) (w 0x27cc1f786490226 0x4dc3f64a2b8e32 0x158c290853310be 0x28ae3248a2b0e4a)) (q (w 0x31aa649c11f0dd9 0x5fa64ac325064e 0xa3264bc1190a96 0xb42284c9983b6) (w 0x326e4a18a0b077e 0x208a64ec1a30fcd 0xa3c1434c9f956a 0x163c55a8aa303b6)))) (q (q (q (w 0x1b4447e875f0dda 0x2acc3c3878f1422 0x20341ab8b67154a 0xe8c223813f0066) (w 0x133441187e7141a 0x12ac29b81131936 0x114c28785190a36 0x258c1d0848b103e)) (q (w 0x10245098a0b1286 0x11a423589631286 0x155439c42879286 0x167c2b58a55125a) (w 0x2a0455944479042 0x250a235c3570dda 0x2a42143c287184a 0x176422344ab9346))) (q (q (w 0x102414344479046 0x1442143c9631286 0x112422888f5005a 0x250c50985558812) (w 0x24b650584cd12c6 0x268e23389e91565 0x207a4f4c42908e5 0x24b41d18aa5088e)) (q (w 0x24b615b860e888f 0x167c3068a410bf9 0x268a506c82114aa 0x2a061ab89a38a66) (w 0x207c23385d91419 0x2a9422384751422 0x111e41182870f4a 0xee41d0842b186d))))) (q (q (q (q (w 0x250c2e58a0b1426 0x288456d4a0d9526 0x172c2ea825b141a 0x250c505848b0ade) (w 0x133212dca9312c6 0x283649d8adb11ea 0x2a4c28c803318e1 0x1614223825b12c6)) (q (w 0x1d642eb860084b7 0x9ec2b886a70ba2 0x111e40f8c19052a 0x1a9e4a1840912c5) (w 0x122c21785370a79 0x15c450685d10a2a 0x26645098aef0b36 0x114401789631936))) (q (q (w 0x206c50583bf0d4e 0x111a506c94304b6 0x145421483a107c6 0x1144025899908a6) (w 0x1e945098649077e 0xbc4b18c9b050e 0x1a9c228806f1546 0x96c40d8a0b077e)) (q (w 0xa1e50681db1286 0xa1c245855516b1 0x284c12d881b077e 0x15144b189431416) (w 0xa1e330858e84b7 0x111e11089b304f1 0x155632486af04f5 0x198655a8229129d)))) (q (q (q (w 0xa22353c3890515 0xbf41a546af8712 0x253e3ce84d29287 0x146428a84a7181d) (w 0x31da505c3d912c7 0xcc3574a0d8066 0x28461ce84f88d5f 0x190a4bbc977089d)) (q (w 0x6ac0c84a138bc2 0xefc63b4a91825a 0xd40198acb1527 0x4ec0c84aa38322) (w 0x29dc5b3c25b154b 0x2f62607c25b00d6 0x1a9c6074c71847a 0x326e23388a28d4f))) (q (q (w 0x1a9e12d806b0d4d 0x328653b813b04b5 0x150c0d58a810fe5 0x297c5124a81832e) (w 0x289653984ed14e6 0xd5c17b8a491565 0x154c0d587f3056e 0x19243d888a31502)) (q (w 0x2dc35381db181e 0x328412d806b032a 0x229c567854310e2 0x150c12d8c0f0362) (w 0x9840ae80488aa7 0xa2428a8039085e 0x154c20682410ba2 0x1ac6078a770362))))))))) (q (q (q (q (q (q (q (q (w 0x3284638825b1942 0x1ac4b5404985c6 0x1245388ca102bb 0x15042a1889704b6) (w 0x154e0f983028093 0x1462353c8ad12c5 0x1c40ca8a498996 0xf6435384091596)) (q (w 0x15042048acb1582 0x2752353c25b0092 0x1a9a540c61708ce 0x652353c25b0276) (w 0x12403881930d5e 0xdc63b46af84b6 0x303e227844d077e 0xadc2b5828705ed))) (q (q (w 0x22fc56583a312d2 0x21d40ed8241006e 0xe2450b828b0512 0x217c05b80710c92) (w 0x150445486af01ba 0x96c024853f0d4e 0x22a435780dd1546 0x14fc02480710d4e)) (q (w 0x30f2024c25b0a82 0x29dc1df825b00da 0x8440fa428792ba 0xbc2353c5930b36) (w 0x18a40c946af856e 0x18a64ae825b01ba 0xa542aa859f1185 0x211c0f188c108ce)))) (q (q (q (w 0x96c02580670f6a 0xa1c555804914ee 0x22a2aac62910be 0x13b42554aa3870a) (w 0x192446088c30622 0x2dc06c87d70957 0x217c0f185550326 0x211c1438aab0c52)) (q (w 0x14fc4ae804904b6 0x1744217853c850f 0x155621785f28a7b 0x18a6650818f04b5) (w 0x29d44518a8114e5 0x1ec428a81a50a36 0x69c3e9805f0062 0x328431480dd01b2))) (q (q (w 0x1504143825b112e 0xefc2cd46298a86 0x30f6194838a9503 0x18a612d806d0c51) (w 0x282e2288a0b0899 0xa1e3148b67050d 0x1a9a314c3bd0741 0x15ac39f4b67877e)) (q (w 0x22fa39fc1e30452 0x14fc423873f0baa 0xb04180473f8092 0x7dc0e7820d1947) (w 0x1cfc42f8305860a 0xe8c4b483bf0ade 0xcc08984b508a2 0x4e429f8875006a))))) (q (q (q (q (w 0x12414381850276 0x1cb42b3473f84b6 0xa543d64567956a 0x329615b861092d3) (w 0x173a653c5d70ba1 0x78c25545cf8ade 0x14fc02488470fae 0x1cfc0ca80d9016e)) (q (w 0x2c941d944ab84b6 0xee44f44b25871a 0x14540d88451089a 0x96c39f82870812) (w 0x25ac0d384ab0773 0x9da255c25b0e7e 0x30644644ca99366 0x15c2655c57d0afe))) (q (q (w 0x1cfc4b586a70816 0x2ae402483bf04b6 0xee625583b91556 0xefc55c89771605) (w 0x129426289408957 0xe4c2ba8a4c898b 0x25de1df85988e7f 0xf761f383dd09a5)) (q (w 0x6521f3c1e30ad9 0x29361dc825b1942 0x29d2555c5430fa5 0x1aec3bb8287144a) (w 0x192415b8a5f05e6 0x2aac06e8a71016e 0x96c526828701b2 0x2f645544a258772)))) (q (q (q (w 0x29dc28c8037144a 0x293406e8287030a 0x1dc2512c3b904b6 0x2ab23b8c64903c6) (w 0x2b3c2b887710d4e 0xafc16b83490486 0x2dc0248ad1055a 0x3745388287030a)) (q (w 0x2934265847504b6 0x29d23b8c3b9144a 0xd3435e89bf147a 0x28f452386349557) (w 0x165c2ce8a750c2e 0x297c55582f503b6 0xd34143864914e6 0x29e455645978a36))) (q (q (w 0x29cc52f85971556 0x12456882870c92 0xdc2b885150a36 0x1dc41a583470486) (w 0x29c41438185016e 0x2934265825b01ba 0x165e1dc8a77144a 0x1da4308861714e9)) (q (w 0x29cc52f82f30d7a 0x11d405b82870c92 0x29c42cb8aa9056e 0x289412d8a4d01ba) (w 0x150c45143b98772 0x6ac2a187f28b2f 0x1af6143825b06ae 0x1dc62e28a2f0c25)))))) (q (q (q (q (q (w 0x100428a842f0ba5 0x174e13285f28803 0x18d2512c4d7177d 0x150c3d84a2f8c2e) (w 0x2aa435e899e949b 0x14f41c18acf0692 0xa54017804b0356 0x124568805f149a)) (q (w 0x29dc0c385150a36 0x165c12d82870062 0xc40c385190916 0x96c14383b914ee) (w 0xf742da453d94ea 0x13e627c84ce8b2f 0x96c1dc806d0a79 0xee402489a08773))) (q (q (w 0x14f665386008093 0x29842e884470e61 0x23dc23988b50856 0x267c4588a8d089a) (w 0x1fd43ea83570a66 0x96c32481ab035e 0xee45458287032e 0x12414a80750a82)) (q (w 0xee44ef88b708ce 0x6bc07144478a82 0x1454253848c88e7 0x102435ecb4b0b6b) (w 0x111c4d0c13d133f 0xee44ae8a8b04b6 0xee4545825b00da 0x29365468a0a888f)))) (q (q (q (w 0x111c52fc1b10f65 0x15041dc828704b6 0x96c4d08a8a888f 0x297a4d0c3b912ba) (w 0xd5c5334a5f852a 0x146c45b85d9156a 0x257454584090a2a 0x12452f89a113be)) (q (w 0x1ecc23381ab0fea 0xee42a082870362 0x2934458404984b6 0x22b44ae8a8b0092) (w 0x111c02583b90a82 0xee412d895d0276 0x96e2da85188093 0xa1e5b18bf90a29))) (q (q (w 0x190a223c2211531 0x150445945b5948e 0x9da024c0490772 0xd4419a43b983b6) (w 0x2b12157c36f055e 0xb5c160495d83b6 0x194434c81ea9343 0x291e1ed83c493bf)) (q (w 0x53a526c12d0321 0x183a52fc11d014e 0x109c2ea4a618ad6 0x16c3d244278b9a) (w 0x1443d84a6780aa 0x1102533ca671022 0x117c3014a718756 0x29d622d8c4294e7))))) (q (q (q (q (w 0x29de1bc83751015 0x159253cc05b0d11 0x12fa545c45b190a 0x11404a4a8d81aa) (w 0x204408b87f29533 0x45c4004aa990e2 0x1582555c87f103e 0x3545794aad8a66)) (q (w 0x2b3e22d843e958b 0x1b02568c08f14cd 0x174c1a443418682 0x1b7a2e9c4270b9a) (w 0xd042e94a7b94f6 0x148c59a85088683 0x195c3514af38c92 0xa8c4e3422b8456))) (q (q (w 0x2d8e43c81d8938f 0x2efe43a836f10bd 0x2d424c6c98d1015 0x13745844b5186ea) (w 0x310e016828897f3 0x32161bb837310ad 0x2c82650c2bf068d 0xafc1a14a7794ee)) (q (w 0x2c8609c818e8687 0x4e4653c23d0691 0x8dc09c8348995b 0x310a656ccad170e) (w 0x2d445b189d30466 0x69c1ba836f195a 0x3216642898c995b 0x8c4657cc430691)))) (q (q (q (w 0x32ce40c81d91963 0x32cc1bb8cb11929 0xe1c6568a77190a 0xc94193838506fa) (w 0x14343b34cad8642 0x32c640c81d88a1b 0xfcc55a8701087d 0x26b4559470188be)) (q (w 0x17324d6c64907e6 0x295c31a4cb38ade 0xab45078a5514af 0x16d431a4cb59042) (w 0xd141a68a550b6b 0x207441185d9196a 0x1ce265ac8210b3e 0x19243804cb78756))) (q (q (w 0x17642cf85b48e03 0x32e64c28a3c8b6b 0x14844d64cbb8c1e 0x24464888636935b) (w 0x192422e83f3168d 0x32f65ea83c0968f 0xa1216dc2db0689 0x2fe265fc213041a)) (q (w 0x148c5a34bf98902 0x8c412e8348968f 0xb5616a82da84bb 0x201216dc45d1935) (w 0x21fa64dc5210a46 0x6843e54cc188b6 0x6843f74cc38fd6 0x13b43e24cc58f9e))))))) (q (q (q (q (q (q (w 0x13b43eb4cc79006 0x2b041e14cc99186 0x25d2665c0dd03e6 0x27aa4bac0dd005a) (w 0x278a4bac97501ba 0x22024f1c64908ba 0xdbc63549eb89da 0x148c3f74ccd96c6)) (q (w 0x25d41b781a6999f 0x334e062801899a3 0x241c66ac61714a5 0x21fc441895b0e52) (w 0x32b43e7864909da 0x25d466888571102 0x10f61f9843c99af 0x6c415280651579))) (q (q (w 0x215c5a88cd70f5a 0x1dc24bac97519a2 0x184a3b8ca290f2a 0xfbc23a85c50ed6) (w 0x158c28d85150a26 0x19242b587710e4a 0x1dc630b89d48ed7 0x2c22668c1390321)) (q (w 0x123c27c4b098a42 0x328227cc399073a 0x123c2674ca1948a 0x1fdc29988c499af) (w 0x185c3e14cd99936 0x2446324891099b7 0xbc1a44cdd8c2e 0xd2a66fc1390322)))) (q (q (q (w 0x6440178a45057e 0xe1c09c818f01ba 0x19243cd497592ea 0x19245ab479b89c6) (w 0x21741ba8844948b 0x33862408a4496af 0x216a671c375034d 0x1c542224ce58756)) (q (w 0x339e2b588648e2b 0x2f62674c48118dd 0x29dc0c88ceb805e 0x2cee3248b3a99db) (w 0x33be3d483750f55 0x33b653b813919d9 0x157a678c5d91859 0x13946484cf385ca))) (q (q (w 0x31942eb823f0b9a 0x2ad4301860110ce 0x119c2b1872b0ebe 0x310c6384c91858a) (w 0xb9267acced047a 0x180c3008c6509ca 0x119c2b1872b0ebe 0x208441185330346)) (q (w 0x207c3d28cb1058a 0xa3c15182a5053e 0x203c40b87e719ea 0x33de6768649100e) (w 0xa7c3d58c9118d5 0x192414782a3054a 0x3246430882710b2 0x1eaa659c5d71965))))) (q (q (q (q (w 0x2c54233885b18be 0x191c3c7875f0bfa 0x3234432859f1966 0x21b44358869047e) (w 0xe2c647834d19da 0x1a400d809298bf 0x116c233885b0f56 0x1e444c3856308a6)) (q (w 0x323c62f88671566 0x14cc648838b069a 0x21a4435886d0332 0xddc3f687cd195a) (w 0x317e676864919ee 0x3344647c06b19d9 0x2d1e0d18b469923 0x317a647cc8f18bd))) (q (q (w 0x31aa62fcc8f19a2 0x317a647ccb106ee 0x317e6768c710266 0x28d61f9845f1469) (w 0x27925fcc1a117f1 0xddc40f4cb38bae 0x32cc40e4cd190d2 0x33de2ec881c9967)) (q (w 0x8fc4f28a2b0691 0x30b42eb85d910ce 0x1eac0cd84ed08ce 0xa94668886b10da) (w 0x33b4324838b051e 0x28ae1bb8c9118be 0x217a66ec51b19b9 0x14843ca87ed144e)))) (q (q (q (w 0x18dc48887770a66 0x66c2768cdd0c2e 0x28ac183886b10da 0x28ae1bb8c5f06c2) (w 0x39c194823d197d 0xca65158c5f19da 0x8fc4f280310511 0x191c55985d710ce)) (q (w 0x14cc2b08727137e 0x21ac3f6819b09da 0xe2c1a6836519a2 0x317c67686490652) (w 0xddc43683771922 0xa7c1518c8e8653 0x32446768a2b0652 0x13b40d28c2c8653))) (q (q (w 0x32fe06f84ce9457 0x312c31b8c4917cd 0x1cac394875f120e 0xc442768a2b12b6) (w 0x1e9466888231042 0x33b4324828f054a 0x203c403880b18be 0xca66488329102e)) (q (w 0x312e11e80610511 0x1802194c32919e9 0x1dd262fcab51966 0x93c10282cd0832) (w 0x17fc32186410bfa 0x11bc1cc84708eeb 0x11c6019834688df 0x17fa648c45b0ac5)))))) (q (q (q (q (q (w 0x1d342e04cb38b3e 0xfcc40a4cdd960e 0x33d61f9850899db 0x1ce267cc1370a25) (w 0x2dea39cca0f0bb2 0x8a42e04b7b8bb2 0x33f6290881499f7 0x11323c2c4e30f09)) (q (w 0x1a42264cff880e 0xf7c014808e9a03 0x15ac49b864a9a07 0xdc408f8c38926f) (w 0x3416656810a9873 0x32121f1c3e30b6d 0x341e1b7832b034e 0x342626e84df0fc5))) (q (q (w 0x22d4685c4ed0fa9 0x2cd46264d099a12 0x1924401852308ce 0x34361f988e6966b) (w 0x190a687c7590bf9 0x24d42c54985930a 0x1cec2c54d118eda 0x344e26f87de8e77)) (q (w 0xbfa68ac02f0509 0x13b44104d178582 0x310a68dc7c71a33 0x1ac01981930712) (w 0x346c68480dd02ba 0x214a0aecd0706e6 0xdc40ae87cb09da 0x347606b8b5c82bb)))) (q (q (q (w 0x348641e8d1f835e 0x35c0d7806b0325 0xdbc0ae8d21034e 0x119c5f64d2186e2) (w 0x6e40da87a50fce 0xdac1c54bed832e 0xb6405a8cb1138e 0x261c5f68d050952)) (q (w 0x206c2cf858d0e82 0xe8c0ed81ed03e6 0x133c18084d30606 0x207c26e881301b6) (w 0x27f440c88231042 0x5746568d21131a 0xcac26b864906e6 0xdac1b48cb082bb))) (q (q (w 0x26360378c0e8e83 0xa2a4b9c24112e5 0x2cfc40e4c0f9a2a 0x11744b38279087e) (w 0x20243d2881114ce 0xa2a4b3c9fd0092 0x25aa59fc2170422 0x263c4f84d158272)) (q (w 0x113c1f784530a12 0x27c62a380711596 0x2bea690c1390329 0x144c66c4d238756) (w 0xe945b64d258a36 0x825b6c577071a 0x349e269810f07be 0x34a6434845b10b5))))) (q (q (q (q (w 0x34ae15382a918d5 0x216a696c0af0221 0x18541704d2f80b6 0xcdc32280a5055a) (w 0x19e436989bf029e 0xc8464a461586ae 0x325626e8d0a8cf3 0x2a325a0c54b1681)) (q (w 0x151c2224a8d8a9e 0x342e0358c84888b 0x1cca378c57d0de1 0x152c5c147338a92) (w 0x2d7e2a88b5e9707 0x257a50dc5491435 0x15245ef454b8a96 0x2ef62a78bbc92bf))) (q (q (w 0x1cfa53ac54314e9 0x137c600473f8386 0x30061c78c2297bf 0x2db2115c1bf0455) (w 0xe643c54b6d8756 0x2de62bc8b788f17 0x2f9a611c57718c9 0x15dc2d24be78af2)) (q (w 0x1e7e2a7879e8b4b 0x152a397c5510e5d 0x151c333454b86e6 0x2ef61bb8bbc8ccf) (w 0x3242567c543159d 0x150c5454c658a86 0x2ade0d88ab69517 0x2baa5c7c543171d)))) (q (q (q (w 0x6bc5f64aeb8a92 0x1c8e2a3872297db 0xaea2a3c54717f5 0x26c06382cb0f06) (w 0x1114309860d0a0e 0x31e324856b0902 0x176329866900b9 0x33a2165c1991009)) (q (w 0x29f2334c15d023e 0x1e0e4f18afb0096 0x265a5fdc51b0a25 0x52c296853104a6) (w 0x46e08d80a7029a 0x282a0a5c56b0b15 0x19244bd414d880e 0x229c22e87c292f7))) (q (q (w 0x1e8c22e87f29923 0x5741ab897a9a63 0xc7c18d81d89a67 0x12c0ed828a9a6b) (w 0x1c94388895e9a6f 0x65269cc6490abe 0x16045a94d3b8276 0xc6c5c34d3d8afa)) (q (w 0x8d42b84b87863e 0x229c1d588e09a7f 0x350e16b83009a83 0x2aca622c6491889) (w 0x351e3938d45937e 0x193a3c1c3ab0f05 0x268417f4d49806e 0x35360198c429a97)))))))) (q (q (q (q (q (q (q (w 0x353e2ca8bd50b6d 0x34fe2be8d3f1a69 0x35462ce83a31401 0x256a6a9c5d91045) (w 0x1e0c4594d558e4a 0x341c0ae818501ba 0xc5a3c1c45d032e 0x9a26abc68b0d92)) (q (w 0x1d04021881d046a 0x68441187e70bb2 0x175c4ad85650f4a 0x574324845b0bfa) (w 0x1e044c3877f0ebe 0x206c40f88210b3e 0x32c465687c703e6 0x341c60781ed0636))) (q (q (w 0x8d440e4d5986e6 0x1a441182890bb2 0x574324895b0f4a 0x1d7c2fe8373103e) (w 0x1f1c3c089870efe 0x7b418d8cb1195a 0x167c31c8d591022 0x303c0f9881b103e)) (q (w 0xdcc410815d1a0e 0xa2412c80909ab7 0x114c4ad87a500d2 0x32c46ac88111ab6) (w 0x1924656831b0f8e 0x18e43c0898703da 0x207c410859f02ba 0x341c60781f31036)))) (q (q (q (w 0x11fc3f3425986e6 0xe2c1a687411046 0x20840f6815d04b2 0x9661b98d07181e) (w 0x2b7c23fc0370899 0x119c40887a500d2 0x14cc679845308b6 0xe2c3a088230fce)) (q (w 0x207c4108259060e 0x19244078807102e 0x303c0f6815d06e6 0x167c47642599a0e) (w 0x1ac5264adf91c2 0x2af60358abc99e7 0xdc144425984b2 0x356e0388ac11ab3))) (q (q (w 0x6c422d84670f62 0xb6a6aec45304b2 0x114c6ae87bf1ab6 0x22ca6adc2590362) (w 0x11d41f78ccb1a72 0x47c637852315e6 0x341c0f988dd02ba 0x4ec3c181949a73)) (q (w 0x357469c88c09abb 0x23740cb846f1146 0x35763df8d0703e6 0x114447b896b0789) (w 0x357e14480370066 0x7cc400806b1aba 0x6c40d58d07181e 0x357a6aecd5b04b2))))) (q (q (q (q (w 0x341c60781f300e2 0x5743248c529abf 0x46a629c7bb11c2 0x186432b86f30842) (w 0x4ec4b5411b8af6 0x134c252806b091e 0x10860f980dd0786 0x225c1d38b370235)) (q (w 0x1b2414d83170842 0x72c32d868b0d66 0xe8c1288205059e 0x23cc30185fd0c72) (w 0x1d7c4838a0711e2 0x15ec33e89f311fa 0x1cc4392872b0e52 0xdc4324856515fe))) (q (q (w 0x341c0ed836f02ba 0x35344b5411b8b3e 0x303c0f988af00d6 0x2cd4461429b9a0e) (w 0xf0c4b5813b08ea 0x22d43e0806b01ba 0x303c0f9829b0236 0x6c40d581971a0e)) (q (w 0x357c6ae8d5b04b2 0x2dc69d88c28237 0x22940358d230cd2 0x341c0f9815d11be) (w 0x195c05e84be8537 0xb3c3e981cb0c0e 0xec42bd8251040a 0x18e447888f30756)))) (q (q (q (w 0x24542c586030bfa 0x1c44324859f140e 0x1cac3af872511fa 0x15946298729120e) (w 0x7cc0ed815d0c92 0x65c08d829b1a0e 0x35746ad8c0f035e 0x2f612c81b11abe)) (q (w 0xe8c1d584210fe9 0x159439288fd140e 0x2f440187fd0fe6 0x6ac6ad8d5d1abe) (w 0x7cc0ed815d0c92 0x9640cb8d07181e 0x8145f38822817b 0x281c3018639074e))) (q (q (w 0x1ca447e875f120e 0x2bfc53a87250e56 0x76c0ae86490aca 0x167c403880f032e) (w 0x303c0f9881b1042 0x207c12c845b1a0e 0x2f44088373017a 0x1a4227411b86e6)) (q (w 0x2b54128c4530f4a 0x1e041d189870aca 0xdcc32486391256 0xa6e2cf819702ba) (w 0x159456a83a304a1 0x1e0447e8987140e 0x5741b986490eee 0x14cc623856084a3)))))) (q (q (q (q (q (w 0xdbe0ae864906ae 0x1d7c0dc89310c05 0x3124102872b0f8e 0x944299836f0ac2) (w 0x203c0cb815d0c92 0x167c1b98817100e 0x18f462342518536 0x2bfc395875f0bfa)) (q (w 0x1f1c233895b062a 0x1f9c0db81b50f4a 0x65c0ae864904a2 0xdcc40b8807101e) (w 0x9640ed88230b3e 0x303c0f9881b1042 0xdcc05e8d07103e 0x206c08d829b0236))) (q (q (w 0x96405e881f1042 0xdcc60781db03e6 0x19c61d40bd9a0e 0x116c23388430f52) (w 0x574324855f08a6 0x2f4428832b13fa 0x2ed4423411b86e2 0x146c29985210fd6)) (q (w 0x4c45d98b0e84a3 0x14843f588470356 0x46a12cc51b0a66 0x964429815d0d6a) (w 0xdc405e832b13fa 0x21445ce88528237 0x305214dc0bd06e2 0x119c42187a91576)))) (q (q (q (w 0x261c2af845308b6 0x574324829b0f22 0xcac4fe825910a2 0x330a14dc371017a) (w 0x1fac69981971a3a 0x46c42785d90536 0xdc4428832b13fa 0x54a08dcd07017a)) (q (w 0x215203cc0ef00f2 0x46e1b880bd0236 0x31020a9c1f11a2d 0x210c3d480670362) (w 0xa6e229845b08ce 0x1ca44838c7310a5 0x964428829b0abe 0xcac4fe864910aa))) (q (q (w 0xdbe0ae80bd06e2 0xd341ab8c3f0715 0x26fc1b7862d0c8a 0x96414d855f0e4e) (w 0x214c08d830710aa 0x192405e89fd10a2 0x2f60ae83710656 0x46e32a86e11751)) (q (w 0x1794322832d059a 0xdc44248825156a 0x2f414786010b0a 0x1ee027807a865b) (w 0xdc4316832d10a9 0x1c9c4df87250f2a 0x19242af872b0ebe 0x2152196c5ab02ba))))) (q (q (q (q (w 0x16a4196863717ce 0xdc442088250b56 0x1d7c3008729120e 0x574324855f0e56) (w 0x16c2196c0bd051e 0xcb4429436f8e92 0x94442a432d86e2 0x73c1058d1684a3)) (q (w 0x2f41958b870556 0x27221d3c3711a0e 0x9441d381d304b2 0x27f405e829b065a) (w 0xdc442883710656 0xa3c14d860284a3 0xdc419589fd017a 0x96414d8b2b04a2))) (q (q (w 0x574324885510a2 0x9461b8832b13fa 0xa3c0ae864917f9 0x27f442a8259017a) (w 0x2134429859f0656 0x9461b8885104a2 0x116c421806d1881 0xe24428825108a6)) (q (w 0x2f41b8832b13fa 0x1c44828ac084a3 0xa941c487a50f62 0xdc62918c0a865b) (w 0x94405e83730659 0xcb6229846708b6 0xefc01b8c991411 0x2f4196828f06e6)))) (q (q (q (w 0x9421d3c3a304a2 0x2bc0b843b180de 0x146c3f387c70e82 0x26ec0cb81a3034a) (w 0xac1d3881315f6 0xec4227844d0746 0x1e94196815d016e 0xa8c14f8cb1054a)) (q (w 0xe9e1288373017a 0xc0c0ed81f31411 0x32c418d832d051e 0x2f412882a3053e) (w 0xe8c210cd0706e6 0x94403783a7089e 0x157c2908822874f 0x19a61b9815d0c92))) (q (q (w 0xe8c1d58a011035 0x180c2ce86670d17 0x1c9439587110ebe 0x341c0ae83730cd2) (w 0xcb412880bd051e 0x206c1d584208d67 0xa7c658831b0aa6 0xdcc05e82510546)) (q (w 0x4d40b544219a0e 0x1f1c3a080af0d6b 0x68c0d2851b0fce 0x57457d89bb032e) (w 0xa7c65882a50f4a 0xdcc05e82510546 0x295430746c9816e 0x15a43ac82ad0f2a))))))) (q (q (q (q (q (q (w 0x7cc2cd860305fe 0xeac345881b0b3a 0x205421086c90746 0xc6c196828f0d66) (w 0x944151829f1962 0x10866838373017a 0x206c345c59f1041 0x1d7c301859d1402)) (q (w 0x36c3e3895b0e56 0xcb4147815d0c92 0x2f412882a50f4a 0x1002359cd0706e6) (w 0x1f9c682890d026a 0x65c0d187c7102a 0x15944ad8669141e 0x1d8c47e89870b16))) (q (q (w 0x15bc34586030eb2 0x206c16c81db04fe 0x19242a983010606 0x2064196828f02ba) (w 0x32c418d82a50f4a 0x2f412882a3053e 0x15c2200cd0706e6 0x7cc2ca868b958e)) (q (w 0x1674410859f1036 0x278c3af804b0c06 0xe8c4ad81a50e56 0x100406d86b30f8e) (w 0x57432484211026 0xa943d2832d051e 0x341c1b980bd04a2 0xe9e1b983a71022)))) (q (q (q (w 0x12fc2c586070c65 0x1d7438888fd120e 0x1acc30188130eb2 0x282440d83a30b3e) (w 0x57432481db03e6 0x94405e828f1a0e 0x2dc1b98821065a 0x36c24689fe8843)) (q (w 0x19a428d87c7102a 0x574324855f12b6 0xdcc68387a5065a 0xa941d38a2308de) (w 0x353a359c251017a 0x180c2cf881b0d16 0x1084359872b0ebe 0x2084196828f0762))) (q (q (w 0x2f4152846f0546 0xec61b98251074e 0x283c28d893b1029 0x261c2c5855f0cd2) (w 0x180c3ac876311fa 0x206c0ed848d0b3e 0xec42a983030802 0xcb4147815d0c92)) (q (w 0xa8c14f8cb10636 0x11bc1b988211a0e 0x2f415283a71446 0x32043ae43a784a2) (w 0x173421385f28763 0x5741d886028803 0xec619680bd051e 0xc6c210c8d503b1))))) (q (q (q (q (w 0x166a109c213053e 0x84c683448d997a 0x193a109c251017a 0xe240c846698816) (w 0xe9c035813b0d17 0x173a359c251017a 0x280c61688e50bae 0xd40d28cd90ace)) (q (w 0x644476812d0066 0xcb4147815d0c92 0xa943e0806b0d66 0x35c3f18251017a) (w 0x2db2364c3a71a0e 0x6430188a50412 0x105c33a875f13e2 0x2bcc398872b0746))) (q (q (w 0x2bec616811f0a46 0x2cd4401847712b6 0x22d436481970356 0x234c3e088c30fc6) (w 0x35c06e88391126 0x341c0ae8649016e 0xa941d3832d051e 0x1b263598251017a)) (q (w 0x332c2678a231215 0x47c57988b507de 0x2cd440184750902 0xcb40cb81ab035e) (w 0x230c15287c10606 0x2f412883a70d66 0x64c1098d070d92 0x1b241d3825100d6)))) (q (q (q (w 0xc0c14081928427 0x2f468383850712 0x162a359c3a704a2 0x23f40ed86078c0e) (w 0x2dc3ac8711097e 0xec40ae86490d66 0x256c3ee43b18426 0x35c1d886c98f76)) (q (w 0x2f40f982a5074e 0x1d8c4c38d0704a2 0xec60ae86490d66 0x261c1d8859f0d91) (w 0x84c0ae86490ec6 0x7cc15283a701ae 0x341c3598251017a 0x173c20688bc8763))) (q (q (w 0x2ad461188db08ee 0x167c419888d0bae 0x355223bc2c515be 0x271c23b84bf0e22) (w 0x167c3dd87dd1192 0x19241d886030c02 0x84c196828f02ba 0xa941d380d7016e)) (q (w 0x94405e827f03e6 0x256a1d8c6b31a0e 0x167c3018763130e 0xec43d987d5115e) (w 0xa3c0ae864903e6 0x37406b8213065a 0xa941d38d070d66 0x22da109c0bd04a2)))))) (q (q (q (q (q (w 0x2a9c2b8432d8c2e 0xcc34543b19a9e 0x94405e806b051a 0xec2109c213074e) (w 0x17121d3c2a303e6 0xe9c68343b187e6 0xdc21d3c251017a 0xe240c943718c92)) (q (w 0xe9c01a864f01ba 0x341c05e825100e2 0x230408f837088ef 0x193c40083ef0812) (w 0x25ac0c881970356 0x341c0ae807108ee 0x57612883a70426 0x1efc0ca87830321))) (q (q (w 0x228c1d388dd054a 0x84c05e825102ba 0x34e21b8c25100d6 0x1efc237845d0346) (w 0xa340ae88a3054a 0x4ec460806b0066 0x9441b8812d1002 0x84c40f8213017a)) (q (w 0x8fc65740bd86e6 0x84e276891082bb 0x762128c3eb0045 0x28621b8c36306c2) (w 0xb821b9c36108e2 0x36c18043a78b06 0x11de240860c88e3 0x2442345c8f50a25)))) (q (q (q (w 0x190a359c4ed0a66 0x1b262ec856b0e76 0x2362370c57d1a69 0x764394c8d50c2e) (w 0x1d262be81d88e77 0x23aa3b1c2bd03b1 0x29042ff47838c2e 0x23c62b5859f0c1e)) (q (w 0xd72479c24b1805 0x1fb236dc68d0db6 0x30b2488c7e706ee 0x65c32487a51a36) (w 0xca40da81b719a2 0x28ac435492b990a 0x24ac1bb87ab0f9a 0xd6c48881b7036a))) (q (q (w 0xca4324824f0bca 0xafa495ccd1190a 0x1b741a3835d058a 0x14bc42f86eb026e) (w 0x158c27584e70a42 0x65c05e864912b6 0x218442c834d0652 0x187c1b7435d88ce)) (q (w 0x1dac3088b9d078e 0x145423a851b0a6e 0x17f41f782990a32 0x219c2ec85c3156a) (w 0xd1c110823f055a 0xca40cb81370692 0x119c4318861104e 0xa6416886da86df))))) (q (q (w 0x2f42ec8ab50c82 0x187c5ee88668c3f 0x29dc1b7885f0a42 0x119c4308827069a) (w 0x1d7c39287951452 0xd7439389bf0e56 0x6dc3d581b50f9a 0x334449589110652)) (w 0x35d990a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741134342),(12,381132868086438622484051445136945460723729),(36,95),(46,193138595101796551330933891078),(60,3167086949730206889318536343312767618132377617),(61,673463562802440916150167601159),(90,116560246309013),(94,516155),(99,2268352339660362682511913623595129562200166366323748913177),(141,61479147827040502342054075154961858594),(151,932347937874485393),(165,1612347497450889254),(166,8670996655768945770638),(169,8523233532751855911081),(174,1058449279075877039),(207,2028404386284037923462673126932486),(211,12215115830),(212,95663820357678),(214,716156463458951310),(229,14905419600110310195234),(244,10847144907794660253702),(245,10847144912192706764806),(265,36574286102333437243555865),(268,109413823348873),(277,19949416053143706691321862),(278,1342130966160048171),(279,1342130966965354539),(296,128104380170377),(300,783713754726244398),(301,120410886193306),(302,842269349196808334),(323,129207784661194),(333,783713753920839726),(343,11585118260682304167978),(346,779210707002671252),(349,11289668611578937106450),(357,85770228736031),(361,127243722429311588778786836),(362,102816753819818),(365,13825089553),(367,14832607381),(370,480499473734250616438069772547065448251421),(386,1035930181158944918),(404,102816552321087),(406,117655865303126),(416,1058470169796829354),(417,6936818044912748806298),(430,55011954526577511799111708),(439,19084657644379352453642708768365341242381745821246339850534929),(440,125357010673832),(441,102816619602098),(445,14757679017633627095070),(459,14794739153262386675778),(467,7822266265150013456532),(472,13355924648408021327914),(473,12027664488512367419398),(474,12027736546106405347334),(475,12027736550504451858438),(476,11142585555746422120490),(481,1035946125889749142),(494,128107534688406),(497,15638077608),(499,13060772240176380764199),(506,1486237360290627659),(507,1486246156383649867),(508,1486246157188956235),(509,990912328907743437),(510,1058459725644046478),(512,129207784276138),(528,98967590600824),(531,129207784546474),(542,100949253964441708053258310),(546,1540281106246066198),(547,11142603614676092059695),(555,13577366650333038239821),(565,309519165923766777377276010522),(567,14027440272),(568,968375087236792473),(569,963870386621243543),(571,1666395640378908759),(575,114363102224526),(577,247615514129579597174357114886),(580,12470404365078758055954),(582,1040455773099507878),(597,8523422700980246069390),(610,8412692696942356586638),(633,14564376781),(634,14564376728),(635,819741997224173593),(636,981902930025316502),(638,122105197404643204859756578),(646,14832787611),(667,1026942225773822109),(670,111229846284081118363385904),(675,471007622465586624150619931874369603125282),(677,10551947470165694996494),(681,1040432681274695830),(682,15906611372),(691,309519165923766793322409361440),(694,194620672491619),(695,1884387),(696,1917155),(705,2007252),(715,128108541436054),(722,2454431560583041301546289728946210),(723,13208413748962376736809),(727,13282160193960348811304),(728,13282196222757367775272),(730,309521584107542001946609549368),(731,15638003880),(733,69293514628534381390640472835958202450),(743,1062978720112394410),(745,1058470169796755610),(756,2271899778577775247328590166507564),(757,4103505916690493054526937070523963172245274690),(759,15906717900),(760,15906717868),(761,15906472108),(764,106389641581192068337434673),(771,13208395735113958842406),(778,567622228614437841728377093450252589178906),(783,284383374490709482851292728724663372774366452887289873),(787,112443752373287389384835154),(788,8523422700980582056135),(805,28454928446),(806,1751936541212688390),(807,1035945575932575886),(808,1769950939722170374),(809,1787965338231652358),(810,14315123789751604543522),(811,1823994135250616326),(812,1842008533760098310),(813,15089887040847405711394),(814,229255959691314),(815,932333094467453073),(816,2535581007247054731934273276076046),(817,3514655),(818,3547451),(819,1540281106246066246),(820,1058472370632253582),(821,3547409),(824,3449113),(825,3514649),(826,3547417),(828,101716369547318),(829,3514653),(830,3547421),(831,3383583),(835,1396148323769171990),(836,3468267126628559273998),(837,8412701705241055862938),(838,14647165183078376472610),(839,14794739135668052885538),(840,15089720410960399024158),(841,14610105065043950682142),(842,113811198918822),(843,3186983),(846,3350823),(847,3186987),(850,3350827),(851,1040455772025569454),(852,11474154062865580212238),(853,20334755902),(854,11179150291018728390670),(855,11437260581316170539046),(857,309521584107316793922929532953),(858,8117553784115428565140),(860,14499591248083033849922),(861,3383607),(862,986405979695833242),(863,13960339654),(864,129207784259739),(866,3547447),(868,309520072839559995970852192294),(871,3350841),(872,3383611),(873,3416379),(875,1062978719844098255),(877,247606446115881701997610811420),(879,28991799358),(880,124806986391724),(881,3187015),(882,10551929453568162258970),(883,14647165200672710262850),(884,247613398103517356855681761286),(885,14942313105852063088706),(886,94905289007684416478355482),(887,4169378540207890579470),(888,15839551643),(889,15052993570294320398402),(890,396364600662482975),(893,3187019),(896,2535581007247460636867287574519822),(898,3481935),(899,3514703),(901,3187027),(904,3383639),(906,28413151371729298604163094),(907,3514711),(908,3383643),(909,3416411),(910,3514715),(911,2515266406971510306941989988876316),(913,124829265653040831970082903),(916,1876085),(918,3023201),(919,225331384312137681361747558431),(921,100949254004974105169363023),(924,38883123806945332170184184943178465310),(925,98967590600821),(926,3449191),(927,3652689537967054798854),(928,851272699154243614),(932,124806650757288),(933,1860046026913366058),(934,3416427),(936,3481963),(937,1058448728514674830),(938,2271899778577775247328590166507581),(939,94905288935628472513347613),(943,3481969),(944,96218677321870),(945,8412557571359201657000),(946,1035928531555958934),(947,14832845011),(948,3416435),(952,37783396389398149295505433),(954,34714767393885933500583382057903757640672481845282),(957,113812742193233),(958,37783101309054662612598832),(961,8121131120),(962,36574286111353832382849049),(964,37783212016547850399236156),(965,8486488679886492393677),(969,1040451924875935951),(970,3383667),(971,25569247294),(972,28186492990),(973,37783396384898398495891481),(974,14631510227),(975,8296213655892576266989453028089870),(1143,1504246261309063238),(1144,299616552525281459020553928752),(1145,247606446115881703097323814946),(1146,125359158403281),(1147,113813011112078),(1148,118761685925959),(1149,91276186993368266130579473),(1150,3383655),(1151,126454038577241),(1152,8486186887577791701081),(1153,10201464921),(1154,111611168940174),(1155,3449209),(1156,3088753),(1157,119311240405144),(1158,1026940026482163865),(1159,26599319789814406535397398),(1160,819742004069523484),(1161,36574286111354382004453408),(1162,13872496542763753201752),(1163,8486484160886587252763),(1164,1292584776008073248),(1165,106691171848117653227094030),(1166,27716730942),(1167,3088695),(1168,21140062270),(1169,4464634535077439062072),(1170,4612095889978104741919),(1171,23690199102),(1172,423386748853665824),(1173,6715326480295106420781),(1174,1666395640378646583),(1175,126453501706321),(1177,86871082934302),(1178,3481959),(1179,3948067154217207840806),(1180,25300811838),(1181,1058466873409683663),(1182,1040456873416392902),(1183,1026940026280878283),(1184,8412692695292820635790),(1185,6899906535768877908119),(1186,24763940926),(1187,1026937277300465809),(1188,1589837196700614712),(1189,3547423),(1190,91277699689437103546294314),(1191,981902930428346518),(1192,28723363902),(1193,2482463),(1194,846813858651195502013163159567),(1195,8670739917045080899614),(1196,101167351095319),(1197,12987016786332369494033),(1198,100615380688935),(1199,12618036867212637823055),(1200,1040456873416532166),(1201,8412701700842472407194),(1202,91277847263391892245962766),(1203,55501394696090505583584128617675096094),(1204,6862837375892594237487),(1205,968374535870169230),(1206,14020088512500382261301),(1207,13577348635934796931113),(1208,118211527385238),(1209,129758144102575),(1210,118209916428351),(1211,1044962121573064870),(1212,1044962122311065775),(1213,37782916756028488824389661),(1214,968361891486441614),(1215,5903674260600472125494),(1216,932341340871843994),(1217,100061531258905),(1218,1670904189016703036),(1219,3514721),(1220,3449143),(1221,232760535631260920716745457686),(1222,968388282986971311),(1223,2892123),(1224,2580767),(1225,86322065391674),(1226,3121499),(1227,2028448957264014187371642338213922),(1228,1040449725382910154),(1229,4464535454784380207129),(1230,3481903),(1231,986405980031377562),(1232,12685099187),(1233,309519165923748763527515709457),(1234,2810167),(1235,10588710352276196474902),(1236,3449175),(1237,2810143),(1238,309519165923762284773838913562),(1239,2547999),(1240,3468267135425726169102),(1241,3547439),(1242,96768768712846),(1243,11437260581316103290902),(1244,117659958714422),(1245,3394597274163891191830),(1246,13023824702788266934294),(1247,3416445),(1248,11548112178695171801122),(1249,113810192195738),(1250,113812004143263),(1251,125356406612143),(1253,963869287847886934),(1254,14315123807345938333762),(1255,98967590600828),(1256,120960977592474),(1257,96218006151322),(1258,36574286102342783025283097),(1259,100063947694134),(1260,12617998514),(1261,423388947876921376),(1262,13023680565607273906190),(1263,252559717282669742849288978438),(1264,102816082550934),(1265,26599282932372098632523790),(1266,1062978718233223343),(1267,18136064257745605194104854),(1268,121510062260368),(1269,102260554547225),(1270,11584834534455804092442),(1271,103366642786331),(1273,3383631),(1274,2892111),(1275,2842967),(1276,968388282987126926),(1277,2744607),(1280,1044962120432017583),(1281,1040432130981970062),(1282,1035947767908458579),(1283,13208413754460270542886),(1285,8412701699742960402574),(1286,1035927981598662798),(1287,1053929181136314398),(1288,119310770569368),(1289,14020088509751536091181),(1290,66196252509633430609363084),(1291,113812004274351),(1292,102816619602090),(1293,104576695564619044209549341),(1294,117659421843502),(1295,129206173802669),(1296,15906513068),(1297,14295900304),(1298,118207567044679),(1299,111833755868137315900825716),(1300,3383659),(1301,36574175493943630917476369),(1302,101717040799896),(1303,1693422187489067064),(1304,3449203),(1305,792727553399988360),(1306,279807093823638639888784769041),(1307,34156139382775536759210026),(1308,716158662750707862),(1309,968361341596418201),(1310,1711436585998450748),(1311,8486484158686758821927),(1313,1855549573910167608),(1314,227808473537925018619830550550),(1315,126458401571015),(1316,8080642289268698595479),(1317,87971601793169),(1318,87971601817742),(1319,2170465435547780508135207559380998),(1320,6862832853051513225232),(1321,1693419988129865753),(1322,10604159006),(1323,4464634540575668240434),(1324,91277847263391892178780174),(1325,1711471770639171692),(1326,119308287082633),(1327,703177750965524787600633831443),(1328,1666395640982986802),(1329,7895931630504640978999),(1330,3121521),(1331,927828394320977935),(1332,1666400589724663858),(1333,121510196510876),(1334,11437260581316170539030),(1335,837765196256469035),(1336,100949106390486919353589774),(1337,13577312602188029493265),(1338,4169450606598625550368),(1339,100067236364351),(1340,28412671625756449282711574),(1341,3468267142023601340458),(1342,87421510336535),(1343,13208332681418425950255),(1344,1040455773166624934),(1345,1711436585663037469),(1346,15772434587),(1347,1058466322848465038),(1348,15772434575),(1349,4169360520861242884110),(1350,12617969311018801094687),(1351,1657386792259018769),(1352,10671595662),(1353,64987400652649227045126286),(1354,96216797241383),(1355,1657386792259026961),(1356,62871706577752443885592712),(1357,10551947470165694996502),(1358,1666385743700254775),(1359,11476926623),(1360,12507342870528068485154),(1361,6826015962937036996744),(1362,120407261962382),(1363,129204361674911),(1364,7600896314770914394139),(1365,837756402579406875),(1366,12987070829527897997341),(1367,12987052815129321799712),(1368,113257818792014),(1369,14020088508102268911676),(1370,13577366650333239574576),(1371,7674746342010023714956),(1372,1040449725315760270),(1373,13960339611),(1374,96768768606367),(1375,1026942225639637192),(1376,936862535503962271),(1377,120410617782426),(1378,232759023588511171590498803726),(1379,129204361674894),(1380,1914089222441615402),(1381,932356186829086879),(1382,102815948423322),(1383,1504264403250921486),(1384,4219251282054298898613384639799311),(1385,119311374598343),(1386,12987016786332369551377),(1387,113810192195734),(1388,1657386792527913033),(1389,1058466322915647686),(1390,6715398548333900587023),(1391,126452159619177),(1392,1292584776276574240),(1393,15235342503),(1394,4612231005665252327480),(1395,423388948413792288),(1396,3468402267056396288026),(1397,3948017612972844769342),(1398,562999986703908926),(1399,127007620407462),(1400,14765744338),(1401,27506014208585616442236954),(1402,127006881423399),(1403,13356005721448725102666),(1404,109412682498185),(1406,1558314196654440474),(1407,36574286156393677350109216),(1408,86441664356061815668711446),(1409,1040449725517127830),(1410,846817485871376203669716557846),(1411,27918057534),(1412,4612095894377493430298),(1413,32039412254177977467813894),(1414,968387730009694353),(1415,986376289995956366),(1416,3246987288378746650656),(1417,10588710352276196573206),(1418,1657386792527921231),(1419,12986931214640310984736),(1420,4612109405175033364509),(1421,562999987106463776),(1422,4612208495364099768382),(1423,1855551773738893372),(1424,102815075917974),(1425,3468267141473241481242),(1426,247614002861602096447494873094),(1427,3468267139824309649430),(1428,3468267126628559306774),(1430,15975159621249294188566),(1431,4612208487667383910460),(1432,36574286196931022201487422),(1433,8486331036855090659496),(1436,13208413754460270772294),(1437,27808540869951695685419030),(1438,37783212016548400826384464),(1439,128104850071694),(1440,12765561280205473407007),(1441,102816283861146),(1442,693273019548548698589418889223),(1443,32342123337931752686624782),(1444,232760535631337505000222089233),(1445,120410617757883),(1446,93694961032856553415655455),(1447,1058466323519676623),(1448,102266258841655),(1449,15839617250),(1450,3468267142023601340442),(1451,963870387493060671),(1452,1040450275608510671),(1453,1612380482799722594),(1454,10738720918),(1455,86441110967250403264249873),(1456,279807093712971686797246021702),(1457,837768498281513018),(1458,1058470171944542412),(1459,8523413693780991590574),(1460,118761685827607),(1461,101167352037427),(1463,1058466873409659034),(1464,990912328102273183),(1465,1058466873409667279),(1466,1589832797848731696),(1467,95665632747566),(1468,2535581007851665260734022372622370),(1469,37783101309060161110409278),(1470,13577366650333239771216),(1471,252563344724350999822212415494),(1472,118761684885527),(1473,12765709898993713274909),(1474,14462706768234112671750),(1476,6775131975356348764950071230414920),(1477,127558852821031),(1478,127008760471591),(1479,508957341333971006),(1480,931039717331005828323848421448),(1481,972895731106177177),(1482,1715923141249400864),(1483,8744319707418511245374),(1484,113652604392412726822567977),(1485,129207382007962),(1486,14020088512500718198876),(1487,123615100291544634567647238),(1488,6420192083717357158428),(1489,118761684885575),(1490,981903480452710598),(1491,203424885801010),(1493,1044962121573015718),(1494,12322848430735546228806),(1495,67963555842068352477073370509482319890),(1496,990912328102043805),(1497,120960977158287),(1499,940945655644502052921225642029),(1500,120960977182795),(1501,113643639274789055085912152),(1502,10551929453568162258958),(1503,981886985562701887),(1504,222108463186019),(1505,120960977551517),(1506,1026924630433398941),(1507,129207382007965),(1508,108206830817305543899406434),(1509,1630361895557636173),(1510,129207382007995),(1511,534854176828931903333271257224),(1512,12323339323644752551950),(1513,100065759404086),(1514,127008761258150),(1515,232749654376493142173167067150),(1516,102816552403098),(1517,103366643761309),(1518,129205234262173),(1519,391857152744218649),(1520,129205167038618),(1521,13577366650333038248013),(1522,1040451375187288265),(1523,2535600817311215543840439949131810),(1524,120960977158219),(1525,13652184952591946137682),(1526,106391412666798571898257438),(1527,123315045737121698873409602),(1528,34155991750267352478122001),(1529,37782916783059432370339869),(1530,87971601793039),(1531,15975159623998677270554),(1532,36573400654127491885252633),(1533,120410617364573),(1535,846779546498138282),(1536,32040223946947669793529928),(1537,247605539200129040543652315170),(1538,522471439153643582),(1539,127006881423459),(1540,65288783422205408773849233),(1542,87971601760283),(1543,11812593830),(1544,13577366650333239771215),(1545,53199119357155448965939336),(1547,1058470171944599759),(1548,1044962122311327951),(1549,932333094467485841),(1550,8670987642520161861678),(1551,1612398075187101799),(1552,113813011087505),(1553,2535600816102142132265419658395682),(1554,114363102478481),(1555,12987016786332637962257),(1556,127008023118031),(1557,1026942225639629000),(1558,34156139324219942154534929),(1559,8412701696994047139994),(1560,1666400588180938805),(1561,1058472920455184591),(1562,6937391252185562137352696987500616),(1563,129207784571087),(1564,28413151371721600143843357),(1565,129206576603278),(1566,56826228947475102713512088),(1569,96768768688283),(1570,37783211903933668177215517),(1572,13872496541112807530521),(1573,102816149790865),(1574,104575551798932480008347677),(1575,995347200601473056),(1576,4169387547406004125713),(1578,1058448728716075162),(1579,14020088496554242416693),(1580,3394610785512998567962),(1581,1711471770639212636),(1582,11419330890556437215577434880364335338065567678493),(1583,61148585315888538818075264329737175070),(1584,100061799997494),(1585,14020088505352482938909),(1586,1585329197416046624),(1587,122407096840658888262115334),(1588,102816485294234),(1589,819754099772031030),(1590,986391685037899933),(1591,3357703783264471457818),(1592,102816552444058),(1593,1693422187489067096),(1594,113813011087535),(1595,1035927981598785678),(1596,1058472368484507790),(1597,12214255646),(1598,100059182276625),(1599,1044962122311000233),(1601,28413151371729298268962848),(1602,102266796490815),(1603,62871485144761566481203340),(1604,851280396406726710),(1605,114852565094403134571905113),(1606,1040428282691272873),(1607,6715425585332479049791),(1608,113259362353233),(1609,94905289007702009469853725),(1610,117657945710681),(1611,86441553689108172293513230),(1613,10469744731),(1614,711654505246343185),(1615,111227005084638763425333278),(1616,846779546699481242),(1617,837770698043064470),(1618,1666395639304904759),(1619,103366643802266),(1620,15975159617400802197542),(1621,125908511481958),(1622,12416393279),(1623,846779546095444138),(1624,810742502202261534),(1625,13577348635934797389872),(1626,579412461940229568498399379486),(1627,279807093713012229090033926223),(1628,1670904189352116284),(1629,37783396497494438440304690),(1631,7969961829223346978968),(1632,102260017848378),(1634,837755302798901281),(1635,85772108242972),(1636,119856968712281),(1638,6863008549519725232191),(1639,837755298839748666),(1640,100066162245695),(1641,3122240455364105195389350213347628507411390471),(1642,1693422187488665625),(1643,981903480452710550),(1644,14631010397),(1645,79172958330896),(1646,3984978658963770294314),(1647,103366643679391),(1648,27808651554922486349119510),(1649,100066228953135),(1650,7600878270131204579382),(1651,1035927977034801206),(1652,3357703786013250527258),(1653,102816552272015),(1654,8043492043707663343646),(1655,819750799357239312),(1656,309519165923775800519516487697),(1657,96218006151325),(1658,104576031423286146071388186),(1659,8633787863964255625246),(1660,990912328639144093),(1661,13355929156955920621615),(1662,981871588574732318),(1663,1058466322915647630),(1664,936862535503962257),(1665,62871559107391442671247502),(1668,14362542169),(1669,837769597994262591),(1670,1053910488633172043),(1671,1855545176132223056),(1672,1670892643272114214),(1673,1053925882802675799),(1674,968376736504078478),(1675,837770698043064486),(1676,86867391528985),(1677,86871619870750),(1679,12282224793),(1680,102815008735374),(1682,115459191160925),(1683,534855083523247076908274466960),(1684,113261912137782),(1685,819754100107386934),(1686,65288783476248604570755208),(1687,7600878243190485016591),(1688,927827294809628700),(1691,96768767614991),(1694,1925349),(1695,1022418832521027755),(1696,1035941172315086919),(1697,851281496925184150),(1698,15385147569556775731260),(1699,13023964328121953124412),(1700,1035945575932321934),(1701,851282596503937190),(1702,11812593819),(1703,127008760987814),(1704,1040432130981437511),(1705,711630870847250462),(1707,247605237042488134778759692312),(1708,111612242813070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514915,get4 s2514915 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514915 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x317c40a83ef0a11 0xd241478113026e 0x187c40e823f02ba 0x1c9c38c875f137e) (w 0x19242b187250e56 0x24ac1a6819714ee 0x1e942338817100e 0x24440db835d06ee)) (q (w 0x187e6688c850652 0x148440a8137194d 0x24441ae83770c3e 0xd761a68c8514ee) (w 0x187e40a837710bd 0x29521aec53306b9 0xd223b5c9d706ee 0x1dac320492b806a))) (q (q (w 0x216c1bb88109263 0x27c62cf86349393 0x24c639389bf1261 0x241c5f68a530f8d) (w 0x19043c8878d130e 0xca432488210ed6 0x202c1ae8cd1190a 0x24c61ae89308ed7)) (q (w 0x119c3d581b917a5 0xddc49885610ac6 0xca40cb86490ed6 0xd761ae8cd1190a) (w 0x1dae40e837710cd 0x1dac11f892b13c9 0xd341ae85d70bb2 0xd766688a77190a)))) (q (q (q (w 0x24c66478c8d0add 0xca41b1836106fe 0x29dc642823f0b9a 0x27f61c48cae86ff) (w 0x17643b5823f06fe 0x32141948a770bae 0xe24194437f99a2 0xd8449849ff990a)) (q (w 0x29dc65783630802 0x3212498c9ff190a 0xca41c48a77142e 0x26b430f49ff990a) (w 0xd941a48113026e 0x1dac1ae8cd1190a 0x26b64ff89c91262 0x319208ac1150cb1))) (q (q (w 0x26b448885331a8e 0x24c43b589ff1392 0x33446428329032e 0x34043d5493186ba) (w 0xfbc4e4845308ce 0x261c2e18c650ac6 0x2acc3c387911452 0x334419481970c92)) (q (w 0x1dac110837f06ba 0x29dc6428931047e 0x28a45f485c2935b 0x1d7c1b749ff8f0e) (w 0x1cac14b8a290f2a 0x260c2b28c2d0e4a 0x1eac3e6846713fe 0xd940db81b5026e))))) (q (q (q (q (w 0x14cc29089110c3e 0x65c32489ad0a36 0x8841bf8cd10652 0x3214498823f0ed6) (w 0x12b42c1436f94ee 0x260e09b8514895b 0x3214194864917d9 0x26b61b7837719a2)) (q (w 0x31942298d011391 0x65c53b86490ac6 0x27266688c850652 0x27243d284670ac5) (w 0x1e1c51485c307de 0xca40cb86491566 0x8841bf835d19a2 0x3214498823f0ed6))) (q (q (w 0x27261b7837714ee 0x6dc3d28d1b15a9 0x334419481970c92 0x39c1b78377190a) (w 0x244429989c893ff 0x260c48849c993fe 0x146c29085330c3e 0x26fc2e18ab307de)) (q (w 0x272439287271452 0x8841bf835d19a2 0x3214498823f0ed6 0x14cc6a2437f94ee) (w 0x6d44d689110e4e 0xdbc1bb837f0f8e 0xd74498823f0ed6 0x321453b832919a2)))) (q (q (q (w 0xa54346869286bb 0x119c2fe8601040e 0x1d8c1b9436f817a 0xdfe15482a71962) (w 0xdbc3d281b90716 0x2acc1a6835906b6 0x1cac393875f137e 0x2f4406835d05c6)) (q (w 0x32b440b88071032 0x20641bf436f8bb2 0x187e3248c2686ff 0x6c40980db021d) (w 0xd844108cb109ba 0xdfc26b838b06c6 0x158c2af81970d1b 0x32b405e880d0c92))) (q (q (w 0x24c00d8cb08d27 0xe2c031836306c2 0x1a323b5c19706fe 0x20341ae864917da) (w 0x1dac2b08cad017a 0x1a4c229845b1022 0x19241b7861f0f4a 0x32b405e880d06ba)) (q (w 0x204c26e882086df 0x1752349c0db0d1b 0x2b8c269476b8816 0xd426e85d51026) (w 0x203426b8be11042 0x7c42b74911817a 0x90c48887630802 0xbf405e880d1032)))))) (q (q (q (q (q (w 0xc0a488c81d06ba 0x32b41ae89110d26 0x1a32349c7c706de 0x32b41ae869308e2) (w 0x338440a468d8f8e 0x90c1a58113027e 0x11c44098301016e 0xdbc40e8cad06ba)) (q (w 0x1a4e05e880d0f8e 0x2432488c40d1695 0xc0c2678ae3084e 0x204c213c0db09aa) (w 0x11d448888150902 0x151a488c2431032 0x1c5c38e8777122a 0x157c3b7879508b6))) (q (q (w 0x208452a82e50c22 0x205c403880f0c92 0x1a4c15687c706de 0x134c57183408a8f) (w 0x109c181848f094a 0x13ec2a3881301b6 0x1a4c48882431032 0x1f1c656836f103a)) (q (w 0xd061ae80bd101a 0xd2450f85550ba1 0x205409f840d179a 0xdbc40e82430682) (w 0x1a3405e880d0f8e 0x299455a4341903e 0xdfc3d28b9d08ce 0x2f74410828f103a)))) (q (q (q (w 0xd940da881f0716 0x32b405e880d06ba 0xd241b3876286df 0xdbc3e3434b8696) (w 0x1d8a1a0c3410fce 0x15821b3c2a70552 0x208468d836f85ca 0x205c403880f0c92)) (q (w 0x1f9c0d080e7103e 0x13b41b744278682 0xd945ed45478c92 0x2f440684270d1b) (w 0x13b45ca8b9c884f 0x8dc65846938c92 0x20341ae831b063e 0xdfc1c54911817a))) (q (q (w 0x1e943f383651222 0xd740cb81a50342 0x20321bfc0bd101a 0x2072488c0bd0486) (w 0x207c41089110d26 0xdfe1a0842706fe 0x1dd2213c72d1569 0x18cc31a860d092a)) (q (w 0x241c51887590f0e 0x167c2e0874f1452 0x205c403880f141e 0x206a349c81d0bb2) (w 0xc1c2b88d4f196a 0xd8c1a282f9103e 0x2f4406831b1962 0x2446243864c8e9f))))) (q (q (q (q (w 0x15a46a7856f0d81 0x18dc3bb87950c1e 0xbe43a78a551a36 0xc1c1a28349055a) (w 0x32c41b18821195a 0x1d3e05e880d0636 0x188c1bf865b17dd 0x31242d488230c42)) (q (w 0x201c40786370c72 0x207c3e38307102e 0x32b44108d1b048e 0x20544c187e69263) (w 0x146c290853307de 0x208c2ec837f0b86 0x28a440f80bd101a 0x8e440e89310eee))) (q (q (w 0xc6c658874f0442 0x1a4a3a7c0bd101a 0x138c222469394aa 0x1d3e18f874e89c7) (w 0x244a16ac2d517fd 0xca2498c4ed08ce 0x1d3c05e880d070e 0x24c632489308e9f)) (q (w 0x1f9a4c1c35d1045 0x20341bf85330d1a 0xd8c200437f817a 0xdfe1bf88228d1b) (w 0x1b224d6c5d911e1 0x7c440d86c98b3e 0xd8c1b0881f1962 0xd344c180bd101a)))) (q (q (q (w 0x1b224e4c61703b6 0x9842e646c98c2e 0xa543d249ff8802 0x290610b8d4e9413) (w 0x2fea532c3ef0a31 0x11344084afb88ea 0x11fe017847e9657 0x1d8a59ac45306fe)) (q (w 0x2cde180830303e2 0x2cac5b6c45b103d 0xdfc017803708a6 0x206459b864e9657) (w 0x203411b89830e9e 0xdfc0178037017a 0x208c67e8340970f 0x2e1c07080e71416))) (q (q (w 0xbc01b80331032 0xbfa070c4b506fe 0x1d3c1a388231392 0x90c40e80331306) (w 0xd061bf80bd101a 0x32da4e4c1f10919 0x272440d859f141e 0x20643b18b2b1022)) (q (w 0x207440f8d530ae2 0x8dc25a83410486 0x2f4406898306fe 0x167c39c40e181c2) (w 0x206c59a88230746 0xdc40f8ab908a2 0x2034121881d005e 0x384409837f017a))))))) (q (q (q (q (q (q (w 0x206c34988228e73 0x207c110898303e2 0xdfc05e880d0486 0x167c5078a368d27) (w 0x90c40e881f0442 0x2db41bf80bd101a 0x33b24e4c7391022 0x132c2ce8b611696)) (q (w 0x206c2cd85950746 0x354c34983031392 0x1d3c32488190ec6 0x207401b8237103e) (w 0x2db44c180e11026 0x90c2b887391022 0xd041bf80bd101a 0x1e5c51e40e19042))) (q (q (w 0x283c2cf858a8683 0x1a4e1518c8c86ff 0x208239cc3ab1021 0xd34070874f8682) (w 0x1f9c41185330092 0x8fc349479786ca 0x308c27086328d27 0x261430744e196f2)) (q (w 0x2f419487ce930b 0x28de01885189393 0x762595c7db03b1 0x22740ec4b35919a) (w 0x227c0f1885a96c3 0x6a405e883e970f 0x2ed608b87f69753 0x215a5e6c56b1179)))) (q (q (q (w 0x2ed25e9c0bd06ea 0x7e46074bb5824a 0x76c110828497b7 0x35406087d497df) (w 0x215c114886697f7 0x302e05b84ce97fb 0x266e024899b0f9d 0x30560d181a10f41)) (q (w 0x1f9a357c0bd0d5d 0x1fba613c11f024a 0x30c42e4c3f8232 0x7625fdcbfb0f9a) (w 0xfbc2e14c419192 0x312665486de988f 0x314e632805b1235 0xe2a62fc0bd0c95))) (q (q (w 0x2f45aa4c81860e 0x2f4116833496ab 0x10c621885f29933 0x15ec10082cf0395) (w 0x32962408ca49953 0x236a65ac37901c1 0x9ec4b2886703c6 0x32f62ec8cfa996f)) (q (w 0x330e1a282f90509 0x332e05e832910e1 0x5b2668c1db1a9d 0x1440bf4ce18a36) (w 0x225c3c58b649a03 0x1e2e459845308b6 0x64a49cc9390c69 0x2c3a682c0d700be))))) (q (q (q (q (w 0xcb431a4d0780be 0x348e29586ea9a3b 0x22a2699c6170c85 0x9dc4224d35880e) (w 0x2de41c58201054a 0xb3468484e50372 0x18f431a8b31060e 0x14841108341069a)) (q (w 0x175c45487b30b9a 0x17fc231878b08ce 0x15a441688870c06 0x22dc45a859f1162) (w 0x241c325899d0ebe 0x22cc02485850f32 0x2f8e2308be28c7b 0xb1c1b2833510e5))) (q (q (w 0x13a40da8b790716 0x173459882211a12 0x1e2c2fe85d70c76 0x14cc29588a90fea) (w 0x15a44168a3d0a42 0x26fc36f86651162 0x814183828f160e 0x241c325875f145e)) (q (w 0x167c45b80490f32 0x221c2c288b51166 0x13a4375478b8c7a 0x72c30b8b3109ca) (w 0x8143c582cd049e 0x241c31e8be3145e 0x221c32587990ebe 0x22cc2cf882d1156)))) (q (q (q (w 0x18f645b8049116a 0x10044ff8265195d 0x2d4a3c5c23f0b9a 0x34ee2ff8d398bae) (w 0xc040c7833f19bd 0xc1c68480d7035e 0x22d42cf8635122a 0x22a468387f49a8b)) (q (w 0x1902683c5210a66 0x341464a8d070bf2 0x34ec14a87b30362 0x1e044df875f130e) (w 0xcb46a287790efe 0x1e2c4228b57196a 0x192445a859f116e 0x22cc31e80bd10e6))) (q (q (w 0x21722fcc5691162 0x884623463d85e2 0x1a4144844d188f 0x351668e88b49a0b) (w 0x351e44b8d050f65 0x34d22fcc56b0bf1 0x14ac3794d3595fa 0x8842004d538a5e)) (q (w 0x326419a8d55848e 0x356e20685d49933 0x2c5a6aec22f04ed 0x14bc6914b1789d2) (w 0x357e024891c9a47 0x303a699c5d91a65 0x7cc5204d6183e6 0x7aa520cd6112f2)))))) (q (q (q (q (q (w 0x7ae13b82790016 0x4dc28a8c470691 0x358e0ed86ae988f 0x303a6b2c00f03d1) (w 0x2e3413b4d679ac6 0x25e42ce8d1c971b 0x22d42fc88af0ad2 0x1ecc0ce881292f3)) (q (w 0x353a68ec06900e2 0x326259fc595167e 0x322c2af4c99856e 0x16746b185949917) (w 0x1b144578569145e 0x22d46af87770dbe 0x35a602488b70bf2 0x1ecc682c2a51a09))) (q (q (w 0x21726b5c467112e 0x357c3bb89791ad2 0x8845cb85cc9adb 0x16ac691869d03d6) (w 0x35a439a87370b52 0x15a4458856d145e 0x357c3bb8c5f133a 0x221c45585f9116a)) (q (w 0x211445b80491166 0x2e342ff4b979ada 0x21145cb85d90452 0x15a462f899d1ada) (w 0x22cc02485f9115e 0x2e366af8759116e 0x348c31684630c09 0xd542f286470c86)))) (q (q (q (w 0xc3c185865a8c0b 0x7cc5448b3e972f 0x16542ce8d3a967f 0x25b44b7865a9ad3) (w 0x9dc11085cd0bae 0x2cfc4228d6903b6 0x2e5c42e8c5f133a 0x15b439a87370c0a)) (q (w 0x20b445588871162 0x1242fc88af0ad2 0x1d6445a88b3116e 0x18165c68d5f0f0e) (w 0x18b40e58d231639 0x17fc23183550b56 0x176455a8d3312da 0x1d643c38b8d0c0a))) (q (q (w 0x20b445588871abe 0x22d445988b70092 0x2c742f186ea8c0b 0x22d4196863709ca) (w 0x221c45588b71a46 0x357c3bb8a2f0b52 0x1242fc856d0e6a 0x2e3645a88b3116e)) (q (w 0x12c1a480350899 0x211413b827b0442 0x1ecc2ca81db1a0a 0x119c1a6859d112e) (w 0x34cc2ff845308b6 0x1e1c4d98751156a 0x247436f864b0eb2 0x17e445785690bb2))))) (q (q (q (q (w 0x22d445988b70092 0x35a2682c60510e6 0x22cc2fc88af0ad2 0x9dc6aa8d5c9adb) (w 0x1d646b681db0d56 0x1cdc42286a51abe 0x3414458856d0f16 0x17e42b4860510e6)) (q (w 0x348c32046058092 0xa3c6b388729a0b 0x12436f86c50c0a 0x357c3bb897910ba) (w 0xdc415689d89aab 0x21746aa81ef05e2 0x16540ed88ad12f2 0x1b7c3628d450b3a))) (q (q (w 0x15a46af87770092 0x18f24bcc5f9115e 0x72c1c582c90642 0x3424691834d0372) (w 0x1ecc4918b1d0c86 0x211414882950c2e 0x16ac2ca81db12f2 0x1b146a2859d0b52)) (q (w 0x221c5c685d90dbe 0x22bc2b4882d1156 0x22cc45b80490bf2 0x1ddc302828f116a) (w 0x326231ecd5f0f0e 0x21743328b97049e 0x1e2c59f88730dbe 0x15a441688ab04d6)))) (q (q (q (w 0x18f445a8049115e 0x1cdc35288b10c0a 0x18ca352c5f90ada 0x190a4bccd2309d2) (w 0x196c1668b530bae 0x1a9442282910c2e 0x22ac458856d0e6e 0x22dc2fc8569105a)) (q (w 0x357c3c388b51166 0x1a96302863d040a 0x2dec60884531ad5 0x192c3a888b30bb2) (w 0x13f259fc049116e 0x2c743218d23049e 0x13f610285a90c5a 0x185c58e85570c65))) (q (q (w 0x1a942ec84fd16f6 0x12441688ab110e 0x1ddc45a88b3116e 0x181431e8d5f0f0e) (w 0x18b62b48b528c0b 0x15a46a289091a75 0x118427286ea8c7b 0x1d7c48386010c6e)) (q (w 0x348c320878f0f1a 0x18b42eb863d0b52 0x22ac44388b5065a 0x17e42b687351162) (w 0x337c19f83008c7b 0x32b406b8a4b067f 0x1e3448386371a12 0x1ecc0d88d070c82)))))))) (q (q (q (q (q (q (q (w 0x32d445b863d052a 0x22d4196862d0bae 0x22c43c58b57108a 0x15a430280bd10e6) (w 0x241c4bc86408c7b 0x34ec3ad875d137e 0x1cd445b88ab110e 0x18b42eb85f90ada)) (q (w 0x15a445888b5065a 0x116c61b88968d4b 0x1e3c3af860108a6 0x1a942d48d230c82) (w 0x1cd445b88ab110e 0x18b42eb85f90ada 0x15a445888b5065a 0x35c1b18b368c5b))) (q (q (w 0xc4c0d887d50716 0xa4414a865b0f66 0xc1c316828f0526 0x2d5c65a88b50c7a) (w 0x15b43c58737108a 0x20b445688ab1162 0x21cc2fc88af0ad2 0x1eca316c605017a)) (q (w 0x6bc0d887d51456 0x21cc324835d0652 0xcfc4bf463d817a 0x21cc65681af01ae) (w 0x1fd219fc2e3017a 0x116c0d08897025e 0x1d7c4c386010ac2 0x341c320878f0f22)))) (q (q (q (w 0x325451587b30362 0x211465a833f0faa 0x15a431e8a41065a 0x21cc32485f9115e) (w 0x176445a8605017a 0x24c2097c8b70c5a 0x18f63ea87b30c2e 0x65c53181af0362)) (q (w 0x21cc42e835d0652 0x18ca352c8b5017a 0x261c483855f0bf6 0x341c32087910f1a) (w 0xcfc3d98c950362 0xcb44228cb5052a 0x176409786a51482 0x17e445785690c5a))) (q (q (w 0x22d445b86050c92 0xec0b3412f9166 0x18b609b8b6e8c0b 0x1a52352c0b702f9) (w 0x18b43fa47918482 0x146c29085331152 0x113c03487b28c5b 0x24b2484c45308ce)) (q (w 0x4dc3fa492d865a 0x1744223844c9263 0xd240898d34888f 0x2bf24bcc3ef0b92) (w 0x12c227497f8226 0x2dbe0ed859104f6 0x6425c6c0631875 0x9041444c9980ca))))) (q (q (q (q (w 0xf0269aca891a0f 0xa2c5ea859b00d2 0x351629189da9a77 0x26d23a5c74b0eed) (w 0xd341c549b580c2 0x24b43b48b069aab 0x217445a8049025e 0x1d442e04d679482)) (q (w 0x17641108cdc9ad7 0x1e2c1b888b1195e 0x34ec0f78d6710e6 0x22dc024812f115a) (w 0xe8c484889699bb 0x24d43018b3908b6 0x192c2cf812f0ebe 0x158a484c8b50092))) (q (q (w 0x359c4574d3b8a42 0x22c43c588731212 0x33743d984670efa 0x242445788b70092) (w 0x27fc3be88b099bb 0x353c3d9827f08ce 0x22bc66e82a3054a 0x242645b80491212)) (q (w 0x1da44968d6110b9 0x4bc45a8049160e 0x1a4c1b88cae99bb 0x33744394d67847e) (w 0xa2266ec8ad1ace 0x1d446a34d6d80de 0x192c229845b08ce 0x337445885d90efa)))) (q (q (q (w 0x157a6a3c8b70092 0x180461184e50a56 0x25443af89870c06 0x12441688870c96) (w 0x1ecc23388b5116e 0xa7c4e582c5054a 0x24242b78d470546 0x24241478cdc9213)) (q (w 0x351e32c8d5299bb 0x347440989db01a2 0x20b4455888700e2 0x196437c83b69a3b) (w 0x347444b84410022 0x217417882f5013a 0xa240ed81f30096 0x13f42d48221050a))) (q (q (w 0x26fc59f85c10bf6 0x1b143af87050ea2 0x176436f864b160e 0x22ac4438cdd1162) (w 0x22dc024812f105a 0x1614484828f116a 0x33766a8844089fb 0x15bc484828f1a69)) (q (w 0x251459f490989fa 0x22bc2cf89091162 0x13f645a804909fa 0x23c04881b915f1) (w 0x119c2ce87b30b26 0x99c30085ff08a6 0x173420085d7039a 0x9dc13d82210096)))))) (q (q (q (q (q (w 0x1b7c4d98d6903b6 0x13f4422864b0ebe 0x325431b49098092 0x251617f83070642) (w 0x16a45bc84e50abd 0x2cfe30186011732 0x114c2eb8979088d 0x191459f8641069a)) (q (w 0x22dc41688870c5a 0x192c3af86df1366 0x1e6448389bf0e36 0x183c1588951130e) (w 0x1da44968873065a 0x13f44228049160e 0x308a223c12f116a 0x180c3008b3f0a56))) (q (q (w 0xac4223889708b6 0x1d7c45b882d110e 0x261c3cc89070c96 0x2c1c3b4860f12a2) (w 0x4bc45a832d0092 0x19141648b3e888f 0x2a1c22988a90a42 0x22dc416888716de)) (q (w 0x261c4df864b0ebe 0x9ec025859112a2 0x111c42e894503b6 0x2c1c3b4860f055a) (w 0x1e64483832d025e 0x12436f89b3116a 0x1742316c4fd108a 0x6c4496c191006a)))) (q (q (q (w 0x18043d988130bae 0x225c22d805500b6 0x9ec110804b0c5a 0x21744a281db04ee) (w 0xcb430782ad088e 0x26cc45a812f1212 0x1da4325875f0dbe 0x21143cc8907160e)) (q (w 0x2de2484c04909fa 0x18cc16384e509d2 0x12224bcc5f70c6a 0x148429582c91542) (w 0x28c4bc8b1d0c86 0xa441968c050c1e 0x26fc48389090526 0x221c58387990ed2))) (q (q (w 0x124097882d1156 0x13f442288b5116e 0x13942748b248147 0x24241968b309213) (w 0x167c5f180491156 0x21140f288b7116a 0xfbc56741e589fa 0x180c2eb82710b96)) (q (w 0x162c0f2845b162a 0x1d7c38289351672 0x2114024812f0c96 0x22bc45a859f09fa) (w 0x28e05181e58ade 0xd9455985330fe9 0x2aec44b4271869a 0x22a22e5c45308b6))))) (q (q (q (q (w 0x322c29085331262 0x9c41a485cb16f6 0x32f42e088730442 0x25443a889bf130e) (w 0x4bc2ec864b160e 0x211445a88b70092 0x18b461b427189fa 0xa3c229845b112e)) (q (w 0x172e13888b10146 0x27fc6b482210771 0x9c445880a3051e 0x192c3af86df1366) (w 0xee602484fd108a 0x16c110892d1025 0x76c13d82770096 0x183c42e82ad128a))) (q (q (w 0xee43168447112e 0x16ac2d485d717ce 0x221c2e586030c02 0x22d445b812f105a) (w 0x22c40518389051e 0x1d7c36f89b304e2 0x241c58387690c96 0x12427e88450f32)) (q (w 0x28e13888b103ca 0x292a0f2c96d0395 0x28c4594271825a 0x18c204844c8147) (w 0x111e1c189fc8773 0x1a4c27ec29f0e91 0xca450c856f1ace 0x172e11f878b088e)))) (q (q (q (w 0x337a316c1a11889 0x1fd4416c3650356 0x3254196862d110f 0x2d5c65a833f0faa) (w 0x21cc45685cb108a 0x18b645a80a3017a 0x1ecc3fa8c951345 0x65c0d881ab035e)) (q (w 0x2f4439835d0652 0x241c0ed89449213 0x22bc3c682ad0d92 0xcb45208643130a) (w 0x24242ec812f0ae2 0x22cc45a862d1162 0x6844bd492d8146 0x1f5464a88871263))) (q (q (w 0x24b44228cb5067e 0x18b445885d91212 0x2f443988b3116a 0x18f445a462d8146) (w 0x6c40d78a631166 0x21741ae8329032e 0x22dc05180bd10e6 0x2f44ec88728c7b)) (q (w 0x22dc316834d0146 0x1db41108d6a90bb 0xcb44e3860f195e 0x176442e82ad057a) (w 0x172c45988b51162 0x2f4439812f115a 0x22dc316834d0146 0x6c41c545cb8c7a))))))) (q (q (q (q (q (q (w 0x18dc3d9830706ce 0x1e544c3877712b6 0xab4196860f0ede 0x342445988b510ba) (w 0x211465a833f0faa 0x18b41a6863d0b96 0x2f43248873116e 0x4be456812f0146)) (q (w 0x1fd219fc0b70d11 0x35ac62f45cb822e 0x2fdc36f462d8bb2 0x1db62d2858a8c7b) (w 0x14cc3b7c45d13b5 0x16f428447d58fea 0x348c0e545bd8c8e 0x21762338d3a908b))) (q (q (w 0x124233853313b5 0x22b6068864c910f 0x25c00483cf0dd1 0x158c322841d0946) (w 0x53c0bf817d0ac2 0x198c4c3878702a2 0xcdc36a86d10cf6 0x2f41ab81170a66)) (q (w 0x14844c540978a8a 0x53e2a280bd024a 0x18020a8c5231899 0x2f44f6441d88ce) (w 0x23dc4f4844c8947 0x1b5615b8b548cf7 0xbc2484c0bd1a89 0xbda496c30f03ba)))) (q (q (q (w 0x19324a2c27d02f6 0x77432a89798242 0xabc4a2835503c2 0x1b144d98b23066a) (w 0xabe05e86df0cca 0x67a456c0cb1159 0x67e11181e103ba 0x29ea4d1c4e90abd)) (q (w 0x183a4f4c0bd0452 0x1cd40e5856d0c36 0x27f65fd881293db 0x282a50cc055112d) (w 0x298e2ea8a890066 0x29ee12a82610ba1 0x18b2550c2290669 0x25645944b3f8ad6))) (q (q (w 0x2c1c3a685c492b3 0x7b468b4b578ad6 0x2fde02d854a96df 0xc0a65ec0bd1239) (w 0x9f40c081db016e 0x34ee07c808c9a3b 0x20126a2c03114f5 0x185c6224d518c2e)) (q (w 0x23b429088c29acf 0x35be48d85649ad3 0x158c26e845d1149 0x19dc0954d718ac2) (w 0x254c13e412b8ca6 0x24dc47249538302 0x11d45464d738756 0xe341c884c29aeb))))) (q (q (q (q (w 0x35e61d1844a9aef 0x2c4e06a8b130dc9 0x1d826bdc46711d5 0x14843224d7d80de) (w 0x36061d58a7e9aff 0x1f026c1c4811705 0x35c66b8856109ba 0x36164018d31155d)) (q (w 0x14cc4768c91155d 0x82557cd711b0a 0x116c3df43eb87d6 0x21b216dc2db0f62) (w 0xd761ae898306ee 0x23a24c1c46713b5 0x158c2b0846709ba 0x14cc172861e9ae3))) (q (q (w 0x361e02986889b0b 0x1594290845d1131 0x14845974d898ac2 0x34be697880a965f) (w 0x12d45fd80c90f8d 0x363658d88989b17 0x30c6c7c05b0301 0x1c7425c85069b23)) (q (w 0x1dae121876a8973 0x1ba26c9c1e31361 0x121c24a841300ae 0x252c2838509192e) (w 0x1b7c573871b079e 0x4642918b0713b6 0x234c41c8803090f 0x12e45944c979126)))) (q (q (q (w 0x237a25ccae712a2 0x257c4264d739ae6 0x2c524afc8471086 0x31926cacc650e5a) (w 0x1ed25bac45b16ea 0x208a6cbc7c30a42 0x14b43794cfd99fa 0x49425c452d8a62)) (q (w 0x14c60928b288973 0x36662bd85770c65 0x217a6cdcbdd11b5 0x1ba26cec8a901aa) (w 0x106c3aa4d9f8246 0x14223aac6410c8a 0x2c1c4ed871b0826 0x2c6c4364da18a3e))) (q (q (w 0x369609288569b47 0xc0a6d3c0b71651 0x148425c4da9841e 0x239225cc8c311da) (w 0x2e7c6a94a6f94de 0xc8e1918c089b57 0x42a355c6ab04f9 0xc8c0ec831d015e)) (q (w 0x884624431d91aa 0x1aa635482f68647 0x4a632986770251 0x11644d146778142) (w 0x30260fd821e9347 0x36b645085d91145 0x36be15b84810c25 0x20dc4678891132d)))))) (q (q (q (q (q (w 0x1b443c38a3c932f 0x239c29088be8da3 0x36a66d4810e9b63 0xc626d9cafd06bd) (w 0x146c28b49c19382 0x11140ba85068a2f 0x9540ec4db58902 0x35ce6b988a49b6f)) (q (w 0x52a6dcc1990fdd 0x1f5445b4dbb83c6 0x27c444047d58f66 0x1e8a6dec87b10fe) (w 0x207a6dfc199033a 0x9ec0bf8a099412 0x230a6e0c9b31296 0x239447688031926))) (q (q (w 0x45c3764c939102 0x220447688031042 0x37160ce87ac9b87 0x238a6e3c2cb1045) (w 0x208a6e4c87f0452 0x11c26e5c8830a96 0xaaa5e7c0db179e 0x1e926e6c1cf03a6)) (q (w 0x203264ecdbf193a 0x21fa6dfc87100b6 0xa543d8496992d2 0x2f4c5d44dcf9146) (w 0x374653b81af0652 0x2c022c0c58103b1 0x6743dc4dd38332 0x375e02a87b29bab)))) (q (q (q (w 0x33ea2e5c5cb10e5 0x6740a74dd98ad6 0x1e841538b2a9bb7 0x1f126eec19d0336) (w 0x1f9a6efc19b0332 0x37866ef87c70342 0x24626f1c8d103b1 0x22926c8cd9108b6)) (q (w 0x24a26f2c7d309da 0x6f44ef4de788b6 0xa54301827b0b56 0x230c092888093bf) (w 0x37ae45d81d89bd3 0x11743e084ed0f41 0x37b62b085631bca 0x1e8a3dcc7b903b1))) (q (q (w 0x305660a87c5034a 0x37be3f284ed11d9 0x200a4f5c9eb0f9d 0x14cc4534df18a66) (w 0x14846484df38fe6 0x20026fac5650ac2 0x37ba6fbc8eb0a66 0x23b26fccded0a42)) (q (w 0x37e46fa4df19be2 0x1ecc68088129beb 0x379422d89029a03 0x1f1a6fcc5610ac6) (w 0x1e826fdc19d034a 0x37f66fd87a50336 0x37fe44c80550f69 0x1ed46ff829504f5))))) (q (q (q (q (w 0x36b44534e019182 0x381666c8ae69c07 0x381e3e981a10fe5 0x6943eb85210fc9) (w 0x6844004e099b2e 0x381c5c78e0b8fc2 0x20bc17288c09c0f 0x222446187f7118a)) (q (w 0x229c6d686469c1b 0x22d419686449c1f 0x1a04352432d916e 0x185608b86150602) (w 0x59c0b684b30165 0x14845708a9a8967 0x118c02b8daa8d4b 0x226c45186891652))) (q (q (w 0x2472708c8851056 0xe2a709c725196a 0x385e0db8e15854e 0x1e6459489a91609) (w 0x255270cc0c3160b 0x25563cc86891352 0x180270dc22303d5 0x18ca70ec6031846)) (q (w 0x1e644838b1d0bea 0x229c6c888ea9c3f 0x114c4aa4d918336 0xda46f549559252) (w 0x1a9444c4e2186d6 0xb6c6b746a590e2 0x33c26b7ccb514ce 0x365c6d888c1052a)))) (q (q (q (w 0x2aa45944cf18a42 0x3862711ccb514f2 0x137c0cd8ae70a36 0x137c6c68d909c33) (w 0x3636061819b14f2 0x36326c8ccb51c31 0x66c65a8d9112aa 0x2cca6c6c0c309be)) (q (w 0x54c2b74d9186ce 0xa543304e19839e 0x3322330c05108ce 0x38964f58def029e) (w 0x365c4628cc91b11 0xe26c4cded1bea 0x372c4624df5884a 0x389e2208dce9b97))) (q (q (w 0x1a964538de50d49 0x299c16d8e2704f5 0xdac70b4e27996a 0xc0c2c884d49c2f) (w 0x365c6788d7a9c53 0x23126bdc5650ac2 0x331a715c883024a 0x1f02716c9eb1ba6)) (q (w 0x13b4664890310ba 0x134a717c0e71bde 0x38bc6bd4e3192c2 0x8641f484d29c67) (w 0xf404742198046 0x246a10cc21900c6 0x4943d6491b8096 0x6040be80510f6a))))))))) (q (q (q (q (q (q (q (q (w 0x14cc08b846a9c6b 0x38de0318ab888d7 0x114c0c08e251231 0x102c55c89990096) (w 0x273c57284209233 0x38e61b58bc49c4b 0x14426e1cdc311c9 0x13b47124e3b826a)) (q (w 0x25c4014e3d8842 0x224c41c88d311da 0x152c4604e3f9102 0x365c233805110fe) (w 0x23aa720c5610aca 0x116c6f94e4395ca 0x2a2a722c5610aca 0x2b944534a8b80b6))) (q (q (w 0xefc6558e309c8f 0x239433088e89c63 0x392644088ed0f82 0x392e6a889150ff9) (w 0x3936441822911cd 0x114c543891b0ac9 0x35bc1df86bf1232 0x2f0c6f84919996a)) (q (w 0x38bc2b1840d0a36 0x240c3e0892708ce 0x39c65a891909da 0x2f1c46149198336) (w 0x23b428d85211be2 0x22942058e369237 0x38de474891b18a6 0x229a727ca791145)))) (q (q (q (w 0x393c22d88711c22 0x3946031844e9c23 0x15942298e11077e 0x38dc70984ed0ac2) (w 0x24660cd8cb51232 0x113a610c40b1841 0x22941df8c1907c6 0x29bc4a9804b00b6)) (q (w 0x38442b2495384d6 0x384665a8e130ac2 0x24f41f1879317c9 0xefc6558c1912c2) (w 0x13b470843e38b0a 0x353c0ed895307c6 0x66c65a89190ae2 0x139c3794793816e))) (q (q (w 0x15c5cf846108c6 0x2ca4392856315ce 0x23a448e891b0d12 0x2204449883911a6) (w 0x101c14349198336 0x24a42298c36850f 0x32d448c84ed1c22 0x23a248cc56f0336)) (q (w 0x237c4728a6f167e 0x2324a9c88111da 0x38cc0db8e138076 0x132c57c8d250a26) (w 0x12c0898987089e 0x2ca44a884530a36 0x38444948ae70d12 0x1e4c48c895309da))))) (q (q (q (q (w 0x66c073826b016e 0x1e4e6c68cb50146 0x1be429b83c7076d 0x45c5cf85151006) (w 0x110405f88c30226 0x27cc0c08bf702fe 0xfbc39887251296 0x16c22d8a8b0aca)) (q (w 0x20e446a88930336 0x230c0928b08876f 0x134c252890b15b6 0x229458183bf08ea) (w 0x16140cd80e7076e 0x37e405f8daa876f 0x252c392818102fe 0x116c220870913e6))) (q (q (w 0xe8c1df8de500b6 0xedc26b84eb09a6 0x20e446988ed11d2 0x66c07388811126) (w 0x193422c89cc876f 0x20dc46788a30a56 0xf1e20c88eb1122 0x20ac4428d47114d)) (q (w 0xf1c22d84631136 0x2fc49385610aca 0x66c70883c78172 0x1e4c1db84ed1517) (w 0xede65a8d8d0146 0x12944858adb091d 0xedc58183bf09a6 0x363465a80a301ce)))) (q (q (q (w 0x32d454543b78f26 0x2be62c28e309517 0x116c1d186ad04f9 0x37942698a6f00b6) (w 0x2a2c26b84ed1206 0x15c46a781db15f2 0x28c073826b076e 0xede3c98d8d196a)) (q (w 0xedc3c9826b0609 0x54e0e78152876f 0x1f0c3d685d91bb1 0x321a356c7bd0f7e) (w 0x34940158e33036e 0x113c22684cb0a26 0x5f448c804b0226 0x39c65a80b70302))) (q (q (w 0xedc18f81530336 0x198c4c383050a36 0x24a44a88ae708a6 0x66c65a80a31516) (w 0xedc18f81531b1a 0x30ec568479384d6 0xbc0148a2104fa 0x254c2008b530442)) (q (w 0x83c10586df1366 0x1e4c2768d1703b6 0x73418f8e1902a6 0x32d413583b7039e) (w 0x1e4e53c88a4876f 0xdca48cca791c8d 0x8dc1a44373857a 0x2b4672388a49517)))))) (q (q (q (q (q (w 0x4fc0be8cd915c1 0x1d2470b8be10226 0x90c3464ae1816e 0x2b846a782fd13b2) (w 0x29e45b0468d86e6 0x2b841b189d895c3 0x15c41b98d4f05fa 0x2dc6b78cb50d1a)) (q (w 0xdf417d89d88d1b 0x1d242e942fb8d1a 0x253c71445d397c2 0x4fc01a85d515c6) (w 0xc0c15e82430ba6 0x15fc2c9468d8602 0x2b341d18b37129f 0x9f40898e270442))) (q (q (w 0x1c944d98dc113e6 0x299c16d85650e62 0x2b8618181db196a 0x2c266f18de716c1) (w 0x9a409f84f90bdd 0xa9c11b803d159a 0x15c45708b0906c6 0x32d418082bd0d1a)) (q (w 0x13e672188e8807b 0x252c0bf81131515 0x13e422d85650e62 0xdf471e8ad100b6) (w 0xbec01e83070636 0x36341db8cb50146 0x174a01ec0e70336 0x102c1218ab9005a)))) (q (q (q (w 0x28c1f1857106e6 0x363465a803d05f7 0x8e4360403d876e 0x44c59445ef97c2) (w 0x2c241b186c19516 0x2462545c0b7057a 0x1e4c5458b33060e 0xedc0cd8cb5016e)) (q (w 0xc0a48cc26b007a 0x2b861358a8b83ee 0xc1c5688de709f1 0x66c65a891915c2) (w 0x24544644919807a 0x378c21087630e76 0x336c48a4ad1857a 0x2b863e0892f0f7e))) (q (q (w 0x1d8c39d8b311191 0x2d8615e8de30842 0x1b061b180b70d81 0x2fde5998b611516) (w 0x119c3bb821915c1 0x1b04494891d08a6 0xc6c1c28e3d09f2 0x24640518bf7060e)) (q (w 0x39c65a826b007a 0xf61db8d8d0336 0xe2a10cc9d119b1 0x3912360c365036e) (w 0xaa43608e4f124e 0x174248cccb51ade 0x90c4cc89279442 0x274654085710816))))) (q (q (q (q (w 0x7c459b80b71232 0x2fde18f81d1039a 0x32d418f83c71231 0xf1e0cd83b7007a) (w 0x132c15486c11a49 0x12c028844f15c2 0x1a2422987770226 0x24a4573891d1652)) (q (w 0x23a6a3c31f016e 0x1442268ae10056 0x8626b7c4530096 0x9f4110834906ca) (w 0x26cc3bb8abb1ade 0x1b7c48e84530a36 0x83c105892915ce 0xf1c6a3830303b6))) (q (q (w 0xf418f80a317ee 0xedc6c6819b196a 0x110420986e8807b 0x2fc26983a30886) (w 0x1e4c02d80b70172 0x139c26b819b1bca 0x224c0738d0909d6 0x86627688d31072)) (q (w 0x264c3828bd10a29 0x14846f886851992 0xcac62981810a36 0xf1e22d805b1bde) (w 0x37e429985210255 0x27cc4a5872502fe 0x134c1d184410e12 0xf1c05b80b9017e)))) (q (q (q (w 0x23a46f2805b08b6 0x37bc68488931072 0xcac0cd80e7196a 0xf427684d7076e) (w 0x1a161df84d2817f 0xedc65a82fb017d 0x118459240bf9b1a 0x9d4137858f0c02)) (q (w 0xbee2b585d90b82 0x17bc3c9c2430801 0x1a2402b82fb11ca 0x1d6447488d3016e) (w 0x1cf4583874d123a 0x239217dc4350f32 0x1d8c309856b0bde 0x133c23a8765055a))) (q (q (w 0x1c1c3b4821905f6 0x23fc46a8951160e 0x2fc2b78def1a12 0x66c0738cb504d6) (w 0x13ac27384d7076e 0x2fe6c6803d09da 0x2dc1e389d11149 0x7c459b8d0911d2)) (q (w 0xf1e18f81d1039a 0x76c49b876b11c9 0xbec26983030746 0x23fc4a887070432) (w 0xf1c2b78def1a12 0x13ac27680bf063e 0xedc01e84d709ce 0x36340cd80e7196a))))))) (q (q (q (q (q (q (w 0x2fe48e8a42807b 0x16c6df81251131 0x86665a818102fa 0x180a17dc59f017d) (w 0xefc4a043b7851e 0x139e6678874878f 0x343a275c2a91b21 0x2cc45c7891d0c76)) (q (w 0x72a2f7c45b0b3e 0x348c5bc864306aa 0xc4c231852b0f0e 0x24a4573891d062a) (w 0x201c4078a5515ca 0x20842768823102e 0x157a3b2c81f196a 0x1dae4a889871c3e))) (q (q (w 0x14ac2ad8b790c01 0x16a41c5828f0ed6 0x1ddc0a986330e82 0xc1c18a83130eb2) (w 0x32d452a8ae5123a 0x13b44118807101e 0x65c6f0881f1042 0x39c01e880d0eca)) (q (w 0x274652a8b308ecb 0x13b440f87651036 0x1d9601e8cb51042 0x1a6c148824b03d5) (w 0x348c5bc81cb0c86 0x26cc3c384630a56 0x24a457383150626 0x295457286df123a)))) (q (q (q (w 0xb8c68d881f1042 0x201c40780e7196a 0x161401e8823102e 0xc561b389d883d7) (w 0xd943d2880f8716 0x7ac0cb8de11bf6 0x1d9401e881901ce 0x207c4e8882083d7)) (q (w 0x32d40f5881b1a32 0x32d457241eb807a 0x7ac41084ed060e 0x2b4a01ec03d1046) (w 0xda46f041eb8992 0xa544ee47659656 0xaaa40cc05115aa 0x38e41c549d184c2))) (q (q (w 0x25c40049dd836a 0x21fc4488837119e 0x76c40c8a4391d6 0xcfc1808303055a) (w 0x11ac401481980a2 0x388a569c8e911ca 0x33425e8ccb512aa 0x8a43168c490ad2)) (q (w 0x314e1b6838a97ef 0x172e65a85cb1a01 0x200c71f82ad0c29 0x23b444084211be2) (w 0xacc2ec89ec8c2b 0x332618b81c912da 0x16a42d58d230d9a 0x1ddc3c387690c66))))) (q (q (q (q (w 0x2b9448e8b070ed6 0x1f943f087e30c2e 0x1f643e487d10f9e 0xb6c56d8e40999f) (w 0x24a4392866308a6 0x27fc571891d12a2 0xaac6e682551a2e 0x369c0834cd184d6)) (q (w 0x5c40b580830226 0x1d2461b8b089a03 0x146c2298d01015e 0x334470b8ae71252) (w 0x30de0da81530716 0xdac3a4858116a5 0x54c61b858186d2 0x32d401e8585199e))) (q (q (w 0x101c5334c3785c6 0x1dac4ce8d9704f6 0x345c30b8c5f03b6 0x1f043e187ad14f6) (w 0x9ac1558dcd0f7e 0x33fa668c28f196a 0x26640974cff80c6 0x230c5a08db507de)) (q (w 0x2e3c22988a519fe 0x1c5c38e891b0abe 0x23a448e89510e4a 0x386c347491b9102) (w 0xc5c36386cb0d2e 0x390c3c186330412 0x1b7c4d9887f106e 0x1a3e48e87771b32)))) (q (q (q (w 0x229a34bc6170ed5 0x2e3c22986971576 0x5c40b3851b0abe 0x2474392868f0076) (w 0xa3c16280af1236 0xe2c61b819d19a2 0x161466781b50b02 0x54c1718cb5007a)) (q (w 0x76c19189fe8d8f 0x385c3638d170e92 0x16041c5828f19a2 0x161466781b502a6) (w 0x6741718cb5007a 0x14cc3b54323986e 0x1e8c3df87c319b6 0x37c457346c79032))) (q (q (w 0x1b1e65a8c9d0d8e 0xb143478cff1c89 0x1c942c2803d05c6 0x114c5738cd9123a) (w 0xa1a347ccb51252 0x33643478b090e92 0xa3c0a9861515ce 0x1b1c0dc838b054e)) (q (w 0xf42c28ccf0646 0x387230ac2e3196a 0x24742ad852b0eb2 0x35440ec876b058a) (w 0x200c3fd87e90fe2 0x18540cc8dc71002 0x54c1c5828f054e 0x333c19186c70372)))))) (q (q (q (q (q (w 0xb8c65a803d0b0a 0x2dc5e8812e8c2b 0x1a3e16b8d4308e2 0x287c573840d19b1) (w 0x206665a868f06da 0x348c48dc2b313d9 0x190c2d485e51846 0x1e1c3b486331732)) (q (w 0x247458387590eee 0x35441a0855b0a56 0x1fbc3f487f90fe2 0x6646e388011006) (w 0x333c30a834d1032 0xb8c65a803d0b0a 0x5b2191c3230b72 0x114c16d851b1576))) (q (q (w 0xaac4948ae704be 0x2d8a12fc26b196a 0x34040578b350452 0x385c5738c490a36) (w 0x76c1c5828f04be 0x54c19185711a9e 0xf42c28ccf036a 0x273a12fc2e3196a)) (q (w 0x2cd46f1873b0f12 0x18561a6836906d6 0x32d4191815304be 0x1eb45fb87bc84bf) (w 0xec0b848198f86 0x1a5e05786970a36 0x1a5c59a8bf716c5 0x29bc40c8e171c9a)))) (q (q (q (w 0xe2c1478c491b92 0x15c46a781db04d6 0x18540ce81b502a6 0x1614667815304be) (w 0xc8c1718cb5007a 0x1ffc5fb87ee84bf 0x31246e48e4d0a66 0x12c19f8ca28c2b)) (q (w 0x1a3c1b682630122 0x114c30a828f0716 0x353c0ed8ae71252 0x1b1c0dc81530ae2) (w 0x1614667832304be 0x98e1718cb5007a 0xa3c3c38a5b0715 0x35442ec8bf7123a))) (q (q (w 0x200440187ff0fde 0x6e413181991b8e 0x333c191825f0d8e 0xf465a82e302a6) (w 0x36c693425f8b0a 0x6740288d1c84c7 0x32d44908dc28647 0x26c00789de8c2b)) (q (w 0xa540bf868904f6 0xb8c0ce805108ce 0x198c48e87590b0a 0x1a3e36f89b312a2) (w 0x155c619855d1bf1 0xe2c1478e1d08a6 0x6dc59582c506d2 0x1d6434787a11c2e))))) (q (q (q (q (w 0x3424272891d0e4a 0x97c65a81530fc6 0x1f843f287d10f92 0x256404b468f807a) (w 0x1a3c6ef87c5022e 0x1f243e887cf0fca 0x1a3e01e8cb50fb2 0x13743e080511361)) (q (w 0x345c0ed8263025e 0x16041c5828f1b9a 0x1a5e0da84d704d6 0x340400e85370971) (w 0x2bc69680db025e 0x23544408421063a 0x54c70b85810716 0x2bc160431d836a))) (q (q (w 0x12e606d84710216 0x1d6401980350a79 0x157448e803b02ce 0x23a4210831d015e) (w 0xa3c25c812f09ba 0x1a5c70b85810716 0xc7626b81b502a6 0x23a46f889830f81)) (q (w 0x8416c810c8a7b 0x11c426983bd0582 0x1374051869781b6 0xc7426b8c9d0a7a) (w 0x54c65a825f0d1e 0x38fc08b89589033 0x2d2490c8811006 0x11c4267810b0952)))) (q (q (q (w 0x66449040b581b6 0x2d409784dd1006 0x1a3c18e88190372 0xc7612f84d7196a) (w 0x1a3e45b866110e5 0x1f843ef86610f41 0x22ca40cc7cf0fca 0x1a3e45887b30d1e)) (q (w 0x24864768ad31101 0x1fd445b846b10e5 0x248426e88b11166 0x1a5c3474921816a) (w 0x135c724881909ba 0x348c0f2468f82a6 0x2c7414982910f0e 0x13a430b8bf7123a))) (q (q (w 0x1f843ef87e30bb2 0x1f243e887cf0fca 0xe2a0f2ccb50fb2 0x31241b48697851e) (w 0x13740ed8a6f0842 0x385c25c812f1a9e 0x15c40a9826b09ae 0x7940dc89210372)) (q (w 0x135c18e81530d1e 0x79601e8cb504be 0x1f8412fc59f151d 0x1f7448e8759063b) (w 0xf465a87e30f42 0x1a3e06d83048973 0x28c40cc0db1515 0x2ccc1568e3f09ba)))))))) (q (q (q (q (q (q (w 0xaac12a89fe9243 0x1ec24acc5810716 0xc8c13e8c3b00b6 0x76c110802f1442) (w 0x73468b840116a6 0x1b1c0da8959039e 0x2544331856f0972 0x79465a86df1366)) (q (w 0x137429e46c784d6 0x172e65a8c9d0b96 0x260e3e082210645 0x4bc0e684dd0802) (w 0x1a3c2e581b512b2 0x1b7c33189b30d8e 0x32d4135856f12a2 0x1dd225cc1e50972))) (q (q (w 0x2cc431a84e51a72 0x1f842b7859f0c2e 0x24743ac87770f0e 0x1f443f287e30fba) (w 0xf465a87d90f92 0x66471f45cb83ca 0xaa462946c79006 0x345a3bac1cf039a)) (q (w 0xcc0b341f783ee 0xda405784010052 0xaa451984009363 0x385c4d881f70036) (w 0xcea4efc56f0372 0x30ec02d8dbf1552 0x28844d9866504f2 0x2d4c36f8221005e)))) (q (q (q (w 0xb5c1c5828f13fe 0x2ccc0fb82ad03a6 0x6e42b789df0eea 0x79465a826b0b96) (w 0x18b43f0433b8972 0x1f7c3ee82290ad6 0xcec01e87cf0fca 0x19843dd44b983ca)) (q (w 0x237443d88e111b6 0x1efc2ec8cb28b97 0xc8a330c7c30f7a 0xcfa191c25f1b92) (w 0x1984181819d00a2 0x24743ac828f0416 0x231c04b87fc867f 0x21ec4708833111a))) (q (q (w 0x236c23587fc812f 0x11ae46e887b11c2 0x2ad428d855b1a01 0x237447088db173a) (w 0xa3c48e87870eb2 0x1374347812e9067 0x22366278d008d1f 0x277e471878314c1)) (q (w 0x26cc4b281771645 0x239c72688830dbe 0x22344ef89150c2e 0xa3c15588330d1e) (w 0xda4057838b12a6 0x2ccc0fb82ad03a6 0x24743bb81b504d6 0x1ab2419cb070ed2))))) (q (q (q (q (w 0x236a191c5cb0646 0x172e46e88e11a66 0x1cf42cf86071229 0x181e48e87770f32) (w 0x348c16386cd062d 0x23ac72189df147a 0x12fc26083a90c0e 0x11c405b812f1aee)) (q (w 0x1c5c3c382e30602 0x3664583876912a2 0x172c160891d0eee 0xe2c1a689530d1e) (w 0x7f468b81db0416 0x24743c38833039e 0xf465a826b036a 0xb0625c81e50676))) (q (q (w 0x198c4d9874d0645 0x254436f8b070eb2 0xcec65a8615123a 0x22da191c2c103ca) (w 0x14cc05b80db160a 0x2b9c72583050a36 0xab436389211c0a 0xc1648e87771666)) (q (w 0xc140cc855d1c95 0x1da44ef859f0c06 0x247458387590eee 0xe2c363846b051e) (w 0x2ccc0fb82ad05ae 0xb0419181b90eea 0xcec65a826b0972 0xccc57e41e583ca)))) (q (q (q (w 0xfbc2038c49102a 0x345c53d860f03b6 0x274415589670ad2 0x295413589591b9a) (w 0x1c7462f8705133a 0x2074583876912a2 0x2034411881f17ee 0x1d040da838b051e)) (q (w 0x32d401e87c702a6 0x155437842c183ca 0x26c401d816702e2 0xb0470b8cb1015e) (w 0xa3c40f8bf7103a 0x32d40da87410716 0x2034411803d0f8e 0x1d3a160c15303ca))) (q (q (w 0xb043f3853306ae 0x7944068823196a 0x207c3478b308583 0x1f1c135882114aa) (w 0xb0440d8cb5007a 0x246c5bc41e583ca 0x185c1a086431a46 0x2c1c3b4891d0f0e)) (q (w 0x72c5bc8d048583 0x25b42ec82c085af 0x167c2d582d706a2 0x13a43bb87870c6a) (w 0x1f84572891d09ca 0x1f641838cb50c2e 0x91c3f187d10f92 0x1f9418f831b1656)))))) (w 0xf40f283210f9e 0x3cb 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979736741134342),(12,381132868086438622484051445136945460723729),(30,824245599536013337),(36,95),(46,193138595101796551330933891078),(60,3167086949730206889318536343312767618132377617),(61,673463562802440916150167601159),(75,69520097519254217817325599),(81,14362001470),(90,65289927187904618030137497),(94,516155),(95,4464580491881910616120),(99,2268352339660362682511913623595129562200166366323748913177),(112,10603716638),(138,123615100178952994481725446),(141,61479147827040502342054075154961858594),(148,163425615864568328805763137542),(149,222849156487367541195838472198),(151,1753174),(165,1612347497450889254),(166,8670996655768945770638),(167,37782289530698984778358806),(168,12765570287405265018909),(169,1040433780853498025),(174,1058449279075877039),(207,2028404386284037923464322595741730),(211,12215115830),(212,95663820357678),(214,716156463458951310),(229,14905419600110310195234),(242,837770146608824367),(244,10847144907794660253702),(245,119310837670039),(251,69520097645399546329940136),(265,36574286102333437243555865),(268,47524322924691855586246767918727815190),(277,19949416053143706691321862),(278,1342130966160048171),(279,1342130966965354539),(296,128104380170377),(300,783713754726244398),(301,120410886193306),(302,842269349196808334),(303,13577348635934461386769),(305,534855083523314635301201322128),(312,87971601817745),(323,129207784661199),(333,783713753920839726),(343,170157800717126471842226497721177003540511),(346,779210707002671252),(349,11289668611578937106450),(357,85770228736031),(361,127243722429311588778786836),(362,846779546699481258),(365,13825605713),(367,14832607381),(370,480499473734250616438069772547065448251421),(381,36574175471425635465281592),(394,8412562077158120759441),(398,111226783759736474691633169),(404,102816552321087),(406,1711485512319680572),(415,2609437666459817526815844092491201091725549599),(416,4612231005665520762940),(417,6936818044912748806298),(421,68915671624569631903293594),(430,12215107647),(435,8412557571359201697937),(439,1393961290351127594745136463586046358765961245),(440,125357010673832),(441,12550856885),(445,14757679017633627095070),(447,886435796118495857610942890014),(459,14794739153262386675778),(467,7822266265150013456532),(472,13355924648408021327914),(473,12027664488512367419398),(474,12027736546106405347334),(475,1657421977235554384),(476,120410483581073),(481,1035946125889749142),(483,69823878775441777262977166),(494,128107534688406),(497,1040455773166624936),(499,13060772240176380764199),(501,128104380104841),(506,1486237360290627659),(507,1486246156383649867),(508,1486246157188956235),(509,990912328907743437),(510,1058459725644046478),(512,129207784276138),(526,1657386792527462417),(528,98967590600824),(531,13023964328121953026096),(536,15906209933),(542,100949253964441708053258310),(546,1540281106246066198),(547,102816082641057),(555,13577366650333038239821),(567,14027440272),(568,968375087236792473),(569,963870386621243543),(571,1666395640378908759),(575,13960339627),(577,247615514129579597174357114886),(579,16617256719139228381888243724464676893),(580,12470404365078758055954),(582,1040455773099507878),(593,1414163272303042586),(597,8523422700980246069390),(598,2007257),(601,56826155070416369027842188),(610,8412692696942356586638),(624,4192710258614144095408718211193115768867061794),(625,12618117932005862875158),(627,981886983817895994),(629,569521333742904006832557506705),(633,14564376781),(634,14564376728),(635,819741997224173593),(636,504454841218089016),(638,1022416083339305128),(646,14832787611),(651,986403780672307293),(662,15052993575241854238749),(664,28413114347620815381717014),(667,1026942225773822109),(670,5756032735320727863328),(675,170161290326065379612489912858361114894361),(677,10551947470165694996494),(681,1040432681274695830),(691,309519165923766793322409361440),(694,194620672491619),(695,1884387),(696,1917155),(704,129205301215389),(705,2007252),(715,128108541436054),(722,2454431560583041301546289728946210),(723,13208413748962376736809),(727,13282160193960348811304),(728,13282196222757367775272),(730,309521584107542001946609549368),(731,15638003880),(733,69293514628534381390640472835958202450),(734,63145347823023719496319548222385512474),(741,14020579464784022126652),(743,1062978720112394410),(745,8670811986741263925402),(756,2271899778577775247328590166507564),(757,4103505916690493054526937070523963172245274690),(759,309521583996816494360246476862),(760,15906717868),(761,15906472108),(764,117654657196118),(770,6936696433977169445009),(783,12987016785231180177425),(787,112443752373287389384835154),(788,8523422700980582056135),(790,37783101309056862575353898),(798,3468267142023601274906),(805,28454928446),(806,1751936541212688390),(807,1035945575932575886),(808,1769950939722170374),(809,1787965338231652358),(810,14315123789751604543522),(811,1823994135250616326),(812,1842008533760098310),(813,15089887040847405711394),(814,229255959691314),(815,932333094467453073),(816,111229809129357253850562576),(817,3514655),(818,3547451),(819,1540281106246066246),(820,1058472370632253582),(821,3547409),(824,3449113),(825,3514649),(826,3547417),(827,205517995937372218446829543430),(828,101716369547318),(829,995409330659524750),(830,3547421),(831,3383583),(834,1040450275608486038),(835,1396148323769171990),(836,3468267126628559273998),(837,8412701705241055862938),(838,581901641863153700030205198486),(840,15089720410960399024158),(841,1058472918575866025),(842,113811198918822),(843,103366442352689),(846,3350823),(847,3186987),(850,4422075381112908574753671621107734),(851,1040455772025569454),(852,153521189446292954884379688974),(853,3468267134875634810894),(854,109416420589099138821775376),(855,1396148323836420134),(857,309521584107316793922929532953),(858,8117553784115428565140),(860,14499591248083033849922),(861,3383607),(862,986405979695833242),(863,13960339654),(864,842274297200484497),(866,3547447),(867,837755300651352095),(868,37783396483988588098715686),(871,3350841),(872,1418702610219368508),(873,3416379),(874,423371354281533466),(875,1062978719844098255),(877,247606446115881701997610811420),(879,28991799358),(880,124806986391724),(881,3187015),(882,10551929453568162258970),(883,14647165200672710262850),(884,247613398103517356855681761286),(885,14942313105852063088706),(886,94905289007684416478355482),(887,4169378540207890579470),(888,15839551643),(889,15052993570294320398402),(890,396364600662482975),(893,3187019),(896,2535581007247460636867287574519822),(898,3481935),(899,3514703),(901,3187027),(904,3383639),(906,28413151371729298604163094),(907,3514711),(908,3383643),(909,3416411),(910,3514715),(911,2515266406971510306941989988876316),(913,124829265653040831970082903),(916,1876085),(918,3023201),(919,225331384312137681361747558431),(921,100949254004974105169363023),(924,7600770183740147687454),(925,98967590600821),(926,3449191),(927,3652689537967054798854),(928,851272699154243614),(932,124806650757288),(933,1697916440328028202),(934,3416427),(936,3481963),(937,1058448728514674830),(938,517249969260297448407461202620828797698114),(939,94905288935628472513347613),(943,3481969),(944,96218677321870),(945,8412557571359201657000),(946,57128091413444193608278040),(947,14832845011),(948,3416435),(949,309521584107541994799046000702),(950,487304456093550977346198510397108112375842),(951,3468402260457984098321),(952,37783396389398149295505433),(954,6863017550670860615825),(957,113812742193233),(958,37783101309054662612598832),(961,8121131120),(962,36574286111353832382849049),(964,37783212016547850399236156),(965,129207784399023),(968,129206509232294),(969,129207784399020),(970,3383667),(971,103916399476766),(972,28186492990),(973,37783396384898398495891481),(974,14631510227),(975,8296213655892576266989453028089870),(988,810742502202146832),(1002,529885490234193407072264503328),(1031,68915708536079875419930769),(1036,69521167556555821081231513),(1046,12550660253),(1058,2535548816574497813501294384840738),(1070,106390084321064235808587793),(1091,4612194959272288952337),(1110,14351864157160289329175),(1143,1504246261309063238),(1144,299616552525281459020553928752),(1145,247606446115881703097323814946),(1146,125359158403281),(1147,113813011112078),(1148,118761685925959),(1149,91276186993368266130579473),(1150,3383655),(1151,126454038577241),(1152,8486186887577791701081),(1153,10201464921),(1154,111611168940174),(1155,3449209),(1156,3468397757407911215133),(1157,119311240405144),(1158,1026940026482163865),(1159,26599319789814406535397398),(1160,14351976762546283888646),(1161,36574286111354382004453408),(1162,13872496542763753201752),(1163,8486484160886587252763),(1164,280423744779636604863573878559338876100630),(1166,27716730942),(1167,3088695),(1169,4464634535077439062072),(1170,4612095889978104741919),(1171,1058460824954568874),(1172,423386748853665824),(1173,111613048217770),(1174,93696215411453015573782569),(1175,126453501706321),(1176,37782916756028488824365081),(1177,86871082934302),(1178,3481959),(1179,3948067154217207840806),(1180,4464634540575399854136),(1181,1058466873409683663),(1182,1040456873416392902),(1183,1026940026280878283),(1184,8412692695292820635790),(1185,6899906535768877908119),(1186,51513710277886982325783510540131491867),(1187,1026937277300465809),(1188,1589837196700614712),(1189,3547423),(1190,91277699689437103546294314),(1191,127008962789574),(1192,28723363902),(1193,8634112156676624679006),(1194,512535589267927181821313540118),(1195,8670739917045080899614),(1196,581900129562122493580952182928),(1197,12987016786332369494033),(1198,100615380688935),(1199,846820508149536202532567310382),(1200,1040456873416532166),(1201,8412701700842472407194),(1202,91277847263391892245962766),(1204,837748699420827695),(1205,968374535870169230),(1206,14020088512500382261301),(1207,13577348635934796931113),(1208,118211527385238),(1209,129758144102575),(1210,118209916428351),(1211,1044962121573064870),(1212,117570471193471488694116358),(1213,37782916756028488824389661),(1214,968361891486441614),(1215,1558330691610697802),(1216,932341340871843994),(1217,411108622873759479419390635369150399504415),(1218,4612208495364367941682),(1219,3514721),(1220,3449143),(1221,232760535631260920716745457686),(1222,968388282986971311),(1223,2892123),(1224,2580767),(1225,86322065391674),(1226,3121499),(1227,33853022344527157685223464),(1228,1040449725382910154),(1229,56220658967264800935460896),(1230,3481903),(1231,986405980031377562),(1232,12685099187),(1233,12987052815129657335881),(1234,2810167),(1235,10588710352276196474902),(1236,3449175),(1237,2810143),(1238,309521584107542001946609467440),(1239,2547999),(1241,3547439),(1242,96768768712849),(1243,11437260581316103290902),(1244,117659958714422),(1245,3394597274163891191830),(1246,13023824702788266934294),(1247,3416445),(1248,297135834677144667480610062360),(1249,113810192195738),(1250,113812004143263),(1251,125356406612143),(1252,819743103312715800),(1253,963869287847886934),(1254,14315123807345938333762),(1255,98967590600828),(1256,1067450430144184464),(1257,96218006151322),(1258,36574286102342783025283097),(1259,100063947694134),(1260,12617998514),(1261,423388947876921376),(1262,8412544056711290527897),(1263,13651644523385843408946),(1264,102816082550934),(1265,26599282932372098632523790),(1266,1062978718233223343),(1267,18136064257745605194104854),(1268,3948026603128125538351),(1269,102264782659642),(1270,67133518578305132504567109716080394274),(1271,103366642786331),(1272,13872496542763753201720),(1273,3383631),(1274,2892111),(1275,2842967),(1276,968388282987126926),(1277,2744607),(1278,7896026205551489368087),(1279,129207784317098),(1280,1044962120432017583),(1281,1040432130981970062),(1282,1035947767908458579),(1283,13208413754460270542886),(1284,711647909250457630),(1285,8412701699742960402574),(1286,1035927981598662798),(1287,1053929181136314398),(1288,119310770569368),(1289,14020088509751536091181),(1290,66196252509633430609363084),(1291,113812004274351),(1292,7896134252353080664079),(1293,104576695564619044209549341),(1294,117659421843502),(1296,15906513068),(1297,14295900304),(1298,118207567044679),(1299,111833755868137315900825716),(1300,3383659),(1301,36574175493943630917476369),(1302,101717040799896),(1303,1693422187489067064),(1304,3449203),(1305,792727553399988360),(1306,279807093823638639888784769041),(1307,120410617364623),(1308,716158662750707862),(1309,968361341596418201),(1310,1711436585998450748),(1311,8486484158686758821927),(1312,127008761110703),(1313,6862891418537829859359),(1314,227808473537925018619830550550),(1315,126458401571015),(1316,8080642289268698595479),(1317,87971601793169),(1318,87971601817742),(1319,2170465435547780508135207559380998),(1320,6862832853051513225232),(1321,1693419988129865753),(1322,10604159006),(1323,4464634540575668240434),(1324,91277847263391892178780174),(1326,119308287082633),(1327,703177750965524787600633831443),(1328,1666395640982986802),(1329,8670996659618042208458),(1330,120410617364555),(1331,927828394320977935),(1332,1666400589724663858),(1333,121510196510876),(1334,11437260581316170539030),(1336,100949106390486919353589774),(1337,13577312602188029493265),(1338,4169450606598625550368),(1339,100067236364351),(1340,28412671625756449282711574),(1341,129206173704365),(1342,87421510336535),(1343,13208332681418425950255),(1344,1040455773166624934),(1345,1711436585663037469),(1346,15772434587),(1347,1058466322848465038),(1348,15772434575),(1350,12617969311018801094687),(1352,10671595662),(1353,64987400652649227045126286),(1354,96216797241383),(1355,1657386792259026961),(1356,62871706577752443885592712),(1357,10551947470165694996502),(1358,1666385743700254775),(1359,11476926623),(1360,94904624722236330264117295),(1361,6826015962937036996744),(1362,120407261962382),(1363,129204361674911),(1365,837756402579406875),(1366,12987070829527897997341),(1367,106393072887286448725352480),(1368,113257818792014),(1369,14020088508102268911676),(1370,13577366650333239574576),(1371,7674746342010023714956),(1372,1040449725315760270),(1373,13960339611),(1374,96768768606367),(1375,1026942225639637192),(1376,936862535503962271),(1377,120410617782426),(1378,232759023588511171590498803726),(1379,129204361674894),(1380,1914089222441615402),(1381,932356186829086879),(1382,102815948423322),(1383,1504264403250921486),(1384,931000429677140348618702913624),(1386,12987016786332369551377),(1387,113810192195734),(1388,1657386792527913033),(1389,1058466322915647686),(1390,6715398548333900587023),(1391,126452159619177),(1392,13872987450514621472784),(1393,15235342503),(1394,4612231005665252327480),(1395,423388948413792288),(1396,3468402267056396288026),(1397,3948017612972844769342),(1398,562999986703908926),(1399,127007620407462),(1400,14765744338),(1401,27506014208585616442236954),(1402,127006881423399),(1403,13356005721448725102666),(1404,1040455773166624918),(1405,120406858768467),(1406,1558314196654440474),(1407,36574286156393677350109216),(1408,86441664356061815668711446),(1409,1040449725517127830),(1411,27918057534),(1412,510085704193895949347737550880),(1413,32039412254177977467813894),(1414,968387730009694353),(1415,986376289995956366),(1416,3246987288378746650656),(1417,215420307252143256309569151002),(1418,1657386792527921231),(1419,12987052815128784871456),(1420,4612109405175033364509),(1421,562999987106463776),(1422,4612208495364099768382),(1423,1855551773738893372),(1424,102815075917974),(1425,3468267141473241481242),(1426,247614002861602096447494873094),(1427,3468267139824309649430),(1428,3468267126628559306774),(1429,810742502202212376),(1430,15975159621249294188566),(1431,4612208487667316801596),(1432,36574286196931022201487422),(1433,8486331036855090659496),(1434,1053941280395296874),(1435,69823878640316744065187990),(1436,13208413754460270772294),(1437,27808540869951695685419030),(1438,37783212016548400826384464),(1439,37783101309059611354423338),(1441,102816283861146),(1442,693273019548548698589418889223),(1443,32342123337931752686624782),(1444,232760535631337505000222089233),(1445,120410617757883),(1446,93694961032856553415655455),(1447,1058466323519676623),(1448,102266258841655),(1449,15839617250),(1450,423371354281492506),(1451,3948067154217476276266),(1452,1040450275608510671),(1453,1612380482799722594),(1454,10738720918),(1455,86441110967250403264249873),(1456,4665417253729537886189854023942206),(1457,837768498281513018),(1458,1058470171944542412),(1459,8523413693780991590574),(1460,118761685827607),(1461,101167352037427),(1462,86866855059486),(1463,6863017558368784343209),(1464,990912328102273183),(1465,1058466873409667279),(1466,4169432585602442068000),(1467,95665632747566),(1468,2535581007851665260734022372622370),(1469,37783101309060161110409278),(1470,13577366650333239771216),(1471,252563344724350999822212415494),(1472,118761684885527),(1473,12765709898993713274909),(1474,14462706768234112671750),(1475,8486430115490425069607),(1476,6775131975356348764950071230414920),(1477,127558852821031),(1478,129206576603281),(1479,508957341333971006),(1480,931039717331005828323848421448),(1481,972895731106177177),(1482,1715923141249400864),(1483,123617129618052973334986786),(1484,113652604392412726822567977),(1485,129207382007962),(1486,14020088512500718198876),(1487,123615100291544634567647238),(1488,6420192083717357158428),(1489,118761684885575),(1490,981903480452710598),(1491,203424885801010),(1492,102266259095598),(1493,1044962121573015718),(1494,12322848430735546228806),(1495,67963555842068352477073370509482319890),(1496,990912328102043805),(1497,120960977158287),(1498,981870484633411611),(1499,940945655644502052921225642029),(1500,120960977182795),(1501,113643639274789055085912152),(1502,10551929453568162258958),(1503,981886985562701887),(1504,222108463186019),(1505,120960977551517),(1506,1026924630433398941),(1507,129207382007965),(1508,108206830817305543899406434),(1509,1630361895557636173),(1510,1035947768244101210),(1511,534855084556336815274632355976),(1513,102266795712559),(1514,127008761258150),(1515,232749654376493142173167067150),(1516,102816552403098),(1517,1035927981665935528),(1518,129205234262173),(1519,391857152744218649),(1520,129205167038618),(1521,1657393389933232205),(1522,1040451375187288265),(1523,2535600817311215543840439949131810),(1524,120960977158219),(1525,13652184952591946137682),(1526,106391412666798571898257438),(1527,96768767647783),(1528,34155991750267352478122001),(1529,37782916783059432370339869),(1530,87971601793039),(1532,36573400654127491885252633),(1533,963870386016215063),(1534,8633913996085943459883),(1535,846779546498138282),(1536,32040223946947669793529928),(1537,247605539200129040543652315170),(1538,522471439153643582),(1539,127006881423459),(1540,574473698252265859756737241224),(1541,118761685925911),(1542,87971601760283),(1543,11812593830),(1544,13577366650333239771215),(1545,53199119357155448965939336),(1546,85772108693537),(1547,1058470171944599759),(1548,1044962122311327951),(1549,932333094467485841),(1550,8670987642520161861678),(1551,1612398075187101799),(1552,129206509420689),(1553,2535600816102142132265419658395682),(1554,114363102478481),(1555,711654509138894875),(1556,127008023118031),(1557,1026942225639629000),(1558,34156139324219942154534929),(1559,8412701696994047139994),(1560,1666400588180938805),(1562,6937391252185562137352696987500616),(1564,28413151371721600143843357),(1565,129206576603278),(1566,56826228947475102713512088),(1567,6862891406993494630427),(1568,1035926881885814886),(1569,96768768688283),(1570,37783211903933668177215517),(1571,896335087443214807461178212459),(1572,3468267135425726201894),(1573,102816149790865),(1574,104575551798932480008347677),(1576,4169387547406004125713),(1578,1058448728716075162),(1579,14020088496554242416693),(1580,3394610785512998567962),(1581,1711471770639212636),(1582,11419330890556437215577434880364335338065567678493),(1584,100061799997494),(1585,14020088505352482938909),(1586,1585329197416046624),(1587,122407096840658888262115334),(1588,102816485294234),(1589,819754099772031030),(1590,986391685037899933),(1591,3357703783264471457818),(1592,102816552444058),(1593,1693422187489067096),(1594,113813011087535),(1595,1035927981598785678),(1596,1058472368484507790),(1597,12214255646),(1598,100059182276625),(1599,1044962122311000233),(1600,103365905481785),(1601,28413151371729298268962848),(1602,102266796490815),(1603,62871485144761566481203340),(1604,851280396406726710),(1605,7708187196958688130282974318657616),(1606,1040428282691272873),(1607,6715425585332479049791),(1608,113259362353233),(1609,94909310897861870102708271),(1610,117657945710681),(1611,386273563500024832155269201951),(1612,788217906391629969),(1613,10469744731),(1614,86871888756769),(1615,111227005084638763425333278),(1616,846779546699481242),(1618,13651113082135461191735),(1619,103366643802266),(1620,14905496164052754554914),(1621,125908511481958),(1622,12416393279),(1623,846779546095444138),(1624,810742502202261534),(1625,13577348635934797389872),(1626,10603716655),(1627,6125867125761139547940346212507662),(1628,1670904189352116284),(1629,37783396497494438440304690),(1630,27716730939),(1631,7969961829223346978968),(1632,102260017848378),(1633,56826413437437686773571754),(1634,837755302798901281),(1635,85772108242972),(1636,2476797177598539945268245591536578039607176834707651575832),(1637,927841589534507071),(1638,6863008549519725232191),(1639,460559637558865995955507216408),(1641,3122240455364105195389350213347628507411390471),(1642,1693422187488665625),(1643,981903480452710550),(1644,14631010397),(1645,79172958330896),(1646,6774896791232620848010111700557838),(1647,103366643679391),(1648,6936696433977169379421),(1649,100066228953135),(1650,7600878270131204579382),(1651,1035927977034801206),(1652,3357703786013250527258),(1653,102816552272015),(1654,8043492043707663343646),(1655,819750799357239312),(1656,4746623632637560920538088665899040),(1657,96218006151325),(1658,104576031423286146071388186),(1659,8633787863964255625246),(1660,990912328639144093),(1661,13355929156955920621615),(1662,119857371389982),(1665,62871559107391442671247502),(1667,129204428857486),(1668,14362542169),(1669,837769597994262591),(1670,1053910488633172043),(1672,1670892643272114214),(1673,1053925882802675799),(1674,968376736504078478),(1677,86871619870750),(1679,12282224793),(1680,102815008735374),(1681,14942425704639981224002),(1682,115459191160925),(1683,534855083523247076908274466960),(1684,113261912137782),(1685,819754100107386934),(1686,65288783476248604570755208),(1687,7600878300365559554063),(1688,927827294809628700),(1689,14020088512500718198844),(1690,129207784308911),(1691,96768767614991),(1693,537328847096122237376208683148),(1694,1925349),(1695,1022418832521027755),(1696,1035941172315086919),(1698,129204495949967),(1700,1035945575932321934),(1701,851282596503937190),(1702,11812593819),(1703,127008760987814),(1704,85770028097564),(1705,15053106169082238533698),(1706,101166882226237),(1707,247605237042488134778759692312),(1708,111612242813070),(1709,129207784661162),(1710,6126025544605040431963892701560870),(1711,3383358),(1712,127005875372207),(1713,1396207697665654839),(1714,10847144907794660253719),(1715,37783396371374405272731677),(1716,14630715485),(1717,1914089222441812010),(1718,113811266068650),(1720,12986931216839870775313),(1721,579425459220784851836840951846),(1722,12618523254323059023903),(1723,1540282755446235158),(1724,936862535503691847),(1725,871580517860784155502362091552),(1726,113811198918825),(1727,1711436585662898236),(1728,108202661326189092844003375),(1729,12765709898994048819229),(1730,20771641885506027637153819976041472017),(1731,28412671625748202878320657),(1732,106393515834328600525127712),(1733,6715326495140123959319),(1735,708130115142863273691581767702),(1737,31133308122215975332732942),(1738,4169450606598893985824),(1739,119856431865872),(1740,206716307021912),(1741,8486349053451213553766),(1742,8043744286519219970071),(1743,16617195854582279560451134474103775238),(1744,3468397755758845100058),(1745,6715024718779040317472),(1746,6863008500583537827867),(1748,65288783485260751829147798),(1750,1053955570891857998),(1751,13651032017342168522807),(1752,128657491050589),(1753,7018496128474099116123375454617626),(1755,1026919682966642856),(1756,837755296490463263),(1757,13208350699117684908079),(1758,13872987473606244515896),(1759,7600896314764337471503),(1762,837748699420696607),(1763,86871888592929),(1764,1053944574902657067),(1765,86446239720618523787264014),(1767,927820693310414895),(1768,819750799961473087),(1769,10551960980964509982742),(1770,125903745327135),(1771,7895855029178331422735),(1773,37782289530698984711176209),(1774,6641625096038660710431),(1775,85772107784223),(1776,86871888822305),(1777,98967590600816),(1778,113259898937422),(1779,4169387547407145222176),(1780,981886981401468955),(1781,981883686357368922),(1782,106393072869272050215911456),(1783,10201563225),(1784,10469965917),(1785,113260167405646),(1786,8154384211972057055372),(1787,10469900381),(1788,12987435652983955357728),(1789,86871619411985),(1790,86871620321313),(1791,8043708236831480209423),(1792,747781677786245809525953519654),(1793,128656685768782),(1795,62265435778902126678753313),(1796,981868291314917409),(1797,85772108431393),(1798,874051559948482032912495738943),(1799,14020579451587936239676),(1801,7674566196924947480712),(1802,846777896626552977),(1803,101166680875153),(1804,1022419382344016041),(1806,61147023406922231373257586619848196130),(1808,981888633891168346),(1810,54408008319276089298370616),(1813,981886981669904411),(1814,708157923277918347322682761238),(1815,106393515555073534099456025),(1818,47524322875161557932398246693529968662),(1820,125357010518173),(1821,990912328639266973),(1825,4464616520678929580088),(1826,106393072887269406295130144),(1829,113647513248677118723424284),(1832,114363102445713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2514915 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb065808a9b0fed 0x1f8a16bc25f1041 0x37dc5734305807a 0xc8e48e87251c8a) (w 0x233c40084871181 0x2c7219dc891106e 0xd9c4c1446b8bb2 0x4cc4ec838b0692)) (q (w 0x23541908365036a 0x114c1dc88a48973 0x14f44ed8c651186 0x26cc25c8df1192e) (w 0x254436f87250cc6 0x79465a88e9123a 0xc543604305860a 0x235440187c106ca))) (q (q (w 0x13ac36043158642 0x67418a87e28773 0x79401e83050332 0x148467c87d6860b) (w 0x184423584750a36 0x27645ee82ad0fbe 0xd9430b8b070ed2 0xf43f081e5196a)) (q (w 0x37e42038998862b 0x1c942298d090fbe 0x276c573846b0fae 0x14cc30b8487123a) (w 0x32d43f083150f8a 0x1f443e487d9060a 0x1e8218ac03d0fca 0x24743ac825f0772)))) (q (q (q (w 0x1f6c0f28cb504d6 0xee601e87e10fba 0x175c3ef86d71bf1 0x2c7423587d70e4a) (w 0x15bc30b8487123a 0x1f841dc87c50a66 0x1f641828cb5062a 0xf43f287d10f92)) (q (w 0x12e64c98346890f 0x11ac6a7852105f2 0xcac5ee87df0ae2 0x185c49c45558fc2) (w 0xc543ee859f0c0f 0x32d424383070fc2 0xc5601e87e5060a 0x1552243c365101d))) (q (q (w 0x1f6c30b8487063e 0x65c0ce87a10fca 0x181a2aacddf06ca 0x1f742cf83b9060e) (w 0xc546ef87e10aaa 0x79401e8cb50fca 0x4cc5664315860a 0x33822aac2370773)) (q (w 0x2cd423581330076 0xaac4e7873b1bc6 0x7c410b85948c0f 0x181c12a83b88c2b) (w 0x9ac1b983650716 0xe2c5ee85710c2a 0xee61908365036a 0x13740dc868d0f65))))) (q (q (q (q (w 0x2b9c1c580b708ce 0x9941308b2913b6 0x174466c833b0e92 0x44c01a813f0baa) (w 0xee41b982430ba6 0x79418283150642 0x14cc3fd433b996a 0x2cd423581d90ba7)) (q (w 0x181e4e7873b1bc6 0x299c26e8af90f65 0xa9c04846159af6 0x276c30a84530372) (w 0x4fc0bf8cd900a2 0xbf40898027005a 0xd8c11b89d9159a 0x353c39286630c0e))) (q (q (w 0xdcc2b8891d12a2 0xc1418a83b90676 0x246219dccb503ca 0x36c09784dd12aa) (w 0x7340e88b37016e 0xc140f28cb50676 0x2e7219dc3150642 0x378c59a81d90ba6)) (q (w 0x19843dd45d3939e 0x44c0bf80510c2b 0x2abc3ea88968d1f 0x76236bc91d0e4a) (w 0x119c6fb474f8ff6 0x1ddc573892915c2 0x221c45b47d5923a 0x13743d988b30fea)))) (q (q (q (w 0x8e4155480f8faa 0x6d41c5423993fe 0x2064407483386ca 0xc8411c88331033) (w 0x7343c948878ade 0x221e2b788870f27 0x75412a868f0695 0xc84419828f0556)) (q (w 0x1d64190881904d6 0x221c4a88663123a 0x79418283150676 0x2ad21a5c26b196a) (w 0x366c46e868f925e 0x20cc147833f11c2 0x24743ac832106ca 0x794182833b110e))) (q (q (w 0xc541a5826b196a 0x2f3c254810c867f 0x135c18184cf041e 0xcfc40787d501b6) (w 0xc5419d83210696 0x2f72086ccb5060a 0x2d42fc433f86ca 0x232430784d709ba)) (q (w 0xa9c1b3873b15a2 0xaf415681b90642 0xd8c19e84008697 0xc8419f834b0716) (w 0x232219ec1b90ade 0xd9c39d8b3514c2 0xaf415686c11c2e 0xd2c1b1838a867f)))))) (q (q (q (q (q (w 0xaf419e833f0ba6 0xcf60dc83211666 0x24a403184530125 0x2d4051433f8646) (w 0x20cc19f84d709ba 0x6e419e82a90036 0x1ddc3c38769021a 0xc54190891d160e)) (q (w 0xcec1358cb503ca 0xd8c70a40a3860a 0x19843c98238821b 0x1d641dc856f0f76) (w 0x3274419828f123a 0x28c0ce8321196a 0x9ac0f28305062a 0x167426e86328473))) (q (q (w 0x6c06d821f025e 0x76459b81f10552 0x354448e83730eee 0x66465a83b90ff6) (w 0x65c11c810d060a 0x79418a83210146 0x1b043ac83b68677 0x1fec2ae891d0b3e)) (q (w 0x1d8c5b08de31192 0x43465a8b33057a 0xcf613581e5032e 0x3544400834d0f11) (w 0x20cc1c587ff1b8e 0x15bc19e82a90f26 0x65c0cc82390676 0xc1418a83210146)))) (q (q (q (w 0x23a2051c1e5196a 0xd2211cc7c1083a 0x175c5a982430de2 0x1df43ac881d0c02) (w 0x207c5048467123a 0x208c65a87a50f2e 0x32c2182c0a303ca 0x1e5c1c582a906e6)) (q (w 0xc1419081b9021a 0xf40f280a30f8e 0x33646848ae6807b 0x1024036844c8147) (w 0x32442998d30821b 0xc16573892903cb 0x37b46f78533198d 0x24743928c15060a))) (q (q (w 0xc562ec8a2a860b 0xcee3d184671001 0xb6a19ecab31181 0x22c219fc453089e) (w 0x4b44e1434b9a26 0x1f0c62888ea86e7 0x220414a8314876f 0x1f3c3d6887d10fe)) (q (w 0x13b412f87a0862b 0x22044f58d848773 0x2f443788771052 0x24a4299833a883b) (w 0xedc60a85d395ce 0x2a7c20045f9982a 0x1bc60d58959039a 0x6423c4c12d031d))))) (q (q (q (q (w 0xe2c09682ab1a8a 0x33c2155c1ab0b02 0x2b9c22982db021a 0x1e222c0c03d1252) (w 0x16041db478981ba 0x4b45fa827c8b03 0x1e4e3d687bd0452 0x342466781a50b01)) (q (w 0x1e24325899d0f26 0xaac2b88d4f03b6 0x161413582e30356 0xeda0a9c153007a) (w 0x175c5f945818ba6 0x16441df8b5305b6 0x342406e830309a6 0x135c6f78cc713d6))) (q (q (w 0x54c60a803d0b02 0x37457c83048b23 0x16442b885f91a12 0xb6a0a9c03d02a6) (w 0x15946bd8453021a 0xc74667410d807a 0x1ab43dd4305834a 0x254c684810d060a)) (q (w 0xb8c0d586f10f12 0x1d443af856f007a 0x54c48e87250c96 0xee4481410d84d6) (w 0x30543ea853d11fe 0x54c325875f021a 0x1bc470c82aa821b 0x21fc18a841d0fde)))) (q (q (q (w 0x43405e88830f5a 0x2a92086c03d04d6 0x17c482415380be 0x9c60d882708557) (w 0x200a182c03d021a 0x2b9c0d088050682 0xc5666c8d09199e 0x28842f98399156d)) (q (w 0x200c5ce87fe863b 0x382c0d089bf100a 0xc742e880a3160e 0xc541a6838b054e) (w 0x336468481b1199e 0x1fbc5fc88748147 0x2f43e78881062b 0x44c01980270146))) (q (q (w 0x54c155819119b2 0x28e0d8812f00be 0xc7602f80dd0325 0x1f3a1dcce0715cd) (w 0x254c1dc80bd062a 0x74c08980330802 0x7dc0c88cd90c9e 0x17c0a982ab0ade)) (q (w 0x4bc68480a30b0a 0x1dd413582e3063a 0x43401e81b1060a 0x2202051c03d1a3e) (w 0xf94011410d9336 0x1aca011c08b0122 0x220c44087ef0c2e 0x28a0fbc0bd0f9e))))))) (q (q (q (q (q (q (w 0x3745ae4305870e 0x2d8c05e8e24862b 0x64401284b306d6 0x7dc2c043b9825a) (w 0xc5468483b9182a 0xc8418d8307007a 0xc1618280a3063e 0x7de05e8cc503ed)) (q (w 0x6c41dc831d1a11 0x8c1538e248773 0x342402f8191004e 0xc141dc81f70362) (w 0xc8401e831b063e 0x6c418e80a3060e 0x1eca051c03d060a 0xc166ff87151432))) (q (q (w 0x375a18ec06d0329 0x27cc388843f097e 0x11d42b283ef0e4a 0x34946f981e50a2a) (w 0x31c44c43b98a36 0xeac45087d31056 0x2cec2608d77140a 0x22a45a38896818f)) (q (w 0x31c3d987f51162 0x1e5438c8711060a 0x942063c5610e4a 0x99c2184251843a) (w 0xc160de8ca884cf 0x362a150c2a11369 0x2f419b441d85c6 0xce605e8338866f)))) (q (q (q (w 0xdea19ac0bd0669 0x2f4348437b817a 0x14f605e87568863 0x271a2c8c0bd12c9) (w 0x153453845d39192 0x10f62a4843c8a9b 0x374a0a8c53f02a1 0x150c58b45f98a8a)) (q (w 0x1ab629f885c8d23 0x300a1ecc3d91a05 0x6fc47946f1837e 0x1ace0d086b28eaf) (w 0x2b122f4c5790bd1 0x7040cf454f8a9e 0x1dd61bb8b12833f 0x2c8a3c4c3751b25))) (q (q (w 0x15144c54793817a 0x206605e8cb68a8b 0x18f22a8c55114f1 0x15046b8463d817a) (w 0x1c5629f87148a83 0x2f6a354c3750d51 0xde44a2485d839a 0x223645c8e0c910f)) (q (w 0x2c3a44bc1af12f9 0x19246e848f38356 0x241605e8a6c8c93 0x268a48cc3751259) (w 0xddc5a645438a86 0x15262a48cf49237 0x2cba490c0bd1541 0xde42a8453f8a7e))))) (q (q (q (q (w 0x24b622e843e8aa3 0x24e62b281e50ac1 0x2a0a4a2c0310d79 0x273c39d874f0bb2) (w 0x1ef24a9cb351bc6 0x9cc3e187bf0ace 0xd34707843f00aa 0x1af41f780370692)) (q (w 0x28c36b82db0772 0x1c9c4df872513e6 0x6c40d78d091272 0xf405b81970356) (w 0xe8c4de8d7a80ab 0xbf4246859b133e 0x652139c571016e 0x90c1398195805e))) (q (q (w 0x4bc1c183470692 0x6bc68481b1032e 0x2372139c03d0146 0x2b821dcc8e913be) (w 0x267c02a456788ce 0x33646a480c680ab 0x62402a80b705c6 0xd2412185810656)) (q (w 0x65c0d581b10706 0x28c13981af1a12 0xe0c1a48195007a 0x223202ac0a3007a) (w 0x34242c0856118b2 0x6bc0d88197025e 0x15409e8cd90226 0x15601e81ab0146)))) (q (q (q (w 0x31e60a80d71641 0x22320c4c1391495 0x1b5c1a6832d0e2a 0x1c9c0368cdf137e) (w 0x2dc06b8d090ac2 0x4e466c8191031e 0x656051803d00aa 0x642139c36519bd)) (q (w 0x652196c13d128a 0x1541968273018e 0xf40c4803d0146 0xd2202ac0550146) (w 0x31e4b5802f0706 0x31e06381871a29 0x2c8402a80a3007a 0xf402a80dd0146))) (q (q (w 0x1562cf8bf0807b 0x28e58480bd16c5 0x6263d681a50f9d 0x1ed4461825f1181) (w 0x1da42dd4195917a 0x161c30642738e36 0x1e5448386670c66 0x12043c3878d0e22)) (q (w 0x161e2ee81ca8b03 0x2c022ddc7391035 0xa543de47398186 0x1c8a3c6c2291b92) (w 0xc4288472388a6 0x2fc5728ade8a23 0xd8c1b08420911b 0x25161b28c6c9273)))))) (q (q (q (q (q (w 0x26124acc2650801 0x17642b581db16d6 0x1602364c6c90c2e 0x1cec6f5895309ba) (w 0xaf414f85d31396 0x150423384268b03 0x23b447488e50f82 0x26b44644427916a)) (q (w 0x1d8c39488d911a2 0x223472145d3855a 0x1d8c2e988cc911b 0x23660f98d4e8ba7) (w 0x21fc43d80550f59 0x159c4604055817a 0xedc49487770a42 0x21ca1dbc91d15ce))) (q (q (w 0x2f402a895389ba 0x24a40da8c9480ab 0x1b5e0cb82db0dae 0x1d2a4b2c23d0689) (w 0x172a3a5c5d90ad6 0x239a4b3c8e106ae 0x36143f7496b8c2e 0x21dc43788290f5a)) (q (w 0x260e05e888310fe 0x14cc26e8c450ed5 0x272c39d89cf1bc6 0xd941b083630e9e) (w 0x13746b3476b869a 0x1dac43988830fde 0x10023b5c34d017a 0x1f92439c363047e)))) (q (q (q (w 0x392c58c88230e72 0x24744a887770cc6 0x262e6b988b48e73 0x109a4c9c055101d) (w 0x264e64e89931be2 0x2c6449781b70ff9 0x2c643f7492f9252 0x24bc470499b9106)) (q (w 0x137445b492f832e 0x267e1b48de2916f 0x23f44d1cb5b05fd 0x1d5a4d6c759055a) (w 0x190c31a8201059a 0x26fc483858b0b82 0x1d6c3ae88fd1452 0x15ac30b85ff0eb2))) (q (q (w 0x2134427859f0bb2 0x2144424885310aa 0x237414a87ba8eb7 0x185c2b589848ebb) (w 0x11d45a549858bb2 0x185c50d8611117a 0x1e544c2889f0ffa 0x261669987870e32)) (q (w 0xdfe40f837f1035 0x1cec31a859f1881 0xe8c5b449b19bc6 0x23c44d68cb2936b) (w 0x185c2b5859f0bb2 0x220c43f887d10f6 0x23fc49748f1817a 0x21ec4b387fc935b))))) (q (q (q (q (w 0x1be637c83b292cf 0x1345cf858b079a 0x21fc2b589371b0e 0x224447188dd0f7e) (w 0x2ca434487990e7a 0x21f4364887a809b 0x1ffa364c0bd10fe 0x21f459a8b0106d6)) (q (w 0xf243108b24937b 0x2dec32184190872 0x270e00685d91566 0x26f458083690ffd) (w 0x1a242ba89c310fa 0x7b41bf858b0b1a 0xbfc05b80dd03b6 0x12d42cf89a10602))) (q (q (w 0x24743c386df1296 0xd3436487990e7a 0x125c0ed876c86ff 0xab41598c0505fe) (w 0x190c2ef85e10ad6 0x238c1dc887f0682 0xdfc41b88910f06 0x1e1c3b4873d0b96)) (q (w 0x1b2448e8b070f32 0x26844d145cb869a 0x15ac05e87990e7a 0x239c4708adf1106) (w 0x7fc37845df91d6 0x1d7c2c585c11966 0x1dfc16488fd1452 0x91c6de8a570eee)))) (q (q (q (w 0x167c2ec856b0b6a 0x21f443d8b630c2e 0x2f4441887f10ee 0x1b262338d968b6b) (w 0x1db627684670f41 0x167c276846715fd 0x21ec3e787ad0c2e 0x268e0e78b6e8eff)) (q (w 0x3064540821107c5 0xd5c08b83368423 0x26f65f283a087c7 0x20424e1c2a31ac1) (w 0x1dbe07087a50ede 0x1c945ba89f319b9 0x1a966c482db0d4a 0x2f416d8125121d))) (q (q (w 0x1a9443f89031182 0xf442a46a58ede 0x268e18f89a28edf 0x208440d80e11661) (w 0x1544404a19903e 0x88419a4055817a 0x13742104a1f869a 0x19642964a2b9396)) (q (w 0x17e42a080d3019a 0x200c41087c109b6 0x20e444988d31102 0x13744594839916a) (w 0x254c44048b391d2 0x76c688861292a7 0x133c18182ad08ea 0x167c06d832108e2)))))))) (q (q (q (q (q (q (q (w 0x21ec43e87cf0ad6 0x134c60f87de94af 0x2f2252dc0dd035e 0x1f7c580856b016e) (w 0x29b626b8cc70f8e 0xc0c1d181db140d 0x29be06d832109a6 0x2f2c05b8d871649)) (q (w 0xe8c00989db09a6 0x16242c5876d0f42 0x1f64536856b036e 0x296c53787c70fbe) (w 0x65c26b84b50b3e 0x198c27484e509da 0x1cf4583874d12a2 0x163a3b6c0bd0f32))) (q (q (w 0x11d41d1861312ba 0x15224aec4cf09a6 0x47c2918c65131e 0x2bfc2998ba0931f) (w 0x151a52dc197167a 0x6e43f587cb0a66 0x296c23387a9036e 0x213c2cf86170bb2)) (q (w 0x2094420884d10a2 0xf442981a91092 0x17322a3c1970ede 0x214452d85d70486) (w 0x114c22d8c1c94db 0x21442cf861714da 0x151c01e8853109a 0x1faa2a3c76f0ade)))) (q (q (q (w 0x6ac12c829b18ba 0x21044128849032e 0xe8c5ef4a6d90a2 0x16740da85930f96) (w 0x119c6c28aff0fd6 0x209442481a9032e 0xdba537c6171082 0xab425c436f8a66)) (q (w 0x1c443ca860f09c6 0x29bc06187250ad2 0x6d43d487cb15aa 0x20241b787eb036e) (w 0x2104428861714da 0x214c0d48849104a 0x1dbc097803d143a 0x151c1c181970656))) (q (q (w 0x2a0c0da87ea94db 0x1c0c27689bf0f96 0x164c1d1844113c6 0x210c52d80530b3a) (w 0x15c442782110bb2 0x214c30b81a9032e 0x1a32381c85108ce 0x6ea0f8c30303e2)) (q (w 0x1c0c0f880db17ba 0x20241c383830f52 0x1f2c276836e8377 0x6ec0db81b90fd6) (w 0x20944208851018e 0xf442981a91092 0x65c3b7854714da 0x257c3918846818f))))) (q (q (q (q (w 0x1c4412c832d0abe 0x7c60ce8ad48377 0x1d5a1b7c19906dd 0x162c2e082c903fe) (w 0x17642b586430c1e 0x167c424875b109e 0x1ddc3ca8a2911fa 0x213448a8779137e)) (q (w 0x7fe42888530c2e 0x14844218b73108d 0x1584229845b0a36 0x13ac41942c995fe) (w 0xb240cd87cb0642 0x1ea41b787eb03fe 0x261c0dd880903e2 0x167c48a87770f02))) (q (q (w 0x4bc063832b109a 0x20944258849143a 0x185c0d488511082 0x6ee3b7803d10a6) (w 0x12043ca827317d5 0x211c39b87250e4e 0xa6c19684310abe 0x1dbc171817304b2)) (q (w 0x16140d48851025e 0x30b4183869683ff 0x9660ce84671226 0xbe438884e30971) (w 0x1f2c6a787770186 0xc1c190831f0c6e 0x176412c87a9090e 0x212c1958571109e)))) (q (q (q (w 0xdbc3f583650c2e 0x2124412884110a2 0xd945ee88530352 0x7fc404836f0fd6) (w 0x210442886170376 0x214c0d48849104a 0x1dbc097803d143a 0xd9c69340c3818e)) (q (w 0x2d423888331b52 0x13b43e580db0642 0x2f7442740b589ae 0x121c3d482590bb2) (w 0x202430b88511096 0x211a0ddc365062a 0x1e5428d8521144e 0x1f2c3bb819b0426))) (q (q (w 0x6ec18383210c6e 0x21241b787eb06ca 0x185c4288841104a 0x6a418a88090ede) (w 0xf4429884b016a 0x2ea205ac0c70186 0x286201ec0b5007a 0x2d64108a5509ba)) (q (w 0x274a061c23d088d 0xf4061803d0272 0x1d8c2e988d4818f 0x7fe4ff838a8377) (w 0x329a109c873047e 0x16042134259827e 0xa8c12c8cd912ca 0x96664e838b051e)))))) (q (q (q (q (q (w 0x8f46078c431285 0x31c12c838104e7 0xf42b780c30426 0xa6e1528c4a84b3) (w 0x108212cc03d04b2 0xaf4147829f0ba6 0x20c4445836e8593 0x28ac4e786070ae6)) (q (w 0xdc449c8de30e9e 0xaf4164838b06c6 0x964181830103da 0x15bc0618213016a) (w 0x31e09780c7007a 0x96617f827f0689 0xa3c14f82a30376 0x84c06383650716))) (q (q (w 0x31e01e80c30ade 0x31044e7874b1361 0x8c42108de3166a 0xdf40ae8cc30442) (w 0xc1c18d8385063e 0x31e01e80c70593 0xa8c12c82130375 0x15bc1478389053e)) (q (w 0xab44c241bb8716 0x24e46f18b35139e 0xa240f683010062 0x8f450b8c0f04e6) (w 0xd941b083630f2e 0xc540dd834d0702 0x31c2b780c30426 0x30e01e82c9007a)))) (q (q (q (w 0xbfc6b082bd138d 0x8c466140c783e6 0x31c1c2837d0dc2 0xf40618a410afa) (w 0x305402a87d48187 0x1564c980d71a12 0x31e05e88f11101 0x35e26e81f10c29)) (q (w 0x23b447285d90471 0x84e67980b48377 0x1d7c1dc81bb01ae 0x2c1c32589870ed2) (w 0xa3c02a80c712a2 0x30c01e82a50712 0x37ec3d04239825e 0x9044ff42598336))) (q (q (w 0x15bc01e823904e7 0x35c0dd4239855a 0x261c3b4875f0772 0x31c4a88b070c96) (w 0x9fc0c98401016a 0xe2414783030502 0x30c01e82a5053e 0x4bc15682390ade)) (q (w 0x67419f89288473 0x35c26087bf0746 0x25444c3871709ba 0x23a206bc64b0ebe) (w 0x35c10941bb8376 0x31c325875f0376 0xa0413f840100aa 0x8e418082ff016e))))) (q (q (q (q (w 0xa7c1c4828f025e 0x15bc061803d054a 0x346c52a8a1880ab 0x167c54b866081af) (w 0x238434788da8427 0xee40ddc1bb0426 0x2c1c32587690ebe 0xab41398239818e)) (q (w 0x132139c56f051e 0x192c0e0875f0376 0x9fc20080c70472 0x2dc06b825903b6) (w 0x9cc180847105fe 0x15bc02a84b5062a 0xa7c1c4828f0186 0x30ea02ac03d054a))) (q (q (w 0x260a063c40b124e 0x21fc4a9877f036a 0x65c05e88811106 0x159c60b89de8377) (w 0x1b5c49483b7125e 0x1da42b7819709ba 0x8e63cc8907160e 0x96668481b51be1)) (q (w 0x23a43e08ad50a82 0x65c4a889870472 0x295a11cc12f0376 0x39c57f84d71a6a) (w 0x1dfc2cf84670c2e 0x220c43f887b0f5a 0x24a2139c56f1102 0x9fe3cc89070ace)))) (q (q (q (w 0x1db44b381b50fb9 0x65c1dc827f09da 0x2c1c4df87690472 0x34d415ec0c3017a) (w 0xab411c82730ade 0xf402a838b032e 0x15ac4ae42c98186 0x303c69a82fd11ca)) (q (w 0x23a446f827f09ae 0x1e643b4873d0592 0xf413980bd160e 0xab411c856f032e) (w 0x8e606180550716 0x21bc414836f0fdd 0xb2605e888310ee 0x342416487391335))) (q (q (w 0x27ac16442f9825e 0x242c72842c9817a 0x135426b84a50646 0x1cf42c683a309a6) (w 0x76c17e82c90f32 0x290c2cf82f9181e 0x6e406b86c7012e 0xab411c81b70362)) (q (w 0x1541c58197007a 0x255440f40978186 0x203c36b827f0356 0x8e60dd84dd032e) (w 0x119c13f825913b5 0x6ec11c88e90f82 0x21fa0ddc197025e 0x8e644088830efe))))))) (q (q (q (q (q (q (w 0x704026876d04fd 0x6ec25a8197057a 0x2392026c0bd0186 0x13447688e9167e) (w 0x26b402582890442 0x34d411c80bd0d12 0x6ec23880dd01ae 0x1541c58197007a)) (q (w 0xc0405b856f0186 0x13604b82ff03b6 0x37605e82c910fd 0x15847228a0b19b1) (w 0x198c4c381d71c5a 0x2ca44a886071556 0x2f406e88808377 0xa2401980370376))) (q (q (w 0x35c15080611a6a 0x1340db81b10372 0x15bc04b8301016e 0x65c01e80c31346) (w 0x38e2026c0550716 0x15605e876b10f2 0x203c13f836b133d 0x268c09784dd00aa)) (q (w 0x198c71c8838812f 0x2f44a8872504fe 0x23a44408abd197a 0xe0c1c0809711aa) (w 0xda43dc40979346 0x2d464e819d06d6 0x30c4d18097157a 0xf402683810706)))) (q (q (q (w 0x37540ec4097825e 0x9fa06bc1ed0e82 0xe0404b8273017a 0x37601e80c3009a) (w 0x1f943ee8d3506fd 0x37426b84ed04c6 0x25c2b789a30706 0xf4061804d0702)) (q (w 0x23ac69a85ca81bb 0x13404b838101ba 0x3762b7803d0186 0x119c4ed8e391be1) (w 0x37446a88e90f82 0xf44d18273017a 0x25c02683810186 0x36c06b830281bb))) (q (q (w 0x32746fe836b06d2 0xf404b831501ba 0xf1204bc04d0706 0x1a4144844f07b2) (w 0xdac1b480a281af 0x24a422980d70646 0x262a02ac4dd00aa 0x18469a82891a92)) (q (w 0x15444080bd0ade 0x30c4d18d4b03b6 0x25c01e804d0702 0x1846834055825e) (w 0xf42e585de8147 0x25c02a80a30186 0x15601e804d0702 0xa244728221167d))))) (q (q (q (q (w 0x237c44080610146 0x30c02a88ed11d2 0xf40268381012e 0x1fbc5da863c80ab) (w 0x11b41cf89dd12c6 0xa400e864f0122 0x8845198033006e 0xa8403087650512)) (q (w 0x66c1c18381069a 0xe0c55e80b50332 0x15404b804d0702 0x4bc01e80c31346) (w 0x8c4d0847080ab 0xe0c03082890052 0x1541c08c0f03da 0x30c01e804d012e))) (q (q (w 0xf0406d86a48047 0x16dc28a8a0119b2 0x32742f98399085e 0xb401881670ba2) (w 0x9043c8804b004a 0x2dc0618ac7154e 0xa7c1c4828f1386 0x15c416c8381054a)) (q (w 0x35842a9857d138e 0xf40f98a4105fe 0x34d42da40238046 0x28ba026c56f04d6) (w 0x37bc48187770b3e 0x134446891d11fe 0xc6c18380c3007a 0x8c18f8321070a)))) (q (q (q (w 0xfc09a84b2809b 0x69471789db1be2 0xe1c3e0846712b6 0xc6c21088e906fa) (w 0x8c19087e3063e 0x220405e891d0e4a 0x108401e82a10186 0x134011831f0636)) (q (w 0x236469f8284809b 0xe1401e804d03e6 0x23a011c023063e 0x35e201ec09302b6) (w 0x984510404d88a6 0x1bc14485cf089a 0x14fa02ac2410816 0x223c5bc408f8c2e))) (q (q (w 0xb345bc4093906a 0x28e03281ac812f 0x2d62908b951afd 0x1c52061c135185d) (w 0x6cc30240d78a46 0x3761208d5a81b7 0x41a0adc1b302cd 0x302a0d6c10b14ba)) (q (w 0x70c30941bb89ae 0x27fc14441ed8382 0x8e61208a8903e7 0x96601a802d0c9d) (w 0x2982131c56b0761 0x4fc35e42739562 0xa862b58b3884ff 0x21c215ec94f12c1)))))) (q (q (q (q (q (w 0xb2640887f307c6 0x27f217cc47514d1 0x247c48242fd883a 0x24e2ec809285ff) (w 0x3aa180c13b1735 0x1bb442b43038152 0x31da18ac8670fda 0x2a240c8431b847a)) (q (w 0xc86212840e863f 0x141a191c33d117d 0x1f0a196c049024a 0xe6c29d433d80a6) (w 0x78c355433f8732 0x18ac5bd43678092 0x12422d8b8f08d6 0x30441d18c0686df))) (q (q (w 0x28a43af843d0b7e 0x116c3c3878f13e6 0xdfe1f98ab30bb2 0xe0655989950a91) (w 0x23021c1ccf7103d 0x5f21c3c89908b6 0x20421dbc049134e 0x16c1b343c196da)) (q (w 0x1eec0f187aa878b 0x103e22e8b4887b3 0x14142a4804f0ced 0x1c944f98719087e) (w 0x1241f9845d0ac6 0x103e024840e883b 0x1702213c45b11c5 0x10c645388a11b5a)))) (q (q (q (w 0x110c22083f3084d 0x67420744278092 0x11c61938832881f 0x121e46e81e310d1) (w 0x237443483c5103d 0x12ce0f187ec878b 0x207225cc04915d1 0x2ac445244e399da)) (q (w 0x14ee368833689d7 0x6020bec04902f9 0x12425e41818092 0x15060248564897b) (w 0x5fa2a3c0490ac1 0x1240c1417f8092 0x142602485088307 0x1412283c0490a0d))) (q (q (w 0x1242b145058092 0x157e024855e8aa7 0x130a260c0490981 0x12425f44c38092) (w 0x142e024850a897f 0x110221fc049087d 0x12422144418092 0x158602486888887)) (q (w 0x2b522b1c04915cd 0x12457245658092 0x16060248b268acf 0x1b7a2dac0491245) (w 0x1243cc45b78092 0x174e0248b068b97 0x192a2efc04912a1 0x1245c446058092))))) (q (q (q (q (w 0x185602487848c0f 0x1e4a315c049175d 0x124594464b8092 0x19860248bac8c9f) (w 0x32f233bc04917e5 0x1240d446898092 0x1a360248c2c8353 0x24a234bc0491869)) (q (w 0x12461c46a58092 0x1af60248c4c8d57 0x24da363c04916f5 0x12460246d18092) (w 0x1b7e02489128daf 0x2cc2370c04913b5 0x1245f646ed8092 0x1c8e0248b1c8e07))) (q (q (w 0xd0239cc0491751 0x1245aa43418092 0x18b6024862c8e97 0x27a22dec0490b79) (w 0x1243be475b8092 0xabe02482ae8ec7 0x24223b2c0491915 0x1245ab476b8092)) (q (w 0x1dbe0248c488edb 0x36823bcc0490f11 0x12431e477d8092 0x1dfe0248df88c7b) (w 0x1b523c0c04917ad 0x12444646d58092 0xbee02482fa8f0b 0x11aa27cc04909f1)))) (q (q (q (w 0x1242f7446b8092 0x1e26024892c8bdf 0x38d2160c0490581 0x124556478f8092) (w 0x1e4e0248d888f23 0x86205fc049017d 0x12458c42198092 0x8e02480228f2b)) (q (w 0x379a05ac0490169 0x12429847998092 0x1e860248d8e8a63 0x320a0f8c04903e1) (w 0x1c742ef40498092 0x1ee638b84c08f53 0xbf65fd82fd1015 0x130a3eac9ab0985))) (q (q (w 0x2a6c61f48098756 0x14c0c0480f82fa 0x210e4da84409073 0x1102423c03b02d1) (w 0x107c300484d8746 0x118439287590aa6 0x21ce02d8440909f 0x223622a851f0aa5)) (q (w 0x1ba246cc11702fd 0x1ba2478c4970142 0x154a250c4a10132 0x2640be490393ea) (w 0x157a04cc0b901d6 0x24262ef80b9930e 0x23d4088490b89ba 0x23d404a491382d2))))))))) (q (q (q (q (q (q (q (q (w 0x2140b849158212 0x247e4a585b6923b 0x10ac2e849238306 0x24a64df85d2924f) (w 0x24b60b481010129 0x12bc16c80fd0165 0xd1c014816f02da 0x192a059c1330692)) (q (w 0x6bc0c740fd8452 0xf841ed8ada82df 0x32d414a88fa87b7 0x1d9c26744af82e6) (w 0x9743b081d88ecf 0x27d43c4425d847a 0x12e23b0c45d0aa6 0x252c0bf47898902))) (q (q (w 0xbc6a448fb8e12 0x9fe01b827e925f 0x24de129824d0671 0x2d7a4a1c4810985) (w 0x10fa4a7c43f13f6 0x9fc12248fb91f6 0x2546028817e84ff 0x206443d877910ad)) (q (w 0x25564c883389033 0x21d24adc9a91285 0x172a160c2c1101e 0x2576307880f9462) (w 0x1d624afc51b0aa5 0x259630189619abe 0x1a5a1d4c3a90b11 0x19742e946978902)))) (q (q (q (w 0x142a4b3c4810cbb 0x1c6c29385251b3e 0x174c57583ad074a 0x1b5a292c3f30e5e) (w 0x17124c1c57b0aea 0x14924c2c1bf0386 0x12043978983071a 0xfcc2e9874d130a)) (q (w 0x1cbe02d81828a4b 0x1812494c9291565 0x14842a349839592 0x103e1f9840e9317) (w 0x32ba4c8c3650691 0x8c61188363053e 0x2c7a4c9c7510c09 0x16624cac5d91abe))) (q (q (w 0xa3410b804b109a 0xa12426c1ef191a 0x1484632499b83f2 0x26862338552933f) (w 0x177a4d1c5230a11 0xfcc4c149a78e0e 0x60406881149307 0x1484370411582fe)) (q (w 0x12041f9850a9357 0x26b642f885b10ce 0x215a4d8c9b31031 0x25a24dac0bd0652) (w 0x1e3613d827d0f1a 0x1af404f84950dd1 0x5fc004871d0efa 0x45c32785df0cc6))))) (q (q (q (q (w 0x1af63708563079e 0x1bca209c41307e9 0x253a4e1c4d909b6 0x269c399494f80a6) (w 0x276e29986e08e67 0x177a4d1c11f1345 0x185c39147b98f72 0x120e24184bc93bf)) (q (w 0x278e1ac835b0ca9 0x228c16d83f3129d 0x177a4a7c7bf11c6 0x264c2e249e98e2e) (w 0x13046ce88148b8b 0x1aec48249938cce 0x26c64d885b68d77 0x27d6460812510fd))) (q (q (w 0x16da4fdc34d0681 0x185c30749fd965a 0x192e15b864a93ff 0x269626089a51209) (w 0xe3c1c985bf111d 0x285e1bb80e09403 0x1d4a50cc40714c5 0x287611f82890416)) (q (w 0x2afa2d9c5b307d9 0xfa6083810b07d2 0x252044c0891239 0x2b3c453491d8372) (w 0x14545358518944f 0x290622d8762945f 0x204440f8c111045 0x2bec25f4a43903a)))) (q (q (q (w 0x295e2e589a90ac6 0x249a4a1c3ab1285 0x10142e849278846 0x11b6493846c94b7) (w 0x152a493ccfd0dc1 0x2f4298454b923e 0xf241e685fc8a63 0x5cc50b892294bb)) (q (w 0x21e409d8a0a94c3 0x10a45174a63817a 0x2b045318b71027a 0x26ea09ec07111e6) (w 0x2ae409784e712a6 0x2dc526803318ee 0x1c417189810326 0x2b042298acb0746))) (q (q (w 0x13024ddc0bd027a 0x7da517c4df0192 0x1c450642eb85d6 0x15ac175858e94c7) (w 0x21ec47e80bd10fa 0x1c44517812f077e 0x4f427385530e4a 0x65c56084530356)) (q (w 0xe8c4dd81af0f9e 0x90405e80e11596 0x28bc09783bf18ee 0x1f3c2a987250e22) (w 0x65c0d581af09ce 0x1c417180bd1376 0x2b042298acb0746 0x38a09ec0e1027a)))))) (q (q (q (q (q (w 0x6bc038823d1526 0x278407082e30652 0x4f609e80e11596 0x2602175c23f088d) (w 0x1c46ac8389006a 0x3482038c0e1027a 0x229a09ec187030a 0x20ac442889b1b0a)) (q (w 0x379445288a30fe6 0x6bc0d887b10356 0x38403882e31996 0xc445bb86b280e3) (w 0xb8c32487cb10a6 0x6ac3f5837510aa 0xb8c05e883f0652 0x13b4172418586ea))) (q (q (w 0x1c40c2418790a6 0x38401181a701c2 0xa946a6898080e3 0x280c12c41858362) (w 0x8c1ae42e38066 0x1c6038817305cb 0x151a32fc1b10cbd 0x13742a0471189ba)) (q (w 0xaa4193838a907f 0xde43d048858372 0x23f61ba894c8f43 0x1c246cc0bd11b1) (w 0x28d403847618ec2 0x1c063808070929b 0x8621bcc3790f1d 0xddc1db421982e6)))) (q (q (q (w 0xb8e01682e2876f 0x9723c7c39111e1 0xddc08a425d8272 0xdde25a8992822b) (w 0x1af2000c00119a5 0xdd41b346bd817a 0x976035825c86cf 0x21e2ccb50789)) (q (w 0x14841bf40018006 0xdfe207841c8007 0x2022207c1311471 0x2bc6db441d81aa) (w 0x23c61aa8a129013 0x182e285860b0761 0x208a4c9c48114d1 0x7942b1433d867a))) (q (q (w 0xc44b141e58d4a 0x17cc5a949bb805a 0x1f5c060885e9407 0x28be01381709427) (w 0xc442da41418282 0x31fc10b8c8c946b 0x226409288709473 0x8d44cd4a6b9022)) (q (w 0x249e1ae8926846b 0x23ac5138d0d1189 0x674492499b914e 0x1ec640888990f62) (w 0x18d2513c00d0c99 0x172c48385b51202 0x206c4f888209203 0x1af629186bc94db))))) (q (q (q (q (w 0x229a537c0231909 0x16c4514a718a42 0x5040b54a79903e 0x29c653888988283) (w 0x180c2ff845b1c05 0x13a404b8d7e9503 0x1024061409789ca 0x112c1d1858c8187)) (q (w 0x23f40f1804b0bf6 0x206a2c6c45306ce 0x12fa544c86501aa 0x33945444a8b88ea) (w 0x16ec25f84bd151a 0x11646a944bd897a 0x26522ddc5470a82 0x1ea42a449958c2e))) (q (q (w 0x2a261f9843e8f53 0x422150c3ab0541 0xd2216ec10f05ba 0x309c3f743ab805a) (w 0x2ed443a8a8f8232 0x2a5e114863c9527 0x22f254dcda510bd 0x230c45f88a90542)) (q (w 0x1e244f7865c8543 0x9bc11548a98902 0x2ad4006811d0492 0x1d7c21e85490b86) (w 0x1cac4f987191452 0xb6c2ec8c650e4a 0x14cc21a87af0f7e 0xb6c37049ef87e6)))) (q (q (q (w 0x2a2254fc533086a 0x263c39289ef13e6 0x10d43df82db18ca 0x2a7a4c7c1970a66) (w 0x1ecc0c780d9182a 0x1e94089898f0902 0x2bac38e8a1b0a92 0xca429481430bbe)) (q (w 0x1efa3d9c023131e 0x1eb41ab811f0702 0x162a1c0c5290f66 0x21ea3d9c2090402) (w 0x219a4c7c87d0ad6 0x137435249ef99ce 0x23f611488fc9437 0x2a7e5a783db0741))) (q (q (w 0x8ba1e9c3d30941 0x8741f5422f8d46 0x12862058c7487d7 0x242a550c6171949) (w 0xd5c1a04aa58a42 0x1204092850a954f 0xab440786129553 0x247e48f817e9557)) (q (w 0x15d445c84771155 0x264c3e144778af6 0x29b2455c7b50f82 0x14440f499394aa) (w 0x20fc46f4a6d8f7e 0x10bc0b6483f915e 0xc6a023c04704d2 0x1b1c3ff431b80de))))))) (q (q (q (q (q (q (w 0x2ab64f484c2915f 0x2abe28d851519b1 0x97255bc04b0ac1 0x97611e813918d2) (w 0xa3c2eb89730ffd 0x20143018b1516fa 0xa3c6a6460388b6 0xfbc1fc85150ec6)) (q (w 0x200c301859f0c0e 0x1e8255fc45b100a 0x4ec5d94ac1915a 0x6a456087e7112e) (w 0x4bc37186fb157e 0x14ac26e8cc7139a 0x146c2908cd90a5e 0x1fe437086a50d22))) (q (q (w 0x1fb440187f10fd2 0x1c143af845b100a 0x177c4c386630c0a 0x2bd43fe4ac18046) (w 0xa5412f8a7304f6 0x17c22087a30746 0x97e22d88030096 0x11d426b8b93198d)) (q (w 0x2a9425c8b8f025e 0x44c09d87f719b2 0x2014401825f0322 0x1c144ce875f08b6) (w 0x97e56081970c0a 0x90c01c82670ba1 0x1f9c3ff83f9151e 0x2a3a133c11307de)))) (q (q (q (w 0xdbc1fc826719d6 0x22b45308113155e 0x200c3f887e90df6 0x2b3c1f788050fda) (w 0x1c1412f87e700b6 0x2e3a133c0230c0a 0x297237dc52b09ca 0x150c27485a91776)) (q (w 0x1fe413389cc8a87 0x21cc2a186fb0fe2 0x116c382825f0fce 0x172c48385df130e) (w 0x200c40286050ebe 0x105c3b2845684cf 0x16c5678267082a 0x2014401825f0fce))) (q (q (w 0x1d7c2e989bf08b6 0x177c4c386050e0a 0xb1442684fc84bf 0x308c120823912e6) (w 0xdbc3b287ff0bae 0x26fc22d87f10fd2 0x177c4c387050ba6 0x167c3fe88050df6)) (q (w 0x1d7c12f87eb0c06 0x16d2133c8030c0a 0x105e2f28be7172e 0x2af46928d750fcd) (w 0x105c300828f1a9a 0x1b9c37b86fd157e 0x14bc6a985590d72 0x99c28d852119b2))))) (q (q (q (q (w 0x1fac30185a90b56 0x2b040cb86fb04be 0x172c3af87051352 0x1fc43f487f90c0a) (w 0x201401187ed1006 0x9743f5425f88b6 0x2f417283750fde 0x97c01187ed0ff6)) (q (w 0x196c14881a884bb 0x1d944b68d6d1aa6 0x1e1c14782070b52 0x357c3b186c70e4a) (w 0xcc09f84530fde 0x1fe43fd8a0b089a 0x1c440187f10fd2 0x20142ec825d0fe6))) (q (q (w 0x145428d89de84bf 0x20142ec825f005a 0x97e12e80711006 0x174428d85d713bd) (w 0x200c016802f0a2a 0x97c3ff825d00e2 0x21143b24267900a 0x25bc2fe896d0b52)) (q (w 0x357c39287590f0e 0x91c1308d6d0352 0x174406387ef0bae 0x1134019813f08a6) (w 0x1fec40282671416 0x200c3f887e90ff2 0x1ffc12e87f300e2 0xcec492424784be)))) (q (q (q (w 0x18c03687e7193a 0x1fdc12e87f300e2 0x12ca12fc805048e 0x24d450382618046) (w 0x1fd2133c8030c0a 0x1ff455c8417954a 0x1134229880304ce 0x200a133c4510746)) (q (w 0x97c2268453082e 0x1fcc12387f7100a 0x22ba20bc25d00e2 0xefc3fe80550b3e) (w 0x114c13387eb082e 0x201412f844d08a2 0x1c440182470fee 0x201202ac25d0fe6))) (q (q (w 0x9840d442478d8e 0xe8c50381db051a 0x24d41238453089e 0x200c3fe859f0c0a) (w 0x34c18e87e684bf 0x13742608483016e 0x1fa43fc846108c6 0x26a43fb80351006)) (q (w 0x1fd422783a30b96 0x97c20484531852 0xdc018840b0ffe 0x9743f9805500e2) (w 0x33642ec876484bf 0x97c1238803100a 0x1c46af87250f0e 0x15420587ff0812)))))) (q (q (q (q (q (w 0x156400825d0fe6 0x2e5a123c4750cb9 0x1bec6a98c23176e 0x1d64185845b171e) (w 0x1ddc31985a90f0e 0x17d44ef425d9abe 0x97e6af87250abe 0x141a130c9590b99)) (q (w 0x1b1c40f426793ee 0x3640b744179046 0x1bcc31281ca82df 0x26d222bc5a10b46) (w 0x1ce2241c32916a2 0x338c17244b397a6 0x61c42844fd8046 0x6c4677845d0aa6))) (q (q (w 0x65c27d8cd900e2 0x1f2c41288411092 0x6ac27e87eb0c92 0x61e17280230906) (w 0x68426f80c91675 0x26fc51e888089fb 0x35c5228713028a 0x2f42908481088a)) (q (w 0x68c6068ce881af 0x35c05b80a30f5a 0x13f43e781af030e 0x148401188570902) (w 0x2f44a982e5017a 0x4f41a440a3896a 0x8fc3498d3d06e2 0x8c17280a30652)))) (q (q (q (w 0x281427e40a3830e 0x21ec19481af0fba 0x2f427d80a310ca 0x28e290802305ca) (w 0x61c01182eb0651 0x6bc4ea87ce81af 0x4f60118857032e 0x215c4e4831103ed)) (q (w 0x225a0a2c0bd1102 0x4f40a282eb9a16 0x220443f861708b6 0xb940a1802300e2) (w 0x35c2908187017a 0x33ca051c0a3025e 0x35c3f781458356 0x61c17280bd0146))) (q (q (w 0x8c6858c788147 0x35e0518585030e 0x1ac11f856f03e5 0xb94051858501ae) (w 0x1e6c3e740a3830e 0x7ce0cb8d9481af 0x12c1c4897f0321 0x1eb43ac87010e32)) (q (w 0xb9414782a50bfe 0x176403883f3030e 0x167405e80a310fa 0x14840f98abc86e3) (w 0x1764038818705ca 0x7ce05e80a310fa 0x4f21b8c59d06e2 0xc1a6838b0c2e))))) (q (q (q (q (w 0x167c290845b10f6 0x220403882e503e6 0xe05e80a310fa 0x8c146859303f1) (w 0x2bdc1d185690546 0x1d644f98a2911de 0x253455a804b0442 0xa943d6845f0e02)) (q (w 0x17641b88003051e 0x28c43e83f3030e 0x2f443f8071017a 0x4bc06b88568007) (w 0x2f444082e512ea 0xe0018023195a 0x3bc05d80ab0dd1 0x400b85ad01da))) (q (q (w 0x13b447240ab8aee 0x81c1ac875681af 0x191c00680a10252 0x261450085c30c02) (w 0x10f454485490a0a 0x1c64514875f137e 0x1c94395872713e6 0x61c1358173017a)) (q (w 0x13ec0d58cd90146 0xca421a81b105b6 0x15dc17280230006 0x4a62ec807107e6) (w 0x1c406b813d98ca 0x6ac66c81970146 0xb9401180030652 0x17646ca41f389f6)))) (q (q (q (w 0x13ec0d58cd9032e 0x8c001832900e2 0x28c06b81f985ca 0x4a40fc41f383e6) (w 0x65c05187df0aa6 0x13ec0d58cd9035e 0x1c421a81b105b6 0xb9401180030652)) (q (w 0x19340628b448253 0x65c09e8070818b 0xc19481ab19b2 0x4f627d82e50046) (w 0x1bbc02480a1144d 0x1260388af31622 0xf34213804f1221 0x13e2bb84990de6))) (q (q (w 0x31bc08e81470189 0x196c02483f1009e 0xd6c1ac82070caa 0x65c4bd868d0c82) (w 0x7cc038843505b6 0x20d443385770252 0x27cc3988675111e 0x187c39389bf0e4a)) (q (w 0x4f40d887bd0ffe 0xca40d58cd90146 0x13ec17280230006 0x5600a807a8093) (w 0x115c31183d70b61 0xc2405480b501de 0x19643a2865513c6 0x15dc328864d0cae)))))))) (q (q (q (q (q (q (w 0x11f41eb8b78809f 0x2ec283835901d2 0x65c08e8a5f014e 0x20d4433812903e6) (w 0x1cc433e8675111e 0x1ffc30f87250e32 0x28c09e81b10f7a 0xc19481ab19b2)) (q (w 0x12427d82e50046 0x20d443381f3009e 0x178c2f28675111e 0x19ac02485f7002a) (w 0x13ec66c861f0e62 0x4f43ff81290f7a 0x6c416d80a30356 0x65c1728071086a))) (q (q (w 0x5601180030652 0x178c00a830d0155 0x187c39886750092 0x20d444787ff0f7a) (w 0x65c051813d10ce 0x6c427d81ab19b2 0xb9401180030652 0x1e200ac12903e6)) (q (w 0x193432a89e30152 0x600080190176 0x19f4000831111c9 0x17942f182990cea) (w 0x187c53a8b750e62 0x223c46587ff0f7a 0x540fc8867106a 0x28c038812903e6)))) (q (q (q (w 0x6ac66c81b1032e 0xb9401180030652 0xc24181400189f6 0x24c42f0865514fa) (w 0x47432688cf13c6 0x1524025800d0226 0x1c4471843d1512 0xb940d58cd90146)) (q (w 0x1cc433a800109f6 0x262c392871913e6 0x8c0018329032e 0x1c41c087bc802b) (w 0xc19481b10146 0x21a200cc2e50046 0x6422e8001002a 0x141200ac02300e2))) (q (q (w 0x35c1f9843d1746 0x1c426b84df025e 0x154c392871913e6 0x1260118329032e) (w 0x1c400c845d002a 0x8c19481ab19b2 0xb94051800309f6 0x70c1d88834802b)) (q (w 0x10f4447404f837e 0x13c00a8079871a 0x154c39289f31452 0x28c038801908ba) (w 0xca40d58cd9032e 0x13ec17280230006 0x1e8c1bf87fe802b 0x3b203dc7e90fe2))))) (q (q (q (q (w 0x141bd8a7d061a 0x12c0068113023a 0x1c421e8a890a92 0x9ac47181c502e6) (w 0x2f40d8807b002e 0x1c644f987310cea 0x1c422e85530e4a 0x13ec17281ab19b2)) (q (w 0x1e40118329032e 0x154c024872513e6 0x1ec00c801508ba 0x28c0c38071017a) (w 0x6ac66c81b1032e 0xb9401180030652 0x6bc3f0800109f6 0xb9401180030652))) (q (q (w 0x258470e40018002 0x5e26e8790802b 0x2b3a00cc1371685 0x1e628d804997d2) (w 0x48c327809f0a15 0x24b203dc5df0e3a 0x240c21f40a18366 0x146428983ef0a36)) (q (w 0x1c944af850e8147 0x5fc47d867f07de 0x276a051c0a30226 0xdc22840a788b6) (w 0x2ae09281828153 0x10f205ac4b10b05 0x210c41c40bb934e 0xd5c3a540c580a6)))) (q (q (q (w 0x1b5427f865c81d3 0x3be30b82b70682 0x4763578bef0669 0x4a628e851f1399) (w 0xadc09ec229055d 0x65c6ee8c3c828f 0x2e3c3e941878046 0x32fa0e2c4d707b6)) (q (w 0x1f3c15b81f3848e 0x146c3ed8537038a 0xab40f941f98f9a 0x7140fc8137068e) (w 0x272430b846b0fbe 0x1f8c3f087e504e2 0x1f6c29b851b0046 0x13946118764838b))) (q (q (w 0x159c31a855d0ab2 0x1e1c3bb87250c2e 0x2f1c3ef41f39abe 0x520fcc61708d6) (w 0xa3c0fc855b0a56 0x1f240f983070716 0x1f843f289c90fa2 0x1f8c0e28023032e)) (q (w 0x165200ac2c5032e 0x28c415881c5974e 0x185c2e581f31202 0xe2c183820d0436) (w 0x543f181870552 0x1f343e887c90fc2 0x1f1c3f280231392 0x2bea00ac19704e2)))))) (q (q (q (q (q (w 0x1b541a086110226 0x172c5188617056e 0xd341b287cf0fc6 0x8c4e487cd002a) (w 0x1f8a00ac1970fca 0x28c428c847514d2 0x2f643e785cb056e 0x4c401780310fca)) (q (w 0x1f3400a8dfd11e6 0x560cb80231392 0x546f081531829 0x25943f04015832e) (w 0x2340458453051e 0x8c4e4859d04a2 0x11b405d87de830f 0xe8c1de8c8708a6))) (q (q (w 0x1f4c01189c90b32 0x279c1ab87e483f3 0xadc55c81f903b6 0x1f7a0fcc0230f9a) (w 0x83629185d50f52 0x1f2c2ea80fd0fbd 0x15bc10687d3030a 0x44c15589c903f2)) (q (w 0xadc0c980b70066 0x1f340c381390f9e 0x17c0c880270046 0x65c3e28de10fae) (w 0x78c4db4187802a 0x1f0402988a483f3 0x20840ce87c0841b 0x91e1108bfe8437)))) (q (q (q (w 0x9461a782b3066d 0x274a14cc05b0155 0xd463a42ab8276 0x66440142af877e) (w 0x1b944ad86828567 0x114443583a301aa 0xb8c45a82b31186 0x4fc099806f006a)) (q (w 0x44c09c82af1042 0xace49c8348855f 0x8c14082af18ed 0x35f434a82b31886) (w 0xabe15287c08503 0xb82159c02318e1 0x16c48f42e3895a 0x2efc00188828607))) (q (q (w 0x1b944d64003817a 0x34b41f28020861b 0x6f43544329839e 0x1b5a0e0c1bf0382) (w 0x178c391434f8c2e 0x14dc71d43718a4e 0x9d44fe437b8812 0xdfe1ba864b056e)) (q (w 0x182a1c0ca670f19 0x4436438987e6 0x14a43d4438d90be 0x4e415940018002) (w 0xd5c2de83388763 0x31e219cc11f0a52 0x44c36a406b80d6 0x18142b58d6a87af))))) (q (q (q (q (w 0x1c444f88a107b7 0x260c5e685c087cb 0x230a1f8c6050ea2 0x1b4443d442789ba) (w 0x24cc300443d90fa 0x1a243ac4457903e 0x11f62cf814a88db 0x215a256c04b0ef5)) (q (w 0x12c643e887b1b76 0x137e43f879910e1 0x207227ec79910b5 0x3f2287c7ff0332) (w 0x47c3c4451f856e 0xd760d3835c823f 0x21a2293c3991421 0x14cc55345438f32))) (q (q (w 0x202c1a68cde8a93 0x65c0cc834110ae 0x135c3ca85330a92 0x21ac1ae886d0fda) (w 0x160e4f484448abb 0x11d412f851b19f1 0x275c53488690c66 0x21ac00c886d055a)) (q (w 0x357c3bb855d09ae 0x164e4da85cb1462 0x275c2d6c25f0c65 0x135c4348c6110da) (w 0x357c3bb886b136a 0x164e2c9885f136a 0x8241aa83511aad 0x275c2b383410c66)))) (q (w 0x21ac26b882710c2 0x1ddc2d8c19b10da 0x135c28d8d5f0ac6 0x164c42b880b136a) (w 0xb7b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4612167953620597448730),(1,119859251167295),(2,1805979736741134342),(10,986406526094942232),(11,12987070844371237863453),(12,120409074057373),(17,183),(30,62871116281940435107168392),(35,507612242114560930430376452250),(36,100953423491586956664102926),(38,932356183070220359),(39,1630431714076123171),(42,1277980),(46,193138595101796551330933891078),(53,1058472368484507807),(56,639039),(60,100953386305342292135370766),(61,3357640721874572009491),(68,66498631664601462463430801),(71,563016479982207036),(73,579393721486876025016562384936),(75,4237311749011205341691789795334883080027832354),(76,5801462419665033234209012604674067),(80,4462667441651053929332178511077516),(81,542281208764361198688587210766),(83,4612194968620151078941),(84,113812742430862),(85,86441553689123015700430862),(89,990911227651121309),(90,2007261),(92,235851418894416),(93,3948013103325702045758),(94,516155),(95,544992735422562360),(97,1026941125456887965),(98,55501070128021961757398629006233034769),(99,1058459723429658766),(107,128649974718489),(109,6936682921528952782993),(110,129207784661167),(112,10603716638),(116,562982392370012186),(119,37783396384884654399250487),(126,481917599077490714),(134,6862873393145009618976),(138,8296213649545309759541139105619982),(141,61479147827040502342054075154961858594),(142,6369444191570174142607773384761394),(143,3394610784961565253661),(148,14315123812294747291714),(149,222849156487367541195838472198),(151,1753174),(158,20771357899574858552920570202153041951),(160,544759510679549847462653173908),(162,11745353885),(163,2535566149850446600698311590821919),(165,1612347497450889254),(166,8670996655768945770638),(167,37782289530698984778358806),(168,1558295504352665629),(169,120407261962385),(173,56825306493165181198278796),(174,1058449279075877039),(183,118208171557017),(190,10551816850933027127318),(191,10551816850933027127310),(192,10551816850933027094542),(193,10551816850382935736334),(194,113811198828689),(195,7932802596809591758872),(196,837753103238774817),(202,13577839586020957044783),(207,247607957310063223079140941863),(211,12215115830),(212,11677450286),(214,55616786528941771532173456),(221,118211593576471),(224,247723820377620494),(226,13651635576663352180786),(229,14905419600110310195234),(242,7600761199080948351008),(244,10847144907794660253702),(245,119310837670039),(246,24830951459),(248,1585329197147217937),(249,2535600816100555518604902557564961),(251,837755302798942264),(252,93695551328668561388724246),(255,8670987631525717426336),(262,927820696128839695),(264,127008761372879),(265,111229809129357254522101808),(268,708167596529302768272017711126),(269,86871083253793),(277,19949416053143706691321862),(278,1342130966160048171),(279,1819512527466627115),(280,12550791341),(282,71032878224385271357874344),(284,15772434607),(291,846779546498138155),(296,1414162722144362522),(300,126458200187035),(301,120410886193306),(302,1393961290849851779343398601204040115268542498),(303,37783396483987487849119806),(304,129207784415402),(305,13355924651156800397354),(307,1544785255830536218),(312,10671595665),(313,111833238917905952692355122),(319,8634062632473886818475),(320,932347938948333688),(323,129207784661199),(332,708129208448498569317777137686),(333,12550791313),(336,886435798775263908914981978191),(341,120408268603551),(343,97318524092432),(345,12550791322),(346,779210707002671252),(349,11289668611578937106450),(350,127008761389254),(352,708167595791297905581151739926),(356,777488611213829415970521333810),(357,85770228736031),(361,127243722429311588778786836),(362,846779546699481258),(363,111227005084636562187337745),(365,13825605713),(366,7969808679346279465096),(367,14832607381),(369,8006733705887108972692),(370,1294399),(373,64986625812833088214081599),(380,1666447868993413170),(381,4464621029226359275576),(382,963870386419859479),(383,1697889498870243350),(384,129207382007967),(385,2914864812663677116442),(386,1819518574713471015),(390,57494912166266088324436131545224568858),(394,6369256027706776000641441565368346),(397,1035941726299537583),(398,113810125045910),(399,1058470167984726170),(400,1053963823470985419),(401,114856586921469712085499964),(404,534853270134576201759936684176),(406,12765561280206010277919),(410,1414163272303001642),(411,1414163272303001626),(412,940939013525403961419945697309),(413,85771571306524),(414,711647914283884559),(415,14832845001),(416,563016480049315900),(417,6936818044912748806298),(421,1053959970750283865),(423,563016480452132926),(430,12214329398),(435,463901001343385614),(439,37783396483988587360673854),(440,4612208498112677388350),(441,113810192195741),(443,103371201177208931308200006),(444,708167595791243854139286085654),(445,8412701701392563765405),(447,2176963524517500731407),(448,6125867118507732636597455251955750),(449,1053929182612791326),(451,119860592590929),(452,896373164474025087224644976666),(454,119858981756982),(459,14794739153262386675778),(467,7822266265150013456532),(468,13208337187768711700553),(469,103366643761295),(472,12550791327),(473,12027664488512367419398),(474,12027736546106405347334),(475,16926990787607296603275286),(476,1666460520423489586),(480,113260301525022),(481,1035946125889749142),(482,69519949954314326900072490),(483,69823878775441777262977166),(489,16617236411973846406574652797659193350),(491,85216178167863),(492,8486322008206566809616),(493,486447590540820522),(494,128107534688406),(497,11585118260681968443421),(498,8634112167667311427626),(499,13060772240176380764199),(500,564567458592767445992035500180),(501,15637545097),(504,69521277894704903840317482),(506,1486237360290627659),(507,1486246156383649867),(508,1486246157188956235),(509,990912328907743437),(510,1058459725644046478),(512,129207784276138),(519,986375740105891990),(521,1486237360491970635),(523,5829653069632320815134),(526,103366957998188231465033759),(528,98967590600824),(531,119852807954519),(536,13356496664934795034666),(542,70730646787437730873163814),(543,1504246261309063182),(544,1504246261309030414),(545,1504245711217672206),(546,1540281106246066198),(547,102816082641057),(555,13577515286163439878174),(565,4612208498113751253054),(566,3022907),(567,14027440272),(568,842269898684211353),(569,963870386621243543),(571,203424282624101),(574,13208413754460539248678),(575,13960339627),(577,100067236380735),(579,1035927977369919527),(580,12470404365078758055954),(582,1040455773099507878),(592,129206509420719),(593,1414163272303042586),(597,8523422700980246069390),(598,113812741693455),(599,11142342353119804121105),(600,886435798775119776134115835951),(601,102266796621887),(604,414381199000584218),(606,846820507706706249576388157522),(607,1540279456911474710),(608,1540279456911376406),(609,1540278906820018198),(610,8412692696942356586638),(623,7600896276281699024928),(624,4192710258614144095408718211193115768867061794),(625,8634058098081557733406),(627,981886983817895994),(629,13825384526),(633,14564376781),(634,14564376728),(635,819741997224173593),(636,61578557243448),(638,62266394833951373339836448),(642,1558296054712647754),(643,1558296054712647706),(644,1558296054712582170),(645,1558295504352788506),(646,14832787611),(647,1053929184693141537),(648,990912328638873743),(651,986403780672307293),(655,481917599413035034),(658,37782879876064335702245407),(659,14564303000),(662,15052993575241854238749),(664,409860003831472150),(667,1026942225773822109),(669,37783396389387154447810586),(670,11585118278274758623261),(671,563013731203137596),(672,193519952724000),(673,6715011203032355880992),(674,27808245609429035710103574),(675,193520221224992),(676,563016478036025373),(677,3357586677029776121870),(678,12322888959833724805134),(679,26296202859679909463449614),(680,355810211233259542),(681,193520221159456),(682,12550774941),(686,119309226704950),(687,193520221225040),(688,279240771163570190),(689,50583440965664),(690,1585329197147226129),(691,563016479780880440),(694,194620672491619),(695,1884387),(696,1917155),(704,279253966913945622),(705,409875950441316374),(707,1000289707918863523600560095266),(710,59489078611643519304379446552884011050),(712,11142315338119512449038),(713,977383935691718710),(715,128108541436054),(722,2454431560583041301546289728946210),(723,13208413748962376736809),(726,930968692939103469408919158846),(727,13282160193960348811304),(728,7626723331959597207074278824222751),(729,69823436013043914066174088),(730,544999332492329016),(731,3539006),(733,1010265462141132818458998226976),(734,8154438261765058052150),(738,481939041164967978),(741,3440702),(743,1062978720112394410),(745,3407934),(751,3506238),(756,277331515939597768003812868140),(757,4103505916690493054526937070523963172245274690),(759,37783396483986388068982846),(760,15906717868),(761,15906472108),(764,1288061931101593622),(770,3473470),(771,827042477460455760500823244872),(778,4464634531228745654297),(787,112443752373287389384835154),(788,8523422700980582056135),(789,8296332496021207130562548075782162),(790,4612194984015730008106),(798,32989308600346),(804,100067236323391),(805,32439284351002),(806,1751936541212688390),(807,279240771163602966),(808,1769950939722170374),(809,1787965338231652358),(810,14315123789751604543522),(811,1823994135250616326),(812,1842008533760098310),(813,15089887040847405711394),(814,63777177845810),(815,113810125013137),(816,1504253408134668358),(817,3514655),(818,3547451),(819,1540281106246066246),(820,1058472370632253582),(824,3449113),(825,3514649),(827,4612172451171568713757),(828,101716369547318),(829,995409330659524750),(831,3383583),(834,1040450275608486038),(835,1396148323769171990),(836,3383355),(837,8412701705241055862938),(839,911193387461893028814661664816),(840,1585333594590093344),(843,846849518089044367295929499720),(846,3350823),(847,3186987),(850,48383880839200),(851,1040455772025569454),(853,3394610777814538248221),(854,12987070839973459787793),(855,1396148323836420134),(857,37783396497475194570645529),(858,8117553784115428565140),(861,1860019085455581206),(862,247615513354708236595070492701),(863,13960339654),(864,842274297200484497),(866,3547447),(868,981863891188031569),(871,3350841),(872,481941789675601958),(873,3416379),(874,32989308706842),(875,63778251751486),(877,247606446115881701997610811420),(879,4464634531778367258656),(880,50582904094752),(881,3187015),(882,10551929453568162258970),(885,14942313105852063088706),(886,4464634545523806371902),(888,30225285546890752019488808),(889,15052993570294320398402),(890,396364600662482975),(892,15052930516600733884422),(893,4612231016110411604030),(897,12987232991552560046110),(899,3514703),(901,3187027),(904,1585333595462623264),(906,3394610785512998567958),(907,3514711),(909,3416411),(910,3514715),(911,2515266406971510306941989988876316),(916,1876085),(918,3023201),(919,86441110967258649601458198),(921,32342566113845914806902846),(925,98967590600821),(926,3449191),(927,3652689537967054798854),(928,851272699154243614),(932,124806650757288),(934,3416427),(935,810742502202245148),(936,3481963),(937,1058448728514674830),(938,517249969260297448407461202620828797698114),(941,481918149437308975),(942,1035907085977919535),(944,3394534210571746811918),(945,4612194984014522073136),(947,995415378913583254),(948,3416435),(949,409871550515511325),(950,481941789944037418),(951,279249568330498086),(952,37783396389398149295505433),(954,26296202859679909463449626),(956,463901001410535438),(958,409869901449396250),(959,1585380328733376544),(960,16926990841650492131713038),(961,8121131120),(962,1035894440654782520),(964,414381199336128538),(965,129207784399023),(966,747786512751654489700100784142),(967,247616118444883924500303011846),(968,1585335794216992797),(969,12987489725870190493728),(970,562998336093945885),(971,103916399476766),(972,508955141706596384),(974,14631510227),(975,8296213655892576266989453028089870),(976,10551893420373096783894),(984,539804122637955667621921275966),(985,1612345298024603689),(988,396364600662540310),(1002,1292580927314640918),(1028,68915302635643861933957269),(1031,3039294),(1036,747786514375157185341655736334),(1046,12550660253),(1049,842274297200484505),(1052,86441110967250403264217105),(1055,12987543773460409483296),(1057,100953275899579284265820174),(1058,2535548816574497813501294384840738),(1059,8117288054694580748433),(1063,1855545174051389472),(1070,1035927981665935533),(1081,12322785372643577421855),(1090,103365435662481),(1091,6288294709540321106910483858055195),(1094,1585317101915709472),(1099,118208171548814),(1108,56826413126639279000969278),(1109,13651572478434511044624),(1110,14351864157160289329175),(1113,14362214489),(1115,117656066662489),(1132,10551803340134145040398),(1143,1504246261309063238),(1144,14020088509751536082989),(1145,120407194837134),(1146,125359158403281),(1147,113813011112078),(1148,118761685925959),(1150,91277847448039477437923375),(1151,126454038577241),(1154,1396148323836420118),(1155,3449209),(1156,50583441113150),(1157,544986138285834302),(1158,1026940026482163865),(1159,26599319789814406535397398),(1161,37887237359087562859652910133361606792),(1162,37887480728195765903539943364824760456),(1163,8486484160886587252763),(1164,11437526291494759424041),(1165,11437373169657520209951),(1166,7674638252319962136712),(1168,11585037196439035723823),(1169,279240221072211982),(1171,8043600158136333500446),(1172,4612194984015327379516),(1173,111613048217770),(1175,126458200187051),(1177,86871082934302),(1178,3481959),(1179,1414190210337841178),(1181,1058466873409683663),(1182,1040456873416392902),(1183,1026940026280878283),(1184,8412692695292820635790),(1185,12618036867212570648598),(1186,120409073991837),(1187,1026937277300465809),(1188,1589837196700614712),(1189,3547423),(1191,4746593922076138442537729568006170),(1192,86440483710397902728937489),(1193,117660227149882),(1194,1292566082363932698),(1195,8670739917045080899614),(1198,63778251587634),(1201,8412701700842472407194),(1202,508963937866727472),(1203,522467590393020466),(1204,837748699420827695),(1205,128650981580906),(1206,14020088512500382261301),(1208,118211527385238),(1211,1044962121573064870),(1212,117570471193471488694116358),(1214,968361891486441614),(1216,932341340871843994),(1217,3984978655114472964138),(1219,3514721),(1220,3449143),(1221,1585335794418778144),(1222,968388282986971311),(1223,1053968769124950074),(1224,102815746990234),(1225,13872987458212880384030),(1226,4612231016111887859772),(1227,33853022344527157685223464),(1228,1040449725382910154),(1229,12323479003411378044942),(1230,3481903),(1231,12987070839973460172832),(1232,1585329197415661585),(1233,1558295503815794717),(1234,26599578080275080573018134),(1236,3449175),(1237,562999986569592864),(1239,2547999),(1240,579425458483194294470552444942),(1241,3547439),(1242,100066296062006),(1243,11437260581316103290902),(1244,117659958714422),(1245,1026941125591105679),(1246,69823878779945926847529164),(1247,3416445),(1248,297135834677144667480610062360),(1249,15052993573043837698114),(1250,113812004143263),(1251,125356406612143),(1253,963869287847886934),(1254,14315123807345938333762),(1255,98967590600828),(1256,1067450430144184464),(1257,96218006151322),(1259,100063947694134),(1260,12617998514),(1261,562993938047434781),(1262,8412544056711290527897),(1263,563016481123303486),(1264,102816082550934),(1266,1062978718233223343),(1269,102264782659642),(1270,67133518578305132504567109716080394274),(1271,1053968768856514614),(1272,13872496542763753201720),(1273,3383631),(1274,981886980864598043),(1276,968388282987126926),(1277,851249057170686014),(1279,1666400589724794930),(1281,129207784538284),(1282,1035947767908458579),(1283,13208413754460270542886),(1284,711647909250457630),(1285,8412701699742960402574),(1286,1035927981598662798),(1287,1053929181136314398),(1289,8043600154838469697559),(1290,66196252509633430609363084),(1291,10603716663),(1292,1058471271926030543),(1293,544983389036855328),(1294,1058448728514699406),(1295,1414234198319259698),(1296,15906513068),(1297,14295900304),(1298,118207567044679),(1301,963869287847886937),(1302,101717040799896),(1303,8117414157133615947924),(1304,3449203),(1305,792727553399988360),(1306,4464634531777159290905),(1307,120410617364623),(1308,1040455770481967273),(1309,968361341596418201),(1310,1711436585998450748),(1311,8486484158686758821927),(1312,4612194984014454964272),(1313,13577857593823336398878),(1315,126458401571015),(1316,8080642289268698595479),(1317,87971601793169),(1318,87971601817742),(1319,2170465435547780508135207559380998),(1320,6862832853051513225232),(1321,1693419988129865753),(1322,10604159006),(1323,66194370617440249982484502),(1324,91277847263391892178780174),(1325,129758144340138),(1328,247715023680618510),(1329,8486434619096562917531),(1330,120410617364555),(1331,927828394320977935),(1332,1666400589724663858),(1333,8043708259925788049435),(1334,711647913478316047),(1335,12483543103),(1336,119860592615502),(1339,100067236364351),(1340,927828392173494287),(1341,129206173704365),(1343,13208332681418425950255),(1344,13577857593820316500016),(1345,1711436585663037469),(1346,15772434587),(1347,1058466322848465038),(1348,12322906976431257542670),(1349,1540347076943732758),(1350,12617969311018801094687),(1352,10671595662),(1353,8043618172539943247899),(1354,96216797241383),(1355,481918149437284378),(1356,62871706577752443885592712),(1357,8043618185727237677083),(1358,1666385743700254775),(1359,8670996655769617293516),(1360,111830250545357214578073655),(1361,6826015962937036996744),(1362,4612231004015917924414),(1364,12765556774406822780959),(1365,98412868026430),(1366,391858252256100374),(1368,113257818792014),(1369,14020088508102268911676),(1370,13577366650333239574576),(1371,644048833722179606),(1372,1040449725315760270),(1373,13960339611),(1374,96768768606367),(1377,120410617782426),(1379,129204361674894),(1383,1504264403250921486),(1387,113810192195734),(1388,1657386792527913033),(1389,1058466322915647686),(1390,6715398548333900587023),(1391,126452159619177),(1393,15235342503),(1398,562999986703908926),(1399,127007620407462),(1400,14765744338),(1403,13356005721448725102666),(1405,120406858768467),(1406,1558314196654440474),(1409,1040449725517127830),(1413,32039412254177977467813894),(1414,968387730009694353),(1415,986376289995956366),(1418,1657386792527921231),(1421,562999987106463776),(1429,810742502202212376),(1434,1053941280395296874),(1436,13208413754460270772294),(1441,102816283861146),(1452,1040450275608510671),(1454,10738720918),(1457,837768498281513018),(1458,1058470171944542412),(1459,8523413693780991590574),(1464,990912328102273183),(1468,2535581007851665260734022372622370),(1471,252563344724350999822212415494),(1472,118761684885527),(1473,12765709898993713274909),(1474,14462706768234112671750),(1475,8486430115490425069607),(1477,127558852821031),(1478,129206576603281),(1479,508957341333971006),(1480,931039717331005828323848421448),(1483,123617129618052973334986786),(1484,113652604392412726822567977),(1486,14020088512500718198876),(1487,123615100291544634567647238),(1490,981903480452710598),(1493,1044962121573015718),(1496,990912328102043805),(1500,120960977182795),(1502,10551929453568162258958),(1504,222108463186019),(1505,120960977551517),(1506,1026924630433398941),(1507,129207382007965),(1509,1630361895557636173),(1514,127008761258150),(1516,102816552403098),(1518,129205234262173),(1520,129205167038618),(1521,1657393389933232205),(1522,1040451375187288265),(1523,2535600817311215543840439949131810),(1534,8633913996085943459883),(1535,846779546498138282),(1536,32040223946947669793529928),(1540,574473698252265859756737241224),(1543,11812593830),(1545,53199119357155448965939336),(1546,85772108693537),(1548,1044962122311327951),(1549,932333094467485841),(1552,129206509420689),(1553,2535600816102142132265419658395682),(1554,114363102478481),(1555,711654509138894875),(1557,1026942225639629000),(1559,8412701696994047139994),(1560,1666400588180938805),(1571,896335087443214807461178212459),(1578,1058448728716075162),(1579,14020088496554242416693),(1581,1711471770639212636),(1585,14020088505352482938909),(1586,1585329197416046624),(1587,122407096840658888262115334),(1588,102816485294234),(1589,819754099772031030),(1592,102816552444058),(1593,1693422187489067096),(1594,113813011087535),(1595,1035927981598785678),(1597,12214255646),(1598,100059182276625),(1600,103365905481785),(1602,102266796490815),(1604,851280396406726710),(1607,6715425585332479049791),(1609,94909310897861870102708271),(1612,788217906391629969),(1613,10469744731),(1614,86871888756769),(1615,111227005084638763425333278),(1616,846779546699481242),(1621,125908511481958),(1624,810742502202261534),(1628,1670904189352116284),(1629,37783396497494438440304690),(1632,102260017848378),(1635,85772108242972),(1636,2476797177598539945268245591536578039607176834707651575832),(1638,6863008549519725232191),(1642,1693422187488665625),(1643,981903480452710550),(1644,14631010397),(1645,79172958330896),(1649,100066228953135),(1657,96218006151325),(1661,13355929156955920621615),(1662,119857371389982),(1668,14362542169),(1677,86871619870750),(1681,14942425704639981224002),(1683,534855083523247076908274466960),(1684,113261912137782),(1685,819754100107386934),(1686,65288783476248604570755208),(1687,7600878300365559554063),(1691,96768767614991),(1693,537328847096122237376208683148),(1694,1925349),(1696,1035941172315086919),(1702,11812593819),(1703,127008760987814),(1705,15053106169082238533698),(1706,101166882226237),(1708,111612242813070),(1710,6126025544605040431963892701560870),(1711,3383358),(1713,1396207697665654839),(1714,10847144907794660253719),(1716,14630715485),(1718,113811266068650),(1728,108202661326189092844003375),(1729,12765709898994048819229),(1739,119856431865872),(1740,206716307021912),(1745,6715024718779040317472),(1750,1053955570891857998),(1751,13651032017342168522807),(1752,128657491050589),(1753,7018496128474099116123375454617626),(1756,837755296490463263),(1757,13208350699117684908079),(1758,13872987473606244515896),(1759,7600896314764337471503),(1762,837748699420696607),(1763,86871888592929),(1765,86446239720618523787264014),(1767,927820693310414895),(1773,37782289530698984711176209),(1776,86871888822305),(1780,981886981401468955),(1781,981883686357368922),(1783,10201563225),(1784,10469965917),(1785,113260167405646),(1786,8154384211972057055372),(1787,10469900381),(1790,86871620321313),(1792,747781677786245809525953519654),(1793,128656685768782),(1796,981868291314917409),(1799,14020579451587936239676),(1801,7674566196924947480712),(1803,101166680875153),(1808,981888633891168346),(1813,981886981669904411),(1820,125357010518173),(1821,990912328639266973)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2514915 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ddc26b85b10ac5 0x21a22d8c9b51abe 0x196c1aa86430bca 0xc4c35283d10de6) (w 0x216441388610336 0x1ddc31982090f0e 0x3322189c4d71abe 0x16a437986eb0d9e)) (q (w 0x82418988690dda 0x159c297852b0c66 0x21842d8886d13ae 0x21ac26b8859104e) (w 0x28c46af87870eee 0x215c40589b50b96 0x66440543138b26 0x34aa2c9c7ed034e))) (q (q (w 0x65c70945b1815e 0x57c1c545c18b26 0x1a2a2f1c593032e 0x129442f838b02b2) (w 0x4bc43583a1154a 0x178c088890d07c2 0x21b40cb89b510c6 0x2142c9842d08a6)) (q (w 0x2241b48d2a810b 0x65c431811111ea 0x21404585b10b26 0x2262c981970b82) (w 0xc428a808f10bd 0xd340b1815510d6 0x20443689b50716 0x2060cb85930112)))) (q (q (q (w 0x214040802d1225 0x2242c9819710c6 0xb42de81688103 0x65c088805f0076) (w 0x252042c0890b26 0x21404081970bc6 0x2042d885928103 0x24540b84081810a)) (q (w 0xc941938d2b1912 0x3ec2c9819710c6 0x164c33c80430206 0x10c33c40858102) (w 0x59a044c0810b26 0x34ac644808b005a 0x164c0cb8325064e 0x23e044808101e6))) (q (q (w 0x146c4b8890b025d 0xb4023816d0742 0x2540458453005e 0x19e4695886b1912) (w 0x42416e80b1064e 0x2040428089011e 0x164c0cb89b510c6 0x65c4da89fa8103)) (q (w 0xbc023408590da 0x218c0b380b10742 0x164c6448593032e 0x5a428d80848113) (w 0x22463580af02b6 0xb44358593032e 0x1f403f801b003a 0x32242c9401d8102))))) (q (q (q (q (w 0x36a03ec0810036 0x65c096818d01e2 0x1f400e80810b26 0x44c6978922810b) (w 0xa940b3883d1576 0x3c41c580870106 0x202c4da80b701ee 0x164c03e8197010a)) (q (w 0x25242af40898102 0x24426784531372 0x42c1838679054e 0x21b42de850d13ae) (w 0x146c042886b003a 0x1f42c981670112 0x19e41f4401d832e 0x218c00e80450086))) (q (q (w 0x760448593032e 0x2bc07f8d2b0715 0xe2a042c593032e 0x5c402180830cf2) (w 0x20403e8085003a 0x1eaa00ec593032e 0x13da00ec01d18fa 0x7600e87cd034e)) (q (w 0x1f605b868505f9 0x191a040c0510ef1 0x11842af40838bce 0xbcc6b282f0810b) (w 0x217c2a5880a8113 0xc9c0ec408f90ae 0x18a435340db864a 0x69e1bf8a60831b)))) (q (q (q (w 0xb763f781a30f59 0x99e24082670889 0x9ea216c1990fed 0x22b432a81dd0526) (w 0x93c13c44f782f2 0x143619882cd06be 0x152e2b683050c1d 0x143419a875b0446)) (q (w 0x78432b87350dba 0xbdc0bb812103c6 0x26cc15b81a70b02 0x28c42db86650d8a) (w 0xf9c307450d8b96 0xb3416886af07cf 0x88c32b84f70e6a 0x5d407e86d50c96))) (q (q (w 0x28c428680d10196 0x16dc2e589b30d8a 0x218c06140fd856e 0x1b5a061c55d0732) (w 0xea20bac479093e 0x23c415d439987a2 0x18cc16384850b4a 0x159c35b86d70c1e)) (q (w 0xe6438f86eb13ae 0x218443289ef02ea 0x15740a18859104e 0x7435285630832) (w 0x28c439e890709ae 0x21ac2e989bf0b96 0xb3418b417590ce 0x1b343a38b91132a)))))) (q (q (q (q (q (w 0x18cc1e882090dd6 0x218429589d70ace 0x21ac20c84d710b2 0x82407384f48413) (w 0x167443385711832 0x275c42f8633153e 0x216c43185851636 0x135c00e86a50ac6)) (q (w 0x1c443585cb120e 0xe346d1420990da 0xaee00e84d710be 0x6dc3d5846710d1) (w 0x135c352855d0626 0x2a7c0ba42c7803a 0x13ec43184350412 0x150c42d41758576))) (q (q (w 0x243409781750413 0x5d600e84d710c6 0x6ac0c784c70a21 0x4c40ba84f511e6) (w 0x135c2b1851b058e 0xd7415d855d003a 0x5d406184fc82eb 0x744368b1b10be)) (q (w 0x29da061c86909ae 0x157406184b3105a 0xaee1d882e48187 0xb1c06180bd10ae) (w 0x149c0968a3a8187 0x15740ba80c309e6 0x5ac16c82be8187 0x185c30a4175868e)))) (q (q (q (w 0x82600e8208858f 0x47218bccb91541 0xcfc010411d856e 0x7640578d2d02d2) (w 0x274a1aec0290466 0x4e4071838d835e 0xb541c5439993c2 0x8c5ec43a98046)) (q (w 0x6243b087ac88f3 0x6ac4798c990096 0x146c1f786b30fde 0xb1c23a85130a32) (w 0x220430b87cf0622 0x17641ed42c7817a 0x22ec2908b9c890b 0x7445ce89ce89e7))) (q (q (w 0x1e1c46a81d703aa 0xd9462344f59abe 0x13d428d85330ff6 0x273c2ec85d30e9a) (w 0x13cc0eb81d503a2 0x75c0ea81d1139e 0x13ce6af878711aa 0x23442798d3d1199)) (q (w 0xdd41d8884a89e7 0x7440118863191e 0x13ce27981d703aa 0x32ac2b5873b0c1d) (w 0x28c443c8863056e 0x7542798ccd0b96 0x13d60e881d70046 0x18cc5cb85a91aa5))))) (q (q (q (q (w 0x1ca42b38b9d11e2 0x20c42b988d51456 0x33344e788631116 0x1ddc0e881d703aa) (w 0x234443c86890f0e 0x211227ec02309e6 0xdbc4b685a911e2 0x20c42b988d50e52)) (q (w 0x290410387871116 0x13d444e8b15199a 0x21e4344875909fa 0x273c2ec802309e6) (w 0x23440eb81d503a2 0x18d4187809689eb 0x1bb44ef87770f0e 0x20c465586890b3e))) (q (q (w 0x21e446888631116 0x13cc39488d5199a 0x2d9445d85210046 0x15f41cf84f5119a) (w 0x75c0ea81d1139e 0x13f44b389ca89fb 0xe7c2be8b651176 0x7440eb81d5199a)) (q (w 0x233443c8863056e 0x8c279872909ea 0x15cc12e8566873f 0x273c431888b1062) (w 0x7440eb81d5199a 0x8c279872911aa 0x13d6468839f113a 0xc2c3188b791629)))) (q (q (q (w 0x1bec431888b1062 0x75c0ea8ccd139e 0x1d643bb8b9903a2 0x13cc39488790d12) (w 0xe7c44e845b0046 0x235427a84e911a2 0x1abc5c588c8873f 0x1ddc362839f13e2)) (q (w 0x235439486890b6e 0x23442798879199a 0x7540e8857d03ae 0x74601188630afe) (w 0x112a040c2950101 0x15820eac063128e 0xd40b4405180a2 0x7440ea41d78056))) (q (q (w 0x6ce0d9884683ab 0x1ef214ac4cb0921 0xe7e3d587bb1b76 0x392279c8b711d9) (w 0x119c20b44f58046 0x105e40e87a5103e 0x2ae50480ab12d1 0x37a27ec19d0f69)) (q (w 0x6d40b4450d8046 0x288c55b844e8a23 0x150e5d2843500e2 0x102c22484531355) (w 0x1c42a188151046 0x942884449886a 0x32742058451005a 0x12a405b850d0892))))))) (q (q (q (q (q (q (w 0x131c2658ba5094e 0x13d42658c2109ea 0x7d40e68a208817 0x26ec2b785d115de) (w 0x101c50c84a1005e 0x102c0e88adb150e 0x102e27a84cb0046 0x1e9440f82d71035)) (q (w 0x1ef423e87c085af 0x78c2e5873d0102 0x29b40ce81808893 0x67402844a18f7e) (w 0x2b742b040518f76 0x12840288449003a 0x177c3ac866305ae 0x31d40d48b671abe))) (q (q (w 0x2dc21a807103aa 0x15c424584cb0046 0x1f7a224c40b09ea 0x102422440d781ae) (w 0x33f423588228893 0x78c23e88208a1b 0x203418d81a90a87 0x207c5078613056e)) (q (w 0x28c439e881d08ea 0x8c405881b0b96 0x157621a80710816 0x13d42ae85710421) (w 0x2d9c0fd455d8816 0x15cc1528d6c8ae7 0x288c0318451006e 0x102c2b880230d7e)))) (q (q (q (w 0x13d426384cb174a 0x2a4146440b8892 0x6cc160457380de 0x9422841b386f2) (w 0x139a0ebc16903ae 0x10b40c1850706fe 0x65c00e81d71526 0x60e21a80710366)) (q (w 0x60c016803508a1 0x6a42ef86630e3a 0x10d403880df0ae6 0x12a42ae8475016e) (w 0x131c2658ba5094e 0x8c27a840b0892 0x6ce09981d68307 0x10b41658b8300a9))) (q (q (w 0x177c38e81970366 0x2f620d9c43500e2 0x1c43278113006e 0x15840258451086a) (w 0x60c0d9843500e2 0x2dc5d284a9094e 0x132c263802308ea 0x60e2ae84f50892)) (q (w 0x1e9c3de81470f85 0x6ce3d687af0f6e 0x75e3d6832d0f69 0xb2e55a872d0d59) (w 0x2682071c02301c5 0x1eac42f87ed0a46 0x131c5d2432d90d2 0x102e07184090996))))) (q (q (q (q (w 0x6440d88a230d7d 0x60c205806d006a 0x1242071c0e30996 0x10240c180e301b2) (w 0x1b40e88a0b01c7 0xadc534440b8306 0x132c261812e8893 0x124623a80b70746)) (q (w 0x60c0c580e308a1 0x2ab4097418b8816 0x1c40c583a30996 0xa5423a80b7086a) (w 0x62c03684508317 0xb2a071c18301c6 0x119c243418388ce 0x9dc4db8bfc8317))) (q (q (w 0x206c40581e3087a 0x1b443de42779412 0xde400e81e30102 0x198c13b80510942) (w 0x26cc2e589890bbe 0xca423f42778b6e 0x27641a48ca1057e 0xd9409980df036a)) (q (w 0xa5447c8276852b 0x1c40718b59016e 0x1b45484277886a 0x217a13bc2770597) (w 0xadc405801d0a62 0x303c0ed843d066a 0x5b41ae834d0546 0x2a433d80db0746)))) (q (q (q (w 0x88401480370466 0x37c63b8a0d036a 0x6a40a2806f052a 0x1c42db866504ee) (w 0x38c5ac80b7086a 0x83c4ee40a983a2 0x6d41528c0f0116 0x74411980db0052)) (q (w 0x2d6463b82410152 0x2a603780e30046 0x74426484ef1281 0x23dc1bd80a8828b) (w 0x5145ac8c77006e 0x744071802300de 0x102409a85188153 0xca607184cc84ef))) (q (q (w 0x21ec3dd8ddb11c1 0x37121aec81b117a 0x740f182f7056e 0x177c331805106f2) (w 0x2032028c5cb1312 0x14440d880b03f2 0x69a028c5cb1312 0x219445e887b024a)) (q (w 0x281c44041f99036 0x78c17b82b710fe 0x215c298880a86f3 0x7e41bc801d10be) (w 0x8c2e5873d1312 0xd24404815a83f3 0x2214650838b0076 0x7e41b282950266)))))) (q (q (q (q (q (w 0x1c40d481b5016e 0x2d6405483a3086a 0x39406f80e304ee 0x21b20fcc1d10046) (w 0x7442f8857029e 0x7e4194414f9016 0x1420fcc02301ca 0x59c48983651332)) (q (w 0x1c40d481b50046 0x1041ff8277086a 0xb40a2427783a2 0x13bc1ff81d504ee) (w 0x3d407d80f9121a 0x38c05481f90992 0x8c06f80e5016e 0x2f140a040a983a2))) (q (q (w 0x23404584290552 0x4d401680411c2e 0x17c20a2c1d10266 0x7560a0843306d6) (w 0x17540ea851b0abd 0x29bc2b785df130e 0xaf20fcc2db08de 0xcc2178a5b0ae2)) (q (w 0x1b54530880c84ef 0x7bc563429594ce 0x9843a482950352 0x7541a6836906d6) (w 0xc4c0fc82770282 0x44c02084d70046 0xcc09a8035005a 0x514237813314de)))) (q (q (q (w 0x5160e8890d036a 0x135c16d8a6f1211 0x59c1b285110a36 0x7444868041036a) (w 0x754154891c83ab 0x244c1b4836b03b2 0x2434020814502ce 0x7ac07a80fb01f2)) (q (w 0x37c0da80e5016e 0x3d60e880a90046 0x177c53587070881 0x3e65378a67052a) (w 0xe8c07c8c0f0351 0x53c07dca6f099a 0x6c107821505b6 0x36c0ec848f0222))) (q (q (w 0xd341b4836506d6 0xe740208a1502ce 0x5160e881b50046 0x9402882830351) (w 0x129c2cc85110052 0x29bc05b80230996 0xe840a780b701f6 0x2a405b80e5028a)) (q (w 0x74401180df01ea 0x122c29b8af0804b 0xe2c1a682db004a 0x83c10a83a11066) (w 0x6d400f801b043a 0x39405480f5028a 0x8c06f80f7016e 0x74471c402583a2))))) (q (q (q (q (w 0x2f6416183a681f7 0xec010839b0046 0x59c01f802903b2 0x6d407b802501f6) (w 0x960e8802301be 0x9408882b501b5 0x3d401180df036a 0x2f94028402583a2)) (q (w 0x8c1908be10053 0x15c40c689b0828b 0x26440c6c1d10352 0x10941d08145081a) (w 0x1cc0b68a670072 0x95470b84830352 0xa3c011829f007e 0x5160e881b50716))) (q (q (w 0x120c201840d0319 0x14520c6c023036a 0x29241f6416182c2 0x5840b6853708de) (w 0x3c415f8019031a 0x85c442828f0162 0xe2c05781d90546 0x74401181b501e6)) (q (w 0x636011834282c3 0x7560208df502d9 0x6340ea80290741 0x16dc4d982790442) (w 0x7440da80b70046 0x11045c3827a8053 0x177c2db87071366 0x299c0b08028831b)))) (q (q (q (w 0xa8c24181a900e6 0xa3c0a281d9110a 0x6d407280b70716 0x2bc07980f50152) (w 0x8c06f80250162 0xe8c0c6402983a2 0x8c147821707da 0x121c13684ae828b)) (q (w 0x206420b839f02c3 0x1cf45338bc70702 0x29bc2db89b30b96 0x78c0558e00831b) (w 0x6340a7835d0ef2 0x177c2db86631366 0x7ec0a2821f0b3a 0x299c07d80b70046))) (q (q (w 0x11bc1b28a6f0352 0xef42d940ab85b6 0x2ae23780fb0156 0x2f1c20182450071) (w 0x266c21f87b0828b 0xe41f785df0e0e 0x6a45338073048a 0x3e20c6c2db14de)) (q (w 0x10cc2e3893d0746 0x6a40c684050072 0x53c237807314de 0xe60e8802305b6) (w 0x198c4d982991c01 0x16dc50489691b9e 0xd743bc81e30bbe 0xe840a2814f0072)))))))) (q (q (q (q (q (q (q (w 0x1cc53382db0156 0xd3405b80230352 0x7441b28a6f06d6 0x14fc31785ee8073) (w 0x21d443f88811106 0xbd417b82b710e2 0xd3405b814f06ba 0x172c4c481db05b6)) (q (w 0xe41518c0f03de 0x3d407880b102be 0x3cc07d80e50152 0x8c012816301be) (w 0x1ce014836514de 0x1cc28a80311ab1 0x2a407280390546 0x2c407880f301ea))) (q (q (w 0x58c07d802301be 0xe6012802902be 0x1e1c2208a711c1d 0x177c6af83a30e0e) (w 0x29bc1a685d1174a 0x6d4045804b06ca 0xaa448e8a2108a6 0x22c018851506d6)) (q (w 0x57c01c82a91466 0x2c401480fb02c6 0x6d4072802501e2 0x3d4054802301be) (w 0xa0c14a81a8804b 0x83c10a82db029e 0x55406d81110036 0x8c1a6836b01f6)))) (q (q (q (w 0x4d40168113036a 0x7440998a6f0066 0x202c00e85608053 0x1de440d403994de) (w 0x1104408407394c2 0xe8c2ef8a610e0e 0x8c01c80730b32 0x29bc0d48a6705b6)) (q (w 0x82c055c38b051e 0x22141c582170546 0x3ce08981b5064e 0x29842c082b71019) (w 0x44c07cc0b7060e 0x6d4055813314de 0x4cc07981f50226 0x3e2055c023016e))) (q (q (w 0xcfc0a040f994de 0x76469680af0042 0xe2c055829f01f7 0x3cc08981b501f2) (w 0x9409a81330052 0x8c06f80a901ea 0x2dc01c81d1016e 0x2ae01180250266)) (q (w 0xa2414f80db01f5 0x26f207dc1d1036a 0x2c4039846f0866 0x2ac1f5811102ae) (w 0xe2c4e8828f004e 0x6a4533803901f2 0x3ec0da811314de 0xa4072803501e6))))) (q (q (q (q (w 0x4cc01980b70152 0x3d4012802d026a 0xe60e8802301be 0x50416180b505c1) (w 0xa9c1c280f103b2 0xb40da8091011a 0x4cc01480f3004e 0x2a407a8025026a)) (q (w 0x74405b802301be 0x21c69681d880e7 0x7440da838b1c2e 0x21c07b8aa2810f) (w 0x9c01681b500e6 0x94099802901e6 0x8c06f80a901ea 0xe82012c039016e))) (q (q (w 0x74449f402783a2 0xe60e8890c8053 0x23d2039c1d103b1 0x74429b408783a2) (w 0x2a60e884aa811b 0x282a055c1d112c5 0x74426240b583a2 0x3c60e88c2a81bf)) (q (w 0xf1a079c1d1138d 0x74461740f583a2 0x3e60e883e881ef 0x53207dc1d1128d) (w 0x74454f414583a2 0x36e0e880da829b 0x106407583d301d9 0x2954156895c829f)))) (q (q (q (w 0x255c3c583450ad2 0x9ac4118763103a 0x20341b0881f01c2 0xa9414f89331962) (w 0x1a12070c28f0546 0x2a72071cb5901c6 0xd3a0abc3910726 0x285a0b1c3910726)) (q (w 0x58c449418d8762 0x58e420889506ea 0x21bc05e880f02ad 0x21bc0c6816282af) (w 0x7462ef818d817a 0x44c285813f1111 0x7561c8838f18aa 0x18143a88af71129))) (q (q (w 0xe4c1c781d5111e 0x74438e818d1122 0xe441c98aab02c6 0x21620abc157031a) (w 0x26620abc1570046 0x13420b1c0e3010e 0x162430983a308ea 0x2e3c1b98ab0831b)) (q (w 0x7462768a350f06 0x65c0e880230039 0xc3c04b85ac83a3 0x8c1a8801d03e6) (w 0x1f8430b834113be 0x1f3c3eb87e50f92 0x357c3bb878703a2 0x9c43e0409782ae)))))) (q (q (q (q (q (w 0x25e04b87e3034a 0x5f20e6c1cd0469 0x1e3c25f41d192aa 0x158c36488ea83ab) (w 0x357c39285411636 0xefc37a812e83b3 0x66c41141eb8746 0x4bc05b80a883f3)) (q (w 0x48c0068b7e83f7 0x15843278aad09b6 0x8760ab84810b06 0x1bc406887b305e5) (w 0x17142df824d0456 0x1d342b586090a06 0x172c39e89890ba6 0x1f3211ac1570246))) (q (q (w 0x91632487cb06ea 0x2154299877110a5 0x914671883d0fd6 0x10d416d81ab032e) (w 0x29dc24181b100e2 0x95615d82458046 0x9de01182eb1909 0x1b7c0fb82710311)) (q (w 0x116c4f586170622 0x220c13b87cf1102 0x95443f8857190a 0x8c03880bd048a) (w 0x12cc09d82c680e3 0x4bc17280031106 0x8c05e885700e2 0x2f409d838c817b)))) (q (q (q (w 0xb9401184b30006 0x1c417280230732 0x286c4104003848a 0x286c45240718006) (w 0xc2ef40bd8006 0x7de00185b68313 0x4a2122c0030d49 0x1a942b18459115a)) (q (w 0x2ea12ac00302ae 0xc2ab81290796 0x11645c2427782ae 0x34421f84430ca2) (w 0x55c2ef85610e0e 0x26bc0be42958006 0x2eaa14cc00305e6 0x66440f42b587ba))) (q (q (w 0x79c32b42bb9002 0x35448d82f7060a 0x174a15ec00302ae 0x1e0c31b42c78006) (w 0x238a170c8e91166 0xd3419a42e58ad6 0xa1450f838a85d7 0xc860018d5e8627)) (q (w 0x1e22194c0030ac5 0xc13d43438006 0x9e6001827884f7 0x5f213ec00304f9) (w 0xc0c0417d8006 0x5fe001817e8303 0xbd2179c00305e5 0xc17842f58006))))) (q (q (q (q (w 0xbde00182f685e3 0x293a1a7c0030ac1 0xc576435d82ae 0xde6001856686eb) (w 0x16021bdc0031635 0xc48743818006 0xe3e00185b4871b 0x172a1c8c003171d)) (q (w 0xc30243938006 0xe6e0ab86528733 0x195a002c1570009 0x55c32c439f82ae) (w 0xc0ab879e8743 0xf1e0ab85ea874f 0xe5a1e9c1570e3d 0x55c375439782ae))) (q (q (w 0xfa60ab89cc87bb 0x19321f5c1570de5 0x55c32843ed82ae 0x10960ab862a8817) (w 0x2de2219c0030c9d 0xc0d4444382ae 0x11be0ab8c228353 0x2f9a241c15718cd)) (q (w 0x55c5cf44a182ae 0x8ae0ab822a894f 0x1b82254c0030da1 0xc2a244ab8006) (w 0x12ce00186ec895f 0x17a2261c0031ab9 0x55c27044c582ae 0x13260ab8d22898f)))) (q (q (q (w 0x354a1a0c0030681 0xc3b144cb82ae 0x13460ab88ac899b 0x1db2270c15712f1) (w 0x55c0cf44e78006 0x13be001876e833f 0x14b227ac0030a7d 0x55c095450782ae)) (q (w 0x142e0ab87548257 0x1e12296c0030ef9 0xc17d45378006 0x13e600184f885f7) (w 0x2fa235c00308d5 0xc3ca40bf8006 0x151600187988a7f 0xdba25cc0030971))) (q (q (w 0xc160436f8006 0x155e00188388583 0x2622aec0031215 0xc3c640998006) (w 0x158e001894e8ac3 0x277a08ac1570229 0xc29245678006 0x15ce0ab89c28a4b)) (q (w 0x260a2bec0030b89 0x55c35e457f8006 0x162600189da8b03 0x295a2c9c0030e65) (w 0xc3dc45998006 0x1760ab805c8b4b 0x19720f2c00303c9 0xc51a45ad8006))))))) (q (q (q (q (q (q (w 0x16ce0ab85ba8b63 0x22a2086c0030219 0xc12f45b58006 0x16de001895084bf) (w 0x25922ddc0031549 0x55c12e45bd8006 0xc051425d8006 0x1ee001807a8147)) (q (w 0x51a053c003014d 0xc077414782ae 0xdc6001837081df 0x4a2181c0030605) (w 0xc05d412982ae 0x31600180c48177 0x7ce0ab800303e5 0x4f22e0c0031329))) (q (q (w 0xc20b413d82ae 0x1460018050882f 0x12122a4c0030a91 0xc28644858006) (w 0x23e001808e8a1b 0x160a2e2c0031559 0xc26f45838006 0x171e00189aa89bf)) (q (w 0x47a2e5c0030e5d 0xc494411f8006 0xf6e00183da8ba7 0x29621f8c00307e1) (w 0xc21e45d58006 0x55c00184f6887b 0x226001808889ef 0x3f2104c0030411)))) (q (q (q (w 0x53a07ec1570006 0xc04b414f82ae 0x55e00181d0812f 0x368a0e8c00303b1) (w 0xc4b341d98006 0x876001821c8bbf 0x1602001c0030469 0xcc413c42358332)) (q (w 0x133622984cc8b03 0x15822f1c4090169 0x96a2b0c04b00c6 0x8c50645e78812) (w 0x2d403784091572 0xfea2f4c06f0812 0x113447b80270852 0xfee204806f0bd2))) (q (q (w 0x11341fd82a51445 0xfee204806f1a9a 0x10a606a87d50dc9 0x102403783fb0169) (w 0x21a44d087aa80df 0x6ce0d987a4816b 0x112a1fdccdb0f81 0x327a2f4ca47010e)) (q (w 0x207c40e8a091266 0x114c25545eb833a 0x2d9c5e385708bdf 0x1bc011840902c6) (w 0x17ae2f581b28be3 0x15bc14383210eb2 0x6a464e84790be2 0x1b4017806300de))))) (q (q (q (q (w 0x8c00e85e70bc6 0x15840c581b28bcf 0x18c05a84790956 0x179c2f1806d005e) (w 0x7dc4d98189130e 0x1bc0d4856f050e 0x145428d81630046 0x5841ec40b58812)) (q (w 0x1b403185611412 0x102405a825a82c3 0x62e2b78286816b 0x6ce3f385891045) (w 0x15f437f85db07e9 0x2ff442b83a119f6 0x209c4f7886710d2 0xb1c3a680d5019a))) (q (q (w 0x44c18a886c87eb 0x4fc0fb8665026a 0x6a40c58023016a 0x1be4254431580de) (w 0x12c40f183a10b42 0x147c43f887b1052 0xadc1f188e68963 0x32c258887d0ffe)) (q (w 0x5fc00483f5062a 0x10cc33186650e7a 0x10d40c481f70726 0x6a409a811309f6) (w 0x2d409f818b00de 0x147c40643158046 0x2d21f1c80b103a 0xae417b425984b2)))) (q (q (q (w 0x21f402b81e30962 0x1b140d38a6110f6 0xfd61c9873d03ee 0x1ffc148825109ed) (w 0x206441a88cb10fa 0x32c06881790962 0x1cf412c84b507ea 0x7dc1c989b30cca)) (q (w 0xf8c18a801d0576 0x6a401184350316 0x4fc09a811300de 0x36e20c5c0b50276) (w 0x4fc0898a6106fe 0x35403781a9026a 0x62c55c812f003a 0x8c05a802d0812))) (q (q (w 0xadc074882284b3 0x7412c87e7101a 0x4ec09f81350226 0x208a074c023016a) (w 0x20742e885d70cee 0x44c03781a90a3e 0x3a422684530066 0xb420480231016)) (q (w 0x4ec40681350fce 0x18f212cc0b5027e 0x1fb442b886d06ae 0x10ca18ac1a917fa) (w 0x1bc18a83e381aa 0x3a409f81350226 0x62c55c812f04b2 0x8c05a802d0812)))))) (q (q (q (q (q (w 0x24ec28d84ae80df 0x44c06a842908ea 0x113422984510746 0x2ae4097825901d2) (w 0x2d4016840900de 0x19dc436418b8316 0x175c0c587ed10ae 0x114c074806f0ba2)) (q (w 0x4d4016813f089a 0x102401180b50066 0x1be1f683e88067 0x2d64cd87070311) (w 0x3a617d8a25140d 0x15ca0c5c24d0455 0x33c25d84250cc2 0xd5449b8646819f))) (q (q (w 0x9661c888e8849b 0x207a18ac3ed0ca9 0x28a1fac7bf033a 0x15641a140a388b6) (w 0x10260bc8177088a 0x76c2ca859d017d 0x7da212c57105ea 0xc4421284298d8a)) (q (w 0x16546b18882884b 0x2fc411859d0762 0x1094060842906f2 0x532212c3110ae2) (w 0xa620a6c0e30a4e 0x4a2226c3110182 0x235c4c3869109a2 0x12aa228c5211076)))) (q (q (q (w 0x1c1c22a843f082a 0xfb409444af8312 0x23bc21f800d0796 0x159a21fc1230a02) (w 0x139419444b18a42 0x13941f444bb87d2 0x203212ac4d104aa 0x66c41045019b72)) (q (w 0xde40fc45278fc6 0x346c011801d0622 0x16c20fcc19b0a4e 0x1f0466d852789da) (w 0x158630b85b08ab3 0x8c00e82710ab1 0x20120fcc1f9034a 0x331c401831106f2))) (q (q (w 0x8c00e81a103f2 0x26cc1a884f68343 0x3f40d381f70daa 0x1b520fcc023003a) (w 0x7407e81f906aa 0x385a07ec1250046 0x14ea0fcc023145a 0x1f9409282b70a42)) (q (w 0x13de1a683650f9e 0x13944f883dd13d9 0x28c42f282b109d2 0x7cc1b883790eee) (w 0x11ac19083930962 0x1f843f285210c2e 0x1f8c3e487d9060e 0x8c00e80150fae))))) (q (q (q (q (w 0x37840fc8b2b03fa 0xaa41c58dfd0342 0x37f40fc81971656 0x37843e387e309ee) (w 0x740d080150fae 0x179436d41f98046 0x7cc1a084b1061e 0x1f243ec87e50a42)) (q (w 0x746f087e10286 0x1f840d480fd0046 0x1f640cb838b054a 0x13dc0a18dfd0f92) (w 0x8c00e8de10f8e 0x1f240f987e481fb 0x1f8c16280fd060e 0x1f840fc80150fae))) (q (q (w 0x61c60a40fd8342 0x38244168096830f 0x6840c38271002a 0x15ec32a401581fa) (w 0xadc111860f07da 0x3f639f8097837e 0xec0b382d913b1 0x102c37b418786d2)) (q (w 0x69c6df8a608343 0x190c4398dac83f3 0x185c67e87870e0e 0x2d41a083210312) (w 0x18451981a914b6 0x2ac3ce84d50746 0x114c234842b0846 0x11404580950096)))) (q (q (q (w 0x18600d84f10072 0x1846b482591149 0x1344530406189ae 0x108c055806084b3) (w 0x284278803908d2 0x55408782df02be 0xc9c1a68025020e 0x5415488850036)) (q (w 0x304c06d4061832e 0x2861c5814101fe 0x5b41928043139d 0xdac4e740ab8716) (w 0xb405042df86d2 0x18416f80ab0143 0x5b2055c197002a 0xc946f580430142))) (q (q (w 0x2ac2908e210716 0x146c0308197002a 0x5b2055c1350143 0x146c0cb80ab0076) (w 0xadc39d85ac8157 0xf5c289437188ea 0xda41b58b6306e2 0x146c05080ab069a)) (q (w 0x2860308023003a 0xdac16f83410841 0x284030834d06d2 0x16b426b8b808157) (w 0xadc30b838f0702 0x7421089cf16c6 0xc9418380610046 0x540cb80ab0716))))))))) (q (q (q (q (q (q (q (q (w 0x3fc4b8809486e3 0x4d40b68167011a 0x541b88043004a 0x10e0cb80ab0716) (w 0x2a62055c7670281 0x2ac01c8105010e 0x40c66b40ab8282 0x941c580ab0162)) (q (w 0x2ae0218197002a 0x49415b853b0841 0x1d0471082df16c6 0x2ac1a6836906d6) (w 0x8c00e80a10086 0x8dc1d4404380c2 0x20cc192807306ca 0x1840cb80150086))) (q (q (w 0x28615380728087 0x65c0508133030d 0xb8a050c04300c2 0x2bc012810b0586) (w 0x2840398023064a 0xa9c0308197002a 0xda403940a18086 0x18402182a70142)) (q (w 0x1d3c0cc8cb08087 0xde40dd890480c3 0x2ae0cc80548143 0xd641a041058086) (w 0x371c29981f30283 0x1f9c4038307103e 0x414153838b1042 0x544428061032e)))) (q (q (q (w 0x2dc17a40618086 0x32ea074c1e301d2 0x2072082c82114aa 0x4142e985690b9a) (w 0x140429982b7103e 0xd8c12b82651b8e 0x1841a68023003a 0x3022082c0430fce)) (q (w 0x1e5c1b641678b2e 0x2ac08280610086 0x152441040618086 0x10c6e38055101a) (w 0x41602180550332 0x1a7c26182e707cd 0xc3c5cb86550e6e 0xd040f98b9d06b6))) (q (q (w 0x1e1c4d98a310c2e 0x14cc19081f70726 0x7440b88071042 0x371c19582c50046) (w 0xa940d48055051e 0xaec0cb83610716 0x540308325020a 0x246408d40618086)) (q (w 0x1540cc8060820b 0x138412c40438086 0x88c0ee81e10caa 0x7dc4d9827904f6) (w 0x73c01281ac80c3 0x540cb80af064a 0x327208dc043193a 0x18f20c3c043004a))))) (q (q (q (q (w 0x6743d687b5024a 0x33f405c81888333 0xd3411081991266 0x135c238838b050a) (w 0x41c08582a3041e 0x327400a8197035a 0x5aa05cc1870086 0x10c64e8197145e)) (q (w 0x1b546e28cfc82d7 0xd941a688230682 0x6ee011801d193a 0x6ec0ce86d50f59) (w 0x86c02081690226 0x7406d810b0072 0x61c1b2834d0046 0x10c64e816b06d6))) (q (q (w 0x3272020c197002a 0xac07b40db826a 0x41c00f80db0a22 0x65c0c3837d035a) (w 0x1040218c9d002a 0x32740cb80410d6a 0xf7c269401f8086 0x23427881870212)) (q (w 0x10c64e8015032e 0xb6c2af402b803e 0x58440c40418a36 0x58c025802f0b9e) (w 0x1c944d980410cf6 0x6a4217832103ee 0x20cc07c84d701e2 0xc9c10a810b0172)))) (q (q (q (w 0x8c0cb833f0042 0x7c0218c9d002a 0x14da015c1870056 0x3c426b830702c6) (w 0x7c08484f10436 0x10c0c3802b020e 0x13aa020c197002a 0x1041c784f90722)) (q (w 0x86c26b83070a36 0xac083801f0212 0x540218197030e 0xae1de8026803f) (w 0x1063e1819d1045 0x3da05ccd9703ad 0x67405c40db8806 0x55406d848e8173))) (q (q (w 0x9c01082150716 0x2c426784d307be 0x7c0cb8187021e 0x860218c9d002a) (w 0x3c6311835105a5 0x1d642f5840514f5 0x7464e85550642 0xe2c14f81a90046)) (q (w 0x46c0cb807306d6 0x540108039193a 0xdfc3d640f78086 0xb5c0ce817902ee) (w 0x3c207cca6712ee 0x1eb4030819f0616 0x6fc13d83930f4a 0x1860fb89b304f2)))))) (q (q (q (q (q (w 0x157c0cf863b0389 0x119c406881b08ae 0x9e413d8061033a 0x36641fa80f90ef2) (w 0x1d643bb89b31462 0xc840fb83930e4a 0x86c14782170416 0x16742de40f189ae)) (q (w 0x1840ed8467043e 0x1ddc4d98d9904f6 0x741fa832103ee 0x13240e540618046) (w 0x16a42fb896d0c8e 0x1e9c3bb878718e6 0x67419082910f6e 0x3d40b340f987ea))) (q (q (w 0x3d6135804b14ce 0x18450480f912d1 0x3c41c5834d01ea 0x7410d80a5032e) (w 0x327405881870046 0x84080804309ae 0x3dc0fe801f002a 0x1eec0ce82d680c3)) (q (w 0x26cc1238278814b 0xd94011811b03ee 0x2ca078c043193a 0x12c53383ff0cf6) (w 0xa3c07840b3993a 0x18441983650166 0x327400a80210072 0x2e467e40618086)))) (q (q (q (w 0xb6c1e1855f08ea 0x157c0cc8cfc8167 0x26346b684530442 0x32740f780db0166) (w 0xc8439282a3030e 0x8c02181890e3a 0x20cc1a68155181e 0x1840d482a30716)) (q (w 0x135c278803901ee 0x5400f81970042 0x292010c043193a 0x9a42f68027056a) (w 0x1cf42f580e90476 0x7dc1c987590d8a 0x6a401f85550642 0x7410d80b1181e))) (q (q (w 0xdf418381870046 0x5400f832700e6 0x10c1fa811b193a 0x9a01fc021070a) (w 0x353411983bd008e 0x134c01f81f510ba 0x2c40118197070a 0x1cc081837d030e)) (q (w 0x5400f8021064e 0x104021811b193a 0xb44be401f8086 0x5400f816f032e) (w 0x7e26b80e2802b 0x6a2010c51f0351 0x8044e0403f8506 0x134c06f84d48087))))) (q (q (q (q (w 0x156c1278646808f 0xf742fe85ff0396 0x1863108be30942 0x118c2ae863b0bf9) (w 0xc3c185863300c2 0x2fc4df87590eee 0x18626e82c70642 0xe42039c05f01c9)) (q (w 0x228447185151b62 0x2c40aa80fb0052 0x43c08384d7010e 0x8c045809500e6) (w 0xc9c154801b002a 0x65c1b58369166a 0x22fc6d883168053 0xf8401384a50a26))) (q (q (w 0x540978073007a 0x21f41a6802310ce 0x2cd415488e706ca 0x41c472836b06d2) (w 0x57c0ac80450222 0xc9c00d802902ca 0x65c1b4836b166a 0xa622788a08037)) (q (w 0x113a01ec0731a75 0x1fc40e85e903d6 0x219c01e81070cbe 0x39201ac0350046) (w 0xf6011810b025a 0x21c01a83911141 0x5c428d803d09ae 0x2cd405788e302b6)))) (q (q (q (w 0x540cb8e170716 0xd601d801b110a 0x241201ec02d0121 0x4cc40e887d01aa) (w 0x1b141838867025a 0xf4229855f0e62 0x65c0ad81710a36 0x239426e803b0046)) (q (w 0x2cd41538015025e 0x6c4428035064a 0x146c016816c807b 0x3ec45088e30722) (w 0x2c407f8c13012a 0x2cd426e82a7007a 0x65c01a832511ca 0x6c4428015025e))) (q (q (w 0x160c45f401b8076 0x65c0cd881d02a6 0x4bc01188670192 0x6c3ef80150696) (w 0xc45458e3a8037 0x36c4479840f016e 0x238c233855f0a36 0x6244c38717025e)) (q (w 0x20740d287df002a 0x6e00d87bd033a 0x6c01ac4dd11c9 0x300200dc015025e) (w 0x12642af808508c6 0x12e435584f5130e 0x22840c281a90312 0x148c46588e30722))))))) (q (q (q (q (q (q (w 0x239c1ab8153117e 0x65c28781a30f7a 0x4e443e801b0ffe 0x65c02f81910226) (w 0x1ffc0d187bd0a1e 0x5409780350036 0x22c458688a08037 0x238c47384dd014e)) (q (w 0x9c43ff801b11ca 0x9c43ff85230652 0x6bc00d8153117e 0x91423388e28077) (w 0xee01d87bd0036 0x5ba01ec0351161 0x1374458897d005a 0xee01d81af11ca))) (q (q (w 0x1162198b810971 0x239a012c025099d 0x9423a805f94d2 0x21f415b82c70ed2) (w 0x8b2039c02310ce 0xe7c32a86a31232 0x1b54128835309a2 0x45c06880cb0c96)) (q (w 0x1ffa03fc2b70bf2 0x20d443e807f00e6 0x207401188671196 0x1994362894b0076) (w 0x17a039c8e503ee 0x17e23a82c70ed2 0x94c2628c651801 0xdd427484e50836)))) (q (q (q (w 0xdec2e384f50c82 0x22fc4738db10c2e 0x11d402f82ad0032 0xec00d88cb004a) (w 0xc843c3872511ca 0xc3c31a402580e6 0x142c049846f00bf 0x2a0c29984e909ca)) (q (w 0x20d430b853f0b12 0x1e1c3bb801b1196 0x11d42d640738642 0x14cc0a0807280ff) (w 0x219c01287ff11ce 0x2282012c8e50046 0x6c47182110a8a 0x1ce01284d70ae2))) (q (q (w 0x236c471896b0965 0x9426b88e500e6 0x1ce22d84aa804b 0x6c6d880350e29) (w 0x2074011886701aa 0x9445888bf0076 0x1c441a88042810b 0x1c94251824d05ee)) (q (w 0x19fc36989bf1312 0x1b943ba86810d06 0xe5a021c2b701aa 0x270436583550106) (w 0xb3462b40838632 0x80426c84db0106 0x241417b87110a8e 0x19fc4df89890e4a))))) (q (q (q (q (w 0x20e15b86810d06 0xe7a043c3210f0d 0x1b140e582f70016 0xc2c51e873106aa) (w 0x21c4728711061e 0x10c0908083177a 0x21f415b88e701ce 0x207401288b101aa)) (q (w 0x6c01188670076 0x2392021c8351196 0x246c36189870e22 0x21f415b801b0086) (w 0xec40e802310ce 0x1e3a021c0251162 0x20e2a083c9001a 0x153c06a89a5151a))) (q (q (w 0x1b0c4c387170eea 0x20d401a82b71236 0x219c43e801b1196 0x22c401d881d0046) (w 0x239c021852f004a 0xf6012803c810f 0xe8c21c84530051 0x26a439284c10a82)) (q (w 0x12c00d86830cfe 0x2a3404184c08053 0x1b940c48717130e 0x35400d803d0052) (w 0xec40e80251162 0x8c43388cb106a 0xa647380430a5e 0x15cc26083c90a81)))) (q (q (q (w 0x130201ec52f0996 0x22c406a8013006a 0x20740118867004a 0xd4432d40358076) (w 0xd425384a306aa 0x1c9417b8201007a 0x19fc36989891352 0xa45de86810d06)) (q (w 0xadc4738043010e 0x6c465883510fa 0x219c01288b101aa 0xa601d881d0046) (w 0x23940ba851b0e21 0x6c0da8365026e 0xa401288b10046 0x5c4724035810a))) (q (q (w 0x19fc39280350ffe 0x219c458801b0dca 0x239c01d881d0046 0x13741944035804a) (w 0x239401288b10036 0x6d41b28174804b 0x9428d85330ffe 0xa447380350226)) (q (w 0x16425340258046 0xd601280d68053 0x238c17d842511b5 0x1f7c4728311006a) (w 0xd60118867004a 0x13b400d837b11cd 0xee01287df11ca 0xf4420c863f07a5)))))) (q (q (q (q (q (w 0x294c31c8547093e 0x19fc0ab89070e4a 0xedc0be819f0d06 0x13b4188838d0532) (w 0x149c472403d8182 0x943ef802310ce 0x3ac190866e8087 0x15c270866d015a)) (q (w 0xd40d4801b106a 0x30447284ed0622 0x943ef802310ce 0x1c0a740838242) (w 0x3b417a85410a8e 0x19fc33889890e4a 0x1e27683110d06 0x10c31186210105))) (q (q (w 0xf4003818111ce 0x239401a81a90076 0x207406088351196 0x943ef802310ce) (w 0x26409540078036 0x1b0c02b86730cc6 0xab422682f30f02 0x304003887d0032)) (q (w 0x6a400d8835103a 0x8c4338311006a 0x943ef88e509da 0x1e01d88bf0ffe) (w 0x21f435d877719a9 0x63c05b88e7105a 0x22fc00381ab0262 0x8c43383110076)))) (q (q (q (w 0x1ffc01287df11ca 0x6c29f88e6800f 0x1f7c00388e509da 0x48c2194007804a) (w 0x2c00684a8804b 0xee11881a8806b 0xde201eca1d0351 0x10640ea404384ba)) (q (w 0xca438b83c9001a 0x6242d28433069e 0x160c41788b9048a 0x1a5c37181288107) (w 0x91438b86670792 0x2bda042c1890652 0xa7c0e640878876 0xe7c34d408b8046))) (q (q (w 0xbdc187809183d2 0x7dc36282b7120a 0x25606a86868127 0x254c04cc37b1105) (w 0x13741bd40a590ea 0x33406983a0815b 0x21410e852d0ae6 0x2be2318244810b)) (q (w 0x2c6433852510bd 0x2ce0df81bd04f9 0x1da40f68a9b0109 0x872042c481058e) (w 0x11dc0f6808501aa 0x4bc24082c70ed2 0x2e64dc8208810b 0x1ed205fc95309bd))))) (q (q (q (q (w 0x32646084270aca 0x164a069c59f00c1 0x23a446f88e508b6 0x229206bc8a51186) (w 0x1cda06dcc650e22 0xa240d440df8742 0x39e6cc88d281cb 0x3a625584370a11)) (q (w 0x220442b869104a9 0x6244c3888d10ee 0x1484228886c81d7 0x5fc21980e91ad2) (w 0x312074c1890cc6 0x7c09740c589ae 0x3b64a9898a803f 0x254a078c04b0ba9))) (q (q (w 0x154a07ac4d701c6 0x31207bc4550a5e 0x624122894b0e0e 0x1cc43f40c583ee) (w 0x36c474407390e2 0x117406240db8e22 0x15dc2bc8b14818b 0xfac27285b281f3)) (q (w 0x22207fc0f70d22 0x2e5c31a86af0406 0x23c409e80ff0d3a 0x166a080c2b70c2e) (w 0x602081c09503b6 0x44c2cc410781a2 0xa421941098866 0x32c1d04029869e)))) (q (q (q (w 0xbda085c02901a2 0xfc41f2410f8666 0x33420a8b0a8223 0x33600483431552) (w 0x1d6427284e9078d 0x21dc19080730a8a 0x1ce43f887108b6 0x62438e812501d1)) (q (w 0xcbc17c851281d3 0x185c2b386430a36 0x27e401341178226 0x28c474402781f6) (w 0xdec26b80448147 0x10641e340458a42 0x158c46040fb872a 0x48e23680f88237))) (q (q (w 0x4b643a85c71105 0x41a0a0ccc110e1 0x1ec1f6410780b2 0x12ac1f98277075e) (w 0x50443e82450176 0x21dc414887b10e2 0x252c4218180829f 0x55639289f30e62)) (q (w 0x70c41a862d1075 0x6f40484157837e 0xce43f940918402 0x262c1c341599142) (w 0x42c07f415b8a82 0x230c41788b9118a 0x42e190872501d2 0x484417800b0125)))))))) (q (q (q (q (q (w 0x14c410c82f71bd2 0x624331834f0866 0x57e15b83931312 0x2220b0c0230215) (w 0x71c18589ed0a3e 0x226c11a804506be 0x1b6434c8161114a 0x92c268840b073e)) (q (w 0x49432586d5037e 0xe4c51889890b0a 0x22606880cb056e 0x4bc044810b1131) (w 0x1614011815f01aa 0xfb409484ba8113 0x223408380eb004a 0x220443a88710d22))) (q (q (w 0x198c04488771052 0x8c19081890e4a 0x216c074885e8113 0x226044802310ae) (w 0x83419e87b70201 0xa2435082a5045a 0x884125804b0736 0x192c36a817f037e)) (q (w 0x1c9406880cb02e6 0x198c34487870eee 0x6a41c989890312 0x186430e88ec81d3) (w 0x13842bd845907d2 0xe8c0f686110882 0x1c1c26784d308ea 0x3ae1c98a310312)))) (q (q (q (w 0xfac308861911d9 0x20dc253878f0996 0x91419480e708b2 0x12bc07584d70a8a) (w 0x2dc2c280e902f6 0x1ddc06282b701a2 0x3a61c98a310d12 0x1514632849b0a69)) (q (w 0x93c14e8123028e 0x1d6c2ea859103ba 0x1c84358829507f2 0x236425384e10dfe) (w 0x16c0598303095e 0x1c9433189b301d2 0x1a240c481f7018a 0x35427d8585056e))) (q (q (w 0x3fa074c0d10196 0x21dc075c8830742 0x32c19087251052 0x4bc074888101a2) (w 0xaa074c08901aa 0xae26784d30916 0x6f41458093055d 0x4840d482f703b6)) (q (w 0x2624025805300b2 0xe4c1a784330aa2 0x3aa049c585056e 0xa2c0ed82f70572) (w 0x1640d487ad054a 0x1c944c4804b00a6 0xc841c9834f0aa2 0x24c440882910ee))))) (q (q (q (q (w 0x4d4561405381d2 0x29a423a84cf0072 0xadc45288a70592 0x19941c98a3110e2) (w 0x37c2b6405983ee 0x229c275813d0c1e 0x28c415b882b1136 0x1643e940938726)) (q (w 0x2dc06a80c1025e 0x166029808902e6 0x102c34c809303d1 0xbdc090830f0016) (w 0x1641a784330702 0x20ac15b83931312 0x161402988a510e2 0x16626e810880a7))) (q (q (w 0x2414090809105ed 0x14e428a4091856e 0x35342a480938fda 0x100c01182a510da) (w 0x2364089809281bf 0x37c0d48d2f0606 0x31401587ab0806 0x21ac061885b02e6)) (q (w 0x2dc01181890cc6 0x8c42b80890172 0x3fc436408980a6 0xc8439280890052) (w 0x215c430885b10d6 0xa60118053104e 0xadc30985690421 0x28c405b8b0308ea)))) (q (q (q (w 0x119403740538726 0x14c43a87ad0a3a 0x7b406880cb00d2 0x2c0c23a83931462) (w 0x2a412283290832 0x4bc07184d7016e 0x372a029c02901aa 0x2d9c2b4860d0c2e)) (q (w 0x39c0bf8de900a6 0xe4c3bb86631462 0x5cc01183210312 0x38c581847509ae) (w 0x35409780a90096 0xa40198029016e 0x113c229824480a7 0x1a607183bf09ae))) (q (q (w 0x1a409784dd0105 0xd3c219804b1bd2 0x912029c0530052 0x1a60f5834f095a) (w 0x14e02980330051 0xcc011808510bd 0x30c07184350b0a 0xa602980230052)) (q (w 0x1ba015c0390055 0x32c068802b0822 0xe6415889b016e 0x183c46286171185) (w 0xc4417f8a5280a7 0x230c3eb88c50c2e 0xdf 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4612167953620597448730),(1,1304739252082922527463533374727073278351106075),(2,220454363217926),(3,1917034),(10,1761313),(11,12987070844371237863453),(12,120409074057373),(13,15704342561),(14,12214255649),(15,127007485272150),(16,783685162994425882),(17,183),(18,409845160357314579),(19,7933054828629254611086),(20,127006075519007),(21,8523382168583398432918),(25,1794255),(26,58830784421895),(28,314457299012559894637985601391452649414679),(29,12550774830),(30,1058448728111824942),(31,792727004046802990),(32,86871083286561),(33,2535600817008984048413182974681122),(34,7932662951678455308314),(35,968387732626915470),(36,100953423491586956664102926),(38,932356183070220359),(39,1630431714076123171),(40,569518311391452461166835916822),(41,1666451715471917106),(42,1277980),(44,8080218887670598983702),(46,23575750736072334194630662),(47,13872496542763148828713),(48,2535600816101957642308332955123745),(52,69823103431138356519755798),(53,1058472368484507807),(55,8043465012762707943446),(56,711616575249317918),(57,510087515811526277630972608544),(60,100953386305342292135370766),(61,409868250168680467),(62,69823436008529866393845783),(63,14160920626),(64,4169428061659701960721),(65,8043176780735476654102),(67,896306371543924375888534757391),(69,129208052736173),(70,121510733349021),(71,65893320177534707198853134),(72,6287799534733717237346242798993414),(74,11437373171306787553311),(75,61478782627287066269870273448305115142),(76,837719564376031264),(80,767587811867935584191443828791),(81,66196436796887293468336142),(82,981902378993664032),(83,563012081130143773),(85,10469253151),(86,563016479982411808),(87,62128313147424),(88,579421831557904806560567574559),(89,166029410197518),(90,1053962173397565454),(93,481935193277063238),(94,927789357363478560),(95,963883582437670944),(97,14564114486),(99,1058459723429658766),(100,12987489691781168816160),(102,470968409935437682643994448301546373570575),(103,55497297295264351977437296352259489815),(105,2535600816101920748820185536020513),(107,8634112174270958207063),(109,1585380324706803744),(110,129207784661167),(112,797233351915683870),(113,127008090284239),(114,96768432914478),(115,25233760344),(118,106393368170289171337265184),(119,4612231004014105813047),(120,11142477494095115051046),(121,12081045679),(122,1040445325859037242),(123,1585335793613381664),(124,202317723639887),(125,61147003124512628533347503401696133197),(126,61477991603408096661595034798453309446),(127,123323420671536547930693664),(129,767592648161838597147948671007),(130,33800682143498843775908235369592869467923790790690),(131,10551893424771143294983),(134,837753099749113888),(135,93693927983656080322551830),(136,70730646931627688827117610),(138,1012721392360838498943123038222),(139,940946263575440282887901372443),(141,579421832443434104232287133722),(142,777520042916281023267550462007),(143,414381199336103965),(148,1747451637243011144),(149,27202970916779489044348934),(150,981886978717335584),(151,1753174),(158,2535566149850188328264132368547871),(160,113262180573242),(162,1058466322848104590),(165,1612347497450889254),(166,8671010166568365187224),(167,579425459221082087761033560095),(168,1558295504352665629),(169,120407261962385),(170,874050957662197947152369704974),(171,128650444234787),(172,63145348291003441873324978191420997691),(173,12987489725868378095648),(174,1058449279075877039),(183,118208171557017),(186,66497856896849516015362202),(190,1288047087694594070),(191,1288047087694594062),(193,37783101309053011197427729),(196,428),(197,4021651442138723008518),(198,7505377983709173423876106913333298),(202,13577839586020957044783),(208,179772432990214),(211,2176963524517836308502),(212,1425454),(214,55616786528941771532173456),(217,711654508400476190),(224,247723820377620494),(229,14905419600110310195234),(232,981863889711595552),(236,819705165866516512),(242,927827294809686048),(245,8523328116583991533599),(246,24830951459),(248,1585329197147217937),(251,432),(252,510087517065607604627390545942),(253,1040445322906222615),(255,8670987631525717426336),(264,127008761372879),(265,111229809129357254522101808),(269,86871083253793),(270,252567274286698577183388196886),(277,2140029502325308669958),(279,1819512527466627115),(282,3689758674745876013085),(284,15772434607),(290,5906235424),(301,120410886193306),(303,4612231016111753887832),(304,129207784415402),(305,13355924651156800397354),(307,3394610785512998518806),(312,10671595665),(313,111833238917905952692355122),(315,117269752556261899925921871),(316,1360113478899417102),(317,1360113478899384334),(318,1360112928808026126),(319,8634062632473886818475),(320,932347938948333688),(323,129207784661199),(333,12550791313),(336,886435798775263908914981978191),(341,120408268603551),(345,12550791322),(350,51509958133631061579194132508990234642),(352,86446239720617418101612566),(355,416),(357,13892837533),(362,846779546699481258),(365,13825605713),(366,837755302262030369),(368,206722548236344),(370,128650377486435),(373,1414234190802993194),(376,1396146674501828646),(378,1396146674501730326),(379,1396146124410372118),(380,1666447868993413170),(381,544997684231733304),(382,963870386419859479),(384,129207382007967),(385,355810211233259546),(386,1819518574713471015),(390,57494912166266088324436131545224568858),(393,777481961752963220729441509426),(394,30225064149929771279728646),(397,1035941726299537583),(398,113810125045910),(399,1058470167984726170),(400,413),(401,114856586921469712085499964),(404,6174736416),(406,106393515726244408491163680),(410,1414163272303001642),(411,1414163272303001626),(412,940939013525403961419945697309),(413,85771571306524),(417,50583642497050),(423,17594266599438),(430,264949393471234821048244518918),(435,463901001343385614),(439,4612231016111888105551),(441,113810192195741),(443,103371201177208931308200006),(444,68727597629496),(445,68725584363552),(448,30790016974870),(449,1053929182612791326),(451,119860592590929),(452,896373164474025087224644976666),(456,62128581705807),(457,420),(460,424),(461,218255339962374),(463,222653386473478),(464,224852409729030),(467,123623216985037856403873806),(468,846779546095403168),(469,103366643761295),(472,12550791327),(473,12027664488512367419398),(474,12027736546106405347334),(476,1666460520423489586),(480,113260301525022),(482,69519949954314326900072490),(489,307039356319764441765379637276),(491,85216178167863),(492,8486322008206566809616),(493,59380809392170),(494,1824012830304206920),(497,391843406298734618),(498,8634112167667311427626),(500,1747451636638908488),(501,1837523629186318408),(502,213857293451270),(504,8486484118005969707050),(507,1486246156383649867),(509,9664634896),(510,1058459725644046478),(512,129207784276138),(516,12617982821814394675215),(517,216056316706822),(521,1486237360491970635),(523,1053929183887818782),(526,103366957998188231465033759),(531,119852807954519),(532,311),(534,981870486713802783),(536,13356496664934795034666),(537,17594266632214),(542,8634112156669644849190),(543,55497297295264956514134079960275738651),(544,1504246261309030414),(545,309519165997517732022256468002),(546,1540281106246066198),(547,102816082641057),(548,13651153631024446398519),(555,13577515286163439878174),(565,563013732679901276),(569,963870386621243543),(571,203424282624101),(572,12550750362),(574,13208413754460539248678),(575,13960339627),(577,14942272545964605792262),(578,563012083009773610),(579,1035927977369919527),(580,12470404365078758055954),(582,1040455773099507878),(584,188030649950359),(595,15089702383366206349318),(596,58830784872486),(597,6174670880),(600,68727597793371),(606,846820507706706249576388157522),(607,1540279456911474710),(611,511805451490984386646572047264783700131874),(612,1824026575273435208),(613,1837537374155546696),(614,941321049181347888),(616,1751930493898842135),(623,927843783725760544),(625,8634058098081557733406),(627,58830784905258),(629,13825384526),(631,26391433527334),(633,14362312793),(638,981863889644036127),(642,1558296054712647754),(643,1837523629790265373),(646,8043492048657747632158),(651,986403780672307293),(655,481917599413035034),(658,4612167953621134729247),(662,50032946708506),(670,11585118278274758623261),(671,68725382578205),(673,886412824867653157127201349662),(674,62128313196576),(675,193520221224992),(677,8195009662498192237714924686901287),(678,12322888959833724805134),(680,355810211233259542),(681,193520221159456),(683,10551893412126692392977),(686,66526628208720),(688,563016479780823065),(690,1585329197147226129),(691,68727597793372),(694,194620672491619),(695,1884387),(696,1917155),(697,1837523629521952844),(702,58830449360938),(703,486447589735653418),(704,91276150149420264703877134),(705,50033685356566),(707,1000289707918863523600560095266),(708,68724845707293),(710,59489078611643519304379446552884011050),(712,11142315338119512449038),(723,13208413748962376736809),(726,7785300018),(727,13282160193960348811304),(730,6936818008622958862423),(731,10551749296938616569873),(733,563016479982411856),(736,563016481458970684),(738,47834259308566),(739,68725584298016),(741,10551893420373029634070),(746,11142315338119445266446),(751,63777782030386),(759,14026506272),(761,15906472108),(771,827042477460455760500823244872),(787,112443752373287389384835154),(790,4612194984015730008106),(798,32989308600346),(805,32439284351002),(810,14315123789751604543522),(813,15089887040847405711394),(815,113810125013137),(817,3514655),(818,3547451),(820,1058472370632253582),(836,3383355),(839,911193387461893028814661664816),(840,1585333594590093344),(851,1040455772025569454),(854,12987070839973459787793),(855,1396148323836420134),(864,842274297200484497),(866,3547447),(873,3416379),(874,32989308706842),(881,3187015),(882,10551929453568162258970),(890,396364600662482975),(897,12987232991552560046110),(899,3514703),(901,3187027),(904,1585333595462623264),(907,3514711),(909,3416411),(910,3514715),(926,3449191),(927,3652689537967054798854),(932,124806650757288),(934,3416427),(936,3481963),(937,1058448728514674830),(942,1035907085977919535),(949,409871550515511325),(956,463901001410535438),(959,1585380328733376544),(961,8121131120),(965,129207784399023),(967,247616118444883924500303011846),(968,1585335794216992797),(969,12987489725870190493728),(971,103916399476766),(976,10551893420373096783894),(1046,12550660253),(1055,12987543773460409483296),(1063,1855545174051389472),(1081,12322785372643577421855),(1091,6288294709540321106910483858055195),(1099,118208171548814),(1109,13651572478434511044624),(1113,14362214489),(1144,14020088509751536082989),(1145,120407194837134),(1150,91277847448039477437923375),(1151,126454038577241),(1154,1396148323836420118),(1163,8486484160886587252763),(1164,11437526291494759424041),(1168,11585037196439035723823),(1171,8043600158136333500446),(1173,111613048217770),(1175,126458200187051),(1177,86871082934302),(1178,3481959),(1185,12618036867212570648598),(1186,120409073991837),(1189,3547423),(1193,117660227149882),(1206,14020088512500382261301),(1214,968361891486441614),(1216,932341340871843994),(1219,3514721),(1220,3449143),(1221,1585335794418778144),(1223,1053968769124950074),(1224,102815746990234),(1225,13872987458212880384030),(1227,33853022344527157685223464),(1230,3481903),(1231,12987070839973460172832),(1232,1585329197415661585),(1233,1558295503815794717),(1236,3449175),(1241,3547439),(1244,117659958714422),(1247,3416445),(1250,113812004143263),(1266,1062978718233223343),(1269,102264782659642),(1271,1053968768856514614),(1274,981886980864598043),(1279,1666400589724794930),(1281,129207784538284),(1282,1035947767908458579),(1283,13208413754460270542886),(1284,711647909250457630),(1287,1053929181136314398),(1289,8043600154838469697559),(1304,3449203),(1307,120410617364623),(1308,1040455770481967273),(1311,8486484158686758821927),(1313,13577857593823336398878),(1317,87971601793169),(1318,87971601817742),(1320,6862832853051513225232),(1321,1693419988129865753),(1322,10604159006),(1328,247715023680618510),(1329,8486434619096562917531),(1330,120410617364555),(1331,927828394320977935),(1332,1666400589724663858),(1336,119860592615502),(1340,927828392173494287),(1343,13208332681418425950255),(1344,13577857593820316500016),(1345,1711436585663037469),(1346,15772434587),(1347,1058466322848465038),(1348,12322906976431257542670),(1350,12617969311018801094687),(1354,96216797241383),(1355,481918149437284378),(1357,8043618185727237677083),(1369,14020088508102268911676),(1373,13960339611),(1374,96768768606367),(1377,120410617782426),(1383,1504264403250921486),(1387,113810192195734),(1388,1657386792527913033),(1391,126452159619177),(1393,15235342503),(1400,14765744338),(1403,13356005721448725102666),(1405,120406858768467),(1406,1558314196654440474),(1409,1040449725517127830),(1415,986376289995956366),(1418,1657386792527921231),(1436,13208413754460270772294),(1441,102816283861146),(1454,10738720918),(1459,8523413693780991590574),(1464,990912328102273183),(1475,8486430115490425069607),(1478,129206576603281),(1483,123617129618052973334986786),(1486,14020088512500718198876),(1496,990912328102043805),(1500,120960977182795),(1502,10551929453568162258958),(1504,222108463186019),(1505,120960977551517),(1509,1630361895557636173),(1514,127008761258150),(1516,102816552403098),(1518,129205234262173),(1534,8633913996085943459883),(1535,846779546498138282),(1536,32040223946947669793529928),(1549,932333094467485841),(1554,114363102478481),(1555,711654509138894875),(1560,1666400588180938805),(1581,1711471770639212636),(1585,14020088505352482938909),(1586,1585329197416046624),(1588,102816485294234),(1592,102816552444058),(1595,1035927981598785678),(1597,12214255646),(1600,103365905481785),(1609,94909310897861870102708271),(1612,788217906391629969),(1613,10469744731),(1614,86871888756769),(1644,14631010397),(1657,96218006151325),(1662,119857371389982),(1668,14362542169),(1677,86871619870750),(1683,534855083523247076908274466960),(1684,113261912137782),(1687,7600878300365559554063),(1691,96768767614991),(1696,1035941172315086919),(1703,127008760987814),(1706,101166882226237),(1716,14630715485),(1728,108202661326189092844003375),(1729,12765709898994048819229),(1739,119856431865872),(1751,13651032017342168522807),(1753,7018496128474099116123375454617626),(1757,13208350699117684908079),(1758,13872987473606244515896),(1759,7600896314764337471503),(1780,981886981401468955),(1783,10201563225),(1784,10469965917),(1785,113260167405646),(1787,10469900381),(1793,128656685768782),(1803,101166680875153),(1813,981886981669904411)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2514915 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26fc38d86d302b1 0x6e2c8801a810b 0x7ac2e28481084d 0x160a044c0d50746) (w 0x40a049c87501ea 0x5409783931312 0x2a60118029003a 0x15a4029cdaf00a5)) (q (w 0x28c404982b70152 0x7406a83930112 0xa400a812f0046 0x15b404b40898066) (w 0xe4c51882790b22 0xe2a049c1f71366 0x25e147826d05d6 0x24c2b682cf0c1d))) (q (q (w 0x129c39b80970b22 0x70404a81e103ba 0x28c44d98665060e 0xe040bb81211312) (w 0xadc0fc839303ee 0x3540cb858502e6 0x540978023003a 0x1e3a049c0890052)) (q (w 0xe941d68a8d082a 0x62438b86f50722 0x6243838acf12a6 0x21c443f8dbf03f2) (w 0x5cc04988771052 0x4bc011801d01aa 0x24e0448029002a 0x86c020856913fd)))) (q (q (q (w 0xc4c15182a51a9e 0x1994183809503b6 0x7dc1c089891462 0x65c0b982b70726) (w 0x4bc011801d01aa 0x185c0214041802a 0x21fc44089531106 0x10443b882910e2)) (q (w 0x8c014801d002a 0xa604981a90112 0x88c1cf87370a95 0x248419a8121094e) (w 0xe4c51882b70daa 0x7840de81f70cca 0x69c0bb85808083 0x26cc0cb80970082))) (q (q (w 0xe0418381f70cca 0x262404a82b701aa 0x7400a812f0726 0x49427e40418046) (w 0xc1c0ed83128087 0xe4c4c4838105ee 0x3552044c1f70cca 0x18b44364093860e)) (q (w 0x27bc433886917fa 0x231c09e88e08153 0x147c44381bd03c6 0x262411480a9056e) (w 0xa40fb89b30726 0x252054c0070046 0x4bc00e804103c6 0xbd2020c023002a))))) (q (q (q (q (w 0x23f40f1828f1902 0x2a605481a88173 0x184c55984750a2d 0x2bdc199833107de) (w 0x44c43289ef090a 0xc843c38869000e 0xb1c3a683931462 0x316011886d0052)) (q (w 0x1c242822118ed 0x8c43488650152 0x5fc06fc04b0052 0x624331886d018a) (w 0x168c18a40c58046 0x183c0c6809f05a2 0x28c439e83370c26 0x2dc0fb86650726))) (q (q (w 0x23c06f886c81d3 0x23e01180c502e6 0x3162ec811711bd 0xc843c3802911c2) (w 0x122206fc3931462 0x3ae309860f0932 0x129c38780df0ad6 0xe4c51880d501a2)) (q (w 0x55c15b8121024a 0x177411383da81bf 0x2442b5860f060a 0x241417b800b073e) (w 0x9ac0ab80df069e 0x4841c98a311312 0x28c415b83b9056e 0x2a400380290726)))) (q (q (q (w 0x104c2e1400b811e 0xc8c2558c650662 0x1e1c39286ff0996 0x22e4163874d0642) (w 0x281c6f440918bb2 0x3440f3834f001a 0x176456c8091094e 0x245c4fa8e2b105e)) (q (w 0x1d6400381250016 0x23c1c9873d0642 0x16ac02f400b8052 0xd4432a88df0c2e) (w 0x15ac46e88c711c2 0xfb4002870d01d6 0xadc325824b037e 0xc843bb84fb0daa))) (q (q (w 0x238202fc3931462 0xca2048c8bd008a 0x195426b85a71ad2 0x13442bd82d101d2) (w 0x192c2b5824b0c1e 0x28c439e86d5056e 0x55c21980d10726 0x11446040df800e)) (q (w 0x17c04880df11d6 0x10cc09780cb01a2 0x198c003800b0dca 0x2e014808f0312) (w 0x22f447080c511b9 0x28c41908787000e 0x17e09280290726 0x146411383ef09cd)))))) (q (q (q (q (q (w 0x183c0de8475057a 0xadc2b580950c26 0x8c00e8015025e 0x262400381210226) (w 0x17c00583931462 0x22e40698de8811f 0x23c4fa8e2b105e 0x5400e812f00be)) (q (w 0x17e09280230016 0x26243258a950129 0x354530804b0726 0x4bc00e805f011f) (w 0x8c054800b002a 0x22c12084008017 0x17e014856f0016 0x79c1a7800d140d))) (q (q (w 0x361c9873d01a2 0x22e23080fb0955 0x2562a88b8705ed 0xb3c452807f0145) (w 0x88c102873f0616 0x78c1b387790d5e 0x1cdc38780eb0ada 0x4840bd80b3094e)) (q (w 0x7dc4d98a310b72 0x25406a80d109f6 0xadc005856f050e 0x17c0d483931312) (w 0x229203fc0230052 0x1abc16686551232 0x226c5c3822309a2 0xc0c36a864b1056)))) (q (q (q (w 0x8c143809500fe 0xe4c4c481a90016 0xadc014856f00be 0xa3c130838a80ff) (w 0x88418381b90ef2 0x1abc3da817b1426 0x28fc04082f7110e 0x8c092891713ea)) (q (w 0x26cc1c989890352 0xadc014856f03ee 0x8d41fb8db28103 0x23a446988c3109e) (w 0x25448c80fc812b 0x1abc36c86fd059a 0x9d413783ed0736 0x32c06881bf0446))) (q (q (w 0x10cc0bf86d50c96 0xadc03f80810606 0xc840d4800b0b72 0x26240c4871d0cc6) (w 0x1fe02f83931462 0x216c697807918c9 0x5cc0898a9b050e 0x13a405740798352)) (q (w 0x300403d83a08103 0x124c435808107d6 0x14b4066812f004e 0x15c1fe828710be) (w 0x5fc42d87ab0096 0x1e418185b70866 0x1c9433187070e3a 0x16e42b786890312))))) (q (q (q (q (w 0x209c43080290352 0x2c03f802310d2 0x15bc06e402780be 0x6a4214804080bf) (w 0x43c1b3405f80be 0x17c005407983c6 0x10a005c0270052 0x6a40478089054a)) (q (w 0x3540cb82b70082 0x2624005801d025e 0x8c01380150726 0x18f404982f48017) (w 0xa24145822103b6 0x4ba013c3931312 0xbda020c01501a6 0xe4c4c4834f1a6e))) (q (q (w 0x11041e585068087 0x50426f8c650256 0x1c9443b8871029e 0x21fc0c487070642) (w 0x32c06883a102f6 0xeca02fc82910ae 0x21ec21e814b079a 0x8ac2be407b90fa)) (q (w 0x3ac00185030392 0x1ec177860f0c26 0x1c3437b805f086a 0x34406580050816) (w 0x21ec414887701aa 0xe4c518873d10ae 0x62a001c87d131e 0x184c2be85bf0572)))) (q (q (q (w 0x144c28a847507de 0x53c63288750a36 0xc84392885710e2 0xb1c3a683931462) (w 0xd3c01a898f10fe 0x2c43d887d0046 0x13a431340058052 0x1ab427f851d0252)) (q (w 0x1741f681f11342 0x21d424180250ee6 0xd400284350066 0x21dc4c78003069e) (w 0x1c9443e887b1052 0x8c1c98a310642 0x9ac005887f0052 0x1a4444040038226))) (q (q (w 0x126c5e584d107d2 0x21dc43884df18ca 0xc84392887d1052 0x10cc43f82c70e9a) (w 0x263c01188570006 0x11a002c00b0052 0x161a023c43d0746 0x88416283db073e)) (q (w 0x77c145828d01e6 0x21dc002804703b6 0x21fc43e887b1052 0x10cc06580d1016e) (w 0x12c42b86e5025e 0x624331800302fe 0xe01480230016 0x34406581a10765))))))) (q (q (q (q (q (q (w 0x11f4440400581aa 0x78c1c9873d10fa 0xa443d802310ae 0x2c43f80030352) (w 0x11e02088828007 0x21fc001805f9102 0x215c43d882910ee 0xe014800b0046)) (q (w 0x1de4124839f045d 0x32c068817b06ce 0x2040028a0680f7 0x10d444083930e7a) (w 0x21fc014887b1052 0x1fe005802310ae 0xe8444080ff00e5 0x21dc03f887100e7))) (q (q (w 0xc2dc887b1052 0x34401483210e4a 0x2c01188570196 0xc843ac808a80ff) (w 0x22426883e88113 0x20417d849d0c2e 0x20a443b88811b7a 0x1ddc43f85b910f6)) (q (w 0xbb400180290642 0x8c005885700fe 0x174006888080ff 0x21ec41488830d5a) (w 0x21d4012826b0e4a 0xc0258113028a 0xc841a78433086a 0x2c42b802910fe)))) (q (q (q (w 0x280a006c07f0046 0xbd41fe83071c2e 0x340d481e300a2 0x21ec0b981450582) (w 0x198c2b7800310ae 0x44c1c989890312 0x1fc219834f0096 0x3601480230016)) (q (w 0xa9402182b900e5 0x155c08381a90f5a 0xd3c00688711b7e 0x20a443b817300fe) (w 0xc2dc885710f6 0x62433183210e4a 0xe01480230016 0x215c414887700bd))) (q (q (w 0xa443f887b0046 0x229a001c00b0006 0x642005c899010a 0x36001880d14a2) (w 0x19941c08307012d 0xa62ea82b703ee 0x20542e384531719 0x45a021c8230066)) (q (w 0xe4c51883210f0e 0x3c1d040519042 0xcbc1f582f10702 0x2acc310862f08c2) (w 0x1434093898b0b8e 0xe0c028881519fa 0x208c0408043103a 0x205c4038821103e))))) (q (q (q (q (w 0xc089800d1836 0x1b140c48987086a 0x1d4190878703ee 0x3e28d84aa801b) (w 0x3092021c063150d 0x2bf42e383ef08a6 0x1c7400188151046 0x146019800d0312)) (q (w 0x148407688970219 0x7fa02ec8751106 0x24141a68221060e 0x17e2b786d50c96) (w 0x172013c2a5004d 0x1b140c4898700be 0x19c019800d03ee 0x17e028865f016e))) (q (q (w 0x18e43a80f50131 0xc1c1c582a7018d 0x192c482834d0442 0x2dc02f80630daa) (w 0xcc028865f00ce 0x17e00681f70d8a 0x306a010c0270041 0x14602880638276)) (q (w 0x207c039ca550a19 0x6244c3805c80eb 0x197c03380b70042 0x17c003805100ea) (w 0x7a006c003001a 0x6244c383290e22 0x121c35688e0803f 0x3362010c1e307b2)))) (q (q (q (w 0x7e461801f06e6 0x22cc26e86ad0f81 0x2602028c1d109e6 0x33642f7405d94c6) (w 0x26041658abb00bf 0x261c02880c880eb 0x1ab443f40518312 0x1fe43a87ad1106)) (q (w 0x1f0c279856511d5 0x207c3568822810b 0x2b5a044c8150f4a 0x65401082f7016e) (w 0x1b1401182390352 0x224190875903ee 0x22e0018189130e 0x22a028c051025d))) (q (q (w 0x261c03f82b70ade 0x135c0e8408b8312 0x224045801f01c6 0x7e0018189130e) (w 0x6540c8802101e1 0x15c428f82110226 0x7c00380750352 0x8c03f808900a2)) (q (w 0x26cc0c489870006 0x34190875903ee 0xc63d400d8066 0x36011800d003f) (w 0x2c52028c023003d 0x167c185830f0886 0x208c41089930d22 0x1d643bb84ab0936)))))) (q (q (q (q (q (w 0x1a241e085450e4a 0x2034408881b103e 0x3a03ac003100e 0x3e0a9830105b6) (w 0x249a03ac00d00ea 0xc044c0230782 0x23e542831e8117 0x4b2049c9eb09bd)) (q (w 0x15bc04740958282 0x1d600680750116 0x29542648bc10c1d 0x2042558a311046) (w 0x207c1e082b70726 0xc40b880d1042 0x4ec0c7408b8b0a 0x16e4007808a812f))) (q (q (w 0x96a007c00d00ea 0x1c203ac13b081a 0x9c464d40718782 0x3643c9806f0efe) (w 0x261c037cb5d016e 0x3404480950312 0x23aa045c00f0006 0x35a426e815b0a8a)) (q (w 0x1c9204cc0db14e2 0x4bc05280990d12 0x3e006800f0116 0x15b439b8b970141) (w 0x183c1aa8475025e 0x185c0778a690bbe 0x7dc36282b70b0a 0x14a045c3931462)))) (q (q (q (w 0x12541944053856e 0x15b439a84c907ba 0x1a4452a8a690c1e 0xe4c51888171042) (w 0x6244c3882301ee 0x186c2ee865a8143 0x183c24d8b1507d6 0x167c04085a71796)) (q (w 0xadc507854518ca 0x204440d881f1042 0x261c40b8807101a 0x1cf419087590312) (w 0xb1c3a683931462 0x24c06c80968147 0x2a24025897c812f 0x21d443881410126))) (q (q (w 0x227c13988a4814b 0x23fc03c851e8153 0x5bc05b81a90096 0x4ec5ae82ab0322) (w 0xadc1dc80a90a8a 0x28c40fb86c5012e 0xc00380a30726 0x37c402588f280f3)) (q (w 0x116c26e883f0a9a 0xadc1dc80a90a8a 0x1e409780bf01b6 0x28c40c489870e0e) (w 0xc00380a30726 0x254037812e80f3 0xc05180790132 0x340c48987000e))))) (q (q (q (q (w 0x4ec0b74079801e 0x203404980bf014a 0x1b8c30340938006 0x1c1c40a84e304ee) (w 0x208a04ac8170312 0x146c04a8af105f2 0x20842a28c650102 0x261c408881f0782)) (q (w 0x16141c98a310312 0x28da04ac4b5056e 0x4ec35381910922 0x1bc0118b5d0556) (w 0x1c5c2b88003012a 0x1c1c03c8093130e 0x3400780070312 0x2560a982da80df))) (q (q (w 0x76c2464097817a 0x116c07c80cf05ee 0x62438381570a8a 0xc843ac81f70d8a) (w 0x14ac47889968147 0xc2c3c1869101ee 0xb8447488eb061e 0x36c04c80970146)) (q (w 0xadc037812f00e2 0x15c400380030126 0x1ddc0c489870e0e 0x3c00683210f0e) (w 0x36011801f00f2 0x3002007c5c710bd 0x544296846308f6 0x1f9c613876b1346)))) (q (q (q (w 0x7e0c4871d102e 0x6dc3d28d1b0ac9 0x6244c3801f036a 0x20342dc8435001a) (w 0xcc0018815103e 0x342429f8084803f 0x53402a8189130e 0x6c40d782870ade)) (q (w 0x1be006801f0356 0x1c63e1853d0f69 0x119c475853d1181 0xcec03f82b700e2) (w 0x7dc25589870cca 0x1bc038ccd90312 0x3400f81ab0362 0x1be2998c62803f))) (q (q (w 0x196c1a883090239 0x81c14b84cb0352 0x15941ea828f1412 0x1e9420b84571342) (w 0x1f1c03787e7036e 0x1e1c41183830e06 0x261c36286650eb2 0x207c0c481f70642)) (q (w 0xc40b8807101a 0x1ba00fc01f001a 0xcc038406f8bb2 0x3400f81ab0362) (w 0x208c3818d1a803f 0x15140c48987001a 0x7c0018811103e 0x1540538dee80e3)))))))) (q (q (q (q (q (q (q (w 0x7942558df31bee 0x6c416d81ab035e 0x3600f800d00e2 0x1f1c4108d1b0ac1) (w 0x151c0198cd8803f 0x15f2038c189130e 0x28c4309847514ca 0xce43da40798726)) (q (w 0x238203fc7c30f46 0x21ec46f8a050892 0x24e15281a8810b 0x3504462845f0175) (w 0x25e47587c3114e 0x6a2051c23f0351 0x1940d440a5847a 0x2be4f281a880cb))) (q (q (w 0x1a9a05dcc710351 0x9ac5b340bd84d6 0x3163a981a8817f 0x6a2063c0f30351) (w 0x111c0d440c9957a 0x33e64c81a8819b 0x6a2069c26b04fd 0xa6c0d440d982ba)) (q (w 0x37651c81a881b7 0x6a206fc31b0351 0x1e2c0d440e999e6 0x3b615981a881d7) (w 0x6a2077c2810351 0xec40d4406b80d6 0x38607081a881e3 0x6a202ec05d0351)))) (q (q (q (w 0x9c0d440f38556 0x3d600a812e804f 0x205c40380411045 0xc410881b103e) (w 0x8c03540fb801a 0x1b6036866880d7 0x20a4440804710fd 0x54036404790ee)) (q (w 0xc02036c00d01f6 0x229a07ec3910a36 0x228c452882b0082 0x116c2dd41019136) (w 0x237445e88e1113e 0x5403a410391be 0x41e07d800d00eb 0x1ac6c08569011d))) (q (q (w 0xe4c39e80fb032e 0x34036810101ea 0x3d403681070206 0x2dc013406b801a) (w 0x33c03281130326 0x65c07980fa804f 0x1044604065801a 0xb6c2dd882f117a)) (q (w 0x24c064406d812e 0x35c26e80e700da 0x17403283210eee 0x3407a81970046) (w 0x176035800701f6 0xb72032c75d0d1d 0x11c43d406d8596 0x2a5c1a680b8808f))))) (q (q (q (q (w 0x6440c98113016e 0x1b144d983670096 0x21204bc22903ee 0x2ec2033c067161e) (w 0x15fc1b788bd0a36 0x19c03240858bb2 0x1541f78085113e 0x23742ec806f0b86)) (q (w 0x8a404b88df11c2 0x1e1c518874d008e 0xc841c982c70eb2 0x3ec035800700ba) (w 0x11e00680f5032e 0x16142b682b713fd 0x72c52a88f080bb 0x1cd402e85d912da))) (q (q (w 0x16ac3c38a310992 0x18419083930b52 0x205c40388110722 0x208426e8823103e) (w 0x22c406405d81ea 0x20540398817100e 0x2084411805d0066 0x34001880d103e)) (q (w 0x3f44384003808e 0x1b2023c87f0066 0xc006819700c6 0x4c4025804880bb) (w 0x146c2998055161e 0x1c1c02e887106de 0x65c02380070312 0x3400a89530006)))) (q (q (q (w 0x11e441887f1102 0x197c08980b704cd 0xe44438806d1836 0x220c02388750a42) (w 0x540cb895310fe 0x11e001800d01ea 0x229c25f8afb0721 0x1f0a024c8eb09e6)) (q (w 0x1a02ec19702a6 0x18e001800d00ea 0x1260c780b70091 0x4c402a81a300b9) (w 0x3d400a81970092 0x4c4018825a8093 0xc0cb8015161e 0x2542ae4031801a))) (q (q (w 0x154037853311d2 0xc02380490062 0x26a41908787032e 0x3407a80330726) (w 0x336408f403180c6 0xc46282cb00aa 0xc400680f5008e 0x17616580028093)) (q (w 0x19141fd83d71835 0x15466c81a306ae 0xc843c3804900ba 0x11c001800d032e) (w 0x15a402940498062 0x65c1c98a31011e 0x11c001800d01ea 0x6a029c0070062)))))) (q (q (q (q (q (w 0x293405b804b0052 0xc0cb8b5d01d2 0x7dc4d985b9008e 0x23aa00dc00d00a6) (w 0x15741c883870672 0x1fc0138c9309ba 0x15466c800b0346 0x11c00181970036)) (q (w 0x199419087870b72 0x14c163871b03ee 0x3407a80310092 0x15d4307400380a2) (w 0x101c12d400b8af6 0x6e17288dc801b 0x21b2013c5e1132d 0xcac001400f801e))) (q (q (w 0xc2b780ea8053 0x10ec08a85068063 0x294001404798ca 0x237c24288ec8093) (w 0x14e06d8c9c80a3 0x21b4411883b008d 0x10c42be8b390af2 0x1c942b583db090a)) (q (w 0x24d40fb894b0642 0x11e04083990ea2 0x17647080a7113d 0x10dc08a4047808e) (w 0x6c07f85890afa 0x233c451881f11d6 0x1c940238869106e 0x11e0fb894b0642)))) (q (q (q (w 0xa031c05111d1 0x26c1154065928a 0xfc025817f069e 0x76c009828f0492) (w 0x11f459c8a431502 0xc843ac856b0b3e 0xe6449a81f71296 0x4e023805d0052)) (q (w 0x9a01fc0530005 0x169c1588a8309ca 0x1e0c07b86910f22 0x2374475801b0772) (w 0x1c9400988691146 0xe6449a83210f0e 0x3192009c3931462 0x4c45288e91be2))) (q (q (w 0xcc0328055007e 0x1241908725000e 0x121441140278062 0x14e1b080028063) (w 0xa02ec2430005 0x4fc00140678146 0x1b609b800280d7 0xa037c1390005)) (q (w 0xd9400140758266 0x2161a2800280ff 0xa045c3490005 0x8dc001408f868e) (w 0x25e5ee8002812b 0xa051c0af0005 0x2ec00140a588f2 0x2e60628002815f))))) (q (q (q (q (w 0xa05dc92b0005 0x33400140c58f2e 0x336014812a8193 0xa067c6c10005) (w 0xb5400140d7905a 0x39e5ff800281b7 0xa074cb710005 0x2d0c00140eb9322)) (q (w 0x36606c800281e7 0xa01ec03d0005 0x2f64001403b8076 0x3ee1d5800281ef) (w 0xa07ec5b50005 0x6400140df81be 0x3b607680028033 0xa07fcc690005))) (q (q (w 0xea400140ef81de 0x41e0ba80028207 0xa078c0f10005 0xa40704003938a) (w 0xa6014807a81c3 0x27404f89ef0c25 0x5c3f6407b8196 0x9a00bc86b10da)) (q (w 0x107445240278046 0x26e426e882111be 0x1f0a04ec12f097a 0x238204fcd97173a) (w 0x84c04f88bd0306 0x2194242886c813f 0xf4c13188e08213 0xfc4272841f0bb2)))) (q (q (q (w 0x2a42a28c650102 0xc8439283b90016 0xe4c51883990ea2 0x6dc3c940a980c6) (w 0x3ac02a410b836a 0x3e607c889a81d7 0x2302007cd29001d 0x244177838908fa)) (q (w 0x11c0978e030152 0x3c04c81110866 0x44c003808900c6 0x1c74190872501da) (w 0xe643a889350312 0x19c11080df004e 0x24c04f811a801f 0x1fc0858103051e))) (q (q (w 0x1d64392801300aa 0x3192009c3210f0e 0x4c47488a51ad2 0x1c9408980070112) (w 0x15bc542800f0642 0x3e01380ed01be 0x2a1444c82a11181 0x1c5c04e856f0902)) (q (w 0x3d41cc89350312 0x9c06f800f002a 0x13c21f400f81da 0x1c9422d854518ca) (w 0x1d440c487070642 0xc843ac80f90732 0x9e70183e48027 0xe9a007c023001d))))))) (q (q (q (q (q (q (w 0x11e1a1857302f6 0xc843928099025d 0x3e078800e809f 0xc640d80311039) (w 0x22f44628485117d 0x42443440679182 0xc440f409990ce 0x21b42e088688063)) (q (w 0x238204ec86b10ce 0x9c4a188db0a4a 0xd34047409f80ce 0x5fc00484328153) (w 0x2392004c1890cc6 0x3542e2405180a2 0xddc21389b90902 0x37e0c48717025e))) (q (q (w 0xb6c2a9810b19b1 0x21b4058885a81db 0x208c29483428163 0x1ac05740f9902a) (w 0xb6016803c8207 0x2a1401d80530e91 0xbf201dc0af005a 0x10cc05b84d5035a)) (q (w 0x123c04980c901c2 0x28c57185f3073a 0x2ec0e982d90172 0x39c04280db01f6) (w 0x44c016803b01b2 0x2bc0818a850092 0x17642948566805b 0x21a4433886d10be)))) (q (q (q (w 0x1d402a80f907c6 0x3c0778211025e 0x15c402480af0226 0x349a01dc103005a) (w 0x1e4c122832509ae 0x24c06380ed05b6 0x37405b8189130e 0x5fc097804b01ca)) (q (w 0x44c0078433061a 0x40c2b88049015e 0xec0c4871d0cc6 0x1d43f3400f805a) (w 0x205440888230002 0x40c01d800f103a 0x60578113005a 0x2bc0008075007d))) (q (q (w 0x17a000c0f10046 0x24bc23f8033002a 0x3e15f808f00fe 0x1702010c021147d) (w 0xd9c46d88e10152 0x9c1e2805b00a2 0xafc02e80990062 0x3e00782210002)) (q (w 0x23844738adf1b75 0x3e00780f6804f 0x5fa013c02710d9 0x198c059834f0052) (w 0xa61cc899d0312 0xb6158830b05e1 0xe7c2d385770395 0x344112856b1b76))))) (q (q (q (q (w 0x2cc1b3802900f6 0xe6449a899d069e 0x26240f1802d1462 0x120c24440298726) (w 0x16bc3a187470e16 0x18d42d6849507aa 0x77417682ef06f2 0x34430b83210eee)) (q (w 0xc3c10386348077 0xb413d827d06ba 0x178418a402d8076 0xd741b383db006a) (w 0x125c20c83dc806b 0x17fc2b387350b52 0xa442f2856d0c02 0x185c53481050c1e))) (q (q (w 0x2c4c483210eb2 0x3fa005c3931462 0x3fa01dc00f00ba 0x1214003403d8442) (w 0xe6449a8027007a 0xae402b8034807f 0x238c1dc80290b4e 0x233c47488eb0036)) (q (w 0x24d4162803f106e 0xa61c98a310732 0xfbc28a84b100cd 0x17641cc87510b86) (w 0x238446d8b9d0a36 0xf4190878711ba 0x12014c02911be 0x150c40e4005879a)))) (q (q (q (w 0x24d4014881b103e 0x88404540298732 0xec01480530132 0x9e2014c00f0002) (w 0x27a01ac399133a 0x34c01880d5125e 0x3c0e980ff0442 0xa400e80f5002a)) (q (w 0x401d81890e2e 0x3c2b78a84801f 0x4bc03580908053 0x44c0c486630dca) (w 0x29fc002858a8077 0xe6449a88370036 0x168c1ae400583c6 0x11f40318c310aee))) (q (q (w 0x9c003856b1b76 0xc0c1cc8935000a 0xe4c518807b0012 0xec0f181130866) (w 0x16000800f0052 0x1de42fd84c90aa5 0x12a41e68189130e 0xc411281cb03c6)) (q (w 0x208c5078c31102e 0x168c40383931462 0x24d440e8dbb103e 0x1440d80290732) (w 0x133422540078002 0xfbc003804b04de 0x1d4440f803115ee 0xe8c4118a0f0732)))))) (q (q (q (q (q (w 0x78c014881d0952 0x2600080051036 0x204440f8087000d 0x283c1cc87510012) (w 0xa440e84a91046 0x4002881b03c6 0xfbc026858e800b 0x2bdc13a826f0c02)) (q (w 0x1d6443480990bb2 0x1d341c9873d0642 0x219c43289ef058e 0x5fc42d886d0096) (w 0x252c002880b0606 0x3c014811303ee 0x1b940fd40058002 0x1e0fb894b0866))) (q (q (w 0x2a004c05d0149 0x6e1bc830b05d2 0x5fc013c1130011 0x3ca014c1f71296) (w 0xab400c4031855a 0x2241e080a10366 0x1614014803b9022 0x316a014c0050b72)) (q (w 0x229c079808f1be6 0xe04185800a807b 0x5f4089803d055a 0x624331882b0b72) (w 0x2e45383210f0e 0x11427280391131 0x1f4c005817b0036 0x16e42c2808114a6)))) (q (q (q (w 0x229c19087771056 0x354005401b80b6 0x161453c801b025e 0x16c45284eb000a) (w 0xea005c0290002 0x2c00285b90b0a 0x16b430d873e8017 0xa4c14882ef00f2)) (q (w 0x88423a803504fa 0x26cc01580a51586 0x2d405b800103ee 0x239c47588ed0fca) (w 0x6e06880c10196 0x4e05380130199 0x32c0fb89b30166 0x198c0bf834f01a2))) (q (q (w 0xb2014c0010312 0x233c47188e90f06 0x1ddc362801b0052 0x26cc05985850642) (w 0xd3c06880cb03ee 0x5fc0898bbd025e 0x6e00081890cc6 0x1fcc014c1b5020d)) (q (w 0x190c28d8149069a 0x13ac45287d30ace 0x44c00d88a71c06 0x198c1a7817f0182) (w 0x6e19087870312 0x5243f981b7020d 0x146c0008a670226 0x204265402b869a))))) (q (q (q (q (w 0xac21980cb0742 0x20ac44d8a7900ae 0xc843c384eb0c86 0x229c4528e030ace) (w 0x2c002801b00b6 0x138c567401b8002 0x2b3c5dc81b28057 0x624383802b0782)) (q (w 0x11ac28d8811103e 0x2c40e881f14aa 0x41a005c01b1046 0x1fc0db802b80da) (w 0x319404481b30a36 0x261c40f88110782 0x6c0058a670312 0xc4038400b8002))) (q (q (w 0x11d42b484d70c26 0x44c581821101c6 0x2ef40bf80b7025e 0x28c40c48663069e) (w 0x135c034401b8726 0x7b40d0402d81c6 0xf2c25b8025076a 0x28c404180df084e)) (q (w 0xb4012c12f0726 0x1c089817b028a 0x15c02584350b0a 0x14000800b0036) (w 0x16140198024805b 0x1c0bd8057086a 0xb42b882110096 0x4002800b0036)))) (q (q (q (w 0x23142798444800f 0x205402189328037 0x38c26b837b048a 0xcc0054025877e) (w 0x20540568820805b 0x2c0128813005a 0x2e00380051046 0x2a0c381802b0fcd)) (q (w 0x146c00fc0c5003e 0x1e1c3928a5508d6 0xe0c03988230642 0x208c005881d103e) (w 0x2f0c3f64007800e 0x319429983ef0a36 0x2e3988709159e 0x442d80270605))) (q (q (w 0x1c1c0088872804b 0x5fc04d81890026 0x34a4005894b0f42 0x21a4000885b104e) (w 0x34a40aa899e8017 0x2c42f80b1025e 0x216c43680c310d2 0x202c0008d2f004a)) (q (w 0x3004282400b800e 0x12041e7846109b2 0x217c2e3852106f6 0x1c7421a88610066) (w 0x2c071812f0312 0x1c43680c3000a 0x146c01440118b72 0x164388806d00fa))))))))) (q (q (q (q (q (w 0x2744358017069a 0x4bc0c489871016 0x11a009c0c301c6 0x764290821d08c2) (w 0x1614009885f0b8e 0x10d443088271016 0x4bc43481890cc6 0x4443680c301c6)) (q (w 0x1c002800b10d2 0x172412d40058046 0xbdc04681db17aa 0x19403f82ad020e) (w 0x540cb806d0032 0x7406a80ab003a 0x1407a81f70d8a 0x10b46c18054800f))) (q (q (w 0xc1c067400b81ea 0xd41c088ab051e 0x3ac0798221055a 0x35402d85cb0226) (w 0xe4c51881890cc6 0x460ce814301ea 0x13ac44c8a7101f9 0x2c03f80f50022)) (q (w 0x1c5c00e80d50036 0x5407a81890e3a 0x400280070017 0x4604a80d2800f) (w 0x1c00a80ab00ca 0x140058001000a 0x40444f40078002 0x7406a8a6100b6)))) (q (q (q (w 0x44c000800501ea 0x1e0118007001e 0x32005c0ab0009 0x360368005002a) (w 0x34009c5710179 0x1fc083808d0776 0x65c000800b00da 0x1e0038023000a)) (q (w 0x1c007806d0155 0xd0a003c0050046 0x10b466c80550232 0x1fc04b400b81ea) (w 0x8c06f83a30026 0x1400380150016 0x104461400b8002 0x102441788bd1182))) (q (q (w 0x11dc0c487170036 0x298400a83931462 0x3d4011801d01aa 0x2c011800f0226) (w 0x7a003c005000e 0x146c67e852b098e 0xde412f85ab0616 0x261c3bb878700c2)) (q (w 0x205c40381890642 0x29544118023003a 0x207c07a882109ba 0x3da002c005000e) (w 0xb6c2554007805e 0x3a40c8851b0362 0x140528037005e 0x360d88a4a8017))))) (q (q (q (w 0x340c489870f25 0x2e002816f0016 0x13c00080110149 0x1403780090016) (w 0x360d88c1a8017 0x1dc3ae858d0f7d 0x8413e84ef0956 0x336419680370442)) (q (w 0x6244c380d701ee 0xe4c39e81f71366 0x1400680230002 0x15c405f80330016) (w 0x2c00480230002 0x403780048003 0xc7423980028003 0x1400580010046))) (w 0x1a000c00500de 0x65c00281910046 0x2806f0002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h48 h55 h57 h59 h61 h67 h69 h95 h96 h97 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u121 := (R u57 Z2912 57)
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
  have good : Claims4 f s2514915 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3957 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z972 18),Z1886,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z389,(R Z4063 u124 124),Z389,Z389⟩,Z1161,(R u57 Z2076 57),Z3462⟩,⟨Z606,(R (R Z1390 u95 95) u123 123),Z2285,Z3680⟩,⟨Z749,(R u128 (R u96 Z1647 96) 128),(R u98 (R u82 Z2586 82) 98),Z3863⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z3979 u124 124),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1023,(R u34 Z1924 34),Z2977⟩,⟨⟨(R u1 Z424 1),Z4109,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1211,(R u34 Z2135 34),Z3521⟩,⟨Z630,(R u96 Z1426 96),(R u48 Z2332 48),Z3749⟩,⟨(R u48 Z790 48),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2653,Z3895⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4020,(R u69 Z282 69),(R u69 Z282 69)⟩,(R u69 Z1065 69),(R Z1983 u55 55),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z518,(R Z4129 u120 120),Z518,Z518⟩,(R (R (R Z1286 u73 73) u81 81) u121 121),(R Z2195 u59 59),Z3577⟩,⟨(R Z667 u73 73),Z1490,(R u63 (R u48 Z2388 48) 63),Z3791⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1794 u67 67) u97 97),(R (R Z2722 u55 55) u61 61),(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4042,(R u69 Z329 69),(R u69 Z329 69)⟩,(R u82 Z1115 82),(R u48 Z2025 48),Z3335⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z4157 u126 126),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1337,Z2231,Z3610⟩,⟨Z715,(R u96 Z1527 96),(R (R u48 Z2458 48) u64 64),Z3830⟩,⟨Z934,(R u98 Z1836 98),Z2762,(R Z3936 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3963,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z985 18),(R u69 Z1893 69),(R u57 Z2922 57)⟩,⟨⟨Z399,Z4083,Z399,Z399⟩,(R (R Z1179 u95 95) u119 119),Z2086,Z3467⟩,⟨Z613,Z1397,(R Z2300 u61 61),Z3688⟩,⟨Z755,(R u128 (R u96 Z1652 96) 128),(R (R Z2615 u55 55) u59 59),Z3874⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z3985,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1038,(R u98 Z1942 98),(R (R (R Z3012 u121 121) u124 124) u126 126)⟩,⟨⟨Z471,Z4114,Z471,Z471⟩,(R u96 Z1225 96),(R u98 Z2152 98),Z3539⟩,⟨(R Z639 u5 5),(R Z1444 u124 124),Z2339,Z3760⟩,⟨Z805,Z1754,Z2664,Z3900⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4026,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1077 18),(R (R Z2005 u111 111) u119 119),(R u63 Z3246 63)⟩,⟨⟨Z522,Z4142,Z522,Z522⟩,(R u18 Z1293 18),Z2205,Z3582⟩,⟨Z681,(R (R Z1497 u95 95) u125 125),(R u63 Z2396 63),Z3800⟩,⟨(R u18 Z894 18),(R u34 Z1800 34),Z2745,Z3920⟩⟩,⟨⟨⟨Z336,(R Z4046 u120 120),Z336,Z336⟩,Z1126,Z2041,Z3385⟩,⟨⟨Z587,(R (R Z4163 u120 120) u124 124),Z587,Z587⟩,Z1344,(R u48 Z2240 48),Z3632⟩,⟨Z719,(R u96 Z1538 96),Z2488,Z3835⟩,⟨Z940,(R u98 Z1840 98),Z2776,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3969,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1000 82),Z1905,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z403,(R Z4095 u120 120),Z403,Z403⟩,Z1186,(R (R (R Z2116 u73 73) u97 97) u121 121),Z3493⟩,⟨Z617,Z1404,(R Z2324 u111 111),Z3716⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z2636,Z3878⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4002,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,Z1051,(R u98 Z1950 98),Z3091⟩,⟨⟨Z498,Z4119,Z498,Z498⟩,(R u57 Z1239 57),(R u98 Z2160 98),Z3545⟩,⟨Z648,Z1455,(R u48 Z2344 48),Z3764⟩,⟨(R u96 Z811 96),Z1766,Z2671,Z3906⟩⟩,⟨⟨⟨Z308,(R Z4030 u120 120),Z308,Z308⟩,(R u18 Z1089 18),(R (R Z2010 u111 111) u119 119),Z3319⟩,⟨⟨Z529,(R Z4146 u120 120),Z529,Z529⟩,(R u18 Z1306 18),(R Z2220 u123 123),Z3589⟩,⟨Z695,Z1507,(R u63 Z2402 63),Z3806⟩,⟨(R u82 Z909 82),(R u34 Z1811 34),(R (R Z2750 u119 119) u125 125),Z3926⟩⟩,⟨⟨⟨Z346,Z4053,Z346,Z346⟩,Z1135,(R (R Z2062 u112 112) u120 120),Z3434⟩,⟨Z593,(R Z1363 u59 59),Z2258,Z3639⟩,⟨Z723,(R u63 Z1568 63),(R (R (R Z2539 u81 81) u97 97) u121 121),Z3841⟩,⟨Z952,Z1854,(R (R Z2801 u120 120) u126 126),Z3947⟩⟩⟩,⟨⟨⟨⟨Z159,Z3974,Z159,Z159⟩,(R u82 Z1010 82),(R u34 Z1916 34),(R u57 Z2968 57)⟩,⟨⟨(R u1 Z411 1),Z4104,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1201,(R u34 Z2125 34),Z3500⟩,⟨Z622,(R Z1420 u32 32),(R (R Z2328 u111 111) u125 125),Z3733⟩,⟨(R u48 Z781 48),(R u98 Z1735 98),(R (R Z2645 u119 119) u123 123),Z3883⟩⟩,⟨⟨⟨(R u69 Z244 69),(R Z4013 u124 124),(R u69 Z244 69),(R u69 Z244 69)⟩,Z1058,Z1965,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z513,Z4125,Z513,Z513⟩,(R u57 Z1251 57),Z2174,Z3566⟩,⟨(R u69 Z658 69),(R Z1471 u61 61),Z2364,Z3784⟩,⟨(R u96 Z820 96),Z1777,Z2700,Z3911⟩⟩,⟨⟨⟨Z318,Z4036,Z318,Z318⟩,(R u82 Z1108 82),(R u48 Z2016 48),Z3327⟩,⟨⟨Z545,(R Z4152 u126 126),Z545,Z545⟩,(R u82 Z1322 82),(R u48 Z2224 48),Z3598⟩,⟨Z705,Z1519,(R u48 Z2448 48),Z3826⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1826 98),Z2755,Z3932⟩⟩,⟨⟨⟨Z365,Z4058,Z365,Z365⟩,(R Z1153 u55 55),(R u57 Z2067 57),Z3452⟩,⟨Z600,Z1369,(R (R Z2275 u112 112) u124 124),Z3651⟩,⟨Z729,(R u63 Z1573 63),(R u34 (R u18 Z2560 18) 34),Z3859⟩,⟨(R (R Z967 u67 67) u81 81),(R Z1877 u5 5),Z2875,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3959 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z974 18),(R u69 Z1887 69),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z391,(R Z4064 u126 126),Z391,Z391⟩,(R Z1176 u95 95),Z2077,Z3463⟩,⟨Z607,(R (R Z1392 u95 95) u123 123),Z2294,Z3682⟩,⟨Z750,(R u128 (R u96 Z1648 96) 128),(R u98 (R u82 Z2587 82) 98),Z3866⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z3980 u126 126),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1025,(R u98 Z1932 98),Z2978⟩,⟨⟨(R u1 Z426 1),(R Z4110 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u96 Z1213 96),(R u34 Z2137 34),Z3524⟩,⟨Z631,Z1428,(R u48 Z2333 48),Z3756⟩,⟨(R u48 Z792 48),Z1746,Z2654,Z3896⟩⟩,⟨⟨⟨Z287,Z4022,Z287,Z287⟩,(R u69 Z1069 69),(R Z1984 u55 55),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z519,(R Z4131 u124 124),Z519,Z519⟩,(R (R (R Z1287 u73 73) u81 81) u121 121),(R Z2196 u59 59),Z3578⟩,⟨Z671,(R Z1494 u95 95),(R u63 (R u48 Z2390 48) 63),Z3793⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1795 u67 67) u97 97),(R (R Z2724 u55 55) u61 61),(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4043,(R u69 Z330 69),(R u69 Z330 69)⟩,(R u82 Z1119 82),(R u48 Z2028 48),Z3337⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z4158 u120 120),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1341,Z2233,Z3612⟩,⟨Z716,(R u96 Z1528 96),(R (R u48 Z2459 48) u64 64),Z3831⟩,⟨Z935,(R u98 Z1837 98),Z2767,(R Z3938 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3964,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z997 82),(R u69 Z1894 69),(R u57 Z2932 57)⟩,⟨⟨Z400,Z4088,Z400,Z400⟩,(R (R Z1180 u95 95) u119 119),Z2091,Z3488⟩,⟨Z614,Z1398,(R Z2302 u61 61),Z3697⟩,⟨Z761,(R u96 (R Z1653 u95 95) 96),(R (R Z2616 u55 55) u59 59),Z3875⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z3993,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R Z1044 u5 5),(R u98 Z1943 98),Z3085⟩,⟨⟨Z472,Z4116,Z472,Z472⟩,(R Z1231 u120 120),(R u98 Z2154 98),Z3540⟩,⟨(R Z643 u5 5),Z1447,(R u48 Z2341 48),Z3761⟩,⟨(R u96 Z806 96),Z1763,Z2665,Z3901⟩⟩,⟨⟨⟨Z300,Z4027,Z300,Z300⟩,(R u18 Z1081 18),(R Z2006 u111 111),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z524,Z4143,Z524,Z524⟩,(R u18 Z1297 18),Z2211,Z3585⟩,⟨Z692,(R (R Z1499 u95 95) u125 125),(R u63 Z2398 63),Z3801⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125),Z3922⟩⟩,⟨⟨⟨(R u69 Z340 69),(R Z4048 u124 124),(R u69 Z340 69),(R u69 Z340 69)⟩,Z1129,Z2044,Z3399⟩,⟨⟨Z588,(R (R Z4164 u120 120) u126 126),Z588,Z588⟩,Z1346,(R u48 Z2241 48),Z3633⟩,⟨Z720,(R u96 Z1540 96),(R u57 Z2499 57),Z3837⟩,⟨Z941,(R u98 Z1841 98),Z2778,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3970,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1007 82),(R u34 Z1906 34),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z404,(R Z4099 u124 124),Z404,Z404⟩,Z1189,Z2117,Z3495⟩,⟨Z618,Z1410,(R (R Z2325 u111 111) u125 125),Z3718⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),(R (R Z2641 u119 119) u123 123),Z3880⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4005,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R u69 Z1052 69),Z1955,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z4120 u120 120),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u57 Z1242 57),(R u98 Z2161 98),Z3546⟩,⟨(R u69 Z652 69),Z1464,(R u48 Z2345 48),Z3765⟩,⟨Z814,Z1768,Z2683,Z3907⟩⟩,⟨⟨⟨Z309,(R Z4032 u124 124),Z309,Z309⟩,(R u18 Z1094 18),Z2011,Z3321⟩,⟨⟨Z530,(R Z4149 u124 124),Z530,Z530⟩,Z1311,(R (R Z2221 u111 111) u123 123),Z3591⟩,⟨Z697,Z1508,(R u48 Z2436 48),Z3813⟩,⟨(R u82 Z910 82),(R u34 Z1812 34),(R Z2751 u125 125),Z3928⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4054,(R Z351 u67 67),(R Z351 u67 67)⟩,Z1137,(R (R Z2063 u112 112) u120 120),Z3437⟩,⟨Z594,(R Z1364 u59 59),(R (R Z2270 u112 112) u124 124),Z3641⟩,⟨Z724,(R u63 Z1569 63),Z2541,Z3848⟩,⟨Z961,Z1866,(R (R Z2805 u120 120) u126 126),Z3949⟩⟩⟩,⟨⟨⟨⟨Z184,Z3975,Z184,Z184⟩,(R u82 Z1011 82),(R u34 Z1917 34),(R u57 Z2969 57)⟩,⟨⟨(R u1 Z417 1),Z4106,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1203 u32 32),(R u34 Z2128 34),Z3505⟩,⟨Z624,(R u96 Z1421 96),Z2329,Z3735⟩,⟨(R u48 Z784 48),(R u98 Z1736 98),(R (R Z2646 u119 119) u123 123),Z3884⟩⟩,⟨⟨⟨(R u69 Z275 69),(R Z4015 u126 126),(R u69 Z275 69),(R u69 Z275 69)⟩,(R u69 Z1059 69),Z1971,Z3194⟩,⟨⟨Z515,Z4126,Z515,Z515⟩,Z1256,Z2179,Z3572⟩,⟨(R u69 Z659 69),(R Z1473 u61 61),(R (R Z2376 u112 112) u126 126),Z3786⟩,⟨(R Z825 u112 112),Z1778,Z2706,Z3912⟩⟩,⟨⟨⟨Z320,Z4038,Z320,Z320⟩,(R u82 Z1109 82),(R u48 Z2019 48),Z3328⟩,⟨⟨Z548,Z4153,Z548,Z548⟩,(R u82 Z1325 82),(R u48 Z2228 48),Z3601⟩,⟨Z711,Z1520,(R u48 Z2450 48),Z3827⟩,⟨Z917,(R u98 Z1827 98),Z2756,Z3933⟩⟩,⟨⟨⟨Z378,Z4059,Z378,Z378⟩,(R Z1154 u55 55),(R u57 Z2070 57),Z3456⟩,⟨Z601,Z1370,Z2276,Z3661⟩,⟨Z735,(R Z1574 u32 32),(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨(R (R Z969 u67 67) u81 81),Z1880,Z2878,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z3960 u126 126),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u18 Z981 18),(R u69 Z1888 69),(R Z2885 u64 64)⟩,⟨⟨Z395,Z4079,Z395,Z395⟩,(R (R Z1177 u95 95) u119 119),(R u57 Z2080 57),Z3464⟩,⟨Z611,(R (R Z1393 u95 95) u123 123),(R Z2297 u61 61),Z3684⟩,⟨Z751,(R u128 (R u96 Z1650 96) 128),Z2594,Z3868⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z3981,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,Z1027,(R u98 Z1936 98),Z2984⟩,⟨⟨Z459,(R Z4112 u124 124),Z459,Z459⟩,(R u96 Z1216 96),(R u98 Z2145 98),Z3525⟩,⟨Z634,(R u96 Z1432 96),Z2335,Z3758⟩,⟨(R u48 Z795 48),Z1751,Z2655,Z3897⟩⟩,⟨⟨⟨Z288,Z4023,Z288,Z288⟩,(R Z1071 u81 81),Z1985,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z520,(R Z4132 u126 126),Z520,Z520⟩,Z1288,Z2198,Z3579⟩,⟨Z674,(R (R Z1495 u95 95) u125 125),(R u63 (R u48 Z2392 48) 63),Z3794⟩,⟨(R u18 Z885 18),(R (R Z1796 u67 67) u97 97),(R (R Z2726 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨Z334,Z4044,Z334,Z334⟩,(R u82 Z1120 82),(R u48 Z2029 48),Z3339⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z4160 u124 124),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1342,(R u48 Z2235 48),Z3613⟩,⟨Z717,(R u96 Z1529 96),(R (R u48 Z2460 48) u64 64),Z3832⟩,⟨Z936,(R u98 Z1838 98),Z2768,(R Z3939 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3965,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z998 82),(R u69 Z1898 69),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z401,Z4091,Z401,Z401⟩,(R (R Z1181 u95 95) u119 119),(R (R (R Z2114 u73 73) u97 97) u121 121),Z3489⟩,⟨Z615,Z1402,Z2309,Z3703⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1663 1) 34),(R (R Z2619 u55 55) u59 59),Z3876⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z3995,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R Z1046 u5 5),(R u98 Z1944 98),Z3086⟩,⟨⟨(R Z484 u2 2),Z4117,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1235,(R u98 Z2157 98),Z3542⟩,⟨(R u69 Z646 69),Z1448,(R u48 Z2342 48),Z3762⟩,⟨Z808,Z1764,Z2666,Z3902⟩⟩,⟨⟨⟨Z305,Z4028,Z305,Z305⟩,(R u18 Z1083 18),(R (R Z2008 u111 111) u119 119),Z3317⟩,⟨⟨Z525,Z4144,Z525,Z525⟩,(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),Z3586⟩,⟨Z693,Z1500,(R u63 Z2399 63),Z3803⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨(R u69 Z341 69),(R Z4049 u126 126),(R u69 Z341 69),(R u69 Z341 69)⟩,Z1130,(R (R Z2058 u112 112) u120 120),Z3412⟩,⟨⟨Z590,(R (R Z4167 u124 124) u126 126),Z590,Z590⟩,Z1349,(R u48 Z2242 48),Z3635⟩,⟨Z721,(R Z1551 u126 126),Z2511,Z3839⟩,⟨Z948,Z1850,Z2789,Z3944⟩⟩⟩,⟨⟨⟨⟨Z146,Z3971,Z146,Z146⟩,(R u82 Z1008 82),(R u34 Z1910 34),Z2965⟩,⟨⟨Z405,(R Z4101 u126 126),Z405,Z405⟩,Z1192,(R u34 Z2119 34),Z3496⟩,⟨Z619,Z1414,(R (R Z2326 u111 111) u125 125),Z3719⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1719 34),(R (R Z2642 u119 119) u123 123),Z3881⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4007,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,Z1053,Z1958,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z4122 u124 124),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1247,Z2170,Z3553⟩,⟨(R u69 Z653 69),(R Z1469 u61 61),Z2354,Z3773⟩,⟨(R u96 Z815 96),Z1769,(R (R Z2694 u120 120) u124 124),Z3908⟩⟩,⟨⟨⟨Z310,(R Z4033 u126 126),Z310,Z310⟩,(R u82 Z1103 82),(R u48 Z2013 48),Z3323⟩,⟨⟨Z531,(R Z4150 u124 124),Z531,Z531⟩,(R u82 Z1316 82),(R (R Z2222 u111 111) u123 123),Z3595⟩,⟨Z703,Z1509,(R u48 Z2440 48),Z3816⟩,⟨(R u82 Z912 82),(R u34 Z1813 34),(R (R Z2752 u119 119) u125 125),Z3929⟩⟩,⟨⟨⟨Z353,Z4055,Z353,Z353⟩,Z1141,Z2064,Z3439⟩,⟨Z595,(R Z1366 u59 59),(R (R Z2272 u112 112) u124 124),Z3642⟩,⟨Z725,(R u63 Z1571 63),(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨(R (R Z964 u67 67) u81 81),(R Z1874 u5 5),Z2871,Z3950⟩⟩⟩,⟨⟨⟨⟨Z185,Z3976,Z185,Z185⟩,(R u82 Z1012 82),(R u34 Z1918 34),(R u57 Z2971 57)⟩,⟨⟨(R u1 Z420 1),Z4107,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1208 u32 32),(R u34 Z2131 34),Z3506⟩,⟨Z625,Z1423,(R u48 Z2330 48),Z3739⟩,⟨(R u48 Z786 48),(R u98 Z1739 98),Z2647,Z3885⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4017,(R u69 Z276 69),(R u69 Z276 69)⟩,(R u69 Z1063 69),(R Z1979 u55 55),Z3195⟩,⟨⟨Z516,Z4127,Z516,Z516⟩,Z1262,(R Z2191 u59 59),Z3574⟩,⟨Z660,Z1478,(R (R Z2381 u112 112) u126 126),Z3787⟩,⟨(R u18 (R u1 Z833 1) 18),Z1780,Z2710,Z3913⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4039,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u82 Z1113 82),(R u48 Z2020 48),Z3331⟩,⟨⟨Z557,(R Z4154 u120 120),Z557,Z557⟩,(R u82 Z1328 82),(R u48 Z2229 48),Z3603⟩,⟨Z712,(R Z1521 u32 32),(R u48 Z2453 48),Z3828⟩,⟨Z922,(R u98 Z1828 98),Z2757,Z3934⟩⟩,⟨⟨⟨Z380,Z4060,Z380,Z380⟩,(R Z1155 u55 55),Z2071,Z3458⟩,⟨Z604,Z1381,Z2281,Z3665⟩,⟨Z747,(R u128 (R u96 Z1645 96) 128),(R u98 (R u82 Z2577 82) 98),Z3861⟩,⟨Z970,Z1881,(R (R Z2880 u55 55) u64 64),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z3961,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z983 18),Z1892,(R u57 Z2920 57)⟩,⟨⟨Z398,Z4081,Z398,Z398⟩,(R Z1178 u119 119),(R u57 Z2083 57),Z3465⟩,⟨Z612,Z1394,(R Z2299 u61 61),Z3686⟩,⟨Z752,(R u128 (R u96 Z1651 96) 128),Z2597,Z3873⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z3983,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,Z1032,(R u98 Z1937 98),Z2991⟩,⟨⟨Z460,(R Z4113 u126 126),Z460,Z460⟩,(R u96 Z1222 96),(R u98 Z2148 98),Z3536⟩,⟨Z637,(R u96 Z1437 96),Z2337,Z3759⟩,⟨Z804,Z1752,Z2656,Z3898⟩⟩,⟨⟨⟨Z293,Z4024,Z293,Z293⟩,Z1076,Z1991,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z521,Z4141,Z521,Z521⟩,(R u18 Z1290 18),Z2200,Z3581⟩,⟨Z677,(R (R Z1496 u95 95) u125 125),(R u63 Z2394 63),Z3799⟩,⟨(R u18 Z891 18),Z1799,Z2733,Z3919⟩⟩,⟨⟨⟨Z335,Z4045,Z335,Z335⟩,(R u82 Z1121 82),(R u48 Z2031 48),Z3341⟩,⟨⟨Z565,(R Z4161 u126 126),Z565,Z565⟩,Z1343,(R u48 Z2236 48),Z3620⟩,⟨Z718,Z1534,(R (R u48 Z2461 48) u64 64),Z3833⟩,⟨Z937,(R u98 Z1839 98),Z2773,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3967,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z999 82),(R Z1899 u97 97),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z402,Z4093,Z402,Z402⟩,Z1182,(R (R (R Z2115 u73 73) u97 97) u121 121),Z3491⟩,⟨Z616,Z1403,(R (R Z2323 u111 111) u125 125),Z3706⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),(R (R Z2620 u55 55) u59 59),Z3877⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z3997,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R Z1048 u5 5),(R u98 Z1948 98),Z3087⟩,⟨⟨Z497,Z4118,Z497,Z497⟩,Z1236,(R u98 Z2158 98),Z3543⟩,⟨Z647,Z1453,(R u48 Z2343 48),Z3763⟩,⟨(R u96 Z809 96),Z1765,Z2670,Z3904⟩⟩,⟨⟨⟨Z307,Z4029,Z307,Z307⟩,(R u18 Z1087 18),(R (R Z2009 u111 111) u119 119),Z3318⟩,⟨⟨Z528,(R Z4145 u120 120),Z528,Z528⟩,(R u18 Z1303 18),(R (R Z2219 u111 111) u123 123),Z3587⟩,⟨Z694,Z1506,(R u63 Z2401 63),Z3805⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),(R Z2749 u119 119),Z3924⟩⟩,⟨⟨⟨(R u69 Z342 69),Z4051,(R u69 Z342 69),(R u69 Z342 69)⟩,Z1132,(R (R Z2061 u112 112) u120 120),Z3432⟩,⟨Z591,Z1355,Z2253,Z3637⟩,⟨Z722,(R u63 Z1566 63),(R (R (R Z2538 u81 81) u97 97) u121 121),Z3840⟩,⟨Z950,Z1852,(R (R Z2800 u120 120) u126 126),Z3945⟩⟩⟩,⟨⟨⟨⟨Z158,Z3973,Z158,Z158⟩,(R u82 Z1009 82),(R u34 Z1911 34),(R u57 Z2966 57)⟩,⟨⟨(R u1 Z408 1),Z4103,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1198,(R u34 Z2122 34),Z3498⟩,⟨Z621,(R Z1415 u32 32),(R Z2327 u125 125),Z3722⟩,⟨Z777,(R u34 (R Z1729 u2 2) 34),(R Z2644 u123 123),Z3882⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R Z4009 u120 120),(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u69 Z1057 69),Z1962,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z512,(R Z4123 u126 126),Z512,Z512⟩,(R u57 Z1248 57),Z2172,Z3560⟩,⟨Z654,(R Z1470 u61 61),Z2362,Z3774⟩,⟨(R u96 Z817 96),Z1770,(R (R Z2699 u120 120) u124 124),Z3910⟩⟩,⟨⟨⟨Z317,Z4034,Z317,Z317⟩,(R u82 Z1107 82),Z2014,Z3325⟩,⟨⟨Z544,(R Z4151 u126 126),Z544,Z544⟩,(R u82 Z1319 82),Z2223,Z3596⟩,⟨Z704,Z1510,(R u48 Z2446 48),Z3823⟩,⟨(R u82 Z914 82),(R u34 Z1815 34),Z2753,Z3930⟩⟩,⟨⟨⟨Z363,Z4057,Z363,Z363⟩,(R Z1151 u55 55),Z2065,Z3445⟩,⟨Z599,(R Z1367 u59 59),(R (R Z2274 u112 112) u124 124),Z3644⟩,⟨Z726,(R u63 Z1572 63),(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨(R (R Z966 u67 67) u81 81),(R Z1875 u5 5),Z2872,Z3951⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z3977 u120 120),Z187,Z187⟩,Z1021,(R u34 Z1922 34),(R u57 Z2972 57)⟩,⟨⟨(R u1 Z421 1),Z4108,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1210 96),(R u34 Z2134 34),Z3517⟩,⟨Z628,(R u96 Z1425 96),(R u48 Z2331 48),Z3745⟩,⟨Z788,(R u98 Z1740 98),Z2652,Z3886⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4018,(R u69 Z281 69),(R u69 Z281 69)⟩,Z1064,(R Z1982 u55 55),Z3196⟩,⟨⟨Z517,Z4128,Z517,Z517⟩,(R (R (R Z1285 u73 73) u81 81) u121 121),(R Z2193 u59 59),Z3575⟩,⟨(R u69 Z664 69),Z1479,(R u63 (R u48 Z2385 48) 63),Z3789⟩,⟨(R u18 (R u1 Z836 1) 18),Z1789,(R (R Z2721 u55 55) u61 61),(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u69 Z328 69),Z4040,(R u69 Z328 69),(R u69 Z328 69)⟩,(R u82 Z1114 82),Z2021,Z3333⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z4156 u124 124),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R u82 Z1331 82),(R u48 Z2230 48),Z3609⟩,⟨Z714,(R Z1526 u32 32),(R (R u48 Z2456 48) u64 64),Z3829⟩,⟨Z926,(R u98 Z1829 98),Z2761,Z3935⟩⟩,⟨⟨⟨Z385,(R Z4061 u120 120),Z385,Z385⟩,Z1156,(R u57 Z2074 57),Z3460⟩,⟨Z605,(R (R Z1389 u95 95) u123 123),Z2283,Z3670⟩,⟨Z748,(R u96 Z1646 96),(R u98 (R u82 Z2583 82) 98),Z3862⟩,⟨(R u18 Z971 18),(R u69 Z1882 69),(R (R Z2881 u55 55) u64 64),Z3956⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
