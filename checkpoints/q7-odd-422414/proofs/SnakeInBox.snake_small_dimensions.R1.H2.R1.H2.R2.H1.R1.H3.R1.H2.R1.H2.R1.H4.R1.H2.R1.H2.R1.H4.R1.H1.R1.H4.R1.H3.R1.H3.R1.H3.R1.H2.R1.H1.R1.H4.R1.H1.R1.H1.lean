import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10603487262) (lf 155655) (lf 155655)) (lf 123705863938201) (lf 7047028807) (lf 7584194609)) (node (node (lf 17043571204103) (lf 123157516910646) (lf 17043571204103) (lf 17043571204103)) (lf 3288703019) (lf 1080987069697327304) (lf 3383707)) (node (node (lf 47832447049751) (lf 15033213024) (lf 47832447049751) (lf 47832447049751)) (lf 12685090997) (lf 136904298930391) (lf 3359055)) (node (lf 6862900449933387776138) (lf 106115557187741) (lf 128108608643239) (lf 3219847))) (node (node (node (lf 4764917767) (lf 138549069316126) (lf 4764917767) (lf 4764917767)) (lf 1859747) (lf 50033081278475) (lf 8389566549)) (node (node (lf 113811198697607) (lf 131953878499386) (lf 113811198697607) (lf 113811198697607)) (lf 15906218125) (lf 119861130453138) (lf 3522847)) (node (node (lf 7896026205551489900690) (lf 136355146301546) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 101717107859607) (lf 1558296054712647706) (lf 3473755)) (node (lf 846764701413228684) (lf 1581215) (lf 132506789404841) (lf 102264245534736))) (node (node (node (lf 9740205152083657170950) (lf 15033172003) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 127005875364007) (lf 7315497035) (lf 1693419987324829752)) (node (node (lf 6493974569610265067656) (lf 14630469699) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524526737) (lf 1540279456911474758) (lf 3408183)) (node (lf 7969822186296669536392) (lf 136901614297241) (lf 51133398229021) (lf 3342691)) (node (lf 720663361889681550) (lf 1441187618644951072) (lf 130307900334251) (lf 11678187544))) (node (node (node (lf 10403045515) (lf 13825851470) (lf 10403045515) (lf 10403045515)) (lf 15637815465) (lf 15101190349) (lf 139104597409980)) (node (node (lf 86321931657363) (lf 138552290541646) (lf 86321931657363) (lf 86321931657363)) (lf 3959857203) (lf 53332287348821) (lf 3522881)) (node (lf 50031738707979) (lf 1414162721943142426) (lf 1585320401323098144) (lf 3359091)) (node (lf 53328528777233) (lf 47834058006599) (lf 139104127639725) (lf 10940022812)))) (node (node (node (node (lf 1204359) (lf 102265185058846) (lf 1204359) (lf 1204359)) (lf 123705863905425) (lf 1646791) (lf 16175177961)) (node (node (lf 9961593089371192508422) (lf 131953610063926) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 4094042157) (lf 1728595) (lf 3457297)) (node (node (lf 100615582834835) (lf 136354475212896) (lf 100615582834835) (lf 100615582834835)) (lf 16443154581) (lf 136903762043033) (lf 3162451)) (node (lf 1286173) (lf 106115557138589) (lf 1044962122311188646) (lf 3441021))) (node (node (node (lf 13355786375) (lf 12215148598) (lf 13355786375) (lf 13355786375)) (lf 1384611) (lf 129206509478091) (lf 139104933028021)) (node (node (lf 1187857) (lf 113262583201856) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 6241853525) (lf 3260709)) (node (node (lf 31338296188951) (lf 138555109113976) (lf 31338296188951) (lf 31338296188951)) (lf 66524279136309) (lf 14698561738) (lf 3277149)) (node (lf 18144022454287) (lf 1499311) (lf 136905372803241) (lf 117657408552976))) (node (node (node (lf 900812294115631238) (lf 15704342563) (lf 900812294115631238) (lf 900812294115631238)) (lf 1384489) (lf 15906480331) (lf 136905574121656)) (node (node (lf 5570224147) (lf 15704342595) (lf 5570224147) (lf 5570224147)) (lf 106114751783057) (lf 1540278906820018198) (lf 3359035)) (node (lf 17044376608779) (lf 106115288604825) (lf 53332555702301) (lf 3342697)) (node (lf 35736342749213) (lf 869298094524989600) (lf 129758144512170) (lf 10201096216))) (node (node (node (lf 13624369291) (lf 1425509) (lf 13624369291) (lf 13624369291)) (lf 8560118009301034123400) (lf 16174932169) (lf 139104597409980)) (node (node (lf 117108525703317) (lf 126458199326806) (lf 117108525703317) (lf 117108525703317)) (lf 6863008549520194945170) (lf 53332287348761) (lf 3227973)) (node (lf 102814874558611) (lf 846779546229620890) (lf 106993846205060452603936802) (lf 3539315)) (node (lf 53330676293657) (lf 127007486189767) (lf 1080994218401956012) (lf 105563585773596)))) (node (node (node (node (lf 1335443) (lf 117658348077086) (lf 1335443) (lf 1335443)) (lf 8265006124671624741008) (lf 1908937) (lf 7852417075)) (node (node (lf 87420906365063) (lf 12482797626) (lf 87420906365063) (lf 87420906365063)) (lf 11879686315) (lf 6107586579) (lf 3490073)) (node (node (lf 118208171548823) (lf 16107044965) (lf 118208171548823) (lf 118208171548823)) (lf 30239992635415) (lf 136904298930377) (lf 3408215)) (node (lf 86322065875085) (lf 139101174472861) (lf 66528037642343) (lf 3383707))) (node (node (node (lf 11208417415) (lf 12886237248) (lf 11208417415) (lf 11208417415)) (lf 1482925) (lf 120410416439435) (lf 136355885252788)) (node (node (lf 9731956873) (lf 12885729344) (lf 9731956873) (lf 9731956873)) (lf 1450033) (lf 14295916693) (lf 3309863)) (node (lf 101715094462613) (lf 66524279136297) (lf 120410617757850) (lf 3440993)) (node (lf 1288047087694594062) (lf 1581121) (lf 1117024664621220008) (lf 126453501706256))) (node (node (node (lf 2885804043) (lf 16643981347) (lf 2885804043) (lf 2885804043)) (lf 3825606697) (lf 1695823) (lf 68727329235005)) (node (node (lf 10403094675) (lf 117661569302606) (lf 10403094675) (lf 10403094675)) (lf 132504104607917) (lf 118211661586583) (lf 3506491)) (node (lf 32437539397643) (lf 7084382990303170461848) (lf 105181121517887267174711324) (lf 3342701)) (node (lf 53328528793625) (lf 811075) (lf 1941613) (lf 123155503644696))) (node (node (node (lf 9887797121271134789642) (lf 16644423800) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 10994736873683535806474) (lf 16174932113) (lf 3227907)) (node (node (lf 17044108140551) (lf 138552827412566) (lf 17044108140551) (lf 17044108140551)) (lf 3825639475) (lf 66526963769429) (lf 3162439)) (node (lf 120409073885339) (lf 35738222026781) (lf 860261) (lf 3375481)) (node (lf 123705863954589) (lf 118211393151111) (lf 925799) (lf 119857237147676)))) (node (node (node (node (lf 1543626759) (lf 126454441230366) (lf 1543626759) (lf 1543626759)) (lf 811043) (lf 15638012041) (lf 203416228479026)) (node (node (lf 113811198713999) (lf 123157785346106) (lf 113811198713999) (lf 113811198713999)) (lf 11879686285) (lf 120410819158163) (lf 3408159)) (node (node (lf 118208171532423) (lf 131956831289446) (lf 118208171532423) (lf 118208171532423)) (lf 1396146674501730326) (lf 8265118743802991411352) (lf 3539287)) (node (lf 103914386137229) (lf 9298023808194401697964) (lf 66527500509225) (lf 9663963152))) (node (node (node (lf 1122313) (lf 14362001443) (lf 1122313) (lf 1122313)) (lf 56628540137479) (lf 1053955576194228362) (lf 66528305946681)) (node (node (lf 10805715085) (lf 136352327729216) (lf 10805715085) (lf 10805715085)) (lf 62126769446953) (lf 1098997070630109332) (lf 3211569)) (node (lf 119309428007061) (lf 66524816023577) (lf 68725987057755) (lf 3162467)) (node (lf 10805829783) (lf 11806208974138999439392) (lf 7181459531) (lf 138548129792016))) (node (node (node (lf 5033517067) (lf 12215238710) (lf 5033517067) (lf 5033517067)) (lf 11879653543) (lf 1504245711217672206) (lf 1711436585662906428)) (node (node (lf 14161207443) (lf 126457662455886) (lf 14161207443) (lf 14161207443)) (lf 132503030800529) (lf 972895731106496662) (lf 3408193)) (node (lf 32437673615371) (lf 33539064487963) (lf 193520556802136) (lf 3285391)) (node (lf 18143888220177) (lf 1745097) (lf 139104396091627) (lf 136349643374616))) (node (node (node (lf 918828891648401546) (lf 12214362166) (lf 918828891648401546) (lf 918828891648401546)) (lf 129205167022219) (lf 16175079625) (lf 3449251)) (node (node (lf 30238650327059) (lf 128657491050586) (lf 30238650327059) (lf 30238650327059)) (lf 4094074901) (lf 123709622509781) (lf 3457353)) (node (lf 120407194820747) (lf 68723570860061) (lf 7047274535) (lf 3473785)) (node (lf 123705863954577) (lf 1035941177416278150) (lf 843855) (lf 128653330300956))))) (node (node (node (node (node (lf 548875) (lf 10940039198) (lf 548875) (lf 548875)) (lf 123705863938193) (lf 4899528713) (lf 7584161841)) (node (node (lf 43432789811215) (lf 12214640694) (lf 43432789811215) (lf 43432789811215)) (lf 4094009387) (lf 1008919579920498832) (lf 3326217)) (node (node (lf 47832446984199) (lf 126458870415456) (lf 47832446984199) (lf 47832446984199)) (lf 12416622741) (lf 123709622509721) (lf 3440975)) (node (lf 8043618172539944263826) (lf 103916399665309) (lf 127008828350631) (lf 3375485))) (node (node (node (lf 4765048839) (lf 1425443) (lf 4765048839) (lf 4765048839)) (lf 368675) (lf 58829979607051) (lf 8389566517)) (node (node (lf 113811198828687) (lf 136351925076026) (lf 113811198828687) (lf 113811198828687)) (lf 8707709976289488486540) (lf 1744981) (lf 3178789)) (node (node (lf 7896026205551489900678) (lf 138554169589866) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 828762948696850582) (lf 1558296054712582170) (lf 3490139)) (node (lf 846763051944411276) (lf 1532087) (lf 136904835915977) (lf 105562780467216))) (node (node (node (lf 84122371432583) (lf 15033720928) (lf 84122371432583) (lf 84122371432583)) (lf 127005338427527) (lf 7315628109) (lf 136905641238745)) (node (node (lf 1204243) (lf 15033172035) (lf 1204243) (lf 1204243)) (lf 132503030849709) (lf 12617969311018801217558) (lf 3424567)) (node (lf 7969822190145161576584) (lf 106115288703129) (lf 68725718605853) (lf 3178857)) (node (lf 1318945) (lf 12953559217) (lf 130307900137643) (lf 100065759117336))) (node (node (node (lf 11476787339) (lf 14362722390) (lf 11476787339) (lf 11476787339)) (lf 12416524425) (lf 16174932173) (lf 16980541628)) (node (node (lf 117108257235091) (lf 119861129461846) (lf 117108257235091) (lf 117108257235091)) (lf 3959873587) (lf 66526426882133) (lf 3547567)) (node (lf 87421711769747) (lf 12685107371) (lf 15101272225) (lf 3391859)) (node (lf 53330676293661) (lf 43435608825863) (lf 130307900154029) (lf 11678220316)))) (node (node (node (node (lf 1335431) (lf 105563719991326) (lf 1335431) (lf 1335431)) (lf 123708011454617) (lf 14564270279) (lf 16175177905)) (node (node (lf 87420906365067) (lf 136351656640566) (lf 87420906365067) (lf 87420906365067)) (lf 7315267629) (lf 6107603027) (lf 3522833)) (node (node (lf 118207768879251) (lf 138553498501216) (lf 118207768879251) (lf 118207768879251)) (lf 9002857885867424759956) (lf 136904298930389) (lf 3277139)) (node (lf 33537319477275) (lf 139101174472885) (lf 127558852591782) (lf 3473789))) (node (node (node (lf 10134610055) (lf 12482723875) (lf 10134610055) (lf 10134610055)) (lf 1417379) (lf 129207314784459) (lf 136905641074869)) (node (node (lf 10035244966473436872716) (lf 117660629778496) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 11745452199) (lf 7852466261) (lf 3309861)) (node (lf 84628054252200188107210772) (lf 35737953558569) (lf 120410617757850) (lf 3318163)) (node (lf 18144022421519) (lf 1499295) (lf 136904835670185) (lf 119856431841296))) (node (node (node (lf 1138699) (lf 15704809578) (lf 1138699) (lf 1138699)) (lf 3288670247) (lf 13758980237) (lf 136905573990584)) (node (node (lf 3422773267) (lf 16107044931) (lf 3422773267) (lf 3422773267)) (lf 132504104607919) (lf 119311441748167) (lf 3391803)) (node (lf 32437673631771) (lf 136902151184553) (lf 68725987057693) (lf 3178861)) (node (lf 53328528793629) (lf 581699) (lf 1062978719843958954) (lf 113259898847256))) (node (node (node (lf 13624500363) (lf 15436464230) (lf 13624500363) (lf 13624500363)) (lf 1400875) (lf 13893181585) (lf 3162371)) (node (node (lf 954862087519248530) (lf 128657222615126) (lf 954862087519248530) (lf 954862087519248530)) (lf 837769598330101922) (lf 66526426882121) (lf 3260741)) (node (lf 120407060603027) (lf 1548349) (lf 15436898466) (lf 3277173)) (node (lf 53330676293649) (lf 127008023060679) (lf 1135037413930401964) (lf 10469531676)))) (node (node (node (node (lf 89070240874630) (lf 119857371365406) (lf 89070240874630) (lf 89070240874630)) (lf 319523) (lf 1646729) (lf 203417436569682)) (node (node (lf 96216999387271) (lf 113262180548666) (lf 96216999387271) (lf 96216999387271)) (lf 12684992683) (lf 102157552558725185994768402) (lf 3522841)) (node (node (lf 118207768879239) (lf 16643981413) (lf 118207768879239) (lf 118207768879239)) (lf 11437233557518980268054) (lf 123709622395033) (lf 3424599)) (node (lf 103914386186389) (lf 139100905971869) (lf 66527500755017) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 1335363) (lf 13355901063) (lf 13355901063)) (lf 98967590600866) (lf 129206509461643) (lf 138554908508340)) (node (node (lf 10805715087) (lf 126456722931776) (lf 10805715087) (lf 10805715087)) (lf 35737416605713) (lf 16443449557) (lf 3244331)) (node (lf 101715631349911) (lf 66524279136281) (lf 120410617757850) (lf 3490145)) (node (lf 1288047087694561294) (lf 35738222010417) (lf 1925227) (lf 128652524994576))) (node (node (node (lf 5033287691) (lf 16644333688) (lf 5033287691) (lf 5033287691)) (lf 3288670217) (lf 5302214727) (lf 68726792364093)) (node (node (lf 14161191059) (lf 119860592590926) (lf 14161191059) (lf 14161191059)) (lf 132503030833297) (lf 118761685926086) (lf 3522875)) (node (lf 50031738724379) (lf 9150449853405433594024) (lf 105181121531399715324264476) (lf 3162479)) (node (lf 35736342749201) (lf 630857) (lf 68727060930667) (lf 126454038577176))) (node (node (node (lf 86321394720907) (lf 16912859260) (lf 86321394720907) (lf 86321394720907)) (lf 129204361732267) (lf 16175079629) (lf 3293443)) (node (node (lf 30238650343447) (lf 123159932829786) (lf 30238650343447) (lf 30238650343447)) (lf 7852171315) (lf 66526963769417) (lf 3211591)) (node (lf 102815008776339) (lf 68723839311931) (lf 893029) (lf 3408249)) (node (lf 88521357598865) (lf 127007486173319) (lf 925775) (lf 123155772080156)))) (node (node (node (node (lf 2617368583) (lf 128653464518686) (lf 2617368583) (lf 2617368583)) (lf 1368227) (lf 1663051) (lf 2007157)) (node (node (lf 113810124955787) (lf 12483076154) (lf 113810124955787) (lf 113810124955787)) (lf 15906250925) (lf 120410953375891) (lf 3440927)) (node (node (lf 118209782210711) (lf 136354877866086) (lf 118209782210711) (lf 118209782210711)) (lf 1396146124410372118) (lf 9150593986187708924056) (lf 3359067)) (node (lf 6936696433977169445004) (lf 1581243) (lf 108807456308923179341512744) (lf 10939924496))) (node (node (node (lf 13745036271623) (lf 14362632278) (lf 13745036271623) (lf 13745036271623)) (lf 10847144904496058220550) (lf 1053962173263995018) (lf 1693419988130267224)) (node (node (lf 11879456909) (lf 138551351017536) (lf 11879456909) (lf 11879456909)) (lf 62126769446929) (lf 1761367) (lf 3244337)) (node (lf 6789122479188201341064) (lf 106115288719513) (lf 53332555816989) (lf 3195235)) (node (lf 10671579287) (lf 1441187618913452080) (lf 7181459499) (lf 85772107743256))) (node (node (node (lf 9597722763) (lf 12483674170) (lf 9597722763) (lf 9597722763)) (lf 12416524455) (lf 13893198023) (lf 1711436585126035516)) (node (node (lf 12013756563) (lf 128656685744206) (lf 12013756563) (lf 12013756563)) (lf 132504104607889) (lf 118761685827734) (lf 3440961)) (node (lf 50029859659787) (lf 1414163272303001642) (lf 1585320401323098144) (lf 3309935)) (node (lf 35736342732825) (lf 1745101) (lf 132507057873101) (lf 138548666662936))) (node (node (node (lf 918828892453707914) (lf 113261912113206) (lf 918828892453707914) (lf 918828892453707914)) (lf 6862972516324592599178) (lf 15101141137) (lf 3482023)) (node (node (lf 47830836371475) (lf 131956025983066) (lf 47830836371475) (lf 47830836371475)) (lf 12416622771) (lf 136903762043093) (lf 3162443)) (node (lf 120409073901723) (lf 68723839311925) (lf 6913024071) (lf 3506553)) (node (lf 123708011454623) (lf 1035945575462789254) (lf 1648379043383132238) (lf 131951865233436))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11678236702) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123708011454621) (lf 7047159881) (lf 62129722695729)) (node (node (lf 43432789794827) (lf 126456051843126) (lf 43432789794827) (lf 43432789794827)) (lf 3020251149) (lf 1080977173958426768) (lf 3178765)) (node (node (lf 84023517546404981246148614) (lf 128657893703776) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 16443187381) (lf 136903762043081) (lf 3457359)) (node (lf 8043618172539944263818) (lf 139100906021037) (lf 127558852821190) (lf 3391869))) (node (node (node (lf 9597689991) (lf 1425571) (lf 9597689991) (lf 9597689991)) (lf 368681) (lf 99740291179273090748661770) (lf 112434676557187076642734132)) (node (node (lf 6420178585566483398790) (lf 138550948364346) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 97318524510375) (lf 6241820755) (lf 3195173)) (node (node (lf 7896026205551422750854) (lf 136355548954736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1515577) (lf 1558295504352788506) (lf 3539291)) (node (lf 846764701413179532) (lf 1532079) (lf 136904835915945) (lf 9664225296))) (node (node (node (lf 92919001391241) (lf 15435874339) (lf 92919001391241) (lf 92919001391241)) (lf 6715398561535624495238) (lf 6241755149) (lf 136905641238713)) (node (node (lf 1812111379) (lf 827459) (lf 1812111379) (lf 1812111379)) (lf 97318524493969) (lf 1540279456911474710) (lf 3506487)) (node (lf 7969822190145161560200) (lf 136902151184565) (lf 68725987057749) (lf 3211625)) (node (lf 18144022470681) (lf 12953559201) (lf 129207851638955) (lf 102264782405656))) (node (node (node (lf 13624270987) (lf 14631157850) (lf 13624270987) (lf 13624270987)) (lf 15637881001) (lf 13893214353) (lf 16980476092)) (node (node (lf 117108525670547) (lf 123159664394326) (lf 117108525670547) (lf 117108525670547)) (lf 3959840787) (lf 53332287348809) (lf 3178821)) (node (lf 87421711769739) (lf 12685107355) (lf 15101264032) (lf 3424627)) (node (lf 35736342700049) (lf 98531217785703672605851654) (lf 139104396091597) (lf 100066027552796)))) (node (node (node (node (lf 1204363) (lf 10603749406) (lf 1204363) (lf 1204363)) (lf 7084274890716363292816) (lf 15638012103) (lf 16175145137)) (node (node (lf 96216999387275) (lf 138550679928886) (lf 96216999387275) (lf 96216999387275)) (lf 7315365933) (lf 6107619411) (lf 3211543)) (node (node (lf 87421443301511) (lf 15435874405) (lf 87421443301511) (lf 87421443301511)) (lf 1499191) (lf 123709622493337) (lf 3342675)) (node (lf 85837127663781805736280076) (lf 106115557073053) (lf 127008761233574) (lf 3506557))) (node (node (node (lf 11208351879) (lf 12483584058) (lf 11208351879) (lf 11208351879)) (lf 1417385) (lf 120410282221707) (lf 139104664330421)) (node (node (lf 10035244966473436872712) (lf 119859653066816) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 11745452175) (lf 14564368595) (lf 3326245)) (node (lf 84628054252200188107210760) (lf 35737953558553) (lf 14698561690) (lf 3375457)) (node (lf 17044242358287) (lf 1433759) (lf 1080992019110232232) (lf 123154966773776))) (node (node (node (lf 1812045835) (lf 16107044899) (lf 1812045835) (lf 1812045835)) (lf 3825541159) (lf 1941709) (lf 136904768684216)) (node (node (lf 5570256915) (lf 16643981379) (lf 5570256915) (lf 5570256915)) (lf 132503030849681) (lf 119311441748119) (lf 3440955)) (node (lf 50029859676187) (lf 136902151184537) (lf 68725718491165) (lf 3244397)) (node (lf 18144022437905) (lf 614467) (lf 129758144315562) (lf 117657945423896))) (node (node (node (lf 7453250302387237781643) (lf 15704899690) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 58827831877675) (lf 16175079631) (lf 3187075)) (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (lf 837769598262853778) (lf 48934106505241) (lf 3293509)) (node (lf 102814874558603) (lf 35738222026805) (lf 15705333922) (lf 3342709)) (node (lf 88521357631641) (lf 118210990497927) (lf 1135039063399170220) (lf 113260167282716)))) (node (node (node (node (lf 1105927) (lf 123155906297886) (lf 1105927) (lf 1105927)) (lf 352291) (lf 15638143177) (lf 203417436569650)) (node (node (lf 113809185431687) (lf 117660227125306) (lf 113809185431687) (lf 113809185431687)) (lf 15906218155) (lf 120410953392339) (lf 3391773)) (node (node (lf 118209782161559) (lf 16912449637) (lf 118209782161559) (lf 118209782161559)) (lf 1396146674501828646) (lf 136904298930329) (lf 3473751)) (node (lf 103914386186381) (lf 139100905906333) (lf 66527500754985) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 13825064995) (lf 13356032135) (lf 13356032135)) (lf 1368103) (lf 129207314768011) (lf 2039929)) (node (node (lf 11879456911) (lf 128655746220096) (lf 11879456911) (lf 11879456911)) (lf 62126769446957) (lf 14564368533) (lf 3309867)) (node (lf 101715094462601) (lf 66524816023605) (lf 53332555817045) (lf 3514795)) (node (lf 1288046537603203086) (lf 35738222010401) (lf 7315742819) (lf 131951059927056))) (node (node (node (lf 2885902347) (lf 16912449571) (lf 2885902347) (lf 2885902347)) (lf 7046832169) (lf 5302214671) (lf 1711436585663037532)) (node (node (lf 10403111059) (lf 123159127523406) (lf 10403111059) (lf 10403111059)) (lf 106114751733905) (lf 972895731106496662) (lf 3350935)) (node (lf 32437673615379) (lf 1531963) (lf 1843297) (lf 3211631)) (node (lf 53328528793617) (lf 11953940565911115726914) (lf 68727060930637) (lf 128653061865496))) (node (node (node (lf 95118293082253) (lf 102266795671606) (lf 95118293082253) (lf 95118293082253)) (lf 129205167055019) (lf 15101173905) (lf 3326211)) (node (node (lf 47830836387863) (lf 14630559834) (lf 47830836387863) (lf 47830836387863)) (lf 4094107701) (lf 66526963769369) (lf 3342663)) (node (lf 120407194820755) (lf 68723570860085) (lf 958565) (lf 3424633)) (node (lf 106113677910169) (lf 127008023044231) (lf 876647) (lf 10469810204)))) (node (node (node (node (lf 4764852231) (lf 131951999451166) (lf 4764852231) (lf 4764852231)) (lf 1400995) (lf 50033081294923) (lf 8389599349)) (node (node (lf 113811198697611) (lf 126456320278586) (lf 113811198697611) (lf 113811198697611)) (lf 12684992653) (lf 117661972979858) (lf 3473695)) (node (node (lf 118209782145159) (lf 138553901154406) (lf 118209782145159) (lf 118209782145159)) (lf 12416639143) (lf 1794139) (lf 3391835)) (node (lf 720662262378037388) (lf 1581239) (lf 136905372803303) (lf 11678122000))) (node (node (node (lf 40133852274697) (lf 14630469667) (lf 40133852274697) (lf 40133852274697)) (lf 127005338443943) (lf 1679437) (lf 1693419988130267192)) (node (node (lf 11879456905) (lf 13825065027) (lf 11879456905) (lf 11879456905)) (lf 11216124826914660876304) (lf 48934106587159) (lf 3309875)) (node (lf 7969714099905612644488) (lf 136902151184567) (lf 68725718605909) (lf 3228003)) (node (lf 10671579279) (lf 1441187618913452064) (lf 7181262891) (lf 86871619387416))) (node (node (node (lf 10403029131) (lf 12886327360) (lf 10403029131) (lf 10403029131)) (lf 15637749927) (lf 13893197967) (lf 139104664527037)) (node (node (lf 14161240211) (lf 131955220676686) (lf 14161240211) (lf 14161240211)) (lf 8855301943827363070096) (lf 118211594469526) (lf 3473729)) (node (lf 50031738740763) (lf 1414163272303001626) (lf 193520556802080) (lf 3457393)) (node (lf 53328528777241) (lf 14228750536) (lf 132507057873069) (lf 86871887822876))) (node (node (node (lf 1171471) (lf 117659958689846) (lf 1171471) (lf 1171471)) (lf 8633913990596238000266) (lf 16174882961) (lf 3514795)) (node (node (lf 30238650327047) (lf 136354072559706) (lf 30238650327047) (lf 30238650327047)) (lf 12685058227) (lf 119311441764505) (lf 3260747)) (node (lf 120409073868947) (lf 68723839311917) (lf 6913024039) (lf 3539321)) (node (lf 88521223381137) (lf 1646665) (lf 1974385) (lf 136349911810076))))) (node (node (node (node (node (lf 1138823) (lf 100066161770526) (lf 1138823) (lf 1138823)) (lf 106113677861009) (lf 12101532535098123534344) (lf 1657386792527921200)) (node (node (lf 43432789794823) (lf 128655075131446) (lf 43432789794823) (lf 43432789794823)) (lf 7315234859) (lf 1080987069563076752) (lf 3244303)) (node (node (lf 87421443301523) (lf 131956428636256) (lf 87421443301523) (lf 87421443301523)) (lf 16443220149) (lf 119311441666201) (lf 3490127)) (node (lf 8043618172539877081226) (lf 139100906021021) (lf 127558852821158) (lf 3416479))) (node (node (node (lf 10134560903) (lf 12214255651) (lf 10134560903) (lf 10134560903)) (lf 10773348927599370633250) (lf 120410416455883) (lf 139104933028053)) (node (node (lf 7600770206283894702214) (lf 12885450816) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 11879702699) (lf 7852433491) (lf 3227941)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 35737953558581) (lf 120410684874907) (lf 3244381)) (node (lf 1302559) (lf 1532063) (lf 136905372803273) (lf 113259361976336))) (node (node (node (lf 110511187435657) (lf 15436374118) (lf 110511187435657) (lf 110511187435657)) (lf 8486322024707295297670) (lf 1679563) (lf 136905574121688)) (node (node (lf 1812127763) (lf 15435874371) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 1540279456911376406) (lf 3522871)) (node (lf 1269787) (lf 136901614280857) (lf 68725987057741) (lf 3309929)) (node (lf 18144022470673) (lf 12953526433) (lf 129758144512202) (lf 105563317338136))) (node (node (node (lf 11476885643) (lf 15033811040) (lf 11476885643) (lf 11476885643)) (lf 15637749897) (lf 15101190345) (lf 139104597409980)) (node (node (lf 99516339658901) (lf 14362124374) (lf 99516339658901) (lf 99516339658901)) (lf 92484965266054652776169490) (lf 66526963769431) (lf 3195205)) (node (lf 120407194837147) (lf 12550758555) (lf 1859683) (lf 3506547)) (node (lf 53328528744465) (lf 118211393167559) (lf 139104396091565) (lf 102265050841116)))) (node (node (node (node (lf 1335435) (lf 113260301500446) (lf 1335435) (lf 1335435)) (lf 8265006124671624773776) (lf 1777865) (lf 132506990739632)) (node (node (lf 113809185431691) (lf 105565599039546) (lf 113809185431691) (lf 113809185431691)) (lf 7315234829) (lf 5839151123) (lf 3375385)) (node (node (lf 100615985504407) (lf 15704342629) (lf 100615985504407) (lf 100615985504407)) (lf 31339772698647) (lf 136903762026649) (lf 3359063)) (node (lf 103914654638235) (lf 139101174472877) (lf 1908841) (lf 3539325))) (node (node (node (lf 13355835527) (lf 12885426211) (lf 13355835527) (lf 13355835527)) (lf 1482921) (lf 129207314800843) (lf 138555110105268)) (node (node (lf 9731956877) (lf 123158187999296) (lf 9731956877) (lf 9731956877)) (lf 792729753094504590) (lf 16443416787) (lf 3162407)) (node (lf 84122774184073) (lf 66524816023607) (lf 14698496154) (lf 3408225)) (node (lf 1288047087694594070) (lf 864793395251757214) (lf 1117020816129196200) (lf 9664503824))) (node (node (node (lf 2885787659) (lf 16107462768) (lf 2885787659) (lf 2885787659)) (lf 7046766631) (lf 1679501) (lf 2072701)) (node (node (lf 5570453523) (lf 16912449603) (lf 5570453523) (lf 5570453523)) (lf 106114751766673) (lf 119311441649815) (lf 3473723)) (node (lf 32437539397651) (lf 136901614182553) (lf 105180088500219139439820828) (lf 3309933)) (node (lf 35736342749209) (lf 680003) (lf 129207784521898) (lf 119856968712216))) (node (node (node (lf 42333143965709) (lf 16107552880) (lf 42333143965709) (lf 42333143965709)) (lf 58827831861259) (lf 15101190289) (lf 3195139)) (node (node (lf 17044108140563) (lf 136353804124246) (lf 17044108140563) (lf 17044108140563)) (lf 1482805) (lf 66526426882073) (lf 3342661)) (node (lf 120407060603019) (lf 35738222026797) (lf 827491) (lf 3252619)) (node (lf 88521357631633) (lf 127008023109831) (lf 925803) (lf 117658213859356)))) (node (node (node (node (lf 1006706695) (lf 10604027934) (lf 1006706695) (lf 1006706695)) (lf 417827) (lf 14564270217) (lf 203417436438578)) (node (node (lf 113810124972175) (lf 119859250413626) (lf 113810124972175) (lf 113810124972175)) (lf 12685025453) (lf 118211795902611) (lf 3359007)) (node (node (lf 118208171532435) (lf 128658296356966) (lf 118208171532435) (lf 118208171532435)) (lf 1396146674501828630) (lf 136903761928345) (lf 3490135)) (node (lf 103914654638229) (lf 7084401006900703232156) (lf 66528037642313) (lf 86871082516496))) (node (node (node (lf 7305658333200028598407) (lf 13825761358) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628540153895) (lf 981897982156300426) (lf 66528306077785)) (node (node (lf 9731940489) (lf 131954281152576) (lf 9731940489) (lf 9731940489)) (lf 35737416572945) (lf 16443416725) (lf 3326251)) (node (lf 119307817394325) (lf 66524816023593) (lf 53332555817037) (lf 3539297)) (node (lf 10805829787) (lf 35738221944865) (lf 7315742763) (lf 136349106503696))) (node (node (node (lf 5033385995) (lf 16912769148) (lf 5033385995) (lf 5033385995)) (lf 7046897705) (lf 5302181903) (lf 1711436585663037500)) (node (node (lf 12013723795) (lf 13825253454) (lf 12013723795) (lf 12013723795)) (lf 132504104607913) (lf 118761685926038) (lf 3375425)) (node (lf 50029859659795) (lf 33539064487979) (lf 53332555800609) (lf 3244399)) (node (lf 53330676293663) (lf 1679561) (lf 110016382146554406048989228) (lf 131951596797976))) (node (node (node (lf 112710479126669) (lf 105565330604086) (lf 112710479126669) (lf 112710479126669)) (lf 129204361715851) (lf 16174915729) (lf 3350935)) (node (node (lf 47832447000599) (lf 126458467762266) (lf 47832447000599) (lf 47832447000599)) (lf 7852204085) (lf 66526426767385) (lf 3424585)) (node (lf 102815008776331) (lf 68723570860077) (lf 1892455) (lf 3449251)) (node (lf 123705863954585) (lf 963883583378350214) (lf 876623) (lf 126454307012636)))) (node (node (node (node (lf 2617434119) (lf 136350046027806) (lf 2617434119) (lf 2617434119)) (lf 1466531) (lf 58829979639883) (lf 8121131061)) (node (node (lf 113810124955783) (lf 128655343566906) (lf 113810124955783) (lf 113810124955783)) (lf 15906349229) (lf 119860996235410) (lf 3490079)) (node (node (lf 6715326495144419672198) (lf 131957099724906) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12416639127) (lf 1558296054712647754) (lf 3440987)) (node (lf 846764701413228692) (lf 1581231) (lf 132506789404873) (lf 100065222246416))) (node (node (node (lf 40134926016521) (lf 14631067738) (lf 40134926016521) (lf 40134926016521)) (lf 127005875314855) (lf 6241755211) (lf 1693419988130136120)) (node (node (lf 11879587985) (lf 14362001475) (lf 11879587985) (lf 11879587985)) (lf 106114751783085) (lf 47834326425623) (lf 3359031)) (node (lf 7969822190145161576596) (lf 136901614297257) (lf 68725718605901) (lf 3309923)) (node (lf 10671546511) (lf 1441187618913386528) (lf 130307900334283) (lf 10939990040))) (node (node (node (lf 13624254603) (lf 1425475) (lf 13624254603) (lf 13624254603)) (lf 12416589993) (lf 113813011087502) (lf 16980541676)) (node (node (lf 7748434236364146507923) (lf 136353267253326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691421747) (lf 1777753) (lf 3506497)) (node (lf 50031738707987) (lf 1414163272302936090) (lf 193520556769312) (lf 3482023)) (node (lf 35736342732817) (lf 1630279) (lf 139104127639757) (lf 10469269532))) (node (node (node (lf 17043571204107) (lf 119858981978166) (lf 17043571204107) (lf 17043571204107)) (lf 1417261) (lf 16175079569) (lf 3547567)) (node (node (lf 47830836371463) (lf 138553095848026) (lf 47830836371463) (lf 47830836371463)) (lf 16443154611) (lf 123709622509769) (lf 3342667)) (node (lf 120409073868939) (lf 68723839311901) (lf 128108608643271) (lf 3187075)) (node (lf 106113677893785) (lf 5973286983) (lf 7584194665) (lf 138548935098396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e74495c2bb10b9 0x17c42f988d8925b 0x24c620783dc925f 0x21ba499c40908bd) (w 0x1a5a49ac86b0be2 0x24de36b86978f22 0x13d43e94939835e 0x24f63c886d69277)) (q (w 0x1f5a49fc937077d 0x2506492890709ea 0x75c4a1c15d035d 0x251647e881f1146) (w 0x1b824a3c0630149 0x25261e086e18cfe 0x24ee48d893b1205 0x1a7c1e0867d0dbd))) (q (q (w 0x25363bb87749297 0x57444c494f8db6 0x254e207851a92a3 0x1cc24aac50707b9) (w 0x1dd63ba89578eee 0x256e31f89598abe 0x22724aec1d70abd 0x1cb24afc8f702ba)) (q (w 0x258e0d989618d2e 0x1b224b2c7910ee1 0x25a639689678f22 0x14a24b2c9650d7d) (w 0x9742d8496b885e 0x25be223893092db 0x25c6232846b07b9 0x117a350c67f0d41)))) (q (q (q (w 0x4044a1497387be 0x1fea4bbc1d712eb 0x44c26d497986e2 0x17bc2fa891892f7) (w 0x25fe0ae81b092fb 0x25bc22f498183ae 0x75c0e987ac9307 0x1ea41f787b0930b)) (q (w 0x26261978314930f 0x6ca4c5c3730775 0xba24c6c1d101e6 0x259c36b42e985f6) (w 0xef44c7c35b05f7 0x1fe24c8c1d706e6 0x264e3f887ed085e 0x25ba4cac5d90b99))) (q (q (w 0x14b42b28997895a 0x1dbc37449998a5e 0x266e2a783d50e4e 0x1932120c2410b0d) (w 0x17642e3499d8a12 0xefc49b81b2933f 0x1e143c3872e9343 0xe841cf88049347)) (q (w 0x269e3408782934b 0x1b7c399c7350e65 0x1c124d5c55d1353 0x1cd438347058ebe) (w 0x19e633c86c28e0f 0x1b62361c9610ab9 0xefc4d6c7850f0e 0x5ac0b78012935f))))) (q (q (q (q (w 0x26ce3c8871a9363 0x19f436849b58e5a 0x1b2e3c386ca936f 0x26dc39149b98d32) (w 0x20b44d88896936f 0x20fe41f80129363 0x26c40b8816902da 0x26ee4d987829363)) (q (w 0x4a4dec8570025 0x210c00948319062 0x20b641680129087 0x1ab41ea86770ddd) (w 0x270623083dc937f 0x15944e1c5130a1a 0x271e213852e938b 0xefa4aac4fd12a9))) (q (q (w 0x340c149c99352 0x1e4435f4183830a 0x272e4b28318830b 0x1b5a4e6c94f0c7d) (w 0x274618c89cf830a 0x1c4a4e9c67d0d89 0x275e34d89d58eee 0x1e4438749d9898e)) (q (w 0x1a6a4eec77113b7 0x35409249df8cf2 0x20a6414801293c3 0x22ac43e832f11dd) (w 0x2796171831a93c7 0x220443e84e71115 0x27a64ed872c93cf 0x1a7a3c2c7870f09)))) (q (q (q (w 0x1424325467d8cfa 0x1c3e49e870e8d3f 0x2204457832f1211 0x20ee41d8232927b) (w 0x8ca4f5c6e507a9 0x17cc407485790ae 0x22a24f7c81d13db 0x27ce45b89f18be6)) (q (w 0x19de11386770d59 0x1732356c0d90a59 0x1b2c360427584ea 0x27de18d835d13eb) (w 0x1c024fcc2e306b9 0x1e1c38e47018f22 0x14844fec71113f7 0x23b42ce88e893ff))) (q (q (w 0x21ac2ce886e9403 0x281621885289407 0x281e40e85ef1035 0x282640c85f9101d) (w 0x282e40785f71035 0x28361b983710ffd 0x283e3f1837f10e5 0x4a508c94b0365)) (q (w 0x17e44744a13904a 0x20dc0094a1591a2 0x13f424b84d6906f 0x183c20885ae942f) (w 0x17d42f8891e8b5f 0x20640a587f69433 0x19ec3ae4a1b913a 0x21bc2f7886c8cf7)))))) (q (q (q (q (q (w 0x1a42e6856c8ebb 0x218c2738870943b 0x242c2a188f2943f 0xa7c2e64a218fe6) (w 0x11342f64a238526 0xf641ed8486944b 0x1d963bb8764944f 0x111c21d4a298d9a)) (q (w 0x1e463c887609457 0x28be30a8a2d8dae 0xd4a518c5d10c1d 0x1962519c22d0462) (w 0x26b41de4a358c3a 0x196251cc659146f 0x1e1c3604a3b935a 0x269c3b04a3d8ec6))) (q (q (w 0x28fe1f8845e934f 0x4a2b0c7750ac1 0xd72520c119022e 0x290e17183bd05f6) (w 0x1a8c522c77f0cd5 0x18f2523c227000a 0x13d431f4a498b1e 0x293630e881e9497)) (q (w 0x1dc23b1c7870ec5 0x28f418b4a4f8f22 0x1a043b0861494a3 0x3ae25a80ea94a7) (w 0x22d220bc4170091 0x208252ac921065e 0x19ac0024a4d949a 0x10241fd466b8cda)))) (q (q (q (w 0x295e30e86168cdb 0x296618c89650c81 0x27e2336c66d08bd 0x1b2636b86810d92) (w 0x1afc52dc2e3062d 0xef235fc6d70d02 0xcbc3ec4a5d86d6 0xbec1af4a5f865a)) (q (w 0x2164197885c94c3 0x2996196887494c7 0xd82533c46907b9 0x19fc3694a6985c6) (w 0x15841998a4a8cff 0x8842b546d389ea 0x292e4b387828ad7 0x1a42e74a6b86ba))) (q (q (w 0x29ac32c4a6d80ce 0x29be217845e94d7 0x29c630784110905 0x1722539c32f0781) (w 0x186c30a4a758bb2 0x186c1b5866294ef 0x29ee4fa831494f3 0x202a53ec5d90cbd)) (q (w 0xb8c30c4a7f865e 0x2a0e25986309503 0x198a542c9cf062d 0x27d41ad4a878c36) (w 0x1994183865e93eb 0x2a2e257849c9513 0x1c22546c2350b11 0x1dfc37d47098efe))))) (q (q (q (q (w 0x2a3e30e88e08df7 0x27e04f80a31425 0x198a548c42f0a65 0xccc45c4a938c4e) (w 0x2a5e1f7845e952b 0x18f254cc3790fd1 0xd426e49cb9396 0x191c45c4a9b8062)) (q (w 0xb7254ec61b0c3a 0x265c26d42dd8462 0x2a8625983dc953f 0x2a8e27c84ff07b9) (w 0x1372552c297072d 0x10241ee4aa787e2 0xf72554c4db088e 0x102c1ee45118a22))) (q (q (w 0x1a043b086129557 0x193418286328ec3 0x13bc31f4aad8c8e 0x2ac60dc8564955f) (w 0x191c32582650b59 0x270623389c09567 0x196a3dfc7bf0025 0x1b92340c6810f06)) (q (w 0x1b961ea8005148a 0x127a114c2290025 0x11e41ee4a4581ba 0x26fe4df8226956b) (w 0x197a55bc40f0ac9 0x12b42944ab98966 0x216419687c09577 0x2afe20583f6957b)))) (q (q (q (w 0x117a560c9c90ab5 0x2b0e04d81c100d2 0x192a562c95512f5 0x1982563c64704ca) (w 0x275c2624ac986c6 0x2b3607a81ae9597 0x1a62567c5830ad5 0x26e40d84ad18f0e)) (q (w 0x2b4e1b981d306ba 0x108620e84210dc9 0x2b5620884090b15 0x135a56bc9b906bd) (w 0xa7c32f4ad98a02 0x14a4034843895b7 0x277c0d94add8a5a 0xdfc1de4adf862e))) (q (q (w 0x2b8e4e683bc95c3 0xf642b282030909 0x1a0438d4ae587b6 0x123443e46818a3e) (w 0x2b9e16b860e8e37 0x131c574c9e90abd 0x2bb61b9888c95d7 0xf7238ecad10e39)) (q (w 0x1442568c5130a1a 0x11cc55a45118a16 0x107c0a68522956b 0x2bc64b0855e95df) (w 0x2bd60418af38362 0x276257bc14b035d 0x2be656680f509d2 0x2bee1ee8495086d))))))) (q (q (q (q (q (q (w 0x148a57ec3ef09b9 0x26d42ad4aff8a72 0x1cd43b34b018a42 0x122581c7230c26) (w 0x1b5437f4b0584c6 0x2c1e00284250cea 0x10a4584c5df0b8d 0x15741db865a9617)) (q (w 0x2c360e183bc876f 0xc5c4e9c9d30e2d 0x2c464ef8316961f 0x255c2ad4b13835e) (w 0x275c0d947138e26 0x2f409d4957898a 0x2bc657881ae817b 0x1f024ecc9d9035d))) (q (q (w 0x68c3f14b1583a2 0x195432b854306d6 0x2c661c387e2962f 0x2c6e29c853b10e6) (w 0x1f02377c6ef07a9 0x4543e04b1d827e 0x2c863048646963f 0x2c8e42e837310b5)) (q (w 0x1b1a38bc7350e2d 0xcc26b46c78dc6 0xc9431e4b2589a6 0x2ca6015845e964f) (w 0x2c8a595caa707e2 0x2c8e40289a5074e 0xc6a596c37906b9 0xfe42694b2f8d8e)))) (q (q (q (w 0x25c4024b31964a 0x25840d84b338f3a 0x140455949618aba 0x2cde4da855c966b) (w 0x1f0259cc1d71009 0x7544024b3b8682 0x4040d74b3d8f3a 0x2d064ea84c4967f)) (q (w 0x16942c3825b0c99 0x2cee59d88589687 0xfda374c6e907a9 0x2d162c28587006a) (w 0xfcc2c64b478b1e 0x16144b6858c9693 0x2d2e2ce864692db 0x298c199820b0f81))) (q (q (w 0x2c544024b4d90b2 0x4c520810b162b 0x269442e4825904a 0x2d3e0f581d51483) (w 0x283c42e4b518f3a 0x2d561d3885a96a7 0x19525abc42b0a51 0x5742914b598c36)) (q (w 0x1bb637683d496b7 0x2cca5aec5011661 0x1f02599c1d703d6 0x137c27a84d70216) (w 0x53458c885a96bf 0xefc42e4b1982ba 0x217416d879c96c3 0x1c8a5b1c1d703aa))))) (q (q (q (q (w 0xe9c40247238e6a 0x40418b4b6590b6 0x7440f48a4096cf 0x5340a98b6496d3) (w 0x156c4b4835c96d7 0x10da4b4c1d702ba 0x2db62e485c700d6 0x21745318339163d)) (q (w 0x253e4a783bc963f 0x14e45b7c65f10e5 0x2dce080885896e3 0x183a5bac41b0b8d) (w 0x2de61588b778b1e 0x2d1450f858f0c75 0xfbc2694b7b90e2 0x2dfe525865896fb))) (q (q (w 0x2b325c0c0830361 0x2dac3f14b83838a 0x91610d8244970b 0x15b2123c21b048d) (w 0x87413d456d8442 0x9f610e827c84f7 0xbaa176c21f05d9 0x87c17442eb843e)) (q (w 0x26e04d809e85d3 0x166a04fc21504e1 0xf3421242718ae2 0x166e2ba8624884b) (w 0x175a173c21705cd 0xf3c24945d78ae6 0x8ee109823a8927 0x15a21f2c3cb07c9)))) (q (q (q (w 0x42c50b45698432 0x285e1e68b068c4b 0x108250ec2211439 0x19cc0024421879a) (w 0x19d633a80048ce7 0x12337c66f0009 0x1a8c11340058ce2 0x1a8e35282268ce3)) (q (w 0x89a352c6a7044d 0x1aac11346a78d52 0x1aa637383d4844f 0x101a1eac6eb07a9) (w 0x1bdc20346ab8df2 0x1b9e3ab85fa880f 0x17ea375c7550bf5 0x1d4c2fd46f78eb6))) (q (q (w 0x1a563c386948bf7 0x1a22203c777080d 0x1d7c35546898ebe 0x1a4639a86908d57) (w 0x1a4a345c6e30d15 0x1dfc39c46938dc6 0x1bc63bf86f08dc7 0x17ea357c77f0d5d)) (q (w 0x1e0439d45fb8efe 0x19be3c0866e8df3 0x1aa2351c7810d45 0x1dbc39e46a98f02) (w 0x163b780048e6b 0x1ba2352c76f0d49 0x1d6437e46e98ede 0x1a9e3ac86a68dfb)))))) (q (q (q (q (q (w 0x19ca1eac75907a9 0x1cac37646738e56 0x1a0e36a86828ddb 0x19d235bc6d50d6d) (w 0x86c00946758daa 0x88611080128437 0x4a10ec21d0025 0x8ac009421f843e)) (q (w 0x1b5641980128457 0x4a395c8030025 0x213c0094739908e 0x1cf63f080128e77) (w 0x4a3a9c8530025 0x1e6c00947559096 0x2e00582328027 0x8ca007c00f0465))) (q (q (w 0xf442b440118022 0x19c50e42338ade 0x1d5e0ea8af48ad3 0x1bb23acc1d115f1) (w 0x2cb2271c4eb09c6 0x2c10f475b82a6 0x574566475f801e 0x8040f887c1100a)) (q (w 0xdc41de476f8386 0x164c2ca89be8eef 0x165637083be8b27 0x13123bfc71d0361) (w 0x4043c0c63f13ba 0xc5a3c3c859169a 0x27f4292479b8d8e 0x200e1ce88588fc3)))) (q (q (q (w 0x17a2419c1b11009 0x212e3318847853e 0x6cc07f80fb0ce9 0x214e1be8676909f) (w 0x28761b983390779 0x2d1a577c54315dd 0x19d43a04af58ace 0x1dbc1b9893e95f3)) (q (w 0x2c509476f90b6 0x162a49fc00f0022 0x6c2583c58f046a 0x5345664b2d80fa) (w 0x82c10287c10fc6 0x13bc5a04b478386 0xe745b94b418d36 0x5c442d4b73934a))) (q (q (w 0x2b841de87e306e6 0x1f8c0b38804970f 0xce45c381db039e 0x201456687c09713) (w 0x51c244852c9717 0x2e3e3c28658971b 0x148c5c8c4910841 0x1b841de4b938a42)) (q (w 0x2e5e4dd8520972b 0x3d429089fd0989 0x21825ccc48d09de 0x13bc3c34b9b8be6) (w 0x7ec10588050f82 0xde45c78698973b 0xe6c0e3885b035e 0x3dc3c04b8f934a))))) (q (q (q (q (w 0x2c8c5a3885c8f03 0x1a843c1865906fe 0x123429087251366 0x17d44364b9f96d6) (w 0xd141a5893e9743 0x2e9638e85209747 0x20143e0814d159a 0x2e9e0e181fb0416)) (q (w 0xde40a98b970cb1 0x2ea63088658972f 0x1e1c5d5c3a310b5 0x1f045cc84ef02ba) (w 0x1f8c0f88201100a 0x18742468565173e 0x131438783c08f0f 0x2014277833901ea))) (q (q (w 0x7c4496885d0f82 0x70c10182050402 0x150c3f185650e1f 0x21bc43888730f0e) (w 0x5345cc4787891a 0x7e410488050f82 0xdc45d58b4c9733 0x1c9437083bf0782)) (q (w 0x2e9c290885d125a 0x1f8c0e18b9916d6 0x2e66437848d0e1e 0x2cfa5cdcb9b10dd) (w 0x21645a688051296 0xe8c1d3885d125a 0x2e725cfc1c30736 0x2e761ce83c5150e)))) (q (q (q (w 0x3ec07f807f142d 0x21625d3caf70362 0xb8c5d6c8050756 0x26cc1ae8525174e) (w 0xefc36b869712ce 0x2e7442e892d06e2 0x1e745b58b9f10b6 0x15045cd845108de)) (q (w 0x70c38787e31732 0x16cc43788230aca 0x1e1e4388787091a 0x2e6622f83df0991) (w 0x2e762b385d10b8d 0x3cc5cfc2e31625 0x1f0442c8b4d10b6 0x82c4d2839d0736))) (q (q (w 0x26bc32c4ba78386 0x26be30e854306fe 0x20125d7cb7d1269 0x3b45588bb1835e) (w 0x1a5c49a83ef09b6 0x198c1b583bf0dae 0x26bc4398baf095e 0x2dac5d3885d125a)) (q (w 0x11bc2b281c310de 0x21cc1c38662935f 0x184c4a1861d10b6 0x25b426d856701da) (w 0x2df41f78489095e 0x1b5c34b8791126a 0x1f0440283390782 0x8040f8885d125a)))))))) (q (q (q (q (q (q (q (w 0x11bc4d787e3040a 0xf742b281c31736 0x1e1c431886f10e2 0x173c14a85ec8f0f) (w 0x116c2b589af8b8e 0x2c725b5c4d316fa 0x21741928b1f0672 0x1e1e3c3875c963b)) (q (w 0x12345a380f51681 0x82c3e081fb100a 0x2d1e07b84c49683 0xccc5d7c2e3161d) (w 0x2dcc42c885b098a 0x2ece26f839d0736 0x1e7449681e50781 0x1df443086e108de))) (q (q (w 0xce430e863f0be6 0x3dc5d64bb590ba 0x276c5dbc4c501ea 0x11bc49683bb0dae) (w 0x198c1b585f310c2 0x217419c8bb510e6 0x12cc26f886f1766 0x218c246850d0f82)) (q (w 0x1e1c43883dd09f2 0x1e0619987808f0f 0x2ed65b686091689 0x159c5dcc61b0c25) (w 0x2ef637687469777 0x13bc07a81cd12ad 0x184c57a863a977f 0x2f0653e887295eb)))) (q (q (q (w 0x12342868bb30f81 0x2ece1ee84f910c6 0x2b8c42c83731755 0x2f0e19c861d0f02) (w 0x17645e2c5f710d9 0x21cc5e4c65f178f 0x7945e6cbc31797 0x11b423f88610f3a)) (q (w 0x1f042468bb310ba 0x13e428684b310c6 0x21c41ee856509be 0x17645b64bb38f0e) (w 0x3fc07d8420979f 0x275429284530992 0x6c434c869b13f6 0x20143f18083029a))) (q (q (w 0x8240fb82010f3a 0x21a427784eb0f82 0x13025e8c1c31046 0x27542928bd388a6) (w 0x6c434c869b13f6 0x20143f18083029a 0x8240fb82010f3a 0x18fa5eacbd10386)) (q (w 0x1dc41de8bd794f2 0x2f6638c89db0dc2 0xce45e18873176e 0x21745e88bd50f82) (w 0x21840e1848d1682 0x26544394b4188da 0xebc57082790836 0x45458f8a1308b2))))) (q (q (q (q (w 0x135c592862507be 0x1b5c2fb886d09a6 0x6c434e86970e0a 0x20143f18083029a) (w 0x82c0fb820110ba 0x1bb43a742798386 0x107414689958bae 0x2bbc29186590caa)) (q (w 0x6c434c89fb0f0a 0x20140a685430106 0x21a410281fb0fc6 0x2ef2577c1c310be) (w 0x18f422c8271083a 0x1a6c34e894d0e0a 0x20c50881b3056e 0x3b42bb8ab1100a))) (q (q (w 0x134c26b8b3107be 0xf74251885f10d2 0x1e7423688610bfa 0x217419c8bb788fe) (w 0x70c2fe861d15de 0x1e7424482790f82 0x128c5a0886308fe 0x2bbe1ee846d10c2)) (q (w 0x1f8c402814d174d 0x8325dec20503f6 0x12e43318ab1032e 0x70c26b8bb70c36) (w 0x1f045de885d0672 0x218c23f879d04f2 0x11b443084a31682 0x2bbc439819787ba)))) (q (q (q (w 0x20c0d94aef8912 0x2ac434b8805176f 0x135c076812d0d1e 0x11fc3ce846d10c2) (w 0x2bbc01e84f70d1f 0x122413c87c10672 0x1e745de885d0386 0x128c5a0886308fe)) (q (w 0x2ac6236886107ba 0x17dc2a18bc110d9 0x6c434c89fb0a42 0x1f8c2578083029a) (w 0x7dc1008279100a 0x1e7423688610386 0x1d14138427988fe 0xadc1bd8aef8d46))) (q (q (w 0xf041de863d0566 0x8ca5e1c6d70ee2 0x3bc0ad8af995f2 0x6cc0d8861301e2) (w 0x17dc5e186970f22 0x187419c80830bf2 0x2b842a18a3a81e3 0x20140f887e3141e)) (q (w 0x21a4327861d01e2 0xce40e1882310be 0x65c2578bc881e3 0x1f042fe80f110e6) (w 0x2ef442e8ab104f2 0x2d04431847f0f3a 0x11b443083dd0946 0xe8c079885881e3)))))) (q (q (q (q (q (w 0x20c42d86a10366 0x18fc59183730efa 0x2f2c19c861d15c6 0xf427b868f095e) (w 0x9e43e0833901e2 0x1e745de885d1562 0x21845a0886308fe 0x70c1ee84a308da)) (q (w 0x65e2bd861281e3 0x158c07842798982 0x3c643887871766 0x195a2b1c96b0eb9) (w 0x1e443c28613173a 0xefc21786d70db2 0x70c30e837f0eba 0x3ec03f8af88d1f))) (q (q (w 0x6bc0d8861301fe 0x17c430381470c6e 0x1a5c3c8867b0a5e 0x1b5c36e85b3085e) (w 0xa7c2e883bf0bd2 0x21cc331865f06d6 0x158c24484af0d1e 0x1e7424288050fc6)) (q (w 0x7dc100885d125a 0x13bc3e0820b0412 0x21bc1ee882310be 0x35450946378386) (w 0x1a43c3c4d7164a 0x28ee24a85290a5a 0x1f422f4ab187ba 0x13040a383df0362)))) (q (q (q (w 0x10bc34b89db0a5e 0xa7c1df85e90dae 0x21cc331865f06d6 0x217449688050d1e) (w 0x11bc0e1820b03ee 0x158c244870f0fc6 0x10bc3ae4af990de 0x2b340a38b418a5e)) (q (w 0x3d426287190d42 0x17a41ef8a6e973b 0x197c5ec829f0982 0xce434788730cc6) (w 0x7ec04d885d125a 0x2be43e08b9d100a 0x12bc24c870f0fc6 0x2e6c23785630912))) (q (q (w 0x70c55888630c6e 0x21c443783dd0aca 0x18fa31bc0f110ca 0x122347c3170c22) (w 0x36c1918141047e 0x604004810901a2 0x2d343e083a30402 0x70c5c38b89064a)) (q (w 0x1240a040d1836e 0xc940048109045a 0x8341d78181072e 0x63c1b284b7077a) (w 0x199432f836b060e 0x21ac06888730bb2 0x6c434b86d70bf2 0xf740db88050106))))) (q (q (q (q (w 0x15940e1846d10c2 0x21740a3847f0f3a 0x2b740a38069174e 0x159423685290a5a) (w 0x20140418bbe81a3 0x36e10581fb0f82 0x4263e084ef1799 0x8cc2a684e30e7d)) (q (w 0x2534309865915ea 0x1a6434d87630f0a 0x2162191c61d0976 0x4041b2c85b0746) (w 0xc8c5c081b30296 0x2184041885f10d2 0xdfc2fc85f710d6 0x1f8c06d885d0386))) (q (q (w 0x21840fb88050402 0x21845e5847f0f3a 0x12bc06d885d0212 0x21841ee80d10912) (w 0x1e742b281c308da 0x28ec43140d188fe 0x21c41ee863701a2 0x2b32068c0f110ca)) (q (w 0x158c5cd40db839a 0xb8c0bd885a8213 0x1b1c06d8317100a 0x3dc31f877d0d42) (w 0x1e741ce88590666 0x2e220bdc14708fe 0x5ec42e8339139a 0x2b7453e88730c3a)))) (q (q (q (w 0x1f04084846d0a5a 0x12b428684b310c6 0x219406884df09f2 0x34643883dd01e2) (w 0x2e5a078c441142d 0xe440cf41098a86 0x5e40ba8a1282f7 0x18de3c286568647)) (q (w 0x344387c50b0ac9 0x17cc43749cd87ba 0x3d410087c09563 0x1a8457081b30fc6) (w 0x184c42e87690dc2 0x19342b38325078e 0x2d2c2ce8bb50c36 0x218c24685f910d6))) (q (q (w 0x218404189cd0386 0x21945cd847f0f3a 0x2bd606883dd0a16 0x183c3c285d1162d) (w 0xac434c822d00f2 0xd44106800d02d2 0x217450881b3075e 0x3b418f8133023e)) (q (w 0x135c5928325078e 0x12bc25b862b0c9a 0x21ac5a5859d0c36 0x20140418af50bf2) (w 0x1e7443089cd0386 0x142c4328b9b08fe 0x1d6a57ac0d107ba 0xef417186d712ce))))))) (q (q (q (q (q (q (w 0x217442d8859157a 0xe9c1d58b230fc6 0x69c0f881f703f6 0x273457a8af98386) (w 0xc0449f4af590ca 0x192c32f86630bc2 0x21ca58bc627158e 0x3442858b1715ea)) (q (w 0x17dc4304af587ba 0x2e3a57acaf510da 0x150c0a6861b01e6 0x1f043f1864b10b2) (w 0x82c10283c7073a 0x1fc24880f0969b 0x1484291865b0102 0x1a5c4d987850362))) (q (q (w 0x5341df86d70db2 0x208c3f18a0f0a86 0x2dac4314b8990e6 0xf925c7c489091a) (w 0x55c1ff86750dea 0x276c56684c9098a 0x1b5c040807f0d2e 0x2e5e07a83c11422)) (q (w 0x2e5c55e83a30edd 0x1f040e1882310be 0x51c0d7476f8402 0x1b5c03c86970346) (w 0xf041188383000e 0xc941a883af023e 0x2b1c32580ed063e 0x12bc258849709b6)))) (q (q (q (w 0x1dbc4318b6b07de 0x2e2410089350be2 0x2d3442e886f125a 0x16cc4398af9100a) (w 0x70c228846f0f3a 0x142c2368b17171e 0x11b44e688650eba 0xc7e1ee80d115ea)) (q (w 0x189c1c1c84b0cbd 0x212e0a3852c8edf 0x216a57acbab1579 0x51c2974af98736) (w 0x2e1c49b8b80969b 0x51c0db885d100a 0x19342968325078e 0x21ac5a5859d095e))) (q (q (w 0x2e6c23f879d0bf2 0x27340e18b1710e6 0xf7418f80d10a16 0x2dae4308bc510c2) (w 0x1a5c06d8b3f1675 0x201442e8b870dae 0x51c0db8325078e 0x12bc29788730c96)) (q (w 0x70c4b5842f162e 0x11bc3ce8a3b10c6 0x189c32f41b78a16 0x11b40db875c878f) (w 0xf7418f89cd16d6 0x10bc4d740d181a2 0xc7e2ce8b44836f 0x192a4d7c48909ad))))) (q (q (q (q (w 0x135a4e6c3250c36 0x150c2904b3b892a 0x18745b74b6b829a 0xc1c3324b6f8c36) (w 0x2e261838630970f 0x147a5c7c7650e3d 0x2e243324b039606 0x2c6c3324b898cbe)) (q (w 0x183c16c8482972f 0x17e44358b9d8b42 0x18b41ed8395127e 0x2dc45c486650fc6) (w 0x219c4308bc70a76 0x27ec3978558974f 0x15644f484c09757 0x2ece5d5851f08a6))) (q (q (w 0x218c2468b9b174e 0x161a5d3c86110ce 0x19044c4858f046a 0x298c42e885b05c6) (w 0xeac4d283a710b2 0x2e7449f4bb5900a 0x2e7631683db072a 0x176453e8b890cca)) (q (w 0x17e42fb886b10da 0x14ec3f185f310de 0x9c25dec86110ce 0xb8c42c4bbf84ae) (w 0x2b245e1c3ab10b6 0x186c3308b19100a 0x1cb43c886130c32 0x171c2e685590ace)))) (q (q (q (w 0x21b428f85210836 0x2b9c49f4bc98bee 0x12dc3168297163a 0x21c453e8b890cca) (w 0x18fc2c785d90c1e 0xc5a5e5c8710c76 0x26940768859163e 0x2c6440284d70756)) (q (w 0x2f2c30d86110cc2 0x1cdc39886c7129a 0x2c7e24485d910e2 0x9ac1b08ac910b5) (w 0x106c30d86110b9a 0x19fc4a685231796 0x156439b8731163e 0x21b42ec8bab1792))) (q (q (w 0x2ef42f9886f0bee 0x21cc4308867174e 0x2c7e53186409593 0x21925d3c48d1765) (w 0xef442e4ac99592 0x12dc1b58391163a 0x21c45b88b890cca 0x18f25d5c53b0fc6)) (q (w 0x2c744a6824904e2 0xe441ca86db127e 0x19945d584b70c5a 0x176453e8b8916de) (w 0x17cc2fb886f10da 0x1aa43f187450bf2 0x21a429b85570a76 0x13c42798a1f10be)))))) (q (q (q (q (q (w 0x44426b4b1d90e2 0x21741c886649757 0x2ece0e581d70fc6 0x7042bf80b50c1d) (w 0x148420d81470b8e 0x2dbc30b40b58a3e 0x1e7405a871f0eca 0x217442d81eb05c6)) (q (w 0xeac4d283a710b2 0x4445d584db0912 0x17644328bb3100a 0x2ef658c8664816b) (w 0x148c5e5c4550361 0x17dc43685d9177a 0x1cdc35085f310de 0x18625e6c72d1366))) (q (q (w 0xb8c2e38bd18ace 0x147c42c885b0836 0x2eac24483ab074e 0x26cc3c88bcd100a) (w 0x17dc43685d90e5a 0x15745eac5f310de 0x21bc43680b517b7 0x17e42f985f710d6)) (q (w 0x287c4328861163a 0x2b2443884f50f82 0x21ca05ac87310ce 0x2ae45c44ac9978e) (w 0x2b264398ac9163b 0xb645e3c2d3127d 0x2e6c564886097bb 0x7a43e040b5816a)))) (q (q (q (w 0x2e6e3c286549593 0x127a5efcb7310b9 0x2f8626d84d301b2 0x163c5934be387d6) (w 0x2d8c42e860f0792 0xa342eb4b2783ae 0x2e4a5f2c6550cb2 0x175a5c9c1b10032)) (q (w 0x167c2c2474d8e9a 0xf645f14be787d6 0x155422880b517c7 0x2fa650f84df0a3a) (w 0x137c5f481c317b5 0x1f042fc886b143e 0x2f6e439887109ea 0x216442e82e315f1))) (q (q (w 0x135c402811503ae 0x184c30a84891756 0xf7c0d4845895f3 0x12245d584d3100a) (w 0x1bb420e8aff0a3e 0x21a457c82330e7e 0x1e44391870710be 0x174432a81a98f06)) (q (w 0x6a630e81a8883b 0x2db417185670c29 0x11dc3c8885b10b2 0x1e743b8839b073a) (w 0x75c0ea8b2710ba 0x1c1e1b5861d1646 0x114420e81a90cb2 0x6a630e886d0a3a))))) (q (q (q (q (w 0x195432c85d10e0d 0x147422881a90f1a 0xf020d4c61d10da 0xe8c531863d16f2) (w 0xe8e42e837310b6 0x10760ae8b931285 0x107442d839b0745 0x187441188691646)) (q (w 0x1c1e5e58afe883b 0x195432c85d10839 0x1a844d98785129a 0x1cb439787310dc2) (w 0x17dc0d4855d0e6e 0x2d4a0d4c61d0bf2 0xe8a0fac1ed03ea 0x1c1c0a687e303fe))) (q (q (w 0x19642e881f5100a 0x26cc3c2894d0caa 0x1cbc39886e10d42 0x70c2ae87370e5a) (w 0x2f6c327861d0352 0x13cc26f85f310de 0x13d43e08a1f09e2 0x45412241a990e2)) (q (w 0x20145d98bd483eb 0x17dc43685d91756 0x107427e8b88883b 0x1cb44d98bc90912) (w 0x6a42f9886f0bb2 0x107643985f710da 0x1c1e2fc8be310d5 0x2f3440281b909ad)))) (q (q (q (w 0x14742288707016a 0x2ae44a940b590e6 0x10743e08b69016a 0x1cb44d98bc90912) (w 0x21cc2ec81a90aaa 0x17dc43685f310de 0x6a45d388630ab2 0x9c41e98be4816b)) (q (w 0xbd433b87490ea2 0x18ec31f828d04ae 0x1e144a686550cb2 0x18742ac872f0e62) (w 0x208c43480b504af 0x17dc2fc85f310e2 0xf645ce40b58352 0x17645c4865f0cca))) (q (q (w 0x17e42fb886b10da 0x14e429d88730fc6 0x11442f9886f016a 0xfac2c240b58aaa) (w 0x1076208860e8353 0x25ea383c11109b5 0xfac2c5474987ea 0x183c5ee84828ea3)) (q (w 0x163c5c483d907b6 0x197c30d83070c76 0x29024bdc8710cca 0x702520c1cb03c6) (w 0x2be60d5880502ce 0x21741e48b631645 0x1f457c43b5876a 0x157a57cc0ed0386))))))))) (q (q (q (q (q (q (q (q (w 0x1ba439385511482 0x183a2a8c85f10d2 0x1aac49f858f052e 0x4f409f803904c6) (w 0x1f041f084c701da 0xe62af81c316d2 0x2ecc40281670a59 0x15442a487e30abe)) (q (w 0x1dec4ed87330072 0x12dc25787710ef2 0x2e244bd83070966 0x21cc2ec86650cbe) (w 0x287c431855508a2 0x2efc31f403990ca 0x200c42e42638c76 0x216c0eb82e3060f))) (q (q (w 0x14b40b38171100a 0x1854309855f0912 0x1dc43bd87910e66 0x1d1439f823304c6) (w 0x217c43486a90dda 0x18742a385498bfa 0x15462fb854b0fc6 0x2dec0b885bf0a61)) (q (w 0x2dcc42e837310b6 0x1cc43c2894d0cae 0x14c62e888630e5e 0x59c40281d717bd) (w 0x218c298855f0a5a 0x13042638489143e 0xed2298ca1f10c6 0x18fc1b581c3064a)))) (q (q (q (w 0x1cc43b886570abe 0x1c444ea89db0f0a 0x15441fe83e10a62 0x287c43184510ba2) (w 0x152c3f188710c3a 0x17dc43688650072 0xed605a85f910d6 0x14c62638af908b1)) (q (w 0x1f8c30e85f70a91 0x218c5b983a28a93 0x2f7a1d1c8710c3a 0x183c15883a3077e) (w 0x1b844a6863b0b1e 0x218c2af87370e62 0xe8e438861d143e 0x1f0424180e90179))) (q (q (w 0x163c19281290c1e 0x1c0c4a6863b0c7e 0x106c215853107ba 0x3b41d181c30a52) (w 0xf8426084c70912 0x1554228854907fa 0x18742a38a1f10c6 0xe42a587e310e2)) (q (w 0x17e42fb886d10ca 0x98a05ec3b5016a 0x9ea094c6a90e8a 0x159c2e48291074e) (w 0x14bc24484350c26 0x2d8c40281670a5a 0x18ec2c7860f0abe 0x276c3b187310ee2))))) (q (q (q (q (w 0xed405e871113aa 0xe42a5861d0fc6 0x17dc4368a1f10e2 0x2e2201cc0b510ca) (w 0x151443980bd8bb2 0x17dc43680390946 0xe8e0b58a128073 0xed630985670b09)) (q (w 0x124a01cc0391561 0x33e30a8613019e 0x187409487710f22 0x8ca094c9eb0e12) (w 0x4a637681290e7e 0x10d421589550f0d 0x171a298c5290a5a 0x159c2a4c5db0856))) (q (q (w 0x122424a861307ba 0x157c5b487c10a62 0x1dc43bd87910e66 0xfd454d858a8aa3) (w 0x14b421a816b1426 0x11dc3ce46a98a52 0x51c0b388050eae 0x12541ee842b0a5e)) (q (w 0x154431d858f0d52 0x18743f1812907fa 0x217c434854b0a8e 0x21bc2fb886d0976) (w 0x21942fc886b0be6 0x2e242598a3a8253 0x4a22a8c5d914fa 0x21b42a888730a8a)))) (q (q (q (w 0x21c42f985f710de 0x4a601c80b510ca 0x14bc24d816f1425 0x44c58a46ab8a52) (w 0x2b12381c8250232 0x10d41ee8a1307d6 0x1d2435547798856 0x14c451d849b0ef2)) (q (w 0x17e42fb886b10da 0x137c432854b0fc6 0x21b23bcc4f50f82 0x17cc2fb886f0aa2) (w 0x219401c877910e6 0xe64388129016a 0x4a65f283d304c5 0x95e2fb85f904ad))) (q (q (w 0x1dec3bcc7330ab1 0x95c43985d912f6 0x208c43485f710da 0x21bc2aa887108a2) (w 0x156a12bc0390be6 0x26a42ad47879346 0x2e5439b4803877a 0xde41718a6a904b)) (q (w 0x5bc0bf87e310b6 0x10d442c8533028e 0x135c5928a13022a 0x13d43e084df16be) (w 0x269c06741158c3a 0x1d3c384823317ca 0x25ee37689eb0e7e 0x201423e81d50f39)))))) (q (q (q (q (q (w 0x1d9c39981110aba 0xfac2b384db0c26 0x25ec21e83dd17ce 0x16cc08a8489092a) (w 0x13cc26f885f10d2 0x1f0443284f109ce 0x15dc30e85fd09ea 0x17e44354115978a)) (q (w 0x287c01c811512f7 0xe64388257016a 0x95c50f85511789 0xe443980b510ca) (w 0x1ac411d40399562 0x59c04881c0816b 0x1f043f1879d021a 0x70c5b481e303d6))) (q (q (w 0x4564d2885d100a 0x95e2c6840d0b0d 0x6ba2a8c3f509b5 0x42c5094a6b8d86) (w 0x37424e4af98226 0x10ac5ab8b158a5e 0x2ad44334b2787b6 0x3425a9c3d90072)) (q (w 0xe44338b5788e6 0xb8c0ae8bac8073 0x2de62c2886a96bf 0xc1a5bdc0f5098d) (w 0x2d4c01c43078672 0x13e42b240399562 0x11e45ab4b53956a 0xf642048be088f3)))) (q (q (q (w 0x26be07689ae96af 0x2e225c9c2330c25 0x11e45584b9d8bca 0x37421c852e88f3) (w 0x10e656e849d001a 0x2d2a4d7c9af0a41 0x10ac1ee850f095e 0x15725d5c52d0a5e)) (q (w 0x1b442a58bad8e66 0x51c0b3835d0fc6 0xeac42c82e31756 0x20142fc886b1646) (w 0x2af44124bbf8072 0x217459183ab0abe 0x2efc3e084e9134a 0x103c5564825900a))) (q (q (w 0x21cc41283d90b4e 0x219c4028b550072 0xf6455648259562 0x1f041918bab0a2e) (w 0x21ac2ce8b69022a 0x2ac440280390bf2 0x28c2412c867104a 0x1e141df865b0562)) (q (w 0x157439b872f0dc2 0x269442e8b231463 0x2eae01c897b0b3a 0x10ac5dfc50507b9) (w 0x59c24a852f155a 0x28c2354c59d0d52 0x167435487e30a96 0x1acc04f46a990e6))))) (q (q (q (q (w 0x1aa44bd46b38d4a 0x20144d2885d1646 0x1aa6558803910e6 0x10d457d840d1559) (w 0x14bc51d84db0856 0xc8c28481110a62 0x20145b481150f82 0x44601c84510d52)) (q (w 0x218a298c59d1461 0x44643388250222 0x97c297896f0c99 0xa5c1cb893f02ce) (w 0x199430786270c52 0xe9c2ec8a7d0b3a 0xe440289a51562 0x2194088886512f6))) (q (q (w 0x111c2f5860e8223 0x914297822d04b2 0x161c1d580350646 0x1862354c59d0b0a) (w 0x2164171835d171a 0x2c8c1d383ab10b6 0x268c32d4825900a 0x152c1bc8a318aba)) (q (w 0x2e3601a82449647 0x16125e1c3a71785 0x157a5c6c587171a 0x102c5a14bc989be) (w 0x168c1d58585171a 0x21741a687c09797 0x141426d4bcd8c9a 0x137c3254bd587d6)))) (q (q (q (w 0x4460888bc497b7 0x2ab25bac5d916e9 0x2f762ce8b4b095e 0x265e296852f132e) (w 0x2d0c326831d1719 0x10ac1ee431d8b0e 0x102c26584fb0a52 0x161c01a831d157e)) (q (w 0x2f1c2414bdf8b0a 0x16fc5e3c60f04be 0xf641ed862b0a52 0x2d2c556864d17ba) (w 0x19225f4c59d17be 0x12cc1e08beb864a 0xac416d896f10ba 0x157c4d485bf0c1e))) (q (q (w 0x137c2df860f16c6 0x12b45df849c9353 0x11dc4d4852901ba 0x2fa426f87570f3a) (w 0x16744cb814717be 0x17e42f9886b10de 0x265e433803908a2 0x171a4d4c34d10b9)) (q (w 0x13ec1ee4b638bb6 0x265c0884bbf8a0a 0x19c13d499790ca 0x171c2e785e317bf) (w 0x2fb62d1858497d3 0x15420d4c5a30351 0x13842ac411d823a 0x102c5a24bef8a8a))))))) (q (q (q (q (q (q (w 0x143c1ee4bf18b0a 0x212c59f4bf38a2e 0xd9c5ef4bf58912 0xf642d38aac86cf) (w 0x19644e683bc97bf 0x97c49f49cd86e6 0x183c314864d052e 0x176453e859d0cca)) (q (w 0x2c5658a852897ef 0x2fe62f08a230cc9 0x2fde01c8bf71561 0x21725fdc5df07b9) (w 0x157c57387370b2a 0xdac1588297127e 0x199430786291766 0x137c2ec8a7d0b3a))) (q (q (w 0x2ac601c8bf71562 0x14bc5fc83670b9d 0x2b9e1a6864c86cf 0x4444338ab112f5) (w 0xdcc1de4111932e 0x2ff61b983be932f 0x291a5ffc59d0639 0xd74178808705ca)) (q (w 0x1a8433f83bd0362 0x4445e242e58dc2 0xbc62158b088223 0x30060e880f515d5) (w 0x300e1ec84111559 0x2ff2088c4790221 0x24fa602c85d125a 0x18ac5e3834f0bba)))) (q (q (q (w 0x2d2c5ef8aad0c9a 0x17cc435886f0b3a 0x2ab2603c4510bf2 0x21ac43783db0b3a) (w 0x301e2fc85f3180e 0x2e9c27487c10072 0x219c08888730a72 0x302e5d6878c9813)) (q (w 0xf6c5e385d10caa 0x2ab4326861b0c56 0x2f8c2ce8b4b16d2 0x301c435886f0f82) (w 0x219c22885f90be6 0x14e4604886310e6 0x44428e886710e6 0x26bc0d74bc78072))) (q (q (w 0x197c5e58bfa935f 0x185c30c861b0ace 0xe543324bcb9786 0x8cc5dc4bfb8bc2) (w 0x2f1e5fb8bc69773 0x193219fc33f0c99 0x17642d4860f04be 0x301e314893e97ef)) (q (w 0x25ea564cac910b9 0xf6c0684bc7978e 0x17cc50140d187b2 0x15ac2e34a038bf2) (w 0x30362bf85c69813 0x16b62d6822f0c65 0x2f1a501ca030071 0xe5449f4bc788f2))))) (q (q (q (q (w 0x2f1c5e24c0f8726 0x21bc0418baa978f 0x14243e081e70be6 0x14e426f8ba710c6) (w 0x2eae5e380390222 0xec201804d0dc9 0x2eac05684590156 0x2bfc28f848b0922)) (q (w 0x10f4411885f10d2 0x14243e081e7177e 0x1a2c01c8ba710c6 0x1cb44d987010e6e) (w 0x137c08885390ab2 0x122c5c8404d978e 0x122e4b785c68807 0x186431080cb0841))) (q (q (w 0x122a065c4030c26 0x100c29080cb0ace 0x1154056803b007a 0x1a2c4d98791009a) (w 0x1e7439b872d03ce 0x183c23b82b10ab2 0x21a42fb886d0bb6 0x17cc437859d1046)) (q (w 0x14243e084fb177e 0x14e426f8ba710c6 0xee5e380390222 0xf6076811b1761) (w 0x198a026c3731581 0x32e29d87e3181e 0x100e29d8bfb0fc5 0x21ca245cc0f0cd1)))) (q (q (q (w 0x21ba558c03b1562 0xf042f982b10c1e 0x2da42af87370dc2 0x14242ef87c1157a) (w 0xe45e384df177e 0xf840b086e48073 0x130429280c70206 0x1d9c38b8723098a)) (q (w 0x159c29b85350c32 0x218c5f8848d174e 0x217442c885b0072 0x26941d58bc3074e) (w 0x217c4348ab1100a 0x137c08884511046 0x280c01d8873178e 0x1c5c5e94103978a))) (q (q (w 0x12342b386190ece 0x217401c886317e2 0x20144d283ab1786 0x40c20f886d1562) (w 0x2f1c26f811108a2 0x219c501803b10e6 0xee5b4855a8073 0xe623c803912f5)) (q (w 0x14c2081cb431719 0x7a42af411186e6 0xcf43e0885d09d2 0x1cb42ac441f8682) (w 0xd1c56444798a72 0x3024bdc93f1746 0x179c3304a0380ea 0x2b06031827a9563)))))) (q (q (q (q (q (w 0xe6c4d2897f10b5 0x301457a83c09593 0x1f4564885d125a 0x79c37086a11306) (w 0x24d43ce873707de 0x118c232855910de 0x2efc28484fb0f82 0x24b601c886109be)) (q (w 0x186407b835905cd 0x143c311857b0f82 0xf7432a865b07ca 0xf4c22086f50d7a) (w 0x285c33a8673087a 0x148401080c700ae 0x1e1426084c50a3e 0x1cbc4ed89b30f22))) (q (q (w 0x123457ac5590e5a 0x208c42f892d10c6 0x16cc20a84df0072 0x117c5968824925b) (w 0x159c350867f0f22 0x1cdc39684cb028e 0x15644b5852f0b8e 0x14243e0844d16d2)) (q (w 0x218421784df177e 0xf6c58a48258072 0x12b458a4b2d836e 0x2194217882512d6) (w 0xe4430892d104b 0x1674435492d90e6 0x2e4643685f50eba 0x251a496c867125a)))) (q (q (q (w 0x2b242e68c0516aa 0x1a8422f802d00fa 0xfbc2c581e70dc2 0x21bc49a879d0e6e) (w 0x113423184650ab2 0x2efc28484290f82 0x2b2601c886109be 0x2bd25aac5db07b9)) (q (w 0x2b24431848d081e 0x137c01c882310be 0x6f44194ac98b66 0x13042448533028e) (w 0x1cdc39686a113b6 0x209257ac07d0ab6 0x209601c88611592 0x11e2564c3ef0b09))) (q (q (w 0x21cc24684c113b6 0xc8c2878b8a9747 0x116c29583dd028e 0x276c260848908c6) (w 0x156c39b872d0d42 0xfcc1ef840f09be 0x1f02191c03910c2 0xf743ce850f03ce)) (q (w 0x2194191846308e2 0x2b241ef88631746 0x1d74435840f0b0a 0x2094436856d0bea) (w 0x219c01c8861125a 0x25aa191c87309be 0xd8c13d4825895a 0x2fe433285cd00c6))))) (q (q (q (q (w 0x24d43ae83ef1306 0x13ec2318447089a 0xc8c01c8861177e 0x14846078b8486c7) (w 0x1cb449a89b30b4a 0x2e442ac8a7d0cc6 0x24d2496c4df0c86 0xf94259857714fa)) (q (w 0x285c21e83d307ba 0x17d45bc4b858b66 0x2e14436856d16f3 0x15c06386750dea) (w 0x147c29083df0042 0x276c4d984c1098a 0x24b420785590e5a 0x217c1b18863091a))) (q (q (w 0x137c43380391046 0x26c41943638646 0x1a844c1883380fa 0x126c265855b0e6e) (w 0x1f04294814716d2 0x142427d8427138e 0x137c01c8861177e 0x2e162138b14925b)) (q (w 0x145e28b850f07ba 0x116c2f4860916f1 0x14a414f886d0ada 0x12b455c866312d6) (w 0x103c28c83db0966 0xd8c432892d0a2e 0xc8c433803910c2 0x1bd41e983e48647)))) (q (q (q (w 0xd8e0638675142e 0x147c290802100ae 0x26cc1e9c4c50982 0x14662ac872d13b6) (w 0x1ae2496c05906c1 0x2aca35cc2bd0d46 0x2c5c1ee4b798c4e 0x2de61ec8b789717)) (q (w 0x2e442fa8ac910d5 0x117a5d1c86d0ada 0x2c5c5f04bab811e 0x116c5844bb187de) (w 0x2c265ab8be107ba 0x25604a808f1425 0x10cc28f8703166d 0x289c04a845f0836))) (q (q (w 0x136c25784971696 0x2df41f7848917c2 0x251a381c51d10ce 0x117c2e5802b0136) (w 0x122424b851f0836 0x171a2e5c4d309b6 0x26cc2e5c5cb08b6 0xe4430855d0e5a)) (q (w 0x1e743048b4f128f 0x2f1601c886108e2 0x251c39785d11735 0x7ac5e649478aba) (w 0x191c30d894716d2 0x118c3ce83dd178a 0x1c0c2b5893508e2 0x219c01c886116ae)))))))) (q (q (q (q (q (q (q (w 0x2c225abc3230a3a 0x2d5c2b58873162e 0xc8c28e8ba30e06 0x1092381c03910c2) (w 0x1e7237dc9eb0df6 0x21740cd81eb00ea 0x1f8c1a6897b01d2 0xdac0c5864b158e)) (q (w 0x195432d83dd0c36 0x70c0a388731806 0x1864179859a8317 0x189c1ee42f38c26) (w 0xb8c0eb8b649613 0x107c1a6885910ba 0x184c30c861b0c96 0xedc4d4864a96af))) (q (q (w 0x175432a86070c36 0xede2c7859d10de 0x1bac2ea8b590c8d 0x1cfc37c86ed076e) (w 0x1d943c18b570466 0x1c8438f89b30cf6 0x2fbc2bb885f10d2 0x13a43e084e50aba)) (q (w 0x13a401d43b78ab2 0x2d2c37c8bb88077 0x17562bb886f0dd6 0xbca390c5e10cc1) (w 0x1bb43b5873f0466 0x2ccc42e49a987aa 0x1314010836296b3 0x66a1b1c0570982)))) (q (q (q (w 0x283c07481fd00ea 0xd1c1a6893f10ba 0x186c1b5864b158e 0xf7424386550cb6) (w 0x1bec3e0843d0882 0xd8c27284e109d2 0x17540a380570bfa 0x1e443c2851f0a42)) (q (w 0x1cb439789db1366 0x219c411885f10d2 0x283e4398577091a 0x19dc5e186230c2d) (w 0x9fc0eb82b9100a 0x21a41a6897b10ba 0x2c45cc434d9046 0x12dc09f814501da))) (q (q (w 0x163c30346238c96 0x188c20f834d171a 0x8cc2438b430e82 0x17545ab85fd0ace) (w 0x1e2c4ed87910cf6 0x11041ee818b0f06 0x106c02b86fb087a 0x13a428f85210f82)) (q (w 0x15641db81c309ca 0x300c5078bef0aba 0x219c42f886910e6 0x62e2bb848d10c2) (w 0x168c3238bbb0639 0x26a421e8b1707ba 0x14841b184e509c2 0x276c4d987910a3e))))) (q (q (q (q (w 0x18d4411885f10d2 0x193c2bb85b3091a 0x117c5738b58869b 0x2c5c1ee83e90b46) (w 0x106c02b86fb087a 0x217c434851f0a42 0x2e2a1dbc5b310c2 0x10f42b3831d0822)) (q (w 0x1c7c3b289a916ae 0x139427087c1076e 0x1cb42ae85590076 0x15dc0c5864f069a) (w 0x123431a885f10d2 0xc8c01c870310c6 0x171a01dc5b310ce 0x184c0c5c61b1642))) (q (q (w 0x19521a6c41b0af6 0x139437d84410316 0x106c02b834d0982 0x1e443c2851f0a42) (w 0x1cb439789db1366 0x16cc246885f10d2 0x11a423183dd0946 0x2dd428f405790c2)) (q (w 0x1cb402b89b310e6 0x11c43ce8b4f0aba 0xec435856b126a 0x21843818863091a) (w 0xee43383230072 0x13a40f487130981 0xd0419e87c110ba 0x21ac2c2810307be)))) (q (q (q (w 0x15b45c885f50c9a 0x218c246803b10da 0xee19188670e06 0x20140ea89630ab9) (w 0x1f404a81bf0f3a 0xe4430842f08be 0x136c5d1805781da 0x218c5be83ef0936)) (q (w 0x2c520c5c03910c2 0x12bc4b5433d962e 0xede2748b46869b 0x107e264807d12e5) (w 0x191c04a857f08bd 0x12bc24c8a27036e 0x25ac58a8bdd07b6 0xe4430842f067a))) (q (q (w 0xec432818b0976 0x40a0c5c8670646 0xf72081c64d0682 0xf6c5c2433d8ede) (w 0x16742eac33d0683 0x181e2b6831d0b46 0x62c2b68b910639 0xd34590418b8646)) (q (w 0x300c512862387ba 0x173c14a8367089a 0x19ee2b5842f0b8e 0x2e821e3c3c707b9) (w 0x21940c5886b0cf6 0xc8c01c88610076 0x62e0d988048077 0x20ca191c42f1659)))))) (q (q (q (q (q (w 0x1dac179467b828e 0x130401083e48df7 0x17fc32a4703898a 0x62a3b7c61d0c76) (w 0x62e03e80ed037e 0x6fe1ee85df1711 0x16fc5b4818b08bd 0x25b427e87c109ba)) (q (w 0xf4a3c5c4ad07de 0x1e2c43183d3891a 0x1dbc43981bf1572 0x276c4d98785129a) (w 0x1cb439787310d42 0x137c20785590e6e 0x16cc438882310be 0x15dc437803910c2))) (q (q (w 0x16fc5b78b028f17 0x159c04a845f0836 0x2f844b68a27092e 0x2df41f78be30912) (w 0x14624b1c86510e2 0x258c4318a1f091a 0x208c42f85770f16 0xec433803910c2)) (q (w 0x146649a88650b66 0x1d2c5e0861d0251 0x1e144a685fb0e86 0x1cbc39884b30253) (w 0x103c231855907ba 0x16cc01c886109be 0x2f923a1c5770bfa 0x1d943c486550882)))) (q (q (q (w 0x1be411986131606 0x18742fd86eb0e96 0x12242578a7d10e6 0xfbc3a18b7d17c2) (w 0xe443085b30aee 0xc1a2fdc5fd10ca 0x21cc30e863f0da6 0x1f044a68a7d16d2)) (q (w 0xf744aa87310966 0x137c20784630ab2 0xc1e01c886110e2 0xf9e1ec83e717c1) (w 0x172a369c61d128d 0x26cc36988730bb2 0xf745a7855d0e5a 0xf9c23884630f3a))) (q (q (w 0x21c42fd856b060e 0xc1e432803910c2 0x11e44ed879104f1 0x2e4a13cc48d0c3a) (w 0x11e437587910df2 0x12342fe861d04f2 0x106c2bb8c0884f3 0x26cc580851f06c6)) (q (w 0x1e743968b4f13b6 0x21cc2ec84710ab2 0x218c50f848d04f2 0x217c4328519060e) (w 0xec43888671046 0x9e601c88610b66 0x122439685670ec1 0x103c2b1855912da))))) (q (q (q (q (w 0x218426f893507de 0xc1e438861d0072 0x2df426d849b00ad 0x15e01c886107de) (w 0x6fa183c307126a 0xd8e207896b095a 0xd8c02b856b06cd 0x2184217830710e6)) (q (w 0x25343b743078072 0x156439787310f0a 0x25ca23cc86f06c7 0x37451384c1012a) (w 0x25ac29781bf0912 0x6f44024519885e 0x122425f85330366 0xcdc02041bd80fa))) (q (q (w 0xf0405686830672 0xf9442e892b0dea 0x6f4262802116e6 0x1e7403e8b4f15ea) (w 0xff41f4846b08be 0x1a8434589db0a32 0x156439b872d0dc2 0x21cc431886f0aee)) (q (w 0x21842178a1f08f2 0x219c01d88710072 0xec4338307126a 0x25544a9404184f2) (w 0x219c02b8463104a 0x157202bc03910c2 0x1e34399847116a2 0x1764439861d0caa)))) (q (q (q (w 0x15c2b585c70ba2 0x10bc01d887110ce 0x10401c886104f2 0x1cc41a6812880af) (w 0x11a42ac83dd0e5e 0x21842d9857708c6 0x1e32056c5fd0072 0x21cc30e86550ef2)) (q (w 0x15ac2e385d10bb2 0x10402b8a1f015a 0x21c44338279085e 0x10601c88610076) (w 0x2f8424b8095144d 0x6ca02bc3ef16fa 0x125c4028afd01da 0x119404a809707ba))) (q (q (w 0x2be43e040ad80fa 0x4a626f84f509b6 0x6f632086030781 0x19ea13cc42916c5) (w 0x10bc4b5852f0936 0x13044198972860f 0x14bc244814701ba 0x26ba23cc42f12d6)) (q (w 0x2ed455c8b4f177a 0x163c31d861d10e6 0x253401c88611592 0x1cc435086c71366) (w 0x219c2ac87370e5a 0x1e74304886510e2 0x25b423183dd08e2 0x2b24208803b07de))))))) (w 0xe443080410ada 0x97f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(28,1425487),(29,136904231469148),(30,86446129026652080552804378),(32,129207650074716),(38,309514329667067985550121500704),(43,4868350300882440399165445757059215),(74,932340790176391311),(77,113810124980367),(79,1342130966025822218),(86,5801341139929928244084343875690528),(90,1819510327235371014),(94,1139547061341741268),(101,76473560885451966210875483),(103,111838108835818465202454612),(104,15101239470),(109,10551929440373620023313),(117,977380085656101010),(120,269902967976462551764787347462),(129,75264192600716640590872729),(132,4612208486017445355549),(136,5050916748228279694518374927654944),(138,8080457604843490779166),(142,1040450275608289415),(148,64987068498641716708647001),(189,9334921783996583198868),(193,981886983952629915),(194,3383607),(197,1288125161074188320),(203,1666395640714379335),(212,1121523315976626377),(219,76171182131347190535807180),(222,931027628072796158036596424736),(223,1139547060938899656),(250,64986183027920525952475270),(269,91819019944070),(270,94018043199622),(271,98416089710726),(272,124804368777350),(275,14905419600110310195234),(276,92918531571846),(277,95117554827398),(281,194620672491619),(285,1324114368224616454),(288,1044962122311065775),(290,819750800968704134),(291,1035927981531652230),(299,127008761258150),(305,931039717331005828323848421448),(312,13282160193960348811304),(314,1062978718233223343),(316,1085496717980852429),(317,837765199746654346),(318,1053944578930204810),(366,8855301946026721869968),(370,324018202255914452185344183967973622912655174154797066),(371,11289668611578937106450),(372,837771247731761298),(373,102266796671155),(374,102266796662930),(376,1139539913509396685),(377,112443752373287389384835154),(381,2629947),(387,708172734943782168722112897056),(398,9187523510829668040878),(399,75264524642109967228846280),(401,76171182131347190535864527),(414,9335174029561348849864),(415,1121523865061089449),(416,120410886234317),(422,1103511116020621519),(433,4612231016111217016920),(434,11677417526),(435,9335110971468977619118),(449,1139544862251368652),(465,8080457616942011859078),(474,13651635576665499664466),(475,12618009843415447429145),(483,1139547610761756872),(489,471007622465586624150619931874369603125282),(490,14794739153262386675778),(498,12027736546106405347334),(499,981903480452669641),(513,76473228844061388218015835),(515,15532626932808100134920),(523,977373487780929670),(526,132506990485680),(527,103370795438872269179502607),(528,2028466290842674116885172300431366),(530,12175328513094859710474),(540,8634062632476437233868),(572,6937292257183815031111737320071200),(581,9335151509360161915037),(585,12470404365078758055954),(607,69823731205992784662855768),(625,122408203798455938494070850),(648,136904298930380),(651,9187464956337125449881),(664,5050916748228279694518374927663136),(676,1085496717980950733),(680,1040450275608019079),(688,1697910392007360544),(692,129757607059595),(693,1884387),(694,1917155),(713,20106703344301110340738612848971055138),(714,1950094376806252576),(717,13724936103172250435636),(726,76171366621309774797111496),(727,9150670557827942449320),(746,626472924366164547869358022856),(747,13429734148749316948012),(771,5132066194594120566260494885314734),(785,5050916750045727257143868581839048),(786,118211795427475),(795,1878069771875745852),(821,14351864145614343323654),(822,8486466158039661658246),(823,14499438098204019736582),(824,14315123789751604543522),(825,14942159955973048975366),(826,15089733908562725388294),(827,15089887040847405711394),(828,3449143),(829,86445833838204058858545184),(830,3514655),(831,3547451),(832,37782916774058281973399612),(836,3481873),(839,931024605758134528723592339478),(840,3514649),(841,3547417),(842,3416349),(843,3383583),(847,1121530462063755417),(848,3547423),(849,14499591230488700059682),(850,14647165183078376472610),(851,14794739135668052885538),(852,5111783787106199814675284368933023),(853,8080642289267020898438),(854,120406859243667),(855,3186983),(857,262473513392650549699564290058),(859,3350827),(860,277328793864097631546246447120),(863,1445687919737495574),(865,157786428899360),(867,3547447),(868,1445688469694636058),(869,3416379),(874,80273610948675),(880,3547457),(881,3187043),(882,2028448957264014187361744988487686),(883,1783487032204247118),(884,14647165200672710262850),(885,1765472633694765134),(886,14942313105852063088706),(887,15052993570294320398402),(888,3187015),(891,1819515829223211086),(892,3219811),(893,120906233110589793607778386),(894,3285323),(896,3383631),(897,846849518089030855946956030024),(898,3481935),(899,972895730300870809),(900,3187027),(903,136904298897568),(905,1544788004676763680),(907,3514711),(909,963870381923000374),(910,2842911),(912,1139544861915447469),(913,3514715),(917,711649014735487006),(921,3514721),(922,3252579),(924,1035908187906162790),(925,1080944184179867760),(926,702641815480746012),(932,1040450275608043655),(934,14610325769466728251436),(936,1044962121573015718),(937,1116972981198831736),(938,1053922586415644778),(939,3579064710499651502097),(940,3579060201952221806617),(941,11585118278274758623261),(942,16108044462),(943,810746350761476242),(945,3416435),(946,3449203),(954,3088737),(955,11806208973589243494429),(959,1562766664964194318),(960,36574286084332234618626073),(962,3416445),(963,1715924790516842528),(968,3383667),(973,1950089428668399638),(991,684627416971264024),(1008,1544784705470677018),(1025,29319845722916825407619104),(1042,1058466323519676623),(1044,819735405792378934),(1046,837749804301860922),(1048,864771402066083904),(1049,86445833838199110853984282),(1051,927821796849270862),(1053,963869287847886934),(1055,981864992377716826),(1057,1008886590141939808),(1059,1080994218401956029),(1061,14698561563),(1063,8296213655892576140887563882840074),(1065,1012672734756945604285477224482),(1067,1135006073687965820),(1174,11584893080700599877643),(1175,15436726385),(1176,14564360396),(1177,113813011112078),(1178,16108011694),(1179,2629919),(1180,1445673074652561430),(1181,9150621011629736509529),(1182,9150593972441799458873),(1183,98967724851368),(1184,9150666047626010296409),(1185,10551947470165694996502),(1186,5801383230797183359292692140400662),(1188,1950094376537817120),(1189,1292568830941724704),(1190,3449209),(1191,1697892797673570336),(1192,8264979067335235330075),(1193,1117015867454554264),(1194,119311441690777),(1195,26599578134303431016497166),(1196,207264452116512),(1197,4464634536726706454560),(1198,1585320401054474271),(1199,8486484160886587252763),(1200,3579082699059637731342),(1202,3088695),(1203,3383611),(1204,1967621540027749857050216506998815),(1205,129207314825423),(1206,9150666051479267770566),(1207,14564360395),(1208,14228775057),(1210,86441553801713007995387935),(1211,708131022280062442320593084447),(1212,8855139778499468304443),(1214,16108011627),(1215,10551947470165694996494),(1216,86441775180659589822799886),(1217,977397681265098894),(1218,1008885485730537503),(1219,7637848342013284106256),(1220,11437526296992653131814),(1221,11806479192865622130736),(1222,10551974489564368805902),(1223,1445688469694595114),(1224,309514328670813196232205615135),(1225,7490080713748104462364),(1226,2271899778577775247328590166507564),(1227,11806479192865622130720),(1228,123709756276890),(1229,2028478672963555933725056765018140),(1230,1121523864993988761),(1231,1139543212648317130),(1232,19647258394216945615552526),(1233,3121505),(1234,1581086),(1235,3121523),(1236,503638508511075218679651506835639709007938),(1237,176478126571552),(1238,3121473),(1240,707150362641645626),(1241,3383643),(1242,2892123),(1243,2842939),(1244,2580767),(1245,3121499),(1246,1134987379708313724),(1247,2028448957264014187371642338213922),(1248,15101231311),(1249,123709622444185),(1250,123708950970521),(1251,120410416455834),(1252,1589806406616612896),(1253,36574286156372784414244886),(1254,7708108006276379231926934898696224),(1255,2629943),(1256,1445686270402805782),(1257,2810167),(1258,3449175),(1259,2810143),(1260,26599578080260235488083990),(1261,3383639),(1262,3088727),(1263,2547999),(1264,7896026205551691227270),(1265,9150548936445525671993),(1266,1396148323769171990),(1267,9150593984536427307062),(1268,2892119),(1269,14315123807345938333762),(1270,113260301787166),(1271,131955221053470),(1272,113262583488576),(1273,131955221332032),(1274,1400652473420890154),(1275,18136064257745605194104854),(1276,1414163272303042586),(1277,3416411),(1278,2842967),(1279,1544785255830536218),(1280,9187528005075795230806),(1281,53199119357155448965939336),(1282,120410617798795),(1283,131957100101662),(1284,126457662914590),(1285,128656686170142),(1286,1134992872366907451),(1288,19647110820264355939139598),(1289,95667310641286),(1290,126458200178774),(1291,262466865186225991416331452422),(1292,16108044391),(1293,8486340030308973068315),(1294,96718677800160054363815961),(1295,1117010367009792089),(1296,9298167939323382202461),(1297,129206173802669),(1298,138554573168812),(1299,131956429463696),(1300,3039547),(1301,128657491845258),(1302,3039553),(1303,176479401689138),(1304,4612172460519632371744),(1305,1116998273120780461),(1306,1711436585998450748),(1307,1715907196183052320),(1308,37783211921949166198521888),(1309,986407080080089262),(1310,3039543),(1311,968387732895285383),(1312,95664021446685),(1313,19647258443769737266855962),(1314,119860996235419),(1315,2028404384168011861222355525255174),(1316,1693481561117065272),(1317,3121467),(1318,1135043456143368222),(1319,3088755),(1320,1670866251771428886),(1321,227056936566834),(1322,9150639008432972570679),(1323,1666400589724663858),(1324,36573843362457421347078166),(1325,1396148323836420118),(1326,1441255788969918496),(1327,1116976274834137143),(1328,1445688469694529562),(1329,864791195691196473),(1330,6863008486290155315225),(1331,132505379922124),(1332,1414162722278686746),(1333,3579082699059637731350),(1334,129207784136843),(1335,1058466322848465038),(1336,72846488503903778604712080),(1337,11806461178466844147744),(1338,1139543212648317098),(1339,203426093613106),(1340,16979501117),(1341,1418664672638681126),(1342,139104597450987),(1343,7084261359569871495198),(1344,1666385743700254775),(1345,136355885293748),(1346,1445686270402904086),(1347,16980082805),(1348,16980476085),(1349,134704537428114),(1350,1044962122311188519),(1351,1135020363916157006),(1352,1058466323049865370),(1353,139104932765884),(1354,9150449786876590481433),(1355,1040449725315760270),(1356,7084252354570109820987),(1357,118211594215559),(1358,8560262133282249809984),(1359,968389931986108566),(1360,134704738697416),(1361,123709622509772),(1362,7084401006900703273116),(1363,968389382498336903),(1364,972895731240755350),(1365,119311240364231),(1366,1135044010866049236),(1367,13872496542762007986201),(1368,1139544862318100653),(1369,9187577558973267247304),(1370,16175079636),(1371,15101141152),(1372,139104060383445),(1373,120411087610058),(1374,819750799894126649),(1375,977398780709625990),(1376,837765199746654351),(1377,7637843847213575487627),(1378,968386083359498375),(1379,136905573990569),(1380,1044962122311327951),(1381,1292581477406097430),(1382,10551929440923711389721),(1383,15235342503),(1384,123709622419609),(1385,309504657042854804172140847118),(1386,15503794342),(1387,1292566082363932698),(1388,1121520016703504534),(1389,139104597024941),(1390,1053962723422486732),(1391,16926990841650492131688462),(1392,11806479192865420607517),(1393,36574286084320138514333728),(1394,8855450584058294812829),(1396,188572754444320),(1397,3579064714900315308054),(1398,9297978704020017471542),(1399,2271889873848535090615370251567138),(1400,3579064684661128249366),(1401,3579064684661128249358),(1403,10551803340134145040406),(1405,64987548258139110620332170),(1406,1040449725517127830),(1407,12765709902292852490266),(1408,29319845736440270149648410),(1410,900821639964467334),(1411,127006881423399),(1412,1139547611365736648),(1413,1139539913509298381),(1414,1441240395807162424),(1415,1544765462205054998),(1416,1292563883072307222),(1417,16926990841650492131721238),(1418,120410886275274),(1419,9335174026811361894574),(1420,9334903777290224918555),(1421,6973711528656550731867),(1422,139104865845465),(1423,113646111413250244704272472),(1424,1121530463809020120),(1425,4612172460517417549853),(1426,118761685926023),(1427,129207314858189),(1428,932356186828890247),(1429,968389382498762887),(1431,1950088878576943126),(1432,8486475169637500305608),(1433,7637735751472508313633),(1434,75264635363109005894017224),(1435,190771777732640),(1436,783713203091152929),(1437,986407080080089238),(1438,783713206245531681),(1439,10551929453568162258970),(1440,1080984320985120922),(1441,1121523315976634537),(1442,8560329705974331457736),(1444,1040455772629418119),(1445,1121530463808970968),(1446,14698496027),(1447,95664021446673),(1448,95667176087585),(1449,132506252402848),(1450,1085497818096500936),(1452,7637816833311318482977),(1453,12765561280205473407007),(1454,75264118786712700272099528),(1455,783676366901370907),(1456,11806780993964106711072),(1459,11437373169657520209951),(1460,95664021446681),(1461,12765709898993713274909),(1462,8707921672962785788108),(1463,129754050011253),(1464,9003074053146342563931),(1465,106114549735447),(1467,132506990280809),(1468,9335174029561080512725),(1469,12617969311017995591705),(1470,1040450275608510671),(1471,1418702609883824188),(1472,10551893412126692425745),(1473,10551929440373821358105),(1475,139104664518837),(1476,139104865845460),(1477,76473745627638676036583598),(1478,8560329705972183711912),(1479,3039579),(1482,1950094376806318112),(1483,76473265796096880548749403),(1484,103370795438902506085302294),(1486,1139547061341552845),(1487,17833722122367609568706582),(1488,15704899687),(1490,1292583676697788442),(1491,3579082731499056455759),(1492,14020088496555785945139),(1493,932356186828841099),(1494,235851754471456),(1495,1544767111539646486),(1496,5132066194896352016660552618729646),(1497,9335115446473114001439),(1499,10551893412126692392977),(1503,136903762043084),(1505,11678244915),(1508,193528609906720),(1509,7505118026275299740452965380776018),(1511,76473450479738995181469900),(1512,203424885522482),(1514,1121523315238314134),(1515,13873091020661667110968),(1516,103674723629439686550159392),(1517,136905573728345),(1518,9298280541963484332243),(1519,1135044011470029001),(1520,981903480452710598),(1521,1040451375187288265),(1523,1085494518957662409),(1524,71032730754029767500349595),(1525,136905574121529),(1526,1121523315976511686),(1528,8560329705974532849870),(1529,136903761952921),(1530,86446276168209071780134943),(1531,9335174030111171870889),(1532,139103993151661),(1533,139103992914077),(1534,11806479192865622065184),(1535,9187564043226314375342),(1536,3579064714900315299865),(1537,138555176976585),(1539,9335174032306101125288),(1541,209463475404832),(1542,8707921676811948867783),(1543,1139514621251879069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136c3e0800703e9 0x7d626f84f50252 0x18745be8ab910e5 0x25341ee863b092a) (w 0x25b4398860908c6 0x7d425f84110ab2 0x2b242c6858f04ba 0xec438886707de)) (q (w 0xe443080410ada 0xc345af82e6897f 0xb430f86bd048a 0x184c30c867304ba) (w 0x31c2c6858508be 0x8420d85b90846 0x131428f852107be 0x276c4d987910982))) (q (q (w 0x219424685590e5a 0x2184436882310be 0x38c06f40218072 0x18245b7863a805b) (w 0x116c29440df8b1e 0x16141ef84c10912 0x276c4a6875d01be 0x842ac872d0e62)) (q (w 0x219c25f8863143e 0x1042b6803b10e2 0x21aa010c03910c2 0x84436803b8bea) (w 0xae433b40218082 0x51c0d84041856a 0x4040d942e7900a 0x14661c88662897f)))) (q (q (q (w 0xf7c1da45638fc6 0x16ec30c43b58982 0x2ce442e45cb8912 0xeae1ce83ab0bf7) (w 0x2bf427d818b1305 0x17ea0c5c3ef16fa 0xeba2fdc39b074e 0x158e0d381cb0ac6)) (q (w 0xc52341cb070c81 0x118c533468b864a 0x103c55c83dc8d7b 0x252439b46d38bb2) (w 0xccc34183188deb 0x250c402811b10b2 0x46e1f78afd01da 0x1cb44ed89b307a5))) (q (q (w 0x167456443d38ab6 0x1d0e4ac863a8d07 0x2b242c685a103e9 0x1a8418341f587de) (w 0x157c1f8873708be 0x152c3f1842f0d56 0x219c010853910ca 0x1d2e3ae803910c2)) (q (w 0x15442b58be9036d 0x5c41f8845f0056 0x1aae217852f0d56 0x1f8c3a584df0eba) (w 0x21cc29c88650a96 0xe443088670042 0x1d861f9845e8e97 0x5bc5138a13012a))))) (q (q (q (q (w 0x14bc58a856b01ba 0x1dbe4b5842f0646 0xe4430874b0eba 0x152c3f1853910ca) (w 0x1de643988670042 0x1cb435089db08f1 0x2184433855f0e6e 0x177413d44798072)) (q (w 0x2d2c2b585c70b9e 0x20944318479143e 0x5c40b78495069a 0x118c234852f07ba) (w 0x152c3f1896b085e 0x219c010853910ca 0x1d0a0b8c03910c2 0x1a0c2c788710c3a))) (q (q (w 0x21cc433803b1592 0xe4430886310da 0x1a0c0fa88708f17 0x218c3c5803b03eb) (w 0x21b401c886110ce 0x3d428b87c08f17 0x161418e83df15d6 0xc7625d856d0b3a)) (q (w 0x14b228bc72d0abd 0xfcc2448a050746 0x18ec2c78585076a 0xed6399855e8747) (w 0x152c3f189590745 0xe4430853910ca 0x187428b879113b6 0xc7443888670042)))) (q (q (q (w 0x219c010853910ca 0x15b43c5803910c2 0xec3bc887302e2 0x1de4439817110da) (w 0x287c5ff803a863b 0x1e2c25d831d09be 0x1de40b8886d0ada 0x299a0b8c87310ce)) (q (w 0x109c296874b092a 0x5c440281670a5e 0xe4430854b0fc6 0x84439853910ca) (w 0x2f0c30b431d90ce 0x21c430e85170f22 0x12243ae856d0d52 0x59c297842f0a5a))) (q (q (w 0x201401c886110ca 0x14e42a587e302e2 0xe8e43388730042 0x59c297842f1741) (w 0x14e4432854b0fc6 0xe443088670042 0x287c354875c8a2f 0xc7428b886b0746)) (q (w 0x59c297842f0ada 0x152c3f18171100a 0x84439853910ca 0x5c601c886110ce) (w 0x127a18ec3f30b15 0xe8e5d8818b09f6 0x68c0d081370a35 0x16c2078b19144e)))))) (q (q (q (q (q (w 0x117c02b8833012a 0x4de1f788650866 0x46c3338b1b10b5 0x25b425684b30b7e) (w 0x1b1c350840f1306 0x21c4398894d0e6e 0x199a08dc3ef08be 0x12bc2df81af1632)) (q (w 0x2c945f0896d01da 0x1f0408d83e709b6 0xe8c22f8429158a 0x841f787370d42) (w 0x21840b8886710ca 0x127c59545178072 0x145c04a845d144e 0x1a841d181371426))) (q (q (w 0x8429d87e30e6e 0x21840b8886710ca 0x12b44a941378072 0x4645628afd0aa2) (w 0x117c21484331426 0xe8c09b88050136 0x5c401c886107de 0xd9208cc7370d42)) (q (w 0x29209bc97f131a 0x12244c184651796 0x2ec40c584fb177e 0x25543e040a587de) (w 0xfbc22f84290236 0x136c06c8b7c8237 0x289c0df418b87de 0x62c207811b015a)))) (q (q (q (w 0x464004800d014a 0x1cdc39686a10f22 0xe443088630042 0x157c433817110ca) (w 0x162a052c75d10ce 0x168430780ad84b2 0x4662ec8665181e 0x96625784b316f9)) (q (w 0x118c30483dd0cd2 0x16145f3825d181e 0x29408c856d0b1a 0x219429d87e302e2) (w 0x21841f788670042 0x2bf2052c8630072 0x46a1b2c0dd01aa 0x10ec5be8bbf0232))) (q (q (w 0x1a42928489088e 0x26cc419845f0836 0x157c39b872d0d42 0xfbc052814706ca) (w 0x219429d87e302e2 0x218443188670042 0x7f40cf40a58072 0x6c43e08b1901c2)) (q (w 0x1f404b8805026e 0x4de27d8b168237 0x171c2e4843304f5 0xe8e2ec8403172e) (w 0x21ac2b589351742 0x5c44338865014a 0x29601c88610042 0x117c43884330251))))) (q (q (q (q (w 0x2f8408c8057026e 0x15e26f886707de 0x15ac08cc3a31269 0x14ec3f180570253) (w 0x2184010886710ca 0xc8432540578072 0x25b412e8031048a 0x7d45f084db095e)) (q (w 0x2df45f1858d0b0a 0x15b401d84df07de 0x218c052805710da 0x219c0b8803910c2) (w 0x169432180ca80af 0x2af45ca8768814b 0x186c11f885d0c26 0x2dc41b58c0f0722))) (q (q (w 0x162c2b385bf0cca 0x1f8c5f980a50b0a 0x10544b640a58a76 0x1dc431d41378b0a) (w 0x1c0c06589db0c36 0x1614378858f04ba 0xff42df89eb0b1a 0x217c43481bf1712)) (q (w 0x15dc24685350a6e 0x180c31d41f590e2 0x1d8c3708773077e 0xe44309885d0ed2) (w 0x16fc3328b6f06d6 0x7d41ec896d0ace 0x219c010853b0fc6 0xe44328057091a)))) (q (q (q (w 0x7d6438886f02e2 0x100c5cb8ac10b99 0x12d4173819c8643 0x2cc0578097162e) (w 0xc842ef848707ba 0x14ec3f1845f00fa 0x2945c540b390ce 0x26a41fe80b3088e)) (q (w 0x193c42f88690c6a 0x8429a853702e2 0xe443085b310ce 0xb9c08d40a58aee) (w 0x25e03e8095012e 0x2ce4f586f10e05 0x289c04b81f508bd 0x218429d87e3037e))) (q (q (w 0x276c05983fd02e2 0x8429b85350aee 0x294434885f0072 0x1cdc350872d0f22) (w 0x157c4328057091a 0xe445b0409790ce 0x2ba426040a586d6 0x219c04b811b87be)) (q (w 0x25e4328057091a 0x2920fac7170ecd 0x1da430786e10562 0x186c60786130b42) (w 0x176453e85670cca 0x14ec3f180970746 0x15c24688670042 0x5c401c886110ca))))))) (q (q (q (q (q (q (w 0x5c401c88610252 0x25e43288670042 0x2962ce811b0b09 0x122a08dc3db1739) (w 0x16342c2823f0c12 0x18ec30d8b7314c6 0x2cc1ef84010c82 0x276c4a684c50982)) (q (w 0x21a42af872d0e62 0x294438857710be 0x14dc0b880390eba 0x8429d87e30a6a) (w 0x219402b848d10ce 0x21b401d80970ada 0xd3c326403b812e 0x32a059c5a5012f))) (q (q (w 0x1d72065c403180e 0x32c2b681030b3a 0x32e43380210166 0x5c401c811910c1) (w 0x15ac5d0802110ce 0x13a43e080cb10d6 0x12ec01d84df143e 0x5c4433886500ae)) (q (w 0x1cb45e485508077 0xc1c50986970056 0x126c297845f00c2 0xfbc433896b085e) (w 0x91202bc03910c2 0x2bf454d8147007a 0x19ec22f403d8a5a 0x126c1ee8427138e)))) (q (q (q (w 0xf61f7803d092a 0x271c509806108bd 0x136c1ee8031084e 0x157c26f8a3b0316) (w 0x104401e86970e5a 0x15b4564858d04ba 0xec43383ef00ae 0x287a01ec03910c2)) (q (w 0x11e458a84df162e 0xe44308867085e 0xf443181710076 0x32e1f48bec80af) (w 0xcf42ce845b0b09 0x15c3ae41038196 0x16144ac80de8233 0x109c081887110ce))) (q (q (w 0x15c2b684890a52 0x218401d81710232 0x1224294845b0072 0x40e01d803910c2) (w 0x29443880df0b09 0x2534260875d07be 0x157c396873113b6 0x15b401e886310ce)) (q (w 0x287a052c10300ae 0x15c05284df0c0e 0xec0b88867007a 0xd9a01ec03910c2) (w 0xec01c8861085e 0xee01e856b02e2 0x2e8202bc44d07b9 0xee01e886b0076))))) (q (q (q (q (w 0x198c32f844d108d 0x1dbc41286aa807b 0x119423583dd0eba 0x21845a7879d08e2) (w 0x14e4432803b0072 0x84439854b0fc6 0x26c59e40a590ce 0x1234262409b812a)) (q (w 0x694039818681bf 0x21740748391033e 0x69c0e881d70f82 0x255438341038386) (w 0x1b1c345411987de 0xdc392813b046a 0x51c50985250086 0x117c0e08ac30836))) (q (q (w 0x130426283df01da 0x21c42cb8b1e8253 0x12e439f8bf30dda 0x185c30c861b0466) (w 0x1c444ed87630ee2 0x218c250848d0252 0xb8c40289a50232 0x1f0442d810301d2)) (q (w 0xeac5b485fb10b2 0x217c434809b0bde 0x14d429b85570386 0x11ac1ee857710de) (w 0x219429d87e308ca 0x219c01d80a50042 0x70204dc03910c2 0x3b45b983af02c6)))) (q (q (q (w 0x163422d85ce8207 0xc6c30c82350ace 0x1c6438886c70ec6 0x2d640814119898a) (w 0x100c13d811916e6 0xb8c431848d0eba 0x21643e0885b0c4a 0x341d58b690bf6)) (q (w 0xf742ab81c30136 0x14ec3f1846508d6 0xec052802110ca 0x2d4401c886110ce) (w 0x1302010c8670076 0x8449a409b891a 0x1e7401c886108e2 0x86433803b169e))) (q (q (w 0x6941a682a10bd1 0x26941c88bb30ac6 0xf7407483ab0386 0x284a081cb690f82) (w 0x45429781070862 0xebc0eb81670382 0x1194235810310ba 0x1f042fd83ab0386)) (q (w 0x8401c886116d2 0x40e433803b014a 0x21740b580e102f5 0x70c0818b33012a) (w 0xec5b487c1014a 0xe443088670042 0x219c01d8a410fc6 0x2d4401c886108e2)))))) (q (q (q (q (q (w 0x2b8a010c03b10ce 0x12344ab403b8c3a 0x27f426440a581ea 0xd7a081c48d0a3e) (w 0x140458a4115936e 0x8406889c08233 0x192a010c03910c2 0x3cc56f40398c52)) (q (w 0x4a60c0852c81a3 0x1e20b8c4b30c65 0x54c290417b8896 0xc406c821a847f) (w 0x221c2fb887a85cf 0x13629c804c860f 0x20a2190c6f50abd 0x140c26d416382c6))) (q (q (w 0xd9e19c888a867b 0xe8e29c89ab17f9 0xfc426d84ad1305 0x5940b143ab954e) (w 0x100630e888a82c7 0x100e27a83391005 0x11e60aa81590ce9 0x122e19a837b0779)) (q (w 0xdec1de82f70cb1 0x55c0ad867285ef 0x4400788288a2f 0x158e29d8b008a37) (w 0x21ea28dc00b0a35 0x74c5fe45e98bf2 0xeb41d2880710ea 0x21f405287c28bf7)))) (q (q (q (w 0x181e26f8aa315a2 0x1d5c33dc3ad100d 0x216426f852f028e 0x19ec0ae87568d17) (w 0x1e7c26f868b10fe 0x2224239888108ee 0x111c13a88750be6 0x21f2345c859089a)) (q (w 0xf7426f84fb174e 0x28d2354c40f0d16 0xe9443b887506e6 0x1e14354888b073e) (w 0x137c29c85590e5e 0x222453e888d10b2 0x1a2c1ee84b30be6 0x14e45d346a9881e))) (q (q (w 0x2554440887d0d57 0xb92378c4df15a2 0xd7c12880850502 0x19fc5fe83bd0362) (w 0xdcc39b86e10d42 0x201c43a81d712ba 0xe7c1d683a510ee 0x209c43c852d028e)) (q (w 0x137c44088591106 0x222453e888d095a 0x1a2c1ee84b30be6 0xe7c43b42e5881e) (w 0x253437ac63f0672 0xeb440380db0d36 0x1f0c3cf81470c3a 0x11fc296888b10fa))))) (q (q (q (q (w 0xb942858aa315a2 0x222426f8a7d111a 0x12b425988590be6 0xb96207868b07ba) (w 0x1e7c0e680830c0d 0x2224568847f0f86 0x1aa444046078be6 0x1a2c172887f0c0e)) (q (w 0x2162172c8590cf6 0x1f44c14607875a 0x9d4350887512fe 0x7542af88590e6e) (w 0x25bc22684650f3e 0x21ec20784df07ba 0x1a2e303880705ca 0x37441480a110b1))) (q (q (w 0x25ac297898300c2 0xb9443d8825085e 0x270434588808d53 0x1aa443f82e510f6) (w 0x123456589428d17 0x21641d288750e07 0x21f43e181cd01ea 0x11bc27c850d0f3e)) (q (w 0x2bf438d470789be 0x2bc44d980ed0a4a 0x257420d815d0e5a 0x21dc22f887503ae) (w 0x21641cf8099074a 0x222424385f1110a 0x12b41ed840f09be 0x21fc34587071102)))) (q (q (q (w 0x21ec30388070d52 0x2ea44b4471b85ca 0x21d40ae83731602 0x7541cf83a510ee) (w 0x1e1442c874b8a72 0x22340ea855f0e5e 0x1c6c2388a7d0f3e 0x1a2c25987071102)) (q (w 0x181c40386a910fe 0xb9626f82e510f6 0x1674445861d0c75 0x22242b685850b1e) (w 0x221c2fa88850bde 0x22343048ab88d17 0x25342b6868b0b0a 0x201c0ea855f0e62))) (q (q (w 0x137c238879f0c0e 0x118c1ee846d1102 0x221420785f710f6 0x221c2f788890bea) (w 0x27422f42e585ca 0xf742568a048c0f 0x25aa345c40f08c6 0x221c1f78825093a)) (q (w 0x22242f885ef110a 0x1a2e00682e50d16 0xf74354c44d0b99 0x1dbe396895c8e37) (w 0x1c1c43b89db1102 0xeb41cf809b100e 0xfbc43e83df09be 0x221c13b871b05ca)))))))) (q (q (q (q (q (q (q (w 0x22242f885ef110a 0x1c1e345887f081e 0x257439689db0135 0xe7c38dc80710ee) (w 0x137c1f7887d075a 0x220443f82e507be 0x1d2c446477988da 0x1e141d68a7d100e)) (q (w 0x1f0c0f3855f0e5e 0xfec2fa8955110e 0xf742598779110a 0x11c423188810f3e) (w 0x103c26f870708da 0x1a2c43f800705ca 0xbf617e866287f7 0x57404d848d0fc1))) (q (q (w 0xeb41d2880710ea 0x106c17283df09be 0x17d444283ef10fa 0x10c4219887f110e) (w 0x21da1fdc2e507f6 0x7ac345c8070742 0x276c396855f03aa 0xfec42c47078136)) (q (w 0x156629c855887f7 0x222c3e18a1d10ed 0x22242b582788e97 0x27fa3bcc8850be2) (w 0x25723c5c09b091a 0x1c6c43f479d93d2 0x220458a83ad073e 0xfbc43e88591382)))) (q (q (q (w 0x137c1ed84290ef2 0x1bd238dc2e507be 0x2b4444587c30c3a 0x1cb42ac88810a22) (w 0x21fc04d89db0ee2 0xb941ef84df104a 0x1c6c1ee8ab9111a 0x156444046f5881e)) (q (w 0x1bd442c455988da 0x276c39685588deb 0x209443f887d0136 0x137c207871b07ba) (w 0x285a2acc2e507be 0x30c29f80ff00a6 0x1e2c29281af0362 0xfcc0a381c31052))) (q (q (w 0xa7c44281a3034a 0x22242f685f10542 0x193c5b587e50ab2 0x16cc1fd8451104e) (w 0x1c64350848d096a 0x21fc04d871113f6 0x103c38d83dd104a 0x1bd417283df09be)) (q (w 0x75c2a9455990fa 0x1bf407f87291286 0x10fc02c8425142e 0x5743c5852506be) (w 0xe1c1c8887510ee 0x1a8424688270312 0x1c444fd87190cfe 0x154e1b5888d0136))))) (q (q (q (q (w 0x22045688b830f85 0x1f940a6878b0a76 0xfcc41480c30aa6 0x198c44485f1110a) (w 0x1a842ac888d0da6 0x137c43e809b0e32 0xfec22882e507be 0x21fc25984a30b66)) (q (w 0x103c38d83dd104a 0x14e41b984028aa7 0xe94446887710ea 0x222442c86d3073e) (w 0x1f0c44585f103a2 0x25545df88851102 0xb942a983ef1546 0x1c6c1ee882510fe))) (q (q (w 0x100e42c867b081e 0x2b4443e8b7b0f85 0xb941ef84df1546 0x15662db86568aa7) (w 0xb922dbc3010275 0x37429446f588b6 0x20a437a86fd8a5e 0x221c2fa888507e6)) (q (w 0xfee1fd82e50806 0x198a37ac6651119 0xe84403471b8726 0x2204383879e8e53) (w 0xf7c26f846d08e2 0xfbc43e85ef1112 0x100c44385f5110a 0xfee1fd887f05ca)))) (q (q (q (w 0x1bd2201c50b1569 0x1b841df8bfd06d6 0x21d40f5855f0e6e 0xb2c13a879f10ee) (w 0x183c22384770562 0x220442c84df0bb6 0x17e4442859d0806 0x17dc44385f31112)) (q (w 0x19ea37ac3fb10f6 0x1f0c43e88811802 0x100c37a8bf3177e 0x222417283df09be) (w 0xfec43d88590be6 0x1cdc37085fa8cf7 0x21dc3cf81eb0abe 0xb2e15882cb059a))) (q (q (w 0x4ec0fe83a50251 0x1c00480330052 0x255437883f710fe 0x18fc19283390f86) (w 0x222c17284df0c3a 0xf7425684b50cf6 0xfec43d8859081e 0x223426f895d0eea)) (q (w 0x22241ee84b314fa 0x21ec2fb88870be6 0xfec2aa840f0906 0x8f42c34029834e) (w 0x201c01488768bf7 0xa642c83ad073e 0x2232378c3730075 0x183a165c2cb037e)))))) (q (q (q (q (q (w 0xb9422382cb181a 0x19ec01483db0bb6 0x22142f9888910b2 0x21ec2fb88870bf2) (w 0xa626f840f07f6 0x17342bf82a70c1d 0x1c1422c42cb8b8e 0x1e7c38a80830deb)) (q (w 0x201c223847f0aa6 0x216417283df075a 0x17cc44480291102 0xb2c20d83fb10f6) (w 0x22142f9888910b2 0x21ec2fb88870bf2 0x1bc2165c2e507f6 0x21dc43a81cf0672))) (q (q (w 0xeb41cf83a5100e 0x1764568888d0f86 0xa444082cb0bb6 0x222442c867b1116) (w 0x21ec2fb85f3110e 0x147a014c4df07f6 0xe2428d42cb936a 0xa7403c42e5871a)) (q (w 0x146a1fdc19d033e 0x6c22a9c3430692 0x7843ee467b829a 0x117c030852a8e0f) (w 0xb8c30a47158862 0x2ab42d68ab28ef3 0x184c51e83188b5b 0x191c326861b064a)))) (q (q (q (w 0x134c17384da8f17 0x163c11a8a588fc3 0x16ba401c5850b1a 0x184a411c22d0586) (w 0x111c2414833949e 0x216e53083be908f 0x87a432c9d10781 0xcb443240d781ae)) (q (w 0x163412e8244843f 0xb8c18a42458b0a 0x1f3a433c18510cb 0x77c1df486983d2) (w 0x12b426d486b86e2 0xd72436c3f1154e 0x162a437c2e314f6 0xfbc2c64873882a))) (q (q (w 0x9161f782449257 0x18624a3c42f0b9d 0x2424f49498912 0x185a436caa710da) (w 0xb8c30b49539452 0x2a5c54f8afc92b3 0x132c4c1496387de 0x15bc5234969895a)) (q (w 0x116c26e496d87a2 0x103426d44dd8a66 0x20cc31d440d882a 0x20ce2ce8586882b) (w 0x173a4b9c40f16a9 0x1312224c5c90892 0x7543d1497b8202 0x14ba4d4c8af1016))))) (q (q (q (q (w 0x52c3f649af8856 0x1fea4dac893101e 0x271e450881d0296 0x2b7a4e8c5dd0b91) (w 0x2c41649fd8202 0x1caa4ffc011001e 0x283e008800b001e 0x2c00780111061)) (q (w 0x183c22685ea9427 0x15862b0863e8bd7 0x5ce0b981771061 0x17220bbc25707ed) (w 0x18ba12bc2730bc2 0x14ec3ff43f78cca 0x13d43dd462f8a72 0x14ec3f34a1d8ffa))) (q (q (w 0x17643074a1f9132 0x1fc42a588fe9477 0x1c4c06f4a418c5e 0x304227807a8e27) (w 0x50c075813a80f7 0x28865208a2081d7 0x290631f84df0ac9 0x11ee23a847b07b9)) (q (w 0x113420886090901 0xb1c1618a0e949f 0x298e13989d094b3 0x10d453dc16f0a5d) (w 0x2a7e1ed84829537 0x2a9e16982d9141d 0x29f212cc2590d79 0x183a55ec5d9170e)))) (q (q (q (w 0xb0c4024ac18b3a 0x4a2561c5e7083a 0x19405384370012 0x27445118581055e) (w 0x183c1ca83850526 0x12bc2398665052e 0x197c55a86271046 0x4a650585e7100a)) (q (w 0x4a44238bf91415 0x139c3a141299586 0x16bc30d82591022 0x118c1e3865f103e) (w 0x183c2c7846d102a 0x8b43cb81df0252 0x202c1ca87dd052e 0x179c5618665071e))) (q (q (w 0x148c20d8a228253 0x157439689b31416 0x9660f1853b02a6 0x14a429680690301) (w 0x20443de8625100b 0x163c3a184e709ea 0x12bc30d881f0c1e 0x96440983c70cbe)) (q (w 0x11dc40a83dd03c6 0x202c094847f08e2 0xa5c1c788090fba 0x2b0c3328385072a) (w 0x17d440d41298bce 0x1b7a411c81904b3 0x1af450449d1876a 0x189c12d856d0b0e))))))) (q (q (q (q (q (q (w 0x16a45fb8ac70c9a 0xdc40a98a429587 0x2b2e18086629487 0x17643304ae78c52) (w 0x18a4573864a95eb 0x2b0e5618a0f15cf 0x20643218a7d04b1 0x157a12ccac30b3a)) (q (w 0x2ad440a81eb1392 0x137c3328ab906d6 0xb5c30587971016 0xef24e4c2b1154e) (w 0x157c39b86e117d6 0xd2c3244aa783d2 0x198c1b58aa71016 0xf743de88150c4e))) (q (q (w 0x183c2f28bf30a22 0x283c20784df1392 0x197a4e4c2591586 0xc043244aa78c52) (w 0x272455cc6290cc6 0x11f41ee425984b2 0x2b0e29c88129393 0x1e0257cc5a50b0d)) (q (w 0xe54334478189de 0x228c27787c48cd3 0x16c620885b09603 0x2c0e27384ef0fa1) (w 0x2c0c3ec84e91211 0x239427a87cc9607 0x2c5e27a87bc960f 0x2c661ec83db0909)))) (q (q (q (w 0x2c1e5818b0711dd 0x2c6e3e584e911a1 0x127a58fc9a70cad 0x12cc4b94b2b895e) (w 0x25ce32685eb0c92 0x123406f81f50c31 0x1ade35b86fe965b 0x26143cb81eb1029)) (q (w 0x26162ef86648dff 0xb3e16782d50a35 0x2b44354c4470d51 0x13e44e04b338aca) (w 0x2cf607381449673 0x21625a3c62d07b9 0x11345504b4f873e 0x2a8620786650cc6))) (q (q (w 0x4f418081bb0335 0x20a20ddc0e7167a 0x5ea083c107021a 0xe745a7417b80be) (w 0x25604c8094969f 0x26a219dc33b0aa5 0x43c08345538dfe 0x43e008875e820f)) (q (w 0x6ea37fc21912d9 0x15c42c941bb83da 0x466285811883db 0x48609080090245) (w 0x222091c50507cd 0x602002c0050d0e 0x28e2044c0070012 0x10bc297459386fe))))) (q (q (q (q (w 0x1ac14a827c8d0f 0x7743f445c38b86 0x25b64dd8a348ebf 0x17242e3806b04f5) (w 0x9ee1bc8a3480d7 0x26a62e484490bd9 0x2c00780110ea5 0x5de0bb858c96a3)) (q (w 0x135a5aac61d11e1 0x35408f4b57895e 0x2dac4dd865896b3 0x2d7e2e0860e9377) (w 0x2ac25b0c48d0c25 0x8821fbc5e707ee 0x2d8e005800f0022 0x18ca5b2c0110435))) (q (q (w 0x18744934b69895e 0x1ff42a188fc96df 0x12c4257830a96e3 0x1d86050876096e7) (w 0x37a5bac4330b9d 0x1d8c30a4b7b89de 0x26a414d85c89707 0x269e4d38a34970b)) (q (w 0x18525c3c1710c99 0x443df4b8b963e 0x198a5c8c00b001e 0x254c1b04adb95b6) (w 0x14bc29481470912 0x3c005875492a7 0x2c10e4b938022 0x2c41b4b958022)))) (q (q (q (w 0x183a5cbc011001e 0x19325cdc6490cba 0x17943324b9d9542 0x169c331862707ba) (w 0x52c3f845a7973a 0x2e860d8897f173b 0x24fa5c6c59d1719 0xe2c1c7893f873e)) (q (w 0x1d9434d438b8b4e 0x2e760ae8b9c9747 0xe2c16b85a91735 0x179c49f42d78b4e) (w 0xe2e16b834b068a 0xb5c1a58345127d 0x183c3228ab0868b 0xd141c782d105ae))) (q (q (w 0x3cc3e642d18716 0x2c42142d78202 0x1f721a2c00f0022 0x1f9a1a5c15302ba) (w 0x3d444a438b829a 0x21f22d3c7c51012 0x191616b87c301ea 0x24fe0e681d10f59)) (q (w 0x3c008800b0e71 0x2e6e08083189563 0x2e9e19681cf0779 0xd6c1ae8055013d) (w 0x42c089821c9753 0x2ece2f789069763 0x10141384bb5920a 0x256624689589773)))))) (q (q (q (q (q (w 0x1225ddc61b17b5 0x26ea209c4130162 0x148a4ddc37f0a86 0x19145cf4115822a) (w 0x17bc4764bbd90fa 0x2fec2f38bc191d6 0x175e3a785d69787 0x214a3a7c5450dd9)) (q (w 0x1514377485386f6 0x10d42e74bc58a8e 0x2f2e279855e978f 0x8ea3a7c5470e9d) (w 0x90c5a44bcd8496 0x2f4e074849c9693 0x7c5d482250475 0x61452d82e310ca))) (q (q (w 0x7c11d4bdb92ce 0xcc4194867697cb 0x2fa6039819a8653 0x8ea5f5cb550ef1) (w 0x7c5f6c6710d5e 0x2ffe29c855c97df 0x1b42600c42f0df9 0x5643354c05975a)) (q (w 0x30262ce8648980f 0x192c606c4df12b9 0x1b44399899113c6 0x303e455837306b6) (w 0x23bc4f18b551481 0x14543254a418c9e 0x2be611e8af89823 0x151c3a6c6a50e99)))) (q (q (q (w 0x195c32c828b0c02 0x1e0c60783bf0c36 0xc9419583270dae 0xb8c1ad899112ce) (w 0x21f441c88e703ae 0x303e13588ab06e6 0x28542f8846d11d9 0x2c345204c1391d2)) (q (w 0x3042520c8ab13c6 0x2b1a586ca41068e 0x1b344a68a410a2a 0x259c36b8ba70f9a) (w 0x22ac1b982e306b6 0x2c3441d4c1590fa 0x1f34366894d182a 0xd6c4b386d7174e))) (q (q (w 0x21f4455837305c6 0x30560e183be961b 0x145450085650c02 0x159c1558a410b0e) (w 0x2c3430d86150cae 0x2e9c3e68c130aee 0x25343b286d70f06 0xb8c1ad86cd12ce)) (q (w 0xdcc43e8c0f11ca 0x9cc13588111156 0xa542f54a4191d6 0x15dc4768a011582) (w 0x2d542da8656961b 0xdcc32788ef17d6 0x161a607c87d1156 0x23a45008b0d054a))))) (q (q (q (q (w 0x17bc2d9864f0bea 0x259c3b28783181e 0x15b4171835b0d9a 0x21f41358a410b66) (w 0xa9644a88ab06e6 0x10bc471815d15fd 0x304c4724a418836 0xd7436887231482)) (q (w 0x173c21788e302ba 0xb8c1b9856b142a 0x8cc23c8740961b 0x296c1ae8beb003e) (w 0x6144b387911312 0xdcc3278839117e 0x18044ca4beb85c6 0xa2c25484050886))) (q (q (w 0x18fc31e8a350cae 0x1b5c3b887831316 0x23bc4f18b5517d6 0xdcc32788e7117e) (w 0x18625aac87d1156 0x1ad45ed4beb8926 0x2f6e02a86730d62 0x303e1ae801f01f2)) (q (w 0x6144b3831514b6 0x75c4c883bd0dae 0xd6a609c2e306e6 0x259c18a8a5b181e) (w 0x2cca607c2e3030a 0x2e9c1de87cd0386 0x304c4728c0f0dae 0x15dc1b98839117e)))) (q (q (q (w 0x1732607c8eb161a 0x238c609c5db0856 0x14c4326853917e6 0x25242994c178b3a) (w 0x5742e788e30ace 0x1e441ae8a41028e 0x195a299c9671366 0xefc300895d1776)) (q (w 0x14cc36b872d0f06 0x305c47685f311a2 0x238a299c37303ae 0x51c0ae84891522) (w 0x259c3c8835d0c2e 0x180460a8b329293 0x252436b87830cae 0x280430d85f311a2))) (q (q (w 0x239428a864d0c96 0xc9419687cd0a66 0x2c342bb8b55181e 0xb8c47588ab06e6) (w 0x2392299c81110fa 0x15924a4c1d708da 0x1ea4520c47515a2 0x2c362fa88e88f53)) (q (w 0x186438686210925 0x16ec0ae84790c2a 0xd6c1ae80f901fa 0x6144b3879114b6) (w 0xb8c1b983bd0dae 0x8c415485ea8c43 0x3024326858702e2 0x188419289e31402))))))))) (q (q (q (q (q (q (q (q (w 0x17dc47688d11292 0x193c41c88bf0bde 0x16cc2b6887d1156 0xa942998b0d0aee) (w 0x23920b8c811112a 0x70c0eb81d30f52 0x2f6a152c1cf0f9a 0xd741ad80c7003e)) (q (w 0x6144b38a5b10ca 0x17e417183bd0dae 0xeb40b840c78bee 0x3f43354171873e) (w 0x188613582ae8a67 0xc4c1ad807d046a 0x1a5c0c289670366 0x30141ae43138dae))) (q (q (w 0x1ea61bc814b0a96 0x25260ae853914d5 0x2c361c983951075 0x28ea599c5a911d9) (w 0x179c3324b558b42 0x303e070812497b7 0x23b451d85f511d5 0x8f412e88e90be2)) (q (w 0x188603e8620982b 0x259c34b81b106be 0x17d456a88e8982f 0x17942ec83dd11d6) (w 0x57429788e29833 0x2a842b24c1b828e 0x307e2dd8614983b 0x23c22cdc4a70b35)))) (q (q (q (w 0x19c2610c36b0cc6 0x93c5f74c238d5e 0x18f44c48a5b0af2 0x20e447388ef13c6) (w 0xdb41b7887d05c6 0x2fec475424f9156 0x984500883b0bde 0x8d42be88e90b0e)) (q (w 0x1440d84a018ace 0x3f437f815906c2 0xc6c1958bef81f2 0x93c3148a0110ca) (w 0x2534610861b0c2a 0x1a5c0c289670f22 0xb8c47886d70db6 0x22ac1b6836f10fa))) (q (q (w 0x28045f7831a9843 0x6144b387910c2a 0x1932500c2e30d2e 0x2f2647282611792) (w 0x2f061618bfb1781 0x1cb45e08bc91075 0x198c30d86291402 0xf0419289e30656)) (q (w 0xac4478887d1842 0x22ac1b6836f06d6 0xb1c55e883a9403 0x17cc2fb88ed11d6) (w 0x27144688bc19782 0x20444788a010402 0x14b42e588ea9403 0x57460d88e3085e))))) (q (q (q (q (w 0x1e441ae835b028e 0xefc46886d712ce 0x22ac50082b11782 0x23c443e82e31022) (w 0x19742d4860e8b97 0x2cc41d4a01961a 0x23a44ae8bfb09be 0x25762f785f111d6)) (q (w 0x10bc11985771429 0x16ec33988eb0e7e 0x12240d9861901fa 0x238c157852d00fa) (w 0x5740ac8c1b04d6 0x305c1ad814702aa 0x22fc34b89670f22 0x2cca5e0c2e31072))) (q (q (w 0xc944f1864912ba 0x2f0436b872d077a 0x1c6c3318b0d182a 0x238a586c8ab10fa) (w 0x51c0ae84890a5a 0x259c3c8835d0c2e 0x20ec60a8c189667 0x23b4500866517b6)) (q (w 0x278c314862712ba 0x2ccc36b872d077a 0x5c44788b0d0c36 0x225443e82e31156) (w 0x23ac2ec8ac092bb 0x17cc2fb89e311da 0x27144688a15018e 0x22fc4ae88e50402)))) (q (q (q (w 0x22ac0b888f11072 0x294a063c89510fa 0x18f43a087710466 0x278c1e086030082) (w 0x22ac41c88e711de 0x8ca4aec5f10bde 0x23b4500c5ef0be2 0x30543388c190dc6)) (q (w 0x18a4313883b0492 0x1e444a68615049e 0x239c36b86db030a 0xdbc43e82e31072) (w 0x93e30d88ab06da 0x296c00f824b17d9 0xdb41b782e31312 0x161422d8c1a942b))) (q (q (w 0x18f42dd858f06c2 0x1b2c3b187710c2a 0x23a450a86c1030a 0x15b42fb85f511a2) (w 0xf0447685d911d6 0x239c47789e312ba 0xdb443e82e31072 0x198c30d86651156)) (q (w 0x2fcc05948d186d6 0x17c447588e9130a 0x305460c88ed0bde 0x234431486271076) (w 0x198c3328bc3049e 0x23c444a80c706d6 0x2fcc32640c782e2 0x93e1a785e50b52)))))) (q (q (q (q (q (w 0x5c444a85cb018d 0x303447240c79022 0xaf22e5cc110c96 0x1aec03f88eb0bde) (w 0xa4c35286ff0b92 0x239c332839704fe 0x20ea15ec5671072 0x8ca127c24f0bce)) (q (w 0x17c402086bb8e82 0xaf412788ed0bde 0x172c30d86290c2a 0xcac19380f901fa) (w 0x2bdc0d8832513c6 0x20e447383bd077e 0x1d94399817111e2 0x19f44b386d70d9a))) (q (q (w 0x21f4171835d0da2 0x22ac3f783710296 0x31e40880c7112a 0x93e43e82e31129) (w 0x19141588a850771 0x21f43e6832d1022 0xcb41898ba6857b 0xaf43e6887d0c8a)) (q (w 0x212c5de42bd9022 0x198c30d86170912 0x19f43b1894311c6 0xdac52d86c50d82) (w 0x1f34322832d057a 0x23c443e8895018e 0x93c40888ab02e2 0x31e4558811054a)))) (q (q (q (w 0x31a0b8c70f1569 0x186c53e40c7875a 0x31e1cf80c6849f 0x301a15ec61b0ef1) (w 0x3e4299431382aa 0x14ce37182328773 0x8cc30a859b0c31 0x19dc371859b8eda)) (q (w 0x187c30a45cb8ce2 0x1bfe39f82270466 0x166a063c0c710c5 0x1914408459b8e82) (w 0x173c033852e8e1f 0xa4414d85cc8edb 0x1de623b89c88537 0x1f3606383a910c5))) (q (q (w 0x159241cc0e7033d 0x824520483b8a22 0x21f64b9860e9097 0x23464be8a19122d) (w 0x23f2472c32f0fc9 0x18fa475c9290a72 0x19463b883bd0ca2 0x1322477c61d1471)) (q (w 0xf024aec3cb079e 0x27261958973856e 0x278e0808b11167d 0x173250ac5390cb1) (w 0xa5c56045e38bc6 0x13945754a53853e 0x12345b543e187c2 0x2c362f788fa950b))))) (q (q (q (q (w 0x2c462fb85ef11b9 0x162a20cc4190091 0xd9c3e14b338b4a 0x2a543e3436794be) (w 0x3dc3de4a5f94be 0x1f5254ac4bb0c8a 0x2e525dec7cb0bee 0xd1c3254b95801e)) (q (w 0x1bcc1f24bc18c52 0x2f261ef809a9787 0x2fb63db832f0f3d 0x2d525f7c4350b99) (w 0x2b0c4104c0785b2 0x1fec0a688fa9587 0x3056192864c981b 0x21fa60bc59d0c99))) (q (q (w 0x1c6260cc8e30202 0x1d40d04b2f965e 0x214e4298bc49837 0x21d2610c36b0545) (w 0x1dc0ce4c2582ba 0x30a6313864a984f 0x67260dc3951835 0xe4c0cf4c2b81d2)) (q (w 0x5ac41b4c2d81ce 0x1a340824c2f82de 0x78c0f58794820b 0xcbc27386408d1b) (w 0x239647287fc9863 0x30ce43d832f11bd 0x1cf261ac0e90289 0x30de007800b0022)))) (q (q (q (w 0x3c00580110e75 0xb8c24686189873 0x244446589be9877 0x1e0c51a49bf909a) (w 0x1d41514c3d92ce 0x183c14f85ea8547 0x248c29c88f8853f 0xe6414e819c987f)) (q (w 0x310e3c786589883 0x57e0af81610ce5 0x1fa20b0c34f16c5 0x137c5e44c458396) (w 0x143e28786bc9793 0x2e52623c16d1061 0xe3c1fb4c498522 0x72c0ea87949897))) (q (q (w 0x31343838796989b 0x31360e58af68e0f 0x1f1a627c1c70fe5 0x1ef2628c1d703a2) (w 0x20fa629c1d703d2 0x46008800f0016 0x31560e881cb0f75 0x31543de81dd0fb9)) (q (w 0x1f6c27a892898ab 0x7540f387bc98af 0x1e5c0e8879298b3 0x8c46254c5998b2) (w 0x1ae2ec806a9897 0x316e452815d11fd 0x2eaa62ec45b0a55 0x16c45644bab8866))))))) (q (q (q (q (q (q (w 0x2df42578be098bf 0xfbc26d4c6187de 0x3c0058b6498c7 0x1c861c7872096cb) (w 0x225a632c3ef1305 0x2d5c3184c67943e 0x133c55f4b579506 0x53444b4abf8066)) (q (w 0x31ae10e85ce98d3 0x31b63eb84e911d9 0x31be3e284e91129 0x2a52012c0250825) (w 0xb446254413861a 0xfde11883f6952b 0x1d324cac5731329 0x7f4520474d8ae6))) (q (q (w 0x1ea60e587a89483 0x2f6a601c40f1805 0xf6454f4bdb872a 0xa5614a8b94953f) (w 0x23520a9c1530ac5 0xa1c1ad45638bf2 0x225c2a187e69897 0x20740e287fa98e3)) (q (w 0x31d64b78b1498e7 0x31de2b2850d1569 0x226263cc95d117d 0x237244ac89509ce) (w 0x24be49789190bf2 0x31ee49185f51239 0x23822b1c5631205 0x17e43d84c7d8bf2)))) (q (q (q (w 0x313c40a4c7f8106 0x23c2383c7070f5a 0x2272478c90b09ce 0x1fe2627c89f0bea) (w 0x23e2640c7f70bea 0x1f5a641c8f70bea 0x7143f94c7398e6 0x321e29c88f6990b)) (q (w 0xd7a50eca1d0fe5 0x97462f4c8984d6 0xd7212ecac91256 0x322e1bc8c5f8296) (w 0x323623a8aa30ac9 0x236213dc54304f5 0x31f448e4c8f8bee 0x22842f8889c98fb))) (q (q (w 0x241c2f889029923 0x3256244896a9927 0x249447684e7120d 0x225644a88a2992f) (w 0x32661a58b9d1025 0x246a64dc1d50abd 0x26a264ec9250be2 0x314c4054c9f843a)) (q (w 0x79c3d14ca198a2 0x223c0f487c483cf 0x1cec2f887389947 0x329e1d48934994b) (w 0x1e1e29c87871429 0x311a5f4c1fd17d1 0x202c0e587e902d2 0x79c3e3417382e6))))) (q (q (q (q (w 0x3840fe813a83cf 0x3116622880a988f 0x2dd64688b75125d 0x66a5e3c277178d) (w 0x25340de4ca983fa 0x157c39b87310dc2 0x78c0eb87dc837b 0x75c4074c45988a)) (q (w 0x75c40c4cab9152 0x105c09d4cad9166 0x75c3954417827e 0x31140b98169195f) (w 0x32be657883082e7 0x32c645985f51169 0x1ce639c85f50ea9 0xfda4b9c33712e5))) (q (q (w 0x1ae0358a750526 0x2aba659c3a90041 0x17e44494cb58672 0x7f409f489d913a) (w 0xbf617f82fc996f 0x236a17fcc8f122d 0xbfc647c5f50bf2 0x32e61d4806a85ff)) (q (w 0x10da65dc301072d 0x7a43c94cbd88ba 0x75c5094cbf83d6 0x31140b681729983) (w 0x1fa40f087a282e7 0x63c331468d8d1a 0x33160e787ca9987 0x1212663c42d0a51)))) (q (q (q (w 0x8844954cc99806 0x62e1f7818b0fc2 0x14a2663ccc715b9 0x2c72665cadd086a) (w 0x33362808aa3089a 0x195a667c4951381 0x28a44fc4a37946e 0x33462148aa29453)) (q (w 0x6fa209c4130e1d 0x8cc067470f89f2 0x327e1158c9e99a7 0x327a477c37f11dd) (w 0x16745f84c9f8442 0x335e281856499ab 0x193266cc1f70ac9 0x2d0c2ce862b06a2))) (q (q (w 0x11342e34cdb9696 0x337e52f887699bb 0x338658885f3123d 0x338e017802b09b5) (w 0x1e560e981c90f29 0x1ee2672c15d0a41 0x1c746724ce78106 0x24fc40a4ce99286)) (q (w 0x235249fcc590fa2 0x75c45a4c599956 0x75c4564cab920a 0x32ac40d4ceb9026) (w 0x204c0e487f099db 0x1f1c0e2880a99df 0x73c3dd4cf18fd2 0x21a643488ac99e7)))))) (q (q (q (q (q (w 0x24e65d380f31271 0x32fc3e881e50f59 0x22a42fb88b4997f 0x23e42fb88d299eb) (w 0x33e667588f299ef 0x33ee45485f91165 0x33f646985f911ed 0xcfa67fc5a90021)) (q (w 0x338446d433f8b52 0x1d52588cb1111b7 0x2cdc5ad4ce18116 0x7246794d0183ae) (w 0x203c0e987a699e7 0xfb45624d039152 0x1fcc0e4881487db 0x2412682cc45115e))) (q (q (w 0x4f2683c8d50bee 0x1072684c0e10216 0xcd43384d0b8bb2 0x343e0468cae9a1b) (w 0x79e65f81e7115d 0x22da65fc34b06b9 0xd9c1e0497992f2 0x1ef40ed87dc9a23)) (q (w 0x27fa678ccf119e6 0x2cca679c2d305b2 0x90c2c64b33847a 0x74c5c04d1387ea) (w 0x1f740ef87969a2b 0x24240eb881e9a2f 0x22040eb88069a33 0x34762ec86649a37)))) (q (q (q (w 0x237a3cac7951a2d 0x17dc4904a8f951e 0x17dc4914d1791be 0x292c3ad4d1f91c2) (w 0x30f41ae4d2184f6 0x258622a8960987b 0x25864b08b370a45 0xac403e8235055d)) (q (w 0x1b1c1e081b30632 0x2e1a18cc6e10d42 0x2b04604859d0bce 0x19142098806966f) (w 0x2c3e58784c48827 0x8fa4ebc9d70991 0x250c1c5423f936e 0x106c28f438b835e))) (q (q (w 0x348e1ce80c6970f 0x62a692c39f0041 0xabc0104d27977e 0x34ae671818a9a53) (w 0xd42696c0730339 0x24dc4cb4d2f860a 0x24dc0d84d3192fe 0x1202699c14b10d6)) (q (w 0xa840d14d35888e 0x34de0a581b08543 0x33625280cd0dc9 0x2d2a252c49b15f9) (w 0x177456046e58c4e 0x4ac06281ae9a73 0x3a43bc40c581de 0x34ee05d81a481df))))) (q (q (q (q (w 0x34f603981650339 0x173269fc6a10365 0x111c65e4d418bbe 0x35062148d40997b) (w 0x1f1a6a1c0df1159 0x28ac22f4d45839a 0x18744ee8aae9457 0x18745574b7b96f6)) (q (w 0x35264eb81b49a8f 0x352e171814b13c5 0x14926a6c2e313c5 0x7d42644d4f891a) (w 0x28a6514895883eb 0x14926a8c2c70041 0x100c5a5471d8e3a 0x35561d680209aa7))) (q (q (w 0xc0456382931729 0xb8c4504d578c96 0xb8c0ae89e29ab3 0x35764dc8b3e9ab7) (w 0x357e3e380f710ed 0x3586146828706bd 0x1c4266fc36719bd 0xb8c5874b839706)) (q (w 0x358e1d48888961f 0x21da6b2c2030ac9 0x7e42b24d679966 0x35a60f8856483f3) (w 0x35ae53e84af09a5 0x303a6b6c6271641 0x9a40a281430062 0xb641a78045133a)))) (q (q (q (w 0x15b2134c5a9067e 0x25fa16ccb4317ee 0x218219fc15d0e3a 0x2e5c2f38ac10586) (w 0x1af45a5862905b2 0x12342904bf78dca 0x118c23483c6981f 0x182432e86469adf)) (q (w 0x35b435e465d9ade 0x241232ec65d0cca 0x111c5b64d6d8bea 0x298c4304b6d8b8e) (w 0x2fdc2b54d6f85fe 0x16a41638a3a9ae3 0x35bc53e8629172e 0x197417f88611ae2))) (q (q (w 0x73c10f486197ee 0x73c49c421f81e6 0x2d1420485849273 0x2fde61988a8968b) (w 0x27a619c3930615 0x10fc212c4250d6e 0x3394292828300b2 0x19fc391836106ba)) (q (w 0x57430c87690ece 0x35be0e78acc8d6f 0x826b8c1c90fd9 0xe9c4084d73874a) (w 0x348a152c2a50f9a 0xa9615288ab0736 0xf02408c5390ab5 0x3840ce4d239356)))))))) (q (q (q (q (q (q (q (w 0x191c697864c9aeb 0x31c1d288629a5f 0x218e12a8aee818f 0x2562577c20118ed) (w 0x4044bd8a5b0c72 0x1d944ea87250d8e 0x1bba6bbc48d0e3e 0x22326bcc4e109ca)) (q (w 0x18740844d7b957a 0xa2417c8a468213 0x3140958253002e 0x5e0d9812d0782) (w 0xef415982b71a19 0x13fc38740c5877e 0x4b60e487768257 0x45200bc0170779))) (q (q (w 0x33bc456411586e6 0x131c60c881284a7 0xcbc44742898136 0x57445042f99146) (w 0x314445744ff91f6 0x291e221874c8e1f 0x1b2c3c2855906b5 0x8b42f385ae8ab3)) (q (w 0x31464dc8c8a8b5f 0x3dc5d7cbaf098d 0x2182686c4ef19df 0x273c4cb4d7d8da6) (w 0x115c2634d7f94b6 0x199414985c89b03 0x36161b682269b07 0x361e21982770b9d)))) (q (q (q (w 0xef26c4c1010991 0x92c128831506ae 0x1af41a68a7c86af 0x1db6217876c9b17) (w 0x12026c6c0d50d59 0x10bc4994d8f95ca 0x3b426f8c629b23 0xf5e1eb83ec9b27)) (q (w 0xfb619680f31421 0x365619681cf01a1 0x6fa65ec0651979 0x34ea286c50d0a26) (w 0x2aac3264513817e 0x2f8a555c6490c4e 0x275c25f45078a0e 0x1d9430a4d3b8202))) (q (q (w 0x1c3e0e7870e9b2f 0x366665087d1102a 0x26b61df89ad1429 0x366e23a82031075) (w 0x241a455cd431155 0x142c6144c6d98da 0x30a656188148a17 0x154a69ac4111a69)) (q (w 0x13226a1c1c30182 0x111c22f4d9d93b6 0x31466288af69b3f 0x184667286111429) (w 0x1b2c4fd878506ba 0x14e44bf815d0d32 0x130624484c0942b 0x1f1a662ccc5101d))))) (q (q (q (q (w 0x1b5c1de88b9155e 0x2abe34d8697129a 0x368656e84af0871 0x25a618c94d1861) (w 0x139c2ad40978b56 0x16ae273855e8ab7 0x31d26d1c4950a59 0x31d62b284b3199a)) (q (w 0x369616a83490791 0x1fa440581c70f45 0xf6c55a47958f2a 0x1c3e093870e9b4f) (w 0x34f2103c2071b49 0x281466341ef83de 0x28165028cca998f 0x1aca1f6c1cf07d9))) (q (q (w 0x72469946b3842a 0x218e2b888629997 0x1432686c3331a19 0x7f4134450d8a2a) (w 0x3361e780cc84d3 0x363a144c4bb0511 0x8c459b4d3387b2 0x4ae280812a966f)) (q (w 0x3362699c3db1a65 0x2f642624d3d8a2a 0x363e273856097b3 0x15a53fca7f100d) (w 0x8142b240579266 0x12b43698adc9b4b 0x33a26d4cab508e6 0x2e746344dab891a)))) (q (q (q (w 0x339e673882098d3 0x1f9a2e9c5d31645 0x14742a5852f1362 0x328e65188989647) (w 0x315662a8c850fa1 0x32aa087c2fd021d 0xe9444f42fd873e 0x17dc67b896102ba)) (q (w 0x2f6c3fc4c858042 0xbf46428c3f0a76 0x17dc67b8b110042 0x1dfc29042fd9a0e) (w 0x176e2ed8b6c8eff 0x32163e780f310fd 0x61c0c1805d0349 0x3106620819e80bb))) (q (q (w 0x36b63e283391145 0x202441083a31015 0x57444943a39026 0x61a407c80f11a6) (w 0x1840c34daf94da 0x2400680a69b63 0x346668c88b8814f 0x21d26d9ca7f103d)) (q (w 0xcbc49242f985f2 0x2f3a6dac889116e 0x19f40d845db8bb6 0x36e619789969b6f) (w 0x202c40e82bb0f2d 0x255468443a38746 0x3ae10780ea9b77 0x22926dec53911c1)))))) (q (q (q (q (q (w 0x283650687e706fe 0x36c602d8db10345 0x234a02ec05d033d 0x17e448d4dbd9b7a) (w 0xa542e74dbf91be 0x26dc1b042958b8e 0x370624682e30a4a 0x274e18d89d30991)) (q (w 0x370e45b85f11165 0x249c6e2c5f11239 0x221408088189b8f 0x22bc0ef87ac9b93) (w 0x1932346c68d0fe6 0x142426b4dcb8a22 0x373e1cf85529b9b 0x7ce02181f30279))) (q (q (w 0xd6c02a82810d65 0xdc465f4dd186ba 0xb145074cbf8fba 0x110c4cd4dd38582) (w 0x24c0218a029337 0x11ec23f8d329407 0x375623784751546 0x1e02690c2e31a41)) (q (w 0x11b45044dd7891a 0x376640c85f1103a 0x376e40c85f11039 0x16c26eec5f90f95) (w 0x377e11684111612 0x378645085ef113d 0x22d44438a731241 0xb8c528895894e7)))) (q (q (q (w 0x50c181813c94a3 0x378e0e483c08607 0x225c0a6834b0fcd 0x2e940d74b9d973a) (w 0x1fb41b888a8974b 0x27e453c89589bcb 0x29e634c87630d96 0x379e3e7832d1159)) (q (w 0x37a643b81d30f3d 0x2d52612cc2510fd 0x32d43e74deb858e 0x238e47188ad11fa) (w 0x1fda65ac47f0f29 0x1f926f6c7fb0be2 0x1fea33dc67b097e 0x1ef26f7c81d0392))) (q (q (w 0x20426f8c81f09de 0x9043f24df389be 0x184c52b856705c6 0x1f941ce87e88483) (w 0x22a26fac3330672 0xc145654cc5998a 0x1dbe34b876e9597 0x1f643db884b1211)) (q (w 0x37de0ed81df03c6 0x360a6facdf50f75 0x11345604d838bc2 0x37ee1ed86bc9bf3) (w 0x29861b88a610259 0x20520edc1db0fe5 0x1b4a6fec88113c6 0x20944984dff8236))))) (q (q (q (q (w 0x38061d2888e9263 0x3802701c7370abd 0x380c07986c714b6 0x337c43b88b909ea) (w 0x843e385550e1e 0x42c089883089eb 0x2dfe5bf835e8e1f 0x2072133c2670831)) (q (w 0x106645b87b503a6 0x35126f4cde9100d 0x1e4a6a2c7a315de 0x35140e781d315de) (w 0x12346bb8ce49a8b 0x380e21986069c03 0x2562702c18b07de 0x13d44054e078c3a))) (q (q (w 0x24408681c089eb 0x38260ae8524821b 0x12b409e4e0b891a 0x23d45b088e69c1b) (w 0x26a2bac5750ade 0x16ac48148e789ce 0x3082474c8e91236 0x2d861e083bd0562)) (q (w 0x3832610c55f115d 0x2b6c1cb4e0d8962 0x3545484e0f8cc6 0x11bc6824e1181b2) (w 0x8bc16e4e138f2a 0x276c370865085bb 0x17cc3f646518e32 0x1fdc70287ec9c2b)))) (q (q (q (w 0x17bc2f885f30ff2 0xeec30286569c2f 0xe7419487e48777 0x173464487e68653) (w 0x18162e8865304ea 0x28341bb83290fd1 0x193c3ef87f50fce 0x13cc2cb84148653)) (q (w 0x18743a08bc50466 0x1e143028656882b 0x165e3be87730cfe 0x163c2ff8b1f0481) (w 0x17c43fb87e30c3a 0x385c1d680888483 0x1f8c26f84e70fde 0x165c120863a8c0b))) (q (q (w 0x1f9c20a86050652 0x12242978147074a 0x1fb44c987f912d6 0x17cc2f885ef0fc6) (w 0x18bc30e87eb0fea 0x97419142418c9e 0x25ac24486130ace 0x1dc43f687f90f22)) (q (w 0x37b431f85f30bde 0x1ff430e864f0bfa 0x1e4450080ce8653 0xf041cf87e8882b) (w 0x1dc431e86030fc6 0x1cfc38484150dae 0x13cc2ab874f13d6 0x151c120832909ce))))))) (q (q (q (q (q (w 0x1fd4510862f0a8a 0x1ff430e864f0fd6 0x44c70b42418fe6 0x1f8c3f687f718c6) (w 0x1fbc194c5f30be2 0x1ff426f8a1d09ce 0x1fcc12083630fe6 0x140c19442418ffa)) (q (w 0x159c64a86128653 0xea43f143238646 0x296c6c9863e86c7 0x1da43c886c70ee2) (w 0xe943f382e30c2a 0x37d42b383630fca 0x1f8c3fe832904ba 0x1fdc2fe85f30fda))) (q (q (w 0x351c3dd43298be2 0xcbc5b343639bea 0x7dc10587dd0fd2 0x1e44363877106c6) (w 0xc8c3f844158ed2 0x1fbc30e864f1c0e 0x15944e183628647 0xc8c3c884150ee2)) (q (w 0x1f92191c7ef05c6 0x1f8c3f383230752 0x1fe42fe85f30fda 0x1f8c19483a50bde) (w 0x9063fe861d0482 0x2c3a191c6011461 0xaec45a4329891a 0x2d8c41943638f66)))) (q (q (q (w 0x9ac1b0441596ca 0x18066cf83dc8b2f 0x3192301c0f31285 0xfbc30046058146) (w 0x18be391851e8c03 0x18ee43883ad103d 0xc4a329c5ef1241 0x1f7e0d981af0102)) (q (w 0x34da3f1cabd11d5 0x10923f7cc8b1372 0x148c142804f00de 0x1b2c4fd818d06be) (w 0xd1c185404f8d2a 0xc2e10589c480df 0x10961f880a108bd 0x27445fe47f5885e))) (q (q (w 0x264e0418d3090e3 0x2d12056c2610159 0x1ada130c59d08da 0xea442e49c3891a) (w 0x7345db49d1873a 0x287652983989403 0x1f2c518c5f30fad 0x13e44e08ab5161f)) (q (w 0x1f1c1cd87c4963f 0x1f4c2368ddc98cb 0x322e1ec86bc9913 0x1ef26a3cddd0fa5) (w 0x2b845db87c703f6 0x7ee0e186e10d42 0x164c570c3a919bd 0x70c30e839f0f8e))))) (q (q (q (q (w 0x1f043ed87d90a86 0x1f1457089928b27 0x1f1c3de8021074a 0x164c3dd8da503e2) (w 0x2c7c23687cb0386 0x164e3ed847f0f26 0xde61bc837f18c9 0x310a1bfc59316a5)) (q (w 0x7ee2a181fb06f2 0x1ef44c98d730f89 0x1eec6d281f10f8e 0x1e4c23687cb03f6) (w 0x15940e187db08fe 0x186c56c80ed163e 0x305c5a58bdd064a 0x7ee58f8c8906fe))) (q (q (w 0x2c945028d8d0f7d 0x7ec3e7849509ae 0x7ee2398ab5163e 0x2af453e81b916ad) (w 0x2e420dcc5f70faa 0x1f5455e8bfb1bd6 0x6e410685f70042 0x7ec2b28ab50dca)) (q (w 0x2c7c644846d0f96 0xf1433241b98152 0x15942fb87d50bb2 0x2c7c0fd846d0f96) (w 0x6e623f87930372 0x1f4c0108e050f95 0x17bc2f885f30faa 0xde61d687c083f7)))) (q (q (w 0x159c3e782e30d6d 0x344c3fa84890f86 0x843e58b25023a 0x17cc0fd87d50fa6) (w 0x2c7c08ec5ef0be2 0xde43de81b90fae 0x1acc1af41b98f8a 0x6e41d287c083f7)) (w 0xdfe25783828373 0x148208ec11d0fad 0x1e2c557097a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,193138594659002634868287946758),(5,98967590600839),(7,98967590600843),(8,981883686357368922),(9,657604719695413264),(11,239478555724302879372056982676053456799775627191435274),(16,174),(18,11275460745),(20,14564114486),(22,64383048328715367900954771),(28,1139547609419415733),(29,37783396371375504784556064),(30,139104597442794),(32,123616834470152191827386402),(38,309514329630174497402702397472),(39,567608602161276519391595796357003050434577),(43,1067469673812541582),(46,539798683504857145659517730962),(53,76473708761182573218447534),(55,75264635128894884081246356),(61,435806883542358030672054009992),(68,837756402579759239),(74,113809252556943),(75,1121515067961319577),(77,1540281106246066246),(79,1342130966025822218),(82,27506309415020548453507086),(83,927828394523099279),(86,127006882013353),(89,1121523315305160857),(90,1819510327235371014),(94,1139547061341741268),(98,7870367244415686452791706793541649),(99,14362787926),(101,1121523315976560841),(102,2028471242300489109506482273075206),(103,111838108835818465202454612),(104,16926990841650492131713038),(107,98416425255046),(109,10551929440373620023313),(111,1540281106246066198),(117,304924905965468774488509382595634906923144),(119,1085453832127946897),(120,269902967976462551764787347462),(129,3394610784962370650134),(130,118477903405421912725274630),(131,716156463526002742),(132,4612231004015582208029),(134,5903674260600472608903),(135,139100234809512),(136,5050916748228279694518374927654944),(138,309512818472836928721450778650),(140,1121520016971997386),(141,139104865886413),(142,72543519138675079736713240),(144,963870386419859607),(145,1121516168412782793),(148,1139543208487010334),(149,1139539913442271447),(150,11806208973589243486237),(155,9150666051479267909830),(169,29319808829438023770046493),(175,122407096840672632358789126),(176,9187500967539676381337),(177,6715331001493094449206),(184,136905372737696),(185,58035339135439730027274273),(187,8523413693231168536710),(189,111611974123661),(193,981886983952629915),(194,3383607),(197,8523368657784717525126),(203,1666395640714379335),(212,1121523315976626377),(219,76171182131347190535807180),(220,123709487775768),(221,65288672696703320975310984),(222,36574175444400737622622240),(223,1139547060938899656),(237,8264843959344669401113),(243,1008911879848984609),(246,2454431560583041301546289728946210),(247,716158662347989131),(249,65287861012938631364616327),(250,1670883296013762582),(252,123709554942097),(253,52174349017582079009859652012376014858),(259,869298093518168209),(269,91819019944070),(270,94018043199622),(271,2398324453952576544793),(272,124804368777350),(275,14905419600110310195234),(276,92918531571846),(277,95117554827398),(281,194620672491619),(285,1324114368224616454),(287,11621863147636018077725),(288,1116978477884383260),(290,69823804979453883109982342),(291,1035927981531652230),(295,139104396075125),(297,8043645194137707954209),(299,1139539913509036205),(300,9335174030106943537182),(302,9150666051479267893455),(304,9187564043226314449110),(305,931039717331005828323848421448),(307,128102769434758),(308,616566985314505793359047762065),(312,13282160193960348811304),(314,1062978718233223343),(316,1085496717980852429),(317,14020088512499241410589),(318,1053944578930204810),(324,103371201177208931308200006),(330,1058470170803470504),(333,129206173704365),(335,9298244509318241558704),(336,8744603462786566275220),(337,71333560125763489681875089),(338,14362001441),(350,1666466558878638135),(357,1589821252104241226),(359,7121262966551994310710),(360,139104932995265),(363,963853886832238615),(364,9335174030110903435433),(366,1080969475833340048),(370,7121294492848293650486),(371,116009685147786),(372,837771247731761298),(373,102266796671155),(374,102266796662930),(376,1139539913509396685),(377,112443752373287389384835154),(379,114859759342597481028821024),(380,9150449853955188408377),(381,2629947),(382,70730425570698808674344991),(383,15705358542),(385,7969808679346279465096),(387,128656686366774),(389,123708951240857),(393,117570471193471488694116358),(396,8782716688776668839248514517295126),(398,1044962121035858055),(399,75264524642109967228846280),(400,3579064702804748009504),(401,37783101264017565484982304),(404,27506309415035393538449430),(413,869296444452053046),(414,1013428126947156118),(415,27506087995559712257204238),(416,120410886234317),(418,1008905284121591904),(421,711654509138894875),(422,1103511116020621519),(427,6491138615640113003696900110884896),(433,8633940996796946661425),(434,1040449725315375251),(435,1116992773347090489),(444,10671554584),(447,9335133493864758403276),(449,1139544862251368652),(453,86445058993852977741291542),(465,41875550185329618828039415127968317470),(469,968387729405624455),(474,235851754438688),(475,12618009843415447429145),(476,117570471175457090184601610),(477,7708107968795989421022639869624376),(482,856683826994317094600625569815),(483,1139547610761756872),(489,144296673199045706213600313230392679481376),(490,14794739153262386675778),(491,118210990121095),(496,3579060206902842753046),(498,12027736546106405347334),(499,981903480452669641),(502,2398324453952106733582),(507,1139547061341356205),(509,61661120465599488792330378),(512,1116992771535577142),(513,136905372737753),(515,15532626932808100134920),(518,128107534688406),(521,963870386419859479),(522,9187564043223227007144),(523,455612715245090992391564951686),(524,8855301933380123099169),(526,132506990485680),(527,103370795438872269179502607),(528,2028466290842674116885172300431366),(530,968387732895555719),(540,8634062632476437233868),(548,129207784546474),(572,123615100291544634567647238),(573,15101231249),(581,11806479223652350337056),(585,12470404365078758055954),(594,8523382168583599734931),(607,10551929453568162258958),(608,1540347076943732806),(622,8080642293667281977494),(625,122408203798455938494070850),(634,74960485185573317100970048),(639,8855419042361449373723),(643,1040451375120064665),(645,1139547610023633080),(646,1139539913442271385),(647,1121528812930719897),(648,136904298930380),(649,846774047262015633),(651,122407096840658888262115334),(652,139104597057693),(653,819754099772031030),(664,5050916748228279694518374927663136),(665,213862125977699),(676,1085496717980950733),(680,1040450275608019079),(681,1008911880251637793),(684,126035128903319903525101618),(685,12987052816778924843040),(688,36574286124867380446691360),(689,126458871267424),(692,129757607059595),(693,1884387),(694,1917155),(698,203424282624101),(714,1950094376806252576),(715,1414224295198343194),(717,1010270902270517678032560750642),(723,7896044219949998620695),(725,1585333595798167584),(726,76171514195260714266558664),(727,9335169526511208628397),(728,136355549880488),(731,57128423418805974448898184),(737,130305752514731),(741,503638508511075218679651362702857299361826),(745,37783101309056310470508573),(746,626472924366164547869358022856),(747,14905473674646081077292),(749,9335137998015014060238),(753,1058458625931321514),(756,113261912318006),(757,9298244509318241452204),(765,1044962122311000233),(768,8523364152535823220878),(769,86441553675610017862246425),(770,69823472938063306794852511),(771,932356186829086859),(776,63145347823020697107979014712485896223),(784,792729752825061391),(785,5050916750045727257143868581839048),(786,118211795427475),(791,1932094823784398922),(795,1878069771875745852),(797,16643981342),(802,963870386016215063),(808,849264650346164774728439889952),(809,136355146301553),(814,1139547611097399503),(820,1139544861982433437),(821,14351864145614343323654),(822,8486466158039661658246),(823,14499438098204019736582),(824,14315123789751604543522),(825,14942159955973048975366),(826,15089733908562725388294),(827,15089887040847405711394),(828,3449143),(829,708156714351824009264122552334),(830,3514655),(831,3547451),(832,37782916774058281973399612),(833,9187564043226314367183),(835,129207314800794),(836,3481873),(837,100059853537310),(838,1008911880117420065),(839,931024605758134528723592339478),(840,3514649),(841,3547417),(842,3416349),(843,3383583),(847,1121530462063755417),(848,3547423),(849,14499591230488700059682),(850,14647165183078376472610),(851,14794739135668052885538),(852,15772262570),(853,4612122917624928198735),(854,120406859243667),(855,3186983),(857,32040223802813787805122570),(859,262472910368757936162890727455),(860,277328793864097631546246447120),(861,224307486441571),(862,16174973135),(863,1445687919737495574),(865,157786428899360),(867,3547447),(868,1445688469694636058),(869,3416379),(873,1139543212648243404),(874,80273610948675),(880,3547457),(881,3187043),(882,9335174030110903435477),(883,1783487032204247118),(884,14647165200672710262850),(885,1765472633694765134),(886,14942313105852063088706),(887,15052993570294320398402),(888,37783396371375504717447200),(890,1914073277308387342),(891,1819515829223211086),(892,3219811),(893,120906233110589793607778386),(894,14698496147),(895,67133518578305132504567109716080394274),(896,3383631),(897,27506309415035391927640086),(898,3481935),(899,1008893188419747873),(900,3187027),(903,7932964726946336424000),(905,29319845736440270485192726),(906,986403781008212107),(907,3514711),(909,139104596959389),(910,1292583126337929242),(912,1139544861915488429),(913,3514715),(916,106115086336030),(917,711649014735487006),(921,3514721),(922,3252579),(924,1053968766440915078),(925,1080944184179867760),(926,702641815480746012),(929,4464634540575601393696),(932,1040450275608043655),(933,6490985149463174725240367836741664),(934,277331515939561726010775109666),(935,122408351372412926619615298),(936,1044962121573015718),(937,1116972981198831736),(938,1053922586415644778),(939,3579064710499651502097),(940,3579060201952221806617),(941,11585118278274758623261),(942,16108044462),(943,7084252339176946802713),(944,1040445326933483655),(945,3416435),(946,3449203),(950,1058470171944542347),(951,1292586425275392031),(954,3088737),(955,11806208973589243494429),(956,16174973073),(959,27808651527870649867649038),(960,4464634531228745654297),(962,3416445),(963,37783211944481459865616416),(965,616564265231091863081573466134),(968,3383667),(970,864778000343892001),(973,1950089428668399638),(974,1544788004408139807),(980,4612122900030191558685),(998,14362820694),(1007,7890565457472423925014783756255249),(1008,972895730300936330),(1009,614091105937131996633853861981),(1015,37781108803955435071840270),(1018,8670956121173276352647),(1025,571996609764109550677930729494),(1026,8080619762471717273746),(1031,8043708259925788049435),(1032,12987070831177367224352),(1041,128658296782878),(1042,1058466323519676623),(1044,819735405792378934),(1046,837749804301860922),(1048,864771402066083904),(1049,1121528813870399654),(1051,927821796849270862),(1052,6936791011218813042841),(1053,136904298823840),(1055,981864992377716826),(1057,1008886590141939808),(1059,1008919579853389968),(1061,15100747921),(1063,8296213655892576140887563882840074),(1065,20771215915288153484462613428554760226),(1067,1135006073687965820),(1069,19647258443765338347929626),(1072,1139547611097399374),(1073,277330306866150144393750085666),(1074,1396148323836420134),(1075,1860019085455581222),(1076,8043645190835213647905),(1077,11806208973588706598929),(1078,981902930159517831),(1079,2213875032013177929754),(1080,37782510927659966658904096),(1081,1040450824424702118),(1086,76171514199765411257778348),(1098,9150593984536695742522),(1102,126457663143994),(1109,103371201321342811081539606),(1128,16108044518),(1133,131957100494954),(1137,931005870987166365753912754266),(1138,9150404801458388541468),(1139,12618117935304666701894),(1140,106394622747099001271402528),(1141,9298276025712023183453),(1143,37783396389389903025405981),(1144,9298167937122211668057),(1173,1040455773166624934),(1174,11584893080700599877643),(1175,16108011726),(1176,1058466323519627468),(1177,113813011112078),(1178,16108011694),(1179,2629919),(1180,2398346975798534291481),(1181,9150621011629736509529),(1182,9150593972441799458873),(1183,1008893188151312417),(1184,9150666047626010296409),(1185,10551947470165694996502),(1186,5801383230797183359292692140400662),(1187,1058470171944542378),(1188,37782510941167465194053654),(1189,1292568830941724704),(1190,3449209),(1191,1697892797673570336),(1192,8264979067335235330075),(1193,8080583695185146691626),(1194,119311441690777),(1195,26599578134303431016497166),(1196,13651113082135461191735),(1197,4464634536726706454560),(1198,188022327369750),(1199,8486484160886587252763),(1200,29319845736435318991872026),(1201,1040449725315334286),(1202,3088695),(1203,3383611),(1204,977399330801049742),(1205,129207314825423),(1206,1562817798295224380),(1207,14564360395),(1208,14228775057),(1209,11806461178465904492561),(1210,86441553801713007995387935),(1211,708131022280062442320593084447),(1212,8855301932278463569979),(1213,12617969311018801094687),(1214,16108011627),(1215,10551947470165694996494),(1216,86441775180659589822799886),(1217,977397681265098894),(1218,139103993176252),(1219,7637848342013284106256),(1220,11437526296992653131814),(1221,11806479192865622130736),(1222,10551974489564368805902),(1223,1445688469694595114),(1224,309514328670813196232205615135),(1226,277331515939597768003812868140),(1227,11806479192865622130720),(1228,123709756276890),(1229,2211030263823540322784191168659484),(1230,1121523864993988761),(1231,1139543212648317130),(1232,19647258394216945615552526),(1233,3121505),(1234,1581086),(1235,1670904189352116284),(1236,9298240006267967209642),(1237,176478126571552),(1238,309520072249192106574746091552),(1239,129207314784410),(1240,707150362641645626),(1241,3383643),(1242,7600896314770914394139),(1243,2842939),(1244,2580767),(1245,37783211917454912755327005),(1246,1134987379708313724),(1247,594245071879327059109264850984),(1248,15101231311),(1249,262472910368780454161027579935),(1250,123708950970521),(1251,8855274911783164182555),(1252,11806208971389213605905),(1253,36574286156372784414244886),(1254,7708108006276379231926934898696224),(1255,2629943),(1256,1499200),(1257,26297162157928486757777430),(1258,3449175),(1259,1292580927314640918),(1260,26599578080260235488083990),(1261,3383639),(1262,3088727),(1263,2547999),(1264,7896026205551691227270),(1265,26296202859679909463449626),(1266,1396148323769171990),(1267,9150593984536427307062),(1268,2892119),(1269,14315123807345938333762),(1270,113260301787166),(1271,131955221053470),(1272,113262583488576),(1273,131955221332032),(1274,1400652473420890154),(1275,18136064257745605194104854),(1276,1414163272303042586),(1277,3416411),(1278,26296202859679909463449614),(1279,837768498281513018),(1280,10551893411576533925905),(1281,435807790716356108556700885127),(1282,120410617774219),(1283,131957100101662),(1284,126457662914590),(1285,128656686170142),(1286,1135009371148263485),(1287,810742502202261534),(1288,19647110820264355939139598),(1289,864790096045736000),(1290,309514329630048393312789061646),(1291,262466865186225991416331452422),(1292,16108044391),(1293,8486340030308973068315),(1294,623997044324473749823011897524),(1295,8264979100320718872634),(1296,1135030266030686301),(1297,129206173802669),(1298,138554573168812),(1299,131956429463696),(1300,35062206468091818094813210),(1301,8634058125027579117706),(1302,3039553),(1303,176479401689138),(1304,131951596527640),(1305,1116998273120780461),(1306,1711436585998450748),(1307,37783211994006760236449824),(1308,37783211921949166198521888),(1309,1139543212648366256),(1310,3039543),(1311,968387732895285383),(1312,123705595469969),(1313,27505460738705563997962269),(1314,119860996235419),(1315,277331515939638287204440408098),(1316,1693481561117065272),(1317,3121467),(1318,1135043456143368222),(1319,130307766091982),(1320,35062206468091268137672726),(1321,1121528813870096557),(1322,9150639008432972570679),(1323,1666400589724663858),(1324,8892141388779454971934),(1325,1396148323836420118),(1326,1441255788969918496),(1327,1116998270905163831),(1328,19647221536763092773609498),(1329,1085496717980590253),(1330,6863008486290155315225),(1331,132505379922124),(1332,1414162722278686746),(1333,3579082699059637731350),(1334,129207784136843),(1335,1058466322848465038),(1336,72846488503903778604712080),(1337,792356587177400500631468638240),(1338,1139543212648317098),(1339,203426093613106),(1340,86749762019726339124682778),(1341,120410080518283),(1342,139104597450987),(1343,7084369466306188484638),(1344,1666385743700254775),(1345,136355885293748),(1346,12765709898994048819229),(1347,16980082805),(1348,16980476085),(1349,134704537428114),(1350,1044962122311188519),(1351,1135043459364593742),(1352,1058466323049865370),(1353,139104932765884),(1354,139104395731117),(1355,1040449725315760270),(1356,7084252354570109820987),(1357,129207314391179),(1358,8560262133282249809984),(1359,123159598186640),(1360,16980320444),(1361,123709622509772),(1362,7084401006900703273116),(1363,139104932954293),(1364,972895731240755350),(1365,9335174025161289031864),(1366,1135044010866049236),(1367,5821665632541562634455208732065824),(1368,1035926881885814886),(1369,9187577558973267247304),(1370,16175079636),(1371,15101141152),(1372,139104932921525),(1373,120411087610058),(1374,139104396075189),(1375,119310837670039),(1376,1121528814205984944),(1377,9298140884736309698590),(1378,968386083359498375),(1379,136905573990569),(1380,1044962122311327951),(1381,16980058293),(1382,10551929440923711389721),(1383,15235342503),(1384,123709622419609),(1385,309504657042854804172140847118),(1386,15503794342),(1387,1292566082363932698),(1388,1121520016703504534),(1389,16980541613),(1390,1053962723422486732),(1391,16926990841650492131688462),(1393,36574286084320138514333728),(1394,8855450584058294812829),(1395,139104932790453),(1396,188572754444320),(1397,3579064714900315308054),(1398,9297978704020017471542),(1399,132506251927705),(1400,3579064684661128249366),(1401,3579064684661128249358),(1402,1139544862318485692),(1403,10551803340134145040406),(1404,1121523315976298665),(1405,64987548258139110620332170),(1406,1040449725517127830),(1407,12765709902292852490266),(1408,9150422813659485626426),(1409,1117015863091470423),(1410,900821639964467334),(1411,1117015867252736089),(1412,1139547611365736648),(1413,1139539913509298381),(1414,131956025942106),(1415,131955221004312),(1416,16108044494),(1417,16926990841650492131721238),(1418,120410886275274),(1419,5829855740962542395422),(1420,131955691208848),(1421,7896134288640320413774),(1422,139104865845465),(1424,1121530463809020120),(1425,542278794823679445675146977338),(1426,118761685926023),(1427,129207314858189),(1428,932356186828890247),(1429,134704805863570),(1430,3615971714397513334806),(1431,1544764912113598486),(1432,8486475169637500305608),(1433,1121523314097250473),(1434,75264635363109005894017224),(1435,9187564043223495475373),(1436,123709622509775),(1437,986407080080089238),(1438,65288783476248604570755208),(1439,10551929453568162258970),(1440,1080984320985120922),(1441,1121523315976634537),(1442,1044962122311319758),(1443,1139545409590984885),(1444,1040455772629491847),(1445,1121530463808970968),(1446,14698496027),(1447,1581110),(1448,1116991675178483832),(1449,132506252402848),(1450,9335137998015349260457),(1451,1117027412192166038),(1452,6715326496793754263686),(1453,12765561280205473407007),(1454,75264118786712700272099528),(1455,8892389116999019921579),(1456,792352958149339777467081490464),(1457,124806650757288),(1458,98967590600871),(1459,11437373169657520209951),(1460,138554908500148),(1461,12765709898993713274909),(1462,1062978719844090062),(1463,1135039055613829232),(1464,9150566931049000927325),(1465,7859263338288086687922),(1466,1080990369574109323),(1467,132506990280809),(1468,9335174029561080512725),(1469,37783396384898398025883670),(1470,1040450275608510671),(1471,37783211921946417352228890),(1472,10551893412126692425745),(1473,188574029594674),(1474,9298240006267967250602),(1475,1558357077675171922),(1476,139104865845460),(1477,4612208495364367941682),(1478,75264524642109965081100456),(1479,3039579),(1481,1053941280395296874),(1482,98967590625448),(1483,927840490828922958),(1484,103370795438902506085302294),(1485,11437373169657520111647),(1486,8043618172539943247899),(1487,17833722122367609568706582),(1488,86446239585456102966550542),(1489,3039519),(1490,27808651527870649867649046),(1491,11806208974138932191257),(1492,94911671576630870917136428),(1493,1058459725174284427),(1494,235851754471456),(1495,26599578080275080573018134),(1496,968367938397724810),(1497,131956428595296),(1498,131957100642400),(1499,10551893412126692392977),(1500,13282160193960348950568),(1501,136901546647641),(1502,128656686120984),(1503,136903762043084),(1504,1139547609419391129),(1505,14462706763836066160646),(1506,123315045737123898500644930),(1507,1058470171944280203),(1508,1540350382927732823),(1509,1585333595798052896),(1510,1324114368828596230),(1511,76473450479738995181469900),(1512,203424885522482),(1513,7896156809390994923666),(1514,1121523315238314134),(1515,13873091020661667110968),(1516,5131749237812957813606754799583254),(1517,139104395567261),(1518,9298280541963484332243),(1519,1135044011470029001),(1520,981903480452710598),(1521,1040451375187288265),(1522,1324114368224616471),(1523,1085494518957662409),(1524,56825306493165181198278795),(1525,916177786918906049288787607570),(1526,9150404794861318774800),(1527,1062978719373934731),(1528,8560329705974532849870),(1529,136903761952921),(1530,86446276168209071780134943),(1531,9150512907648506642489),(1532,139103993151661),(1533,139103992914077),(1534,11806479192865622065184),(1535,1585335794821455904),(1536,129207314800787),(1537,16913473737),(1538,173179591688224),(1539,9335137998015349203089),(1540,1121530463808970936),(1541,209463475404832),(1542,8855419025868774957083),(1543,1558296054712688666),(1544,1121530462734844057),(1545,1085496717511073962),(1546,136904768684089),(1547,1121528813870317752),(1548,8043744286519219970071),(1549,9334831712004035788945),(1550,139103321948320),(1551,1666395640982552619),(1552,12987516739767077699616),(1553,10884029392041627942946),(1554,8043618185727237677083),(1555,7563885732483294199953),(1556,9298167939323516395550),(1557,7859033637662647066764),(1558,9334867740801054752921),(1559,8080601732130087682126),(1560,127243907094933251748798519),(1561,76473560930495114746503316),(1562,65289853400915678606860424),(1563,810742502202245148),(1564,1080962878159519856),(1565,13651032017342168522807),(1566,37783396389387154447810586),(1567,9298212975316300472413),(1568,623979815102172692073891971220),(1570,864778000343506977),(1571,55616380669045303061651592),(1572,98967926169768),(1573,11585046203638290464813),(1574,10551974491763392094230),(1575,128658297012282),(1576,37781108803955435071840278),(1577,711652310518341665),(1578,8264852999535111446559),(1579,9298275989428407902297),(1580,8265069192108837552161),(1581,9298140900131283918875),(1582,986403781008220314),(1583,11584825526706189361181),(1584,9039945047492867580111),(1585,1040450275608486038),(1587,8265123232005697019962),(1588,8043618171432042995739),(1589,8670987639219748421766),(1590,8855446079355061403737),(1591,7896044216647773003834),(1592,8043618171438351753274),(1593,8855148809893817745441),(1594,1139545411000426656),(1595,132506251952281),(1596,188030850195478),(1597,138554170458236),(1598,138553901826172),(1599,1035907084434268175),(1600,128658296766492),(1601,128658297274458),(1602,8043600154838469697559),(1603,8486484127351483146333),(1605,16174932169),(1606,123709487841425),(1607,15705161831),(1608,131956831895610),(1609,131956832206944),(1610,129207314800723),(1611,9150666047630171045977),(1612,981871590654828571),(1613,1585320401054195729),(1614,136355549855864),(1615,9298240006262598221958),(1616,864778000075071521),(1617,8265006138415116664865),(1618,1080990364205138054),(1619,16108011703),(1620,56825306493165181198278796),(1621,8634085138372831223839),(1622,8486367051903113371681),(1623,58034269170230913495998497),(1624,128658297061440),(1625,183),(1626,8892344059007882985505),(1627,65288783368158364753363089),(1628,76473708761182573218447543),(1629,7084401006901038776476),(1630,14631395471),(1631,777474102996887604790609461278),(1632,58035080944080237218766879),(1633,1139544856949137563),(1634,7600923336368410181665),(1635,128657559011467),(1636,9298280541412050698384),(1637,19647221500728248306376718),(1638,139103322185943),(1639,1013430327111737551),(1640,8670983143871089336523),(1641,7505368117057443985594019069214804),(1642,75264524642109967430238414),(1643,123709487841433),(1644,123709554942105),(1645,5050916748232006472816148891484312),(1646,129207784546506),(1647,1116998272919207993),(1648,70728027169676516144496746),(1649,118761685377159),(1650,12765561280206010277919),(1651,9297870661063897899023),(1652,27808651527885493341773846),(1653,8043645194133748531233),(1654,8634085138376321482785),(1655,26599578080275080573018137),(1656,864778000343957537),(1657,8892168412026620747834),(1658,128656686448704),(1659,128657491869786),(1660,8265123235304366096417),(1661,126457663193152),(1662,126458468614234),(1663,75264524651112766155096154),(1664,29319845736432572427624479),(1665,7600923336367873310753),(1666,1008911880251736097),(1667,128657894522976),(1668,65289927079803932852248712),(1669,1139543212648112304),(1670,4464503917492159569945),(1671,3894655970672827581642032573849633),(1672,96723215973969593341706272),(1673,1040455773166362759),(1674,10551893430268634284049),(1675,136355147006072),(1676,9150593972440189042721),(1677,8264961087019841667105),(1678,139104396075196),(1679,138554170261628),(1680,4612231004014038671389),(1681,3579082717203257491488),(1682,193),(1683,75264155635160452967776390),(1684,96768433111182),(1685,8523368657784717566090),(1686,5903665253400882323595),(1687,75264192533143952200892568),(1688,309512515282083774287235506190),(1689,1080982672120594589),(1690,1080992018707628235),(1691,10551803340134145040398),(1692,9187564045425672847533),(1693,26297162157928485549760526),(1694,136904298455193),(1695,1950076232918024206),(1696,1139539912234213546),(1697,554655172533157426116802183201),(1698,72846082531392026856136735),(1699,126457662865432),(1700,26297162157915291007500302),(1701,26296313544650700127199261),(1702,26296313544650700127199258),(1703,1558295504688332826),(1704,16174686377),(1705,1121530463808970977),(1706,159),(1707,1121530462130905259),(1708,1080966172666945587),(1709,27506272395444807218233375),(1710,11621840609843316252698),(1711,7084369463005371957271),(1712,1414190210337841178),(1713,131953140301878),(1714,123709554925713),(1715,12885426230),(1716,123709554942109),(1717,76473450479733497422061766),(1718,128657893679200),(1719,10551929459065653248025),(1720,7600761162795520892959),(1721,187),(1722,5903665253401217884300),(1723,104878779373510317423648799),(1724,123314123386405015691821122),(1725,8892389089508141793334),(1726,9335174030111171772494),(1727,37781330205429911982964758),(1728,12617969311018599497743),(1729,139103993348269),(1730,1000285777286429109445917474850),(1731,1058470171138973835),(1732,12617964804669589348383),(1733,1139543212648259791),(1734,14698078355),(1735,36574286124867380379582496),(1736,1058466322848489614),(1738,2398324455051618361358),(1739,231454983077938),(1740,1008911880251703329),(1741,136904298438801),(1742,1860034480363323414),(1743,113813212414094),(1744,9039958558841371214028),(1745,120410953392282),(1746,123709555220637),(1747,16175079629),(1748,9335137992516986151118),(1749,27808651550403491478626326),(1750,9150422813657874776121),(1751,71032730812567764683939986),(1752,4422030815271715945757926849896587),(1753,9150449851754554531870),(1754,9150666030035837517881),(1755,1932061834408574990),(1756,96718677800160054364004384),(1757,64987289796530653948436616),(1758,9298140911124588765262),(1759,136354878570616),(1760,27506272463000450896314394),(1761,131956831944768),(1762,138553901154417),(1763,138554573111420),(1764,8486322015906839584791),(1765,1121523865665241272),(1766,1121514518809354390),(1767,1008902534402801697),(1768,6368939089060312379133258705018920),(1769,6641625099887354978334),(1770,123709487816849),(1771,4464634533428104454169),(1772,126458937983006),(1773,131956831666206),(1775,9335156015162772258989),(1776,131957100331066),(1777,11806208971939439173661),(1778,7600923335263932358715),(1779,8043645190834743615543),(1780,7084369466307731963937),(1781,9335137998015349252265),(1783,8855148809891133005857),(1784,9150296712869919252510),(1785,12987485177736650776608),(1787,1116958682647896093),(1788,1121528813870227632),(1789,16174932173),(1790,4543710409148386094868209466605594),(1791,1139547061341741273),(1792,36573400654127493898756127),(1793,1058459725174530187),(1795,111830250545357214578073655),(1796,12765556771658043711519),(1797,12765556774406822780959),(1798,7859263322892843270280),(1799,9335151485171711508636),(1800,1058466322848080019),(1801,932350686586437665),(1802,113260167569436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27aa08ac5390229 0x30ea25ec5350a6e 0xde462945938ace 0x20c43d43798fa2) (w 0x20c46f47bf8f3e 0x36a42b247c18f6e 0xe8440d499388da 0x2c7e07981b895c3)) (q (w 0x1f125c8c48915b1 0xe4460e4c4381e6 0x30ec5d181b4983b 0xb5a629c10102ba) (w 0x17bc45b4b1f963e 0x1e52644c8b518cb 0x34142f988a908de 0x32d665a8d049b27))) (q (q (w 0x32d665a8d93116d 0x22a2132c2650289 0x360425f4d719ae2 0x1cdc39686a113b6) (w 0xde46af4d818202 0xde43e34d5f81ee 0xb146608dd286f3 0x74c4594cc18582)) (q (w 0x73c3c94d938f62 0x74c3de47938f2e 0xd720f2c79303ca 0x37423c9c15d06e6) (w 0x1e5e12882e3064e 0x1dbc0d9845715d5 0x36a607a84e90edf 0x174a361c6c3176d)))) (q (q (q (w 0x2c5c40f45d38396 0x2fb65f687a2962f 0x349a6e8c9791141 0x2d92693c00d0012) (w 0x23ba5b9c49f16e6 0xb0400748ef865e 0x8fc3ad42c5858a 0x224c2fb889e847f)) (q (w 0x2d1a6e9c6bf0eb7 0x179633286630bca 0x2d1e47984e711f9 0x37761ad8a4b0cad) (w 0x2222586cb0d11f1 0x224a6f6c8870bde 0x206a6fac8a10be6 0x1ca240dc7f90396))) (q (q (w 0x2aec58a4e058396 0x385e425879e9577 0x187451a899b0cad 0x38665a788769337) (w 0x1a2e0e881e90d15 0x77c70bce171101 0x71c70b4e1b83c6 0x386c43b87290396)) (q (w 0x385e68d8e188e53 0x35d44144e199096 0x2bc045809102c6 0x2be2f988888123) (w 0x3a44b8887b0ef2 0x146c12f813a9c37 0x7bc1c98395020e 0x2440608e1b034a))))) (q (q (q (q (w 0x65455081f29c3b 0x41c0e081630322 0x2460488e1d00e6 0x146a0f9c5f91109) (w 0x1140b18c1b185a 0x70c70c80910086 0x24439487e48123 0x220401481f88123)) (q (w 0x1f940e281dd100e 0x35920e2c0910f86 0x7a444081dd8052 0x2443e183a110ee) (w 0x307443b41f9838a 0x201c0e881cf1102 0x2443e181c503f2 0x2d3c6f440918386))) (q (q (w 0x7e61d081c58122 0x2204394c0291ad1 0x7140fc887703d6 0x33620e2c0910f3e) (w 0x201c0fcc8810052 0x7640e381e10f86 0x2443cf81c50fca 0x1f9470288808123)) (q (w 0x766057887a838b 0x7863cf846f08fe 0x201c3f281c5038e 0x77c0f041c58742) (w 0x71443b81e31102 0x43468d41c58fca 0x3841e4882910ee 0x1cc0e181990322)))) (q (q (q (w 0xa40a241df838a 0x2ee05d81c303be 0x2ec5688c3508f5 0x2ee0e281c3089e) (w 0x41a0efc389059d 0x21dc68d81e183de 0x70c09d851303be 0x3045208e1b038a)) (q (w 0x77e0e281c30176 0x20a20f1ce1b0389 0x18406a81ef8056 0x78c0ce813b1543) (w 0x77c0e281c30176 0x64408688288177 0x70c083813d01c2 0x4360e280730052))) (q (q (w 0x346a0c8c0e908f5 0xcec43b810d1482 0x43605d81c500ea 0x97c0b681ef0181) (w 0x354180851b0732 0x366c519819d034a 0x5b60e280910386 0x32a40efc2970731)) (q (w 0x59406083a70376 0x5b468d81070116 0x71404881c30762 0x2ec098810d0052) (w 0x304550819a8117 0xd0c1a482cf05ca 0x24609881c50386 0x434048808b10ed)))))) (q (q (q (q (q (w 0x386c09e408b8176 0x71401481c30116 0x712048c0b10117 0x4bc0f040b19482) (w 0x21dc68d81630382 0x10c0e281c305ca 0x2c4048808b008a 0x4bc5f481068177)) (q (w 0x7140e181630382 0x2ec048808b0086 0x1592045c0b11c2e 0x201c0ea88810052) (w 0x22c3cf81c30742 0x37a40f581f88123 0x22c3cf809110ee 0x2b440c8813c8117))) (q (q (w 0x70c2b2409180ee 0x220205dc0290163 0x22c3e180bb0d16 0x104a05dc74b0117) (w 0x3092083c0ed18c6 0x6bc0a383a50d0e 0x1b5c34b810d820e 0x17c40108d11110a)) (q (w 0x22246f688070576 0x1594236887703e2 0x7743cf808b1b4a 0xe9443a41318052) (w 0x22142f8888882c7 0x221423685e882cb 0x265c446416d82ca 0x22c60b86e5064a)))) (q (q (q (w 0x66e1b58d1c8323 0x337c05d83bd111a 0x2ee43b808b0322 0x25fc0768b3b10fd) (w 0x2ec36b8697176e 0xe946d28ab510ea 0x221c0b680290116 0x1efc3cf88590bee)) (q (w 0x2bbc394880703ba 0x64643d85f31112 0x369455a80bb02c5 0x17dc443816d0052) (w 0x17cc4448aef10b2 0x104c5db86970dae 0x1e7c0458aef0322 0x21ec2f9888903ba))) (q (q (w 0x11b405dc729100e 0x1594100810c82c7 0xa439488070116 0x21646f680bb02da) (w 0x2bb2086c69702c6 0xe9419288750a16 0x4c415d83bf0782 0x2704102820110ee)) (q (w 0x1b5c0ee85650f3e 0x58c4448859021a 0x2ee04580290176 0x4c4086c2011389) (w 0xe1c22686648263 0x226417c8d8e82c7 0xb0c010416d9146 0x21820ddc41d0323))))) (q (q (q (q (w 0xbfc30784510c86 0xa4c2b58a750383 0x179c3328a53052e 0xa5c2d741c595b6) (w 0x34120eec1c507ee 0x7860e18993075a 0xd944fc8d5d018d 0x14b44028add028e)) (q (w 0x7841d68129061a 0x2a5456d8b89095e 0xe541c2836b0236 0x7141fb81dd0bce) (w 0x225457141e38042 0x7842368b7d0c36 0x1d6c56d8b1d095e 0x223c17c83dd0042))) (q (q (w 0x2a5418681e31146 0xe541c2836b0236 0x77414b85e7083a 0x2aba0f1c1c507ee) (w 0x31c25f814119be 0x1f4012808913c2 0xabc29684d30252 0x8c41a981e1075a)) (q (w 0xdac54a822d061a 0x15fc6ff8395070a 0x183c14985c90b02 0xf7425784b70c36) (w 0x179c53e841d0236 0xfdc14b81e303ba 0x1d6a012c021038a 0x1242388cf714a2)))) (q (q (q (w 0x4fc0a280ed004e 0xc341188353018e 0x37c47141c5845a 0x1b140c287170ee2) (w 0x328c5838d5f14b6 0xc3406381c3038a 0x7142f381ba838b 0x70c2b28a95004a)) (q (w 0xf642f38b888377 0x19a423b868c838b 0x179c118863107ba 0x37dc3fe41e1952a) (w 0x355468241e39172 0x12dc0f8c66903df 0x179c0dd81c503c2 0x6ee0e18565152a))) (q (q (w 0x159454a85e703e1 0x6ee0dd861b0386 0x8c40dd8a8315b5 0x7161c286648377) (w 0x32f40f0c5811a51 0x288c51d85af0b92 0x6ec1fb82970526 0x6ee2f381c5004a)) (q (w 0x2d4c1c7839503dd 0x6ee0dd83f70386 0x341419783ad10b9 0xe540e18c7703c6) (w 0xfdc0dd838f14be 0x78e0e181708377 0x6ec168839503de 0x2b0468e81c083df))))))) (q (q (q (q (q (q (w 0x7bc2f386610322 0x35542a941bb8376 0x2b041618b8c8383 0x99c0a041ef845a) (w 0x2e6c432880883e3 0x22d4521889e83f3 0x1902167c8f90ff2 0x34742b642e58b1e)) (q (w 0xcee2f381ef14a6 0x253431e861b0cbd 0xbe444783bd0db6 0xd4e307858f1146) (w 0x22a41c2c94f0c79 0x18f21c3cbf711be 0x2e845c087c117da 0x1b44366867d129a))) (q (q (w 0xeb40948c9913f2 0x11fc23683870042 0xa5c1a9860f0b1e 0xcec0e283f706d6) (w 0x2a540ee802517b6 0x186c18685e70376 0x159c6cb438f95b6 0xbf44fc8bcf0d9a)) (q (w 0x841d681291932 0xa5c1a982e308a2 0x2a540e283f706d6 0xcec08d85e70376) (w 0xc340128bdb03ba 0x4a61c78adb0c36 0x23f44568c3111e5 0xbf64fc8a290d9a)))) (q (q (q (w 0x31c17e8d551931 0xe3c094838718c2 0xd4c58e8adb0c36 0xdac14b860f0b1e) (w 0x77419d83f7038a 0x6ec01285e7061a 0xe12094ca9517b6 0x2f9418a41bb865e)) (q (w 0xeb465641c5862e 0x21820eec46d1206 0xcb448d87d30a1e 0xec40ee4297865e) (w 0xa5c1d4888483bb 0x1b8452e8662852f 0x240c14b855f0e6e 0x118c35e85110c4e))) (q (q (w 0x137c17f802103ba 0x22cc48b85f710c2 0x22120eec8d105a2 0x17dc65542978bea) (w 0x1cf2168cc591416 0x4a17ec8430396 0x21ca009c84303aa 0x7a40ed43158816)) (q (w 0x76c3af88ae83b7 0xc944cb41db86f2 0x10043a382628677 0x222c43c88830e9e) (w 0xd4e1668df884c7 0x1e021c2c5f31635 0x3434452438f8c3a 0xe9e44687db1252))))) (q (q (q (q (w 0x30ea1fbc34713fd 0x381a205c865147a 0x2eb43b3441d934e 0x37c1718b2e8a1f) (w 0x10522d7c4df0052 0xb0c60b8b4b060a 0xc941e04643858e 0x379c6bf88fe8cd3)) (q (w 0xeda345c8ad10d2 0xb6469746e5891a 0x1cf647589088e53 0x1f523a5c32f0779) (w 0x24123afc7d70bde 0x1e062f789230646 0x2f7a42cc61d1491 0x22ea18fc31f19aa))) (q (q (w 0x273242eca0d1532 0x21ce37088698f06 0x238e19784e70379 0x19024a7ccaf1085) (w 0x15724d3c4c513ba 0x6743ca42cb8596 0x57438e49dd8386 0x35b4481471d9286)) (q (w 0x1634537856c93c3 0x16c4ee4a438056 0x1a40ce49dd80c2 0x1c7444c4a4980be) (w 0x8045244a5d91e6 0x2a0e0fe8d2c94bf 0x1c7254ac1d7116d 0x11b44684a998836)))) (q (q (q (w 0x494015803314de 0xc45218cb301b2 0x32cc06c81250066 0x1f940a58a609543) (w 0xc940998d7f1882 0x32c41748c4f00de 0x9ac6ab864b0aa6 0x1834157839f074a)) (q (w 0x208c63d80210c8e 0x3b4228848710c2 0x149c5508a6f0062 0x367c0908bf308be) (w 0x32cc09280330056 0x127425883d91516 0x11c4559406f81b2 0x127454583d900de))) (q (q (w 0xac6cf812117e6 0x32cc06c81250066 0xba6478892880df 0x121e42e8a0d111d) (w 0x24142738ae90989 0x17d4481449d9242 0x29bc550806f093a 0x364092802b0066)) (q (w 0x3b42448cb3018e 0x139c2fa891a8c1b 0x1cb44ed84c50c1a 0x29bc550806f093a) (w 0x364092802b0066 0x3b42448cb3018e 0x18342fa88e88c1b 0x31c24480ed093a)))))) (q (q (q (q (q (w 0xac0198aa114de 0x1bc65980d9024a 0x1c1c5e983fa80df 0x1c090806f0386) (w 0x117c2938d9f1542 0x364092802b0066 0x11c4468406f9966 0xac0198a6f00de)) (q (w 0x290c65980d9024a 0x36409280330062 0x17c447b406f9966 0x251445c412191f6) (w 0x117c20d82ca8a4f 0x1312165c02b0066 0x1bc250460d8f3a 0x14e4165406f81b2))) (q (q (w 0x29745ce8a6a8943 0x20241968d7e8f3b 0x202c40388210f7a 0x8441fd8a210f3a) (w 0x3b41d28187073e 0x47c003893f0912 0x3645958a7d0836 0x204c56182ca90bb)) (q (w 0x217401042cb902a 0x47c015845f144e 0x12c41ed80d91966 0x1bc26684d117c2) (w 0x7fe0ff819c90bb 0x210c4de89491059 0x23a66b980211c06 0x20fc478ce030041)))) (q (q (q (w 0x23c439548e991d2 0x16c0ff48e991d2 0x16e219845f00c2 0x1c1c02d80130e55) (w 0x29f451340138aa6 0x2174089801311d2 0x12c406c8b2b01da 0x1bc26684d117c2)) (q (w 0x16e53e8ca48027 0x174420d836b0d01 0x20b42e485cf06d2 0x14e45d28ce9028e) (w 0x210c41f805b137a 0x1cac11080d70316 0x122407681131762 0x1bc26680d91656))) (q (q (w 0x12846b988a480b7 0x2972030c0ed0e3a 0x3b403080d79ae6 0xe7c345889680c3) (w 0x21fc4798021074a 0x122407682cb00c2 0x47c015845f0836 0x134406c8cb300b6)) (q (w 0x16fc32f406180de 0x17c447b81ff9256 0x7fc5bc42cb88be 0xb2e16588fa86d3) (w 0x337c29381bd09e9 0x3b401083a5073e 0xccc00b88b68943 0x13fc492815b0736))))) (q (q (q (q (w 0x2444465884d0fae 0x1494250881d1112 0x1b8435086931366 0x3b42af87370e5a) (w 0x17c40ff893a8943 0x106c250894108be 0x7fe01582cb08be 0xda40ff80d71029)) (q (w 0x11c422f841b00c2 0x3b402d811f0056 0x3645958cb30912 0x1bc26684d117c2) (w 0x1ea02dc2e70026 0x1c8433183c30722 0x47c6cc80270056 0x146465740278386))) (q (q (w 0x44c395884305fa 0x11c464f4027804e 0x4c02d80270226 0x364659806f1656) (w 0x20240e887c4804f 0x26940e8811c80c3 0xe6c030407b9b32 0x9c2388d9900f6)) (q (w 0x1bc266805b0026 0x27e44db852480c3 0x17444c836b02ba 0x20544798c551ae6) (w 0xac22f841b00c2 0x70c0458027023e 0x32cc06c848900b6 0x13342688be10962)))) (q (q (q (w 0x13440098bab00de 0x8842e7401380de 0x10bc01588f1043a 0x134406c801314de) (w 0x24ac468401380de 0x4c2b6802785ce 0x16e03784950d7a 0x1af402d86070eb9)) (q (w 0x4c037849509a2 0x1861d2889080b7 0x15b402d8431004d 0x125435e806f0026) (w 0x4c411402780de 0x36cc6bf882080b7 0x202432f85531016 0x11c430483a5134a))) (q (q (w 0xc41228a070d06 0x2cac2b6892b0b0a 0x364076880700b6 0x4c03784d11966) (w 0xcbc6bf405b804e 0x1ee38e88fd115a 0x228c17c861d1395 0x1c74452407b80f6)) (q (w 0x1c7443a40d791fe 0x35c03d811d90fe 0x106c1cf865f0aa6 0x163c3048607074a) (w 0x15b42c282450d06 0x1c74641407b88e2 0x106c6e780d7989e 0x1ec12383a50c0e)))))))) (q (q (q (q (q (q (q (w 0x1ee3f0823508e2 0x1e74633871d1619 0x916122824683ff 0x3412123c031074a) (w 0x91412381ff073e 0x117c20d80691506 0x47c03d8a27011e 0x122407687e10062)) (q (w 0x364595805b1966 0x2f8425880130ada 0x9c03784cd09a2 0x70c5248d048063) (w 0xe7c20d80d700f7 0x122407680210c0e 0x13445f084b100b6 0xc44958027099a))) (q (q (w 0x16e009856d00de 0x16c21d8b290e71 0x13445f083db01b2 0xc44958027099a) (w 0x35cc009856d00de 0xac69587388027 0x9e03784cd01b2 0x13440138ccf1455)) (q (w 0x173a013c01300de 0xac10e822108ba 0x3292018c02701b2 0x11b426680d90316) (w 0x2e9a02dc06f0026 0x370c52d8ddb139e 0x198c098836b1922 0x337c16e8b851c1e)))) (q (q (q (w 0xe940dc839f055e 0x296a047cb350ad6 0xdac64882e313ea 0x83466f81310346) (w 0x9cc03c8565073e 0x11bc59a808f04d6 0x12bc258846708da 0x16c203cc3a51382)) (q (w 0xb7405683510c96 0x24ac2e2839f055e 0xe940c380790b16 0x11bc6cf845f14de) (w 0x844e084af08da 0x9c018805b0226 0x32cc06c80ed05ce 0x4c03784d1099a))) (q (q (w 0x1e5452f845e804f 0xe9406b403193ba 0x4cc34f825d140e 0xc2c2b680310aca) (w 0x270423684b1095e 0x181c667841b08de 0x1c08f80211c06 0x13342688013004e)) (q (w 0x12240768cb300de 0x27a4261401381b2 0x355400940278abe 0x133c27e89828027) (w 0x190430e82e88063 0x24dc57b405b8c7a 0x1be0e48101025a 0x1e645f810118f1))))) (q (q (q (q (w 0x23e5be801318c5 0x23a056c5f71179 0x47e23180d7977e 0x404098c3ad1019) (w 0x18643b3871712ba 0x61e1e783d105c6 0x2e9c6b7835916cd 0xd641de41ff865a)) (q (w 0x2bbc46181d7167e 0x1f240378b670fd6 0x22420ffc8a703fe 0x9166b98021030e) (w 0x23c123c46312a9 0x1f41718d948597 0x91445f82cb0f92 0x229c0568d731122))) (q (q (w 0xfec3f542e99a4a 0x2bc410881470296 0x367c38a84b508e2 0x230c17489691306) (w 0x69c04784df07de 0xf34079871d1182 0xb2c3e481cf079e 0x35cc4488245117e)) (q (w 0x11b469288a7015a 0x2b60108131015a 0x1a72108c16b033d 0x1e940418a010dea) (w 0x2bbc3e48b1f08fe 0x7ea122c3cd0796 0x4b41b882b3064e 0x1b5c453886b1392)))) (q (q (q (w 0x1a6434b839f0d96 0xe94448814b1a6e 0xc4628083038e 0xc23f87a48007) (w 0xe05682450fd6 0x2ff20fdc39f114d 0x229c1b989970f2e 0x1da4370867f073e)) (q (w 0x23141e882e30c32 0x2b41d28891079e 0x1aa418a8482848b 0xb3415382a90c86) (w 0x1d2a154c5d91582 0x93c0dd42cb8336 0x183c68e858f06d6 0x1e44540424f8bb2))) (q (q (w 0xaa446682cb0dae 0x914467839f114e 0xf3c1e883a51122 0xc22880ad1192) (w 0x9140eb81fa848b 0x2332001c0031186 0x7fc192832f182e 0x1c6437086a10d8e)) (q (w 0x23c45f810112ba 0x209435e41fb914e 0x7ec17186b71182 0x2b446483cf07a2) (w 0xe7c0308003117a 0xf3c1e88a808007 0xf3c1e68e08815b 0xe001885e83f7)))))) (q (q (q (q (q (w 0xc40683ad10bd 0x23c23186d28007 0x7ee0fd813083ff 0x51c2cb42459182) (w 0xaa6217852f0b9e 0x17e445e81fb1182 0x1da43b3867f0e46 0xe9444882e3015a)) (q (w 0x217c00188c70ad6 0x7ec2fa88c883f7 0x23a001c003118e 0xe9442f41fb8a02) (w 0x232c2f888c685d3 0x1d9c05642fd8006 0x912030c85f00c2 0x232405083f314de))) (q (q (w 0x2a5c0c388be815b 0x2b436a809d0866 0xba444885ef1192 0xbf442f80031196) (w 0x4c2056c0610e46 0x18438b885f00f2 0x20340e8860280f3 0x1f2446088c31122)) (q (w 0x29bc66883a5022e 0x217c54b89630062 0xfbc04780610cfa 0x230a08bc2fd00f2) (w 0x20343d28c9b1672 0x217c08b80a30132 0x23c26f80610e66 0x203208bc2fd00f2)))) (q (q (q (w 0x1f24302807d131a 0x142427d8d9f1186 0x15b409b8d270a02 0x1e404783ef022e) (w 0x217c17e8003015a 0x22f2030c0610cfa 0xc46580610be6 0x1866f989cc8007)) (q (w 0x14b203cc37118bd 0x217a056c42b15f6 0xe00188790752 0x27140b18aef0909) (w 0x6c208bcab71096 0xef2098c08502b6 0x1ec209bc1af126e 0x6c20b1c8d91a2a))) (q (q (w 0x187c43141879296 0xf72122c6410c7e 0x167c2c542e98c56 0xfd42a882e715f6) (w 0x10bc66e42fd964a 0x12541ee41b7836e 0x14bc37e8180862b 0xd661eb83dc86a3)) (q (w 0x240a016c4970059 0x17cc2f888d515fa 0x2b5c0d74369920e 0x1e8c0e6880a8787) (w 0xf0a1e5c1e50f8e 0x29943e243c382ba 0x1cdc370804d0782 0x268c32a404d9022))))) (q (q (q (q (w 0x348a1e6c5391022 0xe5415143cf83d6 0xf4654f8aac8547 0x11762af8d8113dd) (w 0x972206c40d0ea1 0x175a233c08f0a12 0x1104029828f0ce6 0x63432d80c90032)) (q (w 0x1e140d78b6b0a46 0x1b6434b89b30d2a 0x32600185430dae 0xe7c45b8dd11271) (w 0x37346da418d903a 0x1b5c59f812d11da 0x1e436889670cfa 0x1f5c1cf88b71bde))) (q (q (w 0x37406a8147031a 0x5ac3fd8175103a 0x22240be88a105c6 0x241c42587b4825b) (w 0x841d4812c82eb 0x72c0e38174825b 0x5d63fd881d18e6 0x75c4768da90fad)) (q (w 0x5d4628417d920e 0x24620e5c81d0ff6 0x159c2bd82350b12 0x50430c831b04ce) (w 0xf7c26f87630cf2 0x34ec4ab86990d36 0x241a0a0c101097e 0x99e20c81d50616)))) (q (q (q (w 0x34c24480090282 0xeb440e849b11da 0x31b2069c7b501b2 0x1f5c0e689571382) (w 0x99c4fe414191da 0x1ed40a080d3064a 0x207408084990912 0x25c424d88ed075a)) (q (w 0x104454640d38932 0xff41f483e513a6 0x1bcc297842707ba 0x19bc2b688d11432) (w 0x34c040807f0d0e 0x213406189710f6a 0x40424c848908a2 0x23b409683ad103a))) (q (q (w 0x34e6b180030936 0xb8c0a0c3a51141 0x34e06983a91112 0x34e069812d1681) (w 0xcb407981cf1afd 0x4b4069852c84cf 0x24605b809081a7 0xa74048817b0a5d)) (q (w 0x384100819f033a 0x1e410588b68123 0x2bdc34c86cb1332 0x2de40e87fb02ea) (w 0x4b405b86ad0121 0x3652048cd731142 0x80c45b87b50106 0xb8c46e8999040a))))))) (q (q (q (q (q (q (w 0x63401040b79112 0x2443eb80b7138e 0x32cc44482e30202 0x35cc45080d3025a) (w 0x2222048c8ed103a 0x74445b839d08ba 0x23743eb817d18da 0x2de48388ed103a)) (q (w 0x14b4593849907b9 0xc145fd8c3882f7 0x168c3268aad0c8e 0x2c44096817b07b2) (w 0x1e20bec0d3125e 0x5f20c6cc4d1372 0x1fec069892f0166 0x325c1cf88b7031a))) (q (q (w 0x2284171890709be 0x8447681011ae6 0x82e0eb845c82fb 0x5f4105839f116d) (w 0x241c476881d11ba 0x34c0108091016e 0x24465988888123 0x24424d852c8123)) (q (w 0x1afc3bb4091825a 0x2466aa8090825b 0x5f629c89ab132d 0x82e3a58937097d) (w 0x285a147c76312b1 0x204041807f0b72 0x13fc61d81b51a9e 0x40447d884d1142)))) (q (q (q (w 0xe046da863e853b 0x5a408b819f16de 0x27ec3b18771053a 0x1c6438889db0d42) (w 0x249421e848d12f6 0x140c28a8ad111da 0x24447d80c309be 0x32cc4448d55103a)) (q (w 0x29043da820101c2 0x5a61008564822f 0x9d44504117822e 0x344010891f05c6) (w 0x113446e80830bee 0x2494199896f08c2 0x7342808aa309f2 0x1ed465988890aca))) (q (q (w 0x355440e81170fae 0x51c07283fa81a3 0x1a8406d84611382 0x37c041871911ba) (w 0x23b42b284df014a 0x343da81cd01a2 0x2c7c3eb809111f6 0x22246aa881d022e)) (q (w 0x35cc27f40d19966 0x13fa06dc81d159a 0x355440e80910736 0x115423788dc81cb) (w 0x22dc07281b51a9e 0x1a844fd80db039e 0x137c06f87190e22 0x3446aa881d163e))))) (q (q (q (q (w 0x45c3eb8cb31112 0x3446b2809111f6 0x36c6ea88ec81b7 0x13fc5cf40d181a2) (w 0xcb46b980db9142 0x70c3eb8205116e 0x222408b8b1f01a2 0x2446aa881d1966)) (q (w 0x1a84349801681a3 0x29438c807f0dc2 0x27e2052c00301be 0xe94450839f12f2) (w 0x355440e80d1181a 0x39634c86cb0122 0x2440688c0d035e 0x5d40108d55103a))) (q (q (w 0x323208bcd5501a2 0x4044768b1f0412 0x5d66aa881d022e 0x71c5c080e50041) (w 0x1fec46e81750f6a 0x207404880d1181a 0x60c01640e59aaa 0x12e431683a505d6)) (q (w 0x140c4e0849701c6 0x3b41868091126a 0x2c7c28180e50316 0x45c08088ed001a) (w 0x3446aa881d0012 0x8fc5c88924805b 0x5042a182e31a42 0x23b407688fb124e)))) (q (q (q (w 0x1fec49a802d0202 0x3940c5809101a2 0x23b40068b1f0a06 0x355440e81170202) (w 0x40409b40098012 0xb645b88891b6a 0x138a068c10b09ad 0xc33940e38006)) (q (w 0x45e001867481cb 0x1ba20a0c003109d 0xc1ea41758006 0x62e00186ec8307) (w 0x1bba0e3c00313d5 0xc33542058006 0x9d6001866e8413 0xf4a14ec0030a2d))) (q (q (w 0xc23c42eb8006 0x7b600181ec8617 0x1d3a1cdc0031329 0xc5e243d38006) (w 0xee600183b887ab 0x57a189c0030625 0xc00b415f8006 0xf660018d78802f)) (q (w 0x1f7a002c0030009 0xc42943e58006 0xff600184bc87f7 0x1cea001c0031335) (w 0xd543e64411813a 0x109e0c48c6886ab 0x1b0a220c1a71739 0x7446d4445d83aa)))))) (q (q (q (q (q (w 0x12860068db088f3 0x1e52052c1cd0149 0x331a0e6c5531a8a 0x1db45ba86bd092a) (w 0x10c454b80670ad6 0x12d6218852f013a 0x191425ecb0313b1 0x295409b40eb81d6)) (q (w 0xb46f685ef0202 0x35346f644c39912 0x130c60883251bc2 0x1594243820d140e) (w 0x14a454584ad0706 0x11b423789c108c2 0x12d465980c7001a 0x384c0bf81470862))) (q (q (w 0xe0e0b78179073e 0x130e08089d7167d 0x14a42448a071bda 0x32cc063860707be) (w 0x384c0a38431096a 0x13361cf816f02f2 0x133e2948abb17b9 0x27425a866d099a)) (q (w 0x1972266c431000e 0x24cc26685d51576 0x133625a8431013a 0x3aa25ec4130979) (w 0xe5c1168a330092 0x25c45448665140e 0x31c092893300ae 0x1241ed837e8093)))) (q (q (q (w 0x3ae4ec88148093 0x105c2098b03004e 0x198c7078301045e 0x1af410784af0962) (w 0x14a4244804908e2 0x10c404e860707be 0x34092817f028e 0x5e41cf8e13000e)) (q (w 0x31c266838302de 0x28e2013ccb3096a 0x1f7452688150a96 0x1266d9880b1042) (w 0x12c47068b05027d 0x31c02484bd095a 0x11c435e8cc7041e 0x27430383df1266))) (q (q (w 0x3409281470862 0xe0c0bc8e13000e 0x121c65984b5099a 0xe7c0bf816f004e) (w 0x3ae57580ea8093 0x1f9444685d31101 0x1272107c88710ea 0xb410781010bde)) (q (w 0x14a42448a07090e 0xe0c26680270092 0x32cc25a80c70862 0xe7c709817f028e) (w 0x3aa013c16f02f2 0x2fc09f84131606 0x12c418082dd08de 0x17b429486631c1e))))) (q (q (q (q (w 0xd34305829b0c8e 0x113402b82af1262 0x1db42e6857f159e 0xf7c1cf8e13004e) (w 0x27433680c70c0e 0x5bc03381470862 0x340bc812502fe 0x1e25a8cb3000e)) (q (w 0x3650381011bd9 0x14ba013c5ef0ff1 0x21da003c431000e 0x1b8436383bd062e) (w 0x82016c4c90e32 0x30046354007800e 0x1bf40038221000e 0x19e05083aa8093))) (q (q (w 0x249a04ec32f0d1d 0x7ac19040bf8be6 0x5be0fb8c7681d7 0x1f3a0bcc59d07a1) (w 0x26d20bfc7db0f26 0x216c0f5ca1b0bf2 0x2ff20fbccfb113a 0x1541ae420f931e)) (q (w 0x29043eb405586b6 0x10640eb81cf120e 0xb7645b881d1bde 0x189c61c809707b9) (w 0x10c39d40979782 0x7f409f814301c2 0xdb41b786b2827f 0x1a6436589f906c2)))) (q (q (q (w 0xefa180c2e30362 0x271c6f783218d92 0xdfe45088b71ba2 0xe0e19680f301b5) (w 0x1c7436585bd06c1 0x2cfc24683ab8d32 0x15b423380c70202 0xf46171830d123e)) (q (w 0x105e07689630f99 0x228417180db13c6 0x144359443189fe 0x2fcc04b864a893b) (w 0x15ac12b826b1a82 0x3b4284813e812f 0x19f459f81af0f9a 0x361c04b83610da2))) (q (q (w 0xb8c1b98dd1124e 0x1f5c2b584ff1142 0xc346da83250706 0x125c39d44b58762) (w 0x119426b83dd0096 0x14240918067000a 0x643e680ed01f2 0x19f40d88b3f035e)) (q (w 0x213425a89f90da2 0x1f5c22884ff1142 0xc346da80a90706 0x12d648c8a190762) (w 0x15b446884671621 0x278c3e683830fae 0x12f645082e309fe 0x122408a8ad906d1))))))))) (q (q (q (q (q (q (q (q (w 0x115408b85250b36 0x6417185f90262 0x6bc07c80ed0362 0x23744b184b48033) (w 0xa0415987b50032 0x1d9439188fb109a 0x1f3403e874b0d9a 0x36d40d780ed167e)) (q (w 0xef419383b1061a 0x6c401089670dae 0xc844fc86d10cfa 0xee200cc4ff1142) (w 0x19c435c811580fe 0xef419583270032 0x19f436b81b1035e 0x27e419086d112ce))) (q (q (w 0x13fc450884d1222 0x1fc09f87b48033 0x3b41dc85090096 0x6c459f81af0f9a) (w 0x25c497413f909a 0x172c2bb87d7126a 0x1a64365876306c2 0x36d41978671027e)) (q (w 0x213448883250656 0x1f5c27f82e3061a 0x37441b7836d0706 0x641b989270762) (w 0x1b1204bc8a10b66 0x17cc492413f876a 0xed610486708763 0x15541d6839f1b31)))) (q (q (q (w 0x1cea093c021024e 0x7021cfc8370be6 0x7d225ac5551a4a 0x7d62b38c3b091a) (w 0x18ba266ca951039 0x30ec59687670aae 0xa94246858d0ace 0x33ac20d80ed0226)) (q (w 0x29bc22f803705c6 0xfcc02182430116 0x155409383791966 0x12d401083a51012) (w 0xf1404d44d19aaa 0x30ec3b387170e46 0x51c6d7856703ea 0x33ac03682a50116))) (q (q (w 0x10cc1ef83ef0752 0x380c13b8073000e 0xe9440484d10e56 0x12d46aa8021188a) (w 0x223c0fa85ce878b 0x404675806d02e6 0x9dc03980070866 0xfcc1f78caf054a)) (q (w 0x355462284b507be 0x270c152417383ae 0x223c089856705c6 0x90c1d280370b1a) (w 0x29bc6578ceb0086 0x274404581731c06 0x49c1bc83c503ae 0x8422885b30aaa))))) (q (q (q (q (w 0x12d404a8d55096a 0x24e0498d0e812b 0x4040fa845718a5 0xdac5c541738ace) (w 0x134c54e813516e6 0x5cc06384fd09b6 0x75c44788bb05c6 0x22c060812706f2)) (q (w 0xbb42b38779047a 0x174451d83a9074a 0x16fc53d8ceb0bba 0x9dc15785810c1e) (w 0x311404981c300e6 0x842f984cd059a 0x12d42aa809518b2 0x292c32d41359aaa))) (q (q (w 0x2b0c171837306ba 0x4d440588091042 0x16fc53d806d028e 0x16043078a3b0ba2) (w 0xea404582af074a 0x24c622807304ee 0x133425a8021059a 0x155404a8c590be6)) (q (w 0x293c2c2406d9aaa 0x840368bc716da 0x2a0a036c555012a 0x3a4036858314da) (w 0x32bc13b82af0ef2 0x24c622812706f2 0x12d42f984cd059a 0x155404a8c590042)))) (q (q (q (w 0xd84404406d9aaa 0x116426383110356 0x19fc38089db03f2 0x51c3be87710d8e) (w 0xc9429686410836 0x38342738b6d0b8e 0x34642c786090276 0x161c15283df0066)) (q (w 0xe94689858d1066 0x70c3bc80e90086 0x9ac622812706f2 0x22c0498243055e) (w 0x1334166806d0752 0x316401084b50be6 0xce6aa8555012a 0x2cf42448325134d))) (q (q (w 0xbe209acabb0a52 0x123459689a705c6 0x3b4273813519d6 0x2c5628037054a) (w 0x163c2d0857f1a32 0x17142e0860f1582 0xea404580330ace 0x90c5018477055e)) (q (w 0x24c1d2806d0086 0x17cc01084cd059a 0x12d40e1809518b2 0x31142aa812706f2) (w 0x75c40440339aaa 0x75c45d4037911e 0x139c355406d9042 0x49e1668a3a812b)))))) (q (q (q (q (q (w 0x25401084cd00da 0x30ca04ac4b50be6 0x2d940878acb0c5a 0xe4c289410f847a) (w 0x32b209acc451982 0x3284074810f0be2 0xa92087cc4517f6 0x2be44958d1911ce)) (q (w 0x33ac38b85f1195a 0x6541ad86870da2 0x11422f80c107be 0x2e542e085c306d6) (w 0x70c38d865f0cc6 0x2fec65080990aaa 0xb8c155826b188a 0x22c1d283ad006e))) (q (q (w 0x294415241ab8752 0x5140768bb1064a 0x33ac5ca8045027a 0x186c259834d0c5a) (w 0x311465080e90386 0xea404582770356 0x31145fd83a5006e 0x43c15741ab875a)) (q (w 0x25c407481350356 0xeb416e8ca1188a 0x512087c4710132 0x32ba09ac34f17e6) (w 0x18ac20a41ab80e6 0xa52134cb4b04d2 0x2d7c5a242ed96c6 0x8f416382af08e2)))) (q (q (q (w 0x99451d423d8b42 0x17e462c42658da6 0x32b42aa855308e2 0xe621d6c5a10623) (w 0x8b41178211074a 0x84404a8cea8423 0x99404c809318b2 0x3a409a8d19054a)) (q (w 0xb1c622804508ee 0x15540e18ca10aa6 0x8f41884095875a 0x2562aa8553012a) (w 0x24c08981ab0181 0x25427e8dbb027a 0x3284022847701d2 0x15542a982c7188a))) (q (q (w 0x15542a987790386 0x25629c87128127 0x6ae1af89b7181d 0x2222108c27717dd) (w 0x1994614423d9ab2 0x37e45df8b4a84cb 0x167459b887c8623 0x5744b088a88733)) (q (w 0x2efc60b43a586e6 0x17cc47d43ad9bf2 0x3cc58943c591a6 0x249c2f988e087e7) (w 0x31f42fc8c868867 0xc1418844779b7a 0x2fc6de43ad875a 0xfca259c3c50a72))))) (q (q (q (q (w 0x1d2a199c2e30666 0xff217dc9f905f6 0x4c45e584b58772 0x215448a867d0e66) (w 0x218c31e44d18a72 0x2eb436f877b0782 0x14e455e88a489c7 0x145e1c985e48a27)) (q (w 0x1466456815d111d 0x250c04382750209 0x154a082c13112fe 0xc0a098c2c1057e) (w 0x2a4215fc1130086 0x1f42181c49b02d6 0x9043fd45278372 0xec446f42418ffe))) (q (q (w 0xa1e143874c8aaf 0x23a2c1c5091781 0x295a018c9630062 0x302290c521171e) (w 0x32b44814589889e 0xde01b88988b2f 0x33c42cdcdd50795 0xf2c66b85528b3f)) (q (w 0x16c66aa8d250386 0x10c6cc8dd519e1 0x16c66aa8d250b62 0x335c6aa8d250b3d) (w 0x1aa4676459f8386 0x50c12f8c490bde 0xf5c1ee8589057e 0x3a43bc82dd19c6)))) (q (q (q (w 0x36642d88113027a 0x70c69285531a0a 0xb72089cd550b3e 0x25c462c813d8be6) (w 0x154c08984fd0ef2 0x34946aa859f1b32 0x126c0b5852a8227 0x50c53d894e8287)) (q (w 0x97e6928d050226 0x341424d816b0a59 0x1b448542bf9a4a 0x304162802080db) (w 0x39c07483dd008e 0x1cc03d8065085a 0x44c0e182bf129e 0x34942a98d051b32))) (q (q (w 0x39c0ef407b84be 0x39e0398a830342 0x1ec0d0c1c319ad 0x77e03d8d250b36) (w 0x33c412fc84b0f29 0x355403d81df1a4a 0x77e26f808e80f7 0xafe3f381c91011)) (q (w 0xb164f785f31ae1 0x34946ea8cb51bde 0x1cea1ebc47f1aaa 0x6841e5442d8012) (w 0x6866928d5507ae 0xf6c2278d75093d 0xf6c53e848087af 0x33b2227c49f1656))))))) (q (q (q (q (q (q (w 0x1de409e452b8bee 0x31642a98d9909fa 0x28d22c4cd25027b 0x19fc3c187931852) (w 0x187430b87690f22 0xdcc26b848905c6 0x205436587928b37 0xb8c52d80330d82)) (q (w 0x166c076810b065e 0x1ec67c80371b32 0x34946aa806d0116 0x12042ee82688b37) (w 0x2a0a2cfc44d07ba 0x350a2d8c77901d2 0x2a0c0738063025e 0x15a42d884810d52))) (q (q (w 0x1cc6cc81c316da 0x42c4a785531a0a 0x16242cd8d190b3e 0x44c1fc807b1966) (w 0x366468285530812 0x18e6aa81a11a4a 0xf6c039ca4507ad 0x18c26b8bdd0902)) (q (w 0x36640e1859b1a32 0x102408983f91a0a 0x349403d8cb30b12 0x31642958d550342) (w 0x18e6aa8d250342 0x2fec0598b6316d9 0x34ca073cbc10b3e 0x15fc5c483af024e)))) (q (q (q (w 0x17dc67680e716da 0x102408983f918b2 0x34946cc8d050aa6 0x39e03d8d550342) (w 0x39c22685d90901 0x316465985f719da 0x10240318d251aaa 0x13341b440638342)) (q (w 0x132c3bc8d250be6 0x366403184fd157e 0x34940d08c590aa6 0x68409e40639aaa) (w 0x21ba073cd251aaa 0x17411a893d06d6 0x22c157844f17ba 0x3bc0ae847d059a))) (q (q (w 0x134c40a89070752 0x840198277011a 0x17e42fb859719da 0xdc6cc81c30be6) (w 0x18c62c807b19f2 0x3414089894f01ce 0x34946aa81a10aa6 0x125c03983dc811b)) (q (w 0x42c68484d5008e 0x70c03180e7011a 0x154c6828d9900f6 0x18e6928d550342) (w 0x1de403dc5f3116d 0x68462c80630aa6 0x33ea046cd551a4a 0xcc67a40e79a4a))))) (q (q (q (q (w 0x22bc073862501df 0x2346aa8d251b32 0x1332031c1a100c6 0x349404785970be2) (w 0x2342f88906811b 0x11c44aa808f0b2e 0x34946cc855308ca 0x1e52046c0631aaa)) (q (w 0x44e23783cb021a 0x35546928063011a 0x23604c802080c7 0x49e01083a90115) (w 0x4be62c85f90b2d 0x135c1ee80dd184d 0x37608580e10c4a 0x82085c5f3120d))) (q (q (w 0x17cc62c413d9982 0x9de16680208343 0x18f2031cd7300c5 0x355467643698776) (w 0x3540ce43bb8aaa 0x4920cec0e1188e 0x236a015c02b19c2 0x4ec07489710ef2)) (q (w 0xe74060819d0056 0xd2416a804500c6 0xeec1c683891726 0x30fc20e402b8386) (w 0xf74256852d11f2 0x221c03182a5081e 0xe0444f836b073a 0x24841dd83911246)))) (q (q (q (w 0x65403b8145026a 0xd24022802b0332 0x70c1c4838d1726 0xb6c3ae402b8776) (w 0x2e4c1a183c90592 0xac10381c300ea 0x70c0d240458776 0x2c42015c02b008a)) (q (w 0xac07489710ef2 0x1f540e88ae08057 0x2b82015c3bb0056 0xeec01587b303aa) (w 0xac1d0881a8057 0xf642af402b8776 0x6c18d40458a8e 0x40434b8185097e))) (q (q (w 0x126c1f887548183 0x49600384d709b6 0x4d6331836b0e95 0x256c39b861b0dc2) (w 0x4fc52d413b8abe 0xac09d41458056 0x256a0cacd25116a 0x65449181998c3a)) (q (w 0x11b464741958056 0x25d45d18e06833b 0x756599802083a3 0x81e261857b0d6d) (w 0x23f2164c18b0e7d 0x13d445742d581be 0xb8c22b8ade85b7 0x65c04d434399de)))))) (q (q (q (q (q (w 0x14e4246861d05d6 0x2044396879113b6 0x65e6c0855e8137 0x19e44ea809d0989) (w 0x254452409d929a 0x14e46744095912e 0x56c00b4349891a 0x1a84349832d159a)) (q (w 0x223c415889b0dc2 0x37c381871910ea 0x1b5c00b438181ea 0x6140ac86910cfa) (w 0xb8c52d8b130d8a 0x22b443f8897065a 0x3d41c0883d11ea 0x3d604a8898802f))) (q (q (w 0x2e5c20a85f31871 0x8ec07286b08703 0xb8c24688968713 0x23ca1c6c6150c26) (w 0xecc3cb439192a2 0x3121d0ca5b073b 0x394104822706de 0x1a844b981b301fe)) (q (w 0x5540ac87370dc2 0x1efc3cf87570abe 0xece43d88271106 0xeee44a81971125) (w 0x2741e4c7310b55 0x31c080819711be 0xf666c085aa87af 0xc8436b80c10615)))) (q (q (q (w 0xdcc171804117fa 0xfe644a80f48083 0x21fc413809b1af5 0x2e9204dc4e70b66) (w 0x27416a414d829a 0x275445582d593aa 0x244c1fe8ba48813 0x1394080848d02ba)) (q (w 0xd544f38b4709ce 0x26e04d888a881f 0x1b6c6dc82cb11fd 0x1c0c20488fd115a) (w 0x2ff21aac3550202 0x1b84363867f0742 0x102655e8a0e8743 0x163c320896510c9))) (q (q (w 0x12062f48884889f 0x2072256c10113c9 0x202c40f8db3037a 0x135608087028997) (w 0x13d648d85f51241 0x372408085f5110d 0x9d45e1452b9046 0x21fc54287e484eb)) (q (w 0x4040a645698176 0x53644587fd16e2 0x19ec2b484571b11 0x1d9c35087170e46) (w 0x53430e86130ed2 0x115c264457b891a 0x1d9c3508717097e 0x13543f245898ed2))))) (q (q (q (q (w 0x14fc2a18c7101c6 0x166c4b68c0e8b37 0x121c2b782330e7e 0x12340a6857b0882) (w 0x15ee0808588829b 0x42417d80bb0fc9 0x137c144410986e6 0x110450f8ba48b13)) (q (w 0x2e00581768b37 0x1fc447e832f00dd 0x9c3fd406f90fe 0x249c2f78922804f) (w 0x279c1d9888a82ef 0xece3e6887710ea 0x228c40f8ad30f6d 0x16c661181c48b3f))) (q (q (w 0xbea2e1c2090189 0x2a245b145c586e2 0xdcc4fc45d397b6 0x175e45c888b1252) (w 0x1f3a2f2caef163d 0x94c0e785e995de 0x2582129c8ad034e 0x2eb2302c9090e7a)) (q (w 0xb2c4ff86df0a26 0x227c01081291bd6 0x13cc27145138bee 0x28e42b0837b06fa) (w 0x144c452861d0a72 0x223c451887505f2 0x17f42bb88991056 0x4a43f18b5089c7)))) (q (q (q (w 0x345c44589611bd6 0x144e01084511212 0x174c61b81290fc9 0x17644b0853b157a) (w 0x1fcc28385168ba7 0xdc43e88b630f9a 0xbec199812902e6 0x176c6f585d31102)) (q (w 0x5ce0ae802108a2 0xee42448085067d 0x13cc21083fd09ae 0x3e407e87cd09be) (w 0x2c4c4f1819501da 0x2584171832f0a6a 0x341c424890f060e 0x5742fb845102e6))) (q (q (w 0x37ac5448a1282e7 0x21dc67a81290bb2 0x84228851302e6 0x5ce65984e302ba) (w 0xf04432824b0b61 0xdb426886df0d8a 0xcbc17d8b1306de 0x215448a888d05c6)) (q (w 0x10860ae89610a72 0x2204268c37305f5 0x10860ae84211216 0x22ec283c53912c1) (w 0x5cc3028421115e 0x15dc65984e302ba 0x11542298d4882e7 0x22c0808d770a4a)))))))) (q (q (q (q (q (q (w 0x3464246815d0752 0x5cc03182a5006e 0x2eda0b9c021034e 0x114e36b87a10d2e) (w 0x37ac0948abd16c5 0x1d145dc44e38bb6 0x2534351863d0c7e 0x1a6c16f82b3056e)) (q (w 0x20c5db8d951422 0x375c3e68dd50f42 0x17f457787c5163e 0x23ba16fc82b1136) (w 0x187416f87e718e2 0x21d417c84e3114a 0x15dc44788a3113e 0x5cc01085f708a2))) (q (q (w 0x138c44542df9966 0x160415745139a2e 0x288c51d843700ca 0x199428d8aa50526) (w 0x46c27180bb157a 0x1962ec85db1bd6 0xccc1678aef0fa9 0x144c032830714aa)) (q (w 0x19601085f708a2 0x25fc5b884550a45 0x1f6433e872315de 0x24a42eb82670da2) (w 0xa4e0ae88b91116 0x12443c786a10209 0x1f940a6810904f6 0xcbc05d8827111a)))) (q (q (q (w 0x4160ae85f70672 0x22343f280c91a61 0x121c17d83bd104e 0x179458940c982ba) (w 0x41406480bb05c6 0xa4c0ae85f70bfa 0x1f1c57787e88193 0x21dc45d83331a42)) (q (w 0x57403282930192 0x5cc2bb8cb305be 0x32623f81cc80cb 0x1960d3817300ca) (w 0x41644c83bb0f99 0x8d43f8840d0a2d 0x219403c80ed1832 0x1b5c0c2896714b6))) (q (q (w 0x4a46f582cb16c6 0x21fc19782e30bb6 0xc2c1ea8002829b 0x10142548785084e) (w 0x28e436c80fd05f6 0x35fc1b981bb15c6 0x53447f861d1b72 0x20f41d4887f065e)) (q (w 0x53647e889711ea 0x5340d3825319f1 0x8403288ad19ee 0x77c3e6406588a2) (w 0x21ec6dc88e0829b 0x5ce454889311be 0x2bca129c5950ed1 0xd5c1da427b82ba))))) (q (q (q (q (w 0x19e436b836104de 0x1a6434d86970d96 0x3f407c897f030e 0x145c5ab426f9626) (w 0x34742b68be70cc6 0xdac6f287cd01da 0xb8c17d89e31626 0x203c46f887b17ee)) (q (w 0x1940d388a91126 0x2c04577838a8527 0x1b6c16a8697112a 0x21d416581010dae) (w 0xabe3e6888f1146 0x54c28d8bfb0fc9 0xb8c44089e70136 0x1b9c39a82330d6e))) (q (q (w 0x16cc2fe85771bd6 0x11b40ff8021091a 0x1940ff87cd055e 0x1f1204dccb30526) (w 0x200c079846312aa 0x228c04783ef09be 0x225430642af90ea 0x11b43e681011132)) (q (w 0xbe415787cd091a 0x32cc149888f10ea 0x1f62167c09b0ada 0x2424578895501e6) (w 0x2a245b242d589be 0xa42d081290c12 0x15b4047892b1592 0xb8c08083aa85bf)))) (q (q (q (w 0x22e4445892112ee 0xce6246815d1212 0x139c171832f1bf9 0xdbc6c2435793ce) (w 0x82407280c512e6 0x1e7c39b807f0dc2 0x3fc13d84710b56 0x2204441882701f6)) (q (w 0x69c1ab84d50e06 0x139c26a40c582ba 0x31443b88af0413 0xb7c3e6846d0672) (w 0x32cc149809b059e 0xea417d887a8137 0x237c470802106e6 0x69c4548893101e))) (q (q (w 0x255421e874c8527 0x15841bd8dad066e 0xf3429c8787051a 0x23c23684df1132) (w 0x16cc451882b0bfa 0x225429c82ea851b 0xb3e3e6882b1132 0x1f146d685a716f5)) (q (w 0x26ec3f382cf021a 0x16cc14687cd091a 0x228c30e8577034e 0x1f9c57783f8851b) (w 0x375c08089bb0f8a 0x15b415787cd091a 0xbe4452828d0c3a 0xa4c44788a310ea)))))) (q (q (w 0xa3665980650136 0x25d4157c07d082d 0x1b4433e897f1286 0xb3e0ae888b0bae) (w 0x1f1a16fc2470fb5 0xccc16f84d1048e 0x278a123c08f0052 0x42444682e3065e)) (q (w 0x426246815d018a 0x42443b81d11175 0xb3c12381098f9a 0xa4c659828d02ba) (w 0x4dc0650136 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,63140865400595676616466453327700787228),(2,23575307942155871548686342),(3,14698537099),(4,1080987615492964407),(5,571996610354788217590283305126),(6,8855491097759551512599),(7,98967590600843),(8,981883686357368922),(9,14161666199),(11,4422040718792915361733747056828441),(12,39881261899388620699379814779800780831),(16,174),(18,1139543211574140983),(19,131957100085276),(20,14564114486),(21,128649974784033),(22,31905163512812197951481212663652155414),(24,1040449725315358862),(25,8671010151720326799393),(27,8265006138415519318049),(28,1139547609419415733),(29,37783396371375504784556064),(30,139104597442794),(32,4560672553060346798519302003057408087020535839),(34,1010265462141132823407740248096),(36,1058466322848497798),(38,30908242676918713102727459530913218592),(39,567608602161276519391595796357003050434577),(42,1414163272303001611),(43,1067469673812541582),(45,931007081019835672894481694776),(46,539798683504857145659517730962),(48,517287690242628605853346771535619414253600),(49,1761313),(50,614091105789558050095920439327),(51,968387731083411591),(53,76473708761182573218447534),(54,9298167925029865488417),(55,5030577378574623272927198748041247),(57,65894279538856774927098009),(60,11584848044704326213661),(61,131954280882240),(68,837756402579759239),(69,12214255649),(70,13892722831),(71,127008090284239),(72,131956093378672),(73,596758130411793599123986063393),(74,5111707018195979049429719476076566),(75,39881606779602410641065157351595835423),(77,5030634338628059546385781044281375),(78,127243907022870158676254742),(79,1342130966025822218),(82,136128068521894905138697534466619531771921),(83,927828394523099279),(86,581898015085780434982102319242),(87,131953609793590),(88,15101263905),(89,1121523315305160857),(90,1819510327235371014),(91,72543814282106352920887408),(93,123707273224246),(94,1139547061341741268),(95,138554572243023),(96,124824800856404757194203143),(98,22655962923353979981203214427497464819952881238047),(99,14362787926),(100,8892344059007881977887),(101,1121523315976560841),(102,2028471242300489109506482273075206),(103,111838108835818465202454612),(104,972895731106128019),(105,1080984320984899696),(107,1121523315238363340),(109,4868318102952712262531781740453910),(110,534855084113506856820693688465),(111,1540281106246066198),(113,14942407690241203429452),(114,1823976541990764550),(115,15436726336),(117,3579064702804748009489),(119,69823067006074602488594465),(120,269902967976462551764787347462),(122,5111721883151140551355171963404310),(129,3394610784962370650134),(130,5030592243528346361144522527997983),(131,69823436008529866393845783),(132,23021416408434101518583724975387700050810565296159),(133,131956428505167),(134,123708950945945),(135,626468691908121612424179359777),(136,5050916748228279694518374927654944),(137,1013423728498032673),(138,117570065252510226595323919),(139,1841990940500246534),(140,1121520016971997386),(141,139104865886413),(142,4422025862299828705672540457263126),(143,1121528813870309583),(144,131956832157786),(145,1121516168412782793),(146,70730241094255822408695914),(147,442401),(148,139104395567159),(149,1139539913442271447),(150,19647221536770239666298902),(151,8486511193485508591649),(152,8264938578374802260001),(154,96723400720616464904020000),(155,19647258430245742634549270),(157,626434233463510464436239786016),(158,58035080966592741019230241),(159,170980568399904),(160,1012721393541430119660534218762),(161,986406529451401363),(162,579387978498842455832133034006),(166,1040445325859037270),(169,29319808829438023770046493),(175,14942272559708702466054),(176,9187500967539676381337),(177,708171223306572491213976625178),(178,131956831862838),(180,123709554925721),(182,41210611604508806885528399841291878432),(183,132506251944089),(184,136905372737696),(185,6490995069909336106780441988153376),(186,1787984033285242952),(187,138554573144188),(188,623997044324473767417010045072),(189,8670956120623050604691),(190,37782510941170765541081120),(191,6369300603218489616740098515394584),(193,1805998431794724936),(194,3383607),(195,19647110820264355939172366),(197,1824012830304206920),(198,29318849468124207614500886),(200,16174686381),(202,70726625036956537153060919),(203,29319698144468332349489183),(204,4612231007314519719968),(205,139104396075069),(206,132506856464487),(208,8265069192108837838881),(212,1121523315976626377),(213,27808651550404043046469658),(219,9298240006267967594703),(220,123709487775768),(221,36574286156377732552253472),(222,36574175444400737622622240),(223,1139547060938899656),(224,123158188392481),(226,93702598165047054264844328),(227,1747451636638908488),(229,594258977182804472331392925718),(230,8892195421527541555231),(234,136904701427881),(236,131955221250102),(237,1008911880117485601),(238,1139547610627752038),(239,127008023109721),(240,8597223194668955943054),(241,136905372737569),(242,711652313672458273),(243,1008911879848984609),(245,8486430117694817927195),(246,299613227610234533879222730786),(247,75264524664630714949877933),(248,576945347090337350419834077318),(249,126456051654710),(250,68609897962403275251048470),(251,38219483530619879556163613757370875936),(252,93698613920545754631823398),(253,1121523315909517519),(255,9335137998015349579983),(258,1837523629186318408),(259,1182079706979027677883018401644690289404928026),(260,299610809315886948305078583327),(261,299607786041985620508739362830),(263,309504657079788835163043348512),(264,1062978719373975691),(269,91819019944070),(270,94018043199622),(271,2398324453952576544793),(272,124804368777350),(275,14905419600110310195234),(276,92918531571846),(277,95117554827398),(281,194620672491619),(285,1324114368224616454),(286,1080966177365033011),(287,37782326473739374294351901),(288,1135043461646614556),(290,62476170250782487533876831007606669346),(295,626470506329796615209455378464),(297,1670871199909281824),(299,1139539913509036205),(300,9335174030106943537182),(302,9150666051479267893455),(303,8301899611169642192929),(304,9187564043226314449110),(305,511825889608668848169087311724323287924790),(306,71334888480496226650529822),(307,4611978784842451247129),(308,41377110001513574599895724425747832977),(311,655982928687447190461191453792585667787646144423154368526),(312,13282160193960348811304),(314,252563344724350982228952563718),(315,16174686353),(316,1085496717980852429),(317,29319808829425377574379534),(318,1053944578930204810),(323,277331515939561726010708000802),(324,103371201177208931308200006),(327,15385107025064159043639),(330,1058470170803470504),(331,126456051884086),(333,129206173704365),(334,14942272545964605792262),(335,9298244509318241558704),(336,8744603462786566275220),(337,76473265746556739791331473),(338,14362001441),(340,94909347827396959904686130),(343,8523328109437031473167),(350,1666466558878638135),(351,6862900449927347257377),(354,72543150100214119161274401),(356,1598832848935682120),(357,792358098593123057195991621664),(359,2810231493508501399291854747192882445617987615),(360,8634085146075185004577),(362,41210611666414574373664352944838139930),(363,963853886832238615),(364,9335174030110903435433),(365,74961665822243225328615488),(366,1080969474289303585),(370,1693481561116835896),(371,116009685147786),(372,1121531011081502901),(373,17614339990117884059277381986131656736),(374,1058456975187476648),(376,1139539913509396685),(377,112443752373287389384835154),(379,114859759342597481028821024),(380,9150449853955188408377),(381,36572404390320531703070746),(382,4888632708068129704853648545235079),(383,15705358542),(384,144296340242927937743082286927612823584778),(385,8670956121173276205203),(387,128656686366774),(389,15089702383366206349318),(392,9187577559523090161840),(393,14351832620417824284678),(394,986406530055766216),(396,8782716688776668839248514517295126),(398,1044962121035858055),(399,76171514199764864320848078),(400,19647258443769187041280026),(401,37783101264017565484982304),(404,27506309415035393538449430),(409,36572183006858804033962009),(413,11806749441829015871520),(414,1013428126947156118),(415,27506087995559712257204238),(416,120410886234317),(417,14623272718881952226481212117575999510),(418,1008905284121591904),(420,309514329630169990502728065046),(421,711654509138894875),(422,1103511116020621519),(424,8080583733674698309770),(425,9187564043224904753297),(426,337600155745850039746225108643636888993823),(427,2765597333179099107433682157786456379919433754),(428,968390481808662663),(433,8633940996796946661425),(434,1040449725315375251),(435,1116992773347090489),(436,63145956778113885530151118148204986424),(444,1008911879848075288),(447,594269254159224484082466873392),(448,9187518993483057954984),(449,4868318102952712303064178386788377),(450,7896134288641394221145),(451,5030547671036954320631944035401760),(452,30829084315358019092299782),(454,111833681932502644967530551),(455,4612231001816558919705),(456,8265123232001669980187),(460,9298280541963484070064),(461,33853944816845430664527916),(462,777458384895080181466887807025),(463,1080977170065604742),(464,8782592875431218500006714691289110),(465,41875550185329618828039415127968317470),(466,34231515423619814515075923824446013471),(467,623996740063656299681330946118),(470,9187564043225575891120),(472,136355548954703),(473,22655773353407168261846965823097634912396112035871),(474,247603725516224686323537100806),(475,12618009843415447429145),(476,14351814606019314769930),(481,27505276271257128777539606),(482,131956026753114),(483,1139547610761756872),(484,1891578370459361312),(485,864778000075456545),(487,3579082717203257491473),(488,2676407966504769991306994939074283230269267994),(489,14942425704640249831496),(490,15053106169082507141192),(491,41210408815073879406922585271034970143),(492,299610809205206494857937551391),(496,3579060206902842753046),(498,963203790936997240536834424849),(499,981903480452669641),(502,2398324453952106733582),(505,16926990841650492131721241),(507,75262495293066586417733690),(509,2535548817784198423395765091368994),(510,14315123814493904920648),(512,1116992771535577142),(513,136905372737753),(515,15532626932808100134920),(516,76473450479709305011683358),(517,29622040279825436851494950),(518,1040449724912812182),(519,528159444072965385446566410640600466718751),(520,72543186917134474973069424),(521,963870386419859479),(522,9187564043223227007144),(524,8855301933380123099169),(526,309521583221999196218746953783),(527,103370795438872269179502607),(528,343041847931886109000600053488403272171551),(530,968387732895555719),(534,8855450541172038959159),(536,326709458124557071363288012248810514546719),(537,138554572914812),(540,8634062632476437233868),(544,981886983817388059),(548,129207784546474),(551,70424393500967193698295846),(553,794813725584844326228759666710),(558,3579082724898160951313),(563,8855477611153751400601),(571,9298194960924501876829),(572,3579060206902305873945),(573,15101231249),(576,126457663111222),(579,1135012671697158205),(581,11806479223652350337056),(585,12470404365078758055954),(590,32040223802813787805122575),(592,539798683504848137909903155339),(594,8523382168583599734931),(598,11437373171306787553311),(601,9298239996920775581789),(602,16617317571327355649384538369299767306),(606,39881586497192806989394732854588735519),(607,10551929453568162258958),(608,1540347076943732806),(609,26297162157928485549760538),(613,5030631850959625915637973905571870),(614,8855301933377975492641),(615,76171514199764863851086026),(616,37783396267789414484410394),(618,27506309415035393471152159),(622,8080642293667281977494),(634,136355147202680),(639,8855419042361449373723),(643,37782510941178460310331418),(645,1139547610023633080),(646,1139539913442271385),(647,203965917265952),(648,136904298930380),(652,8043645209524696244251),(653,819754099772031030),(656,37783396389404198421544986),(659,118207701319704),(661,8634112154476527411223),(664,5050916748228279694518374927663136),(665,213862125977699),(676,1085496717980950733),(680,1040450275608019079),(681,1008911880251637793),(683,136355549659256),(684,126035128903319903525101618),(685,12987052816778924843040),(689,126458871267424),(692,856722517306436613116132769823),(693,1884387),(694,1917155),(698,203424282624101),(701,112131079872064285260906527),(705,1139547609352282265),(708,103371201334848117103321158),(713,13651612981694099316791),(715,8486511185786645037089),(717,37222805907832086584262199461485469718),(719,41209840788751249626629652695998480398),(725,1585333595798167584),(726,76171514195260714266558664),(727,65590940738811861810855958),(731,57128423418805974448898184),(737,435581536260639390791113126366446757167110),(738,36572404385814731508916250),(741,503638508511075218679651362702857299361826),(746,626472924366164547869358022856),(747,777502516148304386026660913178),(749,9335137998015014060238),(753,1058458625931321514),(756,8892344073301466497048),(757,9298244509318241452204),(765,1044962122311000233),(768,8523364152535823220878),(769,86441553675610017862246425),(774,29319698144469982288011286),(776,63145347823020697107979014712485896223),(784,792729752825061391),(785,5050916750045727257143868581839048),(786,118211795427475),(791,1932094823784398922),(795,1878069771875745852),(797,16643981342),(801,9187564043225642967215),(808,849264650346164774728439889952),(809,136355146301553),(820,1441253589946597408),(824,14315123789751604543522),(827,15089887040847405711394),(828,3449143),(830,3514655),(831,3547451),(832,37782916774058281973399612),(835,129207314800794),(836,3481873),(838,1008911880117420065),(843,3383583),(847,1121530462063755417),(848,3547423),(850,14647165183078376472610),(851,14794739135668052885538),(852,15772262570),(855,3186983),(857,32040223802813787805122570),(859,262472910368757936162890727455),(860,277328793864097631546246447120),(861,224307486441571),(862,16174973135),(867,3547447),(869,3416379),(873,1139543212648243404),(880,3547457),(881,3187043),(882,12618009845614806229017),(883,1783487032204247118),(885,1765472633694765134),(888,37783396371375504717447200),(891,1819515829223211086),(892,3219811),(893,120906233110589793607778386),(894,14698496147),(895,67133518578305132504567109716080394274),(896,3383631),(897,27506309415035391927640086),(898,3481935),(900,3187027),(903,7932964726946336424000),(907,3514711),(909,139104596959389),(910,27506087995559712257204246),(913,3514715),(916,5132066196709777698117437411999896),(917,711649014735487006),(921,3514721),(924,1053968766440915078),(925,1080944184179867760),(929,4464634540575601393696),(932,1040450275608043655),(933,11806461178467179749408),(934,277331515939561726010775109666),(937,1116972981198831736),(938,1053922586415644778),(939,3579064710499651502097),(940,3579060201952221806617),(941,128656686399546),(942,16108044462),(943,131957100052504),(944,1040445326933483655),(945,3416435),(946,3449203),(951,240186967199484584104573526038),(954,3088737),(955,11806208973589243494429),(956,16174973073),(959,27808651527870649867649038),(960,623992510224929416717212721184),(962,3416445),(965,616564265231091863081573466134),(968,3383667),(969,94905288935630121780789279),(973,1950089428668399638),(980,4612122900030191558685),(991,7600878292668978028559),(992,9150512881256066441231),(998,14362820694),(1015,37781108803955435071840270),(1018,8670956121173276352647),(1025,571996609764109550677930729494),(1026,8080619762471717273746),(1031,8043708259925788049435),(1041,128658296782878),(1044,819735405792378934),(1046,837749804301860922),(1048,864771402066083904),(1049,1121528813870399654),(1052,6936791011218813042841),(1053,136904298823840),(1055,981864992377716826),(1057,1008886590141939808),(1059,1008919579853389968),(1061,15100747921),(1067,1135006073687965820),(1068,1693481561385541688),(1072,1139547611097399374),(1073,277330306866150144393750085666),(1074,1396148323836420134),(1075,1860019085455581222),(1076,8357145113593232685493246939848736),(1077,11806208973588706598929),(1078,981902930159517831),(1080,37782510927659966658904096),(1081,8783303496237146274366720655712288),(1098,9150593984536695742522),(1102,126457663143994),(1128,16108044518),(1137,36574175444400187866800160),(1138,9150404801458388541468),(1141,9298276025712023183453),(1143,37783396389389902958297117),(1173,1040455773166624934),(1174,11584893080700599877643),(1175,16108011726),(1176,1058466323519627468),(1178,16108011694),(1182,9150593972441799458873),(1185,10551947470165694996502),(1187,1058470171944542378),(1188,37782510941167465194053654),(1190,3449209),(1193,8080583695185146691626),(1194,119311441690777),(1196,13651113082135461191735),(1197,4464634536726706454560),(1199,8486484160886587252763),(1200,29319845736435318991872026),(1201,1040449725315334286),(1203,3383611),(1205,129207314825423),(1207,14564360395),(1208,14228775057),(1209,11806461178465904492561),(1210,86441553801713007995387935),(1212,8855301932278463569979),(1213,12617969311018801094687),(1214,16108011627),(1215,10551947470165694996494),(1216,86441775180659589822799886),(1218,139103993176252),(1219,7637848342013284106256),(1220,11437526296992653131814),(1221,11806479192865622130736),(1222,10551974489564368805902),(1224,309514328670813196232205615135),(1225,1139543211977171104),(1227,11806479192865622130720),(1228,123709756276890),(1230,1121523864993988761),(1231,1139543212648317130),(1232,19647258394216945615552526),(1236,9298240006267967209642),(1238,309520072249192106574746091552),(1239,129207314784410),(1240,707150362641645626),(1241,3383643),(1242,7600896314770914394139),(1243,2842939),(1244,2580767),(1245,37783211917454912755327005),(1246,1134987379708313724),(1247,594245071879327059109264850984),(1248,15101231311),(1249,262472910368780454161027579935),(1250,123708950970521),(1251,8855274911783164182555),(1252,11806208971389213605905),(1253,36574286156372784414244886),(1255,2629943),(1256,1499200),(1257,26297162157928486757777430),(1258,3449175),(1261,3383639),(1263,2547999),(1264,128658297323616),(1265,26296202859679909463449626),(1267,9150593984536427307062),(1270,113260301787166),(1271,131955221053470),(1272,113262583488576),(1273,131955221332032),(1275,18136064257745605194104854),(1276,1414163272303042586),(1277,3416411),(1278,26296202859679909463449614),(1279,837768498281513018),(1282,120410617774219),(1283,131957100101662),(1284,126457662914590),(1285,128656686170142),(1287,810742502202261534),(1288,19647110820264355939139598),(1289,864790096045736000),(1290,309514329630048393312789061646),(1291,262466865186225991416331452422),(1294,623997044324473749823011897524),(1296,1135030266030686301),(1298,138554573168812),(1300,35062206468091818094813210),(1302,3039553),(1303,176479401689138),(1304,131951596527640),(1305,1116998273120780461),(1306,1711436585998450748),(1307,37783211994006760236449824),(1308,37783211921949166198521888),(1309,1139543212648366256),(1310,3039543),(1311,968387732895285383),(1315,277331515939638287204440408098),(1318,1135043456143368222),(1321,1121528813870096557),(1323,1666400589724663858),(1324,8892141388779454971934),(1325,1396148323836420118),(1329,1085496717980590253),(1331,132505379922124),(1332,1414162722278686746),(1333,3579082699059637731350),(1334,129207784136843),(1335,1058466322848465038),(1336,72846488503903778604712080),(1337,792356587177400500631468638240),(1338,1139543212648317098),(1339,203426093613106),(1340,86749762019726339124682778),(1342,139104597450987),(1343,7084369466306188484638),(1347,16980082805),(1348,16980476085),(1349,134704537428114),(1351,1135043459364593742),(1352,1058466323049865370),(1353,139104932765884),(1356,61356343022191452939870230),(1357,129207314391179),(1359,123159598186640),(1362,7084401006900703273116),(1363,139104932954293),(1364,972895731240755350),(1365,9335174025161289031864),(1366,1135044010866049236),(1368,1035926881885814886),(1370,16175079636),(1372,139104932921525),(1374,139104396075189),(1376,1121528814205984944),(1378,968386083359498375),(1379,136905573990569),(1380,1044962122311327951),(1385,309504657042854804172140847118),(1386,15503794342),(1388,1121520016703504534),(1389,16980541613),(1390,1053962723422486732),(1391,16926990841650492131688462),(1394,8855450584058294812829),(1395,139104932790453),(1399,132506251927705),(1400,3579064684661128249366),(1401,3579064684661128249358),(1402,1139544862318485692),(1404,1121523315976298665),(1407,12765709902292852490266),(1408,9150422813659485626426),(1412,1139547611365736648),(1413,1139539913509298381),(1414,131957100593242),(1415,131955221004312),(1416,16108044494),(1417,16926990841650492131721238),(1418,120410886275274),(1419,9150296712870456139806),(1420,131955691208848),(1423,1013393482733314071),(1424,1121530463809020120),(1425,542278794823679445675146977338),(1426,118761685926023),(1427,129207314858189),(1430,3615971714397513334806),(1432,8486475169637500305608),(1434,75264635363109005894017224),(1436,123709622509775),(1439,10551929453568162258970),(1441,1121523315976634537),(1443,9150593986729276547159),(1444,1040455772629491847),(1445,1121530463808970968),(1446,14698496027),(1448,1116991675178483832),(1450,9335137998015349260457),(1452,6715326496793754263686),(1453,12765561280205473407007),(1454,75264118786712700272099528),(1456,792352958149339777467081490464),(1457,124806650757288),(1458,98967590600871),(1459,11437373169657520209951),(1460,138554908500148),(1462,1062978719844090062),(1467,132506990280809),(1468,9335174029561080512725),(1471,37783211921946417352228890),(1473,188574029594674),(1475,1558357077675171922),(1476,139104865845460),(1482,98967590625448),(1483,927840490828922958),(1484,103370795438902506085302294),(1485,11437373169657520111647),(1487,17833722122367609568706582),(1490,27808651527870649867649046),(1491,11806208974138932191257),(1492,94911671576630870917136428),(1495,26599578080275080573018134),(1497,131956428595296),(1498,131957100642400),(1499,10551893412126692392977),(1501,136901546647641),(1502,128656686120984),(1503,136903762043084),(1504,1139547609419391129),(1507,1058470171944280203),(1508,1540350382927732823),(1509,1585333595798052896),(1510,1324114368828596230),(1512,203424885522482),(1514,1121523315238314134),(1515,13873091020661667110968),(1516,5131749237812957813606754799583254),(1517,139104395567261),(1518,9298280541963484332243),(1519,1135044011470029001),(1520,981903480452710598),(1521,1040451375187288265),(1523,1085494518957662409),(1525,916177786918906049288787607570),(1526,9150449851753615007760),(1528,8560329705974532849870),(1529,136903761952921),(1530,86446276168209071780134943),(1531,9150512907648506642489),(1532,139103993151661),(1533,139103992914077),(1534,11806479192865622065184),(1535,1585335794821455904),(1536,129207314800787),(1537,16913473737),(1538,173179591688224),(1539,9335137998015349203089),(1540,1121530463808970936),(1541,209463475404832),(1544,1121530462734844057),(1545,1085496717511073962),(1546,136904768684089),(1547,1121528813870317752),(1548,8043744286519219970071),(1551,1666395640982552619),(1552,12987516739767077699616),(1554,8043618185727237677083),(1556,9298167939323516395550),(1557,7859033637662647066764),(1559,8080601732130087682126),(1565,13651032017342168522807),(1566,37783396389387154447810586),(1568,623979815102172692073891971220),(1569,6862873374452841963543),(1572,98967926169768),(1573,11585046203638290464813),(1574,10551974491763392094230),(1575,128658297012282),(1576,37781108803955435071840278),(1579,9298275989428407902297),(1580,8265069192108837552161),(1581,9298140900131283918875),(1582,986403781008220314),(1586,131954281111616),(1587,8265123232005697019962),(1590,8855446079355061403737),(1591,7896044216647773003834),(1594,1139545411000426656),(1597,138554170458236),(1598,138553901826172),(1599,1035907084434268175),(1600,128658296766492),(1601,128658297274458),(1602,8043600154838469697559),(1604,131957100380224),(1605,16174932169),(1608,131956831895610),(1609,131956832206944),(1610,129207314800723),(1611,9150666047630171045977),(1612,981871590654828571),(1613,1585320401054195729),(1614,136355549855864),(1615,9298240006262598221958),(1618,1080990364205138054),(1619,16108011703),(1622,8486367051903113371681),(1624,128658297061440),(1625,183),(1626,864778000343236641),(1627,65288783368158364753363089),(1628,76473708761182573218447543),(1629,7084401006901038776476),(1631,777474102996887604790609461278),(1633,1139544856949137563),(1634,7600923336368410181665),(1636,9298280541412050698384),(1637,19647221500728248306376718),(1638,139103322185943),(1641,7505368117057443985594019069214804),(1643,123709487841433),(1644,123709554942105),(1645,5050916748232006472816148891484312),(1647,1116998272919207993),(1650,12765561280206010277919),(1651,9297870661063897899023),(1654,8634085138376321482785),(1657,8892168412026620747834),(1658,128656686448704),(1659,128657491869786),(1660,8265123235304366096417),(1661,126457663193152),(1662,126458468614234),(1663,75264524651112766155096154),(1664,29319845736432572427624479),(1665,7600923336367873310753),(1666,1008911880251736097),(1667,128657894522976),(1669,1139543212648112304),(1673,1040455773166362759),(1675,136355147006072),(1676,9150593972440189042721),(1678,139104396075196),(1679,138554170261628),(1681,3579082717203257491488),(1682,193),(1684,96768433111182),(1687,75264192533143952200892568),(1690,1080992018707628235),(1691,10551803340134145040398),(1692,9187564045425672847533),(1694,136904298455193),(1695,1950076232918024206),(1696,1139539912234213546),(1699,126457662865432),(1701,26296313544650700127199261),(1702,26296313544650700127199258),(1703,1558295504688332826),(1704,16174686377),(1705,1121530463808970977),(1706,159),(1709,27506272395444807218233375),(1712,1414190210337841178),(1715,12885426230),(1716,123709554942109),(1717,76473450479733497422061766),(1720,7600923335263932129311),(1721,187),(1723,104878779373510317423648799),(1726,9335174030111171772494),(1727,37781330205429911982964758),(1729,139103993348269),(1731,1058470171138973835),(1733,1139543212648259791),(1734,14698078355),(1736,1058466322848489614),(1737,8486367044206531452959),(1738,2398324455051618361358),(1740,1008911880251703329),(1741,136904298438801),(1742,1860034480363323414),(1744,9039958558841371214028),(1745,120410953392282),(1747,16175079629),(1749,27808651550403491478626326),(1753,9150449851754554531870),(1754,9150666030035837517881),(1755,1932061834408574990),(1756,96718677800160054364004384),(1759,136354878570616),(1760,27506272463000450896314394),(1761,131956831944768),(1762,138553901154417),(1763,138554573111420),(1765,1121523865665241272),(1769,97024931028144268918579222),(1772,126458937983006),(1773,131956831666206),(1774,37783211994004011390222378),(1775,9335156015162772258989),(1776,131957100331066),(1777,11806208971939439173661),(1778,7600923335263932358715),(1779,8043645190834743615543),(1781,9335137998015349252265),(1782,131957100298294),(1784,9150296712869919252510),(1786,131955221282874),(1788,1121528813870227632),(1789,16174932173),(1790,4543710409148386094868209466605594),(1791,1139547061341741273),(1792,36573400654127493898756127),(1797,12765556774406822780959),(1798,7859263322892843270280),(1799,9335151485171711508636),(1800,1058466322848080019),(1801,932350686586437665),(1802,113260167569436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7462208487026d 0x2d1c27785e900dd 0x234c0ff83550f9a 0x23f4456889700ca) (w 0x1be04d8cb310fe 0x2b2426f8235089d 0x23ca0ffc08f1256 0x1ccc23688fd0b56)) (q (w 0x7fc3e68b670d8a 0x194469806f0ada 0xb8c45688fd065e 0x26c44b8cb310fe) (w 0xec0ef8c1880df 0x1bc47f83731afe 0xcbc44b806511a6 0x22b447e8cb310fe))) (q (q (w 0x2bbc6b8406f8136 0x26e0d38cc518b2 0x69c0efc4710399 0x19603780650136) (w 0x61c27982b7137d 0x172037c0830eae 0x2f8c06e849f0962 0x18c202ec1fd09ae)) (q (w 0x1dc33381a50612 0x1744aa84fd0bbe 0x14dc03787b503fa 0x3b43e689610a6a) (w 0xdac4bc836f06da 0x12f406d89e30fae 0x36d411e838305f6 0xec40ae81a71112)))) (q (q (q (w 0xec421085f300ca 0x12d2037c0650aee 0xaec0c383cf00fe 0x13cc076805d0f4e) (w 0xdac6f287cd09be 0x238c0de8b130f96 0x2fdc171833305f6 0x235c41a88df10f6)) (q (w 0x5740d3806f11ba 0x1760328cb31bea 0x174037c10b11a9 0x17603283c500ca) (w 0x135c2428b1900e5 0x1434100884b17c6 0x25e449380ed0f9a 0x12f406d89e30fae))) (q (q (w 0x8f41c182fb09a2 0x37d40ae88891b6a 0x17cc032805d1966 0x335a039c0650762) (w 0x37943e587cd0402 0xb8c17d833313c6 0x1cc46f887b17ee 0x1946598df502ba)) (q (w 0x17603283c500ba 0x1ce26f808f1129 0x1f3203bc07d15e5 0x37626f84e7011e) (w 0x61c37382b70d49 0x26403e85b30f6a 0x10c425e836f06da 0x24946da82fb0042))))) (q (q (q (q (w 0x2284426891109fe 0x114403285771112 0x2262085ccb300ba 0x1cc45182f9037a) (w 0x25fc08a8942848f 0x19c42e587690d42 0xabc0c3411585c6 0x45419589e31626)) (q (w 0xaec190836f06da 0x456171815d0aee 0x135435b8533081d 0xb8c48487cd091a) (w 0xb54047428d9116 0x4543db8465051a 0x214444582cf0c9e 0x17bc22885771226))) (q (q (w 0x32cc085824702ba 0x285c6a7428d80ba 0x1fc07d85371366 0x1c0c175872d0102) (w 0x1f344f385ab04f6 0x2fb44138029011e 0x11442bb832f127a 0x6f2149c24702ba)) (q (w 0x1eb4471814d829a 0x326c44042af8f3e 0x258c3e683570202 0x1a5c399894301da) (w 0x61c36b86df00fa 0xa4c15782bb0782 0xa4e123815d034e 0x25c43f280e9196d)))) (q (q (q (w 0x1234381815301da 0xa401887cd13ce 0xc941978367127a 0xa40768b9e82a7) (w 0x2202157c08f12c6 0x1f341ab84d5037a 0xa4c04c8153055e 0x84123815d051a)) (q (w 0x1740d3810b0bde 0xcbc0a641539966 0x23ec479887f11c6 0x174032815311fa) (w 0x17bc08a414d9966 0x222c45188511226 0x91e58f8b1282a7 0x54c3db884b19be))) (q (q (w 0xb3c0ae82e30c9e 0x23a0a9c8a31116 0x13ac13a428d9672 0x56c0ab84c90046) (w 0x2cfc0808b9b12f6 0x276c14687cd091a 0xf0436b8697030a 0x20ac22885770576)) (q (w 0x8c23787a08047 0x42c0a9887505f2 0x8e02e8cb3029a 0x353c2a080fb142d) (w 0x1a5c4d9804f1286 0x20403f86d70db2 0x1f341b88ccb10d6 0x2ec15d828d0fca)))))) (q (q (q (q (q (w 0x11441978bed104e 0x54e2f7815d02a6 0xa428182e3048d 0x150450b4247811e) (w 0x3ec4d9804f1a9e 0x20403f86d70db2 0xdc46658de3026e 0x2ec3cf87e50576)) (q (w 0x1f346a6815d104e 0x11442f78153048e 0x42c011846f02ba 0x8e0a68cb300ba) (w 0xa340c28c1914b5 0x23ec15d83c10dae 0x11bc3d540fb90fe 0x23f443f832f01f6))) (q (q (w 0x32cc0a68023112e 0xb72011c06500ba 0x1760118065034e 0x17401181a70341) (w 0x33144258d0281f7 0x17407d81a70be6 0x2645cc405d8046 0x1b14010841b0e2e)) (q (w 0x4046bb8a5b0a4a 0x1234659808b127a 0x346467c85530722 0x75c15281a7006e) (w 0x26602e802300c6 0xf2a07dc46f0831 0x69c089410b938a 0x8e04c805d0046)))) (q (q (q (w 0x23c01884df00ed 0x1f1c10487cd0063 0x22bc4e888770666 0x27c44478519115a) (w 0x1a6431c828e80bb 0x1f3426a897513c6 0x274443b82e3051a 0x146445689f100ba)) (q (w 0x8c4e8405d911e 0x17bc08788b480ef 0x154c457853900da 0x264237810a8133) (w 0x1dc0458e010042 0x70c03182a513e2 0x223c45c88b700ba 0x1940d38023115a))) (q (q (w 0x17605084108047 0x1de2032c5470ab9 0x1de0fe80751856 0xf5204ccda31711) (w 0x1ebc0d78bcb0616 0x1a5c399855d0f32 0x1b5c36f80870106 0x2861b98bfd1342)) (q (w 0x195c32c848b148d 0x1a6434b87850dae 0x9455e89fe8217 0x106c591414d9bd6) (w 0x1ccc1ef855d08b2 0x1b7c2a884db0e02 0x28441e080ed0dae 0x15743ba863c82a7))))) (q (q (q (q (w 0x13cc1bd83fb10c6 0xf4c3a341a192b6 0x6ec51c824784e2 0x54c15982b70342) (w 0x256c08284df09e6 0x8c2bb88a50c3a 0x21d4451882b1136 0x2264449808305f2)) (q (w 0x54c0a6802082a7 0x17f401188750f42 0x2af45a8414d9966 0x16ac04c87cc82a7) (w 0xc5a04cc1b1028e 0xb8c19782fb035a 0x3f407241a18f7e 0x1ccc0d0809884e3))) (q (q (w 0x1b5c36f8697030a 0x54c2ec819b077e 0x26455e83448133 0x5346598deb0586) (w 0x46c2ec8a710562 0x32cc0d383af0046 0x1a1414280708133 0xee41ad80ab00ca)) (q (w 0x5644b386890e66 0x268436b86dd0dbe 0x332c1b98bfd0b3e 0x1edc3e0892905c6) (w 0x1c60d388511116 0x81405584450ab9 0x13c418586890e66 0x3f436e86df09e6)))) (q (q (q (w 0x61c50883c101d6 0x215448a87b9065e 0x1cfc66940ab911a 0x62c111870b0282) (w 0x15cc1cd8183040a 0x1945e581590a8a 0x1ccc0d88a350cae 0x1b7c34b87910f0a)) (q (w 0x18745fe86d70db2 0x282055c0ab06e6 0x1efc67384d1035a 0x1c60d380710156) (w 0x154050c15504e1 0x35fc1b986f712ce 0x238436b82e309a2 0x237c0b9887b17ee))) (q (q (w 0x14742bb8071106a 0xee41f240558046 0xc9c36886710cfa 0x1c615b82b3073a) (w 0x27e04f80e50d69 0x35fc4c880ab81fa 0x167c0ac815500e2 0x1f0449482e30566)) (q (w 0x244c428888b0f6e 0x28f40e240eb834e 0x26f20a0c6b10dfe 0x137c2a884d70936) (w 0x39402581590eae 0x3b407c80fd0282 0xadc4fe8adf0f9a 0x1ee4171832f0566))))))) (q (q (q (q (q (q (w 0x15dc4468855122a 0x126c54d88288097 0xea0a9c55109ae 0x54c1d989e7066a) (w 0x2edc69b80ed0fca 0x1e7c15982b70216 0x16cc01188270052 0x5341b98cb30bfa)) (q (w 0xf4c0a0419b8c3a 0x95420282150502 0x264401d8a390ae2 0x66c171832f0376) (w 0x15dc02583730c3a 0x17f402a80eb0046 0x16cc659814d0132 0x13440d68d7e8097))) (q (q (w 0x12c3df8ce7065e 0x17f402a80eb034e 0x16cc659814d0132 0x1bdc0ac80a08097) (w 0x2fdc47084d11afe 0x3ac025883510f6 0x17f42d9857700aa 0x12e04c814d1966)) (q (w 0x12a420287850005 0x28e40dd80558db2 0xb8c6dc87ef0076 0x24f404183730c3a) (w 0x23543d6890b1102 0x26402589011212 0x32cc011851d029a 0x33cc5aa89fe8097)))) (q (q (q (w 0x334a041c025157a 0x62c0e3873f0e12 0x18fc0328bcb09e2 0x12ec3c8894d0e66) (w 0x41436b86db0dbe 0x8c28e85770782 0x228c30e88991136 0x14b424a87788133)) (q (w 0x95412340a1828e 0xec51c81bb09e6 0xf542ae40eb8c3a 0x6c40428117029b) (w 0x3e407e8bcb0142 0x25344e5869b0e62 0x1ae412a824b0c7a 0x20ac44d80a90bfa))) (q (q (w 0x3ac452837d06f6 0x229430e8099020a 0x21d417c88990106 0x15dc44d88931146) (w 0x32cc2fe80230b66 0x37ac5a840998096 0x222c01280210143 0x22044f38742820b)) (q (w 0x163c12b857f09a6 0xb346f58a3b0a36 0x51c08282fb0042 0x186c257836b0a5a) (w 0xf7453e8abd0cca 0x46c2ec8dff08fa 0x21c1f18458820b 0x8cc39f80e507a6))))) (q (q (q (q (w 0x14bc244841b0c32 0x15740cdc5b30a5a 0x55438087910e66 0x1b5c36f814702b2) (w 0xdcc1718bfd0642 0xa2c0cd865a8343 0x1ae438287650f06 0xc9c36786cd12ce)) (q (w 0xb8c2d98251073a 0x5540ac814706e6 0x35fc14080aa8337 0x5640aa819b1322) (w 0x2ae0d082e30b66 0x1c342a2823317d5 0x3e408b855d0e82 0x6bc59f8085010e))) (q (q (w 0x19f439987650362 0x2ac2eb86d10d9a 0x214448985b30a3a 0x237c44582e31252) (w 0x1cfc3858cd28157 0x98c1e9818309ce 0x28d40328bcb0a8a 0x1e443c2894d0e66)) (q (w 0x1b5c36c86db0dbe 0x532032c61d1106 0x156a0a6c0870616 0x54c3e689e704c6) (w 0x1f940a681b301da 0x25341af8bcb0296 0x1e24350867f0e66 0xa0432b878f0f1a)))) (q (q (q (w 0x265c12886b90516 0x1874032848b17fa 0x209c014888d06e6 0x16cc28e85771106) (w 0x2a6c056852e80cb 0x61c3108a68815b 0x1ffc20680ad028e 0x1e411a80ed0f9a)) (q (w 0x259c4c48a5b16ce 0xb8c1e086d7030a 0x20e442b414d865e 0x91462b81fd00ee) (w 0x61439987711796 0x92412588650d8a 0xdac1b7836d0d72 0xcbc05485fd0aee))) (q (q (w 0x1ffc0a3891510aa 0x3940a040778296 0xd6c00f824b0502 0x6144b3898914b6) (w 0x55403b874b0dae 0xb8c2d9857702b2 0x1de48a8855065e 0x6c45348085013d)) (q (w 0x1b14360867d0d96 0x3f435c824b10ca 0x2c4c1b7836d01f2 0x24540a6807705f6) (w 0x2a42fe85b310aa 0xcbc1718021059a 0x21608b83d480ef 0x85407e84f30ae2)))))) (q (q (q (q (q (w 0x6ec51c815902aa 0x13444c88d7f0076 0x1dc04fc3730c3a 0x2ac03282e3065e) (w 0x12c0548099020a 0x15dc01185fd1966 0x13cc2a380cc80cb 0x28e40ac80fd14ae)) (q (w 0x13446bf87910076 0x238436b82e306e6 0x5cc43d8bf7151e 0x2ac03288d7106a) (w 0x41405485fd0aee 0x8c659804b0132 0x28e40a5805480cb 0x13446dc803b0376))) (q (q (w 0x220449e83730c3a 0x19448089091216 0x32cc0258099020a 0x37d4025c0230a3a) (w 0x137c172858a80ab 0x3b43e6855107ea 0x25341218a5b16ce 0x1b6c39d8021030a)) (q (w 0xdfc1e08a9b0dae 0x2622032c091034e 0x18643b486c7179a 0x3943a086b10466) (w 0x122439d80150616 0x5544e3852d1536 0x16cc0d3814702b2 0x2b1200ac091109a)))) (q (q (q (w 0x2a6c39d83f5130a 0xdac4bc87d70f9a 0x5417d833313c6 0x8f44448db500ca) (w 0x15dc1d880230122 0x1540258cb30be6 0x103461780ac80ef 0x8d407687ed0aa2)) (q (w 0x259c4328a5b00f2 0x33a03cc2e3030a 0x7143608763150e 0x1b8c35787090466) (w 0xae41b5836d0ce2 0x1b5c1e0874b056a 0x1f3426f84f100f2 0x2fdc17188e3037a))) (q (q (w 0x237c01083a910f6 0x1dc46e88d7106a 0x8c2d9851d0aee 0x3aa03bc0550096) (w 0x36d449381a106e6 0xec442689111112 0x8c2bb8cb30be6 0x1e603b80550096)) (q (w 0xe1c36c85ff0c6d 0xdcc01083a902e6 0x1e446e8a8f11c2 0x1bc02a804b00ee) (w 0x1d84024404b8096 0x1de0808d7e80ab 0x15401040799216 0x27204cc42f00ab))))) (q (q (q (q (w 0x1d84010409d8202 0x8c04c804a8153 0x304c1ac88308097 0x254c3f4826b1536) (w 0x2f445d861d0f52 0x8c37e8529092a 0x223c43b82e31172 0x14bc0a38af08157)) (q (w 0x2b63e684e70202 0x274443b82db0156 0x22bc45c8023034e 0x126c41840ab8096) (w 0x255438782fd09ae 0x1f3427383d8819f 0x274443b82db019e 0x69c055842b086a))) (q (q (w 0x22a445788b90046 0x12c454807b0096 0x33e02589d08157 0x2b434381470061) (w 0x69c067887705b6 0x10bc02588af1172 0x602018c0230156 0x28146c68b5915de)) (q (w 0x12542968b2509ae 0x12e55a83db09f2 0x2860128abd0141 0x31443ec8aef0ff9) (w 0x84050892904ce 0x228c445810105c6 0x3346ce40a18f9a 0x115c36b84eb0a9a)))) (q (q (q (w 0xec51c8149010e 0x1f9c105874b026e 0x404415889b090e 0x2fd201dc8a50c3a) (w 0x1f1404e838f0d36 0x229401d8aef1602 0xb2c04184528077 0x21d417c81010076)) (q (w 0x12c05087cd1126 0x8c01881a71966 0x28cc06a81f08077 0xe5c40280890c1e) (w 0x14b40c78aa5041a 0x199425784b708fe 0x37fc05e8a7d157a 0x1ffa041c9930bb2))) (q (q (w 0x1de3f288e500ee 0x332c15982b70215 0x11fc3df879f0362 0xbec413888d0c3a) (w 0x17f424380770296 0x238422b83a680ef 0xb5c1718d7f13fa 0x1dc57780bb19be)) (q (w 0x1f34050803b0106 0x8c01885b30096 0x2b5201dccb3034e 0x2aa40df843505ce) (w 0x4ac6d1852f0a5a 0x21e01d8df480ef 0x2bc17d85f312f1 0x80419981b88113)))))))) (q (q (q (q (q (q (q (w 0x379417d40a18176 0x51c050808910f6 0x1de09580770aca 0x121c0a582fb015d) (w 0x35fc05f40898482 0x135c24d8c9e8143 0x2c7c19e850307ea 0x2a6c19780a101da)) (q (w 0x8c01880890176 0x6ec2ff86568113 0x238436c83730f0a 0x237443d8173151e) (w 0xc404380770112 0x32cc01d85570046 0x17cc00a806480ef 0x2bc19782e313c6))) (q (q (w 0x155c03b87cd1bea 0x8c659803b0aee 0x80c15d87a6802b 0x51c36b89990782) (w 0x296c4f187ed030a 0x2fdc08082e31a96 0x37d400a88dd10f6 0x32cc01d80770f9a)) (q (w 0x330a00ac0230062 0x27042978351069a 0xee003842f0aca 0x5601180990029) (w 0x8c018804b00f5 0x1fa2025c015034e 0x13bc1a1406598a2 0x40445c87c719be)))) (q (q (q (w 0x19445d407790ee 0xb8c0d3808315de 0x1dc03d888f10ee 0x21dc02587cd0202) (w 0x223c018802313a2 0x20c2018c0151152 0x10bc00386fd0152 0x5601180150062)) (q (w 0x2af45ed8deb0689 0x50422180e28063 0xd6c32b863f0502 0x18744c58255146a) (w 0xc4036805b06e6 0x1b2c3c286d70ee2 0x1b040c289070042 0x24f41718b670be6))) (q (q (w 0x15dc62c8cb30116 0x346401b82a50b66 0x240442080631a0a 0xc600a81a703ae) (w 0x2c5400980431c19 0x4e217896b0092 0x18c0e180230062 0x69c00a85531b32)) (q (w 0x10e0d380c88063 0x10c68185f30831 0x12e0188015034e 0xc402181cf1461) (w 0x12c4258cc5002a 0x2640188015034e 0x301c50940318046 0x16da025cabd17b6))))) (q (q (q (q (w 0x31040cf80d9008e 0x5ac070852d02f6 0x18c0e1804b01de 0x32d445785531b32) (w 0x8c00a8031034e 0x4c01888a900f6 0x366403181c30046 0x4e0d380150aa6)) (q (w 0x54018804313e5 0x4e01180990026 0x2f9c08d831515b9 0x139c1eb40158ada) (w 0x212404240318f9a 0x27c68f4047921e 0xb8c1978031002a 0x341c3ad8cb3060e))) (q (q (w 0x4c0118b111a2e 0x33d400981a705a2 0xcbc0ff40318026 0x14b2025c08f0052) (w 0x344c10d849b06ca 0x1af202dc0071256 0x1960b5852d0932 0x15b40328b490ea5)) (q (w 0x2d42564077800e 0x5640c280c101ca 0xb8c1df83210dae 0x11439b855c80f7) (w 0x63403b87fc8107 0xb8c02d87cd0202 0x228c484888b0042 0x4c0188cb30ada)))) (q (q (q (w 0x310c401405b8046 0x1de04783ef12aa 0x1b6c3be8bd70e95 0x1f34080809d0632) (w 0x46c012827d00ee 0x9603980070ada 0x8401281991149 0x2264039887505f2)) (q (w 0x8c00980311966 0x2d24414402580b6 0x15b41b887e500ca 0x170c0024073800e) (w 0x34dc1af80ff00a2 0x1b84350867f189a 0x1f940a585ab0e6e 0x114441480c300ca))) (q (q (w 0xcbc4138883000e 0xcbc01080731692 0x9402587cd127a 0x15b4018805b1966) (w 0x51203bc0230026 0x241444384e70202 0x1b7c39985aa810b 0x1f3403983bd010f)) (q (w 0xf22039c56d0096 0x139c0398089813a 0x1ce2b6804b0f9a 0x14b436b8a8b0269) (w 0x1fcc0a3818500ca 0xb8c6a58dfd16ce 0x27602581a71102 0x1dc04e80730041)))))) (q (q (q (q (q (w 0x32cc012804b0f9a 0x15b4018805b0046 0x22444640738026 0x2202044c4e70de2) (w 0x1cc03b808900f2 0x16c012804b0f9a 0x4c0188cb30ada 0x24842f78924804b)) (q (w 0x17bc069873a8097 0x2d24025832f010a 0x9746f0875d0f9a 0x15b465980251bda) (w 0x8c01880070026 0x154c2388030804b 0x75c5d98025034e 0x4c0d3802519da))) (q (q (w 0x12943878cde804b 0x21dc45c800703fe 0x139c0a58af080b7 0x1943f440738202) (w 0x20c402d87cd00e6 0x274443b80211692 0x8c01880070ada 0x22bc00988b9111e)) (q (w 0x11c42a9405b804a 0xc601881a700b6 0x319202dc49918b9 0x4c01288b50062) (w 0x264c63a803c804b 0x26d422b802c8063 0xcbc17d820b0202 0x345c3ad830705c6)))) (q (q (q (w 0x1224257866306d6 0x5456e84390f9a 0x4c01181a70236 0x15643fc402d9966) (w 0xbec30e86d90296 0xc1c68f82e30e96 0xb42438d170eb6 0xef2016ccb30026)) (q (w 0x3684331403d9ba6 0x347a00ac11b002a 0xdac00a875b1afe 0x2bbc66f8b1f007a) (w 0x94011802d0176 0x4c5888cb30026 0x540098cf4802b 0xb6012846d002b))) (q (q (w 0x29ca01ec0131bc2 0x17bc10186d706c6 0x296c2168027030a 0x1d741978b491a96) (w 0xf46f681010096 0xc4016825d0f9a 0x8c00a80070ada 0x12e01280131966)) (q (w 0xb465980131bd9 0x36d4197865280cb 0x1cc6bf817680e7 0x1f340328101007a) (w 0x32cc2b6802d04ba 0x56009804b002a 0x4c45a802d18c9 0x1dc41b44015802a))))) (q (q (q (q (w 0x18741b987850dae 0x296c0bb86c1030a 0x2c4407d86531bc2 0xa9408081a700e6) (w 0x10c659808b00c6 0x9400a81c30062 0x10c64480230026 0x5600a80250026)) (q (w 0x8e086846f0795 0x54012c56b1971 0x5417f80150902 0xb1c1278dbe805b) (w 0x1ac53a8abd172a 0xb409480150ad6 0x148a016c01505fe 0xc644b844118ce))) (q (q (w 0x21d401ec2a7049d 0x1ac53a88a3004a 0x35aa021c0150ad6 0x10bc1f383dd08b6) (w 0x15ac13c86d3133e 0x12c06287cc8097 0x267c217888b10fe 0x1362012c0250ad6)) (q (w 0x1494076848908b6 0x1b4433e8723035e 0x5746e083610f9a 0x1b4c20d8a7504d6) (w 0xb8c2b5899f04f2 0x12c01e88fc8097 0x267c2178043004a 0x542b5806b14ea)))) (q (q (q (w 0x546274025805a 0x5427a403d804a 0x19614b88868087 0x1ce01280151966) (w 0x19dc03f82b7030d 0x13cc1fe82050772 0x34043d98537032a 0x118c1ee84a308e2)) (q (w 0xb8c1978b1308d2 0x243c17d836f06da 0x127203bc15d1092 0x259c4c48361046e) (w 0x3a40d14079830a 0xf7402f8069013b 0x17e64584630876 0x25cc2cc84070db5))) (q (q (w 0xff433884f3007e 0x34044c3807f0772 0x1f422f847107be 0x2434422826f00be) (w 0x82403b85f50fa6 0xb8c1978b130666 0x32041b7836d06d6 0x320c0ae82fb06e2)) (q (w 0x1b2c4968300807f 0x25fc0c38699056e 0x19c202fc15d05c6 0x14c36b83b912e6) (w 0x11c43d9805f00f2 0xb8c4878849122e 0xbec1b7836d065e 0x1b5c4b9405f82ba))))))) (q (q (q (q (q (q (w 0x9bc4b38671000a 0x243442283610772 0x17c2fa85bd0846 0xdbc07e80f9007e) (w 0x57417d8b1306da 0x54021832f1906 0xb8c012802d08a2 0x544f0803d00e6)) (q (w 0x368c35e403f804a 0x2554092405f828e 0xccc58987d501da 0xb8c04287cd00be) (w 0xd82034c065065e 0x1ce3658763183e 0x18fc31e84f310c5 0x1cc36c87730782))) (q (q (w 0xdb41b786630c36 0xcbc17182fb06d6 0x2f62039c5f5108a 0x1f34244810109ce) (w 0x1cc0a3805f0a5a 0xea4032832f00d2 0x46c2fe80150042 0x9401e803f0086)) (q (w 0x5401289e1005a 0x9400a8c90804b 0x329424b83dc805b 0x24bc03383e709ae) (w 0x1f5c4aa803d926a 0x24bc58589351b0e 0x2c4c07683330ad6 0xb8c090815d065e)))) (q (q (q (w 0x6f426f803c807f 0x2c4c3e680ed007e 0x594171832f0412 0x57449a8d870752) (w 0x15ac4978b0b0242 0x540168c9d1926 0xaec1e7402d804a 0x1f3464b84c0807b)) (q (w 0x29bc51f852907be 0x1c069805d0e76 0x19fc154403f885e 0x12201fc03f0e32) (w 0x238c021c7cd0fea 0xea40b282e3007e 0x15ac64e8c91126a 0xb4649892f085e))) (q (q (w 0x1f32016c025002a 0xb4468403f967e 0x5ca012c015004a 0xcbc37083a903e6) (w 0x8451a8a390f1e 0x31f41b98dbf0c3a 0xcbc075402d913a 0x243442288850342)) (q (w 0x262202fc3730bf2 0x1b5c1718579030a 0x5cc46c887b070e 0xb423b8cb300be) (w 0x36fc2b1861d06e6 0x9400a889d18fa 0xc4c338402d8bfa 0x1e14308879280bf))))) (q (q (q (q (w 0x1b5c36c89671366 0x30142eb406986e6 0x23f4475815d0752 0x2d341af40739146) (w 0x21636b896700ef 0x14bc3fa8147007d 0xe74368867d0092 0x265c5fe83a91116)) (q (w 0x10bc2e7826b010a 0x24a41b9802100e6 0x542b589131146 0x2ddc31e403f8b66) (w 0x17442ae8731129a 0xac460585390caa 0xea417c8d230a72 0x126010861d0a72))) (q (q (w 0x1c18187f51059 0x194464a84c480e7 0x1f3444a810102da 0x1f9a04fc2f910ea) (w 0x1fd40398b2311de 0x10bc1d48875013e 0x18740108049112e 0x94016803f114a)) (q (w 0x11a431283dc8093 0x109410e409f84f2 0x27e6c385cf013e 0x2624534824b0939) (w 0x1a84363867f12fe 0xbec1b7836d05c6 0x2d6c20d809e8143 0x842d980a10e4a)))) (q (q (q (w 0xf0403c86d6813f 0x1ee203cc32f030e 0x62c11382b708e2 0x14d40f6864109e6) (w 0x28404f877d0a6e 0xdb41b787db00f2 0xb8c19782fb0666 0x841d48109111a)) (q (w 0x247462d891510aa 0x16cc00a856b11fe 0x124012802d007e 0x122c19b86b280f3) (w 0x28e444180510502 0x26b42688b7f00d2 0x18740ae8539142a 0x15e4433409f86e6))) (q (q (w 0xcbc6dc81bb0dae 0xdcc30e88f710fe 0x5403c8cb3013e 0x94016803f0b66) (w 0x51c17d40798092 0x126c1818a91090e 0x2243e687f5043a 0x1da044c007065e)) (q (w 0xdcc32b878f0cfe 0x9ac044888d0802 0x171c2e785d10752 0x12403c8021085e) (w 0x9400a856b007e 0xea4440403f805a 0x24241c884d10093 0x8444c80251216)))))) (q (q (q (q (q (w 0xea449e4077807e 0x173c1358085132e 0xdcc0108077085e 0xb401f88991216) (w 0xb601280150ad6 0x48201fc015194d 0x5464e803f013e 0xfc0db892e807f)) (q (w 0x542b58c911b8e 0xfe01685b3004a 0xdcc01081bb0091 0x241c485861d0b22) (w 0xfc44c89091206 0xb60128015005a 0x9600a802518f6 0xfe00a802d09e9))) (q (q (w 0x101407e8559008d 0x28e436c815902aa 0x13440dd86f11afe 0x194171832f1b72) (w 0xdcc01f861d1966 0x540168c4f004a 0x9600a802d13c2 0x54012846d1b7d)) (q (w 0xfe00a8c9d005b 0x11e3fb8aef0fa5 0x12bc5b6818f0a59 0x2af405e846d072e) (w 0x1b4c2b28d1d14fa 0x1764035811b14c6 0x12601280150ad6 0x54024846d18f9)))) (q (q (q (w 0x11b417f4049804a 0x124012801500ef 0x1fdc28681688093 0xee498803a80f3) (w 0xea43eb83831111 0x24d46488979021a 0x23442b58b0b0076 0x592042c1a7125e)) (q (w 0x5741998089994e 0x1e43e9409f9922 0x32441b880850be2 0xbec044407991a2) (w 0x4840ae809f00f2 0x15ac0d38b0b0076 0x371c4688c91125e 0xfc01280150092))) (q (q (w 0x1262e88a36807f 0x9400a846d1139 0x2166598cde80f3 0x6246b0815d0005) (w 0x11fc202820d0736 0x259c3c2894d0c7a 0x12a42b984430aca 0x137c36b86d90db6)) (q (w 0x1bc44cb8a39146e 0x17f42aa81a7010a 0xe1b9861d0b66 0x11b40fb8215050d) (w 0x1e1432b86590886 0x18742fe8bfd0db2 0x21619b833506e6 0x14414088d70d65))))) (q (q (q (q (w 0x7ac0d8835f18fe 0x226350867f034e 0x1d3410b82190c29 0x195c32c84430516) (w 0x11fc04487690f1e 0x17f40d3808508da 0x1e41b9861d0b66 0xcd400a8025007e)) (q (w 0x58a042c02d066e 0x358410b82e103da 0x7ac1ae863d08fe 0x11b434b8967129a) (w 0x12a436b86db0886 0x1bc44cb8a39146e 0xdcc0018aef010a 0x69c016861d00f2))) (q (q (w 0xe01f8025002a 0x1da016c5030f99 0xe01280150006 0x327419783a902c9) (w 0x52c2a74079926a 0x5d46b0872702ba 0x18f42ff84050736 0x15cc2218967129a)) (q (w 0x28dc25486d70db6 0x1e437889971472 0x1874648837312fa 0x155401f8003193a) (w 0x21da001c015004a 0x10bc456804b0752 0x33ec658899f00d6 0x22ec44780150ad6)))) (q (q (q (w 0x106c22f40258006 0xc0128dc2807f 0x1a1c28c4025802a 0x546588cfb028e) (w 0x144078404b8006 0xd8457f865501fa 0x1c8c3c181af0362 0x1d9c3c886a10cfe)) (q (w 0x1aca028c5390ed2 0xd8457f80590662 0x1b1c33f89b310ca 0xddc1ba87370e5a) (w 0x157429c82e3187a 0x124402886150afa 0xea443b82e30a42 0x223c458882f0a72))) (q (q (w 0x842fc85f50c3a 0xb8c4a940519166 0x173c13583a910ee 0x12c02888ad085e) (w 0x9430e888f0ad6 0x846588cfb1172 0x22ba012c0150006 0x370c67d802508da)) (q (w 0x82001c0150006 0x118401d402580ce 0x13c397855c8077 0x1e7c3f283710a76) (w 0x324c23885628097 0x75c00a81a70aa6 0x17e4023404f8006 0x73c0e4892f0136))))))))) (q (q (q (q (q (q (q (q (w 0x1442378d9280a3 0x69c23781cc80b3 0x14402c85f101f6 0xc00a81a7009e) (w 0x370c0ef8cfa809f 0x69c00a8003009e 0x1ee462d87568007 0x1de2027c90b11c2)) (q (w 0x1462ec865f0c4e 0x16619582b90781 0x14bc5ee842b177d 0x2da426b40678a5a) (w 0x1ae6fc8311177e 0x2cc203ccbdf07b9 0x2f7a042c49509f6 0x179c28d40898a0a))) (q (q (w 0x190c69783471582 0x167401482d9182e 0x186c0248ac08137 0x2d2c3218373064a) (w 0x126014888d182e 0x1e2a04fc61b0d3d 0x134c07682350912 0x168c1f58bd50b16)) (q (w 0x192c0c98cba8143 0x368c24a84b90bc2 0xf741e386271526 0x2efc17881a90157) (w 0x281411040ad85e2 0x125426b8b251b1a 0x2ab42d183dc815f 0x17bc42440af815e)))) (q (q (q (w 0x9341098388816b 0x2fe6cd87a0817b 0x296c0aa80bd0635 0x25fc3e240bd85c6) (w 0x258c284807d190a 0x40407987cd011e 0x13ec30040c181da 0x1ccc64d40c5811e)) (q (w 0x56405e80050d8a 0xb24119400582aa 0x321469f40c987fe 0x2bcc2af815d0e6e) (w 0x33e28589c0819b 0x37ec4988bdd12d5 0x35636384ac81a7 0x1aca06cc543047d))) (q (q (w 0x93417a82830b76 0x27e41b08e0b00a6 0x19fc4fd81b514b6 0x1c442b786a10d8e) (w 0x16bc06f8b2d0e32 0x18c152810109be 0x14e0ae808b05c6 0x2412045c10d0fe1)) (q (w 0x129c249402b8056 0x10a070c6190c2a 0xd84368867d167e 0x15ac17185cf04d6) (w 0x4040164043885e 0x2ffc452402d963e 0x126c06840e3912e 0x12245e88a6c81a3))))) (q (q (q (q (w 0x1cac21a85290a5e 0x363426b40e981a2 0x48c06240eb8936 0x3c65a4873a81df) (w 0x23fa074c74901d1 0xd4207cc7db0dca 0x8207dc42f000e 0x90c01040ff84e6)) (q (w 0x4261558020820b 0x82085c2ad0041 0xb0401040a38146 0x46e1538020822f) (w 0x82095ca590041 0x2f1c010413594c6 0x50618c8020826f 0x820a2caf90041))) (q (q (w 0x361c01041499a26 0x5362fd80208297 0x820a9c7f50041 0x2d2401041558c86) (w 0x5a61a9802082c7 0x820b6c2110041 0x43c01041318262 0x24e0498020821f)) (q (w 0x820b9cdeb0041 0x10c010405d80ba 0x3c607880208087 0x8204dc09b0041) (w 0x1cc01040498092 0x1ce03182a48043 0x192a0baca4d12b1 0x2a0c0c5a31612)))) (q (q (q (w 0x23c063400b96c6 0x27da0c3c4df09d2 0xc6ed4189846a 0x57c113418b9a4a) (w 0xbbc11c823706de 0x4ac432835b06c2 0x1b5c127818512ce 0x11c440985530596)) (q (w 0x202c40b88011b16 0x17241358a0905c6 0x206440f88090ad6 0xc3469280031b66) (w 0x3772095c18b0bb2 0x173c2e3826b0ba2 0x1074039415f885e 0xdcc4098c291472))) (q (q (w 0x57c504418b9042 0xb8c2b58a4d0316 0x202c404882106e6 0x207c1868db30256) (w 0x370a095cd250006 0x3554095415f9a4a 0x355469280031bb2 0x1fb457787ca8257)) (q (w 0x364408585ce831f 0x2de41ee8123085e 0x64e2b58b0b177e 0x10e2178b4d0085) (w 0x257c47b8a79035d 0x64c06381010086 0x36a0cac30d0256 0x6542f88043012e)))))) (q (q (q (q (q (w 0x64c0638c910202 0x376c186812b125e 0x17c416e404382be 0x349402181958b2e) (w 0x355440540439aaa 0x66e6aa88088333 0x2cfc00d821300bd 0x29e202fc4bf095a)) (q (w 0x376c090897502ba 0x24bc64880430076 0x64c6aa830d018e 0xf2a01dc12b125e) (w 0x2c428a851108ea 0x349401d8d550163 0x1a1a01dc0430256 0x1e4c4fc8121028e))) (q (q (w 0xdcc4cb86d712ce 0x370c171803b123a 0x10e6ed892f1a4a 0x264400c826b128d) (w 0x10c2f8892706e6 0xb8c2b5803b0b66 0x34946e18c931922 0xc82021cddb125e)) (q (w 0x257c29c81938646 0x370c1b985f10242 0x6dc04b8dc51a4a 0x370c4978ddb0086) (w 0x15ac01d8d251926 0x652021cd551922 0x10e6aa80431a4a 0x1b2c2f887931239)))) (q (q (q (w 0x6bc5898699012e 0x4840ae82e30076 0x2cd425785ac8243 0xb4063812315b2) (w 0x376c09080ed0202 0x15ac01d830d036e 0x32440af812b0086 0x2fa016cd55125e)) (q (w 0xee40482bf03a6 0x10c05fcd250225 0x2c9c41d402d805a 0x24ba021c0630386) (w 0x223a016cd55005a 0x35f201dcd250076 0x3ea090c4511616 0xfc456240218042))) (q (q (w 0x57e312882d0247 0xbdc1be80810769 0x1e145d389c9131a 0x56c0ab86e10d42) (w 0x157453587370e5e 0x57c3e280f30a72 0x52c1ee84710f42 0x226444d882b04f2)) (q (w 0x20244528d25111e 0x4ac0908021112e 0x15ac0908089005a 0xfa010c12b005a) (w 0x132428f807d07be 0x1a844ed89b30366 0x188a01fc7370e5a 0x10bc49885c717be))))) (q (q (q (q (w 0x15720adc56b0242 0x225c29c848d007e 0x84063810102b6 0x2264452880908c6) (w 0xb42b58121061a 0x384426b40218256 0x54c24a85cf043a 0x26f201fc007085e)) (q (w 0xfca0a9c6250246 0x316c3ed815f865a 0x349445d882102a6 0x20c4387802482a7) (w 0x1cac29c8d00832b 0x20fc42185cf0836 0x18940ca8123043a 0x1f1c07989488247))) (q (q (w 0x21a20cac8af115a 0x1f3c4b385390dae 0x65413387d102fe 0x259c625417f85c6) (w 0xcb40be41958736 0x202c40a88130f7a 0xf7401f812302fe 0x54c5df81210112)) (q (w 0x2245df83dd007e 0x8417181211a4a 0x52c095802d08c6 0x123410341238ad6) (w 0x208448e88ff18b6 0xd24456415385c6 0x26e43c9417d915e 0x1744340417f92ea)))) (q (q (q (w 0x69e2e785c90836 0x5f6405810102f9 0x192c326862b19fd 0x2fcc03c87cf17e6) (w 0x35fc192817f0f9e 0x1e6171810104ce 0x1ccc36b878300c1 0x69a030c6d112ce)) (q (w 0x1841ad81a984d6 0x20546148813091a 0x5f41b9813500f2 0x48c063815b02a6) (w 0x16cc1868d2508c6 0xb42b5812108a2 0x8601082e30256 0x1f1463780f701e9))) (q (q (w 0x3d644c830d018e 0x1c6419680f70f35 0x8207cc0f90fb6 0x11c40e040219aaa) (w 0x349401680210243 0x22b40808daa8043 0x11b401041239016 0x18a457a4021805a)) (q (w 0x3544624815386d6 0xf1c1358d0b06b6 0x6b62a485d914ea 0x2efc5ef808507b9) (w 0xf1c08d8d0a8363 0x6d62a485d914ea 0xf742d4862b172d 0x2fcc3258bdf0c9a))))))) (q (q (q (q (q (q (w 0x18ac55841bb8f96 0x2f7c32683dd0b52 0x17e40cb84df0c96 0x4046bf83250376) (w 0x6c463e80c704ce 0x158c67d8a09036a 0x840958d25113a 0x15ac2a4830d026a)) (q (w 0x84692812f005a 0x31f40308792826b 0x158c5048cfd08ee 0x4ac44e82e301ce) (w 0xb42b581350bb6 0x84692812f0042 0x31240a983be80c3 0x342c36b82b11aa2))) (q (q (w 0x29d40d683c712ce 0x35fa073c5490bb2 0x18207bc32d01ee 0x273c5b340619aaa) (w 0x8467d412f877a 0x39c2ed41359a4a 0x12bc5908b6c81cf 0x2245ae8ab5010a)) (q (w 0x15ac17180e70a02 0x11c2fc818e810b 0x54e0808c50808f 0x351c023816f1412) (w 0x31f404280c701ee 0x4d444e82e301ce 0x84016812b061a 0x1840f1856b00c2)))) (q (q (q (w 0x264010c12b005a 0x205427384ca805b 0x11e0638d55103e 0x137c6aa84cb1029) (w 0x4c0234061811e 0x184692830d0042 0x34940108013061a 0x18600989ee808f)) (q (w 0x11c6aa8d250042 0xa346928060808f 0x1860238d550042 0x4346f8841317b1) (w 0x36e2042c81f018e 0x2144108175145a 0x31c04c8813091a 0x1f72042c81f061a))) (q (q (w 0x21407d8c990b8a 0x29fc404880b13de 0x34940108013103e 0x35541868061008e) (w 0x207c526818a808f 0xcc600810f00c3 0x11c2a9881513de 0x2024186881f14fe)) (q (w 0x349401080131016 0x384c01189ee810b 0x84009808513de 0x8e6aa80471a4a) (w 0x5cc68e8393141d 0x1e4407440478252 0x1bc436b84df162e 0x11c41080611b72))))) (q (q (q (q (w 0x202c186881f14fe 0xb2a023c81505c6 0x139c3788821010e 0x304c6d183dc810b) (w 0xd6c11a826b081a 0x32640c289671312 0xbec36b80ed028e 0x1f741b88777025a)) (q (w 0x29fc04280c7008e 0xb8c405830d103e 0x4a42044047902a 0x5ac23e817a810b) (w 0x24c019808500c2 0x11c03185531a0a 0xc3440f8a7f102a 0x5cc20440339016))) (q (q (w 0x110c0ca40478252 0x28e436b84a909ee 0x36e41b986f1146e 0x1ef40238821149a) (w 0x207c2fe85b315de 0x8945d4404785c6 0x39435886b5038a 0x6144b38989003e)) (q (w 0xbec36b8151029e 0x1f741b88777025a 0x207c2bb85b3008e 0x79200fc2e31002) (w 0x2bbc12f404788fe 0x202c019801f008e 0xc3440f8a7f1012 0x8c69280210026)))) (q (q (q (w 0x33346b440139aaa 0x352c38d87e8803f 0x8418680ad018e 0x4c3148d25111e) (w 0x3cc2c187c68047 0x14644f18b13018e 0xb8c009830d0046 0x1f1a011cd25111e)) (q (w 0x2fcc49880c7002e 0x17cc4548b0b01ae 0x8c192803909be 0x34940a28d831426) (w 0x8e0108013061a 0xce692802d13e1 0x1f1c284808f13e1 0x278c58980c701e6))) (q (q (w 0x8418680330a32 0x349444782e30026 0x189c2bf8be080c3 0x216284869f133a) (w 0x22a439681871841 0x1f1c30185f30d2e 0x22b445b830d010a 0x164c2bd86b6810f)) (q (w 0x22b404380c7091a 0x159c03083250066 0x202c45b82e30046 0x4c01085b3111e) (w 0xbb2011c30d1a4a 0x2f02019c381085e 0x74002406197e6 0xb8c5d7815f1b2a)))))) (q (q (q (q (q (w 0x1dbc6fa88350f96 0x2b9c002c4df1262 0x15dc080803300c2 0xbc46c181450046) (w 0x4c01080ad018e 0x2b9a00ec30d1a4a 0x7450789ef1262 0x846c1814505e2)) (q (w 0x2c2c06b401d8026 0xb8c0af8b0e810f 0xf146fa858302ba 0x8400980870702) (w 0x27fc6ad80108127 0xf1426a8df481cb 0x1845e08b0b09be 0x5c3e240e78026))) (q (q (w 0x5e0638d2518de 0x20f402cc0590b95 0x5743b186d711ea 0x278c360818506de) (w 0x5c1718a5b025e 0x36c07282ef01ce 0xc3404980c70202 0x193c31a85770b66)) (q (w 0x360c0108013028a 0x104c274832881cb 0x21c03080c70f7a 0x283c40989ef1616) (w 0x8c00e80e51012 0x4c0108d83028a 0x1dbc3e5401d861a 0xe403084df1262)))) (q (q (q (w 0x8400981010066 0x283c03087bc810f 0x2b417880c7010e 0x4c0108d83028a) (w 0x2a62072c30d1a4a 0x27fc00882ed091a 0x379c26a80168023 0x4401c80e709be)) (q (w 0x349404980c70202 0x840098145061a 0x27b2008c3251b06 0x283c3de80611616) (w 0xcb40728011103a 0x5146c1801d064a 0x4601180130042 0x34945df80a10155))) (q (q (w 0x75200ec0210026 0x2fe41108b6307ea 0x5b454483510286 0x8400e85df0856) (w 0x37d2049c5670026 0x10bc3b48647057a 0xf1c2e681410b46 0x2fcc01985e101fe)) (q (w 0x286010801300c2 0x40401085770009 0xf1a002c30d018e 0x34bc01985a30bc2) (w 0x159c050800515ce 0x24c0638101164e 0x4c01080230022 0x2eba019c30d1a4a))))) (q (q (q (q (w 0xfa46fa80b7070a 0x14563862707ba 0x7541ef8aab069e 0x40459380330b4a) (w 0x8c0088093018e 0x1618680130042 0x137c5f981970f95 0x17342d1842f0c9a)) (q (w 0xce2f080ff078e 0x21c2d28aab03a9 0x14192832d0066 0x31c01180130042) (w 0x440498b27061a 0x1404c89ee800b 0x2efc57340058042 0x21e2ef8a888067))) (q (q (w 0x28600980338066 0x2f8c1ee862715b5 0x186c51740ab977e 0x37d456d8b6105c6) (w 0x17340558d410896 0x8400985e101fe 0x142405940b78ace 0x574171815f161e)) (q (w 0x7541f783c51bea 0x2c3a072c0130042 0x3504192832d010a 0x2d8c07f80ab016e) (w 0x8400980a101ca 0x2a4c2df8056810b 0xdac407807d0cc2 0x4c09789e313fa)))) (q (q (q (w 0x123438d859a80af 0x28631480c7112e 0x40406d85f300ad 0x135438d87f080af) (w 0x15c192803909be 0x18a405082e3031a 0x1404280c70202 0xc3400980230022)) (q (w 0xc65fd80308073 0xc41718a7700ad 0x159c0a087250ed2 0x173420d80c70202) (w 0x4404280ff0bc2 0x15e1868023000a 0xbcc06f84ab0c25 0x1c7c3b589d50eca))) (q (q (w 0x225c01886a7091a 0x9fc327882b1136 0x2fcc0c0864c8063 0x35045fd87ec8143) (w 0x379c246871c816f 0xb8c0c680b70142 0xc9c04b85f30062 0x106c02b83250656)) (q (w 0x18d42f080ff0b9a 0x21406381010ace 0x840118011000a 0xc61868d250026) (w 0x123405984df0c19 0x840098897002e 0x5e18680c70202 0xdbc1b687630b95)))))))) (q (q (q (w 0x4bc36088f5107a 0x5c1718a5b03ea 0x193c31a85770b66 0xc3404280c70202) (w 0x4c0ea83df0492 0xb8c5c140578042 0x186c26f80170512 0x15c19286490c9a)) (q (w 0x2d8c2d281d507be 0x21406380390062 0x8c18680130042 0x5e00280110ace) (w 0xc60ea83ef13dd 0x3fc0558d4113dd 0xc6019803116c6 0xe4c03085df0cc1))) (q (q (w 0x2f2405940338c52 0x2e1c2e6403983aa 0x178407f839504ca 0x1ef4019803916c6) (w 0x1c5c3918cbf076e 0x12343b487670cfe 0xb8c01880c70b26 0x1400b88091026)) (w 0x4c01080230022 0x5861a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,136352328269855),(2,5132043911975386481251490667618336),(3,14698537099),(4,1080987615492964407),(5,69823362217048873356296358),(6,8855491097759551512599),(7,98967590600843),(9,136355213951031),(10,1117019714067316767),(12,39881261899388620699379814779800780831),(14,626468692350947068930308194359),(15,1139534415212568733),(16,129208052826167),(18,118211392749703),(19,131957100085276),(20,14564114486),(21,128657893703713),(22,1058466322848366647),(25,9335174026809012625561),(27,8265006138415519318049),(28,103372345096023934717616215),(29,9187491960888700125217),(30,4169401060404111015953),(31,71032730817087860811407567),(32,4560672553060346798519302003057408087020535839),(33,1121525514932805665),(34,1010265462141132823407740248096),(35,8892344040315781914657),(36,5111783787106088913445938946031648),(37,2029580173191499471215297859644351871931645978),(38,30908242676918713102727459530913218592),(39,5111721883151878862502224338812959),(40,1139547611097555089),(41,8006706633153865588767),(42,1058472920723611850),(44,2268332864237751693356125733634222272375928733654317285408),(45,8080633284818222923923),(46,1080977719821459568),(47,421997656911269385202728738255616122028063),(48,1139547608614084761),(49,1761313),(50,128658296979510),(51,623997044324491785664011624602),(52,794795287732159825144460042271),(53,623997044324473762466791555222),(54,9298167925029865488417),(55,131956429406304),(56,1182075619270065670947624350678892814490804234),(57,704545),(59,132506856505569),(60,23021427558807365336996423349032979079412423327775),(61,1137456434189944823225816590599489236303601682),(65,1069703517363240082515700670496),(67,139103993176245),(68,1135044011470020809),(69,8302016731697786863644),(70,13892722831),(71,127008090284239),(72,131956093378672),(73,626468692646112994555484946487),(74,5111707018195979049429719476076566),(76,129208120205519),(77,76473745654668519332560950),(78,7859159738452213440652),(79,1121514517064523893),(80,9335174024611533095065),(81,13892837519),(82,136128068521894905138697534466619531771921),(83,927828394523099279),(84,127007486197895),(85,76473745609625377776959661),(86,5132066194896352052690998905012410),(87,623997043955520868795530535116),(88,1121520015159574561),(89,1121523315305160857),(90,15704399907),(93,123707273224246),(94,6287799534733717169790049029537798),(95,123708950954017),(96,389324404664698830578083149166215768039447),(98,9187518998432672448654),(99,14362787926),(100,262474119626695511361494548551),(101,1121523315976560841),(102,4422015949713124240895977302777870),(103,1139547610023583928),(104,986407080079597715),(105,76171514199767063679688911),(106,15975272213439337250847),(107,1121523315238363340),(108,4612095891077415190557),(110,8523328109439380889689),(112,111838108754749273594544146),(113,106394770266987496846344224),(115,2821370977737024668879601102626630073449709599),(117,120411020517523),(119,9187519000082476818574),(120,72544072590567129333448816),(122,5111721883152174010411797308694560),(123,37782141889192402234900505),(124,5111707007921105747417748923146290),(125,8670956116773820416156),(127,15772000427),(129,3394610784962370650134),(130,15503515783),(131,69823436008529866393845783),(132,1400999),(133,1400975),(134,123708950945945),(136,5050916748228279694518374927654944),(137,1013423728498032673),(138,11601353052495474909727657925400703652515201069403055453364241),(139,11879686289),(140,1121520016971997386),(141,1450155),(142,4422025862299828705672540457263126),(143,1121528813870309583),(144,1085490669391708193),(145,4422040710327114205981832915640352),(146,70730241094255822408695914),(147,442401),(148,139104395567159),(151,215421214094086426220741001247),(152,1008903634921177121),(155,129207784661131),(157,626434233463510464436239786016),(158,58035080966592741019230241),(159,170980568399904),(162,136904701657257),(164,127008761372807),(165,129207784562827),(166,127558852821161),(169,309511306134885213076501815325),(170,1121528813870317745),(173,75264524660126565097136332),(175,19647073935783407774810137),(176,9187500967539676381337),(177,127008761307271),(178,131956831862838),(180,1121528813870227601),(182,129758144454795),(184,136905372737696),(185,1139543212648358057),(187,138554573144188),(188,623997044324473767417010045072),(190,37222805922687972772997688385595695136),(191,2535526531840143661293822783258655),(193,1805998431794724936),(194,3383607),(196,50474866843942231130456086),(198,29318849468124207614500886),(200,16174686381),(201,20771479586612698466441779156892254234),(203,29319698144468332349489183),(204,12885426206),(205,12482723870),(206,132506856464487),(208,175867882701250632583145497904822477880245462524755999),(211,581900129045392941349270601788),(212,581900127385037355377347756075),(213,27808651550404043046469658),(219,9298240006267967594703),(220,123709487775768),(224,123158188392481),(229,594258977182804472331392925718),(232,41875103907943641952497364479131246614),(234,136904701427881),(236,131955221250102),(237,1008911880117485601),(238,1139547610627752038),(240,8597223194668955943054),(243,1008911879848984609),(247,75264524664630714949877933),(250,68609897962403275251048470),(252,93698613920545754631823398),(253,1121523315909517519),(263,309504657079788835163043348512),(269,91819019944070),(270,94018043199622),(271,2398324453952576544793),(272,124804368777350),(275,14905419600110310195234),(276,92918531571846),(277,95117554827398),(281,194620672491619),(285,1324114368224616454),(297,1670871199909281824),(300,9335174030106943537182),(304,9187564043226314449110),(307,4611978784842451247129),(308,41377110001513574599895724425747832977),(314,252563344724350982228952563718),(315,16174686353),(317,29319808829425377574379534),(326,127008694264015),(330,1058470170803470504),(333,129206173704365),(334,14942272545964605792262),(335,9298244509318241558704),(336,8744603462786566275220),(337,76473265746556739791331473),(354,72543150100214119161274401),(366,1080969474289303585),(372,1121531011081502901),(376,1139539913509396685),(383,15705358542),(393,14351832620417824284678),(398,1044962121035858055),(399,76171514199764864320848078),(400,19647258443769187041280026),(401,37783101264017565484982304),(413,11806749441829015871520),(415,27506087995559712257204238),(416,120410886234317),(418,1008905284121591904),(421,711654509138894875),(444,1008911879848075288),(448,9187518993483057954984),(454,111833681932502644967530551),(456,8265123232001669980187),(460,9298280541963484070064),(462,777458384895080181466887807025),(463,1080977170065604742),(464,8782592875431218500006714691289110),(465,41875550185329618828039415127968317470),(466,34231515423619814515075923824446013471),(470,9187564043225575891120),(476,14351814606019314769930),(481,27505276271257128777539606),(482,131956026753114),(488,2676407966504769991306994939074283230269267994),(489,14942425704640249831496),(496,3579060206902842753046),(498,963203790936997240536834424849),(502,2398324453952106733582),(507,75262495293066586417733690),(510,14315123814493904920648),(513,136905372737753),(517,29622040279825436851494950),(521,963870386419859479),(522,9187564043223227007144),(527,103370795438872269179502607),(534,8855450541172038959159),(536,326709458124557071363288012248810514546719),(537,138554572914812),(548,129207784546474),(558,3579082724898160951313),(563,8855477611153751400601),(572,3579060206902305873945),(573,15101231249),(576,126457663111222),(579,1135012671697158205),(592,539798683504848137909903155339),(598,11437373171306787553311),(601,9298239996920775581789),(607,10551929453568162258958),(609,26297162157928485549760538),(614,8855301933377975492641),(615,76171514199764863851086026),(618,27506309415035393471152159),(622,8080642293667281977494),(639,8855419042361449373723),(643,37782510941178460310331418),(647,203965917265952),(648,136904298930380),(652,8043645209524696244251),(653,819754099772031030),(659,118207701319704),(661,8634112154476527411223),(664,5050916748228279694518374927663136),(680,1040450275608019079),(681,1008911880251637793),(692,856722517306436613116132769823),(693,1884387),(694,1917155),(698,203424282624101),(705,1139547609352282265),(708,103371201334848117103321158),(713,13651612981694099316791),(746,626472924366164547869358022856),(753,1058458625931321514),(757,9298244509318241452204),(791,1932094823784398922),(797,16643981342),(820,1441253589946597408),(824,14315123789751604543522),(827,15089887040847405711394),(828,3449143),(830,3514655),(831,3547451),(838,1008911880117420065),(843,3383583),(848,3547423),(852,15772262570),(855,3186983),(859,262472910368757936162890727455),(860,277328793864097631546246447120),(861,224307486441571),(862,16174973135),(880,3547457),(881,3187043),(885,1765472633694765134),(892,3219811),(893,120906233110589793607778386),(894,14698496147),(900,3187027),(907,3514711),(909,139104596959389),(916,5132066196709777698117437411999896),(917,711649014735487006),(921,3514721),(924,1053968766440915078),(932,1040450275608043655),(938,1053922586415644778),(940,3579060201952221806617),(941,128656686399546),(943,131957100052504),(945,3416435),(946,3449203),(959,27808651527870649867649038),(960,623992510224929416717212721184),(965,616564265231091863081573466134),(968,3383667),(969,94905288935630121780789279),(980,4612122900030191558685),(998,14362820694),(1026,8080619762471717273746),(1041,128658296782878),(1044,819735405792378934),(1046,837749804301860922),(1049,1121528813870399654),(1059,1008919579853389968),(1061,15100747921),(1068,1693481561385541688),(1072,1139547611097399374),(1074,1396148323836420134),(1078,981902930159517831),(1080,37782510927659966658904096),(1081,8783303496237146274366720655712288),(1128,16108044518),(1188,37782510941167465194053654),(1190,3449209),(1200,29319845736435318991872026),(1203,3383611),(1207,14564360395),(1216,86441775180659589822799886),(1218,139103993176252),(1227,11806479192865622130720),(1230,1121523864993988761),(1236,9298240006267967209642),(1239,129207314784410),(1240,707150362641645626),(1241,3383643),(1243,2842939),(1245,37783211917454912755327005),(1248,15101231311),(1249,262472910368780454161027579935),(1257,26297162157928486757777430),(1258,3449175),(1261,3383639),(1263,2547999),(1264,128658297323616),(1271,131955221053470),(1273,131955221332032),(1276,1414163272303042586),(1283,131957100101662),(1285,128656686170142),(1287,810742502202261534),(1289,864790096045736000),(1290,309514329630048393312789061646),(1294,623997044324473749823011897524),(1296,1135030266030686301),(1298,138554573168812),(1300,35062206468091818094813210),(1321,1121528813870096557),(1325,1396148323836420118),(1331,132505379922124),(1333,3579082699059637731350),(1334,129207784136843),(1348,16980476085),(1357,129207314391179),(1359,123159598186640),(1363,139104932954293),(1365,9335174025161289031864),(1366,1135044010866049236),(1370,16175079636),(1372,139104932921525),(1376,1121528814205984944),(1379,136905573990569),(1385,309504657042854804172140847118),(1386,15503794342),(1389,16980541613),(1394,8855450584058294812829),(1395,139104932790453),(1399,132506251927705),(1413,1139539913509298381),(1414,131957100593242),(1415,131955221004312),(1416,16108044494),(1420,131955691208848),(1423,1013393482733314071),(1427,129207314858189),(1439,10551929453568162258970),(1441,1121523315976634537),(1445,1121530463808970968),(1456,792352958149339777467081490464),(1457,124806650757288),(1458,98967590600871),(1459,11437373169657520209951),(1482,98967590625448),(1490,27808651527870649867649046),(1498,131957100642400),(1501,136901546647641),(1502,128656686120984),(1503,136903762043084),(1518,9298280541963484332243),(1519,1135044011470029001),(1528,8560329705974532849870),(1529,136903761952921),(1532,139103993151661),(1533,139103992914077),(1534,11806479192865622065184),(1535,1585335794821455904),(1536,129207314800787),(1537,16913473737),(1540,1121530463808970936),(1544,1121530462734844057),(1545,1085496717511073962),(1546,136904768684089),(1547,1121528813870317752),(1548,8043744286519219970071),(1554,8043618185727237677083),(1556,9298167939323516395550),(1565,13651032017342168522807),(1575,128658297012282),(1580,8265069192108837552161),(1581,9298140900131283918875),(1582,986403781008220314),(1590,8855446079355061403737),(1597,138554170458236),(1601,128658297274458),(1604,131957100380224),(1615,9298240006262598221958),(1622,8486367051903113371681),(1624,128658297061440),(1625,183),(1636,9298280541412050698384),(1644,123709554942105),(1645,5050916748232006472816148891484312),(1650,12765561280206010277919),(1658,128656686448704),(1659,128657491869786),(1660,8265123235304366096417),(1665,7600923336367873310753),(1666,1008911880251736097),(1667,128657894522976),(1679,138554170261628),(1682,193),(1684,96768433111182),(1687,75264192533143952200892568),(1690,1080992018707628235),(1692,9187564045425672847533),(1694,136904298455193),(1705,1121530463808970977),(1706,159),(1715,12885426230),(1721,187),(1726,9335174030111171772494),(1727,37781330205429911982964758),(1729,139103993348269),(1738,2398324455051618361358),(1740,1008911880251703329),(1741,136904298438801),(1747,16175079629),(1753,9150449851754554531870),(1755,1932061834408574990),(1760,27506272463000450896314394),(1765,1121523865665241272),(1775,9335156015162772258989),(1776,131957100331066),(1782,131957100298294),(1786,131955221282874),(1788,1121528813870227632),(1789,16174932173),(1797,12765556774406822780959),(1799,9335151485171711508636),(1801,932350686586437665),(1802,113260167569436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x842f9809911a9 0x31a008c005120e 0x360c1a2858301ce 0x84009830d028a) (w 0x22bc1c8815f0fa2 0x5e44c82e31a4a 0x84284808f00dd 0xe440af87d10026)) (q (w 0x22641718d25115e 0x12342f986b68047 0x5c2b38023018e 0x241c171801111e6) (w 0x16cc0028899102a 0x2a9c20a4005861a 0x1409485d902e6 0x72002c0210026))) (q (q (w 0x4c69280ad0ace 0x2fc45a140118042 0x96c55540178b4a 0x762d285870b0a) (w 0x283a002cd550009 0x34140198a1303ae 0x35540a28d831b32 0x1401080131a4a)) (q (w 0x2845fd81608063 0x15e0198063164e 0x2d8c2f080ff0545 0x164c3b387170072) (w 0xcc09e805719f2 0xdc2a98d991a0a 0x840098d251aaa 0x76a019c00500e6)))) (q (q (q (w 0x18631480610e36 0x349444785931159 0xc60198030810b 0x182019cd830689) (w 0x2c2c00e4061810e 0x4c0308033002e 0x349400280630042 0x15c68240178062)) (q (w 0x840098d551b32 0xce00b8d25000a 0x17cc6aa86b71029 0x159c01988f3091a) (w 0x226448382e3002e 0x1403985b30062 0x5c02881c0802f 0x160098d25000a))) (q (q (w 0x2d9414a842f0015 0x360c288801d15ce 0x2e69282f1015a 0xa542c6845b086d) (w 0x74573800f16ca 0x5145ca400f8a22 0x3c2ef84491512 0x1442005cd830016)) (q (w 0x3e5738a890bbe 0x96c3138ad507b9 0x16942888dcb158e 0x24c0b38396802f) (w 0x5c59389af130a 0x3c0058d2516c6 0x760098021000a 0x1d8c30a82e31be9))))) (q (q (q (q (w 0xc9411a81f90d82 0x19340638ad51a7a 0x144400885a31a5e 0x189c215842f07ba) (w 0x4a456d8bf90c36 0x159c692801d045a 0x8400980050016 0x3c5b14011861a)) (q (w 0x4c00b8004801f 0x2c7c1e140178042 0x9ac1e28df513de 0x111c00f80b30b9a) (w 0x369c008850103f6 0x26141cb836b0bbe 0x2c0078017045e 0x34940108013000a))) (q (q (w 0xf140fa8df4803b 0x8405989c10826 0x162418680c70026 0x369c1ed81d507be) (w 0x31c1c687670e2e 0x5c2ef865f0c36 0x1400585670022 0x3554009830d0042)) (q (w 0x84009800b001e 0x18c00e400b800a 0xd2c514400b8016 0x34bc1e28df519b2) (w 0x189c1b58ddf1382 0x2fec56d86650c36 0x1784094822d1a4a 0x2c05580c70a22)))) (q (q (q (w 0x8400980050022 0x111c5fc4005861a 0xd6a002c00b000a 0x34d42c3400b86e6) (w 0x26a42f685c70212 0x3e0108005036e 0x19c0758a6d0435 0x161418f8035177e)) (q (w 0x3c2ce883301a6 0x3e01080050026 0x1bf453681490439 0x10ac2248b270a5e) (w 0x882007c021001e 0x2ba008c0d10e92 0x168c1744017977e 0x2cc326864b16c6))) (q (q (w 0x4bc587832517e6 0xb8c1b981d704ce 0x10cc6fa89f313de 0x34946aa809900de) (w 0x140078017018e 0x7618680210026 0x2b0460182770905 0x2d2c1828b62803f)) (q (w 0x1f1426f80b3182e 0x202401b8479032e 0x349444788991126 0x133a018c0130042) (w 0x5c069801f0b7e 0x4c002800f003a 0x10ac02a401d8042 0x4200fc021003a)))))) (q (q (q (q (q (w 0x27bc1338b0f0a12 0x35542198df513e6 0x1401080131a4a 0x54c70a81ca8023) (w 0x4459340338202 0x74007816d003e 0x37e2007c005144a 0x740078c130236)) (q (w 0xda007c0210026 0x1cb45ff80119aaa 0x14e4246851f1366 0x349444c88a5112e) (w 0x5f445d401d800a 0x23fc62d8dc0803f 0x2ffc40940359042 0x13fc15a805e806f))) (q (q (w 0xdc40a4051967e 0x265c5fe832b00a2 0x19e43b286d70aea 0x1b344b3867d0e66) (w 0xd41b9835b0da2 0xb8c0028d25003e 0x355418680c7003a 0x5141358b9505de)) (q (w 0x8400280131352 0x270c47f4035801e 0xc8c03d40379042 0x10430c8045091e) (w 0xc9c19587370ed2 0x20f460c812f0742 0x31c47d88f51026 0x1461b982e3061a)))) (q (q (q (w 0x164c40e832304a5 0x16cc028817f0a72 0xb8c18680c70aee 0x23ca02ac3730ace) (w 0xdc02a881502fe 0xc3406385b3003e 0x355402ac56705c6 0x840028d25006a)) (q (w 0xc34063841b003a 0xd6a01ac00f08a2 0x30a41b9851f136e 0xb8c6e0815d1016) (w 0x30a43174057891a 0x159c2c986b70ece 0x123402b826b0b92 0xb8c2d98cf900da))) (q (q (w 0x106c00e80351aaa 0x114400780051a4a 0x12fa01ac30d018e 0x1cb435089db083e) (w 0x15e080855d0e6e 0x229444c85390336 0x31c44b848d000a 0xc34009802101ae)) (q (w 0x2a02fcd250022 0x1adc3b4880b0cfe 0x15467c848d0b26 0x17c1718d55006e) (w 0x171c2e6856704d6 0x349406b80c7006a 0x8400985b3061a 0x114400285ed001e))))) (q (q (q (q (w 0xd607c890a8017 0xe9400c815d0325 0x10cc4f989ef0966 0x16cc69283c500de) (w 0x17e6aa80051bea 0x27ba030c00b001e 0x19e0eb80639aaa 0x2c030806f13e6)) (q (w 0x20414e400b9a4a 0x20240608a6b0366 0xefc1be8d55044e 0xc9c19586e10d42) (w 0x38c01e82bb0e6e 0x229444b87a10a72 0x226c44788a11132 0x841868d251056))) (q (q (w 0x42c354403d8026 0xe8c40a406181de 0x28942e340819a4a 0x84692806100aa) (w 0xf421484510026 0x14007800b08ca 0x142403e80cc80c3 0x23c077802309be)) (q (w 0x8e0098021061a 0x20f402880410d75 0x23ec47a88ff11e6 0x182028c30d018e) (w 0x349423281c11aaa 0x34944f9400b8016 0x1bc0eb89ee80c3 0x21e02f8d5500c2)))) (q (q (q (w 0xfda005c00f0016 0x3d45f98c170166 0x47c6fd800f000a 0x24e01080130016) (w 0x1e440a8c290221 0x1bac37c8233006e 0x15dc2d98d25003e 0x11442fe800f000a)) (q (w 0x4c08f80c71bf6 0xb8c18680210016 0x11c40e08d550126 0x67a03cc00b1a4a) (w 0x5e425b81a30172 0x2245df83dd1696 0x137c284804c8113 0xf6c6fc8aad0562))) (q (q (w 0x121c1b5859d0112 0x13669285390a62 0x1340638031063d 0xc344048961028e) (w 0x223c00580130042 0x14e403c88931a4a 0x225c00288a51132 0x141a018cd55001e)) (q (w 0x22ec45688a90a32 0x136692880b115e 0x16740bc82691559 0x2fcc0b4804e8113) (w 0x28843ed808909be 0x23fc62d896102be 0x2c410890b11c2 0x13401882e30042))))))) (q (q (q (q (q (q (w 0x4c002800f00f2 0x14240cb80c6809f 0x1fc43e7808909be 0x23cc46987a904ce) (w 0x24e171830d1026 0x267204bc5390221 0x1f4406386d70676 0x1e4c133817f12ce)) (q (w 0x13c0498097102a 0x3c002830d009a 0x4c010800b0b3a 0x355401882e300f2) (w 0x5a45f98088801f 0x35542a98d991a0a 0x146928079001e 0x2e00980210016))) (q (q (w 0x305c05983470829 0xf6c556400f97e6 0xc62ce800f0a12 0x355423280230101) (w 0x14009802101ae 0x34944478023805a 0x31c6aa801e809b 0xc34692888f009a)) (q (w 0x15a00fc02d000a 0x31c246801d0836 0x11946aa80d71012 0x229444b803d0a72) (w 0x4c010830d1132 0x8c00ec02d000a 0x2e9427283fc8047 0x57426a81010dc6)))) (q (q (q (w 0xdc410848d0466 0xde171891511fe 0x5fc097832700a1 0xdcc18680c705c6) (w 0x30a424681a6807b 0xdc1b9803d1026 0x31c00580ff0aee 0x16cc00f8055061a)) (q (w 0xb40118451003a 0xde6928021000a 0xdc485803d1029 0x1401085770b66) (w 0x8c00e801f005a 0x1b845b0401d9aaa 0x157460b8737064a 0x225c07a853917e6))) (q (q (w 0x34944478899114a 0x37ec2ee800501a6 0x34e41488299023e 0x2c0108013003a) (w 0x21429c850e803f 0x349445788bb115a 0x305c37086688047 0xd42c98bf30ed2)) (q (w 0x2882016c2e311fe 0x44404b87cf013a 0xd461d88f2806b 0xc8436b81470f22) (w 0xb41b980f717fa 0x31c2b3801f0046 0x1af40f782b10532 0x34e4529811f1bf6))))) (q (q (q (q (w 0xc3400e80d30bba 0x2c00280210026 0x10d42f18016803b 0x3443a4822b026e) (w 0x27bc1338b0f0a12 0x10cc4f980ff1aaa 0x14005801d1bea 0x5e69280210026)) (q (w 0x10439b80450ab9 0x17cc46b88350742 0xdcc09783270202 0xf4c22e401f85c6) (w 0x68411383e10d72 0x7c426891111ba 0x40409783270656 0x18c1b982e30b66))) (q (q (w 0xc3400b80c704fe 0x37d44f9806f0866 0x14005801d0aee 0x7402f8d250042) (w 0x5c0c88d38802f 0x5e00580210026 0x1c0548c010455 0x760058021085e)) (q (w 0x19c037401f80c2 0x7e00e8017003e 0x300c16988470535 0x4c00e801f1a72) (w 0x7600580050042 0x34a4392823501a9 0x4c4405808d19ca 0x355429c848d0aa6)))) (q (q (q (w 0x223c45788bb115a 0x5c03980051a4a 0x7e00580ff003a 0x102a008cd250021) (w 0x69c2b38581182a 0xdcc5f98d29046a 0x30a42468465011a 0x33e42a9806d0262)) (q (w 0xde40eb80ff00e6 0x34a2011cd5503d2 0x23408083910312 0x34942a98131102a) (w 0x355400880ff00e6 0xb8c011890b06e6 0x84692801f0022 0x5c00580050026))) (q (q (w 0x740434011803a 0x4e4604401d8022 0x2a7c0d28633155a 0xb4c14c81e70d1a) (w 0x742ce8d3914a6 0x8c400b81c30022 0x840098d250016 0x26ec3f3400b800a)) (q (w 0x1f14608810d0c36 0x223c0098325065a 0x55c13a40119a4a 0x1a5c4ed81af0992) (w 0xf0400d807f0dae 0x29410f84ed07da 0x4343d087c50576 0x40400881d11b36)))))) (q (q (q (q (q (w 0x226c41584510aee 0x144528d25111e 0x31c04c8897091a 0x84009800b03f6) (w 0x46450819b061a 0x14f429f80c90985 0x123426a85190d6e 0x22ec456880b0246)) (q (w 0x15dc2d98d251162 0x7ec0638451000a 0x84009800b0132 0x1ee200bc2e3061a) (w 0x23fc410811508de 0x16cc42a8915124e 0x2c04c80050c6a 0x4400b80210026))) (q (q (w 0x54c04587ce803b 0x3643ee401f82fe 0x204c3de848d021a 0x5c00e80f7003e) (w 0x2c04c81fb018e 0xb8c18680210026 0x2fa008cd550022 0x11b400580111aaa)) (q (w 0x5e03080118016 0x159458c896f0231 0x35fc219401d9b36 0x327c196855101da) (w 0x2a6c28080eb0372 0x332200fc01d0402 0x74101801f164e 0x5b422680ae803b)))) (q (q (q (w 0x3443a4839f026e 0x7e2aa85010a4e 0x99c00f8033018d 0xb8c00e843313de) (w 0x4c010830d1bea 0x5c008800b000a 0x7e0088df4803b 0xc8415d884b0f4d)) (q (w 0x99c0ae85f3161e 0x10cc4f783730032 0x142d9801f078a 0x7400b80110016) (w 0x29c11440179aaa 0x14a4694802f0942 0x75410685c10b7e 0xe04007814504b6))) (q (q (w 0x28740aa8d391582 0x2ab425b847f1a4a 0x5c46a98c17060a 0x100c6d3800517ba) (w 0x4400b859d0016 0x166aa80210026 0x340c0298ae508f5 0xf144f782c50be6)) (q (w 0x349401d804305ba 0x44009800b061a 0x70c0b88d55000a 0x16009800b000a) (w 0x2e002849b0e71 0x2342008c50901a1 0x6c05e4013800a 0x40425f8b3f02b2))))) (q (q (q (q (w 0x34946444017895a 0x35546d94019800a 0x546aa8a06803b 0x5600280131a4a) (w 0x28c5038d950ebd 0x32c23380c500fa 0x16200fc56d1622 0xdb41b787630dae)) (q (w 0x2d9c09786c1030a 0x11943d9402185c6 0x193c1a08b0d022a 0x7c50386351622) (w 0x646f082e3002a 0x17bc424890f0026 0x2843ea4023800a 0x841928023065a))) (q (q (w 0x15dc2f7890f1092 0x7c06386350c9e 0x646f082e3002a 0x14503830d0026) (w 0x13541e88c6c8043 0x842ea8b0d09fe 0x15b458880cb140e 0xb8c00a801f018e)) (q (w 0x1400980191bc2 0x33a011cd55061a 0x1740038431064a 0x281c0108009085a) (w 0x542b68b1102c6 0x355401180050026 0x75c0588bb48013 0x35546928a070006)))) (q (q (q (w 0x2600280190012 0x1cdc03d80450f01 0x1d541d080410186 0x2d42f7890f120a) (w 0xdcc097832b064e 0x244078401585c6 0x4343ea4019800e 0x1c00c85ef002a)) (q (w 0x54c0bf8027161a 0x7c13380c7001a 0xc34503800302c6 0x2c4400985770ada) (w 0x3784171800902ee 0x355469280051912 0x241c6aa84cc8013 0x2c42006c02b0bde))) (q (q (w 0x3554692800d0226 0x662004c0050012 0x66a006cd250006 0x4ea009cd250006) (w 0x207c00680dd1b66 0x208c1868d250006 0x349400180051416 0x205450584710aa6)) (q (w 0x140048d250006 0x11b450540159aaa 0xc00a80050012 0x96200acd551a4a) (w 0x14243ea40199aaa 0x296c5b380f3018e 0x313c09f82e3061a 0x17d42fc886109be)))))))) (q (q (q (q (q (q (w 0x2400a800503ba 0x2400a81290032 0x23e426a8018803f 0x14245f980c70682) (w 0x137c00f832d0faa 0xbfc2fc85f510c2 0x32c40ee89e1189e 0x4a4002830d1a4a)) (q (w 0x105200cc0150012 0x142b6814d1572 0x2400a859d0252 0x77200cc019003f) (w 0x540048005033a 0x3c39440218032 0x842ce84730a22 0x4a41868d250032))) (q (q (w 0x772007c0150012 0x54002802b0bea 0x540048171001e 0x3e00f800f0386) (w 0xc00acd551045 0x137200cc0051a4a 0x940a380070016 0x1e4c06389f91906)) (q (w 0x3b4411852b12ce 0x265c6bf8d550dae 0x31ec1b982ff061a 0xb8c6928cb1001e) (w 0x492005c005189e 0x21c406380ed09be 0x61464184ad0636 0x2ff419086d702ba)))) (q (q (q (w 0xb8c1b982ff061a 0x56403f8db6803f 0x861ce80710da2 0x1e4430a8bbb10e1) (w 0x2ff400f86d70afa 0x212448b87b30042 0x7e19282e3121e 0x5c32b809f018d)) (q (w 0x259c33e86790f06 0x16ec1ad86d10d9a 0x17d4171830d0b6a 0x285404180e0802f) (w 0x400d87630e5a 0x8ec34c86970d42 0x19dc357870907ca 0xacc10740018ce2))) (q (q (w 0x200dc37304da 0x2b4a000c2e3061e 0x3f41dc831300fe 0xc6c4ef83e48043) (w 0x6c33880010042 0x24343e987b1002e 0xdcc00f85f5108a 0xcb4193832505c6)) (q (w 0x11c400580150656 0x32c462780190012 0xbfc0078c7b1a4a 0x600289e1000a) (w 0x27842fa8d551959 0x1469280010056 0x400280768003 0x4cc03540018012))))) (q (q (q (q (w 0x2ad428083ad19b6 0x2082005c2610732 0x21642c340159aaa 0x253443282350c76) (w 0x265c36b86db030a 0x15b469280030002 0xc186801d000a 0xc00780151a4a)) (q (w 0x36009800d1a4a 0x35542a984711415 0xc0048005001a 0x2bbc70940139a4a) (w 0x355440580471416 0x4c69280030012 0x3172006c00d000a 0x1fa40b589d30912))) (q (q (w 0x1c11a821b07be 0x20cc0b185850f52 0x16742b682e302fa 0x202c08088af1176) (w 0x4e186811f018e 0x223a00ac1050639 0x140078d250026 0x4e0008009001a)) (q (w 0x5e231805b14cd 0x147400389b1105a 0x142b6859d0b0a 0x660008009001a) (w 0x123408185b90f15 0x25444b84df0a72 0x226440481010032 0x31c007889f114a)))) (q (q (q (w 0x20cc11a830d023e 0x142b6858507be 0x24000800d0b3a 0x17ac14f82a08033) (w 0x55455684b71582 0x131c0a384df1696 0x1b1433e8717167e 0x20cc11a8101095a)) (q (w 0x16742b6858507be 0x1cac0b580168037 0x208404b8813000e 0x31c00c801b102a) (w 0x16140098015023e 0x4006856d0b3a 0xc340028009001e 0x1f9c2a58530800f))) (q (q (w 0x400488a51132 0x34940078487001a 0x1ffc080818c802b 0x305a00bc90b1042) (w 0x4bc3dd832517e6 0x152c088401982a6 0x3dc00c88150fba 0x121c00a82e3002e)) (q (w 0x3c6928463000e 0x24006811f018e 0x1e009830d0002 0x1d425b81fd0349) (w 0x2d2c0bc8aad14a6 0x4e2ce85090062 0x440098bdd1009 0x99c18f8bbd0a12)))))) (q (q (q (q (q (w 0x24000800d0ada 0x33d4505800f1a3e 0x33dc002875b1a4a 0x33d4683875b012e) (w 0x1469280071a3e 0x34000800f0012 0x349409040079aaa 0x3162008c0070012)) (q (w 0xac2fb80111aaa 0x1e0028d25000e 0x46003846d0011 0x5c428081550015) (w 0x1c008856d063e 0x240078001001a 0x6692830d000a 0xc0008cb3100d))) (q (q (w 0x1e6aa80059a4a 0x592004cd55100d 0x37b2005ccb30002 0x45c0f0400d8132) (w 0x2b9c28d80ff1b06 0xf743138647158e 0x146a007c46508d6 0x460a28d8315ce)) (q (w 0x27545fd80390a35 0x382c08e871f020e 0x21fc246880710ea 0x4014808f018e) (w 0x146c1a787c28027 0x15fc5fd87590c9a 0x4c20d845f07be 0x31c007804b0022)))) (q (q (q (w 0x22242f78881184a 0x23c228887f1bda 0x21dc43a8807001a 0x1c00580291a4a) (w 0x159c37d400f8002 0x10fc00887630306 0xcfc34c84e509c2 0x1f44c0827b0efe)) (q (w 0x18d43278ae7001e 0x123461288811106 0x23c43f8ded018e 0x21d4403800d0052) (w 0x2c0038d2510ee 0x1a45fe40078002 0x22341b985390646 0x201c006887f000e))) (q (q (w 0x21dc43a88891102 0x32cc00580011a4a 0x1e00081271aaa 0x2702006c001024d) (w 0xa45738e0f0c4e 0x2ec69288070006 0x21ca007c001000e 0x15a42a187251366)) (q (w 0x21fc014800f111a 0x21dc40380fb0006 0x2ec3f288751a4a 0x1c005828d0f9a) (w 0x46f68d550002 0x1e00081271966 0x20a2005c46302b5 0x3b443684d7092e))))) (q (q (q (w 0xa401f887f1292 0x14e40d481aa801f 0x2c43f8c25091a 0x22341b9800f0f9a) (w 0x15ac0a5887710ea 0x35f40148bdf07ba 0xc231800108a2 0x220440380071a4a)) (q (w 0x11b4003400b8002 0x122005cd550016 0x1c2288dfb1afa 0x443a8d2510ee) (w 0xc004400b8016 0x4692800b0007 0x2400080648013 0xa443080488013))) (q (q (w 0x21dc00384510006 0x2400088751a4a 0xe00081271966 0x32cc001800103b1) (w 0x46928d66800f 0xc00084808013 0x32cc43a40039966 0x32cc04d400b8002)) (q (w 0x3e00380011a4a 0x240078cb30091 0x1400380010016 0x35cc6aa800d0006) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h55 h57 h59 h61 h95 h97 h104 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3961,(R u1 Z9 1),(R u1 Z9 1)⟩,Z816,(R u34 Z1802 34),(R u55 Z2863 55)⟩,⟨⟨Z305,Z4041,Z305,Z305⟩,(R u18 Z1077 18),(R u104 Z2058 104),Z3341⟩,⟨⟨Z531,Z4133,Z531,Z531⟩,(R u82 Z1325 82),Z2255,Z3680⟩,⟨Z665,Z1529,Z2624,Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3980,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R u65 Z866 65) 82),Z1867,(R u57 Z2971 57)⟩,⟨⟨Z345,Z4061,Z345,Z345⟩,(R u82 Z1121 82),(R (R Z2116 u97 97) u121 121),Z3467⟩,⟨⟨Z561,Z4160,Z561,Z561⟩,Z1375,(R (R Z2299 u47 47) u61 61),Z3738⟩,⟨(R Z721 u110 110),(R u127 (R u95 Z1589 95) 127),Z2680,Z3902⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3999,(R Z165 u2 2),(R Z165 u2 2)⟩,Z961,(R u34 Z1911 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z400,Z4083,Z400,Z400⟩,Z1211,(R (R Z2191 u47 47) u59 59),Z3574⟩,⟨Z615,Z1430,Z2338,Z3774⟩,⟨(R Z772 u111 111),(R (R Z1631 u31 31) u64 64),Z2733,(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4022 u23 23),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1009 82),(R u104 Z2039 104),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z486,Z4113,Z486,Z486⟩,(R u57 Z1242 57),Z2224,Z3619⟩,⟨Z638,(R (R Z1473 u31 31) u61 61),(R (R Z2461 u40 40) u64 64),Z3833⟩,⟨Z792,Z1751,Z2788,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3965,(R u65 Z25 65),(R u65 Z25 65)⟩,Z821,(R u104 (R u98 Z1826 98) 104),(R u104 Z2897 104)⟩,⟨⟨(R Z323 u23 23),Z4046,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u18 Z1087 18),Z2064,Z3395⟩,⟨⟨Z541,Z4139,Z541,Z541⟩,(R u82 Z1334 82),Z2259,Z3697⟩,⟨Z671,Z1538,(R Z2643 u119 119),Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3984,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z901 82),Z1881,Z3004⟩,⟨⟨Z353,Z4067,Z353,Z353⟩,(R u95 Z1160 95),(R u34 Z2128 34),Z3493⟩,⟨⟨Z571,Z4167,Z571,Z571⟩,Z1398,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3746⟩,⟨Z726,(R u127 (R u95 Z1597 95) 127),Z2691,Z3907⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4007,(R Z190 u66 66),(R Z190 u66 66)⟩,Z970,(R u98 Z1937 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4093,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1216,(R (R Z2196 u47 47) u59 59),Z3589⟩,⟨Z620,Z1437,Z2344,Z3800⟩,⟨Z780,(R Z1658 u128 128),(R (R Z2748 u119 119) u125 125),Z3926⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4026 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1021,(R u104 Z2043 104),(R (R Z3229 u110 110) u128 128)⟩,⟨⟨Z498,Z4118,Z498,Z498⟩,Z1282,Z2230,Z3635⟩,⟨Z650,(R Z1498 u125 125),Z2511,Z3841⟩,⟨Z796,Z1778,(R Z2802 u114 114),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3970,(R u65 Z31 65),(R u65 Z31 65)⟩,Z828,(R u104 (R u98 Z1837 98) 104),(R u57 Z2922 57)⟩,⟨⟨Z331,Z4051,Z331,Z331⟩,(R u82 Z1103 82),(R u57 Z2083 57),Z3437⟩,⟨⟨Z545,Z4145,Z545,Z545⟩,Z1355,Z2266,Z3718⟩,⟨Z702,Z1542,Z2652,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3988,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z910 82),Z1893,(R (R Z3015 u114 114) u121 121)⟩,⟨⟨(R u104 Z386 104),Z4071,(R u104 Z386 104),(R u104 Z386 104)⟩,Z1182,(R u98 Z2152 98),Z3505⟩,⟨Z594,Z1403,(R (R Z2327 u110 110) u125 125),Z3760⟩,⟨(R (R Z748 u31 31) u47 47),Z1606,(R Z2699 u114 114),Z3912⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4013,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z981 18),Z1958,Z3196⟩,⟨⟨(R u65 Z437 65),Z4103,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1223,Z2211,Z3595⟩,⟨Z626,Z1441,Z2354,Z3817⟩,⟨Z784,(R u34 (R u1 Z1669 1) 34),Z2753,Z3931⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4032 u23 23),(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1046 u23 23),(R u104 Z2047 104),Z3321⟩,⟨⟨Z517,Z4123,Z517,Z517⟩,(R u18 Z1290 18),Z2235,Z3642⟩,⟨Z654,Z1503,(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨Z807,Z1790,(R u63 (R u55 Z2811 55) 63),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3975,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z336,Z4056,Z336,Z336⟩,(R u82 Z1114 82),Z2097,Z3462⟩,⟨⟨Z556,Z4154,Z556,Z556⟩,(R (R Z1366 u31 31) u59 59),Z2271,Z3724⟩,⟨Z714,Z1548,Z2667,Z3898⟩⟩,⟨⟨⟨Z141,Z3995,Z141,Z141⟩,Z937,(R Z1901 u97 97),Z3087⟩,⟨⟨(R u104 Z394 104),Z4077,(R u104 Z394 104),(R u104 Z394 104)⟩,Z1200,(R Z2166 u110 110),Z3546⟩,⟨Z607,Z1413,Z2332,Z3765⟩,⟨(R u95 Z756 95),(R Z1627 u31 31),(R u55 Z2712 55),Z3917⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4017 u23 23),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z997 82),(R (R Z1980 u40 40) u47 47),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4108,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1227,(R Z2220 u123 123),Z3615⟩,⟨Z632,Z1453,(R (R (R Z2456 u40 40) u47 47) u64 64),Z3823⟩,⟨Z788,(R u98 Z1736 98),Z2781,Z3938⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4036,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1069,(R u104 Z2054 104),Z3333⟩,⟨⟨Z524,Z4128,Z524,Z524⟩,(R u18 Z1305 18),Z2250,Z3656⟩,⟨Z659,Z1510,(R u55 Z2601 55),Z3862⟩,⟨Z812,(R Z1795 u97 97),(R u63 (R u55 Z2823 55) 63),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3962,(R u1 Z14 1),(R u1 Z14 1)⟩,Z818,(R u34 Z1803 34),(R u55 Z2866 55)⟩,⟨⟨Z309,Z4042,Z309,Z309⟩,(R u18 Z1081 18),(R u104 Z2059 104),Z3359⟩,⟨⟨Z532,Z4135,Z532,Z532⟩,(R u82 Z1328 82),Z2256,Z3683⟩,⟨Z667,Z1532,Z2636,Z3873⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3981 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z886 18),Z1872,(R u57 Z2972 57)⟩,⟨⟨Z346,Z4063,Z346,Z346⟩,Z1126,Z2117,Z3488⟩,⟨⟨Z563,Z4161,Z563,Z563⟩,(R Z1391 u123 123),(R (R Z2300 u47 47) u61 61),Z3739⟩,⟨(R Z722 u110 110),(R u127 (R u95 Z1592 95) 127),Z2681,Z3903⟩⟩,⟨⟨⟨Z172,Z4000,Z172,Z172⟩,Z962,(R u34 Z1922 34),Z3111⟩,⟨⟨Z406,Z4085,Z406,Z406⟩,Z1212,(R Z2192 u47 47),Z3575⟩,⟨Z616,Z1432,Z2339,Z3793⟩,⟨Z777,(R u95 Z1634 95),Z2736,Z3923⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4023 u23 23),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1010 82),(R u104 Z2040 104),(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z489,Z4114,Z489,Z489⟩,(R u57 Z1248 57),Z2226,Z3620⟩,⟨Z645,(R u95 Z1475 95),(R u104 Z2479 104),Z3835⟩,⟨Z793,Z1753,Z2789,(R Z3943 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3966,(R u65 Z26 65),(R u65 Z26 65)⟩,Z822,(R u98 Z1827 98),(R u104 Z2901 104)⟩,⟨⟨Z328,Z4048,Z328,Z328⟩,(R u18 Z1089 18),(R u57 Z2070 57),Z3399⟩,⟨⟨Z542,Z4140,Z542,Z542⟩,Z1337,Z2261,Z3703⟩,⟨Z674,Z1539,(R (R Z2645 u119 119) u123 123),Z3877⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3985,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z902 82),Z1886,Z3007⟩,⟨⟨(R Z377 u40 40),Z4068,(R Z377 u40 40),(R Z377 u40 40)⟩,(R u95 Z1166 95),(R u34 Z2131 34),Z3495⟩,⟨Z588,Z1399,(R (R Z2324 u110 110) u111 111),Z3756⟩,⟨Z729,(R u127 (R u95 Z1598 95) 127),Z2693,Z3908⟩⟩,⟨⟨⟨Z194,Z4008,Z194,Z194⟩,(R u18 Z971 18),(R u98 Z1938 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4095,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1217,Z2198,Z3591⟩,⟨Z621,Z1438,Z2345,Z3810⟩,⟨Z781,(R u34 (R u1 Z1663 1) 34),(R Z2749 u119 119),Z3928⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4028 u23 23),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1023,(R u104 Z2044 104),Z3317⟩,⟨⟨(R Z510 u66 66),Z4119,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1283 u121 121),Z2231,Z3637⟩,⟨Z651,Z1500,(R (R (R Z2538 u97 97) u114 114) u121 121),Z3847⟩,⟨Z797,Z1780,(R Z2804 u114 114),Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3971,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R u1 Z833 1) 18),(R u104 (R u98 Z1838 98) 104),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z332,Z4053,Z332,Z332⟩,(R u82 Z1107 82),Z2086,Z3439⟩,⟨⟨Z547,Z4149,Z547,Z547⟩,(R Z1362 u31 31),Z2267,Z3719⟩,⟨Z703,Z1545,Z2655,Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3991,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),Z1894,(R (R Z3016 u114 114) u121 121)⟩,⟨⟨(R u104 Z388 104),Z4073,(R u104 Z388 104),(R u104 Z388 104)⟩,Z1196,(R u98 Z2157 98),Z3521⟩,⟨Z597,Z1404,(R (R Z2328 u111 111) u125 125),Z3762⟩,⟨(R (R Z749 u31 31) u47 47),Z1617,Z2700,Z3913⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4014,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z982 18),(R u55 Z1970 55),Z3197⟩,⟨⟨(R u65 Z441 65),Z4104,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1224,(R (R Z2217 u111 111) u123 123),Z3596⟩,⟨Z628,Z1442,Z2355,Z3818⟩,⟨Z785,(R u34 Z1719 34),Z2755,Z3934⟩⟩,⟨⟨⟨Z275,(R Z4033 u23 23),Z275,Z275⟩,Z1053,(R u104 Z2051 104),Z3325⟩,⟨⟨Z518,Z4124,Z518,Z518⟩,(R u18 Z1297 18),Z2240,Z3644⟩,⟨Z656,Z1504,(R u34 (R u18 Z2560 18) 34),Z3859⟩,⟨Z808,Z1791,(R u63 (R u55 Z2814 55) 63),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3976,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z859 65) 82),Z1852,Z2965⟩,⟨⟨Z341,Z4057,Z341,Z341⟩,(R u82 Z1115 82),Z2103,Z3463⟩,⟨⟨Z557,Z4156,Z557,Z557⟩,(R (R Z1367 u31 31) u59 59),Z2275,Z3733⟩,⟨Z718,(R u127 (R u95 Z1583 95) 127),Z2670,Z3899⟩⟩,⟨⟨⟨Z146,Z3996,Z146,Z146⟩,(R Z940 u23 23),(R Z1903 u97 97),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u104 Z395 104),Z4078,(R u104 Z395 104),(R u104 Z395 104)⟩,Z1202,Z2170,Z3547⟩,⟨Z612,Z1426,Z2333,Z3767⟩,⟨(R u95 Z762 95),(R (R Z1628 u31 31) u64 64),(R u55 Z2713 55),Z3918⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4018 u23 23),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z998 82),(R u104 Z1985 104),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4109,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1228,(R (R Z2221 u111 111) u123 123),Z3616⟩,⟨Z633,(R (R Z1469 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3824⟩,⟨Z789,(R u98 Z1739 98),Z2782,Z3939⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4038,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1070,(R u104 Z2055 104),Z3335⟩,⟨⟨Z525,Z4129,Z525,Z525⟩,(R u82 Z1316 82),Z2252,Z3661⟩,⟨Z660,Z1513,(R u55 Z2606 55),Z3863⟩,⟨Z813,(R Z1796 u97 97),(R u55 (R Z2829 u23 23) 55),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3963 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z819,(R u34 Z1813 34),Z2872⟩,⟨⟨Z315,Z4044,Z315,Z315⟩,(R u18 Z1082 18),(R u104 Z2060 104),Z3372⟩,⟨⟨Z536,Z4136,Z536,Z536⟩,(R u82 Z1329 82),Z2257,Z3684⟩,⟨Z668,Z1535,(R (R Z2641 u119 119) u123 123),Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3982 u23 23),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z890 18),Z1875,Z2991⟩,⟨⟨Z347,Z4064,Z347,Z347⟩,Z1156,(R u34 Z2122 34),Z3489⟩,⟨⟨Z564,Z4163,Z564,Z564⟩,Z1394,(R (R Z2302 u47 47) u61 61),Z3741⟩,⟨(R Z723 u110 110),(R u127 (R u95 Z1594 95) 127),Z2682,Z3904⟩⟩,⟨⟨⟨Z184,Z4005,Z184,Z184⟩,Z964,(R u34 Z1923 34),Z3112⟩,⟨⟨(R u1 Z411 1),Z4087,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1214,(R (R Z2193 u47 47) u59 59),Z3578⟩,⟨Z617,Z1433,Z2341,Z3794⟩,⟨Z778,(R u95 Z1635 95),Z2745,Z3924⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4024 u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1011 82),(R u104 Z2041 104),(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z492,Z4115,Z492,Z492⟩,(R u57 Z1254 57),Z2228,Z3632⟩,⟨Z646,(R u95 Z1476 95),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3837⟩,⟨Z794,Z1769,Z2793,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3967,(R u65 Z28 65),(R u65 Z28 65)⟩,Z824,(R u98 Z1828 98),(R u104 Z2904 104)⟩,⟨⟨Z329,Z4049,Z329,Z329⟩,(R u18 Z1094 18),(R u57 Z2076 57),Z3424⟩,⟨⟨Z543,Z4141,Z543,Z543⟩,Z1341,Z2262,Z3706⟩,⟨Z695,Z1540,(R (R Z2646 u119 119) u123 123),Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3986,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z906 82),Z1887,Z3010⟩,⟨⟨(R Z378 u40 40),Z4069,(R Z378 u40 40),(R Z378 u40 40)⟩,(R u95 Z1169 95),(R u98 Z2145 98),Z3496⟩,⟨Z590,Z1400,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3758⟩,⟨Z735,(R u127 (R u95 Z1599 95) 127),(R Z2696 u114 114),Z3909⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4009,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z972 18),(R u104 (R u98 Z1943 98) 104),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4099,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1218,Z2200,Z3593⟩,⟨Z622,Z1439,Z2349,Z3813⟩,⟨Z782,(R u34 (R u1 Z1666 1) 34),(R (R Z2750 u119 119) u125 125),Z3929⟩⟩,⟨⟨⟨Z244,(R Z4029 u23 23),Z244,Z244⟩,Z1032,(R u104 Z2045 104),Z3318⟩,⟨⟨Z512,Z4120,Z512,Z512⟩,(R Z1287 u121 121),Z2232,Z3639⟩,⟨Z652,Z1501,(R (R (R Z2539 u97 97) u114 114) u121 121),Z3849⟩,⟨Z804,Z1781,(R Z2805 u114 114),Z3949⟩⟩⟩,⟨⟨⟨⟨Z88,Z3972,Z88,Z88⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z333,Z4054,Z333,Z333⟩,(R u82 Z1109 82),Z2091,Z3452⟩,⟨⟨Z548,Z4151,Z548,Z548⟩,(R (R Z1363 u31 31) u59 59),Z2268,Z3721⟩,⟨Z705,Z1546,Z2656,Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3993,(R u65 Z130 65),(R u65 Z130 65)⟩,Z917,Z1898,Z3071⟩,⟨⟨(R u104 Z389 104),Z4074,(R u104 Z389 104),(R u104 Z389 104)⟩,Z1197,(R u98 Z2158 98),Z3524⟩,⟨Z599,Z1407,Z2330,Z3763⟩,⟨(R (R Z750 u31 31) u47 47),Z1618,(R u55 Z2701 55),Z3914⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4015,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z983 18),(R u55 Z1974 55),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4105,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1225,(R Z2218 u111 111),Z3613⟩,⟨Z630,Z1447,Z2435,Z3820⟩,⟨Z786,(R u34 (R Z1729 u2 2) 34),Z2767,Z3935⟩⟩,⟨⟨⟨Z287,Z4034,Z287,Z287⟩,Z1064,(R u104 Z2052 104),Z3327⟩,⟨⟨Z519,Z4125,Z519,Z519⟩,(R u18 Z1299 18),Z2242,Z3651⟩,⟨Z657,Z1507,(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨Z809,Z1792,(R u63 (R u55 Z2817 55) 63),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3977,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R u65 Z862 65) 82),Z1854,(R u57 Z2966 57)⟩,⟨⟨Z342,Z4059,Z342,Z342⟩,(R u82 Z1119 82),(R (R Z2114 u97 97) u121 121),Z3464⟩,⟨⟨Z558,Z4157,Z558,Z558⟩,(R u95 Z1372 95),Z2276,Z3735⟩,⟨(R Z719 u110 110),(R u127 (R u95 Z1586 95) 127),Z2678,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z159,Z3997,Z159,Z159⟩,Z950,Z1905,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u104 Z398 104),Z4079,(R u104 Z398 104),(R u104 Z398 104)⟩,(R Z1205 u23 23),Z2174,Z3560⟩,⟨Z613,Z1427,Z2335,Z3769⟩,⟨(R u95 Z764 95),(R (R Z1629 u31 31) u64 64),(R u55 Z2716 55),Z3919⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4019 u23 23),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1000 82),(R u104 Z1988 104),Z3221⟩,⟨⟨(R u65 Z450 65),Z4110,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1234,(R (R Z2222 u111 111) u123 123),Z3617⟩,⟨Z634,(R (R Z1470 u31 31) u61 61),(R (R (R Z2459 u40 40) u47 47) u64 64),Z3829⟩,⟨Z790,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2783,Z3940⟩⟩,⟨⟨⟨Z300,Z4039,Z300,Z300⟩,Z1074,(R u104 Z2056 104),Z3337⟩,⟨⟨Z529,Z4131,Z529,Z529⟩,(R u82 Z1319 82),Z2253,Z3666⟩,⟨Z663,Z1515,(R u55 Z2607 55),Z3864⟩,⟨Z814,Z1799,Z2859,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3964,(R u65 Z24 65),(R u65 Z24 65)⟩,Z820,(R Z1824 u40 40),(R (R Z2885 u40 40) u64 64)⟩,⟨⟨Z318,Z4045,Z318,Z318⟩,(R u18 Z1083 18),(R u104 Z2063 104),Z3385⟩,⟨⟨Z539,Z4137,Z539,Z539⟩,(R u82 Z1332 82),Z2258,Z3686⟩,⟨Z670,Z1536,(R (R Z2642 u119 119) u123 123),Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3983,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 (R Z900 u2 2) 18),Z1880,Z3003⟩,⟨⟨Z348,Z4065,Z348,Z348⟩,(R u95 Z1157 95),(R u34 Z2125 34),Z3491⟩,⟨⟨Z565,Z4164,Z565,Z565⟩,Z1395,Z2320,Z3745⟩,⟨Z724,(R u127 (R u95 Z1595 95) 127),Z2690,Z3906⟩⟩,⟨⟨⟨Z185,Z4006,Z185,Z185⟩,Z969,(R u104 (R u98 Z1932 98) 104),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4091,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1215,(R (R Z2195 u47 47) u59 59),Z3579⟩,⟨Z618,Z1436,Z2343,Z3799⟩,⟨Z779,(R u95 Z1638 95),(R (R Z2747 u119 119) u125 125),Z3925⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4025 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1012 82),(R u104 Z2042 104),(R (R Z3228 u110 110) u125 125)⟩,⟨⟨Z497,Z4116,Z497,Z497⟩,Z1256,Z2229,Z3633⟩,⟨Z648,(R u95 Z1487 95),Z2488,Z3840⟩,⟨Z795,Z1777,Z2794,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3969,(R u65 Z29 65),(R u65 Z29 65)⟩,Z827,(R u104 (R u98 Z1836 98) 104),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z330,Z4050,Z330,Z330⟩,(R u18 Z1095 18),(R u57 Z2080 57),Z3432⟩,⟨⟨Z544,Z4143,Z544,Z544⟩,Z1349,Z2265,Z3716⟩,⟨Z700,Z1541,Z2647,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3987,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z907 82),Z1892,(R (R Z3013 u114 114) u121 121)⟩,⟨⟨(R u104 Z383 104),Z4070,(R u104 Z383 104),(R u104 Z383 104)⟩,(R Z1178 u119 119),(R u98 Z2151 98),Z3498⟩,⟨Z593,Z1401,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3759⟩,⟨(R (R Z747 u31 31) u47 47),(R u95 Z1600 95),(R Z2697 u114 114),Z3910⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4010,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z974 18),(R u104 (R u98 Z1944 98) 104),Z3177⟩,⟨⟨(R u1 Z426 1),Z4101,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1222,Z2205,Z3594⟩,⟨Z624,Z1440,Z2351,Z3816⟩,⟨Z783,(R u34 (R u1 Z1668 1) 34),(R (R Z2752 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨Z262,(R Z4030 u23 23),Z262,Z262⟩,Z1043,(R u104 Z2046 104),Z3319⟩,⟨⟨Z513,Z4122,Z513,Z513⟩,Z1288,Z2233,Z3641⟩,⟨Z653,Z1502,(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨Z805,Z1789,(R u63 (R u55 Z2808 55) 63),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3973,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1840 98),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z335,Z4055,Z335,Z335⟩,(R u82 Z1113 82),Z2094,Z3460⟩,⟨⟨Z551,Z4153,Z551,Z551⟩,(R (R Z1364 u31 31) u59 59),Z2269,Z3722⟩,⟨Z709,Z1547,Z2664,Z3897⟩⟩,⟨⟨⟨Z139,Z3994,Z139,Z139⟩,Z926,(R Z1900 u97 97),Z3085⟩,⟨⟨(R u104 Z392 104),Z4075,(R u104 Z392 104),(R u104 Z392 104)⟩,Z1199,(R u98 Z2163 98),Z3525⟩,⟨Z604,Z1412,Z2331,Z3764⟩,⟨(R u95 Z753 95),Z1620,(R u55 Z2704 55),Z3916⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4016,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z985 18),(R u55 Z1977 55),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4106,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1226,(R (R Z2219 u111 111) u123 123),Z3614⟩,⟨Z631,Z1452,Z2448,Z3821⟩,⟨Z787,(R u98 Z1735 98),Z2776,Z3936⟩⟩,⟨⟨⟨Z288,Z4035,Z288,Z288⟩,Z1065,(R u104 Z2053 104),Z3328⟩,⟨⟨Z522,Z4127,Z522,Z522⟩,(R u18 Z1303 18),Z2243,Z3654⟩,⟨Z658,Z1509,Z2594,Z3861⟩,⟨Z810,(R Z1794 u97 97),(R u63 (R u55 Z2820 55) 63),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3979,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R u65 Z864 65) 82),Z1866,(R u57 Z2969 57)⟩,⟨⟨Z344,Z4060,Z344,Z344⟩,(R u82 Z1120 82),(R (R Z2115 u97 97) u121 121),Z3465⟩,⟨⟨Z559,Z4158,Z559,Z559⟩,(R u95 Z1373 95),(R (R Z2297 u47 47) u61 61),Z3737⟩,⟨(R Z720 u110 110),(R u127 (R u95 Z1588 95) 127),Z2679,Z3901⟩⟩,⟨⟨⟨Z160,Z3998,Z160,Z160⟩,Z952,(R u34 Z1910 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u104 Z399 104),Z4081,(R u104 Z399 104),(R u104 Z399 104)⟩,Z1210,Z2185,Z3572⟩,⟨Z614,Z1429,Z2337,Z3773⟩,⟨(R u95 Z767 95),(R (R Z1630 u31 31) u64 64),Z2732,Z3921⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4020 u23 23),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1007 82),(R (R Z2010 u111 111) u119 119),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨Z455,Z4112,Z455,Z455⟩,(R u57 Z1239 57),Z2223,Z3618⟩,⟨Z637,(R (R Z1471 u31 31) u61 61),(R (R (R Z2460 u40 40) u47 47) u64 64),Z3830⟩,⟨Z791,Z1746,Z2787,Z3941⟩⟩,⟨⟨⟨Z302,Z4040,Z302,Z302⟩,Z1076,(R u104 Z2057 104),Z3339⟩,⟨⟨Z530,Z4132,Z530,Z530⟩,(R u82 Z1323 82),Z2254,Z3670⟩,⟨Z664,Z1516,Z2623,Z3866⟩,⟨Z815,(R u34 Z1801 34),(R u55 Z2860 55),Z3960⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
