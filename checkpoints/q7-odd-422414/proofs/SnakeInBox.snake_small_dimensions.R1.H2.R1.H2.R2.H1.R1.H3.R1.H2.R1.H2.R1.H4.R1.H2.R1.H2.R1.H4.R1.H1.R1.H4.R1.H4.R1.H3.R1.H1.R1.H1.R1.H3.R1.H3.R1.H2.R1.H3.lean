import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 548871) (lf 8389107765) (lf 61029942616163) (lf 117659421818926)) (node (lf 1286299) (lf 129207314800843) (lf 7449731119) (lf 128657893703776)) (node (lf 15503581351) (lf 102157552558725185994768402) (lf 16712016057) (lf 15503581351)) (node (lf 132503030849681) (lf 4501428942933745811482) (lf 3211625) (lf 132503030849681))) (node (node (lf 1663131) (lf 32989107322912) (lf 66527500754985) (lf 15369453626)) (node (lf 8117414157133615939724) (lf 8707854109071898132620) (lf 1990771) (lf 15436054630)) (node (lf 10994736881380184383522) (lf 16443416787) (lf 68726792364093) (lf 10994736881380184383522)) (node (lf 12416622771) (lf 105181121517887267174711324) (lf 9664225296) (lf 12416622771))) (node (node (lf 13892722831) (lf 47834058006599) (lf 4501501009324950700074) (lf 16643981379)) (node (lf 2214797329) (lf 113813011087502) (lf 133605831098546) (lf 2214797329)) (node (lf 15906218155) (lf 118211661586583) (lf 2040049) (lf 15906218155)) (node (lf 1515577) (lf 6376087631) (lf 113259898847256) (lf 1515577))) (node (node (lf 116560313385109) (lf 15638012103) (lf 68727060930637) (lf 126458199326806)) (node (lf 352291) (lf 114912858284177) (lf 7986896983) (lf 352291)) (node (lf 96218677297294) (lf 123709622509781) (lf 3227973) (lf 96218677297294)) (node (lf 4501284810151336165402) (lf 106993846205060452603936802) (lf 117658213859356) (lf 4501284810151336165402)))) (node (node (node (lf 4765048839) (lf 103916399599773) (lf 4353927054535982596166) (lf 15369355310)) (node (lf 14698127515) (lf 1679437) (lf 508967238281003056) (lf 15033401440)) (node (lf 7046897705) (lf 133605361361107) (lf 8389615723) (lf 7046897705)) (node (lf 1080961228892078224) (lf 120960977617098) (lf 3211631) (lf 1080961228892078224))) (node (node (lf 11611021453) (lf 811075) (lf 108807751456828358694338600) (lf 133053390143546)) (node (lf 10805764239) (lf 61028331806791) (lf 4501537042520553046098) (lf 15704490090)) (node (lf 12550774955) (lf 16443482325) (lf 563017030879117372) (lf 12550774955)) (node (lf 16443187381) (lf 121510733455517) (lf 123154966773776) (lf 16443187381))) (node (node (lf 13892968591) (lf 127007486189767) (lf 130307900334251) (lf 123159127523406)) (node (lf 10805813401) (lf 53331750412361) (lf 68727597867093) (lf 10805813401)) (node (lf 15906218125) (lf 118211594469526) (lf 3162371) (lf 15906218125)) (node (lf 12416622745) (lf 436900847076180048) (lf 15369175064) (lf 12416622745))) (node (node (lf 14429659287) (lf 15638143177) (lf 130307900154029) (lf 136353804124246)) (node (lf 1482921) (lf 132506252353741) (lf 66528440393833) (lf 1482921)) (node (lf 3288719377) (lf 136904298930391) (lf 3260743) (lf 3288719377)) (node (lf 103916399583387) (lf 128658297356515) (lf 126454307012636) (lf 103916399583387)))) (node (node (node (lf 1171597) (lf 516143) (lf 128108608413863) (lf 133052584837166)) (node (lf 14698373275) (lf 7315628109) (lf 16175177937) (lf 16241279077)) (node (lf 12416589993) (lf 133055538430163) (lf 8255332443) (lf 12416589993)) (node (lf 16308936883) (lf 1810525) (lf 3277175) (lf 16308936883))) (node (node (lf 95118293082253) (lf 1679561) (lf 136904835915977) (lf 14362001475)) (node (lf 10738679950) (lf 4058707078566841466894) (lf 134706483716307) (lf 136355683172466)) (node (lf 15772016811) (lf 65426915254355) (lf 1007679) (lf 15772016811)) (node (lf 12416606359) (lf 1008927827197329612) (lf 131951059927056) (lf 12416606359))) (node (node (lf 6493974569610265067656) (lf 126457663258823) (lf 129758144512170) (lf 131955220676686)) (node (lf 15100813465) (lf 62128917192781) (lf 136905641320629) (lf 15100813465)) (node (lf 4058562945784431853582) (lf 66526963769431) (lf 3178789) (lf 4058562945784431853582)) (node (lf 16711622809) (lf 15101305049) (lf 133051108442136) (lf 16711622809))) (node (node (lf 101715094462601) (lf 12175328513094859710530) (lf 7584211047) (lf 126458467762266)) (node (lf 1876149) (lf 132506252353681) (lf 66528440295481) (lf 1876149)) (node (lf 7583703085) (lf 136903762043033) (lf 3162451) (lf 7583703085)) (node (lf 103366643826842) (lf 860261) (lf 136349911810076) (lf 103366643826842)))) (node (node (node (lf 1269903) (lf 34088887451696) (lf 127558852591782) (lf 113262180548666)) (node (lf 121508719763613) (lf 14832771277) (lf 16175145137) (lf 128658296356966)) (node (lf 15637749897) (lf 6241853525) (lf 8255135803) (lf 15637749897)) (node (lf 1482805) (lf 68725718605853) (lf 83572547584016) (lf 1482805))) (node (node (lf 1187983) (lf 1876173) (lf 9150666052578913616040) (lf 15435874371)) (node (lf 2214830105) (lf 114363102478534) (lf 134156727894226) (lf 2214830105)) (node (lf 4094009387) (lf 4353854988144777773078) (lf 909407) (lf 4094009387)) (node (lf 12349489318) (lf 6510338139) (lf 85772107743256) (lf 12349489318))) (node (node (lf 5570224147) (lf 7047094345) (lf 129207784521898) (lf 119861129461846)) (node (lf 123705863938193) (lf 132505178595533) (lf 8121147507) (lf 123705863938193)) (node (lf 792729753094504590) (lf 53332287332377) (lf 3326251) (lf 792729753094504590)) (node (lf 1531963) (lf 15101206689) (lf 95667980976156) (lf 1531963))) (node (node (lf 7969822186296669536392) (lf 13893214411) (lf 7449960527) (lf 136354072559706)) (node (lf 10847144904496058220550) (lf 50033618231379) (lf 545000433883217976) (lf 10847144904496058220550)) (node (lf 97318524526737) (lf 9150593986187843141784) (lf 3162467) (lf 97318524526737)) (node (lf 4094124085) (lf 1908965) (lf 16241279011) (lf 4094124085))))) (node (node (node (node (lf 1161964990027153414) (lf 8389107757) (lf 65427989127267) (lf 119858445107246)) (node (lf 12550643867) (lf 14698537163) (lf 110620845065368920025317422) (lf 131956428636256)) (node (lf 126455515512999) (lf 102158438020455122562727954) (lf 136904835801273) (lf 126455515512999)) (node (lf 1080961229026328744) (lf 4501428942383386017818) (lf 3342697) (lf 1080961229026328744))) (node (node (lf 1663147) (lf 581699) (lf 66528037642313) (lf 126456320278586)) (node (lf 8117414155484147122316) (lf 1695823) (lf 65428794531939) (lf 131957099724906)) (node (lf 102816082665643) (lf 14295916693) (lf 563017031416119388) (lf 102816082665643)) (node (lf 12685058227) (lf 123709890978005) (lf 113259361976336) (lf 12685058227))) (node (node (lf 113811198713999) (lf 56630687948871) (lf 4501501009324950503466) (lf 1015875)) (node (lf 53328528744465) (lf 1712209) (lf 2007157) (lf 53328528744465)) (node (lf 12685025453) (lf 118761685926086) (lf 2040033) (lf 12685025453)) (node (lf 8120639541) (lf 6376054863) (lf 117657945423896) (lf 8120639541))) (node (node (lf 1237015) (lf 13490512009) (lf 110016382146554406048989228) (lf 128657222615126)) (node (lf 811043) (lf 132506252353743) (lf 7986798679) (lf 811043)) (node (lf 1450033) (lf 136903762043093) (lf 3260741) (lf 1450033)) (node (lf 4501284809600976371738) (lf 106994141352965631956762658) (lf 119857237147676) (lf 4501284809600976371738)))) (node (node (node (lf 110511187435657) (lf 103916332548268) (lf 4353927054535982596134) (lf 126455514972206)) (node (lf 120409073885339) (lf 5436448843) (lf 508967238280806448) (lf 15436914790)) (node (lf 11879653543) (lf 133605361377491) (lf 8389615707) (lf 11879653543)) (node (lf 1466419) (lf 120960977617050) (lf 3285391) (lf 1466419))) (node (node (lf 13758505101) (lf 598083) (lf 136905372803303) (lf 136351925076026)) (node (lf 10403111055) (lf 4058707078566841499718) (lf 4501537042520553046066) (lf 133057014022256)) (node (lf 129205167038635) (lf 16443416725) (lf 1007735) (lf 129205167038635)) (node (lf 12685058197) (lf 121510733389981) (lf 15369109520) (lf 12685058197))) (node (node (lf 13892968591) (lf 127008023060679) (lf 130307900137643) (lf 15369617486)) (node (lf 10805813393) (lf 62128917192783) (lf 68727597867061) (lf 10805813393)) (node (lf 1433647) (lf 1777753) (lf 3293443) (lf 1433647)) (node (lf 16711622837) (lf 436900847076180000) (lf 126454038577176) (lf 16711622837))) (node (node (lf 1761431) (lf 15638012041) (lf 1067481769849749676) (lf 14362312790)) (node (lf 1876137) (lf 123709085556881) (lf 66528440393817) (lf 1876137)) (node (lf 7583703087) (lf 123709622509721) (lf 3162443) (lf 7583703087)) (node (lf 102816351084699) (lf 133056343867619) (lf 128653330300956) (lf 102816351084699)))) (node (node (node (lf 1269901) (lf 4228341807) (lf 127008828350631) (lf 136351119769646)) (node (lf 14698373275) (lf 14027432139) (lf 16175177905) (lf 16242221170)) (node (lf 11879653513) (lf 133055538446547) (lf 8255332411) (lf 11879653513)) (node (lf 133603213615283) (lf 68725987057755) (lf 3342711) (lf 133603213615283))) (node (node (lf 1171471) (lf 1745097) (lf 136904835915945) (lf 14630469699)) (node (lf 10738647182) (lf 4058707078016750108686) (lf 134706483716275) (lf 16241361010)) (node (lf 15772115115) (lf 65426915254343) (lf 974959) (lf 15772115115)) (node (lf 12416508055) (lf 1008927827197264028) (lf 133050571571216) (lf 12416508055))) (node (node (lf 7674566190327676371080) (lf 126458200129735) (lf 1062978719843958954) (lf 133054732320846)) (node (lf 15100813457) (lf 62128917192777) (lf 134706483601589) (lf 15100813457)) (node (lf 4058562945784431820814) (lf 53332287348761) (lf 3309861) (lf 4058562945784431820814)) (node (lf 136901614280857) (lf 15101305041) (lf 136349643374616) (lf 136901614280857))) (node (node (lf 119307280507017) (lf 12175328519691929477186) (lf 7584211023) (lf 128657491050586)) (node (lf 125356406571176) (lf 8855378520966094717072) (lf 66527500640313) (lf 125356406571176)) (node (lf 3288670225) (lf 123709622493337) (lf 3277139) (lf 3288670225)) (node (lf 103366643761306) (lf 893029) (lf 10469998620) (lf 103366643761306)))) (node (node (node (lf 1400975) (lf 34088887451680) (lf 127008761233574) (lf 117660227125306)) (node (lf 6936696433977169445004) (lf 15906513101) (lf 132506789224625) (lf 131956831289446)) (node (lf 1400875) (lf 7852499029) (lf 68727732084797) (lf 1400875)) (node (lf 3825639475) (lf 68725987057749) (lf 85771570872336) (lf 3825639475))) (node (node (lf 11745239183) (lf 1876181) (lf 1925227) (lf 15704342595)) (node (lf 53328528777241) (lf 936862535504150670) (lf 134156727894194) (lf 53328528777241)) (node (lf 7315365933) (lf 4353854988144777674774) (lf 909375) (lf 7315365933)) (node (lf 12349489302) (lf 6510338135) (lf 95667712540696) (lf 12349489302))) (node (node (lf 3422773267) (lf 7047159881) (lf 1941613) (lf 123159664394326)) (node (lf 123705863905425) (lf 114912858316945) (lf 8121147495) (lf 123705863905425)) (node (lf 96768768688294) (lf 66526963769417) (lf 3350935) (lf 96768768688294)) (node (lf 67624059232299) (lf 1013430876934635680) (lf 102265050841116) (lf 67624059232299))) (node (node (lf 1269787) (lf 129207314784459) (lf 7449960495) (lf 14630748250)) (node (lf 11745435815) (lf 63227757764691) (lf 545000433077911608) (lf 11745435815)) (node (lf 132503030849709) (lf 1794139) (lf 3228003) (lf 132503030849709)) (node (lf 4094124061) (lf 1941733) (lf 102266258800686) (lf 4094124061))))) (node (node (node (node (lf 2617368583) (lf 8389107741) (lf 65427989127207) (lf 123156980039726)) (node (lf 14698127515) (lf 15772278987) (lf 1974385) (lf 133055940280416)) (node (lf 1384489) (lf 120410953392339) (lf 1121530463204868280) (lf 1384489)) (node (lf 1080961229026328720) (lf 121510733439179) (lf 3244397) (lf 1080961229026328720))) (node (node (lf 909820593553129612) (lf 614467) (lf 66528037642281) (lf 128655343566906)) (node (lf 10805797015) (lf 61028331806795) (lf 65428794531891) (lf 133056611369066)) (node (lf 11745468587) (lf 14832836821) (lf 563017031416119356) (lf 11745468587)) (node (lf 16443154611) (lf 123709890977997) (lf 117657408552976) (lf 16443154611))) (node (node (lf 1433743) (lf 98531217821732469624815622) (lf 4501501008774590709802) (lf 117661569302606)) (node (lf 6509830169) (lf 53331750412365) (lf 68727597867123) (lf 6509830169)) (node (lf 15906250925) (lf 118761685926038) (lf 1974497) (lf 15906250925)) (node (lf 8120639529) (lf 1843297) (lf 119856968712216) (lf 8120639529))) (node (node (lf 1253527) (lf 14564335817) (lf 132507057873101) (lf 131955757547606)) (node (lf 10773348927599370633250) (lf 123709085573265) (lf 13798705064518622167126) (lf 10773348927599370633250)) (node (lf 3288719405) (lf 119311441764505) (lf 3293509) (lf 3288719405)) (node (lf 103916399648939) (lf 106994141370980030466244642) (lf 123155772080156) (lf 103916399648939)))) (node (node (node (lf 109962438246537) (lf 103915929829532) (lf 4353927053985891008550) (lf 128654538260526)) (node (lf 1532059) (lf 7315497035) (lf 508967238012370992) (lf 15705350250)) (node (lf 12416524455) (lf 119861130461395) (lf 8389615675) (lf 12416524455)) (node (lf 63225878454323) (lf 120960977551514) (lf 3309941) (lf 63225878454323))) (node (node (lf 11611119757) (lf 630851) (lf 132506789404873) (lf 12483264570)) (node (lf 87971266216078) (lf 3468348217263261270030) (lf 4501537042520552914994) (lf 136355548954736)) (node (lf 12550791339) (lf 9003002018649834406036) (lf 1007727) (lf 12550791339)) (node (lf 16443220149) (lf 123709890928797) (lf 126453501706256) (lf 16443220149))) (node (node (lf 1187857) (lf 127008023109831) (lf 129207851638955) (lf 126457662455886)) (node (lf 15100813469) (lf 53331750412305) (lf 112434528969722038816768052) (lf 15100813469)) (node (lf 61026184060971) (lf 53332287348821) (lf 3326211) (lf 61026184060971)) (node (lf 12416524441) (lf 436900847076114464) (lf 128653061865496) (lf 12416524441))) (node (node (lf 1253401) (lf 1663051) (lf 1080994217999302828) (lf 123159932829786)) (node (lf 1482925) (lf 132505178579089) (lf 66528440393785) (lf 1482925)) (node (lf 62125695688721) (lf 136903762043081) (lf 3195211) (lf 62125695688721)) (node (lf 846779546229620890) (lf 133056612303075) (lf 131951865233436) (lf 846779546229620890)))) (node (node (node (lf 1400973) (lf 4228358201) (lf 127558852821190) (lf 11677958190)) (node (lf 1286173) (lf 14832738507) (lf 132507057660081) (lf 16644874360)) (node (lf 15637815465) (lf 1744981) (lf 8255266907) (lf 15637815465)) (node (lf 16308986035) (lf 53332555816989) (lf 3187075) (lf 16308986035))) (node (node (lf 43433863553039) (lf 1876169) (lf 8855486620552901755048) (lf 15033172035)) (node (lf 10335993998) (lf 114912858300615) (lf 134706483585203) (lf 16644014200)) (node (lf 1053944579064430763) (lf 4353854988144777773126) (lf 974943) (lf 1053944579064430763)) (node (lf 12013854871) (lf 995415378645057692) (lf 136349106503696) (lf 12013854871))) (node (node (lf 7674638247921714299016) (lf 1646665) (lf 129758144315562) (lf 136353267253326)) (node (lf 88521223381137) (lf 62128917192721) (lf 1103514964915290292) (lf 88521223381137)) (node (lf 97318524510375) (lf 66526426882073) (lf 3326245) (lf 97318524510375)) (node (lf 136901614182553) (lf 15101304993) (lf 10201563160) (lf 136901614182553))) (node (node (lf 119309428072601) (lf 120410416455883) (lf 7584210991) (lf 131956025983066)) (node (lf 1368103) (lf 8855446076609772716176) (lf 545000433883349080) (lf 1368103)) (node (lf 7583703081) (lf 123709622395033) (lf 3244381) (lf 7583703081)) (node (lf 102816283967642) (lf 958565) (lf 548899) (lf 102816283967642)))) (node (node (node (lf 1663119) (lf 34088887386144) (lf 1908841) (lf 119859250413626)) (node (lf 8117288054694580748428) (lf 15906611405) (lf 16174948529) (lf 133056342933606)) (node (lf 58827831894059) (lf 14564368595) (lf 68727732019293) (lf 58827831894059)) (node (lf 4094107701) (lf 68725987057741) (lf 95667175669776) (lf 4094107701))) (node (node (lf 13892722831) (lf 125358554317000) (lf 61030211084387) (lf 16107044931)) (node (lf 2214830097) (lf 114363102478478) (lf 134156727763122) (lf 2214830097)) (node (lf 11879686315) (lf 4353854987594686316566) (lf 778303) (lf 11879686315)) (node (lf 12349390998) (lf 6510338127) (lf 102264782405656) (lf 12349390998))) (node (node (lf 5570453523) (lf 14027399367) (lf 68727060930667) (lf 14362124374)) (node (lf 1008894837687255184) (lf 123709085573321) (lf 8121147479) (lf 1008894837687255184)) (node (lf 96768768688270) (lf 53332287234073) (lf 3178821) (lf 96768768688270)) (node (lf 4501284810151336230954) (lf 1859683) (lf 10469531676) (lf 4501284810151336230954))) (node (node (lf 50031738724379) (lf 14698520779) (lf 7449927759) (lf 15369764960)) (node (lf 127005338443943) (lf 63228026216531) (lf 16712114409) (lf 127005338443943)) (node (lf 97318524493969) (lf 4501428942933745877066) (lf 3309923) (lf 97318524493969)) (node (lf 8389107771) (lf 2007269) (lf 11677491246) (lf 8389107771))))) (node (node (node (node (lf 4764852231) (lf 103916399665309) (lf 65427854876711) (lf 11677769774)) (node (lf 12550643867) (lf 15772377291) (lf 508967238281003088) (lf 136354475212896)) (node (lf 3825541159) (lf 133605092925651) (lf 8389615731) (lf 3825541159)) (node (lf 1080961229026295952) (lf 121510733439131) (lf 3309933) (lf 1080961229026295952))) (node (node (lf 10537279629) (lf 680003) (lf 108807456308923179341512744) (lf 131953878499386)) (node (lf 10805797007) (lf 52232238784583) (lf 65428660183091) (lf 136355146301546)) (node (lf 129204361732267) (lf 16443449557) (lf 563017031415988284) (lf 129204361732267)) (node (lf 12685090997) (lf 123709890977949) (lf 119856431841296) (lf 12685090997))) (node (node (lf 1695887) (lf 118211393167559) (lf 130307900334283) (lf 119860592590926)) (node (lf 6509830161) (lf 62127843434573) (lf 68727329415253) (lf 6509830161)) (node (lf 15906349229) (lf 118761685827734) (lf 16644964576) (lf 15906349229)) (node (lf 8120639513) (lf 53332555800657) (lf 123155503644696) (lf 8120639513))) (node (node (lf 14429659287) (lf 15638077641) (lf 132507057873069) (lf 133055269191766)) (node (lf 1417385) (lf 132505178595473) (lf 2039929) (lf 1417385)) (node (lf 3288719401) (lf 123709622509769) (lf 3342661) (lf 3288719401)) (node (lf 103916399648923) (lf 133606435250403) (lf 15369207836) (lf 103916399648923)))) (node (node (node (lf 109962438312073) (lf 516155) (lf 128108608643239) (lf 131953073193006)) (node (lf 1794203) (lf 6241787981) (lf 16175177961) (lf 16108003440)) (node (lf 15637749927) (lf 133055269994707) (lf 8255332459) (lf 15637749927)) (node (lf 12550840499) (lf 120410617757850) (lf 3252619) (lf 12550840499))) (node (node (lf 13758603405) (lf 11953940565911115726914) (lf 132506789404841) (lf 13825065027)) (node (lf 10738679958) (lf 4058707078566841499662) (lf 4501537041969656250418) (lf 16107143280)) (node (lf 129205167055019) (lf 1761367) (lf 1007711) (lf 129205167055019)) (node (lf 12416606375) (lf 123709890863261) (lf 128652524994576) (lf 12416606375))) (node (node (lf 114910844690577) (lf 117661570236615) (lf 129758144512202) (lf 128656685744206)) (node (lf 10805780625) (lf 62127843434513) (lf 136905641320661) (lf 10805780625)) (node (lf 4058562945784431853606) (lf 53332287348809) (lf 3350935) (lf 4058562945784431853606)) (node (lf 16711622825) (lf 436900846807679008) (lf 131951596797976) (lf 16711622825))) (node (node (lf 101715094462613) (lf 58829979639883) (lf 7584211051) (lf 15369715802)) (node (lf 1876141) (lf 132505178546321) (lf 66528440295513) (lf 1876141)) (node (lf 3288702993) (lf 119311441666201) (lf 3244363) (lf 3288702993)) (node (lf 103366643826858) (lf 827491) (lf 133051376877596) (lf 103366643826858)))) (node (node (node (lf 1663117) (lf 4228259873) (lf 127558852821158) (lf 12482797626)) (node (lf 33537319477275) (lf 15906480331) (lf 16175145169) (lf 1876092)) (node (lf 15637881001) (lf 6241820755) (lf 8255266875) (lf 15637881001)) (node (lf 133053390684339) (lf 68725718605909) (lf 3219847) (lf 133053390684339))) (node (node (lf 43433863536647) (lf 1745101) (lf 9150634525732254580904) (lf 827459)) (node (lf 1318945) (lf 114912858300559) (lf 133605898215603) (lf 1318945)) (node (lf 1417261) (lf 3468384250458863616022) (lf 974911) (lf 1417261)) (node (lf 101167016493206) (lf 1008927826794610844) (lf 9664692240) (lf 101167016493206))) (node (node (lf 7674638256168252850316) (lf 5973352521) (lf 1062978719843958954) (lf 13825441870)) (node (lf 123705863938201) (lf 123709085573325) (lf 1117027413064843444) (lf 123705863938201)) (node (lf 97318524477583) (lf 66526963769429) (lf 3162407) (lf 97318524477583)) (node (lf 1116994424494424216) (lf 15101272225) (lf 10469269532) (lf 1116994424494424216))) (node (node (lf 7969822190145161576596) (lf 129206509478091) (lf 7449960551) (lf 133055537627226)) (node (lf 10846892702916925472774) (lf 1728595) (lf 545000433883349048) (lf 10846892702916925472774)) (node (lf 7583703057) (lf 136903761928345) (lf 3318163) (lf 7583703057)) (node (lf 1548349) (lf 1876195) (lf 14362001443) (lf 1548349)))) (node (node (node (lf 1400987) (lf 34088618950688) (lf 66528037642343) (lf 123157785346106)) (node (lf 8117414157133615939732) (lf 15906480269) (lf 1085497268139327664) (lf 136354877866086)) (node (lf 10994736874783114616866) (lf 14832804051) (lf 68727731888189) (lf 10994736874783114616866)) (node (lf 7852204085) (lf 68725987057693) (lf 102264245534736) (lf 7852204085))) (node (node (lf 11745239183) (lf 1630279) (lf 4501501009324950700106) (lf 16241279043)) (node (lf 6509830173) (lf 114363102445710) (lf 1099011914909499570) (lf 6509830173)) (node (lf 12684992683) (lf 119311441748167) (lf 549504033107984446) (lf 12684992683)) (node (lf 11946737814) (lf 6376087639) (lf 10201096216) (lf 11946737814))) (node (node (lf 117108525703317) (lf 14564270279) (lf 68726792478765) (lf 15369683030)) (node (lf 319523) (lf 132505178595529) (lf 7986896999) (lf 319523)) (node (lf 96768768655502) (lf 66526963769369) (lf 3195205) (lf 96768768655502)) (node (lf 4501284810151336230938) (lf 63229100089443) (lf 113260167282716) (lf 4501284810151336230938))) (node (node (lf 50031738707987) (lf 15772262603) (lf 7449927727) (lf 126458870415456)) (node (lf 15503532199) (lf 50033618214931) (lf 16712114361) (lf 15503532199)) (node (lf 132503030849705) (lf 4501428942933745877018) (lf 3342691) (lf 132503030849705)) (node (lf 68723570860061) (lf 1892455) (lf 113261375242286) (lf 68723570860061))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x167235bc30b0685 0xaaa35cc17702d6 0x1aee1658473077a 0x1af623884730c99) (w 0xaf235fc2650479 0x1022360c2c104ba 0x1ae424646c389b6 0x1a6c23a860a8d8b)) (q (w 0x11c423f860e8d8f 0x5a410f46c78d8e 0x1b2e1af85ca8d93 0x19fa366c01b0579) (w 0x87a365c69f0d96 0xf9c20a46cf82ee 0xdbe1b7823c8da3 0x1b4e20f84db09e9))) (q (q (w 0x123236ac1c7043d 0x146429f46d782ee 0x1b6e08681ba8db3 0xe2236ec4710a7d) (w 0x7040dd46df8502 0x1b8e08784388dc3 0x1afa372c30b0711 0x9e411e46e78526)) (q (w 0xb8411e46e9848e 0x8fc19a46eb85b6 0xb0436082528ddb 0x1bc609781608ddf) (w 0x87a379c1950375 0x7ec2f646f582d6 0x1be61a884f88def 0x1bee28a85170c39)))) (q (q (q (w 0x1bf626d84dd0cc1 0x1bfe23784770d35 0x1c061dc83bb0cb1 0x1bf434f84e30cd1) (w 0x196c1df866c8dfb 0x137430047018e02 0x45c0dc47038c26 0x1b12382c0ff0832)) (q (w 0x4740a846c5883e 0x84410785fa8e0f 0x196412686708e13 0x1c3606980b28e17) (w 0x12e2387c06b0169 0x1c461838345064e 0x1c4e1308411086d 0x135a38ac1fd0431))) (q (q (w 0x9941a347178352 0x107c27d471984ba 0x57400e84548e37 0x49c0bd84670e3b) (w 0x177c14085ea8e3f 0x40420b47218bc6 0x1c9603380b28e47 0x1c9e3008067015d)) (q (w 0x2c2394c065015d 0x83c10e472b8096 0x1874285862c8e5b 0x21c044861c8e5f) (w 0x1cce12682b88e63 0x191a1b7c36506dd 0x196239ac6030096 0x191a39bc3c10786))))) (q (q (q (q (w 0x11c3244739808e 0xef41e1865a8e77 0x18041dd86048e7b 0x1d0616b823c8e7f) (w 0xf041e1808f0cb1 0x19f41dc866e8e87 0x1a241dc867a8e8b 0x19ac26e86b48e8f)) (q (w 0x1d2e092815c8e93 0x1a1a3a6c101037d 0x2c23a7c65b09ba 0x1d4e0468751808e) (w 0x149a3aac04b02b9 0x197c07947578a0e 0x1d6e2ae822e8eb3 0x18aa3aec69701e5))) (q (q (w 0x15523afc61b09ba 0x5822a7c0e50a9e 0x640b045558092 0x48c0f981ef035e) (w 0x1d8e141838c8ec3 0x12ea3b2c0450161 0x1da61fb876787fa 0x1dae0f8801f03dd)) (q (w 0x2c43b6c01b03e9 0x24405a476f811a 0x187c1dd861a8ee3 0x1dd609686048ee7) (w 0x1dde02380450bfd 0x2d23bcc12f02b5 0x1df6046877b808a 0x11423bfc04b0169)))) (q (q (q (w 0xeec1e6478187ce 0x1e1612682be8f07 0x1e1e332842b0cc1 0x1e26305842b0c1d) (w 0x1e2e15f801d0571 0x1bec31285190ce5 0x1e3614183888df7 0x8c3c7c10102c1)) (q (w 0xafc15e82530f23 0x7ec2f947938092 0x141c29f479583fa 0x188c0fd85e88f2f) (w 0x1e6e09681608f33 0x1e762ec82050c29 0x1e7e322847d0cc1 0x1e861fb83fd0971))) (q (q (w 0x1243d1c12d02b9 0x11dc23886a28f4b 0x138c26f86668f4f 0x1a8c23d860e8f53) (w 0x11d4237860c8f57 0x11541f647ab8f56 0xd4430947ad8042 0x11ec34047af8c02)) (q (w 0x1a241cc866c8f63 0x51c22a47b38bca 0xa6c23647b5827e 0x8dc17a47b787f6) (w 0x131427c47b98466 0x1ef6102821a8f77 0x1efe0ff811d03c1 0x1f0605b853d0d91)))))) (q (q (q (q (q (w 0x2ba3e1c41f090d 0x1f1e03387c58192 0x12a23e4c0990419 0x117429147cb85ee) (w 0x6840d381f08f9b 0x1f4604880b08f9f 0x1f4e32483c10cd9 0x1d5a2a4c5950a91)) (q (w 0x131429347d583fe 0x1f6622e85288faf 0xeda3edc4c50959 0xef434447dd863e) (w 0x2441c547df8cae 0xee41de86468fc3 0x8c0fa47d38fa6 0x1f961cf85268fc7))) (q (q (w 0x148a3f3c2df0479 0xfdc1f547e98722 0x7c010845887d7 0x6c00e84588fd7) (w 0x19241dd86448fdb 0x1fc60fd821a8fdf 0x1fce20f82d50919 0x2c23fac45b0915)) (q (w 0x23c1c747f78036 0x1fbe39e87ee8ff3 0x1fee09f814302b9 0x5823fec10b02b9) (w 0x1f2c1c547ff803e 0x18641de861e9003 0x1cec1dc87389007 0x15c239cc7d30546)))) (q (q (q (w 0x20162ae85718b2a 0xe3a2b5c5950ad5 0x14f436748078502 0x183c0b485b08d9f) (w 0x202e0a5816b1013 0x1c6a404c6b91011 0x23c1c6480d8a6a 0x204635c848a901f)) (q (w 0xd1412383610479 0x91c1a348138692 0x205e185838e902b 0x2ba40cc45d0915) (w 0x1b6c081481b87ae 0x207612682c08db7 0x8f240fc0190579 0xe941c44821874a))) (q (q (w 0x209620f84f69047 0x209e0ae801f0161 0xd14414c3250479 0xaf2415c2990e32) (w 0x7c0ae482d8096 0x20c61ec80b2905f 0x622419c08f0169 0xd9c11e483581da)) (q (w 0x1314254483786c2 0x20ee07381d69073 0x208241ec2950715 0x131427b48218746) (w 0x61c0738184907f 0x61e1ea80b0830b 0x21061c480210715 0x841c448438616))))) (q (q (q (q (w 0x211e1ec80b0908b 0x21260c380210579 0x582425c41f0911 0xa1c1c7484d8262) (w 0x21461ee843e909f 0x1d02429c45d090d 0x10415d474185ba 0x12c16042bb85ca)) (q (w 0x215e17182b890ab 0x6fa42cc10d0205 0x15242ae485b8db6 0x135a2a4c22f0006) (w 0xf0433c485d835a 0xe4058485f8caa 0x17041e085c490c3 0x21960ca81be90c7))) (q (q (w 0x1cdc32383bf0c89 0x21a60b6815290cf 0x122a435c19503e9 0xf0c2d1486d859e) (w 0xf0c300486f8b4a 0xf0c32848718bfe 0xefc30e48738cca 0xefc30148758c36)) (q (w 0xefc2e248778c02 0xe6429448798b86 0x19941df867490f7 0xe406980b090fb) (w 0x22060d6820c90ff 0x18121f4c3f707d1 0x93a441c5ff077a 0xb541e7488584be)))) (q (q (q (w 0x222601082c0910f 0x12e2445c30b0689 0xc241c5888d8652 0x22460fd872c911f) (w 0x1d04449c2810571 0xf9c30582430bfe 0x202244ac23f0c12 0xe3a44bc16302ba)) (q (w 0x654260483d907a 0x226e20983ea9133 0x14fa44ec4d90a7d 0xbf41bf489f8772) (w 0xa7423548a18a32 0x228e04881f088d7 0x2441c7844d03e9 0x11cc16582ae889b))) (q (q (w 0x11bc22e843e914b 0x98c007443f8a12 0xbfc17c854884c7 0xdd41b9823c85f3) (w 0x1526137844485ff 0x229e0d281ad03dd 0x22a620f835f09f5 0xe02455c24d0691)) (q (w 0x582456c50b0726 0x8440f47fd8ffa 0x22be0e384fa903f 0x2ca458c4db0a7d) (w 0x1bba459c041019e 0x10406780b10042 0x22de0ca84ba916b 0x121a45cc0850161))))))) (q (q (q (q (q (q (w 0x142c29148bb8596 0x33c05648bd8726 0x18c19d48bf8072 0x230e0fb81f29183) (w 0x2ec462c0810bb1 0x23262858614918f 0x105a465c13310d5 0xf2a466c0ff085e)) (q (w 0xb341e748cf8726 0x234e1c883ca91a3 0x176246ac2cd0b39 0x14941cc81f70146) (w 0x90c19d48d78a46 0x236e1c9852291b3 0x14fa46ec39f0795 0x238630588df88fa))) (q (q (w 0x1852471c3930c29 0x239646484c311b6 0x14fa2b3c567045d 0x39c21a48e78a1a) (w 0x6c4282854108da 0x133c1b184bd068a 0x1b4c30748e9846e 0x23ae03583448da7)) (q (w 0x71c45448ed864e 0x12441b2860f0b76 0x11c03582bd068a 0x1b0a454c60b09b6) (w 0x183c36388ef883e 0xd0c11f854511e3 0x23ce3058609106e 0x181247ac0690b75)))) (q (q (q (w 0x12e41ee88f31152 0x1824474861311da 0x23c430548a9846e 0x23b602380b491d3) (w 0x31410d48f1811a 0xb0c1e648f383fa 0x23e62a288e891ef 0x150c01e854105e9)) (q (w 0x94c15c82c1046e 0x23f61c983c891f7 0x1b1c3e148ff8c2a 0xb0c47f47c38c1e) (w 0x94c15c87af11ff 0x215c3e1490191f6 0x23ec30989010c0a 0x21dc12982b90586))) (q (q (w 0x180c305845b1152 0x215e03583488f87 0x14fa454c50b0a7d 0x182c23e88fb8e12) (w 0x138c2fd85190782 0x1812480c1950c16 0x240425e49038a86 0x65447d4901899e)) (q (w 0x1854483c50b120b 0x138c23e88e5097a 0x2426300845b0782 0x23e2485c41f0811) (w 0x1022486c4b907ba 0x50422c840987ba 0x1824307846d083e 0x17fc23e8545046e))))) (q (q (q (q (w 0x244623e890a921f 0x184c12184e3121d 0x180448089090c0a 0x1f0c2ff825110ae) (w 0x23a23e1c60b0c06 0x1fe43e1490187ba 0xd0c14282508f87 0x8428588d69213)) (q (w 0x116c30188d7802e 0x1854194832b0986 0x1f0c14384470972 0x1b4e369860a888f) (w 0x2c23e1c0b70161 0x1f40ef490f803a 0x3141e5491383fe 0x245e0e88504922b))) (q (q (w 0x184a48cc2c30791 0x23bc309491b8a86 0x142c26188da923b 0x1514363890491b7) (w 0x248605f83ca923f 0x121a491c8e70bf5 0x7bc2fd49258586 0x11b446680f2924f)) (q (w 0x1162494c3e70282 0x8dc22d892911ae 0xcac26984c30c12 0xf9c25c86150652) (w 0xa1412744d3888e 0x180a46bc459082a 0x211444744d389a6 0xf9c25c832909a6)))) (q (q (q (w 0x9441a14447888e 0x2116261852289a7 0xae2494c0410b39 0x11c15e492b84a6) (w 0x24be1288856925b 0x24bc30084e311f5 0x1b1c3058195125a 0x12f2497c3b90a16)) (q (w 0xa5c22d892f108a 0xe4c28584650536 0x1824223823d0c2a 0x24be165848a908b) (w 0x121a498c34b0791 0x150c48e4933883a 0x183c00d845907ba 0xaf411f86c70c16))) (q (q (w 0x136c482491d8572 0x1b1c30585430c26 0x17fc1e086150a16 0xa6c4228605123a) (w 0x182411e829708ca 0x40c0dc491d888e 0x135c49bc0e9126b 0x12f42a189398e2e)) (q (w 0x18143048447123a 0xe243014845908a 0x8f414e8297108a 0x105a422c609088e) (w 0x24ee219891d81fe 0x13040d280f309ae 0x11a442283e70972 0x111e3048447047a)))))) (q (q (q (q (q (w 0x46c10781fd03b9 0x12dc0ca84590bf6 0x249a234c4470316 0x112429481f703fa) (w 0xe4c23488db0976 0x181422d86150a16 0xe4c1dc891888d3 0x25c04f85d8908b)) (q (w 0x25e05b81f700f6 0x1c2246dc2430669 0xee41be4927832a 0x142c1c9837c927b) (w 0xee4234826d0c2a 0x11a6302844705ee 0x116249fc3bb0669 0xa741c684b1003e))) (q (q (w 0x1824184823d052e 0x245c22384690c06 0x10741a985bb0696 0x90c17b893f090e) (w 0xa6c49585ff0596 0x183c3638605052e 0x1824184823d08ca 0x180c185860109c6)) (q (w 0x116c305844708d2 0x143404885fa922f 0x22ec49585fe927f 0x1b1c48b8613083e) (w 0xa5c232829b0c1e 0x180c1858309047a 0x116c304860508d2 0x150c234c60b088e)))) (q (q (q (w 0xf435c84889177 0x22bc2dd4917857a 0x16ea4a0c34b06d6 0x9441a3494381b6) (w 0x245c4a0806b128b 0x183c20f86c709b6 0x16542ae49178c16 0xcd22aec22f0af2)) (q (w 0x121a4a0c24309b6 0x16ec06d859d059e 0x25041a5835507b6 0x180449585ff10e2) (w 0xa5c14e829b122e 0x11a422382f708b6 0x184c307841f0d8e 0x24aa48bc60b1176))) (q (q (w 0x111c11e8307050a 0xdf24a0c609122e 0x11641cc894784da 0x244406b83dd0bb2) (w 0x90c19a83550b76 0x142c0a089410bfe 0x136c1ed861508da 0xc1c43b86010c1e)) (q (w 0xc7418f83090c06 0x184c48b8609047a 0xbdc30584691176 0x1b1c20f8925088e) (w 0x22ec309845b0c1e 0x11a623485450c16 0xf2a45dc1110379 0x6bc28249118f5e))))) (q (q (q (q (w 0x249616583c8922f 0xdf40a0826d08b1 0x12ea4a0c23708da 0xe324a4c4d10322) (w 0x22f4301894b803e 0x185414b829d08b2 0x18242618321047a 0x11a41f3844708b6)) (q (w 0x105c19f8916917b 0xb2c243841d082a 0xa6c39985ff08e6 0x182411e830d052e) (w 0xf9c45e84bb08b6 0xe4c4a0844708d2 0x18241bd83b90a16 0x11a41f3844705ee))) (q (q (w 0x252c22c48bd8c1e 0x8f414b829d122f 0x180c1f389418612 0x111c30a8469117a) (w 0x8ba45ec9030c12 0x13bc24345618ac2 0x50421c88d69297 0x93c20a48d781ce)) (q (w 0x1054371841a929b 0xdec18684468dc7 0x6c00f80b4929f 0xd0411e829708b2) (w 0xf9c2238609060e 0xf9c371894f12a3 0x253e45e84690c12 0x253c11b88d708d9)))) (q (q (q (w 0x18241f386e312a2 0x180a45ec8bd08d2 0x111c30488bd1282 0x116245ec46907ce) (w 0xf9c46bc2850d9a 0x10bc0c880f29283 0x21124a7c3e7129a 0x15144a086050f5e)) (q (w 0x12ec2a0894f0c2a 0xc2418383210c06 0x22f42338465047a 0x11a41f384470c12) (w 0x142c1c9893c888f 0xb2c49884d288d3 0x22f61dc88fc908b 0x22f247ec0c5079d))) (q (q (w 0x23fc15e48bd8596 0x9dc22a83b90036 0x24c61dc88a891ff 0x111c47f834b11d5) (w 0x183c45e85fe91ff 0x23fc30a84d30696 0x211245ec609047a 0xa6440f85ff1106)) (q (w 0x20f413d83890722 0x8f41e288bd0c06 0x2116481860f0c12 0x22f616583bb0791) (w 0x24aa47fc93f0a7d 0x24f611e874104ee 0x208a49fc6c70a7d 0x31c3c1482384f6)))))))) (q (q (q (q (q (q (q (w 0x24ac16182db0b3a 0x10d23c1c60104ee 0x249c0dd4941821e 0xd4c2dd81d100ca) (w 0x1e0c2ff853f117a 0x182c271860f0d8e 0x142c1c986010776 0x253e04887088f07)) (q (w 0x23fc304823d107a 0xeec30584e30d8e 0x182411e883d0c02 0x182411e87830c06) (w 0x64425e4783908a 0x1e0c481484589a2 0x7c41e47838c2a 0x25462b2822e91ff))) (q (q (w 0x12e426081a509ad 0x2556474861292a7 0x255e304895307ba 0x1e0c4ab823f10ad) (w 0x9dc48c892a90af 0x1ebc1c989250bfe 0x1b0a4abc601077e 0x181449e85ff0486)) (q (w 0x107c363823d12ae 0xf74305860f0c26 0x1804304878312a6 0x1ebc49246c390ae) (w 0x24ac30285ff10e2 0xe241c88299074a 0x215c361860304f6 0x1e0c3078609047a)))) (q (q (q (w 0x71c05c821a8d87 0x1b0e36186148f07 0x215e0ca89390979 0x24a249cc5410d85) (w 0x1b3422a4929818e 0x9dc49ec2d90d9b 0x1b0c304823d088e 0x2fc462872692af)) (q (w 0x227a462c32f016e 0x215c384489f88fa 0x18144ab85ff113e 0x182c30984db0a16) (w 0x1b0c2a286091272 0xe4c1e646c38c2a 0x111c47f845490af 0x180c304823d04f6))) (q (q (w 0x201411746c38d86 0x23fe1b188ea900b 0x241a49cc0c70799 0x21dc2a086150d8e) (w 0x182c30084e306f6 0x1b0c26784bd11fe 0x241e049838e91ff 0x242422a801f071d)) (q (w 0x7ac491495786c6 0x1aea491c455071e 0x9b414085ff0486 0x249c30a892312b3) (w 0xeec27184cf097a 0x183c36389570c02 0x180c2a185410c0a 0x1b0c305844711fe))))) (q (q (q (q (w 0x146403e838091ff 0x256e484844e92af 0x13d245ec3931179 0x1184243495d86aa) (w 0x21c41b084d288c3 0x249c44f495f9106 0x136c12188f90c0a 0x142c300860b0c26)) (q (w 0x182c26d891e913f 0x1ddc05848f98a16 0xb0c495491f8106 0x115408d81dc92c3) (w 0x26409981f292c7 0x258a48fc083123e 0x247c2fd81fd050a 0x17fc0c584470766))) (q (q (w 0x2fc46743b3924e 0x314467491f8bb2 0x247c02f89658b76 0x18143d783b3065a) (w 0x8dc285889f11f2 0xdec47f86130d86 0x185425c83dd097a 0xece011844e865b)) (q (w 0x234057491f88a2 0x1c24068806512cf 0x25a44ae85ba92d3 0x183c363841f0a7e) (w 0x23fc30984db0a8a 0x185428584c30c16 0x118c09d852692bb 0x8bc2b285770b0e)))) (q (q (q (w 0x22f41e482c9058a 0x10ec30385fd0bfe 0x149a2b2c3930a16 0x142c1e588ad012e) (w 0x9b44b040978726 0x15941c980970792 0x257430287af11ca 0x130c19583290c2a)) (q (w 0x23fc3618315065a 0x31c46740978c02 0x18141bc88b50b3a 0x184c44f85ff11f2) (w 0x12f41ee86150696 0x1b0c04b83270972 0x12cc4ad409791fe 0xcac48084c08657))) (q (q (w 0xd841a1823f121a 0x184c36184470a8a 0xd7c1e4432b91fe 0xaf416180670b76) (w 0xd1448484550036 0x23fc309844709a6 0x2592196c32b0c0a 0x1824196834b06de)) (q (w 0x18141c986c3046e 0x23d204bc0970656 0x25c30a432b838e 0x11f41438922812f) (w 0x17ea196c60309b6 0x1e7429681eb12c6 0xea422a8923071e 0xcb42ff86df0502)))))) (q (q (q (q (q (w 0x12f40c58615124e 0x184c26d86c3088e 0x25c301860b11fe 0x143422685fa83d7) (w 0x111c196853f0982 0x185447f861309b6 0x180c4a7860b08fa 0xe2c36f85ff012e)) (q (w 0x180c36181eb0652 0xa1c1c44097812e 0x1b7c1d1860483d7 0xcb630088770776) (w 0x7c00d88470579 0xcb41b0890908aa 0xa043fc432d92be 0xcb430283b90c06))) (q (q (w 0x1b0c223809712be 0xcb61c883cc812f 0xd0a1bcc959071d 0xf9c1d944d3849a) (w 0x111c04b83b38f02 0x159600c80b2812f 0x71c10d46c3815e 0x227e11f82b0908f)) (q (w 0x16ec457c355115d 0x184c307841f12d2 0x22d627185430a8a 0x151449f48bd8c16) (w 0x21dc305860109c6 0x22f430a86030a16 0xff426a48bd8c02 0x1c4e1fc871289ab)))) (q (q (q (w 0x135a38bc3fd0e2d 0xfe421a44d787fa 0x10e61fc8438886b 0x10da236c3fb08d9) (w 0xca442e443787f2 0x47e070811e90bb 0x912213c3f1084d 0x89413942458446)) (q (w 0x9c6112827084e7 0x10a2070c0e10241 0xfd4266412187e2 0x3de06f80f68853) (w 0xc0a231c3f308c5 0x89c1804303844e 0x37e06f80f88603 0xf8207cc0e307c5))) (q (q (w 0x38c1f243e181c6 0xf8e022884c81c7 0x1c521f2c3b91159 0x14343df44cd841e) (w 0x1efe02388488e2b 0xcea362c4710d89 0x142c1be48498776 0x22b61de83ce909b)) (q (w 0xbe2467c3b9119d 0x11c424342f9844e 0x23d61dc837e91cb 0x252a479c20f11e5) (w 0x152c00148f98a66 0xe2a680028a97 0x3922a6c55101c9 0x157c11740e58aa6))))) (q (q (q (q (w 0x8be2b1822e8aa3 0x1392241c5890905 0x164c27245538b22 0x157e2ca857889cb) (w 0x15b22abc5950aad 0x165c2a845638b2e 0x15b62c7857a8aa3 0x15a22b0c58f0ac1)) (q (w 0x162c11745698b16 0x152e2bb854a845f 0x15622bbc57712a1 0x156c00145598ab6) (w 0x3e611480f88007 0x38a1f0c22907c1 0xfbc07c40e38452 0xf861f783e081f3))) (q (q (w 0xfb2071c3ef01c5 0x43c38943ed87ee 0x156e1fe885c87df 0x2292109c2130e29) (w 0x7c3d64579877a 0x16261df88a08af7 0x8f418383091179 0x18022c5c609012e)) (q (w 0x1ac42d458f916a 0x163e30589270b1e 0xba42ff82770d99 0xba630586c708fa) (w 0x17fc16b82771259 0xbac36245918782 0x8fc15c45938586 0x184c28588b08b2b)))) (q (q (q (w 0x163c30585430c2a 0x162c2c8844705d2 0x150c4aa42e98c06 0x9ec22783dd0a8a) (w 0x9ec300844f112a 0x25c22382e90616 0xeca174c58b046e 0x16ea174c2e9088e)) (q (w 0x11dc29f458b81a2 0x1c4419584f68b23 0x107c26d853f10ee 0x183c30984c3124e) (w 0x15142a184c10972 0x8f4305847707d2 0x183430185150c12 0x241425d459785d2))) (q (q (w 0xc84300887709c6 0x180c28a8597060e 0x1834305847707d2 0x165e304823d05d2) (w 0x165c18483a31081 0x14fa2cbc609047a 0x9bc1be46c58a2a 0x156e2ad876a8e23)) (q (w 0xaf2389c1fd0e59 0x17fc16b804704f2 0x184c2c788b10782 0x11dc30185150a86) (w 0x165c174860d0c16 0x253c13e838c8b1f 0x1eb613a892a8e2b 0x1c543d688710a7d))))))) (q (q (q (q (q (q (w 0x142418584db0b26 0x18544a9860f0c26 0x163c1d285450a86 0xfa43048597046e) (w 0xba4306860b08ee 0x164e18f888c8b1f 0x165e25d83210981 0x14fa3d6c7ab0a7d)) (q (w 0x134c2ff485d88f2 0x2286381853e911b 0x2296306843f0c1d 0x1b163d586c50c19) (w 0xf0418388410c05 0x21da45ac5ff10e2 0x14a245ec309060e 0xe441d688ff8f3a))) (q (q (w 0x185422e85091213 0x183421f8614921b 0x24142cb49238c1e 0x1c0c49183dd1297) (w 0x183430a85090f56 0x180c13788eb12a3 0x17fc48685431082 0x182411e85450c1e)) (q (w 0x10fa4aac2e90c1a 0x2566306860f07ba 0x180c381826f1296 0x1eac2a18309060e) (w 0x15142ff86150a12 0x25424a5c2e90c1a 0x2554301836104de 0x17fc486894b1082)))) (q (q (q (w 0x182411e82e90c1a 0x252e2a2860f0a86 0x2042484c9090c29 0x6fa4a8c2c305ca) (w 0xae415e84130152 0x248c136895107b6 0x1eac49384c107ba 0x183c306861508ba)) (q (w 0x134c381853f0153 0x1424307845d1212 0x15143d5860d0c2a 0x241425e49098a86) (w 0x24241b083270e06 0x185428485430f56 0x2c2482c5450c1a 0x9b415e83d9011a))) (q (q (w 0x1c242cb804712b2 0x242630a8545124e 0x248e35c879d0439 0xc1c38189090a7d) (w 0x8f42c7894b120a 0x14242a187ab0c12 0x1514174860d0c2a 0x183448688b4920b)) (q (w 0xe8c2698876916b 0x1e3443b4909864a 0x24341b084d2921b 0x241445e88b51212) (w 0x163c17485450c1e 0x183245ac609047a 0x4404e48bd90ba 0x2132482c0810162))))) (q (q (q (q (w 0xe442ad84bd05ee 0xb0c17588108ab7 0x167435c886c85d7 0xbac1ed80d31023) (w 0x249c29d826f0ab6 0x183c22e87090a86 0xba430688b50a8a 0xb5c14a892c8ab7)) (q (w 0x1e16023878490db 0xb5c43680a9061a 0xba42a2855b0bfe 0xdec45a82370b1e) (w 0xe441d788fe8153 0x364408455b8a2a 0x17643ce887a9023 0x156c1ed881110db))) (q (q (w 0x1514307845d05d6 0x183428a88b508f2 0x1ccc45042eb85d2 0x1b5214ac2d7052a) (w 0x3642adc5bb0d72 0x2dc309886d01ae 0x1eac22e829507b6 0xb5c2a285430c1e)) (q (w 0x163c05482eb0bfe 0xba43068515116a 0x2840d580608153 0x159440d409d813a) (w 0x2861eb830d00d6 0x135c0d5c1ad0ed5 0x1c2449380a1097a 0xdec45a82370a86)))) (q (q (q (w 0x145445040a18152 0xe641028528852b 0x20460ca876a85d7 0xf5c11b802f0139) (w 0xa54040836b07a2 0x22d42a182eb0bb2 0x11743d580a90a2a 0x284174860d0c1e)) (q (w 0x62c17b84bc805f 0xbe2a2802e8143 0x1852054c1c709f1 0x62c370402f805e) (w 0xbae13682ae852b 0x14fa1e8c3a50e29 0xf4445043d78a12 0x1eac45a802f0c06))) (q (q (w 0x183430a85090a8a 0x22c2fd43d185d2 0x1ef410d85d903fa 0x1c5604285d88dc3) (w 0x1b860e386e10172 0xe244a9826d10a1 0x142422e83d10616 0x151430a860f0f56)) (q (w 0x8dc174860d0c12 0x22d40178603074a 0xb5c3c2402f8a86 0x180c43b83c10bfe) (w 0xe24185887085d3 0xf461d2829305ae 0x9d643882751259 0x9d4185827d0711)))))) (q (q (q (q (q (w 0xbc17483a507a2 0x149a017c58f116a 0x19403b42758f3a 0x18541c8827480ef) (w 0xe8c3018511075a 0x8f430a8611098a 0x9d6309802f0c12 0x223213ec3dd0951)) (q (w 0xba630188770782 0x9d21c4c26f1099 0x1f542fd42758a86 0xf4603e837e875b) (w 0x149a2c7c473090d 0x14441cc881b840a 0x2146309884d898a 0x14fc384808310fd))) (q (q (w 0xbcc23988510bb2 0x183c28884d90bfe 0x184c01786110c2a 0x21b6041875085e7) (w 0x17c04f487b8e12 0x8740e381f70b76 0x20c2fd409f843e 0x27e10e809f03fa)) (q (w 0x17ec26681c100ed 0x3042dd805f10da 0xb942ce8615013e 0x21442ec887b07b6) (w 0xf6c17982e50d72 0x183c13a8609047a 0x184c01786110c2a 0x8840e3858a80bf)))) (q (q (q (w 0x3343ce80d30d72 0x184c02f8077816e 0x35c2ad405f8c1e 0x35e0a0846c813f) (w 0x156e22782f388b2 0x17fc2c5c4730a7d 0x13643dd46b989b2 0x144444e4851838e)) (q (w 0x18540e387ba90db 0x16ec1a5861309b2 0x182411e805f06e6 0x1c6a02fc02f0c22) (w 0x236c30547bb838e 0x17e2a2805e90f7 0x161e23185770b0d 0xe32446c2fd11b5))) (q (q (w 0x236e4a788b5921e 0x236a47fc2810719 0x184c307827500ee 0xcd203bc05f0c06) (w 0x151403b48db85ee 0x2426287853e80ef 0x185428386b90c1d 0xf7c30546b98c26)) (q (w 0x18341f688a50dc6 0x141c44e48a5856a 0x243e0cb81b8921b 0x182413682811149) (w 0x11bc29f48a58c22 0x1ae4452880e9297 0xbc30880770c2a 0x17c301827507b6))))) (q (q (q (q (w 0x229618288408d73 0x183c30984d90b15 0x253e01786110a0e 0x207c1c682810f59) (w 0x1ae41ec894f0bfe 0x136413a86150a0e 0x180c01786110c26 0x1e235cc07700be)) (q (w 0x151435c494f801a 0x2546289853e8d73 0x16ec1c586e10c29 0x1dc35c831d06e6) (w 0x182411e805f0c06 0x20fa02fc61304ea 0x107c1a286150656 0x21dc26c82e90c16))) (q (q (w 0x1c9203bc5450c1e 0xd0444442e981a2 0xcae02380b10166 0xcac066884d0bb1) (w 0xf042ff80770c2a 0x1b3a03bc60310ee 0x23c058432b838e 0xaf235cc04706e7)) (q (w 0x1ae41ec86e18506 0x229443886b9808e 0x21c203bc61100ee 0xd8418e88770f1a) (w 0x8f4017805f00ee 0x17e30982750c12 0x184a03bc3990fa9 0x162c3074275913a)))) (q (q (q (w 0x1804270853e86c3 0x1f5626f853e8f1b 0x20fe136807b0719 0xd122adc2810ab5) (w 0x7ec10e484d85ee 0x17e2a1805e90ef 0x222626c85110b15 0x27e06c80b7013d)) (q (w 0xdf206cc18b03e1 0x1824079489d8a22 0x25564a3844e914b 0x1c4630682f70e21) (w 0x14fc1be82a50791 0x1e0038244854b 0x9d2122c8890c25 0x42421348898a22))) (q (q (w 0x256617e82a4884f 0x25524adc2f706f9 0x255604b83e705ee 0x16ea4aec50b06c1) (w 0xc441a1495f918a 0x1d5c09d846292c3 0x10b420a413b8a46 0xf7425544638496)) (q (w 0x15842c2813a92c7 0x17f430382c50277 0x231426283cd08f2 0xd5c1af85bb0c2a) (w 0x91430987af06b6 0x3144af42459112 0x1804444c3cb0b0b 0x184c26c824512b2))))))))) (q (q (q (q (q (q (q (q (w 0xecc306424591c6 0x23e4305845b08ba 0xb2c30a895d09b6 0x184c12286110c1e) (w 0x23e61f38462918b 0x1844223895991c2 0xd1a4aec85d0c1a 0x148c30a406780ce)) (q (w 0x1c155452388b6 0x9fc2274007855e 0x14fc23e860b07ce 0x182404b8307047a) (w 0x257442e860d0c22 0x184442e860d12b2 0xd141d9871084ff 0x13ac30580690a46))) (q (q (w 0x16ec462827f09b6 0x184c1a587af06be 0x254a13fc2450c22 0x8cc47084eb87ce) (w 0x9143088609088e 0x22f413f82a505ee 0x237c1f3860a854b 0xa9445e8611123e)) (q (w 0x22243814245848a 0x113a122c27f048a 0x238c122427f87ce 0xa9638188de848b) (w 0xcd419d80590605 0x111c21686d080b3 0x8fc46d89528607 0x182422383030466)))) (q (q (q (w 0xf9c3d787030c02 0x162181c4790c1a 0x148e15482c9100a 0x15cc04b8255045d) (w 0x181c19a805905ee 0x25a02cc6110bfa 0x15ce304823d0612 0x11e430683030765)) (q (w 0x13d421384f88607 0xf3a1d9c5510b02 0xbdc0f544278f5e 0x9041d941eb866a) (w 0x7ae2fe860703d6 0x7aa120c01d0719 0x1ebc38186010722 0x1844262839d090a))) (q (q (w 0x180c18186150c26 0x182c45084790c1a 0x18520f5c245054a 0xe820f5c1eb0736) (w 0x6ea152c5610aea 0x70403184ad0316 0x1c0c0f583608607 0x12a402e830083d7)) (q (w 0x13141d9405d8956 0x119413d844e8603 0x1546044838c8743 0x1542139c2730555) (w 0x14fc23c860d050e 0xe44301839f0bb2 0x184426c82450c2a 0x184c1c881eb1086))))) (q (q (q (q (w 0xcd20f5c2450c06 0xb24162830105f6 0x18541e4847d0552 0x14fc30985fd0c0e) (w 0x7ac381858b0c02 0xb2423e83b28557 0x153c2c142c9858a 0xc5446d84ea85f7)) (q (w 0x148a154c2a90592 0x182416282a90992 0x180430985fd0c0e 0x162c23c860d0c2a) (w 0x182c15586110e06 0x15ca154c24508fa 0xaa41e442ab84f6 0xaa6381853f03d6))) (q (q (w 0xb1640b8089076d 0xaa615481eb1111 0x22404983ad0bb1 0xb262628287071e) (w 0xa2411e827d08c5 0xb2417b83050276 0x17f430386090876 0x1214301835706b6)) (q (w 0x238430888bd098a 0x8c411982c48277 0x9f61858097050e 0xf1409d8843117a) (w 0x91430187af03d6 0x4ee30a86130552 0xd820f5c4c50f99 0x1a4445413b8276)))) (q (q (q (w 0x16ec09d84d90c22 0xaa41a587af06be 0x4ee30982450c06 0x24c122c2870719) (w 0xaa628386148513 0xbaa162c13b0c22 0xb2605a838d0066 0xf9c175c13308b1)) (q (w 0x185428685fb050e 0x504118846c8603 0xf9c13f8459088e 0x4ec18082c4862b) (w 0xeb614389168603 0xece20d8261082d 0xe32231c2cb079d 0x142430a45238fc6))) (q (q (w 0xc0609d83010c1a 0x18522a8c1c10435 0x4ec3f085fb0a1a 0x14ac46080ae8aeb) (w 0x160e46a88ac8b03 0x90c2c080b70196 0x18043d783010c16 0x8c411983b70116)) (q (w 0xb14284860d012e 0x14342fd83c50aea 0x90c46d813b0c2a 0x4ec29583010c16) (w 0x180a180c7af0c02 0x4ec18085759192 0x17ec144860c8603 0x4ec30885130a1e)))))) (q (q (q (q (q (w 0x1aea2c0c3011086 0x9f4306458b84da 0xb141e286150a12 0xb16180813b0b02) (w 0x15d2180c1930975 0x7ca09dc13b058a 0x15d609982c5810e 0x16060ba81c50999)) (q (w 0x1c4609d85450c09 0x1e0e2ec879d0f05 0x16742ec80bd1245 0x1f343c189428f9b) (w 0x1f8e368860a8fc3 0xd823f0c09f0fc1 0x222638188058e22 0x182418a838509d5))) (q (q (w 0x143414485fa9117 0x142c30185090c1a 0x21fa460c8890c2a 0x1f361d387cd0122) (w 0x17ec28586031182 0x181430a88890a1a 0x1c46388860f0276 0x2012163c2c708c1)) (q (w 0x1854308850709b2 0x92c4b044618c26 0x1f841ed48058466 0x8fc12589008fc3) (w 0x182418586b712a6 0xd9c2a282330c26 0x22a43014889805e 0x183c23988891183)))) (q (q (q (w 0x181438884610a8a 0xd1a444c6150276 0x136c305824b00d6 0xbc1b386131112) (w 0x4ec302871108c2 0x118618788408277 0x2282388c1950371 0x9bc157436786ce)) (q (w 0x22861cf83cc9113 0xd84462c5410275 0xea411e436189c2 0x21443043a98756) (w 0x2fc06385d90b3a 0xa7406b43ab816e 0x91206bc44f08b2 0xb2c1e648c9811e))) (q (q (w 0xe44462860f11ab 0x1672462c6051192 0x2c42dd80390186 0x2312393c0b70e4e) (w 0x1d6a1d5c6050756 0x180a2b5c2730ad6 0x21416443ab8756 0xb2445085d88593)) (q (w 0x14fc270860100d6 0x4ec2a0860f0596 0xb2630a860d08f2 0x1d6e04280cb1169) (w 0x181430882c90c05 0x23c05742c98756 0x22f4270860100d6 0x180c30882c9016e))))) (q (q (q (q (w 0x6840cb42c98756 0x183a462c1bf037a 0x245e16589018a82 0x1384196808f0e4d) (w 0xb2409d8917117a 0x180c30286110756 0xd1c019889e8593 0xaa4164432d816a)) (q (w 0xc7437342a98c22 0xeae232844e8593 0x1b9e1b683630479 0x227e20a825f1299) (w 0x1afe19282990d7d 0x4ea48bc9170791 0xd82154c2a90a86 0xd8615486110a22))) (q (q (w 0xb2c491c5850799 0x25662a0860f1287 0xe4c09d83610c02 0xaa630282a90c2a) (w 0xd86119823700bd 0x1e2623e84730f11 0xaa609d85430551 0x10ac30782cb10a5)) (q (w 0x257e3c4853e92bb 0x25a446c4df1119 0xf9c12f889f067e 0x111c4aa433f8da2) (w 0x18541c9852b0862 0x25c130834292ab 0xe4c4ac813a92cb 0x138c30049598c2a)))) (q (q (q (w 0x4ec4aa860b12b2 0x8fc2c549558552 0x138c30586d1062a 0x183c16589230c02) (w 0x4ec1c989550a82 0x25922c5c6150552 0xaac18a49558616 0x9f442142ab8862)) (q (w 0x1504143831492cb 0x259430084e30c16 0x181409d858b0c06 0x11742c7458b8552) (w 0x249419986ba8b1f 0x256430085410c1e 0x9bc09d86150726 0x25662c586050c1a))) (q (q (w 0x181409d834b122d 0xc2c042838a922f 0x15762ae80f892d3 0x181416585331265) (w 0x24ce2c5860d08ba 0x25ae1c6826d087d 0x24cc44f83dd0112 0x138c305860d0546)) (q (w 0xe7c2ec89690c02 0x256430189170722 0x240415486050b16 0x250a44fc13b0c2a) (w 0x8f248bc8430722 0x245c48049338532 0x16ec1a988fc922f 0x10744ae48fd83a2))))))) (q (q (q (q (q (q (w 0x7c24a1c60b0276 0x23f409d495d832a 0x14ac3f4884091fb 0x25a6261860d08ba) (w 0x7dc0fe876b0bf5 0x130c4b484b50a4a 0xb2c22e88fd0a0a 0x245c30084e31286)) (q (w 0x183430a813b0552 0x4ec48085330a56 0x162c4ac8603113e 0x257c09d458b8c0a) (w 0x238244fc58b0a16 0x162c15482a3067e 0x162c285889f117a 0x1834284885c913f))) (q (q (w 0xc2c1b68097117b 0x227c301858b0276 0x9fc43d48e18552 0x111c2b982f704f6) (w 0x183213dc603012e 0x1e2413d887b87ae 0xd2c2c5813b04d2 0x238430082a9113e)) (q (w 0x236c048837884f7 0x181446f850d0bf6 0x227c301834b0b16 0x9ec19f860b0486) (w 0x238430082a30552 0x185445e813b1202 0x162c29f427b8b16 0x24021bcc50b067f)))) (q (q (q (w 0x4ec1bc878988e6 0x90c3f143798c2a 0xd3c2b047e3847e 0x1f8c13980590ade) (w 0x12842fe86070876 0x9cc1e3805884e7 0xcfa02cc4a10fc6 0x15aa139c13b0f12)) (q (w 0x24941a7834d058e 0xb2c155860b0486 0x18542fe8607090a 0x2554300841d0f12) (w 0x121a155c60d0c06 0x183c16582ab0a3a 0x14243c4841d0a82 0xc402842ab8c2a))) (q (q (w 0x176404580b0858f 0xcc1e680b7017e 0x1e243f182cb0562 0x14342fd89650c02) (w 0x180c30a85090c1a 0x18141bc82730556 0x240409d82a904f6 0x1e2402c433f8276)) (q (w 0x210c300839d0736 0x1834301833f0722 0x9cc15586150a12 0x18142c5827b06f2) (w 0x24d202cc2a90276 0x157c2a64273832a 0x150c02c427b81c6 0x10415e40598276))))) (q (q (q (q (w 0xaa613685948277 0xdf2155c0cb0161 0xd2c154c3350552 0x2ec38a8726867f) (w 0xf1e126841486f3 0x16ec46788c70e4d 0x1e341a5832f06e2 0x104058451d8a0e)) (q (w 0x30c2ec859d010a 0xcd205dc0b70176 0x97c495456b85fa 0xc7436f458b8572) (w 0xcfe48c833e8b2b 0x147630885330a39 0x1c561a58585119d 0x1c5430082fd067d))) (q (q (w 0xd2c02c85ff0a3a 0x1d6a19fc6110a0e 0x17642ce83770752 0x2ec05f80c70b76) (w 0xbdc3fc40bb8c12 0xdde15c823f066a 0xcfc30180bb0795 0x1642ff834b0c2a)) (q (w 0x131c25440bb8c0a 0x120c1f082d30ac2 0x9c42b785630ada 0x17f4303837d0516) (w 0xde447b42718a22 0x1a414185bb0572 0x1804305824d068e 0x1642ff84e109be)))) (q (q (q (w 0xcfe28785908517 0xde630288f70f09 0xde430586c70fa9 0x181402c85ff0b0a) (w 0x184430a85070a82 0x120e270879686f3 0xaf449482710799 0xbf427080590bfe)) (q (w 0x251c30a843b0906 0xffc17e86150a0e 0x185428385410f5a 0x204058427189c2) (w 0x24a405f85d90907 0x14761e684c7816e 0x16413882c30bfe 0x9c4363879684e3))) (q (q (w 0x180c1bc860109c2 0x184430a85410c0a 0xb5409d859c84e3 0x17fc14084c7079a) (w 0x23dc2a0860f00b2 0x9c414587ad098e 0x17fc2a086150a0e 0x2ec308860500b2)) (q (w 0x9c60d681f08177 0x2582145c2fd0551 0x1652154c233048e 0x1e142ff4325864a) (w 0xde62c288f700b2 0x235a1d5c2770755 0x16141bc83eb11ee 0xde630280590bfe)))))) (q (q (q (q (q (w 0x17fc26c85110515 0x207c1c6428b80b2 0x24a41e545618502 0xa2c3018281057a) (w 0x180402c85ff0c22 0x18141bc87af1232 0x1cca145c0bb0c26 0x13143ab43798506)) (q (w 0x125c13386e28ac7 0x182412683c70f0a 0xce418184f88adb 0x136417e8615098a) (w 0xdda181c60d0a1e 0x136402c85ff0506 0x1ebc48c83030c06 0x1642ff856d0c02))) (q (q (w 0xfb405d86130c0a 0x182a181c6110516 0x183428783030b22 0x2ec30984d90516) (w 0x5d42a740bb8c22 0x40c0de428b82e2 0xdde12380968607 0x10a62bb858d0851)) (q (w 0x3142dd80651165 0xb542ce80590bfe 0x183c30283cb0792 0xc2c13e86de8793) (w 0x1b8c13388d684fb 0x93430483e70da2 0x15be01e86e08adb 0x16163c282c31245)))) (q (q (q (w 0x4ea18ac2850629 0x3e421f813b84da 0xb442ce85770afa 0x181c28e82c305aa) (w 0xd3c1ff84a10bfa 0x17fc2c28601069a 0xc54306861500b2 0xb4602c85ff0c1e)) (q (w 0x232a18ac84d06fd 0xa1415e434d8126 0x16741bfc03d069f 0x131c1e682c305aa) (w 0xc1c26784b88a3b 0xaf437482be8b0b 0xb0c16a859d007a 0x161430484c7079a))) (q (q (w 0x138c300851d07d2 0x131e30586130c1e 0x23021bbc3770685 0x1642ff860104fa) (w 0xdfa13ec6150176 0xb6c2b942e185c2 0xa0401e82e1057a 0x17fc263893e807b)) (q (w 0xb5449c42db80b2 0x142c301803d0b3a 0x1854168860f05b6 0x17fc30280bb0792) (w 0x1b1c263887b00b2 0x1642ff861505a2 0xf61e480bb0c0a 0x136c305824d00cd))))) (q (q (q (q (w 0x180c2b686c480cf 0x16ec033824d0d6e 0xd2c27387af06be 0x9f2168c0590bfe) (w 0xd7c2dd806706a2 0x17fc1a584e70f5e 0xf416886c700b2 0x21ec30280bb0792)) (q (w 0xd7c2dd80670c2a 0x17fc1a584e70f5e 0xf2416886c700b2 0xf601e86050176) (w 0xae2033c3cb0c09 0xb643f3427d84ee 0x111c49e823c85a3 0xb6e1bb83070c12))) (q (q (w 0xb8630685090b21 0xdde01e85410c25 0x182411e8307012d 0xf2601080b0812f) (w 0xd2c03344478582 0x24a440f80b080cf 0x19c30284c7816e 0xd2c48c80590bfe)) (q (w 0xc1c16840678c0a 0x182428ec4d30f0a 0x15ce123878a8adb 0x25e16d8277012d) (w 0xb8404b82df0ae5 0x17fc2b6860b09b6 0xf2a04bc61500b2 0x1ebc02c85ff098e)))) (q (q (q (w 0x1940dd42db89ce 0x1ebc48c82da85bf 0x1814033809709ce 0xf61bb803d0176) (w 0x1d8a033c18b095d 0xe7c2ec83910112 0xf430a83930c06 0xf602c85ff0c0a)) (q (w 0x1b8a04bc31d0621 0x8f205dc41504d2 0xbf419c42db8536 0xdde17e86ec85c3) (w 0xae2263c6fd0a7d 0x9dc3d5456d928e 0x1d0441b890d0e66 0x182402c85ff06c2))) (q (q (w 0xf42a186130a8a 0xae413b83ec8b1b 0x12841bb82310dc6 0x2a42dd437789b2) (w 0x1634300837705fe 0xd843a0834b0da6 0x151430480590bfe 0x150c30984c509b2)) (q (w 0x1d042b640a9807a 0x1642ff803d06c2 0xdde301850b0c12 0x150c30984d91151) (w 0x9241bb456d807a 0x180417e856d0d8e 0xe441d7805f0552 0x1d0425080a907b6)))))))) (q (q (q (q (q (q (q (w 0x182402c85ff06c2 0x2a6301803d0a8a 0x18241b087410f15 0xaa601e80590bfe) (w 0x1c0c1548249127d 0x2a4308802f0ae6 0x1642ff83610e82 0xf42a185450c12)) (q (w 0x27c30a86030a16 0x150c30985450c1e 0x150c13a40a9807a 0x151430685090f56) (w 0xd9c01e4275807a 0xaa404f83da8553 0x142413a8611005e 0xe9c2b0860d0f56))) (q (q (w 0x150c30786130152 0xf41b087410a8a 0x185430480590bfe 0x180c1cc8526813f) (w 0x27c3ce85070bb2 0xf42a18613098a 0x9241f540a98c2a 0xe9415c80d700be)) (q (w 0x2a43d685610502 0x15142a1861309b2 0xd843a084a10a0e 0x182402c85ff007a) (w 0x225447440a98c2a 0x9d6445855b07ba 0x27c1ba87830b75 0x184c0548611005e)))) (q (q (q (w 0x1f82154c03d0a86 0x17fc1b08741076a 0xbc118860900b2 0x151430780a90c22) (w 0x27c01e85430c26 0x91c35b409f8552 0x1d0413a856086cf 0x1514118860906c2)) (q (w 0xd9c30085430c26 0xf401782a9013e 0x1642ff80a90c22 0x27c1b387030f5a) (w 0xbc02c85ff0552 0x150c2a280a90c22 0x1f342b0402f807a 0x142c30685fb0c06))) (q (q (w 0x183c01785090a1a 0xf41b087410a8a 0x185430480590bfe 0xf61aa8612805f) (w 0x2ca02cc2fd1139 0x104059409f80ca 0x9d608d84408153 0x1b8a154c3530c01)) (q (w 0x3b4236436787ce 0x13c06e437589ae 0xe9601c848286ef 0xebe22a849302b9) (w 0x7ca1dac8d30719 0x46c0a84561825a 0xac419983ce8adb 0x7d22c6c3c30a7e))))) (q (q (q (q (w 0xf9c22c4595825e 0x1b160e384cc8c0f 0xf3a369c46f1031 0x7d236fc3530776) (w 0x14243ec46e98266 0x1c0e0b5821c8ddb 0x1c560e182010435 0x1c9e0b281670a99)) (q (w 0x3923abc3951241 0x25423adc16502ce 0x68c0fa478389be 0x23d23c5c1f30f13) (w 0xc7425c478d872a 0x4c4012479d864e 0x1f360c0815c8f5b 0x1c4a3eac12f03e5))) (q (q (w 0x1f8606387d982d2 0x1e723f1c49502b9 0x5ec0ae479d87ce 0x1fe618e830c8fcf) (w 0x105a40cc18102bd 0x334058484381fa 0xafa43dc083109b 0xb34456488b8096)) (q (w 0x15c0898262912b 0xf9c179411380a6 0x134425d42f384fe 0x14dc27c41938326) (w 0x15b62b681f4913b 0x84a170c4e105c1 0x9bc1c0489f80fa 0x230608e8440917b)))) (q (q (q (w 0x235a463c1770da5 0x46c22248db8536 0x23a608e844491c3 0x224247ac067037d) (w 0x1f4a47bc0b702c6 0x68c10647d3811e 0x1c3a480c14311fb 0x245e02287ef0fa6)) (q (w 0x58448cc1b503e9 0x24405a87751243 0x1dd630f80450296 0x248e035808d0169) (w 0x187c02287750e02 0xe3418f89328eeb 0x24a612e8925871e 0xa0c0478855105a))) (q (q (w 0x572495c9170cfa 0x2cc3ba801f11ee 0x1dd62f28045016a 0x1dd2499c3df0819) (w 0x1dd602280b50102 0xb2615f82c9068d 0x1c0222fc45f0a49 0x1dd63ba892b00d6)) (q (w 0xd241a2825f04a1 0x24ae0bb871284a3 0x6f249cc0450e1d 0x197c492493d8202) (w 0x2d41a0838e924b 0x249414188550096 0xa0c42a882d04ba 0x23c48b87750776)))))) (q (q (q (q (q (w 0x23447b861c924b 0xee449280810bc6 0x2d400f815d0eea 0x1ac48b804b0166) (w 0xeec1dc89250cb2 0x11c22347758eea 0x1ac39c80b2888f 0x1ac05947398e02)) (q (w 0x245e05e889091ef 0x5a434182e70b51 0x1ac057492582d6 0x11b249fc7ef0fa6) (w 0x93420d4943853a 0x24fe023893e928f 0x14f404887f10ee5 0xb0449482bc8fe3))) (q (q (w 0x24fc1b987389253 0x24fe0cb81ba8e73 0x231408180e9021a 0x84160824d12a3) (w 0x1dd439c80a5011a 0x84c3a349558942 0xee4301807b0ce6 0xd8c33c42138eea)) (q (w 0x2394183841f068a 0x124414d8675047a 0x1c64161845508b6 0x207c160870b0426) (w 0x8400f8745065e 0x23430e80810bc6 0xee439c80a5011e 0x23c1dc89550cee)))) (q (q (q (w 0x1dd40b586048427 0x1ce405b872c8537 0x1d1c0ff829b0e17 0x23430f80810bca) (w 0x1d161098683011e 0x7c248c49108a9 0x255640f802111cb 0x2554340889f0e8d)) (q (w 0x19b42f2861f0e8a 0x20404682130c0a 0x1cb2109c775011e 0x1074244474582d6) (w 0x255614c82f48e8f 0xfdc1fc83c70d15 0x84e109870e92b3 0x93440e82c91155))) (q (q (w 0x9a413083468593 0x25860b1871292bf 0x1ce405b853d10ed 0x16a406785c690ef) (w 0x2d24b2c169038e 0x772109c2130fa6 0x52401247d3823a 0x1ac10949698282)) (q (w 0x25b622e84428427 0x168a4b7c14708d9 0x200a4b8c5a9077a 0x8740fb871303e6) (w 0x1ce405380b70a7a 0xe44b881690036 0x84c3ef87751106 0x200e0b581508fbf))))) (q (q (q (q (w 0x15ca441c34b068d 0x11c3ef45738e32 0x1dd439f42138426 0x2dc3ec47198426) (w 0x1dcc33587190e72 0x198a39fc3bb0426 0xc7c18788cb0da6 0x19ac1418907071a)) (q (w 0x1c043f7873f0122 0x1c640b683bb0426 0x5ac43b473f85aa 0x6542b647758e32) (w 0x241c1c6831f061e 0x1dd430d80910506 0x169406585e102d6 0x1ce429c853d0e7e))) (q (q (w 0x1c6410987010fde 0xa0c494456d8776 0x1dd6048865f0e7f 0x241c187831f0719) (w 0xeec3ba87ee8fbf 0x84c380856d0066 0x1c2c0fe866a8adb 0xeec0b5856d0ee6)) (q (w 0x1a242b6c7190426 0x3d40a7470b83fa 0x15b414d872c8eeb 0xa6e3858739016e) (w 0x1cea385c31f061d 0x15b4109873d8e7a 0x1fbc048873e90ef 0x1dcc43b856d0cfa)))) (q (q (q (w 0xa6e10987010536 0x84c33283bb0d05 0x1cfc380429b8536 0xeec33e82130fde) (w 0x15b610983bb0e7a 0x2dc3f889650e25 0x2443b987190e72 0x84c38080850bca)) (q (w 0xeec34486870ada 0x170a1ddc29b0a82 0x19a405b80cf108e 0x8142f0456d8a82) (w 0x15b633580cb0ada 0x178406486d50b85 0x19a433580b7040a 0x15b42d281690a82))) (q (q (w 0xa6c1dd853d0e72 0x5a410e87190426 0x14f41dd856d0b4a 0xa6c38c8739016e) (w 0x62c0ee42138426 0xeee0b4821c8537 0xefc06987c10b4d 0x984129456d8426)) (q (w 0x71c2a186788e03 0xefc06888790ada 0x1514109456d8426 0x23448b88748e33) (w 0x1c6443e816d0162 0x1ce643380470ada 0x169c17281130575 0x2c401080130e72))))))) (q (q (q (q (q (q (w 0x11c1df821300da 0x94a089c56d10ce 0x2f449542bb84be 0x219c023809e8e73) (w 0x15b41df81130b8a 0x44c24185e28227 0xefc43380470ada 0x178c39c88748227)) (q (w 0x169c33d8081011a 0x84c17182e510fa 0xefc39a80b110ce 0x2c440f81130e6e) (w 0x44c39b83bf0e6a 0x1ef433d411390ce 0x19e22b6c3bf0a7a 0x84c2a1856d038e))) (q (q (w 0x3342f180b7077e 0x44c0688879077e 0x14f436a41138426 0x114414b84588adb) (w 0x11cc16786d6852f 0x1cd623384508daf 0x7ca39bc4751261 0x1ce614b845112de)) (q (w 0x3ca39ec69301e5 0x2440fa47738c42 0x1f0626280768f7b 0x7ca3f7c01902b9) (w 0x1fbc0f947f1811a 0x21de16786d290eb 0x1fba412c5371049 0x165c38b487982f6)))) (q (q (q (w 0xe7c2b147178976 0x24c61c986ec90fb 0x22224b2c2cd0799 0x222629e853b059a) (w 0x7d24b7c3b3049d 0x25ce0d78971811a 0x105a4bac3e70835 0x69c0f7497787ce)) (q (w 0x444086815a92f3 0x25f618f830c92f7 0x25fe09187fb03e5 0x14ec196853d084d) (w 0x181416680b70a7a 0x167402385ff01a2 0x2bc03a80af019e 0x2d43bd821103a2))) (q (q (w 0x6844bc407580ca 0xb3416a8650884f 0xe4c1ca85f292f3 0x260e046861e9303) (w 0x167a4c2c0d10165 0x18ac31386230fe6 0x260c0f7820f0a76 0x5e40d78101130a)) (q (w 0x5843fd816302f6 0x74403a820f02ba 0x1c223f9c04500ca 0x1fce3f98075011a) (w 0x83c3f9808d0ee5 0x7c0e681c900ea 0x14c43c6407580ea 0x15140c4478d8bb6))))) (q (q (q (q (w 0x150c0eb80ed0fde 0x1d43c6898301a6 0x2cc040801f00f6 0x94417b810d0032) (w 0x187403587090202 0x3723c6c08f041e 0x207c3f7804f07b2 0x7c03a87090f1a)) (q (w 0x1ac00c80b30102 0x19e41af85c48f1b 0x1e340b087088fe7 0x10da3c6c019003e) (w 0x14f4468443792be 0x1c243c6893891a3 0x260e10787728f1b 0x261e30f83950bb5))) (q (q (w 0x26262a7857f01f1 0x24e22c7c2cf0b1d 0x26363c6898b811a 0x22924c7c0a703e5) (w 0x25cc3c648a58422 0x8242a180dc92e7 0x264603a81cf114a 0x184430288e30ac5)) (q (w 0x7dc30986150c06 0x264e1c9856291c7 0x832471c21111c5 0x75c07388e3019a) (w 0x68443280391322 0x1e340f380b5015e 0x26340358075037e 0x75c073820c91c7)))) (q (q (q (w 0x6fc0d080cd0a86 0x264120498d80ea 0x2bc471898d01ba 0x6fc0f380b50072) (w 0x263c3c6807500d6 0x1ac4b3878d12e6 0x79e3c689230f1a 0x7ca471c0a301b9)) (q (w 0x6c05a49678122 0x2340f3897380d6 0xe7c33d41e78f1a 0x7ca3c6c9810bc6) (w 0x260604680b10036 0x215a4c6c53d0795 0x1e343d9498f85aa 0x264601d815c8f67))) (q (q (w 0x50c3f74995825a 0x1cd24cbc1ef03ea 0x11d42464999824e 0x11fc0b5884a9337) (w 0x26761e0886c9097 0x24521e8c51907a1 0x267e1a983c50426 0xe2a177c2ef0479)) (q (w 0x97c36849a18116 0x10cc20b49a384d2 0x269e38b81ba934b 0x8f239cc5410e71) (w 0xaf24d4c465085a 0x1ebc30249ab8502 0x18ac1aa85bc935b 0x26c61338438935f)))))) (q (q (q (q (q (w 0x26ce1a883550b8d 0x26cc2e983530d0d 0x196c1af85c29367 0x69425a8196936b) (w 0x10d424d815c832f 0x26d433444b584ce 0xe541e849b59366 0x26e613786a8936f)) (q (w 0x26ee34083530b99 0x26f62e883530d09 0x1b0a4dfc01b02b5 0x11405949c180ca) (w 0x1c76098871c9387 0x57a4dfc9bf02bd 0xafa4e2c115021e 0x57225ac701096a))) (q (q (w 0x1c0640f801f093a 0x21223d1c0450f45 0x90c49949c78486 0xe441c587b29393) (w 0x273609788a69397 0x1c1a4e7c47b0a7d 0x2fc10e470788f6 0xcbc08949d183f6)) (q (w 0x11ae1fd846a8227 0x1efa4a0c3f91281 0xefc17043d387a6 0x274e09387e68f7f) (w 0x244a2bdc3f70af5 0xf0444649138a16 0x15ae270856a911b 0x23024d4c3fb1351)))) (q (q (q (w 0x1e844a948c18a2e 0x7ae28781ea92a7 0x200a1fac3f50851 0x2fc46e44298422) (w 0xdf61df837c9007 0x11124eac3b90799 0x8440a849d78a2a 0x214e237885293b3)) (q (w 0x1bd24edc3c30669 0xee41e549dd8422 0x15ae1df856a93bf 0x230246ac3bd11a9) (w 0xee43ab48c188f6 0xef61de84628eaf 0x211a231c4790a91 0x136c3dd4549818a))) (q (q (w 0xcfe26f833e8f77 0x12d202cc3bf00b1 0x138448443bf8ffa 0x165c26b84ba896b) (w 0x23be23888ee89af 0x24a2484c24f0da1 0x14f446e49e18502 0x2600480f693c7)) (q (w 0x3de32b82cd0b6d 0x27962cd82cd0bbd 0x158a4f3c1cb0375 0x4c40ae41ff83fe) (w 0x14f429b833a93d3 0xfdc1fd891e93d7 0x195c12186a093db 0x27c60d181ba93df))))) (q (q (w 0x1bba3f2c5310fc9 0x7c3f749f38046 0x105c1d984388fdf 0x14f429b88d893eb) (w 0x271e29b89c693ef 0x120a4fcc0230579 0x11441349fb808a 0x27f625b83ea904f)) (q (w 0x27fe04282411171 0x196a090c2fb0241 0xb3c32442fb93d6 0xfc38649eb8b52) (w 0x114414b846c9403 0x1a6420f86a69407 0x281e34a80f2940b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1842008533760098310),(3,6612337908430164117279736798462024),(4,1324097326197047335),(23,95663820357678),(30,9150368735829206351897),(44,517964540790104138),(46,6855756539071442077305746848661588),(47,1013422079767593006),(51,6604483882421463040082),(58,12416393279),(59,4612208499212188868637),(75,133055538471123),(78,66498742218954119836795020),(79,10738671758),(80,134156726722611),(84,113810192122001),(93,74962256293719262833090758),(107,1080993118353596618),(108,103366643630131),(111,1324114368224616454),(112,1342130966965354539),(113,194621209395299),(114,14905419600110310195234),(123,927820696397815889),(124,194621209362531),(137,14630510679),(143,1342130966160048171),(144,2434149150677748454006948261855266),(157,114363102011467),(194,131953275027600),(195,123709890445454),(201,1121529913046163637),(203,134704335896755),(213,134702725243058),(243,14429921343),(245,4612231017211802509404),(255,4612231017210392829981),(265,1835103),(279,14794739153262386675778),(288,120960977158287),(290,129207382007962),(296,1035946125889749142),(305,109412682498185),(312,1103484725191131290),(313,8966153550553823953064),(314,6309335972843594014818),(317,282282369181081190045405478946),(318,1058460275534569670),(319,1094504467595583690),(324,129207382007995),(325,15089945614031377539106),(330,10066796595),(331,129207784546474),(333,6604483851631446155306),(338,2515266406971510306941989988876316),(340,7895990143215137570841),(341,86321998733454),(349,126458401571015),(354,103366643761309),(355,53199119357155448965939336),(356,8523422700980246069390),(360,1085492868750647503),(365,1067478470241165512),(367,12349489305),(368,4243174525351855054870),(372,123709487784078),(373,129207784521915),(375,8892357580805304320145),(377,8966198612941531087050),(380,247615514129579597174357114886),(381,67707741537276728908963862),(383,1026944424662892697),(384,1099011914909311157),(385,1035929081043288214),(394,534855082268661278025188073498),(402,1058466323519676623),(405,4464621024824554364945),(406,534855082416361340200658010191),(415,517972787932676158),(422,133606435152059),(423,129206576603278),(432,123709353738286),(435,614091710584585833374241325254),(439,1026940026482163865),(441,14698152078),(442,9150688574425945243852),(443,8265082694661584421016),(444,1040451924875935951),(446,4501419935184466886730),(447,129206576603281),(452,37782879889577884168896591),(464,1085496717980950733),(466,10738704529),(468,1026942225773822109),(469,1085496717980852429),(470,129207784669403),(471,8892389100502855794830),(473,127008761258150),(474,66196141802114401211973664),(477,279256165400182801),(478,508960090113040416),(479,70428415458710187276583054),(483,1044962122311327951),(484,13624410254),(488,3468402267056396263453),(489,15101305039),(491,4612217503663738568766),(496,194620672491619),(497,15772016806),(498,563003285842771994),(500,15705358563),(501,16242229475),(502,16242262243),(503,136355079839911),(506,297140974714950986839901093940),(516,8375353294700285845574),(531,102816753819818),(532,508967234186854414),(538,1080992019110232232),(539,9150634525731381903510),(540,1117024664621220008),(543,563012083009732682),(547,13893157024),(550,8670992152169519997106),(559,4612235521360782655533),(560,1089992070801309908),(561,4501487493027436552234),(564,563003285842837578),(565,130307833176236),(566,131957301805228),(577,10738704526),(584,1085496716839960746),(602,4243246591742388658238),(611,74961887282218313074851902),(614,68723436617776),(617,1040450275608510671),(618,134706416484532),(619,1117026313418735794),(626,15053083661530871677014),(629,74962366992199753001500882),(654,73451135912689123112706255),(657,990912327095566490),(676,544988885387018265),(677,1823994135250616326),(678,14315123789751604543522),(679,15089887040847405711394),(680,101708986810400),(681,14757935756351518851158),(682,113811198918822),(683,3186983),(684,3350827),(685,8855495625552529318092),(686,282281160255261593010564563010),(687,3187043),(688,103366643802266),(689,563016481593065532),(690,10738688150),(691,15052993570294320398402),(692,3285319),(693,517963990832963654),(694,544987784935637017),(695,120410483581073),(696,3187027),(697,118211393167510),(698,129205234262173),(699,14942313105852063088706),(700,508960089509019662),(701,133056746512539),(704,563016481458577449),(705,52593586252427145119121440),(706,1121529913046393045),(707,2271899778577775247328590166507564),(708,4243165518152532975642),(709,8486479672687237652682),(710,2474726347773807794837030472777742),(711,4612194984016132825105),(712,4501537037571945381950),(713,133605831188693),(714,1058448728716075162),(715,133605831123122),(771,1094503917571096746),(859,1094495120471548102),(860,15101288655),(861,508960089509019718),(862,126457662546031),(863,125359158403281),(864,113813011112078),(865,1310870),(866,563016477834608665),(867,131956831797359),(868,279253966376927249),(869,9150621011629736509529),(870,1062978718636040394),(871,508958988453543953),(872,1094503917638443206),(873,563012083009585200),(874,544969642993778713),(875,62129386938385),(876,4353927049037618855995),(877,1035925782508396694),(878,4501537040870480265278),(879,436896997979717657),(880,120410483581070),(881,74962256293719262832951494),(882,1094495670428688586),(883,1121521666105204940),(884,129205167079578),(885,1026937277300465809),(886,563012083009683516),(887,1035945575932575886),(888,1058448728514674830),(889,133603213639830),(890,508940846511808544),(891,1080949679992578107),(892,4464643554371925893176),(893,128657491705979),(894,136354878636151),(895,131956831281259),(896,1085481321395085454),(897,508940846780244000),(898,127006882021545),(899,3947882487389555646478),(900,12483674175),(901,133055739773139),(902,123705125642382),(903,14429667470),(904,133603213639846),(905,68723436552224),(906,563016478035976224),(907,1117026313418776754),(908,1974367),(909,4464643552723061112888),(910,129758144102575),(911,132506923163821),(912,7490080713748104462364),(913,127558852821167),(914,118208238657678),(915,14315123789751940145186),(916,10738679961),(917,113811198836890),(918,32989308649504),(919,119859250683962),(920,86322065391674),(921,1040449725382910154),(922,1085496717980573866),(923,37783285803518647477977135),(924,9187537018877153460378),(925,123154899664974),(926,1089970077414260850),(927,1026941125456511118),(928,1026944424327389391),(929,117658146824271),(930,508939747201507360),(931,1049400842967154736),(932,136353804157047),(933,96768768712846),(934,127005539819670),(935,1117015867252465760),(936,13892845722),(937,13893066912),(938,113811266068650),(939,53332421574685),(940,963869287847886934),(941,14905419600110645796898),(942,98967590600828),(943,1117010367815278650),(944,846779546699423917),(945,120960977592474),(946,11745362074),(947,133606032556210),(948,16309330098),(949,12617998514),(950,102816283836559),(951,12550815904),(952,120409073827982),(953,837768498281513018),(954,6161707950666083065898),(955,9597206574),(956,1058448728581857446),(957,11745312918),(958,12550791318),(959,113811198787734),(960,1094504467595583658),(961,4243246589543365197883),(962,127008023118031),(963,9187528005075795230806),(964,851283146058317978),(965,102816485294234),(966,119857237205085),(967,127005338452110),(968,127007217541262),(969,963884683359748271),(970,10469482555),(971,4612217506412718964798),(972,1035930179346415677),(973,102816082608270),(974,1094503917571219669),(975,1035945575864721494),(976,16309330130),(977,12550799535),(978,113812004274351),(979,131957099716711),(980,133055269232743),(981,131957100232815),(982,8670879537985821458572),(983,9150548926544216793134),(984,1053965465556877359),(985,123159933321309),(986,129206173802669),(987,131957301846188),(988,1080987070167130256),(989,544997684231733273),(990,120409074057386),(991,517963990832963606),(992,4612231017210325721117),(993,10335928353),(994,86321998798998),(995,118208037339289),(996,995399433578709153),(997,7785075503138941591650),(998,1085463728873414798),(999,102816753819802),(1000,120409073909902),(1001,36876185380734129878220847),(1002,1058449279075868826),(1003,4612235524110098858044),(1004,562982392168710161),(1005,37783433413511580656222258),(1006,1008927826727501980),(1007,8929210537655118815386),(1008,563003283695067153),(1009,8892398111550401233038),(1010,4612208489314705178653),(1011,1085463729074946190),(1012,995364245313847404),(1013,15772434587),(1014,15772434575),(1015,11812593819),(1016,12617998506),(1017,9150566928848098377817),(1018,1067415241476407344),(1019,11476926618),(1020,119861331804371),(1021,103915594293390),(1022,96218677321870),(1023,96218408771726),(1024,544759811656337900638982529122),(1025,563003286044213277),(1026,8929264583050610270409),(1027,1058466323049865370),(1028,131953073455153),(1029,131951059410991),(1030,4464621029226829250616),(1031,14765744330),(1032,16308994235),(1033,68917073721256414755258518),(1034,972895730905194646),(1035,1094495120404332698),(1036,1085463728604979342),(1037,563017031415988253),(1038,1040449725315760270),(1039,13960339611),(1040,1026944424931451080),(1041,1058469622188753101),(1042,4464634545523806167096),(1043,11812593824),(1044,1026942225639637192),(1045,8412710711340798976150),(1046,114363102478511),(1047,96768768565390),(1048,123709085106318),(1049,14698070158),(1050,1080963428250878096),(1051,1026944424662982860),(1052,37783433413511580656353362),(1053,1116994424494465176),(1054,120410617782426),(1055,120960976511003),(1056,14765744338),(1057,1044962122311000233),(1058,136905506832565),(1059,544969643799085081),(1060,4353868498943659786262),(1061,544997684567400495),(1062,123705595478158),(1063,129207314825370),(1064,563016481593032729),(1065,563012083009781840),(1066,113813011087535),(1067,4612122919274396909600),(1068,126456253759655),(1069,126455783997590),(1070,4501537037571341279294),(1071,1117012568180719711),(1072,10738679953),(1073,981897978665754648),(1074,133603213492374),(1075,119861130412127),(1076,34156212967058508257304590),(1077,133603213525146),(1078,4464630040274307604542),(1079,963883579619401744),(1080,963883581632667694),(1081,1080981572138434655),(1082,846779546095444138),(1083,4612194984014454849553),(1084,1085463729074946203),(1085,123707608768654),(1086,4612231017210728382493),(1087,15100756113),(1088,134702859387036),(1089,118210788769881),(1090,119311374598343),(1091,4169401061505165950993),(1092,32342344752912631104413710),(1093,114363102445743),(1094,4243215057748501389391),(1095,1094498968963555482),(1096,32438814507037),(1097,1058466322915647686),(1098,436897547668422673),(1099,1080957378722119729),(1100,133605831098555),(1101,133056142303399),(1102,544999332492337208),(1103,4612167953619255418909),(1104,4612122919273658318877),(1105,120409141239986),(1106,810743601982406719),(1107,134702725243050),(1108,4612217503662866128958),(1109,1040449725517127830),(1110,436897547735916576),(1111,545000433077903385),(1112,4501550550020094935102),(1113,113809722359953),(1114,120960977207450),(1115,134156727894203),(1116,120407261945998),(1117,97318121816214),(1118,36876185524866912287842330),(1119,84672664223889),(1120,486447590205251631),(1121,102815746965565),(1122,133053390569622),(1123,563012083009585169),(1124,15772385499),(1125,133606434889882),(1126,132506655146153),(1127,563003285842886688),(1128,3579064710501799034897),(1129,995348850271780896),(1130,508960090381475872),(1131,129207784571087),(1132,35667112131297494145032214),(1133,1067482319471370445),(1134,4612122919274195189789),(1135,4501537035372318023742),(1136,6309335972843526832202),(1137,4543804501660713809402361021595788),(1138,1085496716839960731),(1139,4612217503662865891387),(1140,36876296263881447094837295),(1141,14497276114),(1142,13892796566),(1143,544997684231815238),(1144,13893066902),(1145,563003283695140889),(1146,50175956086733257059352658),(1147,14429716622),(1148,8966203116541158547657),(1149,6862972488833244708958),(1150,103915862720668),(1151,1058466873409659034),(1152,103915862761628),(1153,136900875386926),(1154,120957017759892),(1155,120410617757883),(1156,73450914556265487358607560),(1157,36574359983911165934452806),(1158,4612231017211601076286),(1159,1089973376754548902),(1160,614082943436801837508812193824),(1161,4612095880082298912797),(1162,436900847076179993),(1163,32438814482449),(1164,842266600015085719),(1165,123706736050222),(1166,127558852821161),(1167,15839617250),(1168,6899870506970986504334),(1169,14429937806),(1170,8265082711149895884847),(1171,133602676686911),(1172,8412701699742960402574),(1173,563012079787966481),(1174,13960339658),(1175,4169459615997507526704),(1176,4612194984015663161404),(1177,35667554925223303646330918),(1178,1035929081311772840),(1179,1035929081513132206),(1180,14429839514),(1181,136904701657257),(1182,127005942472854),(1183,1089973376754548886),(1184,1080992019110232231),(1185,131957301944492),(1186,8486475169637231820950),(1187,1040455773166624934),(1188,136905506963637),(1189,4501537040870748700734),(1190,8560329705974331457736),(1191,534850550051423518200377278608),(1192,1089997566144528534),(1193,1117026313418997970),(1194,8855446083207178027152),(1195,3468402267055859392541),(1196,125908511481958),(1197,7785075489943191248970),(1198,133603280773274),(1199,128107534688406),(1200,97315168149536),(1201,8375371313497647243314),(1202,3579091739247462580241),(1203,120409141239978),(1204,1067464173972308110),(1205,66499000446331959068418146),(1206,37783433377478385053810730),(1207,8523413693231168807078),(1208,12550815914),(1209,14429806746),(1210,1094503917571063974),(1211,1094503917638443174),(1212,1080977166776803345),(1213,101716571013289),(1214,121510666354899),(1215,842269349196808334),(1216,12617998496),(1217,837768498281513023),(1218,123705327009934),(1219,8264979100320718872634),(1220,282281160255261575416230772770),(1221,14429937839),(1222,436899747295911968),(1223,37783101264018667076845585),(1224,96768768688273),(1225,4612231017210728636476),(1226,102816149790865),(1227,842270998598623402),(1228,1085496717980590253),(1229,508963937866612783),(1230,4464630040274106179646),(1231,53332488675353),(1232,990912328639144093),(1233,1094503917571219657),(1234,1121523315976249510),(1235,1117026313418719382),(1236,8892398125847945208020),(1237,1058466322915647630),(1238,9150593984535890436142),(1239,9150422813659485626426),(1240,1117024664621293736),(1241,1117015863091470423),(1242,1117015867252736089),(1243,3579091738697908314141),(1244,1053910488633172043),(1245,8634085116382599127127),(1246,8929233021562488823895),(1247,11812593830),(1248,1310873),(1249,11745362070),(1250,128104850071694),(1251,31133418919791602168225814),(1252,292188609947429303471884066854),(1253,1008921775722152029),(1254,1103511113872875695),(1255,4501537037571341140015),(1256,436883252675215389),(1257,1085496714558021774),(1258,436899747497377824),(1259,4058765635258407272490),(1260,495422350444281870),(1261,4353827965996922167366),(1262,62126165450784),(1263,436899747497443360),(1264,8670996655768945770638),(1265,4612122915973982584861),(1266,7600761199081552486428),(1267,136901345820822),(1268,129204428857486),(1269,8265069165717538734161),(1270,1925349),(1271,1035941172315086919),(1272,103916198338710),(1273,1035945575932321934),(1274,9150666051479267508390),(1275,3800425643785434161174),(1276,114363102224526),(1277,11745362077),(1278,126459072635059),(1279,120960977207453),(1280,123706803404945),(1281,1080993118353195178),(1282,9150639029324163661929),(1283,1116991675178483832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bba4b7c96f0835 0x12dc1c74a09850a 0x1efc32d4a0b87da 0x2122506c6850cda) (w 0x13143354a0f847e 0x79c0dd4a118cce 0x9ae135800e9427 0xfbe0af83ef057d)) (q (w 0x1c5a50ac0690375 0x130c44e4a17832a 0x286e1aa89f69433 0x3ca50ec45d0911) (w 0x63c0794a1f87ee 0xc8619084d49443 0x19e226ac3df095d 0x21d2511c5f10732))) (q (q (w 0xc2c25c4a25825e 0x28a610286ec944f 0x2882515c287120d 0x28b60fa81f30412) (w 0x28be103818f03d9 0x20a2518c19503dd 0x20a61a2834904be 0x28ba43bc17710ed)) (q (w 0x5142284a2f810e 0x4544fa4a339406 0x28d608081b8822b 0x28824fcc01b13f1) (w 0x28de0dd81bd01fe 0x24f251cc3510795 0x141c2554a3b80d6 0x109c4bd8a1e947b)))) (q (q (q (w 0x72c0e78a1e92f7 0x9c613888b6947f 0x290600f8023102d 0x206a521c3d30425) (w 0x150c29785d3098a 0xe9c2dc830b0ba2 0x170c10988630baa 0xe4452185c10786)) (q (w 0x61c00e838e8a5f 0x290c431852f011e 0x12c1f7452f8426 0x290e34680f29037) (w 0x1a62522c20f03c1 0xba523c47f08f6 0x83c3834a498e12 0x293644686229497))) (q (q (w 0x194a527c51703c1 0x143c3124a51806a 0x19f40794a538a26 0x295e34580f294ab) (w 0xe2a52cc2130a7d 0x20a6185883d1052 0x9a613082690d6d 0x77a41ec20f11cd)) (q (w 0x27f40fa48e7841e 0x241c049813308b2 0x285c27f88b693fb 0x296e173849e942f) (w 0x124e22884931465 0x47e107811f03b9 0x14fa14fc29f08d9 0x11ec3274a3388fe))))) (q (q (q (q (w 0x11744604a5d8902 0x297e0ca84bc9183 0x1f32530c0d10425 0x11f415847cd807e) (w 0x3b441d4a638486 0x299628c83809077 0x14dc0fc81c30431 0x13c6278848883f3)) (q (w 0x24de38b893709ad 0x153c533c4cb09ed 0x29a625080e30afe 0x19745348a1109ed) (w 0x2344304a698bee 0x19401c80b294d7 0x186c0ca893694db 0x19ac283850d0cce))) (q (q (w 0x29be05b8a6c926f 0x11fc10889370a7d 0xffc37e83dd0296 0x112c52d4a718e32) (w 0x10c0ae82bd07de 0x1c6429f43ef85ce 0x186c4e6830094b7 0x296c283850d0cce)) (q (w 0x3cc2d283ef0f3e 0x1bf432f810502e6 0x26640b1866b07fe 0x19402580b282e7) (w 0x1314265827a8603 0x7f4512861a84f7 0x14924e6c66b03ee 0x9ec293839d0b0e)))) (q (q (q (w 0x1e7c1f785a502de 0x17dc32e86310a5a 0x198c0b189cd0cd6 0x151432d835b06ae) (w 0x11621abc6690cca 0x186c097835b850e 0x19ac285850d0cb2 0x5cc1ab853e8b0f)) (q (w 0x161c38c83ff0dfa 0xf743318a710c02 0x1e8c30d41738cca 0x58c0b98357841e) (w 0x5ce3328a710c02 0x1bf421081c509f5 0x15da210c66907fe 0x9ec27a44fb8736))) (q (q (w 0x10041f785a502de 0x1bf42fb865d0f3e 0x58c335866907fe 0x198c53886010842) (w 0x1c641ff86fd0a7e 0x198c53886010b0e 0x18040b9835707ba 0x5be332816314e2)) (q (w 0xfbc2d280c70439 0x198c4e685450cb6 0x5cc3cf853e82e7 0x1c641ff86fd0b0e) (w 0x198c1ee866502de 0x186c063871282e7 0x124c0c0812f0b4a 0x196c33183dd02e6)))))) (q (q (q (q (q (w 0x5bc332866b0a8a 0xffc1ee893682df 0x29bc2d2417382de 0x15241abc0c70b86) (w 0x151432d8669043a 0x11fc0b9853e87df 0xffc37e816f0c02 0x1e8a0b7c6650e32)) (q (w 0x180409781738926 0x5bc10782110c36 0x19120b7c66307ba 0x2dc18087290e86) (w 0x8640e385c3043a 0xffc33486fd0a7e 0x21d2180c16f08e2 0x7f430d812f0926))) (q (q (w 0x161c180440183ee 0xc0633183dd0802 0x1784210c0810e51 0x19aa27ac0b7017e) (w 0xfc24143018602 0x31c05f85a50bc2 0x15d42f04587816e 0x1d0e22d891e8aeb)) (q (w 0x5bc33183dd1096 0xc0618086010cd2 0x19ac33486fd14d1 0x36e06d8826926f) (w 0x24dc0e385c30a8e 0x5ac30081770b4a 0x107c0b1817102ea 0x5bc33483ff090a)))) (q (q (q (w 0x51c43a43018602 0x4bc2288a030926 0x24de3a18488904f 0x273626188b71421) (w 0x209c534c2110c01 0xc04107861b090a 0x5be1ee866302de 0x62c0ef807b0e51)) (q (w 0x149405b84c30976 0x1bb20efc1fd0e26 0x95c4064301851e 0x132407283010aee) (w 0x17dc32e86310996 0x186c0fe853f09ee 0x396284841f08ee 0x219c069803f0fa1))) (q (q (w 0x11dc072853f0f4a 0x19ac20f88530a12 0x71c06d85c281cb 0x5c40ba85a501ca) (w 0x1bf4244816302ee 0x19a420f847707fe 0x12142a3866b08ba 0x36c425860081b7)) (q (w 0x5bc335845d0cd2 0x7dc05b898081b7 0x133430d8219043e 0x19ac0fe83ee81cb) (w 0xc06049830c84af 0x226426b82710b2e 0x95c261c61b032a 0x178404188608993))))) (q (q (q (q (w 0x1c641eb866a89ef 0xffc37e80db0cca 0x7c206dc16f08ee 0x83c26143018602) (w 0xf7c33380db0aef 0x1e5a06dc3dd02de 0xd5a0b7c6670f52 0x1e5e3898357818a)) (q (w 0x84c0b747d18cd6 0x1994238866b0a86 0x1992406c0db0a82 0x150c2a082130dba) (w 0x8c4fe484b81b6 0x214e13980e71406 0x2034425850b0cb2 0x19ac07281c107fe))) (q (q (w 0x196c3e8861b104e 0x198c06d85410a86 0x133c186480d87ba 0x1ea445b889910a6) (w 0x1f4430d8827101a 0xffc1ee80e50382 0x19ac2a1865b0a82 0x2962406c66301b6)) (q (w 0x209c30d850d08e2 0x20340b586010a86 0x36c33585410cca 0x47a425c3dd0cc6) (w 0x1564145811f8336 0x212c26f80e30afe 0x161c30d850d0436 0x5c43008401104e)))) (q (q (q (w 0x1974331880d02d6 0x150c32d83dd0bee 0x36c2a086650cd6 0x66e2a18a5881c7) (w 0x1994335850908e2 0x203607180db0a82 0x11c440684030911 0x1504332866b08ba)) (q (w 0xfd2406c0e301b6 0x86c1ce839b033e 0x117428486ed0a4a 0x212e28486dc87eb) (w 0x18c424382d307e9 0x5ac300858708ba 0x121e096887487eb 0xfd40fb81fd0c36))) (q (q (w 0x5ac300884b0806 0x38c1ef880d02c6 0x150c32d821309ce 0x150433284710cd6) (w 0x50c3ac40e381b6 0x6e43d1830101f6 0x65444c8a17099e 0x199c0c9c193116e)) (q (w 0x1804413866307be 0x38c10782110c36 0x36e1ee80db0a82 0x4dc501801f0e51) (w 0x70c05b854f0b86 0x13343898581038e 0xf742fb865d0c36 0x36c1f0857f0cc6))))))) (q (q (q (q (q (q (w 0x150c33485450cca 0x4dc0998a0281c7 0x19740e281c30a9e 0x15fc33183dd0bee) (w 0x19a42a280db07c2 0x3840a741378a86 0x153c08289f501ea 0x4dc10c82010406)) (q (w 0x764413860108ea 0xf742fb865d01c6 0x15fc2ac86630cc2 0x151433280db07c2) (w 0x4cc45340e18a86 0x38e45b819509ae 0x1492082c39d09f5 0x1e5c32d41378e86))) (q (q (w 0xe7630d80e10603 0x31c05f84f70b49 0x8142ba43f5816e 0xfd410e81f70807) (w 0x1364071866689ef 0x13dc1ce44fb8cd2 0x38633180e10cb6 0x1994413816b0c01)) (q (w 0x161c08f821a873b 0x5ac0b8828b0c02 0x150c2a0865b0cca 0x14342ac85f70cba) (w 0x4044df411f83fa 0x58c33086010517 0x4da2acc0db01c2 0x15640b3816504f6)))) (q (q (q (w 0x14340fe811f0cd2 0x198c1ee85f70cba 0x38406d83e10afe 0x4bc080815a823f) (w 0xfd438a87270c02 0x15142a0865b0cd2 0x197408f861b073a 0x198c33083dd0bee)) (q (w 0x58c06d83e10abe 0xa2c33040e181c2 0x199209bc0db023f 0x150c2a082131296) (w 0x59e2be80f882cb 0xa3c18d84c50ab9 0x1bb4292848904b2 0x1424237845d0da6))) (q (q (w 0x1314265898884b3 0x11740b881750a4a 0x364256427b8a12 0x159c1cb83170e62) (w 0x3e40f584c5051e 0x108c212854f0afe 0x11bc22e86d30912 0x14240b240d98a12)) (q (w 0x1974318825883d7 0x7ac33481fd01b6 0x9ec334425981c2 0x1974332825903d6) (w 0x7f407080db0bee 0x13d438942598c36 0x1c9c09b860084f7 0x131426580f90abe))))) (q (q (q (q (w 0x19a406d85f70cba 0x70451a413782c6 0x14fa147c5870436 0x3842848525087a) (w 0x170c13d81370e32 0x151432d86690a92 0x186c0fe82590a82 0xf744e68524826f)) (q (w 0x4dc0f586690a12 0x96633280e108ba 0xa2c13dc9cf0c01 0x196c1fa821d02c6) (w 0x198412c85450e32 0x4dc070850901b6 0xb4c084812084b3 0x197407286d30912))) (q (q (w 0xc5e22e846f0bee 0xa2c39181010229 0x197431880d8822b 0x199433481d90bee) (w 0x80c10285e103d6 0x4dc12c81f70402 0xa2a06cc0db01c2 0x19841ee87230932)) (q (w 0x1406f431b81b6 0x9ea06fc14f02a2 0x142406c87190636 0xfc43d40d981c2) (w 0x5ac0bb86010b4a 0x17840f586650a8e 0x3640708137040a 0x10bc42141eb84b2)))) (q (q (q (w 0x1c64243827a872f 0x7dc06c816303d6 0x384284813704b2 0x4de2c3821c81b3) (w 0x1494251819f1311 0x4dc0b881750436 0x4542a1865b0b0e 0x19841ee85f70cba)) (q (w 0x117406c850901b6 0x7f40cfc0e10cca 0xc27241eb8c36 0x293c00284a700b6) (w 0x139c383814f03ba 0x142406d85f70c62 0x5ac0fe80d90a66 0x1492001c0e1023a))) (q (q (w 0x19a410c800589da 0x7ac300816b0006 0x364284861b03fa 0xe070866508ba) (w 0x16e1008203062d 0x139c2a1865b026e 0x4de070866501b6 0x40451085010371)) (q (w 0x21d4091893b0e46 0x4dc0b1819f03ee 0x19841ee865f022a 0x87209bc00301b6) (w 0x150c32d83f500b6 0xc07080db09ce 0x199409b860102d6 0x6540d584d680b7)))))) (q (q (q (q (q (w 0x19a426c8667116e 0x3641ee800300b6 0x71422f854e8007 0x14240fc821909da) (w 0xa6c26b405b83fa 0x47402d87270332 0xf742fb865d03fa 0x157c2bf80e10a12)) (q (w 0xc6c30080db01f2 0x150433484d90cce 0x199c261800301b2 0xc2a0866909b2) (w 0xe33583dd01b2 0x25fa02dc5091295 0x6e45108045011a 0x180439181010a02))) (q (q (w 0xf7432f82111276 0x83c30d80db0cc2 0x45430040d98006 0x36c33083dd0422) (w 0x38624280d90006 0x126424b881b12dd 0x84430087230202 0xc06c80e10cca)) (q (w 0xe1ee80db0cc2 0x161c33584010439 0x1c8a06cc5430cb6 0x265a06dc46f0e8e) (w 0x64c3d440e1825a 0x1984389861b00b6 0x364331845d01b6 0x84c32d866b0b0e)))) (q (q (q (w 0x11c449b405b8a86 0x121408a8661083e 0x198a06cc05b0cd2 0x107c23880d9143a) (w 0x19a424281150cc2 0x19aa02dc66b00b6 0x21c2f040d98e26 0x8740fb820503e6)) (q (w 0xc220811b01b7 0x110408d82c481f3 0x4de0fb82050bc2 0x64e266861b0432) (w 0x37c07a871102dd 0x37e2a68557029e 0x1ec04583e50cb1 0x196c22c873904da))) (q (q (w 0x41c06f416f8a86 0x19740b7811b029e 0x7042a182130bee 0x814101861b0bc2) (w 0x39410e87130402 0x11d42a1865b06ae 0x77c50840df8c02 0x8640e385c30a4a)) (q (w 0x41e3a186690a1a 0x141c255818b05bd 0x186c4e680e30cce 0x7040e385c3020e) (w 0x37c33480030432 0x1784066898081c7 0x7f4102861b020f 0x862071c0e303ee))))) (q (q (q (q (w 0x11d448f845b09e2 0x186c0fe86690c02 0x151c06f80e309f6 0x37e02d848501be) (w 0x198a071c08b11fd 0x142429240df81be 0x186c4e6813708ba 0x66c33480031182)) (q (w 0x180423a850908ba 0x3e209bc0df00b6 0x36430d845d0a12 0x11d42a1865b06ae) (w 0x5be45384d681f3 0x186c08d88b7032a 0x11d400188c10882 0x1364333845d0a12))) (q (q (w 0x180409b80f90cd2 0x36a02dc0df00b6 0x16c33540db87ea 0x37e02486f080b7) (w 0x6e407cc1c10431 0x4de50884ab0316 0x4040ccc1310aa9 0x11cc33086450337)) (q (w 0x16520cfc66308e2 0x186c0d5c1950126 0x142c28686670cb2 0x150c109853f0a0e) (w 0x40409b8666838b 0x7f4286800307ce 0x222c32241378cd6 0x77611f82c3054e)))) (q (q (q (w 0x6f40efc0650b85 0x7ae10c81c1038e 0x107c48581dd0919 0x143429f81370cc2) (w 0x19ac0e286690006 0xbdc0c5844c826f 0x37c25484ab10ce 0xf9c08086671422)) (q (w 0x2ac37840df8006 0x102c2ca80f510ca 0x19841f5841f032a 0x19a4001853f01be) (w 0x1962055c66b038a 0x141c28586670356 0x19ac09b861b0156 0x2ae3008663033e))) (q (q (w 0xe7c32c80e30bc1 0x41a06fc3910726 0x16a071c1f7040a 0x77c0dd40ab8156) (w 0x864083c1c1038e 0x199c50884ab0316 0x84c2a186690006 0x7f423a853f026f)) (q (w 0x3d40f5419f8cd6 0xf9c330841f0816 0x19ac00181fd033e 0x14fc10985430cd2) (w 0x38c109419f88ea 0x19ac30d813701c7 0x3d407c8710826f 0xf9c330841f0816)))))))) (q (q (q (q (q (q (q (w 0x67c30d80e3026e 0x14fc10985430cd2 0x38e33584750006 0x199c32c834d0c35) (w 0x38c283850b0a1a 0x2772071c05b0cd6 0x38c05540f98382 0x150c18040ab8cc6)) (q (w 0x199c26c866901c7 0x196c27b8662826f 0x4dc30d86690a86 0x1bf209bc66709b2) (w 0x198c09b83e701c6 0x8740fb876a81c7 0x38c30d819f832a 0x1bf42a1865b06ae))) (q (q (w 0x38e331813707ce 0x1bf426c83e70ccd 0x38c33541378cd2 0x64a055c05b0156) (w 0x142422e846f0006 0x64e032893c81c7 0x230430d80650de5 0x71c2e181930c02)) (q (w 0x59433480e30382 0xfa41f680030a12 0x19ac02d80ab0876 0x11bc27884cc81c7) (w 0x161c32d416588ba 0x594334854301b2 0x19ac00188c10c02 0x13a429240d98c36)))) (q (q (q (w 0x19a451881f70912 0x36c32d41658a56 0x110408d81650a86 0xfb4237800308ba) (w 0x364335852b0876 0x16e02d80ab01c6 0x11cc322804313d1 0x18040bb85a502c6)) (q (w 0x20f2055c05b02d6 0x2ac2a1866b0426 0x4bc4c840d98cc6 0x58c06c80db8c36) (w 0x5dc2d2816b0c02 0x198a06cc66300b6 0xfc05840ab8156 0x242c004840a81c7))) (q (q (w 0x262a68557083e 0xfc0af41658386 0x2ac00441ab8202 0x5ac0ba80d90cd2) (w 0x17dc001805b02e2 0x19a420f8a670cba 0x6ac330816501b2 0x58c00185f70cba)) (q (w 0x5ac300817502e2 0x19a402d81770b4a 0x2633580d90156 0x1eb2055c7ed13d1) (w 0x224143803b004e 0xe4c1cf86590bc2 0x14a422d871c81b3 0x16940b181fd01b2))))) (q (q (q (q (w 0x24295866302ee 0x18042a1865b0cd6 0x58c06d805b02d6 0x5dc2d2816b0c02) (w 0x45206cc66300b6 0x2406c86fd026e 0x5ac30084850cc6 0x7dc243400980b6)) (q (w 0x36e237883c81b3 0x117401f827502b9 0x5ac30081630006 0x11bc02d81770b4a) (w 0x2633580090a2e 0x5960e081010e21 0x58c00489950c35 0x5dc2d2816b0c02))) (q (q (w 0xec3a5400980b6 0x5c6098875480b7 0x95a0bac28713f9 0x6ae00486650a82) (w 0x6ac30d83f5033d 0x2433285450cb6 0x62c09981ee833f 0xc10e81f70956)) (q (w 0x141c2a086691422 0xfd4335819f0cce 0x151432d81ab0c36 0x186a0cfc0090cca) (w 0xfa426441ab8356 0x24332819f0a82 0x19ac0b280e48387 0x1c6413d81c30356)))) (q (q (q (w 0x19ac0cf86630a12 0x7d2072c0090cca 0x62c09680490e02 0x198c28480030956) (w 0x284433381ab0cd6 0x2433285410cd2 0x1912072c19f01ca 0x142438c80e510ba)) (q (w 0x1994335819f0cc6 0x198c284827b0012 0x19943358719033e 0x5c433140e58012) (w 0xa2c3cf419f82c6 0x3940b1819f0357 0x70c23b811e8387 0x1c6429f80e502c6))) (q (q (w 0x1994335861b0a1a 0xb9c46b411f8012 0x198432283e70387 0x11ec23f84810cc6) (w 0x71630081690b4a 0x1c6429f80090cca 0x47c335861b0a1a 0x776004866501ca)) (q (w 0x1740c685710e4d 0x158c1c9839b0956 0x18040ee86671422 0x186c28681fd023e) (w 0x196c00185f70cba 0x1504334866b0a8a 0x17607280090cca 0x5c43cf83e70155)))))) (q (q (q (q (q (w 0x47e07281630cc6 0x11dc33081650435 0x196c02e83f5023e 0x36400486650a8a) (w 0x58c0048665038a 0x199206cc05d01ca 0x116208fc00914b6 0x28ac14381f5096e)) (q (w 0x47c28586590126 0x17433586630266 0x19ac38c83d701b2 0x36606c80090cca) (w 0x196c02e80df0a4d 0x15043348a110a8a 0x19ac06c86670a0e 0x6ac33180090cca))) (q (q (w 0xdfa06fc0e502c6 0x12042d2864505ce 0x39406f860102d2 0x14fc00486650cc6) (w 0x36433385070e32 0x37e00486650cd6 0x1740fb84030cd5 0x180206fc66301be)) (q (w 0x11e423d86450f4a 0x199c28380df0a7e 0x3940b1805d01b2 0x24332866b0e32) (w 0x15143e8865a80bb 0x198c09b84fb0c36 0x24332805d0a82 0x37e276821a81b3)))) (q (q (q (w 0x19a42a2865b06ae 0x24332805d0a82 0x5a40e185a481cb 0x198c09b819f0c02) (w 0x24332805d0a82 0x644147411f81b2 0x196c4cc83970eb2 0x136433386fd0a8a)) (q (w 0x1742a081370cd2 0x149a0b2c0090cca 0x123c4a6418d8a56 0x1d6c0828255123e) (w 0x594300818d0e2a 0x4dc06c80e5023e 0x17dc32e86310cc6 0x196c1ab86fd0cd6))) (q (q (w 0x1504334805d0a8a 0xfba06cc0090cca 0x39600486650a82 0x1bf206fc0df0319) (w 0x17407281630516 0x39600486650a82 0x4740f0883f0889 0xc30d80e50c02)) (q (w 0xe4406c852b0a66 0xd5c06f83930cb2 0x196c2a0866900ba 0x24332866b0a8a) (w 0x654045852281b3 0xe7c32c85e101b2 0x19ac06f83910726 0x199c2a2865b06ae))))) (q (q (q (q (w 0x1504334805d09b2 0x186a06cc0090cca 0x3640fb81fd1022 0x19a402e84d90cce) (w 0x2433285410cd6 0x65404685948013 0x844300820f0c36 0x4041f1405d8012)) (q (w 0x24108860101b3 0x3941f5817281cb 0x83c30d812f00ba 0x17600482110c02) (w 0x19441d812d12f5 0xfa408088650e22 0x1804107861b0aee 0xb7a072c0090422))) (q (q (w 0x1f2c4d0410580ea 0xe7c32c85e1023f 0x28442b183910726 0x150433480e50cce) (w 0x17429b85310006 0x4de004820f0c36 0x199402e86ed0cc5 0x22c4b54165826e)) (q (w 0xe4c1cf86590bc2 0x4dc33281650722 0x24107861b0006 0x209209bc05d0cc6) (w 0x28f4330818b020e 0x199c1f68a11022a 0x150c332866901ca 0x17409b865b0a8a)))) (q (q (q (w 0x14dc00182110c02 0x4b44b840038012 0x396022816080bb 0x8142f080830ac1) (w 0x7dc004820f0c36 0x24534866b0006 0x2607e89a48007 0x41e0fe820f0435)) (q (w 0x115208ac20f0a7d 0x1dfa09bc46504ee 0x165c186416580f6 0x83c36c41738982) (w 0x1b044aa82bc831b 0x6ae0b58712833f 0x70e0fe820f0aa1 0x4520e2c20f139d))) (q (q (w 0x83c14d41dd88fe 0x7861f3896e83bf 0x11643f6801f1251 0x7be0fe899283d7) (w 0x11520fcc22f0aa5 0xbba100c13d028a 0x83c3c1420385da 0x95626c8666845f)) (q (w 0x266a12bc1171239 0x69c0dc4259883e 0x1944c241a38346 0x9ee07d890e84eb) (w 0x17ca147c03513b1 0x1a6214dc5ef098a 0x19ca153c6ff0f4e 0x19da162c5090a16))))))) (q (q (q (q (q (q (w 0x138435842ed8a0e 0xe4c33c42ef89ba 0x18c3df43018d6a 0xc6e0438a2c862f) (w 0x7c40fa813f0419 0xd5e23d84b483e3 0x149a1cbc0490ff9 0xbb21cdc3930a16)) (q (w 0x141c35242ed8a16 0x1204324439d8a12 0x11e4237865087af 0x168c16585b087c3) (w 0x144435943e592f2 0x1932176c2ed0cf6 0x1a2a1f7c48108fe 0xfe4325894d08fa))) (q (q (w 0x10621fac3f7046a 0xb3432344018866 0x100e1e583cf0726 0x16ea205c4790b99) (w 0x3ec0af44198422 0x14fa212c17d0847 0xe544ef442f948e 0x24ba21ec5eb0867)) (q (w 0x5a4147444182d6 0x120423a8650851f 0x11361438454888b 0x182a22fc2110c09) (w 0x180c2ff8611111a 0x123e1c989d4890f 0x125e2db83930b4d 0x12662f682050d5d)))) (q (q (q (w 0x239a251c2cd10ad 0x22442ef44a98316 0x191c03e85de8957 0x130e286867a895b) (w 0x176a264c0ff121d 0x1c4c32b44cb91ba 0x139608d89d8899b 0x13a633b83950bdd)) (q (w 0x1262276c351119d 0x10f224cc21b0dea 0x10f6353867306a2 0x189a278c1a501e5) (w 0x130a27ac6af0a1a 0x136432944c38a32 0x7240c88a1489ef 0x2fc063859a89f7))) (q (q (w 0xbbc12a86688a03 0xbbe1c986a084ab 0xb1433d85150d51 0x193c22e8650858b) (w 0x1984270869c8a47 0x84410e454d8f52 0x154604088be8a9f 0x19ca2aac0bf0bbd)) (q (w 0x6f22abc6a90726 0x138426a45598eea 0x15760a3845089ab 0x22c203fc07f0a95) (w 0x4f4079454b88fe 0x1dcc28b8a428abf 0x15c628786a88acf 0x15d630c85170c9d))))) (q (q (q (q (w 0x15de315811d0d4d 0x15f635385150cf1 0x1ad42f8889f0cf1 0x18922bfc62b0d4e) (w 0x23744f245818a1a 0x18b22c3c3cf01ee 0x1a8a2e1c5170a12 0x6f22fbc627023a)) (q (w 0x137c34c465b80ca 0x130e261872e8cbb 0x14343ae46618a7e 0x143435946f38ee6) (w 0x141c31446f58a26 0x195237ac6f50c5a 0x10f433146ff89ba 0x17041af8654887b))) (q (q (w 0x1c5628a88bc8e0f 0x18aa38cc66f01e5 0xd7c2cc471d86be 0xf3438382cd0b6a) (w 0x16ac07947278796 0x181c0a0827e8b57 0x17541af86b48e5f 0x1c7638e85bc8e63)) (q (w 0xf3c1e5839301ed 0x1c9c1c987308e73 0x17541a9866a8e87 0x1d0e3a187388e8f) (w 0x191221ec47b0879 0x138c33846ff8dfe 0x138c350474b8cb2 0x137432c475b8cd6)))) (q (q (q (w 0x13742f047738cf2 0x148c32b47758be2 0x199426e86ac8a47 0x1e5e46583e88f07) (w 0x189a2c0c5c30b01 0x28223cfc6a30a2e 0x15c435947a78fda 0x1604354439d873a)) (q (w 0x145c34c45718b86 0x5b436945c38c46 0x1edc22a416d85aa 0x1eb61c988d48f53) (w 0x125c33d87f30805 0x18aa201c7270e86 0x1a72393c62309b6 0x1ac23a1c4d909b6))) (q (q (w 0x13642da47cb89be 0x26c41bc88048fa3 0x25641e380bb0dc6 0x132205dc3ff049a) (w 0x1f2c34f437981d2 0x1b8e29f84c98e86 0x19523a1c4d90d59 0x137c34d44f789ee)) (q (w 0x193426f86528f97 0x201612683468fe7 0x1872406c4c9085d 0x1c2c515481b930e) (w 0xbb41ce88258512 0x20fe283875c904f 0x1a2a421c5e701e5 0x138c331484b89b6)))))) (q (q (q (q (q (w 0xa0c49648538d32 0x173c1a9866490af 0x22364dd866290bb 0x19923a8c0810ea1) (w 0x1782448c69b09c6 0x186a44fc5e909c6 0x2ba45ec5bd06a6 0x11c1a748bf8102)) (q (w 0x235e01c83729183 0x23da1e4c0390791 0x11c16448f78072 0x23c3d0882891ff) (w 0x136c353490b8616 0x247603586c2921f 0x24b62da80350ca9 0x9aa497ca510b65))) (q (q (w 0x52414f41198232 0x9ae0358a128293 0x78a02dc17900b5 0x83c48941e3841e) (w 0x244e1078a4e853f 0x26da49bc3c314c5 0x32c1d2494b8772 0x118e28a8462874b)) (q (w 0x263a138c18f04e1 0x84436445158772 0x1f4e28b87d28d93 0x4824aac1a713e1) (w 0x145c0e2412187e2 0x11062408440838b 0x542147c481051d 0x84410c41518902)))) (q (q (q (w 0xb861dc82e092d7 0x1c021dcc50f09a9 0xf0438a44d58092 0x1c0610787d28a1f) (w 0x274238ac8270de9 0x14dc06f47d3841e 0x209e00e87de81bf 0x3ca053c0a71245)) (q (w 0x13742da41418282 0x117434049798b4a 0x188c121861892f7 0x167c28c85a6930f) (w 0x263e4d7861a9313 0x264630e83990bb5 0x264e31686ed0c49 0x265e33183550b99))) (q (q (w 0x27d23bcc0fb0ef1 0xd4430f49998202 0x1f042f2461b8c36 0x1a6c23e86508f83) (w 0xd443df46bd8d7a 0x1aa419f86a09343 0x1a9423b869c934b 0x1aa423b86a0935f)) (q (w 0x19fc23e86489363 0x26ee23e8656936f 0x28224d2c9a50d65 0x132c30f49cd8092) (w 0x11dc31144cb8c5a 0x11dc2f549cf8c4a 0x11dc33949d18bd2 0x141c35a49d58ce2))))) (q (q (q (q (w 0x27a626d811493cb 0xf424f8c5150b3d 0x9ea050c8e70142 0x43c05d427b81d2) (w 0xba05dc3c7128e 0x164c4a943d1885e 0x1a822c9c30b1082 0x11c431149539376)) (q (w 0x11c433f49bb8c4e 0xd4452a49fd8d06 0x1a12501c759140e 0x189a503c61f0a26) (w 0x144c3154a118a26 0x18aa50ec6b11427 0x136c343461b8c36 0x1f42874a318cfe))) (q (q (w 0x293e07d89be947b 0x1ea614287a9069d 0x135a528c0c50b79 0x232c52cc3e904e2) (w 0x1b6c4324a5b832a 0x5143db46db832a 0x1240ae8455057a 0x1df2531c131050a)) (q (w 0x1944e14a6780ca 0x29a6108860e9387 0x2d2537c3c50a8d 0x1144904a718072) (w 0xf1453389b494e7 0x13940fa4a759316 0x9161c8824489cb 0x5ac29f84ef1335)))) (q (q (q (w 0xd441a2800289df 0x62c0f14a778696 0x18620f1c85b023a 0x1942dc44ab8956) (w 0x4c41ad4a798102 0x29ee289861886b7 0x29f63fe82010311 0x29fe31581ab0d69)) (q (w 0x2a06315850d0d69 0x144431588cb0d61 0x144633c857d0a32 0x2444108843d0a7d) (w 0x19406e443d8dfa 0x4b43be87650f9a 0x2744108886c8afb 0x24461ca85d90bde))) (q (q (w 0x196433b821106ad 0x10f448886030ce6 0x10f61e2857d14b6 0x7d40f9873511f9) (w 0x296c1f5843d0266 0x18441708600887b 0x15f4108842e8afb 0x2d40648063136a)) (q (w 0x1bf41e280470906 0x26b42c185fe8afb 0x1ca22c1c3c50422 0xb8439e49118192) (w 0x5ec0318a2f0eb2 0x1e8c05a8023072e 0x26d402386ef0afa 0x29bc52d843d1222))))))))) (q (q (q (q (q (q (q (q (w 0x160c1e84397878a 0x29cc3be457d8dfa 0xe941cb857d025a 0x100a1cbca6f087a) (w 0xe941f583970f4e 0x29bc52d843d1222 0x28bc0bd8718872f 0x4b402287a30ffa)) (q (w 0x100c36486028807 0xe5c2e285a7038e 0x29bc21e83a51222 0x8cc18e8944872f) (w 0x1b6c201c2510622 0x1c3c49c806b008e 0xe4c4d84397872e 0x13241e8443d8796))) (q (q (w 0x160e0bd80f28afb 0x296221ec43d0a7d 0x1c660ca81f5025e 0xce24a2c8b10ce1) (w 0x186c05a82fd00c6 0x18a449c80450006 0x13241e2820f0e12 0xe5c524880d135b)) (q (w 0x12043d3864c93a3 0x29241f5853f08fe 0x1e9c03589508f4f 0xe5c4d684c913a2) (w 0x2684031877a8f4f 0x2686001853f135e 0xe5c26489ad0a7d 0x28be46789b093a3)))) (q (q (q (w 0x7240794a5993a2 0x574006817b00f2 0x7244a7400d8f9a 0x4944fc80f305ce) (w 0xc4419180fb001a 0x1242b98a77118a 0x17343278069001b 0xd2c23b847d0d1a)) (q (w 0x34326407986be 0x1a64365847900d2 0x29641a580790d16 0x13241e289a113a2) (w 0x29bc3d38397135a 0xd444e68738801b 0x1f8c22940798006 0x4c41428049057a))) (q (q (w 0x1cc40f785d08623 0x1a439c871d06be 0x1f3403c83110806 0xfac3d3800d0262) (w 0x23ea006c39714de 0xe5c03cca49148e 0x114e0fe80de83df 0x136c35087a78726)) (q (w 0x7bc4a7c7270fc7 0x186c4c641ef872e 0x14fc4c6c3c51272 0x26864e7862d0726) (w 0x10f610783510879 0x26b636584770b99 0x10f44e8c9390005 0xe5c0f7894f1342))))) (q (q (q (q (w 0x1c9c519862283df 0x23ea21ec7091492 0x11c38749a1872e 0x11fc240864d14b3) (w 0x233c1a880031342 0x1a824d0c3971492 0x1c245248a339466 0x10f43f189a1072e)) (q (w 0x125422a443d872e 0x4c41428171105a 0x167c2518618892b 0x125409887cd0c5a) (w 0x1f8e0bf8a4e8947 0x2ae09884930155 0x13ec36588df0b81 0x1ce41a8835f0006))) (q (q (w 0x1f341e284a3041e 0x2ac50f84950262 0x10f44a787e30e3e 0xe5c537800d03de) (w 0x7be10a889c801b 0x18a431684c50736 0x233c3164215841e 0x83c2a586708737)) (q (w 0x2512249c61d087b 0x191a251c61d041e 0x128c4ea847d0622 0x124c52483eb0ce2) (w 0x3ec0ad449394de 0x136c0ee44a382fe 0x187421e8a4883bb 0x7760ee861c887b)))) (q (q (q (w 0x275423e89cd0c8d 0x19c40ee8a4913d2 0x125432341dd8c3a 0x14fc33889d508fa) (w 0x187426d820f087a 0x29bc1cb800d0ce2 0xbb452d84c2801b 0x8c3ef400d801a)) (q (w 0xe4408f439792ce 0x152e14387de823f 0x1f94293811f0bb1 0x185430583df098a) (w 0x47e10886110c1a 0x7401189210ef9 0x7dc08f85278fbe 0x1c7e00684c9072e))) (q (q (w 0x7d451083f50a7d 0x7401187e312fe 0x1c7c1e887df0506 0x152c00684c914de) (w 0x6c46143d1801a 0x13244c5870f023e 0x15f408fc3d1001a 0x290c2c88a5687a3)) (q (w 0x740fa818f12fe 0xe441c687e3025a 0x29bc08f83d10796 0x340ba800d0992) (w 0x47c53a83d0823f 0x271a08fc00d02ea 0x10bc52443d180c6 0x1204494864c87eb)))))) (q (q (q (q (q (w 0x113c29f83fb08fe 0xfac40682870fda 0x132408f87091492 0x116c3f4442f801a) (w 0x1f5a2bec44f071a 0x20020f7c4c503de 0x13141ef81ef0722 0x188c314862d0c4a)) (q (w 0xa0c32743df841e 0x193238fc47708fa 0x1c7c34c84790506 0x14fc1e58391071a) (w 0x9140f743df87be 0x7be10786290c5a 0x916311847d0c31 0x131626282870af9))) (q (q (w 0x14fc23e83110ca5 0x7bc1f584c50d3a 0xc4432b44c587be 0x1314350853f08fa) (w 0x10bc1f583df03de 0x29bc00684c9023e 0x47c1a889d0823f 0x25840ae411f885e)) (q (w 0x23ec1438a4683df 0xf4430c43119492 0x83c31182830ef6 0x296c00184c707a3) (w 0x9144b089b087bf 0x8c141828702ba 0xd4418883df003a 0xc2c37e8a5b0006)))) (q (q (q (w 0x3408f838b071a 0x136c22986a08623 0x296c29f838b8e4e 0xf7e1888391023e) (w 0xa0440b8a390005 0x11fc2408a470c9a 0xe44524870907be 0x3408f831114b6)) (q (w 0x83c1c8898c885f 0x1a44d6445394b6 0xd7c4278a770006 0x341e288d306a2) (w 0x131e1a883b4898b 0x131418583850006 0xc44217845307be 0x1bd208fc00d023e))) (q (q (w 0xe72188c39d0512 0x3408f86f51456 0xf7c1c282ea87bf 0x47c1ce86f50622) (w 0x15c2175c3eb001a 0x47e175811f14b6 0xae2188c00d109e 0x14344c342b985a2)) (q (w 0xa1c26343df93de 0x34188830b0006 0x234006c11f05d6 0xe742648079023f) (w 0x85446789a480f3 0x47e08f839d0926 0x135410ac06b0805 0x3408f83510006))))) (q (q (q (q (w 0x132a03cca6f00f2 0x47e1e28a47022a 0xf3c2c382c3103d 0x22408f8a490f9a) (w 0x23c03c411f803e 0x1fac0064079801a 0x193a03cc07907d6 0x1bba175c47708fa)) (q (w 0x5ba188c0210032 0x340ca88b7003e 0xfd20b7c3e900f2 0x1ce21fac7090df6) (w 0xfd400f87cd0622 0x1bf40ee800306a2 0x5bc37d800d14de 0xfd60b783f483bb))) (q (q (w 0x136c34c806b03c5 0x3403d83f50e4e 0x5bc37d8a4903ba 0x260c0c8826a83c7) (w 0x14fc51789d487eb 0xbbc338442f8df6 0x1cc2177c4db0716 0x273a1c5c75d09f6)) (q (w 0x10bc1c5853f0e26 0x57443c816307ea 0x3400c801f0fc6 0x78c17781dd0df6) (w 0x5be0b78a6f00f2 0x1bf40018351023d 0x5bc00680930ae2 0xfa40b7859314de)))) (q (q (q (w 0x109c139411f80f2 0x1dac3da820d01d2 0x654010801f010e 0x7764678a3282df) (w 0xc1a884c3087a 0x340b787091492 0x78e37e8079023e 0x19820eec4c303b9)) (q (w 0x47c0b7870905de 0xc521c5c00d00f2 0x1b2c35080690726 0x7741a5838b08fe) (w 0x1ec26182ef087a 0x5bc5248709078a 0x3403c811f03c6 0x6400f83ae80f3))) (q (q (w 0x3403c816f8042 0x195a03cc11f14de 0x23c006411f8a1a 0x3142cc400d80f2) (w 0x1944308079818e 0x77605b80af016e 0x31453c41e3801a 0x6405980bf05df)) (q (w 0x360f1800d016e 0x11fc10885110dc5 0x78e006869f0c26 0x18ac18ac7130d69) (w 0x16d40b481e314b6 0x78e006861303ba 0x174c4da83951229 0xe94067870f0be2))))))) (q (q (q (q (q (q (w 0xf140f188610072 0x1ad20f1c00d0cf2 0x1dec03289b5119e 0x7741e281e31272) (w 0x259a0f1c00d0cf2 0x1ac21c5c39712e6 0x11fc108853f13ca 0x3434f84c90c26)) (q (w 0xfd60358828875f 0x7742da81690629 0x195218ac00d0c56 0x18c1da828311b2) (w 0xe406780b5136a 0x1bf4334831510c2 0x184c1d78a5b07ea 0x77434f8695078a))) (q (q (w 0x164218ac00d03c6 0x18ac50e86a7041e 0x1a7c1f5852706b6 0x14fa1adc9390dfa) (w 0xa0c1e8850d05d6 0xed431586b5050e 0x1944da835b0e32 0x24e43bd86fd0cd2)) (q (w 0x3434f83c5062a 0x15ba0eec1e303ba 0xa5447341e385ce 0x65438242958436) (w 0xc5620f86d685d7 0x2762089c1130005 0xf04328435b8bee 0xf042d343af8cea)))) (q (q (q (w 0x1ad43ec862a8783 0x1ae410943d18b6a 0x109e04788ec87eb 0x19342e0841f115d) (w 0x150c00183c30caa 0x10be43982130a6a 0x1ca221ec12d03e9 0xfd42178a61011e)) (q (w 0x114e2668618885f 0x124e10985430b25 0xfa4411883711d5 0xc2c3d082130926) (w 0x1ac089442f885e 0x1840514493885e 0x1d041838812898b 0x207c38744c785ae))) (q (q (w 0x132e2178113008e 0x2cc26583d90425 0x15b2265c493008e 0x7c05b8863112e) (w 0x1c3c05989850e1a 0x1336109854310be 0x2dc06886d510c5 0x11400c8809015e)) (q (w 0x150c42f84cd0072 0x124c08982130a7a 0x1f7a217c42f0996 0xe8c18744938126) (w 0xe8e109838f071a 0x1702265c08f0ec5 0x90405a44cd8ada 0xe8a120c06b011e))))) (q (q (q (q (w 0x1446217808f0506 0x1446288806b084d 0xc1e184cd0ca9 0x2c403280b702ee) (w 0x21fc4378873016a 0x13362888213011e 0x23c266801d0745 0x20ec18144cd885e)) (q (w 0x216c1c588fd01ce 0x344066893912a2 0x1334035808f015e 0x84c2a1842f0426) (w 0x13360fb854e8607 0x20b2288c3030225 0x2cc010895107b2 0x1ac023870f1246))) (q (q (w 0x144621782130a22 0xc0c288821510cd 0xc0e1098545085e 0x195c32a86c50c31) (w 0xe32217c0030786 0xfd408945118126 0x1704195886e8227 0x84c05b80d101a6)) (q (w 0x22d2195c3c310e6 0xcae1958867011e 0xe8c217819509c9 0x2024019801d0a5e) (w 0x1d940c3872910e2 0xcac1ea808f10fe 0x150c00183c30caa 0x44c43382130a72)))) (q (q (q (w 0xc0a089c2130a8a 0x44a181c1130f0a 0x23c05783d50482 0xcae089821300d6) (w 0x34c36783c10b45 0x218c0e380b7075e 0xcac2a1885f01a2 0x832181c2130606)) (q (w 0xc0c48e432b828e 0x2343b643038226 0xc0a1d1c923032a 0x1b0c1ec82130a8a) (w 0x44e089821300d6 0x1cca109c2830925 0x8142a74303850a 0xf0601a8a4a875f))) (q (q (w 0x166a1e1c0bd0b31 0x16e21fac0b90182 0x3042e743c38786 0x28a4316442f8b62) (w 0x13962ed86250c4e 0x235a293c5450d1d 0x1a3c11e452f81a6 0x14e614386e48a6b)) (q (w 0x113a29ec1f712d5 0xf0a2b6c3f707f6 0x2e42ed43c387ea 0x44c29f43f58b7a) (w 0xf8423986a28a7f 0x54608e81508adf 0x15f632a84db0c99 0x161e32480c70b45)))))) (q (q (q (q (q (w 0x178a287c07b0a1d 0x255a2c8c5c50172 0x44c41e45938226 0xf2e08983ca8b8b) (w 0x25922fbc11d051d 0x3042d446618226 0xe9403cc0790b8e 0x108606484208cd3)) (q (w 0x1ae633984790c8d 0xd1208ac1130229 0x44c1c446c592b6 0x1b3e05b891c8713) (w 0x22fa371c0d31239 0x15bc3274705819a 0xfdc26b43e187c2 0x114155456f81e2))) (q (q (w 0x1c360e88a148557 0x1a0a1e6c1130799 0x136c34d471992f6 0x7ec26d85f08e3f) (w 0x243c34c47318f32 0x1cce51e85e48d33 0x1ce632484790d01 0x63238fc71f0d59)) (q (w 0x764398418d8226 0x1cc6425869483b3 0x1a0433687330c91 0x146403e80a08e67) (w 0x68c10640a18226 0x844381476381c2 0x1db651486268e07 0xa2a3c2c6610c3d)))) (q (q (q (w 0x44c36241818302 0x1e6604187c68d8b 0x1a2207ec0fd0801 0x44c00644018e32) (w 0x58c0fb8874801b 0x192238cc21f0436 0x2fc34145558aaa 0x2fc46a47a18bda)) (q (w 0x195423c86a68faf 0x195c23c86a88fbf 0xcd608983348fcb 0xe021e7c113079d) (w 0x44c19d43818226 0xcf6089833c8677 0xe0a19cc1130671 0x44c19b43838226))) (q (q (w 0xabe08982ae866f 0xab2158c1130561 0x44c15942ad8226 0x1fa608988868567) (w 0x1a400c1131219 0x44c43640078226 0xcb6089832c901b 0x8ba409c1131141)) (q (w 0x44c017422f8226 0x200e0898802805f 0x12d219fc113067d 0x44c52444b58226) (w 0x20a60898a649047 0x36a41ec1131151 0x44c0e240db8226 0xd5e0898356838b))))) (q (q (q (q (w 0x1b72425c1131161 0x44c46e46dd8226 0x13be08984ee909f 0xed236cc1130db1) (w 0x44c0ee43b58226 0x77603d83828227 0xba42fc4770a7d 0xe642c9486382ba)) (q (w 0x21b611f833a90cf 0x24da437c26f10cd 0x8fc15848718066 0x21e616682b090e7) (w 0x1aaa443c8130bdd 0xe441e648978a82 0x5e40be80f2913b 0x22862a1868482fb))) (q (q (w 0x18a2454c537043d 0x1fa434248af820e 0x22d61c986609163 0x1c0c0b1828b005d) (w 0x1c4c35948bf843a 0x234e4ee86109187 0x74410f80c10ba1 0x23660bb85370382)) (q (w 0x3d4308892f02a5 0x5dc46c81bd127a 0x23662d985330a6e 0x23762a1891d04a9) (w 0x5dc46fc5450d55 0x18440b588de91cf 0x1ac47385b31402 0x1742473c54304aa)))) (q (q (q (w 0x237405b80d10daa 0x150c358853711ce 0x95c3bc83ec91bb 0x6fc41d8a210222) (w 0x95212bc101127a 0xe4c35947798a82 0xd140d283209077 0xb0c1e641a58376)) (q (w 0xa2c035854c8643 0x12c417877e91cf 0x100c0478938905f 0xa2c2a688e7105e) (w 0x2043e985ee905f 0x1534491870f0c52 0x1a140de893d02ae 0x2c20abc16311ba))) (q (q (w 0x20b42158189009e 0x8c391800912de 0x5841f6813d003e 0x1534080804507c6) (w 0x26417815700d6 0x10d209ec6d30d49 0x23cc314415792be 0x70446e86850246)) (q (w 0x17440e781cb0e7a 0x10ae359800903a2 0x174406281c1115d 0x2446e868503a2) (w 0x22c51647d38d66 0x10ac38c87d28117 0x7040e885d1018a 0x237434285370012)))))))) (q (q (q (q (q (q (q (w 0x132451d82548013 0x31c10f442b8012 0x68439e81790b66 0x70403581bf0222) (w 0x14dc0ad81630856 0x40412a88dd0d0a 0x2312215c0090992 0x6f434981cd04ae)) (q (w 0x95e00484c90202 0x95c39e81231189 0x6f40df81a10856 0x1ac00484c90202) (w 0xf3a004c00904aa 0x1942e841238586 0x95e46e8685018a 0x194c37083a509d1))) (q (q (w 0x16cc16182cb0072 0x1a143f483cf0796 0x199c4de825711ba 0x225c03288dd00d6) (w 0x7e212bc06b04aa 0x15620fcc35f06b2 0x184429985370272 0x1a1209cc2570012)) (q (w 0x1ac21acc8dd079e 0x11c491442b8a82 0x5a44b544e98a9a 0x32c2e885b3038e) (w 0x23c2f780af0f8e 0x1e9c06f8677073e 0x184446e868503fa 0x150435882570012)))) (q (q (q (w 0x2ba2acc6b30c52 0x10aa370c0830196 0x1a14102839f01be 0x1b54358471991ba) (w 0x5a43cc85d10a6e 0x1c642f786e10b66 0x184412b85590d66 0x15663bc85410012)) (q (w 0x156435588dd1161 0x18a43f086b28dab 0x1a4c4de81d1146e 0x2430888dd0d0a) (w 0x201433346e184ae 0x1b541a586e10e33 0x95c49f46d584ae 0x23744de81d111e2))) (q (q (w 0x1fa41a5871904ae 0x237434286d501da 0x15642d986ab04ae 0x14dc27783ce8dab) (w 0x2362370c52b0a66 0x1b8435886d504ae 0x237434285b305aa 0x2430885590d56)) (q (w 0x1a9422e86b28dab 0x1b862ac86ab06fe 0x1b8424481090241 0x17e40e0819d0272) (w 0x24308816b0a66 0x194c16982c30daa 0x1a141ff83590596 0x27742ac86ab11ba))))) (q (q (q (q (w 0x156435580090c22 0x18442ac86ab0e06 0x71c45441098012 0xfb413e836f0ba2) (w 0x194c05d824d100a 0xf3c12a82c30596 0x1a14349810909ce 0x1aac0b5825711ba)) (q (w 0x2ee00486110ab2 0x95416588050ca5 0x14cc29b84e709de 0x184446e86850a56) (w 0x156435582570012 0x1a084c0bb0696 0xd740fc8441051a 0x15a436180cf0ba2))) (q (q (w 0x18fc348832f0aa6 0x1b541ff82570a66 0x2ec00486110212 0x1aac46e86850596) (w 0x159439440078ab2 0x1c33389bd019e 0x2ec36a825711ba 0x199c45989bc800f)) (q (w 0xd2c0038653100a 0x95c46e86d50176 0x95c2748950800f 0x141205dc0070012) (w 0x25040de4109834a 0x3e41a3810904c2 0x153426486ab0c22 0x2412b8559000e)))) (q (q (q (w 0x1c1a583ce800f 0x1aac05d86530596 0x1e46e86850ab2 0x17442f785510b65) (w 0x1c06280bf018e 0x1e46e868504ae 0x1aac004c4750a7d 0x486003853e8177)) (q (w 0x31c2f783a50b65 0x12040904139817e 0x69602287e6833b 0x1ba20fcc4730a7d) (w 0x11bc29f4257811a 0x1c2e286b2851b 0x20c48842d38c52 0xbb400381150c52))) (q (q (w 0x1a1405e85ef074e 0xf4c32984730272 0x1a142d985450d56 0xd6605b8a6d0272) (w 0xbfc15080b70791 0x1a4c1ac80b707b6 0xbfc01581390d0a 0x1a4c05b835907b6)) (q (w 0x2ca150c1390d0a 0x52401c805300e6 0x151405b83db0542 0x1ce09c868506b2) (w 0x4f2150c7f50d55 0x842bd801f08b2 0xb0c35982a110fe 0x1cc172865308e6)))))) (q (q (q (q (q (w 0x4e434285450d56 0xbc0b187ee80e7 0x1514355816b027b 0x1cc10b81390d0a) (w 0x85c0b5802f01c6 0x2dc2a286ab00e6 0x17ba039c1390d0a 0x1cc2d980bd1222)) (q (w 0x16cc05e85ef0102 0xe942f7407380e6 0x174406085b30172 0x84429f407380e6) (w 0x85e067809e8273 0x35a150c2050e05 0xc0c33342ff870a 0xd6623a81388607))) (q (q (w 0x97e132825f1125 0xce2132c0330565 0xbf419e42b38a6e 0xe161aa833a86bb) (w 0xac219ec0630679 0xe9c10643d3859e 0x24040ac43db8ac2 0x46c1ee846282b3)) (q (w 0x1ff44bf80f28883 0x24441344e9825a 0xbd602782f489df 0x27ca2a8c9d301e5) (w 0x27ca2a9c1350092 0x8c24945598036 0x15a6391802e8acb 0x4d2157c035055d)))) (q (q (q (w 0x16430e45658aca 0x11dc340457b8c52 0x83c289853e8b8b 0x253412e84148bf3) (w 0x3a4076818284bb 0xb5616a83cc8307 0x14fa31fc47510d1 0x11ec29f469188f2)) (q (w 0x164a36ac5090d87 0x14342944395872a 0xbe419a46e183fa 0x1ba608889be85f3) (w 0x1df402e81b501c9 0x137429f405d825a 0x1cf6035874e8e33 0xf2a3bcc4df000d))) (q (q (w 0x4c422c47c786a2 0xa040f547d3850a 0x1f9e06283bc83d7 0x6ea3f8c1330fe1) (w 0xef23fac1c9031e 0x15e432b482f8696 0x1f741c745798d12 0x160c0ad47dd871a)) (q (w 0x14fa251c18f0946 0x1b1c29f486985da 0x22be1a989c69153 0x1b4a2ccc3530b31) (w 0x138400348b182d6 0xd7246cc53f1167 0x4b4251435d8486 0x18043df86028947))))) (q (q (q (q (w 0x239e09c88dd8c22 0x106422f82110551 0x239a475c53f0553 0xbb409c48e785da) (w 0x6542a68541054e 0x11c3cd48f180d6 0x1504153813891e7 0x1ac17688dd0a9a)) (q (w 0x65403181b511e6 0x217642e868291bb 0x16ec30083531205 0x19403588dd11e2) (w 0x4e246ec1b511e6 0x28a42f048f19166 0x1e1e3c386630cd6 0x15ac30148fb91e2))) (q (q (w 0xbb447d86110c02 0x1e1c1ab89bc91f7 0x23ec44682a9005e 0x1eac0c283a50f66) (w 0xb401480dc830b 0x3740c280548053 0xb604681190162 0x4a404683f91459)) (q (w 0xa401282b5005a 0xfe407981290a86 0x106c20b893b047e 0x2c447988dd07fe) (w 0x15040da818f008e 0xfb4046806500d6 0xf844734029832a 0x25bc2a688eb0a9a)))) (q (q (q (w 0x18c1f083ed05da 0x1504014806500d6 0x392014c195036a 0x6d4014802d825a) (w 0x39609c86108053 0xa208cc1390c1d 0xaa417040298a86 0x18040178605030b)) (q (w 0xd5e30886030a86 0xd643c3c8b30005 0x1eda1abc35705da 0x230414284550f6a) (w 0x183c4598119088a 0x4cc17683570cca 0x65401483e30fe2 0x1ac2a081b500c6))) (q (q (w 0xe74478402980ca 0x150410983e10006 0x1ac0ca80290a96 0x22bc3054119811a) (w 0x181401785bb0bfe 0x150c001816112de 0x79441382130232 0xa42a5839707da)) (q (w 0x6540358065011a 0x1aba014c1b500c6 0x27ac341411982d6 0x11d4341435787ca) (w 0xf9652e8138872f 0x11422a5c2a90795 0x14343504451825e 0x1fa42db47b78c46))))))) (q (q (q (q (q (w 0x18b44f8861c904f 0x1464336488d8c4e 0x1ecc399861e915f 0x237610488108e67) (w 0x17c2473c19502e5 0x5ac10385ed0a82 0x7dc07f821d01e6 0x23c60e680f291d7)) (q (w 0x23ee08687cf01e5 0x189a480c8bd0795 0x150c30f49038a82 0x243e080896e921b) (w 0x17ea200c4010885 0x23b2221c20f011a 0xf43df491580ca 0x6160c2845e807b))) (q (q (w 0x61418b83551235 0x17ec25082130c06 0x180403185bb041e 0xaa4424418580d6) (w 0xb041ec823f08be 0x21ac011853713f2 0x180405881850c22 0x17ec031806b008e)) (q (w 0x110c48a88ed041e 0xc5e10881858bfe 0x7b60f687fb0311 0x13044bf80590c51) (w 0x15140da81890006 0x1ff40b0830d07d2 0x27e411982490eaa 0x83c03580210f26)))) (q (q (q (w 0x222c416826d0096 0x1ec1c0405986f6 0x14c402cc0590efe 0x92621d882d04da) (w 0x18721c0c81f0efd 0x27e442b81611232 0x83c12483810042 0x19ca124c82d0096)) (q (w 0x1621c0c8c110ae 0x20b413685311182 0x1e3a02cc2490702 0x1ac4e682498262) (w 0x12c41884438096 0x17fe3b686248bf7 0x23cc3fe81b503d9 0x1df43d2808d025a))) (q (q (w 0xb8c2fd85ff03db 0xc5c025820f00b2 0x7b602581ec80b3 0x167c31288c70c4d) (w 0x83c16182e303da 0x15140f645fb862e 0x17ec42b861d03db 0xe022fdc317041e)) (q (w 0x17ec21d84431062 0xc5c02580590732 0x120c04685da80b3 0xe06025820f0e56) (w 0xe0406681ed0bb5 0x16618b8059041e 0x1640f6820f0c59 0x24644794059862e))))) (q (q (w 0x7b618b808d025a 0xe0629b8a0f10a9 0xfa40b982e10c51 0x5843c7861d036a) (w 0x22f41c080230506 0x110c0f6861f0006 0x83c031806b00ca 0x7b602c83170096)) (q (w 0x20440f881b0641 0x1dfc107861f011e 0x1df402580b3016e 0x16602c831703da) (w 0x7b600f878f0621 0x4044fc804f02bd 0x2e18f1e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1753174),(2,37783433413512129942093881),(3,16241320050),(4,549504033309048879),(6,136354877874273),(20,136901748482199),(22,12550791334),(23,11677450286),(30,614070852001862865070195941398),(44,113809117790271),(45,11745468561),(46,1532079),(47,1013422079767593006),(51,6604483882421463040082),(57,16241279009),(58,12416393279),(59,4612208499212188868637),(60,123155504037921),(63,122407096840672632358789126),(69,8412701688745696755869),(75,133055538471123),(78,66498742218954119836795020),(79,10738671758),(80,73753440528493400023326749),(83,118210050662555),(84,113810192122001),(85,15772434607),(93,73148867073344479030657071),(107,1080993118353596618),(108,15772475567),(109,563014832191529019),(111,4612231019409416093728),(112,102816284008621),(113,96218006110353),(114,8929007825088714522734),(123,927820696397815889),(124,101712409255968),(126,1121523314097250473),(130,11946631231),(131,68723436617760),(132,75264561540096216784109718),(137,136354878144609),(138,67078129041467),(140,131949717233711),(143,113257952690235),(144,1089938187684266046),(145,114905475383328),(155,1085496716705767594),(156,67078129041455),(157,114363102011467),(158,85216312303662),(160,1067478468093370536),(164,16108069005),(168,32341680539510592244146190),(171,8855486620552029077654),(172,57128349699393020943892622),(178,113811198754843),(179,222109000056931),(182,4612194984015662800913),(183,132506923163803),(184,129206509240495),(185,1094498968896454834),(186,129208053096635),(190,1026919682966675601),(192,132506654728337),(193,131953543487662),(194,95662746624046),(195,123709890445454),(198,64878568759355),(201,127005942472857),(203,134704335896755),(204,129206509232294),(205,129208120107183),(206,8928773633507427074095),(207,72543814313632103021019278),(209,12685058214),(210,132502896615594),(213,563012079788089376),(225,101713214660640),(226,64878367170607),(236,9150620974244126236731),(238,698125018559299658),(239,806211407535628330),(240,8966176092743230144678),(241,132505849684113),(243,14429921343),(245,1058471271926030543),(246,963884131456082062),(247,6457126115808710713376),(248,842272098311438490),(252,549504033309188158),(255,4612231017210392829981),(256,129206173704365),(257,1085492868750647441),(265,1089991520709894331),(266,1089997568292348110),(267,10268844174),(279,63229301415995),(288,14765744343),(290,1035941176476033082),(292,129208119845006),(296,1035946125889749142),(298,136355683942519),(299,15772115122),(300,4464621029225822289967),(302,8560329705974331482318),(303,1058466323519627465),(305,109412682498185),(306,644075225155715142),(308,1094502817254269129),(309,14429863999),(312,1094498966815809690),(313,8966153550553823953064),(314,15100747918),(317,1089973376754507945),(318,1058460275534569670),(319,1094504467595583690),(324,129207382007995),(325,15503589551),(326,549504033309417534),(327,43433863757841),(330,45339219520358745387565082),(331,129207784546474),(333,1089956879851757596),(335,562999985160208413),(336,563012078982660125),(338,2515266406971510306941989988876316),(339,131957100691567),(340,8265105211009849303103),(341,96217804783761),(342,360331405865566222),(343,4058644027621966733329),(344,495439944778039310),(345,396364601467854870),(348,8892357580805170086086),(349,126458401571015),(354,15705260155),(355,53199119357155448965939336),(356,8523422700980246069390),(360,1085492868750647503),(361,133053390143598),(362,508960090381090833),(365,1067478470241165512),(367,12349489305),(368,8523328103394751684750),(372,123709487784078),(373,1094501716333125801),(374,16242131067),(375,698140961880154140),(377,8966198612941531087050),(378,72543814259587258091184289),(380,19608141404119561020420062722006466566),(381,67707741537276728908963862),(383,8855495625552663634131),(384,1117012562409168989),(385,73148683096845585583325270),(392,126458200187035),(394,544997684231659537),(395,11677581375),(397,1026923530787553437),(400,114905475416096),(402,1058466323519676623),(405,130304812941468),(406,65289927052778483911098447),(410,531473140380483654),(411,396364601467912214),(412,531473140380483606),(413,531473140380385302),(414,680108420758126662),(415,63229100089406),(422,133606435152059),(423,129206576603278),(427,1080987069696835665),(428,67078129066031),(429,594281947880123246812879773710),(430,35667554893689309088047126),(432,123709353738286),(435,614091710584585833374241325254),(439,1026940026482163865),(441,14698152078),(442,9150688574425945243852),(443,8265082694661584421016),(444,1089998115900424361),(446,4501419935184466886730),(447,129206576603281),(449,549489187821797402),(450,4464643538427194843158),(452,4612167954171159003215),(453,1089991518964899994),(458,436899196600541213),(459,1080987063321100335),(461,6862625694617493258272),(462,16242262139),(464,1085496717980950733),(465,16309215419),(466,1286289),(468,1026942225773822109),(469,1085496717980852429),(470,129207784669403),(471,562976344854757405),(473,127008761258150),(474,8080583716078418067488),(476,4243233078744013488178),(477,279256165400182801),(478,508960090113040416),(479,70428415458710187276583054),(480,3947959048583220944913),(481,85772108693537),(483,1044962122311327951),(484,13624410257),(485,53332488683552),(486,53332488618016),(487,53332220182560),(488,9150422809263519162400),(489,4169459600052776476686),(491,1008919573678522415),(493,557139818910471008349402267802),(495,8486430117692468551751),(496,131957100494959),(497,15772016806),(498,1053955570690605103),(500,15705358563),(501,16242229475),(502,16242262243),(503,126457662529583),(506,837755302798901281),(512,4868357728519133859144001338818602),(513,8929260079450915717270),(516,8375353294700285845574),(517,1053925883138138136),(524,95667712679960),(528,1286297),(529,96768768680078),(530,96218610016398),(531,14698537110),(532,508967234186854414),(533,133057081180274),(535,1080947483117223969),(537,436899197539844125),(538,1080992019110232232),(539,9150634525731381903510),(540,1117024664621220008),(542,102816284008602),(543,563012083009732682),(544,1022411130838671439),(545,129206509232279),(546,131955220668463),(547,13893157024),(550,129758144454826),(552,1062978719843836079),(553,927843783054589984),(559,123156980039743),(560,1089992070801309908),(561,481939042305957930),(564,563003285842837578),(565,130307833176236),(566,131957301805228),(577,10738704526),(579,599232500292460147552742465582),(583,563003285842821152),(584,1085496716839960746),(585,1089991520709853371),(586,132506923425967),(587,981863890114289680),(588,8855139751011073515552),(593,8892357567059395469478),(596,806211407535628314),(597,7600896313666168029216),(598,8043708243427744768027),(602,517974437468495934),(609,14631256187),(610,544757697290793402271590973580),(611,73450656270314461604733078),(612,136355684073591),(613,14765744335),(614,103907070435360),(617,1040450275608510671),(618,132505044115611),(619,1117026313418735794),(626,8855491099958440591418),(628,8412557569709665632398),(629,74962366992199753001500882),(630,4612231007314721300512),(631,1089991520709730447),(632,1103507265045233832),(634,131953878589552),(635,1117025762320244814),(637,133605092663449),(640,85771571437601),(647,698116772289273935),(648,120960977551547),(650,4612194978517701885969),(654,73451135912689123112706255),(657,1080992567254687822),(659,15369773168),(663,15101288593),(666,1080980472493310064),(668,1094503916833038551),(670,103907607314479),(671,67078129041470),(676,544988885387018265),(677,554661821551351283942427189280),(678,133056343752823),(679,32988570443808),(680,72846451628415734097707150),(681,70730646913613845308473515),(682,1008919576698273825),(683,1053962166686457949),(684,126458200187051),(685,8855495625552529318092),(686,1058470169930997930),(687,1026919682966642856),(688,103366643802266),(689,563016481593065532),(690,73148646149317538956542123),(691,8633913994994351669371),(692,1044962122310074414),(693,517963990832963654),(694,15772459210),(695,136355751174322),(696,15704998011),(697,118211393167510),(698,1053955574985613390),(699,9150639005135377129515),(700,8265069154722422276110),(701,73148055704821316499095610),(702,1117019165250478158),(703,74962034874220488720056367),(704,128655343722619),(705,8892357563210970554536),(706,1121529913046393045),(707,1008919575892967457),(708,4243165518152532975642),(709,8486479672687237652682),(710,2474726347773807794837030472777742),(711,4612194984016132825105),(712,981870490875019297),(713,414381198463688733),(714,1058448728716075162),(715,133605831123122),(716,5608458770086332391440),(725,810742502202146832),(737,1053968769125146726),(738,1053965465556934752),(763,481928594797748241),(764,64878904459323),(771,1094503917571096746),(781,9150593984536695742522),(799,4169243409676329164814),(813,12349391001),(814,1053968764628787306),(816,436899746691678225),(820,123155839647777),(840,549504032906534974),(844,1117021365884346474),(859,1094495120471548102),(860,1053962173397459034),(861,508960089509019718),(862,131956832059503),(863,125359158403281),(864,113813011112078),(865,549504032906395695),(866,65289927034748691030958154),(867,131956831797359),(868,30789479956497),(869,9150621011629736509529),(870,1062978718636040394),(871,1761313),(872,1094503917638443206),(873,563012083009585200),(874,563014831788507183),(875,62129386938385),(876,531485235276660795),(877,1094501165839007894),(878,549504033309384766),(879,436896997979717657),(880,68726725247035),(881,15101255825),(882,1094495670428688586),(883,1121521666105204940),(884,101716571005094),(885,1026937277300465809),(886,563012083009683516),(887,1035945575932575886),(888,1058448728514674830),(889,837768498281513083),(890,16241868923),(891,1080949679992578107),(892,4464643554371925893176),(893,128657491705979),(894,136354878636151),(895,1117010369157455950),(896,481918149437308975),(897,62126433886240),(898,15100780694),(899,9150512885652569923662),(900,12483674175),(901,133055739773139),(902,136903627522201),(903,14429667470),(904,133603213639846),(905,68723436552224),(906,16242098299),(907,1117026313418776754),(908,549505682375368766),(909,4464643552723061112888),(910,9150422813660022513722),(911,1117024664419229808),(912,7490080713748104462364),(913,127558852821167),(914,118208238657678),(915,1117019163908300858),(916,10738679961),(917,113811198836890),(918,32989308649504),(919,1094503917571096749),(920,136354878759031),(921,70730425570698809547391072),(922,1085496717980573866),(923,37783285803518647477977135),(924,1053965471932342368),(925,123154899664974),(926,1117015863024607328),(927,1026941125456511118),(928,1026944424327389391),(929,1117024656970113136),(930,508939747201507360),(931,963853891463290969),(932,136353804157047),(933,1035947775424913498),(934,127005539819670),(935,1117015867252465760),(936,13892845725),(937,13893066912),(938,113811266068650),(939,53332421574685),(940,963869287847886934),(941,126458199507063),(942,98967590600828),(943,1117010367815278650),(944,846779546699423917),(945,6973711530860809076892),(946,11745362074),(947,133606032556210),(948,16309330098),(949,12617998514),(951,12550815904),(952,120409073827982),(953,1117012568717582426),(954,1117010365802012700),(955,9597206574),(956,16241320039),(957,11745312918),(958,12550791318),(959,113811198787734),(960,1094504467595583658),(961,1117024663345487984),(962,67706708501589254056706065),(963,16242098295),(964,851283146058317978),(965,102816485294234),(966,119857237205085),(967,127005338452110),(968,127007217541262),(969,963884683359748271),(970,10469482555),(971,1094501168523468954),(972,118210050629785),(973,102816082608270),(974,1094503917571219669),(975,1080992565912625264),(976,1080987066341130273),(977,12550799535),(979,37783396511004687499485216),(980,8855495615104014434446),(981,131957100232815),(982,4612194978517702271008),(983,9150548926544216793134),(984,1053965465556877359),(985,123159933321309),(986,129206173802669),(987,126456320450662),(988,1080987070167130256),(989,544997684231733273),(990,120409074057386),(992,554644290319046350903282720827),(993,10335928353),(994,86321998798998),(995,544988887400505376),(996,995399433578709153),(997,1080990362393010288),(998,132502896590993),(999,102816753819802),(1000,1116971880411979792),(1001,129207784562863),(1002,1058449279075868826),(1003,508960090381475869),(1004,562982392168710161),(1005,37783433413511580656222258),(1006,8265127745504016564378),(1007,1117021364273741935),(1008,563003283695067153),(1009,16174669993),(1010,128656685891695),(1011,508960090113040409),(1012,508960090112655377),(1013,15772434587),(1014,15772434575),(1015,11812593819),(1016,15772123323),(1017,1089997567486255182),(1018,102816485154966),(1019,11476926618),(1020,119861331804371),(1021,103915594293390),(1023,96218408771726),(1024,563016481593212990),(1025,68725987016733),(1026,1040450275608486038),(1027,1058466323049865370),(1028,131953073455153),(1029,131951059410991),(1030,544998784213147710),(1031,14765744330),(1032,16308994235),(1033,563003285104230429),(1034,972895730905194646),(1035,1094495120404332698),(1036,1085463728604979342),(1038,1040449725315760270),(1039,13960339611),(1040,1026944424931451080),(1041,12483674158),(1042,1090000317138518203),(1043,5313220801711062056992),(1044,414381198463688730),(1045,8412710711340798976150),(1046,114363102478511),(1047,977343248056573984),(1049,14698070158),(1050,1080963428250878096),(1051,1026944424662982860),(1052,37783433413511580656353362),(1053,1089933788496765019),(1054,563014831990071358),(1055,810742502201974899),(1056,14765744338),(1057,810742502202245148),(1058,136905506832565),(1059,544969643799085081),(1060,4353868498943659786262),(1061,549505682375499838),(1062,123705595478158),(1063,563003285641101341),(1064,563016481593032729),(1065,1053968771004162154),(1066,113813011087535),(1067,14698545359),(1068,126456253759655),(1069,126455783997590),(1070,8855446079355061403737),(1071,549504032906731582),(1072,10738679953),(1073,792727002435534894),(1074,133603213492374),(1075,562999986166915101),(1076,1089990964510834750),(1077,133603213525146),(1078,896281202939060246),(1079,4612167953620597694493),(1080,644071377401937999),(1081,896276804355612686),(1082,846779546095444138),(1083,563012083009576977),(1084,4058720588815363350542),(1085,123707608768654),(1086,4612231017210728382493),(1087,15100756113),(1088,134702859387036),(1089,118210788769881),(1090,119311374598343),(1091,73145768033848694544138272),(1092,32342344752912631104413710),(1093,114363102445743),(1094,72543592795042589885022240),(1095,1094498968963555482),(1096,1080990368768385136),(1097,1058466322915647686),(1098,436897547668422673),(1099,136905438937200),(1100,133605831098555),(1101,133056142303399),(1102,121502545084448),(1103,1035945572509343772),(1104,136905438937184),(1105,120409141239986),(1106,810743601982406719),(1107,134702725243050),(1108,8855473078960579854398),(1109,1040449725517127830),(1110,436897547735916576),(1111,1008926171553595451),(1112,563012083009585199),(1113,16241320023),(1114,4612122917624323768337),(1115,134156727894203),(1116,120407261945998),(1117,97318121816214),(1118,7896044216647773003834),(1119,1040393640490795040),(1120,15772287183),(1121,1089933785946259488),(1122,133053390569622),(1124,15772385499),(1125,133606434889882),(1126,132506655146153),(1127,563003285842886688),(1128,3579064710501799034897),(1129,8929007820690331992096),(1130,508960090381475872),(1131,14698152081),(1132,1089938187415642174),(1133,1067482319471370445),(1134,133603213549725),(1135,133056007389296),(1136,6309335972843526832202),(1137,4543804501660713809402361021595788),(1138,1085496716839960731),(1139,1094498968896454843),(1140,36876296263881447094837295),(1141,314458793866665466997366334532731384627228),(1142,13892796566),(1143,544997684231815238),(1144,1026922431947047065),(1145,113812004266150),(1146,50175956086733257059352658),(1147,14429716625),(1148,8966203116541158547657),(1149,8412557572458243481754),(1150,103915862720668),(1151,1040456872678252694),(1152,64684394222778556648734752),(1153,136901680824378),(1154,120957017759892),(1155,120410617757883),(1156,73450914556265487358607560),(1157,133605361377430),(1158,136901680693306),(1159,1040455773099507887),(1160,10537353369),(1161,481918149437243418),(1162,13892796569),(1163,32438814482449),(1164,842266600015085719),(1166,1761440),(1167,15839617250),(1169,14429937806),(1170,8265082711149895884847),(1171,133602676686911),(1172,8412701699742960402574),(1173,563012079787966481),(1174,9150512881256066572303),(1176,4612194984015663161404),(1177,35667554925223303646330918),(1178,1035929081311772840),(1180,14429839514),(1181,136904701657257),(1182,127005942472854),(1184,1080992019110232231),(1185,131957301944492),(1187,1040455773166624934),(1188,136905506963637),(1189,436899197137412125),(1190,8560329705974331457736),(1192,1089997566144528534),(1193,126457662636143),(1194,12685058198),(1196,125908511481958),(1198,133603280773274),(1201,8375371313497647243314),(1203,120409141239978),(1204,1067464173972308110),(1205,32989107322927),(1206,37783433377478385053810730),(1207,1040455773099507878),(1208,12550815914),(1209,14429806746),(1210,1094503917571063974),(1211,1094503917638443174),(1212,1117010364996706320),(1214,121510666354899),(1216,12617998496),(1220,981886983012835344),(1221,14429937839),(1223,9150548933144977547322),(1224,8043618171438351753274),(1225,8633913958155342544954),(1226,102816149790865),(1227,8634040080387332194393),(1228,9150666051479267565736),(1229,508963937866612783),(1230,4464630040274106179646),(1231,53332488675353),(1233,1094503917571219657),(1235,1117026313418719382),(1236,8892398125847945208020),(1237,1058466322915647630),(1239,1089999768120082543),(1241,1117015863091470423),(1242,1117015867252736089),(1243,1035951073422860384),(1244,1053910488633172043),(1245,1080990366889271354),(1246,8929233021562488823895),(1247,11812593830),(1248,1310873),(1249,11745362073),(1250,128104850071694),(1252,292188609947429303471884066854),(1253,1008921775722152029),(1254,1058472370632253615),(1259,4058765635258407272490),(1261,4353827965996922167366),(1262,62126165450784),(1263,436899747497443360),(1264,8670996655768945770638),(1265,4612122915973982584861),(1267,136901345820822),(1270,1925349),(1271,1035941172315086919),(1274,9150666051479267508390),(1275,3800425643785434161174),(1276,13960339627),(1277,11745362077),(1278,1080990369439408224),(1279,120960977207453),(1280,123706803404945),(1281,74961665921321318558793817),(1282,9150639029324163661929),(1283,1089994267609227360),(1284,1058472370632253582),(1285,8634098664021563957402),(1286,73148277209932459902959638),(1288,1080966173405634672),(1289,1116994970424639603),(1290,118209849475225),(1291,133605830910137),(1292,1103448435065348152),(1293,36573806464478319221088278),(1295,124806650757288),(1296,1026923531391565992),(1297,9150566931049000927325),(1298,1058449279075877039),(1299,1099011914909573335),(1300,563012083009683485),(1302,8412557564211637756058),(1304,1117019166458437728),(1306,127005942497455),(1307,8523422685585539956886),(1309,127008022921391),(1311,136904432885932),(1312,133605361377451),(1314,549472143847800858),(1315,128658296397871),(1317,481917598943272974),(1318,569508637365048019613859307578),(1319,11812593833),(1320,837753100084658209),(1321,128655343706227),(1322,1008905284121591904),(1323,1035926881885814886),(1324,14430101658),(1326,128656685785135),(1327,134156727763131),(1329,131957167612079),(1331,12550791321),(1332,131953073193023),(1333,12550668433),(1334,10738671761),(1335,16644964449),(1336,10335994001),(1341,927843786075037774),(1342,594282250702166730546974163086),(1343,9150422796068909867040),(1344,136351925100664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4e588a70af5 0xe0610789490a0a 0xe044da811305f5 0x8cc11a830d01e6) (w 0x222c3c9823f0576 0xefc0bc804f0366 0x8c141875502c2 0xb841f486ef04da)) (q (w 0xe940f6872b10fe 0x18c03580650886 0x207a0bcc04b084a 0x2cc0d9c7ef009e) (w 0x1640bc877f0096 0x1df418b4059862e 0x5e610780590c32 0x1ddc107879b0c31))) (q (q (w 0x246402c83170296 0x18640bc808d025a 0x166107831700b2 0x293c07941798a7e) (w 0xb0414982be8577 0xb8620889408527 0xed217dc0290379 0x23742ef43178046)) (q (w 0xe060e68803143e 0x195c0ca84d705be 0x192432a864506a2 0xb7c03287f485bf) (w 0x152216fc5410a8a 0x17041dfc81103ee 0x19542a2864905be 0xefa16fc0590a82)))) (q (q (q (w 0x104c44143bf80b2 0x1a426b81bf0702 0xefc2e084fb142a 0x195c32a82df001a) (w 0x15042a281950c92 0x3cc070885a85bf 0x13ec50a8069039a 0x15bc28e800d0ba6)) (q (w 0xc440894381832a 0x1c440d188f0877f 0xb4416085970826 0x27e409f801b0046) (w 0xefc408808d10d6 0x15bc1a58381136a 0x21222fdc541032a 0x3cc0e685d309ba))) (q (q (w 0x219438881a300c6 0x165c11f84130006 0x8c16882c1103a 0x15bc4fc813f0036) (w 0x25c44088541032a 0x4da2fdc5fb032a 0x135c42d83e9025e 0xe0427d806906de)) (q (w 0x17ec00685d3077e 0x4de2a081950ade 0x119c3da82b7093d 0x29543b087fb02f6) (w 0x73442d83e9086e 0x13ec50a806909ae 0x156443542b7832a 0x171c2a082b70622))))) (q (q (q (q (w 0x207c0fa42b7826e 0x24944b5438193f2 0x654408838103ee 0x1d340dd802f0382) (w 0x4dc2e382b700ca 0x1e410d4137832a 0x20441c081f705ce 0x15040ca8687038e)) (q (w 0x297a15bc13700da 0x14741688327063a 0xc760ca856f0702 0x65406281230701) (w 0x30e06183ce8247 0x150418e89b50245 0x1b615b813700da 0xb4404687970b2d))) (q (q (w 0x6542b7806d0702 0xd441e7406d8a82 0xb7a091c2c30006 0x1b602c854500da) (w 0x1fda09bc19512e1 0xbc0b5821d016e 0x7dc09b81e9025a 0x1dac036865100b2)) (q (w 0x28fc45b4137832a 0x21ec10642b789fe 0xadc40881a30a8e 0x204409f801b0e22) (w 0x4f215bc19512e2 0xd0444c413d8e06 0xb4616086ef07d2 0x12ec13883fd01e5)))) (q (q (q (w 0xb0416880ff0826 0x232c09f801b0046 0x65415b808d10d6 0x287c3b342719022) (w 0x21ac09f88fb056f 0xb460d3810d032a 0x104c50f80e110b1 0x8400c82c1142e)) (q (w 0x6ec08681a705a2 0x6544088271037e 0x2572036c06d026e 0x6540dd81bf05a2) (w 0x2e439485cc81c3 0xbec0dc410d816e 0x6e6048838a826f 0x127a138c8110739))) (q (q (w 0x58c0b586a30406 0x11ac147821d0b5e 0x1a34298838d021a 0x8c494864f058a) (w 0xbc435811b0036 0xfa4080840f0126 0x22dc52f85eb0612 0x6b40d18207058a)) (q (w 0x14c4076827103ee 0x22e2086c68d073a 0xb1410685110132 0x4fc00d810d0347) (w 0x24c435410d8046 0x436162839d021a 0x2042101c0930589 0xed2086c39d021a)))))) (q (q (q (q (q (w 0x61c05b86890e8e 0x29041c680b100ca 0xe7440881e9058a 0x43428480230036) (w 0x80c435410d8376 0x4361ce810d030f 0x5020c3c1870739 0xadc079414187f6)) (q (w 0x6c01181a283d3 0x69c1ce8811027e 0x4341ce81871022 0x145c2d7410d8ae2) (w 0x61401741878b3e 0x68e09281a4830b 0x1620d2c47307a5 0x234402c42039112))) (q (q (w 0xade26c87da84e3 0x162168c9f700b1 0x83c0a842df9436 0x7b600c81ec82a3) (w 0x126217dc08d09d1 0x83c14a431d8422 0x36273800c852b 0xbea15bc507056d)) (q (w 0x2143e242fb808a 0x18ec28b8616864f 0xe2e049843c8703 0xb6e36082db0579) (w 0xb821dfc0f5026d 0xd42d842e184c2 0x1a24286861e87a7 0x10f60d884bc886f)))) (q (q (q (w 0x11ae03583070689 0x18aa24cca510c3d 0x16da26bc5bd038e 0x22ea274c59f0e26) (w 0x26e433d410b8216 0x195c357857909ff 0x15663d986ec8a3b 0x1a222b7c7ad0c39)) (q (w 0x130c29f45798e26 0x173616582b08b63 0x233a2fdc3930cad 0x118c31245ff8696) (w 0x176c102862c8c9f 0x17ec32347618f2a 0x160e0bf85828bf7 0x1d9e32a847d0d3d))) (q (q (w 0x123424482cb0a45 0xe34385838e8a47 0x113c0a084588e17 0x15406a82628283) (w 0x12c53e405780ae 0x49c085818881ab 0x12c059804f01aa 0x230414289cd00d6)) (q (w 0x1b1c35e82a70fde 0x19bc28c862081ab 0x49e0b5802e8217 0x14042f280bd0b51) (w 0x98e17f84b88313 0xbfe2ea850d0b79 0x14ac296840904c5 0xf7c3db841d0a82))))) (q (q (q (q (w 0x9842b882671126 0x130c37a82690006 0xbfa130c4fd0862 0xdb435b4263818a) (w 0x8fc36883df0006 0x99e2b884c30dea 0x1aba08fc11f0c31 0x9a621b852d0b9a)) (q (w 0x9a428685cd0c4d 0x22e2134c4370a5a 0xdb646a84c3016e 0x102601983910c4e) (w 0x1024286836d0d5d 0xedc13480330722 0x8c42a08543086e 0x47c13082670466))) (q (q (w 0x12c4044880684cf 0x99c12f855b0a0a 0x8cc1308543076e 0x130c2a086f50462) (w 0x7c22a425f8ae2 0x141421a80e708da 0xf9c11e87dd0652 0xa0406b83f70752)) (q (w 0xa7414c86cc84c3 0x205a130c28104c2 0x98435f858b103e 0xa0406b83f707ce) (w 0x15c426185410dea 0x1f5c2f9426184be 0xe4428686970752 0x150427a825f0986)))) (q (q (q (w 0x99e130811f086e 0x47c21b88d509e9 0x18841d485db017e 0xe4421b826104ce) (w 0x98612f84c30a82 0x14c405f87610435 0x70421b83a90be6 0x1a5c261882104c2)) (q (w 0x1bc19342678a1a 0x1bc29e809a80df 0xc4071802f02d6 0x74c2db875d010a) (w 0x2dc13180c703aa 0x70427a84c30a62 0x13d446a8269886e 0xe441db84370a1a))) (q (q (w 0x97c11982310a82 0xdb62a1811f04ce 0xbc0bb80430b6d 0x143429889dd043e) (w 0x150c1db82690382 0x97c1b682810d82 0x143413382310466 0x150427a85710986)) (q (w 0x97e46a811e8087 0x26aa133c4f5008e 0x15c426183910642 0xe44133825f086e) (w 0x97e21b854109ea 0x26c0a18039058d 0x1bcc005806f0062 0x31c0ea81d30b3e))))))) (q (q (q (q (q (q (w 0x176c1d4808504c6 0x130c12f80b7017e 0x98421b80430c42 0xb2c313400b8a86) (w 0x3ac07786f28063 0x14342db404381e2 0xa1c2b8406f8b3e 0x14342f9409b8986)) (q (w 0xf9c3f5425f8bb6 0x2c40784c284c3 0x46c231400b8136 0x98e238868a8137) (w 0x20a2133c47d0b81 0x22cc434426984de 0xc860fd85de858f 0x16d21b6c00b0a7d))) (q (q (w 0x16e21d4c687018e 0xa8c0bc4409838e 0x96e12d848c886b 0xd9618383650689) (w 0x101c253807f02cd 0x1c044898463006e 0xde08e8a4b029e 0x1fe2dc80bf0b8d)) (q (w 0x23b20a7c0b90bc9 0x7c3e64167903e 0x26447e440781c6 0x23f40a3845688c7) (w 0x11243da81f288af 0xa7606b829d08da 0x112617282e31015 0x12363ce89a30479)))) (q (q (q (w 0x1b2061c2cd0185 0xd4419a44a78546 0x13f60a588a889eb 0x1a22280c1c50d19) (w 0x143630f86830356 0x187a295c0970691 0xae414e453d915e 0x24c1a0830508aa)) (q (w 0x84c48382890266 0xe7417682810ada 0x129c1768427094e 0x1bd2253c4c3053b) (w 0xa742b8458b853a 0x28241c3882a8b9b 0xf9c02389e1057a 0xa0c26585cd03d6))) (q (q (w 0x113c2b343878b16 0xfdc07580ef07f6 0xa74141838701e2 0x11c5044387894e) (w 0x15b40f583e70acf 0x129c1c3806b0502 0xa762e6829d0dea 0x14fa1c3c4810271)) (q (w 0xa40fa44a78eea 0x1e8c0aa808d0efa 0x8442ed85d9026e 0x13340f94155841e) (w 0xe400d802f1016 0x2d405780b70efa 0xa40aa808d0a82 0x2dc4308188899b))))) (q (q (q (q (w 0x4b4017893511d6 0x7c40fa80e901da 0x4dc2a184e70bce 0x234266876b02aa) (w 0x1d8425481ba899b 0x1ec266825f0bb6 0x17b409e872c8953 0x176c3b081550a82)) (q (w 0x179425482ef099a 0x1ca403f413d8a86 0xba177c0b7018a 0x24ac2cd44a98356) (w 0x17cc2a085ed09cf 0x15b401d84a88adb 0xee2f985410bda 0x11543ee85590bd5))) (q (q (w 0x17b401281490056 0xec3b085f30a82 0x4f42a185e505de 0x960aa84cd0bb6) (w 0xfa44a4877901b5 0x3cc45f85eb0bd2 0x179c212805b0262 0x1d842f985410bda)) (q (w 0x150c2f282ef0076 0x55426685db027a 0xac3a2802e8057 0x1d842a085ed004a) (w 0x4f42a185e505de 0x960aa84cd0bb6 0x1d842a087450bd9 0x4f417784cd0bb6)))) (q (q (q (w 0xba015c5430bca 0x94011802b03de 0x1794177803b0be6 0x13342ed813d0a86) (w 0x15042f684e702aa 0xbbc26685db0be6 0x962a185e5027a 0x1c82015c6d30bd5)) (q (w 0x5d201dc50b0a12 0x17bc2f181330c0e 0x17cc283850b04be 0xe441c6878c80b7) (w 0x1e3418589ca81b7 0x2dc1e48188827b 0x1fc01c87248293 0x55605b80c50312))) (q (q (w 0x17aa0f7c6070bd5 0x16e2f9850900b6 0x150c0a442ef8a7e 0x58c0b588628293) (w 0x58c100802a884b 0x1c402980510586 0x2c405980f30026 0x1fc01c81d303aa)) (q (w 0x179c05b80c50312 0x15042f685430bca 0x166a009c0250be6 0x5dc01785db132a) (w 0x87c18e810702c6 0x7042f985410bda 0x4e009802b804a 0x1462ec81cb05f5)))))) (q (q (q (q (q (w 0x4c10782110bb6 0x25b2009c0250bce 0x17ac08d850908de 0x179c108805080a7) (w 0x5240094051804a 0x2894029887480e3 0x86c0b1802f03ee 0x144038821f063a)) (q (w 0x7042f985410bda 0x96009826d004a 0x176c10781490055 0x24aa009c013004a) (w 0x21fc058859b016e 0x7401084850a8e 0x176a012c0130be6 0x149414d802510d6))) (q (q (w 0x8c01080130be2 0x962f9845d0a12 0xbc0b587c30439 0x7401180210f1e) (w 0x102405b809e8057 0x4c2f88219043a 0x136c01585e880a3 0x11cc29f80130be2)) (q (w 0xbec0c782568057 0x83c10885db0bb2 0xa1c2f1850b0056 0x17cc2f380250bd6) (w 0xae3c582fa804b 0x83c10885db0bb2 0x14e01180210bce 0x1c6239802505dd)))) (q (q (q (w 0x4c03889390ee9 0x17ac4b9860680e3 0x178c2ee85d7006e 0x1dd42f785e9102e) (w 0x4c2f884d909b6 0xbc0b58473004a 0x9402d853f00e2 0x144b5403788e6)) (q (w 0x1094028400588ba 0xde01b801f0032 0x13643ba83a30bdd 0xdc2ed80130be2) (w 0x11cc012805b0a7e 0xde0748834804b 0x23417d87a310fe 0x83c10885db0bb2))) (q (q (w 0x4c2f38547004a 0x2340154025890a 0x29b42dc402b825a 0x14605b80c50312) (w 0x1c640888010bdd 0x17c2028c0510bc9 0x844239801300e2 0x940fb87610be6)) (q (w 0x1764015876080e3 0x962f3802500e2 0xae2ed802b0bb1 0x942f9803b00b5) (w 0x66420987d28077 0x11c42ec85eb0bd2 0x942ef847508de 0x17c442585e880e3))))) (q (q (q (q (w 0x1c401d80590026 0x52601285df0582 0x1c40a4881d094d 0x177a038c0130582) (w 0xec0388025008e 0x1c601280590bbe 0x17ac237803b02f1 0x942ef8071050a)) (q (w 0x943878774804b 0x4c0388021003a 0x7dc4088760804b 0x4f401086e48077) (w 0xec06f83910f1a 0x13643ba85ef00a2 0x15142f280130be2 0x14601285ed0be6))) (q (q (w 0x177c2f5825f0d21 0x14c141828710d6 0x23c1c680538046 0x179402883910f1a) (w 0x1c601285ed0a8a 0x14e047805100a5 0x14c40b87c70bc1 0x17b42a285e5011e)) (q (w 0x1c400985f1004a 0x20b424e89be80a7 0x11e42ec85df0202 0x15142f2800d08f6) (w 0x4c2f880250bda 0x64427d817280e3 0xf9c39788cd1086 0x16e441e80710bd6)))) (q (q (q (w 0x3402885f30a92 0x4c2f885450bca 0x178c01285ed0076 0x844015403b80a6) (w 0x1daa015c5e7041e 0x1c608084a30ec6 0x255403288470b71 0x4c2f881f7041a)) (q (w 0x258c466413d8056 0x4f43b5818b1442 0xa6c2f7805b00a2 0x1794006802b0076) (w 0x17b400985f10a8a 0x115209ec5e7004a 0x1b542f5414988ce 0x4f4094814902f3))) (q (q (w 0x17cc2f38071005e 0x15142f2800d00a2 0x4c2f880250bda 0x23c06d40718056) (w 0x17b42a285e50f1a 0x4c2f88563004a 0xac01d85ef0be6 0x17ca01dc0710ec2)) (q (w 0x1c600985f10ac6 0x20f424089150bbd 0x1c42f780530bc6 0xbc01080510be6) (w 0xec011801d0f1e 0x17942a485b9001a 0x17b400985f10a8a 0x1d82029c02b004a)))))))) (q (q (q (q (q (q (q (w 0x5e2038c1f703e6 0x1c4029878d050e 0x8c00e878f005e 0x17c4006803b0042) (w 0x17cc2a285e50026 0xac02880250bda 0x11ec0f785e88027 0x16242f7853f08fe)) (q (w 0x1ec00f808d0bb6 0x2c42f187b3005e 0x235c2f0805b080e 0x6240aa83c90072) (w 0x1440158013016e 0x942f685450bca 0x105c08b89f48027 0xae02082c8804b))) (q (q (w 0xee31582690d4d 0x1e22028c7eb0169 0x14e2b082fb025a 0x166a02dc3930cfd) (w 0x1412038c5a710de 0x214430940db887a 0x4b432741178b76 0x83c022878f0236)) (q (w 0x4041f183dd00b2 0x21ac08d89d6827b 0x164137853b011a 0x1c2430883e70c1a) (w 0x4f610883dd027a 0x18440ca826b11cd 0x25ba0a4c2110e12 0x4040aac0590546)))) (q (q (q (w 0x6660f38a3a82f3 0x5240e9c10112de 0x164151837b027a 0x16415181d2827b) (w 0xbf41c4860c83a7 0x7562ec83990c02 0x1fc4099855d1441 0x7be30480ff04ae)) (q (w 0x1c2402c815503aa 0x756108813d03a6 0xd2c1b4836b022d 0x9bc10186c50c0a) (w 0x17641cc80590a16 0x7bc30641178422 0xcc01c859d022e 0x79c03581bd1246))) (q (q (w 0x8440e9870903aa 0x14ac1a34117827a 0x79c03581bd1136 0x7be03381ba83ab) (w 0x23d438481af04ad 0xf7429b850b03de 0x75430082fd07da 0x8441bd84a1022e)) (q (w 0xa401e41af827a 0x18c03285bb04ae 0x1c240ea8601035e 0x45c1f6821106f6) (w 0xfb20d7c13d0942 0x6bc08084a107c6 0x74a08bc13d022e 0x1da4029413d87da))))) (q (q (q (q (w 0x20c1f1813d032a 0x26c3c741af8202 0x18940bc83dd008a 0xf8c0cc820f00b2) (w 0x52204dc101035e 0xdec250886b0882 0x1834384808300b2 0x4a418d41798422)) (q (w 0x79c0358a3701ce 0x74e2a5845e8333 0x244405780b7019a 0xf20eac7090106) (w 0x18042dd81d30a86 0x232c0bc403d8422 0x1674060803d0c22 0x6640ea8063074a))) (q (q (w 0x1c2404189110b76 0x45c108809b0c12 0x2444008809c807b 0x20c066836110f6) (w 0x4610887090c0a 0x6bc30f80cd13f5 0xf41c883930022 0x240201ec20f022e)) (q (w 0x240204dc0b70192 0x26c05680650932 0x114426861f0726 0x26e10780811272) (w 0xa44da81131419 0x24443bd81f500c6 0x114096887b10d6 0xdec04d898b0106)))) (q (q (q (w 0x99405a409b807a 0x14dc19e409d8a76 0x34c07140ad8486 0x45e068872881c7) (w 0x16413782430139 0x7d40da8158813b 0x114096808d0ac2 0x12fa0acc77d0136)) (q (w 0x263c31584d71432 0x15ec4a4819105ee 0x1f8c0d180f306fa 0xdec03580650006) (w 0x5e610786210a16 0x1dea0ccc19102e5 0x26440bc80590a1e 0x26c0ac837b041e))) (q (q (w 0x10ec1f4805904de 0x1bb43134179807a 0xdec107899102f2 0x5e604d81590ec2) (w 0x5dc110854309ad 0x83c06980d10b3e 0x235430f4177816e 0xdec4c8805902ee)) (q (w 0x56405b809b0ec2 0x4c43e64177841e 0x5dc2a286268347 0x167c3c2820f02b2) (w 0x26c4c880590346 0x5e431280b706f6 0x83c0ac81770c4e 0x5e6068898e82ef)))))) (q (q (q (q (q (w 0x24741bd89911201 0x56404d83f502ee 0x1eec313409b841e 0x2474315898f0a8a) (w 0x16f401e862302ee 0x564107809b0c3e 0x56404d861f0a86 0x26e0bb89c3041e)) (q (w 0xbdc17e82510c01 0x18320acc0590546 0x180410683b90fe2 0x63c081840301ce) (w 0x5640dd81bd0316 0x182c02c82a306f6 0x56625087090422 0x18c035835d0c01))) (q (q (w 0x84430580590a6e 0x1fc20bbc03d0136 0x9b4306801b08ae 0x180417e837d013a) (w 0x2d40ac885b03ce 0x142c25083eb02ee 0xe64384803d0c16 0x27604d82110bb2)) (q (w 0x84430887970291 0xdec04e81498e12 0x1c24046809b007a 0x854300409d8136) (w 0x128410880590546 0xe4c00841598292 0x4604e809b0722 0x16410880ad0c15)))) (q (q (q (w 0x20c0a4815905fa 0xf404d8709013a 0xcbc00881d506f6 0x1c2404e808302b2) (w 0x461bd803d0136 0x14c4003838b01c9 0x19dc10786290a76 0x184201ec6b30022)) (q (w 0x83c31482110ac2 0x1ac416f85d08137 0x18c03280290d3a 0x199c02280b50f1e) (w 0x26c30881e51316 0xf410786290422 0x83c0468628807b 0x26e090803d807a))) (q (q (w 0x67204ec61108ea 0x234a056c611007a 0x1aaa072c1c7018a 0x1aca090c0e503c6) (w 0x26c27c85490a36 0xd7c09086530902 0x184401e8007038e 0xdfc32941218ba2)) (q (w 0xb0c2a086ab11aa 0x1744062839d079a 0x225a0bbc1210d62 0x4843588177013a) (w 0x2ec090842a82ef 0x2ee308803d000e 0x3142a7851f0d65 0x2ec44b861102d6))))) (q (q (q (q (w 0x174409086b102ee 0x2ec176809a8177 0xf144de83028243 0x11fc352869d0796) (w 0x194c173812108f6 0x24355883b015a 0x314308803d000e 0x2ec33b82ed0ba2)) (q (w 0x7041df863e815b 0x2c3648611007a 0xd404e80e50d62 0x16cc30885d1018a) (w 0xa7404e40bb815a 0x10aa04ec0bb0ca6 0x174406286c9038e 0x27435580ad0b66))) (q (q (w 0xa7429f409d8c22 0x2742a28684815b 0x2ec4ee86aa8177 0x228205dc0730c22) (w 0x2ec0e386b1013a 0x11d446f409d8ba2 0xa842f740bb8c22 0xa241ce40e5874e)) (q (w 0x2ec04d86f505da 0x151435986ab01ca 0x2ec04d82ed00e6 0x33c46b40bb8c22) (w 0x2602090c09d01cb 0x81431485ef0192 0x5de04e81f703fa 0x16cc0b4819d843a)))) (q (q (q (w 0x1204355865305ce 0x1cc308803d08ea 0x1e6438a41a38d66 0x5a4389853f0c52) (w 0xf400383a50b66 0x1acc04e80730c22 0x1cc34288870346 0x2ee35982c30176)) (q (w 0x676039803d0339 0xe940d1c3bb0b65 0x5dc0398611007a 0xf409081a2835f) (w 0x4860bb80730c22 0x1204329813b10cd 0x33c53586290a7e 0x19dc0ce81690b66))) (q (q (w 0x6bc2f7812105da 0x274308803d000e 0x1f52003c6b30176 0x3244fd409d8126) (w 0x48640c80dc8177 0x1c046869300a5 0xf601e821c80a7 0x1d3209dc1d10375)) (q (w 0x40400641778342 0x56c0808174833b 0xe7417682d3025e 0xf2097c0070136) (w 0x7dc097816300e6 0xbb41ce8007013a 0xf604d86f50136 0x26e42a889b08b1))))))) (q (q (q (q (q (q (w 0x18a40b180731185 0x5c4003405380a6 0x4044d7407380a6 0x1c025815f00e6) (w 0x1a039c053007a 0x11f434e80530516 0x1e039803d0ca6 0x160a01ec2d704f9)) (q (w 0x14e51a828b0322 0x1752039c2cf055d 0x1ac196409d8356 0x56e4ba8006825f) (w 0x1fa0b8c3931051 0x172a03fc079074a 0xff427841a184ce 0x6be26080068347))) (q (q (w 0x2d20e9c08f0ec9 0x4431641d5807e 0x7961e9865083c7 0x1a0f7c781000d) (w 0x64400342018616 0x80e26880068323 0x1a102c4bb000d 0x12f400342158972)) (q (w 0x8861f380068433 0x1a12fc4a107d9 0x12dc00342678966 0x9f6258800684d3) (w 0x1a144c307000d 0x1284187429b8612 0xabe25083128543 0x1a0cac195000d)))) (q (q (q (w 0x205c00342c1899e 0xb4e25083ea859f 0x1a16fc88f000d 0x232c00342ef924e) (w 0xc0e422800685f7 0x1a183c4eb000d 0x1b44003430991f2 0xc3e2cb80068617)) (q (w 0x1a189c585000d 0x1284230427f84fe 0x9ce13980068637 0x254218ec367000d) (w 0x1284462432d8942 0xbce1798006867b 0x1a1aec717000d 0x289c00343619212))) (q (q (w 0xda645b800686cf 0x1a1b5c711000d 0x2524003437d94be 0x5ce0b9800686ff) (w 0x1a1c4c607000d 0x13ec003438b934e 0xee625084868733 0x153212ac4a104a9)) (q (w 0x1cbc00343bb8942 0xf2625084c8877f 0x13da1e5c4a10fe5 0x128437a43d38942) (w 0xf9e250871487bb 0xde21f5c90b000d 0x128413d43798942 0xfb625084ee84f7))))) (q (q (q (q (w 0x1a204c4a1140d 0x12842014417898e 0x6e625081b88807 0x124a1d1c3a3000d) (w 0x1284109442b8942 0x10f640880068427 0x1a220c4a11049 0x12842b2445790d6)) (q (w 0x426250810888c3 0x1a242c977000d 0x128446c448792ba 0x1b603680068927) (w 0x1a0f4c1e9000d 0x128404b40e181c2 0x11ae2358006812f 0xe72176c4a105d9))) (q (q (w 0x1da4003439d8942 0x1276250870a8933 0x1a251c4a10f0d 0x14e400342eb85d6) (w 0xb1e25082c6894f 0x1a254c6db000d 0x66400340a18142 0x123624680068333)) (q (w 0x4f2130c261000d 0x36c003413d8942 0xd361a6800681b7 0x1a1b2c365000d) (w 0x128443444b191ce 0x26e250809a8967 0x1a029c053000d 0x1bdc313400783c2)))) (q (q (q (w 0x14d4131823c83c3 0xa9c35e814104ee 0x19cc00886a884c7 0x1286040877a84ef) (w 0x12de29d847b005d 0x185401780110c05 0x83c0f1861c8973 0x1a1c4a585f083c7)) (q (w 0x83c52680588977 0x12fe1de861e897b 0x82a0ffc39f03fd 0x31c4c4420b8286) (w 0x2fc30f439f8a7a 0x4943aa44c18bb6 0x17c403e8678898f 0x1fc062814e8993))) (q (q (w 0x172405c85e6829f 0x16ac05e8842899b 0x16d405e85f0899f 0x13464e280f2817b) (w 0x2532273c4730c4d 0x97a275c23507f2 0x252c2f644ef8de2 0xfdc27544f18c4e)) (q (w 0x13de2cc85a889d7 0x13ac0e781cb01e5 0xd543f3818489d7 0x13e608088f2830b) (w 0x243a27dc3bd00b1 0x13e4022810109de 0x21ec0c2845e89df 0x23f430786130832)))))) (q (q (q (q (q (w 0x2d4466893b00ca 0x259c3de83ed1442 0x1824017825f08c2 0x13bc25c80910c02) (w 0x61627784b90882 0x1a5a1edc3db0635 0x1722230c66f0022 0xc6c5338391133e)) (q (w 0x1d6411d867d08c2 0x18841fe83691316 0x3ac07783f7041e 0x2441ed431b81e2) (w 0x262c1fe83690476 0xc6c107862107ee 0x3bc07880eb114a 0xeec42f409188c2))) (q (q (w 0x262c391868d14ae 0x3bc07580f108a2 0xda417683fb07f2 0x1a3a18dc3f707fa) (w 0x221edc5450012 0x151434a868f09b2 0xff41b480910a86 0xff41b482ed07ee)) (q (w 0x24418d802f07ee 0xc6e048853e8013 0x304230c3a50b55 0x3bc07580f1099a) (w 0x7f434b44cd8b92 0x13e6391868a89df 0xc6c23a8471005e 0x1a3c04883f907ee)))) (q (q (q (w 0xbc42d5431b8a8a 0x3c40b18169093e 0xfec1fc80ef01d6 0x1a54002868c85e3) (w 0xbc2a1891f0eba 0xfec1fc83f70e46 0x3ac31084ef0122 0x42c18d80ef01e2)) (q (w 0x49c2a2868f0012 0x1a3c2a187311332 0x24085831b0a8a 0x1604880eb07ee) (w 0x260b582f10d1d 0x11fc3468451005d 0x42e1fd83f708ee 0x11c429341278a7e))) (q (q (w 0x1c8c222802e85e3 0xbc434589590a8a 0x24429f83f907ee 0x20fc2a1869509b2) (w 0xfdc00283fd06ce 0xc6e07780eb01e2 0x295c34682f10969 0xfec1fc872308a2)) (q (w 0xda418d87590122 0x3ac07883f707fa 0xf6c017449f81de 0x1d642708091093e) (w 0xff41b4883f0636 0x3bc07580f107ee 0xbc6178853e87b7 0x188427780910439))))) (q (q (q (q (w 0x138c178449f87b6 0x24017872314ae 0x1d641ed86f3093e 0x3ac1fc83f70636) (w 0x2604880ef01e2 0x3ac07888d7099d 0x2405b800501de 0x22439484cc85e3)) (q (w 0x141788009016e 0x192c2ad868c800b 0xfdc347847308de 0xda402140098472) (w 0x3ac1fe83f7107e 0x113a021c0ef01e2 0x2261fd83f70502 0x8e61fb83fd06d1))) (q (q (w 0x24426c80430a7d 0x22432542f18d2a 0xbc425b84810d1a 0x8e42a08091005e) (w 0x1c8c0938a568113 0x150434a84d90112 0x10c04883f907ee 0x3c407780eb0472)) (q (w 0x137c085883c8113 0xfe41fb872314ae 0x3bc075875d0122 0x42e044866f01e2) (w 0x49e34a80911019 0x25643ac8a030ad5 0x8fc09384810c96 0xfdc078868b082a)))) (q (q (q (w 0x141fc80ef01d6 0x2002093c091005e 0x150434a812708fe 0x3ac3ae80890cde) (w 0x42c01780f101de 0xff41fb83690122 0x1724064872a8113 0x164c2a4807b0bce)) (q (w 0xa04337839302e2 0x1a34325814104da 0x2441fb847708fa 0x3ac0fe80050cfa) (w 0x10c048853f01e2 0x3ac3ae80890c42 0x1a5426d80f101de 0x247c280410b8a82))) (q (q (w 0xfdc26d810b005e 0x224310809107f6 0x1262085c5410d2a 0x4740e284d903be) (w 0xfec017891f0d1a 0x18840fe80430122 0x3bc075875d0112 0xfdc2a0869501e2)) (q (w 0xfdc085868b0e46 0x11d42b4408987f2 0x8d41fb80f104c6 0x2441fc823b01d6) (w 0x13e2085c0890d1e 0xa34346412789be 0x244085853e82e3 0xfdc093410b8086))))))))) (q (q (q (q (q (q (q (q (w 0x24c4337412787f2 0x295c271865f06ce 0x1433e83fd07ee 0x1d740fe80890d1e) (w 0x188407780f101d6 0x42c09389ed0d1a 0x42e1fc83f70e46 0x2fc06384610bcd)) (q (w 0x1d74085802f0356 0x3bc07880eb0c42 0x1a3c002867d0122 0x1e642f340eb8112) (w 0x19f406280bf0b92 0x422077c0eb000a 0x3c603481d106e2 0xfe41fe80f90a09))) (q (q (w 0x3bc41780890d1e 0x197c34583c70c96 0x136427084df0d2a 0xfe41fe83f706d2) (w 0x1a3c07580050cfa 0x3be048802f0112 0xfdc077812706d1 0x14fa077c0eb07fa)) (q (w 0x22402180910012 0x1cdc017400981de 0x2441fd83f708a2 0x22434780050cfa) (w 0x2433780ef01d6 0x1a3c021809102e2 0x1634b80ef0112 0xa8c0368213055d)))) (q (q (q (w 0x10e14e84348013 0x872044c5c50cfd 0xb0c12c40919012 0x3be1ba820481d7) (w 0x1d2207cc4cb055d 0x14fc3af810b8e26 0xbc40581278f56 0x21fc11980b70f26)) (q (w 0x2440f830d0162 0x15144608857008e 0xa7415180590a86 0xf0c093417180d6) (w 0xbcc0f6802f0892 0xad412980b1055e 0x111c48280470996 0x1642a183d90ea6))) (q (q (w 0xb9416e829d0546 0xc7c19182d705c6 0xa093c0050e82 0x4042a941c580d6) (w 0x5c20efc15f098e 0x49e032806b024e 0x5c602581df0ea9 0x77e002873f0619)) (q (w 0x8cc11b82f50f25 0x7b4058817103be 0x49c02584430012 0x13c433a417180d6) (w 0x16410e8703124a 0xbdc0a787610546 0x241518059005e 0x19409383a500d6))))) (q (q (q (q (w 0x14375829b02e2 0x1bac18f806b01f2 0x26cc19b40f9800a 0xc3404781de840b) (w 0x1ac09380f90f72 0x27445e40f9808e 0x2dc19b885d06a6 0xafc40f823f0162)) (q (w 0x19409382f700c6 0xa8c02c802f038a 0x3e40358009008e 0x9b4200409d82e2) (w 0x1eac023829d057a 0x1ac004861f023a 0xa8c02c8171005e 0x3e4460809d0d02))) (q (q (w 0x15044da4009824e 0x31c04ec2c3079e 0x5c19188e281f3 0xaf4186897d0162) (w 0x3e40238857103e 0x31c0b4821d03ee 0x3e61518059009a 0xb9c03c84f7079d)) (q (w 0x1504102411d8586 0x18c08e82bf047e 0x714032812705ee 0x1e4a08ec0470012) (w 0x7b40ef8233013a 0x16406380f9005e 0x2403281270546 0x27608e806b008e)))) (q (q (q (w 0x15044d9873d0671 0x1940e28009013a 0x2609382f700c6 0xf7429f409d8686) (w 0x19cc2ab89de81f3 0x49e002823c823b 0x1d020b8c00506dd 0x1441b41c5800a)) (q (w 0x7b6002830683bf 0x1b9a079c00501e5 0x1418e4205800a 0x8d600282c88427) (w 0x28da11cc0051459 0x1447f423b800a 0x94e00282b8847b 0x154212cc005082d))) (q (q (w 0x140454263800a 0x9b6002855e8117 0x7aa146c0050dd5 0x1415d41eb800a) (w 0xae600282da856b 0xaa15dc0050919 0x14029402b800a 0x5f6002817c80a7)) (q (w 0x20e2002c00509a1 0x23a2161c2270452 0x8a41128823096e 0xb2630b843b0702) (w 0xb5e26980091009 0xb5a16dc5410c81 0xc941294205840a 0x49c19484a684a7)))))) (q (q (q (q (q (w 0x88418483a106ce 0xb5c126825285bb 0x11a432142538502 0x89c11285450c6a) (w 0x88c27a42818c66 0x5941c142e5844e 0x19020b2c227044a 0x89421f42f191de)) (q (w 0x190a17ac63d0452 0x88c35d43078a0e 0x1aec31a4309844a 0xc76474863a8637) (w 0x1b620f5c22103d5 0xbc218fc2a300b2 0x1b7431c42f18a86 0xc9611087d28647))) (q (q (w 0x177201ec03d03bd 0x77e03d807d109a 0x1b82194c2210759 0xa1c30b827f08b6) (w 0xca41c88643069a 0x190c21f863c8653 0x18ec11482250a8a 0x88c19a43298652)) (q (w 0xbc431e4337844e 0x18e411482230a8a 0xc2403642f18652 0x18ea194c2f10c6a) (w 0x11d423785fd0336 0x18bc14e8323015a 0xca430b820f0612 0x190a056c2f10c6a)))) (q (q (q (w 0x18bc0f5863b05ea 0x18f405684e30c72 0xbc418d40ad8c62 0x2b417ac223044a) (w 0xc2431a40ad8c7a 0xbd617a863c8613 0x18bc141808f059d 0xfaa056c0ad05ea)) (q (w 0x137416d42cf80d6 0xb6e17282da85eb 0x2b4178863505ea 0xb92056c2cf0c62) (w 0x2b414042e589ba 0x10f40d3823a8503 0x644076874d026a 0x1b42a1831a826b))) (q (q (w 0xa0431e82250446 0xbc60ee80e0834f 0x18f426e81f900d9 0x440d386410502) (w 0x69e05686330a16 0x142c113822505e1 0x1ac05686330c86 0x69e32181a70c62)) (q (w 0x18dc116822305f1 0x18cc11580010bea 0x45a000c4dd015a 0x41aa85bf03ba) (w 0x89c11282e50c6a 0x18cc0d386170a32 0xc7c30b4001815a 0x7760568633034e))))) (q (q (q (q (w 0x18e42fe83250c75 0x18f4238847508de 0x23843c741f98502 0x146411482250092) (w 0x2b431981a70c2e 0x18ec0ee84e30c72 0x7742718639064a 0x23a2024c63103f2)) (q (w 0x185c28c8229044a 0x8ae0568633034e 0xdfc49d82850281 0x8ac31d822d8442) (w 0x138c31c80490bfa 0x432081f903ba 0x190a000c62f0c62 0xa3431a85a10fc2))) (q (q (w 0x69c30b82bd038a 0x11c31740498c5e 0x7761b1846a838b 0x18bc0e282850091) (w 0x11d418e800103ba 0xa0431e8229044a 0x18cc0d386170a32 0x1ac0b24049815a)) (q (w 0x18cc0d386170a32 0x596000862f015a 0xb22024c0490bfa 0x3ac31c41c5834e) (w 0x18ec142881d057a 0x1904000862f038a 0x5942fe816b0092 0x18bc02382810c7a)))) (q (q (q (w 0xa0431e83090003 0x2b40ef86328093 0xe0c02481a70c2e 0x185c28c8227044a) (w 0x9940568633034e 0xa0431e800108e6 0x4ba000c2250446 0xb34024c8ad0696)) (q (w 0x2bc05b80cb0b42 0x18f2056c08100d6 0xb5c1a585410fd2 0x137c26c86390c82) (w 0x164317829d0a7e 0x168405b8001015a 0x1ac04080af0196 0x18cc2ff8642815b))) (q (q (w 0x18f431c825305ae 0x12dc23a847f0c76 0xab2075c04b0bfa 0x2b4075862f059a) (w 0xcc05b80cb0b42 0x1ac040870f015e 0x17f2056c2250446 0x120431c863b01b2)) (q (w 0xcd206cc47d08f2 0x1d4406485bf06a6 0x89c11180d90c5e 0x18d4056863109c2) (w 0x1384021412f8002 0x59600080ad0c62 0x1384113822313b5 0x18bc00080ad0c62))))))) (q (q (q (q (q (q (w 0xbb4033416582ca 0x16fc03283270276 0x5941a883530c82 0x18c427082270452) (w 0x16fa056c001015a 0x83c30b835314ce 0x5964ed82110bfa 0x2b631a812f0159)) (q (w 0x17f44c581650c61 0x14dc02c82110c2e 0x4be1138223041e 0x59600084e1066d) (w 0x88c2a086bb0c79 0x8a425741a7844a 0x18ba0e2c001044e 0x71414e81dd834e))) (q (q (w 0x16fc032813b0316 0x5941a883530c82 0x209dc00109c2 0x7743204165860e) (w 0x62c0b281c509b2 0x18e411e80010c6a 0x62c0b281c509be 0x4ec318806b0002)) (q (w 0x1b242d041c58c6a 0x7043a6802b0bfa 0x1032015c06b0376 0x88c015863909be) (w 0x6fc07a80010452 0x69c320402b80d6 0x18bc0b2853f09b2 0x4ec31881c50056)))) (q (q (q (w 0x177405f8001025e 0x8d2015c635015a 0x17f4240862f01d6 0x18f2075c06b0e9a) (w 0x14cc2fe847505b6 0x1d941bb89f8825f 0x1e3c03289bf003e 0x4bc025874d0202)) (q (w 0x3ac31880d90c5e 0x18d405685dd017e 0x72409040d98056 0x279c32040eb836e) (w 0x2b431a80eb033a 0x12c05984710c7a 0x17f423b863b0886 0xac23e862f08fe))) (q (q (w 0x98c0bf8422815b 0x18bc2fe804b015a 0x11f423f863d0c76 0x2b6015847108ee) (w 0x19c05680d90c71 0x8a4015852d0a66 0x22aa015c001044e 0xb0a033c2d7012e)) (q (w 0x150c320864309b2 0x4183802b0002 0x84c11981ec8003 0x6bc0d187350a86) (w 0xc2c0878221042a 0x1cd4109402b82b6 0xa240cc80f30a86 0xc2c08782210466))))) (q (q (q (q (w 0x3ba056c02b02b6 0x26a41a38431036a 0xac056830d024e 0x8840f782970576) (w 0xbca015c30b02b6 0xc3c4d484390462 0x9fc0a0819106fe 0x43c110802b0046)) (q (w 0x7b2015c15b0616 0x49c125830d0a86 0x2b60158221052e 0x39c21c828506c1) (w 0xa242a280d988da 0x8cc14b838903de 0x3ae2a18221015a 0x39c1a281b513e9))) (q (q (w 0x7bc2a2846d01b2 0x8cc14b82bb0712 0x150c11080ad061e 0x8c13f40ad81d6) (w 0x151417940d9815a 0x364225823701d7 0x3fc0a040ef815a 0x43e11084850322)) (q (w 0x43c17080250379 0x93c1a0838b0442 0x49c232854303da 0x364225802b0442) (w 0x3aa012c0ef015a 0x2b406c844b0462 0x88446d81268057 0x3bc06c802b004a)))) (q (q (q (w 0xae02e8626804b 0xdb2056c0cb11ed 0x31c16a40cb8d7a 0x8843f6805081b3) (w 0x83c0158a6881d7 0xc4c782d08057 0x43e0e9870881df 0x78a090c0630675)) (q (w 0x23c0ea410f821e 0x9c42cf412f8e12 0x187c19d8063025e 0x188c12180b70a6e) (w 0x18742a28059041e 0x135c38d412f841e 0x4ee29b820f0c56 0xac31180d10a86))) (q (q (w 0x83c08784bd025e 0x12f4097802b097e 0x83c08780b700b2 0x56e047877a825f) (w 0x164151806b0806 0x5e430d41658e12 0x56c3844179841e 0x19445e890c82b7)) (q (w 0xc097817902b6 0x78c107810f02ca 0x56e0e8865a825f 0x240c10788bd09f5) (w 0xb3c0f14165841e 0x20cc0f1412f825e 0x5920bfc709008a 0x43c05b817f00ca)))))) (q (q (q (q (q (w 0x4be107861f025e 0x187c097800d0c55 0xc54315412f841e 0x34c2cf862300b2) (w 0x4bc2a2802b021e 0x34e0978543041e 0xb3c3c788bd062d 0x150c30f8045011e)) (q (w 0x4040ad810f016e 0x78c10780d30e12 0x5961f1813c825f 0x1c240698101025e) (w 0x5e41598002825f 0x1c3c09a8063021e 0x1143c7826d0ffe 0x4041f1813d137e))) (q (q (w 0x43e09780d30e12 0x6a408782f70431 0x4f41368191146a 0x1141f189bf0f1e) (w 0x43e38480d30202 0x1ffc011838f03c5 0x1c2407d80450f1e 0x1ac0774135821e)) (q (w 0x3ec0de806300ca 0x188c1078709021e 0x4ec01540ef841e 0x1c243f1810e8277) (w 0x7340f3898f0276 0x4d4311812f01de 0x1ba2077c20f021e 0x4be384810f01f6)))) (q (q (q (w 0x28ec1bc826902a9 0x3bc09780d3146a 0x34e384810f01f6 0x2e422f82a90769) (w 0x4c1b9838d07aa 0x8c20c82070972 0x3fc00d812903d2 0xdac22b8a35020a)) (q (w 0x2341088487032a 0x1ebc4f140ef81a6 0x176422f8029016e 0x17c3b880b10c2a) (w 0x8dc00e81f10516 0x3b410481430466 0xa84157842b0372 0x84404680ef030a))) (q (q (w 0x28a42ec405f81a6 0x2104045860d0722 0x4a425c86150882 0x34c0c280e700be) (w 0x4040b240ed8422 0x4a407940ed81da 0x10f404681ad1232 0x6541b581bb01fe)) (q (w 0x34c02f80ed06fa 0x4a448c877080bf 0x12e4077818507da 0x3b6069808d0422) (w 0x55412f84410971 0x34c10880ed06d6 0x4040b2805281db 0x17e02f802b01da))))) (q (q (q (q (w 0xac2a082b70c25 0xe4422a860d1452 0x14440a385d905ee 0x740dc808b120e) (w 0x29c38784b90c2a 0x62c17780e70252 0x2474135898b0476 0x34c108805f00d6)) (q (w 0x6e407384628057 0x29c0ac81030482 0x9ac4c581bd0952 0x34c197806b123a) (w 0xfb43b8405f8056 0x17c10884b901a6 0x95c499860c8117 0x14ec29b808b036a))) (q (q (w 0x17c300824301a6 0x16401582110c16 0x1dc4069408b81ea 0x1941c28418814f) (w 0x4dc0de861300c6 0x90c06985370116 0x844305805f0c02 0x2202045c0590056)) (q (w 0xda4058838d0132 0x115c1f4801b0046 0x39c04682fb0292 0xac0698273087a) (w 0x34c3be808b8116 0x27bc49986a081cf 0x14ec29b80110cd6 0x1962008c0590546)))) (q (q (q (w 0x9dc00886711392 0x165409687bd08ae 0x34c02c853b0a6e 0x22c07a805f0056) (w 0x34c04680e7036a 0x4604580d3005a 0xa015c08d01a5 0x34a016c01103ce)) (q (w 0x21b4175405f825a 0x3843e7806301e6 0xac0f38537030a 0x34c0948011005a) (w 0x29c1dc408b8422 0x34c02c82a301c2 0x484108802d0056 0xd54045860b0486))) (q (q (w 0x106401680590a6e 0x17c108801100ea 0x73c0e580f2805b 0x844094802d0c26) (w 0x6c02f801101a6 0x34c1f684b8805b 0x2d4108801103ce 0xb401580d308ae)) (q (w 0x17e0fa80d280b3 0xb402f81b100b1 0x1df202cc0110056 0xb400881f50362) (w 0x4602c802b01a6 0x442c6402b8a7e 0x4340ca879e805b 0xe942f64059873a)))))))) (q (q (q (q (q (q (q (w 0x1d60a5885a80bf 0xcfa045c0110925 0xa9c01540a78022 0x1a6c35e822e816b) (w 0x9841f040d38c4e 0xd5c36f40e78d7a 0x3be00882c681db 0x87a07ac01102a5)) (q (w 0x4410e41038022 0x43e008821a820b 0xa92090c0111001 0x442a440018002) (w 0xbe008802e8253 0x22fa097c0111339 0x4438c41358022 0x4f600886c28277))) (q (q (w 0x211a0a1c0110849 0x4425941498022 0x3e600880f882a7 0x16c2048c0110121) (w 0x4406541558022 0x4600884fc8197 0x1be2043c08708ad 0x6e421e415989ba)) (q (w 0x5e626c802a82cb 0x23c2138009071d 0x2244015417f8506 0x62e271802a830b) (w 0x1a9a0cec9930c4d 0x22c00141a38a82 0x69e1e4802a8117 0x3d20d4c00b0055)))) (q (q (q (w 0x43a07ac99b080a 0x6b60e0843d03ee 0x1ad2087c1c1021d 0x21fc34485410252) (w 0x153c14781190b6e 0x7d408d812d005e 0x1940fb808d0baa 0x1b40d681bb087a)) (q (w 0x6543b74119832a 0x1aba08cc119016e 0x2043b0412d88e6 0x29c0b941ad811a) (w 0x62c33540a7836a 0x2cc03580a682e7 0xfa435486a1011e 0x29e00f80450f1e))) (q (q (w 0x29c05b80a50529 0x1140d6816100f6 0x18b404784c3003e 0x2dc08240a5811a) (w 0x29e3f78163035a 0x1ea403580e702e5 0x23c26180b302de 0x11540a286a1011a)) (q (w 0x1e3c010845905a6 0x29c3f7801f008a 0x31c1e740a5814a 0xaa026c04d01ee) (w 0x58c08140a78dfa 0xfc02585a281cf 0x51605b875081ef 0x62205dc0bb0311))))) (q (q (q (q (w 0xbc24085a3028a 0xf14062807f0176 0xe942ef407f818e 0x2dc203802f0902) (w 0x155205dc07f017e 0xbc4fd87a108e6 0xf1405b80bb088a 0x2dc02084828177)) (q (w 0x2ec03f80bf0026 0x2ee50f814080ff 0x250a05fc1310899 0xa1c047804512d2) (w 0x19d205fc8c9017e 0x195a062c64708e6 0x17ea0a2c6af08e6 0x3160628393025a))) (q (q (w 0xaa096c1771279 0x92c093416f888a 0xd1c04b834882e7 0x16b4063867e812f) (w 0x584088826c818f 0x5ec017411182be 0x3f607e802e82ef 0x5620bdc2550055)) (q (w 0xac0e381290a36 0x243c017412989ba 0x6be0fe813482b3 0xe6a0dbc0ef0005) (w 0xaa0dcc61d0c36 0x22401541c59376 0x446088893c8113 0x64a0dcc1b90c3d)))) (q (q (q (w 0x7dc082419383a2 0x5760ae802e8393 0x446080812d0221 0x88407581b106b9) (w 0x71c083412d80a6 0x195c2fd80de8363 0x6641df80ba8397 0xaec16b8221050a)) (q (w 0x2ee11088cd0756 0xa0cdc19b005d 0x7361a5835105ae 0xf616b824d0079) (w 0xba0eac4750275 0xfcc24441118222 0x1d8443e41dd87e2 0x195a0efc62d0bb6))) (q (q (w 0xe1a0f1c5a30fb2 0x7f42a741e78a26 0x1f74013805683d3 0x5a414387ed0b6a) (w 0xc2c12e854f02c6 0xe8416f8127085a 0x9e16e8221119a 0xba02bc4dd070d)) (q (w 0xd64313412d825a 0x4d63b0813483db 0xba0f7c3410679 0x6ac32b41818302) (w 0x7e612a804283e3 0x1d9a0e2c3c90389 0x9144a981fd0ac6 0x7161ee81c4840f)))))) (q (q (q (q (q (w 0x177a104c5450cfd 0x2054093420f88fa 0x1254017421182e2 0x8564e6802e8427) (w 0xd3a10dc00d136d 0x1b3c053421d84b2 0xc60188618814f 0xba10fc1f10ca1)) (q (w 0x35c1c642238492 0x7be0f7841a81af 0x24ec1bf82870281 0x73c13d41418442) (w 0x62e0c58002844b 0x1de03b84a5053d 0xd141a3830502e5 0x1924239868282e7))) (q (q (w 0x8a62738618844f 0x1a220b9c17102e5 0x274108422b8f82 0x276093824702e2) (w 0xba093c5150d41 0x5c622280bf817e 0x12720e9c1d3005d 0x1f1a108c08f050e)) (q (w 0x5b42cf422f8bf6 0xd2c16b86ca82db 0x2ae055802e8467 0x83e0ff820f0bd1) (w 0x167c30c871d0185 0x8cc4da40c38b7a 0x18642c7859e8467 0x3ec01742358c5a)))) (q (q (q (w 0x4c6098802e81f7 0xba0afc15f005d 0x404017416182c2 0x8de0a586c68203) (w 0xba022c045005d 0x12c017403f807e 0x496092802e8097 0xba11dc14b0f55)) (q (w 0xf8c01742418f26 0x91e0a5832c8487 0xba124c9bf005d 0x1354017424b8efe) (w 0x94e3c7802e849f 0xba12eca01005d 0x28ec01742638e46 0x9ae531802e84cb))) (q (q (w 0xba138c765005d 0x1dec01742739272 0x9ee3f1802e84ef 0x60a13fc72b005d) (w 0x6cc01741838296 0xa0615a802e8367 0xba141ca35005d 0x101c01742898886)) (q (w 0x17602e802e8517 0xba146c9fb005d 0x26c01740e381c6 0x14e029802e8137) (w 0x242002c005005d 0x5f401740918296 0x5f6263802e8297 0xba14bc4a1005d))))) (q (q (q (q (w 0xaac017429f8ffe 0x296052802e8543 0xba0c9c193005d 0x89401740f781ee) (w 0xbe3c8802e844b 0x19b2152c6cf0005 0xaa115c6870456 0xd9404e42a9873e)) (q (w 0x136026806e813b 0xa2a100c20104a1 0x334146428b819e 0x4c404d82428557) (w 0x23c0a940218042 0xa3605b828c8137 0xa2e0c4828b029d 0x35a03fc07f072d))) (q (q (w 0xaa06bc287011e 0xa4c10242ad8476 0x2141504205849a 0x16dc06085d4849b) (w 0xa8609e86a68527 0x1f7c1af840b0e0d 0x2d61e480b4855f 0x1a1c4fe84db0229)) (q (w 0xa74537861f0cfe 0x1840e480a2822b 0x3740cf80370f72 0x27e413f8163009e) (w 0xbc0af8065002a 0x4040888253053e 0x6a408ac1150096 0x14a20e4c26b054e)))) (q (q (q (w 0x2c0bf86710726 0x188c35081fd08ba 0x19743e584df0cfe 0x72613581150392) (w 0x14120bec17d0501 0x6f41a28941032e 0x1c340e8806906e2 0xa5c2b981b301ba)) (q (w 0x12c035870f0166 0xb041d884c4832f 0x1940da821901ba 0x82c0a581610012) (w 0x8c00b82790496 0x1bbc188827102fa 0x9ac1f4837f032e 0x4540e4804b02fe))) (q (q (w 0x18410580a28013 0x1ee401b819f01ba 0x9fc4fc8015009e 0xa7c0b0815f005e) (w 0x24080804b0326 0xc441384009822a 0x5e00486cf016e 0x404022829f04fd)) (q (w 0x2405b8017009f 0x35414e81a68013 0x242a182890496 0x5c10e8214802f) (w 0x5e004804b0512 0x242a1829d016a 0x1ac12c816680c3 0xac2a186fc8147))))))) (q (q (w 0x2414e80610146 0x9fa00bc017054e 0x58414f89f907b2 0x5c00481010096) (w 0xc4408980888013 0x92a00bc3c9053a 0x1c3a010c2890042 0x842a28017049e)) (q (w 0x242a0804b0012 0x3cc0bb817c802f 0x372010c00904f6 0xe6405982970366) (w 0x664025806b0e1e 0xfa42a2817f0042 0x5e00b80090426 0x218336))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,307039356319764441765379637276),(1,1753174),(2,1049437680767713326),(3,8671010163818981802098),(4,131955288391726),(5,16711630971),(6,15436030049),(8,1080990362594361391),(9,1277980),(11,126457730252846),(16,129206509322286),(18,1058472921126355058),(19,22655962938329229080108146283099488694282756677664),(20,136901748482199),(21,8188248174),(22,302090618624732396830691950606),(23,127007217270830),(24,8855364999164914704442),(27,131953543487632),(29,614088988508725350115566018586),(30,1058472921126330575),(31,9731956782),(33,13892501614),(34,1171502),(36,64985444896910311376412704),(37,13892706350),(38,62266542547535346768027736),(39,127007485853742),(40,129207784095886),(41,1085494516138262574),(43,549505680831799343),(44,131957099815024),(45,8486511148949247336539),(46,1531950),(47,131951127035932),(51,8523377664983972364403),(54,12550291534),(55,102264246067216),(56,539789010548616072404778049552),(57,4169459600053045157905),(58,126455783800879),(59,4612222010011070980125),(60,123155504037921),(63,1080987063320698913),(67,102815746990194),(69,117655932395630),(72,1080943079433035808),(75,981902929555538035),(77,85220070940782),(78,7933032308978427805810),(79,10738671758),(80,73748681268522382959009821),(82,10402889774),(83,1117019159613259809),(84,113810192122001),(85,15772434478),(86,14429692049),(93,8892389116448660381810),(94,1116978479159509025),(95,131957167710254),(97,74961001712418480406143034),(98,8855419053356499083357),(99,1035951069262037025),(101,9187559539075588767862),(105,8855473096557060841584),(107,131957167767771),(108,62128917282833),(109,75264635327072511286501490),(111,4612231019409416093728),(112,102814673191026),(113,123705394077742),(114,14698094737),(115,11878727712),(117,129208119640178),(118,594278926303588081232192471065),(119,119854485848151),(120,1121523864993734771),(121,12081004712),(122,294663885563072229661584252942),(123,78620316254224),(124,102262501171310),(125,11342766126),(126,1121523314097201198),(128,15503515694),(129,3758489632),(130,4026925088),(131,68723436617760),(132,75264192533156596718682227),(133,9150548896305096556576),(134,15704932475),(135,12415631392),(136,127003660501038),(137,136354878144609),(139,15100756121),(140,12550373490),(142,8634058069495463477280),(143,113262180917326),(144,68727597850734),(145,963885227343355936),(146,11611234350),(147,69517404051422330317176849),(148,4612231014461949534233),(150,9150670557278253236270),(151,544998784213147727),(152,15771983918),(154,1040433778973876256),(155,136901748523174),(156,67078129041455),(157,67078330368087),(158,67078129016879),(160,1121525515335458930),(161,93468018745393),(162,131955220775023),(164,66524480274457),(167,123155772538913),(168,3947959048583220944910),(169,119854687215726),(170,119859250643054),(171,8855486620552029077654),(172,1040455773099507758),(173,16711467161),(174,96768432914478),(175,96768164479022),(178,14698381499),(179,13960339606),(182,460557220555862572928426524719),(183,1080977168454828079),(184,1080993117883711599),(185,8523382168583398432918),(186,129208053096635),(188,67078330409070),(189,1117010363520278638),(191,1794255),(192,132506654482478),(193,131953543487535),(194,8855473100950812360814),(195,1053944577050763280),(196,123155772473377),(197,117655932354663),(198,64878568759355),(200,12148170866),(201,136904701059118),(202,12550824050),(204,1017933376915939442),(206,8855491099954145361978),(208,1035941174194331672),(209,132506855604330),(210,508950193299922958),(212,136901680873582),(213,563012079788089376),(214,1269821),(215,1040400240983105568),(216,563016477834477593),(219,119861129666670),(220,74961665939354409704570912),(225,101713214660640),(226,9150666050926826905658),(229,539804121272784000783433039904),(230,1040445321497026649),(233,14698151982),(234,549505682576695343),(236,9150620974244126236731),(238,62129789771824),(239,6862891423489994793018),(240,1080966175620202557),(241,7600707119599589908512),(242,8855364976076176875535),(243,531487983250399279),(244,562982392235941920),(245,1058472920723611762),(246,8855274891989404303407),(247,69823804979456082401607795),(248,7600567508011141423136),(252,1117010369224532078),(255,4612231017210728374301),(256,8486488680436113522802),(257,136905640812658),(258,1121523315238363278),(259,74961887246224700763660380),(260,132506587021408),(263,4665464287288788970168875716714555),(264,129207314858099),(267,10268844174),(269,1035951073422942319),(271,8855364939788736389152),(272,129208120270962),(273,129208119574574),(274,1121498573138976814),(275,1080987069696565344),(276,1080977172749738042),(277,74961665939322519102947387),(278,1121525515335360626),(279,65894057772544545421639712),(281,9150593980686123450457),(282,62266542547529298380390458),(283,131956831281199),(284,842266600082219162),(285,131957099716655),(286,127008023109782),(288,963884683359748142),(289,15771942958),(290,1035941176476033082),(291,1035930178943868975),(292,11812519982),(294,120407060521006),(296,1035946125889749142),(297,127005002678318),(298,136353804116083),(299,15772115122),(301,4169459605551006162992),(302,123705125642286),(303,15705333875),(304,129208119681138),(305,127558852821038),(306,127008022921262),(307,134705409581170),(308,124808731189362),(310,98967926169768),(313,14429667374),(314,15100747918),(315,10335993902),(318,134705409843314),(321,127005942497326),(325,1085490665967960097),(326,10536468513),(327,43433863757841),(329,83572548403233),(330,5534572694256713203738),(331,10537320494),(333,120410819158130),(334,1695867),(335,91269868142638),(336,9150638969951005622319),(338,704545),(340,67707889516584074595909665),(341,15100780590),(342,1080992561617616943),(343,74962034820158598473850969),(344,495439944778039310),(348,1067469673812541582),(354,15705260155),(359,14698602610),(362,508960090381090833),(372,123709487784078),(374,14630740083),(383,102264782938136),(384,1117012562409168989),(385,136903292002418),(393,1121520566459342962),(394,544997684231659537),(400,927827290380279867),(403,120407060586646),(405,130304812941468),(414,102265722683507),(427,1080987069696835665),(428,67078129066031),(429,594281947880123246812879773710),(437,102816686588018),(458,436899196600541213),(462,15704481907),(464,1085496717980950733),(465,14429937778),(466,1286289),(468,1117015862554853409),(471,562976344854757405),(473,127008761258150),(474,8080583716078418067488),(477,126458199466099),(478,508960090113040416),(480,3947959048583220944913),(481,85772108693537),(484,136354877857907),(485,1035941171979771982),(486,53332488618016),(487,53332220182560),(488,9150422809263519162400),(489,1117005965272440910),(491,1008919573678522415),(494,12483256435),(495,8486430117692468551751),(496,131957100494959),(498,1053955570690605103),(499,14362304627),(500,15705358563),(502,986405978688839795),(503,126457662529583),(506,837755302798901281),(513,8486484176836486152307),(516,1008908579367706720),(528,1286297),(532,508967234186854414),(535,1080947483117223969),(537,436899197539844125),(539,123157785567328),(542,12617998450),(546,131955220668463),(553,927843783054589984),(555,102815746965618),(583,563003285842821152),(584,1085496716839960746),(587,981863890114289680),(593,14362271859),(597,7600896313666168029216),(598,8043708243427744768027),(600,1017933376915988594),(605,74961665660079549385949243),(608,1008908581581832225),(609,14631256187),(612,9150566931048664883227),(626,8855491099958440591418),(628,837748698749599760),(629,9187518997882849403052),(630,4612231007314721300512),(639,1053962167894270027),(646,8855446063958139985952),(654,72544183262030423676387342),(657,594281948617997513364647714864),(663,15101288593),(679,32988570443808),(682,1008919576698273825),(683,1053962166686457949),(689,563016481593065532),(691,129208053055695),(695,539798076791232858629538791456),(696,15704998011),(698,1053955574985613390),(699,9150639005135377129515),(700,1008859097048940576),(702,1117019165250478158),(703,74962034874220488720056367),(704,128655343722619),(707,1008919575892967457),(712,981870490875019297),(737,1053968769125146726),(763,481928594797748241),(764,64878904459323),(765,981897974974750798),(816,436899746691678225),(820,123155839647777),(844,1117021365884346474),(860,1053962173397459034),(862,131956832059503),(871,1761313),(875,62129386938385),(881,15101255825),(886,563012083009683516),(891,1080949679992578107),(893,128657491705979),(894,136354878636151),(895,1117010369157455950),(897,62126433886240),(898,15100780694),(903,14429667470),(905,68723436552224),(911,1117024664419229808),(915,1117019163908300858),(916,10738679961),(918,32989308649504),(921,70730425570698809547391072),(924,1053965471932342368),(925,123154899664974),(929,1117024656970113136),(931,963853891463290969),(932,136353804157047),(933,1035947775424913498),(935,1117015867252465760),(936,13892845725),(937,13893066912),(939,53332421574685),(941,126458199507063),(943,1117010367815278650),(944,12483526717),(947,1117019165250486383),(953,1117012568717582426),(954,1117010365802012700),(961,1117024663345487984),(965,102816485294234),(975,1080992565912625264),(979,37783396511004687499485216),(982,4612194978517702271008),(984,1053965465556877359),(985,123159933321309),(986,129206173802669),(990,120409074057386),(996,995399433578709153),(997,1080990362393010288),(999,102816753819802),(1000,1116971880411979792),(1004,562982392168710161),(1006,8265127745504016564378),(1008,563003283695067153),(1010,128656685891695),(1013,15772434587),(1014,15772434575),(1016,15772123323),(1020,119861331804371),(1025,68725987016733),(1029,131951059410991),(1031,14765744330),(1033,563003285104230429),(1038,1040449725315760270),(1043,5313220801711062056992),(1047,977343248056573984),(1063,563003285641101341),(1065,1053968771004162154),(1070,8855446079355061403737),(1078,896281202939060246),(1080,644071377401937999),(1081,896276804355612686),(1083,563012083009576977),(1084,4058720588815363350542),(1087,15100756113),(1090,119311374598343),(1094,72543592795042589885022240),(1096,1080990368768385136),(1098,436897547668422673),(1102,121502545084448),(1103,1035945572509343772),(1105,120409141239986),(1112,563012083009585199),(1114,4612122917624323768337),(1120,15772287183),(1124,15772385499),(1126,132506655146153),(1127,563003285842886688),(1138,1085496716839960731),(1142,13892796566),(1160,10537353369),(1163,32438814482449),(1166,1761440),(1167,15839617250),(1173,563012079787966481),(1174,9150512881256066572303),(1185,131957301944492),(1187,1040455773166624934),(1189,436899197137412125),(1193,126457662636143),(1207,1040455773099507878),(1212,1117010364996706320),(1227,8634040080387332194393),(1229,508963937866612783),(1242,1117015867252736089),(1243,1035951073422860384),(1248,1310873),(1262,62126165450784),(1263,436899747497443360),(1279,120960977207453),(1282,9150639029324163661929),(1285,8634098664021563957402),(1288,1080966173405634672),(1289,1116994970424639603),(1297,9150566931049000927325),(1304,1117019166458437728),(1311,136904432885932),(1314,549472143847800858),(1315,128658296397871),(1321,128655343706227),(1324,14430101658),(1326,128656685785135),(1335,16644964449),(1336,10335994001),(1341,927843786075037774),(1343,9150422796068909867040),(1344,136351925100664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xecc124849b0481 0x8412f8263128e 0x8600b81010012 0x40402580e702bd) (w 0x5c01080530382 0x13c00b40098012 0x91a004c009016e 0xa74008401780d6)) (q (w 0x76439640118012 0x5ac03588ed0102 0x4438f87270dfa 0x8dc05340218012) (w 0x860048021053a 0x23b2025c08107e9 0x1ac14288c111ca 0x34104404f8dfa))) (q (q (w 0x13c021847f0d3e 0x10a027c0210012 0x13e004804f148e 0xb9c16c809d01b9) (w 0x59c04085450166 0x1bf403588ed008e 0x86010804f0792 0x48a027c1ed0011)) (q (w 0xa144608047103a 0x1ac11e40618042 0x27a04ec0210113 0x171a051c0c90e76) (w 0x1a240fe80a30292 0x2740dc80610456 0x12ea030c2a302fe 0xbf44ef82330842)))) (q (q (q (w 0x18433c86870602 0x5fc04e80030372 0x2ea030c02107fe 0x151c030802103d6) (w 0x1ac0bf806680c3 0x276156800880cf 0x21b2051c1cd0239 0x11c0b382bf00c6)) (q (w 0x2409e80a280c7 0x5fc010829d00c2 0x29e3d8802a8147 0x2405380a30541) (w 0x15fa051c29d00c2 0xffc00482330842 0x1dcc46784dd0042 0xc3a7817f0e92))) (q (q (w 0x8403080a30112 0x28e0ea862680c3 0x29e2e7804704e9 0x28c1ac86af0362) (w 0xa74004803d0006 0x1842a2802100c2 0xf414e809c807b 0x230201ec0610a8a)) (q (w 0x1ad40d586ad05c6 0xf431580610012 0x2401e829d0542 0x13740448002807b) (w 0x42a04ec03d0042 0x1514356816b0112 0x18401e809d0c56 0x53a01ec0210012))))) (q (q (q (q (w 0x2a2030c3a5013e 0x2dc0c4814f00ca 0x29a044c0b70ea2 0xa7400480b906b2) (w 0x9400986cf04aa 0x22405b875102fe 0x2242a28021007a 0x4ec1524021807a)) (q (w 0x84004823b053a 0x27c2e94021807a 0x17c405e80b90082 0xf405b87510042) (w 0x8601e80890a8a 0xc4c3f682b9123d 0x2c027403d850a 0x1d8438140418042))) (q (q (w 0x4400b83ba809f 0xd8c15c40178012 0x9a400f8455068a 0x23b41428047007a) (w 0x242b3806b00ea 0x67200bc021002e 0x1c3c30e81ad0726 0x138c023817f0006)) (q (w 0x5c311861f0c5a 0x6b414a403d8022 0x1ac387807580f6 0x8401e80470016) (w 0x7f402d86ec813b 0x214c3ad874b09c6 0x5fc04e80031122 0x460088017007a)))) (q (q (q (w 0x277c405821710b9 0x19d435783930e26 0x11c0bf881d06b2 0x14340058041050a) (w 0x5e00880210012 0x5c27080670005 0x44010822d0022 0x2c00482ad002f)) (q (w 0xe94272403d8042 0x189430e816d0726 0x1060bf80090c5a 0x209a02dc1ad0e59) (w 0x1d1c3ab85f3074a 0x19ec02d88ed00ca 0x104004816b02fe 0x240b580410e26))) (q (q (w 0x252c198884e8083 0x1c4c40583a50bda 0x10431386750d5e 0x1434001817f0012) (w 0x440238205007a 0x15040108009002e 0x2601085430042 0x8400485430111)) (q (w 0x46080833c8013 0x1a8403581c30211 0xf2c26f8623105e 0x89400481570352) (w 0x1ac008806b14de 0x31406c80f68023 0x1af40b884730446 0x512008c0090022)))))) (q (q (q (q (q (w 0x6a411486bd035e 0x24008800309c2 0x23c13b401194de 0x2400bc40300d6) (w 0x140c1a2402180d6 0x404132826303de 0x97c537806b0042 0x441f0808b0022)) (q (w 0x46537800b0012 0x1ac19e8101002d 0x2406940178012 0x90c12f40118022) (w 0x5c008810102b2 0x5c04540118012 0x2400882270812 0x266a010c3590023))) (q (q (w 0xc44ee83bd09e6 0x84509851314f6 0x86004801102d6 0x84018c4d914fd) (w 0xd5c44e40218022 0x23c38780391192 0xa442908000807b 0x122c12d80950632)) (q (w 0x3742a783cf079a 0x2bc1bd803906ae 0x148c20e80f103ba 0x1ac047870f007a) (w 0x44004816b088a 0x2425540018042 0xb5415885fa8043 0x20411f870f0066)))) (q (q (q (w 0x2b404b835709d2 0x1ac0b58001009e 0x60048011088a 0x5bc529821105d9) (w 0xc27080090022 0x7a435740018002 0x23c38780391016 0x1ec14a403d8c4e)) (q (w 0xe4056870f0dee 0xac2020c06b1016 0x1944222835703ca 0x2b437b854e808f) (w 0x25c11f8041008e 0x189c008806b007a 0xf60008a110012 0x284400484450115))) (q (q (w 0x60008011007a 0x5ac30f81e90d11 0x44000850c807b 0x4603582968003) (w 0x32a020c0450221 0x15bc31640478012 0x1c4a02dc0090c32 0x9cc00f80a50286)) (q (w 0x1d4139401f808a 0x24100805b00d6 0x4537800b00d6 0x29ba02dc06b0082) (w 0x9342d64047808e 0xb2c409892b113e 0x138c3ad86230c9a 0x16c0018009008e))))) (q (q (q (q (w 0x1d2c3d6864c80cf 0x19c02384e30eb6 0x19e02d80030012 0x1e0808009000d) (w 0x1406d888501f9 0x644134826704da 0x94c0928a3f0506 0x1044b780450492)) (q (w 0x16c53780670202 0x5ba002c0010012 0x1ac100405b8012 0x114a03ac00900cf) (w 0x49c338407b8012 0x11c03d803501ea 0x13c056835709d2 0x1114000816b00ea))) (q (q (w 0x188a023c009000a 0x16c271875b0e26 0xc537800b02d6 0x1862023c005008e) (w 0x223203dc00903e2 0x13a401a851d0e26 0x3ac03d804f015a 0x140b5806b059e)) (q (w 0x13e00080470012 0x15ba03dc07b0009 0x1892040c62d0282 0xb2c31680811162) (w 0x2260d587468103 0x1ec0408065077a 0x14023804f0a8e 0x33c27440958002)))) (q (q (q (w 0xac401980350166 0xb2c0b583330112 0x1ec005805b0102 0x11c02780030a8e) (w 0x40028009088a 0x1603d83bd012a 0x17b2023c79f0055 0xa5c13e83930142)) (q (w 0x80412886750156 0x61435781fd00d6 0x1ac020404f8d7a 0x24027800700b7) (w 0x2c00286270002 0xe542f6400794de 0x1abc2478357015a 0x1ac100867504de))) (q (q (w 0x431381850ca2 0x241f08a6f0016 0x13e00280070d46 0x13ac33a8a0b0505) (w 0xbc14f8125119e 0x1abc4b7804504a6 0x1040c9806b10ba 0x29bc003804f0202)) (q (w 0x542003c0050012 0x17b4056880b03ca 0x19d4351826f072a 0x189c03582cf01d6) (w 0x1d2027c0090ca2 0x202c389407b8002 0x20600380050c4e 0x2b42f6807d0529))))))) (q (q (q (q (q (q (w 0x1ac00586750102 0x189c53786af03fa 0x29c203dc07b000a 0x1ec0c2407d811e) (w 0x240038445000a 0xb203dca6f0016 0x1114328835703ca 0xc537800b0012)) (q (w 0x14003807b009e 0xb603e800b8002 0x146110803900a1 0x1a8c137839500bd) (w 0x2c016867500a2 0x2432886270002 0x1aba005c07b000a 0x19442e85ed1006))) (q (q (w 0x403d804f0016 0x3b41d28007000a 0xc00580650b9e 0x14003807b009e) (w 0x19fa000c0010012 0x2411384370316 0x7c34140058002 0xf4000861f000a)) (q (w 0x15e2002c0010d06 0x187c080824902c6 0x1a0c01e80050002 0x17e40e240018002) (w 0x161e480090d7a 0x186431183150b3d 0x2003c0090c56 0x38a002c0050a86)))) (q (q (q (w 0x107c11a400b811e 0x2c004862b0c4a 0x1b5a00fc001017e 0x145c0c38575140a) (w 0x1af400f80090056 0x1bf405f800b0012 0x2e000800500ea 0x1af400585c30055)) (q (w 0x1d437e80bf0012 0x2fc023400b800a 0x1af403a86fd0016 0x42a180050012) (w 0x2435e81548017 0x75a016c00b003f 0x3ec0ae81bb006e 0x4c4055826905d2))) (q (q (w 0x2412880450486 0x1c201bc06b04ba 0x1a6413980a51256 0x1ac12e82ab006e) (w 0x15f437e871f0e4e 0x140008009005a 0x1600085430016 0x87a003c0070c4d)) (q (w 0x1429780070012 0xe9c4ff400b8002 0xd4214402d819a 0x1c0c0ed81fb0b36) (w 0x1400486bd0056 0x14bc01680070016 0x78404840078002 0x4297802d000e))))) (q (q (q (q (w 0x2435e81a9000a 0x33448e4007803e 0x1c37e80010017 0x7c0ec8702803f) (w 0x1c002871f0e4e 0xa7a002c0010a86 0x40718007807e 0x4d200fc0050202)) (q (w 0xde00080050556 0x90c1f080590055 0x140048101006e 0x27a01bc00902de) (w 0x34400cc1170032 0x88406b8024807b 0x167a01fc0050002 0x11e004861900e6))) (q (q (w 0xdc1ee803f0ae1 0x25e44958748806f 0x7c020806b0ebe 0x1e0a00fc005006e) (w 0xdc002801f00b6 0x9bc3718046803f 0xb3c30e80250c4a 0x14cc00486190ebe)) (q (w 0x7c018803e808f 0x6ac3a4403f806e 0x7c01880470dc6 0x13e0008005006e) (w 0x1462f589170b5d 0x1c0c0fd83c10b35 0x2c0b5802100a2 0x544353400b8002)))) (q (q (q (w 0x1bfc4bc84dd006a 0xfc027800b0006 0x240b58031008e 0x7c01b80050002) (w 0x202c0f2835a8017 0x1e0c16786e3004a 0x2400f800b0e86 0xdc29980050002)) (q (w 0x182000c0010a86 0x4002c0b70072 0xd5c438809e8017 0x242c38079018e) (w 0x2c00082a5016e 0x12c0c68590803f 0xe443f83a5013e 0x1bf400486bd0a5e))) (q (q (w 0x7c00080b70d9e 0x47c1ef81a48043 0x27c019802b00de 0x1b3c37e82a50012) (w 0xb40aa4031816e 0x2435e80310786 0x8400086cf0dfa 0x27040a7401f803e)) (q (w 0x38c08080068043 0xc627080f8800f 0x111429782a5004a 0x400f800b000e) (w 0xf400540338012 0x1324511803a806f 0xac26e86ff0e92 0x1bec01b83f50b22)))))) (q (q (q (q (q (w 0x14bc00384450066 0x1b3c00483a50016 0x1e000801f054a 0x244426e80850551) (w 0x62403c83a908e6 0x415280090b0e 0x194020400b800e 0x62019c2ab0786)) (q (w 0x66000800b016e 0x2422280310549 0x400f800b0066 0xb40124031800e) (w 0xb62c0802a804b 0x13744bc80c10ba5 0xf0c1498025005a 0xcc22280190062))) (q (q (w 0x2400f80070016 0x1e00082a50d9e 0x17b404f80b90b9d 0x2e05b83a50072) (w 0x1c00589c1085d 0x1e2003c001016e 0x150c00281890842 0x1514000c001000e)) (q (w 0x26dc1078952800b 0xc9c07c82450ece 0x1e03283c90012 0x3e2005c065052d) (w 0x2c3d982070792 0x171a003c009000e 0x187c34386890362 0x254c0d881a08017)))) (q (q (q (w 0xac00482450ece 0x1e00383dd0792 0xfbc1e483dd0271 0x2442003c0070012) (w 0x240ef80c3010a 0x7e08082428033 0x7c12f801702b1 0x18aa003c0070012)) (q (w 0x7fc32b401783be 0xf7400481790902 0x5e00383a5002e 0x1ad200fc06b00f9) (w 0x26d40058017109e 0x3941d28013003e 0x13642fc80188017 0x78c30c401787a2))) (q (q (w 0x2400b80198902 0x1a2200bc0070016 0x7e30f85a90fb2 0x2e003800b002e) (w 0x1dc35a401782a6 0x136431586790be2 0x29140a68104804b 0x120430c84ad0642)) (q (w 0x1c0048025002e 0x961d2800b05da 0x25a016c03510f1 0x24b403582cd10e6) (w 0x136412a83d30fa2 0x2c0038009002e 0x1c0048019004a 0x1c012801f004a))))) (q (q (q (q (w 0x2003c0010a8a 0x1514005c28d0516 0x1e200bc0070002 0xe9404780051222) (w 0x1c21086688033 0x79c2aa401f800a 0x1b3c12a80090982 0x1400f8017000e)) (q (w 0x10da002c0010a82 0x1d9a003ca81001a 0x36004802b0436 0x19c37e4007800e) (w 0x1e0028009000e 0x136c35087a70ce1 0x16d43f086b4802f 0x441d28727002e))) (q (q (w 0x1c261800d0dfa 0x5c2648294803f 0x1ac518801f03b2 0x130c00687270dfa) (w 0x1e0008545000e 0xbc01583b50e71 0x240968571008a 0x21448889b50002)) (q (w 0x360028007059e 0xa1c01583b507ad 0x21448889b50012 0xf940068005059e) (w 0x132006c00d0012 0xbfc5408129074a 0x26d4006852d086e 0xc00480851222)))) (q (q (q (w 0x74a006c005059e 0x604020806501ba 0xa1c3ee40178002 0x7e11083a10fd6) (w 0x40038005001a 0x3400b800907ca 0x7c2b84025800e 0x1c002800d004a)) (q (w 0xabc467400d8002 0x1ae439c87e500ca 0x240aa812d0082 0x340008007000a) (w 0x119c0cc80f2804b 0x23343f6891f0e1e 0x14000822104c2 0xc60068154805f))) (q (q (w 0x94018802f14b9 0x360038009001a 0x1c0c088950b69 0x9c2bb40258002) (w 0x941d285b5051e 0x1d3c0428911136a 0x13740fe80090dfe 0xb3c3a4875f0006)) (q (w 0x40038005001a 0x3944da884e804b 0x7c2bb828f12f2 0x137401280170eea) (w 0xc3a786ff0e92 0x1c0028009059e 0x1d7a00bc00d0002 0x440e08749020e)))))))) (q (q (q (q (q (q (w 0x4003800500a6 0x1ac0754011801a 0x1d3c3f0875e803f 0x72a012c74912f2) (w 0x186432a865703fa 0x22d42cf40278012 0x16da018c61d0c5a 0x125a019c6a90bee)) (q (w 0x16d201ac5570bee 0x7f401a80df0fc2 0xc601380310066 0x19242d485f70d01) (w 0x9400f80310c3e 0x1400483a50022 0x1600b800d000e 0x4631580df0c59))) (q (q (w 0x17cc33d84ff0729 0x19e4264803a803f 0x9c008801f01be 0x1d843d9802f0e66) (w 0x240068017000a 0x160008545000e 0x3940a740078032 0x151400280070312)) (q (w 0x15c2c340078002 0xa9400483a50752 0x1400580070986 0x151400280b70042) (w 0x600085410002 0x63c000400582ea 0x260958000800f 0x2005c1330001)))) (q (q (q (w 0x234000400d8126 0x5e04180008023 0x200cc1f30001 0x654000401f83ea) (w 0x963e780008043 0x2013c2390001 0xfb4000402f86d6 0xce21e80008063)) (q (w 0x201ac4570001 0x1fc4000403784ae 0xf603680008077 0x201fc1370001) (w 0x38400040298052 0x11645180008083 0x2023c05d0001 0xe8c000404b8962))) (q (q (w 0x13e3c58000809b 0x2028c7bd0001 0x1d4c000405382ca 0x166043800080af) (w 0x432000c1190001 0xaa02dc39d0042 0x2c22a405d858a 0xf94023405f850e)) (q (w 0x640a3894280c3 0x2324006800b00be 0x73c07f803e8033 0x3fc00480f2807f) (w 0x6ec0df801f004a 0x1a420883468013 0x17a012c37101e2 0x1704034817308ca))))) (q (q (q (q (w 0x17e32a8103038e 0x7e1c78023003d 0x26a033c0ef0549 0x641ce406989c2) (w 0x56a036c02b05da 0x9c06e4025804a 0x247401c801b004a 0x1384001803f0e1e)) (q (w 0xb2c024400380da 0xf2c1dd87cb0cfe 0x4403684df0006 0x296425180428007) (w 0xda001c0110006 0x8ec00888ed0052 0xe0238003088a 0x2dc05886cf0061))) (q (q (w 0xa92012c00300ce 0xc012802780d2 0x151c023800300fe 0x1a22012c5410007) (w 0x1f22018c6870242 0x14c14388c90f6a 0x1ac0578009000e 0x6f2002c211000a)) (q (w 0xec20981f7021e 0x1ac38780970fda 0x5ec003c5410226 0x1417680030a82) (w 0x2600185410062 0xac1e986610fa1 0x158c3444031873a 0xe442a080310d0e)))) (q (q (q (w 0x74029880f03ee 0x22c035870f00fa 0xc60048003073a 0xac1e9802d0fa1) (w 0x4bc336402d873a 0x8fc01686490d0e 0x9403580970072 0x2401880470e1e)) (q (w 0x10e12a805c805b 0x10a024c39d02f5 0x24018802d004a 0x230414284908013) (w 0x7e2012c0030016 0x24001806b0a82 0x26008800911da 0x168c0b4805f000d))) (q (q (w 0x1504023870f0072 0x1411740078022 0x1c32285410caa 0xc1f78a5d0c92) (w 0x1602380090902 0x5c32384330bbd 0x19141a88005001a 0x19242a08655000e)) (q (w 0x120400183ef14ba 0x94002c0470012 0x1aa427681a2800f 0x1ec40bf86630ce6) (w 0x11ec0018a59000e 0x4400280470012 0x1ca401c80788007 0x1600180b70162)))))) (q (q (q (q (w 0x5c01384810aa9 0x160018047000a 0xc00280b700ad 0xc2a280188007) (w 0x13c1958454800b 0x1c3c005803b003a 0x6dc2a28444800f 0x140038003008e)) (q (w 0x151412a816e800b 0x1ac01b83e70052 0xc02380050e0a 0x15c1ec88c0800b) (w 0xa002c003000a 0x5a41d740078a86 0x13643e886b50be2 0x1c1401c85430056))) (q (q (w 0x29741ce806b0e1e 0x19ac43b85a48013 0x138432286650cc6 0x150452e839d0056) (w 0xe7443f817b008e 0xc002800914ba 0x1c0244009808e 0x2e002800914b2)) (q (w 0x1a9c171899700c5 0x2c23d823b0cc6 0x2452c800704aa 0x1e0018047000a) (w 0x1c06880570011 0xe7403040038006 0xc15284e1000a 0x4400180b700ae)))) (q (q (q (w 0xc01080368007 0x60c0078054800b 0x834118829901d2 0xa6c04c80dd076e) (w 0x5400f880f0162 0x11409f80230036 0x84023800d00a2 0xc02640078006)) (q (w 0xc0c3fc85048013 0xbc079840f0406 0x151c0258a3f007e 0xdc01a83e9027e) (w 0x2402580330022 0x1e00380030042 0x4c01588030e9d 0x4023803d0902))) (q (q (w 0x6004800300b6 0x2e14789790055 0x402c83a50236 0x16c0048541136a) (w 0x11c01e8481000a 0x2a000c003000e 0x120401a811b10fe 0x16c0238003007a)) (w 0x1400485430022 0x4402040018002 0x800300ca 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h32 h67 h69 h79 h91 h95 h96 h126 h128 h136
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u32 Z1513 32),Z2595,Z4023⟩,⟨(R u79 (R u69 Z646 69) 79),Z1892,(R u63 Z2826 63),Z4136⟩,⟨(R u91 Z961 91),Z2086,(R u128 Z3115 128),(R u91 Z961 91)⟩,⟨Z1218,(R Z2300 u173 173),Z3794,Z1218⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R (R (R u32 Z1632 32) u64 64) u160 160),Z2656,Z4058⟩,⟨Z721,Z1955,Z2912,(R Z4157 u126 126)⟩,⟨(R Z1048 u5 5),(R u98 Z2151 98),Z3197,(R Z1048 u5 5)⟩,⟨(R u82 Z1316 82),Z2354,Z3904,(R u82 Z1316 82)⟩⟩,⟨⟨(R u79 Z335 79),Z1751,(R Z2722 u181 181),Z4099⟩,⟨(R u32 Z794 32),(R (R Z2010 u111 111) u119 119),(R (R Z2964 u123 123) u125 125),(R u32 Z794 32)⟩,⟨(R u82 Z1109 82),Z2211,(R u128 (R u127 Z3295 127) 128),(R u82 Z1109 82)⟩,⟨Z1394,(R u63 Z2396 63),Z3928,Z1394⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 Z1828 98),Z2767,Z4118⟩,⟨(R u18 (R u1 Z836 1) 18),Z2044,(R u63 Z3030 63),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2250,Z3635,(R (R Z1181 u95 95) u119 119)⟩,⟨(R Z1471 u157 157),Z2511,Z3950,(R Z1471 u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1534,(R Z2615 u179 179),Z4027⟩,⟨(R u69 Z653 69),Z1905,(R (R Z2881 u64 64) u184 184),(R Z4140 u126 126)⟩,⟨(R u18 Z985 18),Z2096,(R u63 Z3126 63),(R u18 Z985 18)⟩,⟨(R Z1234 u96 96),(R (R Z2323 u111 111) u125 125),Z3820,(R Z1234 u96 96)⟩⟩,⟨⟨(R u69 Z276 69),(R u34 (R u1 Z1669 1) 34),Z2671,Z4062⟩,⟨(R u79 Z755 79),Z1964,(R Z2933 u185 185),(R Z4161 u126 126)⟩,⟨(R u69 Z1057 69),(R u98 Z2160 98),(R (R Z3201 u64 64) u190 190),(R u69 Z1057 69)⟩,⟨(R u82 Z1329 82),Z2362,Z3909,(R u82 Z1329 82)⟩⟩,⟨⟨(R u69 Z342 69),Z1778,Z2733,Z4105⟩,⟨(R u79 Z804 79),Z2016,Z2977,(R u79 Z804 79)⟩,⟨(R u82 Z1121 82),(R (R Z2222 u111 111) u123 123),Z3317,(R u82 Z1121 82)⟩,⟨(R u91 Z1423 91),(R (R Z2456 u64 64) u176 176),Z3933,(R u91 Z1423 91)⟩⟩,⟨⟨(R u91 Z548 91),(R u98 Z1839 98),Z2789,Z4122⟩,⟨(R u82 Z907 82),Z2051,Z3073,(R u82 Z907 82)⟩,⟨(R u32 Z1190 32),Z2255,Z3647,(R u32 Z1190 32)⟩,⟨Z1481,(R (R Z2537 u81 81) u97 97),Z3955,Z1481⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u63 (R u32 Z1562 32) 63),Z2630,Z4031⟩,⟨(R u79 Z660 79),(R u34 Z1922 34),(R u128 Z2899 128),Z4147⟩,⟨(R u82 Z1007 82),(R (R Z2115 u73 73) u97 97),(R u63 Z3136 63),(R u82 Z1007 82)⟩,⟨(R u91 Z1265 91),Z2329,Z3855,(R u91 Z1265 91)⟩⟩,⟨⟨Z287,(R u98 Z1735 98),Z2681,Z4081⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R Z1983 u167 167),Z2946,Z4165⟩,⟨(R u69 Z1065 69),Z2173,(R u63 Z3240 63),(R u69 Z1065 69)⟩,⟨(R u91 Z1370 91),(R Z2376 u126 126),Z3914,(R u91 Z1370 91)⟩⟩,⟨⟨Z400,(R (R Z1795 u67 67) u97 97),(R (R Z2748 u119 119) u125 125),Z4110⟩,⟨(R u79 Z810 79),Z2025,Z2995,(R u79 Z810 79)⟩,⟨(R Z1153 u151 151),Z2229,Z3488,(R Z1153 u151 151)⟩,⟨(R u91 Z1430 91),(R u128 Z2473 128),Z3937,(R u91 Z1430 91)⟩⟩,⟨⟨Z599,(R Z1875 u5 5),(R u63 Z2811 63),Z4127⟩,⟨(R u82 Z914 82),Z2057,Z3080,(R u82 Z914 82)⟩,⟨(R u32 Z1197 32),Z2259,Z3697,(R u32 Z1197 32)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3959,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R (R (R u32 Z1628 32) u64 64) u160 160),(R (R Z2645 u119 119) u123 123),Z4053⟩,⟨Z713,(R u98 Z1942 98),(R u128 Z2903 128),Z4153⟩,⟨(R u82 Z1012 82),(R u34 Z2128 34),(R u63 Z3140 63),(R u82 Z1012 82)⟩,⟨Z1288,Z2339,Z3895,Z1288⟩⟩,⟨⟨(R u79 (R u69 Z328 69) 79),(R u98 Z1740 98),Z2699,Z4091⟩,⟨(R u32 Z789 32),(R (R Z2005 u111 111) u119 119),(R (R Z2959 u123 123) u125 125),(R u32 Z789 32)⟩,⟨(R u18 Z1081 18),(R Z2193 u171 171),(R u63 Z3244 63),(R u18 Z1081 18)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),(R u63 Z2385 63),Z3918,(R (R (R u91 Z1389 91) u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1811 34),(R (R Z2752 u119 119) u125 125),Z4114⟩,⟨Z818,Z2040,(R u63 Z3019 63),Z818⟩,⟨(R Z1176 u95 95),Z2236,Z3525,(R Z1176 u95 95)⟩,⟨Z1447,(R u128 Z2481 128),Z3943,Z1447⟩⟩,⟨⟨Z615,(R u69 Z1882 69),(R u63 Z2820 63),Z4131⟩,⟨(R Z941 u27 27),Z2065,(R (R Z3094 u64 64) u188 188),(R Z941 u27 27)⟩,⟨Z1211,Z2274,Z3765,Z1211⟩,⟨(R u32 Z1501 32),(R u98 (R u82 Z2583 82) 98),Z4011,(R u32 Z1501 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u32 Z1515 32),Z2596,Z4024⟩,⟨(R u79 Z647 79),(R u69 Z1893 69),Z2829,Z4137⟩,⟨(R (R Z966 u67 67) u81 81),Z2089,Z3117,(R (R Z966 u67 67) u81 81)⟩,⟨(R Z1230 u96 96),(R Z2302 u173 173),Z3800,(R Z1230 u96 96)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u34 (R u1 Z1663 1) 34),Z2664,Z4059⟩,⟨Z722,Z1958,Z2914,Z4158⟩,⟨Z1051,(R u98 Z2152 98),(R (R Z3198 u64 64) u190 190),Z1051⟩,⟨(R u82 Z1319 82),Z2356,Z3906,(R u82 Z1319 82)⟩⟩,⟨⟨Z336,Z1763,(R Z2724 u181 181),(R Z4101 u126 126)⟩,⟨Z795,Z2011,Z2965,Z795⟩,⟨(R u82 Z1113 82),(R (R Z2217 u111 111) u123 123),(R u128 (R u127 Z3296 127) 128),(R u82 Z1113 82)⟩,⟨(R u32 Z1407 32),(R u63 Z2399 63),Z3929,(R u32 Z1407 32)⟩⟩,⟨⟨Z512,(R u98 Z1829 98),Z2776,Z4119⟩,⟨(R u18 (R u1 Z840 1) 18),Z2045,(R u63 Z3035 63),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1182,Z2252,Z3637,Z1182⟩,⟨(R Z1473 u157 157),Z2512,Z3951,(R Z1473 u157 157)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1548 u96 96) u126 126),(R Z2616 u179 179),Z4028⟩,⟨Z654,(R u34 Z1906 34),(R (R Z2883 u64 64) u184 184),Z4142⟩,⟨(R u82 Z997 82),Z2102,(R u63 Z3127 63),(R u82 Z997 82)⟩,⟨Z1235,(R (R Z2325 u111 111) u125 125),Z3823,Z1235⟩⟩,⟨⟨(R u69 Z277 69),(R u34 Z1714 34),Z2678,Z4063⟩,⟨(R u79 Z761 79),(R Z1979 u167 167),(R Z2934 u185 185),Z4162⟩,⟨Z1058,(R u98 Z2163 98),(R u63 Z3237 63),Z1058⟩,⟨(R u82 Z1331 82),Z2364,Z3911,(R u82 Z1331 82)⟩⟩,⟨⟨(R u79 Z346 79),Z1780,Z2736,Z4107⟩,⟨(R u79 Z805 79),Z2019,Z2978,(R u79 Z805 79)⟩,⟨Z1129,Z2223,Z3325,Z1129⟩,⟨(R u91 Z1424 91),(R (R Z2458 u64 64) u176 176),Z3934,(R u91 Z1424 91)⟩⟩,⟨⟨(R u91 (R u79 Z557 79) 91),(R u98 Z1841 98),(R Z2804 u126 126),(R Z4123 u126 126)⟩,⟨(R u82 Z909 82),Z2052,Z3074,(R u82 Z909 82)⟩,⟨(R u32 Z1191 32),Z2256,Z3661,(R u32 Z1191 32)⟩,⟨Z1490,(R (R Z2538 u81 81) u97 97),Z3956,Z1490⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u63 Z1568 63),Z2636,Z4032⟩,⟨(R u69 Z664 69),(R u98 Z1932 98),(R u128 Z2900 128),Z4148⟩,⟨(R u82 Z1008 82),(R (R Z2116 u73 73) u97 97),(R u63 Z3137 63),(R u82 Z1008 82)⟩,⟨Z1268,Z2332,Z3857,Z1268⟩⟩,⟨⟨Z300,(R u98 Z1736 98),Z2682,Z4083⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R Z1984 u167 167),Z2947,(R Z4166 u126 126)⟩,⟨(R u69 Z1069 69),Z2178,(R u63 Z3241 63),(R u69 Z1069 69)⟩,⟨(R u91 Z1375 91),(R Z2379 u126 126),Z3915,(R u91 Z1375 91)⟩⟩,⟨⟨Z401,(R (R Z1796 u67 67) u97 97),(R Z2749 u119 119),Z4111⟩,⟨(R u79 Z812 79),Z2028,Z3001,(R u79 Z812 79)⟩,⟨(R Z1154 u151 151),Z2230,Z3495,(R Z1154 u151 151)⟩,⟨Z1436,(R u128 Z2475 128),Z3938,Z1436⟩⟩,⟨⟨Z600,(R Z1877 u5 5),(R u63 Z2814 63),Z4128⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2060,Z3091,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u32 Z1199 32),Z2262,Z3703,(R u32 Z1199 32)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),(R Z3960 u126 126),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R (R u32 Z1629 32) u64 64) u160 160),(R (R Z2646 u119 119) u123 123),Z4054⟩,⟨Z718,(R u98 Z1943 98),Z2904,Z4154⟩,⟨Z1023,(R u34 Z2134 34),Z3184,Z1023⟩,⟨(R u18 Z1290 18),Z2341,Z3896,(R u18 Z1290 18)⟩⟩,⟨⟨(R u69 Z329 69),(R u98 Z1742 98),Z2700,Z4093⟩,⟨Z790,(R Z2006 u111 111),(R (R Z2960 u123 123) u125 125),Z790⟩,⟨(R u18 Z1094 18),(R Z2195 u171 171),(R u63 Z3245 63),(R u18 Z1094 18)⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),(R u63 Z2388 63),Z3922,(R (R (R u91 Z1390 91) u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1813 34),Z2753,Z4115⟩,⟨Z821,Z2041,(R u63 Z3023 63),Z821⟩,⟨(R (R Z1177 u95 95) u119 119),Z2240,Z3613,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1456,(R Z2483 u111 111),Z3945,Z1456⟩⟩,⟨⟨Z618,Z1886,(R u63 Z2821 63),(R Z4132 u126 126)⟩,⟨(R u91 Z948 91),Z2067,(R (R Z3096 u64 64) u188 188),(R u91 Z948 91)⟩,⟨Z1212,Z2276,Z3769,Z1212⟩,⟨(R u32 Z1503 32),(R u98 (R u82 Z2586 82) 98),Z4018,(R u32 Z1503 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u32 Z1516 32),Z2603,Z4025⟩,⟨(R u79 Z648 79),(R u69 Z1894 69),Z2859,Z4138⟩,⟨Z970,Z2091,(R Z3121 u123 123),Z970⟩,⟨(R Z1232 u96 96),Z2307,Z3813,(R Z1232 u96 96)⟩⟩,⟨⟨(R u69 Z244 69),(R u34 (R u1 Z1666 1) 34),Z2665,Z4060⟩,⟨(R u79 Z751 79),Z1961,Z2916,Z4159⟩,⟨(R u69 Z1052 69),(R u98 Z2154 98),(R (R Z3199 u64 64) u190 190),(R u69 Z1052 69)⟩,⟨(R u82 Z1323 82),Z2357,Z3907,(R u82 Z1323 82)⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),Z1770,(R Z2726 u181 181),Z4103⟩,⟨(R u32 Z796 32),Z2013,Z2966,(R u32 Z796 32)⟩,⟨(R u82 Z1115 82),(R (R Z2219 u111 111) u123 123),(R u128 (R u127 Z3298 127) 128),(R u82 Z1115 82)⟩,⟨(R u32 Z1412 32),Z2435,Z3930,(R u32 Z1412 32)⟩⟩,⟨⟨(R u91 (R u79 Z544 79) 91),(R u98 Z1836 98),Z2782,Z4120⟩,⟨(R u18 (R Z900 u2 2) 18),Z2046,(R Z3042 u27 27),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1184 32),Z2253,Z3639,(R u32 Z1184 32)⟩,⟨Z1478,Z2513,Z3952,Z1478⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1552 u96 96) u126 126),(R Z2620 u179 179),Z4029⟩,⟨(R u79 (R u69 Z658 69) 79),(R u34 Z1911 34),(R (R Z2884 u64 64) u184 184),Z4144⟩,⟨(R u82 Z998 82),(R (R Z2112 u73 73) u97 97),(R u63 Z3128 63),(R u82 Z998 82)⟩,⟨Z1242,(R (R Z2326 u111 111) u125 125),Z3848,Z1242⟩⟩,⟨⟨(R u69 Z281 69),(R u34 Z1715 34),Z2679,(R Z4064 u126 126)⟩,⟨(R (R u79 Z771 79) u95 95),(R Z1980 u167 167),(R Z2935 u185 185),Z4163⟩,⟨(R u69 Z1063 69),Z2166,(R u63 Z3238 63),(R u69 Z1063 69)⟩,⟨(R u82 Z1332 82),Z2368,Z3912,(R u82 Z1332 82)⟩⟩,⟨⟨Z353,Z1789,Z2745,Z4108⟩,⟨(R u79 Z807 79),Z2020,Z2989,(R u79 Z807 79)⟩,⟨Z1133,Z2224,Z3327,Z1133⟩,⟨(R u91 Z1428 91),(R (R Z2459 u64 64) u176 176),Z3935,(R u91 Z1428 91)⟩⟩,⟨⟨Z565,Z1852,(R Z2805 u126 126),Z4124⟩,⟨(R u82 Z910 82),Z2053,Z3075,(R u82 Z910 82)⟩,⟨Z1192,Z2257,Z3663,Z1192⟩,⟨(R Z1494 u95 95),(R (R Z2539 u81 81) u97 97),Z3957,(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u32 Z1607 32),(R (R Z2641 u119 119) u123 123),(R Z4033 u126 126)⟩,⟨Z671,(R u98 Z1936 98),Z2901,Z4150⟩,⟨(R u82 Z1009 82),Z2117,(R u63 Z3138 63),(R u82 Z1009 82)⟩,⟨(R u91 Z1274 91),Z2333,Z3866,(R u91 Z1274 91)⟩⟩,⟨⟨Z310,(R u98 Z1737 98),Z2696,Z4085⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1985,Z2948,(R Z4167 u126 126)⟩,⟨(R Z1071 u81 81),(R Z2191 u171 171),(R u63 Z3242 63),(R Z1071 u81 81)⟩,⟨(R u91 Z1381 91),(R Z2380 u126 126),Z3916,(R u91 Z1381 91)⟩⟩,⟨⟨Z402,Z1799,(R (R Z2750 u119 119) u125 125),Z4112⟩,⟨Z814,Z2031,(R Z3016 u126 126),Z814⟩,⟨Z1156,Z2233,Z3496,Z1156⟩,⟨Z1440,(R u128 Z2477 128),(R Z3939 u126 126),Z1440⟩⟩,⟨⟨Z610,Z1880,(R u63 Z2815 63),Z4129⟩,⟨Z917,Z2063,(R (R Z3092 u64 64) u188 188),Z917⟩,⟨(R u32 Z1200 32),Z2267,Z3745,(R u32 Z1200 32)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3989,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2647,Z4055⟩,⟨Z719,(R u98 Z1948 98),(R u128 Z2905 128),Z4155⟩,⟨Z1038,(R u98 Z2145 98),Z3185,Z1038⟩,⟨(R u18 Z1299 18),Z2343,Z3900,(R u18 Z1299 18)⟩⟩,⟨⟨(R u69 Z330 69),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2701,Z4095⟩,⟨(R u32 Z791 32),(R (R Z2008 u111 111) u119 119),(R (R Z2961 u123 123) u125 125),(R u32 Z791 32)⟩,⟨(R u82 Z1103 82),(R Z2196 u171 171),(R u63 Z3246 63),(R u82 Z1103 82)⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),(R u63 Z2390 63),Z3924,(R (R (R u91 Z1392 91) u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1826 98),Z2755,Z4116⟩,⟨(R Z829 u96 96),Z2042,(R u63 Z3024 63),(R Z829 u96 96)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2241,Z3632,(R (R Z1179 u95 95) u119 119)⟩,⟨(R Z1469 u157 157),Z2488,Z3947,(R Z1469 u157 157)⟩⟩,⟨⟨Z628,(R u69 Z1887 69),(R u63 Z2823 63),Z4134⟩,⟨Z950,Z2076,(R u128 Z3108 128),Z950⟩,⟨Z1214,(R Z2297 u173 173),Z3773,Z1214⟩,⟨(R u32 Z1504 32),(R u98 (R u82 Z2587 82) 98),Z4020,(R u32 Z1504 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1532,Z2609,Z4026⟩,⟨(R u69 Z652 69),(R u69 Z1898 69),(R (R Z2880 u64 64) u184 184),Z4139⟩,⟨(R u18 Z972 18),Z2093,(R u63 Z3125 63),(R u18 Z972 18)⟩,⟨(R Z1233 u96 96),Z2309,Z3816,(R Z1233 u96 96)⟩⟩,⟨⟨(R u69 Z275 69),(R u34 (R u1 Z1668 1) 34),Z2670,Z4061⟩,⟨(R u79 Z752 79),Z1963,Z2927,Z4160⟩,⟨Z1053,(R u98 Z2157 98),(R (R Z3200 u64 64) u190 190),Z1053⟩,⟨(R u82 Z1325 82),Z2359,Z3908,(R u82 Z1325 82)⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),Z1777,Z2732,Z4104⟩,⟨(R u32 Z797 32),Z2014,Z2971,(R u32 Z797 32)⟩,⟨(R u82 Z1120 82),(R (R Z2221 u111 111) u123 123),(R u128 (R (R Z3316 u96 96) u126 126) 128),(R u82 Z1120 82)⟩,⟨(R u32 Z1413 32),Z2446,Z3931,(R u32 Z1413 32)⟩⟩,⟨⟨(R u79 Z545 79),(R u98 Z1837 98),Z2783,Z4121⟩,⟨(R u82 Z906 82),Z2047,Z3071,(R u82 Z906 82)⟩,⟨(R u32 Z1187 32),Z2254,Z3641,(R u32 Z1187 32)⟩,⟨Z1479,Z2525,Z3954,Z1479⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u63 (R u32 Z1557 32) 63),Z2624,Z4030⟩,⟨(R u79 (R u69 Z659 69) 79),(R u34 Z1916 34),(R u128 Z2896 128),Z4146⟩,⟨(R u82 Z1000 82),(R (R Z2114 u73 73) u97 97),(R u63 Z3135 63),(R u82 Z1000 82)⟩,⟨(R u91 Z1262 91),(R (R Z2328 u111 111) u125 125),Z3854,(R u91 Z1262 91)⟩⟩,⟨⟨(R u69 Z282 69),(R u34 (R Z1729 u2 2) 34),Z2680,Z4079⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R Z1982 u167 167),(R Z2938 u185 185),(R Z4164 u126 126)⟩,⟨Z1064,Z2170,(R u63 Z3239 63),Z1064⟩,⟨(R u91 Z1369 91),Z2370,Z3913,(R u91 Z1369 91)⟩⟩,⟨⟨Z399,(R (R Z1794 u67 67) u97 97),(R (R Z2747 u119 119) u125 125),Z4109⟩,⟨(R u79 Z808 79),Z2021,Z2994,(R u79 Z808 79)⟩,⟨(R Z1151 u151 151),Z2228,Z3328,(R Z1151 u151 151)⟩,⟨(R u91 Z1429 91),(R (R Z2460 u64 64) u176 176),Z3936,(R u91 Z1429 91)⟩⟩,⟨⟨Z594,Z1866,(R u63 Z2808 63),Z4126⟩,⟨(R u82 Z912 82),Z2056,Z3079,(R u82 Z912 82)⟩,⟨(R u32 Z1196 32),Z2258,Z3665,(R u32 Z1196 32)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3958,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u32 Z1614 32),(R (R Z2642 u119 119) u123 123),Z4051⟩,⟨Z674,(R u98 Z1937 98),(R u128 Z2902 128),(R Z4152 u126 126)⟩,⟨(R u82 Z1011 82),(R u34 Z2122 34),(R u63 Z3139 63),(R u82 Z1011 82)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2335,Z3868,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z319,(R u98 Z1739 98),Z2697,Z4087⟩,⟨Z777,Z1988,Z2958,Z777⟩,⟨Z1076,(R Z2192 u171 171),(R u63 Z3243 63),Z1076⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z2381 u126 126),(R Z3917 u126 126),(R (R u91 Z1388 91) u95 95)⟩⟩,⟨⟨Z403,(R u34 Z1810 34),(R Z2751 u125 125),(R Z4113 u126 126)⟩,⟨Z816,Z2039,(R Z3017 u126 126),Z816⟩,⟨Z1161,Z2235,Z3498,Z1161⟩,⟨(R Z1446 u96 96),(R u128 Z2480 128),Z3941,(R Z1446 u96 96)⟩⟩,⟨⟨Z614,Z1881,(R u63 Z2817 63),Z4130⟩,⟨(R Z938 u27 27),Z2064,(R (R Z3093 u64 64) u188 188),(R Z938 u27 27)⟩,⟨(R u32 Z1202 32),Z2269,Z3756,(R u32 Z1202 32)⟩,⟨Z1500,(R u98 (R u82 Z2577 82) 98),Z3995,Z1500⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R (R (R u32 Z1631 32) u64 64) u160 160),Z2652,Z4056⟩,⟨Z720,(R u98 Z1950 98),(R Z2908 u119 119),Z4156⟩,⟨(R Z1046 u5 5),(R u98 Z2148 98),Z3187,(R Z1046 u5 5)⟩,⟨(R u18 Z1303 18),Z2345,Z3902,(R u18 Z1303 18)⟩⟩,⟨⟨(R u79 Z334 79),Z1746,(R Z2721 u181 181),Z4097⟩,⟨(R u32 Z793 32),(R (R Z2009 u111 111) u119 119),(R Z2962 u123 123),(R u32 Z793 32)⟩,⟨(R u82 Z1107 82),Z2198,(R (R (R u63 Z3247 63) u64 64) u191 191),(R u82 Z1107 82)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R u63 Z2394 63),Z3926,(R (R (R u91 Z1393 91) u95 95) u123 123)⟩⟩,⟨⟨Z498,(R u98 Z1827 98),Z2762,Z4117⟩,⟨(R u18 (R u1 Z833 1) 18),Z2043,(R u63 Z3029 63),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2242,Z3633,(R (R Z1180 u95 95) u119 119)⟩,⟨(R Z1470 u157 157),Z2499,Z3949,(R Z1470 u157 157)⟩⟩,⟨⟨Z637,(R u69 Z1888 69),(R u63 Z2824 63),Z4135⟩,⟨(R u91 Z952 91),Z2077,(R u128 Z3110 128),(R u91 Z952 91)⟩,⟨Z1215,(R Z2299 u173 173),Z3774,Z1215⟩,⟨Z1510,Z2594,Z4022,Z1510⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
