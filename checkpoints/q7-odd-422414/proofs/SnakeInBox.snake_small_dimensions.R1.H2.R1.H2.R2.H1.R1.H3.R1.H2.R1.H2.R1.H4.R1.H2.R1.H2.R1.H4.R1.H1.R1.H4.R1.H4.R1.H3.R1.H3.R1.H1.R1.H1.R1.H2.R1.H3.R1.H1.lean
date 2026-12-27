import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2071452 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1663051) (lf 100066027552796) (lf 9518817198302440800262)) (node (lf 1269787) (lf 576514084792107040) (lf 12482986042) (lf 1269787)) (node (lf 1053937981793255562) (lf 132506990543024) (lf 1876064) (lf 1053937981793255562)) (node (lf 4501284809600976371738) (lf 1056831) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 13355901063) (lf 53331750412305) (lf 12215148598) (lf 13355901063)) (node (lf 1319063) (lf 4353927054535982596166) (lf 128655746220096) (lf 1319063)) (node (lf 1450033) (lf 139104933028083) (lf 131956831289446) (lf 1450033)) (node (lf 139100906021021) (lf 8657838145) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 11745239183) (lf 14832803989) (lf 100067235512366) (lf 11745239183)) (node (lf 12953329821) (lf 1117024664621449416) (lf 16241942642) (lf 12953329821)) (node (lf 133602945163411) (lf 7986798647) (lf 133602945163411) (lf 133602945163411)) (node (lf 4722659250934043246624) (lf 100065222246416) (lf 4722659250934043246624) (lf 4722659250934043246624))) (node (node (lf 47832446984199) (lf 136354006204616) (lf 13087719478) (lf 47832446984199)) (node (lf 127005875364007) (lf 1135039063399366860) (lf 1876054) (lf 127005875364007)) (node (lf 101167352037526) (lf 8255332459) (lf 101167352037526) (lf 101167352037526)) (node (lf 1876169) (lf 10939990040) (lf 1876169) (lf 1876169)))) (node (node (node (lf 1597575) (lf 14027432139) (lf 10469621788) (lf 1597575)) (node (lf 12550643867) (lf 1859683) (lf 128655343566906) (lf 12550643867)) (node (lf 4058562945784431853606) (lf 4501537042520553046066) (lf 16241279072) (lf 4058562945784431853606)) (node (lf 102816351084699) (lf 974911) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 109960827576454) (lf 132505178546321) (lf 1335374) (lf 109960827576454)) (node (lf 87971266216078) (lf 128108608643239) (lf 138551351017536) (lf 87971266216078)) (node (lf 62126769446959) (lf 1135043461982863588) (lf 131957099724906) (lf 62126769446959)) (node (lf 138551351550108) (lf 3178789) (lf 138551351550108) (lf 138551351550108))) (node (node (lf 10134659219) (lf 531473140380483606) (lf 11677581358) (lf 10134659219)) (node (lf 106113677893785) (lf 130307900334251) (lf 704590) (lf 106113677893785)) (node (lf 1089973376418857106) (lf 4722911483303528431672) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 106115288670369) (lf 9664315408) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 12282175639) (lf 549489738181591066) (lf 12214599734) (lf 12282175639)) (node (lf 1035923583015338118) (lf 7584210991) (lf 16241279062) (lf 1035923583015338118)) (node (lf 35737953558569) (lf 8255266875) (lf 35737953558569) (lf 35737953558569)) (node (lf 1630279) (lf 105563317338136) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1335443) (lf 15906513101) (lf 15369207836) (lf 1335443)) (node (lf 1286173) (lf 8929260084949279064226) (lf 138550948364346) (lf 1286173)) (node (lf 97318524510375) (lf 134156727894226) (lf 15705350250) (lf 97318524510375)) (node (lf 102816283967642) (lf 8658067569) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 86321394720907) (lf 116562394103954) (lf 1876131) (lf 86321394720907)) (node (lf 35736342732817) (lf 127008761233574) (lf 1597530) (lf 35736342732817)) (node (lf 132504104607919) (lf 8121147507) (lf 133057014022256) (lf 132504104607919)) (node (lf 4228341815) (lf 3342661) (lf 4228341815) (lf 4228341815))) (node (node (lf 14161207443) (lf 53332287348821) (lf 15369355310) (lf 14161207443)) (node (lf 1400995) (lf 129207784521898) (lf 15435874382) (lf 1400995)) (node (lf 4353710855362368126998) (lf 136905574121656) (lf 4353710855362368126998) (lf 4353710855362368126998)) (node (lf 106115489988768) (lf 15369109520) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 819738705199775878) (lf 53332555816989) (lf 131953610063926) (lf 819738705199775878)) (node (lf 58827831894059) (lf 7449927759) (lf 827482) (lf 58827831894059)) (node (lf 136901614297241) (lf 4722929499900524331068) (lf 136901614297241) (lf 136901614297241)) (node (lf 5973352521) (lf 10201284632) (lf 5973352521) (lf 5973352521)))) (node (node (node (lf 10134610055) (lf 495439394686681102) (lf 133051376877596) (lf 10134610055)) (node (lf 10805797015) (lf 1908965) (lf 12885639232) (lf 10805797015)) (node (lf 96768768688294) (lf 133605831098546) (lf 16644874360) (lf 96768768688294)) (node (lf 68723839311925) (lf 8658034785) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 43433863553039) (lf 16443416787) (lf 16107462768) (lf 43433863553039)) (node (lf 53330676293657) (lf 132506789404873) (lf 15436636262) (lf 53330676293657)) (node (lf 1466419) (lf 7986896999) (lf 138554706460786) (lf 1466419)) (node (lf 35738221944865) (lf 83572547584016) (lf 35738221944865) (lf 35738221944865))) (node (node (lf 86321931657363) (lf 66526426882073) (lf 133052584837166) (lf 86321931657363)) (node (lf 1867938) (lf 132507057873101) (lf 16643981390) (lf 1867938)) (node (lf 101717107859607) (lf 8389615731) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728707) (lf 133050571571216) (lf 1728707) (lf 1728707))) (node (node (lf 6789122479188201341064) (lf 139103053652125) (lf 105565599039546) (lf 6789122479188201341064)) (node (lf 129205167055019) (lf 132507057856721) (lf 16107044954) (lf 129205167055019)) (node (lf 136352328261784) (lf 139104060407996) (lf 136352328261784) (lf 136352328261784)) (node (lf 15638077641) (lf 128653061865496) (lf 15638077641) (lf 15638077641))))) (node (node (node (node (lf 1138823) (lf 58829979639883) (lf 102265050841116) (lf 1138823)) (node (lf 50031738724379) (lf 576514084792041504) (lf 12483035194) (lf 50031738724379)) (node (lf 1053944578863022218) (lf 132506722107568) (lf 15435874400) (lf 1053944578863022218)) (node (lf 103916399648939) (lf 1007735) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 13356032135) (lf 62127843434513) (lf 12483584058) (lf 13356032135)) (node (lf 1319055) (lf 4353927054535982596134) (lf 131954281152576) (lf 1319055)) (node (lf 35737416622125) (lf 136905641320661) (lf 133056342933606) (lf 35737416622125)) (node (lf 139101174472861) (lf 3162371) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 11745222795) (lf 16443416725) (lf 102266258800686) (lf 11745222795)) (node (lf 10805780625) (lf 4501501009324950700074) (lf 16644595832) (lf 10805780625)) (node (lf 133603213598867) (lf 7986667575) (lf 133603213598867) (lf 133603213598867)) (node (lf 106115557171377) (lf 102264245534736) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 10268893331) (lf 119311240331416) (lf 12214452278) (lf 10268893331)) (node (lf 127005338427527) (lf 7584211051) (lf 15435874390) (lf 127005338427527)) (node (lf 100617260679318) (lf 8255332443) (lf 100617260679318) (lf 100617260679318)) (node (lf 1876173) (lf 95667712540696) (lf 1876173) (lf 1876173)))) (node (node (node (lf 1204363) (lf 14832738507) (lf 10469687324) (lf 1204363)) (node (lf 102814874558603) (lf 63229100089443) (lf 131953878499386) (lf 102814874558603)) (node (lf 4058562945784431853582) (lf 4501537042520552914994) (lf 16643981408) (lf 4058562945784431853582)) (node (lf 103366643826858) (lf 909375) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 11476787339) (lf 114912656949392) (lf 1335382) (lf 11476787339)) (node (lf 1318945) (lf 127558852821190) (lf 1597518) (lf 1318945)) (node (lf 62125695688721) (lf 1117027414004498644) (lf 133056611369066) (lf 62125695688721)) (node (lf 4362592315) (lf 3326245) (lf 4362592315) (lf 4362592315))) (node (node (lf 10403094675) (lf 531473140380385302) (lf 11677646894) (lf 10403094675)) (node (lf 106113677861009) (lf 129758144512202) (lf 737358) (lf 106113677861009)) (node (lf 7852204085) (lf 4722911483302723125304) (lf 7852204085) (lf 7852204085)) (node (lf 869298094524989600) (lf 9664380944) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 100615582834823) (lf 549489187821797402) (lf 15369420854) (lf 100615582834823)) (node (lf 1035927981061849222) (lf 7449960551) (lf 16643981398) (lf 1035927981061849222)) (node (lf 66524816023607) (lf 8255135803) (lf 66524816023607) (lf 66524816023607)) (node (lf 56630687948871) (lf 13087473688) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 1597587) (lf 495439944778072134) (lf 126454307012636) (lf 1597587)) (node (lf 3394471143134332141588) (lf 8929278099347788546210) (lf 13087801408) (lf 3394471143134332141588)) (node (lf 97318524510351) (lf 134156727894194) (lf 16107044965) (lf 97318524510351)) (node (lf 1548349) (lf 8658067553) (lf 1548349) (lf 1548349))) (node (node (lf 1171471) (lf 7852433429) (lf 15436374118) (lf 1171471)) (node (lf 53328528777233) (lf 1908841) (lf 786499) (lf 53328528777233)) (node (lf 132503030849681) (lf 8121147495) (lf 136355548954736) (lf 132503030849681)) (node (lf 4228341807) (lf 3318163) (lf 4228341807) (lf 4228341807))) (node (node (lf 12013756563) (lf 53332287348809) (lf 126455514972206) (lf 12013756563)) (node (lf 1466531) (lf 1941613) (lf 15704342606) (lf 1466531)) (node (lf 4353710854812276670486) (lf 136905573990584) (lf 4353710854812276670486) (lf 4353710854812276670486)) (node (lf 106115221553312) (lf 126453501706256) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 1253401) (lf 68725718605853) (lf 133053121708086) (lf 1253401)) (node (lf 58827026554891) (lf 7449927727) (lf 1876058) (lf 58827026554891)) (node (lf 136902151184537) (lf 139104597410012) (lf 136902151184537) (lf 136902151184537)) (node (lf 14564270279) (lf 10201333784) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 11208351879) (lf 1712209) (lf 136349911810076) (lf 11208351879)) (node (lf 10805797007) (lf 1941733) (lf 12885688384) (lf 10805797007)) (node (lf 96768768688270) (lf 2007157) (lf 16912449637) (lf 96768768688270)) (node (lf 68723839311901) (lf 8658034753) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 43433863536647) (lf 16443449557) (lf 16241680498) (lf 43433863536647)) (node (lf 53330676293649) (lf 136904835915977) (lf 15705071722) (lf 53330676293649)) (node (lf 63225878470707) (lf 7986896983) (lf 138555109113976) (lf 63225878470707)) (node (lf 4722659250934311747632) (lf 85771570872336) (lf 4722659250934311747632) (lf 4722659250934311747632))) (node (node (lf 116558702747794) (lf 66526963769369) (lf 136351119769646) (lf 116558702747794)) (node (lf 1368103) (lf 139104127639757) (lf 16912449614) (lf 1368103)) (node (lf 100617327796375) (lf 8389615723) (lf 100617327796375) (lf 100617327796375)) (node (lf 1859779) (lf 136349106503696) (lf 1859779) (lf 1859779))) (node (node (lf 7969822190145161576596) (lf 121510263619740) (lf 13087752250) (lf 7969822190145161576596)) (node (lf 129204361715851) (lf 132507057856689) (lf 16241279066) (lf 129204361715851)) (node (lf 1531963) (lf 1056891) (lf 1531963) (lf 1531963)) (node (lf 15638143177) (lf 136349643374616) (lf 15638143177) (lf 15638143177))))) (node (node (node (node (lf 1204359) (lf 112163810721930) (lf 105563585773596) (lf 1204359)) (node (lf 10537361555) (lf 576514084523606048) (lf 15369453626) (lf 10537361555)) (node (lf 4094009387) (lf 1990771) (lf 15704342624) (lf 4094009387)) (node (lf 103916399648923) (lf 1007679) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 7305658333200028598407) (lf 62128917192721) (lf 12886237248) (lf 7305658333200028598407)) (node (lf 1269911) (lf 4353927054535982366758) (lf 133053792796736) (lf 1269911)) (node (lf 35737416622121) (lf 139104664576213) (lf 136354877866086) (lf 35737416622121)) (node (lf 138551351550138) (lf 3293443) (lf 138551351550138) (lf 138551351550138))) (node (node (lf 11745222791) (lf 65426915254343) (lf 105564793733166) (lf 11745222791)) (node (lf 12953329817) (lf 4501501009324950503466) (lf 16912449603) (lf 12953329817)) (node (lf 837769598262853778) (lf 2039929) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 106115557171361) (lf 105562780467216) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 100615582834835) (lf 549489738181656650) (lf 12214517814) (lf 100615582834835)) (node (lf 127005875298439) (lf 7584211047) (lf 15704342614) (lf 127005875298439)) (node (lf 1515577) (lf 8255332411) (lf 1515577) (lf 1515577)) (node (lf 1876181) (lf 100065759117336) (lf 1876181) (lf 1876181)))) (node (node (node (lf 1335435) (lf 15906480331) (lf 10469720092) (lf 1335435)) (node (lf 12550627475) (lf 133606435250403) (lf 133053390143546) (lf 12550627475)) (node (lf 4058562945784431820814) (lf 4501537041969656250418) (lf 16912449632) (lf 4058562945784431820814)) (node (lf 103366643826842) (lf 576527830432464958) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 11476885643) (lf 1728595) (lf 1335386) (lf 11476885643)) (node (lf 35736342732825) (lf 127558852821158) (lf 1597526) (lf 35736342732825)) (node (lf 62126769446929) (lf 1135041812513980628) (lf 136355146301546) (lf 62126769446929)) (node (lf 4362592311) (lf 3309867) (lf 4362592311) (lf 4362592311))) (node (node (lf 12013707411) (lf 531472590289027094) (lf 11677679662) (lf 12013707411)) (node (lf 352291) (lf 129758144512170) (lf 786510) (lf 352291)) (node (lf 1499191) (lf 136904835801273) (lf 1499191) (lf 1499191)) (node (lf 106115490054320) (lf 9664413712) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 12282159251) (lf 1810525) (lf 126456051843126) (lf 12282159251)) (node (lf 1400875) (lf 7449960527) (lf 16912449622) (lf 1400875)) (node (lf 106115288719513) (lf 2072701) (lf 106115288719513) (lf 106115288719513)) (node (lf 126457260597442) (lf 10201186328) (lf 126457260597442) (lf 126457260597442)))) (node (node (node (lf 873787397950750854) (lf 495439944778072078) (lf 128653330300956) (lf 873787397950750854)) (node (lf 121506572230805) (lf 958565) (lf 12885540928) (lf 121506572230805)) (node (lf 97318524477583) (lf 134156727763122) (lf 16108003440) (lf 97318524477583)) (node (lf 35738222026781) (lf 8658067521) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 43431850270731) (lf 14564368595) (lf 15704809578) (lf 43431850270731)) (node (lf 53330676293661) (lf 66528037642343) (lf 1597536) (lf 53330676293661)) (node (lf 132504104607889) (lf 8121147479) (lf 138554572243056) (lf 132504104607889)) (node (lf 4228309039) (lf 3309941) (lf 4228309039) (lf 4228309039))) (node (node (lf 14161240211) (lf 66526963769431) (lf 128654538260526) (lf 14161240211)) (node (lf 1859747) (lf 68727060930667) (lf 16107044942) (lf 1859747)) (node (lf 101717107957927) (lf 1121530463204868280) (lf 101717107957927) (lf 101717107957927)) (node (lf 1630403) (lf 128652524994576) (lf 1630403) (lf 1630403))) (node (node (lf 101715631349897) (lf 68725987057693) (lf 136351656640566) (lf 101715631349897)) (node (lf 90067113590792198824411146) (lf 7449731119) (lf 15435874394) (lf 90067113590792198824411146)) (node (lf 136352328261814) (lf 139104597409980) (lf 136352328261814) (lf 136352328261814)) (node (lf 15638012103) (lf 15369175064) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 13355835527) (lf 53331750412365) (lf 138548935098396) (lf 13355835527)) (node (lf 1319067) (lf 2007269) (lf 15369502784) (lf 1319067)) (node (lf 96768768655502) (lf 68727597867123) (lf 16913309820) (lf 96768768655502)) (node (lf 106115557187741) (lf 8657969249) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 9731956875) (lf 14564368533) (lf 16644333688) (lf 9731956875)) (node (lf 10805813401) (lf 136905372803273) (lf 16107044931) (lf 10805813401)) (node (lf 102816619585683) (lf 7986896951) (lf 102816619585683) (lf 102816619585683)) (node (lf 4722659250934311747616) (lf 10939924496) (lf 4722659250934311747616) (lf 4722659250934311747616))) (node (node (lf 1237015) (lf 136903762026649) (lf 102266795671606) (lf 1237015)) (node (lf 56628540203047) (lf 139104396091597) (lf 737366) (lf 56628540203047)) (node (lf 101167352135846) (lf 8389615707) (lf 101167352135846) (lf 101167352135846)) (node (lf 11953940565911115726914) (lf 138548129792016) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 7969822190145161576584) (lf 576514084792107088) (lf 12482887738) (lf 7969822190145161576584)) (node (lf 129205167022219) (lf 132506990739664) (lf 16643981402) (lf 129205167022219)) (node (lf 4501284810151336230954) (lf 1056887) (lf 4501284810151336230954) (lf 4501284810151336230954)) (node (lf 14564270217) (lf 10940022812) (lf 14564270217) (lf 14564270217))))) (node (node (node (node (lf 1335431) (lf 7315529805) (lf 13087506460) (lf 1335431)) (node (lf 10537361547) (lf 4722803382616941264928) (lf 126456320278586) (lf 10537361547)) (node (lf 1433647) (lf 64329148555347) (lf 16107044960) (lf 1433647)) (node (lf 103916399583387) (lf 974959) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 84122371432583) (lf 132505178579089) (lf 1597603) (lf 84122371432583)) (node (lf 1269903) (lf 4353927053985891008550) (lf 136352327729216) (lf 1269903)) (node (lf 35737416622097) (lf 139104933028053) (lf 138553901154406) (lf 35737416622097)) (node (lf 138551150198940) (lf 3350935) (lf 138551150198940) (lf 138551150198940))) (node (node (lf 5570256915) (lf 531473140380483654) (lf 13087653934) (lf 5570256915)) (node (lf 12953329809) (lf 4501501008774590709802) (lf 16913031292) (lf 12953329809)) (node (lf 1089971177395601554) (lf 4722911483303528562776) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 106115557105825) (lf 13087408144) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 10268893319) (lf 549489738181656602) (lf 12214550582) (lf 10268893319)) (node (lf 819750800901554310) (lf 7584211023) (lf 16107044950) (lf 819750800901554310)) (node (lf 35737953558581) (lf 8255266907) (lf 35737953558581) (lf 35737953558581)) (node (lf 1026937276964864194) (lf 102264782405656) (lf 1026937276964864194) (lf 1026937276964864194)))) (node (node (node (lf 1597579) (lf 14832771277) (lf 10469769244) (lf 1597579)) (node (lf 12550627467) (lf 8634112179769926238370) (lf 136351925076026) (lf 12550627467)) (node (lf 4058562945234340462606) (lf 134706483716275) (lf 15436914790) (lf 4058562945234340462606)) (node (lf 103366643761306) (lf 8658067577) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 13624500363) (lf 63228026216531) (lf 1335392) (lf 13624500363)) (node (lf 53328528777241) (lf 127558852591782) (lf 737347) (lf 53328528777241)) (node (lf 106114751783057) (lf 1135043461982748884) (lf 138554169589866) (lf 106114751783057)) (node (lf 4362592303) (lf 3293509) (lf 4362592303) (lf 4362592303))) (node (node (lf 12013723795) (lf 1777753) (lf 11677728814) (lf 12013723795)) (node (lf 1368227) (lf 129758144315562) (lf 1876046) (lf 1368227)) (node (lf 4353710855362368127014) (lf 136905574121688) (lf 4353710855362368127014) (lf 4353710855362368127014)) (node (lf 106115490054304) (lf 9664462864) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 12282159239) (lf 68725987057755) (lf 128655075131446) (lf 12282159239)) (node (lf 58827026571307) (lf 7449960495) (lf 786522) (lf 58827026571307)) (node (lf 136902151184567) (lf 4722929499901061201980) (lf 136902151184567) (lf 136902151184567)) (node (lf 109964519030918) (lf 10201251864) (lf 109964519030918) (lf 109964519030918)))) (node (node (node (lf 11208302727) (lf 495439944778039310) (lf 131951865233436) (lf 11208302727)) (node (lf 8117414157133615939724) (lf 1876195) (lf 12885606464) (lf 8117414157133615939724)) (node (lf 96218744414351) (lf 1099011914909499570) (lf 16242221170) (lf 96218744414351)) (node (lf 68723839311931) (lf 8658034801) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 43431850270727) (lf 14832804051) (lf 16107044899) (lf 43431850270727)) (node (lf 53328528744465) (lf 136905372803303) (lf 1876163) (lf 53328528744465)) (node (lf 131953275027600) (lf 8121147447) (lf 136355683172466) (lf 131953275027600)) (node (lf 1581121) (lf 3187075) (lf 1581121) (lf 1581121))) (node (node (lf 14161436819) (lf 53332287348761) (lf 131953073193006) (lf 14161436819)) (node (lf 10773348927599370633250) (lf 139104396091627) (lf 16241279054) (lf 10773348927599370633250)) (node (lf 101717107957911) (lf 136904768684216) (lf 101717107957911) (lf 101717107957911)) (node (lf 1663171) (lf 131951059927056) (lf 1663171) (lf 1663171))) (node (node (lf 119309428072601) (lf 139103053717661) (lf 138550679928886) (lf 119309428072601)) (node (lf 102816082649227) (lf 1974385) (lf 15704342618) (lf 102816082649227)) (node (lf 136351858475160) (lf 139104597278908) (lf 136351858475160) (lf 136351858475160)) (node (lf 14564335817) (lf 126454038577176) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 11208417415) (lf 62128917192783) (lf 11678277678) (lf 11208417415)) (node (lf 10805764239) (lf 1892455) (lf 126456722931776) (lf 10805764239)) (node (lf 96218677297294) (lf 112434528969722038816768052) (lf 128658296356966) (lf 96218677297294)) (node (lf 139101174472891) (lf 8657969217) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 9731956871) (lf 16443482325) (lf 16912769148) (lf 9731956871)) (node (lf 10805813393) (lf 1080992019110461640) (lf 16107724912) (lf 10805813393)) (node (lf 133603213631667) (lf 7986798679) (lf 133603213631667) (lf 133603213631667)) (node (lf 4722659250934311682080) (lf 95667175669776) (lf 4722659250934311682080) (lf 4722659250934311682080))) (node (node (lf 47832446984211) (lf 136903761928345) (lf 105565330604086) (lf 47832446984211)) (node (lf 100617059360903) (lf 1135037413930598604) (lf 786518) (lf 100617059360903)) (node (lf 101167352135830) (lf 8389615675) (lf 101167352135830) (lf 101167352135830)) (node (lf 1745091) (lf 85772107743256) (lf 1745091) (lf 1745091))) (node (node (lf 7969822190145161560200) (lf 436899747296051232) (lf 12482953274) (lf 7969822190145161560200)) (node (lf 837765199679471754) (lf 132506990739632) (lf 16912449626) (lf 837765199679471754)) (node (lf 4501284810151336230938) (lf 1056879) (lf 4501284810151336230938) (lf 4501284810151336230938)) (node (lf 15638012041) (lf 95667980976156) (lf 15638012041) (lf 15638012041))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ae095812d0889 0x4ac1df81290789 0x4b609381c08257 0x142a29ec0dd054d) (w 0xaaa29fc503056a 0x6b42204541851a 0xdac1c64543835e 0x151e172838c8a8b)) (q (w 0x15260d6816b029d 0x47a2a5c0bb0509 0x9c420b454d81f2 0x2dc142454f89f2) (w 0x6cc2224551844a 0xd9c1b484808aa7 0x6ac0d6845c8aab 0xccc19a84e28aaf))) (q (q (w 0x149419f84ea8ab3 0xd0c23a45598ab2 0xcdc232455b866a 0x42a2adc55b09d6) (w 0x6ac221455d81e2 0x9541424443835e 0x9c405e840a8abf 0x95412d84dd07de)) (q (w 0x158605582850506 0x158e06981430029 0xbf22b2c2b50695 0x384156456785ae) (w 0x12b421580148ad3 0x108402180148ad7 0x6fa220c44108c2 0xd74248456d8356)))) (q (q (q (w 0xe84241456f8902 0xe54286457188f2 0x13bc1d084988ae7 0x12c421680148aeb) (w 0x10fc2638014885b 0x124c21280148aef 0x10bc25a8014884b 0x11ec2118014885f)) (q (w 0x15e60d381ce8927 0x79c218c4310029 0xa6c14e83728af7 0x13b419a853a8afb) (w 0x125c1a1845e8aff 0x118421080148b03 0x11940b584ea88c3 0x3840b14583892e))) (q (q (w 0x119412a84748b0b 0x5ac285458788d2 0x142a2c4c4690936 0x3622c5c4df066a) (w 0x362210c46b0842 0x362215c4e10856 0x36221fc51d087e 0xdba211c423090a)) (q (w 0x34c0c5458d86b2 0xa741ba458f81a2 0x163c06c85918536 0x35c1d383aa8b1f) (w 0xeae1908352874f 0x164e14b829d0625 0x16560c6802d0315 0x165e06780d302c5))))) (q (q (q (q (w 0x1666047808d0859 0x11a2222c1b50889 0x7322cdc49b035a 0xc84189459d8262) (w 0x149c15b85348b3f 0x99e11782668b43 0x142a2d1c321069d 0x142a2d2c393071e)) (q (w 0xc021cbc397073a 0xe6425342dd85ba 0xe6c28544a78936 0x11d2253c4a70742) (w 0x13da23ac4690732 0x15562aa848906d6 0x169e28c833509c1 0x10722d4c0e1023d))) (q (q (w 0xe322d5c197032a 0x76c15845ad86b2 0x111c00a45af83aa 0x165c00a4447883e) (w 0x90404a805a8b2f 0x10a400a404b8096 0xe6429240958956 0xa7418842418a06)) (q (w 0x33c0744429852e 0xcfc19c84e881d3 0x141c1cc85328a4b 0xa741a84397872e) (w 0x79413045b18532 0x4f40af426183c2 0xc0a032c0650b67 0x116a0fbc1f703f6)))) (q (q (q (w 0x13ba2dac44b04aa 0x16de207850d04e6 0x6f22dcc31d0691 0x4ec0bf45bb8336) (w 0x16fe05a81bc8b7b 0xb7a2e0c25b0691 0xedc1d142df8536 0x3cc06b80010752)) (q (w 0x8f402d40d781de 0x1ec0fe802881df 0x66c0df402980f2 0x7f616a837081e7) (w 0xb1a1d1c121037d 0x3c422d43a98516 0xa5c14843b7891e 0x374086429181aa))) (q (q (w 0x17160b581c08b87 0x53a2e3c2d70599 0xb5c1b945c98276 0x1736019810a8b97) (w 0xf5a2e7c23f06f1 0x4ae0958457024e 0x60222bc32d069d 0x6420c0c1630272)) (q (w 0x4ec18545d18272 0x3ee07d811e8ba7 0xf861f583e10029 0x115a2eac12103a5) (w 0x58a22bc34f053a 0x4fc0c845d7827e 0xa3e14b828e8bb3 0x176e1c983a10951)))))) (q (q (q (q (q (w 0xc422eec1f303dd 0x6542b645df847e 0x178e12b82808bc3 0xe322f2c13f0631) (w 0xe4c1c645e78662 0x16ee1ca85ba8bd3 0x11921cdc39b0379 0x8522f5c467045e)) (q (w 0xc0a2f6c2e7043e 0x3240e745ef856e 0x17c610182c68193 0x17ce15a825b0695) (w 0xc4a2fac2f50719 0x107c06c45f7827e 0x30c054441f88a2 0x9c414045f9807a))) (q (q (w 0x17f613782808bf7 0xf601e80c70151 0x92a2ffc1a3039d 0x9d4140460183d6) (w 0x3260ce80c88c07 0xe321d8c3b103b9 0x8c156460586be 0x182610d82828c0f)) (q (w 0xa82305c35d0719 0x3f42b142a1856a 0x84e0f582128c1b 0x3a2307c0b90501) (w 0x18460ae815f003e 0x91a309c21f04f9 0x95c307461583d6 0xab401181ee8c2f)))) (q (q (q (w 0xadc1a746198556 0x1876136827c8c37 0x77230fc32106e5 0xcbc18841dd875e) (w 0x18861138300875f 0x9a2311c26f0505 0xa02312c36b0106 0xbc10246278166)) (q (w 0x632314c2cd0596 0xbf2315c089033a 0x7c0ae462d856e 0x76c148462f82be) (w 0x18c6026805a8523 0x522147c0d5051d 0x33c073414981a6 0x8c60ec823081cf))) (q (q (w 0xcb2195c29d0655 0x354149432d853a 0x7b60ea81ec8527 0x51a0f7c1d503dd) (w 0x34407f414781a6 0x40e068810281ff 0x812080c0d10201 0x33c075420583ae)) (q (w 0xca614e832881d7 0xcba0a2c0d30289 0xa64160432f853a 0xb8614d82e08583) (w 0x1772095c1b70255 0xa5418f45dd83aa 0x3d606680f4863f 0x3ea319c16d0841))))) (q (q (q (q (w 0xe742a840fb8086 0x17a61ae85e88aa3 0x99206bc0cd01ad 0xe84140463586ba) (w 0x16b61ca85ac8c6f 0xe322f9c3990be5 0xe9400046398686 0xecc0ee40018766)) (q (w 0x33e067801483bb 0x5206ac0d50029 0x34c00a40d181a2 0xe96219801481a7) (w 0x521d9c43b0029 0xff400a44338872 0x10e621e801487fb 0x5221ac4350029))) (q (q (w 0x1c06c4015877a 0x3600680d8800f 0x362008c01101b1 0x12dc21840d9884e) (w 0x109e0ed828e877b 0x352149c2970525 0x12dc06c40d583b6 0xe9625c83a481b3)) (q (w 0x10ca1d9c4c10765 0x101c1fe4431897e 0x101e261843887fb 0x52219c4bb0869) (w 0xcdc2a44015878e 0xf1e0cf858e866f 0x17f221ac3990ac1 0xccc2f944398726)))) (q (q (q (w 0x10f602b82308877 0x84e17582030425 0x34a25fc2eb0719 0xe322a4c00d000e) (w 0x80c132456186ce 0xb601681008be7 0x9aa080c1970ad9 0xd6c1c6463b8406)) (q (w 0x177e11b85de8c7b 0x8e618982390631 0xbf22b0c2ed0ac1 0xc8c30d463f85be) (w 0x1bc03680d48c83 0x191607281608c87 0x191e0a0806d02bd 0xe8e15b83a30605))) (q (q (w 0xe3231ac2030c69 0x1b4223464986c6 0xb9c1c6464b80de 0x185611786148c9b) (w 0x74a327c3610719 0xd8c1324651826e 0x195605a86368ca7 0x195e13b827903cd)) (q (w 0x196618081f905fd 0xa1232dc28d0595 0x7d415645b58b6a 0x67c0c741f58562) (w 0x196c10586288cbb 0x51c0c8420b851a 0x3f4045818e8cb7 0x197e029815e8117))))))) (q (q (q (q (q (q (w 0x111a016c02d0319 0x4fc0ae4661807e 0x1fc024805a8cc7 0x80c10a404980fa) (w 0x1fe09a81d280b7 0xa0a10ac6090745 0x5bc0e643a3843e 0xaac01180e68c13)) (q (w 0x5240b14665855a 0xa12333c06f01ca 0x93c1a94669849e 0x19ae0de828102ca) (w 0x7ce15581f30c31 0x19b612f825d03cd 0xd5a337c17303a5 0x14c0a3467182e6))) (q (q (w 0x58a339c18b031e 0xaa40b04675827a 0x19e609e84468cef 0x2a21a6c34d0ced) (w 0xce430a46778102 0x19ee0cb82148c2b 0x9ea322c06b0c89 0xc8430f83750342)) (q (w 0xc4421e83128cfb 0x19fe16c81e6887b 0x1992123c22f048d 0x12fa340c35702e2) (w 0xc742c644bf86c2 0x7741da831e8d07 0xc7e034815e83bb 0x1a020a1c1430321)))) (q (q (q (w 0x4e418643b5856e 0xc2e18d830a8d0b 0x116a343c22f0491 0x9c4134445b84b2) (w 0x1a2e11782648d13 0x1a361a8823b0659 0x5740b0806d0291 0xe241c0834a8d1f)) (q (w 0x1a4e1c086828d23 0x112a34ac3810501 0x144067469784ae 0x38c1474051803e) (w 0x63a147c0f9023a 0x3b4085469981ee 0x1a7613a86368d37 0x64234fc2710505))) (q (q (w 0xa3416846a181f2 0x1a9607e81908d47 0x7f2353c25708c9 0x4a40df41fd86b6) (w 0x6f40a5836e8d53 0x9c432a414b8332 0xb7611382dc8333 0x462355c00d08c1)) (q (w 0x8d418846ad8262 0x3e40c746af8476 0x2ec09381008d63 0x8d611a82308203) (w 0x472081c103023d 0x8842a546b38266 0x23c04684608a97 0xb34106820488c3))))) (q (q (q (q (w 0x14c0c546b585a2 0xcec3434053831e 0x1ade10182688d0f 0xb1a161c0f10585) (w 0xacc15142c78512 0x1aee34281628d73 0x34a104c2090455 0x51418c46bd809e)) (q (w 0xa9e14582a68d7f 0x47a32dc0f70cb5 0xac2360c0d1019e 0x2c42f040e781ce) (w 0xb422f0c40f0163 0x3b42e846c381fe 0x1b162d885188ba3 0x432363c0dd0549))) (q (q (w 0x3c40be46c98072 0x6c00e82b08d97 0x1bc036856a8037 0x173607685cc803b) (w 0x5840ae806f0d79 0x18c033842c8d9b 0x7de0fb867e8d9f 0x10f233fc28b0611)) (q (w 0x1522357c6af0642 0x15c357834f0532 0xc84189831103b2 0xb3410682d08d5f) (w 0x18161c88604841b 0x117a368c4390995 0x1372222c543088a 0x1a222a1c4670686)))) (q (q (q (w 0x41d64689870a 0x1c1d9400181ea 0x124a07ac517001a 0xeb6242800d000e) (w 0x1b4e00680070859 0x1c06880cf0231 0x46a36ac0d9001a 0x46a36bc0f70086)) (q (w 0x19c0e880a9030e 0x1b5236cc0c5008a 0x1b6436b86db877a 0x145410185ec8db3) (w 0xbfc26784f30a22 0x23405480330c52 0xa6c28080c500c6 0x4414b81e30532))) (q (q (w 0x107a36cc0d90db2 0x1b6436ec421036a 0x6c421146d982da 0x1082319c6d90c66) (w 0x1b7e0b686d98362 0x234054811300a5 0x79421e46e180c6 0x51c371c297053a)) (q (w 0x51e06c818d0a92 0x34c0c546e58dc2 0x1a22373c08f01a2 0x133c28886898406) (w 0x13cc20886290a02 0x1c14b81e30536 0x1b9404080890dce 0x7240b680d90dc2)))))) (q (q (q (q (q (w 0x18cc36f84230386 0x1b52314c16d0dba 0x88c02d46338022 0x1b7e00884248dab) (w 0x1b8624e80f7000e 0x1274003800d0dbd 0x1b561c586d48dbf 0xcbe1898239065d)) (q (w 0x1b7a372c0450849 0x84416f46e78c52 0x1b92108c2ff0606 0x23c21242df8086) (w 0x8841414425811a 0xe2c110805a8dcb 0x154e2a9847880b7 0x7ba374c6e50929))) (q (q (w 0xc6425246eb83ea 0x1bbe1c282668ddb 0x8c2370c6e1023d 0x8de1bb8315046e) (w 0x4218ac5cf0655 0x6ac09e832b890a 0x107a1bbc1630dce 0x1bc637385cf835e)) (q (w 0xa6c0d4827b06e5 0x2f414e81e303ca 0x63408b80a90022 0x88421a46f38322) (w 0x120c1e181ab091e 0x6ac23e80a90186 0x9542a546f58dce 0xe0423f84830a97)))) (q (q (q (w 0x1bd402083c30356 0x1bc4379848f08fa 0x6ac314837702aa 0x47a1bbc1710dce) (w 0x7b2378c19102aa 0xa5c0f08299055a 0x1b0406f8007004a 0x1d406c86f101ee)) (q (w 0x152c21740258152 0x101c00a83810ad6 0x1140218041012a 0x1b9c0d583ad004a) (w 0x16d2012c37702e2 0x1b9c0d781710702 0x7b62fc866080eb 0xefc11080bb00e9))) (q (q (w 0x6bc224844f03da 0x1d601283770dce 0xefc0f6c2710dc9 0x113c224844d07fe) (w 0x2a405580bd0186 0x6bc1c0802500ea 0x6b421040258dce 0x941bbc6e700eb)) (q (w 0x18c23586aa804b 0x6b4012806900ce 0xc5419440258dce 0x88411284d4862b) (w 0x9bc138841c8653 0x100c34f84808a97 0xcae046832a8b6b 0x13cc28b82710ddd))))) (q (q (q (q (w 0x1c2eb84110a02 0x6bc20f806901be 0x1aae06781628cc3 0x22421586610b2d) (w 0x36419583ad011e 0x9404086e70356 0x154a012c37700d2 0x6c422f432b8886)) (q (w 0xeb2221c55708f2 0x6c424243ad8db2 0x15422a9c0110842 0xb5c17f459784b6) (w 0x10402180148cc3 0x1a2428046ef808a 0xe042fd46f38822 0xb7c0d684408deb))) (q (q (w 0x1b7a16fc107008a 0x6d423444418b9e 0x9d427f45cf889e 0xd2237bc54b081a) (w 0xdd21a4c3890702 0xe410b46f98642 0xefc0da83c08df7 0x1f40778078877f)) (q (w 0x4c428a800681df 0x4cc31383c48dfb 0x1b741c086fd0946 0xe0430984948c4f) (w 0x98400b80488dfb 0x61c003811f03ca 0x19c31480a9039e 0x184c1f64049808a)))) (q (q (q (w 0xe0431386fd0092 0x12420242618dba 0x98636e826107be 0x1f411a86150dd9) (w 0xfa424b849f0dce 0x61c0e88499092a 0x7c07180a90312 0x46c08e828f002e)) (q (w 0x9840228009000a 0x16c4003411b8dba 0xa3e1fa800684c3 0x46c130c261004a) (w 0x12208dc1ad0dee 0x9541f7462784c2 0x126130804907f6 0x1b9c03e80170dc1))) (q (q (w 0x93c02483e900ce 0x1b740d680450236 0x126c31383f28093 0x1260d686dd0092) (w 0xfcc1f6868907f1 0x73c01283f107be 0x128413886b68237 0x126c2028499092a)) (q (w 0x3e40c3811b070a 0x940bb411b8102 0x5de0cf81cf04c2 0x5dc1f486e701dd) (w 0x29408d811f002e 0x6b40248045000a 0x19c14740498dba 0x1b7402280490152)))))))) (q (q (q (q (q (q (q (w 0x13401440498842 0x1b8c2a440ef8322 0x23c07b865b0322 0x1b0208dc6dd001e) (w 0x1b7408d817781b2 0x23403180a8830f 0x6420c3c18704c3 0x10c08980d901a6)) (q (w 0x10ca1efc1d3051f 0x44c21886b50daa 0xf7c2cc81d30262 0xb7c37780d5012a) (w 0x1b74021803306ee 0x3be08980ee87bf 0x12541e280b303d9 0x74c202849b0932))) (q (q (w 0xf7c046806301de 0xe041bb81870082 0x441f040ef8dba 0xf821efc043030f) (w 0x10840d680ef0236 0x3bc1fa80110092 0x1260248421035a 0x2a40c6804f028d)) (q (w 0x3bc02283de81df 0x6b41f48089033a 0x12436e83e507ea 0x18c02c8028828f) (w 0x114024814706ee 0x72a014c6dd0082 0xa416f828f033a 0x12436e8089008a)))) (q (q (q (w 0x188a014c14706ee 0x19c0bb4059844a 0x22413080a90236 0x1b7402481470052) (w 0x12603a86de8053 0x18e0e88113031d 0x224024819d01de 0x3e435a40758dba)) (q (w 0x10b402d84330237 0x1bbc04a80d5085e 0x1b7401980450086 0x2bc1108286828f) (w 0xf44267827504aa 0x1c20886c50a02 0x4bc0e1842b087e 0x67c038801f023a))) (q (q (w 0xe040a380a901de 0x1d401480730dba 0x1ce12b869480e3 0x1cc23240ef892e) (w 0x3be2cd80ef035a 0x51e20081ad0809 0x1264077c27101dd 0x3bc23341778b36)) (q (w 0x51c0578177035a 0xa403880ef8b36 0x95c2fd407180ea 0x2b41c0859b02ef) (w 0xa4232846708be 0x5de05781768397 0x6b424b84990b36 0xa41c081470396))))) (q (q (q (q (w 0x3e416841cb80ea 0xa3e003842e850f 0x1c1fe42d18a02 0x1c2b542df8822) (w 0x1ad4288437789c2 0x13dc07c8007052e 0xb7c1bb81770b32 0x1b741c0808f05a2)) (q (w 0x5de03880750052 0xe2c1c282030589 0x13cc37984ce85a3 0x1c40408075000e) (w 0x1a2425542df82ee 0x2521bbc6c1096a 0x10c41bb80330daa 0x1b740978131002a))) (q (q (w 0xff40bb81cb0102 0x23c16f842d00ea 0x23c36d407580e2 0x1b7403882df00ea) (w 0x78414c861880e3 0x44075829700eb 0x4740bbc013000a 0xb4216fc0710dba)) (q (w 0x144427984cf05aa 0x4c421f80110a2a 0x3b40c6819f05be 0x2a4027819101f2) (w 0x3bc36e8071011a 0x6b41e240ef8052 0x18ac02442df8782 0x234054804f01de)))) (q (q (q (w 0x44c0e840ef80e2 0x18a089c19f0cba 0x1bdc2db4063811a 0xf7e279801086ef) (w 0x16e02d84cf0021 0x2dc02d807309c9 0x16c1e8801080b7 0x1404008405b87be)) (q (w 0x104019802900b6 0x1b74077807101f2 0x674046811306ee 0x1b7403880ef00c6) (w 0x5dc08c40298396 0x16e03880290dba 0x4436286930a2d 0xddc02d81c3087e))) (q (q (w 0x64c0ce80290286 0x23436e811300c6 0xa60e580ef00e2 0x8fc32b820f04f5) (w 0xd4c0fd82be80b7 0xe840e0406386a2 0xdd402d837880e3 0x1ce15b82fe80b7)) (q (w 0x14ea077c3a10719 0x44e2d2850d0732 0x50e2ed85730935 0x11a20bbc02500f5) (w 0x6c41f281b10d4e 0xf8412c84068383 0x4406786cc8397 0x7ee00380d9001a)))))) (q (q (q (q (q (w 0x1b12107c16f0b62 0xfca11fc50104aa 0x142a15fc25504b2 0xafe15f83fb04ae) (w 0x13ac26f825b07dd 0x70410782bf857e 0x125c12b849a8383 0x7060d581c107d2)) (q (w 0xafa152c1eb0549 0x95c1fc43df82de 0xac08c43e58a0a 0x10ac11f85488233) (w 0x5dc0af804d01b2 0x94062824f00d2 0x6c40d586df0842 0x46408e404d8382))) (q (q (w 0x4061c981008233 0x8441a8823b03ed 0x1b42d9417786ae 0x70604786988363) (w 0x7de0e68111031d 0x18ca108c0d9019d 0xfb6075807580ea 0xfb41f9c2970c65)) (q (w 0x6c405481f7038e 0x7de1088013011a 0x70405481c70dad 0xa4c03a41c1811e) (w 0x5542b180f901d6 0x2740c6818f01b2 0x7040fb81c9038a 0xc6412384c080eb)))) (q (q (q (w 0x15ac04a81eb03b2 0x2341d280cf01aa 0x3840aa83df0b32 0x9403a80290152) (w 0x1d61c481c103ee 0x9403d863102bd 0x91c127825707d6 0x7640ef85e50982)) (q (w 0x3542b5809503d6 0x2341d280cf085e 0x384044808f0b32 0x3ae1c480290152) (w 0x1220e0c1eb054d 0x1d406c80cf0362 0x143c30a80f4838b 0x133c11f80e1027e))) (q (q (w 0x1524215804909e6 0x3c00580f70322 0x3ac03a809d038a 0x3ae1c2863a8017) (w 0x8bc075811b0975 0x12ac23085e50982 0x3542b581ad03b2 0x16640468425019e)) (q (w 0xd3a0e2c081011e 0xa740f2829904c6 0x44431981c983c2 0x9402481790de2) (w 0x2e03a81c50016 0x6fa03ac2ef0ab9 0x8460ca81f7816a 0x14211fc1db0525))))) (q (q (q (q (w 0x442a4405183b2 0xa9e1c786828527 0xeb20fec39103f9 0xcec12343ad8aa6) (w 0xe8e1ce83a2848f 0xeba161c3690585 0x1433343af8852 0x77614a81dc87bf)) (q (w 0x18a000c0cd0001 0x2d434e40638b62 0xa561c785e6819b 0xdba1c7c39d0c99) (w 0xe540a543eb872a 0xe560d7810a8297 0x8121f6c1ab0cf5 0xfe616582cd005e))) (q (q (w 0xb0a149c0d90525 0xd6414a42c385de 0xfee17685f0852b 0xfb2212c339097d) (w 0xe8410a43ed8742 0x118619d864e842b 0x12fe0f582210df5 0x1504146860703dd)) (q (w 0xa64319841e83df 0x8841ee45418606 0x884204454989b6 0x6ac36f45538776) (w 0x78c14d83f88abb 0x1341424573852e 0xa6c17f45a58702 0x16de31985b38532)))) (q (q (q (w 0x107a04fc09f02c1 0x69a2edc1b30b6e 0x6940b781d30182 0x69636c817b0642) (w 0x5ec195849d0c65 0x38403141a78356 0x127404f811c893b 0x69c0b781d3083e)) (q (w 0x1b642ed81b3034a 0x1b40a08162813f 0x27c30486de834b 0x52204fc1ab0db2) (w 0x5ec050815f0022 0xd14362809f0db2 0x157436c816f03a6 0x52619483d6813f))) (q (q (w 0x7d615681f50581 0xb0604f85db07e6 0xa4a194c06d01a1 0x57400c804f077a) (w 0x6608c811d02c2 0x101c21885650749 0x1341c48381008a 0x6940b2809f0bb6)) (q (w 0xb0408c811d0032 0xe042b240198db2 0x10ec280404f8712 0xfd428a850f0a32) (w 0x176c0b280250c66 0x6434782c1013e 0x180200cc6d902f6 0x13434841198712))))))) (q (q (q (q (q (q (w 0xb060e981a6823b 0x140c26f82a50999 0x143c31942a58a7e 0xf5e36c801901c2) (w 0xf5c02785190c65 0xb040b2809f009a 0x13c28a8632809f 0x88c266404f8bb6)) (q (w 0x69c0638223879e 0x8941e442c1809e 0x69c06382c1043e 0x52428342c1809e) (w 0x69c06385db0582 0xa142834149809e 0x2ac1c0804d0bb6 0xa920d3c149009e))) (q (q (w 0xe04142838b0712 0x38406d809f009a 0x13c05586d90032 0x10f200cc1a70292) (w 0x6cc20f404f8bbe 0x3fa00cc019013f 0xbe16682cb005e 0xd420a4c0c10bfd)) (q (w 0x37c06741a7856e 0x6ac24a41b38d9a 0xa9409783c8854b 0x27c00c8225043e) (w 0x126a111c223044b 0x640d58223025e 0x9aa0d5c225013e 0x6ac2d24223845e)))) (q (q (q (w 0xb3410682e0844b 0x3400886c084d7 0xd1a152c0d9000e 0xb0602683890702) (w 0x1c00680110749 0x4420342cb8a1e 0x1464170c007001a 0xac21ebc16f068f)) (q (w 0xf5c2ae43f38dd6 0x1b432f43d78db2 0x6cc00484068877 0x6ca24ec5190022) (w 0x12742d8801101b2 0x127604f83d70db2 0x32112c0ab0449 0x146400645658b62))) (q (q (w 0xf5c24e8565093a 0x9bc1b9843e87af 0xe04279827d04da 0xa6c14e81ab009a) (w 0xa4a0d5c00d0a02 0x3840b182ad052e 0x47415982b50596 0x27c1eb86d902ca)) (q (w 0x140411280a884fb 0x6cc08a82930876 0x36413e816102be 0x6ac00c809f0db2) (w 0xc1c18b84d6822b 0xe2c0f582a30512 0x8b436c815b01b6 0x1741c4824b0492))))) (q (q (q (q (w 0xb0418d804d022a 0x154428141ab87ae 0x1a40d583d307ee 0x64070855d025e) (w 0x13408a86d9013e 0xfdc2a8853e8357 0x1340d582b507a6 0x4bc03483d7068a)) (q (w 0x27c00c80e10aba 0x137a0d5c6d9022a 0x6ac1e583ef0aa2 0x1b6408a8069009a) (w 0x6404f855d025e 0x92c0f584ce8357 0xe24149842b0a1e 0x57408a805d009a))) (q (q (w 0x1b641eb811d02ca 0xa5c006404d8356 0x1342d781f50366 0x454036834505ee) (w 0xf5c08e8165013e 0x32026c1ab0db2 0x1b403783a50a1e 0x13415a86d9022a)) (q (w 0x3406a404d87ae 0x6ac02681f5052e 0xd1408a806d00de 0x13636c82f707ae) (w 0x157409885150019 0x4560268019013e 0x157409885150549 0x4760268019013e)))) (q (q (q (w 0x1140d5c0110861 0x4c428a8115023a 0x13400c809f0aba 0x13612d83488033) (w 0x57a04fc13f065d 0x96408c41158cf2 0x145c18e851c8233 0xc7407a411d8a32)) (q (w 0x3400884070aee 0x35208ec11d000e 0xa5c003800d0022 0x8b6145830c844b) (w 0x57a124c02102c1 0x7e09f8663003e 0xcb2125c29302bd 0xd641844259827e))) (q (q (w 0x1b403783e084b7 0xfd4006818684fb 0x10ca0c3c3f5000e 0x1444008800d000e) (w 0x4400380d08547 0xb06112832e856b 0x4400680070129 0xbec1a84307899e)) (q (w 0xb0a184c1cd06ea 0x57421043178516 0xd2615b8664865b 0x4ec1a4867f0749) (w 0x894196814d067a 0x124c1b080d9019e 0x3442e382a30316 0x44006800701ea)))))) (q (q (q (q (q (w 0xc84112829301b2 0x1674184831b053a 0xd9400c86ca829b 0x1ab420f413b8276) (w 0x171c151813b0613 0x3440cf84230326 0x894149859f01ea 0x440068007019e)) (q (w 0x53406c83450d8a 0x4400380cf065a 0xd14362800d0526 0xc841a8413b81b2) (w 0x3c417782c4829b 0x6d422e42c586d2 0xd942de432d8032 0x108c161854087af))) (q (q (w 0xbe417d82d3033e 0xecc15b83a50516 0x167c0068011000e 0xa8c112829b0526) (w 0xb0c20f42f985ae 0xbe40c584230c66 0xbec15b83a50516 0xa8c06c80d105a6)) (q (w 0x4400383b305ae 0xa6c149859f001a 0x33c18442c3844a 0x364006800701a2) (w 0x62a17cc29b0022 0xc5c21182fb833e 0xbe40838665074a 0x167c1d980d10586)))) (q (q (q (w 0xa4c00880070546 0xb5c11280d9001a 0x4ec0b7829b05a6 0xd0406e85c88587) (w 0xbec21182f9836a 0x3441d2859f01ea 0x5bc210816501a6 0xbee09d80d9044a)) (q (w 0x5142cf82f901e9 0x10840b2817b0613 0xc5e09d822502de 0x12141f0c19f06e9) (w 0x1c14e850f062e 0x108a17dc2c305f6 0xa7428783e10612 0xb0c0b282fb001a))) (q (q (w 0x4ec112816f0842 0xa640e182fe85f7 0x4ec16182fb0022 0x1be417c85168613) (w 0x143c1f084230612 0x59417d8011053a 0x4ec0b784210586 0x8940b781070692)) (q (w 0x4c42db413b8276 0x4ec17dc41f0587 0xd941b084888277 0xc5e1a085228613) (w 0xa3e0068011051d 0x1c1fe80b30029 0x52059c00d0022 0x140414743ef801a))))) (q (q (q (q (w 0x3d600880f4851f 0x5fa21dc0190c09 0x7ac150449d8032 0x2f42f0849a8543) (w 0x8bc2e9453f818a 0x154600c838c8a83 0x157619e834309d1 0x159614e8299069d)) (q (w 0x167617a82ef09a5 0x76c0ec81df075d 0x7ac178821683bf 0xebe1b58268842f) (w 0x7d22d2c2e30719 0x45c00541f581c2 0xc6411c82308b6f 0x7c411981dc8463))) (q (q (w 0xa0c049836f040e 0x24e13a828106e2 0xaaa02cc39100b1 0x19040f341dd861e) (w 0x17bc11382290cda 0x24e0a5809283e3 0x138a0a5c55b0719 0x13842ad834103e2)) (q (w 0x2a2103c465095a 0xd942a8422780ba 0xc6600c83d68467 0xdbe205869f09b9) (w 0x89a162c2030589 0x89e08681530066 0xcda1b8c28d0d5d 0x15741c643d781ba)))) (q (q (q (w 0x15e02b81448aa3 0xfea0a2c2d70601 0x5060a0832f0512 0x4340bf80330ced) (w 0xcc4274417f8032 0xae411483028603 0x2a404081808453 0x1d4084803301b6)) (q (w 0x60607883690032 0x5c415d825f06ad 0xae616982c484bf 0xbfa15dc0390729) (w 0xd7427b417782ee 0x5ac20042c586b6 0x95437284d885a7 0xddc0a183038502))) (q (q (w 0x171e1ac84fa8b7b 0x172619a833b0a6d 0x16f22e9c2f50c15 0x49c2e245bd8156) (w 0x7a60f482ae8bb7 0xf32157c0bd0b79 0xf6c12a80ab0872 0x1aaa157c2af07ba)) (q (w 0x3640088007001a 0x6a40c645bd8526 0xabe06182ae8bbf 0x16ea230c2ef08c1) (w 0x178624d859b0b12 0x177c09f82a70a11 0x66c04e83770bc2 0x126c05580bd081e))))))))) (q (q (q (q (q (q (q (q (w 0xabe157850d0a16 0x17861a1833b08e5 0x14f22e3c35d0b8d 0x66c049453d83d6) (w 0x179e14985de8127 0x85426a45ef8b62 0xbd417982e909a2 0x2f42f782ae842b)) (q (w 0x104414945fb813a 0xd3c14c82928bff 0x17fc0cd83eb0636 0xd742dd840c869f) (w 0x59403b85df069e 0x2f415780ab0bf6 0x103203bc1ad013a 0xf021a7c54b04ea))) (q (q (w 0x1dc06184630dca 0x2f40a180ab069e 0x30c2a4828280ef 0x1dc1bb81430156) (w 0xc2c1a94077817a 0x2742f7430b849e 0xd8c27f43eb82e2 0xfac03b45498a72)) (q (w 0xf1203bc2af017a 0x50c05582af8dd2 0x12a405e840504ea 0x179a03bc0770186) (w 0x1dc28080bd013a 0x69c18782ac80ef 0xa0412a83da87d7 0x154c2af43038606)))) (q (q (q (w 0x171c2a444a98836 0x1864178850e8a93 0x78414c84b7099e 0xadc1f544b7852e) (w 0x1de062807687d7 0x152e1a1833f08d9 0x9622a9c2210c45 0xadc0d383570476)) (q (w 0xfa40d783e28477 0x36400682b484b3 0xfa62b28292856b 0x14aa2afc2250b3d) (w 0xe342b2c36306ce 0x170e17985c28b77 0x14b22e3c69b031d 0x145a2f3c53305ae))) (q (q (w 0xb40c544298852 0x17ee28b80f48bdf 0x17fe11282b50599 0x18060ed82db0cd9) (w 0x135a302c29b0525 0x1012230c4d308c2 0x125424c83c503da 0x181e11286ae83db)) (q (w 0x64c136866b055d 0xabe19086f90c3e 0x17d2304c4b70525 0x16ec27d84f706c2) (w 0x11862f0841f08c2 0xb32313c5910525 0x11843138183044a 0xabe30282af0c12))))) (q (q (q (q (w 0xaea230c4b70569 0x132c1e682bb824e 0x182632484d6896f 0x182415d864907b1) (w 0x11840f6841f096e 0x644076855f0bc2 0x2f403b80ab055e 0x18e2157c0c3013a)) (q (w 0x13bc303850906c6 0xabc266846905ea 0x9fa157c41f00ee 0xe8436f427f849e) (w 0xabe15782bb851e 0xc0e18182710951 0x13f423385db0799 0x118620f83d98606))) (q (q (w 0xba617a82e909a9 0x1262230c4a708c1 0x118625384610606 0x126c2c4812d079d) (w 0x2ac05e80c308c2 0x4b615784a7083e 0x632157c1270d91 0x12a62c884618526)) (q (w 0x79425bc27b0af9 0x18262de858983c6 0x4b403b80bd0142 0x4b617a830680ef) (w 0xecc1d284250865 0x126c0d7844e884b 0x116430a8452889f 0x1da224c44d0892)))) (q (q (q (w 0xad40c840778882 0x88405e836e889b 0x1dc05584c90796 0xdbc1d0849686df) (w 0x1de03b84df00ee 0x1da1b7c5db0a15 0x182c24040778186 0x11f4248834305ea)) (q (w 0xd3c1f6449788ba 0xba426d84d1017a 0xd3e05582f505e6 0x132c27f835f0be9) (w 0x40423b44df8a8a 0xd3c26f83430782 0xd7c17a86388203 0x40428684cd08d2))) (q (q (w 0x4062158143092e 0x8841a7c0bd0b69 0x2ac241847d0786 0x49c1088408892f) (w 0x137e17a83c9017a 0xe341b580b10819 0xf32058c343024e 0x107c1a180b10a8a)) (q (w 0x100409382108163 0x107c05e80b10782 0xcac215849709be 0x14fa058c077083e) (w 0x125c05883cf024e 0x1b1a058c077083e 0x18b4159850303d6 0x142224bc2d70ace)))))) (q (q (q (q (q (w 0x85c28183710632 0x1d428284970436 0x49c0ca84ef0106 0xf3c283840f0072) (w 0xe7c05e84cd08d2 0xdf41bf85710742 0xcac20f81010162 0x85203ac0770856)) (q (w 0xbd426d840904ea 0x40611481ee8163 0x1d20f7c2890a79 0xdbc1e740758186) (w 0x85605580bd07b2 0x2f4200819908cd 0x107c10a84690b0e 0x129c03b842b0656))) (q (q (w 0x126203ac0c300ea 0x88405e84050d3e 0x129210ac0ab092a 0xc6618d83210a82) (w 0x9fc30d84bf093d 0x10142ba82710632 0x128c24a8221017a 0xdfc0a184a7073a)) (q (w 0x2ac1e2821506f6 0x160424d842b083e 0x1dc03a847908be 0x2ac1a740758186) (w 0x1dc1e1847d0442 0x16ac2b642158186 0xc6606184de84ff 0x9fe05580bd04fd)))) (q (q (q (w 0xfb41c6833f07a5 0xf741af80bd06ee 0x2ac13f812b024e 0x1022095c0c30632) (w 0x15b40ca83bb0d92 0x654041849c84ff 0x9fc09383bb079a 0x5840af80db0272)) (q (w 0xc6405580bd0142 0xcac03a821502e2 0xeaa0cac077083e 0xf3427d82210cd2) (w 0x6541b583650996 0x8540b8812b0156 0x107c195842b00ea 0xaba095c0c300ee))) (q (q (w 0xf3c17a819581b6 0x28406184cd02c2 0xcac20f81710256 0x13fa095c07500ee) (w 0x9540cc421586be 0xabe2aa838c84ff 0x2f420481990995 0x12020ccc4d904aa)) (q (w 0x2ac05e80c30606 0xeec13f83cc8633 0x84420d427f87b6 0x2f413f8221086a) (w 0x10ac09583190332 0x66606180770656 0x2ac05e83030799 0x107c0cc81270186))))) (q (q (q (q (w 0x15120ccc12b0856 0x120c26684ef05ea 0x107c09581990b16 0xf3a095c0770656) (w 0x30c2668161032a 0x129c1d081710142 0xcac20f812b06fe 0x7b2095c07500ee)) (q (w 0x126c05580bd0186 0xb5c2ff41958256 0x51432c82088333 0x12820f6c2d7059e) (w 0x3b409081ed01e2 0x36c01c810f021a 0x30c24a8161078a 0xe740b884a30142))) (q (q (w 0x6541bf8143094e 0x1d4095849b08f2 0xe603b832b083e 0x7c118859501a9) (w 0x3b41ca401f827e 0x1de1a180ee80eb 0x30e14982b50315 0x4360ed81d50555)) (q (w 0x1024058819b09b5 0x13dc1b084fa8163 0x8f4318410f8aca 0x158a095c07d00f2) (w 0xfba0a1c18d0116 0x4aa0cac0070022 0x1ac3178161002e 0x341a483a4802f)))) (q (q (q (w 0x1ae0038011044a 0x19b40f382bd06ad 0x1afc07384248257 0x3c00981d70d86) (w 0x76c00481d903aa 0x18440ad807c8027 0xc9c0f3825f03fe 0x16c4336835706a6)) (q (w 0xdac10a407d82e2 0x14d4303853081cf 0x64c0dc85c68337 0x5c415b817683ab) (w 0x59c02f80d682ef 0x53c0a9805f82d2 0x37411881090272 0x13c426e84f5084e))) (q (q (w 0x35e27b81af095e 0x1bdc20680b50125 0x12bc1d080810112 0xfac27c409389fe) (w 0x36c27b80d70b4a 0x5440a9860d02ca 0x63c02e80670272 0xe8404980a9031a)) (q (w 0xd1401d82f5035e 0xc1401982610962 0x35e05a80f28077 0x22404586cf0151) (w 0x5a606b840c82a3 0xec1ad84f702a2 0x13fc01981af0742 0x7b60f983b48077))))))) (q (q (q (q (q (q (w 0x13fc01d85ad09f5 0x6bc240854308ce 0x13da01dc4cb05ea 0x33420681510c7a) (w 0x120427f84fd04aa 0x7fe2ad83a109ba 0xbd40d780330076 0x16b4049403b8996)) (q (w 0x13fc08580ed031e 0xbd40d784810a86 0xe420f803b0996 0x6c0a14093868a) (w 0xa34258808902a2 0x824079840c8413 0x2ec110821709ea 0x3ce27f81af0742))) (q (q (w 0x2240a8803f0285 0xf340b481438962 0x15241ad84f701e6 0xe8426e848109fe) (w 0xec2658093035e 0x63a049c039083e 0x3b424081ff014e 0x132c17a81af0216)) (q (w 0xe420f803b0126 0x53c030805e8077 0x3b40c5813902a6 0x17e0d783430212) (w 0x252030c1af01dd 0x22404580a900ce 0x2d4058408b84c2 0x167423e808b0812)))) (q (q (q (w 0x1dc049c1af05ea 0x102a058c033035e 0x2c421540f381ae 0x54604484608163) (w 0xe840a880d70801 0x6bc058847708d6 0x10ac03b845c8163 0x107c0d780930162)) (q (w 0x102203bc0330072 0x13640458255019a 0xbd42ce84c909b6 0x182058c0ef0117) (w 0x35e019808b0ab6 0x35c23e85d30921 0x6bc1d080770ab6 0x1de01d8039083e))) (q (q (w 0x15da033c0670aed 0x35e28e808f000e 0x63c05480fd00cd 0x14bc13080d704c2) (w 0xd741b3849100cf 0xec01c803300ee 0x1de1ae80608067 0x3cc06bc0890b8d)) (q (w 0x6bc1d080770686 0x4b408540f38126 0x3cc053818f01da 0xbd403b40f3835e) (w 0x35a0a8c46301fb 0x86206bc46305ea 0x35c20080cd048a 0x33623182f5035e))))) (q (q (q (q (w 0x80c23780750d45 0x17842a580cd0402 0x1d623182f502a2 0x1192066c0a70b8d) (w 0x1da03ac0f300ea 0x183203bc55b0116 0x135a045c28d0036 0x9540b5808b0b72)) (q (w 0x12ac23184d109b2 0xbd4179859d0992 0x3b4085855b0742 0x1dc053818d031e) (w 0xe420f81af00ea 0x7a203ac0330076 0x149c2f682190b42 0x80c02f85c301b6))) (q (q (w 0xbd4262851b035e 0x13b423b84db00ce 0x136c17a81af019a 0x107404481d480bf) (w 0xe842e280b50376 0x5ac26d82f5035e 0x1d423b805f0a76 0xcc01d8039083e)) (q (w 0x11f417a85e88067 0x10ac22e84910686 0x107c0d7803b0066 0xee17a80608067) (w 0xe41308605046d 0x63202fc6f90642 0x1be402f80a70c0a 0x19e2c882b480bf)))) (q (q (q (w 0x35203ac59d00c1 0x14c04786b5000e 0x14e0338591031e 0xe8430386490919) (w 0x120422e8343035e 0xbd4157406785ea 0xa84243407788fa 0x81435a86a30512)) (q (w 0xb5c16d80ff0916 0x5d403c408b88fa 0x9c04583790096 0x29404280870926) (w 0x9e247845d0686 0xc410f861d012d 0xe8416b808b0916 0xc612a847d05ea))) (q (q (w 0x9e424381ef07f1 0x9c01883790416 0x6bc1d0801305ea 0x11741a1847d091e) (w 0x9c1b1848c804f 0x100c1e180770076 0x5ac03880b50176 0x11f42408067091e)) (q (w 0x163c215845d0686 0x107c0d783a10066 0x99c2b540278072 0x1bdc00b85990766) (w 0x63c0408089011e 0x152406d810901da 0x1a42ce801f02c2 0x7e0b88065035e)))))) (q (q (q (q (q (w 0x1a40b885b10495 0xba411d84d08063 0x1ad2019c2f505e6 0x224047801701aa) (w 0xcc08480ed031e 0x1a40b0815f01b6 0x6bc0b88065003e 0x63c2e680a8803f)) (q (w 0x172418084ea8067 0xcbc14b85bc8097 0x29c0584067827e 0x1a4096803280e3) (w 0x19c2a481af00e2 0x1a4033804b00d2 0x16442de401f803e 0xe420f8069003e))) (q (q (w 0x188200fc0270846 0xd0c2b0402785b2 0x14a427384d509f2 0x4a40d783a108e2) (w 0x7c40ed83488067 0x157410383ca80cf 0x19c2a540718686 0x1c423283c10bc2)) (q (w 0x48401985b300ea 0xd9c2974033824e 0xcc033c2c509fe 0x43c2a884708067) (w 0xd241d484e280ef 0x1e626e84e90406 0x43c045c59d0719 0xc1c15180790bc2)))) (q (q (q (w 0x8fc08780ed00ee 0xe84019805f0ce6 0x107c2ce8129035e 0x1554038838c8067) (w 0xe84019845d0916 0x49c0948121035e 0xce20f859d003e 0x1d202fc3a10295)) (q (w 0x17ba03ac0670ab6 0x1d42c880778526 0xcc2ad82af083e 0x107c0d783a10b3a) (w 0x13e41a185e88067 0xba4238853509ce 0x186203ac129035e 0x1cc114818f0592))) (q (q (w 0xf2426880a7056e 0xbd417980930956 0xf0415b810080f3 0x18403885e10a96) (w 0x24e03a81270242 0x24c232807101dd 0x4840d7807500f2 0xd7427c4075824e)) (q (w 0x16cc06140798a6a 0x4a4090807500f2 0xba403c838c80eb 0x156c09481af0742) (w 0x156c01d84ca80f3 0xa3414982388077 0xc740dc858c8127 0x79c04984d70da2))))) (q (q (q (q (w 0x9bc12a80270452 0x136c26c83c909a2 0xbd417984c90956 0x1e42d981270742) (w 0x24c0f340978242 0xec04b805e8127 0x2d4301403b835e 0xf340a18255081a)) (q (w 0xe8427f84dd09fa 0x16cc114809280bf 0x2341184093804e 0x62c0c682ff0592) (w 0xf5c1a581390566 0x5ac12a80930a4e 0x13b423b83dd0a76 0x15240ef805f06ba))) (q (q (w 0x1d42ad80790076 0x7c09381210742 0xee0198039083e 0xea02fc2e900c1) (w 0x16a01dc03300a6 0x19840a282d703f2 0x120403880fd0922 0x117423d848b08fa)) (q (w 0x484019803b090a 0x107c00f81270252 0x4a428a85bc8067 0x1c074403b80d2) (w 0x16cc0b8817702c2 0x16cc03485bc80a7 0x90c03d405b8242 0x5c4336812b06a6)))) (q (q (q (w 0x7c02d803a80e3 0x89a00fc033083e 0x1ad2019c1090ba2 0xee00682b5044a) (w 0xb141ae805b89e6 0x4b41c64075887e 0x103203cc1af0742 0x1d403c407b83ee)) (q (w 0xb4c20d4075883e 0x119c0b584fc80f3 0x1e603c81ba8127 0x10ac04bc3430841) (w 0x138c1a08464814b 0x29403a40a78a96 0x6bc1d0807a80eb 0x10641f4855e80f7))) (q (q (w 0xe840cd86a9016a 0x2c61b1836d035e 0x18dc05a8613082d 0xe8418380b1049e) (w 0x18041b940c380be 0x106405883210d5e 0x30c1368271082a 0x162402f836706c6)) (q (w 0x17e0d0819300f6 0xe840fb83a100f1 0x64c02f8079835e 0x167c212405f8342) (w 0x340038011053e 0x1ac01d82250526 0x16240d783a100d7 0x64c03c407b8342)))))))) (q (q (q (q (q (q (q (w 0x107c02f807b0342 0xec40b383a680bf 0x944141821d037a 0x10dc23883a104a6) (w 0x105c05a84bd0a26 0x2d40d783a10502 0x139c26a854f082e 0x1e609281230252)) (q (w 0x4842d981af00d5 0x103404985be80f7 0x6840c981af0742 0x1c00883fc8127) (w 0x4842d980b1801a 0xa0412a82e08187 0x24c06180b504e2 0x68409085b30742))) (q (q (w 0x102c2c185be8127 0x17c03c807b0126 0x107c0d783a10342 0x1d400f84230326) (w 0x182c279405f814a 0x1a42de843f025a 0x17c20f81af0742 0x684034860880eb)) (q (w 0x108c02f801f00ea 0x138c19d8522803f 0x6bc0df40758a4a 0xc42d385bc80f3) (w 0x7e00f805f00d2 0x6aa018c1710495 0xc4a02fc00d000e 0x155203dc31100ae)))) (q (q (q (w 0x4b4030836b00b6 0x16e00f817b083e 0x17841e0801303e1 0x4e2d98343014e) (w 0x16cc00980690061 0xd3411a83108063 0xc840a683ab0c8e 0x14c4290806902e2)) (q (w 0xcfc1a1803108e2 0x20c20d40318676 0x1861368277075e 0xc9403082b906e5) (w 0x172a030c4d90406 0x18429685e70416 0xb740f3832509fa 0x130c29983db0452))) (q (q (w 0xc42d385590096 0x48419a817b035e 0xaaa018c1270252 0xf7c15b83b50bba) (w 0x14a030c075047e 0x5c40b080e90012 0xd5c2ee81dc80a7 0x14c15b8645034e)) (q (w 0x1a40b8815f00c2 0x3c0eb86c280a7 0x1cc1e9408383b6 0x20c03882d9004e) (w 0x16cc009806900a6 0x342184013867e 0x14840b886470c8a 0x4c28a84710a62))))) (q (q (q (q (w 0xcec19f8343035e 0xc409381290242 0x7c02d817b0856 0x4e01c83a1083e) (w 0x17e401f8141080d 0x80c1d780810152 0x1a426c84fd01e2 0x9c01d852c804f)) (q (w 0x12c27e83db04de 0x4c2ad857f0b4e 0xc409383350706 0x107c00f805b0856) (w 0x1aa009c0390742 0xc42013c34308d6 0xeac0d38235084e 0x5c403083210c8e))) (q (q (w 0x9c0b885b10332 0x9e0bd81af0742 0x3c410182c700f5 0x118c190837108de) (w 0x5ec05385e108ce 0xc61a18383070e 0x17fa029c1810a55 0x58403e82db0b62)) (q (w 0xe1c02984c102e2 0xaa4188405380d2 0x5341d58063046a 0x58402983210c8e) (w 0x9c018806902e2 0x65c0bf40278676 0x14e06d85270063 0x10f2018c0310a71)))) (q (q (q (w 0xd4c1a8825d0552 0x14bc10681e680c3 0x4240cb80ed098e 0xc8c0d7818102fe) (w 0x97c0188061061e 0x57c06d813900a6 0x1a40b885b102c2 0xe0c1c38027012e)) (q (w 0xb82013c33b067e 0x4c01383350b4e 0xe420f801f0856 0xba009c28f00b6) (w 0xadc0f6401f85ae 0xc619d822c804f 0x1b7a01cc32100f5 0x7cc34040138026))) (q (q (w 0x16e19a838e80a7 0x11b2030c0c5039d 0x11ca031c33d0672 0x107a031c063062e) (w 0x14aa035c0630116 0x1c6184848d06d2 0x17c2039c10f00d5 0xa2c26a807b86f6)) (q (w 0x122c27c839d01e2 0x67c030407d873a 0x1484294807d00c3 0xe742ce813b0a62) (w 0xe6403d84d880fb 0xe641db84fd0516 0x904296853700c2 0x1674009839900fa)))))) (q (q (q (q (q (w 0x120a03dc073083e 0x17c4266406180c2 0x18427780f10516 0x1ec28285090a06) (w 0x1674009807306f6 0x1c41c64061883e 0x123a038c0630b3a 0xa3a039c53705f2)) (q (w 0x11d412080730732 0x5940b983c700e2 0x18620f801300c2 0x14ba039c68d0ce1) (w 0x184035835906c2 0x3142ea803280d7 0xd6c10182690102 0x106406e827509f6))) (q (q (w 0x148c26b852b0a72 0x1c4064806b08e6 0x18c20f859d0026 0xb4339403380c2) (w 0x1adc27d402d833a 0x106413a844d0102 0xd6c0a78139005a 0x145c295853901ba)) (q (w 0x1ac239852309ae 0x4c019816500e2 0xb60308063083e 0xb4282864f0a11) (w 0xb6031841f0b3a 0x37414586b900e5 0x149c29c852f0067 0x18c2ce839308ee)))) (q (q (q (w 0x140a035c11302e6 0x141423485090066 0xb4089817300d6 0x1674009806300c2) (w 0x9c4312402d883e 0x167432782a28067 0xcf42324061883e 0x13ea030c0610bc2)) (q (w 0x184239855d0b76 0x14b2030c41f0b3a 0x18e29785290276 0x1ae0a48173068d) (w 0x105c2a786250915 0x123c019841a80e3 0xe7403580710276 0x14a019c0130732))) (q (q (w 0xa7c26381130b42 0x1362029c393073a 0xcc10184d50276 0xe641ce801300a6) (w 0xe4c031802d047e 0x4c030839d0732 0x13f409d84f88067 0xcc1cc839d00a6)) (q (w 0x4c11f802d00c2 0xe4401385068067 0xa3a013c50d0226 0xf1c02940338066) (w 0x8fc016803300c2 0xf1c01340538026 0x1840198053096a 0x9e009823f005a))))) (q (q (q (q (w 0xb614980110461 0xc8412e82250879 0x4c0a581730756 0x1554013841f0b3a) (w 0x14e09d83468067 0x8940298039072d 0x9c00980330732 0xb2019c013078e)) (q (w 0x5cc2d8802d844a 0x16742ad82ae8073 0x4c0138039083e 0x1861c9843e80a7) (w 0x14d2029c03300a6 0x18fa031c39d0726 0x7840f182990456 0x74403b813500d7))) (q (q (w 0x1b9400a4071833a 0x1c006830704ea 0x4d405880b30022 0x5cc2d8843f0cde) (w 0xb0200ac01300e2 0x1ce2d980718526 0x894197806b0525 0x52039c073026a)) (q (w 0x4c039843f0726 0xcc0138013018a 0xe40a5401580a6 0x4c031859d00ce) (w 0xcc00a8027083e 0x4e418f4015851e 0xa8c21180f102fa 0x5b40e781930aaa)))) (q (q (q (w 0x4c00a841f018a 0xce065807e804f 0x194201cc06b03f5 0x16f2029c16d018a) (w 0xcc03483c700d6 0x4c00a803382da 0xf41de4063804e 0x5c0af81850526)) (q (w 0x3140348053039e 0x5e0b680c900ca 0x4c00a802700c6 0x9e196841e802b) (w 0x14e062803d8052 0x9400c848503f5 0x18c00b803300c7 0x4e009801500a6))) (q (q (w 0xec112829b005d 0x5e073856e802b 0x4c017c5730075 0xce1ae84f28027) (w 0x17a029c0110da5 0x12c1c6405f8a2a 0x14e27980528097 0xec01685650095)) (q (w 0x9b402f857d0276 0x95c1428281043e 0x4c0c380530856 0x108a01dc307020e) (w 0xea025c019078e 0x65201dc04b025a 0xcd42a2404b87a2 0xd1c21580530846))))))) (q (q (q (q (q (q (w 0x12a2031c12d02de 0x68c03180658112 0x61c05780b080c7 0x18c039c58900cf) (w 0x18e01d81070026 0x18c0a4858903f5 0x68c032842280c7 0xec031801900e6)) (q (w 0xee36f81070026 0xa9a031c13500bd 0x5401c406586ee 0x73c0e9819d00c6) (w 0x10fa01cc2f70182 0x4c15f80530bfa 0xfda031c20f020e 0x169c1c7407384ae))) (q (q (w 0xe40fd830700be 0x18c05585788073 0x41c10780170072 0xa5403880f48073) (w 0x10fc1a3859d00d6 0x1de0838135002a 0xc1c1a3805b00bd 0x74403b805b8856)) (q (w 0x17ea03bc0170156 0x1c42ce807b852a 0x41c00a843f068e 0x1dc0e1805b0b66) (w 0x18c00b820f0072 0x27c17a807a802b 0x10fc1128307068e 0x61c0578410802f)))) (q (q (q (w 0x16e0ce803980ce 0x5600a820f002d 0x78c14d83f900d5 0x57c09b8293044a) (w 0x73c0e680a1018e 0xac01f857a802f 0x7840f181e507a2 0x55c09e82930152)) (q (w 0x2dc044862b031e 0x2ac0c380d90072 0x18c211805b002e 0x5400c81070026) (w 0xa4a00ac03b0dbe 0x68c13d40178d8a 0xe61f284e48057 0xee1f3825708fd))) (q (q (w 0x5201fc275054d 0x1a413e4015836e 0x18e0d0842280b7 0xc2033c36707f5) (w 0x1bc194403186c2 0x1c616a850480d7 0x142c28480650a19 0x4406783f280cb)) (q (w 0x1e06c8007001a 0x96a008c13d01a5 0x134203bc31d0516 0x4440c5407b85da) (w 0x1fe149807d82ba 0xf9a041c06d0ce9 0x342045c4790172 0x24e0c7818d027a))))) (q (q (q (q (w 0x25e07c813d0321 0x27e046808f080d 0x147a049c6990125 0xbc4269407b80f6) (w 0x47a03dc07b05d6 0x2b420640a5856a 0x1c428340a787e2 0x132c10f84f880e3)) (q (w 0xa5c14c86648163 0xa3c1cc83468167 0x30e05d86e4816f 0x17ca064c0f701a1) (w 0x9cc31240cb86ce 0x8e0118248819b 0x32a066c2030199 0x23c35240d784e6))) (q (q (w 0x39e117824c81b3 0x57c06f813d019d 0x38c00540cf82c2 0x3a606f800a81c7) (w 0x1862077c26d04c9 0x1fc0e640f1821a 0x3ce071811e80ff 0x29207ac16b0735)) (q (w 0x6c2d440fd808a 0x1ae07b806a8037 0x17ec029c36300a5 0x8bc185868681ff) (w 0x17409c833b085a 0x4fc09e83b302ae 0x40609f80ff003a 0x402073c1eb01cd)))) (q (q (q (w 0x6bc36f410180de 0x96422786970213 0x40600681008217 0x79414c826306a9) (w 0x55c08081e1053a 0x32c219410180d2 0x67c31340cb845e 0x44c00a828e821b)) (q (w 0x1642794111821a 0x4bc02f85010096 0x44420f843f00fe 0x7340e780ab021a) (w 0xa3c00a841e80b3 0x44c0e680590262 0x540324059821a 0x434089813f00cb))) (q (q (w 0xb0c20f819d0326 0x143c03b82a280ff 0x5c0fa826b0662 0xa4c21f85fb044a) (w 0x107a03bc13f0272 0x67403f807700ca 0x4fc02c81930306 0xb3202cc10d0226)) (q (w 0x1de288806581f2 0x4740c383310b81 0x5b42fd828f068e 0x4fc089805902ca) (w 0x5bc00b4059821a 0x5200bc059068a 0xfc20840598732 0x17dc2fd8193033a)))))) (q (q (q (w 0xa6c1f0851d052e 0x73201fc519053a 0x54228803f00fa 0x7ec28c85010732) (w 0x16ca01fc20f002e 0x1342a3407d8262 0x15a4287807d0a2a 0x4742a4841f0662)) (q (w 0xf841cc80150bf6 0x146428083f50bee 0xa5c14e82990536 0xfc0b68165041e) (w 0xad40e1818a802b 0x16420f404d8c66 0x13402cc28f068e 0x5c107803f002a))) (q (q (w 0xdd40168314802b 0x70c0fd40178b22 0x5c0d185890c66 0x12c2cb8186802f) (w 0x4c4097816d00be 0x5c14d863303f6 0x10ec2114017868e 0xb2c19982e5087e)) (w 0xbec112805f03ea 0x107c00b8347083e 0x83c1478107002a 0xac20f00b2)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425616307353245215308726278),(3,15504015586),(5,56523739179593322934091839),(6,1867915),(8,7158178974346951868550),(9,1425561),(10,1581239),(12,516155),(13,8523413676186657964167),(14,100615448510550),(15,9335137998015013798062),(17,109413756493959),(18,12416393279),(19,102266796621887),(20,102816552321087),(21,9335047913376606331069),(22,1990884),(23,235),(24,4243233078744013488178),(25,15368953979),(28,128653061865561),(29,837753100084912186),(30,100067236380735),(36,12886392895),(39,134156727894237),(40,116009685147786),(41,1007731),(43,116010960470195),(45,100615448510488),(47,1966192),(48,16912490593),(49,139100905775162),(50,1062978719843836079),(51,481939042305957930),(53,7158178974346683703447),(56,1080992561818869856),(57,8486186877131357364311),(58,16242229367),(59,8707894651362940936298),(60,4722659249833994739744),(61,15705358447),(65,102816619479187),(69,7084387477404552478753),(73,58639839069354977142194310),(74,80273610948686),(75,8670811988390866796691),(79,1116995522328051832),(82,125356070977678),(83,702645110793838625),(88,131947905630289),(89,127008962429102),(91,2031745),(97,4722803382616337162257),(100,7158178969948368552070),(101,4746445367458847232324928822501455),(102,4612167953620597694493),(103,58639802162356030840946826),(104,873792345753075846),(105,873796743799586950),(106,124804368777350),(107,4612167953620799184925),(108,129205167079563),(113,69822365953250156289835071),(115,35667554893689309088047126),(116,56524034363536645691654207),(117,3948013104425213616154),(119,995362593965752394),(120,127558852821192),(121,69822365953251805557276735),(122,4464404833902378016800),(125,129204361674891),(126,125356070977671),(127,1982587),(128,1121499123834839191),(129,8633913992245169733770),(132,12885418031),(133,864786796168028223),(135,16242262139),(138,463045192032726535539801505838),(140,36573806464478319221088278),(141,1058470169796796554),(157,139104932995265),(163,864791194482761756),(195,1245208),(210,133602945056915),(216,102816686727315),(217,7158165463547801387146),(224,292188609947429303471884066854),(226,58035339212007522171928639),(228,16711983256),(229,74959009283906837427200087),(254,563012083009683516),(265,3948067152569081397327),(273,4501523517975896342554),(274,227),(280,133605830836370),(281,576525631207882811),(287,16242262243),(291,517963990832963654),(323,1058470170803527855),(327,96),(328,16242229475),(329,1867955),(338,15302254734),(346,1867947),(349,1572993),(357,1884262),(360,3984978655114472972330),(367,864791193677455376),(387,78),(405,105565599940671),(411,544971292731129894),(443,16912711773),(465,508960090381475872),(466,1035908187906162790),(470,12483739711),(473,1089951383434608754),(479,819750799357239312),(483,16980123835),(505,127008760971398),(508,129758144512204),(510,702641815480746012),(527,1425454),(528,1490998),(529,1523770),(531,15705358563),(532,15369650290),(533,86),(534,80273610948698),(535,80273610948704),(537,1053922586415644778),(540,563003285842886688),(542,134156727894228),(543,2064508),(544,12886327359),(545,105565600006207),(546,105565331505215),(547,783706608773414958),(548,8929260055253136105518),(551,105564793995327),(555,9298280542513307254996),(557,9150368735829206351897),(560,125356943564954),(585,837749804301860922),(603,1139536614034866332),(678,1058448728514674830),(681,38690238350585757914365969),(682,15704998011),(683,102266795728959),(688,4722897966455654572094),(689,8965991420966902775942),(692,1044962122311065775),(693,80273610948694),(697,1925349),(700,9298028310144627245212),(702,16980418780),(706,1040432131183337622),(712,16980418748),(713,16309330098),(716,102814740168794),(717,105565330866239),(721,1139547611231748312),(724,1040432130981970062),(727,15503745190),(729,16175112368),(731,56523739197617067829280831),(743,100067235856447),(747,1094477526070509718),(748,1094477526070542490),(751,9298023807094353002650),(753,4722803382616873762841),(754,1094498968359362743),(757,100063276326966),(763,1099011914909311159),(765,1982578),(775,4722803382616941142041),(779,4722803382616874033177),(783,1139547611231781084),(785,4722929486155488034848),(793,15302262959),(794,4612167954171159003215),(801,124806851911818),(805,824254399454986286),(809,517964540790063178),(810,436899747295928349),(817,1094477526137757862),(826,842273746773524627),(830,76473745663678468708729019),(834,6604483882421463040082),(835,517963990832963606),(837,4501523518525920698442),(848,1058448728716075162),(856,1058449279075868826),(857,1085463728604979342),(861,453136230334535913870138818642),(862,873796744135131270),(866,15369437304),(874,34156102417216049057505294),(879,1572928),(882,4722803382616336891921),(890,3579078226248483471389),(892,1139547611231781052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2071452,get4 s2071452 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2071452 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xa0200bc22f0061 0x38c2a6403b8076 0x1a1a01fc09b0132 0x1532025c10108b6) (w 0x4040b0404d81d2 0x17642c982b480b3 0x7642f2407d827e 0x57203fc0d101aa)) (q (w 0x1ac2ec405980b2 0x266168830680d7 0xc1a068c6d5060d 0x3ac18340e38232) (w 0x22e045848281d3 0xa4418681390b09 0x1212075c3050512 0x19a080c4f306d6))) (q (q (w 0x95c1e5410d81da 0xf3c13a83930502 0x44605580c50772 0xa42b083430795) (w 0xf041e781110726 0x3341e14111802a 0x158c35040cd8222 0xa6414981628223)) (q (w 0x3fc2fb81008227 0x1f207fc297053a 0x4fc2f2823100aa 0x46637283ba80ab) (w 0x476036806f07f9 0xb2039c0730a05 0x6b4239812388d6 0x15422c41258dbe)))) (q (q (q (w 0x6a093c1090656 0xa6407083f3056a 0x894093801b8ad2 0x840894125824a) (w 0x8615882ad07e6 0x112c117863508a9 0x177a089c3ff04e6 0x49e06c8447011a)) (q (w 0x8407281550226 0xdb4092801b0656 0x452010c3070212 0xa4c06c41158c96) (w 0x45622880e5022a 0x8e158802307e5 0x8401181150225 0x49400d832b060e))) (q (q (w 0x1a140af40218212 0x3940aa81268047 0x8c35d832b0212 0x8fc144838906ba) (w 0xc14010844b045e 0x8e092810906da 0x192c1f1804b01b1 0x112c011805d00d2)) (q (w 0x8411f81090656 0x3aa011c125060a 0xe241ae842b045e 0xc1411f80fb0c86) (w 0x494010802301c2 0x28c05080f28043 0x1a2c215402381f2 0x9cc011846f0406))))) (q (q (q (q (w 0x110c0148445028e 0xc1c1ae81250042 0xb7a010c6df035a 0x2ac05f859b0aa6) (w 0xe04221804b8052 0x6a051c021060e 0x11406940d9847e 0x1a8404b80fb0a9a)) (q (w 0x36403585d6812f 0x3842d78089012e 0x354022810280d7 0x10c08685a8812f) (w 0x69400d8289012e 0x384183848901b2 0xa3400d40978032 0x8bc32180ea81a7))) (q (q (w 0x3ec069848d0036 0x384035842b012e 0x183a00dc3890032 0x25e1c0844f0216) (w 0x4c08483e30dbe 0x28c010835d0036 0x113c03584828037 0x84051801b04de)) (q (w 0x37c07e401b8032 0x121404380850926 0x37c05240218032 0xf0a035c4850926) (w 0x2ac05f84830aa6 0xe04035806d0152 0x1ae0108019060e 0xc1c1c0826f0185)))) (q (q (q (w 0x1ac02083c30906 0x10636f85570032 0x1ae05580bd0075 0x2a4034808b0075) (w 0x10c241826f00d6 0x642ab80210082 0x2a010c6df0702 0xc0c8811f02b6)) (q (w 0x22401dc0f70086 0x10bc13786168083 0x1b4037805b003a 0x32c183406b8702) (w 0x2940e48178810b 0x37c02281b3004a 0x642002c0050012 0x4f433a80878b6e))) (q (q (w 0x10bc13780848117 0x14045856b0766 0x1ac03e82910236 0x22400d86df0082) (w 0xe0402540418042 0x860208021060e 0x712020c0d7060d 0x102025c16301be)) (q (w 0x15421983b3045e 0x1b4321801d0236 0x6a4049404180de 0x3e037800f011e) (w 0xdb400780410239 0x5c219400f8042 0x4f41d2856b0766 0x46c2ef80178272)))))) (q (q (q (q (q (w 0x12a020c07d0522 0x3542eb811b002e 0x6c020808d038a 0x14007836d0042) (w 0x5e047803a801f 0x6b4091400f801e 0x17ac32940418dbe 0x80c36f81ad08e6)) (q (w 0xa4408d846f060e 0x1b7c0d6801b0082 0x84007814704e6 0x3dc005811e8037) (w 0x28400d80030086 0x108a007c00f0052 0x3e007801b8032 0x25c007826f089d))) (q (q (w 0x424007801307c6 0x1b941df400f8dbe 0x30406385cf06ee 0xdb41c0803d0156) (w 0x4e0078015060e 0x861c080af0bc5 0x15e2011c0230051 0x841f38025018a)) (q (w 0x9bc007836d0032 0x71c319403d8122 0x10401f818e8083 0xf401480f90ae6) (w 0xf6009800f002a 0xa4062802107ed 0x5400c803d090e 0x86215826f001e)))) (q (q (q (w 0xa406080230825 0x4c007801b002a 0x76c08840218042 0x11408d82910136) (w 0xa42b982a50086 0x54010829f0036 0x1ac2010c013001e 0xa942b9809b0082)) (q (w 0x120c00a80290ae6 0x4c00780190042 0x8e00a83ac8043 0x11c134403d801e) (w 0xdc01a800104ca 0x7f40688099020a 0x1c41e784b30406 0x41c00c835d0a0a))) (q (q (w 0x3041bb80210026 0xa418380c705ee 0x3c1b68015007a 0x3041bb80ab0746) (w 0x5401e8029060e 0xf52000c00f06da 0x31c0108307019a 0x3c00a803d0052)) (q (w 0x2ac18383810dca 0xf401480c106ee 0x464007836d002a 0x31c05583070702) (w 0xf401480c106ee 0x86007836d002a 0x141c28081310c65 0x3c00980010042))))) (q (q (q (q (w 0x3e1c986228003 0xa1a001c0030009 0xa3a002c1db03ae 0x4ec05b401380c2) (w 0xa3a009c2bb0026 0x4e009805f073a 0x4c1194021871a 0xde0098284806b)) (q (w 0xa4201ec13f0bf5 0xc1422b403f860a 0x17e2f285fa808f 0x17ea030c61f0bf5) (w 0x19f42fd406b8bae 0x21621e85fa80e3 0x17ea045c5f70bf5 0x1be42fd40918cc6))) (q (q (w 0x25e18284488127 0x1d2009c01300f1 0xb42fd4075860a 0x1e62d185fa805b) (w 0x17ea027c04f0bf5 0x1f42fd407f80fe 0x266182810e80fb 0x17ea04dc5930bf5)) (q (w 0x6942fd405580aa 0x28e0d686de8143 0x296233800108ed 0x107a01bc03709dd) (w 0x2e40c340a985de 0x78414c80f08157 0x2960da80a4815f 0x16a2057c225015d)))) (q (q (q (w 0x1a05bc5850312 0x252003c0af044a 0x166411184330406 0x25604c8081011a) (w 0x133c1fc82130a21 0x13cc14d81e3052e 0x10fc00084f2815f 0x1474077857c817b)) (q (w 0x13cc000822f0406 0x22c032842b0a22 0xc1c0248441090a 0xa7414b8019070a) (w 0x6601080018536 0x1c406e83370a31 0x147409c841f0596 0x26c032846b0166))) (q (q (w 0x14c08080ff06ba 0x7940f1829709e6 0x1042024c6df0536 0x18c127826d0caa) (w 0xa64049807900c2 0x26428086df0536 0x14441ad851d06d2 0x2d407a40538092)) (q (w 0x40c980630822 0xd6c28e83690a02 0x1b7c28c846b0a22 0x26402985550116) (w 0x164414b8049053a 0x124288835b0a3a 0xce019843e8003 0xf42000c0010031))))))) (q (q (q (q (q (q (w 0x86c099800f0176 0xa6c14c82fd0b66 0x13cc21f85010dbe 0x107c17a84ce801f) (w 0x93c05584388033 0x1464362804702e2 0x419e833108d6 0x1b7c14c81e50032)) (q (w 0x3c279843f0a02 0x79414e8297010a 0x26c02b8428801f 0xfd405c8012808f) (w 0x11ac28c86c502e2 0x484000833d0662 0x140436f841f0b66 0x4e099822a8003))) (q (q (w 0x78400082fd0b66 0x614d829903c6 0x3c00081930b21 0x402783728003) (w 0x3c14d829d052e 0x1260d084b68003 0xa5c00f80a90a21 0xbf40f181e10026)) (q (w 0x42d9829b0532 0x1241ba4001801e 0xa6c0f281e3053a 0x2ba000c001001e) (w 0x1c16584cf043e 0x138400085150a02 0x11ac1a184e08003 0x1644015857c801f)))) (q (q (q (w 0x4e00081e503c6 0xb8c03b401f8066 0x6614d82970032 0x145400c801f0041) (w 0x4e00980bc8033 0x3e0008015001d 0x4e00780130031 0x11c26782e70069)) (q (w 0x14540078013090a 0x8aa007c001002a 0x78417e85b3026a 0x3c14d829903c6) (w 0x3600680018002 0xb2007c0010525 0x423040138002 0x600080408033))) (q (q (w 0xa4000809d0031 0x107a000c0150046 0xf1c00a8001014a 0x600a8001004e) (w 0x110200ac22f01d1 0x8bc25840198002 0x4e401e84330062 0x2425684b9000a)) (q (w 0x1c00b80cf02be 0x1600d80190362 0xe9421981c100bd 0xe2c1c48051003a) (w 0x36c03781b1060e 0x6c00c86a1084e 0x34003800502b6 0x8bc07484ba8013))))) (q (q (q (q (w 0x740d9811b00be 0x23c2cc864300a2 0x640d880090102 0x26002806f0036) (w 0x7402d80e30749 0x6c4003808f013e 0x164002806f00ba 0x12c2006c0090036)) (q (w 0x1af400e81cb0d0e 0x1a4037805d0362 0x6c0488059000a 0x3401d800902ba) (w 0x152002c0190036 0x1bc321859901ce 0x23c183838900ba 0x23c04a40098036))) (q (q (w 0x9401c400d8036 0x20400a8247000a 0xa7c01f811b03d6 0x56183801b011e) (w 0x941f8825709dd 0x1acc1e6401f800a 0x13bc18382210162 0x7c06f8045006e)) (q (w 0x46c0068015014e 0x1401286df007e 0x400d8089011e 0xf4025400d853e) (w 0x6c0008009001a 0x1c22940098032 0x3600480010212 0x104c05686f50a05)))) (q (q (q (w 0x11405b83f709ea 0x1401286df00de 0x56000801b0112 0x23404780070749) (w 0x2dc039401f8036 0x7c0378045002a 0x14012801b001a 0x43408f40098012)) (q (w 0x1394271828b060e 0x37c02680b700d6 0x15ac00e84dd008a 0x23c04680090896) (w 0x26000801b0212 0x15aa001c0010005 0x5c005800d8cea 0x42422580030036))) (q (q (w 0x3240c8400b8002 0x6c005806d02ae 0x112c00184ad0012 0x2e00080050212) (w 0x10c00e80030019 0x6c084844b0016 0x240c8400d8002 0x12b400580430022)) (q (w 0x42422580030036 0x45c00640118002 0x424225800b0022 0x28403f400b8002) (w 0x3600d80f70006 0xe9414580670859 0x20c07683070866 0x3e407b8003000e)))))) (q (q (w 0x1f2006c00d0036 0x2c004801b012e 0x1c08580010212 0x3400280250002) (w 0x2c00781908017 0x21a005c0090036 0x2c0ac81550006 0x64004801b000a)) (q (w 0x8400080a30842 0xbc04c807500f6 0x13000e 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h79 h84 h86 h90 h95 h109 h111 h123 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2071452 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1852,Z3944,(R (R u1 Z18 1) u2 2)⟩,⟨Z618,(R (R Z2458 u47 47) u176 176),(R Z4055 u109 109),Z618⟩,⟨(R Z1072 u86 86),(R (R Z2909 u119 119) u128 128),(R Z4134 u112 112),(R Z1072 u86 86)⟩,⟨(R Z1473 u157 157),(R u63 Z3236 63),(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨(R u65 Z129 65),Z2020,Z3984,(R u65 Z129 65)⟩,⟨(R u111 (R u79 Z757 79) 111),(R Z2615 u179 179),Z4074,(R u111 (R u79 Z757 79) 111)⟩,⟨Z1182,Z2992,Z4154,Z1182⟩,⟨Z1536,(R u63 Z3274 63),Z1536,Z1536⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z2161 98),Z4017,(R u79 Z334 79)⟩,⟨(R u79 Z806 79),(R Z2699 u84 84),Z4098,(R u79 Z806 79)⟩,⟨Z1277,(R u63 Z3036 63),Z1277,Z1277⟩,⟨(R Z1631 u160 160),Z3901,(R Z1631 u160 160),(R Z1631 u160 160)⟩⟩,⟨⟨Z532,(R (R Z2270 u107 107) u112 112),Z4037,Z532⟩,⟨Z961,(R Z2805 u86 86),(R Z4117 u107 107),Z961⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z3135 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1737 98),Z3921,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1932 98),(R Z3949 u103 103),(R u65 Z27 65)⟩,⟨(R u79 Z647 79),Z2488,Z4060,(R u79 Z647 79)⟩,⟨(R Z1151 u151 151),(R Z2934 u185 185),(R Z4138 u112 112),(R Z1151 u151 151)⟩,⟨Z1490,(R u63 Z3243 63),Z1490,Z1490⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z2056,(R Z3994 u103 103),(R (R Z190 u66 66) u84 84)⟩,⟨(R (R u79 Z771 79) u95 95),Z2624,Z4078,(R (R u79 Z771 79) u95 95)⟩,⟨Z1191,(R Z3013 u90 90),Z4158,Z1191⟩,⟨(R (R Z1552 u86 86) u90 90),Z3488,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z2193 u47 47) u171 171),(R Z4022 u103 103),(R u65 Z434 65)⟩,⟨Z815,Z2733,(R (R Z4103 u103 103) u107 107),Z815⟩,⟨(R Z1286 u90 90),(R Z3094 u188 188),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z1649,(R Z3906 u103 103),Z1649,Z1649⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z2300 u47 47) u173 173),(R Z4041 u112 112),(R u79 Z544 79)⟩,⟨(R Z966 u84 84),(R u63 Z2815 63),(R Z4121 u107 107),(R Z966 u84 84)⟩,⟨Z1399,(R u63 Z3139 63),Z1399,Z1399⟩,⟨Z1746,Z3925,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1943 98),Z3954,(R u65 Z31 65)⟩,⟨Z671,Z2538,Z4064,Z671⟩,⟨Z1156,(R (R Z2959 u123 123) u125 125),Z4144,Z1156⟩,⟨(R (R Z1499 u95 95) u125 125),(R u63 Z3266 63),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z275,(R (R Z2112 u107 107) u109 109),Z4004,Z275⟩,⟨Z791,(R (R Z2646 u119 119) u123 123),(R Z4084 u109 109),Z791⟩,⟨Z1217,(R u63 Z3019 63),Z4162,Z1217⟩,⟨(R u63 Z1566 63),Z3641,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u65 Z447 65),Z2224,Z4027,(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2752 u119 119) u125 125),(R Z4108 u103 103),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1364 u155 155),(R (R Z3119 u123 123) u128 128),(R Z1364 u155 155),(R Z1364 u155 155)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3911,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R Z562 u107 107),Z2333,Z4046,(R Z562 u107 107)⟩,⟨Z1038,(R u63 Z2823 63),(R Z4125 u109 109),Z1038⟩,⟨Z1430,(R Z3201 u190 190),Z1430,Z1430⟩,⟨(R u34 Z1810 34),(R Z3930 u109 109),(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1984 u47 47) u167 167),Z3958,(R u65 Z125 65)⟩,⟨(R u79 Z751 79),(R u98 (R u82 Z2583 82) 98),(R Z4069 u109 109),(R u79 Z751 79)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2964 u123 123) u125 125),Z4150,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1513,(R u63 Z3270 63),Z1513,Z1513⟩⟩,⟨⟨Z310,(R u98 Z2151 98),Z4010,Z310⟩,⟨Z796,Z2679,Z4092,Z796⟩,⟨Z1235,(R u63 Z3029 63),Z4166,Z1235⟩,⟨Z1620,Z3895,Z1620,Z1620⟩⟩,⟨⟨Z486,Z2233,Z4031,Z486⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),Z2782,(R Z4112 u103 103),(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90)⟩,⟨Z1375,(R u63 Z3125 63),Z1375,Z1375⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3915,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨Z612,Z2375,Z4050,Z612⟩,⟨Z1064,Z2897,(R Z4129 u109 109),Z1064⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z3227 u125 125) u128 128),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u98 Z1837 98),Z3935,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1866,Z3945,(R u65 Z24 65)⟩,⟨Z628,(R (R Z2459 u47 47) u176 176),(R Z4056 u112 112),Z628⟩,⟨(R Z1074 u86 86),(R (R Z2910 u119 119) u128 128),(R Z4135 u112 112),(R Z1074 u86 86)⟩,⟨Z1478,(R u63 Z3237 63),Z1478,Z1478⟩⟩,⟨⟨(R u65 Z130 65),Z2021,Z3986,(R u65 Z130 65)⟩,⟨(R u111 (R u79 Z759 79) 111),(R Z2616 u179 179),Z4075,(R u111 (R u79 Z759 79) 111)⟩,⟨Z1184,Z2994,Z4155,Z1184⟩,⟨Z1542,Z3317,Z1542,Z1542⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z2163 98),Z4018,(R u79 Z340 79)⟩,⟨(R u79 Z808 79),(R Z2722 u181 181),Z4100,(R u79 Z808 79)⟩,⟨Z1280,(R u63 Z3037 63),Z1280,Z1280⟩,⟨Z1643,Z3902,Z1643,Z1643⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z2271 u107 107) u112 112),(R Z4038 u103 103),(R u79 Z539 79)⟩,⟨Z962,(R u63 Z2808 63),(R Z4118 u107 107),Z962⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z3136 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1740 98),Z3922,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1936 98),(R Z3950 u107 107),(R u65 Z28 65)⟩,⟨Z652,Z2499,Z4061,Z652⟩,⟨(R Z1153 u151 151),(R Z2935 u185 185),(R Z4139 u112 112),(R Z1153 u151 151)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u63 Z3245 63),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z2059 u103 103) u112 112),(R Z3996 u107 107),(R u65 Z232 65)⟩,⟨Z777,(R (R Z2641 u119 119) u123 123),(R Z4080 u103 103),Z777⟩,⟨Z1192,(R Z3015 u90 90),Z4159,Z1192⟩,⟨(R u63 Z1557 63),Z3496,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z2195 u47 47) u171 171),(R Z4023 u107 107),(R u65 Z437 65)⟩,⟨Z820,(R (R Z2747 u119 119) u125 125),(R (R Z4104 u103 103) u109 109),Z820⟩,⟨(R u18 Z1303 18),(R Z3096 u188 188),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z1653 u95 95),(R Z3907 u107 107),(R Z1653 u95 95),(R Z1653 u95 95)⟩⟩,⟨⟨Z546,(R (R Z2302 u47 47) u173 173),Z4043,Z546⟩,⟨(R Z967 u84 84),(R u63 Z2817 63),(R Z4122 u107 107),(R Z967 u84 84)⟩,⟨Z1401,(R u63 Z3140 63),Z1401,Z1401⟩,⟨Z1763,Z3927,Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1979 u47 47) u167 167),Z3955,(R u65 Z32 65)⟩,⟨(R Z694 u142 142),Z2539,Z4066,(R Z694 u142 142)⟩,⟨Z1158,(R (R Z2960 u123 123) u125 125),Z4145,Z1158⟩,⟨Z1500,(R u63 Z3267 63),Z1500,Z1500⟩⟩,⟨⟨Z300,(R u34 Z2137 34),Z4006,Z300⟩,⟨Z792,Z2647,(R Z4085 u112 112),Z792⟩,⟨Z1218,(R u63 Z3023 63),Z4163,Z1218⟩,⟨(R u63 Z1568 63),Z3756,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u65 Z449 65),Z2228,Z4028,(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2753,(R Z4109 u103 103),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1367 u155 155),(R (R Z3120 u123 123) u128 128),(R Z1367 u155 155),(R Z1367 u155 155)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3912,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨Z565,Z2339,Z4047,Z565⟩,⟨Z1039,(R u63 Z2824 63),(R Z4126 u109 109),Z1039⟩,⟨Z1439,(R (R Z3224 u125 125) u128 128),Z1439,Z1439⟩,⟨(R u98 Z1827 98),(R Z3931 u112 112),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2011,Z3959,(R u65 Z126 65)⟩,⟨(R u79 Z752 79),(R u98 (R u82 Z2586 82) 98),(R Z4070 u112 112),(R u79 Z752 79)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2965,Z4151,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1516,(R u63 Z3271 63),Z1516,Z1516⟩⟩,⟨⟨Z319,(R u98 Z2157 98),Z4012,Z319⟩,⟨Z797,Z2681,Z4094,Z797⟩,⟨Z1248,(R u63 Z3030 63),Z4167,Z1248⟩,⟨(R Z1628 u160 160),Z3896,(R Z1628 u160 160),(R Z1628 u160 160)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z2242,Z4032,(R (R Z510 u66 66) u90 90)⟩,⟨Z917,Z2787,(R Z4113 u103 103),Z917⟩,⟨Z1381,(R u63 Z3126 63),Z1381,Z1381⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3916,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨Z614,(R (R Z2377 u109 109) u112 112),Z4052,Z614⟩,⟨Z1065,Z2898,(R Z4130 u109 109),Z1065⟩,⟨Z1447,(R u63 Z3232 63),Z1447,Z1447⟩,⟨(R u98 Z1839 98),Z3938,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1900 u103 103) u109 109),Z3946,(R u65 Z25 65)⟩,⟨(R u79 Z645 79),(R (R Z2460 u47 47) u176 176),Z4058,(R u79 Z645 79)⟩,⟨(R u18 Z1081 18),Z2912,(R Z4136 u112 112),(R u18 Z1081 18)⟩,⟨Z1479,(R u63 Z3240 63),Z1479,Z1479⟩⟩,⟨⟨Z139,Z2031,Z3988,Z139⟩,⟨(R u111 (R u79 Z763 79) 111),(R Z2619 u179 179),Z4076,(R u111 (R u79 Z763 79) 111)⟩,⟨Z1187,Z2997,Z4156,Z1187⟩,⟨(R (R Z1548 u86 86) u90 90),Z3325,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩⟩,⟨⟨(R u79 Z343 79),Z2178,Z4019,(R u79 Z343 79)⟩,⟨(R u79 Z809 79),(R Z2724 u181 181),Z4101,(R u79 Z809 79)⟩,⟨(R Z1282 u90 90),Z3071,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z1644,Z3903,Z1644,Z1644⟩⟩,⟨⟨Z541,(R (R Z2297 u47 47) u173 173),(R Z4039 u107 107),Z541⟩,⟨Z963,(R u63 Z2811 63),(R Z4119 u107 107),Z963⟩,⟨Z1394,(R u63 Z3137 63),Z1394,Z1394⟩,⟨(R u98 Z1742 98),Z3923,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1937 98),(R Z3951 u109 109),(R u65 Z29 65)⟩,⟨(R u79 Z656 79),Z2525,Z4062,(R u79 Z656 79)⟩,⟨(R Z1154 u151 151),(R Z2938 u185 185),(R Z4140 u112 112),(R Z1154 u151 151)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R u63 (R Z3247 u47 47) 63) u191 191),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z237 65),Z2064,(R Z3998 u109 109),(R u65 Z237 65)⟩,⟨Z789,(R (R Z2642 u119 119) u123 123),(R Z4082 u107 107),Z789⟩,⟨Z1202,(R Z3016 u90 90),Z4160,Z1202⟩,⟨(R u63 Z1560 63),Z3524,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z2196 u47 47) u171 171),(R Z4024 u109 109),(R u65 Z440 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2748 u119 119) u125 125),(R (R Z4105 u103 103) u112 112),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1341,Z3117,Z1341,Z1341⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z3908 u109 109),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z550 79),Z2329,Z4044,(R u79 Z550 79)⟩,⟨Z1023,(R u63 Z2820 63),(R Z4123 u107 107),Z1023⟩,⟨Z1426,Z3177,Z1426,Z1426⟩,⟨(R (R Z1793 u103 103) u107 107),(R Z3928 u103 103),(R (R Z1793 u103 103) u107 107),(R (R Z1793 u103 103) u107 107)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1982 u47 47) u167 167),Z3956,(R (R u65 Z34 65) u66 66)⟩,⟨Z704,(R u34 (R u18 Z2561 18) 34),(R Z4067 u103 103),Z704⟩,⟨Z1161,(R (R Z2961 u123 123) u125 125),Z4146,Z1161⟩,⟨Z1503,(R u63 Z3268 63),Z1503,Z1503⟩⟩,⟨⟨Z304,(R u98 Z2145 98),Z4008,Z304⟩,⟨Z793,Z2652,(R Z4086 u112 112),Z793⟩,⟨Z1228,(R u63 Z3024 63),Z4164,Z1228⟩,⟨(R u63 Z1571 63),Z3848,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u65 Z450 65),Z2229,Z4029,(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2755,(R Z4110 u103 103),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1369,(R Z3121 u123 123),Z1369,Z1369⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3913,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z608,Z2345,Z4048,Z608⟩,⟨Z1044,(R u63 Z2826 63),(R Z4127 u109 109),Z1044⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z3225 u125 125) u128 128),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u98 Z1828 98),Z3933,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2013,Z3960,(R u65 Z127 65)⟩,⟨(R u111 (R u79 Z754 79) 111),(R u98 (R u82 Z2587 82) 98),Z4072,(R u111 (R u79 Z754 79) 111)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2966,Z4152,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1529,(R u63 Z3272 63),Z1529,Z1529⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z2158 98),Z4014,(R u79 Z328 79)⟩,⟨(R u79 Z804 79),Z2690,Z4095,(R u79 Z804 79)⟩,⟨Z1273,(R u63 Z3031 63),Z1273,Z1273⟩,⟨(R Z1629 u160 160),Z3899,(R Z1629 u160 160),(R Z1629 u160 160)⟩⟩,⟨⟨Z512,Z2265,Z4034,Z512⟩,⟨Z935,Z2793,(R (R Z4114 u107 107) u109 109),Z935⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3127 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3917,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z616,(R (R Z2456 u47 47) u176 176),(R Z4053 u103 103),Z616⟩,⟨Z1069,(R (R Z2906 u119 119) u128 128),(R Z4131 u109 109),Z1069⟩,⟨(R Z1469 u157 157),(R u63 Z3233 63),(R Z1469 u157 157),(R Z1469 u157 157)⟩,⟨(R u98 Z1840 98),Z3942,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u34 Z1917 34),Z3948,(R u65 Z26 65)⟩,⟨(R u79 Z646 79),(R Z2461 u176 176),Z4059,(R u79 Z646 79)⟩,⟨Z1129,Z2920,(R Z4137 u112 112),Z1129⟩,⟨Z1481,(R u63 Z3241 63),Z1481,Z1481⟩⟩,⟨⟨Z172,Z2053,Z3992,Z172⟩,⟨(R u111 (R u79 Z765 79) 111),(R Z2620 u179 179),Z4077,(R u111 (R u79 Z765 79) 111)⟩,⟨Z1190,Z3003,Z4157,Z1190⟩,⟨(R (R Z1551 u86 86) u90 90),Z3328,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z2191 u47 47) u171 171),Z4021,(R u1 Z424 1)⟩,⟨(R u79 Z811 79),(R Z2726 u181 181),Z4102,(R u79 Z811 79)⟩,⟨(R Z1285 u90 90),(R Z3092 u188 188),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z1646,Z3905,Z1646,Z1646⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z2299 u47 47) u173 173),(R Z4040 u109 109),(R u79 Z543 79)⟩,⟨(R Z964 u84 84),(R u63 Z2814 63),(R Z4120 u107 107),(R Z964 u84 84)⟩,⟨Z1395,(R u63 Z3138 63),Z1395,Z1395⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3924,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1942 98),(R Z3952 u112 112),(R u65 Z30 65)⟩,⟨(R u79 Z658 79),Z2537,Z4063,(R u79 Z658 79)⟩,⟨(R Z1155 u151 151),Z2947,Z4142,(R Z1155 u151 151)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3265 63),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z239 65),Z2076,(R Z4000 u112 112),(R u65 Z239 65)⟩,⟨Z790,(R (R Z2645 u119 119) u123 123),(R Z4083 u109 109),Z790⟩,⟨Z1216,(R Z3017 u90 90),Z4161,Z1216⟩,⟨(R u63 Z1562 63),Z3639,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨(R u65 Z446 65),Z2223,(R Z4025 u112 112),(R u65 Z446 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2750 u119 119) u125 125),(R Z4107 u103 103),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1363 u155 155),(R (R Z3118 u123 123) u128 128),(R Z1363 u155 155),(R Z1363 u155 155)⟩,⟨(R (R Z1655 u95 95) u128 128),(R Z3909 u112 112),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z555 79),Z2332,Z4045,(R u79 Z555 79)⟩,⟨Z1027,(R u63 Z2821 63),(R (R Z4124 u109 109) u112 112),Z1027⟩,⟨Z1427,(R Z3200 u190 190),Z1427,Z1427⟩,⟨(R (R Z1794 u103 103) u107 107),(R Z3929 u107 107),(R (R Z1794 u103 103) u107 107),(R (R Z1794 u103 103) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1983 u47 47) u167 167),Z3957,(R u65 Z117 65)⟩,⟨Z721,(R u98 (R u82 Z2577 82) 98),(R Z4068 u107 107),Z721⟩,⟨Z1167,(R Z2962 u123 123),Z4148,Z1167⟩,⟨Z1504,(R u63 Z3269 63),Z1504,Z1504⟩⟩,⟨⟨Z307,(R u98 Z2148 98),Z4009,Z307⟩,⟨Z795,Z2678,Z4090,Z795⟩,⟨(R (R Z1231 u84 84) u86 86),(R u63 Z3025 63),Z4165,(R (R Z1231 u84 84) u86 86)⟩,⟨Z1606,Z3866,Z1606,Z1606⟩⟩,⟨⟨(R u65 Z452 65),Z2230,Z4030,(R u65 Z452 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2781,(R Z4111 u103 103),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1370,(R (R Z3122 u123 123) u128 128),Z1370,Z1370⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3914,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨Z610,Z2374,Z4049,Z610⟩,⟨Z1063,Z2859,(R Z4128 u109 109),Z1063⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z3226 u125 125) u128 128),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u98 Z1836 98),Z3934,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2019,Z3982,(R u65 Z128 65)⟩,⟨(R u79 Z755 79),Z2594,Z4073,(R u79 Z755 79)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2989,Z4153,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1530,(R u63 Z3273 63),Z1530,Z1530⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z2160 98),Z4016,(R u79 Z331 79)⟩,⟨(R u79 Z805 79),(R Z2696 u84 84),Z4096,(R u79 Z805 79)⟩,⟨Z1274,(R u63 Z3035 63),Z1274,Z1274⟩,⟨(R Z1630 u160 160),Z3900,(R Z1630 u160 160),(R Z1630 u160 160)⟩⟩,⟨⟨Z528,Z2269,Z4035,Z528⟩,⟨Z960,(R Z2804 u86 86),(R (R Z4115 u107 107) u112 112),Z960⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3128 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1732 98),Z3918,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨Z617,(R (R Z2457 u47 47) u176 176),(R Z4054 u107 107),Z617⟩,⟨(R Z1070 u86 86),(R (R Z2907 u119 119) u128 128),(R Z4132 u109 109),(R Z1070 u86 86)⟩,⟨(R Z1470 u157 157),(R u63 Z3234 63),(R Z1470 u157 157),(R Z1470 u157 157)⟩,⟨(R u98 Z1841 98),Z3943,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
