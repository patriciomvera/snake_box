import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 1080961229026328744) (lf 51133398278171) (lf 113259898847256)) (node (lf 12147990677) (lf 846779546229620890) (lf 1859683) (lf 2031736)) (node (lf 121508719730837) (lf 128656686547147) (lf 7449960495) (lf 121508719730837)) (node (lf 126456052383911) (lf 133605361361107) (lf 8255135803) (lf 126456052383911))) (node (node (lf 112161729937549) (lf 3825639475) (lf 6510321755) (lf 126454307012636)) (node (lf 118208171548823) (lf 4228341807) (lf 127008828350631) (lf 123159932829786)) (node (lf 88521357615247) (lf 1695823) (lf 4501537041969656250418) (lf 88521357615247)) (node (lf 58827831894059) (lf 14832836821) (lf 2040033) (lf 58827831894059))) (node (node (lf 113260302041231) (lf 4353710854812276670486) (lf 1008927827197329564) (lf 126455514972206)) (node (lf 119309428072601) (lf 127008023109831) (lf 1117024664621220008) (lf 133056611369066)) (node (lf 53328528777233) (lf 113813011087502) (lf 8121147507) (lf 53328528777233)) (node (lf 12685025453) (lf 119311441649815) (lf 3293509) (lf 12685025453))) (node (node (lf 7674638256168252850312) (lf 136901614297241) (lf 53332555735073) (lf 117660227125306)) (node (lf 102815008792731) (lf 15638143177) (lf 7584194667) (lf 102815008792731)) (node (lf 160532187676712) (lf 132505178595473) (lf 16712114361) (lf 160532187676712)) (node (lf 792729753094504590) (lf 119311441764505) (lf 86871082516496) (lf 792729753094504590)))) (node (node (node (lf 4764917767) (lf 1378164161762459699) (lf 4501428942383386017818) (lf 126454038577176)) (node (lf 954862087519273109) (lf 102816283967642) (lf 194621209395299) (lf 126457662455886)) (node (lf 8117414157133615939732) (lf 6241787981) (lf 1974385) (lf 8117414157133615939732)) (node (lf 11879653543) (lf 14698602707) (lf 1007735) (lf 11879653543))) (node (node (lf 43432789811215) (lf 12685058227) (lf 6241869853) (lf 102265185058846)) (node (lf 14429905047) (lf 4228243487) (lf 127008761233574) (lf 133055537627226)) (node (lf 87971601793166) (lf 61028197556239) (lf 134156727894194) (lf 87971601793166)) (node (lf 129205167038635) (lf 14832803989) (lf 3187075) (lf 129205167038635))) (node (node (lf 79724190736521) (lf 101167352135846) (lf 6510338139) (lf 1490998)) (node (lf 7969822190145161576596) (lf 126458200178887) (lf 4501501009324950700074) (lf 7969822190145161576596)) (node (lf 88521357631633) (lf 62127843434513) (lf 7986896999) (lf 88521357631633)) (node (lf 15906349229) (lf 118761685827734) (lf 3342667) (lf 15906349229))) (node (node (lf 1466517) (lf 1116994424628740248) (lf 436900847076114464) (lf 128655343566906)) (node (lf 120409073885339) (lf 1663051) (lf 132507057873069) (lf 120409073885339)) (node (lf 12081004712) (lf 132505178546321) (lf 16711884985) (lf 12081004712)) (node (lf 96218677297294) (lf 136903762043081) (lf 113259361976336) (lf 96218677297294)))) (node (node (node (lf 109962438312073) (lf 133602945179827) (lf 120960977617098) (lf 86871887822876)) (node (lf 47832447000599) (lf 4094074909) (lf 16242262243) (lf 136353267253326)) (node (lf 1302559) (lf 15906480331) (lf 16175145169) (lf 1302559)) (node (lf 12416589993) (lf 5973385299) (lf 974959) (lf 12416589993))) (node (node (lf 25840603750407) (lf 16443187381) (lf 123709890978005) (lf 119857371365406)) (node (lf 3246879176145877778440) (lf 1745101) (lf 136905372803303) (lf 131956428636256)) (node (lf 18144022470681) (lf 4058707078016750108686) (lf 2007157) (lf 18144022470681)) (node (lf 128655344107691) (lf 48934106488855) (lf 3178789) (lf 128655344107691))) (node (node (lf 114908697059465) (lf 100617260679318) (lf 6376087639) (lf 123157516910646)) (node (lf 1269787) (lf 5436416009) (lf 130307900137643) (lf 1269787)) (node (lf 123705863954577) (lf 123709085573325) (lf 7986798647) (lf 123705863954577)) (node (lf 4058562945784431853606) (lf 53332287348809) (lf 3162467) (lf 4058562945784431853606))) (node (node (lf 1728663) (lf 33539064422427) (lf 15101305041) (lf 1687630)) (node (lf 14698373275) (lf 58829979607051) (lf 130307833036972) (lf 14698373275)) (node (lf 56628540203047) (lf 50033618231379) (lf 1007723) (lf 56628540203047)) (node (lf 11216124826914660876304) (lf 136903762026649) (lf 128652524994576) (lf 11216124826914660876304)))) (node (node (node (lf 95118293082253) (lf 12550856883) (lf 120410617757850) (lf 113260167282716)) (node (lf 10671562903) (lf 103916332548252) (lf 4353927054535982366758) (lf 128657222615126)) (node (lf 3468267126628559306774) (lf 14027432077) (lf 64329148555347) (lf 3468267126628559306774)) (node (lf 15637881001) (lf 6241820693) (lf 909375) (lf 15637881001))) (node (node (lf 113810124972175) (lf 1499191) (lf 121510733389981) (lf 131951999451166)) (node (lf 119307280507017) (lf 12027736546106405347334) (lf 136904835915945) (lf 131956831289446)) (node (lf 53328528793625) (lf 113813078204559) (lf 136905641320629) (lf 53328528793625)) (node (lf 11879686315) (lf 4353854988144777773078) (lf 3162419) (lf 11879686315))) (node (node (lf 6493974569610265067656) (lf 101717107974297) (lf 6376054815) (lf 133053121708086)) (node (lf 32437673615371) (lf 13490512009) (lf 1062978719843958954) (lf 32437673615371)) (node (lf 123705863905425) (lf 132505178595529) (lf 545000433883349048) (lf 123705863905425)) (node (lf 97318524510375) (lf 66526426882073) (lf 3252619) (lf 97318524510375))) (node (node (lf 945853788618670228) (lf 4501284809600976371738) (lf 123709622460577) (lf 1884262)) (node (lf 121506572230797) (lf 129206509478091) (lf 7584211023) (lf 121506572230797)) (node (lf 127005875314855) (lf 1522279352254496851) (lf 8255332443) (lf 127005875314855)) (node (lf 132503030849705) (lf 8265118743802991411352) (lf 86871619387416) (lf 132503030849705))))) (node (node (node (node (lf 2617368583) (lf 1080961228892078224) (lf 4501428942933745877066) (lf 117657945423896)) (node (lf 14295474325) (lf 103366643826858) (lf 63229100089443) (lf 117661569302606)) (node (lf 121508719730829) (lf 128657491853515) (lf 7449927759) (lf 121508719730829)) (node (lf 126456052433063) (lf 14698586323) (lf 67077994807388) (lf 126456052433063))) (node (node (lf 112161730035853) (lf 4094074931) (lf 53332555816989) (lf 133051376877596)) (node (lf 118209782161559) (lf 4228341791) (lf 127558852821190) (lf 126458467762266)) (node (lf 88521357582479) (lf 61028331806795) (lf 134706483716307) (lf 88521357582479)) (node (lf 58827026554891) (lf 16443449557) (lf 1974497) (lf 58827026554891))) (node (node (lf 113261375783055) (lf 101717107957927) (lf 1008927827197264028) (lf 128654538260526)) (node (lf 119309428007049) (lf 117661570236615) (lf 1925227) (lf 136355146301546)) (node (lf 53328528744465) (lf 1712209) (lf 8121147495) (lf 53328528744465)) (node (lf 11879686285) (lf 118761685926086) (lf 3342661) (lf 11879686285))) (node (node (lf 7674638256168252833928) (lf 136901614280857) (lf 53332287299617) (lf 119859250413626)) (node (lf 120407194837147) (lf 14564270217) (lf 7584194637) (lf 120407194837147)) (node (lf 1417385) (lf 123709085556881) (lf 136905641107641) (lf 1417385)) (node (lf 96768768688294) (lf 123709622509769) (lf 100065222246416) (lf 96768768688294)))) (node (node (node (lf 92919001391241) (lf 1378164162030895155) (lf 121510733439179) (lf 128653061865496)) (node (lf 1237015) (lf 1548349) (lf 133606435250403) (lf 128656685744206)) (node (lf 8117414157133615939724) (lf 7315529805) (lf 16175177961) (lf 8117414157133615939724)) (node (lf 12416524455) (lf 16309215443) (lf 1007727) (lf 12416524455))) (node (node (lf 43433863553039) (lf 16443154611) (lf 6510321749) (lf 1294366)) (node (lf 118209782210711) (lf 178126521466952) (lf 1908841) (lf 136354072559706)) (node (lf 87971601760398) (lf 4058707078566841499718) (lf 134156727763122) (lf 87971601760398)) (node (lf 129205167055019) (lf 16443416725) (lf 3293443) (lf 129205167055019))) (node (node (lf 97316511015053) (lf 101167352135830) (lf 6510338135) (lf 113261912113206)) (node (lf 7969822186296669536392) (lf 5436416071) (lf 4501501009324950503466) (lf 7969822186296669536392)) (node (lf 123705863954589) (lf 62128917192781) (lf 7986896983) (lf 123705863954589)) (node (lf 15906218125) (lf 118211594469526) (lf 3293523) (lf 15906218125))) (node (node (lf 1728661) (lf 1116994424628641944) (lf 436900846807679008) (lf 131953878499386)) (node (lf 12550660251) (lf 50033081294923) (lf 130307900154029) (lf 12550660251)) (node (lf 1368103) (lf 132506252353681) (lf 136904835801273) (lf 1368103)) (node (lf 1450033) (lf 119311441666201) (lf 119856431841296) (lf 1450033)))) (node (node (node (lf 1812062219) (lf 12550840499) (lf 120960977617050) (lf 100066027552796)) (node (lf 30238650327047) (lf 103916399665309) (lf 1892455) (lf 119861129461846)) (node (lf 18144022454295) (lf 13758980237) (lf 16175145137) (lf 18144022454295)) (node (lf 11879653513) (lf 6241820755) (lf 974943) (lf 11879653513))) (node (node (lf 43432789794823) (lf 12685058197) (lf 123709890977997) (lf 123155906297886)) (node (lf 101715631349911) (lf 14228750536) (lf 132506789404873) (lf 133055940280416)) (node (lf 18144022470673) (lf 114912858300615) (lf 8121131123) (lf 18144022470673)) (node (lf 128655344124075) (lf 65426915254295) (lf 3227941) (lf 128655344124075))) (node (node (lf 97317584773263) (lf 1515577) (lf 6376087631) (lf 126456051843126)) (node (lf 32437673631771) (lf 14027399367) (lf 129207851638955) (lf 32437673631771)) (node (lf 88521223381137) (lf 132505178595533) (lf 7986667575) (lf 88521223381137)) (node (lf 4058562945784431853582) (lf 66526963769431) (lf 3309923) (lf 4058562945784431853582))) (node (node (lf 1466523) (lf 4501284810151336230954) (lf 123709890896033) (lf 1753174)) (node (lf 981886983952629915) (lf 12175328513094859710474) (lf 131957301805228) (lf 981886983952629915)) (node (lf 10847144912192706764806) (lf 63228026200147) (lf 1007707) (lf 10847144912192706764806)) (node (lf 97318524526737) (lf 123709622395033) (lf 131951059927056) (lf 97318524526737)))) (node (node (node (lf 112710479126669) (lf 133603213631667) (lf 1810525) (lf 117658213859356)) (node (lf 12282175639) (lf 103916332482716) (lf 4353927053985891008550) (lf 131955757547606)) (node (lf 3468267126628559306766) (lf 15906611405) (lf 4501537042520553046098) (lf 3468267126628559306766)) (node (lf 8560118009301034123400) (lf 14564368595) (lf 778303) (lf 8560118009301034123400))) (node (node (lf 113811198713999) (lf 4353710855362368127014) (lf 123709890928797) (lf 133051511095326)) (node (lf 119307817394325) (lf 118211393167559) (lf 132506789159081) (lf 133056342933606)) (node (lf 53328528793617) (lf 114363102478534) (lf 134706483601589) (lf 53328528793617)) (node (lf 12684992683) (lf 4353854988144777674774) (lf 3309875) (lf 12684992683))) (node (node (lf 7674566190327676371080) (lf 136901614297269) (lf 6375989279) (lf 136351656640566)) (node (lf 50029859659787) (lf 14564335817) (lf 129758144315562) (lf 50029859659787)) (node (lf 1008894837821505688) (lf 114912858284177) (lf 545000433883217976) (lf 1008894837821505688)) (node (lf 97318524510351) (lf 66526963769369) (lf 3187075) (lf 97318524510351))) (node (node (lf 10537345173) (lf 103916399648939) (lf 15101272225) (lf 1917034)) (node (lf 121508719730843) (lf 129207314784459) (lf 7584210991) (lf 121508719730843)) (node (lf 127005875364007) (lf 120410953392339) (lf 8255332411) (lf 127005875364007)) (node (lf 132503030849681) (lf 9150562459341049888920) (lf 100065759117336) (lf 132503030849681))))) (node (node (node (node (lf 4764852231) (lf 1466419) (lf 4501428942933745877018) (lf 119856968712216)) (node (lf 99516339658901) (lf 103366643826842) (lf 194620672491619) (lf 119860592590926)) (node (lf 6936696433977169445004) (lf 128657491869899) (lf 7449927727) (lf 6936696433977169445004)) (node (lf 3288670247) (lf 16309199059) (lf 67077994676284) (lf 3288670247))) (node (node (lf 1171471) (lf 7852236853) (lf 6241869909) (lf 136349911810076)) (node (lf 12282224791) (lf 4228309039) (lf 127558852821158) (lf 128657491050586)) (node (lf 720663361889681550) (lf 44535523139599) (lf 134706483716275) (lf 720663361889681550)) (node (lf 102816082665643) (lf 14564368533) (lf 16644964576) (lf 102816082665643))) (node (node (lf 113261375897743) (lf 101717107957911) (lf 995415378645057692) (lf 131953073193006)) (node (lf 6789122479188201341064) (lf 126457663258823) (lf 59930565173323) (lf 136355548954736)) (node (lf 10625756950164750401552) (lf 62128917192783) (lf 8121147479) (lf 10625756950164750401552)) (node (lf 15906250925) (lf 972895731106496662) (lf 3162439) (lf 15906250925))) (node (node (lf 1237141) (lf 136901614182553) (lf 436900847076180048) (lf 123157785346106)) (node (lf 12550643867) (lf 15638012041) (lf 13429734148749316948012) (lf 12550643867)) (node (lf 1482921) (lf 132505178579089) (lf 16712016089) (lf 1482921)) (node (lf 96768768688270) (lf 136904298930391) (lf 102264245534736) (lf 96768768688270)))) (node (node (node (lf 110511187435657) (lf 102816619602099) (lf 121510733373595) (lf 131951596797976)) (node (lf 30238650343447) (lf 4094124077) (lf 15705358563) (lf 131955220676686)) (node (lf 8117414155484147122316) (lf 14027432139) (lf 16175177937) (lf 8117414155484147122316)) (node (lf 11342766217) (lf 16309248211) (lf 1007711) (lf 11342766217))) (node (node (lf 25840603750411) (lf 12685090997) (lf 6510321741) (lf 113260301500446)) (node (lf 1253401) (lf 1679561) (lf 66528037642343) (lf 126458870415456)) (node (lf 87421510402190) (lf 4058707078566841499662) (lf 1099011914909499570) (lf 87421510402190)) (node (lf 102266259734699) (lf 1761367) (lf 3326211) (lf 102266259734699))) (node (node (lf 88520417992841) (lf 828762948696850582) (lf 6510338127) (lf 117659958689846)) (node (lf 7969822190145161576584) (lf 5973286983) (lf 4501501008774590709802) (lf 7969822190145161576584)) (node (lf 88521357598865) (lf 62128917192777) (lf 7986896951) (lf 88521357598865)) (node (lf 8707709976289488486540) (lf 1777753) (lf 3342675) (lf 8707709976289488486540))) (node (node (lf 1269911) (lf 1116994424494424216) (lf 15101305049) (lf 133053390143546)) (node (lf 14698143899) (lf 58829979639883) (lf 132507057627309) (lf 14698143899)) (node (lf 30239724216359) (lf 8855446076609772716176) (lf 1121530463204868280) (lf 30239724216359)) (node (lf 62125695688745) (lf 136903762043033) (lf 123154966773776) (lf 62125695688745)))) (node (node (node (lf 5033287691) (lf 133603213615283) (lf 120960977551514) (lf 102265050841116)) (node (lf 47830836371463) (lf 103916399599773) (lf 4353927054535982596166) (lf 123159664394326)) (node (lf 18144022454287) (lf 14832771277) (lf 1085497268139327664) (lf 18144022454287)) (node (lf 15637815465) (lf 6241853525) (lf 974911) (lf 15637815465))) (node (node (lf 43433863667727) (lf 16443220149) (lf 123709890977949) (lf 126454441230366)) (node (lf 119307817394327) (lf 1630279) (lf 132506789404841) (lf 136354475212896)) (node (lf 53328528793629) (lf 114912858300559) (lf 13724918087124272185396) (lf 53328528793629)) (node (lf 3288703019) (lf 65426781003799) (lf 3309863) (lf 3288703019))) (node (node (lf 114908697043081) (lf 66524279136309) (lf 6376087583) (lf 128655075131446)) (node (lf 50029859676187) (lf 14564270279) (lf 129758144512202) (lf 50029859676187)) (node (lf 123705863938201) (lf 114912858316945) (lf 2039929) (lf 123705863938201)) (node (lf 4058562945784431820814) (lf 53332287348761) (lf 3309933) (lf 4058562945784431820814))) (node (node (lf 1728667) (lf 4501284810151336230938) (lf 15101304993) (lf 1785946)) (node (lf 1286173) (lf 12175328519691929477130) (lf 7584211051) (lf 1286173)) (node (lf 100617059377319) (lf 63228026216531) (lf 1007675) (lf 100617059377319)) (node (lf 132503030849709) (lf 136904298930329) (lf 136349106503696) (lf 132503030849709)))) (node (node (node (lf 112711552868493) (lf 16308953267) (lf 53332555817045) (lf 119857237147676)) (node (lf 14429659287) (lf 103915929829532) (lf 128108608643271) (lf 133055269191766)) (node (lf 3468267126628559273998) (lf 14832738445) (lf 4501537042520553046066) (lf 3468267126628559273998)) (node (lf 1400875) (lf 14832804051) (lf 549504033107984446) (lf 1400875))) (node (node (lf 113811198828687) (lf 4353710855362368126998) (lf 123709890863261) (lf 136350046027806)) (node (lf 119307280490633) (lf 127007486189767) (lf 1117024664621465768) (lf 136354877866086)) (node (lf 18143888220177) (lf 114363102478478) (lf 134706416484532) (lf 18143888220177)) (node (lf 11611234445) (lf 4353854987594686316566) (lf 3350935) (lf 11611234445))) (node (node (lf 7674638247921714299016) (lf 101717107875993) (lf 1843297) (lf 1523770)) (node (lf 50031738740763) (lf 15638077641) (lf 129207784521898) (lf 50031738740763)) (node (lf 1008894837821505680) (lf 132506252353743) (lf 545000433077911608) (lf 1008894837821505680)) (node (lf 97318524477583) (lf 123709622509781) (lf 83572547584016) (lf 97318524477583))) (node (node (lf 12147957909) (lf 103916399583387) (lf 15101206689) (lf 1966192)) (node (lf 103914654638229) (lf 129207314800843) (lf 7449960551) (lf 103914654638229)) (node (lf 100067236446375) (lf 133605092925651) (lf 8255266907) (lf 100067236446375)) (node (lf 132503030833297) (lf 9150593986187708924056) (lf 102264782405656) (lf 132503030833297))))) (node (node (node (node (lf 2617434119) (lf 63225878470707) (lf 4501428942933745811482) (lf 123155503644696)) (node (lf 117108525703317) (lf 103366643761306) (lf 194621209362531) (lf 123159127523406)) (node (lf 8117288054694580748428) (lf 5436448843) (lf 7449731119) (lf 8117288054694580748428)) (node (lf 3825606697) (lf 133605361377491) (lf 67077457805372) (lf 3825606697))) (node (node (lf 25840603766799) (lf 12416622771) (lf 6241869901) (lf 100066161770526)) (node (lf 14429708439) (lf 4228309023) (lf 127558852591782) (lf 131956025983066)) (node (lf 87971601793174) (lf 44535523106831) (lf 134156727894226) (lf 87971601793174)) (node (lf 129204361732267) (lf 16443482325) (lf 3162371) (lf 129204361732267))) (node (node (lf 1187857) (lf 101717107859607) (lf 1008927826794610844) (lf 102266795671606)) (node (lf 7969714099905612644488) (lf 126458200129735) (lf 4501501009324950700106) (lf 136355683172466)) (node (lf 88521357631641) (lf 53331750412305) (lf 8121147447) (lf 88521357631641)) (node (lf 12684992653) (lf 118761685926038) (lf 3342663) (lf 12684992653))) (node (node (lf 1269909) (lf 1116994424628740264) (lf 436900847076180000) (lf 126456320278586)) (node (lf 14698127515) (lf 8560262142083443769480) (lf 132507057873101) (lf 14698127515)) (node (lf 1482925) (lf 123709085524113) (lf 16712016057) (lf 1482925)) (node (lf 96768768655502) (lf 123709622509721) (lf 1179664) (lf 96768768655502)))) (node (node (node (lf 109962438246537) (lf 12282405043) (lf 120410684874907) (lf 136349643374616)) (node (lf 47830836387863) (lf 4094124061) (lf 16242229475) (lf 133054732320846)) (node (lf 8117414157133615890572) (lf 14832738507) (lf 16175177905) (lf 8117414157133615890572)) (node (lf 15637749927) (lf 1089990970954121427) (lf 1007679) (lf 15637749927))) (node (node (lf 43432789794827) (lf 12416622741) (lf 6510321693) (lf 117658348077086)) (node (lf 3246879176145877778452) (lf 1745097) (lf 62129454243913) (lf 128657893703776)) (node (lf 1318945) (lf 4058707078566841466894) (lf 133605831098546) (lf 1318945)) (node (lf 128654538801323) (lf 48934106587159) (lf 3178785) (lf 128654538801323))) (node (node (lf 97316511015049) (lf 101167352037526) (lf 6510338079) (lf 119858981978166)) (node (lf 7969822190145161560200) (lf 5973352521) (lf 130307900334251) (lf 7969822190145161560200)) (node (lf 123705863954585) (lf 62128917192721) (lf 7986798679) (lf 123705863954585)) (node (lf 1433647) (lf 53332287348821) (lf 3318163) (lf 1433647))) (node (node (lf 1466519) (lf 1531963) (lf 123709890961569) (lf 136351925076026)) (node (lf 120409073901723) (lf 50033081278475) (lf 131957302050988) (lf 120409073901723)) (node (lf 30239724199943) (lf 1728595) (lf 1007731) (lf 30239724199943)) (node (lf 62125695688721) (lf 123709622493337) (lf 126453501706256) (lf 62125695688721)))) (node (node (node (lf 5033385995) (lf 16308936883) (lf 990912328639266970) (lf 1277980)) (node (lf 47832447049751) (lf 103916332548268) (lf 4353927054535982596134) (lf 126458199326806)) (node (lf 17044242358287) (lf 15906513101) (lf 1990771) (lf 17044242358287)) (node (lf 12416524425) (lf 7852466261) (lf 909407) (lf 12416524425))) (node (node (lf 96217938927759) (lf 9002857885867424759956) (lf 121510733455517) (lf 128653464518686)) (node (lf 101715094462601) (lf 56630687948871) (lf 136904835915977) (lf 128658296356966)) (node (lf 18144022437905) (lf 114912858267791) (lf 136905641320661) (lf 18144022437905)) (node (lf 4094042157) (lf 4353854988144777773126) (lf 3244337) (lf 4094042157))) (node (node (lf 114910844690577) (lf 66524279136281) (lf 6376054863) (lf 131953610063926)) (node (lf 50031738724379) (lf 15638012103) (lf 129758144512170) (lf 50031738724379)) (node (lf 123705863938193) (lf 123709085573321) (lf 545000433883349080) (lf 123705863938193)) (node (lf 4058562945234340462606) (lf 66526426882121) (lf 3309941) (lf 4058562945234340462606))) (node (node (lf 1728691) (lf 4501284810151336165402) (lf 15101272273) (lf 1835104)) (node (lf 121506840682651) (lf 120410416455883) (lf 7584211047) (lf 121506840682651)) (node (lf 127005338443943) (lf 1522279351986061395) (lf 8255332459) (lf 127005338443943)) (node (lf 97318524493969) (lf 9150593986187843240136) (lf 85772107743256) (lf 97318524493969)))) (node (node (node (lf 94568470151309) (lf 16308986035) (lf 53332555817037) (lf 123155772080156)) (node (lf 100615985504407) (lf 4228341815) (lf 128108608413863) (lf 136353804124246)) (node (lf 3468267126078467915790) (lf 8707854109071898132620) (lf 4501537042520552914994) (lf 3468267126078467915790)) (node (lf 58827026571307) (lf 16443416787) (lf 2040049) (lf 58827026571307))) (node (node (lf 95668115996815) (lf 4353710855362368028694) (lf 1008927827197329612) (lf 1425454)) (node (lf 119309428007061) (lf 127008023060679) (lf 1117020816129196200) (lf 131957099724906)) (node (lf 53328528777241) (lf 114363102445710) (lf 136355885252788) (lf 53328528777241)) (node (lf 15906218155) (lf 119311441748167) (lf 3178821) (lf 15906218155))) (node (node (lf 7674638256168252850316) (lf 136901614297257) (lf 53332555800657) (lf 113262180548666)) (node (lf 10671595675) (lf 14027399305) (lf 1941613) (lf 10671595675)) (node (lf 1008894837687255184) (lf 123709085573265) (lf 16712114393) (lf 1008894837687255184)) (node (lf 96218744414351) (lf 136903762043093) (lf 85771570872336) (lf 96218744414351))) (node (node (lf 14295441557) (lf 102816351084699) (lf 1013430876934635680) (lf 1982578)) (node (lf 121508719763613) (lf 119860593524939) (lf 7449960527) (lf 121508719763613)) (node (lf 126455515512999) (lf 14430150867) (lf 8255266875) (lf 126455515512999)) (node (lf 132503030800529) (lf 1794139) (lf 1245208) (lf 132503030800529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18fa364c3870785 0x1a22365c5e703de 0xaca366c4f709f2 0xb4c19e46cf85b6) (w 0x150c24a46d18682 0x1ae427d86408da7 0x13dc28286448c83 0x5c424d46418c82)) (q (w 0x1b5e1ed86088dab 0xcf236cc06d0509 0x1b7601d86db86aa 0x1b5e35e86d70d59) (w 0x199236fc0d10509 0x122c25146e181ba 0x1b961f582b28dc7 0x1b9e25685430aad))) (q (q (w 0x1672374c18b0495 0xbf420846eb89ee 0x1bbe0c784c08ddb 0x1b3a378c3870821) (w 0x1bd619f86f3861a 0x1bde1aa835b0565 0x1be604d821d0495 0x14bc37dc4a104a1)) (q (w 0x6ac0f446fd843a 0x7460b881d08dff 0xa0a380c21b0495 0x37c09447038436) (w 0x4ac03681288e0b 0x1c261e9855a8e0f 0x87c385c0eb0509 0x1c3e1ad833e8e1b)))) (q (q (q (w 0x1c4624d816b04a1 0x11aa389c4ab0aad 0x18fa38ac34f0286 0xa9c31547178542) (w 0xc0a38dc6490e33 0x151434b471d871a 0x13f435c471f8a86 0x153c34f472189ea)) (q (w 0x104a38fc71f0d7a 0x37408d472381da 0x15142a9865a8e4b 0x1a7c2a3864c8e4f) (w 0x1bd41a047278e4e 0x150c2a386528deb 0x196c2a886bc8e53 0x66412447298e52))) (q (q (w 0x74a395c179094e 0xf4c235472d8342 0x1cc61af833e8e5f 0x16e2399c1510255) (w 0x8242d885b98bb6 0x2ac096420982c2 0xb5c24f84be8e6b 0x1ce6118853e8e6f)) (q (w 0x1cee16982db0791 0x157239ec4ad0931 0x1d062a1873f895a 0x47236fc28b0dbd) (w 0x1d0e1538139011a 0x12923a2c1550ced 0x19e4258874782f6 0x1a0433e863f0c92))))) (q (q (q (q (w 0xf4050812a8963 0x18fc338862b0ce6 0x1d2e01e81288e93 0xaca3a6c5730cc5) (w 0xb0419d474f86ae 0x1d3e219874e8ea3 0x19ca372c3e10dc9 0xaca3a9c6770896)) (q (w 0x1d5e338875586a2 0x1d6631584590ce5 0x1d6e34885470c95 0x19223aec2a30c55) (w 0x18ba3afc6730aa6 0x9423b0c6270aa6 0x15bc2c2476382f6 0x1d9e2df82aa8ecb))) (q (q (w 0x1da633085450cdd 0x1dae31785450c79 0x1db61f383f50e4d 0x1dbe31385470c79) (w 0x1dc631c84f90c59 0x19f43b9c4f90ce1 0xa1c03982828eeb 0x49a3bcc1a50eef)) (q (w 0x1df6075877b8132 0xe241e3477f8cba 0x1e0e1c486748f03 0xf43c2c2a50c7d) (w 0x136a3c3c6710c92 0xf409647898356 0x1a042a0867e8f17 0x1e3e2a386808f1b)))) (q (q (q (w 0x152c33f47918c92 0x49a3cac6730f27 0x122c26b4797814e 0x1e6e07681268f33) (w 0x14ba3cec44b08d1 0xaec19f479f8916 0x1e8e1ba84048f43 0x1e960bb84b5094d)) (q (w 0x18da3d3c03f067d 0x129a3d4c63909ea 0x5ec0f447ab82f6 0x1ebe2b7859c8f5b) (w 0x168c34084ad0cf9 0x141c33847b18b42 0x18fa3dac63f0f67 0x18da3dbc62b0552))) (q (q (w 0x1aba3dcc63b0906 0x13ac26c47bb8906 0x145226cc2f9034e 0xf1a276c35309da) (w 0x1efe1f087bd86fe 0x1f0627e84f70d7d 0x1f0e2a785490d39 0x26c3e2c2190495)) (q (w 0x1afc28086448f8f 0x13ec27a86428c8b 0x140435746438c8a 0x187c21486a08c8b) (w 0x6ec0e484da8f93 0x1f36299855a8f97 0x1f3e14781a104ed 0x9a6135816504d1)))))) (q (q (q (q (q (w 0x9d2135c3d90ab5 0x138426447d1840e 0x1f560a381268fa7 0x59c13347d78142) (w 0xdbc28d47d982c6 0x1f761ed855a8fb7 0x14723efc4e10b05 0x37c09347e1840a)) (q (w 0x1f9627084ca8fc7 0xa123f3c343067d 0x75a3f4c227045a 0x176c2d347eb8342) (w 0x58400085b10fdb 0x15620cfc19f0346 0x14cc31e41a38956 0xb8e171800e8fdf))) (q (q (w 0x23f8c28f0ec9 0xb1a2d3c5a90b4e 0x13842c345a985a6 0x1fd6299851e8fe7) (w 0xcf23fbc257047d 0x6c22d4c3410b52 0xe7422347f98372 0x1ff60b5823e8ff7)) (q (w 0x104a3ffc4830999 0x95c2ad480181de 0x20161ac82b29007 0x160a403c17103ad) (w 0xa3c2c248098836 0x752406c42f1017 0x6ac0f2480f82e2 0x8ee103823a9023)))) (q (q (q (w 0x1062409c0ed0831 0x49a40ac0f10712 0x23411e481780e2 0x3c4209481984ae) (w 0x6ec0e081e49037 0x207e0c481e4903b 0x1042410c36f0a41 0x163426648238702)) (q (w 0x10c43a748258b2e 0x209e17e84188e9f 0x66a414c4ab0ab9 0x18fa415c2d905ae) (w 0x20be3ac882d807a 0x1052418c5310ab1 0x20d6208883380ea 0xe441786cb03a9))) (q (q (w 0x166c2cb8025007a 0x19cc22b86710eb2 0x165e3a985a30cfa 0x4b423a80710e45) (w 0x5ac2cb80ed0252 0x114433a87590ea6 0x95c34048378ce6 0x8bc1d280889073)) (q (w 0xf74159483b80f2 0x20f61e583c70576 0x115433a82f70712 0xb54162483f8c56) (w 0xf2c421c3c71083 0x10c1c4817b108b 0x3b4096812702a2 0x114c31586750156))))) (q (q (q (q (w 0x211e41b867108b6 0x4b41c483390795 0x19c431580a901da 0x1124226844f0cea) (w 0xf8c15d83c89093 0x213603a83ca9097 0x213e09581270672 0xf2403a83390e69)) (q (w 0x20fc427847b078e 0x212433b88470152 0x11d441a483f906e 0x1062423c0ed024e) (w 0x2ac4234849870e 0x116c315844d0cee 0x20dc41f84530cea 0x11be23783c6908f))) (q (q (w 0xffc07687830831 0x49a428c837107e 0x21561e3885388f6 0x112433b88370156) (w 0x5fa42bc8510cea 0xf403986e98dd2 0x215c19e80ab0ce2 0xf2c41e82c106a2)) (q (w 0x2ac4238671107e 0x19d42248677106e 0x216603a885790a2 0x5fa42dc2c10681) (w 0x1d5c125818b0ea2 0x4b401e837f00ee 0x19dc425885710b2 0x2ac42886750892)))) (q (q (q (w 0x211c338883f106e 0x19c41ab875690a3 0x215e21982b28eaf 0x104242cc4310821) (w 0x217e41e885d8866 0x19dc33a83890152 0x2144315844f08aa 0x20dc41f88470ce2)) (q (w 0x211e1478616907f 0x20da428c4ad0ab1 0x20dc1ee80a7078e 0x216433a84550c56) (w 0xaca430c3210eae 0x204c31548638742 0x112422788658cea 0x218643088678cee))) (q (q (w 0xaca434c03d0679 0x115433a885910ba 0x21a419d862b0576 0x1d44433883f0306) (w 0x219242cc83710c2 0x2164338845b08a6 0x2186425867090b3 0x1d5c432c2bb0675)) (q (w 0x11f409548678ce2 0x21641bf883688fb 0x21a422a862a90d7 0x1d441c481830cea) (w 0x20fc41b86710eae 0x1e5a435c86b10b2 0x18ac41a80ed08ea 0x21ac229867508b6))))))) (q (q (q (q (q (q (w 0x11243c1486b906e 0x216443586770f07 0x20f433b4859906e 0x19d417c844910d7) (w 0x1d407580ed0362 0x20dc0f280a7025a 0x1b41e3486d90b2 0x10c4438c41310df)) (q (w 0xe2417b82b307ba 0x113c22a86770cea 0x58c0c4886d0c56 0xb0415d81830302) (w 0x21b642c883f106e 0x4b2237c46f0825 0x21d6053887381da 0x116c229862b0cea))) (q (q (w 0x21b641b886d0ce2 0x210a43bc2d5078d 0x1c8a421c3890672 0xf1c1ee82b3061e) (w 0x29c1c48843057e 0x114c31586770cea 0xce4338845b089a 0x210e42c883710da)) (q (w 0x19c41ee82f70565 0x18ac227845b0cee 0xe241e583c3014e 0x21b64218859106e) (w 0xbe443cc4910945 0x63c1c5837f0566 0xf4053817d0796 0x114c22a86710c56)))) (q (q (q (w 0x210c41f886d0cea 0x212a43dc83710b2 0xbfc33b862b014e 0x20dc1ff844908aa) (w 0x19da43ec2ad10b2 0x29c1f1862b089e 0xe2443fc3cb0786 0x20dc43d887d0cea)) (q (w 0x21fc41b487b9086 0xf4315487d9086 0xe2433a82ff08aa 0x216441b82ad10fa) (w 0x21f641f887b0306 0x1154436c86d0ce9 0x19c4229886c90ff 0x21f443f862b007a))) (q (q (w 0x60e41f887b0306 0x1d5c1bf83dd0789 0x11243388677067e 0x29c439867508a6) (w 0x20fe0c18843106e 0x18aa436c06d0825 0xcfa41fc83f10fe 0x116c33b86710eae)) (q (w 0x21ce0c18843089e 0xf1243dc73b067d 0x11341c4867707c6 0x29c43d867105fe) (w 0xab415788730c56 0x210c42c8837107e 0x59c10141838306 0x20de299880a878b))))) (q (q (q (q (w 0xaca41fc3cb0ce5 0x1922421c3dd07c6 0x21661298257049e 0x11ec439c075078d) (w 0x19cc33b862b0256 0x19d4228844908aa 0x1d64227886a90f7 0x103c17b80ed0c56)) (q (w 0x103c1e3486b90f6 0x19d4339812b08f6 0x114c22b862b0cee 0x21ac338845b089a) (w 0x21ae2548678881f 0x116c43dc12d0c55 0x113c43d487d881e 0x103c1c4883d0cee))) (q (q (w 0x21f643e867105ee 0x103c43e812d0eb1 0x19d422a887a90fb 0x146a207c40f10fa) (w 0x1d04435487b8a66 0x1c741ec88590922 0x11d40a787230bfe 0x3b417e82f7024e)) (q (w 0x19cc3ac84510cea 0x1a0420783390306 0x1c762d1867d0b42 0x19d422a884f0c55) (w 0xf2423d884305ee 0x1c7620783390e3a 0x1d4c33b87830795 0x103e20783390e3a)))) (q (q (q (w 0x104a38ec16304d9 0xf1c4218741861e 0x116c31580ed0712 0x114c33a844d0cee) (w 0x103c33884570ce6 0x213e26f8582881f 0x1972435c8430791 0x21643e6487d8342)) (q (w 0xf9c1f285ff0d02 0xe1c33f83c9079a 0x21fe1e581830b26 0x19c419d83830ead) (w 0x21fc33984570822 0xe241e5487f881e 0xcea43fc87f0ea6 0x19dc1bf88818eae))) (q (q (w 0x103c22886730892 0x21fc33a84530ce2 0x19d422886730796 0xe74159487f90fe) (w 0xc541e5873b1107 0x103c338833b10fe 0x19d4219886a8e77 0x1cec22684530cee)) (q (w 0x10c4440473b90fe 0x115c22886710cea 0x21fc39d86730ea6 0x116c430473b881e) (w 0x217a430c62b0eb2 0x103c076875900ea 0x10c442b485f8cea 0x116c076862a90d7)))))) (q (q (q (q (q (w 0x217e33a885f0ce2 0x49a43fc5a10d01 0x10cc159886108ea 0x105442f86750862) (w 0x217e207867510be 0x216433f85330ab1 0x53c1e385ff0716 0x1ec40c1859308f6)) (q (w 0x15722acc5a10d02 0xf341f385ff10b2 0x1ec4340855908fe 0x18ac0c185930b42) (w 0x19c43a8867908aa 0x217c228867308a6 0x1d40934559881e 0x11d442cc3c70b27))) (q (q (w 0x1154315855908da 0x156642f84510ce6 0x11f242fc2850cb9 0x19c42ac873b066e) (w 0x2186076867488fb 0x19d420a847d08a6 0x11f6207847d08a6 0x1d5c1a8837b1079)) (q (w 0x115422d86750ce2 0x156423e862b0eb2 0x18ac19b812a88fb 0x19d422984550ce2) (w 0xc5423982b30862 0x1cec2ac82d308fa 0x3b43c18418866f 0x19d4207844f0c56)))) (q (q (q (w 0xcdc3a986770892 0x103e053862a866f 0x11ce19b8677089e 0x219a23ec171092d) (w 0xc8415d83c30816 0x10cc42184310566 0x11d4094447388e6 0x147e103851e8ab3)) (q (w 0x11cc338845b081d 0x21b419b4473866e 0x11ce19b807108e6 0x103a39dc5a10ced) (w 0xcdc239867508aa 0x19cc2288860881f 0x161a239c40f0eb2 0xa440cf458d8b1a))) (q (q (w 0x12a4240858d104a 0x5bc0b884e10cf2 0x19f419c882f02da 0x185c2d185590b2e) (w 0x11cc209841b086a 0x19ec17487530306 0x19c4052864905fa 0x19cc228867508ae)) (q (w 0x1c42078759066e 0x1c420c416d866e 0x1d6419b80ed02df 0x103c33984510cea) (w 0x5f4252416d82da 0x67e1ab87548307 0x5fa19bc03d0681 0x1ba412843578316))))) (q (q (q (q (w 0x2940938073081f 0x43f685be88e7 0x8d429f458d8556 0x1d4e10d82508b2f) (w 0x16123aac21b0511 0x10a42c347598a62 0x1fb616a82c28f07 0x110622082b10885)) (q (w 0xf1a221c34f08d5 0xe9c2934825870e 0x21861c08413105f 0xcea433c14f0ef9) (w 0x21dc1e5486d85fa 0x22061d1853e90ef 0x14ba3a0c7410831 0x128424748858436))) (q (q (w 0x2226107824a910f 0x129a445c5410b39 0xf1a446c2dd05a6 0xc04208488f87ca) (w 0x224607782848823 0x3bc20c84d30511 0x13e41a2832c9127 0x13d427084c6912b)) (q (w 0xb6400848978ae2 0x46244dc1971133 0x101a44ec0dd0546 0xdc42c6489f81ba) (w 0xfcc1f782b286e3 0xbb406a84069143 0xbb426648a38afa 0x8ac11a8282914b)))) (q (q (q (w 0x22a6014811a914f 0x22ae25683db0ab9 0x18a456c1490e0d 0xb041e548af8022) (w 0x15cc21084069163 0x207e40f81e89167 0x172245ac197001d 0x417985ad0b7a)) (q (w 0x22de2a1859c85e7 0x1b6a45cc14d0255 0x86c29448bb85ee 0x22fe0718128917b) (w 0xeea460c0910775 0xd1c19648c38116 0xa408e48c58052 0x232604b83ba918f))) (q (q (w 0x462465c42308cd 0x1292466c2a7012e 0x119a467c179096a 0x108423348d187b6) (w 0x23561a3846a91a7 0x5fa46bc41b08cd 0x10842c148d98312 0x2376217846691b7)) (q (w 0x16722e1c5c30555 0x2a41e348df8aea 0x1b4e25686d291c3 0x472471c06f078d) (w 0x108423248e5804a 0x23a62b9859c91cf 0x23ae14780d704e9 0x101a401c3d91005)))))))) (q (q (q (q (q (q (q (w 0xb141e148ed8852 0x23c6298858291df 0x1192479c2c70675 0x37420248f5868a) (w 0x23e615b83b691ef 0x16fa47dc4550b39 0x16fe15585d10bb6 0x92a47ec191049d)) (q (w 0x5e425248ff80e2 0x14a2481c4b91203 0x12a2482c5390422 0x1012377c4a30dde) (w 0x1124474490781a2 0x242e06e82789213 0x2172486c261049d 0x28c1fe485d85f6))) (q (q (w 0xaaa487c3c30796 0x15cc47d42ab8b82 0x14bc115853e8b83 0x1084234422b8a4e) (w 0x227e2c0889e91f7 0x24462c080d7080d 0x1352489c06f024d 0x3ac093491585fe)) (q (w 0x246617e8812922f 0x60a48dc4310dd9 0x24760b181838982 0xcba48fc2c10785) (w 0x6340084921856a 0x24961d385969247 0x1efa3a1c44f0e85 0x115444e47bf813a)))) (q (q (q (w 0x22ce22488b2924f 0x1c6a3e7c5750f9d 0xa7c12049298efe 0x206615388189257) (w 0xeea496c2a70479 0x15cc201492f8896 0x22a622d88a89263 0x462499c44911a5)) (q (w 0x11242024935889e 0x23262a988c8926f 0x1672460c3d51181 0x16ac00049398aa6) (w 0x62d680008b57 0x5822d6c5b102c1 0x176c2e841618b66 0x16ce2ed85c48b63))) (q (q (w 0x172a0b0c5d902c1 0x173c2d545c58b9e 0xaae2e782aa8b57 0x1cda000c5bd0001) (w 0x116446645bd831e 0x173e15087ce8b97 0x227a2e8c44d1129 0x4ec45445d988aa)) (q (w 0x1cde22c88c88bb7 0x23023e7c5431155 0x1d414248958aa6 0x22a627e859c913f) (w 0x100a455c57d0b39 0x1c420748c185da 0xa140dd81ae9193 0x24ee03a88cd8512))))) (q (q (q (q (w 0x1b7e2c286df0809 0x132a49ec5510b39 0xbb4204427184e2 0x16ee2d585ba927f) (w 0x23ca4a0c0910771 0xe74417494385ee 0x14a41cf852e905f 0x24b604b892c928b)) (q (w 0x22aa44bc2ed112d 0xc0c19d48ab89fe 0x1e0e1478782928f 0x225a4a4c4291145) (w 0x87c295494b8902 0x173600085cc929b 0x92a4a7c36f0a55 0x4724a8c21d014a))) (q (q (w 0xe2c1e54953812e 0x255e16080a712ab 0x24c24acc5790f45 0x13142c1495b85da) (w 0x1012262c4030a36 0x23c1dc495d81ae 0x294093495f87b2 0x258e0df84f292c3)) (q (w 0x13e42ce496589ba 0x25a62a087cc92cf 0x139627282ab0ba9 0x104a2eac37511f1) (w 0x15dc2ce48f98706 0x222e2b7888a92d7 0x32a4b6c4f50b39 0x15ec2ce496f801e)))) (q (q (q (w 0x13fc176832a92e3 0x1fc621487f092e7 0xae24bac08f0239 0x10122e3c0010b8e) (w 0x23224bbc0d50852 0x15e420148c980ee 0x43c033810a92f3 0x25f61b788c092f7)) (q (w 0x160a4bfc0a1078d 0x1c41e149818a66 0x12cc25149838792 0x120428e4985857e) (w 0x262615f84a2930f 0x262e1e380770495 0xf224c6c48b1309 0x17142e9498f8142))) (q (q (w 0x92a1bbc48706ee 0x122c11545c584b2 0x264e24584d49323 0x104a4cac0a30791) (w 0x174c242499781ce 0x139c17d84d49333 0xcac00a82f49337 0xe1c43842f5865e)) (q (w 0x267615f83c290e3 0x66a4cfc5330fbd 0x87c29749a18016 0x12a416b84a49347) (w 0x269e1a2846a934b 0x122c4c9830f1229 0x26ae1c4881a9353 0x134c4d6c21f0511)))))) (q (q (q (q (q (w 0x26c603d8078935f 0x24ea4d9c0730495 0x6a4279493b80ee 0x260a4dac4dd09aa) (w 0x86c12449b7857e 0x33403280ce9373 0x26f6176832c9377 0xaca4dfc42f08d1)) (q (w 0x258a4e0c439086e 0x258e26a84dd0636 0x11aa4e1c34508d1 0x9449049c5879a) (w 0x1bca4e3c12d0792 0x139c26a46f38736 0xfa41ef82b29393 0x273625b84a29397))) (q (q (w 0x1b3a4c4c4b71311 0x942367c3a1062a 0x8d429e49cf8432 0x274e00580cc93a3) (w 0x14ba2eac5490ba9 0x275e10e89d5871a 0xa124ecc3150565 0x1b412549db8436)) (q (w 0x14e410a852a93bb 0x26be4d7852e93bf 0x278629380770a51 0x4a24c4c48b1311) (w 0x20d24f1c0390292 0xb0425149e592c6 0x27a61ba83b693cf 0x20d24f5c39b0dd9)))) (q (q (q (w 0x29c3de49ed85ee 0x27c60df81ac93df 0xe7e1d3839f0dd9 0x22a24a0c3d51281) (w 0xb044c148a98aee 0x27d617e89e493e7 0x10524fbc2350509 0x2415c49f99382)) (q (w 0x260a004c3b9076e 0xe844f542b98576 0x27ee15e833a93d7 0x27224c0c56f1301) (w 0x1efc15949c985f2 0xbf441986ec93fb 0x27fe05488b09067 0x1d9203fc07f00f1))) (q (q (w 0x175c29a47658a66 0xc3c43145358556 0x28061c684188baf 0x89611283970a69) (w 0x149a470c38b11c1 0x8942c14a038a6e 0x3c420c42258b0e 0xbe436d4a05871a)) (q (w 0x281e17c833a8db7 0x2192402c3531009 0xe2c1e3486586b2 0x282e17489309413) (w 0xfda506c3030ea1 0x249a507c2ad0562 0x14c42954a11812e 0x220e18788829427))))) (q (q (q (q (w 0x155a50ac2050a41 0xe3420945578a66 0x247a50cc0e7142f 0x1b4458491f80e2) (w 0xb843774a1b80ea 0xaf44e64a1d8946 0x287e0c4817c939b 0xee2510c3170565)) (q (w 0x1b944c74a2386ea 0x289610f8284931f 0xf0a513c4290b09 0xdd44bc4a298576) (w 0x28ae217858492f3 0x125a516c09f0255 0x16542ae4a2f8902 0x28ce01c812a9463))) (q (q (w 0x28d617081950981 0x28de29f816709e5 0x14ba51cc44b08cd 0x15f432a4a3b9126) (w 0x28fe46b8414947b 0x51c520c0df0ef5 0x29161f383c89487 0x105420c8475102d)) (q (w 0x29260d589ac948f 0xe241e583390831 0x293621184689497 0x271622689c5078d) (w 0x1372527c1ab0511 0xf5451c4a518916 0xf54225846a9473 0x29562ba864694a7)))) (q (q (q (w 0x23f9c5710fe5 0x36c2d54a5781b2 0x10f421d82b294b3 0x25c62a4897094b7) (w 0xa2252ec2f90db9 0x287a52fc2870452 0xe6c2934a1f83ba 0x281c1594a618746)) (q (w 0x29960fd81e494c7 0x2982533c1ab050d 0x7d40f24a698916 0x3b404c812c94d7) (w 0x207c0c081e894db 0x29c628b888694df 0x29ce14785311455 0x7a242bc3a110ad))) (q (q (w 0x3123fcc1e70ff2 0x7ec0f34a75845a 0x29e60bb84a494ef 0x29ee070814b0251) (w 0xc0a53ec03d067d 0xc4417f4a7f861a 0x2a0e26e8a8189ae 0x16c02f81931131)) (q (w 0x2a1e0c78180950b 0x25964c9848b12c9 0x14a24eac21f13a9 0x156a544c2150a72) (w 0x5dc0f14a8b8b2a 0x288e2a58a22951b 0x41c08481c70041 0x2a461768406951f))))))) (q (q (q (q (q (q (w 0x2a4e06a84550235 0x104a264c1a10991 0x75254ac2b30742 0xd6419d4a9782d6) (w 0x1ff63fe84a886b3 0x298653088e31289 0x70454cc2290539 0x2a7603782849537)) (q (w 0xe744ec4a9f825a 0xb4c4ecc419082a 0x29fe53f833e9543 0x1bcc1e44aa3866e) (w 0x29c3cd46f3867e 0x2a961c488448f37 0xff2553c3870a5d 0xb5454a4aa98182))) (q (q (w 0x2aae1e583c70e82 0x93a54ac7411529 0x2940964aad82f6 0x902558c03d155f) (w 0x3040af4ab382d6 0x12a40c7817c956b 0x29c0954ab78946 0x13744f884d49573)) (q (w 0x2aee16084a893e3 0x126a55ec2d9018d 0x2a8419e4abf856a 0xafc1594aa18682) (w 0x2b0e1608ab69583 0x14bc562c4810935 0xdb618a836c958f 0xb0442d86f31161)))) (q (q (q (w 0xe6c1df86f48de7 0x2b260b8849890b7 0x9ca565c02b03a9 0x72427942738342) (w 0xf1c15f8a94959b 0xf343894acf8796 0x2b4e1c48ace95a3 0xf1a56ac3fd078d)) (q (w 0x4b256bc37f0742 0x132a56cc0ed00e2 0x1bc1244adb85d2 0x14aa56fc24f15bb) (w 0x2640954ae180e2 0x1fde04887f695c7 0xb1a572c067024d 0xb5416342d785ae))) (q (q (w 0x1476241851c95cf 0x2ba626b831109b9 0x2bae01580350bc1 0x1922576c2b7065d) (w 0xd408e47858f0a 0x2bc6499867495df 0x19dc315813b0bcd 0x25062a9894095e7)) (q (w 0x1a4a57ac4e909ad 0xa1a57bc64f0aa6 0x2b3657484d7159a 0x2be633880350c55) (w 0x1dea57dc0ef0511 0x14cc3f8477b81da 0x2bf62cd84688fe3 0x5a257fc375126d))))) (q (q (q (q (w 0x10a43f94b018ef2 0x16c62d884889607 0x2142582c1a502d1 0x97458048518b2a) (w 0x1d7432e87b704b2 0xad441f4b078e36 0x163c4bb849b06ea 0x19d42cd85990b2a)) (q (w 0x19e424180f100ea 0x14a44a28738907f 0x20fc585c67f1613 0x20fe14484c3091a) (w 0x14ac3acc4290eb1 0x123c07880750cea 0xa2441f867b09ae 0x5ac0bd82470486))) (q (q (w 0x72430b81e30b1e 0x2c1c14581c1052a 0x18ac32e8b0502d2 0x1c6c12c826104ba) (w 0x18fa41fc75d0f6e 0x19741508b0783c6 0x942586c09f0ea6 0x19fc29984830fc2)) (q (w 0x19e42ca858f161a 0x7040dd809f0d02 0x10bc3b247e182d2 0xa2c14a8b0d8c2e) (w 0xa640a387e2961f 0x19f42d18677161e 0x1a0433c853310a2 0x90c584867f02d2)))) (q (q (q (w 0x94c12e809f0fc2 0x8b4261848d107e 0xa740a3877e8fc3 0x1f8432487d9053e) (w 0x78a3f0c22d107e 0x6ec0e088518302 0x984132878502d2 0x1e123f0c22d0fc2)) (q (w 0x192414f865d1602 0x51c4df86169603 0x19dc1a3877f025e 0xdc3c385e710ce) (w 0x1e1441f859b03ce 0x644324829f0cba 0x2c46075812c961f 0xbb433a4b138132))) (q (q (w 0x2c5e24188a4962b 0x2c3c58082270e15 0x20fc324829f0cba 0x168c33b470b8fc2) (w 0x19fc299851c9603 0x16542c78205043a 0x1c2c13086810cf2 0x1c2c41f809f04a2)) (q (w 0x1c2e3f8867e8a3b 0x2c3e4bf80c10255 0x19fc2aa82431611 0x89c5844b198a66) (w 0x14cc33f8b1904ce 0x14740c584c3091a 0x62c0c04b198aaa 0xadc24d4b1b8a3a)))))) (q (q (q (q (q (w 0x146a58ec5990b2a 0x25fa58fc5950b1e 0x2c7c1b783cb1082 0x19e42418b1d0ce6) (w 0x1554585832102d6 0x2c6c121883f013e 0x130c2468b190a3a 0x25fc38486729083)) (q (w 0x16540a780c10cee 0x5fa58ec83f04a6 0x2c860958b1f807a 0x10a458f89070259) (w 0x51c58e861706de 0x163c42086711642 0x62c41f809f0b36 0x210658c851d1636))) (q (q (w 0x197430b880d0ced 0x1dec1408147029e 0x29b40bf81df01da 0x2c6c12188410cea) (w 0x1f8441f858f1632 0x6023f0c51d0316 0x62c3f0868104c2 0x8b442f451d8a3a)) (q (w 0x99c14f87e1844e 0x6ec142480d8c92 0x18fc150865d0512 0x964121817b02d2) (w 0x99a406c18b101a 0x21060c582270486 0x217e324829f1251 0x18fc07582a10cb9)))) (q (q (q (w 0x3ac32e490782f6 0x241c324829f1253 0x2c661a38468920f 0x19dc096842f0f0e) (w 0x53c05986170bce 0x217c0978147029a 0x20fc28e89070b36 0x16641a389bc90bf)) (q (w 0x98440649bd8b36 0x147441f890710be 0xa8410c865c8a3b 0x1e1c01e863f04a2) (w 0x1c5c32e480d8ce2 0x4b407587f910bf 0x10bc58c84c3101a 0x2cc30b85e70cee))) (q (q (w 0x4bc0a3814d029e 0x2ce28e883f0b36 0x245a406c9a50585 0x19d258dc83f0166) (w 0x2c6c32e4b1d937a 0x94403989609637 0x2c6c14f86491643 0x26441f851d0166)) (q (w 0xbb445940b3907e 0x90c07582888a3b 0x2c8e21487649637 0x49c0a78a2b0ced) (w 0xa5430b828b0b1e 0x19fc29980eb050e 0x2c6c13086810ea6 0x2cc33d81a9107e))))) (q (q (q (q (w 0x1e1412e825902d2 0xa8631f82a10cba 0x19dc33a814f0ef5 0x12a23bdc42f0852) (w 0x1dec58c4b1b8916 0x51c0a786170cee 0x19c42cd8127025e 0x20fc01b85e7007a)) (q (w 0xadc339477b8542 0x122c2524b258cf2 0x20fc3bd812c964f 0xa7c12c86488ef7) (w 0x644594c65d02d2 0x7a40f381ab034e 0x135c2568a2e9657 0x5a40fa81c50cfa))) (q (q (w 0x19ec2cc859504b2 0x19e40c5816b0166 0x76441f877b120e 0xa0c32e4a2f8542) (w 0x1924133829f045a 0x62c15081d9145e 0x2ca2420c8410d02 0x185a517c1ab034e)) (q (w 0x384174867511da 0x71432e84db01de 0x98c3248169053e 0x166c2c7884104c2) (w 0x79441f877b01a2 0x19ec595818b145e 0x1c2a059c2a10166 0x211433982b7158e)))) (q (q (q (w 0x19c42cc85950926 0xa7c324825102d6 0x1c2c48386788e17 0x1924130868104a2) (w 0x1dfc30b8675053e 0x1cc06f807501da 0x1dec059803d0242 0x20fc04c883f0542)) (q (w 0xa8611682828167 0x1c2e0c8818b03c5 0xc023bdc58f15fd 0x20fe20c8741007a) (w 0x21060f481a70ff1 0x23b614481a91275 0x28be0d2881d050d 0x1a32150c2270541))) (q (q (w 0x1992563c347069e 0x53c0954b2981d6 0x2c3e04f8b0e9657 0x27c23bdc4230ef5) (w 0x10c4578915061a 0x6e40df8a1b0942 0x6b40d9840f037a 0x944076812103be)) (q (w 0xf2c1e382d500e6 0x103a0d9c0ab00ea 0x1cc1288b2d920e 0xf941364b2f8156) (w 0x4ac0c58b3182be 0x2cce0b380ab04a2 0x17413683551395 0x62c0b381bd1666))))))))) (q (q (q (q (q (q (q (q (w 0x5ec16281d91136 0x2cce16a80ab04a2 0x1a041b087cf0cf9 0x8c4e5867700ba) (w 0x29740a885ff0cf2 0x11e417c88688f9f 0x2ac1e3815f107a 0xb1459981b10f9e)) (q (w 0x94c597817b03b2 0x226c1e382d501be 0x6cc09580750796 0x2cc03982510316) (w 0x11ec55a41b38156 0x19f223cc3c703f6 0x96c34084790e7e 0x94c2ca867902d2))) (q (q (w 0xf1c1e6818b01be 0x1cc128817b00ea 0x2cc223cc0ab0256 0x79423c816703e6) (w 0x9440c580df0166 0x6cc03a83c700e6 0x94459680ab0256 0x10a0d9c0ab00e6)) (q (w 0x2c7a23cc84502f6 0x241c42247cf9162 0x9440c581b30f9e 0x6ce055807300ea) (w 0x181224cc7b10931 0xcba44dc6ab07b6 0x166c46a4ab58692 0x16641a389c691ab)))) (q (q (q (w 0x19c433b80ab0b36 0x1cd401e80370bce 0x2c7e01b85e6938f 0x19c2596c1b30e6a) (w 0x49c1e6812f11aa 0x19dc39a803d0156 0x1cd60d989c7165a 0x21fa4e3c0ab10a5)) (q (w 0xe2433f86750fe2 0x185c4e383c711c2 0x49c32e87350296 0x6ce42f80ab0366) (w 0x197439ac29f0c91 0xf1c1e688d4938f 0x2cbe06f8796965b 0x2ae2598c38b1089))) (q (q (w 0x6cc4e34ab9806e 0x1e5e07587969667 0x20ec1e34b359666 0x232e2cd88ca9077) (w 0x2cde20c87410601 0x3ac0538b1f0259 0x20fc43a4b1f9666 0x20fe0d580ef0712)) (q (w 0x9a257ec34715f9 0x20ec10c83c70ad2 0x2ce659980a70166 0x6943f4829d0509) (w 0x3ac5998b3900ee 0x29c0964b399666 0x19dc58e87869677 0x77c4e7867b004a))))) (q (q (q (q (w 0x52c0708b3b0246 0x20fc0d58b1f1672 0x48e59987971666 0x19da49bc421126d) (w 0x273a596c787165a 0xf945964b3d88f2 0x11c1e38b3d04d2 0xf459a812f163e)) (q (w 0x29c59980eb025a 0x1dc1444b1f8166 0x48c0758b1f165b 0xdfc15941239666) (w 0x1f3c0a48478963f 0x273c41d812d0316 0x2ac07587970432 0x1f3e3f4816888f3))) (q (q (w 0x62c3c2821911da 0x11e405580eb139e 0x2cc59981230f0a 0x11e6021812c8247) (w 0x20ee210842f0c39 0x119a476c5330d1d 0x284c5454b339076 0xbbc17583709427)) (q (w 0x293c3f9863685d7 0xa02177c06d00de 0x1df42ff43718426 0xd3c47d4b358e36) (w 0x2cf6072828491f7 0x1372541c1ab1505 0x14c44a74b3f8356 0x132e17684ca929f)))) (q (q (q (w 0x24ba5a0c4210ce9 0x3ac0944b4387aa 0xfee2d083fa968b 0xab4158831908fe) (w 0x2d040838a8f0cee 0xac41fd4b418836 0xfee547847f055a 0x1d945a3c52b0cfd)) (q (w 0xa2c2d08681124a 0xfee05683fb1693 0x2d240838319151d 0x2c7433b43fb87f6) (w 0x19459b8b4107f6 0x6ac33d812700e2 0x2cd405682850512 0xf4012879701d6))) (q (q (w 0x2d1401b85e70f0e 0x205c59b43fb8f0a 0xab41578444963b 0x1464296867e966b) (w 0x100c26685850902 0x10a42cd85990b1e 0x19d411a807105da 0x19ec58e829d024e)) (q (w 0xa2c0ce81ab034a 0xf407582850512 0x185c3c28b450f0e 0xfee075891307f6) (w 0xa1228cc83b0f91 0x14b6078841900ee 0x14aa3e4c7ef1515 0x1c6a545ca2500ea)))))) (q (q (q (q (q (w 0xd9c15943fb87f6 0x7d40b44b4186c6 0x18c25a4c1f9168b 0x1844078852b0eb2) (w 0xa24145829500ea 0x2bd23acc21b0506 0x340634b4b834e 0x25762c0895c969b)) (q (w 0xaca5a7c3750a41 0x3a42094b5186d2 0x12562a4849496a7 0x15ac0cc82e10981) (w 0x2d5e210863096ab 0x1b8a5acc353140d 0x1292170c2e105aa 0x69c0c14b5b8972))) (q (q (w 0x6540f3418382c6 0x5a40d68177094a 0x2c2412541838306 0x2d7e2d1863296bb) (w 0xaca5b0c2b105fd 0x16b25b1c4e70966 0x73c55b45ad8b72 0x2d9617e833c8b73)) (q (w 0x2d9e1af803b0679 0xa6a5b4c5750c51 0x32214cc29902ce 0xb74260429b8166) (w 0xf4c1ec860696d7 0x183c1ea86b496db 0xf6c3014b6d96da 0x2945904b6f8d2a)))) (q (q (q (w 0x2db45b7869e9643 0x2dbe211895c96db 0x1a0e30083d50d05 0x14ba4c5c0ab1315) (w 0x48c4c54b71891a 0x17fc33b83d50ce6 0x126433c498b879a 0x93c15a816b02f6)) (q (w 0x19cc05581b30792 0x16842ff868107b2 0x9bc1e6862b1316 0x1cd415185990b2a) (w 0xa6a0d9c26f10be 0xa6a24cc09f15ca 0x29cc2b6429b80d2 0x263c33983d30d02))) (q (q (w 0x3c15682e505b2 0x19dc30b80690196 0x5d414d814d028e 0x192404f824f0496) (w 0x217c059858f079a 0xa6e137829f0366 0x271a14fc2df001d 0xf3414d814f0932)) (q (w 0xa8c31581b304de 0xab418186d08367 0x166c2c7893e8537 0x106c20985188933) (w 0x195c1a2864a927f 0xc5e18b84da9317 0x9d22e7c0d30b9d 0x33a4c7c28f01a6))))) (q (q (q (q (w 0x14043964a73810a 0x215e1f188568e5b 0xfe615682b107f1 0x291a3c3c7870e35) (w 0x11445114a4781da 0x29ae0d38a6a9447 0x25da451c4531145 0x15cc475497788aa)) (q (w 0x2526229894891d7 0x1752392c4550e49 0x152c4f445d588a6 0x254e22c895293d3) (w 0x13224d3c44d134d 0x112c44a44c98afe 0x25662288958912b 0x267a3c1c5750f05))) (q (q (w 0x154c401499f8aee 0x2b960768b1c9007 0x257a4a1c2ad1285 0x1144204495f88b2) (w 0x2dce2248468963b 0x167222cc45912e9 0x151c3fe497588b6 0x2dd622484668ffb)) (q (w 0x25024bbc57312ed 0xa8c39249418896 0x1c9622889e88547 0x254a1f4c3e90571) (w 0x11344e14953854e 0x27a610f8a8a9387 0x259a264c5010991 0x114c455444d889a)))) (q (q (q (w 0x257e2a2895e9157 0x25b24b3c03d1545 0x1524454496d8ae2 0x114622889789153) (w 0xc0a4b5c54b12d5 0x14fc2944979881a 0x13dc3694a8b928a 0x2a8e20d84128da7)) (q (w 0x2bfa5bbc2c30dc5 0x2a8257fc58f01ae 0x127c5434b7985fa 0x2df62cd88dc96f7) (w 0x177e2ef83470c31 0x79426881bf0361 0x1d9230cc03d10d2 0xd1c2f34b7f851e))) (q (q (w 0x5240114b818ce2 0x18402e82ad037a 0xdc0f284bf05ca 0x29f433883470bce) (w 0xd0c0bd81750b7a 0xf401b8b8085cb 0x1cd458082e503ce 0xb96137885f0eba)) (q (w 0x2df22dec0a51111 0x22b43838617025e 0x19c41a385e7006e 0x14542d186190cee) (w 0x9bc42f83430366 0x167c17246198eba 0x1c8c33a42e58c32 0x4bc20d84210b26))))))) (q (q (q (q (q (q (w 0x6cc2cd846b08ca 0x19dc39a875d014a 0x1c9433a46198b46 0xb96172861894fb) (w 0x211230cc0750259 0x2e06091824b00ee 0x28aa5c1c2290495 0x2bb43394a2b8b1e)) (q (w 0x2e16091867915db 0x2ad25c3c0df12c1 0xdc33885e7056e 0x94255ac025007a) (w 0x2ad25c4c0a5043a 0x9bc42f859b0b32 0x14ac0528618956b 0x18642b089508c33))) (q (q (w 0x2ad43394619843a 0x186401e80a51702 0x217c5c4817b0cf2 0xb94137875d0cfa) (w 0x5ec5c246198e6a 0x166c2cc82510496 0xd2439a80a5004a 0xf433880370bce)) (q (w 0x2ad6137885f0eba 0x4bc2d088d50ced 0x1cd405281b3024e 0xf433880370bce) (w 0xb9433e8ab500e6 0x2ad63ae826f10be 0x96c5c2c1a702d1 0xdd424c824b0cf6)))) (q (q (q (w 0x344076867500e6 0x1cd40ba875d025a 0xadc461826f10be 0x19fc0d9859b0b2a) (w 0x5ec33c81e50c32 0x217c39a8ab503ce 0x2ac5c0449984de 0x1d7419084990ce6)) (q (w 0x1cd455a81e702f6 0xb1a24cc26f10be 0x230e4b386198536 0x2ce412d8169034e) (w 0x3b403980df0496 0x5d40bd875d025a 0x294137885f0e6a 0x7943ae84990ce2))) (q (q (w 0x217c39a8ab503ce 0x108c57f449984de 0x94c39f86788847 0x1654128824b120e) (w 0x19f403986810366 0x1cd43ae849905ca 0x259e09f86168e7f 0x1d7439a80a50e7d)) (q (w 0x1d7405287348e7f 0x1cfc57fc12d156b 0x24843d54b398eba 0x2cc113826d0332) (w 0x166c2cc824f04a2 0x179c1a480250e6a 0x1e2c3388b39006e 0x19f43ae873f156a))))) (q (q (q (q (w 0x9bc42f849905ca 0x19e45c08aec8933 0xd2439a859b0b32 0x9bc42f878b0ce2) (w 0x5ec24c49218eba 0x9401b85e71242 0x217c39f8ab51672 0x1cd4137875d0cfa)) (q (w 0x269426042e585ca 0x6cc5184499894a 0x248618980228e7f 0x28c605289b312c1) (w 0x49a55ac0a50255 0x106c3b24aed813e 0x1d742de87349673 0x1c5c0fb81f302d2))) (q (q (w 0x108c33f45bd85ca 0x3b403a86750a56 0x294456878b0c2e 0x89c09182310ce6) (w 0x7dc0f981690b7a 0x1d742f38671006e 0xd1438b82e50e6a 0x16841364423869e)) (q (w 0x9440c5820302ce 0x1e2c59580730496 0x19c433b803d014a 0xb9439a85e70692) (w 0x16f621185090e2e 0xdc33b81511569 0x108c38b87350b7a 0x17b41a486868847)))) (q (q (q (w 0x22b61ba8b1c8b7b 0x1d72399c0370e65 0x83c12444238846 0x135c57484f2963b) (w 0x166c38a873a9703 0x179c05985ff0366 0x96c0b4871703e6 0x1c5617281910e6a)) (q (w 0x1a02406c80d0951 0x2944d947158e2a 0x2e2e052878b1367 0x166c2d088e70ced) (w 0x108e33a84230366 0x2b7c0ee80ed155d 0xb9439a86810846 0x108e38a875d0e2e))) (q (q (w 0x93c0ee89b30259 0x1d7438b82e50e6a 0x9440bd86788b37 0x9b439f8227095a) (w 0x166c12980b30322 0x155438b82e50e6a 0x1cd43ae80a50846 0x89c05282508847)) (q (w 0x48c125459b95be 0x4bc4658b008e2b 0x37c09586750c2e 0x1cd40d980a501da) (w 0x6ce57f84230cfa 0x1cd40d981dd0b35 0x19f40fc81f502d2 0x1d7417287170846)))))) (q (q (q (q (q (w 0xb9618884f08367 0x92a211c03b00b9 0x86c584459b8146 0x2a2c0bc848c8e2f) (w 0x210a39ac21b1372 0x10a44ac473f887a 0x8340b4475d81aa 0x25660d5877691cf)) (q (w 0x270a4d9c3870a4d 0x3a420a4aff885e 0xa1c14a88e69613 0x3941404b8d8512) (w 0x2e465b68466971f 0x5a4473825b0491 0x2e562cf86389727 0x8644e7806d0501))) (q (q (w 0x2e5e0d281e30382 0x5a412f826b0c79 0x18bc29587e90a62 0x1d4c054807100da) (w 0x69438d85950436 0x94c0d986290f6e 0x104a5ccc0b30bf2 0x18c4142828b1672)) (q (w 0x22c31783d91446 0x273c054807100da 0x18ec05985f90432 0x2e640d986290e36) (w 0x94c3e44b9b8c7a 0x8c429447c98c7a 0x5d40bd8169091a 0x6ac38d821b1732)))) (q (q (q (w 0x6cc31487b7034a 0x5a412d87c89733 0x18a438d81a502ea 0xf225cec7b70366) (w 0x1ee45ce83cd157e 0x5ac0bd82470c6a 0x18a40d585990b2a 0x1c6c28b87b70366)) (q (w 0x2e4a5cecb9b157f 0x2afc5ce8b9384be 0x18a43db81a50e36 0x2e4c3144abf8366) (w 0x69438d8b9b0366 0x2e4e3db81b30c52 0x96c31e83d90f91 0x1c6c5c9817502d2))) (q (q (w 0x1edc0d98629034a 0x2afc31780b30bf2 0xf2c16a88628f93 0x3c43184863878e) (w 0xa240d986291606 0x18a414a86110516 0x18a43db81a50366 0x1d642474abf8366)) (q (w 0x5ec0e4858f09ae 0x18a40d281c103c6 0x2afc5ca47598366 0x78c12187590c6e) (w 0x5a413681a50382 0x2cc0d98629045a 0x90c5cb47598f6e 0x6cc31481a50506))))) (q (q (q (q (w 0x942121c7590f6e 0x1f2431d4abf80da 0x6ac24687170f93 0x2e4e3db81b30c52) (w 0x2e4c55fc17b157d 0x6cc3148283050a 0xf645114b938f6e 0x5a412d8b92972b)) (q (w 0x18a43ac824311ce 0x2e643e442438366 0x1edc0c8818b03c6 0x2df2121c71b0486) (w 0x1b41444759827e 0x18a410c824b0f93 0x2df638d82430366 0x2e4e5c081c509ad))) (q (q (w 0x27724cfc429133d 0x90c0d9862904fe 0x18c24eecb7d0e36 0xa125cbc2e90832) (w 0x18a438d8b998432 0x13324eec9dd0366 0x16642c78b95172e 0x6ac31b8b7d033a)) (q (w 0x277413e863b0f6e 0x2e5e5be81b30c52 0x168431c893f05dd 0xa2c5cb863d0b3e) (w 0x17e40d587b904fa 0x92c04580710f8e 0x9240ba81690526 0x69438d824304f6)))) (q (q (q (w 0x18a44ee8b7d0f6e 0xf644b442ef8366 0x25a6054824a8f73 0x18d45cbc17b0491) (w 0x9ec4b4862f05de 0x1edc38d824313ba 0xbbe0d9862916fa 0x92c0bd807116e1)) (q (w 0x6ac177821b1372 0x90c0d986290f6e 0x2a8a121cb7d0e36 0x5e447342ef86de) (w 0x16124eec24b049e 0x18b24a7c405129e 0x1c2c0b44aa3856e 0x97c0b44b7d8542))) (q (q (w 0x27dc45e4b9b84b6 0x2e760d9827693ef 0x1404241855108f9 0x141428086b688fb) (w 0x2e860d9872c973f 0x9da139c1b304e5 0x15ec3e842778afe 0x2e8e17685d88fa3)) (q (w 0x2445d2c3d51445 0x25c0468602974f 0x81c2a6823c8c07 0x199446885fc9753) (w 0x153411d4bab82da 0x374308423b8366 0x23c3264bad81ae 0x17b22fdc6030bf6)))))))) (q (q (q (q (q (q (q (w 0x182a301c1370272 0xe1c555460b91a2 0x2aae037852a91a3 0x237a5d7c45b0661) (w 0x25c11f48df8366 0x9d60d982749763 0xe3414484d31109 0x22f25d9c0f1140a)) (q (w 0x1c0a5dac7170ac2 0xe8c39c4bb78352 0x1fde0b887f69773 0x3c4502838d135d) (w 0x1a8435986af043e 0x19942b9856f0ae2 0x143c5c949af8aea 0x2b84125450f89ae))) (q (q (w 0x1bc5704bbb843a 0x2ef601a868695c3 0x424082801b087d 0x147e1ba851e977f) (w 0x16725e0c2a90485 0x1440074bc38366 0x1b2c33e4bc585be 0x19540b886b6978f)) (q (w 0x1a2a396c1d50e5a 0x8025e4c5070a02 0x13842644bcb8322 0x16c0c982008993) (w 0x86c2954bcd80be 0x2f4603b88e2979f 0x2f4e15b8503065d 0x17a38ec1670e39)))) (q (q (q (w 0xa8a0e5c1cb038a 0x10ac1554bd5804a 0x2e040e487768557 0x2212215c1ab09ae) (w 0x1c43804bd780e2 0x2f6e012870697b3 0x2f664428bb517b1 0x5ec56ecadd1559)) (q (w 0xaae21682aa97bb 0xa125efc4b514f1 0x2b7a5f0c0e50426 0x2b722b3c17b0ace) (w 0x1d1c0bd84990332 0x273c0368a4e95bb 0x86c5d94be38432 0x2f8e0bd8be29767))) (q (q (w 0x206a5f2c025067d 0xec3fc4be7871a 0xdc0944be982f6 0x2fb627a88de97d7) (w 0x2d4a5f7c2a104d9 0x134c20c47db8fb6 0x2d6e0bb8b5a97e3 0xbe426d4bf38916)) (q (w 0x10cc4f64bf589ce 0x2c0e1478b0297ef 0x263e2ba81b3131d 0x1a5a227c44f1139) (w 0x6cc3e8489d89fa 0x1b441b6833c8fa3 0x2fe6282859c86db 0x16aa5fdc2f90679))))) (q (q (q (q (w 0x18ba5fec031005a 0x69c26d4bff8bf6 0x6e40e284da9803 0xd961b28b509807) (w 0x25c25a8c01900bd 0x150434e49718366 0x24060cc8900980b 0x922603c3cd134d)) (q (w 0x2b7a124c229045a 0x9645394c0982ea 0x303616f80c69817 0x1c8639087c10d6d) (w 0x1f062b885730d49 0xf4c34883470f39 0x15bc354479d88ce 0x15142a586c68d53))) (q (q (w 0x16ee2dd820a981f 0x1aaa608c4210d55 0x6ec14e4c139266 0x79a60ac2850512) (w 0x15cc4a748e591ca 0x10842b98584929f 0x13ae27584da982f 0x1b02354c5730d51)) (q (w 0x1afa60cc5710ade 0xadc36a4c1b9386 0x307600580ca8dab 0x1bfa496c5531259) (w 0x6a42754c1f82d6 0x18fc57c811c9843 0x13d43534c238c56 0x309e0128952984b)))) (q (q (q (w 0x1e7423383d30be9 0x13fc27a868c8f3b 0x18942ef872e9853 0x17ca397c79d085e) (w 0x17a656385e9068a 0x1e7628385050d11 0x194a563c4b9094d 0x1a12615c5530a9e)) (q (w 0x119c2358421068e 0x30be0f981e4985b 0x20e42ff4c31834a 0x17ec04885f89073) (w 0x5d40f34c33875a 0x172c3244c3583ee 0x101261cc62b186f 0x141440743af875e))) (q (q (w 0x119c1d78118901f 0x46420083b8875f 0x940eb440188ce 0x30f645586ae9877) (w 0x30fe28384fb0d19 0x3106338802b0bcd 0x2dca621c8ab0c6d 0x10842f54b738842)) (q (w 0x1a762b7869c988b 0xeba623c5470b81 0x2b221d7c0dd0b02 0x28443154ac9856e) (w 0x5e456f4c498cea 0x313601382a29897 0x313e30985470c49 0x193a628c2a30ce9)))))) (q (q (q (q (q (w 0x26e2349c693012e 0x7f45a84c5382f2 0x11a4183840696a3 0xf4c4994307883e) (w 0x1904245864298ab 0x316606e864698af 0x274a62dc01b020d 0x13a40e649d384ba)) (q (w 0x1a7a0e6c0190352 0x31a34fcc0f180a 0x1b52602c3a10752 0x15cc35346d58aa6) (w 0x31761498168981f 0x13843464c5f852a 0x15443264c618d16 0x1aea326cc2b0d2e))) (q (q (w 0x1f0e3e186970a96 0x30ae31e85430c69 0x21e1f880870191 0x17a1f8c207169d) (w 0x5fa631c1eb004a 0x10843524c65831a 0xa5c0e3810698cf 0x31a661e86a0838f)) (q (w 0x19d2635c7910b39 0x217c2ce4c6d9446 0x31be09a861690bf 0x1022485c1a11215) (w 0xbc62be80db05e2 0x1972638c57b0cb9 0x6e40b44c738aea 0x31de2a6862698eb)))) (q (q (q (w 0x31e62a685490ca5 0x31ee1e982b70e6d 0x193a63ec7290b39 0x19a263fc6ab0a8e) (w 0xe6c1fb4c818aea 0x320e2b8863687ef 0x1d3231dc57b0c75 0x15bc336474d8aea)) (q (w 0x151c3374c858aea 0x15cc2f54c878c8e 0x32262b986a28bd7 0x1b12645c1390bfd) (w 0x191a646c6570a8e 0x1002647c64f0b02 0x1162200c3d5011e 0xf6c3484c91806a))) (q (q (w 0x15f45484c938c02 0x17d41ed85dc9523 0x119c2348c93068e 0x19d4151865c8beb) (w 0x29440df89929927 0x325e21085f4992b 0x4ee09d81430bf1 0x4ec2f081390bb9)) (q (w 0x17e61ea86088277 0x1a6e34d85450d89 0x19f22c3cc610b0d 0x15c46404c619386) (w 0x326617e89f09903 0x123a64dc9330d45 0x8744b44c9d9896 0x32861cf8738993f))))) (q (q (q (q (w 0x30b2651c4211385 0x17d464b8c451136 0x226e25083ca8beb 0xff2616ca1d0791) (w 0x150c35d4c978562 0x15243634ca58a82 0x30b61608c2c994f 0x247e1608a1d123d)) (q (w 0x1af2654c8c9078d 0x1674652cca5194e 0x32ae60c859c994f 0x2a4656c219081d) (w 0x1a242a4868e995f 0x32ce05487c49963 0x2e7265ac2c10791 0xf043f64cb78342))) (q (q (w 0x222604d88889973 0x2cf20bfc17f15bd 0x6542524b3d8436 0xbec4f24cbb82f2) (w 0x177e21785de93cb 0x17de2fb83d50c35 0x186e30a8b230cc5 0x10a5d5cbab0cdd)) (q (w 0x2ac093812b1436 0x32fe0768960997b 0x16402f82df0021 0x25761b7895c85bf) (w 0x1c524bcc30f12f1 0x73c5e347158156 0x2f861498be0978f 0x9e2619c2391865)))) (q (q (q (w 0x6cc47542798366 0x9de0d9827691d7 0x25ca22bc45717a5 0x11245b7497388a6) (w 0xbc622a82f096df 0x2ec222ac06f0db1 0x151413546d98aa6 0x27de10689f684d7)) (q (w 0x732224c44911f5 0x140c36a41cd83fa 0x1b561168b8283fb 0x9ca28fc5790a3d) (w 0xa9440742738afe 0x203e2818ac88aff 0x242a1f8c57907e1 0x141c0e9457d8afa))) (q (q (w 0x1cb60d9872c91f7 0x157222dc45b15dd 0x59439a455d8a86 0x242e22983308e6b) (w 0x1ffa225c44b0e5d 0x122c293472f89fa 0xa9e15386d88fff 0x73236cc1b31751)) (q (w 0x114c54841cd852a 0x147e2a9851e88a7 0x203a548c2a91921 0x154c1f8480f8a9e) (w 0x15f60d9857c87e3 0x116a396cb9f0e59 0x266c4f2445b8552 0x15de2bb872e93cb))))))) (q (q (q (q (q (q (w 0x6ba397c34708ad 0x3bc4b04ac98372 0x2e0e0f78ba095df 0x18d2262c56f0989) (w 0x14144b84aa39546 0x288c15b86a29753 0xd2422b4bb18776 0x2e02648c02b17a7)) (q (w 0x304c35a4cc18392 0x19841e986649827 0x187e3f8861e8cc3 0x1b3435c85030d19) (w 0x1aea366c59d0d1b 0x1a62661c6c109fa 0x1f34661489d913a 0x140c34347cd8b3a))) (q (q (w 0x13442d44cc38d5a 0x13f43524cc583ca 0x15bc3634cc78d46 0x332e10c87149993) (w 0x1792666c5431785 0x210c4774ccf8892 0x30b2668c38710ba 0x2674159491f923e)) (q (w 0x334e045845a933b 0x188c33685cf0d81 0x6845d68b9c8b9f 0x184431b8631051e) (w 0x822311cc810c52 0x75c0db8223030a 0x6845d0857d04ee 0x82627f8688836f)))) (q (q (q (w 0x88e33584f70ccd 0x19ba2bec63b0c51 0xdbc4af46378cc2 0x198610288208c77) (w 0x1c02091c1231461 0x2a43c046c18152 0x20861a284568e03 0x179a4afcc8b0c55)) (q (w 0x27dc5454bad8286 0x86c374875299ab 0x335e0a489608dd3 0x273a66cc0a9081d) (w 0xd5e04d87c706ae 0x22e266dc14d0ef9 0x1dc12848b9806e 0x337e22e85a499bb))) (q (q (w 0x166a670c77b0c2d 0xf6c33985ff0166 0x97460e4ce387a6 0x4d40728616983b) (w 0x339607581358c56 0x312673cbad0bfd 0x19ca674c07b02a6 0x33ae1e683d3078e)) (q (w 0x9e2637cc6f0c55 0x2a44e74ced840a 0x33c610c828899df 0xb8c0624cf38356) (w 0x3402d42e38192 0x1b9415c82b299eb 0x2fc13642b98f7e 0x94403c8175045e))))) (q (q (q (q (w 0x8741c58c9f11c2 0x51c5764cf78152 0x1a3e15b868e99f3 0x19cc30b80d50ef5) (w 0x13f433d477b8cfe 0x338c2334cfb8cf2 0x1edc0528cac99c7 0xf4c64d4ca7994e)) (q (w 0x32bc65385050d2e 0x108467146978c7e 0x1c743e74c9b8432 0xf4c44e859c994f) (w 0x19ea44ecca51266 0x32b633c867f1152 0x1a5e34b8cf31936 0xa240d5848d19a9))) (q (q (w 0x14c460b4c9b8436 0xa2c64d86e915c2 0x19d434b821b050a 0x1a3e34786ba8d2f) (w 0x217c35dc5050cf1 0x217e34b8ca50c7e 0x87466c8c550ce5 0x6cc32e485f90be)) (q (w 0x19cc1e988d299ab 0x338e0d98cac99b3 0x96415c84d902d1 0x33f61ed85ff0ce2) (w 0x33f467fc5030cf1 0x32942478bc319c6 0x33744b481750cba 0x2a44998ceb00ee)))) (q (q (q (w 0x1a5e42f869719b2 0x217c34b8cf719b1 0x7e40ba81e28d2f 0x15cc34b867490bf) (w 0x106c3ed46978cea 0x120c46e84670c2e 0x19fc33c8ca50cf6 0xbf40218ad88fb7)) (q (w 0x106c5a98149082a 0xa2c51585850c2e 0x2fe43db8aef1732 0x19fc2998cf30c7e) (w 0x19e465286970fb6 0x1e022c2c67f0a66 0xf6c33985ff0146 0x16143edc3cd07a6))) (q (q (w 0x62c13645858d2e 0x104a515c7e90166 0x25c432e48c99192 0x19745d4867e95df) (w 0x105426f88089753 0x140c33882fd09aa 0x14cc33c8aef19f6 0x23fa404c48f0cfe)) (q (w 0x140c32f48ff80ee 0x16144044aef8cce 0xb6406545858d2e 0x2c94338480985aa) (w 0x1a5c50b858497f3 0x33662a186788b0b 0x106c34b87db08cd 0xe9c39c45858b0a)))))) (q (q (q (q (q (w 0x338e10e89510a56 0xa72104c2090d6d 0x6ec03c86d50202 0x2e4267ec2190512) (w 0x2e646578cfd0136 0x1614464841b190a 0x1a3a5c8c45d0d2e 0xedc15a83590ade)) (q (w 0x32bc34e83d30b12 0x102c1ce844713f2 0x11744648b9106de 0x161460c899b190a) (w 0x33cc247869719be 0x16162c28c851832 0x1a5c20987db11ad 0x1a76402833a8d1f))) (q (q (w 0x161434b838d0d1d 0x1a3e0728b328b0b 0x394121877b0ce9 0x227433a469781d6) (w 0x161234bcc190d2e 0x21bc34b477b8d1e 0x1d43bd83cd0b0a 0x335465546978b0a)) (q (w 0x306444e477b99f6 0x198a3edc69719aa 0x30643518cc7199a 0x1f6c129896890df) (w 0x3354039886f0f9a 0x1a5c60c8ca50b0a 0x1b403a8cea8d2f 0x1a5e2c286970f9b)))) (q (q (q (w 0x1dea3edc42f0c2d 0x32942c2869701e2 0xf2c19c81e48d2f 0x1b403a850f09ba) (w 0x143e65781ab1506 0x19ca3bdc375126d 0x1a5c287868f07a6 0x16140788585091e)) (q (w 0x1f3446986748a1f 0x1f6c41b468f8b0a 0x321432e867f0c2e 0x1614287868f01ce) (w 0x13f4281868a8a1f 0x202416342098412 0x1cc03a852e8d2f 0x143c2c2848d0f9b))) (q (q (w 0x211438f855a9013 0x33ac29882531942 0x1b403a852b0496 0x143c404868f00e6) (w 0x25843db450f8b0a 0x4bc4b04585825e 0xd5e1ab895e8d1f 0x20262a1874d0b39)) (q (w 0xd5c33c88378a0a 0x143c2c2868f0c7e 0x21be09784728b0b 0x19e409a88370c7d) (w 0x143c2c2886f0f6e 0x20de0978cbe8b0b 0x21be31f8ba90cf1 0x1614437883706ad))))) (q (q (q (q (w 0x26c4d843578a1e 0x257c1ab838d043a 0x143c2c2883718de 0x161441b8c6f01ce) (w 0x20bc21f43578a1e 0x19ec241887a8b0b 0xdbc60c85430cfe 0x19e4679821900f2)) (q (w 0x31bc4af807b0136 0x202666a880890df 0xae466282d70a29 0xec1b086db067e) (w 0x202467d85030ce2 0x257c22e8af303f6 0xd5c347867910de 0x145216bccdf0a1e))) (q (q (w 0x10fc1568315097e 0xa5c00c81c9020e 0xe140ba8259177e 0x87403c82510496) (w 0x26c03d82d71936 0x257c5798c6f03f6 0x143c097845d0d1e 0x179a16bccdf06ae)) (q (w 0xdc347c6170282 0x4bc03680df0256 0x227601d8a649013 0x33ec28181a70ce2) (w 0x5d412c8169116e 0x1cc03682510496 0x19e409a8cd50e9a 0xb5c404895f15e6)))) (q (q (q (w 0x337c1ab850f08ba 0x20dc64d886e826b 0xb5e2878357026a 0x19c401d836116c9) (w 0x19fc4458cfb0a06 0x2bcc16b8cd50cf2 0x4d441b8cdf08ba 0x1e216bc50f06ae)) (q (w 0x1ec16b838d043a 0x20dc637895f0136 0x31bc073850f026a 0x4d62878135106e) (w 0x276443642d78d02 0x86c395435785fa 0x7a40c88b048a1f 0x11d4209480983ce))) (q (q (w 0x67c1be883c90df 0xe2c29748c986a2 0x2c7c41e48d3843a 0xc4441a48d79096) (w 0x27660548aa49363 0x20d24aac0a912a9 0x5ec5904a6585f6 0x24046254aa5997a)) (q (w 0x27cc17c8842963f 0x30cc5ff4b338ea2 0x2ea604588b09723 0x28363a8830f1419) (w 0x1234417838b0455 0x8ac4418962977f 0xac5c14bff905e 0x2e0e41f82888057)))))))))) (q (q (q (q (q (q (w 0x25fa619c38b11dd 0x10422c9c0a10b26 0x2822208c2b10702 0xe343914a09814e) (w 0x326e0e180229897 0x291a650c05b00c2 0x2b043644a4785fa 0x164e1f385928d93)) (q (w 0xf0a655c3030681 0xa2c65b4cbd85a6 0x33162a38654996f 0x19222cec16d0b39) (w 0x13e435f48399072 0x68447d4cc79852 0x191c2bf866691f7 0x19d4581867a999b))) (q (q (w 0x18b2581c67d0c2e 0x23da621c6311886 0x33ae1b788f782da 0x192467ec5510cf1) (w 0x340e0b688c09a03 0x18ca682c16d18d5 0x4ee09d86070c06 0x18aa301cba30c71)) (q (w 0x4c630b85ff0262 0x237a303c16d1221 0x5b423348df82da 0x331666286c29223) (w 0x114a301c6030d4d 0x1ff2138c2ed04e2 0x2574477425784ae 0x5b40d988e88ffb)))) (q (q (q (w 0xc6c41784449a0f 0x249a684c9a90916 0xabc21f4d0b811a 0x5b458c4d0d855a) (w 0x19c427f867a9a1f 0x19dc58c85e69a23 0x310a58cc16d0ce2 0x344e31a86270aa2)) (q (w 0x34563158ba30cf5 0xc6c2c24d178ce2 0x341a2c2c9a90916 0x150c68349a99856) (w 0x33fe67f86709a33 0x26a268bc41b1a2d 0x1614477836f11ee 0x9bc3a6841b1a2e))) (q (q (w 0x167c2d18a091a1a 0x161467588ee9353 0x106c4d4862b1a22 0x2824686826f0e9a) (w 0x1aba4d4c6750b46 0x193a675c68708a6 0x5b44ad4d178aa2 0x10ec21e8ac092b7)) (q (w 0x1e0c1b78c4f0786 0x323466284e112b6 0x341c33888e10836 0x336434047839352) (w 0x19d43c18bbe9583 0x30a4663868a8f07 0x1692627cd071853 0x1e0e4d48c290f06))))) (q (q (q (q (w 0x282a138c4e104e1 0x8ac4b18a0b86de 0x106c346848b105e 0x1d345e1482f82da) (w 0x188268dc16d04de 0x2cd468488ef12ba 0x20bc68d85430836 0x18860b689a90f06)) (q (w 0x106c4ce8a0b12c9 0x10f433c895d82da 0x346c2a186210876 0x18864d48783105e) (w 0x2cd468487fd0c49 0x5b431087830836 0x257447087288c43 0x346c310843b087a))) (q (q (w 0x10ee3c189a9105e 0x33640b6868d1785 0x2f0a310c26f0e9a 0x188434047fd82da) (w 0x1e0c4d4843b0b0a 0x18863468d068877 0x19d20f7c1ef0afd 0x26a4627443b8876)) (q (w 0x342452d85848f07 0x188421d87831312 0x168421d46219352 0x19f4138867a8877) (w 0x1fcc30142718ce2 0x9c450486710cf6 0x1d3420d843b0b0a 0x18842c889a904de)))) (q (q (q (w 0x1a242a8864a8c07 0x1adc2a886548c43 0xdbc47b862a8f07 0x3434301841b11de) (w 0x9bc3a6843b1412 0x180e4e186328877 0x20be35c85510cad 0x19d24aec5510bc5)) (q (w 0x5b4234443b8876 0x2676236843a9313 0x106c3388a431a29 0xe841fe85850882) (w 0x19d421d899d1a1a 0x282e3f9867c9353 0x19dc50588f50d7d 0x30a4338867504e2))) (q (q (w 0x106c2c289a90b3e 0x10ec1e6826f0e9a 0x19e2138c16d133a 0x19d467f86811a32) (w 0x257c23348f584e2 0x11345c38d009353 0x2444097859f0cfa 0x19dc1e681b30836)) (q (w 0x23d43a686710882 0x9bc21d899d04e2 0x9c44d4867684e3 0xf3420d88f507da) (w 0x9c60b6843b133a 0x113430681390c71 0x1a8a21dc16d08ce 0x5b420244679a2e)))))) (q (w 0x1abc30586c2880b 0x3312305c16d1156 0x19da305c60b1182 0x5b408c460d98de) (w 0x1ec04e80c68233 0x1183 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27447607302),(4,6612357715470792692375182931247176),(21,4169446089253156413457),(63,7859258829188887683222),(67,75263491412736369298186390),(89,12416393279),(140,279240771163602966),(145,968374535937318975),(152,86871888822305),(154,9150620989087667724382),(157,1008893188151312417),(176,218256548134952),(182,95),(183,120410080493719),(191,1035929081647317160),(193,337599989592382756699835463724360445288590),(207,123709286916303),(209,1049405241550602296),(217,516155),(219,155187038371333133350957085956023104258062),(227,544750745893543643508466991252),(229,8744693534779314937998),(230,8892389092256384262289),(232,33249260347934903160397866),(247,4169428061659701846030),(254,3800470679781707800623),(260,128658297176175),(273,1080990366889271354),(274,302093641566565314099669467208),(277,1117026313418997970),(285,517946396499173414),(289,10603716638),(292,103916131229862),(299,571996609764109536384212213782),(308,136351858475160),(309,544999332425170969),(312,8966113035201688485947),(313,481918149437308975),(314,549472143847866394),(315,481918149437243418),(316,549471593488007194),(332,12685099164),(333,1053962173465305230),(335,114910240571529),(336,102816753819818),(337,409860003831472142),(339,391843957598109727),(341,222657614946376),(348,118211393192089),(363,1117019163706794078),(367,53198934889711963091353740),(368,1094503917571219657),(369,55616786528941771532173456),(370,130307833028780),(373,27506272503543844001349638),(375,120406858768467),(376,481935193410887691),(377,3911061066183834943494),(378,6693467548053696636604553487810630),(387,36875816589984887401087002),(395,1058460825156141226),(411,932356186829086879),(427,8670956116774760267930),(428,1085481323207401670),(434,132505379938449),(438,72543814313632103021019278),(440,846779546430947482),(443,4206317070399367184467),(463,1103511116020621519),(471,1967626492090249233019706968113183),(482,1080963428250878096),(500,136903627759817),(504,4243192539750297198647),(507,9150593986187843231944),(508,1008925627905581208),(509,102816552321087),(512,2393564522011632934011561415270425),(514,549489738181656602),(519,1035928531555958934),(520,8966171583096624423118),(529,62871780364736984255660168),(533,1080993118353318063),(541,39880044870635501685163546376026054718),(544,123160135155868),(545,4169401061505165950993),(548,508960090313981969),(549,74961001577306090384318496),(550,4501537040870077489214),(551,3579078210303484485654),(552,517964540790104138),(553,481935743771074586),(554,12617998487),(555,463918595744325646),(556,3210012709596625575950),(557,355810211233259542),(563,1035947773277429850),(567,68010157995616555272192150),(569,1035928531287408799),(572,7600842272125008134288),(574,4243233079294842822703),(586,4243246590093725286470),(588,9150666051479267508390),(600,8338468814851498491950),(610,292188912363351642918806577234),(612,508965588342104111),(613,36876296268389995665547306),(620,8670987641972487217325),(626,33853944816845430664527916),(629,1058458625931321514),(630,8892375592454766067885),(647,8966158060200966676649),(652,123159933321309),(654,481938492550144026),(655,4280162589091381600311),(662,120410080772283),(666,36272091640008665385730100),(683,545000433816240216),(684,1013431422864801934),(686,544992736429408312),(691,1121524415823536303),(699,517972787932512298),(702,1089973375009251358),(703,463901001410535438),(706,73450914551758039910400206),(707,72544183180912846174797884),(710,378344154972897286),(713,1013428124397068441),(715,136355885252797),(717,968375087236792473),(718,67078129041470),(723,26105430022),(724,1035945575932575886),(725,27179171846),(726,168778524885032),(728,213862662881379),(729,3187015),(732,1040455772025569327),(733,4206118886174890213382),(734,8265069165717538734161),(735,195168951697480),(736,531485235276660767),(737,224306009833544),(738,824258249557745814),(739,3763487111394866839558),(741,391843406298734618),(742,22749986822),(743,73148646000666861388554271),(744,508960089509019662),(746,4243215057748501389391),(747,121510599155912),(748,414381198463688735),(749,3579024168757156331537),(751,7600761199081552584785),(756,1080977169931051089),(757,119856432111632),(762,614084153543460798323030212640),(763,7895909108658951888924),(764,8486186877131357364311),(765,963870386016215063),(769,67705675578503866731462686),(771,414381198463688733),(773,22655884870740467096357990223223405485505963868192),(774,123155906789409),(780,70730646931632093518160014),(781,65893320060420780015976506),(783,67705601827569014437273659),(784,1035941176207663182),(785,70730204065628346663690270),(795,9150593984536695742522),(797,950326047667380249),(800,131956831797359),(801,131957100232815),(802,1053965465556877359),(806,126458199982199),(816,7785332210516859183202),(833,7896134288640320413774),(838,131956832059503),(839,85771571437601),(841,8043744286519219970071),(843,69521130730622216419066004),(845,1117024663345487984),(846,1085484072322023622),(847,136355683942519),(852,16242131067),(861,15435948079),(864,1094492919501881527),(868,73450766923757856256327884),(869,95667176218673),(870,72544035606960258243346494),(871,14832836817),(872,113813011112078),(873,544997684231815238),(874,103916131229846),(875,9150621011629736509529),(876,517946396499173398),(877,1058459725644046478),(878,932357836364963985),(879,463043376393233097035673722962),(880,8264979067335235330075),(881,1094503917638443206),(882,119311441690777),(883,544999334170386520),(884,8966153550553756844182),(885,4501537040870480265278),(886,1058466873409683663),(887,9150666051479267770566),(888,1094495670428688586),(889,1040449725315334286),(890,977397681265098894),(891,116562259992721),(892,133603012305049),(893,8523418188582915293334),(894,8966158066798841749654),(895,1058448728514674830),(896,120411020517559),(897,1094478076094898346),(898,87971601817742),(899,10738720910),(900,4464643554371925893176),(901,101716571013289),(902,133603280773279),(903,932355637073027214),(904,453139857111976738960301637702),(905,1049405241550602328),(906,968374537145278527),(907,9150679559526753444023),(908,10603716663),(909,12215107647),(910,136351858401432),(911,136354878636151),(912,131957100691567),(913,120960977617055),(914,517963990832963654),(915,136353804632183),(916,136354878374007),(917,1040440377856114857),(918,70730646769417284110114830),(919,3800466176182080118798),(920,1013423728900579470),(921,1013406134097330321),(922,74962366987671961165291689),(923,396364600662482975),(924,136355885252793),(925,2039904),(926,36574359983911165934223398),(927,1013431426757615773),(928,120410617782426),(929,436879402505281550),(930,88521223381088),(931,1044962122311065775),(932,5903647201614279065630),(933,932341340871843994),(934,14631256187),(935,1013431426891784399),(936,1040449725382910154),(937,1094477526070509718),(938,1094477526070542490),(939,123709286916174),(940,436897546594656281),(941,1117005969500332110),(942,517963990765395997),(943,14362787959),(944,963870386419589150),(945,1040432131183337622),(946,66528171753532),(947,213310893555784),(948,1117010367815278650),(949,1117010365936230430),(950,1013429225385042039),(951,1116992773750186014),(952,1080977170870689822),(953,13825351791),(954,16107815023),(955,12617998506),(956,103366643802285),(957,4501523521274699767834),(958,102815075917977),(959,87971601784890),(960,120411020517526),(961,1053968768856678506),(962,12215238719),(963,100065155334207),(964,1062978718233223343),(965,932341340804694166),(966,16644980855),(967,16643973175),(968,16644489335),(969,16241320023),(970,16242098295),(971,118210050654367),(972,1094504467595583658),(973,120410952958111),(974,126457662529583),(975,1094503917571162290),(976,968388282987126926),(977,36876480672772091640733722),(978,1085494517078286505),(979,7674777888649368551568),(980,1080992564033478686),(981,1044962120432017583),(982,1040432130981970062),(983,531487985331060798),(984,15100354663),(985,13825335343),(986,13825851503),(987,11678236735),(988,544998782669357081),(989,8634085096041432768608),(990,118761685950614),(991,14430150809),(992,15705260155),(993,133056343752823),(994,102816686727318),(995,102816686727321),(996,102816283967639),(997,129206173802669),(998,16309305499),(999,842274846687953050),(1000,517946946456313882),(1001,4501514521223344439338),(1002,716158662750707862),(1003,968361341596418201),(1004,136351858475181),(1005,10469777501),(1006,4464643554371925639193),(1007,549502933797789788),(1008,101716973535290),(1009,87971601817750),(1010,4501514521223344242730),(1011,113812742193233),(1012,102816753819802),(1013,33249407921889691792883726),(1014,119311374598343),(1015,1116979576859156510),(1016,544998782937817117),(1017,62129588371516),(1018,4501550554418946654258),(1019,299617156619161784526542594073),(1020,1053944579131490446),(1021,1008927826727501980),(1022,67078129041467),(1023,1099011915513651410),(1024,990912328639144095),(1025,544999332425162777),(1026,132505379938511),(1027,33249260347934903093248014),(1028,6899915548466227757198),(1029,549502932388110365),(1030,1040455773099507878),(1031,3837386685927263756335),(1032,1058448728581857422),(1033,120410617757855),(1034,120410953302203),(1035,116009215451290),(1036,4464643520833666670617),(1037,120960977617083),(1038,103915594293390),(1039,96218677321870),(1040,4169428084752130891790),(1041,1094495670428672202),(1042,1094495120471548054),(1043,1058466323049865370),(1044,1049405241550372920),(1045,7416487435123968778406),(1046,113810124955694),(1047,1080990366620901488),(1048,1103448437078949944),(1049,129207382008015),(1050,14765744330),(1051,120408805466145),(1052,136351656902713),(1053,119857237205085),(1054,8302003222551797006486),(1055,8080642281020750913695),(1056,837765749569536142),(1057,123709622509772),(1058,1035946125889749142),(1059,10469482555),(1060,1094495120404332698),(1061,1013428127551529110),(1062,118210788810902),(1063,130300316123228),(1064,8486322025807343861928),(1065,1013429223841546390),(1066,8302003222548575371414),(1067,1013431426891849943),(1068,972895727750733974),(1069,977399330801049742),(1070,1058469622188753101),(1071,1085468127255675049),(1072,1094498968963555482),(1073,995413729243398294),(1074,1085485721589465289),(1075,123707608785049),(1076,936862535503962271),(1077,123709890977992),(1078,1058466322915647686),(1079,1013430326775783578),(1080,1094495670428696791),(1081,118761685475478),(1082,120410952949902),(1083,118211594494102),(1084,1089999768255258822),(1085,4501550554418946785362),(1086,102261762416683),(1087,1843320),(1088,136355885293748),(1089,121510196502728),(1090,1094498968359362743),(1091,133056142303399),(1092,101167352160409),(1093,544998784213172286),(1094,127007620407462),(1095,1121520016703504534),(1096,986391685037965471),(1097,71032767710572707816292511),(1098,436896997308817433),(1099,508965588342366287),(1100,109412682498185),(1101,8523418197380820164758),(1102,1085481321395208337),(1103,116011094728882),(1104,123709622419609),(1105,3948017612972643049501),(1106,36876296263881448235851818),(1107,134702725243050),(1108,517972787932676158),(1109,531483586009358398),(1110,4501523517975896342554),(1111,515043509127709532471063355532),(1112,1040449725517127830),(1113,53332421459994),(1114,109963579097225),(1115,4501550550020094935102),(1116,788217356233130129),(1117,986402131606118542),(1118,1099011914909311159),(1119,986376289995956366),(1120,7969961801733878521992),(1121,579425459663930110099156361358),(1122,33249039131134402605867025),(1123,28412671625748202878320657),(1124,8966131047950527881366),(1125,3579078226248483471389),(1126,1053945129088696474),(1127,1085494518957400233),(1128,1094495120403939478),(1129,133605831139511),(1130,3579064710501799034897),(1131,1013428127551553686),(1132,126455716888743),(1133,549502933462163547),(1134,436900846807285789),(1135,7919747131),(1136,133605160050871),(1137,118761685926067),(1138,435807790457804401714437283862),(1139,842273747646120104),(1140,531485235478224958),(1141,50031738896413),(1142,1089984367642452046),(1143,8486475169637500305608),(1144,134698362568796),(1145,8486466158589753508040),(1147,4501419935184131153951),(1148,120960977641626),(1149,32341680539510592244146190),(1150,824256049930616982),(1151,14161477815),(1152,1040455771153162409),(1153,1121523315976364201),(1154,1121529913046130869),(1155,1040423333815083071),(1156,531485235679551550),(1157,4058693567217867997198),(1158,1121496923670519958),(1159,614085967264501865862003212471),(1160,53332488683552),(1161,98417029406874),(1162,8707921672962785788108),(1163,102815075917974),(1164,1058466323049865375),(1165,8670983144970466771151),(1166,614090803558139179633424580781),(1167,9150666051479267893455),(1168,111611974221965),(1169,109962371203209),(1170,136355885326525),(1171,409860003831472150),(1172,10671579194),(1173,4353697344013394558998),(1174,391843957598208031),(1175,4353868498943659786262),(1176,423388948615282762),(1177,53332421574688),(1178,3578947591070816616470),(1179,549492486960726042),(1180,4501501001627026833463),(1181,128657021952174),(1182,4501501006575298920503),(1183,1008921775722152029),(1184,436896998114123801),(1185,8486488679886492393677),(1186,133605831123122),(1187,8634058125577939419334),(1188,481935193209561117),(1189,1022379245001465935),(1190,134156727763131),(1191,73448811005867911578877978),(1192,133603012305055),(1193,391843406298734606),(1194,133605092802743),(1195,1094501717474140319),(1196,129205234262191),(1197,481935743771099215),(1198,819734305005428752),(1199,86871619936289),(1200,100616052662426),(1201,1080993118353596618),(1202,8966198612941531087050),(1203,85768416796697),(1204,118209849516210),(1205,4243246591742388658238),(1206,531486885618106430),(1207,534850550051423518200377278608),(1208,517974437200117819),(1209,481935193277063238),(1210,4501537039219601948703),(1211,50033282244637),(1212,128657693171867),(1213,990895282853224588),(1214,63775338472162517446254671),(1215,972895731106177177),(1216,66528171884636),(1217,14497276102),(1218,1085494518957662409),(1219,8375371313497647243314),(1220,53332488618016),(1221,8855364996965891448886),(1222,8966203116541158547657),(1223,32438948716573),(1224,9150679564477508780242),(1225,1094504467595583690),(1226,972895730301067417),(1227,120960977617053),(1228,222108463186019),(1229,1085496717980950733),(1231,4464630041924447461405),(1232,70124486732194071539032209),(1233,133605831098555),(1234,127008761258150),(1235,508960090113040416),(1237,120960977658043),(1238,133603213525146),(1239,15033393248),(1240,130306893635789),(1241,1099011914909573335),(1242,8855495625551522644155),(1243,127008090284233),(1244,1094477526137757862),(1245,972878685320454280),(1246,32342344752912631104413710),(1247,436900846270414877),(1248,121510733349021),(1249,508960090381475872),(1250,64987511112390551941013536),(1251,12483739711),(1252,1085496717980852429),(1253,136903762043084),(1254,1121523315976560841),(1255,102816619479190),(1256,134706416484541),(1257,65288746528717261354746001),(1258,133605831172283),(1259,133605831172279),(1260,1035948325248549047),(1261,1094478076094898330),(1262,8523238036351483216022),(1263,1121529911972421813),(1264,16376553698),(1265,932332544577454225),(1266,129207784661197),(1267,1044962122311327951),(1268,134156727582907),(1269,1058466323519676623),(1270,120960977592525),(1271,118761685950623),(1272,1058470170803519662),(1273,127008090284239),(1274,1080993118353580239),(1275,8966135536155247419546),(1276,986399382491603098),(1277,1040445877025063113),(1278,118211191832729),(1279,1040449725517127863),(1280,133605361270938),(1281,1121529913046376658),(1282,133605361270971),(1283,1058460275534569670),(1284,133605160050847),(1286,70730683838633239379574991),(1287,1117015867454570701),(1288,3357699267022003896351),(1289,73449991975806940406603832),(1290,6604483882421463040082),(1291,133605428519066),(1292,133605428519069),(1293,127008023109787),(1294,9150666051479267909830),(1295,100067437764751),(1296,130306356682952),(1297,517963990832963606),(1298,133603280773274),(1299,549502932321009693),(1300,972895731106570441),(1301,9150427335406289895487),(1302,824246703410585742),(1303,842269349196808334),(1304,101167351988383),(1305,932333094467453073),(1306,1117024664621359281),(1307,9150688574425945243852),(1308,436899747228549145),(1309,73450914497707145518530719),(1310,1053942376617959478),(1311,66196141802114401211973664),(1312,87971601817753),(1313,10671595673),(1314,1013428126947156118),(1315,1058469622188728479),(1316,1094503914618085530),(1317,8080642292014457733263),(1318,3579091738697773875229),(1319,1058448728716075162),(1320,1094503917571096746),(1321,436896997979717657),(1322,102266796204086),(1323,1842004685268148230),(1324,1824007878944710662),(1325,123709890822301),(1326,1058459725644292241),(1327,102816485294234),(1328,1094498968695120082),(1329,8670924592127594266822),(1330,129207382008013),(1331,1058449279075868826),(1332,1094503917571219669),(1333,1085496714558021774),(1334,120407194804366),(1335,1035927981598785678),(1336,124807925784691),(1337,65288783476248604570755208),(1338,57128423418805974448898184),(1339,1085463728604979342),(1340,1044962122311000233),(1341,1013412731167154318),(1342,981847946591658054),(1343,8634058125027915120782),(1344,8670987648019868508330),(1345,8670987648019868377263),(1346,62871485144761566481203340),(1347,128108541165735),(1348,1121529913046163637),(1349,1117026313418735794),(1350,1040428282691272873),(1351,66498447071048940483936400),(1352,3210089279036695240729),(1353,3357586662186302021646),(1354,986407629500252314),(1355,6161707950666083065870),(1356,103915862720668),(1357,103915862761628),(1358,103366643630231),(1359,846779544954421390),(1360,986402131404865678),(1361,8486430102296889712670),(1362,8523364136589750165648),(1363,1094498968963571890),(1364,74961665934849711506137249),(1365,134156727763095),(1366,1040432681274695830),(1367,100615985512590),(1368,932345739924988058),(1369,6161743979463571816470),(1370,100616052662414),(1371,1040455772025569454),(1372,968370137890807953),(1373,1040455773166624934),(1374,65289410746611903719719060),(1375,1040432131183337627),(1376,16644882551),(1377,8523413693780991590574),(1378,8375353294700218466342),(1379,1121523314097201318),(1380,128654740144299),(1381,33248374904215516744040465),(1382,8855495625550381531290),(1383,8523382168583801094294),(1384,1049458018310078580),(1385,1040451924875493526),(1386,614085967264501865862002835606),(1387,121510465020054),(1388,120410684514446),(1389,7489927593561005318186),(1390,9150666051479267631279),(1391,12349530278),(1392,16376553623),(1393,87971601784974),(1394,1053962723153674399),(1395,126458401571015),(1396,129207784546474),(1397,711647911263723535),(1398,824246703410593945),(1399,1035941176476033082),(1400,119853277708320),(1401,123155906691105),(1402,1085496717980573866),(1403,981902378725728346),(1404,113260301246479),(1405,986391134678106271),(1406,3579082724900308516881),(1407,508960089508675613),(1408,1974368),(1409,1080992568060379195),(1410,842272098110234792),(1411,96768433111086),(1412,990912328102273181),(1413,1117016964818419826),(1414,702628070041591868),(1415,64987511270063823201181838),(1416,102815008735374),(1417,102815008759950),(1418,119853948723275),(1419,302092130261712345671345496106),(1420,1008919575893082144),(1421,1094503917571063974),(1422,101167352160422),(1423,127008761110697),(1424,100616455323807),(1425,544998782937825309),(1426,126458199138375),(1427,1094503917638443174),(1428,1008893738108059706),(1429,1013397337601654926),(1430,116011027480730),(1431,118208238706845),(1432,1094501167718318230),(1433,8671010169866900078799),(1434,121510666248348),(1435,1053962723422486682),(1436,121504155983932),(1437,118208171557006),(1438,1094478076094898333),(1439,1058470170803527855),(1440,123709286916241),(1441,4353868498392762753046),(1442,1085466478122492072),(1443,134154512908402),(1444,132503232192687),(1445,1085496717980590253),(1446,65289410570967669760229521),(1447,36876591447815424607707186),(1448,72845455256526777952116878),(1449,990912328639144093),(1450,131957033476281),(1451,981871586695684126),(1452,1085496716705767622),(1453,1121523315976298665),(1454,9150679559526484951190),(1455,132501755133982),(1456,119861063303371),(1457,8892398125847945208020),(1458,1058466322915647630),(1459,1013423729169260689),(1460,102265185591326),(1461,1117024664621293736),(1462,1117015867252736089),(1463,436899197137412125),(1464,1094503367748239538),(1465,53332421509152),(1466,436899747497443360),(1467,73450914556265487358607560),(1468,1058466322848104590),(1469,128106460790951),(1470,842274846889312426),(1471,544998783004925981),(1472,1080993118353195178),(1473,66196621566123641020866714),(1474,1058444880224018600),(1475,100616052662429),(1476,133602945056927),(1477,932346290217803935),(1478,6899906535768945041562),(1479,846779546229620893),(1480,7896026205551489114135),(1481,1080993118353236138),(1482,4464630029828476837910),(1483,1040432681274720431),(1484,103366643867802),(1485,136901614297260),(1486,549472143847800858),(1487,128658296397871),(1488,481917598943272974),(1489,3948017612972643278879),(1490,4243188036150669549590),(1491,4243188036150669795353),(1492,1040449725517127703),(1493,74961665795205130460020768),(1494,79171347030041),(1495,4058639521273291726862),(1496,4665493986364567476462986988216342),(1497,1094503916765667511),(1498,1094498966815842487),(1499,8966176069101918019757),(1500,136355885293753),(1501,134156727550135),(1502,8265069139324829949967),(1503,9150679563927685931223),(1504,10603716655),(1506,114910240563337),(1507,131951059410991),(1508,128656685785135),(1509,1080965627274182828),(1510,594274089419844137426158207116),(1511,1099011913835569335),(1512,14497276083),(1513,4169428079254035374094),(1514,644064778452729887),(1515,1094498966815826071),(1516,133605830910135),(1517,10738720783),(1518,127005942538415),(1519,1085494518957334697),(1520,12550840477),(1521,1058472918575931567),(1522,114363102445583),(1523,133605428519099),(1524,70730683775565250262589585),(1525,788217906391629969),(1526,531486885618106427),(1527,9150427335406491336856),(1528,8670992152169519866010),(1529,9187573052624927580329),(1530,1085496716705767594),(1531,123709756661965),(1532,126458200178759),(1533,1058460275534569614),(1534,222654258995215),(1535,74962367014719950027464904),(1536,1062978718233125037),(1537,129206173704365),(1538,8154420235271450837128),(1539,977343248056573984),(1540,101167352111273),(1541,65288746582760457151651976),(1542,65289705903524282327285908),(1543,131956026073200),(1544,1117012562409168989),(1545,9150593986731289804832),(1546,842272098311438490),(1547,63778184716348),(1548,16242262139),(1549,72544182730539139542409248),(1550,65288746528713412862705809),(1551,1058448728514478119),(1552,1058458625931436205),(1553,62266099888711475753386006),(1554,1080983764786307162),(1555,644062579161038879),(1556,131957100494959),(1557,1117019162029252638),(1558,74962256293718162583183510),(1559,788225053955334286),(1560,842269349196734606),(1561,8966153566498823192776),(1562,824254950418817166),(1563,819702963084976154),(1564,819741999438757914),(1565,5276264235127957438502),(1566,70730425120278367294840894),(1567,131955220668463),(1568,113259361722383),(1569,70730204155700336661086238),(1570,981863890114289680),(1571,4464607511828662509599),(1572,8043492032711204724768),(1573,133605428519071),(1574,3357573159633824243729),(1576,981817156507525134),(1577,8966158054153451397289),(1578,544988887333396512),(1579,1094506666081501295),(1580,6863008500583537827867),(1581,66498483964537087903039633),(1582,851283145454321821),(1583,103916399558813),(1584,1080917243057528864),(1585,7674566190327541407759),(1586,126455515504777),(1587,1053962166686457949),(1588,70730425570650424995340350),(1589,9150404782769711071294),(1590,981847946591658006),(1592,12483256435),(1593,1523835),(1594,98967926169768),(1595,819742001586921502),(1596,126456051982451),(1597,36573806509518714615291935),(1598,74961887138103124998996030),(1599,1117012566570098778),(1600,15704998011),(1601,128653464657950),(1602,16241868923),(1603,1116994974384054330),(1604,126458467934310),(1605,83569393541151),(1606,1117024661198004336),(1607,981886985562972214),(1608,4169428079254035619857),(1609,981886975495888910),(1610,1094503917571096749),(1611,9150593986187239162008),(1612,8670987648569691291822),(1613,112162065580173),(1614,1089995916742942889),(1615,133605092688055),(1616,62871669612204502599975048),(1617,508960090314367008),(1618,136355684073591),(1619,9150427335406357004440),(1620,8486475169635688104086),(1621,8634058125027982229646),(1622,1089999768119918654),(1623,1035946124346056878),(1624,1089997567486255182),(1625,118210050850999),(1626,1040450275608486038),(1627,6973418757844581605402),(1628,119310837670039),(1629,1040455771018895529),(1630,972895731106586825),(1631,120408805474463),(1632,8855504637700055998634),(1633,1035951073422860384),(1634,1117021362663121002),(1635,1080992567254704207),(1636,136355683197048),(1637,968376736504078399),(1638,69520097636323618739052558),(1639,56220363783333575288897568),(1640,601709891971112877298493800648),(1641,680086977596620831),(1642,1523775),(1643,824246153520562321),(1645,102815008759953),(1646,116010759012502),(1647,16644964449),(1648,47152350153006688483401754),(1649,9150679556779517862047),(1650,102814739865633),(1651,83572548182049),(1652,6789108968389319205000),(1653,70730425516595134570651674),(1654,806211407468380186),(1655,118210050842790),(1656,102816619511962),(1657,1058448729051619482),(1658,62871558931738411075223692),(1659,9150679553479170973850),(1660,824246153520562329),(1661,15705358447),(1662,15436013623),(1663,15436726383),(1664,15436529783),(1665,4501487489728901693519),(1666,1116992771334193214),(1668,73450914551756390441533596),(1669,3357573164031870754841),(1670,123160135155913),(1671,436899746691678225),(1672,15705161839),(1673,579425459663894067557100404766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19da2c0c58111ed 0x154432848f599ce 0x122c15f8ab691ef 0x18844be8526933b) (w 0x149e0b6848d0f06 0x19ec30b88a30c55 0x19743cb841b0ce2 0x1886220847504e2)) (q (w 0x188459a8d091865 0x188633a844108da 0x1b360b687290d99 0x26b2451c9770c55) (w 0x343c332497d833a 0xff24d4c65f0bca 0x282e68683a10b3e 0x18842d181471412))) (q (q (w 0x191c27f8c469787 0x197c33486290cde 0x85610a8b048c53 0x289466a8cf70c51) (w 0x188407b80ff04e2 0x289433146299786 0x3dc07f82710c52 0x26a2314c6210b3e)) (q (w 0x4bc138841b144a 0x18842d180f701fe 0x19c41b7860a9353 0x2eac142821b11c6) (w 0x9c420d89a902a6 0x3dc07f812f0f82 0x1edc31085a30b3e 0x19d40b686291786)))) (q (q (q (w 0x182e20d8b1881ef 0x4bc07b8a0b02a6 0x231207bc6210b46 0x9c432e462982da) (w 0x17d60b685f4918b 0x85614382150509 0x942305c5a30c15 0x26a60bd88e38152)) (q (w 0x2a3413d838b0a55 0xa54149892502d2 0x7ec2cf80e5144a 0x1884462860b1417) (w 0x182c5058af28c17 0x168c07b88c50f2e 0x5b408d40f78c42 0x182e10f88cc8237))) (q (q (w 0xa22505c019035d 0x2cf407d8295035e 0x2f246354bab8436 0x3dc3e087850c7e) (w 0x3dc32e8bab02da 0x2efc2cf82710c42 0x100e0b6840281ef 0x1ab207bc59f01ed)) (q (w 0x26dc52d48f791ee 0x39451249b788da 0x3dc4db85a49757 0xd1435f4bc38c42) (w 0x2eac14585869867 0x1ac22c3c41b0cba 0x239244bc6af112e 0x18e431485f303ee))))) (q (q (q (q (w 0x306a2f9c9c302da 0x33a2f9c5f305da 0x2bcc4af82650016 0x3fc0b488970be6) (w 0x2eac2508101052a 0x277c1e383c30116 0x282424085a10836 0x30a450485870e36)) (q (w 0x2532080c65d0716 0x19741c581010abe 0x5ec2b089b88203 0x19741c58101179e) (w 0x161e0bb8ac68203 0x2eac14a8b5b02d1 0x9c432e81011512 0x18845e180f70f82))) (q (q (w 0xcbc1768c328203 0x19722f9c16d0662 0x3ec30548979756 0x9c4080865d112e) (w 0x2efc080c6750c42 0x1e5a472c5a1112f 0x149a4a6cbab01fe 0x20bc27088f10f82)) (q (w 0x149e38d87c11156 0x149c35787830875 0x1c6c3e083cd07da 0x340c3c185c08877) (w 0x10ec477836f1a26 0x3434614894d0e36 0x9c432e88e50ce2 0x1f0407b8101112e)))) (q (q (q (w 0x234a07bc41b0c42 0x19d408080f7091a 0x4060b6813481ef 0x18845d580fb1359) (w 0x1e2207dc0f70356 0x23ba09ac31b061e 0x231221dc39d0742 0x1e7463e40fb81f6)) (q (w 0x26745ff452782da 0x3dc2d186cd0916 0x17062b980fb0f0a 0x18842e0873f11c1) (w 0x18fc2b985268b83 0x17042c280fb0f0a 0x1614657452781ee 0x3ec2e0852701ee))) (q (q (w 0x149e2d080fb918a 0x199c32389c71279 0x1614138874d15de 0x9c60b6852701ee) (w 0x16722e0c16d0dbd 0x18fc3ce8d010f0a 0x10fc13881350ae6 0x343407b85850876)) (q (w 0x2e6c36041358a4e 0x10fc18788c51842 0x161468680fb0876 0x19d409a80f70a4e) (w 0x3ee01a811a81ef 0x2b2a09acc610ce1 0x193a138c5e7178e 0x23b4348443b947a)))))) (q (q (q (q (q (w 0x151c2a686c68a4f 0x19642a0865a8b0b 0xc8c23445858b0a 0xc8e0b6840702da) (w 0xeda08ec16d0239 0x5b423543b782da 0x47e0b6811e88d3 0x1192203c16d080d)) (q (w 0x5b41dd446582da 0xef60b683bc8777 0x10221dcc16d0771 0x5b4196440982da) (w 0xcbe0b6832e865b 0xcc2195c16d0655 0x5b43d7433182da 0x18860b6893088d7))) (q (q (w 0x222a221c16d0885 0x5b449c465982da 0xbd60b682f48ccf 0x25c2360c16d137d) (w 0x5b400446c782da 0x1b360b6896c8013 0x25aa36fc16d1151 0x5b4474478382da)) (q (w 0x222e0b68bec8f5f 0x293244bc16d129d 0x5b41d748a982da 0x23160b68c22875f) (w 0x231a183c16d060d 0x5b420048c782da 0x22de0b688b68803 0x1e8a375c16d0dd5)))) (q (q (q (w 0x5b45d847a382da 0x23760b688dc91a7 0x32b2262c16d0989 0x5b451f48e582da) (w 0x5b60b682d691d3 0xcc216bc0d30235 0x2e4431348ed85da 0x52c30b45fb8bf6)) (q (w 0x181e214860691e3 0x1162498c0910775 0xbb43034939826e 0x278429c81688c0f) (w 0x253615b8330927b 0x9ca4a7c1370bcd 0x19ec30b865d051e 0x25ae045811c84e7))) (q (q (w 0x78a4b6c2b70775 0xbdc3a84971950e 0x26fe4e589f2933b 0x28f61e482b5065d) (w 0x78c40681a70921 0x5ec4e74a3f83e6 0x2a1e1078968949b 0x18823dec0a90f79)) (q (w 0xd4197462185d2 0x2b1e10c8b8e9513 0x11a2565c1911811 0xe4c2c64aef8686) (w 0xe661cc858c971f 0x26825c8c3891161 0x26860bc84b504ba 0x16725cdc0df19f1))))) (q (q (q (q (w 0xf4c2324bb189f6 0x2efe037823688cb 0x2f0e06386cf00c5 0x18a5f6c025023d) (w 0xd408f4bff8206 0x2f1406342a98552 0x306e354859c978b 0x1c1a610c06d0255)) (q (w 0x13e42ce4c238072 0x311e12c81689867 0x24425d7c035175d 0x221c19f4c4f87b6) (w 0x6ac01d81e909ae 0xb6c16a886c98c3 0x10065e0840085b7 0x24425e0c3cd15dd))) (q (q (w 0x3846704c6b879a 0x2f4c33e4c6f81a2 0xf5439d868097a7 0x1d4144473b87b2) (w 0x96c5828219078e 0x5d40d9865d1966 0xf1a63ec71b0f6e 0x31f4136822d113e)) (q (w 0x2cc10c8175079a 0x197438d87b71966 0x1b9c33e489f8366 0x2cc63e8ca6995b) (w 0x5d40d9865d1966 0x1f8266ac7b70e36 0x1d6430b47e18366 0xf941408677052a)))) (q (q (q (w 0x1f840b4826d160a 0x17fc10c817519aa 0x1c6c3db8cb30166 0x1d6644f81b30cba) (w 0xf943f0c8cb0ced 0x19d444f871d18fa 0x394098861701e2 0x6cc32e8cb30166)) (q (w 0x157263ec71b0eb2 0x227c0bd86790f62 0x5a412d868104a6 0x1edc659817518fa) (w 0x1f840d9865d0e36 0x2cc33a86170262 0x1d6465980f101ca 0x1c6c0d9865d113e))) (q (q (w 0x1d664de85e68abb 0x17fa3e4c2190f91 0xdd41de47e1826e 0x29fe53f8340913f) (w 0x31f60788071166d 0x33560d987c90cb9 0x225a66cc349065d 0x33cc24648978852)) (q (w 0x5ec038806d110a 0x4045804ce19372 0x167c3404ce78aaa 0x1c6c3db8bdd19ce) (w 0x1f4e3e9867c99cf 0x2f7433c848319ce 0x1c6c2cc858f033a 0x1f243db867b0cfe))))))) (q (q (q (q (q (q (w 0x6cc32e87b719c2 0x6ac3e44ce18e36 0x1edc0d9865d19c2 0x2c8c30b4ce18e36) (w 0x33843e24b238cea 0x1f1638d81b30cba 0x3c430b875d0ce9 0x6cc32e87e917c2)) (q (w 0x22f433f87c50c56 0x6ac582848d0462 0x5d43e281b30cba 0x1d7638d87b702f6) (w 0x6cc32e855517dd 0x2b1a5f7c7c50166 0x15845e74ac7852a 0x19d445183750cfe))) (q (q (w 0x185c14480f100ea 0x1a0412d8169158e 0x1574339875d17de 0x6cc32e825102ea) (w 0x8643e2871b0f6e 0x157638d81b30cba 0x19fa3aec71b19aa 0x96c51286810f72)) (q (w 0x17fc1298b05045a 0x91c47186730166 0x197438d87c5048a 0x157403687b70366) (w 0x2b84298826a8f6f 0x22c1298b950cfe 0x97c34080b30bfe 0x91c47186730f6e)))) (q (q (q (w 0x1c6c2ae875d048a 0x2e5433f42458f8a 0x2b843b2867e84d7 0x19d440d841b124a) (w 0x1a0422a828b048a 0x157403887b704be 0x19743ae871b0f8a 0x6ac53742458366)) (q (w 0x19dc21488f08abb 0x1d762b0852a8e37 0x17fc23a8a390ced 0x1c440d841b025e) (w 0x197405283fb0132 0x19da3dbc2450366 0x19d433f85a1174a 0x168460b86768f73))) (q (q (w 0x19d43dc852b0a62 0x9ac50986808f73 0x1ee4340883907b2 0x9ae14586750bfe) (w 0xa1238dc4210e35 0x1c404c87b704d6 0x197407580a500de 0x9ae04582450366)) (q (w 0x19da3dbc3750805 0x6ec0b447b994a6 0x1d544ed81790daa 0x5e44e747c58ea6) (w 0x27743f481691147 0x1974135824501de 0x6ec67848f18366 0x3bc47889dd9732))))) (q (q (q (q (w 0x23c612281b30cba 0x6cc32e80ef13b9 0x52c14e49dd848a 0x97c1254a138cee) (w 0x28e40b68a129473 0x2e6410c86d502d2 0x3bc135812713ba 0x23c412281b30cba)) (q (w 0x16643d8849491e3 0x19dc1e988d4892b 0x179c093812f092a 0x1e1c1d68b25006e) (w 0x2cdc1c6867f0906 0x4b447887850f16 0x9ac0d9865d01de 0x125633d8679048a))) (q (q (w 0x1254340859f17a5 0xdc2f38787004a 0x293c33c826b025a 0x91407788f10f0a) (w 0x2a6224ac1b30cba 0x299c26b80ff0392 0x123c40d8b370356 0x49c24a821f00ee)) (q (w 0x9ac47887850f16 0x6cc32e824501de 0x2bf423a8676892b 0x293c03b881b0836) (w 0x179c3c38127025e 0x4b44788785006e 0x9ac0d9865d01de 0x20323d8c675048a)))) (q (q (q (w 0xe34144849103be 0x12543d88b3700ee 0x4b447887850f16 0x6cc32e867501de) (w 0x125613583ad048a 0x14cc3fa82050b81 0x9142ca858f0e36 0x6cc32e849506ea)) (q (w 0x101421486168b83 0x170409380d101c2 0x9140d9865d0b1e 0x170624a837504d6) (w 0x9140d989170cb9 0x23560bd84a88f63 0x2cc2ff83d51265 0x49c09782190496))) (q (q (w 0x9ac12281b30cba 0x3ac3c28677092a 0x23c612281b30cba 0x9140d98c6f0cb9) (w 0x19ea48bc677092a 0x6cc32e8a83137a 0x179c012849507fe 0x26f63388245006e)) (q (w 0x12042488a15149d 0x19742ca858f137a 0x12541ba85170366 0x91448b878b0cee) (w 0x245c09688f104d6 0x1a042d0826b048a 0x241c3e2458f8b82 0x1d4c10d8245081e)))))) (q (q (q (q (q (w 0x17060d9865d0f0a 0x9ac58847c584d6 0x23c60d9865d048a 0x4bc57e871b0489) (w 0x26b40ef875307f6 0x23c401b85e701d6 0x9140d9865d0cee 0x19fc3e2849504d6)) (q (w 0x2c423e2c5a10b1e 0x19742cc832d004a 0xbb413582450366 0x168c33e8349092a) (w 0xd2612281510bce 0x62c13680eb0fd1 0x197410d87530496 0x9ac3d8814f0366))) (q (q (w 0x2c941dd4907848a 0x1e140488a830916 0x19ec1ec89070c92 0x1ec40a783490bfe) (w 0x9ac1d682450b2a 0x6cc32e849507fe 0x26b21a4c6810642 0x1e140d588f10242)) (q (w 0x48612281b30cba 0x1d4c12580eb1455 0x6cc32e82450436 0x165409083fa8b2b) (w 0x48613581b30cba 0x1d6601280370eb1 0x9140968785048a 0xd2433b849504d6)))) (q (q (q (w 0x19fc3e281210cf6 0x232c30b41218b1e 0x9140d9865d01c2 0x16541fd8121025e) (w 0x1a041a4867707a6 0x9ac0d9865d0f8a 0x4862c7867f092a 0xd2612281b31251)) (q (w 0x19c41a4878b0b81 0x9142c7867f0242 0x48c1fd412184d6 0x48466586728247) (w 0x9ae0d9865d048a 0xa24037807708dd 0xd241358785107e 0x91409086730246))) (q (q (w 0x2b321fdc1b30cba 0x91224ac4d709d2 0x163e0908673014e 0xfec33a871b12b5) (w 0x48c1a48a4f0cf6 0x1e1412281210ce6 0x9ac3c381b30cba 0xdbc1228349025a)) (q (w 0xad447645958b1e 0x4b41e580250f0e 0x293c33d85950b1e 0x48433983490b32) (w 0x1e140d9865d048a 0xfee1fd867504d6 0x484339834910a9 0x1dc1fd806f048a))))) (q (q (q (q (w 0xd1c4e243fb87f6 0x19dc01b85e70b2b 0x1dc091812f07f6 0x19cc09687850f0e) (w 0x9ac122806f0242 0x91407581b30cba 0x4b2091c1b30cba 0x1e1c1a4826b8b1e)) (q (w 0x48433981230e2a 0x1d6433b4349848a 0x293c33d834907f6 0x1c543c28b830cea) (w 0x91409086730246 0x91413581b30cba 0x6cc32e824501d6 0x48e2bc859c8243))) (q (q (w 0x18fa122c4290f45 0x29ac0b4426b83aa 0x99413181688693 0xfee508864884cb) (w 0x163e3248ba70bfd 0x19222ccc2e91159 0xcc22e0c5ff0122 0x1f443244715856a)) (q (w 0x9e610382788eb3 0x198a396c72d1999 0x1aba336c66d08a2 0x15ec2ce478589fa) (w 0x153c2ce47878366 0x1ec60d38c2e8f47 0x25d21dac3b50231 0x10f462d47c58ae6)))) (q (q (q (w 0x215620d89108fa3 0x18a2465c0250235 0x277a314c2ed09fe 0x59c10048ed80ea) (w 0xd3c4c448f182ca 0x245e27a859c920f 0x1672494c42f120d 0xe419f495b8a02)) (q (w 0x27160d78282937b 0x16724eec57112b5 0x14140e849df8a0a 0x794075804083a3) (w 0xf3c1e885c29427 0x114e2148452942b 0xcf419f82d50bad 0x28ae66f86b085ab))) (q (q (w 0x5ec038848d1109 0x1ff2535c1ab1372 0x19b422886a309ee 0x8c43a68ae10cfe) (w 0x29cc39486730fd2 0xaf415d8c0b018e 0x106c52d8435001a 0x2143e888a108fe)) (q (w 0x2d9c17485a102d2 0x19b61af803b067e 0xc3c006802300b5 0x324113807894e7) (w 0x2b1c05b8bbe958f 0xb1c3ff8c610532 0xec19f83030f7e 0xea40b4802300b6)))))))) (q (q (q (q (q (q (q (w 0x21ac44182b3074e 0xc3c16a8a7309e6 0x19b41af803b16ce 0x85c33f40b78cfa) (w 0xdbc1ba8079042f 0x2e4444876d076e 0x19d402d80c3017a 0x19cc45d831302d2)) (q (w 0x11fc1e683e71142 0xcfc15a8b67016e 0x32205bc35f0076 0x29740d588a10542) (w 0xa8627a867a8533 0xb1c3b1876d0b39 0x11fc15087c107ce 0x19f414c89790536))) (q (q (w 0x1b40b4807300ce 0xcfc5b3812101e6 0x11fa14cc35f0076 0xa6e20682f71142) (w 0x1c941dd86930c61 0x1db4295867f081b 0x8a411a888900ea 0x6c02d810f0186)) (q (w 0x11b41f388a10ce6 0xec19f82b5079a 0x2141af8b670536 0x3e467a8a5a8cdb) (w 0xa640b4866d08fe 0xd7c05b8ae30536 0x18aa05bc03b16ce 0x167207cc6490e6e)))) (q (q (q (w 0x19d214cc1210f52 0x114633f829b88a2 0x7dc0f981fb016d 0x3e61e680f8816f) (w 0xdbc03c820504e5 0x9ce1e6876d076e 0x2eec34f846b0b9d 0x1ddc079862304e6)) (q (w 0x2e406180bd021e 0x16c15a81b90382 0x19cc321833f179a 0x23c429f83e706be) (w 0x48431f83f507de 0x287c253872c8173 0x9ce01281eb0136 0x173e3e0869f0b39))) (q (q (w 0x874311ca9704a1 0x3140c882670b9e 0x48451a81eb04e6 0x173e01283f507ce) (w 0x287c24884a90e59 0x2fc035824b0a56 0x1ddc13985cf00d2 0xfbc29f8a3503d6)) (q (w 0x1f4205fc02507ea 0xa5c14e807b01ca 0x13c45080bf0382 0x18fc05c83391592) (w 0xbe418988f10c86 0xfcc45085d70b46 0x185205ccc23016e 0x2fe308861d0bb2))))) (q (q (q (q (w 0x19f2139c1211835 0x1a7c13985cf89f6 0xe9c3df82c70ffe 0xc0c2d088830566) (w 0x9ce31f847f061e 0x16c06781c31795 0x9cc59a800d00f6 0x11fc2d180b70672)) (q (w 0x1f620e1c35f0172 0x33c0638bcb0136 0xea403d844484e7 0x70c19f804f04e6) (w 0x168c23f85a1061e 0x2e605b835f0172 0x19d405f80d5080d 0x9cc0348622817f))) (q (q (w 0x2f2c3ec863f0136 0x16c4dd80250166 0x10d44358c9b001a 0x168c23f86430b42) (w 0x2e417e82f71142 0x2ce05b81eb06be 0x300c1288643152d 0x1a40668bcb0fb2)) (q (w 0x7ac236827300ca 0x2e631f85a30b42 0x12942458c9d01f1 0x8045e584ef0312) (w 0x19cc573831f038a 0x11fc1f388a1146a 0x12c15a81210172 0xcec0128039009e)))) (q (q (q (w 0xd7c2d185a1067a 0x1672027c0b3016e 0x322c33b40b38a8a 0x4844d7859c816f) (w 0x3e62a687fc8173 0x24c20e1c1f91519 0x9c0f741c587b2 0x9ce1e9891083df)) (q (w 0xef2181c5010ff9 0x138456d4445812e 0x3c449d8b3688db 0x17661e989a68baf) (w 0x1bfa0a9c1531699 0x18560d581e50312 0xec546848f1505 0x187630a81ab03ee))) (q (q (w 0x188e065804d0191 0x11a2336c0e50209 0x1fec20c472d87a6 0x2d140f1476d882a) (w 0x1672106c20d10be 0x2dc31947d98c82 0x1eec35647fb92be 0x22ee1ea85dc8f77)) (q (w 0xbbe48882ef0771 0x19fc478cc6d0ce5 0xc5e18683169263 0x16724afc9df0c7d) (w 0x288c34249798242 0x180c31648d391a6 0x180e3198b570c72 0x1ac24ddcb570c65)))))) (q (q (q (q (q (w 0x2bca2dec5e90b7a 0x135a02cc12f00b2 0x150c37545e98356 0x287e634868693bf) (w 0x198a51ac68d0b39 0x25da539c66b199e 0x48431580d5076a 0x19c43148676876b)) (q (w 0x25de24589e08c53 0x2be408689cd1105 0x18ac151807500d6 0x2a5c676852e952f) (w 0x6ec31f865d01ba 0x6740d381a9037a 0x5a464a862b0b12 0x1a0424589051206))) (q (q (w 0x19e42a986490a8a 0x18fa2c4c7930a9e 0x1d1c33882b5175e 0xacc25b89cd0dc6) (w 0x162457489770a6e 0x24140b48c9505d2 0x1e4c2c8848b1206 0x154c32485450d02)) (q (w 0x12de2a786790c56 0x21fa2c4c421075d 0x162433b887f8a8a 0x2c1414a87029207) (w 0x26e412f825b02d2 0x2cf43c9490582f6 0x2a5e12f8c5292ef 0x25da4e2cc5d1389)))) (q (q (q (w 0x241454b89c5052a 0x12dc481865d0436 0x185c324862b0cf2 0x1e4c2a981210d02) (w 0xed61da85450a9e 0x12de3288ca30c95 0x23fc39c8a391279 0x22f4442894500e2)) (q (w 0x62c3e747938436 0x221649986648f9f 0x47a45ec54f0cf1 0x1d2a38cc1110e32) (w 0x2442481c03d1842 0xc3419f49058a32 0xf4c340430d8682 0x167c1e688e10ce6))) (q (q (w 0x1a042a2855a8683 0x19cc5e782530a62 0x1b450d80750496 0x26c2ff455b8436) (w 0x1e4a4bbc21b0ec6 0x86c4bb88cd0916 0x1e4e3aa89db0376 0x1e4a4aac2c112a9)) (q (w 0x5b41a0859f0ab6 0x9421a0c6770b3e 0x86c5708bbb0f9e 0x1e4e4ed87550376) (w 0x19d24bbc14308d1 0x14c44928be7182e 0x156c4ed87930516 0x2b42cf895516da))))) (q (q (q (q (w 0x1e4a1a0c6770682 0x5b22adcbcf00ea 0x19c42cf86770682 0x6ec22a43418b46) (w 0xd7c2f347938f92 0x1d540dd87ce938b 0x1e7c2508caa958f 0x5a4291881d0dd2)) (q (w 0x2b1c078818b0462 0x158439c82b104a2 0x148e10d824b0ab6 0x11fa564c11b0c55) (w 0x94564812f178a 0x169439c83a30a46 0x249406880eb00ce 0x8c42b0826d158e))) (q (q (w 0x944125818b0ab6 0x30ec53f45238436 0x18fc3748c570942 0x1de45db80f1033a) (w 0x5a429189db0e06 0x62c0b5855b0462 0x2ed410d82510496 0x16a2291c21b0496)) (q (w 0x6bc62b84d31876 0x29ac0b581790c7e 0x1f240ce80a91372 0x156c11a879302d2) (w 0x1ba6291845517ae 0x16a4479835f007d 0xfe0d7848b09a6 0x2a3c097811d0c55)))) (q (q (q (w 0xfc404803b004a 0x14fc2d282af0562 0x1ba41238561124a 0x1943c98235182a) (w 0x156c3e4806d014a 0x22c22a8bd70152 0x86c09086710a46 0x2b1c4ed403f8682)) (q (w 0x86e10d824b04a2 0x1232123c5710cf5 0xd0655383871136 0x185c31581330bcd) (w 0x148e1908cc68267 0x2bd205bc0ad016d 0x964444455b8352 0x1ba606f8cd68ac3))) (q (q (w 0x26823c9c5071511 0xa940e8488983fe 0x1f460ab87d083a3 0x336216bc1b305ad) (w 0x13dc39e489b89f2 0x23ce18d89b08e7b 0x13a3fac5410fe9 0x484472404f82b2)) (q (w 0x9d62bd827491cb 0x17ca403c505100d 0x6cc47d45238a46 0x48e2a581228be7) (w 0x25b247dc54b0775 0xf4461496d8a9e 0xebe0d983ae9187 0x10024d0c2431885))))))) (q (q (q (q (q (q (w 0xeb420644018222 0x231609088c4881b 0x1f12138c12104e1 0x6cc0db47c589fe) (w 0x6de2a1873c8367 0x1fd2080c5550201 0xa94403473d8ade 0x100609c8400854b)) (q (w 0x3412206c54b0819 0x141c13847f58242 0x12560d5849484e3 0x2fa3e2c54b0f89) (w 0x3740d940bf8222 0x201e2b886548367 0x1f524d8c1c909e1 0x288419e47d581c6))) (q (q (w 0x16dc0f846d18da2 0x1b042fb416182c2 0x15d433241f188d2 0x19d449986768b6f) (w 0x11a42ef89108bef 0x288623486768bbf 0x1816302808d0c9d 0x2a320e3c1c70211)) (q (w 0x100a535ca79032a 0x25742f749bb9376 0x2a262b9867492bb 0x23f24d1c38b1345) (w 0x270c33848fd8312 0x19f433a8a8f8842 0x2b26046845a958f 0xc7a56dc2470b39)))) (q (q (q (w 0x2342274ae395de 0x33a2577c6750bfe 0x1b944604af5813a 0x257422488f695fb) (w 0x18ca233c467105e 0x2342ff482f977a 0x18ac08e864911ef 0x15cc350495d8242)) (q (w 0x2c961e689329623 0x18c259ec09d00f1 0x10843424b458ae6 0x1a4428186bc969b) (w 0x67c3a7882296af 0x24ca411c86d05fa 0x25441e68b838ff6 0x2e5633a867711c2))) (q (q (w 0x17fc31587fb1a15 0x1b7406f815e974b 0x2b125d3c9030f16 0x18fc4f8850502e2) (w 0x29c1e582b5174e 0x19742a889cb174a 0x2e965b98674958b 0x2e9e33b83d505dd)) (q (w 0x2e9c076886f0e95 0x4bc2ff86730ebe 0x29b455888750116 0xf4076878b0e96) (w 0x21bc01e8ad890df 0x29b627a897890df 0x4bc5c34ab18cfa 0x179c0a0861715e6))))) (q (q (q (q (w 0x13dc33c41418cee 0x2d43a54ba78cfa 0x7e40cd40b58f16 0x4e45484baf82ee) (w 0x1a3e34786768273 0x2a4633e83450ce1 0x19aa537ca6f0c7d 0xad41db4bb7868a)) (q (w 0x2ef62de84689777 0x18e25dfc2430b39 0x320c5df4bc58b46 0x1ec3364bbf8f52) (w 0x2f2e10388ea8cdb 0x8741c5895516e1 0x90c375863896e3 0x35e06b84068487))) (q (q (w 0x31a375c0d50809 0xb9a117c0cd045e 0xad43c942c98592 0x19f44ef8678979b) (w 0x31643274bd38e9a 0x212642480f697af 0x1f3255fc21d157d 0xf841e34bef8916)) (q (w 0xdf45304c0b86fa 0x8b40e4816894c3 0x7460d081d0982f 0x306e4f582db0565) (w 0x1b640128c1f0cb9 0x2340908743047e 0x1b662ff88390c92 0xc01682d10731)))) (q (q (q (w 0x1d0c05880af047e 0x48423489110612 0x23422e80b707b6 0x1a042ff86d90c7e) (w 0x1a72001c8390c92 0x2be37283e105f2 0x2bca058ccb50582 0x1d2431f811114ba)) (q (w 0x1174578812f054a 0x183446e42d18ce2 0x292c21c80ed0c2e 0x11741d682d10dda) (w 0x6741df80250ce2 0x136c34e833d0c92 0x139c17c835302da 0xf3437283e107da))) (q (q (w 0x2c633880b10cf2 0x1dfa168c0991171 0x2c5c33d4399825e 0x1e2c541867119fe) (w 0xffc33c82a50c7e 0x4844af44e78af2 0x19e4324854d0af2 0x4843da859c8db3)) (q (w 0x1d2459688b08e93 0x19242a685790db2 0x11ec2ca86768db3 0x4bc144807717a2) (w 0x1e2c01b85e70ce2 0x165609681270db2 0xbb427387150951 0x19c433d84911a22)))))) (q (q (q (q (q (w 0x145c3c581df0356 0x2882273c19d004a 0x134c3a8847b0686 0x27cc56183cd0922) (w 0x18fc15286790e92 0x15342ca819d09ce 0x942bc85170c92 0x11ee093812f025a)) (q (w 0x75a273c1a90f9d 0x18fc273867b0a02 0x32cc677816b03be 0x11ec0128121033a) (w 0x141c32c41d7825a 0x165605589ce8af3 0x32cc10c84e70511 0x86446644e78b2a))) (q (q (w 0x33c40eb8675107e 0x2ac10d867f09ce 0x19c41c6891883af 0x165610f8a3a89cf) (w 0x31ca36cc0a711a1 0x1c561c685958b2a 0x19cc09087a30cf1 0x275c3af859c8e93)) (q (w 0x1ed436c87490916 0xc84090803701da 0x14bc09789128eff 0x1c543bf85e71a1e) (w 0x102c20d84e70cee 0x1d242d089908eff 0x102c3bf84310b2a 0x1dfe430822a8b2b)))) (q (q (q (w 0x165427c867d0b3e 0x285c50084e70816 0x33fc3a445958916 0x139c19080ed0b2a) (w 0x165607686d889cf 0x139e2ca871509cd 0x185a36ccac10b39 0xd0c22b471585ae)) (q (w 0x292463947a388fe 0xc843a48913808a 0x1d26413867119fe 0x167248cc0e709ce) (w 0xe3448c495f98e6 0x197248cc493075a 0x344354a0185ae 0x139c1c68748942f))) (q (q (w 0x31a3a4c493075a 0x217445087a3142e 0x2804097860d0262 0x18ac01286710082) (w 0x2af443547a38c2e 0x4c4411885d1142 0xb5c376812f0c1a 0x19c036865d0f46)) (q (w 0x185c3a4838d01e2 0x139c31580251232 0x81404b8ab285af 0x14bc324875f101a) (w 0xe345f789d7104e 0xeb416b86790916 0xb5e273862b0242 0x2a9c0378bef11a1))))) (q (q (q (q (w 0x1d2616b86730916 0x1fec3d1c4350261 0x104c045809d023a 0x18ac090802511a2) (w 0xb5c339838709ce 0x1bb420d880a9047 0x197429588450a62 0x185c078807300da)) (q (w 0x19cc1c3882301ce 0x31ca376c74905ae 0x244a3a4c6ed01e2 0xe1c3768749104e) (w 0xb5e27382d70ce6 0x292431f897d0549 0x139e0548649004a 0x139c32e80dd0e31))) (q (q (w 0x29c054862b0c92 0xb5c33a80250116 0x4845f644e78cf2 0x197416b867501ba) (w 0xff42b18b948ddb 0xff61c5821d0a56 0x223c2d18cad0d01 0xeac29883fd0ac7)) (q (w 0x192410e80790a56 0x19e42ff86ed011a 0xf2c15d83c7079a 0xb5c1c584e7108a) (w 0x19dc0588bd28757 0xeac1f683e70d02 0x211419083c70242 0x2c616b838b09ce)))) (q (q (q (w 0x14141d5c1210db1 0xff432446d98cf2 0x1b641f683df158a 0x1d341c586790cea) (w 0x168c5e9868087fb 0xf431f83fd111e 0xb5c09080b10c56 0xf2c19c82bb078e)) (q (w 0x2c61c584e7108a 0x15440b885050935 0x268c324863f0902 0xc84058803f1492) (w 0x139c1e58845056a 0x46a058c6790716 0x158c315812115e6 0x14c401e803b079a))) (q (q (w 0x3442958b31078e 0x2c4039807500da 0x2bc2273c679004a 0x168c33b83fd19ca) (w 0xaec1e383cd0c7e 0xff603a806d0796 0xf941f68b830ced 0xff433e86e70d02)) (q (w 0xf2c29883cd0672 0x1d4036852b078e 0xb5c33a80b100e6 0x11f2058c67909ce) (w 0x159450e43fd895a 0xb84159447d8946 0x200430644e794d2 0x11922b1c41301d2))))))))) (q (q (q (q (q (q (q (q (w 0x1cb434046d98842 0x19dc1a18af30ddb 0x1bb23a4c59f0b46 0x168c33b83430b3e) (w 0x202e52185fe9003 0x19dc0a1c68f0286 0x1d2440088238bce 0x4bc38347498b46)) (q (w 0x1c1e3a480371002 0x223e1c189c1132d 0xd0c44786d90ce9 0x1a041b287070c1a) (w 0xda42cf85a30cee 0x19dc2cf86ed0e92 0x1f6a383c3430b46 0xe244c4841b132e))) (q (q (w 0x19dc5d283430cee 0x1c1c33985a30686 0x244e1ed84688e93 0x1fea48cc82315e5) (w 0xd9455c897d8f7e 0x19cc3a4812f1232 0x158a383c5a30e0e 0x15bc32e867f0702)) (q (w 0x19d421b859d0aea 0x1efc33985450db2 0xd0c090860d0ff6 0x37c40b45638cee) (w 0x29c36c86728e93 0x37c44781270cea 0xf841be897e8db3 0x11943b286730cfe)))) (q (q (q (w 0x4fc2ff8399051e 0x158c36c86170fb6 0xd841b483650f6a 0x1a042d186770686) (w 0xa3e09787070b3e 0xa3c2f3814315e5 0x20040a1c5a30cee 0xf1c1bd8674851f)) (q (w 0x11a44c483cd0842 0x168c33b834306f7 0x119605383998286 0x1a0405089130bfd) (w 0x11a41e68a3c8ac7 0x31043da85630db3 0xd0c23288050ce2 0x18fc2cf85a30cee))) (q (q (w 0x19ca232c1430e0e 0xd0c23288018e5a 0x167c34085a30cee 0x22c36c44658286) (w 0x1b66396867308b6 0x19dc1a186710f6a 0x50c2cf86810b46 0x1c1c31f85e7004e)) (q (w 0x19cc4b58398902f 0x9c40b8805051e 0x50c09087070c7e 0x1194315428f8bce) (w 0x158c1bd428f851e 0x1b621bdc6811002 0x1ed41bd862b15f2 0xa3c1b083650ce2))))) (q (q (q (q (w 0x1a04383863f0286 0xd0c2d1859f0cee 0xa3e1a389768287 0xdee1e9890d0d01) (w 0x4721ccc12112b5 0xe6433d44658fc2 0xfa2b1cc810733 0x73c3ec46d98642)) (q (w 0x9440cc88e68e0f 0x10844c0424f849e 0x1f8617c89f08fb3 0x5ba400c8bd0ce5) (w 0x1aa417e87c904fa 0x5be22a86d91832 0x123a3e4c0f119e1 0x15bc35948179146))) (q (q (w 0x332446784350202 0x205c4f289b5053a 0x1dc36a81691472 0x6a420c84151732) (w 0x1aa417e816f0f92 0x1aa407886d91832 0x209a0b7cc730db2 0x1142359c07100da)) (q (w 0x564450847f0836 0x16843d386730e3a 0xd9c1b189fc88a3 0xd9e098860d0266) (w 0x258c3908a0d1851 0x1dc12888870b3a 0x2914090867f0a82 0x220c2d086810b46)))) (q (q (q (w 0x21ac33a8573078e 0xf9c1b3847f0146 0x2384306812f0262 0x1b66306813107ce) (w 0xaec59a82bf13b1 0x29141f3847f0db2 0x183409783670146 0x12f416446d98262)) (q (w 0xb9a164c04502f6 0x14cc16483390346 0x1064650852b0cfe 0x1ce4035854504a2) (w 0x2cd4034806704a6 0x11fc06380cd0d02 0xfcc00685a113a6 0x4bc15682af0b46))) (q (q (w 0x19cc09981310c1a 0x1e7c22840cd8db2 0x86405f41a3881e 0x251c1d480c90346) (w 0x220c187803b0566 0x5bc19d873105d2 0x33423f886b0836 0x4cc4e9856102d2)) (q (w 0x1b64306812f0262 0x68e102873c817f 0xce401d89630c85 0x190c0de84d68593) (w 0xb243b1805f0396 0x68c12888870246 0xe7437e867f06ea 0x168c02786730242)))))) (q (q (q (q (q (w 0x21ac33a85a10d02 0x18342b0816908fe 0x4c4097813313a6 0x1b6406680bf058e) (w 0x221c16481228397 0x19fc1ba81a304a2 0x4cc36c86730242 0x1bec4f042c98cea)) (q (w 0xc3c19e82c9043a 0xb1c0e582b30a7e 0x21ac2b08681017e 0x4bc23f85a30b42) (w 0x4c430680cd0db2 0x18c061824a817f 0x87405f88a1063a 0x13c04d835f025e))) (q (q (w 0x72e098860d0266 0x68c03c87c701e5 0x18c1ba80bd0186 0xc741c786810cea) (w 0x22841f783f510d6 0x19cc09780bf019a 0x13c04d835f0db2 0x19fc09981310c1a)) (q (w 0x27b453e40bd8396 0x2d72079c6730cfe 0xb1c079821d0df6 0x3ce098809b056a) (w 0x130437c887902fd 0xec031800b0186 0xcec3988a070626 0x22841fa85a301e6)))) (q (q (q (w 0x2fc06680bd079a 0x4c4097809b009e 0x4cc306835f0db2 0x327c2b488e0817b) (w 0x33615a8894817f 0x3ce5278a9914cd 0x1dfa0bfc1650789 0x18320d1c7cd071a)) (q (w 0x12620e5c12f024e 0x602163c4a50332 0x3220c0c18d0202 0x1d40358c150fd2) (w 0x1e403e8c148593 0x330426b407d8592 0xb9e2ca867e8593 0x1ffa189c0390de5))) (q (q (w 0x167c3c7431d8abe 0xfbe18682b2878b 0xc7a1faccbd11dd 0x244200fc305003e) (w 0x2ef2228c3cd1076 0x72457144bd878a 0x41c0858081052e 0x9bc25e81490036)) (q (w 0xc1407b83e5079a 0x165422880df0916 0x33f43c789571396 0x153433f85530ce6) (w 0x114601b8bbc8217 0x4b443a80df1209 0x29c3c783e5079a 0x22c422885530ce6))))) (q (q (q (q (w 0x153433f838b014e 0xf941e68cfd078a 0x11462a986730f1e 0x52455b8cb90fc5) (w 0xf941e68cfd120a 0x8e42a986730f1e 0x2b3a25ec4510216 0x16561c380ed014e)) (q (w 0x16542288ac30979 0x153433f810b19fa 0x2ef411c85530ce6 0xf1408584511586) (w 0x1e3c1f283cd19fa 0x42e11c85530ce6 0x19cc3c783e50ced 0xfba085c10b0aa6))) (q (q (w 0x42c50443ef8582 0x154c339854d0cfe 0x11462fc86ac8217 0x110a25ec14b170d) (w 0x1dc59b4443879a 0x306441386a88b2b 0xf4c46e45f980ee 0x1bf60768b788df7)) (q (w 0x8de0428263046d 0xcba131c2610495 0xd164d383450762 0xcfa1d8c2270ec5) (w 0x3ca39ec1e716f6 0xaf41ac477f81d6 0x6540c484a686b3 0x129e1a88a068313)))) (q (q (q (w 0x75a3d3c1c116f9 0x1e9c14141d781d6 0x1e9e0bd81e3172e 0x10409b86b318a1) (w 0x18ac01281f30bce 0x414098811c8f8f 0x209c020804b00a6 0x1a0429583d91262)) (q (w 0x5a412d82310492 0x18ac33985ff0f8e 0x1c4054809b00ca 0x1c2c012806d014a) (w 0x5ec09087ad03c6 0x22c5cb8be30cba 0x2fc4406404b8ec6 0x1c40bd88e3104e))) (q (q (w 0x12e3b1804b00da 0x24c2029c73b0ce5 0x22c02580530f3e 0x17fc038817b11c6) (w 0x1e1a025c7630136 0x14ae33e805389f2 0x116420b87a3016d 0x79c51180250cea)) (q (w 0x240447e870b09a6 0x1dc0378adf04da 0x5ec090820f00e6 0x444056867f0096) (w 0x2de2aa8673011e 0xb4c28a889b0cf9 0xdc15a82c30bce 0x133c0f387ab004a))))))) (q (q (q (q (q (q (w 0x23f40cc870b0ce2 0x1cc136878b1202 0x18ac0378adf044e 0x12c0bd8555016e) (w 0x14c33f40b7815a 0x18ac047893080a7 0x14c338803d104e 0x21040f18b490cfa)) (q (w 0x2b7c12f8169034e 0x5ec107807300ee 0x2f8c339804b0cba 0x1cec05b86810f2a) (w 0x2d3c33a40b78ce6 0x12040298671104e 0x2d24130867d058e 0x83c039807715be))) (q (q (w 0x12c102865d02f6 0x18fc5f18c850cfe 0x2dc2ff87950ce6 0x9745c244178c7e) (w 0x105c5ee81e3044e 0x12c0bd80b70bfe 0x87402540b78c7e 0x12c1078168882f)) (q (w 0xf944d3867688b3 0xf1c097878d079a 0x1043388aa500a6 0x19f403780771162) (w 0x1eb422c81f503e6 0x105c565804b0cba 0x83c63a405397c6 0x14e0258acb00a6)))) (q (q (q (w 0x13e433e81430a29 0x19c4267878d0ffa 0x22c4480825f0332 0x89c0d38cdd02d2) (w 0x14c5ee81e300de 0x12c20b8c85016e 0x18fc0bd8be30cba 0xdec20c8a7c8097)) (q (w 0x168c19c86730cee 0xb1c46a82b51576 0x1672029cbdd02f6 0x48413680531a22) (w 0x12c2488c190cfe 0x1cc31f8bdd044e 0x1c0458a405380ee 0x5ec338880d0662))) (q (q (w 0x235415a804b0cf6 0x245c25840b78c7e 0x48411c80530aaa 0x124460c867b0926) (w 0x2aec05b40538096 0x16443c687950ad6 0x945ee806f00a6 0x124458f874702f6)) (q (w 0x5ec3fc863f0096 0x93a029c63f0096 0x69413d827f153a 0x12443a3817b00a6) (w 0x1152029c63f0096 0x1c7205bcb050492 0x253a0ccc1b10136 0x20340d8c11d0076))))) (q (q (q (q (w 0x29401288e30c56 0x96c2ff8c7503ce 0x22c0bd812104c2 0x14c5cb89010ec6) (w 0x66431f804b0922 0x1d8c5cb8901016e 0x12c248817b00a6 0x6c431540538c7e)) (q (w 0x26c052880d0bfe 0x940bd81210152 0x1eb402584910116 0x19ca05bc63f00a6) (w 0xf455d862b1272 0x9842ff889b0ce2 0x7cc33e82c70bce 0x1d8c11381691692))) (q (q (w 0x29ac01280b7155a 0xad402987ad03c6 0x5ec090849111aa 0x1192029c04b0c7e) (w 0x8743b1808b0136 0x18fc090803d0c56 0x2e242f3804100a6 0x2de31f817b00a6)) (q (w 0x15b20d8c2b51135 0x50439686810886 0x5062f38677069e 0x168434085450d99) (w 0x19c416086730282 0x1eac5cb85250362 0x80c65d81950322 0x12c33d81210cfa)))) (q (q (q (w 0x1eb40dc85e700a6 0x18fc0bd80b703ce 0x18ac31d86728283 0x1fe405288e3179e) (w 0x9643b186810bfe 0x5a4108859f0462 0x6e40a08bdd03f2 0x5ec05b87ad03ce)) (q (w 0x2de029804b0c7e 0x1d4c404806d0fd1 0x12c01287f91372 0x18fc0bd80b700a6) (w 0x14c10889a8816f 0x18fc0f981f702d2 0x2cc3394141816e 0x91c12d86810282))) (q (q (w 0x5a427a8211172e 0x7ec0f981f70cfa 0x12c33d863f0242 0x6620a0c0b700a6) (w 0x167c3e94199994e 0x6745ee867b0332 0x12c1238abf1a22 0x203424087630136)) (q (w 0x78c029821d11c6 0x5040bd81e70076 0x1a020ccc63f016e 0x19cc0cc825f0166) (w 0x344410e824711c6 0x5045ee81e70076 0x5ec0258053016e 0x6ba059c1210c7e)))))) (q (q (q (q (q (w 0x15141dd40b7839e 0x2f1c5d0414187b2 0x13ec0598ba68333 0x1f044bc41af8a12) (w 0x6e609089de8363 0x1b3206bc42901ad 0x15342ce420f8a82 0xdee470867e858f)) (q (w 0xcaa20bcb1b0cfd 0xef41e8846305d6 0x101a175c2b712da 0x1d9a195c32b08c2) (w 0x2a1220ec41d083e 0x107e1aa830d0036 0x1b22214c50111bd 0x110e21c84371396))) (q (q (w 0x21c222ccaa70cfd 0xdd4339446189ce 0x1196297867e88c7 0x1012258c4bb0a29) (w 0x5ac495446388c6 0x133e09088ca8977 0x1496354879f048d 0x4b21d1c3a30b2d)) (q (w 0x28bc0b4452f806e 0x15ae0d58a5f0c2a 0x19fa31dc12115b5 0x2cc433f4701935a) (w 0x25142cb8a248e5b 0x1d4e10f87cd0a52 0x83e33d820f0cf9 0x17c0f281bd1241)))) (q (q (q (w 0xec5b3835f009e 0x19ca027c12f0266 0x6f630686d910fe 0x18340de85a10f21) (w 0x18fc0278670837b 0x183409884fb09f2 0x1b662d1860c809f 0x19f402781bd0b39)) (q (w 0x1b662ba81210db2 0x16723b3c5a10c19 0x6f4090867d009e 0x21ac0068ca0809f) (w 0xb5c5f384710866 0x15c42b9867b0cea 0x4bc36c865d009e 0x168c30681310266))) (q (q (w 0x293c31f404f8c1a 0x1a2e2b8868a837b 0x1a2c15b85710d6d 0x1ade36c865c8d17) (w 0x79a36ccb030cb9 0xdd443d47a397aa 0x109c27185828f57 0x264429d87fe89c7)) (q (w 0x1e663cc867e8b07 0x19fa1c3c3870cfd 0x14e433f42118422 0x14ee29d867e8a73) (w 0x19fa294c5290cfd 0x145c29e448b8916 0x87e10f867e8a7b 0x19fa248c5170921))))) (q (q (q (q (w 0xe0433f437d86fa 0xe161c2867e8703 0x19fa1c7c517071d 0xe2c33f438d871a) (w 0x14de29b867e8717 0x19fa10ec21d0cfd 0x145c3ca470d8e1a 0x1e3628b878c8f2b)) (q (w 0x19fa247c517091d 0x8ac33f47ad90c2 0x1f1e4c8867e8457 0x19fa3e9c98d0cfd) (w 0x254433f46e38dc6 0x1fe64a2867e8fc7 0x19fa3fec9930cfd 0x281433f47ff93c2))) (q (q (w 0x210650c867e9013 0x2742430c9650cfd 0x275433f48758a2e 0x21ee512867e90f3) (w 0x19fa43fc9e90cfd 0x1c5c33f42e185c2 0x220e545867e8e2f 0x19fa443cb770cfd)) (q (w 0x1c0c33f48959366 0x226e4dc867e8e07 0x19fa39ac7350cfd 0x27dc33f48a3979e) (w 0x2096412867e917b 0x19fa465c8d10cfd 0x2ecc33f48d1976a 0x239e570867e91c3)))) (q (q (q (w 0x19fa477ca510cfd 0x2f9c33f48fd96ba 0x1be637c867e9203 0x1a7a482cbf30cfd) (w 0x145c3e1469f8a2e 0x243664a867e8f87 0x32c2489c5171949 0x334433f49178a2e)) (q (w 0x24ae671867e9233 0x19fa472c51711c9 0x232433f493193ae 0x15f628b857c9193) (w 0x16123e6c7cd0cfd 0x3dc33f45858a2e 0x24e65d5867e81ef 0x19fa208c4110cfd))) (q (q (w 0x85433f46f18de2 0x1b26364867e842b 0x19fa4a2ca090cfd 0x145c293460b8c16) (w 0x253e625867e8a4f 0x19fa3aac7550cfd 0x24f433f475d8eba 0x254628b8a3e927b)) (q (w 0x1872476c8ed0cfd 0x1e7c33f461d8a2e 0x256e593867e8f3f 0x19fa4b1c9db0cfd) (w 0x2a5c33f403f807e 0x225e44b867e92cb 0x19fa10dc21b0cfd 0x145c35443418682)))))))) (q (q (q (q (q (q (q (w 0x25ae28b8c188d53 0x19fa4aac9550cfd 0x143c33f49779406 0x21c6438867e8a1f) (w 0x19fa424c8490cfd 0x268c33f498196e2 0x26465f7867e931b 0x19fa273c4e70cfd)) (q (w 0xb5c33f495792ae 0x264e555867e85af 0x19fa40bc517102d 0x298433f49a39492) (w 0x26b6605867e9353 0x19fa4d9cabf0cfd 0x2f6433f40bf817e 0x68e0d1867e936b))) (q (q (w 0x19fa18ec31d0cfd 0x2c433f49b99712 0x17e628b85f88163 0x19fa029c51700a5) (w 0x118433f44438886 0x145e3a9867e88c3 0x19fa027c04f0cfd 0x1b2c13545838b06)) (q (w 0x19fe2a4859c84d7 0x1a1a365c03d0de5 0x1d4e3508121187a 0x2cda4e8cceb0d41) (w 0x2b3c33a49d3870e 0x111a23dc47b19fe 0x3fc3a0846f15ae 0x11ec4bc446f9356)))) (q (q (q (w 0x8e414480770f16 0x82223dc0a701d6 0x5a44bc8c2917be 0x3ac053878b0426) (w 0x11ec0d58491034a 0x8cc07e829c93ab 0x275414289d780f2 0x3ac05381a50f2e)) (q (w 0x110400f49d588f6 0xacc285851118be 0x26142d184a517be 0xa144bc8c290412) (w 0x12444ea837f00ee 0x6940d5883f03be 0x4b401b878b08f6 0x275a00fc0eb014e))) (q (q (w 0x87c43d838b034a 0x29c3cb801f0e02 0x8cc044401f81d6 0x1e405d83a501fa) (w 0x87c43d838b078e 0x1534044c0a70f2e 0x192200fc0eb003e 0x11ba00fc01f03ae)) (q (w 0x293c53386a900ee 0x29c3cb82471346 0x257c00fc01f01d6 0x271c05386cb1a22) (w 0x2ee00f865d0216 0x19da07ec0ed15a5 0x49c38d88531222 0x19da1d2c3c7079a))))) (q (q (q (q (w 0x23ac30b814b1a1e 0x179c1d2838b040e 0x4b409380370e36 0x1b2c338801f0cba) (w 0x26445e58616874b 0x3f433a83a501be 0x2ec053801f0cba 0xe960978b2e8177)) (q (w 0x1672220c5850b39 0x204086446f8d52 0x436280863e8103 0x1a4a23dc6070c2d) (w 0x1892285c08b0ec6 0x1a92288c6b516de 0x13d432b4607984a 0x943f3471b8caa))) (q (q (w 0x20fe2a5859c8fcf 0x325a2eac5d50ca5 0x10bc5bf495f855a 0x271e41f8672885f) (w 0x22b2237c54b08dd 0x36c08d8015802a 0x2444165841d0b4e 0x2756511809508d2)) (q (w 0x11fa4ebc073168d 0x70414b49d99682 0x99e116826693b7 0x17ea4efc075168d) (w 0x11aa4f0c08b196a 0x10d4420446b8242 0x27a617d8b0893cb 0x14524f6c48b0855)))) (q (q (q (w 0xd8419e873d05ca 0x254c33942e58076 0x58c0d288508e7b 0x32445a8c0490a3) (w 0x259c33b43a98752 0x4845d848b58bfe 0x232a4fbc63f12cf 0x116622c87cd00de)) (q (w 0x1f5a004c3750011 0xe6c1c747d781be 0x280627c866a871f 0x280e3288553143d) (w 0x1a42502cc2908dd 0x1a16342868718aa 0x1aaa504cb6d1445 0x28360488a230cb2))) (q (q (w 0x15e630085790c1d 0x141c34885271005 0x14cc28f4527941a 0x1a0e34186868a3f) (w 0x19ca401c8bb0bd9 0x77c54f48bb940a 0x5a2502c0eb0eee 0xa6a506cc2903f2)) (q (w 0x21a4174886f0a32 0x80c0a889e300ae 0x65407589030a26 0x124401e81e7094a) (w 0x76402e815e80af 0x156407f80230666 0x1d0420c8afb1122 0x2c4c44c89030e46)))))) (q (q (q (q (q (w 0x3ac096807102ee 0x227c33a405d807a 0x4b4045806f00ba 0xad42a5803d01d6) (w 0x21bc53f405780ae 0x297a02bc03d00ae 0x6ac30a816901d6 0xf6339803d00ae)) (q (w 0x15e0d584911019 0x1694157853d0ad9 0x6240a587ed0586 0x5a45a48127032a) (w 0x293c52f80f300de 0x203424880eb16fa 0xf402b81e3007a 0x77c075837080af))) (q (q (w 0x2bec09088ba80bb 0x3ca0c4c59f0452 0x2c8c34041959426 0x2bec0ca818903c7) (w 0x1741458c5f0452 0x5dc0ef81dd02d2 0x15e01e803700ae 0x25ac35480ef01e5)) (q (w 0x271c3bf8d1080bb 0xf4090829300ba 0x79c506859c80bb 0x5a430a817712d6) (w 0x19cc2a5803d00ba 0x83c340405d8242 0x25ac090883e8313 0x77650286fe832b)))) (q (q (q (w 0x25ac14dc121138d 0x1aaa3bfc1dd06e3 0x34443bf47ed85da 0x15c01e805d03ba) (w 0x2d4a02bc63f007b 0xc043b6405d886a 0xc063c286ac83bb 0x5661af815908fd)) (q (w 0x1972376c6ed0ced 0x13dc351476d908e 0x188426e46a78d4e 0x17fc0a086808c43) (w 0x185c36086768283 0xf041f086f48eff 0x1e160388a288783 0x167241fc597168d))) (q (q (w 0x149c324459d98e2 0x2c2a293c1210af2 0x17341bc4579844e 0xadc4b683bd0722) (w 0x47408c80130066 0xe461df8ae686f3 0x2d1a1dfc0a70d95 0x39c08445cd924a)) (q (w 0x27ac34e46cb9382 0xacc1d38460908f 0x122c3e9899b112a 0x27cc1608846874f) (w 0x274412446185fa 0x20c625588308fa7 0x1e7a423c48b1931 0x22463c5807100de))))) (q (q (q (q (w 0x1162253c4a71085 0x13a460048958916 0x13a442f816889d3 0x22660fc81e689d3) (w 0x227e4f986cf0ea1 0xb044f983dd0de9 0x22ee0788cf28deb 0x28dc26b81df067d)) (q (w 0xabc43087ff05fe 0x16842608b6b055a 0x105c371818f0b46 0x220a0c7c48b156e) (w 0x26d40d6821d02ce 0x105c0c7817b0916 0x8743fc44178b42 0x2d8c51b87fe8983))) (q (q (w 0x168420b879915d2 0x122c371818f0982 0xacc15e82fe831f 0x63c2458ae911de) (w 0x2e4c0f2891c882f 0xbfc19c85a309e6 0x2ba44778799043a 0x105c3fc82af031e)) (q (w 0xaca20bc5a10916 0xb0a48ec2bd05f2 0x24962d087c70716 0x122c48e8915055a) (w 0x60a48ec7fd031e 0x87c2d0821d042e 0x1fe448a85a30672 0x1ff448e82af0562)))) (q (q (q (w 0x60e20b818f0916 0xac448ac5a310c1 0x247620b818309a2 0x63e48e8925031d) (w 0x60c26882ad1229 0x168429f4915882e 0x1f844da817d02ca 0x122c3ff82b303be)) (q (w 0x134448a818f0da2 0x249648e84170306 0x14fe0b284b90a7d 0x129429f893d0931) (w 0x63c4e489250ffe 0x6fc48e89150566 0x60e24584170306 0x8520c7c1771131))) (q (q (w 0x22cc58041bf98ba 0x22bc0e08200882f 0x58c07282968403 0xab40e7820102ca) (w 0x25ec2d181570036 0x11fa0abc01b02ae 0xe2c1e3453f886a 0x1fe1bf807e8fff)) (q (w 0x218a220c6a90881 0x18aa1cec43f073a 0x4de2ff85e7026e 0x2bc221fc5191385) (w 0x19ca431c67707a6 0x226615a82c10e6e 0x11e2457c0a91721 0x11e605280df0dd2))))))) (q (q (q (q (q (w 0x10d407187490825 0x21c442e88428e93 0x20c4294485d870e 0x5ac123848b12b6) (w 0x151c11e823f040a 0xe2c4d487c6847b 0xdf41e348318916 0x1ffc1c5831c90e3)) (q (w 0x24dc33a431d9062 0x142e348318cee 0x4641de83d10026 0xdd42a58a23023a) (w 0x22ce24581a28b8f 0x1d9248ac38d166d 0x97c60447658eda 0x2476688897884bf))) (q (q (w 0x1eba492c20912f1 0x153c24b47af8242 0x7e42788514892f 0x3442b544f182c6) (w 0x24de4a985cb004a 0x2a4a414c3cd1051 0x65c064495b8242 0x1ec1f381551182)) (q (w 0xa540d4877682ab 0x185430e8040832f 0x103e0e7840e8c2b 0x1b7a30ec50512f1) (w 0x309c5bc46df8242 0x271e39089789353 0x7ae1a181eb00c5 0x199a4f1c1211469)))) (q (q (q (w 0xe0c15946678242 0x27ae4e0841314ca 0x281632181830c81 0x4960a680390249) (w 0xc72506c17b1371 0xbe43904a13814e 0x2ee250bc33d0de6 0x1f8c10e8b47017e)) (q (w 0x1fda3f1c38b128a 0x54c15947f78242 0x11c62388bfe9433 0x55400782d91489) (w 0x287e04e8a1d9182 0xf1a08cc1210231 0x4840ea4a21813a 0x74e09081d283ab))) (q (q (w 0x46a08ec1210239 0x48408f411b8242 0x8fe090823e823f 0x2422120c1210481) (w 0x48432c49098242 0x176e09085da8cb3 0x25d249ac1211269 0x48422649758242)) (q (w 0x22ae09088aa889b 0x1e0a366c1210d99 0x48446347838242 0x22de09088b6918f) (w 0x48a12bc12104ad 0x4843e241238242 0x277609089dc8f8b 0x30ca2c4c1210b11))))) (q (q (q (q (w 0x48407d4a238242 0x9ae090826a81f7 0x19fa107c121041d 0x484501467f8242) (w 0x1676090859c9407 0x1faa237c12108dd 0x4840c447eb8242 0x275609089d48313)) (q (w 0xb1a1bcc12106f1 0x48422042c78242 0x8f6090823c8883 0x171a383c1210e0d) (w 0x3943aa41218242 0x28961c588b08b8f 0x28a634689ed1851 0x19fa05ec1110179))) (q (q (w 0x15140e24a3589fa 0x1c262a28708838b 0x1fda51bc4f70cfd 0x15143d547f78a86) (w 0xe2c280028f57 0xf205dc2390175 0x1dbc14c403d803e 0xd1627c83449477)) (q (w 0x28aa51ec0310001 0x2bca515c3ed07ce 0x12fc2764a3f8b46 0x13b64898978897f) (w 0x462522c7590cb9 0x25c38d4a498bf6 0x25ac4bc4a4b8f52 0x2986640897894a3)))) (q (q (w 0x25e2532c2c70c91 0xc9c1dd4a6998e6 0xe1c2094327823a 0x2a2e283897894fb) (w 0x12fa549c74d12f1 0x6b42cf81631806 0xab41a98bf50ea2 0x34408d44bf85f2)) (w 0x2a6606a8118952f 0xc261658309171d 0x54ec0d11269 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,27447607302),(1,74962071605560355104497695),(4,6612357719400096767539256075337800),(10,36876480659258539616886795),(15,118210050777247),(21,4169446089253156413457),(30,8523238031402942586995),(31,102816619053134),(37,129208119910446),(39,86871888511009),(41,127005874872366),(43,69823362131476081516896302),(44,67706339863979995392180257),(46,1013430326775996573),(62,534846620821112814623561818262),(63,7933059316282608001174),(64,8117414168678488031372),(67,75263491412736369298186390),(68,968376734893424754),(87,72846451578895381797847193),(88,71032878373021100350234738),(89,15503646766),(90,8006819269330750095513),(91,128654404575279),(92,123153222058080),(93,8523364132191635693600),(94,932345738648887327),(95,136903627563122),(102,896269657999597593),(107,549489187284803613),(121,8670811983992618975386),(123,995415378846400626),(124,549502383840256055),(125,355810211233259546),(126,1040451924875534486),(128,126456119107681),(133,716137765653635104),(134,11677851755),(140,17594266632214),(141,17594266632206),(142,17594266599438),(143,17044175241230),(144,2332729673507765141262236626706454),(145,63229301317719),(146,7637668203529170501777),(152,86871888822305),(153,86871888756769),(154,1080977166776893472),(155,86871620321313),(156,3579060206901097914393),(157,1008893188151312417),(160,1116976276310638614),(161,1974481),(169,65289410557456870878118033),(170,8302003200008452776086),(171,4564086917310617904890389004951599),(172,8302025743848468324497),(176,4132304886632550826000),(182,136354878382177),(183,13893034107),(191,131953543487632),(192,1035919732711039073),(193,1058472921126355058),(196,136355549888627),(199,1085494515534733454),(202,128650578870359),(203,129205167038621),(204,8855085732554758021134),(207,123709286916303),(209,136354610241650),(215,12281847919),(216,128657491148910),(217,2312467073967056459845277998899214),(219,544997684231585830),(220,67078330392679),(222,1058448728715903022),(223,56523739202121217682391154),(225,1085494515534741673),(226,544983388365709337),(227,66497783078335928956305556),(229,1008892088773951521),(230,8892389092256384262289),(232,3948067134974747607087),(233,495422350444281870),(234,495422350444249102),(235,118210050842783),(238,70730425575202410382721178),(241,1117012564825235516),(245,5903611202507966652465),(247,4169428061659701960721),(248,7895909108658951815200),(254,3800470679781707800623),(256,39881059109978179613914924384286548108),(260,128658297176175),(262,72844680538322124993282214),(263,131957099798643),(264,100617462112370),(266,6936818041063652671602),(267,12148170866),(269,842273745968218226),(270,12282388594),(271,12550824050),(273,1080990366889271354),(274,302093641566565314099669467208),(277,1117016966630621298),(279,7969808679346279465096),(283,75264635128894884081279129),(285,517946396499173414),(286,69820004526785198222139414),(287,531455546046595094),(288,531454995955236886),(289,8855148791199838298142),(290,4501523517975895973914),(291,1917051),(292,103916131229862),(295,8597025012095827361942),(299,69823804902845401920643094),(303,136901480013993),(305,1121496924475826326),(306,136901614207129),(307,1116996623853338792),(308,136351858475160),(309,6420115518127054569486),(312,1080943080708104230),(313,544988887400505376),(314,517946946456272922),(315,481918149437243418),(316,4501523500381562552346),(327,436897547668365329),(332,8855491084562996314142),(333,117655932395630),(335,114910240571529),(336,15704399983),(337,409860003831472142),(338,463901001343385614),(339,391843957598109727),(340,355810211166109718),(341,222657614946376),(348,118211393192089),(355,67077927714871),(356,1080993118353334442),(360,96217938993297),(362,995414828620832910),(363,129207314276466),(365,1058466323519627465),(367,53198934889711963091353740),(368,1058472920589344882),(369,55616786528941771532173456),(370,596757828733772546724802691217),(371,120410952949874),(373,19608344257928878710691057739126456326),(375,542264285204920222572702072854),(376,481935193410887691),(377,3911061066183834943494),(378,817073675299505495314382028870),(384,1053968771675185248),(385,549504032906371119),(387,4501442453181932240922),(388,3431468241014034087942),(390,113813212414094),(393,8523364149783822516369),(395,129206643695786),(398,1058472920454709362),(401,302090920856209824533436432410),(403,292180448849479570546172878870),(405,2474726347773955364283272279629850),(406,495439944778072078),(407,495439944778039310),(408,495439394686681102),(411,932356186829086879),(416,70730241089731879131857010),(418,34155733464320174276665358),(420,8892389088408227872910),(427,8670956116774760267930),(428,1085494517682487497),(434,132505379938449),(435,968388829454237729),(438,72543814313632103021019278),(440,128657222688878),(443,4206317070399367184467),(444,2393606614693014837595022058315798),(445,118761685704818),(446,118211795902578),(448,120410819158130),(450,14295916658),(451,120410953375858),(453,14430134386),(454,14698569842),(455,981904030141407347),(456,126458401546439),(460,128651048697903),(462,8265136760400725508246),(463,1103511116020621519),(465,136355885293757),(466,118208171581473),(467,8892389116448727556210),(468,547234787217611054777789235344),(469,136354877882478),(471,29319845736439718850330655),(472,8523229028602338467990),(474,711634168174010400),(475,531473140380483654),(476,531473140380483606),(477,531473140380385302),(478,531472590289027094),(479,1040449725315539103),(480,8006855315719552426126),(482,16174211127),(500,136903627759817),(503,8523364152535823220878),(504,4243192539750297198647),(506,8486475169637500330190),(507,9150593986187843231944),(508,1008925627905581208),(509,6715024718229082996767),(510,36574249303445074409349167),(512,35666890756857258307739673),(513,549489738181656650),(514,549489738181656602),(515,549489738181591066),(516,549489187821797402),(518,65893172495472089247703110),(519,1035928531555762223),(520,8634067138824910782578),(523,132497258659866),(526,1747449987975569480),(527,62569475050789542951002254),(529,62871780364736984255660168),(532,64878367170607),(533,1080993118353318063),(535,544998783340470301),(541,1053962171786944566),(543,67707889381459041935024160),(544,1117012566570066030),(545,75264155662188648540119154),(546,4353823459647710224415),(548,508960090313981969),(549,74961001577306090384318496),(550,549504033309335631),(551,3579078210303484485654),(552,8486511163792654278743),(553,481935193209544730),(554,12617998487),(555,463918595744325646),(556,124259512541298),(557,355810211233259542),(560,8892389116448727556303),(561,7895755965930320650266),(562,124258908258418),(563,594280740356733602934993903648),(564,53332220182560),(565,7919788142),(566,7489927595210406977578),(567,119854485848151),(568,557139817803616813334603636872),(569,1035928531287408799),(572,927842140230508701),(573,702620371849437243),(574,1080990919330308294),(581,129208120270962),(583,15436898419),(584,15705333875),(586,8670987630975357657242),(587,4058752127208774098982),(588,9150666051479267508390),(595,8670983143871089336518),(600,8892393607402762928297),(603,67707446776694862814560288),(605,6161743977814304374806),(606,123707340349597),(607,72846451569883784362279086),(608,124259109625970),(610,35667591841229448464261202),(612,508965588342104111),(613,36876296268389995665547306),(615,78617229123610),(620,8670987641972487217325),(625,549502933797658701),(626,33853944816845430664527916),(627,1058472920589369458),(628,72846451511323793389117610),(629,1058458625931321514),(630,1117019159613300846),(632,72846414752957380297089193),(645,571994192503022884788084400151),(647,8523287577596651708530),(648,74961665660079549385949243),(651,136354609979506),(652,123159933321309),(654,481938492550144026),(655,4464630029828477116471),(657,72544182690003443488702478),(658,1040451374784331899),(659,5030577385829137700545378296455215),(660,134155586650226),(661,1080928789473124411),(662,120410080772283),(663,788217356300238993),(666,36272091640008665385730100),(667,136905641074802),(668,136905640812658),(669,134704470073458),(670,134704402956403),(671,8302021240248908120221),(683,545000433816240216),(684,1013431422864801934),(685,1085496717980688557),(686,8671005645374336917646),(688,12282405017),(689,128655343665199),(691,1121524415823536303),(693,1058448728514576526),(699,517972787932512298),(700,1117016964818444402),(702,837756400364838942),(703,463901001410535438),(704,414381199000559647),(705,9150643533480057020530),(706,136351656632435),(707,1121523314097250473),(708,3579078225698459222047),(710,378344154972897286),(711,6715299453202066006103),(713,1013428124397068441),(714,1053962723153830042),(715,136355885252797),(716,7489927596308643373082),(717,968375087236792473),(718,102262501171310),(723,26105430022),(724,1035945575932575886),(725,27179171846),(726,168778524885032),(728,213862662881379),(729,3187015),(731,123157785567328),(732,1040455772025569327),(733,4206118886174890213382),(734,1080987069696835665),(735,195168951697480),(736,100065759387671),(737,224306009833544),(738,824258249557745814),(739,842273747042017394),(741,391843406298734618),(742,9150580471538992431218),(743,16107036719),(744,508960089509019662),(746,569507428439228404984684601398),(747,1053962723153895598),(748,4464621025927757422624),(749,436892596644823057),(751,7600761199081552543776),(756,1062978719843836079),(757,119856432111632),(761,3947959048583220944910),(762,74961444524348241982791712),(763,123159932764192),(764,932343539492151411),(765,963870386419859479),(769,72543814300120751429386270),(770,8043600154838469697559),(771,1080992568060010586),(773,1053945128820097138),(774,123155906789409),(778,581897712522198554209873543283),(780,70730646931632093518160014),(781,65893320060420780015976506),(782,67078128984111),(783,67705601827569014437273659),(784,8670987621623938113618),(785,65288783350142316842197135),(788,8265069145375096692753),(795,9150593984536695742522),(797,15704440942),(800,131956831797359),(801,131957100232815),(802,1053965465556877359),(806,126458199982199),(812,8121114734),(816,7785332210516859183202),(819,67077591982135),(822,6936818032816577257612),(831,67077927714919),(833,8265105228602035347534),(834,74961665939350005014446112),(837,8634112167668318134343),(838,131956832059503),(839,123155772473377),(841,8043744286519219970071),(843,69521130730622216419066004),(845,1117024663345487984),(846,1085484072322023622),(847,136353804116083),(851,1080990369036755034),(852,14630740083),(857,129207314800791),(859,102265185861665),(861,15435948079),(864,53331682918429),(867,63229301415995),(868,69823546729544850863652978),(869,8080574727575089422484),(870,7919771755),(871,14832836817),(872,1067469673812541582),(873,544997684231815238),(874,103916131229846),(875,9150621011629736509529),(876,1080992568060625052),(877,1058459725644046478),(878,932357836364963985),(879,7718396007),(880,8264979067335235330075),(881,1058473471284658290),(882,119311441690777),(883,544999334170386520),(884,100615985537169),(885,4501419935184130924573),(886,1117015858729320480),(887,9150666051479267770566),(888,990912328974811250),(889,1040449725315334286),(890,1040455223410811022),(891,116562259992721),(892,101167351930994),(893,544988887064510493),(894,1058466322848145550),(895,1058448728514674830),(896,102815746965618),(897,846779546565165170),(898,87971601817742),(899,1080990362594361391),(900,544999333096513592),(901,101716571013289),(902,103366643671154),(903,932355637073027214),(904,453139857111976738960301637702),(905,1049405241550602328),(906,702593979610554382),(907,9150602976892477169778),(908,247715023680618510),(909,1080992565644091446),(910,136351858401432),(911,136354878636151),(912,131957100691567),(913,120960977617055),(914,517963990832963654),(915,136353804632183),(916,136354878374007),(917,1040440377856114857),(918,1035946125620854898),(919,3800466176182080118798),(920,1013423728900579470),(921,1013406134097330321),(922,74962034734607802572284018),(923,396364600662482975),(924,136355885252793),(925,5973401625),(926,963800558974787598),(927,1013431426757615773),(928,120410617782426),(929,436879402505281550),(930,88521223381088),(931,1044962122311065775),(932,1013430323420323997),(933,932341340871843994),(934,14631256187),(935,1013431426891784399),(936,1040449725382910154),(937,8634085152673193967712),(938,842273747041992818),(939,123709286916174),(940,819718358127042586),(941,1117005969500332110),(942,1121511768352768114),(943,14362787959),(944,963870386419589150),(945,1040432131183337622),(946,837755300718993500),(947,136899802136609),(948,1117010367815278650),(949,1117010365936230430),(950,12483526717),(951,1116992773750186014),(952,1080977170870689822),(953,13825351791),(954,16107815023),(955,12617998506),(956,103366643802285),(957,4501523521274699767834),(958,102815075917977),(959,123155771949088),(960,120411020517526),(961,63229301448791),(962,972895730905194647),(963,64878904459323),(964,1062978718233223343),(965,932341340804694166),(966,16643973235),(967,16643973175),(968,16644489335),(969,360331405596942367),(970,14362271859),(971,118210050654367),(972,1062978720179241074),(973,120410952958111),(974,126457662529583),(975,1058472920119394418),(976,968388282987126926),(977,53199193171117051912388639),(978,1085494517078286505),(979,8523238035801391882410),(980,1080992564033478686),(981,4501550552768538435671),(982,1017933926604423282),(983,7919747163),(984,1058442131310518414),(985,13825335343),(986,13825851503),(987,4501523518525920698442),(988,1008854150655770649),(989,8634112177563386011744),(990,118761685950647),(991,14430150809),(992,15705260155),(993,126458199466099),(994,4243233072146943696927),(995,9150643533480191475826),(996,120409074098346),(997,129206173802669),(998,15167873138),(999,842274846687944858),(1000,8301958157414907936913),(1001,986407080079597682),(1002,986375740105891990),(1003,118208171581593),(1004,544998784078979163),(1005,10469777501),(1006,4464643554371925639193),(1007,549502933797789788),(1008,8670987641972487307438),(1009,118209782210674),(1010,4501514521223344242730),(1011,113812741693455),(1012,102816753819802),(1013,4058765613814977445902),(1014,9150566911256583331915),(1015,1116979576859156510),(1016,544998782937817117),(1017,62129588371516),(1018,136351656657006),(1019,4464575984431777832985),(1020,124259109585010),(1021,123155906756641),(1022,1062978720179503218),(1023,118761685434482),(1024,15436791927),(1025,8264825971336050040848),(1026,132505379938511),(1027,128655075270710),(1028,120410080764018),(1029,10671595544),(1030,1040455773099507878),(1031,3837386685927263756335),(1032,1058448728581857422),(1033,120410617757855),(1034,120410953302203),(1035,8375664083211111284851),(1036,4464643520833666670617),(1037,120960977617083),(1038,103915594293390),(1039,96218677321870),(1040,4169428084752130891790),(1041,123155973799969),(1042,986407080079573106),(1043,1058466323049865370),(1044,1049458018310078520),(1045,7416487435123968778406),(1046,113810124955694),(1047,8265069173412978876431),(1048,1008926171486371866),(1049,129207382008015),(1050,14765744330),(1051,120408805466145),(1052,136351656902713),(1053,119857237205085),(1054,8302003222551797006486),(1055,9150539939142346096754),(1056,120960977182834),(1057,123709622509772),(1058,1035946125889749142),(1059,71032915284523648158122098),(1060,8154429267762761384050),(1061,1013428127551529110),(1062,118210788810902),(1063,130300316123228),(1064,8486344547104082747565),(1065,1013429223841546390),(1066,121502545149984),(1067,1013431426891849943),(1068,972895727750733974),(1069,977399330801049742),(1070,8670983145520625279090),(1071,1085468127255675049),(1072,8855495628300301713522),(1073,1008926171419303968),(1074,1085485721589465289),(1075,123707608785049),(1076,936862535503962271),(1077,123709890977992),(1078,1058466322915647686),(1079,120410416210079),(1080,972895731307430002),(1081,118761685475478),(1082,134704403030131),(1083,118211594494102),(1084,124259512311922),(1085,103366643630194),(1086,102261762416683),(1087,134153036587122),(1088,136355885293748),(1089,1117016964482875506),(1090,8264979064586255155232),(1091,71032952232058840738758770),(1092,8892371075658583056529),(1093,64878770217019),(1094,127007620407462),(1095,120410819068061),(1096,71032915230462858631528562),(1097,71032767710572707816292511),(1098,1058472920723677298),(1099,6567554350629926445082),(1100,8523328116583991533599),(1101,842274297670320242),(1102,1085481321395208337),(1103,1040453024387555530),(1104,123709622419609),(1105,1098993770350174322),(1106,36876296263881448235851818),(1107,134702725243050),(1108,436899197002973213),(1109,64878367432783),(1110,4501523517975896342554),(1111,1040451924875927735),(1112,1040449725517127830),(1113,1117021915708088434),(1114,123155772538913),(1115,67078330368103),(1116,788217356233130129),(1117,1058466321506164911),(1118,8338770595064497520754),(1119,986376289995956366),(1120,7969961801733878521992),(1121,70730646931632093517963423),(1122,927837191353401366),(1123,355801964828868625),(1124,8302003222002040750194),(1125,986406526230118514),(1126,1053945129088696474),(1127,1085494518957400233),(1128,1017916332539568242),(1129,569518312129033970095808503830),(1130,1040455772025577647),(1131,1013428127551553686),(1132,126455716888743),(1133,549502933462163547),(1134,53332219789341),(1135,7919747131),(1136,1058466321506164850),(1137,118209782366374),(1138,15705358451),(1139,16375799922),(1140,8080583716078418067488),(1141,50031738896413),(1142,1121499123700424818),(1143,1058472919582457970),(1144,981902374229180438),(1145,15906595021),(1146,123155504037921),(1147,83566574952471),(1148,120960977641626),(1149,517962341498273814),(1150,9150602974692983881842),(1151,14161477815),(1152,120960977428594),(1153,113811198836895),(1154,9187537021625127215218),(1155,508960090381090833),(1156,64878568808539),(1157,4058693567217867997198),(1158,1058472919582482546),(1159,614085967264501865862003212471),(1160,53332488683552),(1161,136354877857907),(1162,1053962723153625202),(1163,1035941171979771982),(1164,581901340000777810079152406642),(1165,8670983144970466771151),(1166,128656685875318),(1167,9150666051479267893455),(1168,111611974221965),(1169,109962371203209),(1170,1053968770467315830),(1171,409860003831472150),(1172,508960086354534417),(1173,9150580471538589622386),(1174,391843957598208031),(1175,4353868498943659786262),(1176,124259512279154),(1177,53332421574688),(1178,436866758121570326),(1179,71031291772820798623186975),(1180,103366643654770),(1181,128657021952174),(1182,1121520563573293170),(1183,1008921775722152029),(1184,436896998114123801),(1185,8486488679886492393677),(1186,118761685508210),(1187,8634058125577939419334),(1188,481935193209561117),(1189,1022379245001465935),(1190,4058747614811778531342),(1191,120960977199218),(1192,571992983282041853086264336499),(1193,391843406298734606),(1194,1040449725315604594),(1195,1040449725315407986),(1196,129205234262191),(1197,409845160357371918),(1198,819742003800834062),(1199,1117015867454496920),(1200,100616052662426),(1201,846779546565034098),(1202,9187518983037898793074),(1203,67078129066031),(1204,118209849516210),(1205,15704481907),(1206,463919145969901590),(1207,534850550051423518200377278608),(1208,8597218666330316988586),(1209,481935193277063238),(1210,549504033107861535),(1211,1121520566325100658),(1212,8188248174),(1213,990895282853224588),(1214,1008924528326459425),(1215,972895731106177177),(1216,1053960524197716082),(1217,14497276102),(1218,1085494518957662409),(1219,8375371313497647243314),(1220,53332488618016),(1221,8855364996965891448886),(1222,124259243876466),(1223,32438948716573),(1224,129208119681138),(1225,134154512687218),(1226,972895730301067417),(1227,120960977617053),(1228,222108463186019),(1229,1085496717980950733),(1230,8523382168583667310797),(1231,4464630041924447461405),(1232,8634058124475138752542),(1233,1058448728514576498),(1234,127008761258150),(1235,508960090113040416),(1236,581898014790398278840720031775),(1237,120960977658043),(1238,968391028141899890),(1239,15033393248),(1240,130307833036989),(1241,1040432130981847154),(1242,124257364795506),(1243,1040455223813529757),(1244,100616455315570),(1245,554663029886739976924869247006),(1246,936862535235395729),(1247,1121523315238363340),(1248,121510733349021),(1249,508960090381475872),(1250,123709085573136),(1251,1080992568865407094),(1252,1085496717980852429),(1253,136903762043084),(1254,1121523315976560841),(1255,102816619479190),(1256,70730425570698803507068954),(1257,8634062633025789968498),(1258,2474738727174348258625564809887775),(1259,134154512719986),(1260,8302025743848803926161),(1261,103916332548273),(1262,7919722543),(1263,134152365236338),(1264,69823436008529866393845783),(1265,1080990368231538806),(1266,123709756252274),(1267,1044962122311327951),(1268,8670960626971792859293),(1269,1058466322378367130),(1270,8855495628299160641650),(1271,118761685950623),(1272,1058470170803519662),(1273,127008090284239),(1274,1080993118353580239),(1275,95665699864689),(1276,986399382491603098),(1277,1040445877025063113),(1278,118211191832729),(1279,1040449725517127863),(1280,1080966172600033338),(1281,70730425570698809278464087),(1282,8855450585155188441199),(1283,1058460275534569670),(1284,614085967227338109502823784470),(1285,8633859946850014077069),(1286,1040432130981879922),(1287,1117015867454570701),(1288,3357699267022003896351),(1289,1058472920454783090),(1290,1837521980254511180),(1291,594276206294564710765768589423),(1292,534854177566702585440382386321),(1293,127008023109787),(1294,557138307605500927637458174096),(1295,68010047315124624955744400),(1296,118761685926041),(1297,67078129066063),(1298,1040449725315334258),(1299,549502932321009693),(1300,8855364999719905280111),(1301,1080983222010191984),(1302,824246703410585742),(1303,842269349196808334),(1304,101167351988383),(1305,932333094467453073),(1306,67077927690343),(1307,67077927739495),(1308,1121496924475957398),(1309,74962256307204768383582238),(1310,1841998088198283274),(1311,132501755527201),(1312,87971601817753),(1313,10671595673),(1314,837769593967050778),(1315,1058469622188728479),(1316,64684246675877797279555610),(1317,72544183072846247602348055),(1318,1040434330542137494),(1319,1058448728716075162),(1320,128650780237934),(1321,436896997979717657),(1322,102266796204086),(1323,1842004685268148230),(1324,1824007878944710662),(1325,123709890822301),(1326,1058459725644292241),(1327,102816485294234),(1328,128655343665262),(1329,8670924592127594266822),(1330,100063746351214),(1331,1058449279075868826),(1332,12483215470),(1333,1040455770481967273),(1334,67078129066091),(1335,1035927981263011886),(1336,124807925784691),(1337,72543592795042589885022240),(1338,57128423418805974448898184),(1339,1085463728604979342),(1340,1044962122311000233),(1341,1013412731167154318),(1342,990912328974418034),(1343,1053962173465280654),(1344,8670987648019868508330),(1345,8670987648019868377263),(1346,62871485144761566481203340),(1347,118209849516213),(1348,1785979),(1349,67078128787503),(1350,1040428282691272873),(1351,927803652155596832),(1352,131955220553809),(1353,119859250643054),(1354,986407629500252314),(1355,85214298890254),(1356,409845160357371926),(1357,103915862761628),(1358,698111270704111638),(1360,986402131404865678),(1361,8486430102296889712670),(1364,74961665934849711506137249),(1366,1040432681274695830),(1367,100615985512590),(1368,131949583581291),(1370,100616052662414),(1373,1040455773166624934),(1376,16644882551),(1377,8523413693780991590574),(1379,1080983771161567264),(1380,2914833287466285522969),(1382,8855495625550381531290),(1383,8523382168583801094294),(1384,1049458018310078580),(1386,614085967264501865862002835606),(1388,120410684514446),(1390,9150666051479267631279),(1391,12349530278),(1394,1053962723153674399),(1396,129207784546474),(1397,711647911263723535),(1398,824246703410593945),(1399,65892065416077300864385055),(1400,119853277708320),(1401,123155906691105),(1402,7932928700348474990728),(1403,981902378725728346),(1404,113260301246479),(1405,986391134678106271),(1406,7933018773990558343304),(1407,508960089508675613),(1408,1974368),(1409,1080992568060379195),(1411,96768433111086),(1412,990912328102273181),(1413,1117016964818419826),(1414,702628070041591868),(1415,64987511270063823201181838),(1416,123159933050976),(1417,102815008759950),(1420,1008919575893082144),(1422,101167352160422),(1423,127008761110697),(1424,100616455323807),(1425,981870488794849340),(1426,119303521919008),(1428,1008893738108059706),(1429,1013397337601654926),(1431,118208238706845),(1433,8671010169866900078799),(1435,1053962723422486682),(1436,121504155983932),(1437,118208171557006),(1438,7933045805483725889684),(1439,1058470170803527855),(1440,123709286916241),(1441,4353868498392762753046),(1442,119857371635742),(1443,134154512908402),(1444,132503232192687),(1445,1085496717980590253),(1446,981897974974750798),(1448,72845455256526777952116878),(1450,131957033476281),(1451,1117019165250486383),(1452,1085496716705767622),(1453,1121523315976298665),(1455,132501755133982),(1456,119861063303371),(1457,8892398125847945208020),(1458,1058466322915647630),(1460,102265185591326),(1462,1117015867252736089),(1465,53332421509152),(1466,436899747497443360),(1468,1058466322848104590),(1470,842274846889312426),(1471,544998783004925981),(1472,1080993118353195178),(1475,100616052662429),(1477,932346290217803935),(1478,6899906535768945041562),(1483,1040432681274720431),(1484,103366643867802),(1485,100615985537177),(1486,549472143847800858),(1487,128658296397871),(1488,481917598943272974),(1489,3948017612972643278879),(1491,16108011631),(1492,1040449725517127703),(1494,79171347030041),(1495,72846340961464289745772680),(1499,8855274878243026100282),(1501,896281202939060306),(1503,1080992564033536030),(1504,119311038160928),(1505,4482848325663525781442146834940040),(1506,123705662242846),(1507,131951059410991),(1508,128656685785135),(1510,896260311613825055),(1512,14497276083),(1514,644064778452729887),(1515,8043618185727237677083),(1517,10738720783),(1518,127005942538415),(1519,1085494518957334697),(1520,12550840477),(1522,114363102445583),(1524,70730683775565250262589585),(1525,788217906391629969),(1531,123709756661965),(1532,126458200178759),(1533,1058460275534569614),(1534,222654258995215),(1539,977343248056573984),(1542,65289705903524282327285908),(1543,131956026073200),(1544,1117012562409168989),(1545,9150593986731289804832),(1546,842272098311438490),(1547,130304812982440),(1549,1058466323519627468),(1550,65288746528713412862705809),(1553,113810192195729),(1556,131957100494959),(1557,1117019162029252638),(1558,74962256293718162583183510),(1560,842269349196734606),(1562,824254950418817166),(1563,819702963084976154),(1564,819741999438757914),(1567,131955220668463),(1568,113259361722383),(1570,981863890114289680),(1571,833266547921584281),(1572,8043492032711204724768),(1574,3357573159633824243729),(1575,544988887400054809),(1578,544988887333396512),(1581,66498483964537087903039633),(1583,103916399558813),(1585,7674566190327541407759),(1586,126455515504777),(1587,1053962166686457949),(1589,119303521927200),(1590,981847946591658006),(1592,12483256435),(1593,1523835),(1594,98967926169768),(1595,819742001586921502),(1596,126456051982451),(1597,36573806509518714615291935),(1598,1053962723153895575),(1599,1117012566570098778),(1600,15704998011),(1601,128653464657950),(1603,1116994974384054330),(1604,126458467934310),(1606,1117024661198004336),(1607,981886985562972214),(1608,4169428079254035619857),(1609,981886975495888910),(1612,8670987648569691291822),(1617,508960090314367008),(1620,8486475169635688104086),(1623,1035946124346056878),(1625,118210050850999),(1627,6973418757844581605402),(1631,120408805474463),(1633,1035951073422860384),(1634,1117021362663121002),(1641,680086977596620831),(1645,102815008759953),(1646,116010759012502),(1647,16644964449),(1650,102814739865633),(1652,6789108968389319205000),(1655,118210050842790),(1657,1058448729051619482),(1660,824246153520562329),(1661,15705358447),(1662,15436013623),(1663,15436726383),(1664,15436529783),(1669,3357573164031870754841),(1672,15705161839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29da54fc54f12f1 0x25e2552c17b0076 0x1dc44bc4aa78e3e 0x2ace28189789557) (w 0x1c4255bc6a912f1 0x1c4610e88fd0902 0x25e247ec6f30ce5 0x21f433d4ab99852)) (q (w 0x4bc01b870490fb 0x4fe09f8617175a 0x1fea55ec9030ce1 0x4fe056845d027e) (w 0x1c1255fc0ad0ff5 0x4bc3da88b50072 0x117409f8abf015a 0x4fe22e80ad11ea))) (q (q (w 0x13ec27c8abd0c7d 0x4bc52047058cfa 0x122a55ec68f15e6 0x17fa1f8c48107e2) (w 0x2af622e813f157a 0x1e255fc2d10f69 0x2afc2ff4079871e 0x18fa1c7cabd027e)) (q (w 0x173c31f42d185a2 0x2afe1c7812f1206 0x3444c8858b1159 0x17fc33a8099024a) (w 0xcf41748b65027e 0x26f416086730072 0xe3c55e8abf06c2 0xe3e0b78978824b)))) (q (q (q (w 0x185a281c5031299 0x257c60d494d81ce 0x29c07e495f93e6 0x26f65d7863e81fb) (w 0x20621d8c3b11559 0xd3420e4819840e 0x2b165ee863e957f 0x2b2e33a80dd0cb9)) (q (w 0x1ab207dc0fb0c7d 0x7cc579467f8cfe 0x2b4e5b4897883e7 0x2d1a3cdc12f0f35) (w 0x167256bc2170a72 0x2b861378adb8a9a 0x89e1188227168d 0x25e2118c78f12f1))) (q (q (w 0x13ec3c34ae3987e 0x1bcc1e089f295cf 0x275e1c589d68783 0x17b2582ca8b0ce1) (w 0x33f44bc45ed988a 0x2c5e63c8a50962b 0x4f62f3813d0c2d 0x79c0f4819118e9)) (q (w 0x2c9e0068afc9637 0x71a596c4391382 0x2cf459681090452 0x1fec097807b0712) (w 0x18340738af30c1a 0x4c41f38a208453 0x10d44cb4b2d8712 0x8a41c48b2d132f))))) (q (q (q (q (w 0x141c07c42298f36 0x7ac0ea479b8c7e 0x740eac507065e 0x5e406182b502d2) (w 0x28c4239890f02d6 0x1e6c32485611642 0x22e431f865d025e 0xfb433880250142)) (q (w 0x25fc1f586e507c2 0x22d434780750072 0xcc4176867a803b 0x1cb44c883cb056a) (w 0xe43388507003a 0x1a3c45c863f004a 0x19d403a88b50142 0x284097812b0452))) (q (q (w 0x2840978127116a 0x1bdc19e401d916a 0x4bc597801c8143 0x17c0c98010803b) (w 0x4f42ff401180b6 0xe94097859300b7 0x4bc2c940c3803a 0x4bc05388588257)) (q (w 0x19743cf8b0283d7 0x55c03a80730e5a 0x3dc2d1884310a6 0x7ac05387330c7e) (w 0x1db40f1412b8256 0x1a020abc12f165e 0x78e32e861716fe 0x7ac09583e502ad)))) (q (q (q (w 0x2d02095c12f1846 0x4ac1b1884313de 0x76061801d0452 0x210c3de40c386ce) (w 0x71a095c3631682 0x2d1c041806d0a76 0x210c1be83c700de 0x8a409780f71682)) (q (w 0x2992041c0c306c6 0x20c33e87730256 0x55414f408386d6 0xf9c097809d1182) (w 0x20c061c1370266 0x25cc33d4083803a 0x5560f0863e8257 0xacc18a8873020d))) (q (q (w 0x4bc460815300aa 0x2ca02ac07b013a 0x4aa0abca450f26 0xad416281571322) (w 0x2b2c33886750686 0x41c1f5862b0452 0xc64367810f0516 0x1fec03d812f0dca)) (q (w 0xf2c00e80830c1a 0x1b3c18c810700ea 0x27403d80550dca 0x2bcc30687fb025e) (w 0x25f202ac01d0106 0x1560418055003a 0x2422041cc2b12f1 0x28c4d6412b89ee)))))) (q (q (q (q (q (w 0x55e2a885490c92 0x55c33a812b0cf9 0x4ae3fd89f30cf2 0x25e20f0c537168d) (w 0x55c09586b109ee 0x1bdc37289f30cf2 0x1fec579835506c2 0x4ae02a801d0452)) (q (w 0x154095835f0185 0x1e144254055803a 0x4ae23f8a5b0187 0x4dc579813307ce) (w 0x296c35b4157825e 0x154097847f0186 0x227431f41eb803a 0xc6652e89fc853f))) (q (q (w 0x19ea197c03b0c7d 0x141427e863f0632 0x19e402a81570756 0x8ec3ff4319803a) (w 0x324324825302e2 0x4bc04e807b1952 0xab4593423b8c7e 0x4bc0f5860d0632)) (q (w 0x7ae00e805502ae 0x94e33d86df1301 0x120436984bf1455 0xad412982f913e2) (w 0xfac1f082b3121e 0x7ac1f386790d02 0x6742408ae884a7 0x9415a82a50936)))) (q (q (q (w 0x150c28286db140e 0x318c3f5431982e2 0x5c418c867b03a2 0x18fc28282530c92) (w 0x6c33c865d025e 0x55c1f583e10566 0xf9c340860d00aa 0x16920e8c01d03d6)) (q (w 0x74401d805f03f6 0xf84159801b025e 0x183402a815707d6 0x74600e81eb07ce) (w 0x146c20d85810fdd 0xe2c03a8483020e 0xe44503867b00f6 0x150c00d81d106de))) (q (q (w 0x19d433c86810566 0xf841f5860d0cba 0x8a409781eb07ce 0x74600e805502ae) (w 0x8040b28163052d 0x6c20f897b0076 0x4aa0f5c2ad087a 0x4c42d181eb1086)) (q (w 0x4bc0ab81d10ff6 0x239a095c055003a 0x1f6433b41578b2e 0x80604e872c83a3) (w 0x19e434085431565 0x316a095c12b0ce2 0x1efc1e382b300ea 0x8ea129c09d00f6))))) (q (q (q (q (w 0xb14129830f0dba 0x1efc1e481530566 0x19e41f6809d00f6 0x1fec3068af30cba) (w 0x74097812b0b42 0x22ac26d867a8257 0x1143b186490a9a 0x5a44ed81bb00be)) (q (w 0x1d403b8105045a 0x23041e380c90016 0x2740958055025e 0x19c4114867500f6) (w 0x1c4c28a405f803a 0x16940fd8541079a 0x19620ddc6810a66 0x1a040dd863f0a0e))) (q (q (w 0x19c407b805f07da 0x6c18d830f113e 0x1541148a5b0566 0x54a02fc12b0f7e) (w 0xe4c1bb40f787d6 0x137c2038409098e 0xc1427f82ed063e 0x34424989910cf6)) (q (w 0x7420ddc6710cea 0xcac41741d189be 0x1d6211dc5071216 0xba411d863f0ec6) (w 0xad40dd81d1063e 0x19d434083cb0ce2 0x1cc50d828b0cba 0xf9c1f680d100ea)))) (q (q (q (w 0x6c1298107021e 0xeb407b82b300be 0x15400e8229025e 0x1ec09587bf013a) (w 0x2bcc1f38a1c80bf 0x27400e812f00be 0x1ada02fc01d0d6e 0x74097847f136e)) (q (w 0x25e207bc12b00aa 0x7ec31f410f8f1a 0x74627c867c8377 0xc1418f81c909dd) (w 0x25ec0e886590306 0x6c2d181eb0ce2 0x3dc42186810e7e 0x1fec09881370b42))) (q (q (w 0x7402a812b00be 0x76639812f0452 0x15604282930209 0x4bc00c82950cd9) (w 0x2bcc30687fb003a 0x2bd40c88bc28033 0x15408381690016 0x4bc072809d00f6)) (q (w 0x2bcc30687fb003a 0x84c03f40558032 0x54c00582b302d2 0x2bf4072809d00f6) (w 0x6402a801b0dca 0x4bc3fd860d15e6 0x3452d400b803a 0x1ac23f80c700fa))))))) (q (q (q (q (q (q (w 0xf1c5a0807500ee 0x74097809d0f7e 0x4ca00cc00b07ce 0x4bc1f38019143e) (w 0x2ce423f40198016 0xf1c1c5837f1682 0x11c40ed804480ab 0x40c06182d9150a)) (q (w 0xf0c144847f14b6 0xa14145805500e2 0x1a0400e80e517a2 0x4dc005812f0b42) (w 0x25e202fc0190262 0xfd4338852503a2 0x1742a3805f06be 0x15405480710c92))) (q (q (w 0x3945e882850516 0x168434085a3003a 0x640988137025e 0x22c402240558016) (w 0x1b9c1078679149e 0x1a40328b470a66 0x6c3e8801100d6 0xf8c42184771102)) (q (w 0x2f8433e8055079a 0x16842d1868101ca 0x4bc00c8131026e 0x743cb800b003a) (w 0x524597400b825e 0xf2442d83ca8023 0x76481863e8033 0x23ea022cbd50781)))) (q (q (q (w 0xd0c22f833f056a 0x176299870880ab 0xf1a02fc0d105dd 0x295a03ec389014e) (w 0x824528407f8066 0x31e04689348187 0x18fa07bc96b058d 0x69431f410583ea)) (q (w 0x526517863e8257 0x18fa0d2c69f12f1 0x24dc31f41c98b0e 0x7ae5a2897883a3) (w 0x199a107c54512f1 0x1754327422998e6 0xc315423b8c96 0x33412b40038cee))) (q (q (w 0xc9c23440cd8916 0x95e2b5863e84a7 0x6fe0df82950429 0x18fa14bc0250239) (w 0x275439242c593da 0x24441848468858f 0x46408e8013000a 0xed2002c8fb0772)) (q (w 0x16cc20e42ed8222 0x11a439282cb0012 0x15cc22640099222 0x234a165c67d0ce2) (w 0x184a048c23b0122 0x2cfc31f423b9292 0xc3e2d585b48613 0x2a5a18cc6e10d41))))) (q (q (q (q (w 0x25c478431b804a 0xc9e31b8932863f 0x15f44bc432b8cc6 0x88e11189788663) (w 0xd5635786df0d59 0xc1c50a80950001 0x1b0a004c0090242 0x2142183c6bd09fa)) (q (w 0x27dc33e41f583ea 0x19543e2864e86bf 0x2400a82a286c7 0x152c328864717ae) (w 0x48418c40158d52 0x19cc00a80970b96 0x4861218634802b 0x1992121cb1b1559))) (q (q (w 0x2e9c4bc43198656 0x1ad40dc86b08657 0x25c32441b98d5a 0xdae326897886cf) (w 0xdde2a988c70bc5 0x192c1bb83b308d1 0x79431f43778aa6 0xdf6333867283cb)) (q (w 0x90e0bd83b10485 0xc964c48325080d 0x3ee07d81cf0165 0x46c04580250485) (w 0x1aa408743918232 0xc740378b0a8727 0x87447143a58916 0x3745eb876902f6)))) (q (q (q (w 0x9453b43b1878a 0x5ec2ed85e50236 0xb0a1d9c665190e 0x2f7446a89a5074a) (w 0x2e8a1d2c48b02f6 0xa453b85f10bda 0x5ec1d2811b004a 0xc841d883b30f22)) (q (w 0xd464940298726 0xa654980290c7e 0x2c107c20f0ce5 0xe9654088ee8727) (w 0xa43a683930d01 0xc8a014c5a30cea 0x197406e86770842 0x311a191c0290b16))) (q (q (w 0x5ec4448bdd12a2 0x1024194811e8763 0x3741d88649012e 0x28fc3fd865d06ea) (w 0x444191800b0ce6 0x141c31f858b0642 0x19ca194c5a30052 0xec60458097063a)) (q (w 0x8ba191c5a30645 0x1f1c53c816900e2 0xabc17084b3001a 0x322117c48b1696) (w 0x2142bc83f700e2 0x221c25a81690b06 0x19ec2458b4b045e 0x13c005812f0ff6)))))) (q (q (q (q (q (w 0xca41918a3f0b46 0x18fc27f83210222 0xa633a80290a0e 0x2c944f940858ce2) (w 0x25e42a0869f0d6a 0x2cca117c0850d52 0x168c11742e186ba 0xc8e0458934845f)) (q (w 0x27cc17083cd1109 0x168c19386648653 0xc62194c329064f 0x4340bd85a31576) (w 0x19c419484910cd2 0x27fa194c029045e 0x374354883106de 0x315458042e185c2))) (q (q (w 0x1e8a170c2e10ce6 0x4340bd87470a26 0x1a0417084910cf6 0xa411786710652) (w 0x206405785fe85c3 0x16444f982c10c92 0xca61fd8672815f 0x12444f384ab0aad)) (q (w 0xca44f980af079a 0x19c4170865d0d02 0x2be014822f0b22 0xc0a117ca110ce5) (w 0x12cc37142e18a8a 0x8743fc82b3057a 0x212181c48b1392 0x2c02057c0af12aa)))) (q (q (q (w 0x197405786730b12 0x2c942d18664815f 0xdbc5d4893486bb 0xece06e86771062) (w 0xecc1f38d0b0bfd 0x1d344f9835d0c92 0xca2042c0af010a 0x2160428327015e)) (q (w 0xcfc0b580250fd5 0x20a44f340af8952 0x21433a432793e6 0x19cc3bd8676810b) (w 0x1aa456585a30016 0x105a194c0850cea 0x6cc012833d05d2 0x1974181867b0a02))) (q (q (w 0x2a9431f83291596 0x28fc1b086750472 0xa404286710222 0x7ec5a882e48367) (w 0x1c62194c3610076 0x19dc1e9889917ca 0x168c32e868101ba 0xd840d98649012e)) (q (w 0x19cc51f86750ce2 0x44401480850016 0x197c511866a8053 0x1bcc0048672810b) (w 0x18fc0458025005a 0x6ce05486f28013 0xa8c49383910011 0x2606e83210926))))) (q (q (q (q (w 0xf4c1aec9f30ce5 0xb042534391879a 0x166433943b393e6 0xa8c01286f5067a) (w 0x13ec09143c381ba 0x1aa45118670878b 0x124c022801487c3 0x133c1e040158642)) (q (w 0x206400a85fe808b 0x1aa433b80090c92 0x561f0865d0cea 0xa8c1e180271389) (w 0x19ca013c65d00a6 0x249c01280970dea 0x5401386490546 0x197433a86a907c2))) (q (q (w 0x19cc0d78122802b 0x19f433a80150016 0x9e340878d0052 0x19cc013851f0c91) (w 0x1e3433e80150016 0xa433a865d0d02 0x9e121863e802b 0x23f2121c48b15b9)) (q (w 0x249c012808b012e 0x2b2c07d43c38546 0x1d3433884f90fea 0x19da1f0c0290cfa) (w 0x9437a86f30646 0x2afc1d743238546 0x19ea1d7c6770dda 0x121c1d781830992)))) (q (q (q (w 0xb45fe85a70ba6 0xc8c33982a30062 0x19d400a84930166 0xa433e865d1596) (w 0xf0c324432387c2 0x19d432e83e10646 0xebe10e82508647 0x2c33985451445)) (q (w 0xa433e874d0ce2 0x28621e1c3230d02 0x139c260809b00f6 0x122c02782430fc2) (w 0x90e0c18af30ff6 0x2264012870f0ddd 0x90c32480970e32 0x122c579867707a6))) (q (q (w 0x2b2c00a81110306 0x2c33986810052 0x17fa00ac3c30646 0x13d41c941c5838a) (w 0x1a0433e80150cf6 0x5601483230e9a 0x288a014c57b1515 0x197c638866f0a82)) (q (w 0x2b7431f42438cd6 0x106c4e087648647 0x270441943c39066 0xfac18d835687c3) (w 0x257c4f982c10366 0xf8e13986728637 0x1e3433880290cb9 0x27044c3898487cb)))))))) (q (q (q (q (q (q (q (w 0x31c4299898f0c2e 0x20d432e8649040e 0xfd63c68681002a 0x19cc1e980970009) (w 0x14c32483f5000b 0x1e3433b868107ca 0xfd6014867087cb 0x1b941fbc09d0f01)) (q (w 0x14c3248003000a 0x1e341f282fb07ea 0x1a0432e80150222 0x15d458240058cee) (w 0x2cc1b3825287cb 0x19cc2a283d307ca 0x197400a8005074e 0x1633886770d02))) (q (q (w 0x94e0298bcd1329 0x17fc12980f90c91 0x1bb41e683db0ce6 0x1a0432e8c71134e) (w 0x19f427c86771522 0x19ca129c671000a 0x2a4400a88950dda 0x1612980050cee)) (q (w 0x94e17e83590785 0x19cc1e988551065 0x1433b86810636 0x344022431b802a) (w 0x27cc16083eb06ae 0x25c54e88e8808b 0xc022867307a6 0x1a04088831b0c92)))) (q (q (q (w 0x5400282fd0cee 0xb5c4c88aa0808b 0x5400282fd008a 0x1165118656800b) (w 0xc6e435874f13f5 0x14aa1d3c2fd106a 0x19743c680050b46 0xe9c00a88b30ce2)) (q (w 0xcea002c015000a 0x20d219dc2bd06b6 0xbf41adc33b1382 0x151401480528787) (w 0xf962a287868053 0x1ed40fd884f0a29 0x14cc259836907ca 0x106c4e0844d0cfa))) (q (q (w 0x19dc0888af30a8a 0xf96338800b0ce6 0x1a0433880290ce5 0xa6002800b0cba) (w 0x424038800d14e9 0x1ec20989eb038e 0x2bcc3fd812f01ce 0x44435b8c7107ca)) (q (w 0x54002865d0d02 0x2bcc35b80150786 0x1b8a084c111000a 0x1ff44308b631776) (w 0x10e43e3836f0816 0x19cc1e98545086e 0x5442086810016 0x1433b81110d6e))))) (q (q (q (q (w 0xa43fa41098212 0x168c33e867109f2 0x10d4419810918e2 0x1408481110d6e) (w 0x42421a8841002a 0x5408880050d6e 0x1c1878172800b 0x3645d087eb030a)) (q (w 0x14c07d8af908b6 0x19c424981110472 0x25ac688810e800f 0x1e0c3394029800a) (w 0x5ce2da81728213 0x4220e3c91f0349 0x19ec02988af0a02 0x1b941a1899c8213))) (q (q (w 0xc9c1e6883908d2 0x22645f2430f93e6 0x1bb41e989530686 0x124400a830f0ce6) (w 0x19dc3408029000a 0xa408486490f1a 0x32da084c005002a 0xaf41dd86cb0226)) (q (w 0x14c28080af056a 0x19cc097896b0922 0x10a431f40af8016 0xd8403d80af0652) (w 0x1fec3068af307a6 0x424097800b0ce6 0x197400a80290222 0x19dc002867b0d02)))) (q (q (q (w 0x19ec3c68ab10f1a 0x29f2014c00512d6 0x244408c841b01a2 0xe1c1e688b10116) (w 0x270442040af93e6 0x270466988768213 0x19ca089c3871082 0x17c08c430f9196)) (q (w 0xc9e2a3864880bf 0x25c1ddc3d300bd 0xa408987148787 0x2be4338865d002a) (w 0x1a0410780b30222 0x1433d85011902 0xb8433941138166 0x320434081130016))) (q (q (w 0x1433d865d0166 0x39c30682728227 0xba441a84190836 0xe344988481099a) (w 0x68408988af0ce6 0x5401480b30a02 0x3204340865d0222 0x44e33b80050cf6)) (q (w 0x1fe08e807f0231 0x603f80930001 0x44c3c88c811239 0x113433e407f800a) (w 0x2bc1e186728127 0x44c324879100fe 0x5401486810cee 0x1e440028a608053)))))) (q (q (q (q (q (w 0xca433e40af8226 0x2bcc057810d09ea 0x1fc014812f0c1a 0x14088867b0226) (w 0x1fe2d18c288053 0x197433d8d11000d 0x168c0144007800a 0x10cc42b86c8815f)) (q (w 0x1ce412641138862 0x2a410e89d70682 0x44e089841114fa 0x74c2d5818502e5) (w 0x116c06c80950fd6 0x2be4089867301f6 0x19ec05986710342 0x444003807f0cba))) (q (q (w 0xa400280150926 0x2c7c24c40078472 0x197433d87eb02d6 0x30a456e863f15f2) (w 0x1408884910b46 0x2794027407f8052 0xa400a807f0222 0x1a7c1c74007800e)) (q (w 0x19f42a2888a8053 0x2bc32e86810cf6 0x1c4578673000a 0x13d43fa4007802a) (w 0x19ec64080af0cfa 0x19f2003c007000a 0x25ac55c40159116 0x197400a867a80ff)))) (q (q (q (w 0x2be4898a50802b 0x2de206cc9130445 0x1c84528411381a2 0x61639080ae82e7) (w 0x167206ccc7101b1 0x88e00381d39226 0x93633d8a350cf1 0x2194170c73d0c91)) (q (w 0x185c01289f902da 0x2b2c0698b7905fa 0x33fc5d3865d01a2 0xd06003822319f6) (w 0x244418582cf09c9 0xa341b988db1312 0x19241038275080a 0x31c432e84210202))) (q (q (w 0x19e427b84fd0a66 0x40413c864884eb 0x19d417e84dd033a 0x1974247834104ea) (w 0x33ec67f868118e2 0x2e9c58080070446 0x1ab2111c223000e 0x45c1bc42758b46)) (q (w 0x25c18741178a06 0x1e8415942798116 0x1ca44bc428d8dee 0x84610885c48617) (w 0xc3e3d88c3502d1 0x46404582b70e21 0xdce5fd82b28683 0xdca1bcc22702d1))))) (q (q (q (q (w 0xdce4d682bb100a 0x2de21e1c1011985 0x172c4a980d1004a 0xfae67f897887cb) (w 0xc9633883250545 0x23400c83730bfd 0x444058844f0116 0xc940808649045e)) (q (w 0x2b2c33a865d0842 0x1c3408b010e9a 0x2b043a6832b0446 0xbe446b422f800e) (w 0x25e2192c8c9067a 0x1d34117837399f6 0xeaa117c0071582 0xeae32e8575000e))) (q (q (w 0xbf41cf89d70b51 0x20ca1cfc2d716f2 0xe7c40286f706da 0xdb616b82fd16ca) (w 0x88c1b68cff0755 0x45a1b6c22f000e 0x217420a867305d2 0x3440698617086a)) (q (w 0x2462069c3ff0cba 0xd9a08bc38710ee 0x22c08b86730682 0x88c33880d30232) (w 0x8bc00386791582 0xe7c3ab40d386da 0x45e16b832116ca 0xdb408b8cff01a5)))) (q (q (q (w 0x34e1178223000e 0x2b040698cfb14c1 0x15d433740d3800e 0x1840c08676822f) (w 0xec0fd8a770b46 0x141451f83610c7e 0x19e41d58ba719fe 0x1c069812f0d02)) (q (w 0x2edc32f40078222 0x18612d8a868077 0x2dca069c0a90e59 0x31e44bc403b8076) (w 0x198a0c0cc730223 0x159c31f403b8076 0x88e1a2811c83f7 0x14dc3648a9d0e81))) (q (q (w 0xe1c412808b1326 0x4743f38468845f 0x181415185fc8683 0x27cc37983ed004a) (w 0x22c04b808d0ce6 0x27cc1ef83ee868b 0x1a1c27c86b086cf 0xe7e500865e86db)) (q (w 0xeae038806f08c9 0x1e1a1efc5bf0909 0xfd633983ef8aa6 0x1ac60643fb8016) (w 0xcec413886d0276 0x270407382bd05b6 0x4ee35982fd025e 0x16ea086c10d0cf5))))))) (q (q (q (q (q (q (w 0xc4120823f0442 0x16b2009c01302e2 0x15fc10581b503da 0x174208ac115054a) (w 0x5e017811b002e 0x4e08c80130239 0x267417b83150de1 0x7b665186a2805f)) (q (w 0x1782105c78f1555 0x2dcc327423f8892 0xf344f986d685b7 0xd9e1f483668677) (w 0xcc21f4c8690c7d 0x31cc58a43318ee2 0xcee19d8b6c8813 0x18fa205c2910a69))) (q (q (w 0x73c0be417582ea 0x69e0d3863e82fb 0x10a0d5c1ab0c7d 0x79c31f4043839e) (w 0x7e60fc863e83cf 0x18fa0d6c1cf0359 0x5ec31f41e983d2 0x10460e7864082f7)) (q (w 0x18fa01bc0370c7d 0x76c31f41df83be 0x5de0bb863e83b7 0x18fa0fbc1f70c7d) (w 0x73c32141d983b2 0x105e26c863e882b 0x18fa19bc3370c7d 0x207c31f441d903a)))) (q (q (q (w 0x10a60e7893a883f 0x18fa219c7a50c7d 0x297431f443d8f12 0x117e0e78ac2889b) (w 0x18fa232ca8d0c7d 0x2a0c31f44718e16 0x11de5a5863e88e7 0x18fa23fc6ff0c7d)) (q (w 0x2e2c31f44838f16 0x108e211863e890b 0x18fa243c7330c7d 0x1de431f44999186) (w 0x129e5be863e8937 0x18fa255cbdf0c7d 0x73c46244bf920a 0x131e618863e8983))) (q (q (w 0x3262266c1cf195d 0x217c31f44d9839e 0x1396679863e89bb 0x3192277c1cf11b1) (w 0x85431f44f5839e 0x13f65ad863e842b 0x182a281c1cf1199 0x73c5054513839e)) (q (w 0xd261a4863e8a3f 0x18fa292c9710c7d 0x256431f452b97d6 0x150e533863e8a77) (w 0x18fa24ac4950c7d 0x17a431f45478e96 0x159e0e785d68aaf 0x18fa0e1c1c30c7d))))) (q (q (q (q (w 0x2e5c31f456b9022 0x836106863e8af3 0x18fa2bec8b90c7d 0x21bc31f40b5816a) (w 0x161e5a4863e8b03 0x18fa2c4ca6b0c7d 0x26cc31f458b9346 0x10ae215863e8b27)) (q (w 0x18fa2d3c1cf0fc1 0x293431f40f381e6 0x16b63d3863e8b57 0x9aa297c52f0c7d) (w 0x142c31f426b839e 0x7d60fa863e8a17 0x18fa172c2e50c7d 0x7c31f40bb8176))) (q (q (w 0xf601e863e803f 0x18fa1dfc3bf0c7d 0x13a431f45b39122 0x16d645d863e89d3) (w 0x18fa0c7c18f0c7d 0x157431f41bf837e 0x11e60e784788abb 0x18fa278c4f10c7d)) (q (w 0x283431f45bb8c2a 0x17160e78a048b7f 0xd7a2e8ca290c7d 0x2c6c31f435f839e) (w 0x7ce0f9863e8bab 0x211a2ebc1cf1951 0x73c08645db839e 0x73e187863e821b)))) (q (q (q (w 0x18fa12fc25f0c7d 0x2fa431f430f8652 0x178600586728653 0x125e2d785b1092d) (w 0x17840978bdb08ad 0x16c627d86668b5f 0x178e35a861f0d41 0xd761e683d506b9)) (q (w 0x18aa2f2c1230c9d 0x51c00e45e9800e 0xf5e1eb858c8bdb 0x51c2ff88390fb9) (w 0x8e429987f10c2e 0xfa426987cc8b1b 0x29c241814314de 0x10842c683e3105a))) (q (q (w 0x141400e85810cea 0x17a467e82390812 0x197433b86790b4a 0x33f432e857507d6) (w 0xf8e1c388448287 0x17041a3857d0bcd 0x19c44b685af0116 0x17840978239003a)) (q (w 0x15d430e43478cf2 0x33f432e8679068e 0x50c2f083d30bd2 0xb44520868e8287) (w 0x37c2954347825e 0x19da2bac8b507d7 0x143426a41438286 0x14364168b6505fa)))))) (q (q (q (q (q (w 0x7120a1c1430d01 0x168c5d341c597f2 0x50e6398143162a 0x35e35580d70c49) (w 0x33f42c6cc730655 0x18d427b86388b5f 0x3e663980f889ef 0x46401281130ce9)) (q (w 0xbaa089c11d124e 0x18ac41080970066 0xce2f086770cfa 0x163a175caef0ced) (w 0x163e47586170bda 0x16ba2f8c61d0cf1 0x18aa0a1c1430b3e 0x20b437e45818b02))) (q (q (w 0xefc31545fd8c56 0x170402a8a52877f 0x2dd441d85ed0bfe 0x1a0433b867507a6) (w 0x19cc315882d0472 0xefc0a180050bfa 0x82a02ac143000a 0x82e2bd8143000a)) (q (w 0x22a41ed880b0c2d 0x2a443388675134e 0x3f434086770cfa 0x50c02a865d0416) (w 0x19f42ec86708417 0x15433986810cee 0x1e3c19840558416 0x2ec0a183b3000a)))) (q (q (q (w 0x18aa105c0550286 0x31b2198c143000a 0x17fc2e083a707b2 0x1c1427c814f0ce2) (w 0x19cc340867d07ea 0x52c3a4414f8472 0xcc40a7865c877f 0x15610580550286)) (q (w 0x90a09dc13b1065 0x1540978331003a 0x53c1fd8054829f 0x15409783310e0a) (w 0x2ec02e867280ab 0x174521883880bb 0x185a02ec6810472 0x1a0433b805d085e))) (q (q (w 0x176198865d0286 0x4bc1a383eb11e9 0x1a3c16888b48177 0xcc402e80bb029f) (w 0x1742d1805480bb 0x1e3c573867c80ab 0x1e1a02ec65d00aa 0x82e32e80bb8f1e)) (q (w 0x27e2121c46115e1 0x185c17e80e306b2 0x19cc62a842f0cea 0x82c3d983910486) (w 0x197402e80550cee 0x50c002862b0d02 0x19da02ac05d0b46 0x2ec105c62b024a))))) (q (q (q (q (w 0x50c00280550cba 0x16e202ac05d0b46 0x77c1d2405d856a 0x160c4068071025a) (w 0x26440d181690b66 0x122c23b84ab1426 0x16940d181828177 0x19ca05dc48b0176)) (q (w 0x143158a1310c6 0x1a040a180551166 0xcc645981828487 0x90e02a81430486) (w 0x25e21a3c18b02d1 0x143c78c730416 0x15419881430486 0xf3420640058286))) (q (q (w 0x82e4b3866a80ab 0xaca121c3f10ce9 0x1dd456d43a5911e 0x50c00289bf07b3) (w 0xbf40d684da87d7 0xfc60768482835b 0xfd64d4898f1299 0x18321fdc2070c56)) (q (w 0x19741fd840d8276 0x1dd40a186b307e2 0x6b461f43fb8ce6 0xfac0d6cadb07f6) (w 0xfae002859f09e6 0xbec41a889f0359 0xfda0d6c14307d6 0x6b41ec42fb87da)))) (q (q (q (w 0x142cf83eb11e6 0x198c21087b6835b 0x31241f5cc730cca 0x163c33a43f78ce6) (w 0xfac10383f70cee 0xfde0d682390ce6 0xfda1fdcc490ce5 0x3744dd43f785d2)) (q (w 0x7433a8375115a 0xba41f583f7025e 0x37633981ad18e6 0x37426a82430cb9) (w 0x50c00289bf0ce6 0x199206ec4f3035a 0x2b1c33b403b8076 0x1dd407c803a8487))) (q (q (w 0x37606e83d88077 0x19da07cca730cc9 0x50c4f987511782 0x3e417c83fb07d7) (w 0xfde0d680dd089a 0x17b4068876d1739 0x14f42b683f9016a 0x79c101817f0322)) (q (w 0x13540ce849d0942 0xcdc2268c73062e 0x20b4368836707d2 0x3e41fb82f90562) (w 0x37422681ad000a 0x17b434740b58286 0x113405a8af311ea 0x1dd423740b581ba))))))))) (q (q (q (q (q (q (q (q (w 0x2d401d80dd8bc2 0xd1408940b5835a 0x140a182390c56 0x44e2e78ada81f3) (w 0x2d6002859f016a 0x19742c0820707e9 0xbf427589bf0ce6 0x2d40d380050286)) (q (w 0x26fc17c83ea8323 0x31220d6c0050286 0x81c0d686730b1e 0x8e432e86770cea) (w 0x13ec1f741918322 0x44c0c841ad8cfa 0xbd20c8c0050b3e 0xb362e485c3059a))) (q (q (w 0xf7a000c0170001 0xdbc339852107a2 0x18ac071841300fa 0x106c21682cd0002) (w 0x262430b83cd072a 0x2a443ba8aff134e 0x130c33b867d0ce2 0x81c1ff854d0926)) (q (w 0x31cc0c8854d010a 0x167c0c8803b0286 0x742064001800a 0x1784097865d035a) (w 0x50c002859f0002 0x5e002859f07b2 0x2bcc0f9832f03c9 0x494570403b834e)))) (q (q (q (w 0x12ec0aa403b8076 0x7cc319832f012e 0x19740d385e115e6 0x1974103803b003a) (w 0x4bc05a854d0286 0x167c089403b8002 0x201dc0050076 0x167c01d801701ba)) (q (w 0x600285a1000a 0xaca00bc38512ed 0x12fc00b893d082e 0x3e201dc48b139a) (w 0x50c000848b13ea 0x1d7c46f407d8cba 0x1dd42278675112a 0x19741d882390cee))) (q (q (w 0x50c000862b00fa 0x19cc2e7866680fb 0x14639803b1426 0x21603e80010286) (w 0xe7c1148a130ce5 0x50c000807d010a 0x3760858978816b 0x111c4888a430d05)) (q (w 0xe344a787410836 0x3e61b684f91322 0x69c17f83110f31 0x5c07c893d121a) (w 0x2d406e8a130cfa 0x142458c73097e 0x21403e80010286 0x284c61f837c816b))))) (q (q (q (q (w 0x31cc03e8085016a 0x142d081430002 0x5c2d382b280fb 0x122c4e6803b002f) (w 0x31cc04986768077 0xec33885e10aa6 0x40a1800500fa 0x49c04c88f48003)) (q (w 0x1684000403b8a56 0x6002859f000a 0x1633e8a6d0cf5 0x19f203ec0371045) (w 0x456d80858542 0x2d620a89788127 0x3763c780010009 0x27ca063c0c70bfd))) (q (q (w 0xe4457840f987da 0x19dc34085810227 0x464080dc824b 0x56000801481bb) (w 0x26fc07c802f05d5 0xfb406880c68287 0x31e221822f14fa 0x31c33a8acb0a39)) (q (w 0x50c3388a910efe 0x54085875f0c56 0x197404982390b5e 0x19dc000867b01ba) (w 0x2c3af8978802b 0x2146408239002a 0x168406e40158002 0x32041184015802a)))) (q (q (q (w 0xaf415940938002 0x10240008cfa818f 0x542cf809281bb 0x2af416885fe8127) (w 0x4343158677027e 0x40928d108217 0x434003809301ba 0x408580930002)) (q (w 0x542d180070126 0x18ca000c0150b3e 0x337c0dc40158202 0x24e000864902de) (w 0x9a06ec0010c91 0x17a441680dd014a 0x152433c40278126 0x29a2085c58d0127))) (q (q (w 0x2941f841258e42 0x50e13086f8827f 0x31cc05f88010655 0x9e06e80270216) (w 0x37205fc9811001 0x9e01381558166 0x64624881fb0949 0x29fa0d3c07d1569)) (q (w 0x96456241ad8c32 0x2bcc3fd832f039e 0x2bca0d3c12f034e 0x432481a70652) (w 0x1c6158120834f 0x3740b781218b42 0x5bc27641b9804e 0xd4450b41cf81ba)))))) (q (q (q (q (q (w 0x16642d441f3907a 0x1a9c03a81f30ce6 0x20b409f816f039e 0x29424180d1004e) (w 0x9c2d081b901ba 0x1c740c58378839f 0x168424289b900ea 0x2942418b2b039e)) (q (w 0x9c06e81b9105a 0x62e4168ab4804f 0x372013c155004d 0x2d7c003863d0202) (w 0x9c2cf8027000e 0x73e28680268373 0x8c0dd83610845 0x944491871d02be))) (q (q (w 0x121403987bf01be 0xaec15984830316 0x8e41680a50032 0xba42f1810101ad) (w 0x120c41685a901be 0x6e40e78319014a 0x1ce06e816f091e 0x1d41588b0f15a9)) (q (w 0x6401184850576 0x120c416802700e6 0x168c06e81b9014a 0x9c2cf88e5004e) (w 0x8e4c081ac8033 0xd22039c38503c1 0x1d44dc822702ea 0x20b40528483090a)))) (q (q (q (w 0x35c09f802281af 0x640dc882d004e 0x6606e80b301ba 0x62c31e85a30029) (w 0x643248027025e 0x69a00ac0070002 0x9c00a801d0b46 0x9c2cf8019025e)) (q (w 0x5bc20884ec802b 0x103a00cc01501ba 0x17a400ec0a5043a 0x6600c80dd002a) (w 0x8e01280390331 0xe3a013c7e30e3d 0x30ac00a86350a0a 0x35e00380010c4e))) (q (q (w 0x432985050615 0x452a4175802a 0x62e1c7817582ea 0x9d20ccc913004d) (w 0x62c28286bd0202 0x5d400c80150332 0x259c00a401981ae 0x5d61af801481af)) (q (w 0x641c8825315e1 0x209c2508cdc8317 0x2941ac80ed06ae 0x6400a84d905fa) (w 0x1b5404041998bd2 0x57c38e826d0042 0x49c50380c1073a 0x23fc03a880502f2))))) (q (q (q (q (w 0x22c41cd831319ba 0x6416089f30156 0x1692010c1990bd2 0x1442040c6770316) (w 0xdd45ba833b1736 0x20435586b51822 0x66401086730632 0x3742d285e90926)) (q (w 0xc0c00c40218032 0x862d280dd0042 0x54040c9dd0cf5 0x2d400a40c18042) (w 0x2aa44b040b582de 0xf2c47f837f00ea 0x27cc055891f130a 0x1244060869f0582))) (q (q (w 0x17a406e80190042 0xe34495894e8043 0x8406e85e90183 0x8408980188043) (w 0x185a010c6770d02 0x17a433a87f1097a 0x541d3820b0227 0x37400c802102de)) (q (w 0x60a0c5c0210b46 0x6400a818b0bb6 0x168c06e80b50042 0x19ca010c6810042) (w 0x642a0854512ae 0x8634080210bd2 0x8432488370bd1 0x27c51940b58002)))) (q (q (q (w 0x2e1c097868f116a 0x1db430d418b825e 0x2e1c05a81830226 0x19242f4818b025e) (w 0x44e00c80010042 0x44c35583c50d89 0x2d40c185e1002a 0x8400086490316)) (q (w 0x62c2d180190bd2 0x17a401080010c92 0x10540b783928033 0x43248019002a) (w 0x62c2d186810042 0x42f480210c92 0x19e42a4832a8033 0x542088a688043))) (q (q (w 0xc5416b833c816b 0x1cc41380e7088e 0xbf441a821d071a 0x21c414640738032) (w 0x31342f386db1396 0x2004058844f0116 0x18ac33b89790cea 0x1cc00c8c73002a)) (q (w 0x54208810b0cba 0x2433a407381ba 0x31cc32e862b0cee 0x13ec14d400981ba) (w 0xbf441a867d113e 0x42e0398c73002a 0x243ca8bd506cd 0x6432e862b0cea))))))) (q (q (q (q (q (q (w 0x5a004c10b00e6 0x2400bc48b139a 0x168400c801500e6 0x1b1c33c40098032) (w 0x1a5c37b8a6280e7 0x33a403d8087001a 0x1834005812f0136 0x363fd826115e6)) (q (w 0x42e00c80dd081a 0x44e33e81af08dd 0x2406e85e10216 0x37400a800d002e) (w 0x642d080090032 0x3663980d68013 0x35e0048c730499 0xd341a582251221))) (q (q (w 0x42e27084211312 0x2406b80bf0249 0x242b140bf81ba 0x9464940d7802a) (w 0x643ca8367115e 0x24c424084c8824b 0xd9c17686728333 0x66433a82a3004a)) (q (w 0x19f433d80d7024a 0x2406e80190cba 0x2fe31580bf002a 0x35e6398a370cf9) (w 0x33a408380490141 0x26c03d80e7010e 0x984579812f1382 0x44c06e40498ff6)))) (q (q (q (w 0x19f2043c0bf0bc2 0x2734043804908da 0x31cc24880d70cf2 0x37405e84150032) (w 0x54004867b0342 0x1fea004c0bf0cba 0x37400c80bf0286 0x18ac00c85a10012)) (q (w 0x602004c0190b3e 0x175a024c0150822 0x1a8c0558933079a 0x2d42a487c30d5a) (w 0x2400a84d90092 0x28d435f4049891e 0x124639800d0d72 0xe2c56b400d8126))) (q (q (w 0x3400e80dc8093 0x9aa006c009002a 0x31cc0ba401d82d6 0x337400e867c810f) (w 0xd9c18988b1004a 0x16442a586730156 0x240068015010e 0x5400b801901ba)) (q (w 0x9da006c00d0032 0x2abc06880df0eda 0x197433d887d0046 0x3406e8009002a) (w 0x642d080190b3e 0x19242d0818a801b 0x64004800d0002 0x31c402580208013))))) (q (q (q (q (w 0x34c339400d81ba 0x33fc32e88df0a9e 0x37402586790012 0xf24339400d801a) (w 0x88c04583cd056a 0x18ac26089a70f26 0x2a440048af90ce2 0x5e33e8677002b)) (q (w 0x1ca006c009001a 0x2461480198166 0x7400a867c803b 0x374004865d0cee) (w 0x2cc069400d801a 0x16342a786730012 0x3406e80b30cf2 0x340048016801b))) (q (q (w 0x19240d78018801b 0x56000865d0cfa 0x5200bc09f0af9 0x56639800915c6) (w 0x19d200cc009151d 0x3433c801901fa 0x1f6a00ac0150a92 0x17fc04f82430faa)) (q (w 0x2a444d3898907aa 0x3406e80090ce2 0x19dc33e80150ce6 0x90c07187da802b) (w 0x24548800d1312 0x2ac60388248033 0x3412180090ce2 0x5600a80dd0012)))) (q (q (q (w 0x17fa00ec0ab07c5 0x641ea87db19f2 0x3454884691312 0x37400a86730012) (w 0x561e6837a801b 0x6605580ed1195 0x1ba45e38c410be5 0x24338865d08f6)) (q (w 0x19f2010c0010c92 0x362006c677001a 0x244c004868d0f0e 0x1ce00685a10047) (w 0x21e63981210019 0x1cc049c0c101b9 0x2ae00685a1010e 0x192c64787290089))) (q (q (w 0x11605580090002 0x2ac004868d1525 0x21c0398045004e 0x32fa022c00d0b42) (w 0x10c45f407382a2 0x2cc02240878296 0x2457180ab81ba 0x8433d40b398e6)) (q (w 0x19cc00c86750306 0x3743c686810a8a 0x11405980ab0bd2 0x3600685a1001a) (w 0x19c42f3802b0cf5 0x2b4a00cc0090cba 0x1dc4003800b0ed6 0x1e00680070012)))))) (q (q (q (q (q (w 0x2a4a010c0a5090d 0x192400380230182 0x1c7c004868d0002 0x15d2011c00d0016) (w 0x167200bc12f002e 0x17842a58009187e 0x19ea022c00d0057 0x5ac02289910fd6)) (q (w 0x2bb451680251642 0x197400b8c3f116a 0x8c09786e90012 0x40068649000e) (w 0x1162a5859c802f 0x30fc03985e10306 0x1c01180170042 0x24000800d0c92))) (q (q (w 0x1cc37486d88043 0x43248007002e 0x38c54940178042 0x1a0427c8cf90a8a) (w 0x24338868f11ea 0x400686490bc2 0x2c82010c017000e 0x28b2039c12f02f6)) (q (w 0x1cc004812f0086 0x432480070046 0x1782055c017001a 0xac0394045808a) (w 0x432480070046 0x21c0c1402b801a 0x242ff813d0032 0x1cc055802b001a)))) (q (q (q (w 0x1c01180170042 0x19f4000800d0c92 0x13d42778058800f 0x5c01281d4802f) (w 0xadc097816b09ea 0x11200bc5e10cf2 0x19f4004867109f2 0x19243fd8143001a)) (q (w 0x16840038001001a 0x9845184019800e 0x8437488b48043 0x2e1c3474021825e) (w 0x4324812f0042 0x3400380190b42 0x17a2006c5a3000f 0x74a00cc0070b3e))) (q (q (w 0x860aa800919fe 0x8e33b87db03c5 0x640008b870c91 0x53c00c402b825e) (w 0x2423c402b8056 0x432480210032 0x1822000c00d0046 0x3630085dd0e5e)) (q (w 0x6003859f0001 0x8608b81010b6d 0x19da011c3c316ad 0x25e2022c6810df6) (w 0x8e00480dd0046 0x1c7a010c0dd0042 0x40048021003a 0x8a00ec01901ba))))) (q (q (q (q (w 0x6400e874d004e 0x1c2d180dd0002 0x640008092803b 0x19dc3ed82728043) (w 0x16fc00c40238d02 0x11e406e8001003a 0x6606e80190012 0x2bc401180150ce5)) (q (w 0x8406e80010cee 0x600385a30032 0x1a042a280091609 0xac010874d0bc2) (w 0x167c00385a30002 0x1e1378001800e 0x26000848f0855 0x5600082fd1011))) (q (q (w 0x417e8309091e 0x19240e8862a8033 0x162c000401d8002 0x400480f10043) (w 0xae3908b16804f 0x16600085950511 0x2039c2130001 0x6a400040878526)) (q (w 0x2ae0d580008127 0x2059c21f0001 0x3a400040b581e2 0x3060778000817f) (w 0x2069c27f0001 0x3ac00040d781c2 0x376072800081b3 0x206fc2830001)))) (q (q (q (w 0xa1400040e1850e 0x396144800081c7 0x2073c2810001 0x86400040e98256) (w 0x3b613d800081d7 0x2077c2950001 0x1df400040f184fa 0x45e43380008227)) (q (w 0x2090c8930001 0x10a40004125914e 0x4f621e80008257 0x20a1ca7b0001) (w 0x1c04000414f9036 0x5d63bb800082ab 0x20c0cacd0001 0x1c594418b90f2))) (q (q (w 0x68658980008333 0x20d3c87b0001 0x21fc00041a988e6 0x6be23f80008357) (w 0x20a4c1490001 0x1e5c00041b9939e 0x74e3f48000839f 0x20eac7170001)) (q (w 0x1c0c00041e1971a 0x7ce44d800083c7 0x20fdc7350001 0x228c00042078a5a) (w 0x84e45e80008417 0x210cc49b0001 0x129c000421f91a2 0x89e5f08000844b)))))))) (q (q (q (q (q (q (q (w 0x2114c8e10001 0x131c000422f9202 0x7360e680008473 0x2121c4cd0001) (w 0x1394000424d9966 0x96666d800084a7 0x2130cb990001 0x854000426b9272)) (q (w 0x9be60a8000842b 0x213ac5030001 0x2c2400042778a26 0x9f6677800084f7) (w 0x213fc7550001 0x150c00042818a76 0x6f60de80008507 0x2142c4950001))) (q (q (w 0x23b4000428798fa 0xa3662f80008513 0x2149c5570001 0x159c000429592c6) (w 0xa8622a80008537 0x2151c9ab0001 0x2594000403f807e 0xb362b580008577)) (q (w 0x2106c20d0001 0x86c00042d18f9e 0xbae2ad80008437 0x2176c50f0001) (w 0x93c00042f5931a 0xbe640b8000849f 0x217fc7c90001 0x3cc00043038856)))) (q (q (q (w 0xc264da800081e7 0x20ebc1d70001 0x145c00043118b56 0xc562d680008627) (w 0x218bca5f0001 0x3394000431995f6 0x7d60fa80008653 0x2044c0890001)) (q (w 0xf4000401f803e 0x15e02b8000807b 0x2195c9e90001 0x16d400042c5858a) (w 0x6fe0df8000866f 0x219ec5c70001 0x15740004345902a 0x95e12b80008693))) (q (q (w 0x20e8c1d10001 0x16ec0004197832e 0xd462e88000869b 0x21abc70d0001) (w 0x1c00940018cda 0x1e00381148027 0x52408ac41f02d1 0x9c0154149862e)) (q (w 0xde63f286c286db 0x18ea1bdc48d0315 0x123439084590c9a 0xfa1b6c36d004e) (w 0x24c21bec321030a 0x9c1b6848d030a 0xd3c16f88028723 0x7c433989211222))))) (q (q (q (q (w 0x7640ef8419127e 0x2c7447f835502b6 0x96c113856100c2 0x3a405a893102d2) (w 0x97c013867d091a 0x3920adc36d0722 0x3ac0ad81f1816a 0x2a7c2f0415b86da)) (q (w 0x1c84123815b0cf2 0x91c1854027804e 0x56e0558cfb0156 0x1b0a16fccfb0615) (w 0x3fc031430b8aee 0x3ca031c29d0206 0x6340318365086e 0x161c0b4814f160e))) (q (q (w 0xa0c18b804100ee 0x7d40f880b504ae 0x18e00c815b004e 0x13c2081c0b303e1) (w 0x10643a08525066a 0x1dc2c38169022a 0x7d402c831701ca 0x18c4b582de829f)) (q (w 0xb92031c15b0206 0x167c01341038376 0xb44126406380c6 0x404180415b84fa) (w 0x244c52881bb860e 0xcdc2cf8321007e 0x13b20f8c02700c6 0xcdc12382090b3e)))) (q (q (q (w 0x874109888283eb 0xcdc24681f50b3e 0x18c01381f103eb 0x18e10480ae804f) (w 0x2ada013c0b5004d 0x5ca057c7210e52 0xc0c4e341738e52 0x6c20f8c6a9091e)) (q (w 0x262c16d42138e42 0x1a443f686c284fb 0x2ac3a942db86f2 0xb9605980de85bf) (w 0x34408d80250691 0x18c2183c62b0603 0x31e40f843358246 0xc1c0aa41f1804e))) (q (q (w 0x84a19bc1f10156 0xcdc24682f50c9a 0x1cb20f8c02703e2 0xcbc1a4433780da) (w 0xd94019867086cb 0x19e433a8af3174e 0x2c3268649004e 0xcbc0d6436583e2)) (q (w 0x2e9c019867106db 0xd9433c867515e6 0x7c400586490c9a 0x14cc46d4033804e) (w 0x123c26b84df0cea 0x5520f8c0ab0d02 0x9c0f880ab0602 0x167c31580271512)))))) (q (q (q (q (q (w 0x2bca0f8c6770066 0x2ac01981f1053e 0xd9624781a8853f 0x7c430680dd0041) (w 0x7c6013829f06ca 0x7c414fc7c106e5 0xcc2cf8729004e 0x19c463d86788067)) (q (w 0x24920f8c6810c92 0xdd434a43738e52 0x305c28c89690c42 0x37406f800909ba) (w 0x2ac019825301d6 0x9c350848f0526 0x13a2004c03302da 0x82c116873916c2))) (q (q (w 0x169403680750496 0x87413f81e30642 0x9c0558009007e 0x6ec31d40098066) (w 0x6ee48980330012 0xc22105c3d3058d 0xcc004848d0376 0x6ee2cf83028013)) (q (w 0x17ba116c32f0471 0x1840b4822d0892 0x97c3e185490d46 0x1c8433e86a912f2) (w 0x2bca149c48f0376 0xa4a163c00b06da 0x123c0dd82c70b3e 0xa4e01380330012)))) (q (q (q (w 0x77c0b4825b15bd 0xd52163c25f01d2 0x2424781bb0526 0x15240f689168527) (w 0x9c354867d12f2 0x123c0dd82930412 0x7b6004859f0012 0x19c431587c312e9)) (q (w 0xd5610486a90016 0x8241aa81ed0cfd 0x1aa424781bb0526 0x10fa0ddc009004e) (w 0x19f401f80ab067a 0x123418441ed8b3e 0x6ec01381ed0527 0x225a0f6c0330012))) (q (q (w 0xcf430b80d10516 0x87405581bd03c6 0x9c0f686a10526 0x6fa013c0330376) (w 0x6ec013860d01ba 0x26019800904be 0x1c8c09380ff01e5 0x6f4141807700de)) (q (w 0x1af2013c0c1050a 0x53c0ce82730616 0xba4209841b0b4a 0x20b42418aa100e2) (w 0x7c01380c10ce6 0x1c7c4928009091e 0x123c00f802712d6 0x2b92019c6770012))))) (q (q (q (q (w 0x9c019812f0a8e 0x9e004848f0182 0xce1b2882d0691 0x2400f80270932) (w 0x1aa40198924829f 0x9c0a7801f0e3e 0x7c24c40278012 0x12341d58482829f)) (q (w 0x2401380c10042 0x6ec1048aa68377 0x240608021003e 0x3040108247004e) (w 0x820ddc009004e 0x9c00481e381b2 0x240dd814f004f 0x82400f8aa6829f))) (q (q (w 0x1f040048027029e 0x662013c0270376 0x1a3405c414f8652 0x30409f81f519be) (w 0x9c004801f0e3e 0x22c04f8a08827f 0x1a8434a81990906 0x7c190803f02da)) (q (w 0x18ec0cc82528377 0x4fc0dd816d1986 0x9c004801f0e3e 0xdac2cf8720804f) (w 0x64013801f048e 0x167c5c0413f8012 0x2ac010848f050a 0x66600480c1004e)))) (q (q (q (w 0x32c00782ad03b9 0x9bc2ef8165079a 0x250400687d504ca 0x2b6429780250c92) (w 0xa1c1b7807700d6 0x9c02c80e9166e 0x2400f80c10ce6 0x1ac2006c13f0332)) (q (w 0x1abc013859f0d9a 0x2400f864d0332 0x95c0d6400d801a 0x82013c01f105a) (w 0x6c2065c02706ca 0x193401380cb0412 0x3640068009003e 0x4bc01d400d8012))) (q (q (w 0x2406c8009001a 0x340528482801b 0xc243e189250012 0x94c123801f091a) (w 0x2406c800d0012 0x362d1802a8013 0x2cda01dc0190012 0x30a065c0ab0712)) (q (w 0x30e01d87290156 0xa1414e8077132d 0x16418b817501ca 0xec24780090186) (w 0x10c41c084128077 0x30e00c837a80b3 0xe1c11580210919 0x201a09fc00900b2))))))) (q (q (q (q (q (w 0xdcc641868b088a 0xdbc09f86730e52 0xec0618021166e 0x123c2d183028077) (w 0xae004802b0187 0x4fe08e895b0c09 0xae00485a30055 0x3b607685970a51)) (q (w 0x1ca4109802b0041 0xae00485a30076 0x30c004403b816a 0x6642d180ae8333) (w 0x2c1a057c03b0012 0xaa0c6c193031a 0x13dc0f541938602 0x168c00c87290326))) (q (q (w 0xec0d840198012 0x6439487210077 0xaa00cc0090b46 0x30dc339402b860e) (w 0xac104803a8327 0xb2200cc7290032 0x123c05a82830b46 0x82015c0ab0012)) (q (w 0x374027403b8332 0xec0cc8019035b 0x6424683128033 0x6600485a1015e) (w 0x2401585a302e5 0xac019800c8057 0x68a006c0190012 0x640608021091a)))) (q (q (q (w 0x3640134021801a 0x62013c0210032 0xdaa006c00d03c6 0x8400c87c1003e) (w 0x36013800d0412 0x3200cc1c50d01 0x185a006c0090b42 0x19ec338867508a6)) (q (w 0xc84061803e8043 0xea013c00d0012 0x1b4c355402b816a 0x278c6448573056e) (w 0xcdc01f871f0ce6 0x6a4240848f0b42 0x34004867d0056 0x242d1803b004e))) (q (q (w 0x1684006837d004f 0xae00485a30012 0x3b2019c02700c6 0xcc10e82950ff2) (w 0xce013848d001a 0x91c01984ed04fd 0x34013802b0412 0x612006c0090b42)) (q (w 0x9c24687cd004e 0x3600485a3001a 0x9e08d802503d1 0x2600485a10019) (w 0x6f4006c5850c75 0x1732015c1bd010a 0x20fa019c22f071a 0xee4f9838b07ba))))) (q (w 0x6f4031c2470009 0xee071803b0e4e 0x292c057ca990c0d 0x30e30b89790c56) (w 0x24015803b0b49 0x77 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,846764701413220492),(1,74962071794728035014606963),(2,131957099806838),(3,18943791107252536569136287516289392667),(4,1884206),(5,1761313),(6,1117021362663088238),(8,118208171581585),(9,292188307457485764812016443414),(10,129207314800754),(11,4665508856455966841007999950381089),(12,74961887282264495381733431),(14,8670789456642928132128),(15,14429708334),(16,1053962173397827610),(17,1117015863359889440),(19,6272640607890306228250),(20,9150548944691930226798),(21,74962256073015388468568110),(23,8523382168583600185458),(25,1117013116796158066),(27,87420906364974),(29,74962256185607579787018286),(30,1040426082593824814),(31,12281856078),(33,113259362508847),(34,1117015858728927261),(36,136903627546738),(37,129208119910446),(39,86871888511009),(41,127005874872366),(42,65894463875667281285144646),(43,8523359626942741372974),(44,1013430326977052786),(45,85772108693537),(46,1040455770950918191),(47,542253404097739906864235405334),(48,136903627563189),(49,16108044406),(57,1482931),(60,539807449250148082442568892531),(62,1008893737302343713),(63,1080992567254761587),(64,15704440879),(65,9150620975343839592478),(66,16108044399),(67,12685058205),(68,118208171556978),(72,4665494012963407479791940442710041),(73,15772000427),(80,954876934013198478),(85,15771983918),(87,594281949060710321048569225238),(88,71032878373021100350234738),(89,1466482),(90,1794203),(91,128654404575279),(92,123153222058080),(93,9150643533476633919534),(94,932345738648887327),(95,14698127515),(96,14698143899),(97,39881586497191599761085436860895518752),(99,1040448076048335047),(101,8080642291465842802734),(102,4766938221730504733202942062174230),(105,12013887643),(107,10671595675),(108,1302683),(110,1286299),(111,12617924778),(112,12617859226),(113,12617924762),(114,11946770586),(115,103366039781530),(116,11611234350),(117,1499315),(119,12684992669),(120,12684976283),(121,1058440480902299694),(123,128650578870327),(124,1121523315238363289),(125,8523219964218478682138),(126,127008291610783),(128,126456119107681),(129,72846414640353093813936174),(130,132503030833198),(132,120409946300530),(133,302093641566587840344680521760),(134,15704383535),(135,136347630067822),(136,1035927978041565294),(137,10738720921),(138,810742502336348206),(139,15100797081),(140,17594266632214),(141,17594266632206),(142,17594266599438),(143,17044175241230),(144,8670992152169519923359),(145,63229301317719),(146,16443154602),(149,15705202735),(152,86871888822305),(153,86871888756769),(154,1080977166776893472),(155,86871620321313),(156,3579060206901097914393),(157,581901642195339221187758891041),(158,129758144315438),(159,65893172468404857925246990),(160,1116976276310638614),(161,123705729720462),(164,93468824289326),(167,123155973890081),(169,65289410557456870878118033),(170,11409768562),(171,1117009268505239666),(172,8302025743848468324497),(173,118209782317210),(176,4132304886632550826000),(182,136354878382177),(183,13893034107),(186,1540266),(187,127004935774254),(189,127005875298350),(190,100066833784879),(191,131953543487632),(192,1080993118353178778),(193,1058472921126355058),(196,136355549888627),(197,15168397426),(198,93469830881326),(199,1085494515131858990),(200,75264266387669292573155374),(201,963870377963151386),(202,128650578870359),(203,15772000413),(207,123709286916303),(208,10671562894),(210,1117010363520278638),(211,12617728114),(212,1058470171877425198),(213,16376103026),(214,86871821402145),(215,129203757498414),(216,128657491148910),(217,1040449725315604622),(219,544997684231585830),(220,12282282134),(222,129204562903086),(223,756691059396722734),(225,1085494515199189038),(227,614090803558139183477688262766),(228,1121523314097201198),(229,1008892088773951521),(230,1085496714423672977),(231,14429716639),(232,8670361558050727526431),(233,12416622746),(234,1117016964818460786),(235,14429905055),(236,97318256042030),(237,97318255845422),(239,94019452526638),(240,824252201572737178),(242,96768432914478),(243,96768164479022),(244,93469629595694),(245,981871588105109534),(247,4169428061659701960721),(248,74961887246222500532248607),(249,101167352037490),(251,97318121644078),(252,132503030800430),(253,9150639004040094359666),(254,3800470679781707800623),(256,1035946125620879474),(259,14698496188),(261,302093943834864165758590779423),(262,8892154900677513232430),(263,117655932444782),(264,824258247879999602),(266,846769099258085422),(267,12148170866),(268,12617883694),(269,100615649935474),(270,12282388594),(271,124257230577778),(273,34155733464320174276730894),(274,101716369686574),(275,1482909),(276,129207314604146),(278,113811064496174),(280,136347630026807),(283,75264635128894884081279129),(284,95117487751214),(285,55011880658551818038984735),(286,69820004526785198222139414),(287,47757883046031171065741342),(288,531454995955236886),(289,126458267099183),(290,4501523517975895973914),(291,1917051),(292,103916131229862),(294,14429913271),(295,1049439330035351702),(299,129202952192046),(300,10671562897),(303,136901479964718),(304,12617965722),(305,1121496924475826326),(306,136901614207129),(307,1116996623853338792),(308,136351858475160),(309,12617752690),(311,98967993155738),(312,1080943080708104230),(313,544988887400505376),(314,128654807089199),(315,128653196148783),(316,8080367521303252688919),(317,120960977551517),(318,72543592885135473153327136),(319,100616723710066),(320,15772123182),(321,129205233991726),(324,136901345632370),(326,12684951709),(327,436897547668365329),(330,103366375194738),(331,78617229123606),(332,8855491084562996314142),(333,128657558978607),(335,128658297274486),(336,1540247),(337,14765744343),(338,463901001343385614),(339,391843957598109727),(340,355810211166109718),(341,222657614946376),(348,118211393192089),(349,1121523313090568306),(354,1080993118688264238),(355,1121496924005982254),(356,1080993118353334442),(357,1080977168186220635),(358,129204428587054),(360,101716369662106),(362,995414828620832910),(363,129207314276466),(365,5030617003538057600168362286891050),(367,67707889606670910550179886),(368,963870377963151374),(369,55616786528941771532173456),(370,12617859186),(371,120410952949874),(373,132506923581613),(374,1040440377856041074),(375,542264285204920222572702072854),(376,481935193410887691),(377,3911061066183834943494),(378,15168364658),(380,1022417732069671027),(381,136903896260761),(383,14698340522),(385,131957167767598),(388,15168102514),(390,113813212414094),(391,596757828733772537927501488174),(392,127005875159086),(393,16644849778),(394,1040432131183296558),(395,12148097178),(396,120408470012063),(397,8523409193480704614602),(398,1058472920454709362),(399,65894352893423179207729183),(401,9150666051479267631150),(402,71032693905580362717839474),(403,12214804599),(405,1058466873409642653),(406,495439944778072078),(407,113809185431598),(408,1117021915708137586),(410,8043492048107790327838),(413,9150593980686123450457),(414,100616723734642),(416,62569216512607793287782422),(418,14698602698),(419,101716906573991),(422,71032435610610043953504302),(424,1080977167917899822),(427,12617769074),(428,1085494517682487497),(429,8523382164185217736849),(430,1040445319886348313),(431,131949583581231),(433,579421831557859770564293869599),(435,1121523315238363278),(440,128657222688878),(443,4178627032052264253866388188561439),(448,120410819158130),(450,14295916658),(453,14430134386),(454,14698569842),(455,113811735363694),(460,128651048697903),(465,136355885293757),(466,120410215088285),(468,547234787217611054777789235344),(471,100616455241842),(473,1058472921126330575),(474,711634168174010400),(475,531473140380483654),(476,531473140380483606),(477,542254311566908401328563937302),(478,531472590289027094),(479,123709756268701),(480,1040449725315358862),(491,36573289955647005005004806),(496,1058466322848481437),(498,71032472508556704110346271),(510,36574249303445074409349167),(512,35666890756857258307739673),(513,549489738181656650),(514,549489738181656602),(515,549489738181591066),(517,297140974714950986839901052957),(519,1035928531555762223),(520,131956831281199),(522,131957099716655),(526,103915459821614),(537,1085494517078237230),(541,1053962171786944566),(544,1117012566570066030),(545,75264155662188648540119154),(549,74961001577306090384318496),(552,8486511163792654278743),(555,463918595744325646),(556,124259512541298),(557,355810211233259542),(559,8523413693780991590447),(561,7895755965930320650266),(562,1040428282355720238),(563,594280740356733602934993903648),(565,7919788142),(567,119854485848151),(568,101716235460654),(572,927842139223859247),(574,1080990919330308294),(577,932332544376094766),(581,129208120270962),(583,15436898419),(584,15705333875),(587,715563801151569950781293125670),(597,1085494518957285422),(600,8892393607402762928297),(603,67707446776694862814560288),(606,123707340349597),(608,927828387811295254),(610,35667591841229448464261202),(613,36876296268389995665547306),(615,78617229123610),(625,549502933797658701),(627,1058472920589369458),(630,1117019159613300846),(638,1121523315976249390),(645,571994192503022838055887429655),(652,123159933321309),(655,8633846428353745231919),(657,72544182690003443488702478),(659,5030577385829137700545378296455215),(660,134155586650226),(661,720663361889640494),(666,36272091640008665385730100),(667,136905641074802),(668,136905640812658),(671,8302021240248908120221),(684,1013431422864801934),(688,12282405017),(700,1040432681274720302),(703,463901001410535438),(706,136351656632435),(708,1040455770146414638),(713,1040432129639333934),(715,136355885252797),(717,968375087236792473),(728,549501282785091631),(732,1040455772025569327),(734,1080987069696835665),(735,1040432129907769390),(736,100065759387671),(738,8855450585151161884719),(741,391843406298734618),(743,16107036719),(746,833264898251276334),(752,704545),(754,8043600134498847219766),(757,119856432111632),(760,126452025442351),(762,74961444524348241982791712),(763,123159932764192),(764,932343539492151411),(765,963870386419859479),(769,72543814300120751429386270),(770,8043600154838469697559),(774,123155906789409),(782,67078128984111),(785,65288783350142316842197135),(788,8265069145375096692753),(797,15704440942),(802,1053965465556877359),(806,126458199982199),(816,7785332210516859183202),(834,74961665939350005014446112),(839,123155772473377),(841,8043744286519219970071),(845,1117024663345487984),(846,1085484072322023622),(847,136353804116083),(852,14630740083),(857,129207314800791),(861,15435948079),(864,53331682918429),(874,103916131229846),(877,1058459725644046478),(881,1058473471284658290),(882,119311441690777),(884,100615985537169),(885,4501419935184130924573),(899,1080990362594361391),(909,1080992565644091446),(910,136351858401432),(911,136354878636151),(913,120960977617055),(915,136353804632183),(916,136354878374007),(917,1040440377856114857),(920,1013423728900579470),(923,396364600662482975),(925,5973401625),(926,963800558974787598),(929,436879402505281550),(930,88521223381088),(941,1117005969500332110),(942,1121511768352768114),(943,14362787959),(944,963870386419589150),(947,136899802136609),(949,1117010365936230430),(951,1116992773750186014),(954,16107815023),(966,16643973235),(967,16643973175),(968,16644489335),(970,14362271859),(974,126457662529583),(975,1058472920119394418),(980,1080992564033478686),(981,4501550552768538435671),(982,1017933926604423282),(983,7919747163),(985,13825335343),(988,1008854150655770649),(989,8634112177563386011744),(991,14430150809),(992,15705260155),(993,126458199466099),(997,129206173802669),(998,15167873138),(1001,986407080079597682),(1003,118208171581593),(1005,10469777501),(1007,549502933797789788),(1015,1116979576859156510),(1017,62129588371516),(1018,136351656657006),(1019,4464575984431777832985),(1020,124259109585010),(1021,123155906756641),(1026,132505379938511),(1027,128655075270710),(1030,1040455773099507878),(1031,3837386685927263756335),(1033,120410617757855),(1040,4169428084752130891790),(1041,123155973799969),(1043,1058466323049865370),(1045,7416487435123968778406),(1046,113810124955694),(1049,129207382008015),(1050,14765744330),(1052,136351656902713),(1057,123709622509772),(1058,1035946125889749142),(1060,8154429267762761384050),(1062,118210788810902),(1082,134704403030131),(1089,1117016964482875506),(1092,8892371075658583056529),(1094,127007620407462),(1104,123709622419609),(1106,36876296263881448235851818),(1109,64878367432783),(1111,1040451924875927735),(1112,1040449725517127830),(1114,123155772538913),(1115,67078330368103),(1123,355801964828868625),(1127,1085494518957400233),(1134,53332219789341),(1137,118209782366374),(1139,16375799922),(1147,83566574952471),(1148,120960977641626),(1151,14161477815),(1155,508960090381090833),(1160,53332488683552),(1162,1053962723153625202),(1165,8670983144970466771151),(1166,128656685875318),(1167,9150666051479267893455),(1172,508960086354534417),(1174,391843957598208031),(1175,4353868498943659786262),(1177,53332421574688),(1183,1008921775722152029),(1185,8486488679886492393677),(1186,118761685508210),(1187,8634058125577939419334),(1188,481935193209561117),(1189,1022379245001465935),(1193,391843406298734606),(1195,1040449725315407986),(1198,819742003800834062),(1200,100616052662426),(1203,67078129066031),(1205,15704481907),(1207,534850550051423518200377278608),(1212,8188248174),(1217,14497276102),(1220,53332488618016),(1226,972895730301067417),(1227,123709756686493),(1228,222108463186019),(1229,1085496717980950733),(1231,4464630041924447461405),(1232,8634058124475138752542),(1239,15033393248),(1240,130307833036989),(1246,72846340961464289342849070),(1249,508960090381475872),(1252,1085496717980852429),(1254,1121523315976560841),(1256,70730425570698803507068954),(1257,8634062633025789968498),(1260,8302025743848803926161),(1262,7919722543),(1263,134152365236338),(1264,69823436008529866393845783),(1267,1044962122311327951),(1269,1058466322378367130),(1271,118761685950623),(1273,127008090284239),(1274,1080993118353580239),(1281,70730425570698809278464087),(1283,1058460275534569670),(1287,1117015867454570701),(1290,1837521980254511180),(1293,127008023109787),(1296,118761685926041),(1298,1040449725315334258),(1299,549502932321009693),(1308,1121496924475957398),(1309,74962256307204768383582238),(1310,1841998088198283274),(1311,132501755527201),(1315,1058469622188728479),(1316,64684246675877797279555610),(1317,72544183072846247602348055),(1324,1824007878944710662),(1330,100063746351214),(1336,124807925784691),(1342,990912328974418034),(1343,1053962173465280654),(1348,1785979),(1352,131955220553809),(1354,986407629500252314),(1355,85214298890254),(1357,103915862761628),(1360,986402131404865678),(1361,8486430102296889712670),(1371,119854687215726),(1372,1080992567254794358),(1373,1040455773166624934),(1379,1080983771161567264),(1380,2914833287466285522969),(1383,8523382168583801094294),(1384,1049458018310078580),(1387,136903292002418),(1388,120410684514446),(1391,12349530278),(1397,711647911263723535),(1400,119853277708320),(1401,123155906691105),(1403,981902378725728346),(1404,113260301246479),(1408,1974368),(1411,96768433111086),(1414,702628070041591868),(1416,123159933050976),(1419,1053968768856645742),(1420,1008919575893082144),(1425,981870488794849340),(1435,1053962723422486682),(1437,118208171557006),(1440,123709286916241),(1441,4353868498392762753046),(1442,119857371635742),(1443,134154512908402),(1446,981897974974750798),(1450,131957033476281),(1452,1085496716705767622),(1458,1058466322915647630),(1462,1117015867252736089),(1465,53332421509152),(1468,1058466322848104590),(1475,100616052662429),(1487,128658296397871),(1503,1080992564033536030),(1506,123705662242846),(1508,128656685785135),(1531,123709756661965),(1532,126458200178759),(1543,131956026073200),(1545,9150593986731289804832),(1549,1058466323519627468),(1550,65288746528713412862705809),(1556,131957100494959),(1557,1117019162029252638),(1558,74962256293718162583183510),(1564,819741999438757914),(1567,131955220668463),(1570,981863890114289680),(1575,544988887400054809),(1578,544988887333396512),(1587,1053962166686457949),(1589,119303521927200),(1595,819742001586921502),(1599,1117012566570098778),(1606,1117024661198004336),(1608,4169428079254035619857),(1617,508960090314367008),(1634,1117021362663121002),(1641,680086977596620831),(1664,15436529783),(1672,15705161839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ec33888ab0ce9 0x5ce614800c81db 0x6160de8c290c75 0x274c27084cb18fd) (w 0x1c9c6468cc50eb6 0x6f46148247030a 0x3940ce803b0056 0x214055800c8057)) (q (w 0x31409b400d8156 0xac00680b28077 0x35606a8674801b 0x19243158097023e) (w 0x3120c2c28d0c2e 0x18ac49688390e8a 0x11c40c680f30c92 0x169422e818502c6))) (q (q (w 0x81441388b10ce6 0x1dc1418257004a 0x18aa062c06f00d2 0x2c1c25083cb05c2) (w 0x95c01281690382 0x1bc18b80770506 0x24015800d0606 0x58e0fb846481e7)) (q (w 0x95c062804101e6 0x316006802b0012 0x3144b585850009 0xcbc0778132818b) (w 0x38418b814902d2 0x2a52079c00d018a 0x4c43118b2307e6 0x1a403781970c1a)))) (q (q (q (w 0xa2c133816900ee 0x95c14183170082 0xac07981890d02 0xea079c0c5001a) (w 0x6340fb806900de 0x4bc079846508e2 0x340158009018a 0x19da006c00d02aa)) (q (w 0x89c340802b961a 0x2ac24884ab02d2 0x342d1828b01d2 0x77c53f403b8012) (w 0x1a605582c11576 0x29fa01dc03b01c5 0x31605581e7093e 0x12ac0b480730075))) (q (q (w 0x1244074800d0012 0xd8c325403b8156 0x185c06a802081e7 0x8ec32740218c56) (w 0xaa06ac6550c96 0x289c308402b8b46 0xaa0c2c6310fde 0xa2c0b4868101de)) (q (w 0x6260e180e1062e 0x19ec2f386290ce9 0x19cc1058650831b 0x240c4800c8333) (w 0xe8c5a3403b8076 0xee20c4c38b13e6 0xdbc17185fb0676 0x8cc0ae8b4711ce))))) (q (q (q (q (w 0x5a413381bf046a 0x68e393867301d2 0x254c3278c550ca1 0x124c0d1818f004a) (w 0x3a405581030b46 0x1a0401981890ce6 0xec0d380b30c56 0x2454081c00d0012)) (q (w 0x2d1a0c4c03b0156 0x26f20d1c2350716 0x26c4134851500a2 0x2d1c2cb82b10f7e) (w 0x12d40fc80410716 0x240d18169031e 0xec07180e9001a 0x26c428a40418156))) (q (q (w 0xb0c156888d00a3 0x5dc25a81f90866 0x104010808702d2 0x3400480e30312) (w 0x8608180e90156 0x120427f88a50ce9 0xc3c4418671122a 0x13c33d8af3010e)) (q (w 0x91c0718021025e 0x168c0ce80ab0166 0xec0aa800d0076 0x863d48334801b) (w 0x842e5871b0bc9 0x2448f8673016a 0x2ac248800d01a2 0x2ac12385851572)))) (q (q (q (w 0x19d404281228077 0xec2f080ab016a 0x2d4006403b801a 0x464091850a8083) (w 0x66432741038ce6 0x18ac33985cb0cb6 0x34400480690b46 0x2ac248800d048e)) (q (w 0x2742034c0410076 0x1d428c83c718d6 0x3442d1806d01ba 0x10401d80ab001a) (w 0x172c079412380d2 0x1a409186730c56 0x2ac00680d10082 0x3ce06e860c80d3))) (q (q (w 0xec03481238b46 0x30e4339403b801a 0x3440c4ca1b00d3 0x31fa0ccc009001a) (w 0x68e662875b1292 0x1dbc4d041bb81da 0x2d413586170376 0x664055800d01e2)) (q (w 0xd444bc41998076 0x664135804e8377 0xee00680f10076 0xcbc0e0817f0539) (w 0x80a0ccc1e9160e 0x133c166841d0e62 0x6140cc817714e2 0xa0414582c90b4a)))))) (q (q (q (q (q (w 0x2405a86a901ba 0x66601d800d01a2 0x29c40e2c06d1099 0x614068802703bb) (w 0xec06e81990352 0x104354828b001a 0x5d400680d100d2 0x267c32740278076)) (q (w 0x842e586570caa 0x247c33980dd0c2e 0x3406880090d02 0x5cc02080270922) (w 0xa2c0154027804e 0x9c34081750057 0x9e006803b01ba 0x1eac020c0b50ce9))) (q (q (w 0xc0c34084810ade 0x1a601385e1001a 0x37430b82450081 0x1a44b585e101a2) (w 0x9c0918027001a 0x1cc42d24027801a 0x85c09285290942 0x8b419781e9022a)) (q (w 0x28ec26781e48083 0x3406880b50f82 0x2401d8027058a 0xb940e0829c80d3) (w 0x374020806902fe 0x24013803b001a 0x18ac0e281928083 0xec58387cd0942)))) (q (q (q (w 0x340688009004e 0xd440d1897880d3 0x10431580dd0c2e 0xb1400680b50f82) (w 0x340d68009004e 0x4944ef4041804e 0x1a40828169042e 0x9c00480410386)) (q (w 0x9c0d6800d0076 0x12c248400d801a 0x9e004800d0646 0xbb416182af02ad) (w 0xebc14a81d302d2 0x3a401f832103e6 0x164c0bd821d11c6 0x9c01dc21d062a))) (q (q (w 0xa82013c009001a 0x12940b4824f0492 0x2ac0748491119e 0x24006802702f6) (w 0x41411285788083 0x5ec0208b07041a 0xec004800d004e 0x1802006c009001a)) (q (w 0x9f43a186050a46 0x2ac4d082df023a 0x19444e1864a804f 0x35463b403b8cae) (w 0x262405c40418a9a 0xacc1c1893f010a 0xcfc186854b0686 0x260c0ef8673018a))))) (q (q (q (q (w 0x1684251847d0952 0x3a427e8169044e 0x1244004800d139a 0xb5447c404b8156) (w 0xccc17b856d0566 0x240f38aa1093e 0x33c4f0811c80d3 0x3c0ae82990aca)) (q (w 0x940ef832f094a 0x89c2d080ab00d2 0x38c11a823303a6 0x3a427e816900e6) (w 0x1a6004800d139a 0x4fa05cc0550ce5 0x3c0ae8299019e 0x15b40628025065e))) (q (q (w 0x19cc2a580690172 0x273402582b50582 0x185c0e985a112d6 0x38c11a8233044e) (w 0x124427e816900e6 0x3a4004800d0156 0x19cc2a58ab8801f 0x2ac007896b0196)) (q (w 0x1a60558ab88097 0x12c28c803b0a9a 0x25ac2d08227001e 0x2ac24884fd02d2) (w 0x3e0748009001a 0x19cc05580850329 0x3400781db06ce 0x2ac03f404b8012)))) (q (q (q (w 0x195c25b864e80e7 0x2ae2039c0730a9a 0x1ca020c96b0082 0x12c40680cb0b42) (w 0x2ac248800f03b2 0x1832007c009001a 0x13f40b485a1044e 0x3a400480ab0922)) (q (w 0x2d4007c00f001a 0x172c38d81028097 0x1922010c6730042 0x8450d80690a9a) (w 0x344055896b0096 0x3cc004800f01a6 0x3e006800f0b42 0xa6408e8a4b12f1))) (q (q (w 0x1dc01285f9104e 0x7459b40218a96 0x1dc56786730042 0x24072814900de) (w 0x3bc070401d801e 0x724025c1690043 0x1542b640698582 0x4f427982b110ea)) (q (w 0x72425c82b50672 0xa0c0cb828d044a 0x8fc318405584ae 0x382039c6390c66) (w 0x1542488589051a 0x2400680690ce6 0x1baa02ac01d001e 0x1aa40e8864f06ea))))))) (q (q (q (q (q (q (w 0x22c4339862b00d3 0x185c03b806f0a32 0x2400681bd0b42 0x11f205cc055003a) (w 0x124400489f30582 0x152c35480c2818b 0x15405c80c50ce6 0x1560078317003a)) (q (w 0x2e60cb834d02d1 0x2e424885890095 0x15400e800f0012 0x19cc03486028097) (w 0x14645838a710796 0x1bc2d086171536 0xc0c0de828300ee 0x15400e800f001a))) (q (q (w 0x12c02040698096 0xc5c0348055003a 0x624004401d801e 0x19ca025c01d01a2) (w 0x7740d7405588de 0x1a6068811b004a 0x46403484630d25 0xc0c35480d10c06)) (q (w 0x37402085a10a32 0x3400e804b016a 0x65c0b18168803b 0x1bc2d081cb15e6) (w 0xcbc08a4041837a 0x1684579404b845a 0x1fa034c00d0096 0x10403485e10a96)))) (q (q (q (w 0x24006800f003a 0x1a606e87668083 0xc5c006801d0082 0x3400e8069001e) (w 0xcbc0fb81e6801f 0x1061da8af6803b 0xb043398109000a 0x91c00681c9057a)) (q (w 0x1a6004800f058a 0x66c0f3804d020d 0x1ca026c1f70036 0xacc032804d031a) (w 0x1d742af8537078e 0x21241c582bf168e 0x12e40bb81c90b42 0xea026c009001a))) (q (q (w 0x9c4a98af70842 0x66c0f38265004a 0x16843398a0301d2 0x16f41bb8004804f) (w 0x3a40b4802703ee 0x162d086731406 0xb640028761177d 0x2454182804d0586)) (q (w 0x2cc123829d00d2 0x5dc00782c5034e 0x5a40e482b50972 0x16004800d01d2) (w 0x25c5a688c71889 0x1cc501827d1312 0x154c01d40278b7a 0x140aa403b9572))))) (q (q (q (q (w 0x3245244005801e 0x5743ae855f00e6 0x1d403381ab016a 0xb0400e826b00da) (w 0x5dc07880d10b42 0x340e4800f01a6 0x7dc415401d8012 0xf1c33982c3004e)) (q (w 0x6ac05a875d0abe 0xb142d0806d00ea 0x340e480d301e2 0x3c00e800902ee) (w 0x7600280e902d2 0x2cc06f80dd0539 0x2d408d8072804f 0x3442d0841d004a))) (q (q (w 0x12c0138219001a 0x9e00e8005001e 0x712025c29d05c9 0x2458387cd0942) (w 0x1960e08218809b 0x1f0428c803b0ce5 0x12c03280b5009a 0xb1400685a101ba)) (q (w 0x9c00e80050012 0x154c31d4005801e 0x142f08649010a 0x16004800f058a) (w 0x28417484030ce9 0xdbc1628247065e 0x2b5c1c68519070a 0x140b281bf0b42)))) (q (q (q (w 0x76004800d001e 0x25e2013c0410ce5 0xb8c03985fb015e 0x6ea01dc02702ba) (w 0x1c4013803b003a 0x91c2d08049071a 0x8cc0e98ad7058a 0x5940df8617042a)) (q (w 0x24007800d000a 0x3c00680050512 0x1fec0438236803b 0x85c29c801d009e) (w 0x3400785a1000a 0x2a6a002c00d0b3e 0x6440de828303c2 0xb1c13f825f160e))) (q (q (w 0x5ec56f825b0baa 0x360028009001a 0x14006806d0621 0x20b407640058012) (w 0x69c01985a50286 0x2ac00f87270166 0x1400480e9007a 0x3a401e80b304de)) (q (w 0x382006c0050012 0x2c8a007c82d083a 0x1bc09384750e46 0x5d40de828b00ee) (w 0x7c02b80210d02 0x24002800d0b4a 0x15c007872700fe 0x24002800d003e)))))) (q (q (q (q (q (w 0x120a006c00d02aa 0x8d45a381bb00e2 0xb1410b8215048e 0x340b28167007a) (w 0x1400f87270012 0x7606c8004801b 0x3600280d90019 0x1dd44c4832d0d0d)) (q (w 0x9401b85bd127e 0x95c2d0807705d2 0x5d40de81970f96 0x7c02b80e9001e) (w 0xce01b82388043 0x152c006802100fd 0x3a400e800f0ce6 0x24002801f00ae))) (q (q (w 0x3bc08b805a801b 0x4bc09480e100fa 0x3a400e8033001a 0x1400f800900ae) (w 0x154c1628062801b 0x19cc004800d0c92 0x1a3a006c005003e 0xaa010c12f0a56)) (q (w 0x15c0748175032e 0x34441b8402b803e 0x3a4340800f0056 0x742cf801f00ae) (w 0x3e00680050012 0xab4446805106ad 0x7e4219882d0586 0x5a40bb818f096a)))) (q (q (q (w 0x167c05d801f01d2 0x340028009001e 0x7406c8154803b 0x11200ec00f000a) (w 0x85404386170b46 0x7400f867302ca 0x34002800f0b3e 0x168c10a80870042)) (q (w 0x5940068005001e 0x3600280d9003a 0x342df800900a6 0xc7a002c009000a) (w 0x19cc340864907a6 0x19241fe867a8013 0x442006c6790d02 0x582007c0050d76))) (q (q (w 0x15fc1528187036a 0x3e2b7800e803b 0x179c2ff86db0571 0x864b38004803f) (w 0x11aa015c45b0009 0x143d980338a9a 0xd9c1e08002806f 0x9400780370766)) (q (w 0xce2e780328077 0x14cc307403d800a 0x1204503851b0dca 0xdbc1cd845f100a) (w 0xb044f9859f1162 0x22c04680970ce6 0x15bc2a68005023a 0x1060078037007a))))) (q (q (q (q (w 0x20d40ae8c1b0751 0xd841a9880500da 0xd641f08b6516f2 0x3c2d1800305fa) (w 0x1a02001c025006e 0xde33a867718aa 0x19cc2cf80030b46 0xe01e80410076)) (q (w 0xc002810d01ed 0x602001c6490c56 0xf1c04984a100ea 0x28e42b481690792) (w 0x2a40dc824d00c2 0x24c0b4403b81d6 0x94407281d302f2 0x344075803d8496))) (q (q (w 0x19c426080fb0116 0x1063158003000a 0x11600180050486 0x2be433b82230ce5) (w 0x11aa024c67d0ce2 0x30fc022804b8f86 0x19d2020c041000a 0x270c651841b0546)) (q (w 0x1433880490cee 0x43a022c5a10cfa 0x1044b58005187e 0x1062cf862b008a) (w 0x1e34002850708d5 0xea020c6710082 0x19cc12180030b3e 0x104002838f0a96)))) (q (q (q (w 0xe3c020403b8006 0x2d5412640458006 0x19e42cf89f313ce 0x11424885490f2a) (w 0xee00180410076 0x12022c2430009 0xee2cf803b0b9e 0xf445884810cc1)) (q (w 0x169201ec16f185a 0x12617e88350636 0x19d43d58a591331 0x19cc04a80490d02) (w 0x22c08d80d1007a 0x124c01d816f023a 0x1e3402080030986 0x6cc014403d8076))) (q (q (w 0xc01d803d004a 0x3ac13a40298082 0x71a026c005007b 0x104014816f0922) (w 0x5bc276803b0006 0xa601d80030082 0x93450d81d304d9 0x304a028c0eb0e56)) (q (w 0x150434f89f3079a 0xe3c34f88af0b46 0x104014803b0006 0x1040b7803b09da) (w 0x142e780298006 0x2d64372805080a7 0x14c01d82c113e6 0xc02280410006)))))))) (q (q (q (q (q (q (q (w 0x27cc2998ad0808b 0x12445cf86c313ce 0x164401d8041008a 0x11600280290a02) (w 0x1acc0dc82d10495 0x3ac17f8093016a 0x15e01b867280a3 0x14c01d80510b46)) (q (w 0x1060208003008a 0x1912028c0b50099 0x1443528c550b46 0x11402086c30d32) (w 0xec014850100a6 0xe3158003000a 0xa62f0854b08d5 0x2600580090ced))) (q (q (w 0xc33885070051 0xe943064029800a 0xec4e685a48077 0xd6c17e82f70922) (w 0xc3068af30052 0x3c4fa804c8083 0x183405f8041091e 0x1f7a020c0290006)) (q (w 0x564299867b0836 0x168445086810092 0x15bc09881330cfa 0xa4001804117ee) (w 0x9ec17e812a808b 0x140228997086a 0x32022c0410052 0x27d433e80bd0b42)))) (q (q (q (w 0x1040028045091e 0x3a006c0290006 0x27d400680bf009a 0x360148045091e) (w 0x12020c13b0005 0xc2f0854b06be 0x128a006c00d0d52 0x124401d84b3057a)) (q (w 0x28fc1ad804105ee 0xc306800d0052 0x1160ff85148083 0x34020859f0011) (w 0x15840b440098006 0x1263fd860d039a 0xef41db809507ad 0x6c00040518a96))) (q (q (w 0x14415a8947051a 0xbc42628425084e 0x1fec306854b025e 0x19ec29985e106ea) (w 0x19d400488890092 0xd842cf86810082 0x1fec0068029147e 0x2600780018006)) (q (w 0x306c04d807b02a5 0x2c4a1804d0076 0x28fc3fd80dd06c2 0x243068001001a) (w 0x3072007c0030052 0x26c03d816900f2 0x73413080eb010e 0x1eec3d5401b81ba))))) (q (q (q (q (w 0x40400786750036 0x240b7859f0d02 0x2c30687fb0002 0x3451f80290bc2) (w 0x18ac00685a30006 0xe02181288003 0x2fe42ff85c11685 0x1922004c3ad0cee)) (q (w 0x2cea006c0050066 0x3e00080050086 0x1e5200dc96b14c9 0x11ac006800103ae) (w 0x682006c0050b9e 0x32014c2590086 0x313c2ff40338b3e 0x17d400885190d02))) (q (q (w 0x10633b80fd0077 0x266c22383a113dd 0x211201dc03b0546 0x123c053803b0256) (w 0xa402180110082 0x46053812d0cee 0x19cc2c285c105dd 0xcc006801116da)) (q (w 0x2adc00280010052 0x4633b80330b0a 0xee3398b6d0a4d 0x29423c86d504dd) (w 0x400280eb04c2 0x1b5407340118022 0x5940e9896e8083 0xa74156859f141e)))) (q (q (q (w 0x1f2c07f815f088e 0xe241c1806b024e 0xbf441982070072 0x1265bc88270d66) (w 0x44024859f0881 0x2c5a028c001001a 0x14e002849108be 0x65202dc01100a2)) (q (w 0x14602d867300a2 0x69202dc0a50001 0x3ac072809302b6 0xf40b7800d0b3e) (w 0x3640088051000a 0x143d980118002 0x1a7426980e4807b 0xb04458837f00ee))) (q (q (w 0x29c33c800508be 0x44282800d0002 0x2e7a028c03d000a 0x14028849108be) (w 0xda028c03d0022 0x124339800d0b3e 0x14401e800d0002 0x1400885010cf6)) (q (w 0x233c0b686ac807b 0x1b54049816905f2 0x167c075826101ca 0x44282800d00b6) (w 0xf4026803d000a 0x4406c80008023 0x12cc02281688023 0x13444f5822706d2)))))) (q (q (q (q (q (w 0xc6445a88130126 0xc037802900e2 0x4bc093800d000a 0xea01ec0010022) (w 0x4400580050052 0xf400680010b3e 0x4008812f12c2 0x13441b484b0807b)) (q (w 0x1160ff881313d6 0x11404882a508a1 0x22d42ff822702d2 0x294324802900e2) (w 0xc03780e5033a 0x1401e848f05d6 0x942f0854b001a 0x4409781270252))) (q (q (w 0x26401d40298002 0xa6c093800d0b3e 0x44005812f0052 0x4bc4b080050002) (w 0x406c80010022 0x4a401c8822801b 0x34014c14f025e 0xd12006c0010022)) (q (w 0x5440e7401185fa 0x34000800f0073 0x10c0a88126801f 0xf656c80710077) (w 0x5f4406879d0095 0x1bc090826f02ca 0x3c01e8151024e 0x1160008005001a)))) (q (q (q (w 0x1c8c02280430ab1 0x40068005007a 0x29401d812c807b 0x4002803d0077) (w 0x168c61f403d801a 0x3400280550087 0x8c2007c03d001e 0xefc35485a10086)) (q (w 0x3400080050c92 0x3c0a58b87001e 0x442007c00d0002 0x44354800d0766) (w 0x3400283b30d76 0x3452380008023 0x44339854b156e 0x168c33e400f801e))) (q (q (w 0x34002800f09f6 0x24c36a829c801f 0x98407284bd014a 0x34000800f01d6) (w 0x3c5e4801a801f 0x4002803b000a 0x2e7c0294011801a 0x3c002849108be)) (q (w 0x3c0ca40118022 0x1408680110ce6 0x2dc0204011801e 0x103c0bc871d04da) (w 0x3ac05281b90496 0x1400780110066 0x45c006400f8002 0x406c800f0002))))) (q (q (q (q (w 0x179c648867c8003 0x3633986710cf2 0x19c2007c48b05e9 0x17fc31586491592) (w 0x6e24583128023 0x46c04580d10435 0x401f800508b6 0x401f8005006a)) (q (w 0x19c409c85fe8067 0x19cc31580050cee 0x1201ac001001e 0x139c4ec403b8982) (w 0x2fc21a832b0f5a 0x122c097804f026e 0xec01ec0010306 0x400785fb006a))) (q (q (w 0xee3fd8010806b 0x12020c0130d11 0x44002403b8076 0x19242d080188023) (w 0xec008800b0bc2 0x87c47f4011806a 0x410e848b0f3e 0x44019862a806b)) (q (w 0x502021c7fb0077 0x18ac2ff8bf9011e 0x442f0800b006a 0x4601d80430b42) (w 0x192433888f70055 0x145e4863a8057 0xac2f086490aa6 0xca015c62b0022)))) (q (q (q (w 0xee315802b0016 0x17fc339808f0551 0x401f80050c56 0xac01d804d01a2) (w 0x106c53e40118022 0x2b1c06089890057 0xee0008a910016 0x30401540438b3e)) (q (w 0x2c0008af11222 0x44021868107b6 0x172015c6770bfe 0x14004892f0916) (w 0x19cc1ea85c10ebe 0x19dc00085ff0056 0x10e3dc85fe8013 0x1445a80d704ed))) (q (q (w 0x167c54840458002 0x4400480450086 0x2633b802b0ce6 0x1a0400c80cd0c75) (w 0x19cc3af85c10012 0x1ecc00086770056 0x2632485ff000a 0xe4138402b8b42)) (q (w 0xb9c0c1867902e2 0x6201cc001000a 0x401c86730662 0x2432486710022) (w 0x2600485a30056 0x1e4433d89dd0009 0x42004c0090056 0x86a00cc00903ae))))))) (q (q (q (q (q (q (w 0xae00080c1014a 0x153c01582cb0ce9 0x2400880350cf2 0xc244a586748073) (w 0x19f401c867b0056 0x2433880110002 0x167c33b80190ce6 0x1ba445a80228033)) (q (w 0x75c339828f0bce 0x19dc00c868107b6 0x242ff86710022 0x60c052840e8033) (w 0x410e80050056 0x1a040eb820e8047 0x6401182470b42 0x143d980090022))) (q (q (w 0x4245818a8013 0x66000801a8023 0x4a00dc0c105dd 0x192433c808d0aa2) (w 0x19d2011c62b0bfe 0x19dc3af840107ca 0x1431585ff0c92 0x24190803f0ce6)) (q (w 0x1fdc340402b8002 0xe62ff86490cf2 0x192433b808d0681 0xc8401f862b0bfe) (w 0x10e4f983cd0582 0xc8401f80230009 0x22011c0010012 0x2572021c0010086)))) (q (q (q (w 0xc8401f8367004a 0x17a022c0010012 0x17fc33b875f06ba 0x1142fd86730c56) (w 0x40048321007e 0x60c01540498b42 0xae00080450092 0x9c01584150361)) (q (w 0xfc00280450092 0x167c00080090642 0x11600084588057 0xc32015c02b0045) (w 0xb040218843052e 0xfc324808d13e6 0x18ac2ff80010642 0x8f432440438012))) (q (q (w 0x1260008321007e 0x19ec33e80cd1601 0x1244bc850109f6 0x20e400280430ce6) (w 0x23401587910d02 0x24190803f0c92 0xae31585ff0002 0x8a021c2d716f1)) (q (w 0x1fe406340238056 0xfc00280b30b72 0xae4e480010642 0x1c9c002803d0101) (w 0x24190803f0016 0x8c3fd85a10002 0xfc2f080050072 0x168400080090642))))) (q (q (q (q (w 0x2bc2011c0230ff6 0x1cec33b85c10036 0xfc32485530bfe 0x255c33985a10642) (w 0x6e00080090046 0x6c01cc019048d 0xfc324878f12f2 0x2400d80010642)) (q (w 0x1400d8019021a 0x406080428037 0x19d42b98706807b 0x1433c8551007a) (w 0xfc2cf86490087 0x6c01180090642 0x154404040498002 0xc8401f86490cf2))) (q (q (w 0x6c02480050002 0x30413b40498012 0x222025c001000a 0x1a043fb867301b2) (w 0x4190803f0c92 0x8c2ff8679000a 0x6e004801b0092 0x15cc33d803d0ce9)) (q (w 0x168401440498ae2 0x8c004801b0032 0x17842a980050732 0xc8401f801b0c92) (w 0x2401180490002 0x8c00280490be2 0x6c32485e10aa6 0x40048321007e)))) (q (q (q (w 0x422d80408013 0x4c002401b800a 0x1f6c4e140138002 0xaac4e140238ce2) (w 0x10e419540418ba6 0x13617d80088093 0x19cc00dc0970035 0x4402686490c9a)) (q (w 0x1224257804080a3 0x18e431681fd101e 0x14431386330c6a 0x402686730022) (w 0x1062d280050986 0x102026c0130d59 0x802020c001002a 0x6a028c0090002))) (q (q (w 0x14432486730e52 0x18ac020859f0022 0x41148001002a 0x19e404b8012802b) (w 0x4007401b8c92 0x285406d8a3c801f 0x24cc08c811d0696 0x19f433a809716e6)) (q (w 0x10633986490cee 0x54002862b001e 0xd3c058801e80a3 0x19d400d8b730ce6) (w 0x433b8ac70cfa 0x14400a8009015a 0x7e31580511a02 0x98a028c7af0ce9)))))) (q (q (q (q (q (w 0x410e80090136 0xc84019860280a7 0x54000801f007e 0x19d468087ae803f) (w 0x14143d740558f3a 0x1433c86751a02 0x1762cf801e80b7 0x19cc04b845b0d09)) (q (w 0x17400a8005001e 0x192c28387ae801f 0x54002800f0c9e 0x1d6c669831c801f) (w 0x174002800f0e4e 0x4245802b0002 0x5402d400f803e 0xcc007c62b001e))) (q (q (w 0xac5a280828057 0xfc2cf8507006a 0x1400a801f001e 0x562d0800f8002) (w 0x2400083e70fa5 0x2be4324873d003f 0x246a015c005001e 0xac5b2819f0702)) (q (w 0xae007800105ae 0x4015818300a9 0xc9202ac005001e 0x19cc00980b10116) (w 0x192433c80550036 0x401581830e52 0x288200ac015001e 0x6e00080090716)))) (q (q (q (w 0x6da00ac0150c55 0x18bc1d78aa302d6 0xc84004801f0136 0x168c31c863d007e) (w 0x7ac01a86350002 0xd402980331856 0x3c00a803f0a0e 0x115a007c001000a)) (q (w 0x17843388a9115f2 0x16c400240158cee 0x192433e80111512 0x642cf800f0bc2) (w 0x19c457c8820803f 0x19e433b85e1000a 0xb5c05f8b788057 0x14c427140358002))) (q (q (w 0xb41b782f3168e 0x47c20284070062 0x9041028221000e 0x19d45448421054e) (w 0x130c0158321006a 0x178404b8553009e 0x7c33c81710cee 0x4002800f0c92)) (q (w 0x1c2cf867c800f 0x2a2401a8014800f 0x154c000804f12f2 0x3c32485050bc2) (w 0x7c42f04015800a 0x9400e402b801e 0xad4153833f04aa 0x142401583610e6e))))) (q (q (q (q (w 0x1c34083d3002a 0x19dc00f867902e2 0x19245798047000a 0x1e315800f0bc2) (w 0xd1a00ac09b0011 0x541d7824b0422 0x410e833d0126 0x168400340158012)) (q (w 0x4007804f002a 0x2bac22b8678803b 0xd0c5a086e30ce2 0xacc29f82dd05a6) (w 0x9ec02c88a105fa 0x1421a80bf0092 0x5400385e1025e 0x4007804f0012))) (q (q (w 0x12b424b8144803f 0x19e434081ef02e2 0x2b400080050cfa 0x60c2e285e10012) (w 0x3d42618005003e 0x1c2d1845d0c92 0x4007804f002a 0x19f2003c62b003a)) (q (w 0xd2c29a400f8046 0x26241e883cf0522 0x25c02f87df0fe6 0x3c07c86730ebe) (w 0x433e87db0ae2 0x1c33d85550012 0x29f2007c59f0c2e 0x5605f80010886)))) (q (q (q (w 0x7600280070101 0x19dc00780150ebe 0xd2c1cb840a801f 0x1b043ef87f3059e) (w 0x19f43ed857111ba 0x1c33d85550002 0x4a00ac59f0c2e 0x19e400a80bf04f2)) (q (w 0x433b800f1a02 0x3e409a400f8c92 0x19d421080410012 0x5600780050cee) (w 0x7e00483ed0035 0x1ae200ac59f0029 0x9c04b80210026 0x543e0801f0ce6))) (q (q (w 0x562cf8007001e 0x1554000810b0cad 0x195421d859f0c9e 0x1c00780150ca2) (w 0x274512400f8c56 0x2be454b8278802b 0x7e00280010982 0x7c4f9802f0dc9)) (q (w 0x1a0200fc0090002 0x1c9c04b86770776 0x7e007801f0ce6 0x201c280832712f1) (w 0x1400f86550cb6 0x3b400fc00f000e 0x40048015000e 0x3c02b800f0f22))))))))) (q (q (q (q (q (w 0x12340224015803e 0x1af200fc007002a 0x25c39483bb0026 0x7c3398097009a) (w 0x4e00780150e52 0x194c45b8007048d 0x145cf80130cb6 0x4e0078015000e)) (q (w 0x543948007053d 0xcc3158013001e 0x154c00e400f8c56 0x4e00785e10c92) (w 0x415d825d03f5 0x5c0f940158012 0xfc004825d002a 0x14009833d0a3e))) (q (q (w 0x2bcc000804f000e 0xa341504017801e 0x242a2868104c6 0x874007804f0bc2) (w 0x25e400b80010026 0x1c002810d048e 0x6a009c5a1001f 0x7200bc00907ce)) (q (w 0x4c00780170e4e 0xa5200bc0330027 0xb6a00dc0bf051a 0x6c00e869b0a8a) (w 0x13c19e8015033a 0x168c00b800b0bc2 0x16842838321048e 0xfc0028007001e)))) (q (q (q (w 0x7200ac0010026 0x5400b800b0e3e 0x752005c00f0b42 0x166c4ca83af0942) (w 0x87400483e70146 0x8200ac5a10002 0x168c31c80150ed6 0x3c00985a1048e)) (q (w 0x2f12009c00b000e 0x2c0098c2b0042 0x1c00782470b42 0x2e0898008800f) (w 0x17ac0a38519120d 0x2c44607800b029a 0x1c004859f0022 0x179a007c039048e))) (q (q (w 0x185c33b867d1252 0x24005814d028e 0x1e3c48e400b800e 0x46324800112ae) (w 0x19143618c6704e5 0x19cc02587f50a02 0x2c2cf80190022 0x2e0038005001e)) (q (w 0x1c007c12f0225 0x22005c00b0012 0x32008c00704b2 0x192433b80430076) (w 0x2c0088007000a 0x1f042338978801b 0x44006800b0822 0x1c006804b000a))))) (q (q (q (w 0x360038009001e 0x1f5c17385191631 0x4400380010012 0x25e422589ae801f) (w 0x167c39480050f3a 0x44005800f0ce6 0x3040018147001a 0x440038009000a)) (q (w 0x342cf872900a2 0x3e00580050f3a 0x19e401e8a890c39 0x167c394800f000a) (w 0x2e005800d000e 0xdc1e689450ce5 0x167c005804b0bee 0x2e0008007001a))) (q (w 0x4bc01480d70005 0x14008800b0d1e 0x240038117000e 0x27c06c821a8007) (w 0x2400080070006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h67 h69 h73 h95 h96 h126 h128 h184
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u62 := (R (R (R Z4078 u32 32) u96 96) u126 126)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R Z1230 u96 96),Z2283,Z3928⟩,⟨(R u73 Z491 73),(R Z1494 u95 95),Z2488,(R (R Z4077 u32 32) u96 96)⟩,⟨Z716,(R (R Z1901 u69 69) u97 97),(R u63 Z2821 63),Z716⟩,⟨(R (R Z967 u67 67) u81 81),Z2096,(R u63 Z3140 63),(R (R Z967 u67 67) u81 81)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u18 Z1290 18),(R u62 Z2332 62),Z3955⟩,⟨Z545,(R u63 Z1568 63),Z2636,Z4124⟩,⟨Z752,Z1958,(R Z2938 u185 185),Z752⟩,⟨Z1038,(R u98 Z2154 98),(R u128 (R u127 Z3296 127) 128),Z1038⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z1367 u155 155),(R Z2378 u126 126),Z4028⟩,⟨Z610,Z1789,(R Z2699 u114 114),Z4159⟩,⟨Z792,(R (R Z2010 u111 111) u119 119),(R u63 Z3019 63),Z792⟩,⟨(R u82 Z1113 82),Z2205,Z3639,(R u82 Z1113 82)⟩⟩,⟨⟨Z404,Z1430,Z2450,Z4054⟩,⟨Z647,(R u98 Z1839 98),(R u62 Z2755 62),Z647⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2047,(R u128 Z3110 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1176 u95 95),Z2253,Z3897,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1259 u9 9) u17 17),(R Z2302 u173 173),Z3934⟩,⟨(R Z511 u66 66),(R (R Z1499 u95 95) u125 125),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4108⟩,⟨Z720,(R u34 Z1916 34),Z2859,Z720⟩,⟨(R u82 Z997 82),(R u73 Z2103 73),(R u63 Z3237 63),(R u82 Z997 82)⟩⟩,⟨⟨Z309,(R u82 Z1319 82),(R u62 Z2339 62),Z3965⟩,⟨(R u73 Z554 73),(R u63 Z1573 63),(R (R Z2646 u119 119) u123 123),Z4130⟩,⟨(R (R Z774 u95 95) u111 111),Z1974,(R (R Z2960 u123 123) u125 125),(R (R Z774 u95 95) u111 111)⟩,⟨Z1058,(R u98 Z2161 98),Z3318,Z1058⟩⟩,⟨⟨Z380,(R (R Z1389 u95 95) u123 123),(R u63 Z2385 63),(R (R Z4035 u32 32) u96 96)⟩,⟨Z614,(R (R Z1798 u67 67) u97 97),(R Z2722 u181 181),Z614⟩,⟨Z805,Z2021,(R u63 Z3029 63),Z805⟩,⟨(R u82 Z1120 82),(R (R Z2221 u111 111) u123 123),Z3670,(R u82 Z1120 82)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R Z1443 u96 96),(R (R Z2459 u64 64) u176 176),Z4060⟩,⟨Z654,Z1852,Z2783,Z654⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2056,(R u128 Z3116 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2257,Z3906,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1265,(R (R Z2323 u111 111) u125 125),Z3940⟩,⟨Z522,(R u62 Z1519 62),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4112⟩,⟨Z724,(R u98 Z1937 98),(R u128 Z2902 128),Z724⟩,⟨(R u82 Z1007 82),(R u34 Z2119 34),(R u63 Z3241 63),(R u82 Z1007 82)⟩⟩,⟨⟨Z317,(R u82 Z1329 82),Z2356,Z3971⟩,⟨(R Z590 u140 140),(R u98 Z1739 98),Z2678,Z4137⟩,⟨Z778,(R Z1984 u167 167),Z2965,Z778⟩,⟨(R (R Z1074 u69 69) u81 81),Z2179,Z3488,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z386,(R (R Z1393 u95 95) u123 123),(R u63 Z2394 63),Z4041⟩,⟨Z618,(R u34 Z1812 34),Z2736,Z618⟩,⟨Z812,Z2039,(R u63 Z3036 63),Z812⟩,⟨(R Z1151 u151 151),Z2228,Z3765,(R Z1151 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1455,(R u128 Z2475 128),(R (R Z4067 u32 32) u96 96)⟩,⟨(R u73 Z663 73),Z1872,(R (R Z2804 u114 114) u126 126),(R u73 Z663 73)⟩,⟨Z935,Z2065,(R u63 (R u62 Z3126 62) 63),Z935⟩,⟨(R Z1208 u32 32),Z2265,Z3913,(R Z1208 u32 32)⟩⟩⟩,⟨⟨⟨Z287,(R u73 Z1273 73),(R (R Z2328 u111 111) u125 125),Z3949⟩,⟨(R u73 Z539 73),(R (R Z1549 u96 96) u126 126),(R Z2619 u179 179),Z4119⟩,⟨(R Z747 u143 143),(R u98 Z1944 98),Z2920,(R Z747 u143 143)⟩,⟨(R u82 Z1011 82),(R u34 Z2135 34),(R u63 Z3245 63),(R u82 Z1011 82)⟩⟩,⟨⟨Z335,Z1341,Z2364,Z3977⟩,⟨Z600,(R Z1769 u33 33),Z2682,Z4154⟩,⟨Z784,Z1997,Z2995,Z784⟩,⟨(R u82 Z1103 82),(R Z2193 u171 171),Z3553,(R u82 Z1103 82)⟩⟩,⟨⟨Z400,Z1423,(R u63 Z2401 63),Z4047⟩,⟨Z632,(R u98 Z1829 98),(R Z2749 u119 119),Z632⟩,⟨Z821,Z2043,(R (R Z3093 u64 64) u188 188),Z821⟩,⟨Z1156,Z2233,Z3854,Z1156⟩⟩,⟨⟨(R u73 Z455 73),(R Z1473 u157 157),Z2479,(R (R Z4073 u32 32) u96 96)⟩,⟨Z706,Z1881,(R u63 Z2814 63),Z706⟩,⟨Z952,(R (R Z2089 u9 9) u33 33),(R u63 Z3136 63),Z952⟩,⟨Z1215,Z2271,Z3919,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z1234 u96 96),(R Z2297 u173 173),Z3929⟩,⟨(R u73 Z492 73),(R (R Z1495 u95 95) u125 125),Z2499,Z4103⟩,⟨Z717,(R (R Z1903 u69 69) u97 97),(R u63 Z2823 63),Z717⟩,⟨(R (R Z969 u67 67) u81 81),(R u73 Z2097 73),(R (R (R u62 Z3198 62) u64 64) u190 190),(R (R Z969 u67 67) u81 81)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u18 Z1293 18),Z2333,Z3958⟩,⟨Z548,(R u63 Z1569 63),(R (R Z2641 u119 119) u123 123),Z4127⟩,⟨Z755,Z1961,Z2946,Z755⟩,⟨Z1039,(R u98 Z2157 98),(R u128 (R u127 Z3298 127) 128),Z1039⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1369,(R Z2379 u126 126),Z4029⟩,⟨Z611,(R (R Z1794 u67 67) u97 97),Z2700,Z4160⟩,⟨Z795,Z2011,(R u63 Z3023 63),Z795⟩,⟨(R u82 Z1114 82),(R (R Z2217 u111 111) u123 123),Z3641,(R u82 Z1114 82)⟩⟩,⟨⟨Z405,Z1436,Z2453,Z4055⟩,⟨Z648,(R u98 Z1840 98),(R u62 Z2767 62),Z648⟩,⟨(R u82 Z906 82),Z2052,Z3113,(R u82 Z906 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2254,Z3901,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1260 u9 9) u17 17),Z2307,Z3935⟩,⟨Z512,Z1500,Z2525,Z4109⟩,⟨Z721,(R u34 Z1917 34),(R u128 Z2896 128),Z721⟩,⟨(R u82 Z998 82),(R u73 Z2106 73),(R u63 Z3238 63),(R u82 Z998 82)⟩⟩,⟨⟨Z310,(R u82 Z1323 82),(R u62 Z2341 62),(R (R Z3966 u32 32) u96 96)⟩,⟨Z557,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2647,Z4131⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1979 u167 167),(R (R Z2961 u123 123) u125 125),(R (R Z775 u95 95) u111 111)⟩,⟨Z1064,(R u98 Z2163 98),Z3325,Z1064⟩⟩,⟨⟨Z382,(R (R Z1390 u95 95) u123 123),(R u63 Z2388 63),Z4038⟩,⟨Z615,(R u34 Z1800 34),(R Z2724 u181 181),Z615⟩,⟨Z807,Z2025,(R u63 Z3030 63),Z807⟩,⟨(R u82 Z1121 82),(R (R Z2222 u111 111) u123 123),Z3704,(R u82 Z1121 82)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R Z1445 u96 96),(R (R Z2460 u64 64) u176 176),Z4061⟩,⟨(R u73 Z656 73),Z1854,Z2789,(R u73 Z656 73)⟩,⟨Z917,Z2057,Z3117,Z917⟩,⟨Z1182,Z2258,Z3908,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u73 Z1267 73),(R (R Z2325 u111 111) u125 125),Z3944⟩,⟨Z529,Z1532,Z2594,Z4114⟩,⟨Z725,(R u98 Z1938 98),(R u128 Z2903 128),Z725⟩,⟨(R u82 Z1008 82),(R u34 Z2122 34),(R u63 Z3242 63),(R u82 Z1008 82)⟩⟩,⟨⟨Z318,(R u82 Z1331 82),Z2357,Z3972⟩,⟨Z597,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2679,Z4138⟩,⟨Z779,Z1985,(R u62 Z2966 62),Z779⟩,⟨(R (R Z1075 u69 69) u81 81),Z2180,Z3491,(R (R Z1075 u69 69) u81 81)⟩⟩,⟨⟨Z387,Z1394,(R u63 Z2396 63),Z4044⟩,⟨Z621,(R u98 Z1826 98),Z2745,Z621⟩,⟨Z814,Z2040,(R u63 Z3037 63),Z814⟩,⟨(R Z1153 u151 151),Z2229,Z3773,(R Z1153 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R Z1469 u157 157),Z2476,(R (R Z4068 u32 32) u96 96)⟩,⟨(R Z668 u69 69),(R Z1875 u33 33),(R (R Z2805 u114 114) u126 126),(R Z668 u69 69)⟩,⟨(R Z941 u17 17),Z2070,(R u63 (R u62 Z3127 62) 63),(R Z941 u17 17)⟩,⟨Z1211,Z2267,Z3914,Z1211⟩⟩⟩,⟨⟨⟨Z288,Z1274,Z2329,Z3950⟩,⟨(R u73 Z541 73),(R (R Z1550 u96 96) u126 126),(R Z2620 u179 179),Z4120⟩,⟨(R Z748 u143 143),(R u98 Z1948 98),(R Z2933 u185 185),(R Z748 u143 143)⟩,⟨Z1021,(R u98 Z2145 98),(R u63 Z3246 63),Z1021⟩⟩,⟨⟨Z336,(R Z1363 u155 155),Z2368,Z3978⟩,⟨Z604,Z1777,Z2692,Z4155⟩,⟨Z786,(R (R Z2005 u111 111) u119 119),Z3001,Z786⟩,⟨(R u82 Z1107 82),(R Z2195 u171 171),Z3560,(R u82 Z1107 82)⟩⟩,⟨⟨Z401,Z1424,(R u63 Z2402 63),Z4048⟩,⟨Z633,(R u98 Z1836 98),(R (R Z2750 u119 119) u125 125),Z633⟩,⟨(R Z826 u96 96),Z2044,(R (R Z3094 u64 64) u188 188),(R Z826 u96 96)⟩,⟨Z1158,Z2242,Z3866,Z1158⟩⟩,⟨⟨(R u73 Z486 73),Z1478,(R u128 Z2480 128),(R (R Z4074 u32 32) u96 96)⟩,⟨Z707,Z1886,(R u63 Z2815 63),Z707⟩,⟨Z961,Z2091,(R u63 Z3137 63),Z961⟩,⟨Z1218,Z2273,Z3923,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1235,(R Z2299 u173 173),Z3930⟩,⟨Z497,(R (R Z1496 u95 95) u125 125),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4104⟩,⟨Z718,(R (R Z1904 u69 69) u97 97),(R u63 Z2824 63),Z718⟩,⟨(R u18 Z971 18),(R u73 Z2100 73),(R (R (R u62 Z3200 62) u64 64) u190 190),(R u18 Z971 18)⟩⟩,⟨⟨Z300,(R u18 Z1306 18),(R u62 Z2335 62),Z3959⟩,⟨(R u73 Z550 73),(R u63 Z1571 63),(R (R Z2642 u119 119) u123 123),Z4128⟩,⟨(R Z772 u111 111),Z1962,Z2947,(R Z772 u111 111)⟩,⟨Z1051,(R u98 Z2158 98),(R u128 (R (R Z3316 u96 96) u126 126) 128),Z1051⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1370,(R Z2380 u126 126),Z4030⟩,⟨Z612,(R (R Z1795 u67 67) u97 97),Z2706,Z4163⟩,⟨(R Z803 u32 32),Z2019,(R u63 Z3024 63),(R Z803 u32 32)⟩,⟨(R u82 Z1115 82),(R Z2218 u111 111),Z3642,(R u82 Z1115 82)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1440,(R (R Z2456 u64 64) u176 176),Z4056⟩,⟨(R u73 Z650 73),(R u98 Z1841 98),(R Z2776 u50 50),(R u73 Z650 73)⟩,⟨(R u82 Z907 82),Z2053,(R u128 Z3114 128),(R u82 Z907 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2255,Z3902,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z185,Z1262,Z2311,Z3936⟩,⟨Z518,(R u62 Z1509 62),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4110⟩,⟨Z722,(R u98 Z1932 98),(R u128 Z2899 128),Z722⟩,⟨(R u82 Z999 82),(R u73 Z2109 73),(R u63 Z3239 63),(R u82 Z999 82)⟩⟩,⟨⟨Z314,(R u82 Z1325 82),(R u62 Z2343 62),Z3969⟩,⟨Z565,(R u98 Z1735 98),Z2652,Z4135⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1982 u167 167),(R Z2963 u125 125),(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2170,Z3327,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z384,(R Z1391 u123 123),(R u63 Z2390 63),Z4039⟩,⟨Z616,(R u34 Z1801 34),(R Z2726 u181 181),Z616⟩,⟨Z808,Z2028,(R u63 Z3031 63),Z808⟩,⟨Z1126,Z2223,Z3706,Z1126⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R Z1446 u96 96),(R u128 Z2473 128),Z4062⟩,⟨(R u73 Z657 73),Z1866,Z2795,(R u73 Z657 73)⟩,⟨Z922,Z2063,(R Z3121 u123 123),Z922⟩,⟨Z1189,Z2259,Z3909,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1268,(R (R Z2326 u111 111) u125 125),Z3945⟩,⟨Z530,Z1534,(R Z2615 u179 179),Z4115⟩,⟨Z726,(R u98 Z1942 98),(R Z2908 u119 119),Z726⟩,⟨(R u82 Z1009 82),(R u34 Z2128 34),(R u63 Z3243 63),(R u82 Z1009 82)⟩⟩,⟨⟨Z320,(R u82 Z1332 82),Z2359,Z3975⟩,⟨Z598,Z1746,Z2680,Z4139⟩,⟨Z781,Z1988,(R Z2989 u50 50),Z781⟩,⟨(R u18 Z1077 18),Z2186,Z3505,(R u18 Z1077 18)⟩⟩,⟨⟨Z392,Z1398,(R u63 Z2398 63),Z4045⟩,⟨Z622,(R u98 Z1827 98),(R (R Z2747 u119 119) u125 125),Z622⟩,⟨Z816,Z2041,Z3071,Z816⟩,⟨(R Z1154 u151 151),Z2230,Z3816,(R Z1154 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R Z1470 u157 157),(R u128 Z2477 128),(R (R Z4069 u32 32) u96 96)⟩,⟨Z671,(R Z1877 u33 33),(R u63 Z2808 63),Z671⟩,⟨Z948,Z2076,(R u63 (R u62 Z3128 62) 63),Z948⟩,⟨Z1212,Z2268,Z3916,Z1212⟩⟩⟩,⟨⟨⟨Z289,(R u73 Z1277 73),Z2330,Z3951⟩,⟨(R u73 Z542 73),(R (R Z1552 u96 96) u126 126),Z2623,Z4121⟩,⟨(R Z749 u143 143),(R u98 Z1949 98),(R Z2934 u185 185),(R Z749 u143 143)⟩,⟨Z1023,(R u98 Z2148 98),(R (R (R u63 Z3247 63) u64 64) u191 191),Z1023⟩⟩,⟨⟨Z346,(R Z1364 u155 155),Z2370,Z3979⟩,⟨Z606,Z1778,(R Z2695 u114 114),Z4156⟩,⟨Z788,(R (R Z2008 u111 111) u119 119),(R (R Z3016 u114 114) u126 126),Z788⟩,⟨(R u82 Z1108 82),(R Z2196 u171 171),Z3613,(R u82 Z1108 82)⟩⟩,⟨⟨Z402,Z1428,Z2435,(R (R Z4050 u32 32) u96 96)⟩,⟨Z634,(R u98 Z1837 98),(R (R Z2752 u119 119) u125 125),Z634⟩,⟨(R Z827 u96 96),Z2045,(R (R Z3096 u64 64) u188 188),(R Z827 u96 96)⟩,⟨Z1161,Z2250,Z3895,Z1161⟩⟩,⟨⟨(R u73 Z488 73),Z1481,(R u128 Z2481 128),(R (R Z4075 u32 32) u96 96)⟩,⟨Z709,Z1892,(R u63 Z2817 63),Z709⟩,⟨(R (R Z964 u67 67) u81 81),Z2093,(R u63 Z3138 63),(R (R Z964 u67 67) u81 81)⟩,⟨Z1224,Z2275,Z3924,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1248,(R Z2300 u173 173),Z3931⟩,⟨Z498,(R (R Z1497 u95 95) u125 125),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4105⟩,⟨Z719,(R u34 Z1906 34),(R u63 Z2826 63),Z719⟩,⟨(R u18 Z981 18),Z2102,(R (R (R u62 Z3201 62) u64 64) u190 190),(R u18 Z981 18)⟩⟩,⟨⟨Z308,(R u82 Z1316 82),(R u62 Z2337 62),Z3964⟩,⟨(R u73 Z551 73),(R u63 Z1572 63),(R (R Z2645 u119 119) u123 123),Z4129⟩,⟨(R (R Z773 u95 95) u111 111),Z1965,(R (R Z2959 u123 123) u125 125),(R (R Z773 u95 95) u111 111)⟩,⟨Z1053,(R u98 Z2160 98),Z3317,Z1053⟩⟩,⟨⟨Z353,Z1375,(R Z2381 u126 126),Z4034⟩,⟨Z613,(R (R Z1796 u67 67) u97 97),(R Z2721 u181 181),Z4165⟩,⟨Z804,Z2020,(R u63 Z3025 63),Z804⟩,⟨(R u82 Z1119 82),(R (R Z2219 u111 111) u123 123),Z3651,(R u82 Z1119 82)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R Z1442 u96 96),(R (R Z2458 u64 64) u176 176),Z4059⟩,⟨(R u73 Z651 73),Z1850,Z2782,(R u73 Z651 73)⟩,⟨(R u82 Z910 82),Z2055,(R u128 Z3115 128),(R u82 Z910 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2256,(R (R Z3903 u32 32) u96 96),(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u73 Z1264 73),Z2320,Z3938⟩,⟨Z519,(R u62 Z1510 62),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4111⟩,⟨Z723,(R u98 Z1936 98),(R u128 Z2900 128),Z723⟩,⟨(R u82 Z1000 82),(R Z2111 u97 97),(R u63 Z3240 63),(R u82 Z1000 82)⟩⟩,⟨⟨Z315,(R u82 Z1328 82),(R u62 Z2345 62),Z3970⟩,⟨(R Z588 u140 140),(R u98 Z1736 98),Z2653,Z4136⟩,⟨Z777,(R Z1983 u167 167),(R (R Z2964 u123 123) u125 125),Z777⟩,⟨(R (R Z1072 u69 69) u81 81),Z2174,Z3469,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z385,(R (R Z1392 u95 95) u123 123),(R u63 Z2392 63),Z4040⟩,⟨Z617,(R u34 Z1810 34),Z2733,Z617⟩,⟨Z810,Z2031,(R u63 Z3035 63),Z810⟩,⟨Z1129,Z2224,Z3756,Z1129⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1447,Z2474,Z4063⟩,⟨Z660,Z1867,(R (R Z2801 u114 114) u126 126),Z660⟩,⟨Z934,Z2064,(R u63 (R u62 Z3125 62) 63),Z934⟩,⟨Z1192,Z2262,Z3912,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u73 Z1271 73),(R Z2327 u125 125),(R (R Z3946 u32 32) u96 96)⟩,⟨Z531,(R (R Z1548 u96 96) u126 126),(R Z2616 u179 179),Z4118⟩,⟨Z735,(R u98 Z1943 98),Z2912,Z735⟩,⟨(R u82 Z1010 82),(R u34 Z2131 34),(R u63 Z3244 63),(R u82 Z1010 82)⟩⟩,⟨⟨Z334,Z1337,Z2362,Z3976⟩,⟨Z599,Z1763,Z2681,Z4153⟩,⟨Z782,Z1991,Z2994,Z782⟩,⟨(R u18 Z1087 18),(R Z2191 u171 171),Z3547,(R u18 Z1087 18)⟩⟩,⟨⟨Z399,Z1404,(R u63 Z2399 63),Z4046⟩,⟨Z628,(R u98 Z1828 98),(R (R Z2748 u119 119) u125 125),Z628⟩,⟨Z818,Z2042,(R (R Z3092 u64 64) u188 188),Z818⟩,⟨(R Z1155 u151 151),Z2231,Z3848,(R Z1155 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R Z1471 u157 157),(R u128 Z2478 128),(R (R Z4070 u32 32) u96 96)⟩,⟨Z701,Z1880,(R u63 Z2811 63),Z701⟩,⟨Z950,(R (R Z2088 u9 9) u33 33),(R u63 Z3135 63),Z950⟩,⟨Z1214,Z2270,Z3918,Z1214⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R u73 Z1280 73),Z2331,Z3952⟩,⟨Z544,(R u63 Z1566 63),Z2630,Z4122⟩,⟨(R Z750 u143 143),Z1955,(R Z2935 u185 185),(R Z750 u143 143)⟩,⟨Z1027,(R u98 Z2151 98),(R u128 (R u127 Z3295 127) 128),Z1027⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z1366 u155 155),(R Z2376 u126 126),(R (R Z4019 u32 32) u96 96)⟩,⟨Z607,Z1780,(R Z2697 u114 114),Z4158⟩,⟨Z790,(R (R Z2009 u111 111) u119 119),(R (R Z3017 u114 114) u126 126),Z790⟩,⟨(R u82 Z1109 82),Z2198,Z3632,(R u82 Z1109 82)⟩⟩,⟨⟨Z403,Z1429,Z2446,Z4053⟩,⟨(R u73 Z645 73),(R u98 Z1838 98),Z2753,(R u73 Z645 73)⟩,⟨(R Z829 u96 96),Z2046,(R u128 Z3109 128),(R Z829 u96 96)⟩,⟨Z1167,Z2252,Z3896,Z1167⟩⟩,⟨⟨(R u73 Z489 73),Z1490,(R Z2483 u111 111),(R (R Z4076 u32 32) u96 96)⟩,⟨Z713,(R (R Z1900 u69 69) u97 97),(R u63 Z2820 63),Z713⟩,⟨(R (R Z966 u67 67) u81 81),(R u73 Z2094 73),(R u63 Z3139 63),(R (R Z966 u67 67) u81 81)⟩,⟨Z1227,Z2276,(R (R Z3925 u32 32) u96 96),Z1227⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
