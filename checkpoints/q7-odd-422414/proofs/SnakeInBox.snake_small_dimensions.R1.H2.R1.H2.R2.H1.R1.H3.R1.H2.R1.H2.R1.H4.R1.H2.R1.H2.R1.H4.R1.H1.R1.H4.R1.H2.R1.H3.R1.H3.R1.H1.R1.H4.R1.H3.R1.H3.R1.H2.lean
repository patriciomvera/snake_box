import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2568015 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126454307012636) (lf 90119) (lf 90119)) (lf 88521357598865) (lf 127008023060679) (lf 7852679219)) (node (node (lf 86321394720907) (lf 138550948364346) (lf 86321394720907) (lf 86321394720907)) (lf 8560118009301034123400) (lf 123709085556881) (lf 139104597409980)) (node (lf 954862087250813074) (lf 133602945179827) (lf 66526963769417) (lf 3375425)) (node (lf 10537361547) (lf 4094124075) (lf 128108608643271) (lf 3506545))) (node (node (node (lf 4764803079) (lf 131951999451166) (lf 4764803079) (lf 4764803079)) (lf 1466531) (lf 14027399367) (lf 66528306159701)) (node (node (lf 43432789794823) (lf 16241279054) (lf 43432789794823) (lf 43432789794823)) (lf 4094042157) (lf 14295916691) (lf 3211529)) (node (lf 84023517438318590189256710) (lf 4094074901) (lf 136903762026649) (lf 3244363)) (node (lf 88521223397525) (lf 1548349) (lf 132506789404841) (lf 3277179))) (node (node (node (lf 7305658333200028598407) (lf 15435874339) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6912548903) (lf 1663115) (lf 9150688575524852891828)) (node (node (lf 114908697059469) (lf 136354475212896) (lf 114908697059469) (lf 114908697059469)) (lf 3288653839) (lf 14295916693) (lf 3473695)) (node (lf 7896026205551489900690) (lf 1396146674501730326) (lf 53332555767837) (lf 3539287)) (node (lf 10551681742394114621454) (lf 139100905971869) (lf 15839543466) (lf 123154966773776))) (node (node (node (lf 1812062219) (lf 15369420854) (lf 1812062219) (lf 1812062219)) (lf 7046766631) (lf 1504246261309063238) (lf 136904768684216)) (node (node (lf 5570256915) (lf 133057014022256) (lf 5570256915) (lf 5570256915)) (lf 7583703081) (lf 972895731106496662) (lf 3457327)) (node (lf 7969822186296669536392) (lf 3825639449) (lf 13060808269526108487714) (lf 3359079)) (node (lf 18144022437905) (lf 811075) (lf 9298240007367613317292) (lf 123155503644696)))) (node (node (node (node (lf 9518817198302440800262) (lf 138548935098396) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863938201) (lf 117661167575174) (lf 63228563054643)) (node (node (lf 112711552868493) (lf 827459) (lf 112711552868493) (lf 112711552868493)) (lf 3959775243) (lf 132505178546321) (lf 3162371)) (node (lf 30238247673875) (lf 133602945163411) (lf 103972048137830297449857048) (lf 3522881)) (node (lf 12550660251) (lf 3959775259) (lf 127008761233574) (lf 3342709))) (node (node (node (lf 2617434119) (lf 12214255651) (lf 2617434119) (lf 2617434119)) (lf 1384611) (lf 14564335817) (lf 112434676543674628493180980)) (node (node (lf 87420906365067) (lf 14362124374) (lf 87420906365067) (lf 87420906365067)) (lf 7315365933) (lf 16309182611) (lf 3490065)) (node (lf 87421443301511) (lf 12148170901) (lf 136903761928345) (lf 3440975)) (node (lf 103914386186381) (lf 8389107771) (lf 136905372803241) (lf 3391869))) (node (node (node (lf 92918464454791) (lf 16241279011) (lf 92918464454791) (lf 92918464454791)) (lf 6912532487) (lf 7315497035) (lf 66528305946681)) (node (node (lf 7674566190327676371080) (lf 16107044965) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 166029477330958) (lf 1098997070630109332) (lf 3195173)) (node (lf 1253401) (lf 101717107957911) (lf 12839492372788570325020) (lf 3318163)) (node (lf 1288046537603203086) (lf 1532063) (lf 68727060930637) (lf 133050571571216))) (node (node (node (lf 5033385995) (lf 136351656640566) (lf 5033385995) (lf 5033385995)) (lf 3825541129) (lf 1712209) (lf 942139)) (node (node (lf 14161191059) (lf 138554706460786) (lf 14161191059) (lf 14161191059)) (lf 97318323159184) (lf 118211594469526) (lf 3277107)) (node (lf 17044376608787) (lf 94300641405253634983526424) (lf 860261) (lf 3539303)) (node (lf 53328528793617) (lf 1745097) (lf 1657386792527921200) (lf 131951596797976)))) (node (node (node (node (lf 1204363) (lf 102265185058846) (lf 1204363) (lf 1204363)) (lf 1008894837821505688) (lf 5973286983) (lf 133605898215603)) (node (node (lf 1171471) (lf 16643981379) (lf 1171471) (lf 1171471)) (lf 11611234443) (lf 1080978823225868432) (lf 3285391)) (node (lf 47832447000599) (lf 8929061900174174208146) (lf 123709622509769) (lf 3227973)) (node (lf 1286173) (lf 12685107355) (lf 66527500754985) (lf 3449251))) (node (node (node (lf 11208302727) (lf 548899) (lf 11208302727) (lf 11208302727)) (lf 1482921) (lf 14564270217) (lf 139104664576213)) (node (node (lf 86871083442310) (lf 133055269191766) (lf 86871083442310) (lf 86871083442310)) (lf 15906218155) (lf 6241820755) (lf 3522841)) (node (lf 118207768879239) (lf 16443187381) (lf 9150593986187708924056) (lf 3244369)) (node (lf 846764701413228684) (lf 8389107757) (lf 8855486620552901755048) (lf 85771570872336))) (node (node (node (lf 110512261111943) (lf 16912449571) (lf 110512261111943) (lf 110512261111943)) (lf 127004935774343) (lf 7315628109) (lf 1693419988130136120)) (node (node (lf 7674638256168252833928) (lf 16643981413) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7583703085) (lf 1540279456911474758) (lf 3326245)) (node (lf 84628054252200188107210760) (lf 1515577) (lf 1585320401323032608) (lf 3490145)) (node (lf 10671579287) (lf 3825606689) (lf 16175177933) (lf 86871619387416))) (node (node (node (lf 11476770955) (lf 117660227125306) (lf 11476770955) (lf 11476770955)) (lf 11342766217) (lf 62128917192783) (lf 8389566525)) (node (lf 12013756563) (lf 1466419) (lf 53332287348809) (lf 3424567)) (node (lf 32437673615371) (lf 136901614297257) (lf 1908965) (lf 3342697)) (node (lf 2214830097) (lf 1876181) (lf 132507057660081) (lf 86871887822876)))) (node (node (node (node (lf 1105927) (lf 123155906297886) (lf 1105927) (lf 1105927)) (lf 417827) (lf 7047094345) (lf 1099011914909499570)) (node (node (lf 2080497675) (lf 827470) (lf 2080497675) (lf 2080497675)) (lf 3288703019) (lf 14430150867) (lf 3449251)) (node (lf 30238650327047) (lf 7852171315) (lf 119311441666201) (lf 3162439)) (node (lf 51131384569883) (lf 12550824091) (lf 108807751456828358694338600) (lf 3162491))) (node (node (node (lf 13355835527) (lf 14362001443) (lf 13355835527) (lf 13355835527)) (lf 1876149) (lf 43435877294091) (lf 139104933028021)) (node (node (lf 82208726765350394861289480) (lf 15369764960) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12684992653) (lf 7852499029) (lf 3391773)) (node (lf 118208171532423) (lf 1499191) (lf 1654938) (lf 3359063)) (node (lf 18144022454295) (lf 139100906021045) (lf 15906660523) (lf 102264245534736))) (node (node (node (lf 110512261243017) (lf 12214452278) (lf 110512261243017) (lf 110512261243017)) (lf 1035920284480454790) (lf 15906513101) (lf 136904835801273)) (node (node (lf 1812127763) (lf 131956831289446) (lf 1812127763) (lf 1812127763)) (lf 925745) (lf 119311441748167) (lf 3244331)) (node (lf 119309428007061) (lf 3825655833) (lf 15101264032) (lf 3228003)) (node (lf 18144022470681) (lf 175925618933792) (lf 15906480301) (lf 102264782405656))) (node (node (node (lf 13624270987) (lf 126456320278586) (lf 13624270987) (lf 13624270987)) (lf 15637815465) (lf 62128917192777) (lf 68727329366077)) (node (lf 86321931657363) (lf 63225878470707) (lf 66526426882073) (lf 3211577)) (node (lf 10671595675) (lf 833265998702641304) (lf 1612345848116297798) (lf 3375473)) (node (lf 6509830169) (lf 56630687899719) (lf 132506722107568) (lf 10469621788))))) (node (node (node (node (node (lf 155659) (lf 131951865233436) (lf 155659) (lf 155659)) (lf 123705863954585) (lf 118210990497927) (lf 64329148424243)) (node (node (lf 112711552835723) (lf 639043) (lf 112711552835723) (lf 112711552835723)) (lf 1400875) (lf 132505178579089) (lf 16980541628)) (node (lf 954862087519248530) (lf 102816485367955) (lf 53332287234073) (lf 3440961)) (node (lf 12550643867) (lf 4094124059) (lf 127558852821190) (lf 3539313))) (node (node (node (lf 1543626759) (lf 133051511095326) (lf 1543626759) (lf 1543626759)) (lf 1859747) (lf 14564270279) (lf 68727597867061)) (node (node (lf 5301723143) (lf 16643981390) (lf 5301723143) (lf 5301723143)) (lf 3288702989) (lf 16309215443) (lf 3326217)) (node (lf 87421443301523) (lf 7852236853) (lf 136904298930377) (lf 3293515)) (node (lf 103914654638235) (lf 4094124085) (lf 136904835915977) (lf 3309947))) (node (node (node (lf 9740205152083120300038) (lf 15436374118) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 56628540153895) (lf 1679437) (lf 9298262528114529304756)) (node (node (lf 114909770817679) (lf 138553498501216) (lf 114909770817679) (lf 114909770817679)) (lf 2886000655) (lf 16443449557) (lf 3490079)) (node (lf 7896026202252887867526) (lf 1396146124410372118) (lf 68725987057741) (lf 3277145)) (node (lf 1288047087694594070) (lf 139100905906333) (lf 15839346858) (lf 15369109520))) (node (node (node (lf 2885804043) (lf 126456051843126) (lf 2885804043) (lf 2885804043)) (lf 3825606697) (lf 1504246261309063182) (lf 1121530463204868280)) (node (node (lf 5570453523) (lf 136355548954736) (lf 5570453523) (lf 5570453523)) (lf 7583703057) (lf 118761685926038) (lf 3506479)) (node (lf 7969822190145161576584) (lf 8120639541) (lf 16309346531) (lf 3424615)) (node (lf 2214846489) (lf 696397) (lf 1974385) (lf 10201374744)))) (node (node (node (node (lf 1138823) (lf 10603487262) (lf 1138823) (lf 1138823)) (lf 123705863938193) (lf 126457260597382) (lf 134706483716307)) (node (node (lf 112711552966797) (lf 15435874371) (lf 112711552966797) (lf 112711552966797)) (lf 10994520700901422022666) (lf 132506252353681) (lf 3187075)) (node (lf 30238650343447) (lf 133603213598867) (lf 123709622509781) (lf 3547567)) (node (lf 12550627475) (lf 11584825526706189451290) (lf 1908841) (lf 3252619))) (node (node (node (lf 4764917767) (lf 12215148598) (lf 4764917767) (lf 4764917767)) (lf 1417379) (lf 15638077641) (lf 139104933028083)) (node (node (lf 87420906365063) (lf 15369683030) (lf 87420906365063) (lf 87420906365063)) (lf 11879686315) (lf 1089988771796639890) (lf 3522833)) (node (lf 100615985504407) (lf 16443154611) (lf 9150593986187843240136) (lf 3457359)) (node (lf 6936696433977169445004) (lf 4094074909) (lf 132506789159081) (lf 3416479))) (node (node (node (lf 110510650499207) (lf 16241680498) (lf 110510650499207) (lf 110510650499207)) (lf 56628540137479) (lf 6241787981) (lf 66527500640313)) (node (node (lf 7674638247921714299016) (lf 16108003440) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 166029074677774) (lf 1761367) (lf 3227941)) (node (lf 48930482233367) (lf 12416639143) (lf 1843297) (lf 3375457)) (node (lf 88521357615247) (lf 1499295) (lf 68727060930605) (lf 136349106503696))) (node (node (node (lf 5033517067) (lf 138550679928886) (lf 5033517067) (lf 5033517067)) (lf 7046897705) (lf 53331750412365) (lf 207816020082746)) (node (node (lf 10403111059) (lf 138555109113976) (lf 10403111059) (lf 10403111059)) (lf 131953275011240) (lf 1777753) (lf 3309875)) (node (lf 17044376608779) (lf 101717107974297) (lf 893029) (lf 3178857)) (node (lf 6509830175) (lf 1876169) (lf 1657386792527724592) (lf 133051108442136)))) (node (node (node (node (lf 1335435) (lf 10603749406) (lf 1335435) (lf 1335435)) (lf 1008894837821505680) (lf 7047028807) (lf 134156727894226)) (node (node (lf 2080514063) (lf 16912449603) (lf 2080514063) (lf 2080514063)) (lf 12550758539) (lf 1728595) (lf 3293443)) (node (lf 30238650327059) (lf 1482805) (lf 136904298930391) (lf 3260741)) (node (lf 33537051025429) (lf 103916399648923) (lf 66528037642313) (lf 3473785))) (node (node (node (lf 13355786375) (lf 1335363) (lf 13355786375) (lf 13355786375)) (lf 1876137) (lf 15638012041) (lf 139104664576181)) (node (node (lf 86871016292486) (lf 136353804124246) (lf 86871016292486) (lf 86871016292486)) (lf 12685025453) (lf 7852433491) (lf 3162395)) (node (lf 118209782161559) (lf 12685058197) (lf 14161633435) (lf 3162451)) (node (lf 846763051944411276) (lf 8389107741) (lf 9150634525732254580904) (lf 86871082516496))) (node (node (node (lf 92919001391241) (lf 16912769148) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298439) (lf 14027432139) (lf 1693419987324829752)) (node (node (lf 1204243) (lf 16644874360) (lf 1204243) (lf 1204243)) (lf 401449) (lf 1540279456911474710) (lf 3162407)) (node (lf 101715094462613) (lf 3825655861) (lf 1585320401054597152) (lf 3514795)) (node (lf 10671579279) (lf 175925887434800) (lf 16175177901) (lf 10200834072))) (node (node (node (lf 13624254603) (lf 123157785346106) (lf 13624254603) (lf 13624254603)) (lf 15637749927) (lf 53331750412305) (lf 8389501021)) (node (lf 14161240211) (lf 32439284441139) (lf 66526963769431) (lf 3473719)) (node (lf 10404224881745549475850) (lf 136901614297241) (lf 1941733) (lf 3244397)) (node (lf 53328528777233) (lf 125358554317000) (lf 132506990739664) (lf 10940022812)))) (node (node (node (node (lf 1006706695) (lf 10604027934) (lf 1006706695) (lf 1006706695)) (lf 811043) (lf 7047159881) (lf 133605831098546)) (node (node (lf 43432789794827) (lf 1876046) (lf 43432789794827) (lf 43432789794827)) (lf 4094009387) (lf 133605092925651) (lf 3482023)) (node (lf 47830836371463) (lf 4094107701) (lf 136903762043033) (lf 3211591)) (node (lf 51131384569877) (lf 12550758555) (lf 108807751488355205353373736) (lf 3187075))) (node (node (node (lf 11208417415) (lf 14362632278) (lf 11208417415) (lf 11208417415)) (lf 1026919682631073954) (lf 1486229663507824650) (lf 136905641074869)) (node (node (lf 82209907429036952849072140) (lf 126458870415456) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906349229) (lf 7852433429) (lf 3359007)) (node (lf 118209782210711) (lf 31339772698647) (lf 14094516378) (lf 3424599)) (node (lf 18144022454287) (lf 103916399599773) (lf 15906463915) (lf 9664225296))) (node (node (node (lf 900812294115631238) (lf 117659958689846) (lf 900812294115631238) (lf 900812294115631238)) (lf 1384489) (lf 14027432077) (lf 136905574121688)) (node (node (lf 3422740499) (lf 133056342933606) (lf 3422740499) (lf 3422740499)) (lf 7583703057) (lf 119311441748119) (lf 3309867)) (node (lf 6789122479188201341064) (lf 8120639543) (lf 15101198496) (lf 3260771)) (node (lf 18144022470673) (lf 581699) (lf 139104396091597) (lf 10201096216))) (node (node (node (lf 11476885643) (lf 131953878499386) (lf 11476885643) (lf 11476885643)) (lf 12416524425) (lf 62128917192721) (lf 14020088509751603462204)) (node (lf 117108257235091) (lf 63225610002451) (lf 66526963769429) (lf 3359035)) (node (lf 102814874558611) (lf 1116994424628740264) (lf 1612345848116297766) (lf 3441009)) (node (lf 6509830161) (lf 56630687948871) (lf 1085497268139327664) (lf 117658213859356))))) (node (node (node (node (node (lf 548875) (lf 133051376877596) (lf 548875) (lf 548875)) (lf 123705863954577) (lf 127007083520135) (lf 7718330419)) (node (node (lf 95118293082253) (lf 14362001475) (lf 95118293082253) (lf 95118293082253)) (lf 3959791659) (lf 132506252353737) (lf 16980476092)) (node (lf 1237015) (lf 133603213615283) (lf 66526963769369) (lf 3473729)) (node (lf 10671579283) (lf 3959840811) (lf 127558852821158) (lf 3178869))) (node (node (node (lf 2617368583) (lf 136350046027806) (lf 2617368583) (lf 2617368583)) (lf 368681) (lf 15638012103) (lf 66528305913909)) (node (node (lf 5301854223) (lf 16912449614) (lf 5301854223) (lf 5301854223)) (lf 7315267629) (lf 14430134419) (lf 3211535)) (node (lf 100615582834835) (lf 12416622771) (lf 123709622395033) (lf 3342667)) (node (lf 86322065875085) (lf 4094124077) (lf 136904835915945) (lf 3342715))) (node (node (node (lf 9740205152083657170950) (lf 16107044899) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3691307015) (lf 5436448843) (lf 9298276040562678857908)) (node (node (lf 97317584773261) (lf 15435874405) (lf 97317584773261) (lf 97317584773261)) (lf 166029477363750) (lf 14564368533) (lf 3522847)) (node (lf 7896026205551489900678) (lf 12416639155) (lf 53332555702301) (lf 3293529)) (node (lf 1288047087694594062) (lf 851282596235411612) (lf 15168258218) (lf 126453501706256))) (node (node (node (lf 5033287691) (lf 131953610063926) (lf 5033287691) (lf 5033287691)) (lf 3288670217) (lf 1504246261309030414) (lf 1024115)) (node (node (lf 10134659219) (lf 138554572243056) (lf 10134659219) (lf 10134659219)) (lf 132503030833297) (lf 972895731106496662) (lf 3522863)) (node (lf 7969822190145161560200) (lf 8120639529) (lf 1089997568963535010) (lf 3457383)) (node (lf 53328528793625) (lf 11953940565911115726914) (lf 62129454063665) (lf 15369175064)))) (node (node (node (node (lf 1204359) (lf 10940039198) (lf 1204359) (lf 1204359)) (lf 123705863905425) (lf 126458200121478) (lf 134706483716275)) (node (node (lf 918828891648401546) (lf 16107044931) (lf 918828891648401546) (lf 918828891648401546)) (lf 102815948431499) (lf 1080987069898653896) (lf 3195139)) (node (lf 47830836387863) (lf 6863008549520194945170) (lf 136903762043093) (lf 3178821)) (node (lf 12550627467) (lf 12685107379) (lf 66528037642343) (lf 3375481))) (node (node (node (lf 9597689991) (lf 12482723875) (lf 9597689991) (lf 9597689991)) (lf 1482915) (lf 14027399305) (lf 136905641320661)) (node (node (lf 79174434898054) (lf 126458199326806) (lf 79174434898054) (lf 79174434898054)) (lf 12684992683) (lf 1744981) (lf 3162391)) (node (lf 118208171548823) (lf 12685090997) (lf 8265118743802991411352) (lf 3490127)) (node (lf 720662262378037388) (lf 8389107765) (lf 136904835670185) (lf 3383707))) (node (node (node (lf 92919001325703) (lf 16643981347) (lf 92919001325703) (lf 92919001325703)) (lf 88859811120682653817520134) (lf 7315529805) (lf 1693419988130267224)) (node (node (lf 7674638256168252850316) (lf 16241279077) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 48934106488855) (lf 3260709)) (node (lf 48929945346057) (lf 12416639127) (lf 1585320401323098192) (lf 3440993)) (node (lf 10805829787) (lf 12483739806) (lf 13429788191944442740780) (lf 138548129792016))) (node (node (node (lf 9597722763) (lf 12482797626) (lf 9597722763) (lf 9597722763)) (lf 11879653543) (lf 62127843434573) (lf 2072701)) (node (lf 12013723795) (lf 131953275011216) (lf 53332287348821) (lf 3326259)) (node (lf 32437673631771) (lf 136901614297269) (lf 958565) (lf 3211625)) (node (lf 2214830105) (lf 1745101) (lf 1657386792259289136) (lf 136349643374616)))) (node (node (node (node (lf 1335443) (lf 10603839518) (lf 1335443) (lf 1335443)) (lf 319523) (lf 4899528713) (lf 134156727894194)) (node (node (lf 43432789811215) (lf 14362001486) (lf 43432789811215) (lf 43432789811215)) (lf 837764100167843978) (lf 47834460741651) (lf 3326211)) (node (lf 47830836371475) (lf 3825639475) (lf 123709622509721) (lf 3293509)) (node (lf 33537051025421) (lf 103916399583387) (lf 66528037642281) (lf 3506553))) (node (node (node (lf 10134610055) (lf 639011) (lf 10134610055) (lf 10134610055)) (lf 1482925) (lf 8560262142083443769480) (lf 134706483601589)) (node (node (lf 1187857) (lf 138552827412566) (lf 1187857) (lf 1187857)) (lf 11879686285) (lf 6241853525) (lf 3244315)) (node (lf 118208171532435) (lf 16443220149) (lf 1720522) (lf 3293523)) (node (lf 846764701413179532) (lf 95509714816837451367415836) (lf 9150666052578913616040) (lf 10939924496))) (node (node (node (lf 110511187435657) (lf 102266795671606) (lf 110511187435657) (lf 110511187435657)) (lf 819747502366670982) (lf 15906480331) (lf 136905641238745)) (node (node (lf 1812111379) (lf 16912449637) (lf 1812111379) (lf 1812111379)) (lf 7583703081) (lf 1540279456911376406) (lf 3326247)) (node (lf 119307817394325) (lf 66524279136309) (lf 15101264080) (lf 3539297)) (node (lf 720663361889681550) (lf 175925887434784) (lf 16980484301) (lf 10939990040))) (node (node (node (lf 10403045515) (lf 12483076154) (lf 10403045515) (lf 10403045515)) (lf 12416589993) (lf 62127843434513) (lf 8389500989)) (node (lf 14161436819) (lf 63225610018867) (lf 53332287348761) (lf 3506487)) (node (lf 87421711769747) (lf 136901614280857) (lf 2007269) (lf 3309933)) (node (lf 6509830173) (lf 1630279) (lf 132506990739632) (lf 100066027552796)))) (node (node (node (node (lf 1543577607) (lf 15369224222) (lf 1543577607) (lf 1543577607)) (lf 1368227) (lf 5973286921) (lf 2007157)) (node (node (lf 5301723147) (lf 15435874382) (lf 5301723147) (lf 5301723147)) (lf 3020251149) (lf 118211795902611) (lf 3514795)) (node (lf 47832447049751) (lf 3825639445) (lf 136904298930389) (lf 3342663)) (node (lf 85837127663781805736280084) (lf 102816351084699) (lf 136905372803303) (lf 3219847))) (node (node (node (lf 13355901063) (lf 15033172003) (lf 13355901063) (lf 13355901063)) (lf 1368103) (lf 1679563) (lf 139104664330421)) (node (node (lf 82209907429036952849072136) (lf 131956428636256) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906218125) (lf 14564368595) (lf 3408159)) (node (lf 118209782145159) (lf 1396146674501828646) (lf 14094516378) (lf 3473751)) (node (lf 18144022421519) (lf 139100906021037) (lf 15235375275) (lf 9664315408))) (node (node (node (lf 1138699) (lf 123157516910646) (lf 1138699) (lf 1138699)) (lf 3825541159) (lf 15906480269) (lf 136905574121656)) (node (node (lf 5570224147) (lf 136354877866086) (lf 5570224147) (lf 5570224147)) (lf 7583703085) (lf 118211661586583) (lf 3359023)) (node (lf 7969714099905612644488) (lf 66524279136297) (lf 123709555343520) (lf 3309923)) (node (lf 2214846493) (lf 614467) (lf 139104396091565) (lf 10201186328))) (node (node (node (lf 13624369291) (lf 133053390143546) (lf 13624369291) (lf 13624369291)) (lf 15637881001) (lf 101553310987325458780586000) (lf 139104664527037)) (node (lf 99516339658901) (lf 92487031301390908245950482) (lf 53332287332377) (lf 3277117)) (node (lf 10537361555) (lf 1531963) (lf 1612345848116068390) (lf 3457393)) (node (lf 88521357631633) (lf 98530627489893313900199942) (lf 1990771) (lf 123155772080156))))) (node (node (node (node (node (lf 548883) (lf 136349911810076) (lf 548883) (lf 548883)) (lf 88521223381137) (lf 127008023044231) (lf 7718199347)) (node (node (lf 112710479126669) (lf 15033172035) (lf 112710479126669) (lf 112710479126669)) (lf 3020251147) (lf 123709085524113) (lf 139104597409980)) (node (lf 17044108140563) (lf 133603213631667) (lf 103972048106303450790821912) (lf 3506497)) (node (lf 10671579275) (lf 3959840795) (lf 127558852591782) (lf 3309941))) (node (node (node (lf 4764852231) (lf 138549069316126) (lf 4764852231) (lf 4764852231)) (lf 10773348927599370633250) (lf 13490512009) (lf 112434528969722038816768052)) (node (node (lf 81605370651179753903570950) (lf 123159664394326) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 4094009357) (lf 133605092909203) (lf 3457297)) (node (lf 118207768879251) (lf 12685058227) (lf 136904298930329) (lf 3359055)) (node (lf 103914386186389) (lf 4094124061) (lf 136905372803273) (lf 3375485))) (node (node (node (lf 84122371432583) (lf 16107462768) (lf 84122371432583) (lf 84122371432583)) (lf 6912663591) (lf 6241755211) (lf 2039929)) (node (node (lf 6493974569610265067656) (lf 15436914790) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 166029477363726) (lf 16443416725) (lf 3178789)) (node (lf 7896026205551422750854) (lf 101717107957927) (lf 68725987057693) (lf 3244381)) (node (lf 1288047087694561294) (lf 1532087) (lf 1941613) (lf 131951059927056))) (node (node (node (lf 2885902347) (lf 133053121708086) (lf 2885902347) (lf 2885902347)) (lf 7046832169) (lf 1504245711217672206) (lf 1024059)) (node (node (lf 10403094675) (lf 136355683172466) (lf 10403094675) (lf 10403094675)) (lf 132503030800529) (lf 118761685827734) (lf 3162419)) (node (lf 1269787) (lf 8120639513) (lf 827491) (lf 3506535)) (node (lf 2214846481) (lf 1679561) (lf 1657386792527921232) (lf 126454038577176)))) (node (node (node (node (lf 1335431) (lf 100066161770526) (lf 1335431) (lf 1335431)) (lf 725166411895472272) (lf 1646665) (lf 134706483585203)) (node (node (lf 918828892453707914) (lf 16241279043) (lf 918828892453707914) (lf 918828892453707914)) (lf 12550774955) (lf 1008921229187940496) (lf 3227907)) (node (lf 30238247673863) (lf 8929043885775664726162) (lf 119311441764505) (lf 3195205)) (node (lf 6862900449933387776138) (lf 12685107371) (lf 66527500755017) (lf 3424633))) (node (node (node (lf 10134560903) (lf 12483584058) (lf 10134560903) (lf 10134560903)) (lf 1417385) (lf 15638143177) (lf 136905641320629)) (node (node (lf 86871083442314) (lf 131955757547606) (lf 86871083442314) (lf 86871083442314)) (lf 11611234445) (lf 5973385299) (lf 3424537)) (node (lf 100615582834823) (lf 12416622741) (lf 9150562459341049888920) (lf 3539279)) (node (lf 846764701413228692) (lf 4094009373) (lf 9150666052579048063144) (lf 83572547584016))) (node (node (node (lf 110511187370119) (lf 16644333688) (lf 110511187370119) (lf 110511187370119)) (lf 127005875314855) (lf 5436448781) (lf 1693419988130267192)) (node (node (lf 7674638256168252850312) (lf 16242221170) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 401453) (lf 47834326425623) (lf 3309861)) (node (lf 84628054252200188107210772) (lf 828762948696850582) (lf 1585320401323098144) (lf 3473761)) (node (lf 10805829775) (lf 4094107697) (lf 16980517101) (lf 85772107743256))) (node (node (node (lf 10403029131) (lf 12482887738) (lf 10403029131) (lf 10403029131)) (lf 12416524455) (lf 53331750412361) (lf 8389566557)) (node (lf 14161207443) (lf 131953274978448) (lf 66526426882133) (lf 3359031)) (node (lf 32437673615379) (lf 101717107875993) (lf 1876195) (lf 3309929)) (node (lf 53328528777241) (lf 1876173) (lf 132507057856689) (lf 138548666662936)))) (node (node (node (node (lf 89070240874630) (lf 117658348077086) (lf 89070240874630) (lf 89070240874630)) (lf 352291) (lf 5973352521) (lf 134156727763122)) (node (node (lf 5301739535) (lf 15033172046) (lf 5301739535) (lf 5301739535)) (lf 1417261) (lf 12470512450370236071954) (lf 3350935)) (node (lf 47832446984211) (lf 4094074931) (lf 136903762043081) (lf 3342661)) (node (lf 51129237069837) (lf 12550824107) (lf 108807456308923179341512744) (lf 3539321))) (node (node (node (lf 11208351879) (lf 1335374) (lf 11208351879) (lf 11208351879)) (lf 1876141) (lf 1663051) (lf 139104933028053)) (node (node (lf 44532435656719) (lf 15033213024) (lf 44532435656719) (lf 44532435656719)) (lf 15906250925) (lf 5973385237) (lf 3326235)) (node (lf 118209782145171) (lf 16443154581) (lf 1720474) (lf 3342675)) (node (lf 1302559) (lf 103916399665309) (lf 15906660555) (lf 100065222246416))) (node (node (node (lf 110512261177481) (lf 12214362166) (lf 110512261177481) (lf 110512261177481)) (lf 1035927981128999074) (lf 13758980237) (lf 136905641107641)) (node (node (lf 3422724115) (lf 16913309820) (lf 3422724115) (lf 3422724115)) (lf 401425) (lf 1540278906820018198) (lf 3162411)) (node (lf 119307280490633) (lf 3825655849) (lf 123709555343520) (lf 3162467)) (node (lf 1318945) (lf 175925887369248) (lf 16980484269) (lf 100065759117336))) (node (node (node (lf 11476787339) (lf 15369453626) (lf 11476787339) (lf 11476787339)) (lf 11879653513) (lf 62128917192781) (lf 8389369917)) (node (lf 7748434236364146507923) (lf 32439284424723) (lf 66526426882121) (lf 3522871)) (node (lf 87421711769739) (lf 136901614182553) (lf 1892455) (lf 3285391)) (node (lf 2214797329) (lf 47834058006599) (lf 132506990543024) (lf 102265050841116)))) (node (node (node (node (lf 2617319431) (lf 126454441230366) (lf 2617319431) (lf 2617319431)) (lf 1400995) (lf 7047028745) (lf 68727597867123)) (node (node (lf 2080497671) (lf 16107044942) (lf 2080497671) (lf 2080497671)) (lf 7315234859) (lf 16309199059) (lf 3547567)) (node (lf 47832446984199) (lf 7852204085) (lf 123709622493337) (lf 3162443)) (node (lf 85837127663781805736280076) (lf 846779546229620890) (lf 132506789404873) (lf 3244411))) (node (node (node (lf 13356032135) (lf 15033720928) (lf 13356032135) (lf 13356032135)) (lf 3691323431) (lf 13758980235) (lf 9298276040563618513076)) (node (node (lf 97316511015053) (lf 133055940280416) (lf 97316511015053) (lf 97316511015053)) (lf 8707709976289488486540) (lf 16443416787) (lf 3440927)) (node (lf 6715326495144419672198) (lf 1396146674501828630) (lf 68725987057749) (lf 3490135)) (node (lf 17044242358287) (lf 139100906021021) (lf 15839543498) (lf 117657408552976))) (node (node (node (lf 1812045835) (lf 12214640694) (lf 1812045835) (lf 1812045835)) (lf 2751782921) (lf 1062963875027697804) (lf 136905573990584)) (node (node (lf 3422773267) (lf 138553901154406) (lf 3422773267) (lf 3422773267)) (lf 3288670225) (lf 118761685926086) (lf 3440943)) (node (lf 7969822190145161576596) (lf 66524279136281) (lf 1859683) (lf 3342691)) (node (lf 53328528793629) (lf 680003) (lf 132507057627309) (lf 117657945423896))) (node (node (node (lf 13624500363) (lf 136351925076026) (lf 13624500363) (lf 13624500363)) (lf 15637749897) (lf 132506252353741) (lf 16980541676)) (node (lf 117108525703317) (lf 92487031319405306755432466) (lf 66526426865689) (lf 3350935)) (node (lf 102814874558603) (lf 4094124083) (lf 1612345298024710182) (lf 3482023)) (node (lf 123705863954589) (lf 98531217821732469624815622) (lf 7852679267) (lf 15369207836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1732476c4a309bd 0x11c423048ef8ad6 0x23ce21483f291e3 0x1d8247ac093058d) (w 0x23de38087618f5a 0x1c0435dc7ad0d75 0x1b7a47dc1c311f3 0x23fe3b188fd8f22)) (q (w 0x240645d858d1181 0x1e4a481c7ad0e01 0x1e4e3b2864f0d36 0x1afa384c69f0e11) (w 0x1c1a482c7630f22 0x241e36183d90d3a 0x1c0c484c7910f1d 0xf64486c64f1217))) (q (q (w 0x1e3c3c8877a921f 0x244e21485309223 0xfca48ac5630b05 0x1eb436e49178a32) (w 0x71c35d878c9233 0x1e3c3c8874c9237 0x247e3288553123b 0x1932490c1eb0aa5)) (q (w 0x1aec3a549238b1a 0x1e32493c1c7124b 0x1e3c32849298f5a 0x2424491478f8d32) (w 0x24b63d6874a9257 0x1bea497c7610f19 0x1d2436746fb8f5a 0xf94498c2270e2a)))) (q (q (q (w 0x24d634d87649267 0x1bba36ec9030db9 0x9cc2da49299252 0x24e62518534926f) (w 0x1de2479c45311e5 0x1a7c362493b8f5a 0x24f63c587728d8b 0x24fe11385cd0d96)) (q (w 0xf942e6893d0e21 0x1aa63a986a88b9b 0x91c162493d8f02 0x250e48c87789283) (w 0x1b024a2c2d907b1 0x200a4a3c6e10efe 0x4c42734949874e 0x7ac0f387c09297))) (q (q (w 0x154c32585ec929b 0x1c043a5877907b2 0x8841858016929f 0x1b9e3cd86e692a3) (w 0xf4a4a9c35b0679 0xb6416286dd0752 0xb542ca85e892ab 0x108421484e685ab)) (q (w 0x256648885e892af 0x71a4adc9470389 0xc324aec1e50216 0xac4340495f864a) (w 0x1bec3804961855a 0x258e2e785f28df7 0x15642ad84bd11e5 0x1c424b2c5390a6e))))) (q (q (q (q (w 0x146c33049678f16 0x25ae315861692d3 0x71a4b6c5cf0b7d 0x5a4b7c3d711f2) (w 0xdbc0ad49719076 0x25d63a9875092e7 0x25e62a889778e0e 0x1cb24bdc77f0e55)) (q (w 0x25f6371872d8ea6 0x154234cc6990de1 0x60400b497f924a 0x26060c1882f02fa) (w 0x5a4c1c853002d 0x20bc00b483f907e 0x245e2878916905f 0xb24370c69b0dc1))) (q (q (w 0x1eb437749858e0a 0x26264858650930f 0xd044c5c9870e01 0x263e34e86f4931b) (w 0x19fa4c8c6c30682 0x23cc4c9c5730aea 0x1cea4cac55b0a6a 0x265e35f873b8f22)) (q (w 0x1eb439c499989aa 0x1afa4cec78d1337 0x116433f499f8d32 0x1e0a4d0c3f30c82) (w 0xd0a4d1c5ed0d3e 0x5a4d2c6c3131e 0x1a7c372482b9056 0x269e39d87288d3f)))) (q (q (q (w 0x26a642d835b1165 0x217442d84f310d1 0x26b64cd874a9357 0x1b0a3d4c7ab0f51) (w 0x240c39c49af8d3a 0x21741ad88c08e73 0x1be43ce86c89207 0x1a7437146f9844e)) (q (w 0x1ba234ec6c30592 0x1a4636682ff0d22 0x1b0e455883b0475 0x8ea41dc70d07c9) (w 0x1b42429c8d710a6 0x24c234bc2270d2e 0x197a18ec3e5063a 0x15d430a46d18c56))) (q (q (w 0x25dc1eb48d78ade 0x26c625284e29263 0x17024d9c62b0c29 0x26141eb49b58ac6) (w 0x26e60c28016936f 0x1d2c3d6c7ad0e4d 0x15444dec4651377 0x7064cf81c0937f)) (q (w 0x270646f859d11c9 0x1b024e1c62b0cb5 0x167445649c592f6 0x24d439e49c7915e) (w 0x1bc647e86f09393 0x1ca247ec999038d 0x269c23249cb8f22 0x208c1838810939b)))))) (q (q (q (q (q (w 0x273e41386650cce 0x27461d483a71011 0x274e43c83a71001 0x275640283a710f9) (w 0x71a4ebc58d0af9 0x1be41b449d9920e 0x1be641b801686d3 0x20de2b785750c25)) (q (w 0x276e1648947038d 0x2776287849d09c5 0x17e212cc21d04b1 0x16ca4efc26d04e6) (w 0x27862fb85f50856 0x278e2b885750cb9 0x2796214842f0bf1 0x17b44f3c69b0ef9))) (q (q (w 0x27ae03e85c293d3 0x170a4f6c59f0869 0x17824f7c2ad0576 0xf624f8c57308b2) (w 0x124c29e49f385ae 0x17a24fbc43713eb 0x9f44f049f99286 0x8bc11a837a93f7)) (q (w 0x27fe13a82e893fb 0x1382500c26f04ad 0x12641f94a03922e 0x281e13e8434940b) (w 0x1a22504c6f10595 0x89c00486c70f36 0x28362c5864e9417 0x1942310c6210ca1)))) (q (q (q (w 0x13140814a0f8a0a 0xb1c36e83d6898b 0x1a2c34480089423 0x1a2e0c2883e8d13) (w 0x24a61a089290ca5 0x1fb2509c3a107a9 0x95a50ac35906b6 0x62429b4257843a)) (q (w 0x28661af8650942f 0x15fa507c35f141d 0x15bc2b24a1b848e 0x1a6c37945658446) (w 0x1ec03e85c4943b 0x1dc03c85c4943f 0xf644c5895280ef 0x288e1ad83d89443))) (q (q (w 0x1702512c58d0ca5 0x24ec3934a278b9e 0x1c1249dc5ed0e4f 0x187433f469b8d36) (w 0x1a6e34d877c9453 0x28ae2f5877d87b2 0x1874516c3a10d05 0x28c62e7867e945f)) (q (w 0x14f2519c9f9058d 0xcfa51ac18b094a 0x28e61ea8a379316 0xd7c08581c1067d) (w 0x28ee2e38a288383 0x19fa51ec18b0a6d 0x1d9251fc685066a 0x12fc2554765943a))))) (q (q (q (q (w 0x29062e38684943b 0x167c2f94a438742 0x250e4a182c6948b 0x17e2523c2470679) (w 0x1e6c3994a49859a 0x15e2386c70d0e67 0x1e6c38f4a4b8b16 0x293631b86828e3f)) (q (w 0x293e16c82d70f8d 0x102a528c99b0ef1 0x294e27484e30846 0x1d8a52ac4a30a79) (w 0x27e41644a578f22 0xec01f84e893f3 0x17dc13c85b294b3 0x130c1f945b38be6))) (q (q (w 0x142c28883f294b7 0x297e15983c494bb 0xfca530c1ff0ab5 0x155427384530842) (w 0x1bc637882c494c7 0xfca532c52307e5 0xcc43214a678846 0x1942534c65b0cc2)) (q (w 0x8bc1764a6b89f2 0x7342ac42ed85de 0x29b64c3877885df 0x1d962be87650681) (w 0x196c32f827d0b61 0x250e4a185ea94df 0x5a372c9a30dc9 0x1a6419f47d58faa)))) (q (q (q (w 0xbcc17b8a0a9347 0x8a6114801694e3 0xfca242c48507e5 0x157c30a4a738856) (w 0x29de2c5865c94eb 0x29e62ad84290ab1 0xfca53dc4c30cfd 0x102202bc23300ae)) (q (w 0x24c42a74a7d8846 0x29fe23d85529263 0x138a3c0c7530f01 0x10f429c4a818946) (w 0x252e48b894a9507 0x153a542c49f0a6d 0x145c32d4a8789ea 0x9f432f4a898b5a))) (q (q (w 0x108c2714a8b8cb6 0x24c3db4a8d89d2 0x1a463488226951f 0x2382548c3190c02) (w 0x134a549c6690946 0x70a54ac1c3132e 0xc1c30d4a97821a 0x10ac21085869533)) (q (w 0x1a0c15d867e9537 0xcfc4cf81c6953b 0x2a861d983d4953f 0x12424c4c98907a9) (w 0xfa42aa85590416 0x16742fc4aa387da 0x2a9e4d68552954b 0x259c3984aa989aa))))))) (q (q (q (q (q (q (w 0xfca23ec47d07ca 0x17e2398c5250a3e 0xf6432982cd0b16 0x1474532496786ce) (w 0x121623f848494cb 0x714492c9250aa5 0x2ab604a84731557 0x2662557c16d0385)) (q (w 0x2ac654b810d09ea 0x1d42559c5d50b7d 0x11042e247518f02 0x154c4dd84608f03) (w 0x263e4c7873e956b 0x70c55bc99f067d 0x2aee4cb81c69573 0x24940e14abd89a6))) (q (q (w 0x2b0623885e6957f 0x4744ccc9990385 0x2b162d085849587 0x962563c46f0aa5) (w 0x1c5c1f24ac984da 0x17841288ac48e2f 0x24b43774ac58476 0x1cfe3a9873e8ddf)) (q (w 0x2a823a9c29312a1 0x1bda496c7550e12 0xf427146f78e16 0x24b42a74acb89be) (w 0x23c439385e6925b 0x102c26f4acd88e2 0x11c42f5440b9596 0x2b46275854e959f)))) (q (q (q (w 0x14d2569c5130aa9 0x29442684ad588aa 0x294623883fb0bce 0xfca56bc11d0385) (w 0x16342bc4ad9893e 0x1614137866095b7 0x93c2c24add8b4a 0x1852570c5a515bf)) (q (w 0xf92571c62f0602 0xfc20447118e22 0x2b9e2c18ae58b0a 0x24de2c189370b11) (w 0x19fa574c59d0cb5 0x1d2c2a84aeb8c56 0xa0c21b85c295db 0x2bc621e853495df))) (q (q (w 0x2bce31783010c2d 0x2bd626a89ad0a99 0x191238ac71507c9 0x2bde309861b0656) (w 0x1932152c2a50b99 0x9842cd4af9923a 0x712130c5790afe 0x1cae395877f0d82)) (q (w 0xf9257dc09508ca 0x26f42a9470d8e1a 0x2bf6290865e937b 0x2bfe08681e51551) (w 0x1322580c11d067d 0x242c1ea4b0381fe 0x272c3b14b058ca6 0x272e318867e8ec7))))) (q (q (q (q (w 0xfca583c3fb11e1 0x16742f94b09887a 0x2c364ce84d09617 0x712587c3671311) (w 0xfd42324b11812a 0x2c561ac83d89627 0x952188c2210621 0x15d43204255843a)) (q (w 0x190e2ba86428c83 0xa52187c221061d 0x15d431f4295843e 0xc36110830c8c7f) (w 0x16ba322c5750c89 0x15c42d845af8ae2 0x16d62b885b48b63 0x257a2f0c5730bc1))) (q (q (w 0x874500495f8442 0x165e2b485969403 0xffa314c56d0c51 0xf7421d43ff87b6) (w 0xa2e10b828a8877 0x166a2ccc5690b31 0x15b4313459b8ad2 0xbfe10c82fe8c4f)) (q (w 0x125a17ec21905f9 0x854126449787be 0xff61ed83fc849b 0x27722b0c21b0ac1) (w 0x213c4dc49dd824e 0x2a462b68a909373 0x2b124d0c9931341 0x1a4c0044ac5801e)))) (q (q (q (w 0x1a5634a80088d27 0x22346c68d0011 0x1b1c11340098d1e 0x1b1e36482268d1f) (w 0x89a364c6cb044d 0x1b3c11346cb8d9a 0x1b3638783e4844f 0x19aa1f2c71307c9)) (q (w 0x1e8433546cf8f3e 0x1c4e3d1866a8e1f 0x19aa3cfc7a50cd5 0x1eac35c466b8f32) (w 0x1abe3c886ae8d73 0x1aaa353c77f0d4d 0x1c2c35846ab8e16 0x1c2e3cd87568d63))) (q (q (w 0x1ab238cc79b0e31 0x1e6c35946ad8f36 0x1b4e3cd86d28d67 0x19aa36bc79b0dad) (w 0x1e74346466b8f36 0x1b1e3ce86c68d1b 0x1d62366c79d0d99 0x1e2c00447578f16)) (q (w 0x1b263c586c88013 0x1d6a388c78b0e21 0x1ddc36547598eee 0xf963bb83e48d97) (w 0x1cd2391c7490e45 0x1d243a247358e92 0x1a4e3a486928e8b 0x1a8a38ac7490e29)))))) (q (q (q (q (q (w 0x1bfc35b46a38dfe 0x1b5637f86d48d6f 0x1a52376c6ff0dd9 0x87400b46958dfe) (w 0x8b61168016843b 0x5a111c223002d 0x88400b421f843e 0x8ae11580168443)) (q (w 0x5a37fc833002d 0x210c00b4749901a 0x1dde42580168eb7 0x5a3bfc847002d) (w 0x213c00b478b8fe6 0x5e3da80168f23 0x8ea007c00f0475 0x5411d40138026))) (q (q (w 0x159c1f08560802b 0x158610c8a908477 0x2ab22b3c07b13d5 0x794558479983d2) (w 0x1e762b98ac48f37 0x248a3d0c9c90af1 0x10f42df47a3961a 0x1eae129830c8f4b)) (q (w 0x193a1a4c34912bd 0x3c11047b5879e 0xe9c1ea47f38026 0x163c2c88932901b) (w 0x20ce34d85ea8b1f 0x134a421c6930dd5 0x16ca423c651133a 0x12fc30d484b8bb6)))) (q (q (q (w 0x1cac233484f8c2a 0x2a461d8869693d7 0x872556c62d15d1 0x279c2f54ab184a6) (w 0x2c36105855a958b 0x242c3294b178902 0x162c58dc3d91633 0x2c762fb85f3059a)) (q (w 0x29d2395c72b08c5 0x11543424a7585e2 0x18741d08988963f 0x124c29b4b218d0a) (w 0x2a52592c1671647 0x14745564b27821a 0x211e0888846955b 0x1182594c8f907a9))) (q (q (w 0x1a0a595c5e70e4e 0xefc3414b2d897e 0x171415885e0965f 0x2cce08284e69663) (w 0x211a59ac11109a5 0x1c543b7484786be 0x4340f08abc966f 0x28bc32841e189f2)) (q (w 0x1c243c68b3987aa 0x165a59dc7411336 0x14e259ec6c70eda 0x18043274b3f8312) (w 0x2d0634c8909067e 0x17262e585c91265 0x10dc2e5c1670a71 0x2d1631b867e9687))))) (q (q (q (q (w 0x124c5a3c4370a69 0x2d2e2ce8ae69693 0x2d361ec869b0bd9 0x19025a7c3350d09) (w 0xe42744b51866a 0x19fc5a8868496a7 0x2d560fa893096a3 0xffa5abc5db0cfd)) (q (w 0x9ac2cb4027804e 0x2d6e09684e296b3 0xf525aeca7b16a1 0x167c2c14b5f83f2) (w 0x109421085f296c3 0x17dc21585f496c7 0x2d9e19b816096cb 0x118239ac7350eb9))) (q (q (w 0x2bda013c463004e 0x158c2df4b698ac6 0x194c18f862896d7 0x18c424d8612863f) (w 0xc7e18f864c96db 0x11825b7c6330c29 0x1a525b8c44b088e 0x119423080650046)) (q (w 0x135406e849696e7 0x2dcc39b4b7589a2 0x134426a80dd092e 0x19345ac865081bb) (w 0x1c443a3854896b3 0x1d1e2e887a48a93 0x10ea5bbc13109d1 0x2de6232846100ca)))) (q (q (q (w 0xa9222bc4570191 0x16342f385ed08a2 0x2dee34b8770854b 0x2df61ea89770a9d) (w 0x2a025bfc18114a9 0x110429c4b818266 0xa025c2c18d1707 0x2dcc3924b8780a6)) (q (w 0x10dc2314b8996f2 0x2e3633883d49717 0x14e45c7c07b0b89 0x61c29c4b918882) (w 0x10942c24b938882 0xe443424b958b12 0x2d561d38b54972f 0x1c8e3ae872316f1))) (q (q (w 0x2e661fa810509d1 0x137a5cdc40709cd 0x25fc0e14b9d96c6 0x10a4217896292ff) (w 0x2e762e78b9d173f 0x2e8631983050c29 0x12aa5d1c0f901ed 0x2bc45d2c53901e6)) (q (w 0x156a5d3c3ed087a 0xfec2684ba9890a 0x16fc14785e09757 0x142c2ac4bad8b8a) (w 0x10dc29c4baf9752 0x2ece2ea8b509763 0xf525dac59f12c5 0x4e45cd4a2f945e)))))))) (q (q (q (q (q (q (q (w 0x2de438f883a976f 0x160c01f82549773 0x19841a58bbb8b0a 0x19725dec58515ba) (w 0x169c1f94bbf86a2 0x145c28683f29783 0x2f1603d82949787 0x2f1e2df85c50bb2)) (q (w 0x2b9a5e4c13d1735 0xfca5e5c5830846 0x29a25e6c5290a42 0x17ca534c3e90b4e) (w 0x2e9429a4bcf8ba2 0x175c4f78684974b 0x2f4e2ea83f297a3 0x14da5eac3a907a9))) (q (q (w 0xea41eb4bd782fa 0x2ace21e8ab28753 0x2f662eb83bd0d09 0x2f6e31c83b90d05) (w 0x2f7654185d5172d 0x1a543924bdf9786 0x2f8e04a89d897c3 0x175c5f2c3c30d09)) (q (w 0x2fa61b8866097cf 0x9d43304beb8b4a 0x2fb62e785a90bea 0xddc5f7c05302c5) (w 0x2fce242896297e3 0x2f3a5fac4690bf1 0x2b745dd4bcf890a 0x2fe6254861a97ef)))) (q (q (q (w 0x17ee2ef82e50bf5 0x70a5fdc9770aa5 0x2b545e14bfd8216 0xc1430b4ad58946) (w 0x2b545754bff8c5e 0x12545f0843a95ab 0x1344032802307c6 0x266c478846501ba)) (q (w 0x153457a874b0f5a 0x2140634af588e2 0x30062ee868097c3 0x127c1f985db15d5) (w 0x30162b18bbc9807 0x1a3a603c4690aa9 0x302e11d8c098e16 0xfca606c2790b61))) (q (q (w 0xac414a4c0f8ba2 0xfa431b8a6e9823 0x304e19683c494df 0xfca59ac4f51669) (w 0x2ecc1f94b45968a 0x2e7c53d852a9767 0x3ec07b4c158b9e 0x247648e854e81f7)) (q (w 0x305e16e82e10d2d 0x30662c882430af5 0xcfa60dc1670389 0x4740e346038c06) (w 0x307e2348962983b 0x14da610c03704a9 0x4dc2714c2381e2 0x18b43094c25894e))))) (q (q (q (q (w 0x30a62ce8c04984f 0xfca615c49f0c25 0x30b62e78b9f14f6 0x28c2617c2750bf1) (w 0xfb42954c318c56 0xc9c1864c3387ce 0x30de51683d6986b 0x1a0c30c83930a6d)) (q (w 0x1e1a1c9c631093e 0x1d442a947878e2a 0x154a61dc5e71873 0x128429b4c3d89e6) (w 0x31062548bd6987f 0x310e2c1842f126d 0x2d4257ccaf90aa5 0x1982622c3ed0bb6))) (q (q (w 0x17b2623c5a506ee 0x1d4623d8a7f0ea2 0x197a624c17503a9 0x42c54f4c4b8c72) (w 0x313e37b8340989b 0x176c33f86550be5 0x314e2b1861498a3 0x87262ac563126d)) (q (w 0xa2a62bc03b01de 0xc7262cc68f0dae 0x98c151844f096e 0x20aa0cec19f033a) (w 0x1454273419f82ea 0xc762a3892c8547 0x113e1d985471261 0x171225bc36710d1)))) (q (q (q (w 0x5dc0cf492d8ac6 0x316e0f887f4833f 0x215262ec3b307ad 0xd9c5be4c5f8cce) (w 0x1b741634c618a0a 0x5bc0b8869498c7 0xd8c1d683d498cb 0xb3c169868e98cf)) (q (w 0xb3c169822698d3 0x54009882a98d7 0xd9434b4c6d90c2 0x31b60078c6c98df) (w 0x184a638c1f90fad 0x1a12639c4c3097a 0x6fc5544c75877e 0x31e62b285c498ef))) (q (q (w 0x1a0a63dc56318e5 0x26b44904c7d864e 0x14e40798534935b 0x23f608688fc98ff) (w 0xc7a4ddc9bb08c5 0x218463647878f0e 0xefc0bd81ae98db 0xb642c68b1a9903)) (q (w 0x194c497857c9637 0xacc15b8684925f 0x2dac2b18b309907 0x321621783f29663) (w 0x321e2b18c7b1796 0x3226182862f0c29 0x179a645c2b30bed 0x1cb423684610892)))))) (q (q (q (q (q (w 0x32363b087790ece 0xd64481851b0fc1 0x137c62b84e6991f 0x162c11e89289923) (w 0xb22649c5830b12 0x114c24746e58dca 0x26364c683d8992b 0xc3264bc0ed0441)) (q (w 0x326630d86130656 0x193a64dc4a514a5 0x128c30d4c9d9212 0x184c195861a993f) (w 0xa6c5054ca18946 0x3284186861a9947 0xd644c64ca18946 0x16241398254931b))) (q (q (w 0x7c41eb4ca58b06 0x323c42e4ca7874e 0x1a2e0c3868a991f 0x30462e28c110b7d) (w 0x32a63ef81350fa9 0x1a3a655c40107e5 0xbe419e4cad8dae 0x2c5616c8b1485f3)) (q (w 0x139a36ec6dd0589 0xcf2657c42f084a 0x1622658c701130e 0x17a2659c0370072) (w 0x10042734cb58b16 0x32e60bc8538996f 0x50a65dc4690bd5 0x22ea0a1c00b0022)))) (q (q (q (w 0x2a141f94cbd848e 0x33065968536997f 0x303a661c59d0b09 0x292c32d4c0f93ca) (w 0x331630e89889497 0x1fca663c5a70be5 0x15c41cb85c10bae 0x2a2c32d895f064a)) (q (w 0xe343414cc98cbe 0x1972665c62b0c2a 0xc344af8239190a 0x3d46648ccb190b) (w 0x332631586150c26 0x1a02665c5d50cfd 0x15c43f985d7077a 0x2a2c32d895f064a))) (q (q (w 0x31cc6644ccd8cbe 0x184c07a8ccb199a 0x1782664c62b0c2a 0xde411782750bf2) (w 0xfcc479842f0cba 0x17042e28573179a 0x332464283971912 0x31cc30a861301ea)) (q (w 0x170422a85c4990b 0x21ec33388e4999b 0x334633388a4999f 0x102257dc47515f5) (w 0x334e0058ca509b2 0xa5266ac6670f99 0x3d41cb830d046a 0xf9c2e885b119a6))))) (q (q (q (q (w 0x33341cb830d0462 0x257c32e87a501ea 0x3d46428ccd072e 0x28ca3d2c6150c26) (w 0x2943d94a3385b2 0x24c3de4c85812e 0x1192669cc85102a 0x11d42f64cd787f6)) (q (w 0x30ee2388c3a99b3 0x154a65eccbd10b9 0x134a4ddc4711376 0x5b43fc4cdb823a) (w 0x200a66ec86f102a 0x337e43d882102da 0x338643986671185 0x2762671c5470a9d))) (q (q (w 0x174c2e04ce58216 0xa3c6668ad899cf 0x197c19287f312be 0x1e9432d85711516) (w 0x33a630a861301ea 0x205440c83fb1599 0x2b3640b8821103e 0x33ae0eb80d11299)) (q (w 0x293c020810513b1 0x33b61a88cd3015e 0x17a44328c1d115d 0x1c0438286bb13ce) (w 0x47454f4cef87b2 0xb6443288af19e3 0x33b4065809119de 0x2b346758a0106a2)))) (q (q (q (w 0x11041e485550442 0x184c07a895f05e2 0x128c2e384370c2a 0x168c21284330856) (w 0x170415e82b719d2 0xa3c673858b0b8a 0x197c19287f312be 0x1e9432d85711516)) (q (w 0x1e9630a861301ea 0x119a500c47108c5 0x2b3644f88d907f6 0x1fc2674c2d90bd1) (w 0x1ec29c4ceb83ea 0x1a4c36d4ced80fe 0x4c007877699df 0x3c4174cf3919e))) (q (q (w 0x33d600a88770026 0x207400780130e91 0x194267bc81d002a 0x2e54204491d923a) (w 0x33ee2b1858899f3 0x15ea67ec5630b09 0x175c2e04cff8ec2 0x18fe342863e9a03)) (q (w 0x340e239847b113d 0x118a682c4850bf1 0x173c2fa4d078f5a 0x342e2538a529a13) (w 0x2162686c62b0d01 0x13140ad4d0f87f6 0x1316094804d02c6 0x34462718acb027d))))))) (q (q (q (q (q (q (w 0xfca689ccb107a5 0x33da68ac481090e 0xa3c4084d178562 0x60429c4d198cce) (w 0x7c0224d1b8882 0xfb4247401f883a 0x34762388550891f 0xb6468fc58d0bd1)) (q (w 0x160c21089de9a43 0x33da691c5ab0b0a 0x572692c2e505ce 0x269c2304d2780aa) (w 0x290c2f54d2989a2 0x1c244f38d2b87ae 0x34b62a987550e9e 0x119420e80210089))) (q (q (w 0x8623980bd0aa6 0x1d1c182884f07e5 0x199433388231022 0x2d3c5184d2f903a) (w 0x34bc4138b4f8b9e 0x34c62ce85f49a5f 0x2d92699c5dd0d09 0x34d62ee8d330566)) (q (w 0x18c469bc6691045 0xef440884850cfe 0x34e640e85dd0d0a 0x34d469c8c9517a1) (w 0x14dc03e818e9a73 0x1f444ee8d3b8a6a 0x2be42798505102e 0x187441285f50b16)))) (q (q (q (w 0x7d45a2867f097e 0x122c241881907e6 0xf0c15987f11a72 0x11a469a8685077a) (w 0x1a0269ac5dd103a 0x155269cc6390772 0x307c2a94d3d890a 0x17d269fc70712ea)) (q (w 0x1fc40fa83d7059a 0x350634283a1077e 0x35041df8ceb1a7d 0x16a427585cf0d0a) (w 0x299423f8c5099d7 0x2fb440e8ceb1032 0x34da675cbdb19ee 0x2a2c67588110c56))) (q (q (w 0x350619686829a7f 0x173c3404d438c72 0x350e6a1865e9a8b 0x34fc67b8d478c72) (w 0x34fc32a8a309a7f 0x17c45758d369a93 0xf522f8c9631022 0x154c3aa8709177e)) (q (w 0x18dc34183a103f2 0x29941f987d11032 0x17c42fa85db179a 0x10a423484eb103a) (w 0x352469f8ceb12c6 0x2efe24483f28be3 0x1a0a675c1830a6d 0x199c4084d3f8782))))) (q (q (q (q (w 0x10bc21189149a93 0xc340088c109a97 0x1d4c67b8d4d849e 0x158c309861b0c5e) (w 0x354656e8cf69a9f 0x33dc2d08d4d0b09 0x171459882b10ea6 0x308a6a6c56316d6)) (q (w 0x273c1864d5381ea 0x127c30986350c62 0x1d24202843d07e6 0x1fc2b1881d1aa6) (w 0x207421e8cbe939f 0x273c4a8839d080a 0x129c3a4439d80fe 0x12a43a449cf880e))) (q (q (w 0x186c4278b09080a 0x158c40e807f073a 0x12a42208748873b 0x35564be82c89aa7) (w 0x32c64282d908ce 0x1ce21b807700e6 0x9b40398c230e91 0x173c2eb882119ee)) (q (w 0x184c30d8af70656 0x109c5ca823d1aa6 0x20741f48421080a 0xe742e0881507ea) (w 0x339c2da40738ac6 0x101c3ce8ae7045e 0x18d43188c230e92 0x1704220849f0c26)))) (q (q (q (w 0x333403983f3109e 0x1ce2b1881d073a 0x2db430986351a99 0x158c1f6884f0936) (w 0xe745e98af6873b 0x158c40e8407139e 0x1e721cec07316d6 0x127c30986350c62)) (q (w 0x13dc388479d87da 0x2de4268872109de 0x179c3bc87ad1336 0x124c06587b308ea) (w 0x20842da8af704f2 0x1d1c22e84590baa 0xcc3ce83f30886 0x2b9c204858b1966))) (q (q (w 0x206c409881d102e 0x171c412881507ea 0x1cc2e28b6b0562 0x1ec1ce40338ac6) (w 0x1cc2e2803314aa 0xb3406540338ac6 0xe7616582c519a6 0x119423a85f91041)) (q (w 0x1c4606587b3190a 0x18cc3cec667104d 0x33dc5dd83010c2a 0x1b8c396871104da) (w 0xa4c0388811073a 0xac440a83f500ee 0x1cc2e2828316d6 0x8f421384250842)))))) (q (q (q (q (q (w 0x2de62b18033172a 0x12a430d80f10a75 0x211e27c88468a77 0x10145bc853b0e91) (w 0xce2b180730066 0x2dac2e282b11aa1 0x158c21184051aa6 0x345a039c0330c5e)) (q (w 0x2b9c6668b6b0b4a 0x273c03983f31612 0x18bc3168563103a 0xfc6a740738066) (w 0xac467b85a50b0a 0x10f4019856316d6 0x18b440e83f3199a 0xfe2b180330c5e))) (q (q (w 0xfc20289511a91 0x209c2b180730c36 0x158c6448d48807f 0x304463d8b0880e7) (w 0x3d418683450cbe 0x14ee2b186130c2a 0x1cc29d83070f49 0x185407a8749080a)) (q (w 0x2074413803f0c26 0x26d201fc0330ac6 0x2b8467b85d712c2 0x18ac66486150602) (w 0xa443c040738ac6 0x158c0198073007e 0xcc1808ae119ee 0x168c5fb453b8ac6)))) (q (q (q (w 0x1d4c66683f30846 0x2074316862f061a 0xfc008800b0ac6 0x1e9429d803300e6) (w 0x14ee01985630a76 0x9c4388897d0739 0x1c467b89f104da 0x8f440a82830562)) (q (w 0x2c6a985c4873b 0x186c0198073007e 0xe72388c5630a76 0x1fc5b5807707ea) (w 0xa4467b85a50b0a 0x18bc039803f0e22 0x158c019853b0c2a 0xfcc4f28adc873b))) (q (q (w 0x1614136839d0ba2 0xa445b58cf70b4a 0x213c317871100fe 0x1cc01f853b0c2a) (w 0xce2b1881d0066 0xfe2e8859f07e5 0xfc2da83e71661 0x213c317839d8c66)) (q (w 0x329467b83010c2a 0x2c03f829116d6 0x158c2c48273103a 0xa52148c033122a) (w 0xc1414a453b9912 0x18d41ce47118c2a 0x16ec67b853b0e22 0x1624139881d0562))))) (q (q (q (q (w 0xa4401989150ac6 0x1d4e1e38294873b 0xbfc3738c690589 0x1bdc1a0833d01b6) (w 0xd6c32787970d3e 0xa541be881b1016 0x8f448a858b0bfa 0x209430e83130506)) (q (w 0x14ec3888753101e 0xcc2c48291046a 0xd6c327453b8ac6 0x1eac3a447119212) (w 0x14ec68c8cf68ea7 0x24542b1858904e6 0xc2465247ab8066 0x1d4e2c48753001a))) (q (q (w 0x33dc147829117f2 0x158c2c482730a76 0x17da4a8c033122a 0x1c4436f49619a6a) (w 0x203c3d982db058a 0x1d2465982530196 0x16d44a8842b0866 0x18ac41289611042)) (q (w 0x185430e87ab104e 0xaac157828f0ea6 0xa441ce853b19ee 0x9cc11e858b0506) (w 0xcc48a85630b12 0x13fc3c486288523 0x194c32782d10d2e 0x279c3c685e905aa)))) (q (q (q (w 0xd7c19e86f3130e 0x329401d81610fa2 0x162411e881b1016 0xc041928329101e) (w 0xc4c319861505e2 0x16d46218cf70866 0x173c2eb88251042 0x17f440e866d00e6)) (q (w 0x24542c482730b16 0xa442e085c70066 0xb6c4fc40738ac6 0x1dc06587b319a6) (w 0x8f448a858b0ea6 0x17042e380330b12 0x32b203bc5630522 0x18c145835506ba))) (q (q (w 0x1bdc16282c9067a 0xb6c2f487830d3e 0x329465980cb0f66 0x1dc1be8307101e) (w 0x10cc322861505e2 0x20942da83e90856 0x8f42c5881b1016 0xcc48a858904e6)) (q (w 0xa5c11a88210b8e 0x33342f082bd056e 0x158c14885c100e6 0xfcc3168c2a80e7) (w 0x333401989150b46 0x1cc40e85630522 0x339c6978cf680e7 0x162413980730b3e))))))))) (q (q (q (q (q (q (q (q (w 0x158c1488033122a 0x1ce3ce88108067 0x1de43f84f90fb1 0xa4643484f90fad) (w 0x1f8215ec42b0b69 0x2302183c4f309f2 0xc9618387ed09ea 0xd5645385050fbd)) (q (w 0xc421aec5050fa1 0xc46195860f01ea 0xe761f483ed0921 0x13fe19283551165) (w 0x14ee3ee84f51129 0x1c4626f84250815 0x208a02dc42d00b5 0x130c60747538066))) (q (q (w 0x2ff23d5c6610cba 0x1094330495183b2 0x27242bf442589be 0xf1c1e5881092c3) (w 0x1ecc0fd88189393 0x29042f5494d929a 0x27c62ea8684939f 0x21944fcc47110b1)) (q (w 0x2de652e855c95c3 0x21625e9c0fd02c9 0x11c42a94bf7814a 0x18f631e83f297fb) (w 0x1a14341845914b5 0x4a44154a5b8852 0xf143424c0f8246 0x117622e80871847)))) (q (q (q (w 0x14b2621c2050ab5 0xd5268bc3e707da 0x97c00f4307860e 0x97e0958c0e803f) (w 0x1fca1aac4830bf5 0xfac53445fb802a 0xfe2b9803e8fe7 0x2bda212c5170849)) (q (w 0xfc45374837906e 0x29a627a8afe87e3 0x1312227c1f5089d 0x15ac2e444c58462) (w 0x163e2b4858e8b93 0x2c222ec08908b9 0x512057c0af0016 0x1312058c141001a))) (q (q (w 0x7e46304141801a 0x11cc04b8464828b 0x77c40444c587f6 0x21dc67a4a6f9186) (w 0x213c322861495ef 0x2bfe01a8b528c8b 0x2d4e005800d031d 0x2b9648a856315c9)) (q (w 0x303e45284730f99 0x8ea630c3fb0af9 0x15cc2fa4cf58ebe 0xfec46f4d198ae2) (w 0x2e542da4d2f914a 0x16344754d358b0a 0x1fc14a4d4991be 0xa526a6c5c10b7e))))) (q (q (q (q (w 0x26d45b5807f0556 0x2dee5bd85989a9f 0x225a6a8c3350cb9 0x20926a9c7c108ea) (w 0x33342f04d578b1a 0x16344734d598b82 0x543c84d5b91b6 0x3576469800f0026)) (q (w 0x4fa67cccf90b11 0x18fc6004d5f81d6 0x24f405e4c018bba 0x4c00a8222927b) (w 0x8726b0c56f001e 0x12fc3214d63802a 0x1f2423a88a08c87 0x1bf636586fc9acb))) (q (q (w 0x193a6b3c29110b5 0x128c5654d698b1a 0x5ac0b486949ad7 0x35be0c185389adb) (w 0x1a026b8c73f09ad 0xfec26b463f8c7e 0x10ac21486609ae7 0x35de22387149aeb)) (q (w 0x33e26bcc0eb0e91 0x16342bd4d7b849e 0x35fe1fd88149afb 0x1d4a06ec3fb01b9) (w 0x4444944d818cca 0x35826c1c35f09f2 0x29526c2c36d06e2 0x32a26c3c07b00fe)))) (q (q (q (w 0x87a654c4cb0272 0x1be26c4c015001e 0x226c00a8013001e 0x227412388589b17) (w 0x23fe47f82c89b1b 0x19726c7c59d1775 0x2cdc2cd4d918c56 0x364e04b88a0966f)) (q (w 0x365608e810b0fbd 0x20fa3b2c2470ec9 0x365e0098015001e 0x1f64408810d10e1) (w 0x1f5c086885a9b33 0x42c3f34d959b2a 0x22e46cb4d9b848e 0x54007875a9173))) (q (q (w 0x33ca463c8c70026 0x91c4ed4cf3802a 0xb1c4be84629b2f 0x21a412388dc92fb) (w 0x367e25185369b3b 0x3686210842911d9 0x249e68e80a5124d 0xfec6d1c0a508cd)) (q (w 0x369e08e83409b4b 0xb2416280631945 0xb643be8d209b53 0x36b636e83d29b57) (w 0x17fe32785ff0af5 0x254c2bd861d14e9 0x242434c8a570c9e 0x1df63be8cd894eb)))))) (q (q (q (q (q (w 0xb126d7c28f1a01 0xb641eb4db18506 0xd640f183d49b67 0x36de17b83429b6b) (w 0x276a6dcc0a5112d 0x19a445f4dbb814a 0xb5c04989d89b7b 0x1bb637687889b7f)) (q (w 0x196a6e0c6831169 0xbaa6e1c5750ae2 0x78c40f4dc584ea 0xddc6c54dc78fce) (w 0x28dc58a4dc986ea 0x130c2974a3786b2 0x373604981c49b97 0x21c26e7c093102d))) (q (q (w 0x19944584dd18cce 0x37563118c0a9ba7 0x1c526ebc70916bd 0xd9c5af4dd98a7e) (w 0x2a461d68a909bb7 0x302a6eec90b07a5 0x193a605c669074a 0x18c145495992b2)) (q (w 0x37866e988b49bbf 0x378e2a1853f0e2d 0x377e1628ddf0591 0x3762563c501158d) (w 0x8f45ca4dd98a86 0xb1c012824c9bcb 0xa7c4774de7858a 0xe941d18c6e9bd3)))) (q (q (q (w 0x31be16c83d7128a 0x17a26f5c0a5102d 0xfca33cc64f0cf2 0x1b4c6f34ded972a) (w 0x11c444a4def8d1e 0x17ac33985509be3 0x1c1c4ba870513ce 0x1dd46f48de69be7)) (q (w 0x114438b87150daa 0x15442ca859309f6 0x25d42f685eb0aa6 0x1656382870713ce) (w 0x4ae1fe812b1bd5 0x1b5612680010515 0x17323bacdd11169 0x19a445845cd88a2))) (q (q (w 0x379e6598cf89ba3 0x1a226f4c207019d 0x167432e4deb82e2 0x37de311864e9beb) (w 0x17446fcc43d0b85 0x2c5c39885589bf7 0x229c3df87fb1bfb 0x75c0f581e703ba)) (q (w 0x37fe0f187df1156 0x1212700c2e319b1 0x4643444e03955a 0x381e2d08d089c0b) (w 0x273e38289e7139d 0x2832704c62b0d05 0x173c3424a0d8c3a 0x314e62988ac9c17))))) (q (q (q (q (w 0x70a706c0f9028d 0x268a707c6bb070e 0x268e0e186bf06fe 0x384635d87011b69) (w 0x2f32709c4590e61 0xcfa70acaeb0baa 0x37444384e0f9c1e 0x386630e8a309c2f)) (q (w 0x345270dc4c30d05 0x38762ac855b0a3e 0x2c2a70fcb4f0789 0x8ec2bf4e2188d2) (w 0x1c2c35681210056 0xbe417982f718d2 0xbe6123833d0682 0x15ec2bf84130b35))) (q (q (w 0x8ec133857a8827 0x1a54344875f0d1e 0xb141658099013e 0x5bc6f54e23848e) (w 0x38160898e049bd7 0x29c2209c23b0825 0xa141448245047e 0x1a5467a8c189c4b)) (q (w 0xb12538c2f714e2 0xbdc1c28e23059e 0x261c3b0895305e6 0xf5433487011232) (w 0x283a60cc24703d6 0xb6417c88af1c32 0x261c3b08909058a 0x91c38087031232)))) (q (q (q (w 0x20e445388851832 0x2a0c65f42f99152 0x1fec2e7817916ca 0xb3416c81f5115e) (w 0x33d645583d307aa 0xbe44c3838512a5 0x19a44588cf50e02 0x22cc4d48c19102e)) (q (w 0x229c41c88a9110a 0x22ba17cc85b048e 0x169c6844c199a12 0xb3416c88af1806) (w 0xd446c84c039156 0x1c042bd8cf50b16 0xb1436f891914ae 0xe1430b83cd1806))) (q (q (w 0x216c12388a705e2 0x22c4664855f0c56 0x21c43ba82f90cd2 0xb6461888ae9807) (w 0x1b4470a87de9c47 0x388c689835106b2 0xbe433488b11806 0x216c43888ab048e)) (q (w 0x1ab409042f98eea 0xd045078c690046 0x261c48482c50596 0x33d438087031232) (w 0x18541e6861d036e 0xbc417982f7070a 0x1dd442d88391152 0x22c44568563114e))))))) (q (q (q (q (q (q (w 0xbe445989a90cd2 0x7ac40b412190e2 0x254a179c3d519ea 0x1c044c3885b0242) (w 0x22cc33488b105e6 0x21c43ba88a71352 0xfcc3188c2a8243 0x2acc090823d172a)) (q (w 0x22ac33488b10ac6 0xbe4456877510e2 0xbce2ed83f28243 0x22c417bc5631991) (w 0xbe445681210cd2 0x1612090c77510e2 0xbe62b18615141a 0x91c6908a6d12a5))) (q (q (w 0x1bc637889528d5b 0x22b42b18b95047a 0x22bc1f982d90d5a 0x18c42e385cf0baa) (w 0xe0445886830d0a 0x22ac459866906fe 0x4841d0877510b6 0x18ac45846ad90e2)) (q (w 0xe8435686691b82 0x1dd433688710242 0x162c2c68c188243 0xac164857d059a) (w 0x29444a402b8046 0x27c04c86928d5b 0x300e14282c494db 0x17da60cc6310d05)))) (q (q (q (w 0x1efc2458c2b8b9e 0xb3416c82d7115e 0x29c4015834099eb 0xa1448c89870ec2) (w 0xf4c6d687010512 0x20e4454888519ea 0x122c2ad402b848e 0x33d46ee82f894e3)) (q (w 0x158c3188dec85f3 0x37762458b0c9b83 0x2d7270acd95102d 0x384e2ad85591c26) (w 0x36b4456823d05f1 0x22c417883850056 0x32fa015ccf50cd2 0x2e545598c8705de))) (q (q (w 0x8f412388ad0ac6 0x19a4458885b1156 0xbe609088710eea 0xae67a802b1a25) (w 0xac1bf83810de1 0x22cc4d483cd05f2 0x4844388cf510b6 0x7341e6402b8eea)) (q (w 0x16dc53285390ab2 0xac6648aeb0baa 0x1dd433488b11156 0xb1a015c12110e2) (w 0x158c67c4121928e 0xdb41b886c285f3 0xaac15b85c28de3 0x17e42ef8bc09a27))))) (q (q (q (q (w 0x120c5df45df8bee 0x1b0a5e0c5df177f 0x3326d6c2e705ca 0xcb434040cd810a) (w 0x388a713c6331c47 0xb345fa4e238662 0x38a63a38b4497eb 0x30324b8c12512e1)) (q (w 0x30363688d91085e 0x1b0c715c2b30d09 0x9d433488b11c4e 0x27ec6844e278b9e) (w 0x27ee2e788ab1c4e 0x353c36182b31801 0x389e2e78e2304ea 0x1c0c4848e190c9d))) (q (q (w 0x162c34283a107aa 0x173c4fd8e271a12 0x27ee1a888b310e2 0x163470ccdf10bd9) (w 0x279c16c88b3115a 0x27ec45789450e0a 0x3502713c351114e 0x9f456f4d418662)) (q (w 0x8f46d889b495bf 0x2b7c3618d350bae 0x35046e8802b0ac6 0x251438089191c4e) (w 0xd444fd88af05b2 0x2d3c3ba49fb90e2 0x111c04b846295bf 0x140427d8549112a)))) (q (q (q (w 0x1eb44ba85510aa6 0xf5c0c887010e0e 0x22a444283a1078a 0x11a43ba866d114e) (w 0x1efc4b186851a83 0x173c36182e704f2 0x173c71582cd0eea 0xb5c6a04db18eea)) (q (w 0x18c41f984830f7e 0x2d9411786851462 0x22ac6d88c2b13c2 0x2b7c3ba85cf1166) (w 0xa541568c009a83 0x159451385bf00fe 0x1dd42e78adf1a82 0x158c1808b6e80ff))) (q (q (w 0xac4388dd10603 0xab43424adf8eea 0x26d470386c31a83 0x2b7c6e885cf1a9e) (w 0x1fe3ba887100fe 0x17b43c18709186d 0x2b7e16c86331be2 0xf5c38289e71c31)) (q (w 0xb644538c378742 0x4ac0b14d4f8b1a 0x37c469684eb0a02 0xb1c56d82070492) (w 0xe0460587fb058a 0x31bc1eb871d074e 0x1c2434f87610fbe 0x1e0c3bc836706c6)))))) (q (q (q (q (q (w 0x1a142e38d211b56 0xbac12d82771a9e 0x20e416c802b13f6 0x22cc45688711152) (w 0xbb44538775115e 0x4ae3ba8c8300fe 0x1efa696c23d0af9 0xa0404b842b1bd2)) (q (w 0x8f4124809107fa 0x1fec16282c70af2 0x1c741d383811816 0x1f7c63783d700b2) (w 0x103c384869f0ec2 0x1e0c3bc836706c6 0x18c46908dab07e6 0x1a1434185c70baa))) (q (q (w 0x22ac3618d4f04b6 0xb6433488b115be 0x163443888a91072 0x1a12124c8a70eea) (w 0x4ac12485d7186e 0x22cc45388ad0b1a 0x22bc16c877513f6 0x37c42ca412b80fe)) (q (w 0x22a444287011232 0x9262bb802b0672 0x1a0c1fec5d51b81 0x9241eb83a10d0a) (w 0x19b445586c3049e 0x926015830105b2 0x9242eb8d411369 0x4ac6e888af1166)))) (q (q (q (w 0x1dd4453887100fe 0x21c46188dd080ff 0x9262418b448257 0x162c2f485c715d5) (w 0x175c57545959b22 0x22c42ca86f10e3b 0x279c457802b0cd2 0x21c41d083d70e0a)) (q (w 0x27ee1e588168b2b 0x4ac45782d90b29 0x3742095c77500fe 0x1fc09588711c12) (w 0xf2c015407f8eea 0x229c0f5812b902e 0x168c29486608b2b 0x165403f4adf86e6))) (q (q (w 0x173c2ea849080ff 0x1a142ad8a791bfa 0xd9c3fd87df0412 0xf5c1ec83a1074e) (w 0x16ac1f945959156 0x2fe61848bf89817 0x1ab40e28389058d 0x1aec03f887119ea)) (q (w 0x27ec3ba87011232 0x33d42ca49fb8056 0x1fc43888b313f6 0x299436845958eea) (w 0x2bac54e85d50de2 0x712378c8ab0c56 0x11a405284631686 0x2e9c5328555112a))))) (q (q (q (q (w 0xf2c40b88ab0de2 0x1fc35d87ad0056 0x1552378c5950eea 0x27c453283f31aea) (w 0xf641d08351149a 0x1fc67a88ab07ae 0x165437887010eea 0x16343da8d1e80ff)) (q (w 0x1bc653285588b2b 0x2f4a3bac20d1c39 0x37fc09547b586d6 0x1eac2fa407f80fe) (w 0xb5c04b82c68257 0x27ee1ad83d48f57 0xbfa5a1c35b0fe9 0x19bc4c448439086))) (q (q (w 0x288e16b8a229863 0x5ca4cfc99f1b4d 0x37c35ac0090d6a 0x19ec3328626986f) (w 0x1a5c38a8789089a 0xb3c1ab835318d6 0x71c4a382ca8c4f 0x251e47c81c48f13)) (q (w 0x1cda637c66505fd 0x38424b81730d6e 0xf6c1ef84d681c3 0x86406f88428d6f) (w 0xd5c16f83d89087 0x47455b8ad685bf 0x30de0308c3699eb 0x25ba1dac6fd0769)))) (q (q (q (w 0x17642e146fd8126 0x36ae1a98c6a9a9f 0x286a6d8c3b30ff1 0x28435a4dc187f6) (w 0x266c66d4de98136 0x183c30887a49c33 0x38762d686608c1f 0xacc6984e2787e6)) (q (w 0x11bc55442bb8576 0x2f321fbc3f709e2 0x19c1654e2d887a 0x1bf616b86fc9c5f) (w 0x2192718c4f30a9d 0x1f1a719c8630b3a 0x340e68187bd08e2 0x28e2377c6ef067d))) (q (q (w 0x1eba71ac3590222 0x17e271bc7b706b2 0x21c1f94e3985ce 0x2fde5fb880e9c77) (w 0x12de50a84b70fad 0x132c6ca81110fa1 0x38fe1478ce69c7b 0x1faa720c6650fdd)) (q (w 0x2940e34e438cca 0x1fba723c10d1c8b 0x19944294e499c86 0x36260098d889c97) (w 0x18e4726c3750cbd 0x394616c88e09c9f 0x2eea729c11d10c9 0x1a6c2f44e5584da)))))))) (q (q (q (q (q (q (q (w 0xd8c1d782269caf 0xb644a283d706ca 0xb9417385fa9cb3 0x33ce4678cf29cb7) (w 0x397616b80971421 0x397e3e5835b0f6d 0x2512562cac50d81 0xb6423889cf939e)) (q (w 0x2b3e16c8ace9cc3 0x2392731c2e71c0d 0x2512732c8030766 0x31aa733cd1d12ee) (w 0x9741da4e698e2a 0x1c5a735c31b0536 0x21aa736c5450a82 0xe041634e6f8cce))) (q (q (w 0x157c3b08dc09ce3 0x23fe47f857c9ce7 0x35561238d5519ad 0x39d6279835b16f9) (w 0xa2a071c0e30ac1 0x9741b44cef99de 0xf6416483ab075e 0x39de371870707ae)) (q (w 0x193273cc0a519a1 0x17d22b6c56d0ad2 0x16743304e7b84da 0x1a24134868e9cfb) (w 0x262e4c58da684d3 0x33273fc35113b1 0x262c1ec40cd85ca 0x19dc6184e8183d6)))) (q (q (q (w 0x3a1604281b09d07 0x3a1e1ea89451cc9 0x25e2744c0670d69 0x151c40249798a8e) (w 0x3346668886e9d17 0x1ddc746c669105d 0x3a4633488a09d1f 0x21ba749c3c31d09)) (q (w 0x3fc0d64e958cce 0x3a6607e815a9d2f 0x3a6e07e83c1035d 0x1ee274ec6670f71) (w 0x199443e4cd599aa 0x3a8648a889c9d3f 0x2fba751c4b90a91 0x36ac1ea4bef86de))) (q (q (w 0x175c1e18d0c9b57 0x3a9e07e815e9d4b 0x3aa61ed83dd13d5 0xafa504ca090685) (w 0x3aae042828f0ba6 0x3ab60fa81fb0f61 0x3abe1ba862f0cbd 0x3ac63d6899b01b9)) (q (w 0x194a630c24718c1 0x15fa759c35b09e6 0x18b41f94eb587f6 0x3ae63858c689d6f) (w 0x1b0a18ec1f50639 0x2d0c4034ebb876e 0x21641ad88a29687 0x2df62798b7c9d7b))))) (q (q (q (q (w 0x2bda75fc3511ccd 0x33da760c3c30782 0x1dfa761c37506ee 0x3b16009800f002a) (w 0x24ca763c1f50ff1 0x24ce42288c9111a 0x266c75884b109a1 0x163457a85ed0ef2)) (q (w 0x2bd61fd84f308e2 0x58a764c37b02c5 0x35c437a4ecb84e2 0x389e1f88e269ae3) (w 0x3622766c2930f01 0x335c40f4ecf8556 0x35a443f4ed1902a 0x209a769c87910f6))) (q (q (w 0x2944084a6f94de 0x77c5574ed590de 0x39b4351802083bf 0x2bdc33388528043) (w 0x3b5e33388e8955f 0x3a7c4404ed98cd2 0x4646774e9f9db2 0x250a677c06b01b2)) (q (w 0x1d1a4a1c2830b8e 0x11041144edb8aca 0x207c57a88249dbb 0x202c4098821102e) (w 0x7e43e84edf902a 0x232c7624ee183d6 0x249623889249197 0x16347504ec59c8e)))) (q (q (q (w 0x2a1c2a087870b16 0xfd4484874b1142 0x1aec23c84770cd2 0x77c55f879b0d7e) (w 0x220c3fc88a319ba 0x434762886f1132 0x11c40b68aaa83bf 0x1fa43ee87d9014a)) (q (w 0xfec46c4ea18f9e 0x29476288fd1dc7 0x77e0ef889e9d8b 0x3b963ee85051145) (w 0xfec2c682c10af9 0xcc40f8ed11dbe 0x19a43d687611046 0x208423885530e96))) (q (q (w 0x205c4128811102a 0x15f6282887e8067 0x161a768c36d1895 0xac45b54edf87ea) (w 0x14144754b6b925a 0x15f43ec4ee78fde 0x1fbc72388268afb 0x204472387d89dd3)) (q (w 0x1d543628ee90cce 0x1f7466e8a969dd3 0x3bae2a3880699bb 0x3bb63fc85471149) (w 0x26ca775ceeb11d5 0x16b429649b38bf6 0x3bbe6c886d118e6 0x3b1627a81e51d89)))))) (q (q (q (q (q (w 0xa02778c5cf1a99 0x11cc3e44ef38b52 0x199c4754ef59142 0x3bb277cc87f1def) (w 0x3bb62a7855308e2 0x229277dc0a51375 0xe840d74efd8cca 0x341e2398d069dff)) (q (w 0x4e009800f1ac5 0x14c26b1ca9310f5 0x3c0627184e90846 0x237a781c4710fb9) (w 0x239447588a515ea 0x2bd633388511126 0x16123a8c2db0ea1 0xb1a782c24f04f2))) (q (q (w 0x199445a495b92b6 0x19c06c86b49e0f 0x1fa427a88ae9e13 0x3c360c38d9e9e17) (w 0x32a26c9cd930f91 0xce471e4ca9825a 0x3b061df8ec09c7b 0x3aaa5e7c3ef179d)) (q (w 0x34644f04eab85ca 0x2dee2b48b7a93c3 0x1732600c2351801 0x86471245cd8ad6) (w 0xff62ba83fc9c4b 0x1bf22bac2071bf9 0x79c6df46fd83ce 0x177e11b85de9b7f)))) (q (q (q (w 0x4aa5e0c2371781 0x15b43c3412b9a32 0x189e1ad86268f0f 0x3aaa6fec5630c25) (w 0x2e1474f4eab8776 0x2f061728bc09e1f 0x123a788c47308c5 0xac46c4448f87d2)) (q (w 0x1a0c622863c8563 0x35fc40f463d8472 0x21e41fd886e9aff 0x1f2433487b89e27) (w 0x3c5e33487d89e2b 0x1dc4384f198fd6 0x209c0ec88089e37 0x156428f8ba883b3))) (q (q (w 0x26864d0855a9753 0x21e278ecb5d0ab1 0x11d466b4f1f8b06 0x1ade35b88849e43) (w 0x244668f89111245 0x21c643884f310e5 0x22d2495c4f31255 0x2392791c8c309e6)) (q (w 0x19944754f258cca 0x3ca61fa8b329e4f 0x128c5788a5d0815 0x120452e85589e57) (w 0x2bee0b68afa8903 0x2042748ce9110dd 0x19a46794d379a6e 0x19a443c4f2d95ee))))) (q (q (q (q (w 0x36f66de88729e5f 0x2384798c66910f5 0x22bc27988bc9e67 0x19a443f4f3591c6) (w 0x21c279cc8e71e6f 0x36f479c84f31ba2 0x3cee438887e9ba3 0x29fa3c3c9090f0d)) (q (w 0x110429a41e983d2 0x295279fc4a31e7b 0x87c6ac4a558882 0x185c2618f009e83) (w 0x129c6128309026e 0x309609b89b0894f 0x2c6a780c47119ad 0x1dfc3ea8f4386ce))) (q (q (w 0x9c412c4f458eb6 0x3d261e38e9e9e8f 0x77a7a5c1f90fb1 0xcc7508ec51d2a) (w 0x1fc5c181870302 0x77e2a584ff078e 0x337274ac4a90a6d 0xcc3aa8ee90d8a)) (q (w 0x3a540c2817d1dda 0x1fc66781df1e8a 0x152c27f8f49078e 0x77c1e58ee083bf) (w 0x3b8479f8f4483bf 0x3a7c2a583cb094e 0x3b9a0efc3c703be 0xf1c0ef857d0cce)))) (q (q (q (w 0x19c4337893083bf 0x19d43398930894f 0x199c25388791222 0x24c657a807e9223) (w 0x24c257ac8810266 0x128c52949318bfa 0x24444408af51262 0x77c7a482d90bfa)) (q (w 0xf2c4134911878e 0x24440f589c90cce 0x1fa488c3c7199e 0x244427584f31702) (w 0x77e0ef83c71e92 0x1c52488c5c70d0d 0x248c72c854f0972 0x11e448487010e96))) (q (q (w 0x2afc35f86bb08ee 0x4cc4b849318386 0x1b7636e83d692e3 0x2bd60c6818b0efd) (w 0x22725c0cc390bd9 0x81c0ad4c399df6 0x1be2750c0f919bb 0x8741a74125824a)) (q (w 0x5540674ec58442 0x9641398ac9086a 0xd3c20680f700aa 0x367c18484a9197e) (w 0x1ef433488a11506 0x3b14059886f1136 0x11a423887dd024a 0x1d445c0835106ce))))))) (q (q (q (q (q (q (w 0xf2c2c682d91636 0x8b46cf8f2c81ef 0x1fc61282290456 0x3de07b84eb09e6) (w 0x1d6c3348e9511b5 0x2e0c1e380f710f2 0x4961e5874881ef 0x1fc41e58c411a6d)) (q (w 0x7d40f581250796 0x3de1e38b8301ee 0x13ac27984e300fd 0x1f4449887ce824b) (w 0xd9c3f187d30fb6 0x124c29a41559636 0x1fc0198a950613 0xce08281550266))) (q (q (w 0x5565648f470195 0x171429a8611069d 0x55443786691142 0x11a423880330f7a) (w 0x2c6c3a88b8106a2 0x1f416c81670b1a 0x6040c3807b00de 0xce07b83c700ea)) (q (w 0x714037c0a51139 0x274c1eb87010d76 0xb640b38033103e 0x3dc1e38181030e) (w 0x4cc79f8f188067 0x138c2518c7880eb 0x13cc282807f00ea 0x1f403d803309d6)))) (q (q (q (w 0x1be2019c3c701ee 0x1e1c381415581d6 0xe9c5aa83d70a82 0x21bc44187f90cd2) (w 0x5f4762440d8b1a 0x11dc23c8155081a 0x2c6c5c0835108e2 0x55616c866d0b1a)) (q (w 0x31fc40f84371871 0x5560aa875b030a 0x103607589710fa9 0x49407984a31d1d) (w 0x13cc282807f081a 0xf1c07b803302aa 0x6043f8403383be 0x6143c541558796))) (q (q (w 0x5f43f8440d82f2 0x7ac0aa840d0e92 0xce07b803303ea 0x71407bc0a5113d) (w 0x5561eb87010d76 0x153c23585411cd1 0x223442281551242 0x1aec3a583a71192)) (q (w 0x294a0aac0a5038a 0x55479a80751ac6 0xf546ed8ac706c6 0x71435d87010e96) (w 0x200c1d3889f014a 0x59c0c381811042 0xcc43d854b1706 0x3a544704075878e))))) (q (q (q (q (w 0x5563bf887b0cd2 0xf1429a85b70d09 0xd441a78259045e 0x187431983a71312) (w 0x5f430d86171006 0x3cc092866911c2 0x1dfc0aa80f101d6 0xf1c43d81df00ea)) (q (w 0xf2c41040758066 0xcc03a81eb02ab 0x1d6334886e8067 0x77e0fa81eb0fe1) (w 0x207a12cc1eb1029 0x7ac3a4440d83d6 0x1d460c0817d08ef 0x1e441e38e951e71))) (q (q (w 0x1e423c3c0331706 0x1e1c019818b031a 0x335c3968e769263 0xfec53482d9014a) (w 0xce445988a308e2 0x24e446e88d1109a 0x61c0c08825100e 0x228a0c0c8e300fa)) (q (w 0x1c0435d81c5014a 0x201c1d382d907ae 0x1e444dc817d104a 0x24c443f8f390302) (w 0xcc471878702ce 0x7ac1e588248303 0xfca019c0330302 0x24406441819096)))) (q (q (q (w 0x289c1568c008f0f 0x289c322484b9de2 0x88c10f822d0442 0x9cc13e834e9263) (w 0x25c62e78d0913c2 0x3bc24dcc34f1592 0x31f2564ca27055a 0x109c0b0432b8656)) (q (w 0xf1c4254b558846 0x30e67a485650066 0x31e669786671e25 0x14dc2548b831261) (w 0x186a5c1cc390066 0x134263ec0f101e6 0x71435f873b0612 0x1cc73c8ed49cd3))) (q (q (w 0x31e40398e691cef 0x173c49c807f09e6 0x1f403d81870b86 0x2e0c0b383c71262) (w 0x1c32734cc390066 0xf7c25884970896 0x13442a785530832 0x1cec3a5856d0c9a)) (q (w 0x71435f86bb1212 0x187463c80731cee 0x9d46418d608adb 0x1c3631989b912e2) (w 0x1c34529856d00fd 0x61463e8617024a 0x3c407580f30316 0x59c0198e6901a6)))))) (q (q (q (q (q (w 0x3ce61c85fd1706 0x4960fd81f90f5d 0x2e0a2b6c1f50f15 0x3cc1e581df0ea2) (w 0x2a741e2868281e7 0x20847a187d08e1b 0x25c60f187dc8ea3 0x1de43c6867907a5)) (q (w 0x26e63b487610e12 0x5725c1c18d0a71 0x61461f4c398982 0xfb422a8ba4987f) (w 0x15c42b985f29cd3 0x326e09b8c9a8ae3 0x261221fc43f1705 0x28f24c2c94505b2))) (q (q (w 0x2e5c29c4b83894a 0x39e62888bb2972f 0x95270ace3d1c29 0x161c21a89df0062) (w 0x7c43d749df8b3e 0x29742518af09c7b 0x3a3e28589931766 0x1ec274ac4f90fb9)) (q (w 0x1f3a762c1ed03ee 0x8ac7a04e3d9c7a 0x8741148d349dd3 0x3c4e384880c9ddb) (w 0x23a774c2231dd1 0x32406782b5856a 0x32ae65588ec9e7f 0xba27a0c59d1795)))) (q (q (q (w 0x17042f982790556 0x80c2ac4f458bee 0x3d2621084de9e8f 0x40a7a6c0e90201) (w 0x3d3e0ae8163065e 0x1fda71ecec51c79 0x139a762c7d903da 0x1ec27a8c039006a)) (q (w 0x2f8a7a9c1e703ba 0x1ee4171810b06b2 0x75c104820b0fb2 0x96612c889697c7) (w 0x3d5644b81fb0f79 0x324a7abc1e30f9d 0x42c47d4c9386be 0x18bc5744f599b6a))) (q (q (w 0x1f840fb87c09eb7 0x174c67b4125824a 0x3d762fc85f70b52 0xd227afc5a917d1) (w 0x7747ab40ed81da 0x3d5e14a85c28693 0x3d86243820d0ab9 0x3d8e40a81e70f79)) (q (w 0x20627b2c4031295 0x77e0ef87fd03ba 0x5727b3c9910385 0x2d927b4c0f9024e) (w 0x11c44104f6b8b9e 0xb641e94f6d902a 0xc344af8bd29edf 0x3dce25b83d89ee3))))) (q (q (q (q (w 0xd243e881ed0fe1 0x36c66d888a48693 0x20227bac28312b5 0xd644324f7783ba) (w 0x91c3db4f798fd2 0x4c45cd4f7b8f8a 0xb941738af69efb 0x3e060858e449eff)) (q (w 0x207a7c1c9751a39 0xd6c53a4f8583ce 0x2364123886494eb 0x377a7c4c2d91f0f) (w 0x3b541634f8b995a 0x26447224f8d85b2 0x25417189d89323 0x3e4608589909f1f))) (q (q (w 0x3e4e3f881f10f65 0x225a7cac24714e9 0x7d445e4ec79d8e 0x7ac4124f979006) (w 0x7ac4074f999182 0x9d46064f9b90ba 0x26ce6b089b2981b 0x20527cec5a90be5)) (q (w 0x23e46d94f9f93b2 0x2ca61b38b289f43 0x29927c9cf531f25 0x9d46794fa398a2) (w 0x1a0c1968cf29f4b 0xfcc31b8a8b0cbe 0x19fc46785db0bba 0x3e9e1f4851d0c6e)))) (q (q (q (w 0x38566ca8e15101d 0x257a3d0c7a109a1 0x29447e4345868a 0x174c68985f692bf) (w 0x3eae4cb84d69f53 0xb601c802d0869 0x36ea627cc4f0e81 0x365c4564fad848e)) (q (w 0x1efa6cbc81710b6 0x2540e34dcf9b9e 0x23a27d8c6c51f5f 0x11925eac70917aa) (w 0xcc43214fb39e52 0x25ba321cae91cfa 0x1c5a7dac09505c6 0xde27dbc4fd0a06))) (q (q (w 0x251c65343798662 0x10cc3304ca782da 0x3eee05284649f73 0x197c1a783c70621) (w 0xd3e229848c8623 0x71a155c2ab1f49 0x249472241218242 0x3e9612e82c4924b)) (q (w 0x17c153801d04d1 0x2ec05e81c501b2 0x7618d8093038e 0x19c014825d1945) (w 0x71416482c701b2 0xc6c362869f038e 0xa4033869480bf 0x71416482c701b2)))))))))) (q (q (q (q (q (q (w 0x29435d89191c8a 0xa9e2ee8c8a84d3 0x93c2d0836f170d 0x2e1e31b8ae886df) (w 0xade58582b71549 0x37ba5bdc26b16f5 0x17c1eb4c8b9f4a 0x70a02fc70907b2)) (q (w 0x356083814f01aa 0x89c1a983a307a5 0x91414282890d26 0x1a7c16482c7047e) (w 0x3dac47041078e12 0x10dc1f980bf1402 0x32e461f8a83035a 0xf24467872f1d3e))) (q (q (w 0x2fe450809102ea 0x3a7c61f8bbf1855 0xb6447083c9119e 0x24405f8107059a) (w 0x34c07c817503aa 0x219c424888f119a 0x1f241e4887d0796 0x1fac0fa880503f6)) (q (w 0x7ac41181d703f2 0x2ac0548776817f 0x5d60bc81d4820f 0x7ec3e480bf020e) (w 0x7ac41181f5100a 0x110465c40bf83ae 0x48c0948777020f 0x208c3f58805017e)))) (q (q (q (w 0x2fe0f581f903ea 0xb1a144cceb1d3d 0xb6c6c9846315de 0x170a577c8a10f92) (w 0xf2474f4ca388b2 0x6b40ab80d09bdf 0x233c3ba4157810e 0x3a7a7d2c0bf117e)) (q (w 0x6b407e83c91342 0x20140f3882308b6 0x29e47d287c903e2 0x149c28f88cf0e62) (w 0x2fc45f81d70ab2 0x2fc45f81d70ab6 0x7c4411880502f2 0x26867d287c903ce))) (q (q (w 0x3e9604081770359 0x345425e81790a6d 0x1f2440285590ab6 0x78c0fb81ed1046) (w 0x2fc45f89a10fd6 0x2a5a4d0c8cf03ae 0x239c45883a11652 0x147428586830fd6)) (q (w 0x22fa594c4c30a3e 0x23844508b291df6 0x59c0bc88231462 0x268429a8537086e) (w 0x12f414484c309d6 0x356e6ad8c3a9653 0x6cc0d781fd0119 0x22fc2c18d5a9f7b))))) (q (q (q (q (w 0x3a42558a5d1786 0x1a142e385b71f7a 0x108c27589a117ce 0x30b447083f3085e) (w 0x11c45fd4d5b919e 0x22fc4738ddb1f7f 0x245c52e8bc30fd6 0x364a7e0c4eb119e)) (q (w 0x26ec04881d503fa 0x12ac0778a61117e 0x23846ad83a11f82 0x23cc29b88a1185a) (w 0x32e40bc8437087a 0x268446783c91d3e 0x2382530cb2909d6 0x10f44508c2d1df6))) (q (q (w 0x10dc27589a1119e 0x3f062dd86849ab7 0x22fc5308d5b1045 0x3bec2f988e09ab7) (w 0x10dc1cf85bb1f87 0x3f0e21b8fc29f8b 0x91c166811d1b75 0xf1c46d85f910ce)) (q (w 0x3f0c2f085b71a46 0x3f141dd83b719e6 0x3d41f988a1085e 0x3a7c2558533087a) (w 0x268445f8d5b0512 0x23cc530882309d6 0x356e4588b29119e 0x2aea7e1c6c5038d)))) (q (q (q (w 0x43459384d31bd2 0x1cc406988a10fd6 0x3b645d384930956 0x212444788cf0512) (w 0x2ca427581911342 0x356c4588a611046 0x259c7d188e68513 0x1c042318d6511c2)) (q (w 0x1b0435d890912f6 0x228404a8faf0d7e 0x4343e484eb119e 0x1c045178a6a9577) (w 0xd9c35f86bb1212 0x82455d87ea945f 0x356c144855b0416 0x298441189a11162))) (q (q (w 0x2ca446788f3086e 0x144c22a8b5c8513 0x2ce2535c8cf14ba 0x1afc35d89090e02) (w 0xb344f28e509577 0x3a8a59cc9a107b2 0x19442a9854f0896 0x1c0c383890912ea)) (q (w 0x223c46683671672 0x19b427581911342 0x103c4738a6b117e 0x245c3f58b2907e6) (w 0xa244678b5d08aa 0x29ae21e8bc288ab 0x115614488cf08aa 0x313459cc3c710cd)))))) (q (q (w 0xbc43f5882306ce 0x13ac4d08fc5014a 0xfcc21788f31046 0x5126adc8bf119e) (w 0x356c1d083671862 0x2f0c3f588bf11ce 0x10f4450891714ba 0x11544748e9f0306)) (w 0x13ac4d088cf0512 0x144ca611652 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14647012050793696149510),(7,1026919682631073927),(9,1026919682631073959),(10,1026919682631073939),(11,657604719695413264),(14,3189376807222061793794119817057440753223196689),(15,1188999232510689289),(16,17678366104435189346673272208154565777410110947572537050144782),(19,827042477460455760500823244872),(21,117660227911766),(22,8560262142083443318919),(25,9150666050926625734753),(31,1085497817962438868),(43,954875282531164297),(45,941344690761965702),(47,1072086299601816092997629239310),(55,126450682552335),(57,138550948642846),(58,12483190862),(59,9150422813659485626426),(63,14362820694),(87,10604380303),(88,963870386419859607),(95,133048558166049),(102,72845455256526777952116878),(106,708186330525489717430808944659),(110,465561775529117575319551556915063255744546),(112,34457485285851971472023562),(113,4316911943906366947368),(118,102266997989527),(121,9150620989088540336225),(123,131948911779855),(125,64383048328715367900954771),(131,10671595659),(144,1771076599854733115406),(146,123155504037921),(149,1121528813937164464),(160,55616823422433217888854151),(161,963870386017198219),(162,544988887400284185),(170,131953677172766),(171,4401797929012697430016864908681361),(186,720663362091008142),(192,626472622171585122908642083016),(206,212523165492200682788326650029407069528578917757329434),(207,6715331001493094449206),(224,299598114081900267279946555406),(236,9297870667660967288857),(239,123155906789409),(240,36573216146123571549315086),(244,12987016787981636984849),(270,91819019944070),(271,94018043199622),(272,98416089710726),(273,124804368777350),(275,14905419600110310195234),(276,92918531571846),(277,95117554827398),(278,99515601338502),(285,23757471843),(292,626472924403067048163498590353),(294,10847144912192706764806),(298,100066833784966),(299,126456052383911),(300,123155906150433),(303,716156463526002742),(304,7302553858654636807934968194465862),(308,1022662088029662530511866953759),(324,8929201524405529821298),(325,1342104577746755594),(328,9150404799260976144438),(330,102266125508746),(337,1013428126947156118),(338,500916249596007452038377671161135122415682),(339,1139543210836074669),(341,8929057396574412693618),(344,1067478468093370536),(346,918831641232777354),(347,1121528813870252205),(349,1121528813870096557),(350,1117024664621293736),(362,1657391190910009385),(367,1441182120080048145),(374,16107577488),(375,123709554942107),(377,9335137999114659856584),(379,1139547611231740086),(380,1094501717406695558),(382,11289920813158069854226),(383,11289920815357093109778),(384,1139544311891157173),(387,1008923974476701785),(388,1654867),(390,837769598330101906),(391,1089971177462849682),(392,75263602214811197378969750),(398,563003285641297949),(399,931043344219167655751412547668),(402,1117015863091470423),(405,16980025523),(418,102266997989522),(420,86871888822305),(423,1080987069898645704),(426,1085495067303846033),(430,5829855740962542395422),(436,2434136757675242939008448914014232),(439,72846303851798961763590289),(444,1103483625746530456),(457,1139544311555858619),(462,131955691233424),(468,1441220604195110944),(474,2515266397298923014271456770277404),(498,14794739153262386675778),(504,9335174029561080512725),(507,3579060206902842753046),(510,9335156016812308357286),(511,12027736550504451858438),(517,1035946675981140168),(518,1035914782559707169),(521,7302553929377092452842147573727270),(530,1121514518809747640),(541,181424519471114),(543,13758849163),(551,563003285641232413),(555,62871706699349633019265160),(558,9334975841487306236045),(571,5829828728713110102049),(574,2028478670243140771177216585777168),(576,8412728725739240947857),(578,1085492869623087313),(583,123159598211216),(587,1522279351851835410),(595,4612212992916010172448),(603,136351656902713),(610,12322888965331752706065),(639,1117015867252736089),(669,963853889651286094),(676,307039356319737415769300418588),(688,4316799350066922192914),(690,16242229475),(691,15838961803),(694,5756041752418271895585),(696,16175112400),(698,1026944420635943057),(702,9150422813660022513722),(711,2454431560583041301546289728946210),(714,931042135182645058132356423741),(715,13282160193960348811304),(716,13282196222757367775272),(717,13282196226605859799080),(727,1117024664621465768),(728,1080992019110232232),(729,74962293209726508034818248),(730,1117024664621220008),(740,2535581007851665260734022372622370),(741,1654811),(742,37480722217142522764345388),(751,9187564032779745624237),(752,1135039063399170220),(760,9335174030106943537182),(765,1026919683100868776),(767,931039112868091513011654033446),(769,93696068076206599713513494),(775,1121529912039489715),(784,13872496542212319518776),(787,34712057819312087065533747433496539737798016901154),(788,13724936101522781667380),(798,76473708765689469635887285),(799,9335169527061367193780),(800,1117027414004367540),(801,76171514204273961841918163),(802,9298276039463032750258),(821,213863334035514),(828,7627097172625338603273428251639856),(836,14351864145614343323654),(837,1008893738108371040),(838,14499438098204019736582),(839,14315123789751604543522),(840,2312442300355490579888528234397714),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,3449143),(845,3023169),(846,157783140122638),(847,3547439),(849,3350793),(851,3481873),(852,3514641),(853,3547409),(854,117653515788303),(855,3449113),(856,3547417),(857,3186971),(858,163425615864559321056148537350),(859,188030850195478),(860,3416349),(861,3383583),(865,963869287847886934),(866,3547423),(867,14499591230488700059682),(868,14647165183078376472610),(869,14794739135668052885538),(870,14499591248083033849922),(871,217711624732730),(872,1139547611231617208),(873,3186983),(874,6044886001461046055642087851098151),(875,3186987),(878,270242368740180000),(880,3481903),(882,4169432579003291844622),(883,3186995),(886,3055923),(887,1589801458478759958),(888,1121521666641985696),(891,3547447),(892,80273610948686),(893,2629947),(894,32987429388305),(895,80273610948675),(900,3547457),(901,3187043),(902,1139544858627047580),(903,219910647988282),(904,1049465171511795922),(905,222109671243834),(906,14942313105852063088706),(907,15052993570294320398402),(908,3187015),(910,139104933011629),(911,3187019),(913,13098692538595090726982),(915,3023183),(917,24181431311140196295327758),(918,3514703),(920,1026944424662892697),(921,3187027),(922,2908499),(924,2810177),(925,3449175),(927,3514711),(930,3318105),(931,16175087821),(932,711649014735487006),(936,594258977035212500397350715422),(937,127004197142558),(939,3252579),(940,3285347),(941,1035908187906162790),(944,3383655),(945,2941263),(946,3837386676579871416342),(954,125359426314385),(955,1089951383434608754),(958,34155991682695765881520145),(959,1080944184179867760),(960,15167996043),(963,7674566190327542120463),(964,1549697656571709014030),(965,702641815480746012),(967,1896081971361808440),(968,1116972981198831736),(969,1616858794464968760),(972,3579064710499651502097),(973,3579060201952221806617),(974,138549068783646),(975,224308694499386),(976,31435871780660690543067206),(977,299616552525258930575983132742),(978,1121530463943147702),(980,3416445),(981,166031557738513),(982,3383631),(986,65288746582760457151651976),(1002,684627416971264024),(1017,9298280542513911234761),(1030,1441184320109936669),(1045,819735405792378934),(1047,837749804301860922),(1049,1445717610041311280),(1051,9298276039463033012434),(1053,14315123807345938333762),(1055,1008886590141939808),(1057,282270278373146871828672757766),(1059,4464634531228745654297),(1061,9335169527061703049402),(1063,133605831123122),(1065,1135006073687965820),(1080,8265105217604838694970),(1116,1008905284121591904),(1123,1035926881885814886),(1125,1080962878159519856),(1131,16309330098),(1142,133605160050886),(1143,1639378441399271468),(1144,12322934001327489499206),(1145,1026940026280878283),(1146,1360113478563782673),(1147,2941249),(1148,2629919),(1149,1445673074652561430),(1150,26599578080260235488075790),(1151,3837386676579334406158),(1152,9150621011627119288416),(1153,1117015865104793657),(1154,2941215),(1155,157783677075488),(1156,3449209),(1157,3088705),(1158,1445722008624889912),(1159,4464634540572849602592),(1160,139104597016685),(1161,9150593986187708997784),(1162,133606233923782),(1163,1026940026482163865),(1164,3383599),(1165,1697874653785276430),(1166,36574286124867380446691360),(1167,36574286124865180886564896),(1168,1585320401054597151),(1169,13872496542763753201752),(1170,34155733468823773904101398),(1171,34155733486838172413583382),(1172,36573843362457421347078166),(1173,127243907148985244444270679),(1174,133606166577322),(1175,36573843430029008950460454),(1176,9150679567770338803846),(1177,594245071879327059109264850984),(1178,3481959),(1179,74962256293719262832951494),(1180,16309215434),(1181,1508768004556062768),(1182,111526358554691710335696904),(1183,307042076661049923723839471650),(1184,1360143716006101034),(1185,8744526868602383892494),(1186,175929444204576),(1187,1445673074652561422),(1188,1080949679992578107),(1189,8412683683694915035271),(1190,123155906691105),(1191,124523824041332732282142752),(1192,10551785325185745502233),(1193,1396182408629731366),(1194,4612194957624632229926),(1195,118211527385238),(1196,36574286196933771651383344),(1197,1771076599854733148174),(1198,10551974489564368805902),(1199,26599578120813522922496025),(1200,1544791303614152742),(1201,139104396050640),(1202,125359426371738),(1203,931027632500442595834974175257),(1204,1121523864993988761),(1205,1139547611231568050),(1206,139104396001482),(1207,2213825479221526577166),(1208,83568118472735),(1209,55314591967526261657600136),(1210,3514721),(1211,2892097),(1212,11843372698606636367901),(1213,3481935),(1214,2951834876849242325006),(1215,29319845686869884500394006),(1216,86322065752122),(1217,1134987379708313724),(1218,508937546768842766),(1219,3383607),(1220,4464634531777025081376),(1221,11843201539279130247199),(1222,2029358041783033077782),(1223,2810167),(1224,23878351220444054044270614),(1225,2072805),(1226,9335065930524431892640),(1227,2810143),(1228,26599578080260235488083990),(1229,3383639),(1230,3088727),(1231,10588822942266880737311),(1232,16241279009),(1233,151046518514938761147261861910),(1234,1292563332980850710),(1235,2810191),(1236,1117010367546572857),(1237,9150593984536427307062),(1238,1544788004408262687),(1239,3514655),(1240,118761685434515),(1241,76473745663674068514472104),(1242,133606502359210),(1243,270242368471695374),(1244,108505704541429080116363312),(1245,34155733468823776722681870),(1246,29319698112943135964528654),(1247,29319845686895725640941582),(1248,9298280537558256320614),(1249,1139547611231748312),(1250,2744607),(1251,9187528005075795230806),(1252,12281397278),(1253,139104530301141),(1254,1544778657955364878),(1255,76471494575347752208039968),(1256,138548934582331),(1257,1035930179346415677),(1258,1089973374874959933),(1259,13208413754460270542886),(1260,2066251526631850164238),(1261,1771058585456223633422),(1262,118211795427475),(1263,72846304000435343800713398),(1264,9150670557827942449320),(1265,16711983288),(1266,132505715417264),(1267,3481969),(1268,1914091971019407408),(1269,23879015370781403396653070),(1270,72846304000435343800713352),(1271,13557538989),(1272,16980222140),(1273,175925618802705),(1274,13557252179),(1275,10335445067),(1276,819717261098623030),(1277,1441218405239021600),(1278,136351858475181),(1279,101716705247376),(1280,12322934001327489499150),(1281,68916704763853643288092822),(1282,1026938926702100680),(1283,65289669010057027776749704),(1284,2029367051181713702926),(1285,2028404384168011861222355525255174),(1286,1693488165703065656),(1287,13872496542762679066649),(1288,270242368740130830),(1289,175934544478240),(1290,136349642858551),(1291,14094393503),(1292,13872496542762075086873),(1293,1612345298024710199),(1294,1103514963975757970),(1295,15167873163),(1296,36572072326404258522251296),(1297,1441218404903288849),(1298,13872496541113814548536),(1299,139104396001450),(1300,16980476021),(1301,4169450593402338279456),(1302,16980541501),(1303,10589570575541299576857),(1304,16980541681),(1305,508966138500431886),(1306,118211057508499),(1307,4169211886127802425366),(1308,2213861520664204410902),(1309,16979501165),(1310,14094393491),(1311,16980476085),(1312,16980082797),(1313,16979435581),(1314,1085497268072218825),(1315,1396172513092231218),(1316,132506722107441),(1317,108208048433055081740124230),(1318,139104932765884),(1319,16107307057),(1320,2292179711696996176202508521848911),(1321,1035946125889290374),(1322,133605092442251),(1323,3449191),(1324,118211594215559),(1325,1139536064614637756),(1326,1026944424662982860),(1327,851282596235452572),(1329,68917073725762763497234582),(1330,1121521666642092236),(1331,1026940026280837319),(1332,3579060207452397232153),(1333,1121521666105204939),(1334,14942159955973921456143),(1335,9298167906338033598497),(1336,132506251952273),(1337,1049464071731683532),(1338,127248408177052279909048358),(1339,136905573728361),(1340,15101141152),(1341,139104060383445),(1342,119311374540934),(1343,12987016787981636993041),(1344,133605160050838),(1345,1679514),(1346,16309199002),(1347,12986944727638752886809),(1348,1121530462063894697),(1349,136905573990569),(1350,118211594494102),(1351,819734300642762767),(1352,15089999657227509891106),(1353,1080982122229792827),(1354,26599578134303431016529942),(1355,10551929440923711389721),(1356,1094498968359362743),(1357,127007620407462),(1358,16980541613),(1359,16926990841650492131688462),(1360,1441220603993653277),(1361,1080987620124303517),(1362,1121528813870252208),(1363,1544788004408262688),(1364,29319698144468883111936022),(1365,29319698112917294823981070),(1366,9187573055923462873301),(1367,1135009372759752872),(1368,1040432130444902538),(1369,16980394189),(1370,29319698112943136233275424),(1371,1292563883072307222),(1372,16926990841650492131721238),(1373,10589570575541366882336),(1374,26599578134303431016497166),(1375,29319698112917294823981078),(1376,13577312604388730871887),(1377,26599578080272879938953242),(1378,1292595222710714416),(1379,12987052816778052313120),(1380,1139543212044034234),(1381,118761685926023),(1382,100954161410866409458188302),(1383,1657386792527863887),(1384,1585386372356341792),(1385,136904298914000),(1386,9335174031210213744855),(1387,10551929453568162258970),(1388,1094500067938238664),(1389,13208413754460270772294),(1390,1121523315976634537),(1391,1121523314298642585),(1392,1080963972637270070),(1393,1121529913046130869),(1394,1094502268303753416),(1395,1044962122311319752),(1396,1121530463808970968),(1397,139104933011692),(1398,1855536378965262368),(1399,827035229071301988495276253264),(1400,1720525),(1401,1121529911972389045),(1402,1080966725309087856),(1403,837768498281513018),(1404,36574286156395326617550880),(1405,279798327746243231345021263889),(1406,1121530461929537689),(1407,118211594018951),(1408,11437373169657520209951),(1409,9002984002601855721625),(1410,4464580488581496635424),(1411,100949475365906288218857546),(1412,125358554308808),(1413,1121528814205984976),(1414,123709018054801),(1415,4464634531777024884761),(1416,10551893412126692425745),(1417,1504311682318065678),(1418,1441214006856777753),(1419,123708816728209),(1420,1445722007819452472),(1421,4464621029226359226400),(1422,72846488431799447536992288),(1423,139101979893948),(1424,76473598058137451399413792),(1425,1261651),(1426,679963),(1427,26599578134303431016529945),(1428,1089990421130748018),(1429,34156139369251542462447686),(1430,139102516830396),(1431,139104597008541),(1432,9298253519815964197066),(1433,118761685827607),(1434,12618009843415447429145),(1435,2434166482744992868098160277864488),(1436,133053457252406),(1437,12655605911796836663328),(1438,2271889873848535090615370251567138),(1439,13557522591),(1440,127243907144476693860114454),(1441,1116992773615460380),(1442,9335174027361922941128),(1443,1720395),(1444,680011),(1445,9187564043226314358984),(1446,4169432579003828797472),(1447,16980517045),(1448,1139547061408858324),(1449,837756402579759239),(1450,7416487435122425118868),(1451,139104597450957),(1452,931039717331005828323848421448),(1453,972895731106177177),(1454,1139547061408858329),(1455,1441205211099496473),(1456,1085494518957547718),(1457,132506990485703),(1458,132506990485680),(1459,74054676273597726984421512),(1460,76171477315283916290687186),(1461,133606166577325),(1462,1139544311555875029),(1463,1139544311555596466),(1464,1504253408134668358),(1465,8296332496021207130562548075782162),(1466,103375628089503363965288518),(1467,968389381894381703),(1468,8412728725739174199456),(1469,297137347494716231541116469282),(1470,36573585126071830688759840),(1471,1094492920508293259),(1472,34155991763778153507848224),(1473,14429937811),(1474,1532043),(1475,9335174030110903435477),(1476,6774522901905032740218755923238930),(1477,1504313881341321230),(1478,1441220608087490592),(1479,124258371199115),(1480,1851531),(1481,1302667),(1482,127008761258150),(1483,139104060260539),(1484,118211593429015),(1485,1040450275608019079),(1486,1139543211306008777),(1487,139104395927753),(1488,1139544311555645621),(1489,63475173277808086433841299),(1490,133055269994698),(1491,16242098381),(1492,1085492869622661273),(1493,12618036865563303231567),(1494,9298240001318688735419),(1495,1085492869623111840),(1496,1261643),(1497,9335169527060830519496),(1498,1139543212379734217),(1499,1040450275608092807),(1500,6774572421017909044438524787998786),(1501,1044962122311057576),(1502,1121523866068074712),(1503,1085492868750647441),(1504,1121528812594897041),(1505,1121521666105204940),(1506,102266125508763),(1507,1017926229285093531),(1508,1040450275608289415),(1509,1044962122311344342),(1510,1121521666105114777),(1511,1085495068646342861),(1512,16980197549),(1513,65288783476248604570755208),(1514,130875518222230543722283040),(1515,14094147731),(1516,16980074669),(1517,139104932552885),(1518,16980222139),(1519,9335174022963138322619),(1520,53199119357155448965939336),(1521,4564002723181297032928555589623839),(1522,139104060022941),(1523,16979959965),(1524,1121523865061089449),(1525,1121523315305275561),(1526,1139547611097399465),(1527,65288746528717261354746001),(1528,75263602025646816876478609),(1529,9335137996365880893652),(1530,132506721067057),(1531,100066161770511),(1532,133605830877331),(1533,1445708812606111776),(1534,12987016787981637378080),(1535,1121529911972421813),(1536,9335169527061702738093),(1537,1360119526280503334),(1538,1121529913449177304),(1539,15101263953),(1540,13097638680886774136866),(1541,8892380107599735521449),(1542,76473745663680668939722921),(1543,1134986279256858705),(1544,124258371453066),(1545,851282596570955932),(1546,9335169526510806311126),(1547,15089945614031377539106),(1548,139104530112700),(1549,1288114707726852110),(1550,10551929453568162258958),(1551,139104396050513),(1552,100066833784975),(1553,9335115453075754942620),(1554,118761685704851),(1555,1121529913046376658),(1556,1121529914053157080),(1557,139104395854000),(1558,1139543212178481356),(1559,1085495067505270953),(1561,1117015867454570701),(1562,851282596369686674),(1563,163425616491775641710397349894),(1564,65289853522512868277403784),(1565,34156139369260888915304480),(1566,12987052816778589241376),(1567,14295490707),(1568,16308740243),(1569,123709018071185),(1570,1139547061408899277),(1571,1121523315305160857),(1572,5903674262249538740366),(1573,1139547609419415733),(1574,16926990841650492131713038),(1575,1544765462204956694),(1576,9335174030109963845837),(1577,9003105600339402604630),(1578,74962367014717751138255046),(1579,116009685147786),(1580,247605539200120032794440384522),(1581,819740897712545809),(1582,1441220603456782365),(1583,102266796220470),(1584,13208337187767973437495),(1585,176474837827598),(1586,123615100291544634567647238),(1587,1441220608355901472),(1588,1747451634491203618),(1589,1819509228529131554),(1590,819754099772031030),(1591,11289970354952994185234),(1592,819738701575143457),(1593,133605831155925),(1594,139104060137629),(1595,1967611635298214628990811881299983),(1596,1135033562417520711),(1597,133606166700245),(1598,133605830647955),(1599,1654931),(1600,9334894762398818926739),(1601,16979992749),(1602,86871082917903),(1603,8966158076695654613196),(1604,1121529913046163637),(1605,50180425894265383714990096123265630242),(1606,13245271208861257801798),(1607,8265118744350733107257),(1608,972895730300936330),(1609,571996609764109550677863374870),(1610,1008921229120831632),(1611,98416425255046),(1612,8966135548799832473746),(1613,1035946124077326470),(1614,1896081971361939512),(1615,133605831139506),(1616,8966135551548611543186),(1617,114912724074666),(1618,1040455772025569414),(1619,17833426870879088896253966),(1620,968361341193633816),(1621,73450766964290252902662348),(1622,11031603344631304355874),(1623,128107534688406),(1624,1445686270402904102),(1625,127008760782983),(1626,1657452763561164848),(1627,1040450275608436886),(1628,13557293213),(1629,1657439569421631536),(1630,1035951071812124711),(1631,1094500067468443802),(1632,139102516641946),(1633,1121528813870399654),(1634,9039449580055130734624),(1635,1121528814205796553),(1636,1139547611231699126),(1637,16980541645),(1638,15168282794),(1639,138554572750960),(1640,16912957518),(1641,10604380175),(1642,138550948528144),(1643,12322888959833724805134),(1644,13577312602188029493265),(1645,12617969311018801094687),(1646,55616380669045303128760456),(1647,8855274911783164182555),(1648,138553499009120),(1649,12987070831177165439005),(1650,16926990832643292876972046),(1651,132506319167658),(1652,202317723697256),(1653,14094393501),(1654,1400971),(1655,12462851243135096229352136712359469079),(1656,26296202859679909463449614),(1657,1089970077414260850),(1658,26296202859679909463449626),(1659,810742502202261534),(1660,1040455773099180166),(1661,133606166544550),(1662,133606233923750),(1663,1860043827621675046),(1664,139103388934314),(1665,131951059804241),(1666,8892375604000980631728),(1667,15237447497483620065294),(1668,139104396050608),(1669,8966153565944704819334),(1670,1139547611231781052),(1671,819711762869313590),(1672,65289927304997658451706002),(1673,13557440685),(1674,1026944424327389329),(1675,1008925627905581208),(1676,16175112368),(1677,1286283),(1678,12987016787981905813536),(1679,13577348635934797389872),(1680,1657391190910009447),(1681,1085494518957547689),(1682,8892141388778314014750),(1683,65289410570967669760229521),(1684,26599578134329822517215302),(1685,111232982460225891686809632),(1686,1612380482799722566),(1687,1135033558256771143),(1688,1121528814205984944),(1689,139104395690157),(1690,9150666051479267508390),(1691,133053390503966),(1692,1139547610761617589),(1693,945858186933665938),(1694,1085492869623120084),(1695,139104596959389),(1696,139104060022955),(1697,1139547611298726069),(1698,139104597450940),(1699,139104932790453),(1700,9298276032309361516649),(1701,133606166700233),(1702,129757540204716),(1703,112713499254954),(1704,1121523863249158325),(1705,1008885488952279121),(1706,31133049948876931300982798),(1707,9150296691430516383774),(1708,1135039062660710570),(1710,1116991675178483832),(1711,6715326496793754263686),(1712,124806650757288),(1713,1080982122230399088),(1714,1089950282312196177),(1715,9150548930945954291766),(1716,13872496542763753201720),(1717,133605160050823),(1718,123615100178952994481725446),(1719,13557522589),(1720,1400667318371532822),(1721,12618036865013211848726),(1722,136903225057464),(1723,122407429003676895716900930),(1724,5829869268256850755614),(1725,8523413693229625057414),(1726,13208413754460270772262),(1727,1035914781552861214),(1728,127004197232670),(1729,4464580488031405129753),(1730,1121521114201645228),(1731,133605092581515),(1732,1026919682631098536),(1733,98967590600782),(1734,126456051646503),(1735,9187564043226314096808),(1736,1139547611231748280),(1737,133050571571215),(1738,963870386016215063),(1739,4665484102188652691194402668986382),(1740,7896044219949998620695),(1741,8486186851288941322263),(1742,1117019163639873575),(1743,16309215386),(1744,133605092892873),(1745,1504245711217672223),(1746,12322888959833657655327),(1747,11437373169657520111647),(1748,411077715929231053555777610326019267510278),(1749,1000352269497775493411879796768),(1750,8892294512816187121750),(1751,139103389049005),(1752,138548934721597),(1753,175929444237344),(1754,1441184869798633497),(1755,11437247068317056942099),(1756,123151745015823),(1757,2914801757321091604502),(1758,133055940870240),(1759,30788406132753),(1760,13208332681419566997559),(1761,16711983320),(1762,131953811923116),(1763,1035914785915191329),(1764,1121498023584800846),(1765,9150688561780017922200),(1766,1288047087694594065),(1767,963857191340261391),(1768,9150675054829426393177),(1769,133055269281878),(1770,2535600817311252396811032652480546),(1771,1950111968992362521),(1772,122408351372412926619615298),(1773,1441218407722090521),(1774,132506251927697),(1775,11143175525098584375334),(1776,138554707198038),(1777,123315045737123898500644930),(1778,127008761258023),(1779,1040455773099180175),(1780,1602473784304346536324238242103311),(1781,117570471193471488694116358),(1782,8523422707027896008870),(1783,16913416351),(1784,963832449174519889),(1785,97020909219052508233990176),(1786,1121530463808970936),(1787,13872514559910437388341),(1788,15839371434),(1789,16174915754),(1790,134156727935186),(1791,117653515804703),(1792,1657386792259280913),(1793,75264598474125008059506897),(1794,117570471175457090184601610),(1795,1139543212379472041),(1796,139104933011644),(1797,16980517052),(1798,529893348768813499840763961478),(1799,1022632166377712273343293677590),(1800,1292566082095407129),(1801,76473708765682324487798937),(1802,963870386419859479),(1803,133055269781590),(1804,15237406969485557424159),(1805,139102785282236),(1806,1121515067961442473),(1807,9335137972723561889948),(1808,1121528814205984849),(1809,139104060121269),(1810,30225580726326077035995175),(1811,5132066196407472442726687203328169),(1812,76473745654671270527910088),(1813,139104060055725),(1814,1121521666105106585),(1815,1360107979998871563),(1816,12987052816778924843040),(1817,9187527987483609186358),(1818,3210003715043029680153),(1819,819738704729284624),(1820,1085495067505139857),(1821,8412670170694258139277),(1822,85772108693537),(1823,132506319282349),(1824,138548666589208),(1825,133051108532248),(1826,1288072926284996630),(1827,10551929466762301792281),(1828,138554706690072),(1829,1135006073687965811),(1830,1121530462130839705),(1831,1139547609419391129),(1833,8855256872091256086551),(1834,8560329705972183736487),(1835,1445717610041507888),(1836,1000352270272777460025936576541),(1837,8892357563211104788625),(1838,355817358729936913),(1839,1116992772810154000),(1840,76471494575357099600445472),(1841,1139543212379414673),(1842,1135039057962598461),(1843,4169401060405050540064),(1844,133056813514957),(1845,2515266397298923036788905084207132),(1846,123314123386407213708361757),(1847,138550679396406),(1848,1360120626530353166),(1849,15238032978630190686263),(1850,36573585126071830688751648),(1851,138550948642831),(1852,626472622208469602207874605268),(1853,1085497268139008167),(1854,1121528813870317752),(1855,6825511497648914481166),(1856,29319661111355401872654367),(1857,4612231005115496464416),(1858,6936754982421794078865),(1859,11807051246232075173920),(1860,163425616196627736531044548614),(1861,8928926761944420720733),(1862,837749804301860979),(1863,9335169517714243510472),(1864,16241868878),(1865,9334831712004035788945),(1866,684613669787197518),(1867,7859033637662647066764),(1868,55617266144289887205113992),(1869,9334867740801054752921),(1870,102264246083600),(1871,16913416378),(1872,55616380669045303061651592),(1874,1139547611231264925),(1875,65288783476248604570755222),(1876,2914887322415409610766),(1877,1085470326144606353),(1878,85771571437601),(1879,1121529912375025817),(1880,68623707732133345900019043124610875426),(1881,13872496536165609562167),(1882,13208332681419566997542),(1883,9187582064222027743432),(1884,1598832846787977250),(1885,64684505060910222651138134),(1886,136351656296505),(1887,6825804267362915573792),(1888,1139514620849135674),(1889,9187311809207024689182),(1890,837755302798901281),(1891,123155771932705),(1892,5030572426815351926442546225660040),(1893,65288783422209257534333078),(1894,15168135307),(1895,1026919682966642856),(1896,1139547609419407541),(1897,931005871798895159290219675704),(1898,102265185058831),(1899,138554706378811),(1900,16913416251),(1901,133057082081485),(1902,111611772813446),(1903,127558852329543),(1904,86871619936289),(1905,8855473044873370263623),(1906,1116976276981882958),(1907,9298275989428407902297),(1908,1135039057291722886),(1909,9298275991627162722397),(1910,74962256293718157952106630),(1911,5132066197314019215469570044534936),(1912,1139543212044009644),(1913,75264524430413293931511944),(1914,1089950282312065105),(1915,138555109081147),(1916,138555109621880),(1917,34155733468823776722681887),(1918,16912375886),(1919,720662262378037309),(1920,100949475365906288218857486),(1921,684609272277508120),(1922,1040455771018895529),(1923,138552827338838),(1924,163425616196627736531044589574),(1925,8855401009271242760281),(1926,133605092483211),(1927,16913416331),(1928,12322861933837510909966),(1929,1950091078002802717),(1930,133053390389264),(1931,102264782872600),(1932,133053390454808),(1933,9150548933144977547322),(1934,9335169527061367496864),(1935,8560307172581151916090),(1936,100949475365900790123339790),(1937,9298167937122211668057),(1938,138554572169328),(1939,138555109081203),(1940,118761684787223),(1941,8966153573096564121800),(1942,1089973376486047912),(1943,126456320385126),(1944,131953878524016),(1945,133057014612080),(1946,9150666047630171045977),(1947,136351925076083),(1948,136355683713144),(1949,9150593984536695742522),(1950,1720459),(1951,515044717463179285298995609736),(1952,9187564043226314383574),(1953,4464621029226359029785),(1954,1085497267736674448),(1955,123709554942105),(1956,972895731106586825),(1957,837753100084658209),(1958,954879131560116373),(1959,534854175943384603354314457224),(1960,118761685377159),(1961,85771570913311),(1962,123154966626337),(1963,1062960575217500298),(1964,2213857004418918203417),(1965,9187573055923462799541),(1966,75264524538501884481355806),(1967,1121528812863414441),(1968,1013428676904296593),(1969,86871082909729),(1970,8412683683695116361863),(1971,16926990787607296603275286),(1972,65289927079803932852248712),(1973,139104395796656),(1974,1080950778497736734),(1975,175929444237368),(1976,4381461043096104420541146531512456),(1977,11807033199947459985440),(1978,6309002663585047068686),(1979,1134992876326101023),(1980,1080963976328511545),(1981,1035927979517337616),(1982,1040450275608043655),(1983,8892168412026620747834),(1984,10551893424771143295001),(1985,15827815375333176762400),(1986,1035914782559182865),(1987,1080990366620844071),(1988,1080990366620327975),(1989,6125535305842004606079812594090018),(1990,11142671176920262459434),(1991,34155069241896093693952017),(1992,23878351220444054044270617),(1993,86871888756769),(1994,15533252951300327137335),(1995,1080987066341130273),(1996,1117015863494377505),(1997,1008906382692761633),(1998,1121528814205796521),(1999,47755447819081320650424334),(2000,157787502379040),(2002,5903674262249404506251),(2003,76473745659177618732916850),(2004,132505111445677),(2005,1292580927314640918),(2006,31132754688364717290020886),(2007,10551893412126692392977),(2008,15975236169797300568081),(2009,100953275899579284265820174),(2010,34155069259910492203434001),(2011,123314123386405014953541657),(2012,1121515067961442441),(2013,1504246261309030431),(2014,505136361888353159748890296458),(2015,11843318655411645177888),(2016,139101845553323),(2017,1950076232918024206)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568015,get4 s2568015 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568015 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x228222acd6f1d3d 0x1c1c4ba855308e2 0x23841b38a61928a 0x233c48b8c2d0fd6) (w 0x39ac1eb4c3189d6 0x1b8438082c907b2 0x7144ad86c10d76 0x35ba6adc2d9014a)) (q (w 0x30c44734e518512 0x233c52e8bc3117e 0x30c42ea85c29863 0x39445d28be7052a) (w 0x2684594828908aa 0xf2c43342899a36 0x1d54384894506b6 0x268445084710aa6))) (q (q (w 0x2dc4733445591ce 0x219c1fa8bb906b6 0x253c3d683cb09ce 0x268444788cd08e2) (w 0x1fac450812d05b2 0x141427d85011162 0x239c22a84eb09e6 0x11c42aa88be88ab)) (q (w 0x172c4ad4b2988d2 0x10dc4d085c30506 0xe243cf45cb8b8e 0x1b1413482c7038a) (w 0x17ac3c187790d3e 0x2684424888f0b96 0x144c73c45cb88c6 0xf2414a4b71919e)))) (q (q (q (w 0x30c62e785c317a2 0x2dc24dec4711379 0xe844884b718a16 0x1c244f383d7159e) (w 0xb642a987550e9e 0xbfa05fc0bf08e2 0x2282314c6290dda 0x2fe27584c3017e)) (q (w 0x156c72382051045 0x17ac2348d651342 0x1c0438286bb13ce 0xe841b388a107a6) (w 0x22c447387eb0b8e 0x147428f8b5d0d06 0xb6405f88bf14ba 0x2fe26183ed119e))) (q (q (w 0x130c05f8a3111c1 0x1bb61d98db2817f 0x2446370897b15dd 0x2d7a335c66b1075) (w 0xb6c47a47398e72 0x2bbe393846291eb 0x922728cfab0391 0x16840c042498912)) (q (w 0xf9c1f6847f179e 0x302e6058bf28303 0x399e15982b901a1 0x2b5a735c5f11049) (w 0x10dc0b38461138a 0x362273cc5350a6e 0x2f2a751c37706ea 0x3e8e1f98a5d085e))))) (q (q (q (q (w 0x3f161028d150ab5 0x1562723c1e31c8d 0x8142ac4fc78416 0x3ec67d8872e9f93) (w 0x196a7e5c1ff0ab1 0x12fc51847118e22 0x10dc0b3872a9f9b 0x119a7e7c5350a6e)) (q (w 0x1cec4bd84d71692 0x307408e86bf0d82 0x38a62e78e289693 0x38325f2c5dd17c9) (w 0xa040b281630076 0xb9c1bb805312d2 0x1a12706c5a91ebe 0x2fb46c585dd0576))) (q (q (w 0xfca15dcae90c72 0x177433f4fd1987e 0x3f4e7af8ed11b16 0x19a4437828f144d) (w 0x3f4c31585651142 0x3b467af8ed11b16 0x289a7afc89b1c51 0x3b427e9c5dd1a82)) (q (w 0xe843424ed18576 0x3d546c686dd1fab 0x331c5f982cd177e 0xa0c1f485a71ed6) (w 0x173c44d8a271ebe 0x2fcc575856497e7 0xaee15d8ed10b9e 0xdb413e8a9d1b15)))) (q (q (q (w 0x1b444e1862b1992 0x42c1e4881486db 0xb1436f86990682 0x21bc1418d8d05b2) (w 0x17043ee88590cd2 0x198445083511b92 0x227c6c585ad17d2 0x226c5a28d390576)) (q (w 0x2284334886f1566 0xa3c2e04a9d86da 0x2284334886f153a 0x78c4c64a9d86da) (w 0x38746c54bf38216 0x2fcc3ee8e4f1b92 0x21641f98d8d05b2 0xf2440a83c707e2))) (q (q (w 0x21bc559889f1136 0x175c1b688a10cd2 0x38221f8ca9d0576 0x2bac2eb8d61065a) (w 0x159436889c304fa 0x158c1b643f187e2 0x19a45ec886e86db 0x2a761f8836d1142)) (q (w 0x3b4634285b71749 0x266c51b860709ad 0xf4c3fc870103da 0x44476883a1077e) (w 0x21bc44f82d9112a 0x1f7442c88a10cd2 0x10045ee83f29da3 0x9bc2c383f51da2)))))) (q (q (q (q (q (w 0x2a2c330863706a2 0x16945f58add188e 0x21bc5ed8a9d1b16 0xfc41b688a10cd2) (w 0x3d621b6c89b0576 0xb645a643f183c6 0x2b9c21085829137 0x2b9e16c889e953b)) (q (w 0x2fae27c810d09a5 0x2a5a768c2e30bd5 0x133c2334f5983c6 0x722267c72d0392) (w 0x373c0e24f5f814a 0xf2440b4fd7902e 0x1fa6ffcdff00fe 0x4bc4b94fd98792))) (q (q (w 0x60c03f4973809a 0x195c198837a9fb7 0x69401a815c8caf 0x3f7602380d1019e) (w 0x3aea483c9070389 0x22ac2ba4ebb8776 0x3f860c1802a9fbf 0x31ba7f1c0c10359)) (q (w 0xa841da868f0dce 0x34c38083d5062e 0x2a7c4ec81470d76 0xd440828035038e) (w 0x20e4454816502ba 0x6441be885b1bfe 0x24440b802b04b6 0x8a403c8d6e98df)))) (q (q (q (w 0x14c63780f90056 0x10d471d4079840e 0x44c7444e3b81a2 0xb1c35d8e45038a) (w 0x22bc16c894f1232 0x22cc71d8469177e 0x58c1bb827504fa 0x6401a8039112a)) (q (w 0x20e463780ff00f2 0x216c6ff88ab110a 0x229c103819106fa 0x205c01580531fbe) (w 0x9a438b40798122 0xf6432887010972 0x55c5e688b31352 0x11c423588af1b5a))) (q (q (w 0x154c2a7846908de 0x22a402f87550f2e 0x37fc45588851072 0x8c47ef88a7040e) (w 0x14aa0abc4eb1fc2 0x9f4217815b01fe 0x5647f185f88a57 0x14c103852b0502)) (q (w 0x5641bb8ef282b3 0x55c16682d9115e 0x3f7c01a8037112a 0xd60488fe100a6) (w 0xde043848301a1 0x81c7f180ff177d 0x194c082891a82b3 0x5642fc858b0a56))))) (q (q (q (q (w 0xdc5e688b31352 0x3f7c1038dff1156 0x13ac0488fe100a6 0x154a0acc81700f2) (w 0x1d2c32983d90bca 0x1afc35d89090e02 0x129c64088b48907 0x129e6ff865105b2)) (q (w 0x1c24295ceff07a9 0x22cc4d484a70f2e 0x21c1148bcd01f2 0x81c6ff88ab00da) (w 0x3f840158fdf114e 0x205c03c803509d6 0x36ca01ac159115e 0x1d541d0806d8e12))) (q (q (w 0x34423489210362 0x37fc0ac88af006a 0x14c7ef88a7040e 0x205c03c84eb1fc2) (w 0x56607c81ac806b 0xd416681571129 0xd640b809100f2 0x229c6ff8df10aa5)) (q (w 0x1ab402f40799fbe 0x20e445480790eaa 0xb3440b8dff110a 0x251433089a880f3) (w 0xd442c581579bfe 0x37fc16c89450bda 0x1d3c4f387550e12 0x14aa253c4691242)))) (q (q (q (w 0x2f341f989a901fe 0x1d5438484a70852 0x31c23480871242 0x37fc4558079019e) (w 0x14c7ef88a7040e 0x1e601a88171fc2 0x2f340d789a91425 0x3912253cdff1156)) (q (w 0x1b14253815d020a 0x3fc44a87550e12 0x33c2348bbf1242 0x1e44578dad006e) (w 0x229c1038dff1156 0x3f8402982311fbe 0x30da01bc035102e 0x70c19f8341004a))) (q (q (w 0x1c0435d8987038e 0x5741a881050a56 0x37fc442883902ca 0x81c0c8837d10b6) (w 0x205c7f0802b00a6 0x10203cc03709d6 0x21c11483f30842 0x9d413780c70102)) (q (w 0x3fc029820702a6 0x21c539415381f2 0x3912140c0c70502 0x55c44a87010d76) (w 0x51c01d828104f2 0x22bc0a98163020a 0x81c6ff88ab177e 0x13ac01a881700a6))))))) (q (q (q (q (q (q (w 0x1e407c80ff006e 0xfcc01e843482a7 0x20404381630452 0x33c064827504f2) (w 0x1e407f80f902a6 0x22ac01a803709d6 0xd67ec8053040e 0xac01a8ebb1d09)) (q (w 0x6ba01bc2071fb6 0x3aec01b86c301fa 0x81c7ed802b006a 0x1c046d5896e806b) (w 0x354201bc1c70d76 0xd43ef4079865a 0x55e01a87fa82a7 0xa06118823505d5))) (q (q (w 0xd6433085270fbd 0xde433044a786a2 0x29463143798cb6 0x2fca295c2d9128a) (w 0xf2401545e585b2 0x284e35688169237 0xf246e74a739236 0x7140b58e04986f)) (q (w 0x221441c88171b2e 0x1a3c1e4885b1bfe 0x26bc01a87fb075e 0xd5c1a986e30fbe) (w 0x261416489b706b2 0x20e4454802b05b2 0x216c12385771bfe 0xd4c4c24c6394e6)))) (q (q (q (w 0x26dc16f83af044e 0x1c046ff88391152 0x1a4c16d82c91232 0x364442883902d6) (w 0xb2437189af1fae 0x29cc6cb8119048e 0x15dc63187bf05b6 0xb7e40b885b1bfe)) (q (w 0x229c637c2090ab5 0x26dc00e846908f6 0x385416f87fb130a 0x20e445488171b2e) (w 0x1aa42bb8dff110a 0xb6c16486e3135e 0x216c1238c630f7e 0x7601583c914e6))) (q (q (w 0x54a16fc4bf0a6d 0x27620a9c7fb06b2 0x1f7c70a83590d5a 0x246c40b885b1bfe) (w 0x2a0c6f64c6385b2 0xb240b3823d150a 0x24642b186ad038a 0x1fec37687010d76)) (q (w 0x37fc6e98c63006a 0x205c00e88ad1156 0x2612356c2d91236 0xe4c4d483f31bca) (w 0xac2b182f71566 0x7445688ab1bfe 0xd644ec4c63916a 0x216c6ff87df1c2a))))) (q (q (q (q (w 0x10dc5cb4c81902e 0x229c5678a010b8e 0x1e0c44a8c810eea 0x22a4539805f0e5e) (w 0x22ac6ff88851072 0x22d416c891b102e 0xc3a356c02b0d5a 0x11ec2a84a7381ea)) (q (w 0xfcc0b38a84972f 0x1aec5ca8ccd1fae 0x2844380823d0506 0x37fc1d986ed136e) (w 0x158c6e782d91156 0x365e0c189649aa3 0x22ac6a887fb0412 0x74456802b18c6))) (q (q (w 0x246c3568dcf1902 0xe745a84c6385b2 0x28fc3618c471aa3 0x155423485eb0b8e) (w 0x37845ec8ba70e62 0x178c455802b18c6 0x1e0c640801d115a 0x22a43568dcf00be)) (q (w 0x20e4442891b102e 0x3f5a00ecdff05b2 0x1fec35d81191ada 0xe841df894f0dfa) (w 0x22d43a186850a0e 0x19cc20d83e50e2e 0x17b425a84510b8e 0x7a423d8b970bd6)))) (q (q (q (w 0x1e0c0a4801d114e 0x373c02f8c810eaa 0x205c16c86ad0f7e 0x20e4454802b1236) (w 0x7642d8dff110a 0x26420f4c5251ec1 0x216c6ff88171c2a 0x15ec6ea864e87cb)) (q (w 0x1bcc4c389350f1a 0x1ab618b86908a0f 0x165630e85c70b29 0x2cf23a1ce230c7d) (w 0x2f34331491b84ce 0x26a44868aa08cc7 0x2ea259ec6471bfe 0xf40b04c638412))) (q (q (w 0x30b464084c70812 0x161c2298dcf07e6 0x258c1668dad1536 0x381c136827704ea) (w 0x28c445582310b42 0x1a12204c01d115e 0x173c5ec86c30772 0xb342c5890e9b57)) (q (w 0xf242048daa921f 0x173c01585650b86 0x17ca204c01d115e 0x22ba487c5f7121e) (w 0x22526d5c01d1c16 0x1efc70583a11cba 0x36aa6e9cdff05ce 0x375601586c30772)))))) (q (q (q (q (q (w 0x22bc6ea8dd31c0d 0xa3c1418565003a 0x54a204c02b0812 0x37fc1eb83d90766) (w 0x10246f0415390b6 0x3edc5488b5e8813 0x1fec01a87df06b2 0x20e445485430a8e)) (q (w 0x2efa5afc85b110a 0xe5472e87bf05be 0xac51886850742 0x22bc2e788ab1bfe) (w 0x289c44a8283003a 0x102400e88af1bc2 0xa3c13c8dd49ba7 0x37845138c2b12c6))) (q (q (w 0xac204801d115e 0x306c40b44099ba6 0x306e6ff8b3f0a72 0x826e9c6a31cd9) (w 0x2b1c16b8551141e 0x22543df88a7012e 0x1eb448486a712ea 0x1c1c2348bbf090a)) (q (w 0x243c38087030e0a 0xefc33e83d50ff6 0x37fc44288a90742 0x17e2010c61d1156) (w 0x16a46c8490f977e 0x7445783511352 0xef46994dd58812 0xac00e88af1a67)))) (q (q (q (w 0x17d44f282f29bc3 0x270c30b8275097a 0xbce31585a91b22 0x1cc24e1c2751a11) (w 0x5840ad821316ae 0x414254849f0206 0x1efc6e78dbf1902 0x34241668dad04ee)) (q (w 0x22bc45586171386 0xf2440b8409003a 0x1b0c6ea83bf071a 0x36ac6f0802b0772) (w 0x8631880208427 0x162c2d08f951159 0xbcc45980210426 0x96c6ea83d50e06))) (q (q (w 0xe841dc838d0d86 0x216c6ff8de11b56 0x102400e88af1156 0x2b6430c40218056) (w 0x15ec178855f0e8e 0x1c044c38761067a 0x26a445683d5048e 0x37fc2d485a10b56)) (q (w 0x22bc20488ab10b6 0x1ba2109c58b003a 0x36c17f823b0eb2 0x91c19e83410af6) (w 0x261c2fe8c5305e7 0x1d1c56c45ab8ec2 0x1ba62cf85631bfa 0x157c36182ad19cd))))) (q (q (q (q (w 0x91c179857b0626 0x17f445586e9115a 0x1c043b089870b16 0x22d41be8dff1542) (w 0x37ea374cebb0ff6 0x197c3ef8bcd071e 0x1ba41a889a906b2 0x1024455885b0426)) (q (w 0xac00e88af0042 0x188c17942138742 0x242434c8a570c9e 0x149c67188a68dd3) (w 0xd6432f87df09d6 0x22d442d8dff1352 0x2cf43fd49c38042 0x271c2d088b31d76))) (q (q (w 0x74457802b115a 0x18742c58021116a 0x1ba43814ad98426 0x216c6ff89a907aa) (w 0x22d420485fd06fa 0x2d5e459802b0042 0x2b6656c83a10b16 0xacc4f784530bbd)) (q (w 0x169c31686c307e6 0x22bc4558ad90b52 0x84c19a8409003a 0x188c2d587008427) (w 0x216c6ff8b3d1542 0x8445a840906fa 0x37da19ac58b0056 0x1c0438185ab1212)))) (q (q (q (w 0x1fec01a87bf1446 0xdf442d8dff066a 0xac01088b50812 0x288c3df43358b16) (w 0x1e5c3fd8709006a 0x216c6ff864f167a 0x16ae2c58021116a 0x1ba4456856319cd)) (q (w 0x1efa374c5fd0e06 0x1ba45118aa102ae 0xcd41cb83050d86 0x216c6ff85ab0c3a) (w 0x8445a840906fa 0xac2c5801d115e 0x18406f817282af 0x1bdc0e181c7067e))) (q (q (w 0x19c432787970d8a 0x3dcc5508c690d66 0x210a06fc3d518ce 0x193c03080250c46) (w 0x70c0e3833f0682 0x1c0c35d89871212 0x55c70a80df0e02 0x20e445483c9102e)) (q (w 0xdf442d8dff110a 0x8445a84090bfa 0x26a4459858b0056 0x141c3c982f281bf) (w 0x2d5c1d883ad0ce2 0x168445689a9048e 0x22a445980df04b6 0x17f41be885b1072)))))))) (q (q (q (q (q (q (q (w 0x22bc01088b50812 0x37e2c5802b003a 0x1b9c3848c6907b1 0x36c17982ff0ed2) (w 0x55e1238341067a 0x339c380855f19fd 0xeb436183d5051e 0x8ea0b9cdff0626)) (q (w 0x1c042bd83d91d72 0x55c3798987126a 0x37fc41c88a902e6 0x35ba0abc24706fa) (w 0x2f343fd8173887a 0xac455865f1386 0x157c2bd876712ea 0xd643ef82470f4a))) (q (q (w 0x16a44e3815706a2 0x8445a858b01be 0x7445784090bfa 0xafa179c02b10b6) (w 0xa3c2e985df08b6 0x18bc31686c307e6 0xac20482f31156 0x22bc2d385a90426)) (q (w 0xe7a15fc01d01be 0xb1414185c30a66 0x157c2bd87690d3e 0xbce1828c8917fe) (w 0xd5c1a9869f1f15 0x157c2bd81570ed2 0x91c1be88391152 0x1b0c767829719ce)))) (q (q (q (w 0x216c4e3824705e6 0x22d420485fd1156 0x84c2c5802b0042 0xafc2f78279059a) (w 0x37e06f801d115e 0x102445685631775 0xf24509415781be 0x55c12382c90427)) (q (w 0xba40a987011232 0x22d442d8231046a 0x54e166802b0042 0x59c6e7869d1fad) (w 0xafe6ff839f0792 0x1d7c3b88a230825 0x24645488a570e02 0x250436e825b0dbe))) (q (q (w 0x91c15f82831d9e 0x22ac6ff88391152 0x22bc6d687bf059a 0x158c136858485e7) (w 0x37c20488ad02ae 0xcd661b89b682af 0x37fc6d682f30742 0x91c16688af116a)) (q (w 0x8420485fd02a6 0x216c0ab802b003a 0xbce6ff833482a7 0x129c3308ad1114d) (w 0x254c19e88b306a2 0x1b7c371869912ea 0xbcc61b82c90cee 0x54c17883051cb6))))) (q (q (q (q (w 0x37fc1668157048e 0x22d420488ab10b6 0xac00e88af0042 0xd44095415381be) (w 0x1a644a9833d1166 0x84c12382c90dbe 0x37c015801d115e 0x4ae178885b02a6)) (q (w 0x1d2c4908b5f0aa1 0x8445a8dff0e02 0xb2c677846282af 0x24643d681c5038e) (w 0x205c45381570d76 0x17e41e484690916 0xb4c3df88950426 0x20e409582cf05ae))) (q (q (w 0xac1be8dff110a 0x54c06f801d115e 0xcd2095c85b048e 0x91c6ff80b505ae) (w 0x1f7c1ac83e482af 0xd601a83c9112a 0x151c3fd81570f7e 0x17e423485510cee)) (q (w 0x8445a8dff0eaa 0x37c015801d115e 0x55e42d824702a6 0xd642d80350055) (w 0x1efc16b8c370591 0x216c123802b006a 0x18b448740358d3e 0x26a416b865d0f7e)))) (q (q (q (w 0xecc55083d706a2 0x22ac6ff80350ff6 0x22bc01088b50812 0x1c240a980df003a) (w 0x122c2fc402182ae 0x37c0a98021114e 0x306a010c01d115e 0x1b8c15f89af0b76)) (q (w 0x25c4db82c90742 0x1efc16b85f5112a 0x22bc6ff812b0042 0x54c06f802b003a) (w 0x2a72010c85b048e 0x8445685f90ac6 0x22bc20480df02a6 0x19a4433401d803a))) (q (q (w 0x21a451288628043 0x1c043c689668057 0x37e3348854806b 0x13441f184951711) (w 0x1d2c3d6899b1d62 0x282a095c3fb0aa6 0x99400d82a10642 0x5441ec80d5029e)) (q (w 0x14447474153838e 0x84e794846682af 0x22f2132c10d1ca1 0xef446542a183d6) (w 0x54c1ea42bf8772 0xbce47d83d482a7 0x4de09b813d0efd 0x3072190c35b10fd)))))) (q (q (q (q (q (w 0xcd643388231342 0x219c473835b1289 0x8bc2ee89e087cb 0x125616c82c48813) (w 0x125a253cc2d0575 0x141e26a84d7095e 0x3e8a2bdc5cf1d3d 0x2d745d28e690b6e)) (q (w 0x236c22a88bf16e2 0x233c27580bf1636 0x21f433388e906b6 0x191c1e583c910ce) (w 0x171c6a845ab9342 0x3f242aa84690bd6 0x21f433388e905b2 0xf9438289e70792))) (q (q (w 0xf964d083cb11c2 0x16ac1f28455117d 0x1faa1f2c64711c2 0x13cc28288b116b6) (w 0x18741d084bf1312 0x2684518868516a2 0xf2c433835b0c8e 0xf2474f83e50b9e)) (q (w 0x16ae16f8a3088ab 0x34f42ac81cd1d3e 0xf942efc3c9119e 0x2f5222ac455117e) (w 0x154c30e87551462 0x17be2758469123e 0x17bc2bdc57b1639 0xd6c1e4887d1342)))) (q (q (q (w 0x13ac1f283cb10ce 0x26842bd45ef88aa 0xf2c433835b0792 0x15ee22a84eb07ca) (w 0x15ec24280bf1d3d 0xf9422a85ef117e 0x23a21f2c3c9119e 0x233c24286671f4e)) (q (w 0xf9447383c910fa 0x2a0c61685de88ab 0x1154467855b039a 0x11561e4887d1dae) (w 0xacc61881070789 0x34242298685147e 0x167461685cf12c6 0x239c6f783c9119e))) (q (q (w 0x3f4c778457b87ca 0x17be2b283c90bbf 0x37ba2bdcdef0af6 0x10dc68345ef8bde) (w 0x170c3e48d930e02 0xb341558bbf07b2 0x17d42f983510662 0x167473e8ae90b9e)) (q (w 0x15ec15d85ef170e 0x233c22a88bf1bde 0xaae1f288e71342 0xacc2c58dc50cc1) (w 0xaee16c89cf169a 0x19842d28c8305d5 0x22fc23882bb06a2 0x23a41f288e71f92))))) (q (q (q (q (w 0x21f44d088e10cce 0xaee15582ed0792 0xf9447388cf1c59 0x29945fe88be85d7) (w 0x2c543838975087a 0x268446782eb0fd6 0xf9447383cb10ce 0xbae27582ab11c2)) (q (w 0x29f4176c4d90a69 0x2c2d2826d0b0e 0x239c46782951d9e 0xaac14083c907ca) (w 0x299c2c344559a26 0x170c2d2826d0baa 0xbac689845519e6 0x233c14082bb017e))) (q (q (w 0x199c47483e511ce 0xaee1e4887d0556 0x2c5422ac69b159d 0x2f3453287eb117e) (w 0x219c46785c70baa 0x23a41f288e70796 0x268415588e10cce 0x32a2bdc3c910fa)) (q (w 0x15e1f980570852 0x15c53e82550b0d 0x159c0388a831786 0xf2c467800b0152) (w 0x2fc15d83e511ce 0xf2443e866711d2 0xa54175857b0b86 0x195417585c317a2)))) (q (q (q (w 0x21f433388e90cfe 0xf94473857b0792 0x3594488870480af 0x1a141d080571b66) (w 0x238433388e90af6 0xf2443e89a10556 0x1eb45c585c280af 0x36cc72e87010506)) (q (w 0xf5a038c6850742 0x1e0c384869f1ce2 0x364c03885c70bd6 0x199c47482d90f92) (w 0x21f44d082ab11c2 0x32e44ea40bf8792 0x17ac3c1870907ae 0x238416c85c70b6e))) (q (q (w 0xaee1e489a10556 0x17343b782250b31 0x114420d84b50e2a 0x17ac2f685531a3a) (w 0x1c1438389e712ea 0xaec34283a11b66 0x2ca405f8fc9117e 0xb641f288cd111e)) (q (w 0xaac470866711d2 0x15c1e4887d1342 0x2f9c67940578aee 0x197c1eb863913aa) (w 0x226c3c183510e12 0x2b742c58b290bda 0xb641f288e7177a 0xaac470866711d2))))))) (q (q (q (q (q (q (w 0x15c1e4887d1342 0x1a1415685c0817f 0x15c05f857b1a9a 0xf2443e866711d2) (w 0xe044a040579142 0x2fe384869f07ae 0x171c15dcb290bd5 0xe844ea86850512)) (q (w 0x1e0c450866711d2 0xb6402b88db017e 0xf2443e82ab11c2 0xa264d083cb10ce) (w 0x17042e3857b0575 0x1e0c14486dd0506 0x21f44d088a1017e 0x15c46d82470aca))) (q (q (w 0x238416c83cb10ce 0x38a202bc3c90556 0x173c4678d310aca 0xe0c50842899ed6) (w 0x251c1eb42ab92b6 0xaac1c083890577 0x208c4d082eb814a 0xb34450887d00ae)) (q (w 0x15ee74f8c2b07cb 0x2d4425f80a51f9d 0x173c4d082891462 0xbaa144c4691142) (w 0xf941444599859a 0x15c69b887d1db2 0xce41e642898af6 0x15ee16c82ea87cb)))) (q (q (q (w 0xe047d045ef9142 0x195616c82ab038a 0x34dc14485ef11c1 0xa2643e80571342) (w 0x115a2f7caef0bd5 0x15c411445788a6 0x12fc5188aa28d37 0x115622a8db28d3b)) (q (w 0x349a359c04f02c1 0x28bc7ac46c3840e 0x2a8c24646e783c6 0x30ac13c89628dd3) (w 0x15f41b3891e8f27 0x2942f747bf9e32 0x14d421b886f08e2 0x173c43d85c7059a))) (q (q (w 0x5e469b8b2d0ff7 0x6bc062808c9073 0x20e429b84c10366 0xfb414486690bae) (w 0x1ba42aa40c58d0a 0x1a0c34284c30b9e 0x3161f680c51b7a 0x20e643b89f107e5)) (q (w 0x75c0f28fdd1e31 0x37443cc8f151df6 0x10dc6de8acb1a6e 0x2a8c0b3898102f2) (w 0x14dc29a886f0dd2 0xfb425f86370986 0x1a1434185cf10f6 0xa243348839018a))))) (q (q (q (q (w 0xfec49b8878818b 0x21bc2388d2907ea 0x2a2c70b8dd11b7a 0x126434e84370b6e) (w 0x14dc29c8493097a 0x1a762e7887b10ee 0x123478a804901a1 0xfb42a587fb0f32)) (q (w 0x3c623fdc86f0b9e 0x1cc470b8f390dce 0x1fec6de8a5d14ca 0x21dc29984c909d6) (w 0x34dc4c0816707da 0x572373c69d02f2 0x2a5478c8105009a 0x37446de81eb164e))) (q (q (w 0x12642ac8a8b1c2e 0x1b9c29a8493097a 0x69c0d181a91a6e 0x1a740b3898102f2) (w 0x19fa026cec10cfa 0x59478c469d897e 0x18744c4835106ce 0x1e1c4dd44c98992)) (q (w 0x1324616887b091a 0x21dc3cc8f150092 0x7ac2a5886f07da 0x13ac5658dd08093) (w 0x10dc79c854b0092 0x3c746de40498a6a 0x6a469b869d0092 0x26040bc81a70346)))) (q (q (q (w 0x2d1476083a102ce 0x1261f68877009a 0x134024869d0a6d 0x1261448669018a) (w 0xfcc2ea843d1ead 0x21dc06283c30092 0x170a024c2890cd2 0x4f427482950a66)) (q (w 0x100c78c83f110aa 0x59c1f388771eca 0x1cac60f887a809b 0x21d43368ed51ab6) (w 0x2d442d6886f105a 0x36f40f583e9018b 0x2e9421b8d3714f2 0x34dc0b383e9009a))) (q (q (w 0x6444c081790346 0x3b041d0804917ce 0x312026c2890cd2 0x10dc76083e90322) (w 0x7ac0db804d0a72 0x19a40248a791b7a 0x75c06241a38512 0x1241f481910346)) (q (w 0x13429c84371d82 0x3160db82890cd2 0x12ac07780e902c1 0x1645e6837712d2) (w 0x1662d683e907ce 0x1aec17d8de9038d 0x42c1ac87011472 0x3be0f186691b6a)))))) (q (q (q (q (q (w 0x21ec0698de91375 0x145c5cf8dbd0956 0x21545f484eb0a46 0x16478c81e301de) (w 0x21b443b8b510b5a 0x3be1f48669105a 0x15f46ed89771241 0x3120d1cf391e32)) (q (w 0xe84024819101de 0x21bc21b85371d82 0xa24334804d0a72 0x21dc02c8b50818b) (w 0x4e402040ef87d2 0x100c5e18c911ea2 0x21dc41784ab00a2 0x2cd2028c3e907ce))) (q (q (w 0x36f442a83510e72 0x13267e58be90cc2 0x11c434ecbfb1b65 0x2e7c6de887b1e96) (w 0x3c6426484eb0a46 0x1442528e170b5a 0x124c1d083e916a2 0x31469b80ef10de)) (q (w 0x124760804d0a6e 0x3ef2026c2890cd2 0x11c43df405182f2 0x6bc046886f040e) (w 0x34dc0f58f390366 0x1efc79c40c580a2 0x136026868481df 0x2afc78a810519b9)))) (q (q (q (w 0x4c40b044c98f32 0x21ba373c4eb1ba2 0x21ba264c04f0992 0x1b9c264873988e2) (w 0x3140b38981009e 0x14469b854b03d6 0x82453c40c587ce 0x13240628dbc8993)) (q (w 0x19a42e7887b17ce 0x13433e861d0512 0xfa432083370662 0x1ce407740c58092) (w 0x14469b8f1903ca 0x19a42e7887b07ce 0x190419b861d0512 0xfa45f3804d0cfa))) (q (q (w 0x21ba077c0c50092 0x59c38086bb1622 0xb8c0d9836707b2 0x82c0eb8f15011a) (w 0x3c640778dbd14f2 0xcdc0288d37018a 0x2f9c1f38f390c82 0x173c43d804907d2)) (q (w 0x13433e82890cd2 0x34dc5f18854811b 0x29940ff8be910de 0x16b41f3887714f2) (w 0xd4416c89ce818b 0x7942e7887b0cc2 0x11c478c85ad0cd2 0x18e479680c51b7a))))) (q (q (q (q (w 0x12433e808d17ce 0x19a402685cf10f6 0xfec78f40ef8512 0x385c5d28a690b6e) (w 0x11c407785170846 0x3cb40628dbd0b5a 0x2341f48be70c72 0x12402685cf10f6)) (q (w 0x21bc78c82890cd2 0x14da077c2890cd2 0x34dc0bc80511e9a 0xfa45f383e701de) (w 0x18e4026867d0092 0x7ac73c4051811a 0x215470b8d3707f6 0x2fa4212817910f2))) (q (q (w 0x2f341bb8537188e 0x21bc238805100b2 0x3cb42d680c51b7a 0xf9c43b808d0c72) (w 0x173c43d804917ce 0x1461448669009a 0xf9c7b2408d8d06 0x7ac22a886e818b)) (q (w 0x2341d084c91b7a 0x173c43d85c70092 0x3be1448669009a 0x68c310844b0a91) (w 0x21b443a857d028a 0xf5438189090cd2 0x3c640f18f3906ce 0x15541718cba8347)))) (q (q (q (w 0x29e410585111e2a 0x1c144f381a31b7a 0x2a2479c836707aa 0x3c640f1840f0322) (w 0x6dc76a896e8347 0x366416c866903c6 0x19b41d08ec10346 0x173c43d85c70092)) (q (w 0x1441448669009a 0x1a0c0778f19036e 0x7fc53c405180a2 0xf4c1ad825e81df) (w 0x16438481d51e72 0x75c7a587830122 0xb6422a8acf0bde 0x3b040778dbd08e2))) (q (q (w 0x10dc437808d0742 0x34dc0bc8cb90a6e 0x171c2e7887b00a2 0x19a443b8049009a) (w 0xa0c4be40498512 0x347402f8754809b 0x3392028c0a505b2 0x1cbc2e5408d86b2)) (q (w 0x223c42480a500be 0x2882077c9a1119a 0x78c62641a386b6 0x11b421d41b386b2) (w 0xcde0bd81aa8663 0x154c20a8dd3003d 0xb2423280bd0aa2 0x24643d686a712ea))))))))) (q (q (q (q (q (q (q (q (w 0x11cc38087050e0e 0x18043038846803f 0x181c4cd8b34882b 0x172e58a8a370e02) (w 0x14ac392806b0875 0x11b61348da308da 0x198a198c3311b45 0xdd469c86390baa)) (q (w 0x198e1ac83408c43 0x11b47dd46e78216 0xb641ec87010f5a 0x1da43cb85fe88db) (w 0x4747d58c1c8bff 0x1e1e66b88a48e73 0x20623ccc1e71f69 0x33643d947bf9876))) (q (q (w 0x7944af47fb9042 0x78c40c483987f6 0x1bc2423cee10fc2 0x328a378cb170416) (w 0xb64410485b88a6 0x1f141d986fc90ef 0x22f2453c8df1002 0x7e478148a99e16)) (q (w 0x1efe3df88209157 0x2392459ce6507ad 0x27146d148fb85b2 0x29440f490f9c8a) (w 0x340c6a988bc9223 0xd3e215834e923f 0x248643c866711bd 0x24de11b8e03056d)))) (q (q (q (w 0x2dea4a3c47508c9 0x121429644198832 0x39f455284c313ca 0x13524afcd191bea) (w 0x260627a89678222 0x20524d4c0f1043d 0x2f34359497192e2 0x24344a246b386e6)) (q (w 0xfcc4f28d3c921b 0x27164a587769387 0x1a02068c21101a1 0x1d0e3a1863f16ce) (w 0x25124e3cfb902c1 0x29402f49cf9962 0x279624c853693ab 0x2c424f7c3fb1691))) (q (q (w 0x1e224f8c2e3158a 0x15cc1584a0b814a 0x20b443686b48563 0xe0c030801b0326) (w 0x71c06a8151029e 0x1c2436286b107aa 0x78c54a84d30e82 0x2c7c29a401b821a)) (q (w 0x18c424f86168327 0x10ac29285549427 0x3d4c52789b68a4b 0x288e1f68bce9443) (w 0xdba512c00d1935 0x7f47d2436f85ce 0x2360f1808c94cf 0x302a2b8c5710b65))))) (q (q (q (q (w 0xfbc0c045b38466 0xfbe0ee8ca68303 0x3f7248dc5691235 0x8cc02c4a89840e) (w 0x188611c862080b3 0x1ba2551c2071c19 0x11d44f846e987d2 0x1460f5805093e3)) (q (w 0x189a00fc097003d 0x191c0794627879e 0x3161f580c481e7 0x55a1f5c1e71f1d) (w 0xfb437441578a26 0x1ace09786b28dd3 0x7a4f8c1e713e1 0x14546b5401f83e6))) (q (q (w 0x24c16b82ba83e7 0x134c07186508577 0x2a9621b88f081c7 0x18a2072c0e5028d) (w 0xcfc18c84bb01ae 0x4441af8a19029e 0x1d0437b86b109f2 0x134a06bc99b0f1a)) (q (w 0x13cc48e41479676 0x6e27c801a8633 0x12ee1de83b91ac1 0x203a0d0c1a10205) (w 0xb3c48d462986b6 0x2b465be8818958b 0x206256cc11d1ae5 0x2ec42314ae997fa)))) (q (q (q (w 0x184012884295df 0x2b5c6d38b010756 0x1b1437b83d5183a 0x11fc61640258e12) (w 0x275a23fc55b1326 0x2094410881f1afe 0xfec48749d7902e 0x2c4627a8ab49603)) (q (w 0x22ea58fcf4b10e5 0xd9c43f440d881a 0x39ec2c24b278fb2 0x2f040574b298b42) (w 0x2cb618a8842815f 0x2092150c2a11041 0xc8442a4b358c52 0x21941ad88e28643))) (q (q (w 0x207c3a88824967b 0x334c527895a8ea3 0x208417187b29693 0x2d5e48b8f68969b) (w 0x3d0a5afcdb91031 0x227c3ee88a31dca 0x3dc4104b67913a 0x1fdc1d9888081ef)) (q (w 0x18cc69f49d193a2 0x12a4185861696e3 0x2df61ad8a388617 0xac62df82b10b89) (w 0x227a5c3cd710685 0x47440f4b899dc6 0x8442a4ba590c6 0x8cc11b8f2c8043)))))) (q (q (q (q (q (w 0x391c4e44bbd8472 0x1d5436282890cd2 0xab402483c4979f 0x170c3428a3f00f6) (w 0x3a7c21e85d51506 0x2f3c58f8bfc97a3 0x2f0c70b84eb0a96 0x19a45e88bcd1e32)) (q (w 0x30b443d8bbd0512 0x3a7c5e88a651b7a 0x2f3e1448669177a 0x3c6458f81110b95) (w 0x2f3470b8dbd10f6 0x2f445e18a65185a 0xa243348bbd1d3e 0x122010cbcf0042))) (q (q (w 0x3a42024ce9f1a36 0x18e46a180218042 0x175c1e245cb9d3e 0x3a7c1f98b45149a) (w 0x172c0248bd1177a 0x3a7c6808f2c8c73 0x32c78a4b1f8aca 0x2c7a5e7c091012e)) (q (w 0x16b479685d71a82 0x172c74f86390b46 0x3cb42eb8d408c73 0x1a1258fce9f0b96) (w 0x2cc05681cf1cce 0x2a6c2c3802d084e 0xb674f85d71842 0x32c0fa80711e29)))) (q (q (q (w 0x36f415c8471179e 0x175c2aa8c830d0a 0xa2433487f71d3e 0x8421084270092) (w 0x2ef45e88b451e66 0x172c79685d71d22 0x5741bc40719d3e 0x40c69d8537039a)) (q (w 0x3244006803b0956 0x1c42c382550062 0x18e40248021005a 0x2ef45e88b4507d2) (w 0x175c58f85c30882 0xb674f85cb1e5a 0xb458f85650b81 0x3a7c2e58f2d0bae))) (q (q (w 0x1a141d08f6e805b 0x3b7c6d140319d3e 0xf2c2e08d370aca 0x170c74884370696) (w 0xb401887010f5a 0x175c58f86391e66 0xd4474f85cb1e5a 0xb631c80210cc2)) (q (w 0xc674f8e611d21 0x11a478a82e31455 0xc46de8555090e 0x26843348ec48063) (w 0x171c01840718092 0xd440108f330d0a 0x8bc6098a4d07e6 0x2ef45e88e9f0092))))) (q (q (q (q (w 0x1984016837700e2 0x1a12010c0210c72 0x173c5a28b6514be 0x2f4402485cb0042) (w 0x21aa010ce9f177a 0x38e4557402d98be 0x169c1f48bc10912 0x248463c87a08063)) (q (w 0x16c418082f680e3 0x1f02056c23100f2 0x2ce75687fd03e2 0x1f62065c42f0da1) (w 0x1ca0e7c7ef0cce 0x12bc28442558796 0xd2e4fa84d68573 0x109e46a866710e9))) (q (q (w 0x157c2b185791241 0x12260fc81ce890f 0x31e403f851711d9 0x142601083f5122a) (w 0x333a28bc44116fd 0x299433045cb88e2 0x15fc63c807e8c73 0x1e86490823d14b2)) (q (w 0x1fa3e0c373039d 0x23b61fa8c7911da 0x169c018862f0cb5 0x2b7415849f58042) (w 0x8dc5574a2b8ac6 0x338252cc2390466 0x31e42684b1f83d6 0x2dfe2a9874b1336)))) (q (q (q (w 0x117c0458083031d 0x6dc58f8b7f08d2 0x17640108b6b19c2 0x14e429a849318fe) (w 0x37ec48f4083887a 0x11a422f8089055e 0x2ca044c5d9087a 0xe144aa408b808e)) (q (w 0x91c3fb88091006 0xb40fa8355148e 0xd4432c83730166 0x154c0eb808b02b6) (w 0x1d044cd86f70e96 0x4a40448c7909a2 0x5e40c381030456 0x14e4249808300e6))) (q (q (w 0x1484275853518fe 0x149c670851b00fe 0x10f40108b6b1242 0x303a041ca59179a) (w 0x17447ce40899d3a 0x75c0bc81408117 0x1d2c66b85531cee 0x11c439e899b12f6)) (q (w 0x24b44908cd11756 0x10f403f800b052a 0x2eac23889cc8283 0x24846688c791cee) (w 0x8a40c3807b125a 0x840458ccf0282 0x14e463f837700fe 0x1ee21e85350926))))))) (q (q (q (q (q (q (w 0x170a045ca7700e1 0x14e403d8459178a 0x146c2758083155e 0x2f3421e852719c2) (w 0x121c3a3407b94b2 0x24d432e858b0b62 0x248463c8bab0e7a 0x124c010862f0462)) (q (w 0x20e668843d0a6a 0x158c30a8ae30c1d 0x8431785290106 0x1fc03d83750a6a) (w 0x2f3421e84eb0a36 0x2b8c3d2407b94b2 0x370401640838c5e 0x197439e8d85126a))) (q (q (w 0x1c4490858b1756 0x124c041855f0ac6 0x334431784eb15e2 0x1dc20a0c021046a) (w 0x11cc02182610d46 0x2ff42a9815107ee 0x92c32e83510912 0x121c2bf858b0486)) (q (w 0x266c35889350e96 0x4444c087410e7a 0x73c27584270c8e 0x31e44908cd10c5e) (w 0x338403d84cb190e 0x157c52c814114ca 0x22a021c0210106 0xb45798d850926)))) (q (q (q (w 0x13ac041855f0086 0x8d40a08c870c5e 0x10e2658a590042 0xb466b83cb1ced) (w 0x157c22f8dc108d2 0x33446a782b1055e 0x22e2ec822f087a 0x1ec40f689d11b65)) (q (w 0x25c73b8fc502f2 0x22a0a0ccd114b2 0x1cf449a897b0086 0x2bc424989211756) (w 0x296466884eb14ca 0xb440a082c88117 0x1d7c18a8ccf0d2e 0x8ec1a183410e8e))) (q (q (w 0x3704123855f0436 0x334421380210bfa 0x14740e781111506 0x1d0437b869f0e12) (w 0x124c5d5873d126a 0x33442758a6515e2 0x2abc12d8a5900f6 0x39dc13241418086)) (q (w 0x50401683cb00e6 0x73c4908c790116 0x124c541816700f6 0x22e52c8a6515e2) (w 0x10f40458563178d 0x29640108a651506 0x30fc1e5830c8117 0x185c490883900e6))))) (q (q (q (q (w 0x14b424f84c318f6 0x73c275808b19c2 0x1ec2658cd10086 0x157c4b0408b8042) (w 0xb464c8981048e 0x142429b81850796 0x248441c8073085e 0x22c2918ce11a96)) (q (w 0x1ec0e7802119a2 0xc4044414189d6 0x25ec6948b07199e 0x2266688bab0e7a) (w 0x335c0eb80911e7d 0xc4667847117fa 0x14e40bc818719aa 0x1d2c2628089086e))) (q (q (w 0x2eac39e899b12f6 0x20e403981410926 0x334402181cf09d6 0x3384214843107ce) (w 0x1ec21785090a46 0x840458d4b1242 0x1ee53480728087 0x10c03f8a6b1271)) (q (w 0x186a021ca590042 0x14dc64b80eb0446 0x128c565844109c6 0x25344f740899272) (w 0x74404b802d00e6 0x34f43308cd5069a 0x1fc52c85a70062 0x22e01080430112)))) (q (q (q (w 0x2c456b84c9163d 0x74401680731a76 0x22403f8661069a 0x14dc0b380210086) (w 0x11a4230872f0d8a 0x10c4768437086a 0x1104111802f007a 0x18b452c843d07e6)) (q (w 0x334401085630c2e 0x33843968b06807b 0x10ac24385550ece 0x333c01e80b18b16) (w 0x10dc044807f0116 0x23b4490853719a2 0xfcc31780430ac6 0x10f401086170c5a))) (q (q (w 0x2c403f403d94b2 0x248466884370112 0xfcc021856311da 0x296421e80210c5a) (w 0xf2c03d81ce8117 0x15fc123802d06e6 0x11c4583872914ae 0x22403f855519c2)) (q (w 0x23b44908cd1086e 0x1ee02180210cc2 0x47408687c10059 0x2440e980730392) (w 0x1b1452b87a10082 0x1084230872f0e52 0x198403d8469085a 0x334421b808900fe)))))) (q (q (q (q (q (w 0x10c476853702ce 0x10f4010862d07e6 0x6840b1407b94b2 0x22c03d404f809e) (w 0x158c22082230abe 0x1ee01e80210c2e 0xb402083cb015d 0x1ca452b8d550f42)) (q (w 0x10b404b8aaf08c2 0x3354166827508d2 0x2d8c5b28cc70cc2 0x1ec66785a70062) (w 0x18b431783f3007a 0x22403f8a590c2e 0x157c668843d086e 0x248422082230b6e))) (q (q (w 0x84021856311da 0x73c2448b108063 0x18341a2865e807b 0xc602180210062) (w 0x335467089f50b95 0x119c23480970aaa 0x334421b804308c2 0x334421b803c80f7)) (q (w 0xdcc027403d99c2 0x333a027c6b3025e 0x11cc2388cd513ea 0x22403f8ce1007a) (w 0xf666880210086 0x2a5c02081cb00e5 0x35d40eb80ed068e 0x15542ac842d0842)))) (q (q (q (w 0x1ec39786c5007a 0x84021808900fe 0x142201ec1cf02ce 0x22403f8c790b46) (w 0xf4045c0210086 0xfcc3178221009e 0x309c309861b1932 0x840218a590062)) (q (w 0xc629b8441087a 0x2542aa8d1519a9 0xd243cd89eb19c2 0x22403f8a59039e) (w 0x31040b38cd1086e 0x185c316818500e6 0x31f42b188ed01e2 0x8402185370062))) (q (q (w 0xf41b989c6807b 0xfcc07380eb0086 0xc407886170c5a 0x296421e80210a6e) (w 0x1ca452b8a1a807b 0x23b4490855f00f6 0x18b41f98c7d0ac6 0x296421e80f10c2e)) (q (w 0x14dc018803d005a 0xb2018c0210086 0x135c088810d04aa 0x1fc03d87290e76) (w 0x22c24980430112 0x84018849f07e6 0xf60e78a59087a 0xc44490858b1a59))))) (q (q (q (q (w 0x10c1b98adf0cc2 0x168c6308920809f 0x10c044807f0b16 0xb6416440af8042) (w 0xb24133859b048e 0x1c2c349876b013a 0x86c1f0823b0eba 0x24846e08c61048e)) (q (w 0x45c08f80af180a 0x135c082804f005a 0x1ca434f873b14ae 0x22c01e807b0e5e) (w 0x124c24f83f3081e 0x29642fe86470062 0x84021808900fe 0x2f1c018ccd1087a))) (q (q (w 0x2964010849f07e6 0x134439e8935090e 0xc429c85350926 0x22403f8ce109ea) (w 0x162c0e780210086 0x11244bd8722807b 0x2944694873d0476 0x14d424984d100e2)) (q (w 0x24846678cd108e2 0x162c01e85a30b4e 0x338427a80310bfa 0x84021808900fe) (w 0x199c404403d839e 0x27d4472404f8fee 0x10c6688bfd181e 0x13c0f78ce30aa6)))) (q (q (q (w 0x1cc4cd81790e96 0x59c249879b09a2 0x13d401885390a6a 0x84021808900fe) (w 0x196c2e88eb680e3 0x11a42388ccf0be6 0x1ee0218a590042 0x13c26881ef154d)) (q (w 0x14e429a81790926 0x22e27a8a6900e6 0x1c4045807b19a1 0x22403f8ce1007a) (w 0x73c01880210086 0x13440a684d6807b 0x1aac39d82d9017a 0x25c4a3872f0e52))) (q (q (w 0x34546678cd519a2 0x75c249849f1a7a 0x15542ac853508d2 0x22403f8a59007a) (w 0x73c01880210086 0x158c0418a2a807b 0x10c044807f18f2 0x2cc2038c0310042)) (q (w 0x158c48a859d178e 0xfd4018853911da 0xf60108043007a 0x304203dc22d155d) (w 0x14e40108563143e 0x474728408b8062 0x3042057c0731cee 0x10c54540b18062)))))))) (q (q (q (q (q (w 0x182c021865e81cf 0x3b601080310a6a 0x33540238201018d 0x1a7c1658091012e) (w 0x370412380af0ed2 0x3a8c767802d055e 0x39c076837506e6 0xa0c058855f0c16)) (q (w 0x10c044807f14b2 0x59c038803d0042 0xc429a84930a72 0x22e045892119a2) (w 0x2c6023820102b9 0x118422383dd1771 0x13b4239855101cf 0x3d1c67080b309e2))) (q (q (w 0x5e408180b119aa 0x135c082811d00e6 0x1cb439f897509a2 0x10c044807f084e) (w 0x124c63f853900e2 0x840188535093e 0xdcc016837519a2 0x162c32d4103807a)) (q (w 0x3b40818767090e 0x14d430580710086 0x22c2e280210062 0x8ac03d408b8062) (w 0xc463f808b0452 0xc429c8b8f00f7 0xdcc057802c8117 0x22403f808b01da)))) (q (q (q (w 0x1c401e80210086 0x61c29a849302ce 0xc6018853900f6 0x206201ec0830561) (w 0x2a543a087d11bae 0x38540b3849309a6 0x32e429c8535108e 0xdc41e28cc90b6e)) (q (w 0x38241d0871d06a2 0x29945e684eb0462 0x17545458bc300fe 0x264c010862b15d6) (w 0x12f429a40438062 0x3bbc21785b707e6 0x2f0c53280431b22 0x18ac4c98a8b179a))) (q (q (w 0x840188aeb0baa 0x1e406580ac8087 0x173c02189b3065a 0x1c745758e091326) (w 0x2e92010c0210062 0x134c2688cdb1a1e 0x32d2018c4d11afe 0x11bc6f1404385b2)) (q (w 0x2092038c54f0aa6 0x67203cc7d106ce 0x35e4271407b882e 0x35ac03f40839596) (w 0xd22045c4eb09e6 0x3e419b40ad877e 0x345424586e8815f 0x32e58b8b7914ba))))) (w 0x3b62c6893b19ad 0x40e40e81dd0ffd 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14647012050793696149510),(7,1026919682631073927),(9,1026919682631073959),(10,1026919682631073939),(11,657604719695413264),(13,56219515116004345651650585),(14,14362787926),(15,6510901100099409290624416715309073),(16,2039994),(18,71946777681974904163101240706308759581),(19,827042477460455760500823244872),(21,931005871429744064899861381174),(22,138550948839478),(24,103371643899066700337438802),(25,9150666050926625734753),(26,124528251687765581851000857),(27,8194341086019048516537196612861966),(30,1121529913046286504),(31,1085497817962438868),(33,202325776801900),(36,16241868957),(38,6309146804614532038670),(39,138550948626460),(40,279804675603069032757079588895),(43,16241647730),(44,9187568535829147361433),(45,941344690761965702),(47,1072086299601816092997629239310),(54,238051851206688),(55,126450682552335),(56,8276094665860160089353458796740640),(57,138550948642846),(58,12483190862),(59,9150422813659485626426),(60,1116979579207491614),(61,25942769225122153660669548427196984680334556897306),(63,14362820694),(65,65289927304984464110731294),(68,16309223639),(69,8965955363578688839769),(70,247724369865023502),(86,9334903784441547784225),(87,56826413324833400894414988),(88,65287861012938631364616327),(89,123155772473377),(95,15975344271033375260704),(98,118210990121095),(101,8412728725735952588945),(102,72845455256526777952116878),(104,4543774787472882829974632714567816),(106,708186330525489717430808944659),(107,6957173539756478022558477596229657),(110,465561775529117575319551556915063255744546),(111,102266796138550),(112,34457485285851971472023562),(113,511841506800300719987525046715560516452374),(114,7896026205551422775430),(115,826974172819597133426425659462),(118,299615645461887276137289482254),(119,599200459920898706105029754911),(121,1035928528602734689),(123,131951999451151),(125,64383048328715367900954771),(129,125904685858849),(131,10671595659),(144,1771076599854733115406),(146,123155504037921),(149,155185875094005305429377127046687840534551),(155,8855405529915917942896),(161,963870386017198219),(162,544988887400284185),(163,626434233131464576855689134102),(169,29233222134314316329596796922178171858345584148490),(170,131953677172766),(171,139103322185943),(172,5903665253401217884300),(185,13758849181),(186,720663362091008142),(192,9335169526510873321641),(201,139102315454652),(207,6715331001493094449206),(209,4464359791308229099552),(217,247725469376651278),(224,299598114081900267279946555406),(231,138550948593688),(236,9297870667660967288857),(239,123155906789409),(240,36573216146123571549315086),(244,123708548259985),(249,1094498418938814599),(265,100953275899578734174461966),(270,91819019944070),(271,94018043199622),(272,98416089710726),(273,124804368777350),(275,14905419600110310195234),(278,99515601338502),(285,23757471843),(292,76473745654671270527770769),(294,10847144912192706764806),(299,126456052383911),(300,123155906150433),(303,716156463526002742),(308,1022662088029662530511866953759),(320,16107610289),(324,16241868914),(325,1342104577746755594),(328,9150404799260976144438),(330,102266125508746),(336,1080987066475348001),(337,1013428126947156118),(338,500916249596007452038377671161135122415682),(339,1139543210836074669),(341,2176931996571732795406),(346,918831641232777354),(347,1121528813870252205),(348,103972048137830297382748184),(349,270233571908861969),(350,1117024664621293736),(351,9335133469124001595504),(362,1657391190910009385),(367,16443416730),(373,355816809376776223),(374,119311441674439),(375,123709554942107),(377,2213861508018545573910),(379,1139547611231740086),(380,1094501717406695558),(382,11289920813158069854226),(383,11289920815357093109778),(384,1139544311891157173),(387,1008923974476701785),(388,1654867),(389,134156727574675),(390,837769598330101906),(391,1089971177462849682),(396,36574286124867380379582496),(398,563003285641297949),(399,931043344219167655751412547668),(400,1116994974383554617),(402,1117015863091470423),(405,16980025523),(408,827043686792081226203111088138),(410,86447125146319662665621518),(420,86871888822305),(421,12618482758210296528918),(423,1080992018707652811),(430,5829855740962542395422),(436,2434136757675242939008448914014232),(438,139104932790350),(439,8892371075658583056529),(444,9187523502580377649304),(457,1139544311555858619),(462,131955691233424),(468,1441220604195110944),(474,2515266397298923014271456770277404),(498,12483543095),(501,4169319975817327067153),(503,2176931990524217401358),(504,270246216292581401),(507,3579060206902842753046),(510,9335156016812308357286),(511,12027736550504451858438),(516,9335169526511208628397),(517,1035946675981140168),(518,1035951070201561121),(521,7302553929377092452842147573727270),(522,4464630027627306311705),(524,297137347494756763937762803746),(530,1121514518809747640),(531,16912957541),(541,181424519471114),(543,13758849163),(551,563003285641232413),(554,4169450602749730717728),(555,7564079388915934544008),(558,9334975841487306236045),(566,279798327746274769736753741855),(571,5829828728713110102049),(574,2028478670243140771177216585777168),(575,1139543211977154720),(576,8412728725739240947857),(577,86744892178375571109511200),(578,1085492869623087313),(583,123159598211216),(586,166033839439910),(587,1522279351851835410),(595,9335174030110702010446),(603,136351656902713),(605,1139535512979595432),(612,123708548292761),(615,8701861847966236941350088009269262),(639,1117015867252736089),(643,103375628089502813068115986),(651,133605092466827),(658,128108205777049),(661,4169319975818065346591),(669,963853889651286094),(676,307039356319737415769300418588),(688,4316799350066922192914),(690,16242229475),(691,15838961803),(694,5756041752418271895585),(696,9150670557827942711496),(698,1026944420635943057),(701,508950192561848351),(702,9150422813660022513722),(711,2454431560583041301546289728946210),(714,931042139757982528365619109949),(715,13282160193960348811304),(716,797180568713560095),(725,139104395894938),(727,1117024664621465768),(729,9335137992516516282537),(730,1117024664621220008),(740,2535581007851665260734022372622370),(742,37480722217142522764345388),(751,139104396001466),(752,1135039063399170220),(754,508936997013020697),(759,34156139261164601313984526),(760,9335174030106943537182),(765,1026919683100868776),(767,130568453148416927244681254),(769,93696068076206599713513494),(775,1121529912039489715),(784,9335174025160148033689),(787,4237311745521495003116912528502993924059963426),(788,819742001720664094),(796,9187523509180333392056),(798,76473708765689469635887285),(799,9335169527061367193780),(800,1117027414004367540),(801,76171514204273961841918163),(802,9298276039463032750258),(810,4169229890630640156686),(811,1103501218134016168),(817,1396146123604959254),(821,307043587818360484003345612858),(828,7627097172625338603273428251639856),(836,14351864145614343323654),(837,1008893738108371040),(838,14499438098204019736582),(839,14315123789751604543522),(840,2312442300355490579888528234397714),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,3449143),(845,16241279006),(846,4169401058206094426144),(847,3547439),(851,3481873),(852,3514641),(853,3547409),(854,2312442301262406305528384630046738),(855,3449113),(856,3547417),(858,163425615864559321056148537350),(859,188030850195478),(860,3416349),(861,3383583),(865,65289410557456870878118033),(866,3547423),(867,14499591230488700059682),(868,14647165183078376472610),(869,14794739135668052885538),(870,14499591248083033849922),(871,217711624732730),(872,1139547611231617208),(873,3186983),(874,6044886001461046055642087851098151),(875,3186987),(878,270242368740180000),(880,3481903),(882,4169432579003291844622),(883,1396146123605008409),(886,1441220607818858525),(887,1589801458478759958),(888,1121521666641600657),(891,3547447),(892,80273610948686),(893,2629947),(894,32987429388305),(895,80273610948675),(900,3547457),(901,3187043),(902,1139544858627047580),(903,219910647988282),(904,9187577553474769576146),(905,222109671243834),(906,14942313105852063088706),(907,15052993570294320398402),(908,3187015),(910,139104933011629),(911,3187019),(915,3023183),(917,24181431311140196295327758),(918,3514703),(920,1026944424662892697),(921,3187027),(922,2908499),(924,26297162157928485549760526),(925,3449175),(927,3514711),(929,5132063721132078088643744392986760),(930,3318105),(931,16175087821),(932,711649014735487006),(936,614090803520939420316755820574),(937,127004197142558),(939,3252579),(940,3285347),(941,1035908187906162790),(944,3383655),(945,2941263),(946,3837386676579871416342),(954,125359426314385),(955,1089951383434608754),(958,34155991682695765881520145),(959,1080944184179867760),(960,15167996043),(963,100954603655337670183878670),(964,1549697656571709014030),(965,702641815480746012),(967,1896081971361808440),(968,1116972981198831736),(969,139104395853993),(972,4169319978016350322705),(974,138549068783646),(975,224308694499386),(977,299616552525258930575983132742),(978,1121530463943147702),(980,3416445),(981,166031557738513),(982,3383631),(986,65288746582760457151651976),(991,4868332949770555592031013840355358),(1002,684627416971264024),(1017,9298280542513911234761),(1021,911196410293036462894704099358),(1030,1441184320109936669),(1045,819735405792378934),(1047,837749804301860922),(1049,1445717610041311280),(1051,9298276039463033012434),(1052,31133418919791602167963673),(1053,14315123807345938333762),(1055,1008886590141939808),(1057,282270278373146871828672757766),(1059,123155906756641),(1061,9335169527061703049402),(1063,133605831123122),(1065,1135006073687965820),(1069,14027432106),(1080,8265105217604838694970),(1083,131951998935070),(1101,508963937866678304),(1107,76170812840636257952587798),(1108,8855446079355061403737),(1109,684609272277508129),(1113,96723363809133163582980128),(1116,1008905284121591904),(1123,1035926881885814886),(1125,1080962878159519856),(1131,16309330098),(1143,1639378441399271468),(1144,12322934001327489499206),(1145,1026940026280878283),(1146,1360149212691685393),(1147,2941249),(1148,2629919),(1149,138554572242993),(1150,26599578080260235488075790),(1151,3837386676579334406158),(1152,9150621011627119288416),(1153,1117015865104793657),(1154,2941215),(1155,2066251526631850197006),(1156,3449209),(1157,3088705),(1158,4464634545523873218592),(1159,2914918868503589281814),(1160,1035914782559559695),(1161,9150593986187708997784),(1162,133606233923782),(1163,1026940026482163865),(1164,3383599),(1165,277330306866150144393750085666),(1166,36574286124867380446691360),(1167,131956428898385),(1168,138553901662310),(1169,13872496542763753201752),(1170,34155733468823773904101398),(1171,34155733486838172413583382),(1172,36573843362457421347078166),(1173,127243907148985244444270679),(1174,133606166577322),(1175,36573843430029008950460454),(1176,9150679567770338803846),(1177,594245071879327059109264850984),(1178,3481959),(1179,9187573055923462873261),(1180,16309215434),(1181,1508768004556062768),(1182,111526358554691710335696904),(1183,307042076661049923723839471650),(1184,1360143716006101034),(1185,8744526868602383892494),(1186,175929444204576),(1187,12322933991431280402446),(1188,1080949679992578107),(1189,8412683683694915035271),(1190,123155906691105),(1191,124523824041332732282142752),(1192,10551785325185745502233),(1193,1396182408629731366),(1195,118211527385238),(1196,36574286196933771651383344),(1197,1771076599854733148174),(1198,10551974489564368805902),(1199,75264524642103368145567896),(1201,139104396050640),(1202,125359426371738),(1203,12617969311017995788313),(1204,1121523864993988761),(1205,1139547611231568050),(1206,139104396001482),(1207,2213825479221526577166),(1208,86871619780641),(1209,6752269527285920596103),(1210,3514721),(1211,2892097),(1212,11843372698606636367901),(1213,3481935),(1214,2951834876849242325006),(1215,29319845686869884500394006),(1216,12618009843414642122777),(1217,1134987379708313724),(1218,508937546768842766),(1219,3383607),(1220,4464634531777025081376),(1221,11843201539279130247199),(1222,2029358041783033077782),(1223,2810167),(1224,23878351220444054044270614),(1225,2072805),(1226,9335065930524431892640),(1227,2810143),(1228,26599578080260235488083990),(1229,3383639),(1230,3088727),(1231,10588822942266880737311),(1232,16241279009),(1233,151046518514938761147261861910),(1234,1292563332980850710),(1235,2810191),(1236,806238351946498182),(1237,9150593984536427307062),(1238,1544788004408262687),(1239,3514655),(1240,118761685434515),(1241,76473745663674068514472104),(1242,133606502359210),(1243,270242368471695374),(1244,108505704541429080116363312),(1245,34155733468823776722681870),(1246,34155733468823776454246414),(1247,29319845686895725640941582),(1248,9298280537558256320614),(1249,8892357587952331227312),(1250,4908907689728908343665829107286130),(1252,12281397278),(1253,139104530301141),(1255,4169216392477416931360),(1256,138550948626493),(1257,1035930179346415677),(1258,1072086300081512511404085870623),(1259,886440030384621484789832400926),(1260,2066251526631850164238),(1261,1771058585456223633422),(1262,118211795427475),(1263,72846304000435343800713398),(1264,9150670557827942449320),(1265,16711983288),(1266,14430150810),(1267,3481969),(1268,1914091971019407408),(1269,23879015370781403396653070),(1270,72846304000435343800713352),(1271,31133049944360135990435854),(1272,4169450592850904563729),(1273,175925618802705),(1275,10335445067),(1276,819717261098623030),(1277,1441218405239021600),(1278,136351858475181),(1279,101716705247376),(1280,12322934001327489499150),(1281,68916704763853643288092822),(1282,1026938926702100680),(1283,65289669010057027776749704),(1284,2029367051181713702926),(1285,2914774735723327381526),(1286,1693488165703065656),(1287,13872496542762679066649),(1288,270242368740130830),(1289,139104530112690),(1290,136349642858551),(1291,14094393503),(1292,13872496542762075086873),(1293,1612345298024710199),(1294,1103514963975757970),(1295,15167873163),(1296,72541305209580082103050254),(1297,132506722246861),(1298,126458267099283),(1299,139104396001450),(1300,16980476021),(1302,16980541501),(1303,10589570575541299576857),(1304,16980541681),(1305,508966138500431886),(1306,118211057508499),(1307,4169211886127802425366),(1308,2213861520664204410902),(1309,16979501165),(1310,14094393491),(1311,16980476085),(1312,16980082797),(1313,16979435581),(1314,1085497268072218825),(1316,132506722107441),(1317,108208048433055081740124230),(1318,139104932765884),(1319,16107307057),(1321,1035946125889290374),(1322,133605092442251),(1323,3449191),(1324,16913309882),(1325,1139536064614637756),(1326,1026944424662982860),(1327,851282596235452572),(1328,73144218453293960960344096),(1329,68917073725762763497234582),(1330,1121521666642092236),(1331,716158662347989131),(1334,14942159955973921456143),(1335,9298167906338033598497),(1336,132506251952273),(1337,1089987120515678387),(1338,127248408177052279909048358),(1340,15101141152),(1341,139104060383445),(1342,119311374540934),(1343,12987016787981636993041),(1344,133605160050838),(1345,1679514),(1346,16309199002),(1347,12986944727638752886809),(1348,534852967607865303783185719431),(1349,136905573990569),(1350,118211594494102),(1351,819734300642762767),(1352,15089999657227509891106),(1353,1080982122229792827),(1354,26599578134303431016529942),(1355,10551929440923711389721),(1356,1094498968359362743),(1357,127007620407462),(1358,1044962122311319761),(1359,16926990841650492131688462),(1360,1441220603993653277),(1361,616566985314505793359047762065),(1362,12323339334091253866566),(1364,29319698144468883111936022),(1365,29319698112917294823981070),(1366,9187573055923462873301),(1368,1040432130444902538),(1369,16980394189),(1370,29319698112943136233275424),(1371,1292563883072307222),(1372,16926990841650492131721238),(1373,10589570575541366882336),(1374,26599578134303431016497166),(1375,29319698112917294823981078),(1376,13577312604388730871887),(1377,26599578080272879938953242),(1378,33853797224871843798065186),(1379,12987052816778052313120),(1380,1139543212044034234),(1381,118761685926023),(1382,100954161410866409458188302),(1383,1657386792527863887),(1384,4543650976843788991229304192106526),(1385,136904298914000),(1386,9335174031210213744855),(1387,10551929453568162258970),(1388,103366957998188231465033759),(1389,13208413754460270772294),(1390,1121523315976634537),(1392,1080963972637270070),(1394,1094502268303753416),(1395,16106766385),(1396,871577493332486215196691660830),(1397,139104933011692),(1398,1855536378965262368),(1399,1504286943306440718),(1400,1720525),(1402,1080966725309087856),(1403,837768498281513018),(1404,36574286156395326617550880),(1405,279798327746243231345021263889),(1406,1121530461929537689),(1407,118211594018951),(1408,31133049944370581350899734),(1409,9002984002601855721625),(1410,4464580488581496635424),(1411,100949475365906288218857546),(1412,125358554308808),(1413,1121528814205984976),(1414,123709018054801),(1415,4464634531777024884761),(1417,1504311682318065678),(1418,1441214006856777753),(1419,123708816728209),(1420,1445722007819452472),(1421,4464621029226359226400),(1422,72846488431799447536992288),(1424,76473598058137451399413792),(1425,1261651),(1426,679963),(1427,1116994972370288697),(1428,1085497268072366249),(1429,34156139369251542462447686),(1430,282270278373169389826809610246),(1431,139104597008541),(1432,9298253519815964197066),(1433,118761685827607),(1434,1116992773749678110),(1435,2434166482744992868098160277864488),(1436,133053457252406),(1437,12655605911796836663328),(1438,1117024661197946937),(1439,13557522591),(1440,127243907144476693860114454),(1441,1116992773615460380),(1442,9335174027361922941128),(1443,1720395),(1444,72541378996546480933953562),(1445,9187564043226314358984),(1446,1080950781651591198),(1447,16980517045),(1448,1139547061408858324),(1449,837756402579759239),(1450,7416487435122425118868),(1451,564565645203929936007949082760),(1452,931039717331005828323848421448),(1453,972895731106177177),(1454,1139547061408858329),(1455,123155906297871),(1456,1085494518957547718),(1457,132506990485703),(1458,132506990485680),(1459,74962256289173873105682464),(1460,76171477315283916290687186),(1462,1139544311555875029),(1463,1139544311555596466),(1464,139104529850525),(1465,8296332496021207130562548075782162),(1466,103375628089503363965288518),(1467,968389381894381703),(1469,297137347494716231541116469282),(1470,4464382312055279190038),(1472,34155991763778153507848224),(1473,14429937811),(1474,1532043),(1475,26297162157928486757777430),(1476,1080990361923018823),(1477,1504313881341321230),(1478,1441220608087490592),(1480,1851531),(1481,1302667),(1482,127008761258150),(1483,12987016787981905428497),(1484,118211593429015),(1485,1040450275608019079),(1486,1139543211306008777),(1487,139104395927753),(1488,1139544311555645621),(1489,63475173277808086433841299),(1490,8486322015906839584791),(1491,16242098381),(1492,1085492869622661273),(1493,12618036865563303231567),(1494,9298240001318688735419),(1495,1085492869623111840),(1496,1261643),(1497,9335169527060830519496),(1498,1139543212379734217),(1499,1040450275608092807),(1500,6774572421017909044438524787998786),(1501,1044962122311057576),(1503,1085492868750647441),(1504,1121528812594897041),(1505,1121521666105204940),(1508,1040450275608289415),(1509,1044962122311344342),(1510,1121521666105114777),(1512,16242024634),(1513,65288783476248604570755208),(1515,14094147731),(1516,16980074669),(1517,139104932552885),(1518,16980222139),(1519,9335174022963138322619),(1520,53199119357155448965939336),(1522,139104395567261),(1523,16979959965),(1525,12618117929806504124441),(1526,1139547611097399465),(1527,65288746528717261354746001),(1528,75263602025646816876478609),(1529,247724370334834713),(1530,132506721067057),(1531,100066161770511),(1532,133605830877331),(1534,12987016787981637378080),(1536,9335169527061702738093),(1537,1360119526280503334),(1539,15101263953),(1540,13097638680886774136866),(1542,76473745663680668939722921),(1544,124258371453066),(1546,9335169526510806311126),(1547,15089945614031377539106),(1548,139104530112700),(1550,10551929453568162258958),(1553,9335115453075754942620),(1554,118761685704851),(1555,1121529913046376658),(1556,1121529914053157080),(1557,139104395854000),(1558,1139543212178481356),(1559,1085495067505270953),(1561,1117015867454570701),(1562,851282596369686674),(1564,65289853522512868277403784),(1565,34156139369260888915304480),(1566,12987052816778589241376),(1568,16308740243),(1569,123709018071185),(1570,1139547061408899277),(1571,1121523315305160857),(1572,5903674262249538740366),(1573,1139547609419415733),(1575,1544765462204956694),(1576,9335174030109963845837),(1578,74962367014717751138255046),(1579,116009685147786),(1580,247605539200120032794440384522),(1581,819740897712545809),(1582,1441220603456782365),(1583,102266796220470),(1584,13208337187767973437495),(1585,1085492869622636697),(1586,123615100291544634567647238),(1587,1441220608355901472),(1588,1747451634491203618),(1589,1819509228529131554),(1590,819754099772031030),(1591,123709018054809),(1592,819738701575143457),(1593,133605831155925),(1594,139104060137629),(1595,1967611635298214628990811881299983),(1596,1135033562417520711),(1597,133606166700245),(1598,133605830647955),(1599,1654931),(1602,86871082917903),(1603,8966158076695654613196),(1605,50180425894265383714990096123265630242),(1606,13245271208861257801798),(1607,8265118744350733107257),(1608,972895730300936330),(1609,571996609764109550677863374870),(1610,1008921229120831632),(1611,98416425255046),(1612,8966135548799832473746),(1614,1896081971361939512),(1615,133605831139506),(1616,8966135551548611543186),(1618,1040455772025569414),(1620,968361341193633816),(1621,73450766964290252902662348),(1622,11031603344631304355874),(1623,128107534688406),(1625,127008760782983),(1627,1040450275608436886),(1628,13557293213),(1630,1035951071812124711),(1631,1094500067468443802),(1632,139102516641946),(1633,1121528813870399654),(1634,9039449580055130734624),(1636,1139547611231699126),(1637,16980541645),(1638,15168282794),(1639,138554572750960),(1640,16912957518),(1641,10604380175),(1642,138550948528144),(1643,12322888959833724805134),(1644,13577312602188029493265),(1645,12617969311018801094687),(1647,8855274911783164182555),(1648,138553499009120),(1649,12987070831177165439005),(1652,202317723697256),(1653,14094393501),(1654,1400971),(1656,26296202859679909463449614),(1657,1089970077414260850),(1658,26296202859679909463449626),(1659,810742502202261534),(1660,1040455773099180166),(1661,133606166544550),(1662,133606233923750),(1666,8892375604000980631728),(1668,139104396050608),(1669,8966153565944704819334),(1670,1139547611231781052),(1672,65289927304997658451706002),(1674,1026944424327389329),(1675,1008925627905581208),(1677,1286283),(1678,12987016787981905813536),(1679,13577348635934797389872),(1680,1657391190910009447),(1681,1085494518957547689),(1682,8892141388778314014750),(1684,26599578134329822517215302),(1685,111232982460225891686809632),(1687,1135033558256771143),(1688,1121528814205984944),(1689,139104395681965),(1690,9150666051479267508390),(1691,133053390503966),(1692,1139547610761617589),(1693,945858186933665938),(1694,1085492869623120084),(1698,139104597450940),(1699,139104932790453),(1700,9298276032309361516649),(1701,133606166700233),(1702,129757540204716),(1706,31133049948876931300982798),(1707,9150296691430516383774),(1708,1135039062660710570),(1710,1116991675178483832),(1711,6715326496793754263686),(1712,124806650757288),(1713,1080982122230399088),(1715,9150548930945954291766),(1716,13872496542763753201720),(1717,133605160050823),(1718,123615100178952994481725446),(1719,13557522589),(1722,136903225057464),(1723,122407429003676895716900930),(1725,8523413693229625057414),(1726,13208413754460270772262),(1727,1035914781552861214),(1728,127004197232670),(1729,4464580488031405129753),(1731,133605092581515),(1732,1026919682631098536),(1733,98967590600782),(1734,126456051646503),(1735,9187564043226314096808),(1737,133050571571215),(1738,963870386016215063),(1739,1026944422649266333),(1740,7896044219949998620695),(1741,8486186851288941322263),(1742,1117019163639873575),(1743,16309215386),(1744,133605092892873),(1745,1504245711217672223),(1746,12322888959833657655327),(1747,11437373169657520111647),(1748,411077715929231053555777610326019267510278),(1751,139103389049005),(1752,138548934721597),(1753,175929444237344),(1755,11437247068317056942099),(1757,2914801757321091604502),(1758,133055940870240),(1759,30788406132753),(1760,13208332681419566997559),(1761,16711983320),(1762,131953811923116),(1763,1035914785915191329),(1764,1121498023584800846),(1765,9150688561780017922200),(1766,1288047087694594065),(1772,122408351372412926619615298),(1774,132506251927697),(1775,11143175525098584375334),(1779,1040455773099180175),(1781,117570471193471488694116358),(1785,97020909219052508233990176),(1786,1121530463808970936),(1788,15839371434),(1789,16174915754),(1790,134156727935186),(1791,14362001441),(1792,1657386792259280913),(1794,117570471175457090184601610),(1795,1139543212379472041),(1796,139104933011644),(1797,16980517052),(1799,1022632166377712273343293677590),(1800,1292566082095407129),(1801,76473708765682324487798937),(1802,963870386419859479),(1804,15237406969485557424159),(1805,139102785282236),(1806,1121515067961442473),(1807,9335137972723561889948),(1808,1121528814205984849),(1810,30225580726326077035995175),(1811,5132066196407472442726687203328169),(1813,139104060055725),(1815,1360107979998871563),(1816,12987052816778924843040),(1817,9187527987483609186358),(1818,3210003715043029680153),(1819,819738704729284624),(1822,85772108693537),(1823,132506319282349),(1824,138548666589208),(1825,133051108532248),(1826,1288072926284996630),(1827,1288077327485624345),(1828,138554706690072),(1829,1135006073687965811),(1830,1121530462130839705),(1831,1139547609419391129),(1833,8855256872091256086551),(1834,8560329705972183736487),(1835,1445717610041507888),(1836,1000352270272777460025936576541),(1837,8892357563211104788625),(1838,355817358729936913),(1839,1116992772810154000),(1841,1139543212379414673),(1844,133056813514957),(1845,9335137963375833579550),(1846,123314123386407213708361757),(1847,138550679396406),(1849,15238032978630190686263),(1850,36573585126071830688751648),(1851,138550948642831),(1854,1121528813870317752),(1855,6825511497648914481166),(1856,29319661111355401872654367),(1857,4612231005115496464416),(1859,11807051246232075173920),(1861,8928926761944420720733),(1862,837749804301860979),(1865,9334831712004035788945),(1866,684613669787197518),(1867,7859033637662647066764),(1868,55617266144289887205113992),(1869,9334867740801054752921),(1871,16913416378),(1872,55616380669045303061651592),(1873,9187505471138766872729),(1874,1139547611231264925),(1875,65288783476248604570755222),(1876,2914887322415409610766),(1877,1085470326144606353),(1879,1121529912375025817),(1880,68623707732133345900019043124610875426),(1881,13872496536165609562167),(1882,13208332681419566997542),(1884,1598832846787977250),(1886,136351656296505),(1887,6825804267362915573792),(1889,9187311809207024689182),(1890,837755302798901281),(1891,123155771932705),(1892,5030572426815351926442546225660040),(1893,65288783422209257534333078),(1894,15168135307),(1895,1026919682966642856),(1896,1657386792527724561),(1897,931005871798895159290219675704),(1898,102265185058831),(1900,16913416251),(1901,133057082081485),(1902,111611772813446),(1903,127558852329543),(1904,86871619936289),(1907,9298275989428407902297),(1908,1135039057291722886),(1909,9298275991627162722397),(1910,74962256293718157952106630),(1912,1139543212044009644),(1914,1089950282312065105),(1915,138555109081147),(1916,138555109621880),(1917,34155733468823776722681887),(1918,16912375886),(1920,100949475365906288218857486),(1922,1040455771018895529),(1923,138552827338838),(1924,163425616196627736531044589574),(1926,133605092483211),(1927,16913416331),(1928,12322861933837510909966),(1929,1950091078002802717),(1931,102264782872600),(1932,133053390454808),(1933,9150548933144977547322),(1936,100949475365900790123339790),(1937,9298167937122211668057),(1938,138554572169328),(1939,138555109081203),(1941,8966153573096564121800),(1942,1089973376486047912),(1943,126456320385126),(1944,131953878524016),(1946,9150666047630171045977),(1947,136351925076083),(1949,9150593984536695742522),(1950,1720459),(1951,515044717463179285298995609736),(1952,9187564043226314383574),(1953,4464621029226359029785),(1954,1085497267736674448),(1955,123709554942105),(1956,972895731106586825),(1959,534854175943384603354314457224),(1960,118761685377159),(1961,85771570913311),(1962,123154966626337),(1964,1288077324264357913),(1965,9187573055923462799541),(1966,75264524538501884481355806),(1967,1288072926217846806),(1969,86871082909729),(1971,16926990787607296603275286),(1972,65289927079803932852248712),(1973,139104395796656),(1974,1080950778497736734),(1975,175929444237368),(1976,4381461043096104420541146531512456),(1977,11807033199947459985440),(1978,6309002663585047068686),(1979,1134992876326101023),(1980,1080963976328511545),(1981,1035927979517337616),(1982,1040450275608043655),(1983,8892168412026620747834),(1984,10551893424771143295001),(1985,15827815375333176762400),(1986,1035914782559182865),(1987,1080990366620844071),(1988,1080990366620327975),(1990,11142671176920262459434),(1992,23878351220444054044270617),(1993,86871888756769),(1995,1080987066341130273),(1996,1117015863494377505),(1997,1008906382692761633),(1998,1121528814205796521),(1999,47755447819081320650424334),(2004,132505111445677),(2005,1292580927314640918),(2006,31132754688364717290020886),(2007,10551893412126692392977),(2008,12359674331350228451345),(2009,100953275899579284265820174),(2011,123314123386405014953541657),(2013,1504246261309030431),(2015,11843318655411645177888),(2016,139101845553323),(2017,1950076232918024206),(2019,123709554925713),(2020,123709554942097),(2021,123709554942109),(2022,139104395894995),(2023,7747992842361058353166),(2024,1026932878649581715),(2026,16980475965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568015 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5061fd811d0ec9 0x1edc3e28d550f79 0x25c16d8d54829b 0x58c197815c82a3) (w 0x6863158a8a833b 0x133a0e5c3a70ff1 0x13e401a41ef935e 0x8a65c48ac2806b)) (q (w 0x8ae2e789cb0b65 0x26ca12ac1e70f6d 0x77440142618342 0x11d476842659042) (w 0xabe16c85ea84cf 0xac641284f90fa1 0xf62168ca2314b9 0x1dd446043119be6))) (q (q (w 0x7c40fa87ed0f96 0x1f2a197c8d303da 0x342a19bc8c103f6 0x17f43f94345801a) (w 0x31a4601868e868f 0x36da1a6c35306ae 0x1cc47a34355822e 0x107449e85ec86e3)) (q (w 0x65c05d43738836 0x11ec3548975172e 0x370c19689b2832f 0xcb670486d10342) (w 0x138a1f3c56318f9 0x1f8220ec49b0a1e 0x1ff2216c7cf03ea 0x3114616442f83da)))) (q (q (q (w 0x30ac3c982e88863 0x117e1e380208893 0x2bfa243c60b1461 0x1c7419644898946) (w 0x34c41368d8e865b 0x250c2e244c59986 0x79c41044cf8b7e 0x95440745098f8e)) (q (w 0x1ebc3e18c6284ab 0xfca291c1e303ce 0x14d2296cc7b1a96 0x166e6d084a3192a) (w 0x16c6055812903a9 0x20408083330361 0x24c02f41018022 0x223c41187c90363))) (q (q (w 0x6c616b81b08667 0x20022d9c4bd02b9 0x13422e5c8df0766 0x30f445d45d989e6) (w 0x20922f9c8ad11ba 0x54a306c7ed03c6 0xdac74c46138132 0x16ce26085b286d7)) (q (w 0x251232cc2d91701 0x196e1b384f91632 0x1342183c307161d 0x75c2ac465d9336) (w 0x1e2a354c5150d47 0x174c2e146b383ba 0x161413e8d348ba7 0x10cc13f85b48da3))))) (q (q (q (q (w 0x1d543848b8c84ff 0x1c8e2a7891d0dd3 0x7523c5cfbf1289 0x32623cdc1770152) (w 0x330a3d0cca509ba 0x19823d8c0131ac2 0x102a3e0c5a9185e 0x14361f4850d0936)) (q (w 0x1e6a3e1cf490815 0x1c9c66c479b83fa 0x1f846c188c08e4f 0x82c06547ff90ba) (w 0x256c0cb86e28197 0x65e04982db11ea 0x42c4a8835f156d 0x76e0ed8dcc85b7))) (q (q (w 0x14141b381f914c1 0x173c5908a30903b 0x23a2456ce8311d2 0x18741d086711a8a) (w 0x22b448e814511a7 0xd9c282881d11c2 0x25720a2c7eb03f2 0xf24411810b0c26)) (q (w 0x223c424845f10ce 0x184e01081f9119a 0x8430983591671 0x1d5438486c50d62) (w 0xf62309c1f90a9e 0xd644ae86e70582 0xf1c02b88671046 0x7e438486c50dee)))) (q (q (q (w 0x264445042c18042 0x167408588db048e 0x219c1bc882306b2 0x1fac1e387c100ae) (w 0x238468e88a086f3 0x1d542a8846906f2 0x8430984eb0582 0x51447387eb03f2)) (q (w 0xde61e382888583 0x16dc4748d6f1d15 0x16746618d311a12 0x184e11e824711b6) (w 0x3e02373cf910d35 0x15c38088230d76 0x1b9c30982cd07b2 0x2284473835903f2))) (q (q (w 0xb041bc88670042 0x15e3f5814511ce 0x114427e85030cd5 0x11c45678bfd0622) (w 0xb640fc88cd111e 0x1c1c4f389751142 0x15c4708b150e0a 0xdf41bc886706b2)) (q (w 0x51447382c10042 0x239a02bc7eb03f2 0xd641b3886708be 0xb061bc8866828b) (w 0x1f2416b808d0d35 0xc463f58d930582 0xde44338f810d35 0x1fac1ec87010d76)))))) (q (q (q (q (q (w 0x22fa309c9a11142 0x219a373c0570ab6 0x1c0435d83791f02 0x82c41188051542) (w 0x23a445086e7040a 0x122c30982cd1856 0x1fac02b88bf1342 0x2a0c52e43118622)) (q (w 0x22c41fa81671666 0x391c722846d038a 0x233c4478849014a 0x23844a287010d76) (w 0x15c45f89a10622 0x514450869b0fd6 0x14545d340578fd6 0xecc47441458e62))) (q (q (w 0x126450e82bb1462 0x14e463f853502ce 0x22842348463086e 0x20140a285551a7a) (w 0x6c4397809318c6 0x223c46682031046 0x2ea410687c91092 0xc464d08057119e)) (q (w 0x89414e80450171 0x1a3436c86a10516 0xa406c816b0012 0x23d44b782bb1442) (w 0x2f2022c2d90126 0x24643538045083e 0xecc2f687010e0a 0x201404987830dda)))) (q (q (q (w 0x82423488230666 0x15642aa87c90406 0x21244748ed90eea 0x26840a488cd111e) (w 0xb644678057028a 0x2282022c31111c2 0x1554411846901de 0xb64022866d1e8e)) (q (w 0x15c0a2831111c2 0x151c0774045919e 0x223c424847100a2 0xb6402288bf119a) (w 0x2ec450040b99142 0x228405289d50e5e 0x2e440280490306 0x22fc466888f1092))) (q (q (w 0x2e616c80451342 0x19ec1ea86490a9d 0xecc3d487010e96 0x201435e86bb0a8e) (w 0x14e40b38183038a 0x268445f85bf0b8e 0x159445080a5008a 0x22c205ece9f11d2)) (q (w 0x27ac1fa83fb1406 0x268446781670a66 0x1d1c46d80a500ae 0x10dc05c88e10aca) (w 0x15c46789c481df 0x100c502840a844b 0x15c4678917044a 0x269c5d542258eee))))) (q (q (q (q (w 0x13cc591829d9b4a 0x11ac2c785788623 0x1c42a8823b09f6 0x2b1c34b8dd90e16) (w 0xb3c1698c6b18d2 0x1c244ea874b18ce 0x2124233872f0f5a 0x268445f88cd111e)) (q (w 0x892199c0a5008a 0x1d8c1994225894a 0x89427083f508ce 0x3bc18888b1122e) (w 0x23a405e84370882 0x15c02288bf119e 0x1d1c46d88a1014a 0x2f605c88e10aca))) (q (q (w 0x15c421983b90e85 0x258c4258a271d9e 0x30ac3c98c2d0b9e 0x191c02b88cf017a) (w 0x2e447085650e8e 0xb341418120817b 0x1352077cc2b144e 0x1dda112c3fb09e6)) (q (w 0x22c409881271d9a 0x1cec0778e9f044a 0x2f40828e450d7e 0x22fc02b88db0aca) (w 0x2e447080451342 0x193a05ec8a1014a 0x234c18b82cf1236 0xd6c54f83d507b2)))) (q (q (q (w 0x29405c88e11092 0x1afc48480bd0aee 0x1aec3a58ac70e02 0x268445088bf1c8a) (w 0x414077c2c1008a 0xd6c74187228583 0xfcc1498dfa8623 0x129424c84010eee)) (q (w 0x13ac27184e71736 0x233c4748e9f0622 0x22c402289a1117e 0xb041bc8867023a) (w 0x2f407780b911c2 0xa241dc863c81df 0x173c1728cf3148a 0x2f40778c2b0f26))) (q (q (w 0x2f632380b911c2 0x2bba077cfcd1f9d 0x2aac3a581670f5a 0x126445884f30aa6) (w 0x11a402289a1117e 0x228405288cf177e 0xa2605c88e1017a 0x201435d854715d9)) (q (w 0x14dc0b38183038a 0x3bc4748e9f0512 0x11a45df88a1014a 0x268445f88cf017a) (w 0x2f605c88e1008a 0x3be0b38b470e55 0x223c2a385410cd5 0x2f6c6794289919a))))))) (q (q (q (q (q (q (w 0xb06615879305ca 0xecc550807b07ad 0x1c043a582890a9e 0x201435e86bb0d72) (w 0x21240b38183038a 0x268445f88cd111e 0xb04474837d008a 0x2f4473802108d2)) (q (w 0x11bc29b80b911c2 0x22fc0528fcf08d6 0x1ee45080451342 0x1fcc3218edb07e5) (w 0x233c458851b0932 0x13ac321428991ce 0xfec39d88db19b6 0xa2419a87390d7e))) (q (q (w 0xf1c43381b71342 0x2f447380570042 0x1ec24980b911c2 0xb0202bc8a1014a) (w 0x8402b85cf0492 0x2e447080bd11ce 0x12d46bb4057919e 0x154c2a887130822)) (q (w 0x1cbc3aa8f1108ca 0x212433688a10362 0x268445f88cd111e 0x15c3e48093008a) (w 0xa4784407b88d2 0x26dc4b782bb1422 0x1d542a885470cee 0xa604982d70362)))) (q (q (q (w 0x21241be807b11d2 0x268445f88cd111e 0x11a402b87c9008a 0xfbc024880480f7) (w 0x24c16b807b10fa 0x65a03dc0570f92 0x11442e68549053e 0xabc1b984b50ce6)) (q (w 0xb5c23d8a7f172e 0x38ac22440b98126 0xa205ec5cf1856 0x1ec05e88e91db2) (w 0x1d543c180b911c2 0x15c3e488490362 0x233402288bf1342 0x11445f8ef5111e))) (q (q (w 0xa9c600402980ae 0xa434d40458892 0x106c3258b368053 0x113449f405784d6) (w 0x2e61af834080f7 0x38205ec4f912cd 0x167454e419780c2 0x421d4249856e)) (q (w 0x1c6438f83ff004e 0x1514152883b1772 0x154c2a88ac709f6 0x1c1c3d689e712ea) (w 0x9e23887010e0a 0x251a144c7370a0d 0x2ecc72442a58e4e 0x1f942888f2b0fca))))) (q (q (q (q (w 0x1d1a153c5130a16 0xf1c7b942c18ac6 0x1f62188c1d7059a 0x1e5c38483110752) (w 0x2ecc3f7861f0c9a 0x2ebc0eb82c10052 0x144c3f6851109d6 0x17dc1668a230b16)) (q (w 0x142c2428a5d0ba2 0x2da2160c2a70fca 0x19b47218c5509b2 0x142c28885130fca) (w 0x1fba153c2c1054e 0xa2153c2a702ae 0x126c3e142c18112 0x3f3a188c5551a7a))) (q (q (w 0x3ac3ea43338932 0x279479e84e31596 0xa9c3f28d3d0932 0xf2452a8f18866b) (w 0x2a0478c4373830e 0xa9c1e483731952 0x193c1e885ec86e7 0x3c64153808886f3)) (q (w 0x1f7405283328753 0x1a8c3e887e51a2a 0xdcc153855508d2 0x17ac0d887828667) (w 0xefc52043d185c6 0x1ebc107846907a2 0xccc35185550ab2 0x1f443f187db0fa6)))) (q (q (q (w 0xcd43f483a906e6 0x224724420f854e 0x3eba107c2a7041e 0x14ba153c0951f66) (w 0xcce2e78b9f14f6 0xcd62b18747190d 0x1e6a1b9ccfb0051 0x382401441438286)) (q (w 0xf4666480288753 0x173c29b84871a99 0x5e402481cf17ce 0x315c67d440b9dc2) (w 0xfd41fd81d50fce 0x124c3ea8d290156 0x14dc1928c41086e 0x22ac02480211972))) (q (q (w 0x5e41e4840b0fd2 0x10b41e587df0286 0x75c09287e11dc2 0x2ac3ea43258fba) (w 0x32a429b81d5094a 0x10b40bc83251a36 0x1f840eb81251dc2 0x102e64f8028864b)) (q (w 0x3eea044c52d0111 0x16343ff44118f5a 0x230465e88bb117a 0x369c13182c8883f) (w 0x1b8435f8699047e 0x11fc2ac42638d82 0x3854085820e885b 0x112630d80288867)))))) (q (q (q (q (q (w 0x1146249855f0c12 0x132236ce550b09 0x1362df85c1086e 0x389a23dc96b0051) (w 0x312a23fc9e31786 0x25479044879786 0x54623a8150896b 0x1dd21a2c3450051)) (q (w 0xd24081cf930206 0x156227cc1df09c3 0x3d6c3d845118a4e 0x14441a442b7856e) (w 0x592288c1d703be 0x14be13f85b504fa 0x1f122bcc1110649 0x78c3d7458f83ce))) (q (q (w 0x79c3e845bf8f66 0x28222dfc5bf03ee 0x86610b8219042a 0x173643d8adb10f1) (w 0x18265b486351bf9 0x3512309c9b50051 0xd74412461b8c3a 0x128e251802886bb)) (q (w 0xa2182c3050051 0x18cc014461f8c5e 0x185630a80288c5f 0xa230bc6170051) (w 0x158c01446198c32 0x18ce2fe86408ac7 0xa2308c6110051 0x17f4187460b8c16)))) (q (q (q (w 0x18ae3158028861f 0xa2318c6310051 0x127c014449b8936 0x12ae2fe84aa893f) (w 0xa2254c4a90051 0x17f450e462d8c5a 0x15962fe85648c6b 0xa231eca990051)) (q (w 0x20dc0144641950a 0x192e57580288c93 0xa2335c9cb0051 0x17f45a8467b96d2) (w 0x1a8655680288d37 0xa2353cb6d0051 0x213c01446b9922a 0x1b6661480288d7b))) (q (q (w 0x2e9a373cad50051 0x17f45d9470b8bfa 0x1c662fe8b5c8e27 0xa2391c5fd1889) (w 0x31cc014472798aa 0x1d8e63d80288e87 0xa21c9c3930051 0x328401447779882)) (q (w 0x1e963d280288f53 0xa23d7cb310051 0x321c01447b1997e 0x191632280288f87) (w 0xa23e4cae50051 0x17f460047d39ad6 0x1f8e68680288fab 0x18fa3f2cb6f0051))))) (q (q (q (q (w 0x3264014463f8bfa 0x1fce6c380288fd7 0xa23ffcd9f0051 0x2e8401448059b42) (w 0x208e2fe8e12903b 0xa2180c3010051 0x24b401442f785ee 0xff61fe8028906f)) (q (w 0x3a7a424cdfd0051 0x3cac014484f8bfa 0x21f62fe8f0e90cf 0x36f2447cf0d0051) (w 0x2fe401448a18bfa 0x22b62fe8f2c9157 0x39a2425c5fd1095 0x24c401448b18bfa))) (q (q (w 0x23362fe8d36917f 0xa2467cc7d0051 0x3a9401448d39272 0x23867ad802891b7) (w 0xa2473ccab0051 0x183c01448e994ea 0x23b660680288c1f 0xa2321c5fd0c85)) (q (w 0x17f402c48f599fa 0x245649b802880b3 0xa2496ca130051 0x309c01448d791ae) (w 0x24de2fe8bd09263 0xa238ec71d0051 0x8ac014426184c2 0x24e65b880288457)))) (q (q (q (w 0x1220d0c1a10051 0x22c01440498bfa 0x145e28b80288117 0xa2185c30b0051) (w 0x3064014403d807a 0xf9e1f38028927b 0x112296c52d0051 0x1e8401440458bfa)) (q (w 0x7ce0f980288f43 0xa20a2c5fd0289 0x2a04014432d865a 0x107620e8028927f) (w 0x29ca2cdc59b0051 0x143401449438bfa 0x10c62fe84308a1b 0xa2244c4890051))) (q (q (w 0xc4401442f985f2 0xcd619a80288623 0xa2044c0890051 0x3abc01442b7856e) (w 0xa630480288bfb 0x230a304c94910f5 0xe8430d49479dce 0x7264d281c88c37)) (q (w 0x10662f584190bd1 0x2f7a4a4c66510d5 0x37e24aac94910c2 0x245c14189618baa) (w 0xeac1d78f731916 0x21946d982d9128a 0x1c2434f886b0862 0x217c2a787550cca)))))))) (q (q (q (q (q (q (q (w 0x1fd427588611052 0x2e024b3c57712aa 0x216223cc59308f2 0x11e438a8e59004e) (w 0x217c218886505b2 0x13ac43088571052 0x150443588690996 0x1fd44b385470a8a)) (q (w 0x11e63fa81f512aa 0x29743328bdd10d5 0x11e6430847910ba 0x1994432872310d5) (w 0x255443484eb1e86 0x83c0f6847910c6 0x1fd44308a5d0a2a 0x3d0c61688648a83))) (q (q (w 0x13ac43089170fae 0x27e45c0454590d2 0x1c8c43282d90b1a 0x7d4332886b0a8a) (w 0x11e4431854110ba 0x1fd4275895510d2 0x152c60a847981be 0x15046288c2c8a83)) (q (w 0x154c234886110ca 0x2ff442c454189d6 0x34aa2a0c4eb0a82 0x30b22a2c47105b2) (w 0x21642a288650e16 0x1d543a7870913ce 0x7d423c88610a82 0x1dd43db45418fea)))) (q (q (q (w 0x5141e48e148a8b 0x150442e886101be 0x70c407414588f2 0x124c29b8a1702ce) (w 0x12dc0f68a2f028e 0x1f5c434801d01be 0x218438c88b10e62 0x150442e87f509d6)) (q (w 0x29920a2c14508f2 0x150442e81450e16 0x12da0a2c47910c2 0x5144a444798406) (w 0x1244588c74828b 0x514430851314ca 0xe7a2a0c66510d6 0x16ec66084ab01ea))) (q (q (w 0x60c6b7815719d6 0x15040248719077e 0x1506332886b028a 0x7fc2c9c17912c9) (w 0x7d41d3869c9163 0x32e446987f51356 0x163449d469d8a96 0x1ae400e8863160e)) (q (w 0x21641a78421100a 0x219421b8453091a 0x21a434e854b08d2 0x215401080df05b2) (w 0x1a7623488650792 0xb042858c2d0919 0x234c402845307e6 0x24ee0f687f4900b))))) (q (q (q (q (w 0x7d40f8854510b9 0x20412f454590c2 0x3e6a4aac1d50192 0x20aa4b3c8610eea) (w 0x2a4055819f02b2 0x1a7442e40c18182 0x218407f8bbf0eea 0x31b413a815a8d3b)) (q (w 0x299c1e083c304be 0x304063869d036a 0x6a452d80b0836b 0x97c0ea819f034a) (w 0x218406081b50102 0x1a0c13a86568183 0x6a412f80b102b6 0x2554040819f034a))) (q (q (w 0x56e06080cf0192 0x218c23882d901d9 0x21a400e858710ca 0x21c48b8a7d0bf2) (w 0x9d41bb826f04fa 0x3a8463681ad02ba 0x20ac7498e9b01f2 0x2ac42c825f033e)) (q (w 0x3040ad80910152 0x2a6430877510ba 0x67c7498e9b18d9 0x259c054804700a6) (w 0x15143fa40a983ae 0x24ec3eb40a98152 0x22c442e40c18152 0x2a43eb886103f2)))) (q (q (q (w 0x78c40740c18182 0x2a43eb80c102b7 0x32e2060c2550153 0x156c7e5851f11e6) (w 0x7ec0fb885d0fae 0x1edc0eb88610182 0x2a43db8c5b0152 0x30659f802c8153)) (q (w 0x1edc0f687750fad 0x1fd40fa885d03e2 0xf24016419f90c2 0x2a443085751f36) (w 0x2efc6e241a9833e 0x3020dac0c70192 0x3d1c2ad851f11e6 0x218412a81fb10ba))) (q (q (w 0x6a43db80a903ae 0x30642e8c710153 0x67c0eb88610b25 0x2a43eb815b0182) (w 0x345425e8cea8153 0xaa060c8611f8e 0x1d8c25b83d51216 0x304016893d0742)) (q (w 0x2a42458d1510ca 0x32c37885751ace 0x156c4308fc70a82 0x23f4407402b8416) (w 0x14b2060c01d0152 0xfec249886315e2 0x218400e80c103c2 0x306407854109d6)))))) (q (q (q (q (q (w 0x29740adc43d11a5 0x1f5c2a088610182 0x2184458885910d2 0x203a060c02b0f6e) (w 0x218406080951162 0x30642c802b0f6e 0x21620cfc8611161 0x171c21b8a8f0bde)) (q (w 0x37c1df86851ade 0x15543db846905c6 0x203c43289491f8e 0x21aa0d4c541033e) (w 0x199469e8ceb1f9a 0x6a42a0886101be 0x1aec3d682a68353 0x385473f8df483c3))) (q (q (w 0xadc63685270c3e 0x121468282cd04da 0x38cc35089150b0e 0x21841fa83fb10c6) (w 0x742f1880f0152 0x34f4350831083e3 0x182c55941f78a26 0x116433f8fcf04ab)) (q (w 0x156c060873108d2 0x216405488610ab2 0x21ac0158a8f0352 0x840cf880f18be) (w 0x38545178fae84bf 0x132c12f82090fae 0x1edc42c88690152 0x21ac0cf880f0056)))) (q (q (q (w 0x155212fc02118be 0x21ac0d480c1100a 0x74430802118be 0x14542ac427d84be) (w 0x7413e8209054f 0x1164342425f84be 0x365a13ec3bf18de 0x1c0215bc25f10c2)) (q (w 0x155423489f303c2 0x38546df41e18152 0x30425b885903c2 0xac3db819f101e) (w 0x35ba060c2b70412 0x25ec12f8467086e 0x7c470a8faf0d82 0x218442c8a8f03ee))) (q (q (w 0x1edc0cf880f0152 0x30415b82090056 0x38547d840c18352 0x33ac21b84a308c6) (w 0x97c0d480a91ade 0x216423a880f151e 0xac3db80c110ca 0xae15b8209033e)) (q (w 0x177434282b30811 0x177434282ad0c26 0x34cc01040c18e3a 0x6a62b2884a833f) (w 0x3040cf87d5077a 0x1f541de83cc83c3 0x7c60608339033e 0x57c27f89891e6d))))) (q (q (q (q (w 0x14dc0e681d1085a 0xce411a837b03e2 0x10c41de83a1045e 0xfcc25f84c70c3a) (w 0x17745188b650e46 0x67c3ea82b3046e 0x19a419041cd8182 0x2c476241f18672)) (q (w 0x14dc11181d10cd2 0x10b405981df1fa2 0x137c0f881cd03ae 0x28c41f984c7097e) (w 0x170421884410b02 0x7845b285f50b86 0xef41e182b3055a 0x3040cf87230faa))) (q (q (w 0x201a060c5dd046e 0x7d4439419f865e 0x2d8c5b041cd8fee 0xc940fc842e83a3) (w 0x22ec0fa880083c3 0x36cc16c8e5683e3 0x3ac42598baa83ef 0x1ffa12fc99b08e2)) (q (w 0xade3d482b3919e 0x1d2c6168ce310d5 0x391449286bb10ca 0x13ac054810510b2) (w 0x285c4078ceb0fea 0x56c52e885d0946 0x27aa188c7d310c2 0x13a41fa885917ee)))) (q (q (q (w 0x2a450b880f0622 0x14dc0b388d3086e 0x30b401643118946 0x2ad4238832f90ca) (w 0x2164433843d10ba 0x13a41fa8403080e 0x10dc25188610152 0xc443e984eb11a6)) (q (w 0x21645fe832e86f7 0x13ac4698861087a 0x34ec015885d0fa6 0x70c35d874b001a) (w 0x2a41888139101e 0x14dc0b3837b020a 0x130c58443118946 0x13a449f86170846))) (q (q (w 0xc4441580eb01e2 0x2184469853700fa 0x2bec3db407d8946 0x2a401587750fea) (w 0x844d540f190c2 0x215c414812b0623 0x152c03e801d0152 0x26ac32e432f88e2)) (q (w 0x125c68e83d10e96 0x110c1f184470f5e 0x19439287370876 0x23c42328b73086e) (w 0x7405488571052 0x11c42f1854b00fa 0xc445fe40658ac6 0x218c03287ad0e96))))))) (q (q (q (q (q (q (w 0x152c03e80a9065e 0x39f41378c6c80cb 0x9264708cc30492 0x26c5ba89970389) (w 0x20ec63286950e66 0xc4608a811b0e2e 0x14fc1f98bb510d5 0x112c2348311095a)) (q (w 0x217c7188ac70aa6 0x218405488571052 0x158c3a3807d003a 0x19ac0e883f28623) (w 0x7462b187470b9e 0x19242c583e90f91 0x212430e81d10c9a 0x266c48484d10926))) (q (q (w 0x26ac188874b0e9a 0x158c19a824910d2 0x152c03e801d10c2 0xc462af8a4a8493) (w 0x192a197c4b11755 0x1664615437b8b9e 0xdec4d5812b08d2 0x21941248863005a)) (q (w 0x215c414854b00ca 0x7408a88550152 0x102470f406580fa 0x173c34281d106f6) (w 0x2a3c1f782cd1cde 0x385443087750f6e 0xac3fa807d036e 0x3c4432424990aa)))) (q (q (q (w 0x2154032885d0492 0x19603e81b71c2a 0x18542548c350d0d 0x2be42e3861d1092) (w 0x149442e84711876 0xb417b88690e4e 0x385443080a910ca 0x162c2b184cd036e)) (q (w 0x741fd88630d72 0x3c603283f500fa 0x127c3f5800d1949 0x3c43a3859f07e6) (w 0xfec43185630d72 0x74430806507ea 0x1dbc5ac406580fa 0x9ac18d83b481e3))) (q (q (w 0x25146d986590552 0x1d543848471159e 0x21945fe874f13ce 0x19944358859185a) (w 0x20a442f84eb0cd2 0x5140c888610152 0x37a124c54110ba 0x516124814502e6)) (q (w 0xd1a124c53b112d 0x20ba135cb4b1e82 0x39d21bdc185030e 0xa7c14543b58ce2) (w 0xf8e23485e68787 0x15cc2b783970b81 0x264c7258a5911ae 0x8ce11b82390466))))) (q (q (q (q (w 0x16344a0869f0bfd 0x8e61198774846f 0x23aa1cbc477107d 0x26b426943ef9e46) (w 0x87c11185c48847 0x137426b801c843f 0x10be249810507ea 0x8cc1f944478e7e)) (q (w 0x11de11988f287e7 0x2592256c233122d 0x8cc4a544cd8466 0x14ee1198a5c8a3f) (w 0x281229fc23314c5 0x8cc24245418466 0x15161198a64890b 0x19ea2a5c2330e61))) (q (q (w 0x8cc00a456f8466 0x3e119800e802b 0x2f0a2b9c2331689 0x8cc61645818466) (w 0x16661198bae8b27 0x1c4a2eec2330dcd 0x8cc5e645ef8466 0x17ee11985fa8c2f)) (q (w 0x1f0a30fc2330f61 0x8cc68a464d8466 0x19761198d3c8caf 0x15d233dc2331045) (w 0x8cc6c445758466 0x120611984808d3b 0x396a350c23310cd 0x8cc47346e78466)))) (q (q (q (w 0x1c761198ea28e27 0x318a393c233177d 0x8cc76747318466 0x129e11984a68e9f) (w 0xdc2009c2330025 0x8cc13043718466 0x1d8e1198d9684c3 0xb4231cc2330c71)) (q (w 0x8cc37842d18466 0x32e11980ca8de3 0x2ea2296c2330a59 0x8cc218476f8466) (w 0x1dd611989c28863 0xa2044c2330111 0x8cc19a40298466 0x121e1198486866b))) (q (q (w 0x6d23d4c2331009 0x8cc45841b58466 0x1ec61198b568f5f 0x2e20e8c23303a1) (w 0x2a441ea40b98222 0x221408e86b68467 0x1f561d08e0a8f87 0x304778480593f6)) (q (w 0xdf42b186671126 0x1d1c04448238cd2 0x2d3c34e40898ac6 0x20ae2e78a271652) (w 0xe84166835b07a5 0x2fb47058e071122 0x164c4158a3f1ac2 0x224c06085cf17ba)))))) (q (q (q (q (q (w 0x1cbc38480890cca 0xf741ed88831b46 0xfca415c82310da 0x368c4414861972a) (w 0x1cf4458c97b10cf 0x221408e86b7119f 0x1ade1ee83db1056 0x1adc415c3c91025)) (q (w 0x224a35bc82310da 0x283451848238cce 0xb142e782cd0bea 0x199c1c288911126) (w 0x20aa2fac86d0042 0xf6c44188d79b46 0x17d43b3872d07ba 0x1d843c686f7067a))) (q (q (w 0xf842bf87690d3e 0x1adc445824707b6 0x1d9c39688d68beb 0xf6c44182470afe) (w 0x1adc44583e107ba 0x1ade1ad88908aff 0x17d435b857f0041 0xf841ed8a1a8aff)) (q (w 0xd040de882a8beb 0x15fc44682d90592 0x8e43ed46b786b6 0x7ac0f187bb110e) (w 0x1bc444348d783ce 0x14440f381eb0f76 0xf6c45845119026 0x235c1ec870507ba)))) (q (q (q (w 0x22c62bf888d05b2 0x2386448835b1056 0x1eb41ee83db10cd 0x220a415c82b10cf) (w 0x14942f6888708e2 0x2f744b483f30b16 0x220a473c6651126 0x239c442811d121e)) (q (w 0xd441d087db149a 0x235c45883d7162a 0xf741ed86651126 0x1c042bf888d05b2) (w 0xf2440988670ef2 0x14cc41b486791c2 0x158c1cc839b0892 0x1ce43ff88848893))) (q (q (w 0xf6c2248883014a 0x219c409851107be 0xa6c62c44498792 0xf641eb835306ae) (w 0x1c2434f89410a22 0x112444585f50ed2 0x1441888890792 0x15fc44682d906fa)) (q (w 0x1bdc35b89448893 0x2b6c3b487090d3e 0x22341f083db048e 0x2562288c35b0afe) (w 0x23d4347858b0646 0x20c4444823d047e 0x33a11fc57f111a 0x23d45dd826d04e2))))) (q (q (q (q (w 0x11a405b858b0f76 0x2444f385eb0bd2 0xce435b82c90de6 0x158c2bf888d05b2) (w 0x222c30985c703ae 0xb54356426d8a22 0x246434c8779067a 0x1b5c11f826d0dbe)) (q (w 0xa6c309828b0b8e 0x1441888890506 0x223416c837d000e 0x1444445835b0afe) (w 0x1f6c1378eca800b 0x13ac0a588f51776 0x187432786510b16 0xcf408282f10c2a))) (q (q (w 0x75c2b183390682 0x224a003c6991212 0x19e432785c71452 0x8f447a858b0bd2) (w 0x24644848779000e 0x8fe2bf888d0dbe 0x58c19f814b0fb5 0x212430a842f05e2)) (q (w 0x193c329861d09d6 0xce448486990e76 0x1eea0a5c1d70ac6 0x17b423480b7019e) (w 0x9fc13c814b0ef6 0x23d469a86d10b16 0xb1c11e809106e6 0xb64002823f058a)))) (q (q (q (w 0x158c1ad857f111a 0x75c44885111116 0x162c13f814a800b 0x8f41b988f50da2) (w 0x141e98703000e 0xd6c2bf888d05b2 0x2244288888b0ac6 0xf644158700800b)) (q (w 0x1124448835b000a 0x219c2bf888d05b2 0x1eec6218886800b 0x1184409809708d2) (w 0x1e6d1846711e2 0x222c2fa87670e5a 0xf741ed82b70ac6 0x142bf888d0672))) (q (q (w 0x2de002886d0cd2 0x204c3ed8f47110d 0x1f0c05e84eb09e6 0x22141ef83db09a2) (w 0x1cf44bd80068297 0x2dc01088910296 0x15fc44683dd07b6 0xf6c2ec4005800a)) (q (w 0x14441400787be 0x2bc429d82c0800b 0xfcc3188822816f 0x21b437f8253172a) (w 0x2124578863d1e7a 0x1442b85631156 0xfcc21e8c108297 0x1bfc1298b95078e))))))))) (q (q (q (q (q (q (q (q (w 0x1442b85631156 0x158c0a5849f1722 0x368c1e588128297 0x2b6c3b3872d1106) (w 0x222c1f083dd07b6 0x224211fc00510ae 0x215c0a5823f08be 0x2a0c3ba414b800a)) (q (w 0xbac75482cd02ce 0x173c33588d7014a 0x21b444186671126 0x22341e58813078e) (w 0x52e00288570296 0xf6c0b380a513d5 0x221c40981eb07ba 0xf2c44187ff0296))) (q (q (w 0x215a11fc00510ae 0x1a136c0050796 0x22141ee83db119e 0x221c1368813047e) (w 0x117c42b40078296 0x1e0038891000a 0x215c33483c710d9 0xd22002c007000a)) (q (w 0x6dc3b18f530472 0x1cc4248400783ae 0x29e411c827d0ab6 0x8bc2da87c88297) (w 0x1a54144423f8bc2 0x9f639385f684db 0x1a1a144c39b1bf1 0x3d6444a42c58986)))) (q (q (q (w 0x1b5c36a42d58fba 0xd8c1b2868f0da6 0x25146d982c90536 0x21d441682d91f1a) (w 0x3f541eb43db9daa 0x10dc15685d287bb 0x11a45a7872b115a 0xb343428e070bee)) (q (w 0xf6c43d85cf07ba 0x1b0435d86e10e02 0x213c79b8ed5038a 0x19a40db802100ea) (w 0xfca156c5770672 0x1d1c42983db8c76 0x19842b285a91c7e 0x213c73e83470cbe))) (q (q (w 0x167c2c343df8cca 0x101c5cd8c570a82 0x180464e43e19596 0x7640e281c10d7e) (w 0xd7c541817302ce 0x1994413884f1e4e 0x1164144442f9c82 0x2ee2144cad31506)) (q (w 0x1b0438d897b07fe 0x140c27e895d0d9a 0x270414488c308e2 0x213c2658443085e) (w 0x209c452857711aa 0x142c58e410cca 0x71c0eb85568513 0x251c1af8b410d7e))))) (q (q (q (q (w 0xfcc2d18a9b1e4e 0x39042c580a50512 0x21ac08281310b0e 0x2e6c24c8c57104e) (w 0x2b2c2038bb71792 0x13ac45289830032 0x2e0c4278b850cca 0x2a0c1f94289909e)) (q (w 0x10be2f28e4087ff 0x260c09c8131104e 0x2e0c792866510d6 0xa2446f884f048e) (w 0x138a221c66510d6 0x100c1ff444989d6 0x112424c84eb09ce 0x110c22484a51306))) (q (q (w 0x11c7a743ff8cca 0x76c3f781d70f9a 0x76e4048951038a 0x1b8416582831999) (w 0x13ac1f681db0d82 0xa2446f82470aca 0x22940528bad0cca 0x213c14485650cca)) (q (w 0x76c29984e283b7 0x62c0c1816709d6 0x19944278189104e 0x76c098842e83b7) (w 0x62c0c48983104e 0x213c792824707fe 0x1994435828911be 0x3c9c1a883de83b7)))) (q (q (q (w 0xfb627584e687bf 0x100c1f9849909c5 0xa242b2874707da 0xf2441343ed89d6) (w 0x78c1ac899087ff 0x390441388a5085f 0xfb408281310272 0x21ac46f8983048e)) (q (w 0x76e14481db0cca 0x3b340ed8b83109d 0xf1c1448565109e 0xb4c34b41db909e) (w 0xfb621e83f28513 0x213a221c6570aad 0x38447c04449878e 0x84c722445983c6))) (q (q (w 0x84e05286bb0f5a 0x1c041ea89fb07bd 0x1fbc25684370426 0x112443588a508b2) (w 0x230a1efc665087a 0xf7c0eb81eb099a 0x199442783c9104e 0x7ac00388c287bf)) (q (w 0x36ca003c84f0cca 0x230c29d82130e02 0x76c05280071376 0x1994452843d086e) (w 0xffc1d083df1e4a 0x3902003c84f0cca 0x21ac56584ad07e2 0x1994413843d0892)))))) (q (q (q (q (q (w 0x62c0c485331306 0x213c1d0800702ce 0x2862003c6650882 0x84e35f86011212) (w 0x3c9c0528f810382 0x12b42c08a6f1c82 0x14cc4c18acb0a76 0x76c0b381830316)) (q (w 0x110421e844910d6 0x213c1e48827114a 0x3142a041c18cca 0x129429b43df9596) (w 0x12b41ef898308bf 0xbc405281b30fde 0xf2441381c1073e 0x10f422088a5000e))) (q (q (w 0x1994224886b109e 0x2a6c4ef8e86800f 0x21ac2e2856506b2 0x76435d87010cca) (w 0x14e40b381831ebe 0x22940828139104e 0x3142738c911c82 0x2b2c24c83f30806)) (q (w 0x1994224887d1306 0x7064278007146a 0x209c4a8821305b5 0x59c0c181891012) (w 0x14e40ecc84f0cca 0x12b42c08e411e4e 0x112443581db0382 0x2aaa0e0c0070cca)))) (q (q (q (w 0x230c5378471014a 0x1552109c82702ce 0x3c9c0ec87ef0a2a 0x2cfc452821315a6) (w 0x216c79281730a72 0x112443581db1bf6 0x70442780070cca 0x153c30086ee800f)) (q (w 0xd7c08581e5123a 0x7661cd85388383 0x3c920f2c007109e 0x13423484751e8a) (w 0x2942dd85bd05ae 0x1f340f288a5000e 0x12b41f0404d8cca 0x3e0412387ef11be))) (q (q (w 0x29434f86c50596 0x162446f4213914a 0x1fba1afc23d048e 0xd7c3c4810b0a3e) (w 0x84c397846707ea 0x21ac0ed8efb1e4a 0x10dc14982830892 0x1c05285bd087a)) (q (w 0x19940f288a5109e 0xfd41af41db83d6 0x10cc0f18789121e 0x76c46182391c82) (w 0xa0c224886b009a 0x2940db85bd086e 0x19940f288a5000e 0x1345c18982809b))))) (q (q (q (q (w 0x1994003884f0526 0x1e332884f07fe 0x251410280271141 0x258c04b8f310f72) (w 0x75c1908957195e 0x7541e583f300ea 0x132c33289e51506 0x21d40108f37000e)) (q (w 0xf2433480490fee 0x1592026c0050122 0x1c42584311736 0x9c4a241db8042) (w 0x3cdc33288a1039a 0x19a43fb88750042 0x55c7e441e5800a 0x1ee40ed8f3103ca))) (q (q (w 0x27241908075012e 0x840db80070996 0xf24026837b0092 0x31fc0c7404d8cd2) (w 0x19a476a40978a72 0xfca0f2c04d03b7 0x14dc54683911c36 0x355c410421389c6)) (q (w 0x2d9c05287bf103e 0x1c642e385b70b06 0x160426c8b5f108e 0x1c2758157095a) (w 0x2943a4435f887a 0x139c20183e18df2 0x255c657896306be 0x1c5c182130a82)))) (q (q (q (w 0x84e21e81e5009a 0x334c1afc2111e7d 0x24446c643ff8122 0x2d9c05287508893) (w 0x147c489835e8987 0x84c0ec85c489b3 0x12c26c41d983ca 0x14ec2c084990a62)) (q (w 0x101c5cd84e90a3e 0x35bc5ee81d90aca 0x84c0268cd3000e 0x28d410f809103ca) (w 0xd72026c1e50426 0x7665b384c3014a 0x7961e48b8307c1 0x14da0e0c5050381))) (q (q (w 0x19a441784a501d6 0x7620f2c04d03ca 0x10ac2148dc50cc2 0xffc108848d018e) (w 0x23c669809116be 0x126468841d98692 0x340ab85550cae 0x87e195830e8427)) (q (w 0x12340ecca9b03b1 0x60c09c803b005e 0xd7602681e50262 0xd745a782e7001d) (w 0x334c1098211018e 0x4e401781310122 0x1c0f2804d027a 0x1c5ec8183011e))))))) (q (q (q (q (q (q (w 0x334c109818306be 0x4e401781310122 0x1c0f2804d027a 0x8461cd800712c2) (w 0xbc1af872703b1 0x4e466981310076 0x27941f98091009a 0xefc0f282111506)) (q (w 0x1552017c007077a 0x334c01781d98cae 0x136c0f289e50272 0xbe02682110a6e) (w 0x1a142dd821f073d 0x4f40068539005e 0x7940038211009a 0x1a5417d82da805f))) (q (q (w 0x702108c0051ada 0x7620e0c0051cda 0x8440e0887302ae 0x26c1f987b9081e) (w 0x1fdc4f28a83012a 0x37c4088f1700ea 0x20b443a804916a6 0x4c401780211e6e)) (q (w 0x79400c813d0272 0xbe0038669009a 0x2e140178b9303b5 0x127407d402f805e) (w 0x369c0308b2c809b 0x1bdc56b8c1d0686 0x191203ac0050d8a 0x5e426640fb8ac6)))) (q (q (q (w 0x78c40488c3104e 0x7060eb81ed03f2 0x185205bc4a3016d 0x8f42b188f5141a) (w 0x242419f834105e2 0x14b465b41db8d32 0x128c27441e587e6 0x126c2714211880e)) (q (w 0x102a0f2c52d03ca 0x33343f987ff1352 0x7962b1821103ca 0x14051809d0d11) (w 0x87e0fe8c488427 0x1a6a16dc3c91041 0x18bc424435d8b76 0x3ad442040298052))) (q (q (w 0x362a1afc2150436 0x26c21f0c793169e 0xbca1ffc1270a36 0x145c1b3860919be) (w 0x20840f1802111c6 0x126e1e38f30891b 0x41424d83c70919 0x4cc3f481370276)) (q (w 0x1d0c2db866a8267 0x2a3429a843d07e6 0xf1c6678d63127e 0xdca099c49b0266) (w 0x42c2174137880e 0x84401d8136885f 0x846191891a826f 0x9ec0af4323859e))))) (q (q (q (q (w 0x3e428a82091ed2 0x9ee0c58f3082bf 0x62c43d866907cd 0x126e0b382ac891b) (w 0x3dc4f58437012d 0x4cc457889f1712 0x20840c581670022 0x25e0be818504ca)) (q (w 0x9b224ec0eb0689 0x227c5c4809b0142 0x47456b86bf0e76 0x2114069849d115e) (w 0x21940c2882102ce 0x9b6002827b012e 0x22ba24ec9ef113d 0x3ac136849d068a))) (q (q (w 0x219446c81851042 0x61427c827b012e 0x14dc04bc48d02fa 0x3aa0bec4a901d7) (w 0x32945c440f581ea 0x227c2db890f07ea 0x3429c867f086e 0x2084432811d012e)) (q (w 0x129445783c9078e 0x9b60be8f25147a 0x9b41e48b2f04c9 0x992136c17d1e4a) (w 0x9ee1e481d7035e 0x3e1c67c85bd0a71 0x3a413d8789047a 0x2194457811d147a)))) (q (q (q (w 0xe7c141800d078e 0x3d41e48821014a 0x25c22f889f012e 0x11641e38864812f) (w 0x1c2c1f980590fd2 0x18cc46583c91042 0x3c9413683bd0772 0x25c1d0889f02fa)) (q (w 0x3cc407584a1094a 0x4d40f2409782fa 0x3ae12380b881d3 0x3d64fd88f91839) (w 0x2209ac12709c5 0x143494009800a 0x9b6002869482fb 0x1c5213dc0050a91))) (q (q (w 0x1441d448d800a 0x130e0028716893b 0x1a3226cc0050d11 0x142e444db800a) (w 0x140e0028c6489fb 0x3762282c0051ad9 0x146d44511800a 0x37600280dc8a3f)) (q (w 0x3812298c00514d9 0x146f54541800a 0x15fe0028e248a93 0x189a2c1c0051cd9) (w 0x1435a4589800a 0x16f600288428b6b 0x3eda02fc00500bd 0x1413445c9800a)))))) (q (q (q (q (q (w 0x54e002815284d3 0x11f2028c00500a1 0x14095447d800a 0x9600280248257) (w 0x7a2e9c00513a9 0x14038401f800a 0x15e002805680e3 0x9a0d8c0050361)) (q (w 0x1412f4027800a 0x97e57a87fe800b 0x1d2c0a7819b0a9d 0x254435f86bb0d5e) (w 0x7ac1ac810b07e2 0x66e57884ac829f 0x60c401814f0fd2 0x13ac45e87ff02ce))) (q (q (w 0x128c1e388650fa6 0x53e05b825f05b6 0x10ca02bc56900ad 0x13d441c425f836e) (w 0xfc60db8b4885b7 0x10ce4a685231f25 0x148e1ea82e31cbd 0x176608e8fab15ad)) (q (w 0x178659a8ad11049 0x17ae41386ed0fe1 0x209a17dc2fb0685 0x12722fac8c303d6) (w 0x11c22b45f789b2 0xd6c30186508c13 0x14dc0c480208c07 0x24944e041898926)))) (q (q (q (w 0x229469783fb0b0e 0x230c0c4882703d6 0x8f41ac87ef0a4e 0xfd42758343067e) (w 0x185c265870a8313 0x6241e3886a867f 0x1afc42786070d32 0x2940e388fd157a)) (q (w 0x1fbc0f188a509d6 0x80c3b74189867e 0x204472387d8867f 0x15d43f444cb90de) (w 0x14240f581e3117a 0x134a132c82104ca 0x1426380899b1646 0x1faa313c4d90d1d))) (q (q (w 0x48c10f463b8ac6 0x18f62388fce843f 0x2f63f48b890179 0x2ff418d841b16f5) (w 0x1c043a583d707b2 0x1a265a78c6c8cf3 0x672346c5d107e5 0xfca349c131008e)) (q (w 0x83c3f0469581fe 0x1ad62b18bba8d5b 0x1ade7a78c3909c5 0xfca366c51b1c9d) (w 0x88432244018802 0x1243ff42218446 0xf2415180b30dab 0x4e4055803903a6))))) (q (q (q (q (w 0x1f140fd88ba8073 0x7540bc80b283a7 0x2ce0eb81390072 0x27f2151c5151e8d) (w 0x16cc0d281b50042 0x2d6c05881630d6e 0x2cc02381d5001a 0xe41e583c90546)) (q (w 0x31a006c1d70272 0x234a058c0cf08b6 0x342568457126e 0xa8c05980470792) (w 0x1562006c1d70072 0x4940eb800702ae 0x156a01cc00d0156 0x5e471e40b38902))) (q (q (w 0x4e401c81d5001a 0x5e40f040c783ae 0x75406380b38166 0x3409c81d70072) (w 0x2ac05981d48073 0x2ce006813903ae 0x255c248845311a5 0x49401c81390b32)) (q (w 0x156c05981d7001a 0x75c00680b3024a 0xe60eb855a801b 0x211c4a686090959) (w 0x340eb88d30072 0x77a059c4890fa6 0x12b4024800d02e6 0xe442381df0166)))) (q (q (q (w 0x100c50340b3801a 0x21c04283f3001e 0x31c7a880c8818f 0x1a4c0ae816301fe) (w 0x253409880470166 0x75c01c884703be 0xa9c4a64039801a 0x2ce00681d70b7e)) (q (w 0x11c42380cb0691 0x16fa059c00d0166 0x34063c3490196 0x216a0d2c1d7054e) (w 0x1a4c0b182750e9e 0x3d4406283f30162 0x2cc098815d01fe 0x253401c81df108e))) (q (q (w 0x2ce00681a503ae 0x2cc287847705d9 0x3401c81a5108e 0x6945bb884681ff) (w 0x24dc251415d801a 0x69442380b3095a 0x35bc07f815d001a 0x2cc287847703be)) (q (w 0x3401c81a5108e 0x77c2528bd6801b 0x2ce0c2845e8073 0xdec1118669056d) (w 0x3429b81870796 0x19a41bd40ff8166 0x133407f84a3001a 0x15b434540ff83ae)))))))) (q (q (q (q (q (q (w 0x2a341f9415d82f2 0x61e7bb8826830b 0x6963fb81dd1021 0x49c7b4815f00b5) (w 0x16e28a800d03ae 0x5e3a481e7002d 0xd12080c1010359 0x31c423415f824e)) (q (w 0x1b520eec0ff036b 0x6d40ee81e102f2 0x1ffc447815c836b 0x7320aec00d0166) (w 0x3fc0ae80490cd2 0x57635481b481ff 0x69602486690349 0x57401c8517072d))) (q (q (w 0x3407f81a509f2 0x77c0c187fe8073 0xedc0d540ff8072 0xc3c1cf40fd81fa) (w 0xa340d5c3c702bb 0xeec057839702fe 0x340eb8235010a 0x25340ef88470072)) (q (w 0x3f40d540af81fe 0x1a07ec1d70072 0x4407f80fd077e 0xe442381df02fe) (w 0x562008c0390526 0x75c008839702f6 0x77c4238039001a 0x54181804c8023)))) (q (q (q (w 0x3e4361805307e6 0x12b43d8817b024e 0x440408087072e 0x211c0ef894d015e) (w 0x4601c800d03ae 0x14540eb89dd0885 0x1d247e386b2802b 0x4428a800d002a)) (q (w 0x5c02d855c802b 0x75c28a80151f26 0x440638011001a 0x2042858100801b) (w 0x6b42608656802b 0x5400bcceb0aae 0xd242df817f0102 0x4401c81d70292))) (q (q (w 0x20400b4015801a 0x3401c81d702fe 0x83c27c80110a2a 0x3e4a006c011002a) (w 0xe4008800d0ec6 0x3601c83c903ae 0xada008c22d0441 0xf241e582230092)) (q (w 0x5e13c80b0802b 0x5d201cc5d50c95 0x7f400a80ab0272 0xf2402440158166) (w 0x1340bb87fe809b 0x1c8421d4015802a 0x131c0b040098012 0xd0c1788450809b))))) (q (q (q (q (w 0x2c72029c2471b82 0xe941eb405b88d2 0x21e0958aa88103 0x71c1c18199032d) (w 0x1e5c25886c5152e 0x18743288307123a 0xd9c00d84931092 0x19c418c40af821a)) (q (w 0x2ce37b8e0e8163 0x31e6bf8f6d1551 0x2ce3aa80b30e95 0x1a6439d860309a5) (w 0x127c49840fd9212 0x4062498abc81ff 0x49e5ba87330939 0x2012095c3751d4d))) (q (q (w 0x85416541598e02 0x1d347184161842e 0x18bc1e08d4482eb 0x474032885882ef) (w 0x5ee29183d680cb 0x5fe68e8e311145 0x307201cc0390c2d 0x9b43af4197933e)) (q (w 0x13ec26141ab8476 0x4740f2807e835b 0x201442c41b5820a 0x24e46b041dd9146) (w 0x19e42f641fd97ca 0xe0c4fd422188e2 0x120c0ed81c30e06 0x2e5434a852e845b)))) (q (q (q (w 0xa36296856311ea 0x4c14185d70c25 0xc0411e824f092a 0x11ac2a18550849f) (w 0xa8e2e480708527 0xa9e14983610d2e 0x2140668e970e4d 0x16ac1f94085840e)) (q (w 0x1a6a066c7231ed6 0x213c2e78045091e 0x1145a78f7e808b 0x213c1568167019a) (w 0x381c57b42ed8cd2 0xc060608b4f1efe 0x1141768855109e 0x66402842ed8cd2))) (q (q (w 0x21ec15680490fee 0x30f2181c875105a 0x9e383802712ea 0x1243fb83031b66) (w 0x21cc238887f10ea 0xc0e336887b10de 0x3f0a013c471004d 0x150426c87550142)) (q (w 0x6640b581691a3a 0x2afc28085828333 0x14040d6430792fe 0x26c3958aab0872) (w 0x1a3c0cc83070a82 0xebc1d582e1182e 0x1fdc01389fb07b2 0xc0c42a83210092)))))) (q (q (q (q (q (w 0x21fc41688750cda 0x21ec437887308e2 0x88204dc84f05da 0x19a404d41998ef2) (w 0x19bc28880f08137 0x1d543cb8ac71c62 0x13641268e2e81e3 0x31a408d81150da6)) (q (w 0x319c72281c505a6 0x1c2434f86c50ba6 0x6dc19c8ed501e2 0x21fc41688750aee) (w 0x5d2078c8810bc6 0xc840328e8303b6 0x3cec44080f110aa 0x26c04481d100fe))) (q (q (w 0x2802078c87310fe 0x133c02f84370e5e 0x6dc76a817585b2 0x6b6238882d10ea) (w 0x158c43980f110f6 0x74477b40f18136 0x46c080856e85db 0x4060b385490c82)) (q (w 0xc0e5ac84b91c61 0x11ac484874b091a 0x2aac35f86bb08de 0x1b1c3b68101038a) (w 0x15dc1b18c6b18d2 0xb3c16984f3014a 0x24242cb831e860f 0xfcc3818625081e)))) (q (q (q (w 0x26243b587850d1e 0xe0c080864107aa 0x199c428857702ce 0x194c10883d48203) (w 0x11bc48487010ca2 0x71455586bf0d76 0xb4c16783070202 0x109c33382eb10a2)) (q (w 0x15dc17680a509e6 0x158c3a385e301e2 0x26c0e8808900fe 0x27ec1c18ad68113) (w 0xd6c0ed87030d7e 0x238c23881748203 0x5d605288d1109a 0x872108c6a70e25))) (q (q (w 0x81c14680191a36 0x2acc0db8cdf0a92 0x24ca176c8450ac6 0x11ac484874b0606) (w 0x2aac35f86bb08de 0x1b1c3b682ed038a 0xd9c1b187e918d2 0x1fc27980a50aee)) (q (w 0x158c559852d0422 0xb3c16988c9108a 0x2e5468d8ab085db 0x22ac0b38cdf0c3e) (w 0x246a181c5631566 0x1c0432983d50746 0x1afc35d846f1212 0xbb418181c51556))))) (q (q (q (q (w 0xbac4228a4f059e 0x84403f84f30af6 0x15dc0db8ab30a5a 0x84605285631156) (w 0x5d4108857b199d 0x224078809b0ac6 0x1c0404081988423 0x5d62b181748103)) (q (w 0x2cf431d8493028d 0xadc03f84f3012e 0x2c9455f41478ac6 0x13cc0a384710846) (w 0x158c15b807f02ea 0xd6c0598bfc828f 0x13cc0a3802d199e 0xadc03f806502ea))) (q (q (w 0x26c2b180890422 0x744670408981e2 0x22f2059c0890136 0x3c404480b30af6) (w 0x2ce0e88cd08113 0x102c64b8a1f0ffd 0x3c62b181e5026e 0x346c14682530df1)) (q (w 0xe040e583f1040e 0x158c55988ab0706 0x3c14544818e828f 0x11a448f800b0c3e) (w 0x30f417c8b951a6a 0x1c1c48c8975049e 0x6dc0a38db30e02 0x14b4455889f1146)))) (w 0x3c403f8cd11566 0x158c43788970166 0xa3c09b0112 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,68623768606604394096035633998932336674),(3,16913195123),(4,2804242887868810346502),(6,1761313),(7,98967590600839),(8,9298275986130812846194),(9,98967590600871),(10,118208171581585),(11,70427492918818678030581896),(13,56219515116004345651650585),(14,14362787926),(15,794787731945728663275046109201),(16,2039994),(18,8782565635006407011434389515264029),(19,6510960528476104438311727892004893),(20,1117019715275235442),(21,123707273224246),(22,138550948839478),(23,14429347855),(24,103371643899066700337438802),(25,9150666050926625734753),(26,124528251687765581783891993),(27,8194341086019048516537196612861966),(28,1139547609486270578),(30,1121520565586559090),(31,1085497817962438868),(33,202325776801900),(34,9150670551227919630451),(36,12483534963),(38,74054676404203765445607560),(39,138550948626460),(40,34155844189827762787467295),(41,886458763679773548575596142614),(43,4132543599405718667321),(44,9187428918740993122419),(45,72846488039968137544138784),(47,130869909538289826031460366),(50,6863008513230136139799),(54,238051851206688),(55,126450682552335),(56,1010265462141132823407404638240),(57,138550948642846),(58,71946777681972486200700469567958466566),(59,9150422813659485626426),(60,1116979579207491614),(61,307042076661072441721976324130),(62,118209714733110),(63,14362820694),(64,68457675951880885720917219554778955808),(65,65289927304984464110731294),(66,72844163912380725442257038),(67,18943588268311194510422012579209822240),(68,74961924220777639058866207),(69,6862796847897752903769),(70,247724369865023502),(75,16107331696),(77,74961924220777641474785311),(84,12214255649),(86,9334903784441547784225),(87,21102927863739760029808751494007440386853330739225),(88,309521583406471140555536924704),(89,1085494516272480334),(91,15101255794),(92,11437526309087280939033),(94,846823530906563873359207784503),(95,15975344271033375260704),(96,139104395567159),(98,118210990121095),(99,4868347805050621116166544071835670),(101,123709487816849),(102,9335169526507584569459),(104,4543774787472882829974632714567816),(106,708186330525489717430808944659),(107,6957173539756478022558477596229657),(110,56831271426894235268499945912483307554),(111,102266796138550),(112,34457485285851971472023562),(113,511841506800300719987525046715560516452374),(114,7896026205551422775430),(115,826974172819597133426425659462),(116,1040449722094084210),(117,11437526317885521584153),(118,299615645461887276137289482254),(119,63474324380762284679749646),(120,15503908978),(121,1035928528602734689),(122,36573216047057574356574222),(123,131951999451151),(125,9298276032862875959410),(126,127243907144467899847467030),(127,136904366006386),(128,4685536234390638788186714308599830),(129,1013396788047192097),(131,10671595659),(144,1771076599854733115406),(146,123155504037921),(147,6936866365004220860874691359342662),(149,75263602079690012673384598),(153,131955825238128),(154,972895731106128019),(155,127008022519922),(160,31435871731116144759070751),(161,64684246680384153739993227),(162,119309226369078),(163,614088083216610476352956792863),(165,9335065914028267380889),(166,569507429509121542460664840206),(167,1080982120619196528),(168,4169428079254035685393),(169,3568508561317665567574710873074544053856681994),(170,131953677172766),(171,139103322185943),(172,15201256659941667037216),(173,14430085234),(174,465521978768795551508016021619),(175,1035946122064060530),(176,20267163662),(185,13758849181),(187,1139543209023873138),(189,96723215973965198516518944),(190,1823976541990764550),(191,106394622220108017693286432),(192,9335169526510873321641),(194,968390482211733654),(195,1134993977985957921),(196,623997043438548106786780733462),(201,139102315454652),(203,26296202859673312393682958),(204,68457675951880885720917213507196567584),(205,119311441739929),(206,7969808679346279465096),(207,136349911810081),(208,1139547609419292786),(209,4464359791308229099552),(210,102265185525793),(212,9335169526511208710259),(213,4206303523861793161222),(214,559605116977005017767843463199),(216,15975330746489054158865),(217,247725469376651278),(218,8523233494260357783575),(224,138546786869273),(228,16624574865262352122691598),(230,1008908581581832225),(231,138550948593688),(232,139104396042354),(233,1035951069262037025),(236,123709555376273),(237,127247965455200005283831830),(238,96723400738696841963094048),(239,123155906789409),(240,123155772538913),(242,127008022642802),(244,123708548259985),(247,1062178850905948235338357096462),(248,1035951070067343393),(249,1013428123927109746),(251,508966138500579360),(254,9335137993613074735218),(263,123709487775768),(265,1751943688038268943),(268,30238918754318),(270,91819019944070),(271,5866771764703640297614),(272,560846487607681651636061299322229667151904),(273,124804368777350),(274,103367622153040725921095702),(275,14905419600110310195234),(276,4868347791147642144683789977378842),(277,9335137992515979124850),(278,2575900786039667799470921727801367065996288022),(281,1012731670813146644380595273760),(283,2454456322406842444385121481343014),(284,15100747921),(285,23757471843),(287,5111781310924000469468921458131058),(292,1008923974476439630),(294,10847144912192706764806),(298,1139545410060787826),(299,126456052383911),(300,123155906150433),(303,8301854571868054609943),(304,9335174016363585175666),(305,10588822941716185341966),(306,131951999451169),(307,1657386792527716369),(308,124836680667673517824933919),(309,76171514199764864320847987),(310,1841990940500246534),(317,37480390175749196260900892),(318,1085497266796888209),(319,136355549880457),(320,16107610289),(324,15089887040847741288482),(325,1342104577746755594),(326,5030631862747464349683287845970034),(328,9150404799260976144438),(329,12987070831176561827872),(330,102266125508746),(334,31133086873891926989946911),(336,1080987066475348001),(337,8276094665860160089348510792810521),(338,34155991682703462462791694),(339,479138343840596640478122039811007288967193),(341,2176931996571732795406),(342,69822329095762210667618330),(343,202317723697232),(344,9150296712869919252510),(345,124259243548786),(346,918831641232777354),(347,1017931725769457778),(348,103972048137830297382748184),(349,270233571908861969),(350,1117024664621293736),(351,9335133469124001595504),(352,14497276018),(354,1139540462661181628),(360,1085495068646383831),(362,10552501464050239266842),(365,3800466176182080233497),(367,16443416730),(373,355816809376776223),(375,123709554942107),(377,2213861508018545573910),(379,1139547610426032242),(380,1040449172807925874),(381,11437499269896189689875),(382,11289920813158069854226),(383,11289920815357093109778),(384,76473450461702601539272759),(386,102816485367922),(388,1654867),(389,134152969150578),(390,837769598330101906),(391,819754100241612915),(392,108208048433061136637419590),(396,36574286124867380379582496),(398,563003285641297949),(400,1116994974383554617),(401,289711822990003856170797113378),(402,123155503128600),(405,16980025523),(406,139104932790386),(407,103366958025213128301256783),(408,827043686792081226203111088138),(409,9335169526510336524440),(410,1085494518353674354),(411,1117015862554853409),(415,132506251944089),(419,9298280541962477576307),(420,86871888822305),(421,12618482758210296528918),(422,960732748074450556284108587042),(423,1080992018707652811),(426,11437373171306787553299),(430,9335169510566478045299),(431,1612415116274950179),(436,2434136757675242939008448914014232),(437,55315034689386229911437448),(438,139104932790350),(439,8892371075658583056529),(440,123708749635737),(441,127006881923186),(444,931042135182645058132087799841),(457,1139534964834394226),(459,8264852994036614610977),(462,131955691233424),(468,139104932561010),(474,309521584144363424252579733536),(481,1342132616232787978),(488,1139547610090487922),(493,1121531011081502901),(494,1441290984817557536),(495,972895730703474823),(496,1139543210835935310),(497,1657439569421631592),(498,12483543095),(499,127003996086386),(501,4169319975817327067153),(502,14228742344),(503,9298276029016866521177),(505,14228750536),(507,3579060206902842753046),(510,9335156013513370288242),(511,136903627317395),(512,1040449725651321031),(516,9335169526511208628397),(517,124259243802738),(518,1035951070201561121),(520,1860030631871299615),(521,7302553929377092452842147573727270),(522,4464630027627306311705),(524,61146921975065661993044060364001869858),(526,968391028141899890),(527,614090803521236674389132181591),(529,29319698144469983294644246),(530,1121514518809747640),(531,16912957541),(534,139104395993248),(535,355814609682423833),(536,1139547061341593715),(537,1085454381278830623),(541,181424519471114),(543,13758849163),(545,1013428677642551441),(547,1932160251974828183),(548,8486322015906839191567),(551,563003285641232413),(554,4169450602749730717728),(556,355817359602343961),(558,9334975841487306236045),(566,1044962122311057585),(572,9150598470542459920441),(573,1139547609016713330),(574,247617025176164644919093821456),(575,626472924366146531271154008233),(578,132506252378321),(579,9335174015815440072885),(586,166033839439910),(587,1522279351851835410),(589,69822329095784206470217759),(590,1747451636638908488),(591,14295916658),(593,14430134386),(595,1139547611097301070),(596,14161174642),(597,963886882650996851),(598,119311441690777),(602,100949475365900790123454481),(603,136351656902713),(605,1139535512979595432),(609,1837523629186318408),(610,9187564045975429071030),(612,123708548292761),(613,10552375366564174291002),(614,15100805274),(621,1769933346462318598),(624,123705662603297),(636,10604478497),(638,309519165997517732022256468002),(639,1117015867252736089),(641,15089702383366206349318),(642,15089589791726120427526),(643,103375628089502813068115986),(644,1445740148687560726),(646,1121522765482598514),(648,14942425704640249831496),(651,118208037216370),(655,50180385232885341968700090921890496518),(658,128108205777049),(661,4169319975818065346591),(662,127008157302898),(664,1823976542863245327),(669,123709622509772),(671,8302007728900538982550),(672,14351814606019314769930),(674,136904298930380),(677,123709622419609),(688,4316799350066922192914),(689,15504007282),(690,15436898419),(691,15838961803),(695,9298276032865023705202),(696,9150670557827942711496),(697,1139547610761756872),(698,123705595469969),(700,8264825939997686505495),(701,508950192561848351),(702,9150422813660022513722),(703,3689614557359917850663),(704,136903762043084),(708,517249968935729370497669986384577688903714),(711,1035907085977788447),(713,139104395927756),(714,931042139757982528365619109949),(716,132506252402848),(717,1008924528057909362),(727,1117024664621465768),(728,5903674260600472608903),(730,17530678889124769464139782),(734,34456525915544701768908806),(735,86871620321313),(741,1135033560404377661),(742,886437612163849164542370693178),(745,130869909677909111195566111),(748,26297162157928485549760538),(750,1139547609486778482),(751,139104396001466),(752,5030592233855168493473991294713886),(754,508936997013020697),(757,96723363439837994205577246),(759,1139547059395297395),(760,9335174030106943537182),(761,871584749544235018415329902624),(762,1135030262003892257),(763,247613398103517339262421909510),(765,98968060395688),(766,1121515066619011186),(767,130568453148416927244681254),(773,134705409843314),(774,1116979579208007713),(775,1121512317907263602),(776,124808731189362),(777,129757875617906),(778,134155586650226),(779,136903761952921),(780,1099002567986659442),(781,139104395108413),(783,112163609067634),(784,9335174025160148033689),(787,247603725516224686323537100806),(788,819742001720664094),(789,139104933027954),(790,136905641074802),(792,139104664330354),(793,1117027411990839411),(794,1103499570611110003),(796,1121523865665241272),(797,8523341620242357043314),(798,63472774930821286742712334),(799,9335169523759611019379),(800,14295449714),(801,76171514199764863649734771),(802,9298276030114096889970),(804,9298276030116244635762),(805,139104932954226),(806,1040450825297166450),(810,4169229890630640156686),(811,123709286916241),(812,4169432588351825379360),(813,4464621029776047734809),(814,132506252411092),(817,1396146123604959254),(821,139104060350578),(829,9335169517710417797235),(836,9335137968874331635766),(838,132507057684680),(839,14315123789751604543522),(840,2312442300355490579888528234397714),(843,15089887040847405711394),(844,3449143),(845,1139547061006008435),(846,98967590625448),(847,3547439),(848,1035951623783383154),(849,15101263905),(853,3547409),(854,118207701319704),(855,3449113),(856,3547417),(858,1044962119358152818),(860,127558852591730),(861,3383583),(862,124259109585010),(866,3547423),(868,14647165183078376472610),(869,14794739135668052885538),(870,1139547609352282265),(871,217711624732730),(872,9150666051479267647654),(873,3186983),(875,3186987),(876,1121528813870317682),(878,270242368740180000),(880,3481903),(882,4169432579003291844622),(883,1085466478256726161),(884,1589839395790716960),(888,136904298438801),(891,3547447),(893,2629947),(894,32987429388305),(900,3547457),(901,14362976371),(902,1139544858627047580),(903,219910647988282),(904,9187577553474769576146),(910,1121498023584948377),(911,3187019),(913,1139547061341495411),(915,132505379938449),(917,24181431311140196295327758),(918,3514703),(920,132506251927705),(921,3187027),(922,2908499),(924,26297162157928485549760526),(925,3449175),(927,3514711),(930,3318105),(931,16175087821),(932,711649014735487006),(935,98967926169768),(937,127004197142558),(939,3252579),(940,3285347),(941,1035908187906162790),(944,3383655),(945,123707608793245),(946,3837386676579871416342),(951,132506251952281),(955,10537295986),(958,34155991682695765881520145),(959,1080944184179867760),(960,15167996043),(963,100954603655337670183878670),(964,1549697656571709014030),(965,4169401058206027284512),(967,1896081971361808440),(968,1116972981198831736),(969,139104395853993),(972,4169319978016350322705),(973,716158662482206859),(974,138549068783646),(975,224308694499386),(976,4685796232327918672635962653196402),(977,299616552525258930575983132742),(978,1121530462801936498),(980,139102651031666),(981,166031557738513),(982,3383631),(983,15100797085),(986,65288746582760457151651976),(992,1121528812863619241),(996,1044962121505898610),(1001,118761685311602),(1002,16980516925),(1009,1139547610761625714),(1010,1139534962686836850),(1021,911196410293036462894704099358),(1023,14429667442),(1026,11807055750379109539872),(1030,1441184320109936669),(1038,1139534963089514610),(1047,837749804301860922),(1049,1445717610041311280),(1055,1008886590141939808),(1059,123155906756641),(1063,16912957555),(1065,1135006073687965820),(1069,14027432106),(1072,1040455772965273766),(1080,8265105217604838694970),(1083,131951998935070),(1101,508963937866678304),(1104,123157785501792),(1107,76170812840636257952587798),(1108,8855446079355061403737),(1109,124257096065138),(1113,96723363809133163582980128),(1116,1008905284121591904),(1119,9150670508343744839794),(1123,1035926881885814886),(1125,1080962878159519856),(1126,102265185525790),(1129,14430060658),(1133,1139547606533513330),(1140,127243907139973097386860582),(1142,76473745650164368942637170),(1143,1639378441399271468),(1146,127558852329586),(1147,2941249),(1149,138554572242993),(1151,3837386676579334406158),(1152,9150621011627119288416),(1153,1117015865104793657),(1154,2941215),(1155,2066251526631850197006),(1156,3449209),(1158,4464634545523873218592),(1164,3383599),(1166,36574286124867380446691360),(1167,131956428898385),(1168,138553901662310),(1169,13872496542763753201752),(1170,34155733468823773904101398),(1171,34155733486838172413583382),(1172,36573843362457421347078166),(1173,127243907148985244444270679),(1174,139102516559986),(1175,36573843430029008950460454),(1178,3481959),(1179,13758840947),(1180,139100368904306),(1182,139102516641906),(1183,118761685434482),(1184,1360143716006101034),(1185,950359589014364275),(1186,175929444204576),(1188,138550679855158),(1190,123155906691105),(1191,124523824041332732282142752),(1193,1396182408629731366),(1197,1771076599854733148174),(1199,75264524642103368145567896),(1200,16980222122),(1201,139104396050640),(1206,139104396001482),(1207,2213825479221526577166),(1208,86871619780641),(1209,6752269527285920596103),(1210,3514721),(1211,2892097),(1212,11843372698606636367901),(1213,3481935),(1214,2951834876849242325006),(1216,12618009843414642122777),(1217,1134987379708313724),(1218,508937546768842766),(1219,3383607),(1220,4464634531777025081376),(1221,11843201539279130247199),(1222,2029358041783033077782),(1223,2810167),(1224,23878351220444054044270614),(1226,9335065930524431892640),(1227,2810143),(1228,26599578080260235488083990),(1229,3383639),(1230,3088727),(1233,151046518514938761147261861910),(1235,2810191),(1237,9150593984536427307062),(1239,3514655),(1243,270242368471695374),(1244,108505704541429080116363312),(1245,34155733468823776722681870),(1246,34155733468823776454246414),(1247,29319845686895725640941582),(1255,4169216392477416931360),(1256,138550948626493),(1257,1035930179346415677),(1259,886440030384621484789832400926),(1260,2066251526631850164238),(1261,1771058585456223633422),(1264,9150670557827942449320),(1266,14430150810),(1267,3481969),(1268,1914091971019407408),(1269,23879015370781403396653070),(1270,72846304000435343800713352),(1271,31133049944360135990435854),(1272,4169450592850904563729),(1273,175925618802705),(1275,10335445067),(1277,1441218405239021600),(1278,136351858475181),(1279,101716705247376),(1280,12322934001327489499150),(1285,2914774735723327381526),(1287,13872496542762679066649),(1288,270242368740130830),(1290,136349642858551),(1293,1612345298024710199),(1298,126458267099283),(1299,139104396001450),(1302,16980541501),(1303,10589570575541299576857),(1304,16980541681),(1305,508966138500431886),(1307,4169211886127802425366),(1308,2213861520664204410902),(1309,16979501165),(1311,16980476085),(1312,16980082797),(1313,16979435581),(1316,132506722107441),(1318,139104932765884),(1319,16107307057),(1321,1035946125889290374),(1323,3449191),(1327,851282596235452572),(1336,132506251952273),(1340,15101141152),(1345,1679514),(1347,12986944727638752886809),(1348,534852967607865303783185719431),(1349,136905573990569),(1350,118211594494102),(1351,819734300642762767),(1352,15089999657227509891106),(1353,1080982122229792827),(1354,26599578134303431016529942),(1357,127007620407462),(1358,1044962122311319761),(1359,16926990841650492131688462),(1360,1441220603993653277),(1361,616566985314505793359047762065),(1362,12323339334091253866566),(1365,29319698112917294823981070),(1369,16980394189),(1372,16926990841650492131721238),(1373,10589570575541366882336),(1374,26599578134303431016497166),(1376,13577312604388730871887),(1377,26599578080272879938953242),(1378,33853797224871843798065186),(1379,12987052816778052313120),(1380,1139543212044034234),(1382,100954161410866409458188302),(1387,10551929453568162258970),(1388,103366957998188231465033759),(1390,1121523315976634537),(1392,1080963972637270070),(1395,16106766385),(1396,871577493332486215196691660830),(1400,1720525),(1406,1121530461929537689),(1408,31133049944370581350899734),(1409,9002984002601855721625),(1410,4464580488581496635424),(1411,100949475365906288218857546),(1413,1121528814205984976),(1414,123709018054801),(1417,1504311682318065678),(1418,1441214006856777753),(1419,123708816728209),(1421,4464621029226359226400),(1422,72846488431799447536992288),(1427,1116994972370288697),(1429,34156139369251542462447686),(1434,1116992773749678110),(1437,12655605911796836663328),(1438,1117024661197946937),(1440,127243907144476693860114454),(1441,1116992773615460380),(1446,1080950781651591198),(1447,16980517045),(1449,837756402579759239),(1450,7416487435122425118868),(1455,123155906297871),(1459,74962256289173873105682464),(1470,4464382312055279190038),(1472,34155991763778153507848224),(1474,1532043),(1475,26297162157928486757777430),(1476,1080990361923018823),(1477,1504313881341321230),(1480,1851531),(1481,1302667),(1482,127008761258150),(1484,118211593429015),(1486,1139543211306008777),(1489,63475173277808086433841299),(1490,8486322015906839584791),(1493,12618036865563303231567),(1501,1044962122311057576),(1504,1121528812594897041),(1508,1040450275608289415),(1509,1044962122311344342),(1513,65288783476248604570755208),(1516,16980074669),(1517,139104932552885),(1518,16980222139),(1520,53199119357155448965939336),(1523,16979959965),(1525,12618117929806504124441),(1526,1139547611097399465),(1527,65288746528717261354746001),(1528,75263602025646816876478609),(1529,247724370334834713),(1530,132506721067057),(1531,100066161770511),(1534,12987016787981637378080),(1539,15101263953),(1540,13097638680886774136866),(1544,124258371453066),(1547,15089945614031377539106),(1550,10551929453568162258958),(1553,9335115453075754942620),(1554,118761685704851),(1557,139104395854000),(1561,1117015867454570701),(1566,12987052816778589241376),(1571,1121523315305160857),(1575,1544765462204956694),(1579,116009685147786),(1582,1441220603456782365),(1584,13208337187767973437495),(1587,1441220608355901472),(1589,1819509228529131554),(1590,819754099772031030),(1595,1967611635298214628990811881299983),(1596,1135033562417520711),(1602,86871082917903),(1606,13245271208861257801798),(1607,8265118744350733107257),(1609,571996609764109550677863374870),(1610,1008921229120831632),(1618,1040455772025569414),(1622,11031603344631304355874),(1625,127008760782983),(1630,1035951071812124711),(1632,139102516641946),(1634,9039449580055130734624),(1637,16980541645),(1639,138554572750960),(1640,16912957518),(1641,10604380175),(1642,138550948528144),(1643,12322888959833724805134),(1644,13577312602188029493265),(1645,12617969311018801094687),(1648,138553499009120),(1649,12987070831177165439005),(1652,202317723697256),(1654,1400971),(1656,26296202859679909463449614),(1658,26296202859679909463449626),(1659,810742502202261534),(1660,1040455773099180166),(1672,65289927304997658451706002),(1675,1008925627905581208),(1677,1286283),(1678,12987016787981905813536),(1679,13577348635934797389872),(1680,1657391190910009447),(1681,1085494518957547689),(1682,8892141388778314014750),(1687,1135033558256771143),(1688,1121528814205984944),(1690,9150666051479267508390),(1692,1139547610761617589),(1693,945858186933665938),(1699,139104932790453),(1700,9298276032309361516649),(1702,129757540204716),(1706,31133049948876931300982798),(1708,1135039062660710570),(1710,1116991675178483832),(1711,6715326496793754263686),(1712,124806650757288),(1716,13872496542763753201720),(1719,13557522589),(1722,136903225057464),(1725,8523413693229625057414),(1726,13208413754460270772262),(1727,1035914781552861214),(1728,127004197232670),(1729,4464580488031405129753),(1733,98967590600782),(1734,126456051646503),(1735,9187564043226314096808),(1738,963870386016215063),(1740,7896044219949998620695),(1741,8486186851288941322263),(1742,1117019163639873575),(1745,1504245711217672223),(1746,12322888959833657655327),(1747,11437373169657520111647),(1751,139103389049005),(1752,138548934721597),(1753,175929444237344),(1757,2914801757321091604502),(1759,30788406132753),(1760,13208332681419566997559),(1763,1035914785915191329),(1764,1121498023584800846),(1765,9150688561780017922200),(1774,132506251927697),(1775,11143175525098584375334),(1779,1040455773099180175),(1789,16174915754),(1791,14362001441),(1792,1657386792259280913),(1795,1139543212379472041),(1797,16980517052),(1802,963870386419859479),(1804,15237406969485557424159),(1806,1121515067961442473),(1808,1121528814205984849),(1816,12987052816778924843040),(1818,3210003715043029680153),(1819,819738704729284624),(1823,132506319282349),(1824,138548666589208),(1826,1288072926284996630),(1830,1121530462130839705),(1831,1139547609419391129),(1833,8855256872091256086551),(1838,355817358729936913),(1839,1116992772810154000),(1841,1139543212379414673),(1845,9335137963375833579550),(1849,15238032978630190686263),(1850,36573585126071830688751648),(1851,138550948642831),(1856,29319661111355401872654367),(1857,4612231005115496464416),(1862,837749804301860979),(1866,684613669787197518),(1877,1085470326144606353),(1881,13872496536165609562167),(1884,1598832846787977250),(1886,136351656296505),(1887,6825804267362915573792),(1889,9187311809207024689182),(1890,837755302798901281),(1891,123155771932705),(1892,5030572426815351926442546225660040),(1897,931005871798895159290219675704),(1898,102265185058831),(1902,111611772813446),(1903,127558852329543),(1908,1135039057291722886),(1909,9298275991627162722397),(1910,74962256293718157952106630),(1915,138555109081147),(1916,138555109621880),(1918,16912375886),(1920,100949475365906288218857486),(1923,138552827338838),(1929,1950091078002802717),(1931,102264782872600),(1933,9150548933144977547322),(1938,138554572169328),(1939,138555109081203),(1943,126456320385126),(1944,131953878524016),(1946,9150666047630171045977),(1947,136351925076083),(1949,9150593984536695742522),(1950,1720459),(1952,9187564043226314383574),(1962,123154966626337),(1966,75264524538501884481355806),(1967,1288072926217846806),(1969,86871082909729),(1971,16926990787607296603275286),(1973,139104395796656),(1974,1080950778497736734),(1975,175929444237368),(1976,4381461043096104420541146531512456),(1978,6309002663585047068686),(1980,1080963976328511545),(1981,1035927979517337616),(1982,1040450275608043655),(1984,10551893424771143295001),(1985,15827815375333176762400),(1986,1035914782559182865),(1987,1080990366620844071),(1988,1080990366620327975),(1995,1080987066341130273),(1996,1117015863494377505),(1998,1121528814205796521),(1999,47755447819081320650424334),(2004,132505111445677),(2006,31132754688364717290020886),(2013,1504246261309030431),(2016,139101845553323),(2019,123709554925713),(2020,123709554942097),(2021,123709554942109),(2023,7747992842361058353166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568015 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13cc0a380af0fb9 0x225c45180f100fe 0x8b2057c09b0112 0xadc0da807f09e6) (w 0x227c05788591d7a 0x21bc45188970166 0x22604d85630112 0x1a6a04dc11d01f9)) (q (w 0x126429a40af8b9e 0x3ea414a40b38cba 0xfc2428dfb0ace 0xb44285853b0a72) (w 0x2f24746403f8166 0x10f4220853b184a 0x126c29c403f807e 0x88c10e8d348167))) (q (q (w 0x14ec6128bc91dba 0xfc059843d0882 0x59c16f403f8112 0x213c15680af1462) (w 0x1f642a58554815f 0x1d042318beb08d2 0x124c16c85d30e5e 0x29415681670a6e)) (q (w 0x21d4416886f10f6 0x1fc0578f370e16 0x2cc21b8089007e 0xfe0db83cd0cd2) (w 0x17bc2208c571535 0x279429c85370a7e 0x3ba057c1570aaa 0x1554320849f08d2)))) (q (q (q (w 0xcd466880a50cba 0x22401f80f103a2 0x35ec7e38b528167 0x10ac15e861f0922) (w 0x2acc2968555153a 0x3532077c0f10ac6 0x2e5469a823f045e 0x3044774843d04a6)) (q (w 0x51e2b188ab01e2 0x22405980ef1722 0x2ce01f8563036e 0x190424f83e70c75) (w 0xadc19a865c82eb 0x2a720c7c1750ac6 0x14b41f985550856 0x1c0a0dac5631566))) (q (q (w 0x8464fd81cb83b6 0x195c1088b0d13a1 0x215419083eb0f72 0x876437887f10f6) (w 0x2744016835b0421 0x40401542119dee 0x6d410e8ef70422 0x1fc0328175031e)) (q (w 0xfc0598563056e 0x6dc0d2403f8112 0x1b9c5f04089807e 0xdbc3da80fb1172) (w 0x2ce2b18cb3008e 0xfcc393840513d9 0xcd43a380b302ea 0x2ce023856303a2))))) (q (q (q (q (w 0x51c1298ab30519 0x1f9476441018ac6 0xa347b88c5704a2 0x18ec2b18ab30a5a) (w 0x11c0598ce10202 0x75c68d8777107e 0x6dc4a681df108e 0x22401f800d03d6)) (q (w 0x6dc53884328167 0x3bc0a3410183ae 0x6d40f38cd481df 0x404077800d02ea) (w 0xfc05984e11a36 0x156a0a3c089036e 0x5d40a3818f8cae 0x40468d81d701de))) (q (q (w 0x6dc01f80b309c2 0x38c4439403f8112 0x5fc471408990fe 0x15ac56040b39c62) (w 0x13ec03840ef8ad2 0x51e1498ac70986 0x5fe05282d900bd 0x1fa08cc119038d)) (q (w 0x125442242118ffe 0x8e43f4421d842a 0x2aea116c2d9149e 0x8fe2658077164e) (w 0x6b2127c03f0351 0x93c43d886f0aca 0x213c4508669007e 0x17b4154807a835b)))) (q (q (q (w 0xd8c1b283cf1a3e 0x171c1f1407b8b1a 0x297c20483c4849f 0x2432129cb4f1c16) (w 0x3cc42c68669164e 0x213c341861d1e5e 0x65435580ba852b 0x33644f880950f06)) (q (w 0x8e43dc847505c6 0xe8434285c7052a 0x213c43780490fee 0x3cbc798858d0cd2) (w 0x19fc1278554812b 0x35a4329861d09d6 0x1c0c382890913ce 0x336205dc58d07aa))) (q (q (w 0x8b43dc81b10f06 0x2ec59383670472 0x94c798858d012a 0x213c43a882d10de) (w 0x3cdc33480491e5e 0x8aa04ac1ad007e 0x165434141818302 0x82c0c741958d0a)) (q (w 0x6b6402807c831f 0xb646d285d30e5d 0x8ae416887510de 0x1ffa09ec13d01e5) (w 0x269c6d1424f82ce 0x14e424984371756 0xfec0b384f30a6e 0x21e4127807f10de)))))) (q (q (q (q (q (w 0x368c0d8872e852b 0x8fc10684370f72 0xa54439842d0a72 0x20b443a8167036e) (w 0x1fc43783fb1102 0x21e404a887f049e 0x31dc4de423f807e 0x8aa14ac4f308e2)) (q (w 0x8fc43d8539086e 0x93c03f887902ce 0x1422115c03f012a 0x59c1eb8a11037e) (w 0x1a143058ac8847f 0x14dc127c5cf1462 0x3692156c1670553 0x10dc14e42d192f6))) (q (q (w 0x1fc29b85390926 0x59c07987ff0116 0x1f3216fccd111be 0xb7c4618ddd1cba) (w 0xab4475880919a2 0xab61c4838302da 0xb7e451857b11c5 0x26ec23881bf0845)) (q (w 0xbb414e88d885db 0x89c16e823e853b 0x5f4582836306ca 0x227444c88350b1a) (w 0x124c21b829d113e 0x6403f85370a72 0x59c07987ff0116 0x23620b8c16f02e2)))) (q (q (q (w 0x434116423f8af6 0x15ec1758b01117a 0x1f72086c437047e 0x1634266865b0412) (w 0x227c44e87f9112e 0x128c29c807f021a 0x59c16f81710a6e 0xab41c4838302da)) (q (w 0x4361158095007e 0x5c651c811d0421 0x5c2108cb430fea 0x5c6475802d06b6) (w 0x1cf4460897b160d 0xfec3e584d70472 0x47445187ed0f32 0x237447188691c6a))) (q (q (w 0x2b8461e423f886e 0x1c243a589fb053b 0x13cc01887411336 0x2df4015885c855b) (w 0x1fc11f82ad00ca 0xaa429c87ff0926 0x43410881710a6e 0x8ac0b683870706)) (q (w 0x25401f81b702ce 0x5b61d08194821b 0x5c6380807b07ad 0x22ec3f382390f89) (w 0x8464d182f2832b 0x8ae2e78b9d0ae1 0x8fe11584691f9d 0x10f42db82c50309))))) (q (q (q (q (w 0x24fc4fd85350742 0xaa6251807d056e 0xab625180a5047d 0x18f443980cb1a75) (w 0x1b044f38e010f72 0x163476a81b7038a 0x128c51282ad10f6 0x21bc43c887f036e)) (q (w 0x170c1668f748197 0x3eec23485cf1856 0x27ac360843712f6 0x1fc1fd80a5038a) (w 0xab643c886f0196 0x173411d87590e1d 0x3b540e286bf14ae 0x32c03f83fb055a))) (q (q (w 0x6dc43f887910de 0x325412785348197 0x3dac615827d090a 0xf5a127c5cf0cd6) (w 0x93a155c2ab0702 0x1aec38082ab059a 0xf82156c095038a 0x93c33582e50e4e)) (q (w 0xab40528cd30b9e 0x25408680cb036e 0x2bc40c242ad807e 0x228c5b3813d083a) (w 0x2dc2bd865516be 0x4ce0db84a30266 0x3cd2162c65511c5 0x124c5f584d1045a)))) (q (q (q (w 0x2e2456684370a6a 0x1fc162857b0556 0x25ec35f873b0266 0x71435d87010d82) (w 0xaac32a889e8557 0x1aec4f381708557 0x1bec1c541718d82 0xbf41d282851b66)) (q (w 0x45429886eb044e 0xd8c1b281710386 0x2d7c019808b1636 0x334c32d87dd0472) (w 0x226441a858d05b2 0x294451889f113a 0xce4099807f0556 0xfc15680cb036e))) (q (q (w 0x27aa065c095021a 0x13a41fa88d3086e 0x230a099c4a3027a 0x4f66688133016e) (w 0x3cc04583091755 0x8e416b87cc82e3 0x230c01a87ef05d6 0x27ac234843702e2)) (q (w 0x4f403f83fb19ae 0x1b0435d873b12f6 0x237c44081c50d7e 0xd60db8e7719a2) (w 0x334401a857b11c9 0xfc065888111d6 0x8fa01ac10d012a 0x27bc03f40cb8946))))))) (q (q (q (q (q (q (w 0xfc46e80950196 0x32e052803510d2 0x89442e802b04a5 0x1cec402806510c6) (w 0x1c040d6807f0d7e 0x4f601f80950d76 0x7120d6c59b0455 0x434065813d014a)) (q (w 0x1ea411540cb806a 0x19403f413d8946 0x1c0435d81c3027a 0x25401f80cb03ba) (w 0xb02065c035021a 0x1fb209ecbfd09d6 0x414085893f0336 0x4f43aa86c50386))) (q (q (w 0x2dc25188e31182 0x21cc09e887a83bb 0x1d2c15481050422 0x1f41ad80b70e02) (w 0x16dc33583f2844f 0x4145468535087a 0x77411386bb0386 0x776251807d056e)) (q (w 0x2cc1fb847101cd 0x397c25782391182 0x12d42ec8ac3142a 0x238c43483fb0422) (w 0xfc46888dd10fe 0x1b044bd80cb006a 0x4340e186bb0e96 0x8945fe88d88167)))) (q (q (q (w 0x240c108422789e6 0x5ea11fc87310ba 0x21943eb816d0472 0xc5c60b416d90c6) (w 0xf6443a887b0f3e 0xd6c4fd821119ea 0x89c11f8a2f02da 0x1c043a5835f0166)) (q (w 0x242439d8a5713ce 0x70c35f86c10d76 0xfc0ee807f00ca 0x32c04a8035021a) (w 0x24fc0cd87dc8167 0x21bc10881050216 0x32e251807d06b6 0x21bc75e80650421))) (q (q (w 0x32c03f809510b2 0xd408680b31146 0x56c25640b3812a 0x1fc3f7893f0197) (w 0x844082811d0216 0x2204475886b06b6 0x25408680350166 0x1cf421b82d0806b)) (q (w 0x5c2059c2250a72 0x1cec4bd8467086e 0xf5a086c6bf0d82 0x2b1c33b851118d6) (w 0x1c043a58c670112 0x338443f882d10ea 0x27dc5d540898cda 0x2243d6899b08ce))))) (q (q (q (q (w 0x338479d80b3037e 0x31e4437887910fe 0x19b40b387ff00fe 0x10dc39d834a8113) (w 0x21e47228b010d7e 0x1ffc03f8c7910de 0x22059c66d02ce 0x335c233844500d2)) (q (w 0x1a611c8cd48013 0x46c004872f0362 0x2cc06c81bf1b32 0x1ffc03f8c790112) (w 0x21d40db866d02ce 0x2264378879105a 0x21fc0db8ed50265 0x2cc05b8ce08167))) (q (q (w 0xd4044886f0cda 0x712059c03f012a 0x6dc6708e77021a 0x31e4437887910fe) (w 0xc283410d80fe 0x127438f87330876 0x1cec4f58cd7088a 0x70c360897b0d7e)) (q (w 0x266427b84ef1cee 0x21bc43c8875036e 0x1ee2001c66d18f2 0x1cc410689d10576) (w 0x19d469041338ede 0x1c040998ccf1b66 0x19b436086bb13ce 0x39dc0e2413390f2)))) (q (q (q (w 0x4340018d990266 0x21fc04480b300fe 0x25401a866d007e 0x46c0044003836e) (w 0xd433380028113 0x59c04a87fe8007 0x3a0c1da891c8167 0x21fc4398f3b021b)) (q (w 0x13240e7413380fe 0x124c24f801b07e6 0x1cda00dca830a6e 0x31e412585070a0a) (w 0x1c043a089871b4e 0x1fdc4fd8169004a 0x474099801b13a2 0x19b40b380b300fe))) (q (q (w 0x21fc4168095006a 0xc8442a803f10f2 0x1f4c45f401b8006 0x194476980d309d6) (w 0x90c48485170d22 0x27441d683b10ce2 0xbcc7b38ab90d7e 0x21d401a866d0386)) (q (w 0x215443c887f105a 0xc04a801b0642 0x32c3ec4025807e 0x94082810b127e) (w 0x960018855012a 0x38c769873100ed 0x19c412189090e76 0x3d9c35f89d10762)))))) (q (q (q (q (q (w 0x47456b8cf505e6 0x6c012807f0266 0x21fc43c88550642 0xfc00180350cda) (w 0x1972001c0350cce 0x128c0d6401b8cd6 0x128c54686a0804b 0x1e4c3358726806b)) (q (w 0x1cec28340778b9e 0x140c00487370e52 0xfec0dc81bb02de 0x32f2004c00d1bfe) (w 0x58c05288ff025e 0x14dc54482cd04ea 0x135426b84eb0926 0x2534423804703ae))) (q (q (w 0x37fc0db840d07f6 0x1b147af4095801a 0x248a04ac0950e82 0x1a0c0f7861d0f2a) (w 0x14dc29a81a7086e 0x2ce0068dff0926 0x279c33f85c71a41 0x2eac3d1873d0c3a)) (q (w 0x25cc5f784eb0166 0x75c08281bd00ca 0x346c1cb894d108e 0xfec0db84f90eee) (w 0xde2032c00d1bfe 0x24243bc867f0c3a 0x2cac39487ad0b8e 0x28ec1bc40b388c2)))) (q (q (q (w 0x266c4f3878d0bce 0x14d424984d70e7a 0x25423480b3086e 0x225c1fd800900ca) (w 0x3e64206800d1bfe 0xe5c00c8873107a 0x22f448087771a36 0x24e45f388b900ee)) (q (w 0x694670894d09f2 0xfc00181eb036e 0x6612a8cca8013 0x15641ce83f3132a) (w 0x75c66a855b14f2 0x10dc0594065834a 0x127c2c683fb0a6a 0x994234860d12e2))) (q (q (w 0x75c2ad8239031e 0x25627c800d1bfe 0x19404a8575039d 0x6540d284f90202) (w 0x78c0f581b70012 0xe01f800303ce 0x1de43bd80051255 0x64578400589e6)) (q (w 0x19fc31b87268013 0xfca00cc5cf12c6 0x58402f40658c6e 0xb841ec40b38d3e) (w 0x28408c40cb86ae 0x38e30b87dc8143 0xa080c4eb0659 0x290c51941198042))))) (q (q (q (q (w 0x1c42099c2d91422 0x56e251862b0bba 0xfca00cc59d0031 0x5d40da416d8b46) (w 0x139c24c840082df 0x18b457e417189c6 0x69e74a88a282f7 0x6b62cf8d230d69)) (q (w 0x14b20dbc4ad02e1 0xd3c06741b99866 0x34d429c804704f2 0x6ee67c8de70b0a) (w 0xfca0d6c5630359 0x6f62b181750e8e 0x1a320d5c21b0355 0xc542de41bf8b4e))) (q (q (w 0x91c04f83430682 0x1bdc0e181c700c2 0xccc00d40618d8a 0x136c352401b8b9e) (w 0x3bc07340a7814e 0x13b42388d1d07f6 0x129409a40e789e2 0x4d61fd808681df)) (q (w 0x1fa20e1c30d0c29 0x3bb2075c0eb0b1a 0x346ff41dd8446 0x8362d383f283df) (w 0x1962d180650cbd 0x15340f7832f01b9 0x1eb44cd897517fa 0x1634329878d0f2a)))) (q (q (q (w 0x734013894481bb 0x21ec43780490fee 0x19a41ad887510e6 0x6a60d48f370cda) (w 0xc844a288e90e05 0x91c43f858d0672 0x4f4073801c8423 0x25041c289ce8437)) (q (w 0x246416c82470422 0x17ca108c9450e02 0x84444e8471027a 0x6a44a2870712ea) (w 0x200c7898768844f 0x14dc1fa81791436 0xadc09c84e90abe 0x1dfc43d83391526))) (q (q (w 0x263c05e4139812e 0xad2075c8d901d6 0x33c0bc828108ba 0x11c10081d50192) (w 0x247c05580eb0252 0xfec09a892f08d2 0x1dfc0458139003a 0x236404b884506b6)) (q (w 0x2e4c44f83391f0e 0x6a41ad83e5044e 0x22ec10888bc8157 0x2ae0d4835b0156) (w 0x3dbc064c37f12a5 0xfec38486f710de 0x91c759892f0f2e 0x33e279835b0b1a)))))))) (q (q (q (q (q (q (q (w 0x2e4c3bb85b10eb5 0x75c0e981f102f2 0x2e4c2d8877e81d7 0x25c7cb87c702f2) (w 0x7e419280eb019e 0x7bc0eb83e503f6 0x17da09cc1a90156 0x27464684ef09ee)) (q (w 0x31844978117023e 0xb641fd876511fe 0x22f465e88971202 0x4e441e88b71176) (w 0xce405581ef06b6 0x1e0c10d8bfc8157 0xce405f872f0eaa 0xb6446e88a310fe))) (q (q (w 0x16c43c8413991c6 0x24410f81791726 0x67c0fc8d55064a 0x4e40eb81ef066e) (w 0x238c46e847105b2 0xf9405588c11146 0x16c61e40ab8352 0x1c9c115405b89e6)) (q (w 0x173c33580250946 0x74e05581a90273 0x16c45d8dc1112d 0x1d844ba81d3003a) (w 0x20141ad87010e0e 0x177c2af85cf0672 0x1da46e041d38156 0x4e4166801d017e)))) (q (q (q (w 0x21fc46e88a3049e 0x157c0d4833903a6 0x362a05fc0ab0bbe 0x3b1c7aa817705ce) (w 0xf4c30d865083a7 0x1da43b087090f1a 0x30416681d31b82 0x3ac127835b03de)) (q (w 0x7bc0fc84f3064a 0xf4a075c5df0abe 0xb3438486f70192 0x225c6e0824f0ed2) (w 0x3ac43988bb197a 0x6a41f2833906b6 0x7bc05585df0abe 0x1dc6ae40c9817e))) (q (q (w 0x32419b819f02ee 0x6a405580c1017e 0x333c10889208157 0x2fe055835b109e) (w 0x338466780cf1241 0x3be405580bf03de 0x21c408640bf8156 0x3261ad8339003a)) (q (w 0x1d841a08b991435 0xa22067c247130e 0xf6463381470762 0x33c380874b13f6) (w 0x32415b84a30abe 0xd6c19c882d1102 0x24846688427109e 0x5466a40c98156))))) (q (q (q (q (w 0x1c044fd89f313a2 0xadc251855f019e 0x56427835b0672 0x1c0425c899b024d) (w 0xd6c4fd8e751312 0xdfc52481a281d7 0x11ac237858b01d6 0x34bc09a892f08d2)) (q (w 0x91c00a801d07de 0x2484064866710a2 0xce4427842719a2 0xd6c05f80ab07ca) (w 0x2e8a00ac0ab19c2 0x1e6c4c180bf8952 0x254c1a082f1020a 0x125a064c17906b6))) (q (q (w 0x8ec08b84b30e6a 0x370426a84d10ca2 0x261c49a873f0f1a 0x20ba075c6f30dea) (w 0x414333879b017e 0x254c1a080c905e2 0x16c46688c7901d6 0x13c66a824702f2)) (q (w 0x7e4192884f1242 0x13cc1ad81f503f6 0x7bc0eb80ab07ca 0x3be40558ce1002a) (w 0x2d343be40158156 0x1fc4318818f0f66 0x2ec1d083a70d06 0x1242055c8210b1a)))) (q (q (q (w 0x156c53c80950012 0x75c0d28073085a 0x6040fe8252817f 0x233440a80ab0bbe) (w 0x2cd4408801500e6 0x2fc001881f0672 0x2fe00a8003103e 0x7fc2cc87310665)) (q (w 0x6ac6be40c99f96 0x8c03180db10f6 0x68c1648341070a 0x261c48c82471282) (w 0xd6c1ec87010ec2 0x251438485fe8047 0x49e798810d8b1a 0x13ac59d80bd0039))) (q (q (w 0x293c7e48239016e 0x91c093802305b2 0xaba05ec35b0672 0x13ac23489891476) (w 0x1c144f385590ab6 0x15fc3d54127928a 0x1f9c3e280b91c6a 0x261c0938203040a)) (q (w 0x1c0400e89d31232 0x22744a280b70f5e 0x21e446288d91e5e 0x2fc19c835b017a) (w 0x32412940bd802a 0x2fc00a80bd024f 0x333c16c8022817b 0x2dc00e4023909e)))))) (q (q (q (q (q (w 0x27ec38089870172 0xcfc3d781cf13a2 0x213c49082470046 0x2fc00a8339017a) (w 0x1241b88ec48047 0x186205cc9370cd2 0x1c3429a83270b6e 0x372c25e866b0d06)) (q (w 0x29e4004837107e6 0x75c004c7af0ab2 0x2fc01180b9001a 0x54403440bd802a) (w 0x16346c181cf19a2 0x544908ccf048e 0x1a605e802303de 0xb5c2ad848b0f89))) (q (q (w 0x73c0f6804e828f 0x2f4034833f0f5e 0x8e00a80bf0046 0x1c041c289191281) (w 0xe9c4068e3505c6 0x11e440387ed0f96 0x740eb8203040a 0x3be405b80090f5e)) (q (w 0x5419c88e31e6e 0x2374001882510fe 0x49c77c404f8046 0x540118825009e) (w 0x17f413040158006 0x2fc467b402391b6 0xe4011404f8256 0x16fc58b83488047)))) (q (q (q (w 0x1a635185270a8a 0x198205ec3110f49 0x2fe30b817b041a 0x9f202bc4ed00ad) (w 0x1ef405f817b0ba2 0x148458141278fba 0x17e2095c62d093e 0x5de393827d037e)) (q (w 0x16a00ac0210029 0x21ba0bcc80512ee 0x21fc43a8873004e 0x2bc0ab82ee8347) (w 0x3c6c08880fc815f 0xdc478b80af003a 0x1c0c3fb81a3126e 0x251442780490cca))) (q (q (w 0xce443f832110f6 0x19a400a803f119a 0x2bc02481cc815f 0xfc46680b90cd2) (w 0x112024c0af002a 0x19a442780150602 0x2d3c61140458092 0x12406085cf0192)) (q (w 0x5401f8811008a 0x1542022c669109e 0x137464940498b12 0x4b431d857d0fb2) (w 0xce40f280e9020a 0x1142b1803f0ea6 0x21ba057c87f002a 0x21cc0578f3b0f16))))) (q (q (q (q (w 0x177c19c832110f6 0x2be00a80450ac6 0x4dc0f280e90f41 0xfd465240b98ac6) (w 0x326082812909aa 0x273c1bf83850db9 0x12e413d40e985b2 0x38c440686510896)) (q (w 0x25d4380878d0aa6 0x1852088c6f5130e 0x254c178837f198a 0x232445e8f350222) (w 0x103c5ca823d01d2 0x19b40ba8ab307e6 0x2e400e85630bbe 0x54022803f0ea6))) (q (q (w 0x2be1ad80af0672 0x5d4559823d10c1 0x238c43f833901d2 0x5402285630bbe) (w 0xd5410982c881d3 0x24644c3823d069a 0x3af41f98081172a 0xb6407481751566)) (q (w 0x213446888e31182 0x742bb80af10fe 0x177c01f87530172 0xce400a80450ac6) (w 0xfc3a980b902de 0x2060228339002a 0x13cc667878b19a1 0xd6c6708339003a)))) (q (q (q (w 0x1143a983390172 0x3be40408015007e 0xc3407d40af8102 0x167c2548bbb0462) (w 0x158c0ba81bd0ade 0x1e9c02483d681d3 0x2ba024c7010e96 0x54022808101d2)) (q (w 0xaf42aa40af8672 0x2e5420282510d72 0x4421e864d07e6 0x15bc2548b931822) (w 0x2e4057817501d2 0x158c01f87530102 0x2060228339002a 0x9fc47a82711775))) (q (q (w 0x9bc00940af8ac6 0x2e60b1819d13fa 0x2e40828c4f0191 0x32207dc339047a) (w 0x162c0b18eb3133a 0xc9407d88f50da2 0x75c2b181f909e6 0xd6c19c80af03de)) (q (w 0x329422386f48193 0x48c09483410c76 0x1d4c11e80b9020a 0x2bc04081d7007e) (w 0x5402285630bbe 0xff40e140fb8672 0x8bc0b18d4d0246 0x3ec69a86d10462))))))) (q (q (q (q (q (q (w 0x2040eb803f0ea6 0x1142b185df015e 0x20fa07dc339002a 0x5d41f98777080a) (w 0x50c6498c11087a 0x15e409281e109fe 0xd6c06480fb064a 0x177c0f7803f0ea6)) (q (w 0x20400681b90ac6 0x4460228339002a 0x48c094810703b9 0xc9407d835102c6) (w 0x444460819f03f2 0x75c01f87530372 0x177c0578081001a 0xce400a80450ac6))) (q (q (w 0x5401f87530012 0x20400681d7008a 0x6e40648ce081f7 0x1d4c07d8081001a) (w 0x3be400a8045007e 0x5402280e901f6 0x1332064c0fb0672 0x15bc5c98c110a66)) (q (w 0x75c07d80c902ea 0x1143a985630102 0x5600a8339007e 0x198201fc6171c9d) (w 0x2b72022c61700ca 0x1512032c5a51796 0x2066a38a3f0baa 0x9bc31b8a9b07e5)))) (q (q (q (w 0x151431c8a8b0aaa 0x8400a40c98b4a 0x3a608c8810802b 0x393207dc6430a69) (w 0x171c20c41078c2e 0x48e11e8ede8223 0x61c0f386f10f99 0x3e42554125904e)) (q (w 0x3e629b81af0982 0x4a622a85c70c95 0x4a609483a10751 0x4b640c8821102a) (w 0x9bc022858112bd 0x363c23685db17da 0x50e2ce8585098a 0x203a0abc01501bd))) (q (q (w 0x5401641638232 0x22c09a807e82df 0x58e00a8162833f 0x1192074c66901d1) (w 0x2e02091c2c90246 0x2094019858d0116 0x207c410881508e2 0xcc096879c8067)) (q (w 0x208440c875305b2 0x3a40b181191022 0x55c045c3cb0067 0x68e00a807c8233) (w 0x6a601981190796 0x4d40b781291355 0x20a442c8ae110c6 0x6a403f8119002a))))) (q (q (q (q (w 0x792094c0330796 0x46401981a30276 0xe0424a41358252 0x1c2447a8db3047a) (w 0x253c3aa858b1232 0x26ac4348bfd0cb2 0x5442a885915c2 0xb6409a81290232)) (q (w 0x219208cc0210116 0xcc00a81190796 0xcc045885c8067 0x11e405d4033802a) (w 0x5bc010800910d2 0x218c334816300fa 0x215401587f5074e 0x26019801510ca))) (q (q (w 0x4cc3c1838100d9 0x1e411c8cd30ff6 0x1e742c682d90156 0x207c40888151042) (w 0x3a40198003104a 0x2600483cb0042 0x37c0ba807d0369 0x24019801502de)) (q (w 0x1b646687528067 0x2401983cb0006 0xa943d940098042 0x17b40d280048067) (w 0x7bc40c8f6d05b2 0x163440a880b0012 0x160018825103e 0x2203cc1a50011)))) (q (q (q (w 0x14001881f012a 0x16001807300f2 0x1440a8cd30065 0x35fc40f858d05b2) (w 0xc412800903de 0x240d28752800b 0x2a41e580050006 0x552002c0150012)) (q (w 0x5400480a90006 0x1ca002c021000a 0x1dc0fe4009849e 0x1446680730bbe) (w 0x940cf40338006 0x206423980f3119a 0x544078825000a 0x209c40f88151016))) (q (q (w 0xc40887b30cce 0x233405b801a804b 0x199c41380250e62 0xc0198811000a) (w 0x1ca012c00300da 0xc012800504a6 0x22012c00300da 0x11c1b58d25034a)) (q (w 0x253440c80f3025e 0x203c412800503be 0xc01281d7002a 0x2439881028013) (w 0xd22004c025000a 0x2442385bf1bba 0xc0368025000a 0x2614982a28007)))))) (q (q (q (q (q (w 0x55a001c0210005 0x2a2012c0030796 0xce00180150796 0x1dc1728a3f1ac1) (w 0x1edc12785cf0bbe 0x26ac1fd808708e6 0x20a4002807d00fe 0x9400a885d10b2)) (q (w 0xb2023c015005a 0x11c015800504a6 0xc1e5801510c6 0x940e8816e802b) (w 0xc1e58005002a 0xdf4001c0210066 0x561828002800b 0xa010c3b90005))) (q (q (w 0x6340014025851e 0xce0c58002805b 0xa023c1830005 0xefc001406d873e) (w 0x1de002828a80e7 0xa03cc00505fd 0xf24001407f878e 0x22e1cc8002810f)) (q (w 0xa04ac39b0005 0xe3c00140ab871a 0x37e1c880028177 0xa074c3bd0005) (w 0xe5400140f38776 0x46600285608207 0x1b3a094cb850005 0x14387412f800a)))) (q (q (q (w 0x4d6002879e8267 0xa09dcbdd0005 0x2f6c001415597b2 0x58e1c9800282af) (w 0x377a0b7cd390005 0x20740014175800a 0x62e00285b48307 0xa070c00501c1)) (q (w 0x10fc001418d9d56 0x68e6b78002833f 0xa0d2c4bb0005 0x1434841a99b5e) (w 0x6f671f8002835f 0x35a0dfc6210005 0x1d8c00140d7800a 0x2b605680028387))) (q (q (w 0xf0a0e6c30b0005 0x5cc00141cf800a 0x52e0a5800282e7 0xa03ac00500e9) (w 0x53c00141d3857e 0xe0ae8002829f 0x68a002c00500c1 0x612030c0731f82)) (q (w 0x13cc06e415d8326 0x207c4128f6d166a 0x376410880b102a 0x209446e8ad91145) (w 0x7401889ab09e6 0x39e0738bfc8327 0x21aa0eac35d0a71 0x78601587f518ba))))) (q (q (q (q (w 0x369c03a80a11d79 0x1eca03ac11d0dee 0x144c49f41ed8472 0x1a6a0f8c1051c2a) (w 0x189a0fac5370942 0x27ec47140a18142 0x262c1ea41f990ca 0x7f61ad819683f7)) (q (w 0x22ca0ffcd81104d 0x1aec4f387010bda 0x18cc34142018d82 0x502101c0bb1982) (w 0x237c6a488a506b6 0x1994792886b104e 0x8160038f271e0e 0x125416389410891))) (q (q (w 0x80c102420d85b2 0x1b44a185368407 0x1c046d982118742 0x1ea109c20d1232) (w 0x174c2958a110f06 0x218c434885917ee 0x19b4109882910be 0x91c11b421385b2)) (q (w 0x207c40788250c52 0x84e10182d90426 0x24641d0870103f1 0x25c07b82cb0006) (w 0x7e610182131f0e 0x84e03580670e55 0x1b6c0ca81cf04cd 0x279c462817d004e)))) (q (q (q (w 0x91408980670316 0x241c3828d8d048e 0xd6c4a2898513b2 0xb6404682170cda) (w 0x65610889b6804f 0x84616c80271b3a 0x3a0410dc239112d 0x742f28ebd0fba)) (q (w 0x334c01782c3014a 0xb640fc82030422 0x2b842aa885c8423 0x16343c185ed08d2) (w 0x5144348bf700be 0x85c108885f10c6 0x4320fcc2d903f2 0x203c4128629048e))) (q (q (w 0x3b72086c1f9103e 0x742e284ad07be 0xc0fe87e903a6 0x238c44f80f7085e) (w 0x20844328f87012e 0x80c2b28961021a 0x1cc26681de821b 0x75c29b894300da)) (q (w 0x4361028203021a 0x34e00180d30a3d 0x7e614d8cad02e9 0x80e00e871d08fd) (w 0x2941b685290fb9 0xd4423f801d183a 0x1c04660894507e6 0x1b8c48c83a1135e))))))))) (q (q (q (q (q (q (q (q (w 0x91c4a085e50dba 0x282108c2d91506 0xd4c1d7816902d6 0x20044d78a1112b6) (w 0x18437180a50a56 0x2104462820d113a 0x9434e825b0422 0x18616c810d0506)) (q (w 0x330400184a502b9 0x41408e83a1003a 0xdb2001c9db136e 0x179400180a501c6) (w 0x482001c2d91506 0x29416c852b0676 0x3143c0875a8143 0x744f283ff07e6))) (q (q (w 0x32f2071ca830aca 0x88433083f30a4a 0xe8414d83511982 0x47435d896f13b2) (w 0x185c05080e3183a 0x23405987e70f06 0x363412380a5118a 0x191c0308003042a)) (q (w 0xe16c8a83021a 0x16b4030c1a918d9 0xe8466083f30cc2 0x2a0c2958a1106a2) (w 0x1192050c85905b2 0x139c39283f50662 0x1c04082806704d2 0xb644a289d9120e)))) (q (q (q (w 0x20a400e847f06a2 0x335c603885c80cf 0x28403080671e02 0x21645fb85d30e5e) (w 0x20a442f8863028a 0x2a0c08685650006 0x16429b400385b2 0x330458a83f30fa2)) (q (w 0x33dc48c83a10e02 0xa0c01289410dba 0x91c16c8a83021a 0x166001880f103e) (w 0x2062030c2d90329 0x39c1f987d103d2 0x1c043bc8cc1162a 0x24641d0872d12ea))) (q (q (w 0xb644a086dd0dc6 0x1d8450d40a1848e 0x25144e787010c0a 0x32b40e740e3848e) (w 0x1a7c069415d853e 0xabc22a87830742 0x8e440c8f6d02ba 0xd4c1ab83590fa2)) (q (w 0x746bf80a101c6 0xbc669809d0146 0x91c02c881500c2 0x202c40d881f101e) (w 0xe54182d90006 0x1e243f4811d0405 0x232c44f80f7085e 0x20840868283004a))))) (q (q (q (q (w 0xc5418f8710ca 0x19f430b8a8a80b3 0x74c21785c10fd2 0xc3c02c806d113e) (w 0x4342b28a83012e 0xc7c388651042 0x229408e8fac8007 0x21ac47d882711be)) (q (w 0x1660038f070cca 0x18617a83530679 0x3e2001c00300b1 0x77c423805980e6) (w 0x28600681d700d2 0x284069c1250be9 0xe08680030cca 0x289c2e780bb0c7d))) (q (q (w 0x1b044bd878681f3 0x159407c410d983a 0x3c1c0fe8f2682d3 0x22920b5c169000e) (w 0x15940b580a501f2 0xb344be416b8cca 0x3e7421b8f6b08d2 0x25b42b982830d3a)) (q (w 0x6f451385cf094e 0x16a45fa89da832b 0x3c1c429811d021a 0x19943a38195000e) (w 0x2292086c247037a 0x5ac08680a5094e 0x15943328747048e 0x5a60ca8168821b)))) (q (q (q (w 0x15943a3886b17ee 0x5a20b5c0030cca 0x43446f889d014a 0x43633285650e8e) (w 0x43441385f101f1 0xc0de866502d6 0x1cc4720410d8aca 0x19940e085f5030e)) (q (w 0x5a405080f882d3 0xe2b28003021a 0x33a43f3858b037d 0x43611a8d5881f3) (w 0x185c083834707b5 0x44e08982fa820f 0x2cc046878301f1 0x2364462816f0b8e))) (q (q (w 0x246401382c681f3 0x23741ad89450e02 0x1bc5a788d901f2 0xb6446c406f903e) (w 0x237c010806f1c16 0x4746dd88a480df 0x3e633280071e0e 0x5620b5c247169e)) (q (w 0x289c14189411232 0x8d40b588271cd6 0x2d5427341598cca 0x754010806d0652) (w 0xd6c24387ed095a 0x27941f983d906a2 0x42c08e8701003a 0xb244ed8919020a)))))) (q (q (q (q (q (w 0x5ae12380f91506 0x3a0475e861706d9 0x17943ee8239112e 0x24c00e87bd113e) (w 0x2a0c0b5802f014a 0x10a049c24701f2 0x1f440b781bf0b8e 0x1de44c28b15166a)) (q (w 0x91c16489190e02 0x55c59a40439042 0xbc00e8d7f01c6 0x24c41088270086) (w 0xc332806f02b2 0x41c72040438aca 0x65c0fe835911d6 0x24e0038f070cca))) (q (q (w 0x199404980a51149 0x2292049c747169e 0x43408e82831416 0x3e633280071e0e) (w 0x100c02080c30869 0x1540ce805d0efe 0x1fa408285410a32 0xfcc44f842f1322)) (q (w 0x2cf40fe801d13ca 0x1a3c0ab85af11c6 0xb3c42288c9012e 0x95c18982d905a6) (w 0x2a0c03782470462 0x2945734041949e 0x91c04980f90082 0x1594001866500de)))) (q (q (q (w 0x382c43b40418086 0x10c02088270042 0x3482020c6650006 0x840ab88691482) (w 0x217c059878310ca 0xb64332886b0087 0x21ac5a7886517ee 0x19940208863101e)) (q (w 0x2d3c0b480418006 0x34c102406f8006 0x10603780410cca 0xcac51f85bb00d9) (w 0xc02085390042 0x10602984d68007 0xd0c3038d2f09ad 0x2b5c35f86990e76))) (q (q (w 0x209c435811d048e 0x19940038f0711be 0x1a12029c00302ce 0x1be51385cf0206) (w 0xd4c1d781110b81 0x36cc16c8283004e 0x2364400820d128a 0x1c0436086e113ce)) (q (w 0xb645c440278d76 0x724164860709ae 0x11c10c8027048e 0x4742b2805300de) (w 0x1b0437086bf0e76 0xc0b3801d15ae 0x184089851e8127 0x20d46d982d90196))))) (q (q (q (q (w 0x27c07b8d8d1132 0x1b843808093014a 0x1afc36086bb0d32 0x1bc0b3801d15ae) (w 0x1862b2800300a6 0xdb426f83f51b45 0x12b427240938b02 0x10bc7b387e9020a)) (q (w 0x368c1fa82d9167a 0x10dc299809315ce 0xb2416582830b8a 0x25ec0b08027048e) (w 0xbc0e286c10dc2 0x11c0b38ab300c2 0x1594001805300de 0x12540fc8db2804f))) (q (q (w 0x2062030c2d90196 0x24e780815103da 0xfcc04980c50039 0x1cb452687d11566) (w 0x1b8c59a83590742 0x91c1648985136e 0x20ca049c2d9102a 0xb6424a806102ba)) (q (w 0x25d43bc80e680c3 0x1b8c48c80b38e5a 0x8e440c8f6d00c2 0xd5c1ac83530fa2) (w 0x27400e8d7f01c6 0x2054049802f19a6 0xb403787491042 0x206c40f82470066)))) (q (q (q (w 0xc2b280271016 0x1594037402780a6 0x10dc6d28066805b 0x6a42e2886918da) (w 0x25846d9885900f6 0x1cbc3c182830e02 0x256c02189070d76 0x19b42b281c500be)) (q (w 0x218c0a2885f1052 0xb45fb886505b2 0x59c0298027101e 0x85c10e40038006) (w 0x161c2348b12804f 0xd042c5823d12c6 0xb60b881051682 0x12fc2348b8b0a69))) (q (q (w 0x206432e8a310aaa 0x10c4016881700b6 0x17c42e788150e46 0x1c043d689870e06) (w 0x39ac402870712ea 0x3494703402d8182 0xb46428b4f19ee 0x3042f88b35102a)) (q (w 0x14ec574402d8006 0x3cf4041403389d6 0x162c2c384dd0a6e 0xcc0b881051682) (w 0x251438389750e06 0x13ac2a58ae88067 0x14e7b68c3c8087 0xe7413385c70d35))))))) (q (q (q (q (q (q (w 0x10c11c85550f66 0x28da021c8151042 0x1863e88e15082a 0x205c02988190086) (w 0xb1c14189610066 0x8f448c89e712ea 0x261438087050e0e 0xb6459a8825128a)) (q (w 0x2054001802d1042 0x5540648cf68067 0x1eb409140438102 0x226c380858b1232) (w 0x1f42033c2d9128a 0x1be1a88359008a 0x10c40c8f6d00ce 0x208440a80330276))) (q (q (w 0x182019c003005a 0x25d402988190472 0x2cd441289450e0e 0x2084017881719a6) (w 0x33da029c033005a 0x5540ab87d1188e 0x1bc3c584eb09ea 0x1c2c029804316be)) (q (w 0xc40a802f102e 0xb6019802d1042 0xce391843102e1 0x381c70580211ab9) (w 0x1c0440283dd059a 0x4140e380438d76 0x14e2e780c10066 0x3072030c7d507a9)))) (q (q (q (w 0x304029801d0086 0x33b42e140438b9e 0x10c00140538882 0x398c6c54043805a) (w 0x2946698e0b0042 0x30401680030086 0xfcc05d885a8087 0x27fc31b8e0b1aea)) (q (w 0x34c458580190cfe 0xc06085cf0086 0x10e54181b68033 0x13ac35f861d0f1d) (w 0x40c7be81c50d0e 0x2a0c4b0877f02ce 0x25c0db85d5033e 0x25840db406f8fd2))) (q (q (w 0x11c414186ad00f7 0x42c03780670a56 0x106c5624067820a 0xbd44848b410ca2) (w 0x2a7c35f82d90c02 0x19c0e3821913b2 0x41403d40678aee 0x2344ec82830fda)) (q (w 0x19c47182d90a56 0xa6c0ae841880cf 0x774090896f00ba 0x6dc7be80ef020a) (w 0x17c3c1813b095a 0x285416c884d11a2 0x2cf41ad835706a6 0x10a033c57700ce))))) (q (q (q (q (w 0x3e7c3ee8167020a 0x2b9c75e808d120e 0xc016801900ce 0x193c27b8ac48087) (w 0x180417a88e30ca2 0x47467889d9128a 0x1aec38086bf1212 0x290420c4067983a)) (q (w 0x36cc09083a10536 0x2cf41ad835305b2 0x1aec4f3870100ce 0x47460e82190d82) (w 0xc2bb8043003a 0x86a021c019005a 0x47407e81a709e6 0xbc1ec801d0e06))) (q (q (w 0x334c57388a31d7a 0x640168043014a 0x1dfc2eb80528087 0x1b346238f7d1196) (w 0x5b42c34053812e 0x3444203803b0932 0x5c404b8053027e 0x664356403b8b02)) (q (w 0x4841a8829b008a 0xb644a28db3162a 0x86435d87010076 0xdb40b88105038e) (w 0xb42bb813b0b02 0x10c00186470032 0x311c0aa88ca8077 0x22a201fc617007e)))) (q (q (q (w 0x336c52684eb03b2 0x6cc22c86070742 0x2b9c16c803f0fd2 0xfe385801d149e) (w 0x8842d186390fc1 0x29343ee87e907e6 0xd441d0829b008a 0x2341ec83d70242)) (q (w 0x279c380870b007e 0x1afc36086bb0e76 0x7408e8c1d0432 0x6401685770076) (w 0xee00180430c8e 0x28dc38086071c31 0x185c08e87dd162a 0xdb4385801d09d6))) (q (q (w 0xec05280f7005e 0x6601680190086 0xe843308a4d02d9 0xb64ec896f06a2) (w 0x51409d8171020a 0x554636402f85b2 0x55c0168d95188e 0x51416c802f0276)) (q (w 0x2fb40d28684805b 0xb443285cf0286 0x64407814517ee 0x17403b402d8006) (w 0x3bc34781dd0dae 0x12dc1b1829b1efa 0x27644b7812104ba 0x4ec0b881051b76)))))) (q (q (q (q (q (w 0x403b402f85b2 0x1a3c36986d7049a 0x48412e83630536 0x66dd89d912de) (w 0x171c2aa839d0d35 0x217411c87b704ce 0x740008d95053a 0x17c3aa8783005e)) (q (w 0x5142bb886505b2 0x2164434885f1052 0x33406f8e0a805f 0xca000c001059a) (w 0xce2bb8001020a 0x1a22000c5770001 0x18d4518403b9c0e 0x241c0b3853703ea))) (q (q (w 0x1e4c344403f8b9e 0x132021cc3d08d2 0x19746368a3104ee 0x51401f8351169e) (w 0x74021885d059a 0x17c3aa886902aa 0x4146ca803b059a 0xbc0aa80330002)) (q (w 0x20a4407885917ee 0xb4434800310be 0x113410940018032 0x10643b9815d11de) (w 0xb1c1a9829b0d92 0x229447d89451b66 0x279c370870111aa 0x1aec13186651e4a)))) (q (q (q (w 0x47460e82190d82 0x64003801c8033 0x19a00cc5770c8e 0x3c9c42888b506b6) (w 0x15dc00c8665000e 0x40ff80010006 0x388423140198006 0x62407d84370b6e)) (q (w 0x1b044bd8665114a 0x74135811d183a 0xbd4562402d800e 0x33c44ec8b4109ee) (w 0x1afc793835b0136 0x7408e8c1d0432 0xb42f18577000e 0x7fc00c80010006))) (q (q (w 0x3bf2003c0010006 0x7fc0038001014a 0x122001c0010006 0x68c3fa400789da) (w 0x280468e8547086e 0x252200cc7550e5e 0x603f80010006 0xb3c16982a70465)) (q (w 0x1c043a580038012 0x39144cb8224805b 0x3641fd8088805f 0xee2758fc68067) (w 0x1a4050804703bd 0x199409288c2807f 0x11600081eb007e 0xd22024c04700b1))))) (q (q (q (q (w 0x40eb867b0386 0x1fbc11c87cc809b 0x1fb411c87ca80a7 0x77c024884680b3) (w 0x400681d7009a 0x199402985f48093 0x79c02280490002 0x122022c00103c6)) (q (w 0x1b2000c001007e 0x209a012c02501e6 0x602286650002 0x1c1c65e8f831b19) (w 0xfe16c8db30dba 0x1166c686630fb9 0x2024c3fb0081 0x4a41114001810e))) (q (q (w 0x431583d1039a 0x293c516896e809b 0x211c096862b19a6 0x184403640538002) (w 0x1a042db85b90a7a 0x10a4068405d8c56 0x694130808f11da 0x17401080e900e6)) (q (w 0x4541861f0096 0x41d4400b8016 0x86000847b0156 0x2c0b381011529) (w 0x14c02680210926 0xf440ad801d1c2a 0x4423812d05ee 0x2c68b85928017)))) (q (q (q (w 0x1fc17b815b065a 0x332c2a2400b8002 0x4315832d0016 0x8600087fe8017) (w 0x158c0f282b3027d 0x357c2518a528097 0x8601080010096 0x33c40f82691139)) (q (w 0x4bc09a87570476 0x9c00084a300fa 0xb644a287011232 0x40a78021026e) (w 0x211c00584b70cda 0x1d45fb81c68043 0xfd426a87410d8a 0x1d4c17c8ca5047a))) (q (q (w 0x9e00e80010ac6 0x3dc4328f87032d 0x107c5b3878b1042 0x228a026c847096e) (w 0x1b143c68e450ca6 0xfd426a87411336 0x94447a83730b16 0x9c0c181a9001e)) (q (w 0x13fc02685630ea6 0x4010801d1c2a 0x86423800b096e 0x12a026c0010271) (w 0x4026804b826e 0x1aec3808060809b 0x40e840539c8a 0x209406b898080bb)))))))) (q (q (q (q (q (w 0x1f4440c880f1afe 0x1c9c58e405f8cda 0x14c3de88a30cd6 0x13fc02e805f1b7e) (w 0x173c026801d1c2a 0x12dc00088470042 0x2dc0da40218016 0x136000856302c6)) (q (w 0x14e7c08d8d0bc9 0x1760108001016d 0x2944c88f8913b1 0x17e15881a70522) (w 0x261c5fb80a50089 0x251416c870113b2 0x21947c381fc808b 0x18602280f711c6))) (q (q (w 0x208440f8b1b1049 0x17e25b805f00c2 0x16fc056893d031d 0x17a030c00109f2) (w 0x7470a80610036 0x4010804d00ba 0x62a005c07f0016 0x229416a80d5063a)) (q (w 0x1abc41a87dd0492 0x27c0528b5f0d76 0x276438087030132 0x6e70a82d9128a) (w 0x30744ec86bb0059 0x232442288e510ca 0x3dc45e889f0fd2 0x6e70a801d0036)))) (q (q (q (w 0xc6c4f381110c25 0x1b0410a82830536 0x39146dd812112de 0xb642bb8001014a) (w 0x1f741ac88588043 0x1740108f7880bb 0x38543a9800b0036 0x17e42380010096)) (q (w 0x191c02f8f410db1 0x17e000804b0ac6 0x1f2200dc8470035 0xa41f4800f0b42) (w 0x3e2b181bd0c92 0x226441a81530fb9 0x29438486c50d62 0x134c55e87410132))) (q (q (w 0x9c00d800f0926 0x211c02f84b709fe 0x385400e87530016 0xfb2007c0010096) (w 0x19435a803d0b46 0x42b180ff0037 0x238c0ed88648053 0x39144ec86bf05b2)) (q (w 0x251201ec001014a 0x227c42c88a30396 0xf60008753007a 0x5cc320852d0885) (w 0x75c27c85bf008e 0x542fd405f8002 0x1f241f985a10d7a 0xf40de8747035a))))) (q (w 0x3c01484b700be 0x42b1804b1c2a 0x32f400c886a801f 0x1c2405289851b36) (w 0x14c42c4015928a 0x1c0435d80150fba 0xac045128a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,58492522495124703488162769837427523609),(2,130870426294833414276374550),(3,37635061093974723831717571074884784616242873122848),(4,1010265462141132823406800273433),(5,16979837080),(6,1761313),(7,127005808115864),(8,9298275986130812846194),(9,98967590600871),(10,41875347376085839435165995610627375135),(11,70427492918818678030581896),(12,8762451596734922765575694093385742),(13,75264155684703897696780402),(14,14362787926),(15,794787731945728663275046109201),(16,571964570093754102245786640406),(17,1139547605459738738),(18,97868145991834),(19,5030609574688010786693827147333654),(21,123707273224246),(22,8356662271941034074262332210675737),(23,299612622925977310126928027670),(24,103371643899066700337438802),(25,6774579849564802025256273381089294),(26,1035951623782973554),(27,8194341086019048516537196612861966),(28,1139547609486270578),(29,123705595404377),(30,614090803557940998151619215382),(31,569520124632297145857112096800),(32,7261949482789720653150695157325846),(33,58491163860908133686955477678887976992),(34,4665404866772362269841737547767830),(35,1286299),(36,886468442723354571917809344534),(38,16980435169),(39,41376602795179631681776243646213005342),(40,34155844189827762787467295),(43,33853797202363193859080249),(44,1117016410699268112),(45,871582634144947686614732570656),(46,100065759313977),(56,1010265462141132823407404638240),(57,16980091037),(60,1378164161628233746),(62,118209714733110),(63,183),(66,72844163912380725442257038),(67,159),(69,1466523),(74,1400987),(83,193128923104871765245213884422),(84,12214255649),(87,9150666051476314464370),(88,309521583406471140555536924704),(89,1062277077235704667420574212128),(91,15101255794),(92,614083548195174838264646516872),(94,886440332763587273046881001542),(95,9187564028380088311922),(99,4868347805050621116166544071835670),(103,124829523920974710569369655),(110,5030631862444421201986297518546974),(112,4206235996806088712202),(114,7896026205551422775430),(117,51676192789982108455197390039922704439),(118,299615645461887276137289482254),(119,118761685459091),(120,15503908978),(122,36573216047057574356574222),(123,131951999451151),(127,136904366006386),(140,526949196901974034),(147,616566984133945673644469583888),(149,1121513415740956786),(153,26844561522),(158,106393404739511548918751264),(160,31435871731116144759070751),(163,8892366595148095471665),(165,1139534411521564825),(166,569507429509121542460664840206),(167,131955824672880),(168,4169428079254035685393),(170,2072749),(174,32946918167524209728962570),(175,1035946122064060530),(176,20267163662),(185,1679517),(186,1360250917920014374),(187,1121528812594921617),(188,5132046388153896076777111341686816),(189,1121513417552896114),(190,1823976541990764550),(191,130870389387847662248919071),(192,9335169526510873026674),(193,139103388999794),(194,968390482211733654),(198,132502762266769),(201,6937198172229856566662895749570642),(203,26296202859673312393682958),(205,119311441739929),(208,1139547609419292786),(210,139103456174248),(212,16980394157),(213,513464784553852934),(214,1085494517279670386),(215,282280554021248159845097685010),(216,15975330746489054158865),(220,9150625515233726873714),(221,337599989511240738280889437168482808701073),(238,9150666051473898553478),(240,96723363741593458931269664),(247,704545),(248,75263934125585839225192471),(249,1013428123927109746),(251,508966138500579360),(253,26296350438138847948963871),(254,36573216024530230370885646),(256,710653753731583773532532113440),(263,123709487775768),(268,30238918754318),(276,4868347791147642144683789977378842),(278,131956495228952),(284,15100747921),(285,23757471843),(300,123155906150433),(303,8301854571868054609943),(304,9335174016363585175666),(305,10588822941716185341966),(306,131951999451169),(310,1841990940500246534),(318,1085497266796888209),(326,5030631862747464349683287845970034),(330,2454451365810391832186183173267483),(336,1080987066475348001),(348,103972048137830297382748184),(349,270233571908861969),(352,14497276018),(365,3800466176182080233497),(396,36574286124867380379582496),(398,563003285641297949),(401,289711822990003856170797113378),(436,2434136757675242939008448914014232),(488,1139547610090487922),(505,14228750536),(507,3579060206902842753046),(517,124259243802738),(518,1035951070201561121),(520,1860030631871299615),(521,7302553929377092452842147573727270),(530,1121514518809747640),(551,563003285641232413),(574,247617025176164644919093821456),(593,14430134386),(596,14161174642),(603,136351656902713),(636,10604478497),(638,309519165997517732022256468002),(646,1121522765482598514),(648,14942425704640249831496),(677,123709622419609),(689,15504007282),(695,9298276032865023705202),(711,1035907085977788447),(735,86871620321313),(741,1135033560404377661),(745,130869909677909111195566111),(752,5030592233855168493473991294713886),(757,96723363439837994205577246),(762,1135030262003892257),(766,1121515066619011186),(775,1121512317907263602),(779,136903761952921),(780,1099002567986659442),(783,112163609067634),(790,136905641074802),(798,63472774930821286742712334),(800,14295449714),(802,9298276030114096889970),(811,123709286916241),(821,139104060350578),(843,15089887040847405711394),(844,3449143),(847,3547439),(860,127558852591730),(861,3383583),(862,124259109585010),(866,3547423),(869,14794739135668052885538),(880,3481903),(882,4169432579003291844622),(884,1589839395790716960),(888,136904298438801),(894,32987429388305),(915,132505379938449),(920,132506251927705),(924,26297162157928485549760526),(925,3449175),(927,3514711),(930,3318105),(931,16175087821),(935,98967926169768),(937,127004197142558),(944,3383655),(946,3837386676579871416342),(964,1549697656571709014030),(982,3383631),(992,1121528812863619241),(1001,118761685311602),(1009,1139547610761625714),(1023,14429667442),(1059,123155906756641),(1107,76170812840636257952587798),(1116,1008905284121591904),(1119,9150670508343744839794),(1123,1035926881885814886),(1146,127558852329586),(1147,2941249),(1152,9150621011627119288416),(1153,1117015865104793657),(1154,2941215),(1156,3449209),(1164,3383599),(1167,131956428898385),(1170,34155733468823773904101398),(1171,34155733486838172413583382),(1172,36573843362457421347078166),(1174,139102516559986),(1175,36573843430029008950460454),(1183,118761685434482),(1184,1360143716006101034),(1186,175929444204576),(1190,123155906691105),(1193,1396182408629731366),(1207,2213825479221526577166),(1208,86871619780641),(1210,3514721),(1212,11843372698606636367901),(1213,3481935),(1219,3383607),(1222,2029358041783033077782),(1224,23878351220444054044270614),(1237,9150593984536427307062),(1239,3514655),(1243,270242368471695374),(1244,108505704541429080116363312),(1247,29319845686895725640941582),(1259,886440030384621484789832400926),(1260,2066251526631850164238),(1261,1771058585456223633422),(1264,9150670557827942449320),(1267,3481969),(1268,1914091971019407408),(1287,13872496542762679066649),(1288,270242368740130830),(1293,1612345298024710199),(1319,16107307057),(1323,3449191),(1347,12986944727638752886809),(1351,819734300642762767),(1352,15089999657227509891106),(1360,1441220603993653277),(1361,616566985314505793359047762065),(1362,12323339334091253866566),(1365,29319698112917294823981070),(1369,16980394189),(1379,12987052816778052313120),(1392,1080963972637270070),(1395,16106766385),(1414,123709018054801),(1422,72846488431799447536992288),(1434,1116992773749678110),(1438,1117024661197946937),(1455,123155906297871),(1475,26297162157928486757777430),(1476,1080990361923018823),(1480,1851531),(1482,127008761258150),(1490,8486322015906839584791),(1504,1121528812594897041),(1513,65288783476248604570755208),(1529,247724370334834713),(1531,100066161770511),(1540,13097638680886774136866),(1550,10551929453568162258958),(1579,116009685147786),(1584,13208337187767973437495),(1589,1819509228529131554),(1590,819754099772031030),(1602,86871082917903),(1607,8265118744350733107257),(1630,1035951071812124711),(1641,10604380175),(1649,12987070831177165439005),(1659,810742502202261534),(1680,1657391190910009447),(1682,8892141388778314014750),(1687,1135033558256771143),(1690,9150666051479267508390),(1706,31133049948876931300982798),(1708,1135039062660710570),(1727,1035914781552861214),(1734,126456051646503),(1738,963870386016215063),(1742,1117019163639873575),(1746,12322888959833657655327),(1747,11437373169657520111647),(1752,138548934721597),(1753,175929444237344),(1757,2914801757321091604502),(1759,30788406132753),(1760,13208332681419566997559),(1763,1035914785915191329),(1764,1121498023584800846),(1779,1040455773099180175),(1789,16174915754),(1797,16980517052),(1802,963870386419859479),(1806,1121515067961442473),(1816,12987052816778924843040),(1819,819738704729284624),(1826,1288072926284996630),(1833,8855256872091256086551),(1849,15238032978630190686263),(1856,29319661111355401872654367),(1857,4612231005115496464416),(1881,13872496536165609562167),(1884,1598832846787977250),(1886,136351656296505),(1887,6825804267362915573792),(1889,9187311809207024689182),(1909,9298275991627162722397),(1950,1720459),(1966,75264524538501884481355806),(1967,1288072926217846806),(1969,86871082909729),(1974,1080950778497736734),(1981,1035927979517337616),(1986,1035914782559182865),(1987,1080990366620844071),(1996,1117015863494377505),(2013,1504246261309030431),(2023,7747992842361058353166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568015 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x5440a813d1031 0x2c4a2870712ea 0x40a78847001e 0x32f43a5813c802b) (w 0x47228dbb0d76 0x24fc31e8c8e8053 0x401481050946 0x40a780a505b2)) (q (w 0xd64407402980ba 0x54014804b8fa2 0x237a00ac847001e 0x91c3f388c50006) (w 0x2944ec8991197a 0x391435d874b0e02 0x1f5c001886a8053 0x584014885f10ba))) (q (q (w 0x1aec37087010e96 0x2944ec8e450d82 0x11c18e87ce8007 0x1fbc49f87ff09d6) (w 0x414000810b0fc2 0xa6001800100fa 0xb3416b81770f6d 0x1dc4507841280a7)) (q (w 0xf5454886710ebe 0xb4c3b487970e02 0xd045f98005130e 0x363444e88a50216) (w 0x20d444b87dd10b2 0x178c00080291132 0xd044c3802c8053 0x157c205405f931a)))) (q (q (q (w 0xcf425182f1019e 0x202c000802d130e 0xb612388271036 0xb24004809d04d9) (w 0x1c04383891912ea 0x424087802d07b2 0x207c413824700be 0x1f4440a8819101e)) (q (w 0x26014880b1036 0x10941418dfb07e5 0x1f9c12384a30f12 0x1f41a8800106b2) (w 0xa605284b70002 0x1ffc0c280951bf5 0xa4082802d8946 0x174286804b0002))) (q (q (w 0x400a8009096e 0x26005800f108e 0x7ec3aa8677150d 0x363444e88a5000a) (w 0xc44b87dd10b2 0x91c02f40038002 0x2064407881f104e 0x202c40d87d1102a)) (q (w 0x1243f340038006 0x295c39d869906b2 0x1f5c16d8862802b 0x391435f801510ba) (w 0x3854001805d0096 0x2c4238009003a 0x2a843fa4003801e 0x51a004c86b0056))))) (q (q (q (q (w 0x91c7bd85cb0416 0xf5400489911f0e 0x36fc4ec86bb0e02 0x260528e45008a) (w 0x2412f807d1b29 0x2c346d840098002 0x1ef4380848b07aa 0xd046df8ae7130e)) (q (w 0x21646c6825f17e6 0xc00580090fba 0x2c343f84009801e 0x1ecc380848b1542) (w 0xb6416b89871042 0xa6413898d0682 0xa408280351c29 0x1f44407881f048e))) (q (q (w 0xc00580010012 0x83c3ef4009801e 0x155200ac359002a 0x38dc029848b0a3a) (w 0x78416c82d710ca 0x1afc35d8701002a 0x40f884b71c8a 0x2402e800b096e)) (q (w 0x240258003001e 0x1cfc01d84d48013 0x91c1fd83410dea 0x385437884b71b8e) (w 0x13e405485bf12e2 0xc004800d03de 0x6aa001c07f001e 0x21c0014009813a)))) (q (q (q (w 0x20640bc88248007 0x24b2005c5cf101e 0x41f9861f0116 0xc28d82c0801f) (w 0x3fc00d80158002 0x6e000856300fe 0x3baa014c00101e1 0x3af4492892709e6)) (q (w 0x1d4c01e8b3d1206 0x22c35e40358002 0x13cc010403b8c82 0x9c59e89031d7a) (w 0x740008753007a 0x2b8414a8aaa804f 0x26ac4328bf710b2 0x9c08e885d10d2))) (q (q (w 0x9cc12886b907ea 0x60c0078b950026 0x158c3a981a91566 0x3e014801d0002) (w 0x26ac43282d9089d 0x4743fa885d10d6 0x43a9800f006a 0xfca009c029003a)) (q (w 0x158c01d8747035a 0x1b9472940278002 0x334c527891f13b6 0x315c2c580b9040e) (w 0x10145ca86b9047a 0x110421e81dd07e6 0x15bc02384a90a72 0x9c057800f0026)))))) (q (q (q (q (q (w 0xa400e81b90076 0x1fc3a985630036 0x1f8a007c0030002 0x68413081a50bae) (w 0xe400180010bfa 0x4e001800107a2 0x20842f588f71435 0xd608e8ba51afe)) (q (w 0x2d7c45e82d913b5 0x363201cc819197a 0x11674089d9014a 0x236460e89051435) (w 0x12e41080f71712 0xb643fc844f1149 0x36c46d9405d924a 0x1aec100870108e2))) (q (q (w 0x13f40fb405f85b2 0x391441a88a51b62 0xd4c330858b00be 0x13b4022835106ae) (w 0x17e02e82d909e2 0x1fc42f58f6d12f1 0x3ae202fc05f104e 0x65c4ed823b06a6)) (q (w 0x21147c388c90096 0xe402f882101ee 0x2746aa405f8002 0x20547b681ab05b2) (w 0x47c01a88191042 0x408e8ba5022e 0x31c02e8228806b 0x185c21e853902ce)))) (q (q (q (w 0xd401c805f09d6 0x4c00a801d0006 0x151c0284035801e 0x2174435886510b2) (w 0x203c414885f0fea 0x1b0201ac013006a 0x146722847113d2 0x19cc33a815d007d)) (q (w 0x1404c87830bd2 0x226441a88a513b6 0x162c0288d8d113a 0xd441ab83530cc2) (w 0x4c00082d9008a 0x2ca01fc00f003a 0x3afa028c7670ec2 0x162c3ae86610a22))) (q (q (w 0x1446e08c610476 0x209c40f881507ee 0x401c803f1036 0x3c0098015003a) (w 0x35540048dc0807f 0x20547b682d900a2 0x2e9408b811f1032 0x3c000803f023a)) (q (w 0x3022004c015003a 0x264411d829906a6 0x307413187891b76 0x3e1c464804b023a) (w 0x208407b8845113e 0x74004803f8002 0x5cc30b800f002a 0x62004c003006a))))) (q (q (q (q (w 0x21945fb885902fe 0x20a442f885d10d6 0x260098009101e 0x151c67180071541) (w 0x231446f88010b96 0x295c380874b0092 0x1afc35d86990e76 0x2941fb8e450432)) (q (w 0x1d3c6fd4007823a 0xd4409380bf05ce 0x36c437e81fb0f7a 0x52400080071b1a) (w 0x5400e811d0006 0x3dec0c688c6800f 0x2440424019848e 0x26440cb8dc90f7a))) (q (q (w 0xd441bb8dbf0032 0x40238173017e 0x5400e811d0006 0x1d1420b82b88033) (w 0x1d0439c84d51f76 0x141fd80370e5e 0x22ec5af88970766 0x22dc41e87fd1186)) (q (w 0x408e8019000e 0x7432380030292 0x11a44df4007802a 0x664db82cd1eba) (w 0x18b43a587610179 0x3d7423487270aa2 0x151c00c8cd31a4a 0x400185fd0766)))) (q (q (q (w 0x183c29b4019902a 0x2fc1bb8cf7004a 0x643f8804702e6 0x209c40c881f048e) (w 0x42fe80071afe 0x7400480130006 0x1e007807f002a 0x10f46fd80950a71)) (q (w 0x2a8200cc0030c2e 0x18b41a880bd11ee 0xd6000800302f6 0x2f0439387c118d9) (w 0xdc00f87b6806f 0xecc01a805307ae 0x400185fd0292 0x11cc7e7401f90be))) (q (q (w 0x940c6860f0f6e 0x5cc05f837718da 0xfec00f87f5008e 0x2164431886b17ee) (w 0x17f4003880f10ba 0x2400a801d0032 0xc000807f0026 0x41604007801e)) (q (w 0xc00084a30336 0xd6c6ce8dba8013 0xe416c80451d7a 0x206200fc01d023a) (w 0x7401f801f01ba 0x1c00780010012 0x2b84076801c8013 0x21644318bf705b2))))))) (q (q (q (q (q (q (w 0x217403e886910ca 0x1c00780010012 0x4c4287802c8013 0x57c79e88bf0fa6) (w 0x7e00180010946 0x3acc02283230ca1 0x23741ad84f301ea 0x2424052821907ee)) (q (w 0xb608e8e450d7e 0x31844c8805709a9 0x11ac016824707f6 0x295c0c984931f9e) (w 0x29472286bf0e76 0x34ba016c01d023a 0x194426a8e0b0ce2 0x13cc1d087410f2e))) (q (q (w 0x227445181fb000a 0x40168ebd1b1a 0x7c00e811d0bc6 0x1600780070012) (w 0x240c65e8991112d 0x7c00e811d000a 0x1600780070012 0x209c74180b10bc1)) (q (w 0x2064412800b09e6 0x7c00e8005166a 0x1600780070012 0x2c743a584690821) (w 0x9f43db400b80b6 0x10a016c2cd05ae 0x4cc3aa86cb052e 0xd941b1802d0ba6)))) (q (q (q (w 0x19b42e7866b0016 0x2e42f88290002 0x3a0c2a786e90631 0x1eb401981c4805b) (w 0xd63aa874b0d8a 0x1a5c63582871421 0x1c4288867704da 0xd8c01a8ac71c62)) (q (w 0x2c435802d06ca 0xbc1fd81150236 0x26ac42c886317ee 0x20a442f885d10d2) (w 0x7c00e8005101e 0x1fc0048007001e 0xeb41d88368800b 0x276c4b789d90482))) (q (q (w 0x228a003c0030292 0xd02004cd9d1b76 0x1c0405289871b1a 0x241ad894513b2) (w 0x8242ac400985b2 0xc11c8527114e 0x293c66989da8017 0x3e00280030472)) (q (w 0xd441418dfb017d 0x3c66981970f12 0x408e800b048e 0x1400182390036) (w 0xaec01988588017 0x6c41d980070e5e 0x1edc54787f505ae 0x217c435802b10c6))))) (q (q (q (q (w 0x6c323800b1052 0x1400980030472 0x2782003c015003a 0x42e7818105d2) (w 0x2e02680030472 0x2608e8009007d 0x219442c847501d9 0x2443488630f6e)) (q (w 0x134005822d19a6 0x8e405b801d02aa 0x1400181490002 0x8459e400f800e) (w 0x47401e835b1d7a 0x8bc6ac401f800e 0x284411e82831a6a 0x1fd416c83b3136e))) (q (q (w 0x21ac015886517ee 0xa400e8027003e 0x1c00280010ac6 0x3cf4008401f801e) (w 0x7cc28a84a301de 0x162008c0030002 0x91c0fe89db05ae 0x1cc411c8cd3114e)) (q (w 0xc0a4811d0012 0xaec39780328013 0x8e43db81b10dfa 0x2fdc42c87f50766) (w 0x217c435802b10c6 0x7400180091052 0x14007801f0022 0x1cc43f84007800e)))) (q (q (q (w 0x5444db88210766 0x91c001881519a6 0x2082004c7b305ae 0x740aa81510016) (w 0x8e405b87b30026 0x1d4c40f880f0006 0x72005c8150002 0x54004c2390012)) (q (w 0x1d4c40f880f0006 0x44004400f8002 0xc0058827001e 0x43a9881f000a) (w 0x1603f8007101e 0x1e00180010045 0x23d46f380170519 0x2600085630006))) (q (q (w 0x9bc05c80e502c9 0x60c45c800904a2 0x158c0dc80af0352 0x253400681d70006) (w 0x13e40398e0b000e 0x11f2004c001000a 0x279c69085ed089a 0x5041fc86f309de)) (q (w 0x24043b283411252 0x22dc004840d197a 0x4740f5835b05b2 0x7bc054894d016a) (w 0x382c15080071f32 0x2600284f900e6 0xb244a08063014d 0x47c08b83fb0d3e)))))) (q (q (q (q (q (w 0x3acc494892f0f2e 0xb6427982470b1a 0x1d4c40c881f166a 0x382c15080091016) (w 0x13e403980071f32 0x2a44a680b50002 0x2e2003c00503de 0xec0dd856f18ae)) (q (w 0x158c00180471722 0x75c00080af0372 0x1c4a684f9001a 0x2601380050036) (w 0x1a6439d8a570081 0x2d7c1fd82c90dbe 0x47416c81ef04b2 0x7ac65e80a903de))) (q (q (w 0x2e0028009081a 0x455185fd1171 0xa840c680190006 0x7ac4a684f90016) (w 0x13bc070400b800a 0xb2c26a84d700d6 0x2d7c1fd8da51ebe 0x25ec4d7873f04b2)) (q (w 0x369c37986f50dc2 0x32f40058f991206 0x4740f58009081a 0x2a400084f90322) (w 0x33da004c00503de 0xfcc02a8bd31c3a 0x185c023812b004a 0x2e000800302e6)))) (q (q (q (w 0x124c4bd8aa50a79 0x3e1a18b870de6 0xbc40128ec30015 0x207c1238003001e) (w 0x43a98d7f008e 0x1da434f81748017 0x5f414b8dc10db6 0x41408b804f0356)) (q (w 0x355404e80a30016 0x75c1328f6d05b2 0x207c123880b03de 0x5cc30b80a90ea6) (w 0xc000800509f2 0x2a8c2fe8cf68017 0x185c12c800b031a 0x427c800302e6))) (q (q (w 0x2440c8005129a 0x1914739878c8017 0x6bc08c83130ca2 0x91c00082c9059e) (w 0x157c30c400f85e2 0xc46e0861d0926 0x242439d8a570ca2 0x188c32840118002)) (q (w 0x1bac3b080790f1a 0x40d5817d1b82 0x4c04e800e8027 0x36c08f80110dbe) (w 0x16444a9834105e2 0x9646bf892f01d6 0x206c40580070bea 0x43a9881f048e))))) (q (q (q (w 0x3e642798b350152 0x206400281ef0016 0x35547c240078012 0x32145278469029a) (w 0x6c378855b1ec6 0x1cc405481ef03ae 0x13e4001807f000e 0x35542c74009800a)) (q (w 0x1ae47b18c85149e 0x10ac21084690cae 0x19042a583f30aae 0x7bc0eb804702e6) (w 0x1fc00387310152 0x400284f90006 0x16344dc89d68017 0x2084412824705b2))) (q (w 0x1d4c40f8827166a 0x1cc40a580090016 0x13e403f80a9000e 0x400281d7001a) (w 0x870006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h32 h59 h61 h95 h96 h97 h103 h109 h110 h117
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568015 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3955,(R u1 Z8 1),(R u1 Z8 1)⟩,Z808,Z1780,(R u61 Z2919 61)⟩,⟨⟨Z275,Z4064,Z275,Z275⟩,Z1021,Z2052,(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z509 u66 66),Z1265,Z2240,Z3614⟩,⟨(R u109 Z653 109),(R u61 Z1456 61),Z2623,Z3831⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3977,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),Z2968⟩,⟨⟨Z318,(R Z4111 u103 103),Z318,Z318⟩,(R u18 Z1087 18),(R u109 Z2097 109),Z3352⟩,⟨Z534,(R u18 Z1305 18),Z2265,Z3665⟩,⟨Z698,Z1500,Z2680,Z3870⟩⟩,⟨⟨⟨Z139,Z4005,Z139,Z139⟩,(R u23 Z924 23),(R u117 (R u109 Z1898 109) 117),Z3015⟩,⟨⟨Z383,Z4139,Z383,Z383⟩,(R u23 Z1135 23),(R u98 Z2152 98),Z3464⟩,⟨Z561,(R (R Z1366 u31 31) u59 59),Z2342,Z3724⟩,⟨(R Z745 u31 31),Z1545,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3909⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4043,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z974 18),(R (R Z1979 u47 47) u55 55),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4162,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1200 32),(R Z2218 u111 111),Z3540⟩,⟨Z615,(R u32 Z1406 32),(R Z2513 u53 53),Z3784⟩,⟨Z782,(R u34 (R u1 Z1669 1) 34),Z2805,Z3931⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3960,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z816,(R (R Z1794 u97 97) u103 103),Z2932⟩,⟨⟨Z289,Z4087,Z289,Z289⟩,(R u23 Z1037 23),Z2056,Z3317⟩,⟨Z515,Z1277,Z2249,Z3619⟩,⟨(R u109 Z660 109),(R u61 Z1467 61),(R (R Z2646 u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3983,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z901 82),(R u98 Z1836 98),Z2990⟩,⟨⟨Z328,Z4116,Z328,Z328⟩,(R u18 Z1094 18),(R u109 Z2109 109),Z3397⟩,⟨Z543,(R u82 Z1322 82),Z2269,Z3683⟩,⟨Z705,(R u32 Z1504 32),Z2691,Z3874⟩⟩,⟨⟨⟨Z173,Z4011,Z173,Z173⟩,(R u23 Z936 23),(R u34 Z1911 34),Z3087⟩,⟨⟨Z401,Z4145,Z401,Z401⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),(R Z2166 u110 110),Z3489⟩,⟨Z565,Z1370,(R Z2354 u45 45),Z3756⟩,⟨(R (R Z750 u31 31) u47 47),(R u127 (R u95 Z1595 95) 127),Z2767,Z3915⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4048,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z984 18),Z2011,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R u65 Z441 65),Z4166,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1229 u87 87) u96 96),(R (R Z2222 u111 111) u123 123),Z3559⟩,⟨Z619,Z1418,(R u34 (R u18 Z2557 18) 34),Z3792⟩,⟨Z786,(R u98 Z1736 98),(R (R Z2881 u55 55) u64 64),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3965,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z826 u96 96),(R u34 Z1801 34),Z2958⟩,⟨⟨Z300,Z4099,Z300,Z300⟩,(R u117 Z1059 117),(R Z2060 u103 103),Z3324⟩,⟨Z522,Z1286,Z2254,Z3635⟩,⟨Z671,(R u95 Z1476 95),Z2656,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3989,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z907 82),(R u98 Z1840 98),Z2997⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z4121,(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,(R u82 Z1109 82),(R u34 Z2122 34),Z3439⟩,⟨Z547,(R u82 Z1329 82),Z2275,Z3691⟩,⟨(R Z721 u110 110),(R u32 Z1515 32),Z2696,Z3896⟩⟩,⟨⟨⟨Z177,Z4015,Z177,Z177⟩,Z953,(R u34 Z1922 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z405,Z4149,Z405,Z405⟩,(R u23 Z1186 23),(R (R Z2191 u47 47) u59 59),Z3496⟩,⟨Z590,Z1394,(R (R Z2459 u47 47) u64 64),Z3762⟩,⟨(R u95 Z762 95),(R u32 Z1623 32),(R u117 Z2782 117),Z3919⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4054,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z999 82),Z2019,(R u61 Z3184 61)⟩,⟨(R u65 Z449 65),Z1235,Z2228,Z3575⟩,⟨Z632,Z1429,(R u98 (R u82 Z2583 82) 98),Z3800⟩,⟨(R u32 Z791 32),(R u98 Z1742 98),Z2901,Z3940⟩⟩⟩,⟨⟨⟨⟨Z88,Z3972,Z88,Z88⟩,(R u18 (R u1 Z838 1) 18),(R u34 Z1811 34),(R Z2963 u125 125)⟩,⟨⟨(R u23 Z314 23),(R Z4106 u103 103),(R u23 Z314 23),(R u23 Z314 23)⟩,(R u18 Z1077 18),(R u109 Z2091 109),Z3333⟩,⟨Z529,(R u18 Z1297 18),Z2258,Z3642⟩,⟨Z681,(R u95 Z1485 95),Z2671,Z3865⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3995,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z914 82),Z1856,Z3004⟩,⟨⟨Z374,Z4134,Z374,Z374⟩,(R u82 Z1119 82),(R u34 Z2134 34),Z3452⟩,⟨Z556,Z1341,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3716⟩,⟨Z725,Z1533,(R u117 Z2733 117),Z3902⟩⟩,⟨⟨⟨Z187,(R Z4038 u103 103),Z187,Z187⟩,(R Z966 u87 87),(R u98 Z1943 98),Z3117⟩,⟨⟨(R u1 Z417 1),Z4154,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 (R u23 Z1191 23) 32),Z2198,Z3521⟩,⟨Z607,(R u32 Z1400 32),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3769⟩,⟨Z778,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u117 Z2789 117),Z3924⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4059,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1009 82),Z2028,Z3195⟩,⟨Z486,Z1248,Z2233,Z3582⟩,⟨(R u109 Z648 109),(R Z1441 u96 96),(R (R Z2615 u55 55) u59 59),Z3826⟩,⟨(R u32 Z796 32),Z1754,(R (R Z2910 u119 119) u128 128),(R Z3949 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3957,(R u1 Z12 1),(R u1 Z12 1)⟩,Z810,Z1781,Z2922⟩,⟨⟨Z283,(R Z4079 u103 103),Z283,Z283⟩,Z1023,Z2053,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨(R Z510 u66 66),Z1267,Z2241,Z3616⟩,⟨(R u109 Z654 109),(R u61 Z1457 61),(R (R Z2641 u119 119) u123 123),Z3832⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3978,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),Z2978⟩,⟨⟨(R u23 Z319 23),(R Z4112 u103 103),(R u23 Z319 23),(R u23 Z319 23)⟩,(R u18 Z1088 18),(R u109 Z2102 109),Z3359⟩,⟨Z539,(R u18 Z1306 18),Z2266,Z3668⟩,⟨Z700,(R u32 Z1501 32),Z2681,Z3871⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4006,(R Z164 u2 2),(R Z164 u2 2)⟩,Z926,Z1905,Z3016⟩,⟨⟨Z388,Z4140,Z388,Z388⟩,(R u23 Z1141 23),(R u98 Z2157 98),Z3465⟩,⟨Z562,(R (R Z1367 u31 31) u59 59),Z2343,Z3729⟩,⟨(R (R Z747 u31 31) u47 47),Z1546,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3911⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4044,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z981 18),(R (R Z1982 u47 47) u55 55),(R Z3123 u128 128)⟩,⟨⟨(R u1 Z426 1),Z4163,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1202 32),(R (R Z2219 u111 111) u123 123),Z3542⟩,⟨Z616,(R u32 Z1407 32),(R u117 Z2525 117),Z3787⟩,⟨(R u32 Z783 32),(R u34 Z1723 34),Z2859,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3961,(R u65 Z24 65),(R u65 Z24 65)⟩,Z818,(R (R Z1795 u97 97) u103 103),Z2946⟩,⟨⟨Z293,Z4091,Z293,Z293⟩,(R Z1048 u53 53),Z2057,Z3318⟩,⟨Z518,Z1280,Z2250,Z3620⟩,⟨(R u109 Z663 109),(R Z1468 u31 31),Z2647,Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3984,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z902 82),(R u98 Z1837 98),Z2992⟩,⟨⟨Z331,Z4117,Z331,Z331⟩,(R u82 Z1103 82),(R Z2114 u97 97),Z3399⟩,⟨Z544,(R u82 Z1323 82),Z2270,Z3684⟩,⟨Z718,(R u32 Z1512 32),Z2692,Z3875⟩⟩,⟨⟨⟨Z174,Z4012,Z174,Z174⟩,Z937,(R u34 Z1916 34),Z3091⟩,⟨⟨Z402,Z4146,Z402,Z402⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2170,Z3491⟩,⟨Z572,(R u95 Z1372 95),Z2435,Z3758⟩,⟨Z752,(R u127 (R u95 Z1598 95) 127),Z2768,Z3916⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4049,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z985 18),Z2013,(R u61 (R (R Z3149 u45 45) u53 53) 61)⟩,⟨⟨(R u65 Z443 65),Z4167,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1230 u87 87) u96 96),Z2223,Z3560⟩,⟨Z620,Z1423,(R u34 (R u18 Z2560 18) 34),Z3793⟩,⟨(R u32 Z787 32),(R u98 Z1737 98),(R (R Z2883 u55 55) u64 64),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3967,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z827 u96 96),(R u34 Z1802 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u23 Z308 23),Z4101,(R u23 Z308 23),(R u23 Z308 23)⟩,(R u117 Z1069 117),Z2064,Z3325⟩,⟨Z524,Z1288,Z2255,Z3637⟩,⟨Z677,Z1479,Z2664,Z3862⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3991,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z909 82),(R u98 Z1841 98),Z2998⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4122,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,(R u82 Z1113 82),(R u34 Z2125 34),Z3441⟩,⟨Z548,(R u82 Z1331 82),(R u109 Z2320 109),Z3697⟩,⟨(R Z722 u110 110),(R u32 Z1516 32),Z2697,Z3897⟩⟩,⟨⟨⟨Z184,Z4016,Z184,Z184⟩,Z963,(R u98 Z1932 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z406,Z4150,Z406,Z406⟩,(R u32 (R u23 Z1187 23) 32),(R (R Z2193 u47 47) u59 59),Z3498⟩,⟨Z594,(R u32 Z1395 32),(R (R Z2460 u47 47) u64 64),Z3763⟩,⟨(R u95 Z764 95),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u117 Z2783 117),Z3920⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4056,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1000 82),Z2020,(R u61 Z3185 61)⟩,⟨(R u65 Z450 65),Z1236,Z2229,Z3577⟩,⟨(R Z643 u45 45),Z1430,(R u98 (R u82 Z2586 82) 98),Z3813⟩,⟨Z792,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2906 u119 119) u128 128),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3973,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z1813 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z315,(R Z4107 u103 103),Z315,Z315⟩,(R u18 Z1081 18),Z2093,Z3335⟩,⟨Z530,(R u18 Z1299 18),Z2259,Z3644⟩,⟨Z690,(R u95 Z1487 95),Z2673,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3996,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R Z916 u66 66) 82),(R (R Z1877 u45 45) u53 53),Z3007⟩,⟨⟨Z377,Z4135,Z377,Z377⟩,(R u82 Z1120 82),(R u34 Z2137 34),Z3460⟩,⟨Z557,Z1349,(R (R (R u109 Z2327 109) u110 110) u125 125),Z3719⟩,⟨Z726,Z1534,(R u117 Z2736 117),Z3904⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4039,(R Z190 u66 66),(R Z190 u66 66)⟩,Z970,(R u98 Z1944 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4155,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u23 Z1192 23),Z2200,Z3524⟩,⟨Z612,(R u32 Z1401 32),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3771⟩,⟨Z779,(R u34 (R u1 Z1663 1) 34),Z2793,Z3926⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4061,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1010 82),Z2031,(R Z3203 u64 64)⟩,⟨Z489,Z1251,Z2235,Z3589⟩,⟨Z650,(R Z1442 u96 96),(R (R Z2616 u55 55) u59 59),Z3828⟩,⟨(R u32 Z797 32),Z1763,(R Z2911 u128 128),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3958,(R u1 Z14 1),(R u1 Z14 1)⟩,Z812,Z1782,(R u61 Z2930 61)⟩,⟨⟨Z287,Z4081,Z287,Z287⟩,(R u23 Z1025 23),Z2054,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨Z512,Z1268,Z2242,Z3617⟩,⟨(R u109 Z657 109),(R u61 Z1465 61),(R (R Z2642 u119 119) u123 123),Z3842⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3979,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z890 18),(R u98 Z1828 98),Z2981⟩,⟨⟨(R u23 Z320 23),(R Z4113 u103 103),(R u23 Z320 23),(R u23 Z320 23)⟩,(R u18 Z1089 18),(R u109 Z2103 109),Z3384⟩,⟨Z541,(R u82 Z1316 82),Z2267,Z3670⟩,⟨Z702,(R u32 Z1502 32),Z2682,Z3872⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4009,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u23 Z934 23),(R u34 Z1906 34),Z3017⟩,⟨⟨Z393,Z4141,Z393,Z393⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u98 Z2158 98),Z3467⟩,⟨Z563,(R u95 Z1368 95),Z2344,Z3730⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1547 u96 96),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3912⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4046,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z982 18),(R (R Z1983 u47 47) u55 55),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R u65 Z434 65),Z4164,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1224,(R Z2220 u123 123),Z3543⟩,⟨Z617,(R u32 Z1412 32),(R Z2538 u97 97),Z3789⟩,⟨Z784,(R u34 (R Z1729 u2 2) 34),Z2878,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3962,(R u65 Z25 65),(R u65 Z25 65)⟩,Z821,(R (R Z1798 u97 97) u103 103),Z2947⟩,⟨⟨(R Z296 u66 66),Z4095,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1057,(R Z2058 u103 103),Z3319⟩,⟨Z519,Z1282,Z2252,Z3632⟩,⟨(R u109 Z664 109),(R u95 Z1474 95),Z2652,Z3858⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3985,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z903 82),(R u98 Z1838 98),Z2994⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z4118,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,(R u82 Z1107 82),Z2117,Z3422⟩,⟨Z545,(R u82 Z1325 82),Z2271,Z3686⟩,⟨(R Z719 u110 110),(R u32 Z1513 32),Z2693,Z3881⟩⟩,⟨⟨⟨Z175,Z4013,Z175,Z175⟩,Z941,(R u34 Z1917 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z403,Z4147,Z403,Z403⟩,Z1182,Z2179,Z3493⟩,⟨Z574,(R u95 Z1373 95),(R (R Z2456 u47 47) u64 64),Z3760⟩,⟨(R u95 Z753 95),(R (R u95 (R Z1600 u87 87) 95) u96 96),(R Z2778 u53 53),Z3917⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4051,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z997 82),Z2014,Z3177⟩,⟨(R u65 Z446 65),(R (R Z1232 u87 87) u96 96),Z2224,Z3561⟩,⟨Z621,Z1424,(R u34 (R u18 Z2561 18) 34),Z3794⟩,⟨(R u32 Z789 32),(R u98 Z1739 98),(R (R Z2884 u55 55) u64 64),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3969 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z833 1) 18),(R u34 Z1803 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z309,(R Z4103 u103 103),Z309,Z309⟩,(R Z1070 u87 87),Z2068,Z3327⟩,⟨Z525,(R u18 Z1290 18),Z2256,Z3639⟩,⟨Z679,Z1481,Z2665,Z3863⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3993 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z910 82),Z1850,Z3001⟩,⟨⟨Z353,Z4123,Z353,Z353⟩,(R u82 Z1114 82),(R u34 Z2128 34),Z3445⟩,⟨Z551,(R u82 Z1332 82),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3704⟩,⟨(R Z723 u110 110),Z1525,Z2699,Z3899⟩⟩,⟨⟨⟨Z185,Z4034,Z185,Z185⟩,(R Z964 u87 87),(R u98 Z1937 98),Z3111⟩,⟨⟨(R u1 Z411 1),Z4151,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u23 Z1189 23),(R (R Z2195 u47 47) u59 59),Z3506⟩,⟨Z604,Z1398,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3764⟩,⟨(R Z772 u111 111),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u117 Z2787 117),Z3921⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4057,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1007 82),Z2021,(R u61 Z3186 61)⟩,⟨(R u65 Z452 65),Z1239,Z2230,Z3578⟩,⟨Z645,Z1436,(R u98 (R u82 Z2587 82) 98),Z3816⟩,⟨(R u32 Z793 32),Z1746,(R (R Z2907 u119 119) u128 128),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3974,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1814 34),Z2965⟩,⟨⟨(R u23 Z316 23),(R Z4108 u103 103),(R u23 Z316 23),(R u23 Z316 23)⟩,(R u18 Z1082 18),Z2094,Z3337⟩,⟨Z531,(R u18 Z1302 18),Z2261,Z3651⟩,⟨Z694,Z1490,Z2678,Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3999,(R u65 Z129 65),(R u65 Z129 65)⟩,Z917,(R u117 (R u109 Z1886 109) 117),Z3010⟩,⟨⟨Z378,Z4137,Z378,Z378⟩,(R u82 Z1121 82),(R u98 Z2145 98),Z3462⟩,⟨Z558,(R (R Z1363 u31 31) u59 59),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3721⟩,⟨Z729,Z1535,(R u117 Z2745 117),(R Z3906 u103 103)⟩⟩,⟨⟨⟨Z194,Z4041,Z194,Z194⟩,(R u18 Z972 18),(R u98 Z1950 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4156,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1197 32),Z2211,Z3536⟩,⟨Z613,Z1403,(R (R Z2486 u111 111) u128 128),Z3773⟩,⟨(R u32 Z780 32),(R u34 (R u1 Z1666 1) 34),Z2794,(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4062,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1011 82),Z2033,Z3221⟩,⟨Z497,Z1259,Z2236,Z3602⟩,⟨(R u109 Z651 109),Z1447,(R (R Z2619 u55 55) u59 59),Z3829⟩,⟨Z805,Z1768,Z2912,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3959,(R u1 Z16 1),(R u1 Z16 1)⟩,Z814,Z1792,(R u61 Z2931 61)⟩,⟨⟨Z288,Z4085,Z288,Z288⟩,(R u23 Z1026 23),Z2055,(R (R Z3228 u110 110) u125 125)⟩,⟨Z513,Z1274,Z2247,Z3618⟩,⟨(R u109 Z659 109),(R u61 Z1466 61),(R (R Z2645 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3980,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1829 98),Z2989⟩,⟨⟨Z322,Z4115,Z322,Z322⟩,(R u18 Z1093 18),Z2106,Z3395⟩,⟨Z542,(R u82 Z1319 82),Z2268,Z3680⟩,⟨Z703,(R u32 Z1503 32),Z2690,Z3873⟩⟩,⟨⟨⟨Z172,Z4010,Z172,Z172⟩,(R u23 Z935 23),(R u34 Z1910 34),Z3071⟩,⟨⟨Z400,Z4142,Z400,Z400⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),(R u98 Z2163 98),Z3488⟩,⟨Z564,Z1369,Z2345,Z3745⟩,⟨(R (R Z749 u31 31) u47 47),(R u127 (R u95 Z1592 95) 127),Z2753,Z3914⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4047,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z983 18),(R (R Z1984 u47 47) u55 55),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R u65 Z437 65),Z4165,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1227,(R (R Z2221 u111 111) u123 123),Z3553⟩,⟨Z618,(R u32 Z1413 32),(R u34 (R u18 Z2551 18) 34),Z3791⟩,⟨(R u32 Z785 32),(R u98 Z1735 98),(R (R Z2880 u55 55) u64 64),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3964,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z824 u96 96),Z1799,Z2948⟩,⟨⟨(R Z298 u66 66),Z4097,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u117 Z1058 117),(R Z2059 u103 103),Z3321⟩,⟨Z520,Z1285,Z2253,Z3633⟩,⟨Z665,(R u95 Z1475 95),Z2655,Z3860⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3986,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z906 82),(R u98 Z1839 98),Z2995⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z4120,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,(R u82 Z1108 82),(R u34 Z2119 34),Z3434⟩,⟨Z546,(R u82 Z1328 82),Z2273,Z3688⟩,⟨(R Z720 u110 110),(R u32 Z1514 32),Z2695,Z3895⟩⟩,⟨⟨⟨Z176,Z4014,Z176,Z176⟩,Z952,(R u34 Z1918 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z404,Z4148,Z404,Z404⟩,(R u32 (R u23 Z1184 23) 32),Z2185,Z3495⟩,⟨Z588,(R Z1391 u123 123),(R (R Z2458 u47 47) u64 64),Z3761⟩,⟨(R u95 Z758 95),(R u32 Z1617 32),(R u117 Z2781 117),Z3918⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4053 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z998 82),Z2016,(R u61 Z3183 61)⟩,⟨(R u65 Z447 65),(R (R Z1233 u87 87) u96 96),Z2226,Z3572⟩,⟨Z630,Z1428,(R u98 (R u82 Z2577 82) 98),Z3799⟩,⟨Z790,(R u98 Z1740 98),Z2898,Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3970,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R u1 Z836 1) 18),(R u34 Z1810 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u23 Z310 23),(R Z4105 u103 103),(R u23 Z310 23),(R u23 Z310 23)⟩,Z1076,(R Z2089 u45 45),Z3328⟩,⟨Z528,(R u18 Z1293 18),Z2257,Z3641⟩,⟨Z680,(R u95 Z1484 95),Z2670,Z3864⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3994 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z912 82),Z1852,Z3003⟩,⟨⟨Z362,Z4133,Z362,Z362⟩,(R u82 Z1115 82),(R u34 Z2132 34),Z3449⟩,⟨Z554,(R u82 Z1334 82),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3706⟩,⟨Z724,Z1532,(R u117 Z2732 117),Z3901⟩⟩,⟨⟨⟨Z186,Z4036,Z186,Z186⟩,(R Z965 u87 87),(R u98 Z1938 98),Z3113⟩,⟨⟨(R u1 Z414 1),Z4152,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u32 (R u23 Z1190 23) 32),(R (R Z2196 u47 47) u59 59),Z3517⟩,⟨Z606,(R u32 Z1399 32),(R (R Z2483 u110 110) u111 111),Z3765⟩,⟨Z777,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u117 Z2788 117),Z3923⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4058,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1008 82),Z2025,(R u61 Z3187 61)⟩,⟨Z455,Z1247,Z2231,Z3579⟩,⟨Z646,Z1440,Z2594,Z3823⟩,⟨(R u32 Z794 32),Z1751,(R (R Z2909 u119 119) u128 128),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3975,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1815 34),Z2966⟩,⟨⟨(R u23 Z317 23),(R Z4110 u103 103),(R u23 Z317 23),(R u23 Z317 23)⟩,(R u18 Z1083 18),(R u109 Z2096 109),Z3339⟩,⟨Z532,(R u18 Z1303 18),Z2262,Z3661⟩,⟨Z695,(R Z1498 u125 125),Z2679,Z3869⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4000,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u23 Z922 23),(R u109 Z1887 109),Z3013⟩,⟨⟨Z382,Z4138,Z382,Z382⟩,Z1126,(R u98 Z2151 98),Z3463⟩,⟨Z559,(R (R Z1364 u31 31) u59 59),Z2341,Z3722⟩,⟨Z735,Z1536,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3907⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4042,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z973 18),(R Z1955 u110 110),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4157,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1199 32),(R (R Z2217 u111 111) u123 123),Z3539⟩,⟨Z614,Z1404,Z2488,Z3774⟩,⟨Z781,(R u34 (R u1 Z1668 1) 34),Z2795,Z3929⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4063,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1012 82),Z2051,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨Z498,Z1260,Z2239,Z3613⟩,⟨Z652,(R u61 Z1454 61),(R (R Z2620 u55 55) u59 59),Z3830⟩,⟨Z807,Z1770,(R u61 Z2917 61),Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
