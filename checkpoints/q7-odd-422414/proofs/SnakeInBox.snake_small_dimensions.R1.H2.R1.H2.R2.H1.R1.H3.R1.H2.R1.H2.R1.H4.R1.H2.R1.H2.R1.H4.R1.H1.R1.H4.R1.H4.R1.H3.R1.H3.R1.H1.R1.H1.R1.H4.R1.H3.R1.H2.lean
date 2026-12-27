import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2577934 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 96218677297294) (lf 66526426882073) (lf 3342709)) (node (lf 96217938911371) (lf 67623924949019) (lf 15101272273) (lf 10603749406)) (node (lf 32437673615371) (lf 127007486189767) (lf 15906726093) (lf 13087752250)) (node (lf 1876149) (lf 62128917192783) (lf 576527280542384184) (lf 15704342629))) (node (node (lf 4764917767) (lf 16174686353) (lf 136903761928345) (lf 123154966773776)) (node (lf 7674638247921714299016) (lf 1548475) (lf 2007269) (lf 12483584058)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 110620845065368920025317422) (lf 1597530)) (node (lf 11342766217) (lf 132506252353741) (lf 16443613373) (lf 136355683172466))) (node (node (lf 2885787659) (lf 4094074901) (lf 53332555817037) (lf 13087473688)) (node (lf 17044108140563) (lf 1548473) (lf 1044962122311188646) (lf 16643981347)) (node (lf 10671562897) (lf 1053955576194228418) (lf 549502933931933746) (lf 13825163342)) (node (lf 129204361732267) (lf 963886882651390098) (lf 909375) (lf 129204361732267))) (node (node (lf 1171471) (lf 1515577) (lf 6376087639) (lf 102265050841116)) (node (lf 118208171532435) (lf 1745091) (lf 4501501009324950700106) (lf 136351119769646)) (node (lf 1335331) (lf 4058707078566841499718) (lf 134706483601589) (lf 136353804124246)) (node (lf 15906349229) (lf 9003002018649834406036) (lf 3178821) (lf 15906349229)))) (node (node (node (lf 1597575) (lf 11879702701) (lf 53332287234073) (lf 85771570872336)) (node (lf 113810124955783) (lf 4501284809600976371738) (lf 106994141352965631956762658) (lf 10603937822)) (node (lf 102814874558611) (lf 118211393151111) (lf 15906480301) (lf 123157785346106)) (node (lf 56628540153895) (lf 53331750395921) (lf 16712114361) (lf 16242221170))) (node (node (lf 13355835527) (lf 32439284424723) (lf 51133398278219) (lf 128652524994576)) (node (lf 5570224147) (lf 1548469) (lf 495453140528185382) (lf 14362001443)) (node (lf 279240221072211982) (lf 15638143177) (lf 132507057856689) (lf 1876163)) (node (lf 15637815465) (lf 132506252353681) (lf 16376496316) (lf 15637815465))) (node (node (lf 2885902347) (lf 16443154611) (lf 15101305045) (lf 123155503644696)) (node (lf 30238247673863) (lf 1597507) (lf 66527500754985) (lf 11677491246)) (node (lf 15100797073) (lf 6241787981) (lf 16443662547) (lf 128656685744206)) (node (lf 129204361715851) (lf 7852433491) (lf 8658034785) (lf 129204361715851))) (node (node (lf 43433863553039) (lf 66524279136297) (lf 6376054815) (lf 10469720092)) (node (lf 963853893275631750) (lf 1745101) (lf 130307900334283) (lf 13825065014)) (node (lf 1368227) (lf 114912858300615) (lf 9150688575524852891828) (lf 15704342618)) (node (lf 4058562945784431853606) (lf 423386749323591702) (lf 3162439) (lf 4058562945784431853606)))) (node (node (node (lf 1335443) (lf 11879702673) (lf 119311441764505) (lf 95667175669776)) (node (lf 7600770206283894702214) (lf 103366643826858) (lf 8929260084949279064226) (lf 128653464518686)) (node (lf 837756402579759250) (lf 8486430125394151096454) (lf 7584211023) (lf 131953878499386)) (node (lf 127005338427527) (lf 101553901283135817486237712) (lf 1121530463204868280) (lf 131956831289446))) (node (node (lf 7305658333200028598407) (lf 133603213615283) (lf 50033349713947) (lf 85772107743256)) (node (lf 10403111059) (lf 12684992669) (lf 128108608643239) (lf 1876131)) (node (lf 423372451913842702) (lf 1663051) (lf 132506990739632) (lf 15705071722)) (node (lf 8560118009301034123400) (lf 50033618231379) (lf 1056891) (lf 8560118009301034123400))) (node (node (lf 11476787339) (lf 12685058197) (lf 15101304989) (lf 131951596797976)) (node (lf 47832446984211) (lf 811075) (lf 136905372803273) (lf 11677679662)) (node (lf 15100780697) (lf 15906480331) (lf 16309313715) (lf 14362034262)) (node (lf 8633859947400709554314) (lf 14564368595) (lf 3293443) (lf 8633859947400709554314))) (node (node (lf 43433863536647) (lf 136901614280857) (lf 4722803383716721393744) (lf 128653330300956)) (node (lf 396347555212083220) (lf 1630279) (lf 129758144512170) (lf 827446)) (node (lf 10773348927599370633250) (lf 114363102478534) (lf 1990887) (lf 15369764960)) (node (lf 97318524510375) (lf 14564384919) (lf 3342675) (lf 97318524510375)))) (node (node (node (lf 1006706695) (lf 16174686381) (lf 119311441666201) (lf 13087408144)) (node (lf 11879456911) (lf 1548349) (lf 958565) (lf 11677319203)) (node (lf 414364153013288980) (lf 5436416009) (lf 7449960495) (lf 13826023502)) (node (lf 1035923583015338118) (lf 123709085573321) (lf 8255266907) (lf 133056611369066))) (node (node (lf 900812294115631238) (lf 1089970077883973778) (lf 4501428942933745811482) (lf 95667712540696)) (node (lf 7748434236364146507923) (lf 4228309039) (lf 15504007367) (lf 15704809578)) (node (lf 10671546511) (lf 58829979607051) (lf 1990771) (lf 16241942642)) (node (lf 32438747488267) (lf 63228026183699) (lf 1007727) (lf 32438747488267))) (node (node (lf 13624500363) (lf 279253966913945638) (lf 6510338139) (lf 10469269532)) (node (lf 47832446984199) (lf 1859779) (lf 8855486620552901755048) (lf 126455514972206)) (node (lf 1253521) (lf 15906480269) (lf 13724918087123332661300) (lf 126458199326806)) (node (lf 12684992683) (lf 16443449557) (lf 3178789) (lf 12684992683))) (node (node (lf 113809185431687) (lf 1116994424494424216) (lf 576514084926324816) (lf 10940039198)) (node (lf 32437673631771) (lf 47834057990151) (lf 1941613) (lf 16107044918)) (node (lf 1482921) (lf 113813011087502) (lf 2039929) (lf 133055940280416)) (node (lf 792729753094504590) (lf 53332287348821) (lf 3342691) (lf 792729753094504590))))) (node (node (node (node (lf 1138823) (lf 1450033) (lf 66526963769429) (lf 3187075)) (node (lf 113810124955787) (lf 4501284810151336230954) (lf 123709823844560) (lf 13087522846)) (node (lf 50029859659787) (lf 113812943986823) (lf 15906726061) (lf 113262180548666)) (node (lf 1026919682631073954) (lf 53331750412305) (lf 576527280542253112) (lf 15705350250))) (node (node (lf 13355786375) (lf 8855234388183685070992) (lf 8265118743802991411352) (lf 9664503824)) (node (lf 1204243) (lf 12685107381) (lf 1892455) (lf 1597475)) (node (lf 1302559) (lf 14564335817) (lf 1974385) (lf 15033172035)) (node (lf 15637749927) (lf 132505178579089) (lf 16443482301) (lf 15637749927))) (node (node (lf 1812062219) (lf 12416622771) (lf 53332555816989) (lf 113259898847256)) (node (lf 17044108140551) (lf 1548465) (lf 1908841) (lf 16644333688)) (node (lf 1302681) (lf 927853687049044106) (lf 549502933931802674) (lf 123159127523406)) (node (lf 129205167038635) (lf 1089987672217763986) (lf 778303) (lf 129205167038635))) (node (node (lf 17043571204107) (lf 31339772813337) (lf 6376087631) (lf 13087506460)) (node (lf 118208171532423) (lf 1679561) (lf 4501501009324950700074) (lf 12482723894)) (node (lf 352291) (lf 4058707078566841499662) (lf 16712114389) (lf 15033172058)) (node (lf 15906218125) (lf 1761367) (lf 3195205) (lf 15906218125)))) (node (node (node (lf 1204363) (lf 132503030849709) (lf 66526963769369) (lf 86871082516496)) (node (lf 113811198697607) (lf 103916399648939) (lf 106994141370980030466244642) (lf 123155906297886)) (node (lf 102815008776339) (lf 127007486173319) (lf 8855504637150434525356) (lf 15369453626)) (node (lf 56628540203047) (lf 62128917192777) (lf 16712016089) (lf 16643981413))) (node (node (lf 11208417415) (lf 63225878470707) (lf 67626206978131) (lf 131951059927056)) (node (lf 3422773267) (lf 1548461) (lf 495452590436827174) (lf 14362632278)) (node (lf 423355409148067854) (lf 14564270217) (lf 132507057660081) (lf 15435874371)) (node (lf 12416524425) (lf 8265082710607389065360) (lf 16376365244) (lf 12416524425))) (node (node (lf 5033385995) (lf 12685090997) (lf 123709890928797) (lf 15369175064)) (node (lf 47832447000599) (lf 581699) (lf 136905372803303) (lf 13087653934)) (node (lf 1843359) (lf 5436448781) (lf 16443662515) (lf 131955220676686)) (node (lf 129205167022219) (lf 6241853525) (lf 8657969249) (lf 129205167022219))) (node (node (lf 25840603750411) (lf 66524279136281) (lf 6375989279) (lf 123155772080156)) (node (lf 963857191877664902) (lf 1876173) (lf 130307900334251) (lf 14362001462)) (node (lf 1400995) (lf 114912858300559) (lf 2040051) (lf 16107044954)) (node (lf 4058562945784431853582) (lf 423386749323493398) (lf 3211591) (lf 4058562945784431853582)))) (node (node (node (lf 1597587) (lf 16174686383) (lf 123709622509769) (lf 9664118800)) (node (lf 7600842263877932630150) (lf 103366643826842) (lf 8929278099347788546210) (lf 131951999451166)) (node (lf 837756402579759242) (lf 8486466154191170060422) (lf 7584210991) (lf 133053390143546)) (node (lf 783718705347707014) (lf 123709085573325) (lf 8255332459) (lf 133056342933606))) (node (node (lf 9740205152083657170950) (lf 133603213598867) (lf 67626072694811) (lf 86871619387416)) (node (lf 12013723795) (lf 4228341815) (lf 15638257863) (lf 15435874339)) (node (lf 3468267126078467915790) (lf 50033081294923) (lf 132506990543024) (lf 16107044931)) (node (lf 1400875) (lf 63228026200147) (lf 1056879) (lf 1400875))) (node (node (lf 13624270987) (lf 16443220149) (lf 14832803997) (lf 133051108442136)) (node (lf 30238650327047) (lf 1630403) (lf 136905372803241) (lf 123156980039726)) (node (lf 1286289) (lf 14832771277) (lf 1099011914909499570) (lf 123159664394326)) (node (lf 8633913990596238000266) (lf 14832804051) (lf 3326211) (lf 8633913990596238000266))) (node (node (lf 43433863667727) (lf 12416524441) (lf 436900847076180048) (lf 131951865233436)) (node (lf 396347555212083208) (lf 47834058006599) (lf 129758144315562) (lf 1876022)) (node (lf 1384611) (lf 936862535504150670) (lf 1990871) (lf 126458870415456)) (node (lf 97318524510351) (lf 14430036119) (lf 3318163) (lf 97318524510351)))) (node (node (node (lf 1543626759) (lf 11879653521) (lf 136904298930389) (lf 113259361976336)) (node (lf 14026940559) (lf 12685107381) (lf 1876195) (lf 11678277678)) (node (lf 414364153013288972) (lf 14027399367) (lf 7449927759) (lf 14362001475)) (node (lf 1384489) (lf 132505178595529) (lf 8255266875) (lf 136355146301546))) (node (node (lf 900812294652502150) (lf 1089973376418857106) (lf 4501428942383386017818) (lf 10200989720)) (node (lf 954848893111279762) (lf 4228309023) (lf 15504007335) (lf 16107462768)) (node (lf 87421510402190) (lf 99740291179273090748661770) (lf 67627817787443) (lf 16643981379)) (node (lf 58827831894059) (lf 102157552558725185994768402) (lf 1007711) (lf 58827831894059))) (node (node (lf 918820095555379338) (lf 279253966913945622) (lf 6510338135) (lf 10940022812)) (node (lf 118207768879251) (lf 11953940565911115726914) (lf 9150634525732254580904) (lf 128654538260526)) (node (lf 1843353) (lf 1695823) (lf 16712114419) (lf 128657222615126)) (node (lf 15906218155) (lf 14564368533) (lf 3326245) (lf 15906218155))) (node (node (lf 96217938927759) (lf 1531963) (lf 123709890961617) (lf 95668115193886)) (node (lf 50029859676187) (lf 98531217785703672605851654) (lf 16175177963) (lf 16241279030)) (node (lf 1876137) (lf 1712209) (lf 70926621122617) (lf 136354475212896)) (node (lf 96768768688294) (lf 53332287348809) (lf 3162479) (lf 96768768688294))))) (node (node (node (node (lf 1204359) (lf 26941189365777) (lf 53332287332377) (lf 3219847)) (node (lf 113811198697611) (lf 4501284810151336230938) (lf 1859683) (lf 113260301500446)) (node (lf 50031738740763) (lf 127008023060679) (lf 16175177933) (lf 117660227125306)) (node (lf 1368103) (lf 62127843434513) (lf 576527279736946744) (lf 16108003440))) (node (node (lf 10134610055) (lf 1466419) (lf 9150562459341049888920) (lf 15369109520)) (node (lf 1812111379) (lf 12685107373) (lf 495453140528414790) (lf 1597603)) (node (lf 17044242358287) (lf 15638077641) (lf 62129856913489) (lf 15033983072)) (node (lf 12416589993) (lf 132506252353737) (lf 15906611389) (lf 12416589993))) (node (node (lf 2885804043) (lf 12685058227) (lf 53332555767837) (lf 117657945423896)) (node (lf 30238650343447) (lf 1515697) (lf 66528037642343) (lf 11677384750)) (node (lf 15100797081) (lf 1053954476615417994) (lf 549502383035138098) (lf 15369617486)) (node (lf 102816082649227) (lf 1744981) (lf 576527829895462974) (lf 102816082649227))) (node (node (lf 25840603766799) (lf 66524279136309) (lf 6376087583) (lf 113260167282716)) (node (lf 711652314142883974) (lf 1745097) (lf 4501501009324950503466) (lf 548918)) (node (lf 417827) (lf 4058707078566841466894) (lf 16712114357) (lf 1876058)) (node (lf 8707709976289488486540) (lf 48934106587159) (lf 3293509) (lf 8707709976289488486540)))) (node (node (node (lf 1335435) (lf 11879702697) (lf 123709622509781) (lf 9663963152)) (node (lf 113811198828687) (lf 103916399583387) (lf 133606435250403) (lf 15369224222)) (node (lf 102815008776331) (lf 8486466157489772093634) (lf 7584211051) (lf 126456320278586)) (node (lf 96218610196615) (lf 53331750363153) (lf 16712016057) (lf 16644874360))) (node (node (lf 13355901063) (lf 92487031319405306755432466) (lf 51133398278171) (lf 133050571571216)) (node (lf 10403094675) (lf 1548445) (lf 15638257891) (lf 1335386)) (node (lf 423372451913875478) (lf 15638012041) (lf 132506789224625) (lf 15436636262)) (node (lf 15637881001) (lf 8855446076609772716176) (lf 15839494332) (lf 15637881001))) (node (node (lf 13624254603) (lf 12416622741) (lf 15101305037) (lf 126454038577176)) (node (lf 30238650327059) (lf 614467) (lf 132506789404873) (lf 113261375242286)) (node (lf 10537345169) (lf 14027432139) (lf 134706483716275) (lf 133054732320846)) (node (lf 6862972516324592599178) (lf 5973385237) (lf 3162371) (lf 6862972516324592599178))) (node (node (lf 43433863536651) (lf 12416622745) (lf 1843297) (lf 15369207836)) (node (lf 963857191810515078) (lf 1876181) (lf 130307900137643) (lf 737334)) (node (lf 1466531) (lf 114912858267791) (lf 2040039) (lf 16241279066)) (node (lf 4058562945784431820814) (lf 423386199232135190) (lf 3162443) (lf 4058562945784431820814)))) (node (node (node (lf 873787397950750854) (lf 132503030849681) (lf 136904298930391) (lf 102264245534736)) (node (lf 216182128902242312) (lf 103366643761306) (lf 827491) (lf 133051511095326)) (node (lf 837755303000948874) (lf 1646665) (lf 7449960551) (lf 136351925076026)) (node (lf 1035923583082487970) (lf 132505178595533) (lf 8255332443) (lf 136354877866086))) (node (node (lf 756688309946753158) (lf 837768498751226002) (lf 4501428942933745877066) (lf 10200834072)) (node (lf 12013756563) (lf 4228341807) (lf 15638257831) (lf 15436374118)) (node (lf 10671579287) (lf 58829979639883) (lf 132506722107568) (lf 16107724912)) (node (lf 32438747504683) (lf 63228026216531) (lf 1056863) (lf 32438747504683))) (node (node (lf 11476885643) (lf 9002857885867424759956) (lf 14832738461) (lf 136349643374616)) (node (lf 47830836371463) (lf 1663171) (lf 132506789159081) (lf 11677769774)) (node (lf 15100780689) (lf 15906513101) (lf 2007157) (lf 14362124374)) (node (lf 8633913991695749628042) (lf 16443416787) (lf 3350935) (lf 8633913991695749628042))) (node (node (lf 96216999387275) (lf 16711622825) (lf 576514084926357592) (lf 133051376877596)) (node (lf 7969822186296669536392) (lf 56630151028807) (lf 1062978719843958954) (lf 15435874358)) (node (lf 1482915) (lf 114363102478478) (lf 1892567) (lf 128657893703776)) (node (lf 97318524477583) (lf 972895731106496662) (lf 3162467) (lf 97318524477583)))) (node (node (node (lf 4764852231) (lf 16174686377) (lf 136903762026649) (lf 117657408552976)) (node (lf 11879456905) (lf 12685107373) (lf 1908965) (lf 442403)) (node (lf 14832345243) (lf 14564270279) (lf 7449927727) (lf 14362894422)) (node (lf 11879653543) (lf 132506252353743) (lf 8255135803) (lf 133057014022256))) (node (node (lf 900812294652559497) (lf 7852171315) (lf 1810525) (lf 102264782405656)) (node (lf 954862087519273109) (lf 4228243487) (lf 127008828350631) (lf 16241279011)) (node (lf 10671595673) (lf 129206509478091) (lf 64329148424243) (lf 16644595832)) (node (lf 58827831861259) (lf 133605092909203) (lf 1007679) (lf 58827831861259))) (node (node (lf 918828891648401546) (lf 279253966913847318) (lf 6510338127) (lf 95667980976156)) (node (lf 118208171548823) (lf 1646787) (lf 9150666052578913616040) (lf 131953073193006)) (node (lf 1843345) (lf 44535523139655) (lf 16443662549) (lf 131955757547606)) (node (lf 12685025453) (lf 16443482325) (lf 3309875) (lf 12685025453))) (node (node (lf 113810124972175) (lf 33539064487963) (lf 15101305049) (lf 10603642910)) (node (lf 50031738724379) (lf 98531217821732469624815622) (lf 132507057873101) (lf 16643981366)) (node (lf 1482925) (lf 53331750412365) (lf 66528306077753) (lf 15435874405)) (node (lf 96768768688270) (lf 66526963769431) (lf 3178869) (lf 96768768688270))))) (node (node (node (node (lf 1335431) (lf 62125695688721) (lf 66526963769417) (lf 83572547584016)) (node (lf 96217938911367) (lf 4501284810151336165402) (lf 63229100089443) (lf 117658348077086)) (node (lf 102815008792731) (lf 127008023109831) (lf 16175177901) (lf 12482986042)) (node (lf 30239724216359) (lf 62128917192781) (lf 16712114393) (lf 16241279077))) (node (node (lf 11208351879) (lf 32439284441139) (lf 9150593986187708924056) (lf 126453501706256)) (node (lf 1812127763) (lf 12685107357) (lf 495453140528414758) (lf 13825761358)) (node (lf 52228882915351) (lf 14027399305) (lf 132507057856721) (lf 1597541)) (node (lf 11879653513) (lf 132505178546321) (lf 16376496348) (lf 11879653513))) (node (node (lf 5033287691) (lf 12148170901) (lf 53332555702301) (lf 10201284632)) (node (lf 47830836387863) (lf 12617973936) (lf 66527500755017) (lf 102266258800686)) (node (lf 1302673) (lf 5436448843) (lf 16443662563) (lf 126457662455886)) (node (lf 129205167055019) (lf 5973385299) (lf 8658034801) (lf 129205167055019))) (node (node (lf 43432789811215) (lf 31339772715033) (lf 6376054863) (lf 117658213859356)) (node (lf 963857191877664914) (lf 1876169) (lf 4501501008774590709802) (lf 1597494)) (node (lf 811043) (lf 4058707078016750108686) (lf 16443416757) (lf 15435874394)) (node (lf 1433647) (lf 423386749323591750) (lf 3342661) (lf 1433647)))) (node (node (node (lf 1597579) (lf 132503030849705) (lf 136903762043093) (lf 10939924496)) (node (lf 6420178585566483398790) (lf 102816351084699) (lf 8634112179769926238370) (lf 126454441230366)) (node (lf 711654513434574986) (lf 7896134315035445444742) (lf 7584211047) (lf 128655343566906)) (node (lf 127005338443943) (lf 62128917192721) (lf 136905641238745) (lf 128658296356966))) (node (node (lf 13356032135) (lf 102816485367955) (lf 67626206978075) (lf 136349106503696)) (node (lf 12013707411) (lf 12685058205) (lf 128108608643271) (lf 15033720928)) (node (lf 423372451913875470) (lf 8560262142083443769480) (lf 132506990739664) (lf 15704342595)) (node (lf 15637749897) (lf 1728595) (lf 134156258083004) (lf 15637749897))) (node (node (lf 10403045515) (lf 16443187381) (lf 123709890863261) (lf 128653061865496)) (node (lf 47830836371475) (lf 680003) (lf 132506789404841) (lf 117659421818926)) (node (lf 1286297) (lf 14832738507) (lf 134706483585203) (lf 136353267253326)) (node (lf 8633913991695816810658) (lf 6241820693) (lf 3187075) (lf 8633913991695816810658))) (node (node (lf 25840603750407) (lf 16711622837) (lf 53332555800657) (lf 126454307012636)) (node (lf 1253401) (lf 1026937276964864194) (lf 129758144512202) (lf 15033172022)) (node (lf 1859747) (lf 113813078204559) (lf 2040023) (lf 16643981402)) (node (lf 4058562945234340462606) (lf 14564384967) (lf 3211601) (lf 4058562945234340462606)))) (node (node (node (lf 1105927) (lf 11879686289) (lf 136903762043081) (lf 9664225296)) (node (lf 9731956877) (lf 102816283967642) (lf 860261) (lf 136350046027806)) (node (lf 1286173) (lf 5973352521) (lf 7449960527) (lf 13825065027)) (node (lf 1035920284480454790) (lf 114912858316945) (lf 8255332411) (lf 131957099724906))) (node (node (lf 900803498022609030) (lf 1089973376486105250) (lf 4501428942933745877018) (lf 10939990040)) (node (lf 14161240211) (lf 4228341791) (lf 128108608413863) (lf 15704342563)) (node (lf 10671579279) (lf 50033081278475) (lf 1085497268139327664) (lf 16241279043)) (node (lf 58827831877675) (lf 50033618214931) (lf 1056831) (lf 58827831877675))) (node (node (lf 13624369291) (lf 34638441930803) (lf 1008927826794610844) (lf 86871887822876)) (node (lf 47832447049751) (lf 1728707) (lf 9150666052579048063144) (lf 15369355310)) (node (lf 1843357) (lf 15906611405) (lf 13724904574675183108148) (lf 15369683030)) (node (lf 11879686315) (lf 14832836821) (lf 3326217) (lf 11879686315))) (node (node (lf 96216999387271) (lf 16711622809) (lf 576514084926357584) (lf 136349911810076)) (node (lf 1269787) (lf 56630687948871) (lf 129207784521898) (lf 15704342582)) (node (lf 1417385) (lf 114363102445710) (lf 136355684073686) (lf 131956428636256)) (node (lf 96218744414351) (lf 1777753) (lf 3309923) (lf 96218744414351)))) (node (node (node (lf 2617434119) (lf 132503030800529) (lf 136904298930377) (lf 9664413712)) (node (lf 14027202705) (lf 12685107357) (lf 1941733) (lf 1335350)) (node (lf 14832345229) (lf 15638012103) (lf 7449731119) (lf 737347)) (node (lf 12416524455) (lf 132505178595473) (lf 16443613405) (lf 136355548954736))) (node (node (lf 1006739467) (lf 7852204085) (lf 53332555817045) (lf 10201096216)) (node (lf 1237015) (lf 12685090993) (lf 15503777959) (lf 16241680498)) (node (lf 1302685) (lf 129206509461643) (lf 549502933931933778) (lf 117661569302606)) (node (lf 102816082665643) (lf 1089988771796639938) (lf 909407) (lf 102816082665643))) (node (node (lf 918828892453707914) (lf 279253416822489110) (lf 6510338079) (lf 10469425180)) (node (lf 118207768879239) (lf 1679555) (lf 1925227) (lf 133052584837166)) (node (lf 1008893188419813520) (lf 61028197523471) (lf 16443662517) (lf 133055269191766)) (node (lf 15906250925) (lf 14832803989) (lf 3350935) (lf 15906250925))) (node (node (lf 113811198713999) (lf 32439015923739) (lf 15101305041) (lf 102265185058846)) (node (lf 32437673615379) (lf 118211393167559) (lf 132507057873069) (lf 12482797626)) (node (lf 1876141) (lf 53331750412361) (lf 576527280542384216) (lf 15436914790)) (node (lf 96768768655502) (lf 53332287348761) (lf 3309941) (lf 96768768655502))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8e31082070da5 0xe04288845d06c1 0x143c28887468f4b 0x1ea619182ee8f4f) (w 0x1eae1bc831b06e9 0x1eb63c885130db1 0x1eb4287851d0db9 0x1ebe03281ea8f5b)) (q (w 0x19323d8c18b0955 0x41409647b38816 0x1ddc20586508f6b 0x14404747b78f3e) (w 0xe5e1cb83748f73 0x1ecc3b947bb80fe 0x41438447b38f2a 0x106620c82ee8f7b))) (q (q (w 0x1c323dfc4c50afd 0x189a3e0c767020a 0x182a3e1c791071e 0x189a3e2c693071e) (w 0x143c2e247c780ca 0xb5416c84ee8f93 0x1f3617883e68f97 0x7a23e7c1c70401)) (q (w 0xdec23c47d18316 0x1dac22186728fa7 0x1f5e1fe85828fab 0x1c1a3ecc38f08f1) (w 0x1e423edc5990b36 0x1d423eec50d0a2a 0x1d8a3efc45908b6 0x1f7e3ef875308c2)))) (q (q (q (w 0x1a223f0c105025d 0x1a2a3f1c45908be 0x1f8e3f1876308ca 0x19fc3f2c1bb03d5) (w 0xff423c47e78cf6 0x5b411980148fd3 0x1d4418387668fd7 0x1fbe26285848fdb)) (q (w 0xc6c188839505dd 0x7f402984f28623 0x1fce06281308fe3 0x76c2d447f58576) (w 0x14ba3fcc1d90fef 0x13ec27747fb89f6 0x1ffe13681828ffb 0x200638e86ab0029))) (q (q (w 0x200e362808d0dd1 0x1a22402c45f0255 0xacc33f480788c2 0x1c8435680149013) (w 0x1abc39280149017 0x1c043508014901b 0xb6c2ea85e6901f 0x112417748118bb6)) (q (w 0x9cc3ff4813889a 0x104620884188fff 0x1066368808d0e81 0x205640580830e81) (w 0x205e40680830e85 0x20663a1808d0da5 0x446089800b0221 0x1cfa089c39305dd))))) (q (q (q (q (w 0x1a1a40dc68508d2 0x206e40d846b08ce 0x1d92358c6b10029 0x169a40ec77108b2) (w 0x3b240fc49f0942 0x1a7c00a48218162 0xff437e469f8dce 0x60a411c6ef0dd6)) (q (w 0x1aac367829b041a 0x20960ee87050eae 0x60a413c08d03f9 0xb6a355c7570d56) (w 0x5b414848298bc2 0x12842d4482b82d6 0x20ac3ff882d893e 0x5c42ea85da8fff))) (q (q (w 0xb1c0eb82908bab 0xa8414945db853a 0x434085880a9057 0x20c60e381fa905f) (w 0x434419c0810275 0x4340858014906b 0x20e60e384f2906f 0xb1a41dc08d0275)) (q (w 0xe94409483d8426 0x21063468693107f 0x204a421c3b5086d 0xe741d287190e8a) (w 0x1bcc41f86f8908b 0x172434b483f8dce 0x172c3bd48478d16 0x172437e48498b8e)))) (q (q (q (w 0x14c047484b8dde 0xc4a426c37706e2 0x16743b4484f85a6 0x1cd23edc7db0e1e) (w 0x1b1a428c72d0a1e 0x19fa429c67b056e 0x214e42982bd056a 0x1a1a42ac3650d09)) (q (w 0x11943a84807900e 0x1a42403c80708d2 0x1a4242bc6930a1a 0x1dba42cc6850a2e) (w 0x215242dc69708ca 0x1b2c00a48558262 0x146c3ac485d8d36 0x1a9c00a485f8e7e))) (q (q (w 0x121c34846a78e32 0x1dd2431c69510c3 0x3ec3b14865890e 0x17243ca48678cd6) (w 0x7140fe48698ee6 0x7b2436c08510d7 0xc4429a486f857a 0x21c60d185348623)) (q (w 0x14cc298832509b5 0x1454287879690e7 0x21de10681fe90eb 0x1c3434780f90cdd) (w 0x1ddc2e4879e90f3 0xca429a48499092 0x146436e487b8646 0x143436d487d8f2e)))))) (q (q (q (q (q (w 0x1b8243ec87d0a26 0x1dd243fc6cf07fa 0xeb2440c6d30a32 0x9e2441c2e505d2) (w 0x160a442c17702fa 0x8ac14248878802 0x222e29887769113 0xc2446c19f0329)) (q (w 0xb5c1fa488f8612 0x62c3b3489185a6 0x102c2c148938dda 0x225e1848378912b) (w 0x5240ac4591029 0x1e4a44cc0e301c2 0x1d7a44dc5750ae6 0x226e44d87590ae2))) (q (q (w 0xa4a44ec5b50fdd 0x7ba44fc2430496 0x22862e185bf0376 0x1d0c451c4630ec5) (w 0x229e30185cc914b 0x22a60b880010bb2 0x2062455c36b0a69 0x117420c48199146)) (q (w 0x12aa40cc81908b2 0x9ac32448a3830a 0x1a12456c77b0286 0x4dc34448af8832) (w 0x22ce0a186469163 0x22d63ca85750ec1 0x22d42b6856f0eb1 0x15ac2b7875e916b)))) (q (q (q (w 0x1e842b98760916f 0x15cc3b648b9916e 0x15cc37d48bb8fbe 0x173400048bd8dd6) (w 0xc6c42745cd8b9e 0x9ac11588b88b9f 0x138a45fc25d04be 0x9ac44a48c1890e)) (q (w 0x230e1098534912b 0x972462c02d06ed 0x173c1ba48c784d6 0x75c0e945cf86f2) (w 0x96a464c20103fe 0x61412e48cb844a 0x5a40b58200919b 0x652464c8c9119f))) (q (q (w 0xc9c01e419582d2 0x1b82193c195111e 0x1d02468c7150376 0x2296452845908ba) (w 0x160a469c18b04b9 0x80433d48d584d6 0xbba46bc1850316 0x8ac14448d98736)) (q (w 0x7ba46dc5c30b76 0x15bc3a748dd8316 0x23743b348df8e7e 0x1842e185bf0832) (w 0x238e05f813a91c3 0x23960b7849b0921 0x89411582970e11 0x205c19f837891cf))))) (q (q (q (q (w 0xfcc07180e11132 0x23a61ad86af0e4a 0x23ae02a805709ed 0x15cc3bc88e70ddd) (w 0x14cc19283aa91cf 0x14c27b48ed8a62 0x62c0f648ef80a2 0x8ac415870891e3)) (q (w 0x13ec27848f3844a 0x23de0c5825891eb 0x23ee2e188f98da6 0x23ea47ec5550a81) (w 0x23445688f391e6 0x1dcc3bc88e90276 0x15d42b9856f0dde 0x1c1a474c8a50fbe))) (q (q (w 0x964112822b1056 0x4ec13584190316 0x1d9c0a188990c8e 0x1bb445d86ad0ede) (w 0xd6c19f88e908b2 0x15bc16a85c3114a 0x80220cc7df0aea 0x96414481850366)) (q (w 0x7fa474c5c30b76 0xf7422b48fb805e 0x71c0fe48ff8b5a 0x22340d5888e9203) (w 0x15d41638901064e 0x223a0d5c30906ee 0x6aa446c19d034e 0x23a447c41ab8542)))) (q (q (q (w 0x1b4a447c5c30456 0x23e60c2818b0f9e 0x16a2481c2a10521 0x240c276828d11fe) (w 0x41c47c8259044a 0x170c09b888f0e12 0x15d43b986ef01ee 0x1f7c20c85730ef2)) (q (w 0x22b4452833d0fc6 0x1f8c3ef856f0dde 0x23e61158258911f 0xa642d548ff8e0e) (w 0xf2483c555120b 0xfbc018832b034e 0x1c1c11588e88657 0x62c3688201038e))) (q (q (w 0x1daa474c459030a 0x11642da82130fde 0x1c1c0d988da9213 0x1164484890103fa) (w 0x24262e188f891b7 0x242438381ab105d 0xc9c1bb41ab88b2 0x22362ba8309111a)) (q (w 0x6ac446882f11fd 0x51c323840b11b6 0x1d9c47485c30286 0x15bc22c876f0aea) (w 0x169a0d5c0f7026e 0x6ac45d488d89f6 0x1ab444c88a50dda 0x1f7c02b888f08b2))))))) (q (q (q (q (q (q (w 0x6ae3f1841905aa 0x1bb43b7826b1165 0x223c22c81ab0833 0x6ae3ef856f0fc6) (w 0x7aa447c56f0dd5 0x8ac2a2489980c2 0x15b42b584909167 0x15bc45686ee91b7)) (q (w 0x23a422c841891d3 0x23a63ef856f0fc6 0x23fe0b782d90921 0xde41ba82ff0759) (w 0x4dc04688f29217 0x1dcc3bc81471216 0x22943f188e90dde 0x23fc277850109f6))) (q (q (w 0x20743ef85750ae6 0x238448548e98356 0x23a422c86ed028e 0x13bc0d984fb0a02) (w 0x15cc1ad88ff09ee 0x1f8c40e88a50aea 0x1c620d5c1ab0fbe 0x2372470c72508ba)) (q (w 0x1fe2474c5c30b7e 0x15a2479c17d0ad2 0x31412d48ff87b2 0x96a486c26b1217) (w 0x62c450490f8456 0x16b412985a69143 0x7640ee81fc9223 0x24560ce81fc9227)))) (q (q (q (w 0x8040ce802b032d 0x1164356491783fa 0x232436846ad8d5e 0x1bb448481850316) (w 0x116445d81ab0e0e 0x62c10086d08d5f 0x1abc02a8909030a 0x22ec3b384190e0e)) (q (w 0x15d42b784590dda 0xfcc09d86ad106e 0x802357c2d30fc6 0x12aa45dc8c900aa) (w 0x22ec36945bf8b7e 0x121c2df81850316 0x1dd437787730ef2 0xc2435688370d5e))) (q (q (w 0xb4c2b985750356 0x1f8c1f9813b05e2 0x94c2b445bf914a 0xd3c1a885ad0b4e) (w 0x6ac40e834505d2 0x1ab602b85730ade 0x1abe37784590dd9 0x1d9c20c88d30da1)) (q (w 0x15d42b787e30b86 0x245c35780bf08b2 0x38c070801500b2 0x15d43f186ad0276) (w 0x2076456825a8833 0x5402c841911ce 0x38405f856f0b86 0x1abc3f1813b01c6))))) (q (q (q (q (w 0x62c45f44198d5a 0x18dc14b885d0d42 0x5ac0b686b5119e 0x38c3578419001a) (w 0x4ec05f80e101ba 0xf8c3f185c30d5a 0xebc2a240dd8aea 0x3741bc88a48833)) (q (w 0xde447040dd8b7e 0x3762df80dd05aa 0x16fe13581430c89 0x16ac2a982450469) (w 0x1ab646386488d43 0x1f7a45dc52b0a15 0x133429740dd81ba 0x1dcc22c8766917f))) (q (q (w 0xa52469c575119f 0x116438388e18542 0x242441787069213 0x242600287e308b2) (w 0x20dc47388ad04b1 0x170c0c589090e12 0x4c00880050ade 0x1abc3ef88d30fc6)) (q (w 0x22440a8816906f 0x3743f188a506b6 0x1da240bc837102b 0x228241bc77508b2) (w 0x1abc41b80dd00c2 0x1f7c2ba81ab119e 0xf742d646af902e 0x1fe40ed88f3102f)))) (q (q (q (w 0x1abc0e8817f03b2 0x15bc0d5800b0022 0x20540f387df0ae6 0x37606e87e31032) (w 0x96a0d5c6030bd9 0x32c32445ed8196 0x1f7e1ce84828d5f 0x16aa3f1c4c30b09)) (q (w 0x10043f748158542 0x20de2aa85809033 0x2286044802b0275 0xfd2452c4c50b01) (w 0x2341ba48cf805e 0x239e17f837091a7 0x14bc29981a909b5 0x103420982ee91e7))) (q (q (w 0x245e1ce85329213 0xbba48cc41f05dd 0x24241fa491b863a 0x247e03481ea923b) (w 0x150a490c18b094d 0x98412d49238456 0x249e0e48200924b 0xde2089c3990225)) (q (w 0xe741b84929811a 0x190431b80149257 0x24b62aa85828c6f 0xb6c00088a70bc1) (w 0x89c11488a88bc3 0x5ce0b98014844f 0x7b21d2c3a505dd 0xa52453c61d040e)))))) (q (q (q (q (q (w 0x20440b8492f853a 0x24c61ec85a69023 0x24ce3a880fd0ccd 0x24d636784610da1) (w 0x1b82247c49b091d 0x19430949378ad6 0x16743b549398d8a 0x11a4063812c9277)) (q (w 0x12f625e88e4927b 0x12462b985750921 0x1782421c59d1085 0x24f2199c333066e) (w 0x153c2b4433781f2 0x874298454f8492 0x250615b812c927f 0x41421c4943820a))) (q (q (w 0xedc1d885e0928b 0x106e20d8918928f 0x10e21d2c3a10749 0x24662cc833501f6) (w 0xa424a4c33509cd 0x4ba4a5c24904a6 0x3e4096494d80ce 0x102c2c2494f856e)) (q (w 0x8024a9c4c512a3 0x1eb42e24915922a 0x255e3ec861092ab 0x4c24acc0cb07d5) (w 0x13ec36e495b80ce 0x35c1f5495d8b8e 0x2586221847492bf 0x258e15d80d70259)))) (q (q (q (w 0x11e24b2c40b08e9 0x10f423a49678706 0x25ae17b83ea92d3 0x1b644b6c51b0b89) (w 0x110c153865c92df 0x25ce21e85ab12e3 0x1b122f3c5e705b5 0x131425249758576)) (q (w 0x1b6436e87ad12ef 0x242e15d890a92f3 0x11c24bdc37b08ed 0xaec09983e9085a) (w 0xdec030867b01ae 0x1f427d83ac92fb 0x11b443f86c512fa 0xdc41bc86cf05d2))) (q (q (w 0x1f62b586cb0626 0x19ec06b82bb0261 0x1b4c0a586c500c2 0x24d4189837900fa) (w 0x1b4436585730d9e 0x25f628d897680fb 0x180c2fe85570f7d 0x25f4132848b0bea)) (q (w 0x1a6436486dd0fde 0x13ec1e284df0daa 0xbdc29c887f0d8a 0x19ea2fac6e10d9e) (w 0x1fbe4af85fd8296 0x2c0e6497f8d8a 0x16ac122828b046a 0x154c27b81db1026))))) (q (q (q (q (w 0x260424289789303 0x25e636586d70d36 0x1b4c17b846312fd 0x15cc367856b0bea) (w 0x1b64368807d0d9a 0x26060ad863892ff 0x1b4c4bf89838802 0x1b3c2b586e10bea)) (q (w 0x1b6403e86cd0ae6 0x146c17b836080fb 0x1b4a2fac39d0d9a 0x25fe43f84011302) (w 0xacc4c2c2a10d8d 0x26124c3c6c50b8a 0x1eb44c2c9870b3a 0xf5c4c3c4fb0b56))) (q (q (w 0x2bc4b483e09313 0x262e365869b002a 0x1b344c6c38108f1 0x1b742a9898b067e) (w 0x1b44369898909f6 0x13a42ae8573126a 0xaec2fe407d80fa 0x204c4c345fd8d8a)) (q (w 0x1b4436586d700fa 0x25fc2ae8573126a 0x15ac37085730d9e 0xdd4014837080fb) (w 0x261e1bd847092ff 0x12924c4c2610b01 0xeb403c837905e2 0x25f2252c4c512fe)))) (q (q (q (w 0x1b7425286cd05ee 0x25f64bf86cc894b 0x25f246ac40111a9 0x25cc238837b0702) (w 0x121427b81db039a 0x1a6c36e87ad094a 0x13ec36980030db2 0x1b842ae893510fe)) (q (w 0x1f42b986cf0ad6 0x129636886d305d2 0x1a6c21e89730d41 0x21fc25284e908ea) (w 0x15742b580050da6 0x15cc49a86d100fa 0x4cc21983e8894b 0x19ec15d80d70b8a))) (q (q (w 0x1b341bc80610112 0x1eb44bc82f105ee 0x1b8436786c50db2 0x1b4403e855d0ad6) (w 0x4ce2528573126a 0x1fba219c39d12fd 0x15cc36786c505ee 0x1b6409984330d9a)) (q (w 0x12942b9893500fa 0x15ac37086cf1306 0x2052099c4a50ae6 0x1a8636586d71026) (w 0x8d412288130b55 0x1b2c36b869b0d42 0x4cc2748553000a 0x1f603e855d094a)))))))) (q (q (q (q (q (q (q (w 0x1f2099c21d058d 0x257449b407d8ae2 0x25fc189407d80fa 0x1054241423586e2) (w 0x12961c084708627 0x1b2c03e850105dd 0xbdc1f3407d8dae 0x1a862aa87be89d3)) (q (w 0x255a3dfc87f08e9 0x35c31c867b0282 0x1b1443f83e90196 0x1b8436e895d0d9e) (w 0x1b1413589808fdf 0x24dc4c18584926f 0x131449a87ef0da6 0x1b6403e83af0dba))) (q (q (w 0x25742b986cf0ae2 0x1f627d856b0dc2 0xa223f7c55b0b4d 0x3140964957820a) (w 0xe0422d847092bb 0x17962f282da92e7 0x1b3419e89870469 0x25f62e4847092f3)) (q (w 0x14ca4a2c59d1289 0x3f421c497f92f6 0xacc36349818b3a 0x13bc02c83429307) (w 0x25d433d498789e2 0x262e22485a692eb 0x1724369898f8aba 0x264e21e85a69323)))) (q (q (q (w 0x23cc4cac37b12fa 0x14c410c8182932f 0x1f44c54999927e 0x1eb44c285a89317) (w 0x21fc4ca498580fa 0x15cc370898b0da6 0x1b5c03e856b11e6 0x169a4c2c6d1130a)) (q (w 0xe94479498b9026 0x1b2c03e898a932b 0x25cc4bc498b8dae 0x1b7436786cb1326) (w 0x262c369887f132e 0x1b2c36b898505de 0x15ac370857300fa 0x155449b858092e7))) (q (q (w 0x1b8436c86dd098a 0x15cc49a89730ad6 0x23cc1bd85f4926f 0x1b3c36c86d7126e) (w 0x151c27783310ad6 0x1f42b9893512e6 0x15fc26189988beb 0x23cc1a682ef0ac2)) (q (w 0x1b4c43f86a10dba 0x15542a384ef0bea 0x1b2c36b869b12e6 0x15ac37086d900fa) (w 0x1b4a2b0c573126a 0x17244c886dd132a 0x15ac37085610b8e 0x15c403e86cb0dae))))) (q (q (q (q (w 0x17d607d894c8ac3 0x239234dc2870d8d 0xb4c25e46a185b2 0x123e0b7848e897b) (w 0x6620c9c1690325 0xb5c1e0419982d2 0x15a625085688783 0xc32249c16f0925)) (q (w 0xb4c187430d85a6 0x8e60b68238861f 0x7321e1c2d70785 0x5ac0e741cd82d6) (w 0x74e0b581d2839f 0xd0a0e8c16b03a1 0xb5c1df434385aa 0x65e0b48196877f))) (q (q (w 0x8da11dc16d0475 0x5ac0ea423782da 0xd1616a834483ab 0xd02285c49f0a15) (w 0x127426b434185aa 0x136624e84d889af 0x136a26ec49d09b9 0x128447f44db893a)) (q (w 0x236e0b788da91cb 0x12422a7c4a10a9d 0x12642ab449182de 0xbf616582fc8aaf) (w 0x156219dc2cd0675 0x59411645598932 0xeee16783ba845b 0x122217dc2cb05f5)))) (q (q (q (w 0x59c245448982ce 0x1fd622f87f48917 0x22ea47fc5c91129 0x11944a148bb893e) (w 0x1f662e587d8926b 0x21023ffc2a10ffd 0x16fc3b048418d06 0x117e22f87e08b7f)) (q (w 0x97a3f3c8530fcd 0xaec48648538566 0xcae1f8832a921b 0xfaa49bc2bb04b5) (w 0xb34199494388b6 0xcde15b83368667 0x25324b9c45d08f1 0xb3c4a3494d88d6))) (q (q (w 0x25e622c8436928f 0x254a188c2d30621 0xffc4ac49538b92 0x206e40d885492b3) (w 0x242ac3fd12f9 0x174c00045d18ba2 0x5c62ec81708003 0x148216dc5e305b5)) (q (w 0x180c2f445218bf6 0x148630185208ba7 0x174216dc60505b5 0x17cc2f245d18be6) (w 0x175e2ef85d68bb3 0x52000c5df0001 0x5d400a416982d2 0x5be0b7801482eb)))))) (q (q (q (q (q (w 0x520b0c1610029 0x5b400a416b82d6 0x177e33c801482db 0x522f1c6b50029) (w 0x1aec00a45e58d7e 0x17ce32d80148bd3 0x522fdc6c30029 0x183c00a46038d72)) (q (w 0x1e0038182802b 0x60a006c00d0305 0x1a940c140118022 0x122616884888307) (w 0x1222245c2d10915 0x12542454489892a 0x125639486b08917 0x124a302c2d9091d))) (q (q (w 0xb6446d44938936 0x153e1ea854e8c1f 0x5ba248c2d90921 0x1a8c0b0416f85b2) (w 0x60e394818282c3 0x177a32dc3551175 0x1cb42f145df8d06 0x179639c85e48bc7)) (q (w 0x17ca2f4c7350bd1 0x1cf42fd45f38cc6 0x180e39886028bf7 0x258a00ac6190029) (w 0xadc22f467988d2 0x1a96232894488bf 0x210a358c46912bd 0x119c42a46b588c2)))) (q (q (q (w 0x1aee17883708d73 0x171235fc5f70915 0x1c0b646c38a2a 0x16642e24729801a) (w 0x21561ab85329087 0x131e26384c91021 0x43a408c05503a1 0x177245dc29300aa)) (q (w 0x3ec33c45dd8ba2 0x251628288f291b7 0x210a49bc0d7126d 0x21f42e2495f8a2e) (w 0xdc4029834492c7 0x784285497d86ee 0x1c42e49858b56 0x24f24c5c00d0022))) (q (q (w 0xa842d6499181f6 0x265606b81309327 0x10e44cbc3b90665 0x26662318595086e) (w 0x1b5c13782751315 0x267607e84369337 0x14c001884f06ed 0x26862ca85c4933f)) (q (w 0x17124d1c95d0d89 0x3ec4d149a58a22 0x56c32e867b0c72 0x25524d1c1570296) (w 0x9c0b449a78aea 0x12142aa853e9353 0x26b627d89869357 0x17d633d85f50cb9))))) (q (q (q (q (w 0x52c2fa49af8c22 0x15d436c45f582ae 0x13a24b6c96d1363 0x121c27044e9876a) (w 0x26d62c985c49367 0x4aa4dbc06106f1 0x31c09849b981f6 0x26164c285a69377)) (q (w 0x14c24dec0f70cf1 0x94c2d649bf89fe 0x94e12985689383 0x10d24e1c2250525) (w 0x94c2d649c58b2a 0xd3c27742538b4e 0x262e36b898a938f 0x10f428282ad0b59))) (q (q (w 0x262a4e4c4430cba 0x25c42d649cb83ba 0x129436e4971887a 0x1240538000894b) (w 0x273619a84e50876 0x14c4297821f0755 0xd74238421f899e 0xbf21aec3e7086a)) (q (w 0x87c4c542fd803a 0x87e2b382e90562 0x13ec36d83351365 0x115417749b389f2) (w 0x16544d9445588a6 0x273e1d784349367 0x274636f857310fd 0x24c24e9c5730dbd)))) (q (q (q (w 0x26cc4d8493187ae 0xd842f582fc9363 0x101c23782db06c6 0x4bc00d899885fb) (w 0x197433d80fb025a 0xe0c308814d0282 0x50634c86d508ee 0x18e2237c57511e5)) (q (w 0x101c201840b0282 0xa4a0a0c4750dc2 0xcd417e45eb8492 0x1b5427d89b30db6) (w 0xff421f84410d92 0x19ec033845e85fb 0x53409e86c70c22 0x18e4221865d12e2))) (q (q (w 0x1b8417e86e10816 0x4f64d286dd0282 0xeac4c584cf0a5d 0xba42b3814d0562) (w 0x94c2d385ad05ca 0x145c36c86db09f6 0x102c31c813d0a36 0x14e423686e106b6)) (q (w 0x504221865d087a 0x14ca09ec9a50dba 0xe0c30882fd8442 0x26c422fc47906f6) (w 0x13ec4e686da9333 0x117c34c86c909f2 0xf9c17c82f30bce 0x266436783b507d2))))))) (q (q (q (q (q (q (w 0x10fc22086c90daa 0x4f44d286dd0282 0x16b4172821e827b 0x1b6c27d82530b4e) (w 0x4f428d85170db2 0x50421e84430cba 0xd6c29c89a50dba 0x5064e8813d88da)) (q (w 0x87e18f831b0a5d 0xbce29983250a61 0xd9a22fc13d13a5 0xccc2e684390086) (w 0x122c1f584ab003e 0xdf42ec88290bee 0xd741d883b708e2 0x1b6400fc51b05ee))) (q (q (w 0x137c03e83150ae2 0x1b7c34c86c90daa 0x50422f86cf027a 0xfac00d836680fb) (w 0xdf44a382f985f2 0x1394238804906fe 0x1b6c28b83350872 0x1a6436a84f900fa)) (q (w 0x50422f86cf06ba 0x7c24686d880fb 0x15841718315130e 0x1b2436a86cb09be) (w 0x7e36f835b0d32 0xd9c27382f70911 0xbe42e680430092 0xdf42ec88290bee)))) (q (q (q (w 0xcd421c847106fe 0x1f400f86db0a2e 0x1b3c1ae83b70762 0x1a6436486d508be) (w 0x155a00fc141027a 0x1262bf8585047e 0x1f61f384290f49 0xbdc36f85710db1)) (q (w 0x12344d6407d80fa 0x27242e285170db6 0x1b7c1ad86cb0db2 0x25b4367807d0dba) (w 0xcce00f813d0282 0x13e427d84e50db5 0x25c414c869a86bb 0x251c022835d0b5a))) (q (q (w 0xbe41b0836706fe 0xbdc1f38429085a 0x1f436e83330a36 0x1a6436a896d0d9e) (w 0x4f400f8441087a 0x13ec10f401f8282 0x7e00f86d080fb 0x272a09ec2490ad1)) (q (w 0x16b4179855f09aa 0x1b7427d888d0ff6 0x25c435c837b0702 0x11c20a0c6d109f6) (w 0x1b6417b83e70856 0x50436e83810ae2 0x1b7c2ce86c70ac2 0x1b442cc86db0b2a))))) (q (q (q (q (w 0x21fc367801f0dc2 0x261c2a385a88283 0x12941ad86cb09f6 0xb8c1728457054e) (w 0x1b1c43f846d0ac2 0x1b6c2ca86df0b3a 0x10f400f86d10b32 0x91411c41418282)) (q (w 0xa5c199c29505f3 0xc8c19487fa86fb 0xec6135895286ff 0x117e2ec85ff0091) (w 0x1b442ca89d30281 0x36c42e401f803e 0x70c14a40db81be 0x17d436840df853a))) (q (q (w 0x7c369815d0c22 0x5062828252803f 0x1fec4c384cd0d41 0xcd41b1448989f6) (w 0x12362b686d886c7 0x13ba252c38108ed 0x103c177455789fa 0x1074177440f882e)) (q (w 0xd4c3d444178842 0x13f4297441d87ae 0x17de07c82868beb 0x1a6e28182a50b59) (w 0x1ae62b282a30b55 0xa4414a80b50471 0x140c15885ac8f53 0x25b62b6801e90bb)))) (q (q (q (w 0x25ba4c3c5651315 0x1b7c368859512da 0x25be1d287fa92db 0xabe15782b11315) (w 0x1972158c3b3132d 0x217621e844310ba 0x12322fac3a50be9 0x16aa246c6cf09d2)) (q (w 0x141c2d4499783c2 0x269614e82c69333 0x7e00f856b12d9 0xf9c21a83310d75) (w 0x25b61da83e68d77 0xbba4d6c4750da5 0x76c0e649b1867a 0x20a40d5833a9367))) (q (q (w 0x151411e85588357 0x158c177423d8a7e 0x14fe28185a88677 0x1b0a4e4c38f08ed) (w 0x273636d89cb8b26 0xfec1fc804b0355 0x12e35d8435086e 0x10d20d5c7ad1341)) (q (w 0x1b5423b804b068e 0x1b3c00f86cd0d92 0x1b3c1da859509be 0x2682025c97b0ade) (w 0x1b6402586db0a2a 0x1b4c36f86d10ada 0xf9c01082fa8097 0xed435d42fb87d2)))))) (q (q (q (q (q (w 0xbbc2808252886b 0x1aee028837484a7 0x155a4bdc33f09ee 0x1b0c36c4557867a) (w 0x2686154898a8d87 0x26824e8c5950da1 0xb9422b49a18556 0x269e4e889a693a7)) (q (w 0xda617f836908dd 0x36c1b489cf07e9 0x13bc3688331067e 0x102c31c83f709f6) (w 0x12c37089ad134e 0x1b5c24886d30dbe 0x1b7c4e8801f0d9a 0x13240c484a681b7))) (q (q (w 0x1b6406d89cc8313 0x96a06dc6df0aea 0x10d436843698a7a 0x7c366847106f6) (w 0x36c43f86cf0dbe 0x16aa025c6d30096 0x274402540db9342 0xcf41cb404b8dbe)) (q (w 0x10d61a8852e872f 0x11be2e285150db5 0x2362238c33d06e1 0xe6c473453d872a) (w 0xdfc49882ee91b3 0x35c49a48e789f6 0x26b617f897c934f 0xa5a4e6c4cf127d)))) (q (q (q (w 0x114c2d549cf8466 0x15cc2b587be93a3 0x18e2025c6d30096 0x1614362826b02b2) (w 0x8942a247bf8c22 0x275e2ba86ce93ab 0x13bc278833f0399 0x217627d885d12e2)) (q (w 0x1b6435081ab08de 0x1b4436f859513ae 0x7c366804b0da6 0x11be42e89548357) (w 0x15bc37049558d42 0x20a42e982fa92e3 0xed400f86c90daa 0xbec1c5847885f7))) (q (q (w 0x1b74251843f0882 0x12c36f86d10356 0x26ac44642fb8da6 0x165421e82fb10ba) (w 0x6ac1da86d30096 0x7c36686d10dbe 0x165400f86cd12aa 0x1b4436f86d30096)) (q (w 0x506174814085f7 0x10f40a087cd12f9 0x12c2ca89630ada 0x1b7c36883b505f6) (w 0x1f4c00f86cd0356 0xbec36d86c30da6 0xbee36886df0b2a 0x165400f846f0d99))))) (q (q (q (q (w 0x8f2237c04b0da6 0x1a8423786db090e 0x17642ff856d0db2 0xbec1fe887f07f6) (w 0x16540d583e3076a 0x1b543688441087e 0x1b7c02586d30d92 0x8f60ce81928357)) (q (w 0x1fea17dc35505dd 0xabc2b084d50736 0x197421e84fb0b5a 0x131422f42af8886) (w 0x158436c86e1062a 0xabc36e85710ad6 0x7c36686c90daa 0x10fc22081ab0a72))) (q (q (w 0xabe369804b0da2 0x23ca237c0630b99 0x158617785050fde 0x15844cf82e90689) (w 0x1efa2b0c573046a 0x2522e9c7d9098a 0x251c01980450082 0x36410184c906ba)) (q (w 0x1241c884290196 0x17bc1f383eb0a6a 0x87c18f85d70bfe 0x179c2ec82db05e2) (w 0x1584171831512fa 0x11e41bd85d30dba 0x1b6436786e10a2a 0x15c42b9856b0d8a)))) (q (q (q (w 0x1b2c15786db0b32 0x1a6436486d50dae 0x14e421e801f0d9a 0x1b4421f84410356) (w 0x21fa00fc6d30096 0x1b4c00f85730ad6 0xba4285401f8356 0x1061da83e88067)) (q (w 0xf0c1fa4045818e 0x1264268005004a 0x25f2025c81304a5 0x268c3684095863a) (w 0x25200fc01f01b3 0x36a04ac2e311ce 0x16aa06dc4d30b1e 0x8744c589a10aca))) (q (q (w 0x36c29785350a0e 0x26841ab85a881b7 0xca4269858f05de 0x6ae1eb86d70d96) (w 0x14bc282840f0919 0x1b2c1fb80db0356 0x1b742e486e10dae 0x141419d42538b96)) (q (w 0x134c4d085ad0b56 0xabe36b86cb09a2 0x266c4c585650b21 0x14bc29a8507043a) (w 0x16a410c898685b7 0xb1a19dc9a10a66 0xcec28385291336 0xb6e16d84d31342))))))))) (q (q (q (q (q (q (q (q (w 0xb6c129856b0dbd 0x172c36e85c90dc2 0x16b449f89a084a7 0x15ac27486de8677) (w 0x103c367856d0db2 0x1074157833b0a0a 0x1b8436b86cb07ee 0x94c2e586dd0b92)) (q (w 0x16a41ee82ee8677 0x134c15789a106a6 0x1b5c36583250a4e 0x262c2b285a8855f) (w 0x14c449f82191342 0x16442d082c686bb 0xd7429585071336 0x1b34129833b055e))) (q (q (w 0x172c36e85c90dc2 0x110c21c42538da6 0x94e12986d08677 0x52c0ab815d135d) (w 0x7c12986d10d9a 0xe4607d894c84a7 0x16a2214c55f0b55 0x149c2d3448d8abe)) (q (w 0x15861da89c48993 0x174e17783570a5d 0x1b5c36580950356 0x172437080db07ae) (w 0x11ca06dc5cb0dba 0x16ac156865d0886 0xe6c20e82ef0ac6 0xfdc06d837b072a)))) (q (q (q (w 0x1b8436886d70d96 0x36e2e586dd0b92 0xd742c885071335 0xe6c1778563055e) (w 0x1b7406d82db072a 0x1b2c2e485cb0dc2 0x7e129801f0dae 0x7e00f80d90da5)) (q (w 0x11d206cc1df0b51 0x153427a40db8b6e 0x94e0a189748357 0x7aa157c5990ded) (w 0x110c23b42db8366 0x13d60e3829686bb 0x11e22a6c4790ddd 0x6cc0fe45d78816))) (q (q (w 0xffc22d84788bb3 0x17fe0e582968bdf 0x1a6607f81010001 0x112e227844b05dd) (w 0xa5a227c33d0f75 0x1a7a361c295048a 0x1b363798011001a 0x184a36ac4490b59)) (q (w 0x7d411e46d98706 0x84c0fd41f5804e 0x1b3600386cc847b 0x16b236dc4b503f5) (w 0x1dc0ff47bb854e 0x1f360e382948f7f 0x7fa3e9c3370cbd 0x65c10047ef897e))))) (q (q (q (q (w 0x9142d5485d922a 0x251e25f820090ff 0x7fa4aac21503fd 0x2341bb49638426) (w 0x123c2a98576930f 0x26861a68344933f 0x25ca4d1c98706f2 0x8c414849ab8706)) (q (w 0x13c41a88342935f 0x15c09d49c589ee 0x1bcc36649d78102 0x276611982928d9b) (w 0xdd41bb834f1235 0xffc44786fc9237 0x1fc0ff49db8816 0xb41f980e893bb))) (q (q (w 0x277e0d1819687e7 0x1b324f0c18f03f5 0xa424f1c29d0536 0x1bba4f2c295016a) (w 0x1b624f3c6130706 0x1b66362880300f6 0x1b32401c3350871 0x4ba4f4c26d04e6)) (q (w 0x15a24f5c0fb08ca 0x138a1eac54907aa 0x13e427145498376 0x27be124823893db) (w 0x139a4f8c4c3094d 0x2cc0b649f38366 0x65c0bb81d293eb 0xdda4fbc8c910ba)))) (q (q (q (w 0x121c25549a19342 0xdf24fdc77913f3 0x5a410049fd838a 0xb5449449ff82d6) (w 0xc1c4944a0185a6 0x7f40cf8059032e 0x202a501c08d03fe 0x1dd2502c0e301c2)) (q (w 0xbc42544a078376 0x281e50387089413 0x26ce27b89b309dd 0x115a505c2f10955) (w 0x28362d585a906ae 0xeb2507c2070c29 0x80c0f44a1186a6 0x28560c584a89427))) (q (q (w 0x129a50bc2191349 0x6ec1414a19890e 0xc00580e89437 0x287e0c58772943b) (w 0x204a463c0cb118d 0xc7c4274a218602 0x28960a580dc9447 0x14ba513c4870a81)) (q (w 0xd4427b4a2989a2 0x1cc3054a2b89e2 0x19430d4a2d80d2 0x186a516ca2d0d0a) (w 0xc340184a2f8702 0x26362e5898c9463 0x28ce15e82b90cf9 0x1bba51ac0730261)))))) (q (q (q (q (q (w 0x32c12f4a1f943e 0x1a4c07c8672946f 0x13fc2784a398e22 0x170c2de833a89ff) (w 0x28ee108862c8677 0x1e2400680070bc9 0x8341048006947b 0x8341048728947f)) (q (w 0x1c0b581fa9483 0x1c0b48183001a 0x1c4074a43801a 0x202a522c70b001a) (w 0x1bb2523c00d000e 0x19f2524c7070566 0xae44c148099012 0x290e0c18a429307))) (q (q (w 0x340fe80810d19 0x50c3464a4b838a 0x290a527c007149b 0xaec5278a4b092a) (w 0x29340084a4b8d9a 0x292e36682bb1496 0x9c02789e50bbd 0x293614a81fd03f6)) (q (w 0x13c4d44a4f837e 0x6fc4d4c1fd03f6 0x25e2528c2bb0dce 0x27945284a53876a) (w 0x50c5278295037e 0x9b4525829d037e 0x28cc1294a4b84e6 0x292e52582538286)))) (q (q (q (w 0x294615d82b70dc5 0x2022522c0111489 0x292e5258a510286 0x25d252ac3350675) (w 0xb1452549759466 0x295e08682949497 0x26a2528ca511011 0x445214a5993ca)) (q (w 0x296652c82949487 0x1a345218a5b837e 0xf4c1e14a5d8d06 0x1c00685de94bf) (w 0x298634680110d1a 0x298e2d483dd0ad1 0x16dc4524a658b5a 0x299e10589a8914b))) (q (q (w 0x5d2534c10b0275 0x11da535c081010e 0xe0c1b14a6d8706 0xa421b1c5c30b82) (w 0x67c0fd4a6f8496 0x298c34d4a71834a 0x294a531c2a50a06 0xa943d44a738b7a)) (q (w 0xf061e983c094eb 0x4ea40bc8170ad1 0x244c14a4a77810e 0x110c5364a79837e) (w 0x29be1218a6e94db 0x29ee1c1838f0e95 0x1c0c3308a550e0d 0x3dc0868a7d8e1e))))) (q (q (q (q (w 0x3dc0858a7c94ff 0x203c52a882e94fb 0x29f430186a70be6 0x203253ec0f714fe) (w 0x29fe384810d0216 0x11e2539c44314e5 0x170c2db87d9145e 0x2a062e187d8945f)) (q (w 0x2a0e33b840b0c61 0x2a163b7840b0c8d 0x14d2543c40b12c1 0x16dc4b34a89874a) (w 0x2a362058a8b8b86 0x1c0a547c7d90e21 0x110c330496792ce 0x110c32f4a918e12))) (q (q (w 0x2a5627d85309527 0x197c2db89611491 0x52c377840b027e 0x292c31d856f0dfa) (w 0x65a54bc5c30566 0x7f40fd8087033e 0x16dc04689669533 0x259e20589830b86)) (q (w 0x21cc00184fb03a5 0x259c0ff819f032e 0x1c344a987111532 0x1c2c44282610aea) (w 0x15bc38a86e31306 0x259e5258a970c7a 0x170c4b38213151d 0x1c5420586e31306)))) (q (q (q (w 0x292c54b863d0ade 0x259c0a5870892cf 0x51c30a4967952e 0x524b3ca9712ce) (w 0x260e043807b0102 0x7f2547c1470029 0x38c54781c5058a 0x18ba547c98312ce)) (q (w 0x170c2db856f12ca 0x187c08386090886 0x51c0a586070c42 0x260c547813b1496) (w 0x16dc4b0498392ce 0x18bc205861f0b86 0x52c30486210ade 0x4ec03d8607027e))) (q (q (w 0x292c4c1810b01c2 0x38c53b407b92ce 0x29de16082929307 0x1db43bc83630e99) (w 0x191c546876e951f 0x17042de89490ade 0x2a1c3324a979496 0x237c32188af1533)) (q (w 0x292c2e185b7152e 0x25243b148af87c6 0x16f424388af0e86 0x22be0308a8f0b82) (w 0x1d9c3a383630ee5 0x22be2ba8061115e 0x1dd4547c3830bad 0x22bc3a4879b0c9e))))))) (q (q (q (q (q (q (w 0x170c2db856f0296 0x1ec0f381231496 0x2344b381c70366 0x38409d8a770fd6) (w 0x259c0e2898302d6 0x52c5368724915f 0x1c6433185c30b6e 0x22bc54bc7211402)) (q (w 0x9d400348af80f6 0x254c3b74a9b84de 0x1d8c3b3876b1536 0x2a7613087650c8e) (w 0x19c43b48a6d0ee9 0x29b62e185b70e92 0xe0c52a8a8312e5 0x27ec3b949738b6e))) (q (q (w 0x27b24b9c5c112e6 0x2a743b68873090e 0x292c2e085bd0ece 0x190c54c874293db) (w 0x29b44f6897311be 0x25ce52585c30b6e 0x190c3a18a990e81 0x292c2e185b711be)) (q (w 0x10e421e85aa93db 0x27ee19a85c30b7a 0x191c3b18a8f0edd 0x170c2db89ed13f6) (w 0x27b62b783e31496 0xbd419d82b112f1 0x1dd43c787990886 0x1e043a486710ed2)))) (q (q (q (w 0x5c2de89ed0d6e 0x93c4b985750ae6 0xbc13c89a30302 0x15d40ff8185033e) (w 0xf8c52585730ade 0x6fc0e281b300f6 0x5aa00bc967038e 0xb140a58017152e)) (q (w 0x3dc09b810b051a 0x259c0e2807b115e 0x4dc14a4017827e 0x5c16282c103fa) (w 0x3242e6401792ce 0x8e4149407b82e2 0x27d4049813a8193 0x32644f80c88127))) (q (q (w 0x5c636882b90dd9 0xac636982b90ddd 0x115a17ac5b70b05 0x2a1c37048af87ae) (w 0x170c2db86390cba 0x276c4b049679496 0x259c15c863b0cbe 0x170c2db82b102e2)) (q (w 0x4fc2b780171496 0xae436e40178296 0xae436749618df2 0x156c2d449678dd6) (w 0x25e62b5823892e7 0xffc06dc5c301b5 0xac452582b90c72 0x27b600b89670296))))) (q (q (q (q (w 0x27b44fdc44302e1 0xac409f82b90cba 0x121c37a49ed8296 0x197c4fd847494db) (w 0x18ec1ff85b7027e 0x170c0a582b113da 0x27b6525801712ce 0x2a1e30882b90c25)) (q (w 0x71c547c3570a15 0x177a54bc5ab0b52 0x1b3254cc69f0576 0x36a54eca610576) (w 0x71c4e240db887a 0x2a7e0e384f6938b 0x1392550c571133d 0x13042bb4aa3866a))) (q (q (w 0xaec3774aa58926 0xaec3494aa78d16 0x22964528aa98df2 0x154c0e38571091d) (w 0x4c4ec80b713ca 0x27662ba868e891f 0x2a3e2d48a8f0b55 0x15cc1e04aab849e)) (q (w 0x6440ff4aad8aa6 0x29840c687be955f 0x1a0c0df81c502d6 0x1dc03a81688f7f) (w 0x1a0c3df81fd03f6 0x9401581fe8f7f 0x83c1058a609563 0xd4c40984569567)))) (q (q (q (w 0x1a1a55ac3dd08aa 0xba41d547d78fae 0x1a343418812956f 0x7fc02881d29573) (w 0x67c0bb8a711577 0xa841634abd834a 0x1a542ca8688957f 0x1fa62e487e89583)) (q (w 0x270627d89c11119 0x2ad62d48ab50b59 0xbca561c3b50d0d 0x1a22562c5070432) (w 0x1840fe436386c6 0x2b141558ab4958f 0x2b16283868d0d06 0x16a24cec59d1339))) (q (q (w 0x2752564c5650546 0x1a544318255076a 0x15bc2b5858d0d0e 0xf7c2b6868f0a6a) (w 0x11b4348859908ae 0x204444f4117822e 0x45c409868a9597 0x134422a86890cae)) (q (w 0x159434686830a6a 0x13ec35c83570546 0x9bc2c841179592 0x1a0c293841d159b) (w 0x13a43424acf8d1a 0xf5c1778689012a 0x1a3c137859107ee 0x15ac2b686870d2a)))))) (q (q (q (q (q (w 0x159434686830ade 0x2b3204ac46d01ba 0x2543458813083e 0xd5c56781170a52) (w 0x1a0c2b286b91592 0x87429a41178d1a 0x1a34341841d083f 0x9d42c84ac989a6)) (q (w 0x874298859f159b 0x2afa564c4d31592 0xe942414acf84ea 0x2b4e10e8ace95a3) (w 0x2b5634284e90d11 0x298256bc8630a81 0x1a5208bc11715a6 0x2acc0e64ad395ae))) (q (q (w 0x13c42778a9500b2 0x1a3c1158ad309f6 0x1a34307856d0cfa 0x165c2aa84d302f2) (w 0x45c33f855b0d2a 0x243a566c4d3159a 0x1a1c34a86330196 0x984138867d1012)) (q (w 0x19fc2c8856f0ad6 0x10641f042718aca 0x106627d85a887c3 0x1a2432b83b51339) (w 0x1a34341843d08aa 0xf841774ad38d2a 0x169c43182510a0a 0x116c569888d0b56)))) (q (q (q (w 0x1a542cb868d0d06 0x204c264848284a3 0x1a5411582510d16 0x15bc2b5867d0d0e) (w 0x15b4347827109a2 0x1a0c5668a610aca 0x45e08b867f0d1a 0x163c128c2a90b55)) (q (w 0x141415485a884e3 0x298413883d705de 0x1a0c26984d10b1e 0x14ba138c1170d1a) (w 0x106c34543e18b4a 0x15942d48505012a 0x1a0c346841d07c2 0x2545648a60812b))) (q (q (w 0x7aa04ac271022e 0xe7c56a43e1945a 0x15ac347869502be 0x158c2d582ad0ada) (w 0x106c177868701ba 0x14c4282840f082e 0xfdc3468683043a 0x45c530841f0646)) (q (w 0x94208bc09504e2 0x25408b82518aca 0x45e1cf815e812b 0x742138c5990d11) (w 0xa4c02a810f091e 0x742191c2310522 0xa4414980551186 0x25d2207c5a909f6))))) (q (q (q (q (w 0x1a2220fc243107a 0x210420744c9866a 0x16aa207c5ab0a46 0x102c42382a312d2) (w 0x25434b86330d16 0xe9e1d382ee8b1f 0x103e151840f0b1d 0x26422c7cac50a65)) (q (w 0x52c3a948638b6e 0x2b160a586ee92d3 0x2b2631d8a5113b6 0x2b3637e84010c75) (w 0x2b26159827b1591 0x2b4e31b84010bf5 0x2b561fe84010c91 0x2b5432a83ff0ef5))) (q (q (w 0x1d4c205864495b3 0x2b76205863295b7 0x2b7e56c8adb0ec1 0x193a570c4431339) (w 0x1de2571c77507fe 0xb1a572c65307fe 0x7ea573c2090556 0x50c5644ae980a2)) (q (w 0x2b2415b88089593 0x7243f8480984f6 0x1fc657481fe8393 0x2b2610e821914c1) (w 0x2ba613a826f14c1 0x7fa575c5710d29 0x1eaa576c1a90346 0x25f2577c2e3068a)))) (q (q (q (w 0x13a43cc4af185c6 0xfdc2b6856b0f1e 0x21ae040886a95e7 0x29f257ac10d0275) (w 0x280409d8107138a 0x2bd40b4880d02de 0x29a60a5827b14d2 0x290a53ec2f71285)) (q (w 0x2bd624d8605031e 0x1a9a4fcc2f713f1 0x27d257bc1691402 0x2be61498295038a) (w 0x2bee10e82190d99 0x2bf62f3806b0001 0x108a3f2c5190fc9 0x28741a282e305d2))) (q (q (w 0x124e16c849295ff 0x1242307c49b0c1d 0x77c32d44918936 0x297e05b8a5e8cb7) (w 0x1ca256acad515b5 0xe6c51447298022 0x2b6e23080409453 0x1f8248cc4631231)) (q (w 0x118c27447e188ca 0x2656234899489d3 0x12924c6c45d1319 0x5f453144a58b96) (w 0x15262cd854894c7 0x280a22dc45b12b1 0xf5c48d49598006 0x122616e84889237)))))))) (q (q (q (q (q (q (q (w 0x112501c4610875 0x125c263404588ca 0x11a623489ba898f 0x11e24ddc46707cd) (w 0x116423a4b018b92 0x39c00280ea9607 0x13c402c834281cf 0x60c39440eb89de)) (q (w 0xade15b87e08e53 0x26523f0c46112d9 0x1174252496d8576 0x8ce119848e88bb) (w 0x246a247c5190a91 0x2c4fe44a5883a 0x107e122841e8a93 0x257a48dc5171291))) (q (q (w 0xb8c244494988c6 0x257e04689a28913 0x142a230c4610ac1 0x564073456183b6) (w 0x63443b49a3828e 0x29e40e287291532 0xb1a43bc975052a 0x7c436689fd849e)) (q (w 0x63c4f189e5037e 0x12ec2a886a094f3 0x2c1e44289a4960b 0xd1209ec54b0279) (w 0x1c2c5224b0980ae 0x25de2878976948b 0x170c2db814b0a99 0x21722a6c2b31012)))) (q (q (q (w 0x22141634809860e 0x9ec2a68a509617 0x1be41c78ac48a9b 0x2c3610882130c26) (w 0x294415a86c503fe 0x2c3e2a682b304f6 0x29440a3814b13cd 0x279e2a682b304f6)) (q (w 0x2c4601784b713bd 0x52c309838f0ddd 0x2c4429a86f9028e 0x1ba42a6837b06ee) (w 0x9ec52882b313ce 0x9ec5288b0d161e 0x153415982b50d8a 0x279c36c8ac493cf))) (q (q (w 0xad413d8a510a9a 0xe0c33242b38566 0x76c0e942b58c12 0x122a2a6c1fb0fe2) (w 0x127c07546d98bf2 0x14c24f3c49b05d6 0x213a562c49d093e 0x173a577c95f15de)) (q (w 0x29ec3154b0d80b2 0x170c2db8479145e 0x2c3e02a89a8945f 0x182a4b5c5c312d5) (w 0x1d8a589c68b02ba 0x1640e64b1589d2 0x16a258bc4f109de 0xe143a142bf857e))))) (q (q (q (q (w 0xed45014b198c42 0x282650483769407 0x2c6e04580850bbd 0x1a2258ec4510b55) (w 0x11fc2d54b1f95b6 0x27fa591c2a91643 0x28fc0068b258022 0x2c9e104820d0306)) (q (w 0x28fc00680110bc5 0x17ea51fc20d0412 0x1e34003800d0022 0x1d8c56d87528f1b) (w 0xbc44a14b298ef2 0x13c58282969657 0x84c55f4b2d91de 0x2cc6159867f165f))) (q (q (w 0xbd2526c1c71499 0x299c14a42f58816 0x299e0048005037e 0x103a599c4c312a1) (w 0x170c2db824f0fc6 0x102c159867f04c2 0x16aa207ca4b0c66 0x1efc0af811d125a)) (q (w 0x9842db828f081e 0x1a5c20582b30cfe 0x2cd65258633154e 0x18404583630d09) (w 0xa4c3df88770c16 0x29645748b35113e 0x2b14002800914ce 0x84c1608a4d0d22)))) (q (q (q (w 0xd8e159867f154e 0x57c1cd84550241 0x141404d809100ba 0x2bc298853503fe) (w 0x2a640d6819f0026 0x227c14981c504f2 0x1efe5258ac5052a 0x2cd404d810902bd)) (q (w 0x67c538853503fe 0x292c159867f035a 0x297420f840e90ef 0x2ba434b87bf10ee) (w 0x19fc55382c10426 0x163a1b1c3630566 0xd8e10983630a0e 0x15da207c8d50d0d))) (q (q (w 0xbbc266831f07ea 0xc8c0878a5f0026 0x16ac0e2847d0892 0x290c1278a6f113e) (w 0xb041098ac5035a 0x6cc551432382ae 0x93c13c8a710d12 0x21041ce85ab0d0a)) (q (w 0x13e428283230a6a 0x1a4429185c10b7a 0xd8c5278ae9149a 0x2cc41098a4b0582) (w 0x14ca20fc2b30cfe 0xd8c20f89931082 0x19fc10985231662 0x2c4087441f8566)))))) (q (q (q (q (q (w 0x290c537889f038a 0x148c4208535035a 0x94048458f958a 0x9e40cf81ff0fe2) (w 0x163c2d587df049e 0x2ba4073821307e2 0xb040ae8a4b083e 0xacc33f836302ae)) (q (w 0xa5405880e486c7 0xb041b181bf14ce 0xacc33f841f1496 0xd8e159867f165e) (w 0x2c45288a77165d 0x3ec52a43f18166 0x2afa20fc6f70dda 0xea2c7c2131496))) (q (q (w 0x3ec376432d865a 0x1bbc32f8067100a 0x56c0a786e90c26 0x1a7c072886d02b2) (w 0x2fc55883f114a2 0x3961b182bb0426 0x29421f8c58f14a1 0x2474552458f8542)) (q (w 0x11fc2d583d50aba 0x14d41aa8ac51512 0x175c37743d58a62 0x1bf429a837b07aa) (w 0x163c41e8a9b035a 0x7ec0ff81c70052 0x16dc0bc8177031a 0x3941098ac50b86)))) (q (q (q (w 0xaec1f8863b14a2 0x57a1eac00906c6 0x16ac44f847f023a 0x25422c7c24f0a6a) (w 0x43c44f45d78b6e 0x55c13c80050006 0x163c26185d7154e 0x98431d81ff00ee)) (q (w 0x299c54d82790dfa 0x20f41f88213158a 0xaec52883d513c6 0xb8c191407786c6) (w 0x2c8429a432389b6 0x163e41e82130646 0x1bbc32f82bb083d 0x2a34309441f8576))) (q (q (w 0x163c377841f02a6 0x64401381fd038e 0x1bf431d80e500ee 0x299c54d8279049e) (w 0x20f41f88213158a 0xaec52883d513c6 0x274429e407786c6 0xdca402cac50a6a)) (q (w 0x136c29382e3068a 0x201408b48778006 0x21cc2c788770a6a 0x7f40c8802f038e) (w 0x1dc374808b03fe 0x299c54d8279049e 0x241ea89e3107a 0xd8c15d8213158a))))) (q (q (q (q (w 0x1de1f88a5101ca 0x45e1cf839d02bd 0x28202fc35900bd 0x2b342c2435980fe) (w 0x57c19185750dd6 0x130c196805f06b2 0x16dc08b85350a66 0x1bf413083f101ca)) (q (w 0x84c562801104de 0x6fc03b81c51532 0xaec52889e3107a 0x2ccc37740e586c6) (w 0x1bf40728157100a 0x20f4127826f04c2 0x2b142db89e30022 0xaec1f8863b0426))) (q (q (w 0x2a6400981bf06c6 0x39603b8a51038a 0x42441e82750f7d 0x6fc109829f02ae) (w 0x1dc52881c51532 0x14d40d68b2e8647 0x84c0728323022e 0x65a072ca5107e2)) (q (w 0x2440ff8aed096a 0xcb603b821302ba 0x4413789510df9 0xaec2db8261035a) (w 0xcb43778b2f0986 0x18ec5288213158a 0xaec03b8a9907e2 0x29e40cb432d86c6)))) (q (q (q (w 0x2442d581ff033e 0xa8420f815d08fe 0x84c1968535157e 0x29440e28a99037e) (w 0xaec07286e900ee 0x9bc3df40e586c6 0x424191883d0022 0x2a64072829f02ae)) (q (w 0x84c56281c5037e 0xa52072c07714a2 0x2382191ca51009e 0xa7c1918a990212) (w 0x84c0fe807714a2 0x14d436d89de8213 0x238214fc213022e 0x3940fe8a51009e))) (q (q (w 0x132c58343238426 0x26c29a832d13be 0x42414f83230122 0x84c07281fb03fa) (w 0x39603b83f114a2 0x14d44f281a313c5 0xaec03a809b1532 0x7f40fd807706c6)) (q (w 0x84c52880e5038e 0x7f459681fa80eb 0x294407281c70426 0x45c43889e2853f) (w 0xa7c54c809113ca 0x7ec0fe810900ea 0xfc403b80e5038e 0xd8c15d821314a2))))))) (q (q (q (q (q (q (w 0xa7414d8a4280eb 0x14cc1b584ee80ef 0x42603a897481cb 0x266214fc4fb1325) (w 0x25aa191c507102e 0x14087432d8802 0x5ba1eac09106c7 0x126c003800d0022)) (q (w 0x107e008816887e3 0x1512265c2091349 0xaec32f4585890e 0xaec376458f8cae) (w 0x23ec1bc47bf8d12 0x83416348058116 0x43a43bc27510e3 0x23ee4f2829500ae))) (q (q (w 0x1a1248ec0cb15b5 0x25e24a8c6e90576 0x1ea24b5c29113ca 0x25d45288a9d037e) (w 0x1a3c15d86f492f3 0x1a1c065832c93a3 0xcb6319867d0d2e 0x1bda4f1c1c714b1)) (q (w 0x11d2527c6910576 0x13243484a6795be 0x29de2008b1e8993 0x2aaa3f1c5b70fc5) (w 0xcb44a84a7982fa 0x15c42b989d1046a 0xd441ab85ab0ad2 0xb8c17482df06aa)))) (q (q (q (w 0xcb64ba80750a16 0x15cc4e888190d0d 0xcb42d488170ae2 0x29740bb8acf0d2e) (w 0xb141608a4d14f2 0x16dc4ba80751552 0x18cc13082b30cfe 0x297c2d5432d9496)) (q (w 0xcc2b443558a9e 0x2292019ca8f14ca 0x1d41508a8f0aaa 0xcb4159867f15ce) (w 0x15d4207454f92ea 0x16dc135854f0d1e 0x2a3c2aa86970cfa 0xcb457380750542))) (q (q (w 0x25d4159867f038e 0x153c4ec87d6881f 0x2a3c2aa86970b6e 0x2a9c0e38ae70542) (w 0x19fc207863302b6 0x25d403a832d0566 0x15d43f486868a9f 0x2a9c1c786970b86)) (q (w 0x182c207863302b6 0xacc33f8abf0422 0x25d403a8aa9065a 0x103c56b89d0881f) (w 0x157c34a854f04ae 0x16f40e38a8f0aaa 0x2a7415080750cfa 0x19fc55f820d15ce))))) (q (q (q (q (w 0x95e4ba832d0566 0x1a843df85751585 0x121411285bd0a8a 0x16ac08e88fb09ee) (w 0x1d44a58a8f052a 0xa8414882310d2a 0x2afc1068ae7153a 0x25d419682b30cfe)) (q (w 0x103a12bc257081f 0x95c2b28a8f038e 0x2afc573820d153a 0x19fc4ba80750542) (w 0x299203ac32d0566 0x182a12bc03303be 0x45c29a432d840e 0x103e10e8916822f))) (q (q (w 0x16422a7c2f70d09 0xa4a2d1c5a308fa 0x289431947d78546 0x18ca3f4c64708ca) (w 0x1c30148198296 0x22963c18011001a 0x245e008800702d5 0x4400680070d4d)) (q (w 0x14141d549518e8a 0xa1a4e8c5310a6a 0x121c49049d98566 0x27e435349218a32) (w 0xdc42f288010316 0x1a7c2b5856f0bc6 0x196c398856d0a32 0x3c169800909f6)))) (q (q (q (w 0x16a436582d50026 0x147428c878e8d97 0x7c15986c693f3 0x293607c8668944b) (w 0x1f9252ec12f056e 0x14640f54a8d8566 0x1d24579875a9533 0x2a6e06e856f0ed2)) (q (w 0x1c1c38280450c79 0x6cc0dd82950e26 0x7c5168a9b1532 0x4745788109012a) (w 0xbbc18e88af027e 0x106c2d580dd07ae 0x15ac2b783f7082e 0x141432d85290b22))) (q (q (w 0x1b2c2d4849f09f6 0x8641108203107a 0x121c2474045858e 0x178c1158a268d97) (w 0xa44407856d0d9a 0x5ac47a88a50b26 0x440068007147a 0x15941f887290306)) (q (w 0x1142aa84a10ab6 0x11616382190266 0x262a099c2b31435 0x23d4452823d1436) (w 0xfc414c816902d6 0x8ac2cb82b30306 0xaa415082ab148a 0x286e032886e915f)))))) (q (q (q (q (q (w 0x1c513c2c31589 0x2a6602282ab0552 0x28f44578a270019 0xaac15486cd0ad6) (w 0x115a513ca99008a 0x207c2c8852f08f6 0xbac176849d093e 0xaac51380110942)) (q (w 0x11ee02282a9055a 0x6c40cc808d13ed 0x2a544e8815f006e 0x2e20ccc00b000a) (w 0x6640a389a30222 0x105c17783db07a2 0x14142c8887b0902 0x14c429a82370b42))) (q (q (w 0xa842b5856f0ada 0x134c0bd82a9055a 0x4c23d821d008a 0x164421089d08333) (w 0x10862d0893e87b7 0x114156815f07b6 0xf6e23d84d3043a 0x179440580d70081)) (q (w 0x2400788010d3e 0x16442b783f7082e 0x14d41ca85310b42 0xaac04a815f07b6) (w 0x874022817b055a 0x11ec269856b0332 0xfcc1bc43db81ba 0x5cc08a80890276)))) (q (q (q (w 0xc04185ce87e7 0x2bfc09d408387e6 0x20c1a2805706d6 0x6ec28c84e480af) (w 0xb8402b40838b36 0x15b42c8856f0846 0xe541cd85310b42 0x2a5415682a10a6a)) (q (w 0x134c1ed81430332 0x15e23d821d008a 0x6662c8887b13a1 0x1b8a1edc59b050d) (w 0x22221f9c2b30572 0x10840cc44238b2e 0x134c10e804500ae 0x1084022405788f6))) (q (q (w 0x1d6a0ccc47b09a6 0x193c07c856f127a 0xab4150870f0ce2 0x2540848159152a) (w 0x8742698057028e 0x108602282ab08f6 0x1d4419a84430d49 0x1912444c56f127a)) (q (w 0x268e323865309d2 0x15bc49e88890ccd 0x1de458a87529113 0x22262b789a31112) (w 0x237c321886308f1 0x22243a187410cca 0x1932431c0dd0af2 0x15e443188b5127a))))) (q (q (w 0x22260828a4c90c7 0x13a4381486390c6 0x1c4c38687070e0a 0x14d408b837b10c6) (w 0x15b42c8856f07ee 0x5642b582ad0542 0x15c0a380950212 0xaac23d821d09a6)) (w 0x15e0cc8421008a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,118209916428351),(15,95663820357678),(25,74962330121231250302075052),(32,4243174525351855054870),(34,136905372434616),(36,329429224696597639594661628985422627602575),(37,614091408168631960482851913922),(43,136905372729528),(47,1067447680156934282),(58,10603716638),(59,8412566580757278351528),(61,136123914015001898205888760669593382567946),(62,132506923376839),(65,486447588594638895),(73,4178656753193337445729113929236614),(74,1121528809910419486),(100,8929070911222122234002),(108,134153036505261),(109,121502545150015),(110,1835103),(111,129205167038618),(114,72846488553454369823391887),(115,117658348617879),(117,1062978719843991756),(132,16174530623),(136,102265185861787),(137,8412728724089973891266),(153,4501487472134567903279),(158,136355885252787),(160,1117025764669882573),(176,80273610948643),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(184,11677679679),(185,873791246241448070),(186,873797843311214726),(193,107214464712872),(196,4464607518428148195369),(201,95668787273862),(202,126455515512999),(203,126455112851590),(213,74055672631994578025996458),(228,1062978716488294539),(230,837765199746654346),(231,1053944579064430763),(232,1053937981860438154),(233,1053944578930204810),(234,1053944579064422538),(250,11879637135),(271,132506990485703),(275,16616688732438838669006218255830958086),(278,11289920815357093109778),(281,9003105586046356021395),(282,69521130771167260737863874),(283,133053390684339),(284,133052988022930),(285,133053390676114),(286,132502896591014),(296,16711909557),(297,11678195775),(299,74962330121231250302075057),(312,86869673861150),(335,132506923532475),(343,128651115585590),(344,123156980039743),(345,516155),(346,7600761199081552486428),(347,50031738740750),(351,134156257796273),(365,6309281903255759478798),(377,132506990485680),(378,4464634536725028732953),(380,133053592002706),(381,8744783628215627874498),(382,132506990542993),(390,1035945575865450695),(391,963883583378350214),(392,596757225119620152176533700742),(393,1121520017039089872),(401,9150675064173530349741),(403,313095504809186272934324138565507451306119),(405,537330963343554408828233695367),(406,5829819707764255350814),(409,8929066403223441719442),(411,391845605254864921),(413,3579078218551902052378),(416,128656686547147),(417,113263389532298),(418,128656552321162),(426,9150675047680855924891),(428,62871780364736984255660168),(430,4722803383716654219293),(433,711654513434509447),(436,35365323348697714247786518),(446,1089973925570625682),(447,132506923507913),(456,3357663239872641736721),(459,1058459725644046478),(466,8892357587952331268290),(467,72846193301957052991029393),(472,4464621029226963197977),(477,12470404365078758055954),(479,133055269994707),(480,121510397894802),(481,133055135768722),(490,62265509583927458401476746),(493,3947882487940049616922),(496,510079054068609174386283765802),(504,124806650757288),(505,12482764847),(519,1085497267669557417),(520,8412692696941886718105),(523,9187505488733100589209),(524,134156593750204),(525,9187505493132019597506),(526,1026942225639678146),(527,564559297457987292910505246854),(529,4243030393119402549274),(532,133605428265141),(537,1085491219147604103),(538,1085495067505434827),(549,8412728729037172129949),(551,1058459725644292241),(554,1026942224498704541),(557,436896997308817433),(558,62128917282895),(559,21270102386402460536704071311141961794),(560,517964540790104138),(564,391847254522273806),(567,963137299094567713750344916998),(568,1058460275534569670),(573,136905372401832),(580,8929309628392195866825),(581,194621209395299),(582,133606502006965),(583,486447590205251631),(584,1859799),(585,16242262243),(586,125903880405126),(594,8412710712440109154446),(606,133056142303399),(611,2454431560583041301546289728946210),(612,1053929179525505054),(613,102816686661805),(619,1117024664621465768),(620,1080992019110232232),(621,1117020816129196200),(622,1117024664621220008),(634,1058448728716075162),(639,1085496717980573866),(645,1080994218401956012),(656,117572168528153037779877934),(670,8892357580805304344770),(671,134156190711981),(676,1089973925906169995),(678,8744810635517526139046),(679,7600770183740147687454),(683,1085496717980852429),(684,1675405039931916340),(688,1080994218401956011),(692,1117027414004367540),(706,4501523526773063172146),(711,86871888093212),(721,9187523507530797392056),(735,9150548918297141125175),(742,14351864145614343323654),(743,8486466158039661658246),(744,14942159955973048975366),(745,596757225045801650684908077250),(746,15089887040847405711394),(747,4464580493529500287001),(748,96768768458795),(749,102816686686381),(750,11326598117525976858630),(751,711649014735487006),(752,2028448957264014187361744988487686),(753,1035908187906162790),(754,1089951383434608754),(755,15052993570294320398402),(756,1080944184179867760),(757,1103485275349622938),(758,3210012722792375926809),(759,576514084456497177),(761,702641815480746012),(762,596758131887771846590951170242),(763,36874525164759745867014173),(765,1116972981198831736),(766,123706735583278),(767,1058448728715903115),(769,1053922586415644778),(770,15705358563),(775,2040035),(795,684627416971264024),(813,130307833077937),(828,47832447049754),(844,123615100291544634567647238),(845,129207381745837),(847,80273610948662),(848,16242229475),(850,414381198463688735),(851,927821796849270862),(853,963869287847886934),(854,554643081245540164553937305622),(855,8264825944947636494359),(856,396364600662482975),(858,4243165518152532975642),(860,136903963140277),(861,936862535503929483),(863,222109000089699),(865,102816485294234),(869,4243237584543737667631),(870,98967590600758),(874,129757473317052),(876,224308023345251),(877,1049465718582927530),(916,1026919683100868776),(966,1116991675178483832),(977,8264925050529462878257),(978,508960089509019718),(979,126457662546031),(980,1089974476467503274),(981,113813011112078),(982,131956831797359),(983,33247747651866065744683025),(984,4058747620858488348719),(985,9150621011629736509529),(986,3468397747512306556950),(987,9150666047626010296409),(988,6420237140058287759494),(989,129757137559709),(990,8264979067335235330075),(991,10603937855),(992,1035930175721955355),(993,8855473062466563088465),(994,8855148803293056737310),(995,8486150848330982481935),(996,4722915984153504366654),(997,15839617219),(998,1058449279075868826),(999,1058448728514674830),(1000,33249260347934903160397866),(1001,5755775996604178489369),(1002,1080949679992873053),(1003,102816485359770),(1004,508960090515767313),(1005,15704998011),(1006,131956831281259),(1007,1085491220020134095),(1008,517963990832963654),(1009,1049405239536902200),(1010,3947882487389555646478),(1011,460566288716981280709896552462),(1012,10201325592),(1013,8965991420966902775942),(1014,932354531118497878),(1015,1040440927142142094),(1016,96768768655499),(1017,3468267139272943017998),(1018,436879402505281550),(1019,134153036472491),(1020,16375980203),(1021,132506923630800),(1022,132506923581642),(1023,102816753746073),(1024,963850593868234838),(1025,36876185524866912287842330),(1026,932356185352691847),(1027,14362591327),(1028,64987400652645378418655366),(1029,80273610948698),(1030,1008886590141939808),(1031,837749804301860922),(1032,1053937981860438171),(1033,1026944424931295426),(1034,16376365243),(1035,9150688575525389566132),(1036,123705258917912),(1037,4340945734234271566198495974178830),(1038,614085965197944030676166000662),(1039,1876188),(1040,963857192078991494),(1041,1117015867252219958),(1042,7896057741189812011054),(1043,932341891634380959),(1044,14315123807345938333762),(1045,12550815898),(1046,1876156),(1047,842260551895662682),(1048,1058448728581857446),(1049,788217356300238987),(1050,842269348257251467),(1051,1103452285570973752),(1052,1062978718233223343),(1053,932341340804694166),(1054,132503769120943),(1055,1013431426219900982),(1056,8302030243596516327454),(1057,4722861937658837033022),(1058,1085491220087185486),(1059,1117015863494451230),(1060,136355549806721),(1061,136354475286582),(1062,62871780463815627174445190),(1063,1035945575462789254),(1064,131956831969391),(1065,265742617940377622),(1066,1085489020191482032),(1067,1080992564033478686),(1068,1053955573106466846),(1069,136350046027871),(1070,1035924132972314758),(1071,1035945575864721494),(1072,8633787858466026315806),(1074,8634085096041432768608),(1075,1008892084880662555),(1076,1117019166458519654),(1077,842269899086880907),(1078,932347939015483531),(1079,4058499894839288782862),(1080,103366442475689),(1081,74962293209726508034556072),(1082,131957099716711),(1083,136901815558313),(1084,8486340030308973068315),(1085,132505715417264),(1086,131957100232815),(1087,134155184021683),(1088,1053965469784858720),(1089,1080987070167130256),(1090,136351858401432),(1091,4722911482202070384665),(1092,85765866643483),(1093,8707908161061572706400),(1094,134156593750236),(1095,16710811702),(1096,118761685803158),(1097,126449877377063),(1098,4722911482202741465113),(1099,968387732895285383),(1100,5276264235128024588330),(1101,7651246166),(1102,4464621029226829250616),(1103,102816753819802),(1104,932336942758183047),(1105,752161617823416390),(1106,1053941280395296874),(1107,4340792216068984735397028978540558),(1108,2028404384168011861222355525255174),(1109,8892375592454631850127),(1110,9150593954294085918775),(1111,596744226879293693917184024631),(1112,85221748457502),(1113,4501523521823851372599),(1114,8053899350),(1115,16711041110),(1116,8053997654),(1117,56826413405905891104096402),(1118,7651115062),(1119,1085497268072218825),(1120,36876480744838482845556778),(1121,132506722107567),(1122,936862532081139847),(1123,4464503913093844484121),(1124,8633913992245169733770),(1125,806178421918326806),(1126,752135226389880854),(1127,7969961829222340280455),(1128,9150422825756194070571),(1129,936862535503962271),(1130,4722911482202070376473),(1131,51385177144316807770071070),(1132,1085485721589465289),(1133,409875398537764893),(1134,33249260347934903093248014),(1136,12550750362),(1137,87421510336535),(1138,1117027414004408500),(1139,8892389114799325806786),(1140,3800457151388492054542),(1141,129207784136843),(1142,72846488503903778604712080),(1143,129207784038539),(1144,33249260347934903160397838),(1145,74962293209726508034818248),(1146,132506923581610),(1147,3800308533151081578543),(1148,4243030392569445408806),(1149,7490224873471770607772),(1150,1103448986633388082),(1151,544999333096251417),(1152,1058448728581857422),(1153,12550815914),(1154,16376365117),(1155,14764908605),(1156,8412728726839155589314),(1157,252231819058208793),(1158,544965794837291033),(1159,4243030392569445408790),(1160,15839494325),(1161,103915594293390),(1162,96218677321870),(1163,68915929865476964667949194),(1164,3948017612972643049501),(1165,4501487493027436552234),(1166,4243161012903638130713),(1167,33248374904215516744073233),(1168,4243233079294842822703),(1169,4501528034769327579191),(1170,833200019615399958),(1171,1058442130840731787),(1172,932356186829086879),(1173,1085491219147604166),(1174,1103452285570842680),(1175,102815948423322),(1176,15839469781),(1177,963856087936098331),(1178,50031738740758),(1179,391843957598208031),(1180,783705503623798799),(1181,131949650640955),(1182,391847254522282009),(1183,132506990739625),(1184,423370802646433814),(1185,436897548205604886),(1186,74962293182703809416765640),(1187,1040440927074992270),(1188,576519582283063358),(1189,134702725243050),(1190,355818457503318033),(1191,423370802646458390),(1192,927840490828922958),(1193,4464621029226963206169),(1194,1085463728604979342),(1195,36875595084923220812709919),(1196,64987400589595533726965899),(1197,3468343704314898989073),(1198,3468267139272943026201),(1199,8634008580482332352650),(1200,131953073193023),(1201,132502896558222),(1202,4722911471757179977753),(1203,117659421818943),(1204,117658415267926),(1205,1121499673859096746),(1206,47832447049742),(1207,72846451646456524242059458),(1208,118209177911342),(1209,136905507045564),(1210,11678236735),(1211,544997684231815238),(1212,8929070907372690718783),(1213,1058470171206344843),(1214,1053956675907190982),(1215,72846488287688108356124764),(1216,3468402267055859392541),(1217,968370137823658119),(1218,1099010266179010764),(1219,936862535235526815),(1220,833236307928842344),(1221,810743601982406702),(1222,62128917250127),(1223,133606502310101),(1224,3357699268669660700697),(1225,15839494331),(1226,391847256132935694),(1227,134156325191853),(1228,134156593365165),(1229,1121498023719174190),(1230,3468402267056396263453),(1231,614092012594657280801826685106),(1232,8634008583232654786698),(1234,102816686669997),(1235,409875398806396959),(1236,7158129430352400441490),(1237,576514084523597841),(1238,8634044614779057307849),(1239,1094478076094881962),(1240,71032804572534009650282690),(1241,8670987639222433071242),(1242,4722884457307113766974),(1243,113813011087375),(1244,3468397730467862986766),(1245,396364601467985990),(1246,85217990074399),(1247,1085496718383251629),(1248,132506923532469),(1249,103366643630131),(1250,8670987641421523443850),(1251,1062978719844114637),(1252,4722875442960161013777),(1253,4722884455657577889854),(1254,132506990731433),(1255,1094477525197996179),(1257,1008927826257715356),(1258,806211411226935378),(1259,914326942295179403),(1260,549472143847800858),(1261,53332287078425),(1262,932341891634348177),(1263,128108541042822),(1264,1040428282691272873),(1265,8670843516337842946223),(1266,103366643761299),(1267,15772459214),(1268,101716369547318),(1269,409861653031788558),(1270,101716503814207),(1271,134706416214162),(1272,1049399193229869094),(1273,6309335972843526832202),(1274,873796744135131270),(1276,128658296397871),(1277,783679667718053917),(1278,134702792351920),(1279,7158124910807975280774),(1280,113812541137055),(1281,4501523517975896342554),(1282,968361341193633882),(1283,8634085135073625366571),(1284,62871780211578860045393958),(1285,896276805899272230),(1286,1099001468609331356),(1287,6862837375892594237487),(1288,8855446083207178027152),(1289,6530642832140206948390),(1290,4058752127206894788655),(1291,132503702012077),(1292,4243246591743059877926),(1293,4058499894839288782865),(1294,117657945956491),(1295,1035951066040360999),(1296,69823878811473872481214658),(1297,1049465171377447046),(1298,102266259095598),(1300,1121528814205788361),(1301,129207784546474),(1302,927828394320977935),(1303,8855364976075170578495),(1304,4665484109443757495728421985124487),(1305,10603716655),(1306,3468343704315972804630),(1307,3210012722242284470297),(1308,8855274911783164182555),(1309,1089968428347703312),(1310,8929034874177625145458),(1311,8486529193589360418918),(1312,68915929865480813361356946),(1313,8412526042313250930856),(1314,837768498281513018),(1315,8412526040113757700186),(1316,12482986047),(1317,12416393279),(1319,128653464518719),(1320,12483543103),(1321,36876480686282890522845210),(1322,32342344752912631104512026),(1323,846779545692659851),(1324,7158183480145401471146),(1325,7158183480145401471149),(1326,5755807523451173068814),(1327,133055739748507),(1328,810742502202261534),(1329,1117025764266959021),(1330,1117025764334076084),(1331,614085967227338116650052075612),(1332,463042471359269038271310643263),(1333,7158151948349799022735),(1334,1035891143395270710),(1335,102816753819818),(1336,101716571013289),(1337,34760196392146287500435482),(1338,1089973926241869994),(1339,47757034504805478029271062),(1340,1080992566047350965),(1341,1080977166776803345),(1342,3800466176732373311510),(1343,8264857502583775559738),(1344,508960090112909329),(1345,9150287705671201398812),(1346,1116976276981891161),(1347,95667175809040),(1348,72846340947976033335263408),(1349,436897547668676625),(1350,481917598943272974),(1351,1099010266178748588),(1352,8264979100320718872634),(1353,702614874425614390),(1354,132506923630768),(1355,73753330280427306270163115),(1359,1058470170803527855),(1360,614092012926716688527108096178),(1361,36876296268389995665547306),(1363,123155906297919),(1364,131951999451199),(1366,9003105606939358675090),(1367,1040428282691043463),(1368,96768768532615),(1369,8892141388779454971934),(1370,8707890138418337300668),(1371,8265100726655300206736),(1372,1013431425616298014),(1373,70729023428980979902275750),(1374,1053944579802652841),(1375,12550865072),(1376,133051511169054),(1378,16175112368),(1379,96768768688143),(1380,1085466478122352670),(1381,70729060363004822636822699),(1382,1116976276444995638),(1383,136901748457641),(1384,72846193360509896266252482),(1385,74959009283906837427200087),(1386,1008923974476701785),(1388,1117015863091470423),(1389,517963990832963606),(1390,5829855740962542395422),(1391,1117015867252736089),(1392,3579091738697908314141),(1393,8634085116382599127127),(1394,8929233021562488823895),(1395,12349464749),(1397,127004197142558),(1398,128104850071694),(1399,4746653364357731243776642494054534),(1402,70730536080009972552138919),(1403,52896666536813259746492494),(1404,58639839069350577686372486),(1405,132503232192566),(1406,136126905203972540194209550650157849239558),(1408,544988887534731344),(1409,576514084792131672),(1410,15235178663),(1411,1116995523737657496),(1412,128656552321179),(1413,1116996073493471384),(1414,69521130766643865874161798),(1415,7158129430351393734795),(1416,15637995687),(1417,86867861291024),(1419,8707921672960638042284),(1420,8265069165717538734161),(1421,7637740263321761865758),(1422,134155519623325),(1425,134155519795381),(1426,4624869764775942602002249773301894),(1427,1026919682966675598),(1428,8929233055646141317142),(1429,896269658066968598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577934,get4 s2577934 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577934 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14d42d084810b21 0x87426980570a62 0x2912022c04508f6 0x121c148899b091e) (w 0x178c0b588af047a 0x1b340c18a3d02d2 0x1ca40088007114a 0x13e427d8507001a)) (q (w 0x11413a826f093e 0x14c202bc56d0ad6 0x16342c48057057e 0x62c47c4045808a) (w 0xa842d440578572 0x6665628a42822f 0x8f606583ff15b5 0xafe322890b0dd5))) (q (q (w 0x108606b80c50c89 0x11ee37181bb0ded 0x2592240c5c908ed 0x3743bc86530b92) (w 0x134e3658766891f 0x3400880071019 0x163615988f889d3 0xc01381d303f9)) (q (w 0x3f4082865690c7 0x118c2328684915f 0x23e607d866091bf 0x1c124b2c863032d) (w 0x266e31e867f018e 0x108431d80c70dd5 0x274615981ea9347 0x13a200ac00d0029)))) (q (q (q (w 0x1c2f144e98ee2 0x1dc63bf800d0022 0x28f24fbc5c90b89 0x62c4374a278022) (w 0x1c3433f8a3d80ca 0x1944f54a4d8c2a 0x274603289d09533 0x2a6e37e818b0f29)) (q (w 0x274628c81bb13a1 0x257254ec39f0a69 0xacc1424aa581f2 0x2aae0c588c6850b) (w 0xacc053822904bd 0x248e1da8922814f 0x1fea561c2b30b89 0x144c4784ad78a7a))) (q (q (w 0x2bc61ec842495d3 0xd9617b851b06c9 0x4b217ec4fb05f9 0x7fa579c2b31346) (w 0x1943434aff831a 0x2c7e2ca8750962b 0x2c8613482650ba9 0x1202596c1050ea1)) (q (w 0x6444004b2f8886 0x83c10586aa9663 0x13f419e84f29667 0x2cde07b883a966b) (w 0x4bc14380610bb1 0x9cc35545d98566 0x2cee3fa86449673 0x2cf60c78abb13c1))))) (q (q (q (q (w 0xafa59fc18503f5 0x8ac163814f04c2 0xafe38286eb0ebe 0x3743b08adf1601) (w 0x4fc3334b418ea6 0x2d1649982849687 0x201c1598b2d0259 0x90c41e4b479346)) (q (w 0x133c54a4b49848a 0x2d362ce87509697 0x17625a7c53d0a69 0x2d4607c80dd169a) (w 0x2cfa5a9c02713bd 0x44c2414b3f8366 0x2d5e2cb8ac296ab 0x1aaa5acc5150eb1))) (q (q (w 0xfc2e64b5b8a0e 0x253c09780cd01a6 0x2a2201fc0f90566 0xacc21144d189a2) (w 0x165c1158b448847 0x2d762ad85aa968b 0x1f625afc22b0509 0x1d740a78b6195be)) (q (w 0x374108861d0426 0xd743a84b638ea6 0x3743b085c716cb 0x2d9e3ae8753071e) (w 0x199a597cb2f0ea1 0x84430e8b6316ce 0x28441ba4b638426 0x56c5794a118f56)))) (q (q (q (w 0x199c5b3c0f9100e 0x2d8e3438b6302ae 0x1d8409f8b2f0ccd 0x18743a9838f01ba) (w 0x52c109875d0422 0x2bca5b1c70516c6 0x2a5455e4b69965a 0x53c5b44b6b835a)) (q (w 0x2bca5b4c0dd0e0a 0x2db615482c704da 0x2da4333829916a1 0x2d6a5a8c70516c6) (w 0x11bc4144b5b96d6 0x3340698447025e 0x4b424084070806 0x56430e838f1602))) (q (q (w 0x1aa43aa871b04f2 0x1d4c06e86eb0566 0x1912201c0f90ec2 0x1d74201827312ba) (w 0x1bac15985ad16b6 0x2da433380f916da 0x2d44163870501ba 0x93c2d5440396c6)) (q (w 0xaa4240c2c708df 0x14d41bd8b4096b7 0x169c446854d0346 0x50c2df8adf125a) (w 0x1aac3b087530b92 0x2da63758b5b0556 0x51c0a18b610c39 0x2da43ae875301ba)))))) (q (q (q (q (q (w 0x2d865b184030d0e 0x2dac3ae838f165d 0x50c30e866704f2 0x2d841638147027e) (w 0x1d4c201868716b6 0x100e5b1876101ba 0x3e4597c2b312b9 0x191459786ea96b7)) (q (w 0x55c33380f902b6 0x201c38286870806 0x299a201c4030296 0x1d4c2e480dd087a) (w 0x141c4bf4b2f8ec2 0x27243ae497f887a 0x564355861d12fe 0xb1c597826d04e6))) (q (q (w 0x100c21e8b6316a2 0x1d843a985c901ba 0x1a1c0a18a6692ff 0x3743a985c912fe) (w 0x25fe201843d0ec2 0xacc343880712b9 0x56c0a586450dd6 0x25fc22887051266)) (q (w 0x2a9432244038806 0x27264e4861c92ff 0x83410482510d55 0x176606e85d884a3) (w 0x299e2cb856b0ebd 0x199c07c82990bb2 0x100c1288705055a 0xafc33345d98d0e)))) (q (q (q (w 0x2d7413b8af301f2 0x94434385d9058e 0x94620180dd0e0a 0x51c30e838f16c9) (w 0x1d742e582ad0cce 0x15b43ac42bf808a 0x1143ae850f0bb3 0x1d742e582b30b8a)) (q (w 0x2d743af8597008a 0x3743a98251057e 0x1a1a128c7050806 0x9440ab866716ce) (w 0x946128814b0e0a 0x201c21e82111391 0x1d4c022875d0b96 0xd2c18b8828857f))) (q (q (w 0x11d423b83cd007e 0x199c07c81190236 0x1d5438d8299055a 0x201c21e86eb0d52) (w 0x1d4c022875d0b96 0x1c1420182510d0e 0xb1c13b8b46807f 0x100c38282bf007e)) (q (w 0x25fa01fc2510d0e 0xfc228866702b6 0x1c141598687100e 0x272201fc2510dd6) (w 0x3743a985cb028e 0xfc0a580450eba 0xfe2018251087a 0x29e11480a70509))))) (q (q (q (q (w 0x14cc43d835705dd 0x46e15985f68233 0xa0a0c3c18704b1 0xafe11582518566) (w 0x61a1a5c2211539 0x57430e418784d2 0xf3609f893284d3 0x89c00086d90311)) (q (w 0x2a543ae41898452 0x11542668ad6844f 0x1cfc27d85ad08a6 0x146428f875d0eb6) (w 0x8a638e87570a26 0x814201c1470c39 0x49400d86870312 0x147435487550e36))) (q (q (w 0x50c34342058086 0xb1c156866701f2 0x974130826b0c8a 0x7bc101820508a7) (w 0x1474159828703d2 0x131411342058316 0x7b425482030986 0x8628e801b0042)) (q (w 0x1d740f682031529 0x12ac26184c5003a 0x2c842fc848b094e 0x6d40c4802104ba) (w 0x1c6c3ad82050372 0x147415986a90eaa 0xf34343401d8316 0x7bc1018453024a)))) (q (q (q (w 0xacc0dd83db03d2 0x99401088a8824b 0x96412f81b9036a 0x1d5438d8283030e) (w 0x860c582b30d52 0x1d6c010822b0039 0x14740c580a7024a 0x2d141568228803b)) (q (w 0x1bac38285710ebe 0x1d642e2803f0d9e 0x1bac38282b3003a 0x172406e803f0d9e) (w 0x1c145a687530ec2 0x862d282c6803b 0x144c06e8ac30e09 0x1d742e5803f0d9e))) (q (q (w 0x299c3a9801d008a 0x1d8200ec705003a 0x1712053c2b313ee 0x29c022875d0b96) (w 0x1b3c38282b30a3a 0x4963a980dd007e 0x73402884af06e5 0x115c59a8557067a)) (q (w 0x205c56b853d02fa 0x13ec2d685a907ba 0x8a43ae875b0e7e 0x144c28c851f0ae2) (w 0xfc367871d0eae 0x1d64053801d0532 0x1c1406e8753024a 0x29e2ae85aa803b))))))) (q (q (q (q (q (q (w 0x2d3400e81250bb1 0x13ec299401d8e0a 0x61e4d18686824b 0x2ab208cc3d70231) (w 0x14d20c4c553016e 0x19409441b5873a 0x56c4d182690566 0x108a094c687165a)) (q (w 0x52c09441b98532 0x7401f86cf0e0a 0xfe1d183a6803b 0x2daa094c24b0b51) (w 0x93c09441cd841e 0x14cc1798ab48253 0x81621e845c83db 0xbba113c073056d))) (q (q (w 0x21d43c7422989aa 0x145c3a642698fba 0x177411642838f32 0xa1e033896c845b) (w 0x1a5a19ec06512d9 0xfb21b9c6fd0cf2 0x8b21d1c2cb059e 0x2aba055c1650156)) (q (w 0x21448a41658116 0xe9e17b87b0845b 0x1d2a1e6c08b0401 0x1bb21edc5170a1a) (w 0xe04315445393d6 0x1d1a254ca7b0c36 0x1dba257c51f0a3a 0xe0c3a045d987fa)))) (q (q (q (w 0x268c06586328bbb 0x3448b45f787c6 0xcf431046a98306 0x44006810e867b) (w 0x16542cc87988db3 0x13bc16a89b08eab 0xcf619e86ee8fbb 0x21d615282a309d1)) (q (w 0x2bf2454c51d11e1 0xee41e3834700de 0xc5c21b843913d6 0x3ec221847708ea) (w 0x110c58143b98b2a 0x4b421683e8886f 0x16643ba442d88ea 0x2c0e889e491e3))) (q (q (w 0x1e2451349178472 0x1d042cc87489267 0x147c289874a92ff 0x2726027810e9363) (w 0x27de33980fb0ed5 0x289e39486a9052d 0x111622384450bcd 0x125e24c84970afd)) (q (w 0x15fe3a880d70dd9 0x110423b83470871 0x1da42c9876c94cf 0xc1b147558eaa) (w 0x1c008801486c7 0x29ee1248728802b 0x1e6a552c1050dc5 0x26f414948d191a2))))) (q (q (q (q (w 0x2ab62ce8762937b 0x17ca157c2af0dd9 0x2abe00680070022 0x17a2579c51f0d09) (w 0x2bf600680070022 0x1a22581c4fb0d25 0x157c2444b218b3a 0xbbc28087dc965b)) (q (w 0x2de05b8292965f 0x10ea4abc1bb12ad 0xce62cc81030672 0x2cd60d481d70d51) (w 0x2d163af85930eb5 0x1ac25a3c2ab0645 0x1e6a358c3fd05ee 0x2afa5a6c797008a))) (q (q (w 0xaa41f84b518ffe 0x166c3cd4b618556 0x166c33f4b638e2a 0xaa43c64b658d22) (w 0x16643b74b678556 0x16643b34b698f36 0xcb43494b6b8f1e 0x2db607c894c865b)) (q (w 0x2dbe38881bb0f2d 0x2dc60bc817d0445 0x2dce38180730cfd 0x1c423f2c7e50cfd) (w 0x81c30d4a0f941e 0x165c34a461b8e96 0x19844f5870696eb 0x2c86590867e96ef)))) (q (q (q (w 0x2bce0f5812f15e5 0x18225bcc2db11c1 0x28e4103861501f2 0x2df646d867096f7) (w 0x240a5bfc6790d15 0x8641634b81844a 0x16542ce87129707 0x1c1c2cb876c970b)) (q (w 0x16543294b85970a 0x16743714b878c8e 0x31c2164b898dda 0x44523442d87fe) (w 0x2e2e27d89cc948f 0x1d3a57ec78515f9 0x200a5c6c6430816 0x41438a48038b32))) (q (q (w 0x1d945234b8f8ede 0x2e462058714948f 0xe0c317840b0c0d 0x2e4e23a8477171a) (w 0x525cac6a91205 0x19430a40158c4a 0x2e465c8863c8c4b 0x11a25cbc1070529)) (q (w 0x5f45a34b9980ca 0x2e6e27d8b16968f 0x14d25cecb470d42 0x11743ce4b9f896e) (w 0x2e0e1558b829743 0x2e8e2d482ad08ad 0x340c18007083d 0x36606c8a8e883f)))))) (q (q (q (q (q (w 0x1c4229fc2ab0a7d 0x205c29f493b9276 0x1c1a40bc2ab0a06 0x77c1114ba59522) (w 0x253c49a8668974f 0x2abe3368aae9753 0x1d725d5c8fb09ed 0x1d6a5d6c65107fe)) (q (w 0xffc3824ae395c6 0xffc3334baf8c7a 0xd3c5844bb18c62 0x17e0f1805e9613) (w 0xa220f1c08d1635 0x1dfc51f42898566 0xd962338364947f 0x2b82125c24b14f1))) (q (q (w 0x119419c446788b2 0x29e60228b468673 0x246a40bc17d102d 0xbac2fa491b8b32) (w 0x257615d895c8beb 0x21ca1d3c51b074d 0x5f41914873958a 0x248e2ca89228647)) (q (w 0x4ca52ec2b314b9 0xb9426841338b36 0x22a615c88a889a3 0xcb24abc59912ad) (w 0x2b141884ae196f6 0x160e2e485828623 0x7aa4f6c9ed12e9 0x128456b4b1b8a3e)))) (q (q (q (w 0x28d62358a3495af 0x97a020c4590081 0x164c2c24b478572 0x1f9603a87e48b0b) (w 0xee222fc49708bd 0xb7c2fa43b988b2 0x125e159890e88b3 0x1342231c4631005)) (q (w 0xacc4ab44d185ba 0x46656281188beb 0x2ada401c2bd1469 0x110c304490f85ca) (w 0x76c35449578c3e 0x2ade3948b94946b 0xd925bdc1d703a1 0x153c3474b9580d2))) (q (q (w 0x1db454c86748a9f 0x2a6651986950c5a 0x193a1d1c3a30e35 0x1d9a5d9c75b0802) (w 0x1a2a5dac66f01fa 0x1c225dbc6890082 0x1d2a5dcc70507fa 0x1d2e3d387910a36)) (q (w 0x1e9e3cc85150f25 0x1c325accb590eb5 0x19c25ddc70f0a2a 0x1da25dec66f0a2a) (w 0xdd25dfc7670a2a 0x81c3d74bc183e6 0x2f1628b87469787 0x3c16a808f06f1))))) (q (q (q (q (w 0x1a425e3c00905a6 0x204c2d647e78fce 0x2f2e0dd87ae9793 0x2f36386859d0ecd) (w 0x2f3e388850f0e19 0x2f463bb850f0ee5 0x7ea5e9c1b304a1 0x18c0004abb9576)) (q (w 0x2dd65ba867e97ab 0x254a5dccbb90e29 0x110c3b74bd784c2 0x30c0608bd497b3) (w 0x1c242cd87748183 0x2f5608287628187 0x1a225edc1851191 0xa145eec8af1112))) (q (q (w 0x2f8607e846297bf 0x1aa25f1c0691519 0x143c3ca4be5837e 0x1043234be78f3e) (w 0x1d342ca874097d3 0x1c0c3da874097d7 0x203c2ce880a97db 0x1aee02c86ba97df)) (q (w 0x2fc62f185150c05 0xbba113c2270d1d 0x7641914945928a 0x23ca5f9cb9b11ea) (w 0xdc417182eb06a2 0x7645cd4bf592fa 0x146c3814bf791ea 0x92443f4bf98e1a)))) (q (q (q (w 0xc7419080f490ff 0x2f165e2878e8643 0x1d225fdc53d06e1 0x2f165e285150a36) (w 0x1a422eec5dd0c3d 0xd0a5fec68f0a2a 0x118c3424bff86d6 0x11ac3a04c018d22)) (q (w 0x2f92235c8df0d12 0x237e0ff8201034a 0x2f963b384650d1d 0x300e34684650ec9) (w 0x30162ef84651015 0x301e3b584650d25 0x19ee36884650cf5 0x302632384650c65))) (q (q (w 0xcba605c8130905 0x1fc201ac4d7006a 0x119434a44d7830a 0xb541b84c0d8eda) (w 0x4c6024c0f85a6 0x104c4a24c05801e 0xe7420a8c11881a 0x127424f852e9827)) (q (w 0x16042aa8814893b 0x13642c84c158b6a 0x19f423286ec982f 0x1c1c232867e9833) (w 0x306e2ba880688cb 0x374135815b1811 0xb4c5fa4c099832 0x301a60ec0dd1826)))))))) (q (q (q (q (q (q (q (w 0x15d45f28c1d113a 0x201c24183f71812 0x216c06e846b1806 0x30160048c04913b) (w 0x201c06e83131139 0x16d441b8984913b 0x2f9426283931812 0x301c42d88070aea)) (q (w 0x11ac06e889d073a 0x12a1c9c8070ade 0xc4c241840d0826 0x2414128431381ba) (w 0x11942c0822b0aaa 0x16d427b81b3182a 0x302460c8c0d0b76 0x306c5f284c50d42))) (q (q (w 0xc4c1ce8c0710b6 0x201c6018c050726 0x235a2c0c46b01ba 0x108c2c68497024e) (w 0x13b414c8c1508ca 0x306460685a70b56 0x2f94262858106d6 0x301c42d8c091836)) (q (w 0x301418980dd073a 0x201c23583931806 0x306c5f284c5106e 0x301c2da885b1812) (w 0x201c1c98313073a 0x11ac06e8c03180a 0x61a093c8070ade 0x15cc40341878bee)))) (q (q (q (w 0x61c12e4127824e 0xe4e0f9808e8627 0x13da2c0c2190d51 0x26b21c9c97b0726) (w 0x49c06e8813089a 0x3014601846b100e 0x16d609380dd08fe 0x30146018813024d)) (q (w 0x26402445f781ba 0xddc09288f503e6 0x24242fb82e505fe 0x11ac06e839d0aae) (w 0x201c2488c051806 0x6cc5c084648093 0x62c474858d04b2 0x23ea2e1cc190b86))) (q (q (w 0x20de0e384f10b4a 0x8244ec0571831 0xa22010c4f114e2 0x8434481b3115e) (w 0x1fa401a80c5041a 0x22c03f849702b6 0x1194115889d0cf6 0x104c6048c190b76)) (q (w 0x114423582ff06ee 0x1242ba8be50bee 0x303440384910b6a 0x8609380dd10b6) (w 0x842e188370cf5 0xddc604806108a2 0x3742fb82ff06e2 0x1244606846b024e))))) (q (q (q (q (w 0x201c2ba8be50b6a 0x49c06e847f10b6 0x201c2b788070ae6 0x1aa2010c0dd0296) (w 0x135414987d7054a 0xb9c3fd8bf311ea 0x1260e2885c806b 0x3763c2873505dd)) (q (w 0x4ea093c0cb092d 0x13ba232c0e30112 0x3aa235c49b093e 0x842e245b589f6) (w 0xd061a783408b77 0x170e1ed85110f2d 0x2ea22e2c54d0a65 0x19c30f45f78042))) (q (q (w 0x2fb401087b50262 0x844c0467b8042 0x1fa601084748f6b 0x1d02403c0c51269) (w 0x215241bc7690a2e 0x118c3ba485586a6 0xd5c479485b8e86 0x170c3a4435386a6)) (q (w 0x8456143db87b6 0x11de01084768b87 0x843b18a8508e9 0x1d0c28b877488eb) (w 0x4b6010812c913b 0x274a46bc4fb05e5 0x844a048e985c6 0x1dbc2e3876a920b)))) (q (q (q (w 0x1d0c2e4874e9283 0x13a42e4878c9303 0x26b610e8219130b 0x274e34b85c70d25) (w 0x6ec46885c90ee9 0x2b0e010827b144a 0x2e063b785c90ec5 0x1e425d4c2190a6d)) (q (w 0x4b25f2c7950b8e 0x141c5d44bed818a 0x189c0c586129753 0x8c40df872897e7) (w 0x4ba601c2950526 0x6cc58d412f8042 0x137657684dc9637 0x4ba602c14f04f1))) (q (q (w 0x41c4c14c0781ee 0x303603987f49813 0xd5e1ab834f1071 0x1be260ac20307c1) (w 0x257260cc7910316 0x843f9495d8042 0x210e01088428fe7 0x2c1a60dca850b05)) (q (w 0x2c1e1508a8f01b2 0x307632785990c8d 0x22ee15088bb1205 0x19f460fc94d0c25) (w 0x84c52d87fe9843 0x160252dc2a1107a 0x8343944581843a 0x71c4818a590462)))))) (q (q (q (q (q (w 0x4c2611c2a1105a 0x841f341318042 0x11e6010847887cf 0x1f62095c0210255) (w 0x8421c47d98042 0x11ce01084728873 0xfb21f5c02107d5 0x841f443ed8042)) (q (w 0x10ee010843a87d3 0xd9a1b0c02106c1 0x844a743678042 0x2d5e0108b56929f) (w 0x267200fc021003d 0x844e5499d8042 0x2c060108b009397 0x29724dac0211369))) (q (q (w 0x845124a5d8042 0x2d6e0108b5a944b 0x299a1aec02106b9 0x844ad4a678042) (w 0x2e4e0108b9292b7 0x2bca216c0210859 0x843e44af38042 0x26e601089b88f93)) (q (w 0x16ea010c0210745 0x1143ce43a38a2a 0x3ec0964c258b96 0x1a5451e86de984f) (w 0x8840a582130c5a 0x1e242d984d10406 0x13462b687930df6 0x52c3b688db0d29)))) (q (q (q (w 0x1ce43c4844b0cea 0x106c2c584348897 0x112c3ef4435873a 0x1bec2688235086a) (w 0x15e42b788b90ada 0x10d61ce87390f12 0x56c32985b708d1 0x1d340ae862d00ce)) (q (w 0x22dc0a58695086a 0x112e07c812e886b 0x61e4d181870cf9 0x7a268c0cb07d1) (w 0x2934371458b8426 0x28f60c58852916f 0x293616c849b0749 0xfaa614c0cb07d5))) (q (q (w 0x62c5a34c2b85e2 0x30be1d783e8985b 0x10d2618c1870261 0x24dc31d44358ad6) (w 0x30d63228c338c66 0x2dda61bc54f07d9 0xcdc3864b7794ba 0x30e6326866f0d1e)) (q (w 0x30ee0fe8027032d 0x18f261ec2f707d5 0x1c16382867f08d2 0x290a61fc09103fd) (w 0x7f2620c27504de 0x1bb25a9c1fb16a6 0xcdc3834c439216 0x311633486470d12))))) (q (q (q (q (w 0x23e6096893511f1 0x1872623c0650261 0x1b645134b15962a 0x289e46e868e8db3) (w 0x31262db85b303d5 0x2afc150826f0f51 0xa844168c409897 0x313662581bf157e)) (q (w 0x312c13781bf0d55 0x3132625cabf159e 0x71c5d54c4f8ad6 0x2a3c2b286d898a3) (w 0x52c3078c51105a 0x824161804502ae 0x179a627cc4f041a 0x2572202c4050812))) (q (q (w 0x19d43b6840981f6 0x314e07b812c8bcf 0x178262ac37b08f1 0x16ea052c3cf014a) (w 0x147c2dd43cf8a26 0xf3e2e583ce98af 0x3166139826d1265 0x1db22ffc10d0bfd)) (q (w 0x2c5874c5b820a 0x31763aa85ba961f 0x2ffa1fcc3f90ebd 0x15b43d04bff869a) (w 0x15d43af4c5f87fa 0x298a631c3fd18c3 0x2e140e184f10c1e 0x10b2531c7550a06)))) (q (q (q (w 0x2f0a632c5cb1466 0x2f0e0918a330a26 0xe3c1bb80790c59 0x1de42e5847706f6) (w 0x17ac53240798606 0x17ae27d8a290b52 0x4c4062814d0ca5 0x53636f81231466)) (q (w 0x173417f83f91051 0x184035806f06ee 0x28c37d862d029a 0x5ac1bd838f070e) (w 0x172c03c87e908ee 0x1e1c08e85eb0f3a 0x1de421e86bd0e6e 0x1e2422a831508a2))) (q (q (w 0x1b7c0e582a70e72 0x30943d0406b838e 0x2140b640798b92 0x26841bc414d879a) (w 0xfe62b686a0862b 0x2e222ac19114d1 0x16ea05ec3bf017a 0x235c5e443bf8b2a)) (q (w 0x133c4a245eb89f6 0xb8c17483a108b2 0x8a6114896e88b3 0x1a5a4a2c3351405) (w 0xd3c1a14095812a 0x280e07b82889343 0x28a600680071649 0xdd4050804d00bd))))))) (q (q (q (q (q (q (w 0xd145e081d0809b 0x2c32050c1d70d76 0x73c0e98003010a 0x303c510897c839f) (w 0x288653787a88d77 0x13c2534cc3b03f5 0xc7c4be4b0d8c1e 0x2f062268140964b)) (q (w 0x204a5e4c7cb0e61 0x3096241859f117e 0x30ee409847f0911 0xa52633c60f09dd) (w 0x2d409d4c07980e 0x15c55e801e98d3 0x4ba635c26104f6 0x1f1c3474c6d80ca))) (q (q (w 0x31be1b180c88f8f 0x17de2fb88f90e0d 0x31c627d87cb1569 0x3ae277834d01d5) (w 0x1d72639c4011855 0x14ca63ac5c714f2 0x26fc3554c77873e 0x2ccc0fd89e10962)) (q (w 0x315c39f44b1838e 0x315e030812e937f 0x1fa263cc0f70d0e 0x133c29a4c7b887a) (w 0x31fe1c7847698fb 0x320609680f71805 0x6fc14e820914b1 0xa6014830e9907)))) (q (q (q (w 0x321614d829d0d55 0x31fa643c0f712b9 0x30c43434c898b96 0x322e62982929863) (w 0xe3c3a885cb06b9 0x11dc2218b42991b 0x1d44201838f0b96 0x199c0c38c269687)) (q (w 0x323e343815302b2 0x1b3c5a18b1512ce 0x52c58a4c918ea2 0x32443a986cf02ba) (w 0x56459d86869923 0x1bac0ae8753028e 0x62c64888a71922 0x1b3c28989670dd6))) (q (q (w 0x2cee1df8750914f 0x259c58f83cf0d9d 0x229c3ac85710ebe 0x1d421e7c14b0ea6) (w 0x61c0a7866713d6 0x2c5434389670262 0x1d42453c6cf079e 0xf3c4b388a7191e)) (q (w 0x28840ed8a64879f 0x2cee59d875e914f 0x16ea59cc26d1671 0x14342dd4c8f92ce) (w 0x324e3ad8b451923 0x120c2d585630225 0x325e0c883cc992b 0x100a64cc4430ea1))))) (q (q (q (q (w 0x100e4b48c9918fe 0x25a63ad85931921 0x171c3a98c4f0ec1 0x326600e83cf0b96) (w 0x15943b085bf05e9 0x50c3228a8f0aaa 0xaec343814b0ea6 0x83441282090d56)) (q (w 0x16fe0f3852304f6 0x2c1c64dc55505e9 0xb1c1308c4b0ec2 0x1d4c0a186450a46) (w 0x16fc15d86870296 0x7437583cf0a72 0x32644b482a11897 0x254c45c4969803a))) (q (q (w 0x1d4c15082c704c2 0x1a1c0a1814b0c8a 0x1d6437582bb0b7e 0x741e7875f0ae2) (w 0x56413083128b7f 0x1bac1088147058e 0xc4e4b485bf079e 0x21dc1638bd70ec1)) (q (w 0x61c3438c81041a 0x199c0a7813f0c8a 0x1d5c189861d191a 0xf3c3af85710eb2) (w 0xa844b485bf003a 0xa8400e4313803a 0x3dc4e1825e92a7 0x1a1c0ad8187025a)))) (q (q (q (w 0x254c18987530296 0x7437589690b7e 0xc4c6418c228627 0x254e00e871d079e) (w 0x4d409b84550401 0x80222ac2bb0d0e 0x25a608681371662 0x315a4e1c4bb0f9d)) (q (w 0x270c27b4b3181ee 0x11544b48c7911f6 0x71c3e6811d13ca 0xbc1d6898688ab) (w 0x52c09b820111d2 0x13dc40088fb1342 0xd5c22a86a111d6 0x1ea4108887f023a))) (q (q (w 0x1f3414889e514b2 0xc4c0e389530542 0xf3c29186eb0e3a 0xaec0974313803a) (w 0x279453580f70d0e 0x83441286ab0f9a 0x1f3c64181fb00c2 0x9ec375871d038e)) (q (w 0x61400e83cf03ce 0xaec59843578626 0xb1a22ac6eb0d0e 0x1314354820d1312) (w 0x1d842aa855f0b8e 0x148c3ab856b151e 0x6fc1ab85710eb2 0x20961e7801d0522)))))) (q (q (q (q (q (w 0x2d41188a4103f1 0x1d5c38e8825051e 0xc4c0c2801d079e 0x326464941f988aa) (w 0x1a1c15d81f90627 0x100a0fcc3570dd6 0x7408386671932 0x2d0c3a941f983f2)) (q (w 0x312c2df44038296 0x2ce4485864488ab 0x300c10682c704c2 0xa4c11287570dd6) (w 0xf3c0fc8295037e 0x7e62018687003a 0x92401988770d51 0xc4a1e7c1bf151e))) (q (q (w 0xa841ab845503f2 0x159454741f9803a 0xdb4260431382fa 0x63c1abc1ff0a6a) (w 0xdb63558b33099e 0x2860ff852b0141 0xa8e151894b0b51 0x2992201c1c711e9)) (q (w 0x2d6446044558252 0x2d143ad875f0eb2 0x205447483aa8b7f 0x160c26185550a6a) (w 0x52c3a98ad50bae 0x19140848147027e 0x1154282826114b6 0x84c1508579058e)))) (q (q (q (w 0x100c5a285bb0e3a 0x204c26681b48baf 0x24a425f80a08dd7 0x2c242dd8109011a) (w 0xdb444f824f102a 0x29e42018b450bae 0x1154282871d14b2 0x15e41508213058e)) (q (w 0x1d4c56a87e88143 0x93c40a843d0dd6 0x28428b873f06da 0x6cc22a84f90b7e) (w 0x296c15082c714b2 0x1d5c38e8a790426 0x7e43ae84030eb6 0x2052050c579003a))) (q (q (w 0xdb437585bf849e 0x84c16387570e3a 0x256c39f436d8542 0x1a1c0ae861d06da) (w 0x23043ac436d8296 0x6cc0c384f906da 0xb1c52c814b08aa 0x84c52d82a10ea6)) (q (w 0x16cc2db85c918ea 0x2d143ad875f0e3a 0x740fc875d0806 0xde2050c0a10af2) (w 0x1334544436d897e 0xa2201c8130892 0x31f40ff84c10636 0x1d72014c4cf031e))))) (q (q (q (q (w 0x2843b081f9008a 0x12fe6428a588143 0x12fc0fc82130eb9 0x1a8425881790e3a) (w 0x124c0e381f90eba 0x23a2050c01d0142 0x1d5c38e8ab508fe 0x12b429744b189f6)) (q (w 0x9243eb811d0962 0xa844c9811714ca 0x124c00e84fb008a 0x12c635081f90eba) (w 0x2843678967137d 0x175e0508c8e897f 0x12fc1cd875718e1 0x1b3c2eb85190eb6))) (q (q (w 0x175e0fc875d0142 0x1d441ae82a70ccd 0xe743a9837b003a 0x175c0fc875d097e) (w 0x2cea25fc75f163e 0x1cfc28f85d792ce 0x9e228fc0a10d9e 0x1ffc51081ad1596)) (q (w 0x29e40228535157e 0x7d41bb46eb8542 0xe4c1ba41f58982 0x279414984ed0216) (w 0x7d41858801045e 0x175e05085d68727 0x1aac642897b0725 0x77c258834b043a)))) (q (q (q (w 0x7e43ae85350a5e 0x14643ac875b003a 0x28436785d70a3a 0x16ea1c9c51f097e) (w 0x1d6c5a285d78a32 0x14cc27d86ea8e7f 0x2840fc875d003a 0x159c08b44bf897e)) (q (w 0x86429486ab0dd7 0xe4c267801d097e 0x1cfa412c1f90eba 0x1d5c25f85290fba) (w 0x12c405086cf12ce 0x1d741c984cd0a3e 0x2cea1c9c82503f2 0x259c1c987590a3a))) (q (q (w 0x20421c9c0a10d9e 0x4a4537889f09f6 0x52c58a8c308963 0x1b3c4b3815b02ba) (w 0x1d842e487530142 0xe4c0fc875d008a 0x2a2423f80a68143 0x1c7429a837b1682)) (q (w 0x6b413980450eae 0x1aac150821d058e 0x7e43ae801d0142 0x8642b88872814f) (w 0x11405081770a0e 0xf021c9c1f90eba 0x13ec0e88aa10466 0x1f5c08b881500aa))))))))) (q (q (q (q (q (q (q (q (w 0x29c118855f1206 0x1c7402282a10726 0x7405081f90eba 0xa4c4088290803b) (w 0x29e28e87d08143 0x20f20fcc14b030d 0x251434a423384da 0xe4e34286890d22)) (q (w 0x204c41f8b2d15f5 0x2f242d485ad0bd6 0x1be437984df09f6 0x52c4e887e68783) (w 0x28430986e300d2 0x84c10c82210d8a 0x4f441f85330406 0x16cc2d485ad0daa))) (q (q (w 0x212c37e85c70df2 0xe4433e44bf8dee 0x197c0ae814b0c26 0x24e21c8c6ed02ae) (w 0xc4433e84690426 0xc7c0ae814b003a 0xbfc31d83010606 0x303c4be815b1026)) (q (w 0x112441f83910dd2 0x141442585b70de6 0xe4637e85c70df2 0x1b140508a8d0dc5) (w 0x19f410182131272 0xbbc09e814b10f6 0x1f7c1ce8c0f07b2 0x1bdc42586f302ba)))) (q (q (q (w 0x171c37c85050a0e 0xe4637e83910b56 0x184c33e806708a5 0xe44374815d0296) (w 0x212c0ab865f0b6e 0xf6610f88128723 0x20fc374897d181e 0xe442d684bf089a)) (q (w 0x171c37c884b0de6 0xd8c01a43918dfa 0xd60a5884d0d42 0x84c10f88bf0abe) (w 0x204c09e82fd15f6 0x16b436a839d0bd6 0x13ec1e08bc90b52 0x55c379839109be))) (q (q (w 0x212c37e85c70df2 0xe4635085b4827b 0x20fc177888d0aba 0x2d2c5e4840f0742) (w 0x137c27d812511ae 0x19f21d0c6f90de6 0x1ba4309814b16da 0x197c299840f0752)) (q (w 0x1b3415086e302ae 0x4f41548afb0556 0x212c37e85c70df2 0x52c61043c18b6e) (w 0x55c32f80fd02ba 0xa8437486ed0dc6 0x12fe09e85b71096 0x153419880830d89))))) (q (q (q (q (w 0x242463e81a3046a 0xe74607853510f6 0x14142d284bf0fbe 0xe8437b83c109f2) (w 0xaac3718afb0d9a 0x1be409e82a10552 0x1bf4379884b0b8e 0x4f649c81308107)) (q (w 0x178211ac2e31649 0x1a9405483c7008e 0x4bc00d8a67133a 0x1fa418b80f9025a) (w 0xac4fa401b88ee 0x1be2054c7cf09ea 0x1fa43ec8083008a 0x1bbc0a1863b13b6))) (q (q (w 0xc5e0a386130296 0x4ba1d0c9090fbd 0x124c26043c18566 0x4fc08a43c78ae2) (w 0x217208ac0050006 0xc5a25fc08d128e 0x1bbc376813f1526 0x1ed228fc14b062f)) (q (w 0x11f419745e18886 0x2c02197c47f1026 0x13ec41c46ab8706 0xe241c688288d9f) (w 0x1dac4fb84388713 0xa644ec438d887a 0x140c0d5853e8e7f 0x1d4e12580328357)))) (q (q (q (w 0x1f841f5857f0d11 0x1d8607d84388eaf 0x1f4637d896d0d29 0xcce2ff81cb0665) (w 0x21ca3eec9370d15 0x5dc42485070432 0x222a3f0c5710ad6 0x1dd4440850d0db6)) (q (w 0x8ac09986d28db7 0x26d2099c6ef14d2 0x29e442447e78566 0x143410587769023) (w 0x1ea2412c7751102 0x2d5a41cc53902fa 0x20e4384883f9022 0x209429c81dd03ae))) (q (q (w 0x1bbc053877290f7 0x1c240dd887b0ada 0x77410187751072 0x1f842dd483983ae) (w 0x1b4c41288390ef2 0x152c2d448258562 0x1c243bc82911073 0x20922c9c59b0b26)) (q (w 0x77c0eb85930412 0x1b4a2c9c77503ba 0x13e40ed8a690d96 0x8ac24388fd0b52) (w 0x5dc2b686ef0ee6 0x1dd42c9883f104b 0xc8c3bb483f8a72 0x1dd4412883f0a1a)))))) (q (q (q (q (q (w 0x1f9a191c5390b26 0x1dca36dc7750db6 0x1dd440886db0746 0x78415985390b26) (w 0x4ca0f0c32303b2 0xa640ec81e10ada 0x164c3ba81770646 0x25ac2c487f68267)) (q (w 0x7860be829d134a 0x29d214ec2b10b75 0x1c2429c832382fa 0x14e453243a38266) (w 0xe8c0ec81db0db7 0x5f4099870903c2 0x145414e41338b26 0x6fc2e1870883c3))) (q (q (w 0x164c0bb81e114d2 0x15c43b985150fc2 0x4ce3ba81330ef2 0x7860bb850710e5) (w 0x1dd409985990ec5 0x143442187628267 0x7b214ec77b0b8e 0x5fc14e87770a0e)) (q (w 0x1dd40bb88750e4a 0xa762de8bec83db 0xe8e0f581310659 0x240a2c9c4011851) (w 0x1544302811709d6 0x18f23f3c5710a8e 0x1fa23fbc7090bde 0x14642e1481187fa)))) (q (q (q (w 0x20fe06b8c60904b 0x4b2421cb5b0ca5 0xaec03a487381f2 0x21ee0ad865290eb) (w 0x222e09281a90ff5 0x22fe4998595148d 0xb6a47ec9ef022d 0x299455f82a30406)) (q (w 0x13ec150804508aa 0x1d545c285b90b7a 0x16545d08beb00e6 0x55c54c494597d6) (w 0x249a4a3c15d0296 0x43c35084bb009e 0x27940ab814b18a2 0x254e0e382a111c2))) (q (q (w 0x12ee3e784bb0d41 0x1d544a389530dbd 0x6743e74947970a 0x2e5a4a9c1c703fa) (w 0x3042024969854e 0x2e1c316812f025a 0x4fc0a781531582 0x10bc22084430cea)) (q (w 0x16f42d8847708f2 0x1db43c387370d7a 0x22f2060c9470ef2 0x2b045c3842d0812) (w 0x54c0a381590cea 0x16c4060838f0c5a 0x251c3bc876d0b7a 0x1d5414f879d080b))))) (q (q (q (q (w 0xa7437d442f970a 0x2b045c3867501f6 0xb1c0a38c5902a6 0x298c3b68b850542) (w 0x4943ce838f0c5a 0x1d544a3877906f6 0x16c423b8203053b 0x10bc21e89470ef2)) (q (w 0x16c414e84768d7b 0x10bc21e89470ef2 0xd3c44c8374853b 0x1ac4748457156a) (w 0x1d545c285b9128a 0x1de43b687390f12 0x7c35e843d128e 0x16a41ee81b30b7a))) (q (q (w 0x235c638406b885e 0xdd23c3c1250d7b 0x2fac0a3809911f6 0xdec1c783810c5a) (w 0x13ec060811d0f3a 0x1de43aa87a90546 0xa8414e842f128e 0x2e1a060cb8511c2)) (q (w 0x1a542aa8143112a 0x11403581170f42 0x1bec202879d09f6 0x16c415080c1038e) (w 0x251c3bc8755170a 0x10f463f876280d7 0x290430f887f02b6 0x278c4f2876b0422)))) (q (q (q (w 0x16c4150890314b6 0x16540e387210eca 0x3065c2875500d6 0x1f641eb85911509) (w 0x1d8c50688e909b2 0xa84417814b0322 0x314214ec11d0ed6 0x187c106829d160a)) (q (w 0x4744a58a6f0422 0x290410988e110fe 0x278c481876513ca 0xa760e387210542) (w 0x8040278a6b021d 0x290443f811d053a 0x238448189e313ca 0x2e140e380c10542))) (q (q (w 0x165439087650eaa 0x2d44e440c180d6 0xe0606286ec853b 0x8e2202c5bd0262) (w 0x56447e84fb16e2 0x10145c387ff157e 0x184060806b0b2a 0x2e1a217c755170a)) (q (w 0x143dc840502b2 0xa7406f88e1085e 0x30403585950eaa 0x10be5608b8500c2) (w 0x16540a78405170d 0xa84510440580d6 0x101421744d9970a 0x2de2202c0611582))))))) (q (q (q (q (q (q (w 0x30400f85b9026e 0x10145c280610b7a 0x1dac0d68a94880b 0x187c06f8207117e) (w 0x16543aa8147026e 0x16f4060801f00d6 0x2e141508203058e 0x1ffc6218b86885f)) (q (w 0x9840358595170a 0x1a6c08e829c912b 0x10bc560889501be 0x101410182c70486) (w 0x2e141508755044a 0x3dc2de812e81bf 0x10165c282a10526 0x1ac2ca88b100c2))) (q (q (w 0x37c5c282a10526 0x10be0298bfe81bf 0x295a34dc2a11709 0x51c11148998396) (w 0x5e40be8419157e 0xa444f287a913de 0x1a6c5c280c10eaa 0x16c429d88d49163)) (q (w 0x9ac3a880cb04b6 0x16f42b6876f0aea 0x16543768143170e 0x284c55f453b80d6) (w 0x16e429d87670316 0x1bb42de80c1003e 0x1ac2ca88b10366 0x13b4508453b970a)))) (q (q (q (w 0x1d4620c85a90b56 0x1624458cc1b0edd 0x28840a387510aaa 0x1d545f5814b0ec6) (w 0x9840a1869b01be 0x1ac2ca8b850a76 0x22fc13a88b08ea3 0x9840a18555049e)) (q (w 0x16540a587630a76 0x8143b548b180d6 0x1d8c45884190b56 0x1ac2ca87550296) (w 0x1d540e187510d36 0x136429d4205970a 0x131450a4205840a 0x15d42008756898b))) (q (q (w 0xbc426287670fda 0x30400f85b906f2 0x81437680df0b7a 0x1ac2ca876b0ede) (w 0x10141128894898b 0x13b42628beb00e6 0x9d40d28a9508aa 0x30400f88bf035a)) (q (w 0xa841028ac10b7a 0x2e140e187ff170e 0x1cc20244d98eaa 0x9bc27684c517d6) (w 0x136412184b10252 0x30400f87ff170e 0x70c1028ac10b7a 0x115a202c755170a))))) (q (q (q (q (w 0xe5c27685ad0dd6 0x2fac52382a106ea 0x54c10d815d013e 0x311c098861f00e6) (w 0x7c0358595018a 0x2b0406f85bd0182 0x2afc3aa81c3040a 0x187a06fcb85080a)) (q (w 0x37c5c381590f5e 0x16f4060801f0b72 0x80c0d982051582 0x1bb45c28405157e) (w 0x301c06fc06b0b2a 0x2b040328b850542 0x16f4060801f040a 0x30603585950c3e))) (q (q (w 0x5645c3895d0dd9 0x37c14a80f70182 0x1ac2ca8b850542 0x462035c2051582) (w 0xaf409840c1883a 0x466105872881bf 0x16ea102c4fb1791 0x172c345439780d6)) (q (w 0x1eb42dd44058d26 0x13664328772898b 0x1dda29dcbad0eed 0x182a2cac4a91632) (w 0x189a34dc69318fe 0x19723a8c68f188e 0x71c278475794e6 0x21962e487e88fdb)))) (q (q (q (w 0x297244ac1590c99 0x1e8c50d48b180c2 0x16123d1c5130c42 0x28b44374585876a) (w 0x2b0c2e4870890df 0x1144c048bf91a2 0x2516098865691fb 0x251e0cf889f0d51)) (q (w 0xf1a4bdcc470c29 0x133c4f084c109d6 0x20ea4c0c9cd031e 0x217441781c5140a) (w 0x20be04683070612 0x191c417845b0039 0x1c1c0a581430ec6 0x20be49482f10566))) (q (q (w 0x52c5d284770e11 0xdec2db82b3027e 0x28724c4c07511a6 0x202601681c51012) (w 0x744a1835d1761 0xb440489ff01c2 0x23450085b7017e 0x1d40a1813f05e2)) (q (w 0x196c50885ac934b 0x7fc3e7828d0426 0x27fc4dac02f0402 0x269409d88350216) (w 0xdec494808d1402 0x52c0a3882f11a6 0x26d453f482f80ea 0x234c494808d0566)))))) (q (q (q (q (q (w 0x1fba4d2c14b028e 0x2bbc0168af90586 0x27fc05480e10fdf 0x269441d802d1012) (w 0x24a44c48143105e 0x202603a808d1402 0xc52417ca0115f1 0x20bc001802d0152)) (q (w 0x20be09a808d1402 0x7fc4368ab115ed 0xb0c417486d811a 0x1fbc4af482f90da) (w 0x280404681350152 0x20bc002800b01c2 0xd141a889928153 0xd1601787cf1612))) (q (q (w 0x71c148887f1481 0xb0c1d682e711d2 0xd340e388270426 0x27fc1a28987062a) (w 0x2a409d88350216 0x28040a3813f0296 0x45445040a9811a 0x456159833f101e)) (q (w 0xe3c2db8ba508ed 0xacc30a87110e12 0x844109813f0296 0x3dc19d8706867f) (w 0x2ebc23c433b8566 0xcee19d883b01c2 0x454407802f12bd 0x7f402c81ff0566)))) (q (q (q (w 0x14d208ac08d067e 0xe3c1bb87111622 0x1854330833b06f6 0x1c240a3813f0286) (w 0xcfc0ff81150296 0x23440483310152 0x2a603a85b70566 0xa4411883f91389)) (q (w 0x254208ac1c71132 0x83410482c30626 0x25cc51a8a588677 0xa846268acf0626) (w 0x1c0c3a287190676 0xa844f1433b8566 0xcfe15987030e32 0x834161811512a1))) (q (q (w 0x1c6419d8c83067e 0x11e208ac2b30e06 0x16dc2548115171a 0x50c0a58743028e) (w 0xacc1508702822b 0x160c2aa8a0c8677 0xcec3f18535121e 0x51c3a78b8d04d6)) (q (w 0x190c0a58743027e 0x11408a82130286 0x2a603a80a9022a 0x1b842aa826b05e9) (w 0x18e415080450832 0x1b1c0a586d304a6 0x31fa08ac2b30572 0x16dc08a86dd13f6))))) (q (q (q (q (w 0x4fc32e81470c22 0x45615c814b0da6 0x87405082311315 0x259a17ac2190586) (w 0x18e41ff840b12e2 0xcee0a586d304a6 0x11419fc7d90db9 0x1ea42c08256868b)) (q (w 0x31ec43f42578542 0xd1412b817d0142 0x51c30886d70b6e 0xb1c19d814b0da6) (w 0xacc36382a1002e 0x95c17a833e84af 0x51c3088017058e 0x1b1c150814b0da6))) (q (q (w 0x36212bc33b0566 0x1b1c15082f51936 0x27b455f433f8566 0x94c31c826b067e) (w 0xacc363814b0da6 0x36c5ae433f8572 0x52c369833f0dc2 0xcec15986c70542)) (q (w 0x5c206dc2b9022a 0x32c06d86df0082 0x45419d8257003a 0x94c31c814b0da6) (w 0x2a603a82b90152 0x1b1c07b81070ead 0x2a436240db8566 0x1bb402086fa822b)))) (q (q (q (w 0x2a428f807484af 0xcfe042869e8153 0x238443f811d11f5 0x9e21a2c2a11206) (w 0x292c620824b033e 0xa840f881c7058e 0xd1427b8a8e87f3 0x29645208249160a)) (q (w 0x4241fc890313ca 0xcfa1fccc830542 0xcfe1e6820113ca 0x1eac1ba865b1569) (w 0x264c1a885608953 0x92414984a91612 0x71c54781ff164e 0x22f2254c2a11906))) (q (q (w 0x1bf40198539110e 0x292c620824b0c76 0x12a40f982c704c2 0xcfc0e38a8f0aaa) (w 0x1bcc08485b707f2 0x1b140918c830542 0x1b9c15986e3057a 0x2a415d86e90576)) (q (w 0xb4c16a83788153 0xde41a683768497 0xd362ad80d8867f 0x18243188b990ccd) (w 0x21bc34243f98cae 0x171c3c646118296 0x186c308465d95fa 0x112c1fc46118e86)))))))) (q (q (q (q (q (q (q (w 0x18ba1fcc1311336 0x127230dc6210b92 0x2a42dd4667873a 0x1584191850a8d8f) (w 0x1d6c5d983e88daf 0x1b8624f8a348dbb 0x1d8a3a7c3fd0b05 0x424554475791e2)) (q (w 0x45608a801e8f1b 0x13fa2fec5fd003d 0x3c58741c38386 0x29e15c80a689ff) (w 0x112a11ac3250469 0x295405443258566 0x1f8e54580a88897 0x25d2060cac50181))) (q (q (w 0x1274479433b8676 0x20264168ab48fdf 0x7aa417ca7d0151 0x147446e486d857a) (w 0x226615d812c90df 0x8a21a9c2e306a5 0xbac22c422982f6 0x228615e8c4688b3)) (q (w 0x12c20c1c1831451 0x28cc57944b182fa 0x23c60918c64917b 0xcca014c20f0051) (w 0xbd451243338016 0x23ce2508c2485eb 0x229a1d1ca330745 0x28cc3a848a7854a)))) (q (q (q (w 0x18464d886108ea3 0xf3a15ec2bd0771 0xacc63543b9838e 0x6e159801a879f) (w 0x1f2219dc33b003d 0xae443747c98b8e 0xd4e175835290df 0xbd222cc2df08b1)) (q (w 0x5f445342f58426 0xaf62e482bc914f 0x2a824a8c6790039 0x193c1d788870aaa) (w 0xf8c3aa85b10dba 0x15ac3aa46dd8f36 0x1d542b8878e92cf 0x16642b887668f1f))) (q (q (w 0x257c4bf82f70f1e 0x2da420083eb05e2 0x32c3aa810d0ad6 0x1e3e4158c1d055e) (w 0x25cc5b4826b0db9 0x240c14681d103b6 0x1e3c3aa85990e62 0x43460e82af0196)) (q (w 0xebc4968aa08dbb 0x2da4200826b07d2 0xa340e881db12e6 0x1e3c1f187550b62) (w 0x43460e82af0196 0x20ac48186dd0e42 0x166c37f46dd8286 0xb642a9478f8e5e))))) (q (q (q (q (w 0x1b743ed492d9542 0x20543f381888dbb 0x30720c4c2a10526 0x221e2d88b69110e) (w 0x25c639085990e61 0x2afc13087ff110d 0x76c37080a1041a 0x155415089031326)) (q (w 0x1d540c4855b0abe 0x30746398370910f 0x27740af847f16d2 0xf524c4c3e3030e) (w 0x160c3ab43d5823a 0xf540ae8ad916d2 0x1ffc0cf81ff1312 0x1aa41068abf04c2))) (q (q (w 0x15441686dd0142 0x156c2af85551206 0x2c2408e87550312 0xf561508293110e) (w 0x7b41b9c74f06e5 0x75c13c826102b6 0x156c1ea81770bb6 0x3dc0c485550abe)) (q (w 0x16f415089030526 0x7b63ed86dd0eaa 0x282138c2710d21 0x21b21eac5ad0a0e) (w 0x22142ed45bd80ca 0x1b762b9801c8bb7 0xdd20f6c75503da 0x7ba17dc7ab05f6)))) (q (q (q (w 0xa64128475780d2 0x135626a8536910f 0x171c33b80f90e29 0x18aa4c4c1231472) (w 0x10a24c5c62f0b8e 0x20b455b44298552 0x171c339499b8542 0x171c38a49a58cee)) (q (w 0xacc33d49b18e22 0x26d623c8b288cf7 0x1ca2477c8ef12a5 0x23bc4e2495390fe) (w 0x14cc59a852e91df 0x3ae51584fd01d6 0xe21c0c3810c8d 0x1c0a27ec0f502b2))) (q (q (w 0x1d063428741020a 0x21b24cbc9970b4d 0x70453449bf840e 0x272606280de9387) (w 0x1a9c2ef8c0d0c6d 0x242406c69f101a 0x200a4e8c0050016 0x110c00d49dd818a)) (q (w 0x27b607585b48037 0x1a5c31983b10d25 0xec6345868f0cfa 0x141401f831b0755) (w 0xc6e16985310a6a 0x21c24fbc90b0ca1 0x16aa438c1770ffe 0x83c08c49fb96ce)))))) (q (q (q (q (q (w 0x28162b9806a8233 0x28463b285990f05 0x21ba0a6c14d0401 0x1b8427b4a1380c2) (w 0xbc57b4a1589de 0x1ce2514c7cf0216 0x174a519c7010b2e 0x1aa20ec3d7083a)) (q (w 0x165423c45d38ad6 0x1c0088bee946b 0x1d42dd4a39801a 0x61c2008c3c9483) (w 0x6cc48d4a4b8d0e 0x292e52586329237 0x1ad2059c0b30475 0x56c31946b5915e))) (q (q (w 0x295634b867d04d6 0x2c0a52bc5750039 0x296e3478bfd0a1e 0x204c06e850f0efd) (w 0x376428844d0892 0x19bc3ac89910c99 0x1dfe2e0868f0ece 0xe362dc84510719)) (q (w 0x21461a0807d0619 0x1454409807d0c9d 0xb4c32686510c96 0x1fec4fc858a80fb) (w 0x1274409831f036a 0xb4c2e08851073a 0x71c388485187c6 0xc0c21c84bf01fa)))) (q (q (q (w 0x19cc3b5838d0d26 0x9a43a587ad01ba 0x16e4228843d10a2 0x51434944398662) (w 0x1fec5ac438d871a 0x127440982ff063e 0x1a8225fc2d3073a 0xd0442f85b50ae6)) (q (w 0x11342918439097e 0xcc41c6807c8683 0x1d84347407d8682 0x19bc3268145071b) (w 0x10f403e850f0ece 0x1f619885b908a2 0x3bc287814b0efd 0x3bc21c875c81df))) (q (q (w 0x1d2c06e82ff00fa 0x1a4a03ec4510682 0x3be339876b13d6 0x23403085c108a2) (w 0x1d2c3d6807d0f56 0x19e437a434181ba 0x19bc3ac868f01f6 0x2341a0850f0ece)) (q (w 0x1eb406e87ab05fe 0xd0603e84510e96 0x7c46989eb14b5 0x1fec4fc8bbf177a) (w 0x1844098a23043e 0x12fc1ba849d07c6 0x1704228839d0866 0x1f61a0807d05a6))))) (q (q (q (q (w 0x2f1427d89e707b1 0x1f6169834100fa 0x16d452682130249 0x11242578bc5003e) (w 0x19ba1a0c5c1089a 0xe362dc8767071a 0x52c1c6851d0b15 0x25f449581250662)) (q (w 0x114421e8341073a 0xd0603e85c1089a 0x10f41c6850f01dd 0x1eb44c385c108a2) (w 0xddc03083710662 0x1d2c03e80dd0732 0xc18a407d8682 0x3be28b867081bb))) (q (q (w 0xa7614a829d0521 0x1982029c0531341 0x204a1a0c0fb115e 0xe36228866d0cc6) (w 0xd0644483410e0d 0xe4e035812d0725 0x1ba2077c0ef0cc9 0xe6609680d7183e)) (q (w 0x248a1ecc21d18f9 0x1e82219c423120e 0x263c11444398b8e 0x2a9437644bf89f6) (w 0x141b1837c8b17 0xe8e51683a28ccb 0x21d2336c9d30b75 0xd0409647598296)))) (q (q (q (w 0x1d86135865e8ebb 0x11e415a84430bb9 0x1d8431842b58fd2 0xb6416a84f68bbb) (w 0xfbc2384761838e 0xda41f443ef9212 0x1d5411881ec86d3 0x11c653686f687d3)) (q (w 0x1bba3bfcb5b0d29 0x10f464447ab96fe 0x217401780dc90a3 0x29206ec08d0402) (w 0x7cc00f40a58632 0x6cc276886f01ca 0x1fac27a431980c2 0x62c28e84aa90bb))) (q (q (w 0x13ec4e385b490bf 0x234e14d89ae9113 0x1fea16dc2db09ed 0xffc3ec490798e2) (w 0x15663008558931f 0xf9a300c1050875 0x194349499187fa 0x10b431049af8c56)) (q (w 0x187430f860b0c0e 0x279e09686948c3b 0x1a42462c0251189 0x14f45fa47e58fca) (w 0x293655687089447 0x12252dc5c91699 0x116a024c003010a 0x2dc45d445b85e2))))))) (q (q (q (q (q (w 0x6cc14440b78542 0xfce1f98a2494c7 0x72533c56d14d1 0x231c3bd4a6d8ade) (w 0x1ea539c6ef0c92 0x50c32a826304ce 0x1cec360825904be 0x1e6c0db81bd0f16)) (q (w 0x1c5415986fd04fe 0x2042fd80a3030a 0x6cc0fd81fd004e 0x2124648407b91a2) (w 0x52c03d82130f3e 0x2d8c3cd87150566 0x138a03dc69711a2 0x1792040c16302ce))) (q (q (w 0x110c64440a38216 0x19d431681bd8eda 0x1d6409f81470ef2 0x1e62131c6fb10ea) (w 0x4dc3b689010896 0x1c4c3ac877901ee 0x42409f86750566 0x1bec15c86df0426)) (q (w 0x20ac133c2630f3a 0x20ba13fc2b30e26 0x1d7c56f87930196 0x24cc00b8c410052) (w 0x71c0df883d0926 0x2d2410987890516 0x1de40a1865304fe 0xd6c15987130eb2)))) (q (q (q (w 0x1e7408486fb0152 0xacc38988e104c6 0xae437d401784ce 0x22e200bc0170dbe) (w 0x1e43f4848f15ca 0x50c3bc84430ef2 0x4fc33a876d0296 0x99e00b85ba84c7)) (q (w 0x53c54c427f80d6 0x18b40a985e68517 0x31400b813100ca 0x1bec36f82630d2a) (w 0xa2e0ac828a891f 0x194a271c30b0bc9 0x98c36f848f0516 0xa2e1038ae884c7))) (q (q (w 0x99a247c0650fe5 0x1e413345fb8eaa 0x6f43ce426780d6 0x52c3bc81470c5a) (w 0x2aa0dec13f0cea 0x11e2055c01904fa 0x1e842d9827d98c6 0x1e7428787930ada)) (q (w 0xf141fe845e8d83 0xc0418382ef0ebe 0x18b403f844f06ee 0xe3c1c583870a4a) (w 0x1e2439b86c106f6 0x14443a685b30e72 0x143c3c9856d0f42 0x2aa183c2630f3a))))) (q (q (q (q (w 0x3cc12d80430482 0x1cdc3e8867901e2 0x1a5437d80d7002e 0x21ec37d840104d6) (w 0x1e8418387791136 0x1e7428787930ada 0xd143d44043837a 0x98a055c1c7153e)) (q (w 0x83c1ab42418a92 0x1e72107c4cf031e 0x143446284c10a5a 0x1e6424982830f4e) (w 0x98c558802b005a 0xac01287ce805b 0x27d405884f48057 0x98c01587390bca))) (q (q (w 0x23aa120c2410057 0xac120804f0976 0x4344f3402b84c6 0x238405f801701ee) (w 0x20aa120c263038a 0x9044fa85e50162 0xac01640b18e72 0xb601585fb0162)) (q (w 0x84c18984390f39 0x98c3c48ab1164e 0x2c401682a1004a 0x83c3ce40258056) (w 0x1e6414189330a1a 0x98c0e381bf0926 0xb65cf83768057 0x252a058c0fd0ed9)))) (q (q (q (w 0x4bc34a4241838e 0x98c00b8061011a 0x5c41f812c860f 0x1a544ae865286af) (w 0xb41bd827c870f 0xa0c3d3830703fe 0xd5c34a402d84c6 0x1e9c25b86fb130e)) (q (w 0x49429a85c50506 0xb43bc427d84c6 0x1143d08283073a 0xa6413e87890d7a) (w 0x9ec13189d90426 0xe1a13ec5c3005b 0x98c41e8c590296 0x29e437d80790ef2))) (q (q (w 0x2aea13ec27d0e7e 0x9f21c3c1770346 0x318c3ec427d80d6 0x1e84133850f0f26) (w 0x24cc15485ab0aca 0x9f43ce820d0412 0x1de442882631476 0x98c51d827d0f3a)) (w 0x717 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,810742502202146832),(11,16241279039),(13,21270122634147627136059035694873698333),(14,1753174),(15,11677450286),(16,14361845782),(18,133053457555570),(20,72846304045474638944657577),(21,73148535324719216723902575),(22,4908939849872767542581239285628954),(25,74962330121231250302075052),(26,185597739801553058916183622785565852665638168244224144),(31,8892357580805304238225),(32,4243188036150737166358),(33,8929305124786259484733),(34,2040049),(36,1035941726299480203),(37,614091408168631960482851913922),(38,586846450401634976841080094856),(41,121509860958351),(43,4243215040154167599151),(47,130302598029450),(53,1982587),(58,10603716638),(59,8412566580757278351528),(60,133049564938337),(61,74962034730069009176444955),(62,126458938499183),(64,549499634927362083),(65,16644055094),(73,4178656753193337445729113929236614),(74,1085462078800461854),(80,8633923006042299809964),(81,73146911885126194607210610),(82,136128400686889749762659555718424179056646),(83,463901001410535466),(84,639039),(85,73148683074316590988517534),(88,1089933785946103835),(89,133053390676119),(91,950362337659043996),(94,40213487833089871499438319610413367443),(96,1085489020795371696),(97,1053965470590263392),(100,8929070911222122234002),(108,1099010266178748593),(109,3529532982818002102797270834995246),(110,8634112168221564289183),(111,25840603807758),(114,72846488553454369823391887),(115,117658348617879),(117,72846451628441024945823924),(119,1053955572972249116),(132,16174530623),(136,102265185861787),(137,8412728724089973891266),(138,95662746484766),(139,16376496315),(140,8892357563211104788655),(141,4501275802401184669725),(146,132506923434160),(147,4243142982560129671193),(148,15839207605),(149,17044175241230),(150,34086941048854),(151,34086941048846),(152,34086941016078),(153,128657894252640),(158,6420115490085749907478),(160,1117025764669882573),(166,62569069307998211073687698),(176,80273610948643),(178,1040445325188653191),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(184,11677679679),(185,873791246241448070),(186,873797843311214726),(193,8412526041763293757582),(195,117658348617751),(196,134156727574706),(201,95668787273862),(202,126455515512999),(203,126455112851590),(204,8892141388229699272872),(213,8966176076797962461354),(218,1085495068646301872),(220,851243555451494426),(222,133057014390898),(225,1085496717980688557),(228,1062978716488294539),(230,1085469777194246313),(231,70730646913613845308473515),(232,1053937981860438154),(233,1053944578930204810),(234,1053944579064422538),(240,1117025214175510701),(241,932341339932188702),(246,15704932475),(250,70126220951338424833982641),(252,123709420666903),(258,132506923327594),(263,8892371099300633370793),(271,132506990485703),(275,69519064258385664836853807),(276,72846451614922529348010153),(278,932341341543014539),(281,1085470876437438617),(282,128658498511049),(283,133053390684339),(284,133052988022930),(285,133053390676114),(286,4243188036150669795353),(288,1103511113872875695),(293,13893132430),(296,549472143847866410),(297,11678195775),(299,8928661029223628455958),(305,16241770610),(307,133048558272609),(308,131957100691567),(312,128653464657950),(318,8929309561861741821978),(319,133049497829486),(321,1089999766509469807),(322,549472143847866394),(323,391856601981771793),(324,549471593488007194),(325,34155954712645874974072846),(334,6936818038314202529935),(335,132506923532475),(337,129754922918058),(343,15704481846),(344,123156980039743),(345,516155),(346,7600761199083632992344),(347,50031738740750),(350,20106906160968600185575230289299628061),(351,4501523500931586908202),(365,581900130225916991576710963214),(377,132506990485680),(378,1094507216307101742),(380,133053592002706),(381,71637267482341324170477710),(382,132506923434129),(387,1089984918874636314),(390,1035945575865450695),(391,963883583378350214),(392,72846340956976084891861126),(393,1121528264315601077),(394,1053956125546889354),(395,15033688118),(396,40047760298888915972082044693545205815),(397,596757225045815161483655962800),(400,7416487435122425118868),(401,133053457735850),(402,32437673631758),(403,313095504809186272934324138565507451306119),(405,537330963343554408828233695367),(406,8855148803289835233310),(407,70126110266377529170870408),(409,8929282580402863816843),(411,391845605254864921),(412,481935193410887691),(413,11677671470),(414,8264789916150617464863),(415,113813212414094),(416,837756402578743323),(417,113263389532298),(418,914333540841504926),(421,132506722099345),(422,9187573055373908082865),(425,1117025214175879373),(426,9150675047680855924891),(427,8929264525865199591450),(428,62871780364736984255660168),(430,576514084724932637),(432,495439944778072134),(433,86871888846983),(434,463918595744325646),(435,495439394686681102),(436,289712729057111709144249196566),(438,1040445326933418126),(441,74959230509705189977948186),(446,1089973925570625682),(447,132506923507913),(448,83568923762711),(451,8634125667475641458857),(452,117269494288329120636485649),(453,73148277025229897115975706),(454,123709890822172),(456,8929309628393672261836),(457,599233708775341683800273010710),(459,133049497796670),(460,7600707124547593429018),(464,596756016009297069663049056450),(465,594273484366512391468930646038),(466,8892357587952331268290),(467,3800470679781707800623),(472,74962256289213459618529310),(476,599235522975863007959510802603),(477,12470404365078758055954),(479,576523981604741182),(480,32437673607182),(481,133055135768722),(483,1053969871657287846),(486,932341341542989959),(487,70728986503934645111316535),(490,72846414698903188511539374),(492,132506654998697),(493,131957100494959),(496,510079054068609174386283765802),(499,48384350765126),(500,128655411290235),(501,48384350666774),(502,47834259308566),(503,581900735537858995565444587714),(504,124806650757288),(505,12483674175),(508,35560621806668984940479581299235086350),(513,72846304054487886520139952),(514,1080987066475487262),(516,409857804741091353),(519,1085497267669557417),(520,8412692696941886718105),(523,9187505488733100589209),(524,134156593750204),(525,9187505493132019597506),(526,72846340947973834647601346),(527,1026919682631073959),(528,963853886832238615),(529,517946946456313882),(532,16309256373),(534,38689205305893832251138073),(535,14027415695),(537,66495163239816956612108314),(538,1121528813466951794),(539,576514084724998173),(541,549489187821797402),(546,123314123386407213708361757),(549,3948040130969706143770),(553,279252865791533070),(554,1117025764334076089),(556,9150670557277851328681),(557,896269657999597593),(558,62128917282895),(560,517964540790104138),(561,481935743771074586),(562,968387730009702535),(563,436899197137412125),(564,391847254522273806),(565,15772459210),(567,120958897037493),(568,1053968764360220726),(569,53332488683600),(570,9150593950447942991962),(571,70375254491216),(572,70375254458448),(573,1053944571010342955),(576,120958897004720),(580,8929309628392195866825),(581,194621209395299),(582,133606502006965),(583,2287643988960093610001),(584,1859799),(585,16242262243),(586,125903880405126),(587,517946396499173398),(590,16175112400),(594,8412710712440109154446),(596,4868342868103384379179702469050510),(599,126457662529583),(600,1085470326950109358),(606,133056142303399),(607,73451135930701871549268137),(610,8855473078960982540350),(611,2454431560583041301546289728946210),(612,1053929179525505054),(613,102816686661805),(616,396364601467789337),(617,69517477865425720410857519),(618,8892393607402762928297),(619,96768768434215),(620,8634112177563386011744),(621,1117020816129196200),(622,9150666052577034363022),(625,73148535414801652954251378),(628,1008905284121591904),(638,534850550051423518200377278598),(639,96768768565387),(645,1080994218401956012),(655,1302582),(656,117572168528153037779877934),(669,8855446079355061403737),(670,8892357580805304344770),(671,16376488109),(676,1089973925906169995),(678,8744810635517526139046),(679,8486430102296889712670),(683,1085496717980852429),(684,1837534626517254196),(688,1080994218401956011),(692,1117027414004367540),(703,117653784223767),(704,1085492866602901675),(705,544999333096521784),(706,4243233078744281964594),(709,102258205515803),(710,517946396499173414),(711,86871888093212),(713,544983388365709337),(714,1080987069696835665),(721,9187523507530797392056),(730,1085496717980844236),(733,70376932360254),(734,4058499894839557218321),(735,120958829928629),(737,70376932360251),(738,72846414644858892733243558),(742,14351864145614343323654),(743,8486466158039661658246),(744,14942159955973048975366),(745,2039931),(746,15089887040847405711394),(747,576527829693874223),(748,1116946039942357079),(749,1116995523871875224),(750,702645112874147868),(751,711649014735487006),(752,436899196600541213),(753,1035908187906162790),(754,1089951383434608754),(755,8928926755893146804249),(756,1080944184179867760),(757,72846451628440474384564400),(758,3210012722792375926809),(759,576514084456497177),(761,702641815480746012),(762,3948013091778883608607),(763,837755296758882326),(766,15100919854),(767,1058448728715944075),(768,4501415426636164587551),(769,1053922586415644778),(770,15705358563),(775,2040035),(776,72543149884007246951997478),(781,1117015862554927120),(782,554661820961055499424660701200),(786,6862837345655286128655),(795,684627416971264024),(813,130307833077937),(814,9150666023438097121409),(818,8929066398274834104455),(819,132506520920271),(822,74962255964898208132874270),(828,47832447049754),(829,7600896307067823054870),(844,123615100291544634567647238),(845,72541378996593764296523806),(847,80273610948662),(848,16242229475),(850,414381198463688735),(851,927821796849270862),(852,1026919682631098536),(853,544988887132004369),(854,554643081245540164553937305622),(855,8264825944947636494359),(856,36573806509518714615291935),(858,47758325776893390571102267),(860,136903963140277),(861,579425762264369442525338525900),(863,222109000089699),(865,102816485294234),(867,70376932360270),(869,4243237584543737667631),(870,98967590600758),(871,1085496716370075823),(874,129757473317052),(875,8929305125893824938171),(876,68915671611059932532818076),(877,1117022462577901683),(878,1990742),(880,130304208887976),(885,129756667797685),(898,64684394249830388969455630),(916,1026919683100868776),(928,927843788423544859),(933,131956832059503),(935,544999333096513592),(936,8486213921819200970774),(937,74962330121231250302116012),(938,16242262139),(939,33248374904214966652682257),(940,15100010551),(942,6862900449927145709590),(944,129205704024239),(952,1035926881885814886),(959,73145841771255154092515353),(963,1085496718114914480),(966,10604118079),(967,128655343706179),(977,554649731186174852289863663647),(978,508960089509019718),(979,1089999768120082543),(980,1089974476467503274),(981,1008893184392749082),(982,131956831797359),(983,33247747651866065744683025),(984,4058747620858488348719),(985,9150621011629736509529),(986,414381198463688733),(987,9150666047626010296409),(988,6420237140058287759494),(989,129757137559709),(990,8264979067335235330075),(991,10603937855),(992,1035930175721955355),(993,8855473062466563088465),(994,8855148803293056737310),(995,8486213921819200970767),(996,549505682576826430),(997,15839617219),(998,1058449279075868826),(999,1058448728514674830),(1000,1089957978893377550),(1001,5755775996604178489369),(1002,1080949679992873053),(1003,102816485359770),(1004,62128917250065),(1005,15704998011),(1006,67705675501939922743779378),(1007,1085491220020134095),(1008,133605696577665),(1009,53332220043281),(1010,70729023347846359231479822),(1011,16309313723),(1012,70375254491224),(1013,8965991420966902775942),(1014,1062978719843836079),(1015,9150670557827942711496),(1016,96768768655499),(1018,436879402505281550),(1019,67706708771832171680366650),(1020,16375980203),(1021,132506923630800),(1022,132506923581642),(1023,102816753746073),(1024,963850593868234838),(1025,43433863667734),(1026,932356185352691847),(1027,409860005374976025),(1028,1062964424447901884),(1029,80273610948698),(1030,554659403109416271266494595119),(1031,837749804301860922),(1032,576527279267217495),(1033,1026944424931295426),(1034,16376365243),(1035,136355684114605),(1036,123705258917912),(1037,4340945734234271566198495974178830),(1038,614085965197944030676166000662),(1039,1876188),(1040,963857192078991494),(1041,1117015867252219958),(1042,576527829693849647),(1043,932341891634380959),(1044,14315123807345938333762),(1045,12550815898),(1046,1876156),(1048,1058448728581857446),(1049,788217356300238987),(1050,842269348257251467),(1051,128656685785178),(1052,133606502006963),(1053,932341340804694166),(1054,132503769120943),(1055,8929264525865199591447),(1056,8302030243596516327454),(1057,73145620410326269577912349),(1058,1085491220087185486),(1059,1117015863494451230),(1060,136355549806721),(1061,136354475286582),(1062,62871780463815627174445190),(1063,1035945575462789254),(1064,121503618965521),(1065,265742617940377622),(1066,132505983885488),(1067,1080992564033478686),(1068,1053955573106466846),(1069,70730425516595134570651674),(1070,601709890642776143012215996550),(1071,463924642386993199),(1072,8633787858466026315806),(1073,70729023428980979902242951),(1074,66526963794008),(1075,1008892084880662555),(1076,1117019166458519654),(1077,842269899086880907),(1078,4058499894839557218318),(1079,463901001343385614),(1080,846779546028286105),(1081,279255614570602518),(1082,10603716663),(1083,136901815558313),(1084,8486340030308973068315),(1086,131957100232815),(1087,14765433011),(1088,1053965469784858720),(1089,1080987070167130256),(1090,136351858401432),(1091,851247403742150698),(1092,1085496717980967118),(1093,132506923434153),(1094,134156593750236),(1095,16710811702),(1096,118761685803158),(1097,126449877377063),(1098,126453568815128),(1099,968387732895285383),(1100,30238650351638),(1101,7651246166),(1102,1053965471932342368),(1103,102816753819802),(1104,25840603807761),(1105,752161617823416390),(1106,1053941280395296874),(1107,1117025761045717165),(1108,463901001410535438),(1109,8892375592454631850127),(1110,9150593954294085918775),(1111,711654509138894875),(1112,85771504017439),(1113,4501523521823851372599),(1114,8053899350),(1115,569508638951706712825812877359),(1117,842270997457633426),(1118,62265509097479318171500558),(1119,74962034901242087692312619),(1120,36876480744838482845556778),(1121,132506722107567),(1123,4464503913093844484121),(1124,8633913992245169733770),(1125,806178421918326806),(1126,752135226389880854),(1127,7969961829222340280455),(1129,133603213615274),(1130,4722911482202070376473),(1131,132506923376816),(1132,1085485721589465289),(1133,409875398537764893),(1134,33249260347934903093248014),(1135,68915671633582329186009230),(1136,12550750362),(1137,87421510336535),(1138,1117027414004408500),(1139,8892389114799325806786),(1140,123160135016604),(1141,129207784136843),(1142,72846488503903778604712080),(1143,8670987641421523443881),(1144,34155733482338971839356953),(1145,74055598822494788432560322),(1146,132506923581610),(1147,3800308533151081578543),(1148,6862891406993763065878),(1149,7490224873471770607772),(1150,1085490669324083278),(1151,544999333096251417),(1152,1058448728581857422),(1153,12550815914),(1154,32437673607190),(1155,8892389116999087227068),(1156,8412728726839155589314),(1157,252231819058208793),(1158,544965794837291033),(1159,1008923428546789520),(1160,15839494325),(1161,103915594293390),(1162,96218677321870),(1163,599233708111389552671066538156),(1164,3948017612972643049501),(1165,770174366729855055),(1166,4243161012903638130713),(1167,33248374904215516744073233),(1168,4243233079294842822703),(1169,4280162589091381600311),(1170,833200019615399958),(1171,1058442130840731787),(1172,932356186829086879),(1173,1085491219147604166),(1174,74962403921718345767469234),(1175,102815948423322),(1176,15839469781),(1177,1089970077414260850),(1178,50031738740758),(1179,391843957598208031),(1180,783705503623798799),(1181,131953878589552),(1182,391847254522282009),(1183,132506990739625),(1184,136355549028442),(1185,436897548205604886),(1186,5829873722920827797518),(1187,68915671633577930871070874),(1188,576519582283063358),(1189,134702725243050),(1190,355818457503318033),(1191,32437673631766),(1192,117651435413530),(1193,1026941673333424296),(1194,1085463728604979342),(1195,702640713217318928),(1196,64987400589595533726965899),(1197,355818457503285265),(1198,30238650351641),(1199,8634008580482332352650),(1200,131953073193023),(1201,132502896558222),(1202,579425458483167335003517681831),(1203,16712024187),(1204,102815747006621),(1205,1121499673859096746),(1206,47832447049742),(1207,72846451646456524242059458),(1208,15705071739),(1209,136905507045564),(1210,11678236735),(1211,544997684231815238),(1212,8929070907372690718783),(1213,56220363553628550863249430),(1214,1053956675907190982),(1215,128656685883470),(1216,8892371083905390207145),(1217,968370137823658119),(1218,9150593965844059193473),(1220,74962256091017690671734811),(1221,1117024658647949328),(1222,62128917250127),(1223,508960090045489169),(1224,544988887064920134),(1225,15839494331),(1226,391847256132935694),(1227,16376365229),(1228,134156593365165),(1229,102816418201768),(1230,414381199000559645),(1231,614092012594657280801826685106),(1232,121509860958346),(1233,117657944973335),(1234,1117024659453255708),(1235,409875398806396959),(1236,7158129430352400441490),(1237,576514084523597841),(1238,9150670551227517247617),(1239,8855148803294063091727),(1240,1117024661466521658),(1241,8670987639222433071242),(1242,73148277191870781856546838),(1243,113813011087375),(1244,409844610467282958),(1245,396364601467985990),(1246,6936818042707483484191),(1247,34156212899501764597915662),(1248,132506923532469),(1249,8671005639326553186472),(1250,8670987641421523443850),(1251,1062978719844114637),(1252,247723820109209614),(1253,576523981403512894),(1254,132506990731433),(1255,1094477525197996179),(1256,927828394523099279),(1257,1117024659587473438),(1258,806211411226935378),(1259,914326942295179403),(1260,549472143847800858),(1261,53332287078425),(1262,355814610286403609),(1263,128108541042822),(1264,1040428282691272873),(1265,8670843516337842946223),(1266,103366643761299),(1268,101716369547318),(1269,409861653031788558),(1270,8892389114799929802932),(1271,134706416214162),(1272,1049399193229869094),(1273,6309335972843526832202),(1275,72541157491510106468532255),(1276,128658296397871),(1277,1117026862771798136),(1278,134702792351920),(1279,7158124910807975280774),(1280,113812541137055),(1281,698125016411553834),(1282,1761403),(1283,8634085135073625366571),(1284,62871780211578860045393958),(1285,896276805899272230),(1286,1099001468609331356),(1287,8855274904080005603375),(1288,15705350267),(1289,644071375254183978),(1290,1058470170803470504),(1291,132503702012077),(1292,4243246591743059877926),(1293,4058499894839288782865),(1294,117657945956491),(1295,1035951066040360999),(1296,1089974476467544234),(1297,5030634339535196795098409977036994),(1298,12483674158),(1299,4665345431140046061065999055306766),(1300,4766859013517517274544288597885006),(1301,129207784546474),(1302,927828394320977935),(1303,8855364976075170578495),(1304,4665484109443757495728421985124487),(1305,133053994713211),(1306,72543814246043469027745880),(1307,3210012722242284470297),(1308,8412553066109837049979),(1310,3800295021802108084246),(1311,1035926882221416550),(1312,711639118056898590),(1313,8412526042313250930856),(1314,837768498281513018),(1315,98967590600794),(1316,12482986047),(1317,64683361205123623791747102),(1318,123157785567328),(1319,128653464518719),(1320,12483543103),(1321,36876480686282890522845210),(1322,1117016413249675294),(1323,1892438),(1324,7158183480145401471146),(1325,1053913238821748833),(1326,85765866643470),(1327,133055739748507),(1328,810742502202261534),(1329,770182610449481754),(1330,1117025764334076084),(1331,1121493075983941800),(1332,1035924683063902376),(1333,7158151948349799022735),(1334,2039894),(1335,102816753819818),(1336,101716571013289),(1337,74961665642051956468334630),(1339,47757034504805478029271062),(1340,16242319533),(1341,1103507265045233832),(1342,3800466176732373311510),(1344,508960090112909329),(1345,9150287705671201398812),(1347,95667175809040),(1348,72846340947976033335263408),(1351,1099010266178748588),(1352,8264979100320718872634),(1354,132506923630768),(1355,73753330280427306270163115),(1357,1117019159478525991),(1358,1085495067438088337),(1359,1058470170803527855),(1361,36876296268389995665547306),(1363,123155906297919),(1365,36573806464468972835561497),(1367,810742502202245148),(1368,96768768532615),(1369,8892141388779454971934),(1372,1013431425616298014),(1373,8633913992795529773222),(1374,1053944579802652841),(1375,12550865072),(1378,16175112368),(1379,96768768688143),(1380,1085466478122352670),(1382,1116976276444995638),(1383,136901748457641),(1384,72846193360509896266252482),(1385,74959009283906837427200087),(1387,74055598840513034964295874),(1389,517963990832963606),(1390,5829855740962542395422),(1391,1117015867252736089),(1392,594267439737468380210417491995),(1393,8634085150470546735193),(1395,12349464749),(1397,127004197142558),(1398,128104850071694),(1400,9150688561780017922200),(1402,70730536080009972552138919),(1406,1080962878159519856),(1407,792729753027199111),(1408,66526963761232),(1410,15235178663),(1411,9150684070826116341912),(1412,128657693171867),(1413,1116996073493471384),(1414,136905037275306),(1416,15637995687),(1417,86867861291024),(1419,8707921672960638042284),(1421,6309142291667310993422),(1422,134155519623325),(1424,102265185591326),(1425,134155519795381),(1428,8929233055646141317142),(1429,896269658066968598),(1431,71032804635587153480974530),(1435,932341340804661275),(1438,70730683680984159992774825),(1439,96768767647783),(1443,247725470450499606),(1444,132503299317935),(1445,1085496718316142761),(1447,72846340947968886174138544),(1448,102816149766297),(1449,1049465168827113642),(1450,68917073743777711762563266),(1451,70376462598203),(1453,265742616665235481),(1454,136905506914492),(1455,4501523500931586908186),(1456,15235260584),(1458,1053944577990287390),(1459,136352126795896),(1460,136355146326136),(1461,128658296496230),(1463,8855491099955487432747),(1464,1080963428250927248),(1465,7600896314764337471503),(1466,1089973375009251358),(1467,837755296758882318),(1469,1053939631262097546),(1470,70727916309038398219673631),(1472,136354475286618),(1473,16174743725),(1476,12483256374),(1477,132506923622569),(1479,1116994970222583835),(1480,9150422813660022513722),(1481,74961001559291693955293276),(1482,3800421136337515962385),(1485,8892389113697733558444),(1486,74962330125735402503880878),(1489,9003074080642455732428),(1490,1008908581582118970),(1491,8855504605810728960144),(1492,132506722107565),(1493,71032730677460326423969948),(1496,7895909108658951888924),(1498,1035913683047768091),(1499,67705675587508867499802646),(1500,9150593984536695742522),(1501,1053968769125048378),(1502,1053968767111782428),(1504,1117025764669923533),(1505,508932599234945041),(1506,128658297176175),(1507,932352336927637648),(1509,272379149696120355717663416337),(1510,126456320450662),(1511,1080990366889271354),(1512,1080990369439408224),(1513,770182610516664370),(1514,1008859097048801307),(1516,1116958684795871261),(1517,8633913992243559088167),(1518,86871888060443),(1519,5829873755908324417586),(1520,3948017612972643278877),(1521,3947959048583220944913),(1522,1117024664419311718),(1523,1117024664419237999),(1524,45943424333390410040934422),(1526,279253415547322393),(1527,837749804301860987),(1528,8634112134683976319087),(1529,1035907082286850064),(1530,74962293200719307437891782),(1531,8892389113697934983342),(1532,1035941176476033082),(1533,72846193301955953345216706),(1534,1053968767246000158),(1536,70729761217633499822145562),(1537,73450656103665879947215002),(1538,1116994424494424221),(1540,7932942221043364503687),(1541,8412728726288929980610),(1543,13960339651),(1544,5030634338326197174999436398035138),(1545,596756620582909860518079094978),(1546,510084796982914326715280252970),(1547,616567892894588971334980010152),(1548,1080990361922691111),(1550,128653062004760),(1555,409861653031788566),(1557,109407313256470),(1558,463901001544753174),(1559,116004383023126),(1561,5829855722268092940312),(1562,7895918115855454847000),(1563,69520835398016121264390166),(1564,69520097528291110731694167),(1565,599235825465752493527372775618),(1567,510084495378747827149696221318),(1568,9187505471139035340972),(1570,6862900449933185990743),(1571,279249017500778513),(1572,580990743364321294),(1574,1121529360673013935),(1575,136904298684591),(1577,85216312156182),(1578,114907555831896),(1581,1089933785946120219),(1582,1089999761274945598),(1583,8929264525868018638935),(1587,136905037275338),(1588,806231754541260942),(1590,279249017500811281),(1591,599219805427561476992711934087),(1595,1085497266461343889),(1597,121504625598552),(1601,106665178685613),(1603,85215842394137),(1604,62128917282833),(1605,6936818042705805565974),(1610,616563056637863154611190775996),(1611,1040445325121503367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577934 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194c33a81bd0efd 0x1bec1c5815b02ae 0x143c13f41bd84fa 0x9fe13e879d0f26) (w 0x56c33a88430d29 0x1de437d81570296 0x1c4a13fc27f00f2 0xac3d3438b98b6)) (q (w 0x29a2015c263038e 0xf16285856102ee 0x7f441380610fa1 0x2c441bb443984c6) (w 0x12f427b444f83fe 0x17843b6445f9252 0x234100845f0662 0x84c3ce445f84c6))) (q (q (w 0x117c3a68511096f 0x12da22fc26704c6 0x117c25bc7990a1a 0x19d222fc26704c6) (w 0x6cc22f84bb827e 0x84c13141bd837a 0x20ec64b80a288bf 0x1444287874d0f26)) (q (w 0x99c0e3845f0f3a 0x12f61318025106a 0x20ec08584e30629 0x12f414187a7011a) (w 0x99c1318025106a 0x6f405884ba897b 0x27620dec4bd0e26 0x19d4058802d0086)))) (q (q (q (w 0x1e40e38713027e 0x99c41381b30b72 0x9f2016c1bd04c6 0x209c021c1b30162) (w 0x20ea03cc67504c6 0x98c012886b0146 0x28e2278534804b 0x94389813f00f1)) (q (w 0x1e9c28681650f3a 0x99c131802d0f32 0x12d454a4025837a 0x98c02181fa805b) (w 0x1e7409f8675037a 0x99c012874d0a22 0x1e7414181bd005a 0x1d3428d87930a22))) (q (q (w 0x1da016c02504ce 0x1c4c4f181c713c2 0xa0c28d8793005a 0x1ce43c480250e9a) (w 0x960de826704c6 0x6cc3898c5b04f9 0xac11787d6805b 0x1e740128695005a)) (q (w 0x5942f287990a1a 0x98c13382830f4e 0x20fc62f89428057 0xde437d875f05e2) (w 0xac04280590aea 0xa0c012869504c6 0x226a015c2670f4e 0xa0c28a802b0872))))) (q (q (q (q (w 0xe2a015c2670f32 0x19e409880611202 0x5c44d86fb01ae 0xac012869504c6) (w 0x41413f402d8946 0x7f4021c1b30eda 0xb4012869504c6 0x9c4ef88aa80b3)) (q (w 0x9e4188901153e 0xc641b58b530a69 0x1dc02184f680ef 0x1bec013871300b2) (w 0x9434a8263002e 0x1e7428d874d0d42 0x99c01687930a1e 0x9fc38940178056))) (q (q (w 0x98c0fe89010366 0x1e9c28d874d060e 0x99c00b80f70f26 0x1a541ab86fa8057) (w 0x5c07b802d804a 0xae22f80178056 0x1e74287802d0f25 0xe2a015c2670056)) (q (w 0x1a5413181dd0f9a 0xac07b8017004a 0x9141068932805b 0x98c0e387cd052e) (w 0xb401580f7002e 0xac01286950716 0x5c1318267096e 0x1a542f38652802f)))) (q (q (q (w 0x1de40a5815b02ae 0xa840554017802e 0xddc61d40258296 0xdfc0f9831f15a2) (w 0xb9409288f50ff6 0xb62948b528057 0x23ca00bc0170df5 0x19041f74043873a)) (q (w 0x1b1a02cc6430c96 0x19442e3864f0a2a 0x190432586431826 0x281432684150caa) (w 0x15cc00b40778aea 0x44c02c807680f3 0x103432586410c86 0x1904325804a80b3))) (q (q (w 0x105420684130ae6 0x1de3ac863a8097 0x171c02c85170b76 0x1d5420a86550ca2) (w 0x12e025864f0ae6 0xe9420a85751821 0x192c320840d0096 0x193c48c88188097)) (q (w 0x10f41d286430912 0x18c42b986471026 0x192c0258ad108a2 0x21b431940598c82) (w 0x52c0d982030c72 0x13c446b802b00c2 0xbfc5fa837709f6 0x204c03e856f00b2)))))) (q (q (q (q (q (w 0x190432583a515a2 0xae2b986a10096 0x13e431887bb0c79 0x4bc27080fb020a) (w 0x16d43278487066a 0x1a8400b864700d6 0x193428d82e90ae6 0x181c31980670212)) (q (w 0x1f7c32184830752 0x52c025802b0892 0x1dc62e402b8aea 0x193428785730b8e) (w 0xac32886550aea 0x18e4032828a8097 0x18ec03b82a10156 0x19342b984910246))) (q (q (w 0x12c01586510aea 0x15bc0ae86071032 0x16607e84228097 0x143c2b98b57002d) (w 0x12c31e85750c9a 0x195401586510b8e 0x24c4212402b8ade 0x94203bc4fb06fe)) (q (w 0x216115858d167e 0x190c00f82151539 0x5a058c5170a32 0x2b6c00b41138ae2) (w 0x10fc2208828837b 0x98e2b58016842b 0x172c32a80450ca1 0x108c00b42678b92)))) (q (q (q (w 0x171c627865484fb 0x99c32482130ca2 0x9e43ef802884ff 0x100c40a824f11ca) (w 0x19542e386510aee 0xb1c4f18c4d0926 0x99c324802b04fe 0x9fe15086410c96)) (q (w 0xcc10785750051 0xa624988a704f2 0xaec32089e318b9 0x83e13f82a10c76) (w 0x4fc318844b0c8d 0xa4c2dd80f710ea 0x3643aa850d0492 0x194431d82a10c9e))) (q (q (w 0x2052141c04b0c92 0x1924141824110a2 0x181c328827f0096 0x824106899b0422) (w 0x322430342838426 0xa7458282008517 0xa2c324814b004a 0xa4440a843d023a)) (q (w 0xa843e681c70482 0x8344cd86510422 0x18ca100c2130412 0x1d640a584a90732) (w 0x84431d86410c96 0x7c40f982830c8a 0x92414980f71296 0x266c109820101b2))))) (q (q (q (q (w 0xa761508209041a 0x192456f838f1601 0x8041898655053a 0x19444cd86070506) (w 0x84c10682090422 0x252432142018542 0x191c31b88050896 0x278c327815f0216)) (q (w 0x11b431880f70c82 0x59401d83588507 0x190c3268527099a 0x83c28b85150162) (w 0x193c0a381090c66 0x19044f188a70ea6 0x205408e805f02f2 0x313422a889f049e))) (q (q (w 0x8041638a21038a 0x100c2bb403b8542 0xec14186490056 0x93c40a811d1612) (w 0x71413f864b113e 0x313445387531442 0x804163864113c6 0x1454460403b8542)) (q (w 0x6cc01d80290c9a 0x2884327875509f2 0xb1c4f18c4d08aa 0xa8432080170402) (w 0x21c3f5882a8077 0x4bc2a7405f826e 0xc6c4c08bc51036 0x14d4544837b0a7a)))) (q (q (q (w 0x93c2ae8279035a 0x42400e81870312 0x20b46418c410ae6 0xa3c07b8061058e) (w 0x2c615089e314b2 0x61c07b80610255 0x215c4e98a4082cb 0xb1c4168c4102ca)) (q (w 0x2c452c828f03da 0x15cc1508c8313c6 0xa842a58a8e8163 0x594084846882cb) (w 0x15cc00e82251866 0x59615082c704c2 0x59433e807504b5 0x184058882b044a))) (q (q (w 0xb1c64189e304c2 0x2c62b981870542 0xa3c4cd855f0311 0xa844168947033e) (w 0x7fc02f80b082cb 0x320c52c81c502ca 0x1ba202fc2a1058e 0x17a058c61300ce)) (q (w 0xa841638c830ffe 0x4dc09586828403 0x32c0b281ff00c2 0xa8416387ff0c82) (w 0x3dc10086e7003a 0x29c446987288257 0x29f4392420f8522 0x1a0c0f1814b0e32))))))) (q (q (q (q (q (q (w 0x20ac39682251216 0x59409581ff0ae2 0x190456980cb041e 0xb1c130882d0ffe) (w 0x4c00780090542 0x8042b5801d0dce 0x3dc33c86828257 0x5dc4428c030286)) (q (w 0x8042b5812b0dce 0xa84416801d058e 0x234c2af8a968257 0x84c10682091336) (w 0xdda095c2a10256 0x28341ad88831452 0x2a7c05589a1026e 0x1f3408e88eb004a))) (q (q (w 0x249a0b2c8150542 0xa443e6804f160a 0x184a027c2a1038e 0x4dc33242018fb2) (w 0x13c0b681910f9e 0x27943b081650d42 0x1f340e3811d0522 0x4ac1508815151e)) (q (w 0x1a2a027c2130422 0x26d2107c6971602 0xec56f851f0196 0x212400e812b0286) (w 0x21d41008aa684ff 0x80610783990f1a 0x80441188750b75 0x742ca884904fe)))) (q (q (q (w 0x3dc0f685650422 0xf6c15082490526 0x266c02782410426 0x2c44dc4201841a) (w 0x21d403a858f0f7e 0x52c0ad81870726 0x74095820102ae 0xa4c07b82410422)) (q (w 0x8344cd804f0492 0x92c25440758542 0x7c403a82a1105a 0x266c027894b03e6) (w 0x7fa027c213041a 0x1fc0af407586da 0x2c2408e8075026e 0xa444f824f102a))) (q (q (w 0x28840e387ff0aee 0x4ac02782c7189a 0x100c2df40758542 0x6b460785771336) (w 0x20b403a81b5073a 0x313451081c70ea6 0xa84095804f058e 0x100c00988ba80eb)) (q (w 0x2054150882d0296 0x1cf443287248163 0x61c084839283e7 0x6444ff4201803a) (w 0x80409b810b03fe 0x4740588adf03e6 0x93c07b8815087a 0x7140148b49113e))))) (q (q (q (q (w 0x28840e387530ffe 0x4ac02782c7189a 0x31342bb80750542 0xc8a027c12b009e) (w 0x13e095804f037e 0x172c50f87a30d15 0x2d1a03ac975003e 0x7c03a86f91832)) (q (w 0x172c377407592ea 0x99c32440b18df2 0x71611e876a8257 0x2994100c5890ff1) (w 0x75c163817d03b6 0x187a0edc2a10646 0x2c2a107c6891142 0xa843fc81d70ab6))) (q (q (w 0xabc4ae82708423 0x4b4336423d983a 0x8f60c3855b047a 0x25d411e856b160d) (w 0x24bc027887d01ee 0x2c2a11ec1db0422 0xa844c98b5d174e 0x23ec0d5424182ee)) (q (w 0x574120811d047a 0xa84108892f0522 0x285a0d5c1db009e 0x56c0d58045110a) (w 0xdcc3d541ab8296 0x90649c812e847b 0x50c0d5823d0039 0x1bba11ec27704c2)))) (q (q (q (w 0x20ac112874f0fba 0x6ac00e823d01ee 0x1eaa11ec2610286 0x212449780f71022) (w 0x20544cc87f9087a 0xa8400e823d0aaa 0x8f613b81430356 0x1a5c31780d7188d)) (q (w 0x7413b823d0dfa 0x50c0278253003e 0x19e4120423d82b2 0x90434d868a8483) (w 0x25cc07b843d1092 0x75c0ef892f1326 0x56411e8abf1706 0xa8400e82530286))) (q (q (w 0x6ae0d581db009e 0xa4455f81df1071 0xa840ed81ab0422 0x77c2b5827883bf) (w 0x5f40bb81db0356 0xcc4230820e8357 0x10f400b801d09de 0x25d400f81870c1e)) (q (w 0x2b3c10d859f009e 0x15942b581ab1336 0x744005823883b7 0x15943d481db0142) (w 0x15ac0d5804f0542 0x1d42ca89b483b7 0x23c1fb847d094a 0x4c10d856d0b22)))))) (q (q (q (q (q (w 0x6940d481cb000a 0x266c3d48239159e 0x61c027856b105a 0xa840d581db151e) (w 0x203203ac225008a 0xdd4474830d0062 0x72e07384ed0396 0x6540e5834509ed)) (q (w 0x27c04c809d0ada 0x2afc5d3815d02a6 0x1d40bc8243045e 0x13c4ba801f0c1e) (w 0x6ac0ed8a8f022e 0x2ea03ac0450542 0x95204cc3df015a 0x11f40af409d84de))) (q (q (w 0x6940d4821b0b22 0x26404e899b159e 0x76c03a8293023a 0x164203ac1ab0542) (w 0x2b3c0d281a907ae 0x27e0a5899b141a 0x4fc1498099013a 0x4fc04f40998542)) (q (w 0x51c5d3409d8542 0x2740bc8243157e 0x26602281170132 0x2c0e889c708ad) (w 0x5aa04ec3dd13de 0x15b416f8b2f1462 0x4dc09a845711d2 0xa4c05085ff0216)))) (q (q (q (w 0x6740d3814b013a 0xf744cd87a9159e 0x4fc04c85650b3e 0xa84416860f00ea) (w 0x1d62b581ab009e 0x150c0f483b51125 0x1dac2e587628133 0x7c06d86d2813b)) (q (w 0x276c31d409f8da2 0x258454382b91502 0x110c14540bb8562 0x14ec1ff8bb10c8e) (w 0x181c3ec865081b7 0x1f645f981e8832b 0x6940e286f8834b 0x7400b80db032a))) (q (q (w 0x18442ca8b9481b7 0x1c9450f877305f6 0x27c05d80db0c42 0x52c09b856d0f5a) (w 0x5c022801d027e 0x20b40d988150ac6 0x266c567821b0406 0x6ac05084ed0526)) (q (w 0x1ae43d48993009e 0x27e150856b00ea 0x36e31088a10d15 0x2284319898f0d25) (w 0x18ac478860a832b 0x65610781950c0e 0x161c0098c950745 0x65406d8157021e))))) (q (q (q (q (w 0x15441681b3102a 0x7c15086b90f52 0x15b402287ad12ea 0x74149809f030e) (w 0x86c150856b009e 0x1d435c899b159e 0x26408a409f8356 0x894049835b0152)) (q (w 0x5c0af81230f5a 0x19f2049c06b003a 0x1d445168c2d01be 0x17f420d8b55030e) (w 0x15b409080930296 0x2bc0e8850100ba 0xa3c00280130016 0x86c04f822513de))) (q (q (w 0x1ea456781b30406 0x1ae42aa85631336 0x15ac03a88151326 0x13c150882d008a) (w 0x2dc455f405d8356 0x1d615087a91442 0x181c3178bf3118d 0x1a3a049c0df00ca)) (q (w 0x18cc33e86971556 0x4f4049c0930133 0x17f44ba81870132 0x174027801d0296) (w 0x90c0c48576813f 0x57404f40af849e 0x2be02e80ae813f 0x62206dc849072d)))) (q (q (q (w 0x36c087c55f0462 0x2afc5b8814712ea 0x1eb404f805d015e 0x287c53940af809e) (w 0x4562a5857681b7 0x86c1638261126d 0x1bb2049c0990126 0x24c37c863b11e2)) (q (w 0x2bc4cd82a1044a 0x61c04f80db0356 0x174027801f0132 0x61c04c8c8b003a) (w 0x174027801f0542 0x23a44c94093803a 0xde419f83ad09da 0x284148813706ee))) (q (q (w 0x51c150813f0526 0x31ec08a88148133 0x212456f81ab0132 0x27c027801f01b6) (w 0x266049801d00ba 0x7c06d8adf1656 0x7402e809f009e 0x194406586f8815f)) (q (w 0x1f64215861e8243 0x4842dd83e70fd2 0x2b7c057809905e2 0x7c06d87ad1092) (w 0x7402e809f009e 0x51c51a8093028e 0x7400f80db0126 0x27c02e884915be)))))))) (q (q (q (q (q (q (q (w 0x26344b04093809e 0x13c04980a90562 0x24e02e809f15be 0xac40a387e3150d) (w 0x10dc32340998212 0x17456f863104ce 0x2be0c3813f013e 0x4fc32f84370dd9)) (q (w 0x2b7c05780cb1096 0x61c00e809f00ba 0x2bc35786ee815f 0x1bba057c09f003a) (w 0x7c3bd8a1f0d5a 0x17456f80930132 0x266057804f013e 0xb1c0d684b11335))) (q (q (w 0x2be15082210696 0xdec40a843d08e5 0x6b405085350a96 0x266c10e82c70f0e) (w 0xa844168577021e 0x2b7c04981ab009e 0x24e04c809f00ba 0x74566857104ad)) (q (w 0x2a3a04cc05d0126 0x27e05080330492 0x1b140a588a10cf9 0x264377804f0c26) (w 0x26604c86ef02ba 0x20c0a584370ddd 0x61c09f86ed0cbe 0x7402e8acd0132)))) (q (q (q (w 0x36e46580a08133 0x98406d41219696 0x13ac61584c081b7 0x36c2b88a2108aa) (w 0x86c163819f035a 0xd1206dc9750542 0x31ec4a9413d89da 0x3dc433882b0313)) (q (w 0x2b7c150882d025a 0x6560d5805d1092 0x264c375834f08ad 0x25d40ca413d827a) (w 0x26456f818701b6 0x74027805d0126 0x5740a981470356 0x266c0878017176e))) (q (q (w 0x51c56f818701b6 0x174049809902ba 0x6560d5801d009e 0x65411084b1058d) (w 0x2b7c0c380db1336 0xa8400e815d028e 0x24c02e81ab009e 0xda42c140db8132)) (q (w 0x656020876f04d6 0x6520d2cadb0edd 0x2ca45f4804102e2 0x2b7c04c804f003a) (w 0x5c6087801700ba 0xac44a182f1078d 0xb1c130819f0242 0x266c10e84cf1696))))) (q (q (q (q (w 0x13c150801d02e2 0x2b7c04980990356 0x31541ec412180ba 0x624050417184ce) (w 0x294c3234189905a 0x92414980f700d6 0x62414f8419087a 0x5c44cd810f002e)) (q (w 0x484065864904ce 0x13c150801d15be 0x264049805d0356 0x1f2c0218c3a8243) (w 0x1dc27d829f0832 0x15c402e82a1105a 0x96a021c0930242 0x1dba03bc96d14aa))) (q (q (w 0xfb41da86470802 0x28b403b417187d6 0x5e44a9847f0d76 0x1d6406d882d003a) (w 0x52c0c385fd0132 0x48404985711782 0x10c050822500ba 0x245c150804f0356)) (q (w 0xa842b880430142 0x10e04981ab009e 0x13c04f85710125 0x1740d580430542) (w 0x1304178817080ef 0x6740d48a6509d6 0x48600b8b710446 0xa840908925058d)))) (q (q (q (w 0x89403b857100ea 0x24c02e81ab003a 0x2643ac804301b6 0x26f40a58187009e) (w 0x1de04c801d0542 0x1dc3198a770d2d 0x52c0c38571002e 0x1de049805d003a)) (q (w 0x1a5c34587c51601 0x1f644ab87e88243 0x19240658b2882e3 0x1fa40b887d48313) (w 0x74090813f0312 0x212456f80db0132 0x15c4021805d00ee 0x311c30e40938126))) (q (q (w 0x7c4d181231092 0x26415d805d0086 0x36c03b8093009e 0x13ec09e84ee8087) (w 0x6741b1819280bb 0x1ffc0a18abf029e 0x1de021804f0356 0x2084190841d09f9)) (q (w 0x14a426082d306c6 0xa3c43f82470546 0x43c2bb805d0142 0x20b4022821d1336) (w 0x50c0ad8abf029e 0xa840d587ff00ee 0xdd202ec043009e 0x13b43dc830f075a)))))) (q (q (q (q (q (w 0x27c3d484c10a02 0x13b416d40938aee 0xddc5168bab0133 0x23ac280808f075a) (w 0x454547409f803e 0x1eb4427809f0142 0x262049c0930ae2 0x15c42578099945a)) (q (w 0x283419083790ad2 0x5cc4f280ad09da 0xb9428588eb011e 0x7c04982dd05c6) (w 0x262047c82104a6 0x1ee45bd84ed0b9e 0x15b44b587ad00aa 0x80c129801f011e))) (q (q (w 0xd8c11181a916e2 0x5640ad8abf029e 0x6ac3ff80770286 0x174021804f0542) (w 0x2d42a589ee80bb 0xd3c47482ee80ef 0x1dc05084ef0f96 0x1744c985a907ba)) (q (w 0x6ac0ad814f105a 0x176021804f0542 0x2fec0d98a2d1179 0xf744a58b71027a) (w 0x20b44c985a914ca 0x80c129801f029e 0x50c0ac815b157e 0x13c15081ab0ffe)))) (q (q (q (w 0x13ac03a408f8086 0x1a8425c808f09f6 0xb643f384930c1e 0x10c027815900ba) (w 0x2fcc12f405d81ee 0x1a3c2b8806a80eb 0x144c2e585bb014e 0x6cc33e86930d16)) (q (w 0xaf4107408f91c2 0x15c42b680170c5e 0x1d4311860d0c2e 0x2f0c309860901ae) (w 0x89447081b3003e 0x26bc4ca40759056 0xcf400f80750df2 0x1d6101801f011e))) (q (q (w 0x23a407683d709f9 0x14145bd800308ae 0x8bc12381170832 0x8742c089530492) (w 0x174470882b00ea 0x2afc0ad81590286 0x10c129814f0ffe 0xa84416804f0356)) (q (w 0x2f2c3714043803a 0xfcc51286130dee 0x4c407c862480bb 0x22843044075825a) (w 0x2dbc2e58a06811f 0x24e51288bf008a 0x172c31780450c55 0x289445086210b92))))) (q (q (q (q (w 0x23c1f980748133 0x2894101805d01ae 0x1d62e58a5a80bb 0x52c34888af12b9) (w 0x1d43ba86f702ae 0x193a04fc769011f 0x1dd4387809f02b6 0x2574348409f80ea)) (q (w 0x3dc0ad814b0c9e 0x1d43ba86f711c2 0x10a04fc1b3013e 0x79c04940ad8ade) (w 0x2d605688488127 0x12a06dc5b7188d 0x1bf2076c187018a 0x36a087c6f90b8e))) (q (q (w 0x262c4e9810f01da 0x56c0ae814b015a 0x123c33f40db816a 0x5740a5863d0c2a) (w 0x36c23d809302b6 0x36e04f81bb0b6e 0x16dc049815d12f5 0x12a08ac09f0376)) (q (w 0x314c470404b82b6 0x4560d981150b6e 0xe208bc0450105 0xfd407a83210046) (w 0xfdc0f984108047 0x474282815f0046 0xd541518247087a 0x8842b9899b12a6)))) (q (q (q (w 0x240c50b8abf043a 0xa84416804511c2 0x15c447b88688047 0x89401182611442) (w 0x12c1508903008a 0x31405f81230b6e 0x45c08a80d7003a 0x18f2011c1b301b6)) (q (w 0x314011809302b6 0x6ec06d8117022a 0x15cc5104023813e 0x12e02182a10073) (w 0x10f446c8c010d11 0x2b244a983451572 0x12c50b8abf043a 0x10c48188e101ee))) (q (q (w 0x36c0a5867f0d1a 0x8c0d9809f0376 0x121c50583f48097 0x283443483d70316) (w 0x92400b83550aea 0x8644cd89530ae6 0x36c08b85b3043a 0x20b44818969013e)) (q (w 0x238409a80430542 0x8c42380930366 0xe455f40238096 0x6cc15080430046) (w 0x36c022804b0126 0xe626189208047 0x4aa025c0750ee9 0x16cc0f440758286))))))) (q (q (q (q (q (q (w 0x21a2049c2030b6e 0x212c049818b0aea 0x211a04fc023008a 0x212c06b80cb00ea) (w 0x27e022809f003a 0x15c411d80b318d1 0x16cc54d81eb00c2 0x97a059c0450b6e)) (q (w 0x2cc42340db8b6e 0x212c06d81e70132 0x2ce0118225008a 0x172404c881d108d) (w 0x79c2db80430166 0x212c1108203044a 0x21a42ba809f008a 0x212c04f80db0316))) (q (q (w 0x1a9a04cc225008a 0xb5430c892b123e 0x24169800f0026 0x312204fc5b70b66) (w 0xddc51640b38406 0x16cc0f580db80c2 0x52c11082030b6e 0xc1460540f59646)) (q (w 0x62c0c3868f1212 0x56c2db825904b6 0x18cc135814b0cfa 0x114112867d0d2e) (w 0x187a08ac14b02b6 0x19430386090812 0x8840f380b31272 0x3d2090c15702b6)))) (q (q (q (w 0x27c0c08b23022a 0x2b2409082030442 0x29ea04fc14b0242 0x14142d740f58942) (w 0x264011809f089a 0x26610e821901ea 0x1eba04fc0c50055 0x2dc208ac5b70b66)) (q (w 0xd3411b812182ba 0x5743d7898a827b 0x4f44e985b70b66 0x264101802303ce) (w 0x3b4450898a827b 0x274c087815b02ba 0x26409e80430ade 0x2c5bd40ed8296))) (q (q (w 0x36418987a913de 0xc4c11b413d869a 0x3b4424834d027a 0xa2204cc09903ce) (w 0x202429940ed9312 0xe601c8868827b 0x90c11b88a7122d 0x50c2f6812a82e7)) (q (w 0x74130884b0b6e 0x62449b88468313 0x212c0b98573003a 0x98411281e7008a) (w 0x21220c4c099058e 0x2b411b41938ad6 0x90c0c488490326 0x5ca0c4c099058e))))) (q (q (q (q (w 0x5ce1218237015a 0x262c08a820713ed 0x8c2b589d3021e 0x5740a5815b04c2) (w 0x64e2b98c34822b 0x16dc2d9890b144d 0x197c2db8452832b 0x6760a5867d02ae)) (q (w 0x6d45168193032a 0x10d42b88279035a 0x5740b98539022a 0x90c0c4815b0296) (w 0x8c0f382c704c2 0x26c204cc099044a 0x28f208ac9d314ba 0x26c400e8be501ae))) (q (q (w 0x15c40a589d3021e 0xa8411b856b0ae6 0x5ce04c8245044a 0x19fa0c4c56b046d) (w 0xa6411285b104a2 0x26415080230296 0x6566168c388327 0xd042b989510105)) (q (w 0x11411b814b0326 0x9140b982a1055a 0x172438a41738132 0xa840c441938e12) (w 0x64a0c4c2451092 0x16c4150804504a2 0x5cc0c48299044a 0x5a04cc0230132)))) (q (q (q (w 0x16c415f4173857e 0x69e10180a68313 0x6ae2db85b311b9 0x18f20ddc0650649) (w 0x24ac38c41c5818a 0x20a0e5c2d305aa 0xc441018751014e 0xbfc181831f030e)) (q (w 0x25f40ae814b0d76 0x204c22480450046 0x1a120edc44d02b6 0x5740a58a2d1392) (w 0x77e0ad86430dd2 0x127442281cb03b6 0x37c3f241db908a 0x2bc40c3831d01b6))) (q (q (w 0x141405085ab1212 0x14bc5d482030586 0x5743ef81b50296 0x2640f3815b073a) (w 0x72c0ef881f008a 0x15d460940db83b6 0x21320f4c7df103e 0x15dc26780070966)) (q (w 0x24b42d589970552 0x7a42128af107a2 0x5743ef814b0652 0x36c0ef815b073a) (w 0x79c0e581db103e 0x16aa06dc0450132 0x261417782a90ace 0x207c02285070a0a)))))) (q (q (q (q (q (w 0x24440ee898483b7 0x77602285ad0a66 0x10a429a849303e9 0x76c4c284cd0602) (w 0x1141ec81dd0a0e 0x237443441dd981e 0x16dc2d981dd03bf 0x23f4022884b0046)) (q (w 0x24444c241e981b6 0x16dc2d981de83e7 0x186c032884b0046 0x77e06d8045108e) (w 0x7ce02289cd03e5 0x41407c814f0cd1 0x6c41e0830b006e 0x24dc0c282610982))) (q (q (w 0x35c0c9822b168e 0x76c2ba801d0086 0x29e40f9865b0a4e 0xe6c42580170926) (w 0x7a40f38bc703be 0x114423861b00ca 0x77c2b880db11fa 0x5dc6028b82806f)) (q (w 0x2fb20d8c04502fa 0x5640a9812b0682 0x2bc423884b0b6e 0x79c1108c770a0e) (w 0x11406d88fd006e 0x7a40308a08806f 0xf6426188690316 0x11442585b30a6a)))) (q (q (q (w 0x2be10e80db11fa 0x1cf20efc5b31431 0x169a0f4c7250b92 0x287c0ef80170aba) (w 0x130c267852710d2 0xebc26841df808a 0x7ce496801d15be 0x64c36580170ae6)) (q (w 0x12c04c82a10b42 0x36c09580451096 0x1b2c00b41f589f2 0x2842d581930aba) (w 0x2640f3886903ea 0x14c427c814302ee 0x7a417785c903be 0xe6c1ca881f008a))) (q (q (w 0x23f40258037015e 0x1d8a0efc21d01b6 0x7456f80cb15b6 0x15c42ba801703eb) (w 0x4ac42585c903be 0x36c02280370286 0x128c0d288b483bf 0x83e44382c6834b)) (q (w 0x22d456f80cb0349 0x128c2b880170aea 0x50c09580451096 0x8ac1e7820e834b) (w 0x7ca107c21d0b62 0x83c00b85730aba 0x7ce022812b1096 0x64c107c2a10141))))) (q (q (q (q (w 0x77c0d2886903e6 0x2bc1ca839b05de 0x8c0f381770286 0x36c0f488fd0132) (w 0xde01b881f008a 0x1b2c4c2855f002d 0x27ec2d684f90a0e 0x12c434804516ce)) (q (w 0xdc5b383d50326 0x11406d81e70132 0x16b41cd81da815f 0x7a45b380af03ba) (w 0xdc06d88fd008a 0x1b2c0ee8868815f 0x13e40ed80170736 0x4cc4c289110852))) (q (q (w 0x23f402281e90096 0x2bc2e4803701b6 0xb9418f8a22815f 0x2b7c48e413389b6) (w 0x69600e884b0256 0x76e15582a91309 0x76c1ea80af0325 0x36c04c81e7006e)) (q (w 0x24c1634037808a 0x21a40c5805704c2 0x212c0ed80230aea 0x2e0202bc04501b6) (w 0x50c0228057034a 0x30bc4cf405781b6 0x32c4c280938abe 0x15cc00e8adf0fc2)))) (q (q (q (w 0x7a442580990ae2 0x36c0a1812b008a 0x6962ed80a0815f 0x2bc00b80570326) (w 0x76c04c81e70286 0xd2a02bc04501b6 0x8ac2fa40af8986 0x776022884b1702)) (q (w 0x7740c98a790141 0x12c04c81e70a72 0x11402b884703b6 0x15cc02141dd81b6) (w 0xb1c0ac805c83bf 0x744c2826d029e 0x76c2d985730fc2 0x24a02ec1df008a))) (q (q (w 0x261400e818715be 0x1f842b8857300ba 0x211c0f4809903ce 0x5c06d804500ae) (w 0xf4c5a7405783ba 0x167c163899f035a 0x8740bd80450b4a 0xf741e9899e80bb)) (q (w 0x15c402e85330a7a 0x5ec02281e90ae6 0x273401c405d843a 0xe6022884b127e) (w 0x7456f891d1701 0x1b2c09588690aea 0xb1c05082730326 0x12c01c84f90b4a))))))))) (q (q (q (q (q (q (q (q (w 0x8740bb80451096 0xdc02b805d002e 0x79c04c80db11fa 0xe64608868806f) (w 0x15e29982f31011 0xfe01f87570c35 0xf7416381ad0a6e 0x16dc2d985ad0b52)) (q (w 0x62c10e817b03d2 0x11442589cd10d2 0x16dc2d9803e80bb 0xfe425818b03d2) (w 0x211a049c1891095 0x243c1b2814700e6 0x15cc1bd803f003a 0xd6c04980170a66))) (q (q (w 0x2734434821d02f6 0x17415081930532 0xfe0228023006e 0x1a442381470c35) (w 0x16c4272405d80e6 0xcd45c040938b66 0x12c01b80230126 0x11401f84f901b7)) (q (w 0x36e02280da807f 0x7762d985b11545 0xdc02e80230165 0x27f44c240b3808a) (w 0x1140ed8a790b52 0xa1c36e41f38a72 0x50c0ac88470c36 0x12344c28b83110a)))) (q (q (q (w 0x13e405981f3002e 0x212c01f81db01b6 0x9e201fc037008a 0x114059c2c702b6) (w 0x29820f9c48d01b7 0x543d782118296 0x7cc10182210432 0x7ce2db85b3091a)) (q (w 0x229400a8be31489 0x37c2b88c36802b 0x56c0a58a2d030e 0x15cc00e892d075e) (w 0x8840ef80150abe 0x141c02280990406 0xdc1ad803f03e6 0x200c61b40158046))) (q (q (w 0x100c0ad814b030e 0x7449682d7075e 0x2642af84290ae6 0xfc01b835b008a) (w 0x11400a80b3105a 0x36c01f4015807e 0x240c5f0870081b7 0x1cc4390866303a2)) (q (w 0xdc04c81e7001e 0x118c047864e81bf 0x1da2047c037115e 0x23e27c808f09a6) (w 0x1b8c3868b730355 0x100c0ad808f0142 0x120421e845101be 0xd6c04c802303ce))))) (q (q (q (q (w 0x52c283849f006e 0x5400b80db007e 0x16dc2d983e0811f 0x52c01b835b0046) (w 0xfc04782210406 0xb1c0a58c14811f 0x1b542d485690252 0x11401185b70b66)) (q (w 0xfc0ae803706b6 0x84200ac015011e 0x2abc52285b10236 0xa8415682ab0552) (w 0xfc01180150532 0x204c1d284d4802b 0x10f422485a501be 0x8740bd8177007e))) (q (q (w 0x1c1a047c2ad002a 0xdc011870f03ba 0x37e52e869081b7 0x37c0498a5d0991) (w 0x1cc0348b1281bf 0x36c06f806988da 0xfc01b80230296 0x169c27c82ad0542)) (q (w 0x62c08b408f811e 0x36c113870c81b7 0x16dc2d981ef1126 0x52c03489cd0046) (w 0x54150808f0b42 0xfe2047c037007e 0x197a015c9dd0056 0x67206dc6130376)))) (q (q (q (w 0x37e01f803700e6 0x2640bb80a10055 0x56c0a5807303ce 0x23c06f815702ba) (w 0x16dc01b803f002a 0x13e426480928057 0x289c0a58691139a 0x52c015867d006e)) (q (w 0x16dc2d9803f002a 0x52c01b80690046 0x26fc3094015807e 0x5401185b30df2) (w 0x1c442e587088057 0x19cc2e5866a806f 0x19fc0ad81c4807f 0x172c27440698dc6))) (q (q (w 0x3f44a0408f95fa 0x28615483128127 0x1e4206fc2bf006d 0x27208dc7730b96) (w 0x15b408d412981fa 0x80c01180a70237 0x29c3e3419d802a 0x15b410180230296)) (q (w 0x16dc2d981eb033a 0x6740ae82030046 0x1a3c19680a6833b 0xa220d5c0150046) (w 0x29a0ddc5b101f2 0x19cc3378609040e 0x8ac2b681ab0376 0x5740a580150046)))))) (q (q (q (q (q (w 0x1a445041bb82ae 0x52c0dd86150cfe 0x2b42b5801702ba 0x6ee094828880d3) (w 0x201c202813f007e 0x15cc00b822b013a 0x9dc09580230b62 0x49c13141c5802a)) (q (w 0x2b401b81c5003a 0x98413b80690256 0x1a600a819d058e 0xae0f389390055) (w 0x184c37c80231785 0x1a400a80b102ba 0x6760a5867c824f 0x5403480b1024e))) (q (q (w 0x574015819c80d3 0x6aa015c0150162 0x49e015814b0ada 0xac14c80230311) (w 0x6ae034856b002e 0x16cc30a8a0f0b79 0x1a415080150046 0x5c06f81270356)) (q (w 0x5401185b10ad6 0xac03482a10532 0xdc2b5817281bf 0xa6400a80230b62) (w 0xae01580690542 0xae015815d01bd 0x274c57081871131 0x21240a5815b02ba)))) (q (q (q (w 0x55c5f280a7021e 0x43c01185710ae6 0xac00a81df1092 0x16c40764069802e) (w 0x1a44d8822b0046 0x37e00a802b021e 0x16c44d280930511 0x83c4d8822b0046)) (q (w 0x1a40f3809902ee 0x55c00a802b021e 0x8e00a802b1092 0x1a615582a90cb9) (w 0x52c4e981a501bd 0x8c034815b02ae 0x2640f3802b1092 0x283c45b4015802a))) (q (q (w 0x55c0ca40238b66 0x8ac2b78187003a 0x2b4011856b002e 0x52c0ae80450ada) (w 0xae19286e28047 0x197c33e8939015a 0x55c0ae81e70046 0x90c16340238296)) (q (w 0x43c40389408127 0x54163824f0832 0x1c042f540998552 0x257408740df9362) (w 0x2afc44f84b101ee 0x6040f3809901be 0x17aa04cc2a9002a 0x37e0a589d30d06))))) (q (q (q (q (w 0x17ac076c5c70ca1 0x37c04c86410caa 0xaa40c08023002a 0x133410f80348133) (w 0x3d41d2896f0912 0x123436a84511026 0x270420c82210f96 0x5f401181e709f6)) (q (w 0x26415480150302 0xd604c81e70242 0x1cf42e382050e69 0x2c6c278409989be) (w 0x4862ba804281bf 0x62c4c58a1b13a5 0x2f9410182170296 0x197440b8571058e))) (q (q (w 0x9e42d9810f00d2 0x49e00a8023006a 0x79c1f8899b1735 0xaac3c34173802a) (w 0x49c0b9817f0432 0x195201ac035002a 0xcdc4e940ed81da 0x55c0a5801d134a)) (q (w 0x3b409089b10aea 0x8c00a80351716 0x5ce24789d2824f 0x65600e857304f9) (w 0x5740a581731315 0x5ce01185b7021e 0x1e1c25f82a11739 0x6960bd821d08b2)))) (q (q (q (w 0x49c0d2817301d9 0x79c0118099006a 0x23a011c15b002a 0x27201ac27504de) (w 0x15542ad80171246 0x7400a80b10a7e 0x8c2b78043006e 0x167c58b4127808a)) (q (w 0x2b6c1fb85910c1e 0x5c219856b002e 0x3f40d480cb0ad6 0x50c01f82230256) (w 0x2c40f3813f028e 0x10c01b801d002a 0x11409380350ade 0x35c42941738046))) (q (q (w 0x5cc20241a58456 0x5c00e818b034a 0x15bc02180370ad6 0x46c01180450162) (w 0x2c208dc023008a 0xfc07e82990846 0xd408d82c7055a 0x15bc0218037024e)) (q (w 0x98c0228023013a 0x46e51b812a806b 0xbbc1a784ad0ff9 0x10641ee81e9120e) (w 0x76c27d882d0b5a 0xd400a88491716 0x4840c941278046 0x212c2d885410456))))))) (q (q (q (q (q (q (w 0x123400b84190aaa 0x20b43c38219130a 0x5427d8b8b03b6 0x5ce01180351092) (w 0x1740b9848501bd 0x49c2668ad711fa 0x1e1c20c820307ba 0x2e2c0ed882d0b5a)) (q (w 0x5427d81e90b6e 0x17601180351092 0x212c41681a70f0d 0x23d40d9805d10d2) (w 0x5401180351092 0x37c1508bf681bf 0xd4424801503ce 0x172433b40df8046))) (q (q (w 0x27c449f41278cd6 0x5427d85b316c2 0x212c434818b1092 0x37c2428023006a) (w 0x12344d6417380ba 0x126c35081730f0e 0x212427d805d01be 0x5600a8023006a)) (q (w 0x212410981e900ad 0x8e2db8015003e 0x2b7c49680cb0379 0x15d4095884b003a) (w 0x7a417783d31702 0x14141098ac50f0e 0x8cc41e824f1692 0x5400f8507130a)))) (q (q (q (w 0xd601188490b6e 0x211c3eb86a50325 0x23a419a813f023a 0x2b143c3804b1702) (w 0x5400f8b490426 0x23f421e88490b6e 0xd426685350736 0x8c28389850426)) (q (w 0x21242db8015003e 0x261441e824f0b56 0x5400f80230a0e 0x153201ac8490b6e) (w 0x16dc00a801f12ca 0x65c55888ce80af 0x16dc00a801f0426 0x77c460801680bb))) (q (q (w 0x21a453481b300ae 0x12c2d985b1006a 0x7c1098ac50f0e 0x141c27c85b7002a) (w 0xe201ac8490046 0x77c0d980170052 0x5e40e6887114e2 0x12c01184f9006a)) (q (w 0x84c41e8ac50f0e 0x7c2d985b11092 0x31ba011c5b7002a 0x1b5c1ce809113a2) (w 0x239441882e90906 0x77c46f87f10ad2 0x264c0ab815d0296 0x93c059819f105a))))) (q (q (q (q (w 0x7c1638023102a 0x2692014c5b7002a 0x3b44d889d316b6 0x52c05981cd021e) (w 0x7c0ab815b058e 0xa401185b7002a 0x30fa014c2c708de 0x17402a8363046a)) (q (w 0x2dc44f8a6f09b6 0x7c0d6804f0aea 0xd612185b7002a 0xd42e284b500ad) (w 0x14d429981ad1486 0x5740a58ac50f0e 0xb1c0ad888502ae 0x5400f847f08fa))) (q (q (w 0xa601180290b6e 0x274c4d284091281 0x55c014810f01da 0xa6011814b02b6) (w 0x36407a8c871055 0x15d42b986a1004a 0x43c0a589d3009e 0x824106815b01da)) (q (w 0x7c01482130046 0x274a012c5b7002a 0x269401ac14b16b6 0x56c076810f02ae) (w 0xa410980251362 0x8c2db8015003e 0x9604f84208047 0x309a014c0450625)))) (q (q (q (w 0xe62db815b004a 0x21dc0148157155d 0x16dc00a801f0046 0x5400f82090072) (w 0xc4c36640398b6e 0x8c022820910ee 0xe42db8015003e 0x156189808e8073)) (q (w 0x5400f820910ee 0x8c02280390b6e 0x2d440380368073 0x9dc02280b10256) (w 0x15e01c8023058e 0x23e202ec56b0045 0x1746268277004a 0x15c0ab8023058e))) (q (q (w 0x16dc00a801f0072 0x1b341008a6680af 0xe4163826f00ae 0x16dc00a801f10ee) (w 0x14241e240398046 0x16242d48a8f01b2 0x16dc00a801f0ada 0x191a02bc023008a)) (q (w 0x1bb4334870716b6 0xe4104805d189a 0x7c0ab802302b6 0x21dc52385b7002a) (w 0x8c02280a10072 0x2742db8015003e 0xe601180450072 0x824011887714cd)))))) (q (q (q (q (q (w 0x1762db8015003e 0x4fc01f85b10375 0x2c41158039080a 0x25cc00b8023008a) (w 0x5f402e81b30dc2 0x16dc00a801f10ee 0x1540118045006e 0x16dc00a801f10ee)) (q (w 0x11405a8023008a 0x15c57340558046 0x15e2db8015003e 0xe443b802914c1) (w 0x16dc00a801f0046 0xa602a814b00ae 0x7c01182c51881 0xe641685b7002a))) (q (q (w 0x29142ef89a70039 0x1c523856f0296 0x266c366800d0022 0x7c4168877011e) (w 0x8c02285b7002a 0x463ae867e801b 0x5c62285b70d6a 0x10c0c380230ad6)) (q (w 0x15bc0a58157003a 0x16ac21e802302b6 0xf5c2b68c1680ab 0x101409f845711d2) (w 0x7c43b801d134e 0x14042d585b7002a 0x27405880290b52 0x10c01b8023008a)))) (q (q (q (w 0x342b280550ade 0x3601c8023008a 0x47c04b834f00b5 0x7940e484f30b5a) (w 0x8240e0850303fa 0x5400f8029001a 0x319c424400d8b6e 0x16942268855069e)) (q (w 0x2344234023801a 0x64c4248a5d11da 0xab42db8015003e 0xa6030800d0542) (w 0x52c22482290229 0x18415082ad0052 0xaa41558a430c1e 0x1f2c011846b09de))) (q (q (w 0x16dc00a801f0b4a 0x23408a4029801a 0x7c2178053024a 0xa8415685b7002a) (w 0x101201cc061001a 0x2c404e803f11b6 0x112407380bc80ab 0x5ac00e805502b6)) (q (w 0x234045856f0222 0x1142b5823700a6 0xaa415680290072 0x16943e581c90542) (w 0x16dc00a801f001a 0x11fc22785a28053 0xb042db8015003e 0x1ed401f4039801a))))) (q (q (q (q (w 0xd0c01c809d006e 0x10f415082ad0662 0x7c00685a50392 0x11401185b7002a) (w 0x342d28c668047 0x2a52011c0290046 0xaac4c2884915da 0x5400f800d0552)) (q (w 0x201c4e940398b6e 0x20c4d8894101da 0x56c0a5847f024a 0xa8401480230072) (w 0xdbc1974023801a 0x68429880531092 0x126c1f8860f0346 0x7ec0fe84f309e2))) (q (q (w 0x16943e582a90556 0x342db8015003e 0x64c45888468053 0x57415082ad0072) (w 0x340148023028e 0x101419b8a6c80a7 0x14c0228037007e 0x5740a381590256)) (q (w 0xa8415680290046 0x151c00b4023801a 0x10bc49184ef0053 0x3415081931702) (w 0x155442484fb1096 0xeaa029c849111a 0x4940a086a101ca 0x7202ac8d709f6)))) (q (q (q (w 0x26c02a857300a6 0xe442481251716 0xaac011881f1486 0xaa42db8015003e) (w 0x12fc1c84039801a 0x116427d8b8b081e 0xaac011881f1486 0xe404c800d0552)) (q (w 0x14e2db8015003e 0xab44d280350105 0x14c07682a11362 0xd6006803902b6) (w 0xa642d88bd303f5 0x342db8015003e 0xd42b580170456 0x106c20b811a8073))) (q (q (w 0x13dc2d082d50b22 0x7dc0d18b0d1456 0x290c1158039030a 0x8c40f8c410552) (w 0x5400f800d0556 0x15bc00e860f0b6e 0x8e01a856b002e 0xdc0ad814b0e09)) (q (w 0x3402282a10046 0x16dc01a80610ade 0x147c015867c8047 0x18400682a10046) (w 0x52c0c389448047 0xab4011803f02b6 0x15bc00685b7008a 0x1012011c061006a)))))))) (q (q (q (w 0x56c0fc402b80ea 0x35c065802b0073 0x42015c56f003a 0xac0c482ad0296) (w 0xa6401181fd0366 0x7c2b580170542 0x11400685b7002a 0xa640c48037006a)) (q (w 0x8c0fe81b30542 0x114006856b002e 0x16dc00a801f006a 0x56c3e9863a8023) (w 0x147c058867d0dc6 0xab42b7801d0022 0x3401a80450542 0x291c02c80168023))) (q (q (w 0x2abc3668a450ad6 0x44109820d00d2 0xa642db8015003e 0xa8415482ad0556) (w 0x16145234011801a 0x15bc2b6801d147e 0x15ac00b8011114a 0x7c109820d00d2)) (w 0xaa415585b7002a 0x15ac00b822b001a 0x7c109820d00d2 0x8e00685b7002a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1540225),(8,1925249),(10,1056815),(11,1982578),(13,21270122634147627136059035694873698333),(14,1753174),(15,11677450286),(16,14361845782),(17,97315436585015),(18,1013393482733314071),(19,596758131813975853199575613615),(20,16443531378),(22,8892398124748231794858),(25,74962330121231250302075052),(27,1080987068354535482),(28,15101247511),(29,1089973925906153496),(31,1080987066341269532),(32,4243188036150737166358),(33,1753275),(34,2040049),(36,1035941726299480203),(37,128657893892202),(38,586846450401634976841080094856),(39,14362828975),(47,8965991420966701752472),(52,1117024661668167809),(53,1982587),(59,16443138203),(60,1761394),(61,74962034730069009176444955),(62,126458938499183),(64,549499634927362083),(66,435807788834585497722472038455),(73,103366241181872),(74,1085462078800461854),(81,8892267506061763010702),(82,136128400686889749762659555718424179056646),(83,463901001410535466),(84,639039),(85,73148683074316590988517534),(86,2039995),(87,132505043869801),(88,131956428775478),(93,72543814101932680071864367),(96,1085489020795371696),(97,1053965470590263392),(100,8929070911222122234002),(109,5756032701782938738719),(110,8634112168221564289183),(114,72846488553454369823391887),(117,72846451628441024945823924),(119,1053955572972249116),(132,16174530623),(135,136355549028406),(137,1892466),(139,16174293046),(140,8892357563211104788655),(144,1892539),(146,132506923434160),(147,1117015863360233500),(148,8855446032619575418907),(149,123155503915032),(150,34086941048854),(151,34086941048846),(152,34086941016078),(153,5030634339535307484578847582077096),(158,8892393603004246753456),(166,62569069307998211073687698),(176,80273610948643),(178,604187888038847884766223917200),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(184,5756032739720049729624),(186,873797843311214726),(193,8412526041763293757582),(195,117658348617751),(201,1117015865373499450),(202,387342557262569498),(203,126455112851590),(204,8892141388229699272872),(206,15099936798),(216,16174653597),(218,1085495068646301872),(220,851243555451494426),(225,1085496717980688557),(229,132506252238926),(230,1085469777194246313),(231,70730646913613845308473515),(232,1053937981860438154),(233,1053944578930204810),(234,1053944579064422538),(237,1117015865575145601),(240,1117025214175510701),(241,932341339932188702),(246,15704932475),(250,614085967227338109503159066649),(266,117269494288334069109948482),(278,932341341543014539),(281,1085470876437438617),(284,133052988022930),(293,13893132430),(296,549472143847866410),(297,11678195775),(305,2039922),(308,131957100691567),(312,128653464657950),(322,549472143847866394),(324,549471593488007194),(337,129754922918058),(343,15704481846),(344,123156980039743),(345,516155),(346,7600761199083632992344),(347,50031738740750),(378,1094507216307101742),(380,133053592002706),(382,132506923434129),(394,1053956125546889354),(395,15033688118),(403,313095504809186272934324138565507451306119),(405,537330963343554408828233695367),(409,8929282580402863816843),(411,391845605254864921),(412,481935193410887691),(413,11677671470),(416,837756402578743323),(418,914333540841504926),(425,1117025214175879373),(430,576514084724932637),(432,495439944778072134),(435,495439394686681102),(446,1089973925570625682),(448,83568923762711),(451,8634125667475641458857),(452,117269494288329120636485649),(454,123709890822172),(464,596756016009297069663049056450),(467,3800470679781707800623),(472,74962256289213459618529310),(476,599235522975863007959510802603),(477,12470404365078758055954),(479,576523981604741182),(481,133055135768722),(486,932341341542989959),(493,131957100494959),(499,48384350765126),(500,128655411290235),(502,47834259308566),(504,124806650757288),(524,134156593750204),(527,1026919682631073959),(529,517946946456313882),(534,38689205305893832251138073),(535,14027415695),(541,549489187821797402),(546,123314123386407213708361757),(556,9150670557277851328681),(557,896269657999597593),(558,62128917282895),(562,968387730009702535),(563,436899197137412125),(568,1053968764360220726),(570,9150593950447942991962),(571,70375254491216),(572,70375254458448),(581,194621209395299),(582,133606502006965),(584,1859799),(586,125903880405126),(587,517946396499173398),(599,126457662529583),(607,73451135930701871549268137),(610,8855473078960982540350),(611,2454431560583041301546289728946210),(613,102816686661805),(619,96768768434215),(620,8634112177563386011744),(622,9150666052577034363022),(628,1008905284121591904),(639,96768768565387),(655,1302582),(656,117572168528153037779877934),(676,1089973925906169995),(678,8744810635517526139046),(679,8486430102296889712670),(683,1085496717980852429),(684,1837534626517254196),(692,1117027414004367540),(703,117653784223767),(704,1085492866602901675),(709,102258205515803),(710,517946396499173414),(713,544983388365709337),(714,1080987069696835665),(733,70376932360254),(737,70376932360251),(738,72846414644858892733243558),(742,14351864145614343323654),(744,14942159955973048975366),(745,2039931),(746,15089887040847405711394),(747,576527829693874223),(748,1116946039942357079),(750,702645112874147868),(751,711649014735487006),(752,436899196600541213),(753,1035908187906162790),(756,1080944184179867760),(759,576514084456497177),(761,702641815480746012),(763,837755296758882326),(768,4501415426636164587551),(769,1053922586415644778),(770,15705358563),(819,132506520920271),(828,47832447049754),(829,7600896307067823054870),(844,123615100291544634567647238),(847,80273610948662),(848,16242229475),(850,414381198463688735),(851,927821796849270862),(852,1026919682631098536),(853,544988887132004369),(856,36573806509518714615291935),(863,222109000089699),(865,102816485294234),(870,98967590600758),(871,1085496716370075823),(876,68915671611059932532818076),(877,1117022462577901683),(928,927843788423544859),(933,131956832059503),(937,74962330121231250302116012),(938,16242262139),(940,15100010551),(944,129205704024239),(952,1035926881885814886),(963,1085496718114914480),(967,128655343706179),(978,508960089509019718),(980,1089974476467503274),(984,4058747620858488348719),(985,9150621011629736509529),(986,414381198463688733),(987,9150666047626010296409),(990,8264979067335235330075),(991,10603937855),(992,1035930175721955355),(993,8855473062466563088465),(994,8855148803293056737310),(996,549505682576826430),(999,1058448728514674830),(1002,1080949679992873053),(1004,62128917250065),(1005,15704998011),(1007,1085491220020134095),(1012,70375254491224),(1013,8965991420966902775942),(1014,1062978719843836079),(1015,9150670557827942711496),(1016,96768768655499),(1018,436879402505281550),(1019,67706708771832171680366650),(1021,132506923630800),(1022,132506923581642),(1023,102816753746073),(1024,963850593868234838),(1025,43433863667734),(1029,80273610948698),(1031,837749804301860922),(1032,576527279267217495),(1033,1026944424931295426),(1034,16376365243),(1039,1876188),(1041,1117015867252219958),(1042,576527829693849647),(1043,932341891634380959),(1044,14315123807345938333762),(1045,12550815898),(1046,1876156),(1049,788217356300238987),(1051,128656685785178),(1053,932341340804694166),(1054,132503769120943),(1056,8302030243596516327454),(1059,1117015863494451230),(1060,136355549806721),(1061,136354475286582),(1065,265742617940377622),(1068,1053955573106466846),(1069,70730425516595134570651674),(1070,601709890642776143012215996550),(1071,463924642386993199),(1072,8633787858466026315806),(1073,70729023428980979902242951),(1076,1117019166458519654),(1079,463901001343385614),(1081,279255614570602518),(1082,10603716663),(1083,136901815558313),(1084,8486340030308973068315),(1088,1053965469784858720),(1091,851247403742150698),(1092,1085496717980967118),(1093,132506923434153),(1094,134156593750236),(1095,16710811702),(1096,118761685803158),(1097,126449877377063),(1098,126453568815128),(1099,968387732895285383),(1100,30238650351638),(1102,1053965471932342368),(1103,102816753819802),(1105,752161617823416390),(1108,463901001410535438),(1110,9150593954294085918775),(1113,4501523521823851372599),(1114,8053899350),(1121,132506722107567),(1123,4464503913093844484121),(1124,8633913992245169733770),(1126,752135226389880854),(1130,4722911482202070376473),(1131,132506923376816),(1133,409875398537764893),(1136,12550750362),(1137,87421510336535),(1139,8892389114799325806786),(1140,123160135016604),(1141,129207784136843),(1142,72846488503903778604712080),(1143,8670987641421523443881),(1145,74055598822494788432560322),(1146,132506923581610),(1151,544999333096251417),(1152,1058448728581857422),(1153,12550815914),(1154,32437673607190),(1155,8892389116999087227068),(1156,8412728726839155589314),(1158,544965794837291033),(1159,1008923428546789520),(1161,103915594293390),(1162,96218677321870),(1165,770174366729855055),(1172,932356186829086879),(1173,1085491219147604166),(1178,50031738740758),(1181,131953878589552),(1182,391847254522282009),(1183,132506990739625),(1184,136355549028442),(1185,436897548205604886),(1188,576519582283063358),(1189,134702725243050),(1190,355818457503318033),(1191,32437673631766),(1192,117651435413530),(1194,1085463728604979342),(1196,64987400589595533726965899),(1197,355818457503285265),(1199,8634008580482332352650),(1200,131953073193023),(1201,132502896558222),(1203,16712024187),(1206,47832447049742),(1208,15705071739),(1210,11678236735),(1211,544997684231815238),(1212,8929070907372690718783),(1214,1053956675907190982),(1215,128656685883470),(1217,968370137823658119),(1224,544988887064920134),(1229,102816418201768),(1230,414381199000559645),(1234,1117024659453255708),(1235,409875398806396959),(1236,7158129430352400441490),(1237,576514084523597841),(1240,1117024661466521658),(1241,8670987639222433071242),(1243,113813011087375),(1245,396364601467985990),(1248,132506923532469),(1249,8671005639326553186472),(1250,8670987641421523443850),(1253,576523981403512894),(1255,1094477525197996179),(1256,927828394523099279),(1257,1117024659587473438),(1258,806211411226935378),(1259,914326942295179403),(1261,53332287078425),(1263,128108541042822),(1268,101716369547318),(1269,409861653031788558),(1270,8892389114799929802932),(1273,6309335972843526832202),(1276,128658296397871),(1280,113812541137055),(1281,698125016411553834),(1282,1761403),(1286,1099001468609331356),(1288,15705350267),(1289,644071375254183978),(1290,1058470170803470504),(1292,4243246591743059877926),(1294,117657945956491),(1296,1089974476467544234),(1303,8855364976075170578495),(1305,133053994713211),(1308,8412553066109837049979),(1313,8412526042313250930856),(1314,837768498281513018),(1316,12482986047),(1317,64683361205123623791747102),(1318,123157785567328),(1319,128653464518719),(1320,12483543103),(1323,1892438),(1327,133055739748507),(1328,810742502202261534),(1329,770182610449481754),(1332,1035924683063902376),(1333,7158151948349799022735),(1334,2039894),(1340,16242319533),(1345,9150287705671201398812),(1347,95667175809040),(1351,1099010266178748588),(1352,8264979100320718872634),(1354,132506923630768),(1358,1085495067438088337),(1369,8892141388779454971934),(1372,1013431425616298014),(1373,8633913992795529773222),(1374,1053944579802652841),(1375,12550865072),(1378,16175112368),(1379,96768768688143),(1389,517963990832963606),(1390,5829855740962542395422),(1391,1117015867252736089),(1393,8634085150470546735193),(1397,127004197142558),(1398,128104850071694),(1402,70730536080009972552138919),(1407,792729753027199111),(1408,66526963761232),(1411,9150684070826116341912),(1416,15637995687),(1422,134155519623325),(1424,102265185591326),(1435,932341340804661275),(1438,70730683680984159992774825),(1444,132503299317935),(1448,102816149766297),(1449,1049465168827113642),(1451,70376462598203),(1455,4501523500931586908186),(1456,15235260584),(1458,1053944577990287390),(1460,136355146326136),(1461,128658296496230),(1466,1089973375009251358),(1467,837755296758882318),(1470,70727916309038398219673631),(1472,136354475286618),(1473,16174743725),(1476,12483256374),(1477,132506923622569),(1479,1116994970222583835),(1480,9150422813660022513722),(1481,74961001559291693955293276),(1485,8892389113697733558444),(1489,9003074080642455732428),(1490,1008908581582118970),(1498,1035913683047768091),(1500,9150593984536695742522),(1501,1053968769125048378),(1502,1053968767111782428),(1504,1117025764669923533),(1506,128658297176175),(1510,126456320450662),(1511,1080990366889271354),(1512,1080990369439408224),(1514,1008859097048801307),(1516,1116958684795871261),(1517,8633913992243559088167),(1518,86871888060443),(1519,5829873755908324417586),(1523,1117024664419237999),(1527,837749804301860987),(1528,8634112134683976319087),(1531,8892389113697934983342),(1532,1035941176476033082),(1534,1053968767246000158),(1540,7932942221043364503687),(1558,463901001544753174),(1559,116004383023126),(1568,9187505471139035340972),(1590,279249017500811281),(1595,1085497266461343889),(1601,106665178685613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577934 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c5ee81b90019 0x15ac0a5800d055a 0x7c4e881fc8057 0x250201ac5b7002a) (w 0xe1c0da89d3126a 0xef40e98187006a 0x3415082ab0016 0x56c0ae802b0022)) (q (w 0x16dc00a801f0296 0x218c0b440358046 0x7c0e781fb045a 0xa8415585b7002a) (w 0x26ea029c011001a 0x18cc342854f0802 0xab45ee89510d2e 0x52c00e815b001a))) (q (q (w 0x14c0158571075e 0xd401182d70ae2 0x66403440358ae6 0xaac2db8015003e) (w 0xd4029c00d0552 0x21ca01ac0230056 0xab44d289d3004a 0xac0ad814b001a)) (q (w 0x89442940558b6e 0x16842a68553030a 0xe1c2b98531030e 0x181401a814b00aa) (w 0x4400682a10ae2 0x7c015805302b6 0xae01185b7002a 0x5c115814b17bd)))) (q (q (q (w 0xab414c85b10056 0x17542ac402b801a 0xf2424c857b047e 0x15142a08163036e) (w 0x3414c85b104a2 0x16c41158085090e 0x21a40cd804b0532 0xe1c298854d031e)) (q (w 0x8c00882a11092 0x76c2db8015003e 0x2e0201ac02b001a 0xab4015812701fa) (w 0x30bc2a9404b801a 0x2b7c0658853044a 0x6142d081430256 0xe1c298854d15ea))) (q (q (w 0x8c15482a103b6 0x74008800d0556 0x212401a80170ae6 0x16dc00a801f0056) (w 0x8c33c88468047 0x5c2b9801d0096 0x5a011c02b006a 0x34011856b0372)) (q (w 0x8c022803f0252 0x8e00682ad0056 0xae42580450161 0x8c08b888f021d) (w 0xd419b863a806b 0xac0ad814b0cfa 0x3415680230cbe 0x8340088b3c8047))))) (q (q (q (q (w 0xaa41558023148a 0x5400f800d0542 0x73c48a402b8b6e 0x256c4b6870300c2) (w 0x1854015801107c6 0x52c33f802502ba 0x16dc00a801f02b6 0xdc15482ab148a)) (q (w 0xa8401186e3008a 0x4c2015ca6d001a 0x1c0c33f8067004a 0xe1c30a81b50296) (w 0x26c40c9815d02b6 0x1b8c522820d0056 0xaa415080110046 0x5400f800d0556))) (q (q (w 0x462dd800d8b6e 0x252200ac9cf002d 0xd7c4a14023801a 0x170406383ff0262) (w 0xd600685c28057 0x2d5a01bc2b90021 0x2b7434b403f801a 0x14e2a980168097)) (q (w 0x5a02ac5390ad1 0x154400b40578fd6 0x16e29c823880b3 0x11e202ec5390785) (w 0x343f44067801a 0x1d61de801680d3 0x15da041c00d08ed 0x14e4350408f8a72)))) (q (q (q (w 0x25e00688d48123 0x297a04cc5390a91 0x344e5409b8a72 0x27e29c80c8813b) (w 0xca050c53912f1 0x341ae40338a72 0x2ce0068b928163 0x29e205ac00d0859)) (q (w 0x14e45ba40b78a72 0x31e0068474817b 0x2f02064c53905f1 0x341df40d98a72) (w 0x39e29c8a2081bf 0x1fda076c5390f51 0x342f740f5801a 0x6e006801a821f))) (q (q (w 0xcca088c5390771 0x3440841158a72 0x1ae29c806a822f 0x1d5208dc53906f9) (w 0xbd400b411d8a72 0x49e00682b4823f 0x2092094c4bf002d 0x14e4519412b801a)) (q (w 0x2ae29c80aa8283 0x5a0b1c00d0989 0x342eb416990ba 0x62600689aa82e7) (w 0xea0c9c5390ea5 0x17c00b403b8a72 0x59629c816480bf 0x5a006c00d02e1)))))) (q (q (q (q (q (w 0x20c42d4017891a 0x2f643bd40c7818e 0xc184895e82e3 0x2f140c889628007) (w 0x3041fa419187b6 0x2afc12788150136 0x84c562805f1486 0x320c0c681431306)) (q (w 0xbe00480e3005e 0xa3403c8193058d 0x14641856f1352 0x26e4c1802f0012) (w 0x7c41488077160d 0x15bc017809b0586 0x172017c1431306 0xc41fa803d05ca))) (q (q (w 0x13644bb4005800a 0xc63b987770ef6 0x2a0a01ec595018d 0x4451788ff02e2) (w 0xec2aa803d0062 0xcac00282f1160e 0x15d42b7851f00f2 0xbc0ff8963041a)) (q (w 0x302450280030322 0x50c0a5898301ee 0xe04380e3028e 0x1e4248807702c9) (w 0x240416182130522 0x21c0a38003038e 0x109c44840039306 0x2341d5400585c2)))) (q (q (q (w 0xc602a8a0c805f 0x6b441d8535121e 0x51c35480e10296 0x2afc0f0889f013e) (w 0x4fc02288e10542 0x84c56280790aea 0x20ac08880788077 0xec47082a1105a)) (q (w 0xf63a580108077 0xc202ac11d0021 0x1aa4170814b10ee 0x125407681bf02d6) (w 0x4d400240318542 0x15bc16e814b0286 0x434083803102ea 0x1e401d810b0006))) (q (q (w 0x162b7879a8007 0x1c3a018c5751789 0x4201dc7030a2e 0x17643b1405d80d6) (w 0x21e082828880ef 0x26e2e08519003d 0x1a2012c15b0049 0x2e94034409f887a)) (q (w 0x110c03440c18e12 0xa8443b80a0818f 0xfa400840a18006 0x41e0218a5081c3) (w 0x61a088c3310bc1 0x143c02e413580f2 0x5c628d801082cb 0x3ba0bacba50105))))) (q (q (q (q (w 0x42077c8370886 0x11fc22b41919102 0x4f20ccc2df0a66 0x2e0c13c815b11d2) (w 0x16b42d483dd0332 0x114283817702fa 0x19fa09ec2ab0432 0x74330870711b6)) (q (w 0x4f60d8813c82fb 0x6660bb81bf14d1 0x10a0cdc2130f0d 0x21d4008419f8006) (w 0x68e06f86468343 0xea0d2caed0305 0x119c339403b8b1a 0x143400841a78e22))) (q (q (w 0x1c2435586148353 0x1bca0d5c14b028e 0x8c3b241b18eb2 0x1e120dcc7830362) (w 0x6e43a286670352 0x6a603581b10f06 0xcc43da899b0e15 0x6040d481b1942a)) (q (w 0xe340bf817b0936 0x1d9440f843d05ce 0xe3424d81b08353 0x1d9440f843d05ce) (w 0x5ee0c0817b02fe 0xebc142822500a5 0x10c385899d01fa 0x6a403c817b1422)))) (q (q (q (w 0xe3414c843d0eca 0xb9c24d85a9103e 0x2e8a029c49f0942 0x207c029849f0942) (w 0x42029c2eb05da 0x143c3b340fd8a1e 0x274301417b8ed6 0x14c075409d8bc6)) (q (w 0x14c40940eb8aae 0x606029890882ff 0x239a003c053000d 0x14c52141a980a6) (w 0x6e602985808363 0x1b620c1c0530305 0x14c62041bb80a6 0x706029841e837b))) (q (q (w 0x4620e2c0531471 0x14c4f6411980a6 0x76e02989068393 0x1e1a099c0530265) (w 0x14c0cd41dd80a6 0x77e02983a08337 0x642029c0530349 0x1c2415980c30426)) (q (w 0x6461598190834b 0x13fc419895901d1 0x7fc0e988630016 0x2332074c08d104e) (w 0x13fc3f8805111c6 0x1d400e41e183a6 0x4dc2c688c70172 0x7f40c28a6b0272))))))) (q (q (q (q (q (q (w 0x9343bd81e103f6 0x4f40d881bd1692 0x98455e81430c92 0x64437782b30e4a) (w 0x1d60d280c30e12 0x32c05cc0790039 0xa64159808504ba 0x21402288ac810b)) (q (w 0xb1c37781fb030a 0x64403a81430c92 0x2160618709034a 0x61402288ad04b9) (w 0x13fc3f8805111c6 0x1bbc159808503a6 0x69406187090322 0x209c44e803480a3))) (q (q (w 0x1d4163805103b2 0x1c2406181a50322 0x1434061801080a3 0xacc3ba80510eee) (w 0x1bba03ac19f0e12 0x19e40ca40858342 0xab4384866b01f2 0x1a2c14c86ef157e)) (q (w 0x4de41e821300ea 0x19240628bd51131 0x1c2455e84e90466 0x4dc16080750d16) (w 0x13a09cc6ef027a 0x65609c81918aea 0x6643ff805500bd 0x6543b985150272)))) (q (q (q (w 0x1dd43928213026e 0x156377807510ea 0x6f43ff819300bd 0xb0416280550e4a) (w 0x2afc02fc2c50332 0x1ddc28680e0826f 0x4dc10684e90eea 0x1d443a805f0996)) (q (w 0x17e0c880550dde 0x1543bb850d0109 0x1d402f80c30eea 0x3c405280f280ab) (w 0x45c345405f8692 0x2704559812480eb 0x1a41bd87c5087a 0x1a1a042c3fd00ce))) (q (q (w 0x2963e28633021e 0x1c6c070c0d70041 0x6cc563836681e3 0xb34165878f09ce) (w 0x45e28b84df05a2 0x51439d83fd0e45 0x32c340863f0ada 0x1c6c01083e701ae)) (q (w 0x8616782cb0aea 0x22ca09bc0f10d01 0x4e616782d100d6 0x64616782cd0c01) (w 0x65616782cb1321 0x1c8c0a285930c7d 0xb2c131873b032a 0x6462ce8190828b))))) (q (q (q (q (w 0x1c6c0a280e10d01 0x2cdc34040e180f2 0x3820a2c1910876 0xb446141918272) (w 0x8407080910fda 0xb60c886ff038e 0xd8209cc1390dfd 0x14ac01387170a36)) (q (w 0x1cac16682cb0fda 0x512013c37b0122 0x4e20a2c2cf059a 0x84070802d004e) (w 0x9c42f86c8804f 0x8439582d10596 0xb63d886c8804f 0x13a070c19f10e9))) (q (q (w 0x3840b8811d00f2 0x45c01380210e56 0x13e013872f0426 0x4f40458aff000d) (w 0x4741f480570232 0x12401382c903da 0x44010804f0e2e 0x1cac013872f0a2a)) (q (w 0x1e02780a90042 0x2a4003878f0021 0x9c3978515009e 0x145401680210e56) (w 0x8439580270e5e 0x1cea003c2d10596 0x144c01b402792ee 0x1b2403580070e66)))) (q (q (q (w 0x25da01bc263005b 0x1c39982d10596 0x13c089872a809f 0xb601680370e76) (w 0x61407b83cd02d1 0xb3416584ab0876 0x71c16782d10592 0xfb405f8144806f)) (q (w 0x13e16782cb0b3a 0xdc39789f301b9 0x1bfc02482d1059a 0x1e438d871f009e) (w 0x1c399872b0a1e 0x228c3e74037805a 0x1bfc01b85990e5e 0xb44165871f009e))) (q (q (w 0x1c399872b0a1e 0xb404680790e36 0x9e2e98026806f 0xde03c8037026d) (w 0x2a400381650e65 0xde395803706b6 0x13e07881490d01 0x1ccc395850f0069)) (q (w 0xb2c37f8027000e 0x1c399872b05a2 0x1ccc07e872a804f 0xc43a8a05000e) (w 0x185a013c027005a 0xd843918385009e 0x143c16682cb0f4a 0x1c5c00387330e56)))))) (q (q (q (q (q (w 0x1b940108027006e 0x860bb89c2800f 0x9e341896d0dcd 0x2a2016c1e702c5) (w 0x50c5c887150356 0x1c2415980450212 0x67c084814b0566 0xae431d40378212)) (q (w 0x2c02027c2530c72 0xe0c15c86fd13b6 0x52c1588147150e 0x424022804f0152) (w 0xcec033404f806e 0x51c5438383009e 0xdc054814b0562 0x93c05040378212))) (q (q (w 0x39c0df8a8f0326 0x1172027c2a1006e 0x4fc0a587091522 0xacc3888a511492) (w 0xcea02bc0370152 0x2a1c15887d90176 0x258412981470296 0x252a045c03712ea)) (q (w 0x132c0198a8f1236 0x2ac0278a4f08e2 0xa8401b80a90122 0x22c00187bf10ea) (w 0xe2ba856f00ae 0x51c0a5859501e9 0x7401b80a906b6 0xc08382b30086)))) (q (q (q (w 0xe00181070286 0xc0cf8079020d 0x2702001c0570116 0xc01140339112) (w 0x4600180108047 0xcc0e44037978a 0x13e001825a8067 0x4202bc00313d5)) (q (w 0x9a4008408b8a3a 0xf6001803c8143 0x1a2054c26b092d 0xc09640ab8faa) (w 0x37600181308177 0x972070c003025d 0xc12f40e78006 0x3d6001893c81e3))) (q (q (w 0x174207ec0031299 0x1c0004107800e 0x42600388288003 0x7a08bc0070b99) (w 0x1c34c401f8006 0x4b600384c68233 0x1112097c003118d 0xc05a4131800e)) (q (w 0x4de00187c8816b 0x37a09cc0030bed 0xc63640df8006 0x5260038388828b) (w 0x2dda00dc0070035 0xc0b941638006 0x5a6003821482cb 0x17204ec0030139))))) (q (q (q (q (w 0xc0d1405d8006 0x1e003805e82e3 0x2aa001c0030059 0x894027402d8f6e) (w 0x6e2ce801a809f 0x4202fc1230681 0x218c55d41738a2a 0x64613d867a82ef)) (q (w 0x420c9c9f90021 0x45c0844195823a 0x68603080e08213 0x19c00c8103000d) (w 0x3cc05d87f500d2 0x17a2003c40b018a 0x137200cc6a70a22 0x1a0a079c4c10ada))) (q (q (w 0x280c05f80d70276 0x8ac0d9818501e2 0x14a4277410382d6 0x3cc26088c903fe) (w 0x40c16a82d305ba 0x44c0b5814102de 0x1ff2079c80f0d3e 0x4ee0b7810385aa)) (q (w 0x202a00cc0190021 0x50400c81e3010e 0x74a00cc80f0456 0x3cc00c813b027a) (w 0x75200cc16b0366 0x6452b40879366 0x5ac16a816f010e 0x66089816b0dce)))) (q (q (q (w 0x62043c1cb0e69 0x145c04340198242 0x25c400840878a1a 0x7c28e805c81e7) (w 0x3ca09dc0190bc6 0x178c0b5801f0a3a 0xedc1f640f38032 0x1c4083880b01a2)) (q (w 0xe9c35f816100da 0x137c03c880105ee 0x7c09d869f01e6 0x1a7c43780190bc6) (w 0x6cc00c85e3003e 0x6cc509824a80db 0x7c00c85e30d3e 0x1b60b5806d0e32))) (q (q (w 0x2002038c2b70e41 0x92c030802700f2 0x1b40b587191402 0xde40308070804f) (w 0xb4c5f881c7101e 0x28042ef801905aa 0x1c6036816b0e32 0x139c149843113a9)) (q (w 0x17cc24380f7054e 0x1d8402b860301c2 0x202c03582b70e02 0x9c50085df0366) (w 0x1c6403880190bc6 0x1c644db816b00da 0x9e0b582d505a6 0x1c63b080230c05)))))))) (q (q (q (q (q (q (q (w 0x25c2068c035101d 0x342079cbef0ec2 0x642f180270a36 0x1c4036816b01e6) (w 0x1b40b5880b004e 0x9e115890c8033 0x11c1d984070211 0x119c0348083068e)) (q (w 0x11e22180e10d4a 0x1b628785750ee5 0x7a038c18501e1 0x1da2068c0611152) (w 0x241406980cd008e 0x1e0435b870f01f2 0x15bc3cd81430d22 0x2d4437b814f0ce2))) (q (q (w 0x9a400f8213027a 0x3ce0ca857513f2 0x1e2083c08b003d 0x53c5be40f381e6) (w 0x1a4437b80f30eb6 0x1f6a079c7690286 0x2f6c07841098086 0x7b209dc0dd00c2)) (q (w 0x2814084404f809e 0x1a20a0c0110213 0x1a441ad813f01de 0x193c3ad81410056) (w 0x28744eb402b81e6 0x1a4422d895f1252 0x1d6c0158749016a 0x1da4079864f0dee)))) (q (q (q (w 0x128c0d681328057 0x84c0228535107a 0xe3c0a487970a42 0x10fc15681530c52) (w 0x1da40f387310f02 0x504034837b0e92 0x31c338406980ce 0x502034c76900d2)) (q (w 0xac034835b0062 0x193c20580048057 0x11b401580f315c6 0xae06280dc800b) (w 0x259c008856d13f1 0x1a42002c005003e 0x1e0435b813f000e 0x143cd86f704d6))) (q (q (w 0x1da433880f30c9e 0x102c06387688063 0x193c01880050f36 0x9ac027400581e6) (w 0x13e0c384968063 0x10437684970e0d 0x77415486cc80d3 0x2f7407a40c7816e)) (q (w 0x3be0ab867d0dc6 0x82020c0410e0d 0xce408b40218412 0x1ef43b140f382d2) (w 0x2f605e8010822f 0x4c16a801909ed 0x665e780108027 0x1d8a099c20b0331))))) (q (q (q (q (w 0x143c37a41418046 0x6c32f41498df2 0x1bc434e86ef0dc6 0x7405d80d70afe) (w 0x5f4371416180be 0x5be0a4801082d3 0x5f624580010bf1 0x1b8c32f801b0dd9)) (q (w 0x1bbc00dc6f10d3a 0x68e02e81128333 0x2ec05cc0d70171 0x6ae2ba8bb8834b) (w 0x4c2095c12b003d 0x2eec0084131880e 0x6c601f8708835b 0x420dec2690329))) (q (q (w 0x116409441bf82f6 0x1fec18f87ee8253 0x1e42bf41c989f6 0x1ba42c580fc83a7) (w 0x75c0ee40fd8c26 0x7565fb88f51736 0x18d20ebc055003d 0x30a0ecc659029e)) (q (w 0x53c00d40c3800a 0x18403881fe8037 0x61c0a7865e80e3 0x1bb41da8adb08ce) (w 0x11b409186e31046 0x9ac03441e1803a 0x4141fe814f0c8e 0x35c4828b8f00be)))) (q (q (q (w 0x102034c01d03c2 0x78406b80690356 0x1062ba846d003a 0x44a034c26b000d) (w 0xaa411940418082 0x7860a7805e8357 0x74077815b0c75 0x191a077c6ef0aea)) (q (w 0x253c33481510152 0x269c3b7876301ae 0x48c02080ef14ae 0x5460a881388153) (w 0x17c2aa82ad1639 0x54431e80f5012e 0x1c242ba801d01ae 0x10407780a90e2a))) (q (q (w 0x17a020c1130246 0x15b4020409782ae 0x2a62cd80c28083 0x143ba40c38022) (w 0x3be0b986f4800b 0x3d605480410141 0x15142a083c90775 0x10408281be82a3)) (q (w 0x53c023866e837f 0x1df45e880cd01a6 0x9c287864d0d66 0x2ec0a4856f17ce) (w 0x13dc0888672808f 0x8ac14481b3029e 0x9c328809102f6 0x11c0a4856f17ce)))))) (q (q (q (q (q (w 0x5244a8817b17a2 0x10400880f5037e 0x6fc0088149034a 0x1dc3ec40278082) (w 0x1e40a9801d0c3e 0x174c2cb893b00be 0x11e08b80270b3a 0x11c03bc1a50dd9)) (q (w 0x9e01385970b3a 0x1932023c16702f9 0x5442438879029e 0x3140ec81190be2) (w 0x10409180d701a6 0x3fc08280f90456 0x4ec26b80f081eb 0x3c6115821301ea))) (q (q (w 0x20a07ac027000a 0x1e545de80670262 0x15bc0a7837b0002 0x189c32680a300c6) (w 0x14545e2877d0d66 0x740708061006a 0x35c06680d3018a 0x84c00280f5120a)) (q (w 0x1040778041004e 0x2e40c84001800a 0x7841c040638002 0x244c03c81ce819b) (w 0x6140738261107a 0x37403081fd03fe 0x334020821300c6 0x6940138001020a)))) (q (q (q (w 0x53c0b040638002 0x2ec0918079030e 0x600080630b16 0xd45e2839f0145) (w 0x84c07880e100c2 0xd602080ef0082 0x5642ee80450ced 0x25540c280e702a6)) (q (w 0x28a031c0dd00c2 0x18a03fc39f00fe 0x69407c8105019a 0x18c0a9819880c7) (w 0x140138001006a 0x372000c0050256 0xab40cd403580e2 0x9c038c05f00c7))) (q (q (w 0x298c0fe40cd8002 0x84c11580e100c2 0x694066802701a7 0x24401940d7819a) (w 0x39457640e18082 0x84c27d80c7152a 0x35c000802701c2 0x14a063c0410122)) (q (w 0x20f454a82a90342 0x84c091818713d2 0x1e405d80410042 0x406b80cd018e) (w 0x14743e04021804e 0x752066c01f018f 0x401080270122 0x2bc25340d78082))))) (q (q (q (q (w 0x1f043a088930c3e 0x3740378065008e 0x200c26f80410246 0x41408080ff018e) (w 0x35c05c8041003e 0x2ec01380010042 0xfa000c0d70172 0x11e00f86f50a3a)) (q (w 0x1e2037c0010b15 0x1040108001008e 0x2ec00d81868043 0x48c000806f0042) (w 0x1402a812a8003 0x192406280348037 0x863778213029e 0x19ac01080cd0021))) (q (q (w 0x1bbc115804101f2 0x1bba010c0270002 0x84013800101a6 0x9c048801b03aa) (w 0x45a00dc0410002 0x69437740218002 0x600d80210002 0x401380710151)) (q (w 0x42ce859700ee 0x2f346168b888037 0xa040e9801f0082 0x74a010c59d0b2e) (w 0x8405d859d0b2e 0x6b2000c0010036 0x6200dc0010082 0x58a00cc0010082)))) (q (q (q (w 0x1b8c062863d029e 0xdec0ba40218002 0x53c01080610146 0x1c2437180c50c7a) (w 0x147400f8bf90426 0x64020870d0022 0x18c09c40218002 0x4428e801f0042)) (q (w 0x6400080410e1a 0x53c31e40198036 0x1e400e8169016a 0x1c24091806b0e0e) (w 0x94000c0010032 0x4e200dc6e30033 0x400d802182ae 0x10400c816e8037))) (q (q (w 0x9e04b80008033 0x6600c80358176 0x2ec0c8815500bd 0x16740e98020808f) (w 0x400d80190b2e 0x77c03e80108033 0x56c0208123030e 0x400c835b0396)) (q (w 0x2442ab80270176 0xd2010c0190082 0x4010815b026a 0x9402340218246) (w 0x6e00d80210002 0x8600c802101c1 0x26004800f0025 0x401080790071))))))) (q (q (q (q (q (q (w 0x6c37186ed126a 0x2616c8008801f 0x5a009c06b001d 0x4a409281c50586) (w 0x41ce84fb027a 0x4c00785d30032 0x2d8400b81c48037 0x13ec09e80330252)) (q (w 0x174c00c80010036 0x40a007c013001e 0x3e00c800f05b2 0x6d405181f716a5) (w 0x3c02082130b8a 0x2ea007c001073a 0x2009c001004a 0x36c371401b82ae))) (q (q (w 0x64007801f0026 0x40ae801b00be 0x3c00980fc801f 0x400d805f02ba) (w 0x302007c0bd0003 0x14434540139722 0x54c05240198002 0xed42338657029e)) (q (w 0x433f8575003a 0x1a24007850f0d1e 0x3e000868b0d26 0x4a00dc00d0155) (w 0xffc0b84013807e 0x6c009856f003a 0x4e09f81470286 0x862ba87b30019)))) (q (q (q (w 0x143c0108adf0019 0x4c09f81470286 0x3609f8143005a 0x8632687c3021d) (w 0xed4010850f034d 0x15b42b7817b003a 0x51c0a18013001a 0x7d2006c00f027e)) (q (w 0x6c45e8806d0ada 0x340a186490eee 0x2c4344400d801e 0x50c0a787c50cae) (w 0xec2007c00102b2 0x2b7c00d401395d6 0x4c0a3813f00f2 0x98c0068001001e))) (q (q (w 0x293409b400f801a 0x44c3bb87730ef6 0x36006800f04c6 0x19a007c07915bd) (w 0xbf40ac837b0096 0x221c0cd4013808a 0x24427881d50366 0x223200dc4fb0456)) (q (w 0x21421e81d50052 0x6c03c801d00ea 0x4f404a867f0026 0x4590800d0002) (w 0xff404f89c08027 0x15d45c5801d14c2 0x3409e80950026 0x3ac01740138002))))) (q (q (q (q (w 0x49446b8a9500a6 0x7540cd82130552 0x8604680528037 0x12444468adf013d) (w 0x11400d80910052 0x51c0a1800d027a 0x23a40ed40258026 0x6c5b084ad0b5a)) (q (w 0x9e09e84fb1716 0x4c0a3813f004a 0x15f42c64013801a 0x84c55d81851432) (w 0x2184115801f0a82 0x2ff4347867f02ca 0x409e809516ca 0x2d945fe8010804b))) (q (q (w 0x209a016c0130002 0x4c0ca402f8426 0xa645da8b5e806b 0x2eec10980e9107a) (w 0x47401a85150136 0x4fc0a18013000a 0xd6006813d005a 0x1c5400880cb0061)) (q (w 0x3402280130c7a 0x73c017809b0186 0x4f401a8079003a 0x50c0068013000a) (w 0x2e440c4402f805a 0x4b2018c6150e06 0x1ec50c844704ca 0x1ecc54183cb036e)))) (q (q (q (w 0x204033842304a2 0x20f427c837b0532 0x16340e6893f0a6a 0x5dc0c2819713be) (w 0x1400082131576 0x8ac059813d027e 0x51c00680450062 0x4c5e2802d0286)) (q (w 0xc4002812b005e 0x50c0a3800d008a 0xc60178013005a 0xbc018800f024d) (w 0xb409f81470286 0x4c084800d008a 0x15d4097801c801f 0x26c1098abb030a))) (q (q (w 0x140a786330022 0x404a800f0026 0x57a016c00d027a 0x1fc0c781c10356) (w 0x26c42c82131576 0x14000802d0022 0x3409e800f0026 0x984074803a805b)) (q (w 0x63c0e082a9107a 0x26c1098abb030a 0xb40a181130022 0x4f40078013000a) (w 0x3e0098109001a 0x2a545268021020d 0xd4c16182a911da 0x244014888d0832)))))) (q (q (q (q (q (w 0x4f402284fb0036 0x64000868b028e 0x9c00c40138ee6 0x4fc00980010d16) (w 0x34007868b028e 0x2c8409b400d8002 0x434b86930d1e 0x98a007c00d0296)) (q (w 0x1a3c287868901be 0x3c0a580010d26 0x84c068400f801a 0x72409283770406) (w 0x4e000868f073a 0x4a45308b61002d 0x400980330122 0x4e0a584fb027a))) (q (q (w 0x62c00f811f0b89 0x4d413580e7030a 0x56c1ce80250c66 0x434886970d1e) (w 0x9434840178026 0x56c52580790002 0x1a3c34b80170d0a 0x3400780130002)) (q (w 0x1a0a00bc00d0296 0x3400080170296 0x19fa007c00f008a 0x1a5c319826b009e) (w 0x2bac0ad85750002 0x5e000800f001a 0x7a00cc1c7003d 0x84c00f401b831a)))) (q (q (q (w 0x960f381d08043 0x7a013c1e7064d 0x26400f4029922a 0xbe4e2801e805b) (w 0x7a018c5c5003d 0x1b3c00f40338306 0xe6477801e806b 0x7a01dc14d003d)) (q (w 0x4cc00f403f8092 0x7e0cf801e8083 0x3400083170cf9 0x11e0d1800e801b) (w 0x143c347856d002d 0x52c02380010d26 0x23cc20c4017801a 0x270415481a91082))) (q (q (w 0x4c5c58a6101b2 0x148c0068001027a 0x6043434013802e 0x24ac3ef812f06a2) (w 0x6145888ab90c66 0x14d401884cd02b6 0x14641ce80210a66 0x45fe869110b2)) (q (w 0xc600b8047001a 0xc40098aeb001d 0x340a580010d2e 0x1cc2007c017008a) (w 0x3c04380138012 0x40ce800d008e 0x21c3984001801a 0x3e04586f4801b))))) (q (q (q (q (w 0x17200bc08b0d1d 0x1e40214031895e 0x2b400040478002 0x12e11780008093) (w 0x2027c29b0001 0x43400040198032 0x14e147800080a3 0x202ac10b0001)) (q (w 0xa4c000405d852a 0x18e153800080bf 0x2036c2970001 0xa94000406f8542) (w 0x1d63ff800080e3 0x200ac0150001 0x2384000402d805a 0x1e655f800080ef))) (q (q (w 0x2017c02f0001 0x6ec000407b9206 0x1fe076800080fb 0x2040c2a30001) (w 0x4540004035806a 0x21e08d8000810b 0x2046c1c30001 0xe40004095868a)) (q (w 0x25e41580008073 0x201fc03f0001 0x1b0c00040438086 0x10602080008133) (w 0x204dc1210001 0xa40194001803e 0x6f400c8076803f 0x6408480a08053)))) (q (q (q (w 0x1c400d81c08067 0x174036816d0076 0xfc01980150132 0x6e01e80158052) (w 0x28145b586b10039 0xabc1388b6912fe 0x6e00c80150036 0x6c3a181410ee9)) (q (w 0xe200dc0150032 0x1d2c008810900b2 0x18c03e806d002a 0x6c02e80710132) (w 0x7b400840158052 0x6e00c826900a6 0x5200ec0190379 0x25403f40158036))) (q (q (w 0x6e04884f700de 0x5602380150142 0x54014c06b008d 0xce475802e802b) (w 0xb6019802d005d 0x222a00ac0490029 0x2041f8801f085e 0x6447a84fb006a)) (q (w 0xb200fc0150082 0x1c326402d8122 0x1e54359877d0ece 0x1d40b986f50d1e) (w 0x424002807904c2 0x10401081d7008a 0x1e0008015003e 0x77c4be82ff02fd))))))))) (q (q (q (q (q (w 0x16a00ac39d01b2 0x23a00fc0c90126 0x1c00e8015802a 0x6408e80370032) (w 0x6f400a80068033 0xda00ac0190036 0x11c0358015005a 0x52c00340158092)) (q (w 0xa003c09b002a 0x1a00ac00700d6 0x2c01240198006 0x2dc0dc805b03ba) (w 0x2e03b809700de 0x31dc03e81af0099 0x189c0a98a9d073e 0x18403980650e8e))) (q (q (w 0x6e3b8821d000e 0x1d9c0a780570cdd 0x74015864c803b 0x1c008851d0036) (w 0x1c0078091011a 0x64c0038017002a 0x1a00ac06b000e 0x193200bc627028a)) (q (w 0x55c0a7877300d2 0x1d9c00b80fb0cde 0x5e3be86b30f2a 0x5c2bc896d1169) (w 0x29c347862700ca 0x12c00f82030442 0x13c02e805f0366 0x3c00c8015000e)))) (q (q (q (w 0x189a007c06b000e 0x2ec0a280c5112a 0x1bd407b868f000e 0x1ac003808b001e) (w 0xc4003400f8136 0x2140b58086802b 0x15d400a4017801e 0x2c00140158086)) (q (w 0x26c04b804b00d6 0x542328007002e 0x5940024003801e 0xe0018007023a) (w 0x1440b6816b00f5 0x1b6a002c00f00aa 0x16c037807b09da 0x225c1bb802702f2))) (q (q (w 0x38c18481470286 0x15bc00280890aea 0xc02a8015000e 0x14404e4005801e) (w 0xc52003c57500aa 0x1400380890612 0x54007800300a2 0x52c00740038086)) (q (w 0xb4c001c0470006 0x1e16a8002800b 0xa005c6a30005 0x8c398400f8e4e) (w 0x260048002802b 0xc3908719002a 0xc28c8012802b 0x600080290022))))) (q (q (q (w 0x1c00283790029 0x5400283708027 0x1a0c0014005800e 0x1cc400140018002) (w 0x18400940078012 0x161bd80048027 0x3741fb80bf1121 0x4001872500ce)) (q (w 0x3ca00ac0050026 0x1c8406a80cf07ca 0x19c04180dd07f6 0x2c00a871d0e4a) (w 0xc00780070002 0xa000c0050026 0x440008009001a 0x52))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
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
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h80 h91 h95 h96 h109 h123 h126 h128 h184
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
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
  have good : Claims4 f s2577934 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1181 u95 95) u119 119),Z2233,Z3849⟩,⟨Z340,Z1466,(R u80 Z2479 80),Z3967⟩,⟨Z632,Z1778,(R u126 Z2787 126),Z4052⟩,⟨(R u82 Z914 82),Z2019,(R (R Z3093 u59 59) u188 188),Z4143⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1228 96),Z2269,Z3909⟩,⟨Z402,(R u126 (R u96 Z1530 96) 126),(R u98 (R u82 Z2587 82) 98),Z3986⟩,⟨Z722,(R u98 Z1829 98),Z2829,(R Z4084 u109 109)⟩,⟨(R u82 Z999 82),Z2051,(R u126 Z3221 126),Z4165⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1305 18),Z2331,Z3927⟩,⟨Z513,(R u96 (R u80 Z1644 80) 96),(R Z2643 u119 119),Z4013⟩,⟨(R u80 Z808 80),(R Z1899 u109 109),(R (R Z2934 u59 59) u185 185),(R Z4104 u109 109)⟩,⟨Z1053,(R Z2112 u109 109),(R u63 Z3245 63),Z1053⟩⟩,⟨⟨Z300,Z1394,(R u63 Z2394 63),Z3945⟩,⟨Z551,(R u98 Z1732 98),(R Z2721 u181 181),Z4032⟩,⟨Z830,(R Z1979 u167 167),Z3001,Z4122⟩,⟨(R u82 Z1120 82),Z2166,Z3632,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1210 96),Z2241,Z3896⟩,⟨Z344,(R Z1473 u157 157),Z2512,(R Z3971 u109 109)⟩,⟨Z650,Z1790,(R u126 Z2799 126),Z4056⟩,⟨Z926,Z2026,(R u123 Z3101 123),Z4148⟩⟩,⟨⟨(R u65 Z127 65),Z1247,Z2281,Z3913⟩,⟨(R u1 Z421 1),(R u126 (R u96 Z1539 96) 126),(R (R Z2619 u59 59) u179 179),Z3995⟩,⟨(R (R Z745 u16 16) u143 143),(R u98 Z1839 98),Z2898,Z4090⟩,⟨(R u82 Z1009 82),Z2057,(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1323 82),(R u126 Z2367 126),Z3931⟩,⟨Z520,Z1659,Z2656,Z4020⟩,⟨(R u80 Z812 80),(R u34 Z1916 34),(R u123 Z2941 123),Z4109⟩,⟨Z1065,(R u34 Z2125 34),(R u63 Z3270 63),Z1065⟩⟩,⟨⟨Z310,Z1403,(R u63 Z2401 63),(R Z3951 u109 109)⟩,⟨(R Z562 u91 91),(R u98 Z1739 98),Z2732,(R Z4038 u91 91)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1985,Z3015,(R Z4128 u109 109)⟩,⟨(R Z1151 u151 151),(R (R Z2193 u59 59) u171 171),Z3642,(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1216 96),Z2253,Z3900⟩,⟨Z348,(R (R Z1495 u95 95) u125 125),Z2538,Z3976⟩,⟨(R Z667 u109 109),Z1795,(R u63 Z2814 63),Z4061⟩,⟨Z962,Z2034,(R Z3123 u128 128),Z4154⟩⟩,⟨⟨Z139,Z1268,Z2294,Z3918⟩,⟨(R u65 Z443 65),(R u126 Z1546 126),Z2624,Z4004⟩,⟨(R (R Z749 u16 16) u143 143),Z1852,(R (R Z2907 u119 119) u128 128),Z4094⟩,⟨Z1021,Z2065,(R u63 Z3232 63),Z1021⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1331 82),(R u126 Z2371 126),Z3936⟩,⟨Z528,(R u34 (R u1 Z1669 1) 34),Z2690,(R Z4024 u109 109)⟩,⟨(R u80 Z816 80),(R u98 Z1937 98),(R u123 Z2953 123),(R Z4114 u109 109)⟩,⟨Z1072,(R u98 Z2145 98),Z3325,Z1072⟩⟩,⟨⟨Z319,Z1436,(R Z2456 u176 176),Z3956⟩,⟨(R (R Z588 u16 16) u140 140),Z1746,(R (R Z2748 u119 119) u125 125),(R Z4042 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3055 123) 127),Z4134⟩,⟨Z1156,(R u123 Z2206 123),Z3706,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u96 Z1223 96),Z2258,Z3905⟩,⟨(R u80 Z387 80),Z1500,(R u34 (R u18 Z2561 18) 34),Z3981⟩,⟨(R (R Z694 u16 16) u142 142),(R u34 Z1812 34),(R u63 Z2821 63),Z4080⟩,⟨(R Z969 u91 91),Z2042,(R u63 Z3138 63),Z4159⟩⟩,⟨⟨(R Z190 u66 66),(R Z1285 u91 91),(R Z2300 u173 173),Z3922⟩,⟨Z455,(R u63 Z1571 63),(R u123 Z2634 123),Z4008⟩,⟨(R u80 Z755 80),Z1872,Z2912,Z4098⟩,⟨Z1037,Z2083,(R u63 Z3238 63),Z1037⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1363 u59 59) u155 155),(R u63 Z2385 63),Z3941⟩,⟨Z532,(R u98 (R u65 Z1695 65) 98),Z2696,Z4028⟩,⟨(R u96 (R u80 Z820 80) 96),(R u98 Z1950 98),(R Z2991 u62 62),Z4118⟩,⟨(R u82 Z1107 82),(R u98 Z2157 98),Z3488,(R u82 Z1107 82)⟩⟩,⟨⟨Z333,(R Z1444 u91 91),(R (R Z2460 u16 16) u176 176),Z3962⟩,⟨Z621,Z1764,Z2753,(R Z4046 u91 91)⟩,⟨(R u82 Z907 82),(R (R Z2010 u111 111) u119 119),Z3071,Z4138⟩,⟨(R Z1176 u95 95),Z2224,Z3774,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1182,Z2235,Z3866⟩,⟨Z341,(R Z1469 u157 157),(R (R Z2482 u111 111) u128 128),Z3968⟩,⟨Z633,Z1779,(R u126 Z2788 126),Z4053⟩,⟨(R u82 (R Z916 u66 66) 82),Z2020,(R (R Z3094 u59 59) u188 188),Z4144⟩⟩,⟨⟨(R u65 Z118 65),Z1231,Z2271,Z3910⟩,⟨Z406,(R u126 Z1533 126),Z2594,Z3990⟩,⟨Z724,(R u98 Z1836 98),Z2859,Z4085⟩,⟨(R u82 Z1000 82),Z2053,(R u126 Z3222 126),(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1316 82),Z2333,Z3928⟩,⟨Z517,(R u96 (R u80 Z1646 80) 96),Z2647,Z4014⟩,⟨(R u96 (R u80 Z809 80) 96),(R Z1900 u109 109),(R (R Z2935 u59 59) u185 185),Z4105⟩,⟨Z1058,(R Z2115 u109 109),(R u63 Z3246 63),Z1058⟩⟩,⟨⟨Z302,Z1397,(R u63 Z2396 63),Z3948⟩,⟨Z556,(R u98 Z1735 98),(R Z2722 u181 181),(R Z4034 u91 91)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1982 u167 167),(R u126 Z3003 126),(R Z4124 u109 109)⟩,⟨(R u82 Z1121 82),Z2170,Z3633,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1212,Z2242,Z3897⟩,⟨Z345,Z1478,Z2513,Z3972⟩,⟨Z656,Z1791,Z2802,Z4058⟩,⟨Z935,Z2028,(R u123 Z3105 123),Z4149⟩⟩,⟨⟨(R u65 Z128 65),Z1248,Z2282,Z3914⟩,⟨(R u1 Z423 1),(R u126 (R u96 Z1541 96) 126),(R (R Z2620 u59 59) u179 179),Z3996⟩,⟨(R (R Z746 u16 16) u143 143),(R u98 Z1840 98),Z2901,Z4091⟩,⟨(R u82 Z1010 82),Z2059,(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u82 Z1010 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1325 82),Z2368,Z3933⟩,⟨Z522,(R u34 (R u1 Z1663 1) 34),Z2678,Z4021⟩,⟨(R u96 (R u80 Z813 80) 96),(R u34 Z1918 34),(R u123 Z2942 123),Z4110⟩,⟨Z1069,(R u34 Z2128 34),(R u63 Z3272 63),Z1069⟩⟩,⟨⟨Z314,Z1404,(R u63 Z2402 63),Z3952⟩,⟨(R Z563 u91 91),(R u98 Z1740 98),Z2733,(R Z4039 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1988,(R u127 (R u123 Z3045 123) 127),(R Z4129 u109 109)⟩,⟨(R Z1153 u151 151),(R (R Z2195 u59 59) u171 171),Z3644,(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1217 96),Z2254,(R Z3901 u91 91)⟩,⟨Z349,(R (R Z1496 u95 95) u125 125),Z2539,Z3977⟩,⟨(R Z668 u109 109),Z1796,(R u63 Z2815 63),Z4062⟩,⟨(R Z964 u91 91),Z2039,(R u63 Z3135 63),Z4155⟩⟩,⟨⟨(R Z165 u2 2),Z1280,Z2295,Z3919⟩,⟨(R u65 Z446 65),(R u63 Z1566 63),(R u123 Z2628 123),Z4005⟩,⟨(R Z750 u143 143),Z1854,(R (R Z2909 u119 119) u128 128),Z4095⟩,⟨Z1023,Z2070,(R u63 Z3234 63),Z1023⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1332 82),(R u126 Z2374 126),Z3937⟩,⟨Z529,(R u98 (R u65 Z1689 65) 98),Z2691,Z4025⟩,⟨(R u96 (R u80 Z817 80) 96),(R u98 Z1942 98),(R Z2963 u125 125),Z4115⟩,⟨Z1074,(R u98 Z2148 98),Z3327,Z1074⟩⟩,⟨⟨Z320,(R u96 Z1437 96),(R (R Z2457 u16 16) u176 176),Z3957⟩,⟨(R (R Z590 u16 16) u140 140),Z1751,(R (R Z2750 u119 119) u125 125),(R Z4043 u91 91)⟩,⟨(R u82 Z901 82),(R Z2006 u111 111),(R u127 (R u123 Z3056 123) 127),Z4135⟩,⟨Z1158,(R u123 Z2216 123),Z3756,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1225 96),Z2261,Z3906⟩,⟨(R u80 Z388 80),(R u96 Z1527 96),(R u98 (R u82 Z2577 82) 98),Z3982⟩,⟨(R (R Z695 u16 16) u142 142),(R u98 Z1826 98),(R u63 Z2823 63),Z4081⟩,⟨Z970,Z2043,(R u63 Z3139 63),Z4160⟩⟩,⟨⟨(R Z191 u66 66),(R Z1287 u91 91),(R Z2302 u173 173),(R Z3923 u91 91)⟩,⟨(R Z507 u66 66),(R u63 Z1572 63),(R u123 Z2635 123),Z4010⟩,⟨(R (R Z776 u95 95) u111 111),Z1875,Z2919,Z4099⟩,⟨Z1038,Z2086,(R u63 Z3239 63),Z1038⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1364 u59 59) u155 155),(R u63 Z2388 63),Z3942⟩,⟨Z542,(R u34 (R Z1729 u2 2) 34),Z2697,Z4029⟩,⟨(R u96 (R u80 Z822 80) 96),Z1958,(R u126 Z2992 126),Z4119⟩,⟨(R u82 Z1109 82),(R u98 Z2158 98),Z3496,(R u82 Z1109 82)⟩⟩,⟨⟨Z334,Z1447,Z2472,Z3963⟩,⟨Z622,Z1769,(R u126 Z2781 126),(R Z4047 u91 91)⟩,⟨(R u82 Z909 82),Z2011,Z3084,Z4139⟩,⟨(R (R Z1177 u95 95) u119 119),Z2228,Z3818,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1185,Z2236,Z3868⟩,⟨Z342,(R Z1470 u157 157),Z2488,Z3969⟩,⟨Z634,Z1780,(R u126 Z2793 126),Z4054⟩,⟨Z917,Z2021,(R (R Z3096 u59 59) u188 188),Z4146⟩⟩,⟨⟨(R u65 Z125 65),Z1235,Z2273,Z3911⟩,⟨(R u1 Z411 1),(R u126 Z1535 126),(R (R Z2615 u59 59) u179 179),Z3992⟩,⟨Z735,(R u98 Z1837 98),Z2865,Z4086⟩,⟨(R u82 Z1007 82),Z2054,(R u126 Z3223 126),(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1319 82),Z2342,Z3929⟩,⟨Z518,(R u96 (R u80 Z1649 80) 96),Z2652,(R Z4017 u91 91)⟩,⟨(R u80 Z810 80),(R Z1903 u109 109),(R (R Z2938 u59 59) u185 185),Z4107⟩,⟨Z1063,Z2117,(R (R u63 (R Z3247 u59 59) 63) u191 191),Z1063⟩⟩,⟨⟨Z308,Z1398,(R u63 Z2398 63),Z3949⟩,⟨(R Z559 u91 91),(R u98 Z1736 98),(R Z2724 u181 181),(R Z4036 u91 91)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1983 u167 167),(R u126 Z3004 126),(R Z4126 u109 109)⟩,⟨Z1126,Z2174,Z3639,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1213 96),Z2250,Z3898⟩,⟨Z346,Z1481,Z2525,Z3974⟩,⟨Z658,Z1793,(R u63 Z2808 63),Z4059⟩,⟨Z949,Z2029,(R u123 Z3106 123),Z4150⟩⟩,⟨⟨(R u65 Z129 65),Z1260,Z2283,Z3915⟩,⟨(R u65 Z437 65),(R u126 (R u96 Z1542 96) 126),(R u123 Z2622 123),(R Z3998 u109 109)⟩,⟨(R (R Z747 u16 16) u143 143),(R u98 Z1841 98),Z2904,Z4092⟩,⟨(R u82 Z1011 82),Z2063,(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1328 82),(R u126 Z2369 126),Z3934⟩,⟨Z524,(R u34 (R u1 Z1666 1) 34),Z2679,Z4022⟩,⟨(R u80 Z814 80),(R u98 Z1932 98),Z2947,Z4111⟩,⟨Z1070,(R u34 Z2132 34),Z3317,Z1070⟩⟩,⟨⟨Z316,(R u96 Z1432 96),Z2435,Z3954⟩,⟨(R Z564 u91 91),(R u98 Z1742 98),Z2736,(R (R Z4040 u91 91) u109 109)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1991,(R u127 (R u123 Z3049 123) 127),(R Z4130 u109 109)⟩,⟨(R Z1154 u151 151),(R (R Z2196 u59 59) u171 171),Z3661,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1218,Z2255,Z3902⟩,⟨(R (R Z374 u16 16) u136 136),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3978⟩,⟨(R Z669 u109 109),Z1799,(R u63 Z2817 63),Z4063⟩,⟨(R Z965 u91 91),Z2040,(R u63 Z3136 63),Z4156⟩⟩,⟨⟨(R Z188 u66 66),(R Z1282 u91 91),(R Z2297 u173 173),Z3920⟩,⟨(R u65 Z449 65),(R u63 Z1568 63),(R u123 Z2629 123),Z4006⟩,⟨(R u80 Z751 80),Z1866,(R (R Z2910 u119 119) u128 128),Z4096⟩,⟨Z1025,Z2076,(R u63 Z3235 63),Z1025⟩⟩,⟨⟨(R u65 Z237 65),Z1337,(R u126 Z2375 126),Z3938⟩,⟨Z530,(R u98 (R u65 Z1692 65) 98),Z2692,Z4026⟩,⟨(R u80 Z818 80),(R u98 Z1943 98),Z2965,Z4116⟩,⟨Z1075,(R u98 Z2151 98),Z3328,Z1075⟩⟩,⟨⟨Z329,(R u96 Z1438 96),(R (R Z2458 u16 16) u176 176),Z3958⟩,⟨Z615,Z1752,(R Z2751 u125 125),(R Z4044 u91 91)⟩,⟨(R u82 Z903 82),(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3061 123) 127),Z4136⟩,⟨Z1161,(R Z2218 u111 111),Z3765,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z1226 96),Z2265,Z3907⟩,⟨(R u80 Z396 80),(R u96 Z1528 96),(R u98 (R u82 Z2583 82) 98),(R Z3983 u91 91)⟩,⟨(R u80 Z701 80),(R u98 Z1827 98),(R u63 Z2824 63),Z4082⟩,⟨(R u82 Z997 82),Z2045,(R u63 Z3140 63),Z4162⟩⟩,⟨⟨(R Z193 u66 66),(R u18 Z1297 18),Z2329,Z3924⟩,⟨(R Z511 u66 66),(R u63 Z1573 63),Z2636,Z4011⟩,⟨(R u80 Z804 80),Z1881,Z2922,Z4100⟩,⟨Z1043,Z2106,(R u63 Z3240 63),Z1043⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1366 u59 59) u155 155),(R u63 Z2390 63),Z3943⟩,⟨Z545,(R u98 Z1730 98),Z2699,Z4030⟩,⟨(R u96 (R u80 Z823 80) 96),Z1959,(R u126 Z2997 126),Z4120⟩,⟨(R u82 Z1113 82),(R u98 Z2160 98),Z3560,(R u82 Z1113 82)⟩⟩,⟨⟨Z335,Z1453,(R u80 Z2474 80),(R Z3964 u91 91)⟩,⟨Z628,Z1770,Z2782,(R Z4048 u91 91)⟩,⟨(R u82 Z910 82),Z2013,Z3086,Z4141⟩,⟨(R (R Z1179 u95 95) u119 119),Z2229,Z3842,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1192,Z2240,Z3895⟩,⟨Z343,(R Z1471 u157 157),Z2499,Z3970⟩,⟨Z647,Z1789,(R u126 Z2794 126),(R Z4055 u109 109)⟩,⟨Z922,Z2025,(R u123 Z3100 123),Z4147⟩⟩,⟨⟨(R u65 Z126 65),Z1236,Z2275,Z3912⟩,⟨(R u1 Z417 1),(R u126 Z1536 126),(R (R Z2616 u59 59) u179 179),Z3994⟩,⟨Z737,(R u98 Z1838 98),Z2897,Z4089⟩,⟨(R u82 Z1008 82),Z2056,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1322 82),Z2344,(R Z3930 u109 109)⟩,⟨Z519,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2655,Z4018⟩,⟨(R u96 (R u80 Z811 80) 96),(R u34 Z1906 34),(R u123 Z2940 123),Z4108⟩,⟨Z1064,(R u34 Z2119 34),(R u63 Z3269 63),Z1064⟩⟩,⟨⟨Z309,Z1402,(R u63 Z2399 63),Z3950⟩,⟨(R Z561 u91 91),(R u98 Z1737 98),(R Z2726 u181 181),(R Z4037 u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1984 u167 167),(R u126 Z3010 126),(R Z4127 u109 109)⟩,⟨Z1129,(R (R Z2191 u59 59) u171 171),Z3641,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1215,Z2252,Z3899⟩,⟨Z347,Z1490,Z2537,Z3975⟩,⟨(R Z666 u109 109),Z1794,(R u63 Z2811 63),Z4060⟩,⟨Z950,Z2031,Z3111,Z4153⟩⟩,⟨⟨(R u65 Z130 65),Z1267,Z2286,Z3916⟩,⟨(R u65 Z440 65),(R u126 Z1545 126),Z2623,Z4000⟩,⟨(R (R Z748 u16 16) u143 143),Z1850,(R (R Z2906 u119 119) u128 128),Z4093⟩,⟨(R u82 Z1012 82),Z2064,(R (R u126 Z3229 126) u128 128),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1329 82),Z2370,Z3935⟩,⟨Z525,(R u34 (R u1 Z1668 1) 34),Z2680,Z4023⟩,⟨(R u96 (R u80 Z815 80) 96),(R u98 Z1936 98),Z2948,Z4112⟩,⟨Z1071,(R u34 Z2135 34),Z3318,Z1071⟩⟩,⟨⟨Z317,(R u96 Z1433 96),Z2446,Z3955⟩,⟨Z565,(R u98 (R Z1745 u66 66) 98),(R (R Z2747 u119 119) u125 125),(R Z4041 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1997,(R u127 (R u123 Z3050 123) 127),(R Z4131 u109 109)⟩,⟨(R Z1155 u151 151),(R u123 Z2204 123),Z3690,(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1222 96),Z2257,Z3904⟩,⟨(R u80 Z381 80),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3979⟩,⟨Z671,(R u34 Z1810 34),(R u63 Z2820 63),Z4079⟩,⟨(R Z967 u91 91),Z2041,(R u63 Z3137 63),Z4158⟩⟩,⟨⟨(R Z189 u66 66),(R Z1283 u91 91),(R Z2299 u173 173),Z3921⟩,⟨(R u65 Z450 65),(R u63 Z1569 63),Z2630,Z4007⟩,⟨(R u80 Z752 80),Z1867,(R Z2911 u128 128),Z4097⟩,⟨Z1032,Z2077,(R u63 Z3236 63),Z1032⟩⟩,⟨⟨(R u65 Z238 65),Z1342,(R Z2377 u109 109),Z3940⟩,⟨Z531,(R u98 (R u65 Z1694 65) 98),Z2695,Z4027⟩,⟨(R u96 (R u80 Z819 80) 96),(R u98 Z1948 98),(R Z2990 u62 62),Z4117⟩,⟨(R u82 Z1103 82),(R u98 Z2154 98),Z3359,(R u82 Z1103 82)⟩⟩,⟨⟨Z332,(R u96 Z1439 96),(R (R Z2459 u16 16) u176 176),Z3959⟩,⟨Z618,Z1763,(R (R Z2752 u119 119) u125 125),(R Z4045 u91 91)⟩,⟨(R u82 Z906 82),(R (R Z2009 u111 111) u119 119),(R u123 (R Z3068 u91 91) 123),Z4137⟩,⟨Z1167,Z2223,Z3773,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1227,Z2266,(R Z3908 u109 109)⟩,⟨(R u80 Z399 80),(R u96 Z1529 96),(R u98 (R u82 Z2586 82) 98),(R Z3984 u91 91)⟩,⟨(R u80 Z712 80),(R u98 Z1828 98),(R u63 Z2826 63),(R Z4083 u109 109)⟩,⟨(R u82 Z998 82),Z2047,(R u126 Z3220 126),Z4163⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1303 18),Z2330,Z3926⟩,⟨Z512,(R u96 Z1643 96),(R u123 Z2640 123),Z4012⟩,⟨(R u96 (R u80 Z806 80) 96),Z1894,(R (R Z2933 u59 59) u185 185),Z4103⟩,⟨Z1051,(R Z2111 u109 109),(R u63 Z3244 63),Z1051⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1367 u59 59) u155 155),(R u63 Z2392 63),(R Z3944 u91 91)⟩,⟨Z547,(R u98 Z1731 98),Z2700,Z4031⟩,⟨(R u80 Z825 80),Z1977,(R u126 Z2998 126),Z4121⟩,⟨(R u82 Z1115 82),(R u98 Z2161 98),Z3613,(R u82 Z1115 82)⟩⟩,⟨⟨Z336,Z1464,(R u80 Z2476 80),Z3965⟩,⟨Z630,Z1777,Z2783,Z4051⟩,⟨(R u82 Z912 82),Z2016,(R (R Z3092 u59 59) u188 188),Z4142⟩,⟨(R (R Z1180 u95 95) u119 119),Z2230,Z3848,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
