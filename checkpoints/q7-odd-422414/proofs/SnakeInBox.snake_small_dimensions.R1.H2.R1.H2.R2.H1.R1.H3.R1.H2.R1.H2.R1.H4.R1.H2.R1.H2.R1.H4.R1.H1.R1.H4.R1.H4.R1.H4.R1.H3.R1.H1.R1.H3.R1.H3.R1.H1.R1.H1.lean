import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2386730 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136349911810076) (lf 90119) (lf 90119)) (lf 62125695688745) (lf 123709085524113) (lf 16443662563)) (node (node (lf 9731956877) (lf 136354877866086) (lf 9731956877) (lf 9731956877)) (lf 101717107957911) (lf 53332287348821) (lf 8657838145)) (node (lf 1946378259) (lf 105565801316508) (lf 121510733389981) (lf 3244363)) (node (lf 7046832169) (lf 120410416439435) (lf 136905372803273) (lf 3342709))) (node (node (node (lf 11208351879) (lf 131953073193006) (lf 11208351879) (lf 11208351879)) (lf 97318524493969) (lf 120410953392339) (lf 13724918087124272185396)) (node (lf 14161191059) (lf 66524279136297) (lf 119311441764505) (lf 3391773)) (node (lf 10478164998020038606860) (lf 1745097) (lf 106390194929471084095537232) (lf 3359067)) (node (lf 58827026554891) (lf 14832771277) (lf 15906726059) (lf 3506557))) (node (node (node (lf 11476770955) (lf 128655746220096) (lf 11476770955) (lf 11476770955)) (lf 3691421747) (lf 7852499029) (lf 136905641238713)) (node (lf 117110136316053) (lf 136901614297257) (lf 1794139) (lf 3506479)) (node (lf 123158188490896) (lf 963883583378350214) (lf 15705358563) (lf 3162467)) (node (lf 11879686315) (lf 114912858267791) (lf 130307900154029) (lf 117657408552976))) (node (node (node (lf 1171471) (lf 133055269191766) (lf 1171471) (lf 1171471)) (lf 12416622771) (lf 52232641470487) (lf 7315628093)) (node (lf 118209782161559) (lf 1548349) (lf 53332555817045) (lf 3350935)) (node (lf 100617059377319) (lf 14027399305) (lf 127008761233574) (lf 3244397)) (node (lf 97318524510375) (lf 53331750363153) (lf 132507057660081) (lf 126454038577176)))) (node (node (node (node (lf 1204359) (lf 1687630) (lf 1204359) (lf 1204359)) (lf 35737416605713) (lf 8855378520966094717072) (lf 134706483585203)) (node (node (lf 14026940559) (lf 133057014022256) (lf 14026940559) (lf 14026940559)) (lf 101167352135846) (lf 53332287348761) (lf 3326211)) (node (lf 6107127827) (lf 35738222010417) (lf 1008927827197329564) (lf 3457359)) (node (lf 11342766217) (lf 1053962173263995018) (lf 1080992019110232232) (lf 3424633))) (node (node (node (lf 13356032135) (lf 117659958689846) (lf 13356032135) (lf 13356032135)) (lf 132503030849681) (lf 133604958691475) (lf 136905641074869)) (node (lf 12013756563) (lf 66524279119897) (lf 136903762043081) (lf 3195173)) (node (lf 12953297049) (lf 56630687948871) (lf 12987084341976316444752) (lf 3490139)) (node (lf 129204361732267) (lf 14832738445) (lf 129207851638955) (lf 3408255))) (node (node (node (lf 13624270987) (lf 117661569302606) (lf 13624270987) (lf 13624270987)) (lf 7717937171) (lf 14295916693) (lf 136905574121656)) (node (lf 954862087519248530) (lf 136901614280857) (lf 12765570287955625000986) (lf 3359031)) (node (lf 1482921) (lf 5436416071) (lf 57731273482279) (lf 3408231)) (node (lf 12685025453) (lf 114363102478478) (lf 130307833036972) (lf 128652524994576))) (node (node (node (lf 113809185431691) (lf 128657491050586) (lf 113809185431691) (lf 113809185431691)) (lf 12685090997) (lf 12617996333166656798742) (lf 1711438234393477180)) (node (lf 963853893275631750) (lf 532541) (lf 6241869853) (lf 3473729)) (node (lf 100617059360903) (lf 8560262142083443769480) (lf 62129454243881) (lf 3408241)) (node (lf 792729753094504590) (lf 132505178595533) (lf 132506990543024) (lf 136349643374616)))) (node (node (node (node (lf 2617368583) (lf 1884262) (lf 2617368583) (lf 2617368583)) (lf 62126769446953) (lf 1728595) (lf 133605898215603)) (node (lf 7674638247921714299016) (lf 100617260679318) (lf 53332287332377) (lf 3482023)) (node (lf 120407060603019) (lf 1441222253865271344) (lf 6510338135) (lf 3293523)) (node (lf 12416524425) (lf 7315497035) (lf 59930565173323) (lf 3539321))) (node (node (node (lf 900812294652502150) (lf 128655075131446) (lf 900812294652502150) (lf 900812294652502150)) (lf 106114751733905) (lf 981902380739747986) (lf 66528306077785)) (node (lf 1220629) (lf 94298575369917379513745432) (lf 123709622493337) (lf 3326245)) (node (lf 15101075613) (lf 127007486189767) (lf 15101272273) (lf 3342687)) (node (lf 128654538801323) (lf 52232104534087) (lf 7584194667) (lf 3539327))) (node (node (node (lf 7453250302387237781643) (lf 128656685744206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 133602945163411) (lf 14832803989) (lf 1990891)) (node (lf 47832447000599) (lf 9150418326558640242840) (lf 14832853203) (lf 3522871)) (node (lf 30239724216359) (lf 7047159881) (lf 1612345298024710182) (lf 3539303)) (node (lf 15906349229) (lf 53331750412365) (lf 62129722499121) (lf 85772107743256))) (node (node (node (lf 113811198697611) (lf 126458870415456) (lf 113811198697611) (lf 113811198697611)) (lf 9002857885867424759956) (lf 119311441649815) (lf 1056881)) (node (lf 10268893321) (lf 499757) (lf 53332555702301) (lf 3178821)) (node (lf 819750800968704134) (lf 58829979607051) (lf 66528037642281) (lf 3506545)) (node (lf 96768768655502) (lf 114912858284177) (lf 64329148555347) (lf 113260167282716)))) (node (node (node (node (lf 9597689991) (lf 2031736) (lf 9597689991) (lf 9597689991)) (lf 106114751783085) (lf 63227757748243) (lf 7852679253)) (node (lf 3422773267) (lf 66524279136309) (lf 66526963769369) (lf 3490065)) (node (lf 119857170497674) (lf 12953526449) (lf 6376054863) (lf 3424599)) (node (lf 3154485291) (lf 14027432139) (lf 1630362445917274154) (lf 3391869))) (node (node (node (lf 2885902347) (lf 117660629778496) (lf 2885902347) (lf 2885902347)) (lf 7084346957107568115856) (lf 1744981) (lf 13872528070710125199416)) (node (lf 99516071190675) (lf 136901614297269) (lf 136904298930329) (lf 3359023)) (node (lf 15101075601) (lf 127008023109831) (lf 194620672491619) (lf 3473761)) (node (lf 4094009387) (lf 12322848423588720590862) (lf 7584194605) (lf 95667175669776))) (node (node (node (lf 95117487743115) (lf 123159664394326) (lf 95117487743115) (lf 95117487743115)) (lf 1482805) (lf 52232775721043) (lf 8657936445)) (node (lf 100615582834835) (lf 172627352502314) (lf 14698569883) (lf 3391803)) (node (lf 56628540203047) (lf 15638012103) (lf 127558852821190) (lf 3391851)) (node (lf 1360113478899417126) (lf 62127843434513) (lf 13577380161132188794928) (lf 113259898847256))) (node (node (node (lf 927837190414786698) (lf 136354475212896) (lf 927837190414786698) (lf 927837190414786698)) (lf 1396146674501828630) (lf 118761685926038) (lf 8658034785)) (node (lf 12416393353) (lf 4362575901) (lf 123709890978005) (lf 3342661)) (node (lf 3288670247) (lf 129206509478091) (lf 132506789404873) (lf 3424627)) (node (lf 26941189365777) (lf 132506252353741) (lf 1666395641519816786) (lf 126454307012636))))) (node (node (node (node (node (lf 155659) (lf 1425454) (lf 155659) (lf 155659)) (lf 35737416622097) (lf 132505178546321) (lf 16443662547)) (node (node (lf 9731956873) (lf 131957099724906) (lf 9731956873) (lf 9731956873)) (lf 101717107859607) (lf 66526426882133) (lf 3162371)) (node (lf 50029725442067) (lf 105565801250972) (lf 123709890928797) (lf 3359055)) (node (lf 7046897705) (lf 129206509461643) (lf 136905372803241) (lf 3252619))) (node (node (node (lf 13355835527) (lf 136351119769646) (lf 13355835527) (lf 13355835527)) (lf 132503030849705) (lf 133605092925651) (lf 136905641320661)) (node (lf 10403111059) (lf 66524279136281) (lf 123709622509769) (lf 3490077)) (node (lf 10537361549) (lf 1745101) (lf 12987084341976450695256) (lf 3391835)) (node (lf 7181000715) (lf 15906513101) (lf 130307900137643) (lf 3539325))) (node (node (node (lf 13624254603) (lf 131954281152576) (lf 13624254603) (lf 13624254603)) (lf 7717953587) (lf 14564368595) (lf 136905641107641)) (node (lf 117110136348821) (lf 136901614297241) (lf 52233044189211) (lf 3522863)) (node (lf 123158188458128) (lf 1035941177416278150) (lf 16242229475) (lf 3309923)) (node (lf 12684992683) (lf 113813078204559) (lf 132507057627309) (lf 119856431841296))) (node (node (node (lf 25839664226315) (lf 136353804124246) (lf 25839664226315) (lf 25839664226315)) (lf 12685058227) (lf 12617996333166656897094) (lf 1711438234930479196)) (node (lf 118209782145171) (lf 4362575925) (lf 53332555817037) (lf 3375425)) (node (lf 127005338443943) (lf 15638143177) (lf 1908841) (lf 3309933)) (node (lf 97318524510351) (lf 62127843385361) (lf 132506789224625) (lf 128653061865496)))) (node (node (node (node (lf 1204363) (lf 1753174) (lf 1204363) (lf 1204363)) (lf 62126769446957) (lf 8855446076609906966672) (lf 16309313747)) (node (node (lf 114910844559501) (lf 136355548954736) (lf 114910844559501) (lf 114910844559501)) (lf 101167352135830) (lf 66526426882121) (lf 3350935)) (node (lf 6107127819) (lf 11806492703664571351088) (lf 1008927827197264028) (lf 3490127)) (node (lf 15637749927) (lf 1679437) (lf 1117020816129196200) (lf 3449251))) (node (node (node (lf 13745036271623) (lf 119858981978166) (lf 13745036271623) (lf 13745036271623)) (lf 106114751766673) (lf 133605361377491) (lf 134706416484532)) (node (lf 14161240211) (lf 66524816023593) (lf 119311441666201) (lf 3227941)) (node (lf 15100780697) (lf 56630687883271) (lf 123709890961617) (lf 3539291)) (node (lf 129204227498123) (lf 15906480269) (lf 15772246187) (lf 3441023))) (node (node (node (lf 11476885643) (lf 119860592590926) (lf 11476885643) (lf 11476885643)) (lf 11289920813158069854226) (lf 14832836821) (lf 136905573990584)) (node (lf 1237015) (lf 136902151184553) (lf 12765570287955624935450) (lf 3408183)) (node (lf 1482925) (lf 5973286983) (lf 1612345848116297798) (lf 3424615)) (node (lf 11879686285) (lf 114363102445710) (lf 131957301805228) (lf 131951059927056))) (node (node (node (lf 96216999387271) (lf 131956025983066) (lf 96216999387271) (lf 96216999387271)) (lf 12416622741) (lf 12617996332616565440534) (lf 1056863)) (node (lf 963870385950048390) (lf 4094074909) (lf 6510321749) (lf 3506497)) (node (lf 127005875364007) (lf 1663051) (lf 66527500755017) (lf 3441009)) (node (lf 96768768688294) (lf 114912858316945) (lf 132506722107568) (lf 1277980)))) (node (node (node (node (lf 4764852231) (lf 1917034) (lf 4764852231) (lf 4764852231)) (lf 62125695639569) (lf 63227757764691) (lf 1099011914909499570)) (node (lf 1204243) (lf 1515577) (lf 66526426865689) (lf 3514795)) (node (lf 85772310036618) (lf 11806492703664571351088) (lf 6510338127) (lf 3342675)) (node (lf 15637881001) (lf 6241787981) (lf 59930564976683) (lf 3187075))) (node (node (node (lf 1138699) (lf 131953610063926) (lf 1138699) (lf 1138699)) (lf 132504104607913) (lf 1089988771796639890) (lf 66528305946681)) (node (lf 15944596496403) (lf 94300641405253634983526424) (lf 136903762026649) (lf 3162407)) (node (lf 12953264273) (lf 113812943986823) (lf 123709823844560) (lf 3375457)) (node (lf 128654404575370) (lf 12322848423588720623686) (lf 7315742797) (lf 83572547584016))) (node (node (node (lf 1155085) (lf 131955220676686) (lf 1155085) (lf 1155085)) (lf 100067639189650) (lf 16443416725) (lf 1990875)) (node (lf 47832446984211) (lf 9150449853405299277976) (lf 14832853195) (lf 3211577)) (node (lf 56628003282983) (lf 99135754527527676485877768) (lf 128108608643271) (lf 3309929)) (node (lf 8707709976289488486540) (lf 53331750412361) (lf 62129454063665) (lf 1245208))) (node (node (node (lf 113811198697607) (lf 128657893703776) (lf 113811198697607) (lf 113811198697607)) (lf 1499191) (lf 118211661586583) (lf 1056865)) (node (lf 12416393367) (lf 499741) (lf 6510321693) (lf 3227973)) (node (lf 1035923583082487942) (lf 12175256455500821782538) (lf 13282196222757367775272) (lf 3539313)) (node (lf 96218677297294) (lf 132506252353743) (lf 64329148555315) (lf 117658213859356)))) (node (node (node (node (lf 11208302727) (lf 100067235512366) (lf 11208302727) (lf 11208302727)) (lf 97318524526737) (lf 63228026183699) (lf 7852679221)) (node (lf 5570453523) (lf 35737953558569) (lf 66526426767385) (lf 3293463)) (node (lf 1286173) (lf 106115490054320) (lf 12913153249393756520526) (lf 3473751)) (node (lf 58827026571307) (lf 14832738507) (lf 1630361895557480490) (lf 3416479))) (node (node (node (lf 5033517067) (lf 119859653066816) (lf 5033517067) (lf 5033517067)) (lf 8855234388183685070992) (lf 6241820755) (lf 13872528070710125068344)) (node (lf 117108257235091) (lf 106115288719529) (lf 136903761928345) (lf 3408175)) (node (lf 105563586494608) (lf 118211393151111) (lf 194621209362531) (lf 3490145)) (node (lf 4094042157) (lf 12322848423038629232654) (lf 13429734148749316948012) (lf 100065222246416))) (node (node (node (lf 774704907479523466) (lf 126458199326806) (lf 774704907479523466) (lf 774704907479523466)) (lf 3825639475) (lf 52232775721031) (lf 7852630109)) (node (lf 118207768879251) (lf 172627352502298) (lf 14698504347) (lf 3473723)) (node (lf 56628003266567) (lf 13490512009) (lf 127558852821158) (lf 3441003)) (node (lf 1360113478899417102) (lf 62128917192781) (lf 13577380161131920359472) (lf 117657945423896))) (node (node (node (lf 927837190414786694) (lf 128658296356966) (lf 927837190414786694) (lf 927837190414786694)) (lf 1396146674501730326) (lf 118761685827734) (lf 8658034753)) (node (lf 14564139161) (lf 106115557138589) (lf 123709890977997) (lf 3162439)) (node (lf 3825541159) (lf 113813212455051) (lf 132506789404841) (lf 3473779)) (node (lf 62125695688749) (lf 123709085556881) (lf 1666395641519816754) (lf 128653330300956))))) (node (node (node (node (node (lf 141838208024582) (lf 1490998) (lf 141838208024582) (lf 141838208024582)) (lf 62126769446959) (lf 132506252353681) (lf 16443662515)) (node (node (lf 114908697059465) (lf 133056611369066) (lf 114908697059465) (lf 114908697059465)) (lf 100617327796375) (lf 53332287348809) (lf 3187075)) (node (lf 1946378251) (lf 103915929829532) (lf 123709890863261) (lf 3408207)) (node (lf 11879653543) (lf 981897982156300426) (lf 136904835670185) (lf 3375481))) (node (node (node (lf 11208417415) (lf 105565330604086) (lf 11208417415) (lf 11208417415)) (lf 106114751783057) (lf 118211795902611) (lf 136905641320629)) (node (lf 12013723795) (lf 35737953542169) (lf 136904298930391) (lf 3522845)) (node (lf 8117414155484147122316) (lf 14228750536) (lf 12987084341976450695248) (lf 3440987)) (node (lf 10994736874783114616842) (lf 14027432077) (lf 15772442827) (lf 3359103))) (node (node (node (lf 10403045515) (lf 133053792796736) (lf 10403045515) (lf 10403045515)) (lf 3691405331) (lf 14832804051) (lf 136904835801273)) (node (lf 954848893111279762) (lf 106115288703129) (lf 51133398278171) (lf 3244337)) (node (lf 160532187676712) (lf 1035945575462789254) (lf 16242262243) (lf 3342691)) (node (lf 11611234445) (lf 114363102478534) (lf 131957302050988) (lf 123154966773776))) (node (node (node (lf 43433863553039) (lf 123159932829786) (lf 43433863553039) (lf 43433863553039)) (lf 12148170901) (lf 12617996333166656897046) (lf 1711438234930479164)) (node (lf 118209782145159) (lf 4362575917) (lf 6510321755) (lf 3408193)) (node (lf 100616656707719) (lf 14564270217) (lf 66528037642343) (lf 3285391)) (node (lf 97318524477583) (lf 62128917192721) (lf 132506990739664) (lf 131951596797976)))) (node (node (node (node (lf 9799024774) (lf 1785946) (lf 9799024774) (lf 9799024774)) (lf 62125695672337) (lf 8855446076609906933904) (lf 16309313715)) (node (node (lf 14026940553) (lf 136355683172466) (lf 14026940553) (lf 14026940553)) (lf 828762948696850582) (lf 66526426882073) (lf 3416479)) (node (lf 10404368996933625331722) (lf 1441222253865304120) (lf 995415378645057692) (lf 3539279)) (node (lf 12416589993) (lf 5436448843) (lf 1117024664621220008) (lf 3473785))) (node (node (node (lf 756688309946753158) (lf 123157516910646) (lf 756688309946753158) (lf 756688309946753158)) (lf 132504104607917) (lf 120410953375891) (lf 136355885252788)) (node (lf 14161436819) (lf 66524816023577) (lf 136903762043033) (lf 3260709)) (node (lf 12953297041) (lf 12027736546106405347334) (lf 15101305049) (lf 3211615)) (node (lf 129204361715851) (lf 8707854109071898132620) (lf 1062978719843958954) (lf 3473791))) (node (node (node (lf 13624369291) (lf 123159127523406) (lf 13624369291) (lf 13624369291)) (lf 100617462112403) (lf 16443449557) (lf 1121530463204868280)) (node (lf 47830433718291) (lf 136902151184537) (lf 12765570287405265141786) (lf 3424567)) (node (lf 12081004712) (lf 7047028807) (lf 1612345848116297766) (lf 3457383)) (node (lf 15906250925) (lf 113813011087502) (lf 1974385) (lf 133050571571216))) (node (node (node (lf 113809185431687) (lf 133055537627226) (lf 113809185431687) (lf 113809185431687)) (lf 16443187381) (lf 119311441748167) (lf 25636634718)) (node (lf 1253401) (lf 499765) (lf 53332555767837) (lf 3522881)) (node (lf 127005338427527) (lf 58829979639883) (lf 66527500754985) (lf 3457393)) (node (lf 792729753094504590) (lf 123709085573321) (lf 1085497268139327664) (lf 100066027552796)))) (node (node (node (node (lf 2617434119) (lf 1966192) (lf 2617434119) (lf 2617434119)) (lf 62126769446929) (lf 63228026200147) (lf 2007157)) (node (lf 1812127763) (lf 35737953558581) (lf 66526963769417) (lf 3547567)) (node (lf 119857237680274) (lf 12953559225) (lf 6376087639) (lf 3359063)) (node (lf 15637749897) (lf 7315529805) (lf 1630362445917470794) (lf 3219847))) (node (node (node (lf 2885804043) (lf 136351656640566) (lf 2885804043) (lf 2885804043)) (lf 132503030800529) (lf 1089990970819895442) (lf 66527500640313)) (node (lf 46731190542357) (lf 106115288719541) (lf 136904298930377) (lf 3326247)) (node (lf 15100747921) (lf 127008023060679) (lf 1859683) (lf 3408225)) (node (lf 1417261) (lf 12322785372643846045710) (lf 7315742765) (lf 85771570872336))) (node (node (node (lf 15944059559947) (lf 133054732320846) (lf 15944059559947) (lf 15944059559947)) (lf 133052988022930) (lf 9003002018649834406036) (lf 1925339)) (node (lf 47832446984199) (lf 4094058539) (lf 14832853147) (lf 3277113)) (node (lf 56628540153895) (lf 14027399367) (lf 128108608643239) (lf 3342697)) (node (lf 1433647) (lf 62128917192783) (lf 13577380161132188991568) (lf 100065759117336))) (node (node (node (lf 783705509597364358) (lf 131956428636256) (lf 783705509597364358) (lf 783705509597364358)) (lf 31339772796967) (lf 118761685926086) (lf 1056833)) (node (lf 14563877015) (lf 4362575925) (lf 6241820701) (lf 3260741)) (node (lf 1035927981128999046) (lf 12175328513094859710474) (lf 13282196226605859799080) (lf 3359091)) (node (lf 1450033) (lf 123709085573265) (lf 64329148424243) (lf 119857237147676)))) (node (node (node (node (lf 13355786375) (lf 105564793733166) (lf 13355786375) (lf 13355786375)) (lf 132503030849709) (lf 12470404365078758055954) (lf 8121131093)) (node (lf 10134659219) (lf 35737953558553) (lf 123709622509781) (lf 3162395)) (node (lf 51129237069837) (lf 178126521466952) (lf 1843297) (lf 3490135)) (node (lf 7181017131) (lf 15906480331) (lf 15906726115) (lf 3441021))) (node (node (node (lf 9597722763) (lf 123158187999296) (lf 9597722763) (lf 9597722763)) (lf 8855301943827363070096) (lf 7852433491) (lf 13872528070709319761976)) (node (lf 99516339626131) (lf 106115288719513) (lf 8265118743802991411352) (lf 3440943)) (node (lf 123155772539024) (lf 127007486173319) (lf 194621209395299) (lf 3514795)) (node (lf 7315267629) (lf 114912858300615) (lf 132507057873101) (lf 105562780467216))) (node (node (node (lf 918828892453707914) (lf 128657222615126) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094107701) (lf 52232775720983) (lf 7852630077)) (node (lf 100615582834823) (lf 172627352436762) (lf 990912328639266970) (lf 3506491)) (node (lf 56628540137479) (lf 14564335817) (lf 1044962122311188646) (lf 3457387)) (node (lf 1360113478899384334) (lf 62127843418129) (lf 132507057856721) (lf 119856968712216))) (node (node (node (lf 44533509398543) (lf 131956831289446) (lf 44533509398543) (lf 44533509398543)) (lf 1396146124410372118) (lf 118211594469526) (lf 8657969249)) (node (lf 7969822186296669536392) (lf 106115557073053) (lf 123709890977949) (lf 3424585)) (node (lf 7046766631) (lf 120410282221707) (lf 136904835915977) (lf 3506547)) (node (lf 35737416622121) (lf 132505178579089) (lf 1666395641519685682) (lf 131951865233436))))) (node (node (node (node (node (lf 1138823) (lf 1572928) (lf 1138823) (lf 1138823)) (lf 62125695688721) (lf 8265082710607389065360) (lf 134706483716307)) (node (node (lf 11879456911) (lf 136355146301546) (lf 11879456911) (lf 11879456911)) (lf 828762948696850582) (lf 66526963769431) (lf 3293443)) (node (lf 6107144219) (lf 1581121) (lf 1008927827197329612) (lf 3440975)) (node (lf 12416524455) (lf 1053955576194228362) (lf 1117024664621465768) (lf 3408249))) (node (node (node (lf 13355901063) (lf 113261912113206) (lf 13355901063) (lf 13355901063)) (lf 132504104607919) (lf 120410819158163) (lf 134706483601589)) (node (lf 14161207443) (lf 66524816023605) (lf 123709622509721) (lf 3178789)) (node (lf 10537345169) (lf 1630279) (lf 12987084341976450662480) (lf 3473755)) (node (lf 96218878664843) (lf 15906611405) (lf 15772442795) (lf 3383707))) (node (node (node (lf 11476787339) (lf 136352327729216) (lf 11476787339) (lf 11476787339)) (lf 7717969971) (lf 16443416787) (lf 136905574121688)) (node (lf 954862087250813074) (lf 136902151184565) (lf 12765570287955625001034) (lf 3162419)) (node (lf 1417385) (lf 1646665) (lf 1892455) (lf 3359079)) (node (lf 15906218155) (lf 936862535504150670) (lf 1080994218401956012) (lf 126453501706256))) (node (node (node (lf 96216999387275) (lf 126458467762266) (lf 96216999387275) (lf 96216999387275)) (lf 16443154611) (lf 12617969311018801217558) (lf 1711438234930348092)) (node (lf 819738705199775878) (lf 4362575901) (lf 53332555816989) (lf 3440961)) (node (lf 127005875314855) (lf 15638012041) (lf 62129454243913) (lf 3375473)) (node (lf 96218744414351) (lf 123709085573325) (lf 132506990739632) (lf 133051108442136)))) (node (node (node (node (lf 1543626759) (lf 1835104) (lf 1543626759) (lf 1543626759)) (lf 35737416572945) (lf 8855446076609772716176) (lf 16309182643)) (node (lf 14027202705) (lf 101167352037526) (lf 66526963769429) (lf 3449251)) (node (lf 120407060603027) (lf 1441222253865304112) (lf 6510338139) (lf 3162451)) (node (lf 15637815465) (lf 6241755211) (lf 1925227) (lf 3506553))) (node (node (node (lf 900812294115631238) (lf 126456051843126) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030833297) (lf 133605092909203) (lf 2039929)) (node (lf 7748434236364146507923) (lf 66524279021593) (lf 136904298930389) (lf 3309861)) (node (lf 15100780689) (lf 118211393167559) (lf 15101305041) (lf 3318163)) (node (lf 95669055742090) (lf 1695823) (lf 1941613) (lf 3506559))) (node (node (node (lf 13624500363) (lf 126457662455886) (lf 13624500363) (lf 13624500363)) (lf 133602945179827) (lf 16443482325) (lf 136904768684216)) (node (lf 47830433718279) (lf 7084382990303170461848) (lf 121510733439179) (lf 3473719)) (node (lf 1368103) (lf 5973352521) (lf 1612345848116068390) (lf 3506535)) (node (lf 12684992653) (lf 1712209) (lf 62129722695729) (lf 136349106503696))) (node (node (node (lf 113811198713999) (lf 136354072559706) (lf 113811198713999) (lf 113811198713999)) (lf 16443220149) (lf 119311441748119) (lf 1056889)) (node (lf 10268893333) (lf 4094009373) (lf 6510321741) (lf 3547567)) (node (lf 127005875298439) (lf 58829174300683) (lf 66528037642313) (lf 3482023)) (node (lf 96768768688270) (lf 132505178595529) (lf 1990771) (lf 105563585773596)))) (node (node (node (node (lf 4765048839) (lf 1982578) (lf 4765048839) (lf 4765048839)) (lf 91880723694654925561987088) (lf 63228026216531) (lf 8121131123)) (node (lf 5570224147) (lf 31339772813337) (lf 53332287234073) (lf 3383707)) (node (lf 119857237680266) (lf 12953559217) (lf 6376087631) (lf 3408215)) (node (lf 1400875) (lf 7315628109) (lf 1630362445917470762) (lf 3375485))) (node (node (node (lf 5033287691) (lf 113262583201856) (lf 5033287691) (lf 5033287691)) (lf 132504104607889) (lf 1089990970954113170) (lf 13872528070710125199448)) (node (lf 46732801187861) (lf 101717107974297) (lf 123709622395033) (lf 3244331)) (node (lf 15101075609) (lf 118210990497927) (lf 63229100089443) (lf 3440993)) (node (lf 3288703019) (lf 12322848423588720623630) (lf 7584194637) (lf 1179664))) (node (node (node (lf 42333143965709) (lf 136353267253326) (lf 42333143965709) (lf 42333143965709)) (lf 133053122240658) (lf 1761367) (lf 16242262234)) (node (lf 10256632912558071889926) (lf 3422904347) (lf 14698569931) (lf 3359035)) (node (lf 30239724199943) (lf 14564270279) (lf 128108608413863) (lf 3359083)) (node (lf 26941189349415) (lf 53331750412305) (lf 13577380161132188991536) (lf 105563317338136))) (node (node (node (lf 927820697673220230) (lf 133055940280416) (lf 927820697673220230) (lf 927820697673220230)) (lf 1396146674501828646) (lf 972895731106496662) (lf 8658034801)) (node (lf 119309428007061) (lf 4362575917) (lf 6241755165) (lf 3293509)) (node (lf 1035927981531652230) (lf 120410416455883) (lf 136905372803303) (lf 3391859)) (node (lf 35737416622125) (lf 132505178595473) (lf 63228563054643) (lf 123155772080156)))) (node (node (node (node (lf 10134610055) (lf 123156980039726) (lf 10134610055) (lf 10134610055)) (lf 106114751783081) (lf 12470512453668838203410) (lf 8121131061)) (node (lf 12013707411) (lf 66524816023607) (lf 136903762043093) (lf 3293467)) (node (lf 10478164998020038606868) (lf 1679561) (lf 53332690018385) (lf 3539287)) (node (lf 7181033515) (lf 13758980237) (lf 15906726091) (lf 3473789))) (node (node (node (lf 10403029131) (lf 126456722931776) (lf 10403029131) (lf 10403029131)) (lf 1466419) (lf 6241853525) (lf 136905641238745)) (node (lf 117108525670547) (lf 136902151184567) (lf 9150562459341049888920) (lf 3457327)) (node (lf 123158188490904) (lf 127008023044231) (lf 133606435250403) (lf 3539297)) (node (lf 7315365933) (lf 114912858300559) (lf 132507057873069) (lf 113259361976336))) (node (node (node (lf 918828892453732493) (lf 131955757547606) (lf 918828892453732493) (lf 918828892453732493)) (lf 7852204085) (lf 52232641470535) (lf 7852499005)) (node (lf 118207768879239) (lf 172626681348122) (lf 1810525) (lf 3522875)) (node (lf 10847144907794660253702) (lf 15638077641) (lf 127558852591782) (lf 3539307)) (node (lf 1360112928808026126) (lf 62128917192777) (lf 132507057856689) (lf 123155503644696))) (node (node (node (lf 10035389090457605750796) (lf 133056342933606) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 101717107957927) (lf 1777753) (lf 8657969217)) (node (lf 1269787) (lf 105565801316524) (lf 121510733455517) (lf 3162443)) (node (lf 3825606697) (lf 129207314800843) (lf 136904835915945) (lf 3539315)) (node (lf 26941189333009) (lf 132506252353737) (lf 1666395090623021106) (lf 133051376877596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x207a447c42b08e9 0x207240fc7c5040e 0x1ef240ec207042a 0x1ee640e87b9040a) (w 0xf2240ec35d0649 0x1d1a448c3cd06aa 0x1e2c35e48938f4e 0x21e244bc74b112b)) (q (w 0x1f8244cc8710aca 0x22762b2889b8932 0x1f9244fc7a70dc5 0x228644588750932) (w 0xf22451c04700e9 0x1bb2452c06f07d6 0x226c43846ed8d2a 0x1e2c3c4489b9102))) (q (q (w 0x1daa454c6e7114f 0xc92455c7890f16 0x1e9c35c44ab8956 0x1cde3c58736915b) (w 0x19b2457c5650c6d 0x1e12458c6970f4a 0x1e2431d48b38f4e 0x1e9c3d247898d1e)) (q (w 0x22de3368733116b 0x224c3c248b98a4e 0x1594457854b1177 0x1b5e3d386d6917b) (w 0x22fe43e83e50f8d 0x230640a83e50f6d 0x51437b872f0d5d 0x1a443a648c3863a)))) (q (q (q (w 0x1e34463c551118b 0x22d645a87849193 0x233645788cb8cda 0x1b2235cc89f0d71) (w 0x62c2c648b39166 0x234600f83ca919f 0x234e1e583991039 0x1e9446ac7a70ecd)) (q (w 0xfac1f8832491af 0x364128828a91b3 0x23761bd832491b7 0x76234cc73d0d31) (w 0x22b43b348df82b2 0xc42471c1d911c3 0x1ebc33648e5840a 0x23a61f2852691cf))) (q (q (w 0xf32475c0df08f5 0x143c40648d391a6 0x67c0ed48ed901e 0x176a478c80311df) (w 0xc4429388f38c6a 0x23d637187330ece 0x92c35387930d8d 0x155c2c5424b828a)) (q (w 0xdec1e246c786b2 0xc2a47cc3e911ef 0x9b431648fb85d2 0x187c17686648c5b) (w 0xe8c2f348fd8cde 0x15c42eb48ff8bd6 0xd7423d49018402 0x23543a3490386aa))))) (q (q (q (q (w 0x153c46ac5d50e8f 0x241633785b10aca 0x159431e88ab0bad 0x242633789078b62) (w 0xd541a183e90649 0x94e13082529217 0x179a486c6d70dc5 0x5ac2ad490f8aee)) (q (w 0x15dc256864e9223 0x1e643cd87349227 0x1e5a48bc525122b 0x1cf439d49198d2e) (w 0x149448ec6eb1237 0x1c263b78708923f 0x1cf438549218f5a 0x248e34786cc8e17))) (q (q (w 0x24963cc879b0dc9 0x32493c5151019 0x24ae08789298222 0x1ccc390c7a70e41) (w 0x1a4e34986dc925b 0x1ca2497c79b0db1 0x1c843cb46938d26 0x24ce1f683249263)) (q (w 0x24ca49ac3390789 0x1eac336493389f6 0x24de0cf88128f57 0x2012255c4a10955) (w 0x1a4435f4939848e 0x24f637481dd1277 0x45608b800b0229 0x202a08bc3e70649)))) (q (q (q (w 0x1b2249fc8090a32 0x22a431d46c98f4e 0x250e36486e29283 0x1c524a2c78b0e31) (w 0x251e3c287158f4e 0x25262ed86950ee5 0x19b435f876f0f59 0x1b0a4a5c1dd0d7f)) (q (w 0x69c0f7494d8d2a 0x25460b58290929f 0x20b441484871069 0x254e38a87329053) (w 0x192a4aac79b0f31 0xa7c43c4957895a 0x1aa24acc82d107a 0x256e0a286d30f2a))) (q (q (w 0xc724aec2190299 0x1a2c358495f8de2 0x1444407468b828a 0x257610f895c8d63) (w 0x11e24b0c91d061d 0x89c18d4963885a 0xb6c49786ca92cb 0x2454294496784fa)) (q (w 0x1c0e3d3870292d3 0x211a391c79b0e45 0xf2a4b5c6750cde 0x1d2c2a7496d8672) (w 0x19bc43c496f8d1e 0x1c41e549718ce6 0x1b3644a86cc92e7 0xf2c1e2804900e9)))))) (q (q (q (q (q (w 0x1c64234880a912b 0x1424bac6bd0d1e 0x4561cd84fb022a 0x157a4bbc9271015) (w 0x5ac0f9497982d6 0xf241a2804f12f7 0x219a4bec0710796 0x1e924bfc87f082e)) (q (w 0x227e336830f113e 0x71c0f5498185f2 0x260e1f9821d0bd2 0xaca4c2c5650a9d) (w 0x1ac440542b392b6 0x256e29b88128d63 0x14dc4394987902e 0x262e13280c89313))) (q (q (w 0xde40d485c10b59 0x26362e185e48b83 0x12844c7c42508f1 0x179c1af858a9323) (w 0x181412a49938bd2 0x87c0f8499584ce 0x1cf43d7499782c2 0xd741b185ea8f5f)) (q (w 0x266e1cc840e9333 0x26761e583cd06ba 0x21924cfc6910ed9 0x172a4d0c7f709d2) (w 0xc8c20749a38746 0x1e9c3ab49a58642 0xf2a4d3c7850eaf 0x67c16e49a9867a)))) (q (q (q (w 0x52c16849ab85e6 0x80c18842d1828e 0x1de63c58778935b 0x1b8c4d7c7a70ee9) (w 0x179c1d185c89363 0x26d60c989b38bd6 0x199c4dbc9250619 0x19ac27982f91373)) (q (w 0x26f63ab87969377 0x26bc3b349bf8b2a 0x1ddc3cd86ca9383 0x246648c87749387) (w 0x91c17985fb0cce 0x1e1431e49c58cd6 0x198c4aa8786938f 0x91c4b349c98c72))) (q (q (w 0x243648682da9397 0x67c0ef86cd04ed 0x1e4c34149cd848e 0x51400286a7139f) (w 0x66e0cd81a113a3 0x20620d0c4990c75 0x1e6c3bb49d38c2e 0x275e4d7878493ab)) (q (w 0x27662fd89c304f1 0x1b2c31d845d04f1 0x1ddc34b868d0f0a 0x18ea22ec66b0eea) (w 0x118422c82791166 0x1176335845d0bfa 0x77a230c1f50bd1 0x53c2a848b3833e))))) (q (q (q (q (w 0x1ddc3cd874893b7 0x76c35c830e8eef 0x19ac10182e913bb 0xa1e11f828693bf) (w 0x1a0e34286830009 0x1e72342c3550689 0x126429447898f12 0x278e497874893c3)) (q (w 0xf2a4f2c9550ed1 0xa8c22e49e7804e 0x27ae30b85fc93d3 0x1a161e686850791) (w 0x1aea4f6c1c10365 0x27c636c89ef8f36 0x27ce14e829f0fd1 0x8cc4fac3050635))) (q (q (w 0x27e60a3814913ef 0x27624fdc19f1045 0xfbc19249d9848e 0x27fe12382de93fb) (w 0x1b7a500c15903bd 0xbcc33346958d2a 0x68236fc66b09e6 0x5642a841a18546)) (q (w 0x281636b87969407 0x1992503c6910d9d 0xdfc1e64a098b5e 0x91c30b845c9417) (w 0x283614f831088bb 0x283e1f282070bb5 0x159431e4a118cd6 0x1a4634886e89427)))) (q (q (q (w 0x285640785131011 0x1db250bc8ed06fe 0x1db618886918d22 0x201a50cc3e50bb5) (w 0x91c2ff4a1b853e 0xc344a18278943b 0x12ac06d84769287 0x1d763b7875c88ef)) (q (w 0x7240f7476f8db6 0x6140f74a1f8386 0x1d36503874c9443 0x278e2a889e313fd) (w 0x1662503c24705b5 0x1e6c3ac4a23833e 0x165a513c6cb144b 0x10ca3b7c2dd0ede))) (q (q (w 0xaec18d4a29888e 0x28b61f783ca9457 0x76a517c69505b1 0x53c2ae48e191c2) (w 0x27be4f787588abb 0x1792518c59b03b6 0x1e4c3874a338b5e 0x28d62b1854a8e1f)) (q (w 0x1f4a37fc7930dfd 0x13e44994a37826e 0x28e61f985329267 0x208641082030f95) (w 0x208251dc1d5040a 0x19ac50948218f72 0x28f62d886689427 0x211a51fc6551075))))))) (q (q (q (q (q (q (w 0x12741924a418546 0x290e23e8479065e 0x2916251832f08f5 0x1d2c2cd83b10aa1) (w 0x1af4346868f0eb2 0x14dc0cf81df0d76 0x1a3e2d885d88d1b 0xa2a3a5c78b0e95)) (q (w 0xf323acc173030e 0x1141e44a478672 0x292e27d83249493 0xc92526c2f30fdd) (w 0x240c23c8a4f8896 0xcbc1e24a518742 0x17a40c7858a94a7 0x128c1924a558bca))) (q (q (w 0xcec23e4a57893a 0x9ec36681d894b3 0x296e25a83248d9b 0x118252ec9d70c75) (w 0x1dd42fc4a5f8b5e 0xc9234bc5370d2e 0x9b43154775888a 0x292a530c6470c9e)) (q (w 0x123431d4a6389f2 0x20fc29b884094cb 0x29a6364876694cf 0x29ae2a7874d04f5) (w 0x29b62b186150c8d 0x191c32581930b11 0x176c3a3854e94df 0x6b40f94a718cd6)))) (q (q (q (w 0x19ac4df866894e7 0x29d63ae8598937f 0x76a08bc3ed022d 0xfcc1e24a779276) (w 0x1b0e4a486c294f3 0x1bc23acc7590521 0x252618e8005139e 0x1dba4e7c3ff0649)) (q (w 0xd5c1a04a7b833e 0x25864b0852294fb 0x142628483230a15 0x1dc2285c68112c1) (w 0x12ac47547718e7a 0x2436486830e91d7 0x192a4b0c37f0789 0xa2a53fc6470326))) (q (q (w 0x22d431d4a81849a 0x2a0e30b88b58cda 0x1ea2542c8b70a45 0x2a1e33684c70e46) (w 0x2a26287867309ca 0x2a2e1af83550abd 0xc32546c4a508f1 0x2a4633a8a8f85f2)) (q (w 0x250633d89410619 0xc84299812f0811 0xe9c2e44a938646 0x11cc2388454952b) (w 0x2a662d88594952f 0x64400e835b0061 0x6462bb85ea803b 0xd6e23489530a4d))))) (q (q (q (q (w 0x12c625b84b10649 0x7d425bc5630bd5 0x296e2578a5a92a7 0x2a524e7c3f9139d) (w 0x2a6e2f585e5039a 0x3454ec1a70299 0x10d254fc16d02c6 0x11f2550c6550ca2)) (q (w 0x28840f94aa38672 0xf2c01088949443 0x29260268a48954b 0x2a9e264892d0a45) (w 0x175239dc7710e75 0x148a3b8c56707be 0x156a38cc7190e6e 0x149a39bc1670af6))) (q (q (w 0x4dc0744aa987a6 0x19b43d7871c9557 0x1e6c39a85228f5f 0x1ea43364aad8f32) (w 0x2ac62798a84955f 0x1ea2559c4e51509 0x19b43ccc7990f36 0xc7255ac6630f53)) (q (w 0x249433446f98df2 0x235646a854a924b 0x1e9c55bc7330a49 0x1c723d2c66d0f4a) (w 0x1e64334471d8e7a 0x1a543d847998cda 0x17523d3c66d05be 0x2ae62b288af1156)))) (q (q (q (w 0x1b4255dc4df1509 0x4d403a46d18dde 0x11d40138478957b 0xf2401183c4957f) (w 0x2b0e14986389583 0x296419d801f0799 0x2b1e17982da958b 0x2b02564c0270799)) (q (w 0xd0c23a4acb87e6 0xf542924acd957e 0x2b4623f8474959f 0x2b4e1e28ac10689) (w 0x29ba56ac47f0a45 0x12942994ad7894a 0xa2c012817295b3 0x245c3344adb8512))) (q (q (w 0xe9c1d18532922f 0x235e46b866c95bb 0xc743a087930de1 0x2b7e2b2854a8de3) (w 0x193a570c0a70515 0x2b8e2bf855b030e 0xc72572c1670ab5 0xa41a046f38de6)) (q (w 0x15821a0c5590ab6 0x233c2b04ae7867a 0x158c2ea48cf8ab2 0x1b643cd8aae95d3) (w 0x191a575c2dd0db3 0x841e54aed8aee 0x2bc61bc8ad295df 0x1622579c325022e)))))) (q (q (q (q (q (w 0x1bdc18e4af58316 0x2bde2528acc8def 0x1ca257cc4b30c95 0x1b6416d47298e7a) (w 0x2bee19483b28db3 0x179257ec33908e9 0x24843364aff8aee 0x2c0615f864a9243)) (q (w 0x208204fc09f1315 0x19dc4574821860e 0x262e06d8990915f 0x23a20d0c6790341) (w 0x19dc48048e98cfa 0x22f633b88bc9203 0x4524c8c5031525 0x14441ad41158a0a))) (q (q (w 0x2a4e2878ab286b7 0x2602553c50f154d 0x19ec47a49818cea 0x1a1e343800491eb) (w 0x512002c6890009 0x1aa40a246898d4e 0x1aa635581448d4f 0x512355c6ad0289)) (q (w 0x1bd418e41458d5e 0xd4e37e8352863b 0x146a356c72d0a35 0x1ec4336451b8e62) (w 0x19b63d6866c8d5f 0xd4a350c79b0d41 0x1cf435143538f16 0x1a9637786a48d47)))) (q (q (q (w 0x1bea377c7930e81 0x1e4c34e46f58f26 0x1ace3c986b28d3b 0x1aa2353c7950d4d) (w 0x1e0c37946a98f06 0x1aae3b286aa8de7 0x1a6a18ec7650639 0x1cbc34f469b8e5e)) (q (w 0x1bee39787108d3f 0x1bda343c72f0d0d 0x1b8435a46f78e5e 0x1637080048d6b) (w 0x23ea363c18b0d8d 0xea408a46e18cea 0xea6003897c822b 0x1bda37ec6731525))) (q (q (w 0x532241c48b0906 0x1c8c557448b84e2 0x1cb619383c48e23 0x1c12397c36d15f5) (w 0x162c2f547058e46 0x1cc62e481cd028e 0x41c563473d94aa 0xa0614082528e83)) (q (w 0x17a23b2c36d150d 0x1e2e18c8783874e 0x230a3c9c34f1185 0x1d622b6c56b0ada) (w 0x1b8a3cac009014e 0x235c2ec479b9162 0x1ec634885d88f5b 0xa3a47dc46f0515))))) (q (q (q (q (w 0xddc569497d829e 0x2a4e0248388950f 0x1722563c3cb078a 0x2bee2f285eb039a) (w 0x132a17bc2f70d15 0x132a581c1070e22 0x13a408386691262 0x188c5764b0585e6)) (q (w 0xba4348830e960f 0x2c2e2118afc9613 0xc42586c8d70ba9 0x24941874b0f8f36) (w 0x2c460538430924b 0x18f23d8c7b1061d 0x158c589c3111152 0x2c562f485e503ea))) (q (q (w 0x2c5e2b1814f0abd 0x249258cc5771535 0x17942f585af03ea 0x16c43d649258aee) (w 0x2c6e072800c8f5b 0x6141444b1d81c6 0x2c861bb83c8963f 0x11f2591c42f08f9)) (q (w 0x12bc5834b25867e 0x2ca64aa8666964f 0x1d3a498c9310991 0xca42a584c70e52) (w 0xb2c0a6474f86da 0x1e6c1864b2b858e 0x19a42d785e8965b 0x24c43334b2f83ea)))) (q (q (q (w 0x2aba498c2f3020e 0xa8c31c4b299652 0x1c1a283ca9663 0x1322599c3890092) (w 0x17d633387410bea 0x17e259ac0210019 0x1bdc3a94b378c2a 0x16ec37b87628ea7)) (q (w 0x1240064763837e 0x22bc4d38a989673 0x24c24d3c6170a6e 0x16dc461493189d2) (w 0xba44a04b3b8b72 0x16c42ea4b3d855a 0x2d062088478967f 0x2d0e14986150c95))) (q (q (w 0x17d25a2c2e9113d 0x176a2fac4e9020e 0x193a5a3c3110d22 0x2b43ca4b49857e) (w 0x2d2e193847c8f2b 0x17925a6c02308f9 0x53c2ad4b4f8ac6 0x16c43314b518ac6)) (q (w 0xc9c208847496a7 0x29c21a4b55898e 0x16ea5abc47b08ea 0x15e42ac45bb8ec2) (w 0x32c23c4761866a 0x2d6e2a2855896b3 0x1e925aec3350ab1 0x246c2914b5f87aa)))))))) (q (q (q (q (q (q (q (w 0xdc007800496c3 0x107a007c3b90766 0xde2318469012e 0x25c20f800f0e25) (w 0xe1a007c46308d2 0xf5445c4097873a 0x17e404d841c883f 0xbec0a6409b8bf6)) (q (w 0x1c4e1ea8526883b 0x11ea592c0e51649 0xe3c2ca4b63864e 0x1a2c3aa4397872e) (w 0x2ab655686668eab 0x2d96186891d0a45 0x3f25a9c61716a5 0xd642ad409f813e))) (q (q (w 0x2d3c2a54b678ac2 0x2da619f847a969f 0xc425b5c3370649 0x2a41454b6d8dc6) (w 0x2dc61b18afa96df 0x2dce10882ab0dc1 0x118a5bac5af0bd9 0x18cc3334b778652)) (q (w 0xaac108830a96f3 0x199c30f861d1676 0x16dc2ea4b7b8cd2 0xc8419a8b568b6f) (w 0x2dd62b18b7496fb 0x2bea5bfc2e90619 0x2d022bcc31f0af2 0x10442fe4b818196)))) (q (q (q (w 0x2c0a5c2c23f1707 0x13cc2924b0386da 0x140427f8324970f 0xa4c30a864889ff) (w 0x1bb44aa830d0cce 0xf3c292873f0e6a 0x1adc0d24501924a 0x15dc28041a58d52)) (q (w 0x1ade37f895e8a03 0x19a2492c2bf0635 0xbcc48b4915922a 0xa40b8491789e6) (w 0x9525c4c55b0ab2 0x2e2e148828f04c2 0xc425c6c47f0c95 0xa4c3244b8f8526))) (q (q (w 0x2e4e2c083249723 0x2e56254849f0649 0x2d725cbc57d0ab1 0x3945b44b5d8afa) (w 0x15641ab83409733 0x12ec25983249737 0x12ee133862a8967 0x2bb45cec44f14c1)) (q (w 0xe8440e4b9f8aee 0x1604530481d8896 0x16f42f24ba18642 0x2e96166864e9747) (w 0xa1a5d3c2e9061d 0x17404842878526 0xc841af8a6080bb 0x2eae2e886689753))))) (q (q (q (q (w 0x2eb63d587790bf1 0x18aa5d7c2b90c95 0xb043274bb184de 0xe641cd8ad89767) (w 0x2c2658485da976b 0x2ede2c481490c55 0x142a5dcc3cf0a65 0x105c5bb450b85d2)) (q (w 0x2e8e4e78ba296ef 0x2eba3d7c7af16ed 0x2b8c5c44baf8c4a 0x1406174850095c7) (w 0x11f25ddc35d0af1 0x1bc429d4bbd8196 0x2efe161864a8de3 0xc3259fc3d5167d))) (q (q (w 0x14fc5ae4bc185ea 0x14f4377868896bb 0x1bbe1b5872c8a7b 0xc922fac2f30be9) (w 0xce42ac4bc38b7a 0xf141ab8ad2978b 0x2f26314864a978f 0x234619d88d108f5)) (q (w 0xdd25e5c4470649 0x5ca1bac95f0dfe 0x2b8a5e6c5830aee 0xf2a571c64f0586) (w 0xce449a88d11672 0x2f3e39d85d89673 0xce459c80a708f5 0xcbc5ab4b3995fa)))) (q (q (q (w 0x23440064bd18642 0x2f560718aa297a7 0x1a2a5ebc6170ccd 0x18e25ecc20b0422) (w 0x96c125427584ea 0x158c0fa85d697b7 0x293a5eec6490636 0x158c2af4bdf8736)) (q (w 0x2f8e58b863c97c3 0xf225f2c3590789 0x38c23c4be78706 0x17925f5c42f17d3) (w 0x15dc49a8bed873a 0x11b41e24bef87d2 0x2fce1bc83c497e3 0x2bea4fec3e913f9))) (q (q (w 0xc945fac3ef0b02 0x2fe61f78a5297ef 0x94a578c31f15e1 0x11e43258613014a) (w 0x24d454983ca97f7 0x2f8c13d4a938672 0xc7c1978ac697c7 0x1cc61ce873097fb)) (q (w 0x29525f6cbed15f5 0xdac1e647318e62 0x2b1c1ac8afa97ff 0xfbc18f86530ca2) (w 0x1dd61cd87749803 0x149a601c32708d1 0x15dc5e24c05890e 0x30262b18afa980f)))))) (q (q (q (q (q (w 0xf2419383770a96 0xf0c26e4c0b8796 0x91c4a14c0d88fa 0x30460d1859a981f) (w 0x157a573c16f15cd 0x10d2609c16f067a 0x29c57e4c158886 0x2a8a60bc33908f6)) (q (w 0x233a60cc0ab0146 0x1df260dc55906c6 0xcc45cb477d8e3a 0x30760c28170972f) (w 0x149c31e85d30621 0x22c448d88a70dc6 0x176a2e9c8e70f56 0xf944748c1f8e76))) (q (q (w 0x308e19983ca9843 0x2502612c41708c9 0x10bc23a49418c2e 0xba44a04c27865e) (w 0xb72614c2ad1283 0x134c1e246938d26 0x2e82616c3311857 0x8fc1444c2f8bde)) (q (w 0x30ce08384c89863 0x30d620b88e70e52 0x9ea61bc44f0649 0xe9c2f24c398da2) (w 0x1d342a54c3b864a 0xf9c52d474d84f2 0x30fe3298a60987b 0x148a620c2cb0c9d)))) (q (q (q (w 0x11343154915922a 0x23a2622c6491887 0x19225e7c3e5179e 0xbcc3344c4784de) (w 0x94053800c9893 0x313619d847a9897 0x11ea285c4e50a15 0x1ccc4744c4f894e)) (q (w 0xab441a4c519162 0x315624c86fc98a7 0x247e272891f174d 0xcec23d844311a5) (w 0x15c459d4c5794b2 0x1a44347456f8ade 0x316603883c88d23 0x2d9624c82ad16c9))) (q (q (w 0x1a225e0c2a71781 0xc9262dc1f703fa 0x14cc62ec5050a06 0xb8c152830c98bf) (w 0x7dc0fe814498c3 0x31961bc88a498c7 0x307601081e51839 0x319e1918653158d)) (q (w 0x7ba634c22903dd 0x17840f74c6b8b56 0x31b610e81ee8bc3 0xf32637c6530a89) (w 0x110c2184c7180e2 0x28840ba81f298e7 0x292e2258a4a98eb 0x31de0f889ed03e5))))) (q (q (q (q (w 0x31e647f8c1d0ab5 0x296a63dc1b303d5 0x7c263ec4af1746 0x16842f44c7f8452) (w 0x2c42641c1eb1903 0xe641c44b118886 0x8142b28b12990b 0x18f445d854e9627)) (q (w 0x321e0c581749177 0x322603680690019 0x1e22645c1071355 0xcc419247898526) (w 0x323e0a781f2991b 0x200a4f6c9ed03e1 0x13645624c9183e6 0xce41e68045001a))) (q (q (w 0x23b450a86b11832 0x324e14888049833 0x204264ac0750791 0x2e5440c88cf134e) (w 0xdac1de847508fe 0xc942108815142a 0x151440b88130d62 0x325e47686550ca6)) (q (w 0x274c60c8ab91021 0x20745ca84dd1032 0x23b4358866b08fe 0xafc4034ab9879e) (w 0x13cc4e289bb100a 0x28c00681110fd6 0x1854227829309ba 0x159440c8a6f0c9e)))) (q (q (q (w 0x20444c388d50ac6 0x11d423c8afd064e 0x16c464b8ac51572 0x19543298813102e) (w 0xfdc19288150842 0x19ac1e783eb07e2 0x203c4768a150d62 0x26ee051800c87e3)) (q (w 0x113c0348ab989ba 0x24d44768a6f0792 0x1ac423c8abf142a 0x22f428f88d4992f) (w 0x1594335853713a6 0x194c40b451f9032 0x326e2d8851f1933 0x326c64ec6551025))) (q (q (w 0x24d4408880f11da 0x205435883f1142a 0x1ac423a8c97064e 0x326a64bc32507e2) (w 0x2e5432a88130e5a 0x24d4408880f192e 0x205435883f1142a 0xbcc3f5472d91da)) (q (w 0x343b7810f192f 0x29244c385b1033e 0x194c40980ff1582 0x2044476865509ba) (w 0x326e3588a15126a 0x67c51e89bd0b2d 0x204c4c382f30b62 0x23b433586550ca6))))))) (q (q (q (q (q (q (w 0x29ee1798a7a993f 0xbcc4d58a051479 0x13fc64f87ea9943 0x22944018c9b09be) (w 0x24d440888ed0e5a 0x1ac450a83f1102a 0xfc450a86b114a6 0x285403483c88e5b)) (q (w 0x1b41e34a5387e2 0x297c2cb4c9b8676 0x1d244a68a2503b6 0x158c0cf854b0ea2) (w 0x195454d8813130e 0x24d4408865309ba 0xf141e48061064e 0x297e47686b1142a))) (q (q (w 0x1b6c2d788c5169d 0x204c4c389ab14f6 0x1fac47686550ca6 0x200c52f80ff021e) (w 0xf141e4832700de 0x2044476842d0e5a 0x1ac41f88a15126a 0x1cb4529800c8e5b)) (q (w 0xfc450a86b11936 0xcec03683ca8e5b 0x65c0cf8c9094a7 0x2894071859b190e) (w 0x302c24f874908f2 0x194c4c3873115f6 0xce41978811064a 0x204c1bb836b0796)))) (q (q (q (w 0x294c006842d142e 0x2854396838107e2 0x15825a7c6b111da 0x151439889cd029e) (w 0xddc1928c67102e 0x18450b881316e2 0x2064151806f1006 0x11dc3e98475172a)) (q (w 0x11f4071880506ee 0x342168b4f0786 0xe0435883f114a6 0x11de50a88ed0e5a) (w 0x31d24e6cb1d0d61 0x53c0ac880313da 0x1d2c4e68551100a 0x2a6424f875b08f2))) (q (q (w 0x194c40b89870a3e 0x20440068325085a 0xce419d832f0786 0xdac40786b1064e) (w 0x2854476838106ee 0x204c23b88150b62 0x326224fc72d142e 0x11fc5ca8819134e)) (q (w 0x15324f6c42d08ea 0x294c0064b4f8e96 0xdac1f886b113da 0x2854476838106ee) (w 0x20543968a171026 0x306a4f6c49f08ee 0x3460b8b9518de 0x23b450a86b114a6))))) (q (q (q (q (w 0x294c4f6881094a7 0xddc1c08477093e 0x28541f8872d142e 0x2dc439843f191da) (w 0x1ac45628ab888ef 0x276224fc8ed142a 0x194c40b898713a6 0x23b44e688050546)) (q (w 0x2e5440c847d0196 0x1ac423a84ab0fa6 0x207402284dc8e5b 0x27661c083c5079a) (w 0x11d44768a150e5a 0x207424f472d8d62 0x1cb41bb83c513b2 0x2854358847508fa))) (q (q (w 0x255451e472d91da 0xfa429488150e6a 0x25a451e49ed879e 0x16bc1d6496987ca) (w 0x2554090866900a6 0x19ac39f87350d4a 0xeb40e5805a80a7 0x5f43544a538bd2)) (q (w 0x15442a586f3016e 0x1a944498701023e 0x6743d1879706e6 0x26fc3b786690346) (w 0x14a41f08a530b5e 0xebc1c589ed00a6 0xbcc2798969102a 0x14e33587b70fd6)))) (q (q (q (w 0x1e5c148889313b5 0x274c4e286df100a 0x1fac2798053172a 0x2a40878817130e) (w 0x130426e865301fe 0x204c1f8880f11da 0x285419d800d064e 0x1ac4396847108fe)) (q (w 0x1d443768ba680a7 0x7d4113854b100e 0x20542f285e90ac6 0x194c4c382f312d2) (w 0xc943f58075074e 0x294422584ff0792 0x11fc238805309be 0x1edc40788ed0cd6))) (q (q (w 0xcbc193881307e2 0x2854358872d0676 0x158c149874c80a7 0x18544e986470c96) (w 0x205c4c38247138a 0x137c27f86530fd6 0x32c4e6849f100a 0xc9c476805308f2)) (q (w 0x1ac450a872d065e 0xafc16680e680a7 0x192c149830d100e 0x255436f861513a6) (w 0x19ac3a887490dda 0x2e7432340b785e6 0xf3c4f087d282fb 0x1e8454d80e11236)))))) (q (q (q (q (q (w 0x271436f8815100a 0x5f440c89d30aca 0x11c405b854b0ac6 0x137c19d83270cd6) (w 0x285419784ff0fd6 0x205c40788ed0d62 0x297c401449f930e 0xf244b48071102a)) (q (w 0x127c23c8a5108fe 0x204c335865305e6 0x1fac26f80530016 0x2854396832f09fe) (w 0x1edc40788ed0d62 0x127e47684d507e2 0x2c426ac615152d 0x1a8c3cb811f0dbe))) (q (q (w 0x205436e86d71216 0x7cc4018c9f1356 0x11c405b8551029e 0x1ac419d83270a8e) (w 0xbcc3298817142a 0x2de40784f311da 0x2e544aa89d30dbd 0x11fc29489ed0e6a)) (q (w 0xbcc27980b708f2 0x205c4c387eb079e 0x444524804b008a 0x127c26e865301fe) (w 0x1ac433580530016 0x204c40788ed142a 0x135436f40538e5a 0x1d2423c8955013a)))) (q (q (q (w 0x20543988c0b172a 0x13cc17989bf0b62 0xf0c1de836b0a8e 0x2761978377064a) (w 0x201405bc2470bf5 0x11544ea89cd0c2a 0x302c5ca874908f2 0xe042a386b10e62)) (q (w 0x23b450a8377064a 0x127e0f8880288ab 0x1a3c18c814f040e 0x1d2c3b3864f0aa2) (w 0x1d6c3ab8563172a 0x16c454c88d50a3e 0x50c22a881507ca 0x261c04e87eb017e))) (q (q (w 0x262c32984d3102e 0xef41e18325001a 0x14c1b583770702 0x1cb4193833b065e) (w 0x23b450a86b10cd6 0x204c1f887b7101e 0x29845db8a6e80a7 0x11564e085d4813b)) (q (w 0x20644e985650bf2 0x91c64944d58cd6 0x15342ff814f047e 0x17543b38893135e) (w 0x1864461451f8cd6 0x165c2fc819d0c36 0x32294c757135e 0x200c351c07100e6))))) (q (q (q (q (w 0x1d9c34782070dbf 0x147c2b485670a52 0x274236846f11a6 0x285433583250716) (w 0x1354210842d0a8e 0x1edc1f288130b62 0x261c40a880f07e2 0x1ac4476842b102e)) (q (w 0xf1228fc0530822 0x147c19784a91752 0x20541f285b109aa 0xfc43db880f142a) (w 0x261c40b84111026 0x23b426b86b10856 0xfbc1e244d580a6 0x23c44a9854a8a3f))) (q (q (w 0x1d7c3ad894d0e96 0x14a42d785968a53 0xf440183ad033e 0xc9c030800d00e2) (w 0xfa41e283c91582 0x135c26a8bf9064a 0x10b44098a1509a2 0x14c21589870842)) (q (w 0x17e2029c6b111da 0x185432644d58eee 0x23b432a80528a53 0x1bce2d785d880a7) (w 0xa4c2fc89c304f5 0x1cb6323864f0c2a 0x2e5419287611835 0xce450b83770a8a)))) (q (q (q (w 0x10ac50a80531022 0x1d3647686b10842 0x1dde23a8c4b08f5 0x20143c882a31871) (w 0x1f4c06589cd0c6e 0x12ac551881913a6 0x1ddc23f874d172a 0x15642b08563029e)) (q (w 0xce433588170a8a 0x285c35880531022 0x2854476838106ee 0x1372255c8ed0ca6) (w 0x8440e800d085a 0xf3449a88ed0eee 0x306450a86b10672 0x1d3602988110956))) (q (q (w 0x15843d0c6550a89 0x285419c874d1217 0x23b402988110ca6 0x194c485474d8d62) (w 0x2044358833911da 0x2052485ca1500a6 0xc943b388f91422 0x77c2b1835f115a)) (q (w 0x204c2a2819f0ab2 0x24d41f887b70caa 0x23b4407865300c2 0xf343a680711006) (w 0x204435883390956 0x242c0a78a1500a6 0x10844ec8afc87e3 0x204419c874d07e2))))))))) (q (q (q (q (q (q (q (q (w 0x23b450a86b100a6 0xfc6123827880a7 0x12ae0a3821d1325 0x17e2358c5e303dd) (w 0x165a3a6c8af13ae 0x1d742eb854d03ae 0x23b6335899f118a 0x2382361c6c303b9)) (q (w 0x277a470c68f033e 0x23b43cf490b833e 0x19ac14e894292d3 0x305423d494385ce) (w 0x324c5c33b14b2 0x51c0d949bf814a 0x12c63b8c7502ea 0x32141e549c198ea))) (q (q (w 0x27162da86649387 0x11f423c83570685 0x27424ebc42d139b 0x1a445d349db8372) (w 0xe1c26e4691842a 0x27860b5828e93bf 0x31d202ec14b00b9 0xf2c1e48339009e)) (q (w 0x15840c5817093db 0x27c416e4a118ab2 0x2964221847a93e3 0xfdc3e24a158676) (w 0x285e102820310ea 0x1662528c5350b35 0xce42b049ef93de 0x297e19c8a1094a7)))) (q (q (q (w 0x5640cf853713c5 0x61c12a828a93c7 0x2a5e5c581730292 0x2ae60ad815313a1) (w 0x272562c5370bf1 0x150c2d64b71865e 0xe842074b9d8ca2 0x302e4ea85fc976f)) (q (w 0x9da60cc94d03b1 0x11b44694c39848e 0x1ae40ec4c678886 0xd8c1ac847a8d73) (w 0x9a418a82ce98df 0x17f253fc64b14fe 0x248c3bc82791686 0x321632e82d89687))) (q (q (w 0x324654b80211715 0x15825b1c47f16c5 0x18e2649c0210046 0x80c5d34c9b8c2e) (w 0xb640a78c30993f 0x30c64a6869503b2 0x28b2651c15910e1 0xd641e543338666)) (q (w 0x156a516c3ef15f6 0xf3c25b4ca58aee 0x90417682d8994f 0x32ae2d283889953) (w 0x250a5e1c9991785 0xe6c1c44943848e 0x32be1ac8344995b 0xd12658c5b10cc9))))) (q (q (q (q (w 0x22a45094cb386ae 0x19ac156848d0622 0x32de298864e996b 0x2ce08180b3023d) (w 0x1792081c5370bf5 0x1943db4cb98b02 0x129449f4cbb9012 0xca41dc4cbd80a6)) (q (w 0x33061ec85da997f 0x1c4a651cca31059 0x2a443f547138cfa 0x25be4b787069987) (w 0xba4662ca2f0d5d 0x33260e181b2998f 0x7bc0f580451669 0x332e2228434966b))) (q (q (w 0x333620b86171261 0x24c229fc53f0ac1 0x61c0f54ccf882e 0x11ec2184cd1831a) (w 0x7cc0d48c7699a7 0xf5c1f2885299ab 0x33660b481f299af 0x2c1266dc5bf1325)) (q (w 0x12643e84cdd86da 0x12643ee4cdf9002 0x31bc2c54ce190de 0x33964e785ea99c7) (w 0x14ea673c3c108f9 0xeca674c68b0e8a 0x61c0f843b386da 0x5a41484ceb831a)))) (q (q (q (w 0x33be212832499db 0x33c627284f30fe9 0x1f32679c61710a9 0x1c646124cf58c2e) (w 0xc7c190850c8e33 0x268667889a099ef 0x39a678c5b11025 0xc9267cc479157e)) (q (w 0x7c21fdc3fb0802 0x53267dc01f004a 0x2bd267ec223043a 0x19243258cff86c6) (w 0xc8457a864e9a03 0x2bd6680862b089a 0x5fc12e83930f25 0x199433185d50376))) (q (q (w 0x10320ddc6710bae 0x101a205c40b063e 0x784144440d8646 0x7c402381b28f27) (w 0x6340c3814719a2 0x340e2b285d699a3 0x8d40a64d05840a 0x11f449f4d07845e)) (q (w 0xc844e785789a13 0x1bd637a86889a17 0x17aa686c9cf0a65 0xdb44064d0f8632) (w 0x344e1b684ca9a23 0x45a68ac4030649 0x255438b4d17888e 0x135626a854a9a33)))))) (q (q (q (q (q (w 0x10d45ab80090685 0x19c42d88b0c9a37 0x1474029850a961b 0x64c1b1858c8a17) (w 0x67c2cb4d1d8c8a 0x3486272880c9a3f 0x321a691c57f0ab5 0x349600480a70516)) (q (w 0x349e1fa806f0791 0xc06180814b0605 0x2b1a181cc9d1019 0x34a656983450736) (w 0x34ae33986751079 0x19b2696c2bf0511 0x1dda463c537118e 0xd7c2c64d2f8052))) (q (q (w 0x34ce0e889929a63 0x34d6243848d0fbd 0x34d43f4848910f1 0x216424c87da9a6f) (w 0x34ee24c87d29a73 0x99c30480ad04a9 0xd7c35885888c13 0xc8419184088d63)) (q (w 0x34dc69c88629a7b 0x350613382889a7f 0x326a1c6090515 0x24643324d4581c6) (w 0x13ec1be84dc9a8f 0x11d41ac8acc9a93 0x21cc24487e29a97 0x17a40e8814c9a9b)))) (q (q (q (w 0x354602381ea9a9f 0xa3c14480a504a9 0x1fac1f28b869aa7 0x2e1e09981290f6e) (w 0x27b220ec2fd0839 0x35440f849ed80e2 0x3556116814c9aa3 0x101465d4d578466)) (q (w 0xb1c0a64d5987e6 0x357632888169ab7 0x26cc324844d1785 0x1df42ff4bc38c9e) (w 0x7c23bec417184a 0xf2a612c18f0316 0x28b2358ccaf0d62 0xe244484a2d863e))) (q (q (w 0x160c4d94d5f863e 0x11d41ac864e9ac3 0xd6e194835a9ac7 0x359611f861504e1) (w 0x47c16d86670162 0xbcc350892f12aa 0x1a862378b108163 0x34e2588c44f1761)) (q (w 0x19d45d34d359a6a 0x1a3e338868e974f 0x2f5a1f7c3ef1971 0x19c451e4bd78cde) (w 0x32e60d48c6c947b 0x1cba676c0e519d9 0x145c5bb472f8a2e 0x2f063378bc096ef))))) (q (q (q (q (w 0x3412567c67d159d 0x1a041864d058cee 0x358e2548d629a73 0x1eba59fc67d167d) (w 0x1c4f647af8a2e 0x32863388ca093db 0x336a348c67f0d21 0x51c6b04cdb828e)) (q (w 0x233633b88cc9ac3 0x2a1a541c66f1505 0x19d44dc4a87863e 0x359e3388b089373) (w 0x2d9248fc50f123d 0x19f45e74b658cf2 0x2e1e33e8b86979f 0x2c523a7c5190e9d))) (q (q (w 0x144c3894b158cf6 0x1e4003807a8e27 0x1ee33e877080f3 0x2b3a3b8c4a917a1) (w 0x19dc5a94acf8a26 0x327e33a8c9e96a7 0x245a3b2c5170ec9 0x1a0448f49178ce6)) (q (w 0x2d1633a8b44923f 0x2c4a663c675198d 0x19c44704b138cfe 0x1ac651086b091c3) (w 0x171a280c6810a01 0x1941dc45c7838e 0x35a6288832907ae 0x2e2a5a6c01f1699)))) (q (q (q (w 0x240894d6b82d2 0xbe44dc4113800e 0x332666481e89adb 0x15320dfc1bf1185) (w 0xb4418d4d6f8a6e 0xa42ab8c869ae3 0x2d862798b609ae7 0x35d63da83d70fe1)) (q (w 0x35446bbc1c70365 0x194c4064d7983d6 0x35f615a831a9af7 0x2c026bfccaf0789) (w 0x33dc6864d8194b6 0xa2a6c2c9611b07 0xc7c2e44d8781d2 0x362e194854e9b13))) (q (q (w 0x5ca6c6c14f03e1 0x363e6a982550012 0xd0c23d4d9184c6 0x3656293880e9b27) (w 0x264a6cbc60d1925 0xa3a6ccc16b02c2 0x36242c54d9b803e 0x1cd44aa8a3c9b13)) (q (w 0x367e0b58d009b3b 0xa3a6d0cd5f0689 0x12c59a4da39b3e 0x369e2d385449b4b) (w 0x16362ad8b670b19 0x36a640781390f6d 0xac26d5c3d507b2 0x21ba369c6a70da6))))))) (q (q (q (q (q (q (w 0x10242994dad8ca6 0x36be1908323088a 0x20326bdcd7b102d 0x1bc1e54db18caa) (w 0x15ce3aa85729b67 0x21323aac5770c91 0x326dac7c507b2 0x1cc4f34db780e2)) (q (w 0x36ee12682889b73 0x36f632482670515 0x21ba6dfc2f317ad 0x15944464dc18caa) (w 0x15944434dc390fe 0xe0c3424dc590f6 0x267c3794dc7800e 0x372630b88608de7))) (q (q (w 0x184a313c6270c25 0xb844b24dcb8c2a 0x373e1b380309b9b 0x37461fb83f30279) (w 0xf146e9c4d31471 0x28ae1198a2a9bab 0x1faa6ebc0e10515 0x376e3db8dd9825a)) (q (w 0x354a6eec3d709e6 0xf8c59d4ddf8316 0x14cc23c8d289bc3 0x37960b5858c9bc7) (w 0x22226f3c4470c55 0x13a44374de98c2e 0x185c41a4deb9002 0x37be4e988169bdb)))) (q (q (q (w 0x2726f8c53715bd 0xd7c5f24df3889e 0x14c45e34be58b12 0x37de2b286389beb) (w 0x2afa6fcc0290795 0x36745674dfb8856 0x27964f2868e9bfb 0x2d226ffc12d0f6d)) (q (w 0x9c1474e0188fe 0x1cee39d868e9c07 0x32702c47101d1 0x13a43f54e07808a) (w 0x293a705c80d1c13 0xd5e23c847d06ae 0x366a527cced1a89 0xd743274ced8042))) (q (q (w 0x12e40744d9b86be 0x170c2f44e0d894a 0x381e00f8e069c1f 0x17ea708c0e10fa5) (w 0x2e1c4074e1393aa 0x385e10387b69c2b 0x26ca3a7c4170e9d 0x38c1454d899b12)) (q (w 0x386e0b582889c33 0x3876023804f0791 0x387e33787a917ad 0x38864c385650a99) (w 0x160c711cc451691 0x389e19488089c4b 0x204a007c329001d 0x38ae40b8e298ca2))))) (q (q (q (q (w 0x1924621cc430c9d 0x38be165857f1c5b 0x185c2b289690cc9 0x19224b4c5b10ce2) (w 0x351c2fd4e318596 0x19247188d5a9a8f 0xae4160814c9ab7 0x13ec61683249c63)) (q (w 0x133c1e24c2d89f2 0x17bc32b44cf88ea 0xc2e49e830a9c67 0x213e4278159104d) (w 0x1d3a44bc89703b9 0x27bc477474f8a6e 0x15dc5c449ef833e 0x347c51382769c6b))) (q (q (w 0x289e123853702b2 0x15d41c8843d0ea5 0x17fc2fd834d0302 0x7642a685510b36) (w 0x24ec29b819f144e 0x2754367875d118a 0x56412382770d96 0xe460cb81ea869b)) (q (w 0x564535443d829e 0x1b2e33c87a48aeb 0x34ba3a9c6791171 0x6cc0f74a27800e) (w 0x1faa535c0070042 0x145c4044d2f820e 0x38e649b81d89c6f 0x19b260ccc190d5d)))) (q (q (q (w 0xd44ed4e3b8ce2 0x341201ac1dd03b2 0x18b23b6c2050eda 0x81418749db889a) (w 0x916122827c9c7b 0x38fe0bd825f0289 0x2e32720c57f1881 0x2140174b8d8c2a)) (q (w 0x1ee4421408586c2 0x56443d4a3b9476 0x390e0ee88ef1062 0x347a722c6e11081) (w 0xa7c5874e478b62 0x39260528478961f 0x392e33883d90f59 0x18e2349c6930995))) (q (q (w 0x13ac37b48cb9196 0x393e1568d389c9b 0x6fa17ac2f505ed 0x16da0dfc5d707b6) (w 0x7140d942f787b6 0x16de5ec8780838b 0x1e923c0c4ef0ad9 0x8840a64bab9756)) (q (w 0x13ac37c4e518436 0x16dc3104e5389de 0x125455445b784be 0x2aa62778e4c8c43) (w 0x354a726c0dd051d 0x187c6744e558bde 0xf7c3784ce98c2e 0x5600a815e8de3)))))) (q (q (q (q (q (w 0x57e2ad8c250b19 0xa6615082990d15 0x1992150c06d1351 0x1d742cb49b7936e) (w 0x396627285249caf 0x31da72dc07103dd 0x5a40f84e5d80e6 0x1e5c5bc8a849cbf)) (q (w 0x18843458e531162 0x22c43998bc1061a 0x312a5bcc8b10dc6 0xe041e44e618702) (w 0x2b2a732c0691cc7 0x12e43254e6786fe 0x348e0b18d229cd3 0x26ca2ddc6a90b75))) (q (q (w 0x38ea735c90f038e 0x1992736c5b11cae 0x15b42a649bd937a 0x24fc1bf89769cdf) (w 0x39ce27c8bf69ce3 0x330273ac4df1471 0xf5c3d24e77842a 0x132a73cc7f309e6)) (q (w 0x273a2c9c6690b26 0xf9c5434e7b964e 0x39fe0a781ea9cfb 0x192a740c3f30321) (w 0x3962741c625058e 0x1e9272cc67107ca 0x14c42c83e509e6 0x34fc5424e858ce2)))) (q (q (q (w 0x3a2632989769d0f 0x3a2e131826112c9 0xd861b383610bd5 0x14ca746c021190d) (w 0x139c6194e8f822e 0x1ace35986889d23 0x33925c1c6151705 0xbbc3444e938b02)) (q (w 0x22445db83c89d2b 0x3a5e27387a4976f 0xc9274cc2051689 0x3a6e2f48999074e) (w 0x331274ec5b10bad 0x6640ec4cc5833e 0x3a6e2258e9a9d3f 0x17aa750c47f0a65))) (q (q (w 0x2aa46314ea387e6 0x17ac2e18b929d4b 0xff468a4ea78bd2 0x67c16c4d159d4e) (w 0xb6404c8bda9d53 0x33ec4df4bdb85ba 0x5ac4f082891aa2 0x3ab629b8e6c9d57)) (q (w 0x3abe680826715e9 0x31ea758c5370bfd 0x3640064c7b9aa2 0x64e0c98ae49d67) (w 0x166a572c205113d 0x3ad629b8aaf144a 0x3ade13182690511 0x288a536ca6d0cc9))))) (q (q (q (q (w 0x5846a94a2386da 0x67c4f888ee9d73 0x2f0e5e185e693e3 0xafc2bb822715b5) (w 0x3af630b87fe9d77 0x149424383d710ad 0xe543344ebf8a46 0x3b0614a8c630dee)) (q (w 0x3b0e19488c7110d 0x280a762c0410249 0x7244874a038652 0x1cc0f94ec783a2) (w 0x148c24387ce9d93 0x35d46024ebf9d7e 0x301675f84f31002 0x1f2a1b3c367005d))) (q (q (w 0x1efe66b87bf07aa 0x148c1f284871115 0xf5c4254cd78a4a 0x3afe291852709ca) (w 0x7ba594c4e51651 0x314c3ea421b8436 0x29043eb4c5393e6 0x3443e949f393e6)) (q (w 0x8840b081f081a3 0x290646b85da8443 0x27724a5c1591295 0x1eea4eec20300ca) (w 0x25a765c7cf053e 0x220204bc04f0b46 0x2b3a761c88d1d86 0x1f0a60fc3d5183e)))) (q (q (q (w 0x13b437c4ecd89ca 0xf5c36544ed89e2 0x56444b854e89e3 0x212c08387f0912f) (w 0x3b460b38d529d9f 0x2baa01bc349006d 0xa7c5964ed3833e 0x193a596c819100a)) (q (w 0xe543b14ed58aee 0x132a1cac6630cce 0x2abc3d28723071a 0x1e6c472438d89c6) (w 0x1c00481188ec7 0x27ee4fd88868233 0x375a76bc3730b31 0x2b9276cc2b7049e))) (q (q (w 0x91c36c4ae58cfe 0x1fc41b687fa9db7 0x3b7e0ac8d8a9dbb 0x214a51aca350c9d) (w 0x215a770c8510b62 0x26ca771c827053e 0x1a1a772c5e703a2 0x1922085c1090216)) (q (w 0x104c4a44ee78c4a 0x3ba60e885e69293 0x215a775c1c10299 0x32fc4084ec39d86) (w 0x5646b74eed9012 0x20644e986389ddf 0x39e673c87c09de3 0x2052776ceed1015)))))))) (q (q (q (q (q (q (q (w 0x67c4414e179c2e 0x38404f8dd69de7 0x1cfc0cf8a2e813f 0x5240a5823a945f) (w 0x3bde47088149deb 0x148277ccd2f15d5 0x20643db848707ca 0x4f2290c8151a42)) (q (w 0x215a77dc31b046e 0x1efa3ecc7d90932 0x12643d94efd825a 0x14943ec83d70f9e) (w 0x4b43e747d98a46 0x3c0627988009dff 0x17a2781c4f30ff9 0x3adc6a94f059ba2))) (q (q (w 0x218c6e486669e0f 0x20241eb8dda9e13 0x376e45b84f30a4e 0x3b5a6ffc3e51bfd) (w 0x23c461880630cc2 0x75432a8813033e 0x18e4a683af0982 0x15b42f282f11411)) (q (w 0x18a330c6370ac6 0x1bfc3578aaf144a 0x1edc0fa83e112be 0x1fac20e812d0636) (w 0x13cc6ed84ef09d6 0x2a0c40b46ff9172 0xafc40c8a098ca6 0x1bfe54286ff0526)))) (q (q (q (w 0x27f425e83311549 0x2d2413386290512 0x1d542bb812d1c46 0x388c1378efb057e) (w 0x376e15f87550aee 0x3276bc44d08f1 0xce457e80e313b2 0x4f2785cb251546)) (q (w 0x524182831b0462 0x73c18d4231828e 0x183c47d8b00839f 0x155430948fb8c06) (w 0x18fc2ac4f0d8c92 0x155c5a44f0f88ea 0x3c343008f0f08e2 0x3c3647d828b1a5a))) (q (q (w 0x3c3e14284710ac1 0x3c3c147855708f9 0x18343028b010c92 0xc6a47dc8fb1e1a) (w 0x1582774c22d1dd2 0x3582786c28308e6 0x4b41184f0f8466 0x24d41ce85e88463)) (q (w 0x306c23d4f119526 0x3c561d085069e27 0x340202cc0590121 0xbec6be4f178c0a) (w 0x52c11d813d1e33 0x2fbc5ca8b488477 0x11bc4ec4f1b8aee 0x2694315800d1602))))) (q (q (q (q (w 0x276601288950476 0x137278ec36b09b9 0x36f47114f1f8222 0x2a0c4444f21857e) (w 0x215654188549e47 0x3af2789c3391e25 0x1fe2792c8b509e6 0x3c02793cebd115e)) (q (w 0x24d2792c5231e4a 0x34c457e8b7d1cc2 0xce45e28c1b119e 0x3ab44454b7d8b1a) (w 0x2234440888713f6 0x3ab637e886e9cc3 0x2e2c6488df9152d 0x2e2c0148a969923))) (q (q (w 0x3ca623d8df98f2a 0x3c02768c1491da1 0x215442b4eff9dfe 0x3cae791888a90ab) (w 0x22fc3e58cf5115d 0xaec7684f2d8f9e 0xaec0a48e249e5f 0x13cc6ce85229c4b)) (q (w 0x2d5a6cec8850ffe 0x3cc619c8afd088e 0x271a799c33908f5 0x3cd62b189c79162) (w 0xc6a79bc565138d 0x3ce61448adb030a 0x95279dc33911a5 0x1bf44064f3d84ce)))) (q (q (q (w 0x1fac5b086dc9e7f 0x2494170841d1d52 0x2b6c11f824f1aae 0x194440982bf03aa) (w 0x22e46ee8a8496c3 0x376470b4ddd9012 0x20542d8868f122e 0x3d062b18e229bb3)) (q (w 0x15dc56d86091599 0x20527a1c5830b02 0x2d243258f4316be 0x202c24c8819057e) (w 0x7546ee847f0912 0x385c5204f459012 0x3d1427987eb025a 0x3d0c40a83d50ac6))) (q (q (w 0x206415f8b490c96 0x11fc244880b0932 0x377640481d51bba 0x113425e8c011bb5) (w 0x15dc3aa8f1b1692 0x3c3c5b04ddb857e 0xf8435b4b618ca2 0x4b40fa87b700c6)) (q (w 0x203427784eb144a 0x1abc5578efb124a 0x364437e88b9150a 0x376c5b08e2515b6) (w 0x3774076851d03aa 0x37fc3f54063857e 0x1a544cf8c8b1bb2 0x3484291873f0e72)))))) (q (q (q (q (q (w 0x19443298813101a 0x3d0461043e1902a 0x75470b87b70476 0x205415f80ed0a3a) (w 0x28f42fa83028477 0x1cd434a872112aa 0xbcc291873f0e66 0x8ec09687eb09e6)) (q (w 0xafc1f088171da2 0x1eda11dc063102a 0xc0e40a8e17179e 0x13cc1798a2f0a45) (w 0x4b456d87eb047e 0x7542d883030462 0x205415f80ed0a3a 0x3cfa031c23b00c6))) (q (q (w 0x18c409823b8caa 0x18245f4899480c7 0x2d246ed858315b6 0x2762181c2bf0c96) (w 0x34b4192893507d6 0x265423d842109ae 0x23ec19c8f3115fa 0x2d2460b8e410afa)) (q (w 0xf8618182bf0c96 0x385c3db83e51481 0xc0c40a8b490ac6 0x18c23f84891016) (w 0x75428e80ed1bba 0x16243048d6287d7 0xf841f5823115b6 0x2d24325880b0606)))) (q (q (q (w 0xafc031847f0912 0x3774076851d03aa 0x8c62bd89b280c7 0x3cfa181c1470466) (w 0x18c40c84990ca6 0xfae24c823a87c3 0x195a2bdcaa514a5 0xf8479783eb0dfe)) (q (w 0xf8603188190932 0x19821f5cd211509 0x282440b82a913a6 0x13ac3c287970ca6) (w 0x22c41e7880d09de 0x20443a986fd150a 0x18c40c849907c2 0x198c1788ce887c3))) (q (q (w 0x25547238901147a 0x1ce439a8757133e 0x19862d885230e66 0x39b235bc42b1e15) (w 0x13bc27587530de2 0x1944409819f0cc2 0x151c40a88190bde 0x199417881448cc3)) (q (w 0x13ac3cb8aa91676 0x22c415782a907be 0x274c5418753150a 0x512378c8190932) (w 0xabc6818aa903f6 0x187c32d83df0ece 0x1d4c54288b1138e 0x19844088565119a))))) (q (q (q (q (w 0x206424c86f1102e 0x18e03183e1102a 0xf86013847114f9 0x2d22330c0d91501) (w 0x183c23c46f18aee 0x387a37fc0e11bae 0x9bc492473589ca 0xc1449247399dea)) (q (w 0x354a39fc147031e 0x159450748fb95ea 0x2826014817293b3 0x1aac18e85b900f5) (w 0x187430f82b10daa 0xbdc3c288af138e 0xac645887670aca 0x2b6a18ec5651481))) (q (q (w 0x16c468145b99b1e 0x40a355c7c90f96 0x1b5644488831bd2 0x21ec3e5c6171961) (w 0x1f4a507c87d10fe 0x18e0318a2f8252 0xbcc3298ef91019 0x204c0cf80630fd6)) (q (w 0x2b545804a418ca2 0x387c33388190c2a 0x18c3f584f305e6 0x205c45887330f2e) (w 0xbcc76940639482 0x29f67818a849483 0x156a540c5b11569 0x21220b3c167031e)))) (q (q (q (w 0x22c43998c051cf2 0x3cb41f28f029093 0x22c43c28a851172 0x217c74287f2954b) (w 0x147455284870f82 0x26847434aa58c5e 0x27de0a389f695ab 0x1f6256ac65515a9)) (q (w 0xe0400647d9916e 0x22e42798d74916f 0xf943fe4b61950a 0x353442e47b58f6a) (w 0x22e455887b497d3 0x1f4424487f2980b 0x388c39c86489843 0x353630b88cc99d3))) (q (q (w 0x1fd43fd8a230fe1 0xf3c25b863c9447 0x2a1445c87851e02 0x17d443744b79162) (w 0x373a6bac801111a 0x640424d8f832a 0x28ee0ea8a3a810b 0xeca65fc519197d)) (q (w 0x19fc73b43b38a2e 0x37662878e909b9f 0x38ba6dec2b91b79 0x19fc4724ddb8292) (w 0xbde33882f691cb 0x3aea289c5130c41 0x19dc68146218b06 0x37762878e589a07))))))) (q (q (q (q (q (q (w 0x36ba4ecc67713b1 0xc847494daf8886 0x1db633f876c9bff 0x2ca2711c13900a5) (w 0x144466b4b298ce6 0x1c6628787188a23 0x2dea4b4c53712d1 0x28c7034b7b8cfe)) (q (w 0x144e33c851299af 0x2ea228bc5171a25 0x2b46924ba986ba 0x307e33e8c1e9a27) (w 0x2c3a28ac5150ef9 0x19c43d6467b8cf6 0x1eb61178d148efb 0x3a287c50f1651))) (q (q (w 0x19d4760400f8a32 0x1036190840c8a33 0x1b5644586d510f9 0x1f22587c3e51e59) (w 0x176c2eb83e50b62 0x217c6f48a649653 0x53268ac7e51116 0x266c1e64d25838e)) (q (w 0xaec6ef499b8796 0x21ca703cce30292 0x15bc3324e258b62 0x229c4aa84f50c6e) (w 0x1eac5578e1f0552 0x15be30b82f31506 0x187c30e82af1bc1 0x18dc31e85d70bb6)))) (q (q (q (w 0x7d477489b29bc3 0xf3c2b185ec9c5f 0x23bc65f854b03ea 0x15b22f6c0650652) (w 0x16cc2da84130486 0x14dc68f8bad0bf6 0x1de4336875d0c2e 0x18c40744138f56)) (q (w 0x1f4c2b787ea9c83 0x391e40c8817102a 0x202c72cc48d0fa5 0x2042723c8191c8e) (w 0x66a209c8130826 0x7d460c80cd019e 0x53c19389b308d2 0x104c2ad85591dd2))) (q (q (w 0x1eac4a285451026 0x18dc0c185630526 0x22d415488b10f0a 0x66e2fa880c819b) (w 0x22c43cb80cd0caa 0x2abc39186af0d2a 0x391c4e987d30fd6 0x333c3ee40cd902e)) (q (w 0x202c72c80cc8827 0x333e32a8d74819b 0x4c409b80cd1031 0x389c40840cd9c82) (w 0x194c645880c9aeb 0x1a543288e279026 0x334723c7eb0d5e 0x2022066ce410262))))) (q (q (q (q (w 0x7d470b8f050bda 0x137c5dc45ed8f6e 0x30c42d785ec9773 0x204c4c3819f1a3e) (w 0x360439c88fa8bdb 0x203432a85ec9cef 0x1a543cb82f30bea 0x1c24462875d0e52)) (q (w 0x205c40887eb1276 0x19b447386af1162 0x4dc09c8131057e 0x3a722f6ce41019a) (w 0x33a470b88150ac6 0x38ba674c2bf03aa 0x67c6748c310aee 0x203432a82bf1026))) (q (q (w 0x1a543cb82f30bea 0x205c3f5899f0e52 0x19b447386af1162 0x33409c81310bda) (w 0x1bc2066c80b1c82 0x389c3f545ed98fa 0x3340988e469863 0x81c3e440cd9c82)) (q (w 0x340a674c19f1de6 0x219246bc5b111ae 0x104c3e84e2f8bea 0x387a209c617091a) (w 0x267c6814e7989d2 0x21bc6f58c349d0b 0x110c26e4c359002 0x3a4602484dc9d0f)))) (q (q (q (w 0x203420e85f50fd5 0x3a762d88d029d27 0x271c2b18c030abd 0x300e3d58945091a) (w 0x92a470c3d911c1 0x67c16e88fd0132 0x328275dc5b1198a 0x22644e34ca1820e)) (q (w 0x12343f14ec19a6a 0x3ae44014ed390ba 0x3bce15d80cd0292 0x22ae68188ab115d) (w 0x22c43998521101d 0x14441f2873a8a43 0x218c44588870f9e 0x185c455451190f2))) (q (q (w 0x21d443988710b62 0x14dc3a6473b90ee 0x1e1458788148e9b 0x34fc39d88b11172) (w 0x3a7239dc22503ea 0x21d443988710ece 0x1cec0948aa51162 0x200c18d822503ea)) (q (w 0x4a469b473b819a 0x14442d88f01179e 0x218c44588870f9e 0x7d4112873b10f2) (w 0x144606688030636 0x22e47918785161d 0x1cee69f82931162 0x4b445887331e49)))))) (q (q (q (q (q (w 0xaf469f82930e76 0x2f3e54188768e77 0xaf469f82930e76 0x3c040968b0e8e77) (w 0x22c454288b90f0a 0x34fc39d88791116 0x15146f28511057a 0x144606688031de6)) (q (w 0x1e142728b0f10d5 0x34fc4588a851172 0x21d46a688708e77 0x34fc39d8e9d90ee) (w 0x219466687f69df3 0x2196552885910ee 0x34d2666cef90252 0x1efc42488b90252))) (q (q (w 0x333632a8ccc9093 0x1e9469b81291e01 0x222c3e783e51172 0x894666887910c6) (w 0x195439d4ccd8636 0x1cec0968ad48e77 0xaf469f8293179e 0x3344018511199a)) (q (w 0x21e437e8dc08e77 0x333415e8d3f0e76 0x1cee28880cd1006 0x2064424852110b1) (w 0x33b46dd800d00e2 0x21c10c8319029a 0x19542d3897b03d6 0x144439d816b0b1a)))) (q (q (q (w 0x144677980cd1006 0x148642f848d0fc9 0x1cee4e38a831b85 0x212642d848d0fc1) (w 0x1f9a56ac617102d 0x37242468ccd8c2e 0x21242b286391a6b 0x283a68acd150e76)) (q (w 0x1e1468a4dc385e6 0x7d418d82931162 0x204456a88cc9a2b 0x36fc3f34ef9902a) (w 0xbcc7844efb8fa2 0x137c77d848d0fe6 0x1e5c2ed83cf0a66 0x11fc2b288b10ece))) (q (q (w 0x148677c88490a42 0x4dc09888191a2a 0x37944014d158a22 0x3a2784c5451df3) (w 0x27841448ced014a 0x169c4bd81eb0632 0x3c24401816b1bca 0x33428881371a2a)) (q (w 0x367443b45119de6 0x21d268ac8cd13a6 0x283c69f8d1514fa 0x18e253ec8b10f2e) (w 0x16c427a88cd0376 0x21cc44c8e1f0c2e 0x2a9443b88750fee 0x1e5c5078a7d0266))))) (q (q (q (q (w 0x107445887670f0a 0x3c043cc4a7d85c2 0x221c2d8841d10f2 0x29f61708a7d1116) (w 0x1f7a432c65510c9 0x3c9c55888770ade 0x34fc40a88b10f0a 0x2a940998864954b)) (q (w 0x195461a4865883a 0x219420e8863111a 0x5ac783441d94fa 0x334401841d10cb) (w 0x107628883151de6 0x32c253ecdef1199 0x29f47698e591b92 0x283c40a88b10f2e))) (q (q (w 0x206417088b10f2e 0x21fc2b787e0954b 0x22c43c28f2714fa 0x1f9c32a84128adf) (w 0x126c59d4413891a 0x18e410982a90926 0x37243e087db0cca 0x15bc42485650826)) (q (w 0x84e45887850f2e 0x2052209c65510d5 0x2a9440c85210426 0x3aac401421385c2) (w 0x4dc09c82130a43 0xc5418b841d0262 0x200a109c0cd0a22 0x218a20ec2bd12ca)))) (q (q (q (w 0x22e45e745119d86 0x271c2b185eb079e 0x259411382931032 0x84c20e8d3f1006) (w 0x36244c9441d819a 0x21e478089148adf 0x1e5c75e86648f83 0x16bc40788b11562)) (q (w 0xb844c985af0f82 0xc544fc8d3f062e 0x5323e0c213083a 0x1f0417d82fd1d72) (w 0xc54066880310ca 0xd8401747c1883a 0x19544d0879886c3 0x264c2d781d10ade))) (q (q (w 0x21943e0812913f2 0xb8418a83171006 0x107610980cd083a 0x1dc25585451925) (w 0x35444c181c70352 0x34323ccc1eb03e2 0xc844cc8a7909a6 0x37442f5873d0d8e)) (q (w 0x1f6e79a85ea8f83 0x1c24430800f10fd 0x19b45418855128a 0xf3c4e784390f56) (w 0xbcc3e8400f8fb6 0xbcc3f94439891a 0x34d433244398872 0x3c45887970872)))))))))) (q (q (q (q (q (q (w 0x195c26087c10a22 0x5ac2d785c30b7e 0x5343cc814f1b32 0x28ac4b28d7d0526) (w 0x89c09c81370262 0x84c20e80cd1006 0x144665785ea801f 0x33b403b8a791ba2)) (q (w 0x7ac0f88d510b46 0xc844cc8d828b47 0x17ac363858b12c2 0x2c6c347999ba2) (w 0x1e642d081ef00ee 0x15bc74585a302d2 0x27e44c981d1060a 0x89c007831510ca))) (q (q (w 0x4c409b81391006 0x3e0668213083a 0x200a109c73b1e55 0x22646f0431592ba) (w 0x1f143ef87670f0a 0x268454288b110ea 0x34fc40182250ca6 0x10760fa80cd001e)) (q (w 0x20442d1c5651029 0x22c430a87850c6e 0x5a407480bd04e2 0x257412782890516) (w 0x3c4018319083a 0x1f3a05ecd3f019a 0x2f443c888b18a2 0x33440182251a7e)))) (q (q (q (w 0x19942d88814817b 0x18dc21c8ed3083b 0x18543c287970b46 0x29c2a086131162) (w 0xa2c0b480e90ca2 0x20440a6824f0512 0xc6405e81311032 0x3c4018219043e)) (q (w 0x266c6da40bd819a 0xf3c1f2832706d2 0x1aac2b285db0a9e 0x168c540887a8b47) (w 0x1eac3b3874b102a 0x9c44d086151162 0x3d407786530ca2 0xa2c0a781e501e2))) (q (q (w 0x7d418a824f0512 0x87c2c382250632 0x4a4066800f1006 0x2f640c80bd026e) (w 0x37940b5860d0511 0x200c18c821f017a 0x2f618b80cd001e 0x2ac445f812d0ff1)) (q (w 0x159476080ef9172 0x2a12078cd3f138e 0x187c30e81b50f02 0x3c443e814d10ea) (w 0x3c669f89c7116a 0x222c54288e91dfd 0x22c439980f110f2 0x2ee451e40f19a7e))))) (q (q (q (q (w 0x11fc21c8315961a 0x3cdc2b285879da6 0x1e5c40888151032 0xaec07881311162) (w 0xc6c6be8293057a 0x3c600780bd0ca2 0x168e3f58ab1101d 0xe4c3c0c3e30ded)) (q (w 0x1eda3ccc20d028a 0x203c458873311d2 0x168e69f85a3025a 0x1f4637e865310d5) (w 0x3bc43847db90ea 0x34fc2d187da81df 0x2c343cc8de08b47 0xabc40987b7147a))) (q (q (w 0x22c43cb87850ece 0x97c2b2861d0fa6 0x15942c38f37119a 0x4e440888151032) (w 0x22c43cb85a30262 0x3c4170800f0ca2 0x1ccc09b8e148b0f 0x121c60245a39162)) (q (w 0x4cc2d1885f10ea 0x28f22d1c1370252 0x21e444588871e02 0x4dc45887970b46) (w 0x3c417085870252 0x1f4a078c00f0ca2 0x32c40588191806 0xaec6f2860d0522)))) (q (q (q (w 0x5ac7558293057a 0x33440180bd01e2 0x34cc2b740bd801e 0x3c6113896513f2) (w 0x268425b8c490fed 0x12de45887971a7e 0x17ac1e783f31dd9 0x19b438489c70ac6)) (q (w 0x10e470586688b0f 0x1e5c25b88190b0e 0x7bc03082271162 0x5344c985af038e) (w 0x3c414982b50576 0x62c63d4439844e 0x161e4d9856f096f 0x17ac1e788b9101d))) (q (q (w 0x168e69f89c70ac6 0xa4c2d18ead10f1 0xbf409889651a7e 0x194c11385870872) (w 0x2f432880cd1006 0x365c1484439801e 0x89c0b581f119f6 0x1e3c48d8d948b47)) (q (w 0x1e3c31e88188f1f 0x168c03b89831a7e 0x158c1e782930112 0x179c2f48eab0366) (w 0x35e40f58d5103e2 0x10e4401822702d6 0x3c05e8651019a 0x3c417e85868873)))))) (q (w 0x1944401822712ca 0x200c1138eaa8f1f 0x2f421c82bd0f1e 0x204a007c0cd001e) (w 0x206440a881111ae 0x21ca066c1f5017b 0x10e643b88750f96 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224851335921670),(7,9150548936995348938846),(10,10847144907794660253719),(14,109413823348873),(26,6125438744705404038538038238920710),(27,56831352556529929865878990329846833225),(41,1835103),(44,62870636653077122505597064),(46,4219246331805963177450369021198472),(49,7121267441558950232111),(60,113261375783055),(61,13577312604388663763017),(66,114910240563337),(75,130305953980587),(77,916177787583101432530488442964),(78,75264561576132710451806408),(79,534855084556336815274632355976),(88,1032498819066746077869668278298),(89,85837127803408787347546131),(91,1666395641519816759),(94,74962256307231154649153584),(102,74962256307231157937766494),(104,83568722632727),(119,594280740356620983254676914264),(120,614091105900292558283328577692),(129,13651113095330943262770),(133,222657211752454),(137,10470252679),(138,8302030241398298624139),(139,123709286916303),(140,14631002247),(162,222104838832168),(175,74962256293718159898493070),(179,1040455771018895529),(190,1121529363693281496),(200,1121528813870252208),(201,1040455771153162409),(205,940939013525822807731774144541),(208,13872496542762679066649),(210,32038452888361113923944458),(221,7708226808319567020413126003294265),(223,4103511359878953229782339940729182018829942824),(226,128654337220746),(231,869295894964838541),(265,5030636817228663644870905437028408),(269,788225053955334286),(272,824254950418817166),(280,8892384612846214152361),(285,15771377752),(290,1396146123604934675),(293,34456378341592113233592338),(297,101717040849042),(314,930969599633468175430514532391),(320,101716839293074),(323,824250001340702771),(332,1842038771873669164),(336,1040445877024596103),(344,174244678729124070326476525222090766614552),(345,36269877760486248263516184),(360,1116994424628682904),(378,224854490456104),(379,1657386792259428429),(384,12886450332),(385,1085496168560468137),(389,316932297315487604913977212942),(394,940902439903744737245682974780),(398,38690090848697360352673840),(409,1085481323139809415),(416,8560329705974331457736),(422,297140370178357800864238198831),(425,127243279833567804797796360),(427,995413729243398294),(429,316943783475977141976411267094),(432,8892123369431062618246),(435,1049431081818857606),(442,32039633624114613744893962),(454,4722803383716654194714),(456,96768768655403),(458,7707632597100673135379230344486984),(459,1630361895557636173),(468,64685206127272410331078795),(473,12322906976431257542726),(496,119310837670039),(501,981855094021275736),(503,1121528814205788361),(504,1396179110161997846),(509,123709286916241),(517,1080987069898670224),(518,1008923428546789520),(521,131957166833754),(526,14020606430306357829692),(527,4722875442960160981071),(540,7707914884910832147133946613465148),(542,96768767647783),(554,13688060625574446301264),(558,4464630032027500347447),(560,132506990542897),(571,614091105900292571479078961355),(577,1824024375511933004),(581,73751411801024293963628692),(591,96768164479022),(597,9150670557827942441133),(600,123709622419609),(601,136903761952921),(603,8634125661978016186537),(605,134706416484531),(615,66801232180508277658476742),(618,35063091988392191936053318),(630,1837521980522823709),(632,4464548966684787597329),(639,121510733349021),(640,75264524642039040674857025),(644,123160135155868),(645,436899197540114480),(647,63778184716348),(648,72846267097939996992471174),(649,1585333595798102089),(650,34760233285634986286137366),(651,12765628834750780792858),(652,517244485545700965753035444333808472956975),(653,15052975561944064507982),(655,1085481323207401670),(656,1040432681274703918),(660,1121523865061097589),(670,4206335084795594637352),(671,1094503917571063974),(686,1044962122311188519),(694,36573880323514957748928556),(695,74962293200719305290121384),(697,36271648864101102147436584),(698,31435871654542306642878486),(700,1085496168560591049),(701,571996610391690727782109003920),(707,74962293200719305290145964),(710,9150666051479267508390),(713,63145347830451359732031829871780257818),(721,73451135912669879444299911),(731,297140974715081595626671513649),(732,73148498417721920294600872),(733,33853944816841031007174696),(736,8670987641972487217325),(739,1080994218401956011),(745,316949224232501754411876884536),(752,8892398111550401233038),(758,616566986015765835073273209015),(762,940939013525417476617075908637),(772,16443400371),(784,75264524651099022461124785),(787,8966135550450710519986),(790,136355885252793),(816,828762948898070675),(822,28455207006),(829,544987236320862256),(833,213856219643910),(834,8486466158039661658246),(835,222652312666118),(836,213308745809960),(837,224853617901608),(838,284758551601769319139853516814),(839,1657386792460615728),(840,508965587134193681),(841,28413151371721600210911258),(842,3547451),(843,15237533085669964701778),(844,3514641),(845,3318039),(846,3186971),(847,3318043),(848,119861331779735),(849,113811198722191),(850,3547421),(851,216057524879400),(852,218256548134952),(853,7464521016090145384820854793568272),(854,14462679751585358856270),(855,28992077918),(856,576949579437753854169768378502),(857,162181455118376),(858,3350823),(859,8966158071747718013111),(860,1445681871819456550),(863,20335034462),(865,316946806048744545341571121166),(867,136355079839911),(868,3383607),(869,544988887534764112),(870,16926990832651539952484374),(872,3547447),(873,19344916285881439817629720),(874,916150591401302634678472015922),(875,3383611),(876,576512433376870426),(879,113809252540462),(880,175926222979120),(886,3547457),(887,114363101438023),(888,9187564043225643098295),(889,15680799886141133815856),(890,179773641162792),(891,222656742391880),(892,224306009833544),(893,3318099),(894,6510305368),(895,8966090515552203628697),(897,3383631),(898,2842959),(900,3481935),(901,3514703),(903,3187027),(904,23287824478),(905,1585329197751664719),(906,3383639),(908,316947410253454002462005059606),(910,3514711),(912,3383643),(913,3416411),(916,3514715),(918,5050894460773731803735194545209366),(919,100949254004974105169363023),(920,74962293200719307437859016),(922,4464630033127482023996),(923,1085494518957400233),(924,616568195125877223662843969680),(925,5030636814202585928513700313628728),(926,74962293200719307437867208),(927,75264229323044360253939868),(928,172629432877085),(931,3023207),(933,3449191),(934,299616552599090953313529299026),(935,284758551638698843234070356047),(937,544988887534731344),(938,1121530463808970936),(939,3383659),(940,8486326530506415587462),(942,3481963),(944,1085494518957662409),(945,4722875441308947120175),(946,4722848418613416312911),(950,36574175493948579860906031),(951,3984978658961488429082),(952,9187568539678377894089),(954,121510196502728),(955,972895730300936330),(956,3449203),(958,508965588073840688),(960,14942371652647554482193),(961,1085489020191482032),(964,14057252220474607173720),(965,8892326053408620945593),(967,74962367019220798660870190),(969,6789226075725338370219),(970,1035943925054292115),(973,21542994014),(976,16242204891),(978,576514084926357584),(979,576512432705716250),(980,25569525854),(981,28186771550),(982,1121528812594897041),(983,38689869442725882091987023),(984,38689795678261536532955184),(986,8855139796093801996316),(988,864786795631353905),(991,1080977169931051089),(992,2765620475704093442286050930479727692183994520),(1000,1094506658363351128),(1004,614080524773717556881762533468),(1005,1094506665879666776),(1038,14832836817),(1039,8264925050529462878257),(1040,1080959577744744497),(1044,9150593984536427307062),(1063,8486430115490425069607),(1095,1094495120471548102),(1096,113813011112078),(1097,3383655),(1098,7674777888649368436870),(1099,31435871654541756417302542),(1100,9150621011627119288416),(1101,9150621011629736509529),(1102,69518842983037269615321177),(1103,576512433712496688),(1104,9150666047626010296409),(1105,783720353071489158),(1106,932357836364963985),(1107,3449209),(1108,3088705),(1109,36574286196933771584536624),(1110,3383599),(1111,13872496542763753201752),(1112,27717009502),(1113,1360145914492403726),(1114,4722911482202540408888),(1115,986402131471908998),(1116,576514084926324816),(1117,316949223900487379383126261798),(1118,36574286196931022469922886),(1120,131951059804241),(1121,3099395317540793450536),(1122,3481959),(1123,38689869460746878073749542),(1124,1697913690944749606),(1125,4722911482203211546680),(1126,4464634545523806421080),(1127,9150666051479267770566),(1128,972895730972352647),(1129,977397681265098894),(1130,316946806196426614562297086022),(1132,116562259992721),(1133,1094475876802961555),(1134,954876934080757899),(1135,11142297321521979711530),(1136,34156102363155810025086990),(1137,1661854653933240358),(1138,1441214007528063023),(1139,28723642462),(1140,12987016787982040104977),(1141,968386083359498375),(1142,8620303888645783627377463232553007),(1143,1360145914559586318),(1144,1360182752158547982),(1145,911162559004888571988586995760),(1146,1020099166546597750554042572848),(1147,936862535705477259),(1148,1085481323408703627),(1149,75264561576132708304085172),(1150,208915330334773),(1151,132506722082992),(1152,13577348635934796931113),(1153,118211527385238),(1154,36574175489444981240283174),(1155,316949224232546795355952840752),(1156,36574175489444981777039408),(1157,3948031109475726401550),(1158,4722659249834128965658),(1159,1121528814205984944),(1160,1044962122311065775),(1161,9187564043225575915673),(1163,486442092378849309),(1164,3121523),(1165,3514721),(1166,2892097),(1167,436899197003243568),(1168,22482518110),(1169,3449143),(1170,1121502422705299632),(1171,14630510679),(1172,986374640459989126),(1173,120407060603014),(1174,2892123),(1175,3416379),(1176,4722888952109574275101),(1177,1013431426891784399),(1178,1040449725382910154),(1179,15703859243),(1180,12214755379),(1181,3481903),(1182,1445681871819423758),(1183,14362984543),(1184,544998782736539704),(1185,34760122488058807882817558),(1186,3449175),(1187,3088727),(1188,284752506234715910802440798214),(1189,38689426680315922522431502),(1190,3547439),(1191,792729753295634571),(1192,1040432131183337622),(1193,132505110650929),(1194,3416445),(1195,1121530462063755417),(1196,9150593972441799458873),(1197,128650578813027),(1198,106114953126063),(1199,213310893555784),(1201,986407080079573139),(1202,1085473625686343855),(1203,2213857014314992615446),(1204,299616250293822049564072837167),(1205,16644571265),(1206,1040449725382910094),(1207,1508763056686546982),(1208,16644833409),(1209,936862535235526795),(1210,11179690730671198224406),(1211,14631485535),(1212,1044962120432017583),(1213,1040432130981970062),(1214,101167351906343),(1215,8929260079443331440723),(1216,51681408974877),(1217,8892344067255361183910),(1218,13208413754460270542886),(1219,133056611278947),(1220,8634085096041432768608),(1221,73148055835488931839885447),(1222,1085495067505434797),(1223,972895731307430035),(1224,8855450584058294812829),(1225,9150670557827942449320),(1226,16443138194),(1227,869295345141883022),(1228,132505715417264),(1230,72543814295617704243101838),(1231,3481969),(1232,123159933321309),(1233,131957301846188),(1234,1080987070167130256),(1235,36574249303445074409619530),(1236,1040445877024571527),(1237,1414189110020775962),(1238,11806492703664302841873),(1239,3383667),(1240,3039553),(1241,1085496168627437740),(1242,8892384587557446713513),(1243,4722888959804410658872),(1244,522468138672422968),(1245,85222285721734),(1246,1634877041265180732),(1247,98416425255046),(1248,70730646769481062965952646),(1249,70730204160228680669446282),(1250,14020102020550418202669),(1251,4722911475605470642232),(1252,38690090862210908685041720),(1253,4243021383169959215126),(1254,8486470663288824971398),(1255,132506252378321),(1256,1918659564040838266886),(1257,16643956851),(1258,3416435),(1259,69521315270132641979064454),(1260,111225640025575111036100625),(1261,136355885293753),(1262,38688541105998743982129169),(1263,579422437386256546727319519370),(1264,1040432681274695830),(1265,34760565381061610834354202),(1266,1715933587616432176),(1267,936862532081139847),(1268,299616552599009877521898815513),(1269,1666398390298755122),(1270,7933036814229268979851),(1271,3984978645766543630350),(1272,3947873474142919671822),(1273,1116998270905163831),(1274,7121271973751182164124),(1275,8892199939423237120156),(1276,1085473625417785500),(1277,1117021362126258219),(1278,132505379938511),(1279,1414193508604264474),(1280,11142297321521912561678),(1281,108202661326189092844003375),(1282,3121467),(1283,1414193508939915290),(1284,1035937327380496551),(1285,1058466322848465038),(1286,11806492734451232464944),(1287,7707914884910832174155544377737276),(1288,8523413684433464967302),(1289,113643491664804369251631160),(1290,968391031765778567),(1291,67707557569739948162424879),(1292,111225898279992692725645329),(1293,105561236906039),(1294,1666395090623021111),(1295,103915594293390),(1296,96218677321870),(1297,896339318646771018263444185116),(1298,3416427),(1299,118761685573767),(1300,1103514963975757970),(1302,1085496166949920910),(1303,12953296920),(1304,32342381569822541354450958),(1305,132506722107501),(1306,108208048306936699987705926),(1307,15101075480),(1308,1085491220020134095),(1309,1080969473349263407),(1310,1711429987989159996),(1311,129205501902912),(1312,4722848419709974716442),(1313,8302003222551797006486),(1314,1013428127551529110),(1315,1040449725315760270),(1316,114363102093451),(1317,1013431426891849928),(1318,105563585773629),(1319,7932924208295196156042),(1320,1630427866859126826),(1321,1040455773166624934),(1322,9150670557827942711496),(1323,123709622509772),(1324,968389382498336903),(1325,136904298930380),(1326,13688060629973029552184),(1327,69823804979453883109982342),(1328,1121529363693240532),(1329,123709890977992),(1330,113643749955257344492765209),(1331,8634112159971199967296),(1332,3023159),(1333,8633868956249298886791),(1334,114857140314786374458613820),(1335,9187577558973267247304),(1336,279805884750263087619675389990),(1337,1058442130840731787),(1338,1914089222441615402),(1339,1914056233065988110),(1340,1085491219147604166),(1341,3984978658960615907354),(1343,9187577545776375971992),(1345,544998783139381304),(1346,576514084926357592),(1347,8486488679886492393677),(1348,53332421525578),(1349,127007620407462),(1350,1121520016703504534),(1351,1441222253865271325),(1352,175926222979101),(1353,70730683825120790760251596),(1354,130307833176236),(1355,73148498413213370851410054),(1356,1630365194696540234),(1357,1085496168627806416),(1358,810744151671111819),(1359,8523206506205483950226),(1360,129206845071506),(1361,1040449725517127830),(1363,38689205310399632647012378),(1364,222657614946376),(1365,8301998709602562228358),(1366,38689906309194081282752572),(1367,27918336094),(1368,576514084926324765),(1369,576514084926349400),(1370,576524531226361948),(1371,15200693630821596889168),(1372,31131758528153741401669642),(1373,995365892903387224),(1374,8301818543626697916550),(1375,118761685926023),(1376,114363102478471),(1377,13872784779737511657576),(1378,13651113095330943262802),(1379,8634058125577939419334),(1380,932356183674699911),(1381,1085491219147604103),(1382,8486475169637500305608),(1383,1585329197751697487),(1384,118211594469465),(1385,8486466158589753508040),(1386,16241336437),(1387,75264635363109005894017224),(1388,1121520017039089872),(1389,8486331036855090659496),(1390,130307229155533),(1391,13208413754460270772294),(1392,950360688727310483),(1393,75264192600716640590872729),(1394,508958439301939247),(1395,1040455772629557383),(1396,13577853047339735679056),(1397,576512433376804890),(1398,1121530463808970968),(1399,936862535235461255),(1400,8671005660219488985293),(1401,71032878418060948539039944),(1402,75264561576132708304060583),(1403,75264118786712700272099528),(1404,1121530461929537689),(1405,1085496168627699916),(1406,1040450275608510671),(1407,1121528814205984976),(1408,1121530462130938039),(1409,38689574254288856049901597),(1410,4722852923312555245597),(1411,9187573055923462799573),(1412,4722875446807511965744),(1413,8966158070098450620623),(1414,508965588745044048),(1415,62478746438708274690195855934805966929),(1416,134706416558269),(1417,36574175471422335386845231),(1418,72846488431799447537066040),(1419,127006881423399),(1420,9187564044875917402320),(1421,968374535333232778),(1422,118209782145162),(1423,828762948696940713),(1424,986402681496641678),(1425,1094492920239800467),(1426,1040449725516931207),(1427,9187573055923462873301),(1428,911194596387726154242517114928),(1429,136902151184556),(1430,9150404786067171975228),(1431,114856845130852397012713521),(1432,113643749955257345633607705),(1433,4746653365566915466453483746058440),(1434,792729753094414482),(1435,1666466560019808338),(1436,1040450275608494287),(1437,4169455099202062680104),(1438,544999332492353561),(1439,13577312603838975057999),(1440,118761685434451),(1441,1042420776680072601014530097174),(1442,6308765744),(1443,38689795660247138023440432),(1444,1121523865061171383),(1445,118211594076231),(1446,118211594018951),(1447,1896072624640639014),(1448,127008760471591),(1449,14020070494803673833564),(1450,856719797112265680849350508615),(1451,8929206035155875692742),(1452,118761685925911),(1453,1089999768255258822),(1454,9187573052624927908041),(1455,4722875442960161013839),(1456,62265435742893121473331288),(1457,118207567044679),(1458,36573585135081779058147353),(1459,127008761258150),(1460,1040450275608019079),(1461,968390481809039495),(1462,1855553419583356976),(1463,828762947153215635),(1464,5050919226832315711663304863244487),(1465,1441218408795873321),(1466,1085481871217631337),(1467,103367400792108542938767439),(1468,2596448040076840345652497352065064),(1469,940931148387079202435282509884),(1470,5030636817228700979763500968902807),(1471,175930450911288),(1472,118761684885527),(1473,1666466566462398514),(1474,1666447872617250931),(1475,12987377106739830464606),(1476,8560329705972183711912),(1477,1089971726278901906),(1478,136901546647641),(1479,1441253594174595120),(1480,136905574121529),(1481,1121528814004502732),(1482,136903762043084),(1483,1121523315976560841),(1484,1040450275608289415),(1485,8560329705974532849870),(1486,1062978720112394410),(1487,9187568552323835470040),(1488,1121529364297220297),(1489,8892389116998885998797),(1490,1121523865061171353),(1491,21475369008),(1492,136905439715529),(1493,940873119652517738562359623729),(1494,4722888963654916227154),(1495,1121529912375042229),(1496,134706416484541),(1497,1121523865061089449),(1498,1121520016703463627),(1499,72543814313632103021019278),(1501,1085496168560664777),(1502,118211594469399),(1503,1121530462130856089),(1504,175929981149237),(1505,9187564043773251289260),(1506,1044962122311327951),(1507,8486479672687237652682),(1508,1121515068766748853),(1509,134704336044232),(1510,9187564044322335940742),(1512,8929206035155875651785),(1513,7969961828125512974474),(1514,8523364151436311453843),(1515,1711434386572542012),(1516,1842034374364004401),(1517,777460801270943853281802534952),(1518,7464543302034975121872213387386988),(1519,121510599155912),(1520,127006881923177),(1521,62480003920856322745138433435445420054),(1522,8855486620551492485288),(1523,1058460275534053515),(1524,8634085150470546735193),(1525,1094493471136735379),(1526,1085496168627699915),(1527,9187564043225576104141),(1528,8006855317922267128010),(1529,1058460275534569670),(1530,9187564044874306650313),(1531,9187564044874642219212),(1532,1085485721589465289),(1533,616567893005251421379734683830),(1534,8634058129426297249993),(1535,113812742193227),(1536,133606837706953),(1539,9187564043226314367183),(1540,1085496167017054313),(1541,1878064824006098994),(1542,544759813907237043329574289551),(1543,38689869271572051673931798),(1544,1630361895557480459),(1545,1044962121035997319),(1546,1089990971155439762),(1547,1040450275608486035),(1548,4722789847626051567654),(1549,9150666051479267909830),(1550,100067437764751),(1551,4169432588352093806640),(1552,7895909108658951888924),(1553,936862535436583047),(1554,128104850071694),(1555,8966090515553747280019),(1556,544998782736539673),(1557,995415928132460742),(1558,8523409193480704622799),(1559,1121528812863561843),(1560,1414263889361862703),(1561,12765570287955625000989),(1563,134705007132872),(1564,1396179110161997862),(1565,8892375600151817486536),(1566,1121520016837714127),(1567,1121523865262686420),(1568,1121523865061171369),(1569,9187582063672540201140),(1570,9187568547375093317812),(1571,1121523863249158325),(1572,1711438234393477149),(1573,116009685147786),(1574,972895730904776839),(1575,1013428126947156118),(1577,1116992773347090489),(1578,66526963785753),(1579,968387729405624455),(1580,936862535503962251),(1581,1747432393037717551),(1582,123709890822301),(1583,1013428677374443677),(1584,1441222253865246745),(1585,1819489987075645487),(1586,1058459725644292241),(1587,977399330801049742),(1588,1085463728873414798),(1589,1058457524674879630),(1590,1085463729074946190),(1591,128107534688406),(1592,932356186829086859),(1593,981904030141407378),(1594,8486322025257252274310),(1595,1053938531213361290),(1596,72846340961487381503328399),(1597,1053939081573400742),(1598,9187564045425740357849),(1599,1085463728604979342),(1600,1085496716772638891),(1601,8892389103801457828006),(1602,1414194611739836458),(1603,1049465169229701254),(1604,113809252556943),(1605,1414189112973713437),(1606,1040448076048335047),(1607,96218677100583),(1608,599232499923529774631753007250),(1609,127008760782983),(1610,62871780481830024744353926),(1611,1278013),(1612,1794162),(1613,13872528070710058090552),(1614,1794154),(1615,175926222905361),(1616,4169446096402129477661),(1617,8486511180284925698087),(1618,1121528813870399654),(1619,132502963167313),(1620,172627016982570),(1621,1022436975872401546),(1622,1053963823470960778),(1623,1049465171377447046),(1624,14020102020550821240892),(1625,1035947225669755014),(1626,299615645461923308781659619353),(1627,1121523865665282232),(1628,1085496714558021774),(1629,113259361722383),(1630,136903761969247),(1631,12322888959833724805134),(1632,111225898279992691517685777),(1633,175932329959480),(1634,4722848419710847303727),(1635,51681408991274),(1636,70729134109445421756694666),(1637,1089992620489990290),(1638,1089954680828502040),(1639,63145348291007674442215004116096057438),(1640,128655277023401),(1641,65894427117316265315844242),(1642,788225053686874250),(1643,10403111055),(1644,824254950485901447),(1645,9150670557278186635437),(1646,38689611206324898136449053),(1647,9150287705671201398812),(1648,9150566928848098377817),(1649,9150634525731381903510),(1650,1085495068646342832),(1651,7933045822529712865423),(1652,8855491076861515391019),(1653,101716571005070),(1654,101167351849095),(1655,968389932053233811),(1656,15704399981),(1657,1089984367642452046),(1658,1089950282781990928),(1659,121510666248348),(1660,7969961829223346929810),(1661,96768768532615),(1662,132503232192687),(1663,1080992019110371495),(1664,9187577558973266985127),(1665,13577348635934797389872),(1666,111225640025577860217970735),(1667,132503232192657),(1668,945869184734249055),(1669,1085496168560730313),(1670,1085491220020134100),(1671,1085495067505336505),(1672,119853948723275),(1673,8597218682273772396691),(1675,1103505617925578959),(1676,3121495),(1677,4908912642396202648349303235002568),(1678,131957033476281),(1679,1630362445917470767),(1680,14630527069),(1681,1121523315976298665),(1682,130304208887976),(1683,1013423729169260689),(1684,4746653366473757432139193024839814),(1685,15033958529),(1686,1121502422369714342),(1687,10469728283),(1688,1117024664621293736),(1691,1117015863091470423),(1692,1441205211435073592),(1693,83571004678233),(1694,1080981022584717456),(1696,1103483076057931942),(1697,1103497919532032150),(1698,968374535333167238),(1699,38689906390266571559239730),(1700,8302021236950171861131),(1701,8597218685024632193230),(1702,4464630041924179050584),(1703,8892267496166426804392),(1704,96768768655499),(1705,1089972277175812262),(1706,1085473625149415592),(1707,132504104632497),(1708,1085491219280551951),(1709,1121530463204679852),(1710,1925234),(1711,8634058125027780444298),(1712,1121528814071316649),(1713,1121514518809747640),(1714,6936804533561962962995),(1715,508963937866752048),(1716,100949106403997718168330257),(1717,8929048386624566739079),(1718,522468138672390173),(1719,13208386729564038815782),(1720,74960522106096258035064984),(1721,128106460790951),(1722,126457662332999),(1723,130307832766602),(1724,1067481766359851174),(1725,933978),(1726,869298094457921712),(1727,70428415458710739180142726),(1728,9187577550725185020087),(1730,40047760296415756308813478763324555420),(1731,64684320575458384507191430),(1733,13208337187767973437478),(1734,96768768458791),(1735,128103306305670),(1736,599232499222449917039696265384),(1737,69521204589668203077222534),(1741,136903225057464),(1743,75264635363083714307678375),(1744,4746653365566915461945481910894726),(1745,75264635363083714307678358),(1746,792729752087707787),(1747,16242204843),(1748,12952797200),(1749,106110456045647),(1750,136355750281306),(1751,8855450582408893153424),(1752,1925210),(1753,936862535235526801),(1755,932341339932188806),(1756,936862533691826311),(1757,828762948898177171),(1758,1121523862846480534),(1759,1711434386572541981),(1760,136355213410394),(1761,7707914884910832174155544377737245),(1762,9150639029324163661929),(1763,8671005660219421343883),(1765,1094498968359288949),(1766,1085473625417834557),(1767,13577312602188029632529),(1768,1085482423054205080),(1769,8892344073855182692555),(1770,72846082653021656684552390),(1771,968375087236792473),(1772,1558298803491717149),(1773,1121529363625943209),(1774,1585329197751689233),(1775,8929273571555952459945),(1777,318542515306959186101561716760574478696582),(1778,74962256293718160435437736),(1779,134706416476340),(1780,1090003059340124272),(1781,1117012564825276509),(1782,1116992770998689846),(1784,108203325485551235583762502),(1785,616568195199875894981376540872),(1786,8486515703133926711498),(1787,113643749955257346237980728),(1788,73148498539327906527953046),(1789,1094495120471548039),(1790,4169446099150975918140),(1791,1121528813467541680),(1792,1121523863517585497),(1793,896317493198766215),(1794,8006783227888810475654),(1795,614091408094853985888435101846),(1796,10469744731),(1798,9187491977930661314694),(1799,1085481873164337325),(1800,118209782145048),(1801,1878064824006230066),(1803,131951059410991),(1804,968375087236792467),(1805,1040432681274720431),(1806,114363102224523),(1807,544998783139414076),(1808,108207790133549827401506854),(1809,12953198687),(1810,1053965465691201632),(1811,1414263889360969757),(1812,1990762),(1813,933994),(1814,1121529363692978356),(1815,63145348291000420001371693100724633629),(1816,136901614297260),(1817,15705260147),(1818,75264524642109965081100456),(1819,13825204315),(1820,1360215733547950118),(1821,28455084126),(1822,11806492730053185994799),(1823,1819518574713471015),(1824,8265010640363866275887),(1825,91282533493058971835424782),(1826,11806970155047147995184),(1827,1094460479948701743),(1828,972895731106341011),(1829,4169446097500835807249),(1830,828762947891437703),(1831,11806461196059701379097),(1832,98967926202513),(1833,224306882388040),(1834,828762948831068275),(1835,1914089222441812010),(1836,83571004612695),(1837,932341891634380939),(1838,8634008567837344481415),(1839,824255500577259655),(1840,614091408353126425563939930206),(1841,986402681496125579),(1842,986402681496150155),(1843,8892389113150192607367),(1844,1121530462734844057),(1845,75264524655624065786445995),(1846,508965588342390826),(1847,7261402250730260869058943500255270),(1848,129206979223647),(1849,616566985978840816230501834956),(1850,1085491219751624797),(1851,338961451468475028618753120040268533710992),(1852,4464630031478013001757),(1853,9187573055923462873297),(1854,8486515704233438339277),(1855,96768768688167),(1856,9187564043226247192752),(1857,1121529912375124149),(1858,15680277460337686274096),(1859,8117553800061904306330),(1860,16309207135),(1861,1085473625216540847),(1862,1049465169229701263),(1863,1013430876934668495),(1864,8117553796209653702795),(1865,63145348290998605690579816187960385630),(1866,1747430194014388253),(1867,4722803383716654219293),(1868,62128715735087),(1869,1085489020795486384),(1870,599235523049812077551479930968),(1871,1360113478899441702),(1872,123709823778905),(1873,1085495068646301872),(1874,29319882544347378251866159),(1875,9187564032779745624237),(1876,1414189110893363247),(1877,1040432681274704047),(1879,75264561576132708304052391),(1880,13651108587333000773682),(1881,824242854582894726),(1882,38689869460746878073782314),(1883,103916131229862),(1884,8929052894624254124201),(1885,34714165277849792364601977638008853691406179729448),(1886,1089956879851757596),(1887,871575681714711783272266530833),(1890,66497856824778177679360139),(1891,1121528813870096557),(1892,932341341542989959),(1893,9150404794861318774800),(1894,981863890114289680),(1895,981897978934050843),(1896,1089998115766198441),(1898,1121528813870317752),(1899,1103500120501665942),(1900,1094492919233421465),(1901,4722884448507866308634),(1902,8634004053787322966044),(1903,108202698242195238399959087),(1904,1080992567254687822),(1905,9150512902143969075257),(1906,1085496168627544240),(1907,1121529913448792245),(1908,1085495066498629805),(1909,98967926169768),(1911,108203104088588605979025455),(1912,13873068506513633247288),(1914,1080963428250927248),(1915,8854919084524400140302),(1916,74962256293718160435380270),(1917,114856881790166559894503448),(1918,8855365003017232064593),(1920,1116978477548707933),(1921,1080949679992873053),(1922,8892393606851329228952),(1923,1089975026022015142),(1926,69823804979456082334638231),(1928,596757829619378413292138127536),(1929,74962256293718162583183510),(1930,1008927827197329617),(1931,75264598469620855723155623),(1932,869295345544593565),(1934,990912328638873675),(1935,8117553796212875042955),(1936,9187568547373482696854),(1940,599232500218713724001891762326),(1943,1089998116370178217),(1944,74055635715979087561023695),(1945,1040450275608486038),(1947,38690090848697360352739384),(1948,69520355917831526730317998),(1949,8523373161384681005198),(1950,134706416214162)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2386730,get4 s2386730 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2386730 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c21c81391c2d 0x1e664588797017a 0x222c09c82070f9d 0xc6c170879910f2) (w 0x232a05ec063017a 0x21d443c86171132 0x1d1c2a8479990ee 0xf341e783270d1e)) (q (w 0x14dc6a347478792 0x388440847cb8c2e 0x2f440147f3902a 0x6142dc40bd819a) (w 0x226c07740cd9aa6 0x340c5948e2481df 0x22c43b380ef0aca 0x21566e187f89093))) (q (q (w 0x4c442a8cf11a05 0x22c43cb87671092 0x8fc55789d50daa 0x1fca424c22503ea) (w 0x21243f9c289029e 0x21263d5874b017a 0x3b841e78e630019 0x15946818cc10bb6)) (q (w 0x1c04260837290bf 0x68c2b486a90cae 0x175c2ca83dd033a 0x96473687670eba) (w 0x38ec2d8877d1c96 0x5343e785371162 0x22344458881110e 0x87c11282191092)))) (q (q (q (w 0x153a0d1c0bd03ea 0x53c14280ad1696 0xdce1318d5304aa 0x1eac3a585650fe6) (w 0x10ec0a78e6e8983 0x8fc1218bad0512 0x19942d985b50a6e 0x37a444186d51c3e)) (q (w 0x1d2c50784c11112 0x2abc3d5879713aa 0x230a21dc2e11162 0x53c2a685690ace) (w 0x18641cb819d1e0e 0x199433485970c36 0x14dc3cb88c50eba 0x221c4588e3b0b62))) (q (q (w 0x10ec446888b1102 0x10ee007831b05c2 0x215436a885f0d55 0x2abc3b3879713aa) (w 0x257433081291162 0x375c11f822503ea 0xa3c32b81e502d2 0x10ec05e81a301c2)) (q (w 0xc6405ec819001e 0xc541798ebc8347 0x221424c87990262 0x11fc3cb86170fce) (w 0x22c43c286390426 0x2f414982bd0aca 0x226c09888548877 0x2ad2260c8b10f2e))))) (q (q (q (q (w 0x15b43fe85b309ee 0x18e424982430262 0x220c3f286d51142 0x130421d88891bd2) (w 0x1e144ea814d036a 0xa4c4588aaf0426 0x2f415d82bd056a 0x110430d88c28877)) (q (w 0xbcc6248665072e 0x1c3c30d809a8983 0xe5c554895f028a 0x37741f284910f4a) (w 0x1f3c098887911d2 0x159c2608801025a 0x6d429b85b10ad2 0x1d7445887970e66))) (q (q (w 0x26e55789d51c76 0x65c04d8e7f0a99 0x14dc462875d0b2e 0x39840a68e3b0b62) (w 0x222c44087e9110e 0xaec0d1843b111a 0x115c05e82b5057a 0xb8475d409b801e)) (q (w 0x24040fa81fb0636 0x204c2f785b11a06 0x1d9c357869504e6 0x85a05ec8b10f2e) (w 0x51436286f707c6 0x11fc79b817f0d52 0xc144d081b5062a 0x11042b28b0d0726)))) (q (q (q (w 0xb84332861f147a 0xf9476641a38b62 0x68c0968131101e 0x28f42b28b0d060e) (w 0x1a8418a41a385c2 0xbec14586131342 0x185432981a3049e 0xc6c1708a3d0cca)) (q (w 0x15942d88d0303ea 0x1d9c3cb80bd1026 0x204404d85411162 0x13a43298866817b) (w 0x22843ed41a39892 0x2f440a42178262 0xf761ee8780817b 0x1eca1f1ccdf0fed))) (q (q (w 0x203c21dc49907ca 0x31241f14595825a 0x325a1f1c5951342 0x16c41f183150262) (w 0x1e5c329847f161a 0xa4c04d88b11e6e 0x204c2b280bd057a 0x3be09880ee862b)) (q (w 0x22c43cb81a30ff2 0x26c18a887b0b62 0x2baa0d1c0bd057a 0x21ac27481070b26) (w 0x1e5c44182f30ca6 0xc5655787231162 0x68c18a82170ff9 0x2f604d80bd057a)))))) (q (q (q (q (q (w 0x200462486531bd5 0x1f3c6ee8dac8347 0x222c098812d10f2 0x1e5c0d188b10e66) (w 0x222c44385b11162 0xf2204dc09b017a 0x1f0a05ecb9d03c6 0xf941798cf50a1e)) (q (w 0x38bc3fb41a38f6a 0x4cc77d41e390ee 0x149429181a30932 0x26c32a89a103c6) (w 0x1e5c39986af0d2a 0x68e55787231162 0xc12066cef50199 0xdcc56d8149028e))) (q (q (w 0x532066c0cd0636 0x203427481070162 0x2c618b8219043e 0x3c1c0b08e93102d) (w 0x19543f580b10636 0x38ec4628565019a 0x22c43cb86af0d2a 0x4e44088aaf0e46)) (q (w 0x2c604d800f0346 0x1ff470f84e90825 0x68e44487fd05e6 0x26c328809b0162) (w 0x18e42b288108163 0xa4c458878515aa 0x2c604d81a30162 0x2c20d1c4df1c3d)))) (q (q (q (w 0x3ae2058c09b0ca2 0x86418d41e38292 0x10ec587421785fa 0xbec18d81f50bb6) (w 0x200c0f18217029a 0x22c43c2856500c6 0x124c59d81ba85fb 0x185c15782a90936)) (q (w 0x1e6443b87df1d3a 0x267c2b2879705fa 0x4a471d80ef1162 0x3332154c131025a) (w 0x1cec3cc86390932 0xaa42b287850526 0x4c409480ef1162 0x1bf443540ef8162))) (q (q (w 0x4a443a88a10caa 0x2c4077809b0262 0x26a058c09b0ca2 0x1e5c3578695199e) (w 0x2c455787231162 0x1f3c6ee8dc081df 0x3bc098812d10f2 0x222c04d88b10e66)) (q (w 0x26e04d86510162 0x294c789818b16f9 0x392c40440b1978a 0x3be4098e170f6e) (w 0x1fdc17987a90871 0x62c09c80ee8317 0x3be03185450162 0x1c8c40b819b0fd5))))) (q (q (q (q (w 0x22c455786950f2e 0x3bc0c5c6550d5e 0x3be401809b001e 0x15120cdc20711c1) (w 0x3cbc0778de50316 0x3bda077c8150136 0x385c3db880907b2 0x32820c5ccbb1026)) (q (w 0x204c3f5880d09d2 0xaa435b818a8553 0x18c328880f0272 0x3c04d80ef1006) (w 0x87c2c642af902a 0x5ac1448eab0c1a 0x183458e829085fb 0xaec18c8de51aa2))) (q (q (w 0x3bc157816b05fa 0x2032077c09b001e 0xabe40b87eb1cf2 0x205218ac7eb05e6) (w 0x4c440743738552 0x200c03180ef07c7 0x62e0c588148827 0x10e615d821f1d55)) (q (w 0x203c3db84f11011 0x11401e812509be 0x354c58e826500e2 0x89409889e10512) (w 0x25ec0f58319062e 0x379407785450b4e 0x26c007816b0872 0x354458e40ef8826)))) (q (q (q (w 0x183417e82910632 0x5ac21c8de501de 0x206404d800f0826 0x3be23f8b408137) (w 0x5241198ddf0bd5 0x104e513829085fb 0x10ee07f84111e39 0x67c4d58bad0b36)) (q (w 0x289435786950a6e 0x39044014493955e 0xbcc0d1849289e3 0x20443f58813062a) (w 0x4c440b88030c2e 0x195418a41a389e2 0x203c09881a3062b 0x68e40c880300c6))) (q (q (w 0x1846ac896d1975 0x165619c8a788927 0xc9c015849b06a5 0x1a1c37b83cf0ac6) (w 0x5142f485e70ac2 0x13d427b85af029e 0x7fc04c8243020a 0x19940ef81f503f2)) (q (w 0x23bc66289ab1c3e 0x204c3db82f3033e 0x1e5c3d587eb0fa6 0x1abc34a894d1162) (w 0x1084672402b8c2e 0x124c09b802a8487 0xc542a288170272 0xce41f9857a8057))))))) (q (q (q (q (q (q (w 0xd4e2748dbe862b 0x68c007802b09e1 0x18c1f188030136 0xc92015c8191006) (w 0x195427c84fb1a16 0x52415d89f68347 0xac72388028927 0xae401806307c6)) (q (w 0xdac1b685951011 0xbcc69784e90d26 0x1fac409880d033e 0x381c04485ea89e3) (w 0xaf414181ef027a 0x161c0788d79038e 0xaf611384931326 0x375c09e80670019))) (q (q (w 0x3a2c15a81691c32 0x16840a681eb03de 0x124c4c982bd0b7e 0x26c007802b044e) (w 0x381c12189cc857b 0x170c0b482830f82 0x195c2c380f11af2 0x4dc11384931326)) (q (w 0xb8415788188487 0x195466d814d1afa 0x89c24982bd0486 0xabe007809b0056) (w 0xc94203842119cd 0xa0c70385eb1206 0x71c2e18d7903de 0x195c2c384ab042e)))) (q (q (q (w 0xaec0f142bd844e 0x16fc78c814c880f 0xabc098812d057a 0x89c00784071326) (w 0x184a157c09b0056 0x240c19284231dae 0xa0c13f8ce30bd6 0xaec25585c31af2)) (q (w 0x19443c785410b0e 0x89c0ea800f055e 0x1da157c09b0056 0xaf66d38a531926) (w 0x1dc255c42f17a9 0x22415e85a3001a 0x3aac15a8d250bd2 0x7ac0f88d510872))) (q (q (w 0xac11382af02d6 0x203a007c00f0136 0x23c4409402b8272 0xabe58f8ada8137) (w 0x139c567892d0a2d 0x34bc40642bd820e 0x159450c86aa8af7 0x168e0b08d508b2b)) (q (w 0x326a2d9c2511c31 0x22843c287e70aca 0x84c45884991136 0x1a1e07189628c3f) (w 0x2112354c3d5197d 0x1aae41f88431a9a 0x1f943f08d4d0fcd 0x393a35bc6ab055a))))) (q (q (q (q (w 0x1b1642187e505d2 0x1ade28e86b70c3d 0x22843f185b10375 0x18d43198499091e) (w 0x187c35b87670f2e 0x268a0ddc51d1162 0x7bc5ce83c9039a 0x187e0d6838300e2)) (q (w 0x1f5c17486170a1d 0x1adc24c8ce10fce 0x6ee00781bb0caa 0x20ec3ee82ad1e6d) (w 0x1b1432984e510ce 0x3c4588a850dc6 0x2f045ec41bb8376 0x1b8c17b86f9168a))) (q (q (w 0x1f5c71d88b1133e 0x123c24a88a1113a 0x147400781bb0932 0xbd4631889e8377) (w 0x1ade5428e531552 0x2e407e46c58ad6 0x11e45c287588173 0x211441c861701c2)) (q (w 0xa1a36ac48708fe 0x185c2fe8639029e 0x20fc4228565130a 0xa9c0df88f4850f) (w 0x239457286350556 0x123c45887670dc6 0x19920dfc205092a 0xba45a286170ba2)))) (q (q (q (w 0xb9444f463590fe 0x1bdc37c814517b2 0xf7c31a88cd0882 0x1e5c15582a707b6) (w 0x22c41098753150a 0x227a1edc00f0d56 0x18dc332856d037a 0x1e5c15384ef09d6)) (q (w 0x22c41098e1f0f0a 0xba44448de910fa 0x6f61ed800f0d56 0x230a109c63316fd) (w 0xba4105866709de 0x2f041098b4516e6 0x1e5c3718495091e 0x2b45c543db9162))) (q (q (w 0xf6c14346358522 0x1eac3c289d50e96 0xc9c20888b1155e 0x38423f847908f6) (w 0x6ec00784871016 0x143c4354287837a 0xba446388830caa 0x210c43e8de91112)) (q (w 0xc9c31a814f050e 0x202c070847908f6 0x3c0de847f090e 0x1a46e341bd8376) (w 0x16c40bf8e84850f 0x21041588f371c76 0x2f0446142b1907e 0x13ac1ef82110416)))))) (q (q (q (q (q (w 0x1d4c5a286e309de 0x194415888b1150a 0x6ec0de80ed04e6 0xac60de87d1001e) (w 0x257c0ad81090d05 0x1ca417b89850992 0x1394473899f118a 0x20ec2b28e3b0066)) (q (w 0x200c0df883f001a 0x10445f58495091e 0x11e4215847b064e 0x11fc243880b01c2) (w 0x3c0dd81bd0562 0x20dc1e78c588213 0x2a243b28b0d06d6 0x20ec420856509ca))) (q (q (w 0x2f645c741bf907e 0xbdc0a786f9051e 0xbde5e08565130a 0x21ec17484e51479) (w 0x1e5c3a582f710ce 0x22c43d586e30ece 0x11ec1938495091e 0x121c40580e108fe)) (q (w 0x424328800d037e 0x11e4215841117d6 0x11fc243880b01c2 0x3c0dd81bd0562) (w 0x19a42c8854a8213 0x143c3cb874b0c62 0x220c54488b10f56 0x21ac17484e50ca2)))) (q (q (q (w 0xc9c084884310fa 0x11e423d84110856 0x11fc243880b01c2 0x3c0dd81bd0562) (w 0x6ee35c830e8213 0x6f658982ad0fa5 0x202a0dfc06917cd 0xac623f848708f2)) (q (w 0x53217bc3790759 0xb942b643db9b76 0xab47278c61138e 0x20622c8c8b10dc6) (w 0x13945d541098212 0x22c43cb8b4505d2 0x2a1407784c88d57 0xb4a077c8e70e52))) (q (q (w 0x2bc0b0826b01ee 0x10bc2d98beb0522 0x2d6207bc0e304a2 0x276c30942d388fe) (w 0x1bde3cd89ac8d73 0x10d419084431b25 0x17e1f4805e8e03 0x1f5a387c06718d1)) (q (w 0x3ac236ac4990daa 0xe543d2473b882e 0x231c420478189ca 0x1b123c7c83f108a) (w 0x2a0c5e086370556 0x1b8c3d588a70c2e 0x121c37e46c59162 0x20223cdc80b0f33))))) (q (q (q (q (w 0x384454b47a996ee 0x1e6c3dac6fd0932 0x1c044e647c18016 0x1ed600587b48e03) (w 0x231c3d4832712e5 0x7ca3e8c813102e 0x1ea40a780711c3a 0x239c38e88170fa2)) (q (w 0x121c3a98811079e 0x16443e947a99016 0x13840708811100e 0x1fe2270ca8509c6) (w 0x4943fd87ff118e 0xa4c145825504ca 0x1e3c44f831105c2 0x7bc021832703ea))) (q (q (w 0x38740a783c90796 0x13843808b8b00e2 0x1d4c26f84e7079e 0x1b8c3d4800b150a) (w 0x261c2a840439162 0x53c40887ab0e96 0x384423d8b8b064e 0x2c021847f0932)) (q (w 0x10e3e0800f0f52 0x99640584871565 0x1c41e485e10b59 0x1cd2270c1ad0706) (w 0x12643eb87e705d2 0x138438080e10dfa 0x150c3e0804304ca 0x10e0058109001e)))) (q (q (q (w 0x99640487651025 0x3844158860f0eb1 0x1bf4021879b0932 0x9941b58c5889c7) (w 0x384415884111512 0x139424c87a5079e 0x138c3cc880b0dfa 0x168a021c0430ca2)) (q (w 0x37e415844e38446 0x12644058e1108f6 0x164637e847f090e 0x9443ca86b917d5) (w 0x10c3cd800d0b66 0x16422d1c5910a82 0x29522c8c5a30ca2 0x2b1c1e2831f073a))) (q (q (w 0x1b8c5bf878e8b47 0x22c43cb87808bc3 0x1254247854f0c62 0x20fa39ac7ab0e96) (w 0x17842c7873516fe 0x173400788b10dc6 0x38c23f847b064e 0x38640a781090526)) (q (w 0x1bf415880ad0c6a 0x10c3cd800d01c6 0x1e6c07b800c8bc3 0x3c02185910bc2) (w 0x12547524043901a 0x1b145a28bc11c3e 0x3de45886e305d2 0x219c007883b1006)))))))) (q (q (q (q (q (q (q (w 0x1bec01b459190da 0x2f040fe8c630d6e 0x22e45428b4509d6 0x1c7445886e3090e) (w 0x153a01bc5ef11ce 0x17862b688c30692 0x178410481270f85 0x1bee0fa8d51029e)) (q (w 0x1f7437d88db0019 0xc3472782930556 0x268427784eb1782 0x22e45a286e30e96) (w 0x147445887ab150a 0x121c01b880305d2 0xde433883b1016 0x7f45ed81d70bc1))) (q (q (w 0x2f04275830d03ee 0x22c437182e9168a 0x1abc34a87ab0e96 0x9cc54288b90726) (w 0x219c2f7800f1076 0x18cc55486668727 0x2d145e0830d18c6 0x22c43cb86e305d2)) (q (w 0x200c1c984eb892a 0x2eb21c9c00f1076 0x178641f88410a6e 0x119442d86c510c1) (w 0x1b165bc8cf28c67 0x1bee31b8b750cc9 0x165a39ac6171559 0x67c1e785631466)))) (q (q (q (w 0x210445c86370a6e 0x1de451286550daa 0x185c3d58aaf0f0a 0x200c41f88451162) (w 0x393c32f88b48dab 0x22c43718a85055a 0x3de07b87e68f03 0x18cc07087810fc2)) (q (w 0x10443ca8a970196 0x239c38e880309ba 0x1ada319ca8509be 0x271c39882ab068e) (w 0x18cc5e08bed0ac6 0x42436a88b9079e 0x10c32a88b10dc6 0x226a319c00f1006))) (q (q (w 0x1a1c54b80e101ee 0x11fc24384991016 0x3c40186d50c66 0x3de02181090a3a) (w 0x10442b18bed09b9 0x137c1e78bad0c6e 0x2a1445c85370f0a 0x20fc32a88411162)) (q (w 0x19542f046338c2e 0x1f5c07082b10822 0x18cc24384991016 0x1b122f0c8450c2e) (w 0x6d46bc86c7078a 0x161c2f485eb0df6 0x2d1418681f50556 0xf3c3cb86e305d2))))) (q (q (q (q (w 0x18ce45887851172 0x394c2cc819d0d15 0x196c30b8347110a 0x271c31b87310556) (w 0x18cc1b58bed0ac6 0x1e1451283cf1782 0x2abc54288b90dc6 0x2b457043479162)) (q (w 0x19541a385e08c67 0x3c084804301ee 0x7d42d78992868f 0x84c1748b450cca) (w 0x22c43cb86e309c6 0x202c23f8687001a 0x3dc2f08347090e 0x3de00781090086))) (q (q (w 0x3da109c795152d 0xf12021c0430ca6 0x384438040f793fa 0x178627987ee868f) (w 0x2bac0cf8ab10ff5 0x196e54285e105d2 0x22e45b083cf1491 0x44432d88030e1e)) (q (w 0x1bea32dc0ff0096 0x5fc0db824b0c2e 0x2bac186825b03ea 0xf3c17486d9113e) (w 0x1b8c3c287970bc2 0x43c4588a851172 0x9cc32d800d0126 0x29043f7424b81fe)))) (q (q (q (w 0x50212dc4eb1082 0x3fc12d88030e1e 0x444007804b0a3a 0x121c4058687001a) (w 0x3c32b824b08fe 0x1642125c0430212 0xfac243880b0f6a 0x96c270834684b7)) (q (w 0xfac24384991016 0x42412585430016 0xac4055800c84b7 0x10c12d83eb1376) (w 0x1a12125c24b0caa 0xda026c04d008a 0x3c40584870dfa 0x1bf41c940378496))) (q (q (w 0x1394077425b8496 0x10c07f8e1101df 0x12641258393006e 0x292475f425b84b6) (w 0x2a1439983cf1d9a 0x20ea158c8b11172 0x3c70880ef168a 0x7bc0fa82b10932)) (q (w 0x34022804b0e1e 0x96c01b804301fe 0x1ae470c40ef8212 0x2a40558beb04b7) (w 0x92c021803701de 0x194412586530a82 0x145c40440378496 0xfdc0df40439026)))))) (q (q (q (q (q (w 0x3be20c89488157 0x31da0dfc3f71cc9 0x194c32a8b8b003e 0x2e62125c009000e) (w 0x92a158c053094a 0x19ac486424b82d2 0x255453688ec868f 0x16c418786e50dd2)) (q (w 0x261c102866b05f2 0x20443f58813102a 0xfae3298b8a8727 0xa4436b823f1d51) (w 0x6ec187814f0dc6 0x296a20cc19f0cd6 0x388c73b44eb86ee 0x1a422c8c053057e))) (q (q (w 0x205429987b7079e 0x201c1c984fd025e 0x296c40988030b22 0x374c565439380a6) (w 0x92c73e8a5b0726 0x19543298053127e 0x194c32a854515ce 0x343404e4393927e)) (q (w 0x108419b832509f6 0xac423c8dfb08f6 0x14c1c980e5094a 0x203219bc9770563) (w 0x11ec19d83939c6e 0xac419b80e5094a 0x92416f42b180a6 0xbbc175892f1572)))) (q (q (q (w 0x23bc4f8836f0d76 0x1a340cf85371462 0x4ac65a87d285df 0x3743e9433780a6) (w 0x20641028419196a 0x1cc220cc2e70562 0x14c56583f30666 0x106419b87ea8b23)) (q (w 0x20442c88815040a 0x204c1588819127e 0x194c32a854515ce 0x200c49f88071016) (w 0x1fac1798968866f 0x4c440b86551026 0xac440c88151022 0x200c158859100a6))) (q (q (w 0x194c49f83370caa 0x1954329854515ce 0x7c1f54337927e 0x92c00483370042) (w 0x116422d84d4866f 0x10661bb8ac087d7 0x106222cca5700a5 0x11ec029845907ce)) (q (w 0x106619b80e50676 0x2daa22dc1691cb9 0x295c55f847b0842 0x6f440a44d580a6) (w 0x14c253847f037b 0x201c09c818a8b23 0x2afa2c8c0530b22 0x206407285911e52))))) (q (q (q (q (w 0x35ac40188110562 0xcdc07280090832 0x385c48344198ca6 0x19ac40a88131006) (w 0x204c4e981028b23 0x2d1c403465b902e 0x1ade0048d6a8d1b 0x39452c84d71595)) (q (w 0x196a35cc053066e 0x77411f86bb13aa 0x4e418c8cbb0516 0x15b2362c1f500a6) (w 0x18ec31e861d0332 0x1b9c45688a703b2 0x201c15683110dc6 0x170c0a682590d8a))) (q (q (w 0x338c47f8a5503ea 0x19ac5c5814f02ca 0xc7c40888190012 0x194c23f83f90716) (w 0x343425387d30562 0x39426a84fb0646 0x1ae4401833700a6 0x15820ecc24b0832)) (q (w 0x2c9419f842b0a8a 0x76619b81d902de 0x762125c2e9068d 0xc464bb81d98caa) (w 0x2afc23d842316d5 0x164219bc05314ae 0x206414782930272 0x11ec23f88110562)))) (q (q (q (w 0x14c18880e50676 0xd1c0108c66868f 0x39419d847b14b2 0x6f440343478622) (w 0xac440c8803068e 0x11fc0298c4f1022 0xc44072833b08f6 0x6f40398c66837b)) (q (w 0x39419d8a5908f6 0x6f60ec83930622 0x6f21a3c0091315 0xd1c1c941bd8ca2) (w 0x3940ec81bd0833 0xcec2d141bd8622 0xcdc1fc83930677 0x764158805301ca))) (q (q (w 0x76420c81bd0622 0x1064328831101ca 0x6f618880e503b2 0x18442af8d1d0519) (w 0x182c2b042b194a6 0x2e6419f849d086a 0xc440de816f164a 0x6f6029800903b2)) (q (w 0x11c40ecc1170789 0xf2a188c053093a 0x11cc0ec43378092 0x2d1a0ecc0530846) (w 0xaa220cc565055a 0x135640180530262 0x766239833703b1 0x4ea154c2a91005))))))) (q (q (q (q (q (q (w 0x45c0ec456d98be 0x295a0ecc0530846 0x4ea30ec47111ee 0xe4c038806909aa) (w 0xa140f982a88d73 0x454286844f0c26 0x14cc1978c5f0d72 0x14c70e861d08ea)) (q (w 0x340ec865101c2 0xaa61c981bd01c6 0x18764ae894f0299 0x1872313c24f0c4d) (w 0x106235cc4d5132e 0x188c56b44198cd6 0x7bc0b08a9c8d8b 0x10640fa87b91aa2))) (q (q (w 0x1b1440c86b9100e 0x295c23a83c10c4e 0xfd41f683e7022e 0x15040ec82a9079e) (w 0x3440a87d30ca2 0x38c07088110726 0x194c4bb81bd00a6 0xaa626a881483b3)) (q (w 0xf9c08b84231485 0x129424e862c8c4f 0x10bc5f585b30c26 0x316235cc05304a2) (w 0x183c192875906f6 0xab42c846d58846 0x1c403482a9100e 0xdec40c87d30792)))) (q (q (q (w 0x290c23f84a5094e 0x1ae400686d508f2 0x204431386510a82 0x14c0ec8a45037a) (w 0x194c1c9865312ee 0x205c4d3881483b3 0x16c43b642a99022 0x1e1422f86968b23)) (q (w 0x274c1f588af117a 0x20642b28817130e 0x6f400643eb9026 0x29146778a4288bf) (w 0xc9c2088ad08d2f 0x229c56f8ac50c6e 0x1e5c3ce8893135e 0x1b562b285370cd6))) (q (q (w 0x104456246d996a6 0x1c3e2108acc8df7 0x185c3a6476d813a 0x14c23f84a51032) (w 0x1b6630b86d88e9b 0x19ac33189191589 0xa4c09c80cc8f03 0x229c6828639100e)) (q (w 0x1e7c3ce8893133e 0x14c33586630f2e 0x2f423ccc56503b2 0x1bec23a479b8946) (w 0x20541f5880a8df7 0xfae32a81d91022 0xa44149814f1175 0x11400680a90516))))) (q (q (q (q (w 0xf14193846d09ba 0x295c1bb83c90622 0x11fc0de80530cd6 0x1bbe37788bc8f3f) (w 0x127408b85650f3d 0x128c525881900a6 0x232431d479f80a6 0xa2c1488293029e)) (q (w 0x3034022800d0152 0xf14188832708da 0x19ac52b83770792 0x45c23f81bd00a6) (w 0x37a444485371496 0x19543cf888b1106 0x1e7e02984a3093a 0x2a442a87890515))) (q (q (w 0x3034022800d021e 0xf241e2831108da 0x14c3358a5706ee 0x185c23f8655037a) (w 0x292c08b81d910fe 0x1274251879f1102 0x1e261f581d900a6 0x200a3cfc1ef1005)) (q (w 0x7cc3ff86951356 0x17540a785370ee6 0x19ac2d8890511aa 0x81c3cf47a98aca) (w 0x1ea4409479f83ea 0x44402588150caa 0xf0426e80ff08be 0x108423a8327077a)))) (q (q (q (w 0xf3c1f5868703b2 0x45c3c480530a66 0x117e3c480530a66 0x134423a832f0649) (w 0x14c3d4c4fb09f2 0x1d1c64788028f6b 0x12c400879f14f6 0x137409883c101fe)) (q (w 0x1a44210884708ea 0x45c2d885370702 0x221c446800d0f9e 0x117c1e783f51116) (w 0x6f402987b50a66 0x1e24343865503b2 0x1e7c4f2445f87d6 0xf04088804b10aa))) (q (q (w 0x1f1c210847509ba 0x14cc1e783f5022e 0x195443d80530cd6 0x343d4838110fa) (w 0x1e24343845f1102 0xfac0ec81bd00a6 0x24ac17987f088bf 0x10441d8836b09ba)) (q (w 0x11fc3a688bd134e 0x1bea1d8c6170a6e 0x23543b38327135e 0xec429983cf0baa) (w 0x16c436a84df0cca 0x159429b86170db2 0x205440988171032 0x19ac1f5845f1022)))))) (q (q (q (q (q (w 0x19540ec81bd00a6 0x201c34887b68763 0x29bc31488fb057e 0xf3c1fa83ed022e) (w 0x39f44098a5b0a66 0x19540ec8053102a 0x24a409d43eb8762 0x3841de82bf09ba)) (q (w 0x18a423c847511f6 0xfb408b8ad70842 0x129456c868707ea 0x7640de805307d6) (w 0x35fc53043eb8762 0x117e029811714b6 0x117c2528b7108e9 0x13ec27c84d109a6))) (q (q (w 0x7640de805307d6 0x13446a543eb8762 0x2ea4530853308bf 0x24fc65e876d0642) (w 0x76402983b107d6 0x23dc6a2847c8763 0xfae1c98977037a 0x11b45628bf31025)) (q (w 0x11f61c989770822 0x53415d8941100d 0xa4c0de80750b82 0x2c4c40146d58016) (w 0x1b5409c8d27100e 0xa4c1308b8b0792 0x204c147829106f2 0x22f44c28537029e)))) (q (q (q (w 0x11f41f5832708e2 0x18dc3c28893135e 0x127452b81170c2e 0x150c029866b08fe) (w 0x159440b839312ee 0x229c56143eb9022 0x52c0a3876b0b72 0x2e742d785cb0baa)) (q (w 0xe0c30f83cd1146 0x15940de866b0cae 0xf9c1fa83cf1022 0xe4c40a83eb0a66) (w 0xec440b861700a6 0x1154562447d83b2 0x2a5a22ac66b0b62 0x204c30f847d08e6))) (q (q (w 0x1044212800d08aa 0xf3c408856512ee 0x20541f58533022e 0x185c0de80530726) (w 0x11560ec83b1102e 0x229c0988ac30199 0x1d9c3b588071126 0x200c70b85db0832)) (q (w 0x159433586570c3e 0x14cc1fa83cf1022 0x205c30b80530726 0x1f4c0de80e3001a) (w 0xfac22a847901c2 0xec44bb81d9102a 0xfae2968052819b 0x2b7431a81e71739))))) (q (q (q (q (w 0xf2419280e30f2a 0x14c3ba84451542 0x200c2d7879883cf 0x38741c1861f173a) (w 0x79c23c80e3001a 0x204c1f5861718be 0x6f406684df0db2 0x205440b80530f36)) (q (w 0xec44bb88110726 0x325c5eb441983b2 0x385c2ed876912aa 0x38c006861f1006) (w 0x45c222850308f2 0xfac20c83cf07ea 0x33426f86d91026 0x2054408866b0aca))) (q (q (w 0x7644bb8393102e 0x3360de83b100a6 0x1ba420cc6f31739 0x1ee40a688e50356) (w 0xafc1608803100e 0x195c47d861f0526 0xf3c31488150cd6 0x2b6423a83bd07ea)) (q (w 0x11e4071800d089e 0x1e6c56b809d088e 0x206425281d90726 0xec44bb8053019a) (w 0x2ea420440cd837a 0x37d473884768357 0x14c1f98a8714b6 0x32bc6ea81d992ee)))) (q (q (q (w 0x25dc543865515f6 0x33402983f3037a 0x29541d3873c8763 0x228a204c5a3065e) (w 0x161a22ac5e9010e 0x11de3ac829103ca 0x3034022800d0152 0xc4452a846d0b86)) (q (w 0x1cc427d8a790792 0x6f425284a30e7a 0xec4066805307e6 0x2fe4192447d8caa) (w 0x28e427d84f909a6 0xec4066805308fa 0x93c249814c88fb 0xbf615d82fc8a07))) (q (q (w 0x140e3ac85030cad 0x342b786b905f9 0x4c42818071044e 0xf242de85410b86) (w 0x128c52a839d0622 0x14c52b84a507e6 0xec40de847d019a 0x1a4092813a8a07)) (q (w 0x3417f80c71492 0x172e0de8251049e 0x205c30b8a5d0205 0xab4335823f0b96) (w 0x140c23b87d3100e 0xeac40983c90622 0x16f42e183a7073a 0x128c52b881914aa))))))))) (q (q (q (q (q (q (q (w 0x11fc25284a7093a 0xec4066805307e6 0x162188c1bd1022 0x34034814d045e) (w 0x38400e82b90276 0x11e43258d8101c6 0x2b1c2868445089e 0x2a6c2c08c5f0b06)) (q (w 0x14c1f981bd1472 0x166161809e803b 0x2c0431086050975 0x21c01780590276) (w 0x2ed456e83c90bd2 0x160462f801d0646 0xfcc2048a9b0b06 0x28e423e81bd0762))) (q (q (w 0x7602980cd0622 0x2744353841b0d59 0x17f40cc815b02a6 0x25344d781db03ba) (w 0x185c33187a30f2e 0xc6c40c823f03ea 0xad475b8d810512 0x14340a6844f04b2)) (q (w 0x16f42df806102e6 0xf2440182fd0b5e 0xe0c270813b0b5a 0x3401980ab1c3a) (w 0x79c23c80e301c2 0x150c3cd881718be 0x28e426f801d0ca2 0x115c23e88110622)))) (q (q (q (w 0x6f428e866b0762 0x33402983f3075e 0x275a019c93f003b 0x794028409f81c6) (w 0x2a5c5c5858703c2 0x2ae1be8d4908de 0x20240fa82ef0fd5 0x4e42498cbb0ade)) (q (w 0x204c4088053019a 0x741c98653102e 0x666614881682b7 0x201c121815b1005) (w 0x2ac07f81110332 0x295c23f8819019a 0x1f4c0de809f001a 0xe4c3298053094e))) (q (q (w 0x170c1d58033003a 0x128c52b8a550b7a 0x14c0668ad90a66 0x352c54d40ab8066) (w 0x13ec52b865509a2 0x14c06683930156 0x1c3a055c033003a 0x741c989cf14ae)) (q (w 0x2ac1fc83ff0066 0x166200ec053019a 0x67c4e982f3137a 0xce33588170fd6) (w 0x201c40b8c290fa5 0x379401988028157 0xdac0558f2f0262 0x3a422180a309ba))))) (q (q (q (q (w 0x6f402980f5097e 0x16c440c847f12ee 0x24fc60d8331102a 0x3ec31940cd803a) (w 0x3ee2218433097e 0x56e1c08a4909b9 0xcc25881310155 0x24fc029836b06ee)) (q (w 0xce40c847f12ee 0x14c09c81350155 0x1d401983c883cf 0x20640f3893f1006) (w 0x64c6f2403388fe 0x3ec0ad803313c2 0x306c2d88331019a 0x195432985451026))) (q (q (w 0x24fc00e8815037a 0x336029853312ee 0x200c10282e90615 0xafc0a7816b100e) (w 0x2b431982910526 0x1843358433014e 0x8be00e89770ca6 0x201c47282051279)) (q (w 0x5ac14982bf1006 0x2a4148828b029e 0x56c26e800d0146 0x18425781bd045e) (w 0x14cc52d83770792 0x24fc00e897700a6 0x14c6168815019a 0x33600e893f12ee)))) (q (q (q (w 0x2ac116831907b5 0x2fb42f484b10aae 0xcc1e485af06ee 0x79c409889500ea) (w 0x151439b881908fe 0x15e407d815b001a 0x33451c86530caa 0x24fc4bb801d00a6)) (q (w 0x89c0554033837a 0x5340f58dbb056e 0xcc0b589830366 0x3ec39b815b001a) (w 0x195432985790a8a 0x11fc4bb801d037a 0x14c066893f1472 0x10cc0ad40339032))) (q (q (w 0x151448880750016 0xf2404386530157 0x296c63e839d0bd6 0xcc57f8577095e) (w 0x24fc4bb81bd1472 0xce02980cd003a 0x342c1988e710a3d 0xcc27d84f9064a)) (q (w 0x14c49f8977019a 0x305c0064033803a 0x3458e8b22819b 0x21c18a40fb8a8a) (w 0x233c529816b1e22 0x295c1bb8bf301f6 0x12406684a50946 0x14c49a83390796)))))) (q (q (q (q (q (w 0x3ee019801d037a 0x1514797818b1df1 0x7402981390ca6 0x250440b41e781f6) (w 0x79c40382ad0ca6 0x129c3e9847f1032 0x195401980530a66 0xcd4268847483cf)) (q (w 0x13ec27c8a57064a 0xcc00e805303ce 0x15f4447817c83cf 0x13ec27c8325066a) (w 0x14c0f384a515b2 0x3ec1c98033003a 0x17a41d5805083cf 0x7740ef81f5032e))) (q (q (w 0x158c31b8791129a 0x19ac6a4846d0ab2 0xdf423f8ad91032 0x14c019853314ae) (w 0x3ec1c981e7003a 0x255464b8664845f 0x17ac0fa81dd0d76 0x34241d685570b5e)) (q (w 0x32ec11784d9007e 0x53c0b5880300f2 0x19ac005837d1716 0x19542a288170c2e) (w 0x20640cc88070272 0x295c25387d308fe 0xcc1c98ad90a66 0x14c0f3801d01f6)))) (q (q (q (w 0xc645b784dc807f 0x8be21685eb17da 0x93418c8e0f0299 0x8bc2ab8291051e) (w 0xfc006842d1a12 0x11fc40c8199100e 0x14cc52b84a70fa6 0x1cdc0198ad9037a)) (q (w 0xe4c02986550a8a 0xfe0f3801d01f6 0x32ec0cf894d03bd 0x66631b88030f22) (w 0x15842b1814f02d6 0x4e401f84710ab2 0x151459e88070262 0x11fc33586551026))) (q (q (w 0x14cc30b84a70fa6 0x2b6440c8393003a 0x3ec40b803300a6 0x68c07d83930ca6) (w 0x14c07d81e70726 0x4745eb4033803a 0x1a64179807f1356 0x1fac3db892f12aa)) (q (w 0x7d40ef86bb0d82 0x3ba44d98d59033e 0x5ac14185571006 0x204c23a83cf029e) (w 0x4ec37888190caa 0xc94210847901c2 0x295c202839307fe 0xfcc00e893f07f2))))) (q (q (q (q (w 0x3c7201fc03300a6 0x1c0c4d583b501fe 0x1fe3c887850d2a 0x3bc41498f070635) (w 0x356440487eb00fe 0x158c2f18d511006 0x4ec378803f0ab6 0x3420283cf0cd6)) (q (w 0x11e407084f90d0e 0xc942108475064e 0x6f41fc8a5707fe 0x15144098817127e) (w 0xfcc1c9801d0caa 0x242a01fc03300a6 0x13c4bd88031ab2 0x204c40384dd0092))) (q (q (w 0xfc32a81310222 0x1a1c0068421003a 0xc9427c893f14ae 0xe4c0de83f907fe) (w 0x14c1f984050f6e 0xfcc1c986530066 0x192a01fc03300a6 0x34c418c8d2d132a)) (q (w 0x5ac4888d51080e 0x62c3488803100e 0x20541e7801d0f6e 0x19542a28813007e) (w 0xcc2988687001a 0x6f41c9893f00a6 0x8140cf81ba80ff 0x19ac0a7816b1006)))) (q (q (q (w 0x204c01f8815003a 0x359a07dc3930caa 0x35442b18803040a 0x201c17480fb0ab6) (w 0xf3c00e8139011e 0x1a1c006803f102a 0x24fc02980330a62 0x201a07dc1bd0726)) (q (w 0x3ec03f411d8262 0x194c1c986550a8a 0x108408b407f8726 0x2c42528afd01f7) (w 0xcc02986550a8a 0x6ee03f801d007e 0x2bf40588f0d0c95 0x77458b85da83cf))) (q (q (w 0x1dfc3bd894d133e 0xcc1e7801d0cd6 0x158c149868c845f 0x2064323864b1b02) (w 0x385c11785f90c2e 0x291c63880611006 0x79c29a85450b4a 0x3cc4066847b0822)) (q (w 0x205440b8a5715fa 0x6f433583390376 0xfd400e803f079e 0x14c019807f07ce) (w 0x79e471868e8377 0x200c0a78e17033e 0x12c074897b1716 0xf3c00e81bd0016))))))) (q (q (q (q (q (q (w 0xcc029807f07ea 0x201a117c03f102a 0x1141174243974e 0x25dc03f838109ba) (w 0x13740548d2c845f 0x16640a7836b0b1a 0x16c400e803f03ce 0xf3c34787670eae)) (q (w 0x3cbc117800d0066 0x1dcc3768243026e 0x6f470b819f0d1e 0x1fc1fa83cf003a) (w 0x20544bb803300a6 0x12c26e40a9807e 0xf041de897b18ee 0x2a4401816b0ac2))) (q (q (w 0x25dc00e807f0066 0x90a054c5451026 0x53c37686351556 0x67c34781e70ee6) (w 0xfd41e781bd1c2e 0x45c213803f102a 0x25dc03f80530066 0x3cc7348de483cf)) (q (w 0x1c431a8c2501d2 0x79c401816b1222 0x2a42138447001a 0x195408b88130a8a) (w 0x6f402981bb12ee 0x7403f803f0066 0x2bf44998cca807f 0x14c295801d182e)))) (q (q (q (w 0x24cc4bb40a98066 0x1fc01980530152 0x295c585403f807e 0x1fc1f3801d022e) (w 0x3a2401f80530066 0x64c768401d807e 0x27fc4d587ec8067 0x35243c880ff0d2a)) (q (w 0x67c2b1846d0c6e 0x19ac4018b891422 0x1c30b847f003a 0xfe029893f14ae) (w 0x199412382f30fd9 0x10444d7895513d6 0x18dc68487850f0e 0x35442d785631ae6))) (q (q (w 0xfc11385e90bd6 0x19ac003800b01ce 0x14c253847f003a 0x1fb201fc617127e) (w 0x137417980ff13fe 0x17a42d7839d0cca 0x1a544aa88ef03ea 0x18dc3c88787129a)) (q (w 0x2e2465d819f0ac6 0x4c400e866b1006 0x1f4c59e88070272 0x185c299847f094e) (w 0x14c49f8ad91032 0x7bc6bb85e880ff 0x295c216807f044e 0xfc09c800d00ee))))) (q (q (q (q (w 0x1f4c59e88070262 0x206430b847f094e 0x14c299893f15b2 0x5b40cc403f9026) (w 0x15642b08563029e 0x1fe49f866b067e 0x4e403f8303007d 0x129c3e98b3d100e)) (q (w 0x2064299847f0c2e 0x204c49f805315b2 0x1fe00e8804807f 0x1fac01f82f30839) (w 0x26bc4aa81031022 0x18ec09887850f0e 0x1f4c59e82a3100e 0x206423f84a70c2e))) (q (q (w 0x14c3358ad90a66 0x1fc1238813127e 0x2c05189de807f 0x64e3358c0e8153) (w 0x64c14f89131031 0x4dc079880705d2 0x11e406580a901ce 0x14c46868421157e)) (q (w 0xfe403f893f003a 0x273c52b870f00a6 0x24fc02983ff07f2 0x2a41cc84dc8327) (w 0x7423c8cf90146 0x2d442ea4199927e 0x1dec368899f04ee 0x19ac15189eb0efe)))) (q (q (q (w 0x340d381d28377 0x2b745b48b2b0632 0x32c53f864b074a 0x2d0c2fe86150356) (w 0x17543b3876b135e 0x6ec40c8c3f0ac6 0x200c0cc8411085a 0x4dc0c58d3d0fa6)) (q (w 0x24fc00e866b0272 0x16c41e7807f048e 0x14c44098193102a 0x205c32a8545007e) (w 0x10840cc418b80a6 0x1a443db83fb026a 0x14c298818b100e 0x20541e78813127e))) (q (q (w 0x19542a2803f0326 0x13043f5418b902e 0x17540c0820d0ace 0x267c3ae87970d1e) (w 0x10442ff877b135e 0x4e409b87b70332 0x1fc123866b0262 0x204c29b85b1079e)) (q (w 0x2b5a0ccc0530a62 0x1edc40c86150802 0xba434887cb1a8e 0x14c3358199100e) (w 0xf3c03f8247127e 0x204429b88150b62 0xfc0c9818b1026 0xfe40b86550a8a)))))) (q (q (q (q (q (w 0x201a0c5c5630ab9 0x19ac4db41938272 0x6ae4d885f88333 0xa7c3e98137100d) (w 0x1fc02981bb8546 0x74e1bb8a56837b 0x206c0f3c2270b0d 0x2cf43f6880714f6)) (q (w 0x1f544178537021e 0x195400e8831001a 0x1d2117c61701fe 0x27cc098813901e2) (w 0x26bc32d40f18526 0x2044078863b0f0a 0x19ac30b822f048e 0x205c40c865500a6))) (q (q (w 0x14c565815b09ba 0x170c236803f0792 0xf1452a873d0b5e 0x195401f81d3126a) (w 0x128c25384a508fe 0xa7c3ea40f180a6 0x201c1748b3d0332 0x74416881cd0636)) (q (w 0x66600e85af0b8a 0x4ec16881cb039d 0xeb4091808100b6 0x74c1e484dd14ae) (w 0x14c25384a5003a 0x185c0cc808182b6 0xfc07884a708fe 0x48e02984a50caa)))) (q (q (q (w 0x278c0ba8d791045 0xc9c07f8147039a 0x2b041e284dd0b8a 0x220444381d30102) (w 0x2c400e8123106a 0x19542a2803f01e2 0x20640b8053094a 0xfc04084d717e1)) (q (w 0x14c0dd845c8103 0x31e2078c01d100a 0x296c00e81d90aee 0x7d41c8412380a6) (w 0x158c2f885d70ede 0x156c03a84670cca 0x4e44cf871d0f2e 0x1b6c36e86d7029e))) (q (q (w 0x250c5038967100e 0x3fc08787eb05e6 0x19ac0ad84dd001a 0x74402824700a6) (w 0xf141938ac10792 0xf7471f410f8b62 0x1edc2eb85d5041a 0x201c2ad81390ac6)) (q (w 0x17f414e814f0c32 0x267c4ea83f104fa 0x1c7c38d87170da2 0x16c4087841108ce) (w 0x2f1c1e28815064e 0xf2406887d30246 0x3c440c84eb0972 0x204c4028817048e))))) (q (q (q (q (w 0x14c33580811016 0x19542a2803f003a 0x45c029408188fe 0x27a2087c053093a) (w 0x274c40c87d3048e 0x30f42588805102e 0x2041f3810f1016 0x20601f801d00a6)) (q (w 0x43e00e89390495 0x1f32091c0a309b9 0x43c44488850d22 0x200c09b88071476) (w 0x3fc05189c119f2 0x11d41e083bd09ba 0x108455f8afd08f2 0x28e432a801d022e))) (q (q (w 0xfc29983f5079e 0x156a087c0530102 0x1b6c0a7899f15d2 0x56e33582db12ce) (w 0x53c2ea8a6904f9 0xef42ac85610ac6 0x19ac0ad80ff09ba 0x18546a3415b879e)) (q (w 0x19ac4088a6f130e 0x205c40988150b62 0x191c3b58ae88333 0x10442138a291686) (w 0x344179819902b6 0x201c09881370fd6 0x91c07886911032 0x16c440288170f6e)))) (q (q (q (w 0x202c4098815022e 0xf3c1fa83ed021e 0x151404085331472 0x74029866b0caa) (w 0x3c440b403f807e 0x30742f440819016 0x294c79d8a93073a 0x91c08140f1926a)) (q (w 0x26bc0788811021f 0x1f4c151863b0f0a 0x28e423f84a7093a 0x25dc00e80530cd6) (w 0x206430b807f0726 0x151401f8813102e 0xe4c37782a882b7 0x204429b88150c2e))) (q (q (w 0x56c0588ea1102e 0x20641c9897700a6 0x56e2a2803f1026 0x229c2a682750205) (w 0x1d9c3b58893135e 0x20442b285370baa 0xfcc40a80b10b62 0x204c2a2815b079e)) (w 0xe4c4bb80530cd6 0x205c40c861700fe 0x103807e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,224851335921670),(7,1116998822741934174),(10,10847144907794660253719),(14,1499231),(21,12953198688),(25,1089998118584770729),(26,6125438744705404038538038238920710),(27,614087779472288341232139903070),(31,133055672705119),(33,12766200854575686836250),(38,8486466158036507517062),(41,1835103),(44,616559429491433382307091914888),(46,4219246331805963177450369021198472),(47,72845492303143909704466573),(49,7121267441558950232111),(60,113261375783055),(61,13577312604388663763017),(63,778294),(64,133055269249119),(66,114910240563337),(75,130305953980587),(77,1360215742003675150),(78,75264561576132710451806408),(79,69521315270132644193656966),(84,579422437386256546727319494803),(85,181107275920495060127087587652744062708840032183115910),(88,74962330121229603585056975),(89,85837127803408787347546131),(91,1666395641519816759),(92,65288783476244755810246792),(94,584378731421040985658298343599),(102,8523368657784717525126),(104,83568722632727),(119,34759827421229969580310534),(120,328071086316457620803732442052569251569846),(123,1085484072322023622),(125,8302021239699354034383),(129,1117025764200120415),(132,614090803521052000414520320094),(133,222657211752454),(135,13651113095330943262775),(137,10470252679),(138,8302030241398298624139),(139,123709286916303),(140,14631002247),(142,15100780608),(145,8117553796212874993811),(162,222104838832168),(175,74962256293718159898493070),(179,1040455771018895529),(190,1121529363693281496),(197,1040455772024938535),(200,1121528813870252208),(201,15100682304),(205,4169446089252350861326),(208,13872496542762679066649),(209,1085494518890602715),(210,32038452888361113923944458),(213,1445719259778662482),(222,8120950841),(223,1085487920612253835),(226,128654337220746),(241,1089972277175771305),(243,74962293200719306430996652),(265,73148498539319109830754438),(267,869295894897729693),(269,788225053955334286),(272,824254950418817166),(280,8892384612846214152361),(285,15771377752),(290,1396146123604934675),(297,101717040849042),(301,5030639288877022623496438497558675),(306,8634004038394227417170),(320,101716839293074),(323,8671005660219421368459),(332,1842038771873669164),(336,1040445877024596103),(343,8486331036855090684078),(344,330794342172799683370721218246018749218966),(345,36269877760486248263516184),(350,4169446099150908809245),(361,118211593576471),(378,224854490456104),(379,71335294317884045920936076),(384,12886450332),(385,1085496168560468137),(398,38690090848697360352673840),(409,1085481323139809415),(411,936862535571259531),(413,5030634339535196750064063037956231),(416,8560329705974331457736),(419,8929206034605582499975),(422,297140370178357800864238198831),(425,1711434386572533789),(427,995413729243398294),(429,316943783475977141976411267094),(432,8892123369431062618246),(435,1049431081818857606),(441,1080992568060379183),(442,32039633624114613744893962),(454,4722803383716654194714),(457,14631419999),(458,7707632597100673135379230344486984),(459,1630361895557636173),(468,64685206127272410331078795),(473,12322906976431257542726),(496,119310837670039),(497,12953296992),(501,14832836703),(503,1121528814205788361),(504,1396179110161997846),(515,1089977224978096297),(516,5030634339535196763576511657279695),(517,1080987069898670224),(518,1008923428546789520),(521,7969961814379671502983),(524,8620605982891111937036053570519088),(527,4722875442960160981071),(540,1040437629077020841),(541,990912320115400731),(542,96768767647783),(554,72846488431828590165876870),(556,119311441690719),(557,8634008572235994972295),(559,70428415490241984489775310),(560,132506990542897),(577,1824024375511933004),(581,73751411801024293963628692),(585,1085473625350676636),(591,96768164479022),(597,8966158069548157690003),(601,136903761952921),(603,8634125661978016186537),(615,66801232180508277658476742),(618,8634058117329386872927),(625,1085468127255666827),(629,9187491979034602627275),(630,1837521980522823709),(632,4888640140242206229620871224082479),(639,121510733349021),(640,75264524642039040674857025),(644,123160135155868),(645,436899197540114480),(647,63778184716348),(648,72846267097939996992471174),(649,1585333595798102089),(650,34760233285634986286137366),(651,12765628834750780792858),(652,517244485545700965753035444333808472956975),(653,15052975561944064507982),(655,1085481323207401670),(656,1040432681274703918),(660,1121523865061097589),(670,4206335084795594637352),(671,1094503917571063974),(694,68010047283621420145508496),(695,74962293200719305290121384),(697,36271648864101102147436584),(698,31435871654542306642878486),(701,14631010331),(707,74962293200719305290145964),(710,9150666051479267508390),(712,36574175489444980233535535),(713,63145347830451359732031829871780257818),(714,61149356163810470992452447970161074224),(721,614091105900292572028834799814),(729,1094492919300546707),(731,297140974715081595626671513649),(732,73148498417721920294600872),(733,33853944816841031007174696),(736,8670987641972487217325),(739,1080994218401956011),(745,316949224232501754411876884536),(752,864776896872423488),(758,616566986015765835073273209015),(762,940939013525417476617075908637),(772,16443400371),(782,7121253956603356496011),(783,8855495627750747005067),(784,75264524651099022461124785),(787,8966131047950527881366),(790,136355885252793),(793,116010826260627),(794,1089987120582672534),(816,828762948898070675),(822,28455207006),(829,544987236320862256),(833,213856219643910),(834,8486466158039661658246),(836,213308745809960),(837,224853617901608),(839,1657386792460615728),(840,508965587134193681),(841,28413151371721600210911258),(842,3547451),(843,8302003220902327795859),(845,3318039),(846,3186971),(847,3318043),(848,119861331779735),(849,113811198722191),(850,3547421),(852,100949475365906288218857486),(853,4722875442960161005633),(855,28992077918),(856,576949579437753854169768378502),(857,162181455118376),(858,3350823),(859,1089971726882881671),(863,20335034462),(865,316946806048744545341571121166),(866,616567590663134072626495529160),(867,136355079839911),(868,3383607),(869,544988887534764112),(870,16926990832651539952484374),(872,3547447),(873,19344916285881439817629720),(875,3383611),(876,532350791142016963281033093212),(879,113809252540462),(880,175926222979120),(886,3547457),(888,9187564043225643098295),(890,179773641162792),(891,4722789856972504424465),(892,224306009833544),(894,6510305368),(895,8966090515552203628697),(896,599232500292500697545736077446),(897,3383631),(898,2842959),(900,3481935),(901,3514703),(903,69521315274641193637101768),(904,23287824478),(905,1585329197751664719),(906,3383639),(908,316947410253454002462005059606),(910,3514711),(912,3383643),(913,3416411),(916,3514715),(918,5050894460773731803735194545209366),(919,100949254004974105169363023),(920,74962293200719307437859016),(922,316949224306288730706983714876),(924,616568195125877223662843969680),(925,111829881547431942942285874),(926,74962293200719307437867208),(927,75264229323044360253939868),(928,172629432877085),(933,3449191),(935,284758551638698843234070356047),(937,544988887534731344),(938,1121530463808970936),(939,3383659),(942,3481963),(944,1085494518957662409),(945,4722875441308947120175),(946,4722848418613416312911),(952,9187568539678377894089),(954,121510196502728),(955,972895730300936330),(956,3449203),(958,508965588073840688),(960,287236849716500806077986340946),(961,1085489020191482032),(965,8892326053408620945593),(967,4908922549542408554641803662852134),(969,6789226075725338370219),(973,8929237561452778873033),(976,16242204891),(978,576514084926357584),(979,576512432705716250),(981,28186771550),(982,1121528812594897041),(983,38689869442725882091987023),(984,38689795678261536532955184),(988,864786795631353905),(991,1080977169931051089),(1004,614080524773717556881762533468),(1038,14832836817),(1039,8264925050529462878257),(1040,1080959577744744497),(1044,9150593984536427307062),(1063,8486430115490425069607),(1096,113813011112078),(1097,3383655),(1098,7674777888649368436870),(1099,31435871654541756417302542),(1101,9150621011629736509529),(1103,576512433712496688),(1104,9150666047626010296409),(1106,932357836364963985),(1107,3449209),(1108,3088705),(1109,36574286196933771584536624),(1110,3383599),(1111,13872496542763753201752),(1112,27717009502),(1113,1360145914492403726),(1114,4722911482202540408888),(1115,986402131471908998),(1116,576514084926324816),(1117,316949223900487379383126261798),(1120,131951059804241),(1121,3099395317540793450536),(1122,3481959),(1123,38689869460746878073749542),(1128,972895730972352647),(1129,977397681265098894),(1132,116562259992721),(1134,954876934080757899),(1135,11142297321521979711530),(1138,1441214007528063023),(1139,28723642462),(1140,12987016787982040104977),(1141,968386083359498375),(1143,1360145914559586318),(1145,911162559004888571988586995760),(1148,1085481323408703627),(1149,75264561576132708304085172),(1150,208915330334773),(1151,132506722082992),(1156,36574175489444981777039408),(1159,1121528814205984944),(1160,1044962122311065775),(1163,486442092378849309),(1165,3514721),(1166,2892097),(1167,436899197003243568),(1168,22482518110),(1169,3449143),(1170,1121502422705299632),(1171,14630510679),(1174,2892123),(1175,3416379),(1176,4722888952109574275101),(1177,1013431426891784399),(1178,1040449725382910154),(1179,15703859243),(1180,12214755379),(1181,3481903),(1183,14362984543),(1184,544998782736539704),(1186,3449175),(1187,3088727),(1189,38689426680315922522431502),(1190,3547439),(1192,1040432131183337622),(1193,132505110650929),(1194,3416445),(1195,1121530462063755417),(1196,9150593972441799458873),(1197,128650578813027),(1198,106114953126063),(1202,1085473625686343855),(1203,2213857014314992615446),(1205,16644571265),(1207,1508763056686546982),(1208,16644833409),(1210,11179690730671198224406),(1211,14631485535),(1212,1044962120432017583),(1213,1040432130981970062),(1214,101167351906343),(1215,8929260079443331440723),(1216,51681408974877),(1217,8892344067255361183910),(1218,13208413754460270542886),(1219,133056611278947),(1220,8634085096041432768608),(1222,1085495067505434797),(1223,972895731307430035),(1224,8855450584058294812829),(1226,16443138194),(1227,869295345141883022),(1228,132505715417264),(1230,72543814295617704243101838),(1231,3481969),(1232,123159933321309),(1234,1080987070167130256),(1236,1040445877024571527),(1238,11806492703664302841873),(1239,3383667),(1241,1085496168627437740),(1242,8892384587557446713513),(1244,522468138672422968),(1247,98416425255046),(1249,70730204160228680669446282),(1250,14020102020550418202669),(1251,4722911475605470642232),(1252,38690090862210908685041720),(1253,4243021383169959215126),(1254,8486470663288824971398),(1255,132506252378321),(1256,1918659564040838266886),(1257,16643956851),(1258,3416435),(1260,111225640025575111036100625),(1262,38688541105998743982129169),(1264,1040432681274695830),(1267,936862532081139847),(1269,1666398390298755122),(1270,7933036814229268979851),(1271,3984978645766543630350),(1273,1116998270905163831),(1274,7121271973751182164124),(1276,1085473625417785500),(1277,1117021362126258219),(1278,132505379938511),(1280,11142297321521912561678),(1281,108202661326189092844003375),(1282,3121467),(1283,1414193508939915290),(1284,1035937327380496551),(1285,1058466322848465038),(1286,11806492734451232464944),(1288,8523413684433464967302),(1289,113643491664804369251631160),(1290,968391031765778567),(1291,67707557569739948162424879),(1293,105561236906039),(1294,1666395090623021111),(1295,103915594293390),(1296,96218677321870),(1297,896339318646771018263444185116),(1298,3416427),(1299,118761685573767),(1300,1103514963975757970),(1302,1085496166949920910),(1303,12953296920),(1306,108208048306936699987705926),(1307,15101075480),(1308,1085491220020134095),(1309,1080969473349263407),(1310,1711429987989159996),(1311,129205501902912),(1313,8302003222551797006486),(1314,1013428127551529110),(1315,1040449725315760270),(1318,105563585773629),(1319,7932924208295196156042),(1320,1630427866859126826),(1321,1040455773166624934),(1322,9150670557827942711496),(1323,123709622509772),(1325,136904298930380),(1327,69823804979453883109982342),(1328,1121529363693240532),(1329,123709890977992),(1330,113643749955257344492765209),(1331,8634112159971199967296),(1333,8633868956249298886791),(1335,9187577558973267247304),(1336,279805884750263087619675389990),(1337,1058442130840731787),(1338,1914089222441615402),(1339,1914056233065988110),(1340,1085491219147604166),(1343,9187577545776375971992),(1345,544998783139381304),(1346,576514084926357592),(1347,8486488679886492393677),(1349,127007620407462),(1350,1121520016703504534),(1351,1441222253865271325),(1352,175926222979101),(1353,70730683825120790760251596),(1354,130307833176236),(1355,73148498413213370851410054),(1356,1630365194696540234),(1357,1085496168627806416),(1359,8523206506205483950226),(1360,129206845071506),(1361,1040449725517127830),(1363,38689205310399632647012378),(1364,222657614946376),(1367,27918336094),(1368,576514084926324765),(1370,576524531226361948),(1371,15200693630821596889168),(1372,31131758528153741401669642),(1373,995365892903387224),(1374,8301818543626697916550),(1375,118761685926023),(1376,114363102478471),(1378,13651113095330943262802),(1379,8634058125577939419334),(1380,932356183674699911),(1381,1085491219147604103),(1382,8486475169637500305608),(1383,1585329197751697487),(1385,8486466158589753508040),(1387,75264635363109005894017224),(1388,1121520017039089872),(1389,8486331036855090659496),(1390,130307229155533),(1393,75264192600716640590872729),(1394,508958439301939247),(1395,1040455772629557383),(1397,576512433376804890),(1398,1121530463808970968),(1399,936862535235461255),(1400,8671005660219488985293),(1401,71032878418060948539039944),(1402,75264561576132708304060583),(1403,75264118786712700272099528),(1404,1121530461929537689),(1405,1085496168627699916),(1406,1040450275608510671),(1407,1121528814205984976),(1408,1121530462130938039),(1409,38689574254288856049901597),(1410,4722852923312555245597),(1411,9187573055923462799573),(1412,4722875446807511965744),(1414,508965588745044048),(1416,134706416558269),(1418,72846488431799447537066040),(1420,9187564044875917402320),(1421,968374535333232778),(1422,118209782145162),(1424,986402681496641678),(1426,1040449725516931207),(1427,9187573055923462873301),(1429,136902151184556),(1430,9150404786067171975228),(1431,114856845130852397012713521),(1432,113643749955257345633607705),(1433,4746653365566915466453483746058440),(1434,792729753094414482),(1435,1666466560019808338),(1436,1040450275608494287),(1437,4169455099202062680104),(1438,544999332492353561),(1439,13577312603838975057999),(1442,6308765744),(1444,1121523865061171383),(1446,118211594018951),(1447,1896072624640639014),(1449,14020070494803673833564),(1450,856719797112265680849350508615),(1451,8929206035155875692742),(1453,1089999768255258822),(1454,9187573052624927908041),(1455,4722875442960161013839),(1457,118207567044679),(1458,36573585135081779058147353),(1459,127008761258150),(1460,1040450275608019079),(1462,1855553419583356976),(1469,940931148387079202435282509884),(1471,175930450911288),(1472,118761684885527),(1473,1666466566462398514),(1475,12987377106739830464606),(1477,1089971726278901906),(1478,136901546647641),(1480,136905574121529),(1481,1121528814004502732),(1482,136903762043084),(1483,1121523315976560841),(1485,8560329705974532849870),(1486,1062978720112394410),(1487,9187568552323835470040),(1488,1121529364297220297),(1489,8892389116998885998797),(1490,1121523865061171353),(1491,21475369008),(1492,136905439715529),(1495,1121529912375042229),(1496,134706416484541),(1497,1121523865061089449),(1498,1121520016703463627),(1499,72543814313632103021019278),(1501,1085496168560664777),(1502,118211594469399),(1503,1121530462130856089),(1504,175929981149237),(1505,9187564043773251289260),(1506,1044962122311327951),(1507,8486479672687237652682),(1508,1121515068766748853),(1509,134704336044232),(1510,9187564044322335940742),(1512,8929206035155875651785),(1513,7969961828125512974474),(1516,1842034374364004401),(1517,777460801270943853281802534952),(1518,7464543302034975121872213387386988),(1519,121510599155912),(1520,127006881923177),(1521,62480003920856322745138433435445420054),(1522,8855486620551492485288),(1524,8634085150470546735193),(1525,1094493471136735379),(1526,1085496168627699915),(1527,9187564043225576104141),(1529,1058460275534569670),(1530,9187564044874306650313),(1531,9187564044874642219212),(1532,1085485721589465289),(1533,616567893005251421379734683830),(1534,8634058129426297249993),(1535,113812742193227),(1536,133606837706953),(1539,9187564043226314367183),(1540,1085496167017054313),(1541,1878064824006098994),(1544,1630361895557480459),(1545,1044962121035997319),(1546,1089990971155439762),(1547,1040450275608486035),(1548,4722789847626051567654),(1549,9150666051479267909830),(1550,100067437764751),(1551,4169432588352093806640),(1552,7895909108658951888924),(1553,936862535436583047),(1554,128104850071694),(1555,8966090515553747280019),(1557,995415928132460742),(1559,1121528812863561843),(1560,1414263889361862703),(1561,12765570287955625000989),(1563,134705007132872),(1564,1396179110161997862),(1565,8892375600151817486536),(1566,1121520016837714127),(1568,1121523865061171369),(1569,9187582063672540201140),(1570,9187568547375093317812),(1571,1121523863249158325),(1572,1711438234393477149),(1573,116009685147786),(1574,972895730904776839),(1577,1116992773347090489),(1578,66526963785753),(1579,968387729405624455),(1581,1747432393037717551),(1582,123709890822301),(1583,1013428677374443677),(1584,1441222253865246745),(1585,1819489987075645487),(1586,1058459725644292241),(1587,977399330801049742),(1589,1058457524674879630),(1590,1085463729074946190),(1591,128107534688406),(1592,932356186829086859),(1593,981904030141407378),(1594,8486322025257252274310),(1595,1053938531213361290),(1597,1053939081573400742),(1598,9187564045425740357849),(1599,1085463728604979342),(1600,1085496716772638891),(1601,8892389103801457828006),(1602,1414194611739836458),(1603,1049465169229701254),(1604,113809252556943),(1605,1414189112973713437),(1606,1040448076048335047),(1608,599232499923529774631753007250),(1610,62871780481830024744353926),(1612,1794162),(1614,1794154),(1615,175926222905361),(1617,8486511180284925698087),(1618,1121528813870399654),(1619,132502963167313),(1620,172627016982570),(1621,1022436975872401546),(1622,1053963823470960778),(1624,14020102020550821240892),(1625,1035947225669755014),(1627,1121523865665282232),(1628,1085496714558021774),(1629,113259361722383),(1631,12322888959833724805134),(1633,175932329959480),(1634,4722848419710847303727),(1635,51681408991274),(1636,70729134109445421756694666),(1640,128655277023401),(1641,65894427117316265315844242),(1642,788225053686874250),(1643,10403111055),(1644,824254950485901447),(1646,38689611206324898136449053),(1650,1085495068646342832),(1652,8855491076861515391019),(1653,101716571005070),(1654,101167351849095),(1656,15704399981),(1659,121510666248348),(1660,7969961829223346929810),(1661,96768768532615),(1662,132503232192687),(1663,1080992019110371495),(1664,9187577558973266985127),(1667,132503232192657),(1669,1085496168560730313),(1670,1085491220020134100),(1671,1085495067505336505),(1672,119853948723275),(1673,8597218682273772396691),(1675,1103505617925578959),(1676,3121495),(1677,4908912642396202648349303235002568),(1678,131957033476281),(1679,1630362445917470767),(1680,14630527069),(1681,1121523315976298665),(1682,130304208887976),(1683,1013423729169260689),(1684,4746653366473757432139193024839814),(1685,15033958529),(1686,1121502422369714342),(1687,10469728283),(1688,1117024664621293736),(1691,1117015863091470423),(1692,1441205211435073592),(1693,83571004678233),(1694,1080981022584717456),(1696,1103483076057931942),(1697,1103497919532032150),(1701,8597218685024632193230),(1703,8892267496166426804392),(1704,96768768655499),(1705,1089972277175812262),(1706,1085473625149415592),(1707,132504104632497),(1708,1085491219280551951),(1709,1121530463204679852),(1710,1925234),(1711,8634058125027780444298),(1712,1121528814071316649),(1713,1121514518809747640),(1714,6936804533561962962995),(1716,100949106403997718168330257),(1718,522468138672390173),(1719,13208386729564038815782),(1720,74960522106096258035064984),(1721,128106460790951),(1722,126457662332999),(1724,1067481766359851174),(1725,933978),(1728,9187577550725185020087),(1730,40047760296415756308813478763324555420),(1731,64684320575458384507191430),(1733,13208337187767973437478),(1734,96768768458791),(1735,128103306305670),(1736,599232499222449917039696265384),(1741,136903225057464),(1743,75264635363083714307678375),(1744,4746653365566915461945481910894726),(1745,75264635363083714307678358),(1746,792729752087707787),(1748,12952797200),(1749,106110456045647),(1751,8855450582408893153424),(1752,1925210),(1753,936862535235526801),(1755,932341339932188806),(1756,936862533691826311),(1757,828762948898177171),(1758,1121523862846480534),(1762,9150639029324163661929),(1763,8671005660219421343883),(1765,1094498968359288949),(1766,1085473625417834557),(1767,13577312602188029632529),(1768,1085482423054205080),(1771,968375087236792473),(1772,1558298803491717149),(1773,1121529363625943209),(1774,1585329197751689233),(1777,318542515306959186101561716760574478696582),(1778,74962256293718160435437736),(1779,134706416476340),(1782,1116992770998689846),(1784,108203325485551235583762502),(1785,616568195199875894981376540872),(1786,8486515703133926711498),(1787,113643749955257346237980728),(1790,4169446099150975918140),(1791,1121528813467541680),(1792,1121523863517585497),(1793,896317493198766215),(1794,8006783227888810475654),(1796,10469744731),(1798,9187491977930661314694),(1800,118209782145048),(1801,1878064824006230066),(1803,131951059410991),(1804,968375087236792467),(1805,1040432681274720431),(1806,114363102224523),(1807,544998783139414076),(1810,1053965465691201632),(1811,1414263889360969757),(1812,1990762),(1813,933994),(1814,1121529363692978356),(1816,136901614297260),(1817,15705260147),(1818,75264524642109965081100456),(1820,1360215733547950118),(1822,11806492730053185994799),(1825,91282533493058971835424782),(1826,11806970155047147995184),(1828,972895731106341011),(1829,4169446097500835807249),(1830,828762947891437703),(1832,98967926202513),(1833,224306882388040),(1834,828762948831068275),(1835,1914089222441812010),(1836,83571004612695),(1837,932341891634380939),(1839,824255500577259655),(1843,8892389113150192607367),(1844,1121530462734844057),(1845,75264524655624065786445995),(1849,616566985978840816230501834956),(1850,1085491219751624797),(1853,9187573055923462873297),(1854,8486515704233438339277),(1856,9187564043226247192752),(1857,1121529912375124149),(1859,8117553800061904306330),(1861,1085473625216540847),(1862,1049465169229701263),(1863,1013430876934668495),(1864,8117553796209653702795),(1866,1747430194014388253),(1867,4722803383716654219293),(1868,62128715735087),(1869,1085489020795486384),(1871,1360113478899441702),(1872,123709823778905),(1873,1085495068646301872),(1875,9187564032779745624237),(1876,1414189110893363247),(1877,1040432681274704047),(1879,75264561576132708304052391),(1881,824242854582894726),(1882,38689869460746878073782314),(1883,103916131229862),(1890,66497856824778177679360139),(1891,1121528813870096557),(1892,932341341542989959),(1893,9150404794861318774800),(1895,981897978934050843),(1898,1121528813870317752),(1900,1094492919233421465),(1901,4722884448507866308634),(1902,8634004053787322966044),(1903,108202698242195238399959087),(1905,9150512902143969075257),(1906,1085496168627544240),(1907,1121529913448792245),(1908,1085495066498629805),(1909,98967926169768),(1911,108203104088588605979025455),(1918,8855365003017232064593),(1920,1116978477548707933),(1921,1080949679992873053),(1922,8892393606851329228952),(1923,1089975026022015142),(1930,1008927827197329617),(1931,75264598469620855723155623),(1935,8117553796212875042955),(1936,9187568547373482696854),(1944,74055635715979087561023695),(1945,1040450275608486038),(1947,38690090848697360352739384),(1948,69520355917831526730317998),(1949,8523373161384681005198),(1950,134706416214162)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2386730 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x295a0adc37914ad 0x56c49a8a550b7a 0x3320ccca390946 0x24d41c1815b11a2) (w 0x7d40f541bb80a6 0xeb42d785a11156 0x2cf4403813100b6 0xc9c4c2814f00a6)) (q (w 0x22bc3c28893078a 0xf2403885c118ca 0x295c4c281591006 0xf143c283271126) (w 0x129c0ad88af0fa6 0x1fc4bb805308fe 0x20442a185330726 0x14c0cc88150376))) (q (q (w 0x206430b839312ee 0x16e01f8103102e 0x201a0ccc45912ed 0x1c409b87b9141a) (w 0x19ac00f80cd01ce 0x305c03f801d00a6 0x25dc1c9833908f6 0x1f4c2b18b30839f)) (q (w 0x343bb88eb0abe 0x305c19c807f0cd6 0x74e0cc89770726 0x74c1c181cf148d) (w 0x1dfc4d786ed0f0a 0x2bf429a84110bf2 0x206440b89770162 0xfc0cc88150726)))) (q (q (q (w 0x9ec1e08d8c839f 0x1a5c21280cb08ea 0x74e029811707ce 0x74c0068cfb1429) (w 0x14c1f9861f022e 0x176c0fa8e171006 0x1e443c686d1133e 0x25dc33581bd0c72)) (q (w 0x20442b2819900fe 0xf3c1fa83e7039e 0x206440b86170206 0x14c02d83f3102a) (w 0x39a02dc03f0726 0x192c012810381e6 0x3cc460b8a5308f6 0x12941c9801d0672))) (q (q (w 0x291a0ccc97700a6 0x3cc073801f0b4a 0x305c0cc847b0c96 0x129400e83391e62) (w 0x6661c9897700a6 0x200c0ac8e1714e1 0xe4c2b18be5184a 0x73e408881500fe)) (q (w 0x1b3436781970831 0x19ac0ac8e1704f6 0x74e408881500fe 0x31d40d48ceb0299) (w 0x193c14981d31006 0x14c252801d039e 0xc9c1e083bd12ee 0x290c23a8abf0196))))) (q (q (q (q (w 0x66453784470c52 0xfd41f381170cae 0x2b645d48a39079e 0x25dc029805b094a) (w 0x1faa01fc03f0726 0x344405405b825e 0x73e329803e8333 0x21c40382271129)) (q (w 0x182c5a685e9162a 0xce40788f3b073a 0xfc1c9801d126a 0xa8c52b849d08fe) (w 0x2b6440c84a70fa6 0x14c0e7807f12ee 0x9dc6b2814c81e3 0x8cc18b83190c76))) (q (q (w 0x1af42f588a71246 0x22ec50080c50ac6 0x1d40ac819f0016 0x11fc409866b1006) (w 0x129c3e982a3093a 0x4c4030807f12ee 0x20640f380530272 0x25dc1c9833b1022)) (q (w 0x19a4261880c818b 0x8fc36b895505b6 0xc3430986e30dca 0x201c59e82e90c2a) (w 0x16bc2e183c9018a 0x2954398832708da 0x19ac07885410b46 0x295c251847f0726)))) (q (q (q (w 0x206425387d30546 0x14c03f897715b2 0x2f8a062c1cf007e 0x1d6c06586d1114e) (w 0x182c54c8aa30ebe 0xce460d836b0a6a 0x3c623f866b126a 0x35e40f581c50759)) (q (w 0x53c0ac880313da 0x741e28327130a 0x10bc5de827a838b 0x7ac1e1800d029e) (w 0x67c40181ef00e6 0xdac1bd8599032e 0x1b444498757038a 0x24243c8878503ea))) (q (q (w 0x16c407888111426 0xfc1c980c5102a 0xa8c52b847f1026 0x2b6440c84a70fa6) (w 0x73c03f897700a6 0x2a4c1bd80cc818b 0x31429940f1926a 0x8fc6e540c580a6)) (q (w 0x6f433582790c72 0x1dcc3b586d1114e 0x16c440c85650baa 0x2bf440885410d8a) (w 0x205452b84230196 0xfb41f381170c4e 0x204c06283cf07e6 0x1fc1c980530cd6)))))) (q (q (q (q (q (w 0x31601f81cf12ee 0x234449a83830199 0x314328803e838b 0x16c43c08810807f) (w 0x205420886150afa 0x2e846b1864b0c9e 0xfc26f81bd1032 0x18e2062c293102e)) (q (w 0x1b44453827b0316 0x2d4c06587a30f3a 0x342c19a881508f6 0xfc26f80530cd6) (w 0x62e30b881300fe 0x13ec52b8d4b15f5 0x18e20e7c053007e 0x2b144d787851812))) (q (q (w 0x1b6440a81cf0822 0x185c27d84df0cd6 0x204c408803f00a6 0x295c27c83250316) (w 0x62e029803f09f6 0x2064530857d08bd 0x3142a288170316 0x295c27c83251026)) (q (w 0x195401f805309f6 0xc9419784ce818b 0x73e1f5803e8317 0x73c27c84fb0315) (w 0x194c029803f018a 0x31601f80530a5e 0x134c5f240818102 0x29842be8ba10b0a)))) (q (q (q (w 0xc94040881914b6 0x24fc01f84f909f6 0x64a040c0c500a6 0x194c04040c5840a) (w 0x24d41cd8a928103 0xfc02983f30812 0x62e040839312ee 0x205405886d91021)) (q (w 0x137c40985450316 0x25dc1c988171032 0x29520c9c081007e 0x74e1cd83a7126a) (w 0x1e8c0ecc6d107e1 0x295406585af0cc6 0x11140e28357037a 0xfcc0e9832514ae))) (q (q (w 0x1fc4bb84df0cd6 0x2064029803f0c2e 0xb7a0e9c0810726 0x22bc3c886950af6) (w 0x27aa0f3c08108fe 0x1b444d782791702 0x6f431c87910f0a 0x2e740cb824703ce)) (q (w 0x19ac1cd83a70a0a 0xfc30b807f12ee 0x2054408856500a6 0x7643c841e78102) (w 0x1fc33581bd0c72 0xc9422283570196 0x6ec408856503ce 0x205440c803f0c2e))))) (q (q (q (q (w 0xe4c3cd819303a6 0x20440b805312ee 0x64e01f80530a5e 0x200c26a8591100d) (w 0x6ee04081bd1026 0x184a0e9c66b1391 0x342178de3137e 0x150400e81bb13da)) (q (w 0x15940de81d30c2a 0xe4c0c980f11022 0x205440985b112ee 0x20440c80530316) (w 0x73c468803f09be 0x2ff404089770726 0x14bc040839312ee 0x64a0c5c03f00a6))) (q (q (w 0x43a0c5c18b0ca2 0xc9c2a5874913aa 0x192c30a844f16ae 0x205c29b807f0526) (w 0x62c252817d0ac6 0x14c01f808112ee 0xe9c23081dc821f 0x11141e4832500c2)) (q (w 0x9ec06584790eea 0x15343a8894d0da2 0x1fc1c9803f02b2 0x25dc029818b094a) (w 0xb2405c41938102 0x89c017813b01b6 0x342f4814d0452 0x744c189ed152a)))) (q (q (q (w 0xe4c4688c5f007e 0x25dc029818b094a 0x64c05cc8030102 0x205c29b8583021e) (w 0x321c2b188131022 0x2344078803f02fa 0xe4c0c58053094a 0x43e00e808112ee)) (q (w 0xfc0878df314dd 0x14c25288d101e2 0x2044bb83930316 0x7d444b80b8821f) (w 0xf242f4832700c2 0x1fc1cd83a714f2 0x321c2b185831022 0x2344078803f1536))) (q (q (w 0xe4c0c58053094a 0x2e600e808112ee 0x74211844f17f5 0x14c0c584a5007e) (w 0x385a0c9c08112ee 0x14c0ac81dd018a 0x27d2062c81500fe 0x193c5f28147043e)) (q (w 0x1a2c1b8851a8377 0x6d40cb859913a2 0x7ac0aa815d0482 0x9ec13c8175029a) (w 0x6ec14982cb0632 0x11e406580db0276 0x1c40068093085e 0x1d5c0628803114a))))))) (q (q (q (q (q (q (w 0x1e8c3cb894d0da2 0x16c430a86250cc6 0xf2440a8a6f00c2 0x64c192839b0172) (w 0x3c44088541021e 0x7428e866b11a2 0xebc03f892709be 0x62c2528c5f0726)) (q (w 0x204c029803f12ee 0x38740d740938102 0x52c1cd83a70b5a 0x2e6227862b064a) (w 0xe9c1e484550b59 0xc9c2ba40c58736 0x111423c84750196 0x192c14980c5064a))) (q (q (w 0x234403f88030172 0x24c0e285431022 0x12940be85630726 0xfc04089770316) (w 0x2f42f4407f80a6 0x320a062c39b074e 0x8a402e40db844e 0x36c09d82cf00de)) (q (w 0x3cc0738d8f0016 0x111422784790c96 0x160c03f80c5064a 0xfc00e817d190e) (w 0x24c46881c518be 0x14c0c584a50726 0x24c328808112ee 0x113c328809c80bb)))) (q (q (q (w 0x24c0e2805d14de 0x25dc2528393007e 0x176029818b0102 0x39a03fc12b19ed) (w 0x309c522807f11a2 0xfc00e805d17a2 0x14c0c584a50726 0x29ba00ec08112ee)) (q (w 0x45c222844f15fa 0x129400e83f307da 0x2044bb83930316 0x1a4200ec053007e) (w 0x1940cd403f87b2 0x17676782dc80a7 0x184a040c2f91479 0x188c211864b04a6))) (q (q (w 0x3165d88a7e8127 0x358206dc5771735 0x38d42bb855b030a 0x2c1c2118af681e3) (w 0x113c309410f894a 0xe241e64155888a 0x62e1aa847482bb 0x20920c9c6910f75)) (q (w 0x19bc581419b93e6 0x20ec3f78841106e 0x24820d7c01d108e 0x35cc3bb41b58cde) (w 0x158456e8a548377 0x11d4222860b0a1a 0x13c440141bd99ee 0x9c3288cf70686))))) (q (q (q (q (w 0x2a6c0dd81bd003a 0x320e2c6510a5e 0x143456e8a5516d2 0x33dc23c842f088a) (w 0x74e6bc85e8839f 0x71463b8077010e 0x6ec0de81cf004e 0x6ee29786511536)) (q (w 0x6f600e8b45100d 0x17a432581f50632 0x14345668add0c06 0x19440dd810f1632) (w 0x2cb20ddc52f19ee 0x7c23d41c5803a 0x19c466e41cf8046 0x204c3f588150b62))) (q (q (w 0x194400e880d1012 0x7120ddc1bb03b3 0x6c20e2c2e90cea 0x4542f481c1044e) (w 0x33e4222850d15ba 0x456005852f026e 0x4540d7c1c5035d 0x354208ac65109be)) (q (w 0x1e423d82271ae6 0x1c09b813901ce 0x137c08a81af0016 0x1e629786511536) (w 0x180c23d81030c95 0x194458c8acd0686 0x45633787108207 0x14bc67b810300f1)))) (q (q (q (w 0x7640dd800b000e 0x183c363829080f3 0x104a0d7c47908f6 0x2c6c23c800d0c1e) (w 0x45428b41bb97d6 0x202440988191a5e 0x45600e8651101a 0x1eb458080e10275)) (q (w 0xd0c0a6860308f6 0x2c645d78583159a 0x194454d8007021e 0x6ec67b81150a5e) (w 0x1e60ec84df00f2 0x204c40c81b50765 0x74328880d1012 0x24c0528154822b))) (q (q (w 0x11e423a86470aa6 0x1c1428b4093888a 0x6ee1748b2c836b 0x20543db803f100d) (w 0x4c409788091026 0x1044132880c807f 0xd642c0847512d6 0x14bc0988a9b18ba)) (q (w 0x194403c803f09be 0x1e61748b64807f 0x21043e483d7123d 0x3c520e0c76510e6) (w 0x2d541d941c5881a 0x741b687030e42 0x1bfc16181ae83b3 0x740dd41af81c2)))))) (q (q (q (q (q (w 0x252c43341bb900e 0x7d465d81c11056 0xe9c63b85e91006 0x141c0038a27039e) (w 0x104421784450206 0x6ec58c85811a96 0x137c54d81af1012 0xfc0a18d2b0ca2)) (q (w 0x744734103803a 0x743ec880e835f 0x141c3c5864a8377 0x2c646a584450c06) (w 0x7063288a9b007e 0x4a40e089710375 0x71428484df0206 0x1e43e94103807e))) (q (q (w 0x7440788071032 0x204c3b2880c80f3 0x1e458c8d4b0822 0x40c28484df024e) (w 0x2a6c01f88091a56 0x24c08a41bb8ca2 0x113c23a8acd064e 0xe842018507088a)) (q (w 0xfc08181bb079e 0x38457680788127 0x11142278479159a 0x6ec1d084030a0e) (w 0x40c01f84df0126 0xfc2848103025a 0x24e0ec8ab680f3 0x214c42586ab106d)))) (q (q (q (w 0x40e00e8d2b109a 0x2052049c01d0125 0x6ee049811587aa 0x6ec0e0cb5f10d5) (w 0x34ac0818813003a 0x1e426f8651101e 0x3bf40494103807e 0x137c0e0850909be)) (q (w 0x203c409801d0ce6 0x1e408186511012 0x203c296803f807e 0x41c179869280f3) (w 0x2aea049c36d003a 0xfc00e867308fe 0x745a2403f80f2 0x77a081c1f500f3))) (q (q (w 0x6ee00e81590d7e 0x17a42c185bf0299 0xa4c5bf41c18bd6 0xe843c141c58c96) (w 0x79e2c18bb283b3 0x71633386150389 0x375a114c0a50501 0x33c440a422f8586)) (q (w 0x90e00e87a48483 0x2a12125ce2510e9 0x4544044265803a 0x9d600e8522822b) (w 0x20ea140c01d113d 0x392467c42918cea 0x8c60a382308553 0x1582164c01d0d7d))))) (q (q (q (q (w 0x2b32168c33f02da 0x1d8a16fc4450896 0x113c53742ef803a 0xc2e688881285fb) (w 0x346a188c6a10515 0xb7e01f8acd05be 0xc561a98a050e81 0x149a19ac01d08c5)) (q (w 0x74474433b803a 0xd4e00e84ca867f 0x131a1b8c01d0991 0x74292437d803a) (w 0xe4e00e84688723 0x11921d2c01d08d5 0x7426643ab803a 0xed600e83b68763))) (q (q (w 0xeea1dbc01d0771 0x744ba43b9803a 0xef600e89808777 0x22c21e1c01d1505) (w 0x7449843db803a 0xfae00e88b487bb 0x1eaa1fdc01d0d5d 0x745574403803a)) (q (w 0x104e00e866c8813 0x17d220cc01d0f4d 0x74582441b803a 0x109e00e8500883b) (w 0x22e222ac01d122d 0x746634459803a 0x117e00e8c3288bb 0x231a230c01d1619)))) (q (q (q (w 0x745c34463803a 0x119e00e8ab488cb 0x19ea234c01d1c3d 0x74725446b803a) (w 0x11f600e875288ef 0x164a24ec01d0d95 0x7466244a3803a 0x12c600e877c894f)) (q (w 0x3a5a25dc01d1d31 0x7475a44bf803a 0x130e00e8c188983 0xe32263c01d1295) (w 0x74575438d803a 0x132e00e8ae48993 0x18a266c01d1db5 0x7479b4063803a))) (q (q (w 0x135600e89c6899f 0x3a26cc01d1561 0x7439a400f803a 0xde00e803689c3) (w 0x1e3a278c01d0ded 0x740844501803a 0x107e00e841e8213 0xc72281c01d0ba5)) (q (w 0x15dc621401d803a 0x7c66c431d8eaa 0x2b4c1ce8b328a0f 0xb7a284c3f30bd2) (w 0x160c620451b94c6 0x14961638bc88a47 0x160c1658c450a45 0x1c741c942cb8292)))))))) (q (q (q (q (q (q (q (w 0x6660cc88048a4f 0x12941f984eb178d 0x154e0e885e88a57 0x157611689250a62) (w 0x184a2bcc24f0299 0x15742bc83118622 0x194c15f86490b06 0x200c7138a228b0b)) (q (w 0x14242f481d30b5e 0x122a2c8c6510ca6 0x4c42c8822d062e 0x192468989cf0b06) (w 0x1d7438f86950142 0x31cc0cc83ab0e36 0x19442a085850c26 0x194c405847f0972))) (q (q (w 0x343a050c4a5096a 0x1646322848b8a62 0x194461840a18142 0x3a2c6a789648b27) (w 0x164c40185ad844e 0x6641d5871f0d2a 0x19242c185310262 0x11fc40580a10b22)) (q (w 0x15042c284b9094a 0xbcc4b340a18ca2 0x20343f581591a5e 0x16b44018811100a) (w 0x160c29881310332 0x184c11f85910c92 0x15042c280a10822 0x194432984b9094a)))) (q (q (q (w 0x15dc24587548143 0x19d440340a18142 0x16160148e028917 0x3467685918796) (w 0x237a2c9c31104a2 0x28424545ad833e 0xdb403289ee8143 0x1ef45e385af106e)) (q (w 0x8d45f685e51006 0x21040a689cf0446 0x1964d981f50522 0x26cc03282330299) (w 0x273c4c68a5a80cb 0x156c0c2814c846b 0x19d411a89b300ca 0x129432986510c02))) (q (q (w 0x196050863f0c4a 0x3432050c22d1d4d 0x15d4402406580ca 0x14ca11ac8111aea) (w 0x6d2148c065095e 0x1fac1d98d2f09d2 0x204c4048d75101a 0x4c432886531016)) (q (w 0xc8451c810f164e 0x1942578291079e 0x127a032c8170916 0x153c0308d59029e) (w 0xf3c38488c5197e 0x1c656410f8652 0x2a6a0dacd2915a6 0xda2148c5810ca2))))) (q (q (q (q (w 0xa42011c0230032 0xa4640b806507fe 0x1dc0f682351005 0x94c004800b02ea) (w 0x202c0cc8293036a 0x1434492831b02aa 0x17a40ec8d2503a2 0x2c642a0814b045a)) (q (w 0x7b63288a9b0ac6 0x122c74185230299 0x4c42864235902e 0x188c11a822d03b2) (w 0x205c032848b0c96 0x15041548612846b 0x143458c8623088a 0x4c4297813903da))) (q (q (w 0xb3432882910a46 0x8b40ec8235057e 0x53403288170916 0x205c2458e830a46) (w 0x19429688170ca6 0x7b66c88ada80cb 0x35d41d285f71405 0x25143a5827d1016)) (q (w 0xed438687070da2 0x1c6c1d2423582b2 0x5d2087c10f0652 0xc6465b42538042) (w 0xca41dd42918bc6 0x32ec4048e431022 0x11fc252880b0332 0xece53185328553)))) (q (q (q (w 0x195415483bb9742 0xa4411b81f5026e 0xeea154c0650bde 0x17bc14882a90a56) (w 0x261c501429180ca 0x32fc383874b100a 0x1c3c40588091022 0x14cc09c83cf1976)) (q (w 0x17bc5318d0d1472 0x231476f88048553 0x204419483930e36 0x33942b181991012) (w 0x12bc252852b1016 0xa446ff82a908fe 0x19542a2813701e2 0xa4640180650bde))) (q (q (w 0x289416c86591a3d 0x67c47786bb125e 0x32ec40888130a6e 0x8fc49281f5046e) (w 0xb2c06d8adb03da 0x1942f786550a8a 0xaa614882bf1006 0x2c0456d82670b71)) (q (w 0x2aa1ddc2bf0de2 0x68c0b783c9046e 0x13ac74085770ab6 0x129415483f30a56) (w 0xb2c14883bb095e 0x1942f786550a8a 0x14ac5318a388157 0x3a420d1cdff1d02)))))) (q (q (q (q (q (w 0x111c0b48077008a 0x24945808d53143e 0x1dc0f84291857e 0x2042154c1751aa2) (w 0x6644058809021e 0x111c32385630842 0x44c1c384dd0822 0x53414882a9000e)) (q (w 0x4c409c83230a4a 0x19545318d0d0a66 0x1942f781370596 0x2ac11381a31bfe) (w 0xe746898122821f 0x17a414585c901d2 0x29ac298852d04c6 0x1574783814d1366))) (q (q (w 0xb2c32a82bf124a 0x44e2528227026e 0x48e113853103a5 0x5d453589cf0141) (w 0x43c25781130246 0x1942f782cb0caa 0x33e2050c0ab044e 0x296c21084790152)) (q (w 0x23fc1a08a6319ca 0x2842bb855b02d6 0x2ac1138dff0346 0x17bc32a81370a8a) (w 0x2c67c40a180ca 0x15140b680770682 0x111c2df81eb03de 0x2bb45d2814d1a4a)))) (q (q (q (w 0x33942028a5b0a4a 0x243c74085eb0746 0x2a66ff85771bb6 0x9bc64085310c95) (w 0x195c4b28131060a 0x2ae03285ef0142 0x7bc01082cb02e9 0x2a459580ab03d6)) (q (w 0x7ba055c0650bde 0x6a42f381eb1d1a 0x2a432b80ab0b7e 0x2a605080650bde) (w 0x204440482351009 0x32ec07387010332 0xe14003800b026e 0x10141f983f906d6))) (q (q (w 0x17a44878b9d079e 0x28403285ef0b7e 0x195a055c0a91006 0x1942f780ab0142) (w 0x66423f83ba8157 0xdc2087c3a5066a 0x1c5c39181139c12 0xb2c20b8d2f021e)) (q (w 0x35d440681d50bde 0x9546c3410f9016 0x287c67680770016 0x89c0a689650152) (w 0x4dc098810f1006 0x17bc16580a10272 0x17a42de8656821f 0x2c042578531064a))))) (q (q (q (q (w 0x25946ff80a904de 0x12091c0a1044e 0x1bc437c88110656 0xeac1d2847f0696) (w 0x201415f828b0196 0x15402b80b5047e 0x2cc08f82db140e 0x1a9434a89450242)) (q (w 0xbcc22f872b0e4a 0x1f4c20b8d2f09d2 0x4c440687b70fd6 0x2840328139026e) (w 0x2c0202ac80b000b 0x325202bc2bf1a86 0x2c16f877512ca 0x273c68680c50012))) (q (q (w 0x192c2bb8447086a 0x2e8409c81370c9e 0x76428640b3894a 0xedc42740b59a1a) (w 0x31649d870903be 0x3143938d2f0225 0x200c0558cbb032e 0x28e41e780a91656)) (q (w 0x2bb405a844515b2 0x2cc16383191bce 0x11e4193841100ae 0x4c402a84a508f6) (w 0x1942f780a10272 0xbcc0ac89ca80ab 0x34bc40887eb100a 0x191c2f180a91006)))) (q (q (q (w 0x111c56c8b0115da 0x29c21b8435088a 0x17bc05081310d42 0x15e02a80cb00ca) (w 0x53418c85a70155 0x38d4327826d0a8a 0xd0c2bb86f115da 0x2afc23a82cb1742)) (q (w 0x1440580650bde 0x316252880a8167 0x2ce00281d50166 0x3c1c0b58123021d) (w 0xafc03285ef124a 0x11d2087c2270152 0x5ac1a1810f094a 0x2a415f89251e0e))) (q (q (w 0x200c1138cfb1bfe 0x15403285ef0166 0x113c58040b380ae 0x28e411380a9016a) (w 0x320405540a98142 0x1494325814d0632 0x2ed41c483250172 0x39c00580750792)) (q (w 0x2afc16580a90776 0x15c02a8139026e 0x150c050813119ee 0x2cc1f98a39173e) (w 0x1440580650bde 0x2844068005018a 0x1564c38514800b 0x379a02bc1cf0199))))))) (q (q (q (q (q (q (w 0x2865768ed504da 0x2a624884970df1 0xcea055c26d059d 0x7d429040b3923a) (w 0x81c29040b58526 0x2d418640b983ea 0x192a062c30f1c7a 0xf2a087c2b91a82)) (q (w 0x93470c411380d2 0x486071898e823f 0x2f2a091c0e51899 0x5b6327864b0b02) (w 0x8f20e9c08f0479 0x31bc2c4408b8116 0x9b60c681e2846b 0xa4615c8d410ea9))) (q (q (w 0xaa6003800b01d1 0xb3e57f81cd0321 0x243a059c0b31359 0x60c2b942df8b7e) (w 0xd065a4800e8657 0xf6c376879716f5 0xd0e33a82e907f6 0x36921b8c9550811)) (q (w 0x1bb41fd43858016 0xc61b28030870f 0x38f21b2c19f0831 0x3b246db43b785f2) (w 0xffe4e183cc8777 0x17e1e4805f00a1 0xb3a24bc16b0ac1 0x31f4576450d87e6)))) (q (q (q (w 0x32e40a645158aee 0x21dc1a6882c8a43 0x6ca1a6c87110e6 0x7ac40145259c3a) (w 0x66e629819a8a5b 0x191a2aec9111005 0xf6c5b645739a96 0x14dc123882e8aeb)) (q (w 0x170640985f90bfa 0x1fda2e5c4170749 0x174e245883d151e 0x5722ebc3870619) (w 0x5765e68029000e 0x17c62fd87790805 0x20da2fac99f0825 0x267c47945f79dc6))) (q (q (w 0x86a2fec4130aea 0x1c741d2421b8352 0x182e1b886648c07 0x1022307c3870189) (w 0x354403b46279816 0x200a31dc99702c2 0xfdc2f4465993c2 0x198e53a84128cb7)) (q (w 0x204a335c4e504e9 0x203c40a880d057a 0x311a15ec7eb1012 0xb1c773466d84d2) (w 0x191c055864e8cf7 0x1a1e3ae84128157 0x182e2d886710c15 0x94e0f7825303d5))))) (q (q (q (q (w 0xf241e583771919 0xf941c8437791b2 0xd4e27383528d1b 0xa02273c70b035d) (w 0x30741e546938406 0x1a661ed87848d2f 0x90a1b6c36d0cc5 0x19bc40c466389ca)) (q (w 0xb1616289648d43 0xf12352c3710cd1 0x33a40ef46a78736 0x121437c41df83ba) (w 0x139c39744818902 0x19cc279824289cf 0xd4e08383528d57 0x6ba1eec61707b9))) (q (q (w 0x1ab619485278a4e 0x1a92357c21500f1 0x185c23346a585d2 0x2b64252851a88cf) (w 0x1ae625182dc8a37 0x20c00c80f90059 0xda42af83cb030e 0x12d42be83310c9e)) (q (w 0x1d2c23f8a348033 0xca429b84030d5a 0x20e2458408805b 0x166a07cc4e90ff5) (w 0x15d440343698d0e 0xb240ee455f8916 0x91c20c459b829e 0x1a1e33881ae8833)))) (q (q (q (w 0x16221aec35d081d 0x19240a4836386c6 0x67c26146bd91f6 0x1b0640e8e9a8d7f) (w 0x3a2362cb4f0805 0x17c2365c4a51cd2 0xf5425845f18a6e 0x1b3e4c488708d9b)) (q (w 0x204c4048b3f1029 0x216401688728dab 0x12cc074402d90ee 0x25fc1d546d9972a) (w 0x14c44ce46db8d5a 0x122c0d746dd8796 0x1bbe41082808dd3 0x305432584470869))) (q (q (w 0x1b2e365864a8de7 0x90c37bcd21101d 0x291c1c185448df7 0x384c04146ff94a6) (w 0x1c0e40b8811130e 0x2102382c4710689 0x176c2ea82050b62 0x39ec16745d58916)) (q (w 0xae431287548e0f 0x18941888bae8e1b 0xc42387c2b9049e 0x12e432747118c7e) (w 0x308c57947178586 0x296c327471b822e 0x136003804c8e4b 0x1c9e07a8e050db9)))))) (q (q (q (q (q (w 0xd0404e87710d61 0x5ac0f282250e4e 0x3aba395c00f004a 0xa2c6d189e10c0a) (w 0x181600782bf051e 0x1cbe0a6816118f5 0xf6c3cb8cb11025 0x1cde527880a8e6b)) (q (w 0x367c30a87351029 0x1c3c39781c303d6 0x3aac32886530a82 0x3c15f831b05c2) (w 0x367c13788fa8e6b 0x3aac18d87351e0e 0x234a39ac00f057e 0x1d1e35883411966))) (q (q (w 0xd0439588b717c9 0x18a43a38e190e4e 0x367c0f081e511f6 0xafc012828502d6) (w 0x1cae10f8225001e 0x1d1e36e80270e4d 0x43c3a3801f1b6d 0x1cac6968d53014a)) (q (w 0x1cae112800f057e 0x34b46cf862512b9 0x87c10c872b0af2 0xafc30288090e6a) (w 0x1c9c1a04605801e 0xc941bd83cd0aae 0xf2a1bdc025001a 0xdca1ccc3cd0732)))) (q (q (q (w 0x155c1a084bd0262 0xdec07180d90732 0x188c3008b97064a 0xdce3298651001e) (w 0x2c0432485550621 0x3c15f865306e6 0x1b72188c2851006 0xafc58086490aae)) (q (w 0x149c4054373801e 0x113436e8f3b064e 0x20521bdc0cb08fe 0x1b761ed87670bb6) (w 0x155c1e58727879e 0xdcc1bd83410ac6 0xabc0c2814d0456 0xa1400782bf03ea))) (q (q (w 0x176c1038da88457 0x200c1ed8767102a 0x158c2ab83cb079e 0x81e40180630682) (w 0x12bc1b983110c55 0x203c00782070272 0xc12103c80300c6 0x81c56d814707c6)) (q (w 0x3c15f822b0636 0x81e142880300c6 0x8ae007873906e5 0x8ac015c0630055) (w 0x200c103814902e6 0x1afc4394207804a 0x4c44018875103e 0x51c47d83050ca2))))) (q (q (q (q (w 0x18c15f8f3915b6 0x8ae142814f1006 0xaa449a8d1715f9 0x203c09b8e0d0d96) (w 0xafc03a800b0092 0x9bc1154311804a 0xafc1888f391a02 0xac142880300c6)) (q (w 0x81e401800f040e 0x234a115c063101d 0x1b2c2578ced004e 0x8ac188c9951602) (w 0x3c69680a5057e 0xc42103c803040e 0xc46052800f057e 0x1aec4978ea91025))) (q (q (w 0x38e21a0ce171c72 0xb8449281f50592 0x8fc0a788030682 0xafc103828f0516) (w 0x2252164c139001e 0x385c2b185570e4e 0x3abc790816f1006 0xa3c164828b0ca2)) (q (w 0x4e400782bf040e 0x81e4018063101e 0x2022164c6511aa5 0x34b2103c605040e) (w 0x93c741867b19fe 0xdce33888148683 0x19cc4074207840e 0x1a84103800506f7)))) (q (q (q (w 0xa3c188880e87c7 0x3c03182bf1a5a 0x178c648431187c6 0x93c1338dbd0eaa) (w 0x93615f8285049a 0x3d407484711129 0x167c5f643e393fa 0xf8c00580750792)) (q (w 0x1d5431489fd15fe 0xabc31080250de2 0xafc11b824d0516 0x9bc3aa8ada849b) (w 0xafc126892504c6 0x194c1f4815c849b 0x7b42f48ced0ca2 0x3ba476381d1179a))) (q (q (w 0x355415f8925029a 0x1a84007415d849a 0x200c188815d03db 0x2824577415d840e) (w 0x25c4007417382e6 0xb2c3288d60849b 0x124c1198131049a 0x576404820702ba)) (q (w 0x168c26989991471 0x5ac2df8a790b16 0x3a8c4c185e90d8e 0xaec0a682bf07e6) (w 0x3c4b88227056a 0x36cc09e400f857e 0x2c0407a87051ba2 0xbec0b4828b0b02))))))))) (q (q (q (q (q (q (q (q (w 0x3adc745866d04de 0x89c0078eab12ca 0x28c07e42b5849a 0x2c4426e8453166a) (w 0x28e3298de70c56 0x28c32b862313f9 0xefc5ce84b31602 0x17a4782836107d2)) (q (w 0x287c0e8806f00e6 0xad40a682170386 0x3c7558965049a 0xb2439740a3844e) (w 0x28c0a4814702c2 0x3612051c227001e 0x162c190899906b2 0x17a475185bd1b02))) (q (q (w 0x1c4432b424d87e6 0x15042b781a31602 0x534745826f049a 0x4c42f481d10926) (w 0x3aac05183f31d46 0x89c404800f12ca 0x3da007c20702ba 0x2bf421189fd066e)) (q (w 0x1a3c40940a38672 0x17c4422415d902a 0x68e2458841107e 0x17aa103c48704e9) (w 0x44c44a424d8b06 0xaee0b28172856b 0x3aca164c3231745 0x1424542cb81ba)))) (q (q (q (w 0x661f68018800b 0x27a188c2b70cc1 0x19d45bf409f8012 0xefe33e868c86c3) (w 0xda1f1c6730cd5 0x13a404940378cf2 0xede33f83b68127 0x1621eec66f07b9)) (q (w 0x2b423c4059895a 0xad600382b4815b 0x1382249c67309b1 0x19dc00e44d98cde) (w 0x31633f80c4803b 0x2a8a270c6810a05 0x191438842b18562 0x165633c85948a07))) (q (q (w 0xc3a28cc3090a31 0xda2d1c3070916 0x19dc26740378c5e 0x14062458500899f) (w 0x2b20a5c14b0639 0x19bc23340ad814a 0x119e33a86a4863b 0x200a20fc67d083d)) (q (w 0xce415845bf844e 0x87e10f863a8563 0x2f0a2f8c3270749 0x2fa41ad46058aee) (w 0xe221adc85110f6 0x286c4024629873a 0x181e30384748c77 0x202a32bc2f11389))))) (q (q (q (q (w 0xdcc330c8110d5a 0x7b4252847f001e 0xa3c78b8eae8cd7 0xafc33580cb0516) (w 0xd0439f466b83da 0x34f41af809d0b12 0xafc327800f075e 0x1cfc0f6466f83da)) (q (w 0x16243298cf68ceb 0xafc32783410cea 0x4c4337853303da 0x204233ac66b0272) (w 0x104c0a788c51b16 0x3c1b988fb021e 0x7b415f864f0ac6 0x33da33ac66b0cea))) (q (q (w 0x2b6428d8d4b09a2 0xafc32783af1016 0x4c4335866f0cea 0x19ae00781ed0272) (w 0x24bc391841b1b61 0x205c1ed84090f2e 0x4c43f583730ca2 0x19bc25888128cdf)) (q (w 0x19ac0f682bf0172 0x2e6007881507b2 0x141c2b085a718ed 0x147405c8da887b3) (w 0x8ae11588028173 0xf62283c0b906e6 0x27844df8ced004e 0x7b415f816b1c36)))) (q (q (q (w 0x265435e810e87b3 0xf643288cfb12ba 0x34b414780a50a0e 0x19222d3c1ed057e) (w 0x101c133810f06c6 0x141c1ec82bf11f6 0x2492133c1ed1a5a 0x33b42d3895d1992)) (q (w 0xf641338341057e 0x29400681ed0a0e 0x7b415f8d2d051e 0x85c32982bc814b) (w 0x2494137872f15ea 0x340400783af03ca 0x2e41ec82bf014a 0x1152133c1ed0a0e))) (q (q (w 0x287c49242bd8b62 0x7b41a0814d0432 0x141c1ec80a502c2 0xd6c42e426784ce) (w 0xd061d787bf0962 0x20541a0802d10e1 0x8940068e190622 0xa2c18d80cb03ea)) (q (w 0x99c57a8eaf04de 0xafc680800f06e6 0x5a40f680b907b2 0x90a016c507014a) (w 0x203c3df82679a42 0xc6c11283730caa 0xb432888fb04de 0x2e41ec80a51a02)))))) (q (q (q (q (q (w 0xebc28381ed057e 0x1c8c20d402d801e 0x11643558c20814b 0xd6e05c880e8683) (w 0x118422c85631c01 0xdcc133436383da 0x99c1b18c9c84cf 0xd6c3df8373102a)) (q (w 0x1872133c00f075e 0x19c680816104de 0xafc1128925005a 0xc120b0c26703da) (w 0x58475b81e9034e 0x8940338925025a 0x586133802d03da 0x99c0b0802b1005))) (q (q (w 0x307c40a402b86e6 0xf41d684df101e 0x16742d28a730db2 0xf842b185610a8a) (w 0x15e4205810f0c92 0x864112895d132a 0x141c755843903ea 0x3c1d78d2d051e)) (q (w 0x1c05c81ed057e 0xb6015802d0016 0xac016816b0455 0x1812015c3730172) (w 0x19cc031402d9d8e 0xf845ad4063901e 0xabc31086f10e1a 0xafc00783af0516)))) (q (q (q (w 0x8b4119814d03da 0x25bc65f40b98056 0x164408880b0652 0x224042840d027a) (w 0x17a42b1814f079e 0x744774806103d6 0x51c10b8a1f0386 0x3aac4b2800f075e)) (q (w 0xafc0318803044e 0x200a02cc02b03da 0xafc14580630e6e 0x3464334408583da) (w 0x19544d086730db6 0x12f419185c90ca2 0x17a42d7808508ae 0x3d409e80670112))) (q (q (w 0x160458080cb08fe 0x3a2c336826f0516 0xb84755800f060a 0x18c401822712ca) (w 0xac40781ed057e 0x87c0a6406780b2 0x33b4033812d05f6 0x200c4b2800f075e)) (q (w 0x7b415f802b00c6 0xff4048406780b2 0x1061548041172a 0x6cc32a89a104c9) (w 0x3d4018813d0082 0x9bc1458b0108fe 0x5343398e8b05f6 0x7c40f7899702d2))))) (q (q (q (q (w 0x89c4b2805900ce 0xafc01580631006 0x2c02018c80f03da 0x17a429889cf0c46) (w 0x3a2c12a814d03a2 0xac11389650062 0x5b2020c1ed057e 0x146c57b805987f2)) (q (w 0x1041458e0d01d2 0x3aac10f80770016 0xebc11381391bfe 0xc409b802b001e) (w 0x1060f682bf19da 0xabc31085ed0171 0x89c01881ed057e 0x129433040638056))) (q (q (w 0xa14148810f08fe 0x7b4002800f0196 0xc4119822d029a 0xa3a031c0630056) (w 0x200c65d80630b36 0x3c1d781f5044e 0x7b400282bf0272 0x31b2007c02b0062)) (q (w 0x24940e1802b0082 0xc12031c1ed001e 0x249413181310aa6 0x7b40158031001e) (w 0x14c44ca8b0080cf 0x27e42dc825100ce 0x4c41828063057e 0x3c0f6892504c6)))) (q (q (q (w 0xc14763802b0062 0xc4098802b04c6 0x19e0f6800f124a 0xac5a485310bd5) (w 0x2160f6800f0062 0x14c40058c810365 0x9bc0f78b010d96 0x160c5e6814d0082)) (q (w 0x2494018802b010a 0xa2c1448025001e 0xc60f682bf00ce 0xc40a3806315b5) (w 0x3c4928067005a 0x3e0f682bf0056 0x21c443b86cf0d89 0x2c36c816c8057))) (q (q (w 0x201c00788048063 0x18e62a88188083 0x203a033c29d0bad 0x18e3e9880d00c6) (w 0x21607e8133005d 0x2260b881850461 0x201a048c2a307d5 0x1da05cc80d123e)) (q (w 0x50a03bc0090016 0x8542fe40f581c2 0x58631d8818827b 0x5c64088df71031) (w 0x5c20c2cd2f0991 0xa7c1b041c38d32 0x205410a87b683a3 0x2e40f5c80703d3))))))) (q (q (q (q (q (q (w 0x7b637d880e8173 0x26fc0d683bb03e5 0x278470d816b01b2 0x6461b8532842f) (w 0xfcc164851518fa 0x8fc4a842198aee 0x17bc29a85430bfe 0x8962598ba4843f)) (q (w 0x8ae225881d1875 0x932116c44b05f9 0xf4c72942318446 0x692119c2750676) (w 0xb6c16c8039036e 0x1f4c1568818834b 0x27f419b8bf8836f 0x406b424d865e))) (q (q (w 0x191451c40018006 0x53c1e282890736 0x23142a5854d064e 0x122c2b185370826) (w 0x8bc09d4003801e 0x14cc62f8d07036a 0x205c32985030e1e 0x150440988110006)) (q (w 0xef43f54003801e 0x201c0018a5b18be 0x184a001c1f5001e 0xeac5f684110c7e) (w 0x12940cc880b15a6 0x19442a0847f0972 0x34bc17986b881af 0x14cc62f84df0fd6)))) (q (q (q (w 0x1fac14e811c84ab 0x66411f874104f2 0x12e425280d70fa6 0x1c8c38e892304aa) (w 0x204c4068797125e 0xf6c20481af0806 0x205c03286510ca6 0x15440640d7900a)) (q (w 0x14ac0cc880b15e2 0x204423f84b9094a 0xef440340558bde 0x1842638803044e) (w 0x1fac00283c903ea 0x14cc62f839b03b2 0x15208ec31f1022 0x35c402811d1272))) (q (q (w 0x300406b4055863e 0xbcc26640d7902e 0x298c3f5880d1a5e 0x17bc5d08c5f023b) (w 0x296c299800501ae 0xa02ac80500aa 0x14245f6873b047e 0x317c56c8df51016)) (q (w 0x20c4ea881318ba 0x203402a800f1022 0xbe459783bc81af 0x122c06b87eb09d2) (w 0x3c0418955100e 0xeca06bc80d00aa 0x35e06b82638a56 0x8fc37186d71d51))))) (q (q (q (q (w 0x33f4001830f1006 0x204c2f485e503ea 0x98c2a0870f0916 0x201c06b881705d2) (w 0x192a001c055001e 0x55422783570452 0x12942e18ea7088a 0x3584284814d15b2)) (q (w 0x205c38780030206 0x201c2a0826301ae 0x2fd2001c055001e 0x6641c94055863e) (w 0x200c67e81e50522 0x1b8c456871511de 0x18440581f5174e 0x3c0cc852681af))) (q (q (w 0x1419380d7100e 0xf2423f84b91016 0x2fb451c8ad914f2 0x15dc57f82cf152a) (w 0x204c02a80030322 0x18046ad81bc8007 0x14cc56c80db0a8a 0x2bfc16781f5152a)) (q (w 0x15600181910aee 0x158c322897d0a9d 0x201c03c81f50bd6 0x23140658199001e) (w 0x146ba84130d5a 0x2b6423f84b91016 0x35e40888090a66 0x6bc3948d2f0a2d)))) (q (q (q (w 0x158c406874f00ca 0x8ac28284fb1016 0x204c52d84b5094a 0x36e26f88111012) (w 0x160453182551019 0x1a541ed87971026 0x14204872307f6 0xc02a80d701b6)) (q (w 0xc02a80d71536 0x16cc32186128007 0x150412d8beb04a2 0x2fac128842f0956) (w 0x35e0f4828080ab 0x201a032c0650d41 0x330c40340db9ada 0x2044aa808282ab))) (q (q (w 0x31743f584df102a 0x2ecc0a64081900e 0x1c342bb87070456 0x6f60078e290102) (w 0x7962bb822b173d 0x201c17c848b0c1d 0x205462e87eb001e 0x20620dec1bd03ca)) (q (w 0x3c40382f908d2 0x93c67e42298fd6 0x322a115ceab1c36 0x8ac4018083125e) (w 0x2043f5880d0526 0x6f411488171c52 0x3c26f8a6318ba 0x2041c381548103)))))) (q (q (q (q (q (w 0x20662e800f0916 0x6143cb87230945 0xbcc69783db0812 0x298c40684df00ca) (w 0x38a42f78c5d0fd6 0xf6c3cb8c4880cb 0x19440a82410ce2 0x31743f584df0ca2)) (q (w 0x556123831480cb 0x1e5c40b80a50811 0x1a54531880d07b6 0x19440a867107f6) (w 0x28da052cc5d0fd6 0x206440281610546 0x7940aa8818830b 0x20140328817014a))) (q (q (w 0x1fac531880d0102 0x16bc52a408198ba 0x137c297831d014b 0x6f640b88190102) (w 0xa8c0de81c31029 0x1a8440c80810fa6 0x6f6402881713a6 0x6f40c2813701b5)) (q (w 0x274c62e87eb09be 0xbe423440db902e 0x206406d800f100e 0x205c62e87eb09be) (w 0x18541b8866681b7 0x201c17c848b09be 0x39a20c2cc5d0fd6 0x2f1c40441bd8586)))) (q (q (q (w 0x20745ef880b0f5e 0x298c406847f094a 0x36c40b80811022 0x192c14985d68387) (w 0x122c06d81850386 0x1fac007880705f2 0x1a5420d418598ba 0xf6c1fd87290f2e)) (q (w 0x203440a86710d0e 0x205c62e87eb14c6 0x205c62e811c8387 0x36c0028185100a) (w 0xc32880db8386 0x194439e40038a5e 0x36c0408a55074e 0x36a001c52f0006))) (q (q (w 0xa4c2af406580ca 0x283444340818c9e 0x37c206dc8411062 0x67c264411d8652) (w 0x205c6ba85ca830b 0x35c40341c3901a 0x396440c40d78916 0xf2c02480cc8453)) (q (w 0x1a22066c8d1126a 0xa5414d8c5b1d3e 0x34e069824484ab 0x60e0c1817b0a99) (w 0x91648783a30321 0xfea12dc48708b1 0x1c2c1dc42678916 0xfd41f98a3a850b))))) (q (q (q (q (w 0x6560ca83668513 0x1162157c2c31c99 0x3c40342bf87ae 0xbe62fa85da8593) (w 0x15d20b8c9d302e1 0x33540a642fd9042 0xc3e0398169000e 0x3c18782210285)) (q (w 0x23c6dc430f80e6 0x1cc0f8800f047a 0x5a415c828f0292 0xc5463f8142862b) (w 0x1cc0b48cd5001e 0x5a41578007061e 0xc561cd8ac0861f 0xc5219bc1030bd1))) (q (q (w 0x114c19243158742 0x12cc07e8d9b0c96 0xb0c06e81730732 0x5940b78021061e) (w 0x6e157801b0052 0x20520b2c4bb10e9 0x3c2458575040a 0xd5e14982af9006)) (q (w 0x16421adc4890fa5 0x3c2458459079e 0x6c405835b19da 0xd8e265881486b7) (w 0xb241ab835b101d 0x15dc6094357861e 0xd9e149836086b7 0x122c1fd86ed0592)))) (q (q (q (w 0x194c3d04371801e 0xac41a3438795ce 0x5bc0038b1d16d2 0x103c03683cc8563) (w 0x12f41918389158e 0x15f419e80070036 0xd6c1c382b11826 0x49417086ee8563)) (q (w 0x368c146824f018e 0xe1c08c82c90916 0x3c09d8315095e 0x6f4004835b1a3a) (w 0x2b041cf82a10c7e 0x14fc1588a5b187a 0x7c609833d02de 0x14fc1588c3d1352))) (q (q (w 0x2e9a063c33d02de 0x81458441198dda 0x304c2b1848b0563 0x3c18788030592) (w 0x26a21a3c35b102a 0xf3c4d4439b99da 0x24dc0ed439f868e 0x1b8c456839f00c2)) (q (w 0xf3c1cd829311ca 0x14fc1648205068e 0xc3c401833d02de 0x2b1a1a3c35b102a) (w 0xbf218ac533062a 0x192c1e6829300e6 0x45c1f386230712 0x31c1a3831507ea)))))))) (q (q (q (q (q (q (w 0x5bc007848b0a7e 0xe1c00382c9067a 0x208436e40c786b6 0x43c0a642fd8ac6) (w 0x15fc0b78ec90352 0x2b9c06385451826 0x122c61e83f505fa 0xd6c1648c13001e)) (q (w 0xac440a416f879e 0xf3c0b7830f1006 0x304c2b1800f0916 0xfea0b7c35b0592) (w 0x200c10281198232 0x3c24582c9061e 0x4ea158c35b102a 0x317c0dec44f037a))) (q (q (w 0xa841928a5b0a66 0x15140b782b117e6 0x304c573857d018e 0xa2a063c00f067a) (w 0x39a44ca82c301ba 0x26520b7c0090586 0x45c2c8428b8012 0x7c010828c8543)) (q (w 0x86311828b0542 0x8e03680230ad9 0x6d60038d5f0369 0x190429980230e36) (w 0x188c08b80210c86 0x860b780c7001e 0xa4c011cbed055d 0xa42c2864518ee)))) (q (q (q (w 0x6d41e58ac10a66 0x1c16480c70e36 0x19140114029822e 0x150456085930526) (w 0xb2406384b515e6 0x1cc08b8021000e 0x160415740238052 0x192c09d829318ba)) (q (w 0x1cc01186470a66 0x3c08b802900da 0x8e01082c902de 0x29bc56586510711) (w 0x8c1908323095e 0x8601080c7000e 0x1adc63b85ab1591 0x1c03981691d92))) (q (q (w 0x12bc73a84668047 0x14242f48af30b5e 0xd8c0fa82891bfe 0xfec37682e9174e) (w 0xb24063800f0916 0x8601080231006 0x84011c4a50245 0x7d472f88208043)) (q (w 0x122c08c82c88053 0x134c560413b801e 0x39f452d416f8042 0x31c010816f0a66) (w 0x1cc410416f8046 0x4ec0b783f50052 0x39f473940298592 0xa4733852b1472))))) (q (q (q (q (w 0x8606380230042 0xa3c011c01f13cd 0xdfc5f6858302e6 0x8418780c71582) (w 0x18a419b402986e2 0xb040b98b8b0ca2 0x1c00482c9018e 0x2b040148021061e)) (q (w 0xaec14740098046 0xc3c06380230012 0x2e5409140098042 0x1a4a014c00907d2) (w 0x202c24487b305d2 0x31c50b8118818f 0x31e1fb800f0916 0x31c22c8a1700f1))) (q (q (w 0xb24187801b1006 0x122c00483cf0052 0x2304004c021001e 0x11fc007848b08b2) (w 0x2401083570246 0xa60728c568037 0x8400d835700da 0x3c13340098012)) (q (w 0x84004880e8037 0x86003845a8013 0x1e412185d108cd 0x4662308814818f) (w 0x5be40a8691100d 0x1d820b9c91d06c1 0x2bec19283550c0e 0x2c1c576832516ba)))) (q (q (q (w 0x6d62bb8245172a 0x2f1452985e30d2d 0xe6419242678672 0x62e0c58acc8517) (w 0xdf2145c3390515 0x108c145428d925a 0x19cc33142a195fa 0x192c0568f3c855f)) (q (w 0x2ca056ced515b6 0x1382059c2ad0932 0x7844d942b18932 0xbf60a384b68577) (w 0xffa187c26112a1 0x175a18ac3cd009e 0x2f6417a860b04be 0xbd62bb8e6a84bf))) (q (q (w 0xcf60b4816b006d 0x6442bb83c10ab1 0xd561f38bf2868f 0x19e183848b00cd) (w 0x17ea183c2e90bad 0xbcc23443578cba 0x3b946b889b286b7 0x62a1b8c00f044e)) (q (w 0x28e42998d0d0846 0x936190824c8317 0x2a6a1bfc3f31671 0xba40e2438786b2) (w 0x13342628626838b 0xe6e30b824708d2 0xe7e61c843d05b1 0xe9e12386d10d2a)))))) (q (q (q (q (q (w 0x2ae23f80ab1a6d 0x91c61c81d705b1 0xece123845c875b 0xee640c847d101d) (w 0xdea1ddc60908f1 0xfcc1e44005800a 0x2034697804286f7 0x1a8400283728087)) (q (w 0x201c0f4855e800b 0x39421b9c16103d3 0xf4e70d8eab049e 0x1eda1ecc6e1100d) (w 0x1417c43e182de 0x91c14a81a485f3 0x13fc78f41a582fe 0xaf43fc43e78702))) (q (q (w 0xff669d881887f3 0x205a203c42b102d 0x189440b424f849e 0x103630988168817) (w 0x1512207c5ef0c55 0x184440b442b8bde 0x10e63068816885f 0x10d2189c0050625)) (q (w 0x1419d44358bde 0x9d600282748677 0x18da21ec0050c79 0x1431c444b800a) (w 0x108e211881688ab 0x10ca214c429102d 0x17bc21b44338bde 0x116e00285d8886f)))) (q (q (q (w 0x1992230c0050cd1 0x141c84467800a 0x122e00286668723 0x205a12bc5ef04ad) (w 0x94440b44998c46 0xc36002830c84a3 0x28a2257c0050bb5 0x17bc53044b58bde)) (q (w 0x9960028264896f 0xf6a25ec005154d 0x141f543db800a 0xfee00283fa87d7) (w 0x1022201c0050805 0x140d74409800a 0x104e0028412835f 0x107220dc0050835))) (q (q (w 0x17bc5d4441d800a 0x13ee00287ae898b 0x3182281c5ef0ee1 0x300440b4505800a) (w 0x14562f78a968a0f 0x116228bc5ef1715 0x17bc04e4459800a 0x5f62f7817c813b)) (q (w 0x2bd2231c00508c5 0x14121452f8bde 0x14c60028a648487 0x129a251c0050945) (w 0x1414044a7800a 0x12fe00284be8503 0x130a260c0050981 0x3b6440b44c3800a))))) (q (q (q (q (w 0x131e00284c68a7f 0xe321cac0050729 0x14264438d800a 0x150e00287188993) (w 0x13322a2c00513b9 0x17bc05844cd800a 0x135600284d48163 0x78a2a6c0051891)) (q (w 0x1427841e38bde 0x14062f7850089e3 0x84a084c0050211 0x17bc31a42138bde) (w 0x15e62f787008aa7 0x205a019c5ef0065 0x140dd403f807e 0x15f600286c28377))) (q (q (w 0x52a050c5ef0141 0x17bc136414b8bde 0x15d6002857484db 0x10621a6c5ef0699) (w 0x142fe4419800a 0x161600286ac8b07 0xda22c8c67b102d 0x141b64369800a)) (q (w 0x164e0028bdc86db 0x81a273c00509cd 0x142934207800a 0x166e38688168a4f) (w 0x1bca2cec5ef1c59 0x17bc0d145a58bde 0x169e38388168347 0xd02051c0a3102d)))) (w 0x17bc0154341800a 0x17bc381402b800a 0xb67 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1252030384833749003),(1,132506252452040),(2,129),(4,136903090692231),(7,1581239),(10,10847144907794660253719),(12,1121523315909451977),(13,3539127),(14,544997684231667760),(16,1053956124540526727),(17,114363102060679),(20,968387731620216967),(21,70730646958599258543751206),(22,9187564043223831085232),(24,616566985130195992902158606470),(25,1040455771018829939),(26,6125438744705404038538038238920710),(27,1035928528602734689),(31,995415378846400626),(32,524342),(33,12766200861180407545948),(38,1035945575932190859),(41,508965587066937361),(42,8966171580347039801491),(43,8523368657784717566090),(44,75264524615082871705182392),(45,15100682268),(46,94908720547991817959211050),(47,40047192331988312521137636160897663115),(49,136354476015768),(50,15101305032),(51,35738154885145),(59,113259563843727),(60,532528),(61,13577312604388663763017),(63,1013431426824609945),(64,1121523865061163056),(65,3408064),(66,4381495708741934918596408827347078),(68,72846414748439485005226118),(69,72543260780689007853240461),(72,4722911482202137485337),(73,481935193209651229),(75,130305953980587),(77,1360215742003675150),(78,75264487744112722489966707),(79,8486488680436113793171),(80,9187564043225643245683),(81,72846304000439192493580402),(82,9150670554527931367533),(84,1837521980254421017),(85,574471885158684338592804446295),(86,5050919227134030653212254285447336),(88,74962256293718162583183475),(89,316949223642129366913835540497),(90,1040432123062132782),(91,1666395641519816759),(92,8855419045662132281424),(94,584378731421040985658298343599),(98,11806956639300933394492),(99,576522881220706369),(102,8523368657784785199302),(104,83568722632727),(105,1396163716931960851),(107,131954281414716),(109,792356587177400500632945508400),(119,34759827421229969580310534),(120,75264524655623515695136942),(122,8265109724507162206352),(123,1085484072322023622),(124,1053928081825964123),(125,8302021239699354034383),(129,1450049),(132,9150666050926625734753),(133,222657211752454),(135,1121515066753458342),(137,936862535235281035),(138,131955220553809),(139,123709286916303),(140,131948576833616),(142,886401642377635721902182555727),(143,968375087236817043),(144,972895731307700371),(145,972895730905047175),(157,1499184),(158,38690090848689662831632401),(162,222104838832168),(165,9187564043223495450739),(170,544998782937784349),(173,8670983143871089336523),(174,1657456619971805232),(175,74962256293718159898493070),(176,136352328237113),(178,1080987062314213423),(179,1040455771018895529),(182,9187564034978970435768),(183,1080969470866489361),(184,113648177664733993117818936),(185,23689961528),(190,1121523865396904051),(193,1612345298024603689),(194,576519580202426394),(197,73451135908183874486337751),(200,1121528813870252208),(201,55011437963724442934190134),(202,128102769434758),(204,117659959230487),(205,1116998272919207993),(208,13872496542762679066649),(209,70730646814484620961644594),(210,6368961373794592717347236488814638),(213,1445719259778662482),(215,428),(218,9187573055923462791344),(219,136349642924089),(221,463901001343385614),(222,616562149795892952656491282576),(223,1085487920612253835),(224,9187564045424129376432),(225,103372086837130244748140566),(226,114859759901112008771862593),(231,118761685377159),(232,175929981149239),(233,8855378513267701153960),(236,132505983885488),(239,91282754871981364071415822),(241,828762948495548531),(242,9187568552323835470024),(243,1121528812863414441),(244,131954281414712),(245,131954281414705),(246,123159933091920),(259,1585333595798208599),(265,69521019978094682364231795),(267,581901641567992283501677453446),(268,9187564045425673248975),(269,1058442131310518414),(271,111834013960417611940257874),(272,824254950418817166),(274,1121523864255864985),(276,136349643120727),(277,8966203114338980913327),(278,9187559539076595622088),(279,1121514516997619865),(280,1121528812326477993),(281,15054128501591082991695),(282,8855486620552029077654),(285,15771377752),(288,16108044397),(289,6510313552),(290,1121528813870227632),(293,1080992568462647392),(294,1085485721589457035),(295,100617462112370),(296,100617327632498),(297,8486322025807343861928),(298,117276946628804866067521574),(299,100067571810419),(301,576527279267176528),(303,123617387931044288886349864),(305,616566985831266862540575596744),(306,6510313560),(307,72846304045475188767637681),(310,824256050333294707),(314,193520556802136),(320,4362567728),(322,1932087675817869326),(323,8671005660219421368459),(324,8301976199303757439023),(325,8523364152535823220878),(326,1589821252104241226),(328,9187564043223428407462),(332,1842038771873669164),(336,73450766910246507081433230),(340,117657945956491),(343,6510305360),(344,4464621025926280839193),(345,36269877760486248263516184),(346,936862535235518603),(349,72846414752939236207714471),(350,508965588275167261),(351,576514084523597841),(354,8892199941622327533721),(356,1499200),(357,100615582834826),(359,1121528813870252205),(360,1040455773166362759),(361,118211593576471),(367,9187564045425672847533),(375,576522879072927791),(378,9187564044875917033643),(379,71335294317884045920936076),(380,62129386946608),(382,1053970417721925801),(384,12886450332),(385,1085496168560468137),(387,8590467128),(389,128657490829387),(390,175926223011896),(391,8523229028602338467990),(392,100617461899411),(393,1441187618913452080),(394,8634058125027579355278),(398,66528171884636),(405,36271648864101102483046444),(409,1085481323139809415),(410,1540279456911474758),(411,132506990542913),(413,193520556769360),(414,824254950284402785),(415,1585329197751664657),(416,963856092365594704),(417,544997683493404737),(419,75264524642109966758838415),(422,38884584385569777319013246389786705967),(425,1558298803491651613),(426,1058469621383405766),(427,13651108588432176685106),(429,66528171753501),(430,8855446081008154804368),(432,21475369016),(433,131945757900847),(434,576519579531337754),(435,21476352065),(436,58830449360938),(438,486447589735653418),(440,74962293200720405942624408),(441,1117024661869609104),(442,32039633624114613744893962),(443,8523382166934332252302),(445,1085491219147604110),(446,1558296054712647754),(447,8892371098751481864399),(450,96768768565387),(451,8892384607350803734727),(454,53332421484570),(456,193520556802128),(457,1540279456911376406),(458,940869492838205937824014409800),(459,1630361895557636173),(460,113813212414094),(461,4722911481652583039031),(463,6369444191570174390306302645952562),(466,1540278906820018198),(467,130872714015390714659536951),(468,64685206127272410331078795),(469,1540279456911474710),(470,777520040665260330118545809455),(472,1558295504352788506),(473,63226281123882),(474,1504246261309063182),(475,1441214007527989277),(476,136354474950736),(477,1103500670391443606),(478,4362469405),(479,1585329197751697425),(481,66528171720760),(489,8966158052504116781201),(492,175934745804848),(493,413),(494,544998782938005533),(496,1080969473349738576),(497,193520556793944),(499,8080619774019407945867),(501,66528238829624),(503,1121528814205788361),(504,1396179110161997846),(508,69518990520957763536560208),(509,432),(510,136349643186265),(511,8634058125027579117706),(513,420),(515,120410953375858),(516,416),(517,136905640812658),(518,1099002567986659442),(519,134704402956403),(521,424),(524,63225609928730),(525,14021083914121373245469),(526,59379735412765),(527,62128917250127),(529,118211795902578),(531,9187564043217656315969),(532,117112149532786),(533,15705333875),(535,124808731189362),(537,963886882650996851),(538,981901281160478835),(539,981902380672106611),(540,15235178610),(541,990912320115400731),(542,1693419987324829752),(549,1693419988130267224),(554,1693419988130267192),(556,6510280784),(557,1657386792527724592),(558,4362485802),(559,1558296054712647709),(560,208914457788476),(561,517972787932479526),(562,1585373181975076961),(563,208914994790460),(564,66528171753532),(565,66524816007216),(571,508965587066945553),(574,66526963761232),(576,1837521980254511180),(577,1824024375511933004),(581,208914994659388),(585,6510280733),(587,1040455772025577647),(588,136905641074802),(590,66526963794000),(591,96768164479022),(593,940939005888303287318314573850),(595,58827899027503),(597,8966158069548157690003),(599,1657386792259289136),(600,62129588273200),(601,136903761952921),(602,1103499570611110003),(603,1121523865061326963),(605,7583834159),(606,3579082731499056414746),(607,53332421509149),(608,517972787932512298),(609,26391433527334),(610,136903225057395),(611,463901001410535438),(612,4026875930),(613,62126769537071),(614,63225945579546),(615,544997684231733304),(618,66527433523256),(620,4464630033127347781692),(624,4464621025927824416824),(625,1085468127255666827),(627,3948067152569081397327),(629,9187491979034602627275),(630,1837521980522823709),(632,35737886384145),(637,4243215057748501389391),(639,121510733349021),(640,70730646814484068185931814),(641,9187460451637516640371),(642,175926222954521),(643,132505044328562),(644,4888640139939974774716667598012592),(645,436899197540114480),(646,9187564043226247192749),(647,63778184716348),(648,72846267097939996992471174),(649,1585333595798102089),(650,69519986919880963575038067),(651,824250001341431923),(652,63140195989465449921024832864002646063),(653,75264118786712700137881800),(655,1085481323207401670),(656,8892389088408227872910),(657,1121528812863496361),(658,1053956675906928811),(659,48384350666774),(660,1121523865061097589),(661,75264524637605818181296335),(662,96768433111086),(663,75264487744095128156168307),(664,13872496542762007986201),(670,4206335084795594637352),(671,968374537346556018),(673,34760196396652087829258262),(674,2914878330610391531537),(678,208914457788445),(681,950360137830416499),(686,1044962122311065646),(687,12885360688),(694,68010047283621420145508496),(695,74962293200719305290121384),(697,75264635318065312367788238),(698,4362534960),(700,569518312461471699435135221875),(701,14631010331),(702,34155991687194967395319822),(705,4464621021529241034800),(706,463919145969901590),(707,74962293200719305290145964),(710,9150666051479267508390),(712,1121523863517569138),(713,911199133549191299056666550380),(714,7464521016090145353291259355865136),(717,9187564043223428407410),(718,1121523862913581171),(721,175926223011888),(722,9187460449436949430387),(723,9187564043226246914162),(726,11142315362309238030383),(729,8634112159971267207218),(731,297140974715081595626671513649),(733,33853944816841031007174696),(735,132504104607790),(736,111834272426507672369389650),(739,1080994218401956011),(745,11806925119054230061112),(746,111229809345525637985206319),(747,70373106745400),(752,864776896872423488),(760,1540340479806816278),(763,9150512907648506642489),(769,1932092074401251350),(773,63779258589244),(783,8855495627750747005067),(787,576524531696025650),(790,136355885252793),(793,116010826260627),(811,1711438234930470957),(812,1040432681274490926),(813,1085497266461343889),(833,213856219643910),(834,8486466158039661658246),(836,213308745809960),(837,224853617901608),(839,1657386792460615728),(842,3547451),(845,3318039),(846,3186971),(847,3318043),(849,113811198722191),(851,995409880751382726),(852,100949475365906288218857486),(853,6510215197),(855,7583834129),(856,576949579437753854169768378502),(857,162181455118376),(858,3350823),(859,1089971726882881671),(864,132505983983792),(868,3383607),(869,75264635295529717749399686),(870,508965588275159088),(871,8634112177563386011744),(872,3547447),(873,19344916285881439817629720),(874,13577884630817484636257),(875,3383611),(879,113809252540462),(880,175926222979120),(884,3506368),(886,3547457),(890,179773641162792),(891,15034171485),(892,224306009833544),(894,6510305368),(895,73148535450834849361936523),(900,3481935),(901,3514703),(903,9187573047676252905653),(905,1585329197751664719),(906,3383639),(907,1121523865665069209),(910,3514711),(912,3383643),(913,3416411),(914,1121523865665241272),(916,3514715),(918,5050894460773731803735194545209366),(919,8633900484195738050732),(920,74962293200719307437859016),(933,3449191),(938,1121530463808970936),(942,3481963),(955,972895730300936330),(956,3449203),(969,6789226075725338370219),(984,38689795678261536532955184),(1038,14832836817),(1044,9150593984536427307062),(1096,113813011112078),(1101,9150621011629736509529),(1104,9150666047626010296409),(1106,932357836364963985),(1107,3449209),(1108,3088705),(1113,1360145914492403726),(1120,131951059804241),(1121,3099395317540793450536),(1122,3481959),(1132,116562259992721),(1134,954876934080757899),(1135,11142297321521979711530),(1148,1085481323408703627),(1150,208915330334773),(1151,132506722082992),(1160,1044962122311065775),(1165,3514721),(1175,3416379),(1177,1013431426891784399),(1178,1040449725382910154),(1181,3481903),(1184,544998782736539704),(1186,3449175),(1187,3088727),(1190,3547439),(1192,1040432131183337622),(1193,132505110650929),(1194,3416445),(1195,1121530462063755417),(1196,9150593972441799458873),(1197,128650578813027),(1198,106114953126063),(1202,1085473625686343855),(1212,1044962120432017583),(1213,1040432130981970062),(1218,13208413754460270542886),(1224,8855450584058294812829),(1231,3481969),(1234,1080987070167130256),(1239,3383667),(1241,1085496168627437740),(1242,8892384587557446713513),(1244,522468138672422968),(1254,8486470663288824971398),(1257,16643956851),(1260,111225640025575111036100625),(1264,1040432681274695830),(1269,1666398390298755122),(1276,1085473625417785500),(1277,1117021362126258219),(1278,132505379938511),(1285,1058466322848465038),(1288,8523413684433464967302),(1294,1666395090623021111),(1296,96218677321870),(1298,3416427),(1302,1085496166949920910),(1303,12953296920),(1308,1085491220020134095),(1309,1080969473349263407),(1310,1711429987989159996),(1311,129205501902912),(1315,1040449725315760270),(1318,105563585773629),(1320,1630427866859126826),(1321,1040455773166624934),(1323,123709622509772),(1325,136904298930380),(1327,69823804979453883109982342),(1329,123709890977992),(1331,8634112159971199967296),(1335,9187577558973267247304),(1339,1914056233065988110),(1340,1085491219147604166),(1343,9187577545776375971992),(1347,8486488679886492393677),(1349,127007620407462),(1350,1121520016703504534),(1352,175926222979101),(1354,130307833176236),(1356,1630365194696540234),(1357,1085496168627806416),(1359,8523206506205483950226),(1360,129206845071506),(1361,1040449725517127830),(1364,222657614946376),(1372,31131758528153741401669642),(1374,8301818543626697916550),(1376,114363102478471),(1379,8634058125577939419334),(1382,8486475169637500305608),(1383,1585329197751697487),(1387,75264635363109005894017224),(1388,1121520017039089872),(1393,75264192600716640590872729),(1403,75264118786712700272099528),(1404,1121530461929537689),(1406,1040450275608510671),(1418,72846488431799447537066040),(1422,118209782145162),(1424,986402681496641678),(1426,1040449725516931207),(1435,1666466560019808338),(1436,1040450275608494287),(1437,4169455099202062680104),(1457,118207567044679),(1459,127008761258150),(1473,1666466566462398514),(1478,136901546647641),(1480,136905574121529),(1481,1121528814004502732),(1482,136903762043084),(1483,1121523315976560841),(1491,21475369008),(1499,72543814313632103021019278),(1501,1085496168560664777),(1503,1121530462130856089),(1504,175929981149237),(1505,9187564043773251289260),(1506,1044962122311327951),(1508,1121515068766748853),(1513,7969961828125512974474),(1517,777460801270943853281802534952),(1520,127006881923177),(1526,1085496168627699915),(1527,9187564043225576104141),(1531,9187564044874642219212),(1532,1085485721589465289),(1535,113812742193227),(1539,9187564043226314367183),(1544,1630361895557480459),(1545,1044962121035997319),(1557,995415928132460742),(1559,1121528812863561843),(1564,1396179110161997862),(1566,1121520016837714127),(1573,116009685147786),(1583,1013428677374443677),(1585,1819489987075645487),(1587,977399330801049742),(1589,1058457524674879630),(1592,932356186829086859),(1593,981904030141407378),(1594,8486322025257252274310),(1595,1053938531213361290),(1599,1085463728604979342),(1602,1414194611739836458),(1603,1049465169229701254),(1604,113809252556943),(1612,1794162),(1615,175926222905361),(1617,8486511180284925698087),(1618,1121528813870399654),(1619,132502963167313),(1620,172627016982570),(1621,1022436975872401546),(1625,1035947225669755014),(1629,113259361722383),(1633,175932329959480),(1640,128655277023401),(1641,65894427117316265315844242),(1643,10403111055),(1662,132503232192687),(1667,132503232192657),(1669,1085496168560730313),(1670,1085491220020134100),(1679,1630362445917470767),(1680,14630527069),(1681,1121523315976298665),(1682,130304208887976),(1683,1013423729169260689),(1687,10469728283),(1688,1117024664621293736),(1691,1117015863091470423),(1692,1441205211435073592),(1701,8597218685024632193230),(1704,96768768655499),(1707,132504104632497),(1709,1121530463204679852),(1710,1925234),(1712,1121528814071316649),(1716,100949106403997718168330257),(1719,13208386729564038815782),(1721,128106460790951),(1722,126457662332999),(1724,1067481766359851174),(1725,933978),(1744,4746653365566915461945481910894726),(1748,12952797200),(1749,106110456045647),(1751,8855450582408893153424),(1757,828762948898177171),(1762,9150639029324163661929),(1763,8671005660219421343883),(1766,1085473625417834557),(1767,13577312602188029632529),(1772,1558298803491717149),(1774,1585329197751689233),(1778,74962256293718160435437736),(1782,1116992770998689846),(1790,4169446099150975918140),(1800,118209782145048),(1803,131951059410991),(1805,1040432681274720431),(1806,114363102224523),(1813,933994),(1816,136901614297260),(1817,15705260147),(1825,91282533493058971835424782),(1826,11806970155047147995184),(1833,224306882388040),(1834,828762948831068275),(1835,1914089222441812010),(1837,932341891634380939),(1854,8486515704233438339277),(1859,8117553800061904306330),(1861,1085473625216540847),(1863,1013430876934668495),(1866,1747430194014388253),(1872,123709823778905),(1875,9187564032779745624237),(1890,66497856824778177679360139),(1893,9150404794861318774800),(1898,1121528813870317752),(1902,8634004053787322966044),(1909,98967926169768),(1911,108203104088588605979025455),(1920,1116978477548707933),(1921,1080949679992873053),(1935,8117553796212875042955),(1945,1040450275608486038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2386730 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfa2dcc0050c4d 0x1432b45c38bde 0x174638788168b97 0x175a255c4ab102d) (w 0x1409e45d7800a 0x176600287b0827b 0x2421b2c00506c9 0x141194091800a)) (q (w 0x7b600281ec8467 0x70a02ac055102d 0x1406d41c38bde 0x7962f781e481b7) (w 0x2ca0c2c0050309 0x1417740b3800a 0x31e00280c685df 0x5c22edc5ef0d6d))) (q (q (w 0xa8440b4171800a 0x2b62f780ac8543 0xafa0dac1b5102d 0x1412f42bf800a) (w 0x8ae115881684bf 0xc1a12dc00504b5 0x62c40b4307800a 0x71600281c48317)) (q (w 0x205a002c0050735 0x59441e439b87a6 0x38425683ba82cb 0x8be1618957045e) (w 0xb6113802d12c9 0x26d21ddcdaf0869 0xf6c3cb4147828e 0xbcc25182dc87a7)))) (q (q (q (w 0x3b12083c10709d2 0xdb441342dd8096 0x104c29b8e56886b 0x354464389b28947) (w 0x17ae003800f044e 0x117417485f308cd 0x165c29b85eb107e 0xf6c20987970eba)) (q (w 0x16bc0d981b10b8a 0x17b60e385a1032e 0x172426e83230865 0x2c0e385a1152a) (w 0x168440945ef8096 0x43c6f245ed8bda 0x145c2388d250bbe 0x244424b803303e2))) (q (q (w 0x11c005842b02d6 0x11e2d081c70362 0x3732087c94d07f5 0x78417a44718526) (w 0xecc41a45f3994a 0xf6c3cb84668767 0xaec2ad45f585d2 0xecc30b85f48577)) (q (w 0xa4c6e688468767 0x91c61c89eb05b2 0x115423884668beb 0x17d46f68835104a) (w 0x1a5445387790f2e 0xfec20183db0da2 0x177c6a8814f0766 0x10442f982bb0ac6))))) (q (q (q (q (w 0x17142f784dd008e 0x65c2d78e33152a 0x12c2f6842b012e 0x11e2d081c70362) (w 0x25e6bc85df0ab5 0x6ca1d9c36d10dd 0x11e0e385a1008e 0x210441b80930fdd)) (q (w 0x11c61b687f08127 0xc32274c4e901f2 0x13a423087a30dda 0x9ac16e809305d2) (w 0x33446928269152a 0x16840e381b30362 0xdf2049c5af032e 0x1fea22fc45f1dba))) (q (q (w 0x1c843cb854d08e2 0x1554206841108be 0xb141b884e91aa2 0x16bc04985eb044e) (w 0xc8c31685c5032e 0x9ac16e82610b92 0x349413481b3152a 0x16840e381b119a2)) (q (w 0x15ec2644093808e 0x24c3fa82f304c3 0x3494134826b05ba 0x2a540d8819719a2) (w 0x32640e385a10366 0x93c3c94093808e 0x138c1158d250ade 0x16842e281b10366)))) (q (q (q (w 0x7d42c34269838e 0x17ac41d86e104d7 0x32c23d880a858b 0x10f413d848308fe) (w 0x158c0a78d730e86 0x151c15d80970a76 0x1d742cb8535058a 0x104c37187850da2)) (q (w 0x21a441583db07f6 0x6c40d981970b5e 0x71c2e4838b0b8a 0x24c1348c990b42) (w 0x10d44184097808e 0x32c669840c858b 0xb1413b827b047e 0x10f4368861508fe))) (q (q (w 0x2c64c83fb08aa 0x35440a78d730aaa 0x65c2d785630bbe 0xc8c0d985c50362) (w 0x9a42d081c70b92 0x1e1404b80470126 0xdb437088368127 0x7d4113823f9c8a)) (q (w 0x16bc37180931366 0x16842e281b1032e 0x24e1ed8097038e 0xfec376826b047d) (w 0x16bc04b80930bd6 0x17140d881b3032e 0x2102049c1c70b42 0x17204bc5f706da)))))) (q (q (q (q (q (w 0x3e422f405d86da 0xbec206841100ba 0x34942aa8e8b04de 0x35444d982fd190e) (w 0x17140d881970b5e 0x71c2d081b3000e 0x1ca41fd869505c2 0x89c0238c99035e)) (q (w 0xb1414f809712ca 0x17140d881970b5e 0xa4c13485a1038e 0x98202ec0470126) (w 0x1f744b2812905c2 0x20ac14f82a31076 0x24c149826900ba 0x17140d88c99032e))) (q (q (w 0x1762d081c7008e 0x17442b83b3110d 0x32642d081970b5e 0x15042e8405d808e) (w 0xf6c37140938b36 0x356c0fa8293047e 0x102c2bb82f50eaa 0xe8c0d882311a4a)) (q (w 0x71c2e2805d0b92 0x16bc0cb85a1008e 0x177c5c8823e812f 0xfec6bc86ed03ea) (w 0x16bc04b85eb02ea 0x102c0d98007032e 0x6c41188d250126 0x171402e85c90746)))) (q (q (q (w 0x16840238c99038e 0x177c5c88312812f 0x20ec6bc82e903ea 0x14d42f985eb02ea) (w 0x104c376875d0b2e 0x24c04b886907f6 0x1741188d250816 0x17242e280070746)) (q (w 0x11c64c81b30362 0x71c2d081970b5e 0x17241f48524808f 0x17602381c70b42) (w 0x1742e383a30a49 0x11e2d081c7008e 0x205440788c108b5 0x204c4ad8d1e80bb))) (q (q (w 0x63c17e40979022 0x63e38e81ae81f3 0x20fc4208eef1049 0x6ce12383648363) (w 0xbfa0e3c4f306b5 0x105c2dc41c98392 0x9862d68880847f 0x396a134c46b100d)) (q (w 0x25642e9426b834e 0x1154454830c84df 0x1bac48d839084f7 0xb1642388790dc2) (w 0x5613c801504ed 0xe7a13ccbe105f1 0x180c0d742dd848e 0xbf61748a4c85f7))))) (q (q (q (q (w 0xa0217fc3d31479 0xf3c157431383ea 0xd960108036855f 0x102072c0e50bb5) (w 0x205440884c7076e 0x29da020ce170fd6 0x201c3db84130406 0x3d21b6c0611912)) (q (w 0xaca07ac00f0a3a 0x24ec12e81dd02a6 0x104c27882810372 0x3d4074836d01da) (w 0x9cc0308811006e 0x1a8c4018203003e 0x3c40387b7014e 0x6e40bd86f481db))) (q (q (w 0x7742428017065a 0x9741d583a503b6 0x13c414089451276 0x104410184030826) (w 0x151c00788070f6e 0x200c03080cb1016 0x2844d28aa0802f 0x384405988190a3a)) (q (w 0x12449a83cf0f6e 0x11bc4018807001a 0x3b41d7801f002e 0x3d600780a70d46) (w 0x53c40a85630af9 0x54e5298c07178a 0x20640a980f50855 0x24d41e78e110166)))) (q (q (q (w 0x7c00b800d0092 0x3c403820301da 0x29c35188030f6e 0x2e2059c061075e) (w 0xf3c05984070146 0x3b400b846f126a 0xebc0068049001e 0x5e053801f0d46)) (q (w 0xef4024c12b0fd5 0x3a43db88030406 0x29c00f8c890d46 0x8a2051c00f100e) (w 0x2ce00682cb0012 0xf2c1e783f307c1 0xe94193800f1026 0x202c6e38403128a))) (q (q (w 0xb2c09a80cb0822 0x19342b1811881db 0xf3c1fb88d9088e 0xe9423f83270226) (w 0x204c20189450756 0x3d64058411050e 0xc619180311349 0xf3c01889fd02dd)) (q (w 0xe9419383cb0f6e 0x371c4098403128a 0x206416180f5002e 0x1044065880f006e) (w 0xb2c06e880b001e 0xc405180ec8063 0x28e0c783aa8063 0x32c01882a90166))))))) (q (q (q (q (q (q (w 0xc640580a70822 0x202c40c84870145 0x31cc2188447177e 0x203c05384110196) (w 0xeac4a3843c8147 0x304c40c81b70ac6 0xaa407480b30012 0x201c05384110196)) (q (w 0x2ce018880b001e 0xfcc14482f91029 0x3c40182b5079e 0xf344a285f081d3) (w 0x1a8c4bd804f0806 0x1edc09e8818809f 0xfcc1fa8717102a 0x3a415a8563079e))) (q (q (w 0x25141d583a5064e 0x13c00788070806 0x202c01880b30596 0xc60658411014e) (w 0xc9c1e68c89002d 0xe042018945074a 0x32c018880f0146 0xb2c40580a70822)) (q (w 0x1e5c0e240318166 0x2b6426f83db0dc6 0x14cc26f8342809f 0x28e40a84cf0936) (w 0x2ce12680031a19 0x13c40c81b70145 0x3844070800f100e 0x2cc08b8b391022)))) (q (q (q (w 0x11bc0538123001a 0x1b2c0db404f8062 0x3c2af40a38526 0x14cc1fa81eb0146) (w 0x13c22384451472 0x48c070800f100e 0x13e053803108de 0x29bc32582830b85)) (q (w 0xac2059c0690147 0x28a074c819036e 0x205407480b3002e 0x3c4078e11100e) (w 0xc84211844701c2 0x29c091800d009e 0xe4200bc03108de 0x13c0a140a3851a))) (q (q (w 0x2ce01880e1001e 0x11cc05983f70225 0xc42378123001a 0x3da00bc017014e) (w 0x44a074c24d11ba 0x23041f040ed91b2 0x203c1c1881301da 0x5c074800f009e)) (q (w 0x29c2378123001a 0xf1a027c03108e6 0x2cc076c06911b2 0x11cc0068017009e) (w 0x29c018846f0246 0x170c54582a0802f 0x13e0198de48063 0xf32059c2fb1015))))) (q (q (q (q (w 0x3ac00f802709ae 0x1f2207ac017014e 0x44e3dd87c71dde 0x48e41e825b108d) (w 0x205408c83e5101d 0xe2209ec8130f6e 0x9c00383cd1aba 0x10dc00b80eb003e)) (q (w 0x29c07a84310646 0xf3c1b580a281eb 0x7c0138023079a 0x39c4078d21101a) (w 0x8e20880a7002e 0x341c182af0789 0x8c06f880f101a 0x8e07a8473014e))) (q (q (w 0x8a013ccab14a5 0x7c00640238caa 0x11cc1e680a3814e 0x158c39640df81ea) (w 0xbe429b81591032 0x230470b881113b2 0x204c3db880f102a 0x297c1ed8767100a)) (q (w 0x1c0768c711006 0x104406580f701be 0x1084239846f002e 0x8c07a84070856) (w 0x7c1ff40df89ae 0x37c23980a7001a 0x7ca076c02301ea 0x2ffc1be4153862a)))) (q (q (q (w 0x203c23984111a42 0x37c0d78729101a 0x385c263416f81ea 0x1840388c891006) (w 0x63e4ad8a1c82f7 0x29c076817b02dd 0x3b600b88051022 0x100c3bc8411031d)) (q (w 0x3a44fe8bd282df 0x2044076816f0846 0x3d4239846f014e 0x3a600b88050046) (w 0x312c02b8a8b0515 0x15e239846f019a 0x1b441d882d704f9 0x6bc1fd83690e52))) (q (q (w 0xdac1af8bc50a6a 0xc4523828b029e 0xc6211880d0822 0x200c0a7810f03b9) (w 0x1a8c4018e1704f2 0x205402b803100c2 0x32c21189fd11b2 0x5c40280df014e)) (q (w 0x3341e780231026 0x3d4074847308de 0xf3c08c88128063 0x15c1338e5a80af) (w 0x158c52f86a3062a 0x294c2ac8777004a 0x3a406680310856 0x11cc2378017014e)))))) (q (q (q (q (q (w 0x8e06f802301ea 0xf2a012c0a70d45 0x94018c3ff01f6 0x9601180f508e6) (w 0x15e70b801d1031 0xc400f8abd01cd 0x11cc00b80a7004a 0x7ca012c02301ea)) (q (w 0x2042018c3cd0b56 0x9c56b881500ae 0xfcc22380311006 0xf3c1f683f5022e) (w 0x282c1e583cd0732 0x11cc62580250146 0xdca012c02301ea 0x11cc15a83f307ea))) (q (q (w 0x9400380e7026e 0x3d401180a7002e 0x9423982b4804f 0x3cc2d2403181ea) (w 0xc408b84210846 0x39c01180f5004e 0x29c00b8025000e 0x3cc4ab8372804f)) (q (w 0x45c1f98447026e 0x9c03883cb07ea 0x8c012800701ce 0x29c00b80f508e6) (w 0x10c42198c98802f 0x210415e88428047 0xeaa012c7ef107a 0x150420640279a6e)))) (q (q (q (w 0x185c22a40319aba 0x1a0c1758e9480af 0x91c0828101094e 0x28e0a881570366) (w 0x175c14084410b6d 0x168a053c60b05fe 0x32ca066c80703d6 0x5c79940df88da)) (q (w 0x2fbc5ca80e795fa 0x3b6462841281d3 0x11e2f4804704a5 0x295a079c4a501cd) (w 0x88c0f840f586aa 0x40623f81c481f7 0x416073881d1269 0x3ea087c15b1269))) (q (q (w 0x1abc43a40fb82c6 0x2e20a8c83d0f8a 0x74444540b99182 0x112a0abc8431066) (w 0x56e2b5854b0696 0x174a0b7c4890675 0x39520bdc83d055a 0x295c1ae418f9b76)) (q (w 0xf341e2847500d2 0x39c25680b08373 0xc340bf8bda8163 0x5fe37686950b46) (w 0x1652044c08902ed 0x176c40141778b9a 0x1edc101807883bb 0x99e19882b4849b))))) (q (q (q (q (w 0x24446a885e30791 0x3c7a13cc16b00e2 0x7942f0847f0142 0x20f409182430676) (w 0x1bb40d7891b193e 0x291c1e7880b07f6 0xe041bd88910792 0x1b4a0f2cc99001e)) (q (w 0x11542d7848d11fa 0x158c30b85e90896 0x156c423880b0782 0x53c1a38a530ac2) (w 0x7d410181f903fe 0x79403081db1166 0x67c64c800f04e6 0x1e141fd894d1006))) (q (q (w 0xe0413c83db0f2e 0x76e64c842b1026 0x1eda0f2c41105f5 0x203a0edc1db037e) (w 0xf141e781f98486 0xe1c1a241ff94f2 0x137426f81ff0782 0x1a140388515002e)) (q (w 0x2c0038457009a 0x26a026cc990702 0x200c40387b70406 0x1c41fd894d03ff) (w 0x9e60df800f00c2 0xcec43c817b0fbd 0x5ee23f8b950942 0x7d414983850159)))) (q (q (q (w 0x1374140830d03ce 0x90c26f85e11e02 0x1bb40078007006e 0x1bb40bd880f07f6) (w 0x10840d783fb1236 0x10841f3800f05fa 0xf241e789fd07d2 0x202c5fc8c9906f6)) (q (w 0x9e41c081db009a 0xd8c403404d8caa 0x53c1408500815b 0x7cc193861f03ea) (w 0xe04638897b070a 0x12c0268c99001e 0x1341b14045808a 0x3c17e80451006))) (q (q (w 0x61432a884082f7 0x114401817b001e 0x11607f800f05fa 0x200c056c2fd0159) (w 0x5ee007804d00e2 0x21041e483cf0961 0x3c136823c83b7 0x13400780d683cf)) (q (w 0x90a11ec00f05fa 0xfd40b284cb0bc2 0xe041e48815079e 0x200c11e800f05fa) (w 0x1a120b2c17b009a 0x203a136c381000e 0x108426e822d0212 0xc941c0800704da)))))))) (q (q (q (q (q (q (q (w 0x5ac1898d50845b 0x349c448822d0592 0x5ec11e8165114a 0x3c1c082fd008a) (w 0x4240a84045809a 0x108474788d9013a 0x154c0b5826d01be 0xf241f384ff002e)) (q (w 0x1c0388c711122 0x13464c800f0702 0xcbc0dc4109808a 0x5961c083e7063e) (w 0x1c0b280170425 0x28ec04d417b9932 0xfec0308069129a 0x3c32a817b04da))) (q (q (w 0x34c42ac417b9006 0x6e61988b97078a 0x77e030806903bd 0x76c261858313f5) (w 0x76e1e788031476 0x76c09781271a6d 0xc9c2ab83350c8e 0x53c0ef83cd0792)) (q (w 0x10cc25a85530886 0x6e41f38411002e 0x6bc1fd871d129a 0x19542158033102a) (w 0x3c1c0800b1016 0x4240bd88031932 0x50a019c04d008a 0x195408b842b0162)))) (q (q (q (w 0x24d40b280690886 0x5ec0198a4701ce 0x3c1c080450212 0x2092019c04d1932) (w 0x31d2022c281099a 0xe0452380070096 0xb12025c03300e2 0x5f4138829308d2)) (q (w 0x137c40e844f08a2 0xf9c26e82fd0602 0x178c2f58421029a 0xf3c44889fd0446) (w 0x195400582570792 0x12c63a81a71932 0x1c1c08a470066 0x2eda026c1f500e2))) (q (q (w 0x1c41c083c9011e 0x5dc1fc8dc48163 0x90c7818f01095e 0x4261ed8767101e) (w 0x12bc2b385691675 0x10fc450889b08b6 0x203c12c82430676 0x246c0fa895d0252)) (q (w 0x5961ed8767035e 0x5940ab868f01b5 0x37c46c809d0212 0x1d9c05884dd0842) (w 0x1341fd83db0dda 0xf3c4488c71000e 0x291c64c86550792 0x1c41c0804b0066))))) (q (q (q (q (w 0x108426e404d83ea 0xf244488a63022e 0x9ba058c38100e2 0xc1426f831b0486) (w 0x224421083e709ba 0x61c29783c9079e 0xfec37681750292 0x31c46a88d731366)) (q (w 0x1340038c75034e 0x12c64c86550162 0xcc0388381148e 0x14040cd8d388213) (w 0xc6c07e82fd02a2 0xfec37683050192 0xc3410a8eca8193 0xba41fd86ed0502))) (q (q (w 0xfec37681570a02 0x91c231883082a3 0xb8419d82d91136 0x54418d880f0252) (w 0x137400b80df0192 0x42419288d90742 0x6bc1fd891b0d2a 0x61c0a489b30a5e)) (q (w 0x53c0ba8d730312 0x69c058804d1aa2 0x326432a8c75032e 0x224400580070096) (w 0xf241e78c71064e 0xcc0388381148e 0x20c40c988248097 0xbf4022404d9066)))) (q (q (q (w 0xcc64c811101fe 0x572022c38503ea 0x11411383db0ece 0xf3c32a838503ea) (w 0x1161c080710792 0x26945db802309b9 0x1c4058c3c90016 0x326022804b0702)) (q (w 0x32409681330681 0xe041e483cf101e 0x79206fc04b00e2 0x298c09b84dd0332) (w 0x31c4193889101be 0x202c0388381008a 0x26ca06fc0330096 0x354413581099ae6))) (q (q (w 0x31c401980df044e 0x354206fc3810caa 0x1bb41ec41098212 0x91c4f588188223) (w 0x1c7c3bf83351052 0x3f40cd41499016 0x2840a481110526 0x30c20880170886)) (q (w 0x178c15d805f07ce 0xc9c0a6810903ea 0x3264215803318e2 0xbc1e489fd0caa) (w 0x2244025868501f6 0x6fc06f837b000e 0xbe0388381008a 0xbe017821d04d5)))))) (q (q (q (q (q (w 0x17e0d381cb00a1 0x17c0288a210115 0x2074743405180e2 0x57c2bf81d28117) (w 0x17c02881e10ab6 0x12c00386850792 0x19541c08c990856 0xbc06f8071008a)) (q (w 0x664055852680a3 0x3f202fc80b024e 0x3ac09f80c1011a 0xbf401285d70526) (w 0x349c46c808b00be 0x19541e483cf064e 0xcc6b9802f01be 0x354454f816318e2))) (q (q (w 0x1c02586850016 0xe04022805103de 0x191c1b9402580e2 0x45c26e808b096a) (w 0x35cc01280c914c6 0x37c01780511aa2 0xf2402580451932 0x2c0388c711122)) (q (w 0x2b2012c0330702 0xc9c17d81990256 0x1044210880b079a 0x200c01984f909ba) (w 0xbe012838106f6 0xe0401781170791 0x1161c080b0805f 0x36a025c02f08ae)))) (q (q (q (w 0x319c134809d04c2 0xf3c4d284dd009a 0x253444883c9176e 0x291c64c83fb0dda) (w 0xcc1c0804b1016 0x200c51d8655005e 0x13fc0a0404b804a 0x1361c08891005e)) (q (w 0x20c442081d1110d 0x13c402b87ce80a3 0xa4c1ed81230f0a 0x158c0ca814301fa) (w 0x202c136855b0142 0x137400b84490842 0x22c044842b009a 0xf241e789fd1932))) (q (q (w 0xcc1c080070096 0xbc32a80251006 0x10440cc80b2805f 0x45c26e81370842) (w 0x2244017803314c6 0xe041e683270792 0x1de44e985c08097 0x319c4fe8403013a)) (q (w 0xf2432a8a470842 0xcc64c83811122 0x15c40c404d8822 0x1e140cc80850526) (w 0x202c20883db05f6 0x156c05085630892 0x9b418180890116 0x5c02680450046))))) (q (q (q (q (w 0xbc012800b000e 0xc9c32a842b0792 0x32641c08891079a 0x7e200bc04b0066) (w 0x12c00b84dd09be 0x5e1c083c9079e 0x90c125854d0fed 0xf241e783db0f2e)) (q (w 0x13741f384df14c6 0x195400b81bf0702 0x158c16685d48047 0x3c0c7808ae30c96) (w 0x10ac401824304b6 0x49c40783db0ece 0x202c13683a50332 0x22c22384210e3a))) (q (q (w 0xc9c1e788d9035e 0xcc1c083cd0792 0x19540128017037e 0xf22011c0230822) (w 0x8c00b838107ea 0x5e64c83811122 0x94531893304cd 0xbe22184328047)) (q (w 0xfec4a68e171c85 0x1c1e083f31422 0x18401288030066 0x1954215801700d2) (w 0x11b401740459932 0x326402282b50a66 0x941c0800b09ba 0x1bb454d8040805f)))) (q (q (q (w 0x195461583fb06b2 0x1a403080251006 0x8c4998a6309fa 0x25a011c017005e) (w 0x385a017c409144a 0x16bc017404180d2 0x7d402089fd0bd2 0x297c1fd894d1c86)) (q (w 0x1c21086550856 0x18401288030066 0x25a017cc99002e 0x11d41e085e90b5e) (w 0x390c0fa80410d82 0xfec204894d144a 0xbc32a84dd020a 0x200c01983811932))) (q (q (w 0xbe00b8061004a 0x2062022c3c10a21 0x137426f817d063a 0x17742d780f70116) (w 0x1c0fa8045078a 0x18472180410702 0xbc64c83fb129a 0x9440180170caa)) (q (w 0x1b3c2fc404b8066 0x191c40c861704b6 0x17740258411096a 0x100c3bc80230016) (w 0xf141e780f70116 0x390c0fa8041008a 0x202c64c83fb129a 0x9440180610066))))))) (q (q (q (q (q (q (w 0x1c00b802f0caa 0x51c4fc404b8702 0xb341a0834c809b 0x162c317816d0526) (w 0x9a02bc5cd009a 0x494094819914fe 0x12d4268844900ae 0x19540d7871d0822)) (q (w 0xaa013c80b1932 0x137426f83911946 0x44c10181b1004e 0xf3c02585e70ac6) (w 0x147c1e288f90116 0x7d4020804501ee 0x246c4a6874b1c86 0x1c0d783fb0806))) (q (q (w 0x9440183810016 0x5c01e806900c2 0xbc64c86550046 0x158c09e400b8066) (w 0x25340ef814f0ab6 0x9e034880307f6 0x274c40c84870895 0x158c1ed8785101e)) (q (w 0x9c04480f10ab6 0x195464c842b0016 0x8c00b8025000e 0x1e019802f1016) (w 0x2e40786ab0fd5 0x201440981b31931 0x9440180330caa 0x2612003c00701fe)))) (q (q (q (w 0x2c9200bc4cf16c6 0xa42011c541085e 0x3b46b7402582d6 0xae09787b6804f) (w 0x31fa017c1c31015 0x7c2ed403380d6 0x7d409d401f9aba 0x7e0b4801f03e2)) (q (w 0xb6a01ec36f1821 0x6ba01cc2d90072 0xcaa020c329050a 0x15242fd404586a2) (w 0x15dc0a58bc28097 0x17e18789e080af 0x1a6149814f04ed 0xf441da838f0485))) (q (q (w 0x200a035c1af0e16 0xa8c1e1408592f2 0xf0c16983f08113 0x23655481448117) (w 0x2052050cc771005 0x63477540ab82e2 0x39a056c1f103e6 0x15ec26640b188fe)) (q (w 0xc624c80308167 0xcea060c06f1005 0x394c24083930692 0xd1c0f740c389de) (w 0x1352064c2270be6 0xa8c06dc459194e 0x3ae6bc880281bf 0x46008801308c5))))) (q (q (q (q (w 0x19a009c21d1005 0x5cc1f1406785d2 0xfac32f85d681db 0x203207bc2ad04ca) (w 0x202c408880909f6 0x3fe118880281f7 0x1e41b083090349 0x102449783db0dc6)) (q (w 0x42605689e0820b 0x96a053c2e9014d 0x1bdc06341119182 0x20c405388328227) (w 0x7ac03c4117904a 0x4ee35980148247 0xfec09fc1f702fd 0x5061748079033e))) (q (q (w 0x4260b5805f0211 0x1be20a3c2ad1521 0x1dc28b4149891e 0x43c1bf414b8212) (w 0x2c4405410f87e6 0x5463538ac68163 0x34038831512f5 0x11fc58a41578042)) (q (w 0x29e45638a39073a 0x22ca0a8c3f302a2 0x15841e5814f00c2 0x2e9c454844a82bb) (w 0x17a42f281f50ac6 0x254c225415f8c2e 0x1e7437688a7174e 0x57c2d784670f46)))) (q (q (q (w 0x55a0afc61705d2 0x1e20abc3390956 0x25ea09fc3fb027e 0x13c037842b0b52) (w 0x39c405406f9a4e 0x13840b1c47f090e 0x39c19c80f482cb 0x3d6084880281cf)) (q (w 0xe42084c16b0295 0x8ca0a5c3d109de 0x52c152868b0152 0x13e02788028297) (w 0x320b6c4971005 0x2a8a0b9c16b031e 0x5d60038407163a 0x202a0bbc29f1031))) (q (q (w 0xa401b417b84b6 0x53c14980168053 0x27342bc85530c66 0x92455c401781ca) (w 0x54e0a9880282fb 0x165a0bfc0dd03b9 0x200a0c3c19d0b6a 0x1ec729418986ca)) (q (w 0x56e29b815a831b 0xe520c9cea102bd 0x6661c88275069e 0xdea010c0211005) (w 0x66e1f98a2d0e62 0x1ce01b80730051 0x67614d82110dc1 0x53208fc2b9023d)))))) (q (q (q (q (q (w 0x15a0d2c21b0442 0x2e9c1b081f50526 0x6ce2548c2e80af 0x2cda0dcc2c103c5) (w 0x6fe5668a6f0822 0x2be20c6c25f0319 0x32407841c38932 0x1faa064c00f0856)) (q (w 0x274c0e381a1145e 0x14dc1ab41a19032 0x2c204bc811012e 0x6bc48d8265040e) (w 0x16b403e81ba838f 0x377440a41bb833e 0x5ba0e9c80d0f6e 0x90a0edc80b079e))) (q (q (w 0x22a0eec1150dee 0x202c29c87450532 0x8fc2fd82f10822 0x151c30b800513d6) (w 0x1de41fd86d1048e 0x4407740058806 0x15cc40586a9090a 0x17ec2ff86150822)) (q (w 0x256c23f803d072e 0x2054123841f159e 0x246c38588091022 0x28942018779035e) (w 0x3e42c640118812 0x25c253408b8ab6 0x28942018779048e 0x172c0a240978812)))) (q (q (q (w 0x15c43188aa911fa 0x107c2898acf0b62 0x202440a88190daa 0x1e5c3b381af1236) (w 0x32a446140ef87b6 0x10fc1a8820103f6 0x464366869509de 0x67c1fd841f0486)) (q (w 0x10541ba40f9902a 0x10641c683df0076 0x34bc25f83531bb2 0xee0d787290fd6) (w 0x246c01d812d03a5 0x203c2c783af035e 0xee32a880d102a 0xb720efc4f30a99))) (q (q (w 0x200c34582ed052e 0x385c0c0820d1ca6 0xefc19f835103ea 0x4b43db813d00ba) (w 0x11943e981df0fd6 0x1a543b387970482 0xfec1ed891b0da2 0xec4078815035e)) (q (w 0x1762d881de8077 0xec407865503b9 0x1ad41498014827b 0x1f4c054864f0a8e) (w 0x13bc2b181810022 0x3bc07c86cd08ca 0x1d9c09e88130daa 0x90c23f891b0da2))))) (q (q (q (q (w 0x107c0d783fb07b6 0x202440a8115048e 0x122a008c03b101e 0x13cc1798493171a) (w 0x357200ac3db0f2e 0x32640e9403b8022 0x205402e87eb025a 0x6bc1ed891b0f2e)) (q (w 0x203c01d88130022 0x20641fe80888023 0xb1c0e0403b8fa6 0xf3c30a864b0632) (w 0x195469081ed0332 0x163c2e6847f0922 0xf6c3cb81af1236 0x443e9803b0476))) (q (q (w 0xbcc32a80b280bb 0x357402e81290fd6 0x65c64284a280bb 0x89c0d08d6104a6) (w 0x256c12388030bf6 0x1a54408800f012e 0x1de41ed878507f6 0x41c6bd40898806)) (q (w 0x204c09487eb012f 0xfec34a81af0e52 0x2a602e83db0f2e 0x148c40185bf008d) (w 0x1bf41e781bb08fe 0x3264406806303da 0xfec4a6800f0f6e 0x4440980890152)))) (q (q (q (w 0x77a023c05d1022 0x4b432d87eb0b5e 0xf6c3cb8047046e 0xf5c00540478022) (w 0x2e09981290f6e 0x10a031cc9903d9 0x4b43f584f31932 0x22403183d70f6e)) (q (w 0x4440481af0e52 0x10e02e80471026 0x89c007804d04a5 0x11e0cb819f1006) (w 0x4cc3e983fd01bd 0xec64c404d846e 0x1bdc27987eb0252 0xee0218819038e))) (q (q (w 0xf3c112816f0fa5 0x202c6ab8191048a 0x3242bb80e90b22 0x10c0d7891b0076) (w 0x1eda01dc01100ba 0x206402683fd057e 0x3294034802c809b 0x3c215824701e2)) (q (w 0x6440da81da805b 0x15dc01685911aae 0x246c36887d3009a 0x20240d783fb0016) (w 0x4402e80430076 0x30e402584548017 0x466ae82470c2e 0x2da005c00b101d))))))))) (q (q (q (q (q (q (q (q (w 0xee408895b13a6 0x1fac17980b31ab9 0x12e09886550087 0x133454c843b0bfd) (w 0x100c3bc895b048e 0x32644098409144a 0xbcc2a6880d09be 0x90409887eb020e)) (q (w 0x1ca440a88111026 0x1e5c1fd8695035e 0x136005804b07b6 0x4c43f581551ab9) (w 0x20640058655101a 0x14cc2c08a9a80bb 0x18e1f9852b04c6 0x204c123804705b1))) (q (q (w 0x1fac17983fb0d2a 0x1fac083880d1932 0x4c439486950f2e 0x204c0d783fb07b6) (w 0x2c02680478096 0x385c65d809a809b 0x14c405840699006 0x3262044c2a30122)) (q (w 0xf6c3c2808913a6 0x22640c81370fa6 0x10ac61c814f0115 0x253404480691932) (w 0xa8c09c83fb0da2 0x1a640c81370fa6 0x1fac03481071019 0x1ca434a87970262)))) (q (q (q (w 0x204c0d783fb07b6 0x176026800b00ba 0x200a044c1ad1005 0x5a4401408b8352) (w 0x1d60ea80748137 0x200a054c1d50471 0x1c440140b182d6 0x2de0d3880280e3)) (q (w 0x200a06fc3a91005 0x354440140e999fa 0x3e64bd880281df 0x200a08ac6b11005) (w 0x187c40140bd817a 0x4b663588028253 0x3c2099c4e31005 0x348c40140f183aa))) (q (q (w 0x4f616888028273 0x200a0aac5211005 0x94c401416992a2 0x5be397880282d7) (w 0x200a0c0ce1b1005 0x87c4014199842e 0x69e1d388028343 0x200a0d4c22b1005)) (q (w 0xcf440141ad8736 0x6ee16e8802836b 0x200a0e0c26b1005 0x7540ff41d383ce) (w 0x96012880283ab 0x200a056c0ad1005 0x17c40140338066 0x7e00f880280bf))))) (q (q (q (q (w 0x200a084c1091005 0x6e440141a5834a 0x5e00b88028373 0x200a0b9c1731005) (w 0x55c401406f80de 0x1ce039880282af 0x2012072c0e51005 0x14b2005c00f0016)) (q (w 0x65c0a78593062e 0x129c16c827d0526 0xf6c3b3824707e2 0x32641fd86950da2) (w 0x344179860b0c2a 0x4c440587eb026e 0x1a440a824101e6 0x1a632a88130016))) (q (q (w 0x3244e980911031 0x298c51c847f1932 0x1a409b8d0b0fa6 0x136026800b0caa) (w 0x13400581310085 0x1ca434a81068087 0x6bc1fd87eb0f2e 0x204c406813107b6)) (q (w 0x2c021804d00d3 0x12e025800a8087 0x69a026c1370015 0x1b4461c80a30b7e) (w 0x4c43f582f31932 0x204c40c87d30546 0x12c005805d07f6 0x2c0258069009a)))) (q (q (q (w 0x18545c881ba809b 0x1b4434a81f50ac6 0xfec23b81190c16 0x1072029c81500a6) (w 0x14c64c880d0616 0x36a46d587eb05e6 0x202440a82410262 0x12c021851d1026)) (q (w 0x532021c04d0016 0x14e2bb85a70b22 0x14c1fd86d10059 0x12c02180470606) (w 0x3c402804d0016 0x3e08581448017 0x1b244d788a70021 0x20440e886e30dce))) (q (q (w 0x9cc0058161100e 0x2e0c6a540119032 0x201a016c64f0c96 0x35401a40438016) (w 0xb540ac827d01a6 0x34c06a8682806b 0xb6252802c808f 0x153c2dc85630a51)) (q (w 0x11ec23c83270822 0xfec368827d0196 0x10a025c4030e96 0x2052026c58f020a) (w 0x17602180538976 0x12b40254069809a 0x2462c781048097 0x3572051c1350fa5)))))) (q (q (q (q (q (w 0x186428c40c980d2 0x7b437e850f069e 0x1a74086880f1a42 0x9f434480950236) (w 0xa5426680b30072 0xba40ac81f703fa 0x1954408807906c2 0x1e5c37182470122)) (q (w 0xfec34a86d107b6 0x40437e40918086 0xf6c3cb86e309ca 0x97414d8034812b) (w 0x2534140857511be 0x357201ac3fb0da2 0x2f42f440918122 0x2f62de83e906f2))) (q (q (w 0x12cc0e18b930c9d 0x28e4617800281a3 0x32404880bd14b6 0x2ca064cd5d0022) (w 0x1e417482030056 0x32432a80910086 0x25440640b39aba 0x954023827c8193)) (q (w 0x1b8c1b3802c808f 0xb6201877907b6 0xd8401c81d7008d 0x202c174807908ba) (w 0x1a541238043005a 0xfec371894d0da2 0x2cc008804d07b6 0x1faa008cd5d0122)))) (q (q (q (w 0x5e409d402d824e 0x15d461c82e505c6 0x91c1fd86d10bae 0x1a541d686e0808f) (w 0x13617486ed0da2 0x442c78005147d 0x1600588470016 0x20641ed86e303a1)) (q (w 0x166ae80050123 0x2ce00580b9101d 0x15a05cc4e5084d 0x1402bc3db0dc6) (w 0x3574021801100d2 0x61c03d808c800b 0x16cc12080c70c36 0x674408880f12b6))) (q (q (w 0x28941ed87670dc6 0x205408282470812 0x46002800b100e 0x203c40381131029) (w 0x116105804480d3 0x35a03dc0670fa5 0x2c095813505fa 0x46021801100f6)) (q (w 0x347a03dc2e90199 0x299c0d885ad0b9e 0x9cc41f88431082 0x16b41848c38811b) (w 0x33612384a702b2 0xfec4a6800b0119 0x102451284030e96 0x220a046c011000a))))) (q (q (q (q (w 0x23400880050976 0x91c0cf845c81e7 0x4404680f30203 0x9cc00581608023) (w 0x394a046c547008e 0x11438940f386a2 0x205440480790daa 0x1ccc0088547101e)) (q (w 0xa7c00283db0ece 0x185457c4045852a 0x31c690846706ee 0x205417485b10182) (w 0x11403d880f0fa6 0xf6c3cb86e30016 0x11c14e8293020a 0x44021808d0a8e))) (q (q (w 0x114051807a808b 0x2c0218047053a 0xf6c37180110a8e 0xd82008c04300a6) (w 0xf6c371880702ee 0x29c40940458016 0x14e3178047902a 0x140088043008a)) (q (w 0x23602d87b68023 0xd434183090071 0x12c40580d501a6 0x33413e87e304aa) (w 0x1a54368894d02b2 0xa74149824707f6 0x65c6b0816a806b 0xe603c845d03ea)))) (q (q (q (w 0x299c253865d1a3d 0x102451288410346 0xd4026404b848e 0x1401d403590f6) (w 0x10c00882730072 0x142018779048e 0x40401a80508073 0x1b8c139800b0096)) (q (w 0xe400283fb07b6 0xe60098ea6806b 0x203c01dc0951af5 0x12e01a80430122) (w 0x3440e181d91a19 0x1f4c0fa82930972 0x244033807906c2 0x1b8c01a804b0086))) (q (q (w 0x2fda01ac01107b6 0x10a025c9fd150e 0x11401a801100ae 0x1b8c1b08042809b) (w 0x3a4122405187b6 0x2eec24c840b064a 0x1441498ed50eaa 0xd40088045000a)) (q (w 0x40c122404d809a 0x1d545dd8499064a 0x10c18382931daa 0x4402680f10856) (w 0x140228273006a 0x460058068800b 0x62440740358caa 0x11600288051032))))))) (q (q (q (q (q (q (w 0x3740cc404d806a 0x19e14981b70cb2 0x2064403880f02ca 0x2c0028805102a) (w 0x13c4024069809a 0x13400280690856 0x202c060811080d3 0x2c400381750142)) (q (w 0x6b2048c005100a 0x96c0b288c10526 0x203c04881571016 0x201440a8819100e) (w 0x2c02680691aba 0x14402404d800a 0x31c0c1818c80d3 0x256c18385b100f2))) (q (q (w 0x2044403880f1026 0x100c3b3874b102a 0x24601a800b07b6 0x42051c1c102dd) (w 0x5ca008c0911932 0x127c0448eeb0572 0x22605881b901f2 0x22406086550165)) (q (w 0x13400880690012 0x387404781d28123 0x3e4050849f016e 0xa4c183408f8162) (w 0x244047807102e6 0x4403480090592 0x18bc08b4091809a 0x1340488d5d0016)))) (q (q (q (w 0x10e409c40a7800a 0xb0c0c0824f029a 0x3e405080b70552 0x357464c815701ea) (w 0x24400880a70162 0x3040594011809a 0x460488c990022 0x340d28311036d)) (q (w 0x7c094807b02e2 0xfec3768815100e 0x1a400583db0f0a 0x1340608122809b) (w 0x272026c00b100e 0x24625285030242 0x296c0fa81150101 0x1a141bc812d0b56))) (q (q (w 0x7c005800d0122 0x13400881290caa 0x48c403404d80d2 0x2c02680818182) (w 0x1c0a9404d9aba 0x1240db40918142 0x30406b81e905ce 0x152c0a783270122)) (q (w 0x159429b874b1ade 0x204c40888150806 0x440058819100e 0x10b45464091809a) (w 0xa0c057409d81c6 0x29bc392845304fe 0x14cc74784c50b12 0x13ac26d84d709a6))))) (q (q (q (q (w 0x3404e86851cfa 0x8471980070142 0x20400881b9009a 0x206034800b0122) (w 0xba40db813501ad 0x440058807060e 0x2766d083fe8123 0x2443178047100d)) (q (w 0x136040804d0016 0x203403d84170355 0x19544e9806f0a6a 0xb240058d5d009e) (w 0x1a400880e71016 0x335c0d0404f809a 0xf0405f8561024a 0x1b7c0588c5f1d1e))) (q (q (w 0x296c61e82f680df 0x7240e581cd00de 0x106c04587eb0a5a 0x194406814d082e) (w 0x1b5c39089af12aa 0xae41b086e30dca 0x6e403881730526 0x6432a8d5d0112)) (q (w 0x7c164800b009e 0x2c400880e71016 0x15b2027c04d00d2 0xf040b982c30c8a) (w 0x5b42ae80c100e2 0x84005842b011e 0x24400c8069009e 0x18bc023804d0022)))) (q (q (q (w 0x1a402782c90122 0x202c243823a8023 0x6640c806900e6 0x26e40db865500fd) (w 0xba40c984df0006 0x6440783f313a6 0x440058819100e 0x2e545e483248007)) (q (w 0x48419240198366 0xc92023c1b3172a 0xfbc324864f089a 0x1a142d5859f022a) (w 0x240aa82b90032 0x11c0064019817a 0x1a400880710012 0x65405d80fc809b))) (q (q (w 0xc4406c859d081e 0x13e16184b3177e 0x82406782a5001d 0x150c07684bd041e) (w 0x13c3e984890a16 0x1bdc3db86df082e 0x1344058807101a 0x195405e80090016)) (q (w 0xc0dc80190182 0x3e407801100d2 0x28e462f81bd0649 0x3c1f98a5b185e) (w 0x2f40dc80190182 0x1a4008800b0006 0x11a426f81928007 0x11440383f305d2)))))) (q (q (q (q (q (w 0xc008800b1032 0x660278142801f 0x11c1a283cb07ee 0x1c0068a2d0016) (w 0x84008800f1c66 0x2c82026c0690006 0xc719804d07d2 0x2c00c404d8022)) (q (w 0xe408f814c8033 0x6419183e90096 0x8402680c10dbe 0x3c0018e330372) (w 0x38cc03180690022 0xe0088003001e 0x141c64c80550a11 0xa040cd81f50dbe))) (q (q (w 0x201c1748d5d008a 0x1a400880030016 0x53400980a2801f 0x3200cc0110266) (w 0xc2022c09d00aa 0x3fc0a640318852 0x94401889fd0072 0x1b7c6ae8c990126)) (q (w 0x32640498019008a 0xc00780091aba 0x1bda001c0690022 0x26e423f84df1472) (w 0x19c007c2e91282 0xb2440c89d30caa 0xc603480030022 0x5cc174829304f5)))) (q (q (q (w 0x84164800713a6 0xc4215855d0ac6 0xe640c800300d2 0x5cc14989d3001d) (w 0xc401082c90022 0xe440c800300d2 0x3bc2f180de801f 0x15745298b67001e)) (q (w 0x2c400880310856 0xb7a007c0690006 0x32940a6842b0026 0x4400780250372) (w 0x3e03480030162 0xe4c407832702a1 0x32c165822907c6 0xb24006825102d2))) (q (q (w 0x20646ae81a90526 0xadc1544013901a 0x4c038801901ea 0x1b8c37587151236) (w 0x6a414982c906c2 0x32640ab880b0042 0x1a4008800f1aba 0xf0416740138006)) (q (w 0x947188085015a 0x3c0d480130aee 0x4403480030162 0x203c09388c08007) (w 0xef40db87eb0256 0x204410282ef003a 0x2c40a8819100e 0x13c4015400f8006))))) (q (q (q (q (w 0x2c403812b036e 0x80c09a87b68023 0xb9c0a385a30fa6 0x206400180110fd6) (w 0x2c1ed86e3100e 0x81c32a8d208023 0x246c40c80291016 0x203c0028805035e)) (q (w 0x327c3db40138022 0x1b8c403801300da 0x44407803707b6 0x1440288190006) (w 0x2942cc40138016 0x96c1e78ac106d6 0x289401483331016 0x4440780370106))) (q (q (w 0x144028819001e 0xc0098813033e 0x1b40ea400f8016 0xdc009800f00c2) (w 0xfec4a68011101e 0xc00288051032 0xba426c400f8016 0x58c6ae86551a42)) (q (w 0x3c40c8807101e 0x12411440138016 0x203420b815f07ba 0xfcc08786551016) (w 0x201c6ae84bb102a 0x2c001800f1032 0xdac52840138026 0x67c19c893502ba)))) (q (q (q (w 0x30c000810c8033 0x264345869b0d3e 0x6140fb81fd18c6 0x11741f184931782) (w 0x202c174807901ee 0x253451283cf0032 0x11f438e891b0dc6 0xf6c1fd8409038e)) (q (w 0x4c409819f035e 0x58c0028003100e 0x60058819001e 0x60008011101d) (w 0x1a12007c05d0005 0xfdc1f48075008e 0x327c3e340118012 0x34008836b0982))) (q (q (w 0x260cf800907ee 0x201c00086550191 0xcda008c80f0016 0xf6c37180070012) (w 0x1a425185af0192 0x2c4038001001e 0x204c0cf8811101e 0x401d80030022)) (q (w 0x1e407800b100e 0x2032004c057100d 0x24008cc990172 0x2c403880f000e) (w 0x98a003c00f0002 0x261f9852b185e 0x59c1bd80870151 0x8640c88bed0856)))))))) (q (q (q (q (q (w 0xfcc00485770a1a 0x1c8c20d808c8013 0x1e5c0418695193e 0xf6c00d880d0dc6) (w 0x4fa004c8070012 0x504409401385d2 0xc00280091aba 0x1c007800b100e)) (q (w 0x3ca000c00100d2 0xf5420f811904be 0x37f42ec88150422 0xf54409824105d2) (w 0x10c40a880f1012 0x145a001c001006a 0x9c405814f013e 0x202432a8813023a))) (q (q (w 0x205440888190aca 0x40348413118a 0x3ec09a8228800f 0xc00380171016) (w 0x1edc0348413118a 0x202440c85651b9e 0x440883db0ece 0x1e0058807102a)) (q (w 0x202c70882ad0155 0x206432a8813023a 0x1e1440a8809100e 0x2314005881107b6) (w 0x1c00080690826 0x38440a3805a8013 0x1c0658009005e 0x1d9c38e8dcf0f6e)))) (q (q (q (w 0xf6c0d785650dc6 0x20644038809102a 0x2c00080031022 0x4404400780d2) (w 0x2b6426f81c48013 0x204c29b81bf0802 0x1e5c1fd86ed094a 0x1ec201877907b6)) (q (w 0x2c1fd86ed0086 0x1c00180010caa 0x109425b400f9022 0x6e454682350af2) (w 0x1c03480e5094a 0x5e00780030002 0x663f5841b1019 0x26441dd8d4b096d))) (q (q (w 0xc2528019025e 0x1ca400b80e30002 0xfec0d787970d2a 0x3c003806907b6) (w 0xa4c17e85d6801f 0x330a00bc00b051e 0x161423f864f0526 0x53c2b180170196)) (q (w 0x2419484630a96 0x231409788130a6e 0x19541fd86ed0826 0x2c03d400980d2) (w 0x10c00483fb0dda 0xc003800f1016 0x106c3f540079022 0x1a54001880d025e))))) (q (q (q (q (w 0x1ca41ed879707f6 0x201a003c007035e 0x1bb4005800700f6 0x51c3e9400787f6) (w 0x201c09781350fd6 0x1edc1fd86ed0016 0x104c2b2899f1b9e 0x20644038809102a)) (q (w 0xe00080030016 0xc6ae80530085 0xe02e8811000e 0xf6c37182e90189) (w 0x144028815100e 0xa3a001c0030016 0xca003c0dd0136 0xff406d4009836a))) (q (q (w 0x15d40fa812f101e 0xc09381b71032 0x2b2007c00b100e 0x1c0bf853f039e) (w 0xee412d847f1016 0x201440781b5006e 0x203c1eb8819000a 0x1edc00088090256)) (q (w 0x6dc1b04007801e 0x201c1ed86e3000e 0x123c46140078016 0xa9c15582e5092a) (w 0x1ac14083b9002f 0xf5c101881909e2 0x1edc65d8809101e 0x6600588070002)))) (q (q (w 0x4ac00dc1b709e1 0x1edc40380070032 0x4f2003c00b001e 0x3574077800d0046) (w 0x5a408480e900ee 0x4070805f01ea 0x1440280b10006 0x4ac40783d702f6)) (w 0x1edc00088091032 0x3c007001e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,207),(1,240),(2,55),(3,136349979189294),(4,72844532793208556596502574),(5,193),(7,16644284561),(8,9187564043218797207617),(9,513446095272402986),(10,136901546483741),(11,36573585112554984828280889),(13,1116976274834055185),(15,129204898291758),(22,10268844060),(27,1035928528602734689),(29,136896848863297),(30,1630361895557521419),(31,995415378846400626),(32,463918595677175822),(40,56),(43,1121528813869490241),(44,75264524615082871705182392),(53,53331616178190),(60,532528),(65,3408064),(70,15099723792),(74,136895707963457),(75,14021083914121306267677),(88,127005875298350),(90,1040432123062132782),(100,136903828185153),(116,132503232192558),(117,1067481766359777326),(119,96768164454446),(131,14021083914120836374557),(164,15053088153034193207368),(165,871539107022911697247392825369),(173,931039112868096022658864177225),(190,284757340794183633016312881162),(193,1612345298024603689),(195,199018786078765),(197,72846267147486191104483442),(199,828762947891388531),(200,1121528813870252208),(217,1121528812796452979),(219,136349642924089),(279,136903627563161),(294,9664208943),(306,6510313560),(320,4362567728),(378,9187564044875917033643),(389,128657490829387),(429,66528171753501),(432,21475369016),(476,136354474950736),(493,413),(509,432),(513,420),(521,424),(525,14021083914121373245469),(561,517972787932479526),(563,208914994790460),(590,66526963794000),(595,58827899027503),(627,3948067152569081397327),(630,1837521980522823709),(642,175926222954521),(649,1585333595798102089),(653,75264118786712700137881800),(662,96768433111086),(670,4206335084795594637352),(674,2914878330610391531537),(698,4362534960),(717,9187564043223428407410),(733,33853944816841031007174696),(747,4362567736),(837,224853617901608),(842,3547451),(884,3506368),(892,224306009833544),(900,3481935),(913,3416411),(914,1121523865665241272),(1107,3449209),(1122,3481959),(1151,132506722082992),(1165,3514721),(1175,3416379),(1194,3416445),(1197,128650578813027),(1257,16643956851),(1298,3416427),(1403,75264118786712700272099528),(1612,1794162),(1615,175926222905361),(1629,113259361722383),(1667,132503232192657),(1710,1925234),(1716,100949106403997718168330257),(1722,126457662332999),(1813,933994)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2386730 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x201c00381b700a1 0x5c14040078016 0x20641dc857500d6 0x4ac40783d7101e) (w 0x80c0008cbb1012 0x3c3db8807000e 0x1edc003801b0016 0x1e0058807001e)) (q (w 0x203a004c009006d 0x1be2004c009026a 0x13dc27a85bb02b6 0x17344e9835b08ce) (w 0x231404189551022 0x1a2c20188a70826 0x6dc00487b70412 0xa040018005100a))) (q (q (w 0xb9c2eb82ab054e 0x260058819100e 0x246ae80971025 0x20c497872312aa) (w 0x2d414040098016 0x2440382e70bae 0x2c40280070fd6 0xf440a44009800a)) (q (w 0x144c276849d04ca 0x1edc3458135101e 0xa9c155820303ee 0x1ba42eb82811236) (w 0x202440382e71032 0x175c0db80010016 0x201c00387eb05ce 0x62a003c00b0012)))) (q (q (q (w 0x52a004cc99007e 0x256c1b081870306 0x1ccc37186551026 0x32420988c507b6) (w 0x201c0418a250076 0x204400088090016 0x14402822f0fa6 0xa4c02c400f800e)) (q (w 0x6cc1b0851b15ee 0x203c25288070006 0x2c1ed86e3001e 0x2200bc0070002) (w 0x5c25280030002 0x26003800f101e 0x53c2b180eb0bcd 0x204c4ad84630a96))) (q (q (w 0x1e440681f50caa 0x23140058807012a 0x201c01d80030826 0xf40be400f8016) (w 0x1f4a00bc4a708c6 0xa4c0a58015005a 0x1e41b081f703fa 0xf6c39986e3100e)) (q (w 0x3c6b487b70016 0x1c20987091aea 0x202c40880011012 0x23fc392400f8012) (w 0x63c077800c802b 0x153c4ad814f003e 0xa4c00a85630a96 0x201c03c836103ea))))) (q (q (q (q (w 0x202c6ba88110016 0x104c46283db0dc6 0x3c40780010012 0x1c0018005100a) (w 0x1e403e808c801b 0x203427381070082 0x357464c88130616 0x20444048807001a)) (q (w 0x1a541ed87971016 0x24041872307f6 0x3c40780010016 0x204c4ad8016801b) (w 0x106c282880d0caa 0x4bc09a87eb0fa6 0x1e464f81f70f6e 0x2044404880705d2))) (q (q (w 0x1e5c371880b1aea 0x1c8c1fd869507b6 0x2c0048083144a 0x34007880f0002) (w 0x141429e8550802b 0x7dc0fe819f03ae 0x4d403c80130fa6 0x203c0068015049a)) (q (w 0x104c37188c5001e 0x244058d7507b6 0x1400588071022 0x15c00140098002) (w 0x2c40380070012 0x3a417a852c801b 0x3e2cd8d5d0162 0x6442028011101d)))) (q (w 0xba42a287b71a0e 0x38ac2cd800f033e 0x20144038809001a 0x4002800b0012) (w 0x70006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h29 h31 h55 h59 h79 h80 h125 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have good : Claims4 f s2386730 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3959,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1189,Z2055,(R u125 Z2943 125)⟩,⟨⟨(R u80 Z381 80),Z4156,(R u80 Z381 80),(R u80 Z381 80)⟩,Z1370,Z2224,(R u63 Z3274 63)⟩,⟨(R u29 Z624 29),(R (R Z1549 u93 93) u126 126),Z2364,Z3665⟩,⟨(R u18 Z983 18),Z1893,Z2690,Z3849⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4030,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1214,Z2091,(R Z2989 u50 50)⟩,⟨(R u65 Z441 65),Z1403,Z2253,Z3452⟩,⟨(R Z695 u16 16),(R u98 Z1736 98),Z2456,Z3733⟩,⟨Z1039,(R u98 Z1942 98),(R u125 Z2735 125),Z3878⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4074,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u29 Z1236 29),(R u34 Z2134 34),Z3112⟩,⟨Z501,Z1429,Z2276,Z3542⟩,⟨(R u80 (R Z827 u79 79) 80),(R Z1794 u97 97),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3765⟩,⟨(R u82 Z1103 82),Z1991,Z2789,Z3907⟩⟩,⟨⟨⟨Z300,Z4121,Z300,Z300⟩,(R u82 Z1316 82),Z2183,(R u62 Z3197 62)⟩,⟨Z548,Z1500,Z2330,Z3613⟩,⟨Z948,(R u98 Z1838 98),(R (R Z2646 u119 119) u123 123),Z3813⟩,⟨Z1156,Z2029,Z2901,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3969 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1196,Z2060,Z2948⟩,⟨⟨(R u80 Z388 80),Z4162,(R u80 Z388 80),(R u80 Z388 80)⟩,(R (R Z1389 u95 95) u123 123),Z2230,Z3327⟩,⟨(R u29 Z637 29),Z1617,(R Z2378 u126 126),Z3684⟩,⟨(R u82 Z999 82),(R Z1903 u97 97),(R Z2696 u114 114),Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1218,Z2100,Z3007⟩,⟨(R u65 Z449 65),Z1410,Z2257,Z3489⟩,⟨(R u80 Z815 80),Z1763,(R Z2461 u16 16),Z3739⟩,⟨Z1053,(R u98 Z1949 98),Z2745,Z3882⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4103,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u29 Z1254 29),(R u98 Z2152 98),(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z510 u66 66),Z1436,(R Z2299 u61 61),Z3572⟩,⟨(R u82 Z907 82),(R u34 Z1800 34),Z2598,Z3786⟩,⟨(R u82 Z1113 82),(R (R Z2008 u111 111) u119 119),(R (R Z2804 u114 114) u126 126),Z3913⟩⟩,⟨⟨⟨Z330,Z4128,Z330,Z330⟩,(R u82 Z1325 82),(R Z2195 u59 59),(R u62 (R Z3201 u61 61) 62)⟩,⟨(R Z560 u79 79),(R u62 (R u29 Z1504 29) 62),(R u62 Z2339 62),Z3617⟩,⟨Z960,Z1850,Z2654,Z3827⟩,⟨(R Z1176 u95 95),Z2040,(R (R Z2909 u119 119) u128 128),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z3975 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1200,Z2064,Z2958⟩,⟨Z402,(R (R Z1393 u95 95) u123 123),Z2236,Z3335⟩,⟨Z653,(R (R Z1631 u16 16) u31 31),(R u63 Z2388 63),Z3704⟩,⟨(R u82 Z1010 82),(R u34 Z1911 34),Z2706,Z3864⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4045,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1225,(R Z2112 u97 97),Z3085⟩,⟨Z459,Z1415,Z2262,Z3496⟩,⟨(R u80 Z819 80),Z1778,(R u80 Z2479 80),Z3757⟩,⟨(R (R Z1071 u81 81) u93 93),Z1969,(R u62 Z2755 62),Z3886⟩⟩,⟨⟨⟨Z244,Z4109,Z244,Z244⟩,Z1277,(R u98 Z2161 98),(R u127 (R u125 Z3161 125) 127)⟩,⟨Z522,Z1444,(R u125 Z2308 125),Z3579⟩,⟨Z922,(R u34 Z1813 34),(R (R Z2620 u55 55) u59 59),Z3792⟩,⟨(R u82 Z1120 82),Z2013,Z2875,Z3918⟩⟩,⟨⟨⟨Z342,Z4135,Z342,Z342⟩,Z1337,Z2205,(R u63 (R u62 Z3266 62) 63)⟩,⟨(R u80 Z596 80),(R u62 (R u29 Z1509 29) 62),Z2344,Z3632⟩,⟨(R Z964 u81 81),Z1872,Z2665,Z3831⟩,⟨(R (R Z1180 u95 95) u119 119),Z2044,Z2920,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z3979 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1210,Z2080,(R u62 Z2971 62)⟩,⟨(R u1 Z423 1),Z1398,Z2242,Z3397⟩,⟨(R (R Z670 u79 79) u93 93),(R u80 Z1649 80),(R u63 Z2399 63),Z3719⟩,⟨(R u29 Z1025 29),(R u98 Z1932 98),(R (R Z2724 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4068,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1229,Z2117,(R Z3093 u59 59)⟩,⟨Z488,Z1424,Z2268,Z3536⟩,⟨(R u80 Z823 80),Z1789,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3761⟩,⟨(R u18 Z1081 18),(R Z1983 u55 55),(R u62 Z2768 62),Z3900⟩⟩,⟨⟨⟨Z276,Z4115,Z276,Z276⟩,Z1288,Z2171,(R u62 Z3192 62)⟩,⟨Z541,(R (R (R u29 Z1469 29) u31 31) u61 61),(R u125 Z2321 125),Z3591⟩,⟨Z935,(R u98 Z1828 98),(R (R Z2641 u119 119) u123 123),Z3803⟩,⟨(R (R Z1151 u31 31) u55 55),Z2021,(R Z2883 u55 55),Z3928⟩⟩,⟨⟨⟨(R Z350 u79 79),Z4139,(R Z350 u79 79),(R Z350 u79 79)⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2219 u111 111) u123 123),(R u63 Z3270 63)⟩,⟨(R u80 Z608 80),(R u62 Z1516 62),Z2356,Z3641⟩,⟨(R u18 Z971 18),Z1881,Z2679,Z3837⟩,⟨Z1185,Z2051,(R (R Z2933 u59 59) u61 61),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3963 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1190,Z2056,(R u125 Z2944 125)⟩,⟨⟨(R u80 Z384 80),Z4158,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1375,Z2226,Z3317⟩,⟨Z625,(R (R Z1550 u93 93) u126 126),Z2368,Z3680⟩,⟨(R u18 Z985 18),Z1894,Z2691,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1215,Z2093,Z2994⟩,⟨(R u65 Z443 65),Z1404,Z2254,Z3456⟩,⟨(R u80 Z699 80),(R u98 Z1739 98),(R Z2458 u16 16),Z3735⟩,⟨(R u29 Z1043 29),(R u98 Z1943 98),Z2736,Z3879⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4075,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u29 Z1242 29),(R u98 Z2145 98),Z3113⟩,⟨Z504,Z1430,Z2280,Z3543⟩,⟨(R u80 (R Z828 u79 79) 80),(R Z1795 u97 97),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3773⟩,⟨(R u82 Z1107 82),Z1997,Z2795,Z3908⟩⟩,⟨⟨⟨Z303,Z4122,Z303,Z303⟩,(R u82 Z1319 82),(R Z2191 u59 59),(R u62 (R Z3198 u61 61) 62)⟩,⟨Z554,(R u29 Z1501 29),Z2331,Z3614⟩,⟨Z950,(R u98 Z1839 98),Z2647,Z3816⟩,⟨Z1158,Z2030,Z2904,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3970 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1197,Z2061,(R u125 Z2955 125)⟩,⟨⟨Z395,Z4163,Z395,Z395⟩,(R (R Z1390 u95 95) u123 123),Z2231,Z3328⟩,⟨(R u29 Z638 29),(R Z1628 u31 31),(R Z2379 u126 126),Z3686⟩,⟨(R u82 Z1000 82),Z1905,(R Z2697 u114 114),Z3861⟩⟩,⟨⟨⟨Z146,Z4040,Z146,Z146⟩,Z1222,Z2102,(R (R Z3016 u114 114) u126 126)⟩,⟨(R u65 Z450 65),Z1412,Z2258,Z3491⟩,⟨(R u80 Z816 80),Z1766,Z2472,Z3741⟩,⟨Z1059,(R u98 Z1950 98),(R u125 Z2746 125),Z3883⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4104,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1259 u17 17),(R u98 Z2154 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z512,Z1438,(R Z2300 u61 61),Z3574⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),(R (R Z2615 u55 55) u59 59),Z3787⟩,⟨(R u82 Z1114 82),(R (R Z2009 u111 111) u119 119),(R (R Z2805 u114 114) u126 126),Z3914⟩⟩,⟨⟨⟨Z332,Z4129,Z332,Z332⟩,(R u82 Z1328 82),(R Z2196 u59 59),(R u63 Z3235 63)⟩,⟨(R Z564 u79 79),(R u29 Z1506 29),(R u62 Z2341 62),Z3618⟩,⟨Z961,Z1852,Z2655,Z3828⟩,⟨(R (R Z1177 u95 95) u119 119),Z2041,(R (R Z2910 u119 119) u128 128),(R (R Z3940 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z3976 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1201,Z2067,(R Z2962 u123 123)⟩,⟨Z406,Z1394,Z2239,Z3337⟩,⟨(R (R Z665 u79 79) u93 93),(R Z1632 u16 16),(R u63 Z2390 63),Z3706⟩,⟨(R u82 Z1011 82),(R u34 Z1916 34),Z2710,Z3866⟩⟩,⟨⟨⟨Z194,Z4046,Z194,Z194⟩,Z1226,(R Z2114 u97 97),Z3087⟩,⟨Z460,Z1418,Z2265,Z3498⟩,⟨(R u80 Z820 80),Z1779,(R (R Z2482 u111 111) u128 128),Z3758⟩,⟨(R (R Z1074 u81 81) u93 93),(R Z1979 u55 55),(R u62 Z2761 62),Z3895⟩⟩,⟨⟨⟨Z247,Z4110,Z247,Z247⟩,(R (R Z1282 u81 81) u93 93),(R u98 Z2163 98),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z528,Z1446,(R u125 Z2310 125),Z3582⟩,⟨Z924,Z1824,Z2623,Z3799⟩,⟨Z1126,Z2016,Z2878,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨Z345,Z4136,Z345,Z345⟩,Z1341,Z2211,(R u63 (R u62 Z3267 62) 63)⟩,⟨(R u80 Z597 80),(R u62 (R u29 Z1510 29) 62),(R u62 Z2345 62),Z3635⟩,⟨(R Z966 u81 81),(R Z1874 u33 33),(R Z2671 u50 50),Z3832⟩,⟨(R (R Z1181 u95 95) u119 119),Z2045,Z2921,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4017,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1211,Z2083,(R u62 Z2972 62)⟩,⟨(R u1 Z426 1),Z1399,Z2243,Z3428⟩,⟨Z671,(R (R Z1654 u95 95) u128 128),(R Z2404 u15 15),Z3721⟩,⟨Z1027,(R u98 Z1936 98),(R (R Z2726 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4069,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1231,(R u34 Z2122 34),(R Z3094 u59 59)⟩,⟨Z489,Z1425,Z2269,Z3538⟩,⟨(R u80 (R Z824 u79 79) 80),Z1790,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3762⟩,⟨(R u18 Z1087 18),(R Z1984 u55 55),(R Z2776 u50 50),Z3901⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4118,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z1290 18),Z2175,(R u62 Z3194 62)⟩,⟨Z542,(R (R (R u29 Z1470 29) u31 31) u61 61),(R u125 Z2322 125),Z3594⟩,⟨Z936,(R u98 Z1829 98),(R (R Z2642 u119 119) u123 123),Z3805⟩,⟨(R (R Z1153 u31 31) u55 55),Z2025,(R Z2884 u55 55),Z3929⟩⟩,⟨⟨⟨(R Z351 u79 79),Z4153,(R Z351 u79 79),(R Z351 u79 79)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2221 u111 111) u123 123),(R u63 Z3271 63)⟩,⟨(R u80 Z610 80),Z1538,Z2357,Z3642⟩,⟨(R u18 Z972 18),Z1882,Z2680,Z3839⟩,⟨Z1186,Z2052,(R (R Z2934 u59 59) u61 61),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z3964 u15 15) u79 79),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1191,Z2057,(R u125 Z2945 125)⟩,⟨⟨Z386,Z4159,Z386,Z386⟩,Z1381,Z2228,Z3318⟩,⟨(R u29 Z626 29),(R (R Z1551 u93 93) u126 126),Z2370,Z3682⟩,⟨(R u82 Z997 82),(R Z1900 u97 97),Z2693,Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4035,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1216,Z2094,Z2995⟩,⟨(R u65 Z446 65),Z1406,Z2255,Z3458⟩,⟨Z722,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2459 u16 16),Z3737⟩,⟨(R Z1046 u17 17),(R u98 Z1944 98),(R u125 Z2743 125),Z3880⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4076,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u29 Z1247 29),(R u98 Z2148 98),Z3117⟩,⟨(R Z507 u66 66),Z1432,Z2283,Z3547⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1796 u97 97),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3774⟩,⟨(R u82 Z1108 82),(R (R Z2005 u111 111) u119 119),(R (R Z2801 u114 114) u126 126),Z3909⟩⟩,⟨⟨⟨Z310,Z4124,Z310,Z310⟩,(R u82 Z1322 82),(R Z2193 u59 59),(R u62 (R Z3199 u61 61) 62)⟩,⟨Z558,(R u29 Z1502 29),(R u62 Z2332 62),Z3615⟩,⟨Z951,(R u98 Z1840 98),Z2652,Z3823⟩,⟨Z1161,Z2031,(R (R Z2906 u119 119) u128 128),Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z3971 u15 15) u79 79),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1198,Z2062,(R u125 Z2956 125)⟩,⟨⟨(R u80 Z397 80),Z4165,(R u80 Z397 80),(R u80 Z397 80)⟩,(R Z1391 u123 123),Z2233,Z3331⟩,⟨(R Z640 u15 15),(R (R Z1629 u16 16) u31 31),(R Z2380 u126 126),Z3688⟩,⟨(R u82 Z1007 82),(R u34 Z1906 34),(R Z2699 u114 114),Z3862⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4041,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1223,Z2103,(R (R Z3017 u114 114) u126 126)⟩,⟨(R u65 Z452 65),Z1413,Z2259,Z3493⟩,⟨(R u80 Z817 80),(R Z1769 u33 33),(R u80 Z2474 80),Z3752⟩,⟨Z1065,Z1955,(R Z2749 u119 119),Z3884⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4105,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1264,(R u98 Z2157 98),(R Z3121 u123 123)⟩,⟨Z516,Z1439,(R Z2302 u61 61),Z3575⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1802 34),(R (R Z2616 u55 55) u59 59),Z3789⟩,⟨(R u82 Z1115 82),(R (R Z2010 u111 111) u119 119),Z2859,Z3915⟩⟩,⟨⟨⟨Z333,Z4130,Z333,Z333⟩,(R u82 Z1329 82),Z2198,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z565,(R u62 (R u29 Z1507 29) 62),Z2342,Z3619⟩,⟨Z962,Z1866,Z2656,Z3829⟩,⟨(R Z1178 u119 119),Z2042,(R Z2911 u128 128),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z3977 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1202,Z2070,Z2965⟩,⟨(R u1 Z417 1),Z1395,Z2240,Z3339⟩,⟨(R (R Z667 u79 79) u93 93),(R u80 Z1644 80),(R u63 Z2394 63),Z3716⟩,⟨(R u82 Z1012 82),(R u34 Z1917 34),(R (R Z2721 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4048,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1227,(R Z2115 u97 97),Z3091⟩,⟨Z472,Z1421,Z2266,Z3506⟩,⟨(R u80 Z821 80),Z1780,Z2488,Z3759⟩,⟨Z1076,(R Z1981 u55 55),(R u62 Z2762 62),Z3896⟩⟩,⟨⟨⟨Z249,Z4111,Z249,Z249⟩,(R (R Z1286 u81 81) u93 93),Z2166,(R u127 (R u125 Z3164 125) 127)⟩,⟨Z532,(R u29 Z1452 29),(R u125 Z2312 125),Z3585⟩,⟨Z926,(R u98 Z1826 98),Z2624,Z3800⟩,⟨Z1129,Z2019,(R Z2880 u55 55),Z3923⟩⟩,⟨⟨⟨(R Z347 u79 79),Z4137,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1343,(R (R Z2217 u111 111) u123 123),(R u63 (R u62 Z3268 62) 63)⟩,⟨(R u80 Z598 80),(R u62 Z1513 62),(R u62 Z2348 62),Z3637⟩,⟨(R Z967 u81 81),(R Z1875 u33 33),(R Z2673 u50 50),Z3833⟩,⟨Z1182,Z2046,Z2922,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4019,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1212,(R Z2086 u33 33),(R u62 Z2977 62)⟩,⟨(R u65 Z434 65),Z1400,Z2250,Z3441⟩,⟨Z680,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2435,Z3722⟩,⟨(R u29 Z1032 29),(R u98 Z1937 98),(R u125 Z2731 125),Z3876⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4070,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1234,(R u34 Z2125 34),(R Z3096 u59 59)⟩,⟨Z491,Z1426,Z2271,Z3539⟩,⟨(R u80 (R Z825 u79 79) 80),Z1791,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3763⟩,⟨(R u18 Z1089 18),Z1985,Z2782,Z3903⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4119,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1299 18),Z2177,(R u62 Z3195 62)⟩,⟨Z546,(R (R (R u29 Z1471 29) u31 31) u61 61),(R Z2324 u111 111),Z3595⟩,⟨Z937,(R u98 Z1836 98),(R Z2643 u119 119),Z3806⟩,⟨(R (R Z1154 u31 31) u55 55),Z2027,Z2897,Z3930⟩⟩,⟨⟨⟨Z363,Z4154,Z363,Z363⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),(R u63 Z3272 63)⟩,⟨Z615,Z1540,Z2359,Z3654⟩,⟨(R u18 Z974 18),Z1887,Z2681,Z3840⟩,⟨Z1187,Z2053,(R (R Z2935 u59 59) u61 61),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3966 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1192,Z2059,Z2946⟩,⟨⟨(R u80 Z387 80),Z4160,(R u80 Z387 80),(R u80 Z387 80)⟩,(R Z1388 u95 95),Z2229,Z3325⟩,⟨(R u29 Z628 29),Z1606,(R Z2376 u126 126),Z3683⟩,⟨(R u82 Z998 82),(R Z1901 u97 97),(R Z2695 u114 114),Z3859⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1217,Z2097,Z3001⟩,⟨(R u65 Z447 65),Z1407,Z2256,Z3488⟩,⟨(R u80 Z814 80),Z1746,(R Z2460 u16 16),Z3738⟩,⟨Z1052,(R u98 Z1948 98),(R u125 Z2744 125),Z3881⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4077,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1248 29),(R u98 Z2151 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z509 u66 66),Z1433,(R Z2297 u61 61),Z3553⟩,⟨(R u82 Z906 82),Z1799,Z2594,Z3784⟩,⟨(R u82 Z1109 82),(R Z2006 u111 111),(R Z2802 u114 114),Z3912⟩⟩,⟨⟨⟨Z329,Z4127,Z329,Z329⟩,(R u82 Z1323 82),(R Z2194 u59 59),(R u62 (R Z3200 u61 61) 62)⟩,⟨(R Z559 u79 79),(R u29 Z1503 29),Z2333,Z3616⟩,⟨Z952,(R u98 Z1841 98),Z2653,Z3826⟩,⟨Z1167,Z2039,(R (R Z2907 u119 119) u128 128),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3972 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1199,Z2063,(R u125 Z2957 125)⟩,⟨(R u80 Z399 80),(R (R Z1392 u95 95) u123 123),Z2235,Z3333⟩,⟨Z651,(R (R Z1630 u16 16) u31 31),(R u63 Z2385 63),Z3697⟩,⟨(R u82 Z1009 82),(R u34 Z1910 34),Z2700,Z3863⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4044,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1224,Z2106,Z3071⟩,⟨Z455,Z1414,Z2261,Z3495⟩,⟨(R u80 Z818 80),Z1777,(R u80 Z2476 80),Z3756⟩,⟨(R (R Z1070 u81 81) u93 93),Z1958,Z2753,Z3885⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4108,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1265,(R u98 Z2160 98),(R (R Z3122 u123 123) u128 128)⟩,⟨Z521,Z1441,Z2307,Z3577⟩,⟨Z917,(R u34 Z1810 34),(R (R Z2619 u55 55) u59 59),Z3791⟩,⟨(R u82 Z1119 82),Z2011,Z2872,Z3916⟩⟩,⟨⟨⟨Z336,Z4131,Z336,Z336⟩,(R u82 Z1332 82),Z2200,(R u63 (R u62 Z3265 62) 63)⟩,⟨(R u80 Z592 80),(R u29 Z1508 29),(R u62 Z2343 62),Z3620⟩,⟨Z963,Z1868,Z2664,Z3830⟩,⟨(R (R Z1179 u95 95) u119 119),Z2043,Z2912,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z3978 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1203,Z2076,(R u62 Z2966 62)⟩,⟨(R u1 Z421 1),Z1397,Z2241,Z3341⟩,⟨(R (R Z668 u79 79) u93 93),(R u80 Z1646 80),(R u63 Z2396 63),Z3718⟩,⟨Z1023,(R u34 Z1922 34),(R (R Z2722 u55 55) u61 61),Z3873⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4067,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1228,(R Z2116 u97 97),(R Z3092 u59 59)⟩,⟨Z478,Z1423,Z2267,Z3521⟩,⟨(R u80 Z822 80),Z1781,Z2499,Z3760⟩,⟨(R u18 Z1077 18),(R Z1982 u55 55),(R u62 Z2767 62),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z262,Z4112,Z262,Z262⟩,(R (R Z1287 u81 81) u93 93),Z2170,(R (R u125 (R Z3175 u93 93) 125) u126 126)⟩,⟨(R Z533 u15 15),(R u29 Z1464 29),(R u125 Z2319 125),Z3589⟩,⟨Z934,(R u98 Z1827 98),Z2630,Z3801⟩,⟨Z1130,Z2020,(R Z2881 u55 55),Z3925⟩⟩,⟨⟨⟨(R Z348 u79 79),Z4138,(R Z348 u79 79),(R Z348 u79 79)⟩,(R (R Z1363 u31 31) u59 59),(R Z2218 u111 111),(R u63 Z3269 63)⟩,⟨Z607,(R u62 Z1515 62),(R u62 Z2349 62),Z3639⟩,⟨(R Z969 u81 81),Z1880,Z2678,Z3835⟩,⟨Z1184,Z2047,Z2932,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4025,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1213,(R Z2089 u33 33),(R u62 Z2978 62)⟩,⟨(R u65 Z440 65),Z1401,Z2252,Z3447⟩,⟨(R Z694 u16 16),(R u98 Z1735 98),Z2440,Z3724⟩,⟨(R u29 Z1038 29),(R u98 Z1938 98),(R u125 Z2734 125),Z3877⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4073,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1235,(R u34 Z2128 34),Z3111⟩,⟨Z492,Z1427,Z2273,Z3540⟩,⟨(R u80 (R Z826 u79 79) 80),Z1792,Z2525,Z3764⟩,⟨(R u18 Z1094 18),Z1988,Z2783,Z3906⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4120,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1303 18),Z2181,(R u62 Z3196 62)⟩,⟨Z547,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2329,Z3596⟩,⟨(R Z940 u17 17),(R u98 Z1837 98),(R (R Z2645 u119 119) u123 123),Z3809⟩,⟨(R (R Z1155 u31 31) u55 55),Z2028,Z2898,Z3931⟩⟩,⟨⟨⟨(R Z377 u16 16),Z4155,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1369,Z2223,(R u63 Z3273 63)⟩,⟨Z618,(R (R Z1548 u93 93) u126 126),Z2362,Z3661⟩,⟨(R u18 Z981 18),Z1892,Z2682,Z3841⟩,⟨Z1188,Z2054,(R (R Z2938 u59 59) u61 61),Z3958⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
