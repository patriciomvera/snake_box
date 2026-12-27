import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1428847 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131953073193006) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 132503030849705) (lf 68725987057755) (lf 8658067577)) (node (node (lf 1543675923) (lf 126458467762266) (lf 1543675923) (lf 1543675923)) (lf 138550948823212) (lf 958565) (lf 3342667)) (node (lf 88521357582479) (lf 14832738507) (lf 132507057873069) (lf 3391869)) (node (lf 15503581351) (lf 16443449557) (lf 136905641320661) (lf 15435874332))) (node (node (node (lf 11208417415) (lf 136351925076026) (lf 11208417415) (lf 11208417415)) (lf 8855301943827363070096) (lf 139103322218709) (lf 3547567)) (node (node (lf 87421443301511) (lf 15705350250) (lf 87421443301511) (lf 87421443301511)) (lf 1745091) (lf 127008761233574) (lf 3408225)) (node (lf 53328528793617) (lf 122059750981774) (lf 70926084186161) (lf 9663963152)) (node (lf 32438747488267) (lf 103366625961301253300994070) (lf 2039929) (lf 10604027934))) (node (node (node (lf 24740957921293) (lf 1597526) (lf 24740957921293) (lf 24740957921293)) (lf 16443154611) (lf 14967070879) (lf 3178789)) (node (node (lf 1269787) (lf 138554169589866) (lf 1269787) (lf 1269787)) (lf 15503777927) (lf 136905372803241) (lf 3391851)) (node (lf 1008894837821472912) (lf 14027399313) (lf 65428794531923) (lf 138548129792016)) (node (lf 11879686315) (lf 66526426767385) (lf 16980599003) (lf 1597603))) (node (node (node (lf 11745222791) (lf 16644595832) (lf 11745222791) (lf 11745222791)) (lf 1414162721943142426) (lf 123709622460577) (lf 3391803)) (node (lf 14631026843) (lf 1663051) (lf 130307900137643) (lf 3473779)) (node (lf 1482915) (lf 63228026183699) (lf 1126034063570518226) (lf 128653061865496)) (node (lf 97318524510351) (lf 12765570287955624935450) (lf 139105067245789) (lf 16241680498)))) (node (node (node (node (lf 1105927) (lf 12886425658) (lf 1105927) (lf 1105927)) (lf 106114751766673) (lf 68725987057749) (lf 8658034785)) (node (node (lf 5570453523) (lf 136354072559706) (lf 5570453523) (lf 5570453523)) (lf 581699) (lf 2007269) (lf 3424599)) (node (lf 122606218043535) (lf 15906513101) (lf 139104396091597) (lf 3506557)) (node (lf 7046766631) (lf 16443416725) (lf 139104933028053) (lf 16643981340))) (node (node (node (lf 84122371432583) (lf 1572950) (lf 84122371432583) (lf 84122371432583)) (lf 11289920812058490978322) (lf 1135030266232471756) (lf 3490065)) (node (node (lf 86871620378758) (lf 16643981413) (lf 86871620378758) (lf 86871620378758)) (lf 1745101) (lf 66527500755017) (lf 3514795)) (node (lf 53328528744465) (lf 62128917192781) (lf 13577380161132188794928) (lf 12886081552)) (node (lf 129204361732267) (lf 1777753) (lf 113643749955258445950943288) (lf 131951999451166))) (node (node (node (lf 1171471) (lf 15033983072) (lf 1171471) (lf 1171471)) (lf 11946737814) (lf 70925010280481) (lf 3309867)) (node (node (lf 50029859676187) (lf 136355683172466) (lf 50029859676187) (lf 50029859676187)) (lf 5973352521) (lf 9150634525732254580904) (lf 3539307)) (node (lf 1335331) (lf 132506252353741) (lf 65428660052019) (lf 10939990040)) (node (lf 11879686285) (lf 136904298930377) (lf 16846315707) (lf 14631067738))) (node (node (node (lf 44533509398543) (lf 15033172054) (lf 44533509398543) (lf 44533509398543)) (lf 16845856923) (lf 1013431976446263456) (lf 3522875)) (node (lf 10478164982626875817996) (lf 14698520779) (lf 1062978719843958954) (lf 3309941)) (node (lf 1482925) (lf 133055135768770) (lf 1126033512673722546) (lf 138548666662936)) (node (lf 96768768688270) (lf 120410684874907) (lf 16980599005) (lf 16912769148)))) (node (node (node (node (lf 4764917767) (lf 119859250413626) (lf 4764917767) (lf 4764917767)) (lf 132504104607913) (lf 68725987057693) (lf 3227907)) (node (node (lf 1237015) (lf 128657893703776) (lf 1237015) (lf 1237015)) (lf 1630403) (lf 13208400238713586335782) (lf 3359067)) (node (lf 999887088878010510) (lf 14027415695) (lf 8855504637150434525356) (lf 3408255)) (node (lf 11879653543) (lf 48934106587159) (lf 9298262528114529304756) (lf 95668115193886))) (node (node (node (lf 900812294652502150) (lf 1876160) (lf 900812294652502150) (lf 900812294652502150)) (lf 1089973376486105250) (lf 6510338079) (lf 3490077)) (node (node (lf 48929945346057) (lf 128658296356966) (lf 48929945346057) (lf 48929945346057)) (lf 1630279) (lf 108807751456828358694338600) (lf 3309923)) (node (lf 106113677910161) (lf 53331750363153) (lf 132507057660081) (lf 119856431841296)) (node (lf 1053937981860438178) (lf 66526963769431) (lf 136905574121688) (lf 11677319203))) (node (node (node (lf 25840603750411) (lf 15436636262) (lf 25840603750411) (lf 25840603750411)) (lf 11946737814) (lf 106390194929471084095471648) (lf 3506479)) (node (lf 50029859659795) (lf 15638012103) (lf 59930564976683) (lf 3441009)) (node (lf 811043) (lf 132506252353681) (lf 13651122103080490516530) (lf 10201096216)) (node (lf 1433647) (lf 1008925627771322520) (lf 9298289549712696230074) (lf 1876131))) (node (node (node (lf 97316511015049) (lf 15704342614) (lf 97316511015049) (lf 97316511015049)) (lf 12953542837) (lf 106994141370980030466244642) (lf 3195205)) (node (lf 18144022421519) (lf 1053962173263995074) (lf 68727060930667) (lf 3408249)) (node (lf 1368103) (lf 5704933397) (lf 66528306159669) (lf 12482723868)) (node (lf 26941189365777) (lf 8191345281055680184474) (lf 16980484317) (lf 13087653934)))) (node (node (node (node (lf 13355786375) (lf 126456320278586) (lf 13355786375) (lf 13355786375)) (lf 8855301943827497320616) (lf 123709890977997) (lf 3350935)) (node (node (lf 47830836387863) (lf 138553498501216) (lf 47830836387863) (lf 47830836387863)) (lf 630857) (lf 128108608413863) (lf 3490139)) (node (lf 18144022470673) (lf 14966939791) (lf 70926084186217) (lf 3539327)) (node (lf 15637749897) (lf 52232641470535) (lf 8121147479) (lf 13087522846))) (node (node (node (lf 1812062219) (lf 16241918066) (lf 1812062219) (lf 1812062219)) (lf 7852204085) (lf 15101321435) (lf 3440927)) (node (node (lf 972865490711134356) (lf 138553901154406) (lf 972865490711134356) (lf 972865490711134356)) (lf 12027736542807803314182) (lf 132506789404841) (lf 3424615)) (node (lf 123705863905425) (lf 16174948557) (lf 132506990543024) (lf 128652524994576)) (node (lf 3288703019) (lf 53332287332377) (lf 16712007896) (lf 1572899))) (node (node (node (lf 9731956871) (lf 16107724912) (lf 9731956871) (lf 9731956871)) (lf 1531963) (lf 123710025179297) (lf 3326259)) (node (lf 85231410240267290920763402) (lf 14027399305) (lf 138004616012003) (lf 3539313)) (node (lf 1859747) (lf 63227757764691) (lf 134706483716307) (lf 123155503644696)) (node (lf 1360113478899417102) (lf 51133398278171) (lf 1711438235534524524) (lf 15704809578))) (node (node (node (lf 114910844690577) (lf 16912449622) (lf 114910844690577) (lf 114910844690577)) (lf 16980074669) (lf 8929278099347788546210) (lf 3211591)) (node (lf 10551960966121102983182) (lf 6241787981) (lf 68727060930637) (lf 3506553)) (node (lf 11342766215) (lf 14564368595) (lf 112434528969722038816768052) (lf 14630469660)) (node (lf 62125695639569) (lf 9224371956382669815962) (lf 974943) (lf 11677769774))))) (node (node (node (node (node (lf 1335431) (lf 133052584837166) (lf 1335431) (lf 1335431)) (lf 106114751783057) (lf 53332555816989) (lf 8658067569)) (node (node (lf 3422724115) (lf 128657491050586) (lf 3422724115) (lf 3422724115)) (lf 12953460897) (lf 1876195) (lf 3162451)) (node (lf 122606352326807) (lf 15906480331) (lf 139104127639757) (lf 3416479)) (node (lf 15503515783) (lf 14564368533) (lf 136905641320629) (lf 15704342556))) (node (node (node (lf 13355901063) (lf 138550948364346) (lf 13355901063) (lf 13355901063)) (lf 1466419) (lf 139103322218701) (lf 3383707)) (node (node (lf 10671562903) (lf 16107044965) (lf 10671562903) (lf 10671562903)) (lf 1679561) (lf 1908841) (lf 3440993)) (node (lf 18143888220177) (lf 122059750949006) (lf 62129722499121) (lf 10939924496)) (node (lf 58827831894059) (lf 103367511432038939215151126) (lf 66528440393817) (lf 15369224222))) (node (node (node (lf 42333143965709) (lf 14630469699) (lf 42333143965709) (lf 42333143965709)) (lf 1482901) (lf 1826975) (lf 3195173)) (node (node (lf 17044376608787) (lf 133057014022256) (lf 17044376608787) (lf 17044376608787)) (lf 1035937878814244998) (lf 132506789159081) (lf 3441003)) (node (lf 1008911880453079192) (lf 16175079633) (lf 65428794531891) (lf 10200776728)) (node (lf 1417387) (lf 136904298930389) (lf 16980598971) (lf 704547))) (node (node (node (lf 11745353871) (lf 16912449603) (lf 11745353871) (lf 11745353871)) (lf 12550824107) (lf 1013431976714764496) (lf 3440955)) (node (lf 14631256219) (lf 58829979623499) (lf 129207851638955) (lf 3506547)) (node (lf 1417385) (lf 102158438002440724053245970) (lf 1126034063570518194) (lf 131951596797976)) (node (lf 97318524477583) (lf 12765570287405265141786) (lf 16980599029) (lf 16643981347)))) (node (node (node (node (lf 1543626759) (lf 12482797626) (lf 1543626759) (lf 1543626759)) (lf 132504104607917) (lf 53332555767837) (lf 8657969249)) (node (node (lf 15944596496403) (lf 138553095848026) (lf 15944596496403) (lf 15944596496403)) (lf 614467) (lf 1892455) (lf 3473751)) (node (lf 720663361889681550) (lf 15906611405) (lf 139104396091565) (lf 3539325)) (node (lf 3825606697) (lf 52232775721043) (lf 139104933028021) (lf 16912449564))) (node (node (node (lf 92919001391241) (lf 14631305306) (lf 92919001391241) (lf 92919001391241)) (lf 12550840499) (lf 1826911) (lf 3522833)) (node (node (lf 1253401) (lf 16644874360) (lf 1253401) (lf 1253401)) (lf 1876173) (lf 66527500754985) (lf 3539297)) (node (lf 88521357598865) (lf 53331750395921) (lf 13577380161131920359472) (lf 9664225296)) (node (lf 129205167038635) (lf 53332287348821) (lf 113643749955258445950812216) (lf 133051511095326))) (node (node (node (lf 17043571204107) (lf 1597541) (lf 17043571204107) (lf 17043571204107)) (lf 1458342) (lf 106390194929471084095537232) (lf 3359023)) (node (node (lf 50029725442067) (lf 138554706460786) (lf 50029725442067) (lf 50029725442067)) (lf 7047159881) (lf 9150666052578913616040) (lf 3285391)) (node (lf 319523) (lf 123709085556881) (lf 63228563054643) (lf 95667712540696)) (node (lf 15906250925) (lf 123709622395033) (lf 16846250203) (lf 15033172003))) (node (node (node (lf 82208726765350394861289480) (lf 827478) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 102816351084699) (lf 1859683) (lf 3350935)) (node (lf 1302559) (lf 15772262603) (lf 1126029664986939562) (lf 3342709)) (node (lf 1876141) (lf 1744981) (lf 2007157) (lf 10603446300)) (node (lf 96768768655502) (lf 138003407855771) (lf 139104664527069) (lf 102266258800686)))) (node (node (node (node (lf 9597689991) (lf 123157785346106) (lf 9597689991) (lf 9597689991)) (lf 132503030800529) (lf 68725718556701) (lf 3260675)) (node (node (lf 17044108140563) (lf 131956428636256) (lf 17044108140563) (lf 17044108140563)) (lf 1663171) (lf 13208400238163494748198) (lf 3391835)) (node (lf 999886538786652302) (lf 14027382927) (lf 9298226494919463764140) (lf 3441023)) (node (lf 15637749927) (lf 52232775721031) (lf 9298276040562678857908) (lf 102265185058846))) (node (node (node (lf 900812294652559497) (lf 15436611686) (lf 900812294652559497) (lf 900812294652559497)) (lf 1482805) (lf 6376087639) (lf 3522845)) (node (node (lf 88520954929289) (lf 131956831289446) (lf 88520954929289) (lf 88520954929289)) (lf 56630687899719) (lf 108807751488355205353373736) (lf 3342691)) (node (lf 123705863954577) (lf 62127843385361) (lf 132506789224625) (lf 123154966773776)) (node (lf 1053944578930204834) (lf 53332287348761) (lf 16712106216) (lf 11678277678))) (node (node (node (lf 25840603750407) (lf 15704342595) (lf 25840603750407) (lf 25840603750407)) (lf 66524279119897) (lf 106390194929471083827036192) (lf 3522863)) (node (lf 32437673615371) (lf 13490512009) (lf 1630362445917470794) (lf 3457393)) (node (lf 1368227) (lf 8855446076609772716176) (lf 13651122102529593851954) (lf 13087473688)) (node (lf 26941189349415) (lf 1117012018828214424) (lf 2072701) (lf 15435874339))) (node (node (node (lf 97317584773263) (lf 16107044950) (lf 97317584773263) (lf 97317584773263)) (lf 12953542829) (lf 133606435250403) (lf 3260741)) (node (lf 17044242358287) (lf 1679437) (lf 62129722712109) (lf 3424633)) (node (lf 56628003282983) (lf 5973385237) (lf 68727329415221) (lf 1572892)) (node (lf 62125695688749) (lf 9224371956933029675162) (lf 1139548161054703836) (lf 11677646894)))) (node (node (node (node (lf 10134610055) (lf 128655343566906) (lf 10134610055) (lf 10134610055)) (lf 8855234388183685070992) (lf 139103322218715) (lf 3449251)) (node (node (lf 47830433718279) (lf 15435874405) (lf 47830433718279) (lf 47830433718279)) (lf 11953940565911115726914) (lf 127558852821190) (lf 3539291)) (node (lf 53328528793629) (lf 122059750981830) (lf 62129722695761) (lf 83572547584016)) (node (lf 1044931881915957384) (lf 47834326425623) (lf 7986896999) (lf 10603905054))) (node (node (node (lf 5033385995) (lf 16644571256) (lf 5033385995) (lf 5033385995)) (lf 7852171285) (lf 1843423) (lf 3473695)) (node (node (lf 972861642219094152) (lf 131957099724906) (lf 972861642219094152) (lf 972861642219094152)) (lf 15503794375) (lf 136904835915977) (lf 3457383)) (node (lf 123708011454617) (lf 14027432081) (lf 132506722107568) (lf 131951059927056)) (node (lf 3020251149) (lf 66526426865689) (lf 136905574121688) (lf 1573027))) (node (node (node (lf 10671497359) (lf 16241279043) (lf 10671497359) (lf 10671497359)) (lf 172627285393450) (lf 123709890961617) (lf 3211577)) (node (lf 85232590957988797898440714) (lf 15638143177) (lf 130307900334283) (lf 3359091)) (node (lf 10773348927599370633250) (lf 63228026216531) (lf 134706483716275) (lf 10201374744)) (node (lf 1360113478899384334) (lf 50033349713947) (lf 1711438235534524508) (lf 16107044899))) (node (node (node (lf 7674566190327676371080) (lf 123159932829786) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16980123829) (lf 827491) (lf 3342663)) (node (lf 10551960966121102950414) (lf 5436448781) (lf 68727060930605) (lf 3187075)) (node (lf 15503532199) (lf 14832804051) (lf 112434676543674628493180980) (lf 15033171996)) (node (lf 106114751783085) (lf 1810525) (lf 210015311806558) (lf 15369355310))))) (node (node (node (node (node (lf 1597575) (lf 136351119769646) (lf 1597575) (lf 1597575)) (lf 132504104607919) (lf 68725718605901) (lf 8658067553)) (node (node (lf 1812127763) (lf 131956025983066) (lf 1812127763) (lf 1812127763)) (lf 12953452704) (lf 1908965) (lf 3359063)) (node (lf 122606352326799) (lf 13758980237) (lf 139104127639725) (lf 3441021)) (node (lf 8486285992611741450374) (lf 16443482325) (lf 139104664576213) (lf 16107044892))) (node (node (node (lf 13356032135) (lf 1572931) (lf 13356032135) (lf 13356032135)) (lf 63225878454323) (lf 1008927827197329612) (lf 3244301)) (node (node (lf 10268893319) (lf 16108003440) (lf 10268893319) (lf 10268893319)) (lf 1745097) (lf 66528037642343) (lf 3473761)) (node (lf 53328528777241) (lf 122059348295822) (lf 13577380161132188991568) (lf 95667175669776)) (node (lf 58827026554891) (lf 103367511432038939215052822) (lf 66528306077753) (lf 126454441230366))) (node (node (node (lf 9887797121270329483274) (lf 14631329882) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 2007221) (lf 1843297) (lf 3309861)) (node (node (lf 17044376608779) (lf 136355548954736) (lf 17044376608779) (lf 17044376608779)) (lf 1646665) (lf 136904835670185) (lf 3457387)) (node (lf 1008911880453079184) (lf 15101206673) (lf 64329148555315) (lf 86871619387416)) (node (lf 15906218155) (lf 123709622493337) (lf 16846315755) (lf 1335382))) (node (node (node (lf 783713206245908614) (lf 16913031292) (lf 783713206245908614) (lf 783713206245908614)) (lf 12550824091) (lf 1013431976714764448) (lf 3473723)) (node (lf 51129237069837) (lf 58829979607051) (lf 1126029664987136202) (lf 3539315)) (node (lf 1482921) (lf 133605361361107) (lf 1126034063570387122) (lf 133051108442136)) (node (lf 792729753094504590) (lf 138003542139083) (lf 139105067180253) (lf 16644333688)))) (node (node (node (node (lf 4764852231) (lf 13087752250) (lf 4764852231) (lf 4764852231)) (lf 132503030833297) (lf 68725987057741) (lf 3162371)) (node (node (lf 46731190542357) (lf 15369764960) (lf 46731190542357) (lf 46731190542357)) (lf 680003) (lf 57731273482311) (lf 3490135)) (node (lf 999887088878043286) (lf 15906480269) (lf 132507057627309) (lf 3359103)) (node (lf 7046832169) (lf 48934106587207) (lf 136905641074869) (lf 10603487262))) (node (node (node (lf 110512261177481) (lf 15033958496) (lf 110512261177481) (lf 110512261177481)) (lf 16308936883) (lf 6510338139) (lf 3244315)) (node (node (lf 48929945346069) (lf 16912449637) (lf 48929945346069) (lf 48929945346069)) (lf 1876181) (lf 66528037642313) (lf 3162467)) (node (lf 106113677910169) (lf 62127843418129) (lf 132507057856721) (lf 13087408144)) (node (lf 129205167055019) (lf 66526426882133) (lf 113643749955258445145505848) (lf 136350046027806))) (node (node (node (lf 25839664226311) (lf 1876163) (lf 25839664226311) (lf 25839664226311)) (lf 1458326) (lf 106389051217826615441096736) (lf 3408175)) (node (node (lf 50031738724379) (lf 138555109113976) (lf 50031738724379) (lf 50031738724379)) (lf 14027399367) (lf 1925227) (lf 3375473)) (node (lf 352291) (lf 132506252353737) (lf 13651122103080490647634) (lf 102264782405656)) (node (lf 1941677) (lf 136904298930329) (lf 16846250171) (lf 15033720928))) (node (node (node (lf 82209907429036952849072140) (lf 1876054) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 138001260109979) (lf 63229100089443) (lf 3547567)) (node (lf 18144022454295) (lf 129207314784459) (lf 1126029114627145898) (lf 3252619)) (node (lf 1876149) (lf 5973385299) (lf 68727597867123) (lf 1335324)) (node (lf 96218677297294) (lf 138003407790235) (lf 16980549869) (lf 12886327342)))) (node (node (node (node (lf 10134560903) (lf 12483076154) (lf 10134560903) (lf 10134560903)) (lf 132504104607889) (lf 68725718491165) (lf 3293443)) (node (node (lf 47830433718291) (lf 133055940280416) (lf 47830433718291) (lf 47830433718291)) (lf 1728707) (lf 128108608643271) (lf 3440987)) (node (lf 1318945) (lf 14966988943) (lf 9298240007367613317292) (lf 3473791)) (node (lf 11879653513) (lf 48934106488855) (lf 8121147507) (lf 12886196254))) (node (node (node (lf 1006739467) (lf 15705047146) (lf 1006739467) (lf 1006739467)) (lf 3825639475) (lf 6376087583) (lf 3359007)) (node (node (lf 119307817394327) (lf 133056342933606) (lf 119307817394327) (lf 119307817394327)) (lf 56630687883271) (lf 136905372803303) (lf 3359079)) (node (lf 123708011454623) (lf 62128917192721) (lf 132506990739664) (lf 9664503824)) (node (lf 1053944579064422562) (lf 66526426882121) (lf 16712106200) (lf 12482723875))) (node (node (node (lf 87420906365063) (lf 15705071722) (lf 87420906365063) (lf 87420906365063)) (lf 66524279021593) (lf 106390194929469984315408416) (lf 3277107)) (node (lf 50029859659787) (lf 14564335817) (lf 1630362445917470762) (lf 3482023)) (node (lf 1400995) (lf 1728595) (lf 138005152948451) (lf 10201251864)) (node (lf 25841409253391) (lf 1794139) (lf 68727329366109) (lf 15436374118))) (node (node (node (lf 114910844559503) (lf 16241279062) (lf 114910844559503) (lf 114910844559503)) (lf 16980123835) (lf 8634112179769926238370) (lf 3293509)) (node (lf 86441664234464075638292494) (lf 5436448843) (lf 68726792478797) (lf 3449251)) (node (lf 56628003266567) (lf 7852499029) (lf 68727597867093) (lf 1597468)) (node (lf 62125695688721) (lf 9224371956933029609626) (lf 1056887) (lf 119858445107246)))) (node (node (node (node (lf 11208351879) (lf 131953878499386) (lf 11208351879) (lf 11208351879)) (lf 8855301943827497320592) (lf 139103053766869) (lf 3482023)) (node (node (lf 47830836371475) (lf 15436914790) (lf 47830836371475) (lf 47830836371475)) (lf 1646787) (lf 127558852821158) (lf 3318163)) (node (lf 18144022437905) (lf 999913480043151502) (lf 62129722695729) (lf 9663905808)) (node (lf 1400875) (lf 65426781003799) (lf 7986896983) (lf 119857371365406))) (node (node (node (lf 5033517067) (lf 16913006716) (lf 5033517067) (lf 5033517067)) (lf 1482931) (lf 15101321375) (lf 3490079)) (node (node (lf 972865490711134344) (lf 133056611369066) (lf 972865490711134344) (lf 972865490711134344)) (lf 13490512007) (lf 136904835915945) (lf 3309929)) (node (lf 123708011454609) (lf 15101206729) (lf 1085497268139327664) (lf 133050571571216)) (node (lf 7315234859) (lf 53332287234073) (lf 16980599027) (lf 1597475))) (node (node (node (lf 11745239183) (lf 16241942642) (lf 11745239183) (lf 11745239183)) (lf 172627285393434) (lf 123709890961569) (lf 3326265)) (node (lf 120409073901723) (lf 14564270217) (lf 130307900334251) (lf 3391859)) (node (lf 1384611) (lf 50033618214931) (lf 138005018599603) (lf 15369175064)) (node (lf 1360112928808026126) (lf 12765570287955625001034) (lf 1711438235534458972) (lf 16107462768))) (node (node (node (lf 7674638247921714299016) (lf 14630559834) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16980123821) (lf 860261) (lf 3162443)) (node (lf 10551960965571011592206) (lf 7315496973) (lf 139104396091627) (lf 3219847)) (node (lf 127004935774343) (lf 16443416787) (lf 112434676557187076642734132) (lf 827420)) (node (lf 132503030849709) (lf 53332555817045) (lf 2056415) (lf 126455514972206))))) (node (node (node (node (node (lf 13020446854) (lf 138550143057966) (lf 13020446854) (lf 13020446854)) (lf 132503030849681) (lf 68725718605853) (lf 8658034801)) (node (node (lf 3422773267) (lf 133055537627226) (lf 3422773267) (lf 3422773267)) (lf 1597507) (lf 1941733) (lf 3408215)) (node (lf 87421577519247) (lf 14832771277) (lf 130307900154029) (lf 3473789)) (node (lf 3825541159) (lf 14832803989) (lf 134706483601589) (lf 16241279004))) (node (node (node (lf 7305658333200028598407) (lf 1597632) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11289668610479358230546) (lf 1135028616763703500) (lf 3375377)) (node (node (lf 10671546503) (lf 16242221170) (lf 10671546503) (lf 10671546503)) (lf 1876169) (lf 62129454243913) (lf 3490145)) (node (lf 53328528777233) (lf 1712209) (lf 13577380161132188991536) (lf 102264245534736)) (node (lf 90067113590792198824411146) (lf 103367511432038389123694614) (lf 113643749955258445950943320) (lf 128653464518686))) (node (node (node (lf 13691617421) (lf 15033172035) (lf 13691617421) (lf 13691617421)) (lf 12013854871) (lf 53332555800657) (lf 3326245)) (node (node (lf 32437673631771) (lf 138554572243056) (lf 32437673631771) (lf 32437673631771)) (lf 5973286983) (lf 8855486620552901755048) (lf 3506539)) (node (lf 1008911880453030032) (lf 16174948497) (lf 64329148424243) (lf 10200834072)) (node (lf 1450157) (lf 136903762026649) (lf 16846315739) (lf 14630469667))) (node (node (node (lf 1187857) (lf 14630469718) (lf 1187857) (lf 1187857)) (lf 16845856947) (lf 1013431976714698912) (lf 3506491)) (node (lf 10478164982626875818004) (lf 12175328511995280900106) (lf 1126029664987136170) (lf 3277173)) (node (lf 1876137) (lf 119860996235458) (lf 1099011914909499570) (lf 136349643374616)) (node (lf 96768768688294) (lf 138003542139035) (lf 16980599021) (lf 16912449571)))) (node (node (node (node (lf 2617434119) (lf 12482953274) (lf 2617434119) (lf 2617434119)) (lf 106114751733905) (lf 53332555702301) (lf 3187075)) (node (node (lf 14228553877) (lf 126458870415456) (lf 14228553877) (lf 14228553877)) (lf 811075) (lf 13208400238713586335814) (lf 3539287)) (node (lf 999887088878043278) (lf 14966989003) (lf 9298240007368016167116) (lf 3383707)) (node (lf 7046897705) (lf 65426915254355) (lf 9150688575524852891828) (lf 10940039198))) (node (node (node (lf 900812294115631238) (lf 1572965) (lf 900812294115631238) (lf 900812294115631238)) (lf 16308986035) (lf 6510338135) (lf 3391773)) (node (node (lf 31337759301641) (lf 16913309820) (lf 31337759301641) (lf 31337759301641)) (lf 1026937276964864194) (lf 66528037642281) (lf 3195235)) (node (lf 123705863954585) (lf 62128917192777) (lf 132507057856689) (lf 9664380944)) (node (lf 837765199746654370) (lf 53332287348809) (lf 136905641238745) (lf 138549069316126))) (node (node (node (lf 25840603766799) (lf 15435874371) (lf 25840603766799) (lf 25840603766799)) (lf 1360022) (lf 106390194929471084095537184) (lf 3457327)) (node (lf 32437673615379) (lf 14564270279) (lf 59930565173323) (lf 3408241)) (node (lf 417827) (lf 123709085524113) (lf 13651122103080490647602) (lf 12886147096)) (node (lf 15906218125) (lf 136903761928345) (lf 16846119099) (lf 1335397))) (node (node (node (lf 82209907429036952849072136) (lf 15435874390) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1126002723126591642) (lf 106994141352965631956762658) (lf 3178821)) (node (lf 18144022454287) (lf 15772377291) (lf 1941613) (lf 3375481)) (node (lf 1026919682631073954) (lf 7852433491) (lf 66528306159701) (lf 11677319196)) (node (lf 1450033) (lf 9224371956933029675210) (lf 16980549853) (lf 11677491246)))) (node (node (node (node (lf 11208302727) (lf 15369453626) (lf 11208302727) (lf 11208302727)) (lf 7084346957107568115856) (lf 123709890978005) (lf 3326211)) (node (node (lf 17044108140551) (lf 136354475212896) (lf 17044108140551) (lf 17044108140551)) (lf 1859779) (lf 128108608643239) (lf 3473755)) (node (lf 18144022470681) (lf 13624729743) (lf 1974385) (lf 3506559)) (node (lf 15637815465) (lf 65426915254295) (lf 8121147495) (lf 10603749406))) (node (node (node (lf 2885787659) (lf 16107700336) (lf 2885787659) (lf 2885787659)) (lf 7852171315) (lf 6376054815) (lf 3408159)) (node (node (lf 720660063086346376) (lf 136354877866086) (lf 720660063086346376) (lf 720660063086346376)) (lf 12027664485213765386246) (lf 132506789404873) (lf 3408231)) (node (lf 106113677861009) (lf 15101206733) (lf 132506990739632) (lf 126453501706256)) (node (lf 1417261) (lf 66526426882073) (lf 136905574121688) (lf 12483584058))) (node (node (node (lf 96216999387271) (lf 16107044931) (lf 96216999387271) (lf 96216999387271)) (lf 1405154423310975000) (lf 123710025212121) (lf 3309875)) (node (lf 50031738740763) (lf 15638077641) (lf 1630361895557480490) (lf 3506545)) (node (lf 1466531) (lf 50033618231379) (lf 138005152948403) (lf 119856968712216)) (node (lf 1360113478899417126) (lf 51133398278219) (lf 14020102025498824900700) (lf 15704342563))) (node (node (node (lf 114909770817673) (lf 16643981398) (lf 114909770817673) (lf 114909770817673)) (lf 16980074677) (lf 8929260084949279064226) (lf 3342661)) (node (lf 10551960966121102983190) (lf 7315497035) (lf 68726792478765) (lf 3473785)) (node (lf 11745435815) (lf 7852433429) (lf 68727597867061) (lf 704540)) (node (lf 62125695672337) (lf 9224362949183415074970) (lf 1056863) (lf 123156980039726)))) (node (node (node (node (lf 13355835527) (lf 133053390143546) (lf 13355835527) (lf 13355835527)) (lf 8855301943827497287824) (lf 139103053766861) (lf 3514795)) (node (node (lf 47830836371463) (lf 15704342629) (lf 47830836371463) (lf 47830836371463)) (lf 1679555) (lf 127558852591782) (lf 3375457)) (node (lf 53328528793625) (lf 114362766901390) (lf 70926084186193) (lf 86871082516496)) (node (lf 58827026571307) (lf 103367511432038939215151174) (lf 7986798679) (lf 123155906297886))) (node (node (node (lf 15944059559947) (lf 704579) (lf 15944059559947) (lf 15944059559947)) (lf 12148170901) (lf 1827035) (lf 3522847)) (node (node (lf 972865490711117960) (lf 136355146301546) (lf 972865490711117960) (lf 972865490711117960)) (lf 127007083520135) (lf 136905372803273) (lf 3359083)) (node (lf 864779649745617040) (lf 16174948553) (lf 1990771) (lf 136349106503696)) (node (lf 7315234829) (lf 66526963769369) (lf 16980599019) (lf 1335363))) (node (node (node (lf 10671480967) (lf 16643981379) (lf 10671480967) (lf 10671480967)) (lf 172627285327898) (lf 123709890896033) (lf 3359035)) (node (lf 12483543195) (lf 15638012041) (lf 138004616011979) (lf 3424627)) (node (lf 1417379) (lf 63227757748243) (lf 133605898215603) (lf 126454038577176)) (node (lf 97318524510375) (lf 12765570287955625000986) (lf 1711436585663037532) (lf 16241279011))) (node (node (node (lf 7674638256168252850316) (lf 15369715802) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 105565599989932) (lf 893029) (lf 3260747)) (node (lf 88521357615255) (lf 14027432139) (lf 132507057873101) (lf 3375485)) (node (lf 11745419399) (lf 14832836821) (lf 139104933028083) (lf 1875996)) (node (lf 106114751783081) (lf 53332555817037) (lf 2048222) (lf 128654538260526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233e39981f50fed 0x234639481f50fd9 0x234e144828f091d 0x23560a581510921) (w 0xc8246bc2d5055d 0x123a46cc325059a 0x234429548db8b2e 0x1ad638786b491bb)) (q (w 0x225a46fc70f0c69 0x1d7a470c88f094a 0xefc3b148e3877e 0x223a472c8c51126) (w 0x1bca471c8b711c6 0x1bd436848e78dea 0x11cc24d46d18de6 0x192e387864a91d3))) (q (q (w 0x169a351c6f50d45 0x1a7a475c4a50b2e 0x1c342fd48ed91be 0x1c3c38648ef8c46) (w 0x17ec479c69f11e3 0x1bba47bc45311eb 0x1294475848f0d6a 0x1c3c32f46b58b2e)) (q (w 0x1cda47cc69f0cbf 0x1aea47dc8b3066a 0x23fe24988fd8c3a 0x17ec478c8f10ddd) (w 0x240e17783ee9203 0x235a482c1930995 0x2426191890785fe 0x1c34485c70f0d99)))) (q (q (q (w 0x243e2fd852b121b 0x244619d8341055d 0x18a2489c6210c7d 0x6b40f646298d52) (w 0x245e117824c922b 0x2466052817f049d 0x75c48dc64b0d99 0x22142018784923b)) (q (w 0x248638b85fa923f 0x18fc2fd86210e31 0x193c36a863a9247 0x249e1588322924b) (w 0x1392494c0910499 0x21ba495c293052e 0x219a496c5970b32 0x21da497c42d085e))) (q (q (w 0x24c649688b70b3e 0x24bc434843310f5 0x24ce06b80f8925f 0x24d640285990fe5) (w 0x2372484c9090649 0x68c0ec48dd894a 0x24e60ab8006926f 0x24ee16884990991)) (q (w 0x24f630085770bb1 0x24fe29d83090a6d 0x4424a0c92501f1 0x20f24a1c43d026a) (w 0x2516415882d0836 0x14da4a3c4fd0a69 0xde44834949896a 0xfd41f9846508ce))))) (q (q (q (q (w 0x60424e494b8872 0x253e2bf8564929b 0x254638087030d41 0x16c24a9c34308d1) (w 0x18c0874955897e 0x21043e2800692af 0x1fa4432800692b3 0x188e31186fe92b7)) (q (w 0x16ea4aec6a90d4d 0x121424488ab079a 0x2586108828492bf 0x18d24b1c34d08d1) (w 0x23b422849658c46 0x25a6219879c92cf 0x1a7c348c70f0d21 0x25b630f866692d7))) (q (q (w 0x18dc4b7c7030cc1 0x25b64b6869892e3 0x1ede40687b7000d 0x1f2642287c9000d) (w 0x1a4b9c6910dfd 0x1a4bac8270f76 0xa023e6c7cd1092 0x25e61428977838e)) (q (w 0x191c14d86190ced 0x25f619e82ae92f7 0x119423484230842 0x25f620c897c92ff) (w 0x119a4c0c7130bf5 0xf141578423066e 0x260e21d897f0796 0x26162118421055d)))) (q (q (q (w 0x170420f82e907e9 0x193e30e864e930f 0x26263e6842f12b1 0x1fda4c5c64b0dfd) (w 0x10bc3fb498d80c6 0xcdc157498f8fe6 0x21e24c9c8311323 0x20a24cac7af086e)) (q (w 0x1a4cbc795086e 0x266615787d18fa2 0x266e149829507dd 0x17ca4cec22304b9) (w 0x1a224cfc4870912 0x268e31c89a18dea 0x1c3c34249a5874a 0x18d64858634934f))) (q (q (w 0x242e29586210db1 0x2da4d4c6d50e29 0x188432949ab8146 0x107e20f82ae935b) (w 0x18f24d7c7030e01 0x64c0b7463d8c3e 0x21a42cc88969363 0x187c35384509367)) (q (w 0x9c40ff816e8c3f 0x203c43687c50fe6 0x7ec0b749b5838e 0x22bc3f48807136f) (w 0x252e4cf894a9373 0x201a4ddc06303d1 0x5ba4dcc9b903fe 0xa6a3e2c86d0f8a)))))) (q (q (q (q (q (w 0x1fa40b749bd8cde 0x166441047e9915e 0x16643d649bf901e 0x186432349c18f36) (w 0x15fc2da461982b6 0x10dc217879e8c8f 0x26de0ff89b69387 0x16e424485831361)) (q (w 0x1a7a4d8c1530b6a 0x203a325c1db0c96 0x79a4e2c813085e 0x110c08949c7835a) (w 0x167441c49c980c6 0x254422a49cb9052 0x273e23984e6939b 0x17fa4e8c5c10bfd))) (q (q (w 0x1c0c34949d38876 0xf7c4ebc68713ab 0x276e30087ae93b3 0xf7a4eec6011075) (w 0x181c41d49df86b6 0x21cc25a886e93c3 0x1814300889693c7 0x1e7c30487ac93cb)) (q (w 0x181c305889693cf 0x1eac1ad879c93d3 0x20b4304883a93d7 0x9140cb816e93db) (w 0x27be0e385b50b72 0x27c60a981570495 0x16841e6895f13de 0x23a4afc13b050a)))) (q (q (q (w 0x1fca1c3c243070e 0xc8a4f9c791086e 0xa4416149f580ca 0x1e8c21b886c93ef) (w 0xa4c18082ae93f3 0x92a4fdc4670636 0x269407d49fd847a 0x28063c887f313ff)) (q (w 0x1192501c33713f5 0x26da502c0bf070e 0x26de4f8818113fa 0x27c6455859910d9) (w 0x28141c18243011d 0x26ae09d843d1356 0x219a4b4c9690f35 0x25a64b48437086a))) (q (q (w 0x2102502c181093d 0x7b2503c799086e 0x1e640034a098302 0x173c2e489ea9417) (w 0xa4414b84a093d7 0x1eb421b8876941b 0x1ecc3f88006941f 0x21a4218879a9423)) (q (w 0x11b43d349c39386 0x11b44484a138f56 0x8fe11f808e942b 0x285e3bd80c910f5) (w 0x286624184890ac1 0x286e0ed892501f5 0x61250ec50d0a69 0x64c29d418582a6))))) (q (q (q (q (w 0x14dc16b84c8943f 0x155c1184a218a72 0x7fc0f54a238482 0x166c43a4a2582ee) (w 0x31c3c04a278b3e 0x1c5a514c8190f4a 0x248c07d47178d52 0x224c30488c49457)) (q (w 0x12242d949e993d2 0xb6c29d4a2d890a 0xbfc1a94a2f85aa 0x28c6191832505aa) (w 0x201230ec61d0da5 0x21ea369c7f30762 0x28ce3bd8899080e 0x28d60e181cd09d5))) (q (q (w 0xd4e15282a906a5 0x1bbc35fc70f0d7d 0x28e61608322946f 0x262251dc1a304bd) (w 0x1bd436f498980be 0x28fe2a78663147b 0x2562520c70f0db5 0x29043664a4380be)) (q (w 0x188e31186da948b 0x1c1236dc6ef0b59 0x186e37985db0c36 0x144a523c3270645) (w 0x14dc19c8a49890e 0x26bc3784a4b8a76 0x293e37d860c949b 0x19060ad80010c82)))) (q (q (q (w 0x1f32528c19f034a 0x15b43d64a5380be 0x295e38186dc94ab 0x29662178a431385) (w 0x294e52c8a531385 0x1ade36e87030d6d 0x2f41388383011d 0xb7401746dd816e)) (q (w 0x295652a87ae94b3 0x1836307860d0001 0x1a307c2cd13ed 0x9cc0d84a5b814e) (w 0xefc22a41b5836a 0x1b3e4d786ce94bb 0x7b252fc0230645 0x183c1904a6182fe))) (q (q (w 0x7040d9460f864a 0x1984381864c94c7 0x29960b282808cc3 0x68c4024a6782c6) (w 0xcfc1574a699042 0x1886310866894d7 0x11de0ac848308ed 0x442334c65f0dfd)) (q (w 0x10442eb4a6d80be 0x29c627785d894df 0x139a539c2ef0649 0x15ac2a74a7589fa) (w 0x29e62b585f294ef 0x107a53dc4fd0be5 0x13bc53c441d883a 0x1b54362441f8a9a))))))) (q (q (q (q (q (q (w 0x1b5612285f28d8b 0x29e60e181c703d1 0x1b0253ec19103d1 0xdf41b446c18e06) (w 0x2a0619f832294ff 0x1b0e36f86f50d85 0x14d236fc62104b5 0x246c0ec4a83896e)) (q (w 0xa4c14a83f89237 0x19bc37d8682950b 0x19f637d867c8d07 0x25f2543c1350219) (w 0xd0c231497d882e 0x17c0318a109513 0xb4c168819a9517 0x2a3627885dc85a7))) (q (q (w 0xc94547c05f12e9 0x1a548c9970856 0x1eec5488a93804a 0x88c1264a91904e) (w 0x2a5e21585fe952b 0x2a6602f80210225 0x2a4454b83ed000e 0x20a44cb84331056)) (q (w 0xfb63dd88270856 0x14a2548c3e90225 0x1bd435c4a9b89e2 0x209c19e8992953b) (w 0x2a7e20c82ae9327 0xc82550c37f055d 0x9418e4aa380c6 0x65c2644aa5803a)))) (q (q (q (w 0xaba553c5350a72 0x88c1284aa98792 0xfb61f6824e9557 0x1eec41382bd000d) (w 0x2abe20b8a9e955b 0x87610f81630439 0x296a10fc41f09a5 0x265c1f687bb104e)) (q (w 0x107e19e899087db 0xa441fc81070649 0x246c29441078856 0x2a2c27881f50346) (w 0x219442a880d0092 0x17042e585cf064a 0xd0c3968859020e 0xa4418d8327068a))) (q (q (w 0x1772083c5f70856 0x68c27881d91316 0x16c18e47bb8bee 0x18c192431d868a) (w 0x26461a1831a9317 0x194a4cbc5cd09c9 0x10cc42046539216 0x10cc4ac490b908a)) (q (w 0x1d240034a5b8f92 0x293c33747498ea6 0x164a527c29b0002 0x1192558c5ef048a) (w 0x5740034ab386f6 0xd361a682ae82bb 0x2ad6234830708c9 0x2ade15182a907a6))))) (q (q (q (q (w 0x56a55cc4a30b65 0x71c142497b92f6 0x119c16a84649577 0x2afe1c085f2957b) (w 0x2b0643380cd0eed 0xa4c14a81071215 0x1fcc21987f4820f 0xb4e16982c29217)) (q (w 0xaba23ac48308e9 0x20f2016c167005a 0xcd42294ac38c0a 0x1b5e35486d6958b) (w 0xd941f983850ac1 0x2b26177831a958f 0x2b2e07b88ed089d 0x3da566c26501bd))) (q (q (w 0x15a2567c4370132 0x18da568c5c9045e 0xd2c2334ad38e06 0x23c42d54ad5827a) (w 0x16542b685ab8bf6 0x2b5e47a844e91e3 0xf7456cc9d50e21 0x10b430284010bf6)) (q (w 0x2b764b8825e95b7 0x2b860638adf959e 0x134a289c30b0a25 0x10ec4c84ae389e2) (w 0x2b9625a853a9323 0x1a4a573c0d701ed 0xf84573869395a6 0xd5c5274ad381ae)))) (q (q (q (w 0xf141574ae986ba 0xf0c5544aeb8796 0xd361a4834c9553 0x14ec29a81cb0a25) (w 0x2bb647684528a27 0x17fa577c0c701ed 0x4643a14af18b92 0x16f42f94af38e36)) (q (w 0x2bde20083e095eb 0x27d253eca7d03d9 0x113a57cc323003a 0x1a024b5c3df12d6) (w 0x417386170cd6 0x1b5e36b86a68d03 0x149257dc22f0ac5 0x132a253c4a7065e))) (q (q (w 0x161c2c0816f0a02 0x5bc13d851495fb 0x2bfe1428a35042a 0x2c0640084fd100d) (w 0x113a581c6070c02 0x3ea344c6890d46 0x2c02351c3a31346 0x3da580c60b0c0a)) (q (w 0x100c56b4aed95da 0x26964d280f6960b 0x5ec583c4b90939 0x2c2e10782849613) (w 0x1fda586c1910309 0x16042da8aa91602 0x1a32580cb03100a 0x2b9a38bc5fb0e2e)))))) (q (q (q (q (q (w 0x1c442fd4b0f9246 0x1fc43fd8b009623 0x104456b4b018552 0x175c4b98af69627) (w 0x1e443fb840101ae 0x10fc221843b0fea 0x2c3c3f54b158856 0x47c1178b178f22)) (q (w 0x110c3fa87910132 0x1ff42cf842b087e 0x2aa41e387f70e96 0x16042b287f30b6a) (w 0xaa42e287f10ff6 0x2c6e070826e9633 0x1714568822f09ba 0x1c043818b1089bb))) (q (q (w 0x100458fc5d7163b 0x165c2b58585100e 0x2c8e0bc824e9643 0x201c592c40115ad) (w 0x244591816f0a0a 0x2c5e3fd87b3162e 0x1fb40528b2315fd 0x47c090874b0e4a)) (q (w 0x15941168b17022a 0x1fec3d984dd1642 0x10ac15484ef0b8a 0x1e443fa87fd0b2e) (w 0x110c21d87f70da6 0x1c4226ec805087e 0xa6a380c7010e06 0x2c6426e46778cee)))) (q (q (q (w 0x2b443f544dd9422 0x15ac1708b150e23 0x136c2b08585100e 0x137627785c509ba) (w 0x5bc28a817d160d 0x126c012849c95ff 0x161457f816315fa 0x171423985610b0e)) (q (w 0x2c0426e4afd8552 0x1fec3d98a1115fa 0x17ec4d486ba89bb 0x260e09d89828d77) (w 0x1a324d4c3c30b69 0x1c042ee468d8d52 0x17142ff47018bf6 0x2bfe310871895fb))) (q (q (w 0x3da580c5fb04c2 0x1b442924b0791da 0x1ff440084a511d6 0x2c5e1938524962b) (w 0x2bf258cc3270635 0x7c18d44dd89ba 0xc9c2314b218642 0x2ca61a18b20964f)) (q (w 0xb0a595c17b0939 0x1a596c31b1642 0x1fc43d98b2f9642 0xb0e161831e9663) (w 0x180c3f9859f0e01 0x20042778401085a 0x140c40384ff0ffa 0x1fec3f884dd055e))))) (q (q (q (q (w 0x2cd63f88b2c9667 0x23aa59bc1350fd9 0x840c249019202 0x2cd259cc24b049a) (w 0x137415783090606 0x2c0259ac7fb0fe2 0x10ec59a4b3b81ae 0xfba599cb330fee)) (q (w 0x171459987f5087e 0x1374157830b0606 0x1e42599c7fb0fe2 0x12f45954b35825e) (w 0x9040b785931657 0x2ccc23985610ad2 0x137415785030a0e 0x17143f887fb0f66))) (q (q (w 0x2aa41be85b489bb 0x24342fd4b33855e 0x1ab437d866e921b 0x4ec3f6466f8536) (w 0x1bee59a874a8d5b 0x1ff459ac59f0fe5 0x1fc421f8366967b 0x2cfe1548afd09ba)) (q (w 0x1fec2e981cd0a29 0x19d434e86e89683 0xca411c829b0af6 0x129c29285a70b5a) (w 0x129430586cd0dde 0x2d0e48b87ea894f 0x1b4c5a088ef094d 0xde41be85b5100a)))) (q (q (q (w 0x182c59f82af06d6 0x1fc43fd87f90fde 0x1ff426e84ef0a7e 0x2cf44008afd0856) (w 0x2cfe25288da894f 0x129c5a0c43b0fed 0x85414244a795fa 0x2d1e3f68725168b)) (q (w 0xe8a5a4c1150242 0x2d2456b4b4b9342 0x2d3e1bc85b4969b 0x129c27f82af06fa) (w 0x2d4626e87fb0fe2 0xe8c5a9c091122d 0x1a7c3f5870f0d0a 0x1b4c4b5844f01ae))) (q (q (w 0x1fdc5a4840116a2 0xd54221843b0f22 0xd943fa8afd0856 0x1fcc2cf84fd100e) (w 0x1fc425384ff055e 0x1a163fe84dd0ff6 0x1a1458185b51009 0x13fc157837906fa)) (q (w 0x13743f887fb094e 0x1a1625e85b8894f 0x160c157850702dd 0xde434285b506fa) (w 0x1fec3d983d506ce 0x2d4625384dd0fe2 0x2d562c1822d0ac5 0xabc2838b2b02de)))))))) (q (q (q (q (q (q (q (w 0x1fc43fd87b306ca 0x129c23984dd0b8a 0x15fc5a782ae8a0f 0x2d443fa4b4f8a06) (w 0xf541b345078a0e 0x1fd25a8c4dd0fe2 0x1b3c2eb4b57887e 0x2a4c24e4b598a4a)) (q (w 0x2a4e0b184cb0936 0x12825adc22d02dd 0x2d6c003817d0582 0x2d44549837d0ac6) (w 0x129c239850709ba 0x1ecc3fd87f10b8a 0x126c48284a082fb 0xc0c1848b2e8a0f))) (q (q (w 0x1fd421f8365055e 0x13743f887b302fa 0x12d42d8417d8ff6 0x2a4e00e8322920b) (w 0x1fdc20086d31699 0x2bf4221843b0f22 0x1fd44858905126a 0xabc1b2837906fa)) (q (w 0x5f427e84ff100e 0x129c26e87f10ff6 0xabc1be85b082fb 0x1fdc27f84b51552) (w 0x201c30186051002 0x5f45818805169e 0x13743f887fb094e 0x129e2bf8af482fb)))) (q (q (q (w 0xa1226ec0d704c1 0xea408a87ed13de 0x1c3c34f844b08a2 0x1ecc20085fb0e1a) (w 0x261425349ef8ff6 0x180c30588070fee 0x2cb2581c7f10ff6 0xabc20f8b2f85d6)) (q (w 0xbb420c83ee969b 0x2d3e0c984c685db 0x160c5a8c22d0ac9 0x2d762b585b296b7) (w 0x128c28d8b5f8bae 0xc7c02c800696c3 0x1ae45b0848f0562 0x1c3c37a87250dfe))) (q (q (w 0x1c343898327066a 0x20043d985fb13de 0x1fdc20087fd0b3e 0x139423587f10fe6) (w 0xabc2e2843b05d6 0x200458187fb0fe2 0xf824f7c42b02fa 0x27bc57e4b6181ae)) (q (w 0x6ba4f7cafd16ae 0xc0451a84eb04c6 0x201c2bf84a70aca 0x5f42e287b313de) (w 0x27be3fd87f1055e 0x17ea33ac6750535 0x11ac2b04b63886a 0x1ae447588db0ad6))))) (q (q (q (q (w 0x1c4c38786f50dde 0x1ae625286070e1a 0x15842b482410b25 0x2d9609a8ab48e27) (w 0x23ac1fd856b15e9 0x181c34f86ef0896 0x16449c856496cf 0x23ac18f856b16d3)) (q (w 0xac439286ef0676 0x1c3435c81210e1e 0x181c3f88b6315ae 0x171420082eb0b2e) (w 0x20143fe84430f22 0x2da4392433b8856 0xc9c19a856b063e 0xac43778b6711d6))) (q (q (w 0x1fc438686b90e1e 0xbac2fd85c50c0e 0x201c21585970c0e 0x20043fe86d30676) (w 0x27bc57e8b41100a 0x5f43fd87f1055e 0x12ca19dcafd16ae 0x62624784930312)) (q (w 0x5ba259c339154d 0x14e426081c116b6 0xbac19c84eb0a6a 0x1fc4157833b0b8a) (w 0x1ae63d987fb02fa 0x12ca4f7c0c90edd 0x1fc4157817d0d72 0xa6a19dc33b0ff6)))) (q (q (q (w 0x85439244b38d06 0x1a62341c1210fda 0x2bfc2fd46998d52 0x18fc57387ea8d73) (w 0x113c355866d045e 0xf1c3a58099023e 0x23e4130463f8752 0x1e4431f85b495ff)) (q (w 0x16042b284010886 0x2bf421585c50676 0x18fe57e8b410fe6 0x129c5a0c37f0b69) (w 0x5f431f8b67900e 0x16d231fc33b0b02 0x18143fb8b699552 0x160415487f10ff6))) (q (q (w 0x2d5a5b3c58116ce 0x5f457e8b670c7e 0x2404400463f8676 0x2372480c7fd0b2e) (w 0x1d2c387813b0d9a 0x24042fd83b70e1a 0x1c3640087fd0b2e 0x176a387c0a70221)) (q (w 0x97246ec4010e0a 0x108457a4b578d72 0x1fdc5b5c58516cf 0x2db63008609100e) (w 0x824107823d02dd 0x4843f68725050a 0x1fec3d98b25022a 0x46c56b4b6f8b2e)))))) (q (q (q (q (q (w 0x201c57a83fb0ede 0x2db43fe859716de 0x1fd43c887f70da6 0x159421f84430876) (w 0x201457e842b0b8a 0x2dbe0be833b0c7e 0x23ac37986f511b9 0x92a379c7fd1002)) (q (w 0x7040b786f58322 0x1be42d384a30a6e 0x1394353855b0d52 0xc9c187844b09d6) (w 0x1fd420086f3154e 0x10ec3fb86d3087e 0x15ac2c38585100e 0x17143fd87b316de))) (q (q (w 0x2bf421587fd0b2e 0xcec31f880516da 0x23cc228433b82fa 0xf7a2adc40116c6) (w 0x11a22c3c5fb15b2 0x2bd231fc46706fe 0x70c0d746a7930a 0x10ec54446f384c6)) (q (w 0x23ce17582ae8df3 0x14d2544c4a30b4d 0x1bcc2b44ad9896a 0xcec23989cf0f66) (w 0x94219dc17d0b8a 0x8412546f382f2 0x181c40247b3849a 0x17144e94af59606)))) (q (q (q (w 0x11de14b84769607 0x8c223ac15908e9 0xa541b3423182ae 0x163e244858e86cf) (w 0x11e22c8c4890b21 0x5540d7447982b2 0x6ce0aa81b2835f 0xda20d8c1550361)) (q (w 0x121449d4369852a 0x164e24485929277 0x1442178c29305e1 0xa4c4834511890e) (w 0x131e24284c6920f 0x1452265c4850995 0x121c2874515890e 0x132624284c88a1f))) (q (q (w 0x288a4c3c43f130d 0x110c551415782ae 0x29fe14a8a7e9447 0x262a531c15514c5) (w 0x17144e7498b8886 0x2a8e1c28ab0939f 0x23aa558c43d16c9 0x12042bd48eb8c0e)) (q (w 0xb9e14582e68af7 0x15f2258c47d0961 0x12042bc457d8902 0x8a60a782288af3) (w 0xd8a113c14f044d 0x5340d34363851a 0xae614482b8834f 0x11ba15bc289056d))))) (q (q (q (q (w 0x544238446f82a2 0x11c62218a9882a3 0xc7254cc43515cd 0x10ec594431d8876) (w 0x2c8e0528b2295cf 0x240a57bc42d15ed 0x181c35a4903887e 0x25fe21d897e8d6b)) (q (w 0x2b120dac1550369 0x171c5634ac58c16 0xb4e14882d2958f 0x282a340c28b0d01) (w 0x534528478f8f1e 0x29462168b249417 0x2bb2574c28d15d1 0x10b44b54aed8862))) (q (q (w 0x57e0af800692d7 0x280a4fdc43b13f5 0x10c42ad4a038546 0x28064f98a008ab7) (w 0x230ac6150001 0x184400046178c2e 0x630980008c23 0x56a309c64302b5)) (q (w 0x19c414d415b8c8a 0xa6e339829a8c87 0x17ea322c7190bf5 0x1c0c31745fb8e2a) (w 0x18c635486308c5f 0x18ca315c66d0c55 0x1bf435746338cda 0x184e37e86128cdb)))) (q (q (q (w 0x1842321c6fd0c85 0x1b2c33f46118dda 0x636580008ce3 0x185214dc6cb0535) (w 0x1a7433a46158d3a 0x196633586588ce7 0x185a32ec66b0cb9 0x54c00346178cd6)) (q (w 0x5860b0800682a7 0x1a0acc159000d 0x55400341498292 0x19ae3df800682ab) (w 0x1a33ac7cf000d 0x1f84003467f8faa 0x1aa63ee80068d3b 0x1a357c76d000d))) (q (q (w 0x1f6400346cb8fca 0x1e39180068ddb 0x5ba001c00302dd 0xa3c237416f8f82) (w 0x546147815088df 0x542147c47b08dd 0x21343e8415188f6 0x11ee14b847488df)) (q (w 0x24ea23cc48308f1 0x122455146fd8326 0x56614b81588e07 0x19aa0a4c7bd0291) (w 0x212c33a4287850e 0x5be426816e8cd7 0x19fa33ac5cb1205 0x217434e467f90a2))))))) (q (q (q (q (q (q (w 0x1aa642c86a88d3b 0x1b2a357c7750d5d 0x215437646cb90c2 0x1e39680068ddb) (w 0x2b8238ac43515a5 0x18145284719822e 0x1cb61558a028e47 0x23722adc6050ab5)) (q (w 0xac418d476d8c0a 0xb040c184a08f7b 0x13c435388068f7f 0x1fc4252852509de) (w 0x201458187ff0ff6 0x2012353c8011666 0x25bc12e47c19666 0x1dbc0668b568f9f))) (q (q (w 0x1f562cf82230fa3 0x72c0b184c90a75 0x1f543fa47d99492 0x1ff43f9890b0fd6) (w 0x1f76066825c8fab 0x15842e487d50acd 0x1f5658187f108ea 0x1f5430089a91009)) (q (w 0x11d42b085bd100e 0x2c0c3f887fb055e 0xd0c1a2870c8fc3 0x180423287f31216) (w 0x20142318327100e 0xe042c28581070a 0x1fec15787e10ad6 0xd0c353470d8fe2)))) (q (q (q (w 0x167c1be85fb0c3a 0x1fc43fd82af0fe6 0x17fa353c3270ffa 0x180440387e18b7a) (w 0x118c35387c10fcb 0x1c34485837906f6 0x1a9e3f887fb055e 0x1a9c386c5c70bfd)) (q (w 0x1f0600e82508d4f 0xd9a425c0031271 0x237635388518552 0x1a9c15483670fa9) (w 0x240e18585388fab 0x14e4105823d0501 0x2b3a49dc3490616 0x1e4406687dd12e2))) (q (q (w 0x119c08a81350ede 0xf343f9874b1276 0x20143f683490b6a 0x1fac30186011002) (w 0x16f42e48223100e 0x1fd442885610ace 0x1f5458187f108ea 0xcdc23147d58d4e)) (q (w 0x1fec38984231277 0xb244bd49a98552 0x169c1b981bb0316 0x97c29285270b52) (w 0x187447380e701d2 0x1c1c38286330c42 0x129427885db0e16 0x144c3b78801019a))))) (q (q (q (q (w 0x1fe43fd83fb060e 0x1ffc17987b10fde 0x132449d88070b2e 0x164c3f581650466) (w 0x4544d485bd0b92 0x1ff43f88475156a 0x15ac58186a70552 0x242c48041bb900a)) (q (w 0x142455342f38752 0x1c4c19b82f31277 0xaa43f884750ff6 0x20142b58b030d4e) (w 0x6ee3fa87d50376 0x25ea179ca4d11d5 0x164a255c4a90956 0x6ec2de8593848a))) (q (q (w 0x6ee3ea86a70552 0x1bfc3b784070bb5 0x1fcc485859f11de 0x1ff40dd857f100e) (w 0x6ee3ea856b0fea 0x26a613781c30361 0x176a0ddc8dd0375 0x14a246ec8ef0dfe)) (q (w 0xd245534a03921a 0x181c40388010a12 0x1a9c3fd88050c02 0x1fc423a8ad094a3) (w 0x2b3c3f94aa39606 0xf8426885de95a7 0x25bc4ea89af04be 0x1e44569874a8bbf)))) (q (q (q (w 0x2ad455881150276 0x2ac422e89789563 0x1dbc06685df0c6e 0x17dc2b587ff07f6) (w 0x11763f588070fda 0x2b3c20385df0c6d 0x1e443a5876f01ae 0x1fcc08a81350276)) (q (w 0x2a8c3f5845d08ce 0x180c40087ed0692 0x29442c1857f100e 0x15ac3538b030ffe) (w 0x1f540dd88510bee 0xf4a0ddc7f50d4e 0xba4596445d8d5a 0x214609783d28fab))) (q (q (w 0x6ec3f883370fa9 0x2bd440041bb8d4e 0x1e42184c3090692 0x1f3c31b46a7966e) (w 0x158c1be85688f9f 0x201c300880494a3 0x6ea551c5850b02 0xbc418d41bb8876)) (q (w 0x14ec0e58a489563 0x7342884ad38a6a 0x185a592cb6715c3 0x3ec04f8b29813a) (w 0x17744b983e0813f 0x1c52599c407019a 0x1e443a584070132 0x45409a813b0ede)))))) (q (q (q (q (q (w 0x2d962c0890496c7 0x24d25b3c1ef0509 0x17744d78b110b6a 0x2db63ff880109e2) (w 0x159c5b7c22316ad 0x2d945698935092a 0xb845b683431322 0x201c1bd838507f6)) (q (w 0x1fb25b6c76f019a 0xd0c2348b6396c6 0x2db459984f11002 0x201c3ff876f0fe6) (w 0x25964b285dc96db 0x1d2c20380cd159e 0x4d409d876f0f22 0x1fb43f98b71822a))) (q (q (w 0x119437c880109e2 0x2db640387ff16da 0x141c5b9c2c11421 0x19dc20285dc96eb) (w 0x12bc25681f70c32 0xd1429285290e4a 0x1fbc3fc8467064e 0x2dc43f644058f62)) (q (w 0x26bc366893d080a 0x20042788b1111de 0x16f44038b030ffe 0x171c3fa85c90fd6) (w 0x125c1254405900a 0x1fac3e882230ace 0x2b4c2e387f50b92 0x1fcc49a84050686)))) (q (q (q (w 0xdfc1bc8aa90702 0xdac0dd8b0316da 0x16f43f887fb055e 0x171c3fa85c90fd6) (w 0x17fc2e3890b0bfe 0x10164ea8b1086d7 0x93a1b5c43b06d5 0x176230cc0a70306)) (q (w 0xd9c2b047d18d9e 0x2db60018a10927b 0x2b3a5b8c3550ac9 0x1d2c3b78b778192) (w 0x1c025bcc1150276 0x1ffc4008b7b89e2 0x8f41b3856696fb 0x125410587030502))) (q (q (w 0xc6c5be85130a72 0xaa40dd87fb126a 0xfec2fe8b0307aa 0xdac18383010616) (w 0x274c2de88070b92 0xcdc1b54b7f8fda 0xdac154845c9703 0x17f45c0846708c6)) (q (w 0x1fca5bfcb7f13a6 0x13444b24b6396c6 0x259608b871901f2 0x1e425c1c4b50a25) (w 0x1244b28b859516 0x2ccc5c3c0cd0642 0x1dbc5c1880109e2 0xfec180874b0fe6))))) (q (q (q (q (w 0x1fec55a8467079a 0x1bea55ac8070ffe 0x1c2c4898b8701f2 0x200406684f10bba) (w 0x1fec1fd8b830ede 0x1fcc55a8115100e 0xb843ff83210092 0xf5c4b2876e8df7)) (q (w 0x3e431c89a10742 0x4543c880d70132 0x2cdc3a580490fe6 0x1bec23183a9079a) (w 0xb84190831b0562 0x2d8c55a88070ffe 0x1fac5bf8b81156a 0x17f42de85c9100e))) (q (q (w 0xdac0dd8b0313a6 0x18e41db8b4a87af 0x25960c18a108df7 0x93412581830151) (w 0x280e2788a02956b 0x171c599c4390bfd 0x3041aa83f29697 0x248c5674b638746)) (q (w 0xf5c5a587f49247 0x2dfe545832087af 0xcdc21589f305d2 0xdae1b583d71216) (w 0x2004592850f15e9 0x1fec1578aa31606 0x2d921ebc36b0fe2 0x1f94402450f8786)))) (q (q (q (w 0x1fec15783d70a1e 0x10ec0dd836b0fe2 0x1f961a1846687af 0x20043008b831009) (w 0xc2c4c28af5100e 0x6ec58187fb0fe2 0x2a8e1b583d70612 0x16cc31b856b0bbd)) (q (w 0x1dbc5bc80d7080e 0x12d409a87f30f22 0x180440088050fda 0x201c3f587f50c06) (w 0x16f42e485c708ce 0xc2455189d30bfa 0x6ec1b585f707ae 0x3da0ddcb030ffe))) (q (q (w 0xf7a184c9210c7a 0x275c1d1436b92e6 0xd6c1db809907be 0xd6c3f943d78b2a) (w 0x2a8e34983de92e7 0x1e443a580c9159e 0x2bd608a81350276 0xdae066836b0bb5)) (q (w 0x1ffc5b2c4f1163d 0xd6c1b587eb0b9a 0x200c402856d0b2a 0xfec3f988010376) (w 0x105c3fa876f1216 0xabc210880713a6 0x175a5c0c7f10ff6 0x26bc1ee854d099e))))))))) (q (q (q (q (q (q (q (q (w 0x1bc43488a41170f 0x1bc62b685950dde 0x169c1db86ad0e95 0x11a456984a30de2) (w 0x1fac2e687ff0686 0xfec3f9835b06d6 0x105c3fa876f06fe 0x15b42ca89d30bfa)) (q (w 0x201c0dd8803100a 0x1fc43fd82af0842 0xabc20b890b1702 0x1fb2356c7f10ff6) (w 0xbc459646f195ea 0xe142da86ac9703 0x1fc43fd82af06fe 0x1f742a383de8d5b))) (q (q (w 0x268c07a45478bb6 0x2e2e545810e9713 0x13b45c6c1c50a29 0x2de43c84b8f89ca) (w 0x26437d4b91826a 0x1e442ca835b16f2 0x1bee09d874b026a 0x13c458a4b798fe6)) (q (w 0x740a94b158ada 0x2e5611189289727 0x295c34685510746 0x15b42ca8b111242) (w 0x1bee37d87ec972f 0x1a8a5ccc6730d79 0x2e6e1db8099023a 0x20025cec0990745)))) (q (q (q (w 0x1540884b15962a 0x23ac51b8ae280ab 0x249a51bc56d08da 0x2cc2493c3a50092) (w 0x45c1844b9f87d2 0xc9c2334ba18132 0x2e9608e8ace9747 0x10ac232813513e5)) (q (w 0x2cdc4f94ba78fda 0x2eae0cb82849753 0x17f423286fb0fe5 0x2ebe17b8680975b) (w 0x6ec4018bad1009 0x17625d6c9d30d5a 0x13c44778bb18dfe 0x201c2b686f91002))) (q (q (w 0x1fd42e585c10ffe 0x20142ca86ad175a 0x2eb64e981bb1006 0x25ea1b5c40706d5) (w 0x14aa27dc4fb09f2 0x16962d2828503de 0x25ee14281c70435 0x1b3437785a50b59)) (q (w 0x141a2d2c6ef0b4e 0x16fc3fe82b108f2 0x268440384a5073e 0x23bc4c08b970b4a) (w 0x20142ca87fb0fe2 0xd0c3f688011006 0xea40dd880306b6 0x119c1938bad0fe6))))) (q (q (q (q (w 0x141e35689d30bfa 0x201c1a18b751629 0x172c2e087ff08f2 0xc9c28387f5162b) (w 0x200c40286ad08ce 0xea44e985fd0376 0x141e3f887fb175a 0x1dbc3c880c71741)) (q (w 0x173c3f587ed026a 0x1d2c28386fb0fea 0xabc5d683c50fe6 0x20142ca87f10ff6) (w 0x141e4e981bb1006 0xea41938b151215 0x6ec401846508ce 0x201435687f10ff6))) (q (q (w 0x2ea428389d30bfa 0x243429245078a0e 0x242e27885248df7 0x15043ee86690bb5) (w 0x16d22a0c4070a92 0x101c57a4b158b12 0x19ec15c4b758ede 0x16743f94b978c2e)) (q (w 0x2ea657085f29743 0x16242f94bad8b12 0x2e3e1778b8e9767 0x101c251856b16b1) (w 0x13c43b785b90b6a 0x15ac4b9836a976b 0x2ede1e1876f0b6a 0x151e20380cd0a8d)))) (q (q (q (w 0x1fac2e68bb50ffd 0xf0c4008327176e 0x2ed458a8806976b 0x118c0dd88030df2) (w 0xf0c35689d30bfa 0x141c3f887fb055e 0x15ac3e88524976b 0x13c42dc85b50946)) (q (w 0x1ffc40386f91002 0x2ed43fa85cb0b82 0x274c2fe8463064e 0xabc28383c30d5a) (w 0x2e9a5dac7f10ff6 0x1ab42838bb50786 0x141e3f887fb055e 0x1ab6064840707bd))) (q (q (w 0x1e422c7c2450b1d 0x163c2f94ba781fa 0x2db63fd8b6c8b1f 0x2db25dac4030edd) (w 0x12cc1b14bb7838e 0x139417083dc86c7 0x12ce19d847306aa 0x2afa5dcc5951241)) (q (w 0x2eee2c78abf86fe 0x1dba5dec4f10bad 0xb3429a4bbf8236 0x11cc2724bc185a2) (w 0x16b411c857a9787 0x5ec127457b8b4e 0xabc1b2833a978b 0x15425e3c7fb0fe2)))))) (q (q (q (q (q (w 0x25442274bc9952a 0x15b45de4bcb8bb6 0x2f3604883a2977b 0x5f40e282a30a29) (w 0x2f0e2398bc309da 0x158a15fc2bf0941 0x60c15f4bcf8ad6 0x127215fc4731422)) (q (w 0x6c25e8c4a105a2 0x3da0d8c26f04f2 0x3da5e9c0911226 0xb6c4a34bd592ce) (w 0xda41764bd785aa 0x119a176c4390552 0x26bc2ed4bd9869a 0x2f7604c8a2a97b7))) (q (q (w 0x2fa5efc56d11b9 0x12dc5694387870e 0x8bc12544b78546 0x2f3e2358bce97c3) (w 0x1142551caa301ed 0x49c5a34be38822 0xc2c5c64b47822a 0x24825c6c4e509da)) (q (w 0x2e64258461f8c3e 0x2e664a885dc8963 0x43a5f2c41108a2 0xb8410f4be78092) (w 0x17041f983f506aa 0x2fa61d485b4843f 0x2fae1af809d074d 0x126a5f6c4ff09c9)))) (q (q (q (w 0xf1c1574bef8976 0x9042c84bf1879e 0x12d42dc4bf3849a 0xdfc18388d697eb) (w 0x2fde25f85b891af 0x16e25fcc4ff0a69 0x16442da4bfb8976 0x2ffe1b483ee97fb)) (q (w 0x1be03780b101f5 0x14a4165818d0961 0x162c2d940b18a4a 0x260451e854c831b) (w 0xbb62e582ec8597 0x16e2258c2450b21 0xaa42834c018982 0x5942c84c03854a))) (q (q (w 0x17342ff4c05898e 0x2fe61a68bf8980f 0x112c34183270a71 0x160c2da4c09889e) (w 0xb6c4748b3c9817 0xb5425b4b3d859e 0x19be337828e981b 0xaba363c95d0d8d)) (q (w 0x8bc59c4c0f860e 0x304e5d088029823 0xe7c3dec2e10f79 0xc9c3f9835b15b6) (w 0x248434f868d0896 0x200c1d48c1311de 0x305e066876e982b 0x1a441cf87bd07b9))))) (q (q (q (q (w 0xaa45ff4c19934e 0x12545c6cb8f171a 0xbbc596831b096a 0xde45ff4b8f8b96) (w 0x172c5c788d70cea 0x1fc460a87f505de 0x2e3e16d88070ff6 0x1e4260ac197098d)) (q (w 0x3b40608c1b821a 0x1a641d183df0122 0x248460ec1150d1a 0x1fcc2ce835b0e46) (w 0x1fd440188070752 0x3086092876e983f 0x2df2611c7f70e96 0xf1c15787d5096a))) (q (q (w 0xb6c3fd87f11846 0x1a7c225832715ae 0x16741d487f711de 0x1fdc5c78c1f0fe6) (w 0xaba5c7c803100e 0x172c2ff4c1f89fe 0x16ca613c7f5184b 0x30843a583c70962)) (q (w 0x200c3f9859d15ae 0x2e3e3fb8b8f0752 0x308618d82cf1659 0x2b5a60dc0ed1835) (w 0x17fa60ec921183a 0xd6c60e4c298b7e 0x1fdc3f9859d183b 0x2ffa615c3a91006)))) (q (q (q (w 0x27443fa4c2d85d2 0xae25c7cb8f1856 0x185c340867b0532 0xf7c008803b010a) (w 0x2161d1839f07ba 0xb9a14cc1c5035d 0x306a33dc9bd0cfa 0xc6c15883a70122)) (q (w 0x16d233ec1150182 0x30ae2eb8c1b8ad6 0x11dc2724c2f900e 0xbdc6148c2e9863) (w 0x1fbc3fc84cd0cf6 0x12d40c24c2f8076 0x16e41278c338982 0x16c39283351002))) (q (q (w 0xe9c04f80910f22 0x19f4158804908a2 0x1fbc18d83211642 0x242c400467d8f62) (w 0x242e2dc84a3096a 0x183425182b5091d 0x154c2b580870b62 0x15f2306c46d0a9a)) (q (w 0x15f62a68553046e 0xcfc61ac589055d 0x2c44008339120a 0x242c403857d099e) (w 0x19f4193860d0ffa 0x26f433b829b0dce 0x1fc461787ff05c6 0x1ec43f787f90ff6))))))) (q (q (q (q (q (q (w 0x1a7c1d583af0b42 0x18f447786ff0d9a 0x260451e8a9d0d1a 0xf7c01d82e1183a) (w 0xd6c490869907ba 0x306c2ed40b19006 0x304c05887f28537 0x309c058cb8f0fee)) (q (w 0x20042788c2a8cfb 0x23bc37f85b9096a 0x1b9a485c7ff0dcf 0xaba373c7ff1742) (w 0x1b9c4034bad975a 0x2e3c401867d13a2 0xaba33ec0b10fea 0x1b9e2e0841d1766))) (q (q (w 0x153c5d9c2230495 0x12440b885b50ad6 0x28f454e846d0946 0x16e44018ba11302) (w 0x1fd43fe8c250ffe 0x2c65c780b10cfa 0x19f607c80c5013d 0x2ea5c6c2ef1719)) (q (w 0x664fb80230032 0x30725c7c6d70a51 0x16543fb87f30da6 0x2e8640180b1100a) (w 0x1fd2042c35b0109 0x122c6184ba19742 0x30945d04c1385c2 0x2fb61758bec9743)))) (q (q (q (w 0xbbc33a8b9f07e9 0x2cc61778b309837 0x309e2ca8c1d0fe9 0x15b4251861b0b4d) (w 0x16542e0880715a6 0xc8c00e8a108c37 0x11e4615cb730942 0x15b42ed4c2f8fe2)) (q (w 0x17fc2e088071863 0xc9c22586a1135e 0x1fcc3698c27185e 0x2e8405888050fee) (w 0x6e426a4c279006 0x61c0ad84f30a4e 0x15c42d684910ce6 0x129419783290ade))) (q (q (w 0x1fbc3fc88011202 0x1bbc366846d0f62 0x1b044c08a9d11de 0x13ce2ca87fd1622) (w 0xc6c174861b0bfd 0x293a2b7c44b064e 0x134c26a82f5007a 0x128c254853509de)) (q (w 0x236c1ac835f001e 0xac4249839f074a 0x1fd419384f30ade 0x1fcc3698c1d0896) (w 0x11b43d887ef0ff2 0x248434688ef0d3e 0x2c443608981153a 0x1ffc40285950ffa))))) (q (q (q (q (w 0x190c33c400f9006 0x2e84613800e807b 0x2db2007c0b10fee 0xf72058c27d04f6) (w 0x13341ad80851826 0x12ca249c691134e 0xafc19d44b382fa 0xbbc3fa83dd06aa)) (q (w 0x167c3fe8bc305c2 0x2bf400742bf8b8a 0x1ffc2788b9889e7 0x16c5d3456f900e) (w 0xe7417083210092 0x244c34883df07c2 0x305c2ee870b0dfe 0x171c3fa85c90fd6))) (q (q (w 0x19cc37485788c37 0x13c430d8b7c9743 0x17fc3f988010ffe 0x112c19383350e4a) (w 0x1fdc40384f30ade 0x2a82279c801001e 0x1f84279456f8602 0x1a641f044f3801e)) (q (w 0x186c3924aa19242 0x128c5ac8327066a 0x13c42da85b90ad6 0x1fcc48585c50ffe) (w 0x186e1d488010b8a 0x23bc15f8a8d0ffd 0x1a7c34888071002 0x12825d3c6a1135e)))) (q (q (q (w 0x25962398b7312ca 0x2014403861b0bfd 0x171459a8b7c8c37 0x17fc30d87fd100e) (w 0x191c3fb800f09e6 0x201427983a9001e 0x186c2d086d28c37 0x14d2279c7f709e6)) (q (w 0x15ac2ed461b8606 0x113c35089af0b66 0x2db259ac4b50fee 0x155429a8b2b0396) (w 0x16cc19c893f0b06 0x2cd461183c7055e 0x1fec3f885c5181a 0x1fcc2cf87fd096a))) (q (q (w 0x17fc279800f100e 0x2cd45a3876e9787 0x2cd627987f7100e 0x30406b8b8b0f21) (w 0x1a6461082e107c2 0x112c4908115064e 0x1fac3fa869f089e 0x1fc42e485c711de)) (q (w 0xce45354b478bfe 0x2f0c59a8b4694d7 0x2b4a59ac00f0fee 0x2d1e157833f097e) (w 0x2f0e2cf8bf50ff9 0x2e2a597c2a3165d 0x30240608791022a 0xb8418187f507c2)))))) (q (q (q (q (q (w 0x1fc41518b2d0faa 0x171c1b285609717 0xa942c08b2d05e2 0x1a645c58c09968e) (w 0x2b5c47789210d3e 0x1fec3f88bf508ea 0x2e2e3f98bc315fa 0x304e19388f50895)) (q (w 0x2cd43f98bc31716 0x2cd6279800f0fee 0x17fc2e48c170fd5 0x2cb43fa82e107c2) (w 0x30243f882a30faa 0x2fd423a89210d32 0x2f0c3fd87f115fa 0x2e2e40283a90fe6))) (q (q (w 0xabc604c5810b69 0xea45c58339067e 0x3c3fd87f1166a 0xaba59ac4f3100a) (w 0x2afe27e8bd7157e 0x2cd600787e11669 0x30aa3ecc3030fb1 0x5f43fd8aa708e6)) (q (w 0x2a2c3e080649717 0xb8427283250abe 0xe8c1ee82b10122 0x1fd44d38691073e) (w 0xce42258bc70d3e 0xd545c58327068e 0x1fcc2e2833b02fa 0x5f62d086d3126a)))) (q (q (q (w 0xc6c1708c1707c1 0x1fd42e487eb16e6 0x24412747c18b8e 0x1a7c34887c096e7) (w 0x49c3b747c1889e 0x1fb429c82150e4a 0x1e42392c31b0606 0x1a0c1818b7f96fe)) (q (w 0x2eda341c93f0a6a 0x159c49fc285047a 0x164c34184b9092a 0x1c943f682a9022a) (w 0x239c3b645938b42 0x1fb2341c56b0b4e 0x12543418567127e 0x2b4c55884a30972))) (q (q (w 0x24d43e081150b26 0x201c0be85a10da6 0x2ac224ac5c70fea 0x35c5bf45938e4a) (w 0x27541ee83df05c2 0x164c158839f0d0e 0xd5460c869f089e 0x171c3f587f5092a)) (q (w 0x1b4c49a87f30b92 0x2b4a24ac17d0b42 0x12542ff45938c36 0x186e3ec8aa6892b) (w 0x1fec3f88495165a 0xc920bec17d0b42 0xb84192449585e2 0x1b4c609817c8d07))))) (q (q (q (q (w 0x2b4a0bec5a1126a 0x171c2e28ab105a2 0x17fc392c33f0546 0x13cc00787f702fa) (w 0x3e00787e1166a 0x1a7c4d386910109 0x19ea042c59d089e 0x13ce1ef817d81aa)) (q (w 0xebc1d586990652 0x2b5c490855b15b6 0x1fbc3fc835b0b3a 0x1fd422187910fee) (w 0x1fcc4018807087e 0x1db62668801001e 0x1fcc2ce8bdf1009 0x26f430687fc8f83))) (q (q (w 0xca4172890b07be 0xeac34c8a57153a 0x156c56d83a9075e 0x2b5c4908b111302) (w 0x1fbc3fc876d0ffe 0x167422187910f62 0x20043e087f306b6 0x10fc3fa88071006)) (q (w 0x1fdc5df87f7001e 0x183600784430f22 0x1c8a3b6c655044d 0x1bfc14d47c18b3a) (w 0x16743e083a911de 0x1fd440388030fe6 0x1f0600787f7087e 0x1fdc3e086d30e45)))) (q (q (q (w 0x1fd4401859d100e 0x2d2400787f3087e 0x110c3c887f70c1a 0xafc391460d801e) (w 0x1fcc227869f0d22 0xafe21f87f5100e 0x123c1c684f307b9 0x19cc28d86b102a2)) (q (w 0x26bc54e83290bba 0x2c444c0855b13aa 0xeac4b287fd0b3e 0x1fe426682bf075e) (w 0x110c3c887f30fde 0x14fc21f87f5100e 0x2e6422741519002 0x201c40082bf89e2))) (q (q (w 0x135401c81a689e7 0xa3c07d8a9901ee 0x1ac432489130d7e 0x19cc0db870b0dfe) (w 0x15ac1948b6d0bae 0x16d422886851816 0x167c1cb87fd174e 0x13c429f87ef0ff2)) (q (w 0xebc1d488071002 0x13c427987010756 0x1e443f981510ffe 0x10fc3fa88070886) (w 0x1b4c56b40399002 0xe601c8151926a 0x2f0c59e84b30ff9 0x13bc5af41a78b3e)))))))) (q (q (q (q (q (q (q (w 0xcec19f84bf0a6a 0x2d0a0dbc6a1135e 0x25ac1d180d70122 0x1a440d381b706aa) (w 0x201c227869f134e 0xf7c17a817c834f 0x2fb4157417d87ba 0xcec2da85810ab2)) (q (w 0x69c1d485b9097e 0x135a0d3c7fb0fe2 0x2b44137846b033a 0x1fac06083db045e) (w 0xd541ce8a9901ee 0x1a7c35f86ab1226 0x6dc356876e836f 0x2b5c227869f0d22))) (q (q (w 0xe40d387ff100e 0x1e4421f87f50c1a 0x3c2fe87f30886 0x35c388433b8fee) (w 0xf6e1aa83910612 0x1af430b82b50311 0x17743398677099e 0xf7c17182e501a2)) (q (w 0x1ff423a83db07ba 0x1bfc34c8a9d17ea 0x2f0c47789211302 0xcec1d483af0756) (w 0x1fc42d081a70ffe 0x17f43d887ef0ff2 0x201c22187910fe6 0xe428b843f0fea)))) (q (q (q (w 0x5443fb800f0c1a 0x1e443fb8bbf0fee 0x2b5a01cc00f0886 0x27bc1ef41518b3a) (w 0x10140be41898d22 0xeac0c4869f08a2 0x1fe42668151075e 0x5461ad859d0fde)) (q (w 0x185c079800d074d 0xb940688677013e 0x11441ee83df0652 0x1a7c31e868d0d32) (w 0x23bc49083af0756 0x1fbc3fc87ff15ae 0x20041ad859d0f62 0x1a7a006c7f302a2))) (q (q (w 0x27e2ce844f0926 0x2fb40a8cc350b69 0x251c25a84bf08ee 0x23bc34f8451064e) (w 0xea436987fb0fe2 0x1ec43f784fd013e 0x27e3f988030b3a 0x1ba20bec9ef12d5)) (q (w 0x15f417181898ce6 0x2c4434c8a5707ba 0x2fd43fe846d1242 0xec436983af0756) (w 0x27c3ff817d0752 0x200c2ce835b001a 0x1fcc2fe87ef0ff2 0x10fc3fa84430f22))))) (q (q (q (q (w 0xde458a400d8ba6 0x1ff42398561127a 0x1fcc49a859f0afe 0x69e1178564813f) (w 0x10fc006809f15ad 0x191c369409f8bfa 0x3404f82e38752 0x27e3fb800f0072)) (q (w 0x113c56b81b702f9 0x17f404f87ff05c6 0x1fd422187910fe6 0x3c01c800d087e) (w 0x24a407b400d8fee 0x1e445df800c8073 0x363fb800f0886 0x3440384110edd))) (q (q (w 0xb0424f400f8fee 0x6bc273409f8306 0x6be34686e282fb 0x320dbc56b0aa1) (w 0x363fa87f7176a 0x3a171c2bb17dd 0x36006843f13a2 0xfba007c4bd0b65)) (q (w 0x10fc1748987173e 0x2b1436b852a8677 0xd6c1d143db866a 0xb844b983e287df) (w 0xd6c1cf44758642 0x12ce252852a8927 0xf741ad8af11005 0x3ec3f5863713aa)))) (q (q (q (w 0x264006843b0e2a 0x1a8a267c7f30f22 0x13ce2ce809906b6 0x167404c82b11401) (w 0x2aa417487f30636 0xea421d87fb0fe2 0x275c1d345598f22 0x1c5c249455b87ba)) (q (w 0x2e122bec3230562 0x124c34389d50d5a 0xc843f9835b0b3a 0x109c39683010562) (w 0x10ec23484670752 0x1fec0068c03083e 0x1dbc40387f50fe2 0x1fcc1ad86f08c1b))) (q (q (w 0x1fd42038649801a 0x1836306876f100e 0x17fa351c96d04bd 0xb3c358c31b07ca) (w 0x107c21d84190a0e 0x1fc43fd800d1806 0x2cdc2ac46bd8c1a 0xba43a583210092)) (q (w 0x107c21d8aa9079a 0x1fc43fd800d1806 0xa8c22e46d3822a 0x126a22ec00d1806) (w 0xb3c18d82ef08f2 0x240422e850705b6 0x119c36988050ada 0x300c20f843b0d7a)))))) (q (q (q (q (q (w 0x14fc3f887fb001a 0x1176403860d0752 0xb6c1678ac915a5 0x300c20f843b0a0e) (w 0x85a35ec7f10ff6 0x14340398191026a 0x14d429d849d0ab2 0x4541e684b50e96)) (q (w 0xc84024841908ce 0x192286c43b05d2 0x14341e9812f0272 0x119c590832108f2) (w 0x106417487d505da 0x10ec22e86bd0546 0x1fec0068c03083e 0x1176306853f0fe2))) (q (q (w 0x2df42acc5cb1719 0x16741fd853f08ee 0x300c20f84630fe6 0x3421d87f10ff6) (w 0x1af6403860d08ba 0x141c35e82bb0d61 0x107c22e84630832 0x10ec3f887fb1806)) (q (w 0x2d1a358c00d0c1a 0x1fec3f886bd9662 0x1cc59b80648da7 0xc6c19082d10a76) (w 0x107c21d82ef1642 0x1bc63f887fb1806 0x236c2a6838d0b4d 0x260454e8a3d11ce)))) (q (q (q (w 0x144c3fe84a308da 0x15b437887ff096e 0x1fcc2ce86d3100a 0x118c20c85070d62) (w 0x10ec306845d08d2 0x1fec0068c03083e 0x133a1c6c8070fe2 0xc6c02482e1166e)) (q (w 0xb3c08a874b0646 0x101c23184670796 0x107c21d87f5084e 0x201c3f887fb1806) (w 0x200c0dd82a30ede 0x3ea22ec00d071a 0x4d43c884cf8132 0x1c3422e4513822a))) (q (q (w 0x3421d838d1006 0x12427986a6871b 0x1fcc2ce874b0afa 0xe344c28467022a) (w 0x1fc43fd8c03083e 0xf241e6800d0876 0x30a222ec3a9001a 0x341c6857d8876)) (q (w 0x107c21d84748c1b 0x1fc43fd800d1806 0x2614428846688eb 0x1fec601841f071a) (w 0x1a9e006843b0fe2 0x32407c804908e9 0x4543b786a70f22 0x107c21d898508ce))))) (q (q (q (q (w 0xe343f887fb1806 0x1a643228913001a 0x117440285951242 0xa8c1678ab088bb) (w 0x107c21d860d08ba 0x1fc43fd800d1806 0x1fb222ec8030fea 0x14e429a81970162)) (q (w 0x300c20f8aa90a12 0x341c687f10ff6 0xb3c5eb8ab088eb 0x19243fa460d8546) (w 0x1dbc40183fb08d2 0x300c20f845d08c6 0x3421d87f10ff6 0x19262de89d288bb))) (q (q (w 0x1176006845d071a 0x106c5548ae10b1d 0x306c2318c2d0b82 0xe3422e85c10836) (w 0x1fc43fd8c03083e 0x1e422c7c00d0876 0x20142ca811517ba 0x1d2c3f9880308ea)) (q (w 0xb3c191804915d6 0x163c2e0833b0a0e 0x117420d846708c6 0x1fec601841f071a) (w 0x2cdc006843b0fe2 0xe3422e841b08ce 0x1fc43fd8c03083e 0x1fb223ac00d0876)))) (q (q (q (w 0x119c32289130a26 0x1d2c1e489350fe6 0x118c23a81bb0796 0x300c20f845d0836) (w 0xe3421d87f10ff6 0xb3c1918049001a 0x106c23a84630376 0x300c20f838d08ba)) (q (w 0x3421d87f10ff6 0xe362c585b4801b 0x2c222ec4c10161 0x2c622e853b0422) (w 0x8445b6858b0b75 0x117429a853b0a16 0x141e2f685b288eb 0x2612289c35b15e9))) (q (q (w 0x163e23484670792 0x1fb22ddc62104bd 0x201c30488050162 0x1a9e30588010c0a) (w 0xabc22e85890b65 0x1fc43538339067e 0x182440287ed0ff6 0x182c4008605100e)) (q (w 0xce419f81508d4f 0x1b4e353800c8d63 0x1fcc1ad8b750fd9 0x20141e481bb1006) (w 0x3082378c00d0c02 0xc04388c30b15b2 0x1fc455486f108ce 0x180440287f50ff6))))))) (q (q (q (q (q (w 0x3430188010686 0x1dba378c6d30fee 0x1fd4289c7f30a26 0x1bc423486f907f6) (w 0x1fb430188010686 0x1b4c3fb800d100e 0x200c5fb81ba8e5b 0x200440286f10e5a)) (q (w 0x3440386030c02 0x2e72378c6d30fee 0x4d431c87911342 0x1fb400685f51722) (w 0x1d2c401846706b6 0x6ec4c283370fe6 0x1fc41e48aa9079a 0x1b4c3fb87f50ff6))) (q (q (w 0x200a396c3a90de2 0x119c3fa81bb16f2 0x1fb430388010686 0x1fdc006872d100a) (w 0xd0c30689850da6 0x1cb440286071002 0x1fdc00687fb0fe2 0x200a396c6f10da6)) (q (w 0x1cb44bf87f50a26 0x1fc43fd86f107f6 0x118c32386d30fee 0x1bc436987f70e5a) (w 0x1ef41d245138fda 0x18e44ea89a107c2 0xedc5c880990c6e 0x1d2c3c880c90fe6)))) (q (q (q (w 0x20143f6813b026a 0x118c1fd876f0a26 0x25fc3fa800d0bea 0x1fc437887fb0e5a) (w 0x2012289c6d30fee 0x200420f8607162a 0x1cb400685130686 0x1fdc3f886f10ff6)) (q (w 0x12d424d45138da6 0x200c23c850c8da7 0x2aa40dd82ed0faa 0x180c3fb88010792) (w 0xbb63fd87f10c0a 0x182c3f680b11001 0x6ec61640b1900e 0xf2455483c30836))) (q (q (w 0x201c2e080b10fee 0x343fd87f105da 0xcdc55440b18a26 0xabc1c085b285db) (w 0x2004403833908ba 0x1fdc30586050fda 0x1fc405882d505da 0x37a058c00d0ff6)) (q (w 0xabc1bc83f304ea 0xd0c19d8467026a 0x1fec3f8841b0b82 0xcec1418a2e8677) (w 0x200420d834308ce 0x181c3fb88070fda 0x2c440286090c02 0x201a058c513001a))))) (q (q (q (q (w 0x1fb4402880108ea 0xcee304860b0c0a 0xcec40086b1100d 0x1fec3f8860b0c0a) (w 0x180c35e88008677 0x106c20b8419100e 0x1fdc3fd87f108c6 0x37c1fa445d8676)) (q (w 0x4d45d682ef04ea 0x180c40387ed0b82 0xd0c20b880108ca 0x117419b841f067a) (w 0x1fec3f8833b0fee 0x200420d86f88677 0x180430387f7100e 0x2c419d88050c12))) (q (q (w 0x1fda058c00d0a26 0x2c4006843b0d4e 0x2c61c08590801b 0x2e3c562433b8b66) (w 0x9142d9445d866a 0x1436118824a88eb 0x144e20881271795 0x92c12680210151)) (q (w 0x1ac60c8850c8d4f 0xd9a2b1c4730ac5 0x16c08846bd86f2 0x1cb60ce84d48de3) (w 0x4440ca807112f5 0x3341ef474b817a 0x1ec601081528edf 0x12be25684af09f5)))) (q (q (w 0x33e06780d30c2d 0x34e06880d50c29 0x15823dec59b11dd 0x27623e0c38106f2) (w 0x2a7a3ecc49306b6 0x298c0f647eb86fe 0x6cc0f347ef83d6 0x1fe604c89fe8feb)) (q (w 0x1fee1e18bf91551 0xc8a3fec5bf14f5 0xbfc17847ff80c6 0xf8c4eb839e9003) (w 0x6260c4857a900b 0x403c34508cd 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(1,1026919682631073927),(3,9664774160),(6,11677712430),(7,136905574113449),(12,8486475161390424465556),(22,7822338328240803946633),(28,10552339302574729715738),(30,12064621030353373036610),(42,8191075032088662122631),(55,389328223416177169592316521737857825644558),(66,11693295535792812055510775241630536066173310877728),(79,15571148935),(88,1135041812513890484),(103,123615100291544634567647238),(105,122407096840658888262115334),(131,1013417129213616223),(164,1097763),(168,76473745596113478644990146),(169,13020487814),(170,13020520582),(171,138005152481459),(172,1859718),(173,14905419600110310195234),(174,13020504198),(175,13020536966),(176,13020602502),(183,107214464712872),(190,75566571647587284057178284),(194,1035923583082487942),(196,34346715893769085497495991580828807711499473190978),(198,139104932921525),(211,1126034063570387131),(215,3039575),(216,76473782516607279164670106),(217,128655344107691),(218,128655813886123),(219,13651694061332678197298),(221,1094498417932353582),(270,1080969475564880016),(271,503678055741797534969359088697315337003106),(275,1378133375302656018),(276,1378164161628233746),(280,133053390684339),(287,14228545685),(323,1097795),(327,194621209362531),(332,130304611565739),(333,14020647011082321240156),(347,1468220762355195910),(348,1468229558448218118),(351,2596457948433337603579868051341344),(353,69520909383212929630978182),(357,38689980181750314315792466),(361,8486398587000606474374),(369,136904701657289),(371,1486246156249423882),(374,9187505493132019638466),(376,128657491853515),(377,14056963983500848717912),(388,38689980082625488284237846),(398,1013420980121624721),(413,9298280542513307263156),(422,8892357587952331268290),(425,1080987070167130256),(433,2312442308819152052944432278290450),(435,14631469267),(436,16242082003),(437,316950433268988321034756644893),(451,995414275643351176),(454,139104932790453),(491,2454456316664039130489589294383129),(493,2596428235151942711924780267995153),(502,1572959),(503,846786654426053264943509856278),(514,190773858320478),(526,9335079443522806939842),(527,1026944424327389378),(558,2596428236360868531539409442701329),(567,1876102),(568,91819892490375),(570,16712007861),(571,16242229475),(572,133056612294850),(573,15705358563),(585,846786654426053264943509856326),(586,8634076145473805664398),(595,1139547611231781084),(597,20106703344301110340738612848971055138),(599,20771641885508748347590385332159676450),(600,138554908754132),(601,111225898316026437949849648),(603,9298244509318174605513),(611,1080992019110232232),(612,1117020816129196200),(613,1117024664621220008),(615,86441664482162605235052558),(622,11584965138294637936671),(633,2332709864653637165266163386753038),(637,20771479616325677961960456857401491490),(643,139104932962536),(646,133053390684326),(647,9187573055923462873301),(648,1080994218401956012),(649,316950433269001833483308605457),(650,1135039063399170220),(672,316950433379763361069255843869),(675,63145348290971402350547985950191345693),(684,76171255940846431783076059),(685,2393557093766934311933595368341526),(689,9224471048770289459378),(695,8412710712439840768194),(700,13724918087124272185396),(701,62481261175213735669985597362130321492),(702,16980467937),(707,38689980082658477660061722),(711,626472923923402159352547131552),(712,1135041812513849524),(713,9298244509318241714379),(722,68459156684156174889130794248374517840),(725,38690090871222505315172408),(733,238048227180570),(751,8458074324795364707299697092943898),(765,233105055989854),(774,76473450421187801912049865),(775,1035949973643051142),(776,14647012050793696149510),(777,14499591230488700059682),(778,14942159955973048975366),(779,15089733908562725388294),(780,15503450247),(781,5111781311226121239412233716981960),(782,3481969),(783,38689980096170376120893472),(784,3547451),(785,3121523),(788,3514641),(789,3547409),(791,3416349),(792,3514653),(793,3547421),(794,3023135),(798,3514655),(799,1013431976244936864),(800,2028404384168011861222355525255174),(801,14499591248083033849922),(802,237503102500958),(803,139104933011672),(804,16980533473),(805,1589797059895279630),(807,3481903),(809,11179303431549678649392),(812,3350835),(814,3350841),(815,3383611),(816,2580783),(820,3121467),(821,1097829),(822,3219811),(823,282281160255261593010564563010),(824,3285323),(825,14942313105852063088706),(826,129207382008018),(827,15052993570294320398402),(829,262473514573386303199385239562),(830,67962582286409492337299852447543697422),(831,15436136550),(832,32039338462675541940060166),(833,122059079401547),(834,136904701575337),(836,103670111835338168452448288),(838,3514711),(840,3383643),(841,2842911),(844,3514715),(846,16241442930),(849,190769227186202),(851,11946672280),(852,16107225200),(854,104576695506072249255059485),(855,1097756),(856,1089973376486088873),(858,36574286196931022469922886),(859,3039591),(860,173181672276062),(861,197370928087134),(862,14631510227),(863,3383659),(864,3416427),(865,3039595),(866,3481963),(867,2974049),(869,16644096120),(871,3121521),(872,3088753),(873,1121528813870399686),(874,1139548160517701813),(875,3023201),(877,124524082331790107717861432),(878,7121285473553404313736),(879,238048227246122),(883,626472924218563573681246240962),(886,15704572010),(888,999887088878010513),(889,97867877499015),(890,11946827945),(892,132506252443864),(893,38689980168235667545636944),(894,136355079839911),(896,4722929497701501091932),(897,16645005533),(902,16309272795),(903,999887088877944967),(904,5050916745511738915743347873759426),(905,623997346814237133501460283602),(906,27808651491856696322809878),(907,188574835064926),(908,3209999204295301636121),(913,4612217496515839197216),(914,9298289550262921838793),(918,1630397080600928354),(932,10201645080),(933,39881343103327921030960129112242593942),(950,1801471740275482642),(951,104575551798932480008347677),(967,10604298270),(984,13020487831),(985,1458311),(987,12483346490),(989,2535581007247608269364473383739406),(990,1860057022566555742),(991,15503999111),(992,1126033512673779925),(994,98967590600790),(996,14630830170),(998,15033483360),(999,157783878418458),(1000,1661898639633449068),(1002,69521425968612585948905666),(1004,2393609087853084119218301054795802),(1006,1414180314733232157),(1008,16980533470),(1010,1085491220154384544),(1012,1135006073687965820),(1013,68917073748282960992862402),(1015,1053944579131490446),(1018,8633913992795529773222),(1020,2393557092557860841777692175179790),(1021,616566986015765833424005963970),(1022,1139544862318485724),(1023,999913479774527647),(1024,128657491894475),(1026,2393557093464592176565495817355290),(1027,1013431976714305681),(1061,8412589094907325808808),(1127,8264925050529462878257),(1128,864786795631353905),(1129,1612353544764842051),(1130,1612353544764842019),(1131,1026942225639678146),(1132,122059348320398),(1134,4722929497702037962844),(1135,3383583),(1136,9150621011627119288416),(1137,9150621011629736509529),(1138,9150666047626010296409),(1139,3449209),(1140,1094503917638443206),(1141,13872496542763753201752),(1142,2892063),(1143,227057742037086),(1144,38690238458685344117882936),(1145,8670996651920387014850),(1146,194072393203806),(1147,38689980096170375852458016),(1148,2892091),(1149,8855473062466563088465),(1150,3481959),(1151,15680263944040574664742),(1153,1085489020191482032),(1154,1121530463808970968),(1155,1026940026280878283),(1156,68916963049800270660255886),(1158,202868486226014),(1159,38689980168233467851178032),(1160,1026937277300359313),(1161,3547423),(1162,1058448728514674830),(1163,16308986006),(1164,11745304711),(1165,1661854653933240334),(1166,1661854653933240358),(1167,1080983764853334109),(1168,235304079245406),(1169,316948316837115698554073202713),(1170,2482463),(1171,6937133792694810468780877012975631),(1172,1458199),(1173,137454793089219),(1174,15436030071),(1175,15034171487),(1176,16644882551),(1177,86441664500191847218667534),(1179,11142315338119512449038),(1180,13020586118),(1181,626472622171585122908373622984),(1182,9224471048769685373140),(1184,11179150264627227738126),(1185,1013416029701980302),(1186,995401079087431770),(1188,1121528814205984944),(1189,626473226044154078919239401626),(1190,127558852821167),(1191,9335178538109382574258),(1192,3121505),(1193,1085491220154351776),(1194,1121530463808848073),(1195,999895335282401434),(1196,1097814),(1197,16912531580),(1198,3514721),(1199,136904298733721),(1200,132504104542368),(1201,8892344075504450085024),(1203,86745150360733360006496288),(1204,14631026783),(1205,316941969902793790644325449754),(1207,3416379),(1208,2580767),(1210,1572998),(1211,138550948823217),(1212,1135013221453168800),(1213,8855306445777454497936),(1214,8412728729038447321282),(1215,9335079445721628819616),(1216,230906032734302),(1217,9335079445720152416409),(1218,9335079445721964413122),(1219,139102919434394),(1220,123155973791839),(1221,111063963394207),(1222,1008893737302753326),(1223,123156980031534),(1224,132506252296390),(1225,123709286916288),(1226,138549069316191),(1227,1062978719843958971),(1228,954875284611940486),(1229,1126021967399051459),(1230,172635338530842),(1231,139105000005852),(1232,3449175),(1233,2810143),(1234,2393557092557860841777692175187990),(1235,3383639),(1236,9224425981983864504474),(1237,1013416029702004872),(1238,3547439),(1239,3416445),(1240,1121529912374952103),(1241,136354475204704),(1242,869292040633401390),(1243,1040456871201611951),(1244,9298028306845622304814),(1245,96768768688287),(1247,136351925067834),(1248,136350046019614),(1249,15033679967),(1250,123157785337914),(1251,1058448728581857446),(1252,96217939001494),(1253,16241918071),(1254,115154907121676045832028192),(1255,1094504467595583658),(1256,16980361435),(1257,2048225),(1258,3416411),(1261,1134993976173994014),(1262,136352327803005),(1263,104576326571191325424279578),(1264,136352327802993),(1265,1121524407836917846),(1266,136354475286653),(1267,1117015863494451230),(1268,136355549806721),(1269,9261107784999770939422),(1270,136354475802753),(1272,16644874359),(1273,95668115595310),(1274,67103057725954976705020038),(1275,126457260597382),(1276,15369224287),(1277,68917073707744515891708064),(1278,1482918),(1281,316950433342860874519413391408),(1282,127558852591791),(1283,13087522911),(1284,127005338452110),(1285,2170465435547780508135207559380998),(1286,15503745190),(1287,136350046027871),(1288,11678040110),(1289,8929278060856559296542),(1290,8634085096041432768608),(1291,1008926169741123611),(1292,137455262802130),(1293,232747236229651964539936358414),(1294,1085495067505434797),(1295,1085481871218122919),(1296,74962293209726508034556072),(1297,114362766712991),(1298,106114617516174),(1299,16241320039),(1300,1035930179480633371),(1301,38689980082625488284205070),(1302,2040037),(1303,132505715417264),(1304,72543814318141199938093198),(1305,1135030266030194781),(1306,137454725709997),(1307,309521584070648513799190675530),(1308,1040453573673074823),(1309,1414189110826229786),(1310,3449203),(1311,11621980254972439969842),(1312,3383667),(1313,10671480918),(1314,3039601),(1315,122059079401553),(1316,1135037413930401964),(1317,9298244509318241452204),(1318,3121529),(1319,2028448957264014187361744988487686),(1320,1126033512673747122),(1321,15033557087),(1322,9298275992726473170974),(1323,3416435),(1324,977373487780929670),(1325,14630830175),(1326,871548477747684347247044329497),(1327,999913476620140679),(1328,96218677100679),(1330,138550948757673),(1331,16912957609),(1332,9150422825756194070571),(1333,1085492868750647490),(1334,999887088878010503),(1335,114852675792886373586575389),(1336,1711498159119638644),(1337,1058467972921213070),(1338,9335178533710799323306),(1339,13651694061332678328370),(1340,11745468558),(1342,96218677321870),(1343,16443654355),(1344,1085489569477476494),(1345,1085497268072218825),(1346,1126021967331745946),(1347,8302034738400118128790),(1348,113647623803040771750133848),(1349,10671480878),(1350,14020102025498623565916),(1351,12886204559),(1352,67103463612887336456732814),(1353,999913479774462087),(1354,1228851),(1355,2048095),(1356,10551947470165694996502),(1357,111225898334040836727767088),(1358,3449191),(1360,38689980082658477659996186),(1361,232760536037179362330903003158),(1362,999913480042897543),(1363,74962293209726508034818248),(1364,9187505493132019597506),(1365,11141300275),(1366,13490512064),(1367,8412728729038447247554),(1368,8634076145474074149062),(1369,8302034751048126193824),(1370,127005539680408),(1371,9150598492535645274264),(1372,16712106089),(1373,12953428128),(1374,1013431976714641568),(1375,626473226634517448221701800130),(1376,119852539273243),(1377,138551351058529),(1378,106389641527148872540094481),(1379,8966135555399117086874),(1380,1058467972921295046),(1381,2596388618048186536226288233037846),(1382,12013781147),(1383,10551929440923711389721),(1384,133605831098555),(1385,9298244509318241714380),(1386,8302034753246612430993),(1387,38689980096170376120959008),(1388,1121528814205984976),(1389,4612217496515839148106),(1390,157783878352922),(1391,26296313481587660893143065),(1393,13356005721448725102666),(1394,1121528813870252208),(1395,132506252296327),(1396,2028466291749516060052333485178886),(1397,8412728726838417309849),(1398,316941969755170267668999782422),(1399,86441664356061815668711446),(1400,16309272763),(1401,684626310412361752),(1403,12765709902292852490266),(1404,67103057725954977309114512),(1405,1126034063570518203),(1406,16309379294),(1407,1589803107410591770),(1408,38689980082640332966412314),(1409,16309379297),(1410,316948316947827720633140379677),(1411,13023824671998182899734),(1412,132506655146153),(1413,106114214789265),(1414,1035925232752582790),(1415,316948316837133727796056809494),(1416,228707009478750),(1417,316950433342788809778146836509),(1418,139104932790485),(1419,13577744960948678787176),(1420,122059348295761),(1421,9224353924389826543774),(1422,209465555992670),(1423,38690238445175095931158620),(1424,122059750981767),(1425,11342651527),(1426,626471413319597523869986627788),(1427,1013431976714764369),(1428,1012661248707141040212998701062),(1429,136904701657257),(1430,8486502187386436911298),(1431,8671005664617535480002),(1433,16779059419),(1436,126455783997608),(1437,316948316837133727797264859167),(1439,13208413754460270772294),(1440,136905574031573),(1442,132504104468625),(1445,16309297371),(1446,581901340111485299967867289794),(1447,8855486620552901755047),(1448,1126034063570387125),(1449,16308985879),(1450,1126036812349587637),(1451,4722897959306681270298),(1452,316950433269073898775002185808),(1453,1126036812349456565),(1454,16712007797),(1456,104575551798932479471476767),(1457,465547820825951788459923587263630166679574),(1458,316950433342874388617702916188),(1459,12953321521),(1460,9187577552375861838018),(1461,1139544312227045589),(1462,810743601982406702),(1463,6604510904017817657370),(1464,1126034063570124883),(1465,1359895),(1467,86441553801698162977775641),(1469,38690238445173446596608092),(1472,579425459811522077639044563138),(1473,623997044324487282064988283088),(1475,38094512531770451473069501516647638381518255775826),(1476,103668857163972541377855502),(1481,13020487823),(1482,417815),(1483,252561531298705554139634548742),(1485,2454463744304090334767318218973198),(1488,2434178864865468816033824912195636),(1489,1013431976714305617),(1490,10551929440373620023313),(1492,76473782561672416254984396),(1493,128106058031264),(1494,42041906585665561145588307915515166914),(1495,32947139632030936394186758),(1496,1855553423610380396),(1497,1359923),(1500,1927611017379864670),(1501,76473782579687914410311897),(1502,940873120095347694268727517276),(1504,132506990485703),(1506,15503532182),(1508,13651266219368145379410),(1509,316950433269001833483577524256),(1510,103368729025237493704482898),(1511,1126033509451735139),(1512,127008761258150),(1513,15975560463055398887450),(1514,2596388618048186500197491214073878),(1516,596756016009306079611418329248),(1517,1878071421747232860),(1518,316948316837115698554073194510),(1519,38690238458686994794659932),(1520,16308986022),(1521,871548477895258300936232370205),(1522,316950432973853928303418933277),(1523,999887088878043151),(1524,16712106073),(1525,846786654426053262743278182419),(1526,1126032413766205645),(1528,9187505488733100589209),(1529,1135041812513849494),(1530,136905372786904),(1531,136905372664009),(1533,136904701575369),(1534,9298280542512233480372),(1535,75566792949966077096001738),(1536,136905372663977),(1538,623995835435588178280642674888),(1539,15772401851),(1540,136905506881749),(1541,136905506881717),(1542,9298244509318174679241),(1543,8412710709691464351938),(1544,1094501165839007912),(1546,1080992019110232241),(1551,72846525446943617089863874),(1552,8486502192334641905858),(1554,15772401883),(1556,16980467934),(1560,14020102025499160502364),(1561,9187564044322335940742),(1562,76473745672681269380055234)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1428847,get4 s1428847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1428847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa12428c8e711d5 0x71c29c48db8262 0xfbe2ce83ee9203 0x3e2485c0cd1475) (w 0x1daa49ac0c9086a 0x19a4546493f824e 0x5c40ed46699476 0xcd44e68a8c928f)) (q (w 0x16e460285b492cb 0x25ce522852492db 0x251a35bc6b70a99 0x7f451049bd935a) (w 0x74c26a49cd82c6 0x23f436285270922 0x74e2fc85f70c3a 0x246a329c65303b5))) (q (q (w 0x1c1a48dca9b0346 0x7444c641d383a6 0x173c2ff498d9386 0x10ac409892f13af) (w 0xfd41bd8c0e93b3 0x30943f749ef87f2 0x27fe0bf82590856 0x26364ec898d0f9a)) (q (w 0x24ba400c8010645 0x5fc3f7498d931a 0x28060c0824e93b3 0x10bc522c0a712b1) (w 0x10ac089898d14c7 0x7b253dc9c300c6 0x262a54fc15502a6 0x2712570c2910526)))) (q (q (q (w 0x3745708a9f13fe 0x219c4e1806314f6 0x26364c6842f085a 0x22424ffc1a31121) (w 0x17c3874a7b95fa 0x1c3e4e1842b0f9a 0x173c2e589ff1025 0x2bd6330825a93ff)) (q (w 0xa66276829909c9 0x294c4e1842b0221 0xc8416689ee9663 0x29144e142cd864a) (w 0x1c3e598870f085e 0x27be0b282310499 0xfb2598c24f030a 0x4c44164b358262))) (q (q (w 0x263438789c3119e 0x5d40b98640966f 0x2cf6236854c82e7 0x1c9a5a1c4110cd1) (w 0x28b44554b4783ea 0xa2401e82b69693 0xade52b8550807b 0x11525afc9ad03ad)) (q (w 0x18940224455864e 0x1dc01940458c22 0x18962f784b080ef 0x2dd600e801f0941) (w 0x21c24c7c98d131d 0x10443dd8b79984a 0x10bc497842b0eee 0x16ca3ddc98f03ea))))) (q (q (q (q (w 0x10ac4e84b7d8afe 0x27143dd887916ff 0x24e23ddc42f125e 0x29140894b85814e) (w 0x10ac3dd80dd1717 0x2624217892f1386 0x2cd439747bb9386 0x10bc38789c30f76)) (q (w 0x10ac53181128f77 0x3743ddc7bb0092 0x270a4c4c92f1386 0x5c412847bb8f76) (w 0x75c0b8824e94c7 0x21e259ac6650c9e 0x17dc2158b4313a2 0x1eec0608b79085e))) (q (q (w 0x2714497842b0eee 0x1eee4c7842f1312 0x26261278b850495 0x22425bcc57f0461) (w 0x24bc21581a3184a 0x1f325c2c7bb131e 0x294c0898b8d814e 0x19344b7825f0182)) (q (w 0x2cdc4c7842b03b2 0x294e5c287bb1386 0x2e3e3dd8b8d1385 0x44c0608b3504bd) (w 0x2cdc4c7842b171e 0x1245c287bb1386 0x5c45d94a5394a6 0x18840eb825b166b)))) (q (q (q (w 0x11c43e64b37935a 0x293652685d888e3 0x1eec42484711311 0x294c4e289c301ba) (w 0xdec1b44471925e 0x21cc217889286f7 0x159444a447188e2 0x1eee15e8a808acb)) (q (w 0x16e4529c38107a1 0xb8e25a82e30b66 0x5c40eb4a8188e2 0x2e3e24e81ef170b) (w 0x169c27784a30a6e 0x193c2b683b70bb2 0x1bfc33188e70cca 0x2a0444b4b918cbe))) (q (q (w 0x11c42fc85f71722 0x170444c889510d2 0x171c2e5884908f2 0x27fc2e789c504b6) (w 0x1d644978a97131e 0x2e4638789c3025a 0x15b42478ab9112d 0x154c2a783990ad6)) (q (w 0x28f45c8888f08da 0x96c332866311fa 0x21a42e789c50bf2 0x172c448898f13fe) (w 0x170444c85c7112a 0xa024ffc92f152e 0x299c0c24b9182c6 0x2e66126824b014e)))))) (q (q (q (q (q (w 0x88c4e18b8d0499 0xf1c5f949ff93fe 0x2a042d985b90146 0x171c23889c3096a) (w 0x2a064978a970b82 0xfb25cec33f13ed 0x115461049ff93fe 0xb842b585b50752)) (q (w 0x257451e84d70a9e 0x199433386630d8a 0x2e64236822304b6 0x26342158a8110de) (w 0x68c4208479022a 0x27144c785cb10e2 0x270c3bb84110b9e 0x171c43a85c110f2))) (q (q (w 0x2a5c4ff842f125e 0x11562fb85f90e1e 0xc9c331c4a30a75 0x239c0f78a5d0b4e) (w 0x1c243828b3712ba 0x15b41df8c310e16 0x17e42fb845510ee 0x171c43a8471022a)) (q (w 0x263c2e588710346 0x173c4e2812d0eaa 0x1c3c1f687770822 0x27fc21788791386) (w 0x11564978a970b82 0x28e2238c19712f5 0x250c1f6470f80be 0xfb609a83ec925f)))) (q (q (q (w 0x26364b480a714b5 0x2634088805f0f91 0x263e21989690856 0x119a4e1ca2f183d) (w 0x1154215846505da 0x27fe18082f0938b 0x25a422a83ed131d 0x17e62fc8b3c931f)) (q (w 0x176252dc2d113ed 0x8f41184a5d89e2 0x2cf61c285b49503 0x19025cfc2cf13ed) (w 0x39a020c03f0082 0x14d2045c0cb0116 0xc0c27640cb897e 0x4843944ba789ce))) (q (q (w 0x1e125dac82d0f2a 0x2ede40e87a9018e 0x139a5dfc411089d 0x1b7c32245018a02) (w 0x204c4af88208dbf 0x1a725e1c74d1012 0xa5e3c8a70006 0x212a5ebc1ff03f6)) (q (w 0x6ca5f7c1ff03f6 0x1eda5f9c1e70386 0x9ba40bc8170006 0x54c0f34bf98b9e) (w 0x300e0b7800302aa 0x2e4e0f48b9303cd 0x29b2602c35b12d5 0xc3c74a6d8886))))) (q (q (q (q (w 0xc4ba4c0f8f46 0x2941284c139062 0xdaa60cc17f182f 0x9a60dc35b0ada) (w 0x11cc2504c1d8582 0x308e1ad836a983f 0xd9a613c12b00a9 0x6a43f74a5194a2)) (q (w 0x142c4e641a983da 0x30ae28284e6939b 0x30b620084030f15 0x4be21e812f0221) (w 0x30be3c483bf0e85 0x1dc261bc34d0a75 0x14da61cc8130806 0x5fc0f24c3b89fa))) (q (q (w 0x1de4208888a987b 0x15b445e4c2d985a 0x1d042b6873c987f 0x1a2634483ee9883) (w 0x2dc2621c1ad09d9 0xa942134b718ad6 0x30b45194c458546 0x311e6228abc9467)) (q (w 0x17342e484790939 0xd2c1a782ae9893 0x6c01081ea8697 0x312e2cb88ee869f) (w 0x93c125834f1271 0x13a42e28476989b 0xb6c5a744e989d6 0x16e2627c5b30b6a)))) (q (q (q (w 0x16441c082a5169e 0x180c2ec4c51989e 0x7140e581e698a7 0x31562528526838b) (w 0xa9414e834d096d 0x3166297818c98af 0x1a3a62dc34d08c5 0x12d43d24c5d935a)) (q (w 0x317e3cd89c10b3e 0x1e64630c1811899 0x1c2c310890b0f22 0x166c35b848e8f23) (w 0x180c27886fa8d6f 0x318e0d184d48df7 0x1e3a632c4010f39 0x60c3c74c678582))) (q (q (w 0x319e63384730942 0x1eb2634c2ef0641 0x31ae1d483b10b72 0xa8c636c2d11561) (w 0x180c2928327098e 0x128c3d487a709e2 0x17243c887928a4b 0x17143d385c70f3a)) (q (w 0x187429281c70ed6 0x180c27885d90e0e 0x171c2fe81630f52 0x14e2292c5c50f4e) (w 0x1e642c0852514d6 0x71c0e6856b0f46 0x2332292c5e30f5e 0x1c1e4f288990c12))))))) (q (q (q (q (q (q (w 0x11323c8cac31059 0x17dc2018b7711da 0x54c125444d8766 0x17ea561c93913cb) (w 0x156a47fc46d11fe 0x334550455b86b6 0x20841db874c9543 0x31c6053874898df)) (q (w 0x132a639c35b0edd 0xedc3654c7585ae 0x7345104c778e92 0xec45a44c7982d6) (w 0xedc3ac4c7b911a 0xecc44b4c7d8762 0x1d5263fcc7d0ece 0x21dc640c869077e))) (q (q (w 0x7fc1424c8398fe 0x131c29981e8990b 0xd0c29d4c8785ae 0x322e120824a9913) (w 0x2a2646c6230bb1 0xecc3cd4c8f82fe 0x22441d987609923 0x325614e81529927)) (q (w 0x325e29c81cd1805 0xba64cc3b11075 0xec43cd42d985b2 0x1dac19a8be29937) (w 0x2f8e08a81370e3e 0x258e1518aeb12c5 0x3276108820b181d 0x292c2d983811385)))) (q (q (q (w 0x99c12549c38b72 0x6bc2a94c9f8a1a 0xc8a650c35b07de 0x292a643ca5b190e) (w 0x16e46414ca38982 0x2b840a94ca58752 0x12141e885b0994f 0x32a61538489055a)) (q (w 0x32ae1fd83f31465 0x312e4758c4b0ddd 0x185a388c56f0e21 0x11e2656c67700a2) (w 0xa543d84479852e 0x18961c28624995f 0x2d3a083c10708a9 0x4dc5854b4f890a))) (q (q (w 0x1c3e221870e9963 0x15ba63ecc7d1901 0x170c2ff456f8526 0x2d8621a8b609903) (w 0x309254dc6031535 0xcfc0654cb3887e 0x30c63008c30996b 0xfba546c6031519)) (q (w 0x28461343ef8866 0x27360b589cc8143 0x24ca356c4350d59 0x10dc5f54933886a) (w 0x124e2ce849297d7 0x18325bbc11716ed 0x1154006460d85aa 0x1c962fe8724984f))))) (q (q (q (q (w 0xf5a389ca190e25 0xa341b143d78866 0x28662df8abe86c7 0x19ea55fc4811741) (w 0x180c334428b8516 0x19ee3058b428cd3 0x11325a1ca2d189d 0x58c651444d822e)) (q (w 0x312e3038c4a9743 0x2d32478c60111e1 0x180c5ac4b4d8876 0x1f5615187d496b3) (w 0x2e6a2a0c5f50a81 0x11fc27d4b9b886e 0x2016219880489f7 0x12ba22ec60b08b9))) (q (q (w 0x181428944af88fa 0x13ce21a84f28a27 0x5ca166c43f0599 0x182c4b2414b8296) (w 0x12ae23e84aa82e7 0x2f8a3fcc4370ff1 0x181c2d249658c16 0x21621680848b4b)) (q (w 0x212a564c43f1591 0x16745f5484b82de 0x124e219849297c7 0x1f525dec6071779) (w 0x16645cd47d5887e 0x2f963028be49737 0x15623ecc4330fb1 0x166c47f4559887e)))) (q (q (q (w 0x156e219855a91ff 0x246a4b2c12d12c9 0x29f4643491b8c06 0x313e2ce88ee97d7) (w 0x321e44c811b0f15 0x3012651c59f1031 0xb3265bc403019a 0x257422742cd85de)) (q (w 0x17fa65dc4111973 0x5dc3fa4cbd8bce 0x32fe13d8c028feb 0x316a660c9fd0501) (w 0x316e5648c45988a 0x262a524c2a31491 0x9324c5ca23173a 0x121c29b4b9d847a))) (q (q (w 0x6c1274cc3890a 0x292652484c8998b 0x331e2b385c70d79 0x2d0a664c9d30f3d) (w 0x2de45a14ccb8302 0x5bc0a94b7982f6 0x333e665824e999b 0x2f4624e8bd10995)) (q (w 0x1c7a543c43d150d 0x95a668c79f027a 0x11a669c6130cb6 0x12944664305860a) (w 0x100c3984cd59172 0x33662b6851299af 0x327a66dc4410e19 0x12d42d94cdd8322)))))) (q (q (q (q (q (w 0x338611e8b9899bf 0x54a574c2b315d1 0x2b844c48ce382fe 0x339e0538a9e99cb) (w 0x8c41244ce98222 0x297e0308a5e99d7 0x932676c9390495 0x33a2677c5b30482)) (q (w 0x2e9c28a4ce983c2 0x1294464451589ce 0x2f5c54f4ba7916a 0x2a7e0fd81ff02de) (w 0x9225ebcbd70cfd 0x1b2a678c17f014e 0x1172679c8ab0006 0x144ac4cf589e2))) (q (q (w 0x21ec1f7886899ef 0x15b443c4cf9912a 0x100441e4cfb90ea 0x33fe131824899fb) (w 0x502680c2050509 0x11a681c3470686 0x17403e430d861a 0x9cc1388c029a0b)) (q (w 0x330c0f381771a0f 0xf9437c4d09840a 0x14e418884e49a17 0x16cc1c084b09a1b) (w 0x343e26084b18b72 0x327a688c0b50151 0x34565258d138326 0x32468bc40707ad)))) (q (q (q (w 0x346e01180a89a33 0x2f8268ec33309f5 0x22ba68fcc110322 0x348645588a70ada) (w 0x1b2c4ad856d178d 0x562691cd210006 0x212a692c4830006 0x188c2a84d278456)) (q (w 0x231c2b688c28c47 0x1e2420388889a53 0x34b652a87aa9a57 0x308661082910635) (w 0x185a697c43b08c2 0x303a061c0c50186 0xa14107820904e2 0x454093871f1a63))) (q (q (w 0x32cc3ce4d338f2a 0x2a343678a9a9a6b 0x8241078d268d9f 0x34e6011824e9a6f) (w 0x8bc5f080210499 0x5e4693824c9a77 0x1b5c54d4d3d8042 0x323e647824c8daf)) (q (w 0x11b426a86bf1761 0x34fe1db83ee9763 0x33125a0c5891681 0xb542dc4cc5803a) (w 0xaf418f42d785ae 0x6be0d785509a83 0x16426a1c3cd0151 0x1e3a6a2c22f0456))))) (q (q (q (q (w 0x25943cf4d4782f2 0x352e0fa871e9a93 0x92a524ca491495 0x351c6074d4d8302) (w 0x9cc6934d4784e2 0x93c0bd8d269a9f 0x18045ef4d51849a 0x351e1398d469aa7)) (q (w 0x2dc61ef8b710bb5 0x254622789511861 0xfba6a3cd470495 0xcec2dc47178e2e) (w 0x354a6abc4c11aab 0xea414d4d598b2a 0x18144778ad70dfe 0x12f419d86849ab7))) (q (q (w 0x356c2cd87a50677 0x1eac3d78d590f5a 0x9cc1388c0f1a66 0x9d43d78411045e) (w 0x274c22a879f0ed6 0x6541c34d339a8e 0xe1e09d828508ca 0x15b425281d30bb1)) (q (w 0xa120e9c4f10c06 0x32342a74d478276 0x1d740018748991b 0x228400186ec9ab7) (w 0x357600181549143 0x3e449980c70ef1 0x318c361854e9abf 0x16fc53a46c388da)))) (q (q (q (w 0x35864d6893694eb 0x27926b1c4a316b9 0x359e4258d658006 0x35a60b785a11692) (w 0x1e0a6b5c27b04fa 0x9740d18d6d818e 0x357c31b896f04b6 0x84428385369adf)) (q (w 0x1f22283cd6b0982 0x35ae35787cd0806 0x1a6b8c0030f99 0x1c6a6b9c6af024e) (w 0x23da6bac127024a 0x35c3b54d778c12 0x3243b84d79819a 0x1e4c04c880e9af7))) (q (q (w 0x179c29b4d7d8e9a 0x47408f87329aff 0x76449289329b03 0x35c64468d709b07) (w 0x361644e80030cfd 0x205a6c3ca811671 0x13c3d34d8984f6 0x14d26c5c1a30e72)) (q (w 0x360a2f3c5e70686 0x9ec6b84d83809e 0x82c10885e71b1b 0x29c30745e79afe) (w 0x5c4170849d049e 0x24dc0eb83e10092 0x1994333864f0d32 0x111412f81a308aa)))))))) (q (q (q (q (q (q (q (w 0x2e141254d8f8346 0x2c043228223135a 0x1e243c386090b2a 0x111422a8d8f0806) (w 0x2cdc3224b858346 0x364630485951b1f 0x2e1406687890f0e 0x2e160d1844508aa)) (q (w 0x22825afcb5f0c89 0x17f42838b8504f6 0x7bc2de85bf08f2 0x1154006820b0422) (w 0x35fc10285e7088a 0x170c10582111b12 0x68c6c84b859afe 0x220c44388111112))) (q (q (w 0x16fc2e08507170a 0x115400681ef0b7a 0x8142e185e7088a 0x35843224b859afe) (w 0x1e742ca8609009e 0x221c40887311112 0x358622284551106 0x7bc6c4c1a3166d)) (q (w 0x4844994d918c8a 0x18f46c887a7009e 0x364622284551242 0x35c0eb8b3504c1) (w 0x364439c871f0346 0x2c44322896f135a 0x111422a821503de 0x360a6c8c6090b2a)))) (q (q (q (w 0x1eac6c9c1a30242 0x1eb26cac8bd0e7a 0x364445f873f1b26 0x364610a81ef1b2a) (w 0x5c40a5849d1031 0x76c06a80d1033e 0x18f44d680f903b2 0x13c0908bb90c8a)) (q (w 0x1e4c30485950466 0x202c4108727102e 0x364440d881f102a 0x11540068b851ac2) (w 0x82c10285e7088a 0x35fc0f78211042a 0x170c2e085bd08f2 0x14ea2f3c5070b7e))) (q (q (w 0x180c2fd4b85868e 0x30ae0d58c2a9ac3 0x35fe3c8858b13d9 0x1ec612587b10499) (w 0x33e26c8c8490482 0x19643754d938d1a 0x15e611b82290af2 0x113c32cc56b17d1)) (q (w 0x12142d846eb8bb6 0x234441b4d958912 0x36662788c629b2f 0x1dd63bf877515d5) (w 0x1fc03d81950431 0xa54150871280ff 0x1a8c1f04195852e 0x1a8e21f8c688433))))) (q (q (q (q (w 0x3e20e2c1810389 0x31a606b8713809e 0x1e6a6cdc1a31b05 0x10243394d9d809e) (w 0x2941274d9f881a 0xaba6d1c1831b43 0xcbc3374ac7958e 0x36960c189588cdf)) (q (w 0x24c42ca847310e9 0x16451c4da790ee 0x1aee35d84909b53 0x11426d5c6c509a9) (w 0xbbc5734dad8802 0x36c61e685b49b5f 0x35826d9c0c70eed 0x19126d5c4f11b56))) (q (q (w 0xd1423445bb8b76 0x29442b44db58876 0x177426883e08ad3 0x26bc4ea8b7089a3) (w 0x2dc619b87d494a3 0x1b3a6dbc2450501 0xd0c57246cf866a 0x97c4b880fc9b73)) (q (w 0x180c19a8dac9b77 0xcd4208861e9b5b 0x36f6301845510d2 0x20400582c9149d) (w 0x176c17d803506ee 0x3e407b844f08a2 0x257437f80e901ce 0x199c32f86310c7a)))) (q (q (q (w 0x10c4063841104ba 0x10045ea40358c0a 0x206302843101ae 0x2e405b801714b1) (w 0x100c3b742fb8486 0x13045f885b886ef 0x30da527c5090c63 0xf141a54a59897e)) (q (w 0x16c26dfc46508ce 0x12f45be45eb8bd6 0x370e201861e9b83 0xaba6e2c27d0f89) (w 0x371e29c8a2f0616 0x2f3e6318bcf0bb1 0x254a6e4c4f10a4d 0x68c36f49538876))) (q (q (w 0x372e0fa8a9a8dbf 0x29aa521ca431285 0x9ec6e24dcd8b12 0x14c02886149b8b) (w 0x373e27e85388c2b 0xd46099835108cd 0x371a403c13d100d 0x24940ec4dd186fe)) (q (w 0x100406b8a50924b 0x375606b899d1ba7 0x13aa6ebcd630bb1 0x96a6ecc1c10396) (w 0x8b459c4ddb8346 0x2d0c1208c509bbb 0x378623685529bbf 0x30526f1c59510e9)))))) (q (q (q (q (q (w 0x30563238b7d05b6 0x162c26382db0b69 0x2aac1304de5831a 0x1240b8810b0182) (w 0x18840d1893703ae 0xf3c2dc410b935a 0x1b0426b4aab8976 0x379e513846d1622)) (q (w 0x14326f4c04f126d 0x1afc6cc4deb82ee 0x3ec0b88b729bdb 0x36fe09c8dbe96e7) (w 0x68c49b866104bd 0x59417d82488cc3 0x270c29b42fb847a 0xdc0df80449387))) (q (q (w 0x1774049809705fa 0x26bc57780e904be 0x1a8448986330c42 0x2ce201bc0c70d56) (w 0x3712022c4b5040a 0x6fe4148285041e 0xbf63c3856d0f15 0x37be2cc859d1191)) (q (w 0x31326f8c35b0aa1 0x1e726f9c00502fe 0x2d4c07d4df58e46 0x10fc391882a96a7) (w 0x326441e883b0b32 0x1840f64c99822a 0x184431680da9bef 0x37e621f887a81b7)))) (q (q (q (w 0x15b41ad86231861 0x37ee52888948c47 0x1baa64ccc991059 0x237c34f8637135e) (w 0x37f621f87308dd7 0xe745834dff809e 0x2a8a1cec96b089e 0xe3e1ce838f072e)) (q (w 0x270a1cbc335118d 0xea4289439d8982 0x16cc2dc8aa38ad6 0x7340e38948960f) (w 0x380621f888a9293 0x1a542da8a3d036d 0xd6c4b583df0752 0x25d20dbc59d0192))) (q (q (w 0x20aa701c24d014a 0x110c0a24e05887e 0x20e40db8e049c0f 0x1e5408a8223045e) (w 0x20f43b984110256 0x32643c88e071c06 0x22542ce86448257 0x4ac4164c99845e)) (q (w 0x380e04287aa8257 0xba1cec2110739 0x294446442df85be 0x1e2406486ad06b6) (w 0x275434f844f0762 0x381e2fe863711be 0x382613984c11a4d 0x2c8c3e44e0b8b72))))) (q (q (q (q (w 0x383651682731a4e 0x383e3c281b71185 0x384638e81b70e79 0x36b41d48e0b1c1d) (w 0x88c3028a2d089e 0x181414d4dad845e 0xa6e6d686a1135e 0x93c2d981931a9d)) (q (w 0x384414d80b50162 0x88c117822b1c1a 0x18145168137022a 0x54c138816e8537) (w 0x2942dc81931b5b 0x9341258273016a 0x38245ae85509c17 0x182c34a88c7147a))) (q (q (w 0xd6c06481b707be 0x232c3c5888b0b3a 0x382c111822f0536 0x10fc51681151466) (w 0x12c594429b8256 0x244c07c80f70016 0x3241ad86ad0d36 0x1e2446488890cee)) (q (w 0xeac42f88a90fc6 0x113c19583310762 0x2a7c601400b88a2 0x13c0068273144a) (w 0x23d4005404b8092 0x3012005c22f1bde 0x1cf41d8832b8192 0xcc639f871d0e62)))) (q (q (q (w 0xcc247ac35b0d59 0x8bc3838a330016 0xcac445400b887e 0x10fc465878b1466) (w 0x8bc00588cd0762 0x381c07b400b8e0e 0xec43c488890192 0x17f40ca81528657)) (q (w 0x12c1984b298496 0x9c42ed8b291a42 0x1a8448989af01f6 0x244195844f0d56) (w 0x1c1c519832b849a 0x3245654b298016 0x233444583b11597 0x10fc5198b290f16))) (q (q (w 0x2c1268091014a 0x4dc08a829b0e0e 0xcd430f429b8256 0x17f414d8d329653) (w 0x231214dc12b025a 0x114422783350762 0x24d44898c9896bb 0x8ac446804b1bf2)) (q (w 0x9cc1ce8d26980b 0x223460286031126 0x18da602c8991092 0x167449a835b056e) (w 0x301444b856d1bf2 0x8ac111888d0096 0x1e7c11788951132 0x93405287cc8097))))))) (q (q (q (q (q (q (w 0xa6c3bd87330096 0x4540958137025a 0xec421f88888097 0xe146a2412b889e) (w 0xade30188928537 0x16cc1bf82db07a1 0x337c4404c058b6a 0x100446e4e07910a)) (q (w 0x1304109853a91bb 0x6ac2804213868e 0x16e41c08d448a03 0x93a704c4b519be) (w 0x5bc6ae4e0b8152 0x383606186769abb 0x2fc428182eb09d1 0x24f425e829708f6))) (q (q (w 0x10fc2fe857f16fa 0x2ea707ca2d078e 0xe441ef402b8056 0xa4c4794e118d32) (w 0x268c1f748f3932e 0x154452b8b10932f 0x1e743d589a386b6 0x14e2709c5b50ad6)) (q (w 0x6da70ac20d0a16 0x88c3b988390806 0x22520dbce05045e 0x15ac0db887b1346) (w 0x88c21f83a90b6a 0x35ac34441b7845e 0x2c8c01580910d3a 0x162411f822f087e)))) (q (q (q (w 0x9e4693402b8b6a 0x2b5a015ca2d0056 0x28b421f8d3d1ad6 0xac05a8279049e) (w 0x1f32015c04b022a 0x24413c824f1a7a 0x285c64c891301ee 0x4540db8e050056)) (q (w 0x514516804b087e 0x3241c7402b8886 0x22543c388870806 0x10fc08a802b0b3a) (w 0xea456b402b845e 0x1eac201859d1c26 0xac3cf879d0ed6 0x10fc08a8223045e))) (q (q (w 0x6ac0b7402b8886 0x3840a9826f0362 0x2d41c685b90326 0xac126824b0f66) (w 0x12c221843f0bfa 0x84c70a8d268057 0x20c441b80e1868e 0x110c0a2882d0c16)) (q (w 0x253c41c41458096 0x6ae2fe835506b6 0xf7c34d89130071 0x1dcc20180c90356) (w 0x20ac0a2882d0f2a 0x10fc08a804b0056 0x14c656402b8886 0x24d41b0836d05ea))))) (q (q (q (q (w 0xb2448983df07c2 0x187c3228ad713aa 0xe606484031622 0xe2015c02b1051) (w 0x1e0c44f88530fae 0xe441c4145917a 0x1ee4412882b0ee6 0x37bc0068115105e)) (q (w 0x10fc01589ed045e 0x1dac1d88b048357 0x37bc0d587ad0f3a 0x110c21f8115045e) (w 0x92a0d5c02b13da 0x384418441b18326 0x6de1c78ad71242 0xe8a1b0c4031595))) (q (q (w 0x2b5c184868d07b2 0x24a41b0438f9242 0x1e5441d87730762 0x110c08a81ab1c0a) (w 0xae416802b13da 0x20a20d5c5950071 0x10944cf402b8056 0xf662fe82ab055a)) (q (w 0x10963a084010e61 0x22124d1cc650f5d 0x2c6a565c7850192 0x19da58dc5fd1aba) (w 0x93a207c40f0816 0x35c0db49bd937a 0x1ebc1d88df498cb 0x3266221843f0f5a)))) (q (q (q (w 0x28ac32280911379 0x88c4948aee937b 0x16743c34cad8dd6 0x37d60cb82169ad7) (w 0x384634889af0a8d 0x16ea709c17b0a19 0x11f42d34e158346 0x30cc2dc447d8902)) (q (w 0x93412587b3016a 0x385e2018c648903 0x45421f882b0ee6 0xac404882d1052) (w 0x386e22187949c33 0x1f3c6344e199c32 0x20ac06b81150e52 0x8b423b47cf887e))) (q (q (w 0x2b641068c1302fa 0x38762fe84fd1b9e 0x15fc2b08cdf08f5 0xddc1aa835b1072) (w 0x68c13086670d32 0xd1c3b98e1d106a 0x20ac06b87cf0426 0x20a400685fd087e)) (q (w 0x88c3c8802b1012 0x20b430588370902 0xae70d8e1913da 0x8bc69d81590ad1) (w 0x5ec5f044818bfa 0xa5c148849a8f9f 0x386e17a83e09c33 0x221c3c380c9036d)))))) (q (q (q (q (q (w 0x1640c18c1c9c3b 0x2ce260ec029014a 0x6ac43a4e1f9a4e 0x1f0c43388770eee) (w 0x8fa710c83f10d6 0x2de05e80b70706 0xe0e01480a50f66 0xa1c0a4866b0355)) (q (w 0x1abc36587c90d3a 0x212c58d41ab8902 0x253e2fe894e8cd7 0x14e258dc4110f0d) (w 0x5c05b4e2383de 0x5e05287b3049e 0x2fc405bcbf7055d 0x389e01780be9c4b))) (q (q (w 0x37d629c8df50a69 0x2aac262884b1671 0x16e42da8c35145a 0x2aae5168bf1071a) (w 0x191c61ac1930a19 0x10046324e298b72 0x38b644488cd1c57 0xc22534ca69117d)) (q (w 0x14c30a80d3013a 0x38be257852a81a7 0x3f2718c5fd0ad1 0x248431e8b57172a) (w 0x96c59a81dc9c67 0x38d66a285b4966b 0x38de21f84430f39 0x366308862d01b1)))) (q (q (q (w 0x18466f78de310ed 0x2e2316c17116bd 0x2fc471285b50712 0x1e241d887768173) (w 0x378e00186ae8713 0x289c437859d1169 0x35ae6b587769bdf 0x16743d28dc10f55)) (q (w 0x1e6c4e08c0f0b3e 0x38e627f8ad89c4b 0x220a71dc0030d51 0x5f271ec8c10802) (w 0x5f62fe84e70386 0x24f271fc6bd0ac1 0x16d42d983c7092e 0x17f46154e418bfa))) (q (q (w 0x140e28188f29c87 0x15ac58f48f3855e 0xec14585b505ee 0xf7c1d483af0756) (w 0x1a341ad83ef15b6 0xee20089210d32 0x304a17bc2791825 0x373c1c68c010382)) (q (w 0x13945f6830f17e2 0x209c41885fd14ea 0x160c2d943ab89fa 0x2ce42608b42875f) (w 0xfba56dc24b0b66 0x2b6c41d83b11252 0xb2c2a9856b0446 0x28f44d0846d06b6))))) (q (q (q (q (w 0x2fb6419859f1302 0x8bc40481a31675 0x20e42b48b3b8446 0x20ac3ca859f17da) (w 0x11ec21f84431052 0x20cc41685fd106a 0xacc5f145698fda 0xff41ff828b0d02)) (q (w 0xa2e1ad83df07c6 0xa2c159c0c90ee5 0x1ee4417805100a6 0x27544c089a1099a) (w 0xa62145c59f1622 0x96406b83e305c2 0x140a340c35b0bfa 0x390c55582a30552))) (q (q (w 0x20f435687728a07 0xd6c41388310a06 0x2c444ea86811012 0x1e5441c84770b3e) (w 0x20a421f882b0886 0x62c66945039066 0x12342b881b90b5a 0x154c2a881db03ba)) (q (w 0x934127822302e2 0xec424983ef0122 0x28f414585031076 0x2604377864f1342) (w 0x20e41ad88ef0bf6 0x1fb43dc882f0156 0x110c3ca843f1056 0x6e641988290b3e)))) (q (q (q (w 0xa2e2bf8b6f15b5 0x35c1458dd51079 0x167c588896f0bfa 0x20a424088091066) (w 0x2ba41d2428b9056 0x15ea246c59f0746 0xff437486770952 0x1c8c56b80d30c2e)) (q (w 0x14424680f1013a 0x23bc37783b100a6 0x34e2cf89811342 0x2b5c22580ef1c35) (w 0x1a7c4ea80d307fe 0xec42cf88ef1622 0x3be240880881a7 0x20bc14580d31075))) (q (q (w 0x20ac3f688250f72 0x34e29f88331052 0x167c3ca80d71c65 0x20cc414882b01de) (w 0x110c3ca81b901a6 0x34e4168569087e 0x37d2077c11b0ee5 0x58c1098a4f14d6)) (q (w 0x3c656d8b390b12 0x1ca20dcc1a309b9 0x1e54418804f01c2 0x112407d40e18886) (w 0x154c37289131942 0x76a145c5f506b6 0x5c428483391c46 0xa2c048824f0172))))))))) (q (q (q (q (q (q (q (q (w 0x18840dc880901c2 0xd6c2a986e5135a 0x17d43f6883308da 0x10fc415802b1052) (w 0x3c411184430f2a 0x27b4416860b106e 0x20c441380d30f22 0x191c2bf8e3e8057)) (q (w 0x11ec01588390173 0x27b421f85fd106a 0x9fa015c0d30f22 0x15bc5a08dc71bb2) (w 0x191c117822d11ae 0x13f423b8cb5094e 0x20dc078802b0756 0x34c3c889ed0c16))) (q (q (w 0x209c41688310bfa 0x34e20187728057 0xae0158da312e9 0x38e2070c50915b1) (w 0x16e41e38bf114d6 0x73429b40f1896a 0xfbc07683de8517 0xb941f140ed86b6)) (q (w 0x7046ae43ab81aa 0x9f413d8d248383 0x100c4b3893487fb 0x46c090871c87ff) (w 0x9f413d8cf28893 0x12a66a587a8891b 0x22fc3c4890b1111 0x31c51d44dd9042)))) (q (q (q (w 0x20843c487ad0a07 0x182c30288c68ad3 0x1a0664387ae8af7 0x1ba640e81a31175) (w 0x66a4b3c16f1acd 0x5ec5e284b90166 0x293e4f889668167 0x2aae0b281690435)) (q (w 0x1c7a56dc1371689 0x2cd249fc449127e 0x193c31b896f0346 0x2d1c40e4ae98c76) (w 0x2d161388d70966b 0x37525a3c11b15dd 0x17f43228b110c42 0x2106420839c97c7))) (q (q (w 0x1c725f6c1190ef5 0x2edc0fa8727018e 0x334e2ce861e990f 0x19a26a5cdb3101d) (w 0x38dc3d387931af2 0x357622187af0886 0x1e046d9c46d18c5 0x9c4139866a9b8f)) (q (w 0xa140e3866a9bab 0xffa335ca2d04e2 0x21cc6ecc335009e 0x1cbc3bb879b10ce) (w 0x15ec08a81370096 0x38dc201876a9beb 0x12c1404e1b8886 0xec456b4e23850a))))) (q (q (q (q (w 0x27043d68e1b1c73 0x110c56d893f0a0e 0x9f413d89669c7f 0x1eac19a8cd29c87) (w 0x6da669c7a90e3e 0x37620dbcc651af6 0x219c439872f0c16 0x1fce3f987770f36)) (q (w 0xac6ecc3d91c85 0x31a438e4e45887e 0x6dc31e8c390806 0x31c7194e479242) (w 0x391c40887791bfe 0x110c21f893f1c7e 0x38fe283893104ea 0x30ec12e81931765))) (q (q (w 0x2ba431b88bf12de 0x2084064804f18d2 0x279c3c488890e7e 0x38ca724c93f0c12) (w 0x1cbc4078d4b009e 0x24c47248e3f0f36 0x3413a82850166 0x110c21f82110a0e)) (q (w 0x2ce0158e451962 0x1c7c70d8e251651 0x3896221893f0f52 0x100c3c08dc10f0d) (w 0x391c0db859d0b3e 0x23b64768d5e9b83 0x1cc46ff8e33958a 0xea46e08811110a)))) (q (q (q (w 0x9d449f81651c52 0x100c3c44dc19962 0x38fe72381b70b32 0x1cc46ff83b11c65) (w 0x38fc40888851112 0x6ac221893f087e 0x59421f8e251b82 0x32c449f8b2302c6)) (q (w 0x2cc0158e450886 0x88c12d881c8357 0x383c4a78275033a 0xd541ad88c30c8e) (w 0x18dc4b789d507be 0x1e14565804f126a 0x247c3d488850e76 0x10fc0d5860b13d2))) (q (q (w 0xac7228cb1127e 0x1fcc00680b30886 0x3914658893f0166 0x2ce0158443087e) (w 0x233c0ed817119d9 0x6c461d41ab9126 0x2ba412e88910446 0x25bc10882751026)) (q (w 0x18ec32781ab0c6e 0x1ccc0278119126a 0x1dec6ec8b231962 0x1fdc3cf887b142e) (w 0x110c21f80b31092 0x2dbc59c40b38056 0x35e458384b518be 0x270464c41ab8ed6)))))) (q (q (q (q (q (w 0x6ac0d8c4430f36 0x1c7c49f8dd50f26 0x38dc3d1843f15b6 0x110c01580b30f5e) (w 0x356401d87ac8357 0x319c04887ab0b3a 0x27f42668185173a 0x82469989671aba)) (q (w 0x45449f8285002e 0x268c3d187a10bfa 0x1ebc71b879b087e 0x6ac3d4802b0166) (w 0xea470147f38886 0x6142da848b18ce 0x82414089fd048a 0x1e3409b8383050a))) (q (q (w 0x1e921c1c4cd0f2e 0xcd46338dc30b3e 0x35741c1871f19a6 0x38dc3cd843f1346) (w 0xe0e22187a90ed6 0xe0c3fbc04b0cd5 0x1e6c0d587f30362 0x2cc0158443087e)) (q (w 0x203c3758c688357 0x24fc0db88790e5e 0x357a1c1c44315b6 0x20444458dff0dd6) (w 0x2b6c49f843f0706 0x110c5168dd50886 0x374c31b4383887e 0x388401a8c690446)))) (q (q (q (w 0x20fc435872f101e 0x6dc3bb88790f86 0x33ec2ed47f38bfa 0x37fc476812a929f) (w 0x24fc3f9881110ce 0x22bc00b832a8257 0x28cc6ea804b0016 0x253a025cadb127e)) (q (w 0x3e431b89af0902 0x21dc43c87770192 0x1cbc195c867009e 0x24fc1c1812b0096) (w 0x110c51981ab15b6 0x12e21f80b30056 0x1e1c6b58e150075 0x2e740c28e410122))) (q (q (w 0x35c4b389fd048a 0x1df43bc87770412 0x24fc14280170ee2 0x6ac08a86810236) (w 0x10fc0158a2d0886 0x2445a340178166 0xe0e65680348077 0x222c43e87c71086)) (q (w 0x203a240c8110ef2 0x1f0c41f886b0706 0x12040db877710f2 0x2cc51981ab002e) (w 0x37d43354017887e 0x10fc0598443002e 0xbf200bc04b0056 0x1e242cc88dd17c6))))) (q (q (q (q (w 0x46c3b887790eee 0x2445ce43838d02 0x22242cc8e388cd7 0x369c718477d836e) (w 0x21c4710822317c6 0x203c6a5867b006a 0x20fc435886710e6 0x1df43bb88790f86)) (q (w 0x110c51981ab0706 0x5c025843f0166 0x27c408d87228707 0x1f1443f877f18f6) (w 0x25ec10487e912ce 0xe0c6fa828504e2 0x10fc0d5804b002e 0x5e22180b30056))) (q (q (w 0x1dac7118197160d 0x1e6c3d7871f0362 0x32c449f816302ca 0x2f84140404b8886) (w 0x6442dc85b30162 0x6ae0b18165032e 0x388c14088411be9 0x58c0b281ab050a)) (q (w 0x2c095438382ce 0x59471181910496 0x32c449f8a3302c6 0x10fc22183830096) (w 0x1cbc195812a8017 0x24fc02583830016 0x10fc00b8cb11466 0x2e22180b30056)))) (q (q (q (w 0x2304078899d1671 0x208c31b8ae912de 0x1e2c6ea80c9126a 0x1d04090804f0706) (w 0x21943d7888b15b6 0x1814383857b1692 0x110c21f800b0c12 0x15e2005c0b30056)) (q (w 0x151c2ed808306e2 0x26bc07387dd0d5a 0x18dc317896f13aa 0x5e0278119126a) (w 0x8246b8823d0f61 0x5c3998137050a 0x1dec50b8a331092 0x1e7c21f887b1132))) (q (q (w 0x110c059800d0016 0x204a025c5a10056 0x10fc434804b0fee 0x110c059800d0016) (w 0x88c6fd404b8056 0x27544d787dd0a8e 0x20e58885fd12de 0x26cc0418dd51025)) (q (w 0x285c519888d0096 0x10fc43d88990ef6 0x2cc006800b0f3e 0x26f2025c02b0886) (w 0x6ac02781191366 0x32c4711873303de 0x21a4025816502c6 0x34005879f0ef6))))))) (q (q (q (q (q (q (w 0x12e01584430166 0x204c5748a351121 0xb844468dd51ae2 0x22545ad8a3307c2) (w 0x2754356835506b6 0x285c08c80f90c6e 0x1dec56d8733009e 0x17f443d879f1132)) (q (w 0x20c0b1839c8107 0x12c38386031126 0x223442488691132 0x110c059800d0016) (w 0x1d3a005c02b087e 0x2c3c3a6402b823e 0x2641c7404b8eae 0xd843b940838766))) (q (q (w 0x2ce41480990766 0x20ac3ca874f0056 0x10fc22281d10016 0x4ae0278a2a81e3) (w 0xc3e441ab8e5e 0xdc619a88f68657 0x5ec25e8b7d0a19 0x352c2cf8a288707)) (q (w 0x11c03e832715da 0x24405482a90036 0xa1412783d10282 0x30545a182db0332) (w 0xe0c6f7857f16fa 0x9f413d8e290752 0x141c2228e4304ea 0x22241b08788871f)))) (q (q (q (w 0x1ddc1b088668efb 0x1df63be85990fe7 0x1fde4988bc51c85 0x21062cc80990ecd) (w 0x320c3be80910fed 0xf640e8800b071e 0x31c184438f888a 0x20c3bc88110efb)) (q (w 0x100c0db404b8096 0x12c04c87430eae 0x1ddc58288668fef 0x111464187f710fb) (w 0x2c02547f784ea 0x12e21f844503a2 0x2643a18e170ead 0x744005804b1afa))) (q (q (w 0xea443e843f088a 0x9d413d8e431c52 0x10fc1c787f707b2 0x12e22281d10016) (w 0x9ec72183830f49 0x17f44e0859f1a66 0x386c1d98ad70f36 0x2c025879b0e8a)) (q (w 0x111421f83d903a2 0x47c08d87428097 0x1d14092876a871f 0x2c02587f7871e) (w 0x38ea025c44503a2 0x12c078487d914a 0x3c643f832a8097 0x244c195cb7303b5))))) (q (q (q (q (w 0x18ac03748ed935a 0x2b0412e406f9226 0x4a438e49bd901e 0x378a4f8cd750e86) (w 0x12a574cd5b024a 0x38b44df404b8886 0xefc4664aed8b32 0x31a401b4b058ed2)) (q (w 0x21e43e1883f0eee 0x2c0d8880f0eaa 0xf542228a3303a2 0x28cc22786ab1226) (w 0x320a583c3d5088a 0x10fc4334b5b888a 0x1de404c8b4696df 0x38dc21f87571022))) (q (q (w 0x2c5b786ab1226 0x1e225b9c44503a2 0x13c07d4bc58822 0x8b42398b3897c7) (w 0x10443c24c7b96aa 0x28cc2404c99918e 0x6dc1d987448903 0x1da41d98878995b)) (q (w 0x2f165e288cc9963 0x1c6a5f1c09917c5 0x357607c8acf009e 0x1c4e39787130f35) (w 0x10fc71b84450901 0x2c11e86a68903 0x39a6bac44503a2 0x1ddc6a58a99015a)))) (q (q (q (w 0x2c6568755101e 0x1d12056c44503a2 0x1c2c31980ad1922 0x16d4375856b0bb6) (w 0x2c22783a91962 0x14e2056c44503a2 0xdc3bb4cad9a06 0x21e43e1883f101e)) (q (w 0x74400581b70eaa 0xdbc2bc4da7888a 0x151c3b787dd0116 0x1d143c9876b0bb6) (w 0x1a444d78da70f5e 0x1a7c35086330c42 0x50403380ad0d56 0x71c5198481050a))) (q (q (w 0x2c2d08a2d12ce 0x35d421f844503a2 0x28cc5b9844e815b 0x6dc583436f888a) (w 0x6c4641836f1466 0x744005843f015a 0x254445340ad888a 0x2d2457d8411077e)) (q (w 0x356c69284890efe 0x9c413989670fd2 0x74400585fd015a 0x74400587f7088a) (w 0x2f846aa40ad888a 0x6c60b28191032e 0x3c5a18be11bdd 0x3e49085db0ad6)))))) (q (q (q (q (q (w 0xa5c14a8ad11aa9 0x58c0b2839d0982 0x26bc007436f82ce 0xecc22786a112ba) (w 0x2c445875710ce 0xe762228a3303a2 0x15ac5f08def11b9 0x32c42da86850326)) (q (w 0x120622283a9194a 0x1da443c8b770f15 0x244c4d7800f15a3 0x113c35586a112ba) (w 0x10fc519839d0902 0x34cc0e8800b06de 0x2b40b181650502 0x24c2007c4450bfa))) (q (q (w 0x9321b7c6110f9e 0xe761178d3b0152 0x28cc641836f15ad 0x2c140800f087e) (w 0x58c0b2844503a2 0x4a43a2400f815a 0x47c38d40ad8242 0x3a056c0ad0e3e)) (q (w 0x11140e8800b0fee 0x23140b988be801f 0x167c44044818e7e 0x166443347cf90ce) (w 0x242c4384afb9112 0x26fc26e85990eee 0x4943bf44dd95f6 0x3a574cae91ab6)))) (q (q (q (w 0x27f4286400f8886 0x2dce546881a960f 0x253e43c894f10ed 0x1d3c21f80b31055) (w 0x12c00787950056 0x110c22281d10016 0x12e55a8b38801f 0x35542dc858d07a1)) (q (w 0x37bc25b8cdf096a 0x17fc2e385cb0c22 0x2ad65a4884a8167 0x2d8a6bac70d1ad5) (w 0x2d8e4c083091342 0x260451589a1124d 0xa661778298924f 0x14d26d3c099124d))) (q (q (w 0x29c62d384a314e2 0x1daa6e0cc250f4d 0x10446ba83271b4e 0x1c341a3873c9aeb) (w 0x318c40a40b38166 0x190c147847f113e 0xb1415c86790cda 0x8b455a816b055e)) (q (w 0xd941d0804b0512 0xfcc17782e906aa 0x7442e3899b07ea 0xa262cf85990b3a) (w 0x1acc45e828f1b31 0x1f7c46180cf1966 0xa24067c81f10b6 0x30402780530166))))) (q (q (q (q (w 0x2ac04c8acf01f6 0x1eaa144c59f0b3a 0x1674144828f8e1a 0x244c4d386bf1242) (w 0x114c355869f12ba 0x10241fd84451aea 0xa2605587f7081a 0x167c059870d019d)) (q (w 0x13c0298ad70b3a 0x111404c8acf01f6 0x1afc35589130156 0x2ce144844f0d3e) (w 0x2cc56b859d051d 0x146c2d340b38512 0x33e4c088e7163e 0x2ce05587f70165))) (q (q (w 0xa262ce870d1195 0xa3e47b8327124d 0xae647b83271b4d 0xa2414742c5823e) (w 0x2cc3d7811f0132 0x16041e885b88167 0x221c70384b50e4a 0x6da1d0c5170f9e)) (q (w 0x11142ff83a10802 0xe86576859f0b3a 0x11fe4428c651039 0x145e6328b470ef1) (w 0x145c40f8afd16e5 0x1a8448989af08fe 0xe84616844f0d56 0x2cc2ce80990156)))) (q (q (q (w 0x25bc51d43a1823e 0x2bf431b8e3d0a2f 0x232c6328a9901ae 0x16741d088231116) (w 0xe8604c811f0166 0x299a321c1f519e9 0xecc2e983a10ba6 0x190c442466d801e)) (q (w 0x174c20084251c7a 0x19e600789d08c87 0x1f8444383611ad5 0x2641d9811f001e) (w 0x3c1d086790b3a 0x25bc0dc43a18766 0x92c46086370446 0x222c0bd8afd1532))) (q (q (w 0x208c14488cb1172 0x167404c811f001e 0x13141e842898b3e 0x19e65be86470f82) (w 0x1f840b28e131bdd 0x3c33683a10512 0xe86117804a8513 0x173c44384011c39)) (q (w 0x7441d088cb0bfe 0x167408f80ab001e 0x2bc430843a18512 0x3c64083a08cdb) (w 0x320419d43a18512 0x5941b7839d1bde 0x2ac00782890742 0xf441fe87c08513)))))))) (q (q (q (q (q (q (q (w 0x16f45be864705b6 0x3554120804a86df 0xb121d0ccdf096a 0xa2600783b30512) (w 0x17fa0c4c3750311 0x3c38642c5801e 0x594709847686eb 0x19e62de867887fb)) (q (w 0x1dda359c00f0fc1 0x20fc435880f006a 0x246a35fc8790f86 0x1f7e027833503ea) (w 0x159a42dc2e10e29 0xa2a48dc5b3092e 0xef41b1428b8416 0xf7c22780890772))) (q (q (w 0x25bc4ea869f0372 0x20431b88df05ea 0x100408f8a990e2a 0x88c35f41b981ae) (w 0x21c40dc8091049a 0x21e4435880f15fa 0x14fc08f800f10ce 0x109432183968373)) (q (w 0x222a17ac453089e 0x6e21b1c82301ae 0x2e820dcc3750512 0x35c39344258422) (w 0x3ec07b804f0e62 0x93c0bc89588c87 0x2ac1ce81b895db 0x329424c831a8373)))) (q (q (q (w 0x1c5434f82e1089e 0x2a64200832711be 0x21e440788670102 0x3c2ff85cb088a) (w 0x92c144811f0156 0x19ea040c1d11672 0xe8443987771a96 0x74443c880f10e2)) (q (w 0x1044063866896e7 0x1aa437686af0cd3 0x2dca5d0c7b712b6 0x2ac0e88b390102) (w 0x2a0404881b90512 0x16545e340818372 0x16542cb88b496e7 0x15a62b488be985b))) (q (q (w 0x6aa58dcb1b1195 0x352c18441ab8c22 0xa2408f8cf58c22 0x2060dc80810122) (w 0x8c26bac59b1191 0x35526ccc24d173a 0x6e45404cef99de 0x2d7a040c081049a)) (q (w 0xd43c44a818346 0x217c3f188a9119a 0x1c8c4334da79042 0x111443c8c830c22) (w 0x21bc67d8c4a9b87 0x374e43b8c8310e6 0x375617e88eb0f01 0x376641181a31181))))) (q (q (q (q (w 0x2026fac1651c25 0x2dcc56b408194ce 0x11141398a3304e2 0x99c1264b738b9e) (w 0x21da6ffc5ff1bf7 0xb8c144811f16e6 0x17fc0dc8c0708f2 0x11140558081001e)) (q (w 0x28b41398e1e96e7 0x3c461687229c07 0x9cc1158cf30fd2 0x22da703ce031672) (w 0x381a45bcc2d1aea 0x7445b985ff0b9e 0x2040dc811f001e 0x30b61398d5096e7))) (q (q (w 0x173c3f94d75945a 0x3c6ba80910bfe 0x17fc2e78dc28fe7 0x2ac00787f31b87) (w 0x2040dc8289023e 0xa9416d8bfc8fe7 0x2ce41158d55098e 0x348c475889c97fb)) (q (w 0x8ac43e8cf31a4e 0x1cec62088ea9c0f 0x353a707c73f11f6 0x2ff459c8e0702d6) (w 0x2ff445b88ef0dde 0x6e45b987f303a2 0x327c2ff47f38102 0x381e0b2817b16e7)))) (q (q (q (w 0x5042ff8d131709 0x3c2228211050a 0x16544624b8582ca 0xcec6e14e139186) (w 0x22ca6e1c165001e 0xafa70bc8c30b36 0x22f43c38e1b8822 0x386c3c04e1f9196)) (q (w 0x387c2cd88b91162 0xc141fa4e179c2e 0xc9c1fd8a3300fa 0x28ac47b8ad70092) (w 0x2440a08c071c2e 0x93c1258c9f04ca 0x355462882850332 0x59400784450362))) (q (q (w 0x2e146e1816702c6 0x11c00a807c860b 0x266c1fa82e902ba 0x383c1078a330b9e) (w 0x28ac0608049009e 0x58c22280910612 0x2b5c1fd88f7064e 0x22dc00788ef0dde)) (q (w 0xa246e1830515da 0x6e404087f3170a 0x320a182c0ab023e 0x1114603847905c6) (w 0x6e418280810156 0x380c64147f3801e 0x2ac22281d10fe6 0x185a3f9c3050102)))))) (q (q (q (q (q (w 0x3ec06880d500a6 0xca4489867701ee 0x10042eb8b590e16 0x21c4433887309e2) (w 0x21e43e1883f10d6 0x2446a7824c81a3 0x128c2b585cf01a2 0x16e42da8c070bfe)) (q (w 0x320c06ac00f145a 0x20408f80ab088a 0xc141de83b90752 0x32b23f9c7f30512) (w 0x1bfc5e285dd09de 0x2c1445b828511de 0x3c7038d0f0422 0xc141df81b90156))) (q (q (w 0x1a146414aed8fe6 0x3425c2c3a9088a 0xdf404883f3180e 0x92c3128c9f04ca) (w 0x128c2b58591049e 0x3c2dc85b518a2 0x320c0b381650752 0xef43f98aed170a)) (q (w 0x6e404083050772 0xa2408f80ab088a 0x5bc00181528103 0x6e647786da81a3) (w 0x1acc283809119e9 0xc146d2824e860b 0xdf613d8230860b 0x2ce41258211143d)))) (q (q (q (w 0x23dc193837d03a2 0x1acc2838305116e 0x9d408f82890102 0x11142838c830102) (w 0xdba182c0810156 0x2021b7cb7d097a 0x16f405c43b98d66 0xef62bf8b428173)) (q (w 0x2422312c4a50371 0x37d46e246db8526 0x1fce1dc80810512 0x64c50fc2311671) (w 0x16e42da858b0a1a 0x5d4205803c95db 0x146c248848f0eee 0x1b0454e832918c6))) (q (q (w 0x23dc56b846d065e 0x203c4388b111302 0x21d46f7886f10e6 0x32e4333403d90d6) (w 0x3c614803c82eb 0x30e4408403d823e 0xea45768c828817 0x7440558445007a)) (q (w 0x20414483b90fe6 0x3c640403d860a 0xf6040803d0513 0x1dac040ccbb0ccd) (w 0xc1659c82231bb6 0x3c57e87a703a2 0x84439283a08773 0xa2c4e1838107a2))))) (q (q (q (q (w 0x17fc25a8cdf0b72 0x2bf421283b88743 0x361a1dcc7af001e 0x7441d083b91a1e) (w 0x1e8c055800f088a 0xee601e87930f32 0x1aac310890b0ed5 0x1e9c3ce89a3089e)) (q (w 0x1e9a212cc670b8e 0x26bc54685471a6a 0x1a7c35086210d22 0x1dac208844f0d56) (w 0x3c2ff84250f56 0xee43d487af0f26 0x299c18243b9807a 0xf43c987af03a2))) (q (q (w 0x166c39143058772 0x2bf465987ab0f3a 0xee43d283050f4e 0x324401e87af001e) (w 0xc1601e80ab0fee 0x58c10884b91495 0x1e744e087228773 0x1eb41df87af0e1a)) (q (w 0x1096007803d060a 0x1ebc65989a31795 0x2cc3cd44b9877e 0x381c52a84b90ba2) (w 0x1eb41df84250f56 0x3c2ff803d060a 0x1eac52a8a708167 0x1e7437786ff0e1a)))) (q (q (q (w 0x35dc39188ef064e 0x3c05987a50b2e 0xc143d683bf0f5e 0x2ce05587f7007a) (w 0x27046bb866f1b55 0x68c15f840d0812 0x1e5c29f8c670f4e 0x1ea43d687af0f42)) (q (w 0x13ec2ec42bf8916 0x94c19784090dfe 0x35dc56b88ef04aa 0x1e5c52a859511e2) (w 0x1eb41df87af0f1a 0x367c0f9815a8813 0xcbc366825518aa 0x23bc0dc85770baa))) (q (q (w 0x12946258d7715ae 0x1eac15f87a50b2e 0x1e843c687970812 0x1ea43d683bf0f5e) (w 0x2574067844a83e7 0x8b460740cf9242 0x1fdc0f942bf9672 0x1e4c05583050166)) (q (w 0x152457f40b3807a 0x100c4b5844f15ae 0x27443ce876b1af2 0x30a43d381a30fee) (w 0xdbc01e87ab0f26 0x111400780ab0166 0x19e20f9c03d1922 0xb6c2638c2908f6))))))) (q (q (q (q (q (w 0x11145be8647060b 0x148c59b44098a0e 0x1e9c50981a318c6 0x191458886c11852) (w 0x2bb42cd83a911ee 0x7cc3d284090f56 0x74428387f70f52 0xf43c980ab001e)) (q (w 0x1acc05941f38166 0x100c4e8879c8813 0x16541df8ad70ed6 0x2cc0f987ad0f56) (w 0x1fdc204803d001e 0xcbc0c440b38156 0x2b5c62586ef0652 0x12942cb88ef1aee))) (q (q (w 0x7ce61a853c8313 0x1c8a204c5c91a65 0xb8c3ce87ad0b2a 0x1ebc22285ff0b9e) (w 0x1ea470d876a85c7 0x1ebc3d580ab05c6 0x301c3d3840908f2 0x324401e800f0166)) (q (w 0xb8e05587f7007a 0x1c8c3ce85cf1a65 0x10966878e02881b 0x64c12582671a65) (w 0x1eb42dc842517fa 0x1032225c3a9077e 0x1e942cd844b0fee 0x74420487ab05c6)))) (q (q (q (w 0xf43d780b30156 0x1f1201ec0b30512 0x3c43f488171c56 0x171c1dc828b0b06) (w 0x2bf42ff84b519be 0x1d8c33487428167 0xb8e3a687690ec2 0x13c33043b9807a)) (q (w 0x207445d8bb70e76 0x1c9c334871c8897 0x28ea22ec4f108ba 0x22ec5db87850102) (w 0xea040c8c7103a 0x88c355824d1226 0x1e0c2088035089e 0x230442987d7113e))) (q (q (w 0x1c3435e403b9036 0x8b42c189fd1236 0x19ec38e44b99816 0x11740fa8c870e4e) (w 0x13c0fa866088bb 0x1e2c3a080c70a37 0x4dc22ec45d1046 0x12e414081c7050a)) (q (w 0x2bf41dc80810076 0x17fa059c00f0166 0x92c1dcc5b30aae 0xa02291c17b097a) (w 0x45414281c70972 0x2ce00780b30a7b 0x13722a4c8f904bd 0x113c56b86ab0c42))))) (q (q (w 0x2bf405984451466 0x1986007870d001e 0x1ddc0b8859916bd 0x1e0c3b889fd0346) (w 0x7bc0e382810f12 0x198408a811b050a 0x2ce0078afd0166 0x13c56281f50c95)) (w 0x19862cc87548c97 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(1,1026919682631073927),(3,9664774160),(5,1008928923755683934),(6,11677712430),(7,1004373092158128175),(11,1427417853829747061374971475163858286068056081),(12,8486475161390424465556),(21,864774697848676383),(22,7822338328240803946633),(26,20771215915279992755492794126762762269),(27,32245807291462555348314668855016078309596625838096),(28,11693328999160442753600325697767228170427322064925),(29,41875428411624488638884900924928819231),(30,58336500544047234823872537),(32,16616688715103144019930474951534026758),(34,75264524651099022125572264),(37,801736402459148440),(42,8191075032088662122631),(55,71946372038738822158159953003133673486),(59,7711639835105849180297),(63,4868293345967603203088656224075916),(64,2810220604970794412881236008027447108636631072),(65,2596440612436604687426136234516505),(66,1427404240209083502869363181046295735086366752),(69,85837127803393394184757267),(79,15571148935),(80,999886538719502471),(86,711652313672720417),(88,1135041812513890484),(89,2810224687860879011924389411800991744875946015),(91,75264524628593670654361794),(92,1139547611231699162),(97,123615100178952994481725446),(101,1121528814205796553),(103,21270183533376267524158149648269934680),(104,1026919682631073959),(105,105559626588251),(106,12656163643707304464797664954136534422376473770470644767784991),(108,1338782645162543749576811622776838),(109,1825580289944514897476308764278790),(112,9335174030110903369933),(118,57496047686536682561383837842467463199),(119,105559626096671),(120,981883686357368922),(131,107213055254623),(133,1072104436920664117441204715567),(149,316948316836935554568978350097),(151,1013397337601654926),(162,329432213694785756578627531886957875691551),(164,1097763),(165,2089335797133173826439968242941962),(168,76473745596113478644990146),(169,13020487814),(170,13020520582),(171,138005152481459),(172,1859718),(173,14905419600110310195234),(174,13020504198),(175,13020536966),(176,13020602502),(183,107214464712872),(185,309519165923789313520106209297),(186,95207631098035764229505056),(190,8707921672963121168558),(194,1035923583082487942),(196,1427416492866838577283415079489927483971092512),(198,139104932921525),(202,1135044561695826115),(211,1126034063570387131),(212,837765749569536142),(213,41210976569021896173053022674060828694),(215,12654997923100174729266),(216,1135044007845830825),(217,128655344107691),(218,128655813886123),(219,3772845128249187284126377133211679),(220,38690090871215908245405752),(221,1094498417932353582),(223,139098959519830),(224,1026919682966642856),(226,130307631472813),(233,2535600816706752625042970685202479),(249,599235825502555888239016018089),(265,136905372278929),(268,28413151371721600143802394),(270,1080969475564880016),(271,503678055741797534969359088697315337003106),(275,1378133375302656018),(276,1378164161628233746),(280,133053390684339),(287,14228545685),(323,1097795),(324,9334894744802605908015),(325,132506721984685),(327,36888673323643852077754561260131966998),(332,9224430507026720178350),(333,1135041811104358579),(345,105559223427099),(347,1080987064529297504),(348,36888673323643852077754561260131967001),(351,73450729827583533195182110),(353,69520909383212929630978182),(354,1125970282097131567),(357,38689980181750314315792466),(358,75566534722570091492491406),(361,8486398587000606474374),(363,16711819465),(364,941344690761965702),(367,1049431081818857606),(369,5111761502068101250218358405849112),(371,1486246156249423882),(374,9187505493132019638466),(376,128657491853515),(377,14056963983500848717912),(378,3925274199448832476061571356319128535381172256),(379,1139516271391834280),(381,815239503753166992),(382,1135040155125456924),(386,42041886288400676985608841921541382296),(388,38689980082625488284237846),(390,15906209933),(398,1013420980121624721),(405,747802225392676216505243000846),(408,337600321554365308477406603072989139558416),(413,9298280542513239851177),(421,8412728724089973784721),(422,8892357587952331268290),(423,96768768532615),(424,8892344075504718176401),(425,1080987070167130256),(432,2596388618048149642738140813959190),(433,9298140900131283918875),(435,14631469267),(436,16242082003),(437,316950433268988321034756644893),(439,76473745663675720734875800),(440,316948317538137043439995584529),(442,8966103978516490731567),(443,104575662488404121520398365),(445,16242155731),(446,1139543759585231027),(449,9335174024610325102761),(451,8302034751046783672473),(452,136345952133148),(454,139104932790453),(455,83569393541151),(459,9298239945236414078993),(462,133603213426840),(464,2810232856299990944750510181817812853969895576),(469,104576031423285595711201291),(471,136905507012789),(476,1121529913449103539),(478,9335174031211019157671),(491,299616249518986732073845473305),(492,1139536614840328410),(493,2596428235151942711924780267995153),(502,123705863954527),(503,12618090910408166268950),(510,133056142196905),(511,2596388618048149606709343794995214),(514,190773858320478),(516,1094480824873762846),(517,1008926175781429306),(518,3914968090836647216318999808966686),(519,123314123386407213708361757),(526,9335079443522806939842),(527,1026944424327389378),(530,623997044361412294857694077102),(548,79171347030047),(549,4868357717035666891503464155045919),(550,319417849944453044246726025241),(554,1835103),(558,23021327130581880799526779023778536900545843822623),(567,1876102),(568,72544146228908145673240720),(570,16712007861),(571,16242229475),(572,16242262243),(573,15705358563),(574,13872528070710259392600),(575,326707297479831196665146049030317928611871),(576,41210936227036732788210365227239931936),(582,1139547058119966840),(585,12618090910408166268998),(586,8634076145473805664398),(595,1139547611231781084),(596,8855148803289835233310),(597,2454431560583041301546289728946210),(599,2535600816102142132265419658395682),(600,138555177189608),(601,111225898316026437949849648),(603,9298244509318174605513),(604,1121529913381994677),(611,1080992019110232232),(612,1117020816129196200),(613,1117024664621220008),(615,86441664482162605235052558),(616,63145347830456800377844449370605707290),(622,94909827478771122207383599),(628,1062978720112394410),(633,284753715345052483775252078606),(637,2535581007851665260734022372622370),(640,9224457533572756496557),(641,11585037195888474447901),(643,139104932995265),(646,133053390684326),(647,9187573055923462873301),(648,1080994218401956012),(649,37783211944483109132804113),(650,76171551088751611135492266),(651,1878059872445390874),(653,34156102273083266648195089),(657,1121529913381994665),(658,621521164393531007597332906014),(670,623997044398260742610792955937),(672,37783322706010695080042525),(675,63145348290971402350547985950191345693),(676,194067762069530),(684,9298249016216605442267),(685,292188609283274450427336769558),(689,9224471048770289459378),(690,75566866745944070878543968),(692,94909827478753528142299183),(695,1026942225639629000),(700,4427745561524495081490),(701,138554572284001),(702,16980467937),(707,38689980082658477660061722),(711,626472923923402159352547131552),(712,1135041812513849524),(713,9298244509318241714379),(722,8356830649921149799590268708257872),(725,38690090871222505315172408),(733,4722897959306681204762),(751,8458074324795364707299697092943898),(755,1139548710609158337),(757,9335174027911947329752),(764,111829918476951087208980562),(765,233105055989854),(774,9335137990867651600585),(775,1035949973643051142),(776,16644980855),(777,14499591230488700059682),(778,122406174417886809864421391),(779,15089733908562725388294),(780,15503450247),(781,5111781311226121239412233716981960),(782,3481969),(783,38689980096170376120893472),(784,3547451),(785,309521584181337977193560203314),(786,316949224417041257691215495224),(788,3514641),(789,3547409),(790,50477375866870073987031082),(791,3416349),(792,75264524628587072376348825),(793,3547421),(794,3023135),(798,3514655),(799,1013431976244936864),(800,2028404384168011861222355525255174),(801,5801308944721869864786460504481814),(802,237503102500958),(803,139104933011672),(804,16980533473),(805,2292152473993263721270203667177489),(807,3481903),(809,316946806048744545341571121166),(812,16711065689),(814,3350841),(815,3383611),(816,83571004858392),(817,132505111232617),(820,309519165923789295375412879389),(821,1482775),(822,136354341544055),(824,3285323),(825,14942313105852063088706),(826,129207382008018),(827,15052993570294320398402),(828,76473745663672971955609752),(830,67962582286409492337299852447543697422),(831,15436136550),(832,1135030262003892257),(833,122059079401547),(834,136904701575337),(836,21269980649851854681295169527417667606),(838,3514711),(840,3383643),(841,2842911),(844,3514715),(846,16241442930),(849,129207314808974),(851,11946672280),(852,16107225200),(854,12765709898993713274909),(855,1097756),(856,1089973376486088873),(857,9335146946381738655791),(858,36574286196931022469922886),(859,35063091988392191936053318),(860,173181672276062),(861,38689980127700521717579814),(862,14631510227),(863,76169189261413504170328095),(864,3416427),(865,2393611570080613610831851221827631),(866,3481963),(867,2974049),(869,16644096120),(871,37783101309056312685232145),(872,3088753),(873,1121528813870399686),(874,1139548160517701813),(875,13023964328121953026096),(877,68916963049800270995832974),(878,7121285473553404313736),(879,38689980141206370179760175),(883,626472924218563573681246240962),(884,8855491099955487432747),(885,710652842905008774613912223776),(886,15704572010),(888,999887088878010513),(889,97867877499015),(890,11946827945),(892,132506252443864),(893,37783285803524145908793424),(894,136355079839911),(896,4722929497701501091932),(897,16645005533),(899,138555109933185),(902,16309272795),(903,127007552954503),(904,41377109994087748048263459373711950018),(905,708149460354197973970178015258),(906,27808651491856696322809878),(907,316948317611910507286684688406),(908,3209999204295301636121),(918,1630397080600928354),(932,10201645080),(933,39881343103327921030960129112242593942),(950,1801471740275482642),(951,104575551798932480008347677),(954,1013429226861436956),(958,316948316836989597764506853398),(967,10604298270),(968,138553499058305),(984,1589426),(985,1458311),(987,12483346490),(989,1085489569477017735),(990,1860057022566555742),(991,15503999111),(992,1126033512673779925),(994,98967590600790),(996,14630830170),(998,15033483360),(999,126458467901530),(1000,1661898639633449068),(1002,1035948324778778818),(1004,292188609283274450977964998682),(1006,1414180314733232157),(1007,309519165923789295375412879377),(1008,16980533470),(1010,1085491220154384544),(1012,1135006073687965820),(1013,68917073748282960992862402),(1015,1053944579131490446),(1018,8633913992795529773225),(1019,86871619936289),(1020,292180448849430005111681392654),(1021,616566986015765833424005963970),(1022,1139544862318485724),(1023,999913479774527647),(1024,8634076145473738555534),(1026,292181355580764792915323568154),(1027,1013431976714576017),(1035,837768498281513018),(1056,9150269673130078494743),(1061,1026919683100868776),(1064,15532703509397612847192),(1069,61356379956211997005307926),(1086,1080962878159519856),(1104,1053941280395296874),(1115,136355684073591),(1127,8264925050529462878257),(1128,864786795631353905),(1129,1612353544764842051),(1130,1612353544764842019),(1131,1026942225639678146),(1132,122059348320398),(1133,106114684543121),(1134,38690238445175095192961115),(1135,3383583),(1136,9150621011627119288416),(1137,9150621011629736509529),(1138,9150666047626010296409),(1139,3449209),(1140,1094503917638443206),(1141,13872496542763753201752),(1142,130869688177368088342421518),(1143,227057742037086),(1144,4612231017210527285304),(1145,626468692683038006251968020667),(1146,104576695600647841765384221),(1147,38689980096170375852458016),(1149,8855473062466563088465),(1150,3481959),(1151,38689869460746878073749542),(1152,132506990543021),(1153,1085489020191482032),(1154,1121530463808970968),(1155,1026940026280878283),(1156,68916963049800270660255886),(1157,11585037213481465929757),(1158,202868486226014),(1159,38689980168233467851178032),(1160,1026937277300359313),(1161,3547423),(1162,1058448728514674830),(1163,16308986006),(1164,11745304711),(1166,1661854653933240358),(1167,1080983764853334109),(1168,235304079245406),(1169,316948316837115698554073202713),(1170,1292559484488859662),(1171,36890295941177291857649059341384540182),(1172,1458199),(1173,137454793089219),(1174,15436030071),(1175,1013397337400262751),(1176,16644882551),(1177,10551947470165694996494),(1178,10551947455322220896270),(1179,11142315338119512449038),(1180,13020586118),(1181,626472622171585122908373622984),(1182,9224471048769685373140),(1183,86871083065377),(1184,11179150264627227738126),(1185,1013416029701980302),(1186,995401079087431770),(1187,1360178899908419598),(1188,136905372786861),(1189,626473226044154078919239401626),(1190,127558852821167),(1191,114857251139428678296633430),(1192,2596457950851484390714305753579552),(1193,132506252411040),(1194,1121530463808848073),(1195,999895335282401434),(1196,1097814),(1197,16912531580),(1198,3514721),(1199,136904298733721),(1200,132504104542368),(1201,596756016009306069164849627289),(1202,7139886074005461652203005257957406),(1203,125356406571176),(1204,14631026783),(1205,316941969902793790644325449754),(1206,623997044361407791259610415304),(1207,3416379),(1208,2580767),(1209,13688060625574446301264),(1210,1572998),(1211,138550948823217),(1212,1135013221453168800),(1213,8855306445777454497936),(1214,8412728729038447321282),(1215,9335079445721628819616),(1216,230906032734302),(1217,9335079445720152416409),(1218,9335079445721964413122),(1219,139102919434394),(1220,13020479647),(1221,8892366582504718852230),(1222,14630969439),(1223,14630510679),(1224,132506252296390),(1225,123709286916288),(1226,138549069316191),(1227,10588949062300115591190),(1228,954875284611940486),(1229,1126021967399051459),(1230,172635338530842),(1231,139105000005852),(1232,3449175),(1234,2393557092557860841777692175187990),(1235,3383639),(1236,9224425981983864504474),(1237,1013416029702004872),(1238,3547439),(1239,3416445),(1240,1121529912374952103),(1241,136354475204704),(1242,869292040633401390),(1243,1040456871201611951),(1244,9298028306845622304814),(1245,96768768688287),(1246,1414250142244716594),(1247,136351925067834),(1248,136350046019614),(1250,9187505490381696663647),(1251,1058448728581857446),(1252,96217939001494),(1253,16241918071),(1254,9335169526511208620205),(1255,1094504467595583658),(1256,16980361435),(1257,2048225),(1258,3416411),(1259,14899962043),(1260,1053944579131293831),(1261,1134993976173994014),(1262,136352327803005),(1263,104576326571191325424279578),(1264,136352327802993),(1265,1121524407836917846),(1266,13020577926),(1267,1117015863494451230),(1268,136355549806721),(1269,9261107784999770939422),(1270,136354475802753),(1271,133053390594198),(1272,83572548182049),(1273,95668115595310),(1274,67103057725954976705020038),(1275,126457260597382),(1276,15369224287),(1277,68917073707744515891708064),(1278,1482918),(1279,128657693294795),(1280,15503581334),(1281,316950433342860874519413391408),(1282,127558852591791),(1283,13087522911),(1284,127005338452110),(1285,2170465435547780508135207559380998),(1286,15503745190),(1287,136350046027871),(1288,11678040110),(1289,8929278060856559296542),(1290,8634085096041432768608),(1291,1008926169741123611),(1292,76473450479740094625972418),(1293,232747236229651964539936358414),(1294,1085495067505434797),(1295,8929260061856380600488),(1296,74962293209726508034556072),(1297,114362766712991),(1298,106114617516174),(1299,16241320039),(1300,1035930179480633371),(1301,38689980082625488284205070),(1302,2040037),(1303,132505715417264),(1304,72543814318141199938093198),(1305,138553499271261),(1306,137454725709997),(1307,309521584070648513799190675530),(1308,1040453573673074823),(1309,1414189110826229786),(1310,3449203),(1311,11621980254972439969842),(1312,3383667),(1313,1013416029701980246),(1314,10671546454),(1315,122059079401553),(1316,5111781311226231937892171847663784),(1317,9298244509318241452204),(1318,1697927436652413036),(1319,1116991675178483831),(1320,69291080484382313807314078935471054874),(1321,1103505068572344472),(1322,9298275992726473170974),(1323,3416435),(1324,616566985757479882396976824496),(1325,128108541304966),(1326,14020102025498824941675),(1327,999913478230827143),(1328,96218677100679),(1329,11946606631),(1330,138550948757673),(1331,16912957609),(1332,9150639005139001606187),(1333,1085492868750647490),(1334,87971601760391),(1335,114852675792886373586575389),(1337,1058467972921213070),(1338,1139543212648317098),(1339,13651694061332678328370),(1340,11745468558),(1341,1094497869652377696),(1342,96218677321870),(1343,16443654355),(1344,316948317316762584512461135910),(1345,1085497268072218825),(1346,1126021967331745946),(1347,1013416029702013078),(1348,113647623803040771750133848),(1349,10671480878),(1350,1711436585461702748),(1351,12886204559),(1352,67103463612887336456732814),(1353,999913479774462087),(1354,1228851),(1355,2048095),(1356,10551947470165694996502),(1357,13577366650333239574576),(1358,3449191),(1359,8412584591307564245134),(1360,316948316837138248990689026077),(1361,74054712901327312939884561),(1362,999913480042897543),(1363,74962293209726508034818248),(1364,9187505493132019597506),(1365,1080963428250927248),(1366,13490512064),(1367,8412728729038447247554),(1368,8634076145474074149062),(1369,8302034751048126193824),(1370,810746350761476216),(1371,9150598492535645274264),(1372,16712106089),(1373,12953428128),(1374,1013431976714641568),(1375,297140974714950986839901093940),(1376,119852539273243),(1377,1589382),(1379,4929190102657770195420293478498458),(1380,129207314809030),(1381,1080983764852793371),(1382,12013781147),(1383,10551929440923711389721),(1384,10552672600839166844959),(1385,9298244509318241714380),(1386,8302034753246612430993),(1387,38689980096170376120959008),(1388,1121528814205984976),(1389,132504104411281),(1390,157783878352922),(1391,26296313481587660893143065),(1392,13087662239),(1393,13356005721448725102666),(1394,1121528813870252208),(1395,132506252296327),(1396,6641602578040524382241),(1397,8412728726838417309849),(1398,76473745659171570814763182),(1399,86441664356061815668711446),(1400,16309272763),(1401,684626310412361752),(1402,166579971440682),(1403,12765709902292852490266),(1404,67103057725954977309114512),(1405,136354072551514),(1406,16309379294),(1408,38689980082640332966412314),(1409,16309379297),(1410,9298275989428407902297),(1411,16241868966),(1412,132506655146153),(1413,106114214789265),(1414,1035925232752582790),(1415,316948316837133727796056809494),(1416,228707009478750),(1417,316950433342788809778146836509),(1418,139104932790485),(1419,13577744960948678787176),(1420,122059348295761),(1421,1135040154655531101),(1422,209465555992670),(1423,38690238445175095931158620),(1424,122059750981767),(1425,11342651527),(1426,626471413319597523869986627788),(1427,1013431976714764369),(1428,316948317538137043440264019985),(1429,136904701657257),(1430,8486502187386436911298),(1431,8671005664617535480002),(1432,8929260061855977750662),(1433,16779059419),(1434,8855274904080005603375),(1435,1950091077466054698),(1436,126455783997608),(1437,40379195037831944804481882114476072991),(1438,136904030486741),(1439,13208413754460270772294),(1440,139104932831445),(1441,1121530463741853863),(1442,8265010642565842927712),(1443,86441775194167088290963478),(1444,1876088),(1445,16309297371),(1446,71032878431577794735046850),(1447,1080992019110232231),(1448,1126034063570387125),(1449,86447162062290618346102798),(1450,1126036812349587637),(1451,4722897959306681270298),(1452,37783212016548400826384464),(1453,136349643186265),(1454,58491062446367912084334588903823769617),(1455,38689980082634285451132966),(1456,12765561280205473407007),(1457,2787895357116365734784223318530215594497925142),(1458,316950433342874388617702916188),(1459,12953321521),(1460,9187577552375861838018),(1461,1139544312227045589),(1462,810743601982406702),(1463,14966014038),(1464,1035951624051859650),(1465,133055806603430),(1466,127008760782983),(1467,10551947485558790660121),(1468,626472924365948353644418375847),(1469,38690238445173446596608092),(1470,139104933011688),(1471,16980336735),(1472,579425459811522077639044563138),(1473,623997044324487282064988283088),(1475,38094512531770451473069501516647638381518255775826),(1476,103668857163972541377855502),(1477,999886538786586710),(1478,123155973857376),(1479,91282459710610474537443370),(1480,138550948823209),(1481,106664440488106),(1482,417815),(1483,252561531298705554139634548742),(1484,9298194943330437415071),(1485,36573216146123571549315086),(1486,1482902),(1487,126458401448070),(1488,623994323982922506000191053855),(1489,1013431976714305617),(1490,10551929440373620023313),(1491,9150675058121249792105),(1492,76473782561672416254984396),(1493,128106058031264),(1494,42041906585665561145588307915515166914),(1495,32947139632030936394186758),(1496,316950433269082905974458343466),(1497,1359923),(1498,1008911880251637793),(1499,1080966175754420251),(1500,1927611017379864670),(1501,76473782579687914410311897),(1502,114852565094406983399596124),(1503,871548477895258300936769241117),(1504,132506990485703),(1505,837735507831504920),(1506,1135043453593067613),(1507,1089970077414260850),(1508,13651266219368145379410),(1509,316950433269001833483577524256),(1510,103368729025237493704482898),(1511,517289350357839825481510503709381312864303),(1512,9150666051479267508390),(1513,15975560463055398887450),(1514,2596388618048186500197491214073878),(1515,69521647212432485109850214),(1516,596756016009306079611418329248),(1517,1878071421747232860),(1518,316948316837115698554073194510),(1519,38690238458686994794659932),(1520,16308986022),(1521,708130115437943616630119669777),(1522,37782916796577929243131933),(1523,999887088878043151),(1524,16712106073),(1525,70428415494721391773728902),(1526,1008859095303970833),(1527,68915929924028158407221423),(1528,9187505488733100589209),(1529,1053944579198673062),(1530,136905372786904),(1531,136905372664009),(1532,986391134678106266),(1533,136904701575369),(1534,623997044361407791257663946920),(1535,75566792949966077096001738),(1536,136905372663977),(1537,8412526042313250930856),(1538,1121530462668038296),(1539,15772401851),(1540,136905506881749),(1541,136905506881717),(1542,9298244509318174679241),(1543,810742502202261534),(1544,1094501165839007912),(1545,105565197271208),(1546,9335174031211019157681),(1547,97867676196999),(1548,97868280176775),(1549,2596457950851484377201857268244509),(1550,127003861852295),(1551,1094503917571063974),(1552,1035949974650224842),(1553,2596457949340327102683570799861789),(1554,15772401883),(1555,15033810990),(1556,16980467934),(1557,9335178530411660140717),(1558,1040456871201693846),(1559,1116976276981882908),(1560,1711436585998639196),(1561,9187564044322335940742),(1563,72846340947976033335263408),(1565,1139543212648366256),(1566,792729753094307975),(1567,8929278042715825545322),(1568,9298248963432396005392),(1569,9224430507025579335855),(1570,41875570492507998231865094138760863938),(1571,9298172445126194438304),(1572,9261310487122358526118),(1573,4464634545523806421080),(1574,106664440488102),(1575,1860057022566482007),(1576,623997044361407791260415459495),(1577,1711436585663078508),(1578,111225898316026438285582384),(1579,76171219020334487710736585),(1580,9335174030111305801905),(1581,2810221966267267623223936574239303093368438978),(1582,2810159),(1583,1085495613905100830),(1584,127006613569711),(1585,13355929156955920621615),(1586,2596388618048186549767325564010527),(1587,1094503917570736158),(1588,708130115585571620661728894993),(1589,8560000872274643836958),(1590,70730757630113133375357129),(1591,9150422813659485626426),(1592,87421376192536),(1593,856689267271199337875698573341),(1594,1117024664621293736),(1595,1116976279464910935),(1596,9150670554525783662760),(1597,75567051298966944991264936),(1598,123155503849561),(1599,1117015863091470423),(1600,16980361403),(1601,136354475475033),(1602,106114617516192),(1603,594267439737414284787952377883),(1604,132506722246832),(1605,16443154598),(1606,316950433342874389717281685554),(1607,801736952147853464),(1609,8634085116382599127127),(1610,13490249862),(1611,72846193283926709683740840),(1612,1135039055009685597),(1613,711635268088307742),(1614,8892199937224012447774),(1615,138004951105702),(1616,2393609089062083725809225067544598),(1617,1035930176863264826),(1618,127558382452825),(1619,96218475913350),(1620,136904567423128),(1621,76171551016686869198094429),(1622,8892393589807892381848),(1623,14161338519),(1624,1134990677303369817),(1625,1925339),(1626,136905372827849),(1627,2596433184796258281169247512297501),(1630,16980484318),(1631,76472970675214403706912936),(1632,138550948757670),(1633,16175112368),(1634,1171591),(1635,9261364536917104468146),(1636,137449557458974),(1637,1121530463741403303),(1638,810742502202335366),(1639,1121530463741403286),(1640,7121168378859754864656),(1641,329433211224319262906217170115978280042526),(1642,9298276032309361516649),(1643,8043428987816261165072),(1644,309521584070576449057320050705),(1645,16309248159),(1646,1130536559458001065),(1647,136905574195431),(1648,9298194943330638741663),(1649,13020553383),(1650,1433759),(1651,873794545648853134),(1652,67102541122545871291154591),(1653,1089973376485998742),(1654,13020479622),(1655,1135044011537268886),(1656,97868280225927),(1657,1116991675178483832),(1659,1597526),(1660,103372086810108639601950742),(1661,1135040155125456982),(1662,1135012665723953243),(1663,102815814172822),(1664,132504104591520),(1665,1085482419967213720),(1666,7674638264414590042248),(1667,8412584595155787833512),(1668,1085473625619161258),(1669,9261351016222147936459),(1670,75566756119536571266760847),(1671,1135044011537342633),(1672,977369640429871238),(1673,1130536563014795433),(1674,5111788739168846679002580421804201),(1675,2535600816705940878192147867844633),(1676,309521584070549423607439925273),(1677,109412011409559),(1678,20771479616320842147974504603294384145),(1679,1094501165839032494),(1680,1135043461781430389),(1681,76171477310752275358351477),(1682,124806650757288),(1683,1026923531391565992),(1684,9298249016208954138736),(1685,1117012562744901725),(1686,9298276038908713017374),(1687,1035951623917617313),(1688,7121285473553739816990),(1689,1126006022265356318),(1691,8412584595155989176465),(1692,13356023943),(1693,16308985991),(1694,1026923530921762951),(1695,103367622207080622914215958),(1696,936859786657513607),(1697,9187491977931131117702),(1698,1135041810500378803),(1699,123708011577497),(1700,58490575552181036640198996534233907230),(1701,102260352999451),(1702,15503605935),(1703,1026926830463377576),(1704,1040456870798917782),(1705,4612231018861204062300),(1706,1135044011537268916),(1707,9298280542513910939817),(1708,563016481593081948),(1709,810742502202212376),(1710,5801145523941118382703999138914330),(1711,86446239306232926069579790),(1712,1909594969401598046),(1713,16711065705),(1714,8412589094907258699944),(1715,1026927379749372072),(1716,136901278662824),(1717,16241319964),(1718,1053900590880645147),(1719,4746623617523553006953818191290382),(1720,1008905284121591904),(1721,79173830582305),(1722,1121523313761804438),(1723,36574359911844774796722208),(1724,86867525984283),(1725,837719562362544155),(1726,837756402310529047),(1727,1103505066894467201),(1728,1008885483583037465),(1729,225322920576877649162462814225),(1730,1035926881885814886),(1731,1089997566144528552),(1732,1950117466483327023),(1733,70727990267133884027461647),(1734,9335061413727980290144),(1735,38689980082640332832235562),(1736,134705208270944),(1737,129666223386726824151810070),(1738,16711983320),(1739,1080969475363307569),(1740,16241868950),(1741,264946673646399610962649014289),(1742,711616023278788623),(1744,11141324935),(1745,15503401095),(1747,623996740063377046262897704991),(1748,1040453573673099399),(1750,7121285480151480852614),(1751,1085496717913841799),(1752,136905574064281),(1753,109412029912708484048576559),(1754,123709554950289),(1755,138554908295340),(1756,1121528813870391472),(1757,28411933665912711857487886),(1758,554634920885653875751011983377),(1759,68917073752787108832157841),(1760,999919524403560478),(1762,139101174300758),(1763,896338105920480744745296322588),(1764,111225898334040836727963696),(1765,111225787599529898594918417),(1766,76473745672688417816322242),(1767,1139543212648169648),(1768,72846193342493847952310448),(1769,5111781311528574055242572743032918),(1770,931007080798501714479903604764),(1771,14020646962703608152169),(1772,9298212957725321977899),(1773,1414189110826254383),(1774,1094501165436354728),(1775,623997044361407791260415451303),(1776,111829992263927382047080498),(1777,1026919682631073820),(1778,9335174029561080225960),(1779,599201668883584799929249906730),(1780,91277847249875045982658577),(1781,1089973376486072489),(1782,124826203070194478018420783),(1783,16242229367),(1784,111829992268435378915696690),(1785,11812593799),(1786,133056410632361),(1787,96218677297287),(1788,123160268374106),(1789,16845856918),(1790,122605210910736),(1791,14899699862),(1792,138553431392346),(1793,9187514482737074782376),(1794,14966849626),(1795,133056410927273),(1796,9298280541963484094643),(1797,91270069551238),(1798,16617053857906804222867422093791944710),(1799,511826555561595491127575596415083153596432),(1800,69294386692920082924646498069824102429),(1801,1117025764601946224),(1802,38689980141206370179735578),(1804,15571148995),(1806,40213568754734409241500690627915153439),(1807,41875590789743561918864763316316340256),(1808,41210976752237022098005818039890870303),(1811,534850549461091679044518412422),(1812,9335174016363987894441),(1815,4103511361873140064044612982703355929691553826),(1816,1094498969232031922),(1818,9298280528218313679027),(1819,14966013982),(1823,2765597328526030316337882111591984633821265951),(1827,2497936656245119334809739514200498946506489887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1428847 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6c45180350f09 0x19be463881d10ae 0x231445f86690f11 0x1b041118bce8cf7) (w 0x23bc58886df0dfe 0x337c1228d548e47 0x2f4c3554725896a 0x35c3fb844f1b32)) (q (w 0x1d343b487570802 0x167470e47d7807a 0x227e6a587128fe7 0x1cd439080350e39) (w 0x192c3a087270e56 0x93c11181710cde 0x244c3218091049a 0x1114519844f0d56))) (q (q (w 0x12436d83248c87 0x2441e3849901f6 0x9342da85b31226 0x8f412289fd0d56) (w 0x71c5198281089e 0x11143218137050a 0x172c39287d7145a 0x192e059800f0bfe)) (q (w 0x2446b587170eed 0x378c3bc823d049a 0x46c14281c70f0e 0x37d4516864b022a) (w 0x3c2ff85cb0166 0x1d0c3108e108c97 0x113c355869f0d42 0x1d943ab84010fee)))) (q (q (q (w 0x2042337c74d0ed2 0x3e46af87710192 0x244c44f8331009e 0x1114519844f0d56) (w 0x3c2ff85cb0c96 0x19bc56d84490166 0x17fc2e580b3007a 0x10040674331801e)) (q (w 0x1d943ab85950ada 0x19be3b487670ec6 0x244308828f129d 0x8f4350824d135e) (w 0x71c5198281089e 0x11143218137050a 0xa3e01e866f001e 0x28cc3c48d590f0d))) (q (q (w 0xcc4147811b0d02 0x11142ff85cb0c96 0x292a147c0b3001e 0x169c251828b171e) (w 0x23bc32286ef135a 0xe843b3856d0b2a 0x1da43b287610346 0x7443a9875d0e9a)) (q (w 0x16545af433188f2 0x1dc2321c1710346 0x104438e87831bd2 0x18443228ad7135a) (w 0x2b5c2a185128c97 0x1cfc5e287891b4e 0x14ea337c8cd1192 0x104419382fd1512))))) (q (q (q (q (w 0x23bc56b88f70dde 0x16542dd42fd8c22 0x1e2c46581a3018e 0xec33782fd1046) (w 0x232a17ecadb0506 0x192c4fe88230c86 0x71c0f7866f0502 0x2b6c17e82850076)) (q (w 0xcc456d8725127e 0x2cc01e800f088a 0x60c5d042fd851e 0xa14104828113fa) (w 0xec040845d026e 0xf414782fd05c6 0x2cdc6b586448077 0x1e0c3b881ef0346))) (q (q (w 0xec08a811b050a 0x143201dc0b3051e 0x38bc2944081999a 0x48456e8c688167) (w 0x2222147c0d70346 0xbf622283b11c7e 0x1cbc433828f101d 0x24fc17e828f90e2)) (q (w 0x2bf42e38b5b15b6 0xea45fa800f0bfe 0x2f6c31b42fd8076 0x486200812118d2) (w 0x1e2444480c7002d 0xcc646688210e7e 0x219c4078cfb0241 0xcc41d8872f10f2)))) (q (q (q (w 0x172c5ad8adb1466 0x2fd400785ff088a 0x48617e803b0752 0x19143108503185d) (w 0x1d943b387610b2a 0xea45fa803d0e9a 0x117609082fd0076 0x18da281c6b90ad1)) (q (w 0x352c40785178a2e 0x140c1d8889f10e2 0x117456d893f0c22 0xea45fa82fd0242) (w 0x3c57e41218076 0x8ec2a18abe85fb 0x39c2ed8c7d06e6 0xca4197862f135e))) (q (q (w 0xc2407b8bd50c6e 0xd4111824d0122 0xe3c3a18411018e 0x1d443a687690ec6) (w 0xf4222875b0e8e 0x2be211dc1210076 0x14342c8849906a6 0xbf40e88329848a)) (q (w 0x3c1d485b50b72 0xdce01d8121088a 0x4dc14281c71b6d 0xea42da837308bb) (w 0x38821b9c03b0476 0x28cc19885038762 0x1cfa198c4450b96 0x190e4628bc51652)))))) (q (q (q (q (q (w 0x3c49f83310bfd 0xcc61b982fd0076 0x3884325c3b10d95 0x19bc08d83888cdf) (w 0x71c14089fd0306 0x3c2ff82850b96 0xbf41b98331026e 0x204211dc03b0476)) (q (w 0x222c44187310fbe 0x111451981b708fe 0x14f411d812106ea 0x1f7c40741b7801e) (w 0x278c438872f10f2 0x8ec2dc848b036e 0xa020dbc03b0752 0x4dc14283318412))) (q (q (w 0xea41718c0b036e 0xf411d81210076 0x3c2228328836f 0xea42dc85b503a2) (w 0x11740db81210076 0xea401e85b505c6 0x6de11d81210076 0xb8e466867b1041)) (q (w 0x1ddc43c8669101d 0xb8c1d8887110e6 0x6dc11d81210076 0x28b4628850c8077) (w 0x6de11e8b388243 0x129419a81f50a55 0xb8e01281848477 0x2d1a194c6b10509)))) (q (q (q (w 0xe3c3a18035172a 0xdce3a887470eb6 0x2aec1078ddd0501 0x46c6d34375850a) (w 0x8f450f43898f12 0x11fe5338d8688bb 0x14f601d81d105fa 0x1d0c1b980c70a2d)) (q (w 0xf43a687690ec2 0x165c36f43738a7a 0x3152334c817113a 0x1d0439c873b09e2) (w 0x1c9c36f87388cdf 0x212c33488a08cf7 0x2ce4111822d156a 0xd43c0466983a2))) (q (q (w 0x22e43e9884f1136 0x35bc40840359032 0x3c33d804f0e1a 0x167c222893f1c8e) (w 0x88c01a853d0d7e 0xec49f81d11672 0x71c334403594ce 0xd45338137050a)) (q (w 0xd61b9853d0076 0x29721b9c4f1187d 0x22e445a88b10ada 0x74423f453d9166) (w 0x337a01ac0350076 0x1b3a01dcbf51546 0x1c7c01d87a90952 0x12e4198403b8822))))) (q (q (q (q (w 0x1e9c01d8137050a 0xee3d7876b18ce 0x1e746bc89c10b75 0x68c01d85ff0b8e) (w 0x1d140078c670f4e 0xee01a8793007a 0x151c5468dc10f39 0x191437f86990c42)) (q (w 0x1e6c2ce88ef1242 0x1ebc3d587250f52 0xcc46ac87ac8663 0xec3d5876b0822) (w 0xd43c987af001e 0x88c2608b388077 0x167c56b86df18d6 0x1e943c981d10f36))) (q (q (w 0x24fc0078afd0f4e 0xcc601e874515b6 0x1eb42cb8c9b15ad 0x1d1456d893f0662) (w 0xafa198c7a5007a 0x15ac0e385b3032e 0x1bfc4b285db050a 0x1e6c2cf88ef0d3e)) (q (w 0xafe3b584110f4a 0x259411d83750e3d 0x165c477869f0d9a 0xcc43d482bf0f5a) (w 0x1d140e8876b0822 0xec3d287af007a 0x299c26342bf806a 0xf3c227893f15b6)))) (q (q (q (w 0x15ac2da85b30752 0x10446ac85db0f5a 0x1ef434f86ff0ed6 0xec3d282bf0f56) (w 0xf401a87450f5e 0x1d8201dc6b3006b 0x1d9461485951c2a 0x1d143a180c70fc2)) (q (w 0x3c28387670e9a 0xc1215fc03d006a 0x11145be864706de 0xafe15f8035001e) (w 0xf415f86610ecd 0xc160078c28857f 0x2e545804331806a 0xcc43b081a30612))) (q (q (w 0x1d0c063838f057e 0xafe01e874d0e8a 0xf43b2859d0ea9 0x30a43b042bf857e) (w 0x93411182610346 0xc2432280910c42 0xe3c01a800f057e 0x1d343a28743018e)) (q (w 0x7d41ed42bf807a 0xdbe1078de28663 0xa1455d877f04f6 0xdd608a811b0892) (w 0x1fcc2ce8403110d 0xa3c09b81be871f 0x30a44e88d6b071e 0x2a643bc41bf801e))))))) (q (q (q (q (q (q (w 0x514441428f95de 0x88c58081a3028b 0xa3c04880f3049a 0x18f42ff85c11abe) (w 0x3c01a8c291242 0x274440843cf8076 0x202c3b8881f0072 0x6fc1e787b5102a)) (q (w 0xd415f803b001e 0x24454a82608077 0x87e236821e837f 0xee01a83750075) (w 0x1e742018d7913bd 0x248434c85ff0b82 0x1e6c3f087ab0b3a 0x3c01a876b0f26))) (q (q (w 0x9cc6ad40358076 0x1d5201dc52304e2 0x196458f42bf807a 0x104415f859d15ae) (w 0xe843b184f10e86 0x301c3b0803b0eca 0xd4007844503a2 0xf43b4875d0ea6)) (q (w 0x301c54687608077 0x23bc37f87430822 0x10943b287630b36 0x1d9c01d875f073a) (w 0xf400781d10ed2 0x1844515403b806a 0x354439f8091009e 0x2d24139872515b6)))) (q (q (q (w 0x2441b042bf95e2 0xdb41ef43759aea 0x1bfc164869101aa 0x128c2b585d716b2) (w 0xdd41d485b90b6a 0x21c443384f10192 0x28cc1c7887910e6 0x35ac2ff85cf1656)) (q (w 0xd46038479088a 0x326456b40d5801e 0x1e1401c88848593 0x215c3ed88a31186) (w 0x1e2c01c888a86db 0x1f9c43188ad1196 0x16d42b5836d16ca 0x28cc0a28ad70752))) (q (q (w 0x111406a85ff0b9e 0x3560078035180e 0x1bfc0a2cbc51519 0x231445f861111de) (w 0x301c15f80d5119a 0x3c01a803b15e2 0x2d42dc86ca81ab 0x347c1268193050a)) (q (w 0x8bc5f08d3b1822 0xd401d80d503a2 0x1bfc2ed8740857f 0xdb430f88ef066a) (w 0x29fc14d8cab07e6 0x2d42da8def0ad6 0x93c1338265026e 0x6c462882850496))))) (q (q (q (q (w 0x28b42128bfd02ca 0xd4007844503a2 0xe44eb888884cb 0x22a445b88c90f12) (w 0xafc132885f0fc6 0x35401d8035001e 0x9cc0d88de28073 0x1e24516828504e2)) (q (w 0xd401c81150236 0xee1af80da8073 0xd401c85a10cd9 0x140c56b40d5801e) (w 0x3c01c85a115e2 0xd422285cf1466 0x127201cc2c501aa 0x2ef206ac17b032e))) (q (q (w 0x1a7435786ed0822 0x76206dc95b0d52 0x1dfc6f142659282 0x383c19a8c988537) (w 0x23bc3778ad711ee 0x36f443c42bf916e 0xec439788730eee 0x168445b8445057e)) (q (w 0xdd649f803886db 0xa14138827306dd 0xdd408d836f8efe 0xa2401a8039022a) (w 0x2c840034039806a 0x10321bac327066a 0x27041c7c79b0762 0x1ebc20487250f5a)))) (q (q (q (w 0x166c1c787ac8743 0x7441d087a5084a 0xd420487ab0f5e 0x334c3cd438f8072) (w 0x24fc3b58411071e 0xe401a84090f5e 0xe8609b8d30871f 0x1d141d08c81071d)) (q (w 0xe40078035007a 0x30342c083d0806b 0xe657e8bf519be 0x28cc26e8c8302e9) (w 0x28cc6418ad7088a 0x171c4f8803d888a 0x3c01c8afd0bfe 0x29c5614175888a))) (q (q (w 0xe862cb889c871f 0xf3e458859f10e1 0xf3c4de8ddb1945 0x187c22886ab0c42) (w 0x171c29c8a33064e 0x2ad410581cd058a 0x88c4f884450b42 0x3c57e8b99045a)) (q (w 0x102601a817503a2 0x102401ec70d0079 0x2e440078afd13e2 0x7440ba8b99045a) (w 0x13643694175806a 0xf4416b82cf1506 0x10265fa8cdf0702 0x219a206c2931585)))))) (q (q (q (q (q (w 0x21d43bb88790a8e 0xa1c0424449901e 0x13343e4869d0292 0x1a444d784490b96) (w 0x1aac34f86a10c42 0x18642458c83089e 0x17fc20485cb1466 0x27c42228035001e)) (q (w 0x3034529408582ea 0x2b0a204cbf519be 0xc9c206831b0522 0x18643088c8311ee) (w 0x214204803513e2 0x2162228175001e 0x11fe5e285951635 0x7445cc8a6708b9))) (q (q (w 0x2160428175006a 0x3520bac59910e1 0x358c28940d58aba 0x1ce43c181f50a56) (w 0x21ca22ec8c11176 0x1172245c7630766 0x117645d8739066a 0x12e638e83350f09)) (q (w 0x13664858a8d1109 0x136439383351039 0x7d43c245038972 0x18846c484d90e3a) (w 0x1c9c6e5881c89b3 0x1366310850309b2 0x1e2c281c0cd04bd 0x13644118dd91116)))) (q (q (q (w 0x188430e89af08ba 0xbd435586a50d42 0x21c2289c4451466 0x18744d784d91926) (w 0x114435586a50d42 0x92c0808499148e 0x32942da8557049a 0x28cc28983a91962)) (q (w 0x148c4bd82c50b8e 0x3c57e8035088a 0x13664f881d1010a 0x13640078afd0079) (w 0x167c439403d93e2 0x167c3bb44d99166 0xecc40745138f02 0x5cc39745238e9a))) (q (q (w 0x2b5c1e784d90b3e 0x5ce47d84b90822 0x136428984f117c9 0x5cc47b8619879e) (w 0x231c2cf837082e7 0x5cc3a088791172 0x23bc6ed83ce82e7 0x176c38586ff0c42)) (q (w 0xecc3bb4371888e 0x187c20884478e86 0x16d42b583710c32 0x5cc1d48cb10a46) (w 0x2e64111808513e2 0xbf401a803d03a2 0x1114641817286e3 0xf4042837113e2))))) (q (q (q (q (w 0x2ae4198403d85fa 0x176c461873d0ad6 0x1aac31084490b3a 0x1a844d7869f0d22) (w 0x11145198ad7089e 0x5cc2ce88ca82e7 0x1a844d7844915ae 0x1a7c34886ab0c42)) (q (w 0x5ce2228a33089e 0x1f744de83b30ead 0x291c080824d0446 0x1c24310895d08a2) (w 0x148c4f885db0e16 0x9142868499088e 0x32c465285b50ad6 0xd400781730752))) (q (q (w 0xf46fa897b13e2 0x111451981d1010a 0x1a7c30888ee82e7 0x28cc0b98c83089e) (w 0x3c22285ff0b96 0x4820b9c9f1007a 0x8ec38d42fd99c2 0x238c472861d077e)) (q (w 0x22dc15f85fb0c86 0x11140e8817305fa 0x27c401e8085006a 0x1c74198878482e7) (w 0x2a342a188c28477 0x26bc22e85db1bb6 0x1a9435086210c3a 0x104456b844f0d56)))) (q (q (q (w 0x1d0419888c685fb 0x1c9c198881c86e3 0x8ee11d837105fa 0xcd438d83b30e5d) (w 0x176c384895d08a2 0x32c424584470822 0x8ec1d485b50ad6 0x5cc4f884b10946)) (q (w 0x12e211dc03d010a 0xbf656b88f70822 0x176c24083730bb9 0x11fc22786a1135e) (w 0xcc64f882fd1c26 0x231c19a85951aed 0xcc43a088cd1196 0x111411d8c8313e2))) (q (q (w 0xf6042803d02e6 0xe3c0888cc51585 0x231c66a8370810b 0x23dc1cb874082e7) (w 0x38c087423b85fa 0xf40988cdb00b6 0x262217ec00f006a 0x152198cac30306)) (q (w 0x15b46254055814e 0xf441508ac286e3 0x2e642da85b30976 0x824140823d048a) (w 0xe3e0988055050a 0x1abc36584111aa5 0x154308869d12b6 0xf417e838f0262)))))))) (q (q (q (q (q (q (q (w 0x744222800f006a 0xa1417d8976807b 0x16c17ec0a3025a 0xf409680a30222) (w 0x2dd201ec035001e 0x29b21c7c5ff0aba 0x54c2504397814e 0x109460384088893)) (q (w 0x291434487c888bb 0x29c23fc0910d3a 0x28cc096845d1906 0x2bc408a85ff0b9e) (w 0x744222800f007a 0x88c6f8448b806a 0x229c43f886d1a42 0x9cc2458d51049a))) (q (q (w 0x113c34f8a410c22 0x2bc4096845d1906 0x173c519811503a2 0x111401e800f0bfe) (w 0x73c186445d806a 0x2e215800a839f 0x365a0d3c5c9034d 0x28c638430d83a2)) (q (w 0x150e1538c568a47 0x2f5a30cc43f14e5 0x110c3ff4643913a 0xd4621e83508cb3) (w 0xdda330c43b100d 0x10d41d54377885a 0x19a614f87d48757 0x1f62336c29f165d)))) (q (q (q (w 0x16742ad467b8b3a 0x1a0614e89628ab7 0x29ba19dc1650675 0x130402246a58c0a) (w 0x1ace3038c54808b 0x115235cc29f16e1 0x141c68746bf9486 0x1b6e6618a208d9f)) (q (w 0x29622cdc59b0d85 0x321c25446c3854a 0xdbe09b836e8e13 0x3282218c43117a9) (w 0x182c1ed47178b3a 0x1c8630288dc87b7 0x2d721b0c42d06c1 0x10b4344442f885e))) (q (q (w 0xffe21683fe8d13 0x74a395ca2d18a1 0x28b46ef41d388da 0x19f621b867c8e6b) (w 0x3b2037c11d00dd 0x181437540ed8866 0x2ce30080b28dd7 0x2c92153c2a70d01)) (q (w 0x10d463445858b0a 0x1b0e14e86c28d03 0xe0a3a9c1651c51 0x10cc38b438382ca) (w 0x1c5e3018a028867 0x1c823aeccc31ba1 0x46c1b0442d885a 0x46e08d83fe86c3))))) (q (q (q (q (w 0x2cea1ffc42b0dd5 0x1c942124435886a 0x1f1404886888dd7 0x27c45198bc701e2) (w 0x11141348271021a 0x320c14282150b9e 0x2bc470385ff0dd6 0x3c0e88445006a)) (q (w 0x1a2601e845d04e6 0x1a2405182690219 0xd401e85ff08ba 0x33644ad445d801e) (w 0x1a7435780070d96 0x9bc02f89388d13 0x122c6fd82c48e43 0x10445ef448b807a))) (q (q (w 0x1fa45e38cf30536 0x22dc14282710422 0x2bc4375845d04e6 0xf424581d1001e) (w 0x2e2c1d9847e88bb 0x1a92245c0a70a46 0x1fa4691829b09e2 0x552352c8a110fa)) (q (w 0x17c0894725814e 0x17741b98d288227 0x1c82240c4810bb6 0x12020daca85036a) (w 0x113c0b986a1135e 0x1c862228a331906 0x12c45fe81651a25 0x4b409881150e42)))) (q (q (q (w 0x3c01a845d15e2 0xb142e785cd03a2 0x5ec352477f807a 0x17341398271193e) (w 0x320c22786a1135e 0x28cc578812d022a 0x122a3dac4450b9e 0x173c51981150202)) (q (w 0x1114007803d15e2 0x32a46168035058a 0x3c22e812d0f6a 0x111401a803d058a) (w 0x9b4126448b8efe 0xd4162848b01fe 0x320c23f426d807a 0x36c43042c58146))) (q (q (w 0x1c84198800501b7 0x320c17a86a1135e 0x11fe222845d006a 0x5ce22e848102e5) (w 0x5cc1988cc501b5 0x117417a86a1135e 0x3c08884451466 0xec44ac40db806a)) (q (w 0xea405e80130d96 0x11fc051811101b6 0x2f61368035001e 0x36e06e81b5021d) (w 0x4446b980130db9 0x36c05e89f10146 0xf401a800f03a2 0x9c466e40bd84da)))))) (q (q (q (q (q (w 0xa120b9c28512f6 0x5cc05e84b108e2 0x9b422e803d03a2 0x1114162810c817b) (w 0x15b458f41b580aa 0x1aa44ad869d09e2 0x184402a86cb0dda 0x148c09286ae858b)) (q (w 0xb1217ac055021a 0x36e22280db1466 0x9a417a8a330369 0x36e22280db0b9e) (w 0x2ff40dac16f0661 0x36c14282710362 0x3c0e880bd04e6 0x9b422e803d006a))) (q (q (w 0x2f601e800f180e 0x6c392893904dd 0x374542810f021a 0x3c57880bc81b7) (w 0x173c06d403d807a 0x36e144803c817b 0x247c25c833519ad 0x205a134cad711ee)) (q (w 0x1f145e3829b196e 0x371c3c1426d81e2 0x36cc441426f8f0e 0x9bc2018881110e) (w 0xa2655586b084df 0x2744162c61104d1 0x7cc277826e85eb 0x23dc20586c1064e)))) (q (q (q (w 0x320c3088ad71622 0x7ce23c8b09088a 0x21d4438821f10dd 0x8c412480910746) (w 0xfcc1aa853b0326 0x268451e86c1064e 0x260458888f707f6 0x2c240f985c115ae)) (q (w 0xbd423c82830c22 0x11140968c8304f6 0x36c08a80350262 0x9b20f9c00f007a) (w 0x36c00781f313a2 0xd40968c83022a 0xf413e827b088a 0x7cc182803c83e7))) (q (q (w 0x8c4379815c83e7 0x2b5c2e083fb1336 0x87e3088165058a 0x27ba137c9d104d1) (w 0x36c01a81f301fe 0x45413d826c83e7 0xd4222812d1906 0x7cc01e827d01b6)) (q (w 0x7ce01e800f13a2 0x36c162820f04d9 0x7cc13e827b050a 0x38c086426d807a) (w 0x11141368c830146 0xd40f980db001e 0x29c4cd815c84db 0x83c56b821f07f6))))) (q (q (q (q (w 0xd406d8611001e 0x9b42e081f3050a 0x3042dd421f807a 0x228402d81a3021e) (w 0x3c10f897b102e 0x74406d8611006a 0xf40f9827d04f6 0x320c051874a80b7)) (q (w 0x92210fc2850752 0x6444f880a306fa 0x1912136c285041e 0x205c45080a30216) (w 0x87c02d826d15d2 0xa1413d827d03de 0xf401a800f088a 0x74406d81f30c22))) (q (q (w 0x16e01e800f1852 0x26b40608be7126d 0x22840d186450b76 0x9ec0f78211102e) (w 0x16c614827d050a 0xd4007861103e6 0xf4202dc0db007a 0x2bb40bc8589192a)) (q (w 0x5946fa850d1686 0x42e283812d088a 0x42c50f827d0369 0xd401e80db00b6) (w 0x16e01e827b03a2 0x14340c881b5143d 0x16c142827b04fa 0xf401a81d101b6)))) (q (q (q (w 0x1cbc2cc873e806b 0x3c3f0803480b7 0x4d45c64035807a 0x169c25785d881b7) (w 0x94c47389af0826 0x23c44c08b111ab2 0x226444a810b8ada 0x1f2c4d9886918fe)) (q (w 0x211c44b812d0eb2 0x224c09a80350ef6 0x34720dac135006a 0x14ac2bb857504aa) (w 0x7ce2d385ad0a4e 0x242c39185c710f5 0x9b6322862109e2 0x23a424e80250f99))) (q (q (w 0x2384136889108e6 0x187447381f30946 0x2bc44098d611302 0x74444988cf036a) (w 0x211c09887330ef6 0x26cc3e58759112e 0x2264434812d18fe 0x37fa0dac035026a)) (q (w 0x96a06dc03501b6 0x2ce42558223037a 0x104c2d385d914ce 0x1bfc1298621082a) (w 0x23c43228d590dde 0x223c06d88130f7a 0x1d64423877b03a2 0x22542b687cb025a))))))) (q (q (q (q (q (q (w 0x36e01a81351132 0x6f64ea8a57170d 0x1a1c67c80911859 0x21ec519835b037a) (w 0x223460385cf1122 0x226444a856d10d2 0xa2c52541bd8bfe 0x2cdc25182c583de)) (q (w 0x313c32286ef0b4e 0x22642b688910346 0x308c43d42f5806a 0x6f440982f50b96) (w 0x21a43bd80db0bfe 0x4d444c88950ada 0x31fc4d98897006a 0xd409a8869025a))) (q (q (w 0x1c3443d40db836a 0x204c0d185bb019a 0x36c57e8af11122 0xd409a89b30ef6) (w 0x33e406681be81b7 0x18844d089d110f6 0x204c0d186451302 0x1dec614889104ea)) (q (w 0x21a40968c7f1366 0x1f8401a813501b6 0x13c19540db81b6 0x6d60e88733119e) (w 0x2e5a0dec115026e 0xe94029805106be 0x26425680fb0746 0x31fc3ac8c4b0b4e)))) (q (q (q (w 0x1bbc3e58897108e 0x2684322891311de 0x193c48981bd1302 0x15b408a85fb0c8a) (w 0x3ea029c035112e 0x89c04886570c2a 0xd7c1118235049a 0x191448982cb0a9e)) (q (w 0x33e20dec981147a 0x17fc6a885cf0122 0x9cc0de846d111e 0x1f2c446884704b2) (w 0x268401a889510d2 0x89425541bf9302 0x153c27a84f706b2 0x15b42368c630596))) (q (q (w 0x260451e85fb0d8a 0x292c0f78b5e844b 0x223c24e828b02e2 0x6fc40981a3044a) (w 0x16ac37785a70946 0x211c4488479189e 0x22542b688690f96 0x1dea0dfc0351132)) (q (w 0x172c43d835b06d6 0x301c2ff8813044f 0x15b44348115037e 0x6fe01a8899112a) (w 0x28f404883911791 0x1ccc02789811456 0x4540df8c83026e 0x14c44988970ada))))) (q (q (q (q (w 0x21a43cf8899112a 0x14e01a80db0c22 0x1da20dfc0c70ef5 0x31042b6804f17ba) (w 0x2f8c3d4423594aa 0x1eba182c7630e76 0x2f72195c7a714ba 0x1c743a18359809e)) (q (w 0x1ce41ac876086d7 0x222c2e789d286fb 0x3241be8a5d1046 0xcac6ae836b018e) (w 0x1bfc4898235060a 0x102e30888ef0c8a 0x1d143d7810b0ed5 0x1d7a22ec78d0f2e))) (q (q (w 0x2042238c73706b2 0x31c239cc07184a 0x11746ae836b0192 0x102c3228913060a) (w 0xd643b2440b8c22 0x102c22ec7ab0e7a 0x104035440b8c22 0x25c049825304aa)) (q (w 0x6ac4788627015e 0x21cc02781f511de 0x1ddc3cd88750e5e 0x21e43e1886b107e) (w 0x102e308840b0eaa 0x1cfc3b3835910ed 0x11fe30883598f5a 0x2fe4637440b8816)))) (q (q (q (w 0x30406387570446 0x357449a8551033a 0x244c51e839103b2 0x19144c08a2b0c9e) (w 0x15b402781f50bf6 0x1d943b487630e36 0x7661db87430e8a 0x25c1968e0d0e25)) (q (w 0x19140d5806f1226 0xeec1e0804f03ea 0x1ddc3cd872f10e6 0x1d543e1886b107e) (w 0x184423f840b03b2 0x1e4c4f585fe80df 0x1e9450982250596 0x6ae3d387970f1a))) (q (q (w 0x2d7c04a809b1415 0xac452583a503de 0x127424d828b02e2 0x268423c87a70356) (w 0x63c251847d1302 0x1e5c47786ef0b4e 0x26e2d582530f5e 0x1e4c2e585470f39)) (q (w 0x1bfc04d8c070bfe 0x2754322862111de 0x1d143b587af1622 0xa340a781bc8137) (w 0x260451e82cb0a9e 0x7bc07981da829f 0x5c41588a4b074a 0x11c424e849b0516)))))) (q (q (q (q (q (w 0x193c23c837d08da 0x35744c089a10bf6 0x53c23986451226 0xdac6ae80c9018e) (w 0x16ac2d384a30136 0x191411a86ef1226 0x345c3af409b91de 0x28a444088b90f02)) (q (w 0x1bc308809a81e7 0x356204dc61108ba 0x18f433e8677082a 0x1d441da83ad1242) (w 0x1c6c02787470eb6 0x308c3ab414f876e 0x1d940a78768831f 0x26c1db87430e8a))) (q (q (w 0x314320409b8c22 0x104035871303e2 0x24c05786290c7a 0x24841298255012e) (w 0x21ac3e188f11456 0x1e6c397804f107e 0x19dc20a894e8083 0xeec1e087130186)) (q (w 0x10404b863d0dfe 0x13c515892111de 0x1ddc3cd88750e5e 0x21e43e1886b107e) (w 0x106308809b0eaa 0x14c09e813b06b2 0x14e06d81150c22 0x204c1aa8703034d)))) (q (q (q (w 0x31c1d185c716c6 0x2484184868d142e 0x320c3ac80990ef6 0x1e7c4d98869022a) (w 0x1ae01a805301b6 0x3e411780c71025 0x2484048863d049a 0x1dec02780939456)) (q (w 0x1e7c03581370e66 0x36c08a80351366 0x242c3ce406b80a6 0x25e2e485c70f26) (w 0x2c0c3d3409b93a6 0x1dac32286210136 0x171c3818b628137 0xd543988727034e))) (q (q (w 0x18f407d83a3009e 0x35f2057c9210d1a 0x1c6a061c091122e 0x2bc027873f076e) (w 0x32406380c301f6 0x24841b5863d1aba 0x1ac09e813b0136 0x2be08a80db00a6)) (q (w 0x227a061c3b70ed1 0x28ac31e8091122e 0x2bc397804f1242 0x14c06d81150136) (w 0x274a04dc06b027a 0x18dc4b785690b92 0x2bf42cc884101f6 0x171c26e40af809e))))) (q (q (q (q (w 0x18dc4b789d30b92 0x2d4c44f40c595fa 0x16c02780af018a 0x4f409d809b1382) (w 0x36c08a805300d6 0x7bc65684a880a7 0x36c01a8cc880b7 0x1e4c6bc8e1480d7)) (q (w 0x1ac2e085c30f3a 0x30a406d80530f4e 0x106c49e406b80a6 0x31c13a88128137) (w 0x3e4062c77b015f 0x53e490863d022a 0x1d643bd80af159d 0x53c0278733026e))) (q (q (w 0xd443489210c7a 0x9d402940af822a 0x35f40958726829f 0x35741b581a7818e) (w 0x6ae490863d113e 0x2bc09e813b029e 0x1ac02980db022a 0x4540df80f880d7)) (q (w 0x3572057c9210c7a 0x24841b5863d034e 0x26cc324861081b7 0x14e01a805300d6) (w 0x233c251890d0a4d 0x1bac44984b109e2 0xd444881d11132 0x2e64204889280d7)))) (q (q (q (w 0x1b7c59b8223119e 0x1ac40981a30c8a 0x7440298131025a 0x204a035c0351122) (w 0x13c44980af0dd6 0x4540e88733036a 0x248431e85fb0c9e 0x275c409414f806a)) (q (w 0x2645678aef142e 0x53c09b87590ef6 0x1ac3cf89210c7a 0xd44348053022a) (w 0xd6c202876e80d7 0x172c43d8a33029f 0x204c44a877b0bfe 0x21a40358035180e))) (q (q (w 0x68c316406b806a 0x224464088130a1a 0x141c44988cf04f6 0xd40e8805300d6) (w 0xc220d3c06b1852 0x1e7c3ac8099018a 0x1ac0d38131026e 0x1ae01a8869022a)) (q (w 0x224c11180391731 0x1dec0e8826d0dbe 0x4b401a88131132 0x1e7c02780ae818b) (w 0x1ccc57e8891018a 0x14c0358af11026 0x26457740c5806a 0x1e7c3ac877b034f))))))))) (q (q (q (q (q (q (q (q (w 0x18f40628131026e 0x45457888131242 0x1f8401a806b10d2 0x171c519406b80d6) (w 0x2cdc38585ff151a 0x4b401c8893119e 0x2bf444881a30262 0x22640e88af11026)) (q (w 0x31c28b80f88073 0x454399804f0ef6 0x2bc44098afd1122 0x1d6438c877a818b) (w 0xe43cf80c5026e 0x204c57e88910346 0x225444787e115e2 0x21a4035859d0b3e))) (q (q (w 0x2c9a01cc053006a 0x64c5b9406b87f6 0x10942588bfd02ca 0x16a062c05303a2) (w 0x68c6318b3709de 0x48202dc7a71426 0x6f65b481b5848a 0x151c3ce8c2500b5)) (q (w 0x1b1434c86210dfe 0x1eac3c987a50ed6 0x248432288ef0f5e 0x45406280db0bf6) (w 0x4d4029895f027a 0x128c6e4405b8072 0x1ebc25884a90f52 0x27ac1d48bcc818b)))) (q (q (q (w 0x9cc2ff8bf51aa2 0x187451687a7018a 0x301c490868d0bf6 0x7d44eb8730837f) (w 0x7c64eb888a83b3 0xc1425181d91b91 0x24449341d98962 0x2fd46a883a908c2)) (q (w 0x3240f881d904e6 0x6fc1b5837d1aba 0x17ec490861d0c7a 0x4f45168115180e) (w 0xe409a805312be 0x12d416241bf80b6 0x1e9c0d180c5166e 0x1bfc2a3879d184a))) (q (q (w 0x1dac30e86990c42 0x23bc3d787ab0f26 0x36c2fd89210c8a 0x4f408a805b037e) (w 0xe409a805312be 0x24d44eb886680b7 0x13c490863d113e 0x16c3bb879b0e5e)) (q (w 0xe409a813d022a 0x5e203801680b7 0x274a062cc8100b5 0x2a043c940db8b86) (w 0x5c40d584a90f4e 0x45461480c50a1a 0x141c13d813512be 0x16c01c813d00a6))))) (q (q (q (q (w 0x1e9c04b85fe80b7 0x19140d586210ed6 0xe7409e811515fa 0xe44af813500b6) (w 0x31c00b405b80a6 0x31614a8560812f 0x6ae3cd859d0f55 0x7d407d86350a4d)) (q (w 0x230c04c804f09e2 0x1d94465873d117a 0x23b436c41bf8b3a 0x13c27881f50a4e) (w 0x21e4397887110e6 0x6fe25884a3037e 0x301c0df8e090095 0x257c09e811503a2))) (q (q (w 0xcec01c81350356 0x766029805b1bde 0x12d43698d1b19dd 0x4f408a8479037e) (w 0x6ac6f7805312be 0x6fe01c813500b6 0x1cf440f8097110d 0x5c43340979196)) (q (w 0x21e4397880f1a96 0x17fc2e580970b3a 0x14c2d081d9037e 0x16c0d58d6b027a) (w 0x286a00bc039026a 0x230c04c804f03ea 0x25e2ce87650e7a 0x13c0fa81a304c9)))) (q (q (q (w 0x21c4439880f1a96 0x14340b880970e5e 0x141c614827b01b6 0x4f408a81ab002e) (w 0xe409a805312be 0x375c293401780b6 0x13c459b86d90e16 0x25e0d187a90952)) (q (w 0x143c61b85831939 0x1e9c04b8c5f19be 0x1e4c2cf87a515fa 0x28b43cd87990f5e) (w 0x146a04bc95f073a 0x6fe39b88191452 0x7664078d4b0a35 0x13640df859f0e5e))) (q (q (w 0x331451c41bf879e 0x93c54d83270152 0x286c31d81710c3a 0x208c393804f01f6) (w 0x7c61ce8d7d1036 0x31c31e84cf0e85 0x68c49b82650ca2 0x1c7438c871a844b)) (q (w 0x8960d18225009e 0x5c44b7899d0495 0x13c5778a1b0c6e 0x1e0c39c8099018e) (w 0x112c0f882250ec2 0x7d439c41f1873a 0x97c112c1a30dd2 0x2cd46ae863712de)))))) (q (q (q (q (q (w 0x7c61ce81f10e12 0x1cbc43881d910e5 0x6fe1ce81bf03e2 0x76610581cd1959) (w 0x74459c822d156a 0x155c02541f18b42 0x299c0f885ff19be 0x7441ce8115037e)) (q (w 0x16c09e809715fa 0xe44af8135002e 0x5e00b87e100a6 0x33e40488a6d0f99) (w 0x87c47586ef134e 0xe64498897017a 0xe462582fd1905 0x225c44a88990ada))) (q (q (w 0x212419840399126 0x74400b8039111e 0x37d44bd4039806a 0x16e02a87cc80a7) (w 0x25e4b082731689 0x22642b6822705e9 0x17fc01a80971026 0xe404b82fd1906)) (q (w 0x225c434889500b6 0xe63088017006a 0xf4a02dc1730bfd 0x16a0b9c4690c7e) (w 0x25ea02dc01703a2 0x5c14281bf8512 0x1d0a02dc1d100b6 0x15b41db8c6f031e)))) (q (q (q (w 0x7c62a38884831f 0x219c3bb84071ab1 0xa1210fc87910ee 0x28c4d5812f00e2) (w 0x89e066878a80e3 0x8d640884070ee1 0x1c5c30e88530165 0x53c41040b39ac2)) (q (w 0x5ca0a7c8891a56 0x1aba136cc47068a 0x31dc0a482870216 0x1d2436586a912b6) (w 0x154308869d12b2 0x5c01c805b00e2 0x2440608a8680ab 0x269c3488d3f07be))) (q (q (w 0x101c1ad8c310dfe 0x356c67980f10f8a 0x9c414d8bc70fd2 0x4c038802e80b7) (w 0x28c15389ab025e 0x2f402d401392c2 0x16e009896104e6 0x1c66ac83fb0fc9)) (q (w 0x233205ec7e919e6 0x250a097c789029e 0x5ca0a4c0a7198a 0xa740b0414f8686) (w 0x582143c34302e6 0xa2623283d30542 0x5240e382870501 0x15402d8013050a))))) (q (q (q (q (w 0x2ee201cc0170072 0x320c3ac80991b26 0x225c43488950f3e 0x6e44788cd480ab) (w 0x1eb408e847e80b7 0x222a143c73f0ece 0x1d5a146c7af15a2 0xb163ce8731023a)) (q (w 0x21d43d58b770f0d 0x47438e42f58eca 0x101c3b5874305fb 0x1bc16282f51ab2) (w 0x248431e828d050e 0x2ddc14d406f8c22 0x303c0788d5b0f8a 0x9cc138806f1616))) (q (q (w 0xd402a89210c7a 0xa1e01c8611002e 0x225444c8a331ab1 0x3b449a42c5912e) (w 0x1d04445878b009e 0x1dd2076cc310f5e 0x107c19b8845080e 0x18f41d480ed078a)) (q (w 0x268458889d51242 0x3b647786ff1302 0xc1602781191269 0x1ebc3a0888b0f16) (w 0x219c2038776865b 0x35641fd846701da 0x3b6490863d065a 0x1cf444383050f0d)))) (q (q (q (w 0x23d43d643058f56 0x3b443b87891112 0x59c1c3832d060a 0x18f458889d512f6) (w 0x74416286111242 0xd401c8017050e 0x1fa447a87c481db 0xdbc69880f1178e)) (q (w 0x2c444ea80ed1616 0xa1c13882730c22 0x152076c0170072 0x1be01c803500de) (w 0x221a143c2090509 0x9b403742f585ea 0xd401c8055002e 0xa140e881be80ab))) (q (q (w 0x6fe076801700df 0x101c2328ad50ee9 0x1dba136cd5907f6 0x208c3c58dbf07f6) (w 0x9b61ad826d10ca 0x21146ac83fb1b7d 0xa040b6826d1116 0x87c0978b1113aa)) (q (w 0x71c1628611037e 0x3b402a8017050a 0xf145a641bf806a 0x14c4bd83870796) (w 0xb9a029c85d114e 0x13e411486550ce2 0x1ab42ee83e10112 0x2f1c3c383fb0466))))))) (q (q (q (q (q (q (w 0x22f40298b0b1b7e 0x16ec5ab81a30342 0x232c461888701ae 0x229c42e87ab103e) (w 0xa140e382c5037e 0x3b400b803503a2 0x275447786ff00aa 0x14e30880391622)) (q (w 0x1e2a02acaf30e89 0x1e12044c7af022e 0x14a076c7a9022e 0x9c467941bf93ae) (w 0x9c45e3421f84e6 0x241c5ff422984e6 0x3564430426d88ce 0x9b41fd87eb10ca))) (q (q (w 0x59c1c383cb078a 0x1d64085877a84db 0x22644498c8305cf 0xd442388970f96) (w 0x6fc03743058c22 0xfec330406f802e 0x22457743599ab2 0x1da441180990f16)) (q (w 0x18f41ac87af10f2 0x6fc18286111242 0x2bba044c06f0072 0x2643c48305822e) (w 0x21dc3b388210f5a 0x1844490863d0112 0x1e1a044c039037e 0x1eac40f8099060a)))) (q (q (q (w 0x18f4044876510ea 0xe40df86111242 0x67417784ea8113 0x172c3bd80c70b76) (w 0x176427784f11122 0x1e7c44988130ada 0x23bc37f80351132 0x64464f826c86b3)) (q (w 0xa140e3821b1556 0xa5406f83f084db 0x25dc0b68dbf120e 0xfec2338465078a) (w 0x11a21b5c6ff1862 0x105c20c834b15d6 0x22bc432834b9b7e 0x7441ac826d06d6))) (q (q (w 0x6fc30888ef00a6 0x5c04482850072 0x21841a5826c837f 0x7440df88971156) (w 0x2240298017006a 0x21741a5806e837f 0x2240df88a7112a 0x14e0298017006a)) (q (w 0x248431e83050ef5 0x25c3ac88130132 0x1be30888690f3e 0x1c7c3b581230081) (w 0xbf2044c0390e8a 0xe40208055022e 0x10602982150112 0x1cfc04c811d0255))))) (q (q (q (q (w 0x10443b87670f5a 0x184401a806f042a 0xa1400b803900a6 0x4645774041802e) (w 0x1dec048863d00df 0x35c440982fb1242 0x25843cf80970e66 0x22614281c715b6)) (q (w 0x25e13880bd178d 0xfec23283c517b1 0x1e643d787ab1ab2 0x1fac5ec40bd8f46) (w 0x1e1a095c865065a 0x1c440f873d00de 0xbc05f83c50256 0x90c17d8091014a))) (q (q (w 0xa9c56d828102da 0x71c04b89210c7a 0x22405e8961050a 0x14c02080350c22) (w 0x28aa017c0170072 0x13c3c480910232 0x1eb4679873f05f6 0x2b6c14281c7005e)) (q (w 0x258401c86110082 0x35c2017c053002e 0xe60e382710362 0x1dec2a38c2510f5) (w 0x68c44888131132 0x1bfc4b789d5166e 0x204c4778b110c8a 0x21a444a859d0072)))) (q (q (q (w 0xbc14281ef006a 0x2ad46b24039802e 0x168413881b102de 0x3552020c1c7145a) (w 0x12a029c165032e 0x103418e404b92be 0x16cc0c184990096 0x8f412289fd1672)) (q (w 0x74401c897b0502 0xa140298041038e 0x16ca01cc02f002e 0x11611e8245008a) (w 0x1146aa84b5143d 0xa1402080530072 0xbe00b81d1005e 0xa1401a86b11ae1))) (q (q (w 0x17c45d185288073 0x9d4194404589de 0x12e00b802f04f6 0x170420d8bbb08c9) (w 0x22842df8bba80a7 0x16ec1fd81a308ca 0x3c41ad80cd0ede 0x1b344ea804500a6)) (q (w 0x21f414d88ef1622 0x12c6e28817178e 0x9d413e81ef0072 0x5c017827b050a) (w 0x106c4a540398c22 0x30406680f10b82 0xa6c45081a30b76 0x5bc13a8c29102e)))))) (q (q (q (q (q (w 0xe413e89611ae2 0xbc13d80350c22 0x6440684039802e 0xa1413a827d0a1a) (w 0xbc13d8039145a 0x3542ff402f802e 0x2bc40e38a648073 0x8d45bd4045805e)) (q (w 0x2bc4411881b0e1a 0xc9c190404b805e 0x176c17085750166 0x12420380cd07c2) (w 0x5c438681db1106 0x228411989fd0f06 0x5345348dd90346 0x1bfc4ea864f166e))) (q (q (w 0x23bc58885fb0c8a 0x2bc402281ef0096 0x11601781c703a2 0x11440e86e91b1d) (w 0x1160178af103de 0x24c40c880390495 0x29a40d181748073 0x1374332864f03ae)) (q (w 0x293c4fe81710e1a 0x1144df80390097 0xbc57881c703de 0xa140178afd03a2) (w 0x23840dc4039802e 0xc22022c93118fa 0x4c3c981190192 0x2442a18811029e)))) (q (q (q (w 0x93459c87710e1a 0x85440b8727045a 0x204c4df8285038e 0x25845788afd006a) (w 0x7440178039002e 0x17741ae8bae8027 0x101c026876f1542 0x1c340b8888303b6)) (q (w 0x228439c89fd0f06 0x37640d181a110e2 0x27543278b37029a 0x2c442fd86450dfe) (w 0x71c0f7802f11de 0x8540258017050a 0x2bf414281ef038e 0xe400b896115e2))) (q (q (w 0x4e00981d1005e 0x5e43883b70ec1 0x4e01787e10025 0x267a017c41b08cd) (w 0x16f424482ad0136 0x12e0ff800c8073 0x594613817716e5 0x3314054404d8026)) (q (w 0x92c127826303ca 0x4d4140800d02ee 0x58c0b2804d1a8e 0x23aa025c0130096) (w 0x1a22026c6b30da2 0x1f344ac86cb0762 0x1be52688ea80a7 0x2ec2038c0c91711))))) (q (q (q (q (w 0x21cc438886f09e2 0x22667d887910ea 0x1b5a04bc177138d 0x22fc39f842f066a) (w 0x225c43b88cd118a 0x13c42b6804c8137 0x224c448888f009b 0x2f42059c899112a)) (q (w 0xdc444740bd8302 0x35644c88951126 0x4ae40783b11025 0x21ec4098c1b0ef5) (w 0xdb444c8869112a 0x6000876c829b 0x53e43983b70ec5 0x16e0dc805b174d))) (q (q (w 0x5d643783b70ebd 0x686146856d05e9 0x207440c83b70099 0x1d344078823103e) (w 0x31c567404d9036 0x33ec3d787690363 0x6fe3598c4b09e2 0x312c0df83731181)) (q (w 0x6fe6ea853d0d66 0x1acc27880c310f1 0x30e0df801702ea 0x1d8c5db8acf0f51) (w 0x18f406181bf90e6 0x248436686ef0dfe 0x2042026c04d11de 0x1bbc4d383ef0ab2)))) (q (q (q (w 0x35f41db856d11d6 0x208c40f881d1032 0x11dc410874d101e 0x18f42ac81a08187) (w 0x68623b8c4b1242 0x1e94437855901e5 0x3ce23b81a1116a 0x27544d7855903e1)) (q (w 0x1e145d2863712de 0x1cec3b18bb70f52 0x3cc46188c710e6 0x30c43b440f388ee) (w 0xedc4a741e58eca 0xc9c23183fb03ca 0x23bc36686ff0a56 0x7961d48611094a))) (q (q (w 0x18440798175029e 0x31c49140f38186 0x21dc3b387ad0f12 0x22541738892829f) (w 0xdb442387cb1132 0x225a0f8cc830c22 0x4c464181f1057e 0x33a11ac115025a)) (q (w 0x1fa443e84110762 0x35c414d87c51a46 0x33e308827104e6 0x208a136ce1f1129) (w 0x15b452a87690362 0x9b66ea8c4b04da 0x9b4146c2c91125 0x18f43778c831ba6)))))))) (q (q (q (q (q (w 0x23bc37f853d1242 0x13c4629426d8c22 0x225444988910ada 0x9b409b836d1132) (w 0x45430888ef0dfe 0x35c415c8d5a84db 0x8d4067826c854f 0x225c5e28700819f)) (q (w 0x231445f84f1119a 0x33e30880cf119a 0x173413981ad0a29 0x5362ac814c835b) (w 0x1d6211ac477022a 0x211c3e588950216 0x69c3b4426d9626 0x18f46ea826d0f5e))) (q (q (w 0x9b647789210dde 0x1e142088037089d 0x215c46387630f52 0x30c13688930fb6) (w 0x374c11a80670262 0xde08a86111906 0x45401b81370299 0x1564097403788ee)) (q (w 0x4be30888771192 0x11dc06781ad006e 0x17fc4fe8c9e806f 0x309c01b80cf8302) (w 0x361201bc04b0026 0x176438288e711d6 0x21f46ad84f1076e 0x22843e28d230fd2)))) (q (q (q (w 0x1ba11ac27104e6 0x20642788c6f0ada 0x203c411881f103a 0x69c696406f9036) (w 0x7dc309865b04ae 0x62c67d8c410472 0x16c625847d1baa 0x248431e88ef0dde)) (q (w 0x260454e84a511aa 0xe5459f405b8c22 0x1d143b28aef08da 0x21e20c5c3b70e86) (w 0x5c0c58cfb14ba 0x2a7447786ff00b6 0x1844490863d1302 0x1ea40d387848317))) (q (q (w 0x62c439826d8ec6 0x248437f863d0a7a 0x8d4026806f11de 0x1df4410404d8c22) (w 0x1d9c3d68099043e 0x184402688770f12 0x9cc0d68b6c809b 0x42c3af406f84e2)) (q (w 0x1f4c42788b9116a 0x23bc3778dd500b6 0x15640c7405b8c22 0x62e1db87650ed2) (w 0x94c1dd83c109f5 0x1d542ec85a903f2 0x234c67d88790e5e 0x5d4252818b11aa))))) (q (w 0x1bbc37f8a9d00b6 0x11dc30888ef1302 0x1564442405b8186 0x1d8c3d487851a32) (w 0x16c46188c710e6 0x30c0a7847701e6 0x184423b804d00de 0xb7)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,163425616528745694349412614150),(1,1026919682631073927),(3,9664774160),(5,123160269013145),(6,11677712430),(7,1004373092158128175),(9,9150584965788676636719),(11,1053925883809448025),(12,8486475161390424465556),(21,864774697848676383),(22,7822338328240803946633),(23,9335065933273680707744),(26,869265103337013295),(27,41875712504042078439177242371641311326),(28,1139544311757291745),(29,156544844363359427010355186348799643697158),(30,9298028278252951027759),(32,1135044008248565937),(34,41210733378184313448122726353340186680),(37,5111781311527909805792497020960862),(38,188591443229077926092578198835304598398696473487982624),(41,76171477310776462734835806),(42,711652313672196120),(45,12656157515223911342940590529562319361197836073047458964684832),(53,1013431976445321297),(56,849255280063983366013995630606),(59,7711639835105849180297),(63,4868293345967603203088656224075916),(64,8929061900173704495238),(65,2596440612436604687426136234516505),(66,122058811113631),(68,5111766455643418359890296212996138),(69,85837127803393394184757267),(73,40379843948666354524562303686606561294),(75,1058448728581857449),(77,343045836792533032083087219265275456520224),(79,15571148935),(80,999886538719502471),(86,711652313672720417),(87,4543658406600604159079476084596750),(88,1135041812513890484),(89,41875590804630883204653652141763395632),(91,75264524628593670654361794),(92,1139547611231699162),(94,9150666051479267565736),(98,1126034063570518211),(101,1121528814205796553),(103,133056410927279),(104,1026919682631073959),(105,105559626588251),(106,5111766455643270758912258804007000),(108,1338782645162543749576811622776838),(109,16980385979),(112,9335174030110903369933),(118,1080950779503976473),(119,105559626096671),(120,981883686357368922),(131,107213055254623),(133,1427417853996387395630465789959133994634420249),(137,999886538786652295),(141,38689205305889981880049678),(144,76171514204273412018749620),(149,1008908579233275962),(151,41875712504042078845023622541255573598),(162,940910601333672807052981657697),(164,123708011438215),(165,2089335797133173826439968242941962),(166,23021349504840866149099094210148545673715522453536),(168,76473745596113478644990146),(169,13020487814),(170,13020520582),(171,138005152481459),(172,1859718),(173,14905419600110310195234),(174,13020504198),(175,13020536966),(176,13020602502),(183,107214464712872),(185,74961702850853658038632600),(186,1035911485299933273),(190,8707921672963121168558),(194,1035923583082487942),(196,1427416492866838577283415079489927483971092512),(198,139104932921525),(202,1135044561695826115),(208,188590895143656375492040397635592642495809653989687384),(211,708130115437997659825648148505),(212,837765749569536142),(213,133051511136286),(214,76171182131347188790812847),(215,12654997923100174729266),(216,86441406101644783734988825),(217,128655344107691),(218,76171514217785311083937978),(219,126455985324200),(220,38690090871215908245405752),(221,1094498417932353582),(222,41875732786451682312235634396243706042),(223,86447051377357768887238688),(224,1026919682966642856),(226,130307631472813),(231,1941645),(233,309521584070648513799190732847),(236,8892199933374648008856),(242,23021416409797058978898774408523743941149164511280),(248,2810231495336859307107961251838309595899215904),(249,281390219170923247352733849943014879452916979635265553),(265,136905372278929),(268,28413151371721600143802394),(270,1080969475564880016),(271,1116998823010697336),(274,594281947880267333963476230187),(275,1134975281925677083),(276,1089977225246474354),(280,133053390684339),(285,5111761474865130333454267490959392),(287,14228545685),(306,232747236229669978938445873166),(308,4868318090259581731634804914061344),(310,5801363405621412913211966702968864),(311,42041703694691744376597575285472952352),(323,106114483224721),(324,5030594721826793143086416338813062),(325,132506721984685),(326,5111761499043646725755097322291232),(327,86446239306232926069579798),(332,9224430507026720178350),(333,98967590600732),(339,20463498550381563746826553383056844928965276860447),(345,105559223427099),(347,1080987064529297504),(348,36888673323643852077754561260131967001),(353,69520909383212929630978182),(354,76171477310776467700580446),(357,38689980181750314315792466),(358,75566534722570091492491406),(361,8486398587000606474374),(363,16711819465),(364,941344690761965702),(367,1049431081818857606),(369,1035937327380496551),(374,9187505493132019638466),(376,128657491853515),(377,14056963983500848717912),(379,1139516271391834280),(381,815239503753166992),(388,38689980082625488284237846),(390,1080969473349263407),(405,940910600817312596175065325598),(408,15503736991),(413,1135044011537260713),(422,8892357587952331268290),(423,96768768532615),(424,1085491220019667089),(425,1080987070167130256),(432,38689205305894379926560790),(433,9298140900131283918875),(435,14631469267),(436,16242082003),(438,41875590804629671105561711270385401888),(442,8191264175024191053905),(443,12765583798204147130397),(445,16242155731),(449,1139547610426065065),(452,76171477058517705842638879),(454,139104932790453),(455,8966158073394569011335),(459,10738720903),(464,126459206115447),(469,12765628834200420605963),(471,136905507012789),(476,1121529913449103539),(478,9335174031211019157671),(491,299616249518986732073845473305),(492,1139536614840328410),(493,279805884528897659532103385105),(502,123705863954527),(503,12618090910408166268950),(510,133056142196905),(511,86749615040269793532543008),(519,123314123386407213708361757),(526,9335079443522806939842),(527,1026944424327389378),(534,563014832392773723),(536,316941969902744220258676195350),(537,34760233285634986286137366),(538,4929100956766594824765854548615199),(547,83569393999900),(548,1040455772025667718),(550,319417849944453044246726025241),(554,1835103),(567,1876102),(570,16712007861),(571,16242229475),(572,16242262243),(573,15705358563),(574,13872528070710259392600),(582,1139547058119966840),(585,12618090910408166268998),(586,8634076145473805664398),(595,1139547611231781084),(596,8855148803289835233310),(597,2454431560583041301546289728946210),(601,111225898316026437949849648),(603,9298244509318174605513),(604,1080943081916342300),(611,1080992019110232232),(612,1117020816129196200),(613,1117024664621220008),(616,63145347830456800377844449370605707290),(628,1062978720112394410),(633,284753715345052483775252078606),(640,9224457533572756496557),(641,1414180314733166621),(643,139104932995265),(646,133053390684326),(648,1080994218401956012),(649,15436013596),(650,76171551088751611135492266),(651,1292591920887226394),(657,10671546392),(658,621521164393531007597332906014),(670,7707939644316302170567715534610534),(672,37783322706010695080042525),(673,9298244509318174744777),(675,63145348290971402350547985950191345693),(676,194067762069530),(684,9298249016216605442267),(685,34760011924705551143452694),(689,9224471048770289459378),(690,75566866745944070878543968),(692,94909827478753528142299183),(695,1026942225639629000),(700,4427745561524495081490),(701,138554572284001),(702,16980467937),(706,76473524289237686672859340),(707,38689980082658477660061722),(711,626472923923402159352547131552),(712,1135041812513849524),(713,9298244509318241714379),(717,287236849716500806075570077743),(722,8356830649921149799590268708257872),(733,4722897959306681204762),(751,8458074324795364707299697092943898),(755,1139548710609158337),(757,9335174027911947329752),(764,111829918476951087208980562),(765,233105055989854),(774,9335137990867651600585),(775,1035949973643051142),(776,16644980855),(779,15089733908562725388294),(780,129207314727054),(781,5111781311226121239412233716981960),(782,3481969),(783,38689980096170376120893472),(784,3547451),(785,309521584181337977193560203314),(786,316949224417041257691215495224),(789,3547409),(791,3416349),(792,75264524628587072376348825),(793,3547421),(798,3514655),(799,1013431976244936864),(801,8486371567602402451558),(802,237503102500958),(803,139104933011672),(805,1116966381377232983),(807,3481903),(809,316946806048744545341571121166),(812,114362498277535),(814,3350841),(815,3383611),(816,123709823656081),(817,132505111232617),(820,126458535739597),(821,1482775),(822,1058472371169132749),(823,61149599567608196705190767746540240912),(825,14942313105852063088706),(826,129207382008018),(827,15052993570294320398402),(828,76473745663672971955609752),(829,34760011924706101771681818),(831,15436136550),(832,86441553675605619815735313),(833,122059079401547),(834,136904701575337),(836,623996742129520489253544116312),(838,3514711),(840,3383643),(841,2842911),(844,3514715),(846,16241442930),(849,129207314808974),(850,63143441581095032537004068146655854689),(851,11946672280),(852,16107225200),(854,12765709898993713274909),(855,1097756),(857,13577348635934797389872),(858,36574286196931022469922886),(859,35063091988392191936053318),(860,126458938482893),(861,38689980127700521717579814),(862,14631510227),(863,869282149324021846),(864,3416427),(865,9187564041576979701936),(866,3481963),(867,2974049),(869,16644096120),(871,1121529364297031849),(873,1121528813870399686),(874,1139548160517701813),(877,9150670557827942449320),(879,38689980141206370179760175),(883,626472924218563573681246240962),(884,8855491099955487432747),(886,15704572010),(888,999887088878010513),(890,11946827945),(892,132506252443864),(893,37783285803524145908793424),(894,136355079839911),(899,138555109933185),(900,72542412077321079686029339),(902,16309272795),(903,127007552954503),(904,41377109994087748048263459373711950018),(906,27808651491856696322809878),(908,3209999204295301636121),(917,76171514204273412018700455),(918,1630397080600928354),(922,76171514204273412018692263),(937,1139547609419432105),(942,8892326058356624605360),(951,104575551798932480008347677),(958,316948316836989597764506853398),(967,10604298270),(968,138553499058305),(984,1589426),(985,1458311),(987,12483346490),(989,1085489569477017735),(991,15503999111),(992,1126033512673779925),(994,98967590600790),(996,14630830170),(998,15033483360),(999,126458467901530),(1000,1661898639633449068),(1006,1414180314733232157),(1008,16980533470),(1012,1135006073687965820),(1013,68917073748282960992862402),(1015,1053944579131490446),(1018,8633913992795529773225),(1019,86871619936289),(1020,292180448849430005111681392654),(1021,616566986015765833424005963970),(1022,1139544862318485724),(1024,8634076145473738555534),(1026,292181355580764792915323568154),(1035,837768498281513018),(1061,1026919683100868776),(1064,15532703509397612847192),(1069,61356379956211997005307926),(1086,1080962878159519856),(1104,1053941280395296874),(1127,8264925050529462878257),(1128,864786795631353905),(1129,1612353544764842051),(1130,1612353544764842019),(1131,1026942225639678146),(1132,122059348320398),(1133,106114684543121),(1135,3383583),(1136,9150621011627119288416),(1139,3449209),(1141,13872496542763753201752),(1143,227057742037086),(1145,626468692683038006251968020667),(1147,38689980096170375852458016),(1149,8855473062466563088465),(1150,3481959),(1151,38689869460746878073749542),(1152,132506990543021),(1153,1085489020191482032),(1154,1121530463808970968),(1156,68916963049800270660255886),(1159,38689980168233467851178032),(1160,1026937277300359313),(1161,3547423),(1162,1058448728514674830),(1164,11745304711),(1166,1661854653933240358),(1168,235304079245406),(1170,1292559484488859662),(1172,1458199),(1173,137454793089219),(1174,15436030071),(1175,1013397337400262751),(1176,16644882551),(1177,10551947470165694996494),(1178,10551947455322220896270),(1179,11142315338119512449038),(1180,13020586118),(1181,626472622171585122908373622984),(1182,9224471048769685373140),(1183,86871083065377),(1185,1013416029701980302),(1186,995401079087431770),(1187,1360178899908419598),(1188,136905372786861),(1190,127558852821167),(1192,2596457950851484390714305753579552),(1193,132506252411040),(1194,1121530463808848073),(1195,999895335282401434),(1196,1097814),(1197,16912531580),(1198,3514721),(1199,136904298733721),(1200,132504104542368),(1203,125356406571176),(1204,14631026783),(1205,316941969902793790644325449754),(1206,623997044361407791259610415304),(1207,3416379),(1208,2580767),(1209,13688060625574446301264),(1210,1572998),(1212,1135013221453168800),(1213,8855306445777454497936),(1214,8412728729038447321282),(1215,9335079445721628819616),(1216,230906032734302),(1217,9335079445720152416409),(1218,9335079445721964413122),(1219,139102919434394),(1220,13020479647),(1221,8892366582504718852230),(1222,14630969439),(1223,14630510679),(1224,132506252296390),(1225,123709286916288),(1226,138549069316191),(1227,10588949062300115591190),(1228,954875284611940486),(1229,1126021967399051459),(1231,139105000005852),(1232,3449175),(1234,2393557092557860841777692175187990),(1236,9224425981983864504474),(1238,3547439),(1239,3416445),(1240,1121529912374952103),(1241,136354475204704),(1242,869292040633401390),(1243,1040456871201611951),(1244,9298028306845622304814),(1245,96768768688287),(1250,9187505490381696663647),(1252,96217939001494),(1253,16241918071),(1254,9335169526511208620205),(1255,1094504467595583658),(1256,16980361435),(1257,2048225),(1258,3416411),(1259,14899962043),(1260,1053944579131293831),(1261,1134993976173994014),(1262,136352327803005),(1264,136352327802993),(1266,13020577926),(1267,1117015863494451230),(1268,136355549806721),(1270,136354475802753),(1272,83572548182049),(1273,95668115595310),(1274,67103057725954976705020038),(1275,126457260597382),(1276,15369224287),(1277,68917073707744515891708064),(1278,1482918),(1279,128657693294795),(1280,15503581334),(1282,127558852591791),(1283,13087522911),(1284,127005338452110),(1286,15503745190),(1287,136350046027871),(1288,11678040110),(1290,8634085096041432768608),(1291,1008926169741123611),(1292,76473450479740094625972418),(1293,232747236229651964539936358414),(1294,1085495067505434797),(1295,8929260061856380600488),(1297,114362766712991),(1298,106114617516174),(1299,16241320039),(1301,38689980082625488284205070),(1302,2040037),(1303,132505715417264),(1304,72543814318141199938093198),(1305,138553499271261),(1306,137454725709997),(1307,309521584070648513799190675530),(1308,1040453573673074823),(1309,1414189110826229786),(1310,3449203),(1311,11621980254972439969842),(1314,10671546454),(1316,5111781311226231937892171847663784),(1317,9298244509318241452204),(1320,69291080484382313807314078935471054874),(1323,3416435),(1325,128108541304966),(1326,14020102025498824941675),(1327,999913478230827143),(1328,96218677100679),(1329,11946606631),(1331,16912957609),(1332,9150639005139001606187),(1333,1085492868750647490),(1334,87971601760391),(1338,1139543212648317098),(1339,13651694061332678328370),(1340,11745468558),(1341,1094497869652377696),(1342,96218677321870),(1345,1085497268072218825),(1349,10671480878),(1350,1711436585461702748),(1351,12886204559),(1352,67103463612887336456732814),(1353,999913479774462087),(1355,2048095),(1356,10551947470165694996502),(1357,13577366650333239574576),(1358,3449191),(1359,8412584591307564245134),(1362,999913480042897543),(1363,74962293209726508034818248),(1364,9187505493132019597506),(1365,1080963428250927248),(1366,13490512064),(1367,8412728729038447247554),(1368,8634076145474074149062),(1369,8302034751048126193824),(1370,810746350761476216),(1371,9150598492535645274264),(1373,12953428128),(1374,1013431976714641568),(1376,119852539273243),(1377,1589382),(1379,4929190102657770195420293478498458),(1380,129207314809030),(1381,1080983764852793371),(1382,12013781147),(1383,10551929440923711389721),(1385,9298244509318241714380),(1387,38689980096170376120959008),(1388,1121528814205984976),(1390,157783878352922),(1391,26296313481587660893143065),(1392,13087662239),(1393,13356005721448725102666),(1394,1121528813870252208),(1395,132506252296327),(1399,86441664356061815668711446),(1400,16309272763),(1402,166579971440682),(1403,12765709902292852490266),(1404,67103057725954977309114512),(1405,136354072551514),(1406,16309379294),(1408,38689980082640332966412314),(1410,9298275989428407902297),(1411,16241868966),(1412,132506655146153),(1413,106114214789265),(1414,1035925232752582790),(1415,316948316837133727796056809494),(1416,228707009478750),(1417,316950433342788809778146836509),(1418,139104932790485),(1419,13577744960948678787176),(1420,122059348295761),(1422,209465555992670),(1424,122059750981767),(1425,11342651527),(1430,8486502187386436911298),(1432,8929260061855977750662),(1433,16779059419),(1434,8855274904080005603375),(1435,1950091077466054698),(1436,126455783997608),(1438,136904030486741),(1440,139104932831445),(1441,1121530463741853863),(1444,1876088),(1445,16309297371),(1446,71032878431577794735046850),(1447,1080992019110232231),(1448,1126034063570387125),(1450,1126036812349587637),(1451,4722897959306681270298),(1455,38689980082634285451132966),(1456,12765561280205473407007),(1459,12953321521),(1460,9187577552375861838018),(1461,1139544312227045589),(1463,14966014038),(1466,127008760782983),(1467,10551947485558790660121),(1468,626472924365948353644418375847),(1470,139104933011688),(1471,16980336735),(1472,579425459811522077639044563138),(1473,623997044324487282064988283088),(1481,106664440488106),(1485,36573216146123571549315086),(1486,1482902),(1487,126458401448070),(1490,10551929440373620023313),(1492,76473782561672416254984396),(1493,128106058031264),(1494,42041906585665561145588307915515166914),(1497,1359923),(1498,1008911880251637793),(1499,1080966175754420251),(1503,871548477895258300936769241117),(1504,132506990485703),(1505,837735507831504920),(1506,1135043453593067613),(1507,1089970077414260850),(1509,316950433269001833483577524256),(1512,9150666051479267508390),(1516,596756016009306079611418329248),(1520,16308986022),(1524,16712106073),(1525,70428415494721391773728902),(1526,1008859095303970833),(1527,68915929924028158407221423),(1528,9187505488733100589209),(1529,1053944579198673062),(1530,136905372786904),(1531,136905372664009),(1533,136904701575369),(1535,75566792949966077096001738),(1536,136905372663977),(1537,8412526042313250930856),(1538,1121530462668038296),(1539,15772401851),(1540,136905506881749),(1541,136905506881717),(1543,810742502202261534),(1545,105565197271208),(1546,9335174031211019157681),(1547,97867676196999),(1548,97868280176775),(1550,127003861852295),(1551,1094503917571063974),(1552,1035949974650224842),(1555,15033810990),(1556,16980467934),(1557,9335178530411660140717),(1560,1711436585998639196),(1561,9187564044322335940742),(1563,72846340947976033335263408),(1565,1139543212648366256),(1566,792729753094307975),(1569,9224430507025579335855),(1570,41875570492507998231865094138760863938),(1571,9298172445126194438304),(1572,9261310487122358526118),(1573,4464634545523806421080),(1574,106664440488102),(1575,1860057022566482007),(1580,9335174030111305801905),(1581,2810221966267267623223936574239303093368438978),(1582,2810159),(1584,127006613569711),(1585,13355929156955920621615),(1586,2596388618048186549767325564010527),(1590,70730757630113133375357129),(1593,856689267271199337875698573341),(1594,1117024664621293736),(1596,9150670554525783662760),(1597,75567051298966944991264936),(1598,123155503849561),(1600,16980361403),(1601,136354475475033),(1602,106114617516192),(1604,132506722246832),(1605,16443154598),(1606,316950433342874389717281685554),(1607,801736952147853464),(1611,72846193283926709683740840),(1615,138004951105702),(1619,96218475913350),(1622,8892393589807892381848),(1623,14161338519),(1624,1134990677303369817),(1625,1925339),(1626,136905372827849),(1630,16980484318),(1631,76472970675214403706912936),(1632,138550948757670),(1633,16175112368),(1634,1171591),(1635,9261364536917104468146),(1637,1121530463741403303),(1638,810742502202335366),(1639,1121530463741403286),(1640,7121168378859754864656),(1642,9298276032309361516649),(1645,16309248159),(1647,136905574195431),(1649,13020553383),(1650,1433759),(1651,873794545648853134),(1652,67102541122545871291154591),(1653,1089973376485998742),(1654,13020479622),(1655,1135044011537268886),(1656,97868280225927),(1657,1116991675178483832),(1659,1597526),(1660,103372086810108639601950742),(1662,1135012665723953243),(1663,102815814172822),(1664,132504104591520),(1665,1085482419967213720),(1666,7674638264414590042248),(1667,8412584595155787833512),(1668,1085473625619161258),(1669,9261351016222147936459),(1670,75566756119536571266760847),(1672,977369640429871238),(1673,1130536563014795433),(1674,5111788739168846679002580421804201),(1681,76171477310752275358351477),(1682,124806650757288),(1683,1026923531391565992),(1684,9298249016208954138736),(1687,1035951623917617313),(1689,1126006022265356318),(1691,8412584595155989176465),(1692,13356023943),(1693,16308985991),(1694,1026923530921762951),(1695,103367622207080622914215958),(1696,936859786657513607),(1697,9187491977931131117702),(1698,1135041810500378803),(1700,58490575552181036640198996534233907230),(1701,102260352999451),(1702,15503605935),(1703,1026926830463377576),(1704,1040456870798917782),(1706,1135044011537268916),(1707,9298280542513910939817),(1709,810742502202212376),(1711,86446239306232926069579790),(1712,1909594969401598046),(1715,1026927379749372072),(1716,136901278662824),(1717,16241319964),(1718,1053900590880645147),(1720,1008905284121591904),(1724,86867525984283),(1725,837719562362544155),(1726,837756402310529047),(1727,1103505066894467201),(1728,1008885483583037465),(1729,225322920576877649162462814225),(1730,1035926881885814886),(1731,1089997566144528552),(1733,70727990267133884027461647),(1734,9335061413727980290144),(1736,134705208270944),(1738,16711983320),(1741,264946673646399610962649014289),(1742,711616023278788623),(1744,11141324935),(1745,15503401095),(1748,1040453573673099399),(1750,7121285480151480852614),(1751,1085496717913841799),(1752,136905574064281),(1754,123709554950289),(1756,1121528813870391472),(1757,28411933665912711857487886),(1758,554634920885653875751011983377),(1759,68917073752787108832157841),(1762,139101174300758),(1766,76473745672688417816322242),(1767,1139543212648169648),(1772,9298212957725321977899),(1773,1414189110826254383),(1776,111829992263927382047080498),(1778,9335174029561080225960),(1779,599201668883584799929249906730),(1781,1089973376486072489),(1782,124826203070194478018420783),(1783,16242229367),(1785,11812593799),(1787,96218677297287),(1788,123160268374106),(1790,122605210910736),(1792,138553431392346),(1793,9187514482737074782376),(1794,14966849626),(1795,133056410927273),(1797,91270069551238),(1804,15571148995),(1811,534850549461091679044518412422),(1816,1094498969232031922),(1818,9298280528218313679027),(1819,14966013982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1428847 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be0c08a0d18c1 0x4d409e805b001a 0x12c14180370276 0x33fa01bc1150026) (w 0x5dc51281e70202 0x12e1418cc31a0e 0x15c13180a90491 0x341c0bb8a2503ce)) (q (w 0x340258cc30282 0x12e14180370026 0x98c124834f00a5 0x330c683817703ce) (w 0x12c1418137001a 0x1b6a025c0370026 0x13844c540539492 0x344dd8013001a))) (q (q (w 0x4c0068cf10026 0x30e0e68cc080af 0x1740f484e10c1d 0x15c061817f0282) (w 0x734140823d00a6 0x4c00682830db6 0x33c01b804b14ce 0x1f3202bc013001a)) (q (w 0x7ac66280c38d12 0x3cc0bf80c281e7 0x1abc0638dba8187 0x3314048878f0f6e) (w 0x7ac124819d0092 0x192c3e640f383ce 0x30c079817f12b2 0x1b6c0e68281047a)))) (q (q (q (w 0x15c09b812d14ce 0xa0c025800d019e 0x186a025c0370026 0xd3c16989911a06) (w 0x79c26182630492 0x33c04b81771496 0x4d409d82731a0e 0x14ea02bc2051986)) (q (w 0x33144c88d0314b6 0x25e0f381eb09c2 0xa741528a2f1889 0x14ec37e84c91592) (w 0x14c04b8cc31a06 0x33c53386db039a 0x4d4006820500ae 0x4c01b804b0276))) (q (q (w 0x1c141d88850806f 0x1a946798d230c86 0x6b44da887d1ae2 0xa1413981ff04e2) (w 0x12e12c8c2708ee 0x11e46248bab17a1 0x301c0c08a0d0bfe 0x309c01b804b00af)) (q (w 0x27c4059404b8026 0x26a04bcc8303e2 0x2f143c48767024a 0x53204bc097112e) (w 0x4bc23b80d513e2 0x80c0f78477012e 0x120c4db40979906 0x2bba059c1ff017a))))) (q (q (q (q (w 0x1e7c3bd88130c7a 0x1e7a061c36d1242 0x33e49f873317da 0x30c44b8bc50135) (w 0x53204dc0cf0c22 0x26c09780cf08ee 0xa0417d80910146 0x7ec0598477012e)) (q (w 0x12c14281ef0406 0x12e01b8013184e 0x1aca04bc0130019 0x6b445084f10fa2) (w 0x21f40f784770c86 0x15c0e3827103fe 0x25c0ff821f1a46 0x4c0e382711372))) (q (q (w 0x15e01b8285006e 0x5cc23482cf0cb1 0x184425285a5064e 0x104c27b84aa8137) (w 0x30c42ec85a7082a 0x231c3c288bb1a52 0x26c46187db10ae 0x1bfc29e86ef0c22)) (q (w 0x231c1fd8c308187 0xea40f284651186 0x474091876a819f 0x33c061804d00aa) (w 0x1b3437f853d0cde 0x26a026c61111de 0xa2204dc61111de 0x231c61883fb157a)))) (q (q (q (w 0x23bc37f809b1186 0x5240fd82810c22 0x12c009800d006e 0x42c3c0409b80ae) (w 0x22e445a88b30ebe 0x184404d87d3109e 0x26e009800d0166 0x6843c081170f49)) (q (w 0x26c02d805501da 0xa04119804d0c22 0x2cc0ff820303f6 0x15c0f78013001a) (w 0x33a026c0370096 0x18440268175163a 0x3405981ef0096 0x1b2a026c0370026))) (q (q (w 0x1cfc091805b0292 0x12c02687890ece 0x34059820303fe 0xf2c2b7404d8026) (w 0xc9c23384691842 0x1aa425288ef0b4a 0x11a416c80be80ab 0xea402a867e80b7)) (q (w 0x90c17d80a500b6 0x80c0ff828102da 0x2cc025861103f6 0x1340098057001a) (w 0x4643be4055806e 0x1e2404880a30f5a 0x2f0c679873f05f6 0x7ec02680ab00aa)))))) (q (q (q (q (q (w 0xdc30881ff0406 0x15c006804b088a 0x12e01b82850026 0x12c026cd010019) (w 0x7ca01bc013006e 0x1d6436686ef11c2 0x1f2c44c88930e66 0x28cc56b88ef108e)) (q (w 0x3410189310e1a 0x7bc00980371906 0x15658987808097 0x454252804519aa) (w 0x11664189310372 0x2a3202bcbc515ad 0x16e1d486fb00d6 0x1d7c3c081a70f49))) (q (q (w 0x2072035c86f1032 0x1eb204dc87304da 0x1d9c4108789034e 0x5dc62640bf90ee) (w 0x204c58987708187 0x69c3cf40cf9046 0x248431e8b130eb2 0x1d0c15c876a81ab)) (q (w 0x1dda06ac0d50ef6 0x35606a88691626 0x19ca076c1891131 0x7dc0ad82f90666) (w 0x95454686fb01e7 0x1ccc3ac889103e6 0x33c06a81310476 0x11f437f86cd022a)))) (q (q (q (w 0x1bea067c8ef0dde 0x15d406740d580d2 0x234c46a823901da 0x45425280451896) (w 0x1bbc23e8981153a 0x116641893111de 0x223a067c1150519 0x15608a88b900aa)) (q (w 0x11402bc057112d 0x14fc64180cf00aa 0x3ea022c931022a 0x1e4c37d81f300d2) (w 0x1d3440d87271afa 0x1bec07981f2819f 0x11f43d3871f151a 0x1e0c06a81f281db))) (q (q (w 0x2640d38a2b0e3a 0x18f447786ef0d9a 0x1a407c40d59242 0x1cbc6a586fb03e6) (w 0x95407680d510e2 0x23bc37f86ef0d9a 0x1aca06ac9210c7a 0x1bec07c806980d2)) (q (w 0x1d143b080c709e2 0x33c06a871b0e86 0x23bc37786cd0aea 0x235446989210c7a) (w 0x8e44c08a9d094a 0x1eba067c6251896 0x1e2c3b48823034e 0x16c00b40d590f2))))) (q (q (q (q (w 0x35405f84a5019e 0x4d409e806b0136 0x248437f863d008a 0x4545788afd11de) (w 0x1a200bc0371262 0x224437d809309e2 0x2264399877b0f3e 0x45402a823b094a)) (q (w 0x3522022c8ef0d9a 0x1cba02ac13b025a 0x1bea02dc7771b7a 0x224405784f100d2) (w 0x15402d83b10e66 0x1a7c09d8137022a 0x15625288ef0d9a 0x1a644c83b110f1))) (q (q (w 0x16c02a83b1111d 0x454022812b00d2 0x11609d812d026e 0x21cc44983b10475) (w 0x4ec09b8115008a 0x23140a288be808b 0x1bfc0228897119a 0x24c400b813b11de)) (q (w 0x1bc01b8af115fa 0x5e009800d0506 0xa12022c2030509 0x24c402b80170096) (w 0x1144f8404b9906 0x13c45b3852680ab 0x23bc366889111c2 0x4c00680551262)))) (q (q (q (w 0x1da4092878a80ab 0x5c57e80551132 0x1cea02ac04b006e 0x1d8c4498129008a) (w 0x4c006804b00aa 0x1af4559404b802e 0x8b42b3870d06ce 0xa140fd8281048a)) (q (w 0x3457e847b002e 0x12c01b801315e2 0x2cc0c08bf28097 0x1af41528e2680ab) (w 0x30642b3870d06ce 0x7fc122822d0486 0x7ec14082850406 0x15423d804b050a))) (q (q (w 0x2bc40068afd002e 0x14a00bc0370026 0x341028a6718f2 0x5c57e801315e2) (w 0xe3c128404b806e 0x8140c081eb069e 0x6040f38a0d02aa 0x4c025800d040a)) (q (w 0x3232009c037002e 0x37aa00bc56d08da 0x31c12e403782ca 0x15609a8af88097) (w 0x105c20c8543055d 0x25c434040578b96 0x1ae06b851680b7 0x2ce2049cc810025))))))) (q (q (q (q (q (q (w 0x9bc6c6409b8dea 0x4d4098812d1906 0x4c13e8931022a 0x2be04b8093006e) (w 0x5c423684a50d75 0x2f1c450887d19e6 0x9ec14286430a1a 0x9f44988037015e)) (q (w 0x2ce04980970026 0x1acc2778ce909cd 0x21f467985fb0c3a 0x190c0f781ff02de) (w 0x16fc057827b050a 0x9f449884770166 0x4c3f080970026 0x303c15387c4815f))) (q (q (w 0x24c4641827b0167 0x9f401b8115015e 0x2fe04980970026 0x95c197865d081d) (w 0x15c44698491030e 0x129431288f7089e 0x35c4236847d11d6 0x228443e8cf31b0a)) (q (w 0x24844ae829b178e 0x33e4c08a9d11ce 0x9f401b893104f6 0x35604980970026) (w 0x1f1467983b11ae1 0x2ac06a827b01db 0x9f401b8115017e 0x2fe04980970026)))) (q (q (q (w 0xa6c40b81a71ab5 0x4ec13d8dc5181e 0x4c13e8037017e 0x18f408a80af012e) (w 0x30a449880931242 0xbbc1ba40bf8026 0x34fa06ac8f704d2 0x4ac410407180e2)) (q (w 0x4c3f080be81e7 0x356c08f80b2817f 0x33a059cc0f1ae2 0x2ac1428203127e) (w 0x24c01b8d710166 0x9f413d80af1262 0x2ce0098097017e 0xa14101893f01a9))) (q (q (w 0x21f405789310166 0x25c13e8c851ae2 0x1f8400980bf04f6 0x9f413d80ed0026) (w 0x25c05f8c850026 0x106c63980f0815f 0xc9c233829b07f6 0x248447786990b4a)) (q (w 0x2ce2528817178e 0x5bc05980391acd 0x9ec6428d250f8a 0x7bc487403984fa) (w 0xea42348327050a 0x361425280af0072 0x9f4642887d19e6 0x4c49880bf04f6))))) (q (q (q (q (w 0x343201cc0970126 0xdc60140af89fa 0x2734661827b0fc2 0x24c01c8097040a) (w 0xdc05e40398026 0x25c3f08c8108f2 0x24e00980391852 0x12840f5801f02bd)) (q (w 0x60413d8c03141a 0x11e42428097040a 0x17fc3f085e71c0e 0x4c01c8c290126) (w 0x31841158bee8027 0x2a200fc1810496 0x1e5201cc131026e 0x3bc3ca40938056))) (q (q (w 0x2ce069882a812f 0xaba05fc35b1bc1 0xc0c55340cf9276 0x2ac418d82a30556) (w 0x3561708b1881a7 0x33e1548339019d 0x339a076c17703cd 0x29ac18d40ef8202)) (q (w 0x33e06782f08217 0x172c127801b0fdd 0x275a095c5ff0b9e 0x5fc095412d8856) (w 0x29c02f892e8257 0x250c414412f88aa 0x25a422a898d00be 0x10dc4384145931e)))) (q (q (q (w 0xba455441498f4e 0x27e40de8454829b 0x53c6858ae6829f 0x27e400286b91552) (w 0x17042e38455025e 0x172c23c87bf152e 0x10ac4eb8a970b8e 0x274430d414f828a)) (q (w 0x10ac57383430f76 0x10ac386415588aa 0x2dfc0e9899482b7 0x1e943d58cb30292) (w 0x4bc0a78a0f0f52 0x17dc5bf808882e7 0x10dc40781a31966 0x283c4fc815502e6))) (q (q (w 0x32cc0a489f3029e 0x11e43df815b025e 0x4ac6628cb302b6 0xe4c35b40898856) (w 0x4b4044412b8716 0x281c5614089828a 0x1afc414412d8112 0x4be4c78969131a)) (q (w 0x187458b414582b6 0x23ac17086f71842 0x17dc21583a9146e 0xc6a0a4c4a509e2) (w 0x17e20a7c2910526 0x5562fb84f112e6 0x19fc34e856d0291 0x256c35486cb0dda)))))) (q (q (q (q (q (w 0xc9c1cc81548293 0x11b4231812b0d6a 0x1a740a4856d094a 0x256436586ed0cfe) (w 0x1154215895b0d52 0x11dc5bf85590112 0x4ac1794149828a 0x13c42eb84a508da)) (q (w 0x1bb433f869d0ada 0x256c35489590d96 0x2dfc2ac80890bee 0x5241fd814508ee) (w 0x41c1f689c48257 0x526044846f08aa 0x5245988ca7049d 0x5140448a970b9e))) (q (q (w 0x1bfa095c12b025a 0x183c2ee8a8b1bda 0x2a5c2e783e50f6e 0x19fc34e84f108da) (w 0x10ac4ad86a90dda 0x4ac1fd8cb30bee 0x2dfc09681450112 0x12142c9412b825e)) (q (w 0xb6c2c941458c36 0x2aa461082ef028a 0xc6c14983e50df2 0x172c569848514b6) (w 0x10ac35c8b7f152e 0x4ac22a83430112 0x10ac1f684668257 0x4ae095812e828b)))) (q (q (q (w 0x52624284870a69 0x55623c894d00c9 0x11520a6c2930299 0x26620a2c12d028a) (w 0xf9418d82910576 0x4ac044842b13a6 0x51422a84170832 0x247454d4145825e)) (q (w 0xa2411889e482e7 0x2244cc83c50786 0x11842e78337067a 0x5d62158455028a) (w 0x5c40fa81a302e5 0x1fc442a880d000e 0x283457088650d52 0xd0c193808902ea))) (q (q (w 0x2dfc0a28455068a 0x172c2e7812b025a 0x4ac1f684648257 0x274c22a812d0856) (w 0x41c4cc412b88aa 0x105c2ff83e7021a 0x224215812b08be 0x51419b833d025a)) (q (w 0x2260ad812f08aa 0x10ac41481350109 0x2244c78cf708aa 0x7240234085825a) (w 0x181c30088c68113 0x436113888a820f 0x4ae30086031189 0x1a4c04280d707bd))))) (q (q (q (q (w 0x36043cf412d9532 0x862056c0ad0eb2 0x240a097c085019a 0x180c41b4145860e) (w 0x41e08388cc82b7 0x20b20b9c9e1106d 0xe844554097812e 0x61e305883682eb)) (q (w 0x62645f86071175 0x62e6b8860919e5 0x63e3d686070f51 0x68c53486091121) (w 0x6860428259001a 0x20f20d3cd7904b9 0x4ac08341ad93ba 0x4ae0ad883c820f))) (q (q (w 0x56e2bd82b71131 0x3da0dcc0850b0d 0x21407d40f7810a 0x6f6042839e81f7) (w 0x113a0e4c08508a5 0x21407c41d3810a 0x3d604280f481f3 0xf8207ec08501f9)) (q (w 0x2141ef41e5810a 0x7c604283dc83d3 0xe9a0f9c08508a1 0x2141d141f7810a) (w 0x89e04283e283f3 0x286a119c0851455 0x21456b4235810a 0x8ee0428aee8473)))) (q (q (q (w 0x1912121c08511dd 0x2144c04253810a 0x95e0428b1084ab 0x17ea134c0851241) (w 0x214580426d810a 0xa26042830884df 0x151a146c0850bbd 0x214006429b810a)) (q (w 0xa9e04288f6801b 0x23fa15bc0850edd 0x21416542b9810a 0xafe0428c4e8577) (w 0x357a164c0850c3d 0x2141ed42cb810a 0xb660428b5685a7 0x358210cc0850431))) (q (q (w 0x21426842e7810a 0xbd604286de85e7 0x379a17cc08514a1 0x2145af42fb810a) (w 0xc160428c6485fb 0x20a183c0850b75 0x2140074083810a 0x9960428264801f)) (q (w 0xf201ac0850069 0x214162403d810a 0xa3e042828e858b 0x132184c085177d) (w 0x214589404d810a 0x4e0428012863b 0x2f2a194c08512a1 0x214038432d810a)))))))) (q (q (q (q (q (q (q (w 0xcbe04289a480e3 0x2982042c085161d 0x141c46543338036 0xcf630586051186) (w 0x2ddc170869303c9 0x32442e8875165a 0x4d43b287ab03cb 0x10ec5fa89530276)) (q (w 0x221c3c383fb0686 0x229c42e8839155e 0xd663888aa88697 0x10ec42e88a70696) (w 0x4d43d5434b8686 0xac402488390ff2 0x17d4181831b0642 0xd9e08a83430876))) (q (q (w 0x1eac3c3840703c9 0x221c28381351196 0x1d941b38ad90cd2 0x119c1d48875079a) (w 0x229c37c8aa90876 0x20e41a1834b10ba 0xd2e1e48bf683cb 0x26419741e583ca)) (q (w 0xa5c062432f8bea 0x15fc28482af018b 0xa5e2de899f094e 0x11ea1b3c43d0bfd) (w 0x337c24183c9169a 0xb040a9436b818a 0x12d424e849b02a7 0x30840a4814c86db)))) (q (q (q (w 0xdb41b7c4390686 0xdae062836b127a 0xa1423081cd0a71 0x8b455a436d8416) (w 0xdce35e856686e3 0x16cc260836d06e2 0x325a1b6c5c70b42 0xdb21bac205047a)) (q (w 0x337c1b585c508f6 0x4be203812e86fb 0xc8c1c3c0251a71 0xdcc49c8cc50717) (w 0x20c4413834d08f6 0x85c5118794871f 0xac402480730ff2 0x4542fa831b0642))) (q (q (w 0x17f466f838e8727 0xdac1be85c70b8a 0xd342c98c2086d7 0x360c607437d904e) (w 0x1c0d18115026a 0x228440b81bb17b2 0x8140b7800301e2 0x7bc1be82150422)) (q (w 0x287455440079496 0x6ee1458827069a 0x12741a1814f02a5 0x15540dd80070da6) (w 0x17f42e385c50b92 0x160c24483c9052e 0x1e4e9836b0b5e 0x1be2097c1a3025d))))) (q (q (q (q (w 0x255414b4007800e 0xf0c37c41538afe 0x2cb2003c1e5000e 0x274c2e28b8313fe) (w 0x20c4413800703ca 0xd620ddcbf70876 0x209c00381bb0792 0x6ee1a1843b1062)) (q (w 0x20c40dd834b155d 0x2fda0ddc007104e 0x24f424189851552 0x31421084230836) (w 0x259a1a5c5bd0afe 0x7946058c011b2a 0x82c0a2842686b3 0x6ec2da858106b2))) (q (q (w 0x2d2c0f280070696 0x115c2ff414583ca 0x30821acc007028a 0x17140a48b830ade) (w 0xf240f2834b06b2 0x1c0a2845b08ae 0x5167018d86800f 0x141c0b684851aa9)) (q (w 0x287a0f2c0070a7e 0x2fd42da8b390482 0x55609a81548697 0x60c190821508ce) (w 0x53c25a849d00ae 0xd0c1b7814d1b72 0x173c21c85070696 0x2ccc2e584790d9e)))) (q (q (q (w 0x5360f280070a7e 0x53c1b78aaf0df1 0x1b0c21c83431b72 0x7940a6820506b3) (w 0x8f46478b06829b 0x24d20f2c13b026a 0x1e6c40787dd12e2 0x185a1b5c8670eee)) (q (w 0x2fd433b87a5056a 0x7e40fb83a9058e 0x234111824d0122 0x39c12e803f0086) (w 0x18844d080e90116 0xadc34d86950c66 0x1e4c1ad8d79080e 0x1e5c3a287a10f1a))) (q (q (w 0x1e7438f876b0f5e 0x1be201fc5070bea 0x16d40f28591070a 0x299c003853f0696) (w 0x81433140438a0e 0x17d44408b390922 0x17fc3fd85d0811b 0x152c04684b501cf)) (q (w 0xea4230845903f2 0x299c12581710086 0x268454e804b0446 0x26431b863912de) (w 0x21fc3bc87570362 0x14fc28385f5108a 0x4ec09e8007007e 0x2360a68115026a)))))) (q (q (q (q (q (w 0x10c516845901cd 0x1c29f814d0a0e 0x35ea073c4b51c32 0x7c2074c0f71532) (w 0x1be44c883fb05c2 0xfbc0fb83a90562 0x18dc31c89d51342 0xfc2fa835b01d2)) (q (w 0x4ec09e8007029a 0x2042074c115026a 0x1f72046c14d011a 0x1ab4111869b0c42) (w 0x2643a18769049a 0xd6c07480911afa 0x4d408a803f011a 0x141c003813d0276))) (q (q (w 0xdd4006403f829a 0x1184111836b009e 0x1e6c5338043049a 0x4d408a886d0e5e) (w 0xfc0a68507027a 0x2cb4203885a811b 0x1ddc3cd880f01ce 0x53c02183c910f2)) (q (w 0x234048843b0686 0xfc2838135022a 0xfe0a6803f10ce 0x9341258d3d0151) (w 0x1b3c5168d270087 0x3674397408d84e6 0x1cc0aa821681cf 0x2b9c21d832108ce)))) (q (q (q (w 0x164c4a68b090396 0x11e461b8ad91706 0x2aa43fd83c30692 0x12d442e88a717ea) (w 0x3861a480e081d3 0x2f1c1a6850b15b1 0x2aa44828c010b12 0x12d4074818d01c2)) (q (w 0x3a66f7885d114e 0xbb420f8b3d08c9 0x53621d885d114e 0x12a0aacc610019) (w 0x8a42ed881f0af2 0xd5c1ae88390676 0x25bc4ea89af0d5a 0x1d944438b770c6e))) (q (q (w 0xf241e687870fd6 0x119c23488cb07f6 0x2174453814d0b1e 0x53621d85a10bea) (w 0x5560f781f502a9 0x8a458389471005 0x382a0c6c85d18c2 0x55440181db02e2)) (q (w 0x21744618def0e7a 0x33b20f2ccc50092 0x18ec32781e50302 0x2640248cc501f6) (w 0x37bc3d588750eca 0x67438c41e590ba 0x229c00f8a09103e 0x7e6f7887510ba))))) (q (q (q (q (w 0x86c55582730a19 0x5c431d864f031a 0x200c027823501f6 0x26419d81e5003e) (w 0x5543d588750eca 0x21744618def0e7a 0x340c087ee803f 0x207c45e81e51b36)) (q (w 0x2744640857d110e 0x4f439e8155003e 0x3a4461885d12be 0x37bc0a681150876) (w 0x1e1c41c87ab10ea 0x3a664585b4803f 0xcc20a6c3570af1 0x184400f8def10ba))) (q (q (w 0x229c4db8c60803f 0x17d401a800d10ba 0x37bc41c801f112a 0x55606380f8803f) (w 0x636027892501f5 0xc7c25084e308f1 0x7de285890083cb 0x72e56c81cb15c9)) (q (w 0xc210dc5b90025 0x68c137403185ba 0x2b6419c8a188453 0x182c041426f89fa) (w 0x21d40418764856b 0xade44a801f0016 0x7860f081df03c9 0x1d3a0f2c17f1229)))) (q (q (q (w 0xccc05442c7823a 0xcc6400832485bb 0x93a1a6c4070ee5 0xd0c0e54357954a) (w 0xd76007882c8397 0x27b20dcc35b0371 0x287a1b5c18719be 0x16d21bacc1303fa)) (q (w 0x20c42fe85f311ae 0x37343c889ed104e 0x20c4413882d030e 0xf421bec9ed0f22) (w 0x78c16143858016 0x15bc4fe87b31672 0x91411e86d50b6a 0x32c0fb84c11826))) (q (q (w 0xdf429c8ad90a6a 0x20c4413882d030e 0xb0e3c889ed0bfa 0x17f41aa835b0ac9) (w 0x244c0d8879486fb 0xd6c1bb869b0886 0x20e43b98e05024a 0xabc13b87c11012)) (q (w 0x12fc23d88290e9e 0x16d42d9836b17e2 0x121c4f685fd1afe 0x61c27e88270a12) (w 0x49641687910586 0x49460984c116f9 0x61c16187910a16 0x1dca1b5c82d13da))))))) (q (q (q (q (q (q (w 0x110c3ca838f96ee 0x20e4249868f1226 0xe5641683b306d6 0x1fb4362872d14f9) (w 0xfbc024804f0d16 0x24c394809909e6 0x110c109846d0f2a 0xe54158849b1066)) (q (w 0x20ac1b5883908f2 0x13bc05583b3087e 0x304c26084fd106a 0xb0c3c8850b024a) (w 0x20b441489ed030e 0x49460986310e9e 0x61c2858509104e 0x1e441618487105a))) (q (q (w 0x265c567412593da 0x10ec09242c38132 0x1fec25a8b4c824b 0x6b441383c30792) (w 0xdae3c8812b1062 0x2b9424e8191042d 0x34bc51184b50396 0x26221cac13305c2)) (q (w 0xc8c2c9805f1866 0xac41a486591322 0xea409285f5037a 0xdac41888271552) (w 0x4ac0dd882906b6 0x2cb20dec791035a 0xb841ca8bd91706 0x6f434389d503e2)))) (q (q (q (w 0xf0c1e48125069a 0x20c44138aa90692 0x14fc1b58479107a 0x4ac0dd882906b6) (w 0xe3a0dec791035a 0x2641f7868f1226 0xea40dd81bd0f2a 0x6b41e6874f1052)) (q (w 0xe4a0dec7910256 0x72c572849d0322 0x119c174836f096a 0x11e40de882b155e) (w 0x20a43a7834906d6 0xea41e68aa90792 0x14fc4188827024a 0x1e440d6812b0376))) (q (q (w 0x72e0d685b9037b 0x1d3c15880990ab5 0x1cc09c87950646 0x254c0dd81250266) (w 0x2abc41583fb0686 0x209c0d681cb097e 0x4ac3c886f91062 0xe1c52d4073837a)) (q (w 0x6b40e581bd17ea 0x57c10b43498256 0x17e413806300be 0xb2c49a8c070ee1) (w 0x12402f8795069b 0x45403983490646 0xc0417884c112a6 0xb840f8869b1226))))) (q (q (q (q (w 0x2fd40928343165a 0x20ac0dd835b07f6 0x20a40e584bf155e 0x1be44188827035a) (w 0x17e0de812b0f22 0x1ce41581250699 0x12403983670f29 0x12fc5578953022a)) (q (w 0x20c441381ad0396 0x6f409587910df2 0x1cc1a4832280e7 0x244c02f853909be) (w 0xd6c0f882f10d36 0x2cb441582e10602 0x2fd40e584bf155e 0x4941a186f907f6))) (q (q (w 0x4ac0dd8831104e 0x20a40de8791035a 0x1ce0c3882c80bf 0x304a095c1f7042d) (w 0x61e0b6816702d6 0x6b602f827705ed 0x2f04541857d01a5 0x524092814f130a)) (q (w 0x5cc37c841b0686 0x2ac2069c05f13da 0x106c06984fd155a 0x17c37c89850846) (w 0xd0c0a48125029e 0x6ca069c17313da 0x264c03941bb9902 0x4940e181ba837b)))) (q (q (q (w 0x12fc5c041bb80be 0x15f402f41cb8a12 0x19b210bc0730376 0x162453582af15b2) (w 0x49441888270b6a 0x34c02f84fd196a 0x17fa0ddc1bb042e 0x79c0064217824a)) (q (w 0x97c24881a302e2 0x1a6c34b862111fa 0xd6c23680cd06ee 0x17d441688390ee6) (w 0x209c19c815085ef 0x34c0c3833f00be 0x2b940e5853a82a3 0x72e0a78dcf0a72))) (q (q (w 0x304a19fc52f0b71 0x7de02f86d503ee 0x170c2da858b06e9 0x29d4178830103ee) (w 0x14d459684770982 0x191c19f8cb515b2 0x4940a8814f0396 0x5460dd80d300be)) (q (w 0x2ac44c282d10b71 0x1cc2318423029e 0x34c0b58151024a 0x2fec23b41f780be) (w 0x14140a784e7130a 0x6ec0b581f70b7e 0x4940a8807308c6 0x5ae02f80d30c8e)))))) (q (q (q (q (q (w 0x209c4c284c50b71 0x34c0b58c1302ce 0x494039846300be 0x17c069838d02a2) (w 0x17c58a80d282d7 0x5460a8816b037a 0x17aa0b5cb1500bd 0x365420e8cb5097e)) (q (w 0x2ffc17480b68377 0x49441381bb02a6 0x5ac6ca805f0b82 0x118c4cd841e816f) (w 0x5ac05b80730836 0x17c2e081251b2a 0x1ca05bc0d302a2 0x17a069c1730792))) (q (q (w 0x18340a8c12513a2 0x2dc02f812501a6 0x5ae197874e82a7 0x6ee4f68ae712e9) (w 0xaba0fbc22304c1 0xf0c0a78b2d01c2 0xe0466f40e18686 0x2b6428482af0603)) (q (w 0x61c0dd8827165a 0x49402f80b702a6 0x61c1808a6a867f 0xbda180c0b7104e) (w 0x71c40485370946 0x58c28581c3035a 0x544415882900be 0xbda1a4c833106a)))) (q (q (q (w 0x14cc0d688090366 0x20a42d984a30982 0x20ac1a48833106a 0xe0419c8a1902a2) (w 0xcfc180882714d6 0x2dc0a9818701c2 0x3860dd812500be 0x11ec07085bd0ac1)) (q (w 0x28641c083790602 0x209c19f833914d6 0x2dc02f81870376 0x20c441382ae81c3) (w 0x24dc62e8492835b 0x170c2de88091072 0x234461489d3106a 0x1fe43ca8a23001a))) (q (q (w 0xc6c19082b10092 0x17d4414882b0e9e 0x4541e681510752 0x17c0de82ab0b1e) (w 0xf0c0d6829f024a 0x1cc0a98173016e 0x386070883701c2 0x39424881d500d9)) (q (w 0x26404a801101b2 0x147c28c81a3034a 0xfbc249822703e2 0x1a3434c84d309ae) (w 0x1b8c31588fd0d8a 0xd6c2fa86e50dc2 0x140c3b9401188da 0x68c26b86c90c42))))) (q (q (q (q (w 0x15ac2f985c31012 0xd6c23680110a9a 0xc0c08a84a71072 0xbb455484670e9e) (w 0x1cc41b830d079a 0xea402f81250bea 0x20943dc829305c2 0x54441587291052)) (q (w 0x2dc07088310ade 0x1304095401182a6 0xce428481cb0a6a 0xbc40a8805f024a) (w 0x38441981510022 0x5ca008c4cd03a2 0x1334008806d819e 0xa4c0a8815300be))) (q (q (w 0x1ca008c83101c2 0x28640d681730786 0x54c05b805f05d6 0x272204ac0e10526) (w 0x2e7c40280230182 0xea42fa86590562 0x123c28c84d2819f 0xcc447e86c50562)) (q (w 0x13cc0fc80490d16 0x11b406787950132 0x454253883906b6 0x2aa4233874f0606) (w 0x1cc41b83cd05da 0xea402f81250bea 0x20ac414829305c2 0x3842b7883302a2)))) (q (q (q (w 0x440068153016e 0x3664188095106a 0x119c1ad80cf027d 0x4941a18007079a) (w 0x544415882905c2 0x54c05b80e10ade 0x25441a8011001a 0x4b2003c0d91062)) (q (w 0x100c09387951252 0x8f41ad8773019e 0x9dc14b88091072 0x8041788c130552) (w 0x17c09281cb03fa 0x20ac394882905c2 0x2dc070856f02a2 0x20d4008800d02a6))) (q (q (w 0x20b406c8831012a 0xce41784007800e 0x3840a880d9000e 0x2540368831012a) (w 0x5440a9805f1062 0xbc2003c0e10526 0xc041378ad90a12 0x17c4f68073030e)) (q (w 0x3841498151016e 0x3343b94011800e 0xaa404a82f080db 0x2560708151055a) (w 0x11e418b8b750891 0x38414985bd0b7e 0x2012003c05f000e 0x1dcc2fa835b019a))))))))) (q (q (q (q (q (q (q (q (w 0x1c48482b11056 0x2dc1d488391012 0x38414982e102a2 0x170c41485bd012a) (w 0x274c0c3812500be 0x261c41540078022 0x4602f80c10192 0x20ac25384f31071)) (q (w 0x242417483030092 0x20a419782b10636 0x1dcc3ca874f0022 0xea402f83c31552) (w 0x4e4099811508c6 0x4940a7800708ce 0xa8c15483d28023 0x33e158816a812b))) (q (q (w 0x1c1a3834500e5 0xaac211801081b3 0x17c06983c3035a 0x34e039817301b2) (w 0x108c4c28c6d0b61 0x34c2318d950bc2 0x17042df817300e6 0x36410b814f00be)) (q (w 0x31640e54073824a 0x49406c850b1826 0x84c02f82170b82 0x34e039800713da) (w 0x83410381b71825 0x84c069853915b2 0x1cc06c800713da 0x20a403680ce81a7)))) (q (q (q (w 0x1e5441588091562 0xd4408a8011012a 0x1c0698dbf08ce 0x17c2e085bf0b86) (w 0x49406c8217029e 0x2dc1d48073030e 0x27b425a8a5a800f 0x261429a810b1642)) (q (w 0x1c2f2837f0ade 0x1cc0c380b70c1a 0x36410b85c1029e 0x3e2003c05f024a) (w 0x9424a4011809e 0xecc153405f9866 0x153c51e825480db 0x25630e826c80e7))) (q (q (w 0x2d4205bca9f03d5 0x3022067c5fd048a 0x276c3d640d38f82 0x7741128b3481b3) (w 0x2b7407c40e183b6 0x722072c285022a 0x1044164410b8766 0xb3c2b741258c0a)) (q (w 0x1a093c3210646 0xbcc12f412b9576 0x18dc4b789d5135e 0x172445d881d1266) (w 0x5fc35441398b8a 0x54623682ba827f 0x4c4f480db020d 0x54e09f824e81b7))))) (q (q (q (q (w 0x54e0a9801b0d51 0x92c1158bef106d 0x54c42c88a503d6 0x9146654153827e) (w 0x5ce003825682d7 0x1c1a015c02b1059 0xa120c3c00704fa 0x25c402540418082)) (q (w 0x6de3018268835b 0x16cc0b282db098d 0xb5403e41bb8242 0x10c2016c2af005a) (w 0x35606b871501aa 0x8d20dec04f04c9 0x331461e41cb809e 0x7560e381c312b6))) (q (q (w 0x2a20f8ccc716a9 0x289c44741fd9b62 0x34cc613803d0466 0x25b415089388403) (w 0x1b3c34284c504ea 0x81e2dc801b045e 0x8ac10382731095 0x28b46a74207945a)) (q (w 0x84e13a833a841b 0x7f4133815b0401 0x9d402080b1022a 0x1b3c02480910456) (w 0x6c103820d0426 0x344464240b1845e 0x6c103820d0162 0xa9416d8e348163)))) (q (q (q (w 0x8ac1178d55098e 0x2c605889748403 0x1f246a28be90865 0x88c2ff89d70b86) (w 0xa84117869d0122 0x283433f846d1272 0x8bc34e8939048e 0x1bb2103ca450212)) (q (w 0x4260848207180e 0x2c2039c46d00e5 0x350c1c240b18212 0x154452b81728213) (w 0x2a44ac835b12be 0x81e34e84390f92 0x15ac103800b0151 0xa7411181090b6a))) (q (q (w 0x8bc33f8a270542 0x4261238939141a 0x65c51e8a770b65 0x1c0e0846d04aa) (w 0x7b405b81eb0dda 0x19fc51381091886 0x8ac11185fd141a 0x8bc34e8159048e)) (q (w 0x2c449c829308de 0xa4c1488324816f 0x2dc05889390213 0x15ac0d781f8816f) (w 0x1f342da835b0766 0x110421e83850f92 0x88c192869d0b3a 0xa4414e822f0122)))))) (q (q (q (q (q (w 0x2c449c82930542 0x2c605b8a450a46 0x2c60588ce5016d 0x2de05882630665) (w 0x83c0a1808900f5 0x8742f680ca80f7 0x3c67c408984ea 0x66c03d80888197)) (q (w 0x16cc16b82a3198a 0x9e4001407b85b6 0xb6c6aa807b0113 0x540538247045e) (w 0x2c405280b7145a 0x131404440158456 0x542da85b91a8a 0x8ac05882a5145a))) (q (q (w 0x34dc14240158876 0x24c015879e80f7 0x454056807b0113 0x10ec04880ca80f7) (w 0x8bc6f782551342 0x32e50a888e8127 0x16d42b5854f001e 0x95451e80930752)) (q (w 0x8bc6f7843b0446 0x9d40ad4093887e 0x2940538007011a 0x566117843b0162) (w 0x24c3d582b7110d 0x2dc117843f02b2 0x294516843b00f6 0x7e2049c0b1014e)))) (q (q (q (w 0xa244d080510076 0x181418e82550466 0x222c13a882a8077 0x74c20184b880a3) (w 0xc3c03f8cf90392 0x50c0e789a112ba 0x98c12a826909da 0x9d42f983a9000e)) (q (w 0x2d042c485b50ffa 0x28b42fe88f31856 0x1a03fcdef08ee 0xad404188c7011a) (w 0x22643d788790ed2 0x14048805100fe 0x1ec00a80b7198a 0x24c6f780a5145a))) (q (q (w 0x2c4053843f045e 0x140400140158876 0xecc01d40518982 0x1d5c3ce886710f6) (w 0x58c13185148077 0x174c6aa80510402 0x17f41158093002a 0x8bc0588477145a)) (q (w 0x21ea00ac0b7001a 0x14644a88690866 0x219c445859d0075 0xee44388430f8e) (w 0x56c111800f00a1 0x6ac216400f845e 0x6aa03fc4470192 0x237c121808d81ee))))) (q (q (q (q (w 0x244c04681728127 0xb8457b869b13aa 0x1a7c0f98327063e 0xd4200807f0126) (w 0xd6c15d407f9962 0x1fc44a88690b3a 0x3c1d485b50ad6 0x24411782590076)) (q (w 0x1ec0118cc50012 0x29c052800d145a 0x12d413c843f02b6 0x127c25e846b1a4a) (w 0x2dc21d80150942 0x2c401182470456 0x7a00ac9d7001f 0x301c198403b8b3a))) (q (q (w 0x540078023198a 0x1184518400f8162 0x32c02840158646 0x1c1344051912a) (w 0x30141548bac80f7 0x1fe2fe85af070a 0x24d2046c60b0069 0x6ac6b5886701ce)) (q (w 0x354439a40938076 0x2de24b8d548163 0x212c6ab80b1049d 0x2c6007822b045e) (w 0x21a443d8a330c45 0x50e2ca88990882 0x28cc50b83d710d1 0x56644a889710f6)))) (q (q (q (w 0x1d640a1879f087e 0x88c01e8897112a 0x3413a8707045e 0x50e1318d090016) (w 0x227445084f1002d 0x2ad405e85150b2a 0x212c3f48bc71a4a 0x3b200bc2230bfa)) (q (w 0x8bc0a9801703fe 0x10fc16240178456 0x50c00b8c27007a 0x1c1c139822f04c6) (w 0x2d24058401784ea 0x9cc13a80170b42 0x9c40bb8966802f 0x2f608180a8807b))) (q (q (w 0x2c12687b30082 0x16845a48273007a 0x2842076c0170496 0x141c35487cd011a) (w 0x9cc3d9803d01da 0x5c2d0824b1692 0x1b2c304803481db 0x1ecc07687cd1422)) (q (w 0x92c139803d002e 0x21343d8403d802e 0x30a00bc017007a 0x24ac0d9403d83fe) (w 0x7fc0bb81e7189a 0x10fc1ec40c38bfa 0x9f413d80c312ce 0x31462640ed802e))))))) (q (q (q (q (q (q (w 0x259c0ff8177006e 0x17f413e85ed04f6 0x5c0768143890e 0xe2411187b081db) (w 0x54e00b80ed10c2 0x54e0a984430f59 0x24fa0b9c20311b5 0x80c11e824d0146)) (q (w 0x66e08a828512f2 0x66c4f881730fed 0x1f120cdc00d02e7 0x31320d5c2390762) (w 0x7fc0bb8037032a 0x5d40d541af8bfa 0x10044b38485129a 0x5d60d787e91a4a))) (q (q (w 0x1e1a051c0a31739 0x6ae111822d0fba 0x24407b82f90f55 0x244c31081ab049a) (w 0x25ac35586a106b6 0x17f44ac83b103a6 0x8b412640f79af2 0xd841ad80911196)) (q (w 0x1ebc3c5887912d6 0x28c6bc80f700d2 0x3b40a987071232 0x6c422187ae80d3) (w 0x74c35589130f16 0x28e3b48b0510f2 0x1aac489866b1531 0x33c43a40f783a6)))) (q (q (q (w 0x2b044b583550652 0xf540a9870718fa 0x1eaa0d5c06901da 0x25ac14d8355019e) (w 0x1aac3108d790ed6 0x1a844d7869f0d22 0xec407b844303a6 0x5d403480a30356)) (q (w 0x3b438381530336 0xf545198017001a 0x203a034c00d01da 0xd54067881f06b6) (w 0x1a440ba87710d5a 0x208c20081d30d3e 0x54c0cd870700d2 0x28e00b800d01da))) (q (q (w 0x1a405184430f25 0x5c03480f3002e 0x28e00b80f280d3 0x35f407a804914f1) (w 0xbe2079c0c901d6 0x207c07989191272 0x1dc406486ad06b6 0x244c350880d0bfa)) (q (w 0x1a7c348880f0d56 0x208c20080a303a6 0x3b4383819b00d2 0x29e2051c017001a) (w 0x3260fd8285020a 0x3403480a30f26 0x24cc3cd40a3802e 0x8e413483b10c7a))))) (q (q (q (q (w 0x3b40a987070092 0x1e6a079ca790886 0x175c45c40f58b32 0x168c29c84ef038a) (w 0x1a7c0f981d3064e 0x24cc31b88df135e 0x3d62cb81fb01ea 0x318447d81370ebd)) (q (w 0x1a7c0f981d3077e 0x165c0fd893311be 0x17f42ca801f032a 0x29e402480f301ea) (w 0x3b438381530886 0x54c07985990f36 0xf540768a330886 0x1a40fd80a3050a))) (q (q (w 0x5c00680ed0336 0x1a621f8afa803f 0x3182051c43f1021 0x6da079c84503f6) (w 0x12416588850c7a 0x73453c879d0db6 0x204407980c902e6 0x1a40fd81af1116)) (q (w 0x7c00b80ed087e 0x752079c1d100d3 0x5cc21f8a3307fe 0x3ce079801704fa) (w 0x208c3c581550f5d 0x2ec16f85b881eb 0xcb411f82470752 0x11ec2b585811c62)))) (q (q (q (w 0x14e451a8ccb0e56 0xc5418c8a330282 0x3d4302843f00ba 0x5cc0f380490302) (w 0x3240e181cd14f2 0x17f413e82851be6 0x7ec0b18169002e 0x26407d40bb81e6)) (q (w 0x74405d806881e7 0x2ee2cf886880d3 0xc5429c8893036e 0x223c02481550c7a) (w 0x22643bd81150f3e 0x32463081cd14f2 0x21240fd827d050a 0x1a600b80691026))) (q (q (w 0x33a064c4430f3d 0x40c68140cf995e 0x1341028539016a 0x3de0e88b430b6a) (w 0x10fc07b80cf0589 0x27f41228d4d049a 0x30c6b8827b047a 0x37e2067c069002e)) (q (w 0x24643e640fb9532 0x1ecc0ce81f6820b 0x2f20b9c17f1bee 0x21ec06b8173020a) (w 0x24407d863712de 0x204c08a81030f3e 0xb9a05ec43f002e 0x225c2cb86b30c3a)))))) (q (q (q (q (q (w 0x9144db8b43111e 0x226444981ef13fa 0x74413d804d050a 0x35c406784ef111a) (w 0x33e0348849007a 0x35c406780bd1739 0xf60348849007a 0x129429583351bf9)) (q (w 0x2f421f8884817b 0x2f6496826d0c3a 0x27a405e843f1101 0xf40e88153003e) (w 0x2f6101820503de 0x1de2067c43f051d 0x237c34f8309087e 0x38041d88e37019e))) (q (q (w 0x1c1c08a80a316de 0x74400b8153003e 0x2e74048827b007a 0x3dc2968d048147) (w 0x50415480471686 0x12fc05a803107a2 0x28c23a8b430b6a 0x2e74081816500d2)) (q (w 0xa0c12289fd1be6 0x283448c81608063 0x3502051c0310302 0x782067c4cb18ea) (w 0x16d425d83d106a6 0x281425084e3019e 0xb7466280230fde 0x8140b280170152)))) (q (q (q (w 0x28c6a6822d0482 0x31841018b9d0206 0xc60188181141a 0x9144db8b430179) (w 0xc4026828513fa 0x35a2018c1d102da 0x3c2026c03100d2 0x3b400f81af087e)) (q (w 0xf403481d1002e 0x50c140401f8062 0xc400f804d0186 0xa0200fc01700d2) (w 0xbd44484031802e 0x64460a850c807b 0x25c40d3404d8706 0x1dec3cf887b0362))) (q (q (w 0x1a6409875910d2 0x22143c2844d0ec5 0xd430587a910e6 0x1f41fb832700d2) (w 0x157c25381cf09b6 0x66403f8acd198a 0x19e460280c5098a 0x15fc5be80a90282)) (q (w 0x93c28682230206 0x2c00685fd0496 0xa1408a8753003e 0x2d244b38507009a) (w 0x1a601880170b42 0x21cc44284f30ec5 0xd4305833d0f52 0x21ec279889480fb))))) (q (q (q (q (w 0x1f43ac88690f3e 0x11c0168049087e 0x2d2400681030282 0x4541d485070b42) (w 0xf44151829d050a 0x7c00580170ea6 0x148459b86e4805b 0x32c2a781a305ea)) (q (w 0x223c44a88910b36 0x7c00688131126 0x11b451f4047802e 0x22cc37488bb04b6) (w 0xd4305833d103a 0xb41268223008e 0x141c00f800d1bde 0xff40be80170706))) (q (q (w 0xef42b585890bda 0xe0c02680691686 0x7c4b380310a0e 0xb62d08b49002e) (w 0x2a64018c09910d1 0x45414380ac808f 0x974333863d008e 0x1363ac80eb01ae)) (q (w 0x322034c20911b5 0x2c21f887b009a 0x13600b801f1026 0x1ccc46780ad0395) (w 0x273c05b407d81d6 0x25bc51d889102fa 0x734063823b0c6e 0x1dec08a827d0386)))) (q (q (q (w 0x3403e8209050a 0x224c00b88130016 0x5c400f81631672 0x88c12680910496) (w 0x25ea03ec02d009a 0x1f43cf80690206 0x7c0268223049a 0x32b2026c02d02c6)) (q (w 0x82c14281cd0886 0xb400f800b009a 0x4ac00581d8809b 0x7c006804d006a) (w 0x9f40ad4069805a 0x13401a80eb00d2 0xb6016801f001a 0x3404684430f51))) (q (q (w 0x110c034407d803e 0xb6026802d00fa 0x1363cf89e70069 0xf601a803d1025) (w 0x214034c1170ef5 0x21ec43489b30132 0x2c3ac8813087e 0xb44f48035009a)) (q (w 0x7c2218017001a 0x110c034804c80fb 0x2c3ac800d005a 0x61c1344069803e) (w 0x22440c98c3a80ff 0x97c11181a30496 0x1fc6b88a6704ba 0x18f406b807d042a)))))))) (q (q (q (q (q (w 0x21ec023863712de 0xb4221804d087e 0x204c005875900d2 0x21600b801f001a) (w 0x1f46b8814112c1 0x7c22180850016 0x21ec023863d00fe 0xb4221804d087e)) (q (w 0x1d6400b8813001a 0x26cc034801f0016 0xd1c6e74047805a 0x2c38381410422) (w 0x22ac0c3896712c2 0x3402380350c12 0x110c03e802d003e 0x68438c887680d3))) (q (q (w 0x20843b3878900d2 0x13402380350c12 0x5c006802d0886 0xc1a016c01f0016) (w 0x11e06b87071366 0xea4111822d00a1 0x11c66f85b51672 0x224443481a30132)) (q (w 0x1d643cf8d9110f6 0x594005800d1026 0x7c016844304f6 0x47c56f4047802e) (w 0x1da443c83631bb2 0xd430287af1046 0x34221827b008e 0x5c016801f0016)))) (q (q (q (w 0x13613d802c808f 0x1460b285fd18f5 0x232c1d482c310f1 0x47c1b180510696) (w 0x1c1c3b4888b0f5e 0x2c00680350c0a 0x11c026802d02ca 0x512034c017003e)) (q (w 0x1460b2805119be 0x1e7c00581590eb1 0xb40348d9100a2 0x136023804d003e) (w 0x13411685631671 0x7c2fe80691b22 0x110c023802d02ca 0x6843048812808f))) (q (q (w 0x10fc023404d94d2 0xb413d815a808f 0x10041824047808e 0x35c03580f880a3) (w 0x1ae0c08be080d3 0x8b42c183731815 0x1fe2d7837280fb 0x176a022c13d0089)) (q (w 0x22c02586ad029a 0x16742fa8513080e 0x27544b7862f0b32 0x35c5678637135e) (w 0x144447895f0ebe 0x20cc498859f0bea 0x7a2028c59f0f4a 0x9d402040858d32))))) (q (q (q (w 0x274c00f85fe8083 0x23621d80168117 0x9f439a85570115 0x28040bb8241156a) (w 0x1684127824d199e 0x1fd460140a38026 0x8cc37f832a8153 0x297443840ad8486)) (q (w 0xa3c31b89af10f2 0x2de08a80910f36 0x167c3e780511171 0x45404880ad016e) (w 0x231c203813880a3 0x1ea44428acb0f0a 0x1443db40ad8b8e 0x124665856b015a))) (q (q (w 0x70c53c81e71376 0x171c23d807d0152 0x22c5168afd0fc2 0xa1408a834f00de) (w 0x178c0da40518026 0x1bc0288b071996 0x2422028c08b0026 0x2fac149821b173e)) (w 0x16340098a2d0c1e 0x332c0ef81e30242 0x2c1c00980210302 0xfb))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,163425616528745694349412614150),(1,1026919682631073927),(3,1572993),(5,123160269013145),(6,1425454),(7,136901748482199),(8,10551749296938616569873),(9,136354341593216),(10,72543740508636459119542414),(11,123160269168827),(12,8486475161390424465556),(15,123160269168815),(21,1008911879848075295),(22,123160269168820),(23,9335065933273680707744),(24,1008859095169703959),(26,106111462809647),(27,133053390643369),(28,869283248903168134),(29,16241320023),(30,579423645352737340245814951983),(31,75264524615070225643348097),(32,136902151200928),(33,8412557568609952710808),(34,123708011569297),(35,123160269168769),(37,1414162721943052317),(38,74962034901242087692312619),(40,594278321361252122622122188928),(41,623996742093032377854448730280),(42,4564091869070516954134489620291728),(43,5111788738866246262220593204781250),(45,95206265867811681332355089),(47,41377110008946353102589952448674455694),(52,32342123247850964247633934),(53,133606166454447),(54,38689980096166527024496665),(55,15503589551),(56,20106906138682654987015912187284865038),(57,38689980181750314919845938),(59,7711639835105849180297),(61,28724166774),(62,41875590804627255061964640805520072832),(63,75264598438093461590319282),(64,8929061900173704495238),(65,316948316947814207631476908057),(66,1932094823784398874),(68,1008911880251703329),(70,14966857915),(73,708174850526816266358681362464),(74,24764219510),(75,123158188507169),(77,126455784022190),(79,15571148935),(80,999886538719502471),(81,8855437060612478386304),(84,70730573000521916825854124),(87,76473782548158868056572047),(88,9298280534813705658540),(89,119859653124189),(92,1139547611231699162),(93,123153289109600),(95,916111296626093113730287722546),(98,137455330025667),(104,1026919682631073959),(105,1126036812349587669),(106,36890093117074908406618362176585588758),(108,1135043456143466526),(109,1117024663882965179),(112,747788327911460538984306098190),(114,58337164316055273281372174),(115,711647911733485583),(116,136903694655654),(119,873794545783136407),(121,10551929440923711381518),(122,86447494099215536036773902),(124,1288047087694594062),(126,1288046537603203086),(131,138555110064257),(132,14899765390),(133,106390194929467234999074841),(134,1135026961186775067),(137,999886538786652295),(141,38689205305889981880049678),(144,76171514204273412018749620),(146,4612217496515100540957),(147,8412715218239430983822),(149,11611144321),(150,27808651527885493341773846),(151,37782879876057187534364701),(159,131953140752496),(162,9187568546273970995368),(164,16175112400),(165,2089335797133173826439968242941962),(167,14899871939),(168,38689980181750314919845970),(170,10551803340134145040398),(171,138005152481459),(173,138554573062273),(174,13020504198),(175,13020536966),(176,13020602502),(181,1121528260758724775),(183,107214464712872),(194,1035923583082487942),(196,1117024664687747178),(197,9150593965844059193473),(198,14508844018487257410486289),(199,1117024659587473438),(212,837765749569536142),(214,1292565532004048925),(216,86441406101644783734988825),(220,38689980177234069834883098),(221,623997044435203780252201066682),(222,14508844018487257410519057),(223,86447051377357768887238688),(228,12987084341976047943712),(233,12987084341976316444704),(242,1058448728514478215),(248,75264635376617605215723698),(249,12987084341976316379168),(254,9187577550722097668230),(268,3394610777814538207258),(271,1116998823010697336),(274,594281947880267333963476230187),(275,1558295504352788506),(276,38689980141187128122269722),(280,133053390684339),(281,4722897925219941531662),(282,14508844000472858901004302),(285,10551803340134145040406),(289,27717009526),(297,28992077942),(298,28186771574),(299,27918336118),(306,14508844018487257410519054),(308,28723642486),(310,28455207030),(324,4722897925219941564438),(325,132506721984685),(326,1032479775975996667271966056474),(332,9224430507026720178350),(339,4722897960957895114784),(345,105559223427099),(348,4722884455657577693222),(349,4722897971405067665490),(351,227057742012503),(355,864774693553692689),(356,4722897960958163550240),(358,75566534722570091492491406),(361,34155991763778151360233489),(364,576525627449294874),(369,1035937327380496551),(374,9187505493132019638466),(376,128657491853515),(381,73144734971140722647449642),(382,4722897934017108459558),(390,1080969473349263407),(423,96768768532615),(425,1080987070167130256),(427,999913480042758279),(428,9187564041576979849392),(430,1008928924963438639),(436,16242082003),(438,5091501378409574595391632447316161),(440,1094473127285817464),(445,16242155731),(446,604182447245213543775353888851),(451,1630343),(453,122059750490247),(459,10738720903),(469,12765628834200420605963),(471,136905507012789),(476,1121529913449103539),(478,9335174031211019157671),(527,1026944424327389378),(538,4929100956766594824765854548615199),(570,16712007861),(571,16242229475),(572,16242262243),(573,15705358563),(582,1139547058119966840),(596,8855148803289835233310),(601,111225898316026437949849648),(603,9298244509318174605513),(611,1080992019110232232),(612,1117020816129196200),(628,1062978720112394410),(643,139104932995265),(646,133053390684326),(648,1080994218401956012),(657,10671546392),(658,621521164393531007597332906014),(672,37783322706010695080042525),(676,194067762069530),(692,94909827478753528142299183),(702,16980467937),(706,76473524289237686672859340),(712,1135041812513849524),(713,9298244509318241714379),(755,1139548710609158337),(774,9335137990867651600585),(775,1035949973643051142),(780,129207314727054),(784,3547451),(798,3514655),(799,1013431976244936864),(803,139104933011672),(807,3481903),(809,316946806048744545341571121166),(815,3383611),(816,123709823656081),(826,129207382008018),(829,34760011924706101771681818),(833,122059079401547),(844,3514715),(849,129207314808974),(851,11946672280),(852,16107225200),(855,1097756),(860,126458938482893),(864,3416427),(866,3481963),(867,2974049),(871,1121529364297031849),(883,626472924218563573681246240962),(888,999887088878010513),(894,136355079839911),(899,138555109933185),(900,72542412077321079686029339),(902,16309272795),(903,127007552954503),(908,3209999204295301636121),(922,76171514204273412018692263),(942,8892326058356624605360),(991,15503999111),(996,14630830170),(998,15033483360),(1006,1414180314733232157),(1008,16980533470),(1012,1135006073687965820),(1015,1053944579131490446),(1086,1080962878159519856),(1127,8264925050529462878257),(1132,122059348320398),(1133,106114684543121),(1150,3481959),(1156,68916963049800270660255886),(1160,1026937277300359313),(1161,3547423),(1164,11745304711),(1179,11142315338119512449038),(1186,995401079087431770),(1188,136905372786861),(1193,132506252411040),(1195,999895335282401434),(1199,136904298733721),(1200,132504104542368),(1207,3416379),(1210,1572998),(1213,8855306445777454497936),(1214,8412728729038447321282),(1215,9335079445721628819616),(1217,9335079445720152416409),(1218,9335079445721964413122),(1219,139102919434394),(1236,9224425981983864504474),(1238,3547439),(1240,1121529912374952103),(1243,1040456871201611951),(1244,9298028306845622304814),(1245,96768768688287),(1252,96217939001494),(1253,16241918071),(1257,2048225),(1258,3416411),(1260,1053944579131293831),(1267,1117015863494451230),(1268,136355549806721),(1274,67103057725954976705020038),(1275,126457260597382),(1277,68917073707744515891708064),(1278,1482918),(1295,8929260061856380600488),(1298,106114617516174),(1302,2040037),(1303,132505715417264),(1305,138553499271261),(1308,1040453573673074823),(1309,1414189110826229786),(1310,3449203),(1323,3416435),(1327,999913478230827143),(1329,11946606631),(1331,16912957609),(1332,9150639005139001606187),(1333,1085492868750647490),(1334,87971601760391),(1340,11745468558),(1341,1094497869652377696),(1350,1711436585461702748),(1351,12886204559),(1352,67103463612887336456732814),(1353,999913479774462087),(1357,13577366650333239574576),(1359,8412584591307564245134),(1368,8634076145474074149062),(1370,810746350761476216),(1371,9150598492535645274264),(1377,1589382),(1379,4929190102657770195420293478498458),(1390,157783878352922),(1393,13356005721448725102666),(1395,132506252296327),(1400,16309272763),(1402,166579971440682),(1404,67103057725954977309114512),(1406,16309379294),(1411,16241868966),(1413,106114214789265),(1414,1035925232752582790),(1424,122059750981767),(1425,11342651527),(1434,8855274904080005603375),(1435,1950091077466054698),(1436,126455783997608),(1441,1121530463741853863),(1447,1080992019110232231),(1456,12765561280205473407007),(1460,9187577552375861838018),(1461,1139544312227045589),(1468,626472924365948353644418375847),(1470,139104933011688),(1481,106664440488106),(1485,36573216146123571549315086),(1490,10551929440373620023313),(1492,76473782561672416254984396),(1497,1359923),(1498,1008911880251637793),(1499,1080966175754420251),(1528,9187505488733100589209),(1537,8412526042313250930856),(1539,15772401851),(1541,136905506881717),(1547,97867676196999),(1550,127003861852295),(1551,1094503917571063974),(1556,16980467934),(1561,9187564044322335940742),(1571,9298172445126194438304),(1574,106664440488102),(1581,2810221966267267623223936574239303093368438978),(1585,13355929156955920621615),(1600,16980361403),(1604,132506722246832),(1615,138004951105702),(1622,8892393589807892381848),(1625,1925339),(1630,16980484318),(1631,76472970675214403706912936),(1633,16175112368),(1634,1171591),(1637,1121530463741403303),(1638,810742502202335366),(1640,7121168378859754864656),(1645,16309248159),(1647,136905574195431),(1649,13020553383),(1650,1433759),(1653,1089973376485998742),(1655,1135044011537268886),(1657,1116991675178483832),(1660,103372086810108639601950742),(1662,1135012665723953243),(1665,1085482419967213720),(1673,1130536563014795433),(1674,5111788739168846679002580421804201),(1693,16308985991),(1694,1026923530921762951),(1697,9187491977931131117702),(1706,1135044011537268916),(1718,1053900590880645147),(1720,1008905284121591904),(1726,837756402310529047),(1733,70727990267133884027461647),(1734,9335061413727980290144),(1736,134705208270944),(1744,11141324935),(1745,15503401095),(1748,1040453573673099399),(1750,7121285480151480852614),(1751,1085496717913841799),(1754,123709554950289),(1772,9298212957725321977899),(1773,1414189110826254383),(1778,9335174029561080225960),(1783,16242229367),(1787,96218677297287)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1428847 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x332c0f1858b153d 0x4c516807d160e 0x78c2c18a9e80fb 0x1f41b8824b1996) (w 0x28c02881ff03f6 0x1460098a2d0b42 0xc8a03ec02102bd 0x1f2045c32505fe)) (q (w 0x126400a407d8212 0x5600985b50b66 0x1b3431e852b037d 0x3332051c24304d2) (w 0x1f6010817b00fa 0x2d0c0b185e30501 0x4c03e80ad9672 0x25ea03ec5ff048e))) (q (q (w 0x560b28245002a 0x7c405bc03b10d1 0x2f62da85b3092e 0xa2405e8583016d) (w 0x3344409877b018e 0x19c0098115027a 0x14ac05e8094816f 0x1264191832705da)) (q (w 0x11d40f785b50946 0x4c5168285048a 0x2da04ac109006a 0x25601a80950262) (w 0xd1433081271b69 0x5404a8893027a 0x28b403e8165030a 0x24400680350026)))) (q (q (q (w 0x350a00ac2470042 0x91c056407d826a 0x25ec0808064812b 0x252032c02102f6) (w 0x2560328b43048a 0x2b601a813d0f99 0xa1403a814f02c1 0x254010800d015a)) (q (w 0x1d600980150bfe 0x2c2c14281c71999 0x25403a80ad016f 0x4c01085ff002a) (w 0xdc45834015801a 0x168446d820f0412 0x71c1b840758496 0x16845858285160e))) (q (q (w 0x376c53d40958496 0x25bc056c813160e 0x204c3bd823b0c6e 0x25408a813d19a2) (w 0x24401a806700ea 0x1d6009824b0446 0x242204ac1ad0475 0xf0c0028cc50046)) (q (w 0x28b40ab85b503fa 0x1609a85ff0026 0x336c44c8a331519 0x63437f879f0fc2) (w 0x224405681a30cbe 0x204c3998893119e 0x4545838afd000a 0x92c1118091006a))))) (q (q (q (q (w 0x16006801500ea 0x25ec58381970771 0x92c03a8005050a 0x160068013002a) (w 0x1c7438d81b101cd 0x193c31e81dd009e 0x89412d86650cce 0x38200ac4a9166a)) (q (w 0x1e9a03ac1d71b16 0x25bc6ed825d1ada 0x8d203ac0750c9a 0x1c9c3c9804f1afa) (w 0x4d400a8075015b 0x2ad200ac115027a 0xa140c88075838e 0x88c0b885a1002a))) (q (q (w 0x1ddc02780f2802b 0x2f63b5871d0e86 0x93c006823d0029 0x14009895f049a) (w 0xa140c8897a802b 0x32659a80ac8187 0x194c051803b01cd 0x128c24c89f5064e)) (q (w 0x21ca065c171001a 0x128c06580a30076 0xee24c89f5064e 0xb64333863d0125) (w 0x32401d870904ba 0x5c400680c3022a 0x60c659895f0446 0x93457e873519de)))) (q (q (q (w 0x1412780150afa 0x18fc4fd403b8026 0xea049c13d068a 0x126404980c3026a) (w 0x2bf439a8cef0976 0x93c51680150afa 0x560098005049a 0xb6433385410109)) (q (w 0x21ec44a80cd0fba 0x32cc57e88991466 0x75a01dc77b1852 0xec44881a315ea) (w 0x93c0b888cf006a 0x204c002824d0446 0x3401a80151126 0xec09886f08077))) (q (q (w 0x8f403a403b800a 0x1d62d082851616 0x88c018c0310129 0x204c3cf877b049a) (w 0x4dc3ac81150076 0x4c002824d00ea 0x2160068035002a 0x194431e81550ef5)) (q (w 0x233c08a804f03b6 0x1e7c04280c30e66 0x5440988930076 0xd4002824f02e2) (w 0x2da002c051001a 0x1264049401584f6 0x2dc04d83c908ea 0x11409e82851b6a)))))) (q (q (q (q (q (w 0x92c1268021145a 0x56c01c80148077 0x92c12680210076 0x181c6794015800a) (w 0xe613d827d10fa 0x27a4083813d1616 0x199c31e81be8077 0x88c40e8bb704ba)) (q (w 0x1d40988137022a 0x116002803b002a 0x1dec66880310eb1 0x4c4022860b1026) (w 0x1d408a8137027a 0x19c01d80150446 0x2de41264015800a 0x33e2018c165049e))) (q (q (w 0xda41f98b370d1e 0x50444880ff0346 0x30a403e88cf1026 0x17bc2c483a9016a) (w 0x2d0c1de85b90bc6 0x5ec0c9800d0186 0x182c00a817702f2 0xee0188091000a)) (q (w 0xabc09a80df130d 0x11ec05c80d307a2 0x16f406281671852 0x2d416d84bd0afe) (w 0x2df40cb8647050a 0xc401d80458a1a 0x114127403182ca 0x5e4354403b82ca)))) (q (q (q (w 0xc653380310076 0x107c23385e90bfd 0x30a42c2850c8077 0xa140c8803b0552) (w 0x41c4f4886102ca 0x1f8401b404582ce 0x29a40fa81bc806f 0x31c6148037001a)) (q (w 0x45409a87890f5a 0x181c410873f008a 0x1432022c10713d2 0x30c288803b16d6) (w 0x30a44c18135156e 0x2edc56e81548077 0x63c08e804f0f0a 0x62400681a30076))) (q (q (w 0x260c3b18c29006e 0x11440e88590e76 0x59c01889e9020e 0x54002816502c6) (w 0x9ec13e887c8063 0x1401c8106806f 0x126434140398062 0x22146aa840716c2)) (q (w 0x9346598afd00ca 0x88c45d824b1672 0x25bc4ea804b1476 0x3402780f90c6e) (w 0xa3201dc8c70e76 0x22ec4428637080e 0x15ac57e85c701f2 0x29e45a181210092))))) (q (q (q (q (w 0xec0fd806f189a 0x4d43c287a9176e 0x20740b4812b022a 0x231c0ad85ff10b2) (w 0x24404a403b806e 0x116125824f0446 0x2d0c176849915f1 0x4fc12285b50b66)) (q (w 0x216451687a9008a 0x1d8c39d87850246 0x5ac4fe404592be 0x21f4022813512f6) (w 0x207401b815b0076 0xe40188015000a 0x60c13e8ccc806f 0x9ec3f0850d143e))) (q (q (w 0x9ec286403b8062 0x202022c7e10302 0x1f840228de50006 0x28b4018803b04fa) (w 0x338c62640038072 0xee0e888651372 0xebc12582db169d 0x2d0a022c22d1816)) (q (w 0x9040dd4051848a 0x114028824b01d2 0x26dc037403b8076 0x2c1a01dca2d0076) (w 0x2bf432781db02e2 0x99407a8dd90c76 0x1e2c3d780c7009e 0x25ec0fa8115026a)))) (q (q (q (w 0x208c3a0803b001a 0xdc301800302b6 0x1400a80310072 0x21ec097877a8007) (w 0x1630288131122 0x3764445810d0431 0x183c17080051046 0x28cc6568101014e)) (q (w 0x171c01f80b5039a 0x1434105812b15fa 0x337c2da89fd156a 0x1684125824f02ae) (w 0x1a2002c0030bfe 0x1d04460888b009e 0x16c44440159046 0x1804410873f0ad2))) (q (q (w 0x36457e85c7002a 0x25bc5d9804a802b 0x1e2402781550c6e 0x45430088210e7e) (w 0x1c1c09a80d9027a 0x24403888788063 0x2334659888b049e 0x1e2c09d87691196)) (q (w 0x45409e8741009e 0x152c5cd8878806f 0x7bc29c84ef18c6 0x23046ec893704c2) (w 0x25bc360864f006e 0x31c07a86370c76 0x232c3b4878b009e 0xc446688230e82))))))) (q (q (q (q (q (q (w 0x4ec09a80d9002a 0xd0c2ff8115027a 0x18043f440158e0e 0x27f401bccf30063) (w 0x254c233875d0416 0x1c1c1a1814f002a 0xf2002c003000a 0x15741b6888f0176)) (q (w 0x88c01a823115fa 0x17fc0ab85b519be 0x1412589fd0026 0x137c2c940058006) (w 0x337c59c40158642 0x333201cc23d048a 0x93459c80211292 0x171c19c805e8077))) (q (q (w 0x51429c8cc515fa 0xa2c4a481cd1866 0x16842ff803b156a 0xec10580d08077) (w 0x14d201cc039145a 0x109c4fd830b0932 0x745868057188e 0x254c31f8467024e)) (q (w 0x2f201dc3430292 0x76c328863d02aa 0xf40248014807b 0x2be437e8535015a) (w 0x45409d813501b2 0x340f782150076 0x1c1c1a181710bfe 0x119a00ac0390026)))) (q (q (q (w 0x12dc02b809300aa 0xc0c26f81851562 0x1bf4191831b003a 0x52400a8c890a72) (w 0x4c3838343029e 0x342ff80050072 0xb8c54940058006 0x1c1c0094015830a)) (q (w 0x165338004803b 0x258413e827b0315 0x182424640398a0e 0x179a01dc5070026) (w 0xec2ff81651a26 0x4dc399403b8fc2 0x1c640728759009e 0x29c675403d818e))) (q (q (w 0x57201fc16502f2 0xf44f3803f1092 0x4c01c821110d2 0xc3f088130a0e) (w 0x3401d877b1b1a 0x141c0098c29009a 0x1413e8003000a 0x119c30689848077)) (q (w 0xd0c0a4897f005e 0xa0c65e8538805f 0xd0c0a7802f0686 0x1600180050076) (w 0xc8a01dc27d197d 0x27dc681814100ba 0x12fc67285b5016a 0x11d4122817f049a))))) (q (q (q (q (w 0x1bc14289fd047a 0x46a01ec01d040a 0xfc43e486af0c0a 0x219442480df0f32) (w 0xf1c5f88429052a 0x211404880d4807f 0x29ac126880d1092 0x28cc29285810aae)) (q (w 0xa845c940458ba2 0x1aba025c5c70b22 0x29ac4328849024a 0x174402285810bea) (w 0x13a401f85b50096 0xc9c19c83110626 0x1240308539195a 0x70c53c81cd1376))) (q (q (w 0x17fc01e8c030516 0x1bc661803b003a 0xf61028285022a 0x327c00980af0e0d) (w 0x2a457e86cf08ee 0x5940b18177144a 0x8140378cc3007a 0x299c27e80a8807b)) (q (w 0xfe1028cc302ca 0xa9451782d118b5 0x330c27f8b690992 0x1161a185391912) (w 0x16d42ff807f0ba1 0x11423d805306b2 0xec601823d048a 0x53c29c81cd007e)))) (q (q (q (w 0x1bc01e83431912 0xc00282051986 0x4b4111837c8007 0x1dec5198117012a) (w 0x21a413d809910f6 0x3644221843f0f3e 0x2c01a88130eb2 0x7c023802d001a)) (q (w 0x3202001c0030876 0x17fa002c003002e 0x64c6aa400b802e 0x99c1388d710496) (w 0x172400b801d04e6 0x56c00680350016 0x36b2005c003000a 0x2c4125817702fe))) (q (q (w 0x74516800b04e6 0x160018017000a 0xc002843b01b5 0x257c13386a68017) (w 0x2c2ff8041026a 0x16002843b0006 0x2e125800f049d 0x26c45788459002d)) (q (w 0xc139800b0082 0x3c3678dac801f 0x28b400582731a7a 0x72005c0050006) (w 0x3e00580031902 0x5e1388031043d 0xdc0b6822b0085 0x345200ec01304e6)))))) (q (q (q (q (q (w 0x173400e81650422 0x4ec00585ff0b86 0xc139800f026a 0x5bc017400f800a) (w 0x9cc00b827b0072 0xc009800f12c2 0xa002c00b000a 0x234002400b811a)) (q (w 0x2c2ff40058006 0xe00180050b92 0x2ed4094852314d9 0x25d2002c1150e52) (w 0x20aa005cd3b0006 0x20cc4148839017e 0x28f4007cdef106a 0x1cc41c401384aa))) (q (q (w 0x5e00388351066 0x1dcc3ca81190e51 0x7e0238006803b 0xaa016c44312ad) (w 0x7c1ae402b8156 0xbe2218112803f 0x6e2018c53f05f5 0x47c04140358b3a)) (q (w 0xe62e58298806f 0x1d3a01dc0070869 0x33f4415403d8216 0xfd41bd83f8807f) (w 0xc8452f8a908083 0xb2021c0630886 0xb641389c901de 0xb406e806313b1)))) (q (q (q (w 0x6742a481f2808b 0xfec4be81ed105a 0x186433a8327004a 0x1c08a80450d46) (w 0x3040318831104e 0x11601680dd1012 0x8401186190fdd 0x3740228a6d0043)) (q (w 0xb64ba8063005a 0x11641380ef1391 0x36bc110816504fd 0x641d482a6808f) (w 0xd4c1108165011e 0x20a42cf8327000e 0x11da00cc82d1066 0x14c453584e506ca))) (q (q (w 0x1e402381470032 0x940f587ef0352 0x10c46c83250582 0x25d401683e907d6) (w 0x110c418882701ba 0x66022811500c6 0x44406e802112e9 0x18c2218019021e)) (q (w 0x20b400289748033 0x8648c8ac2800b 0x20dc41984b31075 0x172c1664025800e) (w 0x10e21d801e805b 0xfa016c02d1055 0x9a01fc5c70b7a 0xe5c3878da300ee))))) (q (q (q (q (w 0x60c0018a8f014e 0x7c00640458582 0x157403085ff13a6 0x12840018251004e) (w 0xb4a023c2c10306 0x341d9834f03de 0x128c21d801f105a 0x1d3c04f84b5106e)) (q (w 0x20cc2cc883b1b46 0xbc2024c0030b3e 0x124192808b0e1a 0xcc08e80470036) (w 0x60c60f8da30e9e 0x27c25e84bb0582 0x166441d859f1066 0x72200dc0030e52))) (q (q (w 0x22426b83b30d8e 0xd1417081a3105a 0x20243f7800d064e 0x1c0058da9064a) (w 0x1d3c02c84a108d6 0x60c60f8835183a 0x1fba019c0030582 0x10ec00f800d00d6)) (q (w 0x1e5400d80590066 0x307c25d84bd008a 0x20cc0c182c1013e 0x16644e5859f1076) (w 0x6e00189751052 0x3401080370e9d 0x7c3ca882d1056 0x1c221843b087e)))) (q (q (q (w 0x1a7a00fc003104e 0x2241d981c9057e 0x3ac00380a50e9e 0x1b2010c003105a) (w 0x92015c0070056 0x20f4277851d0dce 0x5c457184d30922 0xa4419802708da)) (q (w 0x1b14015874f183a 0xbc413686cd11fa 0x20c400384cd057e 0x8441682e1104e) (w 0x8602c8003106e 0x9a434c82b3044d 0x20d4177882b06b6 0x20e417080070042))) (q (q (w 0xd1c1a083450006 0x22c1928323064e 0xc4ba801f00b2 0x20a44ba801b070e) (w 0xb8401840218006 0x20d419381a31642 0x344048039054e 0x20e4003801901ba)) (q (w 0x20ac059867a804b 0xb044198477004a 0xecc06088390562 0x9641480a10e9e) (w 0x941918327054d 0x4cc3a7882d0766 0xe5c050802f022a 0x1c0108795014e)))))))) (q (q (q (q (q (q (w 0x25d400d801f00b2 0x2b1a010c0031052 0x1e5401d882b0d72 0x3411480c1005e) (w 0x1c26687ef08f6 0x2c40488271062 0x9612882230006 0x8c0128afd1069)) (q (w 0xd1451c8323057a 0x20a400f8059105a 0x5e400a40258006 0xd1451c802502fe) (w 0x20a400f8059105a 0x36843a740258006 0x3041118228804f 0xa6053802f04a2))) (q (q (w 0xe5c05081150079 0x16da01bc003000e 0xea41d8883b0b02 0x25c0e440398006) (w 0x1d3c59184c70072 0xdc3ca80330056 0x7c00382430d3e 0x24441a08327088a)) (q (w 0xc1a388271062 0x7c1c5800312ea 0x164414801b004a 0x7e010800312ea) (w 0x2a6a010c0030085 0xb22012c837061a 0xd0c4168005007e 0x1f842ff883d004a)))) (q (q (q (w 0xc00382430d9a 0x287a012c3270042 0x20ec59185b50b1a 0xea41d983b10e9e) (w 0x29ac4168005054e 0x209c41880070686 0x2762002c3270006 0x1c014402b80c2)) (q (w 0xb1c11940298006 0xc0038091014a 0xa43ca804f049e 0xa600188351012) (w 0x5418680250009 0x5c40c1817905fa 0x7440d180210052 0x20d44048729000e))) (q (q (w 0xac00640058006 0x160018975000a 0x1e5400ac0a7005d 0x9600180c101ae) (w 0xa605380e31391 0x9843a78223182d 0xc4898621174a 0x9a015c253033a)) (q (w 0x984333863d174a 0x67440487290446 0xc4ba817f1bee 0x1ca4003802a804f) (w 0x25d40bf8df71012 0xa44ba402b8006 0xac3ca40298006 0x942014c0030052))))) (q (q (q (q (w 0x18643ca8023004e 0x1840bf80290032 0x66002800312ea 0x20c406080250059) (w 0x18400c8003104e 0x14001880912ea 0x9e0108afc8033 0x89c17083870649)) (q (w 0x1a64013883906b6 0x94010800704d2 0x3400188091056 0x1400c8cb3198a) (w 0x301a002c00312ea 0x7c002800d0042 0x6600188290036 0x25d400c806103c9))) (q (q (w 0x20a400d801f000a 0x443ca40198006 0x1ca406080dd003a 0x52c2b989448023) (w 0xe6c1c882b903a6 0x1a7c412882f0466 0xfec1af8007057e 0xf540018795003a)) (q (w 0xfcc00a8795009e 0xc41aa819f034a 0x88c1708553002e 0x173c00889a90082) (w 0x295c03d863d0e52 0x20cc236800704ae 0x20e44ba84790f7e 0x1400680210016)))) (q (q (q (w 0x20d4414801b003e 0xd5a008c0030032 0x2b9c2e18ba9066e 0x101c170882d107a) (w 0x89c3b983fb0166 0x29c00a80c1006a 0xd6c003804f0f2a 0x2c41c88291056)) (q (w 0x76a00bc0030042 0x20b4573830d14c6 0xd411380b305c2 0x1c05380150182) (w 0x2c41c882b06b6 0x27407e40158006 0x1e541d58001010e 0x15ac11b8017002a))) (q (q (w 0x20ac111835b0576 0x20cc2368011001e 0x1a644d68a570f7e 0x1ec12982570c7a) (w 0x34005883908f2 0x243dc8825000e 0x1412c872912ea 0x20d4414801b003e)) (q (w 0x17ca006c0030032 0xfec2ea883d0b86 0x135404384ef006a 0x9b417286c50002) (w 0x15143df88330062 0x2094003883908f2 0x96400488290f72 0x15ac001882b106a)))))) (q (q (w 0x37dc0ce800b046e 0x1efc009400182fe 0x1c000800b08f2 0x54441940018006) (w 0x1c41c84790f7e 0xd6c0008003106a 0x20a44158d3b1072 0x8c12440018006)) (q (w 0xb84020832504d6 0x11e43df88330062 0x10fc2e7800b1072 0x5fc6fb819d0002) (w 0x6441a800d00c2 0x25d400d801f000a 0x180071052 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h31 h32 h55 h61 h69 h73 h78 h91 h92 h94 h95 h103 h107 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1428847 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4030,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1215,Z2332,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z408 1),Z4127,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u94 (R Z1551 u78 78) 94),(R u34 (R u18 Z2561 18) 34),Z3670⟩,⟨Z755,(R u98 Z1936 98),Z2783,Z3874⟩,⟨(R u91 Z961 91),(R u98 Z2157 98),Z2994,(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4063,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1234,Z2367,Z3339⟩,⟨⟨Z543,Z4144,Z543,Z543⟩,(R u98 Z1732 98),(R (R Z2646 u119 119) u123 123),Z3759⟩,⟨Z786,(R (R u103 Z2008 103) u119 119),Z2874,Z3898⟩,⟨Z1037,Z2192,Z3071,Z3973⟩⟩,⟨⟨⟨Z261,(R Z4082 u107 107),Z261,Z261⟩,(R u82 Z1323 82),(R u127 Z2424 127),Z3488⟩,⟨⟨Z618,Z4161,Z618,Z618⟩,(R u103 Z1791 103),Z2691,Z3803⟩,⟨(R Z825 u78 78),(R u103 Z2044 103),Z2915,Z3917⟩,⟨(R u82 Z1103 82),Z2243,(R u127 Z3153 127),Z3992⟩⟩,⟨⟨⟨(R u103 Z345 103),Z4100,(R u103 Z345 103),(R u103 Z345 103)⟩,(R (R Z1473 u31 31) u61 61),Z2479,Z3591⟩,⟨(R (R (R Z666 u69 69) u73 73) u78 78),Z1852,Z2736,Z3839⟩,⟨(R u82 Z903 82),Z2083,(R Z2959 u123 123),Z3935⟩,⟨Z1158,(R Z2300 u61 61),Z3209,Z4012⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4050 u32 32),Z88,Z88⟩,Z1222,Z2341,(R u63 Z3270 63)⟩,⟨⟨(R u1 Z426 1),Z4131,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3719⟩,⟨Z768,(R u98 Z1943 98),Z2793,Z3878⟩,⟨(R u18 Z974 18),(R u98 Z2163 98),Z3003,(R Z3959 u78 78)⟩⟩,⟨⟨⟨Z172,(R (R Z4068 u32 32) u107 107),Z172,Z172⟩,(R Z1259 u27 27),(R Z2381 u78 78),Z3397⟩,⟨⟨(R (R Z560 u73 73) u107 107),Z4149,(R (R Z560 u73 73) u107 107),(R (R Z560 u73 73) u107 107)⟩,(R u98 Z1739 98),Z2655,Z3763⟩,⟨Z795,Z2025,(R Z2883 u55 55),(R Z3903 u32 32)⟩,⟨Z1053,Z2223,Z3093,Z3977⟩⟩,⟨⟨⟨Z300,Z4086,Z300,Z300⟩,(R (R (R u91 Z1388 91) u92 92) u95 95),Z2454,Z3524⟩,⟨⟨Z622,Z4165,Z622,Z622⟩,(R u34 Z1810 34),Z2697,Z3809⟩,⟨Z830,Z2051,Z2928,Z3921⟩,⟨(R u82 Z1114 82),Z2266,(R u127 Z3163 127),Z3998⟩⟩,⟨⟨⟨Z363,(R Z4115 u107 107),Z363,Z363⟩,(R u94 Z1483 94),(R Z2486 u128 128),Z3596⟩,⟨(R Z695 u30 30),(R u103 Z1880 103),(R Z2749 u119 119),Z3848⟩,⟨(R u82 Z910 82),(R (R Z2114 u73 73) u107 107),(R Z2964 u123 123),Z3939⟩,⟨(R (R Z1179 u95 95) u119 119),Z2320,(R u94 Z3213 94),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4055,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1226,Z2345,Z3321⟩,⟨⟨Z512,Z4136,Z512,Z512⟩,(R u98 (R u65 Z1689 65) 98),(R Z2616 u55 55),Z3733⟩,⟨(R Z775 u95 95),(R u103 Z1988 103),Z2802,Z3882⟩,⟨(R u82 Z997 82),Z2174,Z3016,Z3963⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4072 u32 32),(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1286 u73 73),(R u63 Z2392 63),Z3456⟩,⟨⟨Z574,Z4153,Z574,Z574⟩,Z1746,Z2671,Z3773⟩,⟨Z811,Z2029,Z2901,Z3908⟩,⟨(R Z1072 u69 69),Z2229,(R (R Z3118 u123 123) u128 128),Z3981⟩⟩,⟨⟨⟨Z314,Z4092,Z314,Z314⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2459,Z3542⟩,⟨Z631,(R u98 Z1828 98),Z2710,Z3828⟩,⟨(R u18 (R u1 Z840 1) 18),Z2057,(R Z2935 u61 61),Z3926⟩,⟨Z1129,(R Z2271 u107 107),Z3175,Z4004⟩⟩,⟨⟨⟨Z385,(R Z4119 u107 107),Z385,Z385⟩,(R u94 Z1527 94),Z2513,Z3633⟩,⟨Z729,(R Z1903 u69 69),Z2755,Z3859⟩,⟨Z917,(R u34 Z2126 34),Z2969,(R Z3945 u78 78)⟩,⟨Z1185,Z2324,(R u94 Z3223 94),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4059,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1230,Z2357,Z3328⟩,⟨⟨Z519,Z4140,Z519,Z519⟩,(R u34 Z1719 34),Z2630,Z3739⟩,⟨Z779,(R u103 Z1999 103),Z2870,Z3886⟩,⟨(R u82 Z1012 82),Z2181,(R u63 Z3024 63),Z3968⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4076 u32 32),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1303 18),(R u127 Z2411 127),Z3463⟩,⟨⟨(R Z614 u92 92),Z4157,(R Z614 u92 92),(R Z614 u92 92)⟩,(R Z1769 u39 39),Z2680,Z3787⟩,⟨Z821,(R u103 Z2040 103),(R (R Z2909 u119 119) u128 128),Z3913⟩,⟨(R u18 Z1077 18),Z2236,(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z3987 u32 32)⟩⟩,⟨⟨⟨(R u103 Z333 103),Z4096,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1447,Z2468,Z3561⟩,⟨Z639,(R u98 Z1838 98),Z2731,Z3832⟩,⟨(R u82 (R u65 Z866 65) 82),Z2067,Z2946,Z3931⟩,⟨(R (R Z1153 u31 31) u55 55),Z2283,(R (R Z3199 u30 30) u61 61),Z4008⟩⟩,⟨⟨⟨Z399,(R Z4123 u107 107),Z399,Z399⟩,(R u94 Z1535 94),Z2539,Z3644⟩,⟨(R Z748 u31 31),(R u34 Z1916 34),Z2767,Z3863⟩,⟨(R u91 Z951 91),(R u98 Z2145 98),Z2989,(R Z3951 u78 78)⟩,⟨Z1201,Z2328,(R u63 Z3242 63),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4031,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1216,Z2333,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z414 1),Z4128,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u94 Z1646 94),(R u98 (R u82 Z2577 82) 98),Z3697⟩,⟨Z757,(R u98 Z1937 98),Z2787,Z3875⟩,⟨(R u91 Z963 91),(R u98 Z2158 98),Z2995,(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4064,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1235,Z2369,Z3341⟩,⟨⟨(R u91 Z544 91),Z4145,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u98 Z1735 98),Z2647,Z3760⟩,⟨Z788,(R (R u103 Z2009 103) u119 119),Z2875,Z3899⟩,⟨Z1038,Z2193,Z3074,Z3974⟩⟩,⟨⟨⟨Z262,Z4083,Z262,Z262⟩,(R u94 (R u82 Z1331 82) 94),(R u127 (R u103 Z2428 103) 127),Z3489⟩,⟨⟨Z619,Z4162,Z619,Z619⟩,(R Z1796 u107 107),Z2692,Z3805⟩,⟨(R Z826 u78 78),(R u103 Z2045 103),Z2916,(R Z3918 u78 78)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2261,(R u127 Z3154 127),(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u103 Z346 103),Z4101,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u94 Z1478 94),(R Z2482 u128 128),Z3593⟩,⟨(R (R (R Z669 u69 69) u73 73) u78 78),Z1860,Z2745,Z3840⟩,⟨(R u82 Z906 82),Z2088,(R Z2960 u123 123),Z3936⟩,⟨Z1161,(R Z2302 u61 61),(R u94 Z3210 94),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4051,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1223,Z2342,(R u63 Z3272 63)⟩,⟨⟨Z460,Z4132,Z460,Z460⟩,(R u34 (R u1 Z1666 1) 34),Z2594,Z3721⟩,⟨(R Z771 u95 95),(R u98 Z1948 98),Z2794,Z3879⟩,⟨(R u18 Z981 18),Z2171,Z3004,(R Z3960 u78 78)⟩⟩,⟨⟨⟨Z184,(R Z4069 u32 32),Z184,Z184⟩,(R u91 Z1262 91),Z2382,Z3399⟩,⟨⟨Z565,Z4150,Z565,Z565⟩,(R u98 Z1740 98),Z2656,Z3764⟩,⟨Z808,Z2026,(R Z2884 u55 55),Z3904⟩,⟨Z1058,Z2224,Z3094,Z3978⟩⟩,⟨⟨⟨Z302,Z4089,Z302,Z302⟩,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2456,Z3536⟩,⟨⟨Z625,Z4166,Z625,Z625⟩,(R u34 Z1813 34),Z2699,Z3823⟩,⟨(R u18 (R u1 Z833 1) 18),Z2052,Z2932,Z3922⟩,⟨(R u82 Z1115 82),Z2267,(R u127 Z3164 127),Z3999⟩⟩,⟨⟨⟨Z374,(R Z4116 u107 107),Z374,Z374⟩,Z1490,Z2488,Z3613⟩,⟨Z724,(R u103 Z1881 103),(R Z2750 u119 119),Z3849⟩,⟨(R u82 Z912 82),Z2117,Z2965,(R Z3940 u78 78)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2321,Z3220,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4056,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1227,Z2348,Z3323⟩,⟨⟨Z513,Z4137,Z513,Z513⟩,(R u98 (R u65 Z1692 65) 98),(R Z2620 u55 55),Z3735⟩,⟨(R Z776 u95 95),(R u103 Z1991 103),Z2804,Z3883⟩,⟨(R u82 Z1000 82),Z2175,Z3017,Z3965⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4073 u32 32),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1288,(R u63 Z2394 63),Z3458⟩,⟨⟨Z596,Z4154,Z596,Z596⟩,Z1754,Z2673,Z3774⟩,⟨Z812,Z2030,Z2904,Z3909⟩,⟨(R Z1074 u69 69),Z2230,(R (R (R Z3119 u92 92) u123 123) u128 128),Z3982⟩⟩,⟨⟨⟨Z317,Z4093,Z317,Z317⟩,Z1410,Z2460,Z3543⟩,⟨Z632,(R u98 Z1829 98),(R (R Z2721 u55 55) u61 61),Z3829⟩,⟨(R u82 (R u65 Z859 65) 82),Z2063,(R Z2938 u61 61),Z3927⟩,⟨Z1130,(R Z2273 u107 107),Z3177,Z4005⟩⟩,⟨⟨⟨Z387,(R Z4120 u107 107),Z387,Z387⟩,(R u94 Z1528 94),Z2525,Z3637⟩,⟨Z735,Z1905,Z2757,Z3860⟩,⟨Z924,(R u34 Z2132 34),Z2972,(R (R Z3946 u32 32) u78 78)⟩,⟨Z1186,Z2325,(R Z3224 u128 128),(R Z4023 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4060,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1231,Z2358,Z3333⟩,⟨⟨Z521,Z4141,Z521,Z521⟩,(R u34 (R Z1729 u2 2) 34),(R (R Z2641 u119 119) u123 123),Z3741⟩,⟨Z781,(R (R u103 Z2005 103) u119 119),Z2871,Z3895⟩,⟨(R Z1021 u92 92),Z2185,(R u63 Z3029 63),(R Z3970 u107 107)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4077 u32 32),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1308 18),(R u127 (R u103 Z2416 103) 127),Z3464⟩,⟨⟨(R Z615 u92 92),Z4158,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u103 Z1778 103),Z2681,Z3789⟩,⟨Z822,(R u103 Z2041 103),(R (R Z2910 u119 119) u128 128),Z3914⟩,⟨(R u18 Z1082 18),Z2239,(R (R Z3123 u92 92) u128 128),(R Z3988 u32 32)⟩⟩,⟨⟨⟨(R u103 Z335 103),Z4097,(R u103 Z335 103),(R u103 Z335 103)⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2472,Z3582⟩,⟨Z643,(R u98 Z1839 98),Z2732,Z3833⟩,⟨(R u18 (R Z900 u2 2) 18),Z2076,Z2947,Z3932⟩,⟨(R (R Z1154 u31 31) u55 55),Z2294,(R (R Z3200 u30 30) u61 61),Z4009⟩⟩,⟨⟨⟨Z401,Z4124,Z401,Z401⟩,(R u94 Z1539 94),(R u34 (R u18 Z2551 18) 34),Z3651⟩,⟨(R Z749 u31 31),(R u34 Z1918 34),Z2768,Z3866⟩,⟨(R u91 Z952 91),(R u98 Z2148 98),Z2990,(R Z3952 u78 78)⟩,⟨Z1210,Z2329,(R u63 (R (R (R Z3247 u31 31) u55 55) u61 61) 63),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4032,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1217,Z2337,(R u63 Z3267 63)⟩,⟨⟨(R u1 Z417 1),Z4129,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u98 (R u82 Z2583 82) 98),Z3716⟩,⟨Z759,(R u98 Z1938 98),Z2788,Z3876⟩,⟨Z966,(R u98 Z2160 98),Z2997,(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4065 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1242,(R Z2377 u78 78),Z3375⟩,⟨⟨(R u91 Z546 91),Z4146,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u98 Z1736 98),Z2652,Z3761⟩,⟨Z790,(R (R u103 Z2010 103) u119 119),(R Z2880 u55 55),Z3900⟩,⟨Z1039,Z2195,Z3086,Z3975⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4084,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u94 (R u82 Z1332 82) 94),Z2435,Z3495⟩,⟨⟨Z620,Z4163,Z620,Z620⟩,Z1799,Z2693,Z3806⟩,⟨(R Z827 u78 78),(R u103 Z2046 103),Z2921,Z3919⟩,⟨(R u82 Z1109 82),Z2262,(R u127 Z3161 127),(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R Z347 u69 69),Z4102,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u94 Z1479 94),(R Z2484 u128 128),Z3594⟩,⟨Z680,Z1872,(R Z2747 u119 119),Z3841⟩,⟨(R u82 Z907 82),Z2096,(R Z2961 u123 123),Z3937⟩,⟨(R Z1176 u95 95),Z2310,Z3211,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4052,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1224,Z2343,Z3317⟩,⟨⟨Z472,Z4134,Z472,Z472⟩,(R u34 (R u1 Z1668 1) 34),Z2597,Z3722⟩,⟨(R Z773 u95 95),(R u98 Z1950 98),Z2795,Z3880⟩,⟨(R u18 Z983 18),Z2172,Z3007,Z3961⟩⟩,⟨⟨⟨Z186,(R Z4070 u32 32),Z186,Z186⟩,(R u91 Z1265 91),(R u63 Z2385 63),Z3445⟩,⟨⟨Z569,Z4151,Z569,Z569⟩,(R u98 Z1742 98),Z2664,Z3765⟩,⟨Z809,Z2027,Z2897,Z3905⟩,⟨Z1064,Z2226,Z3096,Z3979⟩⟩,⟨⟨⟨Z306,Z4090,Z306,Z306⟩,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2457,Z3538⟩,⟨⟨Z628,Z4167,Z628,Z628⟩,(R u98 Z1826 98),Z2700,Z3826⟩,⟨(R u18 (R u1 Z836 1) 18),Z2054,(R Z2933 u61 61),Z3924⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2268,(R u127 Z3165 127),Z4000⟩⟩,⟨⟨⟨Z377,(R Z4117 u107 107),Z377,Z377⟩,Z1492,Z2499,Z3620⟩,⟨Z725,Z1886,(R Z2752 u119 119),Z3854⟩,⟨(R u82 Z914 82),(R u34 Z2119 34),Z2966,(R Z3942 u78 78)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2322,(R u94 Z3221 94),(R Z4019 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4057,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1228,Z2349,Z3325⟩,⟨⟨Z516,Z4138,Z516,Z516⟩,(R u98 (R u65 Z1694 65) 98),Z2623,Z3737⟩,⟨Z777,(R u103 Z1993 103),Z2805,Z3884⟩,⟨(R u82 Z1008 82),Z2179,(R u63 Z3019 63),(R Z3966 u32 32)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4074 u32 32),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1290 18),(R u63 Z2398 63),Z3460⟩,⟨⟨Z598,Z4155,Z598,Z598⟩,Z1766,Z2678,Z3784⟩,⟨Z813,Z2031,(R (R Z2906 u119 119) u128 128),Z3910⟩,⟨(R Z1075 u69 69),Z2231,(R (R (R Z3120 u92 92) u123 123) u128 128),Z3985⟩⟩,⟨⟨⟨Z331,Z4094,Z331,Z331⟩,Z1414,Z2461,Z3559⟩,⟨Z633,(R u98 Z1836 98),(R (R Z2722 u55 55) u61 61),Z3830⟩,⟨(R u82 (R u65 Z862 65) 82),Z2064,Z2943,(R Z3929 u107 107)⟩,⟨Z1141,Z2276,Z3194,Z4006⟩⟩,⟨⟨⟨Z389,(R Z4121 u107 107),Z389,Z389⟩,(R u94 Z1530 94),Z2537,Z3639⟩,⟨Z746,(R u34 Z1906 34),Z2761,Z3861⟩,⟨Z936,(R u34 Z2134 34),Z2977,(R Z3948 u78 78)⟩,⟨Z1192,Z2326,(R u63 Z3233 63),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4061,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1232,Z2361,Z3335⟩,⟨⟨Z525,Z4142,Z525,Z525⟩,(R u98 Z1730 98),(R (R Z2642 u119 119) u123 123),Z3756⟩,⟨Z782,(R u103 Z2006 103),Z2872,(R Z3896 u78 78)⟩,⟨Z1023,Z2186,(R u63 Z3030 63),Z3971⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4078 u32 32),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u94 (R u82 Z1319 82) 94),(R u127 Z2418 127),Z3465⟩,⟨⟨(R Z616 u92 92),Z4159,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u103 Z1779 103),Z2682,Z3799⟩,⟨Z823,(R u103 Z2042 103),(R Z2911 u128 128),Z3915⟩,⟨(R u18 Z1083 18),Z2241,(R u127 Z3151 127),Z3990⟩⟩,⟨⟨⟨(R u103 Z336 103),Z4098,(R u103 Z336 103),(R u103 Z336 103)⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2474,Z3587⟩,⟨Z660,(R u98 Z1840 98),Z2733,Z3835⟩,⟨(R u82 Z901 82),Z2077,Z2956,Z3933⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2297 u61 61),(R (R Z3201 u30 30) u61 61),Z4010⟩⟩,⟨⟨⟨Z402,Z4125,Z402,Z402⟩,(R u94 Z1541 94),(R u34 (R u18 Z2557 18) 34),Z3661⟩,⟨(R Z750 u31 31),(R u34 Z1924 34),Z2781,Z3868⟩,⟨Z953,(R u98 Z2151 98),Z2991,(R Z3953 u78 78)⟩,⟨Z1212,Z2330,(R u127 Z3255 127),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z4033,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,Z1218,Z2339,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z423 1),Z4130,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1659,(R u98 (R u82 Z2586 82) 98),Z3718⟩,⟨Z761,(R u98 Z1942 98),Z2789,Z3877⟩,⟨(R u18 Z972 18),(R u98 Z2161 98),Z3001,(R Z3958 u78 78)⟩⟩,⟨⟨⟨Z139,(R Z4066 u32 32),Z139,Z139⟩,(R Z1256 u27 27),(R Z2380 u78 78),Z3392⟩,⟨⟨(R u91 Z555 91),Z4148,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u98 Z1737 98),Z2653,Z3762⟩,⟨Z792,Z2011,(R Z2881 u55 55),Z3902⟩,⟨Z1044,Z2196,Z3092,Z3976⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z4085,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,(R u91 Z1381 91),Z2446,Z3496⟩,⟨⟨Z621,Z4164,Z621,Z621⟩,(R u34 Z1801 34),Z2696,Z3808⟩,⟨(R Z829 u78 78),(R u103 Z2047 103),Z2922,Z3920⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2265,(R u127 Z3162 127),Z3997⟩⟩,⟨⟨⟨Z353,(R Z4114 u107 107),Z353,Z353⟩,(R u94 Z1480 94),(R Z2485 u128 128),Z3595⟩,⟨(R Z694 u30 30),(R Z1875 u39 39),(R Z2748 u119 119),Z3847⟩,⟨(R u82 Z909 82),(R (R Z2112 u73 73) u107 107),(R Z2962 u123 123),Z3938⟩,⟨(R (R Z1177 u95 95) u119 119),Z2312,(R u94 Z3212 94),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4054 u107 107),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1225,Z2344,Z3318⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z4135,(R (R (R Z510 u66 66) u73 73) u78 78),(R (R (R Z510 u66 66) u73 73) u78 78)⟩,(R u34 (R u1 Z1669 1) 34),(R Z2615 u55 55),Z3724⟩,⟨(R Z774 u95 95),(R u103 Z1986 103),Z2800,Z3881⟩,⟨(R u18 Z985 18),Z2173,Z3015,Z3962⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4071 u32 32),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u91 Z1274 91),(R u63 Z2388 63),Z3452⟩,⟨⟨Z573,Z4152,Z573,Z573⟩,(R u98 (R Z1745 u66 66) 98),Z2665,Z3767⟩,⟨Z810,Z2028,Z2898,(R Z3907 u107 107)⟩,⟨(R Z1070 u69 69),Z2228,Z3111,Z3980⟩⟩,⟨⟨⟨Z308,Z4091,Z308,Z308⟩,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2458,Z3540⟩,⟨Z630,(R u98 Z1827 98),Z2706,Z3827⟩,⟨(R u18 (R u1 Z838 1) 18),Z2055,(R Z2934 u61 61),(R Z3925 u32 32)⟩,⟨(R u82 Z1121 82),Z2269,(R u127 Z3166 127),Z4003⟩⟩,⟨⟨⟨Z378,(R Z4118 u107 107),Z378,Z378⟩,(R Z1499 u95 95),Z2512,Z3632⟩,⟨Z726,(R u103 Z1892 103),Z2753,Z3858⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2125 34),Z2968,(R Z3943 u78 78)⟩,⟨Z1182,Z2323,(R u94 Z3222 94),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4058,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1229,Z2356,Z3327⟩,⟨⟨Z517,Z4139,Z517,Z517⟩,(R u98 (R u65 Z1695 65) 98),Z2624,Z3738⟩,⟨Z778,(R u103 Z1997 103),Z2859,Z3885⟩,⟨(R u82 Z1009 82),Z2180,(R u63 Z3023 63),Z3967⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4075 u32 32),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1297 18),(R u63 Z2401 63),Z3462⟩,⟨⟨(R Z612 u92 92),Z4156,(R Z612 u92 92),(R Z612 u92 92)⟩,(R Z1768 u39 39),Z2679,Z3786⟩,⟨Z820,(R u103 Z2039 103),(R (R Z2907 u119 119) u128 128),Z3912⟩,⟨Z1076,Z2233,(R (R Z3121 u92 92) u123 123),Z3986⟩⟩,⟨⟨⟨Z332,Z4095,Z332,Z332⟩,(R (R Z1415 u27 27) u32 32),Z2462,Z3560⟩,⟨Z634,(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61),Z3831⟩,⟨(R u82 (R u65 Z864 65) 82),Z2065,Z2945,Z3930⟩,⟨(R (R Z1151 u31 31) u55 55),Z2281,(R Z3198 u61 61),Z4007⟩⟩,⟨⟨⟨Z397,(R Z4122 u107 107),Z397,Z397⟩,(R u94 Z1533 94),Z2538,Z3641⟩,⟨(R Z747 u31 31),(R u34 Z1911 34),Z2762,Z3862⟩,⟨(R u91 Z948 91),(R u34 Z2137 34),Z2978,(R (R Z3950 u78 78) u107 107)⟩,⟨Z1198,Z2327,(R u63 Z3235 63),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4062,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1233,Z2363,Z3337⟩,⟨⟨Z530,Z4143,Z530,Z530⟩,(R u98 Z1731 98),(R (R Z2645 u119 119) u123 123),Z3758⟩,⟨Z784,(R (R u103 Z2007 103) u119 119),Z2873,Z3897⟩,⟨Z1027,Z2191,(R u63 Z3035 63),Z3972⟩⟩,⟨⟨⟨Z249,(R Z4081 u107 107),Z249,Z249⟩,(R u82 Z1322 82),(R u127 (R u103 Z2422 103) 127),Z3467⟩,⟨⟨(R Z617 u92 92),Z4160,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1782,Z2690,Z3801⟩,⟨(R Z824 u78 78),(R u103 Z2043 103),Z2912,Z3916⟩,⟨(R u18 Z1095 18),Z2242,(R u127 Z3152 127),Z3991⟩⟩,⟨⟨⟨(R u103 Z344 103),Z4099,(R u103 Z344 103),(R u103 Z344 103)⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2476,Z3589⟩,⟨(R (R (R Z665 u69 69) u73 73) u78 78),(R u98 Z1841 98),Z2734,Z3837⟩,⟨(R u82 Z902 82),Z2080,Z2958,Z3934⟩,⟨Z1156,(R Z2299 u61 61),(R (R Z3202 u30 30) u61 61),Z4011⟩⟩,⟨⟨⟨Z403,Z4126,Z403,Z403⟩,(R u94 (R Z1547 u78 78) 94),(R u34 (R u18 Z2560 18) 34),Z3666⟩,⟨Z751,(R u98 Z1932 98),Z2782,Z3873⟩,⟨(R u91 Z960 91),(R u98 Z2154 98),Z2992,(R Z3954 u78 78)⟩,⟨Z1213,Z2331,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
