import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (node (lf 17314168838) (lf 85772107743256) (lf 17314168838) (lf 17314168838)) (lf 15906250925) (lf 8855446076609772716176) (lf 16175177937)) (node (node (lf 1728691) (lf 1785946) (lf 1728691) (lf 1728691)) (lf 101717107859607) (lf 66526426865689) (lf 1711436585663037500)) (node (lf 10671595675) (lf 1432179320012849182) (lf 121510733389981) (lf 3359031)) (node (lf 88521357598865) (lf 5436448843) (lf 1044962122311188646) (lf 3424615))) (node (node (node (lf 5033385995) (lf 102265050841116) (lf 5033385995) (lf 5033385995)) (lf 16174686381) (lf 16309215443) (lf 134156727763122)) (node (node (lf 30238650327047) (lf 138552290541646) (lf 30238650327047) (lf 30238650327047)) (lf 101717107875993) (lf 123709622395033) (lf 2072801)) (node (lf 51131384602653) (lf 12027664488512367419398) (lf 6510338079) (lf 3260741)) (node (lf 56628540153895) (lf 8707854109071898132620) (lf 136904835915945) (lf 3441009))) (node (node (node (lf 113810124972175) (lf 117658348077086) (lf 113810124972175) (lf 113810124972175)) (lf 133603213615283) (lf 14564368533) (lf 136905641320661)) (node (node (lf 31337759301641) (lf 131956428636256) (lf 31337759301641) (lf 31337759301641)) (lf 11584834534455804051482) (lf 120410684874907) (lf 3547567)) (node (lf 1302559) (lf 7047094345) (lf 12986944727638820388896) (lf 3293523)) (node (lf 11342766217) (lf 114363102478478) (lf 129758144512170) (lf 3424633))) (node (node (node (lf 114910844690577) (lf 128655075131446) (lf 114910844690577) (lf 114910844690577)) (lf 12416622741) (lf 972895731106496662) (lf 1693419988130267192)) (node (node (lf 7969714099905612644488) (lf 138554706460786) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570810909) (lf 68725718605853) (lf 3178789)) (node (lf 87971601760398) (lf 58829979639883) (lf 15705358563) (lf 3342685)) (node (lf 129205167038635) (lf 62128917192721) (lf 132507057873101) (lf 3441023)))) (node (node (node (node (lf 2617434119) (lf 1245208) (lf 2617434119) (lf 2617434119)) (lf 11879669903) (lf 63228026200147) (lf 1990771)) (node (node (lf 14295441557) (lf 1966192) (lf 14295441557) (lf 14295441557)) (lf 101167352037526) (lf 103972048106303450790821912) (lf 16980549853)) (node (lf 14698127515) (lf 1679561) (lf 139103322218653) (lf 3211577)) (node (lf 123705863938201) (lf 7315529805) (lf 66528037642343) (lf 3309929))) (node (node (node (lf 95118293082253) (lf 119857237147676) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 5973385299) (lf 2007157)) (node (node (lf 10256777044238889312262) (lf 128657222615126) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 136901614182553) (lf 9150562459341049888920) (lf 138555110064352)) (node (lf 121506572230797) (lf 127008023060679) (lf 6376054863) (lf 3211591)) (node (lf 12282306727) (lf 44535523106831) (lf 1117024664621220008) (lf 3391859))) (node (node (node (lf 1187857) (lf 128653464518686) (lf 1187857) (lf 1187857)) (lf 16308953267) (lf 9003002018649834406036) (lf 134706483601589)) (node (node (lf 101715631349911) (lf 128658296356966) (lf 101715631349911) (lf 101715631349911)) (lf 103916399648923) (lf 120960977551514) (lf 3522833)) (node (lf 34636696870935) (lf 15638012103) (lf 123709890896033) (lf 3424599)) (node (lf 15637815465) (lf 53331750412365) (lf 1941613) (lf 3187075))) (node (node (node (lf 7674638256168252850316) (lf 1523770) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9002857885867424759956) (lf 118211594469526) (lf 16712114361)) (node (lf 7969822190145161560200) (lf 103916399599773) (lf 53332555702301) (lf 3326245)) (node (lf 18144022470673) (lf 12175256455500821782538) (lf 57731273482311) (lf 3440993)) (node (lf 3288703019) (lf 114912858316945) (lf 130307900154029) (lf 83572547584016)))) (node (node (node (node (lf 110511187435657) (lf 123155503644696) (lf 110511187435657) (lf 110511187435657)) (lf 11812552870) (lf 120410953392339) (lf 1666395641519816786)) (node (node (lf 117108525703317) (lf 117661569302606) (lf 117108525703317) (lf 117108525703317)) (lf 66524279136297) (lf 123709622509769) (lf 16980353213)) (node (lf 120409073901723) (lf 1630279) (lf 8265136760400524181660) (lf 3506491)) (node (lf 1008894837821505680) (lf 14832738507) (lf 66527500754985) (lf 3441003))) (node (node (node (lf 1171471) (lf 131951865233436) (lf 1171471) (lf 1171471)) (lf 63225878454323) (lf 7852466261) (lf 68727329415253)) (node (node (lf 100615985504407) (lf 123159932829786) (lf 100615985504407) (lf 100615985504407)) (lf 1116994424494424216) (lf 51133398212635) (lf 3227907)) (node (lf 121508719730837) (lf 126458200129735) (lf 53332555800657) (lf 3359055)) (node (lf 126456052383911) (lf 12322848423588720590862) (lf 1630362445917470794) (lf 3539315))) (node (node (node (lf 44533509529617) (lf 138549069316126) (lf 44533509529617) (lf 44533509529617)) (lf 7852171315) (lf 47834326425623) (lf 1135041812513849524)) (node (node (lf 101715631349909) (lf 138553901154406) (lf 101715631349909) (lf 101715631349909)) (lf 103366643826858) (lf 53332555817045) (lf 3326235)) (node (lf 86441664369572614550798358) (lf 14027399305) (lf 15101206689) (lf 3211609)) (node (lf 8560118009301034123400) (lf 62127843434569) (lf 68726792478797) (lf 3416479))) (node (node (node (lf 1269909) (lf 123157785346106) (lf 1269909) (lf 1269909)) (lf 31339772698647) (lf 48934106603545) (lf 16711884985)) (node (lf 50029859676187) (lf 139100905906333) (lf 105181121517887267174711324) (lf 3162411)) (node (lf 53328528793617) (lf 129206509478091) (lf 13208337187768711561254) (lf 3539297)) (node (lf 7315267629) (lf 132506252353743) (lf 1135037413930401964) (lf 102264245534736)))) (node (node (node (node (lf 1812062219) (lf 136349643374616) (lf 1812062219) (lf 1812062219)) (lf 1450033) (lf 14698586323) (lf 134706483716307)) (node (node (lf 30238650343447) (lf 128656685744206) (lf 30238650343447) (lf 30238650343447)) (lf 11511025036863824265240) (lf 119311441666201) (lf 778303)) (node (lf 33537319477275) (lf 56630687948871) (lf 9298167940976408625308) (lf 3547567)) (node (lf 1482921) (lf 15906513101) (lf 13282196226605859799080) (lf 3244397))) (node (node (node (lf 43432789794827) (lf 100066161770526) (lf 43432789794827) (lf 43432789794827)) (lf 102816619602099) (lf 14832804051) (lf 13724918087124272185396)) (node (node (lf 14429708439) (lf 136354072559706) (lf 14429708439) (lf 14429708439)) (lf 33539064422427) (lf 12765570287955624935450) (lf 3350935)) (node (lf 8117414157133615939732) (lf 5973286983) (lf 12986944728738600517712) (lf 3490127)) (node (lf 7046832169) (lf 114912858267791) (lf 130307900334251) (lf 3342709))) (node (node (node (lf 88520417992841) (lf 117659958689846) (lf 88520417992841) (lf 88520417992841)) (lf 12416622771) (lf 12617996332616565440534) (lf 66528306077753)) (node (node (lf 119309428007061) (lf 133057014022256) (lf 119309428007061) (lf 119309428007061)) (lf 1548349) (lf 68725718605909) (lf 3440927)) (node (lf 88521357615247) (lf 8560262142083443769480) (lf 194620672491619) (lf 3473755)) (node (lf 1342104577746755594) (lf 62127843434513) (lf 68726792233005) (lf 3539325))) (node (node (node (lf 1466519) (lf 136351925076026) (lf 1466519) (lf 1466519)) (lf 11437260579666835849238) (lf 66526426882121) (lf 68727329366109)) (node (lf 50029859659787) (lf 1135011022027194524) (lf 123709890977949) (lf 3244337)) (node (lf 53328528744465) (lf 128656686547147) (lf 128108608413863) (lf 3309923)) (node (lf 11611234445) (lf 132505178579089) (lf 1657386792527921200) (lf 123154966773776))))) (node (node (node (node (node (lf 1543626759) (lf 86871619387416) (lf 1543626759) (lf 1543626759)) (lf 12684992653) (lf 1728595) (lf 16175177905)) (node (node (lf 945853788618670228) (lf 1835104) (lf 945853788618670228) (lf 945853788618670228)) (lf 828762948696850582) (lf 66526963769417) (lf 1711436585662906428)) (node (lf 102815008792731) (lf 630857) (lf 139103053766813) (lf 3424567)) (node (lf 123705863954585) (lf 6241755211) (lf 127558852591782) (lf 3457383))) (node (node (node (lf 5033517067) (lf 1277980) (lf 5033517067) (lf 5033517067)) (lf 11879653521) (lf 16309248211) (lf 1099011914909499570)) (node (node (lf 47830836371463) (lf 119861129461846) (lf 47830836371463) (lf 47830836371463)) (lf 136901614297257) (lf 136904298930329) (lf 2040049)) (node (lf 85837127663781805736280084) (lf 12027736546106405347334) (lf 6376087639) (lf 3293509)) (node (lf 56628540137479) (lf 1695823) (lf 132506789159081) (lf 3457393))) (node (node (node (lf 13892722831) (lf 119857371365406) (lf 13892722831) (lf 13892722831)) (lf 16308936883) (lf 16443482325) (lf 136905641320629)) (node (node (lf 48932092846103) (lf 133055940280416) (lf 48932092846103) (lf 48932092846103)) (lf 11584834534455803985946) (lf 120960977617098) (lf 3383707)) (node (lf 18144022454287) (lf 7047159881) (lf 15101305049) (lf 3342675)) (node (lf 15637749927) (lf 114363102445710) (lf 1062978719843958954) (lf 3449251))) (node (node (node (lf 6493974569610265067656) (lf 131953610063926) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16443187381) (lf 118761685926038) (lf 1693419988130136120)) (node (node (lf 7969822190145161576596) (lf 138555109113976) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570745373) (lf 68725987057749) (lf 3195173)) (node (lf 87421510402190) (lf 50033081278475) (lf 16242229475) (lf 3318163)) (node (lf 15772115115) (lf 101553310987325458780586000) (lf 132507057873069) (lf 3473791)))) (node (node (node (node (lf 4764917767) (lf 113259898847256) (lf 4764917767) (lf 4764917767)) (lf 11879637135) (lf 63228026216531) (lf 64329148555347)) (node (node (lf 14295474325) (lf 1982578) (lf 14295474325) (lf 14295474325)) (lf 100617260679318) (lf 123709622509781) (lf 16980549821)) (node (lf 120409073885339) (lf 1745097) (lf 139103053717661) (lf 3277113)) (node (lf 123705863938193) (lf 5436448781) (lf 62129454243913) (lf 3342697))) (node (node (node (lf 112710479126669) (lf 123155772080156) (lf 112710479126669) (lf 112710479126669)) (lf 1080961228892078224) (lf 6241820755) (lf 68727597867123)) (node (node (lf 10671562903) (lf 131955757547606) (lf 10671562903) (lf 10671562903)) (lf 1116994424628740264) (lf 9150593986187708924056) (lf 3162371)) (node (lf 121508719730843) (lf 127008023109831) (lf 6376054815) (lf 3342663)) (node (lf 15503532199) (lf 43435743043599) (lf 1925227) (lf 3424627))) (node (node (node (lf 26940249612303) (lf 131951999451166) (lf 26940249612303) (lf 26940249612303)) (lf 16308986035) (lf 1761367) (lf 136905641074869)) (node (node (lf 119307817394327) (lf 131956831289446) (lf 119307817394327) (lf 119307817394327)) (lf 103916399583387) (lf 990912328639266970) (lf 3162391)) (node (lf 34636696870927) (lf 13490512009) (lf 15101304993) (lf 3473751)) (node (lf 12416524425) (lf 62127843434573) (lf 68727060930667) (lf 3219847))) (node (node (node (lf 7674638256168252850312) (lf 113262180548666) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1499191) (lf 1777753) (lf 136905641107641)) (node (lf 1269787) (lf 139100906021037) (lf 68725987057693) (lf 3162407)) (node (lf 53328528793629) (lf 12175328513094859710474) (lf 57731273482279) (lf 3473761)) (node (lf 4094009387) (lf 123709085573321) (lf 1135039063399416012) (lf 85771570872336)))) (node (node (node (node (lf 109962438246537) (lf 126454038577176) (lf 109962438246537) (lf 109962438246537)) (lf 11812552846) (lf 133605092925651) (lf 1666395641519816754)) (node (node (lf 954862087519273109) (lf 119860592590926) (lf 954862087519273109) (lf 954862087519273109)) (lf 66524279136281) (lf 136904298930391) (lf 139104664395965)) (node (lf 14698373275) (lf 47834058006599) (lf 9298167940976811344028) (lf 3522875)) (node (lf 1008894837687255184) (lf 15906480331) (lf 66528037642313) (lf 3457387))) (node (node (node (lf 17043571204107) (lf 133051376877596) (lf 17043571204107) (lf 17043571204107)) (lf 63225878470707) (lf 7852499029) (lf 68727329415221)) (node (node (lf 118208171548823) (lf 126458467762266) (lf 118208171548823) (lf 118208171548823)) (lf 1531963) (lf 50033349713947) (lf 3260675)) (node (lf 121508719730829) (lf 126458200178887) (lf 53332555800609) (lf 3408207)) (node (lf 3825541159) (lf 12322848423038629232654) (lf 1630362445917470762) (lf 3178869))) (node (node (node (lf 82209907356971112272592904) (lf 102266795671606) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 4094107701) (lf 12617996333166656897094) (lf 1135043461982617780)) (node (node (lf 119307817394325) (lf 131957099724906) (lf 119307817394325) (lf 119307817394325)) (lf 103366643826842) (lf 53332555817037) (lf 3490077)) (node (lf 86441664369572614550798350) (lf 15638143177) (lf 1013430876934635680) (lf 3359067)) (node (lf 1400875) (lf 44535523123217) (lf 68726792478765) (lf 3441021))) (node (node (node (lf 1466517) (lf 126456320278586) (lf 1466517) (lf 1466517)) (lf 30239992635415) (lf 53332287348809) (lf 136904835801273)) (node (lf 50029725442059) (lf 1135011022429913260) (lf 123709890978005) (lf 3309867)) (node (lf 18143888220177) (lf 129207314784459) (lf 1612345848116068390) (lf 3162467)) (node (lf 7315365933) (lf 123709085573265) (lf 1135039063399170220) (lf 1179664)))) (node (node (node (node (lf 2885804043) (lf 138548666662936) (lf 2885804043) (lf 2885804043)) (lf 62125695639569) (lf 16309199059) (lf 134706483585203)) (node (node (lf 47830836387863) (lf 131955220676686) (lf 47830836387863) (lf 47830836387863)) (lf 11511308765289616048152) (lf 136903762043033) (lf 25636356158)) (node (lf 51129505521691) (lf 47834057990151) (lf 6510338139) (lf 3178821)) (node (lf 1482925) (lf 14027432077) (lf 132506789404873) (lf 3309933))) (node (node (node (lf 43432789794823) (lf 102265185058846) (lf 43432789794823) (lf 43432789794823)) (lf 12282405043) (lf 16443416787) (lf 13724936101522781667380)) (node (node (lf 14429905047) (lf 138553095848026) (lf 14429905047) (lf 14429905047)) (lf 34638576115755) (lf 12765570287405265141786) (lf 3449251)) (node (lf 8117414157133615939724) (lf 7047028807) (lf 12986944728738600517664) (lf 3539279)) (node (lf 7046897705) (lf 113813078204559) (lf 130307900137643) (lf 3252619))) (node (node (node (lf 114908697059465) (lf 119858981978166) (lf 114908697059465) (lf 114908697059465)) (lf 12685058227) (lf 119311441748167) (lf 66528305946681)) (node (node (lf 119309428072601) (lf 136355548954736) (lf 119309428072601) (lf 119309428072601)) (lf 68723570860085) (lf 51133398294557) (lf 3473695)) (node (lf 88521357582479) (lf 1663051) (lf 194621209362531) (lf 3490139)) (node (lf 1342130966025822218) (lf 62128917192781) (lf 13429734148749316948012) (lf 3359103))) (node (node (node (lf 1728663) (lf 138550948364346) (lf 1728663) (lf 1728663)) (lf 11437260579116744491030) (lf 48934106505241) (lf 68727329366077)) (node (lf 50031738740763) (lf 4228341815) (lf 139103053766869) (lf 3277107)) (node (lf 88521357631641) (lf 128657491853515) (lf 127008828350631) (lf 3342691)) (node (lf 15906218155) (lf 123709085524113) (lf 1657386792527724592) (lf 131951059927056))))) (node (node (node (node (node (lf 2617368583) (lf 100065759117336) (lf 2617368583) (lf 2617368583)) (lf 15906349229) (lf 50033618231379) (lf 16175145137)) (node (node (lf 10537345173) (lf 1884262) (lf 10537345173) (lf 10537345173)) (lf 101167352135846) (lf 66526963769369) (lf 1711436585126035516)) (node (lf 120407194837147) (lf 696397) (lf 123709890928797) (lf 3506487)) (node (lf 123705863954577) (lf 7315497035) (lf 127008761233574) (lf 3506535))) (node (node (node (lf 15944059559947) (lf 113260167282716) (lf 15944059559947) (lf 15944059559947)) (lf 16174686377) (lf 1089990970954121427) (lf 1099011914909499570)) (node (node (lf 47832447049751) (lf 123159664394326) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297241) (lf 136903761928345) (lf 2040033)) (node (lf 85837127663781805736280076) (lf 118211393167559) (lf 6376087631) (lf 3342661)) (node (lf 1324087979945549830) (lf 44535523139655) (lf 1117024664621465768) (lf 3482023))) (node (node (node (lf 13892837519) (lf 123155906297886) (lf 13892837519) (lf 13892837519)) (lf 12550856883) (lf 14832803989) (lf 139104664576213)) (node (node (lf 48932092911641) (lf 136354475212896) (lf 48932092911641) (lf 48932092911641)) (lf 11584834533905444192282) (lf 990912328639266970) (lf 3244303)) (node (lf 18144022421519) (lf 14027399367) (lf 123709890961569) (lf 3359063)) (node (lf 12416589993) (lf 113813011087502) (lf 129758144315562) (lf 3506553))) (node (node (node (lf 7674566190327676371080) (lf 136351656640566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12685058197) (lf 972895731106496662) (lf 1693419987324829752)) (node (lf 7969822186296669536392) (lf 103916399665309) (lf 53332555767837) (lf 3227941)) (node (lf 1318945) (lf 58829174300683) (lf 16242262243) (lf 3375457)) (node (lf 128655344107691) (lf 123709085573325) (lf 139104127639757) (lf 3506559)))) (node (node (node (node (lf 4765048839) (lf 117657945423896) (lf 4765048839) (lf 4765048839)) (lf 11476983951) (lf 1522279351986061395) (lf 64329148424243)) (node (node (lf 14295670933) (lf 2031736) (lf 14295670933) (lf 14295670933)) (lf 1515577) (lf 136903762043093) (lf 16980484317)) (node (lf 12550660251) (lf 1745101) (lf 139103053652125) (lf 3359035)) (node (lf 123705863905425) (lf 7315628109) (lf 62129454243881) (lf 3359083))) (node (node (node (lf 112161729937549) (lf 126454307012636) (lf 112161729937549) (lf 112161729937549)) (lf 1466419) (lf 7852433491) (lf 66528306159701)) (node (node (lf 12282175639) (lf 136353804124246) (lf 12282175639) (lf 12282175639)) (lf 1116994424628740248) (lf 1794139) (lf 3187075)) (node (lf 103914654638229) (lf 117661570236615) (lf 6375989279) (lf 3162443)) (node (lf 127005875314855) (lf 12322848423588720623686) (lf 59930565173323) (lf 3473779))) (node (node (node (lf 44532435656719) (lf 133051511095326) (lf 44532435656719) (lf 44532435656719)) (lf 1482805) (lf 48934106587207) (lf 1135043461982863540)) (node (node (lf 101715094462601) (lf 133056342933606) (lf 101715094462601) (lf 101715094462601)) (lf 102816351084699) (lf 120410617757850) (lf 3522841)) (node (lf 34636696838159) (lf 14564335817) (lf 123709622460577) (lf 3490135)) (node (lf 15637881001) (lf 44535523155985) (lf 62129722712141) (lf 3375485))) (node (node (node (lf 7674638256168252833928) (lf 117660227125306) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 31339772796967) (lf 53332287348821) (lf 16712016089)) (node (lf 17044376608779) (lf 139100906021021) (lf 68725718556701) (lf 3211559)) (node (lf 18144022437905) (lf 12175328519691929477130) (lf 1612345848116297798) (lf 3490145)) (node (lf 7315234859) (lf 132505178595529) (lf 1135039063399415980) (lf 86871082516496)))) (node (node (node (node (lf 109962438312073) (lf 128653061865496) (lf 109962438312073) (lf 109962438312073)) (lf 11812520078) (lf 14430150867) (lf 1666395641519685682)) (node (node (lf 1237015) (lf 123159127523406) (lf 1237015) (lf 1237015)) (lf 66524279119897) (lf 123709622509721) (lf 139104127525053)) (node (lf 981886983952629915) (lf 56630151028807) (lf 9298167940976811278492) (lf 3162431)) (node (lf 160532187676712) (lf 13758980237) (lf 66528037642281) (lf 3506539))) (node (node (node (lf 43431850270727) (lf 136349911810076) (lf 43431850270727) (lf 43431850270727)) (lf 1378133375436881971) (lf 7852433429) (lf 68727597867093)) (node (node (lf 118209782161559) (lf 128657491050586) (lf 118209782161559) (lf 118209782161559)) (lf 33539064487979) (lf 12765570287955625001034) (lf 3293443)) (node (lf 6936696433977169445004) (lf 1646665) (lf 53332555735073) (lf 3440975)) (node (lf 7046766631) (lf 114912858300615) (lf 1630362445917274154) (lf 3277173))) (node (node (node (lf 82209907429036952849072140) (lf 1490998) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7852204085) (lf 12617996333166656897046) (lf 2039929)) (node (node (lf 101715094446217) (lf 136355146301546) (lf 101715094446217) (lf 101715094446217)) (lf 103366643761306) (lf 68725987057755) (lf 3359007)) (node (lf 86441664369572614550765582) (lf 14564270217) (lf 1859683) (lf 3391835)) (node (lf 58827831877675) (lf 62128917192783) (lf 68727060930637) (lf 3473789))) (node (node (node (lf 1728661) (lf 128655343566906) (lf 1728661) (lf 1728661)) (lf 11437260579666835947558) (lf 66526963769431) (lf 1121530463204868280)) (node (lf 50031738724379) (lf 1135011022429913244) (lf 123709890977997) (lf 3326251)) (node (lf 53328528777241) (lf 129207314800843) (lf 1612345298024710182) (lf 3228003)) (node (lf 11879686315) (lf 132505178595473) (lf 1974385) (lf 113259361976336)))) (node (node (node (node (lf 5033287691) (lf 86871887822876) (lf 5033287691) (lf 5033287691)) (lf 1369121227708629008) (lf 133605361377491) (lf 134156727894226)) (node (node (lf 47830433718279) (lf 133054732320846) (lf 47830433718279) (lf 47830433718279)) (lf 101717107974297) (lf 123709622493337) (lf 2072825)) (node (lf 33537051025429) (lf 56630151012359) (lf 6510338135) (lf 3195205)) (node (lf 12081004712) (lf 15906611405) (lf 132506789404841) (lf 3285391))) (node (node (node (lf 9961593089371192508422) (lf 1294366) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 133602945179827) (lf 14832836821) (lf 13724936103172250435636)) (node (node (lf 118209782210711) (lf 126458870415456) (lf 118209782210711) (lf 118209782210711)) (lf 32439015923739) (lf 121510733439179) (lf 3482023)) (node (lf 8117414155484147122316) (lf 4899528713) (lf 12986944728738600452128) (lf 3244369)) (node (lf 11879653543) (lf 114363102478534) (lf 129207851638955) (lf 3375481))) (node (node (node (lf 97317584773263) (lf 123157516910646) (lf 97317584773263) (lf 97317584773263)) (lf 16443154611) (lf 119311441649815) (lf 66527500640313)) (node (node (lf 119309428007049) (lf 138554572243056) (lf 119309428007049) (lf 119309428007049)) (lf 68723570860077) (lf 68725718605901) (lf 3490079)) (node (lf 87971601793174) (lf 50033081294923) (lf 194621209395299) (lf 3539291)) (node (lf 12550774955) (lf 53331750395921) (lf 13429788191944845393964) (lf 3383707))) (node (node (node (lf 1466523) (lf 1687630) (lf 1466523) (lf 1466523)) (lf 101717107957927) (lf 66526426882073) (lf 68727329235005)) (node (lf 10404224882845128286218) (lf 4228341791) (lf 121510733455517) (lf 3309875)) (node (lf 88521357631633) (lf 128657491869899) (lf 127558852821190) (lf 3359079)) (node (lf 12685025453) (lf 132505178546321) (lf 1657386792259289136) (lf 136349106503696))))) (node (node (node (node (node (lf 4764852231) (lf 102264782405656) (lf 4764852231) (lf 4764852231)) (lf 11879669927) (lf 63227757764691) (lf 1085497268139327664)) (node (node (lf 12147957909) (lf 1917034) (lf 12147957909) (lf 12147957909)) (lf 101167352135830) (lf 66526426767385) (lf 16980549869)) (node (lf 12550643867) (lf 178126521466952) (lf 123709890863261) (lf 3522871)) (node (lf 88521223381137) (lf 6241787981) (lf 1908841) (lf 3178857))) (node (node (node (lf 24740957921293) (lf 117658213859356) (lf 24740957921293) (lf 24740957921293)) (lf 16174686353) (lf 1744981) (lf 133605831098546)) (node (node (lf 47832446984199) (lf 126458199326806) (lf 47832446984199) (lf 47832446984199)) (lf 136901614280857) (lf 8265118743802991411352) (lf 1974497)) (node (lf 121506840682651) (lf 127007486189767) (lf 6376087583) (lf 3162439)) (node (lf 1324114368224616454) (lf 44535523139599) (lf 1117020816129196200) (lf 3359091))) (node (node (node (lf 113260302041231) (lf 126454441230366) (lf 113260302041231) (lf 113260302041231)) (lf 133603213631667) (lf 16443416725) (lf 139104664576181)) (node (node (lf 84628054252200188107210772) (lf 138553498501216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103916399648939) (lf 120960977617050) (lf 3490065)) (node (lf 17044242358287) (lf 14564270279) (lf 15101305041) (lf 3408215)) (node (lf 11879653513) (lf 1712209) (lf 129207784521898) (lf 3539321))) (node (node (node (lf 7674638247921714299016) (lf 138550679928886) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16443220149) (lf 118761685827734) (lf 16712114393)) (node (lf 7969822190145161576584) (lf 139100906021045) (lf 68725987057741) (lf 3309861)) (node (lf 18144022470681) (lf 58829979607051) (lf 1892455) (lf 3408225)) (node (lf 1417261) (lf 132505178595533) (lf 139104127639725) (lf 3539327)))) (node (node (node (node (lf 92919001391241) (lf 119856968712216) (lf 92919001391241) (lf 92919001391241)) (lf 96768433111182) (lf 1522279352254496851) (lf 63228563054643)) (node (node (lf 99516339658901) (lf 2064508) (lf 99516339658901) (lf 99516339658901)) (lf 66524279136309) (lf 119311441764505) (lf 16980484285)) (node (lf 14698143899) (lf 14228750536) (lf 9298167940976811344076) (lf 3391803)) (node (lf 1008894837821505688) (lf 14027432139) (lf 66527500755017) (lf 3391851))) (node (node (node (lf 112161730035853) (lf 128653330300956) (lf 112161730035853) (lf 112161730035853)) (lf 63225610018867) (lf 6241853525) (lf 66528306159669)) (node (node (lf 14429659287) (lf 138552827412566) (lf 14429659287) (lf 14429659287)) (lf 1116994424628641944) (lf 51133398278219) (lf 3195139)) (node (lf 121508719763613) (lf 126457663258823) (lf 1843297) (lf 3342667)) (node (lf 15503646887) (lf 12322848423588720623630) (lf 59930564976683) (lf 3506547))) (node (node (node (lf 44533509398543) (lf 136350046027806) (lf 44533509398543) (lf 44533509398543)) (lf 3825639475) (lf 48934106587159) (lf 1117027414004367540)) (node (node (lf 119307280507017) (lf 136354877866086) (lf 119307280507017) (lf 119307280507017)) (lf 846779546229620890) (lf 1810525) (lf 3244315)) (node (lf 86441664234464075638292494) (lf 15638077641) (lf 15101272225) (lf 3539287)) (node (lf 15637749897) (lf 53331750412361) (lf 62129722712109) (lf 3391869))) (node (node (node (lf 1237141) (lf 119859250413626) (lf 1237141) (lf 1237141)) (lf 31339772796951) (lf 66526426882133) (lf 16712016057)) (node (lf 32437673631771) (lf 139100905971869) (lf 105180088500219139439820828) (lf 3326247)) (node (lf 53328528793625) (lf 120410416455883) (lf 1612345848116297766) (lf 3514795)) (node (lf 4094042157) (lf 114912858284177) (lf 1080994218401956012) (lf 100065222246416)))) (node (node (node (node (lf 1006739467) (lf 131951596797976) (lf 1006739467) (lf 1006739467)) (lf 11409866894) (lf 133605361361107) (lf 1666395090623021106)) (node (node (lf 17044108140551) (lf 126457662455886) (lf 17044108140551) (lf 17044108140551)) (lf 66524279021593) (lf 136903762043081) (lf 1139544861982818492)) (node (lf 1286173) (lf 56630687899719) (lf 9298154428528259072156) (lf 3350935)) (node (lf 1417385) (lf 14832771277) (lf 13282196222757367775272) (lf 3539307))) (node (node (node (lf 43432789811215) (lf 138548935098396) (lf 43432789811215) (lf 43432789811215)) (lf 1378164162030895155) (lf 14564368595) (lf 68727597867061)) (node (node (lf 12282224791) (lf 131956025983066) (lf 12282224791) (lf 12282224791)) (lf 33539064487963) (lf 12765570287955625000986) (lf 3326211)) (node (lf 8117288054694580748428) (lf 5436416071) (lf 53332287299617) (lf 3457359)) (node (lf 3825606697) (lf 114912858300559) (lf 1630361895557480490) (lf 3309941))) (node (node (node (lf 97316511015053) (lf 113261912113206) (lf 97316511015053) (lf 97316511015053)) (lf 7852236853) (lf 12617996333166656798742) (lf 66528306077785)) (node (node (lf 119307280490633) (lf 138554169589866) (lf 119307280490633) (lf 119307280490633)) (lf 102816283967642) (lf 53332555816989) (lf 3408159)) (node (lf 86441664369572064459407374) (lf 15638012041) (lf 63229100089443) (lf 3440987)) (node (lf 58827831861259) (lf 53331750412305) (lf 68727060930605) (lf 3506557))) (node (node (node (lf 1269911) (lf 131953878499386) (lf 1269911) (lf 1269911)) (lf 11437260579666835947542) (lf 53332287348761) (lf 2072701)) (node (lf 32437673615371) (lf 1135011022429847708) (lf 139103322218715) (lf 3211569)) (node (lf 53328528777233) (lf 119860593524939) (lf 128108608643271) (lf 3260771)) (node (lf 12684992683) (lf 123709085556881) (lf 1657386792527921232) (lf 119856431841296)))) (node (node (node (node (lf 2885902347) (lf 100066027552796) (lf 2885902347) (lf 2885902347)) (lf 11879686289) (lf 14698602707) (lf 134156727894194)) (node (node (lf 47832447000599) (lf 136353267253326) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297269) (lf 136903762026649) (lf 2072817)) (node (lf 51129237069837) (lf 56630687883271) (lf 6510338127) (lf 3227973)) (node (lf 1368103) (lf 14832738445) (lf 136904835915977) (lf 3375473))) (node (node (node (lf 10671497359) (lf 113260301500446) (lf 10671497359) (lf 10671497359)) (lf 12550840499) (lf 16443449557) (lf 139104933028083)) (node (node (lf 1253401) (lf 128657893703776) (lf 1253401) (lf 1253401)) (lf 11584834534455804051498) (lf 121510733373595) (lf 3514795)) (node (lf 8117414157133615890572) (lf 5973352521) (lf 12986944728738332016672) (lf 3162451)) (node (lf 12416524455) (lf 936862535504150670) (lf 129758144512202) (lf 3408249))) (node (node (node (lf 114908697043081) (lf 126456051843126) (lf 114908697043081) (lf 114908697043081)) (lf 12685090997) (lf 118761685926086) (lf 1693419988130267224)) (node (node (lf 6789122479188201341064) (lf 136355683172466) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723570860061) (lf 51133398229021) (lf 3522847)) (node (lf 87971601793166) (lf 58829979623499) (lf 133606435250403) (lf 3244381)) (node (lf 15772000427) (lf 62128917192777) (lf 139104396091627) (lf 3408255))) (node (node (node (lf 1728667) (lf 1753174) (lf 1728667) (lf 1728667)) (lf 101717107957911) (lf 66526963769429) (lf 1711436585663037532)) (node (lf 10404369013426366930954) (lf 4228309023) (lf 139103053766861) (lf 3326259)) (node (lf 123705863954589) (lf 1679437) (lf 127558852821158) (lf 3408231)) (node (lf 11879686285) (lf 8855378520966094717072) (lf 16175177961) (lf 138548129792016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeb2472c41d08bd 0xc3a473c3d50a3e 0xd141e048e9869a 0x108422f48eb878a) (w 0xdc4187832511db 0x15b4188845e91df 0x23bc2df85550c32 0x1914343888710fe)) (q (w 0x23ce3ee877c91e3 0x118a36ac7dd0da9 0x162446248f5815e 0x121440948f7917a) (w 0x23ee1f483c091f3 0x23e445e48fd8086 0x3ac16948f9919e 0x24063e187c091ff))) (q (q (w 0x240e3e087c30f41 0x15f2482c0fb10e1 0xd4c47649078abe 0x2426210846891db) (w 0xc3a485c0af08d1 0xdc4477890d8932 0x1a1c48586190b7e 0x1f0c3b448ef8c8a)) (q (w 0x14fc487c7c11217 0x197a489c6631223 0x1b543b249158b12 0x24663f2869a922f) (w 0x247636e891b8d7e 0x1f6c34d491f82aa 0x248e3de89218d86 0x1d92492c7dd0f79)))) (q (q (q (w 0x1f743ed49278fba 0x24ae34d89298eca 0x23cc3de492d8a7e 0x162448a856d125f) (w 0x1c363ee870c9263 0x65439187630dcd 0x248c3314933860e 0x1e0e35e8782926b)) (q (w 0x77c0ce49378aea 0xa2c14381bf1273 0x248e49189149277 0x130a380c9250e01) (w 0xa34143492586ea 0x24fe0e185a8927b 0x23a24a0c4210c4d 0x25161e18943871e))) (q (q (w 0x1f6c4a3c7dd0f3d 0xfa41f7830e9293 0x2b412482869297 0x253e2bd828a929b) (w 0x1f124a8c2490c4e 0x23ac19849538d7e 0x1b0436f4955878a 0x1c7c3dd87988dbf)) (q (w 0x1b1a2eec3070bba 0x78c10b46c78ede 0x2566123828692af 0xdd426186190b7d) (w 0xb424adc6890d0e 0x1dc0af495d848e 0x434169495f82c2 0xf0a4b1c24b12c3))))) (q (q (q (q (w 0x6f40d8496587de 0x1144b3c213042e 0x25ae056828692d3 0x25b62ba819f0515) (w 0x215443482fb0d35 0x1fc49d82d312df 0x24ee2e0862700f6 0x25be124824b12dd)) (q (w 0x1ef436187db1276 0x1a2c3148885122a 0x146c34f88890c8e 0x221c343895b1102) (w 0x220c34e888d08ea 0x70c49c493b8d42 0x24ec193857d0b0a 0xdc418785c10c8e))) (q (q (w 0x191444386870b7e 0xf840bc853e9277 0x10844b7862692e3 0x24543de86c30fb6) (w 0x15f44048885090a 0x21fc19288ed11de 0x16fc1b8830f1276 0x222432286870c52)) (q (w 0x146c34e888d0d3e 0x220c443895b1102 0x10c1e148ed8d42 0x23be1b8830f07de) (w 0x23be477894b0779 0x86441e80450429 0xf8429f85fd02e2 0x15bc0cf88ef0fe6)))) (q (q (q (w 0x1aec3be87690f42 0x1ef43e083110d86 0x146c31489151262 0x1a6a3bec5890aaa) (w 0x215441e87e105fe 0x1e0405a80b30d76 0x21fc478880908c6 0x1df42358475090a)) (q (w 0x157c30c88850b12 0x256c440851b11da 0x220c4438889111a 0x1914350869f0d3a) (w 0x1df617f883c8c33 0x2d405987a190aa 0x121443f880908c6 0x228a476c46b08ea))) (q (q (w 0x131a477c51b0a3a 0x3ec0a948f1821e 0x25164a283c49277 0x6b42c181cd0509) (w 0x135c0bd882692b7 0x11d424288a3101a 0x25be0b2853f0a7a 0x5824b9c3f30785)) (q (w 0x2f40b14975830a 0xd242bc85a692ef 0x25ee131865292f3 0x25f631b82db0d01) (w 0x25fe1a2834d08cd 0x55247fc2d911fd 0x260617f816f0132 0x223a4c1c1891105)))))) (q (q (q (q (q (w 0x2616440888309ee 0x1c7a4a1c4371285 0x6bc2bf49878f76 0x223c17688689313) (w 0x1f3c3e887669317 0x263e17682d2931b 0x1db24c8c04502bd 0x1e9439b49938ede)) (q (w 0x1ce63b787388e6f 0x14f2381c6bb0e05 0x1f743a94995922e 0x1c424ccc765132f) (w 0x1f44387499b8d7e 0x1d6a4cfc6d7133b 0x265c3e6499b9336 0x268e1f5830e9343))) (q (q (w 0x268a4d2c32b0779 0x1f8434d49a389ea 0x13fc1b784c88fc3 0x2436247890c934f) (w 0x26a6441851d10fd 0x21f44d5c3e5061d 0x20f4295887e935b 0x254e4a98662935f)) (q (w 0x1c124d8c22d0581 0x1f0c3a447058d7e 0x115c4dac6d91367 0x26e63ee8744936f) (w 0x1c0c36c49bb8f7a 0x1b74382827a937b 0x26fe17e883c8e0b 0x1cd24a9c9530e99)))) (q (q (q (w 0x6bc14549c19366 0x13fe27f830e9387 0x217442c847510c9 0x271e4dc8764938b) (w 0x1b724e4c7d10f9d 0x1f2c37146bf8d7e 0x84a36ec1950e12 0x1c6c18349cb808a)) (q (w 0x65435c86e8939b 0xb5403e82d08d73 0x5724e7c1dd0dd3 0x274e08689d18156) (w 0x107c23149d590d2 0x27660f1821093af 0x17124edc04510f9 0x1140b149dd83c6))) (q (q (w 0x278631f861e93bf 0x17024f1c0b902b9 0x43c0ae49e58abe 0x27a627b84c693cf) (w 0x1cc24f5c51d0a79 0x27be3b289ed8fba 0x1f443aa49f18762 0x12dc4fac74713e7)) (q (w 0x27e62af862693ef 0x160a4fdc60f0ae9 0x5524fec1ab0b3a 0x27041d849ff936e) (w 0x280e0d785829403 0x2222502c1af042d 0x1a94353888d0b12 0x2204205888a940f))))) (q (q (q (q (w 0x282e2c485729413 0x21fc43e8a0108ad 0x28362ab88489403 0x22c2507c557117d) (w 0x170a508c82b01e2 0x170e1b881df0bd2 0x123c509c41508c5 0x1f963b787e4942b)) (q (w 0x2b450bc245050d 0x1af635e87a29433 0x20ac46384e11161 0x7dc10285c48f47) (w 0x1e363ee878c9437 0xab2481c9030cc9 0x1332156c2af0332 0x1f0c3d542af8806))) (q (q (w 0x28761c7837a8f57 0x5723d3c7dd0f4d 0x97c17c4a1f82f6 0x65c0cd82aa9443) (w 0x13341c883789447 0x289e0228a25898e 0x1f32514c24505a5 0x243c2a04a2b8f1a)) (q (w 0x28b6080815c8a83 0x1f4a517c7bd0cc9 0x1aee3e086830d76 0xb4a3e0c3c70785) (w 0x1efa3e9c25904be 0x1f2435547bf9392 0x65400086e11463 0x28d62c386609467)))) (q (q (q (w 0x198a51bc62d0cc5 0x18ac4274a39890a 0x28f63e887a89477 0x1ea63d487d10efd) (w 0x21421aac3550025 0x1aac0004a3b9476 0x18ac30a46ab8d5a 0x28fe0fa81e48d5b)) (q (w 0x131a28cc4390a31 0xfb41874a418222 0x1b0636087129487 0x28e2389c5c90d09) (w 0x1ec0ae4a398526 0x12142a08a38948b 0x28e604a81628a83 0xf12523c70d0f99))) (q (q (w 0x16243324a4986ea 0x177e2ef85c09497 0x84a4a3c9470e61 0x240c2fe4a4d83c6) (w 0x13ee27d84fe9207 0x133227fc10f0999 0x131a527c113083e 0x1e943c94a518226)) (q (w 0x7dc0fe82128f27 0x294e0de82128f4b 0x130a3c7c7d10f1d 0x88c10a4a55882e) (w 0x29662ab85b694af 0x1c6c39fc7c90e7d 0x1cb63e4872c94b7 0x7424d1c4f31345))))))) (q (q (q (q (q (q (w 0x26ba52ec34b0692 0x172c3424a5f808a 0x298e03f84c894c3 0x297c43e4a658986) (w 0x2232533c87f0a52 0x11040494a698526 0xc3a535c08304c2 0x11a423183250916)) (q (w 0x29be1a3832e94db 0x6bc538c46908c6 0x29d6192846694e7 0x1fc2344a778922) (w 0x5840ae83bb14f3 0x29f613182b094f7 0x17ea53fc41d0999 0x15142314a818b96))) (q (q (w 0x1e063e187809507 0x26b23e1c32b0789 0xc3a4d6c87d07d6 0x13d42614a8589ea) (w 0x208a544ca6d150f 0x10f41874a8b85be 0x2a3e02283c0951b 0xef2548ca7710f9)) (q (w 0x2a4e43e89ad064a 0x223a54ac55102c1 0x107c4404a978d42 0x220a54dc51b1533) (w 0x1dc2314a9d94da 0x131a550c4c7153f 0x43c0b14a839506 0x118a552c0b91547)))) (q (q (q (w 0xe442634aa7868e 0x2aae022883c9553 0x8aa556c077098d 0x250c2334aaf8336) (w 0x2ac6234887e9287 0x12462458491061d 0x153c559c07f08c5 0x21fc441883d02c2)) (q (w 0x2204291851b0a4e 0x26bc2908a9c956b 0x13041b7810f107a 0x13042314a9d956a) (w 0x220443f81610a9e 0x1494294883d1106 0x2a7443e852d0a3e 0x2a760b1883c8983))) (q (q (w 0x2a7255ac4c10a5a 0x107c53688830a42 0x2ad443e836f0982 0x2ad40b189ae956b) (w 0x149c54e4ab58982 0x13062608ab51102 0x29ec41e4a9d94be 0x12441b788810a4e)) (q (w 0xeec54e84670a9e 0x2a6c2344a7b8982 0xeec53d89a91106 0x153c0ae44c18982) (w 0x2a760cb82b094f7 0x107c55aca7b08c5 0x220c296883d021e 0x21fc29288810a3e))))) (q (q (q (q (w 0x1306260887d0a52 0x299255bc49108cd 0x1141e24ab98982 0x149443e84c11577) (w 0x2ae44408527107a 0x2af621c830e9573 0x2ae41cb846912fe 0x25fe260887d077a)) (q (w 0x220c44084f5156d 0x2ae44bf851f0a4a 0x26b452f83be92ff 0x148c43e888109e6) (w 0x25fc43f89a90a52 0x2a424bfc4c11572 0x297e41e89af0a5a 0x43c4d7807f1511))) (q (q (w 0x2a12544c8810982 0x43c41e4a8589e6 0x2204544887d0a5a 0x2a46352888c9513) (w 0x152c0ae4ab78c56 0x13cc27a830f14be 0x2a242648a891102 0x20f252fc4c11102)) (q (w 0x1494293887d151e 0x21a252fc4c114be 0x11f43314a8985a6 0x21f41dc8a949573) (w 0x220254ac97f14be 0x2a542928abf821e 0x2b0420f84c49583 0x1494294888110fe)))) (q (q (q (w 0x29b254ac4c1152a 0x21f44d683e50822 0x26bc293852d1102 0x2a5652f8a95107a) (w 0x21f441e83b902c1 0x13cc44085250a4e 0x2a541cb8549061e 0x15264bf8a5f068a)) (q (w 0x20f40878a9b0999 0x146c44084c10a42 0x13062a489a91106 0x14842a4c0b91079) (w 0x2a4a4bfc4c11106 0xe8c192845f097a 0x13d424884f3061e 0x155c443497f92fe))) (q (q (w 0x152c0af4a5f910a 0x21f429685489527 0x13024bfc4c112fe 0x130403d897f155a) (w 0x2a56352888292ff 0x25fc44085270a91 0x148c55f45498982 0x25fe2a489af10fe)) (q (w 0x2a4a54dc7930b69 0x26a44bf84c714ce 0x26bc43f85231102 0x1306260807b0a92) (w 0x1a122a4c3eb1355 0x1c6a361c6c30f9a 0x1c6e18380011462 0x1a4c4bfc2670ca5)))))) (q (q (q (q (q (w 0x26ae123828a9353 0xbe24d7c24705ad 0xcb2349c69304ce 0xc3428a4a31868e) (w 0xf8429f45138a26 0x299e20e84628a2b 0x131c556c4430c39 0x60c4e94abf882e)) (q (w 0x2b0e1ba83bc9583 0x1332553caa708d1 0x26c0a84aa99552 0x91c3134ac58a56) (w 0x2b262bd8562958f 0x1b5a565c23b050d 0x18ac49a4acd8fa2 0x2b46495853a959f))) (q (q (w 0x12d4569c9f30fbd 0x146c26a8ad58d36 0xd741b1871a95af 0xd3c1a2858295b3) (w 0x2b76249846295b7 0x55256fc3790985 0x193a570c277137a 0xb4a30dc25d0c36)) (q (w 0xaf430b464f8222 0x1b0c3a94ae38b6e 0x172c2d846c3896a 0x2b961a580148ea7) (w 0x271c29f4ae78396 0xbf40a84ae988ae 0x2b343aa4aeb81f6 0x3ec25c8aeb0eab)))) (q (q (q (w 0xc1c4c3873c959b 0x101438d43e387c6 0x128424e830e8e7b 0xd8407884b8930f) (w 0x97413382d095db 0x2bc648b853e95df 0x2bce17e80ef02a1 0x162424289110cc9)) (q (w 0x2bd60be895e9223 0x12e257bc32b08d1 0x18643104af989aa 0x294e52982168c33) (w 0x14ea57dc6a105f1 0x1eba57ec4b71332 0x2bfe3ad86110ede 0x4a48dc91b0eb5))) (q (q (w 0x2c0607080e30396 0xdac35b87170e5d 0x17942df4b038002 0x2c1e0c08160960b) (w 0x187a47dc36f11f5 0x2dc0b14b09848e 0x2c3605c81629617 0x2c3e2c583df0bed)) (q (w 0x14ea588c10502bd 0x5523a4c7491216 0x542485c455136a 0xf542fb4af195e2) (w 0x2944db81509627 0x16742bf49b785fe 0xf3c29f4b15835a 0x1de42ae856c962f))))) (q (q (q (q (w 0x1a6c3f2874c9633 0x2baa58dc4570fcb 0x1f7c34d4b1d923a 0x2c862758ad0963f) (w 0x1f7a591c4d515a1 0x1f3e34d87cf0fa2 0x1c9418347df8cfe 0x2c963e686808e4b)) (q (w 0x118a593c0bb08c5 0x1f8c34d4b2980f2 0x2cae4c6867e8fc7 0x1f6e3ed89270a71) (w 0x2c6a3a6c76f0e99 0x1f9a493c0a505fe 0x2c6e34d82c50d82 0x1f9c383c7190e0d))) (q (q (w 0xa4c596c69b04ee 0xf1c1de4b2f813e 0x1f5c3424b318622 0x14ec3ebc76d0ede) (w 0x2cd616f82c09667 0x1874313843f1651 0x2ce6197845e966f 0xa1a59dc3310779)) (q (w 0x266429e4b3d8176 0x2d0603d8286967f 0x1a6a5a1c0a502a1 0x16242b649499292) (w 0x2d1e0e28288968b 0x2d263b489b308a9 0x187a5a5c1ad0afd 0x1c7c1834b4d8102)))) (q (q (q (w 0x2d3e196857c8e3f 0x24fe2be893f0b09 0x1c3e38787d1163d 0x99c16947d18586) (w 0x2d4e152828896a3 0xc3c2a483711675 0x2d5e086815c96ab 0x2c62543c373150d)) (q (w 0x1cf435a858b0ec6 0x115c1b180030002 0x1d1447383b108a6 0x1dbc3ee87850e62) (w 0x147429c876d0eca 0x12e22c5c3d50632 0x1c8c183473181f6 0x1d16293869a8e47))) (q (q (w 0x194a3b6c5550c39 0x97630e862704ba 0x197a2eec1f10bb9 0x5ac29d47dd921e) (w 0x15d40da85989633 0x1f6c34d45998ada 0xebc4f7853c8fb7 0xc1a5adc03716b3)) (q (w 0x27c429f4a5b94b6 0x1d6e3b7875a93e3 0x11225aec0a504ed 0x122c59c4b5f8122) (w 0x2d8e05b815c96c3 0x16fa5b2c07902b9 0x1c3c1604b6786ee 0x13fe1ba84fe8e1f)))))))) (q (q (q (q (q (q (q (w 0x13543a289290a79 0x1a6c56984b68e8b 0x2b4e18c83ac9253 0x54a5b4c31911cd) (w 0xc441d84b6b806e 0x2dbe0e0801496db 0x26024d4c4431351 0x2bc50a49818a42)) (q (w 0x2bae2938aea942b 0x2d0a57cc51b15f1 0x23bc4b74b4385fe 0x25be4ea87a091df) (w 0x2ba2570c2ff15c1 0x146c5914ae98a3a 0x2bc62908af09647 0x1d1257ec51b15f9))) (q (q (w 0x130450047458a42 0x1ad635a80009403 0x235bc6b70001 0x1ac400046af8d5e) (w 0x635980008d63 0x652359c6e10329 0x1b940ca46e18dc6 0x65637381948dc7)) (q (w 0xc1a180c7150601 0x1c8418346e58e3a 0x1a6e3f3869a860f 0x1b22369c76f0da5) (w 0x1c6436646c98e32 0x1b9e3e487728d9b 0x1b2a38ac7c90e4d 0x1f2437546cb8f92)))) (q (q (q (w 0x1bc63e486f08dd7 0x1aba180c7c90601 0x1f2c37046af8f96 0x1b963e586e48dc3) (w 0x1ac238cc7bb0ee9 0x1eec37146b18f76 0x1c763dd871e8dc7 0x238fc79d0eed)) (q (w 0x1e7418340018f3a 0x1c863b18740860f 0x1c8a35ac7630d69 0x1c5c36847238ec6) (w 0x1bbe38b86ee8da3 0x1bfa37ac7170de9 0x1c5c35b46ff8e2e 0x1c5e0e189788d6f))) (q (q (w 0x2d0a30dc43b0c35 0x149c56647278a56 0x1d8e29589268e83 0x1c8a3b7c6790bed) (w 0xeca3b9c47908de 0x1cdc25d8459028e 0x1f843f189f31366 0x1fc1694775963e)) (q (w 0x1e761b08ad28eef 0x2cd23ddc9f30e65 0xcfc49947c981ea 0x163c2c889328f97) (w 0x1a0c47f84b68fcf 0x249e4a485fa91ff 0x1bf24bcc2b90b69 0x27041d94acd8d6a))))) (q (q (q (q (w 0x2cd6078872695a7 0x189a556c4391559 0x1ada5a1c61f0876 0x2dce0aa8b718146) (w 0x1a145bac9a10971 0x2dde16f84e101ea 0x2de618d83130e35 0x189a3b6c4030ed9)) (q (w 0x1adc3bd4b7b8aaa 0x2dfe125862096fb 0x18825c0c6b70e85 0x2dc1434b838806) (w 0x172c4934b858492 0x246435f8150924f 0x2e263dd84b4970f 0x12da5c5c9c90efd))) (q (q (w 0x27d422a49a19342 0x11f404d8b8d896e 0x26843414b8f8816 0x19fa4d0c2df01ea) (w 0x272425a86110b5a 0x1f2430684b68b5b 0x26d40a7460d8d06 0x2e460fd85f2829f)) (q (w 0x2e562df8b938b8e 0x17da5cbc09f08a9 0x1aec3314b998b92 0xc6c1898ad88d77) (w 0x1e2639187889737 0x11f404d816d1215 0x176c391879a9217 0x2df42ac479b83e6)))) (q (q (q (w 0x2e7620c84c696fb 0x26825cfc0b908c5 0x175449949a189c2 0x25242fb4ba18bae) (w 0x2e8e2e585f69293 0x1cae35b872b0645 0x118a5cac3751729 0x3d43064ba58806)) (q (w 0x138425b460d89c2 0x1eac3ab4ba781e2 0x2bfe57f84b49753 0x10325d5c31108d1) (w 0xd8456a4bad94b6 0x1f6e1ea87da95ab 0xc3a5d7c0b308c5 0x12d25d8c50b0a1a))) (q (q (w 0x6dc3304bb38806 0x19fa5dac5950bfa 0x100c22f4bb78b96 0x2ee647384b50622) (w 0x119c5ddc07b08bd 0xca42cd857c977b 0x2f06194857c977f 0x119a5dfc55f177d)) (q (w 0x1c843bc4bc38166 0x972390c55b081a 0x157c2df4bc58abe 0x2f261948466978f) (w 0x18ee33282550c75 0x191632284130c39 0x119a31dc63b0cbd 0x191c30f4bcb816a)))))) (q (q (q (q (q (w 0xe1c1c183ac979b 0x7400186b6979f 0x114a5e8c3b1075a 0xe4c1bc4bd3881e) (w 0x9be137823497ab 0x13c25ebc109098d 0x16fa278c71d0ebe 0xdb238ec5e106e6)) (q (w 0x1d7e1d883ad003a 0x17dc2fe838d0bb9 0xc442334bd98b12 0xe341c185b097b7) (w 0x2a8620e8aa097bb 0x117a3c5c6b90f15 0x263429d4bdf8652 0x2eda5f1c68317c3))) (q (q (w 0xd242bf4bb78c56 0x2d2429d43498b0a 0x2f9608582d29693 0x157c5e3839116cd) (w 0x26564ca815097cf 0x187a5f4c24b05ad 0x2a1a5f5c6470482 0x13d627a837314c6)) (q (w 0x1a0a5f6c07d050d 0x3ac4d84bef8f9e 0x2eca4d8c4c70c42 0x28c56c4bb386b6) (w 0x2fce18c845297e3 0xf2c5fac5d50bed 0x2fe61948bbc97ef 0x2e925fdc42108c5)))) (q (q (q (w 0xd6c2644bfd812a 0x3006123828497ff 0x300e28084fd061d 0x16fc2e3839d1721) (w 0x24ae495853c9723 0x1cb44e64c0587aa 0x1e242cb4c078ebe 0x302603d84c68f13)) (q (w 0x58c233803116d9 0x302e20184c296db 0xc3a606c5e10b7d 0x15f2607c497091a) (w 0x167c5e04c118b3e 0x138c23685389783 0x15f41a38b4e9827 0x129424f830e969f))) (q (q (w 0x10f41cb88e8982b 0x2c161b98b0491d3 0xe401d86b70e5d 0x305e18c83b10ebe) (w 0x306635986f103b1 0x306e3f087ab0c21 0xa2a60ec5870af9 0x308605d8c1f848a)) (q (w 0x39a611c2670ca1 0x266425c4c25801e 0x102c5f94c278a76 0x1c6a3f2c7e51853) (w 0x108c3134c2b89b6 0x27b44cb8bb8985b 0x30be04c81509773 0xb4a618c397061d))))) (q (q (q (q (w 0xf545d14c33848e 0x190c1208620986b 0x2d365a6861c986f 0x183261cc55f1781) (w 0x5f40af460d85be 0x2e4453240418082 0x30f6195857c9877 0x299261fc4371249)) (q (w 0x28541874c4186de 0x1bde37086f69887 0x1cb64e6872d06d5 0x184430b82510c79) (w 0x311601481348c7b 0x311e221843b1249 0x2ef25cbc477172d 0x1e41694c498656))) (q (q (w 0x31361ba8c3a9897 0x1154229800b0645 0xc8e1928bbc8017 0x1a5a61fc43d187d) (w 0xdc46064c4f8c36 0xdd45318924981b 0x226044808294c7 0x14ea628c62b0d05)) (q (w 0x1b94394490f921e 0x315620188f498a7 0x15ba62bc30b0a21 0x5520d0c5910342) (w 0xd6c1e04c59814a 0x1c8c3db863898b7 0x31761c88a8c8c73 0x18e262fc5870b05)))) (q (q (q (w 0x2c9a218c2570862 0x190430e4b278842 0x1a14218867e98c3 0x108c08984cc8863) (w 0x290e1f38a4298c7 0x2baa632c37b1349 0xe4455e4c67814a 0x1bee37d8234957b)) (q (w 0x31a62aa81d30b6d 0x14fa3dbc7230f6d 0xeec2624c6b88ea 0x75c2db4c6d88d2) (w 0x31c62118bd698df 0x31ce03f807715ed 0x24fa63ac46b1891 0x14fa63bc57d06a6))) (q (q (w 0x1d343d747dd8fba 0x31ee1938c1098f3 0x69263ec399061d 0x102c22a41a58b1a) (w 0x2f0e4868bc298ff 0x17f2640c40b08a5 0x92c1694c838b12 0x1162643c107190b)) (q (w 0x2392644c4b513ea 0x1bfc39248e5864a 0x1e72645c2350dff 0x1e52646c3611712) (w 0x13ac5994c8f8e72 0x32462758be29667 0x324e275817717c5 0x2e8235dc62b0d75))))))) (q (q (q (q (q (q (w 0x199264ac6370c6a 0x12da64bc595052e 0x157c49f4c9981ea 0x194c0cd85f29937) (w 0x171443046878d0e 0x274264ec5c90b96 0x32860bd8c9f8202 0x1332651c49508cd)) (q (w 0x1a844e24ca58846 0x78c4304ca78d3a 0x11a41dd84cc9953 0xc444f84cab883e) (w 0x147c231846908d6 0x32be0f182d6995b 0x1a12658c55f0b8d 0x32a464e4cb385be))) (q (q (w 0x16545d04c9d8b96 0x292c42f45938b26 0x32a607b86b69497 0xc3a65ac2550d05) (w 0x23f265bc5070a0a 0x4442664cb986e2 0xb5412d82d69977 0x32fe08582d4997b)) (q (w 0x3072660c4d715f9 0x10dc30e4cc38aaa 0x89c1094cc5887e 0x33260f182d4998f) (w 0x84a665c55f1989 0x2ac0b14ccd8442 0x102c4fb4ccf821e 0x182456449f79902)))) (q (q (q (w 0x85451f821699a3 0x27fe04d89fe947f 0x15fa669c2270429 0x5fc0af4cd58356) (w 0x1141e14cd78206 0x336e4dc8a2e99b3 0x266629d89990969 0x2b4c6144cdd89ae)) (q (w 0x27d42294ad38632 0xe4c1bb49f58976 0x337e2e38c298b82 0x18ea670c9ef075d) (w 0x71c57247b78f6e 0x15ca671c06500d2 0x1624497c665125e 0x4ec038813e99cb))) (q (q (w 0x33a60e181b099cf 0x2e4e5e3855f1725 0x332c5a78353061d 0x92c6164ceb8abe) (w 0x904321861e99db 0x1db63b6875299df 0xb2678c1ab0421 0x33ce09b81390406)) (q (w 0x33d6078852702a5 0x28fa67bc327061d 0x67c2c24cf9833e 0x33f63c0856e99f7) (w 0x15d43d4c7a90c21 0x3406314867499ff 0x340e187843d098d 0x118c1a38d059552))))) (q (q (q (q (w 0x96c17c4d0788d2 0x58a685c1fd1a13 0x10e46184d0d9896 0xd14618c4cd0992) (w 0x344615282869a1f 0x2aec50eca1d0785 0x345615281929a27 0x64a4a1c9430785)) (q (w 0x174c3404d1780ce 0x279e05c89e69a33 0x189a68dc41f14e1 0xd1c6814d1d883a) (w 0x2aa405c846908c6 0x6bc1444d03883a 0x34860228b0a9a3f 0x1612691c0db0325))) (q (q (w 0xd2c0704d258656 0xf1468783c09a4f 0x34a63c985b69a1f 0x18a42ba8b8b0d05) (w 0x2e2e31386210aaa 0x1712695c2330c29 0xc82696c35b0b92 0xe5c2004c5398a6)) (q (w 0x34c651e86149a5f 0x2bda699c23304e9 0x1f0e19587c31286 0x10de21b845b1289) (w 0x17ca22dc32b0b05 0x11ac5ed4943840a 0x34d611686ac97b7 0x11a423183291a09)))) (q (q (q (w 0x34e625584629a6f 0x34ee087807b02c5 0xa1269ec3c718b5 0x35061448d3f80f2) (w 0x18823dfc7bf0d01 0xfb41984d4380f6 0x351e2e586809a8b 0x28ca6a4c10d02c5)) (q (w 0x171a012c025004e 0xec2013c5c10726 0xf642fe4d4b8632 0xf54670853e9a9b) (w 0x353e052845499c3 0x220c41e81710fe5 0x354e081815c9aa3 0x17026aac4eb0a75))) (q (q (w 0x2945704d578bc6 0x35661ea83ae95c3 0x9c2e0894305a9 0x135c59f84b89287) (w 0x1ad43794b3f8d32 0x44416b46f383b2 0x274608789d09ab7 0x12e46aec7bb075d)) (q (w 0x11d457e4d5f8d32 0x358e2058afc9ac3 0x19826b2c9cf0339 0x7740ce47bf8f7e) (w 0xa741508d649acf 0x35a63d089bf10d2 0x6744df886905d6 0x35ae3d0829d0542)))))) (q (q (q (q (q (w 0x15d420583111561 0x1a644cb88f3174e 0x172c2c487be9563 0x1d944768b188f7f) (w 0x2204558888309c2 0x2224089807f0d4e 0x1a6431585570f7e 0x25ea3dfc885111a)) (q (w 0x222c558c61f1686 0x16ac2b087bf1633 0x1efe16b888f051a 0x13843148b750d05) (w 0x44c03f88810c42 0x27742e0835b0ac6 0xb5c07587bf110e 0x67c0d7828104fa))) (q (q (w 0x208c108888f0d32 0xb640fe82e9040a 0x359c0ce8d6b1ad2 0xa94150883d10d2) (w 0x1efe4df87a1053a 0x6740fe81f70421 0x7dc08682d696eb 0xbd40bd8a2c9ad3)) (q (w 0x9f40ce86771ad2 0x1efc15080b116ea 0x5ec4ea4a2d84be 0x215451182fb05f2) (w 0x97c33b87bf145a 0x28b60d882109447 0xaa40ce81f703fa 0x288e12f8a23054a)))) (q (q (q (w 0x215417d8d6510d1 0x220420f846096eb 0xc4418c836110fe 0x1d944f683b1075e) (w 0x36c41184eb0a7a 0xf5c4ea816502f6 0x1fcc56080ab1106 0x854018803f13b6)) (q (w 0xbec43487bf0d32 0x35226b2c1c510aa 0xd844404d698156 0x35966b288849ad7) (w 0x35b61b083d7167d 0x35945ba825912c1 0x1efc42a82fb10d2 0x1a9c4414b759446))) (q (q (w 0x2ebc43f84751acb 0x198c2c4846b1112 0x184c3d387bd0cc2 0x204445862b0aae) (w 0x1efc146822d0492 0x2dd4152888d110a 0x2dd43df80b10516 0x35be31589a096eb)) (q (w 0x5826b8c88b0816 0x5726b9cbaf01b6 0x9f45584d7580fe 0x18ac44586550cee) (w 0xaac12c8ab09aef 0x19dc315888b1aee 0x2dd40df85ab0ac2 0x6fc0d84d778caa))))) (q (q (q (q (w 0x102c67f4d7996ea 0x1d4c4444cff8632 0x1eb444187930d4e 0x1a6457f861109aa) (w 0x11a45378bae95ff 0x33fc43f8aff0806 0xe8c0cf88850aae 0x3d46b64a6f86c2)) (q (w 0x60c41187f31106 0x2bfe0b2817b0302 0x2c432a8a6f1631 0x2dd46bc827d0f7e) (w 0x19dc2d585611aee 0x243e487866294df 0x2ebc270887f08ea 0x60c06d88231106))) (q (q (w 0xa3434c816502f6 0x1140b04cff8f7e 0xf7417089329af7 0x198429e86830b22) (w 0x11fc48087650f9a 0x2bf43ab89970906 0x1140b180eb096e 0x1fcc441840309c2)) (q (w 0x6040c18cff1046 0x21f46bd816502f6 0x2c4146869914de 0xa740ce81e70f7e) (w 0x35dc5ba8d79037e 0x11d443f43dd910a 0xb7c20f8c930b23 0x21a441188830106)))) (q (q (q (w 0xb3c0bd818301a2 0xfc08789d10fe6 0xf744408ccf041a 0x35dc6bc80b104fa) (w 0x2dd451187bf0d32 0x288e0bb8d6c87bb 0x2234537c2a50361 0xf765ba81bf07ba)) (q (w 0x1fcc0bb83d716b1 0xba4018803f1046 0x359c08682d50f4a 0x21540ce82fb10d2) (w 0x1efc34c82a5054e 0x97c5444b75837e 0xaac17d8a8984b2 0x6fc0d78c9390aa))) (q (q (w 0x96413e82aa99ff 0xbec4b74d77837e 0x4344344d7990aa 0x6bc42a82fb1afb) (w 0xb5c04084cc9aff 0xebc1ad83611102 0xf5c29e876513da 0x13ac01889db041a)) (q (w 0x208c3f9888302c6 0x6040c180c910d2 0x35e417d816502f6 0xf746bf869910aa) (w 0xd845ac4d818f7e 0x36025acc69907ae 0x28fa6c0c3dd035e 0x16ac4ed8163021a))))))))) (q (q (q (q (q (q (q (q (w 0x22040888a3e9b07 0x58c2d580eb1ada 0x5940c087f31b06 0x60c441817b1046) (w 0xb4c0ee8a209adb 0x2886266808105ae 0x161414582490ac9 0x21a26c2c2fb10aa)) (q (w 0xc441ad8d851442 0x2d641d883af1102 0x27b46b6803102b2 0x360c1eb853d0eca) (w 0x208c3f9888309d6 0x5ec0c081830192 0x19dc3df869902ca 0x3266c083dd0b56))) (q (q (w 0x2d5a1eec3490659 0x288643487bf0192 0x35b6145807d16c5 0x32451082fb10aa) (w 0x1efc05587bf1b02 0x2886315888a8193 0x27426c0c0ab02c1 0x220c4408d838306)) (q (w 0x198a6c3c4eb09c2 0x27b44808b6d0b22 0xf5c29e87650ed2 0x5940c180db1106) (w 0x1efc146869902ba 0x1fcc022887d1b0e 0x208a6c4c7bf007e 0x36263df8d89143e)))) (q (q (q (w 0x33fc6c5c55f0b09 0x21fc1888319110a 0x1d944f68b6d0762 0x220c6c383d70a7a) (w 0x5ec0c180db1046 0x18ac445815d02ca 0x32444386991b12 0x1fcc022887d0062)) (q (w 0x33fe32a87bf007e 0x3626442831910fd 0x8441ad8d8716e9 0xba40fe8a1b1046) (w 0x21a456086e91106 0x21540ce82fb03be 0x223415282a70552 0x1efc022887d19fe))) (q (q (w 0x21a25bac0c9110e 0xbec0ef87a505aa 0xa9c1548855033a 0x157c2bf4cff854a) (w 0x1efc5ba81629b1b 0xbec14e885496eb 0x7146c7c869033a 0x85c10a81e303be)) (q (w 0x22046c384b89b23 0x404087875b1046 0x15541ad856f0f0a 0x22242e085c50b12) (w 0xa740ce82210402 0x3ac06488870d32 0x35fc44281bf033e 0x1e1610387bf16ea))))) (q (q (q (q (w 0xbec12f82d110d1 0x81c3c288550556 0x1e166bb888d037e 0x361e0f181df1b1d) (w 0x2dd46bf8a6f0f09 0x6fc6c382130f7e 0x32606488871b22 0x21fc18c8b8b1ae1)) (q (w 0x21f434c856714e2 0xa2c0cf82df09c2 0x22123c2c2fb10aa 0x223414587851afe) (w 0x220417d8855054a 0x1fc08789d51046 0x1140ac807d0202 0x3263df8b750192))) (q (q (w 0x3223c2ccff1925 0x1e12064c7bf0156 0x1efc05881b11afe 0xb423c2cd91037e) (w 0x35dc15589d584be 0x215417d88690d3a 0x6fc6c380c9111e 0x1fc3104a6f9b22)) (q (w 0x58c330862916eb 0x158c2b788f30f7a 0x22242e085890aaa 0x223444282210402) (w 0xa9413e81af033a 0x84c3c28a6f053a 0x36440cf81bf1b0e 0x357a3c2c7bf051a)))) (q (q (q (w 0x1a841ec888309ae 0x1a7c41188811112 0xc40758101021e 0x135c54c887e94df) (w 0x14f441188ed08ea 0x220c0b2817b19c2 0x1d9405586a102ba 0xf6434c83af13da)) (q (w 0x222254cc35b10fa 0x29bc54c8b8b8d3e 0x361c2f385c506b6 0xa94150819d111a) (w 0xc4064888f053a 0xfc3f9804510fa 0x8423c2c7bf0f0a 0x674537c1c5037e))) (q (q (w 0x1ba412f82eb1927 0x215417d886903c6 0x1e16064888f0f0a 0xbac3df824512c1) (w 0xa840ce80c9111e 0xc442c24ce1853a 0x1c8c10d819499ff 0x16dc1f083850bfa)) (q (w 0x60415d87f30b66 0x18bc2018d750c2e 0x1984476848308fe 0x28f43cf87bd0cca) (w 0x15bc3bf88f30f1e 0x21fa10dc5890aae 0x14fc188847508ce 0x23cc4c983e10ae6)))))) (q (q (q (q (q (w 0x36c3de87c50fe6 0x35d433081650302 0x222c30f86270c52 0x22142b085890436) (w 0x1a64145819f035e 0x2c43c28887051a 0x79c152888d0f7e 0x220c14e82a1033a)) (q (w 0x223c34f88890d42 0x133444040db8192 0x21f43f98aff1532 0x5740188045007e) (w 0x9f403e8081147e 0x223c34f888901b6 0x2c43c288870192 0x21a4152888d0f7e))) (q (q (w 0xf746c240db99c2 0x102c6b0421b910a 0xaee49b875884fb 0x1d660188b5913b5) (w 0x1dfe12c825f12c1 0x36c42a82fb10d2 0x7146b348ed8f7e 0x1ba24b0c217042a)) (q (w 0x6746b38a9985d6 0x23b457fc961037e 0x1fcc44184d70eb2 0x5ec0c081831046) (w 0x1e1444387bf02ca 0x36c42a82fb10d2 0x36c6bc80c9111e 0x34404147599102)))) (q (q (q (w 0x92c4b780ab0846 0x21a43df87590222 0x23b606d885505f6 0xc4418c85811109) (w 0x14fc3b289ed0762 0xf5c20f887f08ea 0x34444182c70106 0x1fcc108888d02ca)) (q (w 0x6fc4b780ab1582 0x276c0e282a9039a 0x2bfc0ce8031007e 0x223c34c825f05d6) (w 0x1efc3ac81110192 0x36c42a82fb10d2 0x3463c288ed0aca 0x9640408a2715fd))) (q (q (w 0x1d6408880d105a6 0x36c42a82fb10d2 0x1e14064888f0f7e 0x85c0ef8a3e8193) (w 0x36e26b8b5881a3 0x77c2c0c5e70b81 0x7743d282d48bcf 0x1e1612c89d48eb3)) (q (w 0x1efe1eb83e11135 0x23b626a84d7106d 0x35ca4b7c18302c1 0x83414549d58162) (w 0xac257fc0bd00fa 0x6fc670c1930926 0x66c05e828b02c2 0xac41f48c0e9abf))))) (q (q (q (q (w 0x66c0fc8d5f00ce 0xcbc1038ae7037e 0xd1c05e828b035e 0xfd448888889abf) (w 0x220c033888d078e 0x2024442802f181e 0x35860b28cb9030a 0x29b42a68371151d)) (q (w 0x358405e84630326 0x81c1978d5f03ca 0x4041468699035e 0x11a45738463068e) (w 0xa2c57f816100fe 0x153605e80c900fa 0x118c113854f1a45 0x2b9c672888895cf))) (q (q (w 0x22140ce829f111a 0x6fc0cf8101051a 0x11a4188846308d6 0x1f414581af00fe) (w 0x3382573c0bd02c2 0x84c573819b043e 0xa2c0df81010192 0x153403f846300fa)) (q (w 0x29ca2a6c0bd02c2 0x1fc145854d008a 0x2a5a2a6c0bd00fa 0x12144074ae789c2) (w 0xf644884aff9172 0x1a641eb89f099c3 0x339634e888e93e3 0x220424284d5111a)))) (q (q (q (w 0x1d9429e80c91012 0xf5c4f88b6d13da 0x5944bb80310d32 0x119c188841f02ba) (w 0x21f444180bd08c6 0x25dc022803f0fe6 0x357e01f87f29a47 0x21f26b0c54d12ee)) (q (w 0x204234831113e2 0x11ac0b281af0516 0x4f434f850e9ae3 0x97c670802d1112) (w 0x2214158888d0336 0xc240c9880910fa 0x32414686990956 0x105420f815d02ca))) (q (q (w 0x20414581bf00ea 0x35c433880bd14e2 0xfc05e815d0062 0x35844418977008a) (w 0x29ea016c54d1a46 0x35bc4474977817a 0x220454886990d42 0x2c9c201841f1116)) (q (w 0x5fc411897708c6 0x15340ae8869005a 0xf84488402d817a 0xbec42a454d82f2) (w 0x27c2548c86912ef 0x118c234846b0622 0x348e1b083ac99c3 0x29c26b0c10113c5))))))) (q (q (q (q (q (q (w 0xb45484d6f8842 0x35ce086815e9ae3 0x118a4f1c10d13c5 0x357c0b14a6b94d6) (w 0x357e6b8810d0172 0x44420f8a271549 0x19c41564a2783c6 0x324535824508c6)) (q (w 0x64a535cd710172 0x3243e982d315f6 0x2040ee8d5f0092 0x35c40868d7114d6) (w 0x223c26a8b5894d7 0x276c34e8d779102 0xc406482ad1106 0x56c1068c1f110e))) (q (q (w 0x29ac0bf8103161a 0x289c0f18d5f02ca 0x2c366b889e31ae2 0x2bf26bcc9e31ae1) (w 0x33844414d8789aa 0x307a670c03113b6 0x124c6704a7394e6 0x357c2318a73055a)) (q (w 0x58c0228d7902ca 0x32405c8d71021a 0x29cc04082d694e7 0x29ce6b88b0d021a) (w 0xeca586c415061d 0x22ea5c4c6991712 0x23b6476882909d6 0x215a5c6c6991719)))) (q (q (q (w 0x1d2463f4ce18632 0x357e2ab885e8e93 0x35c6149847d0d75 0x1cf26bcc6991691) (w 0x2d626c7c36306ba 0x5dc06d4d9182ee 0x1e844e9880881b7 0x337e0f18cde9b27)) (q (w 0x2e0a6cac1e30b8d 0x13544404b838c52 0x12a635284a89b2f 0xc24186839b0aa6) (w 0x365c09b8cf31106 0xc342544d97899e 0x12a667985530612 0x35c46ccc6211115))) (q (q (w 0x1a9444689a910fe 0x12a46b8c2d910aa 0xe6c67944a9817e 0x12a62548d71026e) (w 0x12a444181791aed 0x1ec0378a251b2e 0xb5c0f1888702ba 0x4346c980bf05a6)) (q (w 0x276c022803113c6 0x19dc6b9803f0fe6 0x12a44c7888e8953 0x2bec44144a9821a) (w 0x35de41184d71ae3 0x35c2522ca451449 0x29144408d771b22 0xbac17381e3110e))))) (q (q (q (q (w 0xc408682d305ae 0xfc3f989db008a 0x35c625488231ae6 0x35de184830b0a2d) (w 0x155430586251115 0x272425a85b70d06 0x189634c89f30f1e 0xf646c9c6a71111)) (q (w 0x220c3128733075e 0x1ec1b084e11b22 0xbe40ae888104ce 0x78c0ee8887148a) (w 0xb4c16b82d903a6 0x114018810d0d32 0x35cc01f87f313b6 0x35c444784a91046))) (q (q (w 0x1e8a254c10d16ca 0x204169462591da 0x32123d1c113099a 0x172c4244b7596ea) (w 0x12a625487a09ae3 0x36461fb83fb061d 0x8946cbc2210339 0x355e0ef8d569b37)) (q (w 0x92411d819d0ac6 0x94c1c387ca9b3b 0x19fc2fb81ef036e 0x14f23e5c5f90d02) (w 0x7945374d9f87aa 0x16242fc4da1832e 0x369600880e09b47 0x369e22989c10759)))) (q (q (q (w 0x9ba65fc2ed197d 0xd8425c426f849e 0xff61fe830e9b53 0x15b26d5c10b098d) (w 0xcbc5de47a98f52 0x25262e589489b5b 0x241a6d7c4d51085 0x6726d8c353068e)) (q (w 0x168466a4db38356 0x33526dbc19d1b6b 0x36ee0ce8db98b3a 0x6ac2bf81c90429) (w 0x36fe0ef819d1b7b 0xf026e0c66f0511 0x10c1e04dc386ea 0xbda6e3c3f31b8b))) (q (q (w 0x1f8a17ac2f50336 0x322217bc557126e 0x32407149378816 0x219423e88049b93) (w 0x37361a785a89b97 0x373e23a847d1021 0x373c40c84771189 0x2294242880c9033)) (q (w 0x35b605b8d6c9ba3 0x206640c8dd11159 0x2242456c36111ad 0xa1a6e8c80b08ee) (w 0x20526e9c4630102 0x374a40ac8bf08ee 0x15843134dd3817a 0x21fc5398dd29bab)))))) (q (q (q (q (q (w 0x11ac404888308ee 0x21fc0168dd29baf 0x1a94404888d08fa 0xacc235883d1bae) (w 0x3722016c97705fa 0x26344f54dd380e6 0x13ac16f83e10d06 0x19d444788890c52)) (q (w 0x11d4446869d0d46 0xd5c1a58bc310fe 0x1cc07280130612 0x5ec44187f31046) (w 0x6a46e981650302 0x21540588289050e 0xbec01680c908d6 0x26361a8801285f7))) (q (q (w 0x2c46e4807102b9 0x11ac17d81831522 0xbf441e802d0566 0x31fc63c8616805b) (w 0x70c10a42fb8816 0xdec4754bc38392 0x59c6174dc98612 0x374e18c8ae8985f)) (q (w 0xd842ab82bb0975 0x131c31242bb8d32 0x1bd43974dd7899e 0x1e2618987889bb3) (w 0x376e43183d510ad 0x129a6eec08f01d1 0x1e82253c309061a 0x149c39849db93b6)))) (q (q (q (w 0x353e2958d4e8e63 0x333263fc52318fd 0x14945764ccd83be 0x1e76292879c95db) (w 0x2daa5d3c527174d 0x14746094b6b8a5a 0x24ee293893a9827 0x2e3a62cc52b18b1)) (q (w 0x14943f24b8f8a46 0x29160878a448fcb 0x242a3c4c3190f11 0x148c4fa490b8a56) (w 0x32262918c8893eb 0x369a4ffc52b13fd 0x14ac5b94da78a52 0x1dd6296877496e7))) (q (q (w 0x2e5a60bc52d182d 0xbf449d4b978a3a 0x24ee2918c8085fb 0x3162191c4970645) (w 0x147c6ac449785fe 0x320628f8d9e98b3 0x1f6a5bac24b16e9 0x149456a47db8a3e)) (q (w 0x27de29189f695ab 0x3232569c52915a5 0x1146894c8d8a52 0x24de29189369a27) (w 0xf26acc1fb0bdd 0xdea6cfc6b10d8a 0x194c30f4ddf897e 0x18ac4a94de19686))))) (q (q (q (q (w 0x102c66049539276 0x2ba40188a389983 0x133c2634a3993e2 0xb407a8d6295d3) (w 0x378e2ab856e9ac7 0x33a26f2c3751a1d 0x1a645994de78af2 0x22841eb87fe9667)) (q (w 0x1fac1eb88249bd3 0x2cce16f8b328fd7 0x84c2dd81fb03c9 0x2dda6f5c045151e) (w 0xf5c3f94b7786c2 0x5f40174ded90fa 0x1ac033830903f2 0xfc10985a706ae))) (q (q (w 0x336443e83d70fe6 0xf1c0d781a90e2e 0x11401f8dec8e2f 0x25dc6b28717042a) (w 0x2dc5654717937e 0x208c0b28b329bdb 0x1fcc01f8af512be 0x223c441887d07ae)) (q (w 0x1a7c35385c91bd6 0xacc1e3802d0c0e 0x1a8c38b4b33937e 0x67c10a47179666) (w 0x23c44404b338062 0x59426784d51aea 0xb434c853f0a72 0x37ae4bb89bf016e)))) (q (q (q (w 0x21fc4428bf310f9 0x58c53981af008a 0x20403f82870516 0x2dc01686990806) (w 0x36625f9c977137e 0xac433182630c56 0x3674143828d0192 0x2dc01681af0352)) (q (w 0x36764468977137e 0xa341248a210cc5 0x2fcc6ce8d410516 0x1d943b489b91202) (w 0x220c446888f1bd6 0xb435386a30d3e 0x28864bb89bf016e 0x28825f9c77b0ab9))) (q (q (w 0xd845694a218e2e 0x21f4512888115a7 0x221c0b18031008a 0x114569887c9b3b) (w 0x135413e4ad38062 0x2234447816501d6 0x1a7c4af81631106 0x9f644086a70d46)) (q (w 0xac26f5c07f02c5 0x37be5c280c90d46 0x37bc4458aa304f9 0x84c0d481e50336) (w 0x26fc05b82b3042a 0x289213eca2112ee 0x221c5698881021e 0x26cc22984031442)))))))) (q (q (q (q (q (q (q (w 0x1c5c01883b10e6a 0x9f4022887d0632 0x2a8e34c802d137e 0x2a8c44582490c4d) (w 0x1cd44d984530806 0x22142b083190762 0x1c5c4bb802d0d32 0x11443e80311442)) (q (w 0xd2238bc9bf04fa 0xa2c19682490aca 0x11438b81af1b0a 0x26fc05b844b04fa) (w 0x29c213eca2112ee 0x1f40d78163008a 0x29cc1438d410102 0x25dc05b827d10fe))) (q (q (w 0x351455d427d937e 0x2045384717951e 0xa1a510ca73050e 0x1a646484aa384b6) (w 0x162e1c2858a95a7 0xa2a648c10116c5 0x188a6a2c0b70492 0x114c2ba84030aaa)) (q (w 0xec439a89b30f02 0x21f43f9831907b2 0x1a640188045007e 0x2dc6f54623805a) (w 0x19a45c24d858c42 0x21fa6c2c2491b0a 0x92451086690c46 0x361402280b7170a)))) (q (q (q (w 0x35140cf81af110a 0x25dc13e89bf1112 0x1d944b88a948c47 0x21fc18c83b113da) (w 0x32453988851012 0x1a641458287035e 0x25dc05b8031005a 0x21f401f87f307b2)) (q (w 0x16ca4b8c9bf008a 0x280a6c2c88f0b96 0xc6444281af1b82 0x27c4656831110fe) (w 0x5740b286a51106 0x25dc05b8031005a 0x21f401f87f307b2 0x25c4040807d008a))) (q (q (w 0x25c64df827d1112 0x22041d889c11275 0x221c14f89389383 0x1f420582bb050e) (w 0x58c075810f1102 0xc640d4819f137e 0x2dc4bb81af110a 0x84c311888b137e)) (q (w 0xaee4bb8971042a 0x21fc311c0bd1441 0x6bc4df83a30576 0xaee4bb8971042a) (w 0x344c6e0cdc90661 0xa7c0ce81df1b93 0x1f4080828714d6 0x26fc0b08163021e))))) (q (q (q (q (w 0x2dc4bb81a9035e 0x84c4df82bb10fa 0xaee4bb8971042a 0x222a4b8c4d71ac5) (w 0x924040807d1b3a 0x358e08789be94d7 0x220a6ceca7317d9 0x35ec1e388ef0aa2)) (q (w 0xc4418c887d19b2 0x1f1447989930ae6 0x22142c486650f7a 0xa1c0cf8d7f051a) (w 0x22340168d630516 0x22246ce887f00fa 0x25dc4df82bb04fa 0x5d60ba88228aa3))) (q (q (w 0x26fc4bb80b70aa1 0x26fc05b89768aa3 0x15446bdc1631ac7 0x13344e04d7f937e) (w 0x15fc50185bd0622 0x21fc15881cd1b42 0x32453982590102 0x3514144828b1116)) (q (w 0xc44bb802d0d32 0x35fc01f87f307b2 0x15446b189df10fa 0x9f44448211137e) (w 0x14a4e0c2b30576 0x27412a80c1004a 0x202432f8665192e 0x60c36489011046)))) (q (q (q (w 0x220c39d873502fe 0xc6451c83b11402 0x2214510858910fe 0xf644bb802d0d32) (w 0x5740b289df10fa 0x6bc4e04025937e 0xc401f87f3004a 0x22342a88d631afe)) (q (w 0x9f44bb89bf1112 0xd242d440258576 0xc4450140c18afe 0x336c22b427d8b0e) (w 0xaee34c83190b12 0xa622a8c3d51ba5 0x238a14cc6e10e12 0x2d8a370c8d10b12))) (q (q (w 0x165a384c0b717da 0x135c61345978f16 0x26fc6f689768f17 0x94111821f033a) (w 0x18844b8888a9383 0x208c087807f1102 0x257c57a89df02ca 0x29cc131887f016e)) (q (w 0x87c0ce89c104b2 0x1fcc43e803f0446 0xf540128977137e 0x1a94158497187c2) (w 0xa2c0df822b0336 0x277c4b7807d050e 0x21f44418045016e 0x944bb87f307b2)))))) (q (q (q (q (q (w 0x5824e0c9710bea 0x220c0c28a01816e 0x25c44bb89c1007e 0x1fe41ec889492e3) (w 0x25d601f89749383 0xa124b8c971137d 0xb7c6284a398476 0x170401385f295eb)) (q (w 0x23342c488de984f 0x8640168902919b 0x29aa46fc971004a 0x86c4df8977005a) (w 0x25dc145887f0aca 0x161210dc9bf008a 0x19bc50143dd87ba 0x27c454a490392ee))) (q (q (w 0x1fcc01689030622 0x11443e8031043e 0xa7c0ce82b301a2 0x35b40b28025038a) (w 0x1702481c9bf12ee 0x29cc10d89030ac6 0xa2c124820103ea 0x67415980d1016e)) (q (w 0x25dc01281c5053e 0x1a9468a421b937e 0x82c0b181610202 0x67410f80b70436) (w 0x25dc0e2888d053e 0x2fb210dc9bf004a 0x2dc4ef8903816e 0x26fc4bb887d14d7)))) (q (q (q (w 0x1e7c5408ce497db 0x9410c879d13da 0x188c4bb4c9792e2 0x162c2fd4623937e) (w 0x26e435e8b691276 0x14e43b2876b13da 0x1a74441888f09aa 0x86401686990d4a)) (q (w 0x325c18c8971004a 0x2fb41d1862310fe 0x35022c5c8810ace 0x162c4428623835e) (w 0x43c585458b92ee 0x162c6a0820b0ed7 0x26fc0128977111a 0xd8425d421b8436))) (q (q (w 0x82c48181628b17 0x26fc01289770512 0xa2c0d788849207 0xac446f82590b12) (w 0x240c14680c9038a 0x86c32a802512ee 0x86e4df8977016e 0x350412c80b70515)) (q (w 0x8840ce897711bf 0x9410d8889044a 0x25c61b085b69207 0x240e4bb81af1205) (w 0x22044118165167d 0x220c087810102c2 0xd6c1e383f1016e 0x22244bb8abb19b2))))) (q (q (q (q (w 0xfc66bd80eb0436 0xed438b8a7314d5 0x86c444890312ee 0x1a643c543f187e2) (w 0x1e2e53982868d33 0x208c0b286991ac9 0x43c08081611102 0xfc454780b706b6)) (q (w 0x22244bb802d10fa 0xfc66bd80eb0436 0x1384585c69f111d 0x86c444802d13ee) (w 0x2e141318620805b 0x208c18c802d1116 0x1fc080887f1102 0x25dc510823b021e))) (q (q (w 0x8840ce8903110a 0x9410d8889044a 0xfc41d18d7b01d6 0x237a016c977016e) (w 0x6744bb802d0416 0x86c44482250442 0x1ba2012c9bf004a 0x77c108402d83c6)) (q (w 0xfc61c985f08437 0x24ca033c04300cd 0x2d41434297852e 0x240e283849091bf) (w 0x25de07884e1171d 0x21924dfc2390339 0x372c42c49f78c56 0x2cfe2c486609443)))) (q (q (q (w 0x187237bc6f70439 0x3b435b4bed883a 0x325e04b86b681db 0x26fa66dc10b0991) (w 0x339616b82d505d2 0x1f4a68ac107059d 0xd1c5464d6380ee 0xa2a546c46308d2)) (q (w 0x31fa6bdc1af00ee 0xbac0ce4d7f88fa 0x31e663c86149b3b 0x21126e5c07705ad) (w 0x8042e04dd38d4e 0xd6c2664deb984e 0x37be0d782849bdb 0x26fa574c40315d1))) (q (q (w 0x37c61438289035a 0x1a0a3e7c7cf18a1 0x1f345c1c4b71706 0x37ce48c89210eb6) (w 0x20fa6fac5890add 0x11e432f4df78632 0x9da6fccba10b26 0x1e146494dfb8466)) (q (w 0xa7c151819c9927 0x37fe17382d29bfb 0xeca5a8cb511611 0xa22700c9190e72) (w 0x3bc4144e038352 0x2644064e0581f6 0x254231480d814a 0x201c2428ad09c0f))))))) (q (q (q (q (q (q (w 0x34ca704c4c110e2 0x3ec40e4d33804a 0x26c42c4e0b81ea 0x2bb2402c80d100a) (w 0x5bc3fc480d93e6 0x121429c485982da 0x341e20e8d069c1b 0x9e2707c0250fc5)) (q (w 0x3bc6174e11814a 0x1c3e012870e985f 0x18822c0c1e10b01 0x10fc4bd4e138cd2) (w 0x17043018dea9c2b 0x9246a182868c07 0x350e03c8d429c2f 0x9560d982550329))) (q (q (w 0x4e409a802b0a1d 0x34ae2058d2a9c33 0x386e1a8805b0025 0x2ca270ec2470c41) (w 0x66c54e4b298102 0x387e2718722953b 0x257a2ecc5d90d09 0x78c65f4e21807e)) (q (w 0x2fd61ed8bf49c47 0x170461382050dd1 0x138c3924e2583c6 0x34fc68f4e2789ce) (w 0x2c5e2418b169c53 0xb4a70fc4e71c3d 0x38a2715c107047e 0x26240d780c1039a)))) (q (q (q (w 0x2600481a69c53 0x2f0e2bf8bc30181 0x38b6148828f0d71 0x19be0d7866f1a81) (w 0x32ba717c10705a5 0x6bc1228c1f00ee 0x38ce0d78d3e9c63 0x294271ac0310785)) (q (w 0x10c51f4e378846 0xfc0af4e39835e 0x38f61c385f69c77 0x16ca71fc4d71255) (w 0x135429e4e418f26 0x11fc2418c529c87 0x391e3c282b09c8b 0x1332724c24505ad))) (q (q (w 0x108c3104e4b8b7a 0x393e07b86aa9c9b 0x383a728c55f1b69 0x24aa729c5cb1c82) (w 0x16bc25c4e5587ae 0x27cc5c145af8d0a 0x67c1074b839392 0x390e1f08e42841f)) (q (w 0x1c6a72bc0a10d55 0x5c21a8003067e 0x14ec29e86830716 0x494091815302a2) (w 0x1b4c35f89930f9a 0x13ac16087110e1a 0x148401282df01de 0x3ec26a8994802f))))) (q (q (q (q (w 0x2bb2091c521004a 0x9449041258eaa 0x10d626b8c988717 0x1b4e4758d2f0781) (w 0x38fa386c91d16d5 0xdc41e0491d804a 0x28d64808a349a5f 0x14e271fc55d0add)) (q (w 0x20144204e598906 0x397655882869cb7 0x122272fc3610e61 0x1712244c6e50ea2) (w 0xff2372c1f50402 0xf3c1d643f987f2 0x1cbc392836d062a 0xff6014806886db))) (q (q (w 0x2d2a3a8c5570c2d 0x440724b4b839a 0xefe1ad83be9cc3 0x155c58f878f0b6d) (w 0x96c12f82849cc7 0x30b61248c2c9ccb 0x382733c1a91a81 0x18ac41b4e6986a2)) (q (w 0x2c8c44048339066 0x2b3411b4837911e 0x238c26a88b8846f 0x11d41eb889e959b) (w 0xbe2735c53b0a7a 0x39b616982d703ee 0x39be35886cf01fd 0x103c07f86d10e85)))) (q (q (q (w 0x1b4610c8b3281ff 0x1712738c4d50d05 0x67c4ab45e98bd2 0x39d60f085e89ce7) (w 0x39ac29d84750ff9 0x20d43f58c6a9cd7 0x238c6f48c6a9cef 0x31ae7358e7709d6)) (q (w 0x1efc3fa83d50ff5 0x1fd62d085828f7f 0x224a735c4771011 0x14ec29f84d507ae) (w 0x2fbe26a8bee9cef 0x77473cc21f0425 0x29a653488089cf7 0x112c402809f1005))) (q (q (w 0x88c0d482149cfb 0x1d6c22784b69cff 0xbac173819c9d03 0x24647408b869d07) (w 0x16ec5ea4e8195a2 0x1ffc26a87f697ab 0x36be6d788509d0b 0x3a1e41880f1116d)) (q (w 0x33d23a2c3d70e89 0x13943924125824a 0x3ec74044e589d2 0x3a06116870e89d3) (w 0x216a744c1ad1a81 0x33d2745c8a3014a 0xe243cd4e8d8d7e 0xff23cdc67f0d06)))))) (q (q (q (q (q (w 0xe0425c42298452 0x134c58f892b13e6 0x4ee014813a87fb 0x214a747cb2310cd) (w 0xac09b4e9181f6 0x4ee178813a9d27 0x3092178c6e71c7d 0x9147174c258542)) (q (w 0x38fe119870e9c5f 0x3f635886cf01f9 0x672367c3cf1cb1 0x3a561748e5985ca) (w 0x3a5e44c85cb1135 0x3a6624f809101c5 0x3a6e119840b0c2d 0x3a7646b84d51169))) (q (q (w 0x80e1798203026d 0x30761888c1d1625 0x306a74fc98b1045 0x1b7414d4ea18c56) (w 0x3a8e26784ca8dbb 0x208a752c4070e35 0x135c4114ea782d6 0x3e41b384ba9d53)) (q (w 0x3ab60fa819c9d57 0x2352259c4b30c2d 0x3abe46488d3167e 0x21cc43b8b3f10f1) (w 0x3ace0b788089d63 0x3ad64058485113d 0xf5c3fe84850fd1 0x3ad629d853d1d6a)))) (q (q (q (w 0x3ade40d848511c5 0x14fc29d84d51bd1 0x3ad426a8eb69d73 0x206c23b88ae9d6f) (w 0x3ade75b8eb89d77 0x200e0b881791005 0x200c3f6816f0fd1 0x3ae623b88129007)) (q (w 0x1a1275ece971141 0x1eda74bc8a11d2e 0xf5449644338866 0x22ec57f8e769d7f) (w 0x2bfe75a8eb71d0a 0x39de43d80fb1175 0x236275ac30d0955 0x24fa46cc8dd159e))) (q (q (w 0x3ade1958c7717f2 0x119a46cc8d911b5 0x24845174ec18656 0x11a41a384aa945f) (w 0x16245174ec388c6 0xf6c1ef84329d8b 0x24b456889230f7a 0x2b2a219c5891242)) (q (w 0x1cc0714acb815a 0x368a763c0b511be 0x2bac4144ec98b96 0x172c3ef482995e6) (w 0x37a427587ea9d97 0x205c23b88aa8fd7 0x37a653088b69157 0x209a40ac8151151))))) (q (q (q (q (w 0x21e2400c80108ee 0x43c5b14e099c12 0x1a41a880149d9b 0xe446ef401580c6) (w 0xd4605e878a80c7 0x39f23c5c2e51c55 0x941604ddf84d6 0xb0e01282c28583)) (q (w 0xafa162c0250589 0x9418042bf804a 0x1f2601287c88603 0x348a294c5291a95) (w 0x146c21a4d238a4a 0x149e2938eaa886b 0x30ba5a8c23916a1 0x147c58b4c2f85fe))) (q (q (w 0x352e28d8e42962f 0x2b82551c25f1545 0x14ac4db4ae18a56 0x26de0128b1a8a57) (w 0x5a290c5211329 0x943e8401782d6 0x1d2628d87488fa3 0x3802306c0250c19)) (q (w 0x14b438649958a4a 0x147628e8c6a8a5b 0x1872386c0251361 0xbfc70849b18abe) (w 0x31ae0128dfa9637 0x2d72367c51f0d9d 0x14946d44b5d85fe 0xbee29182fa8a4b)))) (q (q (q (w 0xdb228dc51b17dd 0xf5c1d7436d8a3e 0x148e1eb85288a3f 0x22fa5f7c3e10fed) (w 0x28f42d64da98b96 0x37dc42345ad93e6 0x28bc56786e09bef 0x231c31287ce8dc3)) (q (w 0x36aa6fdc8c51186 0xc644594e018806 0x14a2708c45718fe 0x8146134e2b87b2) (w 0x53e078814e9c87 0x21c24ecc1a913b1 0x1bea436c86d08ea 0x1b8446640018002))) (q (q (w 0x13ac41946e1945e 0x236237dc6850d02 0x3462946e18dc2 0x9141a848338ade) (w 0x23661f08e84919b 0x314e2e282090781 0x107454384911671 0xb7c07782c09cfb)) (q (w 0x14b607d852c9d57 0x2e925efcbdf061d 0x138457a4ba588d6 0x53e0a78d7e95eb) (w 0x282a436c86d10f1 0x2cf2767c311033e 0x5c428a4ed1848a 0x29ce53987089da7)))))))))) (q (q (q (q (q (w 0x312a76ac3111689 0x92459e4ed780ee 0x3b6e05d89d69db3 0x20f276ec3d50a51) (w 0x5e43f94edf9d66 0x3b7c0868b629dc3 0x2d446f04ee382ca 0x3b960be8b6296a3)) (q (w 0x2862773c62b0a35 0x5944e94ee98192 0x2c1e01f8b069dd7 0x2f8626a8be11ce1) (w 0x1aa2776c0810515 0x10c3f94eef8a5e 0x7142a682151de3 0x21f40d48285051a))) (q (q (w 0x21fc16b85511ace 0x1e405d80771bfe 0xf0c43e4285812a 0xc441e383d5041a) (w 0xac449789110f0a 0xa1c0cf81a9051a 0x16241428245183e 0x1d22142cee31012)) (q (w 0x10c43e455189ae 0x244410a87f307aa 0xa0c14681c50a9a 0x37fc6b3454d8352) (w 0x3304411491185ae 0x3ac08981071102 0xa144424ef39222 0x21fc0d48ef2850b)))) (q (q (q (w 0x2b41228ed10506 0xbb47174ef38192 0x3bce77982849c5f 0x3bd62428ee91011) (w 0x5ae775816b1079 0x208c77a82851de6 0x64a142c88b1c5e 0x1a2c6a14eeb807e)) (q (w 0x191c70e4ef39dae 0x153448882b100fe 0x22144048ef312b2 0x3244b5454d848e) (w 0x237a2a6c2470a9a 0x121443f88090192 0x5ac771495988ea 0x38bc14288230a9a))) (q (q (w 0x222401288691dde 0x100c2678b4882d7 0x4ea142c4cd0992 0x3b84404454d9762) (w 0x202405a89d692d7 0x11ac23a848510fe 0x2140c380de9693 0x4e4177819c9dc3)) (q (w 0x3c0088bb10276 0x21fa771c0850277 0x11ac23a8ef788c6 0x3a9e753883c9df3) (w 0x308623a8c2110fd 0x21f43f980431cfd 0x6a46108ebf0a2a 0x24843b282451222))))) (q (q (q (q (w 0x34451c819c9843 0xf0c1888a0b033e 0x21f43f980431cfe 0x3afc28a828d078e) (w 0x24843b28ec5125a 0x3bb277dc7e10f02 0x2ec77c84671d9e 0x3bec235847510fe)) (q (w 0x3b3e44287e10f02 0x30860b58eef1842 0x220277dc1e31c91 0x3bf65688ea99d52) (w 0x273400186cb0151 0x21041fe8cf5170e 0x246435f88a3104e 0x121423f848308c6))) (q (q (w 0x9ac77e846b08ea 0x3ac0898107021a 0x30840b5807f00ee 0x131a054c16b1d9e) (w 0x15340ce46cb8a06 0x15cc18884670932 0x35440b2819f0352 0x3b7c05a8ea70a5e)) (q (w 0x209e1768a288a9b 0x3b14146813b1dc1 0x4ee042887f08ea 0x2b4565854d0511) (w 0x21060b28b631dbe 0x3b142a68eed1df1 0x4ec420828d053a 0x35442c487e10f02)))) (w 0x3b7c0568ea70a5e 0x3bbc442816516c6 0x54c0a902d6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2140065535520910950406),(4,1324114368224616471),(5,6937391252185562137352696987500616),(10,53198934889711963091353740),(11,4612122900030191558685),(18,516155),(19,129207784546474),(22,15772123323),(32,932332544577454225),(49,128657693171867),(51,7674777876552794341512),(68,7859258829188887683222),(84,5030631862444458077463895792689246),(96,9150666051479267508390),(100,12416393279),(104,102266192576654),(109,264948488215860274008162443278),(118,1841989291971141638),(126,2139957435934103912454),(127,282277532887434866873424109578),(145,309514329630138465305336471574),(146,2170445636063934506370168323809294),(167,164715775148945458607670569150975611944974),(181,614090803521051993265614340159),(186,85768416796697),(202,222104838832168),(208,13208413748962376736809),(210,88860217178770492046499846),(257,5111711970866114490478215791067284),(263,96768432914471),(269,129204428841126),(276,72845455256526777952116878),(283,4206118886174890213382),(298,1819518574713471015),(302,9298276039463033012434),(311,1378133375638200343),(318,127005874790471),(322,4442347877522810263375779480207382),(331,299606879753503323454850826265),(332,2103172047373022330904),(342,136351858475160),(343,120410080493651),(349,2454451367623817491130021256298518),(351,1414163272303001642),(352,1414163272303001626),(353,1414163272302936090),(354,1414162721943142426),(376,117581244339748101895807014),(378,138551150198940),(379,34760565381074805980643366),(381,34760233285634986286137366),(382,10551947470165694996494),(384,213859239903262),(387,220457719136328),(401,136903627759817),(420,127008761258150),(424,968374537145278527),(426,119308287082633),(438,67797402372312750923445173886997069834),(453,27716730939),(479,936862535235256395),(494,1040455773099507878),(497,29017319088589939268976656),(504,1135037413930393772),(508,132505379938449),(510,29319919523410516331724826),(536,7707625170669437038695704552898632),(537,20605488388512722794067303033911885856),(538,12765583798204147130397),(539,977399330801049742),(557,1044962121573064870),(580,36271058496239748084465688),(584,123709622509772),(587,10551929453568162258958),(595,1008925627905581208),(596,102816552321087),(601,111829881506892948152139803),(608,95),(626,1837521980522823709),(628,1967626492090249233019706968113183),(632,37480131907821365445066780),(634,129207717552333),(637,139103053766856),(639,1058466323049865375),(649,1135030266232520860),(650,106389641527148872540094481),(652,9298167940976341516444),(653,4612208489316584243260),(654,7140032177226189398194071995605024),(655,100948885029553636389298190),(656,240188175866973202366140203030),(657,100949106403997718168084494),(658,12765628834750780792858),(659,12765628834200420605963),(660,12322888959833724805134),(661,26599578080272879938953242),(662,27505977261052074471448593),(672,299616551934913576221182001177),(676,123709286916303),(680,284755528844466903997535723542),(704,1139539913509134509),(709,104576031423285595711594522),(712,117655865139289),(713,37783396483989687744757812),(715,36271648864101102147436584),(716,891425031574052344718489616454),(726,8458074324795659913752771180585042),(727,63145347823023719496319548222385512474),(737,1058470171139219629),(748,14020088496555383291949),(750,37480722275689318188646449),(751,1139543212648317098),(755,139103993348269),(756,1058458625931321514),(769,1135036313881682090),(774,7708172398800109287982643586490397),(780,9335146991469098057834),(781,136355885244595),(785,15503655095),(786,1135030266030686301),(796,36272091640008665385730100),(797,931043344219167655751412547668),(798,921139219441970303187357958226),(802,1139544311555875029),(807,986391685037965471),(823,136904835915959),(835,9150688574425945243852),(841,1103503417425625244),(844,240187873930720264126225162266),(845,28991799358),(853,26105430022),(854,13651153631026661179442),(855,26373865478),(856,26642300934),(857,213308745809960),(858,27179171846),(859,27447607302),(860,224853617901608),(861,37783396492987540009615416),(862,3481969),(863,3514655),(864,3547451),(865,309517654286876930768894509116),(867,3514641),(868,3547409),(869,1139531116342124698),(870,3547417),(871,12987052816778924777545),(872,3288653839),(873,72543814313632103021019278),(874,3383583),(878,4427475311459307946008),(879,3547423),(880,41875712504042078660083253263066447928),(881,218256548134952),(882,129206173704365),(883,3187043),(884,12617998506),(885,3186983),(887,3350823),(888,3186987),(889,261232970529062918),(890,3350827),(891,234214121611264016),(893,7707939644313202626611048220467260),(895,168780672630856),(896,3088695),(897,3449143),(898,10588710351726105116694),(899,3547447),(900,101167351988383),(902,777500098112323837167787278395),(903,423371354281492506),(905,1711498158918041660),(906,3187015),(907,8892366589103936454815),(908,3252579),(909,378344154972897286),(910,1085496717980950733),(911,3285347),(912,4206317070399367184467),(913,222656742391880),(914,224306009833544),(915,10551929453568162258970),(917,3763487111394866839558),(918,32039633624114613744893962),(920,12765561280205473407007),(923,3481935),(924,3514703),(926,27506272503542194532073478),(927,3187027),(928,27808651491856696322809878),(930,309514329630133963354976542737),(932,284755528881373903497283764246),(934,3514711),(936,13651108587333000773682),(937,13356005721448725102666),(938,2842911),(940,102815948292238),(941,3514715),(943,6775141880085588885621298107613254),(945,396364600662482975),(949,120408805466254),(950,896342341883292443312474710090),(951,111225787617547597250273360),(953,1824024375511933004),(954,225331384312137681361747558431),(955,116011094728882),(958,10603716663),(959,102816753819807),(960,3449191),(961,3481959),(962,102816753819818),(964,297137346941367964621597106216),(965,12550840477),(966,3383659),(967,3416427),(969,3481963),(973,7707625169460437423097580949741640),(974,100949254004974105169363023),(976,12215107647),(977,120410080772283),(978,12684992654),(979,3383667),(980,35063091988392191936053318),(981,3449203),(987,7626493056676983223126425174900808),(989,2842959),(991,1080977169931051089),(992,113812742193233),(993,1040449725315334286),(996,11585118278274758623261),(997,63145794036037720617211347521329856569),(999,37783396492988639789695036),(1000,423371354281426970),(1001,102816753819802),(1003,1589839395187032124),(1005,4169401060405654708286),(1006,299616552193190518950048956448),(1007,4612208495364099768382),(1008,28186492990),(1009,28454928446),(1010,34760417753075723381891134),(1011,36573880323514957748928556),(1013,76169927396920719559073873),(1018,1121523314097201318),(1024,7895909108658951888924),(1025,711652313672720417),(1026,963870386016215063),(1030,126034464712438064106168349),(1034,8634085150470546735193),(1036,1117015867252736089),(1043,1139513522344140954),(1044,708167594684214036332414230550),(1049,59485062437019035034756677438475403335),(1051,9298140851200600817696),(1068,1008885483583037465),(1078,9150593984536695742522),(1109,8855401009271242760281),(1110,9298212923638247186507),(1126,968376736504078399),(1132,76170370064718250629636177),(1135,968375087236792473),(1138,8966104026902922125513),(1139,12322934001327489499206),(1140,14832836817),(1141,113813011112078),(1142,1135026963334570077),(1143,871575682010008341325995057232),(1144,120960977617055),(1145,3383655),(1146,118761685926041),(1147,9150621011627119288416),(1148,9150621011629736509529),(1149,986402131606118542),(1150,113813212446865),(1151,63145347976549743944811082590192361554),(1152,3449209),(1153,1013431426757615773),(1154,8264979067335235330075),(1155,1094503917638443206),(1156,133605092802710),(1157,299607786669183913019509448718),(1158,119311441690777),(1159,299616551934922590019721297952),(1160,1139513522008686746),(1161,299616551934922587820161171488),(1162,13872496542763753201752),(1163,2892063),(1164,28723363902),(1165,23287545918),(1166,29319919523412165397839901),(1167,3468267126628559273998),(1168,27716730942),(1169,36574286196931022201487422),(1170,1058466873409683663),(1171,37783101309054662612598832),(1172,3468402267056396288026),(1173,3579091739247529934880),(1174,3579091737048506679328),(1175,36573843430029008950460454),(1176,36574286196931022469922886),(1177,3099395317540793450536),(1178,4464634535077439062072),(1179,34760011924705551143452694),(1180,129204697260200),(1181,12618090910408166268998),(1182,100617260548153),(1183,9150666051479267770566),(1184,133605831139506),(1185,76171182131347188388020378),(1186,977397681265098894),(1187,3023183),(1188,37783101309060161110409278),(1189,116562259992721),(1190,133603012305049),(1191,8523418188582915293334),(1192,8966158066798841749654),(1193,309521584070549424160954171448),(1194,1035945575932575886),(1195,129205166981262),(1196,6752310038238331609151),(1197,1040440377856114857),(1198,1094478076094898346),(1199,10738720910),(1200,842274847224807566),(1201,133603280773279),(1202,932355637073027214),(1203,126456052400270),(1204,1035941725963894943),(1205,83572548182049),(1206,108205613165563492789141574),(1207,1013397337601654926),(1208,13355924648408021327914),(1209,1013423728900579470),(1210,123705729663121),(1211,309521584070549423607439925273),(1212,109411771653769707727052827),(1213,1135043461982617785),(1214,14020088512500382261301),(1215,1135043461982617789),(1216,10551974489564368805902),(1217,88521223381088),(1218,121504357154906),(1219,123709622419609),(1220,127558852821175),(1221,103914385932346),(1222,114910240571529),(1223,1139513522008596634),(1224,113810192195738),(1225,3514721),(1226,3357663246472329019406),(1227,3383643),(1228,240188780772735502628699062304),(1229,2842939),(1230,3416379),(1231,2580767),(1232,37783211930970660580843549),(1233,1013431426891784399),(1234,1040449725382910154),(1235,1139531116141191322),(1236,136355885326525),(1237,1094477526070509718),(1238,123709286916174),(1239,1094477526070542490),(1240,1099011915513651410),(1241,3449175),(1242,2810143),(1243,423370803921633306),(1244,3383639),(1245,3088727),(1246,2547999),(1247,842273747646120104),(1248,8265069165717538734161),(1249,127005875388566),(1250,9150593984536427307062),(1251,2892119),(1252,3416445),(1253,113811266027679),(1254,213310893555784),(1255,12617998509),(1256,120407261962393),(1257,102815075917977),(1258,64987511270063823201181838),(1259,120411020517526),(1260,1058448729051627689),(1261,100065155334207),(1262,129758144315579),(1263,113810125045910),(1264,1139547611231699122),(1265,118210050654367),(1266,1094504467595583658),(1267,120410952958111),(1268,1139534415481421978),(1269,12986944727638753280032),(1270,3383631),(1271,2892111),(1272,240186966904296145429062623246),(1273,3416411),(1274,27506309415048039130251290),(1275,9150404784419448447030),(1276,1094503917571162290),(1277,108203104070562660382826534),(1278,132506654916777),(1279,217903743633626957657296543758),(1280,100616052662414),(1281,127558852591799),(1282,127005875323022),(1283,15100354663),(1284,133055537406035),(1285,13208413754460270542886),(1286,8633787858466026315806),(1287,8634085096041432768608),(1288,8265123215508995563547),(1289,118761685950614),(1290,14430150809),(1291,102816686727318),(1292,102816686727321),(1293,129206173802669),(1294,8634058125027915120782),(1295,716158662750707862),(1296,9150548930945954291766),(1297,264948488215860274008162517009),(1298,1053962723422486682),(1299,986406528444883103),(1300,103366643867802),(1301,3121515),(1302,1035927981665894568),(1303,4464580491881910616120),(1304,119311374598343),(1305,234211372563513350),(1306,1896143544348737592),(1307,13872496542212319518776),(1308,101167352160422),(1309,9298275992726473170974),(1310,3416435),(1311,128655344058510),(1312,990912328639144095),(1313,132505379938511),(1314,1053962723153674399),(1315,3121467),(1316,1058466322848465038),(1317,931000429492393648415188647990),(1318,129205167063182),(1319,120410953302203),(1320,120960977617083),(1321,11409891470),(1322,1094495670428672202),(1323,92919873806478),(1324,13355960682153647882282),(1325,186372858675272),(1326,7416487435123968778406),(1327,128658296430691),(1328,14020088508102268911676),(1329,129207382008015),(1330,14765744330),(1331,1094495120471548054),(1332,136349642858551),(1333,113811803005087),(1334,8302003222551797006486),(1335,12416532649),(1336,1035946125889749142),(1337,968374535937318975),(1338,972895730905194646),(1339,1013428127551529110),(1340,118210788810902),(1341,1013429223841546390),(1342,1117027410178801816),(1343,1094495120404332698),(1344,13577366650333239574576),(1345,68010157995616555272192150),(1346,123709890977992),(1347,1058469622188753101),(1348,101716973535290),(1349,85770296074299),(1350,995413729243398294),(1351,114363102478495),(1352,12483739711),(1353,1013431422864801934),(1354,2039904),(1355,1843324),(1356,139100771688618),(1357,1914089222441615402),(1358,136351858401432),(1359,118761685926043),(1360,1094495670428696791),(1361,103916131229846),(1362,120410952949902),(1363,118211594494102),(1364,120410617782426),(1365,13892706334),(1366,133605831188693),(1367,1080963428250878096),(1368,9298276039463032791218),(1369,118761685475478),(1370,8302003222548575371414),(1371,123703447691379),(1372,13872496542762007986201),(1373,113813011087519),(1374,121510196502728),(1375,1094498968963555482),(1376,123707608785049),(1377,1058466322915647686),(1378,86441406115155582617075737),(1379,1094498968359362743),(1380,133056142303399),(1381,101167352160409),(1382,9298276025712023183453),(1383,37783396492988639521259576),(1384,3579091739248066805792),(1385,309520072249178594676352221213),(1386,3948017612972844769342),(1387,4612122917624525439038),(1388,3357685767219580567558),(1389,127007620407462),(1390,1121520016703504534),(1391,8634067138824709456076),(1392,26296202859679909463449614),(1393,7505387856700126030729720984199195),(1394,109412682498185),(1395,123701299994653),(1396,120406858768467),(1397,10551947470165694996502),(1398,104576031414278396255133725),(1399,134702725243050),(1400,240186966941153587736965496854),(1401,86441664356061815668711446),(1402,114852565094406981922807837),(1403,1040449725517127830),(1404,12765709902292852490266),(1405,1013413832088191132),(1406,29319845736440270149648410),(1407,58491143595840572172175143682689450016),(1408,65289373677479522341126288),(1409,3911061066183834943494),(1410,1139539913509396685),(1411,87421443293329),(1412,1099011914909311159),(1413,1974396),(1414,118211661627592),(1415,13577312604388663763017),(1416,986376289995956366),(1417,13577312604388730871887),(1418,1085494518957400233),(1419,12987052816778052313120),(1420,9298276030114432434290),(1421,11437373169657520111647),(1422,28413114347620815381717014),(1423,27918057534),(1424,37782510954694209008042013),(1425,4612122917624927993888),(1426,1855551773738893372),(1427,133605160050871),(1428,14497276083),(1429,1589839395724034140),(1430,3468267139824309649430),(1431,36573474423075646063656985),(1432,113813010128967),(1433,11811479567),(1434,86441553801710807428620317),(1435,1094498968695120082),(1436,8486475169637500305608),(1437,8486466158589753508040),(1438,118209849516210),(1439,13872496542763753201720),(1440,116010826260658),(1441,133605831123122),(1442,13208413754460270772294),(1443,824256049930616982),(1444,986388931829047385),(1445,1040455771153162409),(1446,16376553698),(1447,8560329705974532849870),(1448,623996742166783301713237786778),(1449,1121496923670519958),(1450,71032878418060948539039944),(1451,102815075917974),(1452,2170458015767001613512579800506382),(1453,1967626492089843368627883596832785),(1454,11437373169657520209951),(1455,73752592536779443454320793),(1456,69521536631065378811396296),(1457,100616052662426),(1458,98417029406874),(1459,8707921672962785788108),(1460,100949475365906288218857546),(1461,86441110967250403264249873),(1462,6774859662702258768415708425093199),(1463,109962371203209),(1464,1842020078430904330),(1465,1012721393541556220450100592650),(1466,134156727582907),(1467,309517654766501283884396142621),(1468,3210111814629971255306),(1469,133604757094499),(1470,477437642238148614),(1471,134156727763131),(1472,22749986822),(1473,8458366497383650343857979038072858),(1474,133603012305055),(1475,3468267126628559306774),(1476,227808473316528056540720521230),(1477,2072688),(1478,227808473537925018619830550550),(1479,299616249518986732073845473305),(1480,9298240006267967611082),(1481,76171292834334579537576138),(1482,76171182131347190535807180),(1483,12618009843415447429145),(1484,1657454962584387664),(1485,3357699280767510208583),(1486,120960977641626),(1487,118761685926047),(1488,37783101318056363772248104),(1489,13577366650333239771216),(1490,118207567044691),(1491,12765709898993713274909),(1492,3039579),(1493,118211594076231),(1494,4206245004558790656072),(1495,972895731106177177),(1496,139103053611165),(1497,12766097270135124099163),(1498,113652604392412726822567977),(1499,114852565094406983399596124),(1500,68625776815219043325679982822327705674),(1501,118761685827735),(1502,14497276102),(1503,8966203116541158547657),(1504,1121523315976626377),(1505,9150666051479267491982),(1506,76171477315286115515269330),(1507,1094504467595583690),(1508,1040450275608436886),(1509,972895730301067417),(1510,1139544311555596466),(1511,12322848430735546228806),(1512,123624987904019421834297367),(1513,6937420966373282454330931436748870),(1514,130305953980587),(1515,120960977617053),(1516,61147003124512628533347499552801423432),(1517,118207567044679),(1518,1630361895557636173),(1519,8523368657785053659340),(1520,309520072249205631669158510624),(1521,309520072249205632218914324512),(1522,986391685037965469),(1523,73450951463264434129682638),(1524,133603213525146),(1525,1139544311555645621),(1526,1099011914909573335),(1527,8043428996612623122513),(1528,225331384385924658206475542551),(1529,224308023345251),(1530,13577366650333038387277),(1531,13577366650333038239821),(1532,127008090284233),(1533,133605160050838),(1534,118761684885527),(1535,120960977158219),(1536,1094477526137757862),(1537,121510733349021),(1538,34155733495852521648275488),(1539,55497418992198156086805039802011418694),(1540,120960977158295),(1541,120960977551443),(1542,1085496717980852429),(1543,136903762043084),(1544,1121523315976511686),(1545,12987070831177098764368),(1546,136903761952921),(1547,6774587282041147083083782860406815),(1548,2140056523923073073162),(1549,4280162592940142247998),(1550,911193692718559914615343013959),(1551,102816619479190),(1553,1135041812513849533),(1554,65288746528717261354746001),(1555,9298240006267967209642),(1556,8670987648019868508330),(1557,28110882955774699495309318),(1558,133605831172279),(1559,86441664356074460052430873),(1560,986403230916870298),(1561,1094478076094898330),(1562,111225787599529900205940815),(1563,1121529911972421813),(1564,9187573052624927908041),(1565,9298240006267967594698),(1566,1044962122311327951),(1567,1058466323519676623),(1568,120960977592525),(1569,118211191832729),(1570,56825896815999337094086801),(1571,1103511116020621519),(1572,127008090284239),(1573,103366643630231),(1574,9298240006267967594703),(1575,76473708738656327737770163),(1576,14020088512500852293692),(1577,8707921663066442907825),(1578,118761685459027),(1579,8265136760399987286172),(1580,12322934001327489499150),(1581,114363101986891),(1582,121510599155912),(1583,127006881923177),(1584,1121529913046376658),(1585,133605361270971),(1586,70730683825120790760251596),(1587,86441553801713007995387935),(1588,1630427871154364490),(1589,11437499272096421175318),(1590,544759813907237043329574289551),(1591,13355924648406880313355),(1592,133605428519069),(1593,127008023109787),(1594,127008023109721),(1595,9150666051479267909830),(1596,1544798451580682290),(1597,1121523315976560841),(1598,130306356682952),(1599,12618090910408166268950),(1600,12987016787981905813536),(1601,13577348635934461657136),(1602,133603280773274),(1603,133603280773277),(1604,27808651550416138681237526),(1605,25390246441297479152861235),(1606,264950301641537240492568870991),(1607,2974031),(1608,100616052662429),(1609,102816753746090),(1610,37783396502006285545832488),(1611,1841989291702673418),(1612,104575551798932480008347677),(1613,74962367014719950362837190),(1614,61057653792546199937327158),(1615,87971601817753),(1616,10671595673),(1617,1013428126947156118),(1618,133605361270938),(1619,1139528365683449910),(1620,1842004685268148230),(1621,8080642292014457733263),(1622,532377691032703401500782886926),(1623,129205167079578),(1624,1094503917571096746),(1625,14020088505352482938909),(1626,14020088496554242416693),(1627,123709890822301),(1628,129206509478033),(1629,986403780672577695),(1630,102816485294234),(1631,1139531114798727325),(1632,284755528844466903997535723546),(1633,127006881423459),(1634,133605831155925),(1635,132502560841870),(1636,129205234262170),(1637,1094503917571219669),(1638,132506923147406),(1639,120407194804366),(1640,124807925784691),(1641,132502292406414),(1642,127558852821161),(1643,1013412731167154318),(1644,114363102445727),(1645,990912328102273181),(1646,240188780735828500383325749277),(1647,1058470171877425339),(1648,7600878270131204579382),(1649,62871485144761566481203340),(1650,6899906535768945041562),(1651,990895282853224588),(1652,128108541165735),(1653,73450914551754191149842636),(1654,133605831172283),(1655,1121529913046163637),(1656,127005405561001),(1657,66498447071048940483936400),(1658,86441553689108172293513230),(1659,1040448076048335047),(1660,128655343861799),(1661,127008761233447),(1662,1896072624640639014),(1663,127008760971335),(1664,1121523865061097589),(1665,1094495120403980442),(1666,986407629500252314),(1667,1094495120403939478),(1668,1135011021960085660),(1669,1135011021960126620),(1670,846779544954421390),(1671,986402131404865678),(1672,1121496924475826326),(1673,1053962173465280671),(1674,846779546229620893),(1675,4543774787472993510439074770550920),(1676,14020088509751536091181),(1677,1035948325248549014),(1678,1094498968963571890),(1679,127005942538390),(1680,113811735699610),(1681,12322906976431257542726),(1682,1040455773166624934),(1683,65289410746611903719719060),(1684,1914088672081821738),(1685,111829918476942290041921591),(1686,129204025663563),(1687,1058460275534569614),(1688,1878064824006098994),(1689,11437499272096421175334),(1690,13651396827605965365330),(1691,8523382168583801094294),(1692,614085967264501865862002835606),(1693,120410684514446),(1694,113808983597131),(1695,101167352037527),(1696,12349530278),(1697,16376553623),(1698,133602945056927),(1699,14020088509751939129404),(1700,102815008735374),(1701,106390084321065885076029457),(1702,13577312602188029493265),(1703,12617969311018801094687),(1704,123155906691105),(1705,842261101920100502),(1706,106390084249006641569333277),(1707,132506923581613),(1708,1080994218401956011),(1709,986391134678106271),(1710,12802463769505168965646),(1711,8486321992267675230262),(1712,118208238706845),(1713,102816753819799),(1714,1974368),(1715,102816418193576),(1716,102815008759950),(1717,119853948723275),(1718,100616455323807),(1719,1094501167718318230),(1720,8633787863964255625246),(1721,102815075917966),(1722,116009215451286),(1723,1135028616763613340),(1724,240188176162233725026115518486),(1725,127005875388571),(1726,10671579194),(1727,103367622207080622914215958),(1728,87971601784974),(1729,123709756268697),(1730,13356577678601401155626),(1731,37782510941183411468107802),(1732,126458199138375),(1733,1094503917571063974),(1734,1094503917638443174),(1735,27506272503543844001349638),(1736,123709286916241),(1737,1843312),(1738,129207784521915),(1739,132503232192680),(1740,134154512908402),(1741,16174710961),(1742,1139514622124392616),(1743,351289568034635782),(1744,128655344214185),(1745,13577348635934797389872),(1746,65289410570967669760229521),(1747,26599578134329822517215302),(1748,8634085101539662078048),(1749,990912328639144093),(1750,1035946675981107400),(1751,9298140884736309698590),(1752,1094503917571219657),(1753,127005674012839),(1754,136904701657257),(1755,1121523315976339628),(1756,132506655146153),(1757,1085494518957375660),(1758,127008760995982),(1759,8671010170414306779278),(1760,70730646931632093518160014),(1761,1058466322915647630),(1762,114363102478481),(1763,123708951314577),(1764,70730646931632093517832334),(1765,102816283967639),(1766,1117024664621293736),(1767,1008889887535603799),(1768,7896134288640320413774),(1769,132501755133982),(1770,1094503367748239538),(1771,9298167934925336166493),(1772,2711851),(1773,8855364996965891448886),(1774,65288783476248604570755208),(1775,711652309847171095),(1776,9298276039463032750258),(1777,13208386729564038815782),(1778,1058466322848104590),(1779,128106460790951),(1780,940906973449409311594649436220),(1781,9298240006267967250602),(1782,120410617364555),(1783,127005942538418),(1784,8523238036351483216022),(1785,4929066278123741773621262914387994),(1786,13208413754460270772262),(1787,8486430102296889712670),(1788,62476251402708055010567876863376916520),(1789,41875712504037242514240564064210632764),(1790,136901614297260),(1791,1139513522210095258),(1792,990912327095394387),(1793,101167352062102),(1794,981870484633411611),(1795,118761685925911),(1796,614085966194320428728758779936),(1797,711654509138894875),(1798,106389936675054052161749017),(1799,28454928443),(1800,6937153602757642903437406078885910),(1801,1121529911972405426),(1802,1135043461982658745),(1803,134156727550135),(1804,41875225666782005104206695762565955729),(1805,114910240563337),(1806,1099011913835569335),(1807,1824026575072108616),(1808,10738720913),(1809,1139539913039372445),(1810,1135039063265132731),(1811,1837537373954220104),(1812,1117024664487215287),(1813,100949475365900790123339790),(1814,1842038771873669164),(1815,139100771770525),(1816,129208119943351),(1817,127005942538391),(1818,114363102445583),(1819,133605428519099),(1820,8634116671821929963665),(1821,87971601793169),(1822,13577312604388730839117),(1823,4243174508307478405146),(1824,1914089222441812010),(1825,76171182140359338062487722),(1826,299610809242095478857383075846),(1827,9150427335406491336856),(1828,102816619511962),(1829,8670992152169519866010),(1830,134156727836850),(1831,1751932692720738310),(1832,1121529913650503849),(1833,37783101309056862575353898),(1834,29319919527915215470723089),(1835,1751930493697449994),(1836,851283145454321821),(1837,7896026205551489368087),(1838,76171477315281164491440278),(1839,104576031414278396255363103),(1840,65289410679054060817121425),(1841,34760565381074806249078826),(1842,103916131229862),(1843,12349530281),(1844,65289705903524282327285908),(1845,83569393999959),(1846,9298001285247925452954),(1847,3320675157441081589766),(1848,14020088509750865256508),(1849,129205166784551),(1850,1058458625931436205),(1851,9298140900131283918875),(1852,95119165497486),(1853,102815948218510),(1854,601709891971112877298493800648),(1855,100616656527502),(1856,806196014372839450),(1857,139100906021032),(1858,9298140877039728304144),(1859,8855419025868774957083),(1860,127005942538409),(1861,8043744286519219970071),(1862,129660651740331165289259022),(1863,623976789503702350425024282656),(1864,6863008500583537827867),(1865,66498483964537087903039633),(1866,103916399558813),(1867,940910601039015841510602686524),(1868,75263491412736369298186390),(1869,111829881506892948957519927),(1870,9298212975316300472413),(1871,103912170799132),(1872,37783396492990838947332158),(1873,986403780672307293),(1874,34759827421229969580310534),(1875,86871888371745),(1876,119857237205085),(1877,11585118260681968443421),(1878,98967926169768),(1879,931005871798913197877985361976),(1880,931005871798895159290219675704),(1881,83569393541151),(1882,9150593986187239162008),(1883,9150666051479267893455),(1884,8486186877131357364311),(1885,9298122867041077305433),(1886,9298240005716868702286),(1887,34155733495850322625019936),(1888,1040450275608486038),(1889,74961665925842512922214550),(1890,36574175471425635465281592),(1891,7969961814929762943129),(1892,111225787635561995961163824),(1893,37783212016547850399481918),(1894,120408805474463),(1896,118210050850999),(1897,106389641527148872540086289),(1898,13208765039629923311714),(1899,12617998487),(1900,133605092688055),(1901,120411020517559),(1902,100949475365906288218857486),(1903,86871619936289),(1904,6789108968389319205000),(1905,76470461755878696518033545),(1906,824246153520562321),(1907,37783396492990288990027836),(1908,102816619372607),(1909,8264866511983530410127),(1910,116010759012502),(1912,13892706320),(1913,139104529899671),(1914,6899906508826144874559),(1915,118761349890134),(1916,945838393240854617),(1917,129205167120538)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221c440858b10f9 0x38c1aa80de8277 0x15360838ea686ab 0x3be4442893d1d89) (w 0x2a403e807700fe 0x4403240a982d6 0x162e00e872c82d7 0x12da054c0a91111)) (q (w 0x24643ad8ad1174a 0x98406c82b08e5b 0x2c9c14580830352 0x2ec12484211db2) (w 0x9861ba895481b3 0x1cb65c380950e59 0x3302054c0a91119 0x21fc411847501e2))) (q (q (w 0x16b43b348419116 0x2564205862b0a76 0x222c43f8887111e 0x208c2058cdc8b5b) (w 0x322a451c88b10fe 0x306c30b83370c5e 0x23442ab840b08a6 0x134c74e88af11c2)) (q (w 0x2b444968b2309a2 0x1f843d589190e9a 0x1d462058750915f 0x238626a879b1255) (w 0x223c12284d50b59 0x20f438b887c8b5b 0x228c420835b06c2 0x2a42d688871c5e)))) (q (q (q (w 0x1f4c0ce45ad9dea 0x324451ca9d0e2f 0x2ec60f8ed10352 0x164445745ad8b5a) (w 0x16b413582b30d3e 0x223a457c0a91df6 0x221a49ec88b159e 0x2566442888b05ee)) (q (w 0x24f423584670622 0xa3405d8c1f033e 0x16b4457869f1da2 0x2d422d6c0a91df6) (w 0xb5c0f185610d3e 0x2a42d688af848e 0x2c8c44745ad9102 0x2d460128868927b))) (q (q (w 0x21fc23a893d927a 0x30862d680a90d3e 0x24f4645c69f0151 0x944ac4cc18b5a) (w 0x24843e688e099bb 0x11fc2b98657111e 0x943f087810906 0x17d466e85ab110a)) (q (w 0x2ec23584670622 0x67c434869f0152 0x2ec6608ef91dda 0x16b605485ad1842) (w 0x3662d680d91841 0x16b611281a90421 0x34a206cc0d91101 0x18442d687ad03a6))))) (q (q (q (q (w 0x1324201819d06b6 0x133c6d582e905ca 0xb645698be31046 0x222c44385571452) (w 0x208c2678e008caf 0x195c5908ad11836 0x221405488870aae 0x18ac06c8efb1116)) (q (w 0x3644478b491116 0x3240df82b08caf 0x18ac5f147ad8fa6 0x195e645865691c3) (w 0x15a4229841f10fd 0x133c26384031836 0x1ef43158ad10cbe 0x24643a688690716))) (q (q (w 0x2b4e76d887e8ad3 0x21a401285691109 0x15a64458b49111e 0x15a2590c0811681) (w 0x3922b4c0d90cae 0x15a232bc3470696 0x21f22b4c0a90d3e 0x108c2634b419b12)) (q (w 0x322e06c85691843 0xb4c21189a91c39 0x2d245684cc1848e 0x337664584cf01b2) (w 0x2e14310844312f5 0x33045a84d298492 0x15a46458cdd01b2 0x15a652183bc81b3)))) (q (q (q (w 0x210641e88411101 0xb8c204835f0fcd 0x2bf425c824d0cbe 0x674411862b18a2) (w 0x222c440888f110e 0x27243b28997110a 0x14ec3b489010ece 0x41c420440991da)) (q (w 0x2a742044841821a 0x23b40d48ad10192 0x1dc0838ed10516 0x364075884100fa) (w 0x36454f88408813 0x36403f840908d6 0x3be2204c881127a 0x1024420c07700fe))) (q (q (w 0x13ac411440981b2 0x424568893d911e 0x2d240898a9f96a2 0x84a204c0d90812) (w 0x180c2e384690776 0x78c66f807700fe 0x12e437d88ba8c07 0x1ba41ad85c905b2)) (q (w 0x27240f185c70b82 0x14ec3b28767132e 0x158c075810711da 0x158c20486030b22) (w 0x102606c811301b2 0x21042048b51106d 0x2d2454f459181b2 0x1a7c06c84090b22)))))) (q (q (q (q (q (w 0x1fc31344098152 0x102406c859180fa 0xf1c30346038ac2 0x169c11085e31226) (w 0x25ec0d4830b033a 0x3be4314828d04c6 0x1fc31082870516 0x180c34f807d00ee)) (q (w 0x36605480d90812 0x10264248525107d 0x223a301c16516c5 0xb6444588811dce) (w 0x14bc6a881651c32 0x59476646fb9d4e 0x244e365888e9083 0x21f454fc55712e1))) (q (q (w 0x2d8e556850e95fb 0x221c44785571d41 0x20c2018ee91116 0x221477d8245104e) (w 0x3a9c76f8085015a 0x3be43f3865e904f 0xb6c16e8403070a 0x1f3c57c84b70fbe)) (q (w 0x223c21384d50c56 0x21a407d888b0df6 0x24843de883d1102 0x1a7c5a88b1f13e6) (w 0x3a9c76f8085015a 0x3643018885104e 0x169c30343858152 0x4dc2878309072e)))) (q (q (q (w 0x38641798029040a 0xa1c20d81a9053a 0x22bc12480830516 0x2b404283850d3e) (w 0x3b7c6a88ea7044e 0x3640b2852f0c06 0x5dc3f942f38152 0x58401f83859046)) (q (w 0x169e0b280770202 0x14e457c83810fcd 0x1d944f986370c6a 0x248458f8935145e) (w 0x10c663460389aa 0x6740f386028c6f 0xa3414e8881111e 0x1a7c14582870352))) (q (q (w 0x1f403b807f1df2 0x3b7c442854d16a2 0x36417980eb0b4e 0x22bc41341e78152) (w 0x2a406c81e71082 0x3c6ab819c85e7 0xa342ab8ee1110e 0x8b43158acf0c26)) (q (w 0x2b4041823b1226 0xfd41e145a7810a 0xc445a086fb8086 0x100c20f887f08a6) (w 0x1f844d987ab0b4e 0x22142b18b491116 0x3b7c2978d511d4e 0x21041798b510152))))) (q (q (q (q (w 0x20a179c0d903ce 0x21417984230492 0x21047538edf015a 0x3a9c08480d903ce) (w 0x36606c81e71082 0x22320f3c46b08c5 0x30c456142f381b2 0x91c4ad45a786ea)) (q (w 0x21062a584c6904f 0xf942a4841314d9 0x244e1248940915f 0x250653b8b0d14d9) (w 0x34821c9c39314c9 0x2ec68d4a6d821e 0x1dc03e89c2961b 0x242605d89089693))) (q (q (w 0x2992618c41f14a1 0x6bc6b64c8b86e6 0x331e5a58e889983 0x124266ec4030d59) (w 0x377c72d4d1b86de 0x36ae04a8af69adb 0x15846efc42104b9 0x386659486269c03)) (q (w 0x239624888e5061d 0x377e2b08aad1bbd 0x2ce2717ca2705ad 0x35d45d74e5b8842) (w 0x105c56f4baf8166 0x2e45fd4adf861a 0x35d621188f097f7 0xba604ca931811)))) (q (q (q (w 0x7fe032806b03fe 0x117a5d7c495175d 0x2a1456f4e89868a 0x29a6534885495bf) (w 0x235c45085251175 0x3b3648d85249d43 0x2dda6f4cde91169 0x221c43e888f0b96)) (q (w 0x130444488231102 0x20fc56a884896ef 0x3ec25b4ecf9086 0x2bac3aa8ee78982) (w 0x1cb607d872c9dd3 0x200c40888591089 0x20240b3883c9007 0xae453041679046))) (q (q (w 0x1d6c3e685b50a4a 0x383c48c89210f26 0x216626085cb004a 0x397e45b8e5f1095) (w 0x265c1b089790a49 0x3a046f949798f1a 0x145a6f9c4c1004a 0x2f9c2af839d155a)) (q (w 0xc24185850e955b 0x2db405988089d03 0x1fca706c4c11c1a 0x130443e88831caa) (w 0x157c1ce8b629cab 0x3ec7664b6397ce 0x133c43e883d110e 0x3b9a766c4c1004a))))))) (q (q (q (q (q (q (w 0x2ce4201883d1236 0x942678ecd16c6 0x13043538bfb1d02 0x14944434ecd9102) (w 0x13040128b1f13e6 0x21661b088589ddf 0x21f45fd884b1092 0x21f277acecd099e)) (q (w 0x3bd407d8eef9dde 0x3bf64408ef5899e 0x3bfe16f80f51be5 0x2222767cee71d9d) (w 0x2ab472d4f019d9a 0x2e4a72dcefd1aee 0x2ece2608bc51766 0x37cc781c0fb1079))) (q (q (w 0xc442aa8b449e0b 0x2214201845f04ba 0x2fec41e8bb31dce 0x3c0472d85050a0e) (w 0x2c7c4f98efd099e 0x9476687e10f02 0x38325d9c88d0982 0x21f4441883d07aa)) (q (w 0x37cc07580fb1112 0x9448c89930e72 0x19ec5da4df38982 0x1b3c589847f1742) (w 0x220c2c483d50fb6 0xb6c43e8889110a 0x264c3cf87bd1be6 0x130401289191242)))) (q (q (q (w 0x133c5d98b63111a 0x2ece4408efd1d9a 0x30e45568cb716c5 0x1fca61ccbb31dea) (w 0x3b9c41e4df39a96 0x2fec59c84cf0806 0x2c7c4f986a51d02 0x13045d980251872)) (q (w 0x30e61a185969767 0x10a41e483cf1759 0x30d40dc8c389c1b 0x1d943cf8a810a72) (w 0x220c2e5897907aa 0xb7443e8889110e 0x330a4bcc4c105b6 0x348c2d88c350622))) (q (q (w 0x1f544f6878d0d7a 0x29842e583d50f9a 0x35c442547d586c2 0x2ece5d988809503) (w 0x223a5dcc4c11771 0x246c64c4bb39766 0x30e62a18bb29237 0x2cc0ae80eb1ddd)) (q (w 0x3c0c7774cc382f6 0x2d8c28984cf1986 0x30e4740843d0956 0x2302661c8811766) (w 0x1f544444d719b52 0x22044bc8883110e 0x330c32a86a310fa 0x30e4267856716c6))))) (q (q (q (q (w 0x10f465084aa8fab 0x2154136857492f3 0x1cc429c88df074a 0x27cc4c98781045a) (w 0x24643f089b7051a 0x221407d8603163e 0x3c1416e8883107a 0x15540e984c1004a)) (q (w 0x25e444685bf0b8a 0xe7423584cf10fa 0x220421e84ab0722 0x143c74085131c02) (w 0x1f5461c8bb3087a 0x11ac012883684db 0x38843f9450f9766 0x2024287816502f2))) (q (q (w 0x30e4136849b1106 0x3b7c56841799766 0x9b424d81791106 0x30e42358025099e) (w 0x22da0bcc4c11766 0x143e449826d87aa 0x1f6c40b816f1095 0x234a0b7c4c115a2)) (q (w 0xd843a946039cbe 0x5e60bc888e8fab 0x9456a8c99105d 0x9458f89f30982) (w 0x25441448178982 0x1494201884908c6 0x2c7c4f98e0b102e 0x130401289190d7e)))) (q (q (q (w 0x20a63508178902f 0x13045348b2d10a9 0x25e634f817891bf 0x2d8e4588c05116d) (w 0x225444984351049 0x32045dc87649767 0x20ac57688449773 0x2c7c75389f3117e)) (q (w 0x205e2608025102e 0x21f2576cea71105 0x2d8c4494817902e 0x133c4bc8aed102e) (w 0x13045fd8829004a 0x2d8e0128ece902f 0x100c5ef85611c31 0x9458f89f316c6))) (q (q (w 0x142c28684cf0982 0x220440b8bfb02f2 0x21405780e08a17 0x205e3468be68a1b) (w 0x1442414c8291105 0x2f9c2af839d0c8a 0x2f7e1848c5696c7 0x1cb626080250e59)) (q (w 0x2f9e41f83d51095 0x94495869f0e5a 0x1a7c136472d8982 0x130401284cf1256) (w 0x5e4267872d1126 0x20aa136c82917f6 0x1a8426080251236 0x1cb62678b390806)))))) (q (q (q (q (q (w 0x205c39686a117bd 0x220a396c50b02f2 0x14260bc872d0a12 0x5e428486a11161) (w 0x2c4c2ee85fc8a13 0xf543ed858908fe 0x20d4418882d0d9e 0x1e7c3ad8c991766)) (q (w 0x9449089190eca 0xdfc44084c10a5e 0x2ce420184390a22 0x133c34f881717be) (w 0x5e428585ab0cee 0x1432285c5090a5e 0x2fec6a88edf0022 0x142c5d8852f02ca))) (q (q (w 0x9b60bc826d0a12 0x9b2284c96b1105 0x211a0bcc1790d3a 0x1f6c444426d968a) (w 0x94267888310fa 0x5e42a1897908d6 0x20f44068b1e82f3 0x130443e88871046)) (q (w 0x2c9c26784a90a17 0x152c0bc886913c6 0x1db22eec5130a86 0x3b2c56a878f0c52) (w 0x21a2396c361163e 0x10e45b0476d82f2 0xe444ee876c901b 0x2ab44068517073a)))) (q (q (q (w 0x22046bb85130bba 0xe741c889dc8a27 0x1776260872c8a2f 0x3a0421e86a30955) (w 0x144c353817b17f6 0x1fc43a288708e5b 0x359a3a2c86b1076 0xf5c5ad42418482)) (q (w 0x32145a88744901b 0x2d44704474582ca 0x133c3a28187190a 0x49c097816502f2) (w 0x1cb639685130d4e 0x5e43968c8510dd 0x144c3518127025e 0x1cb4642887a8e5b))) (q (q (w 0x144c0bc812f024e 0x6401a80fc824f 0x27b44cb83af0a4a 0xd841eb853d0eca) (w 0x130440640fd8982 0x1d163d08e548e5b 0x90616a824105a5 0x1db44f184cf0e89)) (q (w 0xa2a3a2c6a7024e 0x205e0d7880d8176 0x1d163b68745048e 0x1882414c47f1759) (w 0x67467882c70842 0x321417482e51352 0x20c611386a3020e 0x1d16289876d0e8a))))) (q (q (q (q (w 0x278c3a288311aa1 0x144c35381270eda 0xebc706853a824f 0x27cc39b8765096a) (w 0x130436b86db0daa 0x1a8c0938dde8db7 0x150c5fc8cb6824f 0x144c09386a90e8b)) (q (w 0x246e1ea88d29063 0x23043ea8a2b14c1 0x5524b5c8c7117e 0x88c10a80310db6) (w 0x1304425872d0ff6 0x1b6e304844b1772 0xc431489610ce9 0x1b7c4e481551ce2))) (q (q (w 0x234c64087710ece 0x1b6c1b088d71092 0x3c07446db8982 0x1b6c6a88edf0552) (w 0xba4097819d12d6 0x15ec2bb82d90262 0x118c22f8095190e 0x155435284cf186e)) (q (w 0x2fec43e87a117f6 0x2dfa098c8690842 0x21a421081310cce 0x6bc3348c008263) (w 0x21a421081311c3a 0x1b6e0d587f48263 0x33bc64382e91b6d 0x49c0bc88690262)))) (q (q (q (w 0x246a098c5131062 0x13041d983b106c2 0x1fee6b888c68feb 0x1cb2098c1311101) (w 0x4c46ef472d82e2 0x222248dc6a51063 0x4bc4f145dd8bba 0x1e842ee496b990e)) (q (w 0x5be0b788be8bbb 0x177446e87db118d 0x1e84235849b02de 0x221c3d08ad482df) (w 0x25ac0b78b390806 0x21a448d887d1d02 0x49c098883102f2 0x158448984cf0a26))) (q (q (w 0x362093c8810262 0x4ac5f440d98982 0x49c0f18513190e 0x10e421e8b38824f) (w 0x49e093876c8257 0x13044f989c911fd 0x19c43338e168263 0x1a84093416f964e)) (q (w 0x208c092888682f3 0x10f63488962824b 0x2202289c76d024e 0x142e26785130a16) (w 0x49c285843d0f41 0x1a845b1443d8eda 0x1c643cc450b824e 0x4ac28b85108a27)))))))) (q (q (q (q (q (q (q (w 0x2f7c21e850b0eda 0xbb4643412b82f2 0x4ac3b6812702f3 0x10f626089288257) (w 0x142e0ae8eeb02c5 0x13041b08d5d0969 0x1a242108e1c8a23 0x49e09581270eda)) (q (w 0x4ae57a8a470f91 0x54228bc4c1121d 0x13040aa41518982 0x114e260845282ab) (w 0x14ea29fc4c10a7d 0x13040a9453b8982 0x55e260815682a7 0x12da25cc4c10971))) (q (q (w 0x130425a44b78982 0x14f6260853c896b 0x115a29cc4c10a71 0x130422c44578982) (w 0x1156260845488b3 0xeba25dc4c10975 0x13041d843af8982 0xeb626083ac8763)) (q (w 0x247a1d9c4c10765 0x130436145dd8982 0x1b0e2608ad08ce3 0x2b3a28ac4c10a29) (w 0x130457947198982 0x1e662608b2c8edb 0x2482418c4c1165d 0x13044d048ff8982)))) (q (q (q (w 0x246e2608934921f 0x1f8234dc4c10d35 0x130458f47e18982 0x24662608918923f) (w 0x1d7a3f1c4c10fc5 0x13045e8475f8982 0x24a626089b69243 0x2e1a49ac4c117a5)) (q (w 0x1304306496b8982 0x25e62608bce8c1b 0x301a4d0c4c116d9 0x13041c549b78982) (w 0x2e260800a8717 0x3262496c4c11259 0x13044a44a2b8982 0xbde26082f69293))) (q (q (w 0x1f72523c4c11835 0x130449547dd8982 0x248e26089229257 0x1f3a3efc4c10fbd) (w 0x130438747cf8982 0x2ab62608c2e8e1f 0x394a567c4c11c1d 0x13042d74ad18982)) (q (w 0x249e26089268b5f 0x2472579c4c11705 0x1304731491d8982 0x13a626084e895eb) (w 0x1f421fec4c107f9 0x130471f47d18982 0x10ce2608432963f 0x3b12370c4c10dc1))))) (q (q (q (q (w 0x13047654b278982 0x2cbe2608dfa965b 0x147a5a8c4c11c21 0x13046aa451f8982) (w 0x2bfe2608afe96b7 0x2382517c4c1145d 0x13044ac48e18982 0x4ee260813a92b3)) (q (w 0x2f8a5b0c4c117c1 0x13040544b638982 0x53e260814e8153 0x2c725b6c4c11d7d) (w 0x13041424b1d8982 0x2e0e2608ed2850b 0xbca4ccc4c11331 0x3a3448c42f38982))) (q (q (w 0x2e1e3ad89188983 0x20e25d9c74d08ad 0x208a402c8051ada 0x190c0ce4bb982fe) (w 0x5b43f94bcf969a 0x26d64da845897a3 0x28aa5e9c31908b1 0x33a41084a2b9336)) (q (w 0x2f8601b815497bf 0x31225f1c36f1349 0x245c29e4c05981e 0x306e18883b0980f) (w 0x1592617c0b902c1 0x26fc0e28b4b13b2 0x6bc68f828b153a 0x30de11d8b3c93b3)))) (q (q (q (w 0x14f2509c0bb1425 0x298261cc3c909a6 0x3bc0a94c57899e 0x330e1228d149933) (w 0x14fa674c1c51ccd 0x1c6a68ac6d50eca 0x107c57b4d558856 0x40c0be815c9abb)) (q (w 0x24644c985389adb 0x1afc48c4d7188ea 0x1b26dbc1571b53 0x1b26efc0e111d2) (w 0x386c0704dfb8266 0x38261cc85c49c03 0x247a706c07702c1 0x78c5294e0f9392))) (q (q (w 0x170456483c29c23 0x2b260f18043042e 0xd361a683471585 0x277a70dc6a3184d) (w 0x38860128869021a 0x38fe41184d71105 0x35b60ae8d6d030a 0x53409d87bb0765)) (q (w 0x4ea0a4c3a30292 0x1cdc4f983b30296 0x52422c874b0e8e 0x5f471f41498746) (w 0x52441e815f030a 0x1cdc1d980311912 0x4ec07583610e96 0xc6422c874713e6)))))) (q (q (q (q (q (w 0x52e2d583a3095a 0x220c66b8c2b1045 0x1fcc1eb83d3006a 0x4ec01880190296) (w 0x27cc69183b312f2 0x32243a587470e6e 0xe8c012886908b2 0x16ac1b08149107a)) (q (w 0x27320a5c319095a 0x27d404f847b0602 0x58c4b780eb1012 0x354a0a6c83d012a) (w 0x21a4573882302fe 0x12b40a4883d004a 0x1a744464301812a 0xf5c4478da708ea))) (q (q (w 0xd84180888309aa 0xc060a583190b56 0xc043f9810d1ad9 0x52441e802510d2) (w 0xc6425685ab06c2 0x220a180c14b012a 0x5840c281811cd6 0x12b42d58149107a)) (q (w 0x2e24018814b012a 0x12d43ab89b308a6 0xf4e18c83610602 0x25bc0a684711011) (w 0x1fcc1e683d71106 0xc44d9845307a6 0x12d45c48c8d0eae 0x20f40a580950602)))) (q (q (q (w 0xc642d583610292 0x2a544464149895a 0x22020a5c47d08ee 0x1fc16b414d98fe) (w 0xa7c6b3824508c6 0x6a401288691da2 0x1ddc23143018f42 0x11ac18082b104be)) (q (w 0x3b4406482450352 0xf3601288690f42 0xb5a1e9c0251511 0x9140d483d31ace) (w 0x9443487a11da2 0x155c5d5857487a7 0x1d9473a88f3110e 0x135c34c853b06b6))) (q (q (w 0x124c70e88831116 0x2a74180866b181e 0xf340d78885033e 0x208c089888101d6) (w 0x3b44064810702ce 0xf4c03f802510d2 0x281c49743018f42 0x22140cf84690622)) (q (w 0x1fc14683cd035e 0x67414f888d07a6 0x1e8476881a90602 0x220a1e6c02510d2) (w 0xa7c44683cd01b2 0x21a47688301033a 0x1e840d481af004a 0xf361228dca8603))))) (q (q (q (q (w 0x1e821e9ca1d0789 0x6a469f44719c06 0x2892238c4710f42 0x124e089847b80f6) (w 0x15d601283cd10d1 0x944348e8305a1 0x1dde351888c8e97 0x1dc5638efb0ac1)) (q (w 0x1eee60081af00f6 0x24be0128ed110d1 0x287632a80d91ac9 0x2a263d086230eee) (w 0x29445c4c2d918ad 0xc7c0004bab9452 0x102c29384590c2e 0x1d6c3e68bab1102))) (q (q (w 0x1e543c689b30f56 0x22242e585b30f22 0x188c44285571512 0x1e840e98d67049a) (w 0x21fc445883d05fe 0x21a4488888f110e 0x1ec1e68471004a 0x1eec04a807900ee)) (q (w 0x1e84497802510d2 0x40f183cc8003 0x63d0802510d2 0x285a126c0a91105) (w 0x1e8401288690002 0x223c4bb88808003 0x1e2c35081131046 0x20f401288690fa6)))) (q (q (q (w 0xa7c44680c91012 0x222c44180010f42 0x98c4468b0901b2 0x78c6b38561053e) (w 0x6a4000802510d2 0x391a18fc7a1035e 0x32401288690caa 0xba466144718002)) (q (w 0x2e3423b8a948f23 0x324404887f0136 0x1e56270883d0002 0x102c44586691c39) (w 0x44c03f88810f2a 0x1e4441182d701d6 0x11c4446829f033a 0x21fc18f874b111e))) (q (q (w 0x21a414581a90602 0xc0600087a1004a 0x221a18fc9bb1571 0x12b4205814919be) (w 0x52643e802510d2 0xc02238c62b111d 0x1e840128869048a 0x8440fe819c8603)) (q (w 0x78c3c282d114de 0x9fc140802510d2 0x1d2e00087a10602 0x15d63d085750601) (w 0x21a400087d31acd 0x1e461808077004a 0xc7e6bf862b063d 0xc443de89b908ad))))))) (q (q (q (q (q (q (w 0x1584314895b1572 0xc7c4458ab11a86 0x1d2c04a828d0cee 0x2234064880908fa) (w 0x203443f87910546 0xc042ba827f0502 0x222a3a5c0010f42 0x3bcc4118167029e)) (q (w 0x20f43a5888f1316 0x3b5c01880951012 0x21fc3c882a3111a 0x9fc140880d0192) (w 0x21a42ba87a10002 0x222a0a7c301004a 0x1a446a1888f0d76 0x220452884cf1352))) (q (q (w 0x11f476b82d9029e 0x1ec3c882a3111a 0x21fc0648809051a 0xc0413f8281101a) (w 0x21a42ba87a10002 0x7143c840c9804a 0xa042ba80c9042a 0x600087a10602)) (q (w 0x3724064c1e312cd 0x9443488850292 0x53e440844b0002 0x9fe44184e11771) (w 0x1a0c1f784fb111d 0x16dc188860b19b2 0x26e43c689c908ae 0x14ec6bc87650ece)))) (q (q (q (w 0x152c441819308ee 0x59440480011116 0x188416c812f099e 0x77444384930d26) (w 0x4bc1ad81d303c6 0x294426682d705a6 0x1ec03c810d012a 0x21a405b84a90156)) (q (w 0x1542180c001004a 0x1a94411888308ee 0x53c6da819d0f16 0x12a40b2888b0aca) (w 0x124e440802510d2 0x1a94441847716c1 0x1884314863f111e 0x220425481650926))) (q (q (w 0x43416b81dd195e 0x124e01288690002 0x344c43e8b7b12e1 0x26e43c684570622) (w 0x188431486630f7a 0x223444388810002 0x223c6de89108aeb 0x222c2b2831f029e)) (q (w 0x2234534847d0aea 0x202416b81d30926 0x40868caf1102 0x53e16c802510d2) (w 0xb4a13fc4d504fd 0x12a40ad8301029e 0x2dc03c807b0156 0x40128869021a))))) (q (q (q (q (w 0x89c444414f812a 0x6740d68c1e82b7 0x40888df10fa6 0x6b60128869029e) (w 0xc0651481f71c91 0x944348111035a 0x44418041ad8002 0xc06000802510d2)) (q (w 0x2bea18fc2a3050d 0xc7c179888302fe 0x28a41228aa3033a 0x4440a7815d0602) (w 0x6b4000802510d2 0x1a8423887a8835b 0x11d44f84301940e 0x59401883011106))) (q (q (w 0x362401f87f302ba 0x155c20189db0896 0x277c51284231116 0x21a40888163035a) (w 0x2214000814f004a 0x323c2d94301910e 0x223c44485cb1c56 0xc04446869d0d46)) (q (w 0xfc3f989db0062 0x222c2ab82d703a6 0x58c4ef8a250846 0x32bc4438885029e) (w 0x21a40008111035a 0x1a546844301804a 0x33242e0812f040a 0x158c5288a2503c6)))) (q (q (q (w 0x574180824b0102 0x4088814f13be 0x147a180c02510d2 0xc7e1eb853d13de) (w 0xd6c18f854b1105 0x20452884cd099e 0x5740b28031195e 0x6b401f87f313b6)) (q (w 0x94434811102c6 0x6b64408001029e 0xb5c2b2820d07b9 0x6b451280810846) (w 0x4440b189df0602 0x401288691102 0x22220d6c14f0896 0xc061ec83d71aca))) (q (q (w 0x369c04e833d0e35 0x136c23e8d7f00a6 0x2024079811f09be 0x220c0bf81831046) (w 0x3ac0ae816511de 0x26cc3b284b50976 0x1cd44f686c913e6 0x41d7873b0e66)) (q (w 0x102c256814f0896 0x4c2029c301035a 0x9fc31586ad045a 0x102c00086a1111e) (w 0x28f40128869035a 0x12dc573882281e7 0x3cc0ae80eb0206 0x53c000802510d2)))))) (q (q (q (q (q (w 0x3ce4f981ad0816 0x40128b5710d1 0x1bf413786148263 0x2b6435a8a370c5a) (w 0x31fc137c363004a 0xc4c18d89b91202 0x23bc4f887650ed2 0x220c23a813102ca)) (q (w 0x53c225800101e6 0xc040d6840b095a 0x35fa029ca3d00a6 0x220c0c18809013e) (w 0x21a442a84a911de 0x12b42258001004a 0x60c4ec40f3835a 0x9443488ef1106))) (q (q (w 0x12b40a7844b0002 0x3cc32a8609035a 0x1d1c1d88b4116ae 0xc0402987670e66) (w 0x112c000802510d2 0x1612029c3a3029e 0x53c09840f3835e 0x24ec189826e8603)) (q (w 0x1da44dc87a71202 0x2744cc853b0eca 0x373c411855109ae 0x6040be88831012) (w 0x102c0008165030a 0x52204ec301035a 0x18240d688850ac6 0x9be0188d488293)))) (q (q (q (w 0x21a404e87f300a6 0x14e0a78001004a 0x21f4000814f1c41 0x946be405380a6) (w 0x262c374409d8002 0x36c288882304fe 0x6bc10688870952 0x9443483dd19be)) (q (w 0xc40d684ad0896 0x401f87f307ae 0x352c447430190fa 0x1a8c34e89931112) (w 0x12a430b81650f5e 0x15946578efb045a 0xfc3f983010aaa 0x102c304802510d2))) (q (q (w 0x277c0a48883035a 0x58c0a78001013a 0x22340a78001013a 0x14c44686a500a6) (w 0x40a78d4880a7 0x25c20a4c02510d2 0x1e343bc879d0ab6 0x643b286b513da)) (q (w 0x2d644f58a23006a 0xd61eb802501fa 0x9413f84d71d3d 0x352443443018002) (w 0xd219ec001004a 0x26ac25481650602 0x32bc0e9820d110e 0x4341258be9190a))))) (q (q (q (q (w 0x220c0a4803f0fe6 0x40a0802510d2 0x14c44581ad029e 0x9bc1d740358d4a) (w 0x53c000802510d2 0x223a137c1ad06c2 0x12e408e86a114c2 0x1b344f989c9018e)) (q (w 0xf64137873b0e66 0x29a404f86a71112 0x5940d6836110aa 0x5fc41181850fe6) (w 0x40c1880908fa 0x1dfc15840c7911a 0x91c4d58287037e 0x944348001023b))) (q (q (w 0x124e13f8a9684df 0x53c0c1826f018e 0x21a2063c001035a 0x4c40c18025023a) (w 0x364a08ec001029e 0x337c2af88850576 0x47442a8a69013e 0x31c404888708fa)) (q (w 0x53c00081310306 0x9443481ad095a 0x2fa2063c88d0746 0x21a40f1814902b2) (w 0x1eb208ec001004a 0x91c4d58287021a 0x4c601288690002 0x21a4098811d0951)))) (q (q (q (w 0x2d6208ec14f004a 0xfc3f98c850602 0x401288690062 0x53c000816302ca) (w 0x221c0638883035a 0x14c4458035023a 0x40c34c88228293 0x4012886901d6)) (q (w 0x4c4254814902ca 0x11d408e888706c2 0xd444680c71106 0x6b40a7802510d2) (w 0x21f201ac0531116 0x53c00080351c42 0x14e53984a8806b 0x21a401a88cd10fd))) (q (q (w 0x2a0a063c001004a 0x289c16b80790102 0xd443f8053013a 0x47601288690002) (w 0x4c62e085e31285 0xd443f80b90001 0xf6424985108293 0x6143f986a71112)) (q (w 0x32bc443811d1102 0xd443f8053013a 0xc401288690002 0x2740b180c713b6) (w 0x31e0a484030002 0x27406381491569 0x31e000803510fe 0xd443f809d1569))))))))) (q (q (q (q (q (q (q (q (w 0x20406380790002 0x1e419e40c7818e 0x53e1eb8cac823b 0x276c01f80810fe6) (w 0x14c0b2811d0062 0x21a4000803510fe 0x1e40638883004a 0x401a887f119a)) (q (w 0x58a08ec02510d2 0x276c04e81498292 0xd443f811d06a2 0xc04169409d8002) (w 0x220c0b2814101fa 0x32bc443809d018e 0x5f43f98117023a 0x21a401a887f00a6))) (q (q (w 0x1fca029c001004a 0x220c018803f01b6 0x32bc443809d018e 0x38bc44080531046) (w 0x401a887f023a 0x40a4802510d2 0x944348001021a 0xd6205843c8003)) (q (w 0x3a7a029c9b502ad 0xeb204ec0fb01e2 0xdc1d740c7878e 0x36e20584ba806f) (w 0x12ea07ec55711a9 0xe441bb411d8eaa 0x566666819c8293 0x6b615482a70339)))) (q (q (q (w 0x9be404809f10a9 0x7ce0f981ed0585 0xbf2154cba9096d 0x12da08ec0fb023a) (w 0x102c22c42bb8816 0x184c3d587e08603 0xd4635e87e2867b 0x124e23e809b08a9)) (q (w 0x76a254c4e11dfd 0x8c1c1836b1bb2 0xb0477384bb03d6 0x1ebc360875b058a) (w 0x76e07d86170f62 0x2bca162c16d0bb9 0x77c73c436b89c2 0x55c22883b289b7))) (q (q (w 0x34c448f44df8e72 0x1364293871a8a23 0xc6c18989f309ba 0xd843ba891f15aa) (w 0xdd426645518816 0x178e54d87e28aeb 0x14ea283c5071d25 0xd84396461589aa)) (q (w 0x1a4e3c987e28c7f 0x1a662e588ff1649 0x33da35dcc1b0b05 0x252c1e083c306de) (w 0x1b261f0853c8d7b 0x12ea366c3d50a7d 0x78c2ef460f8c1e 0x1bf639c89188bbf))))) (q (q (q (q (w 0x3b22f1c3610bc5 0x3b60a981550142 0x4ea396c4d51255 0xd8425d47339412) (w 0x218439dc40b0e6b 0x21323a5c85b10ae 0x20fc42188490e76 0x31ac32d8d2a8e77)) (q (w 0x1d7438380a51a9e 0x102c3ab87ab1366 0x1dfe5a288848eaf 0x1e3623684730e49) (w 0x1e723c8ca4b10c9 0xf2c39247958dfa 0x11dc29f43cb87a2 0x1e76275892a87a3))) (q (q (w 0x24623d3c62b121d 0x1eb618c87a99766 0x1f7a3d7c0251259 0xd1c62e47b18c56) (w 0x1aca1a3c3c10786 0x247a426c2e105c6 0x24dc44048cd8002 0x98c6a1888b11df)) (q (w 0x3846ee887f012a 0x32dc27c8011064a 0x141c4c38553099e 0x371c1ad819d011e) (w 0xfcc02183c30622 0x440178064921f 0x96404149118722 0x1e4134492f81c6)))) (q (q (q (w 0x2b2417a892f019a 0xdec50a83311362 0xbc03280430786 0xc3c2218445033a) (w 0x24442f98a85157a 0x371c3508391068e 0x33648783f30086 0x114c17ac74d1231)) (q (w 0x90e121888a86f7 0xdec201840b0106 0x220403280d7019e 0x21fc47d8395033a) (w 0x154c2358495130e 0xc446e38001019a 0x3361f980430786 0x33e46b84e1105d))) (q (q (w 0x38a1bdc6930b6d 0x32e40f189870f0a 0x189c6348aee8b6f 0x12e444580cf0c42) (w 0x27d43ad87930816 0x125443f89190fc6 0x16dc031855308d6 0x67403e807100fe)) (q (w 0x4440811500ee 0xc446e3835b0d42 0xfcc07580430786 0x33e4c3855280c7) (w 0x210a25fc4bf06de 0x16de49d84571d16 0x1fc310888b05ea 0x37412d82671596)))))) (q (q (q (q (q (w 0x21fc0158065027e 0x11ac2a18495130e 0x402183c30622 0x23c1f98dc7097e) (w 0x4a40b58cb68a87 0x18c0ce85430aa6 0xfcc0668d81097e 0x20f2031c0431b8e)) (q (w 0x89c03140cd8ec6 0x220a031c223043e 0x8cc49441299d66 0x2ab44cf8eaa82d7) (w 0x89467844bf8466 0x1164214840e8a87 0x61c6d2469388ae 0xbb408182d48f0b))) (q (q (w 0x33c42b18cde8207 0x38440f182230086 0x39402c80e291f7 0x24460838134921f) (w 0x24be05289b5092d 0x24de4638c591141 0x146626485190999 0x8424a1ccfd0fc1)) (q (w 0x8e611c85ad1b2e 0x249a19ec5570679 0x31e422a45ad87aa 0x225c3a8889092b7) (w 0x2276449889d1132 0x25de76f81291089 0x21424c5ca0f1179 0x212441f884b186a)))) (q (q (q (w 0x26d623b87e8933f 0x26cc3618ae908a9 0xc6418049bb8fc2 0x27661ca802e8603) (w 0x222c0a6c14d10fd 0x27ae1c78e0893b7 0x2112455c8ab1181 0x270446049ed9b5e)) (q (w 0x78c2e047bf8f7e 0x22ac1ea8dd09183 0x27be6d482fc9383 0x21f444184d50c7d) (w 0x13a626a84e88c7f 0x1c5a4f8c3d90761 0xd6c3a94717837e 0x28260d783dc93eb))) (q (q (w 0x283e19b833b0bed 0x1df60a0877d1b6d 0x11dc50bc09f08ad 0x11470689909447) (w 0x28de08089de944f 0x1f344288d471091 0xf0a525c8ff0bba 0x114a1c7c3c5071e)) (q (w 0x145c4464a738806 0x3a9c70e828d0c52 0x43403f828711da 0x91c03b8113020e) (w 0x270c05688088a2f 0xcac48448ed848e 0x1a8c47682f29213 0x2b44e148ed9106))))) (q (q (q (q (w 0x385c38b828a9507 0x26bc0fb82471a86 0x3b7c5b04a899866 0x38dc0418881016e) (w 0x194c4d4843b088e 0x2a2416c862904ce 0x206444785171866 0x1a8c123869f1212)) (q (w 0x10ee44188ed017e 0x145e70e807f1511 0x1a8c441843b05e5 0x1c5a21dc6a710fa) (w 0x672476c9af03ee 0xa2c0df82630f4a 0x2a2612382870a2e 0x223c0a9836b0dad))) (q (q (w 0x2a5641e88231102 0x2a540b28e010aa5 0x25ec21f8a890062 0x44c08680710d52) (w 0x1a2c4d482e901d6 0x19a415882d911da 0x6fc28b8263033a 0x273c123828b050e)) (q (w 0x6fc28b8263033a 0x2a26123828b050e 0x59452547bb8f76 0x78c021803119e6) (w 0x194c186888912c2 0x1eec14086691352 0x18a4133868b1cda 0xf3403b80b700de)))) (q (q (q (w 0x25476b82d90a2e 0x91c000887d1512 0x23b461943cd8876 0x91e12382870516) (w 0x21fc44587511101 0x222a21dc887110a 0xcf64438885067a 0x145e6ac8a990bdd)) (q (w 0x29ca2f7c4750a75 0x1b2c57647bb8632 0x1d3c36f815691db 0x29ce1768be49497) (w 0x208c41e81690fe5 0x4a605f812882d3 0x3b92544c29d1595 0x62c2834a958202))) (q (q (w 0x2a5e0128c988a0f 0x18a1c9c39d0725 0x44ac4063831a 0x960128b1c92b3) (w 0x372228bc5170bd5 0xbfc07645eb808a 0xbfe22585b681db 0x49219ec0010679)) (q (w 0x195406c41258002 0x16de00088de81b3 0x1b82098c1e30261 0x8142f846e18caa) (w 0x287e0828a1e91bf 0x220a54dc0a517a5 0x31f41e04aa38d42 0xb7468c48eb91d6))))))) (q (q (q (q (q (q (w 0x31e1ad80c69563 0x200255ac6291235 0x20064968ebb0f3a 0x250a55cc6fd1c55) (w 0x230e45e88c31316 0x1fae49687eb0d85 0x203a4a1c3d11011 0x14f423b8ebb09aa)) (q (w 0x49255ec44b0a7e 0x2204441887d1d52 0x12dc3aa8152824b 0x2b262f98b668eab) (w 0x2b2e0b2813902cd 0x2b9e407809910b5 0x33c2101c2030271 0x21aa574ccd50392))) (q (q (w 0x2c7641f889301f6 0x189a39ac0fb0e69 0x2d1a592c4210496 0x27b44954b47837a) (w 0x22b445d47a18f42 0x22fc3fd85e2915b 0x24da5abc8b1112a 0x24de45088dd115a)) (q (w 0x8da5acc3d71255 0x2db446d4237849e 0x2d8621f8652849f 0x3b825bdcd1502a5) (w 0x24342864b8d815e 0x1e863d088449753 0x21f43f9852d10d1 0x14b6000883d1102)))) (q (q (q (w 0x20a5d5c4d51141 0x2eac4494bb3815e 0x2ee61258e4c9757 0x3af25e9c31908a5) (w 0x2f962fe85f907aa 0x133c26a8a631101 0x30ae0568d1e9837 0xdd42a489a314a9)) (q (w 0xa5414b45499586 0x16fa14ac481090e 0x28fa0a4c5530292 0x21044c842979492) (w 0x11dc4dd4481821e 0x202443f84811106 0x333c552809502ca 0x408789df1322))) (q (q (w 0x11469d4481808a 0x135458544818902 0x277c0658990890f 0x6ac11281d08197) (w 0x217c05288469083 0x217c04f88129347 0x220a524cbd308aa 0xf5443e4385870a)) (q (w 0x126c2314a559112 0x31a61ea887698af 0x26de1d68383136d 0x114c6a78ce11345) (w 0x31e62298df708aa 0x389a63ec17b1621 0x322629d853f079e 0x323614880a71465))))) (q (q (q (q (w 0x1a6a647c6a115d9 0x383c5304c998e0e 0x333604289109987 0x92421089091ba9) (w 0x4ae119812a9213 0x32ba670c35b13b9 0x28843c84cf38496 0x2214641888c8f23)) (q (w 0x2e1c2924c839112 0x1f8c39b83b299ef 0x344e1b083ae99fb 0x345618c85571689) (w 0x21bc0788e0b1041 0xccc1ac48219c0a 0x1cce5c387328667 0x4e226fc6bf09bd))) (q (q (w 0x2c9c4424b8780ee 0x3a4442d4d199112 0xc4464d8b409a57 0x213c6fb826c9937) (w 0x294432426d9096 0x20ce419856c9a63 0x93e44f824f1189 0x1ff253fca7f024d)) (q (w 0x16c23fec83502fa 0x15ba1c4c3810712 0x1520ddc1bb0366 0x1b1c4c986c9023e) (w 0x9246bd405587c2 0x1b1e2af8590823f 0x20d6209848f08c5 0x21ca59bc413166d)))) (q (q (q (w 0x218269fc8750aae 0x11d44964d479abe 0x30fc1a6830e9aa7 0xc47398868987f) (w 0x260457582791ab3 0x1a6c00086df0e0e 0x14bc0948a690002 0x357e40488550132)) (q (w 0x31ac00280191cdd 0x1c1c4c0815104f2 0x2d6c33187c70dbe 0x434f888f0c56) (w 0x2642978129090a 0x9e46358d589adb 0x436f87071302 0x298c52a49818132))) (q (q (w 0x14fc29d84cf1ada 0x357c44089810ee2 0x29a442a888d090a 0x2606404852f0252) (w 0x243424783710ad1 0x19926accec10656 0x24040aa857104e2 0x1d943b486df11e6)) (q (w 0x20f429d85870ee2 0x314c5478d510c0e 0x306c60685551972 0x223c42a83110062) (w 0x223417985690782 0x17841b883e70d3e 0x11ac486848f0936 0x3564442852f0002)))))) (q (q (q (q (q (w 0x2ac58343e790fa 0x221c1b08af48ad3 0x44ef8cdf10fa 0xeca2b8c4ad110a) (w 0x246418885e18e72 0x153c0a788828ed3 0x59416b80811652 0x277c01f87f310fa)) (q (w 0x53e0b1803102ba 0xd842b887690b09 0x78c43e88870aca 0x182400089df041a) (w 0x58c0a781d30062 0x21f421184fe829f 0x46c48cfc89ff 0x189c0b28b648a9f))) (q (q (w 0x220c01f87f3063e 0xd6c26784ff0062 0x1a945e24571897a 0x13cc27f80310a9e) (w 0x12f41ad857109ee 0x15c62af8c21194a 0x15c42a7835b1949 0x13fe27f8031021e)) (q (w 0x13fc2b8c10f1a05 0x1da617a845889ff 0x2a5a479c6fd0a51 0x23ca5b2c69b0dbe) (w 0x23ce0008553078e 0x153a60dc29d0339 0xd6c2ba887d0062 0x108c084854f899a)))) (q (q (q (w 0x2a12610c5670896 0x108c2a74c538022 0x2d922a7c5670896 0x382652c8690002) (w 0x2a1c4c388f318a6 0x32940b28aed02ce 0x20f4018887d008e 0x349c54248f39046)) (q (w 0x59c2a48a87130e 0x1526492816515da 0x1dc43488f316ca 0x153c211811300e2) (w 0x40188c211046 0x9ea2a7c4ff107a 0x8b4052819f1932 0x15d4313885507ba))) (q (q (w 0x157c21186c7185a 0x4225854f110a 0x341a2a7c4ff107a 0x157c68e80790d8e) (w 0x59a479c54f10fe 0x17744bb8b6589f2 0x341c2638095015e 0x13fc41e80010062)) (q (w 0x30862a7887f083a 0x220c44782df16c5 0x152454384fb099e 0x11ac61f834d124a) (w 0x18845338a710c52 0x1f4038807710d2 0x308408488230226 0x153c43f841d09fe))))) (q (q (q (q (w 0x3ec3be44fb91e6 0x20f442a8cf310d2 0xc404a80b90176 0x14ea27fc4fb1102) (w 0x11ac3538883090e 0x3bc400082c4890f 0x20242108a710062 0x12ac3358ed88a93)) (q (w 0x12ae21082490c42 0x1a9c44689231111 0x111c31484ab15ba 0x215412480830c42) (w 0x440485490132 0xc94231846b110a 0x108427f8a7108d2 0x9c43c18a0a888f))) (q (q (w 0x222468c877d0fc6 0x220c17983e710aa 0x111c24d8495111a 0x2204000803101f6) (w 0xc44231846b110a 0x13fc53883a308d2 0x2aac27d88690842 0x33cc21084ff14e2)) (q (w 0x1d94243888887cf 0x54c5bd86d507c2 0x11ac00088831aa2 0x2222223c7f3107a) (w 0x2b7444686a71262 0x10c2358311088e 0x11a42aa8629008a 0x3ac3108d6f08c6)))) (q (q (q (w 0x1f403f80770b22 0x13ec440803107ce 0xfac2a943e7910a 0x379444043eb8942) (w 0x2bac223c03101d6 0x294000849702a2 0x15f43368c76890f 0x332c6d8830e8957)) (q (w 0x152626a8d7089ff 0x2f5a243c48710d1 0x22322a7c4191806 0x26fa335c47516a6) (w 0xa26144828b039a 0x220c3f985151111 0x1fc03d82468a2b 0x1dc2ba48f3958e))) (q (q (w 0x10ac206493180f6 0xfec1fb8c42937f 0x2aae0b38aed02d2 0x20473688210879) (w 0x100c267800100fe 0x22042318ec7053a 0x1a842a980b5150a 0x5940b384951556)) (q (w 0xca45864ac795da 0x1a8456383251aee 0x2d465184950aa6 0x59c57681651556) (w 0x6bc2d28332816b 0xd6451a87e08667 0x222c31583330776 0xa2c26681ff0c42)))))))) (q (q (q (q (q (q (w 0x1c4146897b00ea 0x223c4468d7700e6 0x30942a980e101ce 0x128400886a10d4a) (w 0x4184830b0d4e 0x5a40b38aed02ca 0x10c4b941ff816a 0xd6657681690667)) (q (w 0x91435688210551 0x3ac01a42a9845a 0x102c15485a58106 0x10e422289511116) (w 0x1a84447887f0002 0x2204352888d099e 0x5945768553150a 0x2d40ff83590662))) (q (q (w 0xa1c06a85a4888b 0x222c212840b0552 0x223c05a887f0002 0x133c0b38aed0d42) (w 0x253c5a640d59102 0xe7c03680d50492 0xcc4222830f0ca6 0x2a14544888d06b2)) (q (w 0x2d40b285530d4a 0x5a403186a103fe 0xa1a06ac16715da 0x261c1cf806d01ba) (w 0xfcc0b2824901aa 0x2bb40b48063015a 0x286408a435982ce 0x35c06e82a90106)))) (q (q (q (w 0x2234440806d0816 0x128c542839f084a 0x3540ff8987093a 0xfcc05a887f02ca) (w 0x1a844478063015a 0x133c0b4816715da 0xa1a06bc3591116 0x1d1c1468a3d1a6a)) (q (w 0x2204205893b12a6 0x37643f888b1882 0x374124894f1cb9 0x1a8405683110662) (w 0x22341998aed02ce 0x35c23589870946 0x1a8444780d503fe 0xfcc05a8167015a))) (q (q (w 0x332206ac16915da 0x2aba06bccaf1a12 0xc449740dd8332 0x1a2412e41158622) (w 0x108c55f861d098e 0x57457641ff8b22 0x73406042a982ca 0x73c2d443318afe)) (q (w 0x11d4517433386ae 0x1f4c07143578b12 0xd6603f80751cda 0xd6404180871cd9) (w 0xd6672185c0810f 0xc3a1cfc6671361 0x3a2459c4425871e 0x128e04c8aea888b))))) (q (q (q (q (w 0x169601f817d185d 0x22f2212c32b0849 0x5fc64846899d72 0xc410586ba8e8f) (w 0x1aee4a38d4c8417 0x208645f8cf71129 0x336a4a3c47516b5 0x11d422b494f8a06)) (q (w 0x1dc23d49518632 0x25ee149827888f7 0x285a51ac3d50f39 0xa9c1344a1788fa) (w 0x270a557c08f04d3 0x347c06c4ac784b2 0x2d4e0d780d89673 0x2d6e10a8de70785))) (q (q (w 0x6f60e481bd0b05 0xf725b1c1fd1925 0x1d0c3494c21808a 0x37bc5b182d08d27) (w 0x82a5b1c1af0422 0x102c08e420b8b0e 0x5b4498888b1102 0xd6c3f9804713ca)) (q (w 0xc4372821f0402 0x3ec5254201907a 0x1b96000888113b6 0x17409a81670bb9) (w 0x1b942ba804700ae 0x3994446862108fa 0x8040ce829f04c6 0x1bc41e887f1012)))) (q (q (q (w 0x2dc03d80bb015a 0x844537803100ee 0x21a40d78001140a 0x270c04a8def1c62) (w 0x15d472583dc80af 0x1dc03d81af101a 0x21fa02ec9c300ae 0x27e437242018296)) (q (w 0x38c4434805d0402 0x1ec0d7880d012a 0x2b440480b7107a 0x2baa100c0311386) (w 0x2e3c36f84cf1596 0x22044ed80fb0e9e 0x21fc404847d107a 0x22344d8805d1116))) (q (q (w 0x67414f82631cca 0x1bc1008215038a 0x2dc03d8077015a 0x6bc02b81df101a) (w 0x270c04a8e3110d2 0x5b40aa40579bde 0x132c5b2812880bb 0xc4188888113fe)) (q (w 0x16f410a8a0305f6 0x2d1c0e68a6f0aaa 0x1e46a082b11696 0x411d807d0102) (w 0x222c02b822d035e 0x21fc04d8141017e 0x1bf44f841298caa 0x1fcc1a286071112)))))) (q (q (q (q (q (w 0xc401f8311065a 0x21f42dc82151406 0x2d2c5a381cd14de 0x96403e82b113be) (w 0x4a441e80791a82 0x15c0d780010caa 0x82c2fe4129817e 0xe2c3f1879f0e6e)) (q (w 0x1b92100c21907b2 0x1142ba883d0136 0x22243f9820110fa 0x8440188d9b043e) (w 0xa8c0ce81df01a2 0x8ec03e80811a82 0x15c43481af0002 0x4a44468e3110fe))) (q (q (w 0x76a068c87f0296 0x15d441e88810816 0x1fcc100887d008a 0xcc4502821f0aaa) (w 0x3ab40ce82a51112 0x1f40408d411b36 0x16ac0d780010476 0x222c02b822d10d2)) (q (w 0x202443f8e3119d2 0xa8449c412981a2 0x4a4311821104b2 0x15c0d780d11012) (w 0x4a6124805681a3 0x52e02b823b0339 0x20457b820110f9 0x87c44487f300f2)))) (q (q (q (w 0x4502814b0442 0x38c4674805710d2 0x52c11d8eac8297 0x12ca0a5c05719d2) (w 0x247c4948995147a 0x280c69b83111102 0x2d2c0e6887d0aaa 0x3bb40ce8af700fa)) (q (w 0x9640e981df0062 0x188c108821500f2 0x4a444580d10296 0x38c44348057045a) (w 0x220202bc1af0002 0x19ac44784cd12a6 0xeec43f88830d3e 0x3cc1888d250d4e))) (q (q (w 0x6bc198888d051a 0x11ac59440d18c46 0xac406883dd145e 0x222c0d78001111a) (w 0x15c2b289890b0e 0x1f43118259051a 0x3b6c6b540d18102 0x6bc43e83dd0766)) (q (w 0x3cc1888057110e 0x21fc04d805c8253 0x11469287f3107a 0x1b7c39b81290086) (w 0x19cc404869b0fc6 0x6bc00080d1054a 0x15c2b280311312 0x159466380790c46))))) (q (q (q (q (w 0x15c0d78a3f00ae 0xb34625828880bb 0x6bc02e81dd058e 0x17602b85651312) (w 0x3466b38e651dad 0x4a60f280ad1539 0x52e2ee804317a1 0xc4406883d07ba)) (q (w 0x20247568215016e 0x6bc00082a5053e 0x37bc5a589c3012a 0x4a402b856500ba) (w 0x270c6f78b4b01a2 0x15c2b281af00ba 0x20240a5883c80bb 0x2ec05680b707ba))) (q (q (w 0x25401881af0002 0x52e35d89f081a3 0x281402b856501a1 0x26c16240d180ba) (w 0x114692883d10fe 0xa94404814b10fa 0x87c44483310fe6 0x270c12c819d1b36)) (q (w 0xc410c80d11a3e 0x174502821115d2 0x262407985870622 0x15c0d780010aca) (w 0x2b4162880880bb 0x17412489c3012a 0x3460008045107a 0x11a0a5c27d08ad)))) (q (q (w 0x3440d7805d1a8a 0x71471940d18fe6 0x28140fa822b168e 0x76e0d780d1042a) (w 0x20f443f84031215 0x28fc05b880d1c3a 0xa744e1888d1012 0x67411e86a304c6)) (w 0x7d40ed8623044a 0x40688a05042a 0x1fcc02e8057035e 0x1a3)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,63),(4,1324114368224616471),(5,846849518089030855946956030024),(10,53198934889711963091353740),(11,4612122900030191558685),(18,409860003831472150),(19,129207784546474),(22,15772123323),(26,4243165518152533000218),(27,12322785372643845726225),(32,932332544577454225),(41,215426352397781678270938529806),(42,8701433523733667265032464413892622),(43,15772475575),(46,16242237623),(49,1013423727491358865),(51,7674777876552794341512),(67,5111702066741042059649330885894294),(68,7859258829188887683222),(78,851248505401106459),(84,1117024664419754081),(90,7932924197298803843103),(96,9150666051479267508390),(99,1504317188130594886),(100,1058472368820109454),(101,977394929264443545),(102,711617125475205175),(103,8302025739450220544153),(104,127005875109902),(106,7637776292119451017247),(107,9298217461877927280794),(108,126456119107681),(109,12765664862997775466522),(110,131953543487632),(118,123623216840921568749264910),(121,127008761233591),(126,9150638968851158327395),(127,282277532887434866873424109578),(129,1139513521471742109),(138,60149335686491133622616095),(142,27506087995559712257204238),(143,133606166421659),(145,309514329630138465305336471574),(146,579423646275164631311231213582),(147,1094496220117393614),(148,74962034730104752700743831),(149,37783396492986988307603485),(152,9298217483319410794650),(157,12766200861180406939674),(164,4787230566592869173743951543910560),(165,103371680797029310325776406),(166,12618554848791562485782),(167,64986662602726898727280731),(168,10551816850933027127318),(169,10551816850933027127310),(170,10551816850933027094542),(171,10551816850382935736334),(172,1085496714893525134),(173,11879456880),(179,86871888822305),(180,86871888756769),(181,517946396431958042),(183,136905506873527),(186,85768416796697),(188,139104529899677),(202,222104838832168),(208,13208413748962376736809),(210,88860217178770492046499846),(214,136901614207129),(221,1612345298024603689),(222,127006882013353),(243,118211594076249),(249,1414190210337841178),(255,136355751149787),(257,623988277582909994478114914452),(263,96768432914471),(269,129204428841126),(276,72845455256526777952116878),(283,4206118888923669282822),(284,8892172917275649982630),(288,1094478076094775450),(289,12148170866),(291,1094477526070411414),(294,1117024664420090039),(295,614090803299794646622169186336),(298,1819518574713471015),(302,9298276039463033012434),(304,8671005662968670707854),(308,75264635128894884081246356),(310,7261716728910819167369514036420638),(311,100065759387671),(319,725166959570427995),(322,542278793642921171429886263318),(324,8597025012095827361942),(330,4464512927989814886425),(331,8080606258271784059022),(332,2103172047373022330904),(340,1008892088773951521),(342,136351858475160),(343,120410080493651),(349,12765664863547799822362),(351,1414163272303001642),(352,1414163272303001626),(353,1414163272302936090),(376,117581244339748101895807014),(377,136354878382177),(378,2809918),(379,4243233078742872473638),(382,10551947470165694996494),(383,846816880043695580120248672326),(384,103367400792108542871592982),(387,220457719136328),(399,29319845682389374684241934),(401,136903627759817),(408,9150666051479267647654),(409,136355549880457),(414,1089999768120098866),(419,995414828620832910),(420,127008761258150),(422,1058466323519627465),(424,3022910),(426,55616786528941771532173456),(427,36574175471427284665614392),(428,9298240006267967348906),(437,1032515441575152628214060523546),(438,67797402372312750923445173886997069834),(445,481939041164967978),(450,123155772473377),(452,1630361895557537869),(453,3383355),(455,113813212414094),(457,15906595021),(463,9187573052624927924434),(470,1504246261309063238),(471,1504246261309063182),(472,1504246261309030414),(473,1504245711217672206),(479,936862535235256395),(485,1837530776011939919),(486,133603213631566),(488,12986944724889504055321),(489,1053962173465280654),(494,1040455773099507878),(497,29017319088589939268976656),(499,1094503917504094351),(501,8302025738900263403673),(504,1135037413930393772),(508,132505379938449),(510,3579078220201102409754),(516,856725236946700783730016108570),(530,8523364152535823220878),(536,7707625170669437038695704552898632),(537,2515318406800869481697668424515616),(538,12765583798204147130397),(539,977399330801049742),(541,111834567592453645356679218),(542,414381199000584218),(546,8486475169637500330190),(547,1058459717925560335),(553,1540279456911474758),(554,1540279456911474710),(555,1540279456911376406),(556,1540278906820018198),(557,1044962121573064870),(568,138546586230899),(573,128657558978711),(576,14698537119),(579,708172734500929640585205383199),(580,36271058496239748084465688),(584,123709622509772),(585,12618117929806504124441),(587,10551929453568162258958),(593,86441553675610017862246425),(595,1008925627905581208),(596,1094443435035156509),(597,1080990919330308294),(602,1558296054712647754),(603,1558296054712647706),(604,1558296054712582170),(605,1558295504352788506),(607,37783174879836731571675161),(608,3357586662186302021646),(621,129204227285134),(623,8701369146621527943908864100089870),(626,1837521980522823709),(628,309514329630169992153807454239),(632,37480131907821365445066780),(634,129207717552333),(637,133606435152015),(639,1094503917571219660),(643,8301958157414907936913),(644,123155504037921),(645,8264857503134874009750),(646,7969961801733878521992),(647,8855419053355559501905),(648,522480784197009458),(649,2990435),(650,12987588814957059964960),(651,1080994218401956027),(652,76170591763467142023053466),(653,4612208489316584243260),(654,7140032177226189398194071995605024),(655,12322861933837510909966),(656,240188175866973202366140203030),(657,100949106403997718168084494),(658,12765628834750780792858),(659,12765628834200420605963),(660,12322888959833724805134),(661,26599578080272879938953242),(662,8043708259925788590112),(668,1585320401323098192),(669,1585320401323098144),(670,1585320401323032608),(671,1585320401054597152),(672,299616551934913576221182001177),(673,132506654687401),(676,37783396411922196894187582),(678,842260002139545633),(679,120410819068061),(680,309519770386672096487546535967),(692,10671562897),(696,133605361377439),(698,1058466323049865370),(704,1139539913509134509),(709,32039633624114613744893967),(712,16309305499),(713,37783396483989687744757812),(715,36271648864101102147436584),(716,891425031574052344718489616454),(722,118208171581585),(723,8670956116774760267930),(726,37783101309056311812931632),(727,7708172341677700124820318760296474),(731,1116992773346967574),(737,1058470171139219629),(748,14020088496555383291949),(750,279240771163570190),(751,1139543212648317115),(752,1932087675817869326),(753,3984978655114472964138),(755,139103993348269),(756,1058458625931321514),(757,8634112174271495790751),(759,12987052816778924843040),(769,7018308004812538888719964559761467),(774,940939013525403965817992208413),(775,104576326593708772664172570),(778,12987070831177367224352),(780,9335146991469098057834),(781,136355885244595),(785,15503655095),(786,1135030266030686301),(795,132505044074641),(796,36272091640008665385730100),(797,931043344219167655751412547668),(798,921139219441970303187357958226),(799,67707446519986385519370257),(802,1139544311555875029),(807,986391685037965471),(811,7416487435122425118868),(823,136904835915959),(824,37782916774058281973399612),(835,9150688574425945243852),(836,8486511163792654278743),(841,123323051687098434535866390),(844,4612208498113751007292),(845,3539006),(853,26105430022),(854,13651153631026661179442),(855,26373865478),(856,26642300934),(857,213308745809960),(858,27179171846),(859,27447607302),(860,224853617901608),(862,8523382166934332252302),(863,3514655),(864,3547451),(865,436899747295903776),(867,133606435250331),(868,12987016787981905428497),(869,1139531116342124698),(870,12987016787981637378080),(871,12987052816778924777545),(872,3288653839),(873,72543814313632103021019278),(874,3383583),(877,136904701427881),(878,4427475311459307946008),(879,3547423),(880,623994928667391393435467890744),(881,218256548134952),(883,3187043),(884,12617998506),(885,3186983),(887,3350823),(888,3186987),(889,261232970529062918),(890,3350827),(891,234214121611264016),(893,132505044304017),(894,2744382),(895,168780672630856),(896,3088695),(897,3449143),(898,10588710351726105116694),(899,3547447),(900,101167351988383),(902,777500098112323837167787278395),(903,32989308665882),(905,1711498158918041660),(906,3187015),(907,842274846687944858),(908,4612231017210124419128),(909,378344154972897286),(910,1085496717980950733),(911,3285347),(912,4206317070399367184467),(913,222656742391880),(914,224306009833544),(915,10551929453568162258970),(917,3763487111394866839558),(918,4612122917624391122976),(920,12765561280205473407007),(921,73148646144809535443288090),(922,104576031409769848825667615),(923,3481935),(924,3514703),(925,7018312956572696246439134701535258),(926,27506272503542194532073478),(927,3187027),(928,27808651491856696322809878),(930,1040455223813529757),(931,123707340349597),(932,284755528881373903497283764246),(933,7018293144695921571928420030791706),(934,3514711),(936,111829881547431942942285874),(937,13356005721448725102666),(938,227808473316451472254693490702),(939,859166961513258265664530341919),(940,102815948292238),(941,3514715),(943,827043686533867342118183862342),(945,396364600662482975),(948,391858252256100374),(949,120408805466254),(950,10551803340134145040406),(951,111225787617547597250273360),(953,1824024375511933004),(954,225331384312137681361747558431),(955,1974392),(958,247715023680618510),(959,13208904651218371756102),(960,3449191),(961,3481959),(962,65289410557456870878118033),(964,297137346941367964621597106216),(965,12550840477),(966,1837521980254511180),(967,3416427),(968,7626800098753644282063944331755574),(969,3481963),(970,32342566113845914806902846),(972,279253966913945622),(973,7707625169460437423097580949741640),(974,4612122911575868964893),(976,623989487689330235919275655198),(977,120410080772283),(978,12684992654),(979,37783396492986989851140125),(980,396364600662540310),(981,3449203),(982,3800425643785434152982),(983,436897547735752736),(984,4612231017211466842174),(987,7626493056676983223126425174900808),(989,12618523262569463603279),(991,1080987069696835665),(992,113812742193233),(993,1040449725315334286),(996,11585118278274758623261),(997,63145794036037720617211347521329856569),(999,4612231017210392854588),(1000,32989308600346),(1001,102816753819802),(1002,109412398870107956041179215),(1003,1589839395187032124),(1005,4169401060405654708286),(1006,36574286156395326617550880),(1007,563013732344234046),(1008,3440702),(1009,3473470),(1010,34760417753075723381891134),(1011,36573880323514957748928556),(1013,623984045235574534627597467680),(1018,827016490425324027076103684110),(1021,9298240005718076661856),(1022,9150310227519171952656),(1024,623986463087249792682428973088),(1025,1008893188151312417),(1026,963870386419859479),(1030,118209782366374),(1034,8634085150470546735193),(1035,127008022913202),(1036,1117015867252736089),(1040,579423645831947342402778808346),(1043,8966158060200966676649),(1044,299615947471990261408126828616),(1048,4464503913093844582425),(1049,7261360160768925175141195976376392),(1050,1094492921246458006),(1051,9298140851200600817696),(1056,8892375605647496257672),(1062,1747465378990456861),(1068,37783101309053563839307835),(1078,9150593984536695742522),(1102,7505090787060779112545627602010162),(1105,9150427335406357004440),(1109,8855446079355061403737),(1110,9298212975317508284491),(1111,8966131047950527881366),(1120,129758144512187),(1121,599233709661082646261868773414),(1126,416),(1132,76170370064718250629636177),(1135,1135037413930401981),(1136,309521584070576447957808676896),(1138,73450545562828421784527052),(1139,12322934001327489499206),(1140,14832836817),(1141,1067469673812541582),(1142,76472823218374094898806817),(1143,65890700334513242658881558),(1144,120960977617055),(1145,133605830910135),(1146,118761685926041),(1147,9150621011627119288416),(1148,9150621011629736509529),(1149,8929282597447173218449),(1150,113813212446865),(1151,3383358),(1152,3449209),(1153,1013431426757615773),(1154,8264979067335235330075),(1155,1094503917638443206),(1156,1094503366741582007),(1158,119311441690777),(1159,65288783350142316842197135),(1160,6936818032816577216652),(1161,133605831139511),(1162,13872496542763753201752),(1163,2892063),(1164,3506238),(1165,544999332492329016),(1166,3579078221850168524829),(1167,3407934),(1168,15090940898555722252311),(1169,4464634545523806371902),(1170,1058466873409683663),(1171,4612194984014522073136),(1172,32438948806682),(1173,436899746759032864),(1174,436897547735777312),(1175,26297162157928485549760526),(1176,129207314800791),(1177,3099395317540793450536),(1178,846853145309220565352855535686),(1179,6774948801943641015287354764525582),(1181,12618090910408166268998),(1182,138548934877277),(1183,9150666051479267770566),(1184,1013428127551553686),(1185,12987192428367037726752),(1186,977397681265098894),(1187,106390084357094681826557981),(1188,4612194984016132833342),(1189,116562259992721),(1190,133603012305049),(1191,1139531115805499549),(1192,103367622153040725921095702),(1194,1035945575932575886),(1195,129205166981262),(1196,1089999768119722022),(1197,35063091916325800731099158),(1198,1094478076094898346),(1199,10738720910),(1200,842274847224807566),(1201,133603280773279),(1202,932355637073027214),(1203,126456052400270),(1204,1035941725963894943),(1205,279240771163602966),(1206,108205613165563492789141574),(1207,1013397337601654926),(1208,13355924648408021327914),(1209,1013423728900579470),(1210,123705729663121),(1211,123155906756641),(1212,1504253408134668358),(1213,93696215411453014768295958),(1214,14020088512500382261301),(1215,1135043461982617789),(1216,74962071605560355104497695),(1217,88521223381088),(1218,121504357154906),(1219,123709622419609),(1221,8634112177563386011744),(1222,114910240571529),(1223,1139513522008596634),(1224,113810192195738),(1225,3514721),(1226,3357663246472329019406),(1227,3383643),(1228,29319845736440270149992480),(1229,2842939),(1230,3416379),(1231,7464550728467797728603775821422622),(1232,827009236169709322316370542671),(1233,8486322015906839584791),(1234,1040449725382910154),(1235,1139531116141191322),(1236,136355885326525),(1237,1094477526070509718),(1238,123709286916174),(1239,1094477526070542490),(1240,1099011915513651410),(1241,3449175),(1242,5608458770086332391440),(1243,6774587279018832520536411041497158),(1244,3383639),(1245,542264284430116438528821035030),(1246,2547999),(1247,1522279352455839827),(1248,594278926599015239825683587153),(1249,127005875388566),(1250,9150593984536427307062),(1251,2892119),(1252,3416445),(1253,113811266027679),(1254,213310893555784),(1255,12617998509),(1256,120407261962393),(1257,102815075917977),(1258,64987511270063823201181838),(1259,120411020517526),(1260,111611974221965),(1262,129758144315579),(1263,113810125045910),(1264,1139547611231699122),(1265,118210050654367),(1266,1094504467595583658),(1267,120410952958111),(1268,1139534415481421978),(1269,129206643695786),(1270,9298167939323516395550),(1271,3357586677029776121870),(1273,3416411),(1274,13356357008817132494946),(1275,9150404784419448447030),(1276,1094503917571162290),(1277,108203104070562660382826534),(1278,132506654916777),(1280,100616052662414),(1281,127558852591799),(1283,15100354663),(1284,1040455773099507895),(1285,13208413754460270542886),(1286,8633787858466026315806),(1287,1657386792527667271),(1288,8265123215508995563547),(1289,118761685950647),(1290,14430150809),(1291,12618117929805699014681),(1292,102816686727321),(1293,129206173802669),(1294,132506587684985),(1295,986375740105891990),(1296,9150548930945954291766),(1297,12618009843414642122777),(1298,1053962723422486682),(1299,13892845727),(1300,103366643867802),(1301,11621863147636018077725),(1302,1035927981665894568),(1303,544992735422562360),(1304,119311374598343),(1305,234211372563513350),(1306,37783101264010418793480221),(1307,113810125070486),(1308,101167352160422),(1309,9298275992726473170974),(1310,3416435),(1311,128655344058510),(1312,990912328639144095),(1313,132505379938511),(1314,1053962723153674399),(1315,522480785270915134),(1316,846820506821127387566534443087),(1318,129205167063182),(1319,120410953302203),(1320,120960977617083),(1321,11409891470),(1322,131955220553809),(1323,92919873806478),(1324,13355960682153647882282),(1325,186372858675272),(1326,7416487435123968778406),(1327,128658296430691),(1328,14020088508102268911676),(1329,129207382008015),(1330,14765744330),(1331,1094495120471548054),(1332,136351656902713),(1333,113811803005087),(1334,120410416275615),(1335,12416532649),(1336,1035946125889749142),(1337,1139531114798792861),(1338,972895730905194646),(1339,1013428127551529110),(1340,118210788810902),(1341,1013429223841546390),(1342,1117027410178801816),(1343,8966113033551817031834),(1344,8855491084563197567006),(1345,127005875388569),(1346,123709890977992),(1347,1058469622188753101),(1348,12282405017),(1349,85770296074299),(1350,995413729243398294),(1351,114363102478495),(1352,12483739711),(1353,1013431422864801934),(1354,100615985537169),(1355,10551803340134145040398),(1356,139100771688618),(1357,103366957998188231465033759),(1358,136351858401432),(1359,109412029908202684592807978),(1360,1094495670428696791),(1361,2072672),(1362,120410952949902),(1363,118211594494102),(1364,120410617782426),(1365,968388829454237729),(1366,10551803352778528759833),(1367,75264635128894884081279129),(1368,14020088509751536082989),(1369,118761685475478),(1370,1103448435065339960),(1371,123703447691379),(1372,34155954825249060804501518),(1373,113813011087519),(1374,871585958027008451779867836448),(1375,1094498968963555482),(1376,123707608785049),(1377,1058466322915647686),(1378,86441406115155582617075737),(1379,1040433231030558870),(1380,623994324019996184319509495980),(1382,9298276025712023183453),(1383,3473467),(1384,4612194984015730008106),(1385,120411020255318),(1386,3948017612972844769342),(1387,4612122917624525439038),(1388,3357685767219580567558),(1389,127007620407462),(1390,1121520016703504534),(1391,73450877631245545411035336),(1392,26296202859679909463449614),(1393,7505387856700126030729720984199195),(1394,109412682498185),(1395,8043600154838469697559),(1396,127008761004201),(1398,123155906789409),(1399,134702725243050),(1400,240186966941153587736965496854),(1401,1032515441575152628765896966170),(1402,4243233078743140909098),(1403,1040449725517127830),(1404,12765709902292852490266),(1405,1013413832088191132),(1406,109415387251655096578826282),(1407,7140032177226632345236223594078240),(1408,65289373677479522341126288),(1409,3911061066183834943494),(1410,1139539913509396685),(1411,87421443293329),(1412,1099011914909311159),(1413,1974396),(1414,1035948325248549047),(1415,13577312604388663763017),(1416,986376289995956366),(1417,13577312604388730871887),(1418,1085494518957400233),(1419,12987052816778052313120),(1420,9298276030114432434290),(1421,11437373169657520111647),(1422,8043708259925788049435),(1423,517946946456313882),(1424,14161477815),(1425,4612122917624927993888),(1426,133605831139515),(1427,4464621029226359275576),(1428,14497276083),(1429,1589839395724034140),(1430,4612208498113751253054),(1431,5111781311527983705351631355232316),(1432,113813010128967),(1433,11811479567),(1434,86441553801710807428620317),(1435,133605831139541),(1436,828762946817433697),(1437,8486466158589753508040),(1438,118209849516210),(1439,13872496542763753201720),(1440,126458200178759),(1441,133605831123122),(1442,13208413754460270772294),(1444,15503646875),(1446,16376553698),(1447,8560329705974532849870),(1448,846820508149126327687409426454),(1449,100616522113121),(1450,71032878418060948539039944),(1451,5111761502069503500065462410526762),(1452,3579082724900241408017),(1453,8597119600882812846222),(1454,11437373169657520209951),(1455,73752592536779443454320793),(1456,1135043461982658740),(1457,1040434330542162090),(1459,8707921672962785788108),(1460,100949475365906288218857546),(1461,86441110967250403264249873),(1462,4169401058206027333664),(1463,109962371203209),(1464,1842020078430904330),(1465,1012721393541556220450100592650),(1466,134156727582907),(1467,76171182126839191989092411),(1468,3210111814629971255306),(1469,240186966941153587736965496846),(1470,477437642238148614),(1471,134156727763131),(1472,22749986822),(1473,12987016787981636984849),(1474,133603012305055),(1475,8117414157133615915156),(1476,14020520895449146466411),(1477,2072688),(1478,7932928700348474990728),(1480,9298240006267967611082),(1481,76171292834334579537576138),(1482,76171182131347190535807180),(1483,12618009843415447429145),(1484,1657454962584387664),(1485,3357699280767510208583),(1486,120960977641626),(1487,118761685926047),(1488,37783101318056363772248104),(1489,13577366650333239771216),(1490,118207567044691),(1491,12765709898993713274909),(1492,7933018773990558343304),(1493,9298140911124588765262),(1494,4206245004558790656072),(1495,1013428124397068441),(1496,139103053611165),(1497,7933045805483725889684),(1498,113652604392412726822567977),(1499,114852565094406983399596124),(1500,134156727836859),(1501,118761685827735),(1502,14497276102),(1503,8966203116541158547657),(1504,1121523315976626377),(1505,9150666051479267491982),(1506,76171477315286115515269330),(1507,1094504467595583690),(1508,1040450275608436886),(1509,972895730301067417),(1510,1139544311555596466),(1511,1121529913046040744),(1513,12618036865563303231567),(1514,130305953980587),(1515,120960977617053),(1516,61147003124512628533347499552801423432),(1517,118207567044679),(1518,1630361895557636173),(1519,1049465169229775018),(1520,86441110967250403264217105),(1521,8523382168583667310797),(1522,7464550728467797728579036809797680),(1523,8855364983771751915550),(1524,133603213525146),(1525,1139544311555645621),(1526,1099011914909573335),(1527,8043428996612623122513),(1528,225331384385924658206475542551),(1529,224308023345251),(1530,13577366650333038387277),(1531,13577366650333038239821),(1532,127008090284233),(1533,133605160050847),(1534,118761684885527),(1535,120960977158219),(1536,1094477526137757862),(1537,121510733349021),(1538,1121523315238363340),(1539,1292586425543950368),(1540,8302021208909202776206),(1541,120960977551443),(1542,1085496717980852429),(1543,136903762043084),(1544,1121523315976511686),(1545,12987070831177098764368),(1546,136903761952921),(1547,6774587282041147083083782860406815),(1548,2140056523923073073162),(1549,833266547921584281),(1550,911193692718559914615343013959),(1551,102816619479190),(1552,8523413693228484124815),(1553,1135041812513849533),(1555,9298240006267967209642),(1556,8670987648019868508330),(1557,127005942538393),(1558,133605831172279),(1559,118208238706830),(1560,120960977658043),(1561,1094478076094898330),(1562,111225787599529900205940815),(1563,118209849516213),(1564,12986944727088460570656),(1565,9298240006267967594698),(1566,1044962122311327951),(1568,120960977592525),(1570,56825896815999337094086801),(1571,1103511116020621519),(1572,127008090284239),(1574,9298240006267967594703),(1575,76473708738656327737770163),(1576,14020088512500852293692),(1578,118761685459027),(1579,1121514518809354390),(1580,12322934001327489499150),(1581,114363101986891),(1582,121510599155912),(1583,127006881923177),(1584,1121529913046376658),(1585,133605361270971),(1586,70730683825120790760251596),(1587,86441553801713007995387935),(1588,8855274878243026100282),(1589,11437499272096421175318),(1590,544759813907237043329574289551),(1591,13355924648406880313355),(1592,133605428519069),(1593,127008023109787),(1594,127008023109721),(1596,846820507706706249576388157522),(1597,1121523315976560841),(1598,986375740105891982),(1599,12618090910408166268950),(1600,12987016787981905813536),(1601,13577920662914648899632),(1602,133603280773274),(1603,133603280773277),(1604,123323420671523352985853984),(1605,129207382008013),(1606,299607785746815195682787483658),(1607,139098825392161),(1608,100616052662429),(1609,102816753746090),(1610,37783396502006285545832488),(1611,1841989291702673418),(1613,614091710584585824026916094023),(1614,61057653792546199937327158),(1615,87971601817753),(1616,10671595673),(1617,1013428126947156118),(1619,1139528365683449910),(1620,1842004685268148230),(1621,8080642292014457733263),(1622,532377691032703401500782886926),(1623,129205167079578),(1624,1094503917571096746),(1625,14020088505352482938909),(1626,14020088496554242416693),(1627,123709890822301),(1628,129206509478033),(1629,986403780672577695),(1630,102816485294234),(1631,1139531114798727325),(1632,127005875241119),(1633,4612194984015327379516),(1634,133605831155925),(1636,129205234262170),(1637,1094503917571219669),(1638,6936818032816577257612),(1639,120407194804366),(1640,124807925784691),(1641,132502292406414),(1642,127558852821161),(1643,1013412731167154318),(1644,114363102445727),(1645,990912328102273181),(1646,13651540942794041221170),(1647,1058470171877425339),(1648,129758144192587),(1649,62871485144761566481203340),(1650,6899906535768945041562),(1651,990895282853224588),(1653,73450914551754191149842636),(1654,133605831172283),(1655,1121529913046163637),(1656,127005405561001),(1657,133606434889882),(1658,86441553689108172293513230),(1659,3948017612972643303450),(1660,128655343861799),(1661,127008761233447),(1663,127008760971335),(1664,1121523865061097589),(1666,986407629500252314),(1667,1094495120403939478),(1669,1135011021960126620),(1670,846779544954421390),(1671,986402131404865678),(1672,1121496924475826326),(1673,12322906976431257542670),(1674,886401642377635721902182555727),(1675,4543774787472993510439074770550920),(1677,8302021240799134081227),(1678,1094498968963571890),(1679,127005942538390),(1680,113811735699610),(1681,12322906976431257542726),(1682,1040455773166624934),(1684,76171477315278417524351135),(1685,8043618185727237677083),(1686,129204025663563),(1687,1058460275534569614),(1688,9150404781668655423511),(1689,11437499272096421175334),(1691,8523382168583801094294),(1692,614085967264501865862002835606),(1693,120410684514446),(1694,113808983597131),(1695,8634112156672665083962),(1696,12349530278),(1697,16376553623),(1698,133602945056927),(1699,8634112154473641828406),(1700,102815008735374),(1701,106390084321065885076029457),(1703,12617969311018801094687),(1704,123155906691105),(1705,4464548962835691454496),(1706,3431468238265322127366),(1707,132506923581613),(1709,986391134678106271),(1710,1040451924875927702),(1712,118208238706845),(1713,102816753819799),(1714,1974368),(1716,102815008759950),(1719,1094501167718318230),(1720,4464548965584940433470),(1721,102815075917966),(1722,133605428519071),(1723,1135028616763613340),(1728,87971601784974),(1729,123709756268697),(1730,13356577678601401155626),(1731,37782510941183411468107802),(1733,1094503917571063974),(1734,1094503917638443174),(1735,27506272503543844001349638),(1736,123709286916241),(1737,1843312),(1738,129207784521915),(1740,134154512908402),(1741,16174710961),(1742,1139514622124392616),(1743,351289568034635782),(1744,128655344214185),(1745,13577348635934797389872),(1749,1040449725517127703),(1750,1035946675981107400),(1751,9298140884736309698590),(1753,127005674012839),(1754,136904701657257),(1756,132506655146153),(1757,1085494518957375660),(1759,8671010170414306779278),(1760,70730646931632093518160014),(1761,1058466322915647630),(1762,114363102478481),(1766,1117024664621293736),(1768,7896134288640320413774),(1769,132501755133982),(1771,9298167934925336166493),(1773,8855364996965891448886),(1775,4482848325663525781442146834940040),(1776,9298276039463032750258),(1777,13208386729564038815782),(1778,1058466322848104590),(1780,940906974040123966614305194044),(1781,9298240006267967250602),(1782,120410617364555),(1783,127005942538418),(1785,106390785351392678063595552),(1786,13208413754460270772262),(1788,62476251402708055010567876863376916520),(1789,547232368480420023590592848008),(1790,136901614297260),(1791,1139513522210095258),(1795,118761685925911),(1800,129205167005838),(1801,1121529911972405426),(1802,1135043461982658745),(1804,1094498968762245330),(1805,9298280538664613544106),(1806,1099011913835569335),(1807,1824026575072108616),(1809,1139539913039372445),(1810,1135039063265132731),(1811,1837537373954220104),(1812,1117024664487215287),(1814,1842038771873669164),(1818,114363102445583),(1819,133605428519099),(1820,8634116671821929963665),(1821,87971601793169),(1822,13577312604388730839117),(1824,1914089222441812010),(1826,299610809242095478857383075846),(1831,1751932692720738310),(1832,1121529913650503849),(1835,1751930493697449994),(1836,851283145454321821),(1838,76171477315281164491440278),(1840,65289410679054060817121425),(1842,103916131229862),(1843,12349530281),(1844,65289705903524282327285908),(1846,9298001285247925452954),(1847,3320675157441081589766),(1848,14020088509750865256508),(1851,9298140900131283918875),(1853,102815948218510),(1854,601709891971112877298493800648),(1855,100616656527502),(1857,139100906021032),(1858,9298140877039728304144),(1859,8855419025868774957083),(1861,8043744286519219970071),(1863,623976789503702350425024282656),(1865,66498483964537087903039633),(1866,103916399558813),(1867,940910601039015841510602686524),(1868,75263491412736369298186390),(1869,111829881506892948957519927),(1870,9298212975316300472413),(1872,856730678146176996341057290266),(1873,986403780672307293),(1874,34759827421229969580310534),(1875,86871888371745),(1876,119857237205085),(1877,11585118260681968443421),(1878,98967926169768),(1879,931005871798913197877985361976),(1880,931005871798895159290219675704),(1881,83569393541151),(1882,9150593986187239162008),(1883,9150666051479267893455),(1886,9298240005716868702286),(1888,1040450275608486038),(1889,74961665925842512922214550),(1892,111225787635561995961163824),(1898,13208765039629923311714),(1899,12617998487),(1901,120411020517559),(1902,100949475365906288218857486),(1903,86871619936289),(1905,76470461755878696518033545),(1907,12765561280206010277919),(1908,27808651527885493341773846),(1910,116010759012502),(1912,13892706320),(1915,118761349890134),(1916,945838393240854617),(1917,129205167120538),(1921,86867525984283)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30044d58d6312c1 0x306a0edc031147e 0x15c0ed41f5838a 0x3460d780d100ba) (w 0x67402e823d102d 0x76e068821f0446 0x2464517874d0295 0x22340ed887f08fa)) (q (w 0xa340fa829f1012 0x8f44e18def012a 0x410f8223033a 0x4a20a5c0d100ba) (w 0x4d40b341299146 0x1e5c36f815502ca 0x222444785cb0b66 0x7dc0fc86a30d3a))) (q (q (w 0x221c00081291bfa 0x20f401881d30c46 0x25402b811f1a8a 0x15544e1806f015a) (w 0x174124880d07ba 0x6bc10a80430422 0x2ad2068c0d10296 0x36844468e1d08fa)) (q (w 0x21fc40480d10546 0x270c406807b015a 0x174311828d0492 0x34600081af00ae) (w 0x4a6310866914f9 0x2b8a0a5c0f51045 0x2e2416a41db86b6 0x16cc1ad81d30992)))) (q (q (q (w 0x1c320fac5cb0ea6 0x1f3a0fcc88b083a 0x18ac34c420185be 0x8ee37e8d228417) (w 0x222a13ec5570fa9 0x363c1d642a19b16 0x1eb422c84730a6e 0x24643a687390632)) (q (w 0x134426989cc8563 0x134c1e48538858b 0xe3c0158ce285f7 0x3474445434587d2) (w 0x12ce27f8aa087d3 0x102c407847d1171 0x2022265c45708b2 0x189c44545b98132))) (q (q (w 0x10fe21f897e8c4f 0x19a665e8d9d05a9 0x672335c03f02c5 0x78c65e8e110eb2) (w 0x1aee5f4888a8ce7 0x25fa372cd6f1115 0x2d0c64286fd8d16 0x1c3612585910c3e)) (q (w 0x22223a7cef90a75 0x1e5e44788870416 0x220440bc0af14cd 0x1a8444784950952) (w 0x228e4118aed02ce 0x221c2e284bd0c41 0x1a0c53085c90c52 0x242e16f84cf1966))))) (q (q (q (q (w 0x326c4fc85550efd 0xfec56f84171686 0x22344448d9107e6 0x18a434c88869273) (w 0x2d02310c621150e 0x353c42a80d501a2 0x261c310840308a6 0x26cc451887f08d6)) (q (w 0x1c3c11680010fc2 0x223c16f883d01de 0x222441181670d42 0x242c2a940d595da) (w 0x228c0b280d51272 0x23fc3e687e10f02 0x74c387822d0002 0x1a8444782df0fa2))) (q (q (w 0x208c41e80ef02d2 0x2bb43528aed1112 0x354254888081ab 0x208c57686a1111e) (w 0x2bb206acaed0d4e 0xf1c5da44538d4e 0x261c6fc86218aa6 0x13d434084cf09da)) (q (w 0x22343cb862b18a2 0x2d4440887f0d4a 0x27cc11888550c1a 0x24043cf87cd133a) (w 0x23fc48f870f163e 0x222c22988890fc2 0x20f407781650002 0x59c350888f05be)))) (q (q (q (w 0x2d606a882315da 0x1cf206ac6a515d9 0x1df45078007003a 0x387442a80a50ec6) (w 0x114e20186290cf6 0x114c3ef85930cbd 0x1e7c3f08901080a 0x247c4f984b911fe)) (q (w 0x13b624a88f488a7 0x21a40b3845310fe 0x100c08c82e1016a 0x448f89f3174e) (w 0x2bb4350888f1046 0x281c4d8888488a7 0x1f7c2fb88870c52 0x114c1c085d506be))) (q (q (w 0x223c5d384b90806 0x23fc3cf8aed0d42 0x464000891f13e6 0x100c5bf41199046) (w 0x239443f43818c52 0x21542a98d4f09e6 0x17dc43e83cd078e 0x17541bf816517ee)) (q (w 0xc44501885488a7 0x205c43f89351a9e 0x1654442884d0e7e 0xe042298587140e) (w 0xc142ea89870fbe 0x1f844d9860906fe 0x91a182c8ff0f3e 0x353c04a88550226)))))) (q (q (q (q (q (w 0x109c5e2424788aa 0x1f7c32f88870b26 0x91c2018381165a 0x1f844d98901111a) (w 0x1c8a123c88f05c2 0xa640ca8763141e 0x18d433d8da3036e 0x22120dbc923164e)) (q (w 0x223405f81b7048e 0xb8c17088ff0f3e 0x125440b41b7911e 0x220418281b710fe) (w 0x22340b380010232 0x2bb4350888f01aa 0x208c44480b510d2 0x8b45ae88548233))) (q (q (w 0x196c2aa861f1612 0x172c59685b30c52 0x1f8c3c987e10e06 0x91e0f18886836f) (w 0x40dbc1d3036e 0x1f2c1488ba085c7 0x21545ae865d0cb6 0xc16168895d045a)) (q (w 0x21fc23c846f05c6 0x1a844478167102e 0x1c0c05a886915da 0x23fc3e6879f0fc2) (w 0xc12171c46b0002 0x1f8438181b708f2 0x447f87cd0f3e 0x23d443f41b78852)))) (q (q (q (w 0x22045d38403036e 0xb8408c846b05c6 0x354446816705b2 0x21a457686a1111e) (w 0x222448f89f3016a 0x12e208cc0011046 0x6de4f980f119c2 0x17240db8bb91101)) (q (w 0x29843428629110e 0x1a8444781190d06 0x247c05a886915da 0x208c44488ff0f9a) (w 0x38dc44041198002 0x223c08c84cf09c2 0x2d44348aed0d42 0x2bb4353883d1046))) (q (q (w 0x2d605a88688233 0x20920dbcb7710d1 0x202c42b886b097e 0x17f2170c83f1142) (w 0x18ac52342e386a2 0x17543ef43058816 0x1dfc444435189ba 0x109e5cd83ae8703)) (q (w 0x114e5e286491361 0x222a10dc2210435 0x107444544bf93ca 0x8f611e888a883b) (w 0x222a2c9c6431115 0x191c44545958c92 0x187e30f888a8c87 0x222a30ec61d1115))))) (q (q (q (q (w 0x1824328455f8abe 0x92e125888a8c8f 0x222a2b2c6090ac9 0x105c44544138826) (w 0x106e20d888a882f 0x222a211c4231115 0x182432644218842 0x1906320888a8c93)) (q (w 0x222a124c2491115 0x18242b1464d92c6 0x194655f888a8ac7 0x222a12ec25d1115) (w 0x2f1444546198c32 0x1916322888a8cb7 0x222a32ecbbf1115 0x2e14445467b920e))) (q (q (w 0x1cfe5a1888a8d07 0x222a3bfcbc71115 0x318c44547cb969a 0x2096662888a902f) (w 0x222a426cccb1115 0x2e4c44548a398e2 0x23d6677888a91cb 0x222a480c6091845)) (q (w 0x33ac445490799da 0x24e6642888a9217 0x222a4a9cb751115 0x3784445496193c2) (w 0x26265f6888a92c7 0x222a4aec95d1115 0x2f3444549ab9802 0x2786533888a93b7)))) (q (q (q (w 0x222a4f2cd071115 0x350c44549f197d6 0x280e579888a93ff 0x222a502ccb11115) (w 0x38dc4454a4b9cba 0x25364a6888a94c3 0x1b82533ce511115 0x182459746e18c12)) (q (w 0x26c64d8888a94fb 0x222a55ace7d1115 0x18244ac4abf9a52 0x244e489888a92b3) (w 0x222a565cc2d1115 0x164444548af915e 0x49e093888a8b23 0x222a56fcc871115))) (q (q (w 0x9044454ae39c32 0x2bae5fd888a8483 0x222a254c4a91115 0x26bc4454af39aea) (w 0x2c26709888a935f 0x23ea597cbcf1115 0x27e444548fb8c12 0x2d0e6c6888a93f3)) (q (w 0x1cea5a3cc331115 0xf34445473b8c12 0x10ee304843a879b 0xcf244ec6091139) (w 0xdac445433d8c12 0x230e30488c286d7 0x222a5a5cc611115 0x18243994827904e))))))) (q (q (q (q (q (q (w 0x5e60bc888a8e67 0x222a550caa11115 0x24244454a7f94fe 0x2c96592888a9213) (w 0x222a363c6c71115 0x13ec44544ff89fe 0x2d36679888a89f7 0x222a59bcb371115)) (q (w 0x47c4454835906a 0x5be0b7888a823f 0x222a2b8c5711115 0x7fc44548f391e6) (w 0xe7e1cf888a83ff 0x222a5b2cd451115 0x182402e43e787ce 0x4a6094888a80bb))) (q (q (w 0x222a259c4b31115 0x46444546098e1a 0x114e229888a8233 0xe12252c4a51cc1) (w 0x1143e1470d8202 0x221457e88809117 0x29f60008a7c95fb 0x2dd600084e119ed)) (q (w 0xc7c46087131309 0x32ec267856306b6 0x1fcc4408c311a6e 0x447f87cd029e) (w 0xfc01889e302ca 0x1ba416c80b902c6 0x21f408682d70102 0x221c05c810d13be)))) (q (q (q (w 0x118c0698192863f 0x20c132812d15f6 0x91e123831e8e27 0x24e421081dd0e25) (w 0x278c12386bb0496 0x43405c8163007e 0x4b41328092848f 0x118c04180d30882)) (q (w 0x1ffc28f88c68127 0x2202069c8a1115a 0x24c169412d829e 0x24c096824a8127) (w 0x4b42104093944a 0x24c08680b9083e 0x278c4ef82470b56 0x1452049c10d0172))) (q (q (w 0x53e47f812d8eca 0x138416f85af0585 0x2d64441424781ea 0x9fc0bf87f3063f) (w 0x91c4118d610b4a 0x24643ad88ff0f9a 0x24c434891f133a 0x13142a288828883)) (q (w 0xecc1d8835b07ae 0x11a423187f30622 0x2a9420f866b0062 0x1104440810f13ce) (w 0x222c43e89190e72 0x223c54888870172 0x107c69b44418126 0x18ac42644c5821e))))) (q (q (q (q (w 0x118c4048ec30a82 0x196a28fc88d1106 0x5ec50a88230c1a 0x265c4e486a30a3e) (w 0x1d943b388890d82 0x14ec1eb8b6d0ee2 0x24c4348a7b1106 0x57413f888b10fa)) (q (w 0x58c01f87f3111e 0x1f2228fc46308d6 0x5fc18f453b9456 0x1084119853b1046) (w 0x9fc3f9851f0806 0x223c0b1815d007e 0x222c43e809310d2 0x2b7430a888284ff))) (q (q (w 0x11ac388888d1326 0x8cc23187c90256 0x404363807f1046 0x223c262888104fe) (w 0x110405c809310d2 0x21f2095c0931522 0x1834411427f96b2 0x110620f8a24863f)) (q (w 0x2aca28fc1651ac1 0x1a745344541892a 0x1f8c2ab8e408a8b 0x444b88990b4b) (w 0x22c423a88b88b5f 0x21842f188568e23 0x2544e18e8a8e27 0x21d417b88728f93)))) (q (q (q (w 0x1c1638281568fff 0x1f02426c5891bc5 0x8cc19e47c18062 0xec0ab48ad90aa) (w 0x3d607a8034923f 0x8024f1c3091d69 0x60c534420189d6 0xbd617a8c7e9457)) (q (w 0x85253dc01d01b5 0x2a960d58223007e 0x154a56ec07d1b31 0x97c1554b599b22) (w 0x2dfe03f8d988557 0x32dc015805f019d 0x8b46cc40cf8022 0x1876201861c970b))) (q (q (w 0x2e2604a8ec11009 0x2e3e6c883fb0a9d 0x228a5c9c4f917fd 0x448c4b9b89f2) (w 0x38925d3c6bf1743 0x19e44954bb58abe 0x2d6c1f886068cf3 0xfc602183f50782)) (q (w 0x28b60cb81dd1459 0x14e20a5c14b1101 0x2413a4b5b87b6 0x5d4441400984ee) (w 0x27a447641759012 0x164403c89e484eb 0x18a45c243e987d2 0xd0418b856c91db)))))) (q (q (q (q (q (w 0x1c54205800a8683 0x1aac162400b858a 0xe144958b568e2b 0x279631287bf0002) (w 0x1b0a5c2c00116ad 0x1c624e0c92b1382 0xbd445d88b90526 0x15541a44bb9813e)) (q (w 0x2f164ab8564977f 0x1fe25e3cdd11129 0x1a8c3df47f9936a 0x18944e08b56936b) (w 0x2d5e2058b969383 0x2f0a566cacd1189 0x324c32b4bcd9842 0x3a0c0de850b065a))) (q (q (w 0x40c022807900e6 0x255c6578cc90422 0x4345e6856503c6 0x40e34e86a10d3e) (w 0x3432285c10d0cd1 0x434285820d1d06 0x3432081c1030356 0x142e08686e9041a)) (q (w 0xd6c240862511dd 0x6140208061151e 0x58c04a86050456 0x724188810d144e) (w 0x11410a857f0b0a 0x81c68b40418aca 0x2a4c097802f076a 0x2aa42668d5b0c9e)))) (q (q (q (w 0x35a45728a2711e2 0x4340b1807b0356 0x102c3b44061808a 0x25403c80611102) (w 0x4022810d02c6 0x220a020c0410622 0x13cc2a781651002 0x35a45138d3b14a2)) (q (w 0xd3c1e3830f07a6 0x1042be8cd9071e 0x10600080450aca 0x1860ce810d1979) (w 0x1040c2c1e31c22 0xf72020c87f008a 0x19d21a7c1e30aca 0xcb4354830b0c8e))) (q (q (w 0x7240de817f1462 0x1e40ce8d9b02ba 0x324c6578cbd01ae 0x1041ee8565021a) (w 0x1041a781030422 0x13843e741bd8206 0x72644788811046 0x6f40d5820d00c1)) (q (w 0x220469d8a4080c3 0x208c3e784cf09c2 0xb64172888f111a 0x36e40a741bd8002) (w 0x67440c8e110aca 0xbe466b817d02f6 0x4340af8165037a 0x1e5c446414f8002))))) (q (q (q (q (w 0xd3e00e8c8c837b 0x13ce2ac85130bb5 0x1ea2289c50b12ad 0x35a440c85db99fe) (w 0x144c2b2800110fe 0x193c67f84ca8c0b 0x176c5108799045a 0x21fc3f089b314d2)) (q (w 0x132c0c18d728997 0x144c2b280010c0a 0x3ac08887328997 0x25426545db82c6) (w 0x144c000887f0bb6 0x184020814f0a16 0x1041ee414f8206 0x6044e044cb8aca))) (q (q (w 0x74c35282e513ca 0x40868cbd0a16 0x57c51286a302ca 0x132c6a4810d00f6) (w 0x1042b28db5033a 0x184081814f030a 0x6bc5e28a088303 0x40c02080610302)) (q (w 0x186545888e8083 0x1442081c4e10575 0x102c58f80350cfa 0x172c2d241818466) (w 0xde61bc8518830b 0x132e4418d531119 0x20f2030c06110d1 0x2cb4428450b9302)))) (q (q (q (w 0x123c4a245139b5e 0x27c4bd445d88ba 0x176e2118a248a33 0x1da42148b81081d) (w 0x6401d83190f5a 0x115a207c5dd12d6 0x12e46c783a5014e 0x1d3429a83cf087a)) (q (w 0xec2302c9190eb6 0x26a46cc4427884e 0x300c08481388c9f 0x157c60684fe8caf) (w 0xc3c22184b28cd3 0x157c32e871d1312 0x197634e8e248967 0x27c42c08ae90339))) (q (q (w 0x16062af8bb503c6 0x277c03d807913f1 0x23be2af83e88cfb 0x17ba4bdc2491a21) (w 0x89410a4981938e 0x26a62af8e289313 0x26924e0c17d1c75 0x347a4e3cc4911d2)) (q (w 0x161c05d8665051a 0x6bc624845b08d6 0x3124245894488b7 0x8341e149458656) (w 0x1f2c1bb86870b82 0x3734184830b11ca 0x1a9c35286a10b52 0x157c150867b0386)))))))) (q (q (q (q (q (q (q (w 0x1a9c6f582128387 0x9c50283770776 0xdde350855f0386 0x16a61938371061d) (w 0x1a9432d84210659 0x16a45b383090d0f 0x1dfc35081c30abe 0xeec1218dbe8b53)) (q (w 0x16a4186873f16ce 0xddc0e1855f0efe 0x239635388e48b53 0x16a42dd86a1061a) (w 0x1a1c0e149e586ee 0x23920e1c9e50d42 0x16a42dd86a10612 0x834475468786ee))) (q (q (w 0x16a42dd86870386 0x194a2ddc9e506ee 0x302329c1990b42 0x1f2c2bf8653165e) (w 0xc3c0e18c0d0b76 0x16a40fd89e50d0e 0x3062af83770d42 0x70e01c80f902a5)) (q (w 0x9020fdc1ab1311 0x297c1bd43779cb2 0x21fa2d4c5ab0002 0x100c23245bb8e66) (w 0x194e2b686170622 0x2a32343c4f90aa5 0x105404444bd897a 0x2c6c00c82368113)))) (q (q (q (w 0x1c1c393849704f6 0x5b441e42378dbe 0x23720b6c8090fe6 0x14fc59186c311b2) (w 0x1fe2399c8ff0eca 0x1ccc55e88ab07c2 0x2172399c8ff0eca 0x2cac30a48ab9d1e)) (q (w 0x1d8c43f48d989aa 0x30f2472c3110656 0xc3a1a9cc4906a6 0x2a1c2484989804e) (w 0x13fa4f2c41d1542 0x27c62af89e1160a 0x13fe18784ff1791 0x36ca504c42108c5))) (q (q (w 0x135c2874a2183be 0x1d3a518c6c3125a 0x1f14287899309ae 0x220c127865f0fba) (w 0x594345813d1046 0x73c0e68a9101be 0x161c0ef819d0b3a 0x1cc3148a211686)) (q (w 0x244c31389b10486 0x11ac2c88421164a 0xe4434e8a0913c6 0x17943bf8371072a) (w 0x27c427f80c1004e 0x196a013c55f0c8a 0x4f62af8421166e 0x4f45048421073d))))) (q (q (q (q (w 0x361c4404027804e 0x2543e141cd9106 0x12e41e383be839f 0x64003872a872b) (w 0x17744b5876908e6 0x197a1cfc40b05ea 0xefe2c7856d0672 0x26c2151c2a31ccd)) (q (w 0x1c6a229c4530c86 0x12d425d801912f2 0x11e42378ad9132a 0x229a27fc0010816) (w 0xf5c3fc458f8d12 0x179600088010fd6 0x190e0008d53109d 0xb7e27582df11c1))) (q (q (w 0xb12322c0011259 0xf3c0e186899cae 0x246449686c30d7e 0xce411d472b8002) (w 0x14c60008531058a 0x894303869f0be1 0x3ac33945f1832e 0x1d3e24b87270062)) (q (w 0x413b89bd02a1 0x1dfe0008ad684ef 0x62428681cb01c5 0x1ba20e5c085092a) (w 0x11a0f0c2e903c2 0x17ba3e2ce1111f6 0x68c35a47dd922e 0x2945ae827b04aa)))) (q (q (q (w 0x9cc22c42558002 0x2b0a139c00105ee 0x234a08acde5022a 0x106418748a78aae) (w 0x23ee60184c71916 0x448c8739084d 0x1b0e00086c29227 0x2d9201ac0010069)) (q (w 0x2e40134917835e 0x5bc30c8e149233 0x9244848d990b56 0x5be2108aeb0d06) (w 0x32b2341c1011c75 0x33c034492d9dda 0x1ae1f9806300d6 0x37ea067c0011235))) (q (q (w 0xd2c651491b8a8e 0x265628681cb0026 0x2b44bd49b1815e 0x546000815092f7) (w 0x54a0aac00102a9 0x40ab41538002 0x9e6000827882af 0x177213dc00104f5)) (q (w 0x456245dd8002 0x1c66000871893e3 0x1e62504c0011645 0x441847998002) (w 0x28860008af09063 0x23fa3bac0010ee9 0x43ed48ff8002 0x1a6e000869a8fb7)))))) (q (q (q (q (q (w 0x1f8a3f0c0010fc1 0x456a47e38002 0x2a1e0008b729483 0x2daa4b5c00112d5) (w 0x43f24a8b8002 0x2a360008cf48fcb 0xbda4a4c0011291 0x452342f78002)) (q (w 0x24ae000892a948f 0x248a290c0010a41 0x43ef49238002 0x1f3e00087ce8fbf) (w 0x2bd2493c001124d 0x428d4a918002 0xff600083fc8a37 0x1b82219c0010865))) (q (q (w 0x459346e18002 0x2af60008b2c9527 0x2db2517c001145d 0x441b4ac58002) (w 0x10f6000843c906f 0x14a56ac00117c1 0x46b840538002 0x1ec600087b095af)) (q (w 0x15423d6c0010f59 0x426045518002 0x1a6600086988983 0x178a1bdc00106f5) (w 0x43ce45e38002 0x1e5600087948f3b 0x1ea24ddc0011375 0x427447a98002)))) (q (q (q (w 0x2006000880089d3 0x1faa461c0011185 0x428847eb8002 0x2ae60008ab88a23) (w 0x93a56cc00116f5 0x43aa424f8002 0x27be00089ee8eab 0x208226fc00109bd)) (q (w 0x42a448218002 0x28d60008a348a93 0x16b2158c0010561 0x41a845ad8002) (w 0xb8e00082e286a3 0xc1211dc0010475 0x46a943058002 0x1e5e000879695cb))) (q (q (w 0x722105c0010415 0x426541c98002 0x80600082008997 0x9fa1abc00106ad) (w 0x40c2427f8002 0x144e0008512830b 0x1da2382c0010e09 0x439647698002)) (q (w 0x247e000891e8e5b 0x330a07ac00101e9 0x42d24af18002 0x1ffe00087fe8b4b) (w 0x6f2389c0010e25 0x400441bd8002 0x2bd60008bb88013 0x60233cc0010cf1))))) (q (q (q (q (w 0x428c41818002 0x103e000840e8a33 0x70a302c0010c09 0x42dd41c38002) (w 0x8de00082368b77 0x22aa399c0010e65 0x417a48ab8002 0x28c60008a3085eb)) (q (w 0x26ba000c001073d 0x23b43cc439f820e 0x179c09840cf819e 0x1560bb80548263) (w 0x53a095c26b0255 0x100c3b4414f8126 0x23b63538d5082ef 0x21520d8c1970361))) (q (q (w 0x2c6e4348b05963e 0x301a4dec9bd04f5 0x45608a8497078e 0x211440e879d10a1) (w 0x2c9e1d484569647 0x131a595c8ff0ec9 0xe4447e4b2d883a 0x24dc39c8ba091fb)) (q (w 0x2cde03f8136926f 0x2d0e5498bdb1415 0x25c42d881ed0de5 0xe1c6aa41ed86c2) (w 0x10c6694971866e 0x37ac1084b6b835e 0x2dce3a68ba096db 0x924525855512d9)))) (q (q (q (w 0x2f4c314861c92db 0xd94637461d922a 0x2dee35786ec9497 0x38a5c0c7c310fd) (w 0x21fc24d80ad054a 0x2c7c01a888d10aa 0x280a5dac1650f9e 0x2ed438788cd045a)) (q (w 0x13547538edf0122 0x672501c869111e 0x2ed6121807d188a 0x106c5dcc6411b31) (w 0x21fc0578834978b 0x2ed45e2888d0a92 0x2442978d5102ca 0x2f161ea8ea71dbe))) (q (q (w 0x2f1401a8a1510fd 0x135476f8a0305b2 0x152443f4a03911e 0x8fc1348bb3111a) (w 0xa42218439033a 0x354408389110272 0x59432b88810a5e 0x3a9c76f80910616)) (q (w 0x21a47818a0284d3 0x195c440888f04d2 0x244185816505b2 0x9a61ea8ea71dbe) (w 0x181442a80d105e5 0x3ec446854908ea 0x106c5da8bb9107a 0x14bc6a8887f006a))))))) (q (q (q (q (q (q (w 0x3ec34f888f09aa 0x59432b8881107a 0x3a9c76f80910616 0xaea21ccedf142a) (w 0x178a161c2c31336 0x25418044438b96 0x7940d88a3e8c0b 0xc642f08ba08363)) (q (w 0x131605c84c483cb 0x9da2f0c56b0c25 0x347a13bc2930132 0x8cc13b4293958e) (w 0x70c58b868884ef 0xeca32bc6bf1326 0xec21d9c03b063a 0x21a21d8c7f50a1e))) (q (q (w 0x1c52344c88101f6 0xeb41d780070672 0x1ec238ac1c30962 0x11fc4e647f589aa) (w 0x1afc0e18e570e56 0x87c6a849119742 0x9a421c88889337 0x164c6cc426990d2)) (q (w 0x9646cc44398486 0x1abc394425984c6 0x1ca60cf827a84c7 0x133c31284110891) (w 0x1f0c22e8c489407 0x2b1e194830e88bb 0x2c1a5dace1f0329 0x108456e4bb98166)))) (q (q (q (w 0x2f161d584ba95bb 0x5ce3f981731045 0x85410b81c51d59 0x42413a888e9793) (w 0x2ea25e7caed083e 0x14062808c030022 0x140409c825b0405 0x594042841f1766)) (q (w 0x19dc6a88aed12ee 0x4e65768bcf0212 0x96e20f84ed02cd 0x96c276c4f917ad) (w 0x5944f38139083e 0x96e0308b1e8273 0xe12280c94b0781 0x279e28f81751772))) (q (q (w 0x2ebc0b9c1731011 0x147e4f3851f02ca 0x147c01f8165185d 0x284a4f3caab0a3f) (w 0x284e1fb8d910922 0x22c03b85950405 0x104c23180791b32 0x49c6c884910d42)) (q (w 0x279c1fb813902ca 0xb645c384628407 0x32dc58f84150116 0x21a43448d910922) (w 0xfdc09c8165107a 0x147c509885507f6 0x2632045c9e70406 0x594057850d0396))))) (q (q (q (q (w 0x72e0b68169092a 0x3b8a045c51f0116 0x221a101c50d00fe 0x2acc09b43f78476) (w 0x1e1402f830f072e 0x21405781650a1a 0xe5e0688b1a80bf 0xcbc1cb86c707ed)) (q (w 0x21f444083c70622 0x126441e81390d12 0x23a409f82d9026e 0x2140b2890d0736) (w 0x147c0458aed12ee 0xe6c09b807f08d2 0x21402f890d11d2 0x2bb44bb8165015e))) (q (q (w 0x285428f808b1aa2 0x17e28f808b12ee 0x35444bb8a151295 0x72a045c05f0a3e) (w 0x147c02f808b07e6 0x29dc1928bba80bf 0x72e2a98cb70117 0x5b46a88169092a)) (q (w 0x32dc05a439782ca 0x17c0b285530116 0x315421e439b8a3e 0x133c41e868907ef) (w 0xfee28f81391102 0xb643dc8b1f0c75 0x17240f886970d72 0x17dc314828f0522)))) (q (q (q (w 0x320c2c489151526 0x14cc447869f1112 0x1ef429a84d509a2 0x215447f83f70f3e) (w 0x20f4441868905e6 0x223409c888110d2 0xfec28f839b110a 0x67417786a88737)) (q (w 0x3c113899b19ce 0x10c0328069068e 0x123c187802b02ca 0x2bb402f83970932) (w 0x19628f839b092a 0x72a034c0430689 0x25dc0b380690922 0x147c0b2839700ca))) (q (q (w 0x281c442406580be 0x180a0e5c62b0cbe 0x3abc267888110b2 0x11ac06285531d62) (w 0x23fc3ad87bd0396 0x1a9c0b2862b1742 0x122c210825c818b 0x158406281270aa6)) (q (w 0x2024447887d0272 0x25dc0b2805f0d42 0x31628f888d00ca 0x1b94673897f13fd) (w 0x154c24584910056 0x1a840328139024e 0x5b40b3816500be 0x1ec2177c51f12ee)))))) (q (q (q (q (q (w 0x154c0a484cf0b92 0x23fc3de81cb08d6 0x223406282ef0ac6 0x5944bb86a1111e) (w 0x19402f851f0272 0x2ef41a58ba8818b 0x1a846d683091aee 0x4e40b284950aa6)) (q (w 0x526062806500be 0x36b20e5c7f51105 0x17242b18b670612 0x2234032888f0396) (w 0xbbe0a481391102 0x184c15a851b1105 0x1e3c4438557153e 0x223431588cd147a))) (q (q (w 0x1aa41138606868b 0xbbc235865f0b0e 0x17243158d5100be 0x223c44681cb068a) (w 0x21f444288ff0f7a 0x21a409c888100ca 0x24ca177c51f0292 0x684309862f0c5a)) (q (w 0xc545e588550466 0x17342e78b450622 0xc563f087810aae 0x2bc197820308c1) (w 0x2bb40b28b670612 0xc542d842039aa2 0x220a18ac55706c2 0x221c10185c91626)))) (q (q (q (w 0x22042b18589062a 0x1e3c47f879f111a 0x21f444288cd147a 0x3140a4886905de) (w 0x222409c851f00ca 0x21459b8a708407 0x24345d8802b015e 0xbbc34f82030932)) (q (w 0x5940a48aed1aa2 0x52606280650a3e 0x3140a480af0dc9 0x1fc749406580ca) (w 0x21450a8463061e 0xcbc47e80c5815e 0x28542338785061e 0x354424d80af010a))) (q (q (w 0x194352897715da 0x221a032c51f02ca 0x6740fb8a410b8a 0x100c03f813504be) (w 0x143423180e3001e 0x220404280af02ca 0x1ef20a4c87d0272 0x181c2c3865f11fe)) (q (w 0x18ac354822708d6 0x52424d888d111e 0xe741c889c7024e 0x32dc5d8830f0056) (w 0x19450a805f0272 0x12643c24149899e 0x16c4215872083ef 0x1d6c3c784b90976))))) (q (q (q (q (w 0xe842e48ba1119a 0x1b1c443837d06c2 0x21f444080eb0ace 0x80c4e18b048407) (w 0x1f463982d910d2 0xac09b813f01d6 0x112c0fb830f0292 0x2bc02f813902ca)) (q (w 0x4fe0428065142a 0x4fc6a884951329 0x2d4057851f02ca 0x1d1405a413f8a3e) (w 0x17c28f81650aa6 0x344534414980ca 0xe8410285ec83ef 0x7dc38c80c106fa))) (q (q (w 0xac353806919ce 0x223c446846b1206 0x1a9435081490922 0x4fc4bb816702da) (w 0x4e428f805f00ca 0xb9409a405f82ca 0xba46664065811e 0x25dc02f81650052)) (q (w 0x377a014cd5115da 0x6740078b8d038a 0x2bc0428065026e 0x25dc02f8165020e) (w 0x1960148d5115da 0xc3c0ce823f0111 0x2bc0428785001e 0xac4868ba9020e)))) (q (q (q (w 0x2bb46a8802900ca 0xa602f816512ee 0x3840438011196d 0x1fc04080750aa6) (w 0x2bc50a84631b22 0x1254350805f02ca 0x26c40b440658052 0xa40b2849500ca)) (q (w 0x1a626787ce80cb 0x108420a8d910aa6 0x82448d408788c6 0x32dc099834b19c6) (w 0x1ec22f82d70aa6 0x2ca416982d9010e 0x1a84447805f020e 0xa40b286a5111a))) (q (q (w 0x226032816702da 0x192434c89f9110d 0x11146c884490c52 0x1ec04483f30a8e) (w 0xb4c16c808700de 0x41c3c588891652 0x1a9444686a700be 0x5b4350888f02ca)) (q (w 0x21e014806502ce 0xb646cc8caf0f2d 0x141c673807500e6 0x240c2488b610056) (w 0x2234083878b010e 0x5b435286a70d42 0x17c0b2806502ce 0xa602f80930052))))))))) (q (q (q (q (q (q (q (q (w 0x17e233843708d1 0x65429a81ef0d09 0x325439185f70bf2 0x2b5a032c63517ea) (w 0x197c03283df0ede 0x1e7c3de8291051e 0x233447f8a2f1392 0x2ff421e406588ea)) (q (w 0x30e4488408792d6 0x22647f8765004a 0xc1a070c91112d5 0x1b7438582dd0bb2) (w 0x94c65a41358536 0x11b44ad4135826a 0x9ea09cc4070c62 0x3ac4dd413f800a))) (q (q (w 0x7be20f8b9e8293 0x9ea0fbc03b1951 0x1774383803119f2 0x1c17b42038d36) (w 0x841bd425f800a 0x8cc13d401f803e 0x1a2401a88808537 0xc1e391877885df)) (q (w 0x215c42d87e510bd 0xcbe2858882862b 0x2e842ee874d164d 0xba412043458c8a) (w 0x1eb4442434b86ee 0x2fcc1a0437790fa 0x54a1a0cd8f0d6e 0x25c43224391803e)))) (q (q (q (w 0x177400c80070d86 0x2e843a6845512d6 0x135477443978f52 0x67c13c439b8816) (w 0x24ec19b800a873b 0x2e8436186450e9a 0xcde26786c28017 0x138c1e78a5b1269)) (q (w 0x19144d9873712f2 0xe863f087e30d86 0x26cc17a8b511125 0x27e18a87e1013e) (w 0xe40a9802103c9 0x25e41e78bd31d4a 0x28c36f89b30e6e 0x1f843f186c30c8a))) (q (q (w 0xc5618c87ad0d36 0x69a1e7ca091035 0x102c43743f796f6 0x241445843fb8466) (w 0xe407b877c880f 0xa440d386ed0d5e 0x1c1c1198c6b04f6 0x26cc0a644138d36)) (q (w 0x19943808d32829b 0x29414d44158b0e 0xc644bc8c168537 0x21ea21bcc8107aa) (w 0x1116437886d1412 0x41fe8b710f19 0x88451644498016 0x22cc4d1800088c3))))) (q (q (q (q (w 0xec38d448b908e 0x10dc4bc83650a52 0x320418c8b6907aa 0x123e1ef864486cb) (w 0x1246430855110b5 0x27ba283c6df02a9 0x214c695844914f6 0x11265d0875b10ba)) (q (w 0x2943938001080d 0x21fc5d086bf0892 0x112620587a68003 0x347a285c7270e95) (w 0x11d4219450d9792 0x147e3ee8c668a37 0x10cc432453589aa 0x1624032459590be))) (q (q (w 0xf543ca45d99112 0x236c46788d50bdb 0xd52301c89f1172 0x2944b5462d8322) (w 0x18d615286228c5f 0x17ba324cbe71645 0x29442a46658fae 0x32042f7889e8d5f)) (q (w 0x6bc149850c8d73 0x24ac1d384b88527 0x25401882928a1b 0x2e8435f896b02a6) (w 0x1c0672b85308ddb 0x2b3426a865710cd 0x1afc0a9896b0a1a 0x1a2432bc8831742)))) (q (q (q (w 0x17446689f30d3e 0x7cc279470b9102 0x1a7c44781cb060a 0x3ec39a84bb06ba) (w 0x2204434888d0816 0x159c385802910fe 0x23344f9899d0bea 0x9c03c8b188397)) (q (w 0x3cc1a4832d0abe 0x3ce2af81af0c46 0x39dc30a813d10d9 0x2e844c9840701f6) (w 0x3cc32b81cb0d3e 0x23344f981cb0746 0x20a452040f38d3e 0x21e443a85ef0d9e))) (q (q (w 0x39dc61c84d50c2a 0x195a09ec40701f6 0x72c079813d0dda 0x2e844c988cd13e6) (w 0xe9c2a440f38d3e 0x2943be888315f2 0x23344f980fb10aa 0x4f6014887f111a)) (q (w 0x4f20e5c1d30fa1 0x30a4502413d81a2 0x1a7c09e888e83e7 0x1a9c44080f310d2) (w 0x294013887e81e7 0xc40e74027812a 0x50458e86ec827b 0x116c43641cf81e6)))))) (q (q (q (q (q (w 0x39dc20388791412 0x23fc3de86ed01f6 0x73e353869f039e 0x27ba1d3cc7510fd) (w 0x4f64348025027a 0x21f409e86a70001 0x4f60798567039e 0x2bda203c0f310f9)) (q (w 0xc408e8403015e 0x26941e189e306b6 0x4761958c4918ca 0x100c1e38dab0a41) (w 0x220c0e6811d09aa 0x223c07d8c4908d6 0x312433488690d4e 0x476203869f027a))) (q (q (w 0xf0c10685ff097d 0x36ea09ec2a10cf6 0xc3c0e6c41b08a6 0x30346ab813d064e) (w 0x734521413d8abe 0x4f62af8d57027a 0x223c44685351105 0x21fc34f86a710aa)) (q (w 0x47608e8869039e 0x30f4235819f0829 0x22020e6cc491a4a 0x2dac476411d823a) (w 0x3cc08e887d0282 0xc41888052839f 0x36c1ad83c1077a 0x1a24434888d0eae)))) (q (q (q (w 0x21f41fa88810816 0x2940a088ed01e6 0xa443f81cf10aa 0x8a41f84053823a) (w 0x4f4114c043044e 0x46434f83f502ca 0x3cc43e8053039e 0x14e08e814111da)) (q (w 0x1bb2079c3f50451 0x2ec149411d81f6 0xc405d892c827b 0x1aca09ec1af027a) (w 0x120c39541cf9cae 0x2fe406240898112 0xc456c40c5830e 0x18465b80c4830f))) (q (q (w 0x220c350849517f2 0x294044880910fe 0x1b7c42a8b1b0946 0x1a6c01286ed0a5a) (w 0x1a24440814110fa 0xc422e408990d2 0xe8c2b3800113de 0x117423581868003)) (q (w 0x440440c59892 0x220408e885504ee 0x604488690d12 0xc4052894510fd) (w 0x17442a89ef004a 0x21a444080890002 0x220c23a82f48003 0x223a044c02910fe))))) (q (q (q (q (w 0x29404486a10302 0xa443f805d10aa 0x1a24434888d0002 0x2945c040019102) (w 0x27bc0128031012a 0x14943a189be8113 0x29444386b70276 0x1d6c01d8039004e)) (q (w 0x21545d089ef004a 0x2204000887d01a2 0x215208ec8690d12 0x21a408e80d10112) (w 0x92414540899102 0x61e71c8d50823b 0x51401c8b7908ad 0xbec29c84d11226))) (q (q (w 0x23fc3b283d508ea 0xa443f8ba10e9a 0x223c2ad87d48453 0xe435b86a10ef6) (w 0x4ec1b084df0076 0x8a444180c1110e 0x2e84466875b0f1e 0x2204000856710fa)) (q (w 0x223402988890d12 0x8a6044802910fe 0x23940188965127d 0x26a442a80a50efa) (w 0x157c6a8888308ea 0x1a2400081410182 0xa443f888d00a6 0xf4a13bc2290112)))) (q (q (q (w 0x1df447282a18062 0x11d40688855014a 0xbd6014887f1106 0x1340258927111d) (w 0x2022026c7f30d42 0x25cc0358311142e 0x2943be8031009a 0x1d3417a80d110aa)) (q (w 0x8a413b88871742 0x464344888d1112 0x2240b2802910fe 0x60a080530002) (w 0x1361e484e70a79 0xec3b28ca90f1a 0x17741a288ff12d6 0x2266018a6480a7))) (q (q (w 0xca422f84030a21 0x5c4118c030932 0x8cc34f888f0c56 0x4532886910aa) (w 0x2941cb4229911a 0x8a413bc87f08ea 0x50402e8855065e 0x275a114c883111a)) (q (w 0x9dc48682f5815e 0xdcc02e8855065e 0x223400081410452 0x1abc1a242299106) (w 0x12cc43f847501a2 0x220c44680010452 0xbd4404422990fa 0x132c235848510fe))))))) (q (q (q (q (q (q (w 0x29544468001158a 0x21f411488891106 0xf1c07580c48453 0xcac4d284990b4e) (w 0x14aa062c3751892 0xa140758a211662 0x31443f8475014a 0x5040688855065e)) (q (w 0x8a41ba8883111a 0x1b1c68740c58002 0x8a41ba80c509f6 0x1b1c32840c58002) (w 0x108c32d42298abe 0xa1611486a104ef 0x13dc4c2806118a1 0x14bc25684cf09f2))) (q (q (w 0x100c5eb8822872f 0x1a8444786ad1d56 0x1f343d586c1072e 0x3141c587e10d36) (w 0x2154119888d0002 0x314142805d10d2 0xfbc1de40c58002 0xdd40448285864e)) (q (w 0x13f428182768113 0x2bb400088a315da 0x154a13bc0c50282 0xfbe27c8987171e) (w 0x2943b1831b0825 0x21f402e8855080f 0x220c23a88690ace 0x314446802910fe)))) (q (q (q (w 0x354405a80010112 0x22613b8141018a 0x154c3098bbf07fd 0x223c1f789870c56) (w 0xa6c35085b7033e 0x17442a80a50466 0x5943f087030f56 0x1a9c43f888d10d2)) (q (w 0x13d40a080b509f2 0x22400080c50052 0x50405a84f914c6 0x228c00080c50112) (w 0x31405a808909f2 0x14a044c0010282 0x1ae446d40c5814a 0x30744bc42778bde))) (q (q (w 0x11fc64443ef871a 0xffe0268b170e4a 0x198469981b50011 0x2ac41ff86ef1c5a) (w 0x2c2c004c2330c56 0x1f84381805d10aa 0x23fc3b287bd0f9a 0x21a4446888710fa)) (q (w 0x395a0dac5670112 0x273454b876d0072 0x11fc1f7841389e2 0x6d44448ac51902) (w 0x2c5c02e88550012 0x159400084ad0ace 0x220c443888d10d2 0x1ef43cf876510fa))))) (q (q (q (q (w 0x1ce435f88ff0f9a 0x2243f087031742 0xa4203887e8013 0x6d402e8854836b) (w 0x24014887f08ea 0x21a4446888310fa 0xf1c5f140098ace 0x11ac5348645121a)) (q (w 0x38d20dacc49039a 0x11d424b83c711ca 0x1b7c0da887f0996 0x2242b280010d36) (w 0x220c44688690012 0x2bc53441b590aa 0x215444681cd1aba 0x6d602e81b4839b))) (q (q (w 0x1741f7c69f01e5 0x6d40b28aed1aa2 0x6d604480090282 0x21544728cfb0535) (w 0x1a6c23a870700ba 0x220c0da8eb710fe 0x15940048869111a 0x2a0c09440098112)) (q (w 0x188c6d084230492 0x4a600480890002 0x25ac26780eb1659 0x11ac57b80950d86) (w 0x5520dacc49083a 0x5244b544078142 0x29420ac4750293 0x17740fb896a88b7)))) (q (q (q (w 0x7dc05086b683ef 0x11fc5ee841288bb 0x1a7c4448ac51902 0x292c22e83ff111e) (w 0x21a425683e90aaa 0x2e8435f8855110e 0x21f458b88cd0f1e 0xd12209c8ff0eca)) (q (w 0x104c43f8475014a 0x9ea1a2c87d10aa 0x137c1bd819f057a 0xe941d485830aaa) (w 0x13f429c859b04ba 0x23fc3b284cf1806 0x100c05287e10e06 0xc445d0874d1a9e))) (q (q (w 0x21a434f88a30ec6 0x2154576887d110e 0xd14014887f08ea 0x22400481410252) (w 0xe9644688830002 0x22243ed84cf1145 0x21fc5768475074a 0x2443e83450052)) (q (w 0x22444681410002 0x21fa1a2c1291106 0x223400481b508b6 0xd1409488551106) (w 0x5941f743a58002 0x4084827487df 0x2e843a68d4f0806 0x220c014887f08ea)))))) (q (q (q (q (q (w 0xe945768855111a 0x19fa13ac1410252 0x283c32c8ab1176a 0x9d444785cb00ca) (w 0xa4414783ef1112 0x1d346a78403019e 0x2e843b1879f0f9a 0x221c434800911fe)) (q (w 0x354457683450112 0x223444184750282 0xe94014887f014a 0x1a9c004c12910aa) (w 0x33e5cd811880cb 0x16da094c49513c1 0x6343f942758b72 0x3bc5568a8b1012))) (q (q (w 0x9d613a8854868b 0x6261a281891045 0x17ec1c180370439 0x1d841e586f909de) (w 0xde1488e2d0dc6 0x2d7404a846b1ded 0x100c01b8c6b0e32 0x1ab416d82dd0856)) (q (w 0x6f42e58bb71d56 0x12b411986a1111e 0x21a4004852f0002 0x215443e8887111a) (w 0x1ce447f87cd0f3e 0x1f843d587031742 0x344044869b0d82 0x21fa01bc0651112)))) (q (q (q (w 0x1c9c267862903f2 0x1840778cb30d32 0x223c2e588691046 0x1dec2ad8ad083f3) (w 0x9d44b581f7057a 0x27d210ec8550b72 0x3ac3bd84c90ab6 0x21fa13ac96b03ee)) (q (w 0x9d404a80a50252 0x223c0fc84f9043a 0x19444480370d42 0x1f3435f86c10f1e) (w 0x23fc5d0869b119a 0x21a4443887d10aa 0x2404480010ace 0x10c35e403781a2))) (q (q (w 0x21fc052820280cb 0xdc2b28233039a 0x215404488690002 0x2e6c0fc403781a2) (w 0x1a6c35f87cd0d82 0x1a9c4448ba111fe 0x221c42a80370d42 0x34400480890002)) (q (w 0x1415c877c806f 0x1bac1c181a70b6a 0x1d8414d86b309de 0x38b438182910856) (w 0x1e6455e85110f26 0x172c16d82dd0fc2 0x8cc08b862b159e 0x2d44478889037a))))) (q (q (q (q (w 0x1a9c434888d110e 0x12b42b381410d42 0x2429780890002 0x2154014887f014a) (w 0xdc06780d1006e 0x60a080010012 0x76a004c8211161 0xa345a140378806)) (q (w 0x29c47768b21033e 0x11fc2418bd8819f 0x11fc5ec41298f3e 0xf545628c81162e) (w 0x76e18882a0839b 0x282423f84830f35 0x23fc3e684d50e5a 0x7542e985b283f3))) (q (q (w 0x9d65878e26843b 0xa461c485cd0bed 0x7ac4b581cf0531 0x16c42d280230572) (w 0x94c3f087810376 0x3ac2648688839f 0x65404b86b4868b 0x8c15c81eb12d6)) (q (w 0x6ec2d885a5039e 0x25e12987e10f02 0x2b0c01889ef1101 0xe3472241bb8786) (w 0x132c49586450bee 0xc4400681bb078e 0x22242c483810ade 0x23fc3cf8885111a)))) (q (q (q (w 0x21f444187e10f02 0x1a240218de4801b 0x183c49441cf81d6 0xdd40e988810d12) (w 0x21a42df85c106b6 0x54a129cba10eb6 0xc440e78a0b0da2 0xf1c1f081bb0fe6)) (q (w 0x94c2e48da30bee 0x220c0e6887d001a 0x22242c488690ac6 0x1e7c3b28885111a) (w 0x1e045d086bf11fe 0x16ac0008b0b0fc2 0xd120ddc88f0d42 0x208c28186cb006e))) (q (q (w 0x21a4075868901de 0x23343c787e10f56 0x73e06c8854806f 0x22242c48cf90add) (w 0xc43f08781110a 0x297c443803702a6 0x6ec5d086bf111e 0xde000888d1616)) (q (w 0x100c15b8069098d 0x1eac3158a470c26 0x131a034c0eb0fc2 0x1a0426782b719ba) (w 0x6ee075862b0f62 0x117415bc2f310a9 0x1724129887d07fe 0x158c07b80690376)))))))) (q (q (q (q (q (q (w 0x1d9401b888d10d2 0x1f843d588ff0f9a 0x8cc0e740698002 0x1eac31588690c26) (w 0xc445e541cf8fc2 0x38b40d988550ae6 0x387c7138809032a 0x11d4241848510fe)) (q (w 0x1f9c330865f08d6 0x25f427384e305ba 0x18ac43487b10d02 0x1e0447f87cd0f7a) (w 0xe435b41958fc2 0x1724129887d07fe 0x54c00181cf032a 0x7e4440806912d6))) (q (q (w 0xdc31588850ac6 0x1afc47f8765111a 0x17d42d580011742 0x2a442a40699aca) (w 0x120c2eb87251c5a 0x1e7c0ca8bf508fe 0x23fc3de8b3f0b12 0x444288891246)) (q (w 0x65644680370c56 0x8c44c186210531 0xa5435688090466 0x131c2ea85d70806) (w 0x3bc1cb88230376 0x18ac43480eb0d12 0x23fc3e687bd0f3e 0x220c23587e10f56)))) (q (q (q (w 0x260c04280e28377 0x21a4440860d1046 0x1b043ad88ff0f9a 0x25ac04a8ba10d36) (w 0x3644046819c839f 0x39c2a984db001e 0x2a2c3f9818d01c6 0x3e0a9803110fa)) (q (w 0x3c5ca83e51b85 0xc440481cf072e 0x25ac0a980950186 0xa340ca88830376) (w 0x22244918b3f08d6 0x19dc442856300d2 0x1ef444680370c56 0x2e8435f88ff0f9a))) (q (q (w 0x2874456400f8002 0x223401b862b001e 0x25a034c00110d2 0x22240de8b3f0b96) (w 0x3c52f888700d2 0x23fc46687bd0f1e 0x19dc000888510d2 0x3e44680370c56)) (q (w 0xf5401bc7151901 0x7940a3840e80d3 0x25e1f5830e811b 0x30e59c8b531791) (w 0x2d4c061823d0515 0x136c73f819c8187 0xc46e082a0831b 0x2f120ddc153032b))))) (q (q (q (q (w 0x1d6c538896d0806 0x73e3f087811742 0x25ac04a841d14e1 0x8f62b08aca8463) (w 0x320423584cf1541 0xdc44a042958d9a 0x25b214cc8af0782 0x2543f087810632)) (q (w 0x11ac04342a192d6 0x21fa1a2c4d51412 0x2e9430a43838c5e 0x1b544f98765096e) (w 0xc3a1c4c4d50dae 0x9640ce438d9a5e 0x243453a830e872f 0xc94521838c874b))) (q (q (w 0xc40a9438d906a 0x2e843ad850c87cb 0x1d021f7c87d13de 0x104e26a81231a7a) (w 0x26402f838d1011 0xe361f38413012a 0x21541c6851f10fd 0x21a426a83ef01b2)) (q (w 0x2c2c6b286891102 0xe360078001111a 0x157404386e70589 0x3443f846b0906) (w 0x3c0e6851b0866 0x2204442888d10d2 0x1d9444485ab0d12 0x41c688ff0f3e)))) (q (q (q (w 0x11fc2c5400d9106 0x282457c8c810906 0x220c1fe800d09aa 0x22242d58689111a) (w 0x1d94434888113de 0xe345d0875b11fe 0xa840e7887e801b 0x20d40938b58839f)) (q (w 0x16e443f8189092a 0x14b40e78855014a 0x1a24442814110fa 0x2204012809513de) (w 0x1a845d086bf10d2 0x49e0078001001a 0xa3425d844f1525 0x20244aa894d06b6))) (q (q (w 0x221414c887f0136 0x1d6c04a86891102 0xa6443f409b9742 0x49c04d8855014a) (w 0x27bc04a8031001a 0x3c1c68889004a 0x2204000888d10d2 0x11fc5d6843c801b)) (q (w 0x20dc26a84e90906 0x26e44083fd111e 0x215420185271cad 0x11fc06c8ae3139a) (w 0x10cc43f846b0906 0x19dc34f88890a36 0x223400783fd0136 0x221c2b08689110a)))))) (q (q (q (q (q (w 0x1d6c4348881004a 0x26e000800d1742 0x10343ca83cb1b25 0xe421586b70e86) (w 0x1a2443e813b0a4a 0x944f78003110e 0x2e843ad88691102 0x2154484887e824f)) (q (w 0x1ac40485b913e2 0x368c02787f30316 0x91c2e589491046 0x22242c486a1111e) (w 0x26c44181270d4e 0x1f3435f875b0d82 0x2e8434d80310f3e 0x221c01289ef11fe))) (q (q (w 0x3c4408689001a 0x4442888d10d2 0x36422e8854801b 0x3dc34f888f07fe) (w 0x13e47f876510d2 0x1a7c22e83ff111d 0x25401c80c310aa 0x1afc027896b02a6)) (q (w 0x21a447f8ba10eca 0x3c27d8001111a 0x13e43e8883001a 0x24aa035cb2b0529) (w 0x26e47f8ac50252 0x21fa061c4750f5d 0x222452a80c300d6 0x21a4007887d009e)))) (q (q (q (w 0x13e441800d111a 0xdd46238add12a9 0x298a035c4fb1bca 0x1ac521894b0da6) (w 0x30e27d83751b86 0x34000800f009e 0x21fc1ad808c809f 0x208c27c89e50992)) (q (w 0x12b443480eb01de 0x10745538ab4824f 0x21fc15086ae8253 0x49c4b580950252) (w 0x2214007887d0d42 0x49e027800d0002 0xe8c6e1806b1359 0x4027812709f6))) (q (q (w 0x2152027c00d001e 0x524052806b9596 0x22341f4887f08ea 0x42b0800f001a) (w 0x13e44114127809e 0x4a607580ef098e 0x526434841d0462 0x3bc0468b931045)) (q (w 0xf2a046c4ad01d6 0x281c5d1861d08de 0x1adc3508889111e 0x2340a980390d4e) (w 0x52443f840f0146 0x12b4442886910fa 0x1afc47f87bd0f3e 0x25a046cba10e9a))))) (q (q (q (q (w 0x1324404836f1306 0x100c20b84f90926 0x3ac07781291046 0x1c9c03540979106) (w 0x2341f4887f012e 0x1afc3a681271106 0x13c2b088871742 0x3c434888d001a)) (q (w 0x28c27f400d8002 0x1ce43f283190602 0x3e5d0875b0e9a 0x13e25c8d2d0d09) (w 0xe43d684790e79 0x12ec0f281450076 0x2fc2035c02910fe 0x12bc5e9876908f2))) (q (q (w 0x1d3426e84d900d6 0x21fc18c8ba10eb6 0x1dcc31d408d8052 0x10f425c840506ba) (w 0x2e843ad88ff0f7a 0x25e38f87b50ef2 0x1ac3b984af17a5 0x1ce43bc809712f2)) (q (w 0xc645d0875b0e9a 0x1aa04bc02910fe 0xc64292836112f2 0x55a077c02910fe) (w 0xc4422883c30062 0xc0c1c38bd8824f 0x5262e68e3c8253 0x55c39e80051415)))) (q (q (w 0x6262278479089a 0x51405183410a51 0x1ce407787ad06c6 0x1f843c08ba10eb6) (w 0x15720c5c02910fe 0x1d6c39c80ef012e 0x6240c540979742 0xa443f8bf706c6)) (w 0x162435f88ff0f3e 0x12e421e87e10f02 0xc4cba10eb6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(4,70730425570698803507068954),(5,284757040223115862520848039968),(6,136351924355103),(7,36574249258400280969076767),(10,53198934889711963091353740),(11,4612122900030191558685),(15,58830448975883),(18,409860003831472150),(19,8671010108833265868823),(20,1761313),(22,15772123323),(26,517964540790104090),(27,3925385819705789048481302547171431579302223899),(32,8523359635189951357043),(38,12987070831176561827872),(39,7708172374925484602595248007774234),(41,309514329482560009116032688150),(42,1062186709440144928164131512334),(43,15772475575),(46,15503646835),(47,968387732626915470),(48,138550948626493),(49,1013423727491358865),(50,1040451924674601105),(51,7674777876552794341512),(52,479173073694554327207190252339709734019099),(53,57491565244302807425323400319409053722),(67,65289926773522866186215450),(68,1117021915707818015),(69,1013428677844263113),(70,2535600813079237224365342238957594),(73,14429937823),(75,168800160878673942208365983069404192301082),(77,2515318406498379772376978660384800),(78,851248505401106459),(79,569518312129322200471960215577),(84,1117024664419754081),(90,102265185861665),(96,1058472921126355058),(97,8671005665717785321586),(98,309514329482560009117576200223),(99,1504317188130594886),(100,1058472368820109454),(101,977394929264443545),(102,711617125475205175),(103,7261672155512732973785459335241831),(104,1892535),(105,6774948800129883323955737816694798),(106,136899802136609),(107,9298217461877927280794),(108,126456119107681),(109,12765664862997775466522),(110,131953543487632),(112,20106541055307373028807192243696033818),(118,123623216840921568749264910),(119,57495885442119063234187121778248376346),(121,623994626214472011642167337105),(122,4243165518152532975645),(126,9150638968851158327395),(127,282277532887434866873424109578),(129,104576695600647841765367834),(138,2620635682577669083426277507141292302430101518),(140,86871888511009),(142,100616455241842),(143,127005875200114),(145,309514329630138465305336471574),(146,579423646275164631311231213582),(147,708164574251201383277216915482),(148,7464233779847732975262145941504077),(149,9298199462871707344928),(150,15201198103802206158880),(152,1058470169796780186),(154,63140865398117378243453527212329074712),(156,37783175050991113221849110),(157,12766200861180406939674),(158,69823399006908593438580768),(159,11437229051168694591495),(164,13577312603838975025229),(165,119857236893723),(166,15533140412437671641110),(167,74961924054142260065067123),(168,1288047087694594070),(169,1288047087694594062),(170,1288047087694561294),(171,1288046537603203086),(172,1085496714893525134),(173,11879456880),(179,86871888822305),(180,86871888756769),(181,517946396431958042),(182,86871620321313),(183,968387731620356210),(185,85772108693537),(186,123155772538913),(187,116004315774998),(188,139100771557490),(192,37783175023969513712836634),(194,4612203994514123972650),(195,579425762116714405899237834785),(196,170161290346379978982668363927047515660314),(197,164715609177987672230164728987865424584730),(198,1058446529826791566),(202,8634112174271495790607),(208,13208413748962376736809),(210,88860217178770492046499846),(214,136901614207129),(216,8634112156677161967758),(218,571994494771501847447356047391),(219,76171182126839191989338268),(221,5801348572104041671359003426545690),(222,9298276037814301646908),(225,10551947481160811274251),(228,9298140883638408863804),(229,94012271190042),(230,61151627521332319459823603763085172768),(237,1053962173464240143),(240,129205167038621),(242,463918595677175822),(243,118211594076249),(246,896300930824261719805153853446),(247,120411020517535),(249,71032915316054894205812850),(250,7708211984171665776226566818062434),(251,15089792469102716248086),(252,309521584107537497796823965728),(253,132506654679182),(255,136354610241650),(256,4612231017210728374301),(257,70729022883976696117321750),(261,4612231017211802509372),(263,96768432914471),(269,132506923147430),(270,13356005718149585920045),(276,1058472920723660914),(283,71946777681972486200700469567958466566),(284,8892172917275649982630),(285,481935193277063238),(286,1053968771340230770),(288,846779545558401138),(289,12148170866),(291,940939013525403961419945697309),(292,12282388594),(293,12550824050),(294,1117024664420090039),(295,74962256262181963698995232),(297,584378731273462517918283358239),(298,6287836686234260446678971253514250),(300,115461137539186),(301,76169189527141825707958298),(302,9298276030116244635762),(303,517972787932028935),(304,8671005662968670707854),(305,21944680454),(308,41875002485992103823002917621199249441),(310,7261716728910819167369514036420638),(311,100065759387671),(313,6936868843000473018281953585455155),(314,1010270297844469834767580012637),(315,871584749913088770774127009824),(316,1396146674501730326),(317,1396146124410372118),(318,896306371617738378730550288463),(319,927794855726546961),(322,1040445326933696657),(324,8597025012095827361942),(328,111234531356220838533414989),(329,127005875159182),(331,8080606258271784059022),(333,93695994163116321102151711),(336,41875712357927068175464394646314278938),(337,16711606441),(340,1008892088773951521),(341,1116996623853338792),(342,136351858475160),(343,120410080493651),(344,255044967901613269402349912070),(347,136354877677622),(349,12765664863547799822362),(351,1414163272303001642),(352,1414163272303001626),(353,284754017687187867269845041178),(367,309521584070576445756839034909),(368,5111677307638172462085565896876110),(369,62129386946608),(375,8043618148896148742175),(376,117581244339748101895807014),(377,136354878382177),(378,120411020517529),(379,517972787932479526),(381,12986944727089064566861),(382,10551947470165694996494),(383,846816880043695580120248672326),(384,103367400792108542871592982),(386,4612231017210795745367),(387,195168951697480),(394,284757342454557254828966543391),(399,940939013525543582905609707579),(401,136903627759817),(407,74962071794728035014606963),(408,9150666051479267647654),(409,136355549880457),(411,121502545149984),(414,1053968764427460658),(418,64984374927203939310100506),(419,995414828620832910),(420,127008761258150),(421,842265499832369266),(422,1058466323519627465),(423,2454386986278150071790719528525839),(424,563013732679770189),(425,1040455773166624969),(426,55616786528941771532173456),(427,4464621029226963460152),(428,9298240006267967348906),(434,3925385790961030815536157973698498877288874015),(437,1032495794575179479080858001434),(438,67797402372312750923445173886997069834),(443,1035941169899167766),(444,623992510225406860959541330074),(445,58830449360938),(448,13208949747138566045766),(449,963800558974787610),(450,123155772473377),(452,710642567847198789508945674266),(453,3383355),(455,113813212414094),(456,86442144147048117584379915),(457,15906595021),(458,856717076402198422209696505882),(459,945857638117474418),(461,2535585955985303265378411156332566),(462,1396207697464320022),(463,842273747042017394),(464,2535583480105187805648709883576352),(466,7933054828629254676630),(467,127007485272150),(470,1504246261309063238),(471,1504246261309063182),(472,6774919089568719059797132448415758),(473,12322888955435275247623),(479,113652235457531251960594505),(486,102816619053134),(487,76167934882819243250024472),(488,12986944724889504055321),(489,1053962173465280654),(494,1040455773099507878),(497,29017319088589939268976656),(498,1288108110657085466),(500,124259512541298),(501,8302025738900263403673),(503,510060616031313097582314774554),(504,623994626214472011643241201809),(507,459389154841673734),(508,132505379938449),(509,65893319875754501448589363),(510,436899196801646618),(511,123323420671536547729367072),(515,10551785325735635435527),(516,856725236946700783730016108570),(521,4198810400709563766922617561538582),(522,66193153172863779785138198),(523,120410819158130),(525,14295916658),(528,14430134386),(529,14698569842),(530,8523364152535823220878),(531,100948663637102303665315854),(536,7707625170669437038695704552898632),(537,307045703955184262902547415072),(538,12765583798204147130397),(539,479173070185680136428511368531815778484255),(540,136903292002418),(541,111834272426527470155358258),(542,50583642456090),(543,1135043461982658749),(544,1053962723758031002),(545,4612194984015260409898),(546,5111781306087596138159009786445856),(547,1058459717925560335),(548,37783396492986990186684445),(553,9150643533480057020530),(554,1540279456911474710),(555,1540279456911376406),(556,1540278906820018198),(558,123615579906902095955222538),(560,1085493966584332461),(568,138546586230899),(573,128657558978711),(576,14698537119),(579,708172734500929640585205383199),(580,36271058496239748084465688),(581,38219726894767858523100628846864089120),(583,508960090112991264),(584,4746623644122356301449358861582367),(585,12618117929806504124441),(587,10551929453568162258958),(594,75263048690874751508447377),(595,1008925627905581208),(596,563012631691485213),(597,1080990919330308294),(602,1558296054712647754),(604,1558296054712582170),(605,1558295504352788506),(606,8154447287109207810198),(608,409845160357371918),(610,127008291610783),(613,1117015858729320480),(626,1837521980522823709),(628,37782510941182860168790047),(630,123709756686493),(637,129207314276466),(640,954876934013198478),(643,1950076232918024206),(644,123155504037921),(645,470998320466051795553780915749505871372314),(647,8855419053355559501905),(648,63779392602162),(649,623987672086694262817761796126),(650,12987588814957059964960),(651,1080994218401956027),(652,11437526309087280939033),(653,307045703955184262902547406880),(654,7140032177226189398194071995605024),(657,100949106403997718168084494),(660,12322888959833724805134),(664,117269752542751101043810383),(668,1585320401323098192),(669,37782326473739374294351901),(671,1585320401054597152),(672,1013428124061474966),(673,132506654687401),(674,139100435972153),(678,842260002139545633),(679,120410819068061),(680,37783175096029308653264927),(687,129208120270962),(689,15436898419),(690,15705333875),(692,10671562897),(696,120410952949874),(698,1058466323049865370),(704,1080993118688862322),(711,8486511197880870289497),(712,15167873138),(713,136905640812658),(714,41210733274188887150868609200074178592),(715,36271648864101102147436584),(716,891425031574052344718489616454),(722,517973337956999210),(724,1035891143395065898),(726,4612194984015663063088),(727,70730646877534465519370282),(731,1116992773346967574),(732,83566574952471),(733,8634058128876406464538),(737,1058470171139219629),(748,594249002253421479044772716577),(749,1053962723153625202),(750,17594266599438),(751,1139543212648317115),(752,111829918476949987696984103),(753,486447589735653418),(754,343041848581133682446881382027504432832544),(755,139103993348269),(756,1058458625931321514),(757,8634112174271495790751),(758,34156102471269142070222927),(759,12987052816778924843040),(760,8892384613398117712041),(769,5030631863655118179298559530901591),(770,103368729011731642826022991),(772,136354609979506),(774,940939013525403965817992208413),(778,12987070831177367224352),(780,9334998371030180708458),(781,136355885244595),(783,134155586650226),(786,1135030266030686301),(787,124258908258418),(790,4543715363933145492492729298616464),(791,391843406298734618),(794,136904701304985),(795,132505044074641),(796,36272091640008665385730100),(798,921139219441970303187357958226),(799,67707446519986385519370257),(800,136905641074802),(801,74959230424131299029811230),(802,53332220182560),(803,1135041810500321395),(804,5111761499046524597998770563842078),(806,103366643671154),(807,9150580471538992431218),(809,61484056442545548688442607980019204146),(814,1121528264383021243),(818,309521583812322030925807845408),(821,87421510402193),(823,136904835915959),(824,37782916774058281973399612),(825,129205166882958),(828,4612212999513684181024),(830,8671010159967536889970),(833,87971601817745),(835,8302021240248908120221),(836,119859249930267),(841,123323051687098434535866390),(844,563013732679901244),(845,432),(853,26105430022),(854,13651153631026661179442),(855,100061396852759),(856,26642300934),(857,213308745809960),(859,27447607302),(861,102815746965618),(863,3514655),(864,3547451),(865,53332488683552),(867,129208119681138),(868,12987016787981905428497),(869,1139531116342124698),(870,12987016787981637378080),(872,3288653839),(874,3383583),(877,136904701427881),(878,4427475311459307946008),(879,3547423),(880,76171182108771461058199608),(882,1035946125620854898),(884,12617998506),(887,3350823),(888,3186987),(889,261232970529062918),(890,3350827),(891,234214121611264016),(893,132505044304017),(894,136355885252797),(895,168780672630856),(896,17780392067639157665472765989098807306),(897,3449143),(898,16624574865262352122691598),(899,3547447),(900,101167351988383),(902,1008893738108452897),(903,32989308665882),(904,9150593986729276547159),(905,70729761325728686972256298),(907,842274846687944858),(910,1085496717980950733),(914,224306009833544),(915,10551929453568162258970),(916,1396207697397170198),(918,563003285842821152),(920,12765561280205473407007),(921,343044507239979076405511127419818387103776),(923,3481935),(924,3514703),(925,7018293144695921463842028973703194),(927,124259109585010),(931,123707340349597),(932,284755528881373903497283764246),(934,3514711),(935,86446866914381592246091807),(936,111829881547431942942285874),(937,13356005721448725102666),(938,27808651527870649867649038),(940,102815948292238),(941,3514715),(943,827043686533867342118183862342),(945,396364600662482975),(948,47834259308566),(949,120408805466254),(954,27506272499040244306853919),(955,1974392),(958,247715023680618510),(959,563003285842837578),(960,3449191),(961,3481959),(964,297137346941367964621597106216),(965,12550840477),(966,1837521980254511180),(967,3416427),(968,7626800098753644282063944331755574),(969,3481963),(970,3948067152569081397327),(974,563003285104230429),(976,623989487689330235919275655198),(977,120410080772283),(978,12684992654),(981,3449203),(982,463919145969901590),(983,436897547735752736),(984,563016481593196636),(987,7626493056676983223126425174900808),(989,12618523262569463603279),(991,1080987069696835665),(992,113812741693455),(993,1040449725315334286),(994,71032435610619940296704115),(996,69823509827029155035996183),(997,16376414322),(1001,102816753819802),(1002,109412398870107956041179215),(1005,508960090381549647),(1007,68727262249052),(1008,420),(1009,424),(1010,4243215057748501389391),(1013,76169927396920719559032864),(1018,4612231017211466883163),(1020,8264825971336050040848),(1021,9298240005718076661856),(1022,9150310227519171952656),(1023,70730646787462470421659686),(1024,76170222544830296958304288),(1025,1008893188151312417),(1026,963870386419859479),(1030,118209782366374),(1034,8634085150470546735193),(1035,120410080764018),(1036,1117015867252736089),(1042,124259378307186),(1043,8523287577596651708530),(1048,544983387359035417),(1049,7261360160768925175141195976376392),(1050,968391028141899890),(1051,1135026959375073312),(1056,8892375605647496257672),(1062,108203325485551235583762470),(1093,1040449725315408022),(1102,7505070978810781986970028349177906),(1105,120960977182834),(1107,8855491060922825105507),(1109,76170591596771825752129568),(1110,8634112154473709068347),(1120,129758144512187),(1121,70730646958599258543751206),(1126,416),(1132,37783211994024354503131168),(1135,1135037413930401981),(1136,309521584070576447957808676896),(1138,8523328116583991533599),(1139,12322934001327489499206),(1141,1067469673812541582),(1143,1058472920723677298),(1144,120960977617055),(1145,124257364795506),(1146,1121520564580032626),(1147,9150621011627119288416),(1148,9150621011629736509529),(1149,1058466322378367130),(1151,413),(1152,1135041810500395123),(1155,124259512311922),(1156,1053960524197716082),(1157,71032915275520298536501362),(1158,119311441690777),(1159,65288783350142316842197135),(1160,20106541055307373028807192243696033815),(1163,127005875232882),(1164,1058472920454783090),(1166,3579078221850168524829),(1167,10551893411576601034759),(1168,15090940898555722252311),(1169,544999334170386520),(1170,1058466873409683663),(1171,563012083009585200),(1173,53332488618016),(1175,26297162157928485549760526),(1176,129207314800791),(1177,3099395317540793450536),(1179,623994323983093688972834996238),(1180,103366643630194),(1182,138548934877277),(1185,12987192428367037726752),(1187,106390084357094681826557981),(1188,563012083009781840),(1189,116562259992721),(1190,101167351930994),(1191,1139531115805499549),(1192,103367622153040725921095702),(1193,134153036587122),(1194,1035945575932575886),(1195,129205166981262),(1196,1053968764359983142),(1198,846779546565165170),(1199,10738720910),(1200,1139547610090455154),(1201,9298276030114096889970),(1203,126456052400270),(1204,1035941725963894943),(1205,17594266632214),(1207,1013397337601654926),(1209,1013423728900579470),(1210,123705729663121),(1211,123155906756641),(1213,136901479833714),(1215,1135043461982617789),(1216,12655011423452152913952),(1217,88521223381088),(1220,1058470171474722986),(1221,8634112177563386011744),(1223,1139513522008596634),(1224,113810192195738),(1225,3514721),(1227,3383643),(1228,29319845736440270149992480),(1229,1008903634921177121),(1231,7464550728467797728603775821422622),(1232,827009236169709322316370542671),(1234,1040449725382910154),(1235,1139531116141191322),(1237,842274297670320242),(1239,842273747041992818),(1241,3449175),(1242,1121519466343170129),(1243,6774587279018832520536411041497158),(1244,3383639),(1245,66194370657973198062354454),(1246,1292563332980850710),(1248,87421711761553),(1250,9150593984536427307062),(1252,3416445),(1253,113811266027679),(1254,213310893555784),(1255,12617998509),(1256,120407261962393),(1257,102815075917977),(1258,64987511270063823201181838),(1260,111611974221965),(1261,1139534962686836850),(1262,129758144315579),(1263,113810125045910),(1264,986407080079573106),(1268,1139534415481421978),(1269,129206643695786),(1270,9298167939323516395550),(1271,409860003831472142),(1273,3416411),(1275,9150404784419448447030),(1277,108203104070562660382826534),(1278,132506654916777),(1279,16375799922),(1280,100616052662414),(1281,5111771402567208072658962749751389),(1283,15100354663),(1284,563003285842886688),(1285,13208413754460270542886),(1286,8633787858466026315806),(1288,8265123215508995563547),(1290,14430150809),(1291,12618117929805699014681),(1292,102816686727321),(1293,129206173802669),(1295,986375740105891990),(1297,12618009843414642122777),(1298,1053962723422486682),(1299,13892845727),(1300,103366643867802),(1301,9150598470542459920441),(1303,66527433523256),(1304,72543592885088743304986653),(1305,234211372563513350),(1306,4612194978516896579613),(1307,113810125070486),(1308,101167352160422),(1309,9298275992726473170974),(1311,128655344058510),(1312,481935743771099215),(1314,1053962723153674399),(1315,63779392733266),(1316,846820506821127387566534443087),(1318,129205167063182),(1319,120410953302203),(1320,120960977617083),(1321,11409891470),(1322,131955220553809),(1323,92919873806478),(1324,13355960682153647882282),(1326,7416487435123968778406),(1327,128658296430691),(1328,120960977428594),(1329,129207382008015),(1330,14765744330),(1331,1121525515335049330),(1332,136351656902713),(1333,113811803005087),(1334,120410416275615),(1335,12416532649),(1336,1035946125889749142),(1337,1139531114798792861),(1340,118210788810902),(1342,623996741465770981068261556284),(1343,8154429267762761384050),(1344,8855491084563197567006),(1346,123709890977992),(1347,123623216985036756824997898),(1348,12282405017),(1350,10551947455322220896270),(1351,114363102478495),(1352,517972787932512298),(1353,544997684231733304),(1354,100615985537169),(1356,139100771688618),(1357,103366957998188231465033759),(1358,136351858401432),(1361,2072672),(1362,127004935708817),(1364,120410617782426),(1367,75264635128894884081279129),(1369,118761685475478),(1371,123703447691379),(1372,4169428079254035374094),(1373,113813011087519),(1374,563013732679901276),(1375,76171477216193176596111474),(1376,123707608785049),(1377,1058466322915647686),(1378,508960090113040416),(1379,1040449725651321031),(1380,623994324019996184319509495980),(1381,124259512279154),(1382,9298276029017134923869),(1384,4612194984015730008106),(1385,120411020255318),(1386,10551893412126692392977),(1387,544988887400505424),(1388,29319698112917294823981070),(1389,127007620407462),(1391,103366643654770),(1392,26296202859679909463449614),(1393,1017932277471658098),(1394,544988887064903712),(1395,8043600154838469697559),(1396,127008761004201),(1397,118761685508210),(1398,123155906789409),(1399,134702725243050),(1400,563012083009683516),(1401,120960977199218),(1402,623996741243946144036853047321),(1403,1040449725517127830),(1404,12765709902292852490266),(1405,1013413832088191132),(1406,109416273159295822887477290),(1407,7140032177226632345236223594078240),(1408,65289373677479522341126288),(1409,3911061066183834943494),(1411,87421443293329),(1412,1121511768352768114),(1414,1035948325248549047),(1415,13577312604388663763017),(1416,986376289995956366),(1417,13577312604388730871887),(1418,1085494518957400233),(1419,12987052816778052313120),(1423,517946946456313882),(1424,14161477815),(1426,124259243876466),(1428,14497276083),(1431,1121520563573293170),(1433,11811479567),(1434,86441553801710807428620317),(1437,8486466158589753508040),(1438,118209849516210),(1440,126458200178759),(1443,846779546565034098),(1444,15503646875),(1445,1121520566325100658),(1446,129205166882930),(1447,8560329705974532849870),(1450,71032878418060948539039944),(1451,103367400765086945107173401),(1453,12987016787981905887309),(1454,11437373169657520209951),(1455,73752592536779443454320793),(1457,1040434330542162090),(1458,100616455315570),(1459,8707921672962785788108),(1460,100949475365906288218857546),(1462,9298240006267967193254),(1463,109962371203209),(1465,343),(1466,4612167953620597448730),(1467,76171182126839191989092411),(1470,477437642238148614),(1471,134152365236338),(1473,12987016787981636984849),(1474,623994323983093688972834766890),(1476,69823436008529866393845783),(1477,2072688),(1480,9298240006267967611082),(1482,76171182131347190535807180),(1483,12618009843415447429145),(1484,1657454962584387664),(1486,120960977641626),(1488,428),(1489,13577366650333239771216),(1491,287),(1493,9298140911124588765262),(1497,7933045805483725889684),(1499,114852565094406983399596124),(1501,118761685827735),(1504,1121523315976626377),(1505,9150666051479267491982),(1507,8265105228602035347534),(1508,101716906524814),(1510,74962256293718162515738783),(1513,12618036865563303231567),(1514,130305953980587),(1518,1630361895557636173),(1519,1049465169229775018),(1522,7464550728467797728579036809797680),(1523,8855364983771751915550),(1527,8043428996612623122513),(1537,121510733349021),(1538,1121523315238363340),(1540,8302021208909202776206),(1541,120960977551443),(1543,136903762043084),(1544,1121523315976511686),(1545,12987070831177098764368),(1546,136903761952921),(1548,2140056523923073073162),(1551,102816619479190),(1555,9298240006267967209642),(1557,127005942538393),(1560,120960977658043),(1562,111225787599529900205940815),(1563,118209849516213),(1564,12986944727088460570656),(1565,9298240006267967594698),(1568,120960977592525),(1572,127008090284239),(1574,9298240006267967594703),(1575,76473708738656327737770163),(1579,1121514518809354390),(1580,12322934001327489499150),(1581,114363101986891),(1582,121510599155912),(1583,127006881923177),(1588,8855274878243026100282),(1589,11437499272096421175318),(1590,544759813907237043329574289551),(1593,127008023109787),(1596,846820507706706249576388157522),(1597,1121523315976560841),(1598,986375740105891982),(1600,12987016787981905813536),(1601,13577920662914648899632),(1607,139098825392161),(1608,100616052662429),(1609,102816753746090),(1611,1841989291702673418),(1614,61057653792546199937327158),(1615,87971601817753),(1616,10671595673),(1619,1139528365683449910),(1621,8080642292014457733263),(1623,129205167079578),(1625,14020088505352482938909),(1627,123709890822301),(1628,129206509478033),(1630,102816485294234),(1631,1139531114798727325),(1632,127005875241119),(1636,129205234262170),(1639,120407194804366),(1640,124807925784691),(1642,127558852821161),(1643,1013412731167154318),(1644,114363102445727),(1645,990912328102273181),(1647,1058470171877425339),(1650,6899906535768945041562),(1656,127005405561001),(1663,127008760971335),(1664,1121523865061097589),(1666,986407629500252314),(1669,1135011021960126620),(1671,986402131404865678),(1673,12322906976431257542670),(1674,886401642377635721902182555727),(1677,8302021240799134081227),(1680,113811735699610),(1681,12322906976431257542726),(1682,1040455773166624934),(1688,9150404781668655423511),(1689,11437499272096421175334),(1691,8523382168583801094294),(1692,614085967264501865862002835606),(1693,120410684514446),(1694,113808983597131),(1695,8634112156672665083962),(1696,12349530278),(1699,8634112154473641828406),(1701,106390084321065885076029457),(1703,12617969311018801094687),(1704,123155906691105),(1707,132506923581613),(1709,986391134678106271),(1728,87971601784974),(1729,123709756268697),(1730,13356577678601401155626),(1735,27506272503543844001349638),(1738,129207784521915),(1740,134154512908402),(1741,16174710961),(1743,351289568034635782),(1754,136904701657257),(1756,132506655146153),(1760,70730646931632093518160014),(1761,1058466322915647630),(1762,114363102478481),(1769,132501755133982),(1771,9298167934925336166493),(1773,8855364996965891448886),(1777,13208386729564038815782),(1778,1058466322848104590),(1780,940906974040123966614305194044),(1782,120410617364555),(1783,127005942538418),(1785,106390785351392678063595552),(1786,13208413754460270772262),(1791,1139513522210095258),(1795,118761685925911),(1805,9298280538664613544106),(1809,1139539913039372445),(1810,1135039063265132731),(1811,1837537373954220104),(1812,1117024664487215287),(1821,87971601793169),(1831,1751932692720738310),(1835,1751930493697449994),(1842,103916131229862),(1844,65289705903524282327285908),(1846,9298001285247925452954),(1847,3320675157441081589766),(1848,14020088509750865256508),(1853,102815948218510),(1855,100616656527502),(1858,9298140877039728304144),(1859,8855419025868774957083),(1861,8043744286519219970071),(1866,103916399558813),(1867,940910601039015841510602686524),(1868,75263491412736369298186390),(1869,111829881506892948957519927),(1870,9298212975316300472413),(1872,856730678146176996341057290266),(1873,986403780672307293),(1876,119857237205085),(1881,83569393541151),(1883,9150666051479267893455),(1886,9298240005716868702286),(1892,111225787635561995961163824),(1898,13208765039629923311714),(1899,12617998487),(1901,120411020517559),(1902,100949475365906288218857486),(1907,12765561280206010277919),(1912,13892706320),(1917,129205167120538),(1921,86867525984283)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457769 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247c01c86b70d25 0x73e3a686bf02ae 0x100c34380c70985 0x13e422b845908d6) (w 0x130c23587ba818f 0x7941e3835b0d0e 0xc6406381450a52 0x1ce4014887f02ca)) (q (w 0x31e27c8ba10e9a 0xbec5e9818b00d5 0xa443f8475001e 0x1d6c3a688ff0eca) (w 0xbcc441406b9742 0x62e1ca8ad6828b 0x223c3db85891715 0x10140c584d509a6))) (q (q (w 0x353c0188311062e 0x2940a6877d0ec6 0x1ac43e814510aa 0x1f843de874d0eb6) (w 0x220434488ff1742 0x220c23a8001110a 0x34014887f111a 0x11d43b182b680d7)) (q (w 0x2d0443f888d1106 0x62e00680010052 0xa6c0cf8043052d 0x21fc0a08d5110d2) (w 0x340a288550052 0x221a118c3110002 0x1edc4928b5b0292 0x248c447842d0a06)))) (q (q (q (w 0x1bec44485d90b12 0xc5c6a784030462 0x1ef43a687030622 0x1f843b187650f3e) (w 0x221405a88ff1742 0x220c23a81411aa2 0x1ac014887f111a 0x340c5814510aa)) (q (w 0x2340c4406b8002 0x22241c08589012e 0x3c3f086a70f02 0x223443f88810d12) (w 0x2d0443e806b110a 0x3e000800d0052 0x21f400780c71109 0x50400680b50002))) (q (q (w 0x2e64129400f80d6 0x2cec18283c714be 0x281c1f58889111e 0x124c40486a70d42) (w 0x36c20584cf06b6 0x21fc0b2856305de 0x3c0358885111a 0x23fc3cf86891102)) (q (w 0xa45d0875b0e9a 0x972046c001001a 0x49c20183810aaa 0x133c2a38505087a) (w 0x1e045d086bf111a 0x25458040978fc2 0xf1c641804b02ae 0x2d5424e80910aa6))))) (q (q (q (q (w 0x1fcc350809707d6 0x2d443f816502da 0x23fc3cf800f0282 0x1a9c0148ba10d7e) (w 0x22040358689011a 0x972025c001001a 0xe042a98555104a 0x12e42018127099e)) (q (w 0xfcc6e2835b0976 0x21fc0b2804b0d42 0x2e843ad86bf001e 0x1a9c01487e10f02) (w 0x1ac344888d011a 0x12e000800d1102 0x2e8c2e580510bf1 0x1463f986a1111e))) (q (q (w 0xcd4202835f07c5 0x133c65b843d0972 0x2465d0875b0a5e 0x11ac49186290f95) (w 0x223c5d180910aa6 0x14402486a107e6 0x16240258561110e 0x1e7c04686a71112)) (q (w 0x594440868911fe 0x2d4446802910fe 0x44428141001a 0x12600783a300d6) (w 0x221c19e82b515a1 0x31340de862b14be 0x223c444888d0ac6 0x13e435386a11146)))) (q (q (q (w 0x21a4035800f0092 0x40a0800d016a 0x32007c6a3001b 0x1cb443d40498d3a) (w 0x31a4435404b90de 0x1ae01d840680a3 0x1b92046c29f186d 0x2e4426440918176)) (q (w 0x2d63c68314812f 0x2ee2448c9703ed 0x143a063c1b307ed 0x2042093c53f0c2a) (w 0x11ac24d8ae7079e 0x119c2088ac68293 0x31c13d418988c6 0x64002823318d6))) (q (q (w 0x31e1e38644800b 0x23942ee87c10c89 0x2b9c17e88068317 0x31243e1849b0062) (w 0x254052809910fe 0x3124246842483ef 0x67c62f8a2e8463 0x1ec03c862684a7)) (q (w 0xa5618882fe84bb 0x156214bc4950b71 0x2b9c2834299860e 0x2b6429f80fb0ee2) (w 0xad6270853a81f7 0x2b0c40180751cd1 0xc9c1a682850aea 0xdd40b28c030212)))))) (q (q (q (q (q (w 0x1ec07342859262 0x9e4116828d0c4e 0xd24008819f04f6 0x157c1b9890b061e) (w 0x9e62018ea281cf 0x194c12b858d1465 0x1eac3c082c10c26 0x25434d86c10fc2)) (q (w 0x24ac1ed8430856f 0x16d41ad84c9099e 0x23343c788ff0f9a 0x95434c42c18b96) (w 0xb0415e82b903aa 0x105407b87e10e06 0x3ac05289bb08e6 0x22cc1a288d083ab))) (q (q (w 0x68456686c284ab 0xadc359846b0292 0x75c3098e5704ae 0x8cc0b5855703d6) (w 0x1f843d58781163e 0x5264b580990142 0x389c64086c90079 0xf635886b70d8a)) (q (w 0x282a0ebc47f1065 0x2840d185dd000e 0x24aa15bc7e10f02 0x123a094c3db0252) (w 0x2ccc13d42b98906 0xb163f087030bba 0x45620184cf0229 0x378c364833b09c9)))) (q (q (q (w 0x367c35b8e6f0ffe 0x1d942568a3f033e 0x7c3f0878111fe 0x177412f80311a7e) (w 0x7e1d1887310ea 0x29405082630641 0x23fc3cf812884c7 0x54c0108c588253)) (q (w 0x2eec1d240218072 0xe61878325121a 0xbbe0538b7d1d35 0xe9a17dc46b066d) (w 0x2e844c986c30bde 0x7e631581f885fb 0x21da181c40b0efd 0x21bc3f8887b1a96))) (q (q (w 0x212c6a58850860f 0x26da18ac8430fda 0x11b41ea8c810632 0x11d4562431788e6) (w 0x146028804a8643 0x190a16fc47505bd 0x27b4495432797ce 0x2b1446e433597ce)) (q (w 0x2eac5668475024e 0x4a44e6412784ee 0x4a615c843308fe 0x9de44f8bab0bdd) (w 0xe8219bc5a3061d 0xe64547433b9412 0xd061ba85bf172a 0xd262358c4911f1))))) (q (q (q (q (w 0x32ca191c3230461 0x21fa1a6c5cb09d6 0x22ea1aec3d107d2 0x2f1a1c3c81b16ae) (w 0xdea1c6c7eb0bca 0x1eac30b84031bda 0x292440543958fc2 0xd2440c4399972e)) (q (w 0x34cc2f086608693 0x21fa1d0c2330c56 0xc44af43a58052 0xe9e1d281650a52) (w 0x46e090811b0e1d 0x157a090c47715e9 0x21fa1e5c5551d36 0xc4412943cf8576))) (q (q (w 0xd5c1d2809a84a7 0xf8e006883c86af 0xdd42df868d14c9 0x8644e543e78ac6) (w 0x16242e085c90bf2 0x5ec04a85b687d7 0x3ac0a58a2713be 0x1e7c1f581d302d6)) (q (w 0x221444482330716 0x158c1f1826b10d2 0x5ec51343e787ce 0xf9e1f3888c87d7) (w 0x2da44a8834f1db9 0x2c4c1d2828f03e2 0xd5c3cf87390e9a 0x2e842c4809b05c6)))) (q (q (q (w 0x222452a887d0716 0x16ac43488851106 0x1a7c44683e70cee 0xb8e0b28a26851f) (w 0x10cc43f846b15d5 0x221451381650a36 0x4a43c082f0869f 0x2222094c5890fc2)) (q (w 0x19dc4468883069e 0x21f2147c3e3051e 0x220c4448a550136 0x19dc14785ab110a) (w 0x2e8439c83a68137 0x220c52a887d05e3 0x2c1c386434f910a 0x26a1abc0ab02ba))) (q (q (w 0x22341f1828f069e 0xa3e354809b8d3e 0x2e41b888350071 0xf1c43f8809151e) (w 0x1cb40fc8475090a 0x16ac2408881106e 0xa3c2fa83e3111e 0x287a01cc09b1106)) (q (w 0x208c4408a690156 0x16ac10081f90742 0x220c442828f0bea 0x1a6c38388ff0f7a) (w 0x26c44787e10f56 0x8061f1826b10d2 0xcea147c0b90dc9 0xcee43f8b4108ea))))))) (q (q (q (q (q (q (w 0x220c1f18201051e 0xe443e809b111e 0xf5c58387f28073 0x1eb4178809504de) (w 0x5941358a2710fa 0x11d41f18885074a 0xe1201cc039074a 0x5941ab409b993e)) (q (w 0xe601c88828403 0x370c1ba86010b7d 0xe4446428f808a 0x85a178c6a10073) (w 0x2bac43f434f833e 0x5fc64f880908fa 0x72c027435788d6 0x1f34440814b09c2))) (q (q (w 0x208c5d0875b11fe 0x21fc05c89e0809f 0x13c6c1880908fa 0xe84235835700c2) (w 0x1c1c47f87bd1526 0x21a43f087ab0d36 0x18402741cb911e 0x29a45158d83193e)) (q (w 0x21a4442888f0396 0x222413583e30072 0x223401c86a705e2 0x72e243883c8073) (w 0x3402178c69d0071 0x100c2b985110b0e 0x25423384630622 0x1e0434d870704f6)))) (q (q (q (w 0x1a240b543a18fc2 0xbc45b681d3189a 0x1c1c699819f0ac6 0x19e458943a78d36) (w 0x15ac1d3887d14aa 0x118c20185110c2e 0x25404c88090936 0x2d746998c6b10fe)) (q (w 0x1c1c47f879f0466 0xe43f087ab0d36 0xbc44478889110a 0x94223896a874f) (w 0x126c40440258bba 0x9413880990742 0x1b7c11981cb10fe 0x20f444280390d36))) (q (q (w 0x11741b64025851a 0x3204010872d09c6 0x9c643e8a55009a 0x223c41e83a7004a) (w 0x16ac44288831112 0x1b7c47f876505e2 0x21a45d087390d36 0x208c0be87f2804b)) (q (w 0x22043068d4b06db 0x220c444888f144e 0x158c17883410743 0x23fc3e68765004a) (w 0x2e843ad869b0d82 0x7bc43f43a790d2 0x1cb42358881062e 0x223c43e8a55158a))))) (q (q (q (q (w 0x1d9444288831112 0xf9e5d0873911fe 0x9417885ab074e 0x22047818180804b) (w 0x302a1d3c88f074a 0x2941ad87691722 0x220c444883d11ce 0x21f418c8ba10e72)) (q (w 0x21a41d283a7189a 0x942b182f1110a 0xfde08089c087e7 0x288c0188d811011) (w 0x2e8439c874d1dba 0x2224513887d1682 0xfcc203c8851106 0x941d2802902ca))) (q (q (w 0x22040bf831e804b 0x223c4348341144e 0xe43528024863f 0xd063528038804b) (w 0x2204344834510fd 0x20f444180c30396 0x1ce4138869b0dbe 0x1a6c5d087650dbe)) (q (w 0x2224447883d11fe 0xbc42d588851106 0xcd442240c3804a 0x30e061886884e3) (w 0x15d426480310229 0x30a08ac3751bca 0x43c6f240c38682 0x16ac1f38341808a)))) (q (q (q (w 0xdb21f9c0c305e2 0x22045138d4b0952 0x21a44418889111e 0x1d94061802505e2) (w 0x16ac1f383f311fe 0x2202061c0c305e2 0xdb64478a550e5a 0x30a027c04f111d)) (q (w 0x982061c0390d4a 0x289c0148d510086 0xd6c4aa426182ca 0x220c41e84d50e62) (w 0x21a45d0875b0052 0x223c6a880431102 0x289c061826105e2 0x73a130c0c302ca))) (q (q (w 0x20f476e80a50286 0x2e8439c88831112 0x12b41d2887d0632 0xec15841cf910a) (w 0x222441e8edd014a 0x2e8439c83a51106 0x21f40e788810077 0x9840618025110a)) (q (w 0x5d401f8b10804b 0x73e0b289d10a12 0xa40b284070049 0xe435280c3074a) (w 0x22043448344804b 0x220c1cd88808187 0xd6c2e4867084c3 0x982158c5c70b82)))))) (q (q (q (q (q (w 0x1d22130c83d014a 0xfac404826f08ee 0x1a8c01242f19046 0x31444740258072) (w 0xe6441887d107a 0x14cc23981b30269 0x1d8c14d8b5d0272 0xe94441883d014a)) (q (w 0x23fc3e68977017e 0x316119869b0e0e 0x1a2444784d507dd 0x4e6441883d1102) (w 0x2c1c49e827f0fe5 0x120441e427f943e 0xd061a0883c8737 0xf9e41e80b91115))) (q (q (w 0x220c44084750015 0x942b383ef911a 0x2241a0887f0746 0x9404483e7004a) (w 0x94044883c8683 0x101e650880887e7 0x2474242840d9046 0x295443e8881158a)) (q (w 0x103e44688831112 0xd0443483f3098a 0xc8443e4411804a 0xc8644688831112) (w 0x10441a0841590fe 0xfcc350812a8683 0xbba208c341004a 0xf641d7888106c6)))) (q (q (q (w 0x5743f98031021e 0x60c04a897512de 0xc4237842685df 0x25bc440814d07b2) (w 0x15a405589d10fe6 0x60c513887d05de 0x20c439c87ab1012 0x159c2d58ba10fc2)) (q (w 0x2224446823310fe 0x941f9886905df 0x298a1a0c4110682 0x32844114285850a) (w 0x20c456b88090236 0x22344418a2714aa 0x21a411983a502ca 0x921b1c34107e6))) (q (q (w 0xfcc1a0802905de 0x9ba177c86906c6 0x1f1c3838c6b1942 0x21fc31584750cc6) (w 0x9ac34f812b111e 0xd046508a688683 0x21fa1a0c88d04d6 0x1a7c095888f05be)) (q (w 0x223444183411046 0xfcc43482ef004a 0x804341850885bf 0x15a40ba434182ca) (w 0xd061a08363870a 0xbba16fc3f305be 0x295216fc2df0d4e 0x2204754891d05fa))))) (q (q (q (q (w 0x2044ed42ef9046 0x2f340d5819d08a6 0x24642af869f0bce 0xb7c0128089107a) (w 0x58c10681f285fb 0x19f422983dd00f6 0x246436381ff033a 0x7ce2af8d571b72)) (q (w 0x7cc35481ff0181 0x20f417e80c18abe 0x22616f80250112 0x22020f9c46b0d85) (w 0xb7e01288690796 0x1eac30983fb148d 0x1a7404442fd8fc2 0x1d9464088828797))) (q (q (w 0x153c1708a0311fe 0x2bc03788890172 0x303c18781890c96 0x2be62680291782) (w 0xe61e5803910d1 0xeb41888c1111f5 0x3ac03089c10f7e 0x8cc0b5887d057e)) (q (w 0x74c626803910d2 0xf2c01286a3184e 0x1ce434d86c110fe 0xc3a01cc0891742) (w 0x4444182d904d2 0x23c60a80e9057e 0x2bb443e8233054e 0x73c4348d5112ee)))) (q (q (q (w 0x1a6c360803902ca 0x16fc1ad81d3189a 0x17cc6da819d015e 0x2241e586a3184e) (w 0x30ea008c26b004a 0xf2c008871d06e6 0x185c07582ae8023 0x1f843d5823302d6)) (q (w 0x19d42bb845e8073 0x185c14686290806 0x15541198c6b0c26 0x1f843d5869b0e0e) (w 0x2540088869011f 0x940448c0f0312 0x74c01c8868815f 0xe205cc3750b8a))) (q (q (w 0xe62aa81d30b7a 0x1144018834f04f5 0x220c44488e718b2 0x21f401c85c506b6) (w 0x1c1c43482330c2e 0x1eac5d087390d36 0x442aa80b90fc2 0xa1457640b990fe)) (q (w 0x17cc05780b88313 0x2be04486a30796 0x442e2803910d1 0x2bc1c980af06e6) (w 0x21ec181886e8023 0x1b7c0e5403990e2 0x1d941e583a10d36 0x1a6c36088ff0f9a)))))))) (q (q (q (q (q (q (q (w 0xe9a057cba10eb6 0xf2c0578165144e 0xf1402184008173 0x19d42cf8577077a) (w 0x30540d682fd0c52 0x2e5c2df88070aaa 0x21bc01c840b06b6 0x2e843a680b910e2)) (q (w 0x21fc1e585f30022 0xe60448025180a 0x21c205cc261111d 0xdb4441405180a2) (w 0x303c703808e8397 0x8cc2aa86170806 0x21fa047c7e10f56 0x1eac012808f05be))) (q (q (w 0xf2c56480890fc2 0xe41e5801100a2 0xe9416f8b6680a3 0x17cc00887e10f56) (w 0xe601c80510796 0x20f444180c3111d 0x1461e580af10fe 0x126c01883c701f5)) (q (w 0xc8c4d2888308d6 0x224012826b1892 0x440288868811f 0x1894161888080a3) (w 0x32c1f580eb00c2 0x7143238675094e 0x15ec10a822b01ba 0x27ac2df81d30aee)))) (q (q (q (w 0xc8c5478abb1972 0xdc4186804511d6 0x144022832310fe 0x441e5808910d2) (w 0xe12028c0250072 0x1446a8850907d6 0x72a01cc0391972 0xf2c1d340518796)) (q (w 0x52c5cb8406815f 0x223c44081810816 0x2e843a680cb9106 0x21a405783a501f7) (w 0x441e5803900a2 0x4ac065887e8023 0x22435180108073 0x5c08488228023))) (q (q (w 0x223c1cd8233022a 0x21fc1e588691106 0x941ba85e9180a 0x4600881df0112) (w 0x4ac1b8808f1079 0xf2c0448025180a 0xbc200bc8690022 0x21fc05c840b056a)) (q (w 0x220411984d5002e 0x9ac4348883111e 0x1d7a008c0110796 0x5e39787250672) (w 0x1a6c36f802108b9 0xa62047cba10e72 0x100c43f861708e6 0x20f408284c703de))))) (q (q (q (q (w 0x133c2738017011e 0x11ac21787390f56 0x2e843f0892b1046 0x21f452a8a35158a) (w 0x16ac441888f1112 0x21a411984ad0ace 0x14401283cb0022 0x4604486a30022)) (q (w 0x4401281cf0311 0x4d43778e26802f 0xc6c18981b3034e 0x31405f829b16ba) (w 0xe940e78977107a 0x1f34119888f1106 0x304c34d870711fe 0x21f452a88ff0eca))) (q (q (w 0x159c4348883111e 0xe941e580890caa 0x1a8c00b80250022 0x10c10940178112) (w 0x21a407d80ae80a3 0x5c00883a50796 0x2d2a008c0890d4a 0xf8477840178836)) (q (w 0x222444081230826 0xc3a057c883111e 0x299c00b8b2f0b86 0x22400bc55f18f6) (w 0x21fa05cc0250022 0x48c44088ef00a6 0x220c447887d14aa 0x20f401380b910d2)))) (q (q (q (w 0x9400880890d3a 0x11dc63e880880a7 0x2b1427d887f1046 0x21f40e5812b146a) (w 0x1a74441888f1112 0x14c00880250112 0x14e04486a50172 0x8a407386c7012d)) (q (w 0x35440b2855f0d3a 0x1c1c41e802712ee 0x4401480170d36 0x25e0448053004a) (w 0x2be43ed84731b1d 0x1a2426a8ee7123e 0x1b7c3ad80971102 0x220c444869b1742))) (q (q (w 0x1a744478869074a 0x224029801710fa 0x44012883d004e 0x5740558508802f) (w 0x5c36380279c76 0x14c0b28011004a 0x22435180890d4a 0x29400f87268023)) (q (w 0x1b7c43b88711076 0x5e43f80110d36 0x80a00fc49b05e9 0x7c404839b0132) (w 0xf8c00888690466 0xf8a00bc017003f 0x6cc35940258d3a 0xa6c5ae8e4f0c66)))))) (q (q (q (q (q (w 0x297c456821d0e4e 0x9ac447839b110e 0x1e3c34d87070dbe 0x211a029c233119a) (w 0x29c13d81a30406 0x5c119802500a6 0x1a6c383801f10fe 0x9d464040178022)) (q (w 0x20f444385cb011e 0x220c447888910fa 0x23fc3cf8765110a 0x5c4348025003f) (w 0x10c69e40178022 0x21ec183804b0ea6 0x21d443b88710d3a 0x1e3c47f87651a7e))) (q (q (w 0x5c1f18011119a 0x221c0a4843a8097 0x221444188890d12 0x443f087ab04d6) (w 0x9402580170466 0x9409c404b907a 0x5e00b804b10d2 0xa6c5ae81b30db9)) (q (w 0x8cc1d2869b0e0e 0x18ac10e8633107a 0x155c30988cd0f1e 0x12e11987e10f56) (w 0x2fc0258025111d 0x221c442886912ee 0x151200bc011002e 0x2546358dc10166)))) (q (q (q (w 0xf4c0b580eb13be 0x114240896903a6 0x4434d870704d6 0x133c20188f0804b) (w 0x295452f892b0c2e 0x12e3f087ab1106 0x235444c81cd1191 0x1e7c3b288bf11a6)) (q (w 0x94025405391fe 0x4400b88690466 0x12c34e840e8097 0x964348017004a) (w 0x12e075810504b5 0x277c51f80950e51 0x9e2044c011008a 0x1d4c640861706b6))) (q (q (w 0x222443e888714be 0x23fc3b28883111e 0x23343c787e10f56 0x1a6c383804b0112) (w 0x21a411980170022 0x6c44b44089804a 0x5c008826b008a 0x9601280890396)) (q (w 0x10ea044c1651489 0x8cc01487e10f56 0x5944348a270112 0x5e0088017004a) (w 0x229c46540258d42 0x223c55b88ac812f 0x5c008826b004a 0x9f4443401790d2))))) (q (q (q (q (w 0x223c444887d1102 0xfbc43f4025910a 0xe8c1cd80a79d6e 0x11ac0f740b38ace) (w 0xc8420786cd10fe 0x222444180b310fa 0x1a8441e88ff0eca 0x21a400b85650002)) (q (w 0x10c28a40b38022 0x2e6624823108d6 0x29424b80050e4d 0x1a7405940058536) (w 0x22041cd80888167 0x3284411811b01ea 0x223441e88311012 0x21a411980110002))) (q (q (w 0x5c059869d074a 0x59404d85088113 0xd0c713409b807e 0x1b34640802108ba) (w 0x220c05c887d1626 0x1b7c47f879f0eca 0x22245d087390d36 0x1443f8bc10d4a)) (q (w 0x221c41e85cb001a 0x159c2b2888f1112 0x1c1c36f8089002e 0x1600888690d36) (w 0x208c52a8ca11285 0xe443f834d0736 0x222409588871106 0x22400b8141111e)))) (q (q (q (w 0x1d3447f87cd0eca 0x21a400280111742 0x20c420380608073 0x224008888d037a) (w 0x4ac43f80b38d4a 0x8cc0028089002e 0x312002c03910d2 0xa6c32a819f19fe)) (q (w 0xe942b2883d001a 0x223c008869b0e0e 0x144348089002e 0x5c000883c8073) (w 0x32a000c0390d4a 0x21a404d815f0096 0x2e843a683a502ca 0x21a411980b2802f))) (q (q (w 0x140008017074a 0xe7451f40018112 0x10d44114005812a 0x202444084031942) (w 0x11ac24283e915c6 0x223428d843310fe 0x20f433b88851106 0x1d6c2b0800110d2)) (q (w 0x2224008800d1742 0x21f404a8950802f 0x20f404d8a2702c2 0x344428883111a) (w 0x257a01cc3a502ca 0xd0441e404b8136 0x5e00b800d0113 0x21a41f38571081d))))))) (q (q (q (q (q (q (w 0x2ce0068001002e 0xc446508a231011 0xf1c1cd8cd905de 0x2cc43f8ae50642) (w 0x220c4468ba10e9a 0xf8c00b800d10d2 0x12e025883c802f 0x1a740068089002d)) (q (w 0x26c0028160802f 0x22600b86a8800b 0x160b280110009 0x2ba059c3e90185) (w 0x21fc052872703aa 0x21a40a0801f0166 0x223c44388890002 0x1b7c44285611106))) (q (q (w 0x7e00880170d36 0x289c440817d1be5 0xd72059c83d0736 0x202405981cb14aa) (w 0x208c00f883d1942 0x23fc3b287cd069a 0x222443480010ac2 0x5c4478011110e)) (q (w 0x7dc057401f9106 0x22400b886904d6 0xaf409f40af803e 0x6423982c1007a) (w 0x1c9c24b818b01d6 0x2bc0da887f014a 0x22432a88690002 0x220c44788871112)))) (q (q (q (w 0x1b7c47f8765003e 0x4400b869b0e0e 0x138c1a18724815f 0x320461a804d011e) (w 0x21a4057887d158a 0x220c44788871112 0x5c47f879f0eca 0xe6c52a408f8022)) (q (w 0x21fc23b83d1106e 0x20f4650812b1012 0x1f341a68823011e 0x222443488ff0eca) (w 0x5c4478011110e 0x1bda00fc01f1106 0x2bc42c682db05ba 0x14dc2998949124e))) (q (q (w 0xf0c5a5894a811f 0x354400885610086 0x353c18884031682 0x5040b8808f0ec6) (w 0x222404488690002 0xe94441888f110e 0x7c0148ba10e9a 0x23e4428011002e)) (q (w 0x2024137847706ed 0x23c41e8ca1144e 0xd3441183a502ca 0x9ac00f88ff0f9a) (w 0x220c008888710d2 0x23e4448017111e 0x13f424f841716bd 0x2392057c0650c82))))) (q (q (q (q (w 0xb6c1e2863908e6 0x2af4202835b06be 0x13547738af915e2 0x10c05788810d12) (w 0xe9404486550002 0xd344118ba10eb6 0x221c43488ff0f9a 0x222400b888f0022)) (q (w 0x35444418eb3011e 0x165a057c01f0282 0x11cc57882db05ba 0x1e22059c3a50a66) (w 0x2cc3b1853909ce 0x16b461a8c130372 0x21a4057887d14aa 0x221c44480890caa))) (q (q (w 0x1d941d28883111e 0x5c00f88ff0f3e 0x12c04785670022 0x1a8400bc01f02ca) (w 0x289c5228b76803f 0x21a400881831942 0xd5c411404b802e 0x21fc1f48881048e)) (q (w 0x20245348a9308fa 0x42b088850096 0x221c444801710d2 0x3441e888d111e) (w 0x1a6c36088ff0f9a 0x441358ba10eb6 0x22041cd8a448003 0x60c6508823048e)))) (q (q (q (w 0x285a025c83d110e 0x29a428c847d04a6 0x21fc025c04b1012 0x1d343ad80010256) (w 0x2e843e687070d82 0x223441e88ff0d36 0x5c434826b001a 0x1a9400f888f0022)) (q (w 0x5fc5134089802e 0x2be35283e2811f 0x1b0402540b3802e 0x1d343ad87cd0e0e) (w 0x22345d088ff0d36 0x21a4135888f0002 0x7c04483a5002e 0x1a9405981410022))) (q (q (w 0x11451f4001802e 0x7e34f8000802f 0x22644684710679 0x4400f88690466) (w 0x1b7c01983908167 0x1a8c05940338d36 0x1a9c00040b38002 0x3e007883c8173)) (q (w 0x91c20640bf8002 0x223c41b8881090a 0xfa419d887c8187 0x2cc2b080c30902) (w 0x1a6c36088ff0f9a 0x2fc4348ba10eb6 0x7c4478011110e 0x1a9c00088830eee)))))) (q (q (q (q (q (w 0x1d3401c40b38002 0x201cc0b31742 0xe605c80390d46 0x4141eb89c10fe5) (w 0x17bc240893d10fa 0x1d9444184cb0186 0x1a6c36088ff0f9a 0x12c4468ba10eb6)) (q (w 0x20f4446812b10fe 0x3401c8869111e 0x1a6c36087070f9a 0x221c5d0875b0e9a) (w 0x9ac008801f11fe 0x141008a688167 0x12c006883d04d6 0x9ac434888f111a))) (q (q (w 0x23fc3e6800d0072 0x1d3434d86c10e0e 0x4400f8ba10eb6 0x435180b3074a) (w 0x412688548003 0x460008854800b 0x11400880b70525 0x21fa00fc00507c6)) (q (w 0x2204344834509d2 0x20f401cc869111e 0x7c34e8563189a 0x6340c9404b9106) (w 0x29ac15280b3853e 0x4405b8161146e 0x12e00f804b008a 0x220a05cc69d003d)))) (q (q (q (w 0x303c1b783c1018e 0x4400f8edb08d6 0xe601c8882817f 0x31b205fc0b9017e) (w 0x220420f8edb05f6 0x54c441809501d6 0x2fc01885dd13de 0x44434869b0dbe)) (q (w 0x223c52f8752817f 0x1e3c44480c3910e 0x2e44aa835b119a 0x1b22062c0bf0096) (w 0x30c3f9836909ce 0x1d94543872f111e 0x27bc466878f11fe 0x1a6c36f815301ee))) (q (q (w 0xc402188831112 0xe8c05f887f018a 0x20f402580b910d2 0x67c18889588173) (w 0x11405e801700be 0x29b402585eb002f 0x20f2025c0110172 0x2c2414340b98072)) (q (w 0x8f412489310846 0x12c008869d0172 0x28dc05940b9803e 0x2dc4bd8a6b144e) (w 0x5bc2f540b3808a 0x4453680b3017f 0x7e00f804b0172 0x7c025c0d10021))))) (q (q (q (q (w 0x1594337857e803f 0x10c544818c8167 0x280205ccd5112ee 0x59405c80c38136) (w 0x2e6000801f10aa 0x84c544899b0339 0x25541ad8a9103a6 0x35444bb88850086)) (q (w 0x37041e940c58052 0x39fc0628acb018f 0xb8c2b08d510086 0x215401480b9110e) (w 0x30aa05cc001003e 0x25dc021818d053a 0x30e0b280c31aa2 0x3160008855030e))) (q (q (w 0x30c062809b147d 0x7c42a80b9035e 0x2e6352801f8002 0x1a8418f40c387c6) (w 0x1f342b180c3003e 0x2e8447f86c10eb6 0x6fc1cb40cb8d36 0x29ac5b2807f153a)) (q (w 0x277c4b780cb0d4a 0x440618045016e 0x11450040cb803e 0x3d6350801e81cf) (w 0x2e407a80610379 0x32c00f80c3011e 0x221c34c888e803f 0x29b405f408f9112)))) (q (q (q (w 0x32c008801f0186 0x74c158401f8096 0x213c06c80108173 0x2fe0068dd3001a) (w 0x30e00f86a3003e 0x7a065c69f003d 0xfd403340f5851e 0x2a740c9802f044e)) (q (w 0x2854080828b16de 0x277c0738a6b00fa 0x2dc02f8325061e 0x1114438402f808a) (w 0x22c4224882a80cf 0xb0a03ec8c5118e 0x238c45c840b0172 0x184312807d01b2))) (q (q (w 0x2dc4ef80eb0202 0x30c07a806710fe 0x19e00880cb0ac6 0x1fc18689d51a71) (w 0x17c0178a6b064a 0x277c022801f00ce 0x1a9c00880c3016e 0x5c063402f803e)) (q (w 0x114008802f14da 0x5e00f86a30186 0x562017c909018d 0x1fc5b282590352) (w 0x11405b89df14d6 0x17c536802e80bf 0x5c0618045003e 0x5e00880d10022))))))))) (q (q (q (q (q (q (q (q (w 0x5c00f82e3017d 0x289c35380c4805f 0x5c0b2801f005e 0x2bca00bc01f0d46) (w 0x10e200fc423157e 0x4f4054402f8842 0x211419383d510fe 0x3441c883f1096)) (q (w 0x17e34e80170002 0x1ce421b846b15a5 0x2e8425687650c8a 0x295444280390716) (w 0x222441e887d1106 0x16ac00b886900ae 0x389a02fc01100be 0x1cb458783650176))) (q (q (w 0x84024888f0b96 0x1ce43c78bdd085e 0x1e7c466892b0d7e 0xe2c5d086450eca) (w 0x2224068888514be 0x5c52a888710fa 0x220c41e800d0caa 0x12602f88690022)) (q (w 0x17c2b08acb0071 0x34434e80490022 0x3641e8011001a 0x442a80d10151) (w 0x2dc4d0887e8073 0x24f43968105062e 0x16ac34e888f0396 0x2954444887d001a)))) (q (q (q (w 0x11ac0688885002e 0x4ea024c00110aa 0x268420180eb021e 0x5c43e80bd14e2) (w 0x3445d0875b0e72 0x69202fc00110aa 0x25642b686ef04be 0x21fc5a0878d1dba)) (q (w 0x221c52f8bdd00be 0x1e3c23580390092 0x2b1449587390f02 0x1d945d087e1119a) (w 0x295406888850716 0x21a4444887d10aa 0x220c00680170002 0x215400b80d10122))) (q (q (w 0x9fc0e540398002 0x2234404869d0162 0x21fc3d7847508ee 0x21a442a8a550072) (w 0x220c00680170002 0xe600b8b0c801b 0x1e0c2fe86d10ae5 0x16241ec8ab90f3e)) (q (w 0x1fcc5a0838b0fc6 0x21a443e8885111a 0xe4024c87f002e 0x2dc4ba405f8022) (w 0x44006805f00cf 0x33c446405f87c6 0x4405e8017110a 0x1f63f1878307c6))))) (q (q (q (q (w 0x124440860512e9 0x1d3400b887d110a 0x17c03e887f1742 0x1a9444483e3001a) (w 0x2bc006405f801a 0x44350801e80fb 0x1a9402f807d001a 0x13c434401f801a)) (q (w 0x34350874700c2 0x1d1c35081b6809f 0x7c008804f002e 0x44068800d00fa) (w 0xf8c0338004801b 0x122002c00110aa 0x1600680050052 0x330200fcc910709))) (q (q (w 0x21541f1800502ca 0x164448001001a 0x3a6425281df1311 0x2b40428a89033a) (w 0x158c1528aed02ca 0x442a80050546 0x3502024c00d12ee 0x12444382f7033e)) (q (w 0x21f418c8977054a 0x1400b83a5110a 0x2534000800d10aa 0x3442a8977054a) (w 0x1435280050002 0x143528d508093 0x18d4024404f801a 0x3442a8977009e)))) (q (q (q (w 0x1435280050002 0x13e15287088093 0x5940278a9502e9 0x442a8165003e) (w 0x3400280490d4a 0x12006c6a3000b 0x1a7c002400f801e 0x43c05b866a803f)) (q (w 0xbcc53e4049801e 0xfdc0308049009f 0x1260078011003e 0x23fc3b2851d1105) (w 0xe450f887f002e 0x324202fc0110162 0x184027406782f6 0x13e008805f00ce))) (q (q (w 0x36444f83d70ff9 0x14fc4dd809502ba 0x23fc3b28105022e 0x21fc40c8883071a) (w 0x13c00880170072 0x1d9457f88828073 0x13c01c88ff002e 0x12c0078049003e)) (q (w 0x215200bc0050d4e 0x59400780011922 0x41b1800e8003 0x600b80050d4e) (w 0x202c3f485231025 0x203c1808812802f 0x34000401f9016 0x220c4a3888e8003)))))) (q (q (q (q (q (w 0x514008400d911a 0x3a01cc0050d4e 0x440008039122e 0xacc000c0050d46) (w 0x171c1ba887c800b 0x30c2007c00103c6 0x79443f86e90d2a 0xd6c46080c90062)) (q (w 0x40f185630b8e 0x42b1800f1c4a 0x4a4442400f910a 0x13ec5768217033e) (w 0x32fc444888d1106 0x40f185ab0cee 0x67c6fa88848023 0x222444684fb042e))) (q (q (w 0x1e0c0088e250aaa 0x400781e30fc6 0xdd440b400f849a 0xdd46ca85630002) (w 0x158c32e40118002 0x2007c001001e 0x3c0898039969a 0x75c322400f8002)) (q (w 0xa441de83c70996 0xae42c4835b0622 0x221452f85a90702 0x221c44688891106) (w 0x1e4c3c188ff0f3e 0x1a5a024c3a30fc6 0x1b2c4d3861b0a2e 0x42c1768a730a06)))) (q (q (q (w 0x17bc46a404b8002 0x29441ad84cf1522 0x13e00087a30102 0x17e0e9800f0091) (w 0x32041d580ed09c9 0x21f44118381162e 0x20f44418a5f0b52 0x1d9444688551112)) (q (w 0x1e0c34d86df11fe 0xd6c4a740618fc6 0x19dc02985a900c2 0x2f5462740678002) (w 0x253c53985030d96 0x1f6000810b05da 0x74c007805f00cd 0x2bb4025807c80bf))) (q (q (w 0x1fca025c00f00be 0x10c10c815300aa 0x67c10b82110062 0x20f44418885109a) (w 0x223441188871112 0x2bb43f187831742 0x76202ac69b0dbe 0x17dc27281f10dea)) (q (w 0xae42c48c811906 0x295403088230042 0x20f4441888510fa 0x1e7c3b2888d1112) (w 0x1cdc34d86df11fe 0x14c0028aed0fc6 0x32fc576805500bf 0x400786770096))))) (q (q (q (q (w 0x233c0c288e28097 0x1692033c8db00c3 0x1aa203ec8bd0ff6 0xc4687404b8096) (w 0x219c393849701d6 0x21fc548818506b6 0x225c51a882c810b 0x395c3d94091830a)) (q (w 0x3ac201896b0c7a 0xdec1ad84c90986 0x842ab84cf085e 0x22844688ac51902) (w 0x1b7c47f876510ce 0x1eac3f187370d36 0x24604880ad8fc2 0x416b80811449))) (q (q (w 0x2c61ad8d0e815f 0x16d205cc69d0095 0x125c2e580310162 0x1b7c042885f11a2) (w 0x21fc3f187930d36 0x2c60c28850810b 0x2164448085108e 0x22fa05dc55711a1)) (q (w 0x614447407d80fa 0x2f64448887110a 0x2e60e9800f0172 0x205fc23f0001) (w 0xb9400040c385ce 0x32e0f18000818b 0x2067c24b0001 0x42c00040d18226)))) (q (q (q (w 0x39e088800081b3 0x2076c2cd0001 0x43400040f58592 0x3ee083800081ef) (w 0x2080c2d10001 0xb4c000410585aa 0x4261768000820f 0x2085c2d70001)) (q (w 0x1411a410d859e 0x44600281d8821f 0x2089c1dd0001 0xb1c0004115848a) (w 0x48e17580008237 0x2094c2e90001 0x274c000412b8596 0x4e650c8000826b))) (q (q (w 0x209dcac10001 0x2774000413d95de 0x50666b8000827f 0x20a4ca510001) (w 0x1ba4000414b8d76 0x58647a800082b3 0x20b5c0050de5 0x337c000416f983e)) (q (w 0x5d64a9800082e3 0x20bec9570001 0x1f4c000417f8eb2 0x60e67280008303) (w 0x30620c3cc9d0001 0x25740004189800a 0x6364d580008317 0x20c9c7a30001))))))) (q (q (q (q (q (q (w 0x37fc00041a59c46 0x6c64e78000834f 0x20d9cc930001 0x241c00041b58f16) (w 0x6e65308000836f 0x3fa0dfc0051cdd 0x39ec00040ff800a 0x7365148000838b)) (q (w 0x20e7cefb0001 0x2b7c00041d58a9a 0x766120800083af 0x20eece6d0001) (w 0x26bc00041df99b6 0xb6016800083c7 0x20f7ccc90001 0x4c400041f1995e))) (q (q (w 0x7de74a80008263 0x2100c8c10001 0x2d1c00042038bbe 0x8a676b8000843b) (w 0x2118cc310001 0x29cc0004233879a 0x8f65268000846b 0x211cc2390001)) (q (w 0x2a64000423f8e2e 0x91641380008483 0x2123cb250001 0x3894000424b8512) (w 0x35e06b8000849b 0x2129c8f30001 0x182400041f583ea 0x96e5b1800084b3)))) (q (q (q (w 0x2130ccbd0001 0x5e400042699ab6 0x9ae230800082f3 0x2137c9390001) (w 0x53c00040938126 0x1060208000829f 0x213ac5810001 0xe7c00042798696)) (q (w 0x9fe527800084fb 0x2064c0c90001 0x1411b42858ce6 0xa1e3a78000846f) (w 0x20f0c1e10001 0x140f642898f8a 0x7b63268000800b 0x77a000c98f0001))) (q (q (w 0x16d4640835b099e 0x24405685cb0b5e 0x1f8c3c988ff0eca 0x2b6529819c8123) (w 0x173c0f48a550bf5 0x6c0b588ff0f3e 0x77e40285dc8037 0x177407580951955)) (q (w 0x1b7c4b3803102a6 0x5fc056428f8d36 0x3ac018817f84c2 0x21fc42a8727092e) (w 0x2e434d86df051e 0x28d444c428f907a 0x242148c8d7105e 0x195444182910036))))) (q (q (q (q (w 0x54c00180d90d3a 0x3ac4b5869b0dbe 0x1924422401b815e 0x2bc06c88890036) (w 0x12c05c869d051e 0x155c0fa401b801e 0x2bb4442888f01b2 0x1a7400d8889110e)) (q (w 0x1f8c3e687930096 0x6da00dc00f11fe 0x6c007804b8ac2 0x9ec018820e8037) (w 0x1c1c36f80a5092e 0xe8c02482328123 0x3b41ca40b983a6 0x67c452880d045a))) (q (q (w 0x74c4c588c31a2a 0x1f8c3c188bf117a 0x231444a88f71596 0x3c2b080b90152) (w 0x42a054c01b1112 0x6de08a80b981a2 0x1fe2054c01b0152 0x276436183e1002a)) (q (w 0x13346eb880110fe 0x1f40c78207041a 0x2a240468a391642 0x67414f81a7036a) (w 0x44c08a80d11596 0x3c444856103a6 0x6dc00d80a90546 0x8d435440158036)))) (q (q (q (w 0x74c0db407d95da 0x8b41248557072a 0x2bb406c888700fa 0x3c00d8015110a) (w 0x3c1528138801f 0x3e00d801512ee 0x300c1f685a30be1 0x5620f82311552)) (q (w 0x31042f88419066d 0x2b9426783c70292 0x5443f888d0bde 0x32c13580c5033a) (w 0x223200ac8ff0eca 0x2ecc3618809090a 0x208a00dc41f1bae 0x99400d887f001a))) (q (q (w 0x23fc3b2801503ba 0x5600781070d3e 0x213c4678a9b113d 0x21fc63c89c508ea) (w 0x219c4fb86108037 0x107c00d407d9a8e 0x28942018ba10e9a 0x560658883002a)) (q (w 0x5200dc7271079 0x13c467401581a2 0x23fc361876508ea 0x21fc0408149099e) (w 0x211405282c4809f 0x12f443f804f10ba 0x64c0a48aa91b36 0x3c03c8081017e)))))) (q (q (q (q (q (w 0x46c076822d03a6 0x233a027c0cb002a 0x13c06740a981fa 0x4bc0364015802a) (w 0x35a027c2f90266 0x70402783f909fa 0x366c0ce81490422 0x7bc13080470102)) (q (w 0x2e4068804f850a 0x3c13585630406 0x2152036c011002a 0x2e200dc6df0036) (w 0x1b600a806d019e 0x2aa45ef83b70be1 0x366c0ce80ad099a 0x2bc130810b0102))) (q (q (w 0x5400780d104d6 0x13c0f8401580da 0x4457680d9034a 0x13e007826b0196) (w 0x1b6113869f07e1 0x21f4512831902ed 0x36441e80a500da 0x13c5768d51110a)) (q (w 0x9ac00a83a510aa 0x1a8c0074015801e 0x6c34d4015802a 0x3c3518144809f) (w 0xb64080400f802a 0x7bc3478200802b 0x74c02440b98ac6 0x31a07ec0b90093)))) (q (q (q (w 0xa46a8811b8086 0x3c05c80fd0267 0x414084805481fb 0x14a02ac0b901fa) (w 0x221a05cc67715fa 0x1e4c0e980fd95fa 0x1540b881398fc6 0x17a0a4c00f0ac6)) (q (w 0x524082810915da 0x3c33b805502e2 0x219a02ac6a90ac6 0x9202fc85f030a) (w 0x4120a4c7e30f26 0x746cf417785b2 0x2743648a8d0972 0x22147548823056e))) (q (q (w 0x1b7c42a8881107a 0x1d6c47f87650d36 0x63e33b81091742 0x223444483a304de) (w 0x6960bc8aec8327 0x69400781931105 0x3aa4640419380aa 0x23fc3b28109031e)) (q (w 0x1a461c80e0831f 0x220441e88850866 0x1a6c36f885510fa 0x2e8439c88ff0eca) (w 0x63c13740e18572 0x15602a800f1112 0x1a4640870112d5 0x93c44f88b90042))))) (q (q (q (q (w 0x15446d884f10ca 0x14c36f87650e72 0x3c34d88ff1742 0x15606581930cee) (w 0x221444085ed1111 0x1541d2888710fa 0x220c0658193001e 0x1a60c7888880ab)) (q (w 0x3c0848aed111a 0x1aa44418055020a 0x216c396886680ab 0x32c5c2418f9bb6) (w 0x32c024419383a6 0x155c76a83d28093 0x1b7c0a982550062 0x6de3f187830d36))) (q (q (w 0x21fa0faca3b0a25 0x11d414a41b7836e 0x54c01881b707a6 0x1d3434d86df03ea) (w 0x2942ca41b79742 0x25ac123887f08ea 0x21fa0fac0cb0ac2 0x34c443f4203848e)) (q (w 0x25ac444824703ea 0x15840758677107a 0x1aa402480cb00aa 0x1d8c0ed81568093) (w 0x20f423a80cb014a 0x1241d28855111a 0x3ac007869b0dbe 0x1a40ac404980aa)))) (q (q (q (w 0x9340edc88d02af 0x6dc44441f58ac6 0x3c0fa81db110e 0x124446805501d6) (w 0x76e0678100836f 0x6dc007888d00d2 0x1540ea86a90092 0x32c05c81488093)) (q (w 0x3c3f1879303a6 0x8400240698092 0x2a445c896b0142 0x236c4278865113e) (w 0x3ac33b805302ae 0x2e8439c869b0dbe 0x5c403487e30f26 0x3c02a80490ac6))) (q (q (w 0x3c2b181710292 0x38444440538092 0x3c44686a90cee 0x332029c0530092) (w 0x221443e84750632 0x14c42a83a5111a 0x2bb2024c8830092 0x1abc2ee405381f6)) (q (w 0x1d6c06d8e8a80ab 0x1a643f8ba112d6 0x1b7c054c195092d 0x1e345c140b98d36) (w 0x218c6cf86b707fa 0x54c00e8e8b0146 0x21fc03481510e4e 0x23fc3b2869b0dbe)))))))) (q (q (q (q (q (w 0xf5401b8ac4803b 0x23fc3b2869b0dbe 0x12201bcba10e72 0x1e740df40698d3a) (w 0x17743fb80a107c2 0x259c018804302a6 0x6143a981d30046 0x22cc45a88bb0aae)) (q (w 0x1a6c36f885b116e 0x158c12687e30f26 0x2bc40f5816a8047 0x100c3bf8b03030a) (w 0x13541ed846b08c6 0x284447872d1412 0x3e41d185dd012a 0x367c25886c88143))) (q (q (w 0x235c2ab825f06f6 0x9ea051c8ff0eca 0xd6c0d1877f13f6 0xf1c1ef83c1007a) (w 0x259c0e980a30e5a 0xc40a383d30622 0x1a6c38383a30142 0x1f8c3c188ff0eca)) (q (w 0x8c07c8563049a 0xb645948106807b 0x282426a868508d6 0x1f3446488d10b96) (w 0x37143f740a191fe 0x1cb46a5835b078e 0x21846a388670ea6 0x23fc3b280a1007a)))) (q (q (q (w 0x158c12687e30f26 0x1e1c2cc403d8046 0x28e72b82630143 0xf4c35583110141) (w 0x28c2ee803104be 0x234c3968a09067e 0x232c431809711ba 0xe8c32a80f9007a)) (q (w 0x158c12687e30f06 0xd14447403d8046 0x1bfa01ec023007a 0x11b4128810f06be) (w 0x1d443a9861108e6 0x21846a388671156 0x122c20580b910c6 0xe8c011803d10fe))) (q (q (w 0x1f843d587e30f26 0x316a01ec563049a 0x28341e385b10086 0x1e844248a81062a) (w 0x23fc3b2884710a2 0x158c12687e30f26 0x206c03f8c56812f 0xd1404a88670132)) (q (w 0xf4075801d02a2 0x1a6c36f80970046 0xe8c0348049001e 0x54c0188966803b) (w 0x32c34d80238dbe 0x25e1f280c8807b 0xf441e40998712 0x74065814b01d6))))) (q (q (q (q (w 0x21fc054885a807b 0x219a050c69b0dbe 0x1a6c36f887f0152 0xf6c2e584308147) (w 0x11cc05c886310c2 0x28c3968a0909aa 0x21fc46689c90142 0x2862b08655048e)) (q (w 0xf6c1ef89c90861 0x1e8454088cd0d86 0x28442589ed10a2 0x1954007801d007a) (w 0x44200ec0690092 0x2c3c0f489cd0de2 0x6142e585ad09c6 0x22d40268c810042))) (q (q (w 0x1b7c44988b71166 0x23fc3cf87650d36 0x16ba010cba10e72 0x1634419403d9d7a) (w 0x7ac12b86310312 0x226474b87df0aae 0xdc1ed88971d7a 0x23fc3e68563049a)) (q (w 0x135439687e30f06 0x740e5404981f2 0xa1200ec00f00d2 0x5440aa80eb0062) (w 0x1a602180c8809b 0x3544034803b10f9 0x215400788851102 0x46c43e4069803a)))) (q (q (w 0x22144408d510076 0x74014885500d2 0xa1200ec883001e 0x100c07584650776) (w 0x2541ad84b50972 0x21fc36f8997009a 0x11ac23a87d90f9a 0x18ac26a88d90cfe)) (w 0x171c2e48881111e 0x223434f85630b82 0x3b8196 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139100167577754),(2,109411734719758510718009350),(4,70730425570698803507068954),(5,284757040223115862520848039968),(6,106394770402116375717085213),(7,126458871373982),(8,129208053096655),(10,11946770493),(11,6774894322303017365448324221698062),(13,15975700109831910457370),(14,1080990369439989918),(15,6937153602761000472082443011293206),(16,326709956828471646675426596937853883908127),(17,130874706295306107373215770),(18,896344759624742164816830513267),(19,1008894288132784161),(20,1761313),(22,1925308),(23,136903627546738),(25,3948044602131592912907),(26,517964540790104090),(27,34155733482334572786212891),(28,15771844722),(29,41210956511948211855059485025043218463),(30,623994323983120703967422169130),(32,1040449173210783859),(36,1544935115525394374123274180582416467079773662993145126939),(37,128658297282674),(38,1288158688191963158),(39,819741999438757914),(40,113811266027665),(41,123155906781217),(42,819702963084976142),(43,15772475575),(46,15503646835),(47,623991299749592318643716669482),(48,623996741686690534649171370026),(49,1013423727491358865),(50,1040451924674601105),(51,623996742056120814831286444074),(53,10551893424771143294983),(54,8892384599652477272209),(62,7505115550092952816780514607906870),(66,23021327190481714161081236229475831287474978897952),(67,65289926773522866186215450),(68,9298276034515498328114),(69,1013428677844263113),(70,136903627563189),(71,1135039063197122620),(72,1072109273029487190215082901535),(73,1761439),(75,86446867108088601481830426),(76,319903644571729692285657493473782707511322),(77,123155973791777),(78,851248505401106459),(79,569518312129322200471960215577),(83,337599989511240738281037195743914705403936),(86,98967590617230),(87,1053962723153756314),(88,623969536612966538943433883678),(89,9187532518026036691059),(90,8275507875632336085717309616029727),(93,9298194909241348546659),(94,9298240005718479364138),(95,1482931),(96,9298276035065321611378),(97,16980091061),(98,12685058205),(99,8634112174271495790734),(100,129208052793486),(101,1925291),(103,1466482),(104,1794203),(105,6774948800129883323955737816694798),(106,136899802136609),(107,1135036310257631386),(108,14698127515),(110,131953543487632),(115,14698143899),(118,12013887643),(119,57495885442119063234187121778248376346),(121,623994626214472011642167337105),(122,12685041819),(123,1302683),(125,1286299),(126,109416420787298211269074986),(127,34457706651298199509360650),(128,12617924778),(129,104576695600647841765367834),(130,12617859226),(131,12617924762),(132,16980091037),(133,11946770586),(134,103366039781530),(137,1417387),(138,1499315),(140,86871888511009),(141,8634112174271495790737),(142,100616455241842),(143,127005875200114),(144,623996741243946148984655372313),(145,16980091053),(146,579423646275164631311231213582),(147,58491143595847221928563082456961048608),(148,12684992669),(149,12684976283),(150,15201198103802206158880),(152,129207784284314),(153,70730646958655890305302561),(154,10738720921),(156,8634112174270958624883),(157,15100797081),(158,16443154602),(159,15839617226),(160,123705729720462),(162,136354878718135),(165,11409768562),(166,15533140412437671641110),(167,9150625492140962340979),(169,1288047087694594062),(170,1288047087694561294),(172,1540266),(173,11879456880),(176,136904365744242),(179,86871888822305),(180,86871888756769),(182,86871620321313),(183,12282282134),(184,129207784653006),(185,85772108693537),(186,16376103026),(187,11409768509),(188,16979828850),(190,15771943054),(191,11409768590),(192,12416622746),(193,824252201572737178),(195,7453304329637901213750),(196,234211372765085706),(197,103366375325810),(198,101167352037490),(199,623994323392716794022311936032),(201,76171182081803195715510368),(208,13208413748962376736809),(210,1139533861631180833),(211,139100369076378),(214,136901614207129),(216,1540269),(217,12416549034),(218,1482909),(220,14765744242),(221,5801348572104041671359003426545690),(222,9298276037814301646908),(225,10551947481160811274251),(226,11611021454),(228,9298140883638408863804),(229,9298240000220116664352),(230,12617965722),(231,15772082330),(235,12617752690),(236,103365368561778),(237,12617859186),(238,1135006074090520730),(239,64684246675877797279555598),(240,15772000413),(241,100616723710066),(242,463918595677175822),(243,118211594076249),(246,12617769074),(247,15772123290),(248,15772041370),(249,119303521927200),(251,12684951709),(252,309521584070644009649404862496),(253,132506654679182),(255,136354610241650),(256,15839617250),(257,15167537238),(261,4612231017211802509372),(269,132506923147430),(270,103366375194738),(276,1540247),(280,14765744343),(281,12281856078),(282,139102919213213),(283,8782565635006296249892509514383366),(284,1085468127524110502),(285,481935193277063238),(286,15772024974),(287,101716369662106),(288,16979959978),(289,12148170866),(290,1040440377856041074),(291,15168364658),(292,12282388594),(293,1049439330035351702),(294,138554573152482),(297,15168102514),(298,5111736738432681950130636503375898),(300,16644849778),(301,127005875388586),(302,15167840370),(304,12148097178),(308,120408470012063),(309,132506587676845),(310,7261716728910819167369514036420638),(311,12617728114),(312,623994323614131779300587995166),(313,6936868843000473018281953585455155),(314,131957167808626),(315,7140032177226632345205983198953504),(316,92369514086514),(318,100616723734642),(319,14698602698),(322,15771844750),(323,10552596003906742648863),(324,8670951612623296381043),(331,8302012232489628852247),(336,41875712357927068175464394646314278938),(337,16711606441),(340,1008892088773951521),(341,1116996623853338792),(342,136351858475160),(349,12765664863547799822362),(383,846816880043695580120248672326),(384,103367400792108542871592982),(386,4612231017210795745367),(400,9150666047629633970208),(401,1121523315238363278),(407,74962071794728035014606963),(408,9150666051479267647654),(409,136355549880457),(410,5111761499046967536030421218492446),(418,64984374927203939310100506),(419,995414828620832910),(420,9150593980686123450457),(424,563013732679770189),(425,1040455773166624969),(426,55616786528941771532173456),(428,9298240006267967348906),(437,1032495794575179479080858001434),(444,623992510225406860959541330074),(445,58830449360938),(449,963800558974787610),(450,123155772473377),(451,6937208072120736654353789046415415),(455,113813212414094),(458,66194370739048437453832234),(460,56829162284100301369451494536578220087),(466,704545),(471,1504246261309063182),(472,6774919089568719059797132448415758),(473,12322888955435275247623),(479,113652235457531251960594505),(487,12766110732555360362522),(489,1053962173465280654),(494,1040455773099507878),(511,123323420671536547729367072),(516,856725236946700783730016108570),(522,9150666047630171815968),(525,14295916658),(528,14430134386),(529,14698569842),(540,136903292002418),(543,1135043461982658749),(544,1053962723758031002),(545,4612194984015260409898),(554,1540279456911474710),(573,128657558978711),(576,14698537119),(584,4746623644122356301449358861582367),(587,10551929453568162258958),(597,1080990919330308294),(602,1558296054712647754),(608,409845160357371918),(613,1117015858729320480),(630,123709756686493),(640,954876934013198478),(645,470998320466051795553780915749505871372314),(647,8855419053355559501905),(654,7140032177226189398194071995605024),(664,117269752542751101043810383),(672,1013428124061474966),(673,132506654687401),(680,37783175096029308653264927),(689,15436898419),(690,15705333875),(698,1058466323049865370),(711,8486511197880870289497),(712,15167873138),(713,136905640812658),(722,517973337956999210),(732,83566574952471),(733,8634058128876406464538),(749,1053962723153625202),(750,17594266599438),(753,486447589735653418),(757,8634112174271495790751),(759,12987052816778924843040),(760,8892384613398117712041),(769,5030631863655118179298559530901591),(778,12987070831177367224352),(780,9334998371030180708458),(783,134155586650226),(786,1135030266030686301),(787,124258908258418),(790,4543715363933145492492729298616464),(791,391843406298734618),(795,132505044074641),(799,67707446519986385519370257),(800,136905641074802),(807,9150580471538992431218),(818,309521583812322030925807845408),(821,87421510402193),(844,563013732679901244),(845,432),(853,26105430022),(854,13651153631026661179442),(855,100061396852759),(859,27447607302),(863,3514655),(874,3383583),(877,136904701427881),(879,3547423),(880,76171182108771461058199608),(882,1035946125620854898),(894,136355885252797),(898,16624574865262352122691598),(904,9150593986729276547159),(905,70729761325728686972256298),(915,10551929453568162258970),(918,563003285842821152),(921,343044507239979076405511127419818387103776),(924,3514703),(925,7018293144695921463842028973703194),(927,124259109585010),(934,3514711),(936,111829881547431942942285874),(938,27808651527870649867649038),(941,3514715),(945,396364600662482975),(948,47834259308566),(949,120408805466254),(954,27506272499040244306853919),(959,563003285842837578),(961,3481959),(966,1837521980254511180),(968,7626800098753644282063944331755574),(969,3481963),(970,3948067152569081397327),(974,563003285104230429),(978,12684992654),(981,3449203),(984,563016481593196636),(991,1080987069696835665),(996,69823509827029155035996183),(1002,109412398870107956041179215),(1008,420),(1009,424),(1010,4243215057748501389391),(1013,76169927396920719559032864),(1018,4612231017211466883163),(1021,9298240005718076661856),(1024,76170222544830296958304288),(1026,963870386419859479),(1030,118209782366374),(1034,8634085150470546735193),(1049,7261360160768925175141195976376392),(1051,1135026959375073312),(1056,8892375605647496257672),(1102,7505070978810781986970028349177906),(1126,416),(1135,1135037413930401981),(1136,309521584070576447957808676896),(1144,120960977617055),(1151,413),(1152,1135041810500395123),(1159,65288783350142316842197135),(1160,20106541055307373028807192243696033815),(1163,127005875232882),(1168,15090940898555722252311),(1173,53332488618016),(1175,26297162157928485549760526),(1177,3099395317540793450536),(1179,623994323983093688972834996238),(1182,138548934877277),(1187,106390084357094681826557981),(1200,1139547610090455154),(1201,9298276030114096889970),(1203,126456052400270),(1205,17594266632214),(1209,1013423728900579470),(1211,123155906756641),(1215,1135043461982617789),(1216,12655011423452152913952),(1217,88521223381088),(1224,113810192195738),(1225,3514721),(1228,29319845736440270149992480),(1231,7464550728467797728603775821422622),(1241,3449175),(1242,1121519466343170129),(1244,3383639),(1245,66194370657973198062354454),(1246,1292563332980850710),(1250,9150593984536427307062),(1263,113810125045910),(1268,1139534415481421978),(1273,3416411),(1278,132506654916777),(1279,16375799922),(1286,8633787858466026315806),(1288,8265123215508995563547),(1290,14430150809),(1291,12618117929805699014681),(1293,129206173802669),(1295,986375740105891990),(1298,1053962723422486682),(1304,72543592885088743304986653),(1309,9298275992726473170974),(1312,481935743771099215),(1314,1053962723153674399),(1323,92919873806478),(1324,13355960682153647882282),(1326,7416487435123968778406),(1327,128658296430691),(1332,136351656902713),(1335,12416532649),(1340,118210788810902),(1343,8154429267762761384050),(1344,8855491084563197567006),(1346,123709890977992),(1361,2072672),(1362,127004935708817),(1367,75264635128894884081279129),(1369,118761685475478),(1378,508960090113040416),(1386,10551893412126692392977),(1389,127007620407462),(1392,26296202859679909463449614),(1395,8043600154838469697559),(1396,127008761004201),(1398,123155906789409),(1403,1040449725517127830),(1405,1013413832088191132),(1412,1121511768352768114),(1415,13577312604388663763017),(1418,1085494518957400233),(1424,14161477815),(1433,11811479567),(1434,86441553801710807428620317),(1438,118209849516210),(1440,126458200178759),(1444,15503646875),(1447,8560329705974532849870),(1465,343),(1466,4612167953620597448730),(1471,134152365236338),(1473,12987016787981636984849),(1474,623994323983093688972834766890),(1476,69823436008529866393845783),(1483,12618009843415447429145),(1486,120960977641626),(1488,428),(1491,287),(1493,9298140911124588765262),(1499,114852565094406983399596124),(1505,9150666051479267491982),(1508,101716906524814),(1522,7464550728467797728579036809797680),(1527,8043428996612623122513),(1540,8302021208909202776206),(1564,12986944727088460570656),(1572,127008090284239),(1582,121510599155912),(1593,127008023109787),(1597,1121523315976560841),(1600,12987016787981905813536),(1607,139098825392161),(1616,10671595673),(1619,1139528365683449910),(1639,120407194804366),(1640,124807925784691),(1642,127558852821161),(1656,127005405561001),(1666,986407629500252314),(1669,1135011021960126620),(1671,986402131404865678),(1673,12322906976431257542670),(1677,8302021240799134081227),(1680,113811735699610),(1681,12322906976431257542726),(1682,1040455773166624934),(1691,8523382168583801094294),(1693,120410684514446),(1696,12349530278),(1704,123155906691105),(1707,132506923581613),(1730,13356577678601401155626),(1740,134154512908402),(1743,351289568034635782),(1754,136904701657257),(1756,132506655146153),(1771,9298167934925336166493),(1780,940906974040123966614305194044),(1783,127005942538418),(1785,106390785351392678063595552),(1805,9298280538664613544106),(1812,1117024664487215287),(1821,87971601793169),(1842,103916131229862),(1848,14020088509750865256508),(1858,9298140877039728304144),(1859,8855419025868774957083),(1861,8043744286519219970071),(1867,940910601039015841510602686524),(1870,9298212975316300472413),(1872,856730678146176996341057290266),(1883,9150666051479267893455),(1886,9298240005716868702286),(1892,111225787635561995961163824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457769 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223c034c0770131 0x266065814b01d6 0x1b543b28615111d 0x26443f8475050e) (w 0x223401d88810d3e 0x1a204cc00f003a 0x1a6065814b01d6 0x21fc2f780230ee1)) (q (w 0x26443384d500d2 0xec0a580eb1102 0x2234007801d0d3e 0x74351883d0196) (w 0x18dc6a840239106 0x8e065801d0046 0x13201dc56302e1 0x120c36f83c91222))) (q (q (w 0x20dc43e869b0e5a 0x223c440888d0d3e 0x8c41e88550d3e 0x1a8c441800f003a) (w 0x3ec01c404d803a 0x8c01d804d15da 0x1a7c00e4023801e 0x174c2e88932809b)) (q (w 0x684117848308fe 0x22444788370b4a 0x1e0c442888714be 0x174c0c440698fc6) (w 0x68411787f50066 0x22444787f300d2 0x1e0c442888714be 0x9ac03688810fc6)))) (q (q (q (w 0x13400e883d111a 0xce42a800f0046 0x223441b84750405 0x3c011804d0ac2) (w 0x220c00e86a30066 0x74135806d1aa2 0x70c35b40338046 0x21f444083ff00d6)) (q (w 0x1b7c447888d10aa 0x20f447f87650d36 0x220c019800f009a 0x235c2ab8004809b) (w 0x70c3f1879311a2 0x132034c69b0dbe 0x2312026c01d0d46 0x14dc0a186a301de))) (q (q (w 0x1d8c0f287390eb6 0x20f418c83611742 0x2214440887d0f2a 0x1341d28855110e) (w 0x3c00e80230066 0x3202011c145003b 0x932019c8991d3a 0x672026c69d0d46)) (q (w 0xa8c02181c5011a 0x1d946f9888e811b 0x1a74046809991fe 0xb64075810c811b) (w 0x46c04c40a183a6 0x1a744448881011a 0x712046c563009a 0x1a8c04640998086))))) (q (q (q (q (w 0x8c2b1804d0266 0x3502046c00f003a 0x44c106819d053e 0x23444140a38546) (w 0x67409181b0811b 0xc0449080b48153 0x22a41ea8c390632 0x1d9446488b51132)) (q (w 0x23fc5d0874d0e72 0x8601088ba816b 0xf41a28b0f0091 0x1e7c22588a11d7a) (w 0xc74034404991fe 0x1241ea87d50476 0x843f187930aae 0x12647f87650066))) (q (q (w 0x12444b803704a9 0xaea024c3350042 0xf41168e970142 0xf6448889d1756) (w 0x344c29880070d55 0x2b1411d81c31902 0x1d6c3d5803d07aa 0x1b7c3b287cd0e72)) (q (w 0x1f8402480b50042 0xcd434d88ff1742 0x23400788890d3a 0x860118563009a) (w 0xd842ab83b30009 0x8c3518020800b 0x102c1b087748043 0x220443e883d0632)))) (q (q (q (w 0xf61d28887110a 0x1ce43c981c30009 0x22545d087e30d7e 0x211445e88b1117e) (w 0x134046803d0042 0x16011800f0ac6 0x32043b3836b1101 0x208c07582d90c4a)) (q (w 0x7c40c5827d111e 0x92411980cb0d3a 0x94a010c6a31112 0x1400780210ac2) (w 0x3e441801d0046 0x3c57680fb04f1 0x7401182a3000a 0x57409780d6800b))) (q (q (w 0x20403c868f11e2 0x4c40f8820103de 0x1204002400f81ce 0x21fc34f8321003b) (w 0xe62010c0050126 0x1f428e84751942 0x1eac3b2866b111a 0x23fc201807b1366)) (q (w 0x8400e8a250fc2 0x24c00780e710fe 0x7644180050ac6 0x740b289911489) (w 0x142b180e7001e 0xec02280c8801f 0x8626b8034803b 0x3c011c01d0bd5)))))) (q (q (q (q (q (w 0xc8201ec0050126 0x126049887f0d3e 0x13646a81f911ad 0x1dfc3128ca1070d) (w 0x1f402683611482 0x49c2fa88810816 0x26cc43f804904ee 0x1f843d588ff0eca)) (q (w 0x9ca024c093003a 0x225418c87510816 0x22f445888bf009b 0x26cc3d5804910ba) (w 0x7443f803d0fc2 0xf60028093001e 0x1f92024c0930bd5 0x221443e888108ea))) (q (q (w 0x2022034c69f0c06 0x21fc42a8121026a 0x21fc034809302ca 0x24c00e803d0092) (w 0x22c201ec005001e 0x1eac01e88bd009a 0x215402487e11366 0x21fc007801d110e)) (q (w 0xe2007c0050126 0xf6007800501ee 0xf42b0800f04b1 0x9e0b28026801f) (w 0x163a007c145001d 0x26ec3c9881514b2 0x333c313887f0fc6 0x24c4b3807903a6)))) (q (q (q (w 0xd6c04a80110ac2 0x277c03d80451a1e 0x386a01ec00501ce 0x4c410084c70d2a) (w 0x7c40f785630102 0x39c00780cb0072 0x1a740074049800a 0x4c1848378809b)) (q (w 0x1fac0cc846b01ca 0x287c0d6804d03ba 0xc442a8b97002e 0x20403a8d3b0cd6) (w 0x44c512847b0806 0x39c43f800f015e 0x24c5d0874d0e72 0x220c01e8049000a))) (q (q (w 0x11414280c6807b 0xec01c40498126 0x11dc04f40698092 0x18944da892a80eb) (w 0xc401f801702f6 0x1ce4007815d02c6 0xf402480751742 0x134002809310fe)) (q (w 0x254055801e802f 0x1d3443f8075002e 0xf402480931742 0x1a640194017800a) (w 0x187c06988890c52 0x33c018803f12c2 0x9bc16c86a302c6 0x1d9439c801704ba))))) (q (q (q (q (w 0x158400788ff1742 0x1401e804900d2 0x12200bc00501ee 0x5c441401f81ee) (w 0x1407b8005004e 0x9e051876a802f 0x9e013811504d1 0xce0028d21002d)) (q (w 0x1f8c3c986a30049 0x73c2b082530066 0x5c002800f004e 0x1600280f7009a) (w 0x8c468d808b1509 0x221a007c00504fe 0x3c35386a1010a 0x3e008800503a6))) (q (q (w 0x8b404089e90111 0x44002800f0216 0x460658440801f 0xb6435086a70379) (w 0x32c5128081020e 0x13b200bc005001e 0x42c0988afb0102 0x5c057826102b2)) (q (w 0x3e0078563000a 0x8b41ca86ad0175 0x19c0de82d9020e 0x1a9c3f087ab110e) (w 0x9e02a883c802f 0x3e00780390095 0x932019c97f0c3d 0x158c350803d8d4e)))) (q (q (q (w 0x12e35080048093 0x1afc0aa84c115cd 0x2c4424404d9742 0xb640de4067908e) (w 0x12403ac10700d3 0x1f4116808880fb 0x1a9c00280490096 0x5dc0de407d800a)) (q (w 0x2260c38712810b 0x9a045c243034d 0x21fc06380278062 0x32c2b0807d048e) (w 0x1ac43e408d801e 0x125c59980a5046e 0x216c044886680d7 0x91c444887f00d6))) (q (q (w 0x234065837d03a6 0x12c34d8ba10d7e 0x3c03e80cb0ac2 0x210c54085e280d7) (w 0x2264248851107e 0x22344428ec9111d 0x221c47f879f1112 0x234044806b0432)) (q (w 0x32c0e9800f0096 0x1ae24b8854801f 0x2365d086bf10fe 0x52c00286a7001d) (w 0x17c431400f80fa 0x19c425405f90c2 0x1f6068800e80cf 0x2542dc854110fd))))))) (q (q (q (q (q (q (w 0x3ac002896b0e4e 0x32c02f8ba10d7e 0x3c025806703a6 0x1435380cb03a6) (w 0x126024800480bf 0xefc18284d91065 0x28342c48bb706a2 0x214451d884b1086)) (q (w 0x1a840a988471092 0x1ef43e686bf0f06 0xe8c47f8ba10fc6 0x1a9c4b38031111a) (w 0x3c07580050092 0x21fa02fc07d00be 0x1d6c35f850b1566 0xec4b580951742))) (q (q (w 0x21fc2dc849501d6 0x14285885512d6 0x1d6c35f800f01d6 0x1f402f803b1742) (w 0x704108403b907a 0x3ac04b405f838e 0x25e41e8ba7001e 0x158412380eb0375)) (q (w 0x1f441e8ba10d7e 0x1f604b800f0076 0x1b9204bc0a51379 0xec007809f80ee) (w 0xe0c41e403b80fa 0x3ac01d807d90aa 0x1abc4b5400f801e 0x402050c87f0077)))) (q (q (q (w 0x1a841ac40338066 0x158c06881ef0d4e 0xe2055c0cb000a 0x3ec08c40b18092) (w 0x2c4024800f016b 0x1a9c0e980bc801f 0x126002800f0d42 0x124353806902b1)) (q (w 0x12600780050d42 0x124007856104b1 0x277a007c0050d4a 0x12607380451812) (w 0x28940e98403002d 0x2ac3508049015e 0x5e007800501ce 0x1e4c01280930045))) (q (q (w 0x7435386a10fc6 0x5e0078005002e 0x39c01c856103fd 0x3a00bc017001e) (w 0x218a00bc017003e 0x2d0450b401d8f22 0x29a400e8809111a 0x23fc3a687bd0276)) (q (w 0x14049887f1742 0x143538017001e 0x223a007c0050d4a 0x21f4440882316ea) (w 0x29bc1414017910e 0x30c03b819d0352 0x81401e80cb0202 0x80408a81cf0202))))) (q (q (q (q (w 0x141d182330ac6 0x2c200ec0cb001e 0xa84459401f81a2 0x23343c1836b04da) (w 0x223c12482330fc6 0x27c0c582d910fe 0x1a9408c86a11046 0x5c42aa856301f6)) (q (w 0x32c0078005003e 0x1a9c05880eb003a 0x1a840de401d800a 0x140e6801f85b2) (w 0x7400783a30466 0x42a011c0050d4a 0x1a9c0114025822a 0x8fc1454023800a))) (q (q (w 0x3c08a847b1642 0x8c00e8a250226 0x94a01cc00f004a 0xe400785610272) (w 0x3c012801d0046 0x54c001896a8047 0x8a001cba10d7e 0x18446a402581a2)) (q (w 0x1fc0f386e08073 0x203459e828d0502 0xf601180ed001e 0x10c07d816902a5) (w 0x3ac00e80c70062 0xe401e80fd0046 0x1f8c35f8793004a 0x22240e980671742)))) (q (q (q (w 0x15842c8804b003a 0x143538023003a 0x12c00a81bc8047 0x3c08a8023003a) (w 0x54c0188216802b 0xca012cba10d7e 0x12c00a82490e7e 0x8c00e8561001e)) (q (w 0x1435280050d4e 0x58c106816e800b 0x42c002800f016e 0x1407b800f022a) (w 0x220c1f084ca800b 0x6ac10a82230fe6 0x6740d381bc801f 0x21fc0898027001e))) (q (q (w 0x7c42b280051d6e 0x223a007c10705b2 0x2bb444682350416 0x41c16c800f110e) (w 0x29a007c1f11112 0x562b383a30aca 0x271420580a50ed1 0x1d3443f82ff0e22)) (q (w 0x7c400a401d9742 0x7418883d2802b 0x546a8883d0086 0x15940028eb7001e) (w 0x7c403a400f83e2 0x2cd444040158d42 0x54007401d90aa 0x6e4211864e801f)))))) (q (q (q (q (q (w 0x2e8435f801c8047 0x6e4210887f107a 0x1a2c34888231b32 0x7608386a90002) (w 0x7600e81a50d51 0x1e4c019cd85110d 0xe62aa81d30fc6 0x1a84444825903e2)) (q (w 0x3e007801d803a 0x445e180310249 0x40ce81ab082a 0x15940898005034e) (w 0x6f40f8800f107a 0x3e08381f105b2 0x3e00781f1003d 0x21f444784431101))) (q (q (w 0x3c083401f910e 0x2bb400086a8801f 0x42c00e800f002a 0x3e046883c8003) (w 0x3adc5e180158062 0x6740d580cb0aca 0x140008113017e 0x21f41d88aa2803b)) (q (w 0x2f0c2c280310622 0x2fc512819d0356 0x159408980050102 0xf60658ba10e72) (w 0x2044448a25003d 0x74c00e803d0093 0x2f0a00ec0cb0002 0x6746a881ab0086)))) (q (q (q (w 0x1401e80bf0d42 0x32c2b280010226 0x37c0b6403d803a 0xcc419980430097) (w 0x6740d58cd51786 0x1403980bf00f2 0x59406585650226 0x74c00e803d0092)) (q (w 0x406780010196 0x64406f832e803b 0x17c11186a1007b 0x4240548cf114de) (w 0x1cc13081ef000a 0x126000801d00f2 0x1c14030c0f11101 0x67c42a883d014a))) (q (q (w 0x7dc0fe88230422 0x260c06f4067833a 0x215441e8ae114d2 0x65c537805f01ae) (w 0x21fc354852f00ce 0xc4116857515ee 0x98404081ef050a 0x3a033c07900e6)) (q (w 0x7f4108857b08d2 0x7bc1428031033a 0x93403c82610102 0x14000801d0092) (w 0x1d61118cf080d3 0x124033804700d2 0x740008005050a 0x21fc013817e8093))))) (q (q (q (q (w 0x159400e80051d6e 0x9840ce40278092 0x7404280678482 0x88c02340498092) (w 0x1240d58cf1042e 0x9e00e8005004e 0x674021812902d1 0x9c082826102fe)) (q (w 0x12846824049803a 0x2bb40b3890f0392 0x204039807903c2 0x11c16c82ab033a) (w 0x223414281ef04c2 0x19c024808500ce 0x126013801d0002 0x88c03980790095))) (q (q (w 0x1246788a6f00be 0x4002802702ca 0x600e814b003a 0xd4c13f8c5d0461) (w 0x1d944a3401d9892 0x1b5444788231106 0x2382013c83d092e 0x223c441893d08ea)) (q (w 0x6740da888d0093 0x44c06585651b72 0x13ac470404b85b2 0x219c40f89c510ba) (w 0x12c43f406990ca 0x159400e86a70097 0x1ce00280010196 0xcac692820d07a5)))) (q (q (q (w 0x1594025808d8196 0x41c03986a70196 0x146dc819d034e 0x44c00080cb0aca) (w 0x8542bc83d28097 0x2fc02540738196 0x40028db9033a 0x12e06585650226)) (q (w 0x1e742ee83a90ed1 0x2314471889f014a 0x1a44118049109e 0x36e40ce80c505b2) (w 0x21fc08980cb0aca 0x1a7c201841f0d4e 0x12c0008005144a 0x724446404b8196))) (q (q (w 0x219c2488856813f 0x12c062809e814f 0x36e40ce810705b2 0x406585650d3e) (w 0x5a025c113000a 0x2a641e882300c2 0x216c40f80f116e9 0x20e4430886710ae)) (q (w 0x36e405f819c8157 0x44c00280010aca 0x2202025c0cb0096 0x6d40ce40b18aa2) (w 0x12c3538aed1b72 0x1406581130aca 0x12443f404b8002 0x1a9c2bd846915da)))))))) (q (q (q (q (q (q (q (w 0x6740f0821b1aae 0x984040807905b2 0x19c44681f103de 0x12c00280010a86) (w 0x1a9c0138068816f 0xc400e812910fe 0x5fc44682d9033a 0x19c057810504c2)) (q (w 0x27a00ec5650a86 0x98416c819d0252 0x742a18067020a 0x1fcc31f8880803b) (w 0x2013c887111e 0x2dc0258005003a 0x21f405780b0803b 0x3544447883d01e6))) (q (q (w 0xe94353888715da 0x19c05b801d02ca 0x4002804b0a86 0x312421f8d98803b) (w 0x260422a404b8842 0xd5440283491106 0x6446cc89ff0806 0x9e413382650c4a)) (q (w 0x21fc089819d0556 0x217426a866480cf 0x100c497886710b6 0xc342e4897f1b32) (w 0xc441dc85f10c0e 0x167411289fd0062 0x1a9c2b3806703f6 0xb6408980cb00da)))) (q (q (q (w 0x8c34f804b10fe 0x9bc067883d111a 0x12e0008005003a 0x19e00e80cb0bb6) (w 0x1a613384211b31 0xab4303805b1081 0x25fc1868a1511be 0x89402384211b32)) (q (w 0x1a40ce81fb0b3a 0x44c00080050d3e 0x16e065801d020e 0x2b6c034c8df0c0d) (w 0x8944fe832d0612 0x3140ce81ab0b3a 0x41c033805b0152 0x32c00080050d3e))) (q (q (w 0xdea025c04b0226 0x176c2aa888106c2 0x314079896310fa 0x59408c88871aa2) (w 0x32c06781070096 0x7434f86a703a6 0x600e814b0002 0x216c42e89c50015)) (q (w 0x159c350887f0c5e 0x20f42b28eb70746 0x32c06880eb0017 0xd200ec0050002) (w 0x210c428803589c2 0xee411803b0097 0x21fc07d80d1003a 0x32c2b280051d6e))))) (q (q (q (q (w 0x200ec00101d6 0xa5c4b5405b81a2 0x28c455180890326 0x208c231846b10aa) (w 0x3ac03b80fb00fe 0x32c00e800103a6 0x142c39d406780b6 0x1d6c02d806710fe)) (q (w 0x3ac00e8ba10d7e 0x223a00ec0cb0002 0x323c4118881006a 0xe9407580d101f6) (w 0x16ec06c8c8e806b 0x72014c02901d6 0x217200ec001006a 0x2943e4881f0042))) (q (q (w 0x72010c87f12d6 0xaec38840358d3e 0x1b5c36c814d13e6 0x189442a8727014a) (w 0xd4353883d10fe 0x3ac002808d01f6 0x7406585650002 0x7cc004406780b6)) (q (w 0x3ec03f862508c6 0x407586a700ee 0x19c02d801d0196 0x18bc053406d806a) (w 0xd4036887f107a 0x4075805b00ce 0x1a9c02940358196 0x400e803500cf)))) (q (q (q (w 0x21745c18d9e803b 0x1f241b38153194e 0xdec35f8993014a 0x20f45d0800312d6) (w 0x21fc1d186a10c32 0xc06580388007 0x164403f88890aaa 0x74c07580d118e6)) (q (w 0x1400e800101da 0x1b543b2800c8007 0x21fc42a883d0e4e 0x1a7c0eb8c731046) (w 0x4ac07580030d4e 0xe002801d0002 0x118c2358a311545 0x75c03b807f1046))) (q (q (w 0x7400180010256 0x4075807d00b6 0x2224068801e806b 0xc065800103a6) (w 0x4ac0eb4035806a 0x3ac00b801d0002 0x1a7c00180cb0002 0x462001c05b006a)) (q (w 0x4ac00e800303ae 0x1c401e40038002 0x6740218a6f00be 0x90407d80c3015a) (w 0x76001800100ee 0x7201acc730009 0x2bea00ec02d0d42 0x84402181fd01ba)))))) (q (q (q (q (q (w 0x25cc1154039842e 0x220201ec23d0f4a 0x1b5c4f9888f0206 0x334401e803102a6) (w 0x1aa441e80390356 0xd64411803510fe 0x34407d802d003a 0xc00080eb000a)) (q (w 0xb603b8a78803b 0x3ac012803599a2 0xc00e8171107a 0x20f4050805b0002) (w 0x2a00ec00101d6 0x4075801d00b6 0x13843d8400b800a 0x2184433885b0b96))) (q (q (w 0x208c025862f10c6 0x3adc43f80fb0016 0x40758005111a 0x2e02d801d0aca) (w 0x2ba40ce80c302b1 0xc12080050aca 0x3ec00b4025803a 0x2c02d800101d6)) (q (w 0x2e34f8025003a 0x3ec0e482d902b1 0x16c0018001111a 0x18c028400b8016) (w 0x3ec576816702d2 0x5e00580030002 0xc1400ec0d11101 0x934447888d0aaa)))) (q (q (q (w 0x407d8aed0d42 0x72012c00b074a 0x3ec411888f0206 0x1d6c01483a501d6) (w 0x400b80251742 0x400580670016 0x15ec4b986a88017 0x4f4080861f0186)) (q (w 0x10c10b80ad0486 0x1a2c6cc40178132 0xc06781db00fe 0x3a00ec0010016) (w 0x4109803118e6 0x2bea007c0050006 0x3c06e81db03fa 0x3ec00b801d0d52))) (q (q (w 0x1400580030002 0x20f401680a0801f 0xc10885910af6 0x407580050016) (w 0x90c09e8b7e802f 0x88c10f801d833a 0x2c0008003002e 0x6743d28158804b)) (q (w 0x5c06e82170356 0x140078025008e 0x2c00080b50006 0x5c110801c801f) (w 0x2c002800f0a86 0x2c05a80010006 0x15c2b240018002 0xe00280011c52))))) (q (q (q (q (w 0xcb418586fd13fd 0x8740c0819d048a 0x8cc1d1818d023a 0x6bc124880d0226) (w 0x2e124825b023e 0xe00280010006 0x6741258e650451 0x44c2b28b150afe)) (q (w 0x400181af0196 0x6cc6f7400f800a 0x3c10882390442 0x140008003035e) (w 0x600280010016 0x10646eb892b1105 0xf0c1c783c7061e 0x15f42c2820d00e6))) (q (q (w 0x2fc0da86a5034e 0x31ec0898db5033a 0x32c2b280050002 0xc3c1a38b9c8007) (w 0x15e41da836f0cea 0x2e00282151a1e 0x19b40748b890bb9 0x15fc0098191107a)) (q (w 0x2c018820d0086 0x9940c081b50d4a 0x67405f810704ce 0x463d81131b6a) (w 0x2dcc17f400b800a 0x132007c87f08d6 0x4c0c8883d01d2 0x19d403980310086)))) (q (q (q (w 0xc44195800b001e 0x6043528c7b0006 0x99c13281b51046 0x36d40ce80bf020e) (w 0x1400080cb0aca 0x1e343fd40038226 0x21f41d485f68017 0x1c00c86b70016)) (q (w 0x1abc3b4845512d6 0x2e843a686bf00d6 0x2112003c8ff0f3e 0xc3c1bf8007133e) (w 0x400285870b3e 0x19d2003c8ff0f3e 0x106443f8007169e 0x289444480110806))) (q (q (w 0x99c0c086a5034e 0x36d40ce80bf020e 0x44c00280010aca 0x21a003c0cb0006) (w 0x28c4287846b01e2 0x74c04481931256 0x3c4287400b8196 0x2c010800f9256)) (q (w 0x1c31280890326 0x1a940da88230006 0x67405f81a703a6 0x406585651b6a) (w 0xca001c113000a 0x23c3b487930c16 0x106404180950fc6 0x69c0e9888900ca))))))) (q (q (q (q (q (q (w 0x2fc083826505b2 0x32c2b28db5033a 0x1e08980050002 0x208c00380610041) (w 0x1a940da80dd107a 0x67405f832310fe 0xc4410481131b6a 0x400182070b0a)) (q (w 0x1e00280cb0aca 0x22dc691815b0f7d 0x1e7c5f288d31136 0x2e8447f81930e72) (w 0x4435280cb0432 0x161c188800707ba 0xc103857f0b0a 0x36d40ce80bf034e))) (q (q (w 0x1400080cb0aca 0x6d457640038226 0x15946da819d0d4a 0x408980050196) (w 0x1e06880038006 0x4643f80210095 0x18940088c730015 0x1a7400380fb1046)) (q (w 0xc35280ed01d6 0x1a940298001000a 0x52001c0010006 0x5fc03c80811a6e) (w 0x1e00180050216 0x674005c1290209 0x4e19586db0023 0x11ac17f89b90259)))) (q (q (q (w 0x17cc18689010cea 0x168418883bb027e 0x10c0fb81b30db6 0xa140f781e10d4a) (w 0x24442a40158d3a 0x7dc08240178d36 0x542b28ae9003b 0x14000801310fe)) (q (w 0xa1a009c0070006 0x3c43aa4015812e 0x5600a885b0816 0x84443f819f107a) (w 0xc4685862515ee 0x208c116808100f2 0x7c414281ef0d4a 0xc00280010d3a))) (q (q (w 0x12aa010c013000e 0x15940028c490656 0x8b46858016804b 0x1a740858105107a) (w 0xc000802510fe 0xc13080130042 0x784144819c8027 0x15945748010802f)) (q (w 0x1c0018005002e 0x5413840118026 0x67c668846910fe 0xc468586250422) (w 0x20403c86a51046 0x7c414281ef045a 0xc000869d049a 0x560088013000e))))) (q (q (q (q (w 0x37a450880371d0d 0x1e94018893702a6 0x1afc16c8e97033a 0x189447f87cd1742) (w 0x5e000869d04e2 0x15945748011020a 0x4c00a8003000a 0x1a940004007800e)) (q (w 0x1e0018261000e 0x344639803b10fd 0x14000869d01f6 0x1022008c00701d6) (w 0x2144421881d09c2 0xc401a817c8027 0x3ac5d086bf02a6 0x27cc1e78e8a802b))) (q (q (w 0x9c4466896b002a 0x1a94312824d01d6 0xd1428740158d3a 0x189475080091256) (w 0x3ac3528ba10eb6 0x1d6c009872710fe 0x3ac0558ba10d7e 0x4406880fb002a)) (q (w 0x1e000869d000e 0x35440f080750339 0x7c403c86a50552 0x26402180ac8013) (w 0x2ba400e80d48023 0xc00380090aca 0x352004c0050002 0x1c004801381f6)))) (q (q (q (w 0x4c00182610002 0x295a001c001000e 0x39c444140078086 0x10a431480ff013a) (w 0x11ac3b48bc90cea 0x29439380310032 0x15435f87cd0ec6 0x1a945d088ff10aa)) (q (w 0x2643f883d05b2 0xc442d081ab0656 0x1400180010db6 0x16409b4013822e) (w 0x88c01581d1042a 0x54013883c802b 0x1904231830f00de 0xca46cc8b090cce))) (q (q (w 0x1a9434e8a7f0842 0x42d081ab0db6 0x45c0044015800a 0xdf400a811305f2) (w 0x33c17c80130bb6 0xc13a869d04de 0x1b6c18885a10356 0x140008113033a)) (q (w 0x2eac56a8e848013 0x63c49586bf014a 0x1efc41e8b851742 0xc004814a8027) (w 0x38c402896a8013 0x6445848667107a 0x1dc03f807102ea 0x1a94195800703ae)))))) (q (q (q (q (q (w 0x3b40d5812b01d6 0x1400086db0006 0x4c1118a5c800f 0x199c231887f065a) (w 0x1fc0ba80d11612 0x9d4352869d00ee 0x1b6c076812b03a6 0x1c00281ab0002)) (q (w 0x24089819d0006 0x40407d82f8800f 0x4e000869d019e 0x77a00ac12903ad) (w 0x1c4584883d0c5a 0x3d43d2803100fe 0xc00a81970d4a 0x140008c7300ee))) (q (q (w 0xc00880130362 0x76a008c0070012 0x5c0ac401385f2 0x3ec009819701a2) (w 0x9d400086a50d3a 0x440038009000a 0x15546da40078006 0x540e9819d0b66)) (q (w 0x1e4c07d80050296 0x223c44485cb0fc6 0x1a740038119110e 0x1400182750002) (w 0x2114508801a800f 0x220425a89990eba 0x15dc1ad867508d6 0x164c02183d30a02)))) (q (q (q (w 0x106c0c0840304ea 0x108c312802f10fe 0x66413c86a50872 0x1a74001800702c2) (w 0x3a1a004c0050002 0x25ac400873317de 0xd5441e88051106 0x13a008c87f0322)) (q (w 0x20f40048193001e 0x1ec43f86250022 0x1a9434e802f0846 0x99413081810872) (w 0x66413c882303b2 0x260018001000e 0x1f8c3c980331111 0x2403f8438801f))) (q (q (w 0x260018001000e 0x4644bb80c5155d 0x1c12185930012 0x1a8c00080030d4a) (w 0x60c68540038002 0x84405981f103de 0x28c0f1869d0546 0x6bc6a0829f1792)) (q (w 0x2d2400180050002 0x7a000c0050006 0x8c3548141008a 0x33c13781791112) (w 0x44c0a780cb03a6 0xc82001c001000a 0xe1434589ff13be 0x9bc00181dd15f6))))) (q (q (q (q (w 0x53c0ce8aa5019e 0x24c43f80050226 0x1e9408240038002 0x9043544007808a) (w 0x722004c0930082 0x1e40ae854b11e2 0x5640f882d90102 0x1040058241111a)) (q (w 0x400180090126 0x1041208085000a 0x1400080030126 0x3a001c0030296) (w 0x74c30f80098aaa 0x90c0ec826104ce 0x66c0a782750116 0x400280030332))) (q (q (w 0x2e07b80008007 0xe00080f70005 0x24ac39c83af1129 0xfc3df8dd71742) (w 0x1a94040835b0062 0x7c40f08a1b050a 0x44c003869d02b2 0x712008c0930082)) (q (w 0x2bc0e54013807e 0xc34e80110d4a 0x104089800b000e 0x4600280010126) (w 0x26c094813b02e5 0x440b2815f020a 0x104089800b0026 0x460008093000a)))) (q (q (q (w 0x36d42aa81d3001d 0x9d4001869d033a 0x3e08980050022 0x4e0b28e3b0709) (w 0x74c007800902c1 0x4413a80030d3a 0x3dc008814b000a 0xb6402440038002)) (q (w 0x21fc0ac81e10d4e 0x24c02081130482 0xb6409481c88013 0x240578241020a) (w 0x104089888d000e 0x9a40e440078126 0x41403c82d90252 0x2234003816502ba))) (q (q (w 0x44c120800b0d46 0x404980050082 0x1a40f640078006 0x114196830915b6) (w 0x7ec2ce822513fa 0x24c089819d0356 0x1c34f86a30182 0x260018001000a)) (q (w 0x400480f70295 0x264c0064009800e 0x31441186a71742 0x24c43f819903b2) (w 0x1c34f86a30012 0x31400980030002 0x400386a703b2 0x3dc00481990006))))))))) (q (w 0x1402e80038002 0x140008003122e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h32 h55 h59 h61 h67 h73 h95 h96 h97 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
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
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u87 := (R (R (R Z4019 u23 23) u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z3918,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,(R u82 Z1115 82),Z2063,(R u128 Z2899 128)⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R (R Z4069 u32 32) u96 96),(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,Z1375,Z2239,(R (R Z3199 u61 61) u64 64)⟩,⟨(R u73 Z645 73),(R (R Z1574 u23 23) u32 32),Z2364,Z3572⟩,⟨Z808,(R u34 Z1906 34),(R Z2643 u119 119),Z3787⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3945,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u87 Z1212 87),(R u73 Z2106 73),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z529,Z4113,Z529,Z529⟩,Z1428,Z2267,(R u128 (R u127 Z3293 127) 128)⟩,⟨Z687,(R Z1768 u33 33),(R u63 Z2392 63),Z3637⟩,⟨Z926,Z1955,Z2682,Z3828⟩⟩,⟨⟨⟨Z335,Z3970,Z335,Z335⟩,Z1268,(R u98 Z2158 98),Z2994⟩,⟨⟨Z573,Z4137,Z573,Z573⟩,(R Z1470 u61 61),Z2320,Z3339⟩,⟨Z724,(R u34 Z1811 34),(R Z2461 u64 64),Z3704⟩,⟨(R u82 Z999 82),(R (R Z2008 u111 111) u119 119),(R (R Z2748 u119 119) u125 125),Z3860⟩⟩,⟨⟨⟨Z399,Z4045,Z399,Z399⟩,(R u82 Z1328 82),(R Z2218 u111 111),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z613,Z4166,Z613,Z613⟩,Z1519,Z2339,Z3488⟩,⟨(R (R Z775 u95 95) u111 111),Z1866,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3749⟩,⟨Z1058,Z2031,Z2782,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z3925 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u87 Z1158 87),Z2070,Z2912⟩,⟨⟨(R u73 Z489 73),(R (R Z4075 u32 32) u96 96),(R u73 Z489 73),(R u73 Z489 73)⟩,(R (R Z1392 u95 95) u123 123),Z2247,(R u128 Z3215 128)⟩,⟨(R u73 Z651 73),(R u98 Z1735 98),Z2371,Z3582⟩,⟨Z816,(R u34 Z1917 34),Z2652,Z3799⟩⟩,⟨⟨⟨Z287,Z3951,Z287,Z287⟩,Z1224,(R u34 Z2119 34),Z2965⟩,⟨⟨(R Z536 u9 9),Z4119,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1440,Z2273,(R u128 (R Z3316 u96 96) 128)⟩,⟨Z706,Z1780,(R u63 Z2399 63),Z3644⟩,⟨(R u87 Z948 87),Z1965,(R Z2699 u114 114),Z3835⟩⟩,⟨⟨⟨Z353,Z3976,Z353,Z353⟩,(R u73 Z1277 73),Z2166,Z3001⟩,⟨⟨Z597,Z4153,Z597,Z597⟩,Z1479,(R (R Z2326 u111 111) u125 125),Z3399⟩,⟨Z736,(R u98 Z1828 98),Z2476,Z3719⟩,⟨(R u82 Z1009 82),Z2013,Z2753,Z3866⟩⟩,⟨⟨⟨Z403,(R (R Z4050 u32 32) u96 96),Z403,Z403⟩,Z1337,(R (R Z2222 u111 111) u123 123),(R u128 Z3110 128)⟩,⟨Z617,Z1534,Z2344,Z3496⟩,⟨Z779,(R Z1874 u33 33),Z2597,Z3760⟩,⟨(R u18 Z1077 18),Z2041,Z2789,Z3895⟩⟩⟩,⟨⟨⟨⟨Z185,Z3931,Z185,Z185⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),Z2091,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z498,Z4103,Z498,Z498⟩,Z1403,Z2254,(R u128 Z3219 128)⟩,⟨Z660,Z1746,Z2377,Z3595⟩,⟨(R Z827 u96 96),(R u98 Z1936 98),Z2656,Z3805⟩⟩,⟨⟨⟨Z300,Z3957,Z300,Z300⟩,Z1242,(R u34 Z2131 34),Z2971⟩,⟨⟨Z544,Z4124,Z544,Z544⟩,(R Z1446 u96 96),Z2285,Z3321⟩,⟨Z716,(R (R Z1796 u67 67) u97 97),Z2446,Z3680⟩,⟨(R (R Z967 u67 67) u81 81),(R Z1983 u55 55),(R (R Z2721 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨Z373,Z3980,Z373,Z373⟩,(R u18 Z1297 18),Z2185,(R Z3016 u114 114)⟩,⟨⟨Z603,Z4157,Z603,Z603⟩,(R (R Z1495 u95 95) u125 125),Z2330,Z3449⟩,⟨Z747,(R u98 Z1838 98),(R u128 Z2481 128),Z3726⟩,⟨Z1021,Z2017,Z2761,Z3875⟩⟩,⟨⟨⟨(R u73 (R u65 Z437 65) 73),Z4056,(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,Z1349,Z2227,(R u128 Z3116 128)⟩,⟨Z622,Z1546,Z2354,Z3517⟩,⟨Z786,Z1881,(R Z2618 u59 59),Z3764⟩,⟨(R u18 Z1089 18),Z2045,(R Z2804 u114 114),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z3938,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1182,(R u73 Z2097 73),Z2946⟩,⟨⟨Z518,Z4109,Z518,Z518⟩,(R Z1415 u32 32),Z2258,(R u63 Z3246 63)⟩,⟨Z674,Z1763,Z2381,Z3620⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),(R Z2673 u50 50),Z3813⟩⟩,⟨⟨⟨Z315,Z3964,Z315,Z315⟩,Z1262,(R u98 Z2148 98),(R Z2989 u50 50)⟩,⟨⟨(R u73 Z551 73),Z4131,(R u73 Z551 73),(R u73 Z551 73)⟩,Z1455,(R Z2300 u61 61),Z3328⟩,⟨Z720,(R u34 Z1801 34),(R Z2456 u64 64),Z3686⟩,⟨(R u18 Z983 18),Z1991,Z2733,Z3849⟩⟩,⟨⟨⟨Z384,Z4039,Z384,Z384⟩,(R u82 Z1316 82),(R Z2196 u59 59),Z3086⟩,⟨⟨Z607,Z4162,Z607,Z607⟩,Z1500,Z2335,Z3463⟩,⟨Z752,Z1850,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3738⟩,⟨(R (R Z1044 u17 17) u23 23),Z2021,Z2773,Z3879⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),Z4063,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,(R Z1366 u59 59),Z2231,Z3194⟩,⟨Z633,(R Z1552 u96 96),Z2359,Z3547⟩,⟨Z795,(R (R Z1901 u69 69) u97 97),Z2630,Z3773⟩,⟨(R u82 Z1108 82),Z2053,(R (R Z2881 u55 55) u64 64),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z3919,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1119 82),Z2064,(R u128 Z2900 128)⟩,⟨⟨(R u73 Z455 73),(R (R Z4070 u32 32) u96 96),(R u73 Z455 73),(R u73 Z455 73)⟩,(R Z1388 u95 95),Z2240,(R (R Z3200 u61 61) u64 64)⟩,⟨Z647,(R u34 Z1719 34),Z2365,Z3575⟩,⟨Z810,(R u34 Z1910 34),(R (R Z2645 u119 119) u123 123),Z3789⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z3946 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u87 Z1214 87),(R u73 Z2109 73),(R Z2962 u123 123)⟩,⟨⟨Z530,Z4114,Z530,Z530⟩,Z1429,Z2268,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z694,(R Z1769 u33 33),(R u63 Z2394 63),Z3639⟩,⟨Z937,Z1958,Z2692,Z3829⟩⟩,⟨⟨⟨(R u87 Z336 87),Z3971,(R u87 Z336 87),(R u87 Z336 87)⟩,(R u73 Z1271 73),(R u98 Z2160 98),Z2995⟩,⟨⟨Z575,Z4138,Z575,Z575⟩,(R Z1471 u61 61),(R (R Z2323 u111 111) u125 125),Z3341⟩,⟨Z726,(R u34 Z1813 34),(R u128 Z2473 128),Z3706⟩,⟨(R u82 Z1000 82),(R (R Z2009 u111 111) u119 119),(R Z2749 u119 119),Z3861⟩⟩,⟨⟨⟨Z400,Z4046,Z400,Z400⟩,(R u82 Z1329 82),(R (R Z2219 u111 111) u123 123),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z614,Z4167,Z614,Z614⟩,Z1520,Z2341,Z3489⟩,⟨(R (R Z776 u95 95) u111 111),Z1867,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3756⟩,⟨(R u87 Z1064 87),Z2033,Z2783,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3928,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u87 Z1161 87),Z2076,Z2920⟩,⟨⟨(R u73 Z492 73),(R (R Z4076 u32 32) u96 96),(R u73 Z492 73),(R u73 Z492 73)⟩,(R (R Z1393 u95 95) u123 123),Z2250,(R u128 Z3216 128)⟩,⟨Z654,(R u98 Z1736 98),Z2374,Z3585⟩,⟨Z818,(R u34 Z1918 34),Z2653,Z3800⟩⟩,⟨⟨⟨Z288,Z3952,Z288,Z288⟩,(R Z1234 u96 96),(R u34 Z2122 34),Z2966⟩,⟨⟨(R u73 Z539 73),Z4120,(R u73 Z539 73),(R u73 Z539 73)⟩,(R Z1442 u96 96),Z2275,Z3317⟩,⟨Z707,Z1789,(R u63 Z2401 63),Z3651⟩,⟨(R u87 Z950 87),Z1971,Z2700,Z3837⟩⟩,⟨⟨⟨Z361,Z3977,Z361,Z361⟩,(R u73 Z1280 73),Z2170,Z3007⟩,⟨⟨Z598,Z4154,Z598,Z598⟩,Z1481,(R Z2327 u125 125),Z3422⟩,⟨Z738,(R u98 Z1829 98),(R u128 Z2477 128),Z3721⟩,⟨(R u82 Z1010 82),Z2014,Z2755,Z3868⟩⟩,⟨⟨⟨Z404,Z4053,Z404,Z404⟩,Z1341,Z2223,Z3113⟩,⟨Z618,Z1535,Z2345,Z3498⟩,⟨Z781,(R Z1875 u33 33),Z2598,Z3761⟩,⟨(R u18 Z1081 18),Z2042,(R Z2800 u114 114),Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3934,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),Z2093,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z511 u66 66),Z4104,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1404,Z2255,Z3222⟩,⟨(R u73 Z663 73),Z1751,Z2378,Z3596⟩,⟨(R Z829 u96 96),(R u98 Z1937 98),Z2664,Z3806⟩⟩,⟨⟨⟨Z302,Z3958,Z302,Z302⟩,Z1248,(R u34 Z2134 34),Z2972⟩,⟨⟨Z545,Z4127,Z545,Z545⟩,Z1447,Z2294,Z3323⟩,⟨Z717,(R (R Z1798 u67 67) u97 97),Z2448,Z3682⟩,⟨(R u18 Z972 18),(R Z1984 u55 55),(R (R Z2722 u55 55) u61 61),Z3842⟩⟩,⟨⟨⟨Z375,Z4034,Z375,Z375⟩,(R u18 Z1299 18),(R Z2191 u59 59),(R Z3017 u114 114)⟩,⟨⟨Z604,Z4158,Z604,Z604⟩,(R (R Z1496 u95 95) u125 125),Z2331,Z3456⟩,⟨Z748,(R u98 Z1839 98),(R Z2483 u111 111),Z3733⟩,⟨Z1023,Z2018,Z2762,Z3876⟩⟩,⟨⟨⟨(R u73 (R u65 Z440 65) 73),Z4059,(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,Z1355,Z2228,Z3117⟩,⟨Z627,(R Z1548 u96 96),Z2356,Z3524⟩,⟨Z788,Z1886,(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨(R u18 Z1094 18),Z2046,(R Z2805 u114 114),(R (R Z3903 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z3939,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1201,(R u73 Z2100 73),Z2948⟩,⟨⟨Z519,Z4110,Z519,Z519⟩,(R Z1420 u32 32),Z2259,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z675,Z1764,(R u63 Z2385 63),Z3632⟩,⟨(R u82 Z910 82),(R u98 Z1944 98),Z2679,Z3816⟩⟩,⟨⟨⟨Z318,Z3965,Z318,Z318⟩,(R u73 Z1264 73),(R u98 Z2151 98),(R Z2990 u50 50)⟩,⟨⟨(R u73 Z554 73),Z4132,(R u73 Z554 73),(R u73 Z554 73)⟩,Z1458,(R Z2302 u61 61),Z3333⟩,⟨Z721,(R u34 Z1802 34),(R Z2458 u64 64),Z3688⟩,⟨(R u18 Z985 18),Z1997,Z2736,Z3854⟩⟩,⟨⟨⟨Z386,Z4040,Z386,Z386⟩,(R u82 Z1319 82),Z2198,Z3087⟩,⟨⟨Z610,Z4163,Z610,Z610⟩,Z1507,Z2336,Z3464⟩,⟨Z755,Z1852,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3739⟩,⟨(R (R Z1046 u17 17) u23 23),Z2025,(R Z2776 u50 50),Z3880⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),Z4064,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,(R Z1367 u59 59),Z2232,Z3195⟩,⟨Z634,(R u63 Z1566 63),Z2361,Z3559⟩,⟨Z804,(R (R Z1903 u69 69) u97 97),Z2636,Z3774⟩,⟨(R u82 Z1109 82),Z2055,(R (R Z2883 u55 55) u64 64),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z3923,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1120 82),Z2065,(R u128 Z2903 128)⟩,⟨⟨(R u73 Z486 73),(R (R Z4073 u32 32) u96 96),(R u73 Z486 73),(R u73 Z486 73)⟩,(R (R Z1389 u95 95) u123 123),Z2242,(R (R Z3201 u61 61) u64 64)⟩,⟨Z648,(R u34 Z1723 34),Z2368,Z3578⟩,⟨Z812,(R u34 Z1911 34),(R (R Z2646 u119 119) u123 123),Z3791⟩⟩,⟨⟨⟨Z249,Z3949,Z249,Z249⟩,(R u87 Z1215 87),(R Z2111 u97 97),(R Z2963 u125 125)⟩,⟨⟨Z531,Z4115,Z531,Z531⟩,Z1430,Z2269,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z695,Z1777,(R u63 Z2396 63),Z3641⟩,⟨(R (R Z938 u17 17) u23 23),Z1959,(R Z2695 u114 114),Z3830⟩⟩,⟨⟨⟨(R u87 Z346 87),Z3972,(R u87 Z346 87),(R u87 Z346 87)⟩,(R u73 Z1273 73),(R u98 Z2161 98),Z2997⟩,⟨⟨Z584,Z4139,Z584,Z584⟩,(R Z1473 u61 61),(R Z2324 u111 111),Z3385⟩,⟨Z729,(R u98 Z1826 98),Z2474,Z3716⟩,⟨(R u82 Z1007 82),(R (R Z2010 u111 111) u119 119),(R (R Z2750 u119 119) u125 125),Z3863⟩⟩,⟨⟨⟨Z401,Z4048,Z401,Z401⟩,(R u82 Z1331 82),(R Z2220 u123 123),(R (R Z3096 u59 59) u64 64)⟩,⟨Z615,Z1532,Z2342,Z3491⟩,⟨Z777,Z1868,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3758⟩,⟨(R (R Z1074 u69 69) u81 81),Z2039,Z2787,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3929,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u87 Z1167 87),(R (R Z2088 u9 9) u33 33),Z2922⟩,⟨⟨(R u73 Z495 73),(R (R Z4077 u32 32) u96 96),(R u73 Z495 73),(R u73 Z495 73)⟩,Z1394,Z2252,(R u128 Z3217 128)⟩,⟨(R u73 Z656 73),(R u98 Z1739 98),Z2375,Z3589⟩,⟨Z821,(R u34 Z1922 34),Z2654,Z3801⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3955,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1235,(R u34 Z2125 34),Z2968⟩,⟨⟨(R u73 Z541 73),Z4122,(R u73 Z541 73),(R u73 Z541 73)⟩,(R Z1443 u96 96),Z2276,Z3318⟩,⟨Z709,(R (R Z1794 u67 67) u97 97),(R u63 Z2402 63),Z3661⟩,⟨Z952,(R Z1979 u55 55),Z2706,Z3839⟩⟩,⟨⟨⟨Z362,Z3978,Z362,Z362⟩,Z1288,Z2172,(R Z3013 u114 114)⟩,⟨⟨Z599,Z4155,Z599,Z599⟩,Z1490,(R (R Z2328 u111 111) u125 125),Z3439⟩,⟨Z741,(R u98 Z1836 98),Z2479,Z3722⟩,⟨(R u82 Z1011 82),Z2015,Z2756,Z3873⟩⟩,⟨⟨⟨Z405,Z4054,Z405,Z405⟩,Z1343,Z2224,(R u128 Z3114 128)⟩,⟨Z620,Z1536,Z2348,Z3500⟩,⟨Z782,(R Z1877 u33 33),(R (R Z2615 u55 55) u59 59),Z3762⟩,⟨(R u18 Z1083 18),Z2043,(R Z2801 u114 114),Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3935,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),(R u73 Z2094 73),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z512,Z4105,Z512,Z512⟩,Z1410,Z2256,Z3223⟩,⟨(R Z668 u69 69),Z1752,Z2379,Z3606⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1938 98),Z2665,Z3808⟩⟩,⟨⟨⟨Z307,Z3959,Z307,Z307⟩,(R (R Z1256 u9 9) u17 17),(R u34 Z2137 34),Z2977⟩,⟨⟨Z548,Z4128,Z548,Z548⟩,Z1452,(R Z2297 u61 61),Z3325⟩,⟨Z718,Z1799,Z2450,Z3683⟩,⟨(R u18 Z974 18),Z1985,(R (R Z2724 u55 55) u61 61),Z3847⟩⟩,⟨⟨⟨Z377,(R (R Z4035 u32 32) u96 96),Z377,Z377⟩,(R u18 Z1303 18),(R Z2193 u59 59),Z3071⟩,⟨⟨Z605,Z4160,Z605,Z605⟩,(R (R Z1497 u95 95) u125 125),Z2332,Z3460⟩,⟨Z749,(R u98 Z1840 98),Z2488,Z3735⟩,⟨Z1032,Z2019,Z2767,Z3877⟩⟩,⟨⟨⟨(R u73 (R u65 Z441 65) 73),Z4060,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,(R Z1363 u59 59),Z2229,(R Z3121 u123 123)⟩,⟨Z628,(R Z1549 u96 96),Z2357,Z3525⟩,⟨Z790,Z1892,(R (R Z2620 u55 55) u59 59),Z3769⟩,⟨(R u82 Z1103 82),Z2047,Z2859,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z3940,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1203 u23 23) u32 32),Z2102,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z521,Z4111,Z521,Z521⟩,Z1423,Z2262,(R u128 (R u127 Z3291 127) 128)⟩,⟨Z677,Z1765,(R u63 Z2388 63),Z3633⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1948 98),Z2680,Z3823⟩⟩,⟨⟨⟨(R Z323 u23 23),(R (R Z3966 u32 32) u96 96),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1265,(R u98 Z2154 98),(R Z2991 u50 50)⟩,⟨⟨Z557,Z4135,Z557,Z557⟩,Z1464,Z2307,Z3335⟩,⟨Z722,(R u34 Z1803 34),(R Z2459 u64 64),Z3691⟩,⟨(R u82 Z997 82),(R (R Z2005 u111 111) u119 119),Z2745,Z3858⟩⟩,⟨⟨⟨Z387,Z4041,Z387,Z387⟩,(R u82 Z1323 82),Z2205,Z3091⟩,⟨⟨Z611,Z4164,Z611,Z611⟩,Z1509,Z2337,Z3465⟩,⟨(R (R Z773 u95 95) u111 111),Z1854,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3741⟩,⟨(R u87 Z1051 87),Z2026,(R Z2778 u50 50),Z3881⟩⟩,⟨⟨⟨(R u73 (R u65 Z449 65) 73),(R (R Z4067 u32 32) u96 96),(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,Z1369,Z2233,Z3196⟩,⟨(R Z639 u9 9),(R u63 Z1569 63),Z2362,Z3560⟩,⟨Z805,(R (R Z1904 u69 69) u97 97),(R (R Z2641 u119 119) u123 123),Z3784⟩,⟨(R u82 Z1113 82),Z2056,(R (R Z2884 u55 55) u64 64),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z101 1),Z3924,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u87 Z1156 87),Z2067,(R Z2908 u119 119)⟩,⟨⟨(R u73 Z488 73),(R (R Z4074 u32 32) u96 96),(R u73 Z488 73),(R u73 Z488 73)⟩,(R (R Z1390 u95 95) u123 123),Z2243,(R u128 Z3214 128)⟩,⟨(R u73 Z650 73),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2370,Z3579⟩,⟨Z814,(R u34 Z1916 34),Z2647,Z3793⟩⟩,⟨⟨⟨Z261,Z3950,Z261,Z261⟩,(R u87 Z1218 87),Z2117,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z532,Z4118,Z532,Z532⟩,Z1436,Z2271,(R u128 (R u127 Z3298 127) 128)⟩,⟨Z701,Z1778,(R u63 Z2398 63),Z3642⟩,⟨(R (R Z940 u17 17) u23 23),Z1962,(R Z2697 u114 114),Z3833⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3975,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1274,(R u98 Z2163 98),Z2998⟩,⟨⟨Z588,Z4140,Z588,Z588⟩,Z1478,(R (R Z2325 u111 111) u125 125),Z3397⟩,⟨Z735,(R u98 Z1827 98),(R u128 Z2475 128),Z3718⟩,⟨(R u82 Z1008 82),Z2011,(R (R Z2752 u119 119) u125 125),Z3864⟩⟩,⟨⟨⟨Z402,Z4049,Z402,Z402⟩,(R u82 Z1332 82),(R (R Z2221 u111 111) u123 123),(R u128 Z3109 128)⟩,⟨Z616,Z1533,Z2343,Z3495⟩,⟨Z778,Z1872,Z2594,Z3759⟩,⟨Z1076,Z2040,Z2788,Z3886⟩⟩⟩,⟨⟨⟨⟨Z184,Z3930,Z184,Z184⟩,(R (R u87 Z1176 87) u95 95),(R (R Z2089 u9 9) u33 33),Z2932⟩,⟨⟨Z497,(R (R Z4078 u32 32) u96 96),Z497,Z497⟩,Z1398,Z2253,(R u128 Z3218 128)⟩,⟨(R u73 Z657 73),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2376,Z3591⟩,⟨(R Z826 u96 96),(R u98 Z1932 98),Z2655,Z3803⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3956,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1239,(R u34 Z2128 34),Z2969⟩,⟨⟨(R u73 Z542 73),Z4123,(R u73 Z542 73),(R u73 Z542 73)⟩,(R Z1445 u96 96),Z2281,Z3319⟩,⟨Z713,(R (R Z1795 u67 67) u97 97),Z2435,Z3670⟩,⟨(R u87 Z961 87),(R Z1982 u55 55),Z2710,Z3840⟩⟩,⟨⟨⟨Z363,Z3979,Z363,Z363⟩,(R u18 Z1290 18),Z2174,(R Z3015 u114 114)⟩,⟨⟨Z600,Z4156,Z600,Z600⟩,(R Z1494 u95 95),Z2329,Z3445⟩,⟨Z746,(R u98 Z1837 98),(R u128 Z2480 128),Z3724⟩,⟨(R u82 Z1012 82),Z2016,Z2757,Z3874⟩⟩,⟨⟨⟨(R u73 (R u65 Z434 65) 73),Z4055,(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,Z1344,Z2226,(R u128 Z3115 128)⟩,⟨Z621,Z1545,Z2351,Z3506⟩,⟨Z784,Z1880,(R (R Z2616 u55 55) u59 59),Z3763⟩,⟨(R u18 Z1087 18),Z2044,(R Z2802 u114 114),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z3936,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2096,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z517,Z4108,Z517,Z517⟩,Z1414,Z2257,(R Z3228 u125 125)⟩,⟨Z671,Z1754,Z2380,Z3613⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),(R Z2671 u50 50),Z3809⟩⟩,⟨⟨⟨Z309,Z3960,Z309,Z309⟩,(R (R Z1260 u9 9) u17 17),(R u98 Z2145 98),Z2978⟩,⟨⟨(R u73 Z550 73),Z4129,(R u73 Z550 73),(R u73 Z550 73)⟩,Z1453,(R Z2299 u61 61),Z3327⟩,⟨Z719,(R u34 Z1800 34),Z2453,Z3684⟩,⟨(R u18 Z981 18),Z1988,(R (R Z2726 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨Z382,Z4038,Z382,Z382⟩,(R u18 Z1306 18),(R Z2195 u59 59),Z3085⟩,⟨⟨Z606,Z4161,Z606,Z606⟩,(R (R Z1499 u95 95) u125 125),Z2333,Z3462⟩,⟨Z750,(R u98 Z1841 98),Z2499,Z3737⟩,⟨Z1043,Z2020,Z2768,Z3878⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),Z4061,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,(R Z1364 u59 59),Z2230,Z3177⟩,⟨Z632,(R Z1550 u96 96),Z2358,Z3546⟩,⟨Z792,(R (R Z1900 u69 69) u97 97),Z2623,Z3771⟩,⟨(R u82 Z1107 82),Z2052,(R (R Z2880 u55 55) u64 64),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),Z3944,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u87 Z1211 87),(R u73 Z2103 73),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z522,Z4112,Z522,Z522⟩,Z1424,Z2265,(R u128 (R u127 Z3292 127) 128)⟩,⟨Z680,Z1766,(R u63 Z2390 63),Z3635⟩,⟨Z917,(R u98 Z1949 98),Z2681,Z3826⟩⟩,⟨⟨⟨(R u87 Z334 87),Z3969,(R u87 Z334 87),(R u87 Z334 87)⟩,(R u73 Z1267 73),(R u98 Z2157 98),Z2992⟩,⟨⟨Z565,Z4136,Z565,Z565⟩,(R Z1469 u61 61),Z2311,Z3337⟩,⟨Z723,(R u34 Z1810 34),(R Z2460 u64 64),Z3697⟩,⟨(R u82 Z998 82),(R Z2006 u111 111),(R (R Z2747 u119 119) u125 125),Z3859⟩⟩,⟨⟨⟨Z392,Z4044,Z392,Z392⟩,(R u82 Z1325 82),(R (R Z2217 u111 111) u123 123),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z612,Z4165,Z612,Z612⟩,Z1510,Z2338,Z3467⟩,⟨(R (R Z774 u95 95) u111 111),Z1860,Z2525,Z3745⟩,⟨(R u87 Z1053 87),Z2028,Z2781,Z3882⟩⟩,⟨⟨⟨(R u73 (R u65 Z450 65) 73),(R (R Z4068 u32 32) u96 96),(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,Z1370,Z2235,(R (R Z3198 u61 61) u64 64)⟩,⟨(R Z643 u9 9),(R u63 Z1572 63),Z2363,Z3561⟩,⟨Z807,Z1905,(R (R Z2642 u119 119) u123 123),Z3786⟩,⟨(R u82 Z1114 82),Z2060,(R u128 Z2896 128),Z3917⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
