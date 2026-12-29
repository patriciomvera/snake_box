import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 120410416439435) (lf 3162391) (lf 2064451)) (node (lf 10268893331) (lf 14698586323) (lf 3441003) (lf 10268893331)) (node (lf 102816082649227) (lf 53332555800657) (lf 15369175064) (lf 102816082649227)) (node (lf 67623924949035) (lf 132506990739664) (lf 128654538260526) (lf 67623924949035))) (node (node (lf 4765048839) (lf 15906480331) (lf 3506479) (lf 128657491050586)) (node (lf 1253521) (lf 1728711) (lf 3277173) (lf 1253521)) (node (lf 11142112669538808283150) (lf 1908965) (lf 14631010394) (lf 11142112669538808283150)) (node (lf 12953526449) (lf 66528305946681) (lf 933942) (lf 12953526449))) (node (node (lf 9731956871) (lf 936862535504150670) (lf 3195205) (lf 15705350250)) (node (lf 1368227) (lf 14564270233) (lf 3506559) (lf 1368227)) (node (lf 132503030849681) (lf 131957033566376) (lf 1597475) (lf 132503030849681)) (node (lf 1745101) (lf 139104597410012) (lf 16912957498) (lf 1745101))) (node (node (lf 1204243) (lf 132505178595533) (lf 3391835) (lf 15704457322)) (node (lf 56628540137479) (lf 123709890977997) (lf 128652524994576) (lf 56628540137479)) (node (lf 11437260579666835947542) (lf 139104396091627) (lf 1335410) (lf 11437260579666835947542)) (node (lf 7047159881) (lf 3195139) (lf 14631329882) (lf 7047159881)))) (node (node (node (lf 1597575) (lf 8634004080183119200394) (lf 3227941) (lf 13825253454)) (node (lf 1237127) (lf 7852433491) (lf 3309933) (lf 1237127)) (node (lf 6862972516324592599178) (lf 12987084341976450662480) (lf 10201481240) (lf 6862972516324592599178)) (node (lf 1532074) (lf 67627817787491) (lf 16912859182) (lf 1532074))) (node (node (lf 11208417415) (lf 1695823) (lf 3408183) (lf 16913219674)) (node (lf 1843345) (lf 1777753) (lf 3375481) (lf 1843345)) (node (lf 96768768688294) (lf 56631493189671) (lf 15704752234) (lf 96768768688294)) (node (lf 614467) (lf 13872528070710125068344) (lf 12482797626) (lf 614467))) (node (node (lf 113811198713999) (lf 1712209) (lf 3342661) (lf 1876082)) (node (lf 19596607522) (lf 6241869899) (lf 10939924496) (lf 19596607522)) (node (lf 8855234388183685070992) (lf 13355992207901063921706) (lf 13825761358) (lf 8855234388183685070992)) (node (lf 1630279) (lf 1007711) (lf 119859653066816) (lf 1630279))) (node (node (lf 5570453523) (lf 123709085573265) (lf 3473761) (lf 16913399920)) (node (lf 12416524455) (lf 139103053766813) (lf 16912613392) (lf 12416524455)) (node (lf 35737953558553) (lf 139104396091597) (lf 2064547) (lf 35737953558553)) (node (lf 14564335817) (lf 3326211) (lf 1597541) (lf 14564335817)))) (node (node (node (lf 1335443) (lf 7315497035) (lf 3211559) (lf 131955220676686)) (node (lf 6107389971) (lf 16443416787) (lf 3441009) (lf 6107389971)) (node (lf 11879686315) (lf 106994141370980030466244642) (lf 1335452) (lf 11879686315)) (node (lf 4362592315) (lf 13651140116928103333938) (lf 1597494) (lf 4362592315))) (node (node (lf 13624270987) (lf 12322848423588720623686) (lf 3350935) (lf 128657893703776)) (node (lf 15101075613) (lf 66526963769417) (lf 3187075) (lf 15101075613)) (node (lf 1450033) (lf 1612345298024710182) (lf 2064540) (lf 1450033)) (node (lf 1663171) (lf 8255332411) (lf 123157785346106) (lf 1663171))) (node (node (lf 11745222791) (lf 53331750412305) (lf 3359055) (lf 2064613)) (node (lf 1876137) (lf 14765744338) (lf 105562780467216) (lf 1876137)) (node (lf 63225610002451) (lf 129758144512202) (lf 15033720928) (lf 63225610002451)) (node (lf 12027736542807803314182) (lf 8658034801) (lf 12885737536) (lf 12027736542807803314182))) (node (node (lf 14161436819) (lf 8265082710607389065360) (lf 3359079) (lf 14161436819)) (node (lf 15637881001) (lf 139103053652125) (lf 10200989720) (lf 15637881001)) (node (lf 106115288703129) (lf 9298240007367613317292) (lf 11677491246) (lf 106115288703129)) (node (lf 1663051) (lf 3482023) (lf 15704342595) (lf 1663051)))) (node (node (node (lf 2617368583) (lf 7315628109) (lf 3359023) (lf 123159932829786)) (node (lf 1286297) (lf 9003002018649834406036) (lf 3539313) (lf 1286297)) (node (lf 26941189349391) (lf 860261) (lf 12886179904) (lf 26941189349391)) (node (lf 4228309039) (lf 138554908639412) (lf 1876022) (lf 4228309039))) (node (node (lf 43433863553039) (lf 114912858300615) (lf 3506497) (lf 16913268832)) (node (lf 319523) (lf 15101272277) (lf 3383707) (lf 319523)) (node (lf 62126769446929) (lf 66527500755017) (lf 12482723875) (lf 62126769446929)) (node (lf 1679555) (lf 139104597410012) (lf 128655343566906) (lf 1679555))) (node (node (lf 44533509398543) (lf 62127843418129) (lf 3490127) (lf 983142)) (node (lf 1026919682631073954) (lf 1810525) (lf 119856431841296) (lf 1026919682631073954)) (node (lf 12148170901) (lf 1941613) (lf 15704809578) (lf 12148170901)) (node (lf 1646665) (lf 8657969217) (lf 12885884992) (lf 1646665))) (node (node (lf 1237015) (lf 1728595) (lf 3211625) (lf 1237015)) (node (lf 1342104577880973346) (lf 6510338139) (lf 13087473688) (lf 1342104577880973346)) (node (lf 105565532782744) (lf 13577380161132188991536) (lf 123156980039726) (lf 105565532782744)) (node (lf 120410416455883) (lf 3293453) (lf 933955) (lf 120410416455883))))) (node (node (node (node (lf 1138823) (lf 129206509461643) (lf 3293463) (lf 2064579)) (node (lf 1253527) (lf 14295916691) (lf 3457387) (lf 1253527)) (node (lf 129205167055019) (lf 106390194929471084095537232) (lf 10201382936) (lf 129205167055019)) (node (lf 12550815914) (lf 132506990739632) (lf 131953073193006) (lf 12550815914))) (node (node (lf 9597689991) (lf 14832771277) (lf 3522863) (lf 131956025983066)) (node (lf 1581209) (lf 1728663) (lf 3309941) (lf 1581209)) (node (lf 97318524510351) (lf 1941733) (lf 15033663584) (lf 97318524510351)) (node (lf 12953518256) (lf 66527500640313) (lf 983094) (lf 12953518256))) (node (node (lf 113809185431687) (lf 114363102478478) (lf 3227973) (lf 16107044965)) (node (lf 1400995) (lf 1008925627771322520) (lf 3539327) (lf 1400995)) (node (lf 132504104607917) (lf 128108407095464) (lf 1335363) (lf 132504104607917)) (node (lf 1876173) (lf 1056891) (lf 12885450816) (lf 1876173))) (node (node (lf 188435) (lf 123709085573321) (lf 3318163) (lf 16913350762)) (node (lf 10847144907794593103878) (lf 139103322218715) (lf 131951059927056) (lf 10847144907794593103878)) (node (lf 11437260579666835849238) (lf 132507057873101) (lf 983075) (lf 11437260579666835849238)) (node (lf 14027399367) (lf 3219847) (lf 15033172035) (lf 14027399367)))) (node (node (node (lf 1204363) (lf 8634058123378647646346) (lf 3260709) (lf 15369617486)) (node (lf 1253401) (lf 6241853525) (lf 3342701) (lf 1253401)) (node (lf 8633859947400709554314) (lf 12987084341976316444752) (lf 10201530392) (lf 8633859947400709554314)) (node (lf 12550815914) (lf 64329148555347) (lf 12482723894) (lf 12550815914))) (node (node (lf 13355901063) (lf 44535523139655) (lf 3424567) (lf 15033213024)) (node (lf 1843393) (lf 66526963769429) (lf 3424633) (lf 1843393)) (node (lf 96768768688270) (lf 1612345848116297798) (lf 16107405424) (lf 96768768688270)) (node (lf 680003) (lf 13872528070709319761976) (lf 13087752250) (lf 680003))) (node (node (lf 11745222795) (lf 53331750412365) (lf 3211591) (lf 983141)) (node (lf 1482915) (lf 104576584825608357357961290) (lf 95667175669776) (lf 1482915)) (node (lf 8855301943827363070096) (lf 13355992207901063725098) (lf 14630469667) (lf 8855301943827363070096)) (node (lf 56630151028807) (lf 1007679) (lf 123158187999296) (lf 56630151028807))) (node (node (lf 12013707411) (lf 132505178595473) (lf 3490145) (lf 983154)) (node (lf 15637749927) (lf 139103322218709) (lf 10470227992) (lf 15637749927)) (node (lf 66524816023607) (lf 139104396091565) (lf 11677384750) (lf 66524816023607)) (node (lf 15638077641) (lf 3350935) (lf 1876163) (lf 15638077641)))) (node (node (node (lf 1597587) (lf 630859) (lf 3162411) (lf 13825359950)) (node (lf 14765236372) (lf 14832836821) (lf 3457393) (lf 14765236372)) (node (lf 15906218155) (lf 125359560868002) (lf 11678220334) (lf 15906218155)) (node (lf 4362592311) (lf 2007157) (lf 13825065014) (lf 4362592311))) (node (node (lf 13624500363) (lf 12322785372643846045710) (lf 3375425) (lf 131956428636256)) (node (lf 15100747921) (lf 53332287234073) (lf 3219847) (lf 15100747921)) (node (lf 35737416622097) (lf 1908841) (lf 11677319203) (lf 35737416622097)) (node (lf 1728707) (lf 8255266907) (lf 12483076154) (lf 1728707))) (node (node (lf 13892706439) (lf 62127843434513) (lf 3408207) (lf 15704342630)) (node (lf 1482925) (lf 14765744330) (lf 9664225296) (lf 1482925)) (node (lf 102816485367955) (lf 129758144512170) (lf 835619) (lf 102816485367955)) (node (lf 13893181639) (lf 8658034785) (lf 128655746220096) (lf 13893181639))) (node (node (lf 117108525670547) (lf 8855378520966094717072) (lf 3424615) (lf 117108525670547)) (node (lf 8560118009301034123400) (lf 8265136760400524181660) (lf 102264782405656) (lf 8560118009301034123400)) (node (lf 864792845361676440) (lf 1974385) (lf 13087653934) (lf 864792845361676440)) (node (lf 58829174317131) (lf 3514795) (lf 15705071722) (lf 58829174317131)))) (node (node (node (lf 4764852231) (lf 893005) (lf 3408175) (lf 14630559834)) (node (lf 1286289) (lf 1777875) (lf 3359091) (lf 1286289)) (node (lf 11142112670088899674150) (lf 893029) (lf 1278019) (lf 11142112670088899674150)) (node (lf 1581121) (lf 134705476960436) (lf 835638) (lf 1581121))) (node (node (lf 43433863536647) (lf 114912858300559) (lf 3522881) (lf 835685)) (node (lf 352291) (lf 14564368537) (lf 3408255) (lf 352291)) (node (lf 1369155862660497424) (lf 13282160193960349040712) (lf 12483584058) (lf 1369155862660497424)) (node (lf 1679561) (lf 16980541676) (lf 131953878499386) (lf 1679561))) (node (node (lf 10035389090457605750792) (lf 62128917192777) (lf 3162451) (lf 2064486)) (node (lf 1368103) (lf 53332555817045) (lf 123154966773776) (lf 1368103)) (node (lf 16443154611) (lf 62129722712141) (lf 16107044899) (lf 16443154611)) (node (lf 7047028807) (lf 8657838145) (lf 16913006656) (lf 7047028807))) (node (node (lf 30238247673863) (lf 63228026200147) (lf 3342697) (lf 30238247673863)) (node (lf 1342130966965346338) (lf 6510338127) (lf 113259898847256) (lf 1342130966965346338)) (node (lf 1531963) (lf 13577380161132188794928) (lf 11677769774) (lf 1531963)) (node (lf 129206509478091) (lf 3162383) (lf 1597554) (lf 129206509478091))))) (node (node (node (node (lf 1204359) (lf 129207314768011) (lf 3178789) (lf 119860592590926)) (node (lf 10268893319) (lf 14698569875) (lf 3506539) (lf 10268893319)) (node (lf 129204361715851) (lf 12987084341976450695256) (lf 128653061865496) (lf 129204361715851)) (node (lf 12550815914) (lf 132506990543024) (lf 11677876270) (lf 12550815914))) (node (node (lf 11208351879) (lf 15906513101) (lf 3211569) (lf 14630666330)) (node (lf 1843353) (lf 1630359) (lf 3342709) (lf 1843353)) (node (lf 96218744414351) (lf 2007269) (lf 1278053) (lf 96218744414351)) (node (lf 1597507) (lf 13872528070710125199448) (lf 2064438) (lf 1597507))) (node (node (lf 11745239183) (lf 114363102445710) (lf 3260741) (lf 16108003440)) (node (lf 1466531) (lf 1794139) (lf 83572547584016) (lf 1466531)) (node (lf 132504104607913) (lf 1925227) (lf 1597603) (lf 132504104607913)) (node (lf 1876181) (lf 1056863) (lf 13087801408) (lf 1876181))) (node (node (lf 3422740499) (lf 132505178595529) (lf 3375457) (lf 16107061360)) (node (lf 92370185240710) (lf 139103053766869) (lf 9664610320) (lf 92370185240710)) (node (lf 11437260579116744491030) (lf 139104127639757) (lf 1335416) (lf 11437260579116744491030)) (node (lf 15638012103) (lf 3252619) (lf 15033983072) (lf 15638012103)))) (node (node (node (lf 1335435) (lf 5436448843) (lf 3309861) (lf 13825261646)) (node (lf 48929945346057) (lf 7852499029) (lf 3285391) (lf 48929945346057)) (node (lf 8633913990596238000266) (lf 123709823844560) (lf 16912678936) (lf 8633913990596238000266)) (node (lf 12550815914) (lf 13651140117479000129618) (lf 12885426230) (lf 12550815914))) (node (node (lf 13356032135) (lf 44535523106831) (lf 3522871) (lf 15369764960)) (node (lf 10537345169) (lf 53332287332377) (lf 3449251) (lf 10537345169)) (node (lf 96768768655502) (lf 1612345848116297766) (lf 1278066) (lf 96768768655502)) (node (lf 811075) (lf 8255332459) (lf 113262180548666) (lf 811075))) (node (node (lf 13892706443) (lf 53331750412361) (lf 3293511) (lf 1876088)) (node (lf 1417385) (lf 121510733439179) (lf 9664118800) (lf 1417385)) (node (lf 1466419) (lf 13355992207350703931434) (lf 14631067738) (lf 1466419)) (node (lf 56630151012359) (lf 778303) (lf 12885729344) (lf 56630151012359))) (node (node (lf 12013723795) (lf 132506252353741) (lf 3514795) (lf 2064498)) (node (lf 12416589993) (lf 139103322218701) (lf 10939990040) (lf 12416589993)) (node (lf 66524279136281) (lf 8855504637150434525356) (lf 102266258800686) (lf 66524279136281)) (node (lf 15638143177) (lf 3416479) (lf 835651) (lf 15638143177)))) (node (node (node (lf 873787397950750854) (lf 6241787981) (lf 3260715) (lf 13825409102)) (node (lf 1237135) (lf 16443449557) (lf 3482023) (lf 1237135)) (node (lf 15906250925) (lf 1876069) (lf 1278006) (lf 15906250925)) (node (lf 4362592303) (lf 66528306159701) (lf 14630469686) (lf 4362592303))) (node (node (lf 2195532) (lf 12322848423588720623630) (lf 3440961) (lf 15033319520)) (node (lf 15101075601) (lf 66526963769369) (lf 3416479) (lf 15101075601)) (node (lf 62126769446959) (lf 66528037642343) (lf 11678277678) (lf 62126769446959)) (node (lf 1859779) (lf 8255266875) (lf 15369453626) (lf 1859779))) (node (node (lf 13892968591) (lf 62128917192781) (lf 3440975) (lf 16107044966)) (node (lf 1876141) (lf 120960977617098) (lf 13087408144) (lf 1876141)) (node (lf 98968060313746) (lf 129758144315562) (lf 1335398) (lf 98968060313746)) (node (lf 13893165191) (lf 8658034753) (lf 131954281152576) (lf 13893165191))) (node (node (lf 954862087250813074) (lf 8855446076609906966672) (lf 3457383) (lf 954862087250813074)) (node (lf 1400875) (lf 9298154428528259072156) (lf 105563317338136) (lf 1400875)) (node (lf 105565532881048) (lf 62129722695729) (lf 113261375242286) (lf 105565532881048)) (node (lf 58829979639883) (lf 3547567) (lf 16107044931) (lf 58829979639883)))) (node (node (node (lf 2617434119) (lf 14027432139) (lf 3440943) (lf 15369715802)) (node (lf 1581213) (lf 1777863) (lf 3391859) (lf 1581213)) (node (lf 11142112670088899674126) (lf 958565) (lf 1597596) (lf 11142112670088899674126)) (node (lf 4362543153) (lf 66528306077785) (lf 15704342582) (lf 4362543153))) (node (node (lf 1216014781417381894) (lf 113813078204559) (lf 3547567) (lf 1876070)) (node (lf 417827) (lf 15101272265) (lf 3441023) (lf 417827)) (node (lf 106114751783057) (lf 13282196222757368004680) (lf 12885426211) (lf 106114751783057)) (node (lf 1745097) (lf 16980541660) (lf 12483182650) (lf 1745097))) (node (node (lf 11879456911) (lf 62127843385361) (lf 3277139) (lf 131957099724906)) (node (lf 30239724199943) (lf 53332555817037) (lf 15369109520) (lf 30239724199943)) (node (lf 31339772796967) (lf 1639370194860933196) (lf 16107462768) (lf 31339772796967)) (node (lf 5973352521) (lf 3162371) (lf 13825065027) (lf 5973352521))) (node (node (lf 1252013892092182534) (lf 63228026183699) (lf 3359083) (lf 1252013892092182534)) (node (lf 102816082665643) (lf 6376087631) (lf 119856968712216) (lf 102816082665643)) (node (lf 3959840811) (lf 13577380161131920359472) (lf 15369355310) (lf 3959840811)) (node (lf 129207314784459) (lf 3211535) (lf 983107) (lf 129207314784459))))) (node (node (node (node (lf 1335431) (lf 8043708269824413548682) (lf 3195173) (lf 123159127523406)) (node (lf 1237139) (lf 981901281160872082) (lf 3244397) (lf 1237139)) (node (lf 129205167022219) (lf 12987084341976450695248) (lf 131951596797976) (lf 129205167022219)) (node (lf 1532082) (lf 132506722107568) (lf 11677925422) (lf 1532082))) (node (node (lf 13355835527) (lf 15906611405) (lf 3359031) (lf 14630715482)) (node (lf 1581201) (lf 118761350283414) (lf 3252619) (lf 1581201)) (node (lf 792729753094504590) (lf 57731273482311) (lf 1278054) (lf 792729753094504590)) (node (lf 581699) (lf 13872528070710125199416) (lf 105565599039546) (lf 581699))) (node (node (lf 13892722831) (lf 113813011087502) (lf 3293509) (lf 933989)) (node (lf 1859747) (lf 51133398278219) (lf 10470162448) (lf 1859747)) (node (lf 7084346957107568115856) (lf 13355992207901063921738) (lf 13825064995) (lf 7084346957107568115856)) (node (lf 1026937276964864194) (lf 1056831) (lf 113262583201856) (lf 1026937276964864194))) (node (node (lf 5570224147) (lf 132506252353743) (lf 3440993) (lf 16107110512)) (node (lf 11879653543) (lf 139103053766861) (lf 9664659472) (lf 11879653543)) (node (lf 1515577) (lf 139104127639725) (lf 2064419) (lf 1515577)) (node (lf 13490512009) (lf 3293443) (lf 827459) (lf 13490512009)))) (node (node (node (lf 1597579) (lf 6241755211) (lf 3326245) (lf 128656685744206)) (node (lf 7969822186296669536392) (lf 14832804051) (lf 3375473) (lf 7969822186296669536392)) (node (lf 8633913991695749628042) (lf 63229100089443) (lf 1277987) (lf 8633913991695749628042)) (node (lf 2588730) (lf 13651140117479000129586) (lf 548918) (lf 2588730))) (node (node (lf 11476787339) (lf 43435743043599) (lf 3244349) (lf 15033221216)) (node (lf 12953297049) (lf 66526426865689) (lf 3539321) (lf 12953297049)) (node (lf 96218677297294) (lf 1612345848116068390) (lf 1278072) (lf 96218677297294)) (node (lf 1630403) (lf 8255332443) (lf 119859250413626) (lf 1630403))) (node (node (lf 113811198697611) (lf 62128917192783) (lf 3342667) (lf 2064485)) (node (lf 1482921) (lf 120960977617098) (lf 102264245534736) (lf 1482921)) (node (lf 63225878470707) (lf 130307900137643) (lf 15033172003) (lf 63225878470707)) (node (lf 12027628456416746422278) (lf 1720445434587758654) (lf 15369502784) (lf 12027628456416746422278))) (node (node (lf 14161207443) (lf 132506252353737) (lf 3342691) (lf 2064504)) (node (lf 15637815465) (lf 139103053717661) (lf 95667712540696) (lf 15637815465)) (node (lf 66524816023577) (lf 9298226494919463764140) (lf 105564793733166) (lf 66524816023577)) (node (lf 8560262142083443769480) (lf 3449251) (lf 1597542) (lf 8560262142083443769480)))) (node (node (node (lf 1543626759) (lf 7315529805) (lf 3326251) (lf 16913121358)) (node (lf 1228942) (lf 16443482325) (lf 3506545) (lf 1228942)) (node (lf 1433647) (lf 827491) (lf 12483526714) (lf 1433647)) (node (lf 4228341815) (lf 1675405039932047444) (lf 15033172022) (lf 4228341815))) (node (node (lf 1171471) (lf 12322848423038629232654) (lf 3473729) (lf 15033368672)) (node (lf 1008911880117485712) (lf 12691900403601361141784) (lf 3359103) (lf 1008911880117485712)) (node (lf 62125695688721) (lf 62129454243913) (lf 1335350) (lf 62125695688721)) (node (lf 11953940565911115726914) (lf 8255135803) (lf 12483084346) (lf 11953940565911115726914))) (node (node (lf 7600842263877932630150) (lf 53331750395921) (lf 3457359) (lf 933990)) (node (lf 1876149) (lf 14698561738) (lf 113259361976336) (lf 1876149)) (node (lf 12416622771) (lf 129207784521898) (lf 15704342563) (lf 12416622771)) (node (lf 927851487757353094) (lf 8657969249) (lf 12885835840) (lf 927851487757353094))) (node (node (lf 954862087519248530) (lf 8855446076609772716176) (lf 3539303) (lf 954862087519248530)) (node (lf 58827831894059) (lf 9298167940976408625308) (lf 10201096216) (lf 58827831894059)) (node (lf 101716906541208) (lf 13577380161132188991568) (lf 119858445107246) (lf 101716906541208)) (node (lf 12175328519691929477186) (lf 3383707) (lf 16107724912) (lf 12175328519691929477186)))) (node (node (node (lf 4764917767) (lf 14832738507) (lf 3457327) (lf 14630568026)) (node (lf 1843357) (lf 14564253847) (lf 3424627) (lf 1843357)) (node (lf 11142112670088899641358) (lf 1876195) (lf 13825704014) (lf 11142112670088899641358)) (node (lf 11806492703664705568816) (lf 66528306077753) (lf 16107044918) (lf 11806492703664705568816))) (node (node (lf 113809185431691) (lf 114363102478534) (lf 3178821) (lf 15704342629)) (node (lf 811043) (lf 15101272217) (lf 3473791) (lf 811043)) (node (lf 132504104607919) (lf 13282196226605860028488) (lf 12886237248) (lf 132504104607919)) (node (lf 1876169) (lf 16980476124) (lf 12483231802) (lf 1876169))) (node (node (lf 14026940559) (lf 62128917192721) (lf 3211609) (lf 15704408170)) (node (lf 56628540203047) (lf 123709890978005) (lf 9664512016) (lf 56628540203047)) (node (lf 11437260579666835947558) (lf 1639371844329701452) (lf 933923) (lf 11437260579666835947558)) (node (lf 7047094345) (lf 3187075) (lf 13826023502) (lf 7047094345))) (node (node (lf 10268893331) (lf 12470404363979179180050) (lf 3391851) (lf 10268893331)) (node (lf 129205167038635) (lf 1843297) (lf 123155503644696) (lf 129205167038635)) (node (lf 1007675) (lf 111225898279994892218925104) (lf 11677777966) (lf 1007675)) (node (lf 129207314800843) (lf 3490065) (lf 1597560) (lf 129207314800843))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c626d81370af1 0x15ba339c31b06b9 0x134233ac1370272 0x19d633a84cb026a) (w 0x19de12782fb0461 0x19e60d381ad0655 0x90a33dc1e9038d 0x11c233ec24703c6)) (q (w 0x12b420e44718972 0x18bc19a86368cff 0x1a0e25c84328d03 0x199c31982b50a0d) (w 0x10ee1fa843a8d0b 0x10d4343c4ad0955 0x1a2e09c819e8d13 0x1062346c2c1038d))) (q (q (w 0x1a46254868f8972 0x1a4e0ca81930ad5 0x1a5625584ad08cd 0x1a661d486978612) (w 0xf3a34dc3350749 0x12da34ec3f7096e 0xf3c232869f8972 0x137a351c3090d43)) (q (w 0x1032352c65504be 0x6dc064844708c6 0x1aa61f884748d4f 0x1a7c25446ab8662) (w 0x1a6e34d83cf0d3f 0x4840cf86830831 0x7fc1674683826a 0x6c40da83508d5b)))) (q (q (q (w 0x1ac625c848e8d5f 0x12de1e7837d096e 0x121a206c40d0191 0x6dc1ae8443094e) (w 0xf94217818e86bb 0x46a0c7c0c90812 0x3d40c443e581be 0x10be0c485b08813)) (q (w 0x67a359c68f091d 0x13041e746b5826a 0x1ade12f83088983 0x162a35cc0550259) (w 0x4720c8c1910326 0xe8c1be46bb81ee 0x1194247819f0612 0x5ac0af43a38866))) (q (q (w 0x1afe0f283428d7b 0x78c0eb8261038d 0x1b0608983ba84c3 0x17242e582e30bb5) (w 0x1b161b083808d87 0x164a363c36106a1 0x52364c56b00aa 0x15ac2c885370096)) (q (w 0x1b36236846a8d97 0x125422b46cf8872 0x1166236845888af 0xfbc21546d18842) (w 0x17842a680148da7 0x15a430180148dab 0x171429f80148daf 0x15442f280148db3))))) (q (q (q (q (w 0x16ac29d80148db7 0x1b7e14280148dbb 0x71a25ec4bd079d 0x1a32175c2ed05d6) (w 0x15430242bb8576 0x13430242ed8aee 0xfc420f468d8daa 0x1b8e21b811f0dc3)) (q (w 0x1b9619183250775 0x1b9e36d804d0c0d 0x1ba630380550af1 0x91a36fc6df05ad) (w 0x6cc16746eb854a 0xbe430e46ed8362 0xbe431446ef8c5a 0x12e421346f18c72))) (q (q (w 0x58c37ac4330de7 0xc8c19283b88def 0xdf41fa84988df3 0x164429b80148933) (w 0x1bf624a84be8df7 0x47c20fc3cf083e 0xfd61fa84228dff 0x18da380c2e7038d)) (q (w 0x1c0e2cb85cb02d6 0xc1a382c055012d 0x4aa383c3f308d6 0xfac207470980aa) (w 0x3f40c443eb8192 0x1c2e02686d8881f 0x1c36026804b0ae9 0x171a387c04b012d)))) (q (q (q (w 0x6642b7470b8e16 0x171c2c680550e23 0x6540c986c88e27 0x4fc0d147138e26) (w 0x1c5e17182d08e2b 0x119438cc4b908a1 0x118625a84608e37 0x1c762e583d30bb1)) (q (w 0x1c741ed83d50c6d 0x165c1e985a28e3b 0x19fe33f842a8e3f 0xcd41974721823e) (w 0x1c9608081888e47 0x1c9e29a85730029 0x1ca62ef85490029 0x1da395c30f0c61))) (q (q (w 0x9841c3407782b2 0xe0c0f5834282b3 0x7b41c34261870a 0xfc4249472d83d2) (w 0x6f40e082768e5f 0x1cce34083768e63 0x5d239ac4b908f9 0x16c20bac179019e)) (q (w 0x5e60a6814f030e 0x67a39bc133033d 0xf341e281330dc6 0x1cee256849e8e73) (w 0x91225cc4b90935 0x87c104473d83aa 0x15439fc2d105ae 0x13623a0c11705da)))))) (q (q (q (q (q (w 0xbb402380df0e72 0xbec17c86050b92 0x14c00a4743806e 0x165406f861e8e8b) (w 0x1d2606f87388e8f 0x7e411e82bb054d 0x1d2e142808105ae 0x1d3624e84b50851)) (q (w 0x1d3e07a814d0309 0x1d460d881b305ad 0x8f417b8293054d 0xa1416b82d103f2) (w 0x12a41d54753810e 0x22404380148eab 0xb5c04b82010eaf 0xdbe191836e8eb3))) (q (q (w 0x1d4a3adc157030d 0x1340298015013a 0x25c15187588ea7 0x19fe33f815e8eb3) (w 0xf340a780f70242 0x181c17e86188ebb 0x101425883dc8ebf 0xea23b0c0c90002)) (q (w 0xf840004763872a 0x73c22583e187c6 0xcc40d381db003e 0x10ac2398163065a) (w 0xbec1e6841d07de 0x11c26743e3861e 0xbec0c687658b5a 0x16ac29d87528ecf)))) (q (q (q (w 0xbe42d685af0b4e 0x1ce43a7876985f6 0xf8c09080f50ece 0xdc1e6875d02a2) (w 0x175a05ec14d017a 0x11c3a984e50e72 0x158430986250bf6 0x18e417c82fb017a)) (q (w 0x61c2dc40bd806e 0x53405e865f029e 0xf8e15a83a8817b 0xfbc20e84090241) (w 0xf3405e815f0856 0x1ce42e94767806e 0x1884023875309c2 0xdc2f985590c1e))) (q (q (w 0x1da23b5c2fb05f2 0x3dc3b387650e72 0xfbc20e81210ed6 0xf3405e815f0856) (w 0x2f631c82fb006e 0x1cfa24ec4b50939 0x14430c86db050a 0x15e411482fd0096)) (q (w 0x1d0239fc5e50dd2 0x15d40288729050a 0x16223a0c70d05da 0xbb43a8874100aa) (w 0x1d9e39f82f905f6 0x1d340b040bd817a 0x1d361e683c9071e 0x196c05e80df0ecd))))) (q (q (q (q (w 0x5b427f40bd8b4a 0x1d9e31b87030146 0x1d023b4c74b0029 0x28c27d47418bbe) (w 0x1d4c2ed476b8b8e 0x1bc430b86030ad2 0x2f40b5863905f6 0x15942ff87528edb)) (q (w 0xbec17c86270c2a 0x1da23b7c76d0c72 0x17fc2858053009a 0x189c32686150aca) (w 0x1dbc2ec81690ed3 0xbec17c80bd0eda 0x1d2c278476d8c72 0x1d4c00a858d02de))) (q (q (w 0x164c2d18053009a 0x16442cc85370b2a 0x18e417c82fb0eda 0xf7400040bd817a) (w 0x53c33543dd87be 0xf7e0b1816502da 0x106a3a9c1110219 0x1d4c096476d896a)) (q (w 0x1b40c34753825e 0x304061812e8edf 0x142a3a9c7530ee3 0x15ba285c16902d6) (w 0x1d623b9c56b02d6 0x2f63a880bd0ad2 0x15a631a82fb0c25 0x1dd62cb82fb0b25)))) (q (q (q (w 0x1dde31b82fb0c29 0x1de630b82fb0c71 0x1de23bdc03305ad 0xbec30240bd817a) (w 0x1bc23afc75f05f2 0x37c0b140bd817a 0x1dfe06f81208efb 0x187a3c0c7590a3d)) (q (w 0xdc1e682ed0efe 0x7fc02986de8f07 0xf8e0b683e28dbf 0x2f401786df0ef1) (w 0x523c2c7510186 0x22404382a30ef6 0x30c3a88785012e 0x1c40c3477b8de2))) (q (q (w 0x17240b587428f0b 0x189c04180970146 0xcc23c3c2f90c3e 0xc7c189478981be) (w 0x7fc3bc431f818e 0x2f43a8831f06ae 0x16c205ec6f10ef6 0x1bc60a6814f031a)) (q (w 0x1d5c3738203048d 0x17941528089010e 0x91a3bcc2290aa2 0x1bc42cb477b83fe) (w 0x48c1c146f18c6a 0xccc34085790c66 0x12a420e83a70242 0x109c21583f707de))))))) (q (q (q (q (q (q (w 0x18dc01b83cd078a 0x7ac138478b81ea 0xd5a3c6c383070a 0x47a3c7c02f0062) (w 0x97c06f837f0d66 0x14426b8575026e 0xbec1e683c50082 0x1bd435e437f806e)) (q (w 0x142c09a86b3833e 0x37c05380a10b8e 0xf341e2857500ae 0x1e460b5819e8deb) (w 0x13ec05185c70272 0x10dc234830b056a 0x97c1bb849307e2 0x53c37a804509ae))) (q (q (w 0xb4416c81890b5a 0xcd41bf8729050a 0xd4c1ac83610c22 0xbec30683cd078a) (w 0xc2c34a83aa86ff 0xb44174851e88d3 0xbec05e8729050a 0x97c09b837c8deb)) (q (w 0xf8a3cac3c50f27 0x28c27d83bb0726 0x1ce60b587388f2f 0x171a3ccc3350755) (w 0xfdc25487390f2e 0x15d406f81210832 0x1bd4020805109ae 0xdc1bf80f5069e)))) (q (q (q (w 0x15243068757012e 0x2f41e683c505f6 0x1dd410281b1063e 0xdfe0ff85690eee) (w 0x18cc2a4c36106a5 0x47c090867101ea 0x57c21583ef083a 0x2f41e6857901be)) (q (w 0x18cc12987328ce3 0x1bd61e2835906c2 0x1e2c399c3930775 0xfdc24786f506a6) (w 0x2f41e6815f084e 0xe9a39cc1b1063e 0xe4c1c7478b8e66 0x126c11983290776))) (q (q (w 0x1e2c25483f708a2 0x1e3431982530d02 0xf241e2834f0246 0x15a43bb81f1017a) (w 0x18bc01b86710e72 0x181c26d81b1063e 0x23402d43298eea 0x12ac1ff81610756)) (q (w 0xfdc1f783f3084e 0x124424b82530d02 0x1bd40988633091e 0xca41a9812906c2) (w 0x5e4338873901b6 0xf341e280a309fe 0x1ddc0fe831f017a 0xdc31786070ad2))))) (q (q (q (q (w 0x15443ab8767012e 0x7fc3ba81b1040a 0x8ca02dc37f09b6 0x123c12983f708a2) (w 0x2361b086f50c66 0x8cc1be86b108a1 0x18cc12986810272 0x7940f1808d0702)) (q (w 0x2dc16082a70392 0xb4417282e9038e 0x15e402886db050a 0x136c02d85cb0e92) (w 0x7f40f880bd078a 0xdc31786070c5a 0x15443ab8767012e 0x7fc3ba81b1040a))) (q (q (w 0xfc421b405b86fe 0x3d43418632811b 0xf341e28353070a 0x57c09a87208467) (w 0xd3c1b086f10c66 0x172c2bc80df0466 0x29c022805d00be 0x25c01b876700b6)) (q (w 0xdfc2a8862f0eae 0xf3410281ff0eea 0x16e0d8831f017a 0x1d9c0bcc1790ce1) (w 0x25c01b8055008e 0x165c31786350ef2 0x16c3af81b1063e 0x53c0c385ae8467)))) (q (q (q (w 0xe1c31142c1829a 0x47c19983350262 0xfbc254841d0756 0x57c213842b07ee) (w 0x8ec17680df0582 0x25c15a816d006e 0x187c3c3875709fa 0x1654312854d0c4e)) (q (w 0x8a4101823305f2 0xf341e2805b0ebe 0xe4c1dc405b8362 0x23604684928467) (w 0xee2160c3930779 0x28c27e432986c2 0x189c0b5816d0b92 0x13436f437f8b2a))) (q (q (w 0x13e427d83f18eb2 0xfce17d816d09da 0x15942ff83f10c29 0x1d9c17d83f307ff) (w 0xfc42e343f38146 0x1d9c29f85c505f6 0xffa1f9c3f302d6 0xfcc31b83f305f6)) (q (w 0x14dc1f8859287e7 0xfcc2cb82fb0b22 0xffe0a7839087e7 0xdfa228c7670b2d) (w 0xfce1f9845105f2 0xc4e06381b50625 0x91c228c2a5012d 0xbe42ca861f0e86)))))) (q (q (q (q (q (w 0x124e02d875f07e6 0x1ba4023874909b5 0x8a41f98097006e 0x18bc2cb875f0ef2) (w 0x9da249c4930b96 0x126e123824303a6 0x126c01b805502f1 0x165c3178635014e)) (q (w 0xd941b0875f07e6 0x16c377831306a2 0xeaa0bcc493017a 0x126c15a87830d22) (w 0xcd405180a709fa 0x1654313861f0c46 0xd94249817905f2 0xd5c1a880f506c2))) (q (q (w 0x1bbc3af82290626 0xfcc02d80bd078a 0xc7c061835682f3 0x16c16b81b307e2) (w 0xb9438043f182f2 0x16c16b817887e7 0x126e15180968927 0x12ae2f282fb0bbd)) (q (w 0x552249c49b0925 0x7bc0c38341019e 0x14401182750212 0xa0400a81c70082) (w 0xd94150829b050a 0xbc191836706c2 0xd5c1a882d70186 0xfc42558493063e)))) (q (q (q (w 0x16e0bc805b017a 0x1dfa0bcc28505ad 0xe6c36041ef879a 0xa541cd427581a6) (w 0xd9e17482d08683 0x4c15d8081054d 0x124e06f875c87e3 0xe34119c3590465)) (q (w 0x153613a810a8937 0xb3c0d781d307e5 0x125424142cf848e 0x1256073812a8907) (w 0x4bc073802901c9 0xbe42ca40298256 0x1dd42cb875901cf 0xb6411945518a6e))) (q (q (w 0x11fc18583e3068e 0xfdc1f684650952 0x9240b184270852 0x91418782b501be) (w 0x187c1bf84fd0aee 0x1d7c31086250c4e 0x2f41e683c9078a 0x8ce17c845100b6)) (q (w 0xbec11983670f01 0xa8c03c81f1017a 0xcc01485510106 0x25c0448087002a) (w 0xd1c1ac83ba8053 0x10a41c983ed08fe 0x1d9c18781610e9a 0x18c431786350de2))))) (q (q (q (q (w 0xf2400a80330052 0x7c402d80bd079a 0x25c044808700f2 0x12d423f40298aa2) (w 0xf7c1a684290467 0x1c9c29d80df01ee 0x1dc4276818d061e 0x3142ac85550ac2)) (q (w 0x1544014800d0186 0x1e404380830112 0xf341e481f1012e 0xa8c16b402980b6) (w 0x1d7c214c09707bf 0xa62288029048e 0xa40d882470955 0xc3c335402988a2))) (q (q (w 0xd641df44ab8cb2 0x4743b6847e896b 0x15461e683c9069a 0xfdc19a848f0f29) (w 0x4742a884190956 0x57a255c3cd026e 0x16da2f2c3ef0856 0x1cb4153462d8312)) (q (w 0x4dc11e83f30b76 0x1d9414282d705a2 0x6242d785ad0b6a 0x21c0098029017a) (w 0x10bc17d82f90262 0xdc1e680df023e 0x162a217c62d0052 0x1d12217c42f0312)))) (q (q (q (w 0x164429b8775009a 0x16b417d85b08a6f 0xa400a804d0312 0x3140c6853a8b6b) (w 0x1b9c17c868c8a77 0x19c63af822900a6 0x16d417d80530b59 0x14ec01485ab0b62)) (q (w 0x5ac3a4453b8312 0x1da426e85cf0b32 0x11c05b808b0e96 0xb4410f82090452) (w 0xdc02d82c505ae 0x22e009800b0052 0x7c41c08359068d 0xa1416b823b0b76))) (q (q (w 0x16bc2d68333066a 0xbe417d830f065a 0x16c42de85bf01be 0xa41e481890b16) (w 0x106c1f6847f0c5a 0x10bc20e83ef08e6 0x3d407b842f8a76 0x4c41c3865c8b57)) (q (w 0x1074185811f04be 0x10ac1fb83ef08ca 0xa9c0af81ed084e 0xfcc0b682b5029e) (w 0x16e411d823d05b2 0x62416b82d10a0a 0x5427082850e96 0x13402980470eae)))))))) (q (q (q (q (q (q (q (w 0xbec06f86210c1e 0x1984329865f05f2 0x17cc2ac86410b3a 0xf1407a85ab0c62) (w 0xdc02d80bd079a 0x5b42f244278052 0x37c0a78505083a 0x194c32f874b03de)) (q (w 0xf34320859d0cc2 0x87c1048029006e 0x2c02d801305a2 0x1992215c28505ae) (w 0xd6427283810956 0x11fc1a6834b061e 0x106c16183ed03da 0xf2404581ef0146))) (q (q (w 0x7c41b38427006e 0x8ec02380bd05ca 0x87c104823d054e 0x2c02d801305a2) (w 0xa1404382d70052 0x16d61ac83808b57 0x11fc185834b0d4a 0x106c1fb83ed08ca)) (q (w 0xfb61e483c50832 0x4c409b83870ca9 0xfcc0f683ed023a 0x2f41e6863d09be) (w 0xaa416c8029006e 0x167c098838687db 0xc3c25581ed0aa2 0x28c2d084cd0586)))) (q (q (q (w 0xdc1f6808b0b56 0xb940f88367084e 0xa9c11d8047017a 0xb4410f8209047a) (w 0xa4005805b0026 0x22e142808705ae 0xb0e31a87670925 0x10ac04585970c5e)) (q (w 0x22e2138029006e 0xbe4312837f0925 0xb0e01480370586 0xdfe31782f90c3d) (w 0x1882073c0e70b2d 0x39c161863105f2 0x22e02d808b06fe 0x16c21781890b71))) (q (q (w 0xa5c1df408b8116 0x1b04089827501cf 0x44045810b01aa 0x45c02d80bd0016) (w 0x61c06981548117 0x30c017810f0216 0x54029860e84eb 0xb0e31885f305f6)) (q (w 0xdfe31782fb0c19 0xa433887510029 0x5b417d876a87db 0x10663bb876702d6) (w 0x15a420c849306fd 0xdc16183ed00a6 0xa413a853b0a6e 0x19fa161c11700b6))))) (q (q (q (q (w 0x10641bf81ef01be 0xf340268569029e 0x13b20f7c029006e 0x5ac0b6853f0146) (w 0x15642aa85610926 0x14ec0f782c30aca 0x109c045853704ea 0xa401b805b022e)) (q (w 0x10fc258845a8117 0xe4412b81b704fe 0x12a424f830b0ec6 0x12041fb83ef08ca) (w 0xbe41e483c508fa 0x97c19a846883df 0x15b40a781ee84af 0xe041ac8189068e))) (q (q (w 0x7640f682570b06 0x5b415a82a70a9a 0x8f416c82e507e6 0xb4427781f10476) (w 0xa14187874b05ae 0x15ec265875700c2 0x1c9c2c0857d0ae2 0x15cc2c285870afe)) (q (w 0x14c02a80470a6a 0x1d04176870d0d92 0x22c39f82f905f6 0x16c05e83c9078a) (w 0xf1434540298052 0xe1c2ea405b879a 0x160c09984e28117 0x76608b8135017b)))) (q (q (q (w 0x1e6205ec6750179 0x3d40c641ef878a 0x95e0b685d88477 0x11ca13ac09f0a31) (w 0xb840e342c3895a 0xbb602a824285cb 0x1c2a17cc1d3047d 0xb42185c5c700a6)) (q (w 0x34c0a5437f843e 0xe1407783428297 0xaf40e343c98702 0x9d401443ed8572) (w 0x3dc0c485a687df 0x106614781c687ef 0x174a20dc2df05c9 0xd1a213c5d1061e))) (q (q (w 0x120c1a5442b8936 0x9a40238240885f 0x10fe02a82468483 0x17ba22dc267047d) (w 0x108a234c59101be 0x47c19a84238932 0xdc23485ff0bde 0x4dc11f82470492)) (q (w 0x10fc393845b0bee 0x4c0d7824109aa 0xf341e28009001e 0xbf430e42418362) (w 0xbf4290445b8c16 0xbf439444698a3e 0x9bc0e344738daa 0x13ec17e84fc84df)))))) (q (q (q (q (q (w 0xa5614a83b888fb 0xb4a1dcc46d092d 0x622173c2e703fa 0xb8c1de446d820e) (w 0xdfe1bf82d688ff 0x12061e7869f0751 0x12ea249c6a10609 0xb2e1e782cb08c2)) (q (w 0xe1a230c15b0735 0x9b413744978666 0xad434b83aa84db 0x1254097426f866a) (w 0x12661b28350892b 0x144a1dcc3b908d5 0x93c1bb446b815a 0x127e12683088937))) (q (q (w 0x6da255c4bb079d 0x1bf423a44498892 0x160c19a832b079e 0x12b6026809688eb) (w 0x130c216c43d0859 0x8fa21ec3cf02c2 0xc0a013c243004e 0x15ba25dc3770772)) (q (w 0x27c28944ed8156 0x14de19a832a8a6b 0x6da221c443036d 0x1a6c2c14447888e) (w 0x11d623a857e8a77 0xc7a29dc53b0afd 0x1ac03b431f836a 0x1de192839a80d7)))) (q (q (q (w 0xa1a0aac0c502a9 0x30c08442878366 0x436061810c8213 0x81a085c0c30215) (w 0x30407242078362 0xe6e19086be81cb 0xe620ebc1af03ad 0x30c0874399864a)) (q (w 0x82e0d8820a821f 0x8221b6c32306d9 0xc8c1b842098362 0xd0e190834286e3) (w 0xd0205ec19b0179 0xc942304341864a 0xcee18c833a88c3 0x7da0e8c1a703a1))) (q (q (w 0x2ec07d41f78352 0xcf618c833c81f7 0xe5a19fc319067d 0xc6c1af4397863a) (w 0x9fe0d5827e86bf 0x38a07cc0bb01f1 0x69c0e740e38172 0xc4605f8310839f)) (q (w 0x1ada1f1c3d307c5 0x64c35e453f87ae 0x154605d87608a9b 0x12ea2b4c7510e95) (w 0x6bc0ac44bb87ae 0x9be1e9826e82b3 0x21d1c3d50745 0xfa400043e787ce))))) (q (q (q (q (w 0xfa620280c88003 0x322202c4070191 0x11040db40c98816 0x6de22281b6880f) (w 0xf3a205c4c3079d 0x12c41fd43cf897e 0x1006258840087f7 0x1012209c4b10825)) (q (w 0x12cc20344058966 0x11062538442880f 0x32220ac48d0829 0x12340db40c9891a) (w 0xfe623183f8836f 0x1132201c4630805 0x118c1f3444388c6 0x1116231844687cf))) (q (q (w 0x220bc431082d 0x30400a40018862 0x32e06580148183 0x52063c0c70029) (w 0x31400a40c38186 0x10c62a18014818b 0x52223c5550029 0x157400a444d8ac2)) (q (w 0x1236288801488c7 0x52253c5650029 0x132400a44b18ab2 0x1e00380d8802b) (w 0x362006c00d01b1 0x151406c40118022 0xc5c0d6831081b3 0xe6e075839a8623)))) (q (q (q (w 0x31a230c29108c1 0x69421840c7836a 0x3662f580d8834b 0x1132218c5ef088d) (w 0x17dc23144478bf6 0x118e28e848c889b 0x12c2246c5ff094d 0x135400a44a78be6)) (q (w 0x3341a18386802b 0xf241a1c36f022a 0x3400380c48963 0xce619c86a68967) (w 0xf2225fc69d0865 0xc410544c386d2 0xdba018c245047e 0x4561c08387022a))) (q (q (w 0x42a000c00108dd 0x12fc0cf436f805e 0x67c34483aa8993 0xe141c081310666) (w 0x150e11283be8a23 0xb422a2c037012d 0xd641c2455584f2 0x157608983708ab3)) (q (w 0xcea2b0c35106ae 0xb4a2b2c40508f2 0x7c416945ab83fe 0x17ae14082d08bcb) (w 0x1c9a2f7c037048d 0x15821f8c3f1010a 0x2341be456183fe 0xb641df408d833e))))))) (q (q (q (q (q (q (w 0xd1a1b4c3690c17 0x7d4165462d86be 0x74600d81d08ce3 0xe9233fc361077d) (w 0x1a1c187838b0676 0x11e4243862d097a 0x19c413d84070882 0xebc255823303ea)) (q (w 0x7d4187834684f7 0xcee1ac83610b02 0xbbe17782f1038d 0x1302178c3af0675) (w 0xfac245433b875e 0x110639983a48717 0xc0c12483810666 0xcec25e86cd0d0e))) (q (q (w 0xa5223cc3af0b12 0x112c0e842958526 0xc0420382350462 0x92c13d44878562) (w 0xe8a13dc303049a 0x2bc056856f0cea 0xc2415a851309de 0x93c19d869d0d9a)) (q (w 0x11ac26540ad8b0e 0xad4277830704a2 0xe8e2c3833b0d9a 0x11ae2c4836108f1) (w 0x160223cc3330b69 0x1b341d1846b04f6 0x161c2b8857b0676 0x15fa13dc0ad0b06)))) (q (q (q (w 0x16241df858905e2 0x9ec16c84ab0466 0x2b62c280ad0b06 0x9ee0f281e30701) (w 0x7ae1c281eb0705 0x74611a81d10461 0x1a8a178c2210411 0x1a413f43a3849e)) (q (w 0xd42034c38f071a 0xd1a13fc36303fa 0x16042bf830f0bca 0xb641df835906c2) (w 0x15dc2c484ab0466 0x93c184446b815a 0x1304366846b0b06 0x2bc3b9446b8b0a))) (q (q (w 0x15ec2f284868b6b 0x116415582d90ae2 0x110c20644878982 0x121c10781d10887) (w 0xc0415885330af6 0x161c23584c108b2 0xd720e8c0ad0aee 0xcd41bb835d8432)) (q (w 0x121c33f8582890f 0x161c2b8857b068a 0xd1a2f2c58905b2 0x1a9c107c219041e) (w 0x7442f28581061e 0x12ac1e782330e5e 0xac429985710af6 0x161c23583010556))))) (q (q (q (q (w 0xba428941d18b0a 0xfac23d446b8b12 0x17960e8849288f7 0xa9a316c3610775) (w 0xb441f9827b07e2 0xefa1f8c57d0ae6 0x7f410283f1059a 0x8161b0831f06a2)) (q (w 0x6dc0f980f90699 0x1a40a7845d082a 0x1a62b8857b071e 0x10f40dbc15107b9) (w 0x7ce299857100f2 0xa9c13c81b70721 0x7240e683e903e6 0x1a41ce83a10656))) (q (q (w 0x8cc2bf830f0ad6 0x12f425582c30e76 0x15ec2c282050b02 0xac415485330ae2) (w 0x179415a84ef0556 0x162405685770b0e 0x2b638384c080d3 0x7440348583049e)) (q (w 0x6de16c82d080d3 0x6220e8c2d905a5 0xec42b682d3069e 0xefc2c283ad0b02) (w 0x1b120f9c0690b12 0x7ca0f4c1e903da 0xebc2c241ed88d6 0x1a603481ed0aee)))) (q (q (q (w 0x67a0f6c4890ce5 0x20439341f38866 0x3fc1b84081810a 0x622042c35706a2) (w 0x14d42bc437181fe 0xec434e406980d2 0x1056160848087e3 0xd441ab82270ab9)) (q (w 0x9e40f8842a88bb 0x1a9a215c2d105a6 0x8cc21541e183c2 0xc3c25e84ab0e76) (w 0xd8e1b183508857 0x11ae14982230cf5 0xd961df8365038d 0x3e20fec1fd0931))) (q (q (w 0xe3207cc3e90826 0x182a244c4bd0e76 0x12661d7834706b2 0xc1a2aec2d90cfd) (w 0xd6425d45e58772 0x182e11181c68977 0x612338c36b0775 0x44c084467382ae)) (q (w 0x4ec20284248cf7 0x10c01f87268277 0x10e1cb838c807f 0xe3614b82910d59) (w 0xb5a212c1790e4d 0xee41bd46818f0a 0xd5c01782428773 0x11841e046838406)))))) (q (q (q (q (q (w 0xd8e0fd83628783 0x7fc34180270849 0x109634a8304804f 0x11862258255080d) (w 0x96c12a83950d4d 0x15c42bd85830a76 0x112a1cac3ad0a66 0x11840e7444b880e)) (q (w 0x92425d4461860e 0x15dc0ff802706a2 0x160c19a8493075e 0x12ee2bf80690aea) (w 0x16d41e481bd05e5 0x162427783610652 0xe941d5839302da 0xca62b585870afa))) (q (q (w 0xca419986c50b11 0x9c18284670d0e 0x15f418983630af2 0xe4c31685888653) (w 0x13bc2da851286c7 0x1a1c1b183e30752 0xca4124830308ce 0x16142c384bb0ad6)) (q (w 0x15d42be83130af2 0x954353430380d2 0x14cc2b8857b060e 0xaac158869d08ca) (w 0x17941bb42558b06 0x9c1a8824906b2 0x9541d7857703fe 0x1a42ba8583066a)))) (q (q (q (w 0x9e2bf857d0626 0x8e60e982390791 0x8e415382790595 0x15dc0f882030102) (w 0x16241b0820506a2 0x9c15a84ef0552 0x15e42c285870606 0x1a42ba857d0626)) (q (w 0x162410285768103 0x13bc0138081075e 0x15e418182a9056a 0x1182013c5870b0a) (w 0x11d419a832d0042 0x1a42b8857b0b06 0xb0c34e8465061e 0x124c15582b1097a))) (q (q (w 0xe9a040c3ad0afe 0xd220aec32d02ba 0x9241c083590476 0x15b40ae8333060e) (w 0x11941c7814d029e 0x20425582330952 0x1a7425e873b0586 0x15ac2bf830f075a)) (q (w 0x8422181ce8103 0x2041ce832b065a 0x12f416184930562 0x9c2c083ad061e) (w 0x1a4299857b0afe 0x9e2c285870af2 0x90a040c1f10485 0xfc393815d8406))))) (q (q (q (q (w 0x81611083808407 0x71a11cc26505f1 0x9561b081e9052a 0x45214ac2210685) (w 0xa541e44205840a 0x87e10f8418852b 0xfe101803f0e79 0x14ec1c9829d0531)) (q (w 0x71c14180730b0e 0x90c12281fb03a6 0x15f42b9803f008e 0x15d4013851305b2) (w 0x132c184824900d2 0x160c34e84650a7e 0xb1c24c403f8af2 0x15fc18783950086))) (q (q (w 0xebc255849d0466 0x160c12d84450946 0xb7416d85710af6 0x1602021c0270af2) (w 0x11941848043007e 0x15e41d785890d3a 0x10e1b48030807f 0xe041ac82c9068d)) (q (w 0x10c0e4832b0666 0x8cc16183090492 0x1a7425584bd08ca 0xfc2ae8581061e) (w 0x15dc2c283af0afe 0x15d401385890af2 0xac4243403f80d2 0x1a7424785870602)))) (q (q (q (w 0xd142bf855d0b06 0xebc16d85710af6 0x9c2bc85770b0a 0x15dc16484988087) (w 0x12ac1198581061e 0x162401f80430afe 0x9c2bb8585075e 0x10e16c8554807f)) (q (w 0x16ac2c083ad0855 0xfc2c4802705b2 0x16142bf80690aea 0xfe0238244804f) (w 0xdf2034c1c106d9 0x14d40134073866a 0x80e1758364804f 0xa662bc83d30b0d))) (q (q (w 0x161c01383d509d9 0x1212013c0270532 0xee429f429988b2 0x3d41a442c784be) (w 0xb2e04480968593 0x62217cc16f0b45 0x1fc04b43018206 0x1254072812e80ff)) (q (w 0xb9614982e48607 0x1452189c0550489 0x8741054329813e 0x1452105c313048e) (w 0x884103421d8132 0x168a103c35706a6 0x1240964343856a 0xd961f985ea86c7))))))))) (q (q (q (q (q (q (q (q (w 0x5521b4c3590691 0x12d41bd439582b6 0xee61fa811c873b 0x25a20cc423023d) (w 0x1bdc0cf4423810e 0x1b603680c48857 0xb5c169828f0c15 0x144165444383c6)) (q (w 0x119e04e851e88c3 0x30606180c1025d 0x10fe0d781b1087d 0x11d612180330605) (w 0x1b52215c1690855 0xc4224ac089010e 0x37c08f40018002 0xd5c33d83508933))) (q (q (w 0x91c2218242893b 0x128e0ff83568887 0xef41dd822705e5 0x69c22581ce896b) (w 0x9de1118276839f 0x57a225c3f50235 0x97c33244bb829e 0x14ce037809689db)) (q (w 0x148a29dc2e905a5 0x37c317453f813a 0x4540f282448ae7 0x6f41b2457584ca) (w 0x125e124849686cb 0x16322bbc25306f9 0x165a2bdc6930e22 0xf5c24d45738ae6)))) (q (q (q (w 0x139409e85d68937 0x340038446827b 0x3140c644478c92 0xa5c03b457d8186) (w 0x1b622dac3bf0776 0x14406545e580a2 0x12c2f240cb8096 0x17ae04c85188bcb)) (q (w 0x17aa1d4c4250751 0x15410444258146 0x1da2f5c2d706fe 0x64c10e40e781ce) (w 0x3a4093421d884a 0x39c1cc40e981da 0x94412f861081cf 0xf1c09b82c681db))) (q (q (w 0xad42754127879a 0x27426343998a5e 0x97c137442589a2 0x19ee04e85168c17) (w 0x6442d381970b19 0x145c0cb85148323 0x1a260c88683813a 0xe0a345c09d0a29)) (q (w 0x7d4118468d86c2 0x1a4e0fa82348d23 0x144022804b0029 0x64c05386d88d2b) (w 0x5ca34bc6fb002a 0x3a409581a10ce6 0x87404486970202 0x1a5404b86950d12))))) (q (q (q (q (w 0xb5c1bf820881d3 0x13340c9842482e7 0x3a40438097008a 0xa142f5842281d3) (w 0x4043a884610186 0xa6411a42098206 0x94429081f5069a 0xdc28f83cd0796)) (q (w 0x94c1c386328533 0x121422c82350492 0x181c30c81f5069a 0xf341e5830f0532) (w 0x14a429380370a5a 0x5d40bb80ab01e2 0x40c07a80e9043a 0x48c02a86890412))) (q (q (w 0x30c04380970eb6 0x1474344810108c2 0x3a404e817481d3 0x64c36540e9843a) (w 0x5de08b80510bca 0x3a634480e90311 0x144a10ec21d02e9 0x169214cc5150332)) (q (w 0x61a1bfc5890332 0x165a212c75b02aa 0xa62242c5790332 0x3a610e809d01d2) (w 0x160a10ec09d0a61 0x166a14cc59f0332 0x664266451d861e 0x89c1b645218996)))) (q (q (q (w 0x81e08182068bd7 0xbd2339c10306ad 0xef2344c1bb037a 0xb1a2f5c3bb0bd6) (w 0xfcc1794695856a 0xa5c177822305d6 0x9c60e082708447 0x43214bc24f060d)) (q (w 0xde2177c12d005e 0x88c1df42f3866a 0x116411a42238776 0xcee17e81f50676) (w 0xd221f9c26d0619 0x7fc121469781ee 0xf6c0b484c88d37 0xc3c35583ce8d3f))) (q (q (w 0x70413946a1875a 0x13c23a41c1837a 0x3bc075812c809f 0x15d60dd857488eb) (w 0x61c0c4810100d9 0xe7616c839c8203 0x392120c2410051 0x6cc10f46a5805a)) (q (w 0x12ce00884b2843f 0xa5a0bbc1770af5 0xed434b429787ae 0x13e001804e8d2f) (w 0x10aa163c3d7058d 0xc6419c442b8326 0x1a561e986948673 0x144234fc1930d3d)))))) (q (q (q (q (q (w 0x364259451187aa 0xa5e17d82968967 0xb4a243c3d1090d 0xc3c19646ab85c6) (w 0x1ac60ff84428d5b 0x65c0bd868b0321 0x65e04e85128323 0x144e30b825109d1)) (q (w 0x1ade19083230705 0x19ba35ec09d0a55 0x42235fc65b066a 0x4261a983510066) (w 0x181a19ec47b0679 0x14ba360c4db04a6 0x7d41a646c9813a 0x101620284108d97))) (q (q (w 0x1046096839b0489 0x39e1b580e70ce1 0xe9a338c2af039d 0x1a403b46df866a) (w 0xcb2034c5eb0b6a 0x53c0b046e7866a 0x1bbe171850c8dd3 0x13bc278850b0e91)) (q (w 0x13d41228313006e 0x74c05480ab098a 0x13e4280850d05d6 0x1432262c5030052) (w 0x1404262826305d6 0x11f2131c02909f2 0x98e01482630dde 0x30a208c0550821)))) (q (q (q (w 0x164a23ec011000e 0x15b2262c60d01be 0x162a27cc0270322 0x184a2b6c1910332) (w 0xeb42dc46ef8072 0xf4c05646f18762 0xf4c15a84928deb 0x1bde01486350a12)) (q (w 0x12ea37ec3d30d45 0x1a4c2c944bb8322 0x4c23146938b3a 0x111a380c009001e) (w 0x1b4411a44478022 0x112c20546d1823a 0x168c06f86588897 0xe261c4832c8e0f))) (q (q (w 0x3d408d43a7874e 0x76433a85d48e17 0x13260b584c88ceb 0x38a24fc2b1093d) (w 0xaac35340e3803a 0xb2616481888e1b 0x15da388c4830691 0x78c1c345778272)) (q (w 0xe5e14483968e43 0x90a393c0370255 0x1b7a13bc67d04ee 0x1e3c221467d87a2) (w 0x1cb411381c68dbf 0xe5c1c8472d870a 0xd841c24397871e 0x1cb6149872c8e67))))) (q (q (q (q (w 0xade203845f056d 0xd7a1c5c38b06bd 0x6441f8435f8422 0x101e1d7840a87e3) (w 0x199a22fc0990a61 0x93c27145598ab2 0x19b2076c0ed09ae 0x13c239cc629075e)) (q (w 0x13d217cc50b05f2 0x11f212bc50b04ae 0x197a06cc0d9001a 0x1bfa23ec3af0766) (w 0x192422346ff81be 0x139c0b584cc888f 0xcc1a782f08e7b 0x171c01c84d085e3))) (q (q (w 0xa5c36786b48e7f 0x1d0e09984e88e83 0x1d162d98539031d 0x1d2e18e83190749) (w 0x18923a6c17b031d 0x11f623e8621075a 0x1322310c647031d 0x15323abc3d5026a)) (q (w 0x5ac30a47598e9e 0xba41df475d8b26 0x1c008844c8ebf 0x17d43534763801a) (w 0xf9a353c55b0c86 0xec42d347658122 0x1da606f86ac8ecf 0x1bc42de83b50cbd)))) (q (q (q (w 0x1db606d84ba8ed7 0x1dc629483b50a2d 0x1dce2df83b50cc1 0x1dd633083b30c4d) (w 0x19723bbc3b50b81 0x5223bcc5bb01ee 0x19b20a4c0cf01a6 0x1e062e0877f8762)) (q (w 0x1e0e1d783b70b79 0x1e0c2d783b10c49 0x13f41d785088b5f 0x3400386d48f07) (w 0x19143b140078022 0x13ec15a8614801b 0x1e30e80068023 0x10323b1c2b50b7d))) (q (q (w 0x19ba01ac03507f2 0x13ca1fcc50d056a 0x144c18447638ec6 0x93c342451387f2) (w 0xbfc18283070022 0x7fc01b84428023 0x39e06980e68887 0x198a084c3610211)) (q (w 0x94427247778eee 0x1a743aa47878c26 0x1dc14882d08eab 0xcd43c94291877a) (w 0x12de19a84b68f17 0x13923c6c053012d 0x45c33a46ef8dde 0x1e3e051857a8ceb))))))) (q (q (q (q (q (q (w 0x1a4235dc1910d75 0xf642bb469185fa 0x1ad61ec86b48aef 0xbca17dc2fb093d) (w 0x65439b42f387a2 0x1cde1e8878a893f 0xcf2130c6b704c1 0x2ec07c433d8632)) (q (w 0xd7618d835c81f3 0x1d5a37fc1990dfd 0xc6c1c547578332 0x56635b81588717) (w 0x132234cc3d30d31 0xf6c3a044c98326 0x1ba60c886e887b7 0xbea35ac1950d69))) (q (q (w 0xf5426442fb87a6 0x1cb635b872c8993 0x8d21edc19507b5 0x6f4138474184a2) (w 0x1e2e187843084e3 0xc32088c1110215 0xe340e0479385c6 0x11fc1a08077061a)) (q (w 0x97422241c185c6 0xcb401081ce8683 0x195409b84de8043 0xd0612c8340839f) (w 0x4a21c6c3990a45 0xec42dd42ef85de 0x1e561d885be88ff 0x1e5e1df822507d9)))) (q (q (q (w 0x3023ccc09b0a61 0xecc2e440c1887e 0x184c1d786048f37 0x1b741db86d48f3b) (w 0x1e860ff849c8f3f 0x15f23d1c0990a55 0xeb42eb47a58ea2 0x12fc24f47a78ba6)) (q (w 0x3d41b444bf832a 0x175c35085d286d3 0x26428447a98ba2 0x130e26181c68f57) (w 0x4222aec55d0b81 0x8841e4410981ce 0xc411f81bb0386 0x171c18786ca8443))) (q (q (w 0x1eb62eb85c90ba6 0x1ebe273809b0a5d 0x12723d8c0a90051 0xeaa3d9c1ff063e) (w 0x11c4343832b0ce2 0x96412e8433086a 0xcd409c808d00b6 0x9760b783cd078a)) (q (w 0xbf631482fd0c2d 0x232060c0550181 0xf341e2833502de 0xa4175830c8757) (w 0xdb406982908ce3 0x150c01482e3077e 0x27c2984291861a 0x130a2a1c02906db))))) (q (q (q (q (w 0x812261c2b9057a 0x12c2102c2950642 0x130a08ac1150642 0x89c08a429584ce) (w 0x45611081d30792 0x88619083230701 0x99c11082950ce1 0x7940eb42958052)) (q (w 0x12c604f846883cb 0x130e35a81350dc5 0xb420aec04d02b9 0xbac17e46e3850a) (w 0x9b4148802885d7 0x6c40fc83ec84db 0x6c40fd83ec8523 0x50e0a180d883f7))) (q (q (w 0x13a2113c2270791 0x2a404f85270e92 0x1ed601480ab07de 0x1ede014809f0a55) (w 0x24007801308e5 0xae437c820288e7 0x11a414d82d08407 0xb9214dc029013e)) (q (w 0xa417186510c06 0x116c23982ea8573 0xa6e014829b0572 0x71a175c0ab0051) (w 0xb8416f86510ea2 0xb7e014830d05c6 0x1e4c01442e18536 0x11cc33882fc88d3)))) (q (q (q (w 0xa6e14d82e108b6 0x97423880e10659 0x16c35f830f0866 0x198c27486690cb6) (w 0x98c336864f0b4a 0xbe40548229022a 0xa405280ab07de 0xdc3da85a4822b)) (q (w 0x81417682430b12 0x2ac1f782f90536 0x13a2170c029014a 0x7bc257843b00b6) (w 0xaa429382e10f6e 0xfbc17c8115061a 0x27c05280a90156 0x1944337829b0052))) (q (q (w 0x1a1c0f78526822b 0xf1405e819f086a 0xa7c38242e1879a 0xb84297429f8626) (w 0xa5417c87b7053e 0x27c05480ab07de 0xa433882a9057e 0xb8608a829b0482)) (q (w 0x974070807b0855 0x140426e83ef0272 0xf1405280a90156 0x1ee2cc83150052) (w 0xa5431e8645061e 0xb8432686410c92 0xa6c1208229022a 0x7541a78302822b)))))) (q (q (q (q (q (w 0x97602a831305da 0x1b5c3a480870a89 0x22415342958cb6 0xa542d242e183aa) (w 0x97429a82e1052b 0x89c1e481c7051e 0x90433884e902ba 0x2a405282f90536)) (q (w 0xbac1f78029061a 0x11441894227822a 0xa5429a425d80aa 0x117410f82e104ba) (w 0x2a40ae84e9044e 0x29417583ef05f2 0x45418f8029061a 0x57614d82410ce2))) (q (q (w 0x71419183bb05e9 0x27c0ae83250386 0x8fa0aec029061a 0xa414d81fb053a) (w 0x7ee05583ee8387 0x10ec3d884dd00b6 0x5b431e81ef095e 0x16641108501001a)) (q (w 0x35c06880d50c9a 0x57415482bf0386 0xb7c006c1150052 0xa4417282d280b7) (w 0x3414d82410052 0xe1c32240d780b6 0xa7c187807b028e 0x35406882290c82)))) (q (q (q (w 0x2ac05483210c7a 0x192432882030052 0x16c06b864d0572 0x3414d82410052) (w 0x16e2588028801b 0x160a03dc1870211 0x7b2068c59f0e92 0x964157831b0682)) (q (w 0xeac0f782f30cf2 0x11c41a280d1066a 0x1cbc21a86870866 0xf341e2819f086e) (w 0x133424c84ca81ab 0x1d242c340d7879a 0x149c06b80d50b46 0x2f40cf84330d1e))) (q (q (w 0xc7c143807100f6 0x25417c8689054e 0x98c04f80a9006e 0xc4c018824507de) (w 0xaf40e982eb061a 0x6f40dd83cd078a 0x3401480a500b6 0x27c23485308063)) (q (w 0x340188029057a 0x13342bb859e801b 0x33435240318b26 0x14aa03dc753021a) (w 0x27c006805b04ce 0x27c29340958052 0x14ba06bc02901ab 0x254014809f066a))))) (q (q (q (q (w 0x4e426340d781ae 0xf341e280d7011a 0x3402d82690492 0x25604a8029013e) (w 0x25206bc1010e09 0x7ec01480a505f2 0x1e5c13640958052 0x1bb437c82d10502)) (q (w 0x34014854305c6 0x2243c64115812a 0xb8c15182d082bb 0x150a0ddc5430052) (w 0x4520e1c1150cfe 0x70601485430382 0xdec27180d10ca9 0x2f40cf84370e5e))) (q (q (w 0x25c01b81c10196 0x78c1ac82a7050a 0xf140e18273077e 0x343cb8249079a) (w 0xbe418f81fd0152 0x1bb40dd80ab07de 0x150c08a82e30df2 0xa4052805b0052)) (q (w 0x2540ff86aa801b 0xa408a8543001a 0xa612b858c801b 0x3406f841f0241) (w 0x5601c801480b7 0x25628c83d50a5d 0x34014843d0b19 0x32e1b081ea817b)))) (q (q (q (w 0x3461b082230791 0x45626f80df0999 0x167a0ddc1310e15 0x10620e0c65501be) (w 0x134433a82530072 0x5140a141c38baa 0x34637280d08287 0xc220a2c00d0751)) (q (w 0x3418241d3801a 0x7ae006830683c7 0x8c20f6c00d0469 0x3411b41ef801a) (w 0x7f6006849283f7 0x10f210fc00d04dd 0x3434e4221801a 0x8c60068480844f))) (q (q (w 0x12f211ac00d0815 0x342554237801a 0x95e00684c08483 0xfc212cc00d079d) (w 0x34013425d801a 0x98e00682c6804f 0x1a82134c00d0d45 0x34244426d801a)) (q (w 0x9ce006869884df 0x1a52140c00d0c15 0x3434f4287801a 0x2b600680ac851f) (w 0x1b42148c00d0d25 0x3427c4295801a 0xa7600684c88537 0x1bd214fc00d0df9)))))))) (q (q (q (q (q (q (q (w 0x3422542a3801a 0xae60068406855f 0x144a15fc00d0dfd 0x3400842c7801a) (w 0xb7e00687568023 0x1d52170c00d0e81 0x3425f42e5801a 0xbce00687a885d7)) (q (w 0x12da17ac00d0745 0x3420a42fd801a 0x4ac01280e4801b 0xab41598448804b) (w 0xace04e852c855b 0x14b2182c6cf03a5 0xb740f54307813e 0x8ec09043098496))) (q (q (w 0xc4e38d81ea8477 0x127a18ac0990a59 0x8fc3094305860a 0x5ec2af8620847f) (w 0xc8e0eb82a68643 0xb82192c3d30cd5 0xf1c12881eb0e36 0xd063c28172865b)) (q (w 0xd3e04480870db1 0x169c2e280890201 0x174a1d1c57b0322 0xb5c2e4820703ea) (w 0xc7c382870f03e2 0x5dc2bd871300e2 0x6442d383a3012e 0x81c20487ac8753)))) (q (q (q (w 0xb6422982d10466 0xc7c1d4832d03da 0x1c426882510ba2 0xdc0bb8713008a) (w 0x172c1e580970e0a 0xe8c2bd870f04ea 0x169c0c381910b4e 0x9409441778322)) (q (w 0x25604f8094804b 0x1c72014c2f90051 0x89c0f94095812a 0xd84357822283e7) (w 0xe3c39d82368447 0xdf4113848e865b 0xea63ae85c68747 0x7ca1d5c13906f5))) (q (q (w 0x9ac1c243c5826a 0xf260ff82d6878f 0x9621e6c42f04b1 0x97c0f543cf8906) (w 0xfc612781d287df 0xe7612f839d07dd 0x3f42f5815b00d1 0x56e081854881fb)) (q (w 0x7b41f7c45904ad 0x1ccc0dd8548880f 0xecc0fa83cc8377 0x5c60b88714879b) (w 0x1452018c0310b19 0x2c604a871f0162 0x10262eb83af0b91 0x1c1206bc59101ad))))) (q (q (q (q (w 0x154181440b8112 0x1ec15284ac882b 0x102c06b8055082a 0x1d4c06680e480f7) (w 0x91c01980e5821a 0x102c06b805500f6 0x1ee20580550606 0x1c1206bc40b0829)) (q (w 0x35c08286fb010e 0xda203dc40b00f6 0x6241dd83ad061e 0x16942c5815b0b3a) (w 0x11941c9873504ba 0x9442cf81d304e6 0xa426683430502 0x26404e809b09e2))) (q (q (w 0xc7c19485970162 0x1ec2c9859b0b46 0x80a03dc5a10a2a 0xf3c1a640b1857a) (w 0x3341b5826081af 0x43609a811a819b 0x80e2d7869b0ed5 0x98628883610cd9)) (q (w 0x1b7a0bfc17f0b79 0x2c1a042bd83fe 0x1ccc07786c48653 0xd061d8874481df) (w 0xebc003417f82fe 0xe541dd4007888e 0xda60c485ae869b 0xf3e23e83010b5d)))) (q (q (q (w 0x16ba205c16b0d65 0x1056323855f0e9a 0x102e1e583c30815 0xd341b0814902a9) (w 0x50c1ce86228833 0x1b34247841902a6 0x3d408e84210d1e 0x2ac26c81890c32)) (q (w 0x11f41e181a3014e 0x9c20a83af0c3a 0x16bc01b83cb079e 0xa1c311439d8e72) (w 0x189c2da868d06b2 0xdc430c800701e2 0x68405584d90f06 0xebc23e80a70146))) (q (q (w 0x55c39c85af082a 0x3c434641a1873a 0xdc409b80070c46 0xebc23e80a709b2) (w 0xf2c1e78027082a 0x16bc39c81310346 0x68409881a302ae 0x1c0c385ae800f)) (q (w 0xdec10d8034800f 0x474129868f091e 0x188c26c86750f3a 0x30c316804100a6) (w 0x178439c83c3072a 0xf3c013854b0c36 0xebc00380370796 0x11f408380f5082a)))))) (q (q (q (q (q (w 0x189a01ac5af06d2 0x1a3c21986b502d6 0xf2c0138135023a 0x3d42ca8409006e) (w 0xebc1e7800706d2 0xd842da4007882a 0x54c003862300a7 0x10541d78739006a)) (q (w 0x16bc0c385af08fa 0x93c10f4007812e 0x11b424a8006806b 0x10541d785af08fa) (w 0x4de3b78096800f 0xf0c23b84af074d 0x86e235872c8343 0x1a10fc30f0659))) (q (q (w 0x1cac317428785ae 0xda60ca8176865b 0x3b607686c10c65 0xcf20a2c3d30289) (w 0x19ec0bb433d83be 0x4021b8c1910326 0x15404b8089087e 0x119c0bb410186e2)) (q (w 0x161a080c1010326 0x15e43c784ef056a 0x4040cb43718156 0x4060c9819902ee) (w 0x1a2c1b441978ad6 0x1ea0cbc101032e 0x87a080c1970202 0x174c2e885d70f4e)))) (q (q (q (w 0xc843b54197812a 0x18fc3a6876a843f 0x87e10f83ad0aae 0x174a166c2cd054d) (w 0x1de21b4c5a7076a 0x6641f24395826a 0xe9e1eb83f0873b 0x4321d6c3b30d95)) (q (w 0x1adc10d410d832a 0x7160e283648437 0x1592179c17705e5 0x65426143658632) (w 0x2361ec808c832b 0x65a17ec3d105f9 0x25405e419782ee 0x70e0bb81c2817b))) (q (q (w 0x3207ec10301f9 0xdc4013400d87aa 0xbce04a82f286e3 0xaf202dc19900b5) (w 0xf5c17a42bd801e 0x2f60bb80bc85eb 0x16a21e1c79b0ba5 0x17ca1dac5f1076a)) (q (w 0x16921d9c5e10766 0x18e4337850d07c6 0xf460fa8406879f 0x167c2ea816b0ccd) (w 0xf5e17a866687ab 0x441ecc6cd04ad 0x32e065822287c7 0x1df21b2c33906c9))))) (q (q (q (q (w 0x25c2c6802900f2 0x2a42e543e582ee 0x169c1d885d687e3 0x175412785c6880f) (w 0x105604d84ce8813 0x220cc24f0b75 0x82a000c0bf035a 0x1e4433040bf8006)) (q (w 0x176220fc5d30b3a 0x2542ea85d100e6 0x1086055809480e7 0x10ae27e81690b91) (w 0x7d412c8483068d 0x2542e485d30786 0xeae12983aa8787 0xcaa217c13506f5))) (q (q (w 0x5b428a40218042 0x18541eb8636886b 0x10d621a84ea87af 0x10f62dc830f0b6d) (w 0x2fa225c51d0b39 0x1540978303005a 0x2fe07b839c805b 0xc32097c02d0b8d)) (q (w 0x17142ed86c30162 0xd2058c5cb058a 0x17642e884f50052 0x116e36285d488a7) (w 0x62401380f500b5 0x16340bb80950bca 0xc3c06b445d806e 0x81c2e385d303ea)))) (q (q (q (w 0x25402d80270e0a 0xebc16285d102ee 0x85c129838a88cf 0xc3c19d8233068e) (w 0x13442e9824103ea 0x1c140228207025e 0xb1429e8177012a 0x119c07a85d1075e)) (q (w 0x9b2097c58d006e 0x104c03e80fb003e 0x5b420683e90806 0x8d4216816502be) (w 0x534097802701be 0x18423380f5031a 0x17642e8845d0016 0x17340bb8095063e))) (q (q (w 0xdc1d7817b0a7a 0x176a030c58d012e 0x3bc0a3412f8a92 0xcd422d40ef8e66) (w 0xfdc2e9418d8666 0x3d418f81f106ae 0x22a103c09500b6 0x19d2045c333066a)) (q (w 0x174c097840907e2 0x7b4124808b0ed2 0x175c18f85d9040e 0x16c15f80f50262) (w 0x96435484570b8e 0x8b4097c09502ee 0x28401442078b8e 0x4c404582e5042f))))))) (q (q (q (q (q (q (w 0x17442ec8177012a 0x8b60dd85da8117 0x1da410385d300e6 0x37c2eb831f065e) (w 0x96435486e10e5e 0x1cfc045809502ee 0x1ce2c685d1025e 0xc9c1a3822d0ba5)) (q (w 0x96424186e1045e 0xcd42ea809502ee 0x22c11682f28117 0xcd42ea838106b2) (w 0x4bc37080730666 0xc7c0bb809504b2 0x16342e880df0bb2 0x1a1c22040738b8e))) (q (q (w 0x22e0dd8361083a 0x1a1c16183890749 0x70c05084528377 0x176c0c6808b0baa) (w 0x1cc10f80070162 0x176418f8177012a 0x171c2c685d101be 0xdc1a7809680e7)) (q (w 0x3d408381210117 0xddc1ac83530163 0x37c18f8177012a 0x101c10f858d0ba2) (w 0x17540588548831b 0x6ec20e8491031a 0x176418f8177012a 0x9242c685d101be)))) (q (q (q (w 0x176c203821f00e6 0x22c14a40b18bae 0x41c1a8813103e2 0x15241b0868d01ea) (w 0x2c419983350baa 0x5dc10f84070bb6 0x171c2e885d9063e 0xf92039c0730492)) (q (w 0x85c25d408b8142 0xdc045873e8163 0x8d4216858d025e 0x22e0bb80950ba2) (w 0x8d42e486b1043d 0x173c0bb80950572 0xf92097c5d70b8a 0x10b42e880970106))) (q (q (w 0x7f42e5412f825e 0xb6410f82a907da 0x7fc0fc823d054e 0x17240bc828505a2) (w 0x134185834f00c2 0x173c0bb8095025e 0x4be11485d70b8a 0xfc20bcc3350ed1)) (q (w 0x1cc05084f5056a 0x175419a81c30116 0x174406f85d9012a 0xb32039c5c70b1a) (w 0xd3c0e3867f04f6 0xd841a88107038a 0x173c08482550a92 0xc7c13f81170b8a))))) (q (q (q (q (w 0x87c2ed800700e6 0xe7c3b440738116 0x175c2e885d3032e 0xc7c08485da8117) (w 0x10b425d808b022e 0x96435480df046a 0x17440bb8095080e 0x1cc09785a7029e)) (q (w 0x22e2ec858d0bae 0x175439b80a50b95 0xa405884d10116 0x8d4247842d0976) (w 0x4bc2d3840704ba 0x5dc04a80df00e6 0x175c2c685d10bb2 0x22e128826880e7))) (q (q (w 0xf22058c6e50ca1 0x8ac1a5410780de 0x52e067814a825f 0x63604480870919) (w 0x6ee27081390ba5 0xa6a0e1c24908f1 0xacc2eb41c78ada 0x1a0fcc5a10326)) (q (w 0x8d2103c21f0792 0x19aa10bc1f9043e 0xaf43d0422d856a 0x206040834a845f) (w 0xe9c16c85ab0c25 0x10e410f86cd03c6 0x16140fc86b5078a 0xacc2eb816f012a)))) (q (q (q (w 0x11c34d423d856a 0x7e41ec4255843e 0xd9213dc2b3012a 0x8c4172828d03be) (w 0x9ec0f181d3042a 0x17e42af826b04aa 0x175c0b7809503f2 0x8f433282b50566)) (q (w 0x77c125836484ab 0x8c41728269051a 0x7e42fc855f0dee 0x175c0b782ff012a) (w 0x19b20efc509056a 0x8c610f82d90cfe 0x5141c9862d0cd9 0x184c0ef821f0462))) (q (q (w 0xad411e866504aa 0xacc2eb850902de 0x93413441458cd6 0x10341f58445055a) (w 0x120c023808083bf 0xd6432f80f704b2 0x199413583c70e66 0x175c2c28169078a)) (q (w 0x206159809503f2 0x184c0408131051d 0x19b419085bd03be 0x17e42af82db05ba) (w 0x2542eb81f90c8e 0x1bdc33540818566 0x189404081f905fe 0x16840a280070a12)))))) (q (q (q (q (w 0xb6c12684488103 0xc2415681fd04d2 0x16820a2c2570d9a 0x175c2728133051e) (w 0xc120efc5850566 0x7aa118c16f056a 0x10e4366800703a2 0x175c04a8169093e)) (q (w 0x195a0e8c5850566 0xdc08f81eb81be 0x744124869b047b 0x5a424f84330d1e) (w 0x87c00381ff0b42 0x2540fc861303be 0x20427281330a12 0x7462c282b30bae))) (q (q (w 0x139412882310cd5 0x161415980950bae 0x206284808103a2 0x7460ff82390835) (w 0xc340e8800705d5 0x16142fd86490552 0x99c15985d7012a 0x9820e8c0810c6a)) (q (w 0xacc2eb81f904ce 0x20431a866b03a2 0x5a42d041d189ca 0x175c28481d103bf) (w 0x77c2eb41d18566 0x3d4221811c8463 0x7fc217835906aa 0x10dc003868f0e5e)))) (q (q (q (w 0x8c424f83c50866 0x17ec32481d10cca 0x1614099809503f2 0xacc2eb850909ca) (w 0x3ec1b0877e8463 0x113c21784170cca 0x84c1aa81f706b2 0x4740f680f503e2)) (q (w 0x1a3c38c872f058a 0x7cc2198437000e 0xd1404a81f9093e 0x161415985d70266) (w 0x8c430986ef03be 0x175c28484e50b0a 0x77c28440fb8566 0x16820efc2b30bae))) (q (w 0xf14003869b047a 0x4cc0fc81d10cca 0x10cc34780fb0492 0x175c04a81df093e) (w 0x3ee27285850566 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,513468638280433670),(3,1785979),(6,626464155300031761626482327608),(8,106394327491067842671681628),(10,44131105699797614385815567),(16,7261360160768999016160686343028808),(18,96768768688296),(19,11677450286),(20,12886147129),(22,1053962173465092266),(24,111230030769548350676860982),(26,36574175471427284128694297),(31,114363102445713),(33,14697603155),(39,114363102257291),(41,139104396075188),(45,38690127697123120064577550),(48,7084391979905876451392),(52,1139542662825017516),(53,116560246309013),(54,873796744135131270),(57,12885426223),(59,16443408564),(61,1433654),(63,10268860558),(64,95667713097825),(66,76171182131347189529133243),(69,38690127670119666389860369),(70,34155991687204314250936368),(74,1572993),(86,4722915975356673032254),(88,229),(94,7084234338522332807190),(95,91277847448039477437923375),(96,932341339932147846),(97,873792345753075846),(98,873796743799586950),(99,124804368777350),(100,26911473698),(101,9335137998015148204208),(102,139104395591853),(104,1139543212648104130),(106,1843302),(107,38690127715161159886159914),(108,1026919682631098536),(113,1324114368627269655),(114,70729023424475179238113414),(115,16980517037),(116,1515583),(118,1080987069696835665),(119,626470506329940769437509845136),(124,54979474079787),(125,8670902055434068295794),(126,9335133468023953154219),(128,639039),(131,1058466322848080019),(132,9335137998015013798062),(133,1053937981860438154),(134,11142342363015744405542),(135,1053944579064422538),(136,1053939631262097546),(138,79167991635984),(147,34156139337730742043402257),(151,896305464665092214833709375530),(155,12550561934),(157,4132521059414798778384),(158,797233348962942992),(161,8892357570357997478059),(162,67793224235547573242109799428098867225),(164,1080963428250927248),(165,1080969475833340048),(170,12081062034),(172,8892375595203142484102),(173,9335137998015013806255),(174,1695879),(184,1085473625216508057),(185,1053962723422486666),(186,12886417560),(187,12885426239),(188,886401642377635721902182293551),(191,1523835),(198,10134569080),(199,6711361570),(200,516155),(202,4169256925423617753102),(203,1053947873706115122),(208,1069617372876151744336341958694),(210,80273610948675),(219,14698561629),(221,8633940996796946661425),(224,131948911910951),(225,132498466873425),(226,139102919499970),(227,12483674175),(231,1080943082251624495),(233,1585337444088873040),(235,113263121064070),(236,1080943079768596527),(239,10201481273),(240,31737992514565309171515426),(241,1585337444088905816),(242,128106930692230),(244,1139543212648243401),(245,62675854155815),(246,1504246261309063182),(247,1504246261309063238),(249,4722915957762473525296),(252,933951),(253,1504245711217672206),(254,4722915975356673097790),(257,936862534429950075),(258,9298244509316631060680),(259,14094557307),(260,120409074032811),(261,70730204160225930346872970),(263,13355992207350704087117),(267,237510216122482),(269,1085489020795371696),(270,2064577),(271,1917051),(272,38690127512476085635137558),(273,9335137998015148204232),(275,227057742069822),(278,62678673072153),(279,71032804635591001771557038),(281,3416427),(282,237503102533694),(283,230906032767038),(285,91280799264862891749457934),(287,936859786455957582),(288,228707009511486),(299,235304079278142),(300,233105056022590),(302,227057742012475),(305,4169450602750334599185),(308,4722915975356404596798),(310,38689869460746876463071270),(311,38690127755702903992107070),(312,1008923428546789520),(313,4464634536726706651192),(314,15101067328),(315,72543814313632103021019278),(319,1085496717980950733),(320,36574175471427282584936465),(323,14094516347),(328,100953939941839588544659470),(331,1585329197751697487),(332,131953073193023),(334,549505679355207728),(335,4501550542872262606910),(337,4501550542872531042366),(343,38690127512471687051690022),(345,1581170),(347,297135835857880420980431011864),(349,1026940025743884441),(350,8670996659618042208395),(351,38690127697123120131727374),(352,16980344949),(353,3449191),(355,106394770212925612774916193),(356,13356284949573491581026),(357,1163399),(359,76472970792326687863947406),(367,4501550551666811920431),(368,12322861933837510909966),(370,38690127778214854143754296),(371,139103993290957),(373,4722915957762070798353),(374,114363102478511),(375,8633913992795529773222),(376,130305953980587),(378,4501514514075243634750),(380,10201079865),(381,1585333595798102089),(382,36876702119275415650943024),(384,15772115119),(385,96218677100678),(387,1843314),(392,194621209395299),(393,1508776250423607376),(394,1253490),(399,227),(401,7969939309027394764934),(402,8657977441),(404,1053962723153895571),(406,1053965465825337440),(412,36573880323514957749043234),(414,540489686490685474),(415,1621361844068098120),(416,12483256435),(417,53332287078425),(422,139104060072082),(423,105563250835520),(430,4021867640762111950914),(431,200118633341003),(433,932341891634348177),(435,139102919475357),(436,1053947878404218944),(438,2064609),(439,1053937981860438159),(440,106114549751854),(447,16912859199),(453,61579966644258),(454,123155772538969),(458,72544183090809514660061227),(459,112443752364280191271059506),(460,85772108308569),(461,15637995687),(462,11142297321521979711530),(465,38690127742186056587919408),(467,1585329197751664719),(468,113262583201849),(469,111225898279994890541080593),(470,13355924648408021327914),(473,128657491779707),(474,128655343706179),(476,15975159617400802197518),(480,1139540462862491827),(481,579421831926763132888407343166),(482,38690127742164614903169071),(483,1085497266461343889),(484,129207314825423),(486,38689611206323248063561770),(487,1693492013390037108),(488,316949526242568699889706319886),(490,131954281152569),(491,72543814246031373862895678),(493,34155733486838174628380719),(494,1751936541212688390),(495,14698496151),(496,1769950939722170374),(497,594273484145079411590803718206),(499,1823994135250616326),(500,26039058466),(501,27448344610),(503,184176788586558),(505,72846193360509896266252482),(506,3547439),(508,138548666441817),(509,3186959),(511,111830139837875022511693879),(512,3186967),(514,19797934114),(515,105565599522880),(516,8855365002463449587776),(517,37178933357979900538388518),(518,27112800290),(519,12550791341),(520,1049453076279591087),(522,102265117949968),(524,8855274878243026100282),(527,96722699510158334360010800),(528,1843329),(529,1204366),(530,12550873234),(531,1053947873639292992),(532,14698496142),(533,8043645190834743615543),(534,3547447),(535,111225898279994890608189487),(536,80273610948710),(538,85772108505145),(541,3547457),(542,1053944575104409658),(543,13893132463),(547,98967590600818),(548,15052993570294320398402),(549,128650578780214),(550,1080944184179867760),(552,1630350),(555,3481935),(556,3514703),(559,2064537),(560,1433735),(561,85771705991302),(566,15772115083),(568,3383655),(570,128104850071694),(573,24227119138),(575,1080966173405634672),(577,3481963),(578,123156980039743),(579,500915750973232424705161973518060919259202),(582,80273610948728),(587,132502963167313),(589,13577312604388730871887),(590,8670987639222433071242),(591,11806492703664302841873),(593,1058470171944542378),(595,1053922586415644778),(598,13892763787),(601,1026919683100868776),(602,9335151502766045298844),(604,3383667),(605,11437499272096421175334),(610,113254932537383),(630,1080926589241925649),(645,83567246254135),(656,95667175809040),(665,14161174670),(667,13208413754460270772294),(669,139102919409821),(671,15033966688),(674,1228815),(676,1139543212648317098),(678,11437526296992653131814),(680,450396249506594822),(682,14765744211),(684,936845487570288749),(686,1085496715295563834),(688,76171182131347190535807180),(692,8412701699739672010895),(697,123151745146919),(698,9298244509316563935374),(701,12886327359),(702,873801141846098054),(730,16980476084),(754,864787345521631296),(759,113813011087375),(790,139104597450987),(825,1058470170803527855),(826,1080969473349263407),(827,12322934001327489499206),(830,13872496542763753201720),(832,120410080764051),(833,12953534527),(834,1080987066072694873),(837,1581110),(839,3383599),(840,12322906976431257542726),(843,13355929156955920621615),(851,1080925488857841736),(852,3481959),(853,139103322202314),(854,13208386729564038815782),(855,15839617219),(858,1441214007528063023),(859,16175112368),(860,113811266068646),(861,11142315338119512449038),(862,16107708528),(867,1139543212648317130),(868,1581176),(870,3514721),(873,3449143),(874,981864992377716826),(875,138548264124550),(876,864771402066083904),(877,1008886590141939808),(878,837749804301860922),(880,3481903),(881,14765744275),(883,13208413754460270772262),(884,11437499272096421175318),(885,113813010702478),(886,14765744323),(887,927820695726317583),(888,128655343706227),(889,3383607),(893,80273610948662),(896,1597596),(897,123158187999289),(898,13892968598),(899,8053448743),(900,113811266068650),(902,299611716231621604707718938658),(904,15680281961188467425322),(906,132504104665263),(907,139103322202322),(908,3383631),(912,1085495067035623600),(913,13208413754460270542886),(914,12550791307),(915,96768768688143),(916,927821796849270862),(919,3481969),(920,1080987070167130256),(921,1139543212648169648),(922,3383659),(923,111225640025575111036100625),(925,3449203),(926,79169199742992),(929,1134986275297042479),(930,1523770),(931,119852807610407),(933,1693423836756484184),(935,12549775403),(936,1794243),(937,8633913992245169733770),(940,93698650647388621143105574),(941,12550873269),(943,139104060399773),(944,450396248902615046),(945,837753100084912186),(946,14942272563558670942214),(947,864793391291850816),(948,108203104088588605979025455),(950,11437733490063571353655),(951,12550594707),(952,128655343976571),(953,128655343706232),(954,128657491189880),(955,138554170097787),(957,1058466322848465038),(960,16912957563),(962,14161502355),(963,927820695726727249),(964,13208332681418425950255),(965,5387070839946763657315),(966,13892763783),(967,11678195775),(970,102262836756595),(972,2064529),(975,8043618165941666365563),(977,16107380848),(978,986391132530360454),(981,10537025560),(983,983056),(985,8670956116773820547210)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47c2d081eb0b09 0x10cc34780fb0dde 0x139409981df093e 0x175c04a858503f2) (w 0x2a431a40fb8566 0x139207dc0fb0102 0x175c0ef849f0152 0x3ec2c282170876)) (q (w 0x20431a82b3012a 0xb6418981ec8103 0x3ee16b82d103e2 0x202077c0e701dd) (w 0xbc41df4081862a 0x32e065873283a3 0x175c09e813f09d9 0xcc105413d8102))) (q (q (w 0x8b428441df848e 0x7e429682690132 0x5bc3d541eb864a 0xc940f9852d0cd6) (w 0x1c8c32b41f783f2 0xd8c12280db0392 0x97c30984e50092 0x82e1248081049e)) (q (w 0x184a012c1250049 0x4ac12280f5025e 0xe6c32b832f004a 0x964241808101d6) (w 0xe1c199838506b2 0xb0c335820b0cca 0x9240fc8325046e 0x8ac11f402583d6)))) (q (q (q (w 0x3ae0f882490392 0xd2c075832f0cad 0x204012812901ea 0xe141ac82590906) (w 0xe1c19987330cbe 0xb0c335820b0cca 0x9240fc8325046e 0x960fb813103d6)) (q (w 0x3ae17281dd0e19 0x834075816b0b41 0x36c09480f50696 0xd6432f8333004a) (w 0x19941c28733070e 0x17e42af866b0416 0x8dc16180810c8e 0x7e419282590906))) (q (q (w 0x7dc09881eb0492 0xad417240258cda 0x68c0b881670a12 0x2040fc836b088e) (w 0xccc1c2866b064a 0x942eb813d070e 0x199433681eb0492 0x3ae0f58613049e)) (q (w 0xe1c075804508e9 0x184c3c3824f0cca 0x9409e82490102 0x82c33240eb83d6) (w 0x4b4122839b070e 0x8dc16180810092 0x4f412481f9064a 0x3ac0f5866b004a))))) (q (q (q (q (w 0x4ae20883868093 0x124272825f0cca 0x924012813d01d6 0x5fc012c08103d6) (w 0x204012821f0602 0x941838634804b 0xabc1ba838a804b 0x84412c86a90d5a)) (q (w 0x1a42024c30f01ae 0x27c275408187de 0x4be04e846281d7 0x4f60da81b10ce5) (w 0x664093834309e1 0x49e24282990a42 0x42c06280710791 0x6243a884ad0f1a))) (q (q (w 0x6642cd4167830e 0xf4c0e941718afe 0x7ae0a8855083bb 0x14fa0fbc6c90129) (w 0x108404a81f707a6 0x7de1338242812b 0x68a0fcc2e30dd9 0x1dd41e8415782ae)) (q (w 0x82e04a86610c4e 0x1b242ec81930b45 0x9241298558841b 0x1984313820b079a) (w 0x61c0388173012a 0xdc09180f50c2a 0x12341808055041a 0x114273804b00a2)))) (q (q (q (w 0x2541d1420b8312 0x5600a8728841b 0x84608a80390989 0x74a0cfc095033d) (w 0x2540f141d3812a 0x84e04a837a83c7 0xde210bc09506ed 0x2541be422b812a)) (q (w 0x7f604a81fc845b 0x89a110c0950441 0x25411a4227812a 0x8d604a82368463) (w 0x95a11bc0950481 0x25412c4239812a 0x8fe04a825c847b 0x9b2120c09504d1))) (q (q (w 0x2541374243812a 0x2b604a80ac8497 0x1d2a126c095055d 0x25424f4255812a) (w 0x96604a82be84af 0xb1a008c0950021 0x254172425d812a 0x9a604a82ea84c3)) (q (w 0x7ca02dc09500b5 0x25406b41f3812a 0x9b604a83e281af 0x107a137c0950755) (w 0x2541e2427b812a 0x51604a8144851f 0x3ea14ac095085d 0x25404540fb812a)))))) (q (q (q (q (q (w 0x12604a80488117 0x782040c0950101 0x1cbc14a822d0432 0x4d432585fd0ac6) (w 0x5de0c98176812b 0x171c0c9c30f0759 0x18e20f0c5d10b92 0x1dc25a421987f2)) (q (w 0x3c4382838704e2 0x82406c80870156 0x3343ad8425014e 0x87404e81890346) (w 0x61a03bc13f0d6e 0x1de03b818901fa 0x366246820b026d 0x35a03bc0770439))) (q (q (w 0x62407a80250f16 0x1184060872903ea 0x622060c07702ee 0x118406086d50412) (w 0x30418084a68183 0x3433140c188c2 0x1c82006c2a90436 0x3415381d703ca)) (q (w 0x9ec0b581bb0cba 0x1184113843301b2 0x114382801302ee 0x174c04380970246) (w 0x62408180c100ee 0x1722006c0c10f0a 0x9540c7406180c2 0x36605c82270952)))) (q (q (q (w 0x1a4079845f02e9 0x6fc0f381590966 0xaa415381d7037a 0x5340a9854d01b2) (w 0x4c40c3840f024a 0x5cc030829d0312 0x82c012846102f6 0x1c1411a86d3012e)) (q (w 0x341a280c1010e 0x3043c2807702ee 0x5ac154826080d3 0x1840f2820b054e) (w 0x25c03b817708c2 0x5cc01283330e0a 0x341a280690f0a 0x1ec06080870e0a))) (q (q (w 0x34180821e801b 0x414181400d8e4a 0x7ca025c0030096 0xc3c388406185f2) (w 0xcf41154069847a 0x1b8411e40c18426 0x16dc3b4858a81b3 0x53c0cb40f18b72)) (q (w 0x1da42c640f38b1a 0x40e250839681fb 0x3f62e880fd0ba5 0x1532082c46503a5) (w 0x1da418c80df03d6 0xe4413e8550824b 0x73409285bf0e9e 0xcc418c80f7034e))))) (q (q (q (q (w 0xc3c3b480df075a 0x1cec1618231085a 0x49611e8483046a 0x57a09bc13f0195) (w 0x15ba071c16101c6 0x15ea0acc5e500e6 0xec40c7416180f6 0x5d639d823482e7)) (q (w 0x84a0cbc6c70dad 0xee20ddc25f0272 0x6fe12682310422 0xb3a0e6c0b10575) (w 0x2c42b441d78162 0x79e05883f283cb 0x88a0a1c0b10285 0x2c415e41eb8162))) (q (q (w 0x826058822e83eb 0x4da065c0b10195 0x1c9c0fd40b18162 0x8e406b845901ea) (w 0x6b40d481a7076a 0x4c40654137868a 0x8460b5819f0417 0x6ac0d683b107fd)) (q (w 0x940bac3b102ea 0x16a40ad86008357 0x46a0adc31f0356 0x604300811b8416) (w 0x1aa411e818b0b52 0x10b40af814d07ea 0x69c0d6833108ee 0x17b40ad857101be)))) (q (q (q (w 0x62c07a811a8317 0xcc423b83f50c02 0x69c0ad857101be 0x17f208dc5ed035a) (w 0x2bc28d415b82d6 0x5ac0b685c309ee 0x15c2057c11b0bfa 0x6440cc85a90602)) (q (w 0x64409b40af815e 0x17c409f80770b52 0x70c1a34077815e 0x115c241832b03de) (w 0x69c11a823d0586 0x5dc10f81ad0352 0x2bc2f885ed00ee 0x46e057821e80ef))) (q (q (w 0x5ec08d80f901ad 0x17c42f381ad0352 0x1dc0808117015e 0x10ec0ad819e81f3) (w 0xccc1c181310462 0x69c11a82c30656 0x8f4241834706b2 0x3e41da81ad0202)) (q (w 0x6a42f680af0be2 0x4fc2e1411b80ee 0xccc1ac83830236 0xb0c241832b068e) (w 0x3e41da8235047a 0x6a40d380770202 0x17b405785f1035a 0x1aa410f823c80ef))))))) (q (q (q (q (q (q (w 0x15c40cc80df0662 0x69c2f680af00ee 0x69c3c44077835a 0x1d641ce40af835a) (w 0x14dc23b83f5085a 0x4d40d681a701be 0x17f42f680770bea 0x134a07cc5710b86)) (q (w 0x19dc01c85e3016a 0x2d60d481a703f6 0x69401b81d50ef5 0x7fc07a86810242) (w 0x17c400381f50946 0x1aa412183f5047a 0x17b429b80df08ee 0x69c01285fd063e))) (q (q (w 0x1dc2fa8199035a 0xb0c057411b8ae2 0x17d405a85ed08aa 0x3e408d85dd00ee) (w 0x6640d540778ae2 0x1de03b85a90ae2 0x16a4012819102e9 0x2bc0068076815f)) (q (w 0xb8c0f481e680ef 0x163a057c0d1037a 0x159c0b9407780ee 0x10404b40b58c9e) (w 0x1c6408240418112 0xa840eb40d183da 0x1e9207cc1ff048e 0x4162a28007010e)))) (q (q (q (w 0x4141d880870db9 0x4162a280890a8a 0x87c082846d0681 0x46e1f58144820b) (w 0xea4147413780ee 0x2cc2b941458c22 0xbf419a824f0062 0x47c383829d0b36)) (q (w 0x4d411e86e10e5e 0x66c1478029028a 0x93c05985968063 0x4d42d1859b05fa) (w 0xa20adc19b0052 0x252059c19b0166 0xf5c12782970516 0x56c16f80b30e06))) (q (q (w 0xa3c01880390e7a 0x51411c86cd047a 0xec1ee40318336 0x60c2dd403b80ee) (w 0xec09080f502fa 0x57c0a6806507d2 0x167c0e083d502c6 0x51401886430ab6)) (q (w 0x8f437082350da6 0x3a438a40318336 0x13c204ac37f0077 0x2ce3c784ef0332) (w 0x16541c8827901f5 0x61c2258291029a 0x119436387190972 0xd0c06881dd03e2))))) (q (q (q (q (w 0xf2c0cc80390b46 0x29c29082510452 0x2cc08080ab090a 0xec0e3831f004a) (w 0xd6418782c88073 0x1cd431683bb0b02 0x74c13984650726 0x15ac1b8858702da)) (q (w 0xf2c01281710072 0x1214053852104a2 0x71c05981010156 0xdfa01cc0950076) (w 0x49c1b8403b801a 0x5242da835904c6 0x68c29084850262 0x1e3c07480a70156))) (q (q (w 0x1a0c01d80390532 0x58201cc683001a 0x8c401cc03902ee 0x25601c82408077) (w 0x2ce29583670cd1 0x1c12038c18700e2 0xdc299406f80de 0x197406c86ba81a3)) (q (w 0x19d43d98039004e 0x16ec03780270016 0x344012878508fe 0x14ca037c6bd0072) (w 0x1be059806f008e 0x138c31986850115 0xe4308809b013e 0x1c43d1847f00de)))) (q (q (q (w 0x7ca037c52b004a 0xe42ea867502d2 0x95a059c6bd00e3 0x27403840d182d2) (w 0x14ac38280270136 0xedc3d185070b3e 0x1c601c806f0c46 0x67c01381310d71)) (q (w 0x36c04d84e301a2 0x141c0b481630a56 0x2742ea40d98072 0x10cc118842d01b2) (w 0x1bc31183b7044e 0x1e8c03880790b3e 0x18ca038c52b0072 0x190c2ad809f0236))) (q (q (w 0x188c1db87a30a0e 0x1dc038861100de 0x14aa038c52b0072 0x2c00280570136) (w 0x16ec0068087012e 0x11c05940d980e2 0x1c3d1850701b2 0x9c043809700de)) (q (w 0xe403885bb001a 0x8c41fa823a80df 0x1bc2cf40718072 0x2ce01c811e80df) (w 0x48206cc0390239 0xe40cf40e98072 0x40601c816281f7 0x59208dc03902bd)))))) (q (q (q (q (q (w 0x1dc2a8411d8072 0x48601c81fc823f 0x89a093c0390441 0xe411a41458072) (w 0x57e01c823682b7 0x8f20b0c0390471 0x1dc1f341638072 0x5b603b848682cb)) (q (w 0xf720b8c0770891 0x1dc1f0417380ee 0x9e01c802682eb 0x90a0bbc0770671) (w 0xe412541838072 0x2b601c80ac8317 0xa7a0c8c0770ec1 0xe415141998072))) (q (q (w 0x67e03b835c8337 0x1d920d2c0390499 0xe413041a780ee 0x23601c808c8353) (w 0x7ca0d5c03905e9 0x1dc15b41ad8072 0x35e01c80d680ef 0x9b20e1c03907ad)) (q (w 0xe41e141c78072 0x75e01c828e83ab 0x22a0eec0390419 0xe4024408b8072) (w 0x20601c80808093 0x6fa030c03900c1 0xe409241bf8072 0x1a601c8068824b)))) (q (q (q (w 0x842071c03901c5 0xe409b41e78072 0xc601c8030826f 0x70401d842d0201) (w 0x12b201cc59f004e 0x5c20f4c20107be 0x9a0b8c1cb07d6 0x1aa40b141ed8ea6)) (q (w 0x6c40cb41ef8d5a 0x12740874197818e 0x4d405385c4821f 0x126024806883e7) (w 0xccc1ba83830bed 0x1a40f78113034a 0x129c0858111043e 0x1bec06f80c301ea))) (q (q (w 0x692034c0270862 0x6cc00a828703e6 0x17fa00ac0270362 0x123c36d849b066a) (w 0x3a4003868f03f2 0x37c394801500b6 0x11341a88359004e 0x6e40638197010a)) (q (w 0x81c02d40158362 0x1bec03480150bde 0x10c40d781b301ea 0x30c0d8810f004e) (w 0x177a00ac025018e 0x1a600a80c3087e 0x2163cf813d0765 0x1b5c16a82e90e01))))) (q (q (q (q (w 0x43e06181b10366 0xd64137809b09a9 0x31c36386af089a 0x1b6423186d70362) (w 0x940c985f3025e 0x5140b1848f0906 0x1b54218806901ea 0x30c00a810f010a)) (q (w 0x21609d829c802b 0x73a063c2850791 0xa0c191410f81be 0x5040134111810e) (w 0x4be0b481008227 0x6a209dc2b102d9 0x14a209ec095092e 0x6c0c14197813a))) (q (q (w 0x9940f540198032 0x6c400a83568037 0xe4c0c540138026 0x25612d8094802b) (w 0x46a071c40501c5 0xe54059411b829a 0x193c042414d81d2 0x126a042c5a50ace)) (q (w 0x156a0c5c3190636 0x4ea0d7c0b9021a 0x5b209dc48f0556 0x6ac14b82fb0556) (w 0x38a0b6c18b049e 0x166c0a7816b05be 0x1b4c32a863b0aa6 0xd7c06b418b82b6)))) (q (q (q (w 0x12941cb817d0692 0x56c39d83eb0916 0x4e404640d7861e 0x504065417d84be) (w 0x15d410281f68363 0x5041e341b384ce 0x6ac09d819a8283 0x10642d6413b828a)) (q (w 0x6e6160838e8337 0x4a04ac2b10129 0x260da8009001e 0x5c01e817507f9) (w 0x2fc02c805a801f 0x284076401381ee 0x97202cc1c7015a 0x25401041758f32))) (q (q (w 0xc3c19a82dd05b6 0x182430286110c2a 0x860ad82c30c1a 0x3e204ac131037d) (w 0x3e618f820900aa 0xd442b0822505d9 0x6e20dac1ff0412 0x10d414041b9843e)) (q (w 0x131c27585270a5e 0x14ac053809d0146 0x4220dfc53f013a 0x8740df831f0162) (w 0x4ae09f812a8163 0x4ac01380130a4d 0xe640e984c70492 0xec36683f50a2e)))))))) (q (q (q (q (q (q (q (w 0x29c051819702c2 0x2c410f81bf013a 0xe34045851e8027 0x28c009812b898e) (w 0x2c43b8809d014e 0x9a009c53f013a 0x45c02b405180a2 0x2c6094802680af)) (q (w 0x42a094c12d004d 0x45c0a3410b822e 0x1160228026825b 0x9a02ac055004d) (w 0x13c01341238246 0x4fe3828026809f 0xdba0a3c1170291 0x45c0844149822e))) (q (q (w 0x65e38480268213 0x3ba03dc07b004d 0xb401340ef822e 0x6fe0ef8026805b) (w 0x9a0b3c11702cd 0x34013404b8096 0x71e1778026801b 0x9a01cc1170071)) (q (w 0x6c401340e581ca 0x9e0a08026822f 0x4e05580130d15 0x5060f381450865) (w 0xfc06f81c90e45 0x97c09884d1032e 0xd6410b822b0492 0x2f20cbc33506a6)))) (q (q (q (w 0x6c609f809900f2 0x1cdc02d800f0239 0x24428c81b101be 0x10b4161819701ea) (w 0x8fc01d815b091e 0x172c2ea85c9029e 0x4c2d3853d0ba2 0x3e0038229063e)) (q (w 0x36c06f80550251 0x62c21681310a9a 0x2460a7803b053a 0x1d120cbc083027d) (w 0x3c048c0070122 0x4c4094400f81f2 0x10b425d81ad01b6 0x26428541b18076))) (q (q (w 0x77e02a81b103a7 0xd4c01e83590375 0xfa400b80f507f6 0x37c12c839d023a) (w 0x53c11481df026a 0x10b41fa823f091e 0x199c32c852f0076 0x176431b85630c96)) (q (w 0x3e4003800f0b7e 0x171a007c31f0026 0x1d9c2ea84090276 0x4c2e685d10b96) (w 0x16b41a0813a807b 0x16c42db85bb0336 0x4ec26b40f98b66 0x19f409c831d09b6))))) (q (q (q (q (w 0x11406180ed00de 0x240d880b100a2 0xa740c5804b0262 0x12a40b583450062) (w 0x10b42a680db047e 0x3e40a783b10076 0xf60078345007a 0x6c409c804509cd)) (q (w 0xcdc0cf4045835a 0x1140ce81dd0426 0xc40e180ad0516 0x18541278659068a) (w 0x8fc24786670c6e 0xf42df85d90f2a 0x4fa007c013001e 0x78a01ec013069e))) (q (q (w 0x1b3404c87630aba 0x2da022c1e70872 0x4c2d88045032e 0x12c01e8361004e) (w 0x9e007831f0212 0x1ba4022c079027d 0x79c21986f3004e 0x424025803d02d6)) (q (w 0x4fa013c00f063e 0x4240258027031a 0x25a013c00f063e 0xd3c01ec0cb0246) (w 0x4242a4804b0026 0x4141704051863e 0x10cc2678719028a 0x16fc2d681e7022e)))) (q (q (q (w 0x42436381f10b62 0x3c0138051063e 0x3c0a08050804f 0xf2013c0270762) (w 0x15240258027031a 0x9418f800f0212 0x9e00985da801f 0x9c18f81b50121)) (q (w 0x9a01ec025001e 0x284274404b801e 0xcd401a817d0a1a 0x18e433486170cb6) (w 0x3c01e804b02d6 0x40201ac00f0cde 0x10b409480db008a 0x5ac14e803b0262))) (q (q (w 0x1e2201ec0550096 0x12ec0e4846f0622 0x10b4161824507d6 0xec0ad826b008e) (w 0x196c13480df09d2 0x5ac2e085670c9e 0xd40078345007a 0xf600787810096)) (q (w 0x9440cc80990431 0xdcc30b8531010a 0x3c025803d006a 0x14c404d84e8806b) (w 0x5ac007803504d2 0x18e400787810096 0x3e007866f001e 0x131a01ac2530119)))))) (q (q (q (q (q (w 0x14ac09c803d8152 0x4c13a829d013e 0x79c028404b801e 0x12e0a284330096) (w 0x12e025836d001d 0x80a028c013080d 0xcd409c808d0492 0x2162db85bb099e)) (q (w 0x214046c3b10049 0x5ac00780550152 0xd2042c04b00a2 0x16b426783350272) (w 0x2a404685b70b76 0x12c028816b010a 0x43734035801e 0x60400b80650b76))) (q (q (w 0xe7420580b30202 0x11c4379868f01be 0x60b580fb0866 0xcd435a843b0341) (w 0x2a40ec401788fe 0xd1406f80170002 0xd406a805102d6 0x1a000c00f0096)) (q (w 0x3c0008009015e 0x6007836d0096 0x3c004c09f0a5d 0x26427a40018002) (w 0x5e04c84fe801f 0xd618e8317071d 0x53c0ad873b026e 0x14613484e88097)))) (q (q (q (w 0x6ac15a800f0a31 0x17642e585d50b8e 0x19609c81ac801f 0x10b425d80b901c5) (w 0x56c39d80350076 0x1462042c3b1029e 0x9ac01f408d8026 0x36c022811c807f)) (q (w 0x10b4022c1e903da 0x53c00086f10076 0xa9409f409180aa 0x154048802d037e) (w 0x10c1c840918002 0x172c2048427015a 0x194a021c15b0e76 0x1974330860f02da))) (q (q (w 0x51424784650c62 0x1cec2aa8390815b 0x1962057c14f02b6 0x16429140b18316) (w 0xc3c05782d905d2 0x24402180ad0162 0x43788745029e 0x19c0c840438026)) (q (w 0x12ec37480b901c2 0x53c01a803b085a 0x202033c15b0e76 0x5a431380770396) (w 0xe9c12780670742 0xd40a284650042 0x1cec1c783910512 0x8cc107814f02b6))))) (q (q (q (q (w 0x86058830f02be 0x199c30882fb0d4d 0x119402c820f0042 0xa240af8233028a) (w 0x2c4187838f0722 0x860a7815b0e76 0xe44010870300cd 0x1cec05680b1061e)) (q (w 0x10c007814f02b6 0x437880130122 0x15402240218e8a 0x6dc14b40438002) (w 0xe4413c814508ca 0x53c0ad873b061e 0x19a4331865b0c2e 0x53c01d842d0086))) (q (q (w 0x1d1400080210de2 0x1d2021c0210c72 0x1cc413b80930296 0x21c02780330252) (w 0xac08e80e501b6 0x4fc04c809b00f2 0x15401681bf0a62 0x1bc401d842d0026)) (q (w 0x843a2814f0002 0x264286402b8086 0x185c31485310096 0xac2b380010de2) (w 0x18e43a280210086 0x541de40218042 0x10f4171871704f2 0x5601080010de2)))) (q (q (q (w 0x13cc267816900c9 0x542e0402b8152 0x2140b48502802b 0x29404f8529061e) (w 0x4c17181b9084e 0x4378815b0e76 0xb600a814f0042 0xe44286816900cd)) (q (w 0x53c0ad873b061e 0x176c331865b014a 0xb437880130042 0xaa00ac0150002) (w 0x169c00086f1014a 0xae01085bb0026 0x5c429b402d8122 0xe441ad82890bb2))) (q (q (w 0x174c21380f303aa 0x14f42e885d50b8e 0x1cec0a780350586 0x27c294404382b6) (w 0x5ac03340458002 0xd406484a1072e 0x56c39d830f0722 0x64c2a3404b829e)) (q (w 0x2c402580bb0a96 0x4378815f0466 0xac0168043008a 0x43788021002a) (w 0x54408140158026 0x64010c11f0192 0x37c19a814d021a 0x3c42dc85a70b76))))))) (q (q (q (q (q (q (w 0x14e42d985b7087a 0xb0c01d83f50026 0x4378815b0e76 0xdd434b402b802a) (w 0x174c21380fd017e 0x1982016c5d10baa 0xac016865d05be 0xb0c0af8233002a)) (q (w 0x1bc401d83f502b6 0x12ea021c0130002 0x11606f80bf033a 0xd640d3875f0e8d) (w 0x434060840d01ba 0x19540c58527026a 0x10c07b81af008a 0xac0a78035005a))) (q (q (w 0xfd40a2848f0026 0x1cec161803b085a 0x1bc40af823302b6 0x169a021c0150002) (w 0xec1fa8013005a 0x57c119815b0586 0xb600a80010de2 0xac33180450cb5)) (q (w 0x10b400a802d0086 0x4378803b07ea 0xa340bb4015804a 0xa43b6402b842a) (w 0x408980a1038e 0xb600980150b4e 0x1e4045813f0b8d 0x26427a80bd056a)))) (q (q (q (w 0x10b401684d1011a 0x41b480e70076 0x169c0a780150bb2 0x9400985cb0026) (w 0x4c039801304ea 0xfa4200807c805b 0xec216854d003a 0x4378814f024e)) (q (w 0x36c09881c6803b 0x10e000854d053a 0x19842b180d70cb1 0xb407383730086) (w 0x57c119803b085a 0x53c0ad873b006a 0x5400086f10e8a 0x18c0b94043804a))) (q (q (w 0xd405c80dd07d2 0x10540a786e90976 0x1cec01d842d04d2 0xb40b5804302b6) (w 0x143c031801c806b 0xad428b86e90a4a 0x5ac01a8523027a 0x4c400a803b085a)) (q (w 0x56012802d053a 0x5600a8001043d 0xb40e982690f5d 0x400a87730086) (w 0xf200ac0150a5e 0x87c0b58269013e 0xb40218001002a 0x740048014803b))))) (q (q (q (q (w 0x5623d833e8013 0xdb200ec009004d 0xac09040278012 0xfe41e781a90332) (w 0x19bc0b585310132 0x12a42b386390cb6 0x40048777028a 0x1ec000c027003a)) (q (w 0x133401482688013 0x4c2c6809b0132 0x2400085150002 0x15c03f400182fe) (w 0x75c0b780168013 0x5ec00040138a46 0x760c48000802f 0xba41b382f10781))) (q (q (w 0x9e000853b030e 0x2015c0f50039 0x3fc000402d82a6 0xf60c28000806b) (w 0x2021c1870001 0x1094000404588da 0x5e00b818e8097 0x2027c57d0001)) (q (w 0x1dbc00040558652 0x18e0b3800080b3 0x2006c00d0001 0x64c2c9400180e2) (w 0xb4a032c59b0b2a 0x174a033c2e303a2 0x55c0aa407183c2 0x196032859c80eb)))) (q (q (q (w 0x17642c681790ba5 0x2c08540778ba2 0x39c0a181550196 0x36203dc01d0086) (w 0x16a03ec1630dc2 0xa74010402b8056 0x56c39d80190232 0x59200cc0df0092)) (q (w 0x15340808151003e 0x4d4206801502d6 0x10b41fa80190166 0xb0c3b481db0076) (w 0x5606f818302b6 0x7200cc0270039 0x1b404b401f805e 0x1f2010c00d00ae))) (q (q (w 0xf6c2624027806e 0x3d401340498ae6 0x4d4013c01d0846 0x86010804280db) (w 0x740aa80d30215 0x114010407f8086 0x1a4062803c8103 0x21633a8026807b)) (q (w 0x128c083803500c5 0x172a031c007043e 0x4431986370026 0x58416c80830d9a) (w 0xbc10f82d3012e 0x13c00e80450066 0xc40074011801a 0x3e0068011000e)))))) (q (q (q (q (q (w 0x1cc01480490329 0x20416c80a1006e 0x3402a86e30846 0x2c05080088023) (w 0x1c01880728013 0x34007806f0022 0x140ac82ca801f 0x1ac025808e8023)) (q (w 0x10c01180b7039a 0x25c00c82e7038a 0x140448041016a 0x440068031043e) (w 0x1c0184013801e 0x3400780110026 0x46039800c801f 0x4d410381e500c1))) (q (q (w 0x13c03782850846 0xe2009c00d03d2 0x1e4041802903ae 0x1b40374019895a) (w 0x4c0038019007a 0x440078229001a 0x10a2007c00f02ba 0x740278033005e)) (q (w 0x187c09b85028023 0x13ea009c63b0aa6 0x1412011c4c5025e 0x40421581690326) (w 0x194011801301be 0x57c119803b085a 0x1140274013800e 0x58436681748047)))) (q (q (q (w 0x20c0094031800e 0xbc038809700f2 0x3400e804f01ea 0x1c0af82330046) (w 0x5431840138022 0x172c2cb862f065a 0x34009854f0c56 0x460118011000e)) (q (w 0xbdc0de82930221 0x1ccc01886e304fe 0x334085801c8027 0xc7c00980550062) (w 0x15c04d805f00ba 0x1862004c0090016 0x87c02a8631024a 0x165c31786390e66))) (q (q (w 0x17400486070b96 0x21c04b805700be 0x3c00680110016 0x14c067812c8013) (w 0x1742008c00d0196 0x454099858d00b6 0xec03e83f501d2 0x25c01b8011016a)) (q (w 0x3d400680890082 0x3c004801d006a 0x3a409981148023 0xdc009c07300fa) (w 0x3d40448041012e 0x1c01d83f5003a 0x34008807e802b 0x2600480050006))))) (q (q (q (q (w 0x25c023801b01dd 0x24011800d00b2 0x1d0c0134011801e 0x16404b80470bb6) (w 0x31c0038011001a 0x240ae80090046 0x11c228803e8023 0xbe01986ea8037)) (q (w 0x740858149095a 0x1442ed403181ce 0x6c04180358052 0x3c006821f0062) (w 0x201fc0090022 0x67426681150236 0x9c01d842d0266 0x25c01b807f0bb6))) (q (q (w 0xc400d803f095a 0x87c0078009001a 0x29c01040018022 0x252004c001008a) (w 0x7403a80f5014e 0x2410f800d0086 0x29c02b40098002 0x240058087012e)) (q (w 0x552004c001001a 0x10c02581a3028e 0x2400680050082 0xd34021400f8002) (w 0x15cc074401186c2 0x2d401d83f50256 0x3d401b800f0022 0x27400e807f012e)))) (q (q (q (w 0x3405180890082 0x2400280030002 0x73c01585148007 0xb4031807b00fa) (w 0x74021831f01ea 0x14c404b8037014e 0x34011809d010e 0x16001815d0002)) (q (w 0x1a4256804d005d 0x1452004c01d0452 0xdc03d80e9021e 0x242118027005a) (w 0x7402180f5014e 0xec1fa8003013a 0x14c4000821f001a 0xc0ae809d000a))) (q (q (w 0x7c03f40018002 0x1605480008007 0x11400280570845 0x4a004c00d0046) (w 0xec1fa801d01ea 0x1c00080a9001a 0x21c04b8037018e 0x402003c0090046)) (q (w 0x19403880d1022a 0x57c21d842d0466 0x1e435580290076 0x7404b80f50066) (w 0x87c02780a90006 0x4075800d000e 0xa402885188007 0x34003821f000a))))))))) (q (q (q (w 0xe000809f0006 0xc00580050041 0x70403080768007 0x7433a80f5034a) (w 0x56c16180a90062 0x1dc01c4005843e 0x1401481b30032 0xb0c256804d00f2)) (q (w 0x87c006815b007a 0x40018229000e 0x2a40188084800b 0x87c0068035043e) (w 0x400180a9000e 0x2d40284003800a 0x57400a807300ce 0x400e800d0082))) (q (w 0x2001c0030052 0x2001c003014a 0x601280030156 0x17a400040038a82) (w 0x400180168003 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h55 h59 h62 h79 h80 h95 h107 h123 h125 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1893,Z3422,(R Z4101 u62 62)⟩,⟨(R u107 Z542 107),(R u107 Z2091 107),Z3805,(R u107 Z542 107)⟩,⟨Z1063,Z2446,Z3933,Z1063⟩,⟨Z1465,(R (R Z2906 u119 119) u128 128),Z4029,Z1465⟩⟩,⟨⟨(R u1 Z104 1),(R u98 Z1937 98),Z3542,Z4128⟩,⟨(R u80 (R u79 Z808 79) 80),(R u123 (R u107 Z2210 107) 123),Z3847,(R u80 (R u79 Z808 79) 80)⟩,⟨(R Z1155 u55 55),(R u98 (R u82 Z2583 82) 98),(R Z3951 u14 14),(R Z1155 u55 55)⟩,⟨(R u80 Z1649 80),Z3087,(R (R Z4047 u91 91) u121 121),(R u80 Z1649 80)⟩⟩,⟨⟨(R u79 Z331 79),(R Z2006 u111 111),Z3633,Z4144⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z2258 107),Z3885,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1218,(R (R Z2695 u115 115) u124 124),Z3990,Z1218⟩,⟨(R u98 Z1739 98),(R (R Z3228 u94 94) u125 125),(R Z4064 u62 62),(R u98 Z1739 98)⟩⟩,⟨⟨Z406,Z2040,Z3735,(R Z4160 u124 124)⟩,⟨Z937,Z2357,Z3913,Z937⟩,⟨(R Z1364 u59 59),Z2781,(R Z4012 u121 121),(R Z1364 u59 59)⟩,⟨(R u34 Z1813 34),Z3319,Z4084,(R u34 Z1813 34)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1901,Z3491,Z4106⟩,⟨(R u107 (R u79 Z556 79) 107),(R u34 Z2125 34),Z3816,(R u107 (R u79 Z556 79) 107)⟩,⟨Z1070,(R Z2460 u16 16),(R Z3937 u121 121),Z1070⟩,⟨(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),Z2917,(R Z4033 u62 62),(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z128 65),Z1958,Z3574,(R Z4132 u62 62)⟩,⟨(R u80 (R u79 Z812 79) 80),Z2223,Z3858,(R u80 (R u79 Z812 79) 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2610,(R Z3956 u14 14),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z3094 u59 59),Z4051,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z336,Z2011,Z3641,(R Z4148 u121 121)⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R u13 Z2285 13),Z3899,(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26)⟩,⟨Z1231,(R Z2722 u55 55),Z3994,Z1231⟩,⟨Z1746,(R u63 Z3239 63),Z4069,Z1746⟩⟩,⟨⟨(R u1 Z426 1),Z2046,Z3761,(R Z4164 u62 62)⟩,⟨(R u82 Z998 82),Z2365,(R Z3917 u62 62),(R u82 Z998 82)⟩,⟨Z1400,Z2793,(R Z4016 u62 62),Z1400⟩,⟨(R u98 Z1836 98),Z3327,Z4089,(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 Z1911 34),Z3500,Z4110⟩,⟨(R u13 Z637 13),(R u98 Z2151 98),Z3828,(R u13 Z637 13)⟩,⟨(R u82 Z1103 82),Z2513,(R Z3942 u14 14),(R u82 Z1103 82)⟩,⟨(R u63 Z1557 63),(R Z2938 u59 59),(R Z4037 u91 91),(R u63 Z1557 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1979 u55 55),Z3613,Z4136⟩,⟨(R u80 Z819 80),Z2240,Z3866,(R u80 Z819 80)⟩,⟨Z1182,(R (R Z2620 u55 55) u59 59),(R (R Z3960 u14 14) u62 62),Z1182⟩,⟨(R u98 (R u65 Z1692 65) 98),(R u63 Z3137 63),Z4056,(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u79 Z343 79),Z2020,Z3680,(R Z4152 u62 62)⟩,⟨(R u82 Z909 82),(R (R (R Z2325 u77 77) u111 111) u125 125),Z3903,(R u82 Z909 82)⟩,⟨Z1251,(R (R Z2747 u119 119) u125 125),Z4000,Z1251⟩,⟨(R Z1770 u43 43),(R u63 Z3269 63),(R Z4073 u115 115),(R Z1770 u43 43)⟩⟩,⟨⟨(R u65 Z452 65),Z2059,Z3784,(R u65 Z452 65)⟩,⟨(R u82 Z1011 82),Z2375,(R Z3923 u91 91),(R u82 Z1011 82)⟩,⟨Z1432,Z2805,Z4020,Z1432⟩,⟨Z1852,Z3335,Z4093,Z1852⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u34 Z1922 34),Z3536,Z4124⟩,⟨(R u80 (R u79 Z804 79) 80),Z2166,Z3832,(R u80 (R u79 Z804 79) 80)⟩,⟨Z1132,(R u34 (R u18 Z2557 18) 34),(R Z3946 u14 14),Z1132⟩,⟨(R u63 Z1571 63),(R (R Z3013 u121 121) u124 124),(R Z4043 u91 91),(R u63 Z1571 63)⟩⟩,⟨⟨Z310,Z1985,Z3618,(R Z4140 u62 62)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u107 Z2250 107),Z3881,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1202,Z2655,Z3985,Z1202⟩,⟨(R u98 Z1731 98),(R (R Z3224 u125 125) u128 128),Z4060,(R u98 Z1731 98)⟩⟩,⟨⟨Z363,Z2027,Z3686,(R (R Z4156 u115 115) u124 124)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2329,Z3908,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1322 82),Z2753,Z4008,(R u82 Z1322 82)⟩,⟨Z1799,(R u63 Z3273 63),(R Z4077 u124 124),Z1799⟩⟩,⟨⟨Z512,Z2064,Z3794,Z512⟩,⟨(R (R Z1044 u5 5) u22 22),(R u63 Z2385 63),Z3927,(R (R Z1044 u5 5) u22 22)⟩,⟨(R (R Z1445 u91 91) u124 124),(R Z2881 u55 55),Z4025,(R (R Z1445 u91 91) u124 124)⟩,⟨Z1880,Z3378,(R Z4097 u121 121),Z1880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1894,Z3428,(R Z4102 u62 62)⟩,⟨(R u107 (R u79 Z545 79) 107),(R u107 Z2094 107),Z3806,(R u107 (R u79 Z545 79) 107)⟩,⟨Z1064,Z2456,(R Z3934 u115 115),Z1064⟩,⟨(R (R (R Z1494 u77 77) u94 94) u95 95),(R (R Z2907 u119 119) u128 128),Z4030,(R (R (R Z1494 u77 77) u94 94) u95 95)⟩⟩,⟨⟨(R u65 Z115 65),(R u98 Z1942 98),Z3543,Z4129⟩,⟨(R u80 (R u79 Z809 79) 80),(R u123 (R u107 Z2212 107) 123),Z3848,(R u80 (R u79 Z809 79) 80)⟩,⟨Z1158,(R u98 (R u82 Z2586 82) 98),(R Z3952 u14 14),Z1158⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z3091,(R (R Z4048 u91 91) u124 124),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩⟩,⟨⟨Z333,(R (R Z2008 u111 111) u119 119),Z3635,Z4145⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2275 u124 124),Z3886,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1223,(R (R Z2697 u115 115) u124 124),Z3991,Z1223⟩,⟨(R u98 Z1740 98),(R u63 Z3232 63),Z4065,(R u98 Z1740 98)⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z2042,Z3756,(R Z4161 u62 62)⟩,⟨(R Z940 u20 20),Z2358,Z3914,(R Z940 u20 20)⟩,⟨(R Z1366 u59 59),Z2782,(R Z4013 u124 124),(R Z1366 u59 59)⟩,⟨(R u98 Z1826 98),Z3320,Z4085,(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1903,Z3493,Z4107⟩,⟨Z565,(R u34 Z2128 34),Z3817,Z565⟩,⟨Z1072,(R Z2461 u16 16),(R Z3938 u124 124),Z1072⟩,⟨(R (R (R Z1498 u77 77) u94 94) u125 125),Z2920,(R Z4034 u91 91),(R (R (R Z1498 u77 77) u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z129 65),Z1959,Z3575,Z4133⟩,⟨(R u80 (R u79 Z813 79) 80),Z2235,Z3860,(R u80 (R u79 Z813 79) 80)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2615 u55 55) u59 59),(R Z3957 u14 14),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R Z3096 u59 59),Z4052,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u79 Z340 79),Z2013,Z3644,(R Z4149 u124 124)⟩,⟨(R u82 Z903 82),Z2297,Z3900,(R u82 Z903 82)⟩,⟨Z1234,(R Z2724 u55 55),Z3997,Z1234⟩,⟨Z1752,(R u63 Z3240 63),Z4070,Z1752⟩⟩,⟨⟨(R u65 Z440 65),Z2047,Z3762,(R (R Z4165 u121 121) u124 124)⟩,⟨(R u82 Z1000 82),Z2367,(R Z3918 u14 14),(R u82 Z1000 82)⟩,⟨Z1401,Z2794,(R Z4017 u91 91),Z1401⟩,⟨(R u98 Z1837 98),Z3328,Z4090,(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u34 (R u6 Z1912 6) 34),Z3517,(R Z4111 u121 121)⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R u98 Z2154 98),Z3829,(R (R (R Z722 u70 70) u77 77) u94 94)⟩,⟨(R u82 Z1109 82),(R (R Z2538 u115 115) u121 121),(R Z3943 u14 14),(R u82 Z1109 82)⟩,⟨(R u63 Z1560 63),Z2965,(R Z4038 u91 91),(R u63 Z1560 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1981 u55 55),Z3614,Z4137⟩,⟨(R u80 Z821 80),Z2241,Z3868,(R u80 Z821 80)⟩,⟨Z1190,Z2647,Z3981,Z1190⟩,⟨(R u98 (R u65 Z1694 65) 98),(R u63 Z3138 63),Z4057,(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u79 Z344 79),Z2021,Z3682,(R Z4153 u115 115)⟩,⟨(R u82 Z910 82),(R (R (R Z2326 u77 77) u111 111) u125 125),Z3904,(R u82 Z910 82)⟩,⟨Z1267,(R (R Z2748 u119 119) u125 125),(R Z4005 u115 115),Z1267⟩,⟨(R u107 Z1777 107),(R u63 Z3270 63),Z4074,(R u107 Z1777 107)⟩⟩,⟨⟨Z492,Z2060,Z3787,Z492⟩,⟨Z1021,Z2377,Z3924,Z1021⟩,⟨(R Z1441 u91 91),Z2859,Z4021,(R Z1441 u91 91)⟩,⟨Z1855,Z3337,Z4094,Z1855⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u34 (R u6 Z1924 6) 34),Z3538,Z4125⟩,⟨(R u80 (R u79 Z805 79) 80),(R u123 (R u107 Z2199 107) 123),Z3833,(R u80 (R u79 Z805 79) 80)⟩,⟨(R Z1151 u55 55),(R u34 (R u18 Z2560 18) 34),(R Z3947 u14 14),(R Z1151 u55 55)⟩,⟨Z1606,(R (R Z3015 u121 121) u124 124),(R (R Z4044 u91 91) u115 115),Z1606⟩⟩,⟨⟨Z319,Z1988,Z3619,(R Z4141 u115 115)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z2253 107),Z3882,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z2670 u20 20),Z3986,(R (R Z1205 u20 20) u22 22)⟩,⟨(R u98 Z1735 98),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4061,(R u98 Z1735 98)⟩⟩,⟨⟨(R Z378 u16 16),Z2028,Z3697,(R (R Z4157 u62 62) u115 115)⟩,⟨Z917,Z2330,Z3909,Z917⟩,⟨(R u82 Z1323 82),Z2756,Z4009,(R u82 Z1323 82)⟩,⟨(R u34 Z1802 34),(R u63 Z3274 63),(R Z4078 u62 62),(R u34 Z1802 34)⟩⟩,⟨⟨Z520,Z2070,Z3800,Z520⟩,⟨(R (R Z1048 u5 5) u22 22),(R u63 Z2390 63),Z3928,(R (R Z1048 u5 5) u22 22)⟩,⟨Z1447,(R Z2883 u55 55),Z4026,Z1447⟩,⟨Z1881,Z3382,(R Z4098 u121 121),Z1881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1898,Z3488,Z4104⟩,⟨(R u107 Z547 107),(R u107 Z2103 107),Z3808,(R u107 Z547 107)⟩,⟨Z1065,(R Z2458 u16 16),Z3935,Z1065⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2909 u119 119) u128 128),(R Z4031 u121 121),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z126 65),(R u98 Z1943 98),Z3546,(R Z4130 u121 121)⟩,⟨(R u80 (R u79 Z810 79) 80),(R u123 (R u107 Z2216 107) 123),Z3849,(R u80 (R u79 Z810 79) 80)⟩,⟨Z1167,(R u98 (R u82 Z2587 82) 98),(R Z3953 u14 14),Z1167⟩,⟨Z1659,(R Z3092 u59 59),(R (R Z4049 u62 62) u91 91),Z1659⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z2009 u111 111) u119 119),Z3637,Z4146⟩,⟨(R u82 (R u65 Z864 65) 82),Z2276,Z3895,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1226,Z2700,Z3992,Z1226⟩,⟨(R u98 Z1742 98),(R u63 Z3235 63),Z4066,(R u98 Z1742 98)⟩⟩,⟨⟨(R u1 Z420 1),Z2043,Z3758,(R Z4162 u121 121)⟩,⟨(R (R Z967 u91 91) u115 115),Z2361,(R Z3915 u121 121),(R (R Z967 u91 91) u115 115)⟩,⟨(R Z1367 u59 59),Z2787,(R Z4014 u124 124),(R Z1367 u59 59)⟩,⟨(R u98 Z1828 98),Z3322,Z4086,(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 Z1906 34),Z3495,(R Z4108 u115 115)⟩,⟨Z574,(R u34 Z2134 34),Z3823,Z574⟩,⟨Z1074,(R (R Z2482 u111 111) u128 128),(R Z3939 u62 62),Z1074⟩,⟨(R (R (R Z1499 u77 77) u95 95) u125 125),(R Z2933 u59 59),(R Z4035 u91 91),(R (R (R Z1499 u77 77) u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z130 65),Z1965,Z3579,Z4134⟩,⟨(R u80 Z814 80),Z2236,Z3861,(R u80 Z814 80)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2616 u55 55) u59 59),(R (R Z3958 u14 14) u121 121),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R u63 Z3135 63),Z4053,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u79 Z341 79),Z2016,Z3649,(R Z4150 u124 124)⟩,⟨(R u82 Z906 82),Z2307,(R Z3901 u91 91),(R u82 Z906 82)⟩,⟨Z1235,(R Z2726 u55 55),Z3998,Z1235⟩,⟨Z1765,(R u63 Z3246 63),Z4071,Z1765⟩⟩,⟨⟨(R u65 Z446 65),Z2051,Z3763,(R (R Z4166 u62 62) u121 121)⟩,⟨(R u82 Z1007 82),Z2369,Z3921,(R u82 Z1007 82)⟩,⟨Z1404,Z2802,Z4018,Z1404⟩,⟨(R u98 Z1839 98),Z3331,(R Z4091 u115 115),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u34 Z1916 34),Z3522,(R Z4112 u124 124)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z2157 98),Z3830,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u82 Z1115 82),Z2541,(R (R Z3944 u14 14) u91 91),(R u82 Z1115 82)⟩,⟨(R u63 Z1562 63),Z2968,(R Z4040 u91 91),(R u63 Z1562 63)⟩⟩,⟨⟨(R (R (R u6 (R (R Z272 u2 2) u5 5) 6) u14 14) u22 22),(R Z1982 u55 55),Z3616,(R Z4138 u121 121)⟩,⟨(R u80 Z823 80),Z2242,Z3875,(R u80 Z823 80)⟩,⟨Z1191,Z2652,Z3982,Z1191⟩,⟨(R u98 (R u65 Z1695 65) 98),(R u63 Z3139 63),Z4058,(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u79 Z346 79),Z2025,Z3683,(R Z4154 u115 115)⟩,⟨(R u82 Z912 82),(R (R Z2327 u77 77) u125 125),Z3905,(R u82 Z912 82)⟩,⟨(R (R Z1285 u91 91) u121 121),(R (R Z2750 u119 119) u125 125),(R Z4006 u115 115),(R (R Z1285 u91 91) u121 121)⟩,⟨(R u107 Z1790 107),(R u63 Z3271 63),Z4075,(R u107 Z1790 107)⟩⟩,⟨⟨(R Z509 u66 66),Z2061,Z3789,(R Z509 u66 66)⟩,⟨Z1023,Z2380,Z3925,Z1023⟩,⟨(R (R Z1443 u91 91) u124 124),Z2872,Z4022,(R (R Z1443 u91 91) u124 124)⟩,⟨Z1866,Z3339,Z4095,Z1866⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u98 Z1932 98),Z3539,Z4126⟩,⟨(R u80 (R u79 Z806 79) 80),(R u123 (R u107 Z2204 107) 123),Z3835,(R u80 (R u79 Z806 79) 80)⟩,⟨(R Z1153 u55 55),(R u34 (R u18 Z2561 18) 34),(R Z3948 u14 14),(R Z1153 u55 55)⟩,⟨(R u30 Z1617 30),Z3085,(R Z4045 u91 91),(R u30 Z1617 30)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z1997,Z3620,(R Z4142 u115 115)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z2254 107),Z3883,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1216,(R Z2671 u20 20),Z3987,Z1216⟩,⟨(R u98 Z1736 98),(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z4062 u121 121),(R u98 Z1736 98)⟩⟩,⟨⟨(R u80 Z387 80),Z2030,Z3703,Z4158⟩,⟨Z934,Z2331,Z3911,Z934⟩,⟨Z1343,(R (R Z2778 u22 22) u62 62),Z4010,Z1343⟩,⟨(R u34 Z1810 34),Z3317,Z4079,(R u34 Z1810 34)⟩⟩,⟨⟨(R (R Z534 u15 15) u43 43),Z2083,Z3801,(R (R Z534 u15 15) u43 43)⟩,⟨Z1051,(R u63 Z2396 63),Z3930,Z1051⟩,⟨(R u30 Z1452 30),(R Z2884 u55 55),Z4027,(R u30 Z1452 30)⟩,⟨Z1886,Z3384,(R Z4099 u124 124),Z1886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1900,Z3489,Z4105⟩,⟨(R u107 (R u79 Z551 79) 107),(R Z2115 u121 121),Z3813,(R u107 (R u79 Z551 79) 107)⟩,⟨Z1069,(R Z2459 u16 16),Z3936,Z1069⟩,⟨(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),(R (R Z2910 u119 119) u128 128),(R Z4032 u124 124),(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z127 65),(R u98 Z1948 98),Z3572,(R Z4131 u124 124)⟩,⟨(R u80 (R u79 Z811 79) 80),(R (R u107 Z2218 107) u111 111),Z3854,(R u80 (R u79 Z811 79) 80)⟩,⟨(R Z1176 u95 95),Z2597,(R (R Z3955 u14 14) u115 115),(R Z1176 u95 95)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z3093 u59 59),Z4050,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z2010 u111 111) u119 119),Z3639,(R Z4147 u121 121)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2281,(R Z3896 u14 14),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1229,(R Z2721 u55 55),Z3993,Z1229⟩,⟨(R u98 (R Z1745 u66 66) 98),(R u63 Z3236 63),Z4067,(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨(R u1 Z421 1),Z2045,Z3760,(R Z4163 u124 124)⟩,⟨(R u82 Z997 82),Z2363,(R Z3916 u124 124),(R u82 Z997 82)⟩,⟨Z1394,Z2788,(R Z4015 u62 62),Z1394⟩,⟨(R u98 Z1829 98),Z3325,Z4087,(R u98 Z1829 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u34 Z1910 34),Z3496,Z4109⟩,⟨Z615,(R u98 Z2148 98),Z3826,Z615⟩,⟨Z1075,Z2499,(R Z3941 u14 14),Z1075⟩,⟨(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R Z2934 u59 59),(R Z4036 u91 91),(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62)⟩⟩,⟨⟨(R u65 Z232 65),Z1971,Z3601,(R Z4135 u115 115)⟩,⟨(R u80 Z815 80),Z2239,Z3864,(R u80 Z815 80)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2619 u55 55) u59 59),(R (R Z3959 u14 14) u124 124),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R u63 Z3136 63),Z4055,(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z342,Z2019,Z3670,(R Z4151 u62 62)⟩,⟨(R u82 Z907 82),(R (R Z2323 u111 111) u125 125),Z3902,(R u82 Z907 82)⟩,⟨Z1248,Z2736,Z3999,Z1248⟩,⟨(R Z1768 u43 43),(R u63 (R (R Z3247 u55 55) u59 59) 63),Z4072,(R Z1768 u43 43)⟩⟩,⟨⟨(R u65 Z447 65),Z2054,Z3774,(R (R Z4167 u62 62) u124 124)⟩,⟨(R u82 Z1009 82),Z2374,Z3922,(R u82 Z1009 82)⟩,⟨Z1413,Z2804,Z4019,Z1413⟩,⟨Z1850,Z3333,(R Z4092 u115 115),Z1850⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u34 Z1917 34),Z3525,(R Z4113 u62 62)⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R u98 Z2160 98),Z3831,(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨Z1129,(R u34 (R u18 Z2551 18) 34),(R Z3945 u14 14),Z1129⟩,⟨(R u63 Z1566 63),(R (R Z2991 u26 26) u62 62),(R Z4041 u91 91),(R u63 Z1566 63)⟩⟩,⟨⟨Z300,(R Z1984 u55 55),Z3617,(R Z4139 u124 124)⟩,⟨(R u80 Z829 80),(R Z2247 u43 43),Z3880,(R u80 Z829 80)⟩,⟨Z1192,Z2653,(R Z3984 u91 91),Z1192⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u63 Z3140 63),(R Z4059 u115 115),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z349,Z2026,Z3684,(R (R Z4155 u115 115) u121 121)⟩,⟨(R u82 Z914 82),(R (R (R Z2328 u77 77) u111 111) u125 125),Z3906,(R u82 Z914 82)⟩,⟨(R u82 Z1316 82),(R (R Z2752 u119 119) u125 125),Z4007,(R u82 Z1316 82)⟩,⟨(R Z1795 u115 115),(R u63 Z3272 63),(R Z4076 u121 121),(R Z1795 u115 115)⟩⟩,⟨⟨(R Z510 u66 66),Z2063,Z3792,(R Z510 u66 66)⟩,⟨Z1038,Z2381,Z3926,Z1038⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z2880 u55 55),Z4024,(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z1877 u5 5),Z3341,Z4096,(R Z1877 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u98 Z1936 98),Z3540,(R Z4127 u115 115)⟩,⟨(R u80 (R u79 Z807 79) 80),(R u107 Z2205 107),Z3837,(R u80 (R u79 Z807 79) 80)⟩,⟨(R Z1154 u55 55),(R u98 (R u82 Z2577 82) 98),(R Z3949 u14 14),(R Z1154 u55 55)⟩,⟨(R Z1631 u16 16),Z3086,(R Z4046 u91 91),(R Z1631 u16 16)⟩⟩,⟨⟨Z330,(R (R Z2005 u111 111) u119 119),Z3632,Z4143⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z2256 107),Z3884,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1217,(R Z2673 u20 20),Z3988,Z1217⟩,⟨(R u98 Z1737 98),(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z4063 u124 124),(R u98 Z1737 98)⟩⟩,⟨⟨(R u80 Z388 80),Z2031,Z3726,(R Z4159 u121 121)⟩,⟨Z935,Z2356,(R Z3912 u115 115),Z935⟩,⟨(R Z1363 u59 59),(R (R Z2779 u22 22) u62 62),(R Z4011 u121 121),(R Z1363 u59 59)⟩,⟨(R u34 Z1811 34),Z3318,Z4080,(R u34 Z1811 34)⟩⟩,⟨⟨(R u79 Z539 79),(R Z2086 u43 43),Z3803,(R u79 Z539 79)⟩,⟨Z1058,Z2435,Z3931,Z1058⟩,⟨(R u30 (R u13 Z1457 13) 30),Z2885,(R Z4028 u115 115),(R u30 (R u13 Z1457 13) 30)⟩,⟨Z1892,Z3397,(R Z4100 u124 124),Z1892⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
