import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2456241 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 2040001) (lf 141838208024582) (lf 141838208024582)) (node (lf 1974417) (lf 86871082516496) (lf 1974417) (lf 1974417)) (node (lf 53331750412361) (lf 123158187999296) (lf 53331750412361) (lf 53331750412361)) (lf 1585320401323098144)) (node (node (lf 30238650343447) (lf 3227941) (lf 30238650343447) (lf 30238650343447)) (node (lf 1414163272302936090) (lf 86871887822876) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 133055538446547) (lf 128657491050586) (lf 133055538446547) (lf 133055538446547)) (lf 15839617226)) (node (node (lf 50031738740763) (lf 3162439) (lf 50031738740763) (lf 50031738740763)) (node (lf 178126521466952) (lf 1490998) (lf 178126521466952) (lf 178126521466952)) (node (lf 118211594469526) (lf 138554169589866) (lf 118211594469526) (lf 118211594469526)) (lf 1974509)) (node (node (lf 53328528793625) (lf 3342701) (lf 53328528793625) (lf 53328528793625)) (node (lf 12175328513094859710474) (lf 123157516910646) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 120960977551514) (lf 1693419988130267192))) (node (node (node (lf 2885902347) (lf 1135043461647171776) (lf 2885902347) (lf 2885902347)) (node (lf 1396146674501828630) (lf 123154966773776) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 123709085573265) (lf 136352327729216) (lf 123709085573265) (lf 123709085573265)) (lf 194620672491619)) (node (node (lf 118208171548823) (lf 3359031) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548349) (lf 1294366) (lf 1548349) (lf 1548349)) (node (lf 14832804051) (lf 126458870415456) (lf 14832804051) (lf 14832804051)) (lf 13429734148749316948012)) (node (node (lf 8117414157133615939732) (lf 3424599) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 43435608825863) (lf 1753174) (lf 43435608825863) (lf 43435608825863)) (lf 66526963769417) (lf 1666395641519816754)) (node (node (lf 18143888220177) (lf 3375481) (lf 18143888220177) (lf 18143888220177)) (node (lf 128656686547147) (lf 138550679928886) (lf 128656686547147) (lf 128656686547147)) (lf 68725718605909) (lf 68727329235005))) (node (node (node (lf 13892837521) (lf 3514795) (lf 13892837521) (lf 13892837521)) (node (lf 1515577) (lf 86871619387416) (lf 1515577) (lf 1515577)) (node (lf 132506252353681) (lf 126457662455886) (lf 132506252353681) (lf 132506252353681)) (lf 1900775)) (node (node (lf 117659959279767) (lf 3375425) (lf 117659959279767) (lf 117659959279767)) (node (lf 68723839311925) (lf 113260301500446) (lf 68723839311925) (lf 68723839311925)) (node (lf 1540279456911474758) (lf 138553498501216) (lf 1540279456911474758) (lf 1540279456911474758)) (lf 925803)) (node (node (lf 157232310509590) (lf 3318163) (lf 157232310509590) (lf 157232310509590)) (node (lf 127008023109831) (lf 1917034) (lf 127008023109831) (lf 127008023109831)) (lf 123709622509769) (lf 1999091)) (node (node (lf 35736342700049) (lf 3187075) (lf 35736342700049) (lf 35736342700049)) (node (lf 15906480331) (lf 126456320278586) (lf 15906480331) (lf 15906480331)) (lf 123709890977949) (lf 1711436585126035516))) (node (node (node (lf 14026940553) (lf 3408159) (lf 14026940553) (lf 14026940553)) (node (lf 136352328261814) (lf 123155503644696) (lf 136352328261814) (lf 136352328261814)) (node (lf 133605092925651) (lf 136353267253326) (lf 133605092925651) (lf 133605092925651)) (lf 66527500754985)) (node (node (lf 1269787) (lf 3522881) (lf 1269787) (lf 1269787)) (node (lf 1441187618913452064) (lf 128653464518686) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 118761685926086) (lf 136354877866086) (lf 118761685926086) (lf 118761685926086)) (lf 876623)) (node (node (lf 35736342749213) (lf 3514795) (lf 35736342749213) (lf 35736342749213)) (node (lf 14564270279) (lf 2064508) (lf 14564270279) (lf 14564270279)) (lf 1558296054712647706) (lf 68727597867123)) (node (node (lf 160532187676712) (lf 3539325) (lf 160532187676712) (lf 160532187676712)) (node (lf 1504246261309063238) (lf 136351925076026) (lf 1504246261309063238) (lf 1504246261309063238)) (lf 123709890863261) (lf 2072801)))) (node (node (node (node (lf 2617434119) (lf 1974497) (lf 2617434119) (lf 2617434119)) (node (lf 63225878470707) (lf 1179664) (lf 63225878470707) (lf 63225878470707)) (node (lf 123709085573325) (lf 126456722931776) (lf 123709085573325) (lf 123709085573325)) (lf 1585320401323032608)) (node (node (lf 30238650327047) (lf 3309861) (lf 30238650327047) (lf 30238650327047)) (node (lf 1414162721943142426) (lf 1277980) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6241820755) (lf 131956025983066) (lf 6241820755) (lf 6241820755)) (lf 1933547)) (node (node (lf 120407194837147) (lf 3162443) (lf 120407194837147) (lf 120407194837147)) (node (lf 1745097) (lf 1523770) (lf 1745097) (lf 1745097)) (node (lf 1777753) (lf 136355548954736) (lf 1777753) (lf 1777753)) (lf 1974505)) (node (node (lf 35736342749201) (lf 3359091) (lf 35736342749201) (lf 35736342749201)) (node (lf 129206509478091) (lf 126456051843126) (lf 129206509478091) (lf 129206509478091)) (lf 120410617757850) (lf 1693419988130136120))) (node (node (node (lf 5033385995) (lf 3162371) (lf 5033385995) (lf 5033385995)) (node (lf 1507511) (lf 126453501706256) (lf 1507511) (lf 1507511)) (node (lf 132505178595473) (lf 138551351017536) (lf 132505178595473) (lf 132505178595473)) (lf 1892455)) (node (node (lf 118209782161559) (lf 3359035) (lf 118209782161559) (lf 118209782161559)) (node (lf 68723839311931) (lf 100066161770526) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443416787) (lf 128657893703776) (lf 16443416787) (lf 16443416787)) (lf 139104396091627)) (node (node (lf 1302559) (lf 3539287) (lf 1302559) (lf 1302559)) (node (lf 12027736546106405347334) (lf 1785946) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 66526963769369) (lf 1666395641519685682)) (node (node (lf 35736342732825) (lf 3424633) (lf 35736342732825) (lf 35736342732825)) (node (lf 7315497035) (lf 105565599039546) (lf 7315497035) (lf 7315497035)) (lf 68725718605901) (lf 1711436585663037532))) (node (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 66524816023607) (lf 1245208) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728595) (lf 128656685744206) (lf 1728595) (lf 1728595)) (lf 1892550)) (node (node (lf 1253401) (lf 3408193) (lf 1253401) (lf 1253401)) (node (lf 68723839311917) (lf 119857371365406) (lf 68723839311917) (lf 68723839311917)) (node (lf 1540279456911474710) (lf 128658296356966) (lf 1540279456911474710) (lf 1540279456911474710)) (lf 925799)) (node (node (lf 87971601793174) (lf 3375457) (lf 87971601793174) (lf 87971601793174)) (node (lf 117661570236615) (lf 1966192) (lf 117661570236615) (lf 117661570236615)) (lf 123709622509721) (lf 16376553682)) (node (node (lf 53330676293657) (lf 3375485) (lf 53330676293657) (lf 53330676293657)) (node (lf 15906611405) (lf 128655343566906) (lf 15906611405) (lf 15906611405)) (lf 121510733455517) (lf 16980484317))) (node (node (node (lf 5570256915) (lf 3440927) (lf 5570256915) (lf 5570256915)) (node (lf 136352328261784) (lf 126454038577176) (lf 136352328261784) (lf 136352328261784)) (node (lf 133605361377491) (lf 138552290541646) (lf 133605361377491) (lf 133605361377491)) (lf 136355549880520)) (node (node (lf 32437673631771) (lf 3178821) (lf 32437673631771) (lf 32437673631771)) (node (lf 175926223011872) (lf 131951999451166) (lf 175926223011872) (lf 175926223011872)) (node (lf 118761685926038) (lf 138553901154406) (lf 118761685926038) (lf 118761685926038)) (lf 843855)) (node (node (lf 53328528793629) (lf 3539297) (lf 53328528793629) (lf 53328528793629)) (node (lf 15638012103) (lf 105565330604086) (lf 15638012103) (lf 15638012103)) (lf 1558296054712582170) (lf 139104664576213)) (node (node (lf 1342130966025822218) (lf 3383707) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 13893198023) (lf 138550948364346) (lf 13893198023) (lf 13893198023)) (lf 9298167940976811344076) (lf 2072769)))) (node (node (node (node (lf 4764917767) (lf 1974465) (lf 4764917767) (lf 4764917767)) (node (lf 1499191) (lf 105562780467216) (lf 1499191) (lf 1499191)) (node (lf 123709085573321) (lf 128655746220096) (lf 123709085573321) (lf 123709085573321)) (lf 1585320401054597152)) (node (node (lf 47832447049751) (lf 3244331) (lf 47832447049751) (lf 47832447049751)) (node (lf 1540283) (lf 105563585773596) (lf 1540283) (lf 1540283)) (node (lf 7852466261) (lf 136354072559706) (lf 7852466261) (lf 7852466261)) (lf 1925322)) (node (node (lf 120409073901723) (lf 3359055) (lf 120409073901723) (lf 120409073901723)) (node (lf 14228750536) (lf 1572928) (lf 14228750536) (lf 14228750536)) (node (lf 66526963769431) (lf 138554572243056) (lf 66526963769431) (lf 66526963769431)) (lf 1990771)) (node (node (lf 53328528793617) (lf 3539315) (lf 53328528793617) (lf 53328528793617)) (node (lf 129207314800843) (lf 128655075131446) (lf 129207314800843) (lf 129207314800843)) (lf 1810525) (lf 1693419987324829752))) (node (node (node (lf 5033517067) (lf 3293443) (lf 5033517067) (lf 5033517067)) (node (lf 12349530262) (lf 131951059927056) (lf 12349530262) (lf 12349530262)) (node (lf 123709085556881) (lf 119860592590926) (lf 123709085556881) (lf 123709085556881)) (lf 7047274595)) (node (node (lf 118209782210711) (lf 3391803) (lf 118209782210711) (lf 118209782210711)) (node (lf 68723570860085) (lf 102265185058846) (lf 68723570860085) (lf 68723570860085)) (node (lf 14295916693) (lf 131956428636256) (lf 14295916693) (lf 14295916693)) (lf 132507057873101)) (node (node (lf 1288047087694594070) (lf 3359067) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 118211393167559) (lf 1835104) (lf 118211393167559) (lf 118211393167559)) (lf 123709622509781) (lf 1666395090623021106)) (node (node (lf 35736342732817) (lf 3449251) (lf 35736342732817) (lf 35736342732817)) (node (lf 7315529805) (lf 113262180548666) (lf 7315529805) (lf 7315529805)) (lf 68725987057749) (lf 1711436585663037500))) (node (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (node (lf 66524279136297) (lf 105563317338136) (lf 66524279136297) (lf 66524279136297)) (node (lf 63228026216531) (lf 131955220676686) (lf 63228026216531) (lf 63228026216531)) (lf 1908841)) (node (node (lf 7969714099905612644488) (lf 3440961) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 139100906021021) (lf 123155906297886) (lf 139100906021021) (lf 139100906021021)) (node (lf 1540278906820018198) (lf 131956831289446) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 925775)) (node (node (lf 1318945) (lf 3408225) (lf 1318945) (lf 1318945)) (node (lf 126457663258823) (lf 1982578) (lf 126457663258823) (lf 126457663258823)) (lf 119311441666201) (lf 1990866)) (node (node (lf 53330676293649) (lf 3391869) (lf 53330676293649) (lf 53330676293649)) (node (lf 5436465227) (lf 131953878499386) (lf 5436465227) (lf 5436465227)) (lf 121510733389981) (lf 2072825))) (node (node (node (lf 14228324501) (lf 3490079) (lf 14228324501) (lf 14228324501)) (node (lf 1414163272303001642) (lf 128653061865496) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 119861130461395) (lf 123159932829786) (lf 119861130461395) (lf 119861130461395)) (lf 1925227)) (node (node (lf 32437673615379) (lf 3293509) (lf 32437673615379) (lf 32437673615379)) (node (lf 175926222979104) (lf 136350046027806) (lf 175926222979104) (lf 175926222979104)) (node (lf 972895731106496662) (lf 131957099724906) (lf 972895731106496662) (lf 972895731106496662)) (lf 1974385)) (node (node (lf 18144022437905) (lf 3309923) (lf 18144022437905) (lf 18144022437905)) (node (lf 14027399305) (lf 113261912113206) (lf 14027399305) (lf 14027399305)) (lf 120960977617098) (lf 138555110105300)) (node (node (lf 7315234859) (lf 83572547584016) (lf 7315234859) (lf 7315234859)) (node (lf 114363102478534) (lf 113262583201856) (lf 114363102478534) (lf 114363102478534)) (lf 8265136760400524181660) (lf 2040049)))) (node (node (node (node (lf 13422952585) (lf 1843393) (lf 13422952585) (lf 13422952585)) (node (lf 1396146674501828646) (lf 113259361976336) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 132505178595529) (lf 131954281152576) (lf 132505178595529) (lf 132505178595529)) (lf 1013430876934635680)) (node (node (lf 100615985504407) (lf 3326251) (lf 100615985504407) (lf 100615985504407)) (node (lf 1532058) (lf 123155772080156) (lf 1532058) (lf 1532058)) (node (lf 14564368595) (lf 138553095848026) (lf 14564368595) (lf 14564368595)) (lf 1941613)) (node (node (lf 119859250954395) (lf 3359063) (lf 119859250954395) (lf 119859250954395)) (node (lf 1630279) (lf 1687630) (lf 1630279) (lf 1630279)) (node (lf 66526963769429) (lf 138555109113976) (lf 66526963769429) (lf 66526963769429)) (lf 64329148424243)) (node (node (lf 53330676293663) (lf 3252619) (lf 53330676293663) (lf 53330676293663)) (node (lf 119860593524939) (lf 131953610063926) (lf 119860593524939) (lf 119860593524939)) (lf 68725987057755) (lf 2072701))) (node (node (node (lf 1302673) (lf 3326211) (lf 1302673) (lf 1302673)) (node (lf 1499286) (lf 85772107743256) (lf 1499286) (lf 1499286)) (node (lf 123709085524113) (lf 123159127523406) (lf 123709085524113) (lf 123709085524113)) (lf 7047274535)) (node (node (lf 117658348617879) (lf 3350935) (lf 117658348617879) (lf 117658348617879)) (node (lf 68723570860077) (lf 105563719991326) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443482325) (lf 136354475212896) (lf 16443482325) (lf 16443482325)) (lf 138554573168844)) (node (node (lf 157232310509594) (lf 3391835) (lf 157232310509594) (lf 157232310509594)) (node (lf 127008023060679) (lf 1884262) (lf 127008023060679) (lf 127008023060679)) (lf 119311441764505) (lf 16376553682)) (node (node (lf 53330676293661) (lf 3539321) (lf 53330676293661) (lf 53330676293661)) (node (lf 14832738507) (lf 123157785346106) (lf 14832738507) (lf 14832738507)) (lf 68725987057741) (lf 1711436585662906428))) (node (node (node (lf 13825720464) (lf 3359007) (lf 13825720464) (lf 13825720464)) (node (lf 136901614297241) (lf 113259898847256) (lf 136901614297241) (lf 136901614297241)) (node (lf 120410953392339) (lf 133054732320846) (lf 120410953392339) (lf 120410953392339)) (lf 66527500755017)) (node (node (lf 7969822190145161576584) (lf 3506497) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138551351550138) (lf 126454441230366) (lf 138551351550138) (lf 138551351550138)) (node (lf 118211661586583) (lf 133056342933606) (lf 118211661586583) (lf 118211661586583)) (lf 876647)) (node (node (lf 18144022470673) (lf 3490145) (lf 18144022470673) (lf 18144022470673)) (node (lf 7047094345) (lf 2031736) (lf 7047094345) (lf 7047094345)) (lf 1558296054712647754) (lf 2007157)) (node (node (lf 88521357631641) (lf 3416479) (lf 88521357631641) (lf 88521357631641)) (node (lf 5436465223) (lf 133053390143546) (lf 5436465223) (lf 5436465223)) (lf 123709890928797) (lf 2072817))) (node (node (node (lf 1237015) (lf 3522847) (lf 1237015) (lf 1237015)) (node (lf 1414163272303001626) (lf 131951596797976) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 133055538430163) (lf 126458467762266) (lf 133055538430163) (lf 133055538430163)) (lf 7315742795)) (node (node (lf 32437673615371) (lf 3342661) (lf 32437673615371) (lf 32437673615371)) (node (lf 1581241) (lf 138549069316126) (lf 1581241) (lf 1581241)) (node (lf 118761685827734) (lf 136355146301546) (lf 118761685827734) (lf 118761685827734)) (lf 7584161873)) (node (node (lf 35736342749209) (lf 3309933) (lf 35736342749209) (lf 35736342749209)) (node (lf 1663051) (lf 119858981978166) (lf 1663051) (lf 1663051)) (lf 120960977617050) (lf 2039929)) (node (node (lf 7315365933) (lf 85771570872336) (lf 7315365933) (lf 7315365933)) (node (lf 53331750412365) (lf 119859653066816) (lf 53331750412365) (lf 53331750412365)) (lf 9298154428528259072156) (lf 2040033)))))
set_option maxRecDepth 65536 in
private def p2456241 : Prog := (q (q (q (q (q (q (q (q (w 0xd260d981b50621 0xa2e0d980130515 0x8c410bc27b042d 0x1321a6c04d0697) (w 0x84c11c404d8082 0x8da1a7c0bd0473 0x84610e80bd0422 0x8d410ec26d04d5)) (q (w 0xd4602082ee84d7 0xada0aac1550189 0x9ec11543538366 0x8f412882228457) (w 0xca2111c0c100f2 0xce21aac32d0366 0x87a1a1c3430366 0x87e02782138426))) (q (q (w 0x232196c1b30659 0x6cc181408d803e 0x6dc19a4357860e 0x10402743598362) (w 0x19c031828886b7 0xd7604980868513 0x9521afc22b0461 0x9ca12ac27504ee)) (q (w 0x96412b4361842a 0x60c12cc23704af 0x9d413b823286c7 0xd9e13d824c86cb) (w 0x9dc116425384a6 0xda606880fc845b 0xc3a0aac14f02a9 0x40c062436b802a)))) (q (q (q (w 0x8a613d82288207 0x8c21b6c26b03c5 0x9b4124436f8452 0x9ec12342498436) (w 0x9b613b8274848f 0xb841808093065d 0xdc611d80c084eb 0x9121b9c2590175)) (q (w 0x9dc127424584f6 0xaec0d882b8849f 0xadc0dd82b084ef 0xac40dc82b886eb) (w 0xde6108805086ef 0xdee0db81b30679 0x14a13dc27b04c5 0x2e203bc02900ee))) (q (q (w 0x98a1bec1ef06ca 0x9c4105426386c2 0x6560ca81e08417 0xd8615f81d90579) (w 0x9ca1bfc1d90395 0x6ac0d143818456 0xe0e04982ae8357 0x90a1c2c083013d)) (q (w 0x36406a424384e2 0x4fa06ac1410276 0x5060a880d9819a 0x3121c3c0cd01f9) (w 0x40a0a8c14d02a2 0x9cc0f84103820a 0x82c11d4105842a 0x602105c0c10002))))) (q (q (q (q (w 0x4bc0e7421586e6 0x8ee0b8815e825f 0x2e2074c0e902b9 0x414126415d86da) (w 0x59c0ad410582ae 0x5641298180849b 0x4cc124805084a7 0x8fe11f80c086db)) (q (w 0x7aa1b2c36503e1 0x37c082437384aa 0xe260eb81ee820b 0x682060c23d0181) (w 0x9ac05c423d81ce 0xe361c081ee8717 0x2145c28b0691 0x83c000420d841a))) (q (q (w 0x1e611080788003 0x1e2107c2710481 0x944106407984ce 0x30612880c0841b) (w 0x2110c22f044d 0x6641114001845e 0x4a40974199832e 0x74409581d4825f)) (q (w 0x2f413581e48257 0x89e08981d28447 0x8be0d480c104bd 0x692120c26d03d9) (w 0xa409d425181ca 0x99e08f813884bf 0x73a09fc029027d 0x6020edc1db0232)))) (q (q (q (w 0x36c0c8425584aa 0x3bc11e40db8326 0x33c13340ef8342 0x5cc06240c38186) (w 0x89403d40cf82ea 0x6b40d0407980f2 0x5d605580b882e7 0x5820d6c0ab0175)) (q (w 0x1406540cf819e 0x5ca002c1330262 0x7640f740cb81c6 0x896012805082e7) (w 0x96a11ec107070d 0x5140c2425b869e 0x16107800484cf 0x57209fc155027d))) (q (q (w 0x9540f5420f83b2 0x9c60d982e284d7 0x6b21a7c1bb05c5 0x5dc062436586ca) (w 0x2ac107438782f2 0x68c07880e6871f 0x41c07e40e7834a 0x41e08d81d481fb)) (q (w 0x72a068c0d10325 0x20c04341cb8106 0x68c07881a4810f 0xabc032828481e3) (w 0x6bc0d140658602 0x11405340f181e2 0x74409581dc835f 0x776101830083a3)))))) (q (q (q (q (q (w 0x472069c0db01a5 0x3c14143918252 0xb6016808e8727 0x89a129c16704a5) (w 0x43c062422783ae 0x59c159410f821a 0xa0403a82b4872b 0x57a032c0650512)) (q (w 0x36c0cd428982ca 0x34c0c940db8322 0x66e0fb830a81a7 0x73a185c17902a1) (w 0x80c15a41cf8236 0xa260898288872f 0x7ba131c26302e5 0x222113c159044e))) (q (q (w 0x70407840898106 0x4540e541c18346 0x37400c80068397 0x3060b680c08033) (w 0x3760b7816d047d 0x30211fc1fd01e1 0x90411940c182de 0xe66048808a8483)) (q (w 0x4760ea812b0239 0x4ae136824f044d 0x89e118822b0709 0xe6e0b380410255) (w 0x8c410b808d0099 0xdec199404d8176 0x7a40f1408d86b2 0x7ba0f1c2690172)))) (q (q (q (w 0x6c418a41e982ce 0x6e414e42698372 0xdee1ca82be86b3 0xe5616e80930631) (w 0xafa02dc05b0549 0xa521cec2fb06b6 0xa42030c06700c2 0xc62039c06700e6)) (q (w 0xc9a1cfc2970296 0x104193439d873a 0x5415442fb85f6 0xe8e01482928743) (w 0xd2419a81bb0629 0xd040db833a862b 0xca40dd830e8693 0xe9e0dd831a874b))) (q (q (w 0xea60f681d905a9 0xbc21d5c1670301 0xc821d6c2f3036e 0xc7a1d7c31f036e) (w 0x6e418843b182ce 0xe9e1d3833a8767 0xb321a9c3530575 0xed616482d7028a)) (q (w 0x8141dbc0f10119 0x7ec1db43b983f6 0x81406d83b88777 0x2fe05f808a8773) (w 0x1ce0308073055d 0x1d616280750725 0xb4c1dec1b3059d 0xf06015808e877f))))) (q (q (q (q (w 0xf0e0b3825503d1 0xaba013c0270551 0xf04149405b80b6 0x6140df82228527) (w 0xcc04d418584b6 0xa82019c2930116 0x16e02d806f00ce 0x1be17e80670561)) (q (w 0x26e1818067056d 0x6fe16280670551 0xc12111c1b70571 0xb2212dc303036e) (w 0x6dc1684293828a 0x6ec17642b9859e 0x2ac1e142f185e2 0x6ac0e843c183b2))) (q (q (w 0xb541e082d88357 0xb240a282c50586 0xefc0fb80bf014e 0xf0e0fb83be8783) (w 0xf0605f80330781 0xf161df81ab0571 0x9aa1e0c2cb0782 0x6840b081a702ca)) (q (w 0xb3c0dd82c684d7 0x9ae0ec826b01ca 0x69c0b282550751 0xc5c07281a102c2) (w 0xbdc19b80ab0376 0x68616282b904d6 0xcec0dd82510635 0xf0405382b90342)))) (q (q (q (w 0xcc16441a1817e 0x7dc05f81a1028a 0xcca0d0c3c5077e 0x45412942558766) (w 0xb2c16a82d90592 0x2fc01982930072 0x94416340338342 0xcc08ac2cf0376)) (q (w 0x6ec18940338572 0xada0d0c255036e 0x7dc01942238446 0x5ea019c3c5077e) (w 0x1d40df412f825e 0xb5c019c033017e 0x94e0dd833882f7 0xc6212ac1b7067d))) (q (q (w 0x1b4151425384a6 0xb2e036827c84d7 0xb3e035807104fd 0xa0a147c2cb051d) (w 0xb3c14742cb80e2 0x9a40da833c851f 0x18c02c827e859f 0xbde020815884ff)) (q (w 0x742037c06f061d 0x6e4182431783fa 0xcce0dd8302860b 0xc32182c30505f9) (w 0x4ba190c3210372 0xbf2097c0ef01e6 0x6e41a043338666 0xb3c18943378636))))))) (q (q (q (q (q (q (w 0xb3e18b826984d2 0x7540d281130209 0x4160b280ef034e 0xc1a0eac2fd0156) (w 0x75408281b50156 0x4bc10382cf062e 0x6d41864105859e 0x41608283170646)) (q (w 0x4141a281b50635 0x6e41684105862e 0x18c14341d5858e 0x412103c2fd0562) (w 0xad2143c26903ee 0x16c18082a700b2 0xc3c0dc832a80b7 0x7ce0f980ee854f))) (q (q (w 0x3bc07981db02f9 0x4140f9828681df 0x416101831481e7 0x5f617681b905e5) (w 0x3c20edc1b505e9 0x4bc16781f38406 0x7dc0ed412f859e 0x3ce079812f05da)) (q (w 0x76e13481f7025d 0x3be09781f901dd 0xa1e150806d0501 0x292077c0ef03b5) (w 0x3bc079812f016a 0x3be13f8286816b 0x3ce18c81b9067d 0x30e1c3830b0185)))) (q (q (q (w 0x4be04f838102e5 0x4d20dcc05d0509 0x5c406141358492 0x48c00d820a8187) (w 0x48e01983088037 0x1fe03f807d0141 0x58a0edc39505f9 0x844027416381ca)) (q (w 0x9261a680b88417 0xb9a13fc1b3063d 0x184180427184e2 0x2241b7817480c3) (w 0x9409a82248113 0xad402f8060826b 0xad2030c0730532 0x71c0f4407386f6))) (q (q (w 0x93c136809f05ee 0xd6c0208219045a 0x5140c041c782ce 0x42408b80e883d3) (w 0x15c14240e9821e 0x15e07782a5055e 0xaaa019c1df0065 0x9640f440ef8706)) (q (w 0x12605b8048821f 0x5d205bc0ef0579 0x59c18d40ef8126 0x2ac1b241df861a) (w 0xb8c01282b683d3 0x9de0408276850f 0xa860d982030575 0x46608c814f0275))))) (q (q (q (q (w 0xaea050c38d0141 0x53e183828d00c6 0xb120e5c1d90395 0x49c01a428d817e) (w 0xcac0db8328806b 0xd60968034824f 0x78a096c1c30321 0x70e12582470472)) (q (w 0x3ca0f1c25902e9 0x96615e824b802a 0x98203bc04300ed 0x1ee03d81a90442) (w 0x1ea04bc0970115 0x56c03e800d01d6 0x6b4118836703d2 0x3ae0da829e80f7))) (q (q (w 0xa740d88203053d 0x80c0d9829e82b7 0x56c07183690536 0x5340a882970206) (w 0x38c10180ea81c7 0x3ae0e782d481c7 0x6d414d80d1052d 0x40e101829f0366)) (q (w 0xb52083c10705a9 0x95419c414d8736 0xbf4009805682b7 0xa8c02c8307036a) (w 0x16602d82030552 0x16e140805f04f9 0x16c03880630521 0x46e08d82d480b7)))) (q (q (q (w 0x47a0d4c1d305a9 0x714090411f838a 0x73e0e882d48243 0xb5208ec11d05a9) (w 0x6ac16a412b8256 0x2d605a82d48357 0x30a08cc11905a9 0x39c0ea40c3838a)) (q (w 0x1160538045002a 0x3ca0e2c26b0725 0x7820e8c26f03ca 0xc6417e81d38716) (w 0x24c0e941d583b6 0xb940db82e283a7 0x1d603a82cc83cb 0x3ca0e5c2630395))) (q (q (w 0x36a110c2a7028a 0x24c05c425583ea 0x6c60d882d084c3 0x9820cac1d90329) (w 0x54c12f410f821e 0x9ae114808684c7 0xba0dfc1bf0599 0x2441bc4027804e)) (q (w 0x6e4081408b8116 0xb120dcc06500b6 0x2fc00f81b90116 0xae009802b0552) (w 0x472045c2510571 0xac04580bf8242 0x19c183402b8326 0xac09b80be823b)))))) (q (q (q (q (q (w 0xb241da836c817f 0x25c14682cd00ce 0xbc0ff80978226 0x7c154802b026e) (w 0x22c10180da8243 0xbc05f80970242 0x7c154802b026e 0xbe13f83228057)) (q (w 0xefa015c02b0061 0xac0e081f701a2 0xae01580d10572 0xaa018c1f903e5) (w 0x47c05a402b802a 0x25e0fa80f08117 0xaba05fc25501e1 0x16c14a828500ba))) (q (q (w 0x59c1b983aa80b7 0x47e068829280bb 0x4860b3836302e9 0x892095c12b0465) (w 0x2fc13441378696 0x22c1c840bf862a 0x64e10180648117 0x57a003c0070069)) (q (w 0x2404f40358236 0x89c05d4009813a 0x4cc1448180813f 0x8c411b824704ae) (w 0x47608e82ba8177 0x77c1d381bb0761 0xe141af82608267 0xbfc02082ea8303)))) (q (q (q (w 0xb4c06d83bc8373 0x77e10083b88383 0xa3c14280690549 0x26e04d832880d3) (w 0x3a20f9c1df037d 0x61c086811101e2 0xa0c081815303f2 0xb14154806300be)) (q (w 0x7cc0b881df00aa 0xb1202fc1df00b2 0x40c11d82a300d6 0x77c02a80530052) (w 0x10c0e282c481d3 0x2fa074c1df01d2 0x80c03682830022 0x77c02182c50546))) (q (q (w 0x1ac1d180528023 0x77c16280550546 0x740fc80488087 0x44021807702e2) (w 0x1540ef80e9022e 0x760ef80748023 0x312008c05f0022 0x4fc09d80cd000e)) (q (w 0x1e0aa802900aa 0x98c021c0690205 0x1260ef817f0252 0x22a02fc1df0589) (w 0xb2c0818263000e 0x61c024817700be 0x1e02a81f902a2 0x54c07182cb0589))))) (q (q (q (q (w 0x77c02a8179030e 0x10e0ef80428093 0x10c014804700a5 0x124003402980aa) (w 0x7fc04c40078052 0xe8c0a98019006e 0xb1414180710206 0x1c02a81df005a)) (q (w 0x1e007801d0022 0xb12007c111017d 0x66154828300c6 0x81c10181b5029d) (w 0x7cc0ef8007001e 0x6cc08e400f800e 0x77c06880298136 0x42c068809b065a))) (q (q (w 0x3c00381df00ca 0x77c0848018806f 0x3e01b800f000e 0x33400cc02b0271) (w 0x54c0c383870282 0x15402d806500ae 0x54c0df402b83be 0x1c009802a806f)) (q (w 0x10e082802b801e 0x10c03781bb0135 0xae015800703be 0x61c05a80c300b1) (w 0x1c00881df00aa 0x6fc01580d1001e 0x77c01b800703be 0x4c05f400f800e)))) (q (q (q (w 0x3c030805b0406 0xb4a003c1df000e 0x80c018800f8362 0x1e003804503e6) (w 0x2f2008c1e30755 0xd4418e402b826e 0x940db82e4806f 0xb02021c223050e)) (q (w 0x2ac0c04025804a 0x11e0fb81ce808b 0xc6416e80ef0635 0x64a024c2fd05da) (w 0x4b406d40538026 0x15e08f818480ab 0x60a009c01300c9 0x3e202cc0ff02de))) (q (q (w 0x83406081010192 0x37c0e6818904ba 0x5940af81610226 0x404117405b833a) (w 0x7a40c1812500fa 0x16402d821503de 0x9ec1368257013a 0xfc01e822b048a)) (q (w 0x8c411982370072 0x20c0ce81ad013e 0x406e40598156 0xfc01e80230292) (w 0x114044820f06fa 0x8e049820a8003 0x7dc0e0403d8082 0xcc1a78048807f)))))))) (q (q (q (q (q (q (w 0xdf413c80930472 0x2ac12981d902e6 0xe92020c2f1074e 0x164171405b8066) (w 0x8a41ae40598376 0x7541188083031e 0x164024831105ba 0x2ac020813300b6)) (q (w 0xe9c12983a503b2 0x6f401f805505e2 0x2ac0e383248093 0x16612882f9068e) (w 0xbec019802305d1 0xfc024805900aa 0x1a605581c680c3 0x74c118818f04d5))) (q (q (w 0xc7c16f809301de 0xcc03480ab03b2 0x12402c805500c2 0x12412882c3007e) (w 0x76403d80a080b3 0x2ac02640618156 0xdc02282e10122 0xbbc1978331063a)) (q (w 0x8ba026c03f00b2 0x7b40f0807f032e 0x8d4115826d043a 0x1340ba82310466) (w 0xdc030816b02d2 0x7640de819d063a 0xfc19880ab065e 0x15402c832905de)))) (q (q (q (w 0xde0e0804904a2 0xfe02a803f0692 0x12602a803702b5 0xcc0f280930001) (w 0xfc055804903b2 0x49c02a8037075a 0x61018055006e 0xefa01bc2410171)) (q (w 0x66c000c0550002 0xfe000805506ae 0xb22024c16d0331 0x8f416d80c7026a) (w 0x44c067812301fa 0xec0b180e5054a 0xd5c17580390372 0x402a825b0666))) (q (q (w 0x13610f82648077 0x784006809500f1 0x93c10e80a3049a 0x13c10c821b045a) (w 0x2bc02681c9031a 0xb6c041812f015a 0x76417581670066 0xbfa006c303036e)) (q (w 0xfc01d800d04a2 0x412d83330612 0x1541ab81dd00aa 0x7dc1a140018002) (w 0xcc1aa400d868e 0x76a01dc1f903ee 0x84201fc093069e 0xf4138404d8126))))) (q (q (q (q (w 0xbc1618055001a 0x154006803b03ee 0x80c0198330805f 0x134025839c8077) (w 0x6cc1a2803b05d2 0x154017800d0676 0xbe01c80ba801b 0x7dc18a82510119)) (q (w 0xd2201dc00d00aa 0x3401d83a704a2 0xcc166400d80aa 0x55406c80c48077) (w 0x13600081aa807b 0x794077814d0465 0x56c1d781270066 0x2ac0008055009a))) (q (q (w 0x13610182c3001a 0x13400681e70411 0x13c018808c809f 0xe22018c055009a) (w 0xe401a81a902ca 0x35201ac11b0492 0x2ac08d8035003e 0xd60ba823304da)) (q (w 0x514017c02f0491 0x5d401a82c9004a 0x2ac1d2805b007e 0xb0c006803105ae) (w 0xc412880550002 0x514021802e804b 0x41c07780930592 0x94093803303ca)))) (q (q (q (w 0x2ac02a804b05ae 0x401882c3001a 0x340f383b70406 0xd52000c2c500aa) (w 0x15402580650102 0xcd2006c00100ce 0x9603182030516 0x940d9820305a5)) (q (w 0x360008055001a 0x341ab80530665 0x602580550002 0x3340aa80190079) (w 0x1c164400d818a 0x77c0008352800f 0x1a012c1f70033 0xacc039837d0396))) (q (q (w 0xdd2003c2bf0156 0xab41b0800704a2 0x21405b8025055e 0x1e0ef8001057a) (w 0x77c00081ab0575 0x415b81b3000e 0x9600a800783be 0xbe0ef83c30411)) (q (w 0xe9a006c1190019 0x6a018c3c3004a 0xdfc0b781490006 0xe3c04480870012) (w 0x77c0418041008a 0x9ec11582290126 0x6ac05580ef0462 0x94178802f0062)))))) (q (q (q (q (q (w 0xdaa001c3c300be 0x1c00183290376 0xc00e80068007 0x1c00a82528007) (w 0xadc15080038006 0xc52003c1df0002 0xc0038203002a 0x1e0fe83be8007)) (q (w 0x5415740038006 0xe02a80028013 0x8fc001401b83ea 0x6e00780038036) (w 0x54111402583ee 0xc0d081df0002 0xc12017c01b03fa 0x77c00080030012))) (q (q (w 0x5f400a82ac8013 0xc600181df0002 0xd619b8015057d 0x87412c81950321) (w 0x40178175046a 0x92a01ec00303be 0x21401e80b70126 0xd400181df0002)) (q (w 0x77c0008003004a 0x19201ec0310012 0xf400ec01d04ee 0xf60ef80010006) (w 0x400180250069 0xe841bb402583be 0xd60ef80010006 0x2c0cf80f501c1)))) (q (q (q (w 0x44c121815902ae 0x524076825f06e2 0x4840f88143028e 0x41c19081670756) (w 0xd641cf400b8156 0x3aa01fc0f30296 0x440ae832103ae 0x9b412b800b007e)) (q (w 0x8c4119823706ce 0xa9c079809301de 0xd2005c0ab002a 0x3dc0024011802a) (w 0x44c06b813106e2 0x95c0e881a904ce 0x70c0b6816f03ae 0x43c0ae82370472))) (q (q (w 0x3cc110809301de 0x2c1648011054e 0xc401280ab006a 0xf40c580030012) (w 0x4001801d005e 0x7f400d820303be 0x1616080038036 0xabc15a839900ad)) (q (w 0xc15582bb057a 0x541df81df0002 0xb4c04b81b08007 0x1d40df40038006) (w 0x7fc001c00303be 0x7fc06d80150032 0xcc00240038006 0xe5c0ef8001057a))))) (q (q (q (q (w 0x7f400181df0002 0x23a004c0150006 0x1400480d1004e 0x7f400a81df0002) (w 0xe05f80018006 0x400b40098102 0x7f400140098012 0x1401d82d68017)) (q (w 0x1401680d28023 0x80c00880090002 0x294000c00b0006 0x1605380008007) (w 0xae2000c1af0001 0x8c1ab4009822a 0x3c40fd835304e2 0x1404682d70072))) (q (q (w 0x2c1dd80288017 0x2e1db81f506aa 0x7ac0f0816f0091 0x2cc058826d043a) (w 0x2f401b8233046a 0xc9c17f81d90126 0x4f2008c2df063e 0x37c0ab811301f6)) (q (w 0x84c1b38051003e 0x51413c82730592 0x59c02e81eb0286 0x81400882d903b2) (w 0x7dc0d181a5034e 0x24005804705ae 0x4600581fd0552 0x7840b581690331)))) (q (q (q (w 0x2c4136821d03d6 0xdc11982350166 0x81413a8301017a 0xca40d181d9034e) (w 0xb5c18e81f70662 0x840068298802f 0xb2410b8051003e 0xc0405e802b0462)) (q (w 0x32c00b820504ea 0x4415a81fd05c2 0x4a006c0090016 0x39c005800d040a) (w 0x7dc005400d8012 0xdf405480028023 0x7640b3825b0126 0x56c1d78349040a))) (q (q (w 0x2400680110016 0x4aa009c00d03ca 0x1405e80a90072 0x59c12d80930006) (w 0x56c1d78349040a 0x44006800b0012 0x7f400681e50026 0xe00681270016)) (q (w 0x204001820500c9 0xcbc01d80038016 0xe003800302f6 0x5407340018002) (w 0x1400a81a0800b 0xefa000c0030002 0x602a80010406 0x40fe800f012e))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2456241 : (runProg 5 (evenMask 217) (s2456241,get4 s2456241 0) p2456241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h59 h61 h67 h69 h73 h95 h97 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z830 81)
  have u83 := (R u82 (R u81 (R u65 Z859 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z862 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z864 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z866 65) 81) 82)
  have u84 := (R u82 (R u81 Z901 81) 82)
  have u86 := (R u82 (R u81 Z902 81) 82)
  have u90 := (R u82 (R u81 Z903 81) 82)
  have u87 := (R u81 (R Z3982 u23 23) 81)
  have u33 := (R u81 Z3991 81)
  have u50 := (R u81 Z4003 81)
  have u114 := (R u81 Z4004 81)
  have u88 := (R (R (R u87 (R (R Z1177 u83 83) u85 85) 87) u95 95) u119 119)
  have u71 := (R (R (R u87 (R (R Z1181 u83 83) u85 85) 87) u95 95) u119 119)
  have u24 := (R u88 Z1182 88)
  have u7 := (R u71 Z300 71)
  have good : Claims4 f s2456241 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u128 (R u127 Z3297 127) 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u88 (R u87 Z1218 87) 88),Z3897,(R u88 (R u87 Z1218 87) 88),(R u88 (R u87 Z1218 87) 88)⟩,⟨Z2016,Z4070,Z2016,Z2016⟩,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨Z518,Z3491,Z518,Z518⟩,⟨(R (R Z1471 u31 31) u61 61),Z3940,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R (R Z2116 u73 73) u97 97),Z4128,(R (R Z2116 u73 73) u97 97),(R (R Z2116 u73 73) u97 97)⟩,(R (R (R Z2747 u113 113) u119 119) u125 125)⟩,⟨⟨Z634,Z3642,Z634,Z634⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u81 Z3984 81),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨(R (R Z2222 u111 111) u123 123),Z4161,(R (R Z2222 u111 111) u123 123),(R (R Z2222 u111 111) u123 123)⟩,(R u128 (R u88 Z2900 88) 128)⟩,⟨⟨Z784,Z3817,Z784,Z784⟩,⟨(R Z1875 u33 33),Z4041,(R Z1875 u33 33),(R Z1875 u33 33)⟩,(R (R Z2326 u111 111) u125 125),(R (R Z3093 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u128 Z3316 128),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3909,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨Z2046,Z4077,Z2046,Z2046⟩,(R (R (R Z2511 u17 17) u33 33) u50 50)⟩,⟨⟨Z545,Z3572,Z545,Z545⟩,⟨Z1500,(R u81 Z3962 81),Z1500,Z1500⟩,⟨(R u98 Z2148 98),Z4135,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R Z2776 u50 50)⟩,⟨⟨Z720,Z3719,Z720,Z720⟩,⟨Z1753,(R u81 Z3996 81),Z1753,Z1753⟩,Z2240,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z788,Z3858,Z788,Z788⟩,⟨(R (R Z1901 u69 69) u97 97),Z4049,(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩,Z2335,Z3196⟩⟩,⟨⟨⟨(R u71 Z335 71),Z3337,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1394,Z3919,Z1394,Z1394⟩,⟨Z2057,Z4108,Z2057,Z2057⟩,(R (R (R (R Z2642 u83 83) u113 113) u119 119) u123 123)⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3614,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1513,Z3969,Z1513,Z1513⟩,⟨(R (R Z2191 u47 47) u59 59),Z4140,(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩,(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R (R (R Z749 u7 7) u31 31) u47 47),Z3756,(R (R (R Z749 u7 7) u31 31) u47 47),(R (R (R Z749 u7 7) u31 31) u47 47)⟩,⟨Z1789,(R u81 Z4008 81),Z1789,Z1789⟩,Z2254,(R (R (R (R Z2960 u89 89) u113 113) u123 123) u125 125)⟩,⟨⟨Z794,Z3866,Z794,Z794⟩,⟨(R u98 Z1937 98),Z4059,(R u98 Z1937 98),(R u98 Z1937 98)⟩,Z2359,(R (R Z3201 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z386 71),Z3462,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z3931,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2093,Z4112,Z2093,Z2093⟩,Z2656⟩,⟨⟨Z618,Z3619,Z618,Z618⟩,⟨(R (R Z1629 u31 31) u64 64),Z3976,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩,⟨(R (R Z2217 u111 111) u123 123),Z4156,(R (R Z2217 u111 111) u123 123),(R (R Z2217 u111 111) u123 123)⟩,(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z780,Z3763,Z780,Z780⟩,⟨(R u98 Z1827 98),(R u81 Z4016 81),(R u98 Z1827 98),(R u98 Z1827 98)⟩,(R (R Z2299 u47 47) u61 61),Z2966⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3879,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1980 u7 7) u47 47),Z4063,(R (R Z1980 u7 7) u47 47),(R (R Z1980 u7 7) u47 47)⟩,Z2370,(R u128 (R u127 Z3293 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R u128 (R u127 Z3298 127) 128),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1248,(R u81 Z3899 81),Z1248,Z1248⟩,⟨Z2039,Z4073,Z2039,Z2039⟩,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨Z529,Z3495,Z529,Z529⟩,⟨(R (R Z1473 u31 31) u61 61),(R u81 Z3942 81),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u34 Z2122 34),Z4129,(R u34 Z2122 34),(R u34 Z2122 34)⟩,(R (R (R (R Z2748 u85 85) u113 113) u119 119) u125 125)⟩,⟨⟨Z648,Z3661,Z648,Z648⟩,⟨(R u98 Z1736 98),(R u81 Z3986 81),(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨Z2223,Z4163,Z2223,Z2223⟩,(R u128 (R u88 Z2903 88) 128)⟩,⟨⟨Z785,Z3833,Z785,Z785⟩,⟨Z1881,Z4044,Z1881,Z1881⟩,(R (R Z2328 u111 111) u125 125),(R (R Z3094 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3317,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R (R (R Z1389 u83 83) u89 89) u95 95) u123 123),Z3912,(R (R (R (R Z1389 u83 83) u89 89) u95 95) u123 123),(R (R (R (R Z1389 u83 83) u89 89) u95 95) u123 123)⟩,⟨Z2047,Z4078,Z2047,Z2047⟩,Z2594⟩,⟨⟨Z548,Z3589,Z548,Z548⟩,⟨Z1504,Z3964,Z1504,Z1504⟩,⟨(R u98 Z2151 98),Z4136,(R u98 Z2151 98),(R u98 Z2151 98)⟩,Z2781⟩,⟨⟨Z724,Z3724,Z724,Z724⟩,⟨(R Z1769 u33 33),(R u81 Z3998 81),(R Z1769 u33 33),(R Z1769 u33 33)⟩,Z2242,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z789,Z3860,Z789,Z789⟩,⟨(R u34 Z1911 34),Z4050,(R u34 Z1911 34),(R u34 Z1911 34)⟩,Z2337,(R (R Z3198 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u87 (R u71 Z336 71) 87),Z3339,(R u87 (R u71 Z336 71) 87),(R u87 (R u71 Z336 71) 87)⟩,⟨Z1401,(R u81 Z3921 81),Z1401,Z1401⟩,⟨Z2064,Z4109,Z2064,Z2064⟩,(R (R (R (R Z2646 u83 83) u113 113) u119 119) u123 123)⟩,⟨⟨Z565,Z3615,Z565,Z565⟩,⟨Z1515,Z3971,Z1515,Z1515⟩,⟨(R (R Z2193 u47 47) u59 59),Z4153,(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z3758,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1794 u67 67) u97 97),(R u81 Z4010 81),(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩,Z2256,(R (R (R Z2961 u89 89) u123 123) u125 125)⟩,⟨⟨Z796,Z3873,Z796,Z796⟩,⟨(R u98 Z1948 98),Z4060,(R u98 Z1948 98),(R u98 Z1948 98)⟩,Z2362,(R u128 Z3217 128)⟩⟩,⟨⟨⟨(R u1 Z424 1),Z3463,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1446 u84 84) u90 90),Z3934,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2102,Z4113,Z2102,Z2102⟩,(R (R Z2699 u84 84) u114 114)⟩,⟨⟨Z621,Z3632,Z621,Z621⟩,⟨(R (R (R Z1630 u24 24) u31 31) u64 64),Z3977,(R (R (R Z1630 u24 24) u31 31) u64 64),(R (R (R Z1630 u24 24) u31 31) u64 64)⟩,⟨(R (R Z2219 u111 111) u123 123),Z4157,(R (R Z2219 u111 111) u123 123),(R (R Z2219 u111 111) u123 123)⟩,(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z781,Z3764,Z781,Z781⟩,⟨(R u98 Z1828 98),Z4035,(R u98 Z1828 98),(R u98 Z1828 98)⟩,(R (R Z2300 u47 47) u61 61),Z2997⟩,⟨⟨(R (R Z1046 u17 17) u23 23),Z3881,(R (R Z1046 u17 17) u23 23),(R (R Z1046 u17 17) u23 23)⟩,⟨(R u71 Z1997 71),Z4064,(R u71 Z1997 71),(R u71 Z1997 71)⟩,Z2376,(R u128 (R u127 Z3294 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R u128 (R u127 Z3299 127) 128),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1341,Z3903,Z1341,Z1341⟩,⟨Z2042,Z4074,Z2042,Z2042⟩,(R (R Z2460 u47 47) u64 64)⟩,⟨⟨Z531,Z3521,Z531,Z531⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),Z3946,(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125)⟩,⟨(R u34 Z2131 34),Z4131,(R u34 Z2131 34),(R u34 Z2131 34)⟩,(R (R (R (R Z2752 u85 85) u113 113) u119 119) u125 125)⟩,⟨⟨Z660,Z3680,Z660,Z660⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u81 Z3988 81),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨Z2229,Z4164,Z2229,Z2229⟩,Z2912⟩,⟨⟨Z786,Z3841,Z786,Z786⟩,⟨Z1892,Z4045,Z1892,Z1892⟩,Z2329,(R (R Z3096 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3325,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1390 u89 89) u95 95) u123 123),Z3914,(R (R (R Z1390 u89 89) u95 95) u123 123),(R (R (R Z1390 u89 89) u95 95) u123 123)⟩,⟨Z2052,Z4104,Z2052,Z2052⟩,(R u55 Z2595 55)⟩,⟨⟨Z557,Z3591,Z557,Z557⟩,⟨Z1507,Z3965,Z1507,Z1507⟩,⟨(R u98 Z2152 98),Z4137,(R u98 Z2152 98),(R u98 Z2152 98)⟩,Z2782⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z3733,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨Z1777,(R u81 Z4000 81),Z1777,Z1777⟩,Z2250,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z791,Z3861,Z791,Z791⟩,⟨(R u34 Z1917 34),Z4053,(R u34 Z1917 34),(R u34 Z1917 34)⟩,Z2341,(R (R Z3199 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u87 (R u71 Z346 71) 87),Z3341,(R u87 (R u71 Z346 71) 87),(R u87 (R u71 Z346 71) 87)⟩,⟨Z1403,Z3925,Z1403,Z1403⟩,⟨Z2076,Z4110,Z2076,Z2076⟩,Z2647⟩,⟨⟨Z613,Z3616,Z613,Z613⟩,⟨Z1536,Z3972,Z1536,Z1536⟩,⟨(R (R Z2196 u47 47) u59 59),Z4154,(R (R Z2196 u47 47) u59 59),(R (R Z2196 u47 47) u59 59)⟩,(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z777,Z3759,Z777,Z777⟩,⟨(R (R Z1795 u67 67) u97 97),(R u81 Z4012 81),(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩,Z2258,(R (R (R (R Z2964 u89 89) u113 113) u123 123) u125 125)⟩,⟨⟨Z797,Z3874,Z797,Z797⟩,⟨(R u55 Z1961 55),Z4061,(R u55 Z1961 55),(R u55 Z1961 55)⟩,Z2364,(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨⟨(R (R (R Z509 u66 66) u73 73) u90 90),Z3465,(R (R (R Z509 u66 66) u73 73) u90 90),(R (R (R Z509 u66 66) u73 73) u90 90)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3935,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R (R Z2112 u73 73) u97 97),Z4124,(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩,Z2700⟩,⟨⟨Z630,Z3639,Z630,Z630⟩,⟨(R (R (R Z1631 u24 24) u31 31) u64 64),Z3979,(R (R (R Z1631 u24 24) u31 31) u64 64),(R (R (R Z1631 u24 24) u31 31) u64 64)⟩,⟨(R Z2220 u123 123),Z4158,(R Z2220 u123 123),(R Z2220 u123 123)⟩,Z2859⟩,⟨⟨Z782,Z3773,Z782,Z782⟩,⟨(R u98 Z1838 98),Z4038,(R u98 Z1838 98),(R u98 Z1838 98)⟩,(R (R Z2323 u111 111) u125 125),(R (R Z3017 u90 90) u114 114)⟩,⟨⟨(R u18 Z1083 18),Z3895,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z2005 u111 111) u119 119),Z4067,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩,Z2377,(R u128 (R u127 Z3295 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R u128 (R u127 Z3300 127) 128),(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3906,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨Z2043,Z4075,Z2043,Z2043⟩,(R Z2483 u111 111)⟩,⟨⟨Z544,Z3525,Z544,Z544⟩,⟨(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125),Z3952,(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125)⟩,⟨(R u98 Z2145 98),Z4132,(R u98 Z2145 98),(R u98 Z2145 98)⟩,Z2753⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3716,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1746,(R u81 Z3994 81),Z1746,Z1746⟩,⟨Z2235,Z4167,Z2235,Z2235⟩,Z2922⟩,⟨⟨Z787,Z3854,Z787,Z787⟩,⟨(R (R Z1900 u69 69) u97 97),Z4046,(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩,Z2332,Z3177⟩⟩,⟨⟨⟨(R u87 (R u71 Z334 71) 87),Z3327,(R u87 (R u71 Z334 71) 87),(R u87 (R u71 Z334 71) 87)⟩,⟨(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123),Z3918,(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123),(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123)⟩,⟨Z2055,Z4105,Z2055,Z2055⟩,(R u55 Z2601 55)⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3613,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1509,Z3966,Z1509,Z1509⟩,⟨(R u98 Z2160 98),Z4139,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R (R Z2805 u86 86) u114 114)⟩,⟨⟨(R (R (R Z748 u7 7) u31 31) u47 47),Z3735,(R (R (R Z748 u7 7) u31 31) u47 47),(R (R (R Z748 u7 7) u31 31) u47 47)⟩,⟨Z1780,(R u81 Z4006 81),Z1780,Z1780⟩,Z2253,(R (R (R Z2959 u113 113) u123 123) u125 125)⟩,⟨⟨Z793,Z3864,Z793,Z793⟩,⟨(R u98 Z1936 98),Z4056,(R u98 Z1936 98),(R u98 Z1936 98)⟩,Z2343,(R (R Z3200 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R (R Z348 u67 67) u69 69) 71),Z3460,(R u71 (R (R Z348 u67 67) u69 69) 71),(R u71 (R (R Z348 u67 67) u69 69) 71)⟩,⟨Z1430,Z3928,Z1430,Z1430⟩,⟨Z2091,Z4111,Z2091,Z2091⟩,Z2655⟩,⟨⟨Z616,Z3618,Z616,Z616⟩,⟨(R (R Z1548 u86 86) u90 90),Z3975,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2211,Z4155,Z2211,Z2211⟩,(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z779,Z3762,Z779,Z779⟩,⟨(R u34 Z1811 34),(R u81 Z4014 81),(R u34 Z1811 34),(R u34 Z1811 34)⟩,(R (R Z2297 u47 47) u61 61),Z2965⟩,⟨⟨Z804,Z3875,Z804,Z804⟩,⟨(R u55 Z1964 55),Z4062,(R u55 Z1964 55),(R u55 Z1964 55)⟩,Z2368,(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨⟨Z512,Z3467,Z512,Z512⟩,⟨(R (R Z1470 u31 31) u61 61),Z3936,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R (R Z2115 u73 73) u97 97),Z4127,(R (R Z2115 u73 73) u97 97),(R (R Z2115 u73 73) u97 97)⟩,(R u55 Z2703 55)⟩,⟨⟨Z632,Z3641,Z632,Z632⟩,⟨(R u128 (R u88 Z1650 88) 128),Z3980,(R u128 (R u88 Z1650 88) 128),(R u128 (R u88 Z1650 88) 128)⟩,⟨(R (R Z2221 u111 111) u123 123),Z4160,(R (R Z2221 u111 111) u123 123),(R (R Z2221 u111 111) u123 123)⟩,(R u55 Z2865 55)⟩,⟨⟨Z783,Z3816,Z783,Z783⟩,⟨Z1852,Z4040,Z1852,Z1852⟩,(R (R Z2325 u111 111) u125 125),Z3071⟩,⟨⟨(R u18 Z1094 18),Z3896,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2013,Z4069,Z2013,Z2013⟩,Z2380,(R u128 (R u127 Z3296 127) 128)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2456241 ok2456241)
