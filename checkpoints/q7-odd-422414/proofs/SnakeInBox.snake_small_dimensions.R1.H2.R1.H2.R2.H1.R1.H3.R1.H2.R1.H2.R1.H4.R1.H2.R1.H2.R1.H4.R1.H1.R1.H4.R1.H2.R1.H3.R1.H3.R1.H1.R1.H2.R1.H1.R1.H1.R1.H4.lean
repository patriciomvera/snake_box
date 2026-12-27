import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10604183582) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35736342749201) (lf 1876173) (lf 647215)) (node (node (lf 774704907479523466) (lf 12483035194) (lf 774704907479523466) (lf 774704907479523466)) (lf 7046766601) (lf 15906611405) (lf 3375389)) (node (node (lf 954862087519248530) (lf 15436914790) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737416605713) (lf 1540279456911474710) (lf 3342675)) (node (lf 85232590957988797898440714) (lf 35737953558569) (lf 12986944727638820388896) (lf 102264245534736))) (node (node (node (lf 4765048839) (lf 14631067738) (lf 4765048839) (lf 4765048839)) (lf 88521290514576) (lf 7047028807) (lf 134706483716307)) (node (node (lf 96217938927759) (lf 15704342592) (lf 96217938927759) (lf 96217938927759)) (lf 102815948431499) (lf 14027399313) (lf 3162407)) (node (node (lf 118207768879251) (lf 16241328242) (lf 118207768879251) (lf 118207768879251)) (lf 92487031301390908245950482) (lf 53332287348761) (lf 3490145)) (node (lf 120409073868939) (lf 1531963) (lf 1892455) (lf 95667712540696))) (node (node (node (lf 92919001391241) (lf 11677466670) (lf 92919001391241) (lf 92919001391241)) (lf 1417379) (lf 15638012041) (lf 134705476960436)) (node (node (lf 7674638256168252850312) (lf 827470) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094009357) (lf 133604958691475) (lf 3522871)) (node (lf 7896026202252887867526) (lf 3825639475) (lf 1558295504352788506) (lf 3285391)) (node (lf 103914654638221) (lf 1548349) (lf 1908841) (lf 10469269532))) (node (node (node (lf 13624254603) (lf 12214452278) (lf 13624254603) (lf 13624254603)) (lf 127005875314855) (lf 1679437) (lf 3350935)) (node (node (lf 14161191059) (lf 14630518874) (lf 14161191059) (lf 14161191059)) (lf 3154468903) (lf 5973385237) (lf 3195205)) (node (lf 6789122479188201341064) (lf 9002857885867424759956) (lf 68725987057741) (lf 3187075)) (node (lf 1288046537603203086) (lf 11806208974138999439392) (lf 129758144512170) (lf 10469965852)))) (node (node (node (node (lf 1204363) (lf 12214255651) (lf 1204363) (lf 1204363)) (lf 53328528777241) (lf 43435608825863) (lf 1941713)) (node (node (lf 25840603766799) (lf 128655343566906) (lf 25840603766799) (lf 25840603766799)) (lf 15637749927) (lf 5436465167) (lf 3359007)) (node (node (lf 17044108140551) (lf 16242221170) (lf 17044108140551) (lf 17044108140551)) (lf 11879702701) (lf 119311441649815) (lf 3490135)) (node (lf 120407194837147) (lf 35737953542169) (lf 133606435250403) (lf 117657408552976))) (node (node (node (lf 10134610055) (lf 15435874339) (lf 10134610055) (lf 10134610055)) (lf 352291) (lf 5436416009) (lf 134156727763122)) (node (node (lf 783705509597364358) (lf 639043) (lf 783705509597364358) (lf 783705509597364358)) (lf 129205167055019) (lf 63227757764691) (lf 3326251)) (node (lf 100615582834823) (lf 133602945179827) (lf 66526426865689) (lf 3228003)) (node (lf 8043618172539944263818) (lf 1414163272302936090) (lf 7047274535) (lf 10201096216))) (node (node (node (lf 900812294115631238) (lf 119858445107246) (lf 900812294115631238) (lf 900812294115631238)) (lf 1876137) (lf 50032947060747) (lf 1693419988130136120)) (node (node (lf 1812111379) (lf 16241279054) (lf 1812111379) (lf 1812111379)) (lf 12684992683) (lf 133605361344659) (lf 3473723)) (node (lf 48932092846101) (lf 7852204085) (lf 990912328639266970) (lf 3391859)) (node (lf 121508719730829) (lf 68723839311931) (lf 15638012073) (lf 102265050841116))) (node (node (node (lf 11476885643) (lf 12214640694) (lf 11476885643) (lf 11476885643)) (lf 127005338427527) (lf 5436448781) (lf 3383707)) (node (node (lf 12013756563) (lf 128657491050586) (lf 12013756563) (lf 12013756563)) (lf 97318524510351) (lf 14832804051) (lf 3342661)) (node (lf 7969822190145161576584) (lf 1396146674501730326) (lf 121510733389981) (lf 3416479)) (node (lf 720663361889681550) (lf 1441187618644951072) (lf 1941613) (lf 100066161770526)))) (node (node (node (node (lf 1105927) (lf 524323) (lf 1105927) (lf 1105927)) (lf 35736342700049) (lf 127008023060679) (lf 1712305)) (node (node (lf 43432789794827) (lf 548928) (lf 43432789794827) (lf 43432789794827)) (lf 12416524425) (lf 12322785372643846045710) (lf 3490079)) (node (node (lf 47832447000599) (lf 1876092) (lf 47832447000599) (lf 47832447000599)) (lf 11879686289) (lf 972895731106496662) (lf 3440987)) (node (lf 120407060603019) (lf 66524816023577) (lf 827491) (lf 126453501706256))) (node (node (node (lf 13355901063) (lf 16241279011) (lf 13355901063) (lf 13355901063)) (lf 1400995) (lf 14027399367) (lf 66528306159701)) (node (node (lf 82209907429036952849072136) (lf 15435874371) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8633859947400709554314) (lf 63228026183699) (lf 3162419)) (node (lf 118208171532435) (lf 102816619585683) (lf 119311441764505) (lf 3211625)) (node (lf 85837127663781805736280084) (lf 103916399648923) (lf 128108608643239) (lf 10201333784))) (node (node (node (lf 1006739467) (lf 126455514972206) (lf 1006739467) (lf 1006739467)) (lf 1026919682631073954) (lf 129207314784459) (lf 1711436585663037500)) (node (node (lf 3422740499) (lf 14362083414) (lf 3422740499) (lf 3422740499)) (lf 12684992653) (lf 1089990970954113170) (lf 3375425)) (node (lf 84122774184073) (lf 12685058227) (lf 1810525) (lf 3309941)) (node (lf 8117414157133615939724) (lf 68723839311917) (lf 7315742795) (lf 117658213859356))) (node (node (node (lf 15944059559947) (lf 133053121708086) (lf 15944059559947) (lf 15944059559947)) (lf 8486322021408760414342) (lf 100344827939109294114947084) (lf 3522833)) (node (node (lf 10182981059645284720658) (lf 827488) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 792729753094504590) (lf 16443449557) (lf 3342667)) (node (lf 32437673631771) (lf 100617327796375) (lf 121510263619740) (lf 3383707)) (node (lf 87421510402190) (lf 811075) (lf 15906726093) (lf 10603839518)))) (node (node (node (node (lf 1543626759) (lf 1335374) (lf 1543626759) (lf 1543626759)) (lf 88521357631641) (lf 117661167575174) (lf 1666395641519816786)) (node (node (lf 87420906365067) (lf 786496) (lf 87420906365067) (lf 87420906365067)) (lf 90068884478223274941366282) (lf 53331750412305) (lf 3227941)) (node (node (lf 47830836371463) (lf 15436054630) (lf 47830836371463) (lf 47830836371463)) (lf 63225878454323) (lf 53332287348821) (lf 3318163)) (node (lf 102815008776331) (lf 101717040857256) (lf 1876195) (lf 9664692240))) (node (node (node (lf 40133852274697) (lf 1015843) (lf 40133852274697) (lf 40133852274697)) (lf 368681) (lf 14564335817) (lf 68727597867061)) (node (node (lf 6493974569610265067656) (lf 1015875) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315234859) (lf 133605092925651) (lf 3359031)) (node (lf 118209782210711) (lf 6863008549520194945170) (lf 1794139) (lf 3244397)) (node (lf 86322065875085) (lf 103366643826858) (lf 127558852821158) (lf 133051108442136))) (node (node (node (lf 5033385995) (lf 11677958190) (lf 5033385995) (lf 5033385995)) (lf 100617059377319) (lf 128657491853515) (lf 3187075)) (node (node (lf 5570453523) (lf 128657222615126) (lf 5570453523) (lf 5570453523)) (lf 3288719403) (lf 7852433491) (lf 3506497)) (node (lf 119309428007061) (lf 12416622741) (lf 53332555816989) (lf 3424633)) (node (lf 17044242358287) (lf 103916332548268) (lf 130307900334251) (lf 15369207836))) (node (node (node (lf 9887797121271134789642) (lf 12482797626) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 3288670217) (lf 13758980237) (lf 3424537)) (node (node (lf 117108257235091) (lf 16241279072) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 1761367) (lf 3539279)) (node (lf 50029859659795) (lf 101167352037526) (lf 1585320401323098192) (lf 9663963152)) (node (lf 53328528793629) (lf 1679561) (lf 876623) (lf 15369224222))))) (node (node (node (node (node (lf 1138823) (lf 10604216350) (lf 1138823) (lf 1138823)) (lf 53328528793617) (lf 125358554317000) (lf 1648375744579616814)) (node (node (lf 1171471) (lf 12483076154) (lf 1171471) (lf 1171471)) (lf 11879653543) (lf 8707854109071898132620) (lf 3391773)) (node (node (lf 954862087519273109) (lf 15704342629) (lf 954862087519273109) (lf 954862087519273109)) (lf 35737416572945) (lf 1540279456911376406) (lf 3359063)) (node (lf 87421711769747) (lf 35737953558553) (lf 1859683) (lf 9664200720))) (node (node (node (lf 9597689991) (lf 786467) (lf 9597689991) (lf 9597689991)) (lf 88521290481808) (lf 4899528713) (lf 133605898215603)) (node (node (lf 96217938911371) (lf 16241279040) (lf 96217938911371) (lf 96217938911371)) (lf 129205167038635) (lf 114912656949392) (lf 3309863)) (node (node (lf 87421443301511) (lf 16241361010) (lf 87421443301511) (lf 87421443301511)) (lf 92487031319405306755432466) (lf 66526426882121) (lf 3514795)) (node (lf 6862900449933387776138) (lf 32439015923739) (lf 7047274595) (lf 100065759117336))) (node (node (node (lf 110511187435657) (lf 11677491246) (lf 110511187435657) (lf 110511187435657)) (lf 1482915) (lf 8560262142083443769480) (lf 66528305946681)) (node (node (lf 7674638256168252833928) (lf 1876046) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315365933) (lf 133605361377491) (lf 3359035)) (node (lf 7896026205551422750854) (lf 7852171315) (lf 121510733439179) (lf 3309935)) (node (lf 121506840682637) (lf 35738222026805) (lf 13282128667113555558440) (lf 10940022812))) (node (node (node (lf 10403045515) (lf 117659958689846) (lf 10403045515) (lf 10403045515)) (lf 127004935774343) (lf 7315497035) (lf 3449251)) (node (node (lf 10403111059) (lf 14630559834) (lf 10403111059) (lf 10403111059)) (lf 3154468879) (lf 6241820693) (lf 3227973)) (node (lf 7969714099905612644488) (lf 1499191) (lf 68725987057693) (lf 3219847)) (node (lf 88521357615255) (lf 1441187618913452080) (lf 1062978719843958954) (lf 10469998620)))) (node (node (node (node (lf 1335435) (lf 12215148598) (lf 1335435) (lf 1335435)) (lf 35736342732817) (lf 56630687899719) (lf 1941681)) (node (node (lf 43432789811215) (lf 133053390143546) (lf 43432789811215) (lf 43432789811215)) (lf 12416589993) (lf 5302214727) (lf 3408159)) (node (node (lf 30238650343447) (lf 983141) (lf 30238650343447) (lf 30238650343447)) (lf 97318524493969) (lf 118211661586583) (lf 3539287)) (node (lf 102814874558611) (lf 66524816023605) (lf 1053968771944571042) (lf 119856431841296))) (node (node (node (lf 11208351879) (lf 15436374118) (lf 11208351879) (lf 11208351879)) (lf 417827) (lf 7047159881) (lf 133605831098546)) (node (node (lf 783713206178758790) (lf 14362001475) (lf 783713206178758790) (lf 783713206178758790)) (lf 129204361715851) (lf 63228026216531) (lf 3359023)) (node (lf 118207768879239) (lf 102816485367955) (lf 66526963769417) (lf 3309923)) (node (lf 8043618171440365453450) (lf 11584825526706189451290) (lf 57731273252903) (lf 10201186328))) (node (node (node (lf 900812294652502150) (lf 11677728814) (lf 900812294652502150) (lf 900812294652502150)) (lf 1482925) (lf 58829979639883) (lf 1693419987324829752)) (node (node (lf 3422724115) (lf 983118) (lf 3422724115) (lf 3422724115)) (lf 15906218155) (lf 981902380739747986) (lf 3506491)) (node (lf 84628054144109948558278664) (lf 4094074901) (lf 120960977617050) (lf 3424627)) (node (lf 6936696433977169445004) (lf 68723570860061) (lf 1049465172316979368) (lf 10469507100))) (node (node (node (lf 13624369291) (lf 15369420854) (lf 13624369291) (lf 13624369291)) (lf 127005875298439) (lf 7315628109) (lf 3211529)) (node (node (lf 14161240211) (lf 133055537627226) (lf 14161240211) (lf 14161240211)) (lf 97318524477583) (lf 16443416787) (lf 3162439)) (node (lf 7969822190145161560200) (lf 1396146124410372118) (lf 121510666338508) (lf 3441021)) (node (lf 87971601793174) (lf 581699) (lf 68726792478765) (lf 102265185058846)))) (node (node (node (node (lf 1006706695) (lf 1335360) (lf 1006706695) (lf 1006706695)) (lf 53328528744465) (lf 118210990497927) (lf 129757943038128)) (node (node (lf 25840603750407) (lf 639040) (lf 25840603750407) (lf 25840603750407)) (lf 15637881001) (lf 1712209) (lf 3522847)) (node (node (lf 30238650327059) (lf 128658296356966) (lf 30238650327059) (lf 30238650327059)) (lf 11879653521) (lf 118761685827734) (lf 3490139)) (node (lf 120409073885339) (lf 66524279021593) (lf 860261) (lf 128652524994576))) (node (node (node (lf 13356032135) (lf 16241680498) (lf 13356032135) (lf 13356032135)) (lf 1466531) (lf 14564270279) (lf 66528306159669)) (node (node (lf 82209907429036952849055752) (lf 15704342595) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8633913990596238000266) (lf 102157552558725185994768402) (lf 3277107)) (node (lf 118209782145171) (lf 133603213631667) (lf 119311441666201) (lf 3228009)) (node (lf 85837127663781805736280076) (lf 103916399583387) (lf 128108608413863) (lf 15369175064))) (node (node (node (lf 2885787659) (lf 128654538260526) (lf 2885787659) (lf 2885787659)) (lf 1368103) (lf 120410282221707) (lf 1711436585662906428)) (node (node (lf 5570224147) (lf 14362124374) (lf 5570224147) (lf 5570224147)) (lf 15906349229) (lf 1744981) (lf 3408193)) (node (lf 119307280507017) (lf 12148170901) (lf 53332555817045) (lf 3252619)) (node (lf 8117414155484147122316) (lf 68723839311901) (lf 7315742763) (lf 119857237147676))) (node (node (node (lf 42332338626571) (lf 12214796342) (lf 42332338626571) (lf 42332338626571)) (lf 1384489) (lf 14027432139) (lf 3178773)) (node (node (lf 10182981059645553156114) (lf 1876064) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 96768768688270) (lf 14564368533) (lf 3391821)) (node (lf 50029859676187) (lf 828762948696850582) (lf 53332555800657) (lf 83572547584016)) (node (lf 1318945) (lf 630857) (lf 15906726061) (lf 117658348077086)))) (node (node (node (node (lf 2617368583) (lf 14362001443) (lf 2617368583) (lf 2617368583)) (lf 88521357631633) (lf 126457260597382) (lf 1666395641519816754)) (node (node (lf 96216999387275) (lf 827456) (lf 96216999387275) (lf 96216999387275)) (lf 102816082665643) (lf 53331750395921) (lf 3260709)) (node (node (lf 47832447049751) (lf 133056611369066) (lf 47832447049751) (lf 47832447049751)) (lf 63225878470707) (lf 66526426882133) (lf 3375457)) (node (lf 120407194820747) (lf 101717040857240) (lf 1908965) (lf 85772107743256))) (node (node (node (lf 9740205152083120300038) (lf 1335420) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 434221) (lf 15638077641) (lf 112434528969722038816768052)) (node (node (lf 7674566190327676371080) (lf 14362001486) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094042157) (lf 118211795902611) (lf 3408183)) (node (lf 118209782145159) (lf 8929043885775664726162) (lf 1558296054712647754) (lf 3309933)) (node (lf 121506572230805) (lf 103366643826842) (lf 1044962122311188646) (lf 10201530392))) (node (node (node (lf 9597722763) (lf 102266795671606) (lf 9597722763) (lf 9597722763)) (lf 96218610196615) (lf 119860459298954) (lf 3227907)) (node (node (lf 10134659219) (lf 133055269191766) (lf 10134659219) (lf 10134659219)) (lf 26941189316623) (lf 5704933397) (lf 3522881)) (node (lf 119307817394313) (lf 16443187381) (lf 68725718605901) (lf 3449251)) (node (lf 1288047087694594070) (lf 103916332482716) (lf 130307900137643) (lf 126454307012636))) (node (node (node (lf 86321394720907) (lf 12482887738) (lf 86321394720907) (lf 86321394720907)) (lf 7046832169) (lf 14832771277) (lf 3490073)) (node (node (lf 99516339658901) (lf 983136) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622125) (lf 48934106587159) (lf 3162451)) (node (lf 32437673615371) (lf 100617260679318) (lf 1585320401323098144) (lf 10939924496)) (node (lf 18144022437905) (lf 1745097) (lf 876591) (lf 126454441230366))))) (node (node (node (node (node (lf 1204359) (lf 11677319203) (lf 1204359) (lf 1204359)) (lf 53330676293663) (lf 1630279) (lf 1941737)) (node (node (lf 17043571204107) (lf 15369453626) (lf 17043571204107) (lf 17043571204107)) (lf 12416524455) (lf 5436465227) (lf 3490077)) (node (node (lf 1237015) (lf 15705350250) (lf 1237015) (lf 1237015)) (lf 11215841098488869093392) (lf 1540278906820018198) (lf 3408215)) (node (lf 87421711769739) (lf 66524816023607) (lf 106993846205060452603936802) (lf 9664225296))) (node (node (node (lf 11208302727) (lf 1335392) (lf 11208302727) (lf 11208302727)) (lf 88521156264080) (lf 5973352521) (lf 134156727894226)) (node (node (lf 96217938911367) (lf 983104) (lf 96217938911367) (lf 96217938911367)) (lf 129204227498123) (lf 1728595) (lf 3244331)) (node (node (lf 100615985504407) (lf 1015928) (lf 100615985504407) (lf 100615985504407)) (lf 102816619602099) (lf 66526426882073) (lf 3539297)) (node (lf 8043492070650799079562) (lf 1414163272303001642) (lf 57731273482279) (lf 102264782405656))) (node (node (node (lf 110512261177481) (lf 11677581358) (lf 110512261177481) (lf 110512261177481)) (lf 1417385) (lf 1663051) (lf 1693419988130267224)) (node (node (lf 1204243) (lf 15435874382) (lf 1204243) (lf 1204243)) (lf 7315234829) (lf 120410953375891) (lf 3391803)) (node (lf 1253401) (lf 4094107701) (lf 120410684874907) (lf 3482023)) (node (lf 121508719763613) (lf 35738222026797) (lf 15638257865) (lf 95667980976156))) (node (node (node (lf 11476787339) (lf 119858981978166) (lf 11476787339) (lf 11476787339)) (lf 100617059360903) (lf 6241787981) (lf 3514795)) (node (node (lf 12013723795) (lf 15369715802) (lf 12013723795) (lf 12013723795)) (lf 3154436111) (lf 7852433429) (lf 3260741)) (node (lf 7969822190145161576596) (lf 1396146674501828646) (lf 105180088500219139439820828) (lf 3375485)) (node (lf 88521357615247) (lf 1441187618913452064) (lf 129758144315562) (lf 10940039198)))) (node (node (node (node (lf 1335443) (lf 12482723875) (lf 1335443) (lf 1335443)) (lf 53328528777233) (lf 56630687948871) (lf 1908945)) (node (node (lf 43433863553039) (lf 12483231802) (lf 43433863553039) (lf 43433863553039)) (lf 11879653513) (lf 5302214671) (lf 3440927)) (node (node (lf 47830836387863) (lf 1876088) (lf 47830836387863) (lf 47830836387863)) (lf 11879702697) (lf 118761685926086) (lf 3359067)) (node (lf 120407060603027) (lf 35737953443865) (lf 1089997568963535010) (lf 9664462864))) (node (node (node (lf 13355835527) (lf 15704342563) (lf 13355835527) (lf 13355835527)) (lf 811043) (lf 5973286921) (lf 2007157)) (node (node (lf 1187857) (lf 14630469699) (lf 1187857) (lf 1187857)) (lf 129205167022219) (lf 50033618214931) (lf 3211569)) (node (lf 118209782161559) (lf 133603213615283) (lf 66526963769369) (lf 3342691)) (node (lf 8043618172539877081226) (lf 1414162721943142426) (lf 6913024071) (lf 117657945423896))) (node (node (node (lf 900812294652559497) (lf 11677769774) (lf 900812294652559497) (lf 900812294652559497)) (lf 1876141) (lf 50033081278475) (lf 68727329235005)) (node (node (lf 5570207763) (lf 1015886) (lf 5570207763) (lf 5570207763)) (lf 12685025453) (lf 1089988771796639890) (lf 3522875)) (node (lf 84628054252200188107210772) (lf 7852171285) (lf 120960977551514) (lf 3506547)) (node (lf 8117288054694580748428) (lf 68723839311925) (lf 1925227) (lf 10469531676))) (node (node (node (lf 13624500363) (lf 126456051843126) (lf 13624500363) (lf 13624500363)) (lf 6715398561535624495238) (lf 6241755149) (lf 3178765)) (node (node (lf 14161436819) (lf 14630715482) (lf 14161436819) (lf 14161436819)) (lf 96218744414351) (lf 14295916693) (lf 3342663)) (node (lf 1269787) (lf 101717107957927) (lf 121510666338460) (lf 3506557)) (node (lf 87971601793166) (lf 614467) (lf 68726792233005) (lf 10603724830)))) (node (node (node (node (lf 1543577607) (lf 1335363) (lf 1543577607) (lf 1543577607)) (lf 53330676293657) (lf 127007083520135) (lf 1990771)) (node (node (lf 43432789794823) (lf 14362001472) (lf 43432789794823) (lf 43432789794823)) (lf 8560118009301034123400) (lf 53331750412365) (lf 3178789)) (node (node (lf 47830836371475) (lf 133056342933606) (lf 47830836371475) (lf 47830836371475)) (lf 1466419) (lf 118211594469526) (lf 3539291)) (node (lf 102815008776339) (lf 101717107974297) (lf 893029) (lf 133050571571216))) (node (node (node (lf 7305658333200028598407) (lf 983075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1859747) (lf 15638012103) (lf 68727329415221)) (node (node (lf 114908697059465) (lf 16241279043) (lf 114908697059465) (lf 114908697059465)) (lf 3288703019) (lf 102158438020455122562727954) (lf 3309875)) (node (lf 100615985488007) (lf 133602945163411) (lf 119311374647496) (lf 3309929)) (node (lf 103914654638235) (lf 102816351084699) (lf 127008828350631) (lf 126454038577176))) (node (node (node (lf 1812062219) (lf 133052584837166) (lf 1812062219) (lf 1812062219)) (lf 30239724216359) (lf 129206375243915) (lf 1711436585126035516)) (node (node (lf 3422773267) (lf 15369683030) (lf 3422773267) (lf 3422773267)) (lf 8707709976289488486540) (lf 5973385299) (lf 3440961)) (node (lf 119307817394325) (lf 16443154611) (lf 53332555817037) (lf 3375481)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 59930565173323) (lf 10469769244))) (node (node (node (lf 24740957921293) (lf 12214829110) (lf 24740957921293) (lf 24740957921293)) (lf 3288670247) (lf 14832738507) (lf 3277077)) (node (node (lf 86321931657363) (lf 15435874400) (lf 86321931657363) (lf 86321931657363)) (lf 96768768655502) (lf 16443482325) (lf 3359055)) (node (lf 50031738724379) (lf 101167352135846) (lf 53332555735073) (lf 85771570872336)) (node (lf 18144022470681) (lf 696397) (lf 1067481769849749676) (lf 119857371365406)))) (node (node (node (node (lf 2617434119) (lf 14362632278) (lf 2617434119) (lf 2617434119)) (lf 88521357598865) (lf 1646665) (lf 1666395641519685682)) (node (node (lf 87420906365063) (lf 1876032) (lf 87420906365063) (lf 87420906365063)) (lf 96218878664843) (lf 53331750363153) (lf 3309861)) (node (node (lf 87421443301523) (lf 15704457322) (lf 87421443301523) (lf 87421443301523)) (lf 63225610002451) (lf 53332287348809) (lf 3408225)) (node (lf 120409073901723) (lf 101717040758936) (lf 1941733) (lf 86871619387416))) (node (node (node (lf 84122371432583) (lf 100067235512366) (lf 84122371432583) (lf 84122371432583)) (lf 10773348927599370633250) (lf 15638143177) (lf 112434676543674628493180980)) (node (node (lf 7674638247921714299016) (lf 14630469710) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288702989) (lf 133605361361107) (lf 3424567)) (node (lf 6715326495144419672198) (lf 8929061900174174208146) (lf 1558296054712647706) (lf 3342701)) (node (lf 103914386186381) (lf 103366643761306) (lf 127558852591782) (lf 10201563160))) (node (node (node (lf 10403029131) (lf 12214337590) (lf 10403029131) (lf 10403029131)) (lf 127005338443943) (lf 128656552321162) (lf 3293443)) (node (node (lf 10403094675) (lf 14362280022) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 6241853525) (lf 3547567)) (node (lf 119309428072601) (lf 12685058197) (lf 68725718605853) (lf 3506553)) (node (lf 1288047087694594062) (lf 103915929829532) (lf 129207851638955) (lf 128653330300956))) (node (node (node (lf 95118293082253) (lf 117660227125306) (lf 95118293082253) (lf 95118293082253)) (lf 3825541129) (lf 15906513101) (lf 3522841)) (node (node (lf 117108525703317) (lf 1015904) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622121) (lf 1540279456911474758) (lf 3277139)) (node (lf 50029859659787) (lf 1515577) (lf 1585320401323032608) (lf 95667175669776)) (node (lf 35736342749209) (lf 1876169) (lf 843855) (lf 128653464518686))))) (node (node (node (node (node (lf 1335431) (lf 11678277678) (lf 1335431) (lf 1335431)) (lf 35736342732825) (lf 47834058006599) (lf 15906709681)) (node (node (lf 17043571204103) (lf 126456320278586) (lf 17043571204103) (lf 17043571204103)) (lf 11342766217) (lf 5436465223) (lf 3522845)) (node (node (lf 17044108140563) (lf 16241279077) (lf 17044108140563) (lf 17044108140563)) (lf 97318524526737) (lf 119311441748167) (lf 3424599)) (node (lf 102815008792731) (lf 66524279136281) (lf 106994141370980030466244642) (lf 9664315408))) (node (node (node (lf 13355786375) (lf 1876131) (lf 13355786375) (lf 13355786375)) (lf 319523) (lf 7047094345) (lf 134156727894194)) (node (node (lf 711647915559436422) (lf 1015872) (lf 711647915559436422) (lf 711647915559436422)) (lf 102816082649227) (lf 50033618231379) (lf 3309867)) (node (lf 118208171548823) (lf 100617462112403) (lf 66526963769429) (lf 3162467)) (node (lf 8043618172539944263826) (lf 1414163272303001626) (lf 7047274567) (lf 10201071640))) (node (node (node (lf 110512261243017) (lf 117659421818926) (lf 110512261243017) (lf 110512261243017)) (lf 1482921) (lf 50033081294923) (lf 1693419988130267192)) (node (node (lf 1543675923) (lf 15704342606) (lf 1543675923) (lf 1543675923)) (lf 11879686315) (lf 133605092909203) (lf 3440955)) (node (lf 48929945346057) (lf 3825639445) (lf 120960977617098) (lf 3359091)) (node (lf 121508719730837) (lf 35738222026781) (lf 15638257833) (lf 100066027552796))) (node (node (node (lf 13624270987) (lf 12214599734) (lf 13624270987) (lf 13624270987)) (lf 127005875364007) (lf 7315529805) (lf 3547567)) (node (node (lf 14161207443) (lf 126458467762266) (lf 14161207443) (lf 14161207443)) (lf 11142049619144025096206) (lf 14564368595) (lf 3293509)) (node (lf 7969822186296669536392) (lf 1396146674501828630) (lf 121510733455517) (lf 3391869)) (node (lf 720663361889681550) (lf 1441187618913386528) (lf 129207784521898) (lf 95668115193886)))) (node (node (node (node (lf 89070240874630) (lf 12483584058) (lf 89070240874630) (lf 89070240874630)) (lf 53330676293661) (lf 98531217785703672605851654) (lf 1908913)) (node (node (lf 25840603750411) (lf 12483264570) (lf 25840603750411) (lf 25840603750411)) (lf 15637815465) (lf 5302181903) (lf 3473695)) (node (node (lf 30238247673863) (lf 1015909) (lf 30238247673863) (lf 30238247673863)) (lf 11879702673) (lf 118761685926038) (lf 3391835)) (node (lf 102814874558603) (lf 66524816023593) (lf 1089999767986790562) (lf 9664503824))) (node (node (node (lf 11208417415) (lf 15704809578) (lf 11208417415) (lf 11208417415)) (lf 1368227) (lf 7047028745) (lf 68727597867123)) (node (node (lf 82209907429036952849072140) (lf 786499) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 6862972516324592599178) (lf 63227757748243) (lf 3244337)) (node (lf 100615985488019) (lf 133602810945683) (lf 66526426767385) (lf 3178857)) (node (lf 1286173) (lf 103916399648939) (lf 128108608643271) (lf 119856968712216))) (node (node (node (lf 1138699) (lf 15369355310) (lf 1138699) (lf 1138699)) (lf 1876149) (lf 99740291179273090748661770) (lf 1711436585663037532)) (node (node (lf 1812127763) (lf 119861129461846) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 1089990970819895442) (lf 3350935)) (node (lf 84628054252200188107210760) (lf 12416622771) (lf 120410617757850) (lf 3539315)) (node (lf 8117414157133615939732) (lf 35738221912093) (lf 7315742819) (lf 10469621788))) (node (node (node (lf 7453250302387237781643) (lf 128655075131446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8486285992611741450374) (lf 7315496973) (lf 3457297)) (node (node (lf 7748434236364146507923) (lf 14630748250) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 96768768688294) (lf 14832836821) (lf 3162443)) (node (lf 17044376608779) (lf 101717107957911) (lf 121510666272924) (lf 3539325)) (node (lf 87971601760398) (lf 680003) (lf 13429720636300764741676) (lf 10603749406)))) (node (node (node (node (lf 2617319431) (lf 639011) (lf 2617319431) (lf 2617319431)) (lf 53330676293649) (lf 127008023044231) (lf 64329148424243)) (node (node (lf 43433863667727) (lf 14630469696) (lf 43433863667727) (lf 43433863667727)) (lf 1400875) (lf 53331750412361) (lf 3195173)) (node (node (lf 30238650327047) (lf 15436021862) (lf 30238650327047) (lf 30238650327047)) (lf 32439284441139) (lf 1777753) (lf 3244381)) (node (lf 120407194820755) (lf 101717107875993) (lf 958565) (lf 9664659472))) (node (node (node (lf 22541666230281) (lf 1335416) (lf 22541666230281) (lf 22541666230281)) (lf 368675) (lf 13490512009) (lf 68727597867093)) (node (node (lf 97317584773257) (lf 983107) (lf 97317584773257) (lf 97317584773257)) (lf 3020251149) (lf 120410953392339) (lf 3326259)) (node (lf 118208171532423) (lf 133603213598867) (lf 119311240331416) (lf 3342697)) (node (lf 121506840682651) (lf 846779546229620890) (lf 127558852821190) (lf 128653061865496))) (node (node (node (lf 2885902347) (lf 11677925422) (lf 2885902347) (lf 2885902347)) (lf 88859811084653856798556166) (lf 129207314768011) (lf 3162371)) (node (node (lf 5570256915) (lf 126458199326806) (lf 5570256915) (lf 5570256915)) (lf 1433647) (lf 6241820755) (lf 3473729)) (node (lf 119307280490633) (lf 12685090997) (lf 68725987057755) (lf 3408249)) (node (lf 1302559) (lf 103916399599773) (lf 130307900334283) (lf 10469810204))) (node (node (node (lf 42333143965709) (lf 12482773050) (lf 42333143965709) (lf 42333143965709)) (lf 3825606697) (lf 15906480331) (lf 3375385)) (node (node (lf 99516071190675) (lf 15704342624) (lf 99516071190675) (lf 99516071190675)) (lf 96218677297294) (lf 14832803989) (lf 3457359)) (node (lf 32437673615379) (lf 101167352135830) (lf 53332287299617) (lf 86871082516496)) (node (lf 35736342749213) (lf 11953940565911115726914) (lf 876647) (lf 10603986974)))) (node (node (node (node (lf 4764917767) (lf 14630469667) (lf 4764917767) (lf 4764917767)) (lf 88521223381137) (lf 5436416071) (lf 1666395090623021106)) (node (node (lf 96216999387271) (lf 15435874368) (lf 96216999387271) (lf 96216999387271)) (lf 129204361732267) (lf 14027432081) (lf 3326245)) (node (node (lf 100615582834835) (lf 15704490090) (lf 100615582834835) (lf 100615582834835)) (lf 92484965266054652776169490) (lf 66526963769431) (lf 3440993)) (node (lf 120409073868947) (lf 101716906541208) (lf 2007269) (lf 10939990040))) (node (node (node (lf 92918464454791) (lf 102266258800686) (lf 92918464454791) (lf 92918464454791)) (lf 1384611) (lf 14564270217) (lf 134706483601589)) (node (node (lf 7674638256168252850316) (lf 786510) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315267629) (lf 120410819158163) (lf 3506487)) (node (lf 7895918115861830975622) (lf 1482805) (lf 1558296054712582170) (lf 3244399)) (node (lf 103914654638229) (lf 102816283967642) (lf 127008761233574) (lf 86871887822876))) (node (node (node (lf 11476770955) (lf 12214362166) (lf 11476770955) (lf 11476770955)) (lf 100616656707719) (lf 128657491845258) (lf 3326211)) (node (node (lf 12013707411) (lf 14362312790) (lf 12013707411) (lf 12013707411)) (lf 3288719375) (lf 7852466261) (lf 3178821)) (node (lf 119309428007049) (lf 16443220149) (lf 68725987057749) (lf 3539321)) (node (lf 1288047087694561294) (lf 35738222010417) (lf 129758144512202) (lf 133051376877596))) (node (node (node (lf 112710479126669) (lf 119859250413626) (lf 112710479126669) (lf 112710479126669)) (lf 7046897705) (lf 14027432077) (lf 3244315)) (node (node (lf 954862087250813074) (lf 15435874405) (lf 954862087250813074) (lf 954862087250813074)) (lf 35737416622097) (lf 12617969311018801217558) (lf 3293523)) (node (lf 50031738740763) (lf 35737953558581) (lf 1585320401054597152) (lf 100065222246416)) (node (lf 53328528793625) (lf 1745101) (lf 843823) (lf 133051511095326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a22493c4390805 0x24a636886898ee2 0x14b43da492b83b6 0x24be3b886d0925b) (w 0x76a498c92907cd 0x199c36d493382fe 0x23d249ac3e90db7 0x1b62496c917125a)) (q (w 0x24de34883e90cca 0x1b5449cc75b0eb1 0x24f61f486471277 0x100a49fc5890b6d) (w 0x1dc435549418a66 0x250e3ad871e8d57 0x251e2bf89458eb2 0x8142bf49498c92))) (q (q (w 0x2536344871a9297 0x19224a7c7710ea9 0x1dc436149518722 0x1a724a9c71b0d87) (w 0x255611e86e70e32 0x24ec1f4495787ee 0x253c35c49598c92 0x256e1be8376929f)) (q (w 0xcd431585b506f5 0x1a4e333869292bb 0xa5c2f0495f83ba 0x258e15482f692c3) (w 0xde24b2c33306ed 0x13f24b3c12904ca 0x38c0f64969880a 0xaa43f5496b83de)))) (q (q (q (w 0x4ac289496d8fce 0x25c60cb854a92df 0xdd24b9c17f03b9 0x25d613085bd0526) (w 0x25de10282010f19 0x3a4bcc2690b79 0x1ac24bdc233066e 0xc8434a86b18ec2)) (q (w 0x4e40f84321847a 0x25fe1c2836492fb 0x12e428784f10c49 0x10d42d985ca9303) (w 0x26161e483e29307 0x12a4c3c35b0c81 0x10e42894989804a 0x10c420d498b8862))) (q (q (w 0xbcc03385e4931b 0xa7c18485f3131f 0x7fc08581de9323 0x26561a783389327) (w 0xe944cbc6c30da1 0x8141e483e51333 0x1c5c3a986e29337 0x16e22b2c56507ee)) (q (w 0x24a40ef471784ce 0x1da438e499d87ce 0x26862be899f8ece 0x7aa4d1c12703dd) (w 0x26963f38847024e 0x7ac092812710c5 0x7ac09388ba934f 0x26ae40e800e9353))))) (q (q (q (q (w 0x202c4d6c0a3001d 0x26b442c49af907a 0x19a43b249ad9076 0x26ce39187209363) (w 0x26de2be89b58db2 0x1af237bc7450ded 0x1af61b486638cc6 0x1b4a4dcc94d0af9)) (q (w 0xf9c4ddc7670ed2 0x6340c8800e937b 0x27063b8870c937f 0x199436549c38e36) (w 0x1b163b486c4938b 0x271438949c78d16 0x203c4df887e938b 0x2086410800e937f))) (q (q (w 0x26fc0c9818b031e 0x27264e08764937f 0x3a4e5c9b707cd 0x204c00749cd9076) (w 0x2096412800e9027 0x614407c80f001d 0x1d0434d49cf8306 0x2746078823d0cea)) (q (w 0x14324a0c5311281 0x26d41f349d38986 0x6a400481a693ab 0x6a6413800e834f) (w 0xda2413c7710d71 0x49c4d549d7929e 0x276e49d864893b3 0xe9a4eec8270da1)))) (q (q (q (w 0x199435f49df862a 0x278e348836913c3 0x1a344f2c75b0e0d 0x1c0a4f4c50313cf) (w 0x27ae3aa87038ee2 0xdaa4f6c6630d19 0x3a4f7c69113c2 0xe1446e480b9016)) (q (w 0xdea4f8c89510c6 0x147c43949f384ce 0x1c6a4fac86710c6 0x1da43b349f78e06) (w 0x1996332869093f3 0x219c44c838511f5 0x235440e82508d23 0x27ee36f83f6903b))) (q (q (w 0x20ee488883b04a1 0x198611e86610d3d 0x1a7e1fb834712a9 0x7aa4aac0a303d9) (w 0x27fe0ca89fd823a 0x1664500c59f0c4d 0xeec03483b89407 0x281e262850e940b)) (q (w 0x2826117823306f5 0x7c2505c2a905dd 0x283e0cc8a0d8146 0x3a508c2a90bc9) (w 0x1b1435d4a1381d2 0x285e1b583a7142b 0x7aa50cc5890bc1 0x1dc437a4a1b832e)))))) (q (q (q (q (q (w 0x28763b4870e8deb 0x16243154a1f8e0a 0x288e255853c9443 0x289612e85c70b79) (w 0xd7427b81c70201 0x289e4f481de838f 0x16f2514c5f910a5 0x99c17b4a2b84ce)) (q (w 0x1fec2fe87f0945b 0x1fc42fc87fc945f 0xf241e387e29463 0x1f141e988589467) (w 0x1f741e9891e946b 0x28e63008892946f 0x24dc0ef4a3b9082 0x28fe403800e947b))) (q (q (w 0x227a504ca09001d 0x290e4498a418bfa 0x291645d85fd11ad 0x40240cc819001d) (w 0x5cc470410186a6 0x167c3124a478faa 0xa9c1794a498b32 0x293625d850e9497)) (q (w 0x8bc1374a4f8a62 0x47c198837684df 0x211c28f885694a3 0x212c2fd88f694a7) (w 0x23f42ae88e094ab 0x17142214a578faa 0x296e16985e494b3 0x91c1cd4a5d8592)))) (q (q (q (w 0x1d6c3a5439b873a 0x2e23a5c6c7073b 0x1d1a52fc05f00ca 0x298636887718ee2) (w 0x49c531c21903d5 0x914125839894cb 0x153c23a845c94cf 0x7141ee4a698a96)) (q (w 0x29b64dd83e494d7 0x26ec3294a6f8ca6 0x29ce3b486ba94e3 0x26c43a34a758e92) (w 0x16024d8c6530e8f 0x60c0f54581928a 0x29e6149844294ef 0x29ee09b8131001d))) (q (q (w 0xeea53ec59d0be9 0xe9a53fc34f06ae 0x195a540c3e5132e 0x434a8a838ec2) (w 0x17043234a85847a 0x18c63188648950f 0x2002544c52d0c91 0x1da43a44a8b8c5e)) (q (w 0x2a363b887548e93 0x2a3e30d8a7506d5 0x122548c1971025 0xe144504049887e) (w 0x2a2c401443f923a 0x196432b80009517 0x19a435c83668caf 0x1ae6317861c8cb3))))) (q (q (q (q (w 0x192a549c1971049 0xaca54ac369129e 0x2a5e17b82f5058e 0xbda54cc4e90ae1) (w 0x2a5e54b822f0462 0x2a6e1c183850f75 0xf9454ec9970751 0x20f41c28840953f)) (q (w 0x2a8e0ce854a9543 0x1952333c6670d99 0x18bc32946cd8bd2 0x2a9e54d8892954b) (w 0x1604544c3871511 0x16642c645818a5a 0x1b0c3b2458d846a 0x179a555c3a71553))) (q (q (w 0x194a556c06900d6 0x19c2f34aab9556 0xf1c4494aaf80ca 0x2ace4a2864a9563) (w 0xbca55ac03305e9 0x28541b24ab78552 0x2ae61c287ec942b 0x2aee034806503d9)) (q (w 0x2af61f289dd06cd 0xbca55fc19f0a95 0xbca560c2c9059a 0xc6c1d34ac38506) (w 0x1bee3b086fa958b 0x1d843774ac78dbe 0x2b2631788cc8ddf 0xda22ddc5c10b75)))) (q (q (q (w 0xe1c4524acb84a6 0x2b3e219841a959b 0x153a568c5150a1e 0xf2c3e54ad38986) (w 0x275e4eb864695ab 0x2b5e179806903d9 0x2b6601780330a29 0x143c56dc4ef0805)) (q (w 0x21724c5c47b1316 0x2b761be838706f2 0x2172539ca730e1d 0x9141cf4adf8636) (w 0x2b8e274840295c3 0x1872572c0eb03d5 0xaac17b49b19362 0xddc142826e95cf))) (q (q (w 0x3a574c37b04df 0x1d9432a479f8f3e 0x2a0c36f46698cd2 0x190236fc3f70002) (w 0x8fc0074a8386be 0x2bae04c81ec847f 0xefa576c33306f5 0x16642c54aef8666)) (q (w 0x92402284028b17 0x2bc62198418808b 0x15ba4eac9d50af5 0x143a2b6c56d07fe) (w 0x25044b7456f8986 0x2bd627a862495e7 0x143a57bc4bd0a96 0x255a57cc5150866))))))) (q (q (q (q (q (q (w 0xe3c272846f058a 0x6cc32986550716 0x1a043b283e50362 0x25342bd42c58da2) (w 0x153c23a854a95f7 0x2bfe199862a95fb 0xdda580c5b50b19 0x1da43454b03864e)) (q (w 0xe9c4e381dc960b 0x53a583c3c90402 0xd9a01bc0370726 0x12ac18d853d14e6) (w 0x111c22686de8727 0xf4c0b982c4888f 0x10c42de4a7383ee 0x271c1d4443b8876))) (q (q (w 0xd9c4f681de9613 0x2c361e983e49617 0x17d24edc9db07c9 0x6741dd45f58902) (w 0x14ec334870c961f 0x153c2ee83be8cd3 0x27dc2bf4b11833a 0x2c143874b138a06)) (q (w 0x112c0b9853e8e1f 0xd541af83b8960b 0x2c5e4a6857e962b 0x22c24c8b1983ba) (w 0x2c760b881da9637 0x116a58fc21b12d5 0x14fa590c403096e 0x2b0c17b4b238aae)))) (q (q (q (w 0x14f44e1857a9587 0x1864391874c964b 0x1b3c37847138e26 0x1bc6000844f0cbe) (w 0x189a593c21d03dd 0x6240f64b298666 0x18fc2f982509657 0x26410e81e6965b)) (q (w 0x27864f08708965f 0xd9a598c5fd10a1 0x21124f6c1db13da 0x15ea599c8510bfa) (w 0x77a383c7071286 0x76a4a1c50113ce 0x27a40ed4b35962e 0xab457749e98236))) (q (q (w 0x2ce62e385b8966f 0x125c2bf4b3b84c2 0x2cfe38e857a967b 0xde25a0c2151081) (w 0xfda5a1c25f072e 0xffc22d46e98dd2 0x9441318b38968b 0x2cb61228b2c968f)) (q (w 0x1624312863f168e 0x2d2e09687a09693 0x21025a6c9bb0ca9 0x7cc0f54b4f8792) (w 0x1c26391870896a3 0x14325a9c2ad12f5 0x1b6c5864b558836 0x1b743604b578e4a))))) (q (q (q (q (w 0x1434018850e8d83 0x1c8c3b6865496b3 0xf2c1d347218e42 0x9841b5883c96b7) (w 0x9442e385b904a6 0x1d9c3b486bb0be6 0x213c40385570c9e 0x143c42581050bd2)) (q (w 0xc54278863f0c5a 0x162431288590c56 0x10642db47679666 0x1d9c59682510b8e) (w 0x201c4278b491092 0x2ccc2c486250c7e 0x151c0358a128ecf 0x18ac27a876715ee))) (q (q (w 0x2ccc2c48b490c4a 0x2d523b3c84f100e 0x25340ee4a1396b2 0x2d4c157494d8afa) (w 0x17c42014b2d80ca 0x76a3b3c84f0ece 0x1c643a84b498236 0x18f61fb863d0dce)) (q (w 0x14025aac28b06f1 0xdda5aec71f13ca 0xabc2f34b5f81ce 0x2d8e13085b896c3) (w 0x1062371c6e307ed 0x16dc5b2c5b90066 0xeea5b4c5c116cf 0x116c5b04b6b86be)))) (q (q (q (w 0x106413685be96c3 0xca41968b610006 0x16245b385c704a2 0x12f425c84eb0c4e) (w 0x201c2f985f10806 0x2ccc2c48767109e 0x2d8631686528ecf 0xfda5b6c17f0a7d)) (q (w 0xd5432046e78dce 0x1e825b7c6250c56 0x145c296850f0242 0x60c04e800e96e3) (w 0x1df40c28a7b03de 0x85c4d287e70f8a 0x201c0f98205041e 0x2b1c1fb49a589f2))) (q (q (w 0x2b1e0d0854e94f7 0xd9a386c92f0e19 0x2d5c2bd492f8236 0x177c036845a96af) (w 0xe445a54b738bc2 0xf925a5c8411542 0x2dd6325893b9276 0x294c5bbc5c10c89)) (q (w 0xeaa5bcc85716ce 0x1d643ad86c7169e 0x3c41f8b5916f2 0x2bdc0b680e9076a) (w 0xc543168297100e 0x189442c84f10c56 0x212c1ff806d08b6 0x1d9c2c485df1432)))))) (q (q (q (q (q (w 0x2aa432943ab9666 0x213c1d58b6e8eb3 0x276a1d5cb330b12 0x22c0ee48078722) (w 0x2d3e019837a9667 0x4024c4c2871311 0x8d42c5410181be 0xcf6119833c8b17)) (q (w 0x163a136c22f04d9 0x8cc19d458f846a 0xabe11882ae8677 0xac2159c2310565) (w 0x8bc13842b18462 0x260e2cd898284e3 0x261a19cc2330671 0x167c32049878b3e))) (q (q (w 0x172e2cd85ca8c83 0x2a0a4cac2331329 0x8a414c4a8389ea 0x170e2c985c28533) (w 0x18ea227c3ed089d 0x8ac191463b8b2e 0xc7e115831e8647 0x12d22f7c5950bdd)) (q (w 0xfbc25944b587de 0x95e11382568967 0x1612207c3eb081d 0x8b42c34585845a) (w 0x161e0908a4e845b 0x2d0a527c0a315cd 0x8ac1904ae78252 0x2b761c88adc8643)))) (q (q (q (w 0x111a378c3ed0de1 0x8c4596444787da 0x2d0e0038b46965b 0x232ec65d0001) (w 0x196c000465f8cbe 0x196e34a823c8003 0x8f234ac6970479 0x1a6c11e46978d32)) (q (w 0x8f634e823c8d33 0xfda34dc6e107ed 0x1bcc23843f78dca 0x1a7639f860288e3) (w 0x1a0a301c7430c05 0x1da423846838ed2 0x19e63ad867888e3 0x19ea337c7450cdd))) (q (q (w 0x1c8c342467b8e46 0x19c636e86708d0b 0x1a1a33ec6dd0cf9 0x1d8439346878dba) (w 0x1b863b086ea8dbb 0x1a52350c7610d41 0x1d8c34d46958ec6 0x1b963a987288d37)) (q (w 0x2375c7530e65 0x1d4c34b40018ea6 0x1b8e3a986e28d2f 0xfda34cc7410d31) (w 0x1c6437f43f78e82 0x197638c865c8de7 0x1aa2373c7190dcd 0x1b3c35b46a98d9e))))) (q (q (q (q (w 0x197e367865e8d6f 0x3a117c22f001d 0x8d400742438486 0x8c6118800e846b) (w 0x3a119c233001d 0x205400742418482 0x1bfe3f2800e8d9f 0x3a38cc82b001d)) (q (w 0x1f0c00747239066 0x1ca641b800e8e4f 0x3a399c82f001d 0x1c128400f8ef6) (w 0x2e0058250800f 0x1612006c00d04a1 0xfc4116425187e2 0x9462c88250845b))) (q (q (w 0x163a116c5910459 0xa244c145858b32 0x16462cf8a828b1f 0x2d0a39fc2031635) (w 0x146c37347418b3a 0x9ac19c451b8a46 0x8cc20b84ca8e87 0x5d45ad474581da)) (q (w 0xdbe1b789948ea7 0x1d6e00580070465 0x2ba23b0c3c707c9 0xf723b1c00501ce) (w 0xb2415847698592 0x1ad23bdc3bf0776 0x27ac28046b58cba 0x13a457a47c38c92)))) (q (q (q (w 0x189c275862a8fcb 0x46408a865e89d7 0xf44330481583be 0x19544e4853e9057) (w 0x20be1e5855d02ea 0x20ce09a812f0469 0x132a41bc58316d1 0x194158498381da)) (q (w 0x25a625289688563 0x2c0068007147d 0x27262528628932b 0xdda541c0050355) (w 0x28fa57ac335025e 0x18b43124b1b84d6 0x2d1e20b85149687 0x14f429f84b1088d))) (q (q (w 0x14f450f850096b7 0x287e2558525021a 0x193a3e1c1110f85 0x27e429d86190baa) (w 0x1d4c30b853c8bab 0x26f43294b698ca6 0x26f6317855d07a6 0x8ba5bdc1110a01)) (q (w 0xe1c3e14b7d8056 0x186441b86448f87 0x17bc373873a906f 0x77a5c0c2c316ff) (w 0x1cc42e14b838116 0x15745384b858d2a 0x16b430c4a71961a 0x2e2604e81ee970f)))))))) (q (q (q (q (q (q (q (w 0x143c5ac80e3147d 0x38c0358a3e9717 0x143c5ac85470a96 0x1bc25c7c4b7171b) (w 0x27e4328446388c6 0x15740ba8b689723 0x1d8e076876296d3 0x1452389c7130a75)) (q (w 0x16245984b93805a 0x26564278994972b 0x15e25cbc20f13a9 0x279438e84fd090e) (w 0x13f25ccc711143a 0x1214245857913ee 0xea25cccb990a76 0x9fc2e14b9b856a))) (q (q (w 0x2e7e2558b98973b 0x7725d0c1270a1d 0x160c30f4ba3891a 0x177c222853a974b) (w 0x2e9e1d58589094a 0x1e825d4c21507c9 0xb0c2f74bab934a 0x2d6a5d6c64f0ca6)) (q (w 0x17ba5adc1dd0032 0x17142db4baf8e72 0x2d6c4994bb18822 0x2e8c5914b5b82fe) (w 0xf5c1cb89949747 0xc7c1dd8377067e 0x1f1432f8117107a 0x5f4082883f062a)))) (q (q (q (w 0x2d6c30d816d02e6 0x27043b881dd03be 0x2eb43b787650d26 0x12942588ba10fce) (w 0x1acc39582510e26 0xfdc37386e90e72 0x121424484950dc6 0x2014421884d0aee)) (q (w 0xc7e2fe85170bf2 0x12945ac8b71147d 0xef418a82ad0c3a 0x1f9a258c5170776) (w 0x12c40b681871746 0xf0451a83c9107e 0x27043b889f90ca6 0x1c9438d871d0d26))) (q (q (w 0x2694317831f0afa 0x14b43d0884110b2 0x215c529852b0a4e 0x2eb218fc5f910a6) (w 0x1cdc39e85c307e6 0xb0c13f83450cc2 0x193c32986450c92 0x1c7438f89f91272)) (q (w 0x8545d544b18af2 0xc54128861a8aef 0x2d2c33083770e5a 0xf3413f837d1542) (w 0x194c32286490586 0x1dc44fc89390c9e 0x15ec38d871d0e3e 0x210442c862f0aee))))) (q (q (q (q (w 0x17e418f8b9f108e 0x215c402884d0bfa 0x1ace2ab8858863f 0x16245d8431f863e) (w 0x1d9c4cacb310e27 0x26962fc885310aa 0x28fc4b7c41712dd 0x21442c485df08aa)) (q (w 0x12e426384030bfa 0x214c42a884f0756 0x145c29687a10bf2 0x17e44298995134a) (w 0xc7c42b8a5310aa 0x15de2bb8840946b 0x1df401580250175 0x105c24c81f30b7e))) (q (q (w 0x1c7451f85790af6 0x287422a847908e6 0x21442c48ba70bbe 0x12e426384030bfa) (w 0x28d44d2884f0756 0x21544ca831f10aa 0x2dba22aca29063e 0xfec59889958b12)) (q (w 0xc7c42a884f0ece 0x11544238b99094a 0x2dca4d2ca29146a 0x14e41d583f9172a) (w 0x28a45cc84a510aa 0xc7c22a8847134a 0x16242ef431f946a 0xc7e359831e88ab)))) (q (q (q (w 0x12d2359c4110b79 0x34e27e850301a6 0x26963b385c5127d 0x64451ac4570a99) (w 0x2dbc2648a3f1697 0x1d9c4d283fb082a 0x17e44298589109e 0x125c53d80d296b7)) (q (w 0x12f41d54a7b890e 0x28fa5cac84f0806 0x2dbc49f84c9082a 0x11445ca83fb0b8a) (w 0x2d6c50c845500da 0x162442c85630f8a 0x17e44298551109e 0x1f9c0c4854a9733))) (q (q (w 0x19145ce86489747 0x1d7c4af87e6973b 0x152c5ce816d0312 0x13f434d84a50e62) (w 0x121c24484970aea 0x15d62a88843109a 0xde422b818d1635 0x129408285470a96)) (q (w 0x2e724afc4fd0a06 0x101c398c69b0e62 0x19241be8aa112be 0x257e4288843109a) (w 0x19c04e80e7147d 0x7b42a5854d03d6 0x85c3f3877d0312 0x26cc2bf894b03e6)))))) (q (q (q (q (q (w 0x21042ba895f0eba 0x158452988470aa2 0x1f1442b88550c5e 0x21245cc88590ac6) (w 0x17f442885f910a6 0x12945d14575863e 0x107424b88371296 0x1c7c3aa88410e62)) (q (w 0x1c144f287030e92 0x158431787c50aea 0x2e6442a88590ac6 0x154442b8843109a) (w 0x21242fe885114a6 0x157c42c4575863e 0x36425945758aea 0x1dc441bc61b0c32))) (q (q (w 0x1bec31787310eaa 0x1c4c1d5495f93f6 0x1cac1284aa18986 0x2e2a4afc6e712be) (w 0x152c22b84511282 0x177a58dc84f0a8e 0x160c5c5c5f108a2 0x129425b86190806)) (q (w 0x15fc5a087a11636 0x1d543ae87711366 0x2b642de4b41909e 0x115c0c68a3f082e) (w 0x184a5ccc5470a96 0x1cfc163877d093e 0x6240c987e7055e 0x17942a6806902da)))) (q (q (q (w 0x12dc20185f108a2 0x2d0432285c11732 0x1f144af841d092e 0x213c2b185610c5e) (w 0x13e42a88843109a 0x17e44298aa110aa 0x157c42485fd10a2 0x15d418f885710b2)) (q (w 0x13140c88a3e92bf 0x2ea5a0c5470a9a 0x4ec5a34b9988f2 0x28fc2088af29747) (w 0x213c22884570806 0x2e9c4b78b40974f 0x214c58d8b8f098a 0x1f142fe85f910a2))) (q (q (w 0x145c2a888490ac6 0x15d442c852d0f42 0x15d642b895f063e 0x2eb24afc4c31719) (w 0x1cc439c875713f2 0x1ce2371c62f0dc6 0x1bae5d68b9d0dd6 0x1c1438189f90eaa)) (q (w 0x125437184a909fa 0x17e42fe8487092e 0x17f431784b10c5e 0x210c42688590bf2) (w 0x15d44238857100a 0x1cc44f58a7a8953 0x12c624a84970bfa 0xd1413f86610e6d))))) (q (q (q (q (w 0x19143248b9d0586 0x27e43aa864f0ca6 0x129427e87050e06 0x17f425884d3132a) (w 0x2cb2258c497090e 0x7b4036809d0482 0x2d6c0c48a1908aa 0x83c10287c50fce)) (q (w 0x1c7c2bd81f31082 0x189453d80ed13ca 0x12c431686370c4e 0x213c24a84990efa) (w 0x215c4028843109a 0x214c42c8589108e 0x12a442a85750bf2 0xc7c42485fd10a2))) (q (q (w 0x9fc20e8b848963 0x19245bc82c3068a 0x213432786530c8a 0x1b8e4288857100a) (w 0x171422a84511729 0x2d0a382c93f134a 0x24e427e86e3094a 0x1c7438f870313f2)) (q (w 0x12c442c85790e36 0x1c142028589108e 0x17f442885f910a6 0x21242ba84a910aa) (w 0x2ec3be44b1863e 0x12640f9805f00ca 0x10542bc857b147e 0x1d9c38f84370862)))) (q (q (q (w 0x13f422a85e713ca 0x162425284c90a86 0x12c43f28995080a 0x214442985890e0a) (w 0x211c42785fd0bf2 0x212425488550aea 0x24e437544a9863e 0x18bc38e871f13f2)) (q (w 0x12c42bb857a8963 0x20da258c497092a 0x1ce41288bad07ea 0x196c34b86f30dba) (w 0xb0c13f8345047a 0x194c32786450c92 0x1c7c3b889f91272 0x12c42bc871b0e3a))) (q (q (w 0x13e4402884d0c5e 0x17e44298aa110aa 0x216442485fd10a2 0x6442b8427f90ae) (w 0x15d413f434595a6 0x15ea13fc31f0952 0x12a632983f5933e 0x12c61f289b50af5)) (q (w 0x20fc1e5831b1555 0x5b40c881a10f8a 0x4b422b883d0a9e 0x2dc42878b59147e) (w 0x18bc29687a10a2e 0x2eb43a388368aef 0x1cac39d86fb04a2 0x1df2371c6e713f6))))))) (q (q (q (q (q (q (w 0x15f43f384a10406 0x11c4d981270886 0x1864096826d0e9a 0x160c57985130b7a) (w 0x100c5d884110b8a 0x12dc3718461092a 0x213c2e68577094a 0x14ac28b8843109a)) (q (w 0x1e8442485270a3e 0x28a42d0862f0a5a 0x1cec5d6404790aa 0x11c59845778dce) (w 0xfe41fd8344808f 0x28a426183ab08ae 0x257c5b88b59147e 0x145c2ba80470986))) (q (q (w 0x9fc18f884914a6 0x1402023c85910ae 0x10414a427f820a 0x9ac20a85be863f) (w 0x16fc21a85b8868b 0x15d65ae857a8757 0x1902371c3c7172d 0x11d45b946eb86be)) (q (w 0x144a379c58908aa 0xd4419d4705882e 0x1d9e1df873b877a 0xef2402c06d0779) (w 0x2136156883f831e 0x213e2a680eb0999 0x152c314816d13bd 0x116c00484ca90a3)))) (q (q (q (w 0x215e2ae8a7290a7 0x1532023c0471095 0xccc1ba484b88ba 0x26961be83e492bf) (w 0x28a62b485670805 0x28fe34b86a50531 0x15f2529c1370e09 0x1c862b183cb0e42)) (q (w 0x16e42db803304d9 0xde41a7833c94e7 0x4d41358a7b86f6 0x12bc08a85049543) (w 0x2aae09d8704895f 0x2c6e2db843316cd 0x249e277847b124d 0xf92427c84f0a8d))) (q (q (w 0x6342a54b2d8792 0x2d061e483e69663 0xee41de80e90675 0x2d6e2528ba09687) (w 0x27525aec33106f5 0xa8c1dc4b718792 0x13243154b798666 0x2e3e10a8b70971b)) (q (w 0x2e25cac3330775 0x260c3134b9780fa 0x1b7432d49838c4a 0xf2c5b4422d845a) (w 0x1bb41f9840e96d3 0x164067865f0de2 0x13f429d853d003e 0xb2c15743f38a02))))) (q (q (q (q (w 0xc1434a86ac8ddb 0x27ec377844e8d2b 0x2dee2908b7a8d5b 0x15325d3c0e50775) (w 0x7c2074bab9452 0xfca00fc50109fa 0xc541bb43f38956 0x267c329440f8c36)) (q (w 0x3e607c80ee933f 0x152a5d6c9450af5 0x5b40ee4bb3937e 0x2ede30b8366976b) (w 0xc825dcc11b03bd 0x1d4431d4bbb8682 0x11d456d463b8dce 0x131c099850e8ea3))) (q (q (w 0x2efe263850e977b 0x14d249ac9350e49 0x7b25e0c3f907fe 0x17a43094bc380d6) (w 0xbe45a04bc58caa 0x2f2619b83be978f 0xfca571c47515c5 0x15ec38d87031382)) (q (w 0x2f2e28f857e87e7 0x15fc32284270e61 0x2af25e6c71b0eaa 0x2cc255ec3c90636) (w 0x139c2674bcf8992 0x2f4e14185bc97a3 0x18a25eac6e1003d 0x12ac2804bd793be)))) (q (q (q (w 0x2f6e25584fc97b3 0xeea5eec62f13b5 0x4bc0f54bdf92f6 0x27164e283a897c3) (w 0x2c2a023c0471089 0x16c04048458216 0x2f962b184a897c7 0x2f9e2b1820d0951)) (q (w 0x7ba5f4c3f50c9d 0x39c1174beb824a 0x9a42c54bed805e 0x21d25f7c2a905ea) (w 0x12642be8bf18ac6 0x219c36c89b310c2 0x2fce1f3821d0efe 0x2c7c0f681851015))) (q (q (w 0x47404c880a963f 0x1f1c3f487a3163e 0x83c10282150efe 0x1f1a5fac1f3042e) (w 0x155c43a4bf197e2 0xef41e089d517ef 0x179430582f297f3 0x20f443782ab17f7)) (q (w 0x2ff643086010bf2 0x2ffe43785f910c1 0x2ff65fe8c0188ae 0x26bc601c60110c1) (w 0x2fe41e4885a980b 0x17942ab806b13aa 0xbcc17c860b10ea 0x17e441e886f0556)))))) (q (q (q (q (q (w 0x155c5b84c078c02 0x302615585e496e3 0x2ff44328c0710c1 0x15fa5fec80b180a) (w 0x30361c88c0b926a 0x2742607c2a70779 0x5242708347019a 0x6c429e8277057a)) (q (w 0x27041f283e70366 0x1c9438d86db0d0e 0x2d6c29e4149878e 0xb1429689c10f46) (w 0x109443a887313ea 0x2ff428b81490afa 0x216c43283c70ab2 0x6140cc819b0f8e))) (q (q (w 0x21a4404885f02da 0x2e844fa43479016 0x145c4e0853d094a 0x11a4270869e93a3) (w 0x6cc0d88277057a 0x1b4434083e507ce 0x202442f817513a2 0x2c7a270c42510d2)) (q (w 0x29da340c1ef0246 0x26404e880b17ea 0x1f1c3f487a30d02 0x83c10282150efe) (w 0x202a340c1f3042e 0x2746031869f8306 0x27440f5811d1809 0xbfc42e4b1f8432)))) (q (q (q (w 0x155c2a6886496b7 0x180441e4bf58aa2 0x294608c861180b 0x2d5e2b18b569827) (w 0x30561e9856313a9 0xa5c15483a510b5 0x17a443883211432 0x18e431782770602)) (q (w 0x2f9c58683e70caa 0x305e43483d30ac6 0x216c43882a91791 0xf9432483c90c5e) (w 0x274458f87a30722 0x27e449c8c170f8e 0x1c7438f86db0cce 0x1a044e8c57f0e4a))) (q (q (w 0x21d443989f50932 0x17f4437886d10ce 0x26bc06284f90bf2 0x2843bf88611826) (w 0x26be42e8c03107a 0x1a0443989d110e9 0x21b42fc886f10ba 0x2843bf84990bfa)) (q (w 0x202c062886110ce 0x274641e80a50146 0x18bc2ab89a10aed 0x100c438886508c2) (w 0x104425d84c7098a 0x14ac29385130a1e 0x126409889d10a2e 0x17f43bf880b10da))))) (q (q (q (q (w 0x28405180a50bf2 0x217c435883d10c2 0x21d44d7886310d2 0x2174433868110e6) (w 0xf241dd885a88c3 0x300c23045778782 0x26861c8887288c3 0x15ec39286db161a)) (q (w 0x1e8c3e3885d0ac6 0x1e8a4d7c21d0436 0xaa41df49d1824e 0x304e0348230963f) (w 0xbd4034802f0461 0xbe45ad883d05e6 0x27d429689d0982f 0x1a041a349d190e6))) (q (q (w 0xc0718c1990ba 0x30762c485e69837 0xea60dcc1b10cd 0xa04232869b0cd6) (w 0x15fc2bd842709b2 0x14043258649029e 0x1c0c49c86791366 0xfa436886d50db2)) (q (w 0x21a442f88730722 0x219c4318521042a 0x1e8c09b8011020a 0x38c60d880b0246) (w 0xa0618782f48077 0x219a01dc03b10b9 0xbd460844d98ab2 0x19ae017846105f2)))) (q (q (q (w 0x306233cc3cb0ca9 0xec43380e30cd6 0xea414b82f28077 0xf9234dc83d0cd7) (w 0x26ba60cc6db1342 0x7cc43a88730a5a 0x219c4d7c21d0f46 0x1dfc230803b03de)) (q (w 0x2d6c333869a8077 0x15ec371872505f2 0x5242be469b878e 0x13641e3869b09c2) (w 0x1f1c112886510b6 0x20240c18197032a 0x2b40b6846110d2 0x126443041498076))) (q (q (w 0x21b2270c57d09b3 0x306e430869b8bfa 0x78c28b89f50e0a 0xc8260fc149068e) (w 0xe9c18083030686 0x21d41e48b8f0ca6 0x1e8c59284ad0956 0x21a40c3821910b6)) (q (w 0x1c94333803b02da 0x307c2bd871d13f2 0x195c33980f0971f 0x12b42538be7069a) (w 0x6cc03881b1164a 0xf4c2bd87250d0e 0x1f1c112814510ea 0x202442f8863171e))))))))) (q (q (q (q (q (q (q (q (w 0x4401d80ad02da 0x3c660f8149068e 0x2c9443684a5168d 0x307c07888610bfa) (w 0x5241a381e302da 0x254c27040f197ee 0xa5c43a85630752 0xbe45ad883d05e6)) (q (w 0x1f1c11283c717e6 0x21940ce818910b6 0x2b40b6846101e2 0x1b8c42d40f18076) (w 0x305c595819d0f8e 0x118401d896b03de 0x3cc03a823c8293 0x53c0a58389071a))) (q (q (w 0x195c01c86730166 0x126422684470cba 0x14fc25684a710c2 0x27040a48865164a) (w 0x1c9438d86710cfa 0x21a4404885f0af6 0xec60b810502da 0x4dc43185210022)) (q (w 0x25ac1a381230f46 0xe623080f103de 0x2cac5f8407597ee 0x3c401c807510ca) (w 0xe6433885d08c2 0x2d0203ac1850d3d 0x84442e40b3969a 0x1f1c105885c81e3)))) (q (q (q (w 0x3c43d1812300ea 0xec01c81f303de 0x17b4238403988c2 0x12d42ad844900e6) (w 0x1bec32b83f70d32 0x18bc07986730cea 0x108c1a684db019a 0x53c0a685010c92)) (q (w 0x19f43818939006e 0x1c9438d871d0e3e 0x1364290857f1626 0x6bc43a88730722) (w 0x202442f80ad044a 0x7b40f9810510d2 0x4dc431801110ba 0xe40f881230f46))) (q (q (w 0x26bc3bf403788c2 0x118401c81ed006e 0xab41df403790ce 0x155c4b888648077) (w 0x7c407388670aa2 0x15da039c4610072 0x218a066c85d0072 0x47409887a30a42)) (q (w 0x15ec60c872481e3 0x1e8c43a8073019a 0x7c408e80e501e2 0x118401c81ed03e6) (w 0x2ff2039c86710ba 0x7b40f981f113a2 0xe4039886708c2 0x21ba01bc03710ba))))) (q (q (q (q (w 0x17ec41e40398bf2 0x21341de886f054e 0xf243e3885b031e 0x3022039c3c107a6) (w 0x195441e886f0bd2 0x27e403986010bf2 0x2184340857d0e3a 0xea436182c4819b)) (q (w 0x29f430940f182e2 0x87c4c483f90882 0x2f442d80f10f8e 0xa9c14e82ab017e) (w 0xbd4439829700be 0x1dfc04d830f05e6 0x217c4308499092e 0xdc3f488691012))) (q (q (w 0x33424980730d02 0x14b41c884b080bf 0x2fd402f8c04819b 0xf5400540f190c2) (w 0x1f1c42d83bd07ae 0x2194591817302fe 0xf9c36889c11802 0xbcc17b82f90506)) (q (w 0x19c0368c03107a 0x1fa443580f1088a 0x1ce0398681006e 0x155c3e3819110c9) (w 0x17c60840f18ac6 0x17e039806b01e2 0x1ce0bb817b0cbd 0x3c61c583cd07c9)))) (q (q (q (w 0xf341f283490ca5 0xbec17e865a8293 0xf2454e8b408297 0x195c008897a858b) (w 0x18bc15f865b10e2 0xf94329865504ee 0x217c1de83bf0782 0x27e40a488691012)) (q (w 0xd1e39286db0e3a 0x9a42df85dd05ed 0x5e40be865c8693 0xbec17e823c869b) (w 0x108e0ce854e8713 0xef4220c351077d 0x34005880a888f 0x18bc30c444990d6))) (q (q (w 0x21d42ab8866889b 0x1cdc1c7866088c3 0x194c5ce864907a2 0x1b6c4fc893901e2) (w 0x15ec392871d0e3e 0xdc3f4885d040a 0x145c43488090c5e 0x21b449f8871083a)) (q (w 0x21bc43a84330bfa 0x21cc433843d0bf2 0x12644a3873088e3 0x17f42b0855f042e) (w 0xc3c42e877f10ce 0x107428b886910be 0x18bc2388601107a 0x24fc438887510e6)))))) (q (q (q (q (q (w 0x17f443685f910de 0x90a253c43d0866 0x11243e38063031a 0x9742b182f317ea) (w 0x16f443385d90bae 0x184c4bc85f30b6e 0x11c42308865094e 0x21bc436883d10ea)) (q (w 0x10f42fc85fd0c02 0x118643084390866 0x2182238c0070891 0x2172253c557173e) (w 0x22c43044ad842a 0x13c4273862489b3 0x16245c5840309b7 0x156e2ab83f289c3))) (q (q (w 0x180441e809b180d 0x15de42e88670d02 0x5f4154834717f1 0x77442d816d02f2) (w 0x20f401b87e912e6 0x1c9434988730c02 0x1a0443a85570af6 0x216a0bcc86710ba)) (q (w 0x12341798b6d0552 0x27042bb81790106 0x1fa42ab857b0e36 0x219c3408875006e) (w 0x180441e830f10ba 0x158c1be8a6e868f 0x1f1c1ed8a3306c2 0x634074844910b6)))) (q (q (q (w 0x202c14f82a904ba 0x21d41a482f305ea 0x15de600885d0d02 0x1c6c5e685610af5) (w 0x15dc04181dd0d12 0x152c438816d0c5e 0xd1c43284e10a8e 0x21a442f886b061e)) (q (w 0x1fa45ff84610a2e 0x13cc27784d3006e 0x17f443684e709e2 0x21d44398601107a) (w 0x218442e88670d02 0x219402f817889a7 0x22c39f816d0a96 0x217443384d30efe))) (q (q (w 0x13bc273886110ea 0xdc3f48bff0a2e 0x4ac02f880a89a7 0x22c0bc45778242) (w 0x216c2f282ad10c2 0x2c9429d817f088a 0x21742bb8515094a 0x2ffc2f885350a6e)) (q (w 0x21ac23084d30806 0x155c2bd871b1382 0x145c01b87e90406 0x21c42c1844c8bdb) (w 0x17b443284e11716 0x12642bf871b0ee2 0xdc3f485170406 0x129443985fd10da))))) (q (q (q (q (w 0x14dc42e85770a2a 0x100c430853510ea 0x134c2308bff10d6 0x17b604f82f489c3) (w 0x13142d8805f1016 0xd1c30988651716 0x1454270877f061e 0x145c29a85370aee)) (q (w 0x180441e85fd10da 0x218442e88750be2 0x21ac23084d30806 0x219202fc86717fe) (w 0x202c0bc8515098a 0x25e4155808b0aee 0x14d429b887510ba 0xdc30685e50fd2))) (q (q (w 0x17f443684610a2e 0x11f41ff8601107a 0x219c24f877f08e6 0x5fc39f44d380be) (w 0x15de43287e909c3 0x2e7a338c3c91549 0xd1c43246818aae 0x249c28b85470946)) (q (w 0x134c20184e700be 0x2ed234cc86b08c2 0xbcc349854b0106 0xd1c2ee872510ca) (w 0x21742db82051296 0x18343f488670946 0x124c28b80370c22 0x17f4436805f124e)))) (q (q (q (w 0x100c2738601107a 0x1a64435846109a6 0x134e3178b7680bf 0xef234cc30f05e5) (w 0x17c430469f8552 0x1b8e2c484da80bf 0x2ffa398c30905e5 0x9c417b405f80be)) (q (w 0x2c024a3c2ab1586 0x174c32849898c2a 0x27461ab8160935f 0x151a4cfc62f133d) (w 0x289a5a6c54d01d6 0x1cfc3f44a27821a 0xaa41de816d030e 0xf041e9885b0f8e))) (q (q (w 0x1c9436d83e71682 0x1dfc24c82170afe 0x2d6e17c830f10ba 0x27e443285570c9d) (w 0x15fc0b6871d0a96 0xd825b6c4990e7e 0x6340cf80e907b6 0x97440584490736)) (q (w 0x2d9c2dc84171282 0x151c2a58c010bae 0x2db43bf834710ca 0x217443882050c5e) (w 0x17a42f986e30fd2 0x21d45ad8613006e 0x17e4437805f0a2e 0x180441e85fd10da))))))) (q (q (q (q (q (q (w 0x13cc277887310c2 0x118420184e709e2 0xb455a434790d6 0xe443d189410832) (w 0x1b8c438862f0c92 0x17e4437805f0a2e 0x100c43985fd10da 0x20f4187886b08c2)) (q (w 0x252c4a288610c02 0x128c24988750a2e 0xd1e1a3885d08c2 0x1fa21edc25d0b71) (w 0x2f721a3c347006e 0x21c40ff84498792 0x26043f4885d15ba 0x250428487a3006e))) (q (q (w 0xb41548af110b6 0x16cc2d782f505de 0x100c43a834716b6 0x17c230851710d6) (w 0x17f443685f910de 0x21cc4308601107a 0xaac0418178868f 0x2e2c2f082f510ca)) (q (w 0x21b430985b30b5e 0x17c4300883d0bfa 0x21d20bcc5f910de 0x180441e817916b6) (w 0x15da0bcc5f910de 0x1dfc42d80370a8e 0x249c239849f1422 0x17c45e0850702f2)))) (q (q (q (w 0x17c28b886b068e 0x180441e85f910de 0x14ea02fc86710c2 0x116a0bcc57b1386) (w 0x179c1a3c5e108ee 0x11c6435847088c3 0x752284c3370775 0x100a2bbc1d101ba)) (q (w 0x16243718b1b087a 0x202c4bd8b8c8b5f 0x7bc01685128baf 0x270e12e82ee907b) (w 0x2c6e1de80e90771 0x184a5adc17303b9 0x144a5b6c2f90b82 0x2a525bbc50d17da))) (q (q (w 0x16dc2df85c104a6 0x3940148232952b 0x2e7e12982f6971f 0x128a546ca8d0c31) (w 0x13bc2a54bb588e6 0x2a741f34bc18806 0x2f9e1a883dc979b 0x2f442894bf1859a)) (q (w 0x2fd6072823297e7 0x18ac31283550671 0x2fe60348a9697ef 0x2b4250dc1311435) (w 0x130c3154bfd898a 0x18941aa862a9803 0xce43154c058986 0x1d9a603c4c3180a))))) (q (q (q (q (w 0x2bf45e04c09854e 0x30661338378982f 0x307e118822f05ed 0x16dc2df828904d9) (w 0xf1c10583e684db 0x2a4e0cd8a929843 0x15c250aca15074d 0x1bb42ef4c238902)) (q (w 0x4c40f546ed8bce 0x1eb4098879e984b 0x1d2e3a5861c984f 0x1792614c31b0c39) (w 0xd92615c4450bd2 0x70c0374c2d8636 0x10f421a8512985f 0x1b4441383649863))) (q (q (w 0x143c0168ace9867 0xb42df4acf8a2a 0xc5435c4c358056 0x104460b4c37894a) (w 0x144a60bc5150a1e 0x145c2894c398822 0x12ec277850e9877 0x30fe17f8b40987b)) (q (w 0x310609a812f1355 0x1532621c0310b7d 0x311656384cd09d2 0x50600180090281) (w 0x2546316852512a1 0xde41ba813517e9 0x312627484cc988f 0x23ba625c0e70c51)))) (q (q (q (w 0x11dc2f34c4d8c5e 0x25c3bb44778bc2 0x2243c3408d811a 0x1402046c08d0fe2) (w 0x80c3c14c4f8236 0x1f3a628c8990fda 0x314e43d87f102e2 0x178262ac5630af5)) (q (w 0x10641364c578be6 0x2c2a62cc45b0006 0x25c3f64c5b8236 0x19743534c5d9126) (w 0x2c003872298bf 0x1c4074c619212 0xefa631c8850016 0x2940f74c65833a))) (q (q (w 0x27f2634c12318cf 0x8bc1774c6b832e 0x31b600580070462 0xbcc177806316f9) (w 0x318e0068c6296fb 0x2df2637c1990779 0x346364c719636 0x31c663883bc98db)) (q (w 0x1fe4003800b0dfd 0x204a639c7f9001a 0x2274003800b001a 0x189c275898698eb) (w 0x31e6052881298ef 0x31ee08e819503e1 0x31f605180a50485 0x8c263cc0a318f1)))))) (q (q (q (q (q (w 0xbbc17a829d014a 0x2eb43244c7f8612 0x6540cc88129903 0xd3c1b683989907) (w 0xeac20c436d850a 0x321e2c485be990b 0xee2644c5890b71 0xa141774c8b86ae)) (q (w 0x8745c44c8d8516 0x2fe65fc82f6991f 0xef2648c0e906f5 0x322a649c29b1582) (w 0x15643f14c8b869e 0x6544124c958aae 0x1e6a64bc8810332 0x1eba64cc7e10a5a))) (q (q (w 0x309264dc8ed0a5a 0x131c5684c9d8306 0x30960ca8c24993f 0x29405080a3001d) (w 0x328e05281f09943 0x13145344ca5826e 0xa9c0ce8ca50462 0x18bc6404ca78552)) (q (w 0x32ae09c8a089953 0x15fa656c26506f5 0x155c5924caf8932 0x26404e8a089963) (w 0x6741de4cb38272 0x32de05481f0996b 0x32543e9856311dd 0x32e624c8796992b)))) (q (q (q (w 0xef265dcac91191 0x32f60cc81ed00ca 0x2e3e0f68b8f0775 0x2e3a383c70717b1) (w 0x19c5694b8f997a 0x32fe1548460997b 0x258a660c2a90bcd 0x33160f78cc3805e)) (q (w 0x2d9a663c62d1391 0x295a664c3fd0b36 0x3ac3144a57992a 0x9a417a4ccb8a12) (w 0x96c2f64ccd986a 0xa6c153823118e6 0x27c04d822e999f 0x333e66782f305de))) (q (q (w 0x334604f809b0dfd 0xbd2619cc3307c5 0x2fd4669c029005e 0x335e1bc837519ab) (w 0x3366186830918e5 0x153266dc29f18ad 0x1b42ef4cdd8322 0xffc2514cdf8bc2)) (q (w 0xbd403282b299c3 0xa2c1428245191a 0x3396021816299c7 0x1fc2673c6010fcd) (w 0x12842014ce98c02 0x33b60c9854a99d7 0x24fa677c5570fe9 0x1bb2678c43d0866))))) (q (q (q (q (w 0x98412e83390012 0x2d4c63985c70b72 0x162422a85e70596 0x2ce612e8b3896a7) (w 0x1b42c48c73055e 0x116c1ff8b6e99e7 0x29cc21a8419182e 0x3946798245053e)) (q (w 0x3b4197833501d2 0x1b42c487f9000a 0x33ce1498378886b 0x116c1ff874516dd) (w 0x33d62c4806d0ff2 0x33cc639829f19cd 0x12f4312863f0672 0x2d9c67a84510806))) (q (q (w 0x105c20a80330062 0x16243fc84350dfe 0x25b221ac06d0fe2 0x1fc421a83a10c02) (w 0x106400284ca886b 0x105c26386fe99e7 0x100c2288cf299eb 0x2dcc26486fe99ef)) (q (w 0x33d467b83f9082a 0x1b421a862b09d6 0x10d62c487f90bb6 0x33de26484570dfd) (w 0x104420a8b6f10a6 0x10d423b87f907f6 0x305c20c48538b12 0x33e600280e901ca)))) (q (q (q (w 0x33e437f8c570e81 0x115c25e86250c7e 0x214c20184eb0bc2 0x16243fc843508ee) (w 0x162462b8c7299f3 0x16e412e8ce699f7 0x189431f8cfb0b8e 0x116c00184190972)) (q (w 0x11dc429840319f2 0x1fc42c487f9086a 0x189431f8b52886b 0x214e2c484eb0972) (w 0x179c3f882ab19cd 0x2dba5a9c589086a 0x1fe420b8cf510a6 0x2dba429c4350b12))) (q (q (w 0xaba673c58919e6 0x1d04303832d05ea 0x30d42f384550596 0x16cc673858909d6) (w 0x2d4c4298b670832 0x16ce21a85890ff2 0x12f4312863f0e81 0x1d045c584028e83)) (q (w 0x115416587f90832 0x16cc2c484350bce 0x2b4c03488528e83 0x10d42f385b30e82) (w 0x13245b744358b12 0x1d0629287c28b67 0x14943e183770fd1 0x2fb407081670f3a)))))))) (q (q (q (q (q (q (q (w 0x2dbc4c384a501da 0x1bfc2d989830c5a 0x10dc1d587f316a6 0xfec2198411082a) (w 0x16243fc8801086a 0x17c42e2840281c3 0x31cc19484eb086b 0xaac152845504da)) (q (w 0xa243fc800300da 0x38449f85890b7e 0x1bfc13482ae854b 0x189431380ed065a) (w 0x16cc31f84348b67 0xa243fc82cb18e6 0x38449f85890b7e 0x33a43f347c3854a))) (q (q (w 0x14ec2ab87f68fcf 0x24e455c864690a7 0x33dc3fa88530e22 0xddc3f487e704d2) (w 0x2dbc40184a517da 0x18b431f835506b6 0x1fe412585b31002 0x24fc2e085890b7e)) (q (w 0x115422282a501c2 0x1d0c37f45b38f86 0x19023e1c0ed0e87 0x1f0c3f3c62709d6) (w 0x16cc63982a3054a 0x24fc2c485bf0512 0xcd413647c381c2 0x1d0e2df8743000a)))) (q (q (q (w 0xa8c3a187c30c55 0xa942d98c73053e 0x24fc2c485bf0512 0x1ac0e942a581c2) (w 0x316413486ff00c2 0x12f43fa882f0f7e 0xd4c31287eb0972 0x18fc194832d06a2)) (q (w 0x10d463987e509d6 0x1fe440185c518ae 0x38449f85bf0512 0x17a42f3844508ee) (w 0x74e2c482a50bc2 0x10d4639832f09d5 0x16fc14487f918ae 0xa942f080e1127e))) (q (q (w 0x6b2070c1d30b12 0x14943d841d380d6 0x148447d42a58a3e 0x1eb22d9c2a50f76) (w 0x1e723a1c8d10a5a 0x32445f047c38a5a 0x66c117482f825e 0x1d0c46e4853832e)) (q (w 0x148447c45b38b66 0x1941774b538f72 0xdd4072833c98b3 0xaac4c74c9186f2) (w 0x316662c82f4931f 0x307a673c0e10ffd 0x28c5254cf38262 0x33de19583ba99eb))))) (q (q (q (q (w 0x2fd267cc195045d 0x33ee1dd83bd054e 0x33f62a8854b14ad 0x7ac014809913b1) (w 0x1fda4ecc9ff03da 0x25de4bb8777042e 0x179267fc2a91629 0x5aa680c47308fa)) (q (w 0x25c4304d0381f6 0x13cc07d85369a0b 0xf1c10789ca9a0f 0x474091880a9397) (w 0x17d62ce85f49a13 0x3142620c1391881 0xa943a1497792ee 0x1d0e0928d08854b))) (q (q (w 0x323a3adc00d0eb5 0x4ec6564c518246 0x10d62ce8434991f 0x2a825b7ca4916dd) (w 0x165c31d4aa1800a 0x1ab61f686ac8c77 0x332a60ac20f1829 0x246044cad866e)) (q (w 0x33610a80cc9813 0x318a5e0cbc108b5 0xa45c94c63910a 0x332e1328a7a9727) (w 0x342600180050345 0x152a685c3d314dd 0x16245b24d0d8aa2 0xc5414b65927e)))) (q (q (q (w 0x233424c87989507 0x1dd424c87ce9a1f 0x344e239845a9a23 0x3456200859d16e5) (w 0x3b45684d178b32 0x233420689189a33 0x34761a883769a37 0x2f8268fc41b0a25)) (q (w 0xcd41bd4d218306 0xa741204d23825e 0x3496194833518ea 0x2df2693c2090f95) (w 0x6140f64d2980d2 0x2b5e0518ad69a57 0x7aa696c6230b19 0xc45fa4d2f824a))) (q (q (w 0x34ce1e58aa49a63 0x1ca269ac00d183d 0x2434003800b001a 0x321664285be9a6f) (w 0x34e646d862f11bd 0x192a69dc2a918e1 0x38c0d24bad975a 0x316401480a69a7b)) (q (w 0xa7c1774d3f85ea 0x350e03180a69a83 0x31da6a2c12d06ed 0x9842c54d478666) (w 0x3526199895f0fce 0x2434484862f1221 0x27343178c609a97 0x1c005800d0e52)))))) (q (q (q (q (q (w 0x3411a4d4b9a96 0x35362cc80070016 0x8ba6a7c3250eb5 0x15744764d51801a) (w 0x15744754d538fc2 0x18bc4394d558fbe 0x356626186249aaf 0x6ca6adc4c316b1)) (q (w 0x2b1a038c05900e2 0xf5c6a74d5d88ae 0xbda6afc3bf077a 0xccc1dc4d61813e) (w 0x257c01783769ac7 0x5141cf4d658666 0x14542198ada9acf 0xf041dc4adb8a1e))) (q (q (w 0x105c2de4d69862a 0x16ee20285ba9ad7 0x35b6015802906f1 0xee41df80631581) (w 0x35c616785e09adf 0xdd26b9c13306ed 0x12946864d7584ce 0xde41308d4e9aef)) (q (w 0x1d1c5524d7986ee 0x14f466386528e8f 0x267e4cf857a998f 0x1ff26bdc19f16f9) (w 0x30626bec7ff01c2 0xc6c1b34d7f8272 0x322c6468d4c9b03 0x34c669883749b07)))) (q (q (q (w 0x2b4a5b5cb6b1651 0x309a6c2c06900da 0xeb2613c4f9026e 0x151c0b684a50e96) (w 0x9f44ab474b8a9a 0x2c003873284fb 0x8c24abc905001a 0x20626c3c00d000e)) (q (w 0x230c006800b000e 0x362e19383749b13 0x36362ff85fb1225 0x1a326c7c1710fa5) (w 0x100a6c8c61b073a 0x5fc6c74d93893e 0x94c14b82ee9b1f 0x46c08587ac9b2b))) (q (q (w 0x3400388249b2f 0x5fc3df4d998016 0x5cc3e44d9b82ea 0x1e8c08688629b3b) (w 0x23cc6cc4d979b2e 0x34003871891e7 0x31826ccc9010016 0x2b6c2a54c61801a)) (q (w 0x274a6cfc4c315fa 0xda221cc4310872 0x46c4f749d38236 0x36865fa850e93df) (w 0xab42f38d2d077d 0x258a563cac70342 0x34b62618b9315b2 0x7b46d1c02903d5))))) (q (q (q (q (w 0x369e30585e09b4b 0xe941d380570531 0xcd462583769b53 0x312e5fa8c4a9b57) (w 0x36b6090812b0461 0x22fa6d7c601117d 0x12ac6144db1812e 0x1aa439e85ee9853)) (q (w 0x17ec46346a98532 0xccc314473d8c02 0x3b4072850e9b67 0x36de05086989b6b) (w 0x14fa570c24b15c1 0x16cc6064db9938a 0x30363d688d111ba 0x7726ddcac3008d))) (q (q (w 0x17e445d4dbd8112 0x29126e0c8d91b7f 0x18e41164dc38b42 0x34ec43e422d8c5e) (w 0x225446f83c10792 0x371e2af86e69b8b 0xda25d4c3911751 0x1b44191882701a2)) (q (w 0x1f9a6e4c3e31866 0x30cc6e48315067e 0x20ae1e6882a9867 0x21f41548da718e1) (w 0x26aa6e4c3c10792 0x25ac0f68dcb830a 0x1e243e88c690142 0x81410b820f0fe6)))) (q (q (q (w 0x373610a87ad03e6 0x2e3e0c38b8f03d5 0x373e3168b291a71 0x83c3f98b8f0fa1) (w 0xfa41e081f3040a 0xcdc5c64b8f87c6 0x26145c7887c9ba3 0x1f440c389d8971f)) (q (w 0x15842af86e893b3 0x375622b85e69ba7 0x1f9c5f682ad1629 0xccc57f896512be) (w 0x2cf24b2cd471652 0x15846e34b3d8a56 0x119c31b86e69b8f 0x371c2be86550ca6))) (q (q (w 0x211c34e8dcd167a 0xf2446888d31156 0x376630088ba9baf 0x27e44d988dd1bae) (w 0x1b9439586d30db2 0x26aa6ebcdc304a2 0x155c66f88cf18d6 0x31ae32886530bd2)) (q (w 0x269e6908dcb134d 0x314446e89f1070a 0x1eb43f987890fa2 0x8541028217041e) (w 0x375c5c78b4103e6 0x269c4314dcb91a2 0x372e6e5887c934f 0x27c469c862f1865))))))) (q (q (q (q (q (q (w 0x94c133865110c6 0x369c17788dd0bd2 0x235c2c182a90bc2 0x94439686b711b2) (w 0x1ade6e583a11b86 0x1adc619cdd9108d 0x1fca35bc6d313f2 0x26ac0f9820513fe)) (q (w 0x193c233826b0afa 0x371c37385b914e6 0x16cc293852b0b82 0x234c45586490c8e) (w 0x23446e188d70b06 0x9544bf4dd991ba 0x373c3138863062a 0xe3c6ec862d1a72))) (q (q (w 0x1b44413872b11ba 0x1b5449c86d313f2 0x372442386d91366 0xf4c3e8884d0b06) (w 0x9cc46c8dcb0782 0x1cb446983d10cc2 0xf3440d8dc304a2 0x27643c442558d6e)) (q (w 0x85c10787ad0fe6 0x1ade0f98215040a 0x2766135812906f1 0x218c3d68a511356) (w 0x19844268381071a 0xf341e983d10fa2 0x2e3c1be83e70782 0x95435b881b11a6)))) (q (q (q (w 0x236446b88d11b96 0x9566e182510e5a 0x1a7432a8b3d1b8d 0x211c15485e10bd2) (w 0x23642c188d31156 0x370c12886e50e56 0x14ac2e1438d91ba 0x8b41c589db0c8e)) (q (w 0xe3417e82fb0296 0x1b74397881b11a6 0x1b4c4fc8dc304a2 0x1b644d986d51272) (w 0x95446886b711ba 0x211a1c6cdd710fa 0xe346e283cd0296 0x1b7446c881b11a6))) (q (q (w 0x95417c8dc304a2 0x16fc62c8d30871b 0xdf44f882671832 0x211c4688dcd07ca) (w 0xf2417c88d70b06 0x1a766e18255071a 0xc5c36082dd12fd 0x314463589a70ede)) (q (w 0x83c3d687f30fa2 0x7cc4688ba9040a 0x52c116878901e2 0x1a7417e82ff05f6) (w 0x206c46983c911ba 0x94436e88d90b06 0x8b61c682551b86 0xbbc1f2826713e1))))) (q (q (q (q (w 0x52c42382a91b8a 0x234446e86b701e2 0x234c1c6822d10fa 0x1b7446c88d71036) (w 0x95417c8dc304a2 0x95630a8c90845b 0x27c2116cdbf0459 0x37341f2837d1aea)) (q (w 0x334c62c89aa862f 0x237a1c6cc1904ce 0x7412b422d845a 0x8b6116889484af) (w 0x26aa34ec2a71add 0x60c4fe46dd8316 0x211e25286188e5f 0xbca4d3c0a103d9))) (q (q (w 0x34c65578c6b8556 0x158c4678bcf0fa1 0x19546b7c5510aae 0x292e04d8a4a9b87) (w 0x32126e5c2691355 0x197c6e94dcf986a 0x22ec59e83f69baf 0x15842af84b30dfa)) (q (w 0x186c32980d90aae 0x22ac46d8d390c32 0x237c468822d11a6 0x105420140d991ba) (w 0x26ac5c58c350692 0x194c2ab8d6f119e 0xc5427586270c5a 0x177c66f8297074a)))) (q (q (q (w 0xf2446888d51432 0x372a116c8df112a 0x195469885b91ade 0x8b42f4860b0c0a) (w 0x237c44a83c911a2 0x1b443618a45045b 0x237c5a086d313f2 0xd2644a88d11b9a)) (q (w 0xd2446ac5891489 0x1dc44fc89b301b2 0x2d0436886d30db2 0x23446e688df0792) (w 0x115c5634349912a 0x27e46e189aa958f 0xbcc2f486d30056 0x27c41f08d3105de))) (q (q (w 0x25946e48da70bc2 0x23446e688df11aa 0xd2443e82a9112a 0x3dc08e816687c3) (w 0x2bc44d580a7086e 0x16f4033802d0832 0x35a406c48d592c6 0x1dc44fc89b312fe)) (q (w 0x1b4436986d9104e 0x99c43189f1171e 0x23446e688dd04a6 0xd2443e82a9112a) (w 0x3032431c8df07c2 0x17946c1849911aa 0x182c1848789103a 0xbbc307830f061a)))))) (q (q (q (q (w 0x37342c688bb10c6 0x21f4154889511a2 0x1b4a3c4c3e10692 0x17841f385e91722) (w 0xf8469c87891b92 0x37341a4887d0552 0x237444a88df11a2 0xf862ff88d68693)) (q (w 0x3621a4c3491865 0x1b643b889f91366 0x235a06cc6d10da6 0x37023c4c8d90bee) (w 0x99417a43498692 0x1b0c4fc822c90c7 0x8b62c486d10da6 0xf9418b832913e1))) (q (q (w 0x336c59c881d045a 0x29142fc88d90b12 0x237c43e83c91176 0x8b644a88d11b9a) (w 0x36240ecd6d10c5 0x218e46f88950792 0xc5c60c80e50719 0xf941be89f1148a)) (q (w 0xf241a482f910c6 0x22544688dcd11be 0x2baa116c87d045a 0x8b46194317830a) (w 0x32fc6e889aa845b 0xac52285891a62 0x236415482ef05e6 0x36fc116834905f2)))) (q (q (q (w 0xe3452248639866 0x27c4528834905f2 0x2ea43d683e506fa 0x8b435b886301b2) (w 0x30cc46e889511a2 0x3646e28c3281b3 0x36fc1a488d905f2 0x8b618a899a81b3)) (q (w 0x195a1a4c5dd0a9d 0x1a5c5d7438d82f6 0x12ce259861e8d6f 0x1eb62f884510bc9) (w 0x218e31584eb0995 0x23464fc8a1d198d 0x78246ac08305e9 0x94c4bf48d9938e))) (q (w 0x27c608b865692cb 0x1b7a578c29705e1 0x13940638019084a 0x15f4329846900a2) (w 0x6c40ee81db0af6 0x19944d987650366 0xe9c36586c30d0a 0x661e581710ac6))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,20771215915279992755492794126762762269),(15,846849518089030855946956030024),(27,12215115830),(28,128655074910262),(29,1058448728715903115),(34,954875282531164297),(35,1425454),(36,977373487780929670),(47,14564114486),(56,703177750375228977241928114187),(57,123615100291544634567647238),(58,6715331001493094449206),(70,86871082655759),(89,309517654212968340240143351840),(102,4464548965583463874585),(105,846853145309220565352855535686),(108,1753174),(112,1094503917570736158),(120,11806479223652350337056),(124,64383048328715367900954771),(128,116560246309013),(160,963870386017198219),(164,114859759342597481028821024),(165,117269494144196338226946082),(188,29319845736440270149992480),(211,981886983952629915),(212,125903880405126),(227,121508719665298),(233,8043694749126906568850),(278,443220316574990212290379595807),(279,91819019944070),(280,94018043199622),(281,98416089710726),(282,124804368777350),(286,14905419600110310195234),(287,92918531571846),(288,95117554827398),(289,99515601338502),(296,194620672491619),(298,6863017558368784269427),(299,10847144907794660253719),(310,8523413684433464967302),(311,69519986937908557633470598),(312,1035927981128999046),(318,16617053857906804222971016431100248073),(319,1540314091594899538),(320,96218408689806),(332,10994736874783114616842),(338,117657945710681),(343,837765199746654346),(344,1053937981860438159),(345,1053944578930204810),(354,37781330205425513064038426),(395,720663362090967179),(399,70124486732194071539032209),(400,282280554095039643588122443794),(401,11289920815357093109778),(412,837769598330101906),(413,1089971177462849682),(414,1089973376486105234),(418,1040455772226904199),(419,8670987648019666911370),(420,8670992152169519866010),(422,122407096840658888262115334),(438,12416606375),(439,837771247530205330),(452,122105197422654854925770786),(454,963137300016918435382201303046),(457,2332704912893443004169322554933270),(461,12416630936),(462,3449203),(469,127008761258150),(493,1044962122311000233),(496,126458199195695),(505,1282437145588709876344517400990511179273355296),(506,1715924790516842528),(507,14794739153262386675778),(519,111832427540413526741770338),(529,986403780672577695),(538,1067482319941329108),(540,1094495120404390089),(541,127007620407462),(543,128649974456375),(544,851283146058317978),(547,102816485294234),(548,309521584070535900715809177632),(550,13651153631026661310546),(551,12175328513094859710474),(554,1094504467595583690),(560,1058470171877130378),(561,269902967976462551764787347462),(568,819754099772031030),(571,129207784546474),(595,450647957474929413375727951926),(596,37783211944482009621430304),(598,819708462119526425),(599,12618090908207934595091),(600,29319845722916825407619104),(601,7505328435577908255056601729613842),(602,12470512453668838203410),(617,13873000950870357991512),(620,819684821075894287),(621,133605831155925),(624,29319808829436374502596625),(629,133605831123122),(644,1094478076094660755),(653,122408203798455938494070850),(685,1393953122411287568156757261497446545846714400),(690,2028478672963555933725056765018140),(694,14832844956),(695,1094495120471548054),(698,29319845722928921511723030),(699,8117414157133615882380),(704,299616551934913576221182001177),(706,16242262243),(707,118211795427475),(709,15705358563),(710,16242229475),(711,15637995687),(712,16443482301),(727,73450914551760238665187532),(729,14362542169),(733,1040455769877454919),(737,1621353597059530792),(741,128108541313192),(746,69293514628534381390676508779802746962),(747,601707171482019217629267410998),(758,792729752825897095),(759,1639370194860736556),(762,130307833176236),(769,1819512530419695662),(792,13872496542212319518776),(797,297140974714950986839901093940),(798,2515308503280075497729613917339700),(800,16443408564),(811,14351864145614343323654),(812,1860017436120989718),(813,14315123789751604543522),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(817,3449143),(818,3514655),(819,3547451),(820,37782916774058281973399612),(821,94907170881870340119027738),(823,3481873),(824,114852565094406981989965883),(828,14020088505352482938909),(829,3514649),(830,3547417),(832,37783175050993312446734415),(833,3416349),(835,3547421),(836,3383583),(840,12214599737),(841,3547423),(842,247603725700719154157431570448),(843,14647165183078376472610),(844,96218677125262),(845,126456051654710),(846,842270998598623371),(847,1058449279075868826),(848,3186983),(852,32947139636541134836424714),(853,3383599),(854,262473514573395310948597170186),(856,3186995),(857,1044962121573015718),(858,11326598117525976858630),(859,269902968788123804504984715298),(860,13651153631026661179442),(862,1896046233139855382),(864,3547447),(865,3383611),(866,3416379),(870,1711498158918041660),(871,80273610948675),(877,3547457),(878,64684431138816591129526358),(879,2028448957264014187361744988487686),(880,3187015),(881,1094503917571219669),(882,3252579),(883,14942313105852063088706),(884,15052993570294320398402),(885,16443408573),(886,8670987639222433071242),(887,3187019),(888,262466865186225991416331452422),(889,8966180598543021744346),(890,3383631),(891,3481935),(893,3187027),(895,711649014735487006),(897,3383639),(898,1040450275608019079),(899,284755528881373903497283764246),(900,3514711),(902,2842945),(903,2842911),(905,1094503917571203273),(907,1044962122311065775),(908,1035908187906162790),(912,37782916796570231252451357),(913,1089951383434608754),(915,702641815480746012),(916,80273610948728),(919,720663362091032723),(920,96218878656654),(921,1053922586415644778),(925,73146911988722182323912850),(926,1916975),(927,3579064710499651502097),(928,4464634531228745654297),(929,716156463526002742),(930,69823509818040105039192202),(931,13688047119174080364604),(932,3416435),(933,544759813427198308464242081834),(936,1026942225639629000),(937,11585118278274758623261),(940,1418702609883824188),(941,1026919683100868776),(944,11806208973589243494429),(945,1035943925054292115),(947,8929066404872709161106),(948,103915929821340),(952,3383667),(957,8633918497494601515146),(964,128658297241686),(975,684627416971264024),(982,129207314784426),(993,5829855740962542395422),(1010,133605831188693),(1011,133605830852786),(1026,914334090999840907),(1027,36574286084320138514137113),(1029,819735405792378934),(1031,837749804301860922),(1033,80273610948672),(1034,8296213655892576140887563882840074),(1036,80273610948686),(1038,828762948562706567),(1040,981864992377716826),(1042,80273610948704),(1043,3383607),(1045,123617277192009961460531234),(1047,824250002012627091),(1049,1022417731398590602),(1051,916177787583101432530488442964),(1053,98967590600828),(1054,7969961801734012715143),(1055,846779545692643467),(1058,16926990841650492131713038),(1059,1666447868389384290),(1061,8634067138824306376842),(1062,1058449279075721355),(1063,8929215044004330766538),(1064,777500098112323837167787278395),(1065,986380138286637190),(1067,560806112327559904653583697038207839625245),(1073,8966135553199758000274),(1128,1032515441575152628765896966170),(1130,96768768655375),(1132,1418650926796947470),(1145,98967590600800),(1171,125359158403281),(1172,2629919),(1173,1445673074652561430),(1174,126454038577241),(1175,11437373169657520209951),(1176,1292568831210160160),(1177,10551947470165694996502),(1178,1589806406348177440),(1179,1292568830941724704),(1180,3449209),(1181,1697892797673570336),(1182,36574286156377732283760672),(1183,1094503917638443206),(1184,1026940026482163865),(1185,26599578134303431016497166),(1186,3088737),(1187,71032878224384719387189382),(1188,36574286124865180886564896),(1189,12986944725439260139551),(1190,29319845686869884500393998),(1191,3088695),(1192,13873054991864581070873),(1193,2892091),(1194,788217906391629963),(1195,1053941280395296874),(1196,36574286084320138245832736),(1197,100617260548153),(1198,73450766883216111613165715),(1199,1094477526137757862),(1200,129758144512043),(1201,1058448728514674830),(1202,11437733493362508881970),(1203,828762948495417479),(1204,1540347084392824919),(1205,87971601735822),(1206,8670739917045080899614),(1207,1040450275608043655),(1208,990912328638914707),(1209,10551947470165694996494),(1210,1040440377856114857),(1211,10604380193),(1212,1044962120431952007),(1213,1094477525801844870),(1214,968374535870169230),(1215,11437526296992653131814),(1216,1094498968695120022),(1217,9003105606939157643476),(1218,11806479192865622130736),(1219,16443408569),(1220,124807925784691),(1221,8412710711340798976150),(1222,126457864577158),(1223,1062978716488294539),(1224,129204361732235),(1225,10551974489564368805902),(1226,8966176092744169717970),(1227,2629947),(1228,1445688469694595114),(1229,309514328670813196232205615135),(1230,19647258394216945615552526),(1231,309521584070576447957808676896),(1232,819690870134980633),(1233,968361891486441614),(1234,1441253589946695712),(1235,788217906391629969),(1236,5903674260600472125518),(1237,963850593868234838),(1238,5866722219609308495918),(1239,14020088509751536091179),(1240,37783212025546802511446066),(1241,3514721),(1242,2892097),(1243,1445708812874547232),(1244,1292586425543950368),(1245,3121473),(1246,309521584070549411513952895005),(1247,707150362641645626),(1248,3383643),(1249,1040428282691272873),(1250,1562782060006162458),(1251,2580767),(1252,134156727500883),(1253,29319845686888028321480733),(1254,80273610948732),(1255,6862904954082770862138),(1256,57128423418805974448898184),(1257,11437373169657520111647),(1258,29319845722916825407553568),(1259,36574286156372784414244886),(1260,1040432681274515591),(1261,36574286084320138514333728),(1262,2629943),(1263,1414228693312036890),(1264,2810167),(1265,1292563883072208918),(1266,3449175),(1267,2810143),(1268,26599578080272879938953242),(1269,3088727),(1270,16926990841650492131721238),(1271,10588822941716789379103),(1272,963137299869344482792256454666),(1273,1040432131183337622),(1274,117659958714422),(1275,2892119),(1276,3416445),(1277,14315123807345938333762),(1278,720663361889706131),(1279,842261101920067731),(1280,133606032556210),(1281,16309330098),(1282,103366643826827),(1283,986407080079573139),(1284,824241204979908742),(1285,1058448728581857446),(1286,788217356300238987),(1287,842269348257251467),(1288,1062978718233223343),(1289,1035946675981140168),(1290,18136064262251954405949466),(1291,18136064257745605194104854),(1292,1094504467595583658),(1293,986406526632845459),(1294,3416411),(1295,299616249518986732073845473305),(1296,1094503917571162290),(1297,12765664863547799822362),(1298,127006881996969),(1299,26599578080260235488075790),(1300,1026942225773822109),(1301,1044962120432017583),(1302,1040432130981970062),(1303,15436333086),(1304,15704768542),(1305,85766269542459),(1306,1058466873409224843),(1307,1053928081825734717),(1308,524335),(1309,1425472),(1310,19647110820264355939139598),(1311,2150183021712667094620374800023562),(1312,15435685952),(1313,1884224),(1314,15436791894),(1315,981870487116439579),(1316,16309330130),(1317,842269899086766219),(1318,972895731307430035),(1319,1058442130840871051),(1320,842274297670213779),(1321,1040450275608092807),(1322,15704899680),(1323,14631010397),(1324,8523368653936024666248),(1325,1058456975791464618),(1326,129206173802669),(1327,6494024117452704669832),(1328,3039553),(1329,716158662750707862),(1330,968361341596418201),(1331,12416630957),(1332,1053962723422060682),(1333,995399433578709153),(1334,1715907196183052320),(1335,37783211921949166198521888),(1336,309520072027714081350872203293),(1337,8560329705972183711912),(1338,3039543),(1339,720663362091008147),(1340,65289669010057027776749704),(1341,8929061901822569136274),(1342,130307833036972),(1343,102816753819802),(1344,19647258443769736931311642),(1345,981886983818403975),(1346,2028404384168011861222355525255174),(1347,1693481561117065272),(1348,13872496542762679066649),(1349,86869271273502),(1350,1697920838911410258),(1351,35063091961344202671177750),(1352,8080390061846948790336),(1353,986375739971518560),(1354,571996609764109550677930729494),(1355,8633913992245169733770),(1356,121510196510876),(1357,83567246254135),(1358,1445688469694529562),(1359,19647258443769736394440730),(1360,8929264565456209174663),(1361,990912328639144095),(1362,14020088512500852293692),(1363,83568118669367),(1364,3121467),(1365,1040450275608289415),(1366,129207784136843),(1367,129207784038539),(1368,42885047607325),(1369,1589837195895308344),(1370,896313094615187591),(1371,1058448728581857422),(1372,711635265403674654),(1373,94018982895755),(1374,309519768837001462063827255318),(1375,990912328639144083),(1376,103915594293390),(1377,96218677321870),(1378,11585073225236054728730),(1379,1058472370967634059),(1380,66528306159694),(1381,1396207697464320022),(1382,35188197744665),(1383,1035946125889290383),(1384,1035946125889290374),(1385,1094495120404332698),(1386,702630265642000443),(1387,792729752423358603),(1388,118211594215559),(1389,8412710711340798935190),(1390,747680009636225049),(1391,819718358395478067),(1392,12416557208),(1393,1026942225236975816),(1394,950347492976935059),(1395,100616656593031),(1396,8486326530506415587462),(1397,720663361889640587),(1398,1094477526070509718),(1399,1094477526070542490),(1400,792729752825872427),(1401,8412683683694915035271),(1402,1094475876803010707),(1403,1094498968963555482),(1404,118211594494102),(1405,1292586425544015904),(1406,120410617782426),(1407,1094498968359362743),(1408,133056142303399),(1409,828762948898046099),(1410,104576031414278396255133725),(1411,309504657042854804172140847118),(1412,1292566082363932698),(1413,16926990841650492131688462),(1414,11806479192865420607517),(1415,986391685037965471),(1416,71032767710572707816292511),(1417,29319698144468883111936022),(1418,134702725243050),(1419,1292586425275514912),(1420,29319698112917294823981070),(1421,103366643761299),(1422,10551803340134145040406),(1423,1058448728716075162),(1424,68916704768357243251392650),(1425,12765709902292852490266),(1426,29319845736440270149648410),(1427,716156463458951310),(1428,1099011914909311159),(1429,986376289995956366),(1430,11806479192865622130720),(1431,5866758253904959512715),(1432,990912328638898323),(1433,10551893412126692425745),(1434,29319698112917294823981078),(1435,8966176068551893532811),(1436,127008761045161),(1437,127008761110697),(1438,12987052816778052313120),(1439,1873550777474809888),(1440,11806479192865622065184),(1441,8929070911221921120426),(1442,119861063278730),(1443,1040449725516660871),(1444,10551929453568162258970),(1445,1058466873409249419),(1446,120960977551507),(1447,896316943107276935),(1448,87421510402081),(1449,1089954680358510679),(1450,824256049930616982),(1451,37782510927659966457446429),(1452,118761685926023),(1453,10551947455322220896270),(1454,842273746773524627),(1455,950360688727310483),(1456,1711502556964552764),(1457,1044962122311065769),(1458,8966176093294126874824),(1459,1044962122311319752),(1460,940939013525403965817992208413),(1461,73450582312183786861117594),(1462,129756331581489),(1463,133605831114962),(1464,309514329630174497402702397472),(1465,1062978719844090060),(1466,36573843362462369485094944),(1467,972895730300936330),(1468,8966176069101918019757),(1469,12618009843415447429145),(1470,792729753094414482),(1471,269902968788159846498022473772),(1472,269902968788159846498022473789),(1473,10551893412126692392977),(1474,259998239548003133278107533346),(1475,13651113095330674655303),(1476,720663361621205127),(1477,129207784661197),(1478,1094498968963268755),(1481,118211594018951),(1482,1094478076094898330),(1483,53199119357155448965939336),(1484,62871706699349633019265160),(1485,11584825526706122367002),(1486,113652309244507546731610184),(1487,96218677100583),(1488,972895731106177177),(1489,1040449725516931207),(1490,1666456664415027250),(1491,846779544618852499),(1492,11806461196059701379097),(1493,8412701696994047139994),(1494,36573843403009611417452576),(1496,127008761372873),(1497,66499000698551131796357178),(1498,114912589840528),(1499,93696068076206599713513494),(1500,10551929453568162258958),(1501,282280554205729115229634494482),(1502,1094493471136735379),(1503,1094493471136465043),(1504,564566249888398855882576969866),(1505,914318695957905547),(1506,114856513089485460734705724),(1507,11806713413031996907552),(1508,1094477525197996179),(1509,12987052816778589241376),(1510,19647258443765338347929626),(1511,1094495670428213395),(1512,1089990971155439762),(1513,1044962120431968425),(1514,963220717485135060304172531784),(1515,94909679945346522674585626),(1516,12618090910408166268950),(1517,12618090910408166268998),(1518,309521584070535900715876286496),(1519,8965964399367460831366),(1520,824246703410593939),(1521,774704907479539853),(1522,37783211944479808718897181),(1523,103915862720668),(1524,37783211994024354570240032),(1525,824246703410585742),(1526,116009685147786),(1527,68613440138143526198296711),(1528,103915862761628),(1529,73148055835491134084399250),(1530,98416425255046),(1531,8966135548799832473746),(1532,8633913992245169840270),(1533,1058456974851915918),(1534,8486488680432355401862),(1535,15704965174),(1536,1094498968963571890),(1537,12214255663),(1538,1094498968963571893),(1539,73450582456316567458594962),(1540,8929066404873044705419),(1541,29319698112935438443741216),(1543,846779546028163211),(1544,12215238710),(1545,94018647244934),(1546,4612122915974116933661),(1547,69823878784448976383066262),(1548,1040432681274695830),(1549,15436529718),(1550,1094503917571096746),(1551,788210208669253766),(1552,11806208973588706598929),(1553,130306960687260),(1554,968376734960574611),(1555,7932816107608877383704),(1556,111829918476942290041921591),(1557,129204025663563),(1558,11437499272096421175334),(1559,547230554390646771201988477067),(1560,128107534688406),(1562,127008760782983),(1563,13651540972481123655795),(1564,1040450275608436886),(1565,118210788769881),(1566,995413729444282515),(1567,96718677547955175890878481),(1568,824246153117778006),(1569,1040455769877831815),(1570,599229175598864247485581377675),(1571,828762947891486858),(1572,1089992620221554834),(1573,9003105565702706249862),(1574,981851247072927834),(1575,12617969311018801094687),(1576,87421443252359),(1577,837756402579128347),(1578,12987070831177165439005),(1579,129207784284330),(1580,96768768655499),(1581,26296202859679909463449614),(1582,86865713946639),(1583,11031450212346624032774),(1584,8929251051358054056050),(1585,837768498281513018),(1586,986391134678106271),(1587,788217906391597191),(1588,788217906391621767),(1589,1058442681200525451),(1590,8412526042313250930856),(1591,846779545692659851),(1592,846779546095444138),(1593,810742502202261534),(1594,98967590600768),(1595,133605830893746),(1596,788217355763310656),(1597,842260551761551502),(1598,815247750492995727),(1599,788225053687013522),(1600,36574286124867380446691360),(1601,842260551895662656),(1602,1040455773099180166),(1603,1094503917571063974),(1604,1094503917638443174),(1605,102816753819818),(1606,101716571013289),(1607,968374537145409671),(1608,8929061902373466046630),(1609,842269349196808334),(1610,119857237205085),(1611,716157561896435770),(1612,702645111263797276),(1613,981868288160776281),(1614,968361891486474387),(1615,8966153565944704819334),(1616,788217355763310608),(1617,788217356300238983),(1618,968370137823658119),(1619,8080642281020750913695),(1620,309521584070576447957808644128),(1621,7932924197847889428614),(1622,1099011912359174291),(1623,12986944725439192760337),(1624,37782510941183411468107802),(1625,7932924197847889485967),(1626,986391685037899935),(1627,52594139911488624389079174),(1628,648584323549241423),(1629,133049028091982),(1630,8966104026349072146571),(1631,8670987648018593210506),(1632,1058470170803527855),(1633,8670811983991209574535),(1634,71031291772860937777823879),(1636,127008962789590),(1637,73146875099735434166681735),(1638,1040455770549117063),(1639,463043982848657011876903919646),(1640,6457072074813548388382),(1641,96768768532615),(1642,806241102067851402),(1643,6789226074625692450954),(1644,810745251451093022),(1645,129207784300717),(1646,990912328102027403),(1647,129758144512139),(1648,117112015749264),(1649,1053944579802652841),(1650,65289410570967669760229521),(1651,1058472916629209118),(1652,10603585566),(1653,1026937277300441233),(1654,990912328639144093),(1655,8043492053604476100638),(1656,1094503917571219657),(1657,64986219880867479893917830),(1658,842269899086880907),(1659,846779546430816403),(1660,6899834472126720589958),(1661,6936818041062713122950),(1662,115459191160925),(1663,1103511113872875695),(1664,129206643695786),(1665,65288783476248604570755208),(1666,819684822149750799),(1667,977391082450165909),(1668,837756402579759239),(1669,37783211921949165929889821),(1670,120410617364573),(1671,79173159493713),(1672,702640713217220636),(1673,119860794843274),(1674,129207986045146),(1675,15772459226),(1676,8486470646242636619910),(1677,126452159406151),(1678,851281496925184150),(1679,8486475169636828758150),(1680,824246703410618515),(1681,1094475325906346131),(1682,601694174053664785228046057536),(1683,702614872478982169),(1684,792729752087707787),(1685,720663362090942603),(1686,73450914497709894297575559),(1687,824246703410593945),(1688,1058470169058599051),(1689,114852565094406981989916701),(1690,564555066033151200969620537478),(1691,98967590600824),(1693,1058449279075877039),(1694,8043492070650799120522),(1695,6494042135150621548688),(1696,1058442681200779430),(1697,711653962940539014),(1698,968375087236792473),(1699,1094498966815842487),(1700,73450877460089516103991465),(1701,1089970077414260853),(1702,124806650757288),(1703,8412557571359201657000),(1704,68915413320611904489603206),(1705,981870489063325789),(1706,8929206002164486258781),(1707,819723859510845494),(1708,1099011914909573335),(1709,1094495120471548039),(1710,1058466323049701515),(1711,68915671624569631903293594),(1712,788223404419457159),(1713,1094478076094898346),(1714,1094477526137757831),(1715,101716906541081),(1717,1044962121572728967),(1718,101167351849095),(1720,1058470169125691562),(1721,968375087236792467),(1722,1040432681274720431),(1723,120406858768467),(1724,69823878640316744065187990),(1725,8080516174183870578843),(1726,1040418382992457758),(1727,8523364137141049614495),(1728,11437499272096421175318),(1729,8375664084311025746090),(1730,1094495120404078731),(1731,8412526040113959207050),(1732,98967590600782),(1733,828762948898177171),(1734,15705358383),(1735,981870484633411611),(1736,1292596872448065586),(1737,1026937277300408465),(1738,96768767647783),(1739,963870386016215063),(1740,1035926881885814886),(1741,711654509138894875),(1742,6862891406993494630427),(1743,8966144560948835467414),(1744,7969961829223145488518),(1745,720663361889624199),(1746,87971601793159),(1747,129207784317098),(1748,777516413555760094553181634604),(1749,1099011912090706067),(1750,968367938397724810),(1751,786479),(1752,52779712503823),(1753,1099011913835569335),(1754,118761685672083),(1755,96218677239953),(1756,27808651491857247890653210),(1757,93469830922286),(1758,10551749296938616569873),(1763,122408351372412926619615298),(1767,1040455773099180175),(1769,123315045737123898500644930),(1770,1058470171944239243),(1771,20771215915288153484462596383238602758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bc2028c70f1609 0x1a8432d40c78106 0x11a62aa857c8363 0x1a166168d950749) (w 0x1b454b46a18636 0x1b443618ac48e1f 0x2bc63628ac4952f 0x27c21c6c1770719)) (q (w 0x26641f149f18226 0x944319861a9333 0x179a5c7c72b047a 0x23c32e45458a8a) (w 0x3b419c4b918126 0x30366cb87f2975f 0x2342619c9f10cb5 0xdda663c55702fe))) (q (q (w 0x16246424d3998ee 0x5fc4ef8cc69ad3 0x331e14f85e493bf 0x35be16382cf0bc9) (w 0x2eea675c49f19d5 0x2eee1d483a501aa 0x33526cac07d017d 0x99c60c837518b2)) (q (w 0x335e62c8cd699ab 0x2d8a6dfc11f1355 0x3ec0e74b638526 0xd441ab83749b83) (w 0xbe41be8cd49b87 0x9646484dc587ca 0x340e1ca8d029b93 0x1f8a6b7c0671add)))) (q (q (q (w 0x232a6e5c7df0c5e 0xf926e6c91d0bf2 0x17e44644dd1870a 0x17e44504dd99236) (w 0xe143e34ddb9126 0x377e30088ca9bbb 0x23b235ac6b50645 0x2ee26f0c9250aae)) (q (w 0x19226f1c8930116 0x1d541f28de58c9a 0x37a601281669bcf 0x2bea6f5c4991195) (w 0x12ac30e4ded8aae 0x37c604588ca9bdf 0x37ce38c85f70e65 0x20fa6fac601008d))) (q (q (w 0x18043c3483f854e 0x147c6f5477d8efa 0xefa6fbc57b0afa 0x6023b4c3bb0ed2) (w 0x1a62000c0010cfe 0x18043e741818136 0x7726fcc0470cff 0xc3417a4dfb85be)) (q (w 0x37fe49481dc9bfb 0x38061f583ef0a09 0xb6c701c2f5008d 0xb6e17c808304a6) (w 0x35611580d50d69 0x11a115cb7d008d 0xc0c1f446b585de 0x11a703c3811c0b))))) (q (q (q (q (w 0x17ec0234e098bfe 0x1b4408d86589c17 0x38362ab86528cb3 0x2672707c5ff1231) (w 0xf4c3e74e118112 0x1f6c2c487dc9c27 0x38563e785fd0bf2 0x17e448c8589123d)) (q (w 0xaa442c4e178bfa 0x21662fc8601123e 0x38651880e1145d 0x11a70cce0b0fb9) (w 0x2f9c1df4e1b9926 0x15fa70ec2a9077a 0x16fc3ed4e1f8912 0x35861548d609c43))) (q (q (w 0x2c4a711c25312c5 0x101e203851d092e 0x17e451d82a91141 0xbfc7084e259126) (w 0x15ec28f87969c23 0x34445e54df79bee 0x343c5e54e278fc2 0x37dc7138563124a)) (q (w 0x18042ff88c49bef 0x2d9c2fe89009c4f 0x16641fe859b1186 0x38ae71380469c53) (w 0x15fc2ab84991179 0x1cf40234e2d8af6 0xa6c18382f29c5f 0x341668287e89c63)))) (q (q (q (w 0x268654d89a10f45 0x2b3654d8acd0f4d 0x1eac719c5f90f6d 0x365c088879c9c6b) (w 0x18043d54e3789f2 0x315e1518c569c73 0x11a71dc2df03bd 0x17e43994e3d945a)) (q (w 0x361e0058d869c7f 0x1d6a720c0e502cd 0x2422721c3110626 0x279c5dc4e459492) (w 0x31864848c609c8f 0xdd2724c4570bc9 0x180440c4e4b845e 0x1e642ab878a9c9b))) (q (q (w 0x33be67788028f17 0x22ca028c05116b5 0x1a4c5ad4e4f8bf2 0xea416c83e69ca3) (w 0x1a2c34486c50da2 0x3956300887a9ca7 0x395e28f83850961 0x1fea72cce5303b9)) (q (w 0x5d43e74e5b9afa 0x9846484e5d917a 0xb7c17182c49cbf 0xf240bf8e5312e6) (w 0x165c2c986449ca7 0x398e194858c9cc3 0x2e02732c3151a89 0x2e06327865308ce)))))) (q (q (q (q (q (w 0x3652733c9dd13a5 0x399c1f44d958622 0x1a3416e86bc9cd3 0xef235ec1df147a) (w 0x63c36e42a18542 0xc00281a48dbb 0x39b624980c29cd7 0x39be0d0819f1031)) (q (w 0x1d6a738c82b1ba5 0xf0416a435586aa 0x39d603f81cc9ce7 0x74e241857703a5) (w 0x15de2b380fd0399 0x206273bc0fb02c1 0x392a73cc191031a 0x1cc6e94e4b8466))) (q (q (w 0x39f61eb875a9cf7 0x39fe1ca83291a89 0x3a060c7818b1049 0x1f415185f305a9) (w 0x74e0e981d085ab 0x3a0e10782170ee9 0x192a742c11f0dfd 0x79a743c3850a3e)) (q (w 0x31ca0f3c123013a 0x3622744c3d707aa 0x1f82745c7cf07aa 0xe144654ddd9bba) (w 0xe1469b4e8d90c2 0x147c60a447188e2 0x12c628f84b09d1f 0x2c003800d0e4d)))) (q (q (q (w 0x2cbe0c28b2e9d23 0x1cca749c20f0f9d 0x155c4744e95830a 0xb440e64e97923e) (w 0x17fc4204e9987b2 0x3a762ff889e9d37 0x12ba74fc69303c1 0x155435686f10816)) (q (w 0x12ac29e85410aa6 0x12be0fc87ca8817 0x2c12356c5590f95 0x63c40946f18ab2) (w 0xb1e1638d86960b 0x1bc40fc8e510e29 0x39463ad88628de3 0x361a29ac4e70a69))) (q (q (w 0x11866a684611a2a 0x1e9a68ac457047d 0x1e72750c20503fe 0x3942751c205042a) (w 0x2082728c00d1a9a 0x3a96006800b000e 0x3a9e3d5852d1195 0x2232472c8e51d49)) (q (w 0x14b43b94ea58a5a 0x15f475384990f2e 0xb2c22a4ea98af6 0x14b449242cb983a) (w 0x3a943d24eab8f7a 0x3ab62b187e09d4b 0x3abe3e785631199 0x15fc2bd85571a1d))))) (q (q (q (q (w 0x3aa42ab8eaa9d63 0x3ab675689249d67 0x24ca759ceb31d61 0x21ec45e855715f6) (w 0x3ad60148aec95f7 0x20a4458855b1229 0x2dba2adc8e71232 0x326c7164eb789b6)) (q (w 0x3aa4759878b11de 0x23347538afa8f17 0x38b623d856a95f7 0x3aa646484990f29) (w 0x179a72fc2471cbd 0x1c6a84eb9855a 0x10cc29b4d518016 0x351a75dc50f0a2a))) (q (q (w 0x21fa5bccb790b16 0x47c5814ebd82e6 0x59427681009607 0x4060968d450a1e) (w 0x13b658e89330fa5 0x156a58ec7d91d21 0xaba748c5ff0c02 0x66c0f642af9576)) (q (w 0x9ac6234abb8132 0x2645e14ebf9c96 0x3b0609a8b889787 0x130c0cd8a491b3d) (w 0x3b0e0cb8be09493 0x309a762c71b0f15 0x8643974c27824e 0x38de1b18e369d8f)))) (q (q (q (w 0x2daa18bc21b062d 0x146254b6b864a 0xb5618882d49897 0x2dfa188c3571a39) (w 0x165435b4b7f8b2a 0x34761008e108d6f 0x352200cc1f90031 0x16243124d49848e)) (q (w 0xb561eb82d49c23 0x33825abc20f16ad 0x4bc1184ce187f6 0xffc4254ec9826a) (w 0x133653484cd09d2 0x2fca425c233077d 0x17525f9cb93005a 0x20922eaca1d0e92))) (q (q (w 0x5d44734749862e 0x9645054ecb8fb6 0x3b3619882329417 0x21f643e851f1101) (w 0x3b3e48f85f71231 0x246e48d85f71229 0x3b4647a85fd117d 0x372a769c5fd1199)) (q (w 0x3b5632a86510ac6 0x3b5e04585fd0f21 0x237e47e851f11bd 0x3b6644485f7110d) (w 0x3b6e3ed85f70fb9 0x3b7647385f711d1 0x2eb64468bad1101 0x1f5276fc55711cd))))))) (q (q (q (q (q (q (w 0x91c6e44ee19932 0x3b8e26185469b93 0xf2c772c171074d 0x34ce2ae8d329dcf) (w 0x2462774c5f91189 0x21f44464ed39da6 0x3bae1988d7290fb 0x3162776c5e9131d)) (q (w 0xcd46b94eef84b2 0xbcc5be8cbc9de3 0x26c6354cbd9b0a 0x281e0998a0698d7) (w 0x3bce7508ea30fd9 0x328277ac2130f05 0x1e7a77bcc79042e 0x8543d24ef9842a))) (q (q (w 0x2dac3f34efb90ee 0xccc59b8efd8b16 0xccc1378aec966f 0x3bfe10d8be084df) (w 0xcc4574c13315d1 0x49477b81ee9e03 0x8744ff4f0383e6 0x3c1e0968a089e0b)) (q (w 0x3c2611a8d471c95 0x3832593c0a1164d 0x29ea1fac55707ea 0x892785c37b01da) (w 0x62c5824f0d8142 0x320c3f681f90f96 0xeec1988230960b 0x4b46df4f0f877a)))) (q (q (q (w 0x6640c787be9b7f 0x3a160928e849e23 0x3c4e0ca81870e4d 0x153425285510ae9) (w 0x3bd43d345758a9e 0x7cc6978aeb1e2b 0x3d410f81609e2f 0x1bfc74281ea9e33)) (q (w 0x8243d34e858f3e 0x6140f787cb024a 0x1fb278dc06303e6 0x143c06c44af895e) (w 0x282278ec5170a3e 0x1e7a620c1971882 0x1e6a78fc0e31b7e 0x326a790c185024a))) (q (q (w 0x4b43ce8ea51266 0xaac6ea4f23820a 0x3c1e783879e9e4b 0xaa4793c331077d) (w 0x8fc1218d669e53 0x225a6b3cf071c96 0x8143df46ad8d5a 0x1fc2257c4af041e)) (q (w 0x1fea795c893040a 0x3a12796c89f040a 0x1240b04e85842a 0x81437f404982ca) (w 0x12bc582818b1e5f 0x3cbe79788129e63 0x3be64098f031df1 0x25f2335c6670cd5))))) (q (q (q (q (w 0xcd45c64f038146 0xd640ac839e971b 0x2ef41bd80ef04b2 0x4cc19a84c71de2) (w 0x6540cc872882b3 0x3bc62fb88a0977b 0x11a799c2191a5d 0x10344644f359b1a)) (q (w 0x21262ff88489e6f 0x133c1fd84e71a3d 0x347e778889e89cf 0x122c46385f71189) (w 0x1c0c4e08bdb0a76 0x3bc6255857b0e36 0x3ce647385fd1179 0x3cee2fb85fd118d))) (q (q (w 0x3ba679d8ee91225 0x38aa79dc5f712ad 0xab45578da705e6 0x3cf659b858d1dd2) (w 0x156a79fcf011acd 0x18042fd88d70a3e 0x3cf40238f3f0bfe 0x3ca4154884a9e83)) (q (w 0x18642d689129097 0x1c0c3b885d517b6 0x12ac2bd871b0e3a 0x3b3c48d85570c5e) (w 0x147c3c445ad8f12 0x212c2d6c5ad1e87 0x32a27a2cf411e7a 0x32a6767891b0aae)))) (q (q (q (w 0x3d1e1f283c11e1d 0x15f448188b31701 0x246c2ab862f0baa 0x1b644fc89b31d9e) (w 0x129468f8f470da6 0x145c293852b0a1e 0x3bac1be81331952 0x3d044258f451ace)) (q (w 0xaa477e45d59e7a 0x383a77ec333077e 0x364316851f07ea 0x3cfc0238f091896) (w 0xeec1e08efd04de 0x9be79e85d50666 0x1756137884911cd 0x3cf42ea884b1db9))) (q (q (w 0x3cdc48a426f84de 0x3c8a2eacbd90a06 0x139c56848498272 0x38161c78e0489cf) (w 0x232440b817f0815 0x1e42205c5fd10f6 0x102c443855b09c2 0x4145068a2f0232)) (q (w 0x270449c8e610baa 0x3ac438d871f0e06 0x173402780d90a3e 0x1a4c76b81de8817) (w 0x3ac4517872515f6 0x24b42fe8ea68ab7 0x139c082812d0ab6 0xaac0c0840b1e06)))))) (q (q (q (q (q (w 0x241378e2b1dd2 0x24b42fb87b68817 0xb6417e8bba8bab 0xf245a083e505f6) (w 0x23fc44f86db0cce 0x155c2bd85ff0e4a 0x221c2fe887a95f7 0xbe477686549cc3)) (q (w 0x3b5e2ab8b710792 0x2462776c8cd1126 0x3bb42fe889f1dae 0x3b5e758871d13f2) (w 0x34c2776c30d1ddd 0x1eaa698c2ab1b4e 0x39fc4968eef8bfa 0x3b5c28f852d01b2))) (q (q (w 0x353415581811cc2 0x38ac77689911a62 0x102e137840b1dd2 0xfd2496c51f1d21) (w 0x3b5e3178e918792 0x221c48a8efd9232 0x3c8e02385ff113e 0x1c6409987631e39)) (q (w 0x24b406c8f230bfe 0x173413780470816 0x2bec48c492d9e6a 0x11c1b185ff110e) (w 0x1f9a57dc6150a3e 0x3c8e11a82430466 0x24b41378afb01b1 0x24b4791833515d2)))) (q (q (q (w 0x3b5c4e6492d8816 0x2ba6409880f0e46 0x24e45ed85a70c89 0x15ec38d871f0e06) (w 0x222c447862f0aae 0x224a57dc51f110e 0x17f44668cbb1d22 0x36457d851f1d23)) (q (w 0x3bf444f4ed784de 0x36457d851f1dae 0x17f44644ed784de 0x3b5c79bc9151dfb) (w 0x168c1be840e9daf 0x1dc449c86450c92 0x18bc2bd871b0e3e 0x221c445888f0aae))) (q (q (w 0x227c3388918881f 0x15ec38e89f91d22 0x24622d1c133081e 0x168c2ab86719d22) (w 0x9bc79b8133081e 0x103e76b840b1ace 0x318c18485f30c25 0x26342fb83951112)) (q (w 0x29ba2d1c8871d4a 0x318e2ab862f0792 0x3a461be8893119a 0x17f444f8c631231) (w 0x2f12631c37d1d22 0x3184369830913f2 0x155c1e4839507ca 0x228c49187b9131a))))) (q (q (q (q (w 0x145c289852d18c6 0x36624c6c37d0266 0x26342d14bc59e76 0x3c2c6b982590b1e) (w 0x145c78e851301da 0x3b5c6b38133081e 0x103e496840b04de 0x47c62589510f49)) (q (w 0x18b44e484fc8b1f 0xdf45d686490b4e 0x1c0c49c858f06ee 0x3642bd871b0e3e) (w 0x223c19a81590aae 0x163e43b8887101e 0x36aa2d1c5fd1125 0x1c9431686db134a))) (q (q (w 0x155c1e4857b07ea 0x290c2fe88cd12a3 0x9bc205858f1e46 0x24624c6c92d081e) (w 0x3c8c521898d12a2 0x102c496840f0b1e 0x5646b3426f84de 0x36428f826e82b3)) (q (w 0x102c496840f02b2 0xc3412c82ee84df 0x9be1378f388817 0x103e03680091889) (w 0x3c3a2c7ccb51e1e 0x115c622492d981e 0x2636794884b12a3 0x212c79f49a59d36)))) (q (q (q (w 0x347c4d289c9958e 0x353a4d2c89f04de 0x3bb464983bf1c52 0x24622806700da) (w 0x39c4ad8bdc975b 0x152c6f9891b0662 0x9bc49683c1134a 0x12a4317891a934b)) (q (w 0x24b41e089a50aa2 0x9bc79a8bad1d9e 0x3c3c20783bc934b 0x25460048950881f) (w 0x152a5d6c5ff0e31 0x18bc25485510ec6 0x1d8c2ff89148ec7 0x25447078047175a))) (q (q (w 0x2634023840f0782 0x2f12207c26f134a 0x267c76747639926 0xc943b149519236) (w 0x3bb41538067077e 0x152c2a684c51ace 0x24b41e089510aa2 0x2724207826f1e6a)) (q (w 0x26c2207c26f081e 0x12942a8891b0c5e 0x1d8c033854f0a9a 0xa9c1df8315064a) (w 0x281c6b38ecf1dda 0x3cd449683c10f12 0x103c28f851704de 0xf8628f83e08ec7)))))))) (q (q (q (q (q (q (q (w 0x11c1f08ac71e7d 0xf86137840f0ec6 0xf8442582a91ba9 0xf86137858d0ec6) (w 0x153c09684570f3d 0x364503852d1e3a 0x2fa2207c5170a3e 0x177c2a685e90aa2)) (q (w 0x1e2624c87808ec7 0x2064496c0ed16bd 0x2a345ce498d8bfa 0x371c395873504a2) (w 0x1c6425f8403083a 0x263445888ff1202 0xf244cf862f094a 0x2f741be8d0d1cc2))) (q (q (w 0x115c73083c9133e 0x2e2c2e6862f0ec6 0x290c774858d1e6e 0xf8613783e11da6) (w 0x281c6b38f251dd1 0xf8428b851f01b2 0xf862c6826f1c56 0x1076219843702cd)) (q (w 0x1c62219cb371e11 0x11c2ff8d8d08ae 0x1c0c13f8d38886f 0x2d0400586d10652) (w 0x347c76782f90612 0xbcc7308e290b16 0x3bb4033806d08ae 0x147c21b8f2301b2)))) (q (q (q (w 0x1324261843301b2 0xf842a5854d094a 0x16446d9427f84de 0xccc21983bb0992) (w 0x18a427a89868867 0x3b3a21bc33515ea 0xbcc7308d1f178e 0x1d8e033806d08ae)) (q (w 0x26362d3848f1189 0x26340ac85031489 0xddc070810503be 0x18b427a8645130e) (w 0x3c8c19a84370c52 0x1a4c38189390ec6 0x1c9438d871f0db6 0x153c2a884330af6))) (q (q (w 0x4b42ea415984de 0x14b42078f1d01b2 0x56613781590a3e 0xe5432a83c90f4d) (w 0x188c2f283770bd2 0x264469882ab1a9a 0x38468d810d1dd2 0x1c0c4fc84fd1cc2)) (q (w 0x41438d871d141a 0x3bb428f85750af6 0x130c2a18f2301b2 0x38ac0ac84a50992) (w 0xf8413f85510866 0x114221415984de 0xf4c76d40458b92 0x32544a88ecf1a3e))))) (q (q (q (q (w 0x3b72137c159031e 0x32a476e427f8b5a 0x9fc6b38eeb06fa 0x26f43d3426f84de) (w 0x1ebc75587b91dc2 0xbe47a1850f025a 0x24034818f16fa 0x14b428b8f3502b2)) (q (w 0x3c7c28743e184de 0x145c0ac83e104fe 0x9fe137852d0a3e 0x246c76789bd1db5) (w 0xbcc17c8d1f1dba 0x3c1c0318069031e 0x14b413f80eb09a2 0x9be79a815904de))) (q (q (w 0x3b3c2ab8ef11235 0x1fd213fc0d91e72 0x1c9434981db0ab6 0x41409c812d0f16) (w 0x9bc0b6827f09ce 0x1a479a81810012 0x1a24762427f82b2 0x3642738849025a)) (q (w 0x60413f851f0a5a 0x3cd40ac800900d2 0x2ba4410427f84de 0x16b41be8d7287c3) (w 0xf840748edd1952 0x9be13f826f02b2 0x3c1c78f80eb1e39 0x103e28f852d01b2)))) (q (q (q (w 0x9be0ac827f04de 0x9fe0cf81a11be5 0x10ce45385630f95 0x3b3c68f8c151db5) (w 0x36340238b7d05f2 0x134600480690322 0x3b6c3178a3317c9 0x246c7678ed91a3e)) (q (w 0x9fc2688df3031a 0x8841be810089a3 0xf242b1818114de 0x3b6c2ea80470c5e) (w 0x246c7678ed91a3e 0x1a40cd81911b1a 0x145c28f80d90a5a 0x147c06c8a071be6))) (q (q (w 0x9bc13f84d10a2e 0x32fc79f410182b2 0x12ac658426f955a 0x1c8c4e689ab04ff) (w 0xfcc46b44d19042 0x20a445888e7122a 0x23ba2adc5ff0c02 0x17a41e0853f1daa)) (q (w 0x179c2f08b1b088a 0x27e42ad80470552 0x15ec38d871d1382 0x5b4268818b192a) (w 0x13462c68aad0b9a 0xbcc344808316b5 0x11c17c88570552 0x6542ff89bd0fe6)))))) (q (q (q (q (q (w 0x206c45588d30fa2 0x1b7444a88d711b6 0x147c29588cf1356 0x2ab413784d111be) (w 0x9be0ac858d0202 0x158c268c51f133d 0x273440989ab07a6 0x67c3938d670e46)) (q (w 0x564556826f0326 0x402137c1010b1a 0x156e0ac858d155a 0x9fe451827f114d) (w 0xea41c782b50641 0x1b6c33383e5074e 0x267c2cb86390e4a 0xf242ab83f50af6))) (q (q (w 0x2bec13f867116e2 0x3ce406c80c502da 0x9bc2ad83e106c6 0x3ac0718ad102b2) (w 0x564137855b07c2 0x9fe0ac855b081e 0xf8638c85fd1031 0x10cc207c3cb133d)) (q (w 0x21dc45188a70f96 0x16b61e98be48ab7 0x17263ed85fd0f9d 0x2e6c19045ad8b5a) (w 0x1c941c780190cce 0x22d441887ff1116 0xf4c62a8c1516ae 0x165c6e586390c5e)))) (q (q (q (w 0x6342ad8ed30b5a 0x5b41f080c5032e 0x15121c7c58d155a 0x3c7c5038f1d0462) (w 0x145c28f852d01b2 0x9bc13f8aad071e 0x16340ac83630202 0x13e40cd8c408203)) (q (w 0x3a4075862a84df 0x18c0348bfa84ff 0x124c309438f80d6 0x172c18485f31292) (w 0x261c12c83fb1a9a 0x3c74316837d06b6 0x9fc314837706f6 0x3c8c07480e301d6))) (q (q (w 0x4047748e2b071e 0x8543b9410182b2 0x4945758159842e 0x290a2a2c1f31e2e) (w 0x204a2adca2f040a 0x2f840f585451d0a 0x3cb22a2c1f303ae 0x11c2a285ad8bfe)) (q (w 0x83c78945cb8202 0x3c822eacb050332 0x3c6c0f7820f042a 0xf84338c1f300c6) (w 0x3a7410785c887c3 0x11c08083e10306 0x63c79843e18b96 0x16b402345cb895e))))) (q (q (q (q (w 0x1c9a1f0c10107c2 0x1f942b545ad841e 0x15142d18f2c8dbb 0x81451745a38202) (w 0x151608085450b46 0x3a0c3e5820d0f05 0x60c0f780a1041b 0x7cc3388ef901c6)) (q (w 0xf8408085450ab6 0x1fe4102889c8203 0x2fc0218d9287c3 0x1ec04d8a5f0aee) (w 0x232a2a2c30f0302 0x4042adc9170bfa 0x32d4032897c8b47 0xf244ef458f8b1e))) (q (q (w 0x351c6b246718d8a 0x1fce0028bf28ec7 0xe7a3fcc2a7077d 0x8cc725837b024a) (w 0x206e121823f045e 0x1532410c13317f9 0x2afa424c4530342 0x2d8c72f4857898a)) (q (w 0x234e5368650919f 0x2d1a46bca610c31 0x38dc6064917820a 0x1dce10587729237) (w 0x1dd24a8c1371711 0x2efa3bac2070422 0x1dcc3cd498d8262 0x269626489708ee7)))) (q (q (q (w 0x26ae1e9862f14dd 0x29ba4d8c19b1469 0x4dc41e49c98c5a 0x284c2c48bf6907b) (w 0x1dce3ba8772946b 0x1dd643d85f91111 0x206252fcacd10b9 0x11d422c4a619c7e)) (q (w 0xb4014851294db 0x2b362fc88cc951b 0x17e43ee4ae9923e 0x17e44824afb8f9e) (w 0x5fc29e4b059186 0x2d1e0458798966f 0x1edc5adc3c90199 0x17e447b88a1123a))) (q (q (w 0x2dc66708e2c96bf 0x22825c4cf2b117d 0x225a5cdc8f7040a 0x17e45cd4bad840a) (w 0x225c5ad87ae977f 0x1e1a5e2c8e111da 0x2f9645f8893042e 0x1fd25f4c2170f25)) (q (w 0x2e6c3fe4bad975a 0x2e6e2fc88f68ffb 0x1f2c3d381f50fd9 0x2fce0fe879a83eb) (w 0x2fee45082150f6d 0xfa25fec13717e9 0x17f448c470d8e1a 0x303e5468818981b))))))) (q (q (q (q (q (q (w 0x31061fc83fb0ad5 0x7ac0f78185181d 0x3343d58219024e 0x22fc44983c91196) (w 0x303e4c6856d0aa2 0x23da622ca8d0151 0x8d43f34be997d2 0x106c0c28c7d0e8a)) (q (w 0x144c0f581ef09d2 0x15b40938ba118d2 0x15b410c898d1882 0x303c2a88b5f0e8b) (w 0x8443c64b5f9c5e 0x307a0acc1590f62 0x28418b81ef026e 0x26342b6874502b2))) (q (q (w 0x6146224c0f83e6 0x56409381eb03de 0x8544124c4583e6 0x28d64c68a3498c7) (w 0x177c20d8623191d 0x15ac24084750de6 0x4e4287851309d2 0x3acc7684ca99882)) (q (w 0x1b6424089b30de6 0x26842748b2d0ad6 0x1d145e28ca9146a 0x1d1662083a10aa2) (w 0x177c20d8623169d 0x15ac24084750de6 0x4e4287851309d2 0x1d147154b4f9882)))) (q (q (q (w 0x13a42b584810de6 0xe846208b4f146a 0xc5c41e8f228e8b 0x15b43a2821b107b) (w 0x31123a2cb5f131a 0x1d140f98c0f107a 0x29023a2c98d0ada 0x13a42b584810de6)) (q (w 0x1d144498b4f146a 0x1d1662083a116be 0x15ac2408e170bbd 0x2d3c51a84e915c6) (w 0x31041d08acd123e 0x1d163a288cd1222 0x20f647485f91179 0x19c4488c6d31659))) (q (q (w 0x2cca51ac8bf1d1a 0x23dc3c986710d16 0x2382520c17f0bf2 0xe144884acd975a) (w 0x23dc437891d0ce2 0x2a7a488ca350bf2 0x99c1be82ef052e 0x11c774891119aa)) (q (w 0x24460bf83c90e7a 0x1bcc2c484810db9 0x13d43338bd68dbb 0x19542b5876f09d2) (w 0x1bce2a885e90902 0x28d624c89b91665 0x27160bf89c5166d 0x29043698671117d))))) (q (q (q (q (w 0x244417c830f1682 0x2e22488c73d008e 0x3846ed8911177e 0xa5c23a85e49223) (w 0xf244e2856b0de6 0x284c52184a509d2 0x3840bf89110dba 0x1bce3a28c410aa2)) (q (w 0x17f447486dd11cd 0x1bce37988bd0bf2 0x233457486dd1819 0xdba379c6f30e8b) (w 0x1b144ef436f81ca 0x27160fb8bf291d3 0x31a44d481851031 0x24440238ec70432))) (q (q (w 0x26a627c88c70bf6 0x49c6348e9503d5 0x24440238ec70432 0x15b44d485f90c02) (w 0x310427785370dba 0x244636e883d0de6 0x3b1c1558c690461 0x86471385e5008e)) (q (w 0x2cfa4d4c4750902 0x1fc45c486718ce2 0x154445f88931352 0x5841bd8a669353) (w 0x294011802b055e 0x6ec5678f230c46 0x17940f581ef00ca 0x49c10c8ec70bbe)))) (q (q (q (w 0xabe27785370742 0x3b445178f2d0ce1 0x26a41578a430bfa 0x11d424085170aa2) (w 0x3ba479c84ef0a6e 0x13bc2b58c410ada 0xabe3a289110de6 0x23da338c41315e5)) (q (w 0x7dc3fb46f397f6 0x1d1625788990faa 0x143c5fb80e50c55 0x26a65cd88be9223) (w 0x58a4efc9e303b5 0x196a4f1c0f50242 0x26c7974a418716 0x56478a889894cf))) (q (q (w 0x2b8e7498892953f 0x27143ce82070f7d 0x384c46641f583ea 0x203c051806e938b) (w 0xa9c3ba4b37877a 0x294c7178b370462 0x13bc29b498d931a 0xabc10c898d1882)) (q (w 0x70c0db81c514da 0xa6c3ad41c38ada 0x1c144bd498d865a 0x20fc1de83bb1b5a) (w 0x88e111877514db 0x2f7a59bccd30e09 0x2cdc3ba8b3f907e 0x7141578223061e)))))) (q (q (q (q (q (w 0x70e0e1856d036e 0xcb420b8a25000d 0xef41dd8b3f0536 0x70e0e18e2e8447) (w 0x71415782230ee9 0x13bc2b58401036e 0x6de71781c30ada 0x3c8a0e1c2af0ee9)) (q (w 0x61c6128da512aa 0x1e2c7538ab28447 0xbe43864ab39196 0x8c25282f50a7a) (w 0x9a409581630a22 0x62c0dd8819082e 0x6ee2a8816d031e 0x14461de898d0775))) (q (q (w 0x6ec28883d71d15 0x6bc2e085c71566 0xfa416d81de8e1b 0x1b6c34986c106d2) (w 0x1e2c3d587250216 0x36241868612931b 0x29b41ea83d70bea 0x2184386898d0376)) (q (w 0x2c142b68b711d1a 0x77c1808c328377 0x27e40a48e0707d2 0x1c9438e86db0d26) (w 0x22c51a857d02fa 0x1e4c43783850932 0x393c4168903123a 0x2db432545f58bf2)))) (q (q (q (w 0x1c7c36d893907d2 0x250475884810e4a 0x21840dd898d0a2e 0x2c142fa88cb1d1a) (w 0x15446ed80e11352 0x2dc40db81c30446 0xa9c6c141bb8ada 0x4b46a38f0915c2)) (q (w 0x323c1bd895f0266 0x2ba22fac33304ce 0x6ee0e185f50376 0x2df22f6c2690bd9) (w 0x17d60c7818b0462 0xebc11884c70c51 0x1c3612e89c318b2 0x3a2c3c9c5f912ad))) (q (q (w 0xf540d785910e1a 0x17b42fa8b3f07ae 0x15b40e181bb061e 0x31b41f088f28377) (w 0xf541eb85910e1a 0xc3c2f685f5167e 0x70c11181bb12ee 0x38bc41e856d036e)) (q (w 0x9ac09d8aec836f 0x1a40c582308377 0x29920e1cd63172a 0x6dc7744223830e) (w 0xf860c58234836f 0x16fa2c8c41712f1 0xee2386c41704d2 0x2cfc4bd818b0462))))) (q (q (q (q (w 0x63c1f0483f907e 0x63c0c5881887c3 0x26360c38ca4923b 0x3982536c2a70461) (w 0xabe15781b70dba 0xf9417c83c118e1 0x120423a8a109567 0x13a42778a12967f)) (q (w 0x310436e8b3f0ad6 0x1b7471582af036e 0x14445041b7836e 0x2acc1f440518f96) (w 0x13be57188be855f 0x200236ec6e50e71 0x1fa2372c8fb040a 0x7c239cc867040a))) (q (q (w 0x1fc2509c1eb1e1a 0x358a559c893147a 0x232a59fcb9500d2 0x2aa43a94b4f9976) (w 0x2aa45524b5f9a66 0x12144a64aa9874e 0x12242be494d891a 0x2704349871b03ba)) (q (w 0x25364a6853f0e2a 0xdec64781330461 0xdf418a8a8096db 0x2a061338c1906f6) (w 0x1fa25b8c2f3008d 0x285a48dcd971236 0x279c2824a178796 0x1f6c1e588869737)))) (q (q (q (w 0x9c60158270975b 0x2f160ed89331b39 0x7323f9c0290fe5 0x24a45964bd780f6) (w 0x3354023497392e6 0x321414f858497bf 0x2fce18385ed05de 0x2fee0b88dff1841)) (q (w 0x11a2526c1331499 0x5c40ee4469892a 0x303e0c98d5e981b 0x1e52610c28b1b91) (w 0x2409f4c33861e 0x35c36f413f8006 0x32436f40d789ae 0xe5c18f44d789c6))) (q (q (w 0x76a18fc2610b8e 0x326083814d0192 0x41e0f581830e45 0x2322271cb2f18a2) (w 0x33ac05d46df8c02 0x85c2718794965f 0x8543dc820f0fbe 0x138e0f982050ffe)) (q (w 0x31160a880fd165d 0x47409183170e45 0x1ee43ef879509c6 0x85410782170ffe) (w 0x47439144e3840a 0x249c0614ca98246 0x138c451492782c6 0x32ee051873089c7))))))))) (q (q (q (q (q (q (q (q (w 0x34a201dc1990075 0x1b7c42a4d0d8012 0x1ec0c281cc8dbf 0x138e27188f890ab) (w 0x20aa68dc39518c1 0x347e1f483e504ea 0x14ea694c19d0a99 0x2f6444b4d338aae)) (q (w 0xcc407183be9a73 0x67c0738a689abf 0xbbc6b782f69acf 0xdc615383711a9e) (w 0x22926b7c13b1025 0xcc41174d738202 0x36361bc837704ca 0x2a6c9c5571131))) (q (q (w 0x2b0e1538c931586 0x16fa6cbc5251149 0x4c44094d9d84ce 0x2fc41794da5826e) (w 0x7865cd81e097e3 0x34d26d5c30d008d 0x2d0a69ac00b000e 0x44442e4dad9916)) (q (w 0xae41d44dc98f4e 0x268452f42c38586 0x285618d8a149343 0x11a52fc0e31025) (w 0x2f1443f4dd592c6 0x11cc5b944ed89da 0x96466b4b738bbe 0x2f1615482ae84b3)))) (q (q (q (w 0x2d9e5b384310b6d 0x224a66bc29f1b0d 0x2f140234df39d1a 0x27c01e80c09bff) (w 0x381e2ab857a8183 0x30a49bc93703b9 0x732707c07f093e 0xb941b44e1381ea)) (q (w 0x38a601684189c2f 0x38b616982cf1a75 0x9c6179827105dd 0xd4419dc0ed0675) (w 0x9ec5c24e37877a 0x38a62188e28970b 0x24f24b2c31512c9 0x14fa49ec2f90b82))) (q (q (w 0x29a71fc6550ba2 0xbcc6868b7d032a 0x27d42b1899e9cbf 0xf546364e8590ce) (w 0x190c6144e8b87ae 0x1b0408d8c4f1b02 0x1c441ce89e50e2a 0x147437446438956)) (q (w 0x14842bf451d8a32 0xaec1a58a848e23 0x3240a682790026 0x9e60ef814f07d2) (w 0xf9418083031481 0x12744fd42bb87ce 0x7dc3b0434b8936 0x9e613c83e48937))))) (q (q (q (q (w 0xf9224ec28b18b1 0x15743ee492b9256 0xe1443b4a41923e 0x7dc3f04a85911a) (w 0x138c5dc4e91914a 0x2262749c8710ffe 0x11ac35b4e959d42 0xec156873a9d37)) (q (w 0x27e44d783a48e77 0xc344e149af8d8a 0x140c4f08d809d3b 0x5c446c49e18222) (w 0x135425a48d99dce 0x2eaa25ac5030a0a 0x123c28144d588a2 0x3ac61c289209d43))) (q (q (w 0x2e9a5ccc4731731 0x87c6724ba781c6 0x3ace17b804699cb 0x258a762c3850e85) (w 0x3b3e15482f30506 0x32fa6dfc1291b7d 0x7f44224ed58b1a 0x19c6894ed78706)) (q (w 0x3bc60c581ca9db3 0x2392637c2ad18dd 0x59a472c397072a 0xaa40234ef981fa) (w 0xe5419283769e0f 0x46c5cd8bb89e1b 0x153454c854e9e2b 0x3c5e184875a9533)))) (q (q (q (w 0x3c6e192840b05de 0x1fdc0fec1fd1d29 0x383274acef30f62 0x22524ddc3e71376) (w 0x3c6a69cc8a31a72 0x33bc3fb4e0d854e 0x6840c78a5699df 0x1fec68e87909e3f)) (q (w 0xaa42f047fb913e 0x13ac4c3892c8bc3 0xccc5948aff10c6 0xa1453f8d86913f) (w 0x1d8c7378b6a95ff 0x15d2594c3330fce 0x4147258ae300da 0x3c341ab8b0307aa))) (q (q (w 0x232c45f88bb0a3e 0x2b8e7378b9515de 0x2b8c6a683971a91 0x16245778b950592) (w 0x232c45f81011cde 0xf5c5bc4ae39652 0x2d5c6a6826b0f9e 0x4a41be839506f6)) (q (w 0x2b8c5738d6516d7 0x233444983331652 0x232c45f88bb0a3e 0x35945b5876295c7) (w 0x2334449833315ce 0x1f3c1eb81c295cf 0xdf41cb8b571a9a 0x99c7054b299126)))))) (q (q (q (q (q (w 0x16244638b2912be 0x2b9c46683330fce 0x22fc46588bb0a3e 0x99c70588c696d7) (w 0xe5444f895f0b12 0x2b8c573810116d6 0x232c45f88bb0a3e 0x1c0c4b48db295c7)) (q (w 0x3624368862d12ea 0xf5c1ea8ba913b6 0xccc08081c30782 0xe445ab87cf042a) (w 0x22ec28f8ae30f56 0x224c46688cb117e 0x11c2de8e2692eb 0xa4c5768cd30062))) (q (q (w 0x2b9e6b2825f0516 0x64c2528cb11179 0xd6c53f8db302da 0x25d46b28ae7073e) (w 0x8541c88b570f9e 0x22ec28f8ae30f56 0x232c4668893117e 0x323c70488c492eb)) (q (w 0x6ee4ba83330376 0x155c45e84c319d9 0x70c1e080cd0aa2 0x14b41c88b570f9e) (w 0x16d461d41c39126 0x4b43f3837b1652 0x70c3d58e7f1a8a 0x232c4ba81bb0202)))) (q (q (q (w 0x6ee19988bf119a 0x70e019803115d9 0x3ad24bac2651c11 0x35345004ae38056) (w 0xccc57782c915fe 0xdec5ca8357050a 0x35ea500c33306ee 0x6843914ae78766)) (q (w 0x147c2bd4b29833e 0x2de65d381f096d7 0x312a5d3ce9f0e15 0x6647894c3b8012) (w 0x7f60a281fc9897 0x3c02581c3951605 0x60c77f4cb1800a 0x2086002882099db))) (q (q (w 0x32ea18fc313063d 0x86c42a429d853a 0x19c61fc867090ab 0x178265dc0091acd) (w 0xa1424e4d459c5a 0x12761018a34850b 0x2fea51ac229147d 0x164c5c241f783ee)) (q (w 0x163e0cc858e947f 0x35a022c3fb0089 0x66456140d787de 0x1cee004873a9587) (w 0x31122a2c21f0a89 0x89c68f4b85843e 0xff61fe867097f7 0x112338c0091979))))) (q (q (q (q (w 0x28c56140458942 0x15160c885449587 0xbfc498c93103b9 0xb4c53e40898112) (w 0x31160918ca294fb 0x3202531c18914c5 0x6843fc4cbd8a3e 0x347e65e87f68ff3)) (q (w 0x1fda55ccab90fd1 0x25fa258c7ed0962 0xb6c4e949dd93ba 0x352620b823485b7) (w 0x352246ac2f911a9 0x29246cf8515032e 0x2a341204a498986 0x2a6a4c2b100ca))) (q (q (w 0x3af2230c4611a2e 0x2d1c4014d679b1e 0x15344df87c8968f 0x26fe29c85510ac6) (w 0x142716cefb1101 0x225c44c88930d5a 0x1ab60b9894c80a3 0x118247acf2d11e9)) (q (w 0x7d2230ccdb1672 0x75274fc1f3039e 0x1760d681a700ba 0x11a74cce99039d) (w 0x5fc43d4e319c62 0x18aa75ac7f1117a 0x2d5275ec4c7066e 0x18c0d642838506)))) (q (q (q (w 0x2d56033845e835b 0x3bee0028009014d 0x1d1277fc34101a9 0x2292780c1f303a2) (w 0x2ae440046e58dca 0x2a16542885a9e27 0x2cb2790c4f10c81 0xdf41164f2b870a)) (q (w 0x3c62116c29716da 0x25044f14f198242 0x36c66d887f69e5b 0x3ba798c5571199) (w 0xf4c4474f358242 0x73a79dca330f92 0x3cc445e405d80ba 0x3c5e1868f169e63))) (q (q (w 0x153a79ec21b1d81 0x2ca624c54d1892 0x66c54840b38792 0x3cfe18a89f29523) (w 0xe5458189671c95 0xf2418d892292cf 0xa527a0c3a9075a 0x248a14ac25d061a)) (q (w 0x82c3c64d559aaa 0x82e10687d51132 0x18aa106cf3b10ed 0x152c5fa80e3046a) (w 0x130c5ac84570a1e 0x125c6e94f439dc6 0x28d27a2c57b0afe 0xe9c1d28057056a))))))) (q (q (q (q (q (q (w 0x1e741c88800946b 0x96618682588f3b 0x147c7a3cd5b01b1 0xc2c6394f498a2e) (w 0x34ec5184c73860e 0xebc64681609e97 0x28c27a6c0e501be 0x3d2a7a7c18b163e)) (q (w 0x3d347a74f4b98e6 0x1041228f4b07ba 0x333e0f98c73199e 0xb5c4b689c3145d) (w 0x11ac2b2496d8742 0x31cc4b68a308acb 0x7d60fa83d51d12 0x25b6518830f1a75))) (q (q (w 0x91c66741f583ea 0x3d477841f583ea 0x1d14744896c98e7 0x3843ff41f583ea) (w 0x25b618d8b5e81c3 0x58a3a0c4ab0e81 0x2aa1acc16906b2 0x17e46c44b5f861e)) (q (w 0x366c3e4495792ae 0x333e6c7887f02e6 0x120a558cab10f9d 0xa4c2de4d8f80ce) (w 0x3a406f81cc9b37 0x70c20c4e89867a 0x9846cd895e9de3 0x3d2e1c887ca9b37)))) (q (q (q (w 0x279428184871295 0x252e344871b0d1a 0x3d3647d82170f2d 0x1e6a64fc005193d) (w 0x38c4f94f4b9e96 0x162413f4f4f866a 0xf1c54e849a9ea3 0x13ac26d8da08937)) (q (w 0x83c3d344db8972 0x21da54ec79b0f62 0xda46d0c0831c46 0x1a4c36089931266) (w 0x1c9470388a69c47 0x2684452852d1c46 0x1e9c42e810b03fa 0x6c02a80009c47))) (q (q (w 0x76c06483691b02 0x1a4c33e86c11326 0x18bc62a86490ebe 0x14b44088891114e) (w 0x3682064c10b03fa 0x1b044c983691b02 0x3226d0c10b0d26 0x22947118da10e4a)) (q (w 0x3263d389a110ba 0x1d7c544862f114d 0x388e21484d69b43 0x5341b4801b011e) (w 0x1b044c981db029e 0x11946d086930cfa 0x224444d857f0af6 0x42c0fe852d1022))))) (q (q (q (q (w 0x1b0470b89929b43 0x11c6d087250d26 0x22943d3810b0192 0x1eb2064c9a110ba) (w 0x104420188130556 0x144c38284b7098a 0x204a6d0c89d0a1e 0xea270bc1210256)) (q (w 0x47460947598eb2 0x2c9c4d38db718d2 0xbbc2da8cbe9827 0xcac28a8f171bb6) (w 0x346444e83bf01da 0x28ec63c8a0d077e 0x7c429c86150fe6 0xa8c57f4d199c4a))) (q (q (w 0x3d4e63c8a3a9c4b 0x2f9a793c97d1e4e 0x34a42c783bf038a 0xac09c81eb1402) (w 0x3d4a5f3c97d00ce 0x34a609c897d16ba 0x228c7a9cd19112d 0x31ba7aac1391402)) (q (w 0x1940338be714b6 0x296e7aa8d2912fa 0x3bac1988e25077d 0x34a40158a5b1026) (w 0x2b8252dc97d113a 0x204c6a48d6d02ba 0x329c3bd82b10662 0x3c9c0328d19112e)))) (q (q (q (w 0x28040f588a314b6 0x2e4a158c13912fa 0x25ec58f477b8986 0x3a741ea8e7c94b7) (w 0x28ec34f8b1f0552 0x204a5f3c89d1486 0x30a268cc1eb0306 0x33c42014c298c5e)) (q (w 0x11ec2a34d298dc6 0x10e426184a3176a 0x128e4bc80468873 0xbd413282671ae5) (w 0x2c645a4808310ba 0x147c2bf87250d26 0x378c42e4979914a 0x1c9434982f504ce))) (q (q (w 0x28aa58cc51f0afe 0x20c5dc885d1c52 0x1c9434984f91632 0x290c249851f0afe) (w 0x183430887ed12ee 0x2c663c188a51132 0x1e9c7638c691025 0x7cc105821315ae)) (q (w 0x376a109c7831132 0x2b7c43b4bb5931e 0xdf444b8b1119aa 0x252425284ab062a) (w 0x228c31786190c36 0x1c6c3b88ddb0b12 0x2d9c2c1851f0afe 0x2b7e521849309f2)))))) (q (q (q (q (q (w 0x18343088b190426 0x2c4645388a51132 0x2264306861115bd 0x204a56fc8a7114a) (w 0x2b5c4b581ef19a6 0x18440508adf03e6 0x17b45214adf9622 0x18bc18d8a8e9633)) (q (w 0x162455b88a310ee 0x160c42e811b1bb6 0x94c5218b6704ce 0x2b7c3f6860d05ea) (w 0x13e430888a7114a 0x12fc5148b30951f 0x16f417685e496cf 0x2d9c76c8a431bb6))) (q (q (w 0x10643068609151e 0x33ac56f87451632 0x128427c8611113a 0x2ed44094a8f9622) (w 0x184458c8a8f1a93 0x21da547cb110c12 0x225c0bf8ddb17ce 0x2f9e0b6889d16ce)) (q (w 0x228c064836d1c81 0x2c7c27b80b505de 0x2adc1548a5b1e52 0x12fc22e8bc10a96) (w 0x5c444b88771532 0x204c5f387cb02e6 0x127c44e8ceb0942 0x2b7c3f6897902da)))) (q (q (q (w 0x22645888a8f176a 0x2c6424986110c12 0x228a1b6c6111622 0x4cc3f68a210192) (w 0x13de4098da517ea 0x1fb445189f30191 0x305c4b88d2901d2 0x376c27b8adb1b42)) (q (w 0x25e64098899113a 0x18bc2da8add1291 0x115427b88a30a2a 0x25e46898ddb0bbe) (w 0x161c25d87a71486 0x124c5da8b191026 0x229444c86090c22 0x33ac1b68895114e))) (q (q (w 0x2bca4bcc49f113a 0x3524547c09f156a 0x25e429687a70b0e 0x184444e8ceb093e) (w 0x225445288990c12 0x18445da497986da 0x2cc42194ab58c12 0x385c27b4add8aa2)) (q (w 0xf2c3e5818d182e 0x194c1e08d3b10ee 0x2b742be871d13f2 0x290c2c88813098a) (w 0x227421c88a30c5e 0x226445288a71bb6 0x4cc4f944398926 0x186c18a831b10ba))))) (q (q (q (q (w 0x115440988a30c5e 0x1c6c52187710b22 0x28442c1857d10ee 0x225c6898b730aae) (w 0x22944538ddb0872 0x25e455a84931132 0x225430686090c22 0x84c4bb443986da)) (q (w 0x2b5c6d281ee8427 0x112c6dc44938142 0x225c0bf83c10aa2 0x228414b81cb039a) (w 0x60403d854510ee 0x204c525898f1a1a 0x3a5407e8587151e 0x224c24987ed0e8a))) (q (q (w 0x7cc1098ceb093e 0x22741b688950872 0x84e51d86090c22 0x1ec07f835d03a1) (w 0x368c59540ff8012 0xa04023436d8312 0x24641e987da8873 0x186c2558c4c8897)) (q (w 0x147c27e44938c3e 0xdec1498d4e893f 0x24ca27bc59b06f2 0x332a304cb2d1252) (w 0xbe47394611800a 0x39da48cc3e907ca 0xa944034979872a 0x11ec2408612854b)))) (q (q (q (w 0x28460eb8744900f 0x1d1410a8c511539 0x2d243df4a4b8416 0x15442a68c94951f) (w 0x2a7404c89a2956b 0x7cc3a282150416 0x2b5e60e87dc9347 0xc62584471585)) (q (w 0x2645f54add854e 0x1d1410a820b0f36 0x3cea56fc7d503e6 0x3862579c3c1167e) (w 0x1a40318c1d145a 0x1f843ea810100d6 0x115c57d4b118006 0x3254588854d1633))) (q (q (w 0x1f3a595c7d50aa2 0x115457d4b318bf2 0x2c642a68a990902 0x1f843ea81011622) (w 0x39fc4314b118006 0xb2c59d8b1d0652 0x1e6c59887dd0b12 0x1f540808009019a)) (q (w 0x1f2c57980030fc2 0xf72579cb111656 0x3834502869d1b86 0x1f540808df904ce) (w 0x1a763ec80030fc2 0x37e2502c5f30bc9 0x2ad40318b11945a 0xc3f087d50202)))))))) (q (q (q (q (q (q (q (w 0x143c5808f0a9657 0x3642f3812d0a26 0x145c28f8c990fba 0x1f84595899f1662) (w 0x2bcc3ef87e30faa 0x2cae3e5869d1e76 0x199c06c8e650749 0x1dbc28f8c9906fa)) (q (w 0x2ad4329899f14de 0x3cec595829700d2 0x1f7c6e5869d0f92 0x1f8c3ea87e115e6) (w 0x19c588469d8f96 0x1f54080869d00da 0x3cea34ec0030fc2 0x362579c3c1077a))) (q (q (w 0x2b145a487df1dc6 0x6840cd87c90f7e 0x1b0c58c8ab502da 0x1f1c1f286d10d12) (w 0x15443e5869d1bba 0x2a6255ac7d5192a 0x3cec4248f1f100a 0x154464a8ab50782)) (q (w 0x3862402c7cb0faa 0x1f2c79d82a7055a 0x1f4c4a687ce9093 0xef40b681a11e22) (w 0x1f541e08f3b1092 0x1f72424c8050f96 0x17e404d86990556 0x19fc3e287cf1a22)))) (q (q (q (w 0xf9436c89b30afa 0x1f2c34e8ddd1092 0x1f6a34ec7d5100a 0x1f7c2ff85fb15ae) (w 0x3c4408287c90726 0x295c023816d00d2 0x304c0f681ef0fa6 0x2aec3e887c71bba)) (q (w 0x2b7c5e1879b0132 0x854102820b1346 0x1f2c34e81f30e8a 0x28410543938faa) (w 0x7cc16c896b0f8a 0x18b459689850eb2 0x3ac46886290da6 0x1f240d581a701d2))) (q (q (w 0x69e0b687d30726 0x1f543a28a4b1895 0x145c5ac80d88d3b 0x25ec2bd8b6b094a) (w 0x270446889b30a7a 0xf9436886d30db2 0xe4c3f087d50d3a 0x69e3e981a702da)) (q (w 0x11c34ec5ff0fb5 0x189c57d8a5b0b12 0x25ec284876906be 0x14ea402c3930e4e) (w 0x2d6425287cf090a 0x2dac2be851701b2 0x1b644e089b30af6 0x201452583e50da2))))) (q (q (q (q (w 0x3442402c7e10faa 0x26cc3df857d18a2 0xf9436986d911d2 0x1f540668a4b0f36) (w 0x162437648498fc2 0x17fc2fd87db0fba 0x100a376c393008e 0x31dc27580e7083a)) (q (w 0x16dc19780f71442 0x2ce42f88605163a 0x1f6c165858908aa 0x1f3c2fc85fd0fba) (w 0x1f54066879b0dda 0x20143e488490e4e 0xe4c3f087d9034e 0x2e8207bc7d30fc6))) (q (q (w 0x1c9c06c811d15ca 0x1d147708a4b0a3e 0x24e432485170faa 0x2a94537876b03e6) (w 0xe4c3f087df1b96 0x272431441a78fc6 0x65c26480e90e8a 0x2dac28b8f468597)) (q (w 0xf9436c89b30af6 0xb2c2a7441d9496 0x1f5420e87270992 0x1f8c07b83930fc2) (w 0x183c2dc40f7834e 0x69e1348c3505ea 0x9fc2648af716dd 0xdf44968ddc8597)))) (q (q (q (w 0x7cc0f58744883b 0x1f843ea8cbd0b6f 0x131c3e880e704fe 0x107407686270c5a) (w 0x28443df46ed8f96 0xb2c52b86ec8f37 0x147c79d83f48ddb 0x1f443ea85b70f96)) (q (w 0xcbc3f1864109b6 0x18ac316833701ca 0xb2c3e986ed0c4a 0xe4c3f0800504fe) (w 0x3cec44f8ddc865f 0x1f4c52b83f5197a 0x1c9c3e58a4b0fc6 0x147c27c8393065e))) (q (q (w 0x374a320c7e10faa 0x13f44bf841f17f6 0x33f41dd84a5062a 0x147c3f187cd0fae) (w 0x2a3a376c7e10faa 0x1c0c376816d033a 0xf0436d86930d82 0x276c4a4875f0eaa)) (q (w 0x1f1c6ee8cbd0c92 0x1c9c3e58a4b0ec6 0x1f5428f8393065e 0x1f6a320c6410fc2) (w 0x4a44ec837912ea 0xdf47a58ddd0ddb 0x292c3208f3b13b6 0xe4c19787270f96)))))) (q (q (q (q (q (w 0x19063f087d50a3e 0x1f841be86ed1e95 0x107c0678dd68ddb 0x14045b5857f00ae) (w 0x26cc1d383a509fa 0x1b4436c86c30e06 0x1bb46ee47d18a3e 0x3cec3e88b2d0ddb)) (q (w 0x1f343e087d70f92 0x1f5452587e30022 0xe4c19787270f96 0x129431383150fc2) (w 0x1f46320862d0c4a 0x94c2d584051c41 0x24e44bf84fd1d0e 0x1b4436a88270e06))) (q (q (w 0x1f843ea851f0f96 0x16ac2108a3e900b 0x24e44bf84fd1d0e 0x1c6c38f86c10e06) (w 0xf44326857b0e4a 0x377440283e507d2 0x12943e887630f8e 0x18e43138625062a)) (q (w 0x1f0428f86410c5a 0x1f5452587e30fc2 0xe4c19787270f96 0x33c02c86568843) (w 0x1f4c52b8b2502f2 0x196c4c08b6f0986 0x25fc1b38275020a 0x1f843e687c10fae)))) (q (q (q (w 0x3643ea8a4b0022 0x1f8c1e883cd0842 0x3cec3b18ddd0f8e 0x1f2c1c9832f0e4e) (w 0x1d546f2857a8b57 0x16ac35f88271366 0x1f5452587e30fc2 0x1c9c79d87631bba)) (q (w 0x16ae3e58393065e 0x4ac312c7050b91 0x2d62320c5171dc2 0x24d4703464d9d6e) (w 0x1f5452587e30b56 0x193426187d3094a 0x1d8c6ee842101b2 0xe4c19787271e76))) (q (q (w 0x16406a45ab8f96 0x190459281790b56 0x18543e68a33079a 0x1f2c3ea8a4b0022) (w 0x130c3e98a57094a 0xe4c19787270c9a 0x16ae3f1842101b2 0x270429d844501ed)) (q (w 0x16ac25283e50da2 0x130c3e98a4b14ae 0xe4c19787270c9a 0x1f543e5842101b2) (w 0xcbc39387cb0dda 0xbc62140f78726 0x3de70a80f6865f 0x1b041f482db1771))))) (q (q (q (q (w 0x1c9a16dc6db0d26 0x25ac39344218252 0x131c4ae85148b57 0x1c0c36d8de68c83) (w 0x4ac393464d8e16 0xeec79d46ed8242 0x1f2c20e8a6f0782 0x1f843f18dcb14ae)) (q (w 0x36d407b84c501d6 0x3c7431283930e4e 0x147c64c80d90dda 0x189628b87e10726) (w 0x1b4427d87710d71 0x18943ea44fb957a 0x1f1c6ee82da8c4b 0x1f8428f87d48ec7))) (q (q (w 0x292c07587268fa3 0x1bb428787d50b6e 0x145c1c987d101b2 0x16de77087cb0c4a) (w 0x189609781350e4d 0x7c41bd83b505ed 0xefa376c0a504ca 0x312c1988b5d15fe)) (q (w 0x363457086ed0e4e 0xcc414d83be8fa3 0xe5c3938c4b163a 0x18947868d8d0dda) (w 0x1f123ebcdf90726 0x1f643eb867f0fa2 0x284a3e8c3930c4a 0x1f523ebc3930c4a)))) (q (q (q (w 0x3a44f987d98202 0x1c9c3f087d7100b 0x1f4431280f70c22 0x20143f047d78726) (w 0x20161c987270c4a 0x30641be8dcb1291 0x7cc3ea81011a22 0x1f5c593880503d6)) (q (w 0x18942db87e10c22 0x37e407b87d10726 0x292c05085aa8c4b 0x1f2c1c981f30416) (w 0x16ae3ea867f0f8a 0x6743b88c370a95 0x1d542a88a57161e 0x192464083c11e76))) (q (q (w 0x16ac3f18dcb17ba 0x1f8407b87df0faa 0x1f2c3128ddd0b6e 0x1d8c42b80d88b57) (w 0xbd40d382670e4e 0x2f1417c85851db6 0x154452b86db07d2 0x19246408f3b0ebe)) (q (w 0x1f543f18dcb17ba 0x1f8407b87df0726 0x16ac3df87cb0b6e 0x29442108d8c8c4b) (w 0x4a430844218726 0x47c60c87d88ec7 0x377421087630e4e 0x1f84312837d1e96))))))) (q (q (q (q (q (w 0x10863e580f70726 0x1f8c79d8cfd133d 0x16dc07b87df0fc2 0x47c1bb80e90faa) (w 0xdf41c98727083a 0x1f2c6ee87e11e96 0x10744ec869c883b 0x1f847a5837d0f8a)) (q (w 0x37e220ec7cb1bba 0x2f1457d44218842 0x192479d875f0db6 0x1f7c3f18dcb17ba) (w 0x1f142db87e101ee 0x1f622dbc7cb0cfe 0x2944648841d04ce 0x37746b687271606))) (q (q (w 0x10842db837d1e96 0x1f2c07b83930fc2 0x301a07bc5ab0f36 0x367c5248197033a) (w 0x61404c81e88727 0x9b42858bf6883b 0x6140c187288843 0x16de4da8b2c8b57)) (q (w 0x33ec56182a70881 0x19fe0b68b508c4b 0x1a765aa8be30905 0x7ba20ec21b0839) (w 0x28410d831719e6 0xc43768aa08f37 0x1f161338d9d190a 0x6aa3e8c32910c5)))) (q (q (q (w 0x6ae2c48f51155a 0x77c0ed80870719 0xc5c64e87228faf 0x28c39147d992a2) (w 0x147c62a4805814a 0x227e1c389209093 0x2eea468cb530afd 0x32a4083492d87be)) (q (w 0x20146628722820f 0x24d636f869f032a 0x41c4aec18512a9 0x41e36f821918d2) (w 0x1c8c5fa8195163d 0x294661496b8dbe 0x25ae6ec86df12d6 0xec76783710e75))) (q (q (w 0x25ac05181991bb2 0x26724b5c6df1212 0x282c451808305f2 0x1d9c1e083711d9e) (w 0x414484869f163e 0xdc636f82a70012 0x1f7c2ac86ad1191 0xdc4594818f11d6)) (q (w 0xc4b587ff09c6 0xf9c45143719bb2 0xbc014896292d7 0x2fd40718b1e92eb) (w 0xdc46ec89750e46 0xda21b8c8f90dbe 0x3344514981870e 0x33f406687b89347))))) (q (q (q (q (w 0x23e45b385870792 0x100c4518921098a 0x24543868bb10e46 0x1b7c79289231212) (w 0x222c77e89b59716 0x77c3ff49c991b6 0xc544f981051d92 0x1b4434486c3074a)) (q (w 0xdf4041829707ca 0x335417a82ef18b2 0x282e36f858d04ce 0x271e77389c71819) (w 0x122447c85630af9 0x19944d98c0d1192 0xbcc14b83a90d96 0x5c41e581f30dbe))) (q (q (w 0x222c49187df0ffe 0x23245998c329423 0x1b7c1f386d10d12 0x228c17c81710796) (w 0x1ffc49181f31422 0x25aa508c88b0fbe 0xf2c0f9896b85f2 0x1aa2519c9230fbe)) (q (w 0xadc02980770ba6 0x29a029c1b30caa 0xc1414c80ad009e 0x1b7c16b88c90bf2) (w 0x1a5c35286af056a 0xf9415a834104ee 0xbbc01588a307ce 0x1b441d482971466)))) (q (w 0x271c34586890d8a 0x5c45088083181a 0x1b7c48388310ffe 0x222c3ef83cb03e6) (w 0x779246 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,2535548817783202240660741470543901),(15,846849518089030855946956030024),(27,12215115830),(28,128655074910262),(29,1058448728715944075),(34,7969912284680717410449),(35,1425454),(36,455612715245090992391564951686),(40,70730203930468672474439694),(41,517276387849205828537089389757512491941905),(46,4462669911486872350414054800654482),(47,14564114486),(56,703177750375228977241928114187),(57,123615100291544634567647238),(58,6715331001493094449206),(59,8929061889727404408946),(68,19647258389713345988214801),(70,86871082655759),(89,37782916774043986778521632),(96,62870636662092568835793031),(99,792729752825061391),(100,71031107201812666079772703),(102,4464548965583463874585),(105,846853145309220565352855535686),(106,282270278373146871828672757766),(107,2028471242300489109506482273075206),(108,1753174),(112,10604134430),(120,11806479223652350337056),(123,1277980),(124,64383048328715367900954771),(127,4462655047742850250367179798225035),(128,1035928528602734689),(131,1089958531535413362),(159,963857191877664907),(160,963870386017198219),(164,114859759342597481028821024),(165,117269494144196338226946082),(172,83572547919905),(188,29319845736440270149992480),(192,96218677125259),(211,127008761045127),(212,125903880405126),(213,73450914551754739026198683),(214,8043618172539877081231),(216,10884029392041627942946),(219,133605495619799),(221,133603213631566),(225,1094484123408851079),(227,121508719665298),(233,321263112565330333312722423503567937839244),(240,26297162157915291007500302),(243,5903674260600472608903),(250,6899870500373311791134),(251,19647221500728248306376718),(254,2214846489),(261,10470162465),(262,102265050865722),(265,1712192),(273,968376734893449369),(277,792727003308638254),(278,2397581948203203730864311195496404397442162719),(279,91819019944070),(280,94018043199622),(281,98416089710726),(282,124804368777350),(286,14905419600110310195234),(287,92918531571846),(288,95117554827398),(289,99515601338502),(296,194620672491619),(298,6863017558368784269427),(299,10847144907794660253719),(300,101167352111273),(310,8523413684433464967302),(311,8080642278820653785222),(312,8486322025807343861928),(316,239478555724302879372056982676053456799775627191435274),(318,16617053857906804222971016431100248073),(319,133605830647955),(320,96218408689806),(321,100617193595030),(322,101716571005067),(330,8560329682881969725576),(332,10994736874783114616842),(334,96218878566539),(336,846779545893945483),(338,529884280459922632698105167897),(343,96720965439677298989531168),(344,7932942225441410990144),(345,1053944578930204810),(349,7870367244415686452791706793541649),(353,1414190210337841178),(354,37781330205425513064038426),(355,1026919682966642856),(357,133605831172243),(362,1058448728380383377),(365,130869429999517199419834399),(392,103916131229846),(395,87421711687819),(399,1040432130579177617),(400,282280554095039643588122443794),(401,11289920815357093109778),(407,127008760848519),(412,837769598330101906),(413,1089987120515678387),(414,1089973376486105234),(418,1040455772226904199),(419,8670987648019666911370),(420,8670992152169519866010),(421,117269494288329120636485649),(422,122407096840658888262115334),(426,1103507265045233832),(428,7969808679346279465096),(438,986376289995956359),(439,102266997989527),(440,133053457555570),(452,122105197422654854925770786),(454,117570471193471488694116358),(455,129204361584779),(457,601708682971479262575478431894),(461,12416630936),(462,3449203),(469,127008761258150),(493,1044962122311000233),(496,1022419930287661190),(505,1282437145588709876344517400990511179273355296),(506,37783211944481459865616416),(507,14794739153262386675778),(510,118210990121095),(515,3579060206902842753046),(517,100617059385513),(519,2535600816706162261670368614023197),(526,716158662482206859),(528,40379986168199147558125788063388024966),(529,986403780672577695),(537,85768417288256),(538,1067482319941329108),(539,8966113030801494106259),(540,91269197053998),(541,127007620407462),(543,128649974456375),(544,851283146058317978),(547,102816485294234),(548,309521584070535900715809177632),(549,1035913683047817277),(550,13651153631026661310546),(551,12175328513094859710474),(554,1094504467595583690),(560,8671010170416856989871),(561,269902967976462551764787347462),(564,12986944727088460570656),(568,6715425585332478287929),(571,129207784546474),(585,111833681639768119432634418),(589,19647221536763092773609498),(590,3579082724898160984081),(591,12618117935304398225478),(593,1044962120431624238),(595,450647957474929413375727951926),(596,37783211944482009621430304),(598,819708462119526425),(599,86871888371745),(600,391225625814816265119904038942),(601,7505328435577908255056601729613842),(602,846853145309220564801958363154),(614,73148646149317537614151818),(616,309521584070576447957741568032),(617,13873000950870357991512),(618,71032804604058107328569498),(619,16617236399593237087901235419493253126),(620,819684821075894287),(621,8966135551550423122054),(624,29319808829436374502596625),(625,16241279009),(627,73148498570861897797746822),(629,133605831123122),(630,86446239720617418101612566),(631,10469621793),(635,8597025012095827361942),(637,3579439765654531617179110517549393493321203744),(644,1094478076094660755),(648,73450656103665879947215002),(653,122408203798455938494070850),(654,123314123386405015691821122),(666,119311374639304),(674,68916852180154404463321227),(685,1884280),(690,2211030263823540322784191168659484),(694,14832844956),(695,1094495120471548054),(698,542278793642921171429886263318),(699,66196547657538609962229900),(704,299616551934913576221182001177),(706,16242262243),(707,118211795427475),(709,15705358563),(710,16242229475),(711,599229174639565999459586367622),(712,1044962121572802695),(721,126456119214177),(725,716158662817661048),(726,47153494035810483368894497),(727,73450914551760238665187532),(729,14362542169),(731,13023964301730452537376),(733,1040455769877454919),(737,1621353597059530792),(740,15436316700),(741,6899793937529641377825),(746,6899798441129268748321),(747,601707171482019217629267410998),(752,1062978719843836079),(758,1040428282691068039),(759,1639370194860736556),(762,6899875013319594303622),(769,1819512530419695662),(772,309512515282083774287235506198),(776,8929061901823173116039),(786,564557181653276972079543050374),(792,13872496542212319518776),(797,297140974714950986839901093940),(798,2515308503280075497729613917339700),(800,8966158069546546806931),(801,859166961513258265664530341919),(806,849264650346164774728439889952),(811,14351864145614343323654),(812,11843201539279130345503),(813,14315123789751604543522),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(817,3449143),(818,3514655),(819,3547451),(820,37782916774058281973399612),(821,130872714015405558066536474),(823,3481873),(824,8966104026350548803723),(828,14020088505352482938909),(829,3514649),(830,3547417),(831,87421241008155),(832,37783175050993312446734415),(833,3416349),(834,52178486817342868605389232924977979442),(835,3547421),(836,3383583),(840,12214599737),(841,3547423),(842,247603725700719154157431570448),(844,96218677125262),(845,126456051654710),(846,39216972504261784159046697335961813135),(847,1058449279075868826),(848,6369444191570174390306302847287351),(853,3383599),(854,29319845736435318991872029),(856,3186995),(857,1044962121573015718),(858,96768433111086),(859,32947139636544433371283490),(860,13651153631026661179442),(862,160949132097927575430135726094),(864,3547447),(865,3383611),(866,3416379),(870,1711498158918041660),(871,80273610948675),(877,3547457),(878,2990435),(879,16241770610),(880,3187015),(881,1094503917571219669),(882,10604183585),(883,14942313105852063088706),(884,15052993570294320398402),(885,16443408573),(886,6899906538517120073863),(887,3187019),(888,32342344752912628957028366),(889,128653061865505),(890,3383631),(891,3481935),(893,3187027),(895,711649014735487006),(897,3383639),(898,1040450275608019079),(899,284755528881373903497283764246),(900,3514711),(902,1040455773166362759),(903,70729650663315482233585806),(904,12986944724889504055321),(905,1094503917571203273),(907,1044962122311065775),(908,1035908187906162790),(912,37782916796570231252451357),(913,1089951383434608754),(915,702641815480746012),(916,80273610948728),(919,720663362091032723),(920,96218878656654),(921,1053922586415644778),(924,819741997962543137),(925,73148682898672905106964619),(926,1916975),(927,3579064710499651502097),(928,36574286205931623916429337),(929,716156463526002742),(930,10604478497),(931,13688047119174080364604),(932,5866771760855215292512),(933,544759813427198308464242081834),(936,1026942225639629000),(937,11585118278274758623261),(940,37783211921946417352228890),(941,1026919683100868776),(944,11806208973589243494429),(945,8929061901823173140615),(947,8929066404872709161106),(948,842272098311438490),(952,3383667),(953,702645114417717281),(954,15704997946),(957,1094495120403849351),(958,11678122000),(964,6862837367098044964922),(965,12987489696182839287840),(969,1053941280395296847),(973,7932888169051608719494),(974,711652308370792478),(975,684627416971264024),(982,129207314784426),(993,5829855740962542395422),(994,73148535500378294694830239),(1000,73450582451812417874075794),(1003,7890565457472423925014783756255249),(1004,73147944907300122267885682),(1010,133605831188693),(1011,133605830852786),(1017,1089990971020664967),(1020,986391134678147211),(1021,69519064447542895225200662),(1022,128653464518689),(1026,8929012349031186292850),(1027,127558181560496),(1029,819735405792378934),(1031,837749804301860922),(1033,80273610948672),(1034,8296213655892576140887563882840074),(1036,80273610948686),(1037,824246152782233734),(1038,828762948562706567),(1040,1035948325248360595),(1042,80273610948704),(1043,3383607),(1045,123617277192009961460531234),(1047,824250002012627091),(1049,1022417731398590602),(1051,916177787583101432530488442964),(1053,98967590600828),(1054,15705260122),(1055,8965964399368870273158),(1058,16926990841650492131713038),(1059,1666447868389384290),(1060,106390084357094681826557981),(1061,71031291808897980798419078),(1062,1058449279075721355),(1063,8929215044004330766538),(1064,777500098112323837167787278395),(1065,986380138286637190),(1066,8117283551094550700171),(1067,990912328974688403),(1068,102815813828687),(1073,8966135553199758000274),(1086,117660227149882),(1103,1089933785812099097),(1127,8929264587446643253417),(1128,871582933277318060691430178848),(1129,37783211994006760236449824),(1130,96218407903247),(1131,1445719259778662482),(1132,37781108803954885181751310),(1135,117656066662489),(1138,8043613682685285965914),(1140,1032515439619671655611281924127),(1145,98967590600800),(1146,126454441230369),(1160,73450582442805770187129014),(1163,1040449725516537879),(1164,792352958149339777467081490464),(1165,963870386419859479),(1166,842259452384034894),(1171,37887480728195765903539943364824760456),(1172,2629919),(1173,19647258430245742634549270),(1174,427413596380040555565220539376875965071400),(1175,11437373169657520209951),(1176,19647258394216945615585294),(1177,10551947470165694996502),(1178,599234010342844445331901464690),(1179,19647110820264355939172366),(1180,3449209),(1181,1697892797673570336),(1182,70426459684953573556682784),(1183,1094503917638443206),(1184,1026940026482163865),(1185,26599578134303431016497166),(1186,3088737),(1187,71032878224384719387189382),(1188,36574286124865180886564896),(1189,710606902247952746125117874198),(1190,29319845736435318991872026),(1191,3088695),(1192,968361891486376071),(1193,2892091),(1194,788217906391629963),(1195,128654941454504),(1196,36574286084320138245832736),(1197,100617260548153),(1198,788217906391654539),(1199,1094477526137757862),(1200,129758144512043),(1201,1058448728514674830),(1202,11437787561850562945079),(1203,824258249356419210),(1204,1540347084392824919),(1205,11807006175598366654496),(1206,37783396492986988307603485),(1207,1040450275608043655),(1208,990912328638914707),(1209,309512515282083774287235506190),(1210,1058448728514551943),(1211,10604380193),(1212,55315034689386229911437448),(1213,1094477525801844870),(1214,968374535870169230),(1215,11437526296992653131814),(1216,11437526291493953937430),(1217,9003105606939157643476),(1218,11806479192865622130736),(1219,16443408569),(1220,124807925784691),(1221,8412710711340798976150),(1222,7932942221043364503687),(1223,1062978716488294539),(1224,129204361732235),(1225,10551974489564368805902),(1226,8966176092744169717970),(1227,2629947),(1228,19647258443769736931442730),(1229,309514328670813196232205615135),(1230,19647258394216945615552526),(1231,309521584070576447957808676896),(1232,12215058489),(1233,73144476712214592789905433),(1234,1094495670428229779),(1235,788217906391629969),(1236,1917024),(1237,309521584070553915114117136413),(1238,5866722219609308495918),(1239,126035128903319903525101618),(1240,1058466873409265803),(1241,3514721),(1242,4908925024214557821813860485349435),(1243,1445708812874547232),(1244,1292586425543950368),(1245,309520072249192106574746091552),(1246,309521584070549411513952895005),(1247,542278794823679445675146977338),(1248,3383643),(1249,1040428282691272873),(1250,85767141990461),(1251,37781108803955435071840270),(1252,599234011744941124415218663510),(1253,29319845686888028321480733),(1254,80273610948732),(1255,6862904954082770862138),(1256,57128423418805974448898184),(1257,11437373169657520111647),(1258,29319845722916825407553568),(1259,36574286156372784414244886),(1260,1040432681274515591),(1261,36574286084320138514333728),(1262,11843354666614263267366),(1263,16926990787607296603275286),(1264,284752808613717738307371589657),(1265,65289927079803932852248712),(1266,3449175),(1267,2810143),(1268,26599578080272879938953242),(1269,3088727),(1270,16926990841650492131721238),(1271,10588822941716789379103),(1272,117570471175457090184601610),(1273,1040432131183337622),(1274,117659958714422),(1275,2892119),(1276,3416445),(1277,14315123807345938333762),(1278,720663361889706131),(1279,842261101920067731),(1280,1094477526070411414),(1281,16309330098),(1282,129206173671594),(1283,986407080079843475),(1284,824241204979908742),(1285,4908905204176389819969365193744416),(1286,788217356300238987),(1287,842269348257251467),(1289,6457076583911337951382),(1290,34758831188952601950732314),(1291,309502843506551433487194472470),(1292,1094504467595583658),(1293,986406526632845459),(1294,3416411),(1295,299616249518986732073845473305),(1296,1094503917571162290),(1297,12765664863547799822362),(1298,127006881996969),(1299,26599578080260235488075790),(1300,1026942225773822109),(1301,1044962120432017583),(1302,1040432130981970062),(1303,15436333086),(1304,15704768542),(1306,52174349017582079009859655311515041832),(1307,1053928081825734717),(1308,524335),(1309,1425472),(1310,19647110820264355939139598),(1311,31738066224962816346259490),(1312,1053928081825964123),(1313,1884224),(1314,15436791894),(1315,981870487116439579),(1318,972895731307700371),(1319,1058442130840871051),(1320,842274297670213779),(1321,1040450275608092807),(1322,15704899680),(1323,14631010397),(1324,8523368653936024666248),(1325,73450914353572713774268550),(1326,129206173802669),(1327,698140964632444992),(1328,128652659474566),(1329,986375740105891990),(1330,968361341596418201),(1331,433326771706860244160326934561),(1332,1053962723422060682),(1333,995399433578709153),(1334,842269349062525062),(1335,37783211921949166198521888),(1336,309520072027714081350872203293),(1337,8560329705972183711912),(1338,3039543),(1339,720663362091008147),(1340,65289669010057027776749704),(1341,8929061901822569136274),(1342,130307833036989),(1343,102816753819802),(1344,4685689757393953241241532473016346),(1345,981886983818403975),(1346,102266795671609),(1347,1693481561117065272),(1348,13872496542762679066649),(1349,86869271273502),(1350,118761685377159),(1352,986375739971518528),(1353,986375739971518560),(1354,571996609764109550677930729494),(1355,11843327642267988451354),(1356,986400482137440410),(1357,83567246254135),(1358,85772107784216),(1359,10201727009),(1360,8929264565456209174663),(1361,990912328639144095),(1362,14020088512500852293692),(1363,83568118669367),(1364,309521584070553912365539541018),(1365,1040450275608289415),(1366,129207784136843),(1367,129207784038539),(1368,85767141957691),(1369,47755447819081320650424334),(1371,1058448728581857422),(1372,819742001720664094),(1374,309519768837001462063827255318),(1375,990912328639144083),(1376,103915594293390),(1377,8412557569709665673355),(1378,11585073225236054728730),(1379,1058472370967634059),(1380,66528306159694),(1381,1396207697464320022),(1382,119857371365409),(1383,1035946125889290383),(1384,1035946125889290374),(1385,1094495120404332698),(1386,702630265642000443),(1388,118211594215559),(1389,8412710711340798935190),(1390,8412557566959812698140),(1392,12416557208),(1393,1094477526070321287),(1395,8080525187430506422427),(1396,1917052),(1397,720663361889640587),(1398,1094477526070509718),(1399,1094477526070542490),(1400,15385102504420222361626),(1401,765697708895248445),(1402,1094475876803010707),(1403,1094498968963555482),(1404,118211594494102),(1405,15704752156),(1406,120410617782426),(1408,133056142303399),(1410,1917157),(1411,309504657042854804172140847118),(1412,1292566082363932698),(1413,16926990841650492131688462),(1414,11806479192865420607517),(1415,986391685037965471),(1417,29319698144468883111936022),(1418,134702725243050),(1419,1292586425275514912),(1421,103366643761299),(1423,1058448728716075162),(1424,68916704768357243251392650),(1425,12765709902292852490266),(1426,29319845736440270149648410),(1427,788217356233130129),(1428,8929210522808557289586),(1430,11806479192865622130720),(1431,68916593858176780311036040),(1432,10469859356),(1434,29319698112917294823981078),(1435,8523368657782637453447),(1436,127008761045161),(1437,127008761110697),(1438,12987052816778052313120),(1439,1094478076094898315),(1440,11806479192865622065184),(1441,8929070911221921120426),(1442,119861063278730),(1443,711647914283884559),(1444,10551929453568162258970),(1445,1058466873409249419),(1446,120960977551507),(1447,16241303630),(1449,1089954680358510679),(1451,4612122915974116999197),(1452,118761685926023),(1453,37783396411922745173434393),(1454,842273746773524627),(1455,6530859050558496522374),(1456,1711502556964552764),(1457,1040455771153162409),(1458,8966176093294126874824),(1460,940939013525403965817992208413),(1461,12987052816778924843040),(1462,64986515114354248252702858),(1463,133605831114962),(1464,96768432914478),(1465,1062978719844090065),(1466,36573843362462369485094944),(1467,972895730300936330),(1468,6936818032266620067982),(1469,12618009843415447429145),(1470,792729753094414482),(1471,32947139672586426409041964),(1472,63140865388218089759925032312006836290),(1473,10551893412126692392977),(1474,564548113897937091571311820940),(1475,13651113095330674655303),(1476,10603839521),(1477,129207784661197),(1478,1094498968963309715),(1479,549957784193497929607120731413282958934050),(1480,122406174417886809864421391),(1481,118211594018951),(1482,1094478076094898330),(1483,53199119357155448965939336),(1484,7564079388915934544008),(1485,1292580927314640918),(1486,113652309244507546731610184),(1487,96218677100583),(1488,972895731106177177),(1489,1040449725516931207),(1490,1666456664415027250),(1491,1544751716363321358),(1492,11806461196059701379097),(1493,8412701696994047139994),(1494,8486340029207381065789),(1495,950361788171845811),(1496,127008761372873),(1497,66499000698551131796357178),(1499,93696068076206599713513494),(1500,10551929453568162258958),(1502,842260551895662712),(1503,128648162320415),(1506,96722736381154319414001696),(1507,11806713413031996907552),(1508,1094477525197996179),(1509,12987052816778589241376),(1510,19647258443765338347929626),(1511,1094495670428213395),(1512,1089990971155439762),(1513,1044962120431968425),(1514,963220717485135060304172531784),(1515,66496823744058005491163275),(1516,12618090910408166268950),(1517,12618090910408166268998),(1518,309521584070535900715876286496),(1519,1040432681274703918),(1520,824246703410593939),(1522,9664315425),(1524,1053921484755968033),(1525,824246703410585742),(1526,116009685147786),(1527,68613440138143526198296711),(1528,6973675500414187045006),(1529,73148535446313658018480273),(1530,98416425255046),(1531,8966135548799832473746),(1532,8633913992245169840270),(1534,968372336846889098),(1535,15704965174),(1536,1094498968963571890),(1537,12214255663),(1538,1094498968963571893),(1539,73450582456316567458594962),(1540,8929066404873044705419),(1541,29319698112935438443741216),(1542,10551803340134145040398),(1543,68916852234211894783967389),(1544,12215238710),(1545,788217906391621777),(1546,4612122915974116933661),(1547,69823878784448976383066262),(1548,1040432681274695830),(1549,15436529718),(1550,1094503917571096746),(1551,788210208669253766),(1552,8929061901823307538601),(1553,130306960687260),(1554,968376734960574611),(1555,968361341193633816),(1556,916113412467674390415538610231),(1557,129204025663563),(1558,11437499272096421175334),(1559,547230554390646771201988477067),(1560,128107534688406),(1562,127008760782983),(1564,1040450275608436886),(1565,134156727279763),(1566,995413729444282515),(1567,96718677547955175890878481),(1568,14832845001),(1570,788217356300263559),(1571,828762947891486858),(1572,8929210537655118545042),(1575,12617969311018801094687),(1576,87421443252359),(1577,837756402579128347),(1578,12987070831177165439005),(1579,129207784399021),(1580,96768768655499),(1581,26296202859679909463449614),(1582,86865713946639),(1583,11031450212346624032774),(1584,1089970077414260850),(1585,5387070839943407607833),(1586,986391134678106271),(1587,788217906391597191),(1588,788217906391621767),(1589,1058442681200550027),(1590,8412526042313250930856),(1591,1058449279075737739),(1592,846779546095444138),(1593,56826413324833400894414988),(1594,98967590600768),(1595,133605830893746),(1596,788217355763310656),(1597,842260551761551502),(1598,815247750492995727),(1599,788225053687013522),(1600,36574286124867380446691360),(1601,842260551895662656),(1602,1040455773099180166),(1603,1094503917571063974),(1604,1094503917638443174),(1605,102816753819818),(1606,101716571013289),(1607,968374537145409671),(1608,8929061902373466046630),(1609,842269349196808334),(1611,716157561896435770),(1613,981868288160776281),(1614,968361891486474387),(1615,1094501167717859475),(1616,788217355763310608),(1617,788217356300238983),(1618,968370137823658119),(1619,8080642281020750913695),(1620,8928940288138948984946),(1621,7932924197847889428614),(1622,1099011912359174291),(1623,12986944725439192760337),(1624,8486470650642897944723),(1625,7932924197847889485967),(1626,986391685037899935),(1627,52594139911488624389079174),(1628,648584323549241423),(1629,1053962721878532243),(1630,36574286124867380379582496),(1631,8670987648018593210506),(1632,1058470170803527855),(1635,1062978718233125037),(1636,127008962789590),(1638,1040455770549117063),(1639,8043618172539943247899),(1640,6457072074813548388382),(1641,96768768532615),(1642,1040432681274704047),(1643,8670996634326321684648),(1644,810745251451093022),(1645,129207784300717),(1646,990912328102027403),(1647,129758144512139),(1648,14295900304),(1649,1053944579802652841),(1650,65289410557456870878118033),(1651,1058472916629209118),(1652,10603585566),(1653,125358554357905),(1654,824246153520504977),(1655,119857371389982),(1656,1094503917571219657),(1658,842269899086880907),(1659,846779546430816403),(1660,6899834472126720589958),(1662,115459191160925),(1663,1103511113872875695),(1664,129206643695786),(1665,65288746582760457151651976),(1666,819741997224288271),(1667,977391082450165909),(1668,837756402579759239),(1669,37783211921949165929889821),(1670,96768768565387),(1671,79173159493713),(1673,119860794843274),(1674,8670956114573656211590),(1675,15772459226),(1676,48362899556348220757033024),(1677,73146838206245638688153714),(1678,2398346971400487747601),(1679,391225626700282513499506343966),(1680,824246703410618515),(1681,1094475325906346131),(1682,601694174053664785228046057536),(1683,702614872478982169),(1684,8966176092744169758924),(1685,720663362090942603),(1686,73450914497709894297575559),(1687,824246703410593945),(1688,129207784300683),(1689,12765709902292852555850),(1690,8412526041763293757582),(1691,98967590600824),(1692,103372086783084842277404694),(1693,1058449279075877039),(1694,8043492070650799120522),(1695,6494042135150621548688),(1696,1058442681200779430),(1697,711653962940539014),(1698,1058470169796796589),(1699,1094498966815842487),(1701,1089970077414260853),(1702,124806650757288),(1703,8412557571359201657000),(1704,1026919682631073959),(1705,981870489063325789),(1706,1089990967061004381),(1707,819723859510845494),(1708,1099011914909573335),(1709,1094495120471548039),(1710,1058466323049701515),(1711,842273747041968275),(1712,8670811983992216232071),(1713,1094478076094898346),(1714,1094477526137757831),(1715,8043618171432042995739),(1716,8966176092743229816966),(1717,1044962121572728967),(1718,101167351849095),(1719,7932924193449842917440),(1720,1058470169125691562),(1722,1040432681274720431),(1723,120406858768467),(1724,69823878640316744065187990),(1725,8080516174183870578843),(1726,1040418382992457758),(1727,8523364137141049614495),(1728,11437499272096421175318),(1729,8375664084311025746090),(1730,1094495120404078731),(1731,1026919682631098536),(1732,98967590600782),(1733,828762948898177171),(1735,71334740861516985543000203),(1736,1292596872448065586),(1737,68725718605888),(1738,7674624745370176069774),(1739,48934106431513),(1740,1035926881885814886),(1741,8966158060200966676649),(1742,1040455772025577647),(1743,8966144560948835467414),(1746,968361341193633856),(1747,129207784317098),(1748,777516413555760094553181634604),(1749,11879653422),(1750,8929070911222122463402),(1751,786479),(1752,86867861430287),(1753,1099011913835569335),(1754,118761685672083),(1755,96218677239953),(1757,93469830922286),(1758,10551749296938616569873),(1759,824242854582894678),(1760,66497856869815823421882521),(1761,103916131229862),(1762,792351447361022617420919349280),(1763,122408351372412926619615298),(1764,819738700904136727),(1766,1917048),(1767,1040455773099180175),(1768,11806461178467179749408),(1769,123315045737123898500644930),(1770,1058448727910498350),(1772,16242262130),(1773,1916992),(1775,983087),(1776,119854821285981),(1780,65288783413194361027068039),(1781,65977207889937),(1782,10588994101595125514272),(1783,13651113095329869389874),(1784,65972778180623),(1785,12214452281),(1786,1425487),(1787,12987210468604741607456),(1789,10551758312384275669018),(1790,96218610188430),(1791,96722736381093845670412320),(1792,188022327369750),(1793,96768164479022),(1794,11806461178465904492561),(1795,12987070831177367224352),(1796,1425511),(1797,1425515),(1799,7563957791726800871560),(1800,1099011915513651410),(1801,66496823744058005826723980),(1803,968358042658750528),(1805,842268248410013742),(1806,8670811983992618975386),(1807,12986944725439192760335),(1809,136128400686889749762659555718424179056646),(1811,1884207),(1813,1884334),(1814,102264782405665),(1815,1917102),(1816,842268247806033966),(1817,128653061644312),(1818,15704719384),(1819,73147797454957368390795418),(1820,10200932376),(1821,10551758312384275669014),(1822,1040432130646196270),(1823,940939006552453628518105317402),(1825,1026919683100909713),(1826,15369650290),(1827,12654858277971051143182),(1828,1062978719373934731),(1829,828762946549137542),(1830,80273610948655),(1831,15704121411),(1832,73450656238788712510881960),(1833,37782289463144991374442527),(1834,12482723887),(1835,299610809352780439751368302624),(1836,160950341171321142648986877966),(1837,711631420401696798),(1838,981870485908709403),(1839,56523776109121263360934022),(1840,15436562490),(1841,1035952721147371699),(1843,11843201539279130247199),(1844,215421213946507966182341214239),(1845,981871590655615111),(1846,6493974569610130817105),(1847,986391133134307406),(1848,20771215915288153484462613428554760226),(1850,66498483964537087903039633),(1852,986374640459890766),(1853,170157800778040553344717702170278820536326),(1856,842259452384034912),(1857,702640713217089569),(1858,4340886303139153842114720598065181),(1859,113643491624268673533354039),(1860,599229476797202399425694245004),(1861,68915745429563624255717533),(1862,100060793151545),(1863,37783396411919996394274845),(1864,85769960300575),(1865,86447125146319662665621518),(1866,10604445729),(1867,1053962166686457949),(1868,66497783078335928956305556),(1869,32947139713105627036581922),(1870,127005338452137),(1871,66497856766229733121884193),(1872,12617969311018599497743),(1873,711652310518341665),(1874,837753100084912186),(1875,83569393999950),(1876,1089950282312065105),(1877,83571206004825),(1878,85769960824925),(1879,85768417288270),(1880,1089933786348986423),(1881,93469629595694),(1882,981886983951990811),(1884,1058470170803527819),(1885,968390482211307670),(1886,1094498968694907027),(1887,8523224525001234464906),(1888,824246703410520199),(1889,986388934446801043),(1890,48060446713487482973331513),(1892,824252750724522122),(1893,8486484144393913065499),(1894,842273747645841542),(1895,1058448728514699406),(1896,1884256),(1897,1884284),(1898,73148683092347482172416138),(1899,2398324455051618361358),(1902,128658297274458),(1903,8486484127351483146333),(1905,1094495670428688586),(1906,11584825526706189361181),(1908,1917158),(1909,968376736571383955),(1910,100617059377291),(1911,10201391128),(1912,8966081500107618345143),(1913,86871619936289),(1914,648571676950536217),(1915,6457076578413041164321),(1916,65289853400914029070958728),(1917,86871284777103),(1919,282270278373169389826809610246),(1920,8117414156033902870561),(1921,7932924206644854997131),(1922,842260551761551505),(1923,129205167022126),(1924,8965959893568273334406),(1925,8929174493463661822102),(1926,842273747780182166),(1927,6936818045460759527558),(1929,100066161795102),(1930,26297162157928485549760526),(1931,1026919683100909743),(1932,64986551913254707258335368),(1933,68915671624574580175487142),(1934,945838393240854617),(1935,102814740209757),(1936,16443449524),(1937,133600461799558),(1938,1058470171944280203),(1940,8670811988390866796691),(1941,96718677800160054364004384),(1942,564565645203929936007949082760),(1943,5829828728713110102049),(1944,119853277749326),(1945,824246153520562329),(1946,64987511238522682488291475),(1947,16242229362),(1948,15436824666),(1949,102265050898493),(1950,824246153520488583),(1951,1040432130981806131),(1952,94909605356646480700850202),(1953,8966176086696251818199),(1954,8276094665860160089353458796740640),(1956,8966103982366392066137),(1958,79172890796065),(1959,8966158051953823932563),(1960,1094503917570711699),(1961,539806843791028526754745442368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda2029c9f900a5 0x15f439286c1113e 0x2dfc11d863a860b 0x125c24a84df0a5a) (w 0x15f462a86530caa 0x8ee2b1871b0eca 0x23e42b189a31241 0x14b449043418fbe)) (q (w 0xd061a087b88d2f 0x2c32352c3851259 0x248436186a50db2 0x1c6c4d982f3052e) (w 0x15f417c83010606 0x228c3ca8ea91396 0x23e42b18341043a 0xf2c0f986df120e))) (q (q (w 0xc8451a43418fbe 0x241c31c8e05070a 0x248418086df05ae 0x194c45189cb07ca) (w 0x1c7436d866713f2 0x3aa4062857d0e4a 0x158c05088050f2a 0x37642e688f90682)) (q (w 0x1b7c3ef83cb00ee 0x1de49181f31116 0xb0c14c80d118bd 0xf72062c3a9074e) (w 0x3460da8247048a 0x2ca41348d610441 0xc8679b86df036a 0x21c045811308c5)))) (q (q (q (w 0x19543ca8871010a 0x35d40ee81db0a7e 0x1a244e089f9061e 0x318436886d306ae) (w 0x20c417c82cd07ce 0x21645183c10dbe 0xaf423783810d6d 0x19545e283e70292)) (q (w 0x1a0c4fc86d10366 0x774438868b0d12 0x2adc177808304ce 0xc844758d55010a) (w 0x173441887ff1e6e 0x1f7c1e0816d03e6 0x1b7c15488a3036a 0x21606889230762))) (q (q (w 0xbdc39182691da9 0x7940ca819d0332 0x21636f82a9010a 0x245466a8eb110e1) (w 0xf941be88c90bfa 0xbe41d486c30da2 0x1b7c45182c50792 0xe5c68d40879246)) (q (w 0x270c1a88c6081a3 0x52636f82a9163e 0x1ee443880d11831 0x1b7c082810d0236) (w 0x6ce043888a81a3 0x27ca0f2c51f1241 0x1f6446d42bd869e 0xb16083821b16a6))))) (q (q (q (q (w 0x1b7c5e28b2d1115 0x2074080432189c6 0xdf41c2887119aa 0xd0636f88a30642) (w 0x4021c0c26716b9 0x3aa2231c26504ce 0x248a237c6df061e 0x11bc45189cb0ac6)) (q (w 0x1a5c2bf463985f2 0x248c5a086d91366 0x41c3dc846f1146 0xbe427186390fbe) (w 0xf540c3869e8c73 0x258c28b8de88d07 0x1c8c4028225182a 0x2c6c49a83531246))) (q (q (w 0x228c1b88a0f0772 0x1a0c3ef82a91916 0x20140f746978dbe 0x1a5c70e8195010a) (w 0xc241878c610d06 0xdc417c86df061a 0x18e444540859bb2 0x234446d4085810a)) (q (w 0x1b6c59688a28c73 0xb14754468389c6 0xb16271857b0afa 0x12942628b7b11b5) (w 0x23ac5a5854b0e46 0x1c9416285510aae 0xb166ec87b90e16 0x248c162889f0d05)))) (q (q (q (w 0x2d8c63042c58f72 0x27cc1e4834f1416 0x316414f8ec91246 0x99c66a88a305de) (w 0x376404284e30dbe 0x1a0e46485fd122a 0x2840988ea90c71 0x94c62c82f50e46)) (q (w 0x41441389b306d2 0x1d8450986d10db2 0x21427186df0706 0x21c416287df0f72) (w 0x328a162c8a30d06 0x21436f82c519a6 0x3143438070858b 0x270408787251646))) (q (q (w 0x1c84182857d0d86 0x23ac6aa83cb0476 0x60c0cb89230fbe 0x2df412987951d52) (w 0x21c14b82ef1b6e 0x1a0c43882c502da 0x1b7c16b88b51062 0x17e43dc808509c6)) (q (w 0x3a2c50940719192 0x28405289c31cbe 0xdc469d8ab70552 0x17f448a80711116) (w 0x1b7c48488c91bb2 0xe145ab4071810a 0x248c4908f1d018b 0x2c7c79480ed10e2)))))) (q (q (q (q (q (w 0x31146ec87231146 0xdc403881070fbe 0x8ee36f808519ea 0x6545be82a91bb1) (w 0x8ee04286df0476 0x1c9438e868700a5 0x248c6aa83cb0afa 0x21c14b8b7d032e)) (q (w 0x32a459387951d52 0x1b7c16b816d1a1a 0x41c3ef808509c6 0x14e11d888b00e2) (w 0x47403bc07703d5 0x41c36f82f3100a 0xaac6548076858b 0x41c04286df058a))) (q (q (w 0x3764029823b00e2 0x1c60f28b1280a7 0x1c203bc51f162d 0x3a4c464848f0912) (w 0x14c3ff84e30236 0x26d4475407190e2 0x2ddc4458b0102fe 0x1e5417a8ab718d6)) (q (w 0x77c0ed8b830106 0x168402987ff09c6 0x2166ec86df1192 0xbcc55b82970365) (w 0x1b7c04181d9020f 0x6ce02987ff09c6 0x28a42628b4b0e45 0x5c40bf87df11d6)))) (q (q (q (w 0x38dc58f41e59212 0x7740f2888b0552 0x144c28784110366 0x1b7c59b8085020a) (w 0x376402987ff09c6 0x184a042c07111b6 0x340416981b38b62 0xaa40a482ef08ee)) (q (w 0x5266ec86df1a76 0x5fc3ef84d511d5 0x14cc0a4888b02e2 0x7744c987b91282) (w 0x14c3ff84e31212 0x1c446d88711bb2 0x1b6c1a04071810a 0x12242bf87251246))) (q (q (w 0x1c4464892109c6 0x1c66ec80850a2e 0x1b4449183411241 0x376403880858d12) (w 0x272406881de80e3 0x23ac3688a0b0d12 0x248c0bf83210792 0x14c3ff84e3010e)) (q (w 0x20c66a837d1146 0x222c14f829705ea 0x1c413382ef0552 0x1c679b86df1bb2) (w 0x772043c48713d1 0x41c36f4085810a 0x20c04240d189c6 0x1c40b68dd901a2))))) (q (q (q (q (w 0x1c602987ff09c6 0x11b4160842d04f9 0x1cfc05780b109ba 0x20c44648ea9093a) (w 0xc3c3ca8907116a 0xc241868c61067e 0xfa44b5868f0cde 0x1ffc0ee86890da2)) (q (w 0x138c36f88a300a6 0x2322042c07105f2 0x14c3ff80850116 0x1c436f830f0f2a) (w 0xaa4220869e810b 0x5473d40d19116 0x2c42bf857d085a 0x1b644ce866f1366))) (q (q (w 0x248c5a083c90dae 0x138c48388b51062 0x228c237808505f2 0x1b7c18787950116) (w 0x232402987ff00e2 0xc341848c6101a2 0x1c436f808502da 0x2f4a00ac8f91bb2)) (q (w 0x9a46b04053851e 0x2161668d8280e3 0x31d2068cc830561 0x3a741848d751916) (w 0x99c177889d1e36 0x35d404283b8820f 0x41a042c26705de 0x18c52f41078552)))) (q (q (q (w 0xbbc30585e48293 0x204c516806704ce 0x34e40bf8ba683cb 0xc3c053423b912e) (w 0xbbc0f28009025e 0x7964f98267145a 0x99c5b683491909 0xaac40980e301ce)) (q (w 0x225213ec9f303ca 0x288411d42b19b2e 0x41c43b827d0562 0x39c1338b6d020a) (w 0x47c3d38ec90fda 0x27cc0f282ab1026 0x3a7c499423b8106 0x1c2c50f86930aa2))) (q (q (w 0x1fb444b8d3902fe 0x5444a87a70a4a 0x370c4528e1104fa 0xbd41458d8706b6) (w 0x38c08f80db0476 0x2db44098ec901ce 0x22740f2829f0556 0x414083887704ce)) (q (w 0x77a06dcd7513e6 0xc3c247878303f6 0x1d5434987030a06 0x2294292864b0ebe) (w 0x1e9c44a85c11126 0x4a464785bd0fda 0x36c6698031026a 0x27cc6ba810506fa))))))) (q (q (q (q (q (q (w 0x183c2de40db84ce 0x29ec4098cd30062 0x289a0f2c10704ce 0x28ac041840503fa) (w 0xe7c141829305ea 0x99c19380e51922 0x7f60a280db020e 0x7f453d813f03c9)) (q (w 0x2254083826703ae 0x10c4309413f828a 0x32342ec8a2b0832 0xe7c5b182830526) (w 0x293c5fa8c47069e 0x99c09f87ed1542 0x4fe0a2810701b6 0x4fa0f2cf1705dd))) (q (q (w 0x3c5a09fc8951b2e 0x210406d889d064e 0x1a4c0f98b8283fb 0x186c3e5874f0396) (w 0x229c2c1862f11b2 0x52402d8783114a 0xc3c4498c850106 0x49415587ed145a)) (q (w 0x8cc1a88353020a 0x99c0fe833d14f6 0x5406d831510ee 0x41c09f87a70ec6) (w 0xe5c66b41499082 0x52466a82ef069e 0x99c44e813f0f4e 0x349209fc84101b6)))) (q (q (q (w 0x33541778ccd0526 0xb3c50c414984ce 0x52414782c718ea 0x227464485890652) (w 0x178a0a4c0db04ce 0xc9c12180670c0e 0x1c5c3868d710eb6 0x52461080db113a)) (q (w 0x36420feca2d020e 0x229445381df0c5e 0x26c3d3878303f6 0x1fb40828bf5025a) (w 0xd3c63e8a7b1ada 0x99c44e875b064e 0x52400a80db062a 0x160c1848083020e))) (q (q (w 0x5246108a2d03fa 0x35bc53d41fb820e 0x7ec15582c7064e 0x41c133889d1842) (w 0x184a083c14901b6 0x2d8c14985d90426 0xbbc1a7829f0eb6 0x52409f810719aa)) (q (w 0x2104133889d01b6 0x47c57040db9bb6 0x3c5a083c2b30482 0x47e6ba8cd50652) (w 0x214209fceef0f69 0x7ee31681498986 0x520a4c1490029 0xc546ba41fb83f6))))) (q (q (q (q (w 0x16245c585ae83fb 0x1b0433386848427 0x38e43d0423b8636 0x1e7c1878cd284fb) (w 0x269c05081ef01c6 0x5213ec27d12ba 0x60c1184283990e 0x15544fd428f830a)) (q (w 0x9f454e42938aa6 0x7cc0ac87b11d46 0x3fe07f885482b3 0x3d0a13ecc010029) (w 0x5643d3429f9a52 0xace47480148563 0x1e5a160c4d90efd 0x167c1aa42c59be2))) (q (q (w 0xc863158014860b 0x255219ec11b01b1 0x2ab434f43418336 0x178468981b286ab) (w 0xbbc6e68a5d131e 0x6ce1de82cd05a6 0x3a741b8c55b1a6e 0xe0e154855b088e)) (q (w 0xf2e1548e9d0ab5 0x2a8c2b88ce10c25 0x99c2d880a70676 0xf5c22882ef0056) (w 0x29741668ac105a6 0x111c1df83bd1a6e 0xaa42ad85890706 0x324c69b43838796)))) (q (q (q (w 0xf2e15484471d9e 0x3a4446e89ef1771 0x21cc19d8801182e 0xac13380a117ea) (w 0xbbc50c838304a6 0xf5c0d98d4500ce 0x34dc52e82cd05a6 0x111c1de855b121a)) (q (w 0x20c15483bf062a 0xaa42ad8e9d0796 0xe0e4868f1a8367 0x59c28b873f11f5) (w 0xd4c4528ed70f76 0xe0c4398b431b5a 0xc5415488cb190e 0x156c3cb880112ea))) (q (q (w 0x29404f802d0046 0x3a469d872905d6 0x18c0b680830762 0x80449840238366) (w 0x3bec5be82f9114a 0x59e0528bbc80c7 0x354c748894d11f5 0x35ec2fa88ed124a)) (q (w 0x232c0b6809f061e 0x6cc0b388010552 0xd4c031879686a7 0xee41e0816d0106) (w 0x59c40082a90046 0x3b463240238366 0x8c6e6406394d2 0x59e5e480148047)))))) (q (q (q (q (q (w 0x14221a9cc9f0029 0x9fc31384eb0dd6 0x3c742bd4383866e 0x1c0c7508bb88763) (w 0x46c392871b0d26 0x28744fc8e3e8797 0x110658f8046885b 0x233445e8e5310f5)) (q (w 0x122c0f0446f8c02 0x122e30080da83c3 0x12760bf83c9074d 0x384226ac3d51a99) (w 0x116a26cc9950c7e 0x33041aa84770326 0x3c5c196858d0896 0xf0469d83b90d3e))) (q (q (w 0x156a1aac2a91202 0x3b4c2f486510c5e 0x1db400a858d0bc2 0x11c2fc891306aa) (w 0x296a225c5fd0c02 0x11dc557845b15ce 0x2adc0158d3b1982 0x156a22dc2a905de)) (q (w 0x2bbc18a886d12fe 0xaa41778253163e 0x11c2fc85fd1226 0x36cc13844e38c02) (w 0x3ac1ee824719fe 0x34ec27185f516fa 0xaa41778ab70056 0x11c2fc85fd1226)))) (q (q (q (w 0x357c4ad44e38c02 0x1d1448c823512f6 0xf5c168899104e2 0x116c271824505a6) (w 0x34ec55b82ef0056 0x244c15486bf0db2 0x180402385f90bfa 0x1e42015c1d70896)) (q (w 0xbe418783e70402 0x180402383550056 0x1b642fc85fd1226 0xc6c1bf8a348057) (w 0x1224589420184ee 0xb464a581df091e 0x168a1aac10d0a42 0x1804023844b84ca))) (q (q (w 0x138e1848d4088b7 0x259c6cc839704b1 0x17e4489845b09c6 0x291476883550f6a) (w 0x96630080470bfa 0xbdc5578e6306e9 0x3bb46cc83950556 0x180402382591322)) (q (w 0xd543da85f91226 0x112c2fe8a451da2 0x9667688601008e 0xdd624c89b91705) (w 0x3202225ca190029 0x200222dcb4f1e62 0x130c00a459f8f86 0xca619480148987))))) (q (q (q (q (w 0x52196c32d0029 0x18a400a45af8c4e 0x16262c480148b63 0x16122f1c97b0029) (w 0x188c00a45858c2a 0x188631080148c0f 0x52267c615099d 0x12f400a44b98972)) (q (w 0x13062608014897b 0x52264c4c90029 0xccc00a44c7898e 0xcde19b80148667) (w 0x5219ac3350029 0x18542c6462395a6 0x189e57b80148b1b 0x52314cb6f0029))) (q (q (w 0x265400a462b95da 0x18fe38980148c73 0x52341c93f0029 0x1f9400a468595ea) (w 0x13ae27580148d0f 0x2a8222ac4550029 0x214400a468f8c2a 0x1a9630a884e8d2f)) (q (w 0x52354c9830029 0x2f3c00a46af8dc6 0x1b7e60380148d6f 0x29ea371cc050029) (w 0x185460447138c2a 0x175e2eb80148e43 0x52284c5090029 0x33c400a4723995a)))) (q (q (q (w 0x1e5663b80148ec3 0x523d0cd470029 0x2d9400a47b58fce 0x1f0e6ad80148f73) (w 0x523eccd590029 0x18546a547df9aca 0x1f9e6b180148fcb 0x523ffc95f0029)) (q (w 0x2fdc00a48059b66 0x20c66c28014903b 0x52420cd2d0029 0x30ec00a484f9b3e) (w 0x2156431801490a3 0x2d0a431cc1d0029 0x384400a48718c2a 0x10de21b80149117))) (q (q (w 0x1fca44acb8d0029 0x185478547f38c2a 0x228e7918014913f 0x52273c61509cd) (w 0x19c400a48b59e12 0x163e30a858e8ce3 0x52464c615119d 0x6dc00a427f84fe)) (q (w 0x20fe41f8014836f 0x52467c9110029 0x2cfc00a48d19dc6 0x1446288801491b3) (w 0x5246dc615169d 0x2bbc00a48e9934a 0x133630a84cc91d7 0x2fca47cce510029)))))))) (q (q (q (q (q (q (q (w 0x322400a49078c2a 0x24365ca80149213 0x5239dc6150e75 0x280400a41bb8376) (w 0x1d9e30a87669223 0x52489c61517a1 0x280c00a491595c6 0x70e0e180149233)) (q (w 0x52490c6151891 0x18547a049239b36 0x24c67a48014925b 0x5249ac6151d11) (w 0x3bc400a493f9d7a 0x1f463e8801492b7 0x521c9c3930029 0x190400a495f9ea2))) (q (q (w 0x259e69480148c83 0x520d5c1ab0029 0x185430844218842 0x1f1630a87c48c23) (w 0x523b1c6150ec5 0x136c00a496b94b6 0x15be2b7801489b7 0xcea4bdcf4f0029)) (q (w 0xb2c00a433b8c2a 0x260e69180148597 0x523bdc77b0029 0x35a400a411f823e) (w 0x26465108014931f 0x52109c2130029 0xe0c00a429f853e 0x5626c80148707)))) (q (q (q (w 0x3bd222dc61508b5 0x4dc37644d9842a 0x1b6c1c28bc48c2b 0x1c9444b88ed1dba) (w 0x5b4768857b164a 0x9a430a803703e6 0x29409b81ef0a2e 0x32940ce8ad9094a)) (q (w 0x295c001803316ee 0x1856652819d131a 0x258c774860f0b21 0x1856052861505ea) (w 0x20624c6ceab11f9 0x32fc53049958bf2 0x18540ca8235033a 0x18544ca49a38332))) (q (q (w 0x26962618a68932b 0x1ccc154876712d5 0xd8c4d18615132a 0x2bf461e8570932b) (w 0x7922b8c857038a 0x32fc68b85151312 0xcec58d8c250ae2 0x268c2238363077e)) (q (w 0xdc20f2c9950262 0x145c48f88f7133e 0x3c5c745850f19fa 0x30940f98ee91d3a) (w 0xf044d183bf088e 0x18c48281311636 0x111c1df833b03ca 0x18e4ca89a306c6))))) (q (q (q (q (w 0xcac6c38b391dd1 0x1614482829b132a 0x8920f2c0630552 0x3bc0df850f02aa) (w 0x30940f283bb06e3 0x265409881f10142 0x15b434e41e59346 0x100c302860d1d16)) (q (w 0x3ba45d885b91672 0x79425d80ed0776 0xbb417489050b0a 0x18c14d82a9194e) (w 0x265409881f10142 0x131c1b840639346 0x309403183370a12 0x265409881f10142))) (q (q (w 0xd7408140639346 0x3bc0aa84f3037e 0xe144d540ef8a1e 0x3a3446d86468207) (w 0x16e477441559126 0x3b42c283bf05da 0xeea0dfc5cd098e 0x1b4415741e581de)) (q (w 0x3d4c4bf8385104e 0x16e412982ed0046 0x79418a83370b0a 0x7cc0df8acf14d2) (w 0x7c403185cd184a 0x6fe4d189950262 0x17e436a893902a9 0x8c1b1838507ca)))) (q (q (q (w 0x3b47a983bb0782 0x30940f984c5098e 0x17044d1813103e2 0x17e422d89a8855f) (w 0x143c28b8023070a 0x268c7a985cd03e2 0xba419b81e485d3 0x17340df82af14d2)) (q (w 0x4c461281f300c6 0x3ba031c9a3132a 0x309419b8509098e 0x32ac40540ef8262) (w 0xe047948ee8837f 0x18c0df8131006e 0x1892031c9a30c2a 0x283c30a84c31c8a))) (q (q (w 0x268c0318f030e42 0x324c6a68d30837f 0xa9c22380a31d9e 0x2b74200845883cb) (w 0x1bc0d781e5037e 0x268c4aa83bd0382 0x2fc403182a70146 0xa9c1de83bf0146)) (q (w 0x2a031c9a300c6 0x305a037c30b060e 0x1aba0dfc197098a 0x1e9c75d85810c5e) (w 0x70645288990a1e 0x161c3e58b690c71 0x27044fc81c10432 0x1c9438d871d0cce)))))) (q (q (q (q (q (w 0x21dc44c857b0932 0x364c44e889300c6 0x2843c188a703d6 0x706287851703e2) (w 0x1c6c3b886b91149 0xc6c44c84990afa 0x1e0c0e084a5098e 0x229c0f880a11b26)) (q (w 0x706449806310ee 0x7963e5896d1149 0x225c0e0818312be 0x21dc453889d037e) (w 0x1320e0cda500c6 0x10f4029815b016e 0x7bc17a80350b7a 0x31e4134841714a6))) (q (q (w 0x1366d281c11026 0x66c0c281e5112d 0x14e0318877141a 0x153c2f284e91845) (w 0x1d4c44b84570a9a 0x18c43b88a70f96 0x30bc2a640b78556 0x1264449415b88ae)) (q (w 0x56c44b8d930afa 0x2dc18b87831132 0xaac05188a703c6 0x5b450b87ca816f) (w 0x1b1405b895512ba 0xdac35f86bb1366 0x229c18d8053020a 0x293c129806310ee)))) (q (q (q (w 0x16246984053809a 0x1366ed804d00a6 0x14e00180a3128d 0x3da05bc1851419) (w 0x49c54e81c1840e 0x8443cd800e83cb 0x4dc0f2895d184e 0x20920f2c1f30262)) (q (w 0x7cc64e82079dee 0x28410580a50146 0x7960f981e503de 0x158c24c82f91395) (w 0x2064393882518da 0x6a44078241047e 0xb5c6508c7d135a 0x1c920d4c0a50146))) (q (q (w 0x27542bd82f90cd6 0x3294506822e8423 0xabe2c28c84847f 0xba6470851f11d9) (w 0xc1e2ae8b311481 0x1d22185c21502b1 0x1594328437192a2 0x19821c0c62f154a)) (q (w 0x219a200c651057e 0x10f63e3885d041e 0x116604c809d1015 0x3d40dc81e71015) (w 0x17c0f9874302c6 0x217439c843d00f6 0x79e16683d88373 0x10f439c83170e85))))) (q (q (q (q (w 0x21ac59742cd90ba 0xb340b180fd0372 0x6e621e805f03e6 0x3d40dc84590e71) (w 0x17c0f982cd02c6 0x30420dcc85d087a 0xb3642e87390142 0x7b21ccc3570731)) (q (w 0x7cc42e873900ea 0xb340dc803d087a 0x217410b886680eb 0x219a03ac0750efe) (w 0x1d603a87a3095a 0x11c0dcc60109dd 0xf667a688a4859b 0x21dc3e4820f1101))) (q (q (w 0x11661848046887b 0x12b63af864b1b99 0x9c6122829b04e1 0x224c277c93b0c8d) (w 0x13ba279cdf31196 0x95c1b244ef870a 0x2efc518425786ce 0x382a2b2cb890abb)) (q (w 0x2544409456d861e 0x37d22b8cc9d062e 0x349c44c458192ba 0x213a0e0c2b10382) (w 0x1b7c13e827f01ca 0x1a1c26186288c2b 0x175c02f87c28cc3 0x1854330854b0342)))) (q (q (q (w 0x1a6a2ebc4c310d6 0xe443085d70b12 0x279c0ee403990c2 0x197c37d809101a6) (w 0x46437489fb00e6 0x157c43a4115822a 0x2cf42bf8465022a 0x217c404886916d6)) (q (w 0xe406c853900ea 0x17041fd87b8822b 0x222c31686450c52 0x1c0c49c84fd094a) (w 0x27d408a871b0e3e 0xe406c858910e6 0x456433885b0d36 0xc140028cdb04d9))) (q (q (w 0x12f4275888b103a 0xa245c585c50806 0x21b42c482830d06 0x21ac08a8405081a) (w 0x2e7208ac03901b2 0x21a46e38d570e6a 0x81a144c87310be 0x2a12103c0a3014a)) (q (w 0x10361b583690636 0x1d021f9c8a907e5 0x180445e88cb11b6 0x19863a38c288baf) (w 0x14003826918fd 0x1a1e4b185848cd7 0x204a2d6c5ad1025 0x1a760078825042e))))))) (q (q (q (q (q (q (w 0x3322357c2351909 0x147c6e646df8b32 0x9a417b471d9352 0x16146e74727814a) (w 0x1d0e6f088fa8e73 0x65458d82ed16f1 0xc3618689568e8f 0x3c5a3a4c19514c1)) (q (w 0x8d40ca8b1f088e 0x29436f8c850b0a 0x2a1a3a9c2ef0146 0xaa415747838c5e) (w 0x8ba157c0a50ea6 0x34ec3a483b70656 0xbac17680a3014a 0x1d4e72f8e1c876f))) (q (q (w 0x111a183c30715d1 0xedc74587530e92 0xbb417586df1aa2 0x28c05082af04ba) (w 0x31ec12142af814a 0x1c745ee42eb9342 0x37341e08ddb15d2 0xecc0f681f305d6)) (q (w 0x33d455b82f304d2 0x1c9c67c42eb85ea 0xaa44b1803b1c3a 0x1c9c60f403b9bb6) (w 0xede0ca81990766 0x20f43fc8cbb0999 0x1b4c4fc8aa5060e 0x2c7c6e68ae907ce)))) (q (q (q (w 0xd4417582f90076 0x7cc0f883c107aa 0xee06c83b703da 0x34dc69a82a50f65) (w 0xbd2175cc750fca 0xc36767825d061a 0xec1ee821905d6 0xf041db81ed03e6)) (q (w 0x16742f087928077 0xc346c48d4d1a6a 0x12ac587883c85d7 0xc3630d8619062a) (w 0x554324842b147d 0x1dc436d875507c6 0x17ac2e7830d0e9e 0x3734574862f1bb6))) (q (q (w 0x5562fc8df3102e 0x24e41dbc71d0c91 0x5542e7c6510ed6 0x2ba431785f91be6) (w 0x173c6e641559b9a 0x18bc1db45cf95d2 0x1b742f743b79b9a 0xf8c18682bf04a2)) (q (w 0x1d7c3aa86db0ee2 0x3734317846b076e 0xafc2918a3e861b 0x24e41f186490c8e) (w 0x2a943b7876b0db6 0x20b421f85cf061a 0x376c317815510de 0xcfc2d08dcd15d2))))) (q (q (q (q (w 0x1d1c393822e82ab 0xc36154896318de 0xc3406c815505d5 0x1d1c11741558076) (w 0x1c7438342eb84d2 0x86452b883d1352 0x50465a810503e6 0xa9c507819912aa)) (q (w 0x50618680d905d6 0x24e428285bb0c8d 0xfa436886d50e06 0xede76289a085d7) (w 0x12942558a691079 0x16140f981e305d6 0x28dc2fc89c483c7 0xedc08281e285d7))) (q (q (w 0xbac0c381f103da 0x37345748ddb0c5e 0xbdc17a82a705f2 0x55418680d90282) (w 0x1f1201dc2af0076 0xabc01d82670d0e 0x2b54453403b808e 0x17f446141419e76)) (q (w 0x78e6fa88c282ab 0x37d2157c5e1008d 0x1784582430d861e 0xede0f1859d0b32) (w 0x93c48c8baf1c89 0x24144b083a487c7 0x30b435d89af0d8a 0x11c41f187e50636)))) (q (q (q (w 0x94c0f1871710d6 0x16640aa89010b72 0x22141e4859d0b36 0x92441d8c75076e) (w 0x18420aac24f049a 0x3cbc41241e38276 0x14044f5864a8493 0x18403581cc849b)) (q (w 0x93e2ff87fa80c3 0x24921dbc21f17ad 0x50410643e391be 0x32606487ec8283) (w 0x1860f980610e89 0x8362bf89f709fd 0x257221fc6db1659 0x18bc1f144718432))) (q (q (w 0x21921f1c6470c96 0x175c4338875094e 0x114435244a79c72 0x55420144ff87fe) (w 0x14160aa89408807 0x2c822ccc1551315 0x55431c459b82aa 0x360aa800c8b3b)) (q (w 0x1a005c1550015 0x554514400782aa 0x173e0aa875a8b77 0x1d422ebc155182d) (w 0x5546a745e182aa 0x17be0aa8ada8bd7 0x213a308c1551af1 0x5546c3463982aa)))))) (q (q (q (q (q (w 0x1a960aa8baa8d0f 0x14422a2c1550a89 0x554721451182aa 0x1b7e0aa8cea8dbb) (w 0x34d2383c155124d 0x55447c474782aa 0x1d460aa8b848e93 0x303a3a9c1551585)) (q (w 0x554163475b82aa 0x1e4e0aa8d50858f 0x3c5a3cdc1551e35 0x5541c947b382aa) (w 0x1fee0aa89668727 0xa7a312c1550c49 0x55400a429f82aa 0x47e0aa811e802b))) (q (q (w 0x1ba109c1550425 0x5540df406f82aa 0x213e0aa8f2c837f 0x19aa30ac1550c29) (w 0xd3c3ca415582aa 0x215e08889808cd7 0x11940a68e23029d 0x382c2ff8e5a90d7)) (q (w 0xfc42264885808e 0x17e4454444d87de 0x230e1028890913b 0x264466d8b390609) (w 0xc1626185891116 0x23e65e28b2d10f1 0x11341828d331159 0x23e436889c10ee2)))) (q (q (q (w 0x224445b88b9070a 0x227445983ef07da 0x3cac45b4305915e 0x2adc43c88b91122) (w 0x22c36d8785061e 0x380478a870b0106 0x230c18288ab0236 0x22cc1f783eb115e)) (q (w 0x22a2182c8a9113a 0x13d414f48c38c02 0x18fc5c587d90806 0x230c421429f8b12) (w 0x16ba182c30509eb 0x1704316890912ca 0x1b043aa8e870c92 0x147c27e870b0e06))) (q (q (w 0x224445b88af070a 0x22cc2c483ef07d6 0x13d231fc8ab113a 0xc143f7863f00c6) (w 0x3cac33f83a88fb3 0x49c36d8667052e 0x17a43d487150896 0x155c33480cd0a76)) (q (w 0x22dc45788b90792 0x1fbc1f783ed1122 0x162430a88ad060a 0x21e41b1889d1166) (w 0x23e230ac63f0fb2 0x22a4300884303ca 0x1d54324851f1156 0x18bc3a787710db6))))) (q (q (q (q (w 0x22bc45c8385089a 0x1fbc30a8891116e 0x79644e88b3060a 0x22c4182c5fd1151) (w 0x127a0f2c1e5089b 0x22ca24fc3ef07d6 0x218c45946159c16 0x1ac2fe85f91162)) (q (w 0x188c22b8e4e80d7 0x1ae454883100d6 0x2f231fc29f0899 0x11cc23c87850dba) (w 0x9f4371873f004e 0x145c28a88a908ba 0x2e8c3e1813b0b16 0x22bc0f2885f0ef6))) (q (q (w 0x5b446887ef00d6 0x2f631f84c30a96 0x9f609986411041 0x79442f80bd0d9e) (w 0x9f442f40bd80d6 0x15a40d1427d83ca 0x4ec31c862b0bde 0x79442f86cf15b2)) (q (w 0x9f405e806b0986 0x9bc5d1844c80d7 0x130c03581390c72 0x2fe2035c1e510be) (w 0x6a445b81f108c6 0x22bc4488e0b11d2 0x2f645981e510be 0x206a0d1c19d1221)))) (q (q (q (w 0x1adc05b81891946 0x217c0d18e0b017a 0x1e1205ec8b303ca 0x185403684990302) (w 0x854454854d041a 0x1b3c3d4819b0a42 0x41409a8125025e 0x22441f783eb017a)) (q (w 0x22ac0f2885f115e 0x21243e640bd80d6 0x1ea46288a631d06 0x68c43c83c91752) (w 0x1c6c4d8881b026a 0x127c38587030db6 0x2f447488b71172 0x79442f88af1122))) (q (q (w 0x298a05ec06b1156 0x8543e687a9024a 0x79442f8891041e 0x127c4fb8b6a8347) (w 0x15440d188b70353 0x1ac45588af017a 0x68e2f98cc6817b 0x68c2f3840b1a99)) (q (w 0x224432688b88347 0x6a624f81a90a3e 0x6a41be811f0899 0x1fbc03588ab040a) (w 0x217c44888af017a 0x1ae45b84f503ca 0x118408f83290f29 0x180445988430b12))))))))) (q (q (q (q (q (q (q (q (w 0x1ac0f2885f0bf2 0x360c3d0406b9152 0x8362a88578817b 0x144a035c06b0899) (w 0x1b3c56c80331226 0x61c0c281830e26 0x217c09c806b0312 0x10fc43c427d83ca)) (q (w 0x18c37c88b906fa 0x22c442184911afe 0x22a42fe86010932 0x20c0f9821b0f0a) (w 0x4e413e897d03d6 0x217c44883ed07d6 0x7cc0d4427d83ca 0xdf438988b7105e))) (q (q (w 0x293c623803b1066 0x210c13387c509c6 0x17e430088b11166 0x79442f806b0bfa) (w 0x9f40d4c8a91156 0x27cc27a427d915e 0x6a40f2885f0272 0x6a618288b1115e)) (q (w 0xc16455849f116d 0xfae45c837d11f1 0x180445988431832 0xc1409c88a90bf2) (w 0x11340f2885f1122 0x1d3c3a686db0e12 0x83c0d483150c3e 0xfbc1f8827d0f9a)))) (q (q (q (w 0x6a6457806b1122 0x152a13ec3c71dc9 0x3c3a1f6c4510b36 0x2e0c3c2443f909a) (w 0x306466a8105061e 0x22440d487ef040a 0x113445781e510be 0x6a43f7820507d6)) (q (w 0x230c42188af1122 0x1a4c454889d1166 0xc5430f874f0db6 0x1ae03583ef07e2) (w 0x1a4c1f488d503bd 0x20c51e43eb8db6 0xaac62c8a2d05f2 0xc1464781330d9e))) (q (q (w 0x4141be83eb0e16 0x81403589f31aea 0x22bc44881a90fde 0x210c0f2885f04ce) (w 0x2274459844d1186 0x6a60828f3e80d7 0x3c94425819f045d 0x132c2ce41e584ca)) (q (w 0xd1c431430587f6 0x2440be81dc868f 0xfc61ea8cf687df 0x1442226c25d1bf9) (w 0xc5c409445d89aa 0x1a1a230cced1e7a 0x4141274473872a 0x11c2c4862b0172))))) (q (q (q (q (w 0x1e8412f828b0522 0x24543ef8007017a 0x22d2127c7e70782 0x38ba12fc18f0316) (w 0x97c3ef824f017a 0x6d40de83d507ae 0x28fa05ec1870fce 0x6d632586490c66)) (q (w 0x2fb42cd85c50b79 0x6f65ac84170e0a 0x7c2127c205114d 0x111c3a3425f813a) (w 0xa461548ecf1926 0x3e2154c3fd0805 0x13a42f740f98976 0x2c240ed43fd8ad6))) (q (q (w 0x274c02a8efe88f3 0x1b045a48bb906d6 0x18f224fc06b0d26 0x135603585550aa6) (w 0x240028ced196d 0x1ed227ac12f0306 0x1fec61c45218b12 0x5e445e45538806)) (q (w 0x5e66d786011e62 0x7cc5cc81ef12ed 0x17c422a844502f2 0x9425284c3008e) (w 0x145c3fd82830a2a 0x1c1420b8c350e1a 0x136c2ce40258b12 0x5e62c48009098e)))) (q (q (q (w 0x1fec2a984b90a1d 0x1b42f8845489b7 0x11dc01281790462 0x16ba036c58909b6) (w 0x103a23bc3150c5a 0x362c12a440f8ac6 0x20c0b6829084ab 0x1aca26dcbb91692)) (q (w 0x105c14145539862 0x21c2012c025005e 0x11a017c3d70546 0x20fc023457993e6) (w 0x179e39b85c28b37 0x100a2f7c94f0c91 0x16ec2a584ff097e 0x12247238502897f))) (q (q (w 0x8342a544ff890e 0x140428184a5090e 0x18561338982841b 0x269a31ec13100d9) (w 0x26dc596463f8436 0x24a45dc46698aae 0xa44023467f9ba2 0x1ace26d80468523)) (q (w 0x381c1a1842709a9 0x1c6c324864b0af6 0x27b434686891272 0x143a26ac1db166a) (w 0x1ac28d46cf8242 0x1976035865c8a37 0x205232fc06b0cbd 0x1ac1fb46e380d6)))))) (q (q (q (q (q (w 0x1b9e03586e687ef 0x1ba237cc06b13f5 0x1ac32b46e980d6 0x18ee035863a8caf) (w 0x1ca1a6c06b0699 0x1ac5bf407380d6 0x1cde0358dc68e13 0x623a6c06b1ba5)) (q (w 0x1ac5c8401980d6 0x1ea603589f08f0b 0x21c6c06b0719 0x1ac5c0400180d6) (w 0x35603580d48f87 0x9e226bc06b09ad 0x1ac28e427980d6 0xd2e035834a8a3b))) (q (q (w 0x1f5a3e6c06b1e89 0x1ac73847d780d6 0xa4e03582928fb3 0x21aa1c0c06b0701) (w 0x664312406b80d6 0x2f605e88ea8c4b 0x359a284c1950a11 0x75c66747df835e)) (q (w 0x4ce09986408fdf 0x172a320c1350dd9 0x80c1ba45d58baa 0x7e60fc86ac8407) (w 0xd521bac58f11b1 0x92c017435583fe 0xe0018624805f 0x2d222c7c26b0e25)))) (q (q (q (w 0x29ba312c11b1736 0x12c440046ad8ac6 0xc741b544b19e26 0x2056048865e8ddb) (w 0x93e47e824f1005 0x1be2419c4c30a95 0xd9c318831d0cae 0x162c3038ba2863b)) (q (w 0xe145db86488b17 0x1f8c0c5843e8c63 0x229c1e283cf111e 0x85c60543cf8782) (w 0xa0241fc0ad1a1e 0x15c1d34843813e 0x20c17b4057874a 0x212e54b83e6874f))) (q (q (w 0x26cc2808d770af5 0x217e36886d90e06 0x10a4009855509ad 0x53c0a6857b0afe) (w 0x15435f867b1366 0x7fc422836713da 0x5f403540558216 0x264c2bd857f0026)) (q (w 0x19944d9814f03b6 0x4e08581ff0cf6 0x5f42aa86171649 0x1ac432b83f70646) (w 0x139407986730cea 0x53421780170196 0x5e1a181ff029e 0x1554213831d01a9))))) (q (q (q (q (w 0x15ec2bf817d0036 0x1a2439281db1326 0xd0c00b86770cfa 0x1afc544864b06d2) (w 0x42c02a80130eba 0x7b2009c52d03fe 0xbcc52185ed051e 0x136410a81f30142)) (q (w 0x854104830f0f96 0x5e0a28e9509b2 0x5e00b82151475 0x11c4634872f001d) (w 0x1df4105897703e6 0x346200dc0170562 0x28ec238805598d2 0x1ae105897703e6))) (q (q (w 0x47440984711475 0x6c10b806b0246 0x5c15889770416 0x1ae6098a3a8037) (w 0x1f3a065c11d164d 0x32c023860114ee 0x28460f40cb823a 0x3ce40c8601008e)) (q (w 0x11c30083170f9d 0x32c07981f31826 0x83c62882b103e6 0x6c00b82b100d6) (w 0x162440e406b83e6 0x48e04f8a668197 0x6c1878c6b1e5d 0x1ac5c48601008e)))) (q (q (q (w 0x1804023830f0bda 0x516035801b1712 0x53643b82050fd5 0x2fc060807b1e5d) (w 0x48c2578ef303e6 0x48e4bb86df12ee 0x6fa0a7c2ab1c91 0x306402341bf8262)) (q (w 0x82614a804683ff 0x3b7a14ac5a50c35 0xbce7988ed30bfa 0x374215ec2bd1831) (w 0xa4a18ecac5132e 0x26cc1f78b3d0f52 0x155c41c890f0cca 0x12243d481de8527))) (q (q (w 0x26cc234857d0df2 0x28fc32343238cca 0xc8c36c875d07d2 0xd0e37086f88647) (w 0xfbe095803d06b1 0x2a92091c30f0245 0xd3c2d844298aae 0x32741b8435b86b6)) (q (w 0x10be3f9802486e3 0x309464b8aeb1049 0xa0a234c9510742 0x162453944af8a16) (w 0x1366208840289af 0x139611a82330f69 0x11c2aac60117c9 0x27604e81f318d2))))))) (q (q (q (q (q (q (w 0x169628989130a29 0x4dc0f9809d03dd 0x7cc4a88a9e813b 0x18045c4409d813a) (w 0x2ec04f8617808e 0x1d140f9850500fe 0x27474a8977007a 0x1c2098a788ce7)) (q (w 0x104e03f807d0806 0x3f42098a8d0175 0x19cc1f7816302d2 0x1d144bb812b007a) (w 0x58e04e81f31d2a 0x25da0a6c14d1101 0xf474a4413813a 0xb1a209c09d0826))) (q (q (w 0xb1e17a82f70516 0x37d217ac5e50ff9 0x2a342898033058e 0x7cc1f781691712) (w 0x3a5409589770826 0x14c436f412b813a 0x3a544bb812b05ef 0x152204ec09d02c6)) (q (w 0x922095c4c5031a 0x1d1404e812b19ba 0x104436f84428257 0x3a540218ed10b8a) (w 0x48c023416392ee 0x2e244bb81630c02 0x16ec2b485050ace 0x48e3a2812b1d2a)))) (q (q (q (w 0x3d42dd850519c9 0x4ac2b481230242 0x48e4bb87451d2a 0x79a095c06f1be9) (w 0x1ec1db81d101f6 0x58c2a1850c82c7 0x10c05d80b90862 0x114c2bb85050806)) (q (w 0x3a540f9807b00ce 0x213a05cc9770e8a 0x7462b485bb0086 0x7440e783511d31) (w 0x92407a84c51e6a 0x3a5404e81f30172 0x92205cc9770e8a 0x48c05c8191031a))) (q (q (w 0x11a05cc09d0e8a 0xac46138b271c9a 0x204c10b8215001e 0x7cc50d809d104a) (w 0x10742aa400f8172 0x7cc4ae8047024e 0xac400b8dae8247 0x48c0f9895d008e)) (q (w 0x2092007c0b9001e 0x49c0f480990b5a 0x27400781c10416 0x3e05c81f31436) (w 0x66c0c485ad1525 0x7cc05c8a1b001e 0x2c9c166400f813a 0x2e60e081270416))))) (q (q (q (q (w 0x3692091c1f306e2 0x39320c8c1270616 0x14c40238ba10976 0x7460c8809d164e) (w 0x7cc0e8830b0ae1 0xac20e8c1230172 0x74420e8127002e 0x12a091c1230172)) (q (w 0x12e05d80bf051a 0x12a07fc18501fd 0x3fc2b58c4108f6 0x49c0c8809900f6) (w 0x3272025c09d03e6 0x2c9c6fa40ff83e6 0x3fc40988190616 0x48c025841d013a))) (q (q (w 0x7cc1b880b9001e 0x3fc34e404b8172 0x16045f240ff813a 0x2e40f9804b01fe) (w 0x2e66db80468097 0x11ec23f8e13099d 0xedc12440ff87fe 0x100c1fe8a4d01fa)) (q (w 0x1d1404e81f301fe 0x3fe74a812d12ee 0x6b40348a2d1be9 0x1b407f80eb0492) (w 0x2e2400785f90ffa 0x4b4218809d0836 0x3fe283804b1d2a 0x48e02585f91711)))) (q (q (q (w 0xdec38983271269 0x1ff40368b730b6a 0x141423f847d0246 0x4b407f850f0b32) (w 0x3c3a28e9503e6 0x10c404e841b0096 0x25dc17b8e9481ff 0x12746778aa48247)) (q (w 0x1d3c3b886670eca 0x129418d862f0c3a 0x6461e4850f00da 0x1aec3fb86c50939) (w 0xe1418d8d81028a 0x414090850b0196 0x2b340a68e950322 0x12c1278075001e))) (q (q (w 0x10c404e841b0dca 0x157402580ff0246 0x25da07fc04b1712 0x12c09141918dbe) (w 0x1a441e08a148247 0x13a4178805d04a6 0x1b7c18780750972 0x1fdc516875102fe)) (q (w 0xaac04d85130a1a 0x23d43fe8047028a 0x7cc2fe85f90c02 0x3c566814d1d2a) (w 0x1ec09180ff1712 0x25dc3a2809d0492 0x484289405d8096 0x3a5407f812300ba)))))) (q (q (q (q (q (w 0x12c0c8405d8096 0x48e0a28dda81ff 0x3a5444c8a430b0e 0x17602e80ff0096) (w 0x23d207fc5f70ff9 0x6460258b890bfa 0x38220e8c12106a5 0x3ec0a880c300de)) (q (w 0x3ac73a406f80f6 0x3d42c3850f0806 0x6b40b141e98242 0x58e03d80c30176) (w 0x3416485f905e9 0x10407581cb06ae 0x7cc4f1850f02ca 0x12c5c480f50242))) (q (q (w 0x30c5af80ba851b 0x1ff2166c1f302be 0x186c2fc85830bbe 0x170432287550ee2) (w 0xc6c18785170c26 0x18bc5c48c1900ea 0xbc66fa86e5049e 0x2e240db828d059a)) (q (w 0x53403f848108ea 0x12c007809d0806 0x161c090800900ba 0x14cc672428d8322) (w 0x2e244af855c859b 0x17e42f887fc85eb 0x93a185cb8905ef 0x24e4187861309a6)))) (q (q (q (w 0x27cc03a8ac50d8e 0xbd41858601008e 0xf040a686e51712 0x75428b816d01d2) (w 0xa3403f81e9039a 0x12c0f982cd0806 0x6442c3812100ba 0x1d14025897701ea)) (q (w 0x60402341d58096 0x1d404d8a2c8303 0x180418d8297008e 0x1b943178aa90eb2) (w 0x924566897702fe 0x15445c4809d03aa 0x6dc127814d0792 0x7a60258191001e))) (q (q (w 0x7a43fb81451461 0x516025819103aa 0x7540a281231131 0x54428741458322) (w 0x2fa0b1c4cf02c6 0x7a60e681ad061a 0x7cc0f480fd02c5 0x1ec5c4805d001e)) (q (w 0x1d1404e81d50492 0x58e0a2804b12ee 0x1ff20f4c30f008d 0x2fc431828d8ada) (w 0x73403081ad00d2 0x644007805d03e6 0x2740ea824900f6 0x51402589770e8a))))) (q (q (q (q (w 0x4ac061406982c6 0x2e2402e81f302a2 0x2740ea824900f6 0x1d1403480fb12ee) (w 0xa2c0b4412b8096 0x2fa0a8c0410186 0x2c0f382d31b1e 0x144c208840302a2)) (q (w 0x64402e81f30256 0x2740ea824900f6 0x3f407d814512ee 0x4ae025874500d2) (w 0x2c20182cf03a5 0x2ec05f80410086 0x3f40958f01035a 0x1ec0a2806901f6))) (q (q (w 0x7cc3a289770492 0x174025800f013a 0x26c30b400f83aa 0x25dc04e81d50492) (w 0x1b414640698096 0x184241412b92ee 0x1864bb874500f6 0xbdc03085e105e1)) (q (w 0x54c0ab815f0256 0x1a405d80bf1712 0x534124840300f6 0x14c4299874512ee) (w 0x2740f981d5001e 0x3a540c8805d0096 0xf540e5400f8096 0x63c150404b81f6)))) (q (q (q (w 0x1f41eb8c730492 0x3a54007809d03e6 0x383a02ec9770e8a 0x7cc28280618626) (w 0x3a5402e800b0082 0x182034c74512ee 0x1740058e950082 0x1860f9874512ee)) (q (w 0x7cc0b582850c2d 0x2ee4bb8e950082 0x10440a8806f11e9 0x2ec07e84030862) (w 0x174005806900c2 0x1d140c7804b12ee 0x1140f9800f1d2a 0x18405d80fd0806))) (q (q (w 0x12c005897700d2 0x3c74a8745031e 0x1c1a022c05d03e6 0x340208f190516) (w 0x48407a804b039a 0x7cc02282490316 0x1d1474a800f013a 0x3e2022c05d12ee)) (q (w 0x104201800d0656 0x62c09080f519ca 0x1fc1248505109e 0x25dc02e804500f6) (w 0x2740f98e950e8a 0x17540f54041801e 0x704105812708d2 0x3c020809d03e6)))))))) (q (q (q (q (q (q (w 0xdc410a8570808b 0x11411182b1153e 0x3e0f9800f0082 0x3ca020cbfd18c9) (w 0x86c4a88c9d062e 0x47418b8732808b 0x60c399404b83d6 0x1f74628804b030a)) (q (w 0x1ff43798be9041e 0x15fa025c1f31142 0x1d3428e8503083e 0x4c4287405d8ac2) (w 0x26cc3884061898a 0x23bc60a88e080d3 0x11a037c7d3112e 0x2f64476407f8536))) (q (q (w 0x2ee0648898813b 0x2fe1798b5b1da5 0x229446583551001 0x121c03486be8193) (w 0x381a034c9e11b02 0x3cc45ad40f38b6e 0x398207cc87b119a 0x32446e40bf817e)) (q (w 0x2f1449484da8193 0xf5c28840fd808e 0x2e1c5ed412b88ba 0x155c255862f07e6) (w 0x381c38d87710e06 0xf2c70f81de828b 0x18c428041519296 0x54e49c866313ca)))) (q (q (q (w 0x55e023846f1475 0x11a0afc4a51285 0xf7c10041638e62 0x8f41e282ba82d3) (w 0x77c08c865d0cae 0x1c9436d86931c0a 0x1cfc2bf817702f6 0x21a4160877f0932)) (q (w 0x21da0c1c8611012 0x46c43e887b02a2 0xf2c27f8bca8323 0x27940a9809c835b) (w 0x7360c583f0813b 0x21ec43e8681111d 0x9c20e9c0d910fe 0xb1c60c41d58612))) (q (q (w 0x107c01080d683cf 0x140c62783690afe 0x15840bd88271366 0x24ac36886d90c9a) (w 0xe141e48f2b1cae 0x12611080488043 0x41e083833513e5 0x216c4fa818310e5)) (q (w 0x1e5a0c1c0d910ba 0x8064468801160e 0x54446088170041 0x37345ff87750236) (w 0x546070871d1bb6 0x16ec2be80431cd9 0x2182107c21f0aa2 0x8208ac11b022a))))) (q (q (q (q (w 0x147c16840218a3e 0x126403b8b828447 0x6c60d8825680ef 0x79a015c02b1485) (w 0x1e520f3c267057a 0x8f62c4806d06de 0xeac11e81a70831 0x1624133811f1b3a)) (q (w 0x24941e48ac484e3 0x2a02142c8a510e6 0x1fbc276828b820a 0x79c77d8712851b) (w 0x1e0410181050537 0x3202150c26703ae 0xdf45b68db50a2e 0x31ac66a82ef101e))) (q (q (w 0x155c150830f0bda 0x22240e9888f0c5e 0x74e1338881111a 0x253215dc89f1e39) (w 0xaea166c8fb0e86 0x138446f82bb825a 0xb3447e87990f16 0xdf40fe42cf82fe)) (q (w 0x1a2c3628609093a 0x2db446f41fd9266 0xeb41e28315036a 0xdf414b83e507d2) (w 0xc3c6358cd505de 0x23f441c82cf167a 0x24e4368871b03fa 0x1a2c34686890d8a)))) (q (q (q (w 0x99c06d85a11266 0x11c0e9817f059a 0x1a52167c5f90c02 0x243c1398937015a) (w 0x20c1be8efb1072 0xf241e283c30b9e 0xaf40f38c190e26 0xb3c0828a8113e6)) (q (w 0x99c06d81d709c6 0x180402381d302fe 0x3a5c4a642cf8bf2 0x5fc16782f19352) (w 0x180402385f903a6 0x14ac293832283a7 0x32041e683d102fa 0x18bc2ab8a6f129a))) (q (q (w 0x223442d8a85111e 0x2204441880d10ee 0x9d40d8417d8b42 0x1b6435f83e9185a) (w 0x27b41e283c30526 0x21d418d8385063a 0x25342ab8839121e 0xc72149c17f0c02)) (q (w 0x23f443382cf8792 0x2532149c17f0526 0x226445382f58aae 0x5fc166829305ef) (w 0x5f62d081d302fa 0x3354177890708e5 0x74e1878267063e 0x190c2a0848d03c1)))))) (q (q (q (q (q (w 0x5fc0e980750236 0x3a540a686e50956 0x5f400780d912ee 0x5f6300804703ae) (w 0x5fc1e4828b03f9 0x9c43ba8ae903c3 0x3620fec04701b6 0x1d420c8c8810322)) (q (w 0x1e0404d83b700f6 0x41409082031146 0x6440db806d004a 0x5b43f780130f4a) (w 0x223c2ab894d03f2 0x2234444885b150a 0x17e44408883101a 0x18040be81fd008e))) (q (q (w 0x219c17a88748027 0x1b425788ce80f7 0x277c28b88df04a6 0x243c47e858909aa) (w 0x46c03680d88137 0x182404d4121820a 0x26e1c2817f0242 0xbda0fcc5f905e1)) (q (w 0xb3403d81f90136 0x5f40fe801302fe 0x41c11840138c02 0x31642f682ef04e2) (w 0x1ee1878267023e 0xf6c3c980e706b1 0xeac021859d0996 0x336c1fd87610b8a)))) (q (q (q (w 0x39c0a1409b8b12 0x14d40b58165007a 0x1d2400a80fb0cd6 0x336c04d87b90b8e) (w 0x7cc74a87fd0b12 0x25dc03d8745001e 0x17e40eb817d0026 0x2f72009c601008e)) (q (w 0x23b43d78c9b0722 0xaac1d3899c8137 0x95411982f9020a 0x1d8c6ba8cd51832) (w 0xa32083c26711ca 0x1a244fc8381035e 0x1b44369852f0a52 0x26c1c88b2d13b6))) (q (q (w 0x18bc1e481070f5e 0x238c13384e311de 0xe0204dc8ed10fe 0x27e43ef80730e9a) (w 0x45c18e842b09ba 0x13bc4ed8a6f0da6 0x18bc7958abd0792 0x26c432838511de)) (q (w 0x23b443f88e3103e 0x41e0eb8acc8137 0x5e412984af0195 0x3641b4806d004a) (w 0x4843688021104e 0xf244328dd1070a 0x26c47088ef04e2 0x225c41e88ed020e))))) (q (q (q (w 0x4c40f88e310fe 0x2332009c601008e 0x21ec46588611e56 0xaec75340219126) (w 0xc74430409b9196 0x23340ab83c903c2 0x224c43d8eb51196 0x784023410783ae)) (q (w 0x4c083416b9ca6 0x224c0b588cc820f 0x10b479888be82d7 0x18243698121118e) (w 0x5ac4308df30042 0x21ec75a88cd0792 0x41c00981d71126 0x2e22083c013117a))) (q (w 0x4c083812183ae 0x41e0f380468027 0x24920b5c2670535 0x335463582ef045a) (w 0x17920bcc30f04ce 0x2d2c22b85510d9a 0xbec0ab00ca 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,222846737750257574251306500102),(1,842269348257259659),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1761313),(9,127008224264223),(10,1058472920119418994),(11,6509830169),(12,309515236545769524621889232925),(13,9664471073),(15,846849518089030855946956030024),(16,1441254147554394144),(17,102816082419832),(18,1058472920454586482),(21,1927667096901771295),(23,8670811987840976789619),(27,12215115830),(28,986406528108871734),(29,69823362131476081516896302),(32,66196621566119241900548234),(34,118208171581585),(35,1425454),(36,3732379362683433193840726416425094),(37,128649974784033),(38,69823398970913880206139424),(40,70730203930468672474439694),(41,8671005642625087955083),(42,433327376649439446085523292224),(43,1414163272303001611),(46,67797768039999964398932169738355474454),(47,14564114486),(48,986407080079646867),(49,118210050777247),(52,156546007458148055864755836975851614969878),(53,10671104033),(54,1058472920454709362),(55,981870486714253360),(56,8671010148973494280327),(57,15089702383366206349318),(58,12214255649),(59,299610809168276952073365536785),(61,8523233532201562939506),(63,102815948431406),(66,69823841746828046554751146),(67,217903744039531901117022855194),(68,19647258389713345988214801),(70,86871082655759),(77,532370438695581590207515533390),(78,1042411403778606690308607893526),(89,37782916774043986778521632),(91,788217356501565579),(92,93469159858222),(93,8670789456647290773568),(94,842273747042017394),(95,69521278245993372564594713),(96,62870636662092568835793031),(98,37783396411920546150146077),(99,792729752825061391),(100,963857189729738777),(101,71032915243979706371031154),(102,4464548965583463874585),(104,7932942225441410826304),(105,846853145309220565352855535686),(106,34456525915544701768908806),(107,2028471242300489109506482273075206),(108,1753174),(109,127005874454574),(112,10604134430),(119,7932942212246935855218),(120,11806479223652350337056),(121,309514329630174497402702463008),(123,1277980),(124,65893319902781596435488793),(126,4766829272729370187430001906024479),(127,128653464494113),(128,1035928528602734689),(129,309521584070553915114050027549),(131,1040432129304018990),(138,581898014015761143380039688215),(143,1040432681274695794),(144,5234761759),(145,1040411784781496353),(149,68613440133636077340803186),(153,1040449723704696946),(159,15436283928),(160,12483526717),(162,170161290366645055612344402610657182367776),(164,777500097263769103972054827067),(165,117269494144196338226946082),(166,102265185058849),(167,1062978719373975691),(168,4746544415961059567271471036948512),(169,1042382087327481035551121268758),(170,8523206506205282558087),(171,981886985025355807),(172,83567246057496),(173,581898013425370781073156456587),(175,63774084003459423694667790),(177,95119165472814),(179,842266599142613106),(180,52174531574135881825906638357912756270),(181,571984519952754315043991060595),(188,319903810725231648836744523150687944007711),(190,63143096708310693415508530800075186236),(192,93468220284974),(193,4340896223887509523824684208226335),(200,7896044164967907459103),(209,8670879542385613070506),(211,127008761045127),(212,1040432130980995095),(213,71032915280008501645238386),(214,2454411749009051605876224420995094),(216,421967084667289578646179748031015021772834),(217,1058448728514576504),(218,62476170258210127769589112657001414690),(219,121510666362994),(220,10469367841),(221,102816619053134),(222,69823436044570761060499591),(223,1040451924875534483),(224,10470228001),(225,896319142465953906),(227,121508719665298),(230,102816485187731),(232,1035946122064060530),(233,69823362113463331872448627),(234,1035930730847658157),(241,7932937721842857205875),(242,71032730817071915745009831),(244,11879456814),(250,6899870500373311791134),(251,19647221500728248306376718),(253,777492843671939859775008243771),(255,1040432681274490926),(256,3772919418857566611633827307798542),(259,788217355763310625),(260,8560329682881566801966),(261,10470162465),(262,7140254997666629847310661516386326),(263,58490514769329641162957576696148795424),(264,29079742750146929419105613692732178458),(265,8671010166568499462258),(273,299610809168276970215374577686),(277,792727003308638254),(279,91819019944070),(280,94018043199622),(281,98416089710726),(282,124804368777350),(285,1072109273214080734491128037431),(286,8671010164367395594354),(287,64986219916900675764797586),(288,95117554827398),(289,99515601338502),(292,711649014735487009),(294,36573843362474465589395478),(295,10604216353),(296,194620672491619),(298,6863017558367844589683),(299,767611684168065468537604784168),(300,69521130658506892114133023),(303,716157013214765191),(310,8523413684433464967302),(311,8080642278820653785222),(312,8671010148424275583090),(316,29233222134314316329594321042099601097795785900042),(318,11584848044704326213661),(319,124255217016946),(320,96218408689806),(321,1058472919313989746),(322,11585374999400195514394),(324,62477407509958680832727770880264437814),(327,770202957992124550),(328,1058448727105191982),(330,111829918476949987696984103),(332,10994736874783114616842),(334,96218878566539),(335,1058472920723677298),(336,314451815297963419541781415623017202401311),(338,529884280459922632698105167897),(340,968390481808662663),(343,1062978719843835950),(344,10200817688),(345,1032479775902164654429017956383),(350,1040432131384664214),(352,819734300642762767),(353,1414190210337841178),(354,79172890517519),(355,833264898855452814),(357,124259511984242),(359,309521584070432314625576140826),(360,240186967199484584104573526038),(362,1058448728380383377),(365,130869429999517199419834399),(372,119852807954519),(373,128653329965117),(377,126458467721309),(386,71032915280023897827852402),(387,128653330194523),(392,103916131229846),(395,87421711687819),(398,299616248522722925113529073690),(399,1040432130579177617),(400,124258908258418),(404,100617462112370),(406,102816485367922),(407,127008760848519),(409,102816619585650),(411,102816350888050),(412,837769598330101906),(413,950359589014364275),(414,117651435413527),(416,986384536400289931),(417,1472732059369308232),(418,1040455772226904199),(419,71032915316054891789631602),(420,8670992152169519866010),(421,14315123814493300858897),(422,14942272545964605792262),(425,1035946121862733938),(429,115461137539186),(438,986376289995956359),(442,66195625441946408410243206),(448,517249969361716922252418954640481151582236),(449,124257364500594),(452,122105197422654854925770786),(454,14351832620417824284678),(455,129204361584779),(457,69823546725023105737212018),(460,103916265455784),(461,12416630936),(462,3449203),(469,127008761258150),(472,106393220434204796455190560),(485,106690950599804599530684447),(487,71031144072793262534402093),(492,9664659489),(496,1022419930287661190),(497,13872915380278011953208),(501,1072108970650359255324858507286),(502,581898317464849823625718743178),(505,156547503123621811077211596800599508926496),(506,37783211944481459865616416),(507,1805998431794724936),(512,67964488909673283996701188193312374818),(513,14228750536),(515,3579060206902842753046),(517,100617059385513),(518,93698614028647538784256022),(519,309521584070576445756839034909),(528,38386042735230309766337391595998986354),(529,986403780672577695),(532,114852565094406982325723196),(535,8671010166018608849031),(537,85768417288256),(538,1067482319941329108),(539,8154406737117355073650),(540,91269197053998),(541,127007620407462),(542,102265050841121),(543,71031328720404924974973062),(544,1058448728715903022),(547,102816485294234),(548,309521584070535900715809177632),(549,1062978720179241074),(550,127005338443918),(551,12175328513094859710474),(554,1062978720179503218),(556,11879686190),(557,539778431377657176889351405600),(560,824246153520488512),(561,824254950284402785),(568,788217356501590155),(571,124252666609715),(572,18136064199188913963876374),(581,127005874577472),(585,111833681639768119432634418),(589,19647221536763092773609498),(591,71946777681972486200700469567958466566),(593,1044962120431624238),(595,65893172468450491483480111),(596,37783211944482009621430304),(598,1945683688864546872),(600,55011954377971918168129566),(601,7505328435577908255056601729613842),(602,846853145309220564801958363154),(604,118211795902578),(606,120410819158130),(607,581898015048859899945064489075),(608,117112149532786),(609,120410953375858),(611,118211661160562),(612,120410684416114),(614,70730241085215083955568755),(616,309521584070576447957741568032),(619,71032952232041246404968562),(620,1040449725651321031),(625,129204361732262),(626,810728206537638002),(627,69521278376613707965841523),(629,124259109585010),(631,36574286156377732552253472),(633,6715137317566891393056),(634,824254399992012947),(635,8597025012095827361942),(637,3579439765654531617179110517549393493321203744),(642,119311441690777),(644,846779544954364018),(648,6936818041063652671602),(653,14942407690241203429452),(654,15052993577442018517068),(656,1058472918106128498),(674,8080462120541505069195),(681,1040449724912812182),(682,9664061473),(685,1884280),(690,15704768545),(695,986407080079573106),(698,542278793642921171429886263318),(699,66196547657538609962229900),(700,1040432131183132718),(706,15705333875),(707,118211795427475),(708,129208120270962),(709,70730536237639808068935794),(710,15436898419),(711,69822329095781459772366963),(712,1044962121572802695),(717,6936818031165765992494),(718,1058472920253874290),(719,711652310518538270),(721,126456119214177),(722,8043748798918967836787),(725,716158662817661048),(727,134155586650226),(728,134154512908402),(729,14362542169),(733,121510733349021),(737,1621353597059530792),(740,15436316700),(741,6899793937529641377825),(743,98968060395688),(747,8523382168583801094294),(753,842271545871089778),(755,1837526379173314600),(757,842273747646120104),(758,1040428282691068039),(759,1400686012351053880),(762,6899875013319594303622),(769,1819512530419695662),(771,124808731189362),(776,8523238036351483216022),(778,8523220017003560591474),(784,134705409843314),(785,986406529451376754),(786,26297162157928485549760538),(787,1017933926604423282),(788,124259042738290),(789,842273746773524594),(796,986406526230118514),(797,36272091640008665385730100),(798,8671010164365583343730),(799,788217356501598353),(800,842273747377578119),(806,849264650346164774728439889952),(812,11843201539279130345503),(813,14315123789751604543522),(814,1823976541990764550),(815,1841990940500246534),(816,2535600816705977789725482202652727),(818,3514655),(819,3547451),(820,309514329630138468605683499040),(821,124257230561394),(823,3481873),(824,8080642274973436698738),(828,14020088505352482938909),(830,3547417),(831,299607786041985620508739362830),(833,1058473471284658290),(834,828762947421626482),(835,98967590625448),(836,3383583),(839,8523233532200489115763),(840,12214599737),(841,3547423),(842,247603725700719154157431570448),(843,777500097263769101223275757627),(844,96218677125262),(845,126456051654710),(847,1058449279075868826),(848,6369444191570174390306302847287351),(850,986399382491603098),(852,9003029041347177382002),(853,3383599),(854,309520072249075010235386822685),(855,8523359623643334262918),(857,708172733762614003680923615263),(858,96768433111086),(859,990912325082046578),(860,13651153631026661179442),(862,160949132097927575430135726094),(864,3547447),(865,3383611),(866,3416379),(871,972895731106128019),(877,3547457),(878,98968060436625),(879,14228791441),(881,1012721393541430119660534218762),(882,10604183585),(883,1824012830304206920),(884,1837523629186318408),(885,16443408573),(886,11437499269896189689875),(887,3187019),(888,32342344752912628957028366),(890,3383631),(891,3481935),(892,1747451636638908488),(893,3187027),(895,711649014735487006),(897,3383639),(898,1040450275608019079),(900,4021867635813772754988),(902,1040455773166362759),(903,70729650663315482233585806),(905,6863013045421294633075),(907,1044962122311065775),(908,1035908187906162790),(910,15704203351),(912,6899902034917157068915),(913,1098981675721973874),(915,1040427732599824519),(916,80273610948728),(919,720663362091032723),(923,14942425704640249831496),(924,8634116675668878155891),(925,71031291804385585078034547),(926,1916975),(927,3579064710499651502097),(928,36574286205931623916429337),(930,10604478497),(931,810744151738220686),(932,8043744285425212391538),(933,544759813427198308464242081834),(934,15053106169082507141192),(937,842272098110136459),(940,37783211921946417352228890),(941,8080516178031825715357),(945,6863013050369298194547),(947,6899902032168378056819),(948,842272098311438490),(952,3383667),(953,702645114417717281),(954,15704997946),(957,986406525491798130),(961,13873000950870357991480),(962,14942074387581001416719),(964,6862837367098044964922),(965,12987489696182839287840),(969,98967590600871),(973,6899906540717217235110),(974,711652308370792478),(975,684627416971264024),(976,1017916332539568242),(980,14351814606019314769930),(982,129207314784426),(985,98968060436655),(988,8671014676764995158130),(993,7707625169460216035147098670899272),(994,69823804974937088873193587),(998,1010265462141132823407404638240),(1000,68312352552513623454531698),(1003,963203790936997240536834424849),(1004,2535548817784198423395765091368994),(1010,810742502201925747),(1011,846779546565165170),(1020,986391134678147211),(1021,1058472920589369458),(1023,842274297670320242),(1026,1098993770350174322),(1027,127558181560496),(1029,819735405792378934),(1031,837749804301860922),(1033,80273610948672),(1034,123615579794298910191771654),(1036,80273610948686),(1037,824246152782233734),(1040,1035948325248360595),(1042,80273610948704),(1043,3383607),(1045,123617277192009961460531234),(1047,824250002012627091),(1048,986406527370879090),(1049,990912328974418034),(1051,916177787583101432530488442964),(1053,98967590600828),(1054,15705260122),(1055,37480279472756309163900945),(1056,71032472544640484764606578),(1057,96218408689799),(1059,1666447868389384290),(1060,106390084357094681826557981),(1061,284745856294081232413839851546),(1062,1058449279075721355),(1064,134150553231474),(1065,986380138286637190),(1066,8338910223695174844530),(1067,11437526309087280939033),(1068,102815813828687),(1071,794823699591872109683300106262),(1073,1058472919582457970),(1080,6936818044912748806259),(1086,117660227149882),(1090,95668115750942),(1093,1099007517198532722),(1098,1017933924591100018),(1103,7785363769252576936051),(1105,80273610948722),(1124,8523413677836462268531),(1129,37783211994006760236449824),(1131,1445719259778662482),(1133,7852679246),(1140,990912325216264306),(1141,842273747041992818),(1145,98967590600800),(1146,126454441230369),(1156,1058473471284396146),(1158,846779546565034098),(1162,842273745229897842),(1163,1040449725516537879),(1165,963870386419859479),(1166,842259452384034894),(1168,8080637785666051260531),(1169,8523287577596651708530),(1173,19647258430245742634549270),(1174,94904919883651758474739738),(1175,11437373169657520209951),(1176,8080281956762583310425),(1179,19647110820264355939172366),(1180,3449209),(1182,70426459684953573556682784),(1183,1017931725836279922),(1185,26599578134303431016497166),(1186,3088737),(1188,36574286124865180886564896),(1190,29319845736435318991872026),(1193,2892091),(1196,36574286084320138245832736),(1197,7896107292887120011378),(1198,788217906391654539),(1199,1058472916428152946),(1204,1540347084392824919),(1205,71031291772857637833588850),(1207,1040450275608043655),(1208,990912328638914707),(1209,309512515282083774287235506190),(1210,1058448728514551943),(1211,10604380193),(1212,55315034689386229911437448),(1213,8523220017003292156018),(1214,968374535870169230),(1215,11437526296992653131814),(1218,11806479192865622130736),(1219,16443408569),(1220,124807925784691),(1222,10201563225),(1223,8671010163816297185394),(1228,19647258443769736931442730),(1229,309514328670813196232205615135),(1230,19647258394216945615552526),(1231,309521584070576447957808676896),(1232,12215058489),(1234,8634062633022300176498),(1235,788217906391629969),(1236,1917024),(1238,5866722219609308495918),(1239,126035128903319903525101618),(1240,1058466873409265803),(1241,3514721),(1245,309520072249192106574746091552),(1246,309521584070549411513952895005),(1247,542278794823679445675146977338),(1248,3383643),(1250,85767141990461),(1251,37781108803955435071840270),(1253,29319845686888028321480733),(1254,80273610948732),(1255,6862904954082770862138),(1256,57128423418805974448898184),(1257,11437373169657520111647),(1258,29319845722916825407553568),(1259,36574286156372784414244886),(1260,1040432681274515591),(1261,36574286084320138514333728),(1262,11843354666614263267366),(1268,26599578080272879938953242),(1270,16926990841650492131721238),(1274,117659958714422),(1276,3416445),(1278,720663361889706131),(1279,842261101920067731),(1282,129206173671594),(1283,986407080079843475),(1284,824241204979908742),(1297,12765664863547799822362),(1298,127006881996969),(1301,1044962120432017583),(1302,1040432130981970062),(1303,15436333086),(1304,15704768542),(1308,524335),(1309,1425472),(1310,19647110820264355939139598),(1311,31738066224962816346259490),(1313,1884224),(1315,981870487116439579),(1319,1058442130840871051),(1320,842274297670213779),(1321,1040450275608092807),(1322,15704899680),(1323,14631010397),(1324,8523368653936024666248),(1326,129206173802669),(1329,986375740105891990),(1330,968361341596418201),(1332,1053962723422060682),(1333,995399433578709153),(1334,842269349062525062),(1335,37783211921949166198521888),(1336,309520072027714081350872203293),(1337,8560329705972183711912),(1338,3039543),(1342,130307833036989),(1343,102816753819802),(1345,981886983818403975),(1346,102266795671609),(1349,86869271273502),(1350,118761685377159),(1352,986375739971518528),(1354,571996609764109550677930729494),(1356,986400482137440410),(1357,83567246254135),(1359,10201727009),(1362,14020088512500852293692),(1363,83568118669367),(1365,1040450275608289415),(1366,129207784136843),(1367,129207784038539),(1368,85767141957691),(1369,47755447819081320650424334),(1371,1058448728581857422),(1372,819742001720664094),(1374,309519768837001462063827255318),(1375,990912328639144083),(1379,1058472370967634059),(1380,66528306159694),(1381,1396207697464320022),(1384,1035946125889290374),(1395,8080525187430506422427),(1396,1917052),(1400,15385102504420222361626),(1401,765697708895248445),(1404,118211594494102),(1405,15704752156),(1413,16926990841650492131688462),(1414,11806479192865420607517),(1418,134702725243050),(1421,103366643761299),(1430,11806479192865622130720),(1434,29319698112917294823981078),(1435,8523368657782637453447),(1436,127008761045161),(1437,127008761110697),(1438,12987052816778052313120),(1440,11806479192865622065184),(1442,119861063278730),(1443,711647914283884559),(1444,10551929453568162258970),(1445,1058466873409249419),(1446,120960977551507),(1451,4612122915974116999197),(1456,1711502556964552764),(1461,12987052816778924843040),(1462,64986515114354248252702858),(1464,96768432914478),(1466,36573843362462369485094944),(1473,10551893412126692392977),(1476,10603839521),(1477,129207784661197),(1479,549957784193497929607120731413282958934050),(1481,118211594018951),(1483,53199119357155448965939336),(1487,96218677100583),(1488,972895731106177177),(1489,1040449725516931207),(1490,1666456664415027250),(1492,11806461196059701379097),(1494,8486340029207381065789),(1496,127008761372873),(1497,66499000698551131796357178),(1500,10551929453568162258958),(1507,11806713413031996907552),(1509,12987052816778589241376),(1510,19647258443765338347929626),(1514,963220717485135060304172531784),(1518,309521584070535900715876286496),(1519,1040432681274703918),(1520,824246703410593939),(1525,824246703410585742),(1526,116009685147786),(1527,68613440138143526198296711),(1530,98416425255046),(1532,8633913992245169840270),(1535,15704965174),(1537,12214255663),(1542,10551803340134145040398),(1545,788217906391621777),(1546,4612122915974116933661),(1548,1040432681274695830),(1549,15436529718),(1551,788210208669253766),(1557,129204025663563),(1558,11437499272096421175334),(1562,127008760782983),(1567,96718677547955175890878481),(1576,87421443252359),(1577,837756402579128347),(1579,129207784399021),(1580,96768768655499),(1581,26296202859679909463449614),(1582,86865713946639),(1585,5387070839943407607833),(1586,986391134678106271),(1587,788217906391597191),(1588,788217906391621767),(1589,1058442681200550027),(1591,1058449279075737739),(1592,846779546095444138),(1597,842260551761551502),(1598,815247750492995727),(1600,36574286124867380446691360),(1602,1040455773099180166),(1605,102816753819818),(1607,968374537145409671),(1614,968361891486474387),(1618,968370137823658119),(1621,7932924197847889428614),(1623,12986944725439192760337),(1624,8486470650642897944723),(1625,7932924197847889485967),(1628,648584323549241423),(1630,36574286124867380379582496),(1631,8670987648018593210506),(1640,6457072074813548388382),(1641,96768768532615),(1642,1040432681274704047),(1644,810745251451093022),(1645,129207784300717),(1647,129758144512139),(1648,14295900304),(1649,1053944579802652841),(1651,1058472916629209118),(1652,10603585566),(1654,824246153520504977),(1655,119857371389982),(1662,115459191160925),(1665,65288746582760457151651976),(1666,819741997224288271),(1667,977391082450165909),(1668,837756402579759239),(1669,37783211921949165929889821),(1671,79173159493713),(1674,8670956114573656211590),(1678,2398346971400487747601),(1679,391225626700282513499506343966),(1680,824246703410618515),(1685,720663362090942603),(1687,824246703410593945),(1688,129207784300683),(1693,1058449279075877039),(1694,8043492070650799120522),(1695,6494042135150621548688),(1697,711653962940539014),(1702,124806650757288),(1710,1058466323049701515),(1717,1044962121572728967),(1722,1040432681274720431),(1725,8080516174183870578843),(1726,1040418382992457758),(1727,8523364137141049614495),(1728,11437499272096421175318),(1729,8375664084311025746090),(1732,98967590600782),(1738,7674624745370176069774),(1742,1040455772025577647),(1747,129207784317098),(1748,777516413555760094553181634604),(1749,11879653422),(1751,786479),(1752,86867861430287),(1757,93469830922286),(1758,10551749296938616569873),(1759,824242854582894678),(1760,66497856869815823421882521),(1762,792351447361022617420919349280),(1764,819738700904136727),(1766,1917048),(1768,11806461178467179749408),(1770,1058448727910498350),(1773,1916992),(1775,983087),(1781,65977207889937),(1782,10588994101595125514272),(1783,13651113095329869389874),(1785,12214452281),(1786,1425487),(1787,12987210468604741607456),(1789,10551758312384275669018),(1791,96722736381093845670412320),(1793,96768164479022),(1795,12987070831177367224352),(1797,1425515),(1803,968358042658750528),(1805,842268248410013742),(1806,8670811983992618975386),(1811,1884207),(1813,1884334),(1814,102264782405665),(1815,1917102),(1816,842268247806033966),(1817,128653061644312),(1818,15704719384),(1821,10551758312384275669014),(1822,1040432130646196270),(1829,828762946549137542),(1834,12482723887),(1835,299610809352780439751368302624),(1836,160950341171321142648986877966),(1838,981870485908709403),(1840,15436562490),(1843,11843201539279130247199),(1844,215421213946507966182341214239),(1845,981871590655615111),(1847,986391133134307406),(1852,986374640459890766),(1856,842259452384034912),(1857,702640713217089569),(1858,4340886303139153842114720598065181),(1859,113643491624268673533354039),(1862,100060793151545),(1863,37783396411919996394274845),(1866,10604445729),(1868,66497783078335928956305556),(1869,32947139713105627036581922),(1870,127005338452137),(1874,837753100084912186),(1875,83569393999950),(1877,83571206004825),(1878,85769960824925),(1879,85768417288270),(1881,93469629595694),(1884,1058470170803527819),(1885,968390482211307670),(1887,8523224525001234464906),(1888,824246703410520199),(1889,986388934446801043),(1893,8486484144393913065499),(1894,842273747645841542),(1896,1884256),(1897,1884284),(1908,1917158),(1909,968376736571383955),(1916,65289853400914029070958728),(1917,86871284777103),(1922,842260551761551505),(1923,129205167022126),(1926,842273747780182166),(1927,6936818045460759527558),(1929,100066161795102),(1934,945838393240854617),(1935,102814740209757),(1936,16443449524),(1938,1058470171944280203),(1941,96718677800160054364004384),(1944,119853277749326),(1945,824246153520562329),(1948,15436824666),(1950,824246153520488583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78624a85610af9 0x1f46ca85770dbd 0x26cc10741e7843e 0x16c0be8b4b0eda) (w 0x1144282405b8156 0x3ec02181650d4a 0xaf4139883a8157 0x243c1e181050d2a)) (q (w 0xf941f583cf1072 0xdf41188b2d07d2 0x210c63584e305de 0xb5c187826719aa) (w 0x15fa07dc6db015a 0x1a246df871b1d4a 0x1f240ef80771696 0x12642a88563020a))) (q (q (w 0x1e04150816b0116 0x596446887b03ae 0x227c49c8f1d0c91 0x28f41f481050daa) (w 0x145c503887c82fb 0x41444f8bb283f3 0x5043af855107d6 0x7e45ee86491902)) (q (w 0x31ac177823106fa 0x594187884319aa 0x11c133888f0c5e 0x21ec44688810c02) (w 0x37120b2c0130a72 0xf24344899d0da2 0x1e5c16289251706 0x26342bf41f99196)))) (q (q (q (w 0x1a2406c871b025a 0x1e646878b8300ee 0x1de08288cd11fa 0x76c59e80730e99) (w 0x26cc2be87790f1e 0x122404a808b0d12 0x2d044ce86d10db2 0x39c1a441fd8792)) (q (w 0xc460f8a2d01c6 0x1c5c515814f0106 0xbe4307860b133a 0x7e403b83c91a7e) (w 0x75c133816b020a 0x1cac00e865c80ef 0x18641d1825105ce 0x53e2a584a50c3a))) (q (q (w 0x1dc44fc8aa50aa2 0x5b40bd81770d56 0x22468e86d10da6 0x236c46683c9187e) (w 0x205c465878705fe 0x1dc0238601011a 0x4c2e685a103ae 0x3243dd407782ca)) (q (w 0x75c47d817903a6 0x153c2ee88c88113 0x5b415e889f0fca 0x28f449b817d020a) (w 0x145c50340c984ce 0xf0c51f81b507c6 0x6a41d24179878a 0x1b4434486c303be))))) (q (q (q (q (w 0x5e4064417d87ca 0x233447e8839167a 0xa5c044817d0792 0xbbc118808306fa) (w 0x1c943af8cd518d6 0xc3c42184e30502 0x4c2d0826701f6 0x53a044c07702ca)) (q (w 0x26740b6817b02ee 0x1aac34485cd03ba 0x3261f386d10ee2 0x17407dc251106d) (w 0x764039872d0e02 0x32404982e30752 0x26cc32985510abe 0x1b0c381877113f2))) (q (q (w 0xf9c36886d30db2 0x1761e485cd0a72 0x194432980f11d35 0x1a2c34489f90da2) (w 0x362405589788127 0x46402d80d903ce 0x197418f821f0022 0x2ea41c4837d0f56)) (q (w 0x11c0eb80f1165a 0xbe41e488171182 0xc6474d405b820a 0x27e41d286510ca6) (w 0x16c36886d30d86 0x5b40bd817718a6 0xb6404981dd03be 0x17417e82fb05be)))) (q (q (q (w 0x22fc46d88cd0792 0x180446088171196 0x59403b8089008e 0x4c2e685a103ae) (w 0x124422289be80b7 0x1bd44d984050afa 0x1b4436c87050a26 0x1de51e83e9020a)) (q (w 0x28fc2be89450c8d 0x252429583cd0fb2 0x170c39b87348113 0x2242778a6f0157) (w 0x14ac03b83010606 0x18bc4a481910a2e 0x220c00985a1111e 0x2a1442d888d101a))) (q (q (w 0x220443d84990116 0x197203bc05b0f02 0xadc03c40c9822e 0xe9405781e10cda) (w 0x1b0c33789b30f52 0x1b4436b86d902f6 0xf245a08201133a 0x249418d849903ee)) (q (w 0x20d44398797058a 0x11b42be407983ae 0x19bc4d986e9015e 0x1b64295852700e6) (w 0xfa441f81170dae 0x343c1c28937147a 0x21d441c890f0f32 0x1b8c39580fa815f)))))) (q (q (q (q (q (w 0x1ba437382370dfa 0x157c2ca870907ee 0x19440f08b3d02f6 0x27e44d981dd154a) (w 0x1b4c36c86890ee2 0xf243178b410da2 0x7640fe40af815e 0x2bc1608b47059e)) (q (w 0x32203cc1d700f2 0x1b0c02b80af82ee 0xb3c55e83c90c06 0x37cc46686d10636) (w 0x205c465802110c2 0x4c29c85a100f2 0x19943d487d680f3 0x5a41bf86cb0cb6))) (q (q (w 0x1a9a064c3030602 0x45c0a7c2990cba 0x32455e899b02cb 0xc04100817b02ee) (w 0x1e5c16289250636 0x75c485883510e6 0x2e3c53a82568193 0x13144e641798d46)) (q (w 0x1cfc28b87050a1e 0x5e432e804f02f6 0x3640828113022e 0xc041818c5b1616) (w 0x243c3cc831b070a 0x5f62d088751072 0x13142dd8b4b1015 0x144c382850f0822)))) (q (q (q (w 0x27d41c58bdc8353 0x4143e381a90306 0xc0c0498b83181a 0x202402f877f0602) (w 0xf2402d85cd0026 0x5e20c1c62f00ee 0x10ac11482b50e6e 0x2f74537859304f6)) (q (w 0xc6c1c284ef1336 0x5f41e4862f0306 0x1e406480130b42 0x5f62e6805b00ee) (w 0xe1416781d91579 0x75c0be82c1168e 0x16c03b80790192 0x5ec057417d8b9a))) (q (q (w 0x23341678abd0c06 0x5f440b88611be6 0x17342d080790192 0xe0203cc07700b6) (w 0x1b4c26e842b13f2 0x2f7453784ef015f 0x18bc18d8f2b138e 0x219c348808b0792)) (q (w 0x23ec45f878d11fa 0xbfc02e408b91e2 0x205c3c388db119a 0x22c03c86011182) (w 0x4c29c85a100ee 0x1bec07d405d80b6 0x149c37386f90e56 0x26cc32481e1167a))))) (q (q (q (q (w 0x1b6427c87711272 0xfa40c886d10daa 0x220c00985390b42 0x2234317888110f6) (w 0x203c36f80c080ef 0x13c2eb84c5096e 0x5041e9821f0002 0x5b4447880d0a72)) (q (w 0x14ac13d80aa80f3 0x18bc5ee8a6f09de 0x2ae3a6857c8117 0x77404884890cbe) (w 0x42c59e87a500f2 0x1c7c0828113022e 0x191c49c89d70d1a 0x11c34a827b04ea))) (q (q (w 0xbe44068883015a 0x180444783d1079a 0x18bc03b81910116 0x216c5428881111e) (w 0x1684441887b111a 0x17402d80130b9a 0x125c204849080ef 0x1cac32e8737012a)) (q (w 0x1294222861f04a2 0x17342a8854b0a9a 0xae424b870880f3 0x194c059857d09be) (w 0xe940f0807913aa 0x1bd43b889f91366 0x5b40bd81770d86 0x212c36886d30db2)))) (q (q (q (w 0xf2418d85cd1682 0xafc03c86548167 0x1a5437b839d0eca 0xdfc36486c70d86) (w 0xc6c2e6827702d2 0x5dc0bd816d0792 0x2af415a816480f3 0x5ec0bb80791336)) (q (w 0x1e6059831b0b9a 0x1c042af82510965 0x44c32f857d0e5a 0x2d2404880950912) (w 0x26cc1ce81dd03b6 0xa1436586c70cca 0x242c2e6853900f2 0x21cc18d8925106a))) (q (q (w 0x3ea03cc8cb0c02 0xfdc28f872b0dfa 0x2cf42af82890e6e 0x24e44d98aa503c2) (w 0x1b5436c877113f2 0x18bc43486d10da6 0x122403980aa8183 0xa245b540ab812a)) (q (w 0x4140d480d913ea 0x5c43e380ab03be 0x26cc49c83a9167a 0x1db43b586930cce) (w 0xafc15a86510ede 0x2d0459682770d2a 0xf2431780c101e2 0x21a4404805f10ea))))))) (q (q (q (q (q (q (w 0x17e2e685390b42 0x3065a583ed0d49 0x5b449b80c71259 0x1f8c2a985bb0182) (w 0x9f4129810501b2 0x1b0c4bf8d81125e 0xc6c1f486d1104e 0x15446e040c7870a)) (q (w 0x12240f3857d1076 0x302064c21f0106 0x41428984110b76 0x145c75580c91616) (w 0x1d5459e81b507c6 0x30b435f88271366 0x1a54139827b04ea 0x16841e083c50786))) (q (q (w 0x20e41c2831b015a 0x5c43f1816d121e 0xad432e81788183 0x36041d2801d04ea) (w 0x1b4441386c312fe 0x5ec0bb80c11ba2 0xe1418d85cd0b42 0x53a060c90f1072)) (q (w 0x1b140ee892d0122 0x30b435f86bb0cca 0x44c08b869504ea 0xc744f683c50786) (w 0x20e448780c70182 0x11c18780ad0b9a 0x1d32048c3850636 0x45c29585930cbe)))) (q (q (q (w 0x29bc0bd81770452 0x266c55e8bdd09de 0x3061e4862f059e 0x17c18d83850122) (w 0x2b403b80790c02 0x1684009805b00ba 0x14ac2b080d680bf 0x29bc0bd81170d72)) (q (w 0xb3c55e877117ba 0x2334368831b0792 0x844308df311b6 0x1e402f88c1102e) (w 0x17403b80ad0b42 0x2ba02ec01300b6 0x2f742778a6f02e2 0xf2431782cf1e56))) (q (q (w 0x23ec47e88670d22 0x16c03b805d11e2 0x1eaa02dc0130a72 0xe4412a8e4b0ec6) (w 0x26c06c405d86fa 0x37d202fc8cb0a3e 0x64442d407784e2 0x16c009829f00ee)) (q (w 0x4640af859c80f3 0x16240b6838d0c4e 0x1de02d80768123 0x1a244d980ab1691) (w 0x2d044ce86d10db2 0x100204dc3c9080e 0x9dc1bf851d0c76 0x1b4438d83e503c2))))) (q (q (q (q (w 0x1464345868913f2 0x1c0438184b4815b 0x2ac039871b015f 0x2d2404a848f02ee) (w 0x26c16880ad03be 0x20d443989250792 0x45411184071216 0x14e414f80d900ee)) (q (w 0x1de03c805b0026 0x123c0bb8073015d 0x19fc49586d1012a 0x219c34881151e56) (w 0xf24300804704e2 0x14e414f88fd01b2 0x208c03c805b0026 0x2f3203bc07711f6))) (q (q (w 0xf9c171885f02da 0x24423c4079933a 0x1e416f82d90296 0x9c77c840280f3) (w 0x206413582830756 0x27543e785511696 0x162444a87fb182a 0x52c0488e588137)) (q (w 0x1e4082809b05be 0xdf41c8838b0f56 0x232c466851f0792 0x7a03cc8c1102e) (w 0x129421384650686 0x222c3258bcb16d6 0x18dc38189391366 0x1b4436a86d90c5a)))) (q (q (q (w 0xf242d08b2d13b6 0x9c4023401f8a3e 0x7c6f980790137 0x2e2c14f88cd01b2) (w 0x21ec46085890026 0x16c03b88bf1196 0x267c72b887480b7 0x46c0a940778a3e)) (q (w 0x1d3c360840c80f3 0x16f430d810504a6 0x2ec420885830a26 0x1f2c2dd85c50a66) (w 0x2044453862f0032 0x21dc42e831b1136 0x1eb41548812815b 0x1d2c3e582971696))) (q (q (w 0x12dc453862f0032 0x4c0568b4d0a8e 0xc6c452889b1022 0x2cd200cc87710ba) (w 0x46c2ba816d010e 0x2ec00c80d90a3e 0x75c51c80db10ba 0x224c44c88a50026)) (q (w 0x1314409401980b6 0x141470b81bd0a1e 0x147c08d81ac810f 0x217405d808701b2) (w 0x114422b8a3901b6 0x229400981d70032 0x6602d88931132 0x122437c809113d1)))))) (q (q (q (q (q (w 0x2f2c0f0855f090e 0x45420383cb16d6 0x147c51c80db10ba 0x6414f88a701b2) (w 0x21dc44d88110026 0x16c4498899114a 0x12f44af80ca8033 0x37d202dc5890c4e)) (q (w 0x3c4bb8e9503a6 0x21e00c81d71712 0xad40bc846b0a35 0x2a941d286510c92) (w 0xf24317898504f6 0x1b443aa824f07c6 0x1aec41386c513f2 0x1a4418d892f0c02))) (q (q (w 0x16845c4808700ea 0x1b940a680d90b9a 0x8144788823001e 0x922043c01903ae) (w 0x180420a80471e4a 0x150c22a84350d06 0x16ec2b3859d0992 0x2e5a048c5890e8a)) (q (w 0x340c29088f30dba 0x162461a803d063e 0x1b7c20a8a58815b 0x2e2c056805b0806) (w 0x209401e85890426 0x2e240488b4b0d6e 0x1d1474a81f30026 0x3c10281d712ee)))) (q (q (q (w 0x83201ec0870032 0x1d943b687031366 0xc3c30985e90c9e 0x46c0918a3b031a) (w 0x1714250848b00ea 0x15442dd88a70c5e 0x226428f81d712ee 0x21e449800f01b2)) (q (w 0x73c073804313a1 0x3d42a584bf1d32 0x3c0f98123031a 0x21c44c89771d2a) (w 0xf445281d70e8a 0x48a021c0130032 0x21e2b3859d0992 0x4c04386b70245))) (q (q (w 0x6444c81d70e8a 0x11a00cc043007a 0x142c44f403d9b3a 0x21e3878a2c8087) (w 0x2cf42af82bf0e11 0x2d04552865103c2 0x1d7436d89f91366 0x18bc1e4875f0eae)) (q (w 0x1edc09680d88123 0xdf41c8851f1832 0x17e404886470c8a 0x18bc2c287170b82) (w 0x35d418a89ae8123 0x1124322837d0eae 0x18bc04888c700be 0x99c2e08ae90792))))) (q (q (q (q (w 0x1dd46e685850e2e 0x2ba2048c73d008e 0x2ffc18d83850182 0x37344d487750122) (w 0x640eb85650032 0x1ba429387cc8123 0x376a056c1e1167a 0x392a048c0190122)) (q (w 0x3732057c26704aa 0x643ba40bb8032 0x2c1848c588183 0x338c1ad813309ca) (w 0x1cf4023811f04ce 0x4c2618ba30032 0x1ec02340c78122 0x28ac4b4869680f7))) (q (q (w 0x12b45b585c10aa2 0x18b436187031366 0x276c36886d90db6 0xdf457483c9165a) (w 0x147c39e8047023e 0x30404880190026 0x26a405d80c701b2 0x640eb85650032)) (q (w 0x32608b81de818f 0x2052039c0ab00e6 0x24ac0ee81170226 0x240c41680ad00e6) (w 0xf241c285f9167a 0x1b644d986d10d12 0x174c24d40739e56 0x1f3c6298eaf0cf2)))) (q (q (q (w 0x2e7c1b440ab83ae 0x2694082883100ce 0x24aa056c6230c72 0x2b40b68e79122e) (w 0x27e403988c70156 0x3cac36886d3104e 0x130c1c28ae90792 0x54457440738072)) (q (w 0x75c060807301b2 0x2ec04880190026 0x26a400c8e2f018e 0x640eb85650032) (w 0x4c00c8dda8027 0x1ce0b682ce8027 0x402048c0131cc1 0x1a6c01040ab83c6))) (q (q (w 0x147c36d80d90156 0x29bc4cf876f070a 0x18bc7138047154a 0x398476983c90ab6) (w 0x147c02e8bdc815b 0x118c05580d904b2 0xf2471380471da2 0x22a02ece611da6)) (q (w 0x20a443680b3070a 0x22e1e485fd11fe 0xc6c2d4882712fd 0x231443084f30da2) (w 0x3c9402e808b0042 0x18bc1e480ad05e6 0x3b4c2ad8ed1008e 0x4c2c68e611c4e)))))))) (q (q (q (q (q (q (q (w 0x3b4a02ec0131dd2 0x4c521408b8026 0x1f0a02ec05d0157 0x2ce2be857b084a) (w 0x40205dc46306f1 0x4a43d540c18276 0x31e1be83910176 0x323c1bc8329058d)) (q (w 0xb1a065c13b04ca 0xdea078c0bb08c6 0x3c623180f10652 0x11a07ac77b0195) (w 0x1654328409f813e 0x30405d40fb8b2e 0xe1434d8df28177 0x48e0b6885e8183))) (q (q (w 0x173c4b983970f5d 0x138c1be834f0106 0x118c05d80cb191e 0x1b4c01040bb8202) (w 0x55c1e480bb0566 0x156c05f805d1dd2 0x24479c817f129a 0x2ee045801305e6)) (q (w 0x218407980c70201 0x2ec06c8e570a3e 0x156c1e482f3129a 0x3ce40bf808b02ae) (w 0x4c76880910026 0x2f2c37d834a8177 0x18dc38189b301a6 0x276c2d386d10db2)))) (q (q (q (w 0x31c3c38b75165a 0x36412c88c51182 0x118c498884301ea 0x3b4429c83c90202) (w 0x16c42a88b60818f 0xd9c0b683151066 0x276a07ac4c31256 0x342428b85bb03f6)) (q (w 0x18e42b78af915a2 0x130c01c80f5020a 0x1b0c41383c903ae 0x2cb436989f90da2) (w 0x147c091892a8073 0x2cb401c80d9022a 0xf2476880c70182 0x24404580bb0ab6))) (q (q (w 0x4c715801300ba 0xe605580131dd2 0xe410280131da1 0x14fc61586548073) (w 0x4c01c8a4280bb 0xe604a80c88027 0x1f0a045c26b1ad5 0x12dc26c40918ae6)) (q (w 0x256282850f0a26 0x2ae705804b14a9 0x100a025c04b11ed 0x2ee2c4805b1716) (w 0x172063c51f0289 0x2eb476583a9052e 0x319a02ec8e7110e 0x115c49040c9826e))))) (q (q (q (q (w 0x103a07ac0090336 0x149c05941158a3e 0x3a9c553845a8167 0x131436741239196) (w 0x12945d28aac8253 0x1bfc22b85470a9a 0x30d40f741298252 0x3cc45b54133865e)) (q (w 0x25bc09441459196 0x4441c380688253 0x1a63de8925119a 0x18bc61682950c8d) (w 0xaac02341118636 0x53e13280468297 0x11a0a8c269008d 0x294023415384b6))) (q (q (w 0x2a616b80a8814b 0x11a0abc2a7008d 0x28c023415f84ce 0x28605080468147) (w 0x11a0b2c2ed008d 0x293c023417184ba 0x5e616b8a7282ef 0x11a0bdca25008d)) (q (w 0x307c023417d97de 0x60e390804682ff 0x11a0c6c2d704d9 0x31c4023419198d2) (w 0x6b666c80468353 0x11a0daccbf008d 0x338c02341bd99b6 0x75e62c8046839f)))) (q (q (q (w 0x11a0ecc699008d 0x31f402341e199a6 0x7de6bf804683cf 0x11a0fcc841008d) (w 0x2ce402341fb9b06 0x8066bd804683fb 0x11a101c2d71961 0x19c402342058816)) (q (w 0x83e1c78046841b 0x11a109cd31008d 0x17d402342238a8a 0x8b628880468453) (w 0x11a11bc70d008d 0x2cdc02342498bda 0x9562c88046849f 0x11a12ccb6d008d))) (q (q (w 0x1d1c023425b934e 0x99634f804684bb 0x11a133c753008d 0x34ec0234269853a) (w 0x9c674e804684db 0x11a139c7f9008d 0x2adc023427595ce 0x9f66ba804684ef)) (q (w 0x11a140c79b008d 0x334402341f583ea 0xa263d980468507 0x11a145c2d70841) (w 0x304c023428d8f8a 0xa564b580468527 0x11a001c003008d 0x25ec023429992ba)))))) (q (q (q (q (q (w 0xa7670e80468537 0x11a150c641008d 0x25d402341a7834e 0xaa66528046854f) (w 0x11a038c071008d 0x21402341b38366 0x8e0118046810b 0x11a11dc23b008d)) (q (w 0x138c023411f823e 0xace23180468557 0x11a15aca6d008d 0x8fc02342b788e2) (w 0xae63508046847f 0x11a108c211008d 0x13402341d583aa 0x14e0298046809b))) (q (q (w 0x11a0aac155008d 0x18c02342bb8e4e 0x2de05b804680c7 0x11a103c207008d) (w 0xb5c44242bf97f2 0x68e0d18046858b 0x11a166c3eb008d 0x113402341e583ca)) (q (w 0x4ae095804685a3 0x11a171c2d709e9 0x18fc02342e78c2a 0x15602a804685db) (w 0x11a163c2c7008d 0x319c02342ef9086 0xaf615e804685e3 0x11a17ac2d709ad)))) (q (q (q (w 0xb5c05540c98192 0x5ae0b580468157 0x11a043c087008d 0x3c402342d79a7e) (w 0x2be057804681e3 0x11a0e9c1d3008d 0xd0402341e383c6 0x11e065804685ef)) (q (w 0x218a065c00f01b1 0x19622b80f500ca 0x32a184c013145d 0x1fd46778a6f0cc2) (w 0x5fa185c8030792 0x3a0c397830d840e 0x8540ac82930322 0x7406b415983e6))) (q (q (w 0x1ae42b0852b1052 0x2af40888c2d00ae 0xc6c05682cf0892 0x1dc43618827070a) (w 0x3ec36a89390da2 0xf2479586d313f2 0x18e409888a28223 0x4dc1d841318552)) (q (w 0x6240cb8eaf1146 0xaa2187c4c30262 0x1c2445182c302da 0x119c293852b03a2) (w 0x19a470386550f56 0xc3c45e8f31017e 0x2d5a05fc3c90b9a 0x65c3ed87191262))))) (q (q (q (q (w 0x1e42098c1310312 0x15f402e8499008a 0x2fc2fe813105e6 0x169c24388c480bb) (w 0x109c37c86fb01a6 0x3a1c07985610abe 0x36428f8b6b1796 0x26cc07d811100ba)) (q (w 0x1c0c4e089f91272 0x1b4c36a86d90d86 0x3b4c79583c90da2 0x39841c2836300a6) (w 0x3b4471383091486 0x389c029815880bb 0xd8c184805d1486 0x2fe397820a80bb))) (q (q (w 0x7cc0c88293104a 0x156c02e8ed081a7 0x15408e881280bb 0x273c17640558322) (w 0x10f410b81910f02 0x7cc44088771c5a 0x47610e82928223 0x152098c65907c9)) (q (w 0x74615b80558432 0x380c14b82f91331 0x2a2c18542179d66 0x154409442939002) (w 0x29bc28b859f0ee2 0x3cac1e484490da2 0x2ae44018a8b0526 0xc6c3f683631002)))) (q (q (q (w 0x112440141298fee 0x362161c51f0527 0x200455c82c30252 0x4a63fb87ed06c6) (w 0xf24324823b0ebd 0x147c0f488031516 0x1fdc09480cb12ee 0x1fb41b188011572)) (q (w 0x95c11c8da88197 0x4a632e86a30d4e 0x17400c80cb0fd5 0x29940c889ce8197) (w 0x126443d42398432 0x1e0411c8ea51292 0x2a144468881008a 0xbb43c4423986c6))) (q (q (w 0x155c43f818910f6 0x36443e8cbd1292 0x2a1444688810472 0x1ab43e4423986c6) (w 0x223c31782390282 0x22044468877150a 0x1546e4423986c6 0x225c36080f51b02)) (q (w 0x32f432485570ebe 0x229c06c862f0a3e 0x268202ac363009a 0x22941b1805503a2) (w 0x229c08a80d880ab 0x226402a87cb009a 0x32c11c805d114a 0x327403989cc809b))))))) (q (q (q (q (q (q (w 0x86415b8a650192 0xbdc0a5815a80ab 0x1ce0c489cd135a 0x14b408280b70f3d) (w 0xaa40398449157a 0x1541c281bf0312 0xc0c36081b080e7 0x1e2c41f87250602)) (q (w 0x3aac3cc890f1072 0x32431989488193 0xe142d08eab1a1e 0x1b644d9878a8193) (w 0x1cc0648f2b0297 0x1ae2039c0550636 0x1dc4235805701ae 0x29bc297810f0d86))) (q (q (w 0x112455e86d111a6 0x3cac31783c9059e 0x1ec441188f111fa 0xc6c022805500e6) (w 0x1cbc4e64045870a 0x1a410c82b70322 0x1561c2851f0892 0x23f479584fb0891)) (q (w 0xc6c02280d900aa 0x33c0944045870a 0x360402b8227003a 0x1b4441386c3185a) (w 0x1140a08dd1063a 0x1742d085cd070a 0x13406582390636 0x2c40a387ba808b)))) (q (q (q (w 0x20c24c82190f9a 0x85c3cb81eb0cbe 0xbe40f4816d019e 0x15c1428253003a) (w 0x19bc4d98c2d0572 0x1b6408288270d86 0x2af446586d10dae 0x20d418d8363165a)) (q (w 0x7649283c91216 0x6442d589fd0e51 0x7454d8219056e 0x15f40f48cb8803b) (w 0x209c36189b30572 0x2cb446586d10db2 0x15f44a9816880ab 0x4743cb8deb1396))) (q (q (w 0x249475680551536 0x23ec00e87e1078e 0x8e402680451216 0x226200ec0cb0b9a) (w 0x924147404580d6 0x2a7c0f480b904b6 0xa64022815901a6 0x4740e0404583e6)) (q (w 0x74022804d8416 0x28e400ec0cb00ba 0xe94170897e808b 0x1b441e488270d86) (w 0x18041b18021119a 0x21ec465801d0636 0x8600e8601008a 0x22fa022c55114dd))))) (q (q (q (q (w 0x743008b8900d6 0x18f4145401d8042 0x862c4802500da 0x2fb40f88165068d) (w 0xb2c0068015190a 0x7f4451863d12be 0x84c2c481bd034e 0xce429040558b12)) (q (w 0x17142648179048e 0x162402d80bb0b3a 0x15e00c8ce700aa 0x646738a3900a9) (w 0x91c260833880b7 0x170431681791116 0x147c1c28e870c92 0x64673802101b2))) (q (q (w 0x1742c484eb06c6 0xb741b24069803a 0x1d7c36d86c107d2 0x1624275831500d2) (w 0x7400c8ce700aa 0x32f2034c38500ba 0x1a4354862d1e62 0x15c01080d90b12)) (q (w 0x339c1b180550c02 0xe1402e801d0032 0x154300805b117e 0x17400e801919ce) (w 0x6467380551bbe 0x1922010c05d003a 0x1b0449c836508ee 0x36ba02bc7250e3e)))) (q (q (q (w 0x64673805500d6 0x6602e801d0042 0x2a2a00ec1110299 0x2fc54f40218026) (w 0x16e05081f3040e 0x7b40828acb057d 0x7cc00c805b03de 0x1a600c8dda80bb)) (q (w 0x28c2035c0190ee9 0x3ba2039c0190026 0x4741ec40b18032 0x17602e83851536) (w 0x16e205dc82b0bcd 0x30b41298dcd0f06 0x1b4436a88271272 0x642c280b1165a))) (q (q (w 0x2fc1c28dcc817f 0x1a400c8ae90032 0x4743d340bf80d6 0x1fb444c80170036) (w 0x6e00c8ae8802f 0x7b435d816d15e1 0xf24518805d00b6 0x2ac00e80170036)) (q (w 0x4c00c80bf03e6 0x1744242844e817f 0x1bbc29e853b00b2 0x119c5d086f9094a) (w 0x195428b85270a56 0x20f42ab8e070cd2 0xf2407d81270726 0x14b47198ea680b3)))))) (q (q (q (q (q (w 0x15440a440c99b9a 0x276c2bd883d0c5a 0x26cc02c80c901e6 0x1b6436189c113f2) (w 0xe1479586d10da6 0xf241b189a91b9a 0x1be42438bd480b3 0x2f2c252842709fa)) (q (w 0x1b0c4d984ad0d2e 0x158441e85970c5a 0x1b6c2a8864d0abe 0x3cc4ed86d10db2) (w 0x1c741c28f2b1cae 0x16406c89a91b9a 0x1ac00d83c900e6 0x2fc2d0801900d2))) (q (q (w 0x60410540598162 0x54411782971a56 0x5b415f80e30752 0x1aec0f681ef0d8a) (w 0x5c1e4805d00b6 0x2ac00d8a31003a 0x2c400c805903e6 0x3fc47a40178026)) (q (w 0x97c79e8a828033 0xc5c3ea401b826a 0x23a200eca9f104a 0x8fa02cc4c9086e) (w 0x139c09c882104de 0x78c09c871302be 0x11e052804680b7 0x41c05280a31411)))) (q (q (q (w 0x1a600b8c1a80bb 0x130c31c8ba304dd 0x2640f8406b8272 0x4d405280f080e7) (w 0x1ce0cd80728163 0xbc205fc82100b5 0xc5c40d40cb826a 0x85400e40d399da)) (q (w 0x35e15982ee803b 0x1f407480df0395 0x1a1c16482590506 0x74c70181d7072a) (w 0xacc0f48bdf0d6a 0x4c3f4831f1002 0x1fdc3f88601002e 0x38203ec0130612))) (q (q (w 0xa4a03ec07d0026 0x200403d87f70b3e 0x1fa43f6879d0fd6 0xc2430080170026) (w 0x1f600987f100fa 0x1fa4400829300f5 0x1fb43ce87eb002e 0x167c18486010026)) (q (w 0x1fc403e821f0fee 0x162c11b407d8026 0x3bec67381d70466 0x41c2bc816b035a) (w 0x1fa40af812d057a 0x2f1c40140df802e 0x1c940b586db05ae 0x37c06c8bcb01c2))))) (q (q (q (q (w 0x1fac40087f70932 0x1f43bb87f10fda 0x5c00987e902be 0x2cb440140df8612) (w 0x32ba074c7ed0fd6 0x1b644d987f70b3e 0x1fb406f879d01d2 0x4c03e87770fe2)) (q (w 0x1f600987f10c02 0x35e3fb80d70201 0x3641be812d03fd 0x103c2b1851f1a16) (w 0x200407088030042 0x1efc18487ed0fd6 0x5c00987e900fa 0x2d5a010c0130fee))) (q (q (w 0x1e743fb88030b3e 0x1f43df87ed0042 0x4c3f886010026 0x200406b89768043) (w 0x8400b80130fd2 0x25dc0e9807a80fb 0x4c3f48e9500fa 0x1804010800f002e)) (q (w 0x300a009c0130fe2 0x36c42e4021802e 0x2b4768407d802e 0xbb206bca571486) (w 0x4542e440df851e 0x39842ad8ed11da6 0x49405f8a6301b2 0x40441240e980d2)))) (q (q (q (w 0x64469085ab01e3 0x49405b82191e66 0x35e03480e901ae 0x3a61e4862f0549) (w 0x226447d88fd0f62 0x3a409f40fb9102 0x290c730855b1da6 0x2fe06b8069017e)) (q (w 0x290c76882f30159 0x2b67138013017e 0x81205fc017006d 0xa346a6854f0bba) (w 0x6fc0cb82bd113e 0xaac0bb881b025e 0x35e0af80130d1e 0x184074c15d073d))) (q (q (w 0x16c0fb82bd105e 0x161459d828d0272 0x4c05f815f01ae 0x5d41084061815a) (w 0x1f1c29683c70ab2 0x219c43988650f46 0x37c21c815f10b6 0x28408e81e90492)) (q (w 0x1f400980170172 0x10ec75d841880fb 0x2cec2ec861319c2 0x8140bd85c7072e) (w 0x15e444f800d0512 0x2bc40d812f057a 0x4c34782ab02ee 0x3a441740af82be))))))))) (q (q (q (q (q (q (q (q (w 0x7dc021850f057a 0x16fc146813900b6 0x57c05785851676 0x4c030807d017e) (w 0x16e0108043815a 0x49410e885303d5 0x23342078ea700be 0x4c3478e550c02)) (q (w 0x17e02180ad00b6 0x8740398ec31035 0x1cc6554061824a 0x377a039c139037e) (w 0x3dc03980fb00be 0x1a3c03080d30086 0x17e009805b015a 0x3abc4d882e31035))) (q (q (w 0x1b4c4fc8aa50aa2 0x23343c383c9187e 0x1cf4300887b1196 0x84009868f1472) (w 0x36bc056804300be 0xb644dd40218086 0x39747988ab10eb2 0x21ec46d88cd117a)) (q (w 0x840218a390c02 0x2b402d868f01a6 0x16e0218daf0026 0x1e1c1e482ff1375) (w 0x21ec46d88cd117a 0x840218a390c02 0x860218daf00b6 0x32c69082990619)))) (q (q (q (w 0x7cc009801700ea 0x10c02680128087 0x2a7a026c0210087 0x7cc1b68a911e66) (w 0x4c00b807508c2 0x17e51c804c80b7 0x624799801d0561 0x760d781f306da)) (q (w 0xac4760831718c5 0x206a039c1f3153e 0x5c01080750b1e 0x3ccc0c28e270026) (w 0x4c1718073024a 0x5c0108075009a 0x6e4010405f80be 0x402010c05f009a))) (q (q (w 0x389c2ad8ed10162 0x136009802100d2 0x34a02fcc5100c1 0x206a00dc0130036) (w 0x4e401080b7008e 0xdc00940478026 0x15d44d44061802e 0xe7c08281e7010e)) (q (w 0x57c04d805d039e 0x16cc02c80d9023e 0x18403581891e66 0x1a60098021009a) (w 0x7c408285751b5d 0xd14451806508ae 0x16245c586270806 0x3ccc2d9805901b2))))) (q (q (q (q (w 0x134030806b0312 0x1cf403480130042 0x89417b406580d2 0x17409a81251036) (w 0x4c010805900f6 0x2ab422b8a9880d3 0x26cc6fb88be80e7 0xe7c36c8601043a)) (q (w 0x4cc1be866b07ca 0x2e2c039881b1d7e 0x50402c85891676 0x36403280691472) (w 0x184026802100d6 0x194034873d0026 0x1dd202cc061009a 0x20f44d48ae901e6))) (q (q (w 0x1741be81250b66 0xb9c02380db0136 0x840268013023e 0x22fa023c06100b2) (w 0x180446587ab01f2 0x162439e40659472 0x2fac0c2881b186a 0xb8c0328f330432)) (q (w 0x1340098059008e 0x3ca023c0610042 0x2ba43ba81250192 0x1741be883d1352) (w 0x47c17380db0136 0x4c030804d0042 0x19651c805d80b2 0x25f42f987d10e91)))) (q (q (q (w 0x6ac59d8aaf19be 0x843428ebf0b12 0x7c06c40698026 0x22fc034837d047a) (w 0x21ec46588c1119a 0x17403286010e7a 0x1340108059008e 0x7402d401f80c2)) (q (w 0x1d400981f31d86 0x70200ec01f002e 0x4c00e820b00be 0x4e00b801f00ea) (w 0x1d4009801b0aa9 0x6e400f8043002e 0xe84009c01f0086 0x60c19d8a68802f))) (q (q (w 0x6e0098447077e 0x4a00ec3250025 0xcb4009401f8656 0x10e1ea80128043) (w 0x4a023c2a30025 0x3c1c009404d855a 0x16e2f1801280b3 0x4a02ec1a10025)) (q (w 0x64c009405f833e 0x1960ce801280c3 0x4a034c1990025 0x63c009406b876a) (w 0x1d60c3801280e7 0x4a03dc1950025 0xee4009407d8316 0x26e1de8012810f)))))) (q (q (q (q (q (w 0x4a056c3bb0025 0xccc00940af877e 0x1fe03f80128163 0x4a05bc1570025) (w 0xcc400940b9866e 0x3261d78012817f 0x4a065c3d70025 0x27fc00940d38766)) (q (w 0x37e528801281af 0x4a074c62b0025 0x213400940f3962a 0x3ee0be801281f3) (w 0x4a07fcabf0025 0x2c6c009410182ce 0x43e0c18012820f 0x4a088c1a90025))) (q (q (w 0x6d4009411598f6 0x4963918012823b 0x4a094cdd50025 0x29fc00941339c36) (w 0x5066458012827f 0x4a0a3c7a10025 0x357400941498bd6 0x55e3f38012829b)) (q (w 0x4a0acc7ff0025 0x2b1c009415b900a 0x596308801282bb 0x4a0b3c1f90025) (w 0x804009416983f6 0x5d642c801282d7 0x4a000c0170001 0x5c06a41779cde)))) (q (q (q (w 0x5e6718801281ab 0x4a0bec2d50025 0x80c00941839d02 0x61e7758012830b) (w 0x4a0c4cf050025 0x3c3c009418b8b96 0x64648e8012831f 0x4a0c9c59b0025)) (q (w 0x8a4009419587c2 0x6661168012832f 0x4a0cdc7690025 0x23ac009419d9d72) (w 0x6864388012833f 0x4a0d4c2650025 0x99c00941ab8882 0x6be3ad8012835b))) (q (q (w 0x4a0d8c2af0025 0x243400941b584da 0x73e6ff80128397 0x4a0e8c73b0025) (w 0x108c00941d398de 0x6ee0dd801283af 0x4a0f1c2730025 0x9dc00941e784ea)) (q (w 0x7de140801283df 0x4a0fcc7670025 0x315c00941fb9e3e 0x806786801283ff) (w 0x4a101c9150025 0x7d400941c38386 0x81e491801283eb 0x4a105c93f0025))))) (q (q (q (q (w 0x13dc009421192b6 0x85e14a8012842b 0x4a001c0030025 0xa84009421d853a) (w 0x8961538012843f 0x4a068c0d10025 0x6cc009407180e2 0x89e1c180128367)) (q (w 0x4a042c0850025 0x8c0094229888e 0x8b663280128047 0x4a117c3750025) (w 0x7540094233856a 0x3be077801283ab 0x4a031c0630025 0x794009403b8076))) (q (q (w 0x8e6766801283cb 0x4a0e6c1cd0025 0x2f4009412b8256 0x8ee1488012817b) (w 0x4a00bc017093d 0x1acc009423d887e 0xbe0178012847f 0x4a12bc5090025)) (q (w 0x3f400940418082 0x4e015801281fb 0x8a40998dbb04b9 0x4ce02c8ee88057) (w 0x290c060862f11a5 0xf04060c55b1da6 0x16340d885e9010e 0x7240e280c284b7)))) (q (q (q (w 0x159c10e40c387ba 0x1ad414380c30dbe 0x3b4144800d01fe 0x6a40fc82291df6) (w 0xf4c060400d8476 0x1847698a430b92 0x6c42f4825b001a 0x30609981d50b1a)) (q (w 0xf9c42e8b490fd9 0x2262061c6db0d26 0x219c3fb869101fa 0x36406187251bee) (w 0x7a41ee824302ce 0x18402f81e705f2 0x2bc0f183c102da 0x57410b40fd810e))) (q (q (w 0x173c35a822b02a6 0x3f401080b90512 0x30609981d50182 0x3ba207ec385126d) (w 0x3410b40c18182 0x88c0ec809f0356 0x3a543a2897700c2 0x30400c81d500b2)) (q (w 0x7dc2c681e4801b 0x6602c81ab033e 0x90c112814f06e5 0x52404383dd0282) (w 0x17402f816b08b2 0x16410281af0032 0x1ca2006c00d1dd2 0x2ab408e401981e2))))))) (q (q (q (q (q (q (w 0x304087811c8183 0x144c019812881e3 0x20c11d4033951a 0x3fe0ed81df02da) (w 0x472078c58d01e1 0x83c0d5410f8426 0xd4c0198607046a 0x381c08285170762)) (q (w 0x1b6434489b301fe 0x290c1c281cf0da2 0x3ce42ad810f0aae 0x1c6c00981448067) (w 0x36411f86890cca 0x306c76980f10066 0x4e768800d145e 0x47404f8195042d))) (q (q (w 0x1d144bb818103b2 0x3402c80f10026 0x163408740139dd2 0x2d140d14033801a) (w 0xddc0ad8357130e 0x83c4518d3d01d6 0x67c0ab80bd1cd6 0x3402c80330162)) (q (w 0x872006cee90026 0x3944b881eb038a 0x6a40fc82290676 0x19402c81bd0356) (w 0x4e006858d1dd2 0x4e00980f11dd1 0x14c10b80a50475 0x14e1c281ce8067)))) (q (q (q (w 0x290c2ad8e8f0b91 0x8ac17c8ed11da6 0x164019807500f6 0x4c006806301b2) (w 0x2940f840139dd2 0x3ba2019c5a3026a 0x64052814f0252 0xce019806900f6)) (q (w 0x6ac05280a30471 0xcc768409f8476 0x37ca006c013001a 0x1b044e980170072) (w 0x1bac2d740138236 0x17e43f840178192 0xe602987ec8067 0x14e0ee8b490581))) (q (q (w 0x2122051c4c914d1 0x229c3e588990e36 0x2965dc867f0d12 0x229c44c843309a1) (w 0x37441c28e66817b 0x3a143e340f1817a 0x24aa07fc87310ea 0x2f403b8385148e)) (q (w 0x1ba03bc11b14ae 0x8dc266406f85d2 0x161405b800d0466 0x94c078410f80b2) (w 0x3fc2c28c851b9a 0x1a1c02183c11462 0x1fc02c858503fa 0x43c00284c501b2))))) (q (q (q (q (w 0x16405b800d14d2 0x376c0818ae881e3 0x3dc52b8dcd17fe 0x2ba41838aa48207) (w 0x374436989f9107a 0x2ffc6e6811d9bb6 0x2b41e080f10086 0x1642c281fd0d0e)) (q (w 0x2ba2078c07f001a 0x27e44d4883d0852 0x2ffc6ed8dd10da6 0xbac08e41299b9a) (w 0x37bc41e411d9bb6 0x46c1c282cd0e9e 0x18bc6ed8a3117fe 0x37340a8831515d2))) (q (q (w 0x43c119823701b2 0x16140fe8687003e 0x164078807f001a 0x7d42fc8120803f) (w 0x7c025c04b12ee 0x19fc258401f80b2 0x33f407f80d9017a 0x6f42da85150e8a)) (q (w 0xf042e7802f0556 0x7e404180ed01ca 0x8ec0d581a90452 0x7c00682710366) (w 0x36403b80fe81cb 0x2a2c53887be80ef 0x1fb478987f51006 0x3c600f80ae81db)))) (q (q (q (w 0x8a42e780cb0205 0x7c00d82710136 0x12c07280f1001a 0x2684098401f81ca) (w 0x5840b780d51bb6 0x101401880270c4a 0x20c07d860f0946 0x3dc0088059014a)) (q (w 0xcfc1ae822117fe 0x1fc34383990256 0x16405683c11462 0x460a882ef01b2) (w 0x9e168802d02f5 0x5c01380111b99 0x28c25284bd0466 0x2dc0068a69134a))) (q (q (w 0x4600f80ad00b2 0x183404084830805 0x95417785c50c0a 0x131c25c823302a2) (w 0x34021835f0b62 0x82200bc0b700fe 0x29f41cd8613016a 0x16c437583ff0b0e)) (q (w 0x9c0538233098e 0x1a1c16885c71b56 0x1fc00681b7002e 0x2dc22f801f015a) (w 0x395c4d4401780b2 0x295c6ed8bff1b9a 0x28e53e86128103 0x9c20c83f90876)))))) (q (q (q (q (q (w 0x5c42e38dab02f6 0x36404080430d0e 0x2b41e08011002e 0x4603f8059001a) (w 0x32402d80270331 0x4200bc0b7001a 0x7c02c80170096 0x246c2d9824c8023)) (q (w 0x201c02485c11342 0x3640a184a5038e 0x8342a7854d1532 0x27746e840178732) (w 0x219437888668097 0x144025886f10c2 0x60403380171462 0x3dc129815100b6))) (q (q (w 0x32c35a844b0e8a 0xc54041802305a6 0xac1e085cf0512 0x40404d8229015e) (w 0x3400f801104e2 0x191c3e08a3e8023 0xf4458683e90a46 0xe1403c8dd10c5e)) (q (w 0x376c57489390da2 0x1a343448bff1b9a 0x1a1c19f8a3100a6 0x8dc17780d903fa) (w 0x18402f823302a2 0x1fc0b6800d0b42 0x5e02c85850022 0x3dc4e283d302e9)))) (q (q (q (w 0x4a4119807d1bb6 0x1614008800d046e 0x27200fc01700b2 0x2d2408d868d0e3a) (w 0x33bc68f402b97fe 0x2ba4317802b1e26 0x7c06c8ddb1b9a 0x164008816d002e)) (q (w 0x7a41248232802f 0x5c3a2897700fa 0xfd200bc011001a 0x21744fa886707a6) (w 0x3ea00fc87510ca 0x69c3bd82550c1e 0x26a438e80c48057 0x2ffc6e68ddb15d2))) (q (q (w 0x8cc01580d900a3 0x44030805f01ee 0xae006801700b2 0x12b434981dd01c1) (w 0x2e4c310836106fa 0x3ec28b8d070106 0x17042e2860f049e 0x69c01382550d0e)) (q (w 0x34c03f816d0326 0x5c02c801100d6 0xe14640405b801a 0x295c6ed8bff1352) (w 0x91c02484390046 0x3c842da89870a6e 0x145431684f10a2e 0x3740928af90a1e))))) (q (q (q (q (w 0x69469e827f01d6 0x34c05b805b1cd6 0x3400b80590022 0x1c746f640498056) (w 0x14c41e8ae91352 0x16c0198d7c80b7 0x5b40c9815105de 0x5c02c801101a6)) (q (w 0x12406c802b001a 0xce02880f68057 0x16402480d90056 0x54417789768057) (w 0x5c01587450326 0x5e008800d01a6 0xae07180eb0a29 0x128a024c0a702fd))) (q (q (w 0x3acc016805b8c1e 0x7a40248151005b 0x4402f805d02d6 0x29a035c00d002e) (w 0x262475986b503d2 0x65410781a50056 0x1dc076402b8182 0x6d40f783c10046)) (q (w 0x1ac01580c1032a 0x288a03bc011002e 0x30a037c06f14ae 0x1bc08387150782) (w 0x1dc17c820f034a 0x5b40ca802b01b2 0x5c008806b0182 0x14c01c87e88057)))) (q (q (q (w 0x124c3a786db0d26 0x3640218087062a 0xaac011842f1a9a 0x1c40a88e6b1d66) (w 0x1ac06085830056 0x5c138801102da 0x69c024402b801a 0x17c02e816b03d2)) (q (w 0x161400680170022 0x1f408e40398056 0x2dc40118bff0456 0xe401580170022) (w 0x8c07e8bfe80a7 0x5447598ddb0106 0x40c03e80730092 0x14c17c81e91462))) (q (q (w 0x5b4006802b0072 0x60a015c0170022 0x1f411540398316 0xac4bb874503d2) (w 0x8aa015c0170022 0x344af85891b4e 0x364052801e80a7 0x16c428a8a310c5a)) (q (w 0x3ac07b83c10b6a 0x8c13f80b901c6 0x8ac0cb81110106 0x14c0b586b516e2) (w 0x4400b802b001a 0x270429e883c803f 0x7ec6ed83e70da2 0x1294075804903c6)))))))) (q (q (q (q (q (w 0x3cc04385b10782 0x11646a1825d0042 0x5b400f82f903d2 0xac006805304e2) (w 0x8aa00fc011002e 0x340028151005a 0x7c01c8744800b 0x160088017000a)) (q (w 0x8c41fd86eb10a1 0xb1c10382030422 0x3a40e5813f0d0e 0x2c412c807f02b2) (w 0x3212008c0b702be 0x52410a803104b2 0x161459d85b9007a 0x57c02c807f016e))) (q (q (w 0x24f200bc00d000a 0x5a451e85b91516 0x9f44bb810506fa 0xbe40f484590af2) (w 0x1ad40fb80830046 0x57c06d80171c7a 0x78200bc00d000a 0xa6c11881c300b6)) (q (w 0x51c04280b70022 0x5c058811f01d2 0x16006800502be 0x3403f82bb0481) (w 0x46002807b00d2 0x2f200bc0a102f1 0xdc1e083150096 0x3640d081ab005e)))) (q (q (q (w 0x116435a82530496 0x7e031803b00fe 0x35c028821915f5 0x20f431787411c6a) (w 0x7c00d8bff15d2 0x1fc0b1802301b2 0x376a00dc0630076 0x2fd406581ab0ee6)) (q (w 0x7cc0f580d70136 0x5c0aa82410036 0x91403f82690022 0x18c006803b0496) (w 0x28c12b4017800a 0x106411983f90876 0x171c6d5817b004e 0x18c03f868702e2))) (q (q (w 0x14006801700aa 0x139403d81008037 0x140d6801b0576 0xca00dc017001a) (w 0x36412381990086 0x5c02a801b00c6 0xca00dc005001a 0x5c02a801b00ea)) (q (w 0x14031800d01b2 0x38f404f8738802f 0x18c01d807f0022 0x3400b815f000a) (w 0x87c00186ae8023 0x57c00882e701d2 0x340028063002e 0x2ea002ce270007))))) (q (q (q (q (w 0x374432386490856 0x361c286d10eaa 0x381a008c1130dd9 0x1a2c4fc85570166) (w 0xfa200bc6890e36 0x18bc006401b84f6 0x7e39e8002801b 0x1792011cce90005)) (q (w 0xa013c457009a 0x1804001402b9806 0xbe51c8002805b 0x2acc34482fd0019) (w 0xc640b88c103be 0x1b44006801b0c8d 0x3634686891272 0x1a942a689c50089))) (q (q (w 0x233404a83f908a2 0x129446b83e88037 0x145c1e6850f0712 0x22fc2ab845b14de) (w 0x22f41a6872b04a2 0x17342d080030036 0x236c46688171182 0xcf40ee816d1196)) (q (w 0x42c08b87ab001a 0x236c4658031020a 0x230440b88cd1d1a 0x1684001802f0c02) (w 0x360018ce9000a 0x1cac2878251108d 0x19243c281050a2e 0x1dc449c801106d2)))) (q (q (q (w 0xfa436886d5104e 0x17342d088931be6 0x4604b88cb102e 0xc64498df31cd1) (w 0x215c29283870bdd 0x4401880d88067 0x25c46d82e505be 0x33a4001800d000a)) (q (w 0x36015801f0006 0xdf41c889d90f55 0x5dc0c740119126 0xc60c8823c8057) (w 0xde1e080f91389 0x4fc13080470f25 0xe61bb837b015e 0xc5435c84a50bad))) (q (q (w 0x16d40ff403b8072 0xdf4289816506f2 0xf342548a6f0a2e 0x149c048403d8c6a) (w 0xf7c32480890a56 0x1a3404989f91272 0xbf471d80438d16 0xac45e404585f6)) (w 0x5c00883c1006e 0x23040ef8ab3133a 0xae2e688cd1126 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,27202085446041802861789190),(1,46),(2,230),(3,98967590600839),(5,98967590600843),(6,100066162270240),(7,1761313),(8,8523219995010777333817),(9,8782991515093975573044242034196511),(10,1058472920119418994),(11,5821361077832136922145761643946016),(12,1035928529408180358),(13,2620652018126360650279323232099383154800263200),(14,12282405043),(15,234),(16,12148170866),(17,1294366),(18,1058472920454586482),(19,129758144454795),(21,21468381283481014191591969149956324008471877042190),(22,79),(23,64),(24,8670816491989286043726),(25,4464634531226933575705),(27,1058422333725220925),(28,8671010146774672425110),(29,503656953801144008996818839077743764643955),(30,2620652017461097605367564355815922853195718688),(32,8080642271673828171914),(33,214770315926846839235264743403409542172312686710505504),(34,93547158688897619906390792176026681286524765898792982),(35,15772000427),(38,15771984011),(43,874053976508912225204654497830),(48,14698127515),(50,14698143899),(52,10671579275),(54,1058472920454709362),(58,10671595675),(61,10671579283),(69,1044962121572868231),(70,86871082655759),(74,8523382168583398432918),(77,12617859226),(84,648596970684858415),(85,15703859233),(86,12617924762),(95,12282388627),(99,20771641890459601515178759533948583968),(101,12684992669),(102,4464548965583463874585),(104,968374535870005312),(108,1753174),(111,101167351931027),(119,968361341395034226),(122,8670956120620299018355),(123,1277980),(138,87421443268750),(144,5234761759),(145,65892065497162986421674016),(162,12987489665942444163104),(164,100617327837352),(165,11843791563612847087648),(166,129207314825355),(174,129208053096587),(178,1040432681274671254),(187,120406926213198),(190,129204227383441),(194,1035946124077326383),(195,118209849516179),(196,87421443268753),(198,8523413684433464639535),(199,846777345595490438),(205,98967993155738),(206,129207784521867),(220,10469367841),(221,12281856078),(223,1040451924875534483),(224,10470228001),(230,12147990675),(232,8670789457197181001843),(233,129205234032779),(235,120410617757855),(252,819748601005752435),(255,15772434605),(256,100617461899414),(261,124259243548786),(266,1049439330035351702),(275,15167807602),(278,120408470012063),(279,8080520681630714650758),(280,94018043199622),(284,100617327558790),(286,8670816491989286207622),(303,716157013214765191),(316,29233222134314316329594321042099601097795785900042),(335,1058472920723677298),(354,86869069389854),(365,130869429999517199419834399),(369,824246153520504879),(378,71032952232041246001872943),(386,71032915280023897827852402),(392,103916131229846),(399,1040432130579177617),(400,124258908258418),(422,14942272545964605792262),(438,986376289995956359),(452,122105197422654854925770786),(469,127008761258150),(505,156547503123621811077211596800599508926496),(513,14228750536),(535,8671010166018608849031),(549,1062978720179241074),(557,539778431377657176889351405600),(595,65893172468450491483480111),(607,581898015048859899945064489075),(609,120410953375858),(708,129208120270962),(721,126456119214177),(722,8043748798918967836787),(729,14362542169),(743,98968060395688),(787,1017933926604423282),(788,124259042738290),(796,986406526230118514),(798,8671010164365583343730),(830,3547417),(835,98967590625448),(836,3383583),(840,12214599737),(841,3547423),(862,160949132097927575430135726094),(877,3547457),(926,1916975),(952,3383667),(988,8671014676764995158130),(1036,80273610948686),(1037,824246152782233734),(1066,8338910223695174844530),(1071,794823699591872109683300106262),(1093,1099007517198532722),(1105,80273610948722),(1133,7852679246),(1156,1058473471284396146),(1165,963870386419859479),(1180,3449209),(1185,26599578134303431016497166),(1196,36574286084320138245832736),(1214,968374535870169230),(1223,8671010163816297185394),(1231,309521584070576447957808676896),(1232,12215058489),(1240,1058466873409265803),(1245,309520072249192106574746091552),(1246,309521584070549411513952895005),(1250,85767141990461),(1276,3416445),(1282,129206173671594),(1308,524335),(1321,1040450275608092807),(1326,129206173802669),(1333,995399433578709153),(1354,571996609764109550677930729494),(1359,10201727009),(1362,14020088512500852293692),(1365,1040450275608289415),(1367,129207784038539),(1380,66528306159694),(1401,765697708895248445),(1451,4612122915974116999197),(1477,129207784661197),(1518,309521584070535900715876286496),(1520,824246703410593939),(1530,98416425255046),(1537,12214255663),(1546,4612122915974116933661),(1582,86865713946639),(1625,7932924197847889485967),(1651,1058472916629209118),(1652,10603585566),(1666,819741997224288271),(1674,8670956114573656211590),(1687,824246703410593945),(1732,98967590600782),(1751,786479),(1752,86867861430287),(1758,10551749296938616569873),(1775,983087),(1785,12214452281),(1789,10551758312384275669018),(1811,1884207),(1862,100060793151545),(1866,10604445729),(1875,83569393999950),(1879,85768417288270),(1944,119853277749326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xec324812d1d4d 0x1b4436a87711272 0x126465889307d2 0x4b404a85f1004d) (w 0x440c387ab1032 0x224c024837d0722 0x9e46688cb1592 0x3dc00883c10479)) (q (w 0x217c60a83e907ce 0x224c01388bb0a3e 0xd2024c8cd1196 0x9ac20b813b007e) (w 0x2b411e801d0b9e 0x36407b83c102fa 0x22f406381731376 0x1734022816d0092))) (q (q (w 0x224c4658ac9119a 0xc2d088c1102e 0x1240088176806b 0x5c36888bd07d2) (w 0x23401a81db0d12 0xc022802b0106 0x224c40b88c10b42 0xb446688cb1592)) (q (w 0x3a9a015c00d0b9a 0x6e46586490036 0x594552817d1d5d 0x1d9400d837d07be) (w 0x2b2401d87710eaa 0xbfc3c388cd1196 0x267a00dc8930006 0x11c0be8af31d5e)))) (q (q (q (w 0x1eac18f82011b12 0x2334449810d0a3e 0xe5c3d54035820a 0x5f408481650b9e) (w 0x5cc1c480f7069a 0x7479888bd007a 0xd406c80390036 0x232c40b88c102da)) (q (w 0xbfc3c38105119a 0x10c6fd88930006 0x168400182fb05fa 0x2b2444988171182) (w 0x6e2e688cd1196 0xdf400880df1031 0x3054000804f12b2 0x464086851f0f56))) (q (q (w 0x205c29c80271176 0x23344658ac91126 0x6067816d0036 0x11c13582150115) (w 0x3dc1e0809b047a 0x31c0b989bb01b2 0x205c0b68001117a 0x23344658ac91126)) (q (w 0x600d81050b9a 0x444e2851717b9 0x9c0bb80611556 0x9e46688cb1126) (w 0x1840b280cb0479 0x256407b837d0022 0x9c45d851f182a 0x23344658ac91126))))) (q (q (q (q (w 0x145c5558030806b 0x5f40b2837d08b6 0x36f407b83c10f0e 0x5c4de89bb01b2) (w 0x401a88bd018e 0x173401581050036 0x224c40b88c10006 0xb446688cb1592)) (q (w 0x22fc001873d001a 0x33a40018e27005a 0x180409040018006 0x6000800d8006) (w 0x8a00bc3130c25 0x8c40fc40018002 0x7ac01480a88037 0x4dc12f402b83da))) (q (q (w 0xc620b85a4805b 0x240c480a90229 0x40e8801a8013 0x3642d984a68037) (w 0x26c452e8a6a806b 0x206c00e822f08ae 0x4e40f581bf0072 0x6140ae8018803b)) (q (w 0x66a00cc003003a 0x63c09782e30622 0x76001881b0472 0xdf41cb814b07c9) (w 0xf0450283790292 0x1340e980670b6a 0x8e42d28cb3155e 0x25f40688039017e)))) (q (q (q (w 0xee00085a30272 0x400e801901e9 0x1ec03280308033 0x6fc091401d826e) (w 0x2562018c8190012 0x145c01ec78705fe 0x7440188a53005a 0x236c46588611d1a)) (q (w 0x9c217803a805b 0x2fc659878705fe 0xb409c803912fa 0x2062013c0010006) (w 0x9c034807b003a 0xb74019401d8002 0x2446d87ab12b2 0x147c4308e8d0036))) (q (q (w 0x4465801d1176 0xc3008e270e7a 0x233406388bc804f 0x205c2fd80270032) (w 0x22fc00e88bb1196 0x180451c8e270e7a 0x86c3c340278006 0x25643e782ff06da)) (q (w 0x116c46688db16ae 0xf2016c8cb1d1a 0x4d400888db04be 0x22ec28f8027005a) (w 0x44658a39003a 0x180445f8e270e7a 0x15641f940118006 0x19403a88bd0f9e)))))) (q (q (q (q (q (w 0x7445d851f0022 0x1cf440b88bf1196 0x17fc0008a391c4e 0x4600186010bf6) (w 0x12842e280170d0d 0x11c2ed84bf039a 0x39c11681c103ae 0x6c0158bf50012)) (q (w 0x3c001801901ea 0x7cc0f581ed0052 0xd200bc0010022 0x3c001801b0012) (w 0x7cc0f581ed0052 0x2600b80010022 0x34bc40d8099153d 0x7b4014800917c2))) (q (q (w 0x400881f303d6 0xc05580031c4e 0x1d40dc40098022 0x4400080030012) (w 0x1b4105813c8003 0x34140ef40098b12 0x140c38586930026 0x263c0c68253080a)) (q (w 0x4001858919ce 0x94004400f81b2 0x4630081ba8013 0x1ee2009c0010006) (w 0x541fd80070b8e 0x1e2c481ff0c52 0x230440b82790f55 0x25c36d86930cfa)))) (q (q (q (w 0x14044a1870b011e 0x3c0178007094a 0xc74a89a10b66 0x2448d80d919ce) (w 0x4c0018e270002 0x102004c0030e7a 0x18e40a681370462 0x5e03284c301de)) (q (w 0x9406680371145 0x1eac4658f310c7a 0x5c00186011c4e 0x1cf40018daf0002) (w 0x5e01780090006 0x98c4518d150339 0x100c2e283ab05ea 0xc03286271716))) (q (q (w 0x660008589044e 0x173c2e383050f71 0x89c00c88550042 0x66000858903fe) (w 0xc00480171c4e 0x2600980030e7a 0x1a009c001053d 0x1e0078943094a)) (q (w 0x226462e88a50a3e 0x3640008ce70006 0x10143858502801f 0xe1428f8a9505b6) (w 0x16240018ddf0236 0x36c435e40178002 0x46c00780170d22 0x3640008ce70006))))) (q (q (q (w 0x1c673400f8026 0x300a003c0d90002 0x440028003001e 0x193a007c0010006) (w 0x180445f88cd1e62 0x94c1b586bb13f2 0xc542f485c71212 0xc84225862d0016)) (q (w 0x142c026888b002a 0x82c082818d1146 0x7fc001806d004a 0x15a005c0010b12) (w 0x147c0a2800705ca 0x180445f8df31196 0xc00580d90236 0x300c0008589001e))) (q (w 0x4401180050006 0xb1400680010006 0x1e00f80010006 0x400c812700d9) (w 0x1400f80070012 0x80030022 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h95 h96 h97 h103 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3979 u124 124),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z785,(R u98 Z1740 98),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨(R Z294 u66 66),(R Z4056 u112 112),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z986 18),(R u98 Z1948 98),Z3451⟩,⟨⟨(R Z510 u66 66),Z4142,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1196,(R (R Z2193 u47 47) u59 59),Z3706⟩,⟨Z643,Z1399,(R Z2461 u64 64),Z3902⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3998,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z827 u96 96) u112 112),(R u34 Z1802 34),Z2946⟩,⟨⟨Z334,(R Z4074 u96 96),Z334,Z334⟩,Z1057,(R u120 Z2056 120),Z3498⟩,⟨⟨Z542,(R Z4165 u124 124),Z542,Z542⟩,Z1259,Z2230,Z3762⟩,⟨Z664,Z1447,Z2594,Z3922⟩⟩,⟨⟨⟨Z184,(R Z4019 u96 96),Z184,Z184⟩,(R u82 Z902 82),(R u98 Z1841 98),(R (R Z3017 u124 124) u126 126)⟩,⟨⟨Z404,(R Z4106 u103 103),Z404,Z404⟩,(R u18 Z1093 18),Z2100,Z3579⟩,⟨Z562,(R u18 Z1290 18),(R (R Z2302 u47 47) u61 61),Z3823⟩,⟨Z711,Z1500,Z2647,Z3941⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4038 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,Z952,Z1905,Z3328⟩,⟨⟨(R u65 Z441 65),(R Z4124 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u55 Z1142 55),(R u34 Z2132 34),Z3633⟩,⟨Z612,Z1337,Z2343,Z3866⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1627 u31 31),(R (R Z2748 u119 119) u125 125),(R Z3959 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3983,(R u65 Z28 65),(R u65 Z28 65)⟩,Z790,Z1753,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z308,Z4060,Z308,Z308⟩,(R u82 Z1000 82),(R u55 Z1968 55),Z3460⟩,⟨⟨Z517,Z4148,Z517,Z517⟩,(R u120 Z1212 120),Z2205,Z3722⟩,⟨Z648,Z1406,Z2525,Z3907⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4005,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R u1 Z836 1) 18),(R u34 Z1812 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z349 u103 103),(R Z4079 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,Z1064,Z2067,Z3525⟩,⟨Z546,Z1265,Z2239,Z3769⟩,⟨Z668,(R (R Z1471 u31 31) u61 61),(R u55 Z2601 55),Z3926⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4024,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z909 82),Z1861,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u1 Z411 1),(R Z4111 u103 103),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1107 82),Z2109,Z3594⟩,⟨Z581,(R u18 Z1303 18),(R Z2324 u111 111),Z3835⟩,⟨Z717,Z1504,(R u120 Z2692 120),Z3945⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4042,(R u65 Z237 65),(R u65 Z237 65)⟩,Z962,(R u34 Z1918 34),Z3341⟩,⟨⟨(R u65 Z449 65),Z4128,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1158,(R u98 Z2148 98),Z3641⟩,⟨Z616,(R (R Z1366 u31 31) u59 59),Z2364,Z3875⟩,⟨(R Z772 u111 111),(R (R Z1631 u31 31) u64 64),Z2753,Z3964⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3987 u96 96),Z88,Z88⟩,Z794,Z1780,(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z315,(R Z4065 u96 96),Z315,Z315⟩,(R u82 Z1010 82),(R Z1980 u47 47),Z3465⟩,⟨⟨Z522,(R Z4152 u126 126),Z522,Z522⟩,(R u120 Z1224 120),(R Z2220 u123 123),Z3737⟩,⟨Z653,Z1413,(R u34 (R u18 Z2551 18) 34),Z3912⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4011,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1826 98),Z2968⟩,⟨⟨Z378,Z4091,Z378,Z378⟩,Z1072,Z2083,Z3553⟩,⟨Z551,Z1273,Z2253,Z3794⟩,⟨Z694,Z1479,Z2624,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4028,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 (R Z916 u66 66) 82),Z1886,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z420 1),(R Z4115 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1119 82),(R Z2116 u97 97),Z3614⟩,⟨Z593,(R u82 Z1319 82),Z2329,Z3848⟩,⟨Z721,Z1515,(R u55 Z2703 55),Z3950⟩⟩,⟨⟨⟨Z249,Z4047,Z249,Z249⟩,Z967,Z1929,Z3399⟩,⟨⟨(R Z483 u2 2),(R Z4133 u112 112),(R Z483 u2 2),(R Z483 u2 2)⟩,(R Z1178 u119 119),(R u98 Z2157 98),Z3670⟩,⟨Z621,Z1381,(R (R Z2381 u112 112) u126 126),Z3881⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),(R u120 Z2782 120),(R Z3969 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3994 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,Z804,(R (R Z1794 u97 97) u103 103),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z328,(R (R Z4070 u96 96) u112 112),Z328,Z328⟩,Z1046,Z2020,Z3491⟩,⟨⟨Z530,(R Z4157 u126 126),Z530,Z530⟩,Z1242,Z2224,Z3756⟩,⟨Z658,(R (R Z1442 u96 96) u124 124),(R u98 (R u82 Z2577 82) 98),(R Z3917 u126 126)⟩⟩,⟨⟨⟨Z159,(R Z4015 u126 126),Z159,Z159⟩,(R u18 Z890 18),(R u98 Z1836 98),Z2978⟩,⟨⟨Z400,(R Z4101 u126 126),Z400,Z400⟩,(R u18 Z1083 18),Z2093,Z3572⟩,⟨Z557,Z1282,Z2276,Z3813⟩,⟨Z702,(R (R Z1495 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z3937⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4033 u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,Z948,(R (R Z1899 u97 97) u103 103),Z3318⟩,⟨⟨(R u1 Z426 1),Z4119,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u55 Z1133 55),(R u34 Z2125 34),Z3618⟩,⟨Z607,(R u82 Z1328 82),Z2333,Z3860⟩,⟨Z735,(R (R Z1548 u96 96) u126 126),Z2733,Z3954⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4051,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z982 18),(R u98 Z1938 98),Z3434⟩,⟨⟨Z489,(R Z4138 u112 112),Z489,Z489⟩,Z1182,Z2170,Z3688⟩,⟨Z631,(R (R Z1392 u95 95) u123 123),(R (R Z2456 u47 47) u64 64),Z3898⟩,⟨Z781,(R u98 Z1735 98),(R u63 (R u55 Z2820 55) 63),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3980 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,Z786,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R u55 Z2829 55) u56 56)⟩,⟨⟨Z300,Z4057,Z300,Z300⟩,(R u82 Z997 82),Z1955,Z3452⟩,⟨⟨(R Z511 u66 66),Z4143,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1199,(R (R Z2195 u47 47) u59 59),Z3716⟩,⟨Z645,Z1400,Z2488,(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3999 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z828 u96 96) u112 112),(R u34 Z1803 34),Z2958⟩,⟨⟨Z340,(R Z4076 u96 96),Z340,Z340⟩,Z1058,(R (R Z2059 u103 103) u112 112),Z3505⟩,⟨⟨Z543,(R Z4166 u126 126),Z543,Z543⟩,Z1260,Z2231,Z3763⟩,⟨Z665,Z1464,(R u55 Z2595 55),Z3923⟩⟩,⟨⟨⟨Z185,Z4020,Z185,Z185⟩,(R u82 Z903 82),Z1850,Z3087⟩,⟨⟨Z405,(R Z4107 u103 103),Z405,Z405⟩,(R u18 Z1094 18),Z2102,Z3589⟩,⟨Z564,(R u18 Z1297 18),Z2307,Z3824⟩,⟨Z712,Z1501,(R Z2670 u56 56),Z3942⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4039,(R u65 Z231 65),(R u65 Z231 65)⟩,Z953,(R u34 Z1911 34),Z3333⟩,⟨⟨(R u65 Z443 65),Z4125,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u55 Z1145 55),(R u34 Z2135 34),Z3635⟩,⟨Z613,Z1341,Z2345,Z3868⟩,⟨Z751,(R (R Z1628 u31 31) u64 64),(R Z2749 u119 119),(R Z3960 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3984,(R u65 Z29 65),(R u65 Z29 65)⟩,Z791,Z1754,(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z309,Z4062,Z309,Z309⟩,(R u82 Z1007 82),(R u55 Z1970 55),Z3462⟩,⟨⟨Z518,(R Z4149 u124 124),Z518,Z518⟩,Z1214,Z2211,Z3724⟩,⟨Z650,Z1407,(R Z2537 u97 97),Z3908⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z352 u103 103),Z4081,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1065,Z2076,Z3536⟩,⟨Z547,Z1267,Z2240,Z3773⟩,⟨Z669,(R Z1472 u61 61),Z2604,(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4025 u112 112),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z910 82),Z1866,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z414 1),(R (R Z4112 u103 103) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1109 82),(R Z2112 u97 97),Z3595⟩,⟨Z587,(R u18 Z1305 18),(R (R Z2325 u111 111) u125 125),Z3837⟩,⟨Z718,Z1510,(R Z2697 u124 124),(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4043,(R u65 Z238 65),(R u65 Z238 65)⟩,Z963,(R u34 Z1922 34),Z3352⟩,⟨⟨(R u65 Z450 65),Z4130,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1161,(R u98 Z2151 98),Z3642⟩,⟨Z617,(R (R Z1367 u31 31) u59 59),(R (R Z2376 u112 112) u126 126),Z3876⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),Z2762,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3988 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,Z795,Z1781,(R u120 (R Z2908 u119 119) 120)⟩,⟨⟨Z317,(R (R Z4067 u96 96) u103 103),Z317,Z317⟩,(R u82 Z1011 82),Z2011,Z3467⟩,⟨⟨Z524,Z4153,Z524,Z524⟩,(R u120 Z1227 120),(R (R Z2221 u111 111) u123 123),Z3739⟩,⟨Z654,Z1414,(R u34 (R u18 Z2557 18) 34),Z3913⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4012,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1827 98),Z2969⟩,⟨⟨Z379,Z4093,Z379,Z379⟩,Z1074,Z2086,Z3559⟩,⟨Z554,Z1274,Z2258,Z3795⟩,⟨Z695,Z1481,Z2630,Z3933⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4029,(R u1 Z200 1),(R u1 Z200 1)⟩,Z917,Z1887,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4116,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1120 82),Z2117,Z3615⟩,⟨Z600,(R u82 Z1322 82),Z2330,Z3854⟩,⟨Z722,Z1516,(R u55 Z2704 55),Z3951⟩⟩,⟨⟨⟨Z251,(R Z4048 u124 124),Z251,Z251⟩,Z970,(R u98 Z1932 98),Z3412⟩,⟨⟨(R Z484 u2 2),(R Z4134 u112 112),(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2158 98),Z3672⟩,⟨Z622,(R Z1388 u95 95),Z2446,Z3895⟩,⟨Z777,(R u34 Z1719 34),(R u120 Z2783 120),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3995,(R u1 Z100 1),(R u1 Z100 1)⟩,Z805,(R (R Z1795 u97 97) u103 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z329,(R Z4071 u96 96),Z329,Z329⟩,Z1051,Z2026,Z3493⟩,⟨⟨Z531,Z4159,Z531,Z531⟩,Z1248,Z2226,Z3758⟩,⟨Z659,(R (R Z1443 u96 96) u124 124),(R u98 (R u82 Z2583 82) 98),Z3918⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4016 u126 126),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z894 18),(R u98 Z1837 98),Z2989⟩,⟨⟨Z401,(R Z4103 u103 103),Z401,Z401⟩,(R u18 Z1087 18),Z2094,Z3574⟩,⟨Z558,Z1285,(R (R Z2297 u47 47) u61 61),Z3816⟩,⟨Z704,(R (R Z1496 u95 95) u125 125),(R Z2643 u119 119),(R Z3938 u124 124)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4034,(R u65 Z221 65),(R u65 Z221 65)⟩,Z949,(R (R Z1900 u97 97) u103 103),Z3321⟩,⟨⟨(R u65 Z434 65),Z4121,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1135,(R u34 Z2126 34),Z3619⟩,⟨Z609,(R u82 Z1329 82),Z2337,Z3861⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1550 u96 96) u126 126),Z2736,Z3955⟩⟩,⟨⟨⟨Z275,(R Z4053 u103 103),Z275,Z275⟩,(R u18 Z983 18),(R u98 Z1942 98),Z3437⟩,⟨⟨Z497,(R (R Z4139 u112 112) u124 124),Z497,Z497⟩,Z1184,Z2174,Z3697⟩,⟨Z632,(R (R Z1393 u95 95) u123 123),(R (R Z2458 u47 47) u64 64),Z3899⟩,⟨Z782,(R u98 Z1736 98),(R u63 (R u55 Z2821 55) 63),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3981,(R u65 Z25 65),(R u65 Z25 65)⟩,Z787,Z1746,(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z302,Z4058,Z302,Z302⟩,(R u82 Z998 82),(R u55 Z1961 55),Z3456⟩,⟨⟨Z512,Z4144,Z512,Z512⟩,(R Z1205 u56 56),(R (R Z2196 u47 47) u59 59),Z3718⟩,⟨Z646,Z1401,Z2511,Z3904⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4000 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z829 u96 96) u112 112),(R u34 Z1810 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z343,(R (R Z4077 u96 96) u124 124),Z343,Z343⟩,Z1059,Z2064,Z3521⟩,⟨⟨Z544,(R (R Z4167 u124 124) u126 126),Z544,Z544⟩,Z1262,Z2233,Z3764⟩,⟨Z666,(R (R Z1469 u31 31) u61 61),Z2598,Z3924⟩⟩,⟨⟨⟨Z186,(R Z4022 u103 103),Z186,Z186⟩,(R u82 Z906 82),Z1852,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z406,(R Z4108 u103 103),Z406,Z406⟩,(R u18 Z1095 18),Z2103,Z3591⟩,⟨Z565,(R u18 Z1299 18),Z2320,Z3830⟩,⟨Z713,Z1502,(R u120 Z2679 120),Z3943⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4040,(R u65 Z232 65),(R u65 Z232 65)⟩,Z960,(R u34 Z1916 34),Z3337⟩,⟨⟨(R u65 Z446 65),Z4126,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u55 Z1148 55),(R u34 Z2137 34),Z3637⟩,⟨Z614,(R (R Z1363 u31 31) u59 59),Z2351,Z3873⟩,⟨Z752,(R (R Z1629 u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3985,(R u65 Z31 65),(R u65 Z31 65)⟩,Z792,Z1763,(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z310,(R Z4063 u124 124),Z310,Z310⟩,(R u82 Z1008 82),(R u55 Z1974 55),Z3463⟩,⟨⟨Z519,(R Z4150 u124 124),Z519,Z519⟩,(R u120 Z1215 120),(R (R Z2217 u111 111) u123 123),Z3733⟩,⟨Z651,Z1411,(R Z2538 u97 97),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4007,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R u1 Z840 1) 18),(R u34 Z1814 34),Z2965⟩,⟨⟨Z353,Z4083,Z353,Z353⟩,Z1069,Z2077,Z3546⟩,⟨Z548,Z1268,Z2242,Z3774⟩,⟨Z670,(R (R Z1473 u31 31) u61 61),(R u55 Z2606 55),Z3929⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4026,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z912 82),Z1867,Z3196⟩,⟨⟨(R u1 Z415 1),(R (R Z4113 u103 103) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1113 82),(R Z2114 u97 97),Z3596⟩,⟨Z588,(R u18 Z1308 18),(R (R Z2326 u111 111) u125 125),Z3840⟩,⟨Z719,Z1513,Z2700,Z3947⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4044,(R u65 Z239 65),(R u65 Z239 65)⟩,Z964,(R u34 Z1923 34),Z3372⟩,⟨⟨(R u65 Z452 65),(R Z4131 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1167,(R u98 Z2152 98),Z3651⟩,⟨Z618,Z1369,(R (R Z2378 u112 112) u126 126),Z3878⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),Z2773,(R Z3966 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3991,(R u1 Z90 1),(R u1 Z90 1)⟩,Z796,Z1782,Z2912⟩,⟨⟨Z318,(R Z4068 u96 96),Z318,Z318⟩,Z1021,Z2013,Z3488⟩,⟨⟨Z525,Z4155,Z525,Z525⟩,Z1235,(R (R Z2222 u111 111) u123 123),Z3741⟩,⟨Z656,Z1423,(R u34 (R u18 Z2560 18) 34),Z3915⟩⟩,⟨⟨⟨Z139,(R Z4013 u124 124),Z139,Z139⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1828 98),Z2972⟩,⟨⟨Z386,Z4097,Z386,Z386⟩,(R u18 Z1077 18),Z2089,Z3560⟩,⟨Z555,Z1277,(R (R Z2270 u112 112) u124 124),Z3799⟩,⟨Z700,Z1490,Z2636,Z3934⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4031,(R u1 Z205 1),(R u1 Z205 1)⟩,Z922,Z1888,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4117,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1126,(R u34 Z2119 34),Z3616⟩,⟨Z604,(R u82 Z1323 82),Z2331,Z3858⟩,⟨Z723,Z1532,Z2706,(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z261,(R Z4049 u126 126),Z261,Z261⟩,(R u18 Z971 18),(R u98 Z1936 98),Z3417⟩,⟨⟨Z486,(R Z4135 u112 112),Z486,Z486⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2160 98),Z3680⟩,⟨Z628,(R (R Z1389 u95 95) u123 123),Z2450,Z3896⟩,⟨Z778,(R u34 Z1723 34),(R Z2804 u126 126),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3996,(R u1 Z102 1),(R u1 Z102 1)⟩,Z808,Z1799,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z331,(R Z4072 u96 96),Z331,Z331⟩,Z1052,Z2029,Z3495⟩,⟨⟨Z539,(R Z4160 u124 124),Z539,Z539⟩,Z1251,Z2228,Z3759⟩,⟨Z660,(R (R Z1445 u96 96) u124 124),(R u98 (R u82 Z2586 82) 98),Z3919⟩⟩,⟨⟨⟨Z172,Z4017,Z172,Z172⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z2990⟩,⟨⟨Z402,(R Z4104 u103 103),Z402,Z402⟩,(R u18 Z1088 18),Z2096,Z3575⟩,⟨Z559,Z1286,(R (R Z2299 u47 47) u61 61),Z3817⟩,⟨Z705,(R (R Z1497 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4035 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,Z950,(R (R Z1901 u97 97) u103 103),Z3325⟩,⟨⟨(R u65 Z437 65),(R Z4122 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u55 Z1136 55),(R u34 Z2128 34),Z3620⟩,⟨Z610,(R u82 Z1331 82),Z2339,Z3863⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1552 u96 96) u126 126),Z2745,Z3956⟩⟩,⟨⟨⟨Z287,Z4054,Z287,Z287⟩,(R u18 Z984 18),(R u98 Z1943 98),Z3439⟩,⟨⟨Z498,(R (R Z4140 u112 112) u126 126),Z498,Z498⟩,Z1187,(R (R Z2191 u47 47) u59 59),Z3703⟩,⟨Z633,Z1394,(R (R Z2459 u47 47) u64 64),Z3900⟩,⟨Z783,(R u98 Z1737 98),(R u63 (R u55 Z2823 55) 63),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3982,(R u65 Z26 65),(R u65 Z26 65)⟩,Z789,Z1751,(R u120 Z2898 120)⟩,⟨⟨Z305,Z4059,Z305,Z305⟩,(R u82 Z999 82),(R u55 Z1964 55),Z3458⟩,⟨⟨Z513,Z4147,Z513,Z513⟩,Z1211,Z2198,Z3719⟩,⟨Z647,Z1404,Z2513,(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 (R u1 Z833 1) 18),(R u34 Z1811 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z348 u103 103),(R (R Z4078 u96 96) u126 126),(R Z348 u103 103),(R Z348 u103 103)⟩,Z1063,Z2065,Z3524⟩,⟨Z545,Z1264,Z2235,Z3765⟩,⟨Z667,(R (R Z1470 u31 31) u61 61),(R u55 Z2600 55),(R Z3925 u96 96)⟩⟩,⟨⟨⟨Z187,Z4023,Z187,Z187⟩,(R u82 Z907 82),Z1854,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4109 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1103 82),Z2106,Z3593⟩,⟨Z574,(R u18 Z1302 18),(R (R Z2323 u111 111) u125 125),Z3833⟩,⟨Z716,Z1503,(R u120 Z2680 120),Z3944⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4041 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,Z961,(R u34 Z1917 34),Z3339⟩,⟨⟨(R u65 Z447 65),Z4127,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1150 u31 31),(R u98 Z2145 98),Z3639⟩,⟨Z615,(R (R Z1364 u31 31) u59 59),Z2362,Z3874⟩,⟨(R Z771 u95 95),(R (R Z1630 u31 31) u64 64),(R (R Z2752 u119 119) u125 125),Z3963⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3986,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z793,Z1769,(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z314,(R Z4064 u126 126),Z314,Z314⟩,(R u82 Z1009 82),(R u55 Z1977 55),Z3464⟩,⟨⟨Z520,(R Z4151 u126 126),Z520,Z520⟩,(R u120 Z1218 120),(R (R Z2219 u111 111) u123 123),Z3735⟩,⟨Z652,Z1412,(R Z2539 u97 97),Z3910⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1815 34),Z2966⟩,⟨⟨Z377,(R Z4085 u112 112),Z377,Z377⟩,Z1070,Z2080,Z3547⟩,⟨Z550,Z1271,Z2243,Z3793⟩,⟨Z671,Z1478,Z2623,Z3930⟩⟩,⟨⟨⟨Z194,Z4027,Z194,Z194⟩,(R u82 Z914 82),Z1875,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4114,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1115 82),(R Z2115 u97 97),Z3613⟩,⟨Z590,(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3841⟩,⟨Z720,Z1514,(R u55 Z2701 55),(R Z3949 u103 103)⟩⟩,⟨⟨⟨Z244,Z4045,Z244,Z244⟩,Z966,(R u34 Z1924 34),Z3395⟩,⟨⟨Z455,(R Z4132 u126 126),Z455,Z455⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),Z3661⟩,⟨Z620,Z1370,(R (R Z2379 u112 112) u126 126),Z3879⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),(R Z2776 u56 56),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3993 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,Z797,Z1792,Z2922⟩,⟨⟨Z320,(R Z4069 u96 96),Z320,Z320⟩,Z1023,Z2016,Z3489⟩,⟨⟨Z529,(R Z4156 u124 124),Z529,Z529⟩,Z1236,Z2223,Z3745⟩,⟨Z657,Z1428,(R u34 (R u18 Z2561 18) 34),(R Z3916 u124 124)⟩⟩,⟨⟨⟨Z158,(R Z4014 u124 124),Z158,Z158⟩,(R u18 Z886 18),(R u98 Z1829 98),Z2977⟩,⟨⟨Z396,(R Z4099 u124 124),Z396,Z396⟩,(R u18 Z1082 18),Z2091,Z3561⟩,⟨Z556,Z1280,(R (R Z2275 u112 112) u124 124),Z3800⟩,⟨Z701,(R Z1494 u95 95),(R (R Z2641 u119 119) u123 123),Z3935⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4032 u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,Z940,Z1898,Z3317⟩,⟨⟨(R u1 Z424 1),Z4118,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1129,(R u34 Z2122 34),Z3617⟩,⟨Z606,(R u82 Z1325 82),Z2332,Z3859⟩,⟨Z724,Z1534,Z2732,Z3953⟩⟩,⟨⟨⟨Z262,(R Z4050 u96 96),Z262,Z262⟩,(R u18 Z981 18),(R u98 Z1937 98),Z3432⟩,⟨⟨Z488,(R Z4136 u112 112),Z488,Z488⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2161 98),Z3684⟩,⟨Z630,(R (R Z1390 u95 95) u123 123),Z2453,Z3897⟩,⟨Z780,(R u34 (R Z1729 u2 2) 34),(R u63 (R u55 Z2817 55) 63),(R Z3972 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3997,(R u1 Z103 1),(R u1 Z103 1)⟩,Z814,(R u34 Z1800 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z332,(R Z4073 u96 96),Z332,Z332⟩,Z1053,(R u120 Z2053 120),Z3496⟩,⟨⟨Z541,(R Z4161 u126 126),Z541,Z541⟩,Z1256,Z2229,Z3760⟩,⟨Z663,(R (R Z1446 u96 96) u124 124),(R u98 (R u82 Z2587 82) 98),Z3921⟩⟩,⟨⟨⟨Z173,Z4018,Z173,Z173⟩,(R u82 Z901 82),(R u98 Z1840 98),Z3001⟩,⟨⟨Z403,(R (R Z4105 u103 103) u112 112),Z403,Z403⟩,(R u18 Z1089 18),Z2097,Z3578⟩,⟨Z560,Z1288,(R (R Z2300 u47 47) u61 61),Z3821⟩,⟨Z709,(R (R Z1499 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z3940⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4036,(R u65 Z226 65),(R u65 Z226 65)⟩,Z951,(R (R Z1904 u97 97) u103 103),Z3327⟩,⟨⟨(R u65 Z440 65),(R Z4123 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u55 Z1139 55),(R u34 Z2131 34),Z3632⟩,⟨Z611,(R u82 Z1332 82),Z2341,Z3864⟩,⟨(R (R Z749 u31 31) u47 47),Z1617,(R (R Z2747 u119 119) u125 125),Z3958⟩⟩,⟨⟨⟨Z288,Z4055,Z288,Z288⟩,(R u18 Z985 18),(R u98 Z1944 98),Z3445⟩,⟨⟨(R Z509 u66 66),Z4141,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1190,(R Z2192 u47 47),Z3704⟩,⟨Z634,Z1395,(R (R Z2460 u47 47) u64 64),Z3901⟩,⟨Z784,(R u98 Z1739 98),(R u63 (R u55 Z2824 55) 63),Z3978⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
